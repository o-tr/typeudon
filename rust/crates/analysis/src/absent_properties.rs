//! Which required reads of a property can see an object that lacks it or holds `undefined` there.
//!
//! The backend records each store that may leave a property `undefined`, each record literal that
//! leaves one out and each spread that carries one over, with the expression that names the object.
//! This asks the points-to analysis which objects those expressions and the receivers of the
//! required reads can be. An expression it cannot follow stands for every object of the property.
use crate::escape::{ArrayMembers, Config, Escape};
use crate::hir::{
    visit::{self, Visit},
    *,
};
use typeudon_hir::{HashMap, HashSet};

pub type Property = (ShapeId, FieldId);

/// The expression that names the object a property is stored on or read from.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Holder {
    /// No expression names the object, so it may be any object of the property.
    Anywhere,
    /// A record literal, for the object it builds, or an expression that holds the object.
    Expr(ExprId),
    /// `this` of a function.
    This(FunctionId),
}

pub type Slot = (Property, Holder);

/// What the emitter records about the stores of the program's optional properties.
#[derive(Default)]
pub struct Gaps {
    /// Objects a store may leave with `undefined`, or a record literal leaves the property out of.
    pub missing: HashSet<Slot>,
    /// A spread or copy that gives the second slot the first one's presence and value.
    pub copies: HashSet<(Slot, Slot)>,
}

/// Of the `suspect` properties, which every object of a layout shares, the ones some required read
/// can see missing on an object it can actually reach. A property with no required read here, or
/// one of `unfollowed`, stays suspect.
pub fn reaching_required_reads(
    program: &Program,
    suspect: &HashSet<Property>,
    unfollowed: &HashSet<Property>,
    gaps: &Gaps,
) -> HashSet<Property> {
    let mut collect = Collect {
        program,
        suspect,
        function: None,
        found: HashMap::default(),
        wanted: gaps
            .missing
            .iter()
            .chain(gaps.copies.iter().flat_map(|(from, to)| [from, to]))
            .filter_map(|(_, holder)| match holder {
                Holder::Expr(id) => Some(*id),
                Holder::Anywhere | Holder::This(_) => None,
            })
            .collect(),
        reads: Vec::new(),
        called: HashSet::default(),
    };
    visit::initializers(&mut collect, program);
    for (id, function) in &program.functions {
        collect.function = Some(*id);
        visit::function(&mut collect, function);
    }

    let reachable: HashSet<FunctionId> = program.functions.keys().copied().collect();
    let shapes: HashSet<ShapeId> = program.objects.shapes.keys().copied().collect();
    let mut external = crate::call_graph::open_functions(program);
    // Why: the parameters of a function no expression calls hold whatever an unseen caller passes.
    external.extend(
        reachable
            .iter()
            .filter(|id| !collect.called.contains(id))
            .copied(),
    );
    let handed = HashSet::default();
    let escape = Escape::analyze(
        program,
        &Config {
            reachable: &reachable,
            shapes: &shapes,
            external: &external,
            unknown_inputs: None,
            handed: &handed,
            aliasing: true,
            array_members: ArrayMembers::Share,
            private_statics: true,
        },
    );
    // The objects a holder can be; `None` when it can be any.
    let objects = |holder: Holder| -> Option<Vec<ExprId>> {
        match holder {
            Holder::Anywhere => None,
            Holder::This(function) => escape.this_objects(function),
            Holder::Expr(id) => collect
                .found
                .get(&id)
                .and_then(|(function, expr)| escape.objects(*function, expr)),
        }
    };

    // The properties an unknown object may lack, and the objects that may lack each one.
    let mut anywhere: HashSet<Property> = HashSet::default();
    let mut lacking: HashSet<(ExprId, Property)> = HashSet::default();
    let add = |property: Property,
               holders: Option<Vec<ExprId>>,
               anywhere: &mut HashSet<Property>,
               lacking: &mut HashSet<(ExprId, Property)>| {
        match holders {
            None => anywhere.insert(property),
            Some(holders) => holders.into_iter().fold(false, |grew, object| {
                lacking.insert((object, property)) | grew
            }),
        }
    };
    for &(property, holder) in &gaps.missing {
        add(property, objects(holder), &mut anywhere, &mut lacking);
    }
    loop {
        let mut grew = false;
        for &((from, source), (to, target)) in &gaps.copies {
            let broken = match objects(source) {
                None => anywhere.contains(&from) || lacking.iter().any(|(_, p)| *p == from),
                Some(sources) => {
                    anywhere.contains(&from)
                        || sources
                            .iter()
                            .any(|object| lacking.contains(&(*object, from)))
                }
            };
            if broken {
                grew |= add(to, objects(target), &mut anywhere, &mut lacking);
            }
        }
        if !grew {
            break;
        }
    }

    let mut unread = suspect.clone();
    let mut broken: HashSet<Property> = unfollowed.intersection(suspect).copied().collect();
    for &(property, function, ref receiver) in &collect.reads {
        unread.remove(&property);
        let holders = match receiver {
            Some(receiver) => escape.objects(function, receiver),
            None => function.and_then(|function| escape.this_objects(function)),
        };
        let lacks = anywhere.contains(&property)
            || match holders {
                None => lacking.iter().any(|(_, p)| *p == property),
                Some(objects) => objects
                    .iter()
                    .any(|object| lacking.contains(&(*object, property))),
            };
        if lacks {
            broken.insert(property);
        }
    }
    broken.extend(unread);
    broken
}

struct Collect<'a> {
    program: &'a Program,
    suspect: &'a HashSet<Property>,
    function: Option<FunctionId>,
    /// The expressions the holders name.
    wanted: HashSet<ExprId>,
    found: HashMap<ExprId, (Option<FunctionId>, Expr)>,
    /// The reads that need the property to be there: its function and receiver.
    reads: Vec<(Property, Option<FunctionId>, Option<Expr>)>,
    called: HashSet<FunctionId>,
}

impl Visit for Collect<'_> {
    fn expr(&mut self, expr: &Expr) {
        if self.wanted.contains(&expr.id) {
            self.found.insert(expr.id, (self.function, expr.clone()));
        }
        match &expr.kind {
            ExprKind::Get {
                target: FieldTarget::Object { shape, field },
                receiver,
            } if self.program.asserted_reads.contains(&expr.id)
                && self.suspect.contains(&(*shape, *field)) =>
            {
                self.reads.push((
                    (*shape, *field),
                    self.function,
                    receiver.as_deref().cloned(),
                ));
            }
            ExprKind::Call {
                target: CallTarget::Project { function, .. },
                ..
            }
            | ExprKind::New {
                target: NewTarget::Constructor { function, .. },
                ..
            } => {
                self.called.insert(*function);
            }
            _ => {}
        }
        visit::walk_expr(self, expr);
    }
}
