//! The array fields of fixed-cell classes, and the constant module arrays, whose descriptor cells
//! can have plain copies.
//!
//! An array reads its backing, length and presence from a descriptor cell array on every element
//! access. A field of a class whose instance lives in fixed cells (`receiver_objects`) holds one
//! array per construction, and a constant module binding holds one array, so the three cells can be
//! copies kept in step with the descriptor, and a read costs a copy instead of an `Object[]` read.
//!
//! That no other name reaches the array is `Escape::only_names`'s answer. What this module adds is
//! the lowering's own contract, the changes the backend writes the copies for:
//!
//! - an element store or a `fill` whose array operand is the read of the field or binding itself
//!   (another operand, such as a conditional, gets a cell the copies do not follow), or the
//!   allocation itself;
//! - a store to the field that is a statement of a constructor, so no read of the field is pending
//!   while the array is replaced (the backend holds the array it read in a cell of its own until
//!   its access is done).
use crate::escape::{Escape, Name, WriteKind};
use crate::hir::{
    visit::{self, Visit},
    *,
};
use typeudon_hir::{HashMap, HashSet};

/// The fields and module bindings whose arrays qualify.
pub struct Shadows {
    pub fields: HashSet<FieldId>,
    pub modules: HashSet<BindingId>,
}

fn candidate(ty: &ValueType) -> bool {
    !ty.undefined
        && !ty.null
        && matches!(
            ty.payload,
            Some(PayloadKind::Array(
                ArrayElementKind::Scalar(_)
                    | ArrayElementKind::Int32Number
                    | ArrayElementKind::Int64BigInt
            ))
        )
}

/// `fixed` are the classes whose instances live in fixed cells.
pub fn analyze(program: &Program, fixed: &HashSet<ShapeId>) -> Shadows {
    let mut names: HashSet<Name> = HashSet::default();
    for shape in fixed {
        for field in &program.objects.shapes[shape] {
            if let ReadyField::ConstructedValue { identity, ty, .. } = field
                && candidate(ty)
            {
                names.insert(Name::ObjectField(*identity));
            }
        }
    }
    for declaration in &program.modules {
        if !declaration.binding.mutable && candidate(&declaration.binding.declared) {
            names.insert(Name::Module(declaration.binding.id));
        }
    }
    let mut shadows = Shadows {
        fields: HashSet::default(),
        modules: HashSet::default(),
    };
    if names.is_empty() {
        return shadows;
    }
    let mut contract = Contract {
        names: &names,
        constructor: false,
        reads: HashMap::default(),
        replaced: HashSet::default(),
    };
    visit::initializers(&mut contract, program);
    let constructors: HashSet<FunctionId> =
        program.objects.constructors.values().copied().collect();
    for (id, function) in &program.functions {
        contract.constructor = constructors.contains(id);
        visit::function(&mut contract, function);
    }
    let Contract {
        reads, replaced, ..
    } = contract;
    for (name, arrays) in Escape::whole_program(program).only_names(program, &names) {
        let lowered = arrays.iter().all(|array| {
            array.writes.iter().all(|(operand, kind)| {
                // A `fill` of the allocation itself runs before anything names the array.
                matches!(kind, WriteKind::Store | WriteKind::Fill)
                    && (*operand == array.expr || reads.get(operand) == Some(&name))
            })
        });
        if lowered && !replaced.contains(&name) {
            match name {
                Name::ObjectField(field) => shadows.fields.insert(field),
                Name::Module(binding) => shadows.modules.insert(binding),
                // Not asked about: a behaviour field has no descriptor copies.
                Name::BehaviorField(_) | Name::Local(_) => false,
            };
        }
    }
    shadows
}

struct Contract<'a> {
    names: &'a HashSet<Name>,
    /// Whether the function being visited is the constructor of a class.
    constructor: bool,
    /// The expressions that read a name.
    reads: HashMap<ExprId, Name>,
    /// The fields stored other than by a statement of a constructor.
    replaced: HashSet<Name>,
}
impl Visit for Contract<'_> {
    fn expr(&mut self, expr: &Expr) {
        let name = match &expr.kind {
            ExprKind::Get {
                target: FieldTarget::Object { field, .. },
                ..
            } => Some(Name::ObjectField(*field)),
            ExprKind::Module(binding) => Some(Name::Module(*binding)),
            _ => None,
        };
        if let Some(name) = name.filter(|name| self.names.contains(name)) {
            self.reads.insert(expr.id, name);
        }
        visit::walk_expr(self, expr);
    }
    fn stmt(&mut self, stmt: &Stmt) {
        if self.constructor
            && let StmtKind::Eval(Expr {
                kind:
                    ExprKind::Assign {
                        operator: AssignmentOperator::Assign,
                        target:
                            Place::Field {
                                target: FieldTarget::Object { .. },
                                receiver,
                            },
                        value,
                    },
                ..
            }) = &stmt.kind
        {
            if let Some(receiver) = receiver {
                self.expr(receiver);
            }
            self.expr(value);
            return;
        }
        visit::walk_stmt(self, stmt);
    }
    fn place(&mut self, place: &Place) {
        if let Place::Field {
            target: FieldTarget::Object { field, .. },
            ..
        } = place
        {
            self.replaced.insert(Name::ObjectField(*field));
        }
        visit::walk_place(self, place);
    }
}
