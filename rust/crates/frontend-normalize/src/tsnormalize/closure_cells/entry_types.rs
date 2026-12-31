//! Authentication of the generated cell type at an actual local lift entry.
//! A cell is not its stored source value. Keep its generated lexical class
//! identity and the existing constructor projection until the entry consumes it.
use super::*;
use crate::check::ClosureCapture;
use oxc_allocator::{Address, UnstableAddress};
use oxc_span::{ContentEq, GetSpan};
use typeudon_frontend_registration::site::InstancePosition;
use typeudon_semantics::property_name::property_name;

#[derive(Clone, Debug, Eq, PartialEq)]
struct Entry<'a> {
    cell: Cell<'a>,
    stored: ValueType,
    projection: Option<PrintableType>,
}

/// Actual formal-to-cell allocation minted by the shared cell transformation.
#[derive(Clone, Copy)]
pub(in crate::tsnormalize) struct TaggedFormalCell {
    pub source: InstancePosition,
    pub binding: InstancePosition,
    pub allocation: Span,
    pub input: Span,
    pub shape: ShapeId,
    pub field: FieldId,
    pub constructor: FunctionId,
}

#[derive(Default)]
pub(in crate::tsnormalize) struct EntryTypes<'a> {
    bindings: HashMap<InstancePosition, Option<ShapeId>>,
    // A cell class has one constructor and projection, however many captures
    // or bindings share it. Store that projection once.
    classes: HashMap<ShapeId, Option<Entry<'a>>>,
    tagged_formals: HashMap<InstancePosition, TaggedFormalCell>,
    roots: HashMap<ShapeId, HashSet<InstancePosition>>,
}

/// One authenticated generated class, with the existing field declaration's
/// name and exact parameter. An empty rewrite set means it already stores
/// numbers without changing the shared constructor.
pub(in crate::tsnormalize) struct TaggedConstructor {
    pub parameter: Address,
    pub field: FieldId,
    pub field_name: String,
    pub rewrite_roots: HashSet<InstancePosition>,
}

#[derive(Default)]
pub(in crate::tsnormalize) struct Retained {
    bindings: HashMap<InstancePosition, ShapeId>,
    names: HashMap<u32, String>,
    pub(in crate::tsnormalize) tagged_formals: HashMap<InstancePosition, TaggedFormalCell>,
    pub(in crate::tsnormalize) tag_constructors: HashMap<ShapeId, TaggedConstructor>,
}

impl<'a> EntryTypes<'a> {
    pub(super) fn record_tagged_formals(
        &mut self,
        tagged: HashMap<InstancePosition, TaggedFormalCell>,
        cells: &HashMap<u32, Cell<'a>>,
        parameters: &HashMap<u32, SourceOffset>,
    ) {
        if tagged.is_empty() {
            return;
        }
        let shapes: HashSet<_> = tagged.values().map(|route| route.shape).collect();
        let generated: HashSet<_> = parameters.values().map(|site| site.0).collect();
        for (&binding, cell) in cells {
            if shapes.contains(&cell.shape) && !generated.contains(&binding) {
                self.roots
                    .entry(cell.shape)
                    .or_default()
                    .insert(InstancePosition::from_oxc(binding));
            }
        }
        self.tagged_formals = tagged;
    }

    pub(in crate::tsnormalize) fn tagged_cell_bindings(&self) -> HashSet<InstancePosition> {
        self.tagged_formals
            .values()
            .map(|route| route.binding)
            .collect()
    }

    pub(super) fn record(
        &mut self,
        binding: InstancePosition,
        cell: Cell<'a>,
        stored: ValueType,
        projection: Option<&Option<PrintableType>>,
    ) {
        let Some(projection) = projection else {
            self.bindings.insert(binding, None);
            return;
        };
        if stored != cell.stored {
            self.bindings.insert(binding, None);
            return;
        }
        self.classes
            .entry(cell.shape)
            .and_modify(|known| {
                if !known.as_ref().is_some_and(|entry| {
                    entry.cell == cell && entry.stored == stored && &entry.projection == projection
                }) {
                    *known = None;
                }
            })
            .or_insert_with(|| {
                Some(Entry {
                    cell,
                    stored,
                    projection: projection.clone(),
                })
            });
        self.bindings
            .entry(binding)
            .and_modify(|known| {
                if *known != Some(cell.shape) {
                    *known = None;
                }
            })
            .or_insert(Some(cell.shape));
    }

    pub(in crate::tsnormalize) fn tagged_retained(
        &self,
        program: &Program<'a>,
        scoping: &Scoping,
        allocator: &'a Allocator,
    ) -> Retained {
        if self.tagged_formals.is_empty() {
            Retained::default()
        } else {
            self.retained(program, scoping, allocator)
        }
    }

    pub(in crate::tsnormalize) fn retained(
        &self,
        program: &Program<'a>,
        scoping: &Scoping,
        allocator: &'a Allocator,
    ) -> Retained {
        let mut names = HashMap::<u32, Option<String>>::default();
        let mut constructors = HashMap::default();
        let builder = AstBuilder::new(allocator);
        for statement in &program.body {
            let Statement::ClassDeclaration(class) = statement else {
                continue;
            };
            let Some(id) = &class.id else {
                continue;
            };
            let Some(Some(entry)) = self.classes.get(&ShapeId(id.span.start)) else {
                continue;
            };
            let name = entry
                .authenticates(class, scoping, &builder)
                .then(|| id.name.to_string());
            if name.is_some()
                && let Some(roots) = self.roots.get(&entry.cell.shape)
                && let Some((parameter, field_name)) = entry.tag_constructor(class)
            {
                let numeric = constructor_annotation(entry.stored, None, &builder);
                let already_numeric = numeric.as_ref().is_some_and(|expected| {
                    parameter.type_annotation.as_ref().is_some_and(|actual| {
                        actual.type_annotation.content_eq(&expected.type_annotation)
                    })
                });
                if already_numeric
                    || roots
                        .iter()
                        .all(|root| self.tagged_formals.contains_key(root))
                {
                    let needed = if already_numeric {
                        HashSet::default()
                    } else {
                        roots.clone()
                    };
                    constructors.insert(
                        entry.cell.shape,
                        TaggedConstructor {
                            parameter: parameter.unstable_address(),
                            field: entry.cell.field,
                            field_name,
                            rewrite_roots: needed,
                        },
                    );
                }
            }
            names
                .entry(id.span.start)
                .and_modify(|known| *known = None)
                .or_insert(name);
        }
        let names: HashMap<u32, String> = names
            .into_iter()
            .filter_map(|(shape, name)| Some((shape, name?)))
            .collect();
        constructors.retain(|shape, _| names.contains_key(&shape.0));
        Retained {
            bindings: self
                .bindings
                .iter()
                .filter_map(|(binding, shape)| Some((*binding, (*shape)?)))
                .collect(),
            tagged_formals: self
                .tagged_formals
                .iter()
                .filter(|(_, route)| {
                    names.contains_key(&route.shape.0) && constructors.contains_key(&route.shape)
                })
                .map(|(&key, &route)| (key, route))
                .collect(),
            tag_constructors: constructors,
            names,
        }
    }
}

impl Entry<'_> {
    fn tag_constructor<'a, 'b>(
        &self,
        class: &'b Class<'a>,
    ) -> Option<(&'b FormalParameter<'a>, String)> {
        let method = class.body.body.iter().find_map(|element| match element {
            ClassElement::MethodDefinition(method)
                if method.key.span().start == self.cell.constructor.0 =>
            {
                Some(method)
            }
            _ => None,
        })?;
        let [parameter] = method.value.params.items.as_slice() else {
            return None;
        };
        let field_name = class.body.body.iter().find_map(|element| match element {
            ClassElement::PropertyDefinition(property)
                if property.key.span().start == self.cell.field.0 =>
            {
                property_name(&property.key).map(std::borrow::Cow::into_owned)
            }
            _ => None,
        })?;
        Some((parameter, field_name))
    }

    fn authenticates<'a>(
        &self,
        class: &Class<'a>,
        scoping: &Scoping,
        builder: &AstBuilder<'a>,
    ) -> bool {
        let Some(id) = &class.id else {
            return false;
        };
        let Some(symbol) = id.symbol_id.get() else {
            return false;
        };
        if id.name.as_str() != self.cell.name
            || id.span.start != self.cell.shape.0
            || class.heritage.is_some()
            || scoping.get_binding(scoping.root_scope_id(), id.name) != Some(symbol)
            || scoping.symbol_span(symbol) != id.span
        {
            return false;
        }
        let mut field = false;
        let mut constructor = false;
        for element in &class.body.body {
            match element {
                ClassElement::PropertyDefinition(property)
                    if property.key.span().start == self.cell.field.0 =>
                {
                    if field || !property_name(&property.key).is_some_and(|name| name == SLOT) {
                        return false;
                    }
                    field = true;
                }
                ClassElement::MethodDefinition(method)
                    if method.key.span().start == self.cell.constructor.0 =>
                {
                    let [parameter] = method.value.params.items.as_slice() else {
                        return false;
                    };
                    let expected =
                        constructor_annotation(self.stored, self.projection.as_ref(), builder);
                    if constructor
                        || method.kind != MethodDefinitionKind::Constructor
                        || !expected.as_ref().is_some_and(|expected| {
                            parameter.type_annotation.as_ref().is_some_and(|actual| {
                                actual.type_annotation.content_eq(&expected.type_annotation)
                            })
                        })
                    {
                        return false;
                    }
                    constructor = true;
                }
                _ => {}
            }
        }
        field && constructor
    }
}

impl Retained {
    pub(in crate::tsnormalize) fn names(
        &self,
        capture: &ClosureCapture,
    ) -> Option<&HashMap<u32, String>> {
        let shape = *self.bindings.get(&capture.declaration)?;
        (capture.cell
            && !capture.deferred
            && capture.ty == ValueType::object(shape)
            && self.names.contains_key(&shape.0))
        .then_some(&self.names)
    }
}
