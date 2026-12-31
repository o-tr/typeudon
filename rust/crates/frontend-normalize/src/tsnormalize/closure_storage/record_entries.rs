//! The copied function's actual lexical calls select its checked input and
//! result projections. Generated closure classes are available only after
//! those calls and their original bindings have been authenticated.
use super::*;
use crate::check::{ReturnKind, type_projection::PrintableType as P};
use typeudon_frontend_registration::site::InstancePosition;
use typeudon_frontend_registration::top_level;

pub(super) type Entries = HashMap<Site<CheckedIdent>, P>;

pub(super) fn prepare(program: &Program<'_>, inventory: &Inventory<'_, '_>) -> Entries {
    let checked = inventory.checked;
    let mut entries = HashMap::default();
    for function in program.body.iter().filter_map(top_level::declared_function) {
        let Some(id) = &function.id else { continue };
        let owner = InstancePosition::from_oxc(id.span.start);
        if owner.instance == 0 {
            continue;
        }
        let Some(symbol) = id.symbol_id.get() else {
            continue;
        };
        let Some(signature) = checked
            .project_calls
            .function_signatures
            .get(&SourceOffset(id.span.start))
        else {
            continue;
        };
        for (ordinal, (parameter, carrier)) in function
            .params
            .items
            .iter()
            .zip(&signature.parameters)
            .enumerate()
        {
            let BindingPattern::BindingIdentifier(name) = &parameter.pattern else {
                continue;
            };
            let site = Site::of_oxc_binding(name);
            let Some(entry) = checked.locals.record_entries.get(&site) else {
                continue;
            };
            let Some(projection) = checked.locals.printable_record_storage.get(&site) else {
                continue;
            };
            if entry.owner != owner
                || site.instance() != owner.instance
                || entry.ordinal != ordinal
                || !projection.compatible_with(carrier.ty)
                || !entry.arguments.iter().all(|input| {
                    let call = &input.call;
                    inventory
                        .calls
                        .get(call)
                        .and_then(Option::as_ref)
                        .is_some_and(|actual| {
                            actual.callee == symbol
                                && actual.arguments.get(ordinal) == Some(&input.argument)
                        })
                        && checked
                            .project_calls
                            .function_calls
                            .get(&Site::of_oxc_call_span(Span::new(call.start, call.end)))
                            .is_some_and(|target| target.target().0 == id.span.start)
                })
            {
                continue;
            }
            if let Some(result) = &entry.result {
                if !matches!(signature.return_kind,ReturnKind::Value(ty) if result.compatible_with(ty))
                {
                    continue;
                }
                entries.insert(Site::of_oxc_binding(id), result.clone());
            }
            entries.insert(site, projection.clone());
            for input in &entry.arguments {
                if let Some(binding) = input.binding
                    && checked
                        .locals
                        .local_types
                        .get(&Site::of_oxc_ident_span(Span::new(
                            binding.start,
                            binding.end,
                        )))
                        == Some(&carrier.ty)
                {
                    entries.insert(
                        Site::of_oxc_ident_span(Span::new(binding.start, binding.end)),
                        projection.clone(),
                    );
                }
            }
        }
    }
    entries
}

type AccessorNames = HashMap<SourceOffset, std::vec::Vec<(usize, SourceOffset)>>;

pub(super) fn apply<'a>(
    allocator: &'a Allocator,
    program: &mut Program<'a>,
    checked: &CheckedSource,
    entries: &Entries,
    classes: &HashMap<SourceSpan, Option<(usize, &str)>>,
    accessors: &mut AccessorNames,
) {
    if entries.is_empty() {
        return;
    }
    let builder = oxc_ast::builder::AstBuilder::new(allocator);
    let field = |ty: &P| {
        let P::ClosureField(view, origin) = ty else {
            return synthesized_functions::exact_type(ty, &builder);
        };
        let signature = checked
            .function_tags
            .closures
            .iter()
            .position(|group| group.view == *view)?;
        let names = actual_classes(None, classes, &checked.function_tags, signature, &[*origin])?;
        Some(class_type(&names, false, false, &builder))
    };
    let mut types = HashMap::default();
    for (&site, projection) in entries {
        let ty = if let P::RegisteredCallableRecord(record) = projection {
            let Some(ty) = synthesized_functions::callable_record_type(record, &builder, field)
            else {
                continue;
            };
            let renamed = record.accessor_members();
            if !renamed.is_empty() {
                accessors.insert(
                    SourceOffset(
                        InstancePosition::authored(site.start())
                            .in_instance(site.instance())
                            .oxc_offset(),
                    ),
                    renamed,
                );
            }
            ty
        } else {
            let Some(ty) = field(projection) else {
                continue;
            };
            ty
        };
        types.insert(site, TSTypeAnnotation::boxed(SPAN, ty, &builder));
    }
    struct Publish<'a>(HashMap<Site<CheckedIdent>, oxc_allocator::Box<'a, TSTypeAnnotation<'a>>>);
    impl<'a> VisitMut<'a> for Publish<'a> {
        fn visit_function(&mut self, function: &mut Function<'a>, flags: oxc_semantic::ScopeFlags) {
            if let Some(id) = &function.id
                && let Some(ty) = self.0.remove(&Site::of_oxc_binding(id))
            {
                function.return_type = Some(ty);
            }
            walk_mut::walk_function(self, function, flags);
        }
        fn visit_formal_parameter(&mut self, parameter: &mut FormalParameter<'a>) {
            if let Some(ty) = self
                .0
                .remove(&Site::of_oxc_ident_span(parameter.pattern.span()))
            {
                parameter.type_annotation = Some(ty);
            }
            walk_mut::walk_formal_parameter(self, parameter);
        }
        fn visit_variable_declarator(&mut self, declaration: &mut VariableDeclarator<'a>) {
            if declaration.type_annotation.is_some()
                && let Some(ty) = self
                    .0
                    .remove(&Site::of_oxc_ident_span(declaration.id.span()))
            {
                declaration.type_annotation = Some(ty);
            }
            walk_mut::walk_variable_declarator(self, declaration);
        }
    }
    Publish(types).visit_program(program);
}
