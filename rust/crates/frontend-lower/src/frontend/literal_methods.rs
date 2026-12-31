use super::*;
use crate::check::SourceOffset;
use oxc_ast_visit::Visit;

pub(super) fn collect<'a, 'b>(
    program: &'b Program<'a>,
    checked: &'b check::CheckedSource,
    optional_parameters: &HashSet<SourceOffset>,
    methods: &mut HashMap<h::FunctionId, catalog::Callable<'a, 'b>>,
) -> Result<()> {
    #[derive(Default)]
    struct Properties<'a>(Vec<&'a ObjectProperty<'a>>);
    impl<'a> Visit<'a> for Properties<'a> {
        fn enter_node(&mut self, kind: oxc_ast::AstKind<'a>) {
            if let oxc_ast::AstKind::ObjectProperty(property) = kind {
                self.0.push(property);
            }
        }
    }
    let mut properties = Properties::default();
    properties.visit_program(program);
    for property in properties.0 {
        let PropertyKey::StaticIdentifier(name) = &property.key else {
            continue;
        };
        let Some(&shape) = checked
            .accessors
            .literal_methods
            .get(&SourceOffset(name.span.start))
        else {
            continue;
        };
        typeudon_hir::ensure_supported!(
            property.kind == PropertyKind::Init,
            "records require ordinary named data properties"
        );
        typeudon_hir::ensure_supported!(
            property.method && !property.computed,
            "object literal methods require ordinary static names"
        );
        let Expression::FunctionExpression(function) = &property.value else {
            typeudon_hir::bail_unsupported!("object literal method requires a function body");
        };
        let signature = checked
            .project_calls
            .method_signatures
            .get(&SourceOffset(name.span.start))
            .ok_or_else(|| anyhow::anyhow!("object literal method lacks a checked signature"))?;
        let mut method = callable(
            function,
            optional_parameters,
            signature,
            catalog::CallableKind::ObjectMethod,
        )?;
        method.object_shape = Some(shape);
        methods.insert(h::FunctionId(name.span.start), method);
    }
    Ok(())
}
