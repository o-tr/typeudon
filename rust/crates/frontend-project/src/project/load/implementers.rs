//! Which decorated files the implementer scan has to load for the interfaces the loaded files hold.
//!
//! A class is assignable to an interface only when it has every required member of it, and a
//! member of a class is spelled in the file that declares the class or in the file of a base
//! class. So a decorated file whose text lacks a required member of every held interface, and
//! whose classes extend nothing the file does not declare or import from the host, holds no
//! implementer. The check is a necessary condition read from the syntax, so it only ever keeps
//! more files than the checker would need.
use super::*;
use oxc_ast_visit::{Visit, walk};

/// What a class of the interface's name has to declare.
#[derive(Clone)]
pub(super) struct Shape {
    /// The required members spelled in the declaration itself.
    required: BTreeSet<String>,
    /// The names of the interfaces it extends.
    bases: Vec<String>,
    /// Whether a member is not a plain name (a signature, a computed key) or a base not a name,
    /// so that the declaration states no member set to read.
    open: bool,
}

pub(super) type Shapes = BTreeMap<String, Vec<Shape>>;

fn key_text(key: &PropertyKey<'_>) -> Option<String> {
    match key {
        PropertyKey::StaticIdentifier(name) => Some(name.name.to_string()),
        PropertyKey::StringLiteral(literal) => literal.value.as_str().map(str::to_owned),
        _ => None,
    }
}

fn signatures(members: &[TSSignature<'_>]) -> (BTreeSet<String>, bool) {
    let mut required = BTreeSet::new();
    let mut open = false;
    for member in members {
        let (key, computed, optional) = match member {
            TSSignature::TSPropertySignature(property) => {
                (&property.key, property.computed, property.optional)
            }
            TSSignature::TSMethodSignature(method) => {
                (&method.key, method.computed, method.optional)
            }
            _ => {
                open = true;
                continue;
            }
        };
        match key_text(key) {
            Some(name) if !computed => {
                if !optional {
                    required.insert(name);
                }
            }
            _ => open = true,
        }
    }
    (required, open)
}

/// Records the interfaces and method aliases a module declares, as `record_interfaces` names them.
pub(super) fn record_shapes(program: &Program<'_>, shapes: &mut Shapes) {
    for statement in &program.body {
        let declaration = match statement {
            Statement::ExportDeclaration(export) => Some(&export.declaration),
            _ => None,
        };
        match (statement, declaration) {
            (Statement::TSInterfaceDeclaration(interface), _)
            | (_, Some(Declaration::TSInterfaceDeclaration(interface))) => {
                let (required, mut open) = signatures(&interface.body.body);
                let mut bases = Vec::new();
                for heritage in &interface.extends {
                    match &heritage.type_name {
                        TSTypeName::IdentifierReference(name) => bases.push(name.name.to_string()),
                        _ => open = true,
                    }
                }
                shapes
                    .entry(interface.id.name.to_string())
                    .or_default()
                    .push(Shape {
                        required,
                        bases,
                        open,
                    });
            }
            (Statement::TSTypeAliasDeclaration(alias), _)
            | (_, Some(Declaration::TSTypeAliasDeclaration(alias)))
                if crate::method_interfaces::is_method_alias(alias) =>
            {
                let TSType::TSTypeLiteral(literal) = &alias.type_annotation else {
                    continue;
                };
                let (required, open) = signatures(&literal.members);
                shapes
                    .entry(alias.id.name.to_string())
                    .or_default()
                    .push(Shape {
                        required,
                        bases: Vec::new(),
                        open,
                    });
            }
            _ => {}
        }
    }
}

/// The members `name` requires, or `None` when they are not known from the syntax.
fn required(
    name: &str,
    shapes: &Shapes,
    completed: &BTreeMap<&str, usize>,
    alternatives: &[BTreeSet<String>],
    mut visit: impl FnMut(usize),
) -> Option<BTreeSet<String>> {
    let mut seen: HashSet<&str> = HashSet::default();
    let mut pending = vec![name];
    let mut members = BTreeSet::new();
    while let Some(name) = pending.pop() {
        if !seen.insert(name) {
            continue;
        }
        if let Some(&index) = completed.get(name) {
            members.extend(alternatives[index].iter().cloned());
            continue;
        }
        // Two declarations of one name may be one merged interface or two modules' own.
        let [shape] = shapes.get(name)?.as_slice() else {
            return None;
        };
        if shape.open {
            return None;
        }
        visit(shape.bases.len());
        members.extend(shape.required.iter().cloned());
        pending.extend(shape.bases.iter().rev().map(String::as_str));
    }
    Some(members)
}

/// The members every object has, whatever its class spells.
const OBJECT_MEMBERS: [&str; 7] = [
    "constructor",
    "toString",
    "toLocaleString",
    "valueOf",
    "hasOwnProperty",
    "isPrototypeOf",
    "propertyIsEnumerable",
];

/// The member sets of the interfaces the decorated fields hold, one per spelling that reaches a
/// declared interface; `None` when any of them states none, which every file satisfies.
pub(super) fn held_members(
    fields: &[DecoratedField],
    interfaces: &HashSet<String>,
    renames: &BTreeMap<String, BTreeSet<String>>,
    shapes: &Shapes,
) -> Option<Vec<BTreeSet<String>>> {
    let mut alternatives: Vec<BTreeSet<String>> = Vec::new();
    // Keep only the complete sets the caller already needs. A per-ancestor transitive set
    // would add quadratic storage on a chain, and a set made under a cycle's active ancestor
    // could be missing members. These indices belong to this one immutable shape graph.
    let mut completed: BTreeMap<&str, usize> = BTreeMap::new();
    for field in fields {
        if !field
            .decorators
            .iter()
            .any(|decorator| reaches(decorator, renames, |name| name == "SerializeField"))
        {
            continue;
        }
        for written in &field.types {
            let mut seen = BTreeSet::from([written.as_str()]);
            let mut pending = vec![written.as_str()];
            while let Some(name) = pending.pop() {
                if interfaces.contains(name) {
                    if let Some(&index) = completed.get(name) {
                        alternatives.push(alternatives[index].clone());
                    } else {
                        let mut members =
                            required(name, shapes, &completed, &alternatives, |_| {})?;
                        // Why these are not looked for in the text: a class gets them from the host
                        // base or from every object without spelling them.
                        members.retain(|member| {
                            !OBJECT_MEMBERS.contains(&member.as_str())
                                && !super::embed::host_members().contains(member)
                        });
                        completed.insert(name, alternatives.len());
                        alternatives.push(members);
                    }
                }
                for original in renames.get(name).into_iter().flatten() {
                    if seen.insert(original) {
                        pending.push(original);
                    }
                }
            }
        }
    }
    Some(alternatives)
}

/// Whether a class of the file may have members the text does not spell: one extends a class the
/// file neither declares nor imports from the host, or a member has a computed name.
pub(super) fn has_unspelled_members(program: &Program<'_>) -> bool {
    struct Classes<'s> {
        source: &'s str,
        declared: HashSet<String>,
        bases: Vec<Option<String>>,
        computed: bool,
    }
    impl<'a> Visit<'a> for Classes<'_> {
        fn visit_class(&mut self, class: &Class<'a>) {
            self.declared
                .extend(class.id.iter().map(|id| id.name.to_string()));
            if let Some(heritage) = &class.heritage {
                self.bases
                    .push(match heritage.expression.get_inner_expression() {
                        Expression::Identifier(name) => Some(name.name.to_string()),
                        _ => None,
                    });
            }
            for element in &class.body.body {
                let key = match element {
                    ClassElement::MethodDefinition(method) => &method.key,
                    ClassElement::PropertyDefinition(property) => &property.key,
                    ClassElement::AccessorProperty(accessor) => &accessor.key,
                    _ => continue,
                };
                // A key whose source differs from its name (an escape, a quoted name) is not found
                // by searching the text for the name, so only a plain identifier is read.
                self.computed |= match key {
                    PropertyKey::StaticIdentifier(name) => {
                        self.source
                            .get(name.span.start as usize..name.span.end as usize)
                            != Some(name.name.as_str())
                    }
                    PropertyKey::PrivateIdentifier(_) => false,
                    _ => true,
                };
            }
            walk::walk_class(self, class);
        }
    }
    let mut classes = Classes {
        source: program.source_text,
        declared: HashSet::default(),
        bases: Vec::new(),
        computed: false,
    };
    classes.visit_program(program);
    let mut known = classes.declared;
    for statement in &program.body {
        if let Statement::ImportDeclaration(import) = statement
            && import.source.value.as_str().is_some_and(host)
        {
            for specifier in import.specifiers.iter().flatten() {
                known.insert(specifier.name().to_string());
            }
        }
    }
    classes.computed
        || classes
            .bases
            .iter()
            .any(|base| !base.as_ref().is_some_and(|name| known.contains(name)))
}

/// Whether a file with this text may declare an implementer of an interface requiring one of
/// `alternatives`.
pub(super) fn may_implement(text: &str, alternatives: &[BTreeSet<String>]) -> bool {
    alternatives
        .iter()
        .any(|members| members.iter().all(|member| text.contains(member.as_str())))
}
