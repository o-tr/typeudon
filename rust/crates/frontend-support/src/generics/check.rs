use super::*;
use typeudon_frontend_registration::files::GlobalPosition as _;

/// The name of the `constructor` property that every object has from the library's `Object`.
const OBJECT_CONSTRUCTOR: &str = "constructor";
use crate::tsrs_session::OwnedProgram;
use anyhow::Context as _;
use std::sync::Arc;
use tsrs_ast::{Kind, ModifierFlags, Node, Symbol, SymbolFlags};
use tsrs_checker::{Checker, ObjectFlags, Type, TypeFlags};
use tsrs_core::P;
use typeudon_frontend_registration::{
    check::{
        BindingSource, CalledBodies, PrimitiveLiteralWriter, Spelling, binding_receiver,
        binding_source,
        correlated_key_calls::{CorrelatedCall, CorrelatedKeyCalls},
        generic_arguments, plain_name,
    },
    site::MAX_INSTANCE_TEXT,
};

pub(super) struct Template {
    pub parameters: usize,
    pub substitutions: HashMap<SourceOffset, usize>,
    /// The name offsets of every declaration of the template: a function's overload signatures
    /// and its implementation share one specialization.
    pub declarations: std::vec::Vec<SourceOffset>,
    /// A generic function, whose uses are calls, and not a generic class, whose uses are `new`.
    pub function: bool,
    /// A generic method of an ordinary class, whose uses are member calls and whose
    /// specializations are siblings of the method in that class.
    pub method: bool,
    /// Whether this is a generic interface template rather than a class template.
    pub interface: bool,
}
pub(super) struct Specialization {
    pub template: SourceOffset,
    pub arguments: Vec<Argument>,
    pub name: String,
}
/// A type argument of a call made inside a generic function's body, in terms of that function's
/// type parameters: what the call's callee is instantiated with once the function is.
#[derive(Clone, Debug)]
pub(super) enum Ty {
    /// A primitive or a class that is not generic, written as it is.
    Text(String),
    /// The type parameter of the enclosing function at that index.
    Parameter(usize),
    Array(Box<Ty>),
    Union(Vec<Ty>),
}
impl Ty {
    /// The type as written once each type parameter of the enclosing function is given its
    /// argument, with whether it is a union: an array of one needs parentheses.
    pub(super) fn write(&self, arguments: &[(String, bool)]) -> (String, bool) {
        match self {
            Self::Text(text) => (text.clone(), false),
            Self::Parameter(index) => arguments[*index].clone(),
            Self::Array(element) => {
                let (element, union) = element.write(arguments);
                if union {
                    (format!("({element})[]"), false)
                } else {
                    (format!("{element}[]"), false)
                }
            }
            Self::Union(members) => (
                members
                    .iter()
                    .map(|member| member.write(arguments).0)
                    .collect::<Vec<_>>()
                    .join(" | "),
                true,
            ),
        }
    }
}
/// A call of a generic function inside the body of a generic function.
pub(super) struct NestedCall {
    pub outer: SourceOffset,
    pub callee: SourceOffset,
    /// The offset the call starts at.
    pub call: SourceOffset,
    /// The callee's type arguments, when each is one that `Ty` writes.
    pub arguments: Option<Vec<Ty>>,
}
/// A call of a generic method inside the body of another generic template.
#[derive(Clone, Debug)]
pub(super) struct NestedMethodCall {
    pub outer: SourceOffset,
    pub callee: SourceOffset,
    /// The offset of the called member's name.
    pub member: SourceOffset,
    /// The method's type arguments, when each is one that `Ty` writes.
    pub arguments: Option<Vec<Ty>>,
}
/// How a generic class or interface template is written inside another generic template.
#[derive(Clone, Debug)]
pub(super) enum TemplateReference {
    /// A type reference `Box<T>` in a signature or body.
    Type { name: (u32, u32) },
    /// `new Box<T>(...)` in a body.
    New { name: (u32, u32) },
    /// A heritage clause `implements Box<T>` or `extends Box<T>`.
    Heritage { name: (u32, u32) },
}
/// A generic class or interface template instantiated inside another generic template: the
/// enclosing template, the referenced template, its arguments in terms of the enclosing type
/// parameters, and the written occurrence to rewrite in the instance copy.
#[derive(Clone, Debug)]
pub(super) struct TemplateUse {
    pub outer: SourceOffset,
    pub template: SourceOffset,
    pub reference: TemplateReference,
    pub arguments: Vec<Ty>,
    /// The parent node that carries the use, which a registration checker reads its concrete
    /// type from.
    pub use_offset: SourceOffset,
    pub use_kind: typeudon_frontend_registration::check::InstanceUseKind,
}
#[derive(Default)]
pub(super) struct Plan {
    pub templates: HashMap<SourceOffset, Template>,
    /// The calls of a generic function made inside the body of a generic function.
    pub nested_calls: Vec<NestedCall>,
    /// The calls of a generic method made inside the body of another generic template.
    pub nested_method_calls: Vec<NestedMethodCall>,
    /// The generic functions that a template names other than by such a call.
    pub nested_other: HashSet<SourceOffset>,
    /// Identifier sites the checker binds to ordinary local declarations, not the generic
    /// function that shares their spelling.
    pub shadowed_function_references: HashSet<SourceOffset>,
    /// Identifier sites the checker binds to ordinary local declarations, not the generic class
    /// or interface that shares their spelling.
    pub shadowed_template_references: HashSet<SourceOffset>,
    pub instances: Vec<Specialization>,
    by_template: HashMap<SourceOffset, Vec<usize>>,
    pub uses: HashMap<SourceOffset, usize>,
    /// The source shape of each direct class/interface use, for the registration environment.
    pub use_kinds: HashMap<SourceOffset, typeudon_frontend_registration::check::InstanceUseKind>,
    /// The uses that are member calls, keyed by the offset of the called member's name: a call
    /// shares its start with the call it is the receiver of, a name is unique.
    pub method_uses: HashMap<SourceOffset, usize>,
    /// The method calls that are split into one instance per key, by the called member's name.
    pub correlated_uses: HashMap<SourceOffset, CorrelatedCall<usize>>,
    /// The templates named inside a template (its own body included): their uses there are made
    /// by the specializations of the template that holds them, in a later round.
    pub nested: HashSet<SourceOffset>,
    /// The templates a different template names: they wait for the round after that template is
    /// expanded, so that every use of one is specialized together.
    pub deferred: HashSet<SourceOffset>,
    /// The interface templates that a clause names with arguments no specialization can write.
    /// Their clause stays as written, so the template stays too. Why not a refusal: a clause
    /// alone carries no value of the interface, and such a program compiled before.
    pub unwritable: HashSet<SourceOffset>,
    /// The generic functions that stay as written: each call is lowered to a copy of the function
    /// made for its instance, with the facts of the checker under that instance (see
    /// `retained_functions`).
    pub retained: HashSet<SourceOffset>,
    /// Generic class/interface template instantiations written inside generic template bodies.
    pub template_uses: Vec<TemplateUse>,
    /// Identifier references bound to each template's type parameters: span and parameter index.
    /// The declaration name itself is not listed.
    pub parameter_references: HashMap<SourceOffset, Vec<(u32, u32, usize)>>,
    /// The next serial number for a generated specialization name, and all names it must avoid.
    pub next_serial: usize,
    pub occupied: HashSet<String>,
}
impl Plan {
    pub(super) fn function_call_sites(&self) -> HashMap<SourceOffset, HashSet<SourceOffset>> {
        let mut sites: HashMap<SourceOffset, HashSet<SourceOffset>> = HashMap::default();
        for (&call, &instance) in &self.uses {
            let template = self.instances[instance].template;
            if self.templates[&template].function {
                sites.entry(template).or_default().insert(call);
            }
        }
        for call in &self.nested_calls {
            sites.entry(call.callee).or_default().insert(call.call);
        }
        sites
    }

    fn note_shadowed_function_reference(
        &mut self,
        source: &str,
        file: P<Node>,
        node: P<Node>,
        symbol: P<Symbol>,
        function_names: &HashSet<String>,
    ) {
        if !symbol.flags().contains(SymbolFlags::Alias)
            && function_names.contains(node.text())
            && let [declaration] = symbol.declarations()
            && matches!(
                declaration.kind(),
                Kind::VariableDeclaration | Kind::Parameter | Kind::BindingElement
            )
            && declaration
                .name()
                .is_some_and(|name| name.kind() == Kind::Identifier && name.text() == node.text())
            && std::iter::successors(declaration.parent(), |parent| parent.parent())
                .any(|ancestor| ancestor == file)
            && let Ok(site) = offset(node, source)
        {
            self.shadowed_function_references.insert(SourceOffset(site));
        }
    }

    /// Records a site a template's spelling selects but the checker binds to an ordinary local
    /// declaration: a variable, parameter, type parameter or nested declaration whose name is
    /// that spelling. Only a binding the checker resolved keeps the site from selecting the
    /// template as a binding.
    fn note_shadowed_template_reference(
        &mut self,
        source: &str,
        file: P<Node>,
        node: P<Node>,
        symbol: P<Symbol>,
        template_names: &HashSet<String>,
    ) {
        if !symbol.flags().contains(SymbolFlags::Alias)
            && template_names.contains(node.text())
            && let [declaration] = symbol.declarations()
            && matches!(
                declaration.kind(),
                Kind::VariableDeclaration
                    | Kind::Parameter
                    | Kind::TypeParameter
                    | Kind::BindingElement
                    | Kind::FunctionDeclaration
                    | Kind::ClassDeclaration
                    | Kind::InterfaceDeclaration
            )
            && declaration
                .name()
                .is_some_and(|name| name.kind() == Kind::Identifier && name.text() == node.text())
            && std::iter::successors(declaration.parent(), |parent| parent.parent())
                .any(|ancestor| ancestor == file)
            && let Ok(site) = offset(node, source)
        {
            self.shadowed_template_references.insert(SourceOffset(site));
        }
    }

    pub(super) fn instances_of(
        &self,
        template: SourceOffset,
    ) -> impl Iterator<Item = &Specialization> {
        self.by_template
            .get(&template)
            .into_iter()
            .flatten()
            .map(|&index| &self.instances[index])
    }
    pub(super) fn has_instances(&self, template: SourceOffset) -> bool {
        self.by_template.contains_key(&template)
    }
    /// A fresh `__tu_generic_N` name and its specialization instance for a class or interface.
    pub(super) fn add_instance(
        &mut self,
        template: SourceOffset,
        arguments: Vec<Argument>,
    ) -> usize {
        let name = loop {
            let name = format!("__tu_generic_{}", self.next_serial);
            self.next_serial += 1;
            if self.occupied.insert(name.clone()) {
                break name;
            }
        };
        let instance = self.instances.len();
        self.instances.push(Specialization {
            template,
            arguments,
            name,
        });
        self.by_template.entry(template).or_default().push(instance);
        instance
    }
}
#[derive(PartialEq, Eq, Hash)]
enum ArgumentKey {
    Primitive(Primitive),
    Object(usize),
    Literal(Arc<str>),
}
/// The identity of a type argument that a type alias does not change: the checker keeps `U` of
/// `type U = string | null` apart from a written `string | null`, and two specializations of one
/// template would then be unrelated classes.
#[derive(PartialEq, Eq, Hash)]
enum TypeKey {
    Union(Vec<usize>),
    Reference(P<Type>, Vec<usize>),
    Leaf(P<Type>),
}
// Checker types form a DAG, not a tree. Intern each node once and use the child's
// compact identity in the parent key rather than recursively cloning its full key.
#[derive(Default)]
struct TypeKeys {
    records: Vec<P<Type>>,
    by_type: HashMap<P<Type>, usize>,
    keys: HashMap<TypeKey, usize>,
    active: HashSet<P<Type>>,
}
impl TypeKeys {
    fn intern(&mut self, key: TypeKey) -> usize {
        let next = self.keys.len();
        *self.keys.entry(key).or_insert(next)
    }
    // Each written record has its own checker object. Share a specialization only
    // when the checker identifies the two representable records as the same type.
    fn record_key(&mut self, checker: &mut Checker, ty: P<Type>) -> usize {
        if let Some(&known) = self
            .records
            .iter()
            .find(|&&known| crate::check::same_unowned_primitive_record(checker, known, ty))
        {
            return self.key(checker, known);
        }
        self.records.push(ty);
        self.key(checker, ty)
    }

    fn key(&mut self, checker: &mut Checker, ty: P<Type>) -> usize {
        if let Some(&key) = self.by_type.get(&ty) {
            return key;
        }
        if !self.active.insert(ty) {
            // A recursive type has no finite tree spelling. Its authenticated checker
            // identity is the conservative key for the back edge.
            return self.intern(TypeKey::Leaf(ty));
        }
        let key = if ty.flags() == TypeFlags::Union {
            let mut members: Vec<_> = ty
                .types()
                .iter()
                .map(|member| self.key(checker, *member))
                .collect();
            members.sort_unstable();
            TypeKey::Union(members)
        } else if ty.flags() == TypeFlags::Object
            && ty.object_flags().intersects(ObjectFlags::Reference)
        {
            let arguments = type_arguments(checker, ty)
                .iter()
                .map(|argument| self.key(checker, *argument))
                .collect();
            TypeKey::Reference(ty.target().unwrap_or(ty), arguments)
        } else {
            TypeKey::Leaf(ty)
        };
        let key = self.intern(key);
        self.active.remove(&ty);
        self.by_type.insert(ty, key);
        key
    }
}
fn walk(node: P<Node>, nodes: &mut Vec<P<Node>>) {
    nodes.push(node);
    node.for_each_child(&mut |child| {
        walk(child, nodes);
        false
    });
}
pub(super) fn offset(node: P<Node>, source: &str) -> Result<u32> {
    Ok(tsrs_scanner::skip_trivia(
        source,
        node.global_pos()
            .context("generic node lacks source offset")?,
    ))
}
pub(super) fn canonical(checker: &mut Checker, symbol: P<Symbol>) -> P<Symbol> {
    if symbol.flags().contains(SymbolFlags::Alias) {
        checker.get_aliased_symbol(symbol)
    } else {
        symbol
    }
}
fn inside(node: P<Node>, declarations: &HashSet<P<Node>>) -> bool {
    let mut parent = node.parent();
    while let Some(node) = parent {
        if declarations.contains(&node) {
            return true;
        }
        parent = node.parent();
    }
    false
}
fn primitive(ty: P<Type>) -> Option<Primitive> {
    match ty.flags() {
        TypeFlags::String => Some(Primitive::String),
        TypeFlags::Number => Some(Primitive::Number),
        flags if flags.intersects(TypeFlags::Boolean) => Some(Primitive::Boolean),
        // Specialization copies the template per primitive; an object, array, union or literal
        // argument has no such copy here, so the caller looks for a written form instead.
        _ => None,
    }
}
/// Whether `node` is a written type argument that can be copied into a template as text: its
/// names resolve to the same declarations in the template's module scope, and no declaration
/// inside the template can capture them. A generic function resolves its written record or
/// function argument in the instance checker, while a generic class template only copies a
/// module-level name.
fn copyable(
    checker: &mut Checker,
    node: P<Node>,
    file: P<Node>,
    template: P<Node>,
    template_nodes: &[P<Node>],
    templates: &HashMap<P<Symbol>, SourceOffset>,
    allow_record: bool,
) -> bool {
    let mut parts = Vec::new();
    walk(node, &mut parts);
    let mut names = Vec::new();
    for part in parts {
        match part.kind() {
            Kind::TypeReference
            | Kind::ArrayType
            | Kind::UnionType
            | Kind::ParenthesizedType
            | Kind::NullKeyword
            | Kind::UndefinedKeyword
            | Kind::StringKeyword
            | Kind::NumberKeyword
            | Kind::BooleanKeyword
            | Kind::StringLiteral
            | Kind::NumericLiteral
            | Kind::BigIntLiteral
            | Kind::TrueKeyword
            | Kind::FalseKeyword
            | Kind::PrefixUnaryExpression
            | Kind::MinusToken
            | Kind::PlusToken => {}
            Kind::TypeLiteral
            | Kind::PropertySignature
            | Kind::MethodSignature
            | Kind::FunctionType
            | Kind::Parameter
            | Kind::VoidKeyword
                if allow_record => {}
            Kind::LiteralType => {}
            Kind::Identifier if tsrs_ast::is_declaration_name(part) => {}
            Kind::Identifier => {
                let Some(symbol) = checker.get_symbol_at_location_exported(part) else {
                    return false;
                };
                let top_level = symbol.flags().contains(SymbolFlags::Alias)
                    || symbol.declarations().iter().all(|declaration| {
                        tsrs_ast::get_source_file_of_node(*declaration)
                            .is_some_and(|f| f.as_node() != file)
                            || declaration.parent() == Some(file)
                    });
                // A generic template is replaced by its specializations. Only a checked
                // use can name its copy, so its name cannot be written as text.
                if !top_level || templates.contains_key(&canonical(checker, symbol)) {
                    return false;
                }
                names.push(part.text().to_owned());
            }
            _ => return false,
        }
    }
    !shadowed(&names, template, template_nodes)
}
/// Whether a declaration inside the template is named like one of `names`, which a copy of the
/// names into the template would then resolve to.
pub(super) fn shadowed(names: &[String], template: P<Node>, template_nodes: &[P<Node>]) -> bool {
    template_nodes.iter().any(|inner| {
        *inner != template
            && matches!(
                inner.kind(),
                Kind::ClassDeclaration
                    | Kind::InterfaceDeclaration
                    | Kind::TypeAliasDeclaration
                    | Kind::EnumDeclaration
                    | Kind::TypeParameter
            )
            && inner
                .name()
                .is_some_and(|name| names.iter().any(|used| used == name.text()))
    })
}
/// The text that writes an inferred type argument, and the names it uses: a non-generic class or
/// interface declared at the top of the module, a checked record alias for a function instance,
/// or an array of such a type. Other inferred types may have no written form to copy.
pub(super) type Inferred = (Spelling, Vec<String>);

pub(super) struct InferredTypes<'a> {
    templates: &'a HashMap<P<Symbol>, SourceOffset>,
    file: P<Node>,
    literals: PrimitiveLiteralWriter,
    cache: HashMap<(P<Type>, bool), Option<Inferred>>,
    active: HashSet<(P<Type>, bool)>,
}
impl<'a> InferredTypes<'a> {
    pub(super) fn new(
        checker: &mut Checker,
        file: P<Node>,
        nodes: &[P<Node>],
        templates: &'a HashMap<P<Symbol>, SourceOffset>,
    ) -> Self {
        Self {
            file,
            templates,
            literals: PrimitiveLiteralWriter::new(checker, file, nodes),
            cache: HashMap::default(),
            active: HashSet::default(),
        }
    }

    /// `get`, and `instances` says whether an instantiation of a generic class may be written
    /// (only the arguments of per-instance function copies are: the text itself has no copy).
    pub(super) fn get_with(
        &mut self,
        checker: &mut Checker,
        ty: P<Type>,
        instances: bool,
    ) -> Option<Inferred> {
        if let Some(result) = self.cache.get(&(ty, instances)) {
            return result.clone();
        }
        if !self.active.insert((ty, instances)) {
            return None;
        }
        let result = self.inferred_text(checker, ty, instances);
        self.active.remove(&(ty, instances));
        self.cache.insert((ty, instances), result.clone());
        result
    }

    /// An instantiation of a generic class declared at the top of the module, written with the
    /// class's name and the arguments it is written with: each a primitive or a type this writes.
    pub(super) fn instantiation(&mut self, checker: &mut Checker, ty: P<Type>) -> Option<Inferred> {
        self.reference(checker, ty, Kind::ClassDeclaration)
    }

    fn reference(&mut self, checker: &mut Checker, ty: P<Type>, kind: Kind) -> Option<Inferred> {
        if ty.flags() != TypeFlags::Object {
            return None;
        }
        let target = ty.target().filter(|&target| {
            target != ty && ty.object_flags().intersects(ObjectFlags::Reference)
        })?;
        let symbol = target.symbol()?;
        let [declaration] = symbol.declarations() else {
            return None;
        };
        if declaration.kind() != kind
            || declaration.parent() != Some(self.file)
            || !self.templates.contains_key(&symbol)
        {
            return None;
        }
        let name = declaration.name()?.text().to_owned();
        let mut names = vec![name.clone()];
        let mut parts = vec![Spelling::from(format!("{name}<"))];
        for (position, &argument) in type_arguments(checker, ty).to_vec().iter().enumerate() {
            if position > 0 {
                parts.push(", ".into());
            }
            if let Some(primitive) = primitive(argument) {
                parts.push(primitive.spelling().into());
            } else if argument.flags() == TypeFlags::Object
                && argument.target().is_some_and(|target| target != argument)
                && super::library_array(checker, argument).is_none()
            {
                // Why refused: the specialization of the inner instantiation is the template's
                // own business, and the text of the outer one would still name the template.
                return None;
            } else {
                let (text, used) = self.get_with(checker, argument, true)?;
                parts.push(text);
                names.extend(used);
            }
        }
        parts.push(">".into());
        Some((Spelling::concat(parts), names))
    }

    /// A module-level type alias of a directly authored record, authenticated by the inferred
    /// type's own alias and literal declaration. A specialization may write the alias only if
    /// its text names the exact declared type, not a structurally similar
    /// type or a text guessed from its members.
    fn record_alias(&self, checker: &mut Checker, ty: P<Type>) -> Option<Inferred> {
        if !ty.object_flags().intersects(ObjectFlags::Anonymous) {
            return None;
        }
        let alias = ty.alias()?;
        if !alias.type_arguments().is_empty() {
            return None;
        }
        let symbol = alias.symbol()?;
        if !symbol.flags().intersects(SymbolFlags::TypeAlias) {
            return None;
        }
        let [declaration] = symbol.declarations() else {
            return None;
        };
        if declaration.kind() != Kind::TypeAliasDeclaration
            || declaration.parent() != Some(self.file)
            || !declaration.type_parameters().is_empty()
        {
            return None;
        }
        let mut annotation = declaration.type_node()?;
        while annotation.kind() == Kind::ParenthesizedType {
            annotation = annotation.as_parenthesized_type_node().type_();
        }
        let [literal] = ty.symbol()?.declarations() else {
            return None;
        };
        if annotation.kind() != Kind::TypeLiteral || *literal != annotation {
            return None;
        }
        let name = declaration.name()?;
        if checker.get_symbol_at_location_exported(name) != Some(symbol)
            || checker.get_declared_type_of_symbol_exported(symbol) != ty
            || !self.literals.writable(checker, ty)
        {
            return None;
        }
        Some((name.text().into(), vec![name.text().to_owned()]))
    }

    fn inferred_text(
        &mut self,
        checker: &mut Checker,
        ty: P<Type>,
        instances: bool,
    ) -> Option<Inferred> {
        let file = self.file;
        if ty.flags() != TypeFlags::Object {
            return None;
        }
        if !ty.object_flags().intersects(ObjectFlags::Reference)
            && let Some(text) = self.literals.write(checker, ty)
        {
            return Some((text, Vec::new()));
        }
        if ty.object_flags().intersects(ObjectFlags::Reference) {
            let array = super::library_array(checker, ty) == Some(false);
            if array {
                let [element] = type_arguments(checker, ty) else {
                    return None;
                };
                let (text, names) = self.get_with(checker, *element, instances)?;
                return Some((Spelling::concat([text, "[]".into()]), names));
            }
        }
        if instances && let Some(instance) = self.instantiation(checker, ty) {
            return Some(instance);
        }
        if instances && let Some(alias) = self.record_alias(checker, ty) {
            return Some(alias);
        }
        let symbol = ty.symbol()?;
        let declarations = symbol.declarations();
        let [declaration] = declarations else {
            return None;
        };
        let name = declaration.name()?;
        let plain = matches!(
            declaration.kind(),
            Kind::ClassDeclaration | Kind::InterfaceDeclaration
        ) && declaration.parent() == Some(file)
            && declaration.type_parameters().is_empty()
            && !self.templates.contains_key(&symbol);
        plain.then(|| (name.text().into(), vec![name.text().to_owned()]))
    }
}
/// The primitive an inferred type argument stands for: the `3` an argument is inferred from is
/// `number`, as the specialization takes it and the rewritten source is checked again.
fn widened(ty: P<Type>) -> Option<Primitive> {
    match ty.flags() {
        flags if flags.intersects(TypeFlags::StringLiteral) => Some(Primitive::String),
        flags if flags.intersects(TypeFlags::NumberLiteral) => Some(Primitive::Number),
        flags if flags.intersects(TypeFlags::BooleanLiteral) => Some(Primitive::Boolean),
        _ => primitive(ty),
    }
}
/// The type arguments of `ty` when it is a reference to a generic type, such as `Array<number>`;
/// none for any other type, which the checker does not accept the question for.
pub(super) fn type_arguments(checker: &mut Checker, ty: P<Type>) -> &'static [P<Type>] {
    if ty.flags() == TypeFlags::Object && ty.object_flags().intersects(ObjectFlags::Reference) {
        typeudon_frontend_registration::type_arguments(checker, ty)
    } else {
        &[]
    }
}
fn write_literal_union(ty: P<Type>) -> String {
    let mut text = String::new();
    for (index, member) in ty.types().iter().enumerate() {
        if index > 0 {
            text.push_str(" | ");
        }
        match member.as_literal_type().value() {
            Some(tsrs_checker::LiteralValue::String(value)) => {
                text.push('"');
                for character in value.chars() {
                    match character {
                        '"' | '\\' => {
                            text.push('\\');
                            text.push(character);
                        }
                        character
                            if character.is_control()
                                || matches!(character, '\u{2028}' | '\u{2029}') =>
                        {
                            text.push_str(&format!("\\u{:04x}", character as u32));
                        }
                        character => text.push(character),
                    }
                }
                text.push('"');
            }
            Some(tsrs_checker::LiteralValue::Number(value)) => text.push_str(&value.to_string()),
            _ => unreachable!("finite_literal_union admits string and number literals only"),
        }
    }
    text
}
fn member_name(node: P<Node>) -> Option<P<Node>> {
    if node.kind() == Kind::PropertyAccessExpression {
        Some(node.as_property_access_expression().name())
    } else {
        node.name()
    }
}
/// Type-checks `source` as the one module of a program and hands `body` the checker and the nodes
/// of the module.
pub(super) fn session<R>(
    source: &str,
    body: impl FnOnce(&OwnedProgram, &mut Checker, P<Node>, &[P<Node>]) -> Result<R>,
) -> Result<R> {
    open_session(source, body)
}

fn open_session<R>(
    source: &str,
    body: impl FnOnce(&OwnedProgram, &mut Checker, P<Node>, &[P<Node>]) -> Result<R>,
) -> Result<R> {
    // The generic copies are made before the library lowerings, so this check admits what the
    // other checks of that text do.
    let (program, verdict) =
        crate::check::WrittenContext::BeforeLibraryLowering.fresh_checked_program(source);
    (|| {
        let context = &program.context;
        if !verdict.messages.is_empty() {
            return Err(crate::check::TypeScriptDiagnostics::listing(
                verdict.span,
                &verdict.messages,
                &verdict,
            )
            .into());
        }
        let file = program
            .get_source_file(&typeudon_frontend_registration::check::input_path())
            .context("generic source missing")?;
        let mut checker = program.get_type_checker_for_file(context, file);
        let mut nodes = Vec::new();
        walk(file.as_node(), &mut nodes);
        body(&program, &mut checker, file.as_node(), &nodes)
    })()
}
/// The generic interfaces that a class implements, and those that an interface it implements
/// extends, as the checker binds the names. The same set as `view_templates` of the syntax, less a
/// name that resolves elsewhere.
fn view_templates(checker: &mut Checker, nodes: &[P<Node>]) -> HashSet<P<Node>> {
    let mut found: HashSet<P<Node>> = HashSet::default();
    let mut pending: Vec<P<Node>> = Vec::new();
    let resolve = |checker: &mut Checker, references: &[P<Node>], pending: &mut Vec<P<Node>>| {
        for reference in references {
            let name = match reference.kind() {
                Kind::ExpressionWithTypeArguments => {
                    reference.as_expression_with_type_arguments().expression()
                }
                Kind::TypeReference => reference.as_type_reference_node().type_name(),
                _ => continue,
            };
            if name.kind() != Kind::Identifier {
                continue;
            }
            if let Some(symbol) = checker.get_symbol_at_location_exported(name)
                && let [declaration] = canonical(checker, symbol).declarations()
                && declaration.kind() == Kind::InterfaceDeclaration
            {
                pending.push(*declaration);
            }
        }
    };
    for &node in nodes {
        if node.kind() != Kind::ClassDeclaration {
            continue;
        }
        for clause in node
            .as_class_declaration()
            .heritage_clauses()
            .into_iter()
            .flat_map(|clauses| clauses.nodes().to_vec())
        {
            if clause.as_heritage_clause().token() == Kind::ImplementsKeyword {
                resolve(
                    checker,
                    clause.as_heritage_clause().types().nodes(),
                    &mut pending,
                );
            }
        }
    }
    // Every interface reached is walked, a plain one as well: a plain interface a class
    // implements may extend a generic one.
    let functions: HashSet<P<Node>> = nodes
        .iter()
        .copied()
        .filter(|node| {
            node.kind() == Kind::FunctionDeclaration && !node.type_parameters().is_empty()
        })
        .collect();
    if !functions.is_empty() {
        for &node in nodes {
            if node.kind() != Kind::Identifier
                || !std::iter::successors(node.parent(), |parent| parent.parent())
                    .any(|ancestor| functions.contains(&ancestor))
            {
                continue;
            }
            let Some(symbol) = checker.get_symbol_at_location_exported(node) else {
                continue;
            };
            if let [declaration] = canonical(checker, symbol).declarations()
                && declaration.kind() == Kind::InterfaceDeclaration
                && !declaration.type_parameters().is_empty()
            {
                pending.push(*declaration);
            }
        }
    }
    let mut seen: HashSet<P<Node>> = HashSet::default();
    while let Some(interface) = pending.pop() {
        if !seen.insert(interface) {
            continue;
        }
        if !interface.type_parameters().is_empty() {
            found.insert(interface);
        }
        for clause in interface
            .as_interface_declaration()
            .heritage_clauses()
            .into_iter()
            .flat_map(|clauses| clauses.nodes().to_vec())
        {
            resolve(
                checker,
                clause.as_heritage_clause().types().nodes(),
                &mut pending,
            );
        }
    }
    found
}
/// The written arguments and the key of one use, or `None` where an interface named in a heritage clause cannot be written.
#[allow(clippy::too_many_arguments)]
fn write_arguments(
    checker: &mut Checker,
    source: &str,
    file: P<Node>,
    plan: &mut Plan,
    template: SourceOffset,
    parent: P<Node>,
    declaration: P<Node>,
    template_nodes: &[P<Node>],
    symbols: &HashMap<P<Symbol>, SourceOffset>,
    types: &[(P<Type>, bool)],
    inferred: bool,
    written: &[P<Node>],
    literal_arguments: &mut HashMap<P<Type>, Argument>,
    inferred_arguments: &mut InferredTypes<'_>,
    type_keys: &mut TypeKeys,
) -> Result<Option<(Vec<Argument>, Vec<ArgumentKey>)>> {
    let function = declaration.kind() == Kind::FunctionDeclaration;
    let mut arguments = Vec::new();
    let mut key_parts = Vec::new();
    for (position, (ty, keep)) in types.iter().enumerate() {
        if *keep {
            let argument = literal_arguments.entry(*ty).or_insert_with(|| {
                let text = if ty.flags().intersects(TypeFlags::Union) {
                    // Why not the checker's printer: it elides the members of a
                    // long union as `... N more ...`, which is no type.
                    Arc::from(write_literal_union(*ty))
                } else {
                    Arc::from(crate::check::full_type_text(checker, *ty))
                };
                let key = if ty.flags().intersects(TypeFlags::StringLiteral) {
                    match ty.as_literal_type().value() {
                        Some(tsrs_checker::LiteralValue::String(value))
                            if is_identifier_name(value) =>
                        {
                            Some(Arc::from(value))
                        }
                        _ => None,
                    }
                } else {
                    None
                };
                Argument::Literal { text, key }
            });
            let Argument::Literal { text, key } = argument else {
                unreachable!("cached literal argument")
            };
            arguments.push(Argument::Literal {
                text: text.clone(),
                key: key.clone(),
            });
            key_parts.push(ArgumentKey::Literal(text.clone()));
            continue;
        }
        let primitive = if inferred {
            widened(*ty)
        } else {
            primitive(*ty)
        };
        if let Some(primitive) = primitive {
            arguments.push(Argument::Primitive(primitive));
            key_parts.push(ArgumentKey::Primitive(primitive));
            continue;
        }
        let record = declaration.kind() == Kind::ClassDeclaration
            && crate::check::is_unowned_primitive_record(checker, *ty);
        let text = if inferred {
            inferred_arguments
                .get_with(checker, *ty, function)
                .filter(|(_, names)| !shadowed(names, declaration, template_nodes))
                .map(|(text, _)| {
                    // Why after the text: writing it is what the budget reserves first.
                    let writable = inferred_arguments.literals.writable(checker, *ty);
                    Argument::Written(text, writable)
                })
        } else {
            let node = written[position];
            if record
                && node.kind() == Kind::TypeLiteral
                && let Some(spelling) = inferred_arguments.literals.write(checker, *ty)
                && inferred_arguments.literals.writable(checker, *ty)
            {
                Some(Argument::Written(spelling, true))
            } else if ty.flags().intersects(TypeFlags::Object | TypeFlags::Union)
                && copyable(
                    checker,
                    node,
                    file,
                    declaration,
                    template_nodes,
                    symbols,
                    function,
                )
            {
                let start = offset(node, source)? as usize;
                let end = node
                    .global_end()
                    .context("generic type argument lacks source offset")?
                    as usize;
                Some(Argument::Source(Span::new(start as u32, end as u32)))
            } else if declaration.kind() == Kind::InterfaceDeclaration
                && node.kind() == Kind::TypeReference
                && let Some((text, names)) =
                    inferred_arguments.reference(checker, *ty, Kind::InterfaceDeclaration)
                && !shadowed(&names, declaration, template_nodes)
                && let Some(binding) = checker
                    .get_symbol_at_location_exported(node.as_type_reference_node().type_name())
                && Some(canonical(checker, binding))
                    == ty.target().and_then(|target| target.symbol())
            {
                Some(Argument::Nested(text, SourceOffset(offset(node, source)?)))
            } else if function && ty.flags() == TypeFlags::Object {
                // Why spelled by the checker: a written instantiation of a template names a class
                // the specialization replaces, so no copy can write the source text.
                inferred_arguments
                    .instantiation(checker, *ty)
                    .filter(|(_, names)| !shadowed(names, declaration, template_nodes))
                    .map(|(text, _)| {
                        let writable = inferred_arguments.literals.writable(checker, *ty);
                        Argument::Written(text, writable)
                    })
            } else {
                None
            }
        };
        let Some(argument) = text else {
            if (parent.kind() == Kind::ExpressionWithTypeArguments
                || parent
                    .parent()
                    .is_some_and(|clause| clause.kind() == Kind::HeritageClause))
                && declaration.kind() == Kind::InterfaceDeclaration
            {
                plan.unwritable.insert(template);
                return Ok(None);
            }
            typeudon_hir::bail_unsupported!(
                "generic class or function type arguments must be string, number, boolean, or an object, array or union type written with module-level names (an inferred one must be a class, an interface or an array of them); another type argument is unsupported"
            );
        };
        arguments.push(argument);
        let key = if record {
            type_keys.record_key(checker, *ty)
        } else {
            type_keys.key(checker, *ty)
        };
        key_parts.push(ArgumentKey::Object(key));
    }
    Ok(Some((arguments, key_parts)))
}

/// The type arguments one use of a template passes.
#[allow(clippy::too_many_arguments)]
fn template_arguments(
    checker: &mut Checker,
    plan: &Plan,
    template: SourceOffset,
    node: P<Node>,
    parent: P<Node>,
    call: P<Node>,
    function: bool,
    method: bool,
    declaration: P<Node>,
) -> Result<Vec<(P<Type>, bool)>> {
    Ok(if function || method {
        typeudon_hir::ensure_supported!(
            method || (parent.kind() == Kind::CallExpression && parent.expression() == Some(node)),
            "a generic function is called by name: as a value it has no specialization"
        );
        generic_arguments(checker, call, declaration)?
    } else {
        typeudon_hir::ensure_supported!(
            (parent.kind() == Kind::NewExpression && parent.expression() == Some(node))
                    || (parent.kind() == Kind::TypeReference
                        && parent.as_type_reference_node().type_name() == node)
                    // A class is named by its `implements` clause only when it is an interface.
                    || (parent.kind() == Kind::ExpressionWithTypeArguments
                        && parent.as_expression_with_type_arguments().expression() == node
                        && declaration.kind() == Kind::InterfaceDeclaration),
            "generic constructor values, reflection and non-instantiated references unsupported"
        );
        let arguments = parent.type_arguments();
        let count = plan.templates[&template].parameters;
        if arguments.len() == count {
            arguments
                .iter()
                .map(|node| (checker.get_type_from_type_node_exported(*node), false))
                .collect()
        } else {
            // The checker fills an omitted argument from its default, or infers it
            // from the constructor call; one it cannot fix is `unknown`, which no
            // specialization takes.
            let ty = if parent.kind() == Kind::NewExpression {
                checker.get_type_at_location(parent)
            } else {
                checker.get_type_from_type_node_exported(parent)
            };
            let given = type_arguments(checker, ty);
            typeudon_hir::ensure_supported!(
                given.len() >= count,
                "generic classes require explicit concrete type arguments"
            );
            given[..count].iter().map(|ty| (*ty, false)).collect()
        }
    })
}

/// `ty` as a type argument of a call inside the generic function `outer`.
fn nested_type(
    checker: &mut Checker,
    file: P<Node>,
    ty: P<Type>,
    outer: SourceOffset,
    parameter_symbols: &HashMap<P<Symbol>, (SourceOffset, usize)>,
) -> Option<Ty> {
    if let Some(primitive) = primitive(ty) {
        return Some(Ty::Text(primitive.spelling().to_owned()));
    }
    let flags = ty.flags();
    if flags
        .intersects(TypeFlags::StringLiteral | TypeFlags::NumberLiteral | TypeFlags::BooleanLiteral)
        && !flags.intersects(TypeFlags::EnumLiteral)
    {
        return Some(Ty::Text(crate::check::full_type_text(checker, ty)));
    }
    let flags = ty.flags();
    if flags.intersects(TypeFlags::TypeParameter) {
        let (template, index) = *parameter_symbols.get(&ty.symbol()?)?;
        return (template == outer).then_some(Ty::Parameter(index));
    }
    if flags.intersects(TypeFlags::Union) {
        let members = ty
            .types()
            .to_vec()
            .into_iter()
            .map(|member| nested_type(checker, file, member, outer, parameter_symbols))
            .collect::<Option<Vec<_>>>()?;
        return Some(Ty::Union(members));
    }
    if checker.is_array_type_exported(ty) {
        let [element] = typeudon_frontend_registration::type_arguments(checker, ty) else {
            return None;
        };
        let element = *element;
        return Some(Ty::Array(Box::new(nested_type(
            checker,
            file,
            element,
            outer,
            parameter_symbols,
        )?)));
    }
    if flags.intersects(TypeFlags::Object)
        && ty.object_flags().intersects(ObjectFlags::ClassOrInterface)
        && ty.target().is_none_or(|target| target == ty)
    {
        let declaration = match ty.symbol()?.declarations() {
            [declaration] => *declaration,
            _ => return None,
        };
        return (declaration.parent() == Some(file)
            && matches!(
                declaration.kind(),
                Kind::ClassDeclaration | Kind::InterfaceDeclaration
            )
            && declaration.type_parameters().is_empty())
        .then(|| {
            declaration
                .name()
                .map(|name| Ty::Text(name.text().to_owned()))
        })
        .flatten();
    }
    None
}

fn note_parameter_reference(
    plan: &mut Plan,
    source: &str,
    node: P<Node>,
    template: SourceOffset,
    parameter: usize,
) -> Result<()> {
    if node
        .parent()
        .is_some_and(|parent| parent.kind() == Kind::TypeParameter && parent.name() == Some(node))
    {
        return Ok(());
    }
    let start = offset(node, source)?;
    let end = node
        .global_end()
        .context("type parameter reference lacks end")?;
    plan.parameter_references
        .entry(template)
        .or_default()
        .push((start, end, parameter));
    Ok(())
}

fn enclosing_declaration(node: P<Node>, declarations: &HashSet<P<Node>>) -> Option<P<Node>> {
    let mut holder = node.parent();
    while let Some(candidate) = holder
        && !declarations.contains(&candidate)
    {
        holder = candidate.parent();
    }
    holder
}

fn template_reference_name(node: P<Node>, source: &str) -> Result<(u32, u32)> {
    Ok((
        offset(node, source)?,
        node.global_end().context("template name lacks end")?,
    ))
}

#[allow(clippy::too_many_arguments)]
fn function_template_use(
    checker: &mut Checker,
    plan: &mut Plan,
    source: &str,
    file: P<Node>,
    node: P<Node>,
    parent: P<Node>,
    template: SourceOffset,
    declarations: &HashSet<P<Node>>,
    by_declaration: &HashMap<P<Node>, SourceOffset>,
    parameter_symbols: &HashMap<P<Symbol>, (SourceOffset, usize)>,
) -> Result<bool> {
    let referenced = &plan.templates[&template];
    if referenced.function || referenced.method {
        return Ok(false);
    }
    let Some(holder) = enclosing_declaration(node, declarations) else {
        return Ok(false);
    };
    let Some(outer) = by_declaration.get(&holder).copied() else {
        return Ok(false);
    };
    let parent_kind = parent.kind();
    let is_type =
        parent_kind == Kind::TypeReference && parent.as_type_reference_node().type_name() == node;
    let is_new =
        parent_kind == Kind::NewExpression && parent.as_new_expression().expression() == node;
    let is_heritage = parent_kind == Kind::ExpressionWithTypeArguments
        && parent.as_expression_with_type_arguments().expression() == node;
    if !(is_type || is_new || is_heritage) || parent.type_arguments().len() != referenced.parameters
    {
        // A reference without written arguments or through another shape is not a template
        // specialization; the caller's nested-use scan decides whether it is refused.
        return Ok(false);
    }
    if template == outer && holder.kind() != Kind::InterfaceDeclaration {
        typeudon_hir::bail_unsupported!(
            "recursive or nested generic class specialization unsupported"
        );
    }
    let name = template_reference_name(node, source)?;
    let reference = if is_type {
        TemplateReference::Type { name }
    } else if is_new {
        TemplateReference::New { name }
    } else {
        TemplateReference::Heritage { name }
    };
    let ty = if is_type || is_heritage {
        checker.get_type_from_type_node_exported(parent)
    } else {
        checker.get_type_at_location(parent)
    };
    let given = type_arguments(checker, ty);
    if given.len() != referenced.parameters {
        typeudon_hir::bail_unsupported!(
            "a generic template's reference to a generic class or interface requires all its type arguments"
        );
    }
    let arguments = given
        .iter()
        .map(|&argument| nested_type(checker, file, argument, outer, parameter_symbols))
        .collect::<Option<Vec<_>>>()
        .ok_or_else(|| {
            typeudon_hir::Unsupported::reject(
                "a generic template's type argument for a generic class or interface has no writable form"
                    .to_string(),
            )
        })?;
    if template == outer {
        // Only an interface naming itself with its own parameters is the same specialization.
        let own_parameters = arguments.len() == referenced.parameters
            && arguments.iter().enumerate().all(|(index, argument)| {
                matches!(argument, Ty::Parameter(parameter) if *parameter == index)
            });
        typeudon_hir::ensure_supported!(
            own_parameters && holder.kind() == Kind::InterfaceDeclaration,
            "recursive or nested generic class specialization unsupported"
        );
    }
    let use_offset = SourceOffset(offset(parent, source)?);
    let use_kind = if is_new {
        typeudon_frontend_registration::check::InstanceUseKind::NewExpression
    } else if is_heritage {
        typeudon_frontend_registration::check::InstanceUseKind::Heritage
    } else {
        typeudon_frontend_registration::check::InstanceUseKind::TypeReference
    };
    plan.template_uses.push(TemplateUse {
        outer,
        template,
        reference,
        arguments,
        use_offset,
        use_kind,
    });
    Ok(true)
}

/// Records what a template named inside a generic function is named by: a call, with the types
/// it gives the callee, or anything else.
#[allow(clippy::too_many_arguments)]
fn note_nested_call(
    checker: &mut Checker,
    plan: &mut Plan,
    source: &str,
    file: P<Node>,
    node: P<Node>,
    parent: P<Node>,
    template: SourceOffset,
    declarations: &HashSet<P<Node>>,
    by_declaration: &HashMap<P<Node>, SourceOffset>,
    declaration_nodes: &HashMap<SourceOffset, P<Node>>,
    parameter_symbols: &HashMap<P<Symbol>, (SourceOffset, usize)>,
) -> Result<()> {
    let mut holder = node.parent();
    while let Some(candidate) = holder
        && !declarations.contains(&candidate)
    {
        holder = candidate.parent();
    }
    let outer = holder.and_then(|holder| by_declaration.get(&holder).copied());
    let callee = &plan.templates[&template];
    let method_direct = callee.method
        && parent.kind() == Kind::PropertyAccessExpression
        && parent.as_property_access_expression().name() == node
        && parent.parent().is_some_and(|call| {
            call.kind() == Kind::CallExpression && call.expression() == Some(parent)
        });
    let function_direct = callee.function
        && !callee.method
        && parent.kind() == Kind::CallExpression
        && parent.expression() == Some(node);
    let Some(outer) = outer.filter(|_| method_direct || function_direct) else {
        plan.nested_other.insert(template);
        return Ok(());
    };
    let call = if method_direct {
        parent.parent().unwrap()
    } else {
        parent
    };
    let arguments = generic_arguments(checker, call, declaration_nodes[&template])
        .ok()
        .and_then(|types| {
            types
                .into_iter()
                .map(|(ty, literal)| {
                    // Why not for a method: its copy is written from these types alone, so a
                    // literal the constraint needs is written as the literal.
                    if literal && !method_direct {
                        return None;
                    }
                    nested_type(checker, file, ty, outer, parameter_symbols)
                })
                .collect::<Option<Vec<_>>>()
        });
    if method_direct {
        plan.nested_method_calls.push(NestedMethodCall {
            outer,
            callee: template,
            member: SourceOffset(offset(node, source)?),
            arguments,
        });
    } else {
        plan.nested_calls.push(NestedCall {
            outer,
            callee: template,
            call: SourceOffset(offset(parent, source)?),
            arguments,
        });
    }
    Ok(())
}

/// Records a template named inside a template; a method use must be a direct call even then.
#[allow(clippy::too_many_arguments)]
fn nested_use(
    checker: &mut Checker,
    plan: &mut Plan,
    node: P<Node>,
    parent: P<Node>,
    template: SourceOffset,
    declaration: P<Node>,
    function: bool,
    parameter_symbols: &HashMap<P<Symbol>, (SourceOffset, usize)>,
) -> Result<()> {
    // A method use must be a direct call even when the enclosing template is
    // never instantiated. Its argument types, though, are only concrete once
    // that template has been expanded and its copy checked in the next round.
    let own = inside(node, &HashSet::from_iter([declaration]));
    // An interface that names itself with its own parameters, in the order they are
    // declared, is the same specialization; any other instantiation of it would be
    // a different one, which a copy cannot name.
    if own
        && declaration.kind() == Kind::InterfaceDeclaration
        && parent.kind() == Kind::TypeReference
        && parent.as_type_reference_node().type_name() == node
        && parent.type_arguments().len() == plan.templates[&template].parameters
        && parent
            .type_arguments()
            .iter()
            .enumerate()
            .all(|(index, argument)| {
                argument.kind() == Kind::TypeReference
                    && checker
                        .get_symbol_at_location_exported(
                            argument.as_type_reference_node().type_name(),
                        )
                        .and_then(|symbol| parameter_symbols.get(&symbol))
                        == Some(&(template, index))
            })
    {
        return Ok(());
    }
    typeudon_hir::ensure_supported!(
        !own || function,
        "recursive or nested generic class specialization unsupported"
    );
    plan.nested.insert(template);
    if !own {
        plan.deferred.insert(template);
    }
    Ok(())
}

/// A type parameter named at `node` gives its template a substitution, and `Object` reflection of a generic instance is refused.
#[allow(clippy::too_many_arguments)]
fn note_reference(
    checker: &mut Checker,
    source: &str,
    file: P<Node>,
    node: P<Node>,
    plan: &mut Plan,
    parameter_names: &HashSet<String>,
    parameter_symbols: &HashMap<P<Symbol>, (SourceOffset, usize)>,
    symbols: &HashMap<P<Symbol>, SourceOffset>,
) -> Result<()> {
    if node.kind() == Kind::TypeReference {
        let name = node.as_type_reference_node().type_name();
        // Why the spelling is compared first: a type parameter is only ever named by its
        // own name, and the checker answers each question by lazy checking.
        if (name.kind() != Kind::Identifier || parameter_names.contains(name.text()))
            && let Some(symbol) = checker.get_symbol_at_location_exported(name)
            && let Some(&(template, parameter)) = parameter_symbols.get(&symbol)
        {
            plan.templates
                .get_mut(&template)
                .unwrap()
                .substitutions
                .insert(SourceOffset(offset(node, source)?), parameter);
        }
    }
    if node.kind() == Kind::PropertyAccessExpression {
        let member = node.as_property_access_expression();
        if checker
            .get_symbol_at_location_exported(member.name())
            .is_some_and(|symbol| {
                symbol.name() == OBJECT_CONSTRUCTOR
                    && symbol.declarations().iter().all(|declaration| {
                        tsrs_ast::get_source_file_of_node(*declaration)
                            .is_some_and(|owner| owner.as_node() != file)
                    })
            })
        {
            let ty = checker.get_type_at_location(member.expression());
            let candidates = if ty.flags() == TypeFlags::Union {
                ty.types().to_vec()
            } else {
                vec![ty]
            };
            typeudon_hir::ensure_supported!(
                !candidates.into_iter().any(|ty| ty
                    .target()
                    .unwrap_or(ty)
                    .symbol()
                    .is_some_and(|symbol| symbols.contains_key(&symbol))),
                "generic instance constructor reflection unsupported"
            );
        }
    }
    Ok(())
}

/// Refuses every way to reach a generic method other than a call that is rewritten.
fn refuse_method_reaches(
    checker: &mut Checker,
    nodes: &[P<Node>],
    written: &[P<Node>],
    symbols: &HashMap<P<Symbol>, SourceOffset>,
    by_declaration: &HashMap<P<Node>, SourceOffset>,
    method_classes: &HashMap<String, HashSet<P<Node>>>,
) -> Result<()> {
    if method_classes.is_empty() {
        return Ok(());
    }
    let mut calls = CalledBodies::default();
    let mut may_reach = |checker: &mut Checker, receiver: Option<P<Node>>, key: &str| {
        method_classes
            .get(key)
            .is_some_and(|classes| calls.may_hold_instance(checker, written, receiver, classes))
    };
    for &node in nodes {
        match node.kind() {
            Kind::ClassExpression => typeudon_hir::bail_unsupported!(
                "a class expression beside a generic method is unsupported: it may extend a class that has one"
            ),
            Kind::ElementAccessExpression => {
                let access = node.as_element_access_expression();
                let key = access.argument_expression();
                typeudon_hir::ensure_supported!(
                    !tsrs_ast::is_string_literal_like(key)
                        || !may_reach(checker, Some(access.expression()), key.text()),
                    "a generic method cannot be reached through a literal key"
                );
            }
            Kind::BindingElement => {
                let receiver = binding_receiver(node);
                let reaches = match binding_source(node) {
                    BindingSource::Position | BindingSource::ArrayRest => false,
                    BindingSource::Key(key) => may_reach(checker, receiver, key.text()),
                    BindingSource::Unknown | BindingSource::ObjectRest(_) => method_classes
                        .keys()
                        .any(|key| may_reach(checker, receiver, key)),
                };
                typeudon_hir::ensure_supported!(
                    !reaches,
                    "a generic method cannot be read by a destructuring pattern"
                );
            }
            Kind::BinaryExpression
                if node.as_binary_expression().operator_token().kind() == Kind::InKeyword =>
            {
                let left = node.as_binary_expression().left();
                typeudon_hir::ensure_supported!(
                    !tsrs_ast::is_string_literal_like(left)
                        || !may_reach(
                            checker,
                            Some(node.as_binary_expression().right()),
                            left.text()
                        ),
                    "a presence test of a generic method is unsupported: specialization replaces the method"
                );
            }
            Kind::PropertyAccessExpression | Kind::PropertySignature | Kind::MethodSignature
                if method_classes
                    .contains_key(&plain_name(member_name(node)).unwrap_or_default()) =>
            {
                let name = member_name(node).context("a member lacks a name")?;
                let symbol = checker.get_symbol_at_location_exported(name);
                // Only a direct reference to the method can be rewritten at its call.
                let own = symbol.is_some_and(|symbol| {
                    symbols.contains_key(&symbol)
                        || matches!(symbol.declarations(), [declaration]
                                if by_declaration.contains_key(declaration))
                });
                typeudon_hir::ensure_supported!(
                    own || tsrs_ast::is_property_access_expression(node)
                        && !may_reach(checker, node.expression(), name.text()),
                    "a generic method is reached through an interface, an object type or a union, which specialization cannot follow"
                );
            }
            _ => {}
        }
    }
    Ok(())
}

/// Refuses a template declaration whose shape specialization cannot replace.
fn check_template_declaration(
    checker: &mut Checker,
    file: P<Node>,
    nodes: &[P<Node>],
    declaration: P<Node>,
    method_classes: &mut HashMap<String, HashSet<P<Node>>>,
) -> Result<()> {
    let method = declaration.kind() == Kind::MethodDeclaration;
    let function = declaration.kind() == Kind::FunctionDeclaration;
    if method {
        let class = declaration.parent().filter(|class| {
            class.kind() == Kind::ClassDeclaration
                && class.parent() == Some(file)
                && class.type_parameters().is_empty()
        });
        let class = class.ok_or_else(|| {
            typeudon_hir::Unsupported::reject(
                "generic methods require an ordinary class declared directly in the module",
            )
        })?;
        let descendants = typeudon_frontend_registration::check::inheritance::with_descendants(
            checker, nodes, class,
        );
        let implements = class
            .as_class_declaration()
            .heritage_clauses()
            .is_some_and(|clauses| {
                clauses
                    .nodes()
                    .iter()
                    .any(|clause| clause.as_heritage_clause().token() == Kind::ImplementsKeyword)
            });
        let text = plain_name(declaration.name());
        // A call through the base class or one of its interfaces reaches the member the
        // specialization does not replace when an ancestor also has the name.
        let chain = typeudon_frontend_registration::check::inheritance::chain(checker, class);
        let ancestors = &chain[1..];
        let inherited = ancestors.iter().any(|ancestor| {
            let implements = ancestor
                .as_class_declaration()
                .heritage_clauses()
                .is_some_and(|clauses| {
                    clauses.nodes().iter().any(|clause| {
                        clause.as_heritage_clause().token() == Kind::ImplementsKeyword
                    })
                });
            implements
                || ancestor
                    .as_class_declaration()
                    .members()
                    .nodes()
                    .iter()
                    .any(|member| plain_name(member.name()) == text)
        });
        // A call through the base class or an interface reaches a member that the
        // specialization does not replace, so a generic method that a subclass
        // redeclares or that an interface could name is refused. The method is replaced
        // by its specializations, so a presence test on its class would change its
        // answer; `in` on such a class is refused where it is found.
        typeudon_hir::ensure_supported!(
            declaration.body().is_some()
                && declaration
                    .name()
                    .is_some_and(|name| name.kind() == Kind::Identifier)
                && !implements
                && !inherited
                && !declaration.modifier_flags().intersects(
                    ModifierFlags::Abstract
                        | ModifierFlags::Ambient
                        | ModifierFlags::Static
                        | ModifierFlags::Override
                )
                && declaration.decorators().is_empty()
                && !nodes.iter().any(|other| {
                    // A method, property, accessor or constructor parameter property
                    // of a subclass replaces the member the call reaches.
                    let owner = match other.kind() {
                        Kind::MethodDeclaration
                        | Kind::PropertyDeclaration
                        | Kind::GetAccessor
                        | Kind::SetAccessor => other.parent(),
                        Kind::Parameter => other
                            .parent()
                            .filter(|constructor| constructor.kind() == Kind::Constructor)
                            .and_then(|constructor| constructor.parent()),
                        _ => None,
                    };
                    *other != declaration
                        && plain_name(other.name()) == text
                        && owner.is_some_and(|owner| owner != class && descendants.contains(&owner))
                }),
            "a generic method must be a plain instance method, with a body, of a class that implements no interface, that no subclass redeclares, and whose ancestors neither share its name nor implement an interface"
        );
        method_classes
            .entry(text.context("a generic method lacks a name")?)
            .or_default()
            .extend(descendants);
    } else if function {
        typeudon_hir::ensure_supported!(
            declaration.parent() == Some(file)
                && !declaration
                    .modifier_flags()
                    .intersects(ModifierFlags::Ambient),
            "generic functions require direct ordinary module declarations"
        );
    } else if declaration.kind() == Kind::InterfaceDeclaration {
        typeudon_hir::ensure_supported!(
            declaration.parent() == Some(file)
                && !declaration
                    .modifier_flags()
                    .intersects(ModifierFlags::Ambient),
            "generic interfaces require direct ordinary module declarations"
        );
    } else {
        use typeudon_frontend_registration::check::inheritance::{self, Extends};
        // A generic base or interface needs an edge to its exact specialization.
        // A declaration alone cannot identify that edge.
        let direct = |node: P<Node>| {
            node.parent() == Some(file)
                && !node
                    .modifier_flags()
                    .intersects(ModifierFlags::Ambient | ModifierFlags::Decorator)
        };
        let base_supported = match inheritance::extends(checker, declaration) {
            Extends::Nothing => true,
            Extends::Class(base) => {
                direct(base)
                    && (base.type_parameters().is_empty()
                        || inheritance::extends_clause(declaration).is_some_and(|entry| {
                            inheritance::entry_name(entry).kind() == Kind::Identifier
                                && entry.type_arguments().len() == base.type_parameters().len()
                        }))
            }
            Extends::Other(_) => false,
        };
        let interfaces_supported = tsrs_ast::get_implements_heritage_clause_elements(declaration)
            .iter()
            .all(|entry| {
                checker
                    .get_symbol_at_location_exported(inheritance::entry_name(*entry))
                    .is_some_and(|symbol| {
                        let [interface] = canonical(checker, symbol).declarations() else {
                            return false;
                        };
                        tsrs_ast::is_interface_declaration(*interface)
                            && direct(*interface)
                            && entry.type_arguments().len() == interface.type_parameters().len()
                    })
            });
        typeudon_hir::ensure_supported!(
            declaration.parent() == Some(file)
                && base_supported
                && interfaces_supported
                && !declaration
                    .modifier_flags()
                    .intersects(ModifierFlags::Abstract | ModifierFlags::Ambient),
            "generic classes require direct ordinary module declarations without inheritance"
        );
    }
    Ok(())
}

/// The call expression that uses a generic function or method reference, with whether the
/// resolved template is a function or a method.
fn generic_reference_call(
    plan: &Plan,
    template: SourceOffset,
    node: P<Node>,
    parent: P<Node>,
) -> Result<(P<Node>, bool, bool)> {
    let function = plan.templates[&template].function;
    let method = plan.templates[&template].method;
    let call = if method {
        let access = parent;
        typeudon_hir::ensure_supported!(
            access.kind() == Kind::PropertyAccessExpression
                && access.as_property_access_expression().name() == node
                && access
                    .parent()
                    .is_some_and(|call| call.kind() == Kind::CallExpression
                        && call.expression() == Some(access)),
            "a generic method is called as `object.method(...)`: as a value it has no specialization"
        );
        access.parent().unwrap()
    } else {
        parent
    };
    Ok((call, function, method))
}

fn record_template_use(
    plan: &mut Plan,
    source: &str,
    node: P<Node>,
    parent: P<Node>,
    function: bool,
    method: bool,
    instance: usize,
) -> Result<()> {
    let use_offset = SourceOffset(offset(parent, source)?);
    if method {
        plan.method_uses
            .insert(SourceOffset(offset(node, source)?), instance);
        return Ok(());
    }
    plan.uses.insert(use_offset, instance);
    if !function {
        let kind = match parent.kind() {
            Kind::NewExpression => {
                typeudon_frontend_registration::check::InstanceUseKind::NewExpression
            }
            Kind::ExpressionWithTypeArguments => {
                typeudon_frontend_registration::check::InstanceUseKind::Heritage
            }
            _ => typeudon_frontend_registration::check::InstanceUseKind::TypeReference,
        };
        plan.use_kinds.insert(use_offset, kind);
    }
    Ok(())
}

fn generic_declarations(nodes: &[P<Node>], views: &HashSet<P<Node>>) -> HashSet<P<Node>> {
    nodes
        .iter()
        .copied()
        .filter(|node| {
            (matches!(
                node.kind(),
                Kind::ClassDeclaration | Kind::FunctionDeclaration
            ) || (node.kind() == Kind::InterfaceDeclaration && views.contains(node))
                || (node.kind() == Kind::MethodDeclaration
                    && node.parent().is_some_and(|class| {
                        matches!(class.kind(), Kind::ClassDeclaration | Kind::ClassExpression)
                    })))
                && !node.type_parameters().is_empty()
        })
        .collect()
}

struct DeclarationGroup {
    declarations: std::vec::Vec<P<Node>>,
    implementation: P<Node>,
    identity: SourceOffset,
    symbol: P<Symbol>,
}

/// Groups generic declarations by their checker symbol: function overload signatures and their
/// implementation are one generic function, specialized together.
fn declaration_groups(
    checker: &mut Checker,
    source: &str,
    declarations: &HashSet<P<Node>>,
) -> Result<std::vec::Vec<DeclarationGroup>> {
    let mut ordered: std::vec::Vec<P<Node>> = declarations.iter().copied().collect();
    ordered.sort_by_key(|node| node.global_pos());
    let mut groups: std::vec::Vec<DeclarationGroup> = std::vec::Vec::new();
    let mut group_by_symbol: HashMap<P<Symbol>, usize> = HashMap::default();
    for declaration in ordered {
        let name = declaration
            .name()
            .context("a generic declaration requires a name")?;
        let symbol = checker
            .get_symbol_at_location_exported(name)
            .context("generic declaration lacks binding identity")?;
        if let Some(&index) = group_by_symbol.get(&symbol) {
            groups[index].declarations.push(declaration);
        } else {
            group_by_symbol.insert(symbol, groups.len());
            groups.push(DeclarationGroup {
                declarations: std::vec![declaration],
                implementation: declaration,
                identity: SourceOffset(0),
                symbol,
            });
        }
    }
    for group in &mut groups {
        let symbol_declarations: std::vec::Vec<P<Node>> = group.symbol.declarations().to_vec();
        let all_functions = symbol_declarations
            .iter()
            .all(|declaration| declaration.kind() == Kind::FunctionDeclaration);
        if all_functions && symbol_declarations.len() > group.declarations.len() {
            let mut declarations = symbol_declarations.clone();
            declarations.sort_by_key(|node| node.global_pos());
            group.declarations = declarations;
        }
        let merged = group.declarations.len() > 1
            || symbol_declarations.len() > 1
            || symbol_declarations.len() != group.declarations.len();
        if merged {
            typeudon_hir::ensure_supported!(
                all_functions,
                "merged generic class declarations unsupported"
            );
            let implementations: std::vec::Vec<P<Node>> = group
                .declarations
                .iter()
                .copied()
                .filter(|declaration| declaration.body().is_some())
                .collect();
            typeudon_hir::ensure_supported!(
                implementations.len() == 1,
                "merged generic function declarations require one implementation with a body"
            );
            group.implementation = implementations[0];
            let count = group.implementation.type_parameters().len();
            typeudon_hir::ensure_supported!(
                group
                    .declarations
                    .iter()
                    .all(|declaration| declaration.type_parameters().len() == count),
                "generic overload signatures and their implementation must declare the same number of type parameters"
            );
        }
        let name = group
            .implementation
            .name()
            .context("a generic declaration requires a name")?;
        group.identity = SourceOffset(offset(name, source)?);
    }
    Ok(groups)
}

/// The proof of correlated calls, when the text is one it can read.
fn correlated_key_proof<'a>(source: &str, nodes: &'a [P<Node>]) -> Option<CorrelatedKeyCalls<'a>> {
    (source.len() < MAX_INSTANCE_TEXT).then(|| CorrelatedKeyCalls::new(nodes))
}

/// The instance that answers each key of a correlated call.
fn correlated_arms(
    plan: &mut Plan,
    split: &CorrelatedCall<P<Type>>,
    position: usize,
    types: &[(P<Type>, bool)],
    instance_of: &mut impl FnMut(&mut Plan, &[(P<Type>, bool)]) -> Result<Option<usize>>,
) -> Result<Vec<(String, usize)>> {
    split
        .arms
        .iter()
        .map(|(key, literal)| {
            let mut types = types.to_vec();
            types[position] = (*literal, true);
            let instance = instance_of(plan, &types)?
                .context("a key of a correlated generic call has no instance")?;
            Ok((key.clone(), instance))
        })
        .collect()
}

pub(super) fn plan(source: &str) -> Result<Plan> {
    session(source, |_, checker_ref, file, nodes| {
        let checker = &mut *checker_ref;
        let nodes = nodes.to_vec();
        let correlations = correlated_key_proof(source, &nodes);
        crate::check::validate_source_types(checker, &nodes, source)?;
        let initialized = crate::initialization::prove(source)?;
        crate::initialization::validate(checker, &nodes, source, &initialized)?;
        let written = nodes.clone();
        let nodes = crate::check::reached_nodes(checker, &written, file, source);
        let mut plan = Plan::default();
        // Why: the copies answer no reference of unreached code, which is dropped before them.
        let reached: HashSet<P<Node>> = nodes.iter().copied().collect();
        for node in &written {
            if node.kind() == Kind::Identifier && !reached.contains(node) {
                plan.shadowed_function_references
                    .insert(SourceOffset(offset(*node, source)?));
            }
        }
        let views = view_templates(checker, &nodes);
        let declarations = generic_declarations(&nodes, &views);
        let groups = declaration_groups(checker, source, &declarations)?;
        let mut template_nodes: HashMap<SourceOffset, std::vec::Vec<P<Node>>> = HashMap::default();
        let mut symbols = HashMap::default();
        // The checker hands out a transient copy of a member's symbol where the member's type is
        // instantiated, so a template is also found by the declaration its symbol carries.
        let mut by_declaration: HashMap<P<Node>, SourceOffset> = HashMap::default();
        let mut parameter_symbols = HashMap::default();
        let mut parameter_names: HashSet<String> = HashSet::default();
        let mut declaration_nodes = HashMap::default();
        let mut occupied: HashSet<_> = nodes
            .iter()
            .filter(|n| n.kind() == Kind::Identifier)
            .map(|n| n.text().to_owned())
            .collect();
        let mut method_classes = HashMap::default();
        let mut function_names = HashSet::default();
        let mut template_names = HashSet::default();
        for group in &groups {
            let implementation = group.implementation;
            let identity = group.identity;
            let method = implementation.kind() == Kind::MethodDeclaration;
            let function = implementation.kind() == Kind::FunctionDeclaration;
            let name = implementation
                .name()
                .context("a generic declaration requires a name")?;
            if function {
                function_names.insert(name.text().to_owned());
            } else if !method {
                template_names.insert(name.text().to_owned());
            }
            let symbol = checker
                .get_symbol_at_location_exported(name)
                .context("generic class lacks binding identity")?;
            symbols.insert(symbol, identity);
            declaration_nodes.insert(identity, implementation);
            for &declaration in &group.declarations {
                check_template_declaration(checker, file, &nodes, declaration, &mut method_classes)
                    .map_err(|error| {
                        typeudon_frontend_registration::files::at_node(error, declaration)
                    })?;
                by_declaration.insert(declaration, identity);
                let mut inner = std::vec::Vec::new();
                walk(declaration, &mut inner);
                template_nodes.entry(identity).or_default().extend(inner);
                for (index, parameter) in declaration.type_parameters().iter().enumerate() {
                    let name = parameter.name().context("generic parameter lacks name")?;
                    let symbol = checker
                        .get_symbol_at_location_exported(name)
                        .context("generic parameter lacks binding identity")?;
                    parameter_symbols.insert(symbol, (identity, index));
                    parameter_names.insert(name.text().to_owned());
                }
            }
            let declarations: std::vec::Vec<SourceOffset> = group
                .declarations
                .iter()
                .filter_map(|declaration| {
                    declaration
                        .name()
                        .and_then(|name| offset(name, source).ok())
                        .map(SourceOffset)
                })
                .collect();
            plan.templates.insert(
                identity,
                Template {
                    parameters: implementation.type_parameters().len(),
                    substitutions: HashMap::default(),
                    declarations,
                    function,
                    method,
                    interface: implementation.kind() == Kind::InterfaceDeclaration,
                },
            );
        }
        // The receiver analysis needs all writes, including those outside the reached templates.
        refuse_method_reaches(
            checker,
            &nodes,
            &written,
            &symbols,
            &by_declaration,
            &method_classes,
        )?;
        let mut keys: HashMap<(SourceOffset, Vec<ArgumentKey>), usize> = HashMap::default();
        let mut serial = 0;
        let mut type_keys = TypeKeys::default();
        // Spelling an inferred type is independent of the template into which it is
        // copied. Share it across calls; only the name-capture check depends on the template.
        let mut inferred_arguments = InferredTypes::new(checker, file, &nodes, &symbols);
        let mut literal_arguments = HashMap::<P<Type>, Argument>::default();
        for &node in &nodes {
            if inside(node, &declarations) {
                typeudon_hir::ensure_supported!(
                    !matches!(
                        node.kind(),
                        Kind::Decorator | Kind::ClassStaticBlockDeclaration
                    ) && !node.modifier_flags().contains(ModifierFlags::Static),
                    "generic class specialization does not duplicate decorators or static state"
                );
            }
            note_reference(
                checker,
                source,
                file,
                node,
                &mut plan,
                &parameter_names,
                &parameter_symbols,
                &symbols,
            )?;
            if node.kind() != Kind::Identifier {
                continue;
            }
            let Some(binding) = checker.get_symbol_at_location_exported(node) else {
                continue;
            };
            if let Some(&(template, parameter)) = parameter_symbols.get(&binding) {
                note_parameter_reference(&mut plan, source, node, template, parameter)?;
            }
            let symbol = canonical(checker, binding);
            let Some(template) =
                symbols
                    .get(&symbol)
                    .copied()
                    .or_else(|| match symbol.declarations() {
                        [declaration] => by_declaration.get(declaration).copied(),
                        _ => None,
                    })
            else {
                // An alias or a synthetic property is not evidence of a different local binding.
                plan.note_shadowed_function_reference(source, file, node, binding, &function_names);
                plan.note_shadowed_template_reference(source, file, node, binding, &template_names);
                continue;
            };
            let parent = node.parent().context("generic reference lacks parent")?;
            if declarations.contains(&parent) && parent.name() == Some(node) {
                continue;
            }
            let (call, function, method) = generic_reference_call(&plan, template, node, parent)?;
            if inside(node, &declarations) {
                if function_template_use(
                    checker,
                    &mut plan,
                    source,
                    file,
                    node,
                    parent,
                    template,
                    &declarations,
                    &by_declaration,
                    &parameter_symbols,
                )? {
                    continue;
                }
                note_nested_call(
                    checker,
                    &mut plan,
                    source,
                    file,
                    node,
                    parent,
                    template,
                    &declarations,
                    &by_declaration,
                    &declaration_nodes,
                    &parameter_symbols,
                )?;
                nested_use(
                    checker,
                    &mut plan,
                    node,
                    parent,
                    template,
                    declaration_nodes[&template],
                    function,
                    &parameter_symbols,
                )?;
                continue;
            }
            let types = template_arguments(
                checker,
                &plan,
                template,
                node,
                parent,
                call,
                function,
                method,
                declaration_nodes[&template],
            )?;
            let split = match &correlations {
                Some(correlations) if method => {
                    correlations.prove(checker, call, declaration_nodes[&template], &types)
                }
                _ => None,
            };
            // What a call infers is widened from its literal, and what is written is taken as is.
            // An inferred object type has no written form to copy, so a call that needs one
            // writes its type arguments.
            let inferred = call.type_arguments().len() < plan.templates[&template].parameters;
            let written = call.type_arguments();
            let mut instance_of = |plan: &mut Plan,
                                   types: &[(P<Type>, bool)]|
             -> Result<Option<usize>> {
                let Some((arguments, key_parts)) = write_arguments(
                    checker,
                    source,
                    file,
                    plan,
                    template,
                    parent,
                    declaration_nodes[&template],
                    &template_nodes[&template],
                    &symbols,
                    types,
                    inferred,
                    written,
                    &mut literal_arguments,
                    &mut inferred_arguments,
                    &mut type_keys,
                )
                .map_err(|error| typeudon_frontend_registration::files::at_node(error, parent))?
                else {
                    return Ok(None);
                };
                let key = (template, key_parts);
                if let Some(&instance) = keys.get(&key) {
                    return Ok(Some(instance));
                }
                let name = loop {
                    let name = format!("__tu_generic_{serial}");
                    serial += 1;
                    if occupied.insert(name.clone()) {
                        break name;
                    }
                };
                let instance = plan.instances.len();
                plan.instances.push(Specialization {
                    template,
                    arguments,
                    name,
                });
                plan.by_template.entry(template).or_default().push(instance);
                keys.insert(key, instance);
                Ok(Some(instance))
            };
            if let Some((position, split)) = split {
                let arms = correlated_arms(&mut plan, &split, position, &types, &mut instance_of)?;
                let member = SourceOffset(offset(node, source)?);
                // The call resolves like any other to the first instance, which the lowering
                // replaces arm by arm.
                record_template_use(&mut plan, source, node, parent, function, method, arms[0].1)?;
                plan.correlated_uses.insert(
                    member,
                    CorrelatedCall {
                        key: split.key,
                        reads: split.reads,
                        arms,
                        numeric: split.numeric,
                    },
                );
                continue;
            }
            let Some(instance) = instance_of(&mut plan, &types)? else {
                continue;
            };
            record_template_use(&mut plan, source, node, parent, function, method, instance)?;
        }
        plan.next_serial = serial;
        plan.occupied = occupied;
        Ok(plan)
    })
}
