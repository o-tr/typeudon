//! Whether a call a helper makes on the behaviour that built it could run before the behaviour's
//! first event.
//!
//! A behaviour's fields start from their values in the program, while Node gives each one its
//! value in turn as the instance is made. A method of the behaviour that runs while the instance
//! is made reads `undefined` in Node for a field declared further down and the starting value in
//! the program. Nothing a helper could run reached the behaviour until a helper could call it, so
//! The call must either be entered after construction, or be reached only from an authenticated
//! field construction root, possibly through selected owning methods. The latter is checked against
//! the actual lowered bootstrap root by
//! the shared initialization, effect and timing authorities, not admitted by this source graph.
//!
//! The code a name reaches is the one the checker bound it to. A name the checker bound to a
//! method or function reaches that code and the methods of the same name in the classes that
//! extend the class declaring it. Why those and not only the declaration: a call through a
//! value typed as the base runs the override. A name bound to a member of an interface or to an
//! alias, or one the checker gave no binding, reaches every method and function of that name, and
//! a name bound only to data (a field, a variable, a parameter, a class) reaches none. Why a
//! mention is enough and not only a call: a method that is read as a value runs wherever that
//! value is called.
use super::construction_roots::{Roots, checked_instance_entrance};
use crate::check::{Bound, CheckedSource, EarlyOwnerField, SourceOffset};
use crate::hir::FieldId;
use oxc_ast::ast::*;
use oxc_ast_visit::{Visit, walk};
use oxc_syntax::scope::ScopeFlags;
use std::collections::{HashMap, HashSet};

/// The members that run with no mention of their name: a conversion, an awaited value, an
/// iteration.
const UNNAMED_CALLS: [&str; 7] = [
    "toString", "valueOf", "toJSON", "then", "next", "return", "throw",
];

/// What leads from code that runs while an instance is made to a helper's call of the behaviour,
/// as the text of the diagnostic, or the exact deferred constructor declarations whose lowered
/// field initializer must establish the stronger bootstrap proof.
pub(super) fn may_run(
    program: &Program<'_>,
    checked: &CheckedSource,
    roots: &Roots,
) -> Result<Vec<(FieldId, EarlyOwnerField)>, String> {
    let mut declared = Declared {
        units: Vec::new(),
        at: HashMap::new(),
        by_name: HashMap::new(),
        bases: &checked.object_facts.class_bases,
        classes: Vec::new(),
        properties: &checked.erased.accessor_properties,
        accessors: HashMap::new(),
        roots,
        constructors: HashMap::new(),
    };
    declared.visit_program(program);
    let mut uses = Uses {
        checked,
        declared: &declared,
        units: vec![None],
        edges: Vec::new(),
        direct_instance_edges: HashMap::new(),
        leading: HashMap::new(),
        before: None,
    };
    uses.visit_program(program);
    let place = |offset: u32| {
        // Why the text and not a line number: the source is the project's files joined, so a line
        // number is not one any file has.
        let text = program.source_text;
        let offset = offset as usize;
        if offset > text.len() {
            return "`generated forwarding view`".to_owned();
        }
        let from = text[..offset].rfind('\n').map_or(0, |at| at + 1);
        let to = text[offset..]
            .find('\n')
            .map_or(text.len(), |at| offset + at);
        format!("`{}`", text[from..to].trim())
    };
    let describe = |unit: usize| {
        let unit = &declared.units[unit];
        match unit.class_name {
            Some(class) => format!("`{class}.{}`", unit.name),
            None => format!("`{}`", unit.name),
        }
    };
    // A factory is a complete source entrance only if every existing
    // name/dispatch edge that can reach it is one of the checked field calls.
    // An unrepresented entrance restores the old before-event treatment of
    // the entire helper constructor, not merely that particular call.
    let closed = uses.closed_constructors();
    let blocked: HashSet<_> = declared
        .constructors
        .iter()
        .filter_map(|(constructor, unit)| (!closed.contains_key(constructor)).then_some(*unit))
        .collect();
    if let Some(offset) = uses.before.or_else(|| {
        uses.leading
            .iter()
            .filter_map(|(unit, offset)| blocked.contains(unit).then_some(*offset))
            .min()
    }) {
        return Err(format!(
            "code that runs while an instance is made or the module is loaded ({}) reads it",
            place(offset)
        ));
    }
    // Each unit that leads to a read, with the unit it was found through; a unit that holds a read
    // has none.
    let mut leading: HashMap<usize, Option<usize>> =
        uses.leading.keys().map(|unit| (*unit, None)).collect();
    let chain = |leading: &HashMap<usize, Option<usize>>, mut unit: usize| {
        let mut text = describe(unit);
        for _ in 0..=declared.units.len() {
            let Some(Some(next)) = leading.get(&unit) else {
                break;
            };
            unit = *next;
            text = format!("{text} calls {}", describe(unit));
        }
        let read = uses
            .leading
            .get(&unit)
            .map_or_else(String::new, |at| format!(" ({})", place(*at)));
        format!("{text}, which reads the behaviour{read}")
    };
    loop {
        let known = leading.len();
        for (region, reached, at) in &uses.edges {
            if leading.contains_key(reached) {
                match region {
                    Some(region) if !blocked.contains(region) => {
                        leading.entry(*region).or_insert(Some(*reached));
                    }
                    _ => {
                        let at = at.map_or_else(String::new, |at| format!(" ({})", place(at)));
                        return Err(format!(
                            "code that runs while an instance is made or the module is loaded mentions {}{at}, which leads to {}",
                            describe(*reached),
                            chain(&leading, *reached)
                        ));
                    }
                }
            }
        }
        if leading.len() == known {
            if let Some(unit) = leading
                .keys()
                .filter(|unit| UNNAMED_CALLS.contains(&declared.units[**unit].name))
                .min()
            {
                return Err(format!(
                    "{} runs without a mention of its name, and leads to {}",
                    describe(*unit),
                    chain(&leading, *unit)
                ));
            }
            let mut fields = Vec::new();
            for (&constructor, unit) in &declared.constructors {
                if !leading.contains_key(unit) {
                    continue;
                }
                let Some(factories) = closed.get(&constructor) else {
                    continue;
                };
                for (&field, root) in &roots[&constructor].fields {
                    if root.receipt.factory.is_none_or(|factory| {
                        declared
                            .at
                            .get(&factory.0)
                            .is_some_and(|unit| factories.contains(unit))
                    }) {
                        fields.push((field, root.receipt));
                    }
                }
            }
            return Ok(fields);
        }
    }
}

struct Unit<'a> {
    name: &'a str,
    /// The class the method is declared in.
    class: Option<SourceOffset>,
    class_name: Option<&'a str>,
    /// A static method is reached through the class, so only a static method of a class that
    /// extends it can override it, and an instance method only an instance method.
    is_static: bool,
    ordinary_instance_method: bool,
}

/// The methods and functions the code reaches by name, and how the classes extend each other.
struct Declared<'a, 's> {
    roots: &'s Roots,
    constructors: HashMap<u32, usize>,
    properties: &'s typeudon_hir::HashMap<SourceOffset, String>,
    /// The generated accessors by the property they serve.
    accessors: HashMap<&'s str, Vec<usize>>,
    units: Vec<Unit<'a>>,
    /// The unit declared at the start of a name.
    at: HashMap<u32, usize>,
    by_name: HashMap<&'a str, Vec<usize>>,
    bases: &'s typeudon_hir::HashMap<SourceOffset, SourceOffset>,
    classes: Vec<Option<(SourceOffset, &'a str)>>,
}

impl<'a> Declared<'a, '_> {
    fn declare(
        &mut self,
        name: &'a str,
        start: u32,
        is_static: bool,
        ordinary_instance_method: bool,
    ) {
        let unit = self.units.len();
        self.units.push(Unit {
            name,
            class: self
                .classes
                .last()
                .copied()
                .flatten()
                .map(|(start, _)| start),
            class_name: self.classes.last().copied().flatten().map(|(_, name)| name),
            is_static,
            ordinary_instance_method,
        });
        self.at.insert(start, unit);
        if let Some(property) = self.properties.get(&SourceOffset(start)) {
            self.accessors.entry(property).or_default().push(unit);
        }
        self.by_name.entry(name).or_default().push(unit);
    }

    /// Whether `unit` is declared in `class` or in a class that extends it.
    fn extends(&self, unit: usize, class: Option<SourceOffset>) -> bool {
        let mut current = self.units[unit].class;
        let mut steps = 0;
        while let Some(start) = current {
            if Some(start) == class {
                return true;
            }
            steps += 1;
            if steps > self.bases.len() {
                return false;
            }
            current = self.bases.get(&start).copied();
        }
        false
    }

    fn named(&self, name: &str) -> impl Iterator<Item = usize> + '_ {
        self.by_name.get(name).into_iter().flatten().copied()
    }
}

/// The name a member is reached by, when it is one a caller has to write.
fn member_name<'a>(key: &PropertyKey<'a>, computed: bool) -> Option<(&'a str, u32)> {
    match key {
        PropertyKey::StaticIdentifier(name) if !computed => {
            Some((name.name.as_str(), name.span.start))
        }
        PropertyKey::PrivateIdentifier(name) => Some((name.name.as_str(), name.span.start)),
        _ => None,
    }
}

fn is_unit(method: &MethodDefinition<'_>) -> bool {
    method.kind != MethodDefinitionKind::Constructor && method.decorators.is_empty()
}

impl<'a> Visit<'a> for Declared<'a, '_> {
    fn visit_function(&mut self, function: &Function<'a>, flags: ScopeFlags) {
        if function.r#type == FunctionType::FunctionDeclaration
            && let Some(name) = &function.id
        {
            self.declare(name.name.as_str(), name.span.start, false, false);
        }
        walk::walk_function(self, function, flags);
    }

    fn visit_class(&mut self, class: &Class<'a>) {
        self.classes.push(
            class
                .id
                .as_ref()
                .map(|id| (SourceOffset(id.span.start), id.name.as_str())),
        );
        walk::walk_class(self, class);
        self.classes.pop();
    }

    fn visit_method_definition(&mut self, method: &MethodDefinition<'a>) {
        if is_unit(method)
            && let Some((name, start)) = member_name(&method.key, method.computed)
        {
            self.declare(
                name,
                start,
                method.r#static,
                method.kind == MethodDefinitionKind::Method && !method.r#static && !method.computed,
            );
        } else if method.kind == MethodDefinitionKind::Constructor
            && self.roots.contains_key(&method.span.start)
        {
            let unit = self.units.len();
            self.units.push(Unit {
                name: "<constructor>",
                class: None,
                class_name: None,
                is_static: false,
                ordinary_instance_method: false,
            });
            self.constructors.insert(method.span.start, unit);
        }
        walk::walk_method_definition(self, method);
    }
}

struct Uses<'a, 's> {
    checked: &'s CheckedSource,
    declared: &'s Declared<'a, 's>,
    /// The unit whose body encloses the node, innermost last; `None` for code that runs while the
    /// module is loaded or an instance is made.
    units: Vec<Option<usize>>,
    /// Each unit, or the code that runs at once, and a unit its code can reach.
    edges: Vec<(Option<usize>, usize, Option<u32>)>,
    /// Proof for the existing edge's actual callee occurrence, not a second
    /// call graph. A mention or detached reference is never such an entrance.
    direct_instance_edges: HashMap<u32, (usize, usize)>,
    /// The units that hold a read of the held behaviour, and where the first one is.
    leading: HashMap<usize, u32>,
    /// Where such a read is in code that runs while an instance is made.
    before: Option<u32>,
}

impl Uses<'_, '_> {
    fn closed_constructors(&self) -> HashMap<u32, HashSet<usize>> {
        // Index the existing mention/dispatch edges once. A demanded
        // construction-containing unit can only be reached by the actual
        // checked field or same-owner direct method entrance.
        let mut incoming = vec![Vec::new(); self.declared.units.len()];
        for &(region, reached, at) in &self.edges {
            incoming[reached].push((region, at));
        }
        self.declared
            .roots
            .iter()
            .filter_map(|(&constructor, root)| {
                self.closed_factories(root, &incoming)
                    .map(|factories| (constructor, factories))
            })
            .collect()
    }

    fn closed_factories(
        &self,
        root: &super::construction_roots::Root,
        incoming: &[Vec<(Option<usize>, Option<u32>)>],
    ) -> Option<HashSet<usize>> {
        let mut pending = root
            .constructing_methods
            .iter()
            .map(|method| self.declared.at.get(method).copied())
            .collect::<Option<Vec<_>>>()?;
        if pending.is_empty() {
            return Some(HashSet::new());
        }
        let mut field_calls = HashMap::new();
        for field in root.fields.values() {
            if let (Some(factory), Some(at)) = (field.receipt.factory, field.factory_entrance) {
                field_calls.insert(at, *self.declared.at.get(&factory.0)?);
            }
        }
        let mut required = HashSet::new();
        let mut covered = HashSet::new();
        let mut forward: HashMap<usize, Vec<usize>> = HashMap::new();
        let mut entrances = HashSet::new();
        while let Some(unit) = pending.pop() {
            if !required.insert(unit) {
                continue;
            }
            for &(region, at) in &incoming[unit] {
                let at = at?;
                match region {
                    None if field_calls.get(&at) == Some(&unit) => {
                        covered.insert(at);
                        entrances.insert(unit);
                    }
                    Some(caller)
                        if self.direct_instance_edges.get(&at) == Some(&(caller, unit)) =>
                    {
                        forward.entry(caller).or_default().push(unit);
                        pending.push(caller);
                    }
                    _ => return None,
                }
            }
        }
        // A disconnected or event-only caller, even if every edge it names
        // is direct, has no field root. All actual demanded units must be
        // reachable from the exact authenticated field entrances.
        if field_calls
            .iter()
            .any(|(at, unit)| required.contains(unit) && !covered.contains(at))
        {
            return None;
        }
        let mut reached = HashSet::new();
        let mut pending: Vec<_> = entrances.into_iter().collect();
        while let Some(unit) = pending.pop() {
            if reached.insert(unit) {
                pending.extend(forward.get(&unit).into_iter().flatten().copied());
            }
        }
        (reached == required).then_some(required)
    }

    fn region(&self) -> Option<usize> {
        self.units.last().copied().flatten()
    }

    fn reach(&mut self, unit: usize, at: Option<u32>) {
        let region = self.region();
        self.edges.push((region, unit, at));
    }

    fn reach_all(&mut self, units: impl Iterator<Item = usize>, at: Option<u32>) {
        for unit in units {
            self.reach(unit, at);
        }
    }

    /// The code a name at `start` can run.
    fn mention(&mut self, name: &str, start: Option<u32>) {
        let accessors = self.declared.accessors.get(name);
        self.reach_all(accessors.into_iter().flatten().copied(), start);
        let bound = start
            .and_then(|start| self.checked.erased.bindings.get(&SourceOffset(start)))
            .filter(|bound| !bound.is_empty() && !bound.contains(&Bound::Dynamic));
        let Some(bound) = bound else {
            self.reach_all(self.declared.named(name), start);
            return;
        };
        for bound in bound {
            let Bound::Code(declaration) = bound else {
                continue;
            };
            match self.declared.at.get(&declaration.0) {
                Some(&unit) => {
                    self.reach(unit, start);
                    let class = self.declared.units[unit].class;
                    // A function has no class and no override, and a `#name` member is visible
                    // only in the class that declares it, so no subclass's member overrides it.
                    if class.is_some() && !name.starts_with('#') {
                        let declared = self.declared;
                        self.reach_all(
                            declared.named(name).filter(|other| {
                                *other != unit
                                    && declared.units[*other].is_static
                                        == declared.units[unit].is_static
                                    && declared.extends(*other, class)
                            }),
                            start,
                        );
                    }
                }
                None => self.reach_all(self.declared.named(name), start),
            }
        }
    }

    fn read(&mut self, at: u32) {
        match self.region() {
            Some(unit) => {
                self.leading.entry(unit).or_insert(at);
            }
            None => {
                self.before.get_or_insert(at);
            }
        }
    }
}

impl<'a> Visit<'a> for Uses<'a, '_> {
    fn visit_identifier_name(&mut self, name: &IdentifierName<'a>) {
        self.mention(name.name.as_str(), Some(name.span.start));
    }

    fn visit_identifier_reference(&mut self, name: &IdentifierReference<'a>) {
        self.mention(name.name.as_str(), Some(name.span.start));
    }

    fn visit_private_identifier(&mut self, name: &PrivateIdentifier<'a>) {
        // The renaming of `#name` members runs before this stage, so a private name is spelled
        // with its `#` and carries the same source offset the binding was recorded at.
        self.mention(&format!("#{}", name.name), Some(name.span.start));
    }

    fn visit_string_literal(&mut self, literal: &StringLiteral<'a>) {
        // Why not a text starting with `#`: no key a string can spell reaches a `#name` member.
        if let Some(text) = literal.value.as_str()
            && !text.starts_with('#')
        {
            self.mention(text, None);
        }
    }

    fn visit_template_element(&mut self, element: &TemplateElement<'a>) {
        if !element.value.raw.starts_with('#') {
            self.mention(element.value.raw.as_str(), None);
        }
    }

    // A type runs nothing, and an interface names the members it declares.
    fn visit_ts_type(&mut self, _: &TSType<'a>) {}
    fn visit_ts_type_annotation(&mut self, _: &TSTypeAnnotation<'a>) {}
    fn visit_ts_interface_declaration(&mut self, _: &TSInterfaceDeclaration<'a>) {}
    fn visit_ts_type_alias_declaration(&mut self, _: &TSTypeAliasDeclaration<'a>) {}
    fn visit_ts_type_parameter_declaration(&mut self, _: &TSTypeParameterDeclaration<'a>) {}
    fn visit_ts_type_parameter_instantiation(&mut self, _: &TSTypeParameterInstantiation<'a>) {}
    fn visit_ts_class_implements(&mut self, _: &TSClassImplements<'a>) {}

    fn visit_call_expression(&mut self, call: &CallExpression<'a>) {
        if let Some(caller) = self.region()
            && let Some((declaration, at)) = checked_instance_entrance(call, self.checked)
            && let Some(&callee) = self.declared.at.get(&declaration)
        {
            let from = &self.declared.units[caller];
            let to = &self.declared.units[callee];
            if from.ordinary_instance_method
                && to.ordinary_instance_method
                && from.class.is_some()
                && from.class == to.class
            {
                self.direct_instance_edges.insert(at, (caller, callee));
            }
        }
        walk::walk_call_expression(self, call);
    }

    fn visit_static_member_expression(&mut self, member: &StaticMemberExpression<'a>) {
        if matches!(&member.object, Expression::ThisExpression(this)
            if self.checked.erased.behaviour_owners.contains(&SourceOffset(this.span.start)))
        {
            self.read(member.span.start);
        }
        walk::walk_static_member_expression(self, member);
    }

    fn visit_function(&mut self, function: &Function<'a>, flags: ScopeFlags) {
        // Why not a function expression's own name: the value reaches its caller through the
        // code that holds the expression, which names nothing.
        let declared = function
            .id
            .as_ref()
            .filter(|_| function.r#type == FunctionType::FunctionDeclaration)
            .and_then(|name| self.declared.at.get(&name.span.start).copied());
        if let Some(unit) = declared {
            self.units.push(Some(unit));
        }
        walk::walk_function(self, function, flags);
        if declared.is_some() {
            self.units.pop();
        }
    }

    fn visit_method_definition(&mut self, method: &MethodDefinition<'a>) {
        let name = member_name(&method.key, method.computed);
        // A decorator and a computed name run where the class is declared.
        self.units.push(None);
        self.visit_decorators(&method.decorators);
        if name.is_none() {
            self.visit_property_key(&method.key);
        }
        self.units.pop();
        if let Some(&unit) = self.declared.constructors.get(&method.span.start) {
            let root = &self.declared.roots[&method.span.start];
            // The actual parameter defaults and leading constructor code
            // run before the checked owner exists. Use the same before-event
            // edge/read authority as class field initializers and module code.
            self.units.push(None);
            self.visit_formal_parameters(&method.value.params);
            self.units.pop();
            if let Some(body) = &method.value.body {
                for (index, statement) in body.statements.iter().enumerate() {
                    self.units
                        .push((index >= root.before_owner).then_some(unit));
                    self.visit_statement(statement);
                    self.units.pop();
                }
            }
            return;
        }
        let unit = name
            .filter(|_| is_unit(method))
            .and_then(|(_, start)| self.declared.at.get(&start).copied());
        self.units.push(unit);
        self.visit_function(&method.value, ScopeFlags::Function);
        self.units.pop();
    }

    fn visit_property_definition(&mut self, property: &PropertyDefinition<'a>) {
        self.units.push(None);
        self.visit_decorators(&property.decorators);
        if member_name(&property.key, property.computed).is_none() {
            self.visit_property_key(&property.key);
        }
        if let Some(value) = &property.value {
            self.visit_expression(value);
        }
        self.units.pop();
    }

    fn visit_accessor_property(&mut self, property: &AccessorProperty<'a>) {
        self.units.push(None);
        walk::walk_accessor_property(self, property);
        self.units.pop();
    }

    fn visit_static_block(&mut self, block: &StaticBlock<'a>) {
        self.units.push(None);
        walk::walk_static_block(self, block);
        self.units.pop();
    }

    fn visit_class(&mut self, class: &Class<'a>) {
        // The class's decorators and base run where it is declared; a class declared in a
        // function is taken to be made at once.
        self.units.push(None);
        walk::walk_class(self, class);
        self.units.pop();
    }
}
