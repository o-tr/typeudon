//! Which match a variable holds: the one answer for every read of a match array's `index`,
//! `input` and `groups`.
//!
//! A variable carries them where each value it can hold is the result of a `match` or `exec` call,
//! the element of a `matchAll` loop, the value of another such variable, or `null` or
//! `undefined`. The values are those of its declaration and of every write
//! (`value_flow::write_of`), followed with `value_flow::origin`. The lowering keeps the three
//! beside each such variable and replaces them wherever it stores a value.

use super::regexp_constant::constant_regexp;
use super::registration::{Registration, SymbolAt};
use super::value_flow::{Origin, Written, origin, running_code, write_of};
use super::*;
use crate::files::GlobalPosition as _;
pub(crate) use typeudon_frontend_check::check::regexp_match::Variable;
pub use typeudon_frontend_check::check::regexp_match::{
    RegexpMatchCall, RegexpMatchOrigins, RegexpMatchSource,
};

impl Registration<'_> {
    fn name_start(&self, name: P<Node>) -> Option<InstancePosition> {
        Some(InstancePosition::authored(tsrs_scanner::skip_trivia(
            self.input.text,
            name.global_pos()?,
        )))
    }

    /// The variable declaration or pattern element that the identifier `node` names.
    fn named_variable(&mut self, node: P<Node>) -> Option<P<Node>> {
        if node.kind() != Kind::Identifier {
            return None;
        }
        let symbol = crate::symbol_uses::use_symbol(self.checker, node, |checker, node| {
            checker.get_symbol_at_location_exported(node)
        })?;
        symbol.declarations().iter().copied().find(|declaration| {
            declaration.kind() == Kind::VariableDeclaration
                || declaration.kind() == Kind::BindingElement
        })
    }

    /// What `value` gives a variable of the code `code`, if it is something a variable can carry
    /// a match through.
    fn regexp_match_source(
        &mut self,
        value: P<Node>,
        code: Option<P<Node>>,
        copied: &mut HashMap<InstancePosition, P<Node>>,
    ) -> Option<RegexpMatchSource> {
        if wrappers::is_outer_expression(value, wrappers::ANY) {
            return match origin(value) {
                Origin::Wraps(inner) => self.regexp_match_source(inner, code, copied),
                Origin::Stored
                | Origin::Either(..)
                | Origin::Each
                | Origin::Literal
                | Origin::Primitive
                | Origin::Held => None,
            };
        }
        if let Some(declaration) = self.named_variable(value)
            && running_code(declaration) == code
            && let Some(start) = declaration.name().and_then(|name| self.name_start(name))
        {
            copied.insert(start, declaration);
            return Some(RegexpMatchSource::Copy(start));
        }
        if value.kind() == Kind::CallExpression {
            return self.regexp_match_call(value);
        }
        let flags = self.checker.type_at(value).flags();
        (flags.intersects(TypeFlags::Null | TypeFlags::Undefined)
            && (flags & !(TypeFlags::Null | TypeFlags::Undefined)).is_empty())
        .then_some(RegexpMatchSource::Absent)
    }

    /// The metadata carried by a library call with a known pattern.
    fn regexp_match_call(&mut self, node: P<Node>) -> Option<RegexpMatchSource> {
        let site = crate::site::Site::of_tsrs_call(self.input.text, node)?;
        let callee = node.expression()?;
        if callee.kind() != Kind::PropertyAccessExpression {
            return None;
        }
        let call = node.as_call_expression();
        let (kind, pattern) = if self.checked.regexp_library_execs.contains(&site) {
            (RegexpMetadataKind::Exec, callee.expression()?)
        } else if self.checked.regexp_string_matches.contains(&site) {
            (
                RegexpMetadataKind::Match,
                call.arguments().nodes().first().copied()?,
            )
        } else {
            return None;
        };
        let pattern = constant_regexp(self.checker, self.input.text, pattern)?;
        if kind == RegexpMetadataKind::Match && pattern.last_index_flags()?.global {
            Some(RegexpMatchSource::Plain)
        } else {
            Some(RegexpMatchSource::Call(RegexpMatchCall { kind, pattern }))
        }
    }

    /// The first value of the variable `declaration`: its initializer, the element of the
    /// `matchAll` loop that declares it, or `undefined`.
    fn regexp_match_declared(
        &mut self,
        declaration: P<Node>,
        copied: &mut HashMap<InstancePosition, P<Node>>,
    ) -> Option<RegexpMatchSource> {
        if let Some(initializer) = declaration.initializer() {
            return self.regexp_match_source(initializer, running_code(declaration), copied);
        }
        let loop_node = declaration
            .parent()
            .filter(|_| declaration.kind() == Kind::VariableDeclaration)
            .filter(|list| list.kind() == Kind::VariableDeclarationList)?
            .parent()?;
        // Why `undefined`: outside a loop head, a declaration without an initializer starts there.
        if loop_node.kind() == Kind::VariableStatement || loop_node.kind() == Kind::ForStatement {
            return Some(RegexpMatchSource::Absent);
        }
        if loop_node.kind() != Kind::ForOfStatement {
            return None;
        }
        let iterated = loop_node.as_for_in_or_of_statement().expression();
        if iterated.kind() != Kind::CallExpression {
            return None;
        }
        let site = crate::site::Site::of_tsrs_call(self.input.text, iterated)?;
        if !self.checked.regexp_string_match_alls.contains(&site) {
            return None;
        }
        // Why the recorded pattern: the lowering's loop gives each element its members only
        // where the call acts as the literal.
        self.checked
            .regexp_constant_patterns
            .get(&site)
            .filter(|constant| constant.acts_as_literal)
            .map(|constant| RegexpMatchSource::Element(constant.clone()))
    }

    /// The variables among `read`, and those they copy, that can carry a match, by their
    /// declaration.
    fn regexp_match_variables(
        &mut self,
        read: HashMap<InstancePosition, P<Node>>,
    ) -> HashMap<P<Node>, Variable> {
        // Why none for a cell: the write then stores into the cell, away from what is kept
        // beside the variable.
        let cells: HashSet<_> = self
            .checked
            .function_tags
            .cell_declarations()
            .map(|offset| InstancePosition::authored(offset.0))
            .collect();
        let mut pending: Vec<P<Node>> = read.into_values().collect();
        let mut variables: HashMap<P<Node>, Variable> = HashMap::default();
        let mut seen = HashSet::default();
        // Every identifier that names a variable asked about, grouped once per round of names.
        let mut identifiers: HashMap<P<Node>, Vec<P<Node>>> = HashMap::default();
        for node in self.input.nodes.clone() {
            if node.kind() == Kind::Identifier
                && crate::check::is_written(node)
                && let Some(declaration) = self.named_variable(node)
            {
                identifiers.entry(declaration).or_default().push(node);
            }
        }
        while let Some(declaration) = pending.pop() {
            if !seen.insert(declaration) {
                continue;
            }
            let Some(name) = declaration
                .name()
                .filter(|name| name.kind() == Kind::Identifier)
                .and_then(|name| self.name_start(name))
            else {
                continue;
            };
            if cells.contains(&name)
                || !(tsrs_ast::is_var_const(declaration) || tsrs_ast::is_var_let(declaration))
            {
                continue;
            }
            let mut copied = HashMap::default();
            let Some(declared) = self.regexp_match_declared(declaration, &mut copied) else {
                continue;
            };
            let code = running_code(declaration);
            let mut writes = Vec::new();
            let followed = identifiers
                .get(&declaration)
                .map_or(&[][..], Vec::as_slice)
                .iter()
                .all(|&target| {
                    let Some(write) = write_of(target) else {
                        return true;
                    };
                    // Why the code: a function that runs elsewhere cannot replace what is kept
                    // beside the variable.
                    if write.reads || !write.is_direct() || running_code(target) != code {
                        return false;
                    }
                    let Written::Value(value) = write.stored else {
                        return false;
                    };
                    let source = self.regexp_match_source(value, code, &mut copied);
                    match (self.name_start(target), source) {
                        (Some(target), Some(source)) => {
                            writes.push((target, source));
                            true
                        }
                        _ => false,
                    }
                });
            if followed {
                pending.extend(copied.into_values());
                variables.insert(
                    declaration,
                    Variable {
                        name,
                        declared,
                        writes,
                    },
                );
            }
        }
        // A copy of a variable that carries nothing leaves its holder with nothing too.
        loop {
            let names: HashSet<InstancePosition> =
                variables.values().map(|variable| variable.name).collect();
            let before = variables.len();
            variables.retain(|_, variable| {
                variable.sources().all(|source| match source {
                    RegexpMatchSource::Copy(from) => names.contains(from),
                    RegexpMatchSource::Call(_)
                    | RegexpMatchSource::Plain
                    | RegexpMatchSource::Absent
                    | RegexpMatchSource::Element(_) => true,
                })
            });
            if variables.len() == before {
                return variables;
            }
        }
    }

    /// The calls and loops whose matches the variable at `name` can hold.
    fn regexp_match_origins(
        by_name: &HashMap<InstancePosition, &Variable>,
        name: InstancePosition,
    ) -> RegexpMatchOrigins {
        let mut origins = RegexpMatchOrigins::default();
        let mut pending = vec![name];
        let mut seen = HashSet::default();
        while let Some(name) = pending.pop() {
            if !seen.insert(name) {
                continue;
            }
            for source in by_name[&name].sources() {
                let origin = match source {
                    RegexpMatchSource::Call(call) => &call.pattern,
                    RegexpMatchSource::Element(pattern) => pattern,
                    RegexpMatchSource::Plain => {
                        origins.includes_plain = true;
                        continue;
                    }
                    RegexpMatchSource::Copy(from) => {
                        pending.push(*from);
                        continue;
                    }
                    RegexpMatchSource::Absent => continue,
                };
                if !origins.patterns.contains(origin) {
                    origins.patterns.push(origin.clone());
                }
            }
        }
        origins
    }

    /// The variable that `expression` names, where it is one.
    fn regexp_receiver(&mut self, expression: P<Node>) -> Option<(InstancePosition, P<Node>)> {
        let node = wrappers::skip_outer_expressions(expression, wrappers::ANY);
        let declaration = self.named_variable(node)?;
        let name = declaration
            .name()
            .filter(|name| name.kind() == Kind::Identifier)?;
        Some((self.name_start(name)?, declaration))
    }

    /// Records, for each read of a match array's member, the variable it reads, and what that
    /// variable is given wherever it is given something.
    pub(super) fn register_regexp_matches(&mut self) {
        if self.checked.regexp_metadata_reads.is_empty()
            && !self
                .input
                .nodes
                .iter()
                .any(|node| node.kind() == Kind::ObjectBindingPattern)
        {
            return;
        }
        let nodes = self.input.nodes.clone();
        let mut reads = Vec::new();
        let mut read = HashMap::default();
        for &node in &nodes {
            let name = match node.kind() {
                Kind::PropertyAccessExpression => node.as_property_access_expression().name(),
                Kind::ElementAccessExpression => {
                    node.as_element_access_expression().argument_expression()
                }
                // A pattern reads the members of its initializer.
                Kind::VariableDeclaration => {
                    if node
                        .name()
                        .is_some_and(|name| name.kind() == Kind::ObjectBindingPattern)
                        && let Some(init) = node.initializer()
                        && let Some((start, declaration)) = self.regexp_receiver(init)
                    {
                        read.insert(start, declaration);
                    }
                    continue;
                }
                _ => continue,
            };
            let Some(site) = crate::site::Site::of_tsrs(self.input.text, name) else {
                continue;
            };
            if !self.checked.regexp_metadata_reads.contains_key(&site) {
                continue;
            }
            if let Some(receiver) = node.expression()
                && let Some((start, declaration)) = self.regexp_receiver(receiver)
            {
                read.insert(start, declaration);
                reads.push((site, start));
            }
        }
        let variables = self.regexp_match_variables(read);
        let by_name: HashMap<InstancePosition, &Variable> = variables
            .values()
            .map(|variable| (variable.name, variable))
            .collect();
        let origins: HashMap<InstancePosition, RegexpMatchOrigins> = by_name
            .keys()
            .map(|&name| (name, Self::regexp_match_origins(&by_name, name)))
            .filter(|(_, origins)| origins.includes_plain || !origins.patterns.is_empty())
            .collect();
        // A copy needs no side locals if its source can never carry metadata.
        let carried = |source: &RegexpMatchSource| match source {
            RegexpMatchSource::Copy(from) => match origins.get(from) {
                None => RegexpMatchSource::Absent,
                Some(origin) if origin.records().is_none() => RegexpMatchSource::Plain,
                Some(_) => source.clone(),
            },
            source => source.clone(),
        };
        for variable in variables.values() {
            if !origins.contains_key(&variable.name) {
                continue;
            }
            self.checked
                .regexp_match_writes
                .insert(variable.name, (variable.name, carried(&variable.declared)));
            for (target, source) in &variable.writes {
                self.checked
                    .regexp_match_writes
                    .insert(*target, (variable.name, carried(source)));
            }
        }
        self.checked.regexp_match_holders.extend(origins);
        for (site, start) in reads {
            if self.checked.regexp_match_holders.contains_key(&start) {
                self.checked.regexp_match_reads.insert(site, start);
            }
        }
        self.register_regexp_groups(&nodes);
    }

    /// The holder that `expression` names.
    fn regexp_holder(&mut self, expression: P<Node>) -> Option<InstancePosition> {
        let (start, _) = self.regexp_receiver(expression)?;
        self.checked
            .regexp_match_holders
            .contains_key(&start)
            .then_some(start)
    }

    /// The holder whose groups `expression` evaluates to: its `groups`, or a `const` that holds
    /// them.
    fn regexp_groups_origin(&mut self, expression: P<Node>) -> Option<InstancePosition> {
        let node = wrappers::skip_outer_expressions(expression, wrappers::ANY);
        if node.kind() == Kind::Identifier {
            let (start, _) = self.regexp_receiver(node)?;
            return self.checked.regexp_groups_bindings.get(&start).copied();
        }
        if node.kind() != Kind::PropertyAccessExpression {
            return None;
        }
        let member = node.as_property_access_expression();
        let site = crate::site::Site::of_tsrs(self.input.text, member.name())?;
        (self.checked.regexp_metadata_reads.get(&site) == Some(&RegexpMetadataMember::Groups))
            .then(|| self.checked.regexp_match_reads.get(&site).copied())
            .flatten()
    }

    /// The groups object binding of `const { groups } = m` or `const { groups: g } = m`, and
    /// the named-group fields of `const { x, y = ... } = m.groups`.
    fn regexp_groups_declarator_pattern(
        &mut self,
        pattern: P<Node>,
        init: P<Node>,
    ) -> Option<RegexpGroupsPattern> {
        let elements = pattern.as_binding_pattern().elements().nodes();
        if elements.is_empty()
            || !elements.iter().all(|element| {
                element.kind() == Kind::BindingElement
                    && element.as_binding_element().dot_dot_dot_token().is_none()
                    && element
                        .property_name_or_name()
                        .is_some_and(|key| key.kind() == Kind::Identifier)
                    && element
                        .name()
                        .is_some_and(|name| name.kind() == Kind::Identifier)
            })
        {
            return None;
        }
        if let [element] = elements
            && let Some(key) = element.property_name_or_name()
            && crate::check::regexp_patterns::is_groups_member(key.text())
            && element.initializer().is_none()
            && let Some(name) = element.name()
            && let Some(origin) = self.regexp_holder(init)
            && let Some(target) = self.name_start(name)
        {
            self.checked.regexp_groups_bindings.insert(target, origin);
            return Some(RegexpGroupsPattern::Alias { target });
        }
        let origin = self.regexp_groups_origin(init)?;
        Some(RegexpGroupsPattern::Fields { origin })
    }

    /// Records the groups object aliases and destructuring patterns of the holders, then the
    /// reads of named groups.
    fn register_regexp_groups(&mut self, nodes: &[P<Node>]) {
        loop {
            let mut added = 0;
            for &node in nodes {
                if node.kind() != Kind::VariableDeclaration || !tsrs_ast::is_var_const(node) {
                    continue;
                }
                let Some(name) = node.name() else {
                    continue;
                };
                let Some(start) = self.name_start(name) else {
                    continue;
                };
                let Some(init) = node.initializer() else {
                    continue;
                };
                if name.kind() == Kind::ObjectBindingPattern {
                    if self.checked.regexp_groups_patterns.contains_key(&start) {
                        continue;
                    }
                    if let Some(pattern) = self.regexp_groups_declarator_pattern(name, init) {
                        self.checked.regexp_groups_patterns.insert(start, pattern);
                        added += 1;
                    }
                } else if name.kind() == Kind::Identifier {
                    if self.checked.regexp_groups_bindings.contains_key(&start) {
                        continue;
                    }
                    if let Some(origin) = self.regexp_groups_origin(init) {
                        self.checked.regexp_groups_bindings.insert(start, origin);
                        added += 1;
                    }
                }
            }
            if added == 0 {
                break;
            }
        }
        for &node in nodes {
            if node.kind() != Kind::PropertyAccessExpression {
                continue;
            }
            let member = node.as_property_access_expression();
            let Some(receiver) = node.expression() else {
                continue;
            };
            let Some(origin) = self.regexp_groups_origin(receiver) else {
                continue;
            };
            if let Some(site) = crate::site::Site::of_tsrs(self.input.text, member.name()) {
                self.checked.regexp_group_reads.insert(site, origin);
            }
        }
    }
}
