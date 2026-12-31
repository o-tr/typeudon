//! The reads and writes of a followed value and the bindings and members it is put into.

use super::widening::{Exclusion, is_primitive};
use super::*;
use crate::check::declared_types::declared_value;
use crate::check::nullability;
use crate::check::value_flow::{
    Accessed, ElementReads, Sink, Source, Sources, Within, Written, accessed_names,
    answered_operands, named, sink, written_by,
};
use crate::wrappers;

/// What one type that is no union says of what it holds.
enum Leaf {
    Holds(Option<P<Type>>),
    Unrecognized,
}

impl Flow<'_> {
    pub(super) fn index(&mut self) -> &Index {
        if self.index.is_none() {
            self.index = Some(Index::build(self.checker, self.nodes));
        }
        self.index.as_ref().expect("built above")
    }

    pub(super) fn binding(&mut self, symbol: P<Symbol>, value: &Value) {
        for node in self.index().uses.get(&symbol).cloned().unwrap_or_default() {
            // Why not a target: assigning the binding replaces the value.
            if !is_replaced(node) {
                self.push(Holder::Expression(node), value.clone());
            }
        }
    }

    /// The value is the initializer of the declaration `node`.
    pub(super) fn declaration(&mut self, node: P<Node>, value: &Value) -> Result<(), Refusal> {
        let Some(name) = node.name() else {
            return Err(unfollowed(node));
        };
        if node.kind() == Kind::PropertyDeclaration {
            let name = member_name(name).ok_or_else(|| unfollowed(node))?;
            let owner = self.owner_of(node);
            self.field(owner, &name, value);
            return Ok(());
        }
        self.bound(name, value)
    }

    /// The value is bound to the name or pattern `name`.
    pub(super) fn bound(&mut self, name: P<Node>, value: &Value) -> Result<(), Refusal> {
        match name.kind() {
            Kind::Identifier => {
                if let Some(symbol) = self.checker.symbol_at(name) {
                    self.push(Holder::Binding(symbol), value.clone());
                }
                // A constructor's `private x` is a member of the same name too.
                if name.parent().is_some_and(|parameter| {
                    parameter.kind() == Kind::Parameter && !parameter.modifier_flags().is_empty()
                }) {
                    let owner = std::iter::successors(Some(name), |node| node.parent())
                        .find(|node| node.kind() == Kind::ClassDeclaration)
                        .and_then(|class| self.instance_of(class));
                    self.field(owner, name.text(), value);
                }
            }
            Kind::ObjectBindingPattern | Kind::ArrayBindingPattern => {
                if name.kind() == Kind::ArrayBindingPattern
                    && !self.takes_elements(Some(name), value)
                {
                    return Err(unfollowed(name));
                }
                for element in name.elements() {
                    let element = *element;
                    let Some(target) = element.name() else {
                        continue;
                    };
                    if element.as_binding_element().dot_dot_dot_token().is_some() {
                        // A rest is a copy: it shares only what the elements hold.
                        if !self.copies_nothing_shared(value) {
                            self.bound(target, value)?;
                        }
                        continue;
                    }
                    let step = if name.kind() == Kind::ArrayBindingPattern {
                        Step::Element
                    } else {
                        let key = element.property_name_or_name().unwrap_or(target);
                        Step::Member(member_name(key).ok_or_else(|| unfollowed(name))?)
                    };
                    if let Some(part) = self.part(value, &step)? {
                        self.bound(target, &part)?;
                    }
                }
            }
            _ => return Err(unfollowed(name)),
        }
        Ok(())
    }

    /// Whether an array pattern takes from `value`, or from the `holder` it is in, what
    /// [`Step::Element`] names. Iterating a `Map` hands out pairs, a level deeper.
    fn takes_elements(&mut self, holder: Option<P<Node>>, value: &Value) -> bool {
        if value.path.is_empty() {
            let narrow = self.judged(value.narrow);
            return self.iterates_elements(narrow);
        }
        // Why the holder's type: the value's path does not say what holds it.
        holder.is_some_and(|holder| {
            let held = self.checker.get_type_at_location(holder);
            self.iterates_elements(held)
        })
    }

    /// The value is assigned to `target`.
    pub(super) fn assigned(&mut self, target: P<Node>, value: &Value) -> Result<(), Refusal> {
        match target.kind() {
            Kind::Identifier => {
                if let Some(symbol) = self.checker.symbol_at(target) {
                    self.push(Holder::Binding(symbol), value.clone());
                }
            }
            Kind::PropertyAccessExpression => {
                let name = target.as_property_access_expression().name().text();
                let owner = self.receiver_of(target);
                let place = self.checker.get_type_at_location(target);
                let value = self.held_in(place, value);
                self.assigned_member(owner, name, &value)?;
            }
            Kind::ElementAccessExpression => {
                let place = self.checker.get_type_at_location(target);
                let value = self.held_in(place, value);
                return self.assigned_element(target, &value);
            }
            // Each target takes an element. The array itself is held by none of them, and a
            // primitive element is copied.
            Kind::ArrayLiteralExpression => {
                // An assigned pattern is typed as the array it spells, so what is assigned is
                // asked; one inside another names nothing to ask.
                let assigned = target
                    .parent()
                    .filter(|parent| parent.kind() == Kind::BinaryExpression)
                    .map(|assignment| assignment.as_binary_expression().right());
                if !self.takes_elements(assigned, value) {
                    return Err(unfollowed(target));
                }
                if let Some(part) = self.part(value, &Step::Element)?
                    && !(part.path.is_empty() && is_primitive(part.narrow))
                {
                    for &element in target.elements() {
                        if element.kind() != Kind::OmittedExpression {
                            self.assigned(element, &part)?;
                        }
                    }
                }
            }
            _ => return Err(unfollowed(target)),
        }
        Ok(())
    }

    /// The value is assigned to the member `name` of an `owner`.
    pub(super) fn assigned_member(
        &mut self,
        owner: Option<P<Type>>,
        name: &str,
        value: &Value,
    ) -> Result<(), Refusal> {
        self.field(owner, name, value);
        let setters = self.index().setters.get(name).cloned();
        for setter in setters.unwrap_or_default() {
            if let Some(parameter) = setter.parameters().first()
                && let Some(name) = parameter.name()
            {
                self.bound(name, value)?;
            }
        }
        Ok(())
    }

    /// The value is assigned to `receiver[key]`: an element of a collection, or else a member of
    /// an object, any one where the key is not spelled.
    fn assigned_element(&mut self, target: P<Node>, value: &Value) -> Result<(), Refusal> {
        let access = target.as_element_access_expression();
        let receiver = access.expression();
        let owner = self.receiver_of(target);
        let Some(held) = owner.filter(|&held| {
            !self.is_collection(held)
                && self
                    .checker
                    .get_index_infos_of_type_exported(held)
                    .is_empty()
        }) else {
            return self.stored_in(receiver, &value.within(Step::Element));
        };
        if let Accessed::Members(names) = accessed_names(self.checker, target) {
            for name in names {
                self.assigned_member(owner, &name, value)?;
            }
            return Ok(());
        }
        for property in self.checker.get_properties_of_type_exported(held).to_vec() {
            self.assigned_member(owner, property.name(), value)?;
        }
        Ok(())
    }

    /// `container` now holds `value` (whose path starts at the container): every holder of the
    /// container reaches it.
    pub(super) fn stored_in(&mut self, container: P<Node>, value: &Value) -> Result<(), Refusal> {
        self.trace_store(Store::Source(container), value)
    }

    fn stored_by_use(&mut self, holder: P<Node>, value: &Value) -> Result<(), Refusal> {
        self.trace_store(Store::Use(holder), value)
    }

    fn trace_store(&mut self, edge: Store, value: &Value) -> Result<(), Refusal> {
        if !self.store_seen.insert((edge, value.clone())) {
            return Ok(());
        }
        self.stores.push_back((edge, value.clone()));
        // Leave the current edge in the queue while expanding it. Recursive requests
        // only enqueue work, including back edges to a different path at the same node.
        if self.stores.len() == 1 {
            while let Some((edge, value)) = self.stores.front().cloned() {
                match edge {
                    Store::Source(node) => self.store_source(node, &value)?,
                    Store::Use(node) => self.store_use(node, &value)?,
                }
                self.stores.pop_front();
            }
        }
        Ok(())
    }

    fn store_source(&mut self, container: P<Node>, value: &Value) -> Result<(), Refusal> {
        // A container stored into itself can keep growing the path.
        if value.path.len() > PATH_LIMIT {
            return Err(unfollowed(container));
        }
        let view = self.checker.get_type_at_location(container);
        let value = &self.held_in(view, value);
        match container.kind() {
            Kind::PropertyAccessExpression => {
                let name = container.as_property_access_expression().name().text();
                let owner = self.receiver_of(container);
                self.field(owner, name, value);
                self.stored_in_member(container, owner, name, value)
            }
            Kind::Identifier => self.stored_in_variable(container, value),
            // A new container has no other holder than the one that receives it, but what it
            // holds can have: only a store into the container itself stays there.
            Kind::ArrayLiteralExpression | Kind::ObjectLiteralExpression | Kind::NewExpression => {
                self.stored_in_new(container, value)
            }
            Kind::ParenthesizedExpression
            | Kind::SatisfiesExpression
            | Kind::AsExpression
            | Kind::NonNullExpression => match container.expression() {
                Some(inner) => self.stored_in(inner, value),
                None => Err(unfollowed(container)),
            },
            Kind::ConditionalExpression => {
                let conditional = container.as_conditional_expression();
                self.stored_in(conditional.when_true(), value)?;
                self.stored_in(conditional.when_false(), value)
            }
            Kind::BinaryExpression => {
                let binary = container.as_binary_expression();
                self.stored_in(binary.left(), value)?;
                self.stored_in(binary.right(), value)
            }
            // A copy is a new container, but what it holds is shared with its source: only a
            // store into the copy itself stays there.
            Kind::CallExpression if self.answers_copy(container) => {
                only_the_container(container, value)
            }
            // A container taken out of a collection is held by that collection.
            Kind::CallExpression => match self.taken_from(container) {
                Some(receiver) => {
                    let mut taken = value.within(Step::Element);
                    taken.depth += 1;
                    self.stored_in(receiver, &taken)
                }
                None => self.stored_in_result(container, value),
            },
            _ => Err(unfollowed(container)),
        }
    }

    /// The value is stored in what `call`, of a function by name, answers: what each of its
    /// results is, which every other call of it can answer too.
    fn stored_in_result(&mut self, call: P<Node>, value: &Value) -> Result<(), Refusal> {
        let function = call
            .expression()
            .map(tsrs_ast::skip_parentheses)
            .filter(|callee| callee.kind() == Kind::Identifier)
            .and_then(|callee| named(self.checker, callee))
            .and_then(|symbol| self.only_named(symbol))
            .ok_or_else(|| unfollowed(call))?;
        if !self.answered.insert((function, value.clone())) {
            return Ok(());
        }
        let calls = self.only_calls(function).ok_or_else(|| unfollowed(call))?;
        for call in calls {
            self.push(Holder::Expression(call), value.clone());
            if value.depth > 0 {
                self.stored_by_use(call, value)?;
            }
        }
        for answered in results_of(function) {
            self.stored_in(answered, value)?;
        }
        Ok(())
    }

    /// What the member `name` holds now also holds the value, so every holder of each thing that
    /// is stored in the member does.
    fn stored_in_member(
        &mut self,
        container: P<Node>,
        owner: Option<P<Type>>,
        name: &str,
        value: &Value,
    ) -> Result<(), Refusal> {
        if !self
            .stored_members
            .insert((name.to_string(), value.clone()))
        {
            return Ok(());
        }
        let index = self.index();
        let declarations = index.declarations.get(name).cloned().unwrap_or_default();
        let reads = index.members.get(name).cloned().unwrap_or_default();
        let computed = index.computed.clone();
        let mut accesses = reads.clone();
        accesses.extend(computed.iter().copied());
        let patterns = index.patterns.get(name).cloned().unwrap_or_default();
        for declaration in declarations {
            // `({ list: other } = holder)` reads the member into another holder.
            if value.depth > 0 && declaration.parent().is_some_and(is_assigned_to) {
                return Err(unfollowed(container));
            }
            if self
                .owner_of(declaration)
                .zip(owner)
                .is_some_and(|(declared, owner)| !self.one_object(declared, owner))
            {
                continue;
            }
            let source = match declaration.kind() {
                Kind::PropertyDeclaration | Kind::PropertyAssignment => declaration.initializer(),
                Kind::ShorthandPropertyAssignment | Kind::Parameter => declaration.name(),
                Kind::GetAccessor => {
                    for answered in results_of(declaration) {
                        self.stored_in(answered, value)?;
                    }
                    continue;
                }
                _ => return Err(unfollowed(container)),
            };
            if let Some(source) = source
                && !self.literal_of_another_type(declaration, owner)
                && self.may_be_the_container(source, value)
            {
                self.stored_in(source, value)?;
            }
        }
        for access in accesses {
            let Some(written) = written_by(access) else {
                continue;
            };
            if access.kind() == Kind::PropertyAccessExpression
                && self.reads_elsewhere(owner, access, name, value)
                || access.kind() == Kind::ElementAccessExpression && !self.may_name(access, name)
            {
                continue;
            }
            // Why the parent: a destructuring assignment stores a part of its right side.
            let target = wrappers::outer(access, wrappers::TYPED);
            let assigned = target.parent().is_some_and(|parent| {
                parent.kind() == Kind::BinaryExpression
                    && parent.as_binary_expression().left() == target
            });
            let Written::Value(written) = written else {
                return Err(unfollowed(access));
            };
            if !assigned {
                return Err(unfollowed(access));
            }
            if self.may_be_the_container(written, value) {
                self.stored_in(written, value)?;
            }
        }
        // What the member's container was given holds the value too.
        if value.depth > 0 {
            // A pattern binds the container to another name.
            for element in patterns {
                let symbol = element
                    .name()
                    .filter(|name| name.kind() == Kind::Identifier)
                    .and_then(|name| self.checker.symbol_at(name))
                    .ok_or_else(|| unfollowed(element))?;
                let uses = self.index().uses.get(&symbol).cloned();
                for use_ in uses.unwrap_or_default() {
                    self.stored_by_use(use_, value)?;
                }
            }
            let keyed: Vec<_> = computed
                .into_iter()
                .filter(|&access| self.may_name(access, name))
                .collect();
            for access in reads.into_iter().chain(keyed) {
                if !is_replaced(access) && !self.reads_elsewhere(owner, access, name, value) {
                    self.stored_by_use(access, value)?;
                }
            }
        }
        Ok(())
    }

    /// A store into what the new container `container` holds reaches what it was made with.
    fn stored_in_new(&mut self, container: P<Node>, value: &Value) -> Result<(), Refusal> {
        if value.depth == 0 {
            return Ok(());
        }
        let inner = inner_of(value).ok_or_else(|| unfollowed(container))?;
        match container.kind() {
            Kind::ArrayLiteralExpression => {
                for &element in container.elements() {
                    if element.kind() == Kind::SpreadElement {
                        let spread = element.expression().ok_or_else(|| unfollowed(container))?;
                        self.stored_in(spread, value)?;
                    } else {
                        self.stored_in(element, &inner)?;
                    }
                }
                Ok(())
            }
            // An empty one holds what its holder stores, which the holder's uses say.
            Kind::NewExpression if container.arguments().is_empty() => Ok(()),
            _ => Err(unfollowed(container)),
        }
    }

    /// `holder`, a use of a container, may give it elements: those hold the value too. A use that
    /// hands the container itself on cannot be followed.
    fn store_use(&mut self, holder: P<Node>, value: &Value) -> Result<(), Refusal> {
        let inner = inner_of(value).ok_or_else(|| unfollowed(holder))?;
        let parent = holder.parent().ok_or_else(|| unfollowed(holder))?;
        match parent.kind() {
            Kind::ForOfStatement if inner.depth == 0 => Ok(()),
            Kind::ElementAccessExpression if parent.expression() == Some(holder) => {
                match written_by(parent) {
                    Some(Written::Value(written)) if is_replaced(parent) => {
                        self.stored_in(written, &inner)
                    }
                    Some(_) => Err(unfollowed(parent)),
                    None if inner.depth > 0 => self.stored_by_use(parent, &inner),
                    None => Ok(()),
                }
            }
            Kind::PropertyAccessExpression if parent.expression() == Some(holder) => {
                let Some(call) = parent.parent().filter(|call| {
                    call.kind() == Kind::CallExpression && call.expression() == Some(parent)
                }) else {
                    return Ok(());
                };
                let method = CollectionCall::of(self.checker, call)
                    .ok_or_else(|| unfollowed(call))?
                    .method;
                // Why: these answer the container itself, or pass it to their callback.
                let kept = call
                    .parent()
                    .is_some_and(|parent| parent.kind() == Kind::ExpressionStatement);
                // The collection is the parameter after the element, and after its index too.
                let before = if method == Method::Folds { 3 } else { 2 };
                let passes_it = call.arguments().first().is_some_and(|callback| {
                    let ty = self.checker.get_type_at_location(*callback);
                    self.signature(ty).is_some_and(|signature| {
                        signature.has_rest_parameter() || signature.parameters().len() > before
                    })
                });
                let answers_it = matches!(
                    method,
                    Method::Chains
                        | Method::Sorts
                        | Method::Stores {
                            answers_receiver: true,
                            ..
                        }
                );
                if answers_it && !kept || passes_it {
                    return Err(unfollowed(call));
                }
                // A different extraction can fill the same inner container. A copy or
                // callback can expose it too, without a single element result to follow.
                if inner.depth > 0 {
                    match method {
                        Method::Answers | Method::Takes => self.stored_by_use(call, &inner)?,
                        Method::Compares
                        | Method::Reads
                        | Method::Stores { .. }
                        | Method::Chains => {}
                        _ => return Err(unfollowed(call)),
                    }
                }
                // A `Map`'s key is held by it too.
                for (at, &argument) in call.arguments().iter().enumerate() {
                    if method.slot(at).is_none() {
                        continue;
                    }
                    let ty = self.checker.get_type_at_location(argument);
                    if argument.kind() == Kind::SpreadElement {
                        return Err(unfollowed(call));
                    }
                    if !is_primitive(ty) {
                        self.stored_in(argument, &inner)?;
                    }
                }
                Ok(())
            }
            _ => self.passed_on(holder, value),
        }
    }

    /// [`Self::stored_by_use`] of a use that reads no part of the container: what [`sink`] says
    /// it does with the container itself.
    fn passed_on(&mut self, holder: P<Node>, value: &Value) -> Result<(), Refusal> {
        match sink(holder) {
            // Why not an export: the importing module holds it under another name.
            Sink::Unused
                if holder
                    .parent()
                    .is_some_and(|parent| parent.kind() == Kind::ExportSpecifier) =>
            {
                Err(unfollowed(holder))
            }
            // Neither gives the container to anything.
            Sink::Unused | Sink::Compared => Ok(()),
            Sink::Through(parent) => self.stored_by_use(parent, value),
            Sink::Initializes(declaration) if is_const(declaration) => {
                let name = declaration
                    .name()
                    .filter(|name| name.kind() == Kind::Identifier)
                    .ok_or_else(|| unfollowed(holder))?;
                self.stored_in(name, value)
            }
            Sink::Returned(Some(function)) => {
                let calls = self
                    .only_calls(function)
                    .ok_or_else(|| unfollowed(holder))?;
                if self.handed_back.insert((function, value.clone())) {
                    for call in calls {
                        self.stored_by_use(call, value)?;
                    }
                }
                Ok(())
            }
            _ => Err(unfollowed(holder)),
        }
    }

    /// Whether `declaration` is in an object literal that no holder of an `owner` is.
    fn literal_of_another_type(&mut self, declaration: P<Node>, owner: Option<P<Type>>) -> bool {
        let Some(literal) = declaration
            .parent()
            .filter(|parent| parent.kind() == Kind::ObjectLiteralExpression)
        else {
            return false;
        };
        // Why a class alone: a spread carries a literal's members into an object of another type,
        // and never makes an instance of a class.
        let Some(owner) = owner.filter(|owner| self.class_of(*owner).is_some()) else {
            return false;
        };
        let literal = self.checker.get_type_at_location(literal);
        !self.checker.is_type_assignable_to_exported(literal, owner)
            && !self.checker.is_type_assignable_to_exported(owner, literal)
    }

    /// Whether `source` can be a container that the value is stored in: not where its type is
    /// another kind of thing, as `yaku` of an unrelated record is beside a list of that name.
    fn may_be_the_container(&mut self, source: P<Node>, value: &Value) -> bool {
        let declared = self.checker.get_type_at_location(source);
        let held = self.checker.get_non_nullable_type(declared);
        value.path.first() != Some(&Step::Element)
            || self.is_collection(held)
            // Why the declared type: a `T` loses its null as `T & {}`.
            || self.mentions_parameter(declared)
            || held
                .flags()
                .intersects(TypeFlags::Unknown | TypeFlags::Union | TypeFlags::Intersection)
    }

    /// Whether an element access can name the member `name`.
    fn may_name(&mut self, access: P<Node>, name: &str) -> bool {
        let parts = access.as_element_access_expression();
        if let Accessed::Members(names) = accessed_names(self.checker, access) {
            return names.iter().any(|named| named == name);
        }
        let receiver = self.checker.get_type_at_location(parts.expression());
        let receiver = self.checker.get_non_nullable_type(receiver);
        !is_container(self.checker, receiver)
            && (self
                .checker
                .get_property_of_type_exported(receiver, name)
                .is_some()
                || !self
                    .checker
                    .get_index_infos_of_type_exported(receiver)
                    .is_empty())
    }

    /// Why a `const` alone: a parameter's container is also held by its caller, and a variable
    /// that is assigned again holds several. One that starts as another holder's container shares
    /// it with that holder.
    fn stored_in_variable(&mut self, name: P<Node>, value: &Value) -> Result<(), Refusal> {
        // A shorthand names its property and the variable it reads.
        let symbol = match name.parent().filter(|parent| {
            parent.kind() == Kind::ShorthandPropertyAssignment && parent.name() == Some(name)
        }) {
            Some(shorthand) => self
                .checker
                .get_shorthand_assignment_value_symbol(Some(shorthand)),
            None => self.checker.symbol_at(name),
        };
        let declared = symbol.and_then(|symbol| {
            let declaration = symbol.value_declaration()?;
            let constant = declaration.kind() == Kind::VariableDeclaration
                && declaration
                    .parent()
                    .is_some_and(|list| list.flags().intersects(tsrs_ast::NodeFlags::Const));
            constant
                .then(|| declaration.initializer())
                .flatten()
                .map(|initializer| (symbol, initializer))
        });
        let Some((symbol, initializer)) = declared else {
            return match symbol {
                Some(symbol) => self.stored_in_parameter(name, symbol, value),
                None => Err(unfollowed(name)),
            };
        };
        self.push(Holder::Binding(symbol), value.clone());
        // What was stored in the container through this name holds the value too.
        if value.depth > 0 && self.stored_variables.insert((symbol, value.clone())) {
            let uses = self.index().uses.get(&symbol).cloned();
            for use_ in uses.unwrap_or_default() {
                self.stored_by_use(use_, value)?;
            }
        }
        self.stored_in(initializer, value)
    }

    /// The value is stored in what a function's parameter holds, so every caller's argument holds
    /// it. Only a declared function that is nothing but called names all its callers, and only a
    /// parameter that is never assigned holds what they pass.
    fn stored_in_parameter(
        &mut self,
        name: P<Node>,
        symbol: P<Symbol>,
        value: &Value,
    ) -> Result<(), Refusal> {
        if !self.stored.insert((symbol, value.clone())) {
            return Ok(());
        }
        let parameter = symbol
            .value_declaration()
            .filter(|declaration| declaration.kind() == Kind::Parameter)
            .filter(|parameter| {
                parameter
                    .as_parameter_declaration()
                    .dot_dot_dot_token()
                    .is_none()
            })
            .ok_or_else(|| unfollowed(name))?;
        let assigned = self
            .index()
            .uses
            .get(&symbol)
            .is_some_and(|uses| uses.iter().any(|use_| is_replaced(*use_)));
        let function = parameter.parent().ok_or_else(|| unfollowed(name))?;
        let at = taken_parameters(function)
            .iter()
            .position(|p| *p == parameter)
            .ok_or_else(|| unfollowed(name))?;
        // Why the parameter's own elements alone: what else its containers were given is not
        // followed from here.
        if assigned || value.depth > 0 {
            return Err(unfollowed(name));
        }
        self.push(Holder::Binding(symbol), value.clone());
        // It is the parameter's container where no argument is.
        if let Some(initializer) = parameter.initializer() {
            self.stored_in(initializer, value)?;
        }
        match function.kind() {
            Kind::FunctionDeclaration => {
                let callees = function
                    .name()
                    .and_then(|function| self.checker.symbol_at(function))
                    .map(|symbol| self.index().uses.get(&symbol).cloned().unwrap_or_default())
                    .ok_or_else(|| unfollowed(name))?;
                self.stored_in_arguments(function, at, callees, value)
            }
            Kind::MethodDeclaration => {
                let callees = self.calls_of_method(function, name)?;
                self.stored_in_arguments(function, at, callees, value)
            }
            Kind::Constructor => self.stored_in_constructions(function, at, name, value),
            Kind::ArrowFunction | Kind::FunctionExpression if at == 0 => self
                .stored_in_accumulator(function, symbol, value)
                .unwrap_or_else(|| Err(unfollowed(name))),
            _ => Err(unfollowed(name)),
        }
    }

    /// Stores the value in the argument at `at` of each `new` that runs `constructor`, where
    /// those are all that do: no class is below its own.
    fn stored_in_constructions(
        &mut self,
        constructor: P<Node>,
        at: usize,
        stored: P<Node>,
        value: &Value,
    ) -> Result<(), Refusal> {
        let class = constructor.parent().ok_or_else(|| unfollowed(stored))?;
        let news = self
            .made_below(class)
            .filter(|classes| classes.len() == 1)
            .filter(|_| !self.index().with_arguments.contains(&constructor))
            .and_then(|_| self.news(class))
            .ok_or_else(|| unfollowed(stored))?;
        for new in news {
            let arguments = new.arguments();
            let argument = arguments
                .get(at)
                .copied()
                .filter(|_| {
                    !arguments[..=at]
                        .iter()
                        .any(|argument| argument.kind() == Kind::SpreadElement)
                })
                .ok_or_else(|| unfollowed(new))?;
            self.stored_in(argument, value)?;
        }
        Ok(())
    }

    /// Stores the value in the argument at `at` of each call that `callees` are the callee of.
    fn stored_in_arguments(
        &mut self,
        function: P<Node>,
        at: usize,
        callees: Vec<P<Node>>,
        value: &Value,
    ) -> Result<(), Refusal> {
        for callee in callees {
            let call = callee
                .parent()
                .filter(|call| {
                    call.kind() == Kind::CallExpression && call.expression() == Some(callee)
                })
                .ok_or_else(|| unfollowed(callee))?;
            let argument = call
                .arguments()
                .get(at)
                .copied()
                // Why any spread: it moves the position that each argument after it fills.
                .filter(|_| {
                    !call.arguments()[..=at]
                        .iter()
                        .any(|argument| argument.kind() == Kind::SpreadElement)
                })
                .ok_or_else(|| unfollowed(callee))?;
            if self.other_call(function, call, at, value) {
                continue;
            }
            self.stored_in(argument, value)?;
        }
        Ok(())
    }

    /// Every access that can call the method `method`. A use that is not a call refuses in
    /// [`Self::stored_in_arguments`]; one that names the method without an access, here.
    fn calls_of_method(
        &mut self,
        method: P<Node>,
        stored: P<Node>,
    ) -> Result<Vec<P<Node>>, Refusal> {
        let name = method
            .name()
            .and_then(member_name)
            .filter(|_| {
                method
                    .parent()
                    .is_some_and(|class| class.kind() == Kind::ClassDeclaration)
            })
            .ok_or_else(|| unfollowed(stored))?;
        let index = self.index();
        // Why the strings: an event is sent to a method by its name.
        if index.patterns.contains_key(&name) || index.strings.contains(&name) {
            return Err(unfollowed(stored));
        }
        let accesses = index.members.get(&name).cloned().unwrap_or_default();
        for access in index.computed.clone() {
            let receiver = access.as_element_access_expression().expression();
            let receiver = self.checker.get_type_at_location(receiver);
            let receiver = self.checker.get_non_nullable_type(receiver);
            if !is_container(self.checker, receiver)
                && self
                    .checker
                    .get_property_of_type_exported(receiver, &name)
                    .is_some()
            {
                return Err(unfollowed(access));
            }
        }
        Ok(accesses
            .into_iter()
            .filter(|access| {
                access
                    .expression()
                    .is_none_or(|receiver| self.may_be_method_of(method, receiver))
            })
            .collect())
    }

    /// The value is stored in the accumulator of a fold: in the initial value, or an element where
    /// there is none, in whatever else the callback answers, and in the result. `None` where
    /// `function` is no fold's callback.
    fn stored_in_accumulator(
        &mut self,
        function: P<Node>,
        accumulator: P<Symbol>,
        value: &Value,
    ) -> Option<Result<(), Refusal>> {
        let call = function
            .parent()
            .filter(|call| call.kind() == Kind::CallExpression)
            .filter(|call| call.arguments().first() == Some(&function))?;
        let (receiver, method) = self.collection_call(call)?;
        if method != Method::Folds {
            return None;
        }
        let initial = match call.arguments().get(1) {
            Some(&initial) => self.stored_in(initial, value),
            None => self.stored_in(receiver, &value.within(Step::Element)),
        };
        if initial.is_err() {
            return Some(initial);
        }
        self.push(Holder::Expression(call), value.clone());
        for answered in results_of(function) {
            let same = answered.kind() == Kind::Identifier
                && self.checker.symbol_at(answered) == Some(accumulator);
            if !same && let Err(reason) = self.stored_in(answered, value) {
                return Some(Err(reason));
            }
        }
        Some(Ok(()))
    }

    /// The receiver and the method of a call of a collection's method.
    fn collection_call(&mut self, call: P<Node>) -> Option<(P<Node>, Method)> {
        let callee = call
            .expression()
            .filter(|callee| callee.kind() == Kind::PropertyAccessExpression)?;
        let access = callee.as_property_access_expression();
        let receiver = access.expression();
        let held = self.checker.get_type_at_location(receiver);
        let held = self.checker.get_non_nullable_type(held);
        if !self.is_collection(held) {
            return None;
        }
        Some((receiver, CollectionCall::of(self.checker, call)?.method))
    }

    /// Whether `call` answers a new collection, which nothing else holds.
    pub(super) fn answers_copy(&mut self, call: P<Node>) -> bool {
        self.array_from(call).is_some()
            || self.collection_call(call).is_some_and(|(_, method)| {
                matches!(
                    method,
                    Method::Copies
                        | Method::Concats
                        | Method::Splice
                        | Method::Filters
                        | Method::Maps
                        | Method::FlatMaps
                )
            })
    }

    /// The collection that a call of one of its element-answering methods reads.
    fn taken_from(&mut self, call: P<Node>) -> Option<P<Node>> {
        self.collection_call(call)
            .filter(|(_, method)| matches!(method, Method::Answers | Method::Takes))
            .map(|(receiver, _)| receiver)
    }

    /// The value is held by the member `name` of `owner`, so by every member of the name that a
    /// holder of an `owner` can read.
    pub(super) fn field(&mut self, owner: Option<P<Type>>, name: &str, value: &Value) {
        let index = self.index();
        let mut reads = index.members.get(name).cloned().unwrap_or_default();
        let patterns = index.patterns.get(name).cloned().unwrap_or_default();
        for access in index.computed.clone() {
            if self.may_name(access, name) {
                reads.push(access);
            }
        }
        for access in reads {
            if !is_replaced(access) && !self.reads_elsewhere(owner, access, name, value) {
                self.push(Holder::Expression(access), value.clone());
            }
        }
        for element in patterns {
            if let Some(target) = element.name()
                && let Some(symbol) = self.checker.symbol_at(target)
            {
                self.push(Holder::Binding(symbol), value.clone());
            }
        }
    }

    /// What `step` reads from the value, or `None` where it reads something else.
    pub(super) fn part(&mut self, value: &Value, step: &Step) -> Result<Option<Value>, Refusal> {
        if let Some((first, rest)) = value.path.split_first() {
            if first == step {
                return Ok(Some(Value {
                    narrow: value.narrow,
                    path: rest.to_vec(),
                    parameter: value.parameter,
                    depth: 0,
                }));
            }
            // Only these are known to read none of what is held: another member, and a member of
            // a list that no number names. Why not the rest: neither step says what the other is
            // to it.
            let holds_nothing = match (first, step) {
                (Step::Member(_), Step::Member(_)) => true,
                (Step::Element, Step::Member(name)) => name.parse::<usize>().is_err(),
                _ => false,
            };
            return if holds_nothing {
                Ok(None)
            } else {
                Err("what it reads of a holder of the value cannot be told".to_string())
            };
        }
        Ok(match step {
            Step::Member(name) => self.member_type(value.narrow, name).map(Value::of),
            Step::Element => self
                .element_type(value.narrow)?
                .map(|element| Value::of(self.protected(element))),
            Step::Result => self.signature(value.narrow).map(|signature| {
                Value::of(
                    self.checker
                        .get_return_type_of_signature_exported(signature),
                )
            }),
            // Only the proof walk ([`whole`]) makes this step, and it reads no types.
            Step::MapValue => None,
        })
    }

    pub(super) fn member_type(&mut self, ty: P<Type>, name: &str) -> Option<P<Type>> {
        let ty = self.protected(ty);
        if let Some(property) = self.checker.get_property_of_type_exported(ty, name) {
            return Some(element_types::symbol_type(self.checker, property));
        }
        if ty.flags().intersects(TypeFlags::Union) {
            // Why each part: a union has no property that one of its members lacks. Why the
            // objects alone: nothing writes a member of a primitive.
            let mut parts = ty.types().to_vec();
            parts.retain(|part| part.flags().intersects(TypeFlags::Object));
            let held: Vec<_> = parts
                .into_iter()
                .filter_map(|part| self.member_type(part, name))
                .collect();
            return self.either(held);
        }
        self.checker
            .get_index_infos_of_type_exported(ty)
            .first()
            .map(|info| info.value_type())
    }

    fn either(&mut self, types: Vec<P<Type>>) -> Option<P<Type>> {
        match types[..] {
            [] => None,
            [one] => Some(one),
            _ => Some(self.checker.get_union_type_exported(&types)),
        }
    }

    /// The type of what an array, tuple, `Map`, `Set` or index signature holds, `None` where `ty`
    /// holds no elements, and a refusal where that cannot be told.
    pub(super) fn element_type(&mut self, ty: P<Type>) -> Result<Option<P<Type>>, Refusal> {
        self.held_type(ty, Self::own_element_type)
    }

    /// The type of the keys of a `Map`, answered as [`Self::element_type`] is.
    pub(super) fn key_type(&mut self, ty: P<Type>) -> Result<Option<P<Type>>, Refusal> {
        self.held_type(ty, Self::own_key_type)
    }

    /// What `leaf` answers for `ty`, taken apart into the types it can be.
    ///
    /// Why intersections part by part: only a reference has type arguments, and a test such as
    /// `set instanceof Map` types a collection as `Set<W> & Map<any, any>`.
    ///
    /// Why a union with one part that cannot be told cannot be told at all: a consumer does
    /// nothing where there is no answer, and the other parts do not say what that one holds.
    fn held_type(
        &mut self,
        ty: P<Type>,
        leaf: fn(&mut Self, P<Type>) -> Leaf,
    ) -> Result<Option<P<Type>>, Refusal> {
        // Why the constraint first: a generic has no elements of its own though its constraint
        // may, and `protected` answers `T & {}` for one, whose parts hold `T` again.
        let ty = if ty.flags().intersects(TypeFlags::Instantiable) {
            // One without a constraint, or with a generic one, has no elements to name.
            let Some(constraint) = self
                .checker
                .get_base_constraint_of_type_exported(ty)
                .filter(|constraint| !constraint.flags().intersects(TypeFlags::Instantiable))
            else {
                return Ok(None);
            };
            constraint
        } else {
            ty
        };
        let ty = self.protected(ty);
        let union = ty.flags().intersects(TypeFlags::Union);
        if union || ty.flags().intersects(TypeFlags::Intersection) {
            let mut held = Vec::new();
            let mut untold = None;
            for part in ty.types().to_vec() {
                match self.held_type(part, leaf) {
                    Ok(answer) => held.extend(answer),
                    Err(reason) => untold = Some(reason),
                }
            }
            // One part of an intersection that answers says what every value of it holds.
            return match untold {
                Some(reason) if union || held.is_empty() => Err(reason),
                _ => Ok(self.either(held)),
            };
        }
        match leaf(self, ty) {
            Leaf::Holds(held) => Ok(held),
            Leaf::Unrecognized => Err(self.unnamed_elements(ty)),
        }
    }

    fn unnamed_elements(&mut self, ty: P<Type>) -> Refusal {
        format!(
            "what a `{}` holds cannot be told",
            self.checker.type_to_string_exported(ty)
        )
    }

    fn own_element_type(&mut self, ty: P<Type>) -> Leaf {
        if is_container(self.checker, ty) {
            let held = crate::type_arguments(self.checker, ty).to_vec();
            return Leaf::Holds(self.either(held));
        }
        if let Some(info) = self.checker.get_index_infos_of_type_exported(ty).first() {
            return Leaf::Holds(Some(info.value_type()));
        }
        if self.is_library_collection(ty) && widening::is_reference(ty) {
            return Leaf::Holds(crate::type_arguments(self.checker, ty).last().copied());
        }
        if let Some(held) = self.library_iterated(ty) {
            return Leaf::Holds(Some(held));
        }
        // What nothing iterates, and no primitive, has members and no elements.
        if !ty.flags().intersects(TypeFlags::Object) || !self.has_member_of(ty, "Iterable") {
            return Leaf::Holds(None);
        }
        Leaf::Unrecognized
    }

    fn own_key_type(&mut self, ty: P<Type>) -> Leaf {
        if is_container(self.checker, ty)
            || !widening::is_reference(ty)
            || !self.is_library_collection(ty)
        {
            return Leaf::Holds(None);
        }
        Leaf::Holds(match crate::type_arguments(self.checker, ty)[..] {
            [key, _] => Some(key),
            _ => None,
        })
    }

    /// What a write into a value of `ty` is judged by: [`Self::protected`] of the constraint, where
    /// `ty` is a type parameter. Why not for a value that is followed on: held as its parameter, it
    /// is tied to one instantiation.
    pub(super) fn judged(&mut self, ty: P<Type>) -> P<Type> {
        let ty = self.resolved(ty);
        self.protected(ty)
    }

    /// `ty` without the parts that no write can break: `null`, and in a union a whole primitive
    /// such as `number`. Why: `N | number` has no member of `N`, and a write reaches `N`'s.
    pub(super) fn protected(&mut self, ty: P<Type>) -> P<Type> {
        let ty = self.checker.get_non_nullable_type(ty);
        if !ty.flags().intersects(TypeFlags::Union) {
            return ty;
        }
        let kept: Vec<_> = ty
            .types()
            .iter()
            .copied()
            .filter(|&part| !widening::takes_all_it_stores(part))
            .collect();
        match kept[..] {
            [] => ty,
            [one] => one,
            _ if kept.len() == ty.types().len() => ty,
            _ => self.checker.get_union_type_exported(&kept),
        }
    }

    /// Whether `ty` is an array, a tuple or a collection the project does not declare, which
    /// stores through `add`, or can be one, as a value of a type parameter can.
    pub(super) fn is_collection(&mut self, ty: P<Type>) -> bool {
        let ty = self.resolved(ty);
        if ty.flags().intersects(TypeFlags::Union) {
            let parts = ty.types().to_vec();
            return parts.into_iter().any(|part| self.is_collection(part));
        }
        is_container(self.checker, ty) || self.is_library_collection(ty) || self.extends_list(ty)
    }

    /// Whether an array is among the base types of the interface `ty`, as of a match array, so
    /// that it takes a store as that array does.
    fn extends_list(&mut self, ty: P<Type>) -> bool {
        if !ty.flags().intersects(TypeFlags::Object) {
            return false;
        }
        // The bases are those of the generic interface that `ty` refers to.
        let declared = ty
            .object_flags()
            .intersects(ObjectFlags::Reference)
            .then(|| ty.target())
            .flatten()
            .unwrap_or(ty);
        declared.object_flags().intersects(ObjectFlags::Interface)
            && self
                .checker
                .get_base_types_exported(declared)
                .to_vec()
                .into_iter()
                .any(|base| is_container(self.checker, base) || self.extends_list(base))
    }

    /// Whether `ty` is a list or the default library's `Set`: a collection that iterates itself
    /// and hands out what it holds at [`Step::Element`] and nothing else.
    pub(super) fn iterates_own_elements(&mut self, ty: P<Type>) -> bool {
        is_container(self.checker, ty) || self.is_library_type(ty, &["Set", "ReadonlySet"])
    }

    /// Whether iterating a `held` hands out the elements of `value`. Why not by the holder alone:
    /// an array hands out its own elements under any type it is held as, an `Iterable` or what a
    /// test made of a type parameter.
    pub(super) fn iterates_value(&mut self, held: P<Type>, narrow: P<Type>, value: &Value) -> bool {
        self.iterates_elements(held)
            || value.path.is_empty() && value.depth == 0 && self.checker.is_array_type(narrow)
    }

    /// Whether iterating a `held` hands out the elements of the followed value `narrow`: a list,
    /// or a `Set` iterated as one. Why the holder too: a library call can put a `Set` in an array
    /// that is then followed as the `Set` itself.
    pub(super) fn iterates_as(&mut self, held: P<Type>, narrow: P<Type>) -> bool {
        is_container(self.checker, narrow)
            || self.is_library_type(narrow, &["Set", "ReadonlySet"])
                && self.is_library_type(held, &["Set", "ReadonlySet"])
    }

    /// Whether iterating a `held` hands out what is held at [`Step::Element`]: a list, a `Set`,
    /// an iterator of the default library's collections, or a generator, whose elements are what
    /// it yields.
    /// Why not a `Map` or any `Iterable`: iterating one can hand out pairs, a level deeper.
    pub(super) fn iterates_elements(&mut self, held: P<Type>) -> bool {
        // A union hands out its elements there where every member does.
        if held.flags().intersects(TypeFlags::Union) {
            return held
                .types()
                .iter()
                .all(|member| self.iterates_elements(*member));
        }
        self.iterates_own_elements(held)
            || self.is_library_type(held, &["Generator"])
            || self.collection_iterator_element(held).is_some()
    }

    /// What one of the default library's iterators or iterables hands out: its first type
    /// argument.
    ///
    /// Why apart from [`Flow::is_collection`]: nothing stores into one, so a consumer that
    /// accepts a value for having elements asks this first.
    pub(super) fn library_iterated(&mut self, ty: P<Type>) -> Option<P<Type>> {
        if let Some(held) = self.collection_iterator_element(ty) {
            return Some(held);
        }
        crate::check::held_generators::handed_out(self.checker, ty)?
            .first()
            .copied()
    }

    /// What an iterator of the default library's collections hands out: its first type argument.
    pub(super) fn collection_iterator_element(&mut self, ty: P<Type>) -> Option<P<Type>> {
        if !self.is_library_type(ty, &["ArrayIterator", "MapIterator", "SetIterator"]) {
            return None;
        }
        crate::type_arguments(self.checker, ty).first().copied()
    }

    fn is_library_type(&mut self, ty: P<Type>, names: &[&str]) -> bool {
        ty.symbol().is_some_and(|symbol| {
            names.iter().any(|name| {
                self.checker
                    .get_global_symbol_exported(name, tsrs_ast::SymbolFlags::Type, None)
                    == Some(symbol)
            })
        })
    }

    fn is_library_collection(&mut self, ty: P<Type>) -> bool {
        self.is_library_type(ty, &["ReadonlyMap", "ReadonlySet"])
            || ["set", "add"].iter().any(|method| {
                self.checker
                    .get_property_of_type_exported(ty, method)
                    .is_some_and(|property| {
                        property
                            .declarations()
                            .iter()
                            .all(|declaration| !self.declared.contains(declaration))
                    })
            })
    }

    /// `access` reads or writes the member `name` of the value.
    pub(super) fn member(
        &mut self,
        access: P<Node>,
        name: &str,
        value: &Value,
    ) -> Result<(), Refusal> {
        if let Some(call) = access.parent()
            && call.kind() == Kind::CallExpression
            && call.expression() == Some(access)
            && value.path.first() != Some(&Step::Member(name.to_string()))
        {
            return self.method(call, access, name, value);
        }
        let step = Step::Member(name.to_string());
        if let Some(written) = written_by(access) {
            let accessed = accessed_names(self.checker, access);
            if value.path.is_empty() && self.breaks_tuple(value.narrow, &accessed) {
                return Err(breaks_tuple(access));
            }
            if value.path.is_empty() && self.write_member(access, name, value.narrow, written)? {
                return Ok(());
            }
            if !answers_old_value(access) {
                return Ok(());
            }
        }
        if let Some(part) = self.part(value, &step)? {
            self.push(Holder::Expression(access), part);
        }
        Ok(())
    }

    /// The known own member places that an access writes to.
    fn write_member(
        &mut self,
        access: P<Node>,
        name: &str,
        narrow: P<Type>,
        written: Written,
    ) -> Result<bool, Refusal> {
        let narrow = self.held_by(narrow, access);
        let places = self.member_places(narrow, name);
        if places.is_empty() {
            return Ok(false);
        }
        self.write_through(access, written, &places)?;
        Ok(true)
    }

    /// `access` reads or writes an element of the value.
    pub(super) fn element(&mut self, access: P<Node>, value: &Value) -> Result<(), Refusal> {
        if matches!(value.path.first(), Some(Step::Member(_)))
            || value.path.is_empty() && {
                let narrow = self.judged(value.narrow);
                !is_container(self.checker, narrow)
                    && self
                        .checker
                        .get_index_infos_of_type_exported(narrow)
                        .is_empty()
            }
        {
            return self.keyed(access, value);
        }
        if let Some(written) = written_by(access) {
            if value.path.is_empty() {
                let narrow = self.held_by(value.narrow, access);
                let accessed = accessed_names(self.checker, access);
                if self.breaks_tuple(narrow, &accessed) {
                    return Err(breaks_tuple(access));
                }
                let places = self.element_places(narrow, &accessed)?;
                if !places.is_empty() {
                    return self.write_through(access, written, &places);
                }
            }
            if !answers_old_value(access) {
                return Ok(());
            }
        }
        if let Some(part) = self.part(value, &Step::Element)? {
            self.push(Holder::Expression(access), part);
        }
        Ok(())
    }

    /// Whether a write of the member or element `accessed` can give a tuple of `ty` a length that
    /// its type excludes, or be to any of several positions of different types. A member that is no
    /// cell is `length`.
    pub(super) fn breaks_tuple(&mut self, ty: P<Type>, accessed: &Accessed) -> bool {
        self.arms(ty).into_iter().any(|arm| {
            let limited = match accessed {
                Accessed::Element(_) => widening::excludes_longer(arm),
                Accessed::Members(_) | Accessed::Any => widening::limits_length(arm),
            };
            (limited || widening::positions_differ(self.checker, arm))
                && !self.names_cells(arm, accessed)
        })
    }

    /// Whether a call of `method` can leave a tuple of `ty` with a length, or in a position with a
    /// value, that its type excludes.
    pub(super) fn call_breaks_tuple(&mut self, ty: P<Type>, method: Method) -> bool {
        self.arms(ty)
            .into_iter()
            .any(|arm| method.breaks_tuple(self.checker, arm))
    }

    /// Whether every value of the accessed key names a cell that the tuple `tuple` has.
    fn names_cells(&mut self, tuple: P<Type>, accessed: &Accessed) -> bool {
        let Some(names) = accessed.known_names() else {
            return false;
        };
        !names.is_empty()
            && names.iter().all(|name| {
                cell_index(name).is_some()
                    && self
                        .checker
                        .get_property_of_type_exported(tuple, name)
                        .is_some()
            })
    }

    /// The members of the union `narrow` that the receiver of `access` can be: all of them, but
    /// for one that a test on the receiver has excluded.
    fn held_by(&mut self, narrow: P<Type>, access: P<Node>) -> P<Type> {
        let narrow = self.judged(narrow);
        let Some(receiver) = self.receiver_of(access) else {
            return narrow;
        };
        if !narrow.flags().intersects(TypeFlags::Union) {
            return narrow;
        }
        let kept: Vec<_> = narrow
            .types()
            .to_vec()
            .into_iter()
            .filter(|&part| {
                self.checker.is_type_assignable_to_exported(part, receiver)
                    || self.checker.is_type_assignable_to_exported(receiver, part)
            })
            .collect();
        self.either(kept).unwrap_or(narrow)
    }

    /// `ty`, or what a type parameter or an indexed access of one can be.
    pub(super) fn resolved(&mut self, ty: P<Type>) -> P<Type> {
        // Why before `null` is left out: what is left of a `T` is `T & {}`.
        let ty = if ty
            .flags()
            .intersects(TypeFlags::Instantiable | TypeFlags::Intersection)
        {
            self.checker
                .get_base_constraint_of_type_exported(ty)
                .unwrap_or(ty)
        } else {
            ty
        };
        self.checker.get_non_nullable_type(ty)
    }

    /// The objects that a value of `ty` can be: itself, or each object member of a union. Why the
    /// objects alone: nothing writes into a primitive.
    pub(super) fn arms(&mut self, ty: P<Type>) -> Vec<P<Type>> {
        let ty = self.judged(ty);
        if !ty.flags().intersects(TypeFlags::Union) {
            return vec![ty];
        }
        let mut arms = Vec::new();
        for part in ty.types().to_vec() {
            // Why resolved: the `T` of `T | B` is an object no flag says is one.
            let part = self.resolved(part);
            if part.flags().intersects(TypeFlags::Union) {
                arms.extend(self.arms(part));
            } else if !is_primitive(part) {
                arms.push(part);
            }
        }
        arms
    }

    /// What the member `name` of a `ty` takes, one type for each member of a union. Why apart from
    /// [`Self::member_type`]: a read answers any of them, and a write must suit every one.
    pub(super) fn member_places(&mut self, ty: P<Type>, name: &str) -> Vec<P<Type>> {
        self.arms(ty)
            .into_iter()
            .filter_map(|arm| self.member_type(arm, name))
            .collect()
    }

    /// `member_places` of the elements.
    pub(super) fn element_places(
        &mut self,
        ty: P<Type>,
        accessed: &Accessed,
    ) -> Result<Vec<P<Type>>, Refusal> {
        let mut places = Vec::new();
        for arm in self.arms(ty) {
            places.extend(self.element_place(arm, accessed)?);
        }
        Ok(places)
    }

    /// The names of the properties of every member of `ty`.
    pub(super) fn property_names(&mut self, ty: P<Type>) -> Vec<String> {
        let mut names: Vec<String> = Vec::new();
        for arm in self.arms(ty) {
            for property in self.checker.get_properties_of_type_exported(arm).to_vec() {
                if !names.iter().any(|name| name == property.name()) {
                    names.push(property.name().to_string());
                }
            }
        }
        names
    }

    fn element_place(
        &mut self,
        narrow: P<Type>,
        accessed: &Accessed,
    ) -> Result<Option<P<Type>>, Refusal> {
        let narrow = self.judged(narrow);
        if tsrs_checker::is_tuple_type_exported(narrow)
            && let Some(at) = single_cell(accessed)
        {
            return Ok(crate::type_arguments(self.checker, narrow).get(at).copied());
        }
        self.element_type(narrow)
    }

    /// An element access of an object: a member by its name.
    fn keyed(&mut self, access: P<Node>, value: &Value) -> Result<(), Refusal> {
        if let Accessed::Members(names) = accessed_names(self.checker, access) {
            for name in names {
                self.member(access, &name, value)?;
            }
            return Ok(());
        }
        // A key that names no member can name the one the value is held under.
        if let Some(Step::Member(name)) = value.path.first() {
            return self.member(access, &name.clone(), value);
        }
        for name in self.property_names(value.narrow) {
            self.member(access, &name, value)?;
        }
        Ok(())
    }

    /// `written` is stored by `access` where the value's own type takes each of `places`.
    fn write_through(
        &mut self,
        access: P<Node>,
        written: Written,
        places: &[P<Type>],
    ) -> Result<(), Refusal> {
        for &place in places {
            match written {
                Written::Value(written) => self.store(written, Some(access), place)?,
                Written::Unspelled(by) => {
                    if !self.takes_unspelled(access, place) {
                        return Err(unfollowed(by));
                    }
                }
            }
        }
        Ok(())
    }

    /// The expression `written` is stored where the value's own type takes `place`.
    pub(super) fn write(&mut self, written: P<Node>, place: P<Type>) -> Result<(), Refusal> {
        self.store(written, None, place)
    }

    /// [`Self::write`], where `target` is the access that stores, if one does.
    fn store(
        &mut self,
        written: P<Node>,
        target: Option<P<Node>>,
        place: P<Type>,
    ) -> Result<(), Refusal> {
        // Why not by the type of the expression: it says `boolean`, and what is stored is
        // `undefined`.
        if written.kind() == Kind::DeleteExpression {
            let dead = written
                .parent()
                .is_some_and(|statement| self.dead_deletes.contains(&statement));
            return if dead
                || widening::takes_removal(place)
                || target
                    .is_some_and(|access| self.restored_delete(written, access, place).is_some())
            {
                Ok(())
            } else {
                Err(format!(
                    "`{}` removes what its own type requires",
                    tsrs_scanner::get_text_of_node(written)
                ))
            };
        }
        // Only this store is discharged. Replacement checks still require a
        // strict match, and the record layouts must still share storage.
        match self.classified_store(written, target, place) {
            None | Some(Exclusion::RestoredMissingRequired(_)) => Ok(()),
            Some(Exclusion::MissingRequired(_) | Exclusion::Other) => Err(format!(
                "`{}` writes it what its own type excludes",
                tsrs_scanner::get_text_of_node(written)
            )),
        }
    }

    pub(super) fn store_exclusion(
        &mut self,
        written: P<Node>,
        target: Option<P<Node>>,
        place: P<Type>,
    ) -> Option<widening::Exclusion> {
        // Why the declared type too: a test or an assignment may have narrowed the written value
        // and no longer hold of it, and what is stored is read at the narrower type of its object.
        let new = widening::is_known(self.checker, written);
        let outdated = declared_value(self.checker, written).is_some_and(|declared| {
            declared != self.checker.get_type_at_location(written)
                && !self.takes(place, declared, new)
        });
        // Why before what follows: it reads types, which say that a missed read is present. Only
        // storing a member back over itself changes nothing whatever it reads.
        let missed = !target.is_some_and(|target| self.same_member(written, target))
            && self.may_be_missed(written, place, false);
        if missed {
            return Some(widening::Exclusion::Other);
        }
        // The declared type of a fresh literal comes from the literal itself.
        // Two queries can give distinct types. Keep the declared refusal even
        // then, but let the walk explain it for a record of literal values.
        let reason = if outdated && !matches!(origin(written), Origin::Literal) {
            widening::Exclusion::Other
        } else {
            Walk::strict(self.checker, self.declared)
                .argument_exclusion(place, written)
                .or(outdated.then_some(widening::Exclusion::Other))?
        };
        if self.moves_within(written)
            || target.is_some_and(|target| self.keeps_place(written, target, place))
        {
            return None;
        }
        Some(reason)
    }

    /// Whether a place of type `place` can be given any value of type `stored`. With `new`, what
    /// the parts of a new value share with another name is judged by the caller.
    pub(super) fn takes(&mut self, place: P<Type>, stored: P<Type>, new: bool) -> bool {
        !widening::adds_absent(self.checker, place, stored)
            && !Walk::strict(self.checker, self.declared).receives_stored(place, stored, new)
    }

    /// Whether every value that `written` can be is one `place` takes, or is what `target`
    /// already holds: storing that changes nothing.
    fn keeps_place(&mut self, written: P<Node>, target: P<Node>, place: P<Type>) -> bool {
        if self.same_member(written, target) {
            return true;
        }
        let Some(operands) = answered_operands(written) else {
            return false;
        };
        operands.into_iter().all(|(operand, present)| {
            let mut stored = self.checker.get_type_at_location(operand);
            if present {
                stored = self.checker.get_non_nullable_type(stored);
            }
            self.takes(place, stored, false) && !self.may_be_missed(operand, place, present)
                || self.keeps_place(operand, target, place)
        })
    }

    /// Whether `read` and `target` name one member of one object. Why the object must be a
    /// binding that keeps its value: what is evaluated between them could give it another.
    fn same_member(&mut self, read: P<Node>, target: P<Node>) -> bool {
        if read.kind() != Kind::PropertyAccessExpression
            || target.kind() != Kind::PropertyAccessExpression
        {
            return false;
        }
        let read = read.as_property_access_expression();
        let target = target.as_property_access_expression();
        if read.name().text() != target.name().text() {
            return false;
        }
        let (from, into) = (read.expression(), target.expression());
        if from.kind() != Kind::Identifier || into.kind() != Kind::Identifier {
            return from.kind() == Kind::ThisKeyword && into.kind() == Kind::ThisKeyword;
        }
        self.same_binding(from, into)
    }

    /// Whether `read` and `target` name one binding that keeps its value. Why a `const` or a
    /// parameter that nothing assigns alone: a `var` can be declared again, and another binding
    /// can be given something else between the read and the store.
    fn same_binding(&mut self, read: P<Node>, target: P<Node>) -> bool {
        read.kind() == Kind::Identifier
            && target.kind() == Kind::Identifier
            && self.unassigned(target).is_some_and(|symbol| {
                self.checker.symbol_at(read) == Some(symbol)
                    && symbol.value_declaration().is_some_and(|declaration| {
                        is_const(declaration) || declaration.kind() == Kind::Parameter
                    })
            })
    }

    /// Whether `written` puts back into an array an element that is there: every source of its
    /// value is an element of that array, and it is shown not to be `undefined`, which a read past
    /// the end or of a hole answers.
    pub(super) fn moves_within(&mut self, written: P<Node>) -> bool {
        let into = written.parent().and_then(|parent| match parent.kind() {
            Kind::BinaryExpression => {
                let target = parent.as_binary_expression().left();
                (target.kind() == Kind::ElementAccessExpression)
                    .then(|| target.expression())
                    .flatten()
            }
            Kind::CallExpression => parent
                .expression()
                .filter(|callee| callee.kind() == Kind::PropertyAccessExpression)
                .and_then(|callee| callee.expression()),
            _ => None,
        });
        let Some(within) = into.and_then(|into| self.own_elements(into)) else {
            return false;
        };
        if !self.is_shown_present(written) {
            return false;
        }
        if self.sources.is_none() {
            self.sources = Some(Box::new(Sources::new(self.checker, self.nodes, &[])));
        }
        let Some(sources) = &self.sources else {
            return false;
        };
        let spelled = sources.of(
            self.checker,
            written,
            false,
            ElementReads::Of(within),
            false,
            // Why a reassigned variable on the way ends it: a function can assign it after the
            // test that showed its value present.
            |_, source, _| match source {
                Source::Parameter(_) | Source::Member(_) | Source::Made(_) | Source::Reassigned => {
                    None
                }
            },
        );
        spelled.is_some()
    }

    /// Whether `written` names a binding that keeps its value, at a use where its type excludes
    /// `undefined`. Why a name alone: a test of an element or a member no longer holds after a
    /// write or a call that the checker does not follow.
    fn is_shown_present(&mut self, written: P<Node>) -> bool {
        let written = wrappers::skip_outer_expressions(written, wrappers::TYPED);
        if written.kind() != Kind::Identifier || self.unassigned(written).is_none() {
            return false;
        }
        !nullability::may_be_undefined(self.checker.get_type_at_location(written))
    }

    /// The array `into` names, where its elements all have places of one type and nothing gives
    /// the name another array.
    fn own_elements(&mut self, into: P<Node>) -> Option<Within> {
        if into.kind() != Kind::Identifier {
            return None;
        }
        let ty = self.checker.get_type_at_location(into);
        // Why arrays alone: the keys of an object or a tuple name places of their own types.
        if !self
            .arms(ty)
            .into_iter()
            .all(|arm| self.checker.is_array_type(arm))
        {
            return None;
        }
        let array = self.unassigned(into)?;
        let declaration = array.value_declaration()?;
        let scope = if declaration.kind() == Kind::Parameter {
            declaration.parent()?
        } else if is_const(declaration) {
            let holder = declaration.parent()?.parent()?;
            if holder.kind() == Kind::VariableStatement {
                holder.parent()?
            } else {
                holder
            }
        } else {
            return None;
        };
        Some(Within { array, scope })
    }

    /// Whether a copy of the collection `value` holds only primitives of its own.
    pub(super) fn copies_nothing_shared(&mut self, value: &Value) -> bool {
        // Only the existing list/tuple proof has no independent keys or
        // unknown iteration route to follow.
        let narrow = self.judged(value.narrow);
        if !value.path.is_empty() || !is_container(self.checker, narrow) {
            return false;
        }
        self.part(value, &Step::Element)
            .ok()
            .flatten()
            .is_some_and(|element| {
                element.path.is_empty() && {
                    let narrow = self.checker.get_non_nullable_type(element.narrow);
                    is_primitive(narrow)
                }
            })
    }

    pub(super) fn spread_element(&mut self, spread: P<Node>, value: &Value) -> Result<(), Refusal> {
        let source = spread.expression().ok_or_else(|| unfollowed(spread))?;
        let held = self.checker.get_type_at_location(source);
        let held = self.checker.get_non_nullable_type(held);
        let narrow = self.judged(value.narrow);
        if !self.iterates_value(held, narrow, value)
            || value.path.is_empty()
                && !self.iterates_as(held, narrow)
                // A generator of primitives held as a view hands out copies.
                && !self.hands_out_copies(narrow)
        {
            return Err(unfollowed(spread));
        }
        if self.copies_nothing_shared(value) {
            return Ok(());
        }
        // A list's push of a spread puts the elements where it holds its own. Why not the source
        // itself: a list that receives a `Set`'s elements is no `Set`.
        if let Some(receiver) = self.stored_by_method(spread) {
            return match self.part(value, &Step::Element)? {
                Some(part) => self.stored_in(receiver, &part.within(Step::Element)),
                None => Ok(()),
            };
        }
        let Some(literal) = spread
            .parent()
            .filter(|parent| parent.kind() == Kind::ArrayLiteralExpression)
        else {
            return Err(unfollowed(spread));
        };
        if let Some(part) = self.part(value, &Step::Element)? {
            self.push(Holder::Expression(literal), part.within(Step::Element));
        }
        Ok(())
    }

    /// The array whose method stores the arguments that `argument` is one of.
    fn stored_by_method(&mut self, argument: P<Node>) -> Option<P<Node>> {
        let call = argument
            .parent()
            .filter(|parent| parent.kind() == Kind::CallExpression)?;
        let callee = call
            .expression()
            .filter(|callee| callee.kind() == Kind::PropertyAccessExpression)?;
        let access = callee.as_property_access_expression();
        let receiver = access.expression();
        let held = self.checker.get_type_at_location(receiver);
        let held = self.checker.get_non_nullable_type(held);
        (is_listed(self.checker, held)
            && CollectionCall::of(self.checker, call)?.method.stores_any())
        .then_some(receiver)
    }

    /// `{ ...value }` copies the members: what they hold is shared with the copy.
    pub(super) fn spread_object(&mut self, spread: P<Node>, value: &Value) {
        let Some(literal) = spread.parent() else {
            return;
        };
        if !value.path.is_empty() {
            self.push(Holder::Expression(literal), value.clone());
            return;
        }
        for name in self.property_names(value.narrow) {
            let Some(held) = self.member_type(value.narrow, &name) else {
                continue;
            };
            let step = Step::Member(name);
            self.push(Holder::Expression(literal), Value::of(held).within(step));
        }
    }

    pub(super) fn for_of(&mut self, statement: P<Node>, value: &Value) -> Result<(), Refusal> {
        let parts = statement.as_for_in_or_of_statement();
        for part in self.handed_out(statement, parts.expression(), value)? {
            self.loop_binding(parts.initializer(), &part)?;
        }
        Ok(())
    }

    fn loop_binding(&mut self, initializer: P<Node>, part: &Value) -> Result<(), Refusal> {
        if initializer.kind() != Kind::VariableDeclarationList {
            return self.assigned(initializer, part);
        }
        let list = initializer.as_variable_declaration_list();
        for &declaration in list.declarations().nodes() {
            let Some(name) = declaration.name() else {
                return Err(unfollowed(initializer));
            };
            self.bound(name, part)?;
        }
        Ok(())
    }
}

/// The canonical index `name` spells, where it spells one.
fn cell_index(name: &str) -> Option<usize> {
    let at = name.parse::<usize>().ok()?;
    (at.to_string() == name).then_some(at)
}

/// The one cell name `accessed` is known to spell, where it is a canonical index.
fn single_cell(accessed: &Accessed) -> Option<usize> {
    let [name] = accessed.known_names()? else {
        return None;
    };
    cell_index(name)
}

/// Whether the value of the assignment to `target` can be what `target` held before it.
fn answers_old_value(target: P<Node>) -> bool {
    let target = wrappers::outer(target, wrappers::TYPED);
    target.parent().is_some_and(|parent| {
        parent.kind() == Kind::BinaryExpression && {
            let binary = parent.as_binary_expression();
            binary.left() == target
                && matches!(
                    binary.operator_token().kind(),
                    Kind::BarBarEqualsToken
                        | Kind::AmpersandAmpersandEqualsToken
                        | Kind::QuestionQuestionEqualsToken
                )
        }
    })
}

fn is_replaced(node: P<Node>) -> bool {
    let node = wrappers::outer(node, wrappers::TYPED);
    node.parent().is_some_and(|parent| {
        parent.kind() == Kind::BinaryExpression && {
            let binary = parent.as_binary_expression();
            binary.left() == node && binary.operator_token().kind() == Kind::EqualsToken
        }
    })
}

/// Consume one outstanding extraction, preserving the path inside the stored value.
fn inner_of(value: &Value) -> Option<Value> {
    let (Step::Element, rest) = value.path.split_first()? else {
        return None;
    };
    Some(Value {
        narrow: value.narrow,
        path: rest.to_vec(),
        parameter: value.parameter,
        depth: value.depth.checked_sub(1)?,
    })
}

/// A store of the value, whose path starts at the new container `container`, stays there only as
/// one of its own elements.
fn only_the_container(container: P<Node>, value: &Value) -> Result<(), Refusal> {
    if value.depth == 0 {
        Ok(())
    } else {
        Err(unfollowed(container))
    }
}

/// Whether `literal` is, or is in, the pattern of a destructuring assignment.
fn is_assigned_to(literal: P<Node>) -> bool {
    std::iter::successors(Some(literal), |node| node.parent()).any(|node| {
        node.parent().is_some_and(|parent| {
            parent.kind() == Kind::BinaryExpression && {
                let binary = parent.as_binary_expression();
                binary.left() == node && binary.operator_token().kind() == Kind::EqualsToken
            }
        })
    })
}

fn is_const(declaration: P<Node>) -> bool {
    declaration.kind() == Kind::VariableDeclaration
        && declaration
            .parent()
            .is_some_and(|list| list.flags().intersects(tsrs_ast::NodeFlags::Const))
}
