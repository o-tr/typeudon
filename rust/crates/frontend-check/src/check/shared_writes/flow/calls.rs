//! A followed value that is called, passed to a call, returned or given a method call.

use super::widening::is_primitive;
use super::*;
use crate::check::registration::never_a_thenable;
use crate::check::value_flow::is_generator;

impl Flow<'_> {
    pub(super) fn signature(&mut self, ty: P<Type>) -> Option<P<tsrs_checker::Signature>> {
        called_signature(self.checker, ty)
    }

    /// `call` calls the followed value.
    pub(super) fn invoked(&mut self, call: P<Node>, value: &Value) -> Result<(), Refusal> {
        if value.path.is_empty() {
            let Some(signature) = self.signature(value.narrow) else {
                return Ok(());
            };
            return self.accepts(call, signature);
        }
        if !self.other_answer(call, value)
            && let Some(part) = self.part(value, &Step::Result)?
        {
            self.push(Holder::Expression(call), part);
        }
        Ok(())
    }

    /// Whether the arguments of `call` are ones the followed function takes, following what it
    /// returns.
    fn accepts(
        &mut self,
        call: P<Node>,
        signature: P<tsrs_checker::Signature>,
    ) -> Result<(), Refusal> {
        for (at, argument) in call.arguments().iter().enumerate() {
            let taken = self.checker.get_type_at_position_exported(signature, at);
            if argument.kind() == Kind::SpreadElement {
                return Err(unfollowed(call));
            }
            if Walk::new(self.checker, self.declared).receives_argument(taken, *argument) {
                return Err(format!(
                    "`{}` passes what its own parameter excludes",
                    tsrs_scanner::get_text_of_node(call)
                ));
            }
            self.called_as(*argument, taken)?;
        }
        let result = self
            .checker
            .get_return_type_of_signature_exported(signature);
        self.push(Holder::Expression(call), Value::of(result));
        Ok(())
    }

    /// `call` calls the member `name`, read by `access`, of the followed value.
    pub(super) fn method(
        &mut self,
        call: P<Node>,
        access: P<Node>,
        name: &str,
        value: &Value,
    ) -> Result<(), Refusal> {
        if name == "next" && self.steps(call, access, value)? {
            return Ok(());
        }
        let narrow = self.judged(value.narrow);
        let collection = if value.path.is_empty() {
            self.is_collection(narrow)
        } else {
            value.path.first() == Some(&Step::Element)
        };
        if collection {
            let receiver = access.expression().ok_or_else(|| unfollowed(call))?;
            return self.collection_method(call, receiver, value);
        }
        if !value.path.is_empty() {
            return self.on_holder(call, access, name, value);
        }
        // Why the holder's type where the value's lacks the member: what runs is then declared
        // by a type the value is held as.
        let Some(method) = self.member_type(narrow, name) else {
            return self.on_holder(call, access, name, value);
        };
        let ours = self.member_declared(narrow, name);
        match self.signature(method) {
            Some(signature) if ours => self.accepts(call, signature),
            // What the library declares says nothing of where the value goes, so only an answer
            // that cannot hold it is left, of a value that the call has nothing to write in. A
            // generic of the library holds values of its type arguments, and some hand out copies
            // of them alone.
            Some(_)
                if is_primitive(self.checker.get_type_at_location(call))
                    && !self.library_can_write(narrow)?
                    || self
                        .arms(narrow)
                        .into_iter()
                        .all(|arm| self.hands_out_copies(arm)) =>
            {
                Ok(())
            }
            Some(_) => Err(unfollowed(call)),
            None => Err(unfollowed(access)),
        }
    }

    /// Whether a method that the library declares can write in a value of `ty`: call the function
    /// that it is, or store where it holds more than the members that the project names. Why a copied
    /// element too: `push` of an array with members of its own stores any other in its place.
    fn library_can_write(&mut self, ty: P<Type>) -> Result<bool, Refusal> {
        Ok(self.parts_of(ty)?.into_iter().any(|(step, _)| match step {
            Step::Member(_) => false,
            Step::Element | Step::Result | Step::MapValue => true,
        }))
    }

    /// `call` calls the member `name` of an object that is or holds the followed value, so the
    /// body it runs can reach the value through `this`. That is followed where the project declares the
    /// member: a class's by name and an object literal's from the literal.
    fn on_holder(
        &mut self,
        call: P<Node>,
        access: P<Node>,
        name: &str,
        value: &Value,
    ) -> Result<(), Refusal> {
        let receiver = access.expression().ok_or_else(|| unfollowed(call))?;
        let holder = self.checker.get_type_at_location(receiver);
        let holder = self.checker.get_non_nullable_type(holder);
        // Why no answer is enough where the value itself is the receiver: its own type says
        // nothing of what the member does with it.
        if self.member_declared(holder, name)
            || !value.path.is_empty() && is_primitive(self.checker.get_type_at_location(call))
        {
            return Ok(());
        }
        Err(unfollowed(call))
    }

    /// Whether the project declares the member `name` of `ty`.
    fn member_declared(&mut self, ty: P<Type>, name: &str) -> bool {
        self.checker
            .get_property_of_type_exported(ty, name)
            .is_some_and(|property| {
                property
                    .declarations()
                    .iter()
                    .any(|declaration| self.declared.contains(declaration))
            })
    }

    /// Follows what `next`, called with nothing on an iterator of the default library, answers:
    /// its `value` is what the iterator hands out. `false` where that does not say all that the
    /// answer holds, so the call is judged as any other.
    ///
    /// Why the view must return a primitive: the `value` of a finished step is what the generator
    /// returned, which is not followed. A held generator that returns nothing is typed so
    /// (`held_iterators`); one typed to return `any` or an object could write it.
    ///
    /// Why the view must name a wider yield: what follows is judged by the view's types, and a
    /// binding retyped to what it holds (`const it: Seen = g()`) names the narrow one, which
    /// says nothing of the annotation a write goes through.
    fn steps(&mut self, call: P<Node>, access: P<Node>, value: &Value) -> Result<bool, Refusal> {
        if !value.path.is_empty() || !call.arguments().is_empty() {
            return Ok(false);
        }
        let narrow = self.judged(value.narrow);
        let receiver = access.expression().ok_or_else(|| unfollowed(call))?;
        let view = self.checker.get_type_at_location(receiver);
        let view = self.checker.get_non_nullable_type(view);
        let (Some(_), Some(viewed)) = (self.library_iterated(narrow), self.library_iterated(view))
        else {
            return Ok(false);
        };
        if !self
            .generic_arguments(view)
            .and_then(|arguments| arguments.get(1).copied())
            .is_some_and(is_primitive)
        {
            return Ok(false);
        }
        let Some(element) = self.part(value, &Step::Element)? else {
            return Ok(false);
        };
        if !self.differs(element.narrow, viewed) {
            return Ok(false);
        }
        self.push(
            Holder::Expression(call),
            element.within(Step::Member("value".to_string())),
        );
        Ok(true)
    }

    /// The type arguments of `ty`, where it is one generic type that has some. None for a union or
    /// an interface, of which nothing is known here.
    fn generic_arguments(&mut self, ty: P<Type>) -> Option<Vec<P<Type>>> {
        (ty.flags().intersects(TypeFlags::Object)
            && ty.object_flags().intersects(ObjectFlags::Reference))
        .then(|| self.checker.get_type_arguments_exported(ty).to_vec())
        .filter(|arguments| !arguments.is_empty())
    }

    /// Whether everything `ty` is generic over is copied, so that no write through what it hands
    /// out reaches the value. Why `false` where its arguments cannot be read.
    pub(super) fn hands_out_copies(&mut self, ty: P<Type>) -> bool {
        self.generic_arguments(ty)
            .is_some_and(|arguments| arguments.into_iter().all(is_copied))
    }

    fn collection_method(
        &mut self,
        call: P<Node>,
        access: P<Node>,
        value: &Value,
    ) -> Result<(), Refusal> {
        let Some(method) = CollectionCall::of(self.checker, call).map(|found| found.method) else {
            return Err(unfollowed(call));
        };
        if value.path.is_empty() {
            let narrow = self.judged(value.narrow);
            if self.call_breaks_tuple(narrow, method) {
                return Err(breaks_tuple(call));
            }
        }
        let element = self.part(value, &Step::Element)?;
        // Why the receiver's type: the followed value can be what the collection holds.
        let receiver = self.checker.get_type_at_location(access);
        let receiver = self.checker.get_non_nullable_type(receiver);
        let listed = is_container(self.checker, receiver);
        let arguments = call.arguments();
        if (method == Method::Entries || method == Method::Visits)
            && let Some([key, item]) = self.map_entry(call, receiver, value)?
        {
            if method == Method::Visits {
                self.callback(arguments.first(), &[(0, &item), (1, &key), (2, value)])?;
            } else {
                for pair in Self::entry_values([key, item]) {
                    self.push(Holder::Expression(call), pair.within(Step::Element));
                }
            }
            return Ok(());
        }
        let own_elements = self.iterates_own_elements(receiver);
        if !listed
            && matches!(
                method,
                Method::Entries | Method::Finds | Method::Filters | Method::Maps | Method::FlatMaps
            )
            || !own_elements && method == Method::Visits
        {
            return Err(unfollowed(call));
        }
        let narrow = self.judged(value.narrow);
        if method.stores_any()
            && value.path.is_empty()
            && let Some(element) = &element
        {
            // Why each member: a union of arrays takes what every one of them does.
            let mut places = Vec::new();
            for arm in self.arms(narrow) {
                places.extend(self.element_type(arm)?.map(|place| self.protected(place)));
            }
            if places.is_empty() {
                places.push(element.narrow);
            }
            let stored = arguments
                .iter()
                .enumerate()
                .filter(|&(at, _)| method.slot(at) == Some(StoredAs::Element));
            for (_, argument) in stored {
                if argument.kind() == Kind::SpreadElement {
                    return Err(unfollowed(call));
                }
                for &place in &places {
                    self.write(*argument, place)?;
                }
            }
        }
        // The first argument of `Map.set` is stored as a key.
        if matches!(method, Method::Stores { from: 1, .. })
            && value.path.is_empty()
            && let Some(argument) = arguments.first()
        {
            for arm in self.arms(narrow) {
                if let Some(key) = self.key_type(arm)? {
                    self.write(*argument, key)?;
                }
            }
        }
        let Some(element) = element else {
            return Ok(());
        };
        let copied = element.within(Step::Element);
        if let Some(at) = method.receiver_parameter() {
            self.callback(arguments.first(), &[(at, value)])?;
        }
        match method {
            Method::Compares | Method::Reads => {}
            // A list's keys are positions. Those of any other collection can be the followed
            // value, which its element stands for too.
            Method::Keys => {
                if !listed {
                    // Why the key type too: a followed `Map` itself has keys that its element,
                    // the value, does not stand for.
                    let keys = if value.path.is_empty() {
                        self.key_type(narrow)?
                    } else {
                        None
                    };
                    if let Some(key) = keys {
                        self.push(
                            Holder::Expression(call),
                            Value::of(key).within(Step::Element),
                        );
                    }
                    self.push(Holder::Expression(call), copied);
                }
            }
            Method::Entries => {
                if !self.copies_nothing_shared(value) {
                    return Err(unfollowed(call));
                }
            }
            Method::Stores {
                answers_receiver, ..
            } => {
                if answers_receiver {
                    self.push(Holder::Expression(call), value.clone());
                }
            }
            Method::Answers | Method::Takes => self.push(Holder::Expression(call), element),
            Method::Copies | Method::Concats | Method::Splice => {
                self.push(Holder::Expression(call), copied)
            }
            Method::Chains => self.push(Holder::Expression(call), value.clone()),
            Method::Sorts => {
                self.callback(arguments.first(), &[(0, &element), (1, &element)])?;
                self.push(Holder::Expression(call), value.clone());
            }
            Method::Visits | Method::Finds | Method::Filters | Method::Maps | Method::FlatMaps => {
                // A `Set` passes the element where a list passes its position.
                if !listed {
                    self.callback(arguments.first(), &[(1, &element)])?;
                }
                self.callback(arguments.first(), &[(0, &element)])?;
                if method == Method::Finds {
                    self.push(Holder::Expression(call), element);
                } else if method == Method::Filters {
                    self.push(Holder::Expression(call), copied);
                }
            }
            Method::Folds => {
                self.callback(arguments.first(), &[(1, &element)])?;
                // Without an initial value the first element stands in its place.
                if arguments.len() < 2 {
                    self.accumulated(call, &element)?;
                }
            }
        }
        Ok(())
    }

    /// `value` is an accumulator of the fold `call`: the initial value, the element that stands
    /// for it, or what the callback answers. The next run receives it, and the call can answer
    /// it.
    fn accumulated(&mut self, call: P<Node>, value: &Value) -> Result<(), Refusal> {
        self.callback(call.arguments().first(), &[(0, value)])?;
        self.push(Holder::Expression(call), value.clone());
        Ok(())
    }

    /// The function `callback` receives each value at its position.
    pub(super) fn callback(
        &mut self,
        callback: Option<&P<Node>>,
        received: &[(usize, &Value)],
    ) -> Result<(), Refusal> {
        let Some(&callback) = callback else {
            return Ok(());
        };
        // A function the project does not declare writes nothing of the project's.
        if self.is_host(callback) {
            return Ok(());
        }
        for (_, value) in received {
            self.given_to(callback, value)?;
        }
        self.runs(&callback, received)
    }

    /// The project functions that `callback` can be are called with what is `received`.
    pub(super) fn runs(
        &mut self,
        &callback: &P<Node>,
        received: &[(usize, &Value)],
    ) -> Result<(), Refusal> {
        if self.is_host(callback) {
            return Ok(());
        }
        let Some(functions) = self.targets(callback) else {
            return Err(unfollowed(callback));
        };
        for function in functions {
            for &(at, value) in received {
                // Why not by the callback's type: a method of another instantiation can be held
                // as a function that takes the value's own type.
                let given = if function == callback {
                    value.clone()
                } else {
                    value.of_any_instance()
                };
                self.passed_at(function, at, &given)?;
            }
        }
        Ok(())
    }

    pub(super) fn is_host(&mut self, node: P<Node>) -> bool {
        self.checker.symbol_at(node).is_some_and(|symbol| {
            let declarations = symbol.declarations();
            !declarations.is_empty()
                && declarations
                    .iter()
                    .all(|declaration| !self.declared.contains(declaration))
        })
    }

    /// The project functions a call of `callee` can run, where what is written names them: a
    /// function written there, a function declaration or a constant that holds one function.
    pub(super) fn named_targets(&mut self, callee: P<Node>) -> Option<Vec<P<Node>>> {
        if matches!(
            callee.kind(),
            Kind::ArrowFunction | Kind::FunctionExpression
        ) {
            return Some(vec![callee]);
        }
        let member = callee.kind() == Kind::PropertyAccessExpression;
        let local = if member {
            crate::check::called_body::local_value_symbol(self.checker, callee)
        } else {
            self.checker.symbol_at(callee)
        };
        let declarations = local.map_or(&[][..], |symbol| symbol.declarations());
        if !member
            && !declarations.is_empty()
            && declarations.iter().all(|declaration| {
                matches!(
                    declaration.kind(),
                    Kind::FunctionDeclaration | Kind::MethodDeclaration
                )
            })
        {
            return Some(declarations.to_vec());
        }
        local.and_then(constant_function).map(|one| vec![one])
    }

    /// The project functions a call of `callee` can run. Why by type where one body is not named:
    /// any function the callee's type takes can be the value it holds. `None` where no function
    /// of the project is found.
    fn targets(&mut self, callee: P<Node>) -> Option<Vec<P<Node>>> {
        if let Some(named) = self.named_targets(callee) {
            return Some(named);
        }
        let member = callee.kind() == Kind::PropertyAccessExpression;
        let symbol = if member {
            crate::check::called_body::possible_symbol(self.checker, callee)
        } else {
            self.checker.symbol_at(callee)
        };
        let declarations = symbol.map_or_else(Vec::new, |symbol| symbol.declarations().to_vec());
        let method = !declarations.is_empty()
            && declarations.iter().all(|declaration| {
                matches!(
                    declaration.kind(),
                    Kind::MethodDeclaration | Kind::MethodSignature
                )
            });
        let mut targets = Vec::new();
        if member {
            let name = callee.as_property_access_expression().name();
            let named = self.index().functions.get(name.text()).cloned();
            let receiver = callee.as_property_access_expression().expression();
            for target in named.unwrap_or_default() {
                if self.may_be_method_of(target, receiver) {
                    targets.push(target);
                }
            }
        }
        if method {
            return (!targets.is_empty()).then_some(targets);
        }
        let taken = self.checker.get_type_at_location(callee);
        let taken = self.checker.get_non_nullable_type(taken);
        let mut found = !targets.is_empty();
        for function in self.index().values.clone() {
            if !self.is_taken_as_value(function) {
                continue;
            }
            let ty = self.checker.get_type_at_location(function);
            // Why any where `taken` names a type parameter: the function is written for what an
            // instantiation gives, which is not assignable to the parameter.
            found |= self.checker.is_type_assignable_to_exported(ty, taken)
                || self.takes_parameter(taken) && self.signature(ty).is_some();
            // Why also one that `taken` does not take: it can be held as `taken` through a third
            // type, which neither of the two need be assignable to.
            targets.push(function);
        }
        // Why none where no function fits: the value the callee holds is then one that no function
        // here names.
        found.then_some(targets)
    }

    /// Whether a function of type `ty` is passed a value of a type parameter.
    fn takes_parameter(&mut self, ty: P<Type>) -> bool {
        let Some(signature) = self.signature(ty) else {
            return false;
        };
        (0..crate::check::signature_positions::count(self.checker, signature)).any(|at| {
            let taken = self.checker.get_type_at_position_exported(signature, at);
            self.mentions_parameter(taken)
        })
    }

    /// Whether anything but a call names `function`, so that a function value can hold it.
    fn is_taken_as_value(&mut self, function: P<Node>) -> bool {
        let binding = match function.kind() {
            Kind::FunctionDeclaration => function.name(),
            Kind::ArrowFunction | Kind::FunctionExpression => function
                .parent()
                .filter(|parent| {
                    parent.kind() == Kind::VariableDeclaration
                        && parent
                            .parent()
                            .is_some_and(|list| list.flags().intersects(tsrs_ast::NodeFlags::Const))
                })
                .and_then(|parent| parent.name()),
            _ => None,
        };
        // Why a method and every other literal: they are held wherever their object is.
        let Some(symbol) = binding.and_then(|name| self.checker.symbol_at(name)) else {
            return true;
        };
        // A function expression's own name can hand it on too.
        let own = function
            .name()
            .filter(|_| function.kind() == Kind::FunctionExpression)
            .and_then(|name| self.checker.symbol_at(name));
        [Some(symbol), own].into_iter().flatten().any(|symbol| {
            self.index().uses.get(&symbol).is_some_and(|uses| {
                uses.iter()
                    .any(|use_| value_flow::called_by(*use_).is_none())
            })
        })
    }

    /// The followed value is the argument `node` of `call`.
    pub(super) fn argument(
        &mut self,
        call: P<Node>,
        node: P<Node>,
        value: &Value,
    ) -> Result<(), Refusal> {
        let Some(index) = call.arguments().iter().position(|a| *a == node) else {
            return Ok(());
        };
        for at in widening::argument_parameters(self.checker, call, index) {
            self.argument_at(call, at, value)?;
        }
        Ok(())
    }

    /// The followed value fills the parameter at `at` of what `call` calls.
    fn argument_at(&mut self, call: P<Node>, at: usize, value: &Value) -> Result<(), Refusal> {
        let signature = self.checker.get_resolved_signature_exported(call);
        let declaration = signature.declaration();
        let callee = call.expression().ok_or_else(|| unfollowed(call))?;
        let constructs = call.kind() == Kind::NewExpression || callee.kind() == Kind::SuperKeyword;
        let remote = !constructs && self.runs_elsewhere(callee);
        // An imported peer method is outside the executable inventory, but
        // it still owes the same reference contract as a serialized interface.
        if let Some(declaration) = declaration
            && !self.declared.contains(&declaration)
            && !(remote
                && crate::check::in_original_module(declaration)
                && crate::check::owner_references::public_method(declaration))
        {
            return self.library_argument(call, at, value);
        }
        let targets = if constructs {
            let constructor = self.calls.of(self.checker, self.nodes, call);
            Some(vec![constructor.ok_or_else(|| unfollowed(call))?])
        } else {
            self.given_to(callee, value)?;
            self.targets(callee)
        };
        let taken = self.checker.get_type_at_position_exported(signature, at);
        // Why first: a body here of the same name says nothing of the one that the handle runs.
        let targets = if remote {
            let taken = self.host.map_or(taken, |host| {
                host.native.storage_types.local(self.checker, taken)
            });
            if !value.path.is_empty()
                || Walk::strict(self.checker, self.declared).reference_breaks(value.narrow, taken)
            {
                return Err(unfollowed(call));
            }
            targets.unwrap_or_default()
        } else {
            targets.ok_or_else(|| unfollowed(call))?
        };
        let named = declaration.and_then(implementation);
        for target in targets {
            // The signature says what instantiation runs only of the body that it is written for.
            let given = if named == Some(target) {
                self.held_in(taken, value)
            } else {
                value.of_any_instance()
            };
            self.passed_at(target, at, &given)?;
        }
        Ok(())
    }

    /// Whether `callee` is a method of another behaviour, whose body is in another program.
    fn runs_elsewhere(&mut self, callee: P<Node>) -> bool {
        if callee.kind() != Kind::PropertyAccessExpression {
            return false;
        }
        let receiver = callee.as_property_access_expression().expression();
        let held = self.checker.get_type_at_location(receiver);
        let held = self.checker.get_non_nullable_type(held);
        crate::check::called_body::is_handle_type(self.checker, held)
    }

    /// The followed value is the argument at `at` of a call that runs `function`. A rest
    /// parameter holds it as an element, at its own position and every later one.
    fn passed_at(&mut self, function: P<Node>, at: usize, value: &Value) -> Result<(), Refusal> {
        let rest = |p: &P<Node>| p.as_parameter_declaration().dot_dot_dot_token().is_some();
        let parameters = taken_parameters(function);
        let Some(parameter) = parameters
            .get(at)
            .or_else(|| parameters.last().filter(|p| rest(p)))
        else {
            return Ok(());
        };
        let Some(name) = parameter.name() else {
            return Ok(());
        };
        if rest(parameter) {
            self.bound(name, &value.within(Step::Element))
        } else {
            self.bound(name, value)
        }
    }

    /// Whether a call on `receiver` can run the method `target`.
    pub(super) fn may_be_method_of(&mut self, target: P<Node>, receiver: P<Node>) -> bool {
        self.calls
            .may_run(self.checker, self.nodes, receiver, target)
    }
    /// The followed value is the argument at `at` of a function the project does not declare.
    fn library_argument(&mut self, call: P<Node>, at: usize, value: &Value) -> Result<(), Refusal> {
        // The trusted singleton host action is proved independently of its
        // operand type. It neither writes nor keeps this followed argument;
        // ordinary admission still decides whether the operation can be lowered.
        if let Some(action) = self
            .host
            .and_then(|host| crate::check::registration::early_log_call(self.checker, host, call))
        {
            let effect = typeudon_externs::host_effects::host_effect(&action);
            if effect.reads_only()
                && !effect.stores.contains(at)
                && !effect.retains
                && !effect.runs_project_code
                && effect.result == typeudon_externs::host_effects::ResultKind::Scalar
            {
                return Ok(());
            }
        }
        let callee = call.expression().ok_or_else(|| unfollowed(call))?;
        if callee.kind() == Kind::PropertyAccessExpression {
            let access = callee.as_property_access_expression();
            let receiver = access.expression();
            let held = self.checker.get_type_at_location(receiver);
            let held = self.checker.get_non_nullable_type(held);
            if self.is_collection(held) {
                let method = CollectionCall::of(self.checker, call).map(|found| found.method);
                return self.collection_argument(call, receiver, method, at, value);
            }
        }
        if at == 0 && self.array_from(call).is_some() {
            return self.copied_by_from(call, value);
        }
        let answered = self.checker.get_type_at_location(call);
        // A function that answers a primitive keeps nothing the project can read back. Why not
        // one that answers nothing: it is called for what it does, as `resolve` keeps its value.
        if is_primitive(answered) && !answered.flags().intersects(TypeFlags::Void) {
            return Ok(());
        }
        let answered = self.checker.get_non_nullable_type(answered);
        // Why the keys too: a new `Map` shares those of the pairs whatever its values are.
        if value.path.is_empty()
            && !self.is_collection(value.narrow)
            && self.library_iterated(answered).is_none()
            && self
                .element_type(answered)
                .ok()
                .flatten()
                .is_some_and(is_primitive)
            && self.key_type(answered)?.is_none_or(is_primitive)
        {
            return Ok(());
        }
        // Why not `new Array(list)`, or a function that answers a collection: neither says that
        // its result holds what its argument hands out.
        if at == 0
            && call.kind() == Kind::NewExpression
            && self.is_collection(answered)
            && !is_container(self.checker, answered)
        {
            return self.collected(call, answered, value);
        }
        Err(unfollowed(call))
    }

    /// The new `Set`, `Map` or other collection `call`, of type `answered`, holds what an iteration
    /// of its argument hands out: each item, or the key and the value of each where it has keys.
    fn collected(
        &mut self,
        call: P<Node>,
        answered: P<Type>,
        value: &Value,
    ) -> Result<(), Refusal> {
        let source = first_argument(call)?;
        let keyed = self.key_type(answered)?.is_some();
        for item in self.handed_out(call, source, value)? {
            let held = if keyed {
                self.part(&item, &Step::Element)?
                    .ok_or_else(|| unfollowed(call))?
            } else {
                item
            };
            self.push(Holder::Expression(call), held.within(Step::Element));
        }
        Ok(())
    }

    /// What iterating `source`, which holds the followed value, hands out of it: an element, or
    /// for a `Map` the pairs of a key and a value.
    pub(super) fn handed_out(
        &mut self,
        call: P<Node>,
        source: P<Node>,
        value: &Value,
    ) -> Result<Vec<Value>, Refusal> {
        let held = self.checker.get_type_at_location(source);
        let held = self.checker.get_non_nullable_type(held);
        if let Some(entry) = self.map_entry(call, held, value)? {
            return Ok(Self::entry_values(entry));
        }
        Ok(self.iterated(call, source, value)?.into_iter().collect())
    }

    /// The two slots presented by iteration and by the visitor, in entry order.
    fn map_entry(
        &mut self,
        site: P<Node>,
        held: P<Type>,
        value: &Value,
    ) -> Result<Option<[Value; 2]>, Refusal> {
        if !maps::is_map(self.checker, held) {
            return Ok(None);
        }
        // A holder path records membership, not the slot. Either slot can carry the
        // followed value, so a write through either must satisfy its original type.
        if value.path.first() == Some(&Step::Element) {
            let member = self
                .part(value, &Step::Element)?
                .ok_or_else(|| unfollowed(site))?;
            return Ok(Some([member.clone(), member]));
        }
        let narrow = self.judged(value.narrow);
        if !value.path.is_empty() || !maps::is_map(self.checker, narrow) {
            return Err(unfollowed(site));
        }
        let key = self.key_type(narrow)?.ok_or_else(|| unfollowed(site))?;
        let item = self.element_type(narrow)?.ok_or_else(|| unfollowed(site))?;
        Ok(Some([Value::of(key), Value::of(item)]))
    }

    fn entry_values([key, item]: [Value; 2]) -> Vec<Value> {
        let mut pairs = vec![item.within(Step::Element)];
        if key != item {
            pairs.push(key.within(Step::Element));
        }
        pairs
    }

    /// What `call` reads of the followed value by iterating `source`, a collection that hands out
    /// its own elements.
    fn iterated(
        &mut self,
        call: P<Node>,
        source: P<Node>,
        value: &Value,
    ) -> Result<Option<Value>, Refusal> {
        let held = self.checker.get_type_at_location(source);
        let held = self.checker.get_non_nullable_type(held);
        let narrow = self.judged(value.narrow);
        if !self.iterates_value(held, narrow, value)
            || value.path.is_empty() && !self.iterates_as(held, narrow)
                // A generator of primitives held as a view hands out copies in a loop.
                && !(call.kind() == Kind::ForOfStatement && self.hands_out_copies(narrow))
        {
            return Err(unfollowed(call));
        }
        self.part(value, &Step::Element)
    }

    /// The source of a call of the default library's `Array.from`.
    pub(super) fn array_from(&mut self, call: P<Node>) -> Option<P<Node>> {
        self.calls_static(call, "ArrayConstructor", "from")
            .then(|| call.arguments().first().copied())
            .flatten()
    }

    /// Whether `call` calls the member `member` of the default library's `constructor`.
    pub(super) fn calls_static(&mut self, call: P<Node>, constructor: &str, member: &str) -> bool {
        let mut callee = call.expression();
        while let Some(inner) = callee
            .filter(|callee| callee.kind() == Kind::ParenthesizedExpression)
            .and_then(|callee| callee.expression())
        {
            callee = Some(inner);
        }
        let Some(callee) = callee.filter(|callee| callee.kind() == Kind::PropertyAccessExpression)
        else {
            return false;
        };
        let Some(constructor) =
            self.checker
                .get_global_symbol_exported(constructor, tsrs_ast::SymbolFlags::Type, None)
        else {
            return false;
        };
        let constructor = self
            .checker
            .get_declared_type_of_symbol_exported(constructor);
        self.checker
            .get_property_of_type_exported(constructor, member)
            .is_some_and(|property| {
                crate::check::called_body::declared_symbol(self.checker, callee) == Some(property)
            })
    }

    /// `Array.from` answers a new array of what `source` holds, or of what its second argument
    /// answers for each.
    fn copied_by_from(&mut self, call: P<Node>, value: &Value) -> Result<(), Refusal> {
        // Why the value's shape and not the source's: an array-like object is read member by
        // member, which is not followed.
        if value.path.first() != Some(&Step::Element)
            && !(value.path.is_empty() && self.is_collection(value.narrow))
        {
            return Err(unfollowed(call));
        }
        let source = first_argument(call)?;
        if let Some(element) = self.iterated(call, source, value)? {
            match call.arguments().get(1) {
                Some(mapper) => self.callback(Some(mapper), &[(0, &element)])?,
                None => self.push(Holder::Expression(call), element.within(Step::Element)),
            }
        }
        Ok(())
    }

    /// The followed value is an argument of a method of the collection `receiver`.
    fn collection_argument(
        &mut self,
        call: P<Node>,
        receiver: P<Node>,
        method: Option<Method>,
        at: usize,
        value: &Value,
    ) -> Result<(), Refusal> {
        let Some(method) = method else {
            return Err(unfollowed(call));
        };
        // A `Map`'s key is held by the collection too.
        if method.slot(at).is_some() {
            // Why the answer too: `stored_in` follows the holders of the receiver, and a
            // receiver made in this expression has none but the call that answers it.
            if matches!(
                method,
                Method::Stores {
                    answers_receiver: true,
                    ..
                }
            ) {
                self.push(Holder::Expression(call), value.within(Step::Element));
            }
            return self.stored_in(receiver, &value.within(Step::Element));
        }
        if at == 0 && method.calls_first_argument() {
            // Why refused where the function itself is followed: its type says neither which of its
            // parameters nor whether its result was handed to a wider one.
            if value.path.first() != Some(&Step::Result) {
                return Err(unfollowed(call));
            }
            if let Some(result) = self.part(value, &Step::Result)? {
                match method {
                    Method::Maps => {
                        self.push(Holder::Expression(call), result.within(Step::Element));
                    }
                    Method::Folds => self.accumulated(call, &result)?,
                    Method::FlatMaps => return Err(unfollowed(call)),
                    _ => {}
                }
            }
            return Ok(());
        }
        match method {
            // `concat` flattens an array it is given and takes anything else as one element. Why
            // both ways but for a value typed as an array: of any other, the type leaves open which
            // one it is.
            Method::Copies | Method::Concats => {
                if !value.path.is_empty() || !is_listed(self.checker, value.narrow) {
                    self.push(Holder::Expression(call), value.within(Step::Element));
                }
                let elements = match value.path.first() {
                    Some(step) => *step == Step::Element,
                    None => self.is_collection(value.narrow),
                };
                // Why the elements and not the array: the answer is a new one, which can be written
                // where a `readonly` argument cannot.
                if elements && let Some(element) = self.part(value, &Step::Element)? {
                    self.push(Holder::Expression(call), element.within(Step::Element));
                }
            }
            Method::Compares | Method::Reads | Method::Answers | Method::Takes => {}
            // The initial value.
            Method::Folds => self.accumulated(call, value)?,
            _ => return Err(unfollowed(call)),
        }
        Ok(())
    }

    /// `await node`, which answers `node` itself where no `then` can be called. Why the type the
    /// value really has too: the holder's type can leave a `then` out.
    pub(super) fn awaited(
        &mut self,
        parent: P<Node>,
        node: P<Node>,
        value: &Value,
    ) -> Result<(), Refusal> {
        let held = element_types::type_at(self.checker, node);
        let held = self.checker.get_non_nullable_type(held);
        let narrow = self.judged(value.narrow);
        if !never_a_thenable(self.checker, held)
            || value.path.is_empty() && !never_a_thenable(self.checker, narrow)
        {
            return Err(unfollowed(parent));
        }
        self.through(parent, value);
        Ok(())
    }

    /// The function `function` answers the followed value.
    pub(super) fn returned(
        &mut self,
        function: Option<P<Node>>,
        value: &Value,
    ) -> Result<(), Refusal> {
        let Some(function) = function else {
            return Ok(());
        };
        // Why refused: what a Promise holds, and what a generator returns, are not followed.
        if tsrs_ast::has_syntactic_modifier(function, tsrs_ast::ModifierFlags::Async)
            || function.body().is_some_and(|_| is_generator(function))
        {
            return Err("an async or generator function answers it".to_string());
        }
        // A read of a getter is its answer itself.
        if function.kind() == Kind::GetAccessor {
            let name = function.name().ok_or_else(|| unfollowed(function))?;
            let name = member_name(name).ok_or_else(|| unfollowed(function))?;
            let owner = self.owner_of(function);
            self.field(owner, &name, value);
            return Ok(());
        }
        self.called(function, value)
    }

    /// `yield` or `yield*` hands out the value: every call of the generator answers an iterator
    /// that holds it.
    pub(super) fn yielded(
        &mut self,
        expression: P<Node>,
        delegated: bool,
        value: &Value,
    ) -> Result<(), Refusal> {
        let function = enclosing_function(expression)
            .filter(|&function| {
                !tsrs_ast::has_syntactic_modifier(function, tsrs_ast::ModifierFlags::Async)
            })
            .ok_or_else(|| unfollowed(expression))?;
        let mut handed = value.clone();
        if delegated {
            // `yield*` hands out each element of what it delegates to, as a loop does.
            let source = expression
                .expression()
                .ok_or_else(|| unfollowed(expression))?;
            let held = self.checker.get_type_at_location(source);
            let held = self.checker.get_non_nullable_type(held);
            let narrow = self.judged(value.narrow);
            // A generator's yielded value and completion are separate channels. Nothing keeps a
            // completion used only as a condition, but yielded values still leave the wrapper,
            // and a next input may be forwarded into the delegate. Authenticate both the actual
            // and held default-library channels before treating this whole iterator use as safe.
            let condition = crate::check::tested::is_condition(expression);
            let declared = self.declared;
            let arrays = self
                .host
                .map_or_else(Default::default, |host| host.core.array_targets);
            let isolated =
                |checker: &mut Checker, ty| {
                    crate::check::held_generators::handed_out(checker, ty).is_some_and(|channels| {
                        match channels.as_slice() {
                            [item, result, next] => is_primitive(*item)
                                && is_primitive(*next)
                                && (is_primitive(*result)
                                    || crate::check::type_projection::GeneratorCompletion::checked(
                                        checker,
                                        *result,
                                        arrays,
                                        |node| declared.contains(&node),
                                    )
                                    .is_some_and(|completion| completion.admitted(condition))),
                            _ => false,
                        }
                    })
                };
            if value.path.is_empty()
                && crate::check::held_generators::ordinary_direct_generator(
                    self.checker,
                    self.nodes,
                    &mut self.calls,
                    unwrapped(source),
                )
                .is_some()
                && isolated(self.checker, held)
                && isolated(self.checker, narrow)
            {
                return Ok(());
            }
            if !self.iterates_value(held, narrow, value)
                || value.path.is_empty() && !self.iterates_as(held, narrow)
            {
                return Err(unfollowed(expression));
            }
            let Some(part) = self.part(value, &Step::Element)? else {
                return Ok(());
            };
            handed = part;
        }
        self.called(function, &handed.within(Step::Element))
    }

    /// Every call of `function` answers what holds the followed value as `answer`.
    fn called(&mut self, function: P<Node>, answer: &Value) -> Result<(), Refusal> {
        let answered = answer.within(Step::Result);
        match function.kind() {
            Kind::ArrowFunction | Kind::FunctionExpression => {
                self.push(Holder::Expression(function), answered);
            }
            Kind::FunctionDeclaration => {
                let name = function.name().ok_or_else(|| unfollowed(function))?;
                self.bound(name, &answered)?;
            }
            Kind::MethodDeclaration => {
                let name = function.name().ok_or_else(|| unfollowed(function))?;
                let name = member_name(name).ok_or_else(|| unfollowed(function))?;
                let owner = self.owner_of(function);
                self.field(owner, &name, &answered);
            }
            _ => return Err(unfollowed(function)),
        }
        Ok(())
    }
}

/// Whether a value of the type argument `ty` shares no storage: a primitive, or what nothing but
/// a type this compiler refuses can be given.
fn is_copied(ty: P<Type>) -> bool {
    ty.flags().intersects(TypeFlags::Any | TypeFlags::Unknown) || is_primitive(ty)
}

/// The first argument of `call`. Why not a spread: what it gives can be the argument or none.
fn first_argument(call: P<Node>) -> Result<P<Node>, Refusal> {
    call.arguments()
        .first()
        .copied()
        .filter(|argument| argument.kind() != Kind::SpreadElement)
        .ok_or_else(|| unfollowed(call))
}

/// The function literal a `const` binds.
fn constant_function(symbol: P<tsrs_ast::Symbol>) -> Option<P<Node>> {
    let declaration = symbol.value_declaration()?;
    crate::check::held_literal::constant_initializer(declaration).filter(|initializer| {
        matches!(
            initializer.kind(),
            Kind::ArrowFunction | Kind::FunctionExpression
        )
    })
}
