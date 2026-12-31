use super::*;
use crate::check::member_writes::{MemberWrite, member_write};
use crate::wrappers;

impl Evaluation {
    pub(super) fn summarize(&mut self, checker: &mut Checker, task: Task) -> Dependencies {
        let mut summary = Dependencies::default();
        match task {
            Task::Call(declaration) => {
                for parameter in declaration.parameters() {
                    self.scan(checker, *parameter, &mut summary);
                }
                if let Some(body) = declaration.body() {
                    self.scan(checker, body, &mut summary);
                }
            }
            Task::Construct(class) => {
                if let Some(base) = crate::check::inheritance::base_class(checker, class)
                    && self.dispatch.classes.contains(&base)
                {
                    summary.calls.push(Task::Construct(base));
                }
                for member in class.as_class_declaration().members().nodes() {
                    if member.kind() == Kind::PropertyDeclaration
                        && !member.modifier_flags().contains(ModifierFlags::Static)
                        && let Some(initializer) = member.initializer()
                    {
                        self.scan(checker, initializer, &mut summary);
                    }
                    if member.kind() == Kind::Constructor && member.body().is_some() {
                        summary.calls.push(Task::Call(*member));
                    }
                }
            }
        }
        summary
    }

    fn binding_defaults(
        &mut self,
        checker: &mut Checker,
        pattern: P<Node>,
        dependencies: &mut Dependencies,
    ) {
        if !matches!(
            pattern.kind(),
            Kind::ObjectBindingPattern | Kind::ArrayBindingPattern
        ) {
            return;
        }
        for &element in pattern.as_binding_pattern().elements().nodes() {
            if element.kind() != Kind::BindingElement {
                continue;
            }
            if let Some(key) = element.as_binding_element().property_name()
                && key.kind() == Kind::ComputedPropertyName
            {
                self.scan(checker, key, dependencies);
            }
            if let Some(initializer) = element.initializer() {
                self.scan(checker, initializer, dependencies);
            }
            if let Some(name) = element.name() {
                self.binding_defaults(checker, name, dependencies);
            }
        }
    }

    fn accessors(&mut self, checker: &mut Checker, node: P<Node>, dependencies: &mut Dependencies) {
        let (read, write) = crate::check::value_flow::accessed(node);
        for declaration in self.dispatch.members(checker, node) {
            if (read && declaration.kind() == Kind::GetAccessor)
                || (write && declaration.kind() == Kind::SetAccessor)
            {
                dependencies.calls.push(Task::Call(declaration));
            }
        }
    }

    /// Records what the call of `invoked` runs beyond the one body it names and what its receiver
    /// names. True where the functions the callee holds are all known.
    fn called_values(
        &mut self,
        checker: &mut Checker,
        call: P<Node>,
        invoked: P<Node>,
        dependencies: &mut Dependencies,
    ) -> bool {
        match invoked.kind() {
            Kind::ArrowFunction | Kind::FunctionExpression => false,
            Kind::Identifier => {
                let declaration = checker
                    .get_symbol_at_location_exported(invoked)
                    .and_then(|symbol| canonical(checker, symbol).value_declaration());
                if declaration.is_some_and(|declaration| {
                    !self.dispatch.is_source(declaration)
                        || declaration.flags().intersects(tsrs_ast::NodeFlags::Ambient)
                }) {
                    self.run_arguments(checker, call, dependencies);
                    false
                } else {
                    self.run_held(checker, invoked, dependencies)
                }
            }
            Kind::PropertyAccessExpression => {
                let access = invoked.as_property_access_expression();
                let Some(member) = checker.get_symbol_at_location_exported(access.name()) else {
                    dependencies.indirect = true;
                    return false;
                };
                let declarations = member.declarations();
                // Why an object literal's method only on the literal itself: another object of
                // its type can hold any function there, where one of a class cannot without a
                // write.
                let receiver = access.expression();
                // Why methods only: a property or an accessor hands out a value, which can be
                // any function; a method is the code that the call runs, until the source
                // writes that member.
                let method = !self.dispatch.replaceable(checker, member.name())
                    && declarations.iter().all(|&declaration| {
                        self.dispatch.is_source(declaration)
                            && declaration.kind() == Kind::MethodDeclaration
                            && declaration.parent().is_some_and(|owner| {
                                owner.kind() != Kind::ObjectLiteralExpression
                                    || self.dispatch.holds_only(checker, receiver, owner)
                            })
                    });
                let library = declarations
                    .iter()
                    .all(|&declaration| !self.dispatch.is_source(declaration));
                if declarations.is_empty() || (!method && !library) {
                    if let Some(functions) = self
                        .dispatch
                        .held_methods(checker, invoked)
                        .or_else(|| self.dispatch.functions(checker, invoked))
                        .filter(|functions| !functions.is_empty())
                    {
                        dependencies
                            .calls
                            .extend(functions.into_iter().map(Task::Call));
                        return true;
                    }
                    dependencies.indirect = true;
                } else if library {
                    self.run_arguments(checker, call, dependencies);
                }
                false
            }
            _ => self.run_held(checker, invoked, dependencies),
        }
    }

    /// Runs what a call of the value of `expression` can run: the functions it can hold, else any
    /// function made so far.
    fn run_held(
        &mut self,
        checker: &mut Checker,
        expression: P<Node>,
        dependencies: &mut Dependencies,
    ) -> bool {
        let Some(functions) = self.dispatch.functions(checker, expression) else {
            dependencies.indirect = true;
            return false;
        };
        dependencies
            .calls
            .extend(functions.into_iter().map(Task::Call));
        true
    }

    /// A call of code outside the source can run the functions it is handed.
    fn run_arguments(
        &mut self,
        checker: &mut Checker,
        call: P<Node>,
        dependencies: &mut Dependencies,
    ) {
        let callee = call.expression();
        let comparison = self.dispatch.comparison_operand(checker, call);
        for argument in children(call) {
            if Some(argument) == callee
                || Some(argument) == comparison
                || tsrs_ast::is_type_node(argument)
            {
                continue;
            }
            if matches!(
                argument.kind(),
                Kind::ArrowFunction | Kind::FunctionExpression
            ) {
                dependencies.calls.push(Task::Call(argument));
                continue;
            }
            let ty = crate::check::element_types::type_at(checker, argument);
            if argument.kind() != Kind::SpreadElement
                && checker
                    .get_signatures_of_type_exported(ty, tsrs_checker::SignatureKind::Call)
                    .is_empty()
            {
                continue;
            }
            self.run_held(checker, argument, dependencies);
        }
    }

    pub(super) fn scan(
        &mut self,
        checker: &mut Checker,
        node: P<Node>,
        dependencies: &mut Dependencies,
    ) {
        if tsrs_ast::is_type_node(node) {
            return;
        }
        if let Some(methods) = self.text_calls.get(&node) {
            dependencies
                .calls
                .extend(methods.iter().map(|&method| Task::Call(method)));
        }
        if self.text_values.contains(&node) {
            dependencies.indirect = true;
        }
        match node.kind() {
            Kind::FunctionExpression | Kind::ArrowFunction | Kind::MethodDeclaration => {
                dependencies.creates.push(node);
                return;
            }
            Kind::FunctionDeclaration
            | Kind::GetAccessor
            | Kind::SetAccessor
            | Kind::ImportDeclaration
            | Kind::ExportDeclaration
            | Kind::InterfaceDeclaration
            | Kind::TypeAliasDeclaration => return,
            Kind::Identifier => {
                self.reference(checker, node, dependencies);
                return;
            }
            Kind::PropertyAccessExpression => {
                let access = node.as_property_access_expression();
                self.scan(checker, access.expression(), dependencies);
                self.reference(checker, access.name(), dependencies);
                self.accessors(checker, node, dependencies);
                if !is_callee(node) {
                    let methods = self.dispatch.members(checker, node);
                    dependencies.creates.extend(
                        methods
                            .into_iter()
                            .filter(|method| method.kind() == Kind::MethodDeclaration),
                    );
                }
                return;
            }
            Kind::ElementAccessExpression => {
                self.reference(checker, node, dependencies);
                self.accessors(checker, node, dependencies);
            }
            Kind::ShorthandPropertyAssignment => {
                if let Some(symbol) = checker.get_shorthand_assignment_value_symbol(Some(node)) {
                    self.symbol_reference(checker, node, symbol, dependencies);
                }
            }
            Kind::VariableDeclaration
            | Kind::Parameter
            | Kind::PropertyDeclaration
            | Kind::EnumMember => {
                if let Some(initializer) = node.initializer() {
                    self.scan(checker, initializer, dependencies);
                }
                if let Some(name) = node.name() {
                    self.binding_defaults(checker, name, dependencies);
                }
                return;
            }
            Kind::EnumDeclaration => {
                for member in node.as_enum_declaration().members().nodes() {
                    self.scan(checker, *member, dependencies);
                }
                return;
            }
            Kind::ClassDeclaration | Kind::ClassExpression => return,
            Kind::CallExpression => {
                let declaration = checker.get_resolved_signature_exported(node).declaration();
                let mut resolved = false;
                if let Some(body) = self.dispatch.called(checker, node) {
                    dependencies.calls.push(Task::Call(body));
                    resolved = true;
                }
                let callee = node.as_call_expression().expression();
                // A function expression called where it is written runs now, so what it reads is
                // read at this point of the module's evaluation.
                let invoked = wrappers::skip_outer_expressions(callee, wrappers::PARENTHESES);
                // Only where a pass takes the function over (a module-level declarator): elsewhere
                // the call has no function to resolve and stays refused.
                let declarator = node.parent().is_some_and(|declaration| {
                    declaration.kind() == Kind::VariableDeclaration
                        && declaration.initializer() == Some(node)
                        && declaration.type_node().is_none()
                        && declaration
                            .parent()
                            .and_then(|list| list.parent())
                            .and_then(|statement| statement.parent())
                            .is_some_and(|root| root.kind() == Kind::SourceFile)
                });
                if !resolved
                    && declarator
                    && declaration == Some(invoked)
                    && matches!(
                        invoked.kind(),
                        Kind::ArrowFunction | Kind::FunctionExpression
                    )
                {
                    dependencies.calls.push(Task::Call(invoked));
                    resolved = true;
                }
                let values_resolved = self.called_values(checker, node, invoked, dependencies);
                if !values_resolved
                    && matches!(
                        callee.kind(),
                        Kind::PropertyAccessExpression | Kind::ElementAccessExpression
                    )
                {
                    for candidate in self.dispatch.members(checker, callee) {
                        if candidate.kind() == Kind::MethodDeclaration {
                            dependencies.calls.push(Task::Call(candidate));
                            resolved = true;
                        }
                    }
                }
                resolved |= values_resolved;
                // `Object.assign` runs the setter of each property it writes, without a property
                // access for `accessors` to see.
                if let Some(MemberWrite::Assign { properties, .. }) = member_write(checker, node) {
                    for (name, _) in &properties {
                        dependencies.calls.extend(
                            self.dispatch
                                .named(name)
                                .into_iter()
                                .filter(|member| member.kind() == Kind::SetAccessor)
                                .map(Task::Call),
                        );
                    }
                }
                if !resolved
                    && declaration.is_some_and(|d| {
                        self.dispatch.is_source(d)
                            && !d.modifier_flags().contains(ModifierFlags::Ambient)
                    })
                {
                    dependencies.unsupported = Some(node);
                }
            }
            Kind::NewExpression => {
                if let Some(class) = self.dispatch.constructed(checker, node) {
                    dependencies.calls.push(Task::Construct(class));
                } else if self.dispatch.may_construct(checker, node)
                    || checker
                        .get_resolved_signature_exported(node)
                        .declaration()
                        .is_some_and(|d| self.dispatch.is_source(d))
                {
                    dependencies.unsupported = Some(node);
                } else {
                    self.run_arguments(checker, node, dependencies);
                }
            }
            Kind::TaggedTemplateExpression => dependencies.indirect = true,
            _ => {}
        }
        for child in children(node) {
            self.scan(checker, child, dependencies);
        }
    }
}
