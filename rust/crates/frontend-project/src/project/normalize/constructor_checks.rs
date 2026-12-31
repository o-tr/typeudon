//! The checks a behaviour constructor must pass before lowering runs it.
//!
//! Lowering runs the constructors of a chain once, base first, at the first event, where
//! `construction_timing` checks what each one reaches on the typed program. What is checked here
//! is what that program cannot say: the shape of the constructor (no parameter that something
//! must supply, `super()` first), that the starting values of the fields below a class whose
//! constructor has a body run nothing, and that a field with no starting value is assigned before
//! anything reads it.
use super::*;
use oxc_ast_visit::Visit;
use typeudon_frontend_support::literal_constructor::calls_super;
use typeudon_frontend_support::syntax_effects::is_constant;

/// What the constructors of the classes above a class contribute to it.
#[derive(Default, Clone)]
pub(super) struct ChainConstructors {
    pub accessors: HashSet<String>,
}

fn member_name<'b>(key: &'b PropertyKey<'_>) -> Option<&'b str> {
    match key {
        PropertyKey::StaticIdentifier(name) => Some(name.name.as_str()),
        PropertyKey::StringLiteral(literal) => literal.value.as_str(),
        _ => None,
    }
}

/// What the scanned code reaches through `this`: a method it calls, or an accessor it reads or
/// writes. Kept as a variant, not a name with a marker prefix, so no member name can be mistaken
/// for one kind.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum Reached {
    Method(String),
    Accessor(String),
}

/// Whether code mentions `this.<field>`, and which methods and accessors of the class it uses.
struct Mentions<'n> {
    field: &'n str,
    found: bool,
    calls: Vec<Reached>,
    accessors: &'n HashSet<String>,
}
impl<'a> Visit<'a> for Mentions<'_> {
    fn visit_static_member_expression(&mut self, member: &StaticMemberExpression<'a>) {
        if matches!(member.object, Expression::ThisExpression(_)) {
            let name = member.property.name.as_str();
            if name == self.field {
                self.found = true;
            }
            if self.accessors.contains(name) {
                self.calls.push(Reached::Accessor(name.to_owned()));
            }
            return;
        }
        oxc_ast_visit::walk::walk_static_member_expression(self, member);
    }
    fn visit_computed_member_expression(&mut self, member: &ComputedMemberExpression<'a>) {
        if matches!(member.object, Expression::ThisExpression(_)) {
            self.found = true;
        }
        oxc_ast_visit::walk::walk_computed_member_expression(self, member);
    }
    fn visit_this_expression(&mut self, _: &ThisExpression) {
        // `this` handed on could reach the field anywhere.
        self.found = true;
    }
    fn visit_call_expression(&mut self, call: &CallExpression<'a>) {
        if let Expression::StaticMemberExpression(member) = &call.callee
            && matches!(member.object, Expression::ThisExpression(_))
        {
            self.calls
                .push(Reached::Method(member.property.name.as_str().to_owned()));
        }
        oxc_ast_visit::walk::walk_call_expression(self, call);
    }
}

/// Stands for an accessor whose key is not a plain identifier (a string literal or a computed
/// key): it may spell any member, so a store `this.f = ...` is not known to avoid it.
const ANY_ACCESSOR: &str = "\0any-accessor";

/// The names of the getters and setters a class declares itself.
pub(super) fn accessor_names(class: &Class<'_>) -> HashSet<String> {
    class
        .body
        .body
        .iter()
        .filter_map(|element| match element {
            ClassElement::MethodDefinition(method)
                if matches!(
                    method.kind,
                    MethodDefinitionKind::Get | MethodDefinitionKind::Set
                ) && !method.r#static =>
            {
                Some(member_name(&method.key).unwrap_or(ANY_ACCESSOR).to_owned())
            }
            _ => None,
        })
        .collect()
}

/// What a class's constructor is checked against.
pub(super) struct ConstructorContext<'c> {
    pub inherited_accessors: &'c HashSet<String>,
    /// The fields whose declared type is an instance of a project class, by the offset of the
    /// field's name.
    pub class_typed_fields: &'c HashSet<SourceOffset>,
    /// The class has a base class in the chain.
    pub derived: bool,
}

/// What the statements of a constructor up to the assignment of a field do with `this`: whether it
/// leaves their reach, and which methods and accessors of the class they use.
struct Early<'n> {
    accessors: &'n HashSet<String>,
    /// Depth of the functions the statements contain, whose `return` is their own.
    functions: usize,
    handed_on: bool,
    calls: Vec<Reached>,
}
impl<'a> Visit<'a> for Early<'_> {
    fn visit_function(&mut self, function: &Function<'a>, flags: ScopeFlags) {
        self.functions += 1;
        oxc_ast_visit::walk::walk_function(self, function, flags);
        self.functions -= 1;
    }
    fn visit_arrow_function_expression(&mut self, arrow: &ArrowFunctionExpression<'a>) {
        self.functions += 1;
        oxc_ast_visit::walk::walk_arrow_function_expression(self, arrow);
        self.functions -= 1;
    }
    fn visit_return_statement(&mut self, statement: &ReturnStatement<'a>) {
        if self.functions == 0 {
            self.handed_on = true;
        }
        oxc_ast_visit::walk::walk_return_statement(self, statement);
    }
    fn visit_super(&mut self, _: &Super) {
        self.handed_on = true;
    }
    // A type runs nothing and reads nothing, so the names in it are not uses.
    fn visit_ts_type(&mut self, _: &TSType<'a>) {}
    fn visit_ts_type_parameter_instantiation(&mut self, _: &TSTypeParameterInstantiation<'a>) {}
    fn visit_this_expression(&mut self, _: &ThisExpression) {
        self.handed_on = true;
    }
    fn visit_call_expression(&mut self, call: &CallExpression<'a>) {
        // `this['m']()` runs a method that cannot be named.
        if let Expression::ComputedMemberExpression(member) = &call.callee
            && matches!(member.object, Expression::ThisExpression(_))
        {
            self.handed_on = true;
        }
        if let Expression::StaticMemberExpression(member) = &call.callee
            && matches!(member.object, Expression::ThisExpression(_))
        {
            self.calls
                .push(Reached::Method(member.property.name.as_str().to_owned()));
        }
        oxc_ast_visit::walk::walk_call_expression(self, call);
    }
    fn visit_private_field_expression(&mut self, member: &PrivateFieldExpression<'a>) {
        // The object is `this`, used to reach a field, not as a value.
        if !matches!(member.object, Expression::ThisExpression(_)) {
            oxc_ast_visit::walk::walk_private_field_expression(self, member);
        }
    }
    fn visit_computed_member_expression(&mut self, member: &ComputedMemberExpression<'a>) {
        if matches!(member.object, Expression::ThisExpression(_)) {
            self.visit_expression(&member.expression);
            return;
        }
        oxc_ast_visit::walk::walk_computed_member_expression(self, member);
    }
    fn visit_static_member_expression(&mut self, member: &StaticMemberExpression<'a>) {
        if matches!(member.object, Expression::ThisExpression(_)) {
            if self.accessors.contains(member.property.name.as_str()) {
                self.calls
                    .push(Reached::Accessor(member.property.name.to_string()));
            }
            return;
        }
        oxc_ast_visit::walk::walk_static_member_expression(self, member);
    }
}

/// Checks the constructor of a behaviour class. `None` where it has no body to run; otherwise the
/// `readonly` fields its body stores, by the offset of each name. The constructor stays where the
/// source wrote it, because lowering runs it at the first event, base first.
///
/// The constructor is refused where running it later than Node would be seen: a parameter that
/// nothing supplies, a statement before `super()`, a field with no starting value that is read
/// before the body assigns it. What the body reaches is checked on the typed program
/// (`construction_timing`). Below a class with a body, field initializers must run nothing,
/// because the order of their effects against that body would change.
pub(super) fn take_constructor<'a>(
    class: &Class<'a>,
    context: &ConstructorContext<'_>,
) -> Result<Option<Vec<SourceOffset>>> {
    // The generated members live in this namespace, so a class of the chain cannot declare one.
    for element in &class.body.body {
        let name = match element {
            ClassElement::PropertyDefinition(field) => member_name(&field.key),
            ClassElement::MethodDefinition(method) => member_name(&method.key),
            _ => None,
        };
        if let Some(name) = name
            && name.starts_with("typeudonConstruct")
        {
            typeudon_hir::bail_unsupported!(
                "the member name {name} is reserved for the compiler's constructor handling"
            );
        }
    }
    let Some(constructor) = class.body.body.iter().find_map(|element| match element {
        ClassElement::MethodDefinition(method)
            if method.kind == MethodDefinitionKind::Constructor =>
        {
            Some(method)
        }
        _ => None,
    }) else {
        return Ok(None);
    };
    let function = &constructor.value;
    let refuse = |why: &str| -> Result<Option<Vec<SourceOffset>>> {
        typeudon_hir::bail_unsupported!(
            "a behaviour constructor {why}: only `constructor() {{ super(); ... }}` is supported, and its body runs before the first event"
        )
    };
    let Some(body) = &function.body else {
        return Ok(None);
    };
    if !constructor.decorators.is_empty() || function.r#async || function.generator {
        return refuse("is decorated, async or a generator");
    }
    // Nothing passes an argument to a behaviour, so a parameter has a meaning only through its
    // default, which Node evaluates on entry, before any field initializer: a plain name with a
    // starting value that runs nothing (or an optional one, which is undefined).
    if function.params.rest.is_some() {
        return refuse("takes a rest parameter, which nothing passes to a behaviour");
    }
    for parameter in &function.params.items {
        if parameter.has_modifier() || !parameter.decorators.is_empty() {
            return refuse("declares a parameter property, which nothing passes to a behaviour");
        }
        let BindingPattern::BindingIdentifier(_) = &parameter.pattern else {
            return refuse("destructures a parameter, which nothing passes to a behaviour");
        };
        match &parameter.initializer {
            Some(value) if is_constant(value) => {}
            Some(_) => {
                return refuse(
                    "has a parameter default that is not a literal: Node evaluates it before the field initializers, so its effects would change place",
                );
            }
            None if parameter.optional => {}
            None => {
                // The program is still the program of a `@SubBehaviour` field that passes the
                // arguments, so the batch tells this refusal from the others.
                return refuse("has a required parameter that no caller can supply: Unity creates a behaviour from the scene and runs its constructor with no arguments, `new` of a behaviour class is not supported, and `super(...)` of a subclass cannot pass arguments to the base. Hold the value (another behaviour, for one) in a field that the Inspector sets instead, or give the parameter a default").map_err(|error| error.context(crate::project::RequiredConstructorParameter));
            }
        }
    }
    if !matches!(body.statements.first(), Some(first) if calls_super(first)) {
        return refuse("does not start with `super();`");
    }
    // The stores of the body become starting values, which a field that starts from a method call
    // would read where Node still has the values of the declarations: the body runs after every
    // initializer.
    let mut accessors = accessor_names(class);
    accessors.extend(context.inherited_accessors.iter().cloned());
    // A field with no starting value of its own is given a placeholder (the zero of its type) so
    // the compiler has a value to start from; Node reads `undefined` there. TypeScript lets the
    // body read it only after the constructor assigned it, except through a method or an accessor
    // it calls, or through `this` handed on, none of which TypeScript follows. So the field must be
    // assigned by a top-level statement, and nothing up to and including that statement may reach
    // such a read.
    let unset: Vec<String> = class
        .body
        .body
        .iter()
        .filter_map(|element| match element {
            ClassElement::PropertyDefinition(field)
                if !field.r#static
                    && !field.declare
                    && field.value.is_none()
                    && !field.optional
                    && !field.definite
                    && field.decorators.is_empty() =>
            {
                member_name(&field.key).map(str::to_owned)
            }
            _ => None,
        })
        .collect();
    // A field that holds an instance of a project class has no placeholder that Node could tell
    // from `undefined`. Whether anything reads it before the body assigns it is proved on the
    // typed program, which follows calls and `this` handed on, so it is not checked here. Why not
    // a public field: code outside the class can read it, so no later stage admits one, and it
    // keeps the diagnostic that names it.
    let proved_later: HashSet<String> = class
        .body
        .body
        .iter()
        .filter_map(|element| match element {
            ClassElement::PropertyDefinition(field)
                if matches!(
                    field.accessibility,
                    Some(TSAccessibility::Private | TSAccessibility::Protected)
                ) && context
                    .class_typed_fields
                    .contains(&SourceOffset(field.key.span().start)) =>
            {
                member_name(&field.key).map(str::to_owned)
            }
            _ => None,
        })
        .collect();
    for field in unset.iter().filter(|field| !proved_later.contains(*field)) {
        let assigned = body.statements.iter().skip(1).position(|statement| {
            matches!(statement, Statement::ExpressionStatement(statement)
                if matches!(&statement.expression, Expression::AssignmentExpression(assignment)
                    if assignment.operator == AssignmentOperator::Assign
                        && matches!(&assignment.left, AssignmentTarget::StaticMemberExpression(member)
                            if matches!(member.object, Expression::ThisExpression(_))
                                && member.property.name.as_str() == field.as_str())))
        });
        let Some(assigned) = assigned else {
            return refuse(&format!(
                "does not assign `{field}`, which has no starting value, in a top-level statement of its own"
            ));
        };
        let mut early = Early {
            accessors: &accessors,
            functions: 0,
            handed_on: false,
            calls: Vec::new(),
        };
        for statement in body.statements.iter().skip(1).take(assigned + 1) {
            early.visit_statement(statement);
        }
        let handed_on = early.handed_on;
        // A direct read inside a closure the statements build and call: TypeScript does not follow it.
        let mut direct = Mentions {
            field,
            found: false,
            calls: Vec::new(),
            accessors: &accessors,
        };
        for statement in body.statements.iter().skip(1).take(assigned) {
            direct.visit_statement(statement);
        }
        if let Some(Statement::ExpressionStatement(statement)) = body.statements.get(assigned + 1)
            && let Expression::AssignmentExpression(assignment) = &statement.expression
        {
            direct.visit_expression(&assignment.right);
        }
        let handed_on = handed_on || direct.found;
        // The methods and accessors reached before the assignment may not mention the field.
        let mut reads_field = false;
        let mut pending = std::mem::take(&mut early.calls);
        let mut visited: HashSet<Reached> = HashSet::default();
        while let Some(call) = pending.pop() {
            if !visited.insert(call.clone()) {
                continue;
            }
            let reached_functions: Vec<&Function<'a>> = class
                .body
                .body
                .iter()
                .filter_map(|element| match element {
                    ClassElement::MethodDefinition(method) if !method.r#static => {
                        let matches = match &call {
                            Reached::Accessor(accessor) => {
                                matches!(
                                    method.kind,
                                    MethodDefinitionKind::Get | MethodDefinitionKind::Set
                                ) && member_name(&method.key) == Some(accessor.as_str())
                            }
                            Reached::Method(name) => {
                                method.kind == MethodDefinitionKind::Method
                                    && member_name(&method.key) == Some(name.as_str())
                            }
                        };
                        if matches { Some(&*method.value) } else { None }
                    }
                    _ => None,
                })
                .collect();
            if reached_functions.is_empty() && context.derived {
                reads_field = true;
            }
            for reached in reached_functions {
                let mut mention = Mentions {
                    field,
                    found: false,
                    calls: Vec::new(),
                    accessors: &accessors,
                };
                // The defaults of its parameters run before its body.
                mention.visit_formal_parameters(&reached.params);
                if let Some(body) = &reached.body {
                    for statement in &body.statements {
                        mention.visit_statement(statement);
                    }
                }
                reads_field |= mention.found;
                pending.extend(mention.calls);
            }
        }
        if handed_on || reads_field {
            return refuse(&format!(
                "hands `this` on or reaches a method or accessor that mentions `{field}` before it assigns it, and the field has no starting value: Node would read `undefined` there"
            ));
        }
    }
    // The store stands in a method once lowered, so the field cannot stay `readonly`.
    let stored_later = class
        .body
        .body
        .iter()
        .filter_map(|element| match element {
            ClassElement::PropertyDefinition(field)
                if field.readonly
                    && member_name(&field.key).is_some_and(|name| {
                        unset.iter().any(|unset| unset == name) && proved_later.contains(name)
                    }) =>
            {
                Some(SourceOffset(field.key.span().start))
            }
            _ => None,
        })
        .collect();
    Ok(Some(stored_later))
}
