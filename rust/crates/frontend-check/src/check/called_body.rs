//! Which bodies of this program a call or a member access runs: the answer a check needs before
//! it takes a body as what the program does. Also the members the language calls although no
//! call is written, the only place their names are spelled.

use super::instance_flow::InstanceFlow;
use super::library_identity;
use super::member_writes::plain_properties;
use super::value_flow::{HeldObjects, Object};
use super::*;
use crate::wrappers;
use anyhow::Context as _;

pub mod member_reads;
pub use member_reads::Scope as MemberReadScope;
pub(super) use member_reads::current_class;
pub use member_reads::declared_symbol;
pub(in crate::check) use member_reads::is_handle_type;
pub use member_reads::local_value_symbol;
pub use member_reads::possible_symbol;
/// The member `JSON.stringify` calls, and the two that a conversion to a primitive calls.
pub(super) const TO_JSON: &str = "toJSON";
pub(super) const TO_STRING: &str = "toString";
pub(super) const VALUE_OF: &str = "valueOf";

pub fn is_to_json_name(name: &str) -> bool {
    name == TO_JSON
}

fn is_conversion_name(name: &str) -> bool {
    name == TO_STRING || name == VALUE_OF
}

/// What `JSON.stringify` calls on a value of `ty`: its `toJSON` property, own or inherited.
pub fn to_json_of(checker: &mut Checker, ty: P<Type>) -> Option<P<tsrs_ast::Symbol>> {
    checker.get_property_of_type_exported(ty, TO_JSON)
}

/// What converting a value of `ty` to text calls first: its `toString` property.
pub(super) fn to_string_of(checker: &mut Checker, ty: P<Type>) -> Option<P<tsrs_ast::Symbol>> {
    checker.get_property_of_type_exported(ty, TO_STRING)
}

/// Whether the project declares a member through which an object could convert to text by running
/// code: one named `toString` or `valueOf`, or one with a computed key (`[Symbol.toPrimitive]`
/// cannot be told from any other computed name here). Why not only classes: an object literal, a
/// record and an interface of the project convert the same way.
pub(super) fn declares_conversion_member(nodes: &[P<Node>]) -> bool {
    nodes.iter().any(|node| {
        matches!(
            node.kind(),
            Kind::MethodDeclaration
                | Kind::MethodSignature
                | Kind::PropertyDeclaration
                | Kind::PropertySignature
                | Kind::PropertyAssignment
                | Kind::ShorthandPropertyAssignment
                | Kind::GetAccessor
                | Kind::SetAccessor
                | Kind::Parameter
        ) && node.name().is_some_and(|name| {
            name.kind() == Kind::ComputedPropertyName
                || (matches!(name.kind(), Kind::Identifier | Kind::StringLiteral)
                    && is_conversion_name(name.text()))
        })
    })
}

#[derive(Default)]
pub struct CalledBodies {
    /// Read once, and only when a class method is asked about.
    flow: Option<InstanceFlow>,
    objects: HeldObjects,
    member_reads: Option<super::unity_storage::UseSites>,
}

impl CalledBodies {
    /// Used inside the holder census, independently of callers that consume
    /// the resulting closed incoming-method proof.
    pub(super) fn for_invocation_proof() -> Self {
        Self {
            objects: HeldObjects::for_invocation_proof(),
            ..Self::default()
        }
    }

    pub fn retained_literal_method(
        &mut self,
        checker: &mut Checker,
        nodes: &[P<Node>],
        access: P<Node>,
        receiver: P<Node>,
        name: &str,
    ) -> Option<P<Node>> {
        self.objects
            .retained_literal_method(checker, nodes, access, receiver, name)
    }

    pub fn retained_literal_alias(
        &mut self,
        checker: &mut Checker,
        nodes: &[P<Node>],
        declaration: P<Node>,
    ) -> Option<P<Node>> {
        self.objects
            .retained_literal_alias(checker, nodes, declaration)
    }

    fn flow(&mut self, checker: &mut Checker, nodes: &[P<Node>]) -> &mut InstanceFlow {
        self.flow
            .get_or_insert_with(|| InstanceFlow::new(checker, nodes))
    }

    /// The one declaration with a body that `call` runs, or none where the program does not prove
    /// one. `call` is a call, a `new` or a tagged template; `nodes` are those of the whole program.
    pub fn of(
        &mut self,
        checker: &mut Checker,
        nodes: &[P<Node>],
        call: P<Node>,
    ) -> Option<P<Node>> {
        let callee = if call.kind() == Kind::TaggedTemplateExpression {
            call.as_tagged_template_expression().tag()
        } else {
            call.expression()?
        };
        let declaration = checker
            .get_resolved_signature_exported(call)
            .declaration()?;
        if call.kind() == Kind::NewExpression || callee.kind() == Kind::SuperKeyword {
            if callee.kind() != Kind::SuperKeyword && named_class(checker, call).is_none() {
                return None;
            }
            return implementation(declaration);
        }
        self.named(checker, nodes, callee, declaration)
    }

    /// The receiver is known to be an instance of one of these actual classes.
    /// Authenticate the common checked implementation once, and its member on
    /// every layout. For a method field the member symbol owns the arrow.
    pub fn instance_method(
        &mut self,
        checker: &mut Checker,
        nodes: &[P<Node>],
        call: P<Node>,
        classes: &[P<Node>],
    ) -> Option<P<Node>> {
        let access = registration::MemberAccess::checked(call.expression()?, checker)?;
        let symbol = access.symbol(checker)?;
        let signature = checker.get_resolved_signature_exported(call);
        let member = method_fields::called_method(Some(symbol), signature)?;
        let body = method_fields::method_body(member)?;
        if classes.is_empty()
            || member_reads::interface_only(checker, access.expression())
            || !member_reads::local_with_sites(
                checker,
                access.expression(),
                symbol.declarations(),
                &mut self.member_reads,
                nodes,
            )
        {
            return None;
        }
        for &class in classes {
            if access.instance_declaration(checker, class)? != member
                // A callable field is initialized in the owning layout, unlike
                // a prototype method selected by checked dispatch.
                || (body != member && member.parent() != Some(class))
            {
                return None;
            }
        }
        if body == member && self.of(checker, nodes, call)? != body {
            return None;
        }
        Some(body)
    }

    /// A scalar access that cannot expose the receiver outside the instance
    /// census. This certifies neither its effects nor its ordering.
    pub(super) fn instance_scalar_access(
        &mut self,
        checker: &mut Checker,
        nodes: &[P<Node>],
        node: P<Node>,
        class: P<Node>,
    ) -> Option<()> {
        let access = registration::MemberAccess::checked(node, checker)?;
        let member = access.instance_declaration(checker, class)?;
        if !member_reads::local_with_sites(
            checker,
            access.expression(),
            &[member],
            &mut self.member_reads,
            nodes,
        ) || !shared_writes::flow::whole::is_primitive_at(checker, node)
            || member
                .modifier_flags()
                .intersects(tsrs_ast::ModifierFlags::Ambient | tsrs_ast::ModifierFlags::Accessor)
            || method_fields::method_body(member).is_some()
        {
            return None;
        }
        // The census includes every use of this in the class family, including
        // the checked getter body. Only a scalar leaves it through this read.
        if member.kind() == Kind::GetAccessor && value_flow::write_of(node).is_none() {
            return (self.named(checker, nodes, node, member)? == member).then_some(());
        }
        if let Some(write) = value_flow::write_of(node)
            && (!write.is_direct()
                || write.reads
                || write.deletes
                || !write.value.is_some_and(|value| {
                    shared_writes::flow::whole::is_primitive_at(checker, value)
                }))
        {
            return None;
        }
        let plain = if tsrs_ast::is_private_identifier_class_element_declaration(member) {
            private_members::instance_field(checker, access.name(), member.parent()?)
        } else {
            self.objects
                .plain_field(checker, nodes, class, &access.name_text())
        };
        plain.then_some(())
    }

    /// The body of `declaration`, which the checker resolves `callee` to (the callee of a call, or
    /// the access that runs an accessor), where no other one can run there.
    pub(super) fn named(
        &mut self,
        checker: &mut Checker,
        nodes: &[P<Node>],
        callee: P<Node>,
        declaration: P<Node>,
    ) -> Option<P<Node>> {
        // Why the callee's own symbol: a value typed `typeof g` carries the signature of `g` and
        // may hold another function. A wrapped callee names none.
        let named = if callee.kind() == Kind::PropertyAccessExpression {
            callee.as_property_access_expression().name()
        } else {
            callee
        };
        let named = checker.get_symbol_at_location_exported(named)?;
        // Why: an imported name's own declaration is its import.
        let named = element_types::canonical_symbol(checker, named);
        if (callee.kind() == Kind::PropertyAccessExpression
            || callee.kind() == Kind::ElementAccessExpression)
            && !member_reads::local_with_sites(
                checker,
                callee.expression()?,
                named.declarations(),
                &mut self.member_reads,
                nodes,
            )
        {
            return None;
        }
        let body = implementation(declaration)?;
        if callee.kind() == Kind::Identifier {
            if function_of_name(named) != Some(body) {
                return None;
            }
        } else {
            let declares = named.declarations().iter().any(|&own| {
                own == declaration
                    || tsrs_ast::is_var_const(own) && own.initializer() == Some(declaration)
            });
            if !declares && !self.literal_holds(checker, nodes, callee, declaration) {
                return None;
            }
        }
        // A method the program assigns is a field, which holds whatever was stored last.
        if method_fields::is_slot(body) {
            return None;
        }
        // Why the literal the receiver holds: the declared type of the property names the method of
        // the first one, and another literal or a write can replace it.
        if body.kind() == Kind::MethodDeclaration
            && body
                .parent()
                .is_some_and(|parent| parent.kind() == Kind::ObjectLiteralExpression)
        {
            let name = held_generators::method_name(body)?;
            let held = self.objects.retained_literal_method(
                checker,
                nodes,
                callee,
                callee.expression()?,
                name,
            );
            return held.filter(|&held| held == body);
        }
        if matches!(
            body.kind(),
            Kind::MethodDeclaration | Kind::GetAccessor | Kind::SetAccessor
        ) {
            // Why not a receiver typed by an interface, a behaviour handle included: one that
            // extends a class names the class's member, and its value need not run that body.
            if callee
                .expression()
                .is_some_and(|receiver| member_reads::interface_only(checker, receiver))
            {
                return None;
            }
            let name = held_generators::method_name(body)?;
            if !self.flow(checker, nodes).runs(checker, callee, body, name) {
                return None;
            }
        }
        Some(body)
    }

    /// Whether `callee` reads a property that holds `function` on every object its receiver can
    /// hold: each is an object literal that writes it there, and the program writes no member of
    /// the name.
    fn literal_holds(
        &mut self,
        checker: &mut Checker,
        nodes: &[P<Node>],
        callee: P<Node>,
        function: P<Node>,
    ) -> bool {
        if callee.kind() != Kind::PropertyAccessExpression {
            return false;
        }
        let access = callee.as_property_access_expression();
        let name = access.name().text();
        if self.objects.written(checker, nodes).may_write(name) {
            return false;
        }
        self.objects
            .of(checker, nodes, access.expression())
            .is_some_and(|objects| {
                objects.into_iter().all(|object| {
                    let Object::Literal(literal) = object else {
                        return false;
                    };
                    // Why the last: it is the one the object keeps.
                    plain_properties(literal).is_some_and(|properties| {
                        properties
                            .iter()
                            .rev()
                            .find(|(own, _)| own == name)
                            .is_some_and(|&(_, value)| {
                                wrappers::skip_outer_expressions(value, wrappers::PARENTHESES)
                                    == function
                            })
                    })
                })
            })
    }

    /// The complete implicit call set of this writer, where both the
    /// producer and what the writer visits are known. A structural view
    /// alone can hide a class method or a child with a method of its own.
    pub(super) fn json_methods(
        &mut self,
        checker: &mut Checker,
        nodes: &[P<Node>],
        argument: P<Node>,
        writer: &JsonMade,
        selected: Option<P<Node>>,
    ) -> Option<Vec<P<Node>>> {
        let objects = self.objects.of(checker, nodes, argument)?;
        if objects.len() != 1 {
            return None;
        }
        if let Some(method) = selected {
            let reached = self.objects.members(checker, nodes, &objects, TO_JSON)?;
            return (reached == [method]
                && writer.properties.iter().all(|property| {
                    matches!(
                        property.kind,
                        JsonValueKind::Number | JsonValueKind::String | JsonValueKind::Boolean
                    )
                }))
            .then_some(reached);
        }
        if writer.calls_to_json() {
            return None;
        }
        let Object::Literal(producer) = *objects.iter().next()? else {
            return None;
        };
        self.objects
            .unchanged_primitive_record(checker, nodes, producer, argument)
            .then(Vec::new)
    }

    pub(super) fn held_methods(
        &mut self,
        checker: &mut Checker,
        nodes: &[P<Node>],
        callee: P<Node>,
    ) -> Option<Vec<P<Node>>> {
        self.objects.held_methods(checker, nodes, callee)
    }

    /// The checked receiver holds only actual ordinary arrays, not a structural imitation.
    pub(super) fn holds_arrays(
        &mut self,
        checker: &mut Checker,
        nodes: &[P<Node>],
        receiver: P<Node>,
    ) -> bool {
        self.objects
            .of(checker, nodes, receiver)
            .is_some_and(|objects| {
                !objects.is_empty()
                    && objects
                        .into_iter()
                        .all(|object| matches!(object, Object::Array(_) | Object::CallbackArray(_)))
            })
    }

    pub fn record_callable_entrances(
        &mut self,
        checker: &mut Checker,
        nodes: &[P<Node>],
        literal: P<Node>,
        declaration: P<Node>,
    ) -> Option<HashMap<P<Node>, Vec<P<Node>>>> {
        self.objects
            .record_callable_entrances(checker, nodes, literal, declaration)
    }

    /// The functions `expression` can hold, where it holds nothing but functions of this program.
    pub fn functions(
        &mut self,
        checker: &mut Checker,
        nodes: &[P<Node>],
        expression: P<Node>,
    ) -> Option<Vec<P<Node>>> {
        self.objects
            .of(checker, nodes, expression)?
            .into_iter()
            .map(|object| match object {
                Object::Function(function) => Some(function),
                Object::Instance(_)
                | Object::Class(_)
                | Object::Literal(_)
                | Object::CallbackArray(_)
                | Object::Array(_)
                | Object::Map(_) => None,
            })
            .collect()
    }

    /// Whether calling or constructing the value of `expression` can run only code of this
    /// program.
    pub(super) fn holds_source_code(
        &mut self,
        checker: &mut Checker,
        nodes: &[P<Node>],
        expression: P<Node>,
    ) -> bool {
        self.objects
            .of(checker, nodes, expression)
            .is_some_and(|objects| {
                !objects.is_empty()
                    && objects.into_iter().all(|object| match object {
                        Object::Function(_) | Object::Class(_) => true,
                        Object::Instance(_)
                        | Object::Literal(_)
                        | Object::CallbackArray(_)
                        | Object::Array(_)
                        | Object::Map(_) => false,
                    })
            })
    }

    /// Whether whatever `call` runs is followed: a body of this program, whose uses of its
    /// parameters are checked where they stand, or a method of one of the library containers in
    /// `containers`, which only store and compare what they are given.
    pub(super) fn runs_followed_code(
        &mut self,
        program: &tsrs_compiler::Program,
        checker: &mut Checker,
        nodes: &[P<Node>],
        containers: &HashSet<P<Node>>,
        call: P<Node>,
    ) -> bool {
        if self.of(checker, nodes, call).is_some() {
            return true;
        }
        let Some(callee) = call.expression() else {
            return false;
        };
        let callee = wrappers::skip_outer_expressions(callee, wrappers::TYPED);
        // Why after `of` and before the container lookup: `of` names one body for a
        // declaration, while an alias, function expression or reassigned local can hold
        // several functions of the program. Every one of their bodies is in `nodes`, so
        // their parameter uses are checked where they stand. An unknown origin or a
        // value from outside the program has no complete function set here.
        if self.holds_source_code(checker, nodes, callee) {
            return true;
        }
        if callee.kind() != Kind::PropertyAccessExpression {
            return false;
        }
        let name = callee.as_property_access_expression().name();
        checker
            .get_symbol_at_location_exported(name)
            .is_some_and(|symbol| {
                let declarations = symbol.declarations();
                library_identity::only_default_library_declarations(program, declarations)
                    && declarations.iter().all(|declaration| {
                        declaration
                            .parent()
                            .is_some_and(|owner| containers.contains(&owner))
                    })
            })
    }

    /// Whether `receiver` can hold no object but the one `literal` makes.
    pub(super) fn holds_only(
        &mut self,
        checker: &mut Checker,
        nodes: &[P<Node>],
        receiver: P<Node>,
        literal: P<Node>,
    ) -> bool {
        self.objects
            .of(checker, nodes, receiver)
            .is_some_and(|objects| {
                objects
                    .into_iter()
                    .all(|object| object == Object::Literal(literal))
            })
    }

    pub fn completed_instance(
        &mut self,
        checker: &mut Checker,
        nodes: &[P<Node>],
        receiver: P<Node>,
    ) -> Option<P<Node>> {
        self.objects.completed_instance(checker, nodes, receiver)
    }

    pub fn completed_instances(
        &mut self,
        checker: &mut Checker,
        nodes: &[P<Node>],
        receiver: P<Node>,
    ) -> Option<HashSet<P<Node>>> {
        self.objects.completed_instances(checker, nodes, receiver)
    }

    /// Can `receiver` hold an instance of any of the classes (including their
    /// descendants) in `classes`? A structural annotation alone can hide one; a missing
    /// receiver (for example a nested binding pattern) cannot rule one out.
    pub fn may_hold_instance(
        &mut self,
        checker: &mut Checker,
        nodes: &[P<Node>],
        receiver: Option<P<Node>>,
        classes: &HashSet<P<Node>>,
    ) -> bool {
        if classes.is_empty() {
            return false;
        }
        let Some(receiver) = receiver else {
            return true;
        };
        if let Some(objects) = self.objects.of(checker, nodes, receiver) {
            return objects.into_iter().any(|object| match object {
                Object::Instance(class) => {
                    super::inheritance::may_belong_to_family(checker, nodes, class, classes)
                }
                Object::Class(_)
                | Object::Literal(_)
                | Object::CallbackArray(_)
                | Object::Array(_)
                | Object::Map(_)
                | Object::Function(_) => false,
            });
        }
        let ty = element_types::type_at(checker, receiver);
        let flow = self.flow(checker, nodes);
        classes
            .iter()
            .any(|&class| flow.may_hold(checker, ty, class, false))
    }

    /// Whether an access on `receiver` may run `member`, one of the same name. Only a class rules
    /// one out: by the objects the receiver can hold, or else by its type.
    pub(super) fn may_run(
        &mut self,
        checker: &mut Checker,
        nodes: &[P<Node>],
        receiver: P<Node>,
        member: P<Node>,
    ) -> bool {
        let Some(class) = member
            .parent()
            .filter(|&class| tsrs_ast::is_class_like(class))
        else {
            return true;
        };
        if let Some(run) = self.held_members(checker, nodes, receiver, member) {
            return run.contains(&member);
        }
        let is_static = member.modifier_flags().contains(ModifierFlags::Static);
        let receiver = element_types::type_at(checker, receiver);
        self.flow(checker, nodes)
            .may_hold(checker, receiver, class, is_static)
    }

    /// The declarations that the name of `member` reaches on the objects `receiver` can hold, where
    /// each of those objects has a method or accessor of a class under it.
    pub fn held_members(
        &mut self,
        checker: &mut Checker,
        nodes: &[P<Node>],
        receiver: P<Node>,
        member: P<Node>,
    ) -> Option<Vec<P<Node>>> {
        let name = member.symbol()?;
        let objects = self.objects.of(checker, nodes, receiver)?;
        self.objects.members(checker, nodes, &objects, name.name())
    }
}

/// The function of this program that a call of the name `symbol` runs, whatever the caller: a
/// declared function, through its overloads or under a function expression's own name, or the
/// arrow or function expression of a `const`. No write replaces either.
pub(super) fn function_of_name(symbol: P<tsrs_ast::Symbol>) -> Option<P<Node>> {
    let declarations = symbol.declarations();
    let ambient = declarations
        .iter()
        .any(|declaration| declaration.flags().intersects(tsrs_ast::NodeFlags::Ambient));
    if ambient {
        return None;
    }
    let declared_functions = declarations.iter().all(|declaration| {
        matches!(
            declaration.kind(),
            Kind::FunctionDeclaration | Kind::FunctionExpression
        )
    });
    if declared_functions {
        let mut bodies = declarations
            .iter()
            .copied()
            .filter(|declaration| declaration.body().is_some());
        let function = bodies.next()?;
        return bodies.next().is_none().then_some(function);
    }
    let [declaration] = declarations[..] else {
        return None;
    };
    if declaration.kind() != Kind::VariableDeclaration || !tsrs_ast::is_var_const(declaration) {
        return None;
    }
    function_written_for(declaration)
}

/// The arrow or function expression that a variable declaration is initialized with.
pub(super) fn function_written_for(declaration: P<Node>) -> Option<P<Node>> {
    let value = tsrs_ast::skip_parentheses(declaration.initializer()?);
    matches!(value.kind(), Kind::ArrowFunction | Kind::FunctionExpression).then_some(value)
}

/// `declaration` where it has a body, else the one implementation of the overloads it is one of.
pub fn implementation(declaration: P<Node>) -> Option<P<Node>> {
    if declaration.body().is_some() {
        return Some(declaration);
    }
    let mut bodies = declaration
        .symbol()?
        .declarations()
        .iter()
        .copied()
        .filter(|one| one.kind() == declaration.kind() && one.body().is_some());
    let body = bodies.next()?;
    bodies.next().is_none().then_some(body)
}

/// The type arguments a checked call of `declaration` gives its type parameters.
///
/// Why the declaration's symbol: a call of an overloaded function resolves to one overload
/// signature, while the body writes the implementation's own type parameters; they are the same
/// generic function and each position of the resolved signature gives the implementation's
/// parameter in that position. A literal is kept (`true`) when the checker keeps it for a
/// parameter whose constraint no primitive satisfies, such as `K extends keyof Stats`.
pub fn generic_arguments(
    checker: &mut Checker,
    call: P<Node>,
    declaration: P<Node>,
) -> anyhow::Result<Vec<(P<Type>, bool)>> {
    let signature = checker.get_resolved_signature_exported(call);
    let generic = signature
        .target()
        .filter(|target| {
            target
                .declaration()
                .is_some_and(|target| same_generic_declaration(checker, target, declaration))
        })
        .context("a generic call resolves to no instantiated signature")?;
    let mapper = signature
        .mapper()
        .context("a generic call resolves to no instantiated signature")?;
    let parameters = generic.type_parameters();
    typeudon_hir::ensure_supported!(
        parameters.len() == declaration.type_parameters().len(),
        "a generic function call writes all its type arguments or none"
    );
    let inferred = call.type_arguments().is_empty();
    parameters
        .iter()
        .map(|parameter| {
            let ty = checker.instantiate_type(*parameter, Some(mapper));
            typeudon_hir::ensure_supported!(
                !ty.flags().intersects(TypeFlags::Unknown | TypeFlags::Any),
                "a type parameter of the generic function is fixed by no argument"
            );
            let finite_union = finite_literal_union(ty);
            let enum_union = finite_union && ty.flags().intersects(TypeFlags::EnumLiteral);
            let literal = inferred
                && (ty.flags().intersects(
                    TypeFlags::StringLiteral | TypeFlags::NumberLiteral | TypeFlags::BooleanLiteral,
                ) || finite_union)
                && (enum_union
                    || checker
                        .get_constraint_of_type_parameter_exported(*parameter)
                        .is_some_and(|constraint| {
                            let base = checker.get_base_type_of_literal_type_exported(ty);
                            !checker.is_type_assignable_to_exported(base, constraint)
                        }));
            Ok((ty, literal))
        })
        .collect()
}

/// Whether `declaration` is the generic declaration or an overload sharing its symbol.
fn same_generic_declaration(checker: &mut Checker, declaration: P<Node>, generic: P<Node>) -> bool {
    if declaration == generic {
        return true;
    }
    let (Some(a), Some(b)) = (declaration.name(), generic.name()) else {
        return false;
    };
    let (Some(a), Some(b)) = (
        checker.get_symbol_at_location_exported(a),
        checker.get_symbol_at_location_exported(b),
    ) else {
        return false;
    };
    element_types::canonical_symbol(checker, a) == element_types::canonical_symbol(checker, b)
}

/// A union whose members are all string or number literals, such as the `keyof` of a known
/// record. A member that is an enum literal prints as an enum member, which the copy of the
/// template cannot name, and a boolean literal widens to `boolean` without losing a key.
fn finite_literal_union(ty: P<Type>) -> bool {
    ty.flags().intersects(TypeFlags::Union)
        && ty.types().iter().all(|member| {
            member
                .flags()
                .intersects(TypeFlags::StringLiteral | TypeFlags::NumberLiteral)
                && (!member.flags().intersects(TypeFlags::EnumLiteral)
                    || member.flags().intersects(TypeFlags::NumberLiteral))
        })
}

/// The class that the `new` expression `call` constructs: the one its callee names. Why by name:
/// a value typed `typeof C` may hold a class below `C`.
pub(super) fn named_class(checker: &mut Checker, call: P<Node>) -> Option<P<Node>> {
    let callee = tsrs_ast::skip_parentheses(call.expression()?);
    let name = if callee.kind() == Kind::PropertyAccessExpression {
        callee.as_property_access_expression().name()
    } else {
        callee
    };
    let symbol = checker.get_symbol_at_location_exported(name)?;
    element_types::canonical_symbol(checker, symbol)
        .declarations()
        .iter()
        .copied()
        .find(|&declaration| tsrs_ast::is_class_like(declaration))
}
