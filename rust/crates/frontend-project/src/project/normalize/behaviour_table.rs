//! Which behaviour chains the class table carries instead of the flattening.
//!
//! A chain has one concrete class, its leaf, so every member of every class above it runs on
//! that one object and a body is lowered once, where it is written. The link leaves such a chain
//! as written, and the lowering reads the classes in order: a method that a later class
//! overrides is replaced by the override wherever the code above calls it. What a chain needs
//! beyond fields and methods is flattened for now, and each form moves here as the table gains
//! it.
use super::*;
use tsrs_ast::ModifierFlags;

/// Whether `node`, a member of a class, is one the table carries: a field or method, instance or
/// static, with a plain name that no decorator or modifier of the host changes.
fn plain_member(checker: &mut tsrs_checker::Checker, member: P<Node>, leaf: bool) -> bool {
    let flags = member.modifier_flags();
    // The leaf's own decorators are the ones a behaviour class carries today.
    // A `declare` field only restates the type of an inherited one: no initializer runs for it.
    let declared = member.kind() == Kind::PropertyDeclaration
        && flags.contains(ModifierFlags::Ambient)
        && member.initializer().is_none()
        && member.decorators().is_empty();
    if (flags.contains(ModifierFlags::Ambient) && !declared) || flags.contains(ModifierFlags::Accessor)
        || ((!leaf && member.kind() != Kind::PropertyDeclaration || flags.contains(ModifierFlags::Static))
            && !member.decorators().is_empty()
            && (leaf || !typeudon_frontend_registration::check::identity_static_field(checker, member)))
        // Only a base declares a method without a body: the leaf is concrete.
        || (leaf && flags.contains(ModifierFlags::Abstract))
        || (flags.contains(ModifierFlags::Abstract) && member.kind() != Kind::MethodDeclaration)
    {
        return false;
    }
    match member.kind() {
        // A base's block runs with the base's static initializers. The leaf is lowered as the
        // behaviour, which has no place for one.
        Kind::ClassStaticBlockDeclaration => !leaf,
        Kind::PropertyDeclaration => {
            // A `name!: T` field carries its unassigned state through generated members, which the
            // carrier pass reads from the classes below it for a protected field; a public one is
            // read from outside, so the pass leaves it alone once a class extends its class.
            (member
                .postfix_token()
                .is_none_or(|token| token.kind() == Kind::QuestionToken)
                || flags.intersects(ModifierFlags::Private | ModifierFlags::Protected))
                && member.name().is_some_and(|name| {
                    name.kind() == Kind::Identifier
                        || (!leaf
                            && flags.contains(ModifierFlags::Static)
                            && name.kind() == Kind::PrivateIdentifier)
                })
        }
        Kind::MethodDeclaration => {
            member.question_token().is_none()
                && member
                    .name()
                    .is_some_and(|name| name.kind() == Kind::Identifier)
        }
        // An accessor is a pair of members with keys of their own (`MemberName`), so the table runs it
        // as it runs a method. A decorated or static one is not carried.
        Kind::GetAccessor | Kind::SetAccessor => {
            !flags.contains(ModifierFlags::Static)
                && member.decorators().is_empty()
                && member
                    .name()
                    .is_some_and(|name| name.kind() == Kind::Identifier)
        }
        // The constructor runs once, before the first event, in the class that declares it; its
        // parameters and body are judged where the constructors are read.
        Kind::Constructor => member.decorators().is_empty() && member.body().is_some(),
        Kind::SemicolonClassElement => true,
        _ => false,
    }
}

/// The classes of the chains that the table carries: each class from a leaf up to the class that
/// extends the host's base. `leaves` are the classes that have a base in the chain and no
/// derived class of their own.
pub(super) fn admitted(
    checker: &mut tsrs_checker::Checker,
    chain: &[P<Symbol>],
    super_users: &HashSet<P<Symbol>>,
    chain_bases: &HashSet<P<Symbol>>,
    derived_count: &HashMap<P<Symbol>, usize>,
) -> Result<(), &'static str> {
    let mut classes = Vec::new();
    for symbol in chain {
        let declarations = symbol.declarations();
        let [class] = declarations else {
            return Err("a class is declared more than once");
        };
        if class.kind() != Kind::ClassDeclaration {
            return Err("a class of the chain is not a class declaration");
        }
        if super_users.contains(symbol) {
            return Err(
                "a class of the chain uses `super` other than to call a method of the program or the constructor of its base",
            );
        }
        // A base that another behaviour also extends would belong to two programs, and a base
        // that a type names stands for the behaviours of every class below it.
        if chain_bases.contains(symbol) && derived_count.get(symbol).copied().unwrap_or(0) > 1 {
            return Err(
                "a base class is also the type or value of something, or is extended by more than one behaviour",
            );
        }
        let flags = class.modifier_flags();
        // A base may be abstract: the chain's leaf is the one concrete class.
        let ok = !flags.intersects(ModifierFlags::Ambient)
            && (chain_bases.contains(symbol) || !flags.contains(ModifierFlags::Abstract))
            && class.type_parameters().is_empty()
            && (chain_bases.contains(symbol) == class.decorators().is_empty())
            && class
                .as_class_declaration()
                .heritage_clauses()
                .into_iter()
                .flat_map(|clauses| clauses.nodes().to_vec())
                .all(|clause| {
                    // An `implements` clause names types only.
                    clause.as_heritage_clause().token() == Kind::ImplementsKeyword
                        || (clause.as_heritage_clause().token() == Kind::ExtendsKeyword
                            && clause
                                .as_heritage_clause()
                                .types()
                                .nodes()
                                .iter()
                                .all(|base| {
                                    base.as_expression_with_type_arguments()
                                        .type_arguments()
                                        .is_none()
                                }))
                })
            && typeudon_frontend_registration::check::private_members::static_private_fields_fit(
                checker, *class,
            )
            && class
                .members()
                .iter()
                .all(|member| plain_member(checker, *member, !chain_bases.contains(symbol)));
        if !ok {
            return Err(
                "a class of the chain is ambient, generic, extends with type arguments or a non-class, is a decorated base, an undecorated leaf, or declares a member the table does not carry (an unmodeled decorated static member or accessor, a computed, index or optional-named member, an abstract field, a static block in the leaf, an `accessor` property, a constructor overload, or a public `!` field)",
            );
        }
        classes.push(*class);
    }
    // A member that a class declares again is an override. A method is carried whatever it
    // writes: it runs under its root's entry of the export layout, which binds the arguments by
    // position, and the lowering compares what the two declarations resolve to. An accessor
    // must write the type of the one it replaces the same way.
    let mut statics: HashSet<String> = HashSet::default();
    let mut seen: HashMap<(String, Kind), (Option<Signature>, u8)> = HashMap::default();
    // Which halves of an accessor property a class declares.
    let mut halves: HashMap<String, (bool, bool)> = HashMap::default();
    for class in classes.iter().rev() {
        let mut declared: HashMap<String, (bool, bool)> = HashMap::default();
        for member in class.members() {
            let Some(name) = member.name() else {
                continue;
            };
            let entry = declared.entry(name.text().to_string()).or_default();
            match member.kind() {
                Kind::GetAccessor => entry.0 = true,
                Kind::SetAccessor => entry.1 = true,
                _ => {}
            }
        }
        for (name, half) in declared {
            // `(false, false)` is a method or a field: a name that changes between those and an
            // accessor property is another kind of override. A class that declares one half of
            // a pair its base declares both of is carried: the lowering refuses a use of the
            // half it leaves undefined.
            if halves
                .insert(name, half)
                .is_some_and(|previous| (previous == (false, false)) != (half == (false, false)))
            {
                return Err("a class changes a name between an accessor and a method or field");
            }
        }
        for member in class.members() {
            let Some(name) = member.name() else {
                continue;
            };
            let accessor = matches!(member.kind(), Kind::GetAccessor | Kind::SetAccessor);
            let signature = accessor.then(|| signature(*member)).flatten();
            // An override may not change who can reach the method: the export follows the root,
            // so a protected method widened to a public one would stay unexported.
            let flags = member.modifier_flags();
            let access = if flags.contains(ModifierFlags::Private) {
                2
            } else if flags.contains(ModifierFlags::Protected) {
                1
            } else {
                0
            };
            let shape = (signature, access);
            // Why a refusal: a static member belongs to its own class, and the table keeps one
            // static slot for a name.
            if flags.contains(ModifierFlags::Static) {
                // An overload signature has no body and shares the name of its implementation.
                if (member.kind() != Kind::MethodDeclaration || member.body().is_some())
                    && !statics.insert(name.text().to_string())
                {
                    return Err(
                        "a class redeclares a static member of a class above it, or a field with an initializer",
                    );
                }
                continue;
            }
            if let Some(previous) =
                seen.insert((name.text().to_string(), member.kind()), shape.clone())
                && (previous != shape
                    || !(matches!(
                        member.kind(),
                        Kind::MethodDeclaration | Kind::GetAccessor | Kind::SetAccessor
                    ) || redeclares_field(*member))
                    || (accessor && shape.0.is_none()))
            {
                return Err(
                    "a class redeclares a field with an initializer, or an accessor or a method with another access, or an accessor that writes another type",
                );
            }
        }
    }
    Ok(())
}

/// Whether `member` is a `declare` field, which restates a field the classes above declare.
fn redeclares_field(member: P<Node>) -> bool {
    member.kind() == Kind::PropertyDeclaration
        && member.modifier_flags().contains(ModifierFlags::Ambient)
}

/// The names and written types of an accessor's parameters and of its result, for one that
/// names every one of them with a keyword type and takes no default, optional or rest parameter.
type Signature = (Vec<(String, Kind)>, Kind);

fn signature(method: P<Node>) -> Option<Signature> {
    let keyword = |node: P<Node>| {
        matches!(
            node.kind(),
            Kind::NumberKeyword | Kind::StringKeyword | Kind::BooleanKeyword | Kind::VoidKeyword
        )
        .then_some(node.kind())
    };
    let mut parameters = Vec::new();
    for parameter in method.parameters() {
        let name = parameter
            .name()
            .filter(|name| name.kind() == Kind::Identifier)?;
        if parameter.initializer().is_some()
            || parameter.question_token().is_some()
            || parameter
                .as_parameter_declaration()
                .dot_dot_dot_token()
                .is_some()
            || !parameter.modifier_flags().is_empty()
        {
            return None;
        }
        parameters.push((name.text().to_string(), keyword(parameter.type_node()?)?));
    }
    // An unwritten result is inferred from the body, so two methods may differ in it unseen. A
    // setter has none.
    let result = if method.kind() == Kind::SetAccessor {
        Kind::VoidKeyword
    } else {
        keyword(method.type_node()?)?
    };
    Some((parameters, result))
}

/// Whether `node`, a `super`, is only the receiver of a call of a method: `super.name(...)`. The
/// table runs the method the base declares on the one object, so that call needs no copy of the
/// base. Any other use of `super` (the constructor call, a property read, a value) is not carried.
pub(super) fn super_method_call(node: P<Node>) -> bool {
    node.parent().is_some_and(|access| {
        access.kind() == Kind::PropertyAccessExpression
            && access.expression() == Some(node)
            && access
                .name()
                .is_some_and(|name| name.kind() == Kind::Identifier)
            && access.parent().is_some_and(|call| {
                call.kind() == Kind::CallExpression && call.expression() == Some(access)
            })
    })
}

/// Whether `node`, a `super`, is the callee of the `super()` that opens a constructor: the base's
/// constructor runs first in its own right, so the call needs no copy of it.
pub(super) fn super_constructor_call(node: P<Node>) -> bool {
    node.parent().is_some_and(|call| {
        call.kind() == Kind::CallExpression
            && call.expression() == Some(node)
            && call.arguments().is_empty()
    })
}
