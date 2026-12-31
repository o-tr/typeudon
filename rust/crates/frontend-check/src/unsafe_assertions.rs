//! `value as T` is accepted only where the checker can prove it, and so is an `any` wherever it is
//! used: everything after this trusts the types of the program.
//!
//! Why apart from `unsafe_syntax`: whether an assertion claims more than is known depends on the
//! type of its operand, which needs a checker over the text.
use crate::files::GlobalPosition as _;
use crate::location::LineIndex;
use anyhow::Result;
use tsrs_ast::{Kind, Node};
use tsrs_checker::{Checker, TypeFlags};
use tsrs_core::P;

/// Why `JSON.parse` has no lowering. An assertion on its result says it too: the advice to test the
/// value would lead to the same refusal.
pub const JSON_PARSE_REFUSAL: &str = "`JSON.parse` is not supported: the SDK's VRCJson parser is not specified to match ECMAScript's, so its result cannot stand for `JSON.parse`'s; call `VRCJson.TryDeserializeFromJson` and read the DataToken it returns";

/// Refuses every assertion under `root` that says more about a value than its type does. `checker`
/// is of a program that type-checks with `noUncheckedIndexedAccess`: without the option an element
/// read is typed as present, and an assertion on it would hide that it may be absent. `source` is
/// the text of `root`, and `host` the file name of the host declarations. `has_errors` says that the
/// program has a type error: an `any` stored in it may stand for a type the checker could not give,
/// and is judged when the linked program, which has none, is.
pub fn refuse_in(
    program: &tsrs_compiler::Program,
    checker: &mut Checker,
    root: P<Node>,
    source: &str,
    host: &str,
    has_errors: bool,
) -> Result<()> {
    match refusals(program, checker, root, source, host, has_errors)
        .into_iter()
        .next()
    {
        None => Ok(()),
        Some(refusal) => Err(refusal),
    }
}

/// An authenticated authored immutable rejection-return request. Its physical
/// type is still unproved until the exact lowered reason has been checked.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct DeferredReasonClaim {
    origin: typeudon_hir::Origin,
    ty: typeudon_hir::ValueType,
}
impl DeferredReasonClaim {
    pub(crate) fn checked(origin: typeudon_hir::Origin, ty: typeudon_hir::ValueType) -> Self {
        Self { origin, ty }
    }
    pub fn origin(self) -> typeudon_hir::Origin {
        self.origin
    }
    pub fn ty(self) -> typeudon_hir::ValueType {
        self.ty
    }
    /// The linker's authenticated written-to-compiled mapping. A changed or
    /// missing occurrence cannot transport a claim.
    pub fn relocated(
        self,
        original: &str,
        compiled: &str,
        origin: typeudon_hir::Origin,
    ) -> Option<Self> {
        let written = original.get(self.origin.start as usize..self.origin.end as usize)?;
        let actual = compiled.get(origin.start as usize..origin.end as usize)?;
        (written == actual && !written.is_empty()).then_some(Self { origin, ..self })
    }
}

/// Only a driver carrying the returned occurrences to final lowering can
/// defer these claims. An ordinary standalone checker still refuses them.
pub fn refuse_in_deferred(
    program: &tsrs_compiler::Program,
    checker: &mut Checker,
    root: P<Node>,
    source: &str,
    host: &str,
    has_errors: bool,
    deferred: &mut Vec<DeferredReasonClaim>,
) -> Result<()> {
    let mut reasons = crate::check::promise_handler_returns::ImmediateReasons::new(root);
    let mut issued: typeudon_hir::HashSet<_> = deferred.iter().copied().collect();
    for claim @ (_, operand, operand_type, target) in
        claims(program, checker, root, host, has_errors)
    {
        let request = (!has_errors && operand_type.flags().intersects(TypeFlags::Any))
            .then(|| reasons.deferred_claim(program, checker, operand, target, source))
            .flatten();
        let Some(request) = request else {
            return Err(refusal(checker, claim, source));
        };
        if issued.insert(request) {
            deferred.push(request);
        }
    }
    Ok(())
}

/// The refusal of every assertion that `refuse_in` refuses, in source order.
pub(crate) fn refusals(
    program: &tsrs_compiler::Program,
    checker: &mut Checker,
    root: P<Node>,
    source: &str,
    host: &str,
    has_errors: bool,
) -> Vec<anyhow::Error> {
    claims(program, checker, root, host, has_errors)
        .into_iter()
        .map(|claim| refusal(checker, claim, source))
        .collect()
}

fn refusal(
    checker: &mut Checker,
    (node, _, operand, target): Claim,
    source: &str,
) -> anyhow::Error {
    let start = node
        .global_pos()
        .map(|pos| tsrs_scanner::skip_trivia(source, pos));
    let end = node.global_end();
    let written = start
        .zip(end)
        .and_then(|(start, end)| source.get(start as usize..end as usize))
        .unwrap_or("assertion");
    let (line, column) = start
        .and_then(|start| LineIndex::new(source).position(source, start as usize))
        .unwrap_or_default();
    let origin = start
        .zip(end)
        .map(|(start, end)| typeudon_hir::Origin { start, end })
        .unwrap_or_default();
    if is_json_parse(checker, node) {
        return typeudon_hir::Unsupported::reject_at(origin, JSON_PARSE_REFUSAL);
    }
    if operand.flags().intersects(TypeFlags::Any) && target.flags().intersects(TypeFlags::Unknown) {
        return typeudon_hir::Unsupported::reject_at(
            origin,
            format!(
                "`{written}` at {line}:{column}: this value has the type `any`, which says nothing about it, and nothing here says what it has to be; write the type where the value comes from (name a parameter instead of reading `arguments`, `new Map<string, number>()`, `Generator<number, void>`) or where it is used or returned (`: number`)"
            ),
        );
    }
    let operand = checker.type_to_string_exported(operand);
    let target = checker.type_to_string_exported(target);
    typeudon_hir::Unsupported::reject_at(
        origin,
        format!(
            "`{written}` at {line}:{column}: the type `{operand}` of this value does not prove it is `{target}`, and nothing checks a type assertion at run time; test the value instead (`if (value !== null)`, `typeof value === \"string\"`, `value instanceof Error`), or declare the type where the value is made"
        ),
    )
}

/// An assertion or a returned expression, with its operand's type and what is claimed.
type Claim = (
    P<Node>,
    P<Node>,
    P<tsrs_checker::Type>,
    P<tsrs_checker::Type>,
);

/// The claims under `node`, in source order, that say more than is known.
fn claims(
    program: &tsrs_compiler::Program,
    checker: &mut Checker,
    node: P<Node>,
    host: &str,
    has_errors: bool,
) -> Vec<Claim> {
    let mut reasons = crate::check::promise_handler_returns::ImmediateReasons::new(node);
    let mut found = Vec::new();
    let mut pending = vec![node];
    while let Some(node) = pending.pop() {
        if matches!(
            node.kind(),
            Kind::AsExpression | Kind::TypeAssertionExpression
        ) && let (Some(operand), Some(target)) = (node.expression(), node.type_node())
            && !tsrs_ast::is_const_assertion(node)
        {
            let source = checker.get_type_at_location(operand);
            let target = checker.get_type_at_location(target);
            let unknown = source.flags().intersects(TypeFlags::Any);
            let source = known_source(program, checker, operand, source, target, &mut reasons);
            let supported = (proven(checker, source, target, host)
                && !(unknown && is_viewed_wider(checker, source, target)))
                || (crate::check::signed_int32_literal(operand).is_some()
                    && crate::check::signed_enum_operand(checker, node, target, host));
            if !supported {
                found.push((node, operand, source, target));
            }
        } else if let Some(source) = unknown_value(checker, node, has_errors) {
            let claimed = match place_of(checker, node) {
                Place::Takes(target) => {
                    let source = known_source(program, checker, node, source, target, &mut reasons);
                    (!proven(checker, source, target, host)
                        || is_viewed_wider(checker, source, target))
                    .then_some((source, target))
                }
                Place::Operand => {
                    let known = supplied_type(checker, node).unwrap_or(source);
                    let computed = TypeFlags::NumberLike | TypeFlags::BigIntLike;
                    let holds = constituents(known)
                        .iter()
                        .all(|part| part.flags().intersects(computed));
                    (!holds).then(|| (known, checker.get_number_type()))
                }
                Place::Tested => None,
                Place::Untyped => Some((source, checker.get_unknown_type())),
            };
            if let Some((source, target)) = claimed {
                found.push((node, node, source, target));
            }
        }
        let first = pending.len();
        node.for_each_child(&mut |child| {
            pending.push(child);
            false
        });
        pending[first..].reverse();
    }
    found
}

/// The type of `operand`, which the checker gives as `source`.
fn known_source(
    program: &tsrs_compiler::Program,
    checker: &mut Checker,
    operand: P<Node>,
    source: P<tsrs_checker::Type>,
    target: P<tsrs_checker::Type>,
    reasons: &mut crate::check::promise_handler_returns::ImmediateReasons,
) -> P<tsrs_checker::Type> {
    if source.flags().intersects(TypeFlags::Any) {
        supplied_type(checker, operand)
            .or_else(|| {
                crate::check::promise_handler_returns::ordinary_reason_target(target)
                    .then(|| reasons.returned_type(program, checker, operand))
                    .flatten()
            })
            .unwrap_or(source)
    } else {
        source
    }
}

/// What the place of an expression does with a value it is given.
enum Place {
    /// It takes the value as this type.
    Takes(P<tsrs_checker::Type>),
    /// It computes with the value, or takes it apart: right only for a value of a known type.
    Operand,
    /// It asks about the value or passes it on as it is, so that any value is right there.
    Tested,
    /// It gives the value a type nobody wrote, or nothing is known of it.
    Untyped,
}

/// The type of the expression `node` where it is `any`, unless its place is judged with the
/// expression around it, which is `any` too.
fn unknown_value(
    checker: &mut Checker,
    node: P<Node>,
    has_errors: bool,
) -> Option<P<tsrs_checker::Type>> {
    let shorthand = node
        .parent()
        .is_some_and(|parent| parent.kind() == Kind::ShorthandPropertyAssignment);
    if !(tsrs_ast::is_expression_node(node) || shorthand && node.kind() == Kind::Identifier)
        // The name in `#name in value` is no value.
        || matches!(
            node.kind(),
            Kind::SpreadElement | Kind::OmittedExpression | Kind::PrivateIdentifier
        )
    {
        return None;
    }
    let ty = checker.get_type_at_location(node);
    // Why the errors matter: the type is then what the checker gives where it could give none.
    (ty.flags().intersects(TypeFlags::Any) && !has_errors && !is_handed_on(node)).then_some(ty)
}

/// Whether the expression around `node` has the value of `node`, or of a member of it.
fn is_handed_on(node: P<Node>) -> bool {
    let Some(parent) = node.parent() else {
        return false;
    };
    match parent.kind() {
        Kind::ParenthesizedExpression
        | Kind::NonNullExpression
        | Kind::SatisfiesExpression
        | Kind::AsExpression
        | Kind::TypeAssertionExpression
        | Kind::PropertyAccessExpression => true,
        Kind::ElementAccessExpression => parent.expression() == Some(node),
        Kind::ConditionalExpression => parent.as_conditional_expression().condition() != node,
        Kind::BinaryExpression => {
            let binary = parent.as_binary_expression();
            match binary.operator_token().kind() {
                Kind::QuestionQuestionToken | Kind::BarBarToken | Kind::AmpersandAmpersandToken => {
                    true
                }
                Kind::CommaToken => binary.right() == node,
                _ => false,
            }
        }
        _ => false,
    }
}

/// What the place of `node` does with its value. A place that is not named here refuses.
fn place_of(checker: &mut Checker, node: P<Node>) -> Place {
    let Some(parent) = node.parent() else {
        return Place::Untyped;
    };
    match parent.kind() {
        Kind::ExpressionStatement
        | Kind::ThrowStatement
        | Kind::IfStatement
        | Kind::WhileStatement
        | Kind::DoStatement
        | Kind::ForStatement
        | Kind::SwitchStatement
        | Kind::CaseClause
        | Kind::TypeOfExpression
        | Kind::VoidExpression
        | Kind::ConditionalExpression => return Place::Tested,
        Kind::TemplateSpan
            if parent
                .parent()
                .and_then(|template| template.parent())
                .is_none_or(|around| around.kind() != Kind::TaggedTemplateExpression) =>
        {
            return Place::Tested;
        }
        Kind::PrefixUnaryExpression => {
            return if parent.as_prefix_unary_expression().operator() == Kind::ExclamationToken {
                Place::Tested
            } else {
                Place::Operand
            };
        }
        Kind::ElementAccessExpression => return Place::Operand,
        Kind::CallExpression | Kind::NewExpression if parent.expression() == Some(node) => {
            return Place::Untyped;
        }
        // Why the variable is no claim: it has the type `any` itself, and each use of it is judged.
        Kind::VariableDeclaration if parent.type_node().is_none() => {
            return if parent
                .name()
                .is_some_and(|name| name.kind() == Kind::Identifier)
            {
                Place::Tested
            } else {
                Place::Untyped
            };
        }
        Kind::BinaryExpression => {
            let binary = parent.as_binary_expression();
            let operator = binary.operator_token().kind();
            let other = if binary.left() == node {
                binary.right()
            } else {
                binary.left()
            };
            match operator {
                Kind::EqualsEqualsToken
                | Kind::EqualsEqualsEqualsToken
                | Kind::ExclamationEqualsToken
                | Kind::ExclamationEqualsEqualsToken
                | Kind::CommaToken => return Place::Tested,
                Kind::InstanceOfKeyword if binary.left() == node => return Place::Tested,
                // The text of a value, whatever it is.
                Kind::PlusToken | Kind::PlusEqualsToken
                    if checker
                        .get_type_at_location(other)
                        .flags()
                        .intersects(TypeFlags::StringLike) =>
                {
                    return Place::Tested;
                }
                Kind::EqualsToken
                | Kind::QuestionQuestionEqualsToken
                | Kind::BarBarEqualsToken
                | Kind::AmpersandAmpersandEqualsToken => {
                    let left = tsrs_ast::skip_parentheses(binary.left());
                    if left == node || binary.left() == node {
                        // The place that is written, not a value that is used. A member of an `any` is
                        // the place of a type nobody knows, which the written value may not have.
                        let known = node.kind() == Kind::Identifier
                            || node.expression().is_some_and(|object| {
                                !checker
                                    .get_type_at_location(object)
                                    .flags()
                                    .intersects(TypeFlags::Any)
                            });
                        return if known { Place::Tested } else { Place::Untyped };
                    }
                    if left.kind() == Kind::Identifier
                        && checker
                            .get_type_at_location(left)
                            .flags()
                            .intersects(TypeFlags::Any)
                    {
                        return Place::Tested;
                    }
                }
                _ => return Place::Operand,
            }
        }
        _ => {}
    }
    let Some(target) = checker.get_contextual_type_exported(node, tsrs_checker::ContextFlags::None)
    else {
        return Place::Untyped;
    };
    if !target.flags().intersects(TypeFlags::Any) {
        return Place::Takes(target);
    }
    // Why not every `any`: one inferred from the value itself, for an element of an array or for a
    // type parameter, would carry the value on inside a type that is no longer `any`.
    if is_written_any_argument(checker, parent, node) {
        Place::Tested
    } else {
        Place::Untyped
    }
}

/// Whether `value` is an argument of `call` for a parameter that is itself declared `any`.
fn is_written_any_argument(checker: &mut Checker, call: P<Node>, value: P<Node>) -> bool {
    if !matches!(call.kind(), Kind::CallExpression | Kind::NewExpression) {
        return false;
    }
    let Some(position) = call.arguments().iter().position(|one| *one == value) else {
        return false;
    };
    let Some(declaration) = checker.get_resolved_signature_exported(call).declaration() else {
        return false;
    };
    let parameters: Vec<_> = declaration
        .parameters()
        .iter()
        .copied()
        .filter(|parameter| !tsrs_ast::is_this_parameter(*parameter))
        .collect();
    let Some(parameter) = parameters.get(position).or(parameters.last()).copied() else {
        return false;
    };
    let rest = parameter
        .as_parameter_declaration()
        .dot_dot_dot_token()
        .is_some();
    let Some(written) = parameter.type_node() else {
        return false;
    };
    if rest {
        written.kind() == Kind::ArrayType
            && written.as_array_type_node().element_type().kind() == Kind::AnyKeyword
    } else {
        position < parameters.len() && written.kind() == Kind::AnyKeyword
    }
}

/// Whether `claim`, a returned value or an assertion on it, is of a call of the default library's
/// `JSON.parse`.
fn is_json_parse(checker: &mut Checker, claim: P<Node>) -> bool {
    let call = crate::wrappers::skip_outer_expressions(claim, crate::wrappers::ANY);
    if call.kind() != Kind::CallExpression {
        return false;
    }
    let Some(callee) = call
        .expression()
        .filter(|callee| callee.kind() == Kind::PropertyAccessExpression)
    else {
        return false;
    };
    let Some(json) = checker.get_global_symbol_exported("JSON", tsrs_ast::SymbolFlags::Value, None)
    else {
        return false;
    };
    let json = checker.get_type_of_symbol_exported(json);
    let parse = checker.get_property_of_type_exported(json, "parse");
    let member = callee.as_property_access_expression().name();
    parse.is_some() && checker.get_symbol_at_location_exported(member) == parse
}

/// The type of what `operand` reads through a function's own `arguments`, which the checker gives
/// as `any`: that of the argument the call of the callback passes. `None` where it is no such read,
/// or where the argument or the member is not known.
fn supplied_type(checker: &mut Checker, operand: P<Node>) -> Option<P<tsrs_checker::Type>> {
    let read = tsrs_ast::skip_parentheses(operand);
    let ty = checker.get_type_at_location(read);
    if !ty.flags().intersects(TypeFlags::Any) {
        return Some(ty);
    }
    if read.kind() == Kind::ConditionalExpression {
        let conditional = read.as_conditional_expression();
        let arms = [conditional.when_true(), conditional.when_false()];
        return union_of(checker, arms);
    }
    if read.kind() == Kind::Identifier {
        // Why only a `const`: any other binding may hold what a later write gave it.
        let variable = checker
            .get_symbol_at_location_exported(read)
            .and_then(|symbol| symbol.value_declaration())
            .filter(|one| {
                one.kind() == Kind::VariableDeclaration
                    && one.type_node().is_none()
                    && one
                        .parent()
                        .is_some_and(|list| list.flags().contains(tsrs_ast::NodeFlags::Const))
            })?;
        return supplied_type(checker, variable.initializer()?);
    }
    if read.kind() == Kind::BinaryExpression {
        let binary = read.as_binary_expression();
        return match binary.operator_token().kind() {
            Kind::PlusToken => {
                let number = |ty: P<tsrs_checker::Type>| {
                    constituents(ty)
                        .iter()
                        .all(|part| part.flags().intersects(TypeFlags::NumberLike))
                };
                (number(supplied_type(checker, binary.left())?)
                    && number(supplied_type(checker, binary.right())?))
                .then(|| checker.get_number_type())
            }
            Kind::QuestionQuestionToken => {
                let left = supplied_type(checker, binary.left())?;
                let left = checker.get_non_nullable_type(left);
                let right = supplied_type(checker, binary.right())?;
                Some(checker.get_union_type_exported(&[left, right]))
            }
            Kind::BarBarToken | Kind::AmpersandAmpersandToken => {
                union_of(checker, [binary.left(), binary.right()])
            }
            Kind::CommaToken => supplied_type(checker, binary.right()),
            _ => None,
        };
    }
    if let Some(ty) = crate::check::number_text::generator_argument_type(checker, read) {
        return Some(ty);
    }
    let key = if read.kind() == Kind::PropertyAccessExpression {
        read.as_property_access_expression()
            .name()
            .text()
            .to_owned()
    } else if read.kind() == Kind::ElementAccessExpression {
        let key = read.as_element_access_expression().argument_expression();
        crate::check::literal_keys::constant_property(checker, key)?
    } else {
        return None;
    };
    let object = tsrs_ast::skip_parentheses(read.expression()?);
    if checker
        .get_symbol_at_location_exported(object)
        .is_some_and(|symbol| checker.is_arguments_symbol(symbol))
    {
        let position = key.parse().ok()?;
        return argument_type(
            checker,
            crate::check::this_binding::container(object),
            position,
        );
    }
    let object = supplied_type(checker, object)?;
    let mut read_types = Vec::new();
    for part in constituents(object) {
        // Why `undefined` for an absent object: only an optional read of it gives a value.
        if part
            .flags()
            .intersects(TypeFlags::Null | TypeFlags::Undefined)
        {
            read_types.push(checker.get_undefined_type());
            continue;
        }
        let part = checker.get_apparent_type_exported(part);
        let member = checker.get_property_of_type_exported(part, &key)?;
        read_types.push(checker.get_type_of_symbol_exported(member));
    }
    Some(checker.get_union_type_exported(&read_types))
}

fn union_of(checker: &mut Checker, parts: [P<Node>; 2]) -> Option<P<tsrs_checker::Type>> {
    let [left, right] = parts;
    let parts = [
        supplied_type(checker, left)?,
        supplied_type(checker, right)?,
    ];
    Some(checker.get_union_type_exported(&parts))
}

/// The type of the argument at `position` that a call of `function` passes: by the type that expects
/// the function where it is a callback, else by the parameter it writes there.
fn argument_type(
    checker: &mut Checker,
    function: P<Node>,
    position: usize,
) -> Option<P<tsrs_checker::Type>> {
    let expected = if function.kind() == Kind::FunctionExpression {
        checker.get_contextual_type_exported(function, tsrs_checker::ContextFlags::None)
    } else {
        None
    };
    let signature = if let Some(expected) = expected {
        let signatures =
            checker.get_signatures_of_type_exported(expected, tsrs_checker::SignatureKind::Call);
        let [signature] = signatures[..] else {
            return None;
        };
        signature
    } else {
        if !tsrs_ast::is_function_like_declaration(function)
            // Why not a parameter with a default: `arguments` keeps the absent value.
            || function.parameters().get(position)?.initializer().is_some()
        {
            return None;
        }
        checker.get_signature_from_declaration_exported(function)
    };
    (position < signature.parameters().len() && !signature.has_rest_parameter())
        .then(|| checker.get_type_at_position_exported(signature, position))
}

/// Whether an object of the type `source` would be held as another type under `target`. The checks of
/// writes through a wider type ask the checker for the type of the value, and it answers `any`.
fn is_viewed_wider(
    checker: &mut Checker,
    source: P<tsrs_checker::Type>,
    target: P<tsrs_checker::Type>,
) -> bool {
    let targets = constituents(target);
    constituents(source).iter().any(|part| {
        // A brand over a primitive is held by value.
        let object = if part.flags().intersects(TypeFlags::Intersection) {
            !part
                .types()
                .iter()
                .any(|member| member.flags().intersects(TypeFlags::Primitive))
        } else {
            part.flags()
                .intersects(TypeFlags::Object | TypeFlags::NonPrimitive)
        };
        object
            && !targets
                .iter()
                .any(|target| checker.is_type_identical_to(*part, *target))
    })
}

fn constituents(ty: P<tsrs_checker::Type>) -> Vec<P<tsrs_checker::Type>> {
    if ty.flags().intersects(TypeFlags::Union) {
        ty.types().to_vec()
    } else {
        vec![ty]
    }
}

fn proven(
    checker: &mut Checker,
    source: P<tsrs_checker::Type>,
    target: P<tsrs_checker::Type>,
    host: &str,
) -> bool {
    // Why before the assignability: an `any` is assignable to everything and says nothing about the
    // value: a rejection reason, or a type that the checker could not give.
    if source.flags().intersects(TypeFlags::Any) {
        return target
            .flags()
            .intersects(TypeFlags::Any | TypeFlags::Unknown);
    }
    let targets = constituents(target);
    if checker.is_type_assignable_to_exported(source, target) {
        return true;
    }
    // The Udon number types are brands over a JavaScript primitive, and an assertion is how their
    // values are written. Lowering proves that the value fits the carrier, or refuses.
    let bases: Vec<_> = targets
        .iter()
        .filter_map(|member| udon_brand_base(checker, *member, host))
        .collect();
    !bases.is_empty()
        && constituents(source).iter().all(|part| {
            checker.is_type_assignable_to_exported(*part, target)
                || bases
                    .iter()
                    .any(|base| checker.is_type_assignable_to_exported(*part, *base))
        })
}

/// An assertion target whose entire source type is an ordinary primitive or
/// nullish union. A lowered primitive carrier alone cannot establish this:
/// a literal, enum or brand may claim a strictly narrower set of values.
pub fn ordinary_primitive_target(ty: P<tsrs_checker::Type>) -> bool {
    if crate::check::primitive_aliases::Primitive::of_type(ty).is_some()
        || matches!(ty.flags(), TypeFlags::Null | TypeFlags::Undefined)
    {
        return true;
    }
    ty.flags().intersects(TypeFlags::Union)
        && ty
            .types()
            .iter()
            .all(|part| ordinary_primitive_target(*part))
}

/// The primitive under `ty` when it is one of the brands the host declarations declare, known by
/// where its `__brand` is declared and not by any name a project can write.
fn udon_brand_base(
    checker: &mut Checker,
    ty: P<tsrs_checker::Type>,
    host: &str,
) -> Option<P<tsrs_checker::Type>> {
    // Exactly the primitive and the brand: a further member would be a claim of its own.
    if !ty.flags().intersects(TypeFlags::Intersection) || ty.types().len() != 2 {
        return None;
    }
    let primitive = TypeFlags::Number | TypeFlags::BigInt | TypeFlags::String;
    let base = ty
        .types()
        .iter()
        .copied()
        .find(|member| member.flags().intersects(primitive))?;
    let brand = ty.types().iter().copied().find(|member| *member != base)?;
    checker.get_property_of_type_exported(brand, "__brand")?;
    // The object type itself, not only its property: a mapped type over `__brand` is the
    // project's own claim, with no declaration or with the host's.
    let declarations = brand.symbol()?.declarations();
    let declared_by_host = !declarations.is_empty()
        && declarations.iter().all(|declaration| {
            tsrs_ast::get_source_file_of_node(*declaration)
                .is_some_and(|file| file.file_name() == host)
        });
    declared_by_host.then_some(base)
}
