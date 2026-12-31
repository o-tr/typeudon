//! What the place an expression reads was declared to hold, whatever the checker has narrowed
//! it to since. Beside [`super::value_flow`], which says where a value comes from.
//!
//! Why one walk: a test, a predicate or a pattern narrows the object a member is looked up on as
//! much as the member, so a check that takes `type_at` of anything on the path for the declared
//! type takes a narrowed type for it.

use super::literal_keys::finite_string_keys;
use super::registration::SymbolAt;
use super::*;

/// The type the place `node` reads is declared as, or `None` where `node` names no place.
/// Why from the root and not the checker's type of the object: a narrowing of anything on the
/// path (`h.s`, an arm of a union) narrows the members looked up on it too.
pub(super) fn declared_type(checker: &mut Checker, node: P<Node>) -> Option<Option<P<Type>>> {
    place_type(checker, node, &mut Question::default())
}

/// What one question has found so far.
#[derive(Default)]
struct Question {
    /// The functions whose returns it has gone through. Why each once: the answer is whether
    /// any of them reads a narrowed place, and functions may call each other.
    called: std::collections::HashSet<P<Node>>,
    /// The answers of `narrowed_in`. Why kept: it walks an access both to type the object and
    /// as a part of the access, so asking again doubles the work at each level of a chain.
    narrowed: std::collections::HashMap<P<Node>, bool>,
}

fn place_type(
    checker: &mut Checker,
    node: P<Node>,
    question: &mut Question,
) -> Option<Option<P<Type>>> {
    match node.kind() {
        Kind::Identifier => {
            // The name of `a.b` is read as the whole access.
            if node.parent().is_some_and(|parent| {
                parent.kind() == Kind::PropertyAccessExpression
                    && parent.as_property_access_expression().name() == node
            }) {
                return None;
            }
            variable_type(checker, node, question).map(Some)
        }
        Kind::PropertyAccessExpression => {
            let access = node.as_property_access_expression();
            let name = access.name().text();
            // Why by the symbol: no property of a type is found by the text of a `#name`.
            if access.name().kind() == Kind::PrivateIdentifier {
                let symbol = super::called_body::declared_symbol(checker, node);
                return Some(
                    symbol.map(|symbol| crate::check::element_types::symbol_type(checker, symbol)),
                );
            }
            let object = value_type_of(checker, access.expression(), question);
            Some(object.and_then(|object| member_of(checker, object, Some(name), None)))
        }
        Kind::ElementAccessExpression => {
            let access = node.as_element_access_expression();
            let key = access.argument_expression();
            let object = value_type_of(checker, access.expression(), question);
            // The selector is another evaluated place too. Its narrowed type would
            // reintroduce the very narrowing this declared-value walk excludes.
            let key_type = value_type_of(checker, key, question);
            Some(object.and_then(|object| {
                let mut key_type = key_type?;
                if key_type
                    .flags()
                    .intersects(TypeFlags::TypeParameter | TypeFlags::IndexedAccess)
                {
                    key_type = checker.get_base_constraint_of_type_exported(key_type)?;
                }
                if let Some(names) = finite_string_keys(key_type) {
                    return names
                        .iter()
                        .map(|name| member_of(checker, object, Some(name), None))
                        .collect::<Option<Vec<_>>>()
                        .and_then(|found| union(checker, found));
                }
                if let Some(keys) = super::literal_keys::finite_numeric_keys(checker, key_type) {
                    let index = checker.number_type;
                    return keys
                        .iter()
                        .map(|(name, _)| member_of(checker, object, Some(name), Some(index)))
                        .collect::<Option<Vec<_>>>()
                        .and_then(|found| union(checker, found));
                }
                // No exact member is named. Every declared key arm must be
                // accounted for; choosing a numeric index for a string arm
                // can lose a member of its declared value domain.
                let arms = members(&key_type);
                let mut indices = Vec::new();
                for &arm in arms {
                    let index = if arm.flags().intersects(TypeFlags::StringLike) {
                        checker.string_type
                    } else if arm.flags().intersects(TypeFlags::NumberLike) {
                        checker.number_type
                    } else {
                        return None;
                    };
                    if !indices.contains(&index) {
                        indices.push(index);
                    }
                }
                indices
                    .into_iter()
                    .map(|index| member_of(checker, object, None, Some(index)))
                    .collect::<Option<Vec<_>>>()
                    .and_then(|found| union(checker, found))
            }))
        }
        _ => None,
    }
}

/// The declared type of the variable `name` names.
fn variable_type(checker: &mut Checker, name: P<Node>, question: &mut Question) -> Option<P<Type>> {
    let symbol = super::registration::use_symbol(checker, name)?;
    let ty = crate::check::element_types::symbol_type(checker, symbol);
    // Why the initializer: a type nobody wrote is inferred from it, narrowing and all.
    let Some(declaration) = symbol.value_declaration() else {
        return Some(ty);
    };
    // Why always the member: the pattern reads it under whatever narrows it there.
    if declaration.kind() == Kind::BindingElement {
        let source = declaration
            .parent()
            .and_then(|pattern| pattern.parent())
            .and_then(|owner| taken_from(owner).map(|(value, _)| value));
        return member_source_type(checker, declaration, question)
            .map(|member| Some(defaulted(checker, declaration, member, question)))
            .unwrap_or_else(|| {
                // A rest element, or a parameter's pattern, names no member.
                (!source.is_some_and(|source| narrowed_in(checker, source, question))).then_some(ty)
            });
    }
    if declaration.kind() == Kind::VariableDeclaration
        && declaration.type_node().is_none()
        && let Some((value, _)) = taken_from(declaration)
        && narrowed_in(checker, value, question)
    {
        return declared_taken(checker, declaration, question);
    }
    Some(ty)
}

/// What the variable of `element` may hold, the member it takes being `member`: a default
/// stands in for `undefined`, and for nothing else.
fn defaulted(
    checker: &mut Checker,
    element: P<Node>,
    member: P<Type>,
    question: &mut Question,
) -> P<Type> {
    let Some(default) = element
        .initializer()
        .and_then(|default| value_type_of(checker, default, question))
    else {
        return member;
    };
    let mut parts = vec![checker.get_non_nullable_type(member), default];
    if super::nullability::may_be_null(member) {
        parts.push(checker.get_null_type());
    }
    union(checker, parts).unwrap_or(member)
}

/// The expression the variable declaration or parameter `owner` takes its value from, and
/// whether it takes an element of it, as the head of a `for...of` does.
fn taken_from(owner: P<Node>) -> Option<(P<Node>, bool)> {
    if let Some(value) = owner.initializer() {
        return Some((value, false));
    }
    let statement = owner
        .parent()?
        .parent()
        .filter(|statement| statement.kind() == Kind::ForOfStatement)?;
    Some((statement.expression()?, true))
}

/// The declared type of what `owner` is given.
fn declared_taken(
    checker: &mut Checker,
    owner: P<Node>,
    question: &mut Question,
) -> Option<P<Type>> {
    let (value, element) = taken_from(owner)?;
    let ty = value_type_of(checker, value, question)?;
    if element {
        element_type(checker, ty)
    } else {
        Some(ty)
    }
}

/// Whether `expression` reads a place that the checker narrows there, itself or in what a
/// function it calls returns with no written type. Why a function's own body is left out: what
/// it reads is not what the expression evaluates to.
fn narrowed_in(checker: &mut Checker, expression: P<Node>, question: &mut Question) -> bool {
    if let Some(&answer) = question.narrowed.get(&expression) {
        return answer;
    }
    let called = question.called.len();
    let answer = find_narrowed_in(checker, expression, question);
    // Why not a yes that went through a function not walked before: a later ask skips it.
    if !answer || question.called.len() == called {
        question.narrowed.insert(expression, answer);
    }
    answer
}

fn find_narrowed_in(checker: &mut Checker, expression: P<Node>, question: &mut Question) -> bool {
    if tsrs_ast::is_function_like(expression) {
        return false;
    }
    if tsrs_ast::is_type_node(expression) {
        return queries_narrowed(checker, expression, question);
    }
    if let Some(declared) = place_type(checker, expression, question) {
        let read = checker.type_at(expression);
        // Why not where only a literal of the declared kind is left: no answer turns on it.
        if declared != Some(read)
            && declared != Some(checker.get_base_type_of_literal_type_exported(read))
            && !declared.is_some_and(|declared| same_literal(checker, declared, read))
        {
            return true;
        }
    }
    // Why the callee's returns: a return type nobody wrote is inferred from them.
    if expression.kind() == Kind::CallExpression
        && let Some(callee) = checker
            .get_resolved_signature_exported(expression)
            .declaration()
        && callee.type_node().is_none()
        && let Some(body) = callee.body()
        && question.called.insert(callee)
        && returns_narrowed(checker, body, body.kind() != Kind::Block, question)
    {
        return true;
    }
    let mut found = false;
    expression.for_each_child(&mut |child| {
        found = found || narrowed_in(checker, child, question);
        found
    });
    found
}

/// Whether the two are one literal. Why asked: the checker has a type of its own for a literal
/// that may still widen, as a `const` with no written type passes it on.
fn same_literal(checker: &mut Checker, left: P<Type>, right: P<Type>) -> bool {
    left.flags().intersects(TypeFlags::Literal)
        && right.flags().intersects(TypeFlags::Literal)
        && checker.is_type_assignable_to_exported(left, right)
        && checker.is_type_assignable_to_exported(right, left)
}

/// Whether a `typeof` in the type `node` reads a narrowed place. Why only `typeof`: no other
/// name in a type reads a value.
fn queries_narrowed(checker: &mut Checker, node: P<Node>, question: &mut Question) -> bool {
    if node.kind() == Kind::TypeQuery {
        // Why not a qualified name: what narrows it is not asked here.
        let name = node.as_type_query_node().expr_name;
        return name.kind() != Kind::Identifier || narrowed_in(checker, name, question);
    }
    let mut found = false;
    node.for_each_child(&mut |child| {
        found = found || queries_narrowed(checker, child, question);
        found
    });
    found
}

/// Whether a value that `node`, a part of a function's body, returns reads a narrowed place.
fn returns_narrowed(
    checker: &mut Checker,
    node: P<Node>,
    returned: bool,
    question: &mut Question,
) -> bool {
    if returned {
        return narrowed_in(checker, node, question);
    }
    if tsrs_ast::is_function_like(node) {
        return false;
    }
    let returns = node.kind() == Kind::ReturnStatement;
    let mut found = false;
    node.for_each_child(&mut |child| {
        found = found || returns_narrowed(checker, child, returns, question);
        found
    });
    found
}

/// The type of what `expression` evaluates to, with no narrowing of a place taken into it, or
/// `None` where it is not known. The type a decision made before the typed IR may rely on: a
/// narrowing need not hold by the read, and no later pass sees an answer that rested on it.
pub fn declared_value(checker: &mut Checker, expression: P<Node>) -> Option<P<Type>> {
    value_type_of(checker, expression, &mut Question::default())
}

fn value_type_of(
    checker: &mut Checker,
    expression: P<Node>,
    question: &mut Question,
) -> Option<P<Type>> {
    match expression.kind() {
        Kind::ParenthesizedExpression | Kind::NonNullExpression | Kind::SatisfiesExpression => {
            value_type_of(checker, expression.expression()?, question)
        }
        Kind::Identifier => variable_type(checker, expression, question),
        // A string whatever its substitutions were narrowed to.
        Kind::TemplateExpression => Some(checker.get_string_type()),
        Kind::PropertyAccessExpression | Kind::ElementAccessExpression => {
            place_type(checker, expression, question).flatten()
        }
        // Which operand `||` and `??` hand on is `origin`'s answer; the value is one of the two.
        // Why not `&&`: its left operand is the result where it is falsy.
        Kind::BinaryExpression
            if matches!(
                value_flow::origin(expression),
                value_flow::Origin::Either(..)
            ) =>
        {
            let binary = expression.as_binary_expression();
            let arms = [binary.left(), binary.right()]
                .into_iter()
                .map(|arm| value_type_of(checker, arm, question))
                .collect::<Option<Vec<_>>>()?;
            union(checker, arms)
        }
        Kind::ConditionalExpression => {
            let conditional = expression.as_conditional_expression();
            let arms = [conditional.when_true(), conditional.when_false()]
                .into_iter()
                .map(|arm| value_type_of(checker, arm, question))
                .collect::<Option<Vec<_>>>()?;
            union(checker, arms)
        }
        // Why before the last arm: a written return type holds whatever has narrowed the path to
        // the callee or an argument, which the last arm would take for unknown.
        Kind::CallExpression if let Some(ty) = written_return(checker, expression, question) => {
            Some(ty)
        }
        // Why not where a read in it is narrowed: the type of another expression may carry
        // that narrowing (`id(h.v)`, `[h.v][0]`), an assertion's too (`h.v as typeof h.v`).
        _ => (!narrowed_in(checker, expression, question)).then(|| checker.type_at(expression)),
    }
}

/// The one signature that the declared type of what `call` calls has, or `None` where an
/// argument or a narrowing could choose another.
fn written_signature(
    checker: &mut Checker,
    call: P<Node>,
    kind: SignatureKind,
    question: &mut Question,
) -> Option<P<tsrs_checker::Signature>> {
    let callee = value_type_of(checker, call.expression()?, question)?;
    let callee = checker.get_non_nullable_type(callee);
    // Why not a union of function types: one signature of it stands for several declarations.
    if callee.flags().intersects(TypeFlags::Union) {
        return None;
    }
    let [signature] = checker.get_signatures_of_type_exported(callee, kind)[..] else {
        return None;
    };
    Some(signature)
}

/// This actual call cannot add an assertion or predicate refinement or terminate
/// the checker flow. Require the common declared single signature to agree with
/// the selected call. An inferred result has no written contract, so it must
/// come from the very same non-generic checked source signature, with a known
/// result. This says nothing about executing the call, which may run arbitrary
/// project code.
pub(super) fn transparent_call_flow(checker: &mut Checker, call: P<Node>) -> bool {
    if call.kind() != Kind::CallExpression
        || call.flags().contains(tsrs_ast::NodeFlags::OptionalChain)
    {
        return false;
    }
    let mut question = Question::default();
    let Some(declared) = written_signature(checker, call, SignatureKind::Call, &mut question)
    else {
        return false;
    };
    let actual = checker.get_resolved_signature_exported(call);
    let Some(declaration) = declared.declaration() else {
        return false;
    };
    if actual.declaration() != Some(declaration) || !declared.type_parameters().is_empty() {
        return false;
    }
    let inferred = declaration.type_node().is_none();
    // A selected signature that merely shares a declaration does not prove an
    // inferred result contract. Both queries must identify the exact source
    // signature rather than an instantiated, contextual or synthetic one.
    if inferred && (declared != actual || declaration.body().is_none()) {
        return false;
    }
    let unproved = if inferred {
        TypeFlags::Never | TypeFlags::AnyOrUnknown | TypeFlags::Instantiable
    } else {
        TypeFlags::Never
    };
    [declared, actual].into_iter().all(|signature| {
        checker
            .get_type_predicate_of_signature_exported(signature)
            .is_none()
            && !checker
                .get_return_type_of_signature_exported(signature)
                .flags()
                .intersects(unproved)
    })
}

/// The return type written for the signature of `call`.
fn written_return(
    checker: &mut Checker,
    call: P<Node>,
    question: &mut Question,
) -> Option<P<Type>> {
    // Why not an optional chain: it also answers `undefined`.
    if call.flags().contains(tsrs_ast::NodeFlags::OptionalChain) {
        return None;
    }
    let signature = written_signature(checker, call, SignatureKind::Call, question)?;
    let declaration = signature.declaration()?;
    let written = declaration.type_node()?;
    if !declaration.type_parameters().is_empty() || queries_narrowed(checker, written, question) {
        return None;
    }
    let ty = checker.get_return_type_of_signature_exported(signature);
    (!ty.flags().intersects(TypeFlags::TypeParameter)).then_some(ty)
}

/// The type the member `name`, or an element by `index`, of `object` is declared as, in
/// whichever arm of a union has it.
pub(super) fn member_of(
    checker: &mut Checker,
    object: P<Type>,
    name: Option<&str>,
    index: Option<P<Type>>,
) -> Option<P<Type>> {
    let object = checker.get_non_nullable_type(object);
    let arms = members(&object).to_vec();
    // Why every arm: the value may be of a subclass of an arm that declares no such member,
    // so what the others declare does not bound it.
    let found = arms
        .into_iter()
        .map(
            |arm| match name.and_then(|name| checker.get_property_of_type_exported(arm, name)) {
                Some(member) => Some(crate::check::element_types::symbol_type(checker, member)),
                None => checker.get_index_type_of_type(arm, index.unwrap_or(checker.string_type)),
            },
        )
        .collect::<Option<Vec<_>>>()?;
    union(checker, found)
}

fn union(checker: &mut Checker, found: Vec<P<Type>>) -> Option<P<Type>> {
    match found.as_slice() {
        [] => None,
        [only] => Some(*only),
        _ => Some(checker.get_union_type_exported(&found)),
    }
}

/// The declared type of the value `pattern` takes apart, where it is read from a value.
fn pattern_source(
    checker: &mut Checker,
    pattern: P<Node>,
    question: &mut Question,
) -> Option<P<Type>> {
    let owner = pattern.parent()?;
    match owner.kind() {
        Kind::BindingElement => member_source_type(checker, owner, question),
        _ => declared_taken(checker, owner, question),
    }
}

/// The declared type of the value the object or array pattern `pattern` takes apart.
pub(super) fn pattern_value(checker: &mut Checker, pattern: P<Node>) -> Option<P<Type>> {
    pattern_source(checker, pattern, &mut Question::default())
}

/// The declared type of the member that the binding element `node` reads.
pub(super) fn element_source_type(checker: &mut Checker, node: P<Node>) -> Option<P<Type>> {
    member_source_type(checker, node, &mut Question::default())
}

fn member_source_type(
    checker: &mut Checker,
    node: P<Node>,
    question: &mut Question,
) -> Option<P<Type>> {
    let pattern = node.parent()?;
    let object = pattern_source(checker, pattern, question)?;
    match binding_source(node) {
        // Literal reads still need the declared member at the rest binding's name or position.
        BindingSource::Key(key) | BindingSource::ObjectRest(key) => {
            member_of(checker, object, Some(key.text()), None)
        }
        BindingSource::Position | BindingSource::ArrayRest => {
            let number = checker.number_type;
            let position = position_in(pattern, node);
            member_of(checker, object, Some(&position), Some(number))
        }
        BindingSource::Unknown => None,
    }
}

/// What a binding element reads, independently of the local name it binds.
pub enum BindingSource {
    Key(P<Node>),
    Position,
    Unknown,
    ObjectRest(P<Node>),
    ArrayRest,
}

pub fn binding_source(node: P<Node>) -> BindingSource {
    let binding = node.as_binding_element();
    let rest = binding.dot_dot_dot_token().is_some();
    if node
        .parent()
        .is_some_and(tsrs_ast::is_array_binding_pattern)
    {
        return if rest {
            BindingSource::ArrayRest
        } else {
            BindingSource::Position
        };
    }
    let key = binding
        .property_name()
        .or_else(|| node.name())
        .filter(|key| matches!(key.kind(), Kind::Identifier | Kind::StringLiteral));
    match key {
        Some(key) if rest => BindingSource::ObjectRest(key),
        Some(key) => BindingSource::Key(key),
        None => BindingSource::Unknown,
    }
}

/// The expression that gives the pattern its value, when one supplies it directly.
/// A default on a parameter or nested binding is only one possible source.
pub fn binding_receiver(node: P<Node>) -> Option<P<Node>> {
    node.parent()?
        .parent()
        .filter(|owner| tsrs_ast::is_variable_declaration(*owner))
        .and_then(|declaration| declaration.initializer())
}

/// The position of the element `node` in the array pattern `pattern`.
pub(super) fn position_in(pattern: P<Node>, node: P<Node>) -> String {
    let mut position = 0;
    let mut found = 0;
    pattern.for_each_child(&mut |child| {
        if child == node {
            found = position;
        }
        position += 1;
        false
    });
    found.to_string()
}

/// The element type of the array `ty`, `null` and `undefined` aside.
pub(super) fn element_type(checker: &mut Checker, ty: P<Type>) -> Option<P<Type>> {
    let ty = checker.get_non_nullable_type(ty);
    let number = checker.number_type;
    checker.get_index_type_of_type(ty, number)
}

/// The members of a union, or the type itself.
pub fn members(ty: &P<Type>) -> &[P<Type>] {
    if ty.flags().intersects(TypeFlags::Union) {
        ty.types()
    } else {
        std::slice::from_ref(ty)
    }
}
