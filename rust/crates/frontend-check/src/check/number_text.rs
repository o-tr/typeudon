use super::registration::SymbolAt;
use super::*;
use crate::files::GlobalPosition as _;
use crate::wrappers;

/// The operands of a template span or of a string `+` with an authenticated Number carrier: the places
/// where the language converts a Number to text. A union of `number` with `null` or `undefined` is
/// recorded apart (`nullable_number_text_operands`), and an enum is not a Number as the checker
/// types it.
pub(super) fn collect(
    checker: &mut Checker,
    nodes: &[P<Node>],
    source: &str,
    records: &crate::check::records::Records,
    checked: &mut CheckedSource,
) {
    let mut operands = Vec::new();
    let mut keys = Vec::new();
    // The receivers of `value.toString()`: in Node an absent one throws, so they stay strict.
    let mut receivers: HashSet<P<Node>> = HashSet::default();
    let mut flags_of = Flags::default();
    for &node in nodes {
        match node.kind() {
            // A tag receives the values as they are, not their text.
            Kind::TemplateSpan => {
                let tagged = node
                    .parent()
                    .and_then(|template| template.parent())
                    .is_some_and(|parent| parent.kind() == Kind::TaggedTemplateExpression);
                if !tagged {
                    operands.push(node.as_template_span().expression());
                }
            }
            // `String(value)` is rewritten into a template with the argument as its substitution.
            // Why the callee is checked: the call is recorded by its start, which a call of a member
            // of `String(value)` shares, and its own arguments are not operands.
            Kind::CallExpression
                if node
                    .expression()
                    .is_some_and(|callee| callee.kind() == Kind::Identifier)
                    && crate::site::Site::of_tsrs_call(source, node)
                        .is_some_and(|site| checked.host_calls.string_calls.contains(&site)) =>
            {
                operands.extend(node.arguments().first().copied());
            }
            // `value.toString()` is rewritten into a template with the receiver as its
            // substitution.
            Kind::CallExpression
                if let Some(callee) = node
                    .expression()
                    .filter(|callee| callee.kind() == Kind::PropertyAccessExpression)
                    && let Some(site) = crate::site::Site::of_tsrs(
                        source,
                        callee.as_property_access_expression().name(),
                    )
                    && checked.host_calls.number_to_string_calls.contains(&site) =>
            {
                let receiver = callee.as_property_access_expression().expression();
                receivers.insert(receiver);
                operands.push(receiver);
            }
            Kind::BinaryExpression => {
                let binary = node.as_binary_expression();
                let operator = binary.operator_token().kind();
                if operator != Kind::PlusToken && operator != Kind::PlusEqualsToken {
                    continue;
                }
                let (left, right) = (binary.left(), binary.right());
                if flags_of.is_text(checker, left, checked, source) {
                    operands.push(right);
                }
                // `text += value` reads the left side only as the text it appends to; a
                // number on the left of `+=` cannot take a string on the right.
                if operator == Kind::PlusToken && flags_of.is_text(checker, right, checked, source)
                {
                    operands.push(left);
                }
            }
            Kind::ElementAccessExpression => {
                let key = node.as_element_access_expression().argument_expression();
                if key.kind() == Kind::Identifier {
                    keys.push(key);
                }
            }
            _ => {}
        }
    }
    for key in keys {
        let key_flags = flags_of.get(checker, key, checked, source);
        // A key's Number operand contract is narrower than text conversion:
        // the exact Number-backed text carrier does not authorize indexing.
        if number_operand_carrier(checker, key, key_flags, records).is_some_and(|kind| {
            crate::hir::ValueType::plain(kind)
                .number_operand()
                .is_some()
        }) && let Some(start) = key.global_pos()
            && let Some(end) = key.global_end()
        {
            checked.number_element_keys.insert(InstanceSpan::authored(
                tsrs_scanner::skip_trivia(source, start),
                end,
            ));
        }
    }
    // `Number(text)` and `+text` of a string go through the parser of the printer source.
    for &node in nodes {
        let operand = match node.kind() {
            Kind::CallExpression => {
                let Some(site) = crate::site::Site::of_tsrs_call(source, node) else {
                    continue;
                };
                if !checked.host_calls.number_calls.contains(&site) {
                    continue;
                }
                node.arguments().first().copied()
            }
            Kind::PrefixUnaryExpression
                if node.as_prefix_unary_expression().operator() == Kind::PlusToken =>
            {
                Some(node.as_prefix_unary_expression().operand())
            }
            _ => None,
        };
        let Some(operand) = operand else {
            continue;
        };
        if !checker
            .get_type_at_location(operand)
            .flags()
            .intersects(TypeFlags::StringLike)
        {
            continue;
        }
        if node.kind() == Kind::CallExpression {
            if let Some(site) = crate::site::Site::of_tsrs_call(source, node) {
                checked.host_calls.number_of_string_calls.insert(site);
            }
        } else if let Some(site) = crate::site::Site::of_tsrs_unary(source, node) {
            checked.host_calls.string_plus_operators.insert(site);
        }
    }
    for mut operand in operands {
        let strict = receivers.contains(&operand);
        // The lowering wraps the innermost expression, which is where its own span starts.
        operand = wrappers::skip_outer_expressions(operand, wrappers::PARENTHESES);
        let mut flags = flags_of.get(checker, operand, checked, source);
        if strict {
            let ty = checker.type_at(operand);
            let present = checker.get_non_nullable_type(ty);
            let members = declared_types::members(&present);
            if members
                .iter()
                .all(|member| member.flags().intersects(TypeFlags::BigIntLike))
                && let (Some(start), Some(end)) = (operand.global_pos(), operand.global_end())
            {
                // Why not in an optional chain: that call is not rewritten into a template, so
                // nothing spells an absent receiver and the `bigint` is converted as it is.
                if !operand.parent().is_some_and(|access| {
                    access
                        .flags()
                        .intersects(tsrs_ast::NodeFlags::OptionalChain)
                }) {
                    checked.bigint_text_receivers.insert(InstanceSpan::authored(
                        tsrs_scanner::skip_trivia(source, start),
                        end,
                    ));
                }
                continue;
            }
        }
        // A property read that an earlier assignment narrowed to `number` is still a read of
        // nullable storage, which the number printer, whose parameter is not nullable, cannot be
        // given. The nullable helper takes it and finds the number again in TypeScript, so such a
        // read is classified by the declared type of the property.
        let mut declared = None;
        if is_number_operand(checker, operand, flags, records)
            && operand.kind() == Kind::PropertyAccessExpression
            && let Some(symbol) = super::called_body::declared_symbol(checker, operand)
        {
            let ty = crate::check::element_types::symbol_type(checker, symbol);
            if ty.flags() == TypeFlags::Union && nullability::may_be_absent(ty) {
                flags = TypeFlags::Union;
                declared = Some(ty);
            }
        }
        if flags.intersects(TypeFlags::Union) {
            // `number` with `null` and/or `undefined`: the present case has no printer site of its
            // own, so the helper that narrows it in TypeScript prints it.
            let ty = declared.unwrap_or_else(|| value_type(checker, operand));
            let members: Vec<_> = ty.types().to_vec();
            if members.iter().any(|m| is_number_type(*m, records))
                && let Some(start) = operand.global_pos()
                && let Some(end) = operand.global_end()
            {
                let span = InstanceSpan::authored(tsrs_scanner::skip_trivia(source, start), end);
                // A numeric enum is a union of its members, and none of them is absent: that is
                // a plain number, which the printer takes directly. `void` is `undefined` at run
                // time, so it is absent as much as `undefined` is.
                if !members
                    .iter()
                    .all(|m| is_number_type(*m, records) || nullability::is_absent(*m))
                {
                    checked.mixed_number_text_operands.insert(span);
                } else if members.iter().any(|m| nullability::is_absent(*m)) {
                    // Why not the nullable spelling for a receiver: Node throws on an absent one.
                    if strict {
                        checked.strict_number_text_operands.insert(span);
                    } else {
                        checked.nullable_number_text_operands.insert(span);
                    }
                } else {
                    checked.number_text_operands.insert(span);
                }
            }
            continue;
        }
        let pending = !strict && flags.intersects(TypeFlags::Any);
        if (pending || is_number_operand(checker, operand, flags, records))
            && let Some(start) = operand.global_pos()
            && let Some(end) = operand.global_end()
        {
            // The span, not the start: `a / b` begins where its operand `a` does.
            let span = InstanceSpan::authored(tsrs_scanner::skip_trivia(source, start), end);
            if pending {
                checked.pending_number_text_operands.insert(span);
            } else if strict {
                checked.strict_number_text_operands.insert(span);
            } else {
                checked.number_text_operands.insert(span);
            }
        }
    }
}

/// A `number`, a number literal, or a member of a numeric enum (which is a number at run time).
fn is_number(flags: TypeFlags) -> bool {
    flags == TypeFlags::Number
        || flags == TypeFlags::NumberLiteral
        || flags == (TypeFlags::EnumLiteral | TypeFlags::NumberLiteral)
}

/// The carrier of a Number value, including authenticated native carriers
/// that widen exactly to Double. The same kind authority is used by lowering;
/// an intersection's syntax flags alone do not establish its brand.
fn number_carrier(
    ty: P<Type>,
    records: &crate::check::records::Records,
) -> Option<crate::hir::ScalarKind> {
    if is_number(ty.flags()) {
        Some(crate::hir::ScalarKind::Number)
    } else {
        records
            .branded_scalar(ty)
            .filter(|kind| kind.is_number_backed())
    }
}

fn is_number_type(ty: P<Type>, records: &crate::check::records::Records) -> bool {
    number_carrier(ty, records).is_some()
}

fn number_operand_carrier(
    checker: &mut Checker,
    node: P<Node>,
    flags: TypeFlags,
    records: &crate::check::records::Records,
) -> Option<crate::hir::ScalarKind> {
    if is_number(flags) {
        Some(crate::hir::ScalarKind::Number)
    } else if flags.intersects(TypeFlags::Intersection) {
        number_carrier(value_type(checker, node), records)
    } else {
        None
    }
}

fn is_number_operand(
    checker: &mut Checker,
    node: P<Node>,
    flags: TypeFlags,
    records: &crate::check::records::Records,
) -> bool {
    number_operand_carrier(checker, node, flags, records).is_some()
}

/// The type flags of an expression, remembered per node. Why not ask the checker for each
/// operand: the type of a sum is computed from its operands, so asking for every link of a long
/// left-nested chain `a + a + a + ...` repeats the work of the links below it and takes quadratic
/// time. A sum of two numbers is a number and a sum with a string is a string; any other
/// combination (a bigint, `any`, a union) is left to the checker.
#[derive(Default)]
struct Flags {
    known: HashMap<P<Node>, TypeFlags>,
}

impl Flags {
    fn get(
        &mut self,
        checker: &mut Checker,
        node: P<Node>,
        checked: &CheckedSource,
        source: &str,
    ) -> TypeFlags {
        if let Some(&flags) = self.known.get(&node) {
            return flags;
        }
        let flags = self.compute(checker, node, checked, source);
        self.known.insert(node, flags);
        flags
    }

    /// Whether the value of `node` is always a string: a string type, or a union of them such as
    /// the type `"a" | "b"` of `flag ? "a" : "b"`.
    fn is_text(
        &mut self,
        checker: &mut Checker,
        node: P<Node>,
        checked: &CheckedSource,
        source: &str,
    ) -> bool {
        if node.kind() == Kind::Identifier
            && checker
                .get_symbol_at_location_exported(node)
                .and_then(|symbol| tuple_rows::declared_primitive(checker, symbol))
                .is_some_and(|declared| !declared.intersects(TypeFlags::StringLike))
        {
            return false;
        }
        let flags = self.get(checker, node, checked, source);
        flags.intersects(TypeFlags::StringLike)
            || (flags.intersects(TypeFlags::Union)
                && value_type(checker, node)
                    .types()
                    .iter()
                    .all(|member| member.flags().intersects(TypeFlags::StringLike)))
    }

    fn compute(
        &mut self,
        checker: &mut Checker,
        node: P<Node>,
        checked: &CheckedSource,
        source: &str,
    ) -> TypeFlags {
        if node.kind() == Kind::PropertyAccessExpression
            && let Some(site) =
                crate::site::Site::of_tsrs(source, node.as_property_access_expression().name())
            && let Some(holder) = checked.regexp_match_reads.get(&site)
            && let Some((_, false)) = checked.regexp_match_holders[holder].records()
        {
            match checked.regexp_metadata_reads.get(&site) {
                Some(crate::check::RegexpMetadataMember::Input) => return TypeFlags::String,
                Some(crate::check::RegexpMetadataMember::Index) => return TypeFlags::Number,
                _ => {}
            }
        }
        if node.kind() == Kind::BinaryExpression
            && node.as_binary_expression().operator_token().kind() == Kind::PlusToken
        {
            let binary = node.as_binary_expression();
            if self.is_text(checker, binary.left(), checked, source)
                || self.is_text(checker, binary.right(), checked, source)
            {
                return TypeFlags::String;
            }
            let left = self.get(checker, binary.left(), checked, source);
            let right = self.get(checker, binary.right(), checked, source);
            let number =
                |flags: TypeFlags| flags == TypeFlags::Number || flags == TypeFlags::NumberLiteral;
            if number(left) && number(right) {
                return TypeFlags::Number;
            }
        }
        value_type(checker, node).flags()
    }
}

/// The type of the value of `node`: that of `arguments[i]` in a generator is what the parameters
/// hold, which the default library leaves `any`, and so is what a `??` of it hands on.
pub(super) fn value_type(checker: &mut Checker, node: P<Node>) -> P<Type> {
    if let Some(ty) = generator_argument_type(checker, node) {
        return ty;
    }
    let ty = crate::check::element_types::type_at(checker, node);
    if !ty.flags().intersects(TypeFlags::Any) || node.kind() != Kind::BinaryExpression {
        return ty;
    }
    let binary = node.as_binary_expression();
    if binary.operator_token().kind() != Kind::QuestionQuestionToken {
        return ty;
    }
    // What is under a wrapper is what there is at run time, whatever the wrapper claims.
    let [left, right] = [binary.left(), binary.right()].map(|operand| {
        let kinds = wrappers::ANY.union(wrappers::TYPED);
        value_type(checker, wrappers::skip_outer_expressions(operand, kinds))
    });
    let left = checker.get_non_nullable_type(left);
    checker.get_union_type_exported(&[left, right])
}

/// The type of `arguments[key]` in a generator, whose collecting function reads the parameter or
/// the element of the rest array (`tsnormalize/generator_collect.rs`).
pub(crate) fn generator_argument_type(checker: &mut Checker, node: P<Node>) -> Option<P<Type>> {
    if node.kind() != Kind::ElementAccessExpression {
        return None;
    }
    let access = node.as_element_access_expression();
    let object = access.expression();
    if object.kind() != Kind::Identifier
        || checker
            .get_symbol_at_location_exported(object)
            .is_none_or(|symbol| !checker.is_arguments_symbol(symbol))
    {
        return None;
    }
    let mut around = node.parent();
    while let Some(function) = around
        && !(tsrs_ast::is_function_like(Some(function)) && function.kind() != Kind::ArrowFunction)
    {
        around = function.parent();
    }
    let generator = around.filter(|one| crate::check::held_generators::is_generator(*one))?;
    let parameters: Vec<_> = generator
        .parameters()
        .iter()
        .copied()
        .filter(|parameter| !tsrs_ast::is_this_parameter(*parameter))
        .collect();
    let mut types = Vec::new();
    let mut absent = false;
    let at = access.argument_expression();
    // A fixed position of the list, where the key is a literal.
    let position = (at.kind() == Kind::NumericLiteral)
        .then(|| at.text().parse::<usize>().ok())
        .flatten();
    for (index, parameter) in parameters.iter().enumerate() {
        let declared = parameter.as_parameter_declaration();
        let rest = declared.dot_dot_dot_token().is_some();
        if position.is_some_and(|position| position != index && !(rest && position > index)) {
            continue;
        }
        let ty = checker.get_type_at_location(parameter.name()?);
        if rest {
            // A union or `any` names no element type: the read stays as the library types it.
            if !ty.object_flags().contains(ObjectFlags::Reference) {
                return None;
            }
            types.extend_from_slice(crate::type_arguments(checker, ty));
            absent = true;
        } else {
            types.push(ty);
            // Why a default too: `arguments` holds what the call passed, not what the default gave.
            absent |= declared.question_token().is_some() || declared.initializer().is_some();
        }
    }
    // Why `undefined` for every other key: it may be past the arguments of a call.
    if absent || position.is_none() || types.is_empty() {
        types.push(checker.get_undefined_type());
    }
    Some(checker.get_union_type_exported(&types))
}
