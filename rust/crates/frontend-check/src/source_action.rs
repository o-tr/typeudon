//! What a construct of the source does itself, apart from its operands, for the decisions that
//! are taken before the code is lowered: the source counterpart of `analysis::effects::action`.
//! Every variant of the source enums is named, so a construct nobody decided about does not
//! compile, rather than pass as harmless.
use crate::check::CheckedSource;
use crate::site::Site;
use oxc_ast::ast::{
    AssignmentExpression, AssignmentTarget, BindingPattern, CallExpression, ChainElement,
    Expression, SimpleAssignmentTarget, StaticMemberExpression, UnaryExpression,
};
use oxc_span::GetSpan;
use oxc_syntax::operator::{AssignmentOperator, UnaryOperator};

pub enum SourceAction<'e, 'a> {
    /// Reads, computes or builds a value: writes nothing and runs no code.
    Nothing,
    /// A test selects an operand without converting it or evaluating the other arm.
    Select,
    /// A read of a named member, which may run a getter.
    Read(&'e StaticMemberExpression<'a>),
    /// A construct that converts these operands to a primitive, which may run their methods.
    Convert(ConversionOperands<'e, 'a>),
    Call(&'e CallExpression<'a>),
    /// `new`, a tagged template, an import or a construct of which nothing is known.
    Construct,
    /// An assignment or update of a plain name, with the value `+=` and its like convert.
    WriteName(Option<&'e Expression<'a>>),
    /// An assignment, update or `delete` of a member or an element, which assigns no variable.
    Write,
    /// An assignment whose target may hold names, such as a destructuring pattern.
    WritePattern,
    /// An `await` or `yield`, across which other code runs.
    Suspend,
    /// An arrow function, whose body runs where it is called.
    Arrow,
    /// A function or class written here.
    Function,
}

/// The operands whose primitive conversion an action performs. The syntax
/// already owns these operands; observing an action does not allocate a copy.
pub enum ConversionOperands<'e, 'a> {
    One(&'e Expression<'a>),
    Two(&'e Expression<'a>, &'e Expression<'a>),
    Many(&'e [Expression<'a>]),
}

impl<'e, 'a> ConversionOperands<'e, 'a> {
    pub fn iter(&self) -> impl Iterator<Item = &'e Expression<'a>> {
        let (fixed, many) = match self {
            Self::One(operand) => ([Some(*operand), None], &[][..]),
            Self::Two(left, right) => ([Some(*left), Some(*right)], &[][..]),
            Self::Many(operands) => ([None, None], *operands),
        };
        fixed.into_iter().flatten().chain(many.iter())
    }
}

pub fn action<'e, 'a>(expression: &'e Expression<'a>) -> SourceAction<'e, 'a> {
    match expression {
        // Why nothing for an element or a property by key: a key that names a member is a named
        // member by now.
        Expression::ComputedMemberExpression(_)
        // Why nothing for a spread: it is lowered for arrays, strings and records only, whose
        // iteration and copy run no code of the program.
        | Expression::ArrayExpression(_)
        | Expression::ObjectExpression(_)
        | Expression::BooleanLiteral(_)
        | Expression::NullLiteral(_)
        | Expression::NumericLiteral(_)
        | Expression::BigIntLiteral(_)
        | Expression::RegExpLiteral(_)
        | Expression::StringLiteral(_)
        | Expression::Identifier(_)
        | Expression::Super(_)
        | Expression::ThisExpression(_)
        | Expression::ImportMeta(_)
        | Expression::NewTarget(_)
        | Expression::ChainExpression(_)
        | Expression::ParenthesizedExpression(_)
        | Expression::SequenceExpression(_)
        | Expression::PrivateInExpression(_)
        | Expression::TSAsExpression(_)
        | Expression::TSSatisfiesExpression(_)
        | Expression::TSTypeAssertion(_)
        | Expression::TSNonNullExpression(_)
        | Expression::TSInstantiationExpression(_) => SourceAction::Nothing,
        Expression::ConditionalExpression(_) | Expression::LogicalExpression(_) => SourceAction::Select,
        Expression::StaticMemberExpression(member) => SourceAction::Read(member),
        Expression::TemplateLiteral(template) => {
            SourceAction::Convert(ConversionOperands::Many(&template.expressions))
        }
        Expression::BinaryExpression(binary) => {
            SourceAction::Convert(ConversionOperands::Two(&binary.left, &binary.right))
        }
        Expression::UnaryExpression(unary) => unary_action(unary),
        Expression::CallExpression(call) => SourceAction::Call(call),
        // Private names are plain members by now, so one that arrives here is not known.
        Expression::PrivateFieldExpression(_)
        | Expression::NewExpression(_)
        | Expression::TaggedTemplateExpression(_)
        | Expression::ImportExpression(_)
        | Expression::JSXElement(_)
        | Expression::JSXFragment(_)
        | Expression::V8IntrinsicExpression(_) => SourceAction::Construct,
        Expression::AssignmentExpression(assignment) => assignment_action(assignment),
        Expression::UpdateExpression(update) => update_action(&update.argument),
        Expression::AwaitExpression(_) | Expression::YieldExpression(_) => SourceAction::Suspend,
        Expression::ArrowFunctionExpression(_) => SourceAction::Arrow,
        Expression::FunctionExpression(_) | Expression::ClassExpression(_) => {
            SourceAction::Function
        }
    }
}

/// The action of a link of an optional chain, which is no `Expression` of its own.
pub fn chain_action<'e, 'a>(element: &'e ChainElement<'a>) -> SourceAction<'e, 'a> {
    match element {
        ChainElement::CallExpression(call) => SourceAction::Call(call),
        ChainElement::StaticMemberExpression(member) => SourceAction::Read(member),
        ChainElement::ComputedMemberExpression(_) | ChainElement::TSNonNullExpression(_) => {
            SourceAction::Nothing
        }
        ChainElement::PrivateFieldExpression(_) => SourceAction::Construct,
    }
}

/// The action of the pattern of a declaration or parameter, apart from its defaults.
pub fn pattern_action<'e, 'a>(pattern: &BindingPattern<'a>) -> SourceAction<'e, 'a> {
    match pattern {
        // It reads members, which may run getters; `{}` reads none.
        BindingPattern::ObjectPattern(object)
            if !object.properties.is_empty() || object.rest.is_some() =>
        {
            SourceAction::Construct
        }
        // An array pattern is lowered for arrays only.
        BindingPattern::ObjectPattern(_)
        | BindingPattern::ArrayPattern(_)
        | BindingPattern::BindingIdentifier(_)
        | BindingPattern::AssignmentPattern(_) => SourceAction::Nothing,
    }
}

/// The write a `for...of` or `for...in` makes where its head declares nothing.
pub fn loop_target_action<'e, 'a>(target: &AssignmentTarget<'a>) -> SourceAction<'e, 'a> {
    match target {
        AssignmentTarget::AssignmentTargetIdentifier(_) => SourceAction::WriteName(None),
        AssignmentTarget::ComputedMemberExpression(_)
        | AssignmentTarget::StaticMemberExpression(_)
        | AssignmentTarget::PrivateFieldExpression(_) => SourceAction::Write,
        AssignmentTarget::TSAsExpression(_)
        | AssignmentTarget::TSSatisfiesExpression(_)
        | AssignmentTarget::TSNonNullExpression(_)
        | AssignmentTarget::TSTypeAssertion(_)
        | AssignmentTarget::ArrayAssignmentTarget(_)
        | AssignmentTarget::ObjectAssignmentTarget(_) => SourceAction::WritePattern,
    }
}

fn unary_action<'e, 'a>(unary: &'e UnaryExpression<'a>) -> SourceAction<'e, 'a> {
    match unary.operator {
        UnaryOperator::Delete => SourceAction::Write,
        UnaryOperator::UnaryPlus | UnaryOperator::UnaryNegation | UnaryOperator::BitwiseNot => {
            SourceAction::Convert(ConversionOperands::One(&unary.argument))
        }
        UnaryOperator::LogicalNot | UnaryOperator::Typeof | UnaryOperator::Void => {
            SourceAction::Nothing
        }
    }
}

fn assignment_action<'e, 'a>(assignment: &'e AssignmentExpression<'a>) -> SourceAction<'e, 'a> {
    match loop_target_action(&assignment.left) {
        // `s += value` converts the value as `s + value` does.
        SourceAction::WriteName(_) => SourceAction::WriteName(
            (assignment.operator != AssignmentOperator::Assign).then_some(&assignment.right),
        ),
        other => other,
    }
}

fn update_action<'e, 'a>(target: &SimpleAssignmentTarget<'a>) -> SourceAction<'e, 'a> {
    match target {
        SimpleAssignmentTarget::AssignmentTargetIdentifier(_) => SourceAction::WriteName(None),
        SimpleAssignmentTarget::ComputedMemberExpression(_)
        | SimpleAssignmentTarget::StaticMemberExpression(_)
        | SimpleAssignmentTarget::PrivateFieldExpression(_) => SourceAction::Write,
        SimpleAssignmentTarget::TSAsExpression(_)
        | SimpleAssignmentTarget::TSSatisfiesExpression(_)
        | SimpleAssignmentTarget::TSNonNullExpression(_)
        | SimpleAssignmentTarget::TSTypeAssertion(_) => SourceAction::WritePattern,
    }
}

/// Only a registered constant or an authenticated getter with an explicit
/// effect contract can certify a named read. The caller walks its receiver.
pub fn read_preserves_dictionaries(
    checked: &CheckedSource,
    member: &StaticMemberExpression<'_>,
) -> bool {
    let site = Site::of_oxc(member);
    !member.optional
        && (checked.erased.enum_values.contains_key(&site)
            || checked.erased.enum_strings.contains_key(&site)
            || checked
                .host_calls
                .native_members
                .get(&site)
                .copied()
                .and_then(typeudon_externs::KnownNativeGetter::of)
                .is_some_and(|getter| {
                    let effect = typeudon_externs::effect(getter.known().signature());
                    effect.cannot_run_project_code() && effect.leaves_dictionaries
                }))
}

/// Whether converting `operand` to text calls a checked project conversion method.
pub fn runs_primitive_conversion(checked: &CheckedSource, operand: &Expression<'_>) -> bool {
    let span = operand.span();
    checked
        .project_calls
        .template_text_methods
        .contains_key(&Site::of_oxc_expr(operand))
        || crate::site::InstanceSpan::from_oxc(span)
            .is_some_and(|site| checked.view_facts.text_view_calls.contains_key(&site))
}
