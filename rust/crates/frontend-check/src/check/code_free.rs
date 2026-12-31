//! Whether evaluating an expression can run code of the project: the question a rewrite asks
//! before it moves an evaluation across a read of something that code could change.
//!
//! Why the project's member names and not the declarations of the member read: a property
//! declaration or an interface member may be served by a getter of a subclass, an implementing
//! class or a structurally matching object, which the checker's symbol does not name.
use super::*;
use std::collections::HashSet;

/// The members of the project through which a read or an operator can run code.
#[derive(Default)]
pub struct ProjectCode {
    getters: HashSet<String>,
    /// A getter with a computed name, which may serve any property.
    computed_getter: bool,
    conversions: bool,
}

impl ProjectCode {
    pub fn collect(nodes: &[P<Node>]) -> Self {
        let mut code = Self::default();
        code.add(nodes);
        code
    }

    /// Adds the members of another part of the project, such as one of its files.
    pub(super) fn add(&mut self, nodes: &[P<Node>]) {
        self.conversions |= called_body::declares_conversion_member(nodes);
        for node in nodes {
            if node.kind() != Kind::GetAccessor {
                continue;
            }
            match node.name() {
                Some(name) if name.kind() != Kind::ComputedPropertyName => {
                    self.getters.insert(name.text().to_string());
                }
                _ => self.computed_getter = true,
            }
        }
    }

    fn getter_may_serve(&self, name: &str) -> bool {
        self.computed_getter || self.getters.contains(name)
    }

    fn declares_getter(&self) -> bool {
        self.computed_getter || !self.getters.is_empty()
    }

    /// An expression whose evaluation runs no project code and writes nothing. A form not named
    /// here may do either.
    pub fn runs_none(
        &self,
        checker: &mut Checker,
        node: P<Node>,
        array_targets: arrays::Targets,
        library: &host_registry::LibraryDeclarations,
    ) -> bool {
        match node.kind() {
            Kind::NumericLiteral
            | Kind::BigIntLiteral
            | Kind::StringLiteral
            | Kind::NoSubstitutionTemplateLiteral
            | Kind::RegularExpressionLiteral
            | Kind::TrueKeyword
            | Kind::FalseKeyword
            | Kind::NullKeyword
            | Kind::ThisKeyword
            | Kind::Identifier
            | Kind::ArrowFunction
            | Kind::FunctionExpression => true,
            Kind::ParenthesizedExpression
            | Kind::AsExpression
            | Kind::TypeAssertionExpression
            | Kind::SatisfiesExpression
            | Kind::TypeOfExpression
            | Kind::VoidExpression => node
                .expression()
                .is_some_and(|inner| self.runs_none(checker, inner, array_targets, library)),
            Kind::PrefixUnaryExpression => {
                let unary = node.as_prefix_unary_expression();
                let operator = unary.operator();
                let operand = unary.operand();
                !matches!(operator, Kind::PlusPlusToken | Kind::MinusMinusToken)
                    && (operator == Kind::ExclamationToken || self.converts_none(checker, operand))
                    && self.runs_none(checker, operand, array_targets, library)
            }
            Kind::BinaryExpression => {
                let binary = node.as_binary_expression();
                let operator = binary.operator_token().kind();
                let keeps_operands = matches!(
                    operator,
                    Kind::EqualsEqualsEqualsToken
                        | Kind::ExclamationEqualsEqualsToken
                        | Kind::AmpersandAmpersandToken
                        | Kind::BarBarToken
                        | Kind::QuestionQuestionToken
                );
                // Loose equality with `null` or `undefined` converts neither operand.
                let tests_absence =
                    matches!(
                        operator,
                        Kind::EqualsEqualsToken | Kind::ExclamationEqualsToken
                    ) && (super::held_literal::written_nullish(checker, binary.left())
                        || super::held_literal::written_nullish(checker, binary.right()));
                !matches!(
                    operator,
                    Kind::CommaToken | Kind::InstanceOfKeyword | Kind::InKeyword
                ) && !tsrs_ast::is_assignment_operator(operator)
                    && (keeps_operands
                        || tests_absence
                        || (self.converts_none(checker, binary.left())
                            && self.converts_none(checker, binary.right())))
                    && self.runs_none(checker, binary.left(), array_targets, library)
                    && self.runs_none(checker, binary.right(), array_targets, library)
            }
            Kind::ConditionalExpression
            | Kind::ArrayLiteralExpression
            | Kind::ObjectLiteralExpression
            | Kind::PropertyAssignment
            | Kind::ShorthandPropertyAssignment
            | Kind::TemplateExpression
            | Kind::TemplateSpan => {
                if node.kind() == Kind::TemplateSpan
                    && node
                        .expression()
                        .is_none_or(|value| !self.converts_none(checker, value))
                {
                    return false;
                }
                let mut none = true;
                node.for_each_child(&mut |child| {
                    // The name, punctuation and text of these forms evaluate nothing.
                    let evaluated = !matches!(
                        child.kind(),
                        Kind::QuestionToken
                            | Kind::ColonToken
                            | Kind::TemplateHead
                            | Kind::TemplateMiddle
                            | Kind::TemplateTail
                            | Kind::OmittedExpression
                    ) && !(node.kind() == Kind::PropertyAssignment
                        && node.name() == Some(child)
                        && child.kind() != Kind::ComputedPropertyName);
                    none &= !evaluated || self.runs_none(checker, child, array_targets, library);
                    false
                });
                none
            }
            // Arrays and strings iterate without project code.
            Kind::SpreadElement => node.expression().is_some_and(|source| {
                declared_present(checker, source).is_some_and(|ty| {
                    ty.flags().intersects(TypeFlags::StringLike)
                        || arrays::element_leaf(checker, ty, array_targets).is_ok()
                }) && self.runs_none(checker, source, array_targets, library)
            }),
            // Copying properties reads them, which runs a getter.
            Kind::SpreadAssignment => {
                !self.declares_getter()
                    && node.expression().is_some_and(|source| {
                        self.runs_none(checker, source, array_targets, library)
                    })
            }
            Kind::ElementAccessExpression => {
                let member = node.as_element_access_expression();
                let receiver = member.expression();
                let key = member.argument_expression();
                // Why arrays and strings apart: no getter of the project can serve their keys.
                let indexed = declared_present(checker, receiver).is_some_and(|ty| {
                    ty.flags().intersects(TypeFlags::StringLike)
                        || arrays::element_leaf(checker, ty, array_targets).is_ok()
                });
                (indexed || !self.declares_getter())
                    && is_primitive(checker, key)
                    && self.runs_none(checker, receiver, array_targets, library)
                    && self.runs_none(checker, key, array_targets, library)
            }
            Kind::PropertyAccessExpression => {
                let member = node.as_property_access_expression();
                let receiver = member.expression();
                let Some(symbol) = checker.get_symbol_at_location_exported(member.name()) else {
                    return false;
                };
                let declarations = symbol.declarations();
                let length = library.declares_sequence_length(declarations)
                    && declared_present(checker, receiver).is_some_and(|ty| {
                        ty.flags().intersects(TypeFlags::StringLike)
                            || arrays::element_leaf(checker, ty, array_targets).is_ok()
                    });
                (length
                    || (!declarations.is_empty()
                        && !self.getter_may_serve(member.name().text())
                        && declarations.iter().all(|declaration| {
                            !matches!(declaration.kind(), Kind::GetAccessor | Kind::SetAccessor)
                        })))
                    && self.runs_none(checker, receiver, array_targets, library)
            }
            _ => false,
        }
    }

    /// Whether an operator that converts `operand` to a primitive runs no project code.
    fn converts_none(&self, checker: &mut Checker, operand: P<Node>) -> bool {
        !self.conversions || is_primitive(checker, operand)
    }
}

pub(super) fn is_primitive(checker: &mut Checker, node: P<Node>) -> bool {
    declared_types::declared_value(checker, node).is_some_and(primitive)
}

/// The declared type of `node` where it is read from, which throws where it is absent.
fn declared_present(checker: &mut Checker, node: P<Node>) -> Option<P<Type>> {
    declared_types::declared_value(checker, node).map(|ty| checker.get_non_nullable_type(ty))
}

fn primitive(ty: P<Type>) -> bool {
    let flags = ty.flags();
    if flags.intersects(
        TypeFlags::StringLike
            | TypeFlags::NumberLike
            | TypeFlags::BooleanLike
            | TypeFlags::BigIntLike
            | TypeFlags::Undefined
            | TypeFlags::Null,
    ) {
        return true;
    }
    if flags.intersects(TypeFlags::Union) {
        return ty.types().to_vec().into_iter().all(primitive);
    }
    // A branded primitive (`number & { brand }`) is a primitive at run time.
    flags.intersects(TypeFlags::Intersection) && ty.types().to_vec().into_iter().any(primitive)
}
