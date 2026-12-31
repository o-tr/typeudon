use super::held_literal::held_literal;
use super::variants::TagLiteral;
use super::*;
use crate::hir::ShapeId;
use crate::site::Site;

/// Where the tested view is read in a test the class of a view decides.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Operand {
    /// `'key' in view`.
    InRight,
    /// `view.property === literal`, the property on the left.
    MemberLeft,
    /// `literal === view.property`, the property on the right.
    MemberRight,
}

/// The classes of a view for which a test is true, and where the view is read in it.
#[derive(Clone, Debug)]
pub struct ViewTest {
    pub shapes: Vec<ShapeId>,
    pub operand: Operand,
    /// `!==` and `!=`: the test is true for the classes that are not in `shapes`.
    pub negate: bool,
    /// The test names the arm of a literal of its discriminator, which any layout that holds the
    /// literal may have, and not the layouts that have the property.
    pub arms: bool,
    /// The test is true for one shape of a grouped-tag view only when its stored tag is also this
    /// string: the field of that shape holding the tag, and the literal.
    pub stored: Option<(u32, String)>,
    /// The view and the key of `'key' in view`, for a class written after the check.
    pub asked: Option<(crate::hir::ViewId, String)>,
    /// The classes whose answer rests on the keys their layout gives their instances.
    pub by_keys: Vec<super::class_keys::ListedClass>,
}

enum Literal {
    String(String),
    Number(f64),
    Boolean(bool),
}

fn literal(checker: &mut Checker, node: P<Node>) -> Option<Literal> {
    match held_literal(checker, node)? {
        TagLiteral::String(units) => String::from_utf16(&units).ok().map(Literal::String),
        TagLiteral::Number(bits) => Some(Literal::Number(f64::from_bits(bits))),
        TagLiteral::Boolean(flag) => Some(Literal::Boolean(flag)),
    }
}

/// Whether the declared type of a property, which writes cannot leave, is `wanted` for every
/// value of it: `Some(true)` when it is that literal, `Some(false)` when it is other literals, and
/// `None` when the type does not decide the comparison.
fn decides(ty: P<Type>, wanted: &Literal) -> Option<bool> {
    let members: Vec<P<Type>> = if ty.flags() == TypeFlags::Union {
        ty.types().to_vec()
    } else {
        vec![ty]
    };
    let mut matches = false;
    for member in &members {
        // A type that is no literal has no literal data to read.
        if !member.flags().intersects(
            TypeFlags::StringLiteral | TypeFlags::NumberLiteral | TypeFlags::BooleanLiteral,
        ) {
            return None;
        }
        let value = member.as_literal_type().value();
        let same = match (value, wanted) {
            (Some(LiteralValue::String(text)), Literal::String(wanted)) => text == wanted,
            (Some(LiteralValue::Number(number)), Literal::Number(wanted)) => number.0 == *wanted,
            (Some(LiteralValue::Boolean(flag)), Literal::Boolean(wanted)) => flag == *wanted,
            (Some(_), _) => false,
            (None, _) => return None,
        };
        matches |= same;
    }
    // A union of literals is one value among several: it cannot prove the other classes' value.
    (members.len() == 1 || !matches).then_some(matches)
}

pub(super) fn check_node(
    checker: &mut Checker,
    node: P<Node>,
    records: &records::Records,
    source: &str,
    listings: &super::class_keys::KeyListings,
    checked: &mut CheckedSource,
) {
    if node.kind() != Kind::BinaryExpression {
        return;
    }
    let binary = node.as_binary_expression();
    let (view_node, operand, negate, test): (P<Node>, Operand, bool, Test) =
        match binary.operator_token().kind() {
            Kind::InKeyword if binary.right().kind() == Kind::Identifier => {
                let Some(key) = super::literal_keys::constant_key(checker, binary.left()) else {
                    return;
                };
                (binary.right(), Operand::InRight, false, Test::Key(key))
            }
            // Why not `==` and `!=`: they coerce, so a string tag and a number literal can be equal.
            kind @ (Kind::EqualsEqualsEqualsToken | Kind::ExclamationEqualsEqualsToken) => {
                let negate = kind == Kind::ExclamationEqualsEqualsToken;
                let (member, value, operand) =
                    if binary.left().kind() == Kind::PropertyAccessExpression {
                        (binary.left(), binary.right(), Operand::MemberLeft)
                    } else {
                        (binary.right(), binary.left(), Operand::MemberRight)
                    };
                if member.kind() != Kind::PropertyAccessExpression {
                    return;
                }
                let access = member.as_property_access_expression();
                let (Some(wanted), true) = (
                    literal(checker, value),
                    super::variants::stable_chain(checker, access.expression())
                        && access.question_dot_token().is_none(),
                ) else {
                    return;
                };
                (
                    access.expression(),
                    operand,
                    negate,
                    Test::Property(access.name().text().to_owned(), wanted),
                )
            }
            _ => return,
        };
    // Why the declared type: the value may be of any class the place holds by now. TypeScript
    // admits the test only where the value is present.
    let Some(ty) = declared_types::declared_value(checker, view_node) else {
        return;
    };
    let ty = checker.get_non_nullable_type(ty);
    // Why the type without absence: the backend refuses the test where the view may be absent.
    let exact = match records.view_type(ty) {
        Some(ValueType {
            payload: Some(PayloadKind::View(view)),
            null: false,
            undefined: false,
            ..
        }) => {
            let Some(implementations) = checked.view_facts.views.get(&view) else {
                return;
            };
            Some((view, implementations))
        }
        None => None,
        Some(_) => return,
    };
    if let Test::Property(name, Literal::String(wanted)) = &test {
        let grouped = exact.and_then(|(view, _)| {
            records
                .local_stored_views
                .iter()
                .find(|plan| plan.id == view)
        });
        if let Some(grouped) = grouped {
            if *name == grouped.tag {
                grouped_tag_test(
                    checker, node, source, checked, grouped, wanted, operand, negate,
                );
            }
            return;
        }
    }
    let Some((view, implementations)) = exact else {
        return;
    };
    // Why only a variable for the rest: a class is asked through its own property.
    if view_node.kind() != Kind::Identifier {
        return;
    }
    let mut shapes = Vec::new();
    let mut by_keys = Vec::new();
    let mut listed: Vec<ShapeId> = implementations.implementations.keys().copied().collect();
    listed.sort();
    for shape in listed {
        let Some(class) = records.class_type(shape) else {
            // Why only a key: a record has no class to read a property of, and the arms told
            // apart by a literal property are tested through their tag.
            let Test::Key(key) = &test else {
                return;
            };
            match record_holds(records, shape, key) {
                Some(true) => shapes.push(shape),
                Some(false) => {}
                None => return,
            }
            continue;
        };
        let holds = match &test {
            // Why the class's layout and not its type: an instance held wider may lose a key,
            // which the lowering refuses (`ViewTest::by_keys`).
            Test::Key(key) => listings.declared(class, shape).map(|listed| {
                let keys = &listed.keys;
                let holds = in_operator::OBJECT_PROTOTYPE.contains(&key.as_str())
                    || keys.own.iter().chain(&keys.prototype).any(|own| own == key);
                by_keys.push(listed);
                holds
            }),
            Test::Property(name, wanted) => checker
                .get_property_of_type_exported(class, name)
                .filter(|symbol| {
                    // Why only a readonly data field: a getter would no longer run and a mutable
                    // field may change value while the object keeps its class.
                    symbol.declarations().iter().all(|declaration| {
                        declaration.kind() == Kind::PropertyDeclaration
                            && declaration
                                .modifier_flags()
                                .contains(ModifierFlags::Readonly)
                    })
                })
                .and_then(|symbol| {
                    let declared = crate::check::element_types::symbol_type(checker, symbol);
                    decides(declared, wanted)
                }),
        };
        match holds {
            Some(true) => shapes.push(shape),
            Some(false) => {}
            None => return,
        }
    }
    if let Some(site) = Site::of_tsrs_expr(source, node) {
        checked.view_facts.view_tests.insert(
            site,
            ViewTest {
                shapes,
                operand,
                negate,
                arms: false,
                stored: None,
                by_keys,
                asked: match test {
                    Test::Key(key) => Some((view, key)),
                    Test::Property(..) => None,
                },
            },
        );
    }
}

/// `view.tag === "literal"` on a grouped-tag view: the arm whose declared domain holds the
/// literal decides it. An arm with that literal alone is told by its layout; an arm with several
/// is told by its layout and then by the stored string.
#[allow(clippy::too_many_arguments)]
fn grouped_tag_test(
    checker: &mut Checker,
    node: P<Node>,
    source: &str,
    checked: &mut CheckedSource,
    grouped: &records::ClosedLocalStoredView,
    wanted: &str,
    operand: Operand,
    negate: bool,
) {
    let Some(tag) =
        variants::StringTagDomains::strings(checker, grouped.present.types(), grouped.tag.clone())
    else {
        return;
    };
    let value: Vec<_> = wanted.encode_utf16().collect();
    let Some((arm, needs_field)) = tag.unique_owner(&value) else {
        return;
    };
    let Some(layout) = grouped.arms.get(arm) else {
        return;
    };
    let stored = needs_field.then(|| (layout.field, wanted.to_owned()));
    if let Some(site) = Site::of_tsrs_expr(source, node) {
        checked.view_facts.view_tests.insert(
            site,
            ViewTest {
                shapes: vec![layout.shape],
                operand,
                negate,
                arms: false,
                stored,
                asked: None,
                by_keys: Vec::new(),
            },
        );
    }
}

enum Test {
    Key(String),
    Property(String, Literal),
}

/// Whether `key` is `in` every object of the record layout `shape`. Why `None` for an optional
/// property: it is absent from some objects of the layout and present, even as `undefined`, in
/// others, which the layout alone does not tell. Why `None` for a widened layout: a record of
/// another type that has more properties may share it.
fn record_holds(records: &records::Records, shape: ShapeId, key: &str) -> Option<bool> {
    if records.widened.contains(&shape) {
        return None;
    }
    let record = records.shapes.get(&shape)?;
    match record.fields.iter().find(|field| field.name == key) {
        Some(field) => (!field.optional).then_some(true),
        None => Some(in_operator::OBJECT_PROTOTYPE.contains(&key)),
    }
}
