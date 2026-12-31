//! Which expressions only ever give ASCII text: a second answer asked of the same origins as the
//! value sets, for strings that no finite set holds, such as a concatenation in a loop. A node is
//! taken to be ASCII until one of its origins is not, so a cycle of stores is ASCII when nothing
//! else enters it: a string comes into being only at a literal or an operation listed here.
use super::*;

/// The expressions of `program` whose value, and whose conversion to text, is ASCII.
pub fn ascii_strings<'p>(program: &'p Program, sources: &dyn ValueSources<'p>) -> HashSet<ExprId> {
    let writes = collect(program, true);
    let mut nodes = origins(program, &writes, true);
    stored_origins(program, &writes, sources, &mut nodes);

    let mut dependents: HashMap<Node, Vec<Node>> = HashMap::default();
    for (&node, origins) in &nodes {
        let mut record = |read: Node| {
            dependents.entry(read).or_default().push(node);
            true
        };
        for value in origins.expressions() {
            ascii(value, &mut record);
        }
        for &source in &origins.from {
            record(source);
        }
    }
    let mut known: HashSet<Node> = nodes.keys().copied().collect();
    let mut pending: Vec<Node> = nodes.keys().copied().collect();
    while let Some(node) = pending.pop() {
        if !known.contains(&node) {
            continue;
        }
        let origins = &nodes[&node];
        let kept = origins.literals.iter().all(ascii_literal)
            && origins.from.iter().all(|source| known.contains(source))
            && origins
                .expressions()
                .all(|value| ascii(value, &mut |read| known.contains(&read)));
        if !kept {
            known.remove(&node);
            pending.extend(dependents.get(&node).into_iter().flatten().copied());
        }
    }

    struct Collect<'k> {
        known: &'k HashSet<Node>,
        found: HashSet<ExprId>,
    }
    impl visit::Visit for Collect<'_> {
        fn expr(&mut self, expression: &Expr) {
            if ascii(expression, &mut |read| self.known.contains(&read)) {
                self.found.insert(expression.id);
            }
            visit::walk_expr(self, expression);
        }
    }
    let mut collect = Collect {
        known: &known,
        found: HashSet::default(),
    };
    visit::program(&mut collect, program);
    collect.found
}

fn ascii_literal(literal: &Literal) -> bool {
    match literal {
        Literal::String(text) => text.is_ascii(),
        Literal::LoneSurrogateString(_) => false,
        Literal::Number(_)
        | Literal::Boolean(_)
        | Literal::Null
        | Literal::Undefined
        | Literal::Int32(_)
        | Literal::Byte(_)
        | Literal::UInt32(_)
        | Literal::Int64(_)
        | Literal::UInt64(_)
        | Literal::BigInt(_)
        | Literal::Unset(_) => true,
    }
}

/// Whether `expression` is ASCII where `node` answers it for the places it reads. Every operand
/// is asked while the answers are true, which is how the places it depends on are found.
fn ascii(expression: &Expr, node: &mut dyn FnMut(Node) -> bool) -> bool {
    match &expression.kind {
        ExprKind::Literal(literal) => ascii_literal(literal),
        // The text of a Number is made of digits, signs, `.`, `e`, `NaN` and `Infinity`.
        ExprKind::NumberText { .. } => true,
        ExprKind::Local(binding) => node(Node::Binding(*binding)),
        ExprKind::Module(binding) => node(Node::Module(*binding)),
        ExprKind::Get { target, .. } => {
            written_field(target).is_some_and(|field| node(Node::Field(field)))
        }
        ExprKind::Index(crate::IndexRead { array, .. }) => node(Node::Elements(array.id)),
        ExprKind::Conditional { yes, no, .. } => ascii(yes, node) && ascii(no, node),
        ExprKind::Logical { left, right, .. } => ascii(left, node) && ascii(right, node),
        ExprKind::Binary {
            operator: BinaryOperator::Addition,
            left,
            right,
        } => ascii(left, node) && ascii(right, node),
        // `+=` gives the old text of its place too, which only its stores answer (`Writes`).
        ExprKind::Assign {
            operator: AssignmentOperator::Assign,
            value,
            ..
        } => ascii(value, node),
        ExprKind::Template {
            quasis,
            expressions,
        } => {
            quasis.iter().all(|quasi| quasi.is_ascii())
                && expressions.iter().all(|part| ascii(part, node))
        }
        ExprKind::Call {
            target: CallTarget::Project { function, .. },
            ..
        } => node(Node::Return(*function)),
        ExprKind::Call {
            target:
                CallTarget::Host(
                    HostCall::StringSlice
                    | HostCall::StringTransform(_)
                    | HostCall::StringSearch(
                        StringSearch::CharAt
                        | StringSearch::Substring
                        | StringSearch::Substr
                        | StringSearch::Repeat,
                    ),
                ),
            receiver: Some(receiver),
            ..
        } => ascii(receiver, node),
        ExprKind::Call {
            target: CallTarget::Host(HostCall::StringSearch(StringSearch::Concat)),
            receiver: Some(receiver),
            arguments,
        } => ascii(receiver, node) && arguments.iter().all(|argument| ascii(argument, node)),
        ExprKind::Assign { .. }
        | ExprKind::Binary { .. }
        | ExprKind::Call { .. }
        | ExprKind::Await(_)
        | ExprKind::PromiseThen { .. }
        | ExprKind::Caught(_)
        | ExprKind::CaughtIsError(_)
        | ExprKind::SetCaughtScalar { .. }
        | ExprKind::ViewUpcast { .. }
        | ExprKind::ViewDowncast { .. }
        | ExprKind::ViewIs { .. }
        | ExprKind::MixedNarrow { .. }
        | ExprKind::This
        | ExprKind::Unary { .. }
        | ExprKind::Update { .. }
        | ExprKind::New { .. }
        | ExprKind::Record { .. }
        | ExprKind::Array { .. } => false,
    }
}
