//! Data dependencies between shared contracts, including nonrecursive feedback
//! such as f(f(x)). Local definitions are deliberately flow-insensitive.
use super::*;

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Node {
    Input(FunctionId),
    Result(FunctionId),
    Expr(ExprId),
    Local(Option<FunctionId>, BindingId),
    Module(BindingId),
    ControlExpr(ExprId),
    ControlGuarded(ExprId),
    Default(ExprId),
    ControlStmt(StmtId),
}

#[derive(Default)]
struct Graph {
    indices: HashMap<Node, usize>,
    nodes: Vec<Node>,
    edges: Vec<Vec<usize>>,
    /// The indices of array elements and the tests of loops. Why the tests: they bound the
    /// positions of the loop. Why not any comparison: a local compared with a position
    /// (`if (extra < i) extra += v`) would count although no access depends on it.
    positions: Vec<Node>,
}
impl Graph {
    fn index(&mut self, node: Node) -> usize {
        *self.indices.entry(node).or_insert_with(|| {
            self.nodes.push(node);
            self.edges.push(Vec::new());
            self.nodes.len() - 1
        })
    }
    fn edge(&mut self, from: Node, to: Node) {
        let from = self.index(from);
        let to = self.index(to);
        self.edges[from].push(to);
    }
    fn reversed(&mut self) -> Vec<Vec<usize>> {
        let mut reverse = vec![Vec::new(); self.nodes.len()];
        for (from, edges) in self.edges.iter_mut().enumerate() {
            edges.sort_unstable();
            edges.dedup();
            for &to in edges.iter() {
                reverse[to].push(from);
            }
        }
        reverse
    }
    /// The locals of each function that a position is computed from.
    fn sources(mut self) -> HashMap<FunctionId, HashSet<BindingId>> {
        let positions = std::mem::take(&mut self.positions);
        let mut pending: Vec<_> = positions.into_iter().map(|node| self.index(node)).collect();
        let reverse = self.reversed();
        let mut visited = vec![false; self.nodes.len()];
        let mut sources: HashMap<_, HashSet<_>> = HashMap::default();
        while let Some(node) = pending.pop() {
            if std::mem::replace(&mut visited[node], true) {
                continue;
            }
            if let Node::Local(Some(function), local) = self.nodes[node] {
                sources.entry(function).or_default().insert(local);
            }
            pending.extend(reverse[node].iter().copied());
        }
        sources
    }
    fn cycles(mut self) -> Cycles {
        let reverse = self.reversed();
        let mut visited = vec![false; self.nodes.len()];
        let mut order = Vec::new();
        for root in 0..self.nodes.len() {
            let mut pending = vec![(root, false)];
            while let Some((node, exit)) = pending.pop() {
                if exit {
                    order.push(node);
                } else if !std::mem::replace(&mut visited[node], true) {
                    pending.push((node, true));
                    pending.extend(self.edges[node].iter().rev().map(|&next| (next, false)));
                }
            }
        }
        visited.fill(false);
        let mut cycles = Cycles::default();
        for root in order.into_iter().rev() {
            if visited[root] {
                continue;
            }
            let mut members = Vec::new();
            let mut pending = vec![root];
            while let Some(node) = pending.pop() {
                if !std::mem::replace(&mut visited[node], true) {
                    members.push(node);
                    pending.extend(reverse[node].iter().copied());
                }
            }
            if members.len() > 1 || self.edges[root].contains(&root) {
                for member in members {
                    match self.nodes[member] {
                        Node::Input(id) => {
                            cycles.inputs.insert(id);
                        }
                        Node::Result(id) => {
                            cycles.results.insert(id);
                        }
                        _ => {}
                    }
                }
            }
        }
        cycles
    }
}

#[derive(Default, PartialEq)]
pub(super) struct Cycles {
    inputs: HashSet<FunctionId>,
    results: HashSet<FunctionId>,
}
impl Cycles {
    pub fn input(&self, function: FunctionId) -> bool {
        self.inputs.contains(&function)
    }
    pub fn result(&self, function: FunctionId) -> bool {
        self.results.contains(&function)
    }
}

mod build;

pub(super) fn analyze(program: &Program) -> Cycles {
    build::graph(program).cycles()
}
/// The locals of each function that the index of an element or the test of a loop depends on.
pub(super) fn sources(program: &Program) -> HashMap<FunctionId, HashSet<BindingId>> {
    build::graph(program).sources()
}
