//! Exact lengths for immutable local literal bindings whose references never
//! escape. Indexed stores are provisional: integer analysis must prove that all
//! of them preserve the initial length before any exact bound is published.
use super::integer_range::Range;
use super::integer_ranges::literal_range;
use crate::hir::{
    visit::{self, Visit},
    *,
};
use typeudon_hir::definitions::Definitions;
use typeudon_hir::{HashMap, HashSet};
#[derive(Clone, Default)]
pub struct Analysis {
    pub lengths: HashMap<BindingId, u32>,
    pub fields: HashMap<(ShapeId, FieldId), (u32, u32)>,
    pub numbers: HashMap<BindingId, Range>,
    pub stores: HashMap<BindingId, Vec<ExprId>>,
    /// The most elements a read-only parameter holds (`length_peaks` for a local, the call summaries for a parameter).
    pub caps: HashMap<BindingId, u32>,
    /// How often each local's bound in `caps` has been lowered (`length_peaks::extend`).
    pub(crate) lowered: HashMap<BindingId, u8>,
}
#[derive(Default)]
struct Collect {
    candidates: HashMap<BindingId, u32>,
    invalid: HashSet<BindingId>,
    numbers: HashMap<BindingId, Range>,
    stores: HashMap<BindingId, Vec<ExprId>>,
}
impl Collect {
    fn declaration(&mut self, d: &Declaration) {
        if let ExprKind::Array { items, .. } = &d.initializer.kind
            && items
                .iter()
                .all(|item| matches!(item, ArrayItem::Element(_)))
            && let Ok(length) = u32::try_from(items.len())
            && length <= i32::MAX as u32
        {
            self.candidates.insert(d.binding.id, length);
            let numbers = items
                .iter()
                .try_fold(None, |old: Option<Range>, item| {
                    let ArrayItem::Element(expr) = item else {
                        return None;
                    };
                    let value = literal_range(expr)?;
                    match old {
                        None => Some(Some(value)),
                        Some(old) => old.typed_join(value).map(Some),
                    }
                })
                .flatten();
            if let Some(range) = numbers {
                self.numbers.insert(d.binding.id, range);
            }
        }
    }
}
impl Visit for Collect {
    fn stmt(&mut self, stmt: &Stmt) {
        if let StmtKind::ForOf { iterable, body, .. } = &stmt.kind
            && matches!(iterable.kind, ExprKind::Local(_))
        {
            self.stmt(body);
        } else {
            visit::walk_stmt(self, stmt);
        }
    }
    fn place(&mut self, place: &Place) {
        if let Place::Index { array, index } = place
            && let ExprKind::Local(id) | ExprKind::Module(id) = array.kind
        {
            self.stores.entry(id).or_default().push(index.id);
            self.expr(index);
        } else {
            visit::walk_place(self, place);
        }
    }
    fn expr(&mut self, expr: &Expr) {
        match &expr.kind {
            ExprKind::Local(id) | ExprKind::Module(id) => {
                self.invalid.insert(*id);
            }
            ExprKind::Get {
                target: FieldTarget::ArrayLength,
                receiver: Some(receiver),
            } if matches!(receiver.kind, ExprKind::Local(_) | ExprKind::Module(_)) => {}
            ExprKind::Index(typeudon_hir::IndexRead { array, index, .. })
                if matches!(array.kind, ExprKind::Local(_) | ExprKind::Module(_)) =>
            {
                self.expr(index);
            }
            _ => visit::walk_expr(self, expr),
        }
    }
}
pub fn analyze(program: &Program) -> Analysis {
    let mut collect = Collect::default();
    for declaration in Definitions::of(program).iter() {
        collect.declaration(declaration);
    }
    visit::program(&mut collect, program);
    collect
        .candidates
        .retain(|id, _| !collect.invalid.contains(id));
    collect
        .numbers
        .retain(|id, _| !collect.invalid.contains(id) && !collect.stores.contains_key(id));
    Analysis {
        lengths: collect.candidates,
        fields: HashMap::default(),
        numbers: collect.numbers,
        stores: collect.stores,
        caps: HashMap::default(),
        lowered: HashMap::default(),
    }
}
