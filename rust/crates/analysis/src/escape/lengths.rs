//! Which arrays no code of the program shortens.
//!
//! The query is flow-insensitive, like the points-to analysis it reads: an array site is *kept*
//! when no operation that can shorten an array has a receiver that may name it. Why a separate
//! query from `private_arrays`: that one asks whether another name can reach an array, and an
//! array a project call or a field hands around is still kept as long as nothing shortens it.
//! An outside array (a parameter, a host answer other than a fresh array, an element of an array
//! this analysis does not follow) is never kept, because the program cannot see what shortens it.
//!
//! The same sites answer the neighbouring questions `array_mutation` asks: which expressions may
//! hold an array something shortens, whether an established prefix survives the writes that clear
//! presence, and whether two receivers may name one array.
use super::{
    Escape, NO_FUNCTION, ORIGIN_CALL, ORIGIN_FIELD, ORIGIN_STATIC, Points, Site, Static, is_origin,
};
use crate::hir::{
    visit::{self, Visit},
    *,
};
use crate::host_effects::{Reach, ResultKind, host_effect};
use typeudon_hir::{HashMap, HashSet};

pub(crate) struct Lengths {
    pub(crate) expressions: HashSet<ExprId>,
    pub(crate) bindings: HashSet<BindingId>,
    /// What every expression of the program that can name a site, or an unbuilt object, names.
    points: HashMap<ExprId, Points>,
    context: Context,
}

/// What decides whether a site is kept.
struct Context {
    /// The expressions that build an array of the program, and the host calls that answer an
    /// array of their own. Why not every part-0 site: a list or a typed array is a site too, and
    /// no operation of this query shortens the array the consumers ask about on one of those.
    arrays: HashSet<ExprId>,
    fresh: HashSet<ExprId>,
    shortened: HashSet<Site>,
    /// Some shortened receiver is one the sites do not name: it can be any array put into a pool.
    unresolved: bool,
    pooled: HashSet<Site>,
    scalar: HashSet<ExprId>,
    owner_exposed: Option<HashSet<Site>>,
}
impl Context {
    /// An array a read of an outside array or a pool names: nothing but its own site resolves it.
    fn resolved(&self, site: &Site) -> bool {
        site.array_like()
            && match site.part {
                0 => self.arrays.contains(&site.expr),
                ORIGIN_STATIC => true,
                ORIGIN_CALL => self.fresh.contains(&site.expr),
                _ => false,
            }
    }
    /// Why a site outside the scalar allocations: a fresh answer of a host call or an array of
    /// references has no site to show it stays out of the pools.
    fn kept(&self, site: &Site) -> bool {
        self.resolved(site)
            && self.owner_exposed.as_ref().is_none_or(|exposed| {
                site.part == 0 && self.scalar.contains(&site.expr) && !exposed.contains(site)
            })
            && !self.shortened.contains(site)
            && !(self.unresolved
                && (self.pooled.contains(site)
                    || if site.part == 0 {
                        !self.scalar.contains(&site.expr)
                    } else {
                        site.part == ORIGIN_CALL
                    }))
    }
    fn all_kept(&self, points: &Points) -> bool {
        !points.storage_top()
            && !points.sites.is_empty()
            && points.sites.iter().all(|site| self.kept(site))
    }
}

struct Walk<'a> {
    escape: &'a Escape,
    function: FunctionId,
    arrays: HashSet<ExprId>,
    fresh: HashSet<ExprId>,
    /// A project call or constructor met in an initializer of a shape's field: escape does not
    /// carry its arguments to the callee, so what the callee shortens is not named by any site.
    unfollowed_calls: bool,
    in_shape: bool,
    expressions: HashMap<ExprId, Points>,
}
impl Visit for Walk<'_> {
    fn expr(&mut self, expr: &Expr) {
        if matches!(
            &expr.kind,
            ExprKind::Array { .. }
                | ExprKind::New {
                    target: NewTarget::Array(_)
                        | NewTarget::ArrayFromNative(_)
                        | NewTarget::ArrayFromNativeElements(_)
                        | NewTarget::ArrayFromNativeNulls
                        | NewTarget::ArrayFromBoxedElements(_)
                        | NewTarget::ArrayFromJagged(_),
                    ..
                }
        ) {
            self.arrays.insert(expr.id);
        }
        if self.in_shape
            && matches!(
                &expr.kind,
                ExprKind::Call {
                    target: CallTarget::Project { .. },
                    ..
                } | ExprKind::New {
                    target: NewTarget::Constructor { .. },
                    ..
                }
            )
        {
            self.unfollowed_calls = true;
        }
        if let ExprKind::Call {
            target: CallTarget::Host(host),
            ..
        } = &expr.kind
        {
            let effect = host_effect(host);
            if effect.reach == Reach::Contained && effect.result == ResultKind::Fresh {
                self.fresh.insert(expr.id);
                self.arrays.insert(expr.id);
            }
        }
        let points = self.escape.points(self.function, expr);
        if points.storage_top() || !points.sites.is_empty() {
            self.expressions.insert(expr.id, points);
        }
        visit::walk_expr(self, expr);
    }
}

/// `receivers` are the expressions an operation that can shorten an array is called on.
pub(crate) fn analyze(
    escape: &Escape,
    program: &Program,
    receivers: &[ExprId],
    local_owner: bool,
) -> Lengths {
    let mut walk = Walk {
        escape,
        function: NO_FUNCTION,
        arrays: HashSet::default(),
        fresh: HashSet::default(),
        unfollowed_calls: false,
        in_shape: false,
        expressions: HashMap::default(),
    };
    visit::initializers(&mut walk, program);
    // Why here and not in `visit::initializers`: only this query needs the initializers of the
    // fields of a shape's objects, which escape does not follow either.
    walk.in_shape = true;
    for fields in program.objects.shapes.values() {
        for field in fields {
            if let ReadyField::Object(field) = field
                && let Some(value) = &field.initializer
            {
                walk.expr(value);
            }
        }
    }
    walk.in_shape = false;
    for function in program.functions.values() {
        walk.function = function.id;
        visit::function(&mut walk, function);
    }
    let mut context = Context {
        arrays: walk.arrays,
        fresh: walk.fresh,
        shortened: HashSet::default(),
        unresolved: walk.unfollowed_calls,
        pooled: escape.pooled_sites_all(),
        scalar: escape.scalar_arrays.clone(),
        // Publishing an owner retains its transitive storage. Resolution can
        // expose those fields, not the fields of every unrelated private object.
        owner_exposed: local_owner.then(|| escape.escaped.clone()),
    };
    // Only ordinary arrays have replaceable backing and a writable
    // length. A published native array still keeps its fixed extent.
    context.shortened.extend(escape.foreign_storage().copied());
    context
        .shortened
        .extend(program.peer_arrays().map(super::peer_origin));
    for receiver in receivers {
        match walk.expressions.get(receiver) {
            Some(points) => {
                context.unresolved |= points.storage_top()
                    || points.sites.iter().any(|site| {
                        is_origin(site) && site.part != ORIGIN_FIELD && !context.resolved(site)
                    });
                context.shortened.extend(points.sites.iter().copied());
            }
            None => context.unresolved = true,
        }
    }
    let expressions = walk
        .expressions
        .iter()
        .filter(|(_, points)| context.all_kept(points))
        .map(|(id, _)| *id)
        .collect();
    let mut bindings: HashSet<BindingId> = escape
        .locals
        .iter()
        .filter(|(_, points)| context.all_kept(points))
        .map(|(id, _)| *id)
        .collect();
    bindings.extend(
        escape
            .statics
            .iter()
            .filter_map(|(place, points)| match place {
                Static::Module(id) if context.all_kept(points) => Some(*id),
                _ => None,
            }),
    );
    Lengths {
        expressions,
        bindings,
        points: walk.expressions,
        context,
    }
}

impl Lengths {
    /// The sites the expressions name, for the operations that clear the presence of elements.
    pub(crate) fn sites_of(&self, receivers: impl Iterator<Item = ExprId>) -> HashSet<Site> {
        let mut sites = HashSet::default();
        for receiver in receivers {
            if let Some(points) = self.points.get(&receiver) {
                sites.extend(points.sites.iter().copied());
            }
        }
        sites
    }

    /// Whether every array the expression can name is kept, none of the `cleared` sites is one of
    /// them, and none can be named by a read of a pool. Why the pools: a clearing receiver the
    /// sites do not name is some array a pool holds.
    pub(crate) fn prefix_preserved(&self, id: ExprId, cleared: &HashSet<Site>) -> bool {
        self.points.get(&id).is_some_and(|points| {
            self.context.all_kept(points)
                && points.sites.iter().all(|site| {
                    !cleared.contains(site)
                        && site.part == 0
                        && self.context.scalar.contains(&site.expr)
                        && !self.context.pooled.contains(site)
                })
        })
    }

    /// Whether the two expressions may name one array. Why the outside sites alias each other:
    /// two arrays the caller supplies can be one.
    pub(crate) fn may_alias(&self, first: ExprId, second: ExprId) -> bool {
        let (Some(first), Some(second)) = (self.points.get(&first), self.points.get(&second))
        else {
            return true;
        };
        let outside = |points: &Points| points.sites.iter().any(is_origin);
        // Why a pooled site: a read of a pool or an outside array names an origin site, which no
        // allocation shares, yet it can be the array that was put into the pool.
        let reachable = |points: &Points| {
            points
                .sites
                .iter()
                .any(|site| self.context.pooled.contains(site) || !self.context.kept(site))
        };
        first.storage_top()
            || second.storage_top()
            || !first.sites.is_disjoint(&second.sites)
            || outside(first) && (outside(second) || reachable(second))
            || outside(second) && reachable(first)
    }
}
