//! A closure object takes its immutable captures by value. Only materialize
//! it after the last delayed scalar and before every observation of the holder.
//! Moving the actual statement keeps the original allocations used by SourceReads.
use super::*;
use oxc_allocator::{Address, UnstableAddress};
use oxc_ast_visit::{VisitMut, walk_mut};
use typeudon_frontend_registration::site::{InstancePosition, InstanceSpan};

pub(super) fn materialize<'a>(
    program: &mut Program<'a>,
    checked: &mut CheckedSource,
    scoping: Scoping,
    undefined: impl Fn(&IdentifierReference<'_>) -> bool,
) -> anyhow::Result<Scoping> {
    let mut pending = HashMap::default();
    for (&span, closure) in &mut checked.function_tags.closure_functions {
        for capture in &mut closure.captures {
            if !capture.deferred {
                continue;
            }
            let home = span;
            if later_capture_in(home, capture.declaration) {
                capture.deferred = false;
                pending
                    .entry(home)
                    .or_insert_with(HashSet::default)
                    .insert(capture.declaration);
            }
        }
    }
    if pending.is_empty() {
        return Ok(scoping);
    }
    let mut moves = Moves {
        pending,
        holders: HashMap::default(),
        invalid: false,
    };
    moves.visit_program(program);
    typeudon_hir::ensure_supported!(
        !moves.invalid && moves.pending.is_empty(),
        "a delayed capture lost its local declaration"
    );
    // No binding crosses a lexical scope. The semantic references are still the
    // original ones, but their enclosing statements now have a different order.
    let initialized = super::super::lexical_timeline::initialized_reads(
        program,
        &scoping,
        moves.holders.keys().copied().collect(),
        |_, _| true,
        undefined,
    );
    let mut observed = HashMap::<Address, usize>::default();
    for read in initialized
        .values()
        .filter(|read| read.same_execution(&scoping))
    {
        *observed.entry(read.declaration).or_default() += 1;
    }
    typeudon_hir::ensure_supported!(
        moves.holders.into_iter().all(|(binding, symbol)| {
            observed.get(&binding).copied()
                == Some(scoping.get_resolved_reference_ids(symbol).len())
        }),
        "a delayed closure may be observed before its captures are initialized"
    );
    Ok(oxc_semantic::SemanticBuilder::new()
        .build(program)
        .semantic
        .into_scoping())
}

/// Only offsets in one authored instance have a common statement timeline. A
/// foreign capture retains the existing deferred storage route.
fn later_capture_in(home: InstanceSpan, declaration: InstancePosition) -> bool {
    declaration.instance == home.start.instance && declaration.offset >= home.end
}

struct Moves {
    pending: HashMap<InstanceSpan, HashSet<InstancePosition>>,
    holders: HashMap<Address, SymbolId>,
    invalid: bool,
}

fn local<'b, 'a>(
    statement: &'b Statement<'a>,
) -> Option<(&'b BindingIdentifier<'a>, &'b Expression<'a>)> {
    let Statement::VariableDeclaration(decl) = statement else {
        return None;
    };
    let [one] = decl.declarations.as_slice() else {
        return None;
    };
    let BindingPattern::BindingIdentifier(binding) = &one.id else {
        return None;
    };
    (decl.kind == VariableDeclarationKind::Const).then_some((&**binding, one.init.as_ref()?))
}

impl<'a> VisitMut<'a> for Moves {
    fn visit_statements(&mut self, statements: &mut Vec<'a, Statement<'a>>) {
        walk_mut::walk_statements(self, statements);
        for i in (0..statements.len()).rev() {
            let Some((binding, Expression::ArrowFunctionExpression(arrow))) = local(&statements[i])
            else {
                continue;
            };
            let Some(key) = InstanceSpan::from_oxc(arrow.span) else {
                continue;
            };
            let Some(mut needed) = self.pending.remove(&key) else {
                continue;
            };
            let mut last = i;
            for (j, statement) in statements.iter().enumerate().skip(i + 1) {
                if let Some((id, _)) = local(statement)
                    && needed.remove(&InstancePosition::from_oxc(id.span.start))
                {
                    last = j;
                }
            }
            self.invalid |= !needed.is_empty();
            if let Some(symbol) = binding.symbol_id.get() {
                self.holders.insert(binding.unstable_address(), symbol);
            } else {
                self.invalid = true;
            }
            statements[i..=last].rotate_left(1);
        }
    }
}
