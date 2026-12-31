//! Lexical temporary frames shared by normalizations that hold an expression
//! for reuse at its evaluation site.
use super::*;
use oxc_syntax::{number::NumberBase, operator::UnaryOperator};

struct Frame<'a> {
    scope: Option<ScopeId>,
    declarations: std::vec::Vec<VariableDeclarator<'a>>,
}

#[derive(Default)]
pub(super) struct FunctionTemps<'a> {
    frames: std::vec::Vec<Frame<'a>>,
}

/// The two receiver representations that use this frame. The generated name
/// and the corresponding checked receipt are issued together, by this type.
#[derive(Clone, Copy, Debug)]
pub enum ReceiverTemp {
    Accessor { shape: crate::hir::ShapeId },
    Optional { origin: Span },
}

impl ReceiverTemp {
    fn name(self) -> &'static str {
        match self {
            Self::Accessor { .. } => "accessorReceiver",
            Self::Optional { .. } => "optional",
        }
    }

    pub fn storage_type(self, checked: &CheckedSource) -> anyhow::Result<crate::hir::ValueType> {
        let mut ty = match self {
            Self::Accessor { shape } => crate::hir::ValueType::object(shape),
            Self::Optional { origin } => {
                let span = crate::check::SourceSpan {
                    start: origin.start,
                    end: origin.end,
                };
                let mut ty = *checked
                    .erased
                    .optional_receivers
                    .get(&span)
                    .ok_or_else(|| anyhow::anyhow!("optional receiver lacks checked type"))?;
                // The store checks the declared storage, which may still admit null
                // even when the receiver read was narrowed.
                ty.null = true;
                ty
            }
        };
        ty.undefined = true;
        Ok(ty)
    }
}

impl<'a> FunctionTemps<'a> {
    pub(super) fn enter_function(&mut self) {
        self.frames.push(Frame {
            scope: None,
            declarations: std::vec::Vec::new(),
        });
    }

    pub(super) fn exit_function(&mut self) {
        self.frames.pop();
    }

    // A block-bodied arrow has a body of its own, so its temporaries belong to
    // it: sharing the enclosing frame gives its scope and declarations to the
    // wrong body. An expression body has no block to declare in, so its
    // temporaries stay with the enclosing function.
    pub(super) fn enter_arrow(&mut self, body: &ArrowFunctionBody<'a>) {
        if matches!(body, ArrowFunctionBody::FunctionBody(_)) {
            self.enter_function();
        }
    }

    pub(super) fn exit_arrow(&mut self, body: &ArrowFunctionBody<'a>) {
        if matches!(body, ArrowFunctionBody::FunctionBody(_)) {
            self.exit_function();
        }
    }

    pub(super) fn enter_body(&mut self, scope: ScopeId) {
        if let Some(frame) = self.frames.last_mut() {
            frame.scope = Some(scope);
        }
    }

    pub(super) fn exit_body(&mut self, body: &mut FunctionBody<'a>, ctx: &mut TraverseCtx<'a, ()>) {
        let Some(frame) = self.frames.last_mut() else {
            return;
        };
        frame.scope = None;
        if !frame.declarations.is_empty() {
            body.statements.insert(
                0,
                Statement::new_variable_declaration(
                    SPAN,
                    VariableDeclarationKind::Let,
                    Vec::from_iter_in(frame.declarations.drain(..), ctx),
                    false,
                    ctx,
                ),
            );
        }
    }

    pub(super) fn has_scope(&self) -> bool {
        self.frames.last().and_then(|frame| frame.scope).is_some()
    }

    // The pass supplies the typed receiver descriptor and keeps the
    // assignment at its original evaluation site.
    pub(super) fn bind(
        &mut self,
        receiver: ReceiverTemp,
        bindings: &mut Bindings,
        ctx: &mut TraverseCtx<'a, ()>,
    ) -> BoundIdentifier<'a> {
        let frame = self.frames.last_mut().unwrap();
        let binding = ctx.generate_uid(
            receiver.name(),
            frame.scope.unwrap(),
            SymbolFlags::BlockScopedVariable,
        );
        bindings
            .locals
            .insert(binding.symbol_id, SyntheticBinding::Receiver(receiver));
        // An explicit `void 0` fixes the inferred type to undefined. A bare
        // let starts with the same value and follows the assignment that
        // dominates every read, including receivers without a nameable type.
        frame.declarations.push(VariableDeclarator::new(
            SPAN,
            binding.create_binding_pattern(ctx),
            None,
            None,
            false,
            ctx,
        ));
        binding
    }
}

pub(super) fn undefined<'a>(ctx: &TraverseCtx<'a, ()>) -> Expression<'a> {
    Expression::new_unary_expression(
        SPAN,
        UnaryOperator::Void,
        Expression::new_numeric_literal(SPAN, 0.0, None, NumberBase::Decimal, ctx),
        ctx,
    )
}
