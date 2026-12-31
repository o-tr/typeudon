//! The order of the keys of a class instance that `JSON.stringify` writes in the order the class
//! declares its properties. A field without an initializer that the constructor assigns gets its
//! key where the first assignment puts it (TypeScript below ES2022 assigns class fields) or where
//! the declaration defines it (`useDefineForClassFields`), so the declared order is the order of
//! the text only where the two agree. The checker names the fields (`JsonProperty::constructed`);
//! this proves, on the lowered constructor, that nothing assigns one of them out of order.

use super::*;
use crate::check::JsonProperty;

/// The fields of a class, in declaration order, whose keys the constructor body adds.
pub(in crate::frontend) struct ConstructorOrder {
    shape: h::ShapeId,
    fields: Vec<h::FieldId>,
}

impl ConstructorOrder {
    /// The demand of the properties of one instance, if any of them is assigned by the constructor.
    pub(in crate::frontend) fn of(properties: &[JsonProperty]) -> Option<Self> {
        let mut constructed = properties.iter().filter(|property| property.constructed);
        let shape = constructed.next()?.target.shape;
        let fields = properties
            .iter()
            .filter(|property| property.constructed && property.target.shape == shape)
            .map(|property| h::FieldId(property.target.field))
            .collect();
        Some(Self { shape, fields })
    }

    /// Proves the lowered constructor assigns the fields first, in declaration order, with values
    /// that cannot add one of the keys earlier through an initializer, default or call.
    pub(in crate::frontend) fn prove(
        &self,
        functions: &HashMap<h::FunctionId, h::Function>,
        quiet: &dyn Fn(&h::Expr) -> bool,
    ) -> Result<()> {
        let proved = functions
            .values()
            .find(|function| {
                function.kind == h::CallableKind::Constructor
                    && function.object_shape == Some(self.shape)
            })
            .is_some_and(|constructor| self.assigns_in_order(constructor, quiet));
        typeudon_hir::ensure_supported!(
            proved,
            "JSON.stringify of an object whose constructor does not assign its fields first, in declaration order, is unsupported: the keys of the text would depend on the order the fields are added"
        );
        Ok(())
    }

    fn assigns_in_order(
        &self,
        constructor: &h::Function,
        quiet: &dyn Fn(&h::Expr) -> bool,
    ) -> bool {
        if !h::visit::function_initializers(constructor).all(quiet) {
            return false;
        }
        let mut next = 0;
        for statement in &constructor.body.statements {
            if next == self.fields.len() {
                break;
            }
            let h::StmtKind::Eval(h::Expr {
                kind:
                    h::ExprKind::Assign {
                        operator: h::AssignmentOperator::Assign,
                        target:
                            h::Place::Field {
                                target: h::FieldTarget::Object { shape, field },
                                receiver,
                            },
                        value,
                    },
                ..
            }) = &statement.kind
            else {
                return false;
            };
            let on_this = receiver
                .as_ref()
                .is_none_or(|receiver| matches!(receiver.kind, h::ExprKind::This));
            if !on_this || *shape != self.shape || !quiet(value) {
                return false;
            }
            if let Some(ordinal) = self.fields.iter().position(|pending| pending == field) {
                // Earlier fields may be assigned again without moving their keys.
                if ordinal > next {
                    return false;
                }
                if ordinal == next {
                    next += 1;
                }
            }
        }
        next == self.fields.len()
    }
}
