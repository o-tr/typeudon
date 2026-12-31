use super::*;

enum Part {
    Array(ArrayDescriptor),
    Element(Value),
}
impl Emitter<'_> {
    pub(crate) fn array_concat(&mut self, receiver: Value, arguments: &[Value]) -> Result<Value> {
        let element = ArrayDescriptor::from_value(receiver)?.element;
        let mut density = ArrayDensity::Dense;
        let mut minimum = 0usize;
        // The call lowering has already evaluated receiver and all arguments.
        // In particular, a later argument may have mutated an earlier array.
        let parts = std::iter::once(receiver)
            .chain(arguments.iter().copied())
            .map(|value| {
                if value
                    .ty
                    .payload
                    .is_some_and(|payload| self.objects.is_js_array(payload).is_none())
                {
                    return Err(crate::refusals::RuleId::ConcatOfAValueThatMayBeAnArray.error());
                }
                let value = self
                    .widen_runtime_stored(value, super::store_fit::ScalarStorage::Array(element))?;
                if matches!(value.ty.payload, Some(PayloadKind::Array(_))) {
                    let array = ArrayDescriptor::from_value(value)?;
                    if array.element != element
                        && super::super::nullable::object_layouts_differ(
                            array.element.value_type(),
                            element.value_type(),
                        )
                    {
                        return Err(crate::refusals::width_subtyping(
                            crate::refusals::RuleId::WidthSubtyping,
                            array.element.value_type(),
                            element.value_type(),
                        ));
                    }
                    ensure!(
                        array.element == element
                            || array.element.widens_into(element)
                            || array.element.tagged_slot_view_into(element),
                        "concat array element kind differs"
                    );
                    if array.density != ArrayDensity::Dense {
                        density = ArrayDensity::Sparse;
                    }
                    minimum = minimum
                        .checked_add(value.array_bounds.minimum_len())
                        .context("concat minimum length overflow")?;
                    Ok(Part::Array(array))
                } else {
                    // Why `undefined` is admitted only for an element kind with unset flags: a
                    // hole analysis that counted this argument made the result sparse, where the
                    // stored `undefined` is the flag `push` stores.
                    let nullable_scalar_element = element.null_payload()
                        && (value.ty == ValueType::NULL
                            || (!value.ty.undefined
                                && ValueType {
                                    null: false,
                                    ..value.ty
                                } == element.value_type()));
                    let absent_element = !element.null_holes()
                        && (value.ty == ValueType::UNDEFINED
                            || (value.ty.undefined && {
                                let present = ValueType {
                                    undefined: false,
                                    ..value.ty
                                };
                                present == element.value_type()
                                    || (element.null_payload()
                                        && (present == ValueType::NULL
                                            || ValueType {
                                                null: false,
                                                ..present
                                            } == element.value_type()))
                            }));
                    if value.ty != element.value_type()
                        && super::super::nullable::object_layouts_differ(
                            value.ty,
                            element.value_type(),
                        )
                    {
                        return Err(crate::refusals::width_subtyping(
                            crate::refusals::RuleId::WidthSubtyping,
                            value.ty,
                            element.value_type(),
                        ));
                    }
                    ensure!(
                        value.ty == element.value_type()
                            || nullable_scalar_element
                            || absent_element,
                        "concat requires its actual element kind"
                    );
                    if absent_element {
                        density = ArrayDensity::Sparse;
                    }
                    minimum = minimum
                        .checked_add(1)
                        .context("concat minimum length overflow")?;
                    Ok(Part::Element(value))
                }
            })
            .collect::<Result<Vec<_>>>()?;
        i32::try_from(minimum).context("too many items for an Int32 count or index")?;
        let mut result = self.allocate(ValueType::array(element));
        result.array_density = density;
        result.array_bounds = ArrayBounds::length(minimum);
        let destination = ArrayDescriptor::from_value(result)?;
        let zero = self.int32_literal(0);
        self.initialize_array(destination, zero);
        for part in parts {
            match part {
                // Copies payload and presence, preserving holes and shallow
                // object identity, into an independent descriptor/backing pair.
                Part::Array(source) => self.append_array_spread(source, destination)?,
                Part::Element(value) => {
                    self.append_array_values(destination, &[value])?;
                }
            }
        }
        Ok(result)
    }
}
