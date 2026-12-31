use super::*;
use typeudon_analysis::element_presence;
use typeudon_externs::KnownExtern;
mod checked_copy;

impl Emitter<'_> {
    pub(super) fn system_array_call(
        &mut self,
        operation: SystemArrayCall,
        arguments: &[Value],
        ranges: &[Option<integer_range::Range>],
    ) -> Result<()> {
        ensure!(
            arguments.len() == operation.arity(),
            "System.Array argument count mismatch"
        );
        if matches!(
            operation,
            SystemArrayCall::CopyNativeByte | SystemArrayCall::CopyNativeByteInt32
        ) {
            let expected = ValueType::native_array(NativeArrayKind::Byte);
            let mut inputs = Vec::with_capacity(5);
            for (position, argument) in arguments.iter().enumerate() {
                if operation.array_arguments().contains(&position) {
                    inputs.push(self.native_array_argument(*argument, expected)?);
                } else {
                    let value = argument.plain()?;
                    ensure!(
                        value.kind
                            == if operation == SystemArrayCall::CopyNativeByteInt32 {
                                ScalarKind::UdonInt
                            } else {
                                ScalarKind::UdonLong
                            },
                        "native Copy requires the selected native index type"
                    );
                    inputs.push(value.slot);
                }
            }
            let signature = if operation == SystemArrayCall::CopyNativeByteInt32 {
                KnownExtern::ArrayCopyOffsets.signature()
            } else {
                KnownExtern::ArrayCopyArrayInt64ArrayInt64Int64.signature()
            };
            self.abi_void(signature, &inputs);
            return Ok(());
        }
        let javascript = matches!(
            operation,
            SystemArrayCall::CopyJs | SystemArrayCall::CopyJsRange
        );
        let array_positions = operation.array_arguments();
        let array_type = arguments[array_positions[0]].ty;
        typed_array_contract::require_system_array_native_carrier(array_type)?;
        ensure!(
            !array_type.nullable()
                && (javascript
                    && array_type.payload
                        == Some(PayloadKind::Array(ArrayElementKind::Scalar(
                            ScalarKind::Number
                        )))
                    || !javascript
                        && matches!(
                            array_type.payload,
                            Some(
                                PayloadKind::TypedArray(TypedArrayKind::Uint8)
                                    | PayloadKind::NativeArray(_)
                            )
                        )),
            "System.Array requires the selected actual array representation"
        );
        for (position, argument) in arguments.iter().enumerate() {
            let expected = if array_positions.contains(&position) {
                array_type
            } else {
                ValueType::plain(if operation == SystemArrayCall::CopyNative {
                    ScalarKind::UdonLong
                } else {
                    ScalarKind::UdonInt
                })
            };
            ensure!(
                argument.ty == expected,
                "System.Array requires identical actual array kinds and the selected native integer indices"
            );
        }
        if matches!(
            operation,
            SystemArrayCall::CopyNative | SystemArrayCall::CopyNativeInt32
        ) {
            let inputs: Vec<_> = arguments.iter().map(|argument| argument.slot()).collect();
            let signature = if operation == SystemArrayCall::CopyNativeInt32 {
                KnownExtern::ArrayCopyOffsets.signature()
            } else {
                KnownExtern::ArrayCopyArrayInt64ArrayInt64Int64.signature()
            };
            self.abi_void(signature, &inputs);
            return Ok(());
        }
        if javascript {
            let destination = arguments[array_positions[1]];
            if destination.array_density != ArrayDensity::Sparse {
                self.admit(ProofRule::SystemArraySparseDestination, false, || {
                    "JavaScript array Copy requires sparse destination storage across all aliases"
                        .to_owned()
                })?;
                return Ok(());
            }
        }
        let interval = |position: usize| {
            let argument = arguments[position];
            if let proof::Fact::Int32(value) = self.argument_fact(argument) {
                return Some((i64::from(value), i64::from(value)));
            }
            ranges
                .get(position)
                .copied()
                .flatten()
                .filter(|range| range.matches_type(argument.ty))
                .map(|range| (range.min, range.max))
        };
        let segment = |array: usize, start: Option<usize>, count: usize| {
            let start = start.map_or(Some((0, 0)), interval);
            let count = interval(count);
            start.zip(count).is_some_and(|(start, count)| {
                let length = arguments[array].array_bounds.minimum_len();
                element_presence::span_inside(start, count, length)
            })
        };
        let proved = match operation {
            SystemArrayCall::CopyNative
            | SystemArrayCall::CopyNativeByte
            | SystemArrayCall::CopyNativeInt32
            | SystemArrayCall::CopyNativeByteInt32 => unreachable!(),
            SystemArrayCall::Copy | SystemArrayCall::CopyJs => {
                segment(0, None, 2) && segment(1, None, 2)
            }
            SystemArrayCall::CopyRange
            | SystemArrayCall::CopyJsRange
            | SystemArrayCall::ConstrainedCopy => segment(0, Some(1), 4) && segment(2, Some(3), 4),
            SystemArrayCall::Clear | SystemArrayCall::ReverseRange => segment(0, Some(1), 2),
            SystemArrayCall::Reverse => true,
        };
        if !proved && self.mode.initializing_storage {
            if self.mode.validating || self.mode.unreachable {
                self.defer_reachable(ProofRule::SystemArrayInitRange);
                return Ok(());
            }
            return Err(crate::refusals::reject(
                crate::refusals::RuleId::SystemArrayInitializerOperationRequiresProvedIn,
                format_args!(
                    "System.Array initializer operation requires proved in-bounds Int32 ranges"
                ),
            ));
        }
        if !proved
            && matches!(
                operation,
                SystemArrayCall::Copy | SystemArrayCall::CopyRange
            )
        {
            self.check_native_copy(operation, arguments)?;
        } else if !proved {
            if self.mode.validating || self.mode.unreachable {
                self.defer_reachable(ProofRule::SystemArrayRange);
                return Ok(());
            }
            return Err(crate::refusals::reject(
                crate::refusals::RuleId::SystemArrayOperationRequiresProvedInBounds,
                format_args!("System.Array operation requires proved in-bounds Int32 ranges"),
            ));
        }
        if javascript {
            let (source_start, destination, destination_start, count) = match operation {
                SystemArrayCall::CopyJs => (
                    self.int32_literal(0),
                    arguments[1],
                    self.int32_literal(0),
                    arguments[2],
                ),
                SystemArrayCall::CopyJsRange => (
                    integer::Int32Value(arguments[1].slot()),
                    arguments[2],
                    integer::Int32Value(arguments[3].slot()),
                    arguments[4],
                ),
                _ => unreachable!(),
            };
            return self.copy_js_array_range(
                arguments[0],
                source_start,
                destination,
                destination_start,
                integer::Int32Value(count.slot()),
            );
        }
        let signature = match operation {
            SystemArrayCall::CopyNativeInt32
            | SystemArrayCall::CopyNativeByteInt32
            | SystemArrayCall::CopyNative
            | SystemArrayCall::CopyNativeByte
            | SystemArrayCall::CopyJs
            | SystemArrayCall::CopyJsRange => unreachable!(),
            SystemArrayCall::Copy => KnownExtern::ArrayCopyArrayArrayInt32.signature(),
            SystemArrayCall::CopyRange => KnownExtern::ArrayCopyOffsets.signature(),
            SystemArrayCall::ConstrainedCopy => KnownExtern::ArrayConstrainedCopy.signature(),
            SystemArrayCall::Clear => KnownExtern::ArrayClear.signature(),
            SystemArrayCall::Reverse => KnownExtern::ArrayReverseArray.signature(),
            SystemArrayCall::ReverseRange => KnownExtern::ArrayReverseArrayInt32Int32.signature(),
        };
        // Identical native-array element types permit native overlap-safe copying
        // without covariance, rank, or partial-conversion failure paths.
        for argument in arguments {
            self.push(argument.slot());
        }
        self.buffer
            .code
            .push(Instruction::Extern(signature.into(), arguments.len()));
        Ok(())
    }
}
