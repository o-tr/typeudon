use super::*;
use crate::hir::MathfIntrinsic;
use typeudon_externs::{Class, KnownExtern, NamedType};

/// Refuses an extern the host does not admit.
pub(super) fn require_implemented(
    supported: Option<fn(&str) -> bool>,
    signature: &str,
) -> Result<()> {
    if supported.is_none_or(|supports| supports(signature)) {
        return Ok(());
    }
    Err(crate::refusals::reject(
        crate::refusals::RuleId::SignatureIsNotSupportedByTheSelected,
        format_args!("{signature} is not supported by the selected target extern capabilities"),
    ))
}

impl Emitter<'_> {
    /// A caller may provide target capabilities to constrain the selected runtime operations.
    pub(super) fn require_implemented(&self, signature: &str) -> Result<()> {
        require_implemented(self.extern_supported, signature)
    }
    pub(super) fn widen_single(&mut self, value: ScalarValue) -> ScalarValue {
        if value.kind != ScalarKind::Single {
            return value;
        }
        let result = self.temporary(ScalarKind::Number);
        self.abi_extern(
            KnownExtern::ConvertToDoubleSingle.signature(),
            &[value.slot],
            result.slot,
        );
        result
    }
    pub(super) fn mathf_call(
        &mut self,
        intrinsic: MathfIntrinsic,
        arguments: &[Value],
    ) -> Result<ScalarValue> {
        let double_signature = match intrinsic {
            MathfIntrinsic::SystemAbs => Some(KnownExtern::MathAbsDouble.signature()),
            MathfIntrinsic::SystemTruncate => Some(KnownExtern::Truncate.signature()),
            MathfIntrinsic::SystemPow => Some(KnownExtern::MathPow.signature()),
            _ => None,
        };
        if let Some(signature) = double_signature {
            // System.Math is the .NET method itself: no JavaScript fix-ups, and the argument must
            // already be a Number, since a Single would select a different overload.
            let mut scalars = Vec::with_capacity(arguments.len());
            for argument in arguments {
                let value = argument.plain()?;
                ensure!(
                    value.kind == ScalarKind::Number,
                    "System.Math requires actual Number input"
                );
                scalars.push(value);
            }
            let result = self.extern_value(signature, &scalars, intrinsic.result_kind());
            return Ok(result);
        }
        let int32_signature = match intrinsic {
            MathfIntrinsic::MinInt => Some(KnownExtern::IntMin.signature()),
            MathfIntrinsic::MaxInt => Some(KnownExtern::MathfMax.signature()),
            MathfIntrinsic::ClampInt => Some(KnownExtern::MathfClampInt32Int32Int32.signature()),
            MathfIntrinsic::AbsInt => Some(KnownExtern::MathfAbsInt32.signature()),
            MathfIntrinsic::IsPowerOfTwo => Some(KnownExtern::MathfIsPowerOfTwo.signature()),
            MathfIntrinsic::NextPowerOfTwo => Some(KnownExtern::MathfNextPowerOfTwo.signature()),
            MathfIntrinsic::ClosestPowerOfTwo => {
                Some(KnownExtern::MathfClosestPowerOfTwo.signature())
            }
            _ => None,
        };
        if let Some(signature) = int32_signature {
            let mut scalars = Vec::with_capacity(arguments.len());
            for argument in arguments {
                let value = argument.plain()?;
                ensure!(
                    value.kind == ScalarKind::UdonInt,
                    "Mathf integer overloads require actual UdonInt input"
                );
                scalars.push(value);
            }
            self.require_implemented(signature)?;
            let result = self.extern_value(signature, &scalars, intrinsic.result_kind());
            return Ok(result);
        }
        // The integer overloads returned above, so these are the calls that round their input.
        let integer_result = intrinsic.result_kind() == ScalarKind::UdonInt;
        let (signature, arity) = match intrinsic {
            MathfIntrinsic::SingleAdd => (KnownExtern::SingleAddition.signature(), 2),
            MathfIntrinsic::SingleSubtract => (KnownExtern::SingleSubtraction.signature(), 2),
            MathfIntrinsic::SingleMultiply => (KnownExtern::SingleMultiplication.signature(), 2),
            MathfIntrinsic::SingleDivide => (KnownExtern::SingleDivision.signature(), 2),
            MathfIntrinsic::SingleLessThan => (KnownExtern::SingleLessThan.signature(), 2),
            MathfIntrinsic::SingleLessThanOrEqual => {
                (KnownExtern::SingleLessThanOrEqual.signature(), 2)
            }
            MathfIntrinsic::SingleGreaterThan => (KnownExtern::SingleGreaterThan.signature(), 2),
            MathfIntrinsic::SingleGreaterThanOrEqual => {
                (KnownExtern::SingleGreaterThanOrEqual.signature(), 2)
            }
            MathfIntrinsic::Pow => (KnownExtern::MathfPow.signature(), 2),
            MathfIntrinsic::Clamp => (KnownExtern::MathfClampSingleSingleSingle.signature(), 3),
            MathfIntrinsic::Clamp01 => (KnownExtern::MathfClamp01.signature(), 1),
            MathfIntrinsic::Lerp => (KnownExtern::MathfLerp.signature(), 3),
            MathfIntrinsic::CeilToInt => (KnownExtern::MathfCeilToInt.signature(), 1),
            MathfIntrinsic::FloorToInt => (KnownExtern::MathfFloorToInt.signature(), 1),
            MathfIntrinsic::RoundToInt => (KnownExtern::MathfRoundToInt.signature(), 1),
            MathfIntrinsic::MinInt
            | MathfIntrinsic::MaxInt
            | MathfIntrinsic::ClampInt
            | MathfIntrinsic::AbsInt
            | MathfIntrinsic::IsPowerOfTwo
            | MathfIntrinsic::NextPowerOfTwo
            | MathfIntrinsic::ClosestPowerOfTwo => {
                unreachable!("integer overloads return above")
            }
            MathfIntrinsic::SystemAbs
            | MathfIntrinsic::SystemTruncate
            | MathfIntrinsic::SystemPow => {
                unreachable!("System.Math overloads return above")
            }
            MathfIntrinsic::Sqrt => (KnownExtern::MathfSqrt.signature(), 1),
            MathfIntrinsic::Sin => (KnownExtern::MathfSin.signature(), 1),
            MathfIntrinsic::Cos => (KnownExtern::MathfCos.signature(), 1),
            MathfIntrinsic::Tan => (KnownExtern::MathfTan.signature(), 1),
            MathfIntrinsic::SmoothStep => (KnownExtern::MathfSmoothStep.signature(), 3),
            MathfIntrinsic::MoveTowards => (KnownExtern::MathfMoveTowards.signature(), 3),
            MathfIntrinsic::InverseLerp => (KnownExtern::MathfInverseLerp.signature(), 3),
            MathfIntrinsic::LerpUnclamped => (KnownExtern::MathfLerpUnclamped.signature(), 3),
            MathfIntrinsic::Repeat => (KnownExtern::MathfRepeat.signature(), 2),
            MathfIntrinsic::PingPong => (KnownExtern::MathfPingPong.signature(), 2),
            MathfIntrinsic::DeltaAngle => (KnownExtern::MathfDeltaAngle.signature(), 2),
            MathfIntrinsic::LerpAngle => (KnownExtern::MathfLerpAngle.signature(), 3),
            MathfIntrinsic::MoveTowardsAngle => (KnownExtern::MathfMoveTowardsAngle.signature(), 3),
            MathfIntrinsic::Approximately => (KnownExtern::MathfApproximately.signature(), 2),
            MathfIntrinsic::Atan2 => (KnownExtern::MathfAtan2.signature(), 2),
            MathfIntrinsic::Atan => (KnownExtern::MathfAtan.signature(), 1),
            MathfIntrinsic::Asin => (KnownExtern::MathfAsin.signature(), 1),
            MathfIntrinsic::Acos => (KnownExtern::MathfAcos.signature(), 1),
            MathfIntrinsic::Log => (KnownExtern::MathfLogSingle.signature(), 1),
            MathfIntrinsic::LogBase => (KnownExtern::MathfLogSingleSingle.signature(), 2),
            MathfIntrinsic::Log10 => (KnownExtern::MathfLog10.signature(), 1),
            MathfIntrinsic::Exp => (KnownExtern::MathfExp.signature(), 1),
            MathfIntrinsic::GammaToLinearSpace => {
                (KnownExtern::MathfGammaToLinearSpace.signature(), 1)
            }
            MathfIntrinsic::LinearToGammaSpace => {
                (KnownExtern::MathfLinearToGammaSpace.signature(), 1)
            }
            MathfIntrinsic::PerlinNoise => (KnownExtern::MathfPerlinNoise.signature(), 2),
            MathfIntrinsic::PerlinNoise1D => (KnownExtern::MathfPerlinNoise1D.signature(), 1),
            MathfIntrinsic::Sign => (KnownExtern::MathfSign.signature(), 1),
            MathfIntrinsic::Round => (KnownExtern::MathfRound.signature(), 1),
            MathfIntrinsic::Abs => (KnownExtern::MathfAbsSingle.signature(), 1),
            MathfIntrinsic::Floor => (KnownExtern::MathfFloor.signature(), 1),
            MathfIntrinsic::Ceil => (KnownExtern::MathfCeil.signature(), 1),
            MathfIntrinsic::Min => (KnownExtern::MathfMin.signature(), 2),
            MathfIntrinsic::Max => (KnownExtern::MathfMaxSingleSingle.signature(), 2),
        };
        let mut scalars = Vec::with_capacity(arity);
        for argument in arguments {
            let value = argument.plain()?;
            ensure!(
                matches!(value.kind, ScalarKind::Number | ScalarKind::Single),
                "Mathf requires actual Number or Single input"
            );
            if integer_result {
                self.prove_mathf_integer(value)?;
            }
            let input = match value.kind {
                ScalarKind::Single => value,
                ScalarKind::Number => {
                    // A known constant narrows at compile time with the same
                    // round-to-nearest-even the VM applies; NaN and infinities stay
                    // runtime conversions.
                    if let Some(bits) = self.proof.known_numbers.get(&value.slot).copied()
                        && (f64::from_bits(bits) as f32).is_finite()
                        && f64::from_bits(bits).is_finite()
                    {
                        let narrowed = f64::from_bits(bits) as f32;
                        let literal = self.single_literal(narrowed);
                        scalars.push(literal);
                        continue;
                    }
                    let narrowed = self.temporary(ScalarKind::Single);
                    self.abi_extern(
                        KnownExtern::ConvertToSingle.signature(),
                        &[value.slot],
                        narrowed.slot,
                    );
                    narrowed
                }
                _ => bail!("Mathf requires actual Number or Single input"),
            };
            scalars.push(input);
        }
        if self.extern_supported.is_some()
            && KnownExtern::of(signature).is_some_and(|known| {
                known.id().class() == Class::Named(NamedType::UnityEngineMathf)
            })
        {
            self.require_implemented(signature)?;
        }
        let result = self.extern_value(signature, &scalars, intrinsic.result_kind());
        Ok(result)
    }
    fn prove_mathf_integer(&mut self, value: ScalarValue) -> Result<()> {
        let candidates = self
            .proof
            .known_numbers
            .get(&value.slot)
            .copied()
            .map(|bits| vec![bits])
            .or_else(|| self.proof.finite_numbers.get(&value.slot).cloned())
            .filter(|values| !values.is_empty());
        let Some(candidates) = candidates else {
            if self.mode.validating || self.mode.unreachable {
                self.defer_reachable(ProofRule::MathfCandidates);
                return Ok(());
            }
            return Err(crate::refusals::reject(
                crate::refusals::RuleId::MathfIntegerConversionRequiresAProvenFinite,
                format_args!(
                    "Mathf integer conversion requires a proven finite Int32-range result"
                ),
            ));
        };
        // Why a bound on the input and not on the rounded result: the rounding rule of each member
        // is not restated here, so the proof admits only inputs that every rounding of a float
        // maps into Int32 (the largest float below 2^31 is a whole number, and the next one is
        // out of range).
        const LARGEST_SAFE: f64 = 2_147_483_520.0;
        for bits in candidates {
            let narrowed = f64::from(f64::from_bits(bits) as f32);
            if !(narrowed >= f64::from(i32::MIN) && narrowed <= LARGEST_SAFE) {
                return Err(crate::refusals::reject(
                    crate::refusals::RuleId::MathfIntegerConversionResultIsOutsideThe,
                    format_args!(
                        "Mathf integer conversion result is outside the proven finite Int32 range"
                    ),
                ));
            };
        }
        Ok(())
    }
}
