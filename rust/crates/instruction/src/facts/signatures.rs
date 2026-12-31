//! Queries that read the catalog about an extern the compiler names.

use typeudon_externs::{Comparison, EXACT, Scalar, Ty, entry};

/// The integer type a registered narrowing from Double converts to.
pub(crate) fn narrowing(signature: &str) -> Option<Ty> {
    let id = &entry(signature)?.id;
    EXACT.iter().find_map(|(name, _)| {
        let ty = Ty::from_heap_name(name)?;
        (id.result().ty == ty && id.is_conversion(Ty::DOUBLE, ty)).then_some(ty)
    })
}

pub(crate) fn comparison(signature: &str) -> Option<(Scalar, Comparison)> {
    entry(signature)?.id.scalar_comparison()
}

pub(crate) fn double_comparison(signature: &str) -> Option<Comparison> {
    let (scalar, comparison) = comparison(signature)?;
    (scalar == Scalar::Double).then_some(comparison)
}
