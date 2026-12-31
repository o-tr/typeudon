//! What a cell costs a Number local in conversions.
//!
//! A carrier is chosen among the legal ones by the instructions its conversions add: each write
//! brings a value in the carrier its expression is produced in, and each read wants one. The
//! prices are not constants kept beside the emitters: each conversion is emitted once, with the
//! emitter that every program uses, and counted with `instruction::cost::sequence_cost`, so a
//! price follows when an emitter improves.
use super::integer::{Int32Value, UInt32Value};
use super::*;
use analysis::numeric_storage::Sites;
use std::sync::OnceLock;

/// The instructions of each conversion between a Double and an integer cell.
pub(super) struct Prices {
    int32_to_double: u64,
    double_to_int32: u64,
    uint32_to_double: u64,
}

static PRICES: OnceLock<Prices> = OnceLock::new();

impl Prices {
    /// A strict Int32 local may also save steps and compound writes, which the conversion
    /// prices omit. Keep it unless Double wins even if every recorded read needed an integer.
    /// Require a recorded read because a postfix update can supply an index all by itself.
    pub(super) fn double_saves_conversions(&self, sites: &Sites) -> bool {
        // When every real write is independently available in either carrier
        // and every reader leaves as Double, the conversion-only comparison is
        // complete. A computed write's natural carrier is not proof that the
        // computation cannot benefit from choosing the integer cell. Do not
        // credit a conversion for flexible values,
        // or pretend a Double consumer's optional integer arithmetic saves one.
        if !sites.unpriced_steps
            && sites.writes_double == 0
            && sites.writes_uint32 == 0
            && sites.writes_int32 == sites.flexible_writes
            && sites.reads_int32 == sites.double_boundary_reads
        {
            let actual = Sites {
                reads_double: sites.reads_double + sites.double_boundary_reads,
                ..Sites::default()
            };
            return self.int32_over_double(&actual, false) > 0;
        }
        if sites.reads_int32 != 0 || sites.reads_double == 0 {
            return false;
        }
        let conservative = Sites {
            reads_int32: sites.reads_double,
            reads_double: 0,
            ..*sites
        };
        self.int32_over_double(&conservative, false) > 0
    }

    /// The cost of holding a local in an Int32 cell instead of a Double, minus the cost of the
    /// Double: negative when the cell is cheaper. A `const` whose start is produced as an Int32
    /// keeps its Int32 cell beside the Double (`int32_shadow`) for the price of one conversion at
    /// the write, so its Int32 reads are free.
    pub(super) fn int32_over_double(&self, sites: &Sites, constant: bool) -> i128 {
        let cell = sites.writes_double * self.double_to_int32
            + sites.writes_uint32 * self.double_to_int32
            + sites.reads_double * self.int32_to_double;
        let mut double = sites.writes_int32 * self.int32_to_double
            + sites.writes_uint32 * self.uint32_to_double
            + sites.reads_int32 * self.double_to_int32;
        if constant && sites.writes_double == 0 && sites.writes_uint32 == 0 {
            double = sites.writes_int32 * self.int32_to_double;
        }
        i128::from(cell) - i128::from(double)
    }
}

impl Emitter<'_> {
    /// The cell of a Number field: the carrier selection chose, or the Int32 cell the zero
    /// relaxation admits when its conversions cost less than the Double (a tie keeps the Double).
    pub(super) fn field_cell(
        &self,
        facts: &ProgramFacts,
        shape: ShapeId,
        field: FieldId,
    ) -> analysis::numeric_storage::Carrier {
        use analysis::numeric_storage::Carrier;
        match facts.storage.field(shape, field) {
            Carrier::Double => match facts.storage.relaxed_field(shape, field) {
                Some(sites) if self.conversion_prices().int32_over_double(&sites, false) < 0 => {
                    Carrier::Int32
                }
                _ => Carrier::Double,
            },
            carrier => carrier,
        }
    }

    pub(super) fn conversion_prices(&self) -> &'static Prices {
        PRICES.get_or_init(|| {
            let mut scratch = self.clone();
            let int32_to_double = scratch.price(|emitter| {
                let cell = Int32Value(emitter.heap_cell("price", "SystemInt32"));
                emitter.int32_number(cell);
            });
            let double_to_int32 = scratch.price(|emitter| {
                let slot = emitter.heap_cell("price", "SystemDouble");
                let number = ScalarValue {
                    slot,
                    kind: ScalarKind::Number,
                };
                emitter.bounded_int32(number);
            });
            let uint32_to_double = scratch.price(|emitter| {
                let cell = UInt32Value(emitter.heap_cell("price", "SystemUInt32"));
                emitter.uint32_number(cell);
            });
            Prices {
                int32_to_double,
                double_to_int32,
                uint32_to_double,
            }
        })
    }

    /// The instructions `emit` appends.
    fn price(&mut self, emit: impl FnOnce(&mut Self)) -> u64 {
        let start = self.buffer.code.len();
        emit(self);
        u64::from(instruction::cost::sequence_cost(&self.buffer.code[start..]).unwrap_or(u32::MAX))
    }
}
