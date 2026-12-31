//! Requests and answers shared by the lowering and the receiver-specific record key-order proof.
//! A request names the generated observation helper whose every call is an observation of a
//! closed record; the answer is the candidate enumeration order of that record's declared keys.
use crate::{FieldId, FunctionId, ShapeId};

/// One declared field of the observed record shape.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RecordOrderField {
    pub id: FieldId,
    pub name: String,
    pub optional: bool,
}

/// What an observation helper asks about its receiver.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RecordOrderQuery {
    /// Own-key order of a checked class instance, initialized in declared field order.
    ClassKeys,
    /// `Object.keys`, `for...in` or a JSON record writer: own-key listing order.
    Keys { for_in: bool },
    /// `'key' in object`: the receiver must be a closed tracked record, presence is read at run time.
    Presence { name: String },
}

/// One generated helper whose call sites observe the order or presence of a record.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RecordOrderRequest {
    pub helper: FunctionId,
    pub shape: ShapeId,
    pub fields: Vec<RecordOrderField>,
    pub query: RecordOrderQuery,
}

/// The proved observation order reached by every call to the helper.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RecordOrderResult {
    /// Every declared field in an order that agrees with every path's own-key enumeration.
    Keys(Vec<FieldId>),
    /// The receiver is a closed tracked record of the requested shape on every path.
    Presence,
}
