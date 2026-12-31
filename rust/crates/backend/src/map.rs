use super::*;
use crate::map_contract::{
    MapTokenSlot, projected_element, require_key_narrowing, require_receiver,
};
use typeudon_analysis::array_layout::MapArrayDescriptor;
use typeudon_analysis::fault_contracts;
use typeudon_externs::KnownExtern;

/// The cells of the record of an open Map walk.
const WALK_KEYS: i32 = 0;
const WALK_POSITION: i32 = 1;
const WALK_OUTER: i32 = 2;
const WALK_CELLS: i32 = 3;

/// The furthest any loop's position can be moved from. Beyond `Local`, every removal has to look
/// for the open walks, and with `Suspended` they are not left in the order they were opened.
pub(super) fn walk_reach(program: &Program) -> MapWalk {
    struct Find(MapWalk);
    impl typeudon_hir::visit::Visit for Find {
        fn expr(&mut self, expr: &Expr) {
            if let ExprKind::Call {
                target: CallTarget::Host(HostCall::MapLoop(_, _, walk)),
                ..
            } = expr.kind
                && walk != MapWalk::Local
                && self.0 != MapWalk::Suspended
            {
                self.0 = walk;
            }
            typeudon_hir::visit::walk_expr(self, expr);
        }
    }
    let mut find = Find(MapWalk::Local);
    typeudon_hir::visit::program(&mut find, program);
    find.0
}

impl Emitter<'_> {
    // Stable identity owns lookup storage (cell 0) and insertion order (cell 1) independently, so
    // an operation loads only the cell it reads.
    fn map_cell(
        &mut self,
        kind: MapType,
        value: Value,
        index: i32,
        native: NativeKind,
    ) -> Result<Value> {
        require_receiver(kind, value.ty)?;
        let cell = self.allocate(ValueType::native(native));
        let index = self.int32_literal(index);
        self.abi_extern(
            KnownExtern::ObjectGet.signature(),
            &[value.slot(), index.0],
            cell.slot(),
        );
        Ok(cell)
    }
    pub(super) fn map_dictionary(&mut self, kind: MapType, value: Value) -> Result<Value> {
        self.map_cell(kind, value, 0, NativeKind::Dictionary)
    }
    pub(super) fn map_keys(&mut self, kind: MapType, value: Value) -> Result<Value> {
        self.map_cell(kind, value, 1, NativeKind::List)
    }
    /// The token `null` is stored under. Why a token of another type: every other key of the table
    /// is a token of its key kind, so a token of a different type cannot equal one, and the
    /// dictionary already admits a boolean key. A boolean key takes a number token instead.
    /// The key comparison this relies on is that tokens of different `TokenType` never match as keys,
    /// including `Int(1)` against `Double(1)`; nothing re-checks it at run time.
    fn map_null_key(&mut self, key: MapValueKind) -> Result<Value> {
        if key == MapValueKind::Scalar(ScalarKind::Boolean) {
            let sentinel = self.number_literal(0.0);
            return self.native_construct(
                NativeConstructor::Token(ScalarKind::Number),
                &[sentinel.into()],
            );
        }
        let sentinel = self.literal(ScalarKind::Boolean, "false".into());
        self.native_construct(
            NativeConstructor::Token(ScalarKind::Boolean),
            &[sentinel.into()],
        )
    }
    /// The `TokenType` number of the token `null` is stored under.
    fn map_null_token_type(key: MapValueKind) -> i32 {
        if key == MapValueKind::Scalar(ScalarKind::Boolean) {
            11
        } else {
            1
        }
    }
    fn map_key_of(&mut self, kind: MapType, value: Value) -> Result<Value> {
        // Why a write refuses `undefined`: a lookup may treat it as a miss, but a key that is
        // `undefined` has no token, and its unread payload would collide with a real key.
        MapTokenSlot::Key(kind.key).require_defined(kind.null_key, value.ty)?;
        if !kind.null_key || !value.ty.null {
            return self.map_key(kind.key, value);
        }
        if value.ty.payload.is_none() {
            return self.map_null_key(kind.key);
        }
        let token = self.allocate(ValueType::native(NativeKind::Token));
        let tag = self.tag(value);
        let null = self.tag_literal(1);
        let is_null = self.tags_equal(tag, null);
        let present = self.label();
        let end = self.label();
        self.push(is_null.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(present));
        let sentinel = self.map_null_key(kind.key)?;
        self.copy(sentinel.slot(), token.slot());
        self.buffer.code.push(Instruction::Jump(end));
        self.mark(&present);
        let stored = self.map_key(kind.key, value.present())?;
        self.copy(stored.slot(), token.slot());
        self.mark(&end);
        Ok(token)
    }
    /// A key read back from the table: the reference, or `null` for the boolean token.
    pub(super) fn map_unpack_key(&mut self, kind: MapType, token: Value) -> Result<Value> {
        self.map_unpack_nullable(kind.key, kind.null_key, token)
    }
    /// A value read back from the table: the stored value, or `null` for the sentinel token.
    pub(super) fn map_unpack_value(&mut self, kind: MapType, token: Value) -> Result<Value> {
        self.map_unpack_nullable(kind.value, kind.null_value, token)
    }
    fn map_unpack_nullable(
        &mut self,
        item: MapValueKind,
        nullable: bool,
        token: Value,
    ) -> Result<Value> {
        if !nullable {
            return self.map_unpack(item, token);
        }
        let key = self.allocate(ValueType {
            null: true,
            ..item.value_type()
        });
        let (kind_number, _) =
            self.token_enum_getter(KnownExtern::DataTokenGetTokenType, &[token.slot()])?;
        let null_type = self.int32_literal(Self::map_null_token_type(item));
        let is_null = self.temporary(ScalarKind::Boolean);
        self.abi_extern(
            KnownExtern::IntEq.signature(),
            &[kind_number.0, null_type.0],
            is_null.slot,
        );
        let present = self.label();
        let end = self.label();
        self.push(is_null.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(present));
        let null_tag = self.tag_literal(1);
        self.copy(null_tag, key.tag_slot());
        self.buffer.code.push(Instruction::Jump(end));
        self.mark(&present);
        let reference = self.map_unpack(item, token)?;
        self.copy_value(reference, key)?;
        self.mark(&end);
        Ok(key)
    }
    /// A value to store: its token, or the `null` sentinel when the table's values may be null.
    fn map_value_token(
        &mut self,
        kind: MapType,
        value: Value,
        storage: Option<MapArrayDescriptor>,
    ) -> Result<Value> {
        // Why a write refuses `undefined`: a read answers `undefined` for a missing key, and an
        // out-of-bounds element read has an unread payload that would be stored as a present value.
        MapTokenSlot::Value(kind.value).require_defined(kind.null_value, value.ty)?;
        if !kind.null_value || !value.ty.null {
            return self.map_stored_token(kind.value, value, storage);
        }
        if value.ty.payload.is_none() {
            return self.map_null_key(kind.value);
        }
        let token = self.allocate(ValueType::native(NativeKind::Token));
        let tag = self.tag(value);
        let null = self.tag_literal(1);
        let is_null = self.tags_equal(tag, null);
        let present = self.label();
        let end = self.label();
        self.push(is_null.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(present));
        let sentinel = self.map_null_key(kind.value)?;
        self.copy(sentinel.slot(), token.slot());
        self.buffer.code.push(Instruction::Jump(end));
        self.mark(&present);
        let stored = self.map_token(kind.value, value.present())?;
        self.copy(stored.slot(), token.slot());
        self.mark(&end);
        Ok(token)
    }
    fn map_key(&mut self, kind: MapValueKind, value: Value) -> Result<Value> {
        let value = self.widen_stored(value, kind.value_type());
        // Only analysis of the source array can show that an element may be a hole, so this is
        // where the loop over a sparse array keeps its validation verdict, before layout fit.
        require_key_narrowing(kind, value.ty)?;
        if kind != MapValueKind::Unknown
            && value.ty != kind.value_type()
            && super::nullable::object_layouts_differ(value.ty, kind.value_type())
        {
            return Err(crate::refusals::width_subtyping(
                crate::refusals::RuleId::WidthSubtyping,
                value.ty,
                kind.value_type(),
            ));
        }
        MapTokenSlot::Key(kind).require_present(value.ty)?;
        if let MapValueKind::Scalar(scalar) = kind {
            let value = if scalar == ScalarKind::Number {
                // Why normalize -0 and not rely on the dictionary: it finds a `-0` key with `0`,
                // but keeps the first key stored, so `keys()` would yield `-0` where ECMAScript
                // yields `0`. `NaN` needs no step: a `NaN` key finds a `NaN` key, as
                // `SameValueZero` does. Why a sum: `-0 + 0` is `0` and every other key is
                // unchanged, and two lookups of one key then compute one value of one cell.
                let zero = self.number_literal(0.0);
                self.scalar_binary(BinaryOperator::Addition, value.plain()?, zero)?
                    .into()
            } else {
                value
            };
            return self.native_construct(NativeConstructor::Token(scalar), &[value]);
        }
        // Reference DataTokens compare their payloads by reference identity: no
        // projection of object fields or allocation of a replacement handle. The same
        // instance is assumed to match itself and two distinct instances not to, whatever their
        // contents; nothing re-checks it at run time.
        self.map_token(kind, value)
    }
    pub(super) fn map_unpack(&mut self, kind: MapValueKind, token: Value) -> Result<Value> {
        if kind == MapValueKind::Unknown {
            return self.map_unpack_unknown(token);
        }
        let present = self.allocate(kind.value_type());
        let (getter, output) = match kind {
            MapValueKind::Scalar(ScalarKind::Number) => ("Double", "SystemDouble"),
            MapValueKind::Scalar(ScalarKind::String) => ("String", "SystemString"),
            MapValueKind::Scalar(ScalarKind::Boolean) => ("Boolean", "SystemBoolean"),
            MapValueKind::Scalar(ScalarKind::UdonInt) => ("Int", "SystemInt32"),
            MapValueKind::Scalar(ScalarKind::UdonLong) => ("Long", "SystemInt64"),
            MapValueKind::Mixed(_)
            | MapValueKind::Object(_)
            | MapValueKind::View(_)
            | MapValueKind::Array(_)
            | MapValueKind::TypedArray(_)
            | MapValueKind::Promise => ("Reference", "SystemObject"),
            _ => {
                return Err(crate::refusals::reject(
                    crate::refusals::RuleId::InternalAMapValueKindWithNo,
                    format_args!(
                        "internal: a Map value kind with no getter reached the Map lowering; the type representation admits only number, string, boolean, udon int and long scalars, and mixed, object, view, array and typed-array values"
                    ),
                ));
            }
        };
        // Writes to this private backing store authenticate the present kind.
        self.abi_extern(
            &typeudon_externs::signature(
                "VRCSDK3DataDataToken",
                &format!("get_{}", getter),
                &[],
                output,
            ),
            &[token.slot()],
            present.slot(),
        );
        Ok(present)
    }
    pub(super) fn map_token(&mut self, kind: MapValueKind, value: Value) -> Result<Value> {
        self.map_stored_token(kind, value, None)
    }
    fn map_stored_token(
        &mut self,
        kind: MapValueKind,
        value: Value,
        storage: Option<MapArrayDescriptor>,
    ) -> Result<Value> {
        let value = self.widen_stored(value, kind.value_type());
        let value = self.adapt_mixed(value, kind.value_type())?;
        if kind != MapValueKind::Unknown
            && value.ty != kind.value_type()
            && super::nullable::object_layouts_differ(value.ty, kind.value_type())
        {
            return Err(crate::refusals::width_subtyping(
                crate::refusals::RuleId::WidthSubtyping,
                value.ty,
                kind.value_type(),
            ));
        }
        MapTokenSlot::Value(kind).require_present(value.ty)?;
        match kind {
            MapValueKind::Unknown => self.map_pack_unknown(value),
            MapValueKind::Scalar(kind) => {
                self.native_construct(NativeConstructor::Token(kind), &[value])
            }
            MapValueKind::Mixed(_) => {
                // The box is one reference, so a read returns the box that was stored.
                let token = self.allocate(ValueType::native(NativeKind::Token));
                self.abi_extern(
                    KnownExtern::DataTokenCtor.signature(),
                    &[value.slot()],
                    token.slot(),
                );
                Ok(token)
            }
            MapValueKind::View(_) => {
                // A present View retains its authenticated Ready descriptor;
                // boxing must not create a wrapper or change its identity.
                let token = self.allocate(ValueType::native(NativeKind::Token));
                self.abi_extern(
                    KnownExtern::DataTokenCtor.signature(),
                    &[value.slot()],
                    token.slot(),
                );
                Ok(token)
            }
            MapValueKind::Array(element) => {
                // A token carries the descriptor by identity, but only the pool
                // can authenticate the same flags at every projection.
                if storage.is_some() {
                    // The exact selected pool receipt already owns the physical presence
                    // cell of all its origins. A live semantic density can still be unknown;
                    // the descriptor receipt alone does not establish that value's density.
                    if value.array_density == ArrayDensity::Unknown {
                        return Err(
                            crate::refusals::RuleId::MapArrayRequiresFlaggedDescriptor.error()
                        );
                    }
                } else if element.is_reference() && value.array_density == ArrayDensity::Sparse {
                    return Err(crate::refusals::reject(
                        crate::refusals::RuleId::AnArrayThatHasHolesCannotBe,
                        format_args!(
                            "an array that has holes cannot be a Map value: the Map hands it back without saying which elements are holes, so a hole would read as null"
                        ),
                    ));
                }
                // An array is one reference; the token keeps its identity, so a read returns
                // the array that was stored and a change through either is seen by both.
                let token = self.allocate(ValueType::native(NativeKind::Token));
                self.abi_extern(
                    KnownExtern::DataTokenCtor.signature(),
                    &[value.slot()],
                    token.slot(),
                );
                Ok(token)
            }
            MapValueKind::TypedArray(_) | MapValueKind::Promise => {
                // A typed array and a Promise cell are one reference each; the token keeps its
                // identity, so a read returns what was stored.
                let token = self.allocate(ValueType::native(NativeKind::Token));
                self.abi_extern(
                    KnownExtern::DataTokenCtor.signature(),
                    &[value.slot()],
                    token.slot(),
                );
                Ok(token)
            }
            MapValueKind::Object(shape) => {
                // Authenticate a Ready handle; annotations cannot re-layout
                // records or expose an initializing receiver through a Map.
                let object = self.handle_from_value(value, shape)?;
                let token = self.allocate(ValueType::native(NativeKind::Token));
                self.abi_extern(
                    KnownExtern::DataTokenCtor.signature(),
                    &[object.slot],
                    token.slot(),
                );
                Ok(token)
            }
        }
    }
    fn map_pack_unknown(&mut self, value: Value) -> Result<Value> {
        let value = self.adapt_opaque(value, ValueType::UNKNOWN)?;
        // The dictionary owns an immutable snapshot of both slots. Storing only
        // the opaque payload would collapse stored null/undefined into absence.
        let envelope = self.object_slot();
        let size = self.int32_literal(2);
        self.abi_extern(KnownExtern::ObjectCtor.signature(), &[size.0], envelope);
        let tag = self.tag(value);
        let tag_index = self.int32_literal(1);
        self.push(envelope);
        self.push(tag_index.0);
        self.push(tag);
        self.buffer.code.push(Instruction::Extern(
            KnownExtern::ObjectSet.signature().into(),
            3,
        ));
        if let Some(payload) = value.payload {
            let end = self.label();
            self.branch_if_absent(value, end);
            let payload_index = self.int32_literal(0);
            self.push(envelope);
            self.push(payload_index.0);
            self.push(payload);
            self.buffer.code.push(Instruction::Extern(
                KnownExtern::ObjectSet.signature().into(),
                3,
            ));
            self.mark(&end);
        }
        let token = self.allocate(ValueType::native(NativeKind::Token));
        self.abi_extern(
            KnownExtern::DataTokenCtor.signature(),
            &[envelope],
            token.slot(),
        );
        Ok(token)
    }
    fn map_unpack_unknown(&mut self, token: Value) -> Result<Value> {
        let envelope = self.object_slot();
        self.abi_extern(
            KnownExtern::DataTokenGetReference.signature(),
            &[token.slot()],
            envelope,
        );
        let value = self.allocate(ValueType::UNKNOWN);
        let tag_index = self.int32_literal(1);
        self.abi_extern(
            KnownExtern::ObjectGet.signature(),
            &[envelope, tag_index.0],
            value.tag_slot(),
        );
        let end = self.label();
        self.branch_if_absent(value, end);
        let payload_index = self.int32_literal(0);
        self.abi_extern(
            KnownExtern::ObjectGet.signature(),
            &[envelope, payload_index.0],
            value.slot(),
        );
        self.mark(&end);
        Ok(value)
    }
    pub(super) fn map_construct(&mut self, kind: MapType) -> Result<Value> {
        let dictionary = self.native_construct(NativeConstructor::Dictionary, &[])?;
        let keys = self.native_construct(NativeConstructor::List, &[])?;
        let value = self.allocate(ValueType::map(kind));
        let length = self.int32_literal(2);
        self.abi_extern(
            KnownExtern::ObjectCtor.signature(),
            &[length.0],
            value.slot(),
        );
        for (index, cell) in [dictionary, keys].into_iter().enumerate() {
            let index = self.int32_literal(index as i32);
            self.push(value.slot());
            self.push(index.0);
            self.push(cell.slot());
            self.buffer.code.push(Instruction::Extern(
                KnownExtern::ObjectSet.signature().into(),
                3,
            ));
        }
        Ok(value)
    }
    /// Jumps to `skip` unless the two key lists are the same object, which is how a delete tells
    /// the Map a loop walks from another Map of the same type.
    fn jump_unless_same_keys(&mut self, own: SlotId, walked: SlotId, skip: LabelId) {
        let same = self.temporary(ScalarKind::Boolean);
        self.abi_extern(
            KnownExtern::ReferenceEquals.signature(),
            &[own, walked],
            same.slot,
        );
        self.push(same.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(skip));
    }
    fn map_walk_cell(&mut self, record: SlotId, cell: i32, output: SlotId) {
        let cell = self.int32_literal(cell);
        self.abi_extern(
            KnownExtern::ObjectGet.signature(),
            &[record, cell.0],
            output,
        );
    }
    fn set_map_walk_cell(&mut self, record: SlotId, cell: i32, value: SlotId) {
        let cell = self.int32_literal(cell);
        self.abi_void(KnownExtern::ObjectSet.signature(), &[record, cell.0, value]);
    }
    /// Links a record `[key list, position, next older record]` for a loop whose position can be
    /// moved from outside its body. Why a list of records and not a cell per loop: a recursive call enters the same loop
    /// again while the outer walk is still open.
    pub(super) fn open_map_walk(&mut self, keys: SlotId) -> Result<SlotId> {
        let head = self
            .map_walk_head
            .expect("a marked Map loop has a walk list");
        let record = self.object_slot();
        let size = self.int32_literal(WALK_CELLS);
        self.abi_extern(KnownExtern::ObjectCtor.signature(), &[size.0], record);
        let start = self.int32_literal(0);
        self.set_map_walk_cell(record, WALK_KEYS, keys);
        self.set_map_walk_cell(record, WALK_POSITION, start.0);
        self.set_map_walk_cell(record, WALK_OUTER, head);
        self.copy(record, head);
        Ok(record)
    }
    /// Unlinks the walks of `walks`, the enclosing ones being left, outermost first.
    pub(super) fn close_map_walks(&mut self, walks: &[SlotId]) {
        let Some(&outermost) = walks.first() else {
            return;
        };
        let head = self
            .map_walk_head
            .expect("a marked Map loop has a walk list");
        if !self.map_walks_interleave {
            // They nest, so this also drops every walk opened inside the outermost.
            self.map_walk_cell(outermost, WALK_OUTER, head);
            return;
        }
        for &record in walks {
            self.unlink_map_walk(head, record);
        }
    }
    /// Removes `record` from wherever it is in the list, if it is there.
    fn unlink_map_walk(&mut self, head: SlotId, record: SlotId) {
        let (search, found_later, end) = (self.label(), self.label(), self.label());
        let at_head = self.temporary(ScalarKind::Boolean);
        self.abi_extern(
            KnownExtern::ReferenceEquals.signature(),
            &[head, record],
            at_head.slot,
        );
        self.push(at_head.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(search));
        self.map_walk_cell(record, WALK_OUTER, head);
        self.buffer.code.push(Instruction::Jump(end));
        self.mark(&search);
        let newer = self.object_slot();
        self.copy(head, newer);
        let older = self.object_slot();
        let null = self.null_object();
        let step = self.label();
        self.mark(&step);
        let done = self.temporary(ScalarKind::Boolean);
        self.abi_extern(
            KnownExtern::ReferenceEquals.signature(),
            &[newer, null],
            done.slot,
        );
        let walk = self.label();
        self.push(done.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(walk));
        self.buffer.code.push(Instruction::Jump(end));
        self.mark(&walk);
        self.map_walk_cell(newer, WALK_OUTER, older);
        let found = self.temporary(ScalarKind::Boolean);
        self.abi_extern(
            KnownExtern::ReferenceEquals.signature(),
            &[older, record],
            found.slot,
        );
        self.push(found.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(found_later));
        let rest = self.object_slot();
        self.map_walk_cell(record, WALK_OUTER, rest);
        self.set_map_walk_cell(newer, WALK_OUTER, rest);
        self.buffer.code.push(Instruction::Jump(end));
        self.mark(&found_later);
        self.copy(older, newer);
        self.buffer.code.push(Instruction::Jump(step));
        self.mark(&end);
    }
    pub(super) fn read_map_walk_position(&mut self, record: SlotId, position: SlotId) {
        self.map_walk_cell(record, WALK_POSITION, position);
    }
    pub(super) fn write_map_walk_position(&mut self, record: SlotId, position: SlotId) {
        self.set_map_walk_cell(record, WALK_POSITION, position);
    }
    /// Keeps every open walk of `keys` on the same next key after the entry at `removed` left it,
    /// or restarts it at the front after a `clear`.
    fn move_map_walks(&mut self, keys: SlotId, removed: Option<SlotId>) {
        let Some(head) = self.map_walk_head else {
            return;
        };
        let record = self.object_slot();
        self.copy(head, record);
        let null = self.null_object();
        let (next, step, end) = (self.label(), self.label(), self.label());
        self.mark(&next);
        let done = self.temporary(ScalarKind::Boolean);
        self.abi_extern(
            KnownExtern::ReferenceEquals.signature(),
            &[record, null],
            done.slot,
        );
        let walk = self.label();
        self.push(done.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(walk));
        self.buffer.code.push(Instruction::Jump(end));
        self.mark(&walk);
        let walked = self.allocate(ValueType::native(NativeKind::List));
        self.map_walk_cell(record, WALK_KEYS, walked.slot());
        self.jump_unless_same_keys(keys, walked.slot(), step);
        match removed {
            None => {
                let restart = self.int32_literal(-1);
                self.set_map_walk_cell(record, WALK_POSITION, restart.0);
            }
            Some(removed) => {
                let position = self.int32_temporary();
                self.read_map_walk_position(record, position.0);
                let passed = self.temporary(ScalarKind::Boolean);
                self.abi_extern(
                    KnownExtern::Int32LessThanOrEqual.signature(),
                    &[removed, position.0],
                    passed.slot,
                );
                self.push(passed.slot);
                self.buffer.code.push(Instruction::JumpIfFalse(step));
                let one = self.int32_literal(1);
                self.abi_extern(
                    KnownExtern::IntSub.signature(),
                    &[position.0, one.0],
                    position.0,
                );
                self.write_map_walk_position(record, position.0);
            }
        }
        self.mark(&step);
        let outer = self.object_slot();
        self.map_walk_cell(record, WALK_OUTER, outer);
        self.copy(outer, record);
        self.buffer.code.push(Instruction::Jump(next));
        self.mark(&end);
    }
    pub(super) fn map_size(&mut self, kind: MapType, value: Value) -> Result<Value> {
        let dictionary = self.map_dictionary(kind, value)?;
        let count = self.native_member(NativeMember::DictionaryCount, dictionary)?;
        self.number_from_udon_int(count).map(Into::into)
    }
    pub(super) fn map_call(
        &mut self,
        kind: MapType,
        op: MapMember,
        value: Value,
        arguments: &[Value],
        storage: Option<MapArrayDescriptor>,
    ) -> Result<Option<Value>> {
        ensure!(
            fault_contracts::host_takes(HostCall::Map(kind, op), arguments.len()),
            "Map method arity mismatch"
        );
        // Ahead of the dictionary read, which the present-key call makes itself.
        if matches!(op, MapMember::Has | MapMember::Get | MapMember::Delete)
            && fault_contracts::lookup_may_miss(kind, arguments[0].ty)
        {
            return self.map_lookup_maybe_absent(kind, op, value, arguments[0], storage);
        }
        let dictionary = self.map_dictionary(kind, value)?;
        if op == MapMember::Clear {
            let keys = self.map_keys(kind, value)?;
            for (receiver, ty) in [(dictionary, "DataDictionary"), (keys, "DataList")] {
                self.push(receiver.slot());
                self.buffer.code.push(Instruction::Extern(
                    typeudon_externs::signature(
                        &format!("VRCSDK3Data{}", ty),
                        "Clear",
                        &[],
                        "SystemVoid",
                    )
                    .into(),
                    1,
                ));
            }
            // A loop over this map restarts at the front, as the next key it visits is the first
            // one that is added after the clear.
            let restart = self.int32_literal(-1);
            for walk in self.control.live_map_loops.clone() {
                let skip = self.label();
                self.jump_unless_same_keys(keys.slot(), walk.keys, skip);
                self.copy(restart.0, walk.index);
                self.mark(&skip);
            }
            self.move_map_walks(keys.slot(), None);
            return Ok(None);
        }
        let key = self.map_key_of(kind, arguments[0])?;
        match op {
            MapMember::Set => {
                let keys = self.map_keys(kind, value)?;
                let item = self.map_value_token(kind, arguments[1], storage)?;
                let has = self
                    .native_call(NativeMember::DictionaryContainsKey, dictionary, &[key])?
                    .unwrap()
                    .plain()?;
                let append = self.label();
                let end = self.label();
                self.push(has.slot);
                self.buffer.code.push(Instruction::JumpIfFalse(append));
                self.buffer.code.push(Instruction::Jump(end));
                self.mark(&append);
                self.native_call(NativeMember::ListAdd, keys, &[key])?;
                self.mark(&end);
                self.native_call(NativeMember::DictionarySetValue, dictionary, &[key, item])?;
                Ok(Some(value))
            }
            MapMember::Has => {
                self.native_call(NativeMember::DictionaryContainsKey, dictionary, &[key])
            }
            MapMember::Delete => {
                let keys = self.map_keys(kind, value)?;
                let removed = self
                    .native_call(NativeMember::DictionaryRemove, dictionary, &[key])?
                    .unwrap();
                let end = self.label();
                self.push(removed.plain()?.slot);
                self.buffer.code.push(Instruction::JumpIfFalse(end));
                if self.control.live_map_loops.is_empty() && self.map_walk_head.is_none() {
                    self.native_call(NativeMember::ListRemove, keys, &[key])?;
                } else {
                    // The entries after the removed one move down by one, so a loop that has
                    // reached or passed it steps back to keep the next key it visits the same.
                    let position = self
                        .native_call(NativeMember::ListIndexOf, keys, &[key])?
                        .unwrap()
                        .plain()?;
                    self.native_call(NativeMember::ListRemoveAt, keys, &[position.into()])?;
                    let one = self.int32_literal(1);
                    for walk in self.control.live_map_loops.clone() {
                        let skip = self.label();
                        self.jump_unless_same_keys(keys.slot(), walk.keys, skip);
                        let passed = self.temporary(ScalarKind::Boolean);
                        self.abi_extern(
                            KnownExtern::Int32LessThanOrEqual.signature(),
                            &[position.slot, walk.index],
                            passed.slot,
                        );
                        self.push(passed.slot);
                        self.buffer.code.push(Instruction::JumpIfFalse(skip));
                        self.abi_extern(
                            KnownExtern::IntSub.signature(),
                            &[walk.index, one.0],
                            walk.index,
                        );
                        self.mark(&skip);
                    }
                    self.move_map_walks(keys.slot(), Some(position.slot));
                }
                self.mark(&end);
                Ok(Some(removed))
            }
            MapMember::Get => {
                let result = map_result(
                    self.allocate(kind.value_type().join(ValueType::UNDEFINED)?),
                    storage,
                );
                // A shared function may execute this read repeatedly. Reset the
                // absence tag at runtime, not only in the heap initializer.
                self.copy_value(Value::absent(ValueType::UNDEFINED), result)?;
                let has = self
                    .native_call(NativeMember::DictionaryContainsKey, dictionary, &[key])?
                    .unwrap()
                    .plain()?;
                let end = self.label();
                self.push(has.slot);
                self.buffer.code.push(Instruction::JumpIfFalse(end));
                let token = self
                    .native_call(NativeMember::DictionaryGetItem, dictionary, &[key])?
                    .unwrap();
                let present = map_result(self.map_unpack_value(kind, token)?, storage);
                self.copy_value(present, result)?;
                self.mark(&end);
                Ok(Some(result))
            }
            MapMember::GetPresent => {
                // The key was listed by the entry loop and is read before the body runs, so it is
                // present and no containment test or absence case is needed.
                let token = self
                    .native_call(NativeMember::DictionaryGetItem, dictionary, &[key])?
                    .unwrap();
                Ok(Some(map_result(
                    self.map_unpack_value(kind, token)?,
                    storage,
                )))
            }
            MapMember::Clear => unreachable!(),
        }
    }
    /// `has`, `get` and `delete` with a key that may be null or undefined. No key type includes
    /// either and an insertion refuses such a key, so an absent key is never an entry: the lookup
    /// answers as a miss without reaching the dictionary, whose token has no absent form.
    fn map_lookup_maybe_absent(
        &mut self,
        kind: MapType,
        op: MapMember,
        value: Value,
        key: Value,
        storage: Option<MapArrayDescriptor>,
    ) -> Result<Option<Value>> {
        let result = if op == MapMember::Get {
            let result = map_result(
                self.allocate(kind.value_type().join(ValueType::UNDEFINED)?),
                storage,
            );
            self.copy_value(Value::absent(ValueType::UNDEFINED), result)?;
            result
        } else {
            let result = self.temporary(ScalarKind::Boolean);
            let miss = self.literal(ScalarKind::Boolean, "false".into());
            self.copy(miss.slot, result.slot);
            result.into()
        };
        let end = self.label();
        // Why `null` passes on: it is a key of this table, and only `undefined` is a miss.
        let key = if kind.null_key {
            if key.ty.undefined {
                let tag = self.tag(key);
                let undefined = self.tag_literal(2);
                let is_undefined = self.tags_equal(tag, undefined);
                let lookup = self.label();
                self.push(is_undefined.slot);
                self.buffer.code.push(Instruction::JumpIfFalse(lookup));
                self.buffer.code.push(Instruction::Jump(end));
                self.mark(&lookup);
            }
            Value {
                ty: ValueType {
                    undefined: false,
                    ..key.ty
                },
                ..key
            }
        } else {
            self.branch_if_absent(key, end);
            key.present()
        };
        let found = self.map_call(kind, op, value, &[key], storage)?.unwrap();
        self.copy_value(found, result)?;
        self.mark(&end);
        Ok(Some(result))
    }
    pub(super) fn map_first_key(&mut self, kind: MapType, value: Value) -> Result<Value> {
        let keys = self.map_keys(kind, value)?;
        let result = self.allocate(kind.key_type().join(ValueType::UNDEFINED)?);
        // Shared frames reuse slots: a later empty read must clear a prior hit.
        self.copy_value(Value::absent(ValueType::UNDEFINED), result)?;
        let count = self.native_member(NativeMember::ListCount, keys)?.plain()?;
        let zero = self.int32_literal(0);
        let has_key = self.temporary(ScalarKind::Boolean);
        self.abi_extern(
            KnownExtern::IntGreater.signature(),
            &[count.slot, zero.0],
            has_key.slot,
        );
        let end = self.label();
        self.push(has_key.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(end));
        let token = self
            .native_call(
                NativeMember::ListGetItem,
                keys,
                &[ScalarValue {
                    slot: zero.0,
                    kind: ScalarKind::UdonInt,
                }
                .into()],
            )?
            .unwrap();
        let present = self.map_unpack_key(kind, token)?;
        self.copy_value(present, result)?;
        self.mark(&end);
        Ok(result)
    }
    pub(super) fn map_to_array(
        &mut self,
        kind: MapType,
        projection: MapProjection,
        value: Value,
        density: ArrayDensity,
    ) -> Result<Value> {
        let keys = self.map_keys(kind, value)?;
        // Only a values projection reads the dictionary.
        let dictionary = match projection {
            MapProjection::Keys => None,
            MapProjection::Values => Some(self.map_dictionary(kind, value)?),
        };
        let element = projected_element(kind, projection)?;
        // A null-holed array keeps its unset flags as stored nulls, so it always
        // keeps the sparse storage layout of the checked array it materializes.
        let density = if element.null_holes() {
            ArrayDensity::Sparse
        } else {
            density
        };
        let result = self.array_literal(element, &[], density)?;
        let count = self.native_member(NativeMember::ListCount, keys)?.plain()?;
        let index = self.temporary(ScalarKind::UdonInt);
        let zero = self.int32_literal(0);
        let one = self.int32_literal(1);
        self.copy(zero.0, index.slot);
        let next = self.label();
        let end = self.label();
        self.mark(&next);
        let more = self.temporary(ScalarKind::Boolean);
        self.abi_extern(
            KnownExtern::IntLess.signature(),
            &[index.slot, count.slot],
            more.slot,
        );
        self.push(more.slot);
        self.buffer.code.push(Instruction::JumpIfFalse(end));
        let key = self
            .native_call(NativeMember::ListGetItem, keys, &[index.into()])?
            .unwrap();
        let token = match dictionary {
            None => key,
            Some(dictionary) => self
                .native_call(NativeMember::DictionaryGetItem, dictionary, &[key])?
                .unwrap(),
        };
        let item = match projection {
            MapProjection::Keys => self.map_unpack_key(kind, token)?,
            MapProjection::Values => self.map_unpack_value(kind, token)?,
        };
        self.array_push(result, &[item])?;
        self.abi_extern(
            KnownExtern::IntAdd.signature(),
            &[index.slot, one.0],
            index.slot,
        );
        self.buffer.code.push(Instruction::Jump(next));
        self.mark(&end);
        // Immediate consumption only: no mapper/user code can interleave with
        // traversal. This is not a representation for escaped/live iterators.
        // No minimum length is inferred from the Map's mutable contents.
        Ok(result)
    }
}

/// Only the payload has a storage class. The outer tag still records a miss.
fn map_result(mut value: Value, storage: Option<MapArrayDescriptor>) -> Value {
    if storage.is_some() {
        value.array_density = ArrayDensity::Sparse;
    }
    value
}
