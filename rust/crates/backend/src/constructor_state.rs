//! The state of the object a constructor body is building, at the point being emitted. It is read
//! from `analysis::constructor_flow` around each statement and expression, so no branch, loop or
//! handler of the emitter joins states itself.
use super::*;
use analysis::constructor_flow::{State, constructor_flow};

impl Emitter<'_> {
    /// Solves the body of the constructor being emitted from the state its field initializers
    /// and parameters left, and returns the state where the body runs off its end.
    pub(super) fn start_constructor_body(&mut self, method: &Function) -> Option<Option<State>> {
        let readiness = self.storage.readiness.as_mut()?;
        let fields = method.object_fields.as_deref()?;
        readiness.body_started = true;
        let entry = State {
            assigned: readiness
                .initialized
                .iter()
                .map(|&index| fields[index].identity)
                .collect(),
            published: readiness.published,
            held: self.storage.held_receiver.is_some(),
            receiver_phase: Default::default(),
        };
        let (flow, end) = constructor_flow(&self.program.functions, fields, &method.body, entry);
        readiness.flow = Some(std::sync::Arc::new(flow));
        Some(end)
    }
    pub(super) fn end_constructor_body(&mut self, end: Option<Option<State>>) {
        if let Some(end) = end {
            self.take_state(Some(end.as_ref()));
        }
    }
    pub(super) fn enter_statement(&mut self, id: StmtId) {
        self.with_flow(|flow| flow.before_statement(id));
    }
    pub(super) fn leave_statement(&mut self, id: StmtId) {
        self.with_flow(|flow| flow.after_statement(id));
    }
    pub(super) fn enter_expression(&mut self, id: ExprId) {
        self.with_flow(|flow| flow.before_expression(id));
    }
    pub(super) fn leave_expression(&mut self, id: ExprId) {
        self.with_flow(|flow| flow.after_expression(id));
    }
    fn with_flow(
        &mut self,
        point: impl FnOnce(&analysis::constructor_flow::ConstructorFlow) -> Option<Option<&State>>,
    ) {
        let Some(flow) = self
            .storage
            .readiness
            .as_ref()
            .and_then(|readiness| readiness.flow.clone())
        else {
            return;
        };
        self.take_state(point(&flow));
    }
    /// `None` is code the body does not hold, which keeps the state around it, and
    /// `Some(None)` a point that no path reaches.
    fn take_state(&mut self, state: Option<Option<&State>>) {
        let (Some(readiness), Some(state)) = (&self.storage.readiness, state) else {
            return;
        };
        let initialized = state.map(|state| {
            let fields = self.methods[&readiness.constructor]
                .object_fields
                .as_ref()
                .expect("constructor fields");
            let initialized = fields
                .iter()
                .enumerate()
                .filter(|(_, field)| state.assigned.contains(&field.identity))
                .map(|(index, _)| index)
                .collect();
            // A function value that holds the object was handed it before the store.
            (
                initialized,
                state.published || self.storage.held_receiver.is_some(),
            )
        });
        let readiness = self.storage.readiness.as_mut().expect("checked above");
        readiness.live = initialized.is_some();
        if let Some((initialized, published)) = initialized {
            readiness.initialized = initialized;
            readiness.published = published;
        }
    }
}
