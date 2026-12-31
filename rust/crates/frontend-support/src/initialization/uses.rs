use super::*;

pub(super) struct Uses<'s> {
    pub(super) scoping: &'s Scoping,
    pub(super) symbol: SymbolId,
    pub(super) references: usize,
    pub(super) reads: usize,
    pub(super) writes: bool,
    pub(super) capture: bool,
    pub(super) nested: usize,
}
impl<'a> Visit<'a> for Uses<'_> {
    fn visit_identifier_reference(&mut self, identifier: &IdentifierReference<'a>) {
        let Some(id) = identifier.reference_id.get() else {
            return;
        };
        let reference = self.scoping.get_reference(id);
        if reference.symbol_id() == Some(self.symbol) && reference.is_value() {
            self.references += 1;
            self.reads += usize::from(reference.is_read());
            self.writes |= reference.is_write();
            self.capture |= self.nested > 0;
        }
    }
    fn visit_function(&mut self, function: &Function<'a>, flags: ScopeFlags) {
        self.nested += 1;
        walk::walk_function(self, function, flags);
        self.nested -= 1;
    }
    fn visit_class(&mut self, class: &Class<'a>) {
        self.nested += 1;
        walk::walk_class(self, class);
        self.nested -= 1;
    }
    fn visit_arrow_function_expression(&mut self, function: &ArrowFunctionExpression<'a>) {
        self.nested += 1;
        walk::walk_arrow_function_expression(self, function);
        self.nested -= 1;
    }
}
