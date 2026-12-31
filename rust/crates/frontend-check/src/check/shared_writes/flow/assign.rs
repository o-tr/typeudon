//! `Object.assign` stores its sources' members in the target. Its type parameters take each
//! source as it is, so no contextual type says that the target's member is wider.

use super::widening::Walk;
use super::*;
use crate::check::value_flow::{self, Origin, origin};
use tsrs_ast::Symbol;

impl Flow<'_> {
    pub(in super::super) fn follow_assign(&mut self, call: P<Node>) -> Result<()> {
        if !self.calls_static(call, "ObjectConstructor", "assign") {
            return Ok(());
        }
        let arguments = call.arguments().to_vec();
        let Some((&target, sources)) = arguments.split_first() else {
            return Ok(());
        };
        let into = self.checker.get_type_at_location(target);
        let into = self.checker.get_non_nullable_type(into);
        // The result is typed by the sources too, and is the target itself. Where another holds
        // the target, what it claims of a copied property lasts only until that holder writes.
        let used = value_flow::unwrapped(call)
            .parent()
            .is_some_and(|parent| parent.kind() != Kind::ExpressionStatement);
        let claim = (used && unwrapped(target).kind() != Kind::ObjectLiteralExpression)
            .then(|| self.checker.get_type_at_location(call));
        for &source in sources {
            // Why each member: the target can be any of them.
            for into in self.arms(into) {
                if let Err(reason) = self.assigned_from(into, target, source, claim) {
                    return Err(refusal(source, &reason));
                }
            }
            self.drain(source)?;
        }
        Ok(())
    }

    fn assigned_from(
        &mut self,
        into: P<Type>,
        target: P<Node>,
        source: P<Node>,
        claim: Option<P<Type>>,
    ) -> Result<(), Refusal> {
        if source.kind() == Kind::SpreadElement {
            return Err(unfollowed(source));
        }
        let from = self.checker.get_type_at_location(source);
        let from = self.checker.get_non_nullable_type(from);
        if self.is_collection(into) {
            if let (Some(narrow), Some(taken)) =
                (self.element_type(from)?, self.element_type(into)?)
                && self.differs(narrow, taken)
            {
                return self.stored_in(target, &Value::of(narrow).within(Step::Element));
            }
            return Ok(());
        }
        for property in self.checker.get_properties_of_type_exported(from).to_vec() {
            let Some(taken) = self.member_type(into, property.name()) else {
                continue;
            };
            let narrow = element_types::symbol_type(self.checker, property);
            // The library declares the parameters apart, so nothing holds a source to the target:
            // a property can be given a value its type excludes. Such a value also collapses the
            // type of the result to `never`, which claims nothing of the other properties.
            let written = written_value(source, property);
            if !self.fits(narrow, written, taken) {
                return Err(format!(
                    "`Object.assign` gives `{}` a value that its type excludes",
                    property.name()
                ));
            }
            let claimed = claim.and_then(|claim| self.member_type(claim, property.name()));
            if claimed.is_some_and(|claimed| {
                Walk::strict(self.checker, self.declared).held_as(claimed, taken)
            }) {
                return Err(format!(
                    "the result of `Object.assign` says `{}` keeps a type that its target does not",
                    property.name()
                ));
            }
            if self.differs(narrow, taken) {
                self.assigned_member(Some(into), property.name(), &Value::of(narrow))?;
            }
        }
        Ok(())
    }

    /// Whether `taken` holds every value of type `given`, or of the expression `written` that
    /// gives it.
    fn fits(&mut self, given: P<Type>, written: Option<P<Node>>, taken: P<Type>) -> bool {
        let mut walk = Walk::strict(self.checker, self.declared);
        match written {
            Some(written) => !walk.receives_argument(taken, written),
            None => {
                !walk.receives_stored(taken, given, false)
                    && self.checker.is_type_assignable_to_exported(given, taken)
            }
        }
    }
}

/// The expression that gives `property` of the source literal `source`.
fn written_value(source: P<Node>, property: P<Symbol>) -> Option<P<Node>> {
    let source = unwrapped(source);
    if source.kind() != Kind::ObjectLiteralExpression {
        return None;
    }
    let declaration = property.declarations().first().copied()?;
    match declaration.kind() {
        Kind::PropertyAssignment => Some(declaration.as_property_assignment().initializer()),
        Kind::ShorthandPropertyAssignment => Some(declaration),
        _ => None,
    }
}

/// The expression whose value `node` hands on.
fn unwrapped(mut node: P<Node>) -> P<Node> {
    while let Origin::Wraps(inner) = origin(node) {
        node = inner;
    }
    node
}
