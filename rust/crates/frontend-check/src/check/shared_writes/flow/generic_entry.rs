//! A followed value that becomes a type parameter's: the generic hands it out again as whatever
//! that instantiation was given, which can be wider than the value's own type.

use super::widening::Walk;
use super::*;

/// Why a limit: a type that names itself in a longer type has no last part.
const SHAPE_LIMIT: usize = 1000;

impl Flow<'_> {
    /// `node` holds the followed value under a type that writes nothing. Where that type is a
    /// type parameter of the project, the value is in an instantiation of its generic: every
    /// expression there that holds the parameter can hand it out.
    ///
    /// Answers whether `node` is to be followed all the same: a function or an object that holds
    /// the parameter further in shows the parameter, not what this instantiation put there.
    pub(super) fn enters_generic(&mut self, node: P<Node>, value: &Value) -> Result<bool, Refusal> {
        let held = element_types::type_at(self.checker, node);
        let mut narrow = value.narrow;
        let mut view = held;
        for step in &value.path {
            let Some(part) = self.part(&Value::of(view), step)? else {
                return Ok(false);
            };
            view = part.narrow;
        }
        let mut entered = Vec::new();
        narrow = self.protected(narrow);
        self.parameters_in(view, narrow, &mut HashSet::default(), &mut entered)?;
        // A value followed out of a generic is already in it, but not in another.
        entered.retain(|(parameter, _)| Some(*parameter) != value.parameter);
        let further = !value.path.is_empty() && !entered.is_empty();
        for (parameter, narrow) in entered {
            let Some(generic) = generic_of(parameter).filter(|g| self.declared.contains(g)) else {
                continue;
            };
            if !self.entered.contains(&(parameter, narrow))
                && self.is_given_wider(parameter, narrow)
                && self.entered.insert((parameter, narrow))
            {
                self.follow_held(generic, parameter, narrow, None, false)
                    .map_err(|error| error.to_string())?;
            }
        }
        Ok(further)
    }

    /// Whether an instantiation gives `parameter` a type through which `narrow` can be broken.
    /// One that names another parameter can be any.
    fn is_given_wider(&mut self, parameter: P<Type>, narrow: P<Type>) -> bool {
        let Some(record) = &self.declared.record else {
            return true;
        };
        let types: Vec<_> = record
            .given
            .iter()
            .filter(|(to, _)| *to == parameter)
            .map(|(_, given)| *given)
            .collect();
        types.into_iter().any(|given| {
            self.mentions_parameter(given)
                || Walk::strict(self.checker, self.declared).excludes(narrow, given)
                || self.differs(narrow, given)
        })
    }

    /// The type parameters that `view` puts where `narrow` has a type, with that type.
    fn parameters_in(
        &mut self,
        view: P<Type>,
        narrow: P<Type>,
        seen: &mut HashSet<(P<Type>, P<Type>)>,
        found: &mut Vec<(P<Type>, P<Type>)>,
    ) -> Result<(), Refusal> {
        let view = self.checker.get_non_nullable_type(view);
        if view.flags().intersects(TypeFlags::TypeParameter) {
            found.push((view, narrow));
            return Ok(());
        }
        if view
            .flags()
            .intersects(TypeFlags::Union | TypeFlags::Intersection)
        {
            for part in view.types().to_vec() {
                if part.flags().intersects(TypeFlags::TypeParameter) {
                    found.push((part, narrow));
                }
            }
            return Ok(());
        }
        if !seen.insert((view, narrow)) || !self.mentions_parameter(view) {
            return Ok(());
        }
        if seen.len() > SHAPE_LIMIT {
            return Err("it is held too deep in a generic type to follow".to_string());
        }
        if self.is_collection(view) {
            if let (Some(view), Some(narrow)) =
                (self.element_type(view)?, self.element_type(narrow)?)
            {
                self.parameters_in(view, narrow, seen, found)?;
            }
            return Ok(());
        }
        for property in self.checker.get_properties_of_type_exported(view).to_vec() {
            if let Some(narrow) = self.member_type(narrow, property.name()) {
                let view = element_types::symbol_type(self.checker, property);
                self.parameters_in(view, narrow, seen, found)?;
            }
        }
        Ok(())
    }
}
