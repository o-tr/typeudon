//! The part of this module that registration needs on top of `typeudon_frontend_check`.

use super::*;
pub(crate) use typeudon_frontend_check::check::registration::host_methods::authenticated_log_method;

impl Registration<'_> {
    /// A call of `UdonArray.empty`, by the declaration the callee resolves to.
    pub(super) fn register_udon_array_empty_call(&mut self, call: &ResolvedMemberCall) {
        let Some(declaration) = call.signature.declaration() else {
            return;
        };
        let seeds = &self.host.core.udon_array_empty;
        let member = &call.member;
        if !seeds.contains(&declaration)
            || !member.symbol(&mut *self.checker).is_some_and(|symbol| {
                symbol
                    .declarations()
                    .iter()
                    .all(|declared| seeds.contains(declared))
            })
        {
            return;
        }
        let Some(site) = crate::site::Site::of_tsrs(self.input.text, member.name()) else {
            return;
        };
        self.checked.host_calls.udon_array_empty_calls.insert(site);
    }
    /// A call of a method that `Debug` or `console` declares to write a log line, by the declaration
    /// the callee resolves to.
    pub(super) fn register_log_call(&mut self, call: &ResolvedMemberCall) {
        let member = &call.member;
        let Some(method) =
            authenticated_log_method(self.checker, self.host, member, call.signature)
        else {
            return;
        };
        let Some(site) = crate::site::Site::of_tsrs(self.input.text, member.name()) else {
            return;
        };
        self.checked.host_calls.log_calls.insert(site, method);
    }
}
