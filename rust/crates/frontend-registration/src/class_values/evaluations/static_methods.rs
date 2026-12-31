//! Direct static methods of a nonescaping class share its selected runtime
//! record. The original checked member/call receipts authenticate every own
//! receiver observation before it becomes the ordinary record method receiver.
use super::*;
use crate::check::{called_method_declarations, closed_method_declarations};

type Member = (u32, u32);

fn member(span: Span) -> Member {
    (span.start, span.end)
}

#[derive(Default)]
pub(super) struct Methods {
    pub closed: bool,
    pub declarations: HashSet<Member>,
    /// Static methods whose bodies observe no dynamic `this`, so a detached
    /// value can be called with only the selected lexical evaluation.
    pub receiver_free: HashSet<Member>,
    this_fields: Vec<Member>,
    this_calls: HashMap<Member, Member>,
}

impl Methods {
    fn of(entry: LocalClass<'_>, scoping: &Scoping) -> Option<Self> {
        let mut result = Self::default();
        let class = entry.id.symbol_id.get()?;
        for element in &entry.class.body.body {
            let ClassElement::MethodDefinition(method) = element else {
                continue;
            };
            if !method.r#static {
                continue;
            }
            let key = ordinary_method(method)?;
            if method.value.type_parameters.is_some()
                || super::super::FUNCTION_MEMBERS.contains(&key.name.as_str())
            {
                return None;
            }
            let mut receiver = Receiver {
                allow_this: true,
                ..Receiver::default()
            };
            walk::walk_function(
                &mut receiver,
                &method.value,
                oxc_semantic::ScopeFlags::Function,
            );
            if receiver.found {
                return None;
            }
            let mut body = MethodBody {
                class,
                scoping,
                methods: &mut result,
                invalid: false,
                uses_this: false,
            };
            walk::walk_function(&mut body, &method.value, oxc_semantic::ScopeFlags::Function);
            if body.invalid {
                return None;
            }
            if !body.uses_this {
                result.receiver_free.insert(member(key.span));
            }
            result.declarations.insert(member(key.span));
        }
        Some(result)
    }

    pub fn proved_this(&self, fields: &HashSet<Member>, proofs: &Proofs) -> bool {
        self.this_fields.iter().all(|property| {
            proofs
                .this_fields
                .get(property)
                .is_some_and(|declaration| fields.contains(declaration))
                || proofs
                    .this_calls
                    .get(property)
                    .is_some_and(|declaration| self.declarations.contains(declaration))
        })
    }
}

struct MethodBody<'s, 'm> {
    class: super::super::SymbolId,
    scoping: &'s Scoping,
    methods: &'m mut Methods,
    invalid: bool,
    uses_this: bool,
}

impl<'a> Visit<'a> for MethodBody<'_, '_> {
    fn visit_static_member_expression(&mut self, access: &StaticMemberExpression<'a>) {
        if let Expression::ThisExpression(_) = access.object.get_inner_expression() {
            self.uses_this = true;
            self.invalid |= access.optional;
            self.methods.this_fields.push(member(access.property.span));
            return;
        }
        if let Some(id) = name(&access.object)
            && let Some(reference) = id.reference_id.get()
            && self.scoping.get_reference(reference).symbol_id() == Some(self.class)
        {
            self.invalid |= access.optional;
            return;
        }
        walk::walk_static_member_expression(self, access);
    }

    fn visit_call_expression(&mut self, call: &CallExpression<'a>) {
        if !call.optional
            && let Expression::StaticMemberExpression(access) = call.callee.get_inner_expression()
            && !access.optional
            && matches!(
                access.object.get_inner_expression(),
                Expression::ThisExpression(_)
            )
        {
            self.methods
                .this_calls
                .insert(member(access.property.span), member(call.span));
        }
        walk::walk_call_expression(self, call);
    }

    fn visit_identifier_reference(&mut self, id: &IdentifierReference<'a>) {
        if id
            .reference_id
            .get()
            .and_then(|reference| self.scoping.get_reference(reference).symbol_id())
            == Some(self.class)
        {
            // Raw constructor identity, type/prototype/escape observations
            // are not an ordinary record receiver.
            self.invalid = true;
        }
    }

    fn visit_this_expression(&mut self, _: &ThisExpression) {
        self.uses_this = true;
        self.invalid = true;
    }
    fn visit_class(&mut self, _: &Class<'a>) {
        self.invalid = true;
    }
    fn visit_function(&mut self, _: &Function<'a>, _: oxc_semantic::ScopeFlags) {
        self.invalid = true;
    }
    fn visit_arrow_function_expression(&mut self, _: &ArrowFunctionExpression<'a>) {
        self.invalid = true;
    }
}

#[derive(Default)]
pub(super) struct Proofs {
    pub plans: HashMap<super::super::SymbolId, Methods>,
    pub calls: HashMap<ReferenceId, Member>,
    this_fields: HashMap<Member, Member>,
    this_calls: HashMap<Member, Member>,
}

struct NamedCalls<'s> {
    scoping: &'s Scoping,
    classes: &'s HashMap<super::super::SymbolId, Methods>,
    requests: Vec<(ReferenceId, Member)>,
}

impl<'a> Visit<'a> for NamedCalls<'_> {
    fn visit_call_expression(&mut self, call: &CallExpression<'a>) {
        if !call.optional
            && let Expression::StaticMemberExpression(access) = call.callee.get_inner_expression()
            && !access.optional
            && let Some(id) = name(&access.object)
            && let Some(reference) = id.reference_id.get()
            && self
                .scoping
                .get_reference(reference)
                .symbol_id()
                .is_some_and(|symbol| self.classes.contains_key(&symbol))
        {
            self.requests.push((reference, member(call.span)));
        }
        walk::walk_call_expression(self, call);
    }
}

impl Proofs {
    pub fn of(
        source: &str,
        program: &Program<'_>,
        declarations: &[LocalClass<'_>],
        scoping: &Scoping,
    ) -> Self {
        let mut result = Self::default();
        for &entry in declarations {
            if let Some(symbol) = entry.id.symbol_id.get()
                && let Some(methods) = Methods::of(entry, scoping)
                && !methods.declarations.is_empty()
            {
                result.plans.insert(symbol, methods);
            }
        }
        if result.plans.is_empty() {
            return result;
        }
        let declarations: Vec<_> = result
            .plans
            .values()
            .flat_map(|methods| methods.declarations.iter().copied())
            .collect();
        let closed: HashSet<_> = closed_method_declarations(source, &declarations)
            .into_iter()
            .flatten()
            .collect();
        for methods in result.plans.values_mut() {
            methods.closed = methods.declarations.is_subset(&closed);
        }
        let fields: Vec<_> = result
            .plans
            .values()
            .flat_map(|methods| methods.this_fields.iter().copied())
            .collect();
        for (property, declaration) in fields
            .iter()
            .copied()
            .zip(static_field_declarations(source, &fields))
        {
            if let Some(declaration) = declaration {
                result.this_fields.insert(property, declaration);
            }
        }

        let mut named = NamedCalls {
            scoping,
            classes: &result.plans,
            requests: Vec::new(),
        };
        named.visit_program(program);
        let named = named.requests;
        let this: Vec<_> = result
            .plans
            .values()
            .flat_map(|methods| methods.this_calls.iter().map(|(key, value)| (*key, *value)))
            .collect();
        let spans: Vec<_> = named
            .iter()
            .map(|(_, call)| *call)
            .chain(this.iter().map(|(_, call)| *call))
            .collect();
        let resolved = called_method_declarations(source, &spans);
        let mut resolved = resolved.into_iter();
        for ((reference, _), declaration) in named.into_iter().zip(&mut resolved) {
            if let Some((Some(declaration), true, _)) = declaration {
                result.calls.insert(reference, declaration);
            }
        }
        for ((property, _), declaration) in this.into_iter().zip(&mut resolved) {
            if let Some((Some(declaration), true, _)) = declaration {
                result.this_calls.insert(property, declaration);
            }
        }
        result
    }
}
