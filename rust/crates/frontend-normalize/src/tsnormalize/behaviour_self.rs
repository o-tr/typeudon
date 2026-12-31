//! A behaviour's own type as a parameter: `Read(other: T)` inside `class T`.
//!
//! The only value of a behaviour's type that exists in the project is `this` (the type cannot be
//! constructed or held in a serialized field), so a parameter of that type receives `this` at
//! every call. The parameter is erased: its uses read `this` and the calls stop passing it.
//! Any use that could carry another value is refused, so the erasure never changes what runs.
use super::*;
use oxc_span::GetSpan;
use typeudon_frontend_registration::site::InstancePosition;
use typeudon_frontend_registration::top_level;

pub struct Erased {
    pub scoping: Scoping,
    pub rewritten: bool,
}

pub fn normalize<'a>(
    allocator: &'a Allocator,
    program: &mut Program<'a>,
    scoping: Scoping,
    checked: &mut CheckedSource,
) -> anyhow::Result<Erased> {
    let mut classes = HashMap::default();
    let mut signatures: std::vec::Vec<(SourceOffset, std::vec::Vec<usize>)> = std::vec::Vec::new();
    for class in top_level::classes(program) {
        let Some(id) = &class.id else { continue };
        let shape = crate::hir::ShapeId(id.span.start);
        if !checked.object_facts.behaviour_shapes.contains(&shape) {
            continue;
        }
        let own = crate::hir::ValueType::object(shape);
        let mut methods: HashMap<String, std::vec::Vec<usize>> = HashMap::default();
        for member in &class.body.body {
            let ClassElement::MethodDefinition(method) = member else {
                continue;
            };
            let PropertyKey::StaticIdentifier(name) = &method.key else {
                continue;
            };
            if method.r#static {
                continue;
            }
            let Some(signature) = checked
                .project_calls
                .method_signatures
                .get(&SourceOffset(name.span.start))
            else {
                continue;
            };
            let positions: std::vec::Vec<usize> = signature
                .parameters
                .iter()
                .enumerate()
                .filter(|(_, parameter)| parameter.ty == own)
                .map(|(position, _)| position)
                .collect();
            if !positions.is_empty() {
                checked.object_facts.original_parameter_names.insert(
                    SourceOffset(name.span.start),
                    method
                        .value
                        .params
                        .items
                        .iter()
                        .filter_map(|parameter| match &parameter.pattern {
                            BindingPattern::BindingIdentifier(id) => Some(id.name.to_string()),
                            _ => None,
                        })
                        .collect(),
                );
                signatures.push((SourceOffset(name.span.start), positions.clone()));
                methods.insert(name.name.to_string(), positions);
            }
        }
        if !methods.is_empty() {
            classes.insert(id.span.start, methods);
        }
    }
    if classes.is_empty() {
        return Ok(Erased {
            scoping,
            rewritten: false,
        });
    }
    let mut pass = Erase {
        classes,
        current: std::vec::Vec::new(),
        frames: std::vec::Vec::new(),
        pending: false,
        erased: HashSet::default(),
        references: 0,
        replaced: 0,
        seen: 0,
        handled: 0,
        members: std::vec::Vec::new(),
        declarations: std::vec::Vec::new(),
        calls: std::vec::Vec::new(),
        slots: HashSet::default(),
        error: None,
    };
    let scoping = traverse_mut(&mut pass, allocator, program, scoping, ());
    if let Some(error) = pass.error {
        return Err(error);
    }
    typeudon_hir::ensure_supported!(
        pass.replaced == pass.references,
        "a behaviour-typed parameter may only be read: it stands for this, so it cannot be assigned"
    );
    typeudon_hir::ensure_supported!(
        pass.seen == pass.handled,
        "a method that takes its own behaviour type can only be called as this.method(...), with this as that argument"
    );
    for (start, end, property) in pass.calls {
        let property =
            typeudon_frontend_registration::site::Site::of_name_span(property.start, property.end);
        if let Some(target) = checked.project_calls.object_method_calls.get(&property) {
            checked.project_calls.method_calls.insert(
                typeudon_frontend_registration::site::Site::of_oxc_call_span(oxc_span::Span::new(
                    start, end,
                )),
                crate::hir::FunctionId(target.method),
            );
        }
    }
    for (start, end) in pass.declarations {
        checked
            .locals
            .local_types
            .remove(&typeudon_frontend_registration::site::Site::synthetic(
                start, end,
            ));
    }
    for (start, end, property) in pass.members {
        if let Some(target) = checked
            .object_facts
            .object_field_references
            .get(&InstancePosition::from_oxc(property))
        {
            checked.references.field_references.insert(
                typeudon_frontend_registration::site::Site::synthetic(start, end),
                crate::hir::FieldId(target.field),
            );
        }
    }
    for (offset, positions) in signatures {
        checked.object_facts.erased_parameter_methods.insert(offset);
        if let Some(signature) = checked.project_calls.method_signatures.get_mut(&offset) {
            for position in positions.into_iter().rev() {
                signature.parameters.remove(position);
            }
        }
    }
    Ok(Erased {
        scoping,
        rewritten: true,
    })
}

/// The checker saw a behaviour's type as an object shape and routed its members as record members;
/// a behaviour keeps its fields and methods in the program, as it does where no value has its type.
pub fn keep_members_in_program(checked: &mut CheckedSource) {
    let behaviours = &checked.object_facts.behaviour_shapes;
    checked
        .object_facts
        .object_field_references
        .retain(|_, target| !behaviours.contains(&target.shape));
    checked
        .project_calls
        .object_method_calls
        .retain(|_, target| !behaviours.contains(&target.shape));
    checked
        .object_facts
        .member_receiver_shapes
        .retain(|shape| !behaviours.contains(shape));
}

enum Frame {
    /// The method whose parameters were erased: `this` there is the behaviour.
    Method,
    /// Any other function or class body, where `this` can be something else.
    Other,
}

struct Erase {
    classes: HashMap<u32, HashMap<String, std::vec::Vec<usize>>>,
    current: std::vec::Vec<Option<u32>>,
    frames: std::vec::Vec<Frame>,
    pending: bool,
    erased: HashSet<SymbolId>,
    references: usize,
    replaced: usize,
    seen: usize,
    handled: usize,
    /// Members read through an erased parameter: the member start and the property start.
    /// The span of each member expression and the start of its property.
    members: std::vec::Vec<(u32, u32, u32)>,
    /// The declarations of the erased parameters, which the checker typed as locals.
    declarations: std::vec::Vec<(u32, u32)>,
    /// Calls made on an erased parameter: the call's span and its method name's offset.
    calls: std::vec::Vec<(u32, u32, oxc_span::Span)>,
    /// The arguments of calls that sit where the callee's erased parameter is.
    slots: HashSet<u32>,
    error: Option<anyhow::Error>,
}

impl Erase {
    fn methods(&self) -> Option<&HashMap<String, std::vec::Vec<usize>>> {
        self.current
            .last()
            .copied()
            .flatten()
            .and_then(|class| self.classes.get(&class))
    }

    fn fail(&mut self, reason: &str) {
        self.error
            .get_or_insert_with(|| typeudon_hir::Unsupported::reject(reason));
    }

    /// The erased method a call names, when it is called on `this` or on an erased parameter,
    /// which stands for `this`.
    fn callee<'a>(
        &self,
        call: &CallExpression<'_>,
        ctx: &TraverseCtx<'a, ()>,
    ) -> Option<std::vec::Vec<usize>> {
        let Expression::StaticMemberExpression(member) = &call.callee else {
            return None;
        };
        let on_this = match &member.object {
            Expression::ThisExpression(_) => true,
            Expression::Identifier(object) => ctx
                .scoping()
                .get_reference(object.reference_id())
                .symbol_id()
                .is_some_and(|symbol| self.erased.contains(&symbol)),
            _ => false,
        };
        on_this
            .then(|| self.methods()?.get(member.property.name.as_str()).cloned())
            .flatten()
    }
}

impl<'a> Traverse<'a, ()> for Erase {
    fn enter_class(&mut self, class: &mut Class<'a>, _: &mut TraverseCtx<'a, ()>) {
        let id = class.id.as_ref().map(|id| id.span.start);
        self.current
            .push(id.filter(|id| self.classes.contains_key(id)));
        self.frames.push(Frame::Other);
    }

    fn exit_class(&mut self, _: &mut Class<'a>, _: &mut TraverseCtx<'a, ()>) {
        self.current.pop();
        self.frames.pop();
    }

    fn enter_method_definition(
        &mut self,
        method: &mut MethodDefinition<'a>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) {
        let PropertyKey::StaticIdentifier(name) = &method.key else {
            return;
        };
        if method.r#static {
            return;
        }
        let Some(positions) = self
            .methods()
            .and_then(|methods| methods.get(name.name.as_str()))
            .cloned()
        else {
            return;
        };
        let params = &mut method.value.params;
        for &position in positions.iter().rev() {
            let Some(item) = params.items.get(position) else {
                continue;
            };
            let BindingPattern::BindingIdentifier(binding) = &item.pattern else {
                self.fail("a parameter of the behaviour's own type must be a plain name");
                return;
            };
            if item.optional || item.initializer.is_some() || !item.decorators.is_empty() {
                self.fail(
                    "a parameter of the behaviour's own type cannot be optional or defaulted",
                );
                return;
            }
            let symbol = binding.symbol_id();
            self.references += ctx.scoping().get_resolved_reference_ids(symbol).len();
            self.declarations
                .push((binding.span.start, binding.span.end));
            self.erased.insert(symbol);
            params.items.remove(position);
        }
        self.pending = true;
    }

    fn enter_function(&mut self, _: &mut Function<'a>, _: &mut TraverseCtx<'a, ()>) {
        self.frames.push(if std::mem::take(&mut self.pending) {
            Frame::Method
        } else {
            Frame::Other
        });
    }

    fn exit_function(&mut self, _: &mut Function<'a>, _: &mut TraverseCtx<'a, ()>) {
        self.frames.pop();
    }

    fn enter_member_expression(
        &mut self,
        member: &mut MemberExpression<'a>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) {
        if let MemberExpression::StaticMemberExpression(member) = member
            && let Expression::Identifier(object) = &member.object
            && ctx
                .scoping()
                .get_reference(object.reference_id())
                .symbol_id()
                .is_some_and(|symbol| self.erased.contains(&symbol))
        {
            if let Ancestor::CallExpressionCallee(call) = ctx.parent() {
                self.calls
                    .push((call.span().start, call.span().end, member.property.span));
                return;
            }
            self.members.push((
                member.span.start,
                member.span.end,
                member.property.span.start,
            ));
        }
    }

    fn enter_expression(&mut self, expression: &mut Expression<'a>, ctx: &mut TraverseCtx<'a, ()>) {
        if let Expression::CallExpression(call) = &*expression
            && let Some(positions) = self.callee(call, ctx)
        {
            self.slots.extend(
                positions
                    .iter()
                    .filter_map(|&position| call.arguments.get(position))
                    .map(|argument| argument.span().start),
            );
            return;
        }
        let Expression::Identifier(identifier) = expression else {
            return;
        };
        let Some(symbol) = ctx
            .scoping()
            .get_reference(identifier.reference_id())
            .symbol_id()
        else {
            return;
        };
        if !self.erased.contains(&symbol) {
            return;
        }
        if !matches!(self.frames.last(), Some(Frame::Method)) {
            self.fail(
                "a parameter of the behaviour's own type cannot be used inside a nested function or class, where this is another value",
            );
            return;
        }
        let supported = match ctx.parent() {
            Ancestor::StaticMemberExpressionObject(_) => true,
            Ancestor::CallExpressionArguments(_) => self.slots.contains(&identifier.span.start),
            _ => false,
        };
        if !supported {
            self.fail(
                "a parameter of the behaviour's own type can only have its fields read or written, or be passed on to another method of the class that takes its own type",
            );
            return;
        }
        *expression = Expression::new_this_expression(identifier.span, ctx);
        self.replaced += 1;
    }

    fn exit_expression(&mut self, expression: &mut Expression<'a>, ctx: &mut TraverseCtx<'a, ()>) {
        match expression {
            Expression::StaticMemberExpression(member)
                if matches!(member.object, Expression::ThisExpression(_))
                    && self.methods().is_some_and(|methods| {
                        methods.contains_key(member.property.name.as_str())
                    }) =>
            {
                self.seen += 1;
            }
            Expression::CallExpression(call) => {
                let Some(positions) = self.callee(call, ctx) else {
                    return;
                };
                for &position in positions.iter().rev() {
                    if call
                        .arguments
                        .iter()
                        .take(position + 1)
                        .any(|argument| matches!(argument, Argument::SpreadElement(_)))
                        || !matches!(
                            call.arguments.get(position),
                            Some(Argument::ThisExpression(_))
                        )
                    {
                        self.fail(
                            "a method that takes its own behaviour type must be called with this as that argument",
                        );
                        return;
                    }
                    call.arguments.remove(position);
                }
                self.handled += 1;
            }
            _ => {}
        }
    }
}
