//! `JSON.stringify` of the object a call of a function makes. The type of the object says how each
//! property is written; the keys of the text and their order are those of the record the function
//! returns, which only the lowered function says. So the call is lowered as a call of a function
//! that writes the object, and that function is written once every function is lowered, from the
//! records its returns make. The object a name, a parameter, a field or an element holds is
//! written the same way, with the order of the keys read from every record of its shape
//! (`json_shapes`).

use super::json_shapes::{KeyOrder, RecordTag, ShapeFacts, absent, linearize};
use super::*;
use crate::check::{JsonMade, JsonOrder, JsonProperty, JsonRows, JsonValueKind, ToJsonCall};
use std::collections::HashSet;

/// A JSON writer whose field order is determined once the program has been lowered.
pub(in crate::frontend) struct DeferredJsonMade {
    function: h::FunctionId,
    binding: h::Binding,
    /// The key the object is written under, for a `toJSON` that takes it.
    key: Option<h::Binding>,
    /// The records of each shape that holds itself which are being written, the outermost first.
    open: Vec<(h::ShapeId, h::Binding)>,
    span: oxc_span::Span,
    writer: JsonWriter,
}

/// A deferred JSON record writer whose order waits for the prepared program's shared proof.
pub(in crate::frontend) struct PendingJsonWriter {
    function: h::FunctionId,
    binding: h::Binding,
    key: Option<h::Binding>,
    open: Vec<(h::ShapeId, h::Binding)>,
    made: JsonMade,
    span: oxc_span::Span,
    fallback: String,
}

impl PendingJsonWriter {
    pub(in crate::frontend) fn fallback(&self) -> &str {
        &self.fallback
    }
}

enum JsonWriter {
    Object(JsonMade),
    Rows(RowWriter),
}

enum RowWriter {
    /// The element writer and the shapes it is given the open records of.
    /// The Booleans are whether writing an element calls a `toJSON`, and whether the writer is
    /// given the element's key.
    Single(h::FunctionId, Vec<h::ShapeId>, bool, bool),
    ClosedView {
        view: h::ViewId,
        arms: Vec<(h::ShapeId, h::FunctionId)>,
    },
}

/// The view the object `made` writes is held as, for one of a base class written through it.
fn viewed(made: &JsonMade) -> Option<h::ViewId> {
    match made.order {
        JsonOrder::Classes { view, .. } => Some(view),
        _ => None,
    }
}

/// Whether the writer of `made` is given the key the object is written under.
fn takes_key(made: &JsonMade) -> bool {
    match &made.order {
        JsonOrder::ToJson { keyed, .. } => *keyed,
        JsonOrder::Classes { arms, .. } => arms.iter().any(takes_key),
        _ => false,
    }
}

/// The properties the writers of `made` write: of each class, for an object written by the
/// writer of the class it was built by.
fn written_properties(made: &JsonMade) -> Vec<&JsonProperty> {
    match &made.order {
        JsonOrder::Classes { arms, .. } => arms.iter().flat_map(written_properties).collect(),
        _ => made.properties.iter().collect(),
    }
}

/// The keys of a record in the order its literal wrote them, and the same of the records nested
/// in the properties that hold an object.
#[derive(Clone)]
struct Order(Vec<(h::FieldId, Order)>);

impl Builder<'_> {
    /// `JSON.stringify(object)` through the writer selected by the checker.
    pub(super) fn json_stringify_made(
        &mut self,
        call: &CallExpression<'_>,
        made: JsonMade,
    ) -> Result<h::ExprKind> {
        typeudon_hir::ensure_supported!(
            !call.optional && call.type_arguments.is_none() && call.arguments.len() == 1,
            "JSON.stringify takes the object directly"
        );
        let object = call.arguments[0].as_expression().and_then(|object| {
            if matches!(object, Expression::Identifier(_)) {
                return Some(object);
            }
            let receiver = object.without_parentheses();
            // Only parentheses are transparent to the checked instance receiver. Its lowered
            // class must have the exact shape in the declared writer's request.
            (matches!(receiver, Expression::ThisExpression(_))
                && matches!(
                    &made.order,
                    JsonOrder::Declared | JsonOrder::ToJson { .. } | JsonOrder::Classes { .. }
                )
                && self.current_shape == Some(made.shape))
            .then_some(receiver)
        });
        let Some(object) = object else {
            return Err(typeudon_hir::Unsupported::reject(
                "JSON.stringify of an expression is supported only where it is evaluated in order before its statement (not in a parameter default, field initializer or loop update)",
            ));
        };
        let mut argument = self.expr(object)?;
        // Why: `this` is typed as the class's own object, and the writer takes the view. The
        // upcast stays right in the copy of the method a subclass gets, whose `this` it is.
        if let (Some(view), h::ExprKind::This) = (viewed(&made), &argument.kind) {
            argument = self.coerce_view(argument, view);
        }
        self.json_made_call(made, argument, "", call.span)
    }

    /// A call of the function that writes `argument`, the object a call of `made.function` made.
    pub(super) fn json_made_call(
        &mut self,
        made: JsonMade,
        argument: h::Expr,
        key: &str,
        span: oxc_span::Span,
    ) -> Result<h::ExprKind> {
        let key = takes_key(&made).then(|| self.literal(h::Literal::String(key.to_owned()), span));
        self.json_writer_of(made, argument, key, span)
    }

    /// The call of the writer of `made`, which is given `key` when it takes one.
    fn json_writer_of(
        &mut self,
        made: JsonMade,
        argument: h::Expr,
        key: Option<h::Expr>,
        span: oxc_span::Span,
    ) -> Result<h::ExprKind> {
        let (function, fresh) = self.json_object_writer(&made)?;
        let open = self.json_open_shapes(&written_properties(&made), Vec::new());
        if fresh {
            self.defer_json_object(function, made, span);
        }
        Ok(self.json_writer_call(function, argument, key, &open, span))
    }

    /// The call of a writer, with the records being written of each shape it may meet: those of
    /// the writer that calls it, and none outside one.
    fn json_writer_call(
        &mut self,
        function: h::FunctionId,
        argument: h::Expr,
        key: Option<h::Expr>,
        open: &[h::ShapeId],
        span: oxc_span::Span,
    ) -> h::ExprKind {
        let mut arguments = vec![argument];
        arguments.extend(key);
        for shape in open {
            let held = match self.json_open.iter().find(|(known, _)| known == shape) {
                Some((_, binding)) => h::ExprKind::Local(binding.id),
                None => h::ExprKind::Array {
                    element: h::ArrayElementKind::Object(*shape),
                    items: Vec::new(),
                },
            };
            arguments.push(self.synthetic(held, span));
        }
        Self::helper_call(function, arguments)
    }

    /// The shapes that hold themselves which the text of `properties` can come to, in order.
    fn json_open_shapes(
        &self,
        properties: &[&JsonProperty],
        mut found: Vec<h::ShapeId>,
    ) -> Vec<h::ShapeId> {
        let checked = self.checked;
        let mut pending: Vec<&JsonProperty> = properties.to_vec();
        while let Some(property) = pending.pop() {
            let shape = match &property.kind {
                JsonValueKind::Again(shape) | JsonValueKind::MadeRows(JsonRows::Again(shape)) => {
                    *shape
                }
                JsonValueKind::Object(children) => {
                    pending.extend(children);
                    continue;
                }
                JsonValueKind::Made(made) => {
                    pending.extend(written_properties(made));
                    continue;
                }
                JsonValueKind::MadeRows(JsonRows::Single(made)) => {
                    pending.extend(written_properties(made));
                    continue;
                }
                _ => continue,
            };
            if !found.contains(&shape) {
                found.push(shape);
                if let Some(made) = checked.object_facts.json_again.get(&shape) {
                    pending.extend(written_properties(made));
                }
            }
        }
        found.sort();
        found
    }

    fn json_open_bindings(&mut self, open: Vec<h::ShapeId>) -> Vec<(h::ShapeId, h::Binding)> {
        open.into_iter()
            .map(|shape| {
                let ty = h::ValueType {
                    payload: Some(h::PayloadKind::Array(h::ArrayElementKind::Object(shape))),
                    null: false,
                    undefined: false,
                };
                (shape, self.binding("jsonOpen", ty, false))
            })
            .collect()
    }

    /// The writer plan of a shape that holds itself.
    pub(super) fn json_again(&self, shape: h::ShapeId) -> Result<JsonMade> {
        self.checked
            .object_facts
            .json_again
            .get(&shape)
            .cloned()
            .ok_or_else(|| {
                typeudon_hir::Unsupported::reject(
                    "a record that holds itself has no checked writer",
                )
            })
    }

    fn json_object_writer(&mut self, made: &JsonMade) -> Result<(h::FunctionId, bool)> {
        // A tagged object's branches and an array writer can both ask for the same
        // object. Share its order and property plan regardless of which asked first.
        if let Some((_, function)) = self.json_writers.iter().find(|(known, _)| known == made) {
            return Ok((*function, false));
        }
        let function = self.reserve_deferred_callable()?;
        self.json_writers.push((made.clone(), function));
        Ok((function, true))
    }

    fn defer_json_object(&mut self, function: h::FunctionId, made: JsonMade, span: oxc_span::Span) {
        let ty = match viewed(&made) {
            Some(view) => h::ValueType::view(view),
            None => h::ValueType::object(made.shape),
        };
        let binding = self.binding("json", ty, false);
        let open = self.json_open_shapes(&written_properties(&made), Vec::new());
        let open = self.json_open_bindings(open);
        let key = takes_key(&made)
            .then(|| self.binding("jsonKey", h::ValueType::plain(h::ScalarKind::String), false));
        self.json_made.push(DeferredJsonMade {
            function,
            binding,
            key,
            open,
            span,
            writer: JsonWriter::Object(made),
        });
    }

    /// `JSON.stringify(array)` through the checker-selected element writers.
    pub(super) fn json_stringify_made_rows(
        &mut self,
        call: &CallExpression<'_>,
        rows: JsonRows,
    ) -> Result<h::ExprKind> {
        typeudon_hir::ensure_supported!(
            !call.optional && call.type_arguments.is_none() && call.arguments.len() == 1,
            "JSON.stringify takes the array directly"
        );
        let Some(array @ Expression::Identifier(_)) = call.arguments[0].as_expression() else {
            return Err(typeudon_hir::Unsupported::reject(
                "JSON.stringify of an expression is supported only where it is evaluated in order before its statement (not in a parameter default, field initializer or loop update)",
            ));
        };
        let argument = self.expr(array)?;
        self.json_made_rows_call(rows, argument, call.span)
    }

    /// An array writer depends on the entire checked element plan, not only one arm.
    pub(super) fn json_made_rows_call(
        &mut self,
        rows: JsonRows,
        argument: h::Expr,
        span: oxc_span::Span,
    ) -> Result<h::ExprKind> {
        let open = match &rows {
            JsonRows::Single(made) => self.json_open_shapes(&written_properties(made), Vec::new()),
            JsonRows::Again(shape) => {
                let made = self.json_again(*shape)?;
                self.json_open_shapes(&written_properties(&made), vec![*shape])
            }
            JsonRows::ClosedView { .. } => Vec::new(),
        };
        if let Some((_, function)) = self
            .json_rows_writers
            .iter()
            .find(|(known, _)| *known == rows)
        {
            return Ok(self.json_writer_call(*function, argument, None, &open, span));
        }
        let calls = matches!(&rows, JsonRows::Single(made) if made.calls_to_json());
        let mut deferred = Vec::new();
        let mut element_writer = |this: &mut Self, made: &JsonMade| -> Result<_> {
            let (function, fresh) = this.json_object_writer(made)?;
            if fresh {
                deferred.push((function, made.clone()));
            }
            Ok(function)
        };
        let (element, writer) = match &rows {
            JsonRows::Again(shape) => {
                let made = self.json_again(*shape)?;
                (
                    h::ArrayElementKind::Object(*shape),
                    RowWriter::Single(element_writer(self, &made)?, open.clone(), false, false),
                )
            }
            JsonRows::Single(made) => (
                match viewed(made) {
                    Some(view) => h::ArrayElementKind::View(view),
                    None => h::ArrayElementKind::Object(made.shape),
                },
                RowWriter::Single(
                    element_writer(self, made)?,
                    open.clone(),
                    calls,
                    takes_key(made),
                ),
            ),
            JsonRows::ClosedView { view, arms } => (
                h::ArrayElementKind::View(*view),
                RowWriter::ClosedView {
                    view: *view,
                    arms: arms
                        .iter()
                        .map(|made| Ok((made.shape, element_writer(self, made)?)))
                        .collect::<Result<_>>()?,
                },
            ),
        };
        let function = self.reserve_deferred_callable()?;
        self.json_rows_writers.push((rows, function));
        let binding = self.binding(
            "jsonRows",
            h::ValueType {
                payload: Some(h::PayloadKind::Array(element)),
                null: false,
                undefined: false,
            },
            false,
        );
        for (function, made) in deferred {
            self.defer_json_object(function, made, span);
        }
        let opened = self.json_open_bindings(open.clone());
        self.json_made.push(DeferredJsonMade {
            function,
            binding,
            key: None,
            open: opened,
            span,
            writer: JsonWriter::Rows(writer),
        });
        Ok(self.json_writer_call(function, argument, None, &open, span))
    }

    /// The function that writes the elements in array index order.
    fn json_rows_function(
        &mut self,
        function: h::FunctionId,
        writer: RowWriter,
        binding: h::Binding,
        span: oxc_span::Span,
    ) -> Result<h::Function> {
        let text = self.binding("text", h::ValueType::plain(h::ScalarKind::String), true);
        let at = self.binding("at", h::ValueType::plain(h::ScalarKind::Number), true);
        let string =
            |this: &mut Self, value: &str| this.literal(h::Literal::String(value.to_owned()), span);
        let local = |this: &mut Self, binding: &h::Binding| {
            this.synthetic(h::ExprKind::Local(binding.id), span)
        };
        let opening = string(self, "[");
        let zero = self.literal(h::Literal::Number(0.0), span);
        let declare_text = self.synthetic_statement(
            h::StmtKind::Declare(vec![h::Declaration {
                binding: text.clone(),
                initializer: opening,
            }]),
            span,
        );
        let declare_at = self.synthetic_statement(
            h::StmtKind::Declare(vec![h::Declaration {
                binding: at.clone(),
                initializer: zero,
            }]),
            span,
        );
        // The comma goes before every element but the first.
        let first = {
            let index = local(self, &at);
            let zero = self.literal(h::Literal::Number(0.0), span);
            self.synthetic(
                h::ExprKind::Binary {
                    operator: h::BinaryOperator::StrictEquality,
                    left: Box::new(index),
                    right: Box::new(zero),
                },
                span,
            )
        };
        let none = string(self, "");
        let comma = string(self, ",");
        let separator = self.synthetic(
            h::ExprKind::Conditional {
                test: Box::new(first),
                yes: Box::new(none),
                no: Box::new(comma),
            },
            span,
        );
        // `JSON.stringify` reads the length once. A `toJSON` may change it, and an element that is
        // gone by the time it comes up is written as `null`.
        let length = matches!(writer, RowWriter::Single(_, _, true, _))
            .then(|| self.binding("length", h::ValueType::plain(h::ScalarKind::Number), false));
        let declare_length = length.clone().map(|length| {
            let initializer = self.array_length(&binding, span);
            self.synthetic_statement(
                h::StmtKind::Declare(vec![h::Declaration {
                    binding: length,
                    initializer,
                }]),
                span,
            )
        });
        let mut prelude = Vec::new();
        let presence = match &writer {
            RowWriter::ClosedView { .. } => h::IndexPresence::NeedsProof(h::ElementProof::Dense),
            RowWriter::Single(..) => h::IndexPresence::BoundaryChecked,
        };
        let source = crate::frontend::element_read::ElementSource::capture(
            self,
            &binding,
            presence,
            &mut prelude,
            span,
        );
        let item = source.at_position(self, &at, span);
        let mut body_bindings = Vec::new();
        let mut body_statements = Vec::new();
        let written = match writer {
            RowWriter::Single(element, open, calls, keyed) => {
                let key = match keyed {
                    true => {
                        if self.number_text.is_none() {
                            return Err(typeudon_hir::Unsupported::ask(
                                typeudon_hir::DYNAMIC_NUMBER_TEXT,
                            ));
                        }
                        let index = local(self, &at);
                        let text = Self::number_text_kind(index);
                        Some(self.synthetic(text, span))
                    }
                    false => None,
                };
                let call = self.json_writer_call(element, item, key, &open, span);
                let call = self.synthetic(call, span);
                if calls {
                    let test = self.below_live_length(&at, &binding, span);
                    let null = string(self, "null");
                    self.synthetic(
                        h::ExprKind::Conditional {
                            test: Box::new(test),
                            yes: Box::new(call),
                            no: Box::new(null),
                        },
                        span,
                    )
                } else {
                    call
                }
            }
            RowWriter::ClosedView { view, arms } => {
                // The same indexed value must reach every header test and the selected writer.
                let row = self.binding("jsonRow", h::ValueType::view(view), false);
                body_statements.push(self.synthetic_statement(
                    h::StmtKind::Declare(vec![h::Declaration {
                        binding: row.clone(),
                        initializer: item,
                    }]),
                    span,
                ));
                let written =
                    self.json_view_row(view, &row, &arms, span, |this, writer, value| {
                        Ok(this.synthetic(Self::helper_call(*writer, vec![value]), span))
                    })?;
                body_bindings.push(row);
                written
            }
        };
        let piece = self.synthetic(
            h::ExprKind::Template {
                quasis: vec!["".into(), "".into(), "".into()],
                expressions: vec![separator, written],
            },
            span,
        );
        let append = self.synthetic(
            h::ExprKind::Assign {
                operator: h::AssignmentOperator::Addition,
                target: h::Place::Local(text.id),
                value: Box::new(piece),
            },
            span,
        );
        body_statements.push(self.synthetic_statement(h::StmtKind::Eval(append), span));
        let body = self.synthetic_statement(
            h::StmtKind::Block(h::Block {
                bindings: body_bindings,
                statements: body_statements,
            }),
            span,
        );
        let test = match &length {
            None => self.below_live_length(&at, &binding, span),
            Some(length) => {
                let index = local(self, &at);
                let end = local(self, length);
                self.synthetic(
                    h::ExprKind::Binary {
                        operator: h::BinaryOperator::LessThan,
                        left: Box::new(index),
                        right: Box::new(end),
                    },
                    span,
                )
            }
        };
        let update = self.synthetic(
            h::ExprKind::Update {
                operator: h::UpdateOperator::Increment,
                target: h::Place::Local(at.id),
                prefix: false,
            },
            span,
        );
        let repeat = self.synthetic_statement(
            h::StmtKind::For {
                init: None,
                test: Some(test),
                update: Some(update),
                body: Box::new(body),
            },
            span,
        );
        let all = local(self, &text);
        let closing = string(self, "]");
        let joined = self.synthetic(
            h::ExprKind::Template {
                quasis: vec!["".into(), "".into(), "".into()],
                expressions: vec![all, closing],
            },
            span,
        );
        let result = self.synthetic_statement(h::StmtKind::Return(Some(joined)), span);
        prelude.extend(declare_length);
        prelude.extend([declare_text, declare_at, repeat, result]);
        Ok(h::Function {
            id: function,
            is_async: false,
            kind: h::CallableKind::FreeFunction,
            parameters: std::iter::once(&binding)
                .chain(self.json_open.iter().map(|(_, open)| open))
                .map(json_parameter)
                .collect(),
            return_kind: h::ReturnKind::Value(h::ValueType::plain(h::ScalarKind::String)),
            body: h::Block {
                bindings: [text, at].into_iter().chain(length).collect(),
                statements: prelude,
            },
            object_shape: None,
            object_fields: None,
            default_locals: Vec::new(),
            never: false,
        })
    }

    fn json_view_row<W>(
        &mut self,
        view: h::ViewId,
        row: &h::Binding,
        arms: &[(h::ShapeId, W)],
        span: oxc_span::Span,
        mut call: impl FnMut(&mut Self, &W, h::Expr) -> Result<h::Expr>,
    ) -> Result<h::Expr> {
        let admitted =
            self.checked.view_facts.views.get(&view).ok_or_else(|| {
                typeudon_hir::Unsupported::reject("unknown JSON array element view")
            })?;
        typeudon_hir::ensure_supported!(
            !arms.is_empty() && arms.len() == admitted.implementations.len(),
            "JSON array element writers must cover the checked view"
        );
        let mut headers = h::HashSet::default();
        let mut dispatch = Vec::with_capacity(arms.len());
        for (shape, writer) in arms {
            let shape = *shape;
            let header = self
                .checked
                .view_facts
                .layout_header_domain(shape)
                .singleton();
            typeudon_hir::ensure_supported!(
                admitted.implementations.contains_key(&shape)
                    && header.is_some_and(|header| headers.insert(header)),
                "JSON array element writers require distinct immutable layout headers"
            );
            let header = header.expect("checked singleton header");
            dispatch.push((shape, writer, header));
        }

        let mut write = |this: &mut Self, shape, writer| {
            let value = this.synthetic(h::ExprKind::Local(row.id), span);
            let value = this.synthetic(
                h::ExprKind::ViewDowncast {
                    value: Box::new(value),
                    shape,
                },
                span,
            );
            call(this, writer, value)
        };
        // This view's exact set of physical layouts is covered, so the final arm follows
        // from failure of every preceding test. The normal flow proof checks each projection.
        let ((shape, writer, _), rest) = dispatch.split_last().expect("checked nonempty view");
        let mut written = write(self, *shape, *writer)?;
        for (shape, writer, header) in rest.iter().rev() {
            let value = self.synthetic(h::ExprKind::Local(row.id), span);
            let test = self.synthetic(
                h::ExprKind::ViewIs {
                    value: Box::new(value),
                    headers: vec![*header],
                    member: true,
                },
                span,
            );
            let yes = write(self, *shape, *writer)?;
            written = self.synthetic(
                h::ExprKind::Conditional {
                    test: Box::new(test),
                    yes: Box::new(yes),
                    no: Box::new(written),
                },
                span,
            );
        }
        Ok(written)
    }

    /// The text of an object held as `view`, written by the writer of the class it was built by.
    fn json_class_arms(
        &mut self,
        view: h::ViewId,
        arms: &[JsonMade],
        object: &h::Binding,
        key: Option<&h::Binding>,
        span: oxc_span::Span,
    ) -> Result<h::Expr> {
        let admitted = self.checked.view_facts.views.get(&view).ok_or_else(|| {
            typeudon_hir::Unsupported::reject("unknown view of a class that JSON.stringify writes")
        })?;
        // Why filtered: the view lists the layouts its values can have, and a class that is
        // never one of them needs no writer. A layout with no arm is refused by the coverage
        // check.
        let arms: Vec<(h::ShapeId, &JsonMade)> = arms
            .iter()
            .filter(|arm| admitted.implementations.contains_key(&arm.shape))
            .map(|arm| (arm.shape, arm))
            .collect();
        self.json_view_row(view, object, &arms, span, |this, arm, value| {
            let key = match key {
                Some(key) if takes_key(arm) => Some(this.read(key, span)),
                _ => None,
            };
            let call = this.json_writer_of((*arm).clone(), value, key, span)?;
            Ok(this.synthetic(call, span))
        })
    }

    /// The body of a writer of `shape` that returns `text`. A record that is already being
    /// written is one that holds itself, for which `JSON.stringify` throws a `TypeError`.
    fn json_guarded(
        &mut self,
        shape: h::ShapeId,
        value: &h::Binding,
        text: h::Expr,
        span: oxc_span::Span,
    ) -> (Vec<h::Binding>, Vec<h::Stmt>) {
        let Some(open) = self
            .json_open
            .iter()
            .find_map(|(known, open)| (*known == shape).then(|| open.clone()))
        else {
            let result = self.synthetic_statement(h::StmtKind::Return(Some(text)), span);
            return (Vec::new(), vec![result]);
        };
        let on_open = |this: &mut Self, method, arguments| {
            let receiver = this.read(&open, span);
            this.synthetic(
                h::ExprKind::Call {
                    target: h::CallTarget::Host(method),
                    receiver: Some(Box::new(receiver)),
                    arguments,
                },
                span,
            )
        };
        let item = self.read(value, span);
        let held = on_open(self, h::HostCall::ArrayIncludes, vec![item]);
        let message = self.literal(
            h::Literal::String("Converting circular structure to JSON".to_owned()),
            span,
        );
        let error = self.synthetic(
            h::ExprKind::New {
                target: h::NewTarget::Builtin(h::BuiltinKind::Error, h::ErrorName::TypeError),
                arguments: vec![message],
            },
            span,
        );
        let throw = self.synthetic_statement(h::StmtKind::Throw(error), span);
        let refuse = self.synthetic_statement(
            h::StmtKind::If {
                test: held,
                yes: Box::new(throw),
                no: None,
            },
            span,
        );
        let item = self.read(value, span);
        let enter = on_open(self, h::HostCall::ArrayPush, vec![item]);
        let enter = self.synthetic_statement(h::StmtKind::Eval(enter), span);
        let written = self.binding(
            "jsonText",
            h::ValueType::plain(h::ScalarKind::String),
            false,
        );
        let declare = self.synthetic_statement(
            h::StmtKind::Declare(vec![h::Declaration {
                binding: written.clone(),
                initializer: text,
            }]),
            span,
        );
        let leave = on_open(self, h::HostCall::ArrayPop, Vec::new());
        let leave = self.synthetic_statement(h::StmtKind::Eval(leave), span);
        let read = self.read(&written, span);
        let result = self.synthetic_statement(h::StmtKind::Return(Some(read)), span);
        (vec![written], vec![refuse, enter, declare, leave, result])
    }

    fn install_json_placeholder(
        &mut self,
        functions: &mut HashMap<h::FunctionId, h::Function>,
        function: h::FunctionId,
        binding: &h::Binding,
        key: Option<&h::Binding>,
        open: &[(h::ShapeId, h::Binding)],
        span: oxc_span::Span,
    ) -> Result<()> {
        typeudon_hir::ensure_supported!(
            !functions.contains_key(&function),
            "no synthetic function identity remains"
        );
        let empty = self.literal(h::Literal::String(String::new()), span);
        let answer = self.synthetic_statement(h::StmtKind::Return(Some(empty)), span);
        functions.insert(
            function,
            h::Function {
                id: function,
                is_async: false,
                kind: h::CallableKind::FreeFunction,
                parameters: std::iter::once(binding)
                    .chain(key)
                    .chain(open.iter().map(|(_, binding)| binding))
                    .map(json_parameter)
                    .collect(),
                return_kind: h::ReturnKind::Value(h::ValueType::plain(h::ScalarKind::String)),
                body: h::Block {
                    bindings: Vec::new(),
                    statements: vec![answer],
                },
                object_shape: None,
                object_fields: None,
                default_locals: Vec::new(),
                never: false,
            },
        );
        Ok(())
    }

    fn defer_json_writer(
        &mut self,
        functions: &mut HashMap<h::FunctionId, h::Function>,
        function: h::FunctionId,
        made: &JsonMade,
        span: oxc_span::Span,
        fallback: String,
    ) -> Result<()> {
        struct Sites {
            function: h::FunctionId,
            found: Vec<h::ExprId>,
        }
        impl h::visit::Visit for Sites {
            fn expr(&mut self, expr: &h::Expr) {
                if h::actions::explicit_project_call(expr) == Some(self.function) {
                    self.found.push(expr.id);
                }
                h::visit::walk_expr(self, expr);
            }
        }
        let mut ids: Vec<h::FunctionId> = functions.keys().copied().collect();
        ids.sort();
        let mut sites = Vec::new();
        for id in ids {
            let Some(function_body) = functions.get(&id) else {
                continue;
            };
            let mut visitor = Sites {
                function,
                found: Vec::new(),
            };
            h::visit::function(&mut visitor, function_body);
            sites.extend(visitor.found);
        }
        let mut assignments: HashMap<h::ExprId, h::FunctionId> = HashMap::default();
        let mut plans = Vec::new();
        for (index, expr_id) in sites.iter().enumerate() {
            let site_function = if index == 0 {
                function
            } else {
                self.reserve_deferred_callable()?
            };
            assignments.insert(*expr_id, site_function);
            let ty = h::ValueType::object(made.shape);
            let binding = self.binding("json", ty, false);
            let open_shapes = self.json_open_shapes(&written_properties(made), Vec::new());
            let open = self.json_open_bindings(open_shapes);
            let key = takes_key(made).then(|| {
                self.binding("jsonKey", h::ValueType::plain(h::ScalarKind::String), false)
            });
            self.install_json_placeholder(
                functions,
                site_function,
                &binding,
                key.as_ref(),
                &open,
                span,
            )?;
            plans.push(PendingJsonWriter {
                function: site_function,
                binding,
                key,
                open,
                made: made.clone(),
                span,
                fallback: fallback.clone(),
            });
        }
        if sites.is_empty() {
            let ty = h::ValueType::object(made.shape);
            let binding = self.binding("json", ty, false);
            let open_shapes = self.json_open_shapes(&written_properties(made), Vec::new());
            let open = self.json_open_bindings(open_shapes);
            let key = takes_key(made).then(|| {
                self.binding("jsonKey", h::ValueType::plain(h::ScalarKind::String), false)
            });
            self.install_json_placeholder(
                functions,
                function,
                &binding,
                key.as_ref(),
                &open,
                span,
            )?;
            plans.push(PendingJsonWriter {
                function,
                binding,
                key,
                open,
                made: made.clone(),
                span,
                fallback,
            });
        }
        if !assignments.is_empty() {
            struct Rewrite<'a> {
                targets: &'a HashMap<h::ExprId, h::FunctionId>,
            }
            impl h::visit_mut::VisitMut for Rewrite<'_> {
                fn expr(&mut self, expr: &mut h::Expr) {
                    h::visit_mut::walk_expr(self, expr);
                    rewrite_call_target(expr, self.targets);
                }
            }
            let mut rewrite = Rewrite {
                targets: &assignments,
            };
            for function in functions.values_mut() {
                h::visit_mut::VisitMut::function(&mut rewrite, function);
            }
        }
        self.json_writers.retain(|(_, id)| *id != function);
        self.pending_json.extend(plans);
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn write_shaped_json_object(
        &mut self,
        functions: &mut HashMap<h::FunctionId, h::Function>,
        function: h::FunctionId,
        made: &JsonMade,
        binding: h::Binding,
        span: oxc_span::Span,
        facts: &ShapeFacts,
        stored_names: &HashSet<String>,
        tags: &mut HashMap<h::ShapeId, RecordTag>,
    ) -> Result<()> {
        let base = JsonBase::Local(binding.id, span);
        facts.refuse_restored_keys(&made.properties, stored_names)?;
        let returns = match &made.order {
            JsonOrder::Returns(function) => Some(made_orders(functions, *function, made)?),
            _ => None,
        };
        let tagged = match (&made.order, facts.key_order(made.shape)) {
            (JsonOrder::Shape | JsonOrder::Returns(_), KeyOrder::Tagged(sequences)) => {
                Some(sequences)
            }
            _ => None,
        };
        let text = if let Some(sequences) = tagged {
            let tag = tags
                .entry(made.shape)
                .or_insert_with(|| RecordTag::new(made.shape, sequences));
            let (field, sequences) = (tag.field, tag.sequences.clone());
            let target = crate::check::ObjectFieldTarget {
                shape: made.shape,
                field: field.0,
            };
            let at = crate::check::JsonProperty {
                name: String::new(),
                target,
                kind: JsonValueKind::Number,
                nullable: false,
                optional: false,
                constructed: false,
            };
            let mut chain: Option<h::Expr> = None;
            for (index, sequence) in sequences.iter().enumerate().rev() {
                let properties = match &returns {
                    Some(orders) => {
                        let group: Vec<Order> = orders
                            .iter()
                            .filter(|order| {
                                order.0.iter().map(|(field, _)| *field).collect::<Vec<_>>()
                                    == *sequence
                            })
                            .cloned()
                            .collect();
                        if group.is_empty() {
                            let order = Order(
                                sequence
                                    .iter()
                                    .filter(|field| {
                                        made.properties.iter().any(|property| {
                                            h::FieldId(property.target.field) == **field
                                        })
                                    })
                                    .map(|field| {
                                        let nested = orders
                                            .iter()
                                            .filter_map(|order| {
                                                order.0.iter().find(|(known, _)| known == field)
                                            })
                                            .map(|(_, nested)| nested.clone())
                                            .next()
                                            .unwrap_or(Order(Vec::new()));
                                        (*field, nested)
                                    })
                                    .collect(),
                            );
                            ordered(&made.properties, &order, facts)?
                        } else {
                            let order = merge_orders(&group, &made.properties, facts)?;
                            ordered(&made.properties, &order, facts)?
                        }
                    }
                    None => sequence_properties(facts, made, sequence)?,
                };
                let arm = self.json_object(base, &[], &properties, span)?;
                let arm = self.synthetic(arm, span);
                chain = Some(match chain {
                    None => arm,
                    Some(rest) => {
                        let read = self.json_property_read(base, &[&at], span)?;
                        let number = self.literal(h::Literal::Number(index as f64), span);
                        let test = self.synthetic(
                            h::ExprKind::Binary {
                                operator: h::BinaryOperator::StrictEquality,
                                left: Box::new(read),
                                right: Box::new(number),
                            },
                            span,
                        );
                        self.synthetic(
                            h::ExprKind::Conditional {
                                test: Box::new(test),
                                yes: Box::new(arm),
                                no: Box::new(rest),
                            },
                            span,
                        )
                    }
                });
            }
            chain.expect("a tagged shape has sequences")
        } else {
            let properties = match made.order {
                JsonOrder::Returns(_) => {
                    let orders = returns.as_ref().expect("the returns were read above");
                    let order = merge_orders(orders, &made.properties, facts)?;
                    ordered(&made.properties, &order, facts)?
                }
                JsonOrder::Shape => shaped_properties(facts, made)?,
                JsonOrder::ToJson { .. } => unreachable!("written by write_to_json"),
                JsonOrder::Classes { .. } => unreachable!("written by the arms"),
                JsonOrder::Declared => {
                    facts.class_instances(made.shape)?;
                    made.properties.clone()
                }
            };
            let text = self.json_object(base, &[], &properties, span)?;
            self.synthetic(text, span)
        };
        self.install_json_object(functions, function, made.shape, (binding, None), text, span)
    }

    /// The shared order-proof requests for all deferred JSON record writers.
    pub(in crate::frontend) fn json_order_requests(&self) -> Vec<h::RecordOrderRequest> {
        self.pending_json
            .iter()
            .map(|pending| h::RecordOrderRequest {
                helper: pending.function,
                shape: pending.made.shape,
                fields: pending
                    .made
                    .properties
                    .iter()
                    .map(|property| h::RecordOrderField {
                        id: h::FieldId(property.target.field),
                        name: property.name.clone(),
                        optional: property.optional,
                    })
                    .collect(),
                query: h::RecordOrderQuery::Keys { for_in: false },
            })
            .collect()
    }

    /// Rebuild deferred JSON record writers from the proved observation orders.
    pub(in crate::frontend) fn finish_json_writers(
        &mut self,
        program: &mut h::Program,
        proofs: &[h::RecordOrderResult],
    ) -> Result<()> {
        if proofs.len() != self.pending_json.len() {
            return Err(typeudon_hir::Unsupported::reject(
                "deferred JSON writers require one order proof each",
            ));
        }
        let pending = std::mem::take(&mut self.pending_json);
        for (pending, proof) in pending.into_iter().zip(proofs.iter()) {
            let fallback = pending.fallback.clone();
            let built = self.rebuild_json_writer(&mut program.functions, &pending, proof);
            if let Err(error) = built {
                if error
                    .downcast_ref::<typeudon_hir::Unsupported>()
                    .is_some_and(|unsupported| unsupported.ask.is_some())
                {
                    return Err(error);
                }
                return Err(typeudon_hir::Unsupported::reject(fallback));
            }
        }
        self.json_open = Vec::new();
        Ok(())
    }

    fn rebuild_json_writer(
        &mut self,
        functions: &mut HashMap<h::FunctionId, h::Function>,
        pending: &PendingJsonWriter,
        proof: &h::RecordOrderResult,
    ) -> Result<()> {
        let h::RecordOrderResult::Keys(sequence) = proof else {
            typeudon_hir::bail_unsupported!("a JSON writer requires a proved key order");
        };
        if sequence.len() != pending.made.properties.len()
            || pending
                .made
                .properties
                .iter()
                .any(|property| !sequence.contains(&h::FieldId(property.target.field)))
        {
            typeudon_hir::bail_unsupported!("a JSON writer requires every declared property once");
        }
        let order = Order(
            sequence
                .iter()
                .map(|field| (*field, Order(Vec::new())))
                .collect(),
        );
        let properties = ordered(&pending.made.properties, &order, &ShapeFacts::default())?;
        functions.remove(&pending.function);
        self.json_open = pending.open.clone();
        let base = JsonBase::Local(pending.binding.id, pending.span);
        let text = self.json_object(base, &[], &properties, pending.span)?;
        let text = self.synthetic(text, pending.span);
        self.install_json_object(
            functions,
            pending.function,
            pending.made.shape,
            (pending.binding.clone(), pending.key.clone()),
            text,
            pending.span,
        )
    }

    /// The writers of the objects calls made, now that the functions that made them are lowered.
    pub(in crate::frontend) fn write_json_made(
        &mut self,
        functions: &mut HashMap<h::FunctionId, h::Function>,
        outside: &[&h::Expr],
    ) -> Result<HashMap<h::ShapeId, RecordTag>> {
        // Why before the writers are added: they hold no record, and the facts are those of the
        // program as the person wrote it.
        // Why for every call and not only where a writer is shaped: the writer of an object with a
        // property that holds rows adds shaped writers while it is written.
        let mut facts = if self.json_made.is_empty()
            && self.deferred_keys.is_empty()
            && self.class_keys_relied_on.is_empty()
        {
            ShapeFacts::default()
        } else {
            ShapeFacts::collect(functions, outside)
        };
        facts
            .widened
            .extend(self.checked.object_facts.widened_shapes.iter().copied());
        let records = &self.checked.object_facts.record_shapes;
        facts.delete_stores(
            self.checked
                .object_facts
                .deleted_shapes
                .iter()
                .copied()
                .filter(|shape| !records.contains_key(shape)),
        );
        facts.copied.extend(self.copied_shapes.iter().copied());
        facts
            .deleted_names
            .extend(self.checked.object_facts.deleted_names.iter().cloned());
        let stored_names: HashSet<String> = facts
            .stored()
            .filter_map(|(shape, field)| {
                let fields = &records.get(&shape)?.fields;
                Some(
                    fields
                        .iter()
                        .find(|item| item.identity == field.0)?
                        .name
                        .clone(),
                )
            })
            .collect();
        let mut tags: HashMap<h::ShapeId, RecordTag> = HashMap::default();
        self.write_key_queries(&facts, &mut tags, functions)?;
        while let Some(deferred) = self.json_made.pop() {
            let DeferredJsonMade {
                function,
                binding,
                key,
                open,
                span,
                writer,
            } = deferred;
            self.json_open = open;
            let made = match writer {
                JsonWriter::Object(made) => made,
                JsonWriter::Rows(writer) => {
                    if let RowWriter::ClosedView { arms, .. } = &writer {
                        for (shape, element) in arms {
                            let made = self
                                .json_writers
                                .iter()
                                .find_map(|(made, id)| (*id == *element).then_some(made))
                                .ok_or_else(|| {
                                    typeudon_hir::Unsupported::reject(
                                        "JSON array view element has no checked writer",
                                    )
                                })?;
                            typeudon_hir::ensure_supported!(
                                *shape == made.shape
                                    && facts.proves_closed_row_order(*shape, &made.properties),
                                "JSON array view elements require keys from checked local record allocations"
                            );
                        }
                    }
                    let rows = self.json_rows_function(function, writer, binding, span)?;
                    typeudon_hir::ensure_supported!(
                        !functions.contains_key(&function),
                        "no synthetic function identity remains"
                    );
                    functions.insert(function, rows);
                    continue;
                }
            };
            if let JsonOrder::Classes { view, arms } = &made.order {
                let text = self.json_class_arms(*view, arms, &binding, key.as_ref(), span)?;
                let result = self.synthetic_statement(h::StmtKind::Return(Some(text)), span);
                self.install_json_writer(
                    functions,
                    function,
                    (binding, key),
                    (Vec::new(), vec![result]),
                )?;
                continue;
            }
            if let JsonOrder::ToJson { call, .. } = made.order {
                self.write_to_json(functions, function, call, &made, (binding, key), span)?;
                continue;
            }
            let mut attempt_tags = tags.clone();
            let constructed = self.json_constructed.len();
            let attempt = self.write_shaped_json_object(
                functions,
                function,
                &made,
                binding.clone(),
                span,
                &facts,
                &stored_names,
                &mut attempt_tags,
            );
            match attempt {
                Ok(()) => tags = attempt_tags,
                Err(error)
                    if can_defer_json(&made)
                        && !facts.copied.contains(&made.shape)
                        && is_order_refusal(&error) =>
                {
                    self.json_constructed.truncate(constructed);
                    self.defer_json_writer(functions, function, &made, span, format!("{error:#}"))?;
                }
                Err(error) => {
                    self.json_constructed.truncate(constructed);
                    return Err(error);
                }
            }
        }
        self.json_open = Vec::new();
        Ok(tags)
    }

    /// The writer of an object with a `toJSON`: it calls it once and writes the value it returns.
    fn write_to_json(
        &mut self,
        functions: &mut HashMap<h::FunctionId, h::Function>,
        function: h::FunctionId,
        call: ToJsonCall,
        made: &JsonMade,
        (binding, key): (h::Binding, Option<h::Binding>),
        span: oxc_span::Span,
    ) -> Result<()> {
        let unreturned = || {
            typeudon_hir::Unsupported::reject(
                "a `toJSON` that JSON.stringify calls must be a function that returns a value",
            )
        };
        let returned = |id: h::FunctionId| match functions.get(&id).map(|f| &f.return_kind) {
            Some(h::ReturnKind::Value(ty)) => Ok(*ty),
            _ => Err(unreturned()),
        };
        let held = |builder: &mut Self, field: u32| {
            let at = crate::check::JsonProperty {
                name: String::new(),
                target: crate::check::ObjectFieldTarget {
                    shape: made.shape,
                    field,
                },
                kind: JsonValueKind::Number,
                nullable: false,
                optional: false,
                constructed: false,
            };
            builder.json_property_read(JsonBase::Local(binding.id, span), &[&at], span)
        };
        let mut given: Vec<h::Expr> = key.iter().map(|key| self.read(key, span)).collect();
        let (ty, kind) = match call {
            ToJsonCall::Method(method) => (
                returned(method)?,
                h::ExprKind::Call {
                    target: h::CallTarget::Project {
                        function: method,
                        kind: h::CallableKind::ObjectMethod,
                        shape: Some(made.shape),
                    },
                    receiver: Some(Box::new(self.read(&binding, span))),
                    arguments: given,
                },
            ),
            ToJsonCall::Tagged { field, dispatch } => {
                let ty = returned(dispatch)?;
                let tag = held(self, field)?;
                given.insert(0, tag);
                (ty, Self::helper_call(dispatch, given))
            }
            ToJsonCall::Viewed {
                field,
                view,
                member,
            } => {
                let h::ViewMember::Method {
                    result: h::ReturnKind::Value(ty),
                    ..
                } = self.checked.view_facts.views[&view].members[&member]
                else {
                    return Err(unreturned());
                };
                let helper = self.view_helper(view, member, None)?;
                let object = held(self, field)?;
                given.insert(0, object);
                (ty, Self::helper_call(helper, given))
            }
        };
        let result = self.binding("jsonValue", ty, false);
        let called = self.synthetic(kind, span);
        let declare = self.synthetic_statement(
            h::StmtKind::Declare(vec![h::Declaration {
                binding: result.clone(),
                initializer: called,
            }]),
            span,
        );
        let base = JsonBase::Itself(result.id, span);
        let [property] = made.properties.as_slice() else {
            unreachable!("one property describes the value of a `toJSON`");
        };
        let value = self.json_property_value(base, &[property])?;
        // A boolean is written as itself inside a text, and here it is the whole text.
        let text = self.synthetic(
            h::ExprKind::Template {
                quasis: vec!["".into(), "".into()],
                expressions: vec![value],
            },
            span,
        );
        self.install_json_object(functions, function, made.shape, (binding, key), text, span)?;
        let body = &mut functions
            .get_mut(&function)
            .expect("the writer was installed")
            .body;
        body.bindings.push(result);
        body.statements.insert(0, declare);
        Ok(())
    }

    fn install_json_object(
        &mut self,
        functions: &mut HashMap<h::FunctionId, h::Function>,
        function: h::FunctionId,
        shape: h::ShapeId,
        (binding, key): (h::Binding, Option<h::Binding>),
        text: h::Expr,
        span: oxc_span::Span,
    ) -> Result<()> {
        let body = self.json_guarded(shape, &binding, text, span);
        self.install_json_writer(functions, function, (binding, key), body)
    }

    fn install_json_writer(
        &mut self,
        functions: &mut HashMap<h::FunctionId, h::Function>,
        function: h::FunctionId,
        (binding, key): (h::Binding, Option<h::Binding>),
        (bindings, statements): (Vec<h::Binding>, Vec<h::Stmt>),
    ) -> Result<()> {
        typeudon_hir::ensure_supported!(
            !functions.contains_key(&function),
            "no synthetic function identity remains"
        );
        functions.insert(
            function,
            h::Function {
                id: function,
                is_async: false,
                kind: h::CallableKind::FreeFunction,
                parameters: std::iter::once(&binding)
                    .chain(&key)
                    .chain(self.json_open.iter().map(|(_, open)| open))
                    .map(json_parameter)
                    .collect(),
                return_kind: h::ReturnKind::Value(h::ValueType::plain(h::ScalarKind::String)),
                body: h::Block {
                    bindings,
                    statements,
                },
                object_shape: None,
                object_fields: None,
                default_locals: Vec::new(),
                never: false,
            },
        );
        Ok(())
    }
}

/// The orders the returns of `made.function` write, one per `return`. Every `return` must make
/// a record of the shape the call has, and the end of the body must not be reachable (a call
/// that falls off it returns `undefined`). Whether the returns must also agree on the order is
/// the caller's decision: a maker whose returns disagree is written by the tagged writer of its
/// shape, one arm per sequence, as `write_json_made` decides.
fn made_orders(
    functions: &HashMap<h::FunctionId, h::Function>,
    made_function: h::FunctionId,
    made: &JsonMade,
) -> Result<Vec<Order>> {
    let Some(function) = functions.get(&made_function) else {
        typeudon_hir::bail_unsupported!(
            "JSON.stringify of the object a call makes requires the function to be lowered"
        );
    };
    typeudon_hir::ensure_supported!(
        !function.is_async
            && typeudon_hir::completion_flow::sequence(&function.body.statements)
                & typeudon_hir::completion_flow::NORMAL
                == 0,
        "JSON.stringify of the object a call makes requires the function to return on every path"
    );
    let mut returns = Returns(Vec::new());
    for statement in &function.body.statements {
        h::visit::Visit::stmt(&mut returns, statement);
    }
    typeudon_hir::ensure_supported!(
        !returns.0.is_empty(),
        "JSON.stringify of the object a call makes requires the function to return it"
    );
    let mut orders = Vec::new();
    for value in returns.0 {
        orders.push(record_order(&value, made.shape, &made.properties)?);
    }
    Ok(orders)
}

/// The properties of an object of the shape of `made`, in the order every record of the shape
/// writes them. Why not an optional property or one that holds an object that something stores
/// to: a store adds a key that was absent, at the end, or replaces an object whose keys were
/// written in another order.
fn shaped_properties(facts: &ShapeFacts, made: &JsonMade) -> Result<Vec<JsonProperty>> {
    let order = shape_order(facts, made.shape, &made.properties)?;
    ordered(&made.properties, &order, facts)
}

/// The properties of an object of the shape of `made` whose record wrote its keys as `sequence`.
fn sequence_properties(
    facts: &ShapeFacts,
    made: &JsonMade,
    sequence: &[h::FieldId],
) -> Result<Vec<JsonProperty>> {
    let order = ordered_by(facts, made.shape, &made.properties, sequence)?;
    ordered(&made.properties, &order, facts)
}

fn shape_order(
    facts: &ShapeFacts,
    shape: h::ShapeId,
    properties: &[JsonProperty],
) -> Result<Order> {
    match facts.key_order(shape) {
        KeyOrder::Static(fields) => ordered_by(facts, shape, properties, &fields),
        // Why these refusals stay the ones the static order gave: a tagged shape reaches this
        // function only where it cannot be delegated to its own writer (a nullable or optional
        // property, a shared layout), and an unavailable shape has no sequence at
        // all, so neither can be written from the records.
        KeyOrder::Tagged(_) => typeudon_hir::bail_unsupported!(
            "JSON.stringify of an object requires its records to write the same keys in the same order"
        ),
        KeyOrder::Unavailable => typeudon_hir::bail_unsupported!(
            "JSON.stringify of an object requires its records to write their keys themselves"
        ),
        KeyOrder::Copied => typeudon_hir::bail_unsupported!(
            "JSON.stringify of a record whose type is an object rest, or one another behaviour passes or returns, is unsupported: the order of its keys is that of the copied object, which the type does not say; write the text from an object literal of a type that is only made by literals, or make it in the behaviour that writes the literal and pass the string"
        ),
    }
}

/// The writer `property`'s object is delegated to when the records of its shape disagree on the
/// order of their keys: a deferred writer of that shape (`JsonValueKind::Made`), which carries
/// the tag the object was written with, instead of the one order this writer would need. Why
/// only a required, present property of a plain record shape: a made writer is called with the
/// object read through the property, so a nullable or optional one has no object to call it with;
/// a shared layout is another behaviour's ABI.
fn tagged_child(facts: &ShapeFacts, property: &JsonProperty) -> Option<JsonMade> {
    if property.nullable || property.optional {
        return None;
    }
    let JsonValueKind::Object(children) = &property.kind else {
        return None;
    };
    if children.is_empty() {
        return None;
    }
    let shape = children[0].target.shape;
    match facts.key_order(shape) {
        KeyOrder::Tagged(_) => Some(JsonMade {
            order: JsonOrder::Shape,
            shape,
            properties: children.clone(),
        }),
        _ => None,
    }
}

fn ordered_by(
    facts: &ShapeFacts,
    shape: h::ShapeId,
    properties: &[JsonProperty],
    fields: &[h::FieldId],
) -> Result<Order> {
    let mut keys = Vec::new();
    for field in fields.iter().copied() {
        let Some(property) = properties
            .iter()
            .find(|property| h::FieldId(property.target.field) == field)
        else {
            typeudon_hir::bail_unsupported!(
                "JSON.stringify of an object requires each record to write properties of its type"
            );
        };
        let nested = match &property.kind {
            JsonValueKind::Object(children) if children.is_empty() => Order(Vec::new()),
            // Why an empty order here: `ordered` writes this property through its own tagged
            // writer, which reads the order from the object's tag, so there is no order of its
            // keys for this writer to agree on.
            JsonValueKind::Object(_) if tagged_child(facts, property).is_some() => {
                Order(Vec::new())
            }
            JsonValueKind::Object(children) => {
                shape_order(facts, children[0].target.shape, children)?
            }
            _ => Order(Vec::new()),
        };
        keys.push((field, nested));
    }
    for property in properties {
        let field = h::FieldId(property.target.field);
        if !facts.written(shape, field) {
            continue;
        }
        typeudon_hir::ensure_supported!(
            !property.optional || !facts.left_out(shape, field),
            "JSON.stringify of an object requires that no store adds an optional property"
        );
        if let JsonValueKind::Object(children) = &property.kind {
            // A replacement may carry additional keys. Only a merged layout accounts for
            // every contributing shape, including the presence of fields the slot omits.
            typeudon_hir::ensure_supported!(
                children
                    .first()
                    .is_some_and(|child| facts.widened.contains(&child.target.shape)),
                "JSON.stringify of an object requires a common layout for a replaced nested object"
            );
        }
    }
    Ok(Order(keys))
}

/// The `return` statements of a function body. Why the expressions are not visited: a
/// `return` inside a Promise handler returns from the handler.
struct Returns(Vec<h::Expr>);

impl h::visit::Visit for Returns {
    fn expr(&mut self, _: &h::Expr) {}
    fn stmt(&mut self, stmt: &h::Stmt) {
        if let h::StmtKind::Return(Some(value)) = &stmt.kind {
            self.0.push(value.clone());
        }
        h::visit::walk_stmt(self, stmt);
    }
}

/// The order every one of `orders` agrees with, the keys that are objects ordered by the orders
/// of that key in each. A key whose object the records of its shape write in competing orders
/// keeps an empty nested order: `ordered` delegates it to that shape's tagged writer, as in
/// `ordered_by`. The keys of this object itself must agree within the orders being merged: the
/// caller merges one return group at a time under a tagged writer, or refuses through the
/// linearization here when no tag may be carried (a shared layout, a spread, a presence store).
fn merge_orders(
    orders: &[Order],
    properties: &[JsonProperty],
    facts: &ShapeFacts,
) -> Result<Order> {
    let sequences: Vec<Vec<h::FieldId>> = orders
        .iter()
        .map(|order| order.0.iter().map(|(field, _)| *field).collect())
        .collect();
    let mut keys = Vec::new();
    for field in linearize(sequences.iter().collect())? {
        let property = properties
            .iter()
            .find(|property| h::FieldId(property.target.field) == field);
        let nested = match property {
            Some(property) if tagged_child(facts, property).is_some() => Order(Vec::new()),
            _ => {
                let children = match property.map(|property| &property.kind) {
                    Some(JsonValueKind::Object(children)) => children.clone(),
                    _ => Vec::new(),
                };
                let nested: Vec<Order> = orders
                    .iter()
                    .filter_map(|order| order.0.iter().find(|(known, _)| *known == field))
                    .map(|(_, nested)| Order(nested.0.clone()))
                    .collect();
                merge_orders(&nested, &children, facts)?
            }
        };
        keys.push((field, nested));
    }
    Ok(Order(keys))
}

/// The keys the record `value` writes, in order. The record must be of `shape`, written there
/// with only plain fields, and a field whose property holds an object must hold a record of
/// that object's shape written the same way.
fn record_order(value: &h::Expr, shape: h::ShapeId, properties: &[JsonProperty]) -> Result<Order> {
    let h::ExprKind::Record {
        shape: written,
        fields,
    } = &value.kind
    else {
        typeudon_hir::bail_unsupported!(
            "JSON.stringify of the object a call makes requires each return to be an object literal"
        );
    };
    typeudon_hir::ensure_supported!(
        *written == shape,
        "JSON.stringify of the object a call makes requires each return to be an object of the type of the call"
    );
    let mut keys: Vec<(h::FieldId, Order)> = Vec::new();
    for (index, item) in fields.iter().enumerate() {
        let (field, value) = match item {
            // Why a property the literal leaves out is no key: it is listed last, unset.
            h::RecordItem::Field(field, _) if absent(fields.get(index + 1), *field) => continue,
            h::RecordItem::Field(field, value) => (field, Some(value)),
            // Whether an optional property is there is read from the object when the text is
            // made, and the key it takes is that of its `Field`.
            h::RecordItem::Presence(field, _) => (field, None),
            h::RecordItem::Spread { .. } => typeudon_hir::bail_unsupported!(
                "JSON.stringify of the object a call makes requires each return to be an object literal of plain properties"
            ),
        };
        let Some(property) = properties
            .iter()
            .find(|property| h::FieldId(property.target.field) == *field)
        else {
            typeudon_hir::bail_unsupported!(
                "JSON.stringify of the object a call makes requires each return to write properties of its type"
            );
        };
        let Some(value) = value else {
            continue;
        };
        typeudon_hir::ensure_supported!(
            keys.iter().all(|(known, _)| known != field),
            "JSON.stringify of the object a call makes requires each property once"
        );
        let nested = match &property.kind {
            JsonValueKind::Object(children) if children.is_empty() => Order(Vec::new()),
            JsonValueKind::Object(children) => {
                record_order(value, children[0].target.shape, children)?
            }
            _ => Order(Vec::new()),
        };
        keys.push((*field, nested));
    }
    Ok(Order(keys))
}

/// `properties` in the order of `order`, then the properties the record leaves out (they are
/// optional, and stay absent), with the keys that are array indexes first as `JSON.stringify`
/// writes them. Why the integer keys go last here rather than in the order the records wrote:
/// ECMAScript enumerates array-index keys before every other string key, so the sequence a
/// record wrote and the sequence an object enumerates differ exactly there, and applying it
/// here, once per writer arm, keeps the tag's sequences the records' own.
fn ordered(
    properties: &[JsonProperty],
    order: &Order,
    facts: &ShapeFacts,
) -> Result<Vec<JsonProperty>> {
    let mut written: Vec<JsonProperty> = Vec::new();
    for (field, nested) in &order.0 {
        let mut property = properties
            .iter()
            .find(|property| h::FieldId(property.target.field) == *field)
            .expect("a property of the record")
            .clone();
        // Why a delegated property keeps its declared children unchanged: the writer it is
        // delegated to orders them by the tag of the object it is called with, which is known
        // only when that call runs.
        if let Some(made) = tagged_child(facts, &property) {
            property.kind = JsonValueKind::Made(made);
        } else if let JsonValueKind::Object(children) = &property.kind {
            let children = children.clone();
            property.kind = JsonValueKind::Object(ordered(&children, nested, facts)?);
        }
        written.push(property);
    }
    for property in properties {
        if !order
            .0
            .iter()
            .any(|(field, _)| h::FieldId(property.target.field) == *field)
        {
            written.push(property.clone());
        }
    }
    typeudon_frontend_registration::integer_keys::order_keys(&mut written, |property| {
        property.name.as_str()
    });
    Ok(written)
}

fn can_defer_json(made: &JsonMade) -> bool {
    if !matches!(made.order, JsonOrder::Shape | JsonOrder::Returns(_)) {
        return false;
    }
    made.properties.iter().all(|property| match property.kind {
        JsonValueKind::Boolean
        | JsonValueKind::Number
        | JsonValueKind::String
        | JsonValueKind::Array(_)
        | JsonValueKind::HoleArray(..)
        | JsonValueKind::Rows(_)
        | JsonValueKind::Cubes(_)
        | JsonValueKind::Hypercubes(_) => true,
        JsonValueKind::Object(_)
        | JsonValueKind::Made(_)
        | JsonValueKind::MadeRows(_)
        | JsonValueKind::Again(_) => false,
    })
}

fn is_order_refusal(error: &anyhow::Error) -> bool {
    error
        .downcast_ref::<typeudon_hir::Unsupported>()
        .is_some_and(|unsupported| unsupported.ask.is_none())
}

fn rewrite_call_target(expr: &mut h::Expr, targets: &HashMap<h::ExprId, h::FunctionId>) {
    let Some(new_function) = targets.get(&expr.id).copied() else {
        return;
    };
    match &mut expr.kind {
        h::ExprKind::Call {
            target: h::CallTarget::Project { function, .. },
            ..
        } => *function = new_function,
        h::ExprKind::Await(_)
        | h::ExprKind::PromiseThen { .. }
        | h::ExprKind::Caught(_)
        | h::ExprKind::CaughtIsError(_)
        | h::ExprKind::SetCaughtScalar { .. }
        | h::ExprKind::ViewUpcast { .. }
        | h::ExprKind::ViewDowncast { .. }
        | h::ExprKind::ViewIs { .. }
        | h::ExprKind::MixedNarrow { .. }
        | h::ExprKind::NumberText { .. }
        | h::ExprKind::Literal(_)
        | h::ExprKind::Local(_)
        | h::ExprKind::Module(_)
        | h::ExprKind::This
        | h::ExprKind::Unary { .. }
        | h::ExprKind::Binary { .. }
        | h::ExprKind::Logical { .. }
        | h::ExprKind::Conditional { .. }
        | h::ExprKind::Assign { .. }
        | h::ExprKind::Update { .. }
        | h::ExprKind::Call {
            target: h::CallTarget::Host(_),
            ..
        }
        | h::ExprKind::New { .. }
        | h::ExprKind::Get { .. }
        | h::ExprKind::Index(_)
        | h::ExprKind::Record { .. }
        | h::ExprKind::Array { .. }
        | h::ExprKind::Template { .. } => {}
    }
}

fn json_parameter(binding: &h::Binding) -> h::Parameter {
    h::Parameter {
        binding: binding.id,
        name: binding.name.clone(),
        ty: binding.declared,
        initialization: h::ParameterInit::Required,
        stable_reference: false,
    }
}
