//! `Object.keys(o)`, `for (const k in o)` and `'key' in o` of an object. What the object holds is
//! what the lowered program makes of its layout, so each is a call of a function that is written
//! once every function is lowered, from the same facts the `JSON.stringify` writers ask
//! (`json_shapes`), or for a class instance from the layout that creates its fields.

use super::json_shapes::{KeyOrder, RecordTag, ShapeFacts};
use super::*;
use crate::check::{FieldRole, KeyListing, ListedClass, RecordField};

/// What is asked of an object.
#[derive(Clone)]
pub(in crate::frontend) enum KeyQuery {
    /// Its own keys, in order.
    List,
    /// A loop may run user code between visits to the keys.
    ForIn,
    /// Whether it or its prototype has the name.
    Has(String),
}

/// A question whose function is not written yet.
pub(in crate::frontend) struct DeferredKeys {
    function: h::FunctionId,
    listing: KeyListing,
    query: KeyQuery,
    binding: h::Binding,
    span: oxc_span::Span,
}

/// A question whose answer waits for the receiver-specific order proof on the prepared program.
pub(in crate::frontend) struct PendingKeyQuery {
    function: h::FunctionId,
    listing: KeyListing,
    query: KeyQuery,
    binding: h::Binding,
    span: oxc_span::Span,
    fallback: String,
    fields: Vec<h::RecordOrderField>,
}

impl PendingKeyQuery {
    pub(in crate::frontend) fn fallback(&self) -> &str {
        &self.fallback
    }
}

const STRING: h::ArrayElementKind = h::ArrayElementKind::Scalar(h::ScalarKind::String);

impl Builder<'_> {
    /// The answer to `query` for `object`, which `listing` is asked of.
    pub(in crate::frontend) fn key_query(
        &mut self,
        object: h::Expr,
        listing: KeyListing,
        query: KeyQuery,
        span: oxc_span::Span,
    ) -> Result<h::ExprKind> {
        let function = self.reserve_deferred_callable()?;
        let binding = self.binding("object", h::ValueType::object(listing.shape), false);
        self.deferred_keys.push(DeferredKeys {
            function,
            listing,
            query,
            binding,
            span,
        });
        Ok(Self::helper_call(function, vec![object]))
    }

    /// What `'key' in o` asks and its key, when the answer is the keys `o` holds.
    pub(in crate::frontend) fn in_listing(
        &self,
        v: &BinaryExpression<'_>,
    ) -> Option<(KeyListing, String)> {
        let site = Site::of_oxc_span(v.span);
        self.checked.object_facts.in_listings.get(&site).cloned()
    }

    /// `'key' in o` asked of the lowered program.
    pub(in crate::frontend) fn listed_in(
        &mut self,
        v: &BinaryExpression<'_>,
    ) -> Result<h::ExprKind> {
        let (listing, key) = self
            .in_listing(v)
            .ok_or_else(|| anyhow::anyhow!("`in` over a layout is registered"))?;
        let object = self.expr(&v.right)?;
        self.key_query(object, listing, KeyQuery::Has(key), v.span)
    }

    /// Writes the functions of the questions, from the facts of the whole program. A question
    /// the shared facts cannot answer yet is installed as a typed placeholder and resolved after
    /// the preparation passes on the final program.
    pub(super) fn write_key_queries(
        &mut self,
        facts: &ShapeFacts,
        tags: &mut HashMap<h::ShapeId, RecordTag>,
        functions: &mut HashMap<h::FunctionId, h::Function>,
    ) -> Result<()> {
        for class in std::mem::take(&mut self.class_keys_relied_on) {
            holds_its_fields(self.checked, facts, &class, &self.field_aliases, None)?;
        }
        for deferred in std::mem::take(&mut self.deferred_keys) {
            let attempt = match &deferred.query {
                KeyQuery::List | KeyQuery::ForIn => self.key_list(facts, tags, &deferred),
                KeyQuery::Has(name) => self.holds_key(
                    facts,
                    &deferred.listing,
                    name,
                    &deferred.binding,
                    deferred.span,
                ),
            };
            let DeferredKeys {
                function,
                listing,
                query,
                binding,
                span,
            } = deferred;
            let return_type = key_return_type(&query);
            let answer = match attempt {
                Ok(answer) => answer,
                Err(error) => {
                    let fallback = format!("{error:#}");
                    if facts.copied.contains(&listing.shape) {
                        return Err(error);
                    }
                    let fields = if let Some(class) = &listing.class {
                        if !matches!(query, KeyQuery::List) {
                            return Err(error);
                        }
                        let fields = class_enumerable_fields(
                            self.checked,
                            class,
                            listing.shape,
                            &self.field_aliases,
                        )?;
                        holds_its_fields(
                            self.checked,
                            facts,
                            class,
                            &self.field_aliases,
                            Some(&fields),
                        )?;
                        fields
                            .into_iter()
                            .map(|field| h::RecordOrderField {
                                id: h::FieldId(field.identity),
                                name: field.name.to_owned(),
                                optional: field.optional,
                            })
                            .collect()
                    } else {
                        record_order_fields(self.checked, listing.shape).ok_or(error)?
                    };
                    let placeholder = match &query {
                        KeyQuery::List | KeyQuery::ForIn => self.synthetic(
                            h::ExprKind::Array {
                                element: STRING,
                                items: Vec::new(),
                            },
                            span,
                        ),
                        KeyQuery::Has(_) => self.literal(h::Literal::Boolean(false), span),
                    };
                    self.install_key_function(
                        functions,
                        function,
                        &binding,
                        return_type,
                        placeholder,
                        span,
                    )?;
                    self.pending_keys.push(PendingKeyQuery {
                        function,
                        listing,
                        query,
                        binding,
                        span,
                        fallback,
                        fields,
                    });
                    continue;
                }
            };
            self.install_key_function(functions, function, &binding, return_type, answer, span)?;
        }
        Ok(())
    }

    fn install_key_function(
        &mut self,
        functions: &mut HashMap<h::FunctionId, h::Function>,
        function: h::FunctionId,
        binding: &h::Binding,
        return_type: h::ValueType,
        answer: h::Expr,
        span: oxc_span::Span,
    ) -> Result<()> {
        let result = self.synthetic_statement(h::StmtKind::Return(Some(answer)), span);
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
                parameters: vec![h::Parameter {
                    binding: binding.id,
                    name: binding.name.clone(),
                    ty: binding.declared,
                    initialization: h::ParameterInit::Required,
                    stable_reference: false,
                }],
                return_kind: h::ReturnKind::Value(return_type),
                body: h::Block {
                    bindings: Vec::new(),
                    statements: vec![result],
                },
                object_shape: None,
                object_fields: None,
                default_locals: Vec::new(),
                never: false,
            },
        );
        Ok(())
    }

    /// The shared order-proof requests for all deferred key queries.
    pub(in crate::frontend) fn key_order_requests(&self) -> Vec<h::RecordOrderRequest> {
        self.pending_keys
            .iter()
            .map(|pending| h::RecordOrderRequest {
                helper: pending.function,
                shape: pending.listing.shape,
                fields: pending.fields.clone(),
                query: match &pending.query {
                    KeyQuery::List if pending.listing.class.is_some() => {
                        h::RecordOrderQuery::ClassKeys
                    }
                    KeyQuery::List => h::RecordOrderQuery::Keys { for_in: false },
                    KeyQuery::ForIn => h::RecordOrderQuery::Keys { for_in: true },
                    KeyQuery::Has(name) => h::RecordOrderQuery::Presence { name: name.clone() },
                },
            })
            .collect()
    }

    /// Rebuild the deferred key query helpers from the proved observation orders.
    pub(in crate::frontend) fn finish_key_queries(
        &mut self,
        program: &mut h::Program,
        proofs: &[h::RecordOrderResult],
    ) -> Result<()> {
        if proofs.len() != self.pending_keys.len() {
            return Err(typeudon_hir::Unsupported::reject(
                "deferred record key queries require one order proof each",
            ));
        }
        let pending = std::mem::take(&mut self.pending_keys);
        for (pending, proof) in pending.into_iter().zip(proofs.iter()) {
            let fallback = pending.fallback.clone();
            let built = self.rebuild_key_query(&pending, proof);
            let answer = match built {
                Ok(answer) => answer,
                Err(_) => return Err(typeudon_hir::Unsupported::reject(fallback)),
            };
            let return_type = key_return_type(&pending.query);
            program.functions.remove(&pending.function);
            self.install_key_function(
                &mut program.functions,
                pending.function,
                &pending.binding,
                return_type,
                answer,
                pending.span,
            )?;
        }
        Ok(())
    }

    fn rebuild_key_query(
        &mut self,
        pending: &PendingKeyQuery,
        proof: &h::RecordOrderResult,
    ) -> Result<h::Expr> {
        let fields = &pending.fields;
        match (&pending.query, proof) {
            (KeyQuery::List | KeyQuery::ForIn, h::RecordOrderResult::Keys(order)) => {
                let mut ordered = Vec::new();
                for id in order {
                    let Some(field) = fields.iter().find(|field| field.id == *id) else {
                        typeudon_hir::bail_unsupported!("a proved key is not a declared field");
                    };
                    ordered.push(field);
                }
                typeudon_frontend_registration::integer_keys::order_keys(&mut ordered, |field| {
                    &field.name
                });
                let mut items = Vec::new();
                for field in ordered {
                    let item = if field.optional {
                        let test = self.class_key_present(
                            pending.listing.shape,
                            field.id.0,
                            &pending.binding,
                            pending.span,
                        );
                        let value =
                            self.literal(h::Literal::String(field.name.clone()), pending.span);
                        h::ArrayItem::Guarded {
                            test,
                            when: true,
                            value,
                            kind: STRING,
                        }
                    } else {
                        h::ArrayItem::Element(
                            self.literal(h::Literal::String(field.name.clone()), pending.span),
                        )
                    };
                    items.push(item);
                }
                Ok(self.synthetic(
                    h::ExprKind::Array {
                        element: STRING,
                        items,
                    },
                    pending.span,
                ))
            }
            (KeyQuery::Has(name), h::RecordOrderResult::Presence) => {
                let inherited =
                    typeudon_frontend_registration::check::PROTOTYPE_KEYS.contains(&name.as_str());
                let field = fields.iter().find(|field| field.name == *name);
                if !inherited && let Some(optional) = field.filter(|field| field.optional) {
                    return Ok(self.class_key_present(
                        pending.listing.shape,
                        optional.id.0,
                        &pending.binding,
                        pending.span,
                    ));
                }
                Ok(self.literal(
                    h::Literal::Boolean(inherited || field.is_some()),
                    pending.span,
                ))
            }
            _ => Err(typeudon_hir::Unsupported::reject(pending.fallback.clone())),
        }
    }

    /// The own keys of the object held by `deferred.binding`.
    fn key_list(
        &mut self,
        facts: &ShapeFacts,
        tags: &mut HashMap<h::ShapeId, RecordTag>,
        deferred: &DeferredKeys,
    ) -> Result<h::Expr> {
        let listing = &deferred.listing;
        let binding = &deferred.binding;
        let span = deferred.span;
        let for_in = matches!(deferred.query, KeyQuery::ForIn);
        let checked = self.checked;
        let shape = listing.shape;
        if let Some(class) = &listing.class {
            let fields =
                class_enumerable_fields(self.checked, class, listing.shape, &self.field_aliases)?;
            holds_its_fields(
                self.checked,
                facts,
                class,
                &self.field_aliases,
                Some(&fields),
            )?;
            facts.class_key_order(shape, fields.iter().map(|field| field.name))?;
            let mut items = Vec::new();
            for field in &fields {
                let item = if field.optional {
                    let test = self.class_key_present(listing.shape, field.identity, binding, span);
                    let value = self.literal(h::Literal::String(field.name.to_owned()), span);
                    h::ArrayItem::Guarded {
                        test,
                        when: true,
                        value,
                        kind: STRING,
                    }
                } else {
                    h::ArrayItem::Element(
                        self.literal(h::Literal::String(field.name.to_owned()), span),
                    )
                };
                items.push(item);
            }
            return Ok(self.synthetic(
                h::ExprKind::Array {
                    element: STRING,
                    items,
                },
                span,
            ));
        }
        let fields = record_fields(checked, shape)?;
        let listed = |keys: &[h::FieldId]| {
            let mut keys = keys
                .iter()
                .map(|id| {
                    fields
                        .iter()
                        .find(|f| f.identity == id.0)
                        .expect("record keys belong to the checked layout")
                })
                .collect::<Vec<_>>();
            typeudon_frontend_registration::integer_keys::order_keys(&mut keys, |field| {
                &field.name
            });
            keys
        };
        match facts.record_keys(shape, fields, for_in)? {
            KeyOrder::Static(order) => {
                let mut items = Vec::new();
                for field in listed(&order) {
                    let item = if field.optional {
                        let test = self.key_present(shape, field, binding, span);
                        let value = self.literal(h::Literal::String(field.name.clone()), span);
                        h::ArrayItem::Guarded {
                            test,
                            when: true,
                            value,
                            kind: STRING,
                        }
                    } else {
                        h::ArrayItem::Element(
                            self.literal(h::Literal::String(field.name.clone()), span),
                        )
                    };
                    items.push(item);
                }
                Ok(self.synthetic(
                    h::ExprKind::Array {
                        element: STRING,
                        items,
                    },
                    span,
                ))
            }
            KeyOrder::Tagged(sequences) => {
                let tag = tags
                    .entry(shape)
                    .or_insert_with(|| RecordTag::new(shape, sequences));
                let (field, sequences) = (tag.field, tag.sequences.clone());
                let mut chain: Option<h::Expr> = None;
                for (index, sequence) in sequences.iter().enumerate().rev() {
                    let names: Vec<_> = listed(sequence)
                        .into_iter()
                        .map(|field| field.name.clone())
                        .collect();
                    let arm = self.string_array(&names, span);
                    let Some(rest) = chain.take() else {
                        chain = Some(arm);
                        continue;
                    };
                    let receiver = self.read(binding, span);
                    let held = self.synthetic(
                        h::ExprKind::Get {
                            target: h::FieldTarget::Object { shape, field },
                            receiver: Some(Box::new(receiver)),
                        },
                        span,
                    );
                    let at = self.literal(h::Literal::Number(index as f64), span);
                    let test = self.synthetic(
                        h::ExprKind::Binary {
                            operator: h::BinaryOperator::StrictEquality,
                            left: Box::new(held),
                            right: Box::new(at),
                        },
                        span,
                    );
                    chain = Some(self.synthetic(
                        h::ExprKind::Conditional {
                            test: Box::new(test),
                            yes: Box::new(arm),
                            no: Box::new(rest),
                        },
                        span,
                    ));
                }
                chain.ok_or_else(|| anyhow::anyhow!("a tagged shape has sequences"))
            }
            KeyOrder::Unavailable | KeyOrder::Copied => Err(unknown_keys()),
        }
    }

    /// Whether every object `listing` is asked of has `name`, itself or through its prototype.
    fn holds_key(
        &mut self,
        facts: &ShapeFacts,
        listing: &KeyListing,
        name: &str,
        binding: &h::Binding,
        span: oxc_span::Span,
    ) -> Result<h::Expr> {
        let inherited = typeudon_frontend_registration::check::PROTOTYPE_KEYS.contains(&name);
        let shape = listing.shape;
        if let Some(class) = &listing.class {
            let fields =
                class_enumerable_fields(self.checked, class, listing.shape, &self.field_aliases)?;
            holds_its_fields(
                self.checked,
                facts,
                class,
                &self.field_aliases,
                Some(&fields),
            )?;
            let held = inherited
                || class
                    .keys
                    .own
                    .iter()
                    .chain(&class.keys.prototype)
                    .any(|own| own == name);
            if !inherited && let Some(field) = fields.iter().find(|field| field.name == name) {
                if field.optional {
                    return Ok(self.class_key_present(
                        listing.shape,
                        field.identity,
                        binding,
                        span,
                    ));
                }
                return Ok(self.literal(h::Literal::Boolean(true), span));
            }
            return Ok(self.literal(h::Literal::Boolean(held), span));
        }
        let fields = record_fields(self.checked, shape)?;
        facts.record_keys(shape, fields, false)?;
        let field = fields.iter().find(|field| field.name == name);
        if !inherited && let Some(optional) = field.filter(|field| field.optional) {
            return Ok(self.key_present(shape, optional, binding, span));
        }
        Ok(self.literal(h::Literal::Boolean(inherited || field.is_some()), span))
    }

    fn key_present(
        &mut self,
        shape: h::ShapeId,
        field: &RecordField,
        binding: &h::Binding,
        span: oxc_span::Span,
    ) -> h::Expr {
        self.class_key_present(shape, field.identity, binding, span)
    }

    fn class_key_present(
        &mut self,
        shape: h::ShapeId,
        field: u32,
        binding: &h::Binding,
        span: oxc_span::Span,
    ) -> h::Expr {
        let receiver = self.read(binding, span);
        self.synthetic(
            h::ExprKind::Get {
                target: h::FieldTarget::ObjectPresence {
                    shape,
                    field: h::FieldId(field),
                    effect: h::PropertyPresenceEffect::Ordinary,
                },
                receiver: Some(Box::new(receiver)),
            },
            span,
        )
    }

    fn string_array(&mut self, keys: &[String], span: oxc_span::Span) -> h::Expr {
        let items = keys
            .iter()
            .map(|key| h::ArrayItem::Element(self.literal(h::Literal::String(key.clone()), span)))
            .collect();
        self.synthetic(
            h::ExprKind::Array {
                element: STRING,
                items,
            },
            span,
        )
    }
}

fn key_return_type(query: &KeyQuery) -> h::ValueType {
    match query {
        KeyQuery::List | KeyQuery::ForIn => h::ValueType::array(STRING),
        KeyQuery::Has(_) => h::ValueType::plain(h::ScalarKind::Boolean),
    }
}

/// The fields of `shape` for the proof on the prepared program; `None` where they are not its keys.
fn record_order_fields(
    checked: &crate::check::CheckedSource,
    shape: h::ShapeId,
) -> Option<Vec<h::RecordOrderField>> {
    let fields = record_fields(checked, shape).ok()?;
    Some(
        fields
            .iter()
            .map(|field| h::RecordOrderField {
                id: h::FieldId(field.identity),
                name: field.name.clone(),
                optional: field.optional,
            })
            .collect(),
    )
}

struct ClassEnumerableField<'a> {
    name: &'a str,
    identity: u32,
    optional: bool,
}

fn class_enumerable_fields<'a>(
    checked: &crate::check::CheckedSource,
    class: &'a ListedClass,
    shape: h::ShapeId,
    aliases: &HashMap<h::FieldId, h::FieldId>,
) -> Result<Vec<ClassEnumerableField<'a>>> {
    let mut fields = Vec::new();
    for name in &class.keys.own {
        let identity = checked
            .object_facts
            .class_field_declaration(shape, name)
            .map(|site| h::FieldId(site.0))
            .ok_or_else(unknown_keys)?;
        // The same physical slot aliases used by ordinary member lowering
        // authenticate inherited and redeclared field identities.
        let identity = aliases.get(&identity).copied().unwrap_or(identity);
        fields.push(ClassEnumerableField {
            name: name.as_str(),
            identity: identity.0,
            optional: class.keys.optional_own.contains(name),
        });
    }
    Ok(fields)
}

/// Fails unless the objects of every layout `class` names hold the fields its keys list.
/// Runtime optional-presence reads must select the same physical field as their receiver.
fn holds_its_fields(
    checked: &crate::check::CheckedSource,
    facts: &ShapeFacts,
    class: &ListedClass,
    aliases: &HashMap<h::FieldId, h::FieldId>,
    expected: Option<&[ClassEnumerableField<'_>]>,
) -> Result<()> {
    for shape in &class.shapes {
        let fields = class_enumerable_fields(checked, class, *shape, aliases)?;
        if let Some(expected) = expected {
            typeudon_hir::ensure_supported!(
                fields.iter().zip(expected).all(|(actual, expected)| {
                    !actual.optional || actual.identity == expected.identity
                }),
                "the keys of this object are not known at compile time: class instances do not share optional field storage"
            );
        } else {
            // Static consumers cannot read presence cells like the runtime queries above.
            facts.require_complete_class(*shape)?;
        }
        facts.class_instances(*shape)?;
    }
    Ok(())
}

fn unknown_keys() -> anyhow::Error {
    typeudon_hir::Unsupported::reject(
        "the keys of this object are not known at compile time: they require class instances with common keys or records with a checked key order",
    )
}

/// The properties of the record layout `shape`. A tuple is an array, whose keys are not these.
fn record_fields(
    checked: &crate::check::CheckedSource,
    shape: h::ShapeId,
) -> Result<&[RecordField]> {
    let record = checked
        .object_facts
        .record_shapes
        .get(&shape)
        .filter(|_| !checked.object_facts.tuple_shapes.contains(&shape))
        .ok_or_else(unknown_keys)?;
    typeudon_hir::ensure_supported!(
        !record.unstored_keys,
        "the keys of this object are not known at compile time: it shares its record with an object literal that has a method using `this`, `super` or `arguments`, or an accessor, which has no field in that record; declare the literal with a type that lists the method, or write an arrow function"
    );
    record
        .fields
        .iter()
        .all(|field| field.role == FieldRole::Declared)
        .then_some(record.fields.as_slice())
        .ok_or_else(unknown_keys)
}
