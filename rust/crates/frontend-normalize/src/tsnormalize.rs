use crate::check::SourceOffset;
use crate::check::{CheckedSource, ObjectFieldTarget};
use oxc_allocator::{Allocator, CloneIn, GetAllocator, Vec};
use oxc_ast::ast::*;
use oxc_ast_visit::VisitMut as _;
use oxc_semantic::{ScopeId, Scoping};
use oxc_span::{SPAN, Span};
use oxc_syntax::operator::AssignmentOperator;
use oxc_syntax::scope::ScopeFlags;
use oxc_syntax::symbol::{SymbolFlags, SymbolId};
use oxc_traverse::{Ancestor, BoundIdentifier, Traverse, TraverseCtx, traverse_mut};
use typeudon_frontend_registration::site::{
    Expr as CheckedExpr, Ident as CheckedIdent, InstancePosition, InstanceSpan, Site,
};
use typeudon_hir::{HashMap, HashSet};

use typeudon_frontend_support::tsnormalize::{array_append, class_instanceof, date_now, sequences};
pub use typeudon_frontend_support::tsnormalize::{
    const_table_keys, labeled_blocks, private_names, wrapped_functions,
};

mod accessors;
mod array_length_call;
pub mod behaviour_owner;
pub mod behaviour_self;
pub mod behaviour_views;
mod bigint_as_n;
mod bigint_constants;
mod callback_order;
pub use callback_order::contains_callback_loop;
mod capture_transport;
pub mod class_evaluation;
mod class_initializers;
pub use class_initializers::field_uses_receiver;
mod callable_arrays;
mod closed_results;
mod closure_cells;
mod closure_storage;
mod closure_views;
mod definite_defaults;
pub mod output;
mod retained_source;
pub use definite_defaults::DefaultFacts;
mod certified_read_copies;
mod destructure;
mod dictionary;
pub mod enums;
mod error_members;
mod evaluation_order;
mod first_statement;
mod function_tags;
mod function_temps;
pub use function_temps::ReceiverTemp;
mod generator_collect;
mod generator_delegate;
mod generator_loops;
mod generator_pairs;
mod generator_received;
mod held_iterators;
pub mod host;
mod iife;
use typeudon_frontend_registration::lexical_identity;
mod lexical_queries;
mod lexical_timeline;
mod list_element;
pub mod literal_keys;
mod literal_substitution;
mod local_functions;
pub mod method_fields;
mod module_iife;
mod named_sort;
mod neutral_literal;
mod nominal_enum_output;
mod number_long;
mod operand_order;
mod ordinary_calls;
pub mod ordinary_scalar_reads;
pub mod sub_behaviour_helpers;
pub use ordinary_calls::OrdinaryDeclaration;
mod tagged_literals;
mod tuple_spread_host;
pub use operand_order::{only_reads, reads_getter, repeatable_read};
use typeudon_frontend_registration::lexical_arguments;
mod optional;
pub use optional::{direct_checked_view_chain, elide_proven_present_optional_members};
mod parameters;
mod rest_tuple;
mod sort_scopes;
pub mod synthesized_functions;
mod tagged_templates;

#[derive(Clone, Copy, Debug)]
pub enum SyntheticBinding {
    Native(crate::hir::NativeKind),
    /// The flag of a `do` loop whose condition is moved to the top of the body: true until the
    /// first pass has started.
    FirstPass,
    Receiver(ReceiverTemp),
    /// An operand, or the value of a lazy operator, read into a local so that an assertion `E!`
    /// after it is tested where it is evaluated. `origin` is the span of the operand in the
    /// source, which the checker keyed its type by, and `value` the span of what it evaluates
    /// inside any parentheses, which is where the lowering converts a number to text.
    /// The text of an operand that is converted before a later callback runs.
    ConvertedText,
    Spilled {
        origin: Span,
        value: Span,
    },
    Constructed {
        origin: Span,
        shape: crate::hir::ShapeId,
    },
    DestructureRoot {
        origin: typeudon_frontend_registration::site::Site<
            typeudon_frontend_registration::site::ObjectPattern,
        >,
    },
    ArrayDestructureRoot {
        origin: typeudon_frontend_registration::site::Site<
            typeudon_frontend_registration::site::ArrayPattern,
        >,
    },
    /// The root an object pattern over a view is bound to: a value of the view.
    ViewDestructureRoot {
        view: crate::hir::ViewId,
    },
    DestructureValue {
        property:
            typeudon_frontend_registration::site::Site<typeudon_frontend_registration::site::Ident>,
    },
    /// The element an array pattern with a default reads at a position, before the default
    /// replaces `undefined`: the element type of the pattern's array, with `undefined`.
    ArrayElementValue {
        /// The position of the pattern the value is read from.
        index: usize,
        origin: typeudon_frontend_registration::site::Site<
            typeudon_frontend_registration::site::ArrayPattern,
        >,
    },
    /// The array of cooked strings a tagged template passes to its tag, declared once at the
    /// module level: a `readonly string[]` whose initializer is the literal of the declaration.
    TemplateStrings,
    /// The one object of a module function read as a value of a closure signature, declared once
    /// at the module level: a value of the signature's view.
    FunctionValue {
        view: crate::hir::ViewId,
    },
}

/// A checked operation emitted by normalization, retained in the same AST arena.
#[derive(Clone, Copy)]
pub struct NormalizedReceiverInitialization {
    pub owner: SourceOffset,
    pub site: Site<CheckedExpr>,
    pub operation: crate::hir::ReceiverInitializationOperation,
}

/// One conversion receipt has a raw authored endpoint and a deferred read endpoint.
#[derive(Clone, Copy)]
enum OrderedNumberText {
    Raw(InstanceSpan),
    Deferred(InstanceSpan),
}

/// The exact source key of a selected computed place, retained only on the
/// generated read of that same place.
#[derive(Clone, Copy)]
struct OrderedPlaceKey {
    place: Site<CheckedExpr>,
    source: Site<CheckedExpr>,
}

/// Source-keyed authority created by an ordered rewrite must be committed
/// only with the actual replacement tree. Scratch symbol/reference facts
/// use their own generated identities and are not source-keyed receipts.
#[derive(Default)]
struct OrderedSourceReceipts {
    list_stores: HashSet<Site<CheckedExpr>>,
    ordered_number_text: HashMap<oxc_allocator::Address, OrderedNumberText>,
    ordered_place_keys: HashMap<oxc_allocator::Address, OrderedPlaceKey>,
    hoisted_sequences: bool,
}

#[derive(Default)]
pub struct Bindings {
    /// Generated class and exact entry method registered for the checked callable view.
    output_callables: HashMap<crate::hir::ShapeId, SourceOffset>,
    /// The variables that hand an array's element to a checked observation outside the generator
    /// that walks the array: the loop variable, its copies and the variable of the consumer.
    pub observed_elements: HashMap<SymbolId, typeudon_hir::IterationObservation>,
    // Evidence only. A copied source position cannot stand for the operation's allocation.
    receiver_initializations:
        HashMap<oxc_allocator::Address, Option<NormalizedReceiverInitialization>>,
    // Evidence only: observing calls does not by itself change the normalized source.
    ordinary_calls: ordinary_calls::OrdinaryCalls,
    ordinary_scalar_reads: ordinary_scalar_reads::RetainedReads,
    certified_read_copies: certified_read_copies::ReadCopies,
    capture_origins: capture_transport::CaptureOrigins,
    /// Constructor and lifted-body bindings share the source declaration's
    /// projection only if its entire tag component survives normalization.
    bound_entries: HashMap<
        typeudon_frontend_registration::site::InstancePosition,
        std::vec::Vec<closure_views::BoundEntry>,
    >,
    /// Evidence only: a direct local function could not carry an enclosing lexical declaration.
    /// Use only if the exact retained variable later has no ordinary or synthetic runtime type.
    unlifted_lexical_bindings: HashSet<oxc_allocator::Address>,
    pub locals: HashMap<SymbolId, SyntheticBinding>,
    pub native_calls: HashMap<oxc_syntax::reference::ReferenceId, crate::hir::NativeMember>,
    /// A read of the constant that holds the strings of a tagged template, with the start of the
    /// name of its declaration, which the lowering keys the module's variables by.
    pub template_reads: HashMap<oxc_syntax::reference::ReferenceId, SourceOffset>,
    /// The module functions a pass wrote, which the checker never saw, by the start of their name
    /// (the identity of the function): the signature the pass states for each.
    pub synthesized_functions: HashMap<SourceOffset, crate::check::MethodSignature>,
    /// The module functions actually materialized from numeric tags, by the generated name's start.
    tag_materializations: HashSet<SourceOffset>,
    /// A call of such a function, by the reference of its callee: the checker has no call fact
    /// for it.
    pub function_reads: HashMap<oxc_syntax::reference::ReferenceId, crate::hir::FunctionId>,
    /// Reference of the receiver inside a generated finite spread copy.
    tuple_snapshots: HashMap<oxc_syntax::reference::ReferenceId, Site<CheckedExpr>>,
    /// The checked operand held by this normalization-created tuple read.
    tuple_spread_reads: HashMap<oxc_syntax::reference::ReferenceId, Site<CheckedExpr>>,
    /// The checked binding key of a read that object destructuring generated, by the actual
    /// receiver reference it created. This does not grant access to the view's write helpers.
    view_binding_reads: HashMap<oxc_syntax::reference::ReferenceId, Site<CheckedIdent>>,
    pub parameter_fields: HashMap<SourceOffset, ObjectFieldTarget>,
    /// The generated target belongs to an authored field initializer actually
    /// moved into its declaring constructor, rather than a parameter property.
    moved_initializer_fields: HashSet<SourceOffset>,
    pub getter_calls: HashMap<SourceOffset, crate::hir::FunctionId>,
    /// The setter calls an assignment statement became, by the property's offset.
    pub setter_calls: HashMap<SourceOffset, crate::hir::FunctionId>,
    /// Library calls whose native implementation takes a tag or closure object.
    output_callbacks: output::callbacks::Callbacks,
    /// Members that need property syntax when emitting executable source.
    output_accessors: HashMap<SourceOffset, output::Property>,
    /// The same checked held iterator operands that lowering resumes through next().
    /// Printable JavaScript must use the generated iterator's next protocol, not assume
    /// that the generated storage class implements the native iterable protocol.
    output_held_loops: HashSet<typeudon_frontend_registration::site::InstanceSpan>,
    /// Evidence only: the exact generated literal of a checked yielded/finished iterator
    /// result arm. If output retains the authored source, no projection is needed.
    output_held_discriminants: HashMap<crate::check::SourceSpan, bool>,
    /// Generated protocol parameters whose printed signature accepts the omitted value
    /// of a zero-argument `next` or `return` call; lowering keeps its own optionality.
    output_optional_parameters: HashSet<crate::check::SourceSpan>,
    /// Direct authored optional members whose generated receiver test can be restored
    /// in printable TypeScript without changing its evaluation or identity.
    output_optional_members: HashMap<crate::check::SourceSpan, optional::PrintableMember>,
    /// Actual generated record type's accessor members by field identity and
    /// member ordinal; the accessor rewrite owns their generated method names.
    output_record_accessors: HashMap<SourceOffset, std::vec::Vec<(usize, SourceOffset)>>,
    /// Direct-lift output carries a real ECMAScript receiver where HIR carries
    /// its symbolic class. The executable projection authenticates actual sites.
    output_direct_lifts: typeudon_frontend_registration::static_receivers::DirectLifts,
    output_static_this: HashMap<SourceOffset, crate::hir::ShapeId>,
    output_private_lexical: typeudon_frontend_registration::static_receivers::PrivateLexical,
    output_nominal_homes: std::vec::Vec<nominal_enum_output::QualifiedHome>,
    pub accessor_calls:
        HashMap<oxc_syntax::reference::ReferenceId, crate::check::ObjectMethodTarget>,
    pub rewritten_accessors: bool,
    pub rewritten_optional_chains: bool,
    pub rewritten_class_evaluation: bool,
    rewritten_held_annotations: bool,
    pub rewritten_instanceof: bool,
    pub rewritten_labeled_blocks: bool,
    pub rewritten_sort_comparisons: bool,
    pub rewritten_tagged_literals: bool,
    pub rewritten_sequences: bool,
    /// The `now` properties that `new Date().getTime()` and `+new Date()` became, by the start of
    /// the expression they replace: no checker fact names them, since they are not in the source.
    pub date_now_rewritten: HashSet<SourceOffset>,
    pub rewritten_appends: bool,
    /// The declarations of the getters and setters that became methods, by the start of the name.
    pub getter_methods: HashSet<SourceOffset>,
    /// The declaration of each half of an accessor pair that one class declares both of, by the
    /// start of its name, with the declaration of the other half.
    pub accessor_partners: HashMap<SourceOffset, SourceOffset>,
    /// Implicit constructors introduced to evaluate ordinary field defaults.
    pub ordinary_constructors: HashSet<crate::hir::ShapeId>,
    pub default_constructors: HashSet<crate::hir::ShapeId>,
    pub rewritten_nameof: bool,
    rewritten_decorators: bool,
    pub rewritten_string_calls: bool,
    pub rewritten_array_calls: bool,
    /// Actual generated plain list-store statements, by whole assignment
    /// site. Source-keyed evidence is published only on a committed rewrite.
    pub list_stores: HashSet<Site<CheckedExpr>>,
    ordered_source_receipts: std::vec::Vec<OrderedSourceReceipts>,
    ordered_number_text: HashMap<oxc_allocator::Address, OrderedNumberText>,
    ordered_place_keys: HashMap<oxc_allocator::Address, OrderedPlaceKey>,
    pub inlined_invoked_arrows: bool,
    pub hoisted_sequences: bool,
    pub rewritten_uninitialized: bool,
    pub rewritten_constant_lets: bool,
    pub rewritten_host_defaults: bool,
    /// The `numberToUdonLong` calls that became `toUdonLong`, by their property offset.
    pub number_long_rewritten: HashSet<SourceOffset>,
    /// The dispatches of function values. One of a signature that no function has holds no
    /// statement.
    pub dispatches: HashSet<crate::hir::FunctionId>,
    /// The type of a proved `!` array or list field that starts from its empty value, by the start
    /// of the field's name.
    pub default_fields: HashMap<SourceOffset, crate::hir::ValueType>,
    /// The `[]` written as such a field's start value, by its start: the element kind the
    /// checker would have recorded for it.
    pub default_array_literals: HashMap<SourceOffset, crate::hir::ArrayElementKind>,
    /// The `new UdonList<E>()` written as such a field's start value, by its start: the list
    /// kind the checker would have recorded for it.
    pub default_list_constructions: HashMap<SourceOffset, crate::hir::NativeArrayKind>,
    /// Closure storage projection prepared against the pre-cell program; applied after views.
    closure_storage_prepared: closure_storage::PreparedStorage,
    callable_direct_entries: closure_storage::DirectEntries,
    closure_storage_copy_origins: Option<typeudon_frontend_support::generics::CopyOrigins>,
}

impl Bindings {
    /// What the class member declared under `name` answers to. The step that wrote a setter as a
    /// method recorded it by the declaration; its spelling here is one an author can write too.
    pub fn member_name(&self, name: &IdentifierName<'_>) -> crate::hir::MemberName {
        match self.output_accessors.get(&SourceOffset(name.span.start)) {
            Some(output::Property::Setter(property)) => {
                crate::hir::MemberName::Setter(property.clone())
            }
            Some(output::Property::Getter) | None => {
                crate::hir::MemberName::Property(name.name.to_string())
            }
        }
    }
    /// Authenticates a field's moved initializer, not a starting layout value.
    /// The same target receipt is used for the generated constructor store.
    pub fn moved_initializer(&self, owner: crate::hir::ShapeId, field: SourceOffset) -> bool {
        self.moved_initializer_fields.contains(&field)
            && self
                .parameter_fields
                .get(&field)
                .is_some_and(|target| target.shape == owner && target.field == field.0)
    }

    pub fn ordinary_scalar_binding(&self, address: oxc_allocator::Address) -> bool {
        self.ordinary_scalar_reads.contains_binding(address)
    }

    pub fn ordinary_scalar_read(
        &self,
        read: &IdentifierReference<'_>,
        binding: oxc_allocator::Address,
    ) -> Option<&typeudon_hir::constant::Constant> {
        self.ordinary_scalar_reads.value(read, binding)
    }

    fn generated_target(&self, call: &CallExpression<'_>) -> Option<crate::hir::FunctionId> {
        use oxc_allocator::UnstableAddress;
        self.capture_origins
            .calls
            .get(&call.unstable_address())
            .copied()
            .flatten()
    }

    /// Both implicit construction and behaviour startup run the original call.
    /// Require the selected lift of that allocation and the emitted function.
    pub fn ordinary_field_default(
        &self,
        checked: &CheckedSource,
        expression: &Expression<'_>,
        ty: crate::hir::ValueType,
    ) -> Option<crate::check::FieldDefault> {
        checked.ordinary_field_default(expression, ty, &|call| {
            self.generated_target(call)
                .filter(|id| self.ordinary_generated_function(*id))
        })
    }

    pub fn ordinary_generated_function(&self, function: crate::hir::FunctionId) -> bool {
        self.capture_origins.functions.contains(&function)
    }

    pub fn ordinary_capture_parameter(
        &self,
        function: crate::hir::FunctionId,
        ordinal: usize,
    ) -> Option<(oxc_allocator::Address, &typeudon_hir::constant::Constant)> {
        self.ordinary_scalar_reads
            .capture_parameter(function, ordinal)
    }

    pub fn unlifted_lexical_binding(&self, address: oxc_allocator::Address) -> bool {
        self.unlifted_lexical_bindings.contains(&address)
    }

    fn begin_ordered_source_receipts(&mut self) {
        self.ordered_source_receipts
            .push(OrderedSourceReceipts::default());
    }

    fn finish_ordered_source_receipts(&mut self, commit: bool) {
        let receipts = self
            .ordered_source_receipts
            .pop()
            .expect("ordered receipt scope");
        if commit {
            for store in receipts.list_stores {
                self.record_list_store(store);
            }
            for (address, receipt) in receipts.ordered_number_text {
                self.record_ordered_number_text(address, receipt);
            }
            for (address, receipt) in receipts.ordered_place_keys {
                self.record_ordered_place_key(address, receipt);
            }
            if receipts.hoisted_sequences {
                self.record_hoisted_sequence();
            }
        }
    }

    fn record_ordered_number_text(
        &mut self,
        address: oxc_allocator::Address,
        receipt: OrderedNumberText,
    ) {
        if let Some(scope) = self.ordered_source_receipts.last_mut() {
            scope.ordered_number_text.insert(address, receipt);
        } else {
            self.ordered_number_text.insert(address, receipt);
        }
    }

    fn record_ordered_place_key(
        &mut self,
        address: oxc_allocator::Address,
        receipt: OrderedPlaceKey,
    ) {
        if let Some(scope) = self.ordered_source_receipts.last_mut() {
            scope.ordered_place_keys.insert(address, receipt);
        } else {
            self.ordered_place_keys.insert(address, receipt);
        }
    }

    /// A computed place keeps its own authored key site, unless its actual
    /// selected key read was generated by the committed ordered snapshot.
    pub fn ordered_place_key_site(
        &self,
        member: &ComputedMemberExpression<'_>,
    ) -> Site<CheckedExpr> {
        use oxc_allocator::GetAddress;
        self.ordered_place_keys
            .get(&member.expression.address())
            .filter(|receipt| receipt.place == Site::of_oxc_span(member.span))
            .map_or_else(
                || Site::of_oxc_expr(&member.expression),
                |receipt| receipt.source,
            )
    }

    /// The committed eager snapshot moves the ordinary Number text receipt
    /// from the exact raw allocation to the exact generated read. An authored
    /// neighbour (including a copied source span) keeps its own checked site.
    pub fn number_text_site(
        &self,
        address: oxc_allocator::Address,
        span: InstanceSpan,
    ) -> Option<InstanceSpan> {
        match self.ordered_number_text.get(&address) {
            Some(OrderedNumberText::Deferred(receipt)) => Some(*receipt),
            Some(OrderedNumberText::Raw(raw)) if *raw == span => None,
            _ => Some(span),
        }
    }

    fn record_hoisted_sequence(&mut self) {
        if let Some(scope) = self.ordered_source_receipts.last_mut() {
            scope.hoisted_sequences = true;
        } else {
            self.hoisted_sequences = true;
        }
    }

    fn record_list_store(&mut self, site: Site<CheckedExpr>) {
        if let Some(scope) = self.ordered_source_receipts.last_mut() {
            scope.list_stores.insert(site);
        } else {
            self.list_stores.insert(site);
            self.rewritten_array_calls = true;
        }
    }

    pub fn tuple_snapshot_site(&self, operand: &Expression<'_>) -> Option<Site<CheckedExpr>> {
        let Expression::Identifier(read) = operand else {
            return None;
        };
        self.tuple_snapshots.get(&read.reference_id.get()?).copied()
    }

    /// A direct spread uses its own expression site. Only an actual generated tuple read uses
    /// the checked site's identity recorded before normalization moved the operand.
    pub fn tuple_spread_site(&self, operand: &Expression<'_>) -> Site<CheckedExpr> {
        if let Expression::Identifier(read) = operand
            && let Some(site) = read
                .reference_id
                .get()
                .and_then(|reference| self.tuple_spread_reads.get(&reference))
        {
            return *site;
        }
        Site::of_oxc_expr(operand)
    }

    /// Which checked view member this static read selects. A generated receiver may only use
    /// the key recorded for its own read, never the authored member table on a key mismatch.
    pub fn view_field_read(
        &self,
        member: &StaticMemberExpression<'_>,
        checked: &CheckedSource,
    ) -> Option<(crate::hir::ViewId, crate::hir::ViewMemberId)> {
        if let Expression::Identifier(receiver) = &member.object
            && let Some(key) = receiver
                .reference_id
                .get()
                .and_then(|reference| self.view_binding_reads.get(&reference))
        {
            return (*key == Site::of_oxc_name(&member.property))
                .then_some(key)
                .and_then(|key| checked.view_facts.view_binding_fields.get(key).copied());
        }
        checked
            .view_facts
            .view_fields
            .get(&SourceOffset(member.property.span.start))
            .copied()
    }

    pub fn is_empty(&self) -> bool {
        self.output_nominal_homes.is_empty()
            && !self.rewritten_accessors
            && !self.rewritten_optional_chains
            && !self.rewritten_held_annotations
            && !self.rewritten_class_evaluation
            && !self.rewritten_instanceof
            && !self.rewritten_labeled_blocks
            && !self.rewritten_sort_comparisons
            && !self.rewritten_tagged_literals
            && !self.rewritten_sequences
            && self.date_now_rewritten.is_empty()
            && !self.rewritten_appends
            && !self.rewritten_nameof
            && !self.rewritten_decorators
            && !self.rewritten_string_calls
            && !self.rewritten_array_calls
            && self.list_stores.is_empty()
            && !self.inlined_invoked_arrows
            && !self.hoisted_sequences
            && !self.rewritten_uninitialized
            && !self.rewritten_constant_lets
            && !self.rewritten_host_defaults
            && self.number_long_rewritten.is_empty()
            && self.locals.is_empty()
            && self.default_fields.is_empty()
            && self.default_array_literals.is_empty()
            && self.default_list_constructions.is_empty()
            && self.synthesized_functions.is_empty()
            && self.tag_materializations.is_empty()
            && self.function_reads.is_empty()
            && self.parameter_fields.is_empty()
            && self.moved_initializer_fields.is_empty()
            && self.getter_calls.is_empty()
            && self.setter_calls.is_empty()
            && self.output_callbacks.is_empty()
            && self.output_accessors.is_empty()
            && self.output_held_loops.is_empty()
            && self.output_optional_parameters.is_empty()
            && self.getter_methods.is_empty()
            && self.accessor_partners.is_empty()
            && self.default_constructors.is_empty()
    }
}

pub struct Normalization<'a> {
    pub scoping: Scoping,
    pub bindings: Bindings,
    // Ordinary-call receipts name actual allocations in the borrowed AST arena.
    arena: std::marker::PhantomData<&'a Allocator>,
}

impl<'a> Normalization<'a> {
    /// A represented generator can remain for an authored type query. Only
    /// the generated class has a runtime role once every value use is gone.
    pub fn type_only_generator(&self, function: &Function<'a>, checked: &CheckedSource) -> bool {
        let Some(id) = function.id.as_ref() else {
            return false;
        };
        let Some(symbol) = id.symbol_id.get() else {
            return false;
        };
        let position =
            typeudon_frontend_registration::site::InstancePosition::from_oxc(id.span.start);
        checked
            .held_iterators
            .calls
            .values()
            .any(|it| it.generator == position)
            && self
                .scoping
                .get_resolved_references(symbol)
                .all(|reference| lexical_queries::type_read(reference.flags()))
    }

    pub fn retain_ordinary_scalar_reads(
        &mut self,
        source: ordinary_scalar_reads::SourceReads<'a>,
        program: &Program<'a>,
    ) {
        // Candidate templates are only needed during proof transport, not during HIR lowering.
        let copies = std::mem::take(&mut self.bindings.certified_read_copies);
        self.bindings.ordinary_scalar_reads = source.retain(
            program,
            &self.scoping,
            &copies,
            &self.bindings.capture_origins,
        );
    }
    /// The exact normalized operation that this retained arena allocation emitted.
    pub fn receiver_initialization(
        &self,
        address: oxc_allocator::Address,
    ) -> Option<NormalizedReceiverInitialization> {
        self.bindings
            .receiver_initializations
            .get(&address)
            .copied()
            .flatten()
    }

    /// Qualification of an actual retained declaration while the lowerer catalogs it.
    pub fn ordinary_declaration(&self, function: &Function<'a>) -> Option<OrdinaryDeclaration<'a>> {
        self.bindings
            .ordinary_calls
            .retained_declaration(function, &self.scoping)
    }

    /// Verify the original checked selection at the actual retained normalized call.
    /// The declaration must be obtained while cataloguing this same program. A missing witness
    /// is not a refusal to compile; it cannot justify caller-derived facts.
    pub fn ordinary_project_callee(
        &self,
        call: &CallExpression<'_>,
        declaration: OrdinaryDeclaration<'a>,
        checked: crate::check::ProjectFunctionCall,
    ) -> Option<crate::hir::FunctionId> {
        self.bindings
            .ordinary_calls
            .resolve(call, declaration, checked, &self.scoping)
    }
    pub fn ordinary_generated_callee(
        &self,
        call: &CallExpression<'_>,
        declaration: OrdinaryDeclaration<'a>,
        target: crate::hir::FunctionId,
    ) -> Option<crate::hir::FunctionId> {
        if self.bindings.generated_target(call) != Some(target) {
            return None;
        }
        self.bindings
            .ordinary_calls
            .resolve_target(call, declaration, target, &self.scoping)
    }
}

/// The passes that give every program its JavaScript before the host stage: a `#name` is an
/// ordinary private member and the enums are written out as their values, which Node has no
/// declaration of.
pub fn prepare_javascript<'a>(
    allocator: &'a Allocator,
    program: &mut Program<'a>,
    checked: &CheckedSource,
) -> anyhow::Result<()> {
    private_names::mark_private(program);
    enums::normalize(allocator, program, checked)
}

#[allow(clippy::too_many_arguments)]
pub fn normalize<'a>(
    allocator: &'a Allocator,
    program: &mut Program<'a>,
    scoping: Scoping,
    checked: &mut CheckedSource,
    default_facts: &DefaultFacts,
    class_evaluation_rewritten: bool,
    copies: Option<&typeudon_frontend_support::generics::ProgramCopies>,
    copy_origins: Option<&typeudon_frontend_support::generics::CopyOrigins>,
    source_reads: Option<&ordinary_scalar_reads::SourceReads<'a>>,
) -> anyhow::Result<Normalization<'a>> {
    normalize_with_layout(
        allocator,
        program,
        scoping,
        checked,
        default_facts,
        class_evaluation_rewritten,
        copies,
        copy_origins,
        source_reads,
        held_iterators::Layout::Runtime,
    )
}

/// Generic instantiation copies for a lowered program and their source-origin map.
pub struct ProgramInstantiation<'a> {
    pub copies: Option<&'a typeudon_frontend_support::generics::ProgramCopies>,
    pub origins: Option<&'a typeudon_frontend_support::generics::CopyOrigins>,
}

/// Reference outputs retain the actual receiver of a held behaviour iterator,
/// just as an iterator of an ordinary class does.
pub fn normalize_printable<'a>(
    allocator: &'a Allocator,
    program: &mut Program<'a>,
    scoping: Scoping,
    checked: &mut CheckedSource,
    default_facts: &DefaultFacts,
    class_evaluation_rewritten: bool,
    instantiation: ProgramInstantiation<'_>,
) -> anyhow::Result<Normalization<'a>> {
    normalize_with_layout(
        allocator,
        program,
        scoping,
        checked,
        default_facts,
        class_evaluation_rewritten,
        instantiation.copies,
        instantiation.origins,
        None,
        held_iterators::Layout::Printable,
    )
}

/// Select the runtime representation of an actual method retained by normalization.
/// An unused class may have no selected instance layout, so the caller uses this boundary
/// only for members in its actual emission inventory. No second declaration scan is needed.
pub fn runtime_method_signature<'b>(
    checked: &'b CheckedSource,
    method: &MethodDefinition<'_>,
) -> anyhow::Result<&'b crate::check::MethodSignature> {
    use oxc_span::GetSpan;
    // The selected inventory has already checked the ordinary key. The exact
    // normalized key's position is the identity used by the scalar catalog.
    let identity = SourceOffset(method.key.span().start);
    generator_loops::residual_method(checked, method, identity)?;
    checked
        .project_calls
        .method_signatures
        .get(&identity)
        .ok_or_else(missing_method_signature)
}

fn missing_method_signature() -> anyhow::Error {
    anyhow::anyhow!("method lacks a tsrs-resolved scalar signature")
}

/// The runtime layout of a held behaviour iterator is not a standalone object
/// reference; a requested reference output needs the existing printable copy.
pub fn needs_printable_held_iterator_owner(
    program: &Program<'_>,
    scoping: &Scoping,
    checked: &CheckedSource,
) -> bool {
    held_iterators::needs_printable_owner(program, scoping, checked)
}

/// Copies of a body and newly published method signatures contain
/// nodes that no existing scope owns.
fn rebuilt(program: &Program<'_>) -> Scoping {
    oxc_semantic::SemanticBuilder::new()
        .build(program)
        .semantic
        .into_scoping()
}

/// Publish checked parameter annotations before the other passes can replace
/// method signatures or move their declaration homes.
fn prepare_retained_types<'a>(
    allocator: &'a Allocator,
    program: &mut Program<'a>,
    scoping: Scoping,
    checked: &CheckedSource,
    copies: Option<&typeudon_frontend_support::generics::ProgramCopies>,
    copy_origins: Option<&typeudon_frontend_support::generics::CopyOrigins>,
) -> (Scoping, retained_source::RootTypes) {
    if let (Some(copies), Some(origins)) = (copies, copy_origins) {
        method_fields::copied_method_parameters(allocator, program, checked, copies, origins);
    }
    let mut retained_root_types =
        retained_source::RootTypes::capture(program, &scoping, checked, copies, copy_origins);
    let scoping = if method_fields::retain_nominal_parameters(
        allocator,
        program,
        checked,
        &scoping,
        &mut retained_root_types,
    ) {
        rebuilt(program)
    } else {
        scoping
    };
    (scoping, retained_root_types)
}

#[allow(clippy::too_many_arguments)]
fn normalize_with_layout<'a>(
    allocator: &'a Allocator,
    program: &mut Program<'a>,
    scoping: Scoping,
    checked: &mut CheckedSource,
    default_facts: &DefaultFacts,
    class_evaluation_rewritten: bool,
    copies: Option<&typeudon_frontend_support::generics::ProgramCopies>,
    copy_origins: Option<&typeudon_frontend_support::generics::CopyOrigins>,
    source_reads: Option<&ordinary_scalar_reads::SourceReads<'a>>,
    held_layout: held_iterators::Layout,
) -> anyhow::Result<Normalization<'a>> {
    if matches!(held_layout, held_iterators::Layout::Printable) {
        closure_views::retain_receivers(&mut checked.function_tags)?;
    }
    let (scoping, retained_root_types) =
        prepare_retained_types(allocator, program, scoping, checked, copies, copy_origins);
    let scoping = closed_results::erase_signatures(program, checked, scoping);
    wrapped_functions::normalize(allocator, program);
    // Before every other pass: the members of the Error subclasses are functions like the rest.
    let mut receiver_initializations = HashMap::default();
    let scoping = if matches!(held_layout, held_iterators::Layout::Runtime)
        && error_members::normalize(allocator, program, checked, &mut receiver_initializations)
    {
        rebuilt(program)
    } else {
        scoping
    };
    // Select a literal's header before a pass can duplicate its site. Each copy
    // of an operand gets its own references when the scoping is rebuilt.
    let mut bindings = Bindings {
        receiver_initializations,
        rewritten_class_evaluation: class_evaluation_rewritten,
        rewritten_tagged_literals: tagged_literals::normalize(allocator, program, checked),
        ..Bindings::default()
    };
    let scoping = if bindings.rewritten_tagged_literals {
        rebuilt(program)
    } else {
        scoping
    };
    // Before every other pass over generators, which read the loops it writes.
    let paired = generator_pairs::normalize(allocator, program, checked);
    // Before the delegation, which reads the `yield*` statements it leaves.
    let received = generator_received::normalize(allocator, program, checked);
    // Before the collection and the loops, which read the loops it writes.
    let scoping =
        if generator_delegate::normalize(allocator, program, checked) || received || paired {
            rebuilt(program)
        } else {
            scoping
        };
    let scoping = if literal_substitution::materialize_nested_before_lifts(
        allocator,
        program,
        &scoping,
        checked,
        source_reads,
    ) {
        rebuilt(program)
    } else {
        scoping
    };
    let (scoping, early_calls) = local_functions::normalize(
        allocator,
        program,
        scoping,
        checked,
        &mut bindings,
        local_functions::Select::CaptureFree,
        local_functions::CaptureInputs {
            source: source_reads,
            cells: None,
        },
    )?;
    let mut helper_copies = std::vec::Vec::new();
    let mut collected_generators = typeudon_hir::HashSet::default();
    let (mut scoping, collected_calls) = generator_collect::normalize(
        allocator,
        program,
        scoping,
        checked,
        &mut bindings,
        &mut helper_copies,
        &mut collected_generators,
    );
    // A `return yield*` whose result a collector discards became a delegated statement; the
    // delegation pass writes it as the forwarding loop the loop expansion reads.
    if generator_delegate::normalize(allocator, program, checked) {
        scoping = rebuilt(program);
    }
    let mut generator_flags = std::vec::Vec::new();
    let (scoping, _) = generator_loops::normalize(
        allocator,
        program,
        scoping,
        checked,
        &bindings,
        &mut generator_flags,
        copies,
        &collected_generators,
    )?;
    // `yield*` whose result is used is written out by the loop expansion inside a collecting
    // helper; the yields the expansion forward become pushes here.
    let scoping =
        if generator_collect::expand_copied_delegations(allocator, program, &helper_copies) {
            rebuilt(program)
        } else {
            scoping
        };
    // After the loops inside the bodies are written out, whose `yield`s are gone then.
    let scoping = held_iterators::normalize(
        allocator,
        program,
        scoping,
        checked,
        held_layout,
        &mut bindings,
        held_iterators::RetainedInputs::new(copies, &retained_root_types),
    )?;
    bindings.closure_storage_copy_origins =
        copy_origins.cloned().filter(|origins| !origins.is_empty());
    let storage_copy_origins = bindings.closure_storage_copy_origins.as_ref();
    bindings.closure_storage_prepared = closure_storage::prepare_storage(
        allocator,
        program,
        &scoping,
        checked,
        storage_copy_origins,
    );
    let (scoping, captured_properties, cell_entry_types) =
        closure_cells::normalize(allocator, program, scoping, checked, |read| {
            source_reads.is_some_and(|source| source.undefined_read(read))
        })?;
    let scoping = definite_defaults::normalize(
        allocator,
        program,
        scoping,
        checked,
        default_facts,
        &mut bindings,
    );
    // Install the parameter assignments at body entry first. Field
    // initialization then prepends its stores at that same boundary, after
    // super and before both the assignments and the authored body.
    let scoping = if checked.object_facts.parameter_properties.is_empty() {
        scoping
    } else {
        let mut properties = ParameterProperties {
            checked,
            captured_properties: &captured_properties,
            assignments: HashMap::default(),
            bindings: &mut bindings,
        };
        traverse_mut(&mut properties, allocator, program, scoping, ())
    };
    // Before the sequences: the stores it writes are constructor statements like any other.
    let initialized = class_initializers::normalize(allocator, program, checked, &mut bindings);
    let scoping = if initialized {
        rebuilt(program)
    } else {
        scoping
    };
    // Before the labeled blocks, which the rewrite of a loop test writes.
    let sequenced = sequences::normalize(allocator, program, &scoping);
    let scoping = if sequenced.is_some() {
        rebuilt(program)
    } else {
        scoping
    };
    let blocked = labeled_blocks::normalize(allocator, program);
    // The scoping of the checked text does not describe a comparison written in place.
    let scoping = if blocked { rebuilt(program) } else { scoping };
    let named = named_sort::normalize(
        allocator,
        program,
        &scoping,
        checked,
        &mut bindings.certified_read_copies,
        source_reads,
    )?;
    let scoping = if named { rebuilt(program) } else { scoping };
    let mut bindings = Bindings {
        rewritten_instanceof: class_instanceof::normalize(allocator, program, checked),
        rewritten_labeled_blocks: blocked,
        rewritten_sort_comparisons: named,
        rewritten_sequences: sequenced.is_some(),
        date_now_rewritten: date_now::normalize(allocator, program, checked),
        rewritten_appends: array_append::normalize(allocator, program, checked),
        ..bindings
    };
    let (scoping, lifted_calls) = local_functions::normalize(
        allocator,
        program,
        scoping,
        checked,
        &mut bindings,
        local_functions::Select::Rest,
        local_functions::CaptureInputs {
            source: source_reads,
            cells: Some(&cell_entry_types),
        },
    )?;
    local_functions::require_lifts(program, checked)?;
    bindings.output_callbacks = output::callbacks::Callbacks::collect(program, checked);
    let mut dispatch = closure_views::Dispatch::default();
    let scoping = closure_views::normalize(
        allocator,
        program,
        scoping,
        checked,
        &mut bindings,
        &mut dispatch,
        &retained_root_types,
    )?;
    local_functions::record_calls(program, &early_calls, &mut bindings);
    local_functions::record_calls(program, &lifted_calls, &mut bindings);
    local_functions::record_calls(program, &collected_calls, &mut bindings);
    let scoping = function_tags::normalize(
        allocator,
        program,
        scoping,
        checked,
        &mut bindings,
        &cell_entry_types,
    )?;
    let checked = &*checked;
    let scoping = tagged_templates::normalize(allocator, program, scoping, &mut bindings);
    let scoping = module_iife::normalize(allocator, program, scoping, checked, &mut bindings);
    let scoping = accessors::normalize(allocator, program, scoping, checked, &mut bindings)?;
    let scoping = optional::normalize(allocator, program, scoping, checked, &mut bindings);
    let mut pass = ClassNormalization {
        retained_root_types: &retained_root_types,
        checked,
        captured_properties,
        forwarding: HashMap::default(),
        runtime_constructors: runtime_constructors(program, checked),
        bindings,
        fields: HashMap::default(),
        after_read: false,
        saves_before_callbacks: false,
    };
    let scoping = traverse_mut(&mut pass, allocator, program, scoping, ());
    let scoping = dispatch.finish(allocator, program, scoping, &mut pass.bindings)?;
    evaluation_order::require_consumed_trailing_receivers(program, checked)?;
    retained_root_types.verify(program, &scoping)?;
    // The flags of the rewritten loops are symbols of the scoping the passes above rebuilt, so
    // they are found by name here, where the scoping is final.
    if sequenced.is_some() || !generator_flags.is_empty() {
        let flags: HashSet<&str> = sequenced
            .iter()
            .flatten()
            .chain(&generator_flags)
            .map(String::as_str)
            .collect();
        for symbol in scoping.symbol_ids() {
            if flags.contains(scoping.symbol_name(symbol)) {
                pass.bindings
                    .locals
                    .insert(symbol, SyntheticBinding::FirstPass);
            }
        }
    }
    if !pass.bindings.tag_materializations.is_empty() {
        pass.bindings
            .output_direct_lifts
            .verify_tag_materializations(program, checked, |start| {
                pass.bindings.tag_materializations.contains(&start)
                    && pass.bindings.synthesized_functions.contains_key(&start)
            })?;
    }
    if !pass.bindings.output_direct_lifts.functions.is_empty() {
        pass.bindings.output_static_this = checked.references.static_this_receivers.clone();
    }
    if pass.bindings.output_direct_lifts.has_private() {
        pass.bindings.output_private_lexical = checked.private_lexical.clone();
    }
    pass.bindings
        .output_held_loops
        .extend(checked.held_iterators.loops.keys().copied());
    Ok(Normalization {
        scoping,
        bindings: pass.bindings,
        arena: std::marker::PhantomData,
    })
}

// Include parents of runtime-initialized children before traversing classes,
// so source declaration order cannot hide a nested constructor call.
fn runtime_constructors(
    program: &Program<'_>,
    checked: &CheckedSource,
) -> HashSet<crate::hir::ShapeId> {
    let mut result: HashSet<crate::hir::ShapeId> = HashSet::default();
    let mut edges = std::vec::Vec::new();
    for statement in &program.body {
        let Statement::ClassDeclaration(class) = statement else {
            continue;
        };
        let Some(id) = &class.id else {
            continue;
        };
        for member in &class.body.body {
            if matches!(member, ClassElement::MethodDefinition(method) if method.kind == MethodDefinitionKind::Constructor)
            {
                result.insert(crate::hir::ShapeId(id.span.start));
            }
            if checked
                .object_facts
                .inherited_constructors
                .contains_key(&crate::hir::ShapeId(id.span.start))
            {
                result.insert(crate::hir::ShapeId(id.span.start));
            }
            let ClassElement::PropertyDefinition(field) = member else {
                continue;
            };
            if field.r#static {
                continue;
            }
            let PropertyKey::StaticIdentifier(name) = &field.key else {
                continue;
            };
            if checked
                .object_facts
                .field_types
                .get(&SourceOffset(name.span.start))
                .copied()
                .is_some_and(|ty| {
                    // A ready layout stores a plain literal per field, so a field that may be
                    // null or undefined is initialized by a constructor instead.
                    (ty.nullable() && !matches!(ty.payload, Some(crate::hir::PayloadKind::View(_))))
                        || matches!(
                            ty.payload,
                            Some(
                                crate::hir::PayloadKind::Map(_)
                                    | crate::hir::PayloadKind::Array(_)
                                    | crate::hir::PayloadKind::TypedArray(_)
                                    | crate::hir::PayloadKind::Mixed(_)
                                    | crate::hir::PayloadKind::Object(_)
                            )
                        )
                })
                // A function value is held as an object of an interface (a view), and a field that
                // starts as one is built when the instance is.
                || (matches!(
                    field.value.as_ref().map(Expression::get_inner_expression),
                    Some(Expression::NewExpression(_))
                )
                    && checked
                        .object_facts
                        .field_types
                        .get(&SourceOffset(name.span.start))
                        .is_some_and(|ty| matches!(ty.payload, Some(crate::hir::PayloadKind::View(_)))))
            {
                result.insert(crate::hir::ShapeId(id.span.start));
            }
            if matches!(field.value, Some(Expression::NewExpression(_)))
                && let Some(child) = checked
                    .object_facts
                    .object_field_shapes
                    .get(&SourceOffset(name.span.start))
            {
                edges.push((crate::hir::ShapeId(id.span.start), *child));
            }
        }
    }
    loop {
        let before = result.len();
        for &(parent, child) in &edges {
            if result.contains(&child) {
                result.insert(parent);
            }
        }
        // A class that extends one with a runtime-initialized field lays that field out too.
        for (class, base) in &checked.object_facts.class_extends {
            if result.contains(base) {
                result.insert(*class);
            }
        }
        if result.len() == before {
            return result;
        }
    }
}

struct ParameterProperties<'s, 'a> {
    checked: &'s CheckedSource,
    captured_properties: &'s closure_cells::Properties<'a>,
    assignments: HashMap<ScopeId, std::vec::Vec<Statement<'a>>>,
    bindings: &'s mut Bindings,
}

impl<'a> Traverse<'a, ()> for ParameterProperties<'_, 'a> {
    fn exit_formal_parameter(
        &mut self,
        parameter: &mut FormalParameter<'a>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) {
        let BindingPattern::BindingIdentifier(id) = &parameter.pattern else {
            return;
        };
        let Some(&target) = self
            .checked
            .object_facts
            .parameter_properties
            .get(&SourceOffset(id.span.start))
        else {
            return;
        };
        // Leave unsupported modifiers intact so ordinary frontend admission rejects them.
        if parameter.r#override || !parameter.decorators.is_empty() {
            return;
        }
        let captured = self.captured_properties.get(&SourceOffset(id.span.start));
        let field_name = captured.map_or(id.name, |property| property.name);
        let value = captured
            .and_then(|property| property.current(ctx))
            .unwrap_or_else(|| BoundIdentifier::from_binding_ident(id).create_read_expression(ctx));
        self.assignments
            .entry(ctx.current_scope_id())
            .or_default()
            .push(class_initializers::store_at(
                &oxc_ast::builder::AstBuilder::new(ctx.allocator()),
                parameter.span,
                id.span,
                field_name.as_str(),
                value,
            ));
        self.bindings
            .parameter_fields
            .insert(SourceOffset(id.span.start), target);
    }
    fn enter_function_body(&mut self, body: &mut FunctionBody<'a>, ctx: &mut TraverseCtx<'a, ()>) {
        if let Some(assignments) = self.assignments.remove(&ctx.current_scope_id()) {
            let index = class_initializers::after_super(body);
            body.statements.splice(index..index, assignments);
        }
    }
}

struct ClassNormalization<'s, 'a> {
    retained_root_types: &'s retained_source::RootTypes,
    forwarding: HashMap<SymbolId, SymbolId>,
    checked: &'s CheckedSource,
    captured_properties: closure_cells::Properties<'a>,
    runtime_constructors: HashSet<crate::hir::ShapeId>,
    fields: HashMap<crate::hir::ShapeId, std::vec::Vec<ClassElement<'a>>>,
    bindings: Bindings,
    /// Whether the operand being prepared is evaluated after something that only reads (an
    /// earlier operand, the target of a compound assignment). Only an operand that only reads may
    /// then move in front of the statement.
    after_read: bool,
    /// Whether the statement being prepared reads, before a callback that writes or calls, what
    /// that callback could change. Its loop moves in front of the statement, so every earlier
    /// operand is then read into a constant first.
    saves_before_callbacks: bool,
}

impl<'a> Traverse<'a, ()> for ClassNormalization<'_, 'a> {
    fn enter_ts_type_reference(
        &mut self,
        node: &mut TSTypeReference<'a>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) {
        self.retained_root_types.bind_generated(node, ctx);
    }

    fn exit_statement(&mut self, statement: &mut Statement<'a>, ctx: &mut TraverseCtx<'a, ()>) {
        self.invoked_arrow_statement(statement, ctx);
        self.dictionary_iteration(statement, ctx);
        self.setter_statement(statement, ctx);
        self.list_compound_statement(statement, ctx);
        self.prepare_lone_statement(statement, ctx);
    }

    fn enter_expression(&mut self, expression: &mut Expression<'a>, ctx: &mut TraverseCtx<'a, ()>) {
        // The exposed body is the expression the rewrites below must see, so unwrap first.
        while self.invoked_arrow_expression(expression, ctx) {}
        // Arity-sensitive consumers must see the actual positions, including
        // an empty spread that contributes no argument.
        self.tuple_spread_host(expression, ctx);
        if let Expression::CallExpression(call) = expression
            && matches!(call.callee, Expression::Identifier(_))
            && self.checked.host_calls.string_calls.contains(
                &typeudon_frontend_registration::site::Site::of_oxc_call(call),
            )
            && !call.optional
            && call.type_arguments.is_none()
            && call.arguments.len() <= 1
            && call
                .arguments
                .iter()
                .all(|argument| !matches!(argument, Argument::SpreadElement(_)))
        {
            let span = call.span;
            *expression = if let Some(argument) = call.arguments.pop() {
                let quasis = Vec::from_iter_in(
                    [false, true].into_iter().map(|tail| {
                        TemplateElement::new(
                            span,
                            TemplateElementValue {
                                raw: "".into(),
                                cooked: Some("".into()),
                            },
                            tail,
                            ctx,
                        )
                    }),
                    ctx,
                );
                Expression::new_template_literal(
                    span,
                    quasis,
                    Vec::from_iter_in([argument.into_expression()], ctx),
                    ctx,
                )
            } else {
                Expression::new_string_literal(span, "", None, ctx)
            };
            self.bindings.rewritten_string_calls = true;
        }
        // `value.toString()` of a number is its template-literal conversion.
        if let Expression::CallExpression(call) = expression
            && call.arguments.is_empty()
            && !call.optional
            && let span = call.span
            && let Expression::StaticMemberExpression(member) = &mut call.callee
            && !member.optional
            && self
                .checked
                .host_calls
                .number_to_string_calls
                .contains(&typeudon_frontend_registration::site::Site::of_oxc(member))
        {
            let object =
                std::mem::replace(&mut member.object, Expression::new_null_literal(span, ctx));
            let quasis = Vec::from_iter_in(
                [false, true].into_iter().map(|tail| {
                    TemplateElement::new(
                        span,
                        TemplateElementValue {
                            raw: "".into(),
                            cooked: Some("".into()),
                        },
                        tail,
                        ctx,
                    )
                }),
                ctx,
            );
            *expression = Expression::new_template_literal(
                span,
                quasis,
                Vec::from_iter_in([object], ctx),
                ctx,
            );
            self.bindings.rewritten_string_calls = true;
        }
        // `Boolean(value)` is the truthiness of `value`, which `!!value` asks for.
        if let Expression::CallExpression(call) = expression
            && call.arguments.len() == 1
            && !call.optional
            && call.type_arguments.is_none()
            && matches!(call.callee, Expression::Identifier(_))
            && !call.arguments[0].is_spread()
            && self.checked.host_calls.boolean_calls.contains(
                &typeudon_frontend_registration::site::Site::of_oxc_call(call),
            )
        {
            let span = call.span;
            let argument = call.arguments.remove(0).into_expression();
            let once = Expression::new_unary_expression(
                span,
                oxc_syntax::operator::UnaryOperator::LogicalNot,
                argument,
                ctx,
            );
            *expression = Expression::new_unary_expression(
                span,
                oxc_syntax::operator::UnaryOperator::LogicalNot,
                once,
                ctx,
            );
            self.bindings.rewritten_string_calls = true;
        }
        self.default_host_enums(expression, ctx);
        self.number_to_long(expression, ctx);
        self.bigint_as_n(expression, ctx);
        self.array_length_call(expression, ctx);
        if let Expression::CallExpression(call) = expression
            && matches!(call.callee, Expression::Identifier(_))
            && let Some(name) = self.checked.erased.nameof_calls.get(
                &typeudon_frontend_registration::site::Site::of_oxc_call(call),
            )
        {
            *expression = Expression::new_string_literal(
                call.span,
                ctx.allocator().alloc_str(name) as &str,
                None,
                ctx,
            );
            self.bindings.rewritten_nameof = true;
        }
    }

    fn enter_property_definition(
        &mut self,
        field: &mut PropertyDefinition<'a>,
        _ctx: &mut TraverseCtx<'a, ()>,
    ) {
        self.erase_identity_decorators(&mut field.decorators);
    }
    fn enter_method_definition(
        &mut self,
        method: &mut MethodDefinition<'a>,
        _ctx: &mut TraverseCtx<'a, ()>,
    ) {
        self.erase_identity_decorators(&mut method.decorators);
    }
    fn exit_for_of_statement(
        &mut self,
        statement: &mut ForOfStatement<'a>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) {
        self.destructure_for_of(statement, ctx);
    }

    fn exit_variable_declaration(
        &mut self,
        declaration: &mut VariableDeclaration<'a>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) {
        self.destructure(declaration, ctx);
        for variable in &declaration.declarations {
            self.forward_iteration(variable, declaration.kind, ctx);
        }
        if matches!(
            ctx.parent(),
            Ancestor::BlockStatementBody(_)
                | Ancestor::FunctionBodyStatements(_)
                | Ancestor::SwitchCaseConsequent(_)
                | Ancestor::ProgramBody(_)
        ) && bigint_constants::constant_lets(declaration, ctx)
        {
            self.bindings.rewritten_constant_lets = true;
            return;
        }
        if declaration.kind != VariableDeclarationKind::Let
            || declaration.declare
            || !matches!(
                ctx.parent(),
                Ancestor::BlockStatementBody(_)
                    | Ancestor::FunctionBodyStatements(_)
                    | Ancestor::ForStatementInit(_)
                    | Ancestor::SwitchCaseConsequent(_)
                    | Ancestor::ProgramBody(_)
            )
        {
            return;
        }
        for declarator in &mut declaration.declarations {
            let BindingPattern::BindingIdentifier(binding) = &declarator.id else {
                continue;
            };
            let offset = typeudon_frontend_registration::site::Site::of_oxc_binding(binding);
            let Some(ty) = self.checked.locals.local_types.get(&offset) else {
                continue;
            };
            if declarator.init.is_some() || declarator.definite || !ty.undefined {
                continue;
            }
            self.bindings.rewritten_uninitialized = true;
            // The annotation says what the start value adds, so the printed program type-checks.
            if let Some(annotation) = &mut declarator.type_annotation {
                synthesized_functions::include_undefined(
                    annotation,
                    &oxc_ast::builder::AstBuilder::new(ctx.allocator()),
                );
            }
            // Only source contracts or proved declaration storage admitting absence enter this transform.
            // `void 0` cannot resolve to a shadowed name.
            declarator.init = Some(Expression::new_void_0(SPAN, ctx));
        }
    }
    fn exit_formal_parameter(
        &mut self,
        parameter: &mut FormalParameter<'a>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) {
        let BindingPattern::BindingIdentifier(id) = &parameter.pattern else {
            return;
        };
        let offset = SourceOffset(id.span.start);
        // Clone type scopes only in this final traversal. The earlier
        // constructor edits can require a rebuild of the scope tree.
        let Some(target) = self.bindings.parameter_fields.get(&offset) else {
            return;
        };
        let field_name = self
            .captured_properties
            .get(&offset)
            .map_or(id.name, |property| property.name);
        let field = ClassElement::new_property_definition(
            id.span,
            PropertyDefinitionType::PropertyDefinition,
            [],
            PropertyKey::new_static_identifier(id.span, field_name, ctx),
            {
                // Why scopes of its own: a clone has none, and a function type in the
                // annotation is a scope that later traversals look up.
                let mut annotation = parameter.type_annotation.clone_in(ctx.allocator());
                if let Some(annotation) = annotation.as_mut() {
                    assign_annotation_scopes(annotation, ctx);
                }
                annotation
            },
            None,
            false,
            false,
            false,
            false,
            parameter.optional,
            false,
            parameter.readonly,
            parameter.accessibility,
            ctx,
        );
        self.fields.entry(target.shape).or_default().push(field);
        parameter.readonly = false;
        parameter.accessibility = None;
    }
    fn exit_function(&mut self, function: &mut Function<'a>, ctx: &mut TraverseCtx<'a, ()>) {
        self.expand_rest_tuple(&mut function.params, function.scope_id.get(), ctx);
        self.destructure_parameters(function, ctx);
        self.bindings
            .ordinary_calls
            .record_declaration(function, ctx.scoping());
    }
    fn exit_arrow_function_expression(
        &mut self,
        arrow: &mut ArrowFunctionExpression<'a>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) {
        self.prepare_expression_body(arrow, ctx);
        self.expand_rest_tuple(&mut arrow.params, arrow.scope_id.get(), ctx);
        self.destructure_arrow_parameters(arrow, ctx);
    }
    fn exit_class(&mut self, class: &mut Class<'a>, ctx: &mut TraverseCtx<'a, ()>) {
        if let Some(id) = &class.id
            && let Some(fields) = self.fields.remove(&crate::hir::ShapeId(id.span.start))
        {
            class.body.body.splice(0..0, fields);
        }
        self.default_constructor(class, ctx);
        let mut halves: HashMap<String, (Option<u32>, Option<u32>)> = HashMap::default();
        for element in &class.body.body {
            if let ClassElement::MethodDefinition(method) = element
                && let PropertyKey::StaticIdentifier(name) = &method.key
                && !method.r#static
            {
                let entry = halves.entry(name.name.to_string()).or_default();
                let at = SourceOffset(name.span.start);
                if method.kind == MethodDefinitionKind::Get
                    && self.checked.accessors.getter_declarations.contains(&at)
                {
                    entry.0 = Some(name.span.start);
                } else if method.kind == MethodDefinitionKind::Set
                    && self.checked.accessors.setter_declarations.contains(&at)
                {
                    entry.1 = Some(name.span.start);
                }
            }
        }
        for (getter, setter) in halves.into_values() {
            if let (Some(getter), Some(setter)) = (getter, setter) {
                self.bindings
                    .accessor_partners
                    .insert(SourceOffset(getter), SourceOffset(setter));
                self.bindings
                    .accessor_partners
                    .insert(SourceOffset(setter), SourceOffset(getter));
            }
        }
        for element in &mut class.body.body {
            let ClassElement::MethodDefinition(method) = element else {
                continue;
            };
            // The printable program can still contain a property operation for
            // either an instance or a class; only lowering sees an accessor as a call.
            // A setter is the method `set$name`, which the getter of the same name does not share.
            if method.kind == MethodDefinitionKind::Set
                && let PropertyKey::StaticIdentifier(name) = &mut method.key
                && self
                    .checked
                    .accessors
                    .setter_declarations
                    .contains(&SourceOffset(name.span.start))
            {
                let identity = name.span.start;
                self.bindings.output_accessors.insert(
                    SourceOffset(identity),
                    output::Property::Setter(name.name.to_string()),
                );
                name.name = ctx
                    .allocator()
                    .alloc_str(&format!("set${}", name.name))
                    .into();
                method.kind = MethodDefinitionKind::Method;
                self.bindings.getter_methods.insert(SourceOffset(identity));
            }
            if method.kind == MethodDefinitionKind::Get
                && let PropertyKey::StaticIdentifier(name) = &method.key
                && self
                    .checked
                    .accessors
                    .getter_declarations
                    .contains(&SourceOffset(name.span.start))
                && !self
                    .checked
                    .view_facts
                    .view_getters
                    .contains(&SourceOffset(name.span.start))
            {
                let identity = name.span.start;
                self.bindings
                    .output_accessors
                    .insert(SourceOffset(identity), output::Property::Getter);
                method.kind = MethodDefinitionKind::Method;
                self.bindings.getter_methods.insert(SourceOffset(identity));
            }
        }
    }
    fn exit_expression(&mut self, expression: &mut Expression<'a>, ctx: &mut TraverseCtx<'a, ()>) {
        if let Expression::CallExpression(call) = expression {
            if let Some(target) = self.bindings.generated_target(call) {
                self.bindings.ordinary_calls.record_target(
                    call,
                    target,
                    ctx.current_scope_id(),
                    ctx.scoping(),
                );
            } else if let Some(&checked) = self.checked.project_calls.function_calls.get(
                &typeudon_frontend_registration::site::Site::of_oxc_call(call),
            ) {
                self.bindings.ordinary_calls.record(
                    call,
                    checked,
                    ctx.current_scope_id(),
                    ctx.scoping(),
                );
            }
        }
        let Expression::StaticMemberExpression(member) = expression else {
            return;
        };
        let Some(&method) = self
            .checked
            .project_calls
            .getter_reads
            .get(&typeudon_frontend_registration::site::Site::of_oxc(member))
        else {
            return;
        };
        if member.optional
            || self
                .bindings
                .view_field_read(member, self.checked)
                .is_some()
            || !self
                .checked
                .accessors
                .getter_declarations
                .contains(&SourceOffset(method.0))
            || self
                .checked
                .view_facts
                .view_getters
                .contains(&SourceOffset(method.0))
        {
            return;
        }
        let span = member.span;
        let property = member.property.span.start;
        let callee = std::mem::replace(expression, Expression::new_null_literal(SPAN, ctx));
        *expression =
            Expression::new_call_expression(span, callee, None, Vec::new_in(ctx), false, ctx);
        self.bindings
            .getter_calls
            .insert(SourceOffset(property), method);
    }
    fn exit_statements(
        &mut self,
        statements: &mut Vec<'a, Statement<'a>>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) {
        let module = matches!(ctx.parent(), Ancestor::ProgramBody(_));
        if !module
            && !matches!(
                ctx.parent(),
                Ancestor::BlockStatementBody(_) | Ancestor::FunctionBodyStatements(_)
            )
        {
            return;
        }
        let original = std::mem::replace(statements, Vec::new_in(ctx));
        for mut statement in original {
            if !module
                || matches!(&statement, Statement::VariableDeclaration(d) if d.kind == VariableDeclarationKind::Const)
            {
                self.prepare_statement(&mut statement, statements, ctx);
            }
            statements.push(statement);
        }
    }
}

impl<'a> ClassNormalization<'_, 'a> {
    fn erase_identity_decorators(&mut self, decorators: &mut Vec<'a, Decorator<'a>>) {
        let count = decorators.len();
        decorators.retain(|decorator| {
            !self
                .checked
                .erased
                .identity_decorators
                .contains(&Site::of_oxc_decorator(decorator))
        });
        self.bindings.rewritten_decorators |= decorators.len() != count;
    }

    /// A yield becomes an immutable copy. Two expansions can share source
    /// spans but have different consumers, so transport by current symbol.
    fn forward_iteration(
        &mut self,
        variable: &VariableDeclarator<'a>,
        kind: VariableDeclarationKind,
        ctx: &TraverseCtx<'a, ()>,
    ) {
        let BindingPattern::BindingIdentifier(id) = &variable.id else {
            return;
        };
        let Some(Expression::Identifier(read)) = &variable.init else {
            return;
        };
        let site = Site::of_oxc_binding(id);
        let locals = &self.checked.locals;
        let forwarding = locals.iteration_forwarders.contains(&site);
        let observation = locals.observed_iterations.get(&site).copied();
        if !forwarding && observation.is_none() {
            return;
        }
        let scope = ctx.current_scope_id();
        let scoping = ctx.scoping();
        let Some(copy) =
            lexical_identity::LexicalDeclaration::of_const(variable, kind, scope, scoping)
        else {
            return;
        };
        let Some(reference) = read.reference_id.get() else {
            return;
        };
        let Some(source) = lexical_identity::resolved_read(read, reference, scope, scoping) else {
            return;
        };
        if scoping.get_resolved_reference_ids(source.symbol) != [reference] {
            return;
        }
        if forwarding {
            self.forwarding.insert(copy.symbol, source.symbol);
            return;
        }
        let Some(observation) = observation else {
            return;
        };
        // Only a checked observer can request absence. A forwarding
        // declaration on its own proves nothing about the final use.
        let mut chain = std::vec![copy.symbol];
        let mut walked = source.symbol;
        chain.push(walked);
        while let Some(previous) = self.forwarding.remove(&walked) {
            walked = previous;
            chain.push(walked);
        }
        // Why the walk decides: the copies hold what it reads, and only an array lacks elements.
        // Why the same type: a copy that converts the element, such as a Single to a Number,
        // needs the element.
        let walk = Site::of_oxc_ident_span(scoping.symbol_span(walked));
        if locals.array_walks.contains(&walk)
            && locals.local_types.get(&walk) == locals.local_types.get(&site)
        {
            for symbol in chain {
                self.bindings.observed_elements.insert(symbol, observation);
            }
        }
    }

    /// `obj.p = v;` where `p` is a setter becomes the call of the setter. Why only a statement: the
    /// value of an assignment is its right-hand side and the setter call answers nothing. Why not
    /// the compound forms and `++`: the lowering has the one rewrite of those, in every position.
    fn setter_statement(&mut self, statement: &mut Statement<'a>, ctx: &mut TraverseCtx<'a, ()>) {
        let Statement::ExpressionStatement(expression_statement) = statement else {
            return;
        };
        let Expression::AssignmentExpression(assign) = &expression_statement.expression else {
            return;
        };
        let AssignmentTarget::StaticMemberExpression(member) = &assign.left else {
            return;
        };
        if assign.operator != AssignmentOperator::Assign || member.optional {
            return;
        }
        // Why not an access through a view: the view dispatches the accessor by the receiver's class.
        let crate::check::WriteReach::Setter { setter, .. } = self.checked.write_reach(member)
        else {
            return;
        };
        let span = member.span;
        let assignment_span = assign.span;
        let property_span = member.property.span;
        let name = member.property.name;
        let setter_name = ctx.allocator().alloc_str(&format!("set${name}"));
        let Expression::AssignmentExpression(assign) = std::mem::replace(
            &mut expression_statement.expression,
            Expression::new_null_literal(SPAN, ctx),
        ) else {
            unreachable!()
        };
        let assign = assign.unbox();
        let AssignmentTarget::StaticMemberExpression(member) = assign.left else {
            unreachable!()
        };
        let callee = Expression::new_static_member_expression(
            span,
            member.unbox().object,
            IdentifierName::new(property_span, setter_name, ctx),
            false,
            ctx,
        );
        // Keep the complete source store span, not merely its member read: the
        // checked store reference belongs to the assignment after lowering.
        expression_statement.expression = Expression::new_call_expression(
            assignment_span,
            callee,
            None,
            Vec::from_iter_in([Argument::from(assign.right)], ctx),
            false,
            ctx,
        );
        self.bindings
            .setter_calls
            .insert(SourceOffset(property_span.start), setter);
    }
    /// A host call may leave its trailing optional enums out, or pass `undefined` for them; the
    /// host language's default is the enum's zero member, so the normalized program says so. Making
    /// it explicit here keeps the rule visible to the Node comparison of `--emit-normalized-ts`.
    fn default_host_enums(
        &mut self,
        expression: &mut Expression<'a>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) {
        use crate::hir::{ExternalAccess, NativeMember};
        let Expression::CallExpression(call) = expression else {
            return;
        };
        let Expression::StaticMemberExpression(member) = &call.callee else {
            return;
        };
        let Some(NativeMember::External(external)) = self
            .checked
            .host_calls
            .native_calls
            .get(&typeudon_frontend_registration::site::Site::of_oxc(member))
        else {
            return;
        };
        let ExternalAccess::Method {
            arguments: declared,
            optional_enums,
            type_argument: None,
            ..
        } = &external.access
        else {
            return;
        };
        if *optional_enums == 0
            || call.optional
            || call
                .arguments
                .iter()
                .any(|argument| matches!(argument, Argument::SpreadElement(_)))
        {
            return;
        }
        let span = call.span;
        for position in declared.len() - optional_enums..declared.len() {
            let omitted = match call.arguments.get(position) {
                None => true,
                Some(Argument::Identifier(identifier)) => {
                    identifier.name == "undefined"
                        && ctx
                            .scoping()
                            .get_reference(identifier.reference_id())
                            .symbol_id()
                            .is_none()
                }
                Some(_) => false,
            };
            if !omitted {
                continue;
            }
            let zero = Argument::from(Expression::new_numeric_literal(
                span,
                0.0,
                None,
                oxc_syntax::number::NumberBase::Decimal,
                ctx,
            ));
            if position < call.arguments.len() {
                call.arguments[position] = zero;
            } else {
                call.arguments.push(zero);
            }
            self.bindings.rewritten_host_defaults = true;
        }
    }
}
impl<'a> ClassNormalization<'_, 'a> {
    fn default_constructor(&mut self, class: &mut Class<'a>, ctx: &mut TraverseCtx<'a, ()>) {
        let hierarchy = class.id.as_ref().is_some_and(|id| {
            self.checked
                .object_facts
                .class_extends
                .contains_key(&crate::hir::ShapeId(id.span.start))
        });
        if (class.heritage.is_some() && !hierarchy)
            || !host::is_object_helper(class, self.checked)
            || class.body.body.iter().any(|member| matches!(member,
                ClassElement::MethodDefinition(method) if method.kind == MethodDefinitionKind::Constructor)) {
            return;
        }
        if !class.id.as_ref().is_some_and(|id| {
            self.runtime_constructors
                .contains(&crate::hir::ShapeId(id.span.start))
        }) {
            return;
        }
        // The implicit base constructor has no parameters or body. Preserve the
        // original field nodes, identities and evaluation order; the ordinary
        // constructor frontend already handles them as initialization steps.
        let span = class.id.as_ref().expect("authenticated named helper").span;
        let inherited = self
            .checked
            .object_facts
            .inherited_constructors
            .get(&crate::hir::ShapeId(span.start))
            .map(|(_, optional)| optional.clone());
        let function_scope = ctx.create_child_scope_of_current(
            ScopeFlags::Function | ScopeFlags::Constructor | ScopeFlags::StrictMode,
        );
        // The constructor a class inherits takes the parameters of the base's and hands them on;
        // the types are the signature's, which the checker copied from the base. A parameter the
        // base lets a call leave out is optional here, and the base's default answers `undefined`.
        let forwarded: std::vec::Vec<(BoundIdentifier<'a>, bool)> = inherited
            .iter()
            .flatten()
            .map(|optional| {
                (
                    ctx.generate_uid(
                        "argument",
                        function_scope,
                        SymbolFlags::FunctionScopedVariable,
                    ),
                    *optional,
                )
            })
            .collect();
        let mut items = Vec::new_in(ctx);
        let signature = self
            .checked
            .project_calls
            .constructor_signatures
            .get(&SourceOffset(span.start));
        let builder = oxc_ast::builder::AstBuilder::new(ctx.allocator());
        let required = forwarded
            .iter()
            .rposition(|(_, optional)| !optional)
            .map_or(0, |index| index + 1);
        for (index, (argument, _)) in forwarded.iter().enumerate() {
            let annotation = signature
                .and_then(|signature| signature.parameters.get(index))
                .and_then(|parameter| synthesized_functions::annotation(parameter, &builder, None));
            items.push(FormalParameter::new(
                span,
                Vec::new_in(ctx),
                argument.create_binding_pattern(ctx),
                annotation,
                None,
                index >= required,
                None,
                false,
                false,
                ctx,
            ));
        }
        let params =
            FormalParameters::boxed(span, FormalParameterKind::FormalParameter, items, None, ctx);
        let mut body = FunctionBody::boxed(span, [], [], ctx);
        // Why not on the fact alone: the root of a hierarchy has it for a constructor of its own.
        if inherited.is_some() && hierarchy {
            let mut arguments = Vec::new_in(ctx);
            for (argument, _) in &forwarded {
                arguments.push(Argument::from(argument.create_read_expression(ctx)));
            }
            let call = Expression::new_call_expression(
                span,
                Expression::new_super(span, ctx),
                None,
                arguments,
                false,
                ctx,
            );
            body.statements
                .push(Statement::new_expression_statement(span, call, ctx));
        }
        let function = Function::boxed(
            span,
            FunctionType::FunctionExpression,
            None,
            false,
            false,
            false,
            None,
            None,
            params,
            None,
            Some(body),
            ctx,
        );
        function.scope_id.set(Some(function_scope));
        class.body.body.push(ClassElement::new_method_definition(
            span,
            MethodDefinitionType::MethodDefinition,
            [],
            PropertyKey::new_static_identifier(span, "constructor", ctx),
            function,
            MethodDefinitionKind::Constructor,
            false,
            false,
            false,
            false,
            None,
            ctx,
        ));
        self.bindings
            .default_constructors
            .insert(crate::hir::ShapeId(span.start));
    }

    fn first_evaluation(
        &mut self,
        expression: &mut Expression<'a>,
        prelude: &mut Vec<'a, Statement<'a>>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) {
        if evaluation_order::trailing_receiver_sequence(expression, self.checked) {
            // This is a discarded operand of the whole checked invocation.
            // The ordinary ordered call pass removes it after earlier reads.
            return;
        }
        match expression {
            Expression::StaticMemberExpression(member) if !member.optional => {
                // Why no constant for a constructed receiver after a read: the constructor runs
                // code, which may write what was read. Its own arguments are not such a read.
                let after_read = self.after_read;
                self.first_evaluation(&mut member.object, prelude, ctx);
                if !after_read {
                    self.bind_constructor(&mut member.object, prelude, ctx);
                }
            }
            // The receiver of an index is read before its key.
            Expression::ComputedMemberExpression(member) if !member.optional => {
                self.first_evaluation(&mut member.object, prelude, ctx);
                if self.passes(&member.object, ctx) {
                    self.first_evaluation(&mut member.expression, prelude, ctx);
                }
            }
            Expression::CallExpression(call) if !call.optional => {
                // Keep the member as the callee: extracting the function would
                // lose its receiver. Arguments stay after callee evaluation.
                // Why a sequence that ends in a member is not hoisted here: the sequence yields
                // the function value, so the call is detached, while `obj.method()` passes `obj`
                // as `this`.
                if !detached_member_callee(&call.callee) {
                    self.first_evaluation(&mut call.callee, prelude, ctx);
                }
                // Reading the method of a receiver runs no code unless a getter serves it, so
                // the arguments follow the receiver directly.
                let reached = match &call.callee {
                    Expression::StaticMemberExpression(member)
                        if !member.optional
                            && !operand_order::reads_getter(
                                member,
                                self.checked,
                                &self.bindings,
                            ) =>
                    {
                        self.passes(&member.object, ctx)
                    }
                    callee @ Expression::Identifier(_) => self.passes(callee, ctx),
                    _ => false,
                };
                if reached {
                    self.arguments_in_order(&mut call.arguments, prelude, ctx);
                }
            }
            Expression::NewExpression(new) => {
                if matches!(&new.callee, callee @ Expression::Identifier(_) if self.passes(callee, ctx))
                {
                    self.arguments_in_order(&mut new.arguments, prelude, ctx);
                }
            }
            Expression::ArrayExpression(array) => {
                for element in &mut array.elements {
                    // Why a spread or a hole ends it: a spread iterates, which runs code.
                    let Some(element) = element.as_expression_mut() else {
                        break;
                    };
                    self.first_evaluation(element, prelude, ctx);
                    if !self.passes(element, ctx) {
                        break;
                    }
                }
            }
            Expression::ObjectExpression(object) => {
                for property in &mut object.properties {
                    let ObjectPropertyKind::ObjectProperty(property) = property else {
                        break;
                    };
                    if property.computed || property.kind != PropertyKind::Init || property.method {
                        break;
                    }
                    self.first_evaluation(&mut property.value, prelude, ctx);
                    if !self.passes(&property.value, ctx) {
                        break;
                    }
                }
            }
            // Why the operands become statements instead of a sequence kept in place: the lowering
            // has no expression that runs code and then answers another value.
            // Why not after a read: the leading operands are there for their effects.
            Expression::SequenceExpression(sequence) if !self.after_read => {
                let mut operands = std::mem::replace(&mut sequence.expressions, Vec::new_in(ctx));
                let Some(last) = operands.pop() else {
                    return;
                };
                for operand in operands {
                    self.hoist_operand(operand, prelude, ctx);
                }
                *expression = last;
                self.bindings.record_hoisted_sequence();
                self.first_evaluation(expression, prelude, ctx);
            }
            Expression::ParenthesizedExpression(inner) => {
                self.first_evaluation(&mut inner.expression, prelude, ctx);
            }
            Expression::TSAsExpression(cast) => {
                self.first_evaluation(&mut cast.expression, prelude, ctx);
            }
            Expression::TSTypeAssertion(cast) => {
                self.first_evaluation(&mut cast.expression, prelude, ctx);
            }
            Expression::TSNonNullExpression(inner) => {
                self.first_evaluation(&mut inner.expression, prelude, ctx);
            }
            Expression::TSSatisfiesExpression(inner) => {
                self.first_evaluation(&mut inner.expression, prelude, ctx);
            }
            Expression::UnaryExpression(unary) => {
                self.first_evaluation(&mut unary.argument, prelude, ctx);
            }
            Expression::BinaryExpression(_) => {
                let Expression::BinaryExpression(binary) = expression else {
                    return;
                };
                self.first_evaluation(&mut binary.left, prelude, ctx);
                // Both operands are evaluated before the operator converts either.
                if self.passes(&binary.left, ctx) {
                    self.first_evaluation(&mut binary.right, prelude, ctx);
                }
            }
            Expression::AssignmentExpression(_) => {
                let Expression::AssignmentExpression(assign) = expression else {
                    return;
                };
                // The right side runs after the target is resolved and, for a compound operator,
                // read. A target that is a name or a member of `this` runs no code doing so, and
                // a logical operator may not evaluate the right side at all.
                let plain_target = matches!(
                    &assign.left,
                    AssignmentTarget::AssignmentTargetIdentifier(_)
                ) || matches!(
                    &assign.left,
                    AssignmentTarget::StaticMemberExpression(member)
                        if matches!(member.object, Expression::ThisExpression(_))
                );
                let reaches_right = !matches!(
                    assign.operator,
                    AssignmentOperator::Division
                        | AssignmentOperator::Remainder
                        | AssignmentOperator::Exponential
                        | AssignmentOperator::LogicalAnd
                        | AssignmentOperator::LogicalOr
                        | AssignmentOperator::LogicalNullish
                );
                // A compound operator reads the target before the right side runs, and a target
                // that an accessor serves runs its getter doing so.
                let compound = assign.operator != AssignmentOperator::Assign;
                let reads_accessor = compound
                    && matches!(
                        &assign.left,
                        AssignmentTarget::StaticMemberExpression(member)
                            if operand_order::reads_getter(member, self.checked, &self.bindings)
                                || match self.checked.write_reach(member) {
                                    crate::check::WriteReach::Setter { .. } => true,
                                    crate::check::WriteReach::View { .. }
                                    | crate::check::WriteReach::Arms(_)
                                    | crate::check::WriteReach::Place => false,
                                }
                    );
                if plain_target && reaches_right && !reads_accessor {
                    if compound {
                        self.after_read = true;
                    }
                    self.first_evaluation(&mut assign.right, prelude, ctx);
                }
            }
            // The substitutions of a template are evaluated in order, the first one first.
            Expression::TemplateLiteral(template) => {
                if let Some(first) = template.expressions.first_mut() {
                    self.first_evaluation(first, prelude, ctx);
                }
            }
            Expression::LogicalExpression(logical) => {
                self.first_evaluation(&mut logical.left, prelude, ctx);
            }
            Expression::ConditionalExpression(conditional) => {
                self.first_evaluation(&mut conditional.test, prelude, ctx);
            }
            _ => {}
        }
    }

    fn bind_constructor(
        &mut self,
        expression: &mut Expression<'a>,
        prelude: &mut Vec<'a, Statement<'a>>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) -> bool {
        if let Expression::ParenthesizedExpression(inner) = expression {
            return self.bind_constructor(&mut inner.expression, prelude, ctx);
        }
        let Expression::NewExpression(new) = expression else {
            return false;
        };
        let Some(&shape) = self
            .checked
            .object_facts
            .object_new_shapes
            .get(&InstancePosition::from_oxc(new.span.start))
        else {
            return false;
        };
        let origin = new.span;
        // Why here: the statement made below is not prepared again, so an argument that needs
        // statements of its own gets them, in order, before the construction moves.
        self.evaluate_in_order(expression, prelude, ctx);
        let binding = ctx.generate_uid_in_current_scope(
            "instance",
            SymbolFlags::BlockScopedVariable | SymbolFlags::ConstVariable,
        );
        let initializer = std::mem::replace(expression, binding.create_read_expression(ctx));
        let declarator = VariableDeclarator::new(
            SPAN,
            binding.create_binding_pattern(ctx),
            None,
            Some(initializer),
            false,
            ctx,
        );
        prelude.push(Statement::new_variable_declaration(
            SPAN,
            VariableDeclarationKind::Const,
            Vec::from_array_in([declarator], ctx),
            false,
            ctx,
        ));
        self.bindings.locals.insert(
            binding.symbol_id,
            SyntheticBinding::Constructed { origin, shape },
        );
        true
    }
}

impl<'a> ClassNormalization<'_, 'a> {
    fn arguments_in_order(
        &mut self,
        arguments: &mut Vec<'a, Argument<'a>>,
        prelude: &mut Vec<'a, Statement<'a>>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) {
        for argument in arguments {
            // Why a spread ends it: it iterates, which runs code.
            let Some(argument) = argument.as_expression_mut() else {
                break;
            };
            self.first_evaluation(argument, prelude, ctx);
            if !self.passes(argument, ctx) {
                break;
            }
        }
    }

    /// A leading operand that is itself a sequence evaluates its operands in the same order, so each
    /// of them is a statement of its own.
    fn hoist_operand(
        &mut self,
        operand: Expression<'a>,
        prelude: &mut Vec<'a, Statement<'a>>,
        ctx: &mut TraverseCtx<'a, ()>,
    ) {
        match operand {
            // The value of a leading operand is dropped, so the wrappers that only retype it go too.
            Expression::ParenthesizedExpression(inner) => {
                self.hoist_operand(inner.unbox().expression, prelude, ctx)
            }
            Expression::TSAsExpression(inner) => {
                self.hoist_operand(inner.unbox().expression, prelude, ctx)
            }
            Expression::TSSatisfiesExpression(inner) => {
                self.hoist_operand(inner.unbox().expression, prelude, ctx)
            }
            Expression::TSTypeAssertion(inner) => {
                self.hoist_operand(inner.unbox().expression, prelude, ctx)
            }
            Expression::TSNonNullExpression(inner) => {
                self.hoist_operand(inner.unbox().expression, prelude, ctx)
            }
            Expression::SequenceExpression(sequence) => {
                for inner in sequence.unbox().expressions {
                    self.hoist_operand(inner, prelude, ctx);
                }
            }
            mut operand => {
                // The operand is the first thing its own statement evaluates, so it takes the same
                // preparation as any statement.
                self.first_evaluation(&mut operand, prelude, ctx);
                self.evaluate_in_order(&mut operand, prelude, ctx);
                self.after_read = false;
                prelude.push(Statement::new_expression_statement(SPAN, operand, ctx));
            }
        }
    }
}

/// A callee that is a comma list ending in a property read, which calls without a receiver.
fn detached_member_callee(callee: &Expression<'_>) -> bool {
    match callee.get_inner_expression() {
        Expression::SequenceExpression(sequence) => {
            sequence.expressions.last().is_some_and(|last| {
                matches!(
                    last.get_inner_expression(),
                    Expression::StaticMemberExpression(_)
                        | Expression::ComputedMemberExpression(_)
                        | Expression::PrivateFieldExpression(_)
                ) || detached_member_callee(last)
            })
        }
        _ => false,
    }
}

/// Type syntax created after semantic analysis needs its own scopes before
/// any subsequent traversal, whether it was cloned or synthesized.
fn assign_annotation_scopes<'a>(
    annotation: &mut TSTypeAnnotation<'a>,
    ctx: &mut TraverseCtx<'a, ()>,
) {
    let parent = ctx.current_scope_id();
    CloneScopes {
        ctx,
        parents: vec![parent],
    }
    .visit_ts_type_annotation(annotation);
}

/// Gives the scopes of newly created type syntax their own semantic ids.
struct CloneScopes<'c, 'a> {
    ctx: &'c mut TraverseCtx<'a, ()>,
    parents: std::vec::Vec<ScopeId>,
}

impl<'a> oxc_ast_visit::VisitMut<'a> for CloneScopes<'_, 'a> {
    fn enter_scope(&mut self, flags: ScopeFlags, scope: &std::cell::Cell<Option<ScopeId>>) {
        let parent = *self.parents.last().expect("the annotation's parent scope");
        let id = self.ctx.create_child_scope(parent, flags);
        scope.set(Some(id));
        self.parents.push(id);
    }

    fn leave_scope(&mut self) {
        self.parents.pop();
    }
}
