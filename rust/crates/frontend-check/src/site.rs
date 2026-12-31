//! Checker facts keyed by a typed syntactic position of the final text, instead of a bare byte
//! offset. The checker (tsrs) and the lowering (Oxc) parse the same string, so a position is the
//! only identity they share; the kind of the position is part of the type, each side mints the key
//! through one function, and `SiteIndex` rejects a fact that names no node before any pass reads it.
use crate::files::GlobalPosition as _;
use std::collections::HashSet;
use std::marker::PhantomData;

use oxc_ast::ast::{BindingIdentifier, Program, StaticMemberExpression, StringLiteral};
use oxc_ast_visit::{Visit, VisitMut, walk_mut};
use oxc_semantic::{Scoping, SemanticBuilder};
use oxc_span::{GetSpan, Span};

/// One kind of syntactic position. `INDEX` selects the node set of a `SiteIndex`.
pub trait SiteKind {
    const INDEX: usize;
    const NAME: &'static str;
}

/// How many kinds exist: the size of a `SiteIndex`.
pub const KINDS: usize = 18;

/// The property name of a static member access: `pop` in `a.pop()`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct MemberName;

impl SiteKind for MemberName {
    const INDEX: usize = 0;
    const NAME: &'static str = "member name";
}

/// A call expression: `parseFloat(text)` as a whole, from its callee to the closing parenthesis.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct CallExpr;

impl SiteKind for CallExpr {
    const INDEX: usize = 1;
    const NAME: &'static str = "call expression";
}

/// A unary plus expression: `+new Date()` as a whole.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct UnaryPlus;

impl SiteKind for UnaryPlus {
    const INDEX: usize = 2;
    const NAME: &'static str = "unary plus";
}

/// An expression of any kind, by the span of its node, parentheses included when the expression
/// is parenthesized: `new Map()`, the iterable of a `for of`, the argument of a spread. An array
/// or object literal on the left of an assignment counts, as it is one node of the checker's tree
/// though Oxc parses it as an assignment target; so does the target of a plain or compound assignment, `list[i] += 1`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Expr;

impl SiteKind for Expr {
    const INDEX: usize = 3;
    const NAME: &'static str = "expression";
}

/// `await value` as a whole.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct AwaitExpr;

impl SiteKind for AwaitExpr {
    const INDEX: usize = 4;
    const NAME: &'static str = "await expression";
}

/// A `return` statement, through its semicolon.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ReturnStmt;

impl SiteKind for ReturnStmt {
    const INDEX: usize = 5;
    const NAME: &'static str = "return statement";
}

/// `new Promise(...)` as a whole.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct NewExpr;

impl SiteKind for NewExpr {
    const INDEX: usize = 6;
    const NAME: &'static str = "new expression";
}

/// An arrow function, from its parameters to the end of its body.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ArrowFn;

impl SiteKind for ArrowFn {
    const INDEX: usize = 7;
    const NAME: &'static str = "arrow function";
}

/// A spread in an object literal: `...rest` as a whole.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ObjectSpread;

impl SiteKind for ObjectSpread {
    const INDEX: usize = 10;
    const NAME: &'static str = "object spread";
}

/// A `for (... in ...)` statement as a whole.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ForInStmt;

impl SiteKind for ForInStmt {
    const INDEX: usize = 11;
    const NAME: &'static str = "for-in statement";
}

/// A `for (... of ...)` statement as a whole.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ForOfStmt;

impl SiteKind for ForOfStmt {
    const INDEX: usize = 15;
    const NAME: &'static str = "for-of statement";
}

/// An expression statement as a whole, terminating semicolon included.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ExprStmt;

impl SiteKind for ExprStmt {
    const INDEX: usize = 12;
    const NAME: &'static str = "expression statement";
}

/// The block of a `finally` clause, braces included.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct FinallyBlock;

impl SiteKind for FinallyBlock {
    const INDEX: usize = 16;
    const NAME: &'static str = "finally block";
}

/// An identifier of the program: a reference (`x`, an assignment target, a type name) or a
/// binding (an import's local name) or a name (an import's imported name), by the span of its
/// name.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Ident;

impl SiteKind for Ident {
    const INDEX: usize = 8;
    const NAME: &'static str = "identifier";
}

/// An authored TypeScript value query, `typeof value`, as a whole.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct TypeQuery;
impl SiteKind for TypeQuery {
    const INDEX: usize = 17;
    const NAME: &'static str = "type query";
}

/// A decorator, from its `@` to the end of its expression.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Decorator;

impl SiteKind for Decorator {
    const INDEX: usize = 9;
    const NAME: &'static str = "decorator";
}

/// An object binding pattern, `{ a, b: c }` as a whole, braces included.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ObjectPattern;

impl SiteKind for ObjectPattern {
    const INDEX: usize = 13;
    const NAME: &'static str = "object pattern";
}

/// An array binding pattern, `[a, b]` as a whole, brackets included.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ArrayPattern;

impl SiteKind for ArrayPattern {
    const INDEX: usize = 14;
    const NAME: &'static str = "array pattern";
}

/// The bits of a span offset below this one are the offset in the text; those above are the
/// instance of the copy of a generic function that the span belongs to.
pub const INSTANCE_SHIFT: u32 = 24;
const INSTANCE_MASK: u32 = (1 << INSTANCE_SHIFT) - 1;
/// The most instances of generic functions one text can have, and the longest text that can have
/// any: the instance and the offset share a `u32`.
pub const MAX_INSTANCES: u32 = (1 << (32 - INSTANCE_SHIFT)) - 1;
pub const MAX_INSTANCE_TEXT: usize = 1 << INSTANCE_SHIFT;

/// `offset` of the copy of a generic function made for `instance`.
pub fn shift_offset(offset: u32, instance: u32) -> u32 {
    debug_assert!(offset <= INSTANCE_MASK && instance <= MAX_INSTANCES);
    offset | (instance << INSTANCE_SHIFT)
}

/// The offset of the text that `offset` names, whichever copy of a function it is in.
pub fn text_offset(offset: u32) -> u32 {
    offset & INSTANCE_MASK
}

/// A location in a particular copy. Ordering groups each copy's authored offsets together,
/// so a half-open range in one copy cannot remove a fact from another.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct InstancePosition {
    /// Zero denotes the original text. Copies share its offsets but can have different facts.
    pub instance: u32,
    pub offset: u32,
}

/// An authored range in one copy. Its endpoints always share an owner.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct InstanceSpan {
    pub start: InstancePosition,
    pub end: u32,
}

impl InstanceSpan {
    pub fn authored(start: u32, end: u32) -> Self {
        Self {
            start: InstancePosition::authored(start),
            end,
        }
    }

    pub fn from_oxc(span: Span) -> Option<Self> {
        let (instance, authored) = InstancePosition::decode_span(span.start, span.end)?;
        Some(Self::authored(authored.start, authored.end).in_instance(instance))
    }

    pub fn in_instance(self, instance: u32) -> Self {
        Self {
            start: self.start.in_instance(instance),
            ..self
        }
    }
}

impl InstancePosition {
    pub fn of_checker(offset: u32) -> Self {
        Self {
            instance: active_instance(offset, offset + 1),
            offset,
        }
    }

    /// Only for admitted programs crossing back into Oxc or a legacy packed table.
    pub fn oxc_offset(self) -> u32 {
        assert!(self.instance <= MAX_INSTANCES && self.offset <= INSTANCE_MASK);
        shift_offset(self.offset, self.instance)
    }

    pub fn authored(offset: u32) -> Self {
        Self {
            instance: 0,
            offset,
        }
    }

    pub fn in_instance(self, instance: u32) -> Self {
        Self { instance, ..self }
    }

    /// Only Oxc and the remaining legacy offset tables use packed positions.
    pub fn from_oxc(offset: u32) -> Self {
        Self {
            instance: offset >> INSTANCE_SHIFT,
            offset: text_offset(offset),
        }
    }

    /// Decode both endpoints before consulting source text or a copy's declaration.
    pub fn decode_span(start: u32, end: u32) -> Option<(u32, Span)> {
        let start = Self::from_oxc(start);
        let end = Self::from_oxc(end);
        (start.instance == end.instance && start.offset <= end.offset)
            .then(|| (start.instance, Span::new(start.offset, end.offset)))
    }
}

/// Untyped checker tables import only the authored rows of a copied body.
/// A destination may itself be used as a source without recopying its other instances.
pub trait FactKey: Copy + Eq + std::hash::Hash {
    fn position(self) -> InstancePosition;
    fn copied(self, instance: u32, body: (u32, u32)) -> Option<Self>;
}

impl FactKey for InstancePosition {
    fn position(self) -> InstancePosition {
        self
    }
    fn copied(self, instance: u32, body: (u32, u32)) -> Option<Self> {
        (self.instance == 0 && (body.0..body.1).contains(&self.offset))
            .then(|| self.in_instance(instance))
    }
}

impl FactKey for InstanceSpan {
    fn position(self) -> InstancePosition {
        self.start
    }
    fn copied(self, instance: u32, body: (u32, u32)) -> Option<Self> {
        if self.end > body.1 {
            return None;
        }
        Some(Self {
            start: self.start.copied(instance, body)?,
            ..self
        })
    }
}

/// String literals introduced by substituting a checked type argument. A single parameter
/// reference can expand into a union, and another instance can substitute a different union.
#[derive(Clone, Default)]
pub struct ArgumentLiterals {
    text: std::sync::Arc<str>,
    source_len: usize,
    sites: crate::hir::HashMap<InstanceSpan, Vec<ArgumentSpelling>>,
}

#[derive(Clone)]
struct ArgumentSpelling {
    span: Span,
    value: Box<[u8]>,
}

impl ArgumentLiterals {
    pub fn new(text: std::sync::Arc<str>, source_len: usize) -> Self {
        Self {
            text,
            source_len,
            ..Self::default()
        }
    }

    pub fn record(&mut self, instance: u32, parameter: Span, spelling: Span, value: &[u8]) {
        self.sites
            .entry(InstanceSpan::authored(parameter.start, parameter.end).in_instance(instance))
            .or_default()
            .push(ArgumentSpelling {
                span: spelling,
                value: value.into(),
            });
    }

    fn spelling(&self, literal: &StringLiteral<'_>) -> Option<Span> {
        let site = InstanceSpan::from_oxc(literal.span)?;
        let raw = literal.raw.as_ref()?.as_str();
        self.sites
            .get(&site)?
            .iter()
            .find_map(|ArgumentSpelling { span, value }| {
                (span.start as usize >= self.source_len
                    && value.as_ref() == literal.value.as_bytes()
                    && self.text.get(span.start as usize..span.end as usize) == Some(raw))
                .then_some(*span)
            })
    }
}

/// Recheck a mutated AST using authored byte offsets, retaining virtual checked sites.
pub fn rebuild_semantic(program: &mut Program<'_>) -> anyhow::Result<Scoping> {
    rebuild(program, None)
}

impl ArgumentLiterals {
    pub fn rebuild_semantic<'a>(
        &self,
        allocator: &'a oxc_allocator::Allocator,
        program: &mut Program<'a>,
    ) -> anyhow::Result<Scoping> {
        let arguments = (!self.sites.is_empty()
            && self.text.get(..self.source_len) == Some(program.source_text))
        .then_some((self, allocator));
        rebuild(program, arguments)
    }
}

fn rebuild<'a>(
    program: &mut Program<'a>,
    arguments: Option<(&ArgumentLiterals, &'a oxc_allocator::Allocator)>,
) -> anyhow::Result<Scoping> {
    let source = program.source_text;
    let mut authored = AuthoredSpans {
        arguments: arguments.map(|(literals, _)| literals),
        in_type: false,
        source,
        ordinal: 0,
        shifted: Vec::new(),
        invalid: None,
    };
    // Generic instance admission requires a text strictly below this bound.
    if source.len() < MAX_INSTANCE_TEXT {
        authored.visit_program(program);
    }
    let mut result = if let Some(span) = authored.invalid {
        Err(anyhow::anyhow!(
            "instance span {}..{} has no valid authored range in its {}-byte source",
            span.start,
            span.end,
            source.len()
        ))
    } else {
        if let Some((literals, allocator)) = arguments {
            program.source_text = allocator.alloc_str(&literals.text);
        }
        check_semantic(program)
    };
    program.source_text = source;
    if !authored.shifted.is_empty() {
        let mut restore = RestoreSpans {
            ordinal: 0,
            shifted: authored.shifted.into_iter().peekable(),
            scoping: result.as_mut().ok(),
        };
        restore.visit_program(program);
        debug_assert!(restore.shifted.next().is_none());
    }
    result
}

/// A tree whose spans already index its source needs no relocation.
pub fn check_semantic(program: &Program<'_>) -> anyhow::Result<Scoping> {
    let semantic = SemanticBuilder::new()
        .with_check_syntax_error(true)
        .build(program);
    if semantic.diagnostics.is_empty() {
        Ok(semantic.semantic.into_scoping())
    } else {
        Err(crate::check::TypeScriptDiagnostics::with_span(
            None,
            format!(
                "Oxc semantic: {}",
                crate::location::diagnostic_messages(semantic.diagnostics.iter())
            ),
        )
        .into())
    }
}

struct AuthoredSpans<'s> {
    arguments: Option<&'s ArgumentLiterals>,
    in_type: bool,
    source: &'s str,
    ordinal: usize,
    shifted: Vec<(usize, Span)>,
    invalid: Option<Span>,
}

impl<'a> VisitMut<'a> for AuthoredSpans<'_> {
    fn visit_span(&mut self, span: &mut Span) {
        let ordinal = self.ordinal;
        self.ordinal += 1;
        if span.start <= INSTANCE_MASK && span.end <= INSTANCE_MASK {
            return;
        }
        let Some((_, authored)) =
            InstancePosition::decode_span(span.start, span.end).filter(|(_, range)| {
                self.source
                    .get(range.start as usize..range.end as usize)
                    .is_some()
            })
        else {
            self.invalid.get_or_insert(*span);
            return;
        };
        self.shifted.push((ordinal, *span));
        *span = authored;
    }

    fn visit_binding_identifier(&mut self, binding: &mut BindingIdentifier<'a>) {
        self.visit_span(&mut binding.span);
    }

    fn visit_ts_type(&mut self, ty: &mut oxc_ast::ast::TSType<'a>) {
        let outer = std::mem::replace(&mut self.in_type, true);
        walk_mut::walk_ts_type(self, ty);
        self.in_type = outer;
    }

    fn visit_string_literal(&mut self, literal: &mut StringLiteral<'a>) {
        let span = literal.span;
        if span.start > INSTANCE_MASK || span.end > INSTANCE_MASK {
            let text = InstancePosition::decode_span(span.start, span.end)
                .and_then(|(_, range)| self.source.get(range.start as usize..range.end as usize));
            if !literal
                .raw
                .as_ref()
                .is_some_and(|raw| text == Some(raw.as_str()))
            {
                if self.in_type
                    && let Some(spelling) = self.arguments.and_then(|args| args.spelling(literal))
                {
                    self.visit_span(&mut literal.span);
                    literal.span = spelling;
                    return;
                }
                self.invalid.get_or_insert(span);
            }
        }
        walk_mut::walk_string_literal(self, literal);
    }
}

struct RestoreSpans<'s> {
    ordinal: usize,
    shifted: std::iter::Peekable<std::vec::IntoIter<(usize, Span)>>,
    scoping: Option<&'s mut Scoping>,
}

impl<'a> VisitMut<'a> for RestoreSpans<'_> {
    fn visit_span(&mut self, span: &mut Span) {
        let ordinal = self.ordinal;
        self.ordinal += 1;
        if self
            .shifted
            .peek()
            .is_some_and(|(saved, _)| *saved == ordinal)
            && let Some((_, original)) = self.shifted.next()
        {
            *span = original;
        }
    }

    fn visit_binding_identifier(&mut self, binding: &mut BindingIdentifier<'a>) {
        let authored = binding.span;
        self.visit_span(&mut binding.span);
        if binding.span != authored
            && let Some(scoping) = self.scoping.as_deref_mut()
            && let Some(symbol) = binding.symbol_id.get()
            && scoping.symbol_span(symbol) == authored
        {
            scoping.set_symbol_span(symbol, binding.span);
        }
    }
}

/// A position of kind `K`: the start and end offsets of its node in the final text.
#[derive(Debug)]
pub struct Site<K: SiteKind> {
    start: InstancePosition,
    end: u32,
    kind: PhantomData<fn() -> K>,
}

impl<K: SiteKind> Clone for Site<K> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<K: SiteKind> Copy for Site<K> {}

// Not derived: a derive would also ask the kind marker to be `Eq` and `Hash`, which a table keyed
// by sites of any kind cannot assume.
impl<K: SiteKind> PartialEq for Site<K> {
    fn eq(&self, other: &Self) -> bool {
        (self.start, self.end) == (other.start, other.end)
    }
}

impl<K: SiteKind> Eq for Site<K> {}

impl<K: SiteKind> std::hash::Hash for Site<K> {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        (self.start(), self.end, self.instance()).hash(state);
    }
}

impl<K: SiteKind> Site<K> {
    /// A position of the final text, or of the copy of a generic function made for one instance:
    /// the copy's spans carry the instance above `INSTANCE_SHIFT` (see `shift_span`), so that the
    /// facts the instance registered are found from the copy's nodes by the same lookup as any
    /// other site.
    fn new(start: u32, end: u32) -> Self {
        Self {
            start: InstancePosition::from_oxc(start),
            end: text_offset(end),
            kind: PhantomData,
        }
    }

    /// A position the checker found, which belongs to the instance being registered when it lies
    /// in the body of the generic function that instance is of.
    fn of_checker(start: u32, end: u32) -> Self {
        Self::new(start, end).in_instance(active_instance(start, end))
    }

    pub fn instance(&self) -> u32 {
        self.start.instance
    }

    /// The same position read under `instance`.
    pub fn in_instance(self, instance: u32) -> Self {
        Self {
            start: InstancePosition {
                instance,
                ..self.start
            },
            ..self
        }
    }

    pub fn start(&self) -> u32 {
        self.start.offset
    }

    pub(crate) fn from_range(range: InstanceSpan) -> Self {
        Self {
            start: range.start,
            end: range.end,
            kind: PhantomData,
        }
    }

    pub(crate) fn range(self) -> InstanceSpan {
        InstanceSpan {
            start: self.start,
            end: self.end,
        }
    }

    pub fn position(&self) -> InstancePosition {
        self.start
    }

    pub fn end(&self) -> u32 {
        self.end
    }

    /// A position a pass wrote after the parse, which no node of the source has: its fact is
    /// added after `verify_sites` has run.
    pub fn synthetic(start: u32, end: u32) -> Self {
        Self::new(start, end)
    }
}

impl<K: SiteKind> Site<K> {
    /// A tsrs node of the kind `K`, with the scanner's leading trivia skipped from its start. The
    /// kind is not checked here: a node of another kind is reported by `verify_sites`.
    pub fn of_tsrs_node(
        source: &str,
        node: impl std::ops::Deref<Target = tsrs_ast::Node>,
    ) -> Option<Self> {
        let start = node.global_pos()?;
        let end = node.global_end()?;
        let start = tsrs_scanner::skip_trivia(source, start);
        Some(Self::of_checker(start, end))
    }
}

thread_local! {
    static ACTIVE_INSTANCE: std::cell::Cell<Option<(u32, u32, u32)>> =
        const { std::cell::Cell::new(None) };
}

/// The instance a fact read at `start..end` belongs to: the active one when the position lies
/// inside the body of the generic function being registered under it, and 0 elsewhere.
fn active_instance(start: u32, end: u32) -> u32 {
    ACTIVE_INSTANCE.with(|active| match active.get() {
        Some((from, to, instance)) if from <= start && end <= to => instance,
        _ => 0,
    })
}

/// An identity stored in a fact's value must already belong to the copy.
/// Only the keys of offset and span tables move when the instance is merged.
/// Why `offset + 1`: the range of a copy is half open, and a declaration that starts where the
/// copy ends is not part of it.
pub fn checker_offset(offset: u32) -> u32 {
    match active_instance(offset, offset + 1) {
        0 => offset,
        instance => shift_offset(offset, instance),
    }
}

/// The active instance number regardless of a synthetic identity's source position.
pub fn active_instance_number() -> Option<u32> {
    ACTIVE_INSTANCE.with(|active| active.get().map(|(_, _, instance)| instance))
}

/// Names a synthetic identity in the active instance's reserved range when one is checked.
pub(crate) fn synthetic_identity(offset: u32) -> u32 {
    match active_instance_number() {
        Some(instance) if offset <= INSTANCE_MASK => shift_offset(offset, instance),
        _ => offset,
    }
}

/// Shifts `offset` into `instance`'s identity range when `instance` is non-zero.
pub(crate) fn member_identity(offset: u32, instance: u32) -> u32 {
    if instance == 0 {
        offset
    } else if offset <= INSTANCE_MASK {
        shift_offset(offset, instance)
    } else {
        offset
    }
}

/// An identity a checker minted for a synthetic view declaration, which lies past the source
/// text: it carries the active instance even though no source span encloses it, so two instances
/// never name the same view with different signatures. `None` when the synthetic offset is out
/// of the range an instance can share.
pub(crate) fn synthetic_view_offset(offset: u32) -> Option<u32> {
    if offset > INSTANCE_MASK {
        return None;
    }
    ACTIVE_INSTANCE.with(|active| match active.get() {
        Some((_, _, instance)) => Some(shift_offset(offset, instance)),
        None => Some(offset),
    })
}

/// Whether `start..end` lies outside the declaration of the instance currently being
/// registered. Collectors that validate the whole text use it to leave out another call of the
/// generic function whose type parameter this instance checker has already bound.
pub(crate) fn outside_instance_body(start: u32, end: u32) -> bool {
    ACTIVE_INSTANCE.with(|active| match active.get() {
        Some((from, to, _)) => !(from <= start && end <= to),
        None => false,
    })
}

/// Whether `start..end` shares a position with the declaration of the instance being registered.
pub(crate) fn overlaps_instance_body(start: u32, end: u32) -> bool {
    ACTIVE_INSTANCE.with(|active| {
        active
            .get()
            .is_some_and(|(from, to, _)| start < to && from < end)
    })
}

/// While alive, the sites minted from checker nodes inside `from..to` carry `instance`. Why a
/// scope and not a parameter of every collector: the collectors mint a site wherever a fact is
/// recorded, and a body registered under an instance reads the same positions as the plain one.
pub struct InstanceScope(Option<(u32, u32, u32)>);

impl InstanceScope {
    pub fn enter(from: u32, to: u32, instance: u32) -> Self {
        Self(ACTIVE_INSTANCE.with(|active| active.replace(Some((from, to, instance)))))
    }
}

impl Drop for InstanceScope {
    fn drop(&mut self) {
        ACTIVE_INSTANCE.with(|active| active.set(self.0));
    }
}

impl Site<ObjectSpread> {
    pub fn of_oxc_spread(node: &oxc_ast::ast::SpreadElement<'_>) -> Self {
        Self::new(node.span.start, node.span.end)
    }
}

impl Site<ForInStmt> {
    pub fn of_oxc_for_in(node: &oxc_ast::ast::ForInStatement<'_>) -> Self {
        Self::new(node.span.start, node.span.end)
    }
}

impl Site<ForOfStmt> {
    pub fn of_oxc_for_of(node: &oxc_ast::ast::ForOfStatement<'_>) -> Self {
        Self::new(node.span.start, node.span.end)
    }
}

impl Site<ExprStmt> {
    pub fn of_oxc_expression_statement(node: &oxc_ast::ast::ExpressionStatement<'_>) -> Self {
        Self::new(node.span.start, node.span.end)
    }
}

impl Site<FinallyBlock> {
    pub fn of_oxc_finalizer(node: &oxc_ast::ast::BlockStatement<'_>) -> Self {
        Self::new(node.span.start, node.span.end)
    }
}

impl Site<AwaitExpr> {
    pub fn of_oxc_await(node: &oxc_ast::ast::AwaitExpression<'_>) -> Self {
        Self::new(node.span.start, node.span.end)
    }
}

impl Site<ReturnStmt> {
    pub fn of_oxc_return(node: &oxc_ast::ast::ReturnStatement<'_>) -> Self {
        Self::new(node.span.start, node.span.end)
    }
}

impl Site<NewExpr> {
    pub fn of_oxc_new(node: &oxc_ast::ast::NewExpression<'_>) -> Self {
        Self::new(node.span.start, node.span.end)
    }

    /// The span of the `new` expression a pass wrote in place of the node it replaced.
    pub fn of_oxc_new_span(span: oxc_span::Span) -> Self {
        Self::new(span.start, span.end)
    }
}

impl Site<Decorator> {
    pub fn of_oxc_decorator(node: &oxc_ast::ast::Decorator<'_>) -> Self {
        Self::new(node.span.start, node.span.end)
    }
}

impl Site<ArrowFn> {
    pub fn of_oxc_arrow(node: &oxc_ast::ast::ArrowFunctionExpression<'_>) -> Self {
        Self::new(node.span.start, node.span.end)
    }
}

impl Site<MemberName> {
    /// The name node of a tsrs member access. Trivia the scanner attributes to the node's start is
    /// skipped here, once, so no caller repeats it.
    pub fn of_tsrs(
        source: &str,
        name: impl std::ops::Deref<Target = tsrs_ast::Node>,
    ) -> Option<Self> {
        let start = name.global_pos()?;
        let end = name.global_end()?;
        Some(Self::of_checker(
            tsrs_scanner::skip_trivia(source, start),
            end,
        ))
    }

    pub fn of_oxc(member: &StaticMemberExpression<'_>) -> Self {
        Self::new(member.property.span.start, member.property.span.end)
    }

    /// A member name a pass wrote into the text it then parsed, by the offsets it wrote it at.
    pub fn of_name_span(start: u32, end: u32) -> Self {
        Self::new(start, end)
    }
}

impl Site<CallExpr> {
    /// A tsrs call node. Its start has the scanner's leading trivia skipped, as for a member name.
    pub fn of_tsrs_call(
        source: &str,
        call: impl std::ops::Deref<Target = tsrs_ast::Node>,
    ) -> Option<Self> {
        let start = call.global_pos()?;
        let end = call.global_end()?;
        Some(Self::of_checker(
            tsrs_scanner::skip_trivia(source, start),
            end,
        ))
    }

    pub fn of_oxc_call(call: &oxc_ast::ast::CallExpression<'_>) -> Self {
        Self::new(call.span.start, call.span.end)
    }

    /// The span of a call node a pass recorded before it replaced the call.
    pub fn of_oxc_call_span(span: oxc_span::Span) -> Self {
        Self::new(span.start, span.end)
    }
}

impl Site<UnaryPlus> {
    /// A tsrs prefix unary node, with the scanner's leading trivia skipped.
    pub fn of_tsrs_unary(
        source: &str,
        node: impl std::ops::Deref<Target = tsrs_ast::Node>,
    ) -> Option<Self> {
        let start = node.global_pos()?;
        let end = node.global_end()?;
        Some(Self::of_checker(
            tsrs_scanner::skip_trivia(source, start),
            end,
        ))
    }

    pub fn of_oxc_unary(unary: &oxc_ast::ast::UnaryExpression<'_>) -> Self {
        Self::new(unary.span.start, unary.span.end)
    }
}

impl Site<ObjectPattern> {
    pub fn of_oxc_object_pattern(node: &oxc_ast::ast::ObjectPattern<'_>) -> Self {
        Self::new(node.span.start, node.span.end)
    }
}

impl Site<ArrayPattern> {
    pub fn of_oxc_array_pattern(node: &oxc_ast::ast::ArrayPattern<'_>) -> Self {
        Self::new(node.span.start, node.span.end)
    }
}

impl Site<TypeQuery> {
    pub fn of_oxc_query(query: &oxc_ast::ast::TSTypeQuery<'_>) -> Self {
        Self::new(query.span.start, query.span.end)
    }
}

impl Site<Ident> {
    pub fn of_oxc_name(identifier: &oxc_ast::ast::IdentifierName<'_>) -> Self {
        Self::new(identifier.span.start, identifier.span.end)
    }

    /// A tsrs identifier node, with the scanner's leading trivia skipped.
    pub fn of_tsrs_ident(
        source: &str,
        node: impl std::ops::Deref<Target = tsrs_ast::Node>,
    ) -> Option<Self> {
        let start = node.global_pos()?;
        let end = node.global_end()?;
        Some(Self::of_checker(
            tsrs_scanner::skip_trivia(source, start),
            end,
        ))
    }

    pub fn of_oxc_ident(identifier: &oxc_ast::ast::IdentifierReference<'_>) -> Self {
        Self::of_oxc_ident_span(identifier.span)
    }

    /// The full span of a checked identifier, including an actual resolved binding's span.
    pub fn of_oxc_ident_span(span: oxc_span::Span) -> Self {
        Self::new(span.start, span.end)
    }

    pub fn of_oxc_binding(identifier: &oxc_ast::ast::BindingIdentifier<'_>) -> Self {
        Self::new(identifier.span.start, identifier.span.end)
    }
}

impl Site<Expr> {
    /// A tsrs expression node, with the scanner's leading trivia skipped.
    pub fn of_tsrs_expr(
        source: &str,
        node: impl std::ops::Deref<Target = tsrs_ast::Node>,
    ) -> Option<Self> {
        let start = node.global_pos()?;
        let end = node.global_end()?;
        Some(Self::of_checker(
            tsrs_scanner::skip_trivia(source, start),
            end,
        ))
    }

    /// TSRS builds a binary comma tree, while Oxc parses a contiguous comma
    /// list as one SequenceExpression. Every comma contributes its left
    /// operand to the checked operand census, but only the outermost direct
    /// comma node has a corresponding expression site in Oxc. Parentheses
    /// and other wrapper nodes delimit separate lists.
    pub fn tsrs_sequence_projection(
        source: &str,
        node: tsrs_core::P<tsrs_ast::Node>,
    ) -> Option<(tsrs_core::P<tsrs_ast::Node>, Option<Self>)> {
        use tsrs_ast::Kind;
        let comma = |node: tsrs_core::P<tsrs_ast::Node>| {
            (node.kind() == Kind::BinaryExpression)
                .then(|| node.as_binary_expression())
                .filter(|binary| binary.operator_token().kind() == Kind::CommaToken)
        };
        let binary = comma(node)?;
        let flattened = node
            .parent()
            .and_then(comma)
            .is_some_and(|parent| parent.left() == node || parent.right() == node);
        Some((
            binary.left(),
            if flattened {
                None
            } else {
                Self::of_tsrs_expr(source, node)
            },
        ))
    }

    pub fn of_oxc_expr(expression: &oxc_ast::ast::Expression<'_>) -> Self {
        Self::of_oxc_span(expression.span())
    }

    pub fn of_oxc_span(span: oxc_span::Span) -> Self {
        Self::new(span.start, span.end)
    }
}

/// A fact of `table` names a `kind` position that the parsed program does not have.
#[derive(Debug)]
pub struct SiteMiss {
    pub table: &'static str,
    pub kind: &'static str,
    pub start: u32,
    pub end: u32,
}

impl std::fmt::Display for SiteMiss {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "internal: the checker recorded `{}` for a {} at {}..{} that the parse of the same text does not have",
            self.table, self.kind, self.start, self.end
        )
    }
}

impl std::error::Error for SiteMiss {}

impl SiteMiss {
    pub fn into_internal(self) -> anyhow::Error {
        anyhow::Error::new(self).context(typeudon_hir::InternalError)
    }
}

/// Where a table reports one of its sites to the verification.
pub struct SiteRef {
    pub kind: usize,
    pub kind_name: &'static str,
    pub start: u32,
    pub end: u32,
    /// The instance of the site, which the verification does not read.
    pub instance: u32,
}

impl SiteRef {
    pub fn of<K: SiteKind>(site: &Site<K>) -> Self {
        Self {
            kind: K::INDEX,
            kind_name: K::NAME,
            start: site.start(),
            end: site.end,
            instance: site.instance(),
        }
    }
}

/// Every position of the wanted kinds in one parsed, unmutated program.
pub struct SiteIndex {
    positions: [HashSet<(u32, u32)>; KINDS],
}

impl SiteIndex {
    pub fn of(program: &Program<'_>, wanted: [bool; KINDS]) -> Self {
        struct Walk<'i> {
            index: &'i mut SiteIndex,
            wanted: [bool; KINDS],
        }
        impl<'a> Visit<'a> for Walk<'_> {
            fn visit_ts_type_query(&mut self, it: &oxc_ast::ast::TSTypeQuery<'a>) {
                if self.wanted[TypeQuery::INDEX] {
                    self.index.positions[TypeQuery::INDEX].insert((it.span.start, it.span.end));
                }
                oxc_ast_visit::walk::walk_ts_type_query(self, it);
            }

            fn visit_static_member_expression(&mut self, it: &StaticMemberExpression<'a>) {
                if self.wanted[MemberName::INDEX] {
                    let span = it.property.span();
                    self.index.positions[MemberName::INDEX].insert((span.start, span.end));
                }
                oxc_ast_visit::walk::walk_static_member_expression(self, it);
            }

            /// The key of an object pattern reads that member of the value, and the normalization
            /// writes the read as `value.key` with the key's span.
            fn visit_binding_property(&mut self, it: &oxc_ast::ast::BindingProperty<'a>) {
                if self.wanted[MemberName::INDEX]
                    && let oxc_ast::ast::PropertyKey::StaticIdentifier(key) = &it.key
                {
                    self.index.positions[MemberName::INDEX].insert((key.span.start, key.span.end));
                }
                oxc_ast_visit::walk::walk_binding_property(self, it);
            }

            /// A `#name` member keeps its span when the normalization renames it to an ordinary
            /// member (`private_names`), so its name is a member name of the later tree.
            fn visit_private_field_expression(
                &mut self,
                it: &oxc_ast::ast::PrivateFieldExpression<'a>,
            ) {
                if self.wanted[MemberName::INDEX] {
                    self.index.positions[MemberName::INDEX]
                        .insert((it.field.span.start, it.field.span.end));
                }
                oxc_ast_visit::walk::walk_private_field_expression(self, it);
            }

            /// A computed member access whose key is a compile-time constant name is written
            /// as a static access after the check, and the name keeps the key expression's span.
            fn visit_computed_member_expression(
                &mut self,
                it: &oxc_ast::ast::ComputedMemberExpression<'a>,
            ) {
                if self.wanted[MemberName::INDEX] {
                    let span = it.expression.span();
                    self.index.positions[MemberName::INDEX].insert((span.start, span.end));
                }
                oxc_ast_visit::walk::walk_computed_member_expression(self, it);
            }

            fn visit_call_expression(&mut self, it: &oxc_ast::ast::CallExpression<'a>) {
                if self.wanted[CallExpr::INDEX] {
                    self.index.positions[CallExpr::INDEX].insert((it.span.start, it.span.end));
                }
                oxc_ast_visit::walk::walk_call_expression(self, it);
            }

            /// A tag call: the checker resolves it as a call of the tag with the template's parts.
            fn visit_tagged_template_expression(
                &mut self,
                it: &oxc_ast::ast::TaggedTemplateExpression<'a>,
            ) {
                if self.wanted[CallExpr::INDEX] {
                    self.index.positions[CallExpr::INDEX].insert((it.span.start, it.span.end));
                }
                oxc_ast_visit::walk::walk_tagged_template_expression(self, it);
            }

            fn visit_chain_element(&mut self, it: &oxc_ast::ast::ChainElement<'a>) {
                if self.wanted[MemberName::INDEX]
                    && let oxc_ast::ast::ChainElement::ComputedMemberExpression(member) = it
                {
                    let span = member.expression.span();
                    self.index.positions[MemberName::INDEX].insert((span.start, span.end));
                }
                oxc_ast_visit::walk::walk_chain_element(self, it);
            }

            fn visit_expression(&mut self, it: &oxc_ast::ast::Expression<'a>) {
                if self.wanted[Expr::INDEX] {
                    let span = it.span();
                    self.index.positions[Expr::INDEX].insert((span.start, span.end));
                }
                oxc_ast_visit::walk::walk_expression(self, it);
            }

            fn visit_object_expression(&mut self, it: &oxc_ast::ast::ObjectExpression<'a>) {
                if self.wanted[ObjectSpread::INDEX] {
                    for property in &it.properties {
                        if let oxc_ast::ast::ObjectPropertyKind::SpreadProperty(spread) = property {
                            self.index.positions[ObjectSpread::INDEX]
                                .insert((spread.span.start, spread.span.end));
                        }
                    }
                }
                oxc_ast_visit::walk::walk_object_expression(self, it);
            }

            fn visit_for_in_statement(&mut self, it: &oxc_ast::ast::ForInStatement<'a>) {
                if self.wanted[ForInStmt::INDEX] {
                    self.index.positions[ForInStmt::INDEX].insert((it.span.start, it.span.end));
                }
                oxc_ast_visit::walk::walk_for_in_statement(self, it);
            }

            fn visit_for_of_statement(&mut self, it: &oxc_ast::ast::ForOfStatement<'a>) {
                if self.wanted[ForOfStmt::INDEX] {
                    self.index.positions[ForOfStmt::INDEX].insert((it.span.start, it.span.end));
                }
                oxc_ast_visit::walk::walk_for_of_statement(self, it);
            }

            fn visit_try_statement(&mut self, it: &oxc_ast::ast::TryStatement<'a>) {
                if self.wanted[FinallyBlock::INDEX]
                    && let Some(block) = &it.finalizer
                {
                    self.index.positions[FinallyBlock::INDEX]
                        .insert((block.span.start, block.span.end));
                }
                oxc_ast_visit::walk::walk_try_statement(self, it);
            }

            fn visit_expression_statement(&mut self, it: &oxc_ast::ast::ExpressionStatement<'a>) {
                if self.wanted[ExprStmt::INDEX] {
                    self.index.positions[ExprStmt::INDEX].insert((it.span.start, it.span.end));
                }
                oxc_ast_visit::walk::walk_expression_statement(self, it);
            }

            fn visit_simple_assignment_target(
                &mut self,
                it: &oxc_ast::ast::SimpleAssignmentTarget<'a>,
            ) {
                if self.wanted[Expr::INDEX] {
                    let span = it.span();
                    self.index.positions[Expr::INDEX].insert((span.start, span.end));
                }
                oxc_ast_visit::walk::walk_simple_assignment_target(self, it);
            }

            fn visit_array_assignment_target(
                &mut self,
                it: &oxc_ast::ast::ArrayAssignmentTarget<'a>,
            ) {
                if self.wanted[Expr::INDEX] {
                    self.index.positions[Expr::INDEX].insert((it.span.start, it.span.end));
                }
                oxc_ast_visit::walk::walk_array_assignment_target(self, it);
            }

            fn visit_object_assignment_target(
                &mut self,
                it: &oxc_ast::ast::ObjectAssignmentTarget<'a>,
            ) {
                if self.wanted[Expr::INDEX] {
                    self.index.positions[Expr::INDEX].insert((it.span.start, it.span.end));
                }
                oxc_ast_visit::walk::walk_object_assignment_target(self, it);
            }

            fn visit_await_expression(&mut self, it: &oxc_ast::ast::AwaitExpression<'a>) {
                if self.wanted[AwaitExpr::INDEX] {
                    self.index.positions[AwaitExpr::INDEX].insert((it.span.start, it.span.end));
                }
                oxc_ast_visit::walk::walk_await_expression(self, it);
            }

            fn visit_return_statement(&mut self, it: &oxc_ast::ast::ReturnStatement<'a>) {
                if self.wanted[ReturnStmt::INDEX] {
                    self.index.positions[ReturnStmt::INDEX].insert((it.span.start, it.span.end));
                }
                oxc_ast_visit::walk::walk_return_statement(self, it);
            }

            fn visit_new_expression(&mut self, it: &oxc_ast::ast::NewExpression<'a>) {
                if self.wanted[NewExpr::INDEX] {
                    self.index.positions[NewExpr::INDEX].insert((it.span.start, it.span.end));
                }
                oxc_ast_visit::walk::walk_new_expression(self, it);
            }

            fn visit_decorator(&mut self, it: &oxc_ast::ast::Decorator<'a>) {
                if self.wanted[Decorator::INDEX] {
                    self.index.positions[Decorator::INDEX].insert((it.span.start, it.span.end));
                }
                oxc_ast_visit::walk::walk_decorator(self, it);
            }

            fn visit_arrow_function_expression(
                &mut self,
                it: &oxc_ast::ast::ArrowFunctionExpression<'a>,
            ) {
                if self.wanted[ArrowFn::INDEX] {
                    self.index.positions[ArrowFn::INDEX].insert((it.span.start, it.span.end));
                }
                oxc_ast_visit::walk::walk_arrow_function_expression(self, it);
            }

            fn visit_object_pattern(&mut self, it: &oxc_ast::ast::ObjectPattern<'a>) {
                if self.wanted[ObjectPattern::INDEX] {
                    self.index.positions[ObjectPattern::INDEX].insert((it.span.start, it.span.end));
                }
                oxc_ast_visit::walk::walk_object_pattern(self, it);
            }

            fn visit_array_pattern(&mut self, it: &oxc_ast::ast::ArrayPattern<'a>) {
                if self.wanted[ArrayPattern::INDEX] {
                    self.index.positions[ArrayPattern::INDEX].insert((it.span.start, it.span.end));
                }
                oxc_ast_visit::walk::walk_array_pattern(self, it);
            }

            fn visit_identifier_reference(&mut self, it: &oxc_ast::ast::IdentifierReference<'a>) {
                if self.wanted[Ident::INDEX] {
                    self.index.positions[Ident::INDEX].insert((it.span.start, it.span.end));
                }
            }

            fn visit_identifier_name(&mut self, it: &oxc_ast::ast::IdentifierName<'a>) {
                if self.wanted[Ident::INDEX] {
                    self.index.positions[Ident::INDEX].insert((it.span.start, it.span.end));
                }
            }

            fn visit_binding_identifier(&mut self, it: &oxc_ast::ast::BindingIdentifier<'a>) {
                if self.wanted[Ident::INDEX] {
                    self.index.positions[Ident::INDEX].insert((it.span.start, it.span.end));
                }
            }

            fn visit_unary_expression(&mut self, it: &oxc_ast::ast::UnaryExpression<'a>) {
                if self.wanted[UnaryPlus::INDEX]
                    && it.operator == oxc_syntax::operator::UnaryOperator::UnaryPlus
                {
                    self.index.positions[UnaryPlus::INDEX].insert((it.span.start, it.span.end));
                }
                oxc_ast_visit::walk::walk_unary_expression(self, it);
            }
        }
        let mut index = Self {
            positions: Default::default(),
        };
        Walk {
            index: &mut index,
            wanted,
        }
        .visit_program(program);
        index
    }

    pub fn contains(&self, site: &SiteRef) -> bool {
        self.positions[site.kind].contains(&(site.start, site.end))
    }
}
