//! Actual current lexical read/declaration initialization authority shared by normalization.
//! Statement order is based on the current AST, not offsets or authored names. No value or
//! semantic-copy authority is inferred: clients must independently authenticate their source.
use super::lexical_identity::{LexicalDeclaration, resolved_read};
use super::*;
use oxc_allocator::{Address, GetAddress, UnstableAddress};
use oxc_ast_visit::{Visit, walk};
use oxc_span::GetSpan;
use oxc_syntax::node::NodeId;
use typeudon_frontend_registration::module_reach::ModuleReach;
use typeudon_frontend_registration::statement_order::{Position, StatementOrder, execution_scope};

pub(super) struct InitializedRead {
    pub(super) declaration: Address,
    declaration_scope: ScopeId,
    read_scope: ScopeId,
}

impl InitializedRead {
    /// Moving a body into another execution home can change the caller's checked capture set.
    pub(super) fn same_execution(&self, scoping: &Scoping) -> bool {
        execution_scope(scoping, self.declaration_scope)
            == execution_scope(scoping, self.read_scope)
    }

    pub(super) fn declaration_scope(&self) -> ScopeId {
        self.declaration_scope
    }

    pub(super) fn read_scope(&self) -> ScopeId {
        self.read_scope
    }

    pub(super) fn same_declaration_execution(&self, other: &Self, scoping: &Scoping) -> bool {
        execution_scope(scoping, self.declaration_scope)
            == execution_scope(scoping, other.declaration_scope)
    }
}

/// Only a read that will be consumed by a checked capture update may rely on
/// invocation time. The original scalar and final argument reads still need
/// their own lexical initialization receipts.
pub(super) struct InvocationReads<'s, 'a> {
    pub(super) allocator: &'a Allocator,
    pub(super) checked: &'s CheckedSource,
    pub(super) holders: &'s HashSet<SymbolId>,
}

/// Exact current reads of wanted retained declarations. A const must precede its read in the
/// same proved non-hoisted context, or the linked module must establish that no earlier
/// evaluation route can reach the root binding. A directly authored module function is initialized
/// by module instantiation, not by reaching its statement. Both require the actual semantic binding.
pub(super) fn initialized_reads<'a>(
    program: &Program<'a>,
    scoping: &Scoping,
    wanted_declarations: HashSet<Address>,
    wanted_read: impl Fn(Address, SymbolId) -> bool,
    undefined: impl Fn(&IdentifierReference<'_>) -> bool,
) -> HashMap<Address, InitializedRead> {
    initialized_reads_with_invocations(
        program,
        None,
        scoping,
        wanted_declarations,
        wanted_read,
        undefined,
    )
}

pub(super) fn initialized_reads_with_invocations<'a>(
    program: &Program<'a>,
    invocations: Option<InvocationReads<'_, 'a>>,
    scoping: &Scoping,
    wanted_declarations: HashSet<Address>,
    wanted_read: impl Fn(Address, SymbolId) -> bool,
    undefined: impl Fn(&IdentifierReference<'_>) -> bool,
) -> HashMap<Address, InitializedRead> {
    if wanted_declarations.is_empty() {
        return HashMap::default();
    }
    let mut inventory = Inventory {
        scoping,
        wanted_read: &wanted_read,
        wanted_declarations,
        order: StatementOrder::default(),
        hoisted: 0,
        scopes: std::vec::Vec::new(),
        declarations: HashMap::default(),
        reads: std::vec::Vec::new(),
    };
    inventory.visit_program(program);
    let mut module_reach = None;
    let mut retained = HashMap::default();
    let mut pending = std::vec::Vec::new();
    let mut repeated = HashSet::default();
    for (address, symbol, node, position, hoisted, read_scope) in inventory.reads {
        let Some(Some(declaration)) = inventory.declarations.get(&symbol) else {
            continue;
        };
        if declaration.node != node || scoping.symbol_is_mutated(symbol) {
            continue;
        }
        let initialized = match declaration.point {
            Initialization::Statement {
                position: earlier,
                hoisted: home,
            } => {
                (home == hoisted && inventory.order.precedes(earlier, position))
                    || (scoping.symbol_scope_id(symbol) == scoping.root_scope_id()
                        && !module_reach
                            .get_or_insert_with(|| {
                                ModuleReach::with_undefined_reads(program, scoping, &undefined)
                            })
                            .reached_before(scoping, symbol))
            }
            // `LexicalDeclaration::of_function` already established its immutable original
            // current module binding at the actual declaration allocation.
            Initialization::ModuleInstantiation => true,
        };
        let read = InitializedRead {
            declaration: declaration.address,
            declaration_scope: scoping.symbol_scope_id(symbol),
            read_scope,
        };
        if initialized {
            if retained.insert(address, read).is_some() {
                repeated.insert(address);
            }
        } else if invocations
            .as_ref()
            .is_some_and(|context| context.holders.contains(&symbol))
            && !read.same_execution(scoping)
            && read.declaration_scope != scoping.root_scope_id()
        {
            pending.push((
                address,
                read,
                (execution_scope(scoping, read_scope), symbol),
            ));
        }
    }
    if let Some(context) = invocations {
        let queries = pending.iter().map(|(_, _, query)| *query).collect();
        let ready = super::local_functions::initialized_at_invocations(
            context.allocator,
            program,
            scoping,
            context.checked,
            &queries,
        );
        for (address, read, query) in pending {
            if ready.contains(&query) && retained.insert(address, read).is_some() {
                repeated.insert(address);
            }
        }
    }
    for address in repeated {
        retained.remove(&address);
    }
    retained
}

enum Initialization {
    Statement { position: Position, hoisted: u32 },
    ModuleInstantiation,
}

struct Declaration {
    address: Address,
    node: NodeId,
    point: Initialization,
}

struct Inventory<'s> {
    scoping: &'s Scoping,
    wanted_read: &'s dyn Fn(Address, SymbolId) -> bool,
    wanted_declarations: HashSet<Address>,
    order: StatementOrder,
    hoisted: u32,
    scopes: std::vec::Vec<Option<ScopeId>>,
    declarations: HashMap<SymbolId, Option<Declaration>>,
    reads: std::vec::Vec<(Address, SymbolId, NodeId, Option<Position>, u32, ScopeId)>,
}

impl Inventory<'_> {
    fn record(&mut self, symbol: SymbolId, declaration: Declaration) {
        self.declarations
            .entry(symbol)
            .and_modify(|entry| *entry = None)
            .or_insert(Some(declaration));
    }
}

impl<'a> Visit<'a> for Inventory<'_> {
    fn enter_scope(&mut self, _: ScopeFlags, scope: &std::cell::Cell<Option<ScopeId>>) {
        self.scopes.push(scope.get());
    }
    fn leave_scope(&mut self) {
        self.scopes.pop();
    }
    fn visit_statements(&mut self, statements: &oxc_allocator::Vec<'a, Statement<'a>>) {
        let list = self.order.enter_list();
        for (ordinal, statement) in statements.iter().enumerate() {
            self.order
                .enter_statement(list, ordinal, statement.span().start);
            if let Statement::VariableDeclaration(declaration) = statement
                && declaration.kind == VariableDeclarationKind::Const
                && let Some(position) = self.order.current()
            {
                for declarator in &declaration.declarations {
                    if let BindingPattern::BindingIdentifier(binding) = &declarator.id
                        && declarator.init.is_some()
                        && let Some(symbol) = binding.symbol_id.get()
                        && symbol.index() < self.scoping.symbols_len()
                        && self.scopes.last().copied().flatten()
                            == Some(self.scoping.symbol_scope_id(symbol))
                        && self.wanted_declarations.contains(&binding.address())
                    {
                        self.record(
                            symbol,
                            Declaration {
                                address: binding.address(),
                                node: declarator.node_id.get(),
                                point: Initialization::Statement {
                                    position,
                                    hoisted: self.hoisted,
                                },
                            },
                        );
                    }
                }
            } else if let Statement::FunctionDeclaration(function) = statement
                && self.scopes.last().copied().flatten() == Some(self.scoping.root_scope_id())
                && self.wanted_declarations.contains(&function.address())
                && let Some(declared) = LexicalDeclaration::of_function(function, self.scoping)
            {
                self.record(
                    declared.symbol,
                    Declaration {
                        address: function.address(),
                        node: declared.node,
                        point: Initialization::ModuleInstantiation,
                    },
                );
            }
            self.visit_statement(statement);
        }
        self.order.exit_list(list);
    }

    fn visit_function(&mut self, function: &Function<'a>, flags: oxc_syntax::scope::ScopeFlags) {
        let hoisted = u32::from(function.r#type == FunctionType::FunctionDeclaration);
        self.hoisted += hoisted;
        walk::walk_function(self, function, flags);
        self.hoisted -= hoisted;
    }

    fn visit_identifier_reference(&mut self, read: &IdentifierReference<'a>) {
        if let Some(scope) = self.scopes.last().copied().flatten()
            && let Some(id) = read.reference_id.get()
            && id.index() < self.scoping.references_len()
            && let Some(symbol) = self.scoping.get_reference(id).symbol_id()
            && (self.wanted_read)(read.unstable_address(), symbol)
            && let Some(declaration) = resolved_read(read, id, scope, self.scoping)
        {
            self.reads.push((
                read.unstable_address(),
                declaration.symbol,
                declaration.node,
                self.order.current(),
                self.hoisted,
                scope,
            ));
        }
    }
}
