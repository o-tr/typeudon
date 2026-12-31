//! Whether code the module runs before a binding is initialized can reach that binding.
//!
//! Node reports such a read as a `ReferenceError`; a rewrite that moves the bound value to where it
//! is used (a lifted function, a callback written in place) would not. The program is the linked
//! one, so the module body holds every module in evaluation order, import cycles included.
//! Everything a reached declaration mentions counts as reached, whether or not it is called.
use crate::syntax_effects::{ModuleValues, is_constant};
use oxc_allocator::{Address, UnstableAddress};
use oxc_ast::ast::*;
use oxc_ast_visit::{Visit, walk};
use oxc_semantic::Scoping;
use oxc_syntax::{scope::ScopeFlags, symbol::SymbolId};
use std::collections::{HashMap, HashSet};

struct Reference {
    /// Written where it runs with the module body, or in a function literal that may.
    may_run_in_place: bool,
    symbol: SymbolId,
}

pub struct ModuleReach {
    declaring: HashMap<SymbolId, Vec<usize>>,
    first_reach: HashMap<SymbolId, usize>,
    invalid_reference: bool,
}

#[derive(Default)]
struct Inventory {
    /// Actual statement order, including bodies moved or synthesized by normalization.
    references: Vec<Vec<Reference>>,
    declaring: HashMap<SymbolId, Vec<usize>>,
    /// A class can run its own methods through `this` without naming its class.
    self_running: HashSet<usize>,
    /// Root definitions that used the new authenticated ordinary-module effect query.
    /// If the current tree repeats a semantic read/declaration, retain their old reach edges.
    proved_inert: HashSet<usize>,
    duplicate_references: bool,
    invalid_reference: bool,
}

impl ModuleReach {
    pub fn new(program: &Program<'_>, scoping: &Scoping) -> Self {
        Self::with_undefined_reads(program, scoping, &|_| false)
    }

    /// The singleton predicate is an original checked occurrence receipt, not a name test.
    /// Its current lexical reference is independently authenticated by the effect owner.
    pub fn with_undefined_reads(
        program: &Program<'_>,
        scoping: &Scoping,
        undefined: &dyn Fn(&IdentifierReference<'_>) -> bool,
    ) -> Self {
        let root_classes: HashSet<Address> = crate::top_level::classes(program)
            .map(|class| class.unstable_address())
            .collect();
        let root_functions = program
            .body
            .iter()
            .filter_map(crate::top_level::declared_function)
            .map(|function| function.unstable_address())
            .collect();
        let imports = program
            .body
            .iter()
            .filter_map(|statement| match statement {
                Statement::ImportDeclaration(import) => Some(import),
                _ => None,
            })
            .flat_map(|import| import.specifiers.iter().flatten())
            .filter_map(|specifier| specifier.local().symbol_id.get())
            .collect();
        // The effect proof can now consume formal/local references too. Record actual
        // semantic slots once across the whole tree, not only its module references.
        let seen_references =
            (!root_classes.is_empty()).then(|| vec![false; scoping.references_len()]);
        let mut collect = Collect {
            scoping,
            inventory: Inventory::default(),
            statement: 0,
            functions: Vec::new(),
            method: false,
            root_classes,
            root_functions,
            in_declared_class: false,
            imports,
            values: ModuleValues::new(program, scoping, undefined),
            seen_references,
        };
        for statement in &program.body {
            let variables = match statement {
                Statement::VariableDeclaration(variables) => Some(variables),
                Statement::ExportDeclaration(export) => match &export.declaration {
                    Declaration::VariableDeclaration(variables) => Some(variables),
                    _ => None,
                },
                _ => None,
            };
            if let Some(variables) = variables {
                for declaration in &variables.declarations {
                    collect.next_statement();
                    collect.visit_variable_declarator(declaration);
                    collect
                        .values
                        .publish(declaration, variables.kind, collect.statement);
                }
            } else {
                collect.next_statement();
                collect.visit_statement(statement);
            }
        }
        collect.inventory.finish()
    }

    /// Whether a module-level symbol can be read before its declaration completes.
    /// Each top-level variable declarator has its actual evaluation step. Treat its own
    /// initializer as potentially early, never infer order from synthetic or retained spans.
    pub fn reached_before(&self, scoping: &Scoping, symbol: SymbolId) -> bool {
        if self.invalid_reference || scoping.symbol_scope_id(symbol) != scoping.root_scope_id() {
            return true;
        }
        let Some([declared]) = self.declaring.get(&symbol).map(Vec::as_slice) else {
            return true;
        };
        self.first_reach
            .get(&symbol)
            .is_some_and(|step| step <= declared)
    }
}

impl Inventory {
    fn finish(mut self) -> ModuleReach {
        if !self.proved_inert.is_empty() {
            let ambiguous = self.duplicate_references
                || self.invalid_reference
                || self.declaring.values().any(|steps| steps.len() != 1);
            if ambiguous {
                self.self_running.extend(self.proved_inert);
            }
        }
        let mut first_reach = HashMap::new();
        let mut reached = HashSet::new();
        let mut pending = Vec::new();
        // In increasing evaluation order, the first path into a declaration is its earliest
        // possible invocation. Its complete conservative dependency closure never needs to be
        // traversed again for a later root or a different queried scalar.
        for (step, references) in self.references.iter().enumerate() {
            if self.self_running.contains(&step) && reached.insert(step) {
                pending.push(step);
            }
            let mut enqueue = |symbol, pending: &mut Vec<usize>| {
                let std::collections::hash_map::Entry::Vacant(first) = first_reach.entry(symbol)
                else {
                    return;
                };
                first.insert(step);
                for &declaration in self.declaring.get(&symbol).into_iter().flatten() {
                    if reached.insert(declaration) {
                        pending.push(declaration);
                    }
                }
            };
            for reference in references.iter().filter(|r| r.may_run_in_place) {
                enqueue(reference.symbol, &mut pending);
            }
            while let Some(declaration) = pending.pop() {
                for reference in &self.references[declaration] {
                    enqueue(reference.symbol, &mut pending);
                }
            }
        }
        ModuleReach {
            declaring: self.declaring,
            first_reach,
            invalid_reference: self.invalid_reference,
        }
    }
}

struct Collect<'p, 'a, 's> {
    scoping: &'s Scoping,
    inventory: Inventory,
    statement: usize,
    functions: Vec<bool>,
    method: bool,
    root_classes: HashSet<Address>,
    root_functions: HashSet<Address>,
    in_declared_class: bool,
    imports: HashSet<SymbolId>,
    values: ModuleValues<'p, 'a, 's>,
    seen_references: Option<Vec<bool>>,
}

impl Collect<'_, '_, '_> {
    fn project_decorator(&self, decorator: &Decorator<'_>) -> bool {
        let callee = match &decorator.expression {
            Expression::CallExpression(call) => &call.callee,
            other => other,
        };
        let Expression::Identifier(name) = callee else {
            return true;
        };
        !name
            .reference_id
            .get()
            .and_then(|reference| self.scoping.get_reference(reference).symbol_id())
            .is_some_and(|symbol| self.imports.contains(&symbol))
    }

    fn next_statement(&mut self) {
        self.statement = self.inventory.references.len();
        self.inventory.references.push(Vec::new());
    }
}

/// A static field's value is installed as a class definition effect. A closed, effect-free value
/// does not run a class method, but a computed name can evaluate code independently of that value.
fn static_member_may_run_code(
    is_static: bool,
    computed_member: bool,
    value: Option<&Expression<'_>>,
    mut inert: impl FnMut(&Expression<'_>) -> bool,
) -> bool {
    is_static && value.is_some_and(|value| computed_member || !inert(value))
}

impl<'p, 'a> Visit<'a> for Collect<'p, 'a, '_> {
    fn visit_binding_identifier(&mut self, binding: &BindingIdentifier<'a>) {
        if let Some(symbol) = binding.symbol_id.get()
            && self.scoping.symbol_scope_id(symbol) == self.scoping.root_scope_id()
        {
            let statements = self.inventory.declaring.entry(symbol).or_default();
            if statements.last() != Some(&self.statement) {
                statements.push(self.statement);
            }
        }
    }

    fn visit_class(&mut self, class: &Class<'a>) {
        // A computed key has its own definition-time evaluation. Keep the old
        // conservative class reach whenever a static initializer coexists with one.
        let computed_member = class.body.body.iter().any(ClassElement::computed);
        // Only a root declaration actually executes at this module step. A nested/deferred
        // definition cannot borrow the current initialized-module state.
        let definition_scope = self
            .root_classes
            .contains(&class.unstable_address())
            .then(|| class.scope_id.get())
            .flatten();
        let mut used_proof = false;
        let mut inert = |value: &Expression<'_>| {
            if is_constant(value) {
                return true;
            }
            if definition_scope
                .is_some_and(|scope| self.values.is_inert(value, scope, self.statement))
            {
                used_proof = true;
                return true;
            }
            false
        };
        let runs_members = class.body.body.iter().any(|member| match member {
            ClassElement::StaticBlock(_) => true,
            // Parameter decorators evaluate with the class definition, not when its
            // method is later invoked. Even host decorators can evaluate an argument.
            ClassElement::MethodDefinition(method) => {
                method
                    .value
                    .params
                    .items
                    .iter()
                    .any(|parameter| !parameter.decorators.is_empty())
                    || method
                        .value
                        .params
                        .rest
                        .as_ref()
                        .is_some_and(|parameter| !parameter.decorators.is_empty())
            }
            ClassElement::PropertyDefinition(property) => static_member_may_run_code(
                property.r#static,
                computed_member,
                property.value.as_ref(),
                &mut inert,
            ),
            ClassElement::AccessorProperty(property) => static_member_may_run_code(
                property.r#static,
                computed_member,
                property.value.as_ref(),
                &mut inert,
            ),
            _ => false,
        });
        if !runs_members && used_proof {
            self.inventory.proved_inert.insert(self.statement);
        }
        // A decorator the project declares receives the class and may construct it. An import of
        // the linked program is a host declaration, which calls no project code.
        let project_decorator = class.decorators.iter().any(|d| self.project_decorator(d))
            || class.body.body.iter().any(|member| match member {
                ClassElement::MethodDefinition(method) => {
                    method.decorators.iter().any(|d| self.project_decorator(d))
                }
                ClassElement::PropertyDefinition(property) => property
                    .decorators
                    .iter()
                    .any(|d| self.project_decorator(d)),
                ClassElement::AccessorProperty(property) => property
                    .decorators
                    .iter()
                    .any(|d| self.project_decorator(d)),
                _ => false,
            });
        if runs_members || project_decorator {
            self.inventory.self_running.insert(self.statement);
        }
        let outer = std::mem::replace(
            &mut self.in_declared_class,
            self.root_classes.contains(&class.unstable_address()),
        );
        walk::walk_class(self, class);
        self.in_declared_class = outer;
    }

    fn visit_method_definition(&mut self, method: &MethodDefinition<'a>) {
        self.visit_decorators(&method.decorators);
        self.visit_property_key(&method.key);
        self.method = self.in_declared_class;
        self.visit_function(&method.value, ScopeFlags::Function);
    }

    fn visit_function(&mut self, function: &Function<'a>, flags: ScopeFlags) {
        let root_method = std::mem::take(&mut self.method);
        // A nested declaration can be invoked by a local name within its enclosing statement.
        // Only a root named function (or root class method) is independently deferred.
        let root_named = self.root_functions.contains(&function.unstable_address());
        let literal = !root_method && !root_named;
        self.functions.push(literal);
        walk::walk_function(self, function, flags);
        self.functions.pop();
    }

    fn visit_arrow_function_expression(&mut self, arrow: &ArrowFunctionExpression<'a>) {
        self.functions.push(true);
        walk::walk_arrow_function_expression(self, arrow);
        self.functions.pop();
    }

    fn visit_identifier_reference(&mut self, identifier: &IdentifierReference<'a>) {
        let Some(id) = identifier.reference_id.get() else {
            return;
        };
        if id.index() >= self.scoping.references_len() {
            self.inventory.invalid_reference = true;
            return;
        }
        if let Some(seen) = &mut self.seen_references
            && std::mem::replace(&mut seen[id.index()], true)
        {
            self.inventory.duplicate_references = true;
        }
        let symbol = self
            .scoping
            .get_reference(id)
            .symbol_id()
            .filter(|&symbol| self.scoping.symbol_scope_id(symbol) == self.scoping.root_scope_id());
        if let Some(symbol) = symbol {
            self.inventory.references[self.statement].push(Reference {
                may_run_in_place: self.functions.iter().all(|runs| *runs),
                symbol,
            });
        }
    }
}
