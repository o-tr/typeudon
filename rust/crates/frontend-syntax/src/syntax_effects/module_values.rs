//! Actual module-initialization scalar values and effect-free calls. Declarations are
//! published only after their evaluation step. A demanded initializer is evaluated at its
//! own step, a function body at its invocation step. No source name, offset or future
//! initializer can supply a value; unrelated initializer trees need not be evaluated.
use super::{is_constant_with, ordinary_value};
use crate::lexical_identity::{
    LexicalDeclaration, resolved_direct_call, resolved_read, resolved_symbol,
};
use oxc_ast::ast::*;
use oxc_semantic::{ScopeId, Scoping, SymbolId};
use std::collections::{HashMap, HashSet};
use typeudon_semantics::constant::Constant;

pub(crate) struct ModuleValues<'p, 'a, 's> {
    scoping: &'s Scoping,
    undefined: &'s dyn Fn(&IdentifierReference<'_>) -> bool,
    initialized: HashMap<SymbolId, (LexicalDeclaration, usize, &'p Expression<'a>)>,
    functions: HashMap<SymbolId, Option<(LexicalDeclaration, &'p Function<'a>)>>,
}

impl<'p, 'a, 's> ModuleValues<'p, 'a, 's> {
    pub(crate) fn new(
        program: &'p Program<'a>,
        scoping: &'s Scoping,
        undefined: &'s dyn Fn(&IdentifierReference<'_>) -> bool,
    ) -> Self {
        let mut functions = HashMap::new();
        for function in program
            .body
            .iter()
            .filter_map(crate::top_level::declared_function)
        {
            if let Some(declared) = LexicalDeclaration::of_function(function, scoping) {
                functions
                    .entry(declared.symbol)
                    .and_modify(|known| *known = None)
                    .or_insert(Some((declared, function)));
            }
        }
        Self {
            scoping,
            undefined,
            initialized: HashMap::new(),
            functions,
        }
    }

    /// Record only the completed immutable root declaration. Value proof is demand-driven
    /// at its actual original execution step, not eagerly repeated for unused declarations.
    pub(crate) fn publish(
        &mut self,
        declarator: &'p VariableDeclarator<'a>,
        kind: VariableDeclarationKind,
        step: usize,
    ) {
        let Some(binding) = LexicalDeclaration::of_root_const(declarator, kind, self.scoping)
        else {
            return;
        };
        let Some(initializer) = &declarator.init else {
            return;
        };
        self.initialized
            .insert(binding.symbol, (binding, step, initializer));
    }

    /// Only for an expression whose actual execution is at this current module step. The
    /// caller must not use this query for a deferred body or an unknown invocation time.
    pub(crate) fn is_inert(
        &self,
        expression: &Expression<'_>,
        scope: ScopeId,
        step: usize,
    ) -> bool {
        let mut query = Query::new(self);
        let frame = Frame::default();
        is_constant_with(expression, &mut |leaf| {
            query.leaf(leaf, scope, step, &frame)
        })
    }
}

fn ordinary_scalar(value: &Constant) -> bool {
    matches!(
        value,
        Constant::Number(_) | Constant::Boolean(_) | Constant::String(_)
    )
}

/// An actual invocation's initialized bindings. The exact lexical declaration is carried
/// with each value, and a later binding has no value until its initialization completes.
#[derive(Default)]
struct Frame(HashMap<SymbolId, (LexicalDeclaration, Constant)>);

impl Frame {
    fn read(&self, actual: LexicalDeclaration) -> Option<Constant> {
        let (declared, value) = self.0.get(&actual.symbol)?;
        (actual.node == declared.node).then(|| value.clone())
    }

    fn publish(&mut self, declared: LexicalDeclaration, value: Constant) -> Option<()> {
        use std::collections::hash_map::Entry;
        let Entry::Vacant(slot) = self.0.entry(declared.symbol) else {
            return None;
        };
        slot.insert((declared, value));
        Some(())
    }
}

/// Arguments in a memo key are exact JS primitive values (the two zeros differ). An
/// omitted argument is distinguished by the vector length; defaults are applied in frame order.
#[derive(PartialEq, Eq, Hash)]
enum ScalarArgument {
    Number(u64),
    Boolean(bool),
    String(Vec<u16>),
    Undefined,
}

impl ScalarArgument {
    fn of(value: &Constant) -> Option<Self> {
        Some(match value {
            Constant::Number(number) => Self::Number(number.to_bits()),
            Constant::Boolean(boolean) => Self::Boolean(*boolean),
            Constant::String(text) => Self::String(text.clone()),
            Constant::Undefined => Self::Undefined,
            _ => return None,
        })
    }
}

#[derive(PartialEq, Eq, Hash)]
struct Invocation {
    function: SymbolId,
    step: usize,
    arguments: Vec<ScalarArgument>,
}

/// Module values are memoized by the one completed declaration. Calls are memoized by
/// exact invocation step and actual arguments, and a recursive call at the same step
/// cannot establish its own proof regardless of whether its arguments change.
struct Query<'m, 'p, 'a, 's> {
    module: &'m ModuleValues<'p, 'a, 's>,
    values: HashMap<SymbolId, Option<Constant>>,
    calls: HashMap<Invocation, Option<Constant>>,
    active: HashSet<(SymbolId, usize)>,
}

impl<'m, 'p, 'a, 's> Query<'m, 'p, 'a, 's> {
    fn new(module: &'m ModuleValues<'p, 'a, 's>) -> Self {
        Self {
            module,
            values: HashMap::new(),
            calls: HashMap::new(),
            active: HashSet::new(),
        }
    }

    fn value(
        &mut self,
        expression: &Expression<'_>,
        scope: ScopeId,
        step: usize,
        frame: &Frame,
    ) -> Option<Constant> {
        ordinary_value(expression, &mut |leaf| self.leaf(leaf, scope, step, frame))
    }

    fn module_value(&mut self, actual: LexicalDeclaration, step: usize) -> Option<Constant> {
        let &(declared, completed, initializer) = self.module.initialized.get(&actual.symbol)?;
        if actual.node != declared.node || completed >= step {
            return None;
        }
        if let Some(value) = self.values.get(&actual.symbol) {
            return value.clone();
        }
        self.values.insert(actual.symbol, None);
        // A module initializer has its own lexical home and actual earlier execution step;
        // the caller's parameter/local frame is never its evaluation environment.
        let value = self
            .value(
                initializer,
                self.module.scoping.root_scope_id(),
                completed,
                &Frame::default(),
            )
            .filter(ordinary_scalar);
        self.values.insert(actual.symbol, value.clone());
        value
    }

    fn leaf(
        &mut self,
        expression: &Expression<'_>,
        scope: ScopeId,
        step: usize,
        frame: &Frame,
    ) -> Option<Constant> {
        match expression {
            Expression::Identifier(read) => {
                let id = read.reference_id.get()?;
                if (self.module.undefined)(read)
                    && resolved_symbol(read, id, scope, self.module.scoping) == Some(None)
                {
                    let reference = self.module.scoping.get_reference(id);
                    if reference.is_read() && !reference.is_write() {
                        return Some(Constant::Undefined);
                    }
                }
                let actual = resolved_read(read, id, scope, self.module.scoping)?;
                frame
                    .read(actual)
                    .or_else(|| self.module_value(actual, step))
            }
            Expression::CallExpression(call) => self.call(call, scope, step, frame),
            _ => None,
        }
    }

    fn call(
        &mut self,
        call: &CallExpression<'_>,
        scope: ScopeId,
        step: usize,
        frame: &Frame,
    ) -> Option<Constant> {
        let Expression::Identifier(callee) = &call.callee else {
            return None;
        };
        let actual =
            resolved_direct_call(call, callee.reference_id.get()?, scope, self.module.scoping)?;
        let (declared, function) = *self.module.functions.get(&actual.symbol)?.as_ref()?;
        if actual.node != declared.node
            || function.this_param.is_some()
            || function.params.rest.is_some()
            || call.arguments.len() > function.params.items.len()
        {
            return None;
        }
        // The caller owns every actual argument evaluation, from left to right, before
        // the first callee parameter or default is installed. Even an unused argument must prove.
        let arguments = call
            .arguments
            .iter()
            .map(|arg| self.value(arg.as_expression()?, scope, step, frame))
            .collect::<Option<Vec<_>>>()?;
        let key = Invocation {
            function: actual.symbol,
            step,
            arguments: arguments
                .iter()
                .map(ScalarArgument::of)
                .collect::<Option<Vec<_>>>()?,
        };
        let executing = (actual.symbol, step);
        // A cached earlier sibling's result is not permission to admit a recursive
        // execution path. Only separate actual earlier module steps are independent.
        if self.active.contains(&executing) {
            return None;
        }
        if let Some(value) = self.calls.get(&key) {
            return value.clone();
        }
        self.active.insert(executing);
        let value = self
            .run_frame(function, &arguments, step)
            .filter(ordinary_scalar);
        self.active.remove(&executing);
        self.calls.insert(key, value.clone());
        value
    }

    /// Straight-line ordinary source body, with plain formal parameters and immutable local
    /// scalar declarations. Anything that could run other code or has unproved completion
    /// is unknown. Both parameters and local constants use the exact same lexical owner and
    /// are published only after their initializer is evaluated.
    fn run_frame(
        &mut self,
        function: &Function<'_>,
        arguments: &[Constant],
        step: usize,
    ) -> Option<Constant> {
        let scope = function.scope_id.get()?;
        let body = function.body.as_ref()?;
        if !body.directives.is_empty() {
            return None;
        }
        let mut frame = Frame::default();
        for (index, parameter) in function.params.items.iter().enumerate() {
            let declared = LexicalDeclaration::of_parameter(parameter, scope, self.module.scoping)?;
            let mut value = arguments.get(index).cloned().unwrap_or(Constant::Undefined);
            if matches!(value, Constant::Undefined)
                && let Some(default) = &parameter.initializer
            {
                value = self.value(default, scope, step, &frame)?;
            }
            // Omitted undefined can be unused or initiate a default, but a read of it
            // still has no ordinary scalar receipt in the current evaluator.
            if !ordinary_scalar(&value) && !matches!(value, Constant::Undefined) {
                return None;
            }
            frame.publish(declared, value)?;
        }
        let (last, preceding) = body.statements.split_last()?;
        let Statement::ReturnStatement(ret) = last else {
            return None;
        };
        for statement in preceding {
            let Statement::VariableDeclaration(variables) = statement else {
                return None;
            };
            for declarator in &variables.declarations {
                let declared = LexicalDeclaration::of_const(
                    declarator,
                    variables.kind,
                    scope,
                    self.module.scoping,
                )?;
                let value = self
                    .value(declarator.init.as_ref()?, scope, step, &frame)
                    .filter(ordinary_scalar)?;
                frame.publish(declared, value)?;
            }
        }
        self.value(ret.argument.as_ref()?, scope, step, &frame)
    }
}
