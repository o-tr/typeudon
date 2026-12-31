//! How control can leave a statement of the source other than by its end: the one place before
//! lowering that finds the target of a jump. After lowering `hir::completion_flow` answers it.
use oxc_ast::ast::*;

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum ExitKind {
    Return,
    Break,
    Continue,
}

/// A `return`, or a `break` or `continue` whose target is outside the statements asked about.
pub struct Exit<'a> {
    pub kind: ExitKind,
    pub label: Option<&'a str>,
    /// The address of the `ReturnStatement`, `BreakStatement` or `ContinueStatement`, for a
    /// rewrite to find it again in the same tree. Why not the span: generated jumps share spans.
    pub at: usize,
    /// Whether a loop or a labeled statement among those asked about is around it.
    pub enclosed: bool,
}

#[derive(Default)]
pub struct Completions<'a> {
    pub exits: Vec<Exit<'a>>,
    /// Whether a `throw` is written there, caught or not. A call that throws is not one.
    pub throws: bool,
}

impl Completions<'_> {
    /// Whether control can leave by `return`, `break` or `continue`.
    pub fn jumps_out(&self) -> bool {
        !self.exits.is_empty()
    }
}

/// A single inventory exit alone does not rule out earlier effects, a loop,
/// a conditional exit, a throwing expression, or a parameter initializer.
/// The caller owns the callee identity and evaluation of the call operands.
pub fn discardable_return(function: &Function<'_>) -> bool {
    if function.params.has_parameter() || function.r#async || function.generator {
        return false;
    }
    let Some(body) = &function.body else {
        return false;
    };
    let [Statement::ReturnStatement(ret)] = body.statements.as_slice() else {
        return false;
    };
    ret.argument
        .as_ref()
        .is_some_and(crate::syntax_effects::discardable)
}

pub fn of_statement<'s, 'a>(statement: &'s Statement<'a>) -> Completions<'s> {
    of_statements(std::slice::from_ref(statement))
}

pub fn of_statements<'s, 'a>(statements: &'s [Statement<'a>]) -> Completions<'s> {
    let mut walk = Walk::default();
    walk.statements(statements);
    walk.found
}

/// The statements around the one visited, among those asked about.
#[derive(Default)]
struct Walk<'s> {
    loops: usize,
    switches: usize,
    labels: Vec<&'s str>,
    found: Completions<'s>,
}

impl<'s> Walk<'s> {
    fn statements<'a>(&mut self, statements: &'s [Statement<'a>]) {
        for statement in statements {
            self.statement(statement);
        }
    }

    fn exit(&mut self, kind: ExitKind, label: Option<&'s str>, at: usize) {
        let enclosed = self.loops > 0 || !self.labels.is_empty();
        self.found.exits.push(Exit {
            kind,
            label,
            at,
            enclosed,
        });
    }

    fn jump(&mut self, kind: ExitKind, label: Option<&'s LabelIdentifier<'_>>, at: usize) {
        let label = label.map(|label| label.name.as_str());
        let stays = match label {
            Some(label) => self.labels.contains(&label),
            None => self.loops > 0 || kind == ExitKind::Break && self.switches > 0,
        };
        if !stays {
            self.exit(kind, label, at);
        }
    }

    fn looped<'a>(&mut self, body: &'s Statement<'a>) {
        self.loops += 1;
        self.statement(body);
        self.loops -= 1;
    }

    fn statement<'a>(&mut self, statement: &'s Statement<'a>) {
        match statement {
            Statement::ReturnStatement(it) => {
                self.exit(ExitKind::Return, None, std::ptr::from_ref(&**it).addr());
            }
            Statement::BreakStatement(it) => self.jump(
                ExitKind::Break,
                it.label.as_ref(),
                std::ptr::from_ref(&**it).addr(),
            ),
            Statement::ContinueStatement(it) => self.jump(
                ExitKind::Continue,
                it.label.as_ref(),
                std::ptr::from_ref(&**it).addr(),
            ),
            Statement::ThrowStatement(_) => self.found.throws = true,
            Statement::BlockStatement(it) => self.statements(&it.body),
            Statement::IfStatement(it) => {
                self.statement(&it.consequent);
                if let Some(alternate) = &it.alternate {
                    self.statement(alternate);
                }
            }
            Statement::LabeledStatement(it) => {
                self.labels.push(it.label.name.as_str());
                self.statement(&it.body);
                self.labels.pop();
            }
            Statement::SwitchStatement(it) => {
                self.switches += 1;
                for case in &it.cases {
                    self.statements(&case.consequent);
                }
                self.switches -= 1;
            }
            Statement::TryStatement(it) => {
                self.statements(&it.block.body);
                if let Some(handler) = &it.handler {
                    self.statements(&handler.body.body);
                }
                if let Some(finalizer) = &it.finalizer {
                    self.statements(&finalizer.body);
                }
            }
            Statement::WithStatement(it) => self.statement(&it.body),
            Statement::ForStatement(it) => self.looped(&it.body),
            Statement::ForInStatement(it) => self.looped(&it.body),
            Statement::ForOfStatement(it) => self.looped(&it.body),
            Statement::WhileStatement(it) => self.looped(&it.body),
            Statement::DoWhileStatement(it) => self.looped(&it.body),
            // A function or a class is another body, and no jump leaves a namespace body.
            Statement::VariableDeclaration(_)
            | Statement::FunctionDeclaration(_)
            | Statement::ClassDeclaration(_)
            | Statement::TSTypeAliasDeclaration(_)
            | Statement::TSInterfaceDeclaration(_)
            | Statement::TSEnumDeclaration(_)
            | Statement::TSExternalModuleDeclaration(_)
            | Statement::TSNamespaceDeclaration(_)
            | Statement::TSGlobalDeclaration(_)
            | Statement::TSImportEqualsDeclaration(_)
            | Statement::ImportDeclaration(_)
            | Statement::ExportAllDeclaration(_)
            | Statement::ExportDefaultDeclaration(_)
            | Statement::ExportDeclaration(_)
            | Statement::ExportNamedDeclaration(_)
            | Statement::ExportFromDeclaration(_)
            | Statement::TSExportAssignment(_)
            | Statement::TSNamespaceExportDeclaration(_)
            | Statement::ExpressionStatement(_)
            | Statement::EmptyStatement(_)
            | Statement::DebuggerStatement(_) => {}
        }
    }
}
