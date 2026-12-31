use super::*;
use crate::check::SourceOffset;
use anyhow::Context as _;
mod async_root;
use async_root::{AsyncRootFields, async_root_fields};

fn return_kind(k: check::ReturnKind) -> h::ReturnKind {
    match k {
        check::ReturnKind::Void => h::ReturnKind::Void,
        check::ReturnKind::Value(t) => h::ReturnKind::Value(t),
        check::ReturnKind::Async(None) => h::ReturnKind::Void,
        check::ReturnKind::Async(Some(t)) => h::ReturnKind::Value(t),
    }
}
/// One header per layout, declared by the layout itself.
fn layout_headers<'a>(
    shapes: &h::HashMap<h::ShapeId, Vec<h::ReadyField>>,
    constructors: impl IntoIterator<Item = (&'a h::ShapeId, &'a h::FunctionId)>,
    views: &h::HashMap<h::ViewId, h::View>,
    functions: &h::HashMap<h::FunctionId, h::Function>,
) -> h::HashMap<h::ShapeId, h::HeaderId> {
    shapes
        .keys()
        .chain(
            functions
                .values()
                .filter_map(|function| function.object_shape.as_ref()),
        )
        .chain(constructors.into_iter().map(|(shape, _)| shape))
        .chain(views.values().flat_map(|view| view.implementations.keys()))
        .map(|shape| (*shape, h::HeaderId::of(*shape)))
        .collect()
}
/// The name a class has in its own file, which names its `.tasm` and is what the linker's own
/// name for it stands for: the part of its type id prefix between `#` and `(`.
fn written_class_name(generated: &str, b: &Builder<'_>) -> Result<(String, String)> {
    let Some((_, prefix)) = b
        .type_id_prefixes
        .iter()
        .find(|(class, _)| class.as_str() == generated)
    else {
        typeudon_hir::bail_unsupported!(
            "{generated} is declared in a project without a package name, so a @SubBehaviour field cannot name its program"
        );
    };
    typeudon_hir::ensure_supported!(
        prefix.kind != crate::TypeIdKind::HandWritten,
        "{generated} is a hand-written UdonSharp behaviour, which is not a @SubBehaviour: no program of this project is built for it"
    );
    Ok((prefix.name.clone(), prefix.text()))
}
/// The class or interface of the behaviour a value of `ty`, or each element of it, refers to.
fn behaviour_of(ty: h::ValueType) -> Option<&'static str> {
    match ty.payload {
        Some(
            h::PayloadKind::Native(h::NativeKind::External(external))
            | h::PayloadKind::ExternalArray(h::InspectorElement::Class(external), _),
        ) => external.0.behaviour,
        _ => None,
    }
}
fn own_field(f: &catalog::Field<'_, '_>, b: &mut Builder<'_>) -> Result<h::Field> {
    let sub_behaviour = f
        .sub_behaviour
        .as_deref()
        .map(|generated| {
            typeudon_hir::ensure_supported!(
                !b.root_classes.contains(&generated.to_owned()),
                "a @SubBehaviour field must hold a sub-behaviour: a class that extends TypeUdonBehaviour without @UdonBehaviour; {generated} carries @UdonBehaviour, which makes it a root"
            );
            let (class, type_id_prefix) = written_class_name(generated, b)?;
            // A field built with arguments holds the program derived for them. Sites of other
            // classes that read the same field and class are in the table too, so two programs
            // for one key mean the table cannot say which site this field is.
            let slot = f.serialized_name.as_deref().unwrap_or_default();
            // The helper rewrite projects constructor arguments onto the exact exported
            // slot. The slot itself is not a reversible encoding of a field path.
            let mut programs: Vec<_> = b.sub_programs
                .iter()
                .filter(|(field, built, _)| *built == class && field == slot)
                .map(|(_, _, program)| program.as_str())
                .collect();
            programs.sort_unstable();
            programs.dedup();
            typeudon_hir::ensure_supported!(
                programs.len() <= 1,
                "the @SubBehaviour field {} is built with different arguments in classes of one project; give the fields different names",
                f.serialized_name.as_deref().unwrap_or_default()
            );
            Ok::<_, anyhow::Error>(h::ChildProgram {
                name: programs.first().map_or(class, |program| (*program).to_owned()),
                type_id_prefix,
            })
        })
        .transpose()?;
    // The whole type id prefix, not the written name: two classes of one name in different modules
    // are different types, and the importer compares the owner's own type id with it.
    let owner = f
        .owner
        .as_deref()
        .map(|generated| {
            b.type_id_prefixes
                .iter()
                .find(|(class, _)| class.as_str() == generated)
                .map(|(_, prefix)| prefix)
                .ok_or_else(|| {
                    typeudon_hir::Unsupported::reject(format!(
                        "{generated} is declared in a project without a package name, so an @Owner field cannot name its type"
                    ))
                })
                .and_then(|prefix| {
                    typeudon_hir::ensure_supported!(
                        prefix.kind != crate::TypeIdKind::HandWritten,
                        "an @Owner field must be typed as a project behaviour class, not the hand-written UdonSharp behaviour {generated}"
                    );
                    // An interface's prefix starts with `&`; the importer matches a class or an ancestor class only.
                    typeudon_hir::ensure_supported!(
                        prefix.kind != crate::TypeIdKind::Interface,
                        "an @Owner field must be typed as a behaviour class, not the interface {generated}"
                    );
                    Ok(prefix.text())
                })
        })
        .transpose()?;
    let references = f
        .serialized_name
        .as_ref()
        .and_then(|_| behaviour_of(f.ty))
        .and_then(|generated| {
            b.type_id_prefixes
                .iter()
                .find(|(class, _)| class.as_str() == generated)
        })
        // A hand-written behaviour exports no type id for the importer to compare.
        .filter(|(_, prefix)| prefix.kind != crate::TypeIdKind::HandWritten)
        .map_or_else(Vec::new, |(_, prefix)| {
            std::iter::once(prefix.text())
                .chain(prefix.bases.iter().cloned())
                .collect()
        });
    Ok(h::Field {
        identity: h::FieldId(f.identity),
        serialized_name: f.serialized_name.clone(),
        sub_behaviour,
        owner,
        references,
        string_choices: f.string_choices.clone(),
        sync_mode: if f.synced_array_kind().is_some() {
            None
        } else {
            f.sync_mode
        },
        ty: f.ty,
        mutable: f.mutable,
        initializer: match &f.initializer {
            catalog::FieldInitializer::Runtime(expression, ty) => h::FieldInitializer::Runtime(
                Box::new(field_value(b, expression, *ty, FieldHome::Behaviour)?),
            ),
            catalog::FieldInitializer::ScalarLiteral(k, v) => {
                h::FieldInitializer::ScalarLiteral(*k, v.clone())
            }
            catalog::FieldInitializer::LoneSurrogateString(units) => {
                h::FieldInitializer::LoneSurrogateString(units.clone())
            }
            catalog::FieldInitializer::Null => h::FieldInitializer::Null,
            catalog::FieldInitializer::Undefined => h::FieldInitializer::Undefined,
        },
    })
}
fn own_ready_scalar(f: &catalog::Field<'_, '_>) -> Result<h::ReadyScalar> {
    let catalog::FieldInitializer::ScalarLiteral(kind, literal) = &f.initializer else {
        typeudon_hir::bail_unsupported!(
            "ready object fields require plain primitive literal initializers"
        );
    };
    typeudon_hir::ensure_supported!(
        f.serialized_name.is_none() && f.sync_mode.is_none(),
        "ready object fields cannot be serialized or synced"
    );
    Ok(h::ReadyScalar {
        identity: h::FieldId(f.identity),
        ty: f.ty,
        kind: *kind,
        literal: literal.clone(),
        mutable: f.mutable,
    })
}
fn own_object(
    f: &catalog::PersistentObject<'_, '_>,
    b: &mut Builder<'_>,
) -> Result<h::PersistentObject> {
    let initializer = f.initializer.map(|e| b.expr(e)).transpose()?;
    Ok(h::PersistentObject {
        identity: h::FieldId(f.identity),
        shape: f.shape,
        initializer,
        child_slots: b
            .checked
            .sub_behaviour_slots
            .get(&SourceOffset(f.identity))
            .into_iter()
            .flatten()
            .map(|slot| h::FieldId(slot.0))
            .collect(),
    })
}
pub(super) enum GlobalDeclaration<'b, 'a> {
    Variables(&'b VariableDeclaration<'a>),
    Static(&'b PropertyDefinition<'a>),
    /// Statements that are no declarations, with nothing declared between them.
    Statements(&'b [Statement<'a>]),
}

#[derive(Clone, Copy)]
pub(super) struct ClassCatalog<'a, 'src> {
    pub methods: &'a HashMap<h::FunctionId, catalog::Callable<'src, 'src>>,
    pub ordinary_declarations: &'a HashMap<h::FunctionId, OrdinaryDeclaration<'src>>,
    pub normalized: &'a Normalization<'src>,
    pub fields: &'a [catalog::Field<'src, 'src>],
    pub modules: &'a [GlobalDeclaration<'src, 'src>],
    pub objects: &'a catalog::ObjectProgram<'src, 'src>,
    /// The static members of the classes of a kept hierarchy, by class.
    pub statics: &'a [(h::ShapeId, Vec<StaticSlot>)],
    /// Folded compile-time arguments of RegExp constructor calls, by expression start.
    pub regexp_constants: &'a HashMap<
        typeudon_frontend_registration::site::Site<typeudon_frontend_registration::site::CallExpr>,
        typeudon_frontend_registration::check::ConstantPattern,
    >,
    pub regexp_constructor_strings: &'a HashMap<u32, (String, String)>,
}
/// What a static member of a class is stored in or run as.
pub(super) enum StaticSlot {
    Field(String, SourceOffset),
    Method(h::MemberName, h::FunctionId),
    Accessor(h::MemberName, h::FunctionId),
}
#[derive(Clone)]
pub(super) struct EntryPoints<'a> {
    pub start: Option<u32>,
    pub events: &'a [(h::Event, u32)],
    pub exports: &'a [catalog::ExportedMethod],
    pub unexported: Vec<h::UnexportedMethod>,
    pub interface_identities: HashSet<String>,
    pub callable_by_name: HashMap<String, u32>,
    pub construct: Vec<(u32, bool)>,
    pub below_body: Vec<h::FieldId>,
    pub construct_assigned: Vec<(h::FieldId, String)>,
    pub asserted: Vec<(h::FieldId, h::Origin, String)>,
    pub overrides: HashMap<h::FunctionId, h::FunctionId>,
    pub field_aliases: HashMap<h::FieldId, h::FieldId>,
    pub undefined_halves: HashSet<h::FunctionId>,
    pub number_text: Option<h::FunctionId>,
    pub number_integer_text: Option<h::FunctionId>,
    pub number_fixed: Option<h::FunctionId>,
    pub number_exponential: Option<h::FunctionId>,
    pub number_parse_int: Option<h::FunctionId>,
    pub number_radix: Option<h::FunctionId>,
    pub bigint_radix: Option<h::FunctionId>,
    pub number_precision: Option<h::FunctionId>,
    pub bigint_helpers: Option<h::BigIntHelpers>,
    pub string_chars: Option<h::FunctionId>,
    pub number_parse: Option<h::FunctionId>,
    pub number_from_string: Option<h::FunctionId>,
    pub string_pad: Option<h::FunctionId>,
    pub string_replace: Option<h::FunctionId>,
    pub object_is_number: Option<h::FunctionId>,
    pub relative_position: Option<h::FunctionId>,
    pub string_replace_all: Option<h::FunctionId>,
    pub string_code_point: Option<h::FunctionId>,
    pub string_char_codes: Option<h::FunctionId>,
    pub math_composed: Vec<(h::MathIntrinsic, h::FunctionId)>,
    pub json: super::JsonHelpers,
    pub array_at: HashMap<&'static str, h::FunctionId>,
    pub array_flat: super::ArrayAtHelpers,
    pub regexp_test: Option<h::FunctionId>,
    pub regexp_matchers: HashMap<String, h::FunctionId>,
    pub regexp_test_groups: Option<h::FunctionId>,
    pub regexp_at_start: Option<h::FunctionId>,
    pub regexp_match: Option<h::FunctionId>,
    pub regexp_match_groups: Option<h::FunctionId>,
    pub regexp_match_at_start: Option<h::FunctionId>,
    pub regexp_held: Option<h::FunctionId>,
    pub regexp_match_first: Option<h::FunctionId>,
    pub regexp_match_first_optional: Option<h::FunctionId>,
    pub regexp_match_all: Option<h::FunctionId>,
    pub regexp_match_all_optional: Option<h::FunctionId>,
    pub regexp_match_all_starts: Option<h::FunctionId>,
    pub regexp_find_all: Option<h::FunctionId>,
    pub regexp_search: Option<h::FunctionId>,
    pub regexp_search_groups: Option<h::FunctionId>,
    pub regexp_replace: Option<h::FunctionId>,
    pub regexp_replace_groups: Option<h::FunctionId>,
    pub regexp_replace_at_start: Option<h::FunctionId>,
    pub regexp_split: Option<h::FunctionId>,
    pub regexp_split_groups: Option<h::FunctionId>,
    pub regexp_split_optional: Option<h::FunctionId>,
    pub regexp_value_shape: Option<h::ShapeId>,
    pub regexp_value_constructor: Option<h::FunctionId>,
    pub regexp_value_test: Option<h::FunctionId>,
    pub regexp_value_exec: Option<h::FunctionId>,
    pub regexp_value_exec_index: Option<h::FunctionId>,
    pub regexp_value_methods: HashMap<
        typeudon_frontend_registration::check::regexp_patterns::RegExpValueMember,
        h::FunctionId,
    >,
    pub regexp_value_setters: HashMap<
        typeudon_frontend_registration::check::regexp_patterns::RegExpValueMember,
        h::FunctionId,
    >,
    pub regexp_value_replace: Option<h::FunctionId>,
    pub regexp_value_replace_fn: Option<h::FunctionId>,
    pub regexp_value_replace_all_fn: Option<h::FunctionId>,
    pub regexp_value_replace_all: Option<h::FunctionId>,
    pub regexp_value_split: Option<h::FunctionId>,
    pub regexp_value_match: Option<h::FunctionId>,
    pub regexp_value_match_global: Option<h::FunctionId>,
    pub regexp_value_match_all: Option<h::FunctionId>,
    pub regexp_value_search: Option<h::FunctionId>,
}
/// The behaviour class being compiled.
#[derive(Clone, Copy)]
pub(super) struct OwnClass<'a> {
    pub name: &'a str,
    pub shape: h::ShapeId,
    pub sync_mode: Option<h::BehaviourSyncMode>,
    pub sub_behaviour: bool,
}

/// What the lowering leaves for the stage after it: the facts a refusal or a pruning needs and
/// that only the builder knows.
pub struct Pending {
    /// Only programs with an authenticated adoption receipt need its pre-lift cell analysis.
    pub adopted_empty_fulfillment: bool,
    /// Authenticated selected rejection bindings, kept through actual HIR copies.
    pub deferred_reason_claims: HashMap<h::BindingId, h::ValueType>,
    pub construct: Vec<(u32, bool)>,
    /// Authenticated receiver initialization statements, remapped by the shared copy owner and consumed before optimization.
    pub receiver_initializers: HashMap<h::FunctionId, h::ReceiverInitializations>,
    /// Implicit constructors whose field defaults must complete before publication.
    pub ordinary_constructors: HashSet<h::ShapeId>,
    /// Canonical catalog identities that start from their own declaration.
    pub declaration_initialized: HashSet<h::FieldId>,
    pub early_owner_fields: HashMap<h::FieldId, check::EarlyOwnerField>,
    pub below_body: Vec<h::FieldId>,
    pub construct_assigned: Vec<(h::FieldId, String)>,
    pub asserted: Vec<(h::FieldId, h::Origin, String)>,
    pub result_tree_candidates: HashSet<h::FunctionId>,
    /// The exports lowered as copies, whose use of what they receive is judged after lowering.
    pub copy_candidates: Vec<CopyCandidate>,
    pub export_wrappers: HashSet<h::FunctionId>,
    pub export_roots: HashSet<h::FunctionId>,
    pub never_parameters: HashSet<h::FunctionId>,
    pub unreferenced_methods: HashSet<h::FunctionId>,
    pub assumed_ends: HashSet<h::StmtId>,
    pub never_bindings: HashSet<h::BindingId>,
    pub nonreturning_calls: HashSet<h::FunctionId>,
    pub list_callback_loops: Vec<(h::StmtId, h::BindingId)>,
    /// The `sort` loops whose comparison calls something, which must only compute an order; named
    /// as `list_callback_loops` are.
    pub sort_loops: Vec<(h::StmtId, h::BindingId)>,
    /// One inlined comparison of each `sort`, whose order must be proved consistent: the block
    /// and the local of its value, named as `list_callback_loops` are.
    pub sort_comparisons: Vec<(h::StmtId, h::BindingId)>,
    /// The dispatches of function values, whose end of a signature with no function is never run.
    pub function_dispatches: HashSet<h::FunctionId>,
    /// Calls to these declarations pack a rest array before HIR inheritance retargets them.
    pub rest_parameters: HashSet<h::FunctionId>,
    pub next_stmt: u32,
    pub next_expr: u32,
}

impl Pending {
    /// Carry the identities the lowering recorded through the copies of the preparation passes.
    /// A function, statement or variable that a copy replaces is kept when the original remains,
    /// and followed to every copy that survives; removed originals are dropped.
    pub fn remap_copies(
        &mut self,
        program: &h::Program,
        copies: &typeudon_hir_passes::split_entries::Copies,
    ) -> Result<()> {
        // A specialized copy has a different set of entrances from the source declaration.
        self.unreferenced_methods.retain(|id| {
            program.functions.contains_key(id) && copies.function_copies(*id).next().is_none()
        });
        let initializers = std::mem::take(&mut self.receiver_initializers);
        for (function, receipt) in initializers {
            if program.functions.contains_key(&function) {
                typeudon_hir::ensure_supported!(
                    self.receiver_initializers
                        .insert(function, receipt.clone())
                        .is_none(),
                    "a constructor requires a unique checked receiver proof"
                );
            }
            for copy in copies.function_copies(function) {
                if !program.functions.contains_key(&copy) {
                    continue;
                }
                let receiver = copies
                    .function_binding_copy(function, copy, receipt.receiver)
                    .ok_or_else(|| {
                        typeudon_hir::Unsupported::reject(
                            "a copied constructor requires its exact receiver binding",
                        )
                    })?;
                let mut copied = HashMap::default();
                for (&site, &operation) in &receipt.statements {
                    let statement = copies
                        .function_statement_copy(function, copy, site)
                        .ok_or_else(|| {
                            typeudon_hir::Unsupported::reject(
                                "a copied constructor requires every checked super identity",
                            )
                        })?;
                    typeudon_hir::ensure_supported!(
                        copied.insert(statement, operation).is_none(),
                        "a copied constructor requires distinct checked super identities"
                    );
                }
                typeudon_hir::ensure_supported!(
                    self.receiver_initializers
                        .insert(
                            copy,
                            h::ReceiverInitializations {
                                receiver,
                                pending_fields: receipt.pending_fields.clone(),
                                statements: copied
                            }
                        )
                        .is_none(),
                    "a copied constructor requires a unique checked receiver proof"
                );
            }
        }
        let mut present = Present::default();
        present.program(program);
        let reason_claims = std::mem::take(&mut self.deferred_reason_claims);
        for (binding, ty) in reason_claims {
            let copies: Vec<_> = copies.binding_copies(binding).collect();
            typeudon_hir::ensure_supported!(
                copies.iter().all(|id| present.bindings.contains(id)),
                "a deferred rejection reason claim lost an actual copied binding"
            );
            let copies: Vec<_> = std::iter::once(binding)
                .filter(|id| present.bindings.contains(id))
                .chain(copies)
                .collect();
            typeudon_hir::ensure_supported!(
                !copies.is_empty(),
                "a deferred rejection reason claim lost its actual lowered binding"
            );
            for binding in copies {
                typeudon_hir::ensure_supported!(
                    self.deferred_reason_claims.insert(binding, ty).is_none(),
                    "two deferred rejection reason claims acquired the same lowered binding"
                );
            }
        }
        let construct = std::mem::take(&mut self.construct);
        self.construct = construct
            .into_iter()
            .flat_map(|(id, extended)| {
                let function = h::FunctionId(id);
                let mut remapped = Vec::new();
                if program.functions.contains_key(&function) {
                    remapped.push((id, extended));
                }
                for copy in copies.function_copies(function) {
                    if program.functions.contains_key(&copy) {
                        remapped.push((copy.0, extended));
                    }
                }
                remapped
            })
            .collect();
        for set in [
            &mut self.result_tree_candidates,
            &mut self.export_wrappers,
            &mut self.export_roots,
            &mut self.never_parameters,
            &mut self.nonreturning_calls,
            &mut self.function_dispatches,
            &mut self.rest_parameters,
        ] {
            remap_function_set(set, program, copies);
        }
        // A copy of a method is judged as the method it was made from.
        self.copy_candidates = std::mem::take(&mut self.copy_candidates)
            .into_iter()
            .flat_map(|(method, function, positions)| {
                std::iter::once(function)
                    .chain(copies.function_copies(function))
                    .filter(|function| program.functions.contains_key(function))
                    .map(move |function| (method, function, positions.clone()))
            })
            .collect();
        let assumed_ends = std::mem::take(&mut self.assumed_ends);
        self.assumed_ends = assumed_ends
            .into_iter()
            .flat_map(|id| {
                let mut remapped = Vec::new();
                if present.statements.contains(&id) {
                    remapped.push(id);
                }
                for copy in copies.statement_copies(id) {
                    if present.statements.contains(&copy) {
                        remapped.push(copy);
                    }
                }
                remapped
            })
            .collect();
        let never_bindings = std::mem::take(&mut self.never_bindings);
        self.never_bindings = never_bindings
            .into_iter()
            .flat_map(|id| {
                let mut remapped = Vec::new();
                if present.bindings.contains(&id) {
                    remapped.push(id);
                }
                for copy in copies.binding_copies(id) {
                    if present.bindings.contains(&copy) {
                        remapped.push(copy);
                    }
                }
                remapped
            })
            .collect();
        for loops in [
            &mut self.list_callback_loops,
            &mut self.sort_loops,
            &mut self.sort_comparisons,
        ] {
            remap_loops(loops, &present, copies);
        }
        Ok(())
    }

    /// Give the identities the stage creates room beyond every statement and expression the
    /// prepared program names.
    pub fn advance_ids(&mut self, program: &h::Program) -> Result<()> {
        let mut free = typeudon_hir_passes::split_entries::Next::after(program);
        self.next_stmt = self.next_stmt.max(free.statement_id()?.0);
        self.next_expr = self.next_expr.max(free.expression()?.0);
        Ok(())
    }
}

/// Carry loops, each named by its statement and a variable it declares, through the copies.
fn remap_loops(
    loops: &mut Vec<(h::StmtId, h::BindingId)>,
    present: &Present,
    copies: &typeudon_hir_passes::split_entries::Copies,
) {
    let old = std::mem::take(loops);
    *loops = old
        .into_iter()
        .flat_map(|(statement, binding)| {
            let mut remapped = Vec::new();
            if present.statements.contains(&statement) && present.bindings.contains(&binding) {
                remapped.push((statement, binding));
            }
            for (statement, binding) in copies.pair_copies(statement, binding) {
                if present.statements.contains(&statement) && present.bindings.contains(&binding) {
                    remapped.push((statement, binding));
                }
            }
            remapped
        })
        .collect();
}

fn remap_function_set(
    set: &mut HashSet<h::FunctionId>,
    program: &h::Program,
    copies: &typeudon_hir_passes::split_entries::Copies,
) {
    let old = std::mem::take(set);
    for id in old {
        if program.functions.contains_key(&id) {
            set.insert(id);
        }
        for copy in copies.function_copies(id) {
            if program.functions.contains_key(&copy) {
                set.insert(copy);
            }
        }
    }
}

#[derive(Default)]
struct Present {
    statements: HashSet<h::StmtId>,
    bindings: HashSet<h::BindingId>,
}

impl Present {
    fn program(&mut self, program: &h::Program) {
        for declaration in &program.modules {
            self.bindings.insert(declaration.binding.id);
        }
        for function in program.functions.values() {
            for parameter in &function.parameters {
                self.bindings.insert(parameter.binding);
            }
            for binding in &function.default_locals {
                self.bindings.insert(binding.id);
            }
            for binding in &function.body.bindings {
                self.bindings.insert(binding.id);
            }
        }
        h::visit::program(self, program);
    }
}

impl h::visit::Visit for Present {
    fn expr(&mut self, expr: &h::Expr) {
        if let h::ExprKind::PromiseThen {
            fulfilled,
            rejected,
            ..
        } = &expr.kind
        {
            for handler in fulfilled.iter().chain(rejected) {
                for parameter in &handler.parameters {
                    self.bindings.insert(parameter.id);
                }
                self.bindings.extend(handler.captures.iter().copied());
                if let h::PromiseHandlerBody::Block(block) = &handler.body {
                    for binding in &block.bindings {
                        self.bindings.insert(binding.id);
                    }
                }
            }
        }
        h::visit::walk_expr(self, expr);
    }
    fn stmt(&mut self, stmt: &h::Stmt) {
        self.statements.insert(stmt.id);
        match &stmt.kind {
            h::StmtKind::Block(block) => {
                for binding in &block.bindings {
                    self.bindings.insert(binding.id);
                }
            }
            h::StmtKind::Try {
                body,
                catch,
                finalizer,
                ..
            } => {
                for block in std::iter::once(body).chain(catch).chain(finalizer) {
                    for binding in &block.bindings {
                        self.bindings.insert(binding.id);
                    }
                }
            }
            h::StmtKind::Declare(declarations)
            | h::StmtKind::For {
                init: Some(h::ForInit::Declarations(declarations)),
                ..
            } => {
                for declaration in declarations {
                    self.bindings.insert(declaration.binding.id);
                }
            }
            h::StmtKind::ForOf { binding, .. } => {
                self.bindings.insert(binding.id);
            }
            _ => {}
        }
        h::visit::walk_stmt(self, stmt);
    }
}

/// A method as exported, the function that runs it, and the positions of the parameters that
/// cross as records or arrays.
pub type CopyCandidate = (h::FunctionId, h::FunctionId, Vec<usize>);

/// The exports the lowering has to plan again.
#[derive(Default)]
pub struct Verdict {
    /// The methods whose returned tree cannot be copied: they are not exported.
    pub rejected: Vec<h::FunctionId>,
    /// The methods that keep or change what they receive: they are exported as its owner.
    pub kept: Vec<h::FunctionId>,
}

/// The stage after lowering: refusals and pruning on the lowered program, which need the analyses
/// that sit above the frontend, and the verdicts on exports the lowering left open.
pub trait PostLowering {
    /// Prepare the lowered program before the stage's analyses: the HIR passes whose copies and
    /// materialised bodies must be in the program they see. `pending` follows those copies.
    fn prepare(&self, _program: &mut h::Program, _pending: &mut Pending) -> Result<()> {
        Ok(())
    }
    fn constructor_values(&self, program: &h::Program) -> Box<dyn Fn(&h::Expr) -> bool>;

    /// Prove the deferred receiver-specific record key orders and presences on the prepared
    /// program whose helper placeholders are still present.
    fn resolve_record_orders(
        &self,
        _program: &h::Program,
        _requests: &[h::RecordOrderRequest],
    ) -> Result<Vec<h::RecordOrderResult>> {
        typeudon_hir::bail_unsupported!(
            "deferred record key observations require the shared receiver-specific order proof"
        );
    }
    fn finish(&self, program: &mut h::Program, pending: Pending) -> Result<Verdict>;
}

pub(super) fn lower_owned(
    catalog: ClassCatalog<'_, '_>,
    checked: &check::CheckedSource,
    entries: EntryPoints<'_>,
    options: &CompileOptions<'_>,
    generated: &crate::tsnormalize::Bindings,
    class: OwnClass<'_>,
    stage: &dyn PostLowering,
) -> Result<h::Program> {
    let mut refused = HashSet::default();
    let mut owned = HashSet::default();
    loop {
        let (program, verdict) = assemble(
            catalog,
            checked,
            entries.clone(),
            options,
            generated,
            class,
            &refused,
            &owned,
            stage,
        )?;
        if verdict.rejected.is_empty() && verdict.kept.is_empty() {
            return Ok(program);
        }
        // Rebuild the export fields, entry wrappers, diagnostics and ABI from the same
        // verdicts rather than editing the serialized type id after the fact.
        refused.extend(verdict.rejected);
        owned.extend(verdict.kept);
    }
}

/// What the export proofs decided, which the exported layout records.
struct ExportProofs<'a> {
    owners: &'a HashSet<u32>,
    transfers: &'a ExportTransfers,
    refused_interfaces: Vec<String>,
    omitted_methods: &'a [h::UnexportedMethod],
}

pub(super) fn interface_prefix(identity: &str) -> String {
    format!("&{identity}(")
}

/// Only a published type id can authenticate a versioned reference or
/// carry a caller's entry-presence obligation. Anonymous events keep
/// the value layout, including its existing ownership checks.
fn published_identity<'a>(options: &CompileOptions<'a>) -> Option<&'a str> {
    options
        .identity
        .filter(|_| options.all_events && options.method_name.is_none())
}

fn export_layout(
    options: &CompileOptions<'_>,
    facts: &check::ObjectFacts,
    ty: h::ValueType,
) -> Option<record_arguments::Layout> {
    if published_identity(options).is_some() {
        record_arguments::layout(facts, ty)
    } else {
        record_arguments::value_layout(facts, ty)
    }
}

/// The id the callee's export layout is checked against, and the field holding it
/// (only when the program exports every event).
fn behaviour_export_abi(
    checked: &check::CheckedSource,
    options: &CompileOptions<'_>,
    class_name: &str,
    functions: &HashMap<h::FunctionId, h::Function>,
    exports: &[catalog::ExportedMethod],
    proofs: ExportProofs<'_>,
    event_fields: &mut Vec<h::Field>,
) -> Result<Option<h::BehaviourExportAbi>> {
    let ExportProofs {
        owners,
        transfers,
        refused_interfaces,
        omitted_methods,
    } = proofs;
    // A program built to run one method exports no other, so its id would vouch for a layout it
    // lacks: a caller's `SendCustomEvent` would name a missing label, an outcome no record covers.
    // Without the id the caller's check fails instead.
    let mut behaviour_export_abi = None;
    if let Some(prefix) = published_identity(options) {
        // The final generated export names, so a caller built from another revision of the
        // exported layout fails the check instead of writing variables the callee does not have.
        let describe = |export: &catalog::ExportedMethod| {
            let function = &functions[&h::FunctionId(export.method)];
            let parameters = export.parameters.as_deref().unwrap_or_default();
            let kinds = export.wire_types.iter().map(|ty| {
                record_arguments::parameter_kind(
                    &checked.object_facts,
                    *ty,
                    owners.contains(&export.method),
                )
            });
            let result = match (&export.result, function.return_kind) {
                (Some(name), h::ReturnKind::Value(ty)) => Some((
                    name.as_str(),
                    record_arguments::result_kind_name(&checked.object_facts, ty),
                )),
                _ => None,
            };
            let transport = export.typed_alias();
            let part = abi::fragment(
                transport.as_deref().unwrap_or(&export.label),
                parameters.iter().map(String::as_str).zip(kinds),
                result,
            );
            part[1..part.len() - 1].to_owned()
        };
        let described: Vec<_> = exports
            .iter()
            .filter(|export| !export.async_root)
            .map(|export| (export, describe(export)))
            .collect();
        let layout = described
            .iter()
            .filter(|(export, _)| export.interface.is_none())
            .fold(String::from(";"), |listed, (_, part)| listed + part + ";");
        // One segment per interface the class exports: its identity and the names its
        // wrappers have, which the exports hold in the interface's own member order.
        let mut segments = String::new();
        let mut interfaces: Vec<&String> = exports
            .iter()
            .filter_map(|export| export.interface.as_ref())
            .collect();
        interfaces.dedup();
        // Why an interface whose every member was left out is still advertised: the batch check
        // rejects a wired call to a missing member only of a target that claims the interface.
        for interface in &refused_interfaces {
            if !interfaces.contains(&interface) {
                interfaces.push(interface);
            }
        }
        for interface in &interfaces {
            let layout = described
                .iter()
                .filter(|(export, _)| export.interface.as_ref() == Some(*interface))
                .fold(String::from(";"), |listed, (_, part)| listed + part + ";");
            segments += &format!("&{interface}({layout})");
        }
        let ancestors = options
            .ancestor_prefixes
            .iter()
            .find(|(class, _)| class == class_name)
            .map(|(_, prefixes)| prefixes.clone())
            .unwrap_or_default();
        let own_prefix = format!("{prefix}#{class_name}(");
        behaviour_export_abi = Some(h::BehaviourExportAbi {
            foreign_inputs: transfers.foreign_inputs.clone(),
            own_prefix: own_prefix.clone(),
            ancestors: ancestors.clone(),
            interfaces: interfaces
                .iter()
                .map(|interface| interface_prefix(interface))
                .collect(),
            declared_interfaces: options
                .interface_exports
                .iter()
                .find(|(class, _)| class == class_name)
                .into_iter()
                .flat_map(|(_, interfaces)| interfaces)
                .map(|interface| interface_prefix(&interface.identity))
                .collect(),
            methods: described
                .into_iter()
                .map(|(export, signature)| h::BehaviourMethodAbi {
                    owner_inputs: transfers
                        .owner_inputs
                        .get(&export.label)
                        .cloned()
                        .unwrap_or_default(),
                    owner_reference: export.owner_reference.clone(),
                    handle_inputs: transfers
                        .handle_inputs
                        .get(&export.label)
                        .cloned()
                        .unwrap_or_default(),
                    nominal: export.nominal_binding(),
                    label: export.label.clone(),
                    signature: format!(";{signature};"),
                    requires_ownership: owners.contains(&export.method),
                    received_arrays: transfers
                        .received
                        .get(&export.label)
                        .cloned()
                        .unwrap_or_default(),
                    scalar_array_result: transfers.results.get(&export.label).cloned(),
                    result_presence: false,
                    foreign_element_writes: abi::foreign_element_writes(
                        &checked.object_facts,
                        export.wire_types.iter().copied(),
                    ),
                })
                .collect(),
            omitted_methods: omitted_methods.to_vec(),
        });
        event_fields.push(h::Field {
            identity: h::FieldId(u32::MAX - u32::try_from(event_fields.len())?),
            serialized_name: Some(TYPE_ID_SYMBOL.to_owned()),
            sub_behaviour: None,
            owner: None,
            references: Vec::new(),
            string_choices: None,
            sync_mode: None,
            ty: h::ValueType::plain(h::ScalarKind::String),
            initializer: h::FieldInitializer::ScalarLiteral(
                h::ScalarKind::String,
                format!(
                    "{own_prefix}{layout}){}{segments}",
                    // A caller that holds a base class finds this behaviour by the base's prefix.
                    ancestors
                        .iter()
                        .map(|prefix| format!("|{prefix}"))
                        .collect::<String>()
                ),
            ),
            mutable: false,
        });
    }
    // A component containing only typed async exports is not a host entry point.
    // Give it an inert selection entry for the compiler/loader protocol.
    Ok(behaviour_export_abi)
}

const PEER_IDLE: &str = "__typeudon_async_peer_idle";

/// Adds the inert selection entry for a component whose only exports are typed async ones.
fn add_peer_idle_entry(
    exports: &[catalog::ExportedMethod],
    functions: &mut HashMap<h::FunctionId, h::Function>,
    entries: &mut Vec<h::Entry>,
) -> Result<Option<h::FunctionId>> {
    let mut added = None;
    if exports.iter().any(|export| export.async_peer)
        && !entries.iter().any(|entry| match &entry.label {
            h::EntryLabel::Event(_) => true,
            label => exports
                .iter()
                .any(|e| e.selectable() && e.label == label.name()),
        })
    {
        let id = (0..=u32::MAX)
            .rev()
            .map(h::FunctionId)
            .find(|id| !functions.contains_key(id))
            .context("no synthetic function identity remains")?;
        functions.insert(
            id,
            h::Function {
                id,
                is_async: false,
                kind: h::CallableKind::InstanceMethod,
                parameters: Vec::new(),
                return_kind: h::ReturnKind::Void,
                body: h::Block {
                    bindings: Vec::new(),
                    statements: Vec::new(),
                },
                object_shape: None,
                object_fields: None,
                default_locals: Vec::new(),
                never: false,
            },
        );
        added = Some(id);
        entries.insert(
            0,
            h::Entry {
                method: id,
                // Why not a transport label: the loader raises it, not a compiled caller.
                label: h::EntryLabel::Exported(PEER_IDLE.into()),
            },
        );
    }
    // The selection protocol invokes the entry with no arguments, so it is never a method that
    // takes parameters or returns a value.
    Ok(added)
}

/// Lowers every method of the class, in function-id order, each in its own lexical scope.
fn lower_methods<'a>(
    b: &mut Builder<'a>,
    checked: &'a check::CheckedSource,
    methods: &HashMap<h::FunctionId, catalog::Callable<'_, '_>>,
    objects: &catalog::ObjectProgram<'_, '_>,
    construct: &[(u32, bool)],
) -> Result<HashMap<h::FunctionId, h::Function>> {
    let mut functions = HashMap::default();
    let mut super_counts = HashMap::default();
    for site in checked.project_calls.error_super_owners.keys() {
        if let Some(owner) = checked.project_calls.error_super_owner(*site) {
            *super_counts
                .entry(SourceOffset(owner.oxc_offset()))
                .or_insert(0_usize) += 1;
        }
    }
    let mut ids: Vec<_> = methods.keys().copied().collect();
    ids.sort_unstable();
    for id in ids {
        let m = &methods[&id];
        b.scopes.truncate(1);
        b.scopes.push(HashMap::default());
        b.constructing = m.kind == h::CallableKind::Constructor;
        b.current_shape = m.object_shape.or_else(|| {
            objects
                .constructors
                .iter()
                .find_map(|(s, c)| (*c == id).then_some(*s))
        });
        // Field initializers have their own lexical scope, before constructor parameters. No
        // statement holds their temporaries, as none holds those of a parameter default.
        let object_fields = m
            .object_fields
            .as_ref()
            .map(|fs| {
                fs.iter()
                    .map(|f| {
                        Ok(h::ObjectField {
                            identity: h::FieldId(f.identity),
                            ty: f.ty,
                            initializer: f
                                .initializer
                                .map(|e| field_value(b, e, f.ty, FieldHome::Object))
                                .transpose()?,
                            assigned_later: f.assigned_later,
                        })
                    })
                    .collect::<Result<Vec<_>>>()
            })
            .transpose()?;
        let mut parameter_bindings = Vec::new();
        for (p, t) in m.parameters.iter().zip(&m.signature.parameters) {
            let binding = b.binding(p.name, t.ty, true);
            b.scopes
                .last_mut()
                .unwrap()
                .insert(p.name.into(), binding.clone());
            parameter_bindings.push(binding);
        }
        let captures = checked.capture_parameters.get(&id.0);
        for (position, binding) in parameter_bindings.iter().enumerate() {
            match captures.and_then(|captures| captures.get(position)) {
                Some(&created) => {
                    b.capture_parameters.insert(binding.id, created);
                    if let Some((address, expected)) =
                        b.generated.ordinary_capture_parameter(id, position)
                    {
                        // This is an expected value, not a fact inferred from a parameter type.
                        // HIR checks every authenticated direct argument before consuming it.
                        b.ordinary_constant_bindings
                            .insert(binding.id, (address, expected.clone()));
                    }
                }
                None => {
                    b.source_parameters.insert(binding.id);
                }
            }
        }
        let mut parameters = Vec::new();
        for ((p, t), binding) in m
            .parameters
            .iter()
            .zip(&m.signature.parameters)
            .zip(parameter_bindings)
        {
            let initialization = match p.initialization {
                catalog::ParameterInit::Required => h::ParameterInit::Required,
                catalog::ParameterInit::Optional => h::ParameterInit::Optional,
                catalog::ParameterInit::Default(e) => {
                    h::ParameterInit::Default(b.default_value(e)?)
                }
            };
            typeudon_hir::ensure_supported!(
                !p.rest || matches!(t.ty.payload, Some(h::PayloadKind::Array(_))),
                "a rest parameter is an array of a supported element kind"
            );
            parameters.push(h::Parameter {
                binding: binding.id,
                name: p.name.into(),
                ty: t.ty,
                initialization,
                stable_reference: t.stable_reference,
            });
        }
        for t in &m.padding {
            // A call written against the override leaves the parameter out.
            let ty = h::ValueType {
                undefined: true,
                ..t.ty
            };
            let binding = b.binding("", ty, true);
            parameters.push(h::Parameter {
                binding: binding.id,
                name: "".into(),
                ty,
                initialization: h::ParameterInit::Optional,
                stable_reference: t.stable_reference,
            });
        }
        b.body_return = return_kind(m.signature.return_kind);
        b.finalizing = 0;
        b.adoption = None;
        b.returned.clear();
        // A never parameter still receives an ECMAScript value if a caller reaches it.
        // Lower the actual body using its opaque storage contract, not a replacement throw.
        // The `super();` that opens a behaviour constructor has no object to build: the host made it.
        // So does the `super();` of a class whose base declares no constructor: nothing runs.
        let empty_super = m.body.statements.first().is_some_and(|statement| {
            matches!(statement, Statement::ExpressionStatement(call)
                if matches!(&call.expression, Expression::CallExpression(call)
                    if matches!(call.callee, Expression::Super(_))
                        && checked.project_calls.super_constructors
                            .get(&SourceOffset(call.span.start))
                            == Some(&None)))
        });
        let statements = if empty_super || construct.iter().any(|(construct, _)| *construct == id.0)
        {
            &m.body.statements[1..]
        } else {
            &m.body.statements[..]
        };
        let owner = SourceOffset(id.0);
        if let Some(pending_fields) = checked
            .project_calls
            .error_constructor_members
            .get(&typeudon_frontend_registration::site::InstancePosition::from_oxc(id.0))
        {
            let receiver = parameters.first().ok_or_else(|| {
                typeudon_hir::Unsupported::reject("an Error constructor lacks its checked receiver")
            })?;
            b.active_receiver_initializer = Some((owner, receiver.binding));
            b.receiver_reads.clear();
            b.receiver_operations.clear();
            typeudon_hir::ensure_supported!(
                b.receiver_initializers
                    .insert(
                        id,
                        h::ReceiverInitializations {
                            receiver: receiver.binding,
                            pending_fields: pending_fields.clone(),
                            statements: HashMap::default(),
                        },
                    )
                    .is_none(),
                "a constructor requires a unique checked receiver proof"
            );
        }
        let mut body = b.block(statements)?;
        if b.active_receiver_initializer.take().is_some() {
            typeudon_hir::ensure_supported!(
                b.receiver_initializers[&id].statements.len()
                    == super_counts.get(&owner).copied().unwrap_or(0)
                    && b.receiver_operations.is_empty(),
                "the checked super calls of a constructor require preserved lowering identities"
            );
            b.receiver_reads.clear();
        }
        // A checker-accepted nonnullable result may still fall through at runtime.
        // The marker is only emitted once the complete HIR independently proves it dead.
        if let check::ReturnKind::Value(kind) = m.signature.return_kind
            && !kind.accepts(h::ValueType::UNDEFINED)
            && !matches!(
                body.statements.last().map(|statement| &statement.kind),
                Some(h::StmtKind::Return(_) | h::StmtKind::Throw(_))
            )
        {
            let span = m.body.span;
            // Why a dispatch needs no runtime proof: only one of a signature that no function
            // has lacks a `return`, and no value of that signature exists to call it with.
            let end = if b.generated.dispatches.contains(&id) {
                b.unentered_end(span)
            } else {
                b.dead_path_end(span)
            };
            body.statements.push(end);
        }
        let default_locals = std::mem::take(&mut b.tag_receivers);
        let body = b.with_adoption_flag(body, m.body.span);
        functions.insert(
            id,
            h::Function {
                id,
                is_async: matches!(m.signature.return_kind, check::ReturnKind::Async(_)),
                kind: m.kind,
                parameters,
                return_kind: return_kind(m.signature.return_kind),
                body,
                object_shape: m.object_shape,
                object_fields,
                default_locals,
                never: m.signature.never,
            },
        );
    }
    Ok(functions)
}

fn rest_parameters<'a>(
    methods: &HashMap<h::FunctionId, catalog::Callable<'a, 'a>>,
    checked: &check::CheckedSource,
) -> HashMap<h::FunctionId, (usize, h::ArrayElementKind)> {
    methods
        .iter()
        .filter_map(|(id, m)| {
            let position = m.parameters.iter().position(|p| p.rest)?;
            let Some(h::PayloadKind::Array(element)) =
                m.signature.parameters.get(position)?.ty.payload
            else {
                return None;
            };
            Some((*id, (position, element)))
        })
        .chain(
            checked
                .view_facts
                .views
                .values()
                .flat_map(|view| view.members.values())
                .filter_map(|member| match member {
                    h::ViewMember::Method {
                        parameters,
                        rest: true,
                        function,
                        ..
                    } => {
                        let position = parameters.len();
                        let Some(h::PayloadKind::Array(element)) = parameters.last()?.payload
                        else {
                            return None;
                        };
                        Some((*function, (position, element)))
                    }
                    _ => None,
                }),
        )
        .collect()
}

fn new_builder<'a>(
    catalog: ClassCatalog<'a, '_>,
    checked: &'a check::CheckedSource,
    entries: &EntryPoints<'_>,
    options: &'a CompileOptions<'a>,
    generated: &'a crate::tsnormalize::Bindings,
    class: OwnClass<'_>,
) -> Builder<'a> {
    let ClassCatalog {
        methods,
        ordinary_declarations,
        normalized,
        fields,
        objects,
        regexp_constants,
        regexp_constructor_strings,
        ..
    } = catalog;
    let EntryPoints {
        exports,
        interface_identities,
        callable_by_name,
        overrides,
        field_aliases,
        undefined_halves,
        number_text,
        number_fixed,
        number_exponential,
        number_parse_int,
        number_radix,
        bigint_radix,
        number_precision,
        number_parse,
        number_from_string,
        string_pad,
        string_replace,
        object_is_number,
        relative_position,
        string_replace_all,
        string_code_point,
        string_chars,
        string_char_codes,
        math_composed,
        json,
        array_at,
        array_flat,
        regexp_test,
        regexp_matchers,
        regexp_test_groups,
        regexp_at_start,
        regexp_match,
        regexp_match_groups,
        regexp_match_at_start,
        regexp_held,
        regexp_match_first,
        regexp_match_first_optional,
        regexp_match_all,
        regexp_match_all_optional,
        regexp_match_all_starts,
        regexp_find_all,
        regexp_search,
        regexp_search_groups,
        regexp_replace,
        regexp_replace_groups,
        regexp_replace_at_start,
        regexp_split,
        regexp_split_groups,
        regexp_split_optional,
        regexp_value_shape,
        regexp_value_constructor,
        regexp_value_test,
        regexp_value_exec,
        regexp_value_exec_index,
        regexp_value_methods,
        regexp_value_setters,
        regexp_value_replace,
        regexp_value_replace_fn,
        regexp_value_replace_all_fn,
        regexp_value_replace_all,
        regexp_value_split,
        regexp_value_match,
        regexp_value_match_global,
        regexp_value_match_all,
        regexp_value_search,
        ..
    } = entries;
    Builder {
        split_arm: None,
        checked,
        generated,
        normalized,
        ordinary_declarations,
        functions: methods
            .iter()
            .map(|(id, m)| (*id, (m.kind, m.object_shape)))
            .collect(),
        shapes: objects.shapes.keys().copied().collect(),
        scopes: vec![HashMap::default()],
        rejection_parameter: None,
        deferred_reason_claims: HashMap::default(),
        hoisted: HashMap::default(),
        spilled_receivers: HashMap::default(),
        held_operands: HashMap::default(),
        pending_temporaries: Vec::new(),
        regexp_match_locals: HashMap::default(),
        regexp_groups_pattern_roots: HashMap::default(),
        regexp_groups_default_temps: HashMap::default(),
        temporary_scopes: 0,
        frozen_arrays: Vec::new(),
        module_initializer: false,
        module_statement_functions: Default::default(),
        in_guarded_branch: false,
        record_key_locals: HashMap::default(),
        text_after_effects: false,
        authored_raises: HashSet::default(),
        executor_calls: executor_calls(checked),
        modules: HashMap::default(),
        module_operands: HashMap::default(),
        next_binding: 0,
        bound_shapes: h::HashSet::default(),
        next_expr: 0,
        unused_update: None,
        statement_awaits: false,
        await_unread: false,
        value_required: false,
        yielding_setters: Vec::new(),
        demands: Default::default(),
        absent_exprs: HashSet::default(),
        permutation_stores: HashSet::default(),
        checked_direct_calls: h::CheckedDirectCalls::default(),
        present_exprs: HashSet::default(),
        asserted_reads: HashSet::default(),
        filled_reads: HashSet::default(),
        marked_record_reads: HashSet::default(),
        captured_narrowed_reads: HashSet::default(),
        capture_creations: HashMap::default(),
        capture_parameters: HashMap::default(),
        source_parameters: HashSet::default(),
        written_calls: HashSet::default(),
        narrowed_field_reads: HashSet::default(),
        literals: Default::default(),
        ordinary_constant_bindings: Default::default(),
        arm_reads: Default::default(),
        tested_types: HashMap::default(),
        unity_reads: HashSet::default(),
        captured_unity_reads: HashSet::default(),
        read_references: HashMap::default(),
        suspensions: HashSet::default(),
        unprojected: None,
        skip_view_coercions: Vec::new(),
        discards_optional_call: None,
        discarded_call: None,
        optional_void_test: None,
        property_projecting: Vec::new(),
        tuple_rows: HashMap::default(),
        operand_types: HashMap::default(),
        target_types: HashMap::default(),
        tuple_roots: HashMap::default(),
        set_iterators: HashMap::default(),
        array_iterator_locals: HashMap::default(),
        map_iterator_entries: HashMap::default(),
        iterator_requirements: Vec::new(),
        live_states: HashMap::default(),
        set_results: HashMap::default(),
        next_stmt: 0,
        active_receiver_initializer: None,
        receiver_initializers: HashMap::default(),
        receiver_reads: HashSet::default(),
        receiver_operations: HashMap::default(),
        consumed_super_sites: HashSet::default(),
        assumed_ends: HashSet::default(),
        never_bindings: HashSet::default(),
        nonreturning_calls: HashSet::default(),
        bigint_constants: HashMap::default(),
        ask_printer_for_conversions: options.ask_printer_for_conversions,
        labels: Vec::new(),
        breakables: 0,
        callback_return: None,
        spreads: Vec::new(),
        tuple_spread_expanded: false,
        body_return: h::ReturnKind::Void,
        finalizing: 0,
        adoption: None,
        adopting_returns: 0,
        step: None,
        tries: 0,
        returned: Vec::new(),
        cell_returns: 0,
        tag_receivers: Vec::new(),
        copied_shapes: HashSet::default(),
        json_made: Vec::new(),
        deferred_keys: Vec::new(),
        class_keys_relied_on: Vec::new(),
        json_open: Vec::new(),
        // Retain the existing deferred namespace below the event and export wrapper ranges.
        next_deferred_callable: u32::MAX - 0x1_0000,
        json_constructed: Vec::new(),
        json_this: Default::default(),
        static_this_tests: Default::default(),
        json_writers: Vec::new(),
        json_rows_writers: Vec::new(),
        pending_keys: Vec::new(),
        pending_json: Vec::new(),
        // A view method's helper takes the receiver first, so the rest array follows the
        // contract's parameters; a call through the view packs them there, as a direct one does.
        rest_parameters: rest_parameters(methods, checked),
        current_shape: None,
        constructing: false,
        behaviour_shape: class.shape,
        event_targets: event_targets(callable_by_name, overrides, exports),
        overrides: overrides.clone(),
        field_aliases: field_aliases.clone(),
        undefined_halves: undefined_halves.clone(),
        type_id_prefixes: options.type_id_prefixes,
        root_classes: options.root_classes,
        async_peer_calls: false,
        sync_peer_calls: false,
        async_peer_fields: fields
            .iter()
            .filter(|f| f.sub_behaviour.is_some())
            .map(|f| h::FieldId(f.identity))
            .collect(),
        sub_programs: options.sub_programs,
        own_interface_exports: interface_identities.clone(),
        behaviour_sync_mode: class.sync_mode,
        behaviour_calls: HashMap::default(),
        list_callback_loops: Vec::new(),
        sort_loops: Vec::new(),
        sort_comparisons: Vec::new(),
        element_locals: HashSet::default(),
        element_texts: HashMap::default(),
        behaviour_call_helpers: HashSet::default(),
        behaviour_call_abis: HashMap::default(),
        owner_reference_targets: HashMap::default(),
        handover_candidates: Vec::new(),
        checked_results: HashSet::default(),
        number_text: *number_text,
        number_fixed: *number_fixed,
        number_exponential: *number_exponential,
        number_parse_int: *number_parse_int,
        number_radix: *number_radix,
        bigint_radix: *bigint_radix,
        number_precision: *number_precision,
        number_parse: *number_parse,
        number_from_string: *number_from_string,
        string_pad: *string_pad,
        string_replace: *string_replace,
        object_is_number: *object_is_number,
        relative_position: *relative_position,
        string_replace_all: *string_replace_all,
        string_code_point: *string_code_point,
        string_chars: *string_chars,
        string_char_codes: *string_char_codes,
        math_composed: math_composed.clone(),
        json: *json,
        array_at: array_at.clone(),
        array_flat: *array_flat,
        regexp_test: *regexp_test,
        regexp_matchers: regexp_matchers.clone(),
        regexp_test_groups: *regexp_test_groups,
        regexp_at_start: *regexp_at_start,
        regexp_match: *regexp_match,
        regexp_match_groups: *regexp_match_groups,
        regexp_match_at_start: *regexp_match_at_start,
        regexp_held: *regexp_held,
        regexp_match_first: *regexp_match_first,
        regexp_match_first_optional: *regexp_match_first_optional,
        regexp_match_all: *regexp_match_all,
        regexp_match_all_optional: *regexp_match_all_optional,
        regexp_match_all_starts: *regexp_match_all_starts,
        regexp_find_all: *regexp_find_all,
        regexp_search: *regexp_search,
        regexp_search_groups: *regexp_search_groups,
        regexp_replace: *regexp_replace,
        regexp_replace_groups: *regexp_replace_groups,
        regexp_replace_at_start: *regexp_replace_at_start,
        regexp_split: *regexp_split,
        regexp_split_groups: *regexp_split_groups,
        regexp_split_optional: *regexp_split_optional,
        regexp_value_shape: *regexp_value_shape,
        regexp_value_constructor: *regexp_value_constructor,
        regexp_value_test: *regexp_value_test,
        regexp_value_exec: *regexp_value_exec,
        regexp_value_exec_index: *regexp_value_exec_index,
        regexp_value_methods: regexp_value_methods.clone(),
        regexp_value_setters: regexp_value_setters.clone(),
        regexp_value_replace: *regexp_value_replace,
        regexp_value_replace_fn: *regexp_value_replace_fn,
        regexp_value_replace_all_fn: *regexp_value_replace_all_fn,
        regexp_value_replace_all: *regexp_value_replace_all,
        regexp_value_split: *regexp_value_split,
        regexp_value_match: *regexp_value_match,
        regexp_value_match_global: *regexp_value_match_global,
        regexp_value_match_all: *regexp_value_match_all,
        regexp_value_search: *regexp_value_search,
        regexp_constants: regexp_constants.clone(),
        regexp_constructor_strings: regexp_constructor_strings.clone(),
    }
}

fn executor_calls(
    checked: &check::CheckedSource,
) -> HashMap<typeudon_frontend_registration::site::InstancePosition, check::ResolverCall> {
    checked
        .host_calls
        .promise_executors
        .values()
        .flatten()
        .flatten()
        .chain(checked.host_calls.thenable_resolver_calls.values())
        .map(|call| (call.offset, *call))
        .collect()
}

pub(super) struct EventTarget {
    pub function: h::FunctionId,
    pub label: Option<String>,
}

/// Join the direct call and the scheduled entry by the declaration that actually runs.
/// A generated label is never itself a source name.
fn event_targets(
    callable: &HashMap<String, u32>,
    overrides: &HashMap<h::FunctionId, h::FunctionId>,
    exports: &[catalog::ExportedMethod],
) -> HashMap<String, EventTarget> {
    let mut targets: HashMap<_, _> = callable
        .iter()
        .map(|(name, &id)| {
            let method = h::FunctionId(id);
            let function = overrides.get(&method).copied().unwrap_or(method);
            (
                name.clone(),
                EventTarget {
                    function,
                    label: None,
                },
            )
        })
        .collect();
    for export in exports {
        if export.selectable()
            && !export.async_root
            && let Some(target) = targets.get_mut(&export.name)
            && target.function == h::FunctionId(export.method)
        {
            target.label = Some(export.label.clone());
        }
    }
    targets
}

fn lower_modules(
    b: &mut Builder<'_>,
    checked: &check::CheckedSource,
    modules: &[GlobalDeclaration<'_, '_>],
) -> Result<Vec<h::Declaration>> {
    for declaration in modules {
        match declaration {
            GlobalDeclaration::Variables(d) => {
                let bindings = b.reserve(d)?;
                for (v, binding) in d.declarations.iter().zip(bindings) {
                    let BindingPattern::BindingIdentifier(id) = &v.id else {
                        unreachable!()
                    };
                    if let Some(symbol) = id.symbol_id.get()
                        && matches!(
                            b.generated.locals.get(&symbol),
                            Some(crate::tsnormalize::SyntheticBinding::Spilled { .. })
                        )
                    {
                        b.module_operands.insert(symbol, binding.id);
                    } else {
                        b.modules.insert(SourceOffset(id.span.start), binding);
                    }
                }
            }
            GlobalDeclaration::Static(field) => {
                let PropertyKey::StaticIdentifier(name) = &field.key else {
                    typeudon_hir::bail_unsupported!("static field requires identifier name")
                };
                let ty = *checked
                    .object_facts
                    .field_types
                    .get(&SourceOffset(name.span.start))
                    .ok_or_else(|| {
                        typeudon_hir::Unsupported::reject(
                            "static field requires a known storage type".to_string(),
                        )
                    })?;
                let binding = b.binding(name.name.as_str(), ty, !field.readonly);
                b.modules.insert(SourceOffset(name.span.start), binding);
            }
            GlobalDeclaration::Statements(_) => {}
        }
    }
    let mut module_values = Vec::new();
    for declaration in modules {
        match declaration {
            GlobalDeclaration::Variables(d) => {
                b.module_initializer = true;
                let values = b.declarations(d);
                b.module_initializer = false;
                b.ensure_iterator_requirements_placed()?;
                b.declare_module_temporaries(&mut module_values, d.span);
                module_values.extend(values?);
            }
            GlobalDeclaration::Static(field) => {
                let PropertyKey::StaticIdentifier(name) = &field.key else {
                    unreachable!()
                };
                // A static field is a variable of the module, and its initializer takes
                // temporaries as theirs do.
                b.module_initializer = true;
                let initializer = field
                    .value
                    .as_ref()
                    .ok_or_else(|| {
                        typeudon_hir::Unsupported::reject(
                            "static field requires explicit initializer".to_string(),
                        )
                    })
                    .and_then(|value| b.expr(value));
                b.module_initializer = false;
                b.declare_module_temporaries(&mut module_values, field.span);
                module_values.push(h::Declaration {
                    binding: b.modules[&SourceOffset(name.span.start)].clone(),
                    initializer: initializer?,
                });
            }
            GlobalDeclaration::Statements(run) => {
                module_values.push(module_statements(b, run)?);
            }
        }
    }
    Ok(module_values)
}

fn module_origins(b: &Builder<'_>) -> h::ModuleOrigins {
    let mut declared: Vec<_> = b
        .modules
        .iter()
        .map(|(offset, binding)| (binding.id, offset.0))
        .collect();
    declared.sort_unstable_by_key(|(binding, _)| binding.0);
    h::ModuleOrigins {
        declared,
        statements: b.module_statement_functions.clone(),
        frozen: b.frozen_arrays.clone(),
    }
}

#[derive(Clone, Copy)]
enum FieldHome {
    Behaviour,
    Object,
}

/// The field slot holds an expression, so keep a callback's statements in a
/// callable entered by that expression. Moving them into module evaluation or
/// the constructor body would cross adjacent field stores.
fn field_value(
    b: &mut Builder<'_>,
    value: &Expression<'_>,
    ty: h::ValueType,
    home: FieldHome,
) -> Result<h::Expr> {
    if !crate::tsnormalize::contains_callback_loop(value, b.checked) {
        return match home {
            FieldHome::Behaviour => b.expr(value),
            FieldHome::Object => b.default_value(value),
        };
    }
    let span = value.span();
    let (mut body, result) = b.block_with_tail(&[], Some(value))?;
    body.statements
        .push(b.synthetic_statement(h::StmtKind::Return(result), span));
    let (kind, shape) = match home {
        FieldHome::Behaviour => (h::CallableKind::InstanceMethod, None),
        FieldHome::Object if crate::tsnormalize::field_uses_receiver(value) => (
            h::CallableKind::ObjectMethod,
            Some(
                b.current_shape
                    .context("an instance field needs its constructor shape")?,
            ),
        ),
        FieldHome::Object => (h::CallableKind::FreeFunction, None),
    };
    let id = b.reserve_deferred_callable()?;
    Ok(initializer_call(b, id, kind, shape, ty, body, span))
}

/// The statements as the initializer of a binding nothing reads: a call of a function holding
/// them, which the module's evaluation makes where they stand. Why not statements in the module
/// itself: a `Program` evaluates its modules as bindings and their values.
fn module_statements(b: &mut Builder<'_>, run: &[Statement<'_>]) -> Result<h::Declaration> {
    let span = oxc_span::Span::new(run[0].span().start, run[run.len() - 1].span().end);
    let mut body = b.block(run)?;
    let ty = h::ValueType::plain(h::ScalarKind::Boolean);
    let done = b.literal(h::Literal::Boolean(true), span);
    body.statements
        .push(b.synthetic_statement(h::StmtKind::Return(Some(done)), span));
    let id = b.reserve_deferred_callable()?;
    b.module_statement_functions.insert(id);
    let initializer = initializer_call(b, id, h::CallableKind::FreeFunction, None, ty, body, span);
    Ok(h::Declaration {
        binding: b.binding("#module_statements", ty, false),
        initializer,
    })
}

fn initializer_call(
    b: &mut Builder<'_>,
    id: h::FunctionId,
    kind: h::CallableKind,
    shape: Option<h::ShapeId>,
    ty: h::ValueType,
    body: h::Block,
    span: oxc_span::Span,
) -> h::Expr {
    let function = h::Function {
        id,
        is_async: false,
        kind,
        parameters: Vec::new(),
        return_kind: h::ReturnKind::Value(ty),
        body,
        object_shape: shape,
        object_fields: None,
        default_locals: Vec::new(),
        never: false,
    };
    b.behaviour_calls.insert(
        ("<initializer>".to_owned(), id.0.to_string()),
        calls::BehaviourCallFunction { function },
    );
    let call = h::ExprKind::Call {
        target: h::CallTarget::Project {
            function: id,
            kind,
            shape,
        },
        receiver: shape.map(|_| Box::new(b.synthetic(h::ExprKind::This, span))),
        arguments: Vec::new(),
    };
    b.synthetic(call, span)
}

fn ready_shapes(
    b: &mut Builder<'_>,
    objects: &catalog::ObjectProgram<'_, '_>,
) -> Result<HashMap<h::ShapeId, Vec<h::ReadyField>>> {
    objects
        .shapes
        .iter()
        .map(|(id, fs)| {
            Ok((
                *id,
                fs.iter()
                    .map(|f| {
                        Ok(match f {
                            catalog::ReadyField::Scalar(f) => {
                                h::ReadyField::Scalar(own_ready_scalar(f)?)
                            }
                            catalog::ReadyField::Object(f) => {
                                h::ReadyField::Object(own_object(f, b)?)
                            }
                            catalog::ReadyField::ConstructedValue {
                                identity,
                                ty,
                                mutable,
                            } => h::ReadyField::ConstructedValue {
                                identity: h::FieldId(*identity),
                                ty: *ty,
                                mutable: *mutable,
                            },
                        })
                    })
                    .collect::<Result<Vec<_>>>()?,
            ))
        })
        .collect()
}

#[allow(clippy::too_many_arguments)]
fn tag_json_records(
    b: &mut Builder<'_>,
    shapes: &mut HashMap<h::ShapeId, Vec<h::ReadyField>>,
    module_values: &mut [h::Declaration],
    own_fields: &mut [h::Field],
    event_fields: &mut [h::Field],
    persistent: &mut [h::PersistentObject],
    functions: &mut HashMap<h::FunctionId, h::Function>,
) -> Result<()> {
    let outside: Vec<&h::Expr> = module_values
        .iter()
        .map(|declaration| &declaration.initializer)
        .chain(
            own_fields
                .iter()
                .filter_map(|field| match &field.initializer {
                    h::FieldInitializer::Runtime(value) => Some(&**value),
                    _ => None,
                }),
        )
        .chain(
            event_fields
                .iter()
                .filter_map(|field| match &field.initializer {
                    h::FieldInitializer::Runtime(value) => Some(&**value),
                    _ => None,
                }),
        )
        .chain(
            persistent
                .iter()
                .filter_map(|field| field.initializer.as_ref()),
        )
        .collect();
    let tags = b.write_json_made(functions, &outside)?;
    drop(outside);
    if tags.is_empty() {
        return Ok(());
    }
    for (shape, tag) in &tags {
        shapes
            .get_mut(shape)
            .context("a tagged shape has a layout")?
            .push(h::ReadyField::ConstructedValue {
                identity: tag.field,
                ty: h::ValueType::plain(h::ScalarKind::Number),
                mutable: false,
            });
    }
    let mut next_expr = b.next_expr;
    let mut tag = calls::json_shapes::TagRecords {
        tags: &tags,
        next_expr: &mut next_expr,
    };
    use h::visit_mut::VisitMut;
    for declaration in module_values.iter_mut() {
        tag.expr(&mut declaration.initializer);
    }
    for field in own_fields.iter_mut().chain(event_fields.iter_mut()) {
        if let h::FieldInitializer::Runtime(value) = &mut field.initializer {
            tag.expr(value);
        }
    }
    for field in persistent.iter_mut() {
        if let Some(value) = &mut field.initializer {
            tag.expr(value);
        }
    }
    for function in functions.values_mut() {
        for field in function.object_fields.iter_mut().flatten() {
            if let Some(value) = &mut field.initializer {
                tag.expr(value);
            }
        }
        for parameter in &mut function.parameters {
            if let h::ParameterInit::Default(value) = &mut parameter.initialization {
                tag.expr(value);
            }
        }
        for statement in &mut function.body.statements {
            tag.stmt(statement);
        }
    }
    b.next_expr = next_expr;
    Ok(())
}

struct ExportPlan {
    proven: Vec<catalog::ExportedMethod>,
    /// The interfaces with a member left out of `proven`.
    refused_interfaces: Vec<String>,
    owners: HashSet<u32>,
    unexported: Vec<h::UnexportedMethod>,
    result_tree_candidates: HashSet<h::FunctionId>,
    copy_candidates: Vec<CopyCandidate>,
}

#[allow(clippy::too_many_arguments)]
fn plan_exports(
    options: &CompileOptions<'_>,
    checked: &check::CheckedSource,
    exports: &[catalog::ExportedMethod],
    functions: &HashMap<h::FunctionId, h::Function>,
    refused: &HashSet<h::FunctionId>,
    owned: &HashSet<h::FunctionId>,
    mut unexported_methods: Vec<h::UnexportedMethod>,
) -> Result<ExportPlan> {
    // A record parameter is copied by field, which only a method that cannot see the difference
    // may take; the others are not exported, and a caller's check of the type id says so.
    // A method that keeps or changes its record is exported as its owner when a literal can be
    // handed over to it: the caller's check then admits only such an argument.
    let mut owners = HashSet::default();
    let mut proven: Vec<catalog::ExportedMethod> = Vec::new();
    let mut refused_interfaces: Vec<String> = Vec::new();
    let mut result_tree_candidates = HashSet::default();
    let mut copy_candidates = Vec::new();
    for export in exports {
        let function = &functions[&h::FunctionId(export.method)];
        let result_layout = export
            .copied_result(function)
            .and_then(|ty| record_arguments::result_layout(&checked.object_facts, ty));
        let tree_refusal = result_layout.as_ref().and_then(abi::returned_tree_refusal);
        let refusal = if refused.contains(&function.id) {
            Some(tree_refusal.context("only a returned tree is re-lowered")?)
        } else {
            None
        };
        if refusal.is_none() {
            if tree_refusal.is_some() {
                result_tree_candidates.insert(function.id);
            }
            if owned.contains(&function.id) {
                owners.insert(export.method);
            } else {
                let positions: Vec<_> = abi::parameter_storage(
                    |ty| export_layout(options, &checked.object_facts, ty),
                    export.wire_types.iter().copied(),
                    record_arguments::StorageEffect::Copy,
                )
                .map(|(position, _)| position)
                .collect();
                if !positions.is_empty() {
                    copy_candidates.push((function.id, function.id, positions));
                }
            }
        }
        match refusal {
            None => proven.push(export.clone()),
            Some(reason) => {
                refused_interfaces.extend(export.interface.clone());
                unexported_methods.push(h::UnexportedMethod {
                    identity: export.method,
                    name: export.name.clone(),
                    export_label: export.label.clone(),
                    interface_prefix: export.interface.as_deref().map(interface_prefix),
                    reason: reason.to_owned(),
                });
            }
        }
    }
    Ok(ExportPlan {
        proven,
        refused_interfaces,
        owners,
        unexported: unexported_methods,
        result_tree_candidates,
        copy_candidates,
    })
}

fn add_async_domain(
    b: &Builder<'_>,
    exports: &[catalog::ExportedMethod],
    event_fields: &mut Vec<h::Field>,
) -> Result<Option<AsyncRootFields>> {
    if b.async_peer_calls || exports.iter().any(|export| export.async_peer) {
        typeudon_hir::ensure_supported!(
            !b.sync_peer_calls,
            "synchronous behaviour calls cannot share a cross-behaviour async domain"
        );
        for (identity, name) in [
            (h::ASYNC_PEER_CONTEXT, None),
            (h::ASYNC_PEER_STAGE, Some(h::ASYNC_PEER_STAGE_SYMBOL)),
            (h::ASYNC_PEER_RESULT, Some(h::ASYNC_PEER_RESULT_SYMBOL)),
        ] {
            event_fields.push(h::Field {
                identity,
                serialized_name: name.map(str::to_owned),
                sub_behaviour: None,
                owner: None,
                references: Vec::new(),
                string_choices: None,
                sync_mode: None,
                ty: h::ValueType::builtin(h::BuiltinKind::Promise),
                initializer: h::FieldInitializer::Null,
                mutable: true,
            });
        }
    }
    let async_root = if exports.iter().any(|export| export.async_root) {
        Some(async_root_fields(event_fields)?)
    } else {
        None
    };
    Ok(async_root)
}

/// The export wrappers, the exported methods and the notification method.
type ExportEntries = (
    HashSet<h::FunctionId>,
    HashSet<h::FunctionId>,
    Option<h::FunctionId>,
    HashMap<h::FunctionId, String>,
    ExportTransfers,
);

/// The arrays each export's wrapper builds from its variables, by the exported label. Why not by
/// method: a method an interface also declares has a wrapper for each label.
#[derive(Default)]
struct ExportTransfers {
    foreign_inputs: Vec<h::FieldId>,
    owner_inputs: HashMap<String, Vec<h::OwnerReferenceInput>>,
    handle_inputs: HashMap<String, Vec<h::BehaviourHandleInput>>,
    received: HashMap<String, Vec<h::ExprId>>,
    results: HashMap<String, h::ScalarArrayResult>,
}

fn received_arrays(wrapper: &h::Function) -> Vec<h::ExprId> {
    struct Received(Vec<h::ExprId>);
    impl h::visit::Visit for Received {
        fn expr(&mut self, expr: &h::Expr) {
            if let Some((target, [positions, _])) = expr.direct_construction() {
                match target.scalar_array_transfer() {
                    Some(h::ScalarArrayTransfer::Received) => self.0.push(expr.id),
                    // The outer array has an entry for every row. Only the
                    // scalar leaves need a condition on the caller's data.
                    Some(h::ScalarArrayTransfer::ReceivedLeaves) => self.0.push(positions.id),
                    _ => {}
                }
            }
            h::visit::walk_expr(self, expr);
        }
    }
    let mut received = Received(Vec::new());
    h::visit::function(&mut received, wrapper);
    received.0
}

fn received_owner_inputs(
    wrapper: &h::Function,
    fields: &[h::Field],
) -> Vec<h::OwnerReferenceInput> {
    struct Received<'a> {
        fields: &'a [h::Field],
        inputs: Vec<h::OwnerReferenceInput>,
    }
    impl h::visit::Visit for Received<'_> {
        fn expr(&mut self, expr: &h::Expr) {
            if let h::ExprKind::Call {
                target: h::CallTarget::Host(h::HostCall::OwnerReferenceReceive { .. }),
                arguments,
                ..
            } = &expr.kind
                && let Some(h::Expr {
                    kind:
                        h::ExprKind::Get {
                            target: h::FieldTarget::Behavior(field),
                            receiver: None,
                        },
                    ..
                }) = arguments.first()
                && let Some(wire) = self
                    .fields
                    .iter()
                    .find(|candidate| candidate.identity == *field)
                    .and_then(|candidate| candidate.serialized_name.clone())
            {
                self.inputs.push(h::OwnerReferenceInput {
                    field: *field,
                    wire,
                });
            }
            h::visit::walk_expr(self, expr);
        }
    }
    let mut received = Received {
        fields,
        inputs: Vec::new(),
    };
    h::visit::function(&mut received, wrapper);
    received.inputs
}

fn add_export_entries(
    b: &mut Builder<'_>,
    options: &CompileOptions<'_>,
    exports: &[catalog::ExportedMethod],
    async_root: Option<AsyncRootFields>,
    functions: &mut HashMap<h::FunctionId, h::Function>,
    event_fields: &mut Vec<h::Field>,
    entries: &mut Vec<h::Entry>,
) -> Result<ExportEntries> {
    let mut export_names = HashMap::default();
    let mut export_wrappers = HashSet::default();
    let mut transfers = ExportTransfers::default();
    let export_roots: HashSet<_> = exports
        .iter()
        .map(|export| h::FunctionId(export.method))
        .collect();
    for (index, export) in exports.iter().enumerate() {
        let method = h::FunctionId(export.method);
        let function = &functions[&method];
        let entry_method = if !export.async_root
            && !export.async_peer
            && function.parameters.is_empty()
            && function.return_kind == h::ReturnKind::Void
        {
            method
        } else {
            let field_start = event_fields.len();
            let (wrapper, result) = export_wrapper(
                options,
                b,
                index,
                export,
                function,
                event_fields,
                async_root.filter(|_| export.async_root),
                &mut transfers.foreign_inputs,
            )?;
            let id = wrapper.id;
            export_wrappers.insert(id);
            transfers
                .received
                .insert(export.label.clone(), received_arrays(&wrapper));
            let owner_inputs = received_owner_inputs(&wrapper, event_fields);
            if !owner_inputs.is_empty() {
                transfers
                    .owner_inputs
                    .insert(export.label.clone(), owner_inputs);
            }
            if let Some(parameters) = export.parameters.as_deref() {
                let handle_inputs = exported_handle_inputs(
                    &event_fields[field_start..],
                    parameters,
                    &export.wire_types,
                );
                if !handle_inputs.is_empty() {
                    transfers
                        .handle_inputs
                        .insert(export.label.clone(), handle_inputs);
                }
            }
            if let Some(receipt) = result {
                transfers.results.insert(export.label.clone(), receipt);
            }
            functions.insert(id, wrapper);
            id
        };
        export_names.insert(entry_method, export.name.clone());
        entries.push(h::Entry {
            method: entry_method,
            label: export.entry_label(options.identity.is_some()),
        });
    }
    let mut notification = None;
    if let Some(root) = async_root {
        let id = (0..=u32::MAX)
            .rev()
            .map(h::FunctionId)
            .find(|id| !functions.contains_key(id))
            .context("no synthetic function identity remains")?;
        notification = Some(id);
        functions.insert(id, root.notification(b, id));
        entries.push(h::Entry {
            method: id,
            label: h::EntryLabel::Transport {
                name: async_root::NOTIFY.into(),
                async_peer: false,
            },
        });
    }
    Ok((
        export_wrappers,
        export_roots,
        notification,
        export_names,
        transfers,
    ))
}

fn add_sync_mirrors(
    b: &mut Builder<'_>,
    fields: &[catalog::Field<'_, '_>],
    functions: &mut HashMap<h::FunctionId, h::Function>,
    event_fields: &mut Vec<h::Field>,
    entries: &mut Vec<h::Entry>,
) -> Result<()> {
    let mut mirrors = Vec::new();
    let mut used_names: HashSet<String> = fields
        .iter()
        .filter_map(|f| f.serialized_name.clone())
        .chain(
            event_fields
                .iter()
                .filter_map(|f| f.serialized_name.clone()),
        )
        .collect();
    for field in fields
        .iter()
        .filter(|field| field.synced_array_kind().is_some())
    {
        let kind = field.synced_array_kind().unwrap();
        let identity = h::FieldId(u32::MAX - u32::try_from(event_fields.len())?);
        let base = format!(
            "__typeudon_sync_{}",
            field.serialized_name.as_ref().unwrap()
        );
        let mut name = base.clone();
        let mut suffix = 0;
        while !used_names.insert(name.clone()) {
            suffix += 1;
            name = format!("{base}_{suffix}");
        }
        event_fields.push(h::Field {
            identity,
            serialized_name: Some(name),
            sub_behaviour: None,
            owner: None,
            references: Vec::new(),
            string_choices: None,
            sync_mode: field.sync_mode,
            ty: h::ValueType {
                null: true,
                ..h::ValueType::native_array(kind)
            },
            initializer: h::FieldInitializer::Null,
            mutable: true,
        });
        mirrors.push((h::FieldId(field.identity), identity, kind));
    }
    if !mirrors.is_empty() {
        for (name, outgoing) in [("OnPreSerialization", true), ("OnDeserialization", false)] {
            let event = h::Event::from_method(name).unwrap();
            let existing = entries
                .iter()
                .position(|entry| matches!(entry.label, h::EntryLabel::Event(e) if e == event));
            let handler = existing.map(|index| entries[index].method);
            let id = (0..=u32::MAX)
                .rev()
                .map(h::FunctionId)
                .find(|id| !functions.contains_key(id))
                .context("no synthetic function identity remains")?;
            let wrapper = sync_wrapper(b, id, handler, &mirrors, outgoing);
            let id = wrapper.id;
            functions.insert(id, wrapper);
            if let Some(index) = existing {
                entries[index].method = id;
            } else {
                entries.push(h::Entry {
                    method: id,
                    label: h::EntryLabel::Event(event),
                });
            }
        }
    }
    Ok(())
}

fn guard_constructor(
    b: &mut Builder<'_>,
    construct: &[(u32, bool)],
    notification: Option<h::FunctionId>,
    functions: &mut HashMap<h::FunctionId, h::Function>,
    event_fields: &mut Vec<h::Field>,
    entries: &[h::Entry],
) -> Result<()> {
    // The constructor of the behaviour runs once, before the first entry the host or another
    // behaviour reaches: Unity builds the behaviour before any event, after its field initializers.
    // Setting the flag first makes a call back into the behaviour from the constructor harmless.
    if !construct.is_empty() {
        let flag = h::FieldId(u32::MAX - u32::try_from(event_fields.len())?);
        event_fields.push(h::Field {
            identity: flag,
            serialized_name: None,
            sub_behaviour: None,
            owner: None,
            references: Vec::new(),
            string_choices: None,
            sync_mode: None,
            ty: h::ValueType::plain(h::ScalarKind::Boolean),
            initializer: h::FieldInitializer::ScalarLiteral(
                h::ScalarKind::Boolean,
                h::ScalarKind::Boolean.default_initializer(),
            ),
            mutable: true,
        });
        let mut guarded = HashSet::default();
        for entry in entries.iter() {
            // The notification of the async root runs inside an entry that is guarded already;
            // the other transport entries are exports of their own.
            if Some(entry.method) == notification || !guarded.insert(entry.method) {
                continue;
            }
            let guard = construct_guard(b, flag, construct.iter().map(|(construct, _)| *construct));
            functions
                .get_mut(&entry.method)
                .context("an entry has a function")?
                .body
                .statements
                .insert(0, guard);
        }
    }
    Ok(())
}

/// Resolve the member a class answers by walking its chain in the class table.
fn class_view_target(
    classes: &HashMap<h::ShapeId, h::Class>,
    shape: h::ShapeId,
    name: &str,
    optional: bool,
    member: &h::ViewMember,
) -> Option<h::ViewTarget> {
    let mut at = Some(shape);
    while let Some(shape) = at {
        let class = classes.get(&shape)?;
        match member {
            h::ViewMember::Method { .. } => {
                if let Some((_, function)) =
                    class.methods.iter().find(|(key, _)| key.is_property(name))
                {
                    return Some(h::ViewTarget::Method(*function));
                }
                if let Some((_, field)) = class.fields.iter().find(|(key, _)| key == name) {
                    return Some(h::ViewTarget::FieldCall(*field));
                }
            }
            h::ViewMember::Field { .. } => {
                if let Some((_, field)) = class
                    .field_accessors
                    .iter()
                    .find(|(key, _)| key.property() == Some(name))
                {
                    return Some(h::ViewTarget::Field(*field));
                }
                let getter = class
                    .methods
                    .iter()
                    .find(|(key, _)| key.is_property(name))
                    .map(|(_, function)| *function);
                let setter = class
                    .methods
                    .iter()
                    .find(|(key, _)| key.is_setter(name))
                    .map(|(_, function)| *function);
                if getter.is_some() || setter.is_some() {
                    return Some(match (getter, setter) {
                        (Some(getter), Some(setter)) => h::ViewTarget::Accessors { getter, setter },
                        (Some(getter), None) => h::ViewTarget::Getter(getter),
                        (None, Some(setter)) => h::ViewTarget::Setter(setter),
                        (None, None) => unreachable!(),
                    });
                }
                if let Some((_, field)) = class.fields.iter().find(|(key, _)| key == name) {
                    return Some(h::ViewTarget::Field(*field));
                }
            }
        }
        at = class.base;
    }
    optional.then_some(h::ViewTarget::Absent)
}

/// Build the implementations of a viewed base class from the class table.
fn class_view_implementations(
    classes: &HashMap<h::ShapeId, h::Class>,
    metadata: &check::ClassView,
    checked: &h::View,
) -> Result<HashMap<h::ShapeId, HashMap<h::ViewMemberId, h::ViewTarget>>> {
    let mut implementations = HashMap::default();
    for (&shape, class) in classes {
        if !class.built {
            continue;
        }
        let mut chain = Some(shape);
        let mut below = false;
        while let Some(at) = chain {
            if at == metadata.base {
                below = true;
                break;
            }
            chain = classes.get(&at).and_then(|class| class.base);
        }
        if !below {
            continue;
        }
        let mut targets = HashMap::default();
        for member in &metadata.members {
            let Some(declaration) = checked.members.get(&member.id) else {
                continue;
            };
            if let Some(target) =
                class_view_target(classes, shape, &member.name, member.optional, declaration)
            {
                targets.insert(member.id, target);
            }
        }
        // Resolve inherited copies through the same class-table entry as
        // ordinary calls. An excluded layout has no route on this member.
        for (&member, &source) in &metadata.selected_methods {
            let projection = checked
                .implementations
                .get(&shape)
                .and_then(|row| row.get(&member));
            let target = match projection {
                Some(h::ViewTarget::Method(_)) => {
                    let Some(target @ h::ViewTarget::Method(_)) = targets.get(&source) else {
                        typeudon_hir::bail_unsupported!(
                            "a selected view entry lacks its class method"
                        )
                    };
                    *target
                }
                Some(h::ViewTarget::Absent) => h::ViewTarget::Absent,
                _ => typeudon_hir::bail_unsupported!(
                    "a selected view entry lacks its checked receiver"
                ),
            };
            targets.insert(member, target);
        }
        // A primitive conversion is selected by the checked concrete
        // receiver census, not the conventional member name of its base.
        for member in &metadata.primitive_members {
            let target = checked
                .implementations
                .get(&shape)
                .and_then(|targets| targets.get(member));
            let Some(target @ h::ViewTarget::Method(_)) = target else {
                typeudon_hir::bail_unsupported!(
                    "primitive conversion lacks a selected method for an actual class implementation"
                );
            };
            targets.insert(*member, *target);
        }
        implementations.insert(shape, targets);
    }
    Ok(implementations)
}

fn selected_view_writes(checked: &check::CheckedSource, views: &mut HashMap<h::ViewId, h::View>) {
    let mut selected: HashMap<_, HashSet<_>> = HashMap::default();
    for proof in checked.view_facts.selected_writes.values() {
        selected
            .entry((proof.view, proof.member))
            .or_default()
            .extend(proof.shapes.iter().copied());
    }
    for ((view, member), shapes) in selected {
        let Some(h::ViewMember::Field {
            selected_writes, ..
        }) = views
            .get_mut(&view)
            .and_then(|view| view.members.get_mut(&member))
        else {
            continue;
        };
        selected_writes.extend(shapes);
        selected_writes.sort_unstable();
    }
}

fn program_objects(
    b: &mut Builder<'_>,
    checked: &check::CheckedSource,
    objects: &catalog::ObjectProgram<'_, '_>,
    statics: &[(h::ShapeId, Vec<StaticSlot>)],
    mut shapes: HashMap<h::ShapeId, Vec<h::ReadyField>>,
    persistent: Vec<h::PersistentObject>,
    functions: &HashMap<h::FunctionId, h::Function>,
) -> Result<h::Objects> {
    let mut classes: HashMap<h::ShapeId, h::Class> = checked
        .object_facts
        .class_extends
        .iter()
        .flat_map(|(class, base)| [*class, *base])
        .map(|shape| {
            (
                shape,
                h::Class {
                    base: checked.object_facts.class_extends.get(&shape).copied(),
                    methods: objects.members.get(&shape).cloned().unwrap_or_default(),
                    constructor: objects.constructor_members.get(&shape).copied(),
                    field_accessors: checked
                        .object_facts
                        .accessor_fields
                        .get(&shape)
                        .map(|fields| {
                            fields
                                .iter()
                                .map(|(name, at)| (name.clone(), h::FieldId(at.0)))
                                .collect()
                        })
                        .unwrap_or_default(),
                    fields: checked
                        .object_facts
                        .class_fields
                        .get(&shape)
                        .map(|fields| {
                            fields
                                .iter()
                                .map(|(name, at)| (name.clone(), h::FieldId(at.0)))
                                .collect()
                        })
                        .unwrap_or_default(),
                    built: checked
                        .object_facts
                        .source_constructed_shapes
                        .contains(&shape),
                    this_results: objects.this_results.clone(),
                },
            )
        })
        .collect();
    for (shape, method) in std::mem::take(&mut b.yielding_setters) {
        if let Some(class) = classes.get_mut(&shape) {
            class
                .methods
                .push((h::MemberName::Generated(method), method));
        }
    }
    // A field a class declares again shares the slot of the base's, which a view names by the
    // base's identity.
    let mut views = checked.view_facts.views.clone();
    selected_view_writes(checked, &mut views);
    for (view, metadata) in &checked.view_facts.class_views {
        if let Some(implementation) = views.get(view) {
            let implementations = if let Some(targets) = b.owner_reference_targets.remove(view) {
                shapes.entry(metadata.base).or_default();
                HashMap::from_iter([(metadata.base, targets)])
            } else {
                class_view_implementations(&classes, metadata, implementation)?
            };
            if let Some(view) = views.get_mut(view) {
                view.implementations = implementations;
            }
        }
    }
    for target in views
        .values_mut()
        .flat_map(|view| view.implementations.values_mut())
        .flat_map(|implementation| implementation.values_mut())
    {
        if let h::ViewTarget::Field(id) | h::ViewTarget::FieldCall(id) = target {
            *id = b.field_aliases.get(id).copied().unwrap_or(*id);
        }
    }
    let headers = layout_headers(&shapes, &objects.constructors, &views, functions);
    Ok(h::Objects {
        declaration_order: checked.object_facts.declaration_order.clone(),
        owner_reference_shapes: checked
            .object_facts
            .owner_reference_views
            .values()
            .flat_map(|contract| match &contract.role {
                check::owner_references::Role::Owner(shapes) => shapes.as_slice(),
                check::owner_references::Role::Remote => &[],
            })
            .copied()
            .collect(),
        remote_reference_views: checked
            .object_facts
            .owner_reference_views
            .iter()
            .filter_map(|(&view, contract)| {
                matches!(contract.role, check::owner_references::Role::Remote).then_some(view)
            })
            .collect(),
        optional_fields: checked
            .object_facts
            .record_shapes
            .iter()
            .flat_map(|(shape, record)| {
                record
                    .fields
                    .iter()
                    .filter(|field| field.may_be_absent())
                    .map(|field| (*shape, h::FieldId(field.identity)))
            })
            // A class field needs the same absent-tag decoding as a record only
            // when the checked program can delete that exact storage slot.
            .chain(
                checked
                    .references
                    .optional_deletes
                    .values()
                    .flatten()
                    .map(|target| (target.shape, h::FieldId(target.field))),
            )
            .collect(),
        required_fields: checked
            .object_facts
            .required_field_reads
            .iter()
            .map(|((shape, field), name)| ((*shape, h::FieldId(*field)), name.clone()))
            .collect(),
        unmarked_required_fields: checked
            .object_facts
            .asserted_field_reads
            .iter()
            .filter(|(site, _)| !b.marked_record_reads.contains(site))
            .map(|(_, (shape, field))| (*shape, h::FieldId(*field)))
            .collect(),
        views,
        array_layouts: checked.object_facts.tuple_shapes.clone(),
        function_views: checked
            .view_facts
            .function_members
            .keys()
            .copied()
            .collect(),
        instance_copies: Default::default(),
        headers,
        valued: checked
            .view_facts
            .valued
            .iter()
            .map(|(shape, valued)| {
                let check::variants::TagLiteral::Boolean(own) = valued.own else {
                    unreachable!("only a Boolean discriminator has a valued layout");
                };
                (
                    *shape,
                    h::ValuedHeaders {
                        field: h::FieldId(valued.field),
                        own,
                    },
                )
            })
            .collect(),
        shapes,
        persistent,
        constructors: objects.constructors.iter().map(|(s, c)| (*s, *c)).collect(),
        json_this: std::mem::take(&mut b.json_this),
        super_calls: checked
            .object_facts
            .super_receivers
            .iter()
            .map(|offset| offset.0)
            .collect(),
        constructor_methods: Default::default(),
        statics: statics
            .iter()
            .map(|(class, members)| {
                let mut own = h::StaticClass {
                    base: checked.object_facts.static_extends.get(class).copied(),
                    ..h::StaticClass::default()
                };
                for slot in members {
                    match slot {
                        StaticSlot::Field(name, identity) => {
                            if let Some(binding) = b.modules.get(identity) {
                                own.fields.push((name.clone(), binding.id));
                            }
                        }
                        StaticSlot::Method(name, function) => {
                            own.methods.push((name.clone(), *function));
                        }
                        StaticSlot::Accessor(name, function) => {
                            own.methods.push((name.clone(), *function));
                            own.accessors.insert(*function);
                        }
                    }
                }
                (*class, own)
            })
            .collect(),
        static_this: checked
            .references
            .static_this_receivers
            .iter()
            .map(|(offset, class)| (offset.0, *class))
            .collect(),
        static_initializer_this: checked
            .references
            .static_initializer_this
            .iter()
            .map(|offset| offset.0)
            .collect(),
        static_this_tests: std::mem::take(&mut b.static_this_tests),
        static_super: checked
            .references
            .static_super_receivers
            .iter()
            .map(|(offset, class)| (offset.0, *class))
            .collect(),
        static_receivers: checked
            .project_calls
            .static_call_receivers
            .iter()
            .map(|(site, class)| (site.start(), *class))
            .collect(),
        // A getter or setter is called where its property is accessed, so its call starts where
        // the access does.
        static_accessor_receivers: checked
            .project_calls
            .static_accessor_receivers
            .iter()
            .map(|(site, class)| (site.start(), *class))
            .collect(),
        static_field_reads: checked
            .references
            .static_field_reads
            .iter()
            .map(|(offset, class)| (offset.0, *class))
            .collect(),
        static_field_writes: checked
            .references
            .static_field_writes
            .iter()
            .map(|(offset, class)| (offset.0, *class))
            .collect(),
        static_copies: HashMap::default(),
        classes,
    })
}

/// Whether some call can make an array of the program shorter.
fn arrays_may_shrink(checked: &check::CheckedSource) -> bool {
    !checked.host_calls.array_pop_calls.is_empty()
        || !checked.host_calls.array_shift_calls.is_empty()
        || !checked.host_calls.array_splice_calls.is_empty()
        || !checked.host_calls.array_length_clears.is_empty()
}

// A caller can name any actual omitted wrapper; only the public warning is one per
// method. Project warnings after the ABI has consumed the exact per-wrapper receipts.
fn project_omission_warnings(unexported_methods: &mut Vec<h::UnexportedMethod>) {
    unexported_methods.sort_by_key(|method| method.identity);
    unexported_methods.dedup_by_key(|method| method.identity);
}

#[allow(clippy::too_many_arguments)]
fn plan_all_exports(
    options: &CompileOptions<'_>,
    b: &mut Builder<'_>,
    checked: &check::CheckedSource,
    exports: &[catalog::ExportedMethod],
    functions: &mut HashMap<h::FunctionId, h::Function>,
    refused: &HashSet<h::FunctionId>,
    owned: &HashSet<h::FunctionId>,
    unexported: Vec<h::UnexportedMethod>,
) -> Result<ExportPlan> {
    let mut all_exports = exports.to_vec();
    all_exports.extend(b.install_owner_reference_dispatch(functions)?);
    plan_exports(
        options,
        checked,
        &all_exports,
        functions,
        refused,
        owned,
        unexported,
    )
}

fn ready_own_fields(
    b: &mut Builder<'_>,
    fields: &[catalog::Field<'_, '_>],
) -> Result<(Vec<h::Field>, HashSet<h::FieldId>)> {
    b.module_initializer = true;
    let mut initialized = HashSet::default();
    let own = fields
        .iter()
        .map(|f| {
            let field = own_field(f, b)?;
            if f.declaration_initialized {
                initialized.insert(field.identity);
            }
            Ok(field)
        })
        .collect::<Result<Vec<_>>>()?;
    b.module_initializer = false;
    Ok((own, initialized))
}

/// Only the selected behaviour's authenticated field roots belong to this program.
fn early_owner_fields(
    checked: &check::CheckedSource,
    shape: h::ShapeId,
) -> HashMap<h::FieldId, check::EarlyOwnerField> {
    checked
        .erased
        .early_owner_fields
        .iter()
        .filter_map(|(&field, &root)| (root.owner == shape).then_some((field, root)))
        .collect()
}

/// The source catalog's exact registered private methods that actually survived lowering.
fn private_instance_methods(
    methods: &HashMap<h::FunctionId, catalog::Callable<'_, '_>>,
    functions: &HashMap<h::FunctionId, h::Function>,
) -> HashSet<h::FunctionId> {
    methods
        .iter()
        .filter_map(|(&id, method)| {
            (method.private_instance_method && functions.contains_key(&id)).then_some(id)
        })
        .collect()
}

fn has_empty_thenable_fulfillment(checked: &check::CheckedSource) -> bool {
    let host = &checked.host_calls;
    host.thenable_resolves.values().any(|target| target.empty_fulfillment)
        || host.executor_adoptions.values().any(|adoption| {
            matches!(adoption, check::Adoption::Thenable(target) if target.empty_fulfillment)
        })
}

fn deferred_reason_bindings(
    b: &mut Builder<'_>,
    checked: &check::CheckedSource,
) -> Result<HashMap<h::BindingId, h::ValueType>> {
    typeudon_hir::ensure_supported!(
        b.deferred_reason_claims.len() == checked.deferred_reason_claims.len(),
        "a deferred rejection reason claim lacks its exact lowered handler occurrence"
    );
    let deferred_reason_claims = std::mem::take(&mut b.deferred_reason_claims)
        .into_values()
        .collect::<HashMap<_, _>>();
    typeudon_hir::ensure_supported!(
        deferred_reason_claims.len() == checked.deferred_reason_claims.len(),
        "two deferred rejection reason claims acquired the same handler binding"
    );
    Ok(deferred_reason_claims)
}

#[allow(clippy::too_many_arguments)]
fn assemble(
    catalog: ClassCatalog<'_, '_>,
    checked: &check::CheckedSource,
    entries: EntryPoints<'_>,
    options: &CompileOptions<'_>,
    generated: &crate::tsnormalize::Bindings,
    class: OwnClass<'_>,
    refused: &HashSet<h::FunctionId>,
    owned: &HashSet<h::FunctionId>,
    stage: &dyn PostLowering,
) -> Result<(h::Program, Verdict)> {
    let class_name = class.name;
    let ClassCatalog {
        methods,
        fields,
        modules,
        objects,
        statics,
        ..
    } = catalog;
    let mut b = new_builder(catalog, checked, &entries, options, generated, class);
    let EntryPoints {
        start,
        events,
        exports,
        unexported,
        construct,
        below_body,
        construct_assigned,
        asserted,
        number_text,
        number_integer_text,
        number_fixed,
        number_exponential,
        number_precision,
        number_radix,
        bigint_radix,
        bigint_helpers,
        string_chars,
        number_parse,
        number_from_string,
        ..
    } = entries;
    let mut module_values = lower_modules(&mut b, checked, modules)?;
    let never_parameters: HashSet<_> = methods
        .iter()
        .filter(|(_, method)| method.signature.parameters.iter().any(|p| p.never))
        .map(|(id, _)| *id)
        .collect();
    let mut functions = lower_methods(&mut b, checked, methods, objects, &construct)?;
    // The initializers of the behaviour's own fields and objects, and of ready objects, are in
    // no function, so their temporaries are variables of the module.
    b.module_initializer = true;
    let mut shapes = ready_shapes(&mut b, objects)?;
    b.current_shape = None;
    b.scopes.truncate(1);
    let mut persistent: Vec<h::PersistentObject> = objects
        .persistent
        .iter()
        .map(|f| own_object(f, &mut b))
        .collect::<Result<_>>()?;
    b.module_initializer = false;
    let mut event_fields = Vec::new();
    let entries = start
        .map(|start| (h::Event::START, start))
        .into_iter()
        .chain(events.iter().copied())
        .map(|(event, method)| {
            let method = h::FunctionId(method);
            let arguments = functions[&method].parameters.len();
            // An `async` handler gets a wrapper too: the entry starts it and drops the
            // Promise, so a rejection is reported as any other unhandled one.
            let waits = functions[&method].is_async;
            if arguments == 0 && !event.returns_value() && !waits {
                return Ok(h::Entry {
                    method,
                    label: h::EntryLabel::Event(event),
                });
            }
            let wrapper = event_wrapper(&mut b, event, &functions[&method], &mut event_fields)?;
            let id = wrapper.id;
            functions.insert(id, wrapper);
            Ok(h::Entry {
                method: id,
                label: h::EntryLabel::Event(event),
            })
        })
        .collect::<Result<Vec<_>>>()?;
    let mut entries = entries;
    let (mut own_fields, mut declaration_initialized) = ready_own_fields(&mut b, fields)?;
    b.declare_module_temporaries(&mut module_values, oxc_span::SPAN);
    let ExportPlan {
        proven,
        refused_interfaces,
        unexported: mut unexported_methods,
        result_tree_candidates,
        copy_candidates,
        owners,
    } = plan_all_exports(
        options,
        &mut b,
        checked,
        exports,
        &mut functions,
        refused,
        owned,
        unexported,
    )?;
    let exports = &proven[..];
    let async_root = add_async_domain(&b, exports, &mut event_fields)?;
    let (export_wrappers, export_roots, notification, export_names, transfers) =
        add_export_entries(
            &mut b,
            options,
            exports,
            async_root,
            &mut functions,
            &mut event_fields,
            &mut entries,
        )?;
    add_sync_mirrors(
        &mut b,
        fields,
        &mut functions,
        &mut event_fields,
        &mut entries,
    )?;
    guard_constructor(
        &mut b,
        &construct,
        notification,
        &mut functions,
        &mut event_fields,
        &entries,
    )?;
    // The declaration's own identity, which a program that holds this behaviour compares before it
    // writes a variable under a name this layout gives.
    let behaviour_export_abi = behaviour_export_abi(
        checked,
        options,
        class_name,
        &functions,
        exports,
        ExportProofs {
            owners: &owners,
            transfers: &transfers,
            refused_interfaces,
            omitted_methods: &unexported_methods,
        },
        &mut event_fields,
    )?;
    project_omission_warnings(&mut unexported_methods);
    let idle = add_peer_idle_entry(exports, &mut functions, &mut entries)?;
    let first = entries
        .iter()
        .find(|entry| {
            idle == Some(entry.method)
                || match &entry.label {
                    h::EntryLabel::Event(_) => true,
                    label => exports
                        .iter()
                        .any(|export| export.selectable() && export.label == label.name()),
                }
        })
        .context("a program needs an entry that can be raised without arguments")?
        .label
        .clone();
    for call in std::mem::take(&mut b.behaviour_calls).into_values() {
        let id = call.function.id;
        typeudon_hir::ensure_supported!(
            !functions.contains_key(&id),
            "a deferred callable identity overlaps an existing function"
        );
        functions.insert(id, call.function);
    }
    tag_json_records(
        &mut b,
        &mut shapes,
        &mut module_values,
        &mut own_fields,
        &mut event_fields,
        &mut persistent,
        &mut functions,
    )?;
    // A binding holds its class's layout whether or not anything constructs the class or reads a
    // member of it. Why here and not from what the checker saw: a specialised copy of a generic
    // function binds classes its written types do not name. Nothing reads a member of a class
    // that reaches here without a shape, so the shape has no fields.
    for shape in std::mem::take(&mut b.bound_shapes) {
        shapes.entry(shape).or_default();
    }
    let program_objects = program_objects(
        &mut b, checked, objects, statics, shapes, persistent, &functions,
    )?;
    let mut program = h::Program {
        demands: std::mem::take(&mut b.demands),
        absent_exprs: std::mem::take(&mut b.absent_exprs),
        permutation_stores: std::mem::take(&mut b.permutation_stores),
        checked_direct_calls: std::mem::take(&mut b.checked_direct_calls),
        present_exprs: std::mem::take(&mut b.present_exprs),
        asserted_reads: std::mem::take(&mut b.asserted_reads),
        filled_reads: std::mem::take(&mut b.filled_reads),
        captured_narrowed_reads: std::mem::take(&mut b.captured_narrowed_reads),
        capture_creations: std::mem::take(&mut b.capture_creations),
        capture_parameters: std::mem::take(&mut b.capture_parameters),
        source_parameters: std::mem::take(&mut b.source_parameters),
        written_calls: std::mem::take(&mut b.written_calls),
        narrowed_field_reads: std::mem::take(&mut b.narrowed_field_reads),
        literals: std::mem::take(&mut b.literals),
        tested_types: std::mem::take(&mut b.tested_types),
        unity_reads: std::mem::take(&mut b.unity_reads),
        captured_unity_reads: std::mem::take(&mut b.captured_unity_reads),
        read_references: std::mem::take(&mut b.read_references),
        suspensions: std::mem::take(&mut b.suspensions),
        resumed_functions: checked.resumed_functions.clone(),
        sliced_callees: Default::default(),
        tuple_rows: std::mem::take(&mut b.tuple_rows),
        operand_types: std::mem::take(&mut b.operand_types),
        target_types: std::mem::take(&mut b.target_types),
        number_text,
        number_integer_text,
        implicit_number_text: false,
        number_helpers: Default::default(),
        number_fixed,
        number_exponential,
        number_precision,
        number_radix,
        bigint_radix,
        bigint_helpers,
        string_chars,
        number_parse,
        number_from_string,
        behaviour_call_helpers: std::mem::take(&mut b.behaviour_call_helpers),
        behaviour_call_abis: std::mem::take(&mut b.behaviour_call_abis),
        handover_candidates: std::mem::take(&mut b.handover_candidates),
        behaviour_export_abi,
        export_names,
        authored_raises: std::mem::take(&mut b.authored_raises),
        behaviour_wiring_fields: wiring_fields(fields),
        checked_results: std::mem::take(&mut b.checked_results),
        number_of_bigint: !checked.host_calls.number_of_bigint_calls.is_empty()
            || !checked.host_calls.bigint_udon_int_casts.is_empty(),
        behaviour_sync_mode: None,
        behaviour_namespace: None,
        sub_behaviour: class.sub_behaviour,
        unexported_methods,
        private_instance_methods: private_instance_methods(methods, &functions),
        arrays_may_shrink: arrays_may_shrink(checked),
        declares_conversion_members: checked.object_facts.declares_conversion_members,
        functions,
        fields: program_fields(fields, own_fields, event_fields)?,
        modules: module_values,
        module_origins: module_origins(&b),
        objects: program_objects,
        entries,
        selection: entry_selection(options, class_name, start.is_some(), &first),
    };
    // A receipt belongs only to the selected catalog field converted above. If a
    // synthetic or aliased field ever repeats its identity, no readiness follows.
    let mut seen = HashSet::default();
    for field in &program.fields {
        if !seen.insert(field.identity) {
            declaration_initialized.remove(&field.identity);
        }
    }
    let mut pending = Pending {
        adopted_empty_fulfillment: has_empty_thenable_fulfillment(checked),
        deferred_reason_claims: deferred_reason_bindings(&mut b, checked)?,
        construct,
        receiver_initializers: std::mem::take(&mut b.receiver_initializers),
        declaration_initialized,
        early_owner_fields: early_owner_fields(checked, class.shape),
        ordinary_constructors: generated.ordinary_constructors.clone(),
        below_body,
        construct_assigned,
        asserted,
        result_tree_candidates,
        copy_candidates,
        export_wrappers,
        export_roots,
        never_parameters,
        unreferenced_methods: checked.project_calls.unreferenced_methods.clone(),
        assumed_ends: std::mem::take(&mut b.assumed_ends),
        function_dispatches: generated.dispatches.clone(),
        rest_parameters: b.rest_parameters.keys().copied().collect(),
        never_bindings: std::mem::take(&mut b.never_bindings),
        nonreturning_calls: std::mem::take(&mut b.nonreturning_calls),
        list_callback_loops: std::mem::take(&mut b.list_callback_loops),
        sort_loops: std::mem::take(&mut b.sort_loops),
        sort_comparisons: std::mem::take(&mut b.sort_comparisons),
        next_stmt: b.next_stmt,
        next_expr: b.next_expr,
    };
    stage.prepare(&mut program, &mut pending)?;
    finish_deferred_record_orders(&mut b, &mut program, &mut pending, stage)?;
    let verdict = stage.finish(&mut program, pending)?;
    Ok((program, verdict))
}

/// The entry a consumer invokes. It is not a constant `Start`: a program that answers only other
/// events exports no `_start`.
fn entry_selection(
    options: &CompileOptions<'_>,
    class_name: &str,
    has_start: bool,
    first: &h::EntryLabel,
) -> crate::hir::EntrySelection {
    let (method_name, entry_point) = if has_start {
        (
            options.method_name.unwrap_or("Start"),
            h::Event::START.label(),
        )
    } else {
        (first.method_name(), first.name())
    };
    crate::hir::EntrySelection {
        class_name: class_name.into(),
        method_name: method_name.into(),
        entry_point: entry_point.into(),
        observe_return: options.observe_return,
        optimize: options.optimize,
    }
}

fn finish_deferred_record_orders(
    b: &mut Builder<'_>,
    program: &mut h::Program,
    pending: &mut Pending,
    stage: &dyn PostLowering,
) -> Result<()> {
    if !b.pending_keys.is_empty() || !b.pending_json.is_empty() {
        let mut next = typeudon_hir_passes::split_entries::Next::after(program);
        b.next_binding = b.next_binding.max(next.next_binding()?);
        b.next_expr = b.next_expr.max(next.expression()?.0);
        b.next_stmt = b.next_stmt.max(next.statement_id()?.0);
        let key_requests = b.key_order_requests();
        let json_requests = b.json_order_requests();
        let mut requests = key_requests.clone();
        requests.extend(json_requests);
        let proofs = match stage.resolve_record_orders(program, &requests) {
            Ok(proofs) => proofs,
            Err(_) => {
                let fallback = b
                    .pending_keys
                    .first()
                    .map(|pending| pending.fallback().to_owned())
                    .or_else(|| {
                        b.pending_json
                            .first()
                            .map(|pending| pending.fallback().to_owned())
                    })
                    .unwrap_or_else(|| {
                        "the record key order is not proven at this observation".to_owned()
                    });
                return Err(typeudon_hir::Unsupported::reject(fallback));
            }
        };
        if proofs.len() != requests.len() {
            return Err(typeudon_hir::Unsupported::reject(
                "deferred record observations require one proof each",
            ));
        }
        let (key_proofs, json_proofs) = proofs.split_at(key_requests.len());
        b.finish_key_queries(&mut *program, key_proofs)?;
        b.finish_json_writers(&mut *program, json_proofs)?;
        pending.advance_ids(program)?;
        b.next_expr = b.next_expr.max(pending.next_expr);
        b.next_stmt = b.next_stmt.max(pending.next_stmt);
    }
    // A writer can request the order of a nested instance. Resolve calls only
    // after preparation, using the same program that owns the field identities.
    if !b.json_constructed.is_empty() {
        let quiet = stage.constructor_values(program);
        for order in std::mem::take(&mut b.json_constructed) {
            order.prove(&program.functions, &quiet)?;
        }
    }
    Ok(())
}

fn program_fields(
    fields: &[catalog::Field<'_, '_>],
    own_fields: Vec<h::Field>,
    event_fields: Vec<h::Field>,
) -> Result<Vec<h::Field>> {
    typeudon_hir::ensure_supported!(
        fields.iter().filter(|f| f.owner.is_some()).count() <= 1,
        "a behaviour class has at most one @Owner field"
    );
    Ok(own_fields.into_iter().chain(event_fields).collect())
}

/// The fields a scene can wire, which are the serialized ones.
fn wiring_fields(fields: &[catalog::Field<'_, '_>]) -> HashSet<h::FieldId> {
    fields
        .iter()
        .filter(|field| field.serialized_name.is_some())
        .map(|field| h::FieldId(field.identity))
        .collect()
}

fn sync_wrapper(
    b: &mut Builder<'_>,
    id: h::FunctionId,
    handler: Option<h::FunctionId>,
    mirrors: &[(h::FieldId, h::FieldId, h::NativeArrayKind)],
    outgoing: bool,
) -> h::Function {
    let origin = h::Origin { start: 0, end: 0 };
    let mut statements = Vec::new();
    let mut expr = |kind| {
        let id = h::ExprId(b.next_expr);
        b.next_expr += 1;
        h::Expr { id, origin, kind }
    };
    let mut kinds = Vec::new();
    if outgoing && let Some(function) = handler {
        kinds.push((
            None,
            h::ExprKind::Call {
                target: h::CallTarget::Project {
                    function,
                    kind: h::CallableKind::InstanceMethod,
                    shape: None,
                },
                receiver: None,
                arguments: vec![],
            },
        ));
    }
    for &(source, mirror, kind) in mirrors {
        let nullable = kind == h::NativeArrayKind::String;
        let (from, to, target) = if outgoing {
            (
                source,
                mirror,
                if nullable {
                    h::NewTarget::NativeArrayOfNulls
                } else {
                    h::NewTarget::NativeArray(kind)
                },
            )
        } else {
            (
                mirror,
                source,
                if nullable {
                    h::NewTarget::ArrayFromNativeNulls
                } else {
                    h::NewTarget::ArrayFromNative(kind)
                },
            )
        };
        let test = if outgoing {
            None
        } else {
            let field = expr(h::ExprKind::Get {
                target: h::FieldTarget::Behavior(mirror),
                receiver: None,
            });
            let null = expr(h::ExprKind::Literal(h::Literal::Null));
            Some(expr(h::ExprKind::Binary {
                operator: h::BinaryOperator::StrictInequality,
                left: Box::new(field),
                right: Box::new(null),
            }))
        };
        let get = expr(h::ExprKind::Get {
            target: h::FieldTarget::Behavior(from),
            receiver: None,
        });
        let copy = expr(h::ExprKind::New {
            target,
            arguments: vec![get],
        });
        kinds.push((
            test,
            h::ExprKind::Assign {
                operator: h::AssignmentOperator::Assign,
                target: h::Place::Field {
                    target: h::FieldTarget::Behavior(to),
                    receiver: None,
                },
                value: Box::new(copy),
            },
        ));
    }
    if !outgoing && let Some(function) = handler {
        kinds.push((
            None,
            h::ExprKind::Call {
                target: h::CallTarget::Project {
                    function,
                    kind: h::CallableKind::InstanceMethod,
                    shape: None,
                },
                receiver: None,
                arguments: vec![],
            },
        ));
    }
    for (test, kind) in kinds {
        let value = expr(kind);
        let id = h::StmtId(b.next_stmt);
        b.next_stmt += 1;
        let statement = h::Stmt {
            id,
            origin,
            kind: h::StmtKind::Eval(value),
        };
        if let Some(test) = test {
            let id = h::StmtId(b.next_stmt);
            b.next_stmt += 1;
            statements.push(h::Stmt {
                id,
                origin,
                kind: h::StmtKind::If {
                    test,
                    yes: Box::new(statement),
                    no: None,
                },
            });
        } else {
            statements.push(statement);
        }
    }
    h::Function {
        id,
        is_async: false,
        kind: h::CallableKind::InstanceMethod,
        parameters: vec![],
        return_kind: h::ReturnKind::Void,
        body: h::Block {
            bindings: vec![],
            statements,
        },
        object_shape: None,
        object_fields: None,
        default_locals: Vec::new(),
        never: false,
    }
}

/// The heap symbol from which the VRChat host reads the result of an event that has one.
const EVENT_RESULT_SYMBOL: &str = "__returnValue";

/// An entry for an event whose handler declares the event's arguments. The host writes each
/// argument into a heap symbol before running the event, so the entry reads them from fields that
/// carry those symbols and calls the handler. Fields are state the host may change between
/// entries, which is how every analysis already treats them; a parameter of an entry function would
/// instead be a caller-less input that each analysis must learn about. Wrapper and field
/// identities count down from the top of the id space, which source offsets never reach.
fn event_wrapper(
    b: &mut Builder<'_>,
    event: h::Event,
    handler: &h::Function,
    fields: &mut Vec<h::Field>,
) -> Result<h::Function> {
    let handler_id = handler.id;
    let origin = h::Origin {
        start: handler_id.0,
        end: handler_id.0,
    };
    let mut arguments = Vec::new();
    for ((symbol, argument), parameter) in event.arguments().zip(&handler.parameters) {
        // A primitive is delivered in the event's own kind; a host object keeps the handler
        // parameter's class, which the compatibility check has shown to be the event's.
        let (kind, ty, initializer) = match (argument, parameter.ty.payload) {
            // Anything that writes the variable can leave a string null, so the field is nullable
            // and the handler reads the empty string for it, as an exported method's string does.
            ("System.String", _) => {
                let (ty, initializer, _) =
                    catalog::carried(h::ValueType::plain(h::ScalarKind::String))
                        .context("a string is always carried by one variable")?;
                (Some(h::ScalarKind::String), ty, initializer)
            }
            ("System.Boolean", _) => scalar_argument(h::ScalarKind::Boolean),
            ("System.Int32", _) => scalar_argument(h::ScalarKind::UdonInt),
            ("System.Single", _) => scalar_argument(h::ScalarKind::Single),
            (_, Some(h::PayloadKind::Native(h::NativeKind::External(_)))) => {
                (None, parameter.ty, h::FieldInitializer::Null)
            }
            _ => typeudon_hir::bail_unsupported!("event argument type {argument} is not delivered"),
        };
        let identity = h::FieldId(u32::MAX - u32::try_from(fields.len())?);
        fields.push(h::Field {
            identity,
            serialized_name: Some(symbol),
            sub_behaviour: None,
            owner: None,
            references: Vec::new(),
            string_choices: None,
            sync_mode: None,
            ty,
            initializer,
            mutable: true,
        });
        let mut argument = h::Expr {
            id: h::ExprId(b.next_expr),
            origin,
            kind: h::ExprKind::Get {
                target: h::FieldTarget::Behavior(identity),
                receiver: None,
            },
        };
        b.next_expr += 1;
        // A Single does not fit a `number` parameter as it is; unary plus is the language's own
        // conversion to a number, and widening a Single to a double is exact.
        if kind == Some(h::ScalarKind::Single)
            && parameter.ty.payload == Some(h::PayloadKind::Scalar(h::ScalarKind::Number))
        {
            argument = h::Expr {
                id: h::ExprId(b.next_expr),
                origin,
                kind: h::ExprKind::Unary {
                    operator: h::UnaryOperator::UnaryPlus,
                    argument: Box::new(argument),
                },
            };
            b.next_expr += 1;
        }
        if kind == Some(h::ScalarKind::String) {
            let fallback = h::Expr {
                id: h::ExprId(b.next_expr),
                origin,
                kind: h::ExprKind::Literal(h::Literal::String(String::new())),
            };
            b.next_expr += 1;
            argument = h::Expr {
                id: h::ExprId(b.next_expr),
                origin,
                kind: h::ExprKind::Logical {
                    operator: h::LogicalOperator::Coalesce,
                    left: Box::new(argument),
                    right: Box::new(fallback),
                },
            };
            b.next_expr += 1;
        }
        arguments.push(argument);
    }
    let call = h::Expr {
        id: h::ExprId(b.next_expr),
        origin,
        kind: h::ExprKind::Call {
            target: h::CallTarget::Project {
                function: handler_id,
                kind: h::CallableKind::InstanceMethod,
                shape: None,
            },
            receiver: None,
            arguments,
        },
    };
    b.next_expr += 1;
    // The Promise of an `async` handler is taken and dropped: the host does not wait for the
    // event, and the Promise `then` derives has no handler, so a rejection is reported as any
    // other unhandled one.
    let call = if !handler.is_async {
        call
    } else {
        b.expr_of(
            origin,
            h::ExprKind::PromiseThen {
                promise: Box::new(call),
                // Why one that does nothing: `then` is lowered only with a fulfillment handler.
                fulfilled: Some(Box::new(h::PromiseHandler {
                    parameters: Vec::new(),
                    captures: Vec::new(),
                    snapshots: Vec::new(),
                    captures_caught: Vec::new(),
                    captures_this: false,
                    thenable_free_source: false,
                    return_kind: h::ReturnKind::Void,
                    asynchronous: None,
                    body: h::PromiseHandlerBody::Block(h::Block {
                        bindings: Vec::new(),
                        statements: Vec::new(),
                    }),
                })),
                rejected: None,
            },
        )
    };
    // The host reads the result of an event such as `OnOwnershipRequest` from `__returnValue`
    // after the event ran, so the entry copies the handler's result there.
    let mut reset_statement = None;
    let call = if event.returns_value() {
        let identity = h::FieldId(u32::MAX - u32::try_from(fields.len())?);
        fields.push(h::Field {
            identity,
            serialized_name: Some(EVENT_RESULT_SYMBOL.to_owned()),
            sub_behaviour: None,
            owner: None,
            references: Vec::new(),
            string_choices: None,
            sync_mode: None,
            ty: h::ValueType::plain(h::ScalarKind::Boolean),
            initializer: h::FieldInitializer::ScalarLiteral(
                h::ScalarKind::Boolean,
                h::ScalarKind::Boolean.default_initializer(),
            ),
            mutable: true,
        });
        // A handler that throws leaves the symbol as it is, so each entry first denies; an earlier
        // approval must not be read as this request's answer.
        let deny = h::Expr {
            id: h::ExprId(b.next_expr),
            origin,
            kind: h::ExprKind::Literal(h::Literal::Boolean(false)),
        };
        b.next_expr += 1;
        let reset = h::Expr {
            id: h::ExprId(b.next_expr),
            origin,
            kind: h::ExprKind::Assign {
                operator: h::AssignmentOperator::Assign,
                target: h::Place::Field {
                    target: h::FieldTarget::Behavior(identity),
                    receiver: None,
                },
                value: Box::new(deny),
            },
        };
        b.next_expr += 1;
        reset_statement = Some(h::Stmt {
            id: h::StmtId(b.next_stmt),
            origin,
            kind: h::StmtKind::Eval(reset),
        });
        b.next_stmt += 1;
        let assign = h::Expr {
            id: h::ExprId(b.next_expr),
            origin,
            kind: h::ExprKind::Assign {
                operator: h::AssignmentOperator::Assign,
                target: h::Place::Field {
                    target: h::FieldTarget::Behavior(identity),
                    receiver: None,
                },
                value: Box::new(call),
            },
        };
        b.next_expr += 1;
        assign
    } else {
        call
    };
    let statement = h::Stmt {
        id: h::StmtId(b.next_stmt),
        origin,
        kind: h::StmtKind::Eval(call),
    };
    b.next_stmt += 1;
    Ok(h::Function {
        id: h::FunctionId(u32::MAX - u32::from(event.index())),
        is_async: false,
        kind: h::CallableKind::InstanceMethod,
        parameters: Vec::new(),
        return_kind: h::ReturnKind::Void,
        body: h::Block {
            bindings: Vec::new(),
            statements: reset_statement.into_iter().chain([statement]).collect(),
        },
        object_shape: None,
        object_fields: None,
        default_locals: Vec::new(),
        never: false,
    })
}

/// The layout each exported parameter of wire type `wire_types` is copied in.
fn parameter_layouts(
    options: &CompileOptions<'_>,
    b: &Builder<'_>,
    wire_types: &[h::ValueType],
) -> Result<Vec<record_arguments::Layout>> {
    wire_types
        .iter()
        .copied()
        .map(|ty| {
            export_layout(options, &b.checked.object_facts, ty)
                .context("an export candidate has a value one variable cannot carry")
        })
        .collect()
}

/// Evaluate the underlying method once before testing or copying its result.
fn declare_copied_result(
    b: &mut Builder<'_>,
    origin: h::Origin,
    (bindings, statements): (&mut Vec<h::Binding>, &mut Vec<h::Stmt>),
    call: h::Expr,
    ty: h::ValueType,
) -> h::BindingId {
    let returned = b.binding("returned", ty, false);
    bindings.push(returned.clone());
    let id = returned.id;
    statements.push(b.statement_of(
        origin,
        h::StmtKind::Declare(vec![h::Declaration {
            binding: returned,
            initializer: call,
        }]),
    ));
    id
}

/// Shared outer absence envelope: payload is built only for a present result.
/// Publish presence last, and clear it on every normal null completion.
#[allow(clippy::too_many_arguments)]
fn write_present_result(
    b: &mut Builder<'_>,
    field_for: &mut impl FnMut(&str, h::ValueType, h::FieldInitializer) -> Result<h::FieldId>,
    expression: &impl Fn(&mut Builder<'_>, h::ExprKind) -> h::Expr,
    origin: h::Origin,
    symbol: &str,
    returned: h::BindingId,
    mut prelude: Prelude,
    statements: &mut Vec<h::Stmt>,
) -> Result<()> {
    let presence = field_for(
        &record_arguments::result_presence_variable(symbol),
        h::ValueType::plain(h::ScalarKind::Boolean),
        h::FieldInitializer::ScalarLiteral(
            h::ScalarKind::Boolean,
            h::ScalarKind::Boolean.default_initializer(),
        ),
    )?;
    let write_presence = |b: &mut Builder<'_>, present| {
        let value = expression(b, h::ExprKind::Literal(h::Literal::Boolean(present)));
        let assign = expression(
            b,
            h::ExprKind::Assign {
                operator: h::AssignmentOperator::Assign,
                target: h::Place::Field {
                    target: h::FieldTarget::Behavior(presence),
                    receiver: None,
                },
                value: Box::new(value),
            },
        );
        b.statement_of(origin, h::StmtKind::Eval(assign))
    };
    prelude.statements.push(write_presence(b, true));
    let value = expression(b, h::ExprKind::Local(returned));
    let null = expression(b, h::ExprKind::Literal(h::Literal::Null));
    let test = expression(
        b,
        h::ExprKind::Binary {
            operator: h::BinaryOperator::StrictInequality,
            left: Box::new(value),
            right: Box::new(null),
        },
    );
    let yes = b.statement_of(
        origin,
        h::StmtKind::Block(h::Block {
            bindings: prelude.bindings,
            statements: prelude.statements,
        }),
    );
    // The caller does not read the payload of an absent result, even when
    // the last call left present data in the same variables.
    let no = write_presence(b, false);
    statements.push(b.statement_of(
        origin,
        h::StmtKind::If {
            test,
            yes: Box::new(yes),
            no: Some(Box::new(no)),
        },
    ));
    Ok(())
}

/// Copies the array that the callee returned out into the two fixed arrays of the result.
#[allow(clippy::too_many_arguments)]
fn copy_out_array(
    b: &mut Builder<'_>,
    field_for: &mut impl FnMut(&str, h::ValueType, h::FieldInitializer) -> Result<h::FieldId>,
    expression: &impl Fn(&mut Builder<'_>, h::ExprKind) -> h::Expr,
    origin: h::Origin,
    export: &catalog::ExportedMethod,
    (bindings, statements): (&mut Vec<h::Binding>, &mut Vec<h::Stmt>),
    call: h::Expr,
    kind: catalog::CarriedArray,
    ty: h::ValueType,
    wrapper: h::FunctionId,
) -> Result<Option<h::ScalarArrayResult>> {
    let symbol = export
        .result
        .as_deref()
        .context("a method that returns an array has a result variable")?;
    let initializer = call.id;
    let handler = h::actions::explicit_project_call(&call);
    let returned = declare_copied_result(b, origin, (bindings, statements), call, ty);
    let mut present_writes = ty.null.then(Vec::new);
    let start = statements.len();
    for (variable, ty, target) in [
        (symbol.to_owned(), kind.wire(), kind.result_target()),
        (
            format!("{symbol}{}", catalog::ELEMENTS_SUFFIX),
            kind.presence_wire(),
            kind.presence_target(),
        ),
    ] {
        let identity = field_for(&variable, ty, h::FieldInitializer::Null)?;
        let array = expression(b, h::ExprKind::Local(returned));
        let copy = expression(
            b,
            h::ExprKind::New {
                target,
                arguments: vec![array],
            },
        );
        let assign = expression(
            b,
            h::ExprKind::Assign {
                operator: h::AssignmentOperator::Assign,
                target: h::Place::Field {
                    target: h::FieldTarget::Behavior(identity),
                    receiver: None,
                },
                value: Box::new(copy),
            },
        );
        let statement = h::Stmt {
            id: h::StmtId(b.next_stmt),
            origin,
            kind: h::StmtKind::Eval(assign),
        };
        b.next_stmt += 1;
        if let Some(writes) = &mut present_writes {
            writes.push(statement);
        } else {
            statements.push(statement);
        }
    }
    if let Some(writes) = present_writes {
        write_present_result(
            b,
            field_for,
            expression,
            origin,
            symbol,
            returned,
            Prelude {
                bindings: Vec::new(),
                statements: writes,
            },
            statements,
        )?;
    }
    let pairs: Vec<_> = h::behaviour_result::published_scalar_pairs(&statements[start..])
        .into_iter()
        .map(|pair| pair.receipt)
        .collect();
    Ok(match (ty.nullable(), kind, handler) {
        (false, catalog::CarriedArray::Scalars(_), Some(handler)) if pairs.len() == 1 => {
            Some(h::ScalarArrayResult {
                wrapper,
                handler,
                initializer,
                binding: returned,
                direct: true,
                pairs,
            })
        }
        _ => None,
    })
}

/// Copies the value that the callee returned out into the variables of its layout, the same ones
/// a parameter of the type would have, under the result's name.
#[allow(clippy::too_many_arguments)]
fn copy_out_value<'source>(
    b: &mut Builder<'source>,
    field_for: &mut impl FnMut(&str, h::ValueType, h::FieldInitializer) -> Result<h::FieldId>,
    expression: &impl Fn(&mut Builder<'_>, h::ExprKind) -> h::Expr,
    origin: h::Origin,
    export: &catalog::ExportedMethod,
    (bindings, statements): (&mut Vec<h::Binding>, &mut Vec<h::Stmt>),
    call: h::Expr,
    result: &record_arguments::ResultLayout,
    ty: h::ValueType,
    wrapper: h::FunctionId,
) -> Result<Option<h::ScalarArrayResult>> {
    let symbol = export
        .result
        .as_deref()
        .context("a method that returns a value has a result variable")?;
    let initializer = call.id;
    let handler = h::actions::explicit_project_call(&call);
    let returned = declare_copied_result(b, origin, (bindings, statements), call, ty);
    let start = statements.len();
    let value = |b: &mut Builder<'source>| expression(b, h::ExprKind::Local(returned));
    let (decls, writes) = {
        let mut write = |b: &mut Builder<'source>, wire: &str, ty: h::ValueType, value: h::Expr| {
            let initializer = match ty.payload {
                Some(h::PayloadKind::Scalar(kind)) if !ty.nullable() => {
                    h::FieldInitializer::ScalarLiteral(kind, kind.default_initializer())
                }
                _ => h::FieldInitializer::Null,
            };
            let identity = field_for(wire, ty, initializer)?;
            let assign = expression(
                b,
                h::ExprKind::Assign {
                    operator: h::AssignmentOperator::Assign,
                    target: h::Place::Field {
                        target: h::FieldTarget::Behavior(identity),
                        receiver: None,
                    },
                    value: Box::new(value),
                },
            );
            Ok(b.statement_of(origin, h::StmtKind::Eval(assign)))
        };
        match &result.form {
            record_arguments::Layout::Record { shape, fields, .. } => {
                b.record_statements(origin, &mut write, symbol, &value, *shape, fields, &mut 0)?
            }
            record_arguments::Layout::Rows(rows) => {
                b.rows_statements(origin, &mut write, symbol, &value, rows, &mut 0)?
            }
            record_arguments::Layout::Value(_) | record_arguments::Layout::Optional(_) => {
                let mut writes = Vec::new();
                for (wire, ty, value) in b.carrier_writes(origin, symbol, ty, ty, &value) {
                    writes.push(write(b, &wire, ty, value)?);
                }
                (Vec::new(), writes)
            }
            record_arguments::Layout::Array(_) => unreachable!("`copy_out_array` copies arrays"),
            record_arguments::Layout::OwnerReference { .. } => {
                unreachable!("owner-reference results have no result layout")
            }
            record_arguments::Layout::Reference(_) => {
                let value = value(b);
                (Vec::new(), vec![write(b, symbol, ty, value)?])
            }
        }
    };
    let mut prelude = Prelude {
        bindings: decls.iter().map(|decl| decl.binding.clone()).collect(),
        statements: Vec::new(),
    };
    if !decls.is_empty() {
        prelude
            .statements
            .push(b.statement_of(origin, h::StmtKind::Declare(decls)));
    }
    prelude.statements.extend(writes);
    if !result.presence {
        bindings.extend(prelude.bindings);
        statements.extend(prelude.statements);
    } else {
        write_present_result(
            b, field_for, expression, origin, symbol, returned, prelude, statements,
        )?;
    }
    let pairs: Vec<_> = h::behaviour_result::published_scalar_pairs(&statements[start..])
        .into_iter()
        .map(|pair| pair.receipt)
        .collect();
    Ok(handler
        .filter(|_| !pairs.is_empty())
        .map(|handler| h::ScalarArrayResult {
            wrapper,
            handler,
            initializer,
            binding: returned,
            direct: false,
            pairs,
        }))
}

/// The wire types of the parameters an export carries and the type of its result, after checking
/// that the layout names every parameter the caller sends.
fn export_signature<'a>(
    export: &'a catalog::ExportedMethod,
    handler: &h::Function,
) -> Result<(&'a [String], &'a [h::ValueType], Option<h::ValueType>)> {
    // The catalog makes a method a candidate only when every parameter and result is carried.
    let parameter_names = export
        .parameters
        .as_ref()
        .context("an export candidate has parameters that are not plain identifiers")?;
    // An override of the method that the layout names may add parameters, which a caller of the
    // root leaves out.
    ensure!(
        parameter_names.len() == export.wire_types.len()
            && parameter_names.len() <= handler.parameters.len()
            && handler.parameters[parameter_names.len()..]
                .iter()
                .all(|parameter| !matches!(parameter.initialization, h::ParameterInit::Required)),
        "an export candidate has parameters the layout does not name"
    );
    // The exposed declaration owns the wire layout. The winning handler may have
    // anonymous optional padding for arguments its own callers do not pass.
    Ok((
        parameter_names,
        &export.wire_types,
        export.copied_result(handler),
    ))
}

fn export_field(
    fields: &mut Vec<h::Field>,
    symbol: &str,
    ty: h::ValueType,
    initializer: h::FieldInitializer,
) -> Result<h::FieldId> {
    let identity = h::FieldId(u32::MAX - u32::try_from(fields.len())?);
    fields.push(h::Field {
        identity,
        serialized_name: Some(symbol.to_owned()),
        sub_behaviour: None,
        owner: None,
        references: Vec::new(),
        string_choices: None,
        sync_mode: None,
        ty,
        initializer,
        mutable: true,
    });
    Ok(identity)
}

/// A read of the behaviour's own field `identity`.
fn behaviour_field(b: &mut Builder<'_>, origin: h::Origin, identity: h::FieldId) -> h::Expr {
    b.expr_of(
        origin,
        h::ExprKind::Get {
            target: h::FieldTarget::Behavior(identity),
            receiver: None,
        },
    )
}

fn receive_owner_argument(
    b: &mut Builder<'_>,
    field_for: &mut impl FnMut(&str, h::ValueType, h::FieldInitializer) -> Result<h::FieldId>,
    expression: &impl Fn(&mut Builder<'_>, h::ExprKind) -> h::Expr,
    origin: h::Origin,
    symbol: &str,
    view: h::ViewId,
    nullable: bool,
) -> Result<h::Expr> {
    Ok({
        let pair = check::owner_reference_transport();
        let owner_type = h::ValueType {
            null: true,
            ..pair.owner_type()
        };
        let (owner_name, allocation_name) = record_arguments::owner_reference_variables(symbol);
        let owner = behaviour_field(
            b,
            origin,
            field_for(&owner_name, owner_type, h::FieldInitializer::Null)?,
        );
        let allocation = behaviour_field(
            b,
            origin,
            field_for(
                &allocation_name,
                pair.allocation_type(),
                h::FieldInitializer::Null,
            )?,
        );
        let (target, arguments) = match b.checked.object_facts.owner_reference_views[&view].role {
            check::owner_references::Role::Owner(_) => (
                h::HostCall::OwnerReference {
                    layout: h::OwnerReferenceLayout::View(view),
                    resolve: true,
                },
                vec![allocation, owner],
            ),
            check::owner_references::Role::Remote => (
                h::HostCall::OwnerReferenceReceive { view },
                vec![owner, allocation],
            ),
        };
        let received = expression(
            b,
            h::ExprKind::Call {
                target: h::CallTarget::Host(target),
                receiver: None,
                arguments,
            },
        );
        if nullable {
            let flag = field_for(
                &format!("{symbol}{}", catalog::PRESENCE_SUFFIX),
                h::ValueType::plain(h::ScalarKind::Boolean),
                h::FieldInitializer::ScalarLiteral(
                    h::ScalarKind::Boolean,
                    h::ScalarKind::Boolean.default_initializer(),
                ),
            )?;
            let test = behaviour_field(b, origin, flag);
            let no = expression(b, h::ExprKind::Literal(h::Literal::Null));
            expression(
                b,
                h::ExprKind::Conditional {
                    test: Box::new(test),
                    yes: Box::new(received),
                    no: Box::new(no),
                },
            )
        } else {
            received
        }
    })
}

/// The exported parameter fields that carry a Behaviour handle for a call site that passes its own
/// handle. Only the fields this wrapper actually declared are considered.
fn exported_handle_inputs(
    fields: &[h::Field],
    parameters: &[String],
    wire_types: &[h::ValueType],
) -> Vec<h::BehaviourHandleInput> {
    parameters
        .iter()
        .zip(wire_types)
        .enumerate()
        .filter_map(|(position, (wire, ty))| {
            let Some(h::PayloadKind::Native(h::NativeKind::External(external))) = ty.payload else {
                return None;
            };
            external.0.behaviour?;
            let mut matches = fields
                .iter()
                .filter(|field| field.serialized_name.as_deref() == Some(wire.as_str()));
            let field = matches.next()?.identity;
            matches.next().is_none().then_some(h::BehaviourHandleInput {
                position,
                field,
                wire: wire.clone(),
            })
        })
        .collect()
}

/// An entry for a public method with parameters or a result, under the names of its layout: the
/// host writes each parameter into its exported variable, runs the event, and reads the result
/// from its exported variable. Like an event wrapper it reads fields instead of taking
/// parameters, so analyses keep treating them as state the host may change between entries.
/// A method whose signature is not carried that way gets no entry, and a program that never
/// calls it is unaffected.
#[allow(clippy::too_many_arguments)]
fn export_wrapper(
    options: &CompileOptions<'_>,
    b: &mut Builder<'_>,
    index: usize,
    export: &catalog::ExportedMethod,
    handler: &h::Function,
    fields: &mut Vec<h::Field>,
    async_root: Option<AsyncRootFields>,
    foreign_inputs: &mut Vec<h::FieldId>,
) -> Result<(h::Function, Option<h::ScalarArrayResult>)> {
    let (parameter_names, wire_types, result_type) = export_signature(export, handler)?;
    let parameter_layouts = parameter_layouts(options, b, wire_types)?;
    use record_arguments::{Layout, ResultLayout};
    let result_layout = result_type
        .map(|ty| {
            record_arguments::result_layout(&b.checked.object_facts, ty)
                .context("an export candidate has a value one variable cannot carry")
        })
        .transpose()?;
    let origin = h::Origin {
        start: handler.id.0,
        end: handler.id.0,
    };
    let mut field_for = |symbol: &str, ty: h::ValueType, initializer: h::FieldInitializer| {
        export_field(fields, symbol, ty, initializer)
    };
    let expression = |b: &mut Builder<'_>, kind| b.expr_of(origin, kind);
    let mut arguments = Vec::new();
    let mut prelude = Prelude::default();
    for (symbol, layout) in parameter_names.iter().zip(parameter_layouts) {
        let argument = match layout {
            record_arguments::Layout::Record {
                shape,
                fields,
                nullable,
            } => {
                // The callee builds a fresh object from the variables, one per field.
                let record = read_record(
                    b,
                    &mut WireReader::Local(&mut field_for),
                    &expression,
                    &mut prelude,
                    symbol,
                    shape,
                    &fields,
                )?;
                if nullable {
                    // The caller wrote the fields only of a record that is there, so the
                    // variables are read only then: they may hold what an earlier call left.
                    let present = field_for(
                        &format!("{symbol}{}", catalog::PRESENCE_SUFFIX),
                        h::ValueType::plain(h::ScalarKind::Boolean),
                        h::FieldInitializer::ScalarLiteral(
                            h::ScalarKind::Boolean,
                            h::ScalarKind::Boolean.default_initializer(),
                        ),
                    )?;
                    let test = expression(
                        b,
                        h::ExprKind::Get {
                            target: h::FieldTarget::Behavior(present),
                            receiver: None,
                        },
                    );
                    let no = expression(b, h::ExprKind::Literal(h::Literal::Null));
                    expression(
                        b,
                        h::ExprKind::Conditional {
                            test: Box::new(test),
                            yes: Box::new(record),
                            no: Box::new(no),
                        },
                    )
                } else {
                    record
                }
            }
            Layout::OwnerReference { view, nullable } => receive_owner_argument(
                b,
                &mut field_for,
                &expression,
                origin,
                symbol,
                view,
                nullable,
            )?,
            record_arguments::Layout::Rows(rows) => read_rows(
                b,
                &mut WireReader::Local(&mut field_for),
                &expression,
                &mut prelude,
                symbol,
                &rows,
            )?,
            // Why no test of what arrived: it could only throw where the author wrote nothing.
            Layout::Reference(ty) => {
                let field = field_for(symbol, ty, h::FieldInitializer::Null)?;
                foreign_inputs.push(field);
                behaviour_field(b, origin, field)
            }
            // The caller wrote a copy, and this copy is the callee's own array.
            record_arguments::Layout::Array(kind) => read_array(
                b,
                &mut WireReader::Local(&mut field_for),
                &expression,
                symbol,
                kind,
            )?,
            record_arguments::Layout::Value(carrier) => read_carrier(
                b,
                &mut WireReader::Local(&mut field_for),
                &expression,
                symbol,
                carrier,
            )?,
            record_arguments::Layout::Optional(value) => read_optional(
                b,
                &mut WireReader::Local(&mut field_for),
                &expression,
                symbol,
                value,
            )?,
        };
        arguments.push(argument);
    }
    let (result_field, result_layout) = match (&export.result, result_layout) {
        (
            Some(symbol),
            Some(ResultLayout {
                form: Layout::Value(catalog::ParameterCarrier::One(wire, initializer, _)),
                presence: false,
            }),
        ) => (Some(field_for(symbol, wire, initializer)?), None),
        (_, layout) => (None, layout),
    };
    let call = h::Expr {
        id: h::ExprId(b.next_expr),
        origin,
        kind: h::ExprKind::Call {
            target: h::CallTarget::Project {
                function: handler.id,
                kind: h::CallableKind::InstanceMethod,
                shape: None,
            },
            receiver: None,
            arguments,
        },
    };
    b.next_expr += 1;
    let Prelude {
        mut bindings,
        mut statements,
    } = prelude;
    // Below the event wrappers, which count down from the top of the id space by event index.
    let id = h::FunctionId(u32::MAX - 4096 - u32::try_from(index)?);
    let mut scalar_array_result = None;
    let evaluated = match (result_field, result_layout) {
        (None, _) if export.async_peer => {
            let promise = b.expr_of(
                origin,
                h::ExprKind::Call {
                    target: h::CallTarget::Host(h::HostCall::PromiseStart),
                    receiver: Some(Box::new(call)),
                    arguments: Vec::new(),
                },
            );
            // Publish through the same Object-typed host transport as a foreign
            // caller. A COPY from a typed Promise descriptor changes the public
            // slot's type on Unity even when its declared carrier is Object.
            let target = b.own_handle(origin);
            let name = b.expr_of(
                origin,
                h::ExprKind::Literal(h::Literal::String(h::ASYNC_PEER_RESULT_SYMBOL.into())),
            );
            Some(b.event_receiver_call_on(
                target,
                origin,
                "__SetProgramVariable__SystemString_SystemObject__SystemVoid",
                vec![
                    h::ValueType::plain(h::ScalarKind::String),
                    h::ValueType::builtin(h::BuiltinKind::Promise),
                ],
                None,
                vec![name, promise],
            ))
        }
        (None, _) if let Some(root) = async_root => {
            // The guard belongs to the host entry, not to source-internal async calls.
            // Scalar wire reads are total; parameter defaults are part of the async call
            // and therefore settle through the same rejection handler as the body.
            statements.extend(root.begin(b, origin));
            let fulfilled = Some(Box::new(root.handler(b, origin, false)));
            let rejected = Some(Box::new(root.handler(b, origin, true)));
            Some(b.expr_of(
                origin,
                h::ExprKind::PromiseThen {
                    promise: Box::new(call),
                    fulfilled,
                    rejected,
                },
            ))
        }
        (
            None,
            Some(ResultLayout {
                form: Layout::Array(kind),
                ..
            }),
        ) => {
            // The callee returns an array nothing else holds (`handover::refused_returns`), so the positions
            // and the holes are copied out into two fixed arrays and the array itself is dropped.
            let ty = result_type.expect("an array result has a type");
            scalar_array_result = copy_out_array(
                b,
                &mut field_for,
                &expression,
                origin,
                export,
                (&mut bindings, &mut statements),
                call,
                kind,
                ty,
                id,
            )?;
            None
        }
        (None, Some(result)) => {
            let ty = result_type.expect("a copied result has a type");
            scalar_array_result = copy_out_value(
                b,
                &mut field_for,
                &expression,
                origin,
                export,
                (&mut bindings, &mut statements),
                call,
                &result,
                ty,
                id,
            )?;
            None
        }
        (Some(identity), _) => {
            let assign = h::Expr {
                id: h::ExprId(b.next_expr),
                origin,
                kind: h::ExprKind::Assign {
                    operator: h::AssignmentOperator::Assign,
                    target: h::Place::Field {
                        target: h::FieldTarget::Behavior(identity),
                        receiver: None,
                    },
                    value: Box::new(call),
                },
            };
            b.next_expr += 1;
            Some(assign)
        }
        (None, _) => Some(call),
    };
    if let Some(evaluated) = evaluated {
        let statement = h::Stmt {
            id: h::StmtId(b.next_stmt),
            origin,
            kind: h::StmtKind::Eval(evaluated),
        };
        b.next_stmt += 1;
        statements.push(statement);
    }
    Ok((
        h::Function {
            id,
            is_async: false,
            kind: h::CallableKind::InstanceMethod,
            parameters: Vec::new(),
            return_kind: h::ReturnKind::Void,
            body: h::Block {
                bindings,
                statements,
            },
            object_shape: None,
            object_fields: None,
            default_locals: Vec::new(),
            never: false,
        },
        scalar_array_result,
    ))
}

/// The locals and the statements that run before the call of an exported method: the loops that
/// build the arrays of records from their columns.
#[derive(Default)]
struct Prelude {
    bindings: Vec<h::Binding>,
    statements: Vec<h::Stmt>,
}

type DeclareWire<'a> =
    dyn FnMut(&str, h::ValueType, h::FieldInitializer) -> Result<h::FieldId> + 'a;
type ReadWire<'a, 'source> = dyn Fn(&mut Builder<'source>, &str, h::ValueType) -> h::Expr + 'a;

/// The same record decoder reads local parameter variables or the remote
/// result variables. Reserving a local slot and building its read are
/// separate so existing parameter declaration and evaluation order stay put.
enum WireReader<'a, 'source> {
    Local(&'a mut DeclareWire<'a>),
    Remote(&'a ReadWire<'a, 'source>, Vec<h::ScalarArrayRead>),
}

#[derive(Clone)]
enum WireSlot<'a, 'source> {
    Local(h::FieldId),
    Remote(&'a ReadWire<'a, 'source>, String, h::ValueType),
}

impl<'a, 'source> WireReader<'a, 'source> {
    fn slot(
        &mut self,
        name: &str,
        ty: h::ValueType,
        initializer: h::FieldInitializer,
    ) -> Result<WireSlot<'a, 'source>> {
        match self {
            Self::Local(declare) => declare(name, ty, initializer).map(WireSlot::Local),
            Self::Remote(read, _) => Ok(WireSlot::Remote(*read, name.to_owned(), ty)),
        }
    }
}

impl<'source> WireSlot<'_, 'source> {
    fn read(
        self,
        b: &mut Builder<'source>,
        expression: &impl Fn(&mut Builder<'_>, h::ExprKind) -> h::Expr,
    ) -> h::Expr {
        match self {
            Self::Local(identity) => expression(
                b,
                h::ExprKind::Get {
                    target: h::FieldTarget::Behavior(identity),
                    receiver: None,
                },
            ),
            Self::Remote(read, name, ty) => read(b, &name, ty),
        }
    }

    /// `build` of the array variable, or an empty array of `element` where a callee that did not
    /// run left the result variable unwritten.
    // Why not a throw: the author wrote none, and Udon itself lets the caller go on. Why not for a
    // local variable: the caller's statements before the call have written it.
    fn read_array(
        self,
        b: &mut Builder<'source>,
        expression: &impl Fn(&mut Builder<'_>, h::ExprKind) -> h::Expr,
        element: h::ArrayElementKind,
        build: impl FnOnce(&mut Builder<'source>, h::Expr) -> h::Expr,
    ) -> h::Expr {
        match self {
            Self::Local(_) => {
                let wire = self.read(b, expression);
                build(b, wire)
            }
            Self::Remote(read, name, ty) => {
                let held = read(b, &name, h::ValueType { null: true, ..ty });
                let null = expression(b, h::ExprKind::Literal(h::Literal::Null));
                let unwritten = expression(
                    b,
                    h::ExprKind::Binary {
                        operator: h::BinaryOperator::StrictEquality,
                        left: Box::new(held),
                        right: Box::new(null),
                    },
                );
                let items = Vec::new();
                let empty = expression(b, h::ExprKind::Array { element, items });
                let wire = read(b, &name, ty);
                let built = build(b, wire);
                expression(
                    b,
                    h::ExprKind::Conditional {
                        test: Box::new(unwritten),
                        yes: Box::new(empty),
                        no: Box::new(built),
                    },
                )
            }
        }
    }
}

/// Build a copied result on the present path, after the call and its
/// completion packet. The row prelude must not be hoisted over that guard.
pub(in crate::frontend) fn read_returned_value<'source>(
    b: &mut Builder<'source>,
    origin: h::Origin,
    read: &ReadWire<'_, 'source>,
    base: &str,
    form: &record_arguments::Layout,
    (bindings, statements): (&mut Vec<h::Binding>, &mut Vec<h::Stmt>),
) -> Result<(h::Expr, Vec<h::ScalarArrayRead>)> {
    let mut prelude = Prelude::default();
    let expression = |b: &mut Builder<'_>, kind| b.expr_of(origin, kind);
    let source = &mut WireReader::Remote(read, Vec::new());
    let value = match form {
        record_arguments::Layout::Record { shape, fields, .. } => {
            read_record(b, source, &expression, &mut prelude, base, *shape, fields)?
        }
        record_arguments::Layout::Rows(rows) => {
            read_rows(b, source, &expression, &mut prelude, base, rows)?
        }
        record_arguments::Layout::Value(carrier) => {
            read_carrier(b, source, &expression, base, carrier.clone())?
        }
        record_arguments::Layout::Optional(carrier) => {
            read_optional(b, source, &expression, base, carrier.clone())?
        }
        record_arguments::Layout::Array(kind) => read_array(b, source, &expression, base, *kind)?,
        record_arguments::Layout::Reference(_) => {
            unreachable!("`read_call_result` reads a reference itself")
        }
        record_arguments::Layout::OwnerReference { .. } => {
            unreachable!("owner-reference results have no result layout")
        }
    };
    bindings.extend(prelude.bindings);
    statements.extend(prelude.statements);
    let WireReader::Remote(_, receipts) = source else {
        unreachable!("remote result reader")
    };
    Ok((value, std::mem::take(receipts)))
}

/// Read the length slot of this exact record (or row), never the containing record's.
/// The value flag alone would also be down for an explicitly supplied undefined.
fn prefix_presence<'s>(
    b: &mut Builder<'s>,
    expression: &impl Fn(&mut Builder<'_>, h::ExprKind) -> h::Expr,
    fields: &[record_arguments::Field],
    items: &mut Vec<h::RecordItem>,
    length: impl Fn(&mut Builder<'s>) -> h::Expr,
) {
    for field in fields {
        if let record_arguments::Property::Prefix(position) = field.property() {
            let left = Box::new(length(b));
            let right = Box::new(expression(
                b,
                h::ExprKind::Literal(h::Literal::Number(position as f64)),
            ));
            let flag = expression(
                b,
                h::ExprKind::Binary {
                    operator: h::BinaryOperator::GreaterThan,
                    left,
                    right,
                },
            );
            items.push(h::RecordItem::Presence(h::FieldId(field.identity()), flag));
        }
    }
}

/// The expression that builds the callee's own object of the record `shape` from the variables of
/// its fields (`base` and the position of each leaf name them). A nested record is built the same
/// way, and one that may be null only when the flag that the caller wrote says it is there: the
/// variables of the others may hold what an earlier call left.
fn read_record<'source>(
    b: &mut Builder<'source>,
    source: &mut WireReader<'_, 'source>,
    expression: &impl Fn(&mut Builder<'_>, h::ExprKind) -> h::Expr,
    prelude: &mut Prelude,
    base: &str,
    shape: h::ShapeId,
    fields: &[record_arguments::Field],
) -> Result<h::Expr> {
    b.copied_shapes.insert(shape);
    let mut items = Vec::new();
    for field in fields {
        let value = match field {
            record_arguments::Field::Rows(rows) => {
                let variable = record_arguments::variable(base, rows.index);
                read_rows(b, source, expression, prelude, &variable, rows)?
            }
            record_arguments::Field::Group(group) => {
                let present = group
                    .flag
                    .map(|flag| {
                        source.slot(
                            &record_arguments::variable(base, flag),
                            h::ValueType::plain(h::ScalarKind::Boolean),
                            h::FieldInitializer::ScalarLiteral(
                                h::ScalarKind::Boolean,
                                h::ScalarKind::Boolean.default_initializer(),
                            ),
                        )
                    })
                    .transpose()?;
                let nested = read_record(
                    b,
                    source,
                    expression,
                    prelude,
                    base,
                    group.shape,
                    &group.fields,
                )?;
                match present {
                    None => nested,
                    Some(present) => {
                        let test = present.read(b, expression);
                        let absent = if group.ty.undefined {
                            h::Literal::Undefined
                        } else {
                            h::Literal::Null
                        };
                        let no = expression(b, h::ExprKind::Literal(absent));
                        expression(
                            b,
                            h::ExprKind::Conditional {
                                test: Box::new(test),
                                yes: Box::new(nested),
                                no: Box::new(no),
                            },
                        )
                    }
                }
            }
            record_arguments::Field::Leaf(leaf) => {
                let variable = record_arguments::variable(base, leaf.index);
                use catalog::ParameterCarrier::One;
                use record_arguments::{LeafCarrier, Property};
                let carrier = record_arguments::leaf_carrier(leaf.ty)
                    .context("a record field is carried by its variables")?;
                match carrier {
                    LeafCarrier::Parameter(One(ty, init, false))
                        if leaf.property == Property::Length =>
                    {
                        let slot = source.slot(&variable, ty, init)?;
                        prefix_presence(b, expression, fields, &mut items, |b| {
                            slot.clone().read(b, expression)
                        });
                        slot.read(b, expression)
                    }
                    LeafCarrier::Parameter(carrier) => {
                        read_carrier(b, source, expression, &variable, carrier)?
                    }
                    LeafCarrier::Optional { value, .. } => {
                        read_optional(b, source, expression, &variable, value)?
                    }
                    LeafCarrier::NullableOptional(carrier) => {
                        let yes = read_carrier(b, source, expression, &variable, carrier)?;
                        let test = read_flag(
                            b,
                            source,
                            expression,
                            &format!("{variable}{}", record_arguments::DEFINED_SUFFIX),
                        )?;
                        let no = expression(b, h::ExprKind::Literal(h::Literal::Undefined));
                        expression(
                            b,
                            h::ExprKind::Conditional {
                                test: Box::new(test),
                                yes: Box::new(yes),
                                no: Box::new(no),
                            },
                        )
                    }
                    LeafCarrier::Array(kind) => {
                        // The caller wrote a copy, and this copy is the callee's own array.
                        read_array(b, source, expression, &variable, kind)?
                    }
                    LeafCarrier::OptionalArray(kind) => {
                        // The copy is built only when the caller said the field is present.
                        let yes = read_array(b, source, expression, &variable, kind)?;
                        let present = source.slot(
                            &format!("{variable}{}", catalog::PRESENCE_SUFFIX),
                            h::ValueType::plain(h::ScalarKind::Boolean),
                            h::FieldInitializer::ScalarLiteral(
                                h::ScalarKind::Boolean,
                                h::ScalarKind::Boolean.default_initializer(),
                            ),
                        )?;
                        let test = present.read(b, expression);
                        let no = expression(b, h::ExprKind::Literal(h::Literal::Undefined));
                        expression(
                            b,
                            h::ExprKind::Conditional {
                                test: Box::new(test),
                                yes: Box::new(yes),
                                no: Box::new(no),
                            },
                        )
                    }
                }
            }
        };
        items.push(h::RecordItem::Field(h::FieldId(field.identity()), value));
        if let Some(variable) = field.property_variable(base) {
            let flag = read_flag(b, source, expression, &variable)?;
            items.push(h::RecordItem::Presence(h::FieldId(field.identity()), flag));
        }
    }
    Ok(expression(
        b,
        h::ExprKind::Record {
            shape,
            fields: items,
        },
    ))
}

fn read_flag<'source>(
    b: &mut Builder<'source>,
    source: &mut WireReader<'_, 'source>,
    expression: &impl Fn(&mut Builder<'_>, h::ExprKind) -> h::Expr,
    variable: &str,
) -> Result<h::Expr> {
    let kind = h::ScalarKind::Boolean;
    let field = source.slot(
        variable,
        h::ValueType::plain(kind),
        h::FieldInitializer::ScalarLiteral(kind, kind.default_initializer()),
    )?;
    Ok(field.read(b, expression))
}

/// The locals that hold the columns of one leaf of an element.
struct RowColumn {
    /// The column of the values, or of the counts of an array leaf.
    value: h::BindingId,
    flag: Option<h::BindingId>,
    property: Option<h::BindingId>,
    plan: record_arguments::ColumnPlan,
    /// For an array leaf: the arrays joined end to end and the position of the next one.
    joined: Option<(h::BindingId, h::BindingId)>,
}

/// The record of the element at `position`, read out of the columns.
fn element_record(
    b: &mut Builder<'_>,
    expression: &impl Fn(&mut Builder<'_>, h::ExprKind) -> h::Expr,
    columns: &HashMap<usize, RowColumn>,
    position: h::BindingId,
    shape: h::ShapeId,
    fields: &[record_arguments::Field],
) -> h::Expr {
    b.copied_shapes.insert(shape);
    let mut items = Vec::new();
    for field in fields {
        let value = match field {
            record_arguments::Field::Group(group) => {
                element_record(b, expression, columns, position, group.shape, &group.fields)
            }
            record_arguments::Field::Leaf(leaf) => {
                let column = &columns[&leaf.index];
                // The position is in every column, which the backend cannot prove: the read may
                // be `undefined` to it, so it takes a filler that is never used.
                let read = |b: &mut Builder<'_>, local: h::BindingId, filler: h::Literal| {
                    let array = expression(b, h::ExprKind::Local(local));
                    let index = expression(b, h::ExprKind::Local(position));
                    let element = expression(b, h::ExprKind::boundary_checked_index(array, index));
                    let filler = expression(b, h::ExprKind::Literal(filler));
                    expression(
                        b,
                        h::ExprKind::Logical {
                            operator: h::LogicalOperator::Coalesce,
                            left: Box::new(element),
                            right: Box::new(filler),
                        },
                    )
                };
                if leaf.property == record_arguments::Property::Length {
                    prefix_presence(b, expression, fields, &mut items, |b| {
                        read(b, column.value, column.plan.filler())
                    });
                }
                let value = read(b, column.value, column.plan.filler());
                let presence = column
                    .property
                    .map(|flag| read(b, flag, h::Literal::Boolean(false)));
                if let Some(joined) = column.joined {
                    let slice = joined_slice(b, expression, joined, value);
                    // An array that may be undefined reads as undefined where its flag says so.
                    let slice = match column.flag {
                        Some(flag) => {
                            let test = read(b, flag, h::Literal::Boolean(false));
                            let no = expression(b, h::ExprKind::Literal(h::Literal::Undefined));
                            expression(
                                b,
                                h::ExprKind::Conditional {
                                    test: Box::new(test),
                                    yes: Box::new(slice),
                                    no: Box::new(no),
                                },
                            )
                        }
                        None => slice,
                    };
                    items.push(h::RecordItem::Field(h::FieldId(field.identity()), slice));
                    if let Some(flag) = presence {
                        items.push(h::RecordItem::Presence(h::FieldId(field.identity()), flag));
                    }
                    continue;
                }
                let value = match (column.flag, &column.plan.absent) {
                    (Some(flag), Some((_, read_as))) => {
                        let test = read(b, flag, h::Literal::Boolean(false));
                        let no = expression(b, h::ExprKind::Literal(read_as.clone()));
                        expression(
                            b,
                            h::ExprKind::Conditional {
                                test: Box::new(test),
                                yes: Box::new(value),
                                no: Box::new(no),
                            },
                        )
                    }
                    _ => value,
                };
                items.push(h::RecordItem::Field(h::FieldId(field.identity()), value));
                if let Some(flag) = presence {
                    items.push(h::RecordItem::Presence(h::FieldId(field.identity()), flag));
                }
                continue;
            }
            record_arguments::Field::Rows(rows) => {
                let column = &columns[&rows.index];
                let count = {
                    let array = expression(b, h::ExprKind::Local(column.value));
                    let index = expression(b, h::ExprKind::Local(position));
                    let element = expression(b, h::ExprKind::boundary_checked_index(array, index));
                    let filler = expression(b, h::ExprKind::Literal(column.plan.filler()));
                    expression(
                        b,
                        h::ExprKind::Logical {
                            operator: h::LogicalOperator::Coalesce,
                            left: Box::new(element),
                            right: Box::new(filler),
                        },
                    )
                };
                let joined = column
                    .joined
                    .expect("an array of records inside an element is joined");
                joined_slice(b, expression, joined, count)
            }
        };
        items.push(h::RecordItem::Field(h::FieldId(field.identity()), value));
    }
    expression(
        b,
        h::ExprKind::Record {
            shape,
            fields: items,
        },
    )
}

/// `joined.slice(offset, offset + count)`: the next array of the elements joined end to end, holes
/// and all.
fn joined_slice(
    b: &mut Builder<'_>,
    expression: &impl Fn(&mut Builder<'_>, h::ExprKind) -> h::Expr,
    (flat, offset): (h::BindingId, h::BindingId),
    count: h::Expr,
) -> h::Expr {
    let start = expression(b, h::ExprKind::Local(offset));
    let next = expression(b, h::ExprKind::Local(offset));
    let end = expression(
        b,
        h::ExprKind::Binary {
            operator: h::BinaryOperator::Addition,
            left: Box::new(next),
            right: Box::new(count),
        },
    );
    let receiver = expression(b, h::ExprKind::Local(flat));
    expression(
        b,
        h::ExprKind::Call {
            target: h::CallTarget::Host(h::HostCall::ArraySlice),
            receiver: Some(Box::new(receiver)),
            arguments: vec![start, end],
        },
    )
}

/// The local that holds the callee's own array of records, built before the call from the columns
/// that the caller wrote (`<base>__<n>` for leaf `n` of the element, and its flag column for a leaf
/// that may be null or undefined). Each column is copied into a JavaScript array of its own, and
/// `for (position = 0; position < length; position++)` appends one fresh record per position. The
/// length is that of the first column, and every column has the same one because the caller fills
/// them in one loop. Why the columns are copied and not read as they are: the index of a fixed
/// Udon array must be proved in bounds, which a loop bounded by another column does not prove.
fn read_rows<'source>(
    b: &mut Builder<'source>,
    source: &mut WireReader<'_, 'source>,
    expression: &impl Fn(&mut Builder<'_>, h::ExprKind) -> h::Expr,
    prelude: &mut Prelude,
    base: &str,
    rows: &record_arguments::Rows,
) -> Result<h::Expr> {
    let held = read_rows_local(b, source, expression, prelude, base, rows)?;
    Ok(expression(b, h::ExprKind::Local(held)))
}

/// The statements that move the start of each joined column past the array the current row used.
fn advance_offsets<'a>(
    b: &mut Builder<'_>,
    expression: &impl Fn(&mut Builder<'_>, h::ExprKind) -> h::Expr,
    statement: &impl Fn(&mut Builder<'_>, h::StmtKind) -> h::Stmt,
    columns: impl Iterator<Item = &'a RowColumn>,
    position: h::BindingId,
) -> Vec<h::Stmt> {
    let mut advance = Vec::new();
    for column in columns {
        let Some((_, offset)) = column.joined else {
            continue;
        };
        // The next array starts after this one.
        let array = expression(b, h::ExprKind::Local(column.value));
        let index = expression(b, h::ExprKind::Local(position));
        let count = expression(b, h::ExprKind::boundary_checked_index(array, index));
        let zero = expression(b, h::ExprKind::Literal(h::Literal::Number(0.0)));
        let count = expression(
            b,
            h::ExprKind::Logical {
                operator: h::LogicalOperator::Coalesce,
                left: Box::new(count),
                right: Box::new(zero),
            },
        );
        let step = expression(
            b,
            h::ExprKind::Assign {
                operator: h::AssignmentOperator::Addition,
                target: h::Place::Local(offset),
                value: Box::new(count),
            },
        );
        advance.push(statement(b, h::StmtKind::Eval(step)));
    }
    advance
}

/// `read_rows`, answering the local that holds the array. An array of records inside an element
/// is built whole first, from the columns of all the elements it sits in, and each element takes
/// its own run of it (the counts say how long): the same way an array leaf is joined.
fn read_rows_local<'source>(
    b: &mut Builder<'source>,
    source: &mut WireReader<'_, 'source>,
    expression: &impl Fn(&mut Builder<'_>, h::ExprKind) -> h::Expr,
    prelude: &mut Prelude,
    base: &str,
    rows: &record_arguments::Rows,
) -> Result<h::BindingId> {
    let origin = h::Origin { start: 0, end: 0 };
    let statement = |b: &mut Builder<'_>, kind: h::StmtKind| {
        let stmt = h::Stmt {
            id: h::StmtId(b.next_stmt),
            origin,
            kind,
        };
        b.next_stmt += 1;
        stmt
    };
    // A column: the variable that the caller wrote, copied into a local array.
    let copy_column = |b: &mut Builder<'source>,
                       source: &mut WireReader<'_, 'source>,
                       prelude: &mut Prelude,
                       variable: &str,
                       kind: h::NativeArrayKind|
     -> Result<h::BindingId> {
        let field = source.slot(
            variable,
            h::ValueType::native_array(kind),
            h::FieldInitializer::Null,
        )?;
        let local = b.binding(
            "column",
            h::ValueType::array(h::ArrayElementKind::Scalar(kind.element())),
            false,
        );
        let element = h::ArrayElementKind::Scalar(kind.element());
        let copy = field.read_array(b, expression, element, |b, source| {
            expression(
                b,
                h::ExprKind::New {
                    target: h::NewTarget::ArrayFromNative(kind),
                    arguments: vec![source],
                },
            )
        });
        prelude.statements.push(statement(
            b,
            h::StmtKind::Declare(vec![h::Declaration {
                binding: local.clone(),
                initializer: copy,
            }]),
        ));
        prelude.bindings.push(local.clone());
        Ok(local.id)
    };
    let leaves = record_arguments::element_leaves(rows.shape, &rows.fields);
    let mut columns = HashMap::default();
    let mut first = None;
    for element_leaf in &leaves {
        let plan = record_arguments::column_plan(element_leaf.leaf.ty)
            .context("an element's leaf travels as a column")?;
        let variable = record_arguments::variable(base, element_leaf.leaf.index);
        let counted = match plan.carried {
            Some(_) => format!("{variable}{}", catalog::COUNTS_SUFFIX),
            None => variable.clone(),
        };
        let value = copy_column(b, source, prelude, &counted, plan.kind)?;
        let joined = match plan.carried {
            Some(carried) => {
                let flat = b.binding(
                    "joined",
                    record_arguments::present(element_leaf.leaf.ty),
                    false,
                );
                let offset = b.binding("offset", h::ValueType::plain(h::ScalarKind::Number), true);
                let built = read_array(b, source, expression, &variable, carried)?;
                prelude.statements.push(statement(
                    b,
                    h::StmtKind::Declare(vec![h::Declaration {
                        binding: flat.clone(),
                        initializer: built,
                    }]),
                ));
                let zero = expression(b, h::ExprKind::Literal(h::Literal::Number(0.0)));
                prelude.statements.push(statement(
                    b,
                    h::StmtKind::Declare(vec![h::Declaration {
                        binding: offset.clone(),
                        initializer: zero,
                    }]),
                ));
                prelude.bindings.push(flat.clone());
                prelude.bindings.push(offset.clone());
                Some((flat.id, offset.id))
            }
            None => None,
        };
        let flag = plan
            .absent
            .as_ref()
            .map(|_| {
                copy_column(
                    b,
                    source,
                    prelude,
                    &format!("{variable}{}", catalog::PRESENCE_SUFFIX),
                    h::NativeArrayKind::Boolean,
                )
            })
            .transpose()?;
        let property = if element_leaf.leaf.property == record_arguments::Property::Flag {
            Some(copy_column(
                b,
                source,
                prelude,
                &format!("{variable}{}", record_arguments::PROPERTY_SUFFIX),
                h::NativeArrayKind::Boolean,
            )?)
        } else {
            None
        };
        first.get_or_insert(value);
        columns.insert(
            element_leaf.leaf.index,
            RowColumn {
                value,
                flag,
                property,
                plan,
                joined,
            },
        );
    }
    for nested in record_arguments::element_rows(rows.shape, &rows.fields) {
        let variable = record_arguments::variable(base, nested.rows.index);
        let counts = copy_column(
            b,
            source,
            prelude,
            &format!("{variable}{}", catalog::COUNTS_SUFFIX),
            h::NativeArrayKind::Number,
        )?;
        let flat = read_rows_local(b, source, expression, prelude, &variable, nested.rows)?;
        let offset = b.binding("offset", h::ValueType::plain(h::ScalarKind::Number), true);
        let zero = expression(b, h::ExprKind::Literal(h::Literal::Number(0.0)));
        prelude.statements.push(statement(
            b,
            h::StmtKind::Declare(vec![h::Declaration {
                binding: offset.clone(),
                initializer: zero,
            }]),
        ));
        prelude.bindings.push(offset.clone());
        first.get_or_insert(counts);
        columns.insert(
            nested.rows.index,
            RowColumn {
                value: counts,
                flag: None,
                property: None,
                plan: record_arguments::ColumnPlan {
                    kind: h::NativeArrayKind::Number,
                    carried: None,
                    absent: None,
                },
                joined: Some((flat, offset.id)),
            },
        );
    }
    let first = first.context("an array of records has a leaf")?;
    let held = b.binding("rows", rows.ty, false);
    let position = b.binding("position", h::ValueType::plain(h::ScalarKind::Number), true);
    let Some(h::PayloadKind::Array(element)) = rows.ty.payload else {
        bail!("an array of records has an array type");
    };
    let empty = expression(
        b,
        h::ExprKind::Array {
            element,
            items: Vec::new(),
        },
    );
    prelude.statements.push(statement(
        b,
        h::StmtKind::Declare(vec![h::Declaration {
            binding: held.clone(),
            initializer: empty,
        }]),
    ));
    let zero = expression(b, h::ExprKind::Literal(h::Literal::Number(0.0)));
    prelude.statements.push(statement(
        b,
        h::StmtKind::Declare(vec![h::Declaration {
            binding: position.clone(),
            initializer: zero,
        }]),
    ));
    let element_record = element_record(
        b,
        expression,
        &columns,
        position.id,
        rows.shape,
        &rows.fields,
    );
    let push = {
        let receiver = expression(b, h::ExprKind::Local(held.id));
        expression(
            b,
            h::ExprKind::Call {
                target: h::CallTarget::Host(h::HostCall::ArrayPush),
                receiver: Some(Box::new(receiver)),
                arguments: vec![element_record],
            },
        )
    };
    let mut advance = vec![statement(b, h::StmtKind::Eval(push))];
    advance.extend(advance_offsets(
        b,
        expression,
        &statement,
        columns.values(),
        position.id,
    ));
    let body = statement(
        b,
        h::StmtKind::Block(h::Block {
            bindings: Vec::new(),
            statements: advance,
        }),
    );
    let test = {
        let left = expression(b, h::ExprKind::Local(position.id));
        let column = expression(b, h::ExprKind::Local(first));
        let length = expression(
            b,
            h::ExprKind::Get {
                target: h::FieldTarget::ArrayLength,
                receiver: Some(Box::new(column)),
            },
        );
        expression(
            b,
            h::ExprKind::Binary {
                operator: h::BinaryOperator::LessThan,
                left: Box::new(left),
                right: Box::new(length),
            },
        )
    };
    let update = expression(
        b,
        h::ExprKind::Update {
            operator: h::UpdateOperator::Increment,
            target: h::Place::Local(position.id),
            prefix: false,
        },
    );
    prelude.statements.push(statement(
        b,
        h::StmtKind::For {
            init: None,
            test: Some(test),
            update: Some(update),
            body: Box::new(body),
        },
    ));
    prelude.bindings.push(held.clone());
    prelude.bindings.push(position);
    Ok(held.id)
}

/// The expression that builds the callee's own array from the two variables an array field of a
/// record travels in: the positions and which of them hold an element.
fn read_array<'source>(
    b: &mut Builder<'source>,
    source: &mut WireReader<'_, 'source>,
    expression: &impl Fn(&mut Builder<'_>, h::ExprKind) -> h::Expr,
    variable: &str,
    kind: catalog::CarriedArray,
) -> Result<h::Expr> {
    let elements = source.slot(variable, kind.wire(), h::FieldInitializer::Null)?;
    let presence = source.slot(
        &format!("{variable}{}", catalog::ELEMENTS_SUFFIX),
        kind.presence_wire(),
        h::FieldInitializer::Null,
    )?;
    Ok(
        elements.read_array(b, expression, kind.element(), |b, elements| {
            let presence = presence.read(b, expression);
            let (positions, presence_id) = (elements.id, presence.id);
            let array = expression(
                b,
                h::ExprKind::New {
                    target: kind.build_target(),
                    arguments: vec![elements, presence],
                },
            );
            if matches!(kind, catalog::CarriedArray::Scalars(_))
                && let WireReader::Remote(_, receipts) = source
            {
                receipts.push(h::ScalarArrayRead {
                    allocation: array.id,
                    positions,
                    presence: presence_id,
                });
            }
            array
        }),
    )
}

/// The expression that reads a carried value back from the exported variables `symbol` names:
/// the one variable (an absent string becomes the empty one), or the value and flag of a
/// nullable scalar.
fn read_carrier<'source>(
    b: &mut Builder<'source>,
    source: &mut WireReader<'_, 'source>,
    expression: &impl Fn(&mut Builder<'_>, h::ExprKind) -> h::Expr,
    symbol: &str,
    carrier: catalog::ParameterCarrier,
) -> Result<h::Expr> {
    Ok(match carrier {
        catalog::ParameterCarrier::One(ty, initializer, coalesce) => {
            let identity = source.slot(symbol, ty, initializer)?;
            let read = identity.read(b, expression);
            if coalesce {
                let fallback =
                    expression(b, h::ExprKind::Literal(h::Literal::String(String::new())));
                expression(
                    b,
                    h::ExprKind::Logical {
                        operator: h::LogicalOperator::Coalesce,
                        left: Box::new(read),
                        right: Box::new(fallback),
                    },
                )
            } else {
                read
            }
        }
        catalog::ParameterCarrier::Presence(kind, _) => {
            let value = source.slot(
                symbol,
                h::ValueType::plain(kind),
                h::FieldInitializer::ScalarLiteral(kind, kind.default_initializer()),
            )?;
            let present = source.slot(
                &format!("{symbol}{}", catalog::PRESENCE_SUFFIX),
                h::ValueType::plain(h::ScalarKind::Boolean),
                h::FieldInitializer::ScalarLiteral(
                    h::ScalarKind::Boolean,
                    h::ScalarKind::Boolean.default_initializer(),
                ),
            )?;
            let test = present.read(b, expression);
            let yes = value.read(b, expression);
            let no = expression(b, h::ExprKind::Literal(h::Literal::Null));
            expression(
                b,
                h::ExprKind::Conditional {
                    test: Box::new(test),
                    yes: Box::new(yes),
                    no: Box::new(no),
                },
            )
        }
    })
}

/// The expression that reads a value that may be undefined back from the variables `symbol`
/// names: the value `carrier` reads while the presence flag is up, and `undefined` otherwise.
fn read_optional<'source>(
    b: &mut Builder<'source>,
    source: &mut WireReader<'_, 'source>,
    expression: &impl Fn(&mut Builder<'_>, h::ExprKind) -> h::Expr,
    symbol: &str,
    carrier: catalog::ParameterCarrier,
) -> Result<h::Expr> {
    let yes = read_carrier(b, source, expression, symbol, carrier)?;
    let present = source.slot(
        &format!("{symbol}{}", catalog::PRESENCE_SUFFIX),
        h::ValueType::plain(h::ScalarKind::Boolean),
        h::FieldInitializer::ScalarLiteral(
            h::ScalarKind::Boolean,
            h::ScalarKind::Boolean.default_initializer(),
        ),
    )?;
    let test = present.read(b, expression);
    let no = expression(b, h::ExprKind::Literal(h::Literal::Undefined));
    Ok(expression(
        b,
        h::ExprKind::Conditional {
            test: Box::new(test),
            yes: Box::new(yes),
            no: Box::new(no),
        },
    ))
}

/// The exported variable that holds the behaviour's type id.
use h::TYPE_ID_SYMBOL;

/// How the type id spells the kind of an exported parameter or result: stable text, so the
/// fingerprint does not move with the compiler's internal names.
/// The class of an array element as the type id spells it. Why not the Udon name alone: every
/// project behaviour class is a `VRCUdonUdonBehaviour`, so `A[]` and `B[]` would read alike.
fn element_class_name(class: h::ExternalType) -> String {
    match class.0.behaviour {
        Some(behaviour) => format!("{}:{behaviour}", class.0.udon),
        None => class.0.udon.to_owned(),
    }
}

pub fn kind_name(ty: h::ValueType) -> String {
    let name = match ty.payload {
        Some(h::PayloadKind::Scalar(kind)) => format!("{kind:?}").to_lowercase(),
        Some(h::PayloadKind::Native(h::NativeKind::External(class))) => class.0.udon.to_owned(),
        Some(h::PayloadKind::Array(h::ArrayElementKind::Scalar(kind))) => {
            format!("{}[]", format!("{kind:?}").to_lowercase())
        }
        Some(h::PayloadKind::Array(h::ArrayElementKind::External(class))) => {
            format!("{}[]", element_class_name(class))
        }
        // An array of arrays is spelled by its inner array, so `number[][]` and `number[]` differ.
        Some(h::PayloadKind::Array(h::ArrayElementKind::Array(nested))) => {
            let inner = kind_name(h::ValueType::array(nested.element()));
            if nested.nullable() {
                format!("{inner}?[]")
            } else {
                format!("{inner}[]")
            }
        }
        // `?` marks an element that may be null, as it does a value, so `T[]` and `(T | null)[]`
        // are not spelled alike.
        Some(h::PayloadKind::Array(h::ArrayElementKind::NullableExternal(class))) => {
            format!("{}?[]", element_class_name(class))
        }
        other => format!("{other:?}"),
    };
    // A nullable value travels differently from the same type that is never null, and a caller that
    // wrote it the other way would be read wrongly.
    if ty.nullable() {
        format!("{name}?")
    } else {
        name
    }
}

fn scalar_argument(
    kind: h::ScalarKind,
) -> (Option<h::ScalarKind>, h::ValueType, h::FieldInitializer) {
    (
        Some(kind),
        h::ValueType::plain(kind),
        h::FieldInitializer::ScalarLiteral(kind, kind.default_initializer()),
    )
}

/// `if (!constructed) { constructed = true; construct(); ... }`, one call for each constructor of
/// the chain, base first.
fn construct_guard(
    b: &mut Builder<'_>,
    flag: h::FieldId,
    constructs: impl Iterator<Item = u32>,
) -> h::Stmt {
    let constructs: Vec<u32> = constructs.collect();
    let origin = h::Origin {
        start: constructs[0],
        end: constructs[0],
    };
    let mut expr = |kind: h::ExprKind| {
        let id = h::ExprId(b.next_expr);
        b.next_expr += 1;
        h::Expr { id, origin, kind }
    };
    let field = |flag| h::FieldTarget::Behavior(flag);
    let read = expr(h::ExprKind::Get {
        target: field(flag),
        receiver: None,
    });
    let test = expr(h::ExprKind::Unary {
        operator: h::UnaryOperator::LogicalNot,
        argument: Box::new(read),
    });
    let set = expr(h::ExprKind::Literal(h::Literal::Boolean(true)));
    let set = expr(h::ExprKind::Assign {
        operator: h::AssignmentOperator::Assign,
        target: h::Place::Field {
            target: field(flag),
            receiver: None,
        },
        value: Box::new(set),
    });
    let calls: Vec<h::Expr> = constructs
        .iter()
        .map(|&construct| {
            expr(h::ExprKind::Call {
                target: h::CallTarget::Project {
                    function: h::FunctionId(construct),
                    kind: h::CallableKind::InstanceMethod,
                    shape: None,
                },
                receiver: None,
                arguments: Vec::new(),
            })
        })
        .collect();
    let mut stmt = |kind: h::StmtKind| {
        let id = h::StmtId(b.next_stmt);
        b.next_stmt += 1;
        h::Stmt { id, origin, kind }
    };
    let mut statements = vec![stmt(h::StmtKind::Eval(set))];
    statements.extend(calls.into_iter().map(|call| stmt(h::StmtKind::Eval(call))));
    let body = stmt(h::StmtKind::Block(h::Block {
        bindings: Vec::new(),
        statements,
    }));
    stmt(h::StmtKind::If {
        test,
        yes: Box::new(body),
        no: None,
    })
}
