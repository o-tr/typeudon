//! The identities that a program names outside its code. A pass may remove the code and leave
//! the fact, so a fresh identity has to stay clear of both: otherwise a new expression inherits
//! what was known of a removed one.
//!
//! Why the structs that hold identities are taken apart without `..`: a new field has to be
//! decided here.
use super::split_entries::Next;
use anyhow::Result;
use typeudon_hir::{
    visit::Visit,
    visit_mut::{self, VisitMut},
    *,
};

impl Next {
    /// Gives every expression of `moved` an identity that nothing was said of. A pass that
    /// computes an expression ahead of a test that guards it calls this: what was proven of it
    /// there, such as a narrowing, does not hold where it now runs.
    pub(super) fn renew(&mut self, moved: &mut Expr) -> Result<()> {
        let mut renew = Renew {
            next: self,
            failed: Ok(()),
        };
        renew.expr(moved);
        renew.failed
    }

    pub(super) fn facts(&mut self, program: &Program) {
        let Program {
            demands: _,
            sub_behaviour: _,
            behaviour_sync_mode: _,
            behaviour_namespace: _,
            unexported_methods,
            absent_exprs,
            permutation_stores,
            checked_direct_calls,
            present_exprs,
            asserted_reads,
            filled_reads,
            captured_narrowed_reads,
            capture_creations,
            capture_parameters,
            source_parameters,
            written_calls,
            narrowed_field_reads,
            literals,
            unity_reads,
            captured_unity_reads,
            tested_types,
            read_references,
            suspensions,
            resumed_functions,
            tuple_rows,
            operand_types,
            target_types,
            private_instance_methods,
            arrays_may_shrink: _,
            declares_conversion_members: _,
            number_text,
            number_integer_text,
            implicit_number_text: _,
            number_helpers,
            number_fixed,
            number_exponential,
            number_precision,
            number_radix,
            bigint_radix,
            bigint_helpers,
            string_chars,
            number_parse,
            number_from_string,
            number_of_bigint: _,
            behaviour_call_helpers,
            behaviour_call_abis,
            handover_candidates,
            behaviour_export_abi,
            export_names,
            authored_raises: _,
            behaviour_wiring_fields: _,
            checked_results,
            sliced_callees,
            // The code itself, which `Next::after` walks.
            functions: _,
            fields: _,
            modules: _,
            module_origins,
            objects,
            entries,
            selection: _,
        } = program;
        for set in [
            absent_exprs,
            permutation_stores,
            present_exprs,
            asserted_reads,
            filled_reads,
            captured_narrowed_reads,
            written_calls,
            narrowed_field_reads,
            unity_reads,
            captured_unity_reads,
            suspensions,
        ] {
            set.iter().for_each(|&id| self.named_expression(id));
        }
        for &id in capture_creations
            .keys()
            .chain(tested_types.keys())
            .chain(read_references.keys())
            .chain(tuple_rows.keys())
            .chain(operand_types.keys())
            .chain(target_types.keys())
        {
            self.named_expression(id);
        }
        self.literal_reads(literals);
        for (expr, function, receiver, arguments) in checked_direct_calls.identities() {
            if let Some(receiver) = receiver {
                self.named_expression(receiver);
            }
            self.named_expression(expr);
            self.named_function(function);
            arguments.iter().for_each(|&id| self.named_expression(id));
        }
        for &id in capture_parameters.keys().chain(source_parameters) {
            self.named_binding(id);
        }
        let ModuleOrigins {
            declared,
            statements,
            frozen,
        } = module_origins;
        for &id in declared.iter().map(|(id, _)| id).chain(frozen) {
            self.named_binding(id);
        }
        let bigint = bigint_helpers
            .iter()
            .flat_map(|helpers| helpers.functions());
        let helpers = [
            number_text,
            number_integer_text,
            number_fixed,
            number_exponential,
            number_precision,
            number_radix,
            bigint_radix,
            string_chars,
            number_parse,
            number_from_string,
        ];
        for set in [
            resumed_functions,
            number_helpers,
            behaviour_call_helpers,
            checked_results,
            private_instance_methods,
            sliced_callees,
            statements,
        ] {
            set.iter().for_each(|&id| self.named_function(id));
        }
        for id in behaviour_call_abis
            .keys()
            .chain(export_names.keys())
            .copied()
            .chain(helpers.into_iter().flatten().copied())
            .chain(bigint)
            .chain(entries.iter().map(|entry| entry.method))
        {
            self.named_function(id);
        }
        for receipt in behaviour_call_abis
            .values()
            .flat_map(|call| &call.scalar_array_reads)
        {
            self.named_expression(receipt.allocation);
            self.named_expression(receipt.positions);
            self.named_expression(receipt.presence);
        }
        for candidate in handover_candidates {
            self.named_function(candidate.copy);
            self.named_function(candidate.owner);
        }
        for method in unexported_methods {
            self.named_function(FunctionId(method.identity));
        }
        if let Some(abi) = behaviour_export_abi {
            for &id in abi
                .methods
                .iter()
                .flat_map(|method| &method.received_arrays)
            {
                self.named_expression(id);
            }
            for receipt in abi
                .methods
                .iter()
                .filter_map(|method| method.scalar_array_result.as_ref())
            {
                self.named_function(receipt.wrapper);
                self.named_function(receipt.handler);
                self.named_expression(receipt.initializer);
                self.named_binding(receipt.binding);
                for pair in &receipt.pairs {
                    self.named_expression(pair.positions.1);
                    self.named_expression(pair.presence.1);
                }
            }
            for method in &abi.omitted_methods {
                self.named_function(FunctionId(method.identity));
            }
        }
        self.object_facts(objects);
    }

    fn literal_reads(&mut self, literals: &LiteralReads) {
        let LiteralReads {
            call_stores,
            ordinary_constants,
            relying,
            fresh_record_members,
            narrowed_presence,
            predicate_values,
            tests,
            narrowed_tests,
            whole_kind_tests,
            unnarrowed,
            claimed,
            // Positions, and only of a program that is refused.
            outdated: _,
        } = literals;
        ordinary_constants
            .keys()
            .for_each(|&id| self.named_expression(id));
        for set in [
            call_stores,
            relying,
            fresh_record_members,
            predicate_values,
            narrowed_tests,
            unnarrowed,
        ] {
            set.iter().for_each(|&id| self.named_expression(id));
        }
        for &id in narrowed_presence
            .keys()
            .chain(whole_kind_tests.keys())
            .chain(claimed.keys())
            .chain(tests.keys())
        {
            self.named_expression(id);
        }
    }

    /// The identities that the class, view and ready-object tables hold.
    fn object_facts(&mut self, objects: &Objects) {
        let Objects {
            declaration_order: _,
            owner_reference_shapes: _,
            remote_reference_views: _,
            optional_fields: _,
            required_fields: _,
            unmarked_required_fields: _,
            views,
            array_layouts: _,
            function_views: _,
            instance_copies: _,
            shapes,
            // `visit::program` walks their initializers, those nested in `shapes` excepted.
            persistent: _,
            constructors,
            classes,
            super_calls: _,
            json_this,
            constructor_methods,
            statics,
            static_this: _,
            static_super: _,
            static_initializer_this: _,
            static_this_tests: _,
            static_receivers: _,
            static_accessor_receivers: _,
            static_field_reads: _,
            static_field_writes: _,
            static_copies,
            headers: _,
            valued: _,
        } = objects;
        views.values().for_each(|view| self.view_facts(view));
        for class in classes.values() {
            self.class_facts(class);
        }
        for class in statics.values() {
            let StaticClass {
                base: _,
                fields,
                methods,
                accessors,
            } = class;
            for &(_, id) in fields {
                self.named_binding(id);
            }
            methods
                .iter()
                .map(|(_, id)| *id)
                .chain(accessors.iter().copied())
                .for_each(|id| self.named_function(id));
        }
        for &id in constructors
            .values()
            .chain(constructor_methods)
            .chain(static_copies.keys())
        {
            self.named_function(id);
        }
        // Code that is no part of the tree yet: a pass places these texts and builds these
        // objects later, with the identities they have now.
        for field in shapes.values().flatten() {
            match field {
                ReadyField::Object(object) => {
                    if let Some(value) = &object.initializer {
                        Visit::expr(self, value);
                    }
                }
                ReadyField::Scalar(_) | ReadyField::ConstructedValue { .. } => {}
            }
        }
        for (_, text) in json_this.values().flatten() {
            Visit::expr(
                self,
                &Expr {
                    id: ExprId(0),
                    origin: Origin::default(),
                    kind: text.clone(),
                },
            );
        }
    }

    fn view_facts(&mut self, view: &View) {
        let View {
            members,
            implementations,
        } = view;
        for member in members.values() {
            let (first, second) = match member {
                ViewMember::Field {
                    ty: _,
                    get,
                    set,
                    defined_writes: _,
                    written: _,
                    selected_writes: _,
                } => (*get, *set),
                ViewMember::Method {
                    parameters: _,
                    rest: _,
                    result: _,
                    function,
                    function_value: _,
                    present,
                } => (*function, *present),
            };
            self.named_function(first);
            second.into_iter().for_each(|id| self.named_function(id));
        }
        for target in implementations.values().flat_map(HashMap::values) {
            match *target {
                ViewTarget::Method(id) | ViewTarget::Getter(id) | ViewTarget::Setter(id) => {
                    self.named_function(id);
                }
                ViewTarget::Accessors { getter, setter } => {
                    self.named_function(getter);
                    self.named_function(setter);
                }
                ViewTarget::Field(_) | ViewTarget::FieldCall(_) | ViewTarget::Absent => {}
            }
        }
    }

    fn class_facts(&mut self, class: &Class) {
        let Class {
            base: _,
            methods,
            constructor,
            field_accessors: _,
            fields: _,
            built: _,
            this_results,
        } = class;
        methods
            .iter()
            .map(|(_, id)| *id)
            .chain(*constructor)
            .chain(this_results.iter().copied())
            .for_each(|id| self.named_function(id));
    }
}

struct Renew<'a> {
    next: &'a mut Next,
    failed: Result<()>,
}

impl VisitMut for Renew<'_> {
    fn expr(&mut self, expr: &mut Expr) {
        match self.next.expression_id() {
            Ok(id) => expr.id = id,
            Err(error) => self.failed = Err(error),
        }
        visit_mut::walk_expr(self, expr);
    }
}
