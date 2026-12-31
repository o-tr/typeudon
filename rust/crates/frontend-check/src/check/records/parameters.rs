use super::*;

impl Records {
    pub(super) fn collect_parameter_patterns(
        &mut self,
        checker: &mut Checker,
        nodes: &[P<Node>],
    ) -> Vec<P<Type>> {
        let mut types = Vec::new();
        for &node in nodes {
            if node.kind() != Kind::Parameter || node.type_node().is_some() {
                continue;
            }
            let Some(pattern) = node
                .name()
                .filter(|name| name.kind() == Kind::ObjectBindingPattern)
            else {
                continue;
            };
            let ty = crate::check::element_types::type_at(checker, node);
            self.parameter_patterns.insert(ty, pattern);
            self.parameter_sources.insert(pattern);
            types.push(ty);
            // The binding pattern's implied initializer context is a distinct
            // checker type from the callable parameter's widened carrier.
            if let Some(initializer) = node.initializer()
                && let Some(context) =
                    checker.get_contextual_type_exported(initializer, ContextFlags::None)
            {
                self.parameter_patterns.insert(context, pattern);
                types.push(context);
            }
        }
        types
    }

    /// The rest bindings of object patterns that take their value from an initializer, with the
    /// type TypeScript gives them: an anonymous object of the properties the pattern did not name.
    pub(super) fn collect_rest_types(
        &mut self,
        checker: &mut Checker,
        nodes: &[P<Node>],
    ) -> Vec<P<Type>> {
        let mut types = Vec::new();
        for &node in nodes {
            if node.kind() != Kind::BindingElement
                || node.as_binding_element().dot_dot_dot_token().is_none()
                || !node
                    .parent()
                    .is_some_and(|parent| parent.kind() == Kind::ObjectBindingPattern)
            {
                continue;
            }
            let Some(name) = node.name().filter(|name| name.kind() == Kind::Identifier) else {
                continue;
            };
            let ty = crate::check::element_types::type_at(checker, name);
            if self.rest_types.insert(ty) {
                types.push(ty);
            }
        }
        types
    }
    /// The properties of a rest type as record fields: data properties only, none optional, in
    /// name order so that equal sets of properties share a layout.
    pub(super) fn rest_fields(
        &self,
        checker: &mut Checker,
        ty: P<Type>,
    ) -> Option<Vec<SourceField>> {
        if ty.flags() != TypeFlags::Object {
            return None;
        }
        let properties = checker.get_properties_of_type_exported(ty).to_vec();
        let mut fields = Vec::new();
        for property in properties {
            let flags = property.flags();
            if !flags.contains(SymbolFlags::Property)
                || flags.contains(SymbolFlags::Optional)
                || property.name() == "__proto__"
            {
                return None;
            }
            fields.push(SourceField {
                name: property.name().into(),
                ty: crate::check::element_types::symbol_type(checker, property),
                mutable: true,
                optional: false,
                role: FieldRole::Declared,
            });
        }
        if fields.is_empty() {
            return None;
        }
        fields.sort_by(|a, b| a.name.cmp(&b.name));
        Some(fields)
    }
    pub(super) fn parameter_fields(
        &self,
        checker: &mut Checker,
        ty: P<Type>,
        pattern: P<Node>,
    ) -> Option<Vec<SourceField>> {
        if ty.flags() != TypeFlags::Object || !self.nodes.contains(&pattern) {
            return None;
        }
        let mut fields = Vec::new();
        let properties = checker.get_properties_of_type_exported(ty).to_vec();
        for &element in pattern.as_binding_pattern().elements().nodes() {
            if element.kind() != Kind::BindingElement
                || element.as_binding_element().dot_dot_dot_token().is_some()
                || !element
                    .name()
                    .is_some_and(|name| name.kind() == Kind::Identifier)
            {
                return None;
            }
            let key = element
                .property_name_or_name()
                .filter(|key| key.kind() == Kind::Identifier)?;
            if key.text() == "__proto__"
                || fields
                    .iter()
                    .any(|field: &SourceField| field.name == key.text())
            {
                return None;
            }
            let property = properties
                .iter()
                .find(|symbol| symbol.name() == key.text())?;
            fields.push(SourceField {
                name: key.text().into(),
                ty: crate::check::element_types::symbol_type(checker, *property),
                mutable: true,
                optional: property.flags().contains(SymbolFlags::Optional),
                role: FieldRole::Declared,
            });
        }
        if fields.len() != properties.len() {
            return None;
        }
        fields.sort_by(|a, b| a.name.cmp(&b.name));
        Some(fields)
    }
    /// The mapped types that a type annotation names. Why collected from annotations: a mapped
    /// type has no declaration of its own, so no declaration walk reaches it.
    pub(super) fn collect_mapped_types(
        &self,
        checker: &mut Checker,
        nodes: &[P<Node>],
    ) -> Vec<P<Type>> {
        let mut types = Vec::new();
        for &node in nodes {
            if !matches!(node.kind(), Kind::TypeReference | Kind::MappedType) {
                continue;
            }
            let ty = crate::check::element_types::type_at(checker, node);
            if is_mapped(ty) && !types.contains(&ty) {
                types.push(ty);
            }
        }
        types
    }
    /// The properties of a mapped type over a record as record fields. Why the declarations of the
    /// original property decide: the mapped property keeps them, so a method or an accessor of the
    /// source type keeps the mapped type out exactly as it keeps the source type out.
    pub(super) fn mapped_fields(
        &self,
        checker: &mut Checker,
        ty: P<Type>,
    ) -> Option<Vec<SourceField>> {
        if !checker.get_index_infos_of_type_exported(ty).is_empty()
            || !checker
                .get_signatures_of_type_exported(ty, SignatureKind::Call)
                .is_empty()
            || !checker
                .get_signatures_of_type_exported(ty, SignatureKind::Construct)
                .is_empty()
        {
            return None;
        }
        let properties = checker.get_properties_of_type_exported(ty).to_vec();
        let mut fields = Vec::new();
        for property in properties {
            let declarations = property.declarations();
            let name = property.name();
            // Why no declaration is allowed: a property of a mapped type over a union of literals
            // (`Record<K, V>`) is made by the mapping and has none; one over a record keeps the
            // declarations of the source property, which decide as for the record itself.
            if !declarations.iter().all(|node| {
                self.nodes.contains(node)
                    && ((node.kind() == Kind::PropertyDeclaration
                        && node.parent().is_some_and(is_data_class))
                        || matches!(
                            node.kind(),
                            Kind::PropertySignature
                                | Kind::PropertyAssignment
                                | Kind::ShorthandPropertyAssignment
                        ))
            }) || name == "__proto__"
            {
                return None;
            }
            let optional = property.flags().contains(SymbolFlags::Optional);
            // Why not an `undefined` slot: a property that is omitted is looked up on
            // `Object.prototype`, so `toString` reads as a function in Node, not `undefined`.
            if optional && OBJECT_PROTOTYPE_MEMBERS.contains(&name) {
                return None;
            }
            fields.push(SourceField {
                name: name.into(),
                ty: crate::check::element_types::symbol_type(checker, property),
                mutable: !property
                    .check_flags()
                    .contains(tsrs_ast::CheckFlags::Readonly),
                optional,
                role: FieldRole::Declared,
            });
        }
        if fields.is_empty() {
            return None;
        }
        fields.sort_by(|a, b| a.name.cmp(&b.name));
        Some(fields)
    }
}
