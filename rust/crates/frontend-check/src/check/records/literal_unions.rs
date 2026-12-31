//! The result of a function whose results are object literals of different shapes, which is one
//! record: `c ? { a } : { a, c }` has the type `{ a: number; c?: undefined } | { a: number; c:
//! boolean }`, and a record with every member, optional where some literal omits it, holds each.
//! Why here and not as a type written into the source: the layouts are given by the types the
//! checker already has, and a text stage would hold the program to a second check.
use super::*;
use crate::check::registration::SymbolAt as _;
use crate::wrappers;

impl Records {
    /// Select the actual record arm of an object union from the checked fresh
    /// literal. A class/interface member can never materialize a record literal.
    /// The physical layout can be widened by the ordinary holder-width pass;
    /// the source member's declared keys still say which authored keys need it.
    pub(super) fn object_union_literal_record(
        &self,
        checker: &mut Checker,
        literal: P<Type>,
        union: P<Type>,
    ) -> Option<(ShapeId, Vec<String>)> {
        let regular = checker.get_widened_type_exported(literal);
        let written: Vec<_> = checker
            .get_properties_of_type_exported(literal)
            .iter()
            .map(|property| property.name().to_owned())
            .collect();
        let mut fitting = Vec::new();
        for member in union.types().to_vec() {
            if self.class_shape(member).is_none()
                && self.interface_view(member).is_none()
                && let Some(shape) = self.known_shape(member)
                && checker.is_type_assignable_to_exported(regular, member)
            {
                fitting.push((member, shape));
            }
        }
        if fitting.len() > 1 {
            fitting.retain(|(_, shape)| {
                self.shapes.get(shape).is_some_and(|record| {
                    record
                        .fields
                        .iter()
                        .all(|field| written.contains(&field.name))
                        && written.len() == record.fields.len()
                })
            });
        }
        let [(member, shape)] = fitting.as_slice() else {
            return None;
        };
        let declared = checker.get_properties_of_type_exported(*member);
        let excess = written
            .into_iter()
            .filter(|name| !declared.iter().any(|property| property.name() == name))
            .collect();
        Some((*shape, excess))
    }

    /// The same selected record after the shared width pass. If the source
    /// names a key outside its record arm, the literal's own authenticated
    /// physical layout must be that arm's layout before we publish a carrier.
    pub fn checked_object_union_literal_layout(
        &self,
        checker: &mut Checker,
        node: P<Node>,
        union: P<Type>,
        udon_int: Option<P<Type>>,
    ) -> anyhow::Result<Option<ShapeId>> {
        let literal = checker.type_at(node);
        let Some((shape, excess)) = self.object_union_literal_record(checker, literal, union)
        else {
            return Ok(None);
        };
        if let Some(name) = excess.first()
            && (self.shape_at_object_literal(checker, node, udon_int) != Some(shape)
                || !self.shapes.get(&shape).is_some_and(|layout| {
                    excess.iter().all(|name| layout.field_named(name).is_some())
                }))
        {
            return Err(typeudon_hir::Unsupported::reject(format!(
                "object literal property `{name}` is not a property of the record it is held as"
            )));
        }
        Ok(Some(shape))
    }

    /// The unions of object literal types that functions return, with the arms entered as records:
    /// the members the checker adds to an arm for a property only another arm writes are no
    /// members of it.
    pub(super) fn collect_literal_unions(
        &mut self,
        checker: &mut Checker,
        nodes: &[P<Node>],
    ) -> Vec<P<Type>> {
        let mut arms = Vec::new();
        for &node in nodes {
            let mut spread_literals = Vec::new();
            let ty = match node.kind() {
                Kind::SpreadAssignment => {
                    let Some((ty, literals)) = spread_literal_union(checker, node) else {
                        continue;
                    };
                    spread_literals = literals;
                    ty
                }
                _ if tsrs_ast::is_function_like(node) => {
                    let signature = checker.get_signature_from_declaration_exported(node);
                    checker.get_return_type_of_signature_exported(signature)
                }
                // Why these expressions too: a literal union reaches a spread, a conditional or a
                // member value without being the result of any function.
                // Why only where no type is expected: an expected type lays the literals out as
                // the arms it names, which a merged layout would take from them.
                Kind::ObjectLiteralExpression | Kind::ConditionalExpression
                    if checker
                        .get_contextual_type_exported(node, ContextFlags::None)
                        .is_none() =>
                {
                    crate::check::element_types::type_at(checker, node)
                }
                Kind::VariableDeclaration if node.type_node().is_none() => match node.name() {
                    Some(name) => crate::check::element_types::type_at(checker, name),
                    None => continue,
                },
                _ => continue,
            };
            let spread = match node.kind() {
                Kind::VariableDeclaration => node
                    .initializer()
                    .is_some_and(|value| self.spreads_an_arm_union(checker, value)),
                _ => self.spreads_an_arm_union(checker, node),
            };
            if !is_literal_union(ty) || spread {
                continue;
            }
            if node.kind() == Kind::ObjectLiteralExpression {
                self.literal_union_nodes.insert(node, ty);
            }
            if !spread_literals.is_empty() {
                self.spread_literal_nodes.insert(node, ty);
                self.spread_literal_nodes
                    .extend(spread_literals.into_iter().map(|literal| (literal, ty)));
            }
            if !self.literal_unions.contains(&ty) {
                self.literal_unions.push(ty);
            }
            self.literal_arms.extend(ty.types().iter().copied());
            arms.extend_from_slice(ty.types());
        }
        arms
    }

    /// Whether `node` is an object literal that spreads a union told apart by a property: its
    /// arms are laid out for the union's view, which a merged layout would hide.
    fn spreads_an_arm_union(&self, checker: &mut Checker, node: P<Node>) -> bool {
        if node.kind() != Kind::ObjectLiteralExpression {
            return false;
        }
        let mut found = false;
        node.for_each_child(&mut |child| {
            if child.kind() == Kind::SpreadAssignment
                && let Some(expression) = child.expression()
            {
                let ty = crate::check::element_types::type_at(checker, expression);
                found |= ty.flags() == TypeFlags::Union
                    && ty.types().iter().all(|arm| self.arms.contains_key(arm));
            }
            false
        });
        found
    }

    /// The shared layout of the independently authenticated record values.
    /// Why by the node: the checker can rebuild a spread type on each query.
    pub fn literal_or_spread_shape(&self, node: P<Node>) -> Option<ShapeId> {
        if let Some(&shape) = self.fresh_spreads.get(&node) {
            return Some(shape);
        }
        if let Some(&ty) = self.spread_literal_nodes.get(&node)
            && !self.view_types.contains_key(&ty)
            && ty.types().iter().all(|arm| !self.arms.contains_key(arm))
            && let Some(shape) = self.merged_literal_union(ty)
        {
            return Some(shape);
        }
        let ty = self.literal_union_nodes.get(&node)?;
        self.known_types.get(ty).copied()
    }

    /// The members of the layout that holds every member of the layouts in `shapes`, optional where
    /// a layout lacks it, or none where two layouts disagree on a member's role or type.
    pub(super) fn join_class_fields(
        &self,
        shapes: &[ShapeId],
        mapping: &impl Fn(ShapeId) -> ShapeId,
    ) -> Option<Vec<RecordField>> {
        let mut names: Vec<&String> = shapes
            .iter()
            .flat_map(|shape| &self.shapes[shape].fields)
            .map(|field| &field.name)
            .collect();
        names.sort();
        names.dedup();
        names
            .into_iter()
            .map(|name| {
                let owners: Vec<&RecordField> = shapes
                    .iter()
                    .filter_map(|shape| {
                        self.shapes[shape]
                            .fields
                            .iter()
                            .find(|field| field.name == *name)
                    })
                    .collect();
                let optional = owners.len() != shapes.len() || owners.iter().any(|f| f.optional);
                let mut ty = owners[0].ty.map_shapes(mapping);
                for owner in &owners[1..] {
                    if owner.role != owners[0].role {
                        return None;
                    }
                    ty = ty.join(owner.ty.map_shapes(mapping)).ok()?;
                }
                Some(RecordField {
                    identity: owners[0].identity,
                    name: name.clone(),
                    ty: ValueType {
                        undefined: ty.undefined || optional,
                        ..ty
                    },
                    mutable: owners.iter().any(|field| field.mutable),
                    optional,
                    role: owners[0].role,
                })
            })
            .collect()
    }

    /// The layout of a union of object literals that the checker made of the types of one member
    /// of the arms of another union: its arms are laid out, and the arms of a merged union share a
    /// layout. Why by the arms: the checker builds such a union again on each query.
    pub(super) fn merged_literal_union(&self, ty: P<Type>) -> Option<ShapeId> {
        if !is_literal_union(ty) {
            return None;
        }
        let mut shapes = ty.types().iter().map(|arm| self.known_types.get(arm));
        let first = shapes.next()??;
        shapes.all(|shape| shape == Some(first)).then_some(*first)
    }

    /// The classes of layouts that the groups join: a layout in two groups puts them in one class.
    fn literal_classes(groups: &[Vec<ShapeId>]) -> Vec<Vec<ShapeId>> {
        let mut classes: Vec<Vec<ShapeId>> = Vec::new();
        for group in groups {
            let (joined, apart): (Vec<_>, Vec<_>) = std::mem::take(&mut classes)
                .into_iter()
                .partition(|class| class.iter().any(|shape| group.contains(shape)));
            classes = apart;
            let mut merged = group.clone();
            for class in joined {
                for shape in class {
                    if !merged.contains(&shape) {
                        merged.push(shape);
                    }
                }
            }
            classes.push(merged);
        }
        classes
    }

    /// Gives the arms of each union of object literals one layout: every member of any arm, in
    /// order, optional where an arm lacks it, and of the type that joins the arm's types.
    /// Why not a union of the layouts: an object is read by the ordinal of a member in its layout,
    /// which two layouts do not share.
    pub(super) fn merge_literal_unions(&mut self) {
        let mut replacement: HashMap<ShapeId, ShapeId> = HashMap::default();
        let mut layouts: HashMap<ShapeId, Vec<RecordField>> = HashMap::default();
        let mut groups: Vec<Vec<ShapeId>> = Vec::new();
        let mut wholes: Vec<(P<Type>, ShapeId)> = Vec::new();
        for whole in std::mem::take(&mut self.literal_unions) {
            let union = whole.types().to_vec();
            // Why left alone: the arms of a union told apart by a property have layouts of their
            // own that the union's view dispatches on.
            if union.iter().any(|arm| self.arms.contains_key(arm)) {
                continue;
            }
            let mut shapes: Vec<ShapeId> = Vec::new();
            for arm in &union {
                match self.known_types.get(arm) {
                    Some(shape) if shapes.contains(shape) => {}
                    Some(shape) => shapes.push(*shape),
                    None => {
                        shapes.clear();
                        break;
                    }
                }
            }
            if shapes.len() >= 2 {
                wholes.push((whole, shapes[0]));
                groups.push(shapes);
            }
        }
        // Why unions that share an arm layout are one class: the arm has one layout, which every
        // union that holds it must agree on.
        // Why the records that arms hold in one member join the class too: the member of the
        // merged layout has one type, and the records of the arms are its values.
        let mut classes = Self::literal_classes(&groups);
        loop {
            let mut joined: Vec<Vec<ShapeId>> = Vec::new();
            for class in &classes {
                let names: HashSet<&String> = class
                    .iter()
                    .flat_map(|shape| &self.shapes[shape].fields)
                    .map(|field| &field.name)
                    .collect();
                let mut names: Vec<&String> = names.into_iter().collect();
                names.sort();
                for name in names {
                    let mut held: Vec<ShapeId> = Vec::new();
                    for shape in class {
                        if let Some(field) =
                            self.shapes[shape].fields.iter().find(|f| f.name == *name)
                            && let Some(PayloadKind::Object(inner)) = field.ty.payload
                            && !held.contains(&inner)
                        {
                            held.push(inner);
                        }
                    }
                    if held.len() >= 2
                        && !classes
                            .iter()
                            .any(|class| held.iter().all(|s| class.contains(s)))
                    {
                        joined.push(held);
                    }
                }
            }
            if joined.is_empty() {
                break;
            }
            groups.extend(joined);
            classes = Self::literal_classes(&groups);
        }
        let mut merged: HashSet<ShapeId> = HashSet::default();
        // Why the layouts a class joins are mapped to their identities before the members are
        // joined: the members of two arms hold the records of the arms, which one class makes one.
        // Why a class that cannot be laid out is left out and the rest tried again: a member that
        // holds a record of that class is then not mapped to one layout.
        let mut live: Vec<bool> = vec![true; classes.len()];
        let mut laid: Vec<Option<Vec<RecordField>>> = vec![None; classes.len()];
        loop {
            let planned: HashMap<ShapeId, ShapeId> = classes
                .iter()
                .zip(&live)
                .filter(|(_, live)| **live)
                .flat_map(|(shapes, _)| shapes[1..].iter().map(|shape| (*shape, shapes[0])))
                .collect();
            let mapping = |shape: ShapeId| planned.get(&shape).copied().unwrap_or(shape);
            let mut failed = false;
            for (index, shapes) in classes.iter().enumerate() {
                if !live[index] {
                    continue;
                }
                let fields = self.join_class_fields(shapes, &mapping);
                if fields.is_none() {
                    live[index] = false;
                    failed = true;
                }
                laid[index] = fields;
            }
            if !failed {
                break;
            }
        }
        for (shapes, fields) in classes.iter().zip(laid) {
            let Some(fields) = fields else {
                continue;
            };
            let identity = shapes[0];
            for shape in &shapes[1..] {
                replacement.insert(*shape, identity);
            }
            layouts.insert(identity, fields);
            merged.extend(shapes.iter().copied());
        }
        // Why only a union whose class merged: the layout of any other has one arm's ordinals.
        for (whole, shape) in wholes {
            if merged.contains(&shape) {
                self.known_types.insert(whole, shape);
            }
        }
        self.apply_layouts(&replacement, layouts);
    }

    /// Replaces the layouts in `replacement` by the ones they stand for, and lays out `layouts`.
    pub(super) fn apply_layouts(
        &mut self,
        replacement: &HashMap<ShapeId, ShapeId>,
        layouts: HashMap<ShapeId, Vec<RecordField>>,
    ) {
        let map = |shape: ShapeId| replacement.get(&shape).copied().unwrap_or(shape);
        let unstored_keys: HashSet<ShapeId> = self
            .shapes
            .iter()
            .filter(|(_, layout)| layout.unstored_keys)
            .map(|(shape, _)| map(*shape))
            .collect();
        self.shapes
            .retain(|shape, _| !replacement.contains_key(shape));
        self.widened
            .retain(|shape| !replacement.contains_key(shape));
        self.widened_declared_optional
            .retain(|shape| !replacement.contains_key(shape));
        self.shared = self.shared.iter().map(|shape| map(*shape)).collect();
        self.replaceable = self.replaceable.iter().map(|shape| map(*shape)).collect();
        self.seeded = self.seeded.iter().map(|shape| map(*shape)).collect();
        self.regexp_value_shape = self.regexp_value_shape.map(map);
        for (identity, fields) in layouts {
            self.shapes.insert(
                identity,
                RecordShape {
                    fields,
                    unstored_keys: unstored_keys.contains(&identity),
                },
            );
        }
        for shape in self.shapes.values_mut() {
            for field in &mut shape.fields {
                field.ty = field.ty.map_shapes(&map);
            }
        }
        self.keys.rewrite(|(_, key, shape)| {
            *shape = map(*shape);
            for field in key {
                field.ty = field.ty.map_shapes(&map);
            }
        });
        for (mut key, tags) in std::mem::take(&mut self.arm_keys) {
            for field in &mut key {
                field.ty = field.ty.map_shapes(&map);
            }
            self.arm_keys.entry(key).or_default().extend(tags);
        }
        for shape in self.known_types.values_mut() {
            *shape = map(*shape);
        }
    }

    /// Gives layouts that became the same after child layouts were joined one identity.
    /// Why: joining two child layouts rewrites the field types of the records that hold them, so
    /// two parent layouts that differed only in the child identity become identical; keeping
    /// both lets a generic instance merge them into one and refuse the mismatch with the text.
    pub(super) fn merge_equal_layouts(&mut self) {
        loop {
            let mut groups: HashMap<(Option<u32>, &[FieldKey]), Vec<ShapeId>> = HashMap::default();
            for (owner, key, shape) in &self.keys {
                if !self.shapes.contains_key(shape) || self.class_type(*shape).is_some() {
                    continue;
                }
                groups
                    .entry((*owner, key.as_slice()))
                    .or_default()
                    .push(*shape);
            }
            let same_layout = |a: &RecordShape, b: &RecordShape| {
                a.fields.len() == b.fields.len()
                    && a.fields.iter().zip(&b.fields).all(|(x, y)| {
                        x.name == y.name
                            && x.ty == y.ty
                            && x.mutable == y.mutable
                            && x.optional == y.optional
                            && x.role == y.role
                    })
            };
            let mut replacement: HashMap<ShapeId, ShapeId> = HashMap::default();
            for shapes in groups.values() {
                let mut unique: Vec<ShapeId> = Vec::new();
                for shape in shapes {
                    if !unique.contains(shape) {
                        unique.push(*shape);
                    }
                }
                unique.sort_unstable_by_key(|shape| shape.0);
                let Some((&canonical, rest)) = unique.split_first() else {
                    continue;
                };
                let layout = &self.shapes[&canonical];
                for &other in rest {
                    if same_layout(layout, &self.shapes[&other]) {
                        replacement.insert(other, canonical);
                    }
                }
            }
            if replacement.is_empty() {
                return;
            }
            for (&from, &to) in &replacement {
                if self.widened.remove(&from) {
                    self.widened.insert(to);
                }
                if self.widened_declared_optional.remove(&from) {
                    self.widened_declared_optional.insert(to);
                }
                if self.shared.remove(&from) {
                    self.shared.insert(to);
                }
                if self.replaceable.remove(&from) {
                    self.replaceable.insert(to);
                }
                if self.seeded.remove(&from) {
                    self.seeded.insert(to);
                }
            }
            self.apply_layouts(&replacement, HashMap::default());
        }
    }
}

/// The context of a spread comes from the record being built; it does not choose
/// the layout of the operand. Only use the literal-union merger when the actual
/// branch allocations are exactly the checker's non-null data record members.
pub(super) fn spread_literal_union(
    checker: &mut Checker,
    spread: P<Node>,
) -> Option<(P<Type>, Vec<P<Node>>)> {
    let parent = spread.parent()?;
    if parent.kind() != Kind::ObjectLiteralExpression || crate::check::is_written(parent) {
        return None;
    }
    let operand = plain_expression(spread.expression()?)?;
    if operand.kind() != Kind::ConditionalExpression {
        return None;
    }
    let ty = crate::check::element_types::type_at(checker, operand);
    if !is_literal_union(ty) {
        return None;
    }

    let mut declarations = HashSet::default();
    for arm in ty.types().iter() {
        let symbol = arm.symbol()?;
        let [literal] = symbol.declarations() else {
            return None;
        };
        declarations.insert(*literal);
    }
    let mut pending = vec![operand];
    let mut literals = Vec::new();
    while let Some(node) = pending.pop() {
        let node = plain_expression(node)?;
        match node.kind() {
            Kind::ConditionalExpression => {
                let cond = node.as_conditional_expression();
                pending.extend([cond.when_false(), cond.when_true()]);
            }
            Kind::ObjectLiteralExpression if declarations.remove(&node) => {
                // Do not strip genuine optional properties introduced by another
                // spread, or treat an accessor or method as an ordinary data slot.
                let mut data = true;
                node.for_each_child(&mut |property| {
                    data &= matches!(
                        property.kind(),
                        Kind::PropertyAssignment | Kind::ShorthandPropertyAssignment
                    );
                    false
                });
                if !data {
                    return None;
                }
                literals.push(node);
            }
            _ => return None,
        }
    }
    declarations.is_empty().then_some((ty, literals))
}

/// Wrappers that do not substitute another runtime value or assert a different shape.
pub(super) fn plain_expression(mut node: P<Node>) -> Option<P<Node>> {
    node = wrappers::skip_outer_expressions(node, wrappers::TYPED);
    Some(node)
}

/// Whether `ty` is a union of at least two object literal types.
fn is_literal_union(ty: P<Type>) -> bool {
    ty.flags() == TypeFlags::Union
        && ty.types().len() >= 2
        && ty.types().iter().all(|arm| {
            arm.flags() == TypeFlags::Object
                && matches!(
                    arm.symbol().map(|symbol| symbol.declarations()),
                    Some([literal]) if literal.kind() == Kind::ObjectLiteralExpression
                )
        })
}
