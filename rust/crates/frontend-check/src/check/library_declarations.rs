//! Collect the exact default-library declarations used by intrinsic authentication.
use super::*;

pub(super) fn collect_math_declarations(lib: P<Node>, result: &mut MathDeclarations) {
    for &node in library_declarations(lib).iter() {
        let Some(name) = node.name().filter(|name| name.kind() == Kind::Identifier) else {
            continue;
        };
        if name.text() != "Math" {
            continue;
        }
        match node.kind() {
            Kind::VariableDeclaration => {
                result.variable = Some(node);
                result.globals.push(node);
            }
            Kind::InterfaceDeclaration => {
                result.globals.push(node);
                for member in node.as_interface_declaration().members().nodes() {
                    if member.kind() != Kind::MethodSignature {
                        continue;
                    }
                    let capability = match member
                        .name()
                        .filter(|name| name.kind() == Kind::Identifier)
                        .map(|name| name.text())
                    {
                        Some("abs") => Some(MathIntrinsic::Abs),
                        Some("floor") => Some(MathIntrinsic::Floor),
                        Some("trunc") => Some(MathIntrinsic::Trunc),
                        Some("ceil") => Some(MathIntrinsic::Ceil),
                        Some("round") => Some(MathIntrinsic::Round),
                        Some("fround") => Some(MathIntrinsic::Fround),
                        Some("imul") => Some(MathIntrinsic::Imul),
                        Some("clz32") => Some(MathIntrinsic::Clz32),
                        Some("pow") => Some(MathIntrinsic::Pow),
                        Some("sign") => Some(MathIntrinsic::Sign),
                        Some("sqrt") => Some(MathIntrinsic::Sqrt),
                        Some("random") => Some(MathIntrinsic::Random),
                        Some("hypot") => Some(MathIntrinsic::Hypot),
                        Some("exp") => Some(MathIntrinsic::Exp),
                        Some("log") => Some(MathIntrinsic::Log),
                        Some("atan") => Some(MathIntrinsic::Atan),
                        Some("atan2") => Some(MathIntrinsic::Atan2),
                        Some("cbrt") => Some(MathIntrinsic::Cbrt),
                        Some("asin") => Some(MathIntrinsic::Asin),
                        Some("acos") => Some(MathIntrinsic::Acos),
                        Some("log10") => Some(MathIntrinsic::Log10),
                        Some("log2") => Some(MathIntrinsic::Log2),
                        Some("sin") => Some(MathIntrinsic::Sin),
                        Some("cos") => Some(MathIntrinsic::Cos),
                        Some("tan") => Some(MathIntrinsic::Tan),
                        Some("expm1") => Some(MathIntrinsic::Expm1),
                        Some("log1p") => Some(MathIntrinsic::Log1p),
                        Some("asinh") => Some(MathIntrinsic::Asinh),
                        Some("acosh") => Some(MathIntrinsic::Acosh),
                        Some("atanh") => Some(MathIntrinsic::Atanh),
                        Some("sinh") => Some(MathIntrinsic::Sinh),
                        Some("cosh") => Some(MathIntrinsic::Cosh),
                        Some("tanh") => Some(MathIntrinsic::Tanh),
                        Some("max") => Some(MathIntrinsic::Max),
                        Some("min") => Some(MathIntrinsic::Min),
                        _ => None,
                    };
                    if let Some(capability) = capability {
                        result.members.push((*member, capability));
                    }
                }
            }
            _ => {}
        }
    }
}

pub(super) fn collect_array_declarations(
    lib: P<Node>,
    name: &str,
    declarations: &mut Vec<P<Node>>,
    lengths: &mut Vec<P<Node>>,
) {
    for &node in library_declarations(lib).iter() {
        if node
            .name()
            .filter(|name| name.kind() == Kind::Identifier)
            .is_none_or(|node_name| node_name.text() != name)
        {
            continue;
        }
        if matches!(
            node.kind(),
            Kind::InterfaceDeclaration | Kind::VariableDeclaration
        ) {
            declarations.push(node);
        }
        if node.kind() == Kind::InterfaceDeclaration {
            for member in node.as_interface_declaration().members().nodes() {
                if member.kind() == Kind::PropertySignature
                    && member
                        .name()
                        .filter(|name| name.kind() == Kind::Identifier)
                        .is_some_and(|name| name.text() == "length")
                {
                    lengths.push(*member);
                }
            }
        }
    }
}

pub(super) fn collect_scalar_constructor_declarations(
    lib: P<Node>,
    name: &str,
    declarations: &mut Vec<P<Node>>,
    signatures: &mut Vec<P<Node>>,
) {
    let constructor = format!("{name}Constructor");
    for &node in library_declarations(lib).iter() {
        if node
            .name()
            .filter(|n| n.kind() == Kind::Identifier)
            .is_some_and(|n| n.text() == name)
            && matches!(
                node.kind(),
                Kind::InterfaceDeclaration | Kind::VariableDeclaration
            )
        {
            declarations.push(node);
        }
        if node.kind() == Kind::InterfaceDeclaration
            && node.name().is_some_and(|name| name.text() == constructor)
        {
            declarations.push(node);
            for member in node.as_interface_declaration().members().nodes() {
                if member.kind() == Kind::CallSignature {
                    signatures.push(*member);
                }
            }
        }
    }
}

pub(super) fn collect_number_predicate_declarations(
    lib: P<Node>,
    result: &mut Vec<(P<Node>, NumberPredicate)>,
) {
    for (member, predicate) in [
        ("isInteger", NumberPredicate::Integer),
        ("isNaN", NumberPredicate::Nan),
        ("isFinite", NumberPredicate::Finite),
        ("isSafeInteger", NumberPredicate::SafeInteger),
    ] {
        let mut declarations = Vec::new();
        collect_constructor_member(lib, "NumberConstructor", member, &mut declarations);
        result.extend(declarations.into_iter().map(|node| (node, predicate)));
    }
}

pub(super) fn collect_number_to_string_declarations(lib: P<Node>, result: &mut Vec<P<Node>>) {
    collect_constructor_member(lib, "Number", "toString", result);
}

pub(super) fn collect_json_stringify_declarations(lib: P<Node>, result: &mut Vec<P<Node>>) {
    collect_constructor_member(lib, "JSON", "stringify", result);
}

pub(super) fn collect_number_to_fixed_declarations(lib: P<Node>, result: &mut Vec<P<Node>>) {
    collect_constructor_member(lib, "Number", "toFixed", result);
}

pub(super) fn collect_number_to_exponential_declarations(lib: P<Node>, result: &mut Vec<P<Node>>) {
    collect_constructor_member(lib, "Number", "toExponential", result);
}

pub(super) fn collect_number_to_precision_declarations(lib: P<Node>, result: &mut Vec<P<Node>>) {
    collect_constructor_member(lib, "Number", "toPrecision", result);
}

pub(super) fn collect_object_keys_declarations(lib: P<Node>, result: &mut Vec<P<Node>>) {
    collect_constructor_member(lib, "ObjectConstructor", "keys", result);
}

pub(super) fn collect_object_is_declarations(lib: P<Node>, result: &mut Vec<P<Node>>) {
    collect_constructor_member(lib, "ObjectConstructor", "is", result);
}

pub(super) fn collect_string_from_char_code_declarations(lib: P<Node>, result: &mut Vec<P<Node>>) {
    collect_constructor_member(lib, "StringConstructor", "fromCharCode", result);
}

pub(super) fn collect_string_from_code_point_declarations(lib: P<Node>, result: &mut Vec<P<Node>>) {
    collect_constructor_member(lib, "StringConstructor", "fromCodePoint", result);
}

pub(super) fn collect_bigint_as_n_declarations(lib: P<Node>, result: &mut Vec<(P<Node>, bool)>) {
    for (member, signed) in [("asUintN", false), ("asIntN", true)] {
        let mut found = Vec::new();
        collect_constructor_member(lib, "BigIntConstructor", member, &mut found);
        result.extend(found.into_iter().map(|declaration| (declaration, signed)));
    }
}

/// The method signature `member` of the interface `interface` in `lib`.
pub(super) fn collect_constructor_member(
    lib: P<Node>,
    interface: &str,
    member: &str,
    result: &mut Vec<P<Node>>,
) {
    for &node in library_declarations(lib).iter() {
        if node.kind() != Kind::InterfaceDeclaration
            || node
                .name()
                .is_none_or(|name| name.kind() != Kind::Identifier || name.text() != interface)
        {
            continue;
        }
        for signature in node.as_interface_declaration().members().nodes() {
            if signature.kind() == Kind::MethodSignature
                && signature
                    .name()
                    .is_some_and(|name| name.kind() == Kind::Identifier && name.text() == member)
            {
                result.push(*signature);
            }
        }
    }
}
