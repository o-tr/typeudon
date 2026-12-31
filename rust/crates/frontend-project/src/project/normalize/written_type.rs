//! The one writer of a checked type in the names of the linked source.
//!
//! Every place that leaves a checked type in the linked text asks `LinkedTypes::write`: which
//! types can be written is decided here and nowhere else. A type it does not write has no spelling
//! here, and the caller refuses. A number literal that is not finite, which no type syntax writes,
//! is written `number`: the project was checked with the exact type already.
use crate::check::CheckedLibrarySet;
use tsrs_ast::{Kind, Node, Symbol, SymbolFlags};
use tsrs_checker::{Checker, ObjectFlags, SignatureKind, Type, TypeFlags};
use tsrs_compiler::Program;
use tsrs_core::P;
use typeudon_hir::HashMap;

/// Why a limit: a type can hold itself through the type arguments of its members.
const LARGEST: usize = 128;

pub(super) struct LinkedTypes<'a> {
    program: &'a Program,
    /// The linked name of each declaration of the project.
    names: &'a HashMap<P<Symbol>, String>,
    sets: std::cell::OnceCell<CheckedLibrarySet>,
}

/// A checked type as text, and the project declarations the text names.
pub(super) struct WrittenType {
    pub text: String,
    pub reaches: Vec<Reach>,
}

/// A declaration that a written type names.
pub(super) struct Reach {
    pub symbol: P<Symbol>,
    /// Whether the name stands where the text resolves whatever the declaration holds: as the
    /// whole type, the element of an array, or next to `null` and `undefined`. A type argument has
    /// to meet the constraint of its parameter, and the members of a union are compared.
    pub name_only: bool,
}

impl<'a> LinkedTypes<'a> {
    pub fn new(program: &'a Program, names: &'a HashMap<P<Symbol>, String>) -> Self {
        Self {
            program,
            names,
            sets: std::cell::OnceCell::new(),
        }
    }

    /// `ty` as it is written at `at`.
    ///
    /// Why not `type_to_string`: that prints the name as written in the declaring file, which the
    /// linked source renamed and may have dropped; the text must use the linked name and report
    /// the declaration so that it is kept.
    pub fn write(&self, checker: &mut Checker, ty: P<Type>, at: P<Node>) -> Option<WrittenType> {
        let mut writer = Writer {
            types: self,
            checker,
            at,
            reaches: Vec::new(),
            name_only: true,
            budget: LARGEST,
        };
        let text = writer.write(ty)?;
        Some(WrittenType {
            text,
            reaches: writer.reaches,
        })
    }
}

struct Writer<'a, 'c> {
    types: &'c LinkedTypes<'a>,
    checker: &'c mut Checker,
    at: P<Node>,
    reaches: Vec<Reach>,
    /// What `Reach::name_only` says of a name at the place being written.
    name_only: bool,
    budget: usize,
}

impl Writer<'_, '_> {
    /// Writes `ty` where a name has to be more than resolved.
    fn write_compared(&mut self, ty: P<Type>) -> Option<String> {
        let outer = std::mem::replace(&mut self.name_only, false);
        let text = self.write(ty);
        self.name_only = outer;
        text
    }

    fn write(&mut self, ty: P<Type>) -> Option<String> {
        self.budget = self.budget.checked_sub(1)?;
        // Why before the alias: what is made of primitives needs no declaration to be kept.
        if let Some(text) = self.primitive(ty) {
            return Some(text);
        }
        if let Some(alias) = ty.alias()
            && alias.type_arguments().is_empty()
            && let Some(symbol) = alias.symbol()
            && let Some(name) = self.declared_name(symbol)
        {
            return Some(name);
        }
        let flags = ty.flags();
        if flags == TypeFlags::Union {
            return self.union(ty);
        }
        if flags != TypeFlags::Object {
            return None;
        }
        if ty.object_flags().contains(ObjectFlags::Anonymous) {
            return self.data(ty);
        }
        self.reference(ty)
    }

    fn primitive(&mut self, ty: P<Type>) -> Option<String> {
        let flags = ty.flags();
        // An enum member has the flag of its value next to `EnumLiteral`, and its own name.
        if flags.intersects(TypeFlags::EnumLike) {
            return None;
        }
        if flags.intersects(TypeFlags::Boolean) {
            return Some("boolean".into());
        }
        if flags == TypeFlags::Union {
            return ty
                .types()
                .iter()
                .all(|member| {
                    member.flags().intersects(
                        TypeFlags::StringLike
                            | TypeFlags::NumberLike
                            | TypeFlags::BooleanLike
                            | TypeFlags::BigIntLike
                            | TypeFlags::Void
                            | TypeFlags::Undefined
                            | TypeFlags::Null,
                    )
                })
                .then(|| self.union(ty))
                .flatten();
        }
        if flags == TypeFlags::Void {
            return Some("void".into());
        }
        crate::check::nameless_primitive(self.checker, ty)
    }

    fn union(&mut self, ty: P<Type>) -> Option<String> {
        let mut members: Vec<String> = Vec::new();
        let present = ty
            .types()
            .iter()
            .filter(|member| {
                !member
                    .flags()
                    .intersects(TypeFlags::Undefined | TypeFlags::Null)
            })
            .count();
        for &member in ty.types() {
            let text = if present > 1 {
                self.write_compared(member)
            } else {
                self.write(member)
            }?;
            if !members.contains(&text) {
                members.push(text);
            }
        }
        Some(members.join(" | "))
    }

    /// A class or interface of the project, or an array or `Set` of the library.
    fn reference(&mut self, ty: P<Type>) -> Option<String> {
        let symbol = ty.symbol()?;
        let arguments = typeudon_frontend_registration::type_arguments(self.checker, ty);
        if let Some(name) = self.declared_name(symbol) {
            // Declarations that merge agree on their type parameters.
            let parameters = symbol
                .declarations()
                .iter()
                .map(|declaration| declaration.type_parameters().len())
                .max()?;
            if arguments.len() != parameters {
                return None;
            }
            return self.applied(&name, arguments);
        }
        let name = symbol.name();
        if let [element] = *arguments
            && matches!(name, "Array" | "ReadonlyArray")
            && self
                .checker
                .resolve_name_exported(name, None, SymbolFlags::Type, false)
                == Some(symbol)
            && !self.hidden(name)
        {
            return Some(format!("{name}<{}>", self.write(element)?));
        }
        let sets = self
            .types
            .sets
            .get_or_init(|| CheckedLibrarySet::new(self.types.program, self.checker));
        let element = sets.element(self.checker, ty)?;
        (!self.hidden("Set")).then_some(())?;
        self.applied("Set", &[element])
    }

    fn applied(&mut self, name: &str, arguments: &[P<Type>]) -> Option<String> {
        if arguments.is_empty() {
            return Some(name.to_owned());
        }
        let arguments = arguments
            .iter()
            .map(|&argument| self.write_compared(argument))
            .collect::<Option<Vec<_>>>()?;
        Some(format!("{name}<{}>", arguments.join(", ")))
    }

    /// The linked name of a class, interface or type alias of the project, noting that it is
    /// reached.
    fn declared_name(&mut self, symbol: P<Symbol>) -> Option<String> {
        if !symbol
            .flags()
            .intersects(SymbolFlags::Class | SymbolFlags::Interface | SymbolFlags::TypeAlias)
        {
            return None;
        }
        let name = self.types.names.get(&symbol)?;
        if self.hidden(name) {
            return None;
        }
        self.reaches.push(Reach {
            symbol,
            name_only: self.name_only,
        });
        Some(name.clone())
    }

    /// Whether a type parameter in scope where the text goes has this name: the linker renames
    /// declarations of modules, not type parameters.
    fn hidden(&mut self, name: &str) -> bool {
        self.checker
            .resolve_name_exported(name, Some(self.at), SymbolFlags::Type, false)
            .is_some_and(|symbol| symbol.flags().intersects(SymbolFlags::TypeParameter))
    }

    /// The type of an object literal whose members are all written as `name: value`. A spread, a
    /// computed key, an accessor or a member that another arm adds is not in the literal's own
    /// text, so the type is not that of one literal.
    fn data(&mut self, ty: P<Type>) -> Option<String> {
        if !self.checker.get_index_infos_of_type_exported(ty).is_empty()
            || !self
                .checker
                .get_signatures_of_type_exported(ty, SignatureKind::Call)
                .is_empty()
            || !self
                .checker
                .get_signatures_of_type_exported(ty, SignatureKind::Construct)
                .is_empty()
        {
            return None;
        }
        let [literal] = ty.symbol()?.declarations() else {
            return None;
        };
        if literal.kind() != Kind::ObjectLiteralExpression {
            return None;
        }
        let fields = self.checker.get_properties_of_type_exported(ty);
        let members = literal.as_object_literal_expression().properties().nodes();
        if fields.is_empty() || fields.len() != members.len() || fields.len() > self.budget {
            return None;
        }
        let mut parts = Vec::new();
        for &field in fields {
            let [member] = field.declarations() else {
                return None;
            };
            if member.kind() != Kind::PropertyAssignment
                || member.parent() != Some(*literal)
                || field.flags().contains(SymbolFlags::Optional)
            {
                return None;
            }
            let name = member
                .name()
                .filter(|name| name.kind() == Kind::Identifier)?;
            let key = name.as_identifier().text();
            if key != field.name() || key == "__proto__" {
                return None;
            }
            let readonly = if self.checker.is_readonly_symbol_exported(field) {
                "readonly "
            } else {
                ""
            };
            let value = self.checker.get_type_of_symbol_exported(field);
            let text = self.write_compared(value)?;
            parts.push(format!("{readonly}{key}: {text};"));
        }
        Some(format!("{{ {} }}", parts.join(" ")))
    }
}
