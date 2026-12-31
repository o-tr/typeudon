//! A `@SubBehaviour` field built with arguments, `new Decoder(4, "x")`, names a program of its own:
//! the importer attaches one component per site, and its constructor has to run with those
//! arguments. Udon builds nothing, so the arguments are folded into the program: the class's file
//! is compiled again with each constructor parameter given the argument as its default, as
//! `Decoder__<digest of the arguments>`, and the owner's `children` entry names that program.
//!
//! Why the parameter default and not a new statement: a behaviour constructor already runs before
//! the first event with the parameters' defaults as the only values anyone can pass, and the
//! constructor stage (`normalize/constructor_checks`) accepts exactly that form, so no second
//! way of giving a constructor its values exists to keep in step with it.
use super::sub_behaviour::ArgumentSite;
use super::*;
use crate::project::DerivedProgram;
use typeudon_frontend_registration::edit_set::EditSet;
use typeudon_frontend_registration::top_level;

impl Graph {
    /// The programs of the sites that pass arguments, and the program each field names.
    pub(super) fn derive_sub_behaviours(
        &mut self,
        sites: Vec<(PathBuf, ArgumentSite)>,
    ) -> Result<()> {
        for (from, site) in sites {
            // Every site is recorded, with the class itself as the program when it passes nothing:
            // the table is read by field and class, so a site of an unrelated class that reads the
            // same must make the lookup ambiguous instead of lending its program.
            let name = if site.arguments.is_empty() {
                site.class.clone()
            } else {
                let target = self.resolve(&from, &site.specifier)?;
                typeudon_hir::ensure_supported!(
                    target
                        .file_stem()
                        .is_some_and(|stem| stem == site.class.as_str()),
                    "{} is built with constructor arguments, so it must be imported from the file named after it",
                    site.class
                );
                let text = read_limited(&target, MAX_FILE_BYTES, "one source file")?;
                let text = with_constructor_arguments(&text, &site.class, &site.arguments)
                    .with_context(|| {
                        format!(
                            "{}: @SubBehaviour {} = new {}(...)",
                            from.display(),
                            site.field,
                            site.class
                        )
                    })?;
                let name = format!("{}__{:012x}", site.class, digest(&site.arguments));
                // One name must be one program: two classes of one name in different files, or
                // two argument lists with one digest, would otherwise share the first's text.
                match self.derived.iter().find(|program| program.name == name) {
                    Some(known) => typeudon_hir::ensure_supported!(
                        known.path == target && known.text == text,
                        "{} is built with constructor arguments from two different files or argument lists that share one program name",
                        site.class
                    ),
                    None => self.derived.push(DerivedProgram {
                        name: name.clone(),
                        path: target,
                        text,
                    }),
                }
                name
            };
            let entry = SubProgram {
                helper: site.helper.map(|owner| (from, owner)),
                field: site.field,
                class: site.class,
                program: name,
            };
            if !self.sub_programs.contains(&entry) {
                self.sub_programs.push(entry);
            }
        }
        Ok(())
    }
}

/// FNV-1a over the arguments' text, 48 bits of it. Why not a cryptographic digest: it only has to
/// tell two argument lists apart in a file name, and a collision is reported by the batch.
fn digest(arguments: &[String]) -> u64 {
    let mut hash = 0xcbf2_9ce4_8422_2325_u64;
    for argument in arguments {
        for byte in argument.bytes().chain([0x1f]) {
            hash = (hash ^ u64::from(byte)).wrapping_mul(0x0100_0000_01b3);
        }
    }
    hash & 0xffff_ffff_ffff
}

/// `text` with the first parameters of `class`'s constructor defaulting to `arguments`.
fn with_constructor_arguments(text: &str, class: &str, arguments: &[String]) -> Result<String> {
    let allocator = Allocator::default();
    let parsed = Parser::new(&allocator, text, SourceType::ts()).parse();
    let class = parsed
        .program
        .body
        .iter()
        .filter_map(top_level::declared_class)
        .find(|candidate| candidate.id.as_ref().is_some_and(|id| id.name == class));
    let Some(class) = class else {
        typeudon_hir::bail_unsupported!("the class is not declared in the file named after it");
    };
    // Why not check the arguments against the signatures: the `new` is already erased, and an
    // overload would admit calls the implementation's own parameter types do not.
    typeudon_hir::ensure_supported!(
        !class.body.body.iter().any(|element| matches!(element,
            ClassElement::MethodDefinition(method)
                if method.kind == MethodDefinitionKind::Constructor && method.value.body.is_none())),
        "a class built with constructor arguments cannot declare constructor overloads"
    );
    // The implementation, which is the one that can hold a default.
    let constructor = class.body.body.iter().find_map(|element| match element {
        ClassElement::MethodDefinition(method)
            if method.kind == MethodDefinitionKind::Constructor && method.value.body.is_some() =>
        {
            Some(&method.value)
        }
        _ => None,
    });
    let parameters = constructor.map_or(&[][..], |function| function.params.items.as_slice());
    typeudon_hir::ensure_supported!(
        arguments.len() <= parameters.len()
            && constructor.is_none_or(|function| function.params.rest.is_none()),
        "its constructor takes {} parameters, and the field passes {}",
        parameters.len(),
        arguments.len()
    );
    let mut edits = EditSet::new();
    for (parameter, argument) in parameters.iter().zip(arguments).rev() {
        let BindingPattern::BindingIdentifier(name) = &parameter.pattern else {
            typeudon_hir::bail_unsupported!(
                "a constructor parameter that is given an argument must be a plain name"
            );
        };
        typeudon_hir::ensure_supported!(
            !parameter.has_modifier() && parameter.decorators.is_empty(),
            "a constructor parameter that is given an argument cannot be a parameter property"
        );
        let annotation = parameter.type_annotation.as_ref().map_or("", |annotation| {
            &text[annotation.span.start as usize..annotation.span.end as usize]
        });
        let replacement = format!("{}{annotation} = {argument}", name.name);
        edits.replace(
            parameter.span.start as usize..parameter.span.end as usize,
            replacement,
        );
    }
    edits.apply(text)
}
