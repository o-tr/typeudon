//! Which variable carries each parameter and the result of a behaviour's method: UdonSharp's
//! layout rule, counted over the methods the classes of the behaviour's chain write. The program of
//! the behaviour and every program that calls it ask here.
use crate::hir::{BehaviourClassOrigin, BehaviourMemberOrigin};
use crate::hir::{Event, symbol_fragment};
use crate::shared::{BehaviourClass, OriginalClassDeclaration, WrittenMethod};
use typeudon_hir::{HashMap, HashSet};

/// The names one method is exported under.
#[derive(Clone, Debug)]
pub struct ExportNames {
    pub nominal_path: Option<Vec<BehaviourMemberOrigin>>,
    pub label: String,
    /// The variables of the parameters written as identifiers, in order.
    pub parameters: Vec<String>,
    /// The positions written as patterns. Normalization gives each a name of its own in the
    /// callee, which no caller passes: a destructured parameter is refused there.
    pub patterns: Vec<usize>,
    pub result: Option<String>,
    /// One variable carries each parameter, here and in every override: none is destructured, and
    /// no override adds or has a default or changes whether there is a rest parameter.
    pub plain: bool,
    pub defaulted: bool,
    pub rest: bool,
}

/// Whether an instance method of this name is the host's handler of an event, which takes no
/// counted name. The name alone answers, so that every program reading a class agrees: a program
/// that exports its methods compiles such a method as the handler or not at all. `Start` takes
/// counted names, as its export is not named by its arguments.
fn names_event(name: &str) -> bool {
    Event::from_method(name).is_some_and(|event| event != Event::START && event.forwarded_to_udon())
}

#[derive(Default)]
pub struct ExportLayout {
    ids: HashMap<String, u32>,
    methods: HashMap<(bool, String), ExportNames>,
    pub nominal_lineage: Option<Vec<BehaviourClassOrigin>>,
}

impl ExportLayout {
    /// The names of the methods of a behaviour whose chain of classes is `chain`, bases first.
    /// A method that overrides one above it is exported under that root's names, and only the
    /// static methods of the last class are counted. Every written method needs its original
    /// checked result fact, even if its name is not counted; neither endpoint can guess it.
    pub fn of_chain(chain: &[&[WrittenMethod]]) -> Option<Self> {
        let mut layout = Self::default();
        let mut declared = HashSet::default();
        for (depth, &methods) in chain.iter().enumerate() {
            for method in methods {
                let returns_value = method.result_slot?;
                if method.is_static && depth + 1 != chain.len() {
                    continue;
                }
                let key = (method.is_static, method.name.clone());
                let plain = method.parameters.iter().all(Option::is_some);
                if !declared.insert(key.clone()) {
                    if let Some(root) = layout.methods.get_mut(&key) {
                        if let Some(path) = root.nominal_path.as_mut() {
                            if let Some(origin) = &method.origin
                                && !path.iter().any(|prior| prior.class == origin.class)
                            {
                                path.push(origin.clone());
                            } else {
                                root.nominal_path = None;
                            }
                        }
                        root.plain &= plain
                            && method.rest == root.rest
                            && !method.defaulted
                            && !root.defaulted;
                    }
                    continue;
                }
                if !method.is_static && names_event(&method.name) {
                    continue;
                }
                let parameters: Vec<_> = method.parameters.iter().flatten().collect();
                let patterns = method
                    .parameters
                    .iter()
                    .enumerate()
                    .filter_map(|(position, name)| name.is_none().then_some(position))
                    .collect();
                let mut names = layout.count(
                    &method.name,
                    !method.parameters.is_empty(),
                    parameters.into_iter().map(String::as_str),
                    returns_value,
                );
                names.nominal_path = method.origin.clone().map(|origin| vec![origin]);
                names.patterns = patterns;
                names.plain = plain;
                names.defaulted = method.defaulted;
                names.rest = method.rest;
                layout.methods.insert(key, names);
            }
        }
        Some(layout)
    }

    /// Preserve actual nominal records only for a complete class chain. Layout
    /// naming is still available to existing consumers which have no such proof.
    pub fn of_classes(classes: &[&BehaviourClass], complete: bool) -> Option<Self> {
        let methods: Vec<_> = classes
            .iter()
            .map(|class| class.methods.as_slice())
            .collect();
        let mut layout = Self::of_chain(&methods)?;
        if complete {
            let lineage: Option<Vec<_>> =
                classes.iter().map(|class| class.origin.clone()).collect();
            layout.nominal_lineage = lineage.filter(|lineage| !lineage.is_empty());
        }
        Some(layout)
    }

    /// Rebind an actual checked class to the one recorded declaration in this
    /// complete class layout, then read only its member of the checked path.
    /// Both endpoints consume the same path, never a second name-only search.
    pub fn authenticated_path_member(
        &self,
        actual: &OriginalClassDeclaration,
        name: &str,
    ) -> Option<&BehaviourMemberOrigin> {
        let prefix = actual.prefix.text();
        let mut classes = self.nominal_lineage.as_ref()?.iter().filter(|class| {
            class.prefix == prefix && class.declaration_start == actual.declaration_start
        });
        let class = classes.next()?;
        if classes.next().is_some() {
            return None;
        }
        let path = self.get(false, name)?.nominal_path.as_ref()?;
        let mut members = path.iter().filter(|member| &member.class == class);
        let member = members.next()?;
        members.next().is_none().then_some(member)
    }

    pub fn get(&self, is_static: bool, name: &str) -> Option<&ExportNames> {
        self.methods.get(&(is_static, name.to_owned()))
    }

    /// Takes the next names for a method. Why public: a method the compiler adds is written by no
    /// class, so no caller names it, and it takes its names after all the written ones.
    pub fn count<'a>(
        &mut self,
        name: &str,
        has_parameters: bool,
        parameters: impl Iterator<Item = &'a str>,
        returns_value: bool,
    ) -> ExportNames {
        let fragment = symbol_fragment(name);
        let label = if has_parameters {
            self.unique(&fragment)
        } else {
            fragment.into_owned()
        };
        let parameters = parameters
            .map(|parameter| self.parameter(parameter))
            .collect();
        let result = returns_value.then(|| self.unique(&format!("{label}__ret")));
        ExportNames {
            nominal_path: None,
            label,
            parameters,
            patterns: Vec::new(),
            result,
            plain: true,
            defaulted: false,
            rest: false,
        }
    }

    /// Takes the next name of the variable of a parameter called `name`.
    pub fn parameter(&mut self, name: &str) -> String {
        self.unique(&format!("{}__param", symbol_fragment(name)))
    }

    /// `__<n>_<id>`, where `n` counts the earlier requests for `id`: UdonSharp's `GetUniqueID`.
    fn unique(&mut self, id: &str) -> String {
        let count = self.ids.entry(id.to_owned()).or_insert(0);
        let unique = format!("__{count}_{id}");
        *count += 1;
        unique
    }
}

/// A checked current class binding must point back to the exact original
/// nominal class before either endpoint may use one of its authored methods.
pub fn authenticated_class<'a>(
    written: &'a BehaviourClass,
    actual: &OriginalClassDeclaration,
) -> Option<&'a BehaviourClassOrigin> {
    let origin = written.origin.as_ref()?;
    (written.name == actual.linked_name
        && origin.prefix == actual.prefix.text()
        && origin.declaration_start == actual.declaration_start)
        .then_some(origin)
}
