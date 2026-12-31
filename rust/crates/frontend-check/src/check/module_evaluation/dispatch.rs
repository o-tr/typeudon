use super::*;
use crate::check::called_body::CalledBodies;
use crate::check::member_writes::WrittenNames;

#[derive(Default)]
pub(super) struct Dispatch {
    pub(super) classes: HashSet<P<Node>>,
    source: HashSet<P<Node>>,
    nodes: Vec<P<Node>>,
    calls: CalledBodies,
    members: HashMap<String, Vec<P<Node>>>,
    /// Why found at the first question: collecting the conversions of a generic copy asks none,
    /// and finding them types every write of the text.
    written: std::cell::OnceCell<WrittenNames>,
}

impl Dispatch {
    pub fn collect(&mut self, checker: &mut Checker, nodes: &[P<Node>]) {
        self.written.take();
        self.source.extend(nodes.iter().copied());
        self.nodes.extend_from_slice(nodes);
        for &node in nodes {
            if node.kind() == Kind::ClassDeclaration {
                self.classes.insert(node);
            }
            if matches!(
                node.kind(),
                Kind::MethodDeclaration | Kind::GetAccessor | Kind::SetAccessor
            ) && node.body().is_some()
                && let Some(symbol) = node
                    .name()
                    .and_then(|name| checker.get_symbol_at_location_exported(name))
            {
                self.members
                    .entry(symbol.name().to_owned())
                    .or_default()
                    .push(node);
            }
        }
    }

    /// Whether the source can put another function where a member of this name is.
    pub fn replaceable(&self, checker: &mut Checker, name: &str) -> bool {
        self.written
            .get_or_init(|| {
                let mut written = WrittenNames::default();
                for &node in &self.nodes {
                    written.record(checker, node);
                }
                written
            })
            .may_write(name)
    }

    /// Every node collected.
    pub fn nodes(&self) -> &[P<Node>] {
        &self.nodes
    }

    pub fn named(&self, name: &str) -> Vec<P<Node>> {
        self.members.get(name).cloned().unwrap_or_default()
    }

    /// The method whose name starts at byte `offset` of `source`.
    pub fn method_at(&self, source: &str, offset: u32) -> Option<P<Node>> {
        self.members.values().flatten().copied().find(|method| {
            method
                .name()
                .and_then(|name| name.global_pos())
                .is_some_and(|start| tsrs_scanner::skip_trivia(source, start) == offset)
        })
    }

    pub fn json_methods(
        &mut self,
        checker: &mut Checker,
        call: P<Node>,
        source: &str,
        checked: &CheckedSource,
    ) -> Option<Vec<P<Node>>> {
        use crate::check::{JsonOrder, ToJsonCall, registration::MemberAccess};
        let [argument] = call.arguments() else {
            return None;
        };
        let member = MemberAccess::checked(call.expression()?, checker)?;
        let site = crate::site::Site::of_tsrs(source, member.name())?;
        let writer = checked.host_calls.json_stringify_made.get(&site)?;
        let selected = match writer.order {
            JsonOrder::ToJson {
                call: ToJsonCall::Method(function),
                ..
            } => Some(self.method_at(source, function.0)?),
            _ => None,
        };
        self.calls
            .json_methods(checker, &self.nodes, *argument, writer, selected)
    }

    /// The class of the source that the `new` expression `node` constructs.
    pub fn constructed(&self, checker: &mut Checker, node: P<Node>) -> Option<P<Node>> {
        crate::check::called_body::named_class(checker, node)
            .filter(|class| self.classes.contains(class))
    }

    /// Whether `node` is typed as an instance of a class of the source.
    pub fn may_construct(&self, checker: &mut Checker, node: P<Node>) -> bool {
        let result = crate::check::element_types::type_at(checker, node);
        result.symbol().is_some_and(|symbol| {
            symbol
                .declarations()
                .iter()
                .any(|declaration| self.classes.contains(declaration))
        })
    }

    /// The one body that `call` runs, where the program proves one.
    pub fn called(&mut self, checker: &mut Checker, call: P<Node>) -> Option<P<Node>> {
        self.calls.of(checker, &self.nodes, call)
    }

    /// The members with a body that the access `access` may run.
    pub fn members(&mut self, checker: &mut Checker, access: P<Node>) -> Vec<P<Node>> {
        let symbol = match access.kind() {
            Kind::PropertyAccessExpression => {
                super::super::called_body::possible_symbol(checker, access)
            }
            Kind::ElementAccessExpression => checker.get_symbol_at_location_exported(access),
            _ => None,
        };
        let named = match symbol {
            // A narrowed structural type does not bound the concrete receiver's
            // declared type. Include every source implementation of this member.
            Some(symbol) => self.members.get(symbol.name()).cloned().unwrap_or_default(),
            // Unknown computed keys can select any accessor. Backend admission can
            // still reject the indexing operation independently.
            None => self.members.values().flatten().copied().collect(),
        };
        let Some(receiver) = access.expression() else {
            return named;
        };
        named
            .into_iter()
            .filter(|&member| self.calls.may_run(checker, &self.nodes, receiver, member))
            .collect()
    }

    pub fn held_methods(&mut self, checker: &mut Checker, access: P<Node>) -> Option<Vec<P<Node>>> {
        self.calls.held_methods(checker, &self.nodes, access)
    }

    /// Only the actual first comparison operand is inert. A later argument might be coerced,
    /// a spread hides its position, and a structurally typed receiver may run project code.
    pub fn comparison_operand(&mut self, checker: &mut Checker, call: P<Node>) -> Option<P<Node>> {
        use crate::check::shared_writes::flow::library::{CollectionCall, Method};
        let found = CollectionCall::of(checker, call)?;
        if found.method != Method::Compares {
            return None;
        }
        let access = tsrs_ast::skip_parentheses(call.expression()?).as_property_access_expression();
        if self.replaceable(checker, access.name().text())
            || !crate::check::array_calls::is_library_ordinary_array_method(checker, access.name())
            || !self
                .calls
                .holds_arrays(checker, &self.nodes, found.receiver)
        {
            return None;
        }
        let argument = *call.arguments().first()?;
        (argument.kind() != Kind::SpreadElement).then_some(argument)
    }

    /// The functions `expression` can hold, where it holds nothing but functions of the source.
    pub fn functions(
        &mut self,
        checker: &mut Checker,
        expression: P<Node>,
    ) -> Option<Vec<P<Node>>> {
        self.calls.functions(checker, &self.nodes, expression)
    }

    /// Whether `receiver` can hold no object but the one `literal` makes.
    pub fn holds_only(
        &mut self,
        checker: &mut Checker,
        receiver: P<Node>,
        literal: P<Node>,
    ) -> bool {
        self.calls
            .holds_only(checker, &self.nodes, receiver, literal)
    }

    pub fn is_source(&self, declaration: P<Node>) -> bool {
        self.source.contains(&declaration)
    }
}
