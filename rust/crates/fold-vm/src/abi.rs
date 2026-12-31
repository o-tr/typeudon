//! The Udon ABI grammar, shared by the declaration importer and the UASM loader.
//! This decodes types and parameter direction, never semantic effects.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Direction {
    In,
    ByReference,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Parameter<'a> {
    pub ty: &'a str,
    pub direction: Direction,
}

#[derive(Clone, Copy, Debug)]
pub struct ExternAbi<'a> {
    pub class: &'a str,
    pub member: &'a str,
    parameters: &'a str,
    pub result: &'a str,
}

impl<'a> ExternAbi<'a> {
    pub fn parse(signature: &'a str) -> Option<Self> {
        let (class, rest) = signature.split_once(".__")?;
        let (front, result) = rest.rsplit_once("__")?;
        let (member, parameters) = front.split_once("__").unwrap_or((front, ""));
        if class.is_empty() || member.is_empty() || result.is_empty() {
            return None;
        }
        Some(Self {
            class,
            member,
            parameters,
            result,
        })
    }

    pub fn parameters(&self) -> impl Iterator<Item = Parameter<'a>> {
        self.parameters
            .split('_')
            .filter(|name| !name.is_empty())
            .map(|name| match name.strip_suffix("Ref") {
                Some(ty) => Parameter {
                    ty,
                    direction: Direction::ByReference,
                },
                None => Parameter {
                    ty: name,
                    direction: Direction::In,
                },
            })
    }

    pub fn has_reference(&self) -> bool {
        self.parameters()
            .any(|p| p.direction == Direction::ByReference)
            || self.result.ends_with("Ref")
    }

    pub fn returns(&self) -> bool {
        self.result != "SystemVoid"
    }
}

/// Whether the stack operands consist of inputs alone, or inputs followed by one result.
/// None at the query boundary means the receiver or another input may be overwritten,
/// or no contract was supplied. A void return is not by itself an all-input contract.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OperandLayout {
    InputsOnly,
    ResultLast,
}

impl OperandLayout {
    pub fn from_read_only_abi(signature: &str) -> Option<Self> {
        let abi = ExternAbi::parse(signature)?;
        if abi.has_reference() {
            return None;
        }
        Some(if abi.returns() {
            Self::ResultLast
        } else {
            Self::InputsOnly
        })
    }

    pub fn returns(self) -> bool {
        self == Self::ResultLast
    }
}
