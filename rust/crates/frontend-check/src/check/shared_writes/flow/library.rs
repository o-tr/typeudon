//! The collection methods of the default library, by what each does with what the collection holds,
//! and which call runs one.

use super::widening;
use crate::check::value_flow::{Sink, sink, unwrapped};
use crate::check::{Checker, Kind, Node, P, Type, TypeFlags, array_calls, arrays};

/// What the argument of a storing method becomes in its receiver.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum StoredAs {
    /// A key of a `Map`.
    Key,
    /// An element, or a value of a `Map`.
    Element,
}

/// Which holders an ordinary array callback result introduces. Flattening a
/// returned array needs a separate result path.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum CallbackResultHolders {
    /// The result may be one of the receiver's elements (or no element).
    ReceiverElement,
    /// The result holds a subset of the receiver's elements.
    ReceiverElements,
    /// Each actual callback return is an element of the result.
    CallbackElements,
    /// The result holds the elements of each actual returned array, not the
    /// returned container or the receiver's elements by default.
    FlattenedCallbackElements,
}

/// How the actual callback return is used, independently of which receiver
/// elements the method may hand back.
#[derive(Clone, Copy)]
pub enum CallbackReturn {
    ToBoolean,
    Element,
    FlattenedElements,
}

/// A call of a method of a default-library collection. Why here: what such a call stores into its
/// receiver is one question, which each reader would else answer by the spelled name.
pub struct CollectionCall {
    pub call: P<Node>,
    pub(in crate::check) receiver: P<Node>,
    pub method: Method,
    callback_return: Option<CallbackReturn>,
}

impl CollectionCall {
    /// The call whose callee is the property access `access`.
    pub fn of_access(checker: &mut Checker, access: P<Node>) -> Option<Self> {
        if access.kind() != Kind::PropertyAccessExpression {
            return None;
        }
        let Sink::Callee(call) = sink(unwrapped(access)) else {
            return None;
        };
        let parts = access.as_property_access_expression();
        let name = parts.name();
        let (method, callback_return) = Method::classify(name.text())?;
        array_calls::is_library_collection_method(checker, name).then(|| Self {
            call,
            receiver: parts.expression(),
            method,
            callback_return,
        })
    }

    /// [`Self::of_access`] of the callee of `call`.
    pub fn of(checker: &mut Checker, call: P<Node>) -> Option<Self> {
        if call.kind() != Kind::CallExpression {
            return None;
        }
        let callee = tsrs_ast::skip_parentheses(call.expression()?);
        Self::of_access(checker, callee).filter(|found| found.call == call)
    }

    /// The selected ordinary array method's result holders. A typed array's
    /// map result coerces values, so the broad collection identity is not enough.
    pub(super) fn callback_result_holders(
        &self,
        checker: &mut Checker,
    ) -> Option<CallbackResultHolders> {
        let result = self.method.callback_result_holders()?;
        self.for_ordinary_array(checker, result)
    }

    pub(super) fn callback_return(&self, checker: &mut Checker) -> Option<CallbackReturn> {
        let role = self.callback_return?;
        self.for_ordinary_array(checker, role)
    }

    fn for_ordinary_array<T>(&self, checker: &mut Checker, role: T) -> Option<T> {
        let access = tsrs_ast::skip_parentheses(self.call.expression()?);
        let name = access.as_property_access_expression().name();
        if !array_calls::is_library_ordinary_array_method(checker, name)
            || self.method == Method::FlatMaps && self.flattened_object_element(checker).is_none()
        {
            return None;
        }
        Some(role)
    }

    /// Authenticate the source type of the one-level object sequence before
    /// following its actual element places. This is a holder role, not the
    /// later checked allocation/layout/no-stored-undefined admission proof.
    fn flattened_object_element(&self, checker: &mut Checker) -> Option<P<Type>> {
        let [callback] = self.call.arguments()[..] else {
            return None;
        };
        let callback = checker.get_type_at_location(callback);
        let returned = crate::check::types::single_callback_return_type(checker, callback)?;
        let result = checker.get_type_at_location(self.call);
        let element = ordinary_array_element(checker, returned)?;
        let output = ordinary_array_element(checker, result)?;
        (element.flags() == TypeFlags::Object
            && !checker.is_array_type_exported(element)
            && !arrays::is_tuple(element)
            && checker.is_type_identical_to(element, output))
        .then_some(element)
    }

    /// The arguments it stores, each with what it becomes. A spread one stores what it holds.
    pub(in crate::check) fn stored(&self) -> Vec<(P<Node>, StoredAs)> {
        self.call
            .arguments()
            .iter()
            .enumerate()
            .filter_map(|(at, &argument)| Some((argument, self.method.slot(at)?)))
            .collect()
    }

    /// Whether an actual argument of an ordinary Array operation is stored as
    /// an element without coercion. A typed array's fill, a bound or index
    /// argument, and any position following a spread do not prove this.
    pub(in crate::check) fn stores_ordinary_array_argument(
        &self,
        checker: &mut Checker,
        argument: P<Node>,
    ) -> bool {
        self.slot_of(argument) == Some(StoredAs::Element)
            && self.for_ordinary_array(checker, ()).is_some()
    }

    /// What `argument` becomes; `None` where it is not stored, or follows a spread, which leaves
    /// its position unknown.
    pub fn slot_of(&self, argument: P<Node>) -> Option<StoredAs> {
        let arguments = self.call.arguments();
        let at = arguments.iter().position(|&given| given == argument)?;
        let before = &arguments[..=at];
        if before
            .iter()
            .any(|given| given.kind() == Kind::SpreadElement)
        {
            return None;
        }
        self.method.slot(at)
    }
}

fn ordinary_array_element(checker: &mut Checker, ty: P<Type>) -> Option<P<Type>> {
    // The checker tests its actual global Array/ReadonlyArray target identities.
    (ty.flags() == TypeFlags::Object && checker.is_array_type_exported(ty))
        .then(|| arrays::array_item_type(checker, ty))
        .flatten()
}

/// What a method of an array, a `Set` or a `Map` does.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Method {
    /// Stores the arguments from the first position, the count of them, and answers the receiver
    /// where `answers_receiver`.
    Stores {
        from: usize,
        count: usize,
        answers_receiver: bool,
    },
    /// Takes out elements and answers them in a new array, and stores the arguments from the third.
    Splice,
    /// Compares an element with what the receiver holds; does not invoke that argument.
    Compares,
    /// Keeps nothing and answers nothing held.
    Reads,
    /// Answers a new collection of positions beside elements.
    Entries,
    /// Answers an array's positions, or a `Set`'s or `Map`'s own values or keys.
    Keys,
    /// Answers one element.
    Answers,
    /// Takes one element out and answers it.
    Takes,
    /// Answers a new collection of the same elements.
    Copies,
    /// Answers a new array of the receiver's elements and the arguments'.
    Concats,
    /// Answers the receiver.
    Chains,
    Sorts,
    /// Calls its argument with each element, and keeps nothing.
    Visits,
    /// Calls its argument with each element and answers one of them.
    Finds,
    /// Calls its argument with each element and answers a new array of some of them.
    Filters,
    /// Calls its argument with each element and answers its results.
    Maps,
    /// Calls its argument with an accumulator and each element.
    Folds,
    /// Calls its argument with each element and answers its results joined.
    FlatMaps,
}

impl Method {
    /// The method `name` of a default-library collection; `None` for one not listed.
    pub(in crate::check) fn of(name: &str) -> Option<Self> {
        Self::classify(name).map(|(method, _)| method)
    }

    fn classify(name: &str) -> Option<(Self, Option<CallbackReturn>)> {
        let stores = |from, count, answers_receiver| Self::Stores {
            from,
            count,
            answers_receiver,
        };
        let method = match name {
            "push" | "unshift" => stores(0, usize::MAX, false),
            "fill" => stores(0, 1, true),
            "add" => stores(0, 1, true),
            "set" => stores(1, 1, true),
            "splice" => Self::Splice,
            "indexOf" | "lastIndexOf" | "includes" => Self::Compares,
            "join" | "has" | "delete" | "clear" | "toString" => Self::Reads,
            "keys" => Self::Keys,
            "entries" => Self::Entries,
            "pop" | "shift" => Self::Takes,
            "at" | "get" => Self::Answers,
            "slice" | "toSorted" | "toReversed" | "values" => Self::Copies,
            "concat" => Self::Concats,
            "reverse" | "copyWithin" => Self::Chains,
            "sort" => Self::Sorts,
            "forEach" => Self::Visits,
            "some" | "every" | "findIndex" | "findLastIndex" => {
                return Some((Self::Visits, Some(CallbackReturn::ToBoolean)));
            }
            "find" | "findLast" => return Some((Self::Finds, Some(CallbackReturn::ToBoolean))),
            "filter" => return Some((Self::Filters, Some(CallbackReturn::ToBoolean))),
            "map" => return Some((Self::Maps, Some(CallbackReturn::Element))),
            "reduce" | "reduceRight" => Self::Folds,
            "flatMap" => return Some((Self::FlatMaps, Some(CallbackReturn::FlattenedElements))),
            _ => return None,
        };
        Some((method, None))
    }

    /// Whether what it answers on an array is an array of the receiver's own elements and no
    /// other value.
    pub fn answers_own_elements(self) -> bool {
        match self {
            Self::Copies | Self::Chains | Self::Sorts | Self::Filters | Self::Splice => true,
            Self::Stores { .. }
            | Self::Concats
            | Self::Compares
            | Self::Reads
            | Self::Entries
            | Self::Keys
            | Self::Answers
            | Self::Takes
            | Self::Visits
            | Self::Finds
            | Self::Maps
            | Self::Folds
            | Self::FlatMaps => false,
        }
    }

    /// Whether what it answers on an array is one of the receiver's own elements, or nothing.
    pub fn answers_an_element(self) -> bool {
        match self {
            Self::Takes | Self::Answers | Self::Finds => true,
            Self::Stores { .. }
            | Self::Splice
            | Self::Compares
            | Self::Reads
            | Self::Entries
            | Self::Keys
            | Self::Copies
            | Self::Concats
            | Self::Chains
            | Self::Sorts
            | Self::Visits
            | Self::Filters
            | Self::Maps
            | Self::Folds
            | Self::FlatMaps => false,
        }
    }

    /// Whether it calls its first argument before it returns. Every other argument, and every
    /// argument of another method, may be kept and run later.
    pub(in crate::check) fn calls_first_argument(self) -> bool {
        match self {
            Self::Sorts
            | Self::Visits
            | Self::Finds
            | Self::Filters
            | Self::Maps
            | Self::Folds
            | Self::FlatMaps => true,
            Self::Stores { .. }
            | Self::Splice
            | Self::Compares
            | Self::Reads
            | Self::Entries
            | Self::Keys
            | Self::Answers
            | Self::Takes
            | Self::Copies
            | Self::Concats
            | Self::Chains => false,
        }
    }

    /// The result holder paths currently followed through an ordinary callback.
    pub(super) fn callback_result_holders(self) -> Option<CallbackResultHolders> {
        match self {
            Self::Finds => Some(CallbackResultHolders::ReceiverElement),
            Self::Filters => Some(CallbackResultHolders::ReceiverElements),
            Self::Maps => Some(CallbackResultHolders::CallbackElements),
            Self::FlatMaps => Some(CallbackResultHolders::FlattenedCallbackElements),
            Self::Stores { .. }
            | Self::Splice
            | Self::Compares
            | Self::Reads
            | Self::Entries
            | Self::Keys
            | Self::Answers
            | Self::Takes
            | Self::Copies
            | Self::Concats
            | Self::Chains
            | Self::Sorts
            | Self::Visits
            | Self::Folds => None,
        }
    }

    /// Whether each callback receives an element of the receiver as its first
    /// argument. This is a value-origin fact, not a claim about its result's
    /// holders or whether the callback keeps the receiver. A fold's first
    /// parameter is its accumulator; a sort receives a pair, not a visitor.
    pub fn passes_receiver_element(self) -> bool {
        match self {
            Self::Visits | Self::Finds | Self::Filters | Self::Maps | Self::FlatMaps => true,
            Self::Stores { .. }
            | Self::Splice
            | Self::Compares
            | Self::Reads
            | Self::Entries
            | Self::Keys
            | Self::Answers
            | Self::Takes
            | Self::Copies
            | Self::Concats
            | Self::Chains
            | Self::Sorts
            | Self::Folds => false,
        }
    }

    /// Whether it can take elements out of an array.
    fn shortens(self) -> bool {
        matches!(self, Self::Splice | Self::Takes)
    }

    /// Whether it can put more elements in an array than it had.
    fn lengthens(self) -> bool {
        matches!(
            self,
            Self::Splice
                | Self::Stores {
                    count: usize::MAX,
                    ..
                }
        )
    }

    /// Whether it can put, in a position of an array, an element of another one or an argument.
    /// Why `pop` too, which cannot: it is one method with `shift` here.
    fn rearranges(self) -> bool {
        match self {
            Self::Stores { .. } | Self::Splice | Self::Takes | Self::Chains | Self::Sorts => true,
            Self::Compares
            | Self::Reads
            | Self::Entries
            | Self::Keys
            | Self::Answers
            | Self::Copies
            | Self::Concats
            | Self::Visits
            | Self::Finds
            | Self::Filters
            | Self::Maps
            | Self::Folds
            | Self::FlatMaps => false,
        }
    }

    /// Whether it can leave a tuple of type `tuple` with a length, or in a position with a value,
    /// that the type excludes.
    pub(super) fn breaks_tuple(self, checker: &mut Checker, tuple: P<Type>) -> bool {
        self.shortens() && widening::excludes_shorter(tuple)
            || self.lengthens() && widening::excludes_longer(tuple)
            || self.rearranges() && widening::positions_differ(checker, tuple)
    }

    /// The parameter of the callback that receives the array itself.
    pub(super) fn receiver_parameter(self) -> Option<usize> {
        if self == Self::Folds {
            Some(3)
        } else {
            self.passes_receiver_element().then_some(2)
        }
    }

    /// Whether it is `Map.set`: it stores its second argument and answers the map.
    pub(in crate::check) fn sets_entry(self) -> bool {
        matches!(
            self,
            Self::Stores {
                from: 1,
                count: 1,
                answers_receiver: true,
            }
        )
    }

    /// Whether calling it on a `Map` runs nothing it is given and hands the map to nobody: it
    /// sets or takes an entry, or asks about one. `set` also answers the map.
    pub(in crate::check) fn uses_entries(self) -> bool {
        matches!(self, Self::Answers | Self::Compares | Self::Reads) || self.sets_entry()
    }

    /// Whether it only takes elements in or out of an array: it neither hands the array on nor
    /// runs a function it is given.
    pub(in crate::check) fn moves_elements(self) -> bool {
        matches!(
            self,
            Self::Splice
                | Self::Takes
                | Self::Stores {
                    from: 0,
                    count: usize::MAX,
                    answers_receiver: false,
                }
        )
    }

    /// What the argument at `position` becomes in the receiver; `None` where it is not stored.
    pub(in crate::check) fn slot(self, position: usize) -> Option<StoredAs> {
        let (from, count) = match self {
            Self::Stores { from, count, .. } => (from, count),
            Self::Splice => (2, usize::MAX),
            _ => return None,
        };
        // What stands before the value of `Map.set` is its key.
        if self.stored_after(position) {
            return matches!(self, Self::Stores { .. }).then_some(StoredAs::Key);
        }
        (position - from < count).then_some(StoredAs::Element)
    }

    /// Whether the stored positions start after `position`, so that a spread there can reach them.
    pub(in crate::check) fn stored_after(self, position: usize) -> bool {
        match self {
            Self::Stores { from, .. } => position < from,
            Self::Splice => position < 2,
            _ => false,
        }
    }

    pub(in crate::check) fn stores_any(self) -> bool {
        matches!(self, Self::Stores { .. } | Self::Splice)
    }
}
