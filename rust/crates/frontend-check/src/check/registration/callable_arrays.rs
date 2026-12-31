//! The definitions of this module that the shared checks also read; the rest is in the same module of
//! `typeudon-frontend-registration`.

use super::*;
use crate::check::type_projection::CallableArrayStorage;
pub struct Candidate {
    pub proof: CallableArrayStorage,
    pub inputs: Vec<P<Node>>,
    pub reads: Vec<P<Node>>,
    pub callbacks: Vec<P<Node>>,
    pub origins: Vec<P<Node>>,
}
