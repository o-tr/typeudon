use crate::Program;
use std::any::{Any, TypeId};
use std::collections::HashMap;
use std::sync::{Arc, Mutex, PoisonError};

/// What analyses of a whole program answered about it, each kept from its first solve on. Why the
/// program is borrowed: a pass that changes it cannot run while an answer of it can still be asked
/// for.
pub struct Answers<'p> {
    program: &'p Program,
    found: Mutex<HashMap<TypeId, Arc<dyn Any + Send + Sync>>>,
}

impl<'p> Answers<'p> {
    pub fn new(program: &'p Program) -> Self {
        Self {
            program,
            found: Mutex::default(),
        }
    }

    pub fn program(&self) -> &'p Program {
        self.program
    }

    /// The answer of type `T`, which `solve` gives when it is first asked. `T` names the question,
    /// so each question has a type of its own, and `solve` reads nothing but the program.
    ///
    /// Why the lock is not held during `solve`: it asks other questions, and it runs parallel jobs
    /// whose worker may take up a job that asks the same one. Two threads that ask at once then
    /// both solve it, and get the same answer.
    pub fn of<T: Any + Send + Sync>(&self, solve: impl FnOnce(&Self) -> T) -> Arc<T> {
        let question = TypeId::of::<T>();
        let known = self.lock().get(&question).cloned();
        let answer = known.unwrap_or_else(|| {
            let solved: Arc<dyn Any + Send + Sync> = Arc::new(solve(self));
            Arc::clone(self.lock().entry(question).or_insert(solved))
        });
        answer
            .downcast()
            .expect("an answer is kept under its own type")
    }

    fn lock(&self) -> std::sync::MutexGuard<'_, HashMap<TypeId, Arc<dyn Any + Send + Sync>>> {
        self.found.lock().unwrap_or_else(PoisonError::into_inner)
    }
}
