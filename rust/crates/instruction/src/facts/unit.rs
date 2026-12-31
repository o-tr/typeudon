//! The program a pass sees: the code, the cells and what is known about how the host and the other
//! segments reach them, and the structure derived from the code (`Shape`), built when a pass asks
//! for it and dropped when the code is edited.
use super::cells::constant_cells;
use crate::flow::{Graph, Group, groups};
use crate::{HashMap, HashSet, HeapSlot, Instruction, LabelAddress, LabelId};
use rayon::prelude::*;
use std::cell::OnceCell;
use std::sync::Arc;

/// The borrows of a `Unit` a pass edits through. Obtaining them drops the shape.
pub struct Parts<'u, 'a> {
    pub code: &'u mut Vec<Instruction>,
    pub heap: &'u mut Vec<HeapSlot>,
    pub exported: &'a HashSet<&'a str>,
    pub extern_inputs: &'a HashMap<String, usize>,
    pub relocations: &'a [LabelAddress],
    pub entries: &'a [LabelId],
    pub labels: &'u mut usize,
}

/// What is derived from the code alone. Why shared (`Arc`) and not borrowed: a pass reads the graph
/// while it edits the code, which drops the cache but not the pass's own copy.
#[derive(Default)]
struct Shape {
    graphs: [OnceCell<Arc<Graph>>; 2],
    constants: OnceCell<Arc<Vec<bool>>>,
    block_groups: OnceCell<Arc<Vec<Vec<Group>>>>,
}

pub struct Unit<'a> {
    code: &'a mut Vec<Instruction>,
    heap: &'a mut Vec<HeapSlot>,
    exported: &'a HashSet<&'a str>,
    extern_inputs: &'a HashMap<String, usize>,
    relocations: &'a [LabelAddress],
    entries: &'a [LabelId],
    labels: &'a mut usize,
    /// The cells nothing in the whole program writes and the host does not name, when the unit is
    /// a part of a program (a segment): what the unit's own code writes is not all that writes.
    constants: Option<Arc<Vec<bool>>>,
    shape: Shape,
}

impl<'a> Unit<'a> {
    #[allow(clippy::too_many_arguments)]
    pub fn new(
        code: &'a mut Vec<Instruction>,
        heap: &'a mut Vec<HeapSlot>,
        exported: &'a HashSet<&'a str>,
        extern_inputs: &'a HashMap<String, usize>,
        relocations: &'a [LabelAddress],
        entries: &'a [LabelId],
        labels: &'a mut usize,
    ) -> Self {
        Self {
            code,
            heap,
            exported,
            extern_inputs,
            relocations,
            entries,
            labels,
            constants: None,
            shape: Shape::default(),
        }
    }

    /// Takes the constant cells of the whole program, which a part of it cannot find from its own
    /// code.
    pub fn with_constants(mut self, constants: Vec<bool>) -> Self {
        self.constants = Some(Arc::new(constants));
        self
    }

    /// The cells that hold their initial value wherever they are read, one flag per cell; a cell
    /// the passes added since is past the end and is not constant.
    pub fn constants(&self) -> Arc<Vec<bool>> {
        if let Some(constants) = &self.constants {
            return constants.clone();
        }
        self.shape
            .constants
            .get_or_init(|| {
                Arc::new(constant_cells(
                    self.code,
                    self.heap,
                    self.exported,
                    self.extern_inputs,
                    self.relocations,
                ))
            })
            .clone()
    }

    pub fn code(&self) -> &[Instruction] {
        self.code
    }

    /// The next label id a pass may create.
    pub fn labels(&self) -> usize {
        *self.labels
    }

    pub fn set_labels(&mut self, labels: usize) {
        *self.labels = labels;
    }

    pub fn heap(&self) -> &[HeapSlot] {
        self.heap
    }

    pub fn exported(&self) -> &'a HashSet<&'a str> {
        self.exported
    }

    pub fn extern_inputs(&self) -> &'a HashMap<String, usize> {
        self.extern_inputs
    }

    pub fn relocations(&self) -> &'a [LabelAddress] {
        self.relocations
    }

    pub fn entries(&self) -> &'a [LabelId] {
        self.entries
    }

    /// The borrows a pass edits through. The shape is dropped here, so a pass that has not
    /// changed the code takes what it needs from the shape first.
    pub fn edit(&mut self) -> Parts<'_, 'a> {
        self.shape = Shape::default();
        Parts {
            code: self.code,
            heap: self.heap,
            exported: self.exported,
            extern_inputs: self.extern_inputs,
            relocations: self.relocations,
            entries: self.entries,
            labels: self.labels,
        }
    }

    /// The blocks of the code and the edges between them; with `indirect`, an extra block that
    /// every indirect jump goes to and that goes to every return point.
    pub(crate) fn graph(&self, indirect: bool) -> Arc<Graph> {
        self.shape.graphs[usize::from(indirect)]
            .get_or_init(|| {
                Arc::new(Graph::new(
                    self.code,
                    self.relocations,
                    self.entries,
                    indirect,
                ))
            })
            .clone()
    }

    /// The operand groups of each block of `graph(true)` (not of its extra indirect block).
    /// Why per block and in parallel: each block's groups read only its own instructions, and
    /// `collect` keeps block order.
    pub(crate) fn block_groups(&self) -> Arc<Vec<Vec<Group>>> {
        self.shape
            .block_groups
            .get_or_init(|| {
                let graph = self.graph(true);
                let blocks = graph.bounds.len() - 2;
                let code: &[Instruction] = self.code;
                let bounds = &graph.bounds;
                Arc::new(if crate::may_fork() {
                    (0..blocks)
                        .into_par_iter()
                        .map(|block| {
                            groups(code, bounds[block]..bounds[block + 1], self.extern_inputs)
                        })
                        .collect()
                } else {
                    (0..blocks)
                        .map(|block| {
                            groups(code, bounds[block]..bounds[block + 1], self.extern_inputs)
                        })
                        .collect()
                })
            })
            .clone()
    }
}
