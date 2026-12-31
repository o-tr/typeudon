//! The class or function a top-level statement declares, exported by name or not.
//!
//! Why `export default` does not count: it is refused, and for a program of one file only after
//! many passes ran. A pass that took it for an ordinary declaration could drop or rewrite it
//! before the refusal.
use oxc_ast::ast::{
    Class, Declaration, ExportDefaultDeclarationKind, Function, Program, Statement,
};

pub fn declared_class<'p, 'a>(statement: &'p Statement<'a>) -> Option<&'p Class<'a>> {
    match statement {
        Statement::ClassDeclaration(class) => Some(class),
        Statement::ExportDeclaration(export) => match &export.declaration {
            Declaration::ClassDeclaration(class) => Some(class),
            _ => None,
        },
        _ => None,
    }
}

pub fn declared_class_mut<'p, 'a>(statement: &'p mut Statement<'a>) -> Option<&'p mut Class<'a>> {
    match statement {
        Statement::ClassDeclaration(class) => Some(class),
        Statement::ExportDeclaration(export) => match &mut export.declaration {
            Declaration::ClassDeclaration(class) => Some(class),
            _ => None,
        },
        _ => None,
    }
}

pub fn declared_function<'p, 'a>(statement: &'p Statement<'a>) -> Option<&'p Function<'a>> {
    match statement {
        Statement::FunctionDeclaration(function) => Some(function),
        Statement::ExportDeclaration(export) => match &export.declaration {
            Declaration::FunctionDeclaration(function) => Some(function),
            _ => None,
        },
        _ => None,
    }
}

pub fn declared_function_mut<'p, 'a>(
    statement: &'p mut Statement<'a>,
) -> Option<&'p mut Function<'a>> {
    match statement {
        Statement::FunctionDeclaration(function) => Some(function),
        Statement::ExportDeclaration(export) => match &mut export.declaration {
            Declaration::FunctionDeclaration(function) => Some(function),
            _ => None,
        },
        _ => None,
    }
}

/// The classes the module declares at its top level. A class inside a function or a block is not
/// one of them.
pub fn classes<'p, 'a>(program: &'p Program<'a>) -> impl Iterator<Item = &'p Class<'a>> {
    program.body.iter().filter_map(declared_class)
}

pub fn classes_mut<'p, 'a>(
    program: &'p mut Program<'a>,
) -> impl Iterator<Item = &'p mut Class<'a>> {
    program.body.iter_mut().filter_map(declared_class_mut)
}

/// `classes`, and a class declared by `export default`. For the questions asked before a file is
/// loaded, where a missed class would let the file pass as one without a behaviour.
pub fn classes_with_default<'p, 'a>(
    program: &'p Program<'a>,
) -> impl Iterator<Item = &'p Class<'a>> {
    program.body.iter().filter_map(|statement| match statement {
        Statement::ExportDefaultDeclaration(export) => match &export.declaration {
            ExportDefaultDeclarationKind::ClassDeclaration(class) => Some(&**class),
            _ => None,
        },
        _ => declared_class(statement),
    })
}
