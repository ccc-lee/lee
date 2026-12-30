//! Core terms, the `.core` text format and the kernel.
//!
//! This crate is the trusted base. Keep it small and free of dependencies.

#![allow(
    clippy::needless_range_loop,
    clippy::type_complexity,
    clippy::while_let_loop,
    clippy::manual_checked_ops
)]

pub mod bignum;
pub mod check;
pub mod env;
pub mod expr;
pub mod fxhash;
pub mod inductive;
pub mod level;
pub mod nested;
pub mod prelude;
pub mod print;
pub mod sha256;
pub mod syntax;
pub mod tc;
pub mod usage;

pub use check::add_command;
pub use env::{Decl, DeclKind, Environment};
pub use expr::Expr;
pub use level::{Level, Name};
pub use tc::{ErrorKind, KernelError, TypeChecker};

/// The content hash of a declaration group: SHA-256 of its canonical text.
pub fn group_hash(env: &Environment, group: &[Name]) -> String {
    sha256::hex(&sha256::sha256(
        print::group_to_string(env, group).as_bytes(),
    ))
}

#[cfg(test)]
mod tests;
