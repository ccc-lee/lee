//! Lexer, parser and surface syntax of Lee.

pub mod ast;
pub mod lexer;
pub mod notation;
pub mod parser;

pub use parser::{parse_file, ParseError, Parser};

#[cfg(test)]
mod tests;
