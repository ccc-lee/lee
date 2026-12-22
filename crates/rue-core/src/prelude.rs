//! The prelude: `Bool`, `Nat` and the operations the kernel computes on
//! literals. Every environment starts with it, so no input can declare these
//! names with other meanings.

use crate::check::add_command_with;
use crate::env::Environment;
use crate::syntax::parse_file;

pub const PRELUDE: &str = include_str!("prelude.core");

/// A new environment holding the checked prelude.
pub fn environment() -> Environment {
    let mut env = Environment::default();
    let cmds = parse_file(PRELUDE).unwrap_or_else(|e| panic!("prelude: {e}"));
    for c in &cmds {
        add_command_with(&mut env, c, true)
            .unwrap_or_else(|e| panic!("prelude: {}: {e}", c.name()));
    }
    env
}
