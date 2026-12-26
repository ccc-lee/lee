# Lee -- Programming Language

English | [繁體中文](README.tw.md)

Lee is a dependently typed functional language: **you can write proofs just like in Lean, while targeting Rust's execution speed**. The same language can be used to write applications, systems programs, and AI programs, and can also describe circuits.

The operating system, hardware, AI, mathematics library, desktop GUI, and databases are built with Lee in six sister projects:

- [leeos](https://github.com/ccc-lee/leeos): A RISC-V operating system written in Lee and proved correct.
- [leeda](https://github.com/ccc-lee/leeda): An EDA written in Lee, covering HDL, synthesis, FPGA, and RISC-V CPU.
- [leeai](https://github.com/ccc-lee/leeai): Tensors, automatic differentiation, and neural networks (CNN, Transformer, GPT) written in Lee.
- [leemath](https://github.com/ccc-lee/leemath): A small mathlib for Lee, ported from lean-minilib: number theory, algebra, matrices, and real analysis.
- [leegui](https://github.com/ccc-lee/leegui): Desktop GUI applications for Lee, through Rust and Tauri.
- [leedb](https://github.com/ccc-lee/leedb): Databases for Lee: SQLite and full-text search (tantivy).

> **Status: v2.x.** `lee` can check proofs, run programs on the VM, and compile to native executables; v2.x focuses on mathematical proofs, see the [Roadmap](https://github.com/ccc-lee/lee/blob/main/doc/roadmap.md); for plans after v1.0 see the [v1.x Roadmap](https://github.com/ccc-lee/lee/blob/main/doc/roadmap1.x.md).

```sh
cargo install lee
lee new hello && cd hello && lee run
```

## Features

- **Zero-cost proofs**: Built on Quantitative Type Theory (QTT), proofs, types and indices of multiplicity `0` are erased entirely after compilation.
- **No GC**: Perceus precise reference counting combined with FBIP memory reuse; values of multiplicity `1` (linear) correspond to Rust's ownership.
- **Data representation under user control**: scalars are not boxed, structs are flattened, monomorphization.
- **Systems programming**: freestanding mode, `unsafe`, MMIO, inline assembly, interrupts; the operating system itself is developed in [leeos](https://github.com/ccc-lee/leeos).
- **Hardware description**: the width and clock domain of `Bits n` are written into the type; synthesis, FPGA, and CPU design are developed in [leeda](https://github.com/ccc-lee/leeda).
- **Mathematics**: `examples/math/` collects proofs in algebra, geometry, logic, calculus, and measure theory, all checked by the kernel; a larger library of mathematics is developed in [leemath](https://github.com/ccc-lee/leemath).
- **A small, trustworthy kernel**: `lee-check` is a standalone checker that does not link the elaborator, and it prints the statement of a theorem together with all the axioms it depends on.
- **Designed for AI authors**: the elaborator accepts only unique solutions and never guesses; error messages are structured data; a writing guide for AI readers is included.
- **AI**: tensor shapes and automatic differentiation are checked in the types; neural networks and the GPU backend are developed in [leeai](https://github.com/ccc-lee/leeai).
- **Using Lean theorems**: read the Lean toolchain's `.olean` files directly, `import Lean.Init.Data.Nat.Basic` and then use `Lean.Nat.add_comm`; every imported declaration is re-checked by Lee's kernel, so Lean is not trusted.
- **C FFI**: `@[extern_c "sym"]` lets Lee definitions call C functions at runtime (proofs still use Lee itself), and `@[export_c "sym"]` lets C call Lee.
- **Implementation**: the kernel, checker, and front end are written in Rust; the back end is written in Lee and interpreted by the VM. Rather than full self-hosting, users can write tactics and macros in Lee.

## Examples (provisional syntax)

```lee
inductive Vec (α : Type) : Nat → Type where
  | nil  : Vec α 0
  | cons : α → Vec α n → Vec α (n + 1)

-- n exists only at compile time and is erased at run time
def head {0 n : Nat} (v : Vec α (n + 1)) : α :=
  match v with
  | cons x _ => x
```

Systems programming (see [leeos](https://github.com/ccc-lee/leeos) for the operating system):

```lee
-- Page table mapping: the contract says it changes only the mapping of va's page
def map (1 pt : PageTable) (va : VAddr) (pa : PAddr) (f : Flags) : PageTable
  requires aligned va ∧ aligned pa
  ensures  ∀ v, lookup result v = if page v = page va then some (pa, f) else lookup pt v
```

Circuits (see [leeda](https://github.com/ccc-lee/leeda) for synthesis and FPGA):

```lee
-- 8-bit counter: a stream function in software, a register plus an adder in hardware
def counter {0 d : Domain} (en : Signal d Bool) : Signal d (Bits 8) :=
  mealy (fun s e => (if e then s + 1 else s, s)) 0 en

theorem counter_spec : ∀ t, (counter (pure true)).at t = Bits.ofNat t := by
  ...
```

## Installation

Prebuilt executables (macOS, Linux; arm64, x86_64) are installed into `~/.lee/bin`:

```sh
curl -fsSL https://raw.githubusercontent.com/ccc-lee/lee/main/install.sh | sh
```

Or compile from source with cargo:

```sh
cargo install lee
```

Updating: `lee self update` (if you installed via cargo, run `cargo install lee` again).

No repo needed: the standard library, back end, and C runtime are all embedded in the executable and unpacked into `~/.lee/` on first run. `lee env` prints the paths `lee` uses. `lee build` requires a C compiler (`cc`).

## Editors

VS Code: [`editors/vscode`](https://github.com/ccc-lee/lee/blob/main/editors/vscode/README.md) (syntax highlighting; errors, hover showing types and proof goals, go to definition, completion). Other editors: configure `lee lsp` as the language server for `.lee` files.

## Usage

```sh
cargo build
target/debug/lee check FILE.lee          # type check
target/debug/lee run FILE.lee            # run on the VM
target/debug/lee run --ffi x.c FILE.lee  # run together with C code (@[extern_c])
target/debug/lee build -o OUT FILE.lee   # compile to a native executable (needs cc)
target/debug/lee-check FILE.core          # re-check with the kernel only
target/debug/lee-lean import Init.Prelude Nat.le_trans -o x.core   # Lean declaration → .core
```

Projects (subcommands like git and cargo):

```sh
lee new hello        # creates hello/: lee.toml, src/Main.lee, .gitignore
cd hello
lee run              # without a file, runs the main program of lee.toml in this (or a parent) directory
lee run -- a b       # pass arguments to the program
lee check            # type check the whole project (the modules the main program imports)
lee build            # compile to build/hello
lee doc --open       # generate HTML documentation (build/doc/)
lee search json       # search the package registry
lee add NAME          # add a package from the registry
lee publish           # publish (tag it and list it in the registry)
lee fmt              # format (--check for CI)
lee test             # run the tests in tests/ (`-- expect:` compares output, `-- error:` expects an error)
lee init             # create a project in the current directory
lee new --lib json   # a library (src/Lib.lee, no main)
lee add json --path ../json                 # a dependency: import json, import json.Parse
lee add web --git https://… --tag v1.0      # a git dependency, its commit recorded in lee.lock
lee update / lee tree / lee remove json
lee help             # all commands
```

`import Util.Math` in `src/Main.lee` looks for `src/Util/Math.lee`.

`lee build` hands the erased program (`lee dump --ir`) to the Lee-written back end [`compiler/back`](https://github.com/ccc-lee/lee/blob/main/crates/lee/dist/compiler/back/Back.lee), which runs on the VM and generates C, and then compiles it together with [`runtime/lee.c`](https://github.com/ccc-lee/lee/blob/main/crates/lee/dist/runtime/lee.c).

## Architecture

```mermaid
flowchart LR
  SRC[".lee"] --> FE[Parser / Elaborator]
  FE --> CORE[(".core")]
  CORE --> CHECK["Kernel / lee-check"]
  CORE --> ERASE[Erasure]
  ERASE --> VM[VM]
  ERASE --> IR[(".ir")] --> C["C / RISC-V"] --> BIN["executable / OS image"]
  ERASE --> RTL[(".rtl")] --> SV[SystemVerilog] --> FPGA[FPGA]
```

`.core`, `.ir`, and `.rtl` are all text formats; they can be used for debugging and for comparing outputs during self-hosting.

## Ultimate Goal

Write the RISC-V ISA specification in Lee (this project), design a CPU ([leeda](https://github.com/ccc-lee/leeda)), and write an operating system ([leeos](https://github.com/ccc-lee/leeos)); separately prove that the CPU conforms to the ISA, that the operating system conforms to its specification, and that the Lee compiler preserves semantics, compose them into a single end-to-end theorem, and then boot this operating system on that CPU (FPGA). The sister projects divide the work: Lee provides the language, proof tools, compiler, and ISA specification, [leeda](https://github.com/ccc-lee/leeda) handles the hardware, [leeos](https://github.com/ccc-lee/leeos) handles the operating system, [leeai](https://github.com/ccc-lee/leeai) handles tensors, automatic differentiation, and neural networks, [leemath](https://github.com/ccc-lee/leemath) handles the mathematics library, [leegui](https://github.com/ccc-lee/leegui) handles desktop GUIs, and [leedb](https://github.com/ccc-lee/leedb) handles databases.

## Project Structure

| Path | Contents |
|---|---|
| `crates/` | Stage 0 written in Rust: front end, kernel, `lee-check`, VM |
| `compiler/` | The compiler written in Lee: `back/` (software and hardware back ends), `front/` |
| `runtime/` | C runtime |
| `lib/` | Standard library: `core`, `std`, `bits`, `logic`, `hw`, `os` |
| `models/` | Formal (executable) specifications of the RISC-V ISA and platform peripherals |
| `examples/` | Examples: mathematical proofs (`examples/math/`) |
| `tests/`, `bench/` | Tests and performance comparisons |
| `skills/`, `AGENTS.md` | Writing guides for AI readers |
| `doc/` | Design documents |

## Documentation

- [Language tutorial](https://github.com/ccc-lee/lee/blob/main/doc/tutorial.md) (Traditional Chinese): functions, data types, type classes, `IO`, the standard library, C
- [Proof tutorial](https://github.com/ccc-lee/lee/blob/main/doc/proofs.md) (Traditional Chinese): `rfl`, opaque definitions, tactics, rewriting, induction, `omega`, contracts
- [Syntax](https://github.com/ccc-lee/lee/blob/main/doc/syntax.md) and [trust base](https://github.com/ccc-lee/lee/blob/main/doc/trust.md); the standard library reference is `lee doc --open`
- [Roadmap](https://github.com/ccc-lee/lee/blob/main/doc/roadmap.md): Goals, core type theory, trust base, milestones M0–M14
- [v1.x Roadmap](https://github.com/ccc-lee/lee/blob/main/doc/roadmap1.x.md): Proof capabilities, standard library, systems programming, verification back ends
- Operating system: [leeos](https://github.com/ccc-lee/leeos); hardware and EDA: [leeda](https://github.com/ccc-lee/leeda); AI: [leeai](https://github.com/ccc-lee/leeai); mathematics: [leemath](https://github.com/ccc-lee/leemath); GUI: [leegui](https://github.com/ccc-lee/leegui); databases: [leedb](https://github.com/ccc-lee/leedb); computer science: [leecs](https://github.com/ccc-lee/leecs)

## References

Rattle / AnTT, Lean 4, Idris 2, Koka, seL4, Clash, Kami, Kôika, CakeML. See [Roadmap §15](https://github.com/ccc-lee/lee/blob/main/doc/roadmap.md#15-參考) for details.

## License

[MIT](https://github.com/ccc-lee/lee/blob/main/LICENSE)