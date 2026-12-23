---
name: rue
description: Write, check and fix Rue programs and proofs (.rue and .core files). Use for Rue source, Rue kernel files and ruec / rue-check errors.
license: MIT
---

# Rue

Rue is a dependently typed functional language with Lean-like syntax. It is not Lean: elaboration never guesses, definitions are opaque unless unfolded, and multiplicities (`0`, `1`, ω) decide what survives to run time.

Status: programs run on the VM and compile to native code (`ruec build`); proofs are terms or `by` tactic blocks (M8).

## Loop

```sh
ruec check FILE.rue          # elaborate and kernel-check
ruec run FILE.rue            # run #eval commands and `main` on the VM
ruec build -o OUT FILE.rue   # native executable through C
ruec dump --core FILE.rue    # the checked terms; --ir for the erased program
rue-check FILE.core          # recheck core terms with the kernel alone
```

Exit status: 0 accepted, 1 refused, 2 wrong call or unreadable file, 3 a limit was met.

## Where Rue differs from Lean

- **Definitions are opaque.** A proof that needs a `def` to compute names it: `theorem t : double 2 = 4 unfolding double := rfl`. `abbrev`, `instance` and `@[reducible]` definitions unfold everywhere.
- **Tactics** build ordinary proof terms the kernel checks. Available: `intro`, `intros`, `exact`, `apply`, `refine` (with `?_`), `rfl`, `assumption`, `constructor`, `left`, `right`, `exists`, `exfalso`, `contradiction`, `trivial`, `decide`, `cases x with | c a b => …`, `rcases`/`obtain ⟨a, b⟩ | c := h`, `induction n with | zero => … | succ k ih => …`, `rw [h, ← h'] at h2`, `unfold f`, `simp [h]` (with `@[simp]` theorems), `have`, `show`, `subst`, `specialize`, `revert`, `clear`, `calc`, `split` (the first `if` in the goal; `unfold` the definition first), `by_cases h : p`, and `·`, `<;>`, `first | … | …`, `try`, `repeat`, `all_goals`, `next a b => …`. `omega` needs `import Std.Arith` and proves linear goals over `Nat` (`≤ < =`, from `≤ < = ¬` hypotheses; `-` and `≠` by case splits, `/` and `%` by literal divisors; `∧` hypotheses are split. integrality by branch and bound when the variables are bounded. Not yet: divisibility over unbounded variables (`3 * x = 3 * y + 1`)). `Std.Arith` also has `Nat.add_comm`, `mul_comm`, `mul_add`, `le_trans`, `le_antisymm`, …. Rules with premises work: `simp` proves the premises (`assumption`, `rfl`, `decide`, `omega`) or skips the rule; `rw` leaves them as goals after the main one. `unfold f` (or `rw [f]`) inside a proof makes the theorem unfold `f`, as if written in `unfolding`.
- `cases … with` names the constructor's explicit fields; implicit ones (such as a `Vec` length) stay inaccessible (`n✝`).
- **Recursion** is structural (Rue tries explicit arguments first, then implicit ones), well-founded, or `partial def`, which needs an `Inhabited` result type and cannot be unfolded in proofs. Well-founded: put `termination_by m` (a `Nat` measure over the arguments; `termination_by x y => m` names the arguments of a definition by arms) and optionally `decreasing_by tactics` under the body; the default proof tries `assumption`, `Nat.lt_succ_self`, `decide` and `omega` (which needs `import Std.Arith`). In a decreasing proof, write `if h : c then … else …` so `h` is in scope. A definition whose body is a term gets `f.eq_def : f xs = body`; `rw [f.eq_def]` unfolds it.
- **Multiplicities.** `(0 n : Nat)` is erased: it may appear only in types, proofs and other erased positions. `(1 x : T)` is linear: used exactly once on every path (both arms of an `if` or `match` count as one path each). Unannotated binders are unrestricted. An implicit argument the body never uses at run time is given multiplicity 0 automatically. Types, type families and proofs are always erased. The fields of a matched linear value are not themselves linear.
- **Dependent matching** unifies indices: `def Vec.head : Vec α (n + 1) → α | .cons a _ => a` needs no `.nil` arm. It cannot solve equations between non-constructor terms (`n + m = 0`) or that need heterogeneous equality.
- **Elaboration never guesses.** An ambiguous numeral, an unsolved implicit or a field on an unknown type is an error; add a type ascription.
- **Strings** are `⟨List Char⟩` to the kernel and UTF-8 at run time.
- **Bit vectors**: `import Std.Bits` gives `Bits n` (LSB first; `.nil`, `.cons b bs`), `toNat`, `ofNat n x`, `and`/`or`/`xor`/`not`, `add` (ripple carry) with `add_spec`, `adc_spec`, `toNat_lt`. Operators always mean root names, so a namespace may define its own `and` or `not`.
- **Hardware**: `import Std.Hw` gives `Signal d α` (`.at t`), `register`, `mealy`, `Signal.pure (d := sys)`, `sample n`. `import Std.Rtl` gives netlists (`Rtl.Gate`, `Rtl.Circuit`), `Circuit.verilog`, `Circuit.testbench`, `Circuit.simulate`; a `tests/hw/X.rue` prints Verilog, `// ---`, then the simulation. Proofs over time: `Signal.ext`, `pure_at`, `map_at`, `register_succ`, `mealy_at`, `mealyState_succ`, `mealy_invariant` (induction over cycles), `mealy_equiv` (two machines with related states give the same signal).
- **Generic circuits**: `import Std.Hdl`; write `step : {β : Type} → [Bit β] → List β → List β → List β × List β` with `Bit.band`/`bor`/`bxor`/`bnot`/`lit`, `add`, `incr`, `mux`, `muxN`, `eqN`, wrap it in a `Hdl.Design`, and `d.check "name" inputs` prints a `tests/hw` file's output. `import Std.HdlSpec` proves the operators on `Bool` against `Nat` (`val`, LSB first): `mux_spec`, `muxN_spec`, `addc_spec`, `add_spec`, `incr_spec`, `eqN_spec`.
- **RISC-V model**: `import Models.RiscV` gives an executable RV32I spec in `namespace RiscV`: `Instr` (`.opimm .add rd rs1 imm`, `.branch .bne rs1 rs2 off`, `.load .w false rd rs1 off`, …; negative immediates as `minus n`), `decode`, `encode`, `execute`, `step`, `run fuel s` (state and whether it halted), `load prog`, `State.reg`/`setReg` (`x0` is 0). Values are `Nat`s below 2^32.
- **Contracts**: `def f (x y : Nat) : Nat requires h : 0 < y ensures result ≤ x := body` (each clause on its own line, before `:=`; `requires` names are optional) also declares `theorem f.spec x y (h : 0 < y) : f x y ≤ x` (several `ensures` become `∧`). Prove it with `ensures_by tactics` after the body (`f` may be unfolded there); without it, Rue unfolds `f` and tries `rfl`, `decide`, `omega`, `simp`. Callers are not forced to establish `requires`; they use `f.spec`. Explicit arguments of such a `def` must be named.
- **Refinement**: `import Std.Refine` gives `Refine.System σ ε` (`init`, labelled `step`), `Run`, `Trace`, `Reachable`, `Refines A B` (traces of `A` are traces of `B`), `Simulation A B R` with `sim_refines`, `sim_trans`, `mapping_refines f hinit hstep`, `Inductive A P` with `inductive_reachable`, `sim_with_invariant`, and `prod`/`sim_prod`.
- **C functions**: `@[extern_c "sym"] def f (a b : UInt64) : UInt64 := body` runs the C function `sym` while proofs see `body` (you vouch that they agree). Arguments and result: `UInt8`…`UInt64`, `Bool`, `Ptr` (C sees `uint64_t`) or `String` (C sees `const char *`, copied both ways); 1 to 8 arguments. A C function with effects must return `IO T` (`T` may be `Unit`) and is declared `@[extern_c "sym"] opaque f (x : String) : IO Unit` (0 to 8 arguments); it runs when the action does. `Ptr` is an opaque C address (`Ptr.null`, `p.isNull`). Give the C code with `ruec run --ffi x.c FILE` or `ruec build --ffi x.c FILE`. `@[export_c "sym"]` makes a Rue function callable from C as `uint64_t sym(uint64_t…)`, in native builds only. Tests: `tests/ffi/X.rue` with `X.c`.
- **Quotients and axioms.** `Quot r`, `Quot.mk r a`, `Quot.lift f h q`, `Quot.ind`, `Quot.sound` and `funext` are in the prelude. `propext`, `Classical.choice`, `Classical.em`, `Classical.byContradiction` need `import Std.Classical`; `rue-check` then needs `--allow-axioms propext,Classical.choice`.
- `extends` works for structures and classes (fields `toP`, inherited accessors). `variable` binders are added to each `def`/`theorem`/`axiom` that mentions them (and instance binders about those), until the enclosing `section`/`namespace` ends. `deriving BEq, Repr, Hashable, Inhabited, DecidableEq` (recursive and parametric types too). Not yet: `deriving Ord`.

## Writing tests

- `tests/accept/*.rue` must check; `tests/reject/*.rue` must fail, with the first line `-- error: <part of the message>`.
- `tests/run/*.rue` list their output as `-- expect: TEXT` lines, one per line; the native build must print the same as the VM.
- Kernel tests in `tests/core/{accept,reject}/*.core` use the same `-- error:` convention. In `.core`, `proj S i e` is field `i` (from 0) of `e : S ps`, for a structure `S` (one constructor, no indices, not recursive); the kernel has structure eta (`e ≡ S.mk ps (proj S 0 e) …`, also when a recursor meets a variable). The elaborator never makes `proj`; Lean imports do.

## Importing from Lean

`rue-lean import Init.Prelude NAME... -o out.core` translates Lean declarations (read from the toolchain's `.olean` files, with their proofs) and everything they need into Rue's kernel, which checks each; `rue-check out.core` rechecks the result. `--all` imports a whole module. Lean definitions become `abbrev`s; `unsafe`/`partial` code and axioms other than `propext`, `Classical.choice`, `Quot.sound` are refused with whatever rests on them. Lean's `Nat.div` and `Nat.mod` are defined differently from Rue's, so they are imported as `Lean.Builtin.Nat.div`/`.mod` and Lean's theorems about `/` and `%` refer to those; the other built-ins (`Nat.add`, …) are shared. In `.core`, `| _root_.c : …` declares a constructor outside its type's namespace.

From a `.rue` file, `import Lean.Init.Data.Nat.Basic` (any toolchain module) makes every `Lean.n` the file mentions available, kernel-checked. A Lean declaration that is the same as Rue's of that name is Rue's (`Lean.Eq.symm` = `Eq.symm`); the others are declared as `Lean.n`. Lean's `+`, `*`, `-` on `Nat` are Rue's, so `Lean.Nat.add_comm a b : a + b = b + a`. Lean's `≤`/`<` on `Nat` are `Lean.Nat.le`, and its `/`, `%` are `Lean.Nat.div`/`Lean.Nat.mod`: `import Std.LeanNat` gives `LeanNat.le_of_lean`, `lean_of_le`, `div_eq`, `mod_eq` to move Lean's theorems to Rue's operators. Lean instances are not Rue instances; write the theorem name. Lean's recursive definitions (`List.length`, `List.append`, `List.map`, `List.reverse`, …) are compiled differently from Rue's and imported as `Lean.List.length` etc.; `import Std.LeanList` gives `LeanList.length_eq : Lean.List.length l = l.length` (also `append_eq`, `map_eq`, `reverse_eq`) and Rue-side versions `length_append'`, `reverse_reverse'`, `length_reverse'`, `length_map'`, `map_append'`. Imported Lean theorems take implicit arguments: pass them by name (`Lean.List.length_append (as := as) (bs := bs)`) when unification cannot see through Lean's `++`.
