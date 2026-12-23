---
name: rue
description: Write, check and fix Rue programs and proofs (.rue and .core files). Use for Rue source, Rue kernel files and ruec / rue-check errors.
license: MIT
---

# Rue

Rue is a dependently typed functional language with Lean-like syntax. It is not Lean: elaboration never guesses, definitions are opaque unless unfolded, and multiplicities (`0`, `1`, ω) decide what survives to run time.

Status: programs run on the VM and compile to native code (`ruec build`); proofs are terms, there are no tactics yet (M8).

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
- **No tactics yet.** Write proofs as terms: `match`, `rfl`, `congrArg`, `Eq.trans`, `Eq.symm`, recursion.
- **Recursion** is structural (Rue tries explicit arguments first, then implicit ones) or `partial def`, which needs an `Inhabited` result type and cannot be unfolded in proofs.
- **Multiplicities.** `(0 n : Nat)` is erased: it may appear only in types, proofs and other erased positions. `(1 x : T)` is linear: used exactly once on every path (both arms of an `if` or `match` count as one path each). Unannotated binders are unrestricted. An implicit argument the body never uses at run time is given multiplicity 0 automatically. Types, type families and proofs are always erased. The fields of a matched linear value are not themselves linear.
- **Dependent matching** unifies indices: `def Vec.head : Vec α (n + 1) → α | .cons a _ => a` needs no `.nil` arm. It cannot solve equations between non-constructor terms (`n + m = 0`) or that need heterogeneous equality.
- **Elaboration never guesses.** An ambiguous numeral, an unsolved implicit or a field on an unknown type is an error; add a type ascription.
- **Strings** are `⟨List Char⟩` to the kernel and UTF-8 at run time.
- `extends` works for structures and classes (fields `toP`, inherited accessors). Not yet: `variable`, `deriving Ord`/`DecidableEq`, modules and `import` beyond the prelude.

## Writing tests

- `tests/accept/*.rue` must check; `tests/reject/*.rue` must fail, with the first line `-- error: <part of the message>`.
- `tests/run/*.rue` list their output as `-- expect: TEXT` lines, one per line; the native build must print the same as the VM.
- Kernel tests in `tests/core/{accept,reject}/*.core` use the same `-- error:` convention.
