---
name: rue
description: Write, check and fix Rue programs and proofs (.rue and .core files). Use for Rue source, Rue kernel files and ruec / rue-check errors.
license: MIT
---

# Rue

Rue is a dependently typed functional language with Lean-like syntax. It is not Lean: elaboration never guesses, definitions are opaque unless unfolded, and multiplicities (`0`, `1`, ω) decide what survives to run time.

This guide grows with the language. Status: nothing runs yet (milestone M0).

## Loop

```sh
ruec check FILE.rue     # type-check
ruec run FILE.rue       # run on the VM
rue-check FILE.core     # recheck core terms with the kernel alone
```

Exit status: 0 accepted, 1 refused, 2 wrong call or unreadable file, 3 a limit was met.
