# lee-elab

The elaborator of Lee, a dependently typed functional language: surface syntax to kernel terms, tactics.

Lee 的 elaborator：AST → kernel 項，包含型別推論、unification、match 編譯、結構遞迴、tactic，以及證明快取。

這是 [Lee](https://github.com/ccc2027/lee) 的一部分：一個語法像 Lean 4 的依賴型別函數式語言。一般使用者請安裝命令列工具：

```sh
cargo install lee
```

授權與原始碼：<https://github.com/ccc2027/lee>
