# Soundness 紀錄

每一個找到的「錯誤接受」（應該被拒絕卻被接受，或文字被解讀成另一個項）都記在這裡。

| 編號 | 日期 | 層級 | 描述 | 原因 | 修正 | 測試 |
|---|---|---|---|---|---|---|
| S1 | 2026-12-25 | kernel + elaborator | `partial def k : Nat := 3` 之後 `theorem : k = 0 := by decide`（或 `unfolding k := rfl`、`by unfold k; rfl`）被接受，但程式執行時 `k` 是 3；`opaque` 同樣可以被展開到 `Inhabited.default`。定理說的不是執行的程式 | `partial def`、`opaque` 在 kernel 裡是一般的 `Opaque` 定義，值是 `Inhabited.default`；`unfolding` 可以列出它，`decide`（以及其他「全部展開」的讀取）也會展開它 | kernel 新增 `Transparency::Sealed`（`.core` 寫成 `opaque`）：永不展開，也不得列在 `unfolding`；`partial def` 與 `opaque` 都是 `Sealed`；elaborator 的 `unfold`、`unfolding` 給出清楚的錯誤 | `tests/reject/partial_decide.lee`、`partial_unfolding.lee`、`partial_unfold_tactic.lee`、`opaque_body_decide.lee`、`tests/core/reject/opaque_unfolding.core` |
