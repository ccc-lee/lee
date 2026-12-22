# 信任基礎

這份文件列出 Rue 的每一種宣稱依賴哪些程式碼與假設。任何改動信任基礎的提交，都要同步更新這份文件。

## 目前狀態

| 宣稱 | 依賴 | 狀態 |
|---|---|---|
| 「這個項有這個型別」 | `rue-core`：`tc.rs`、`inductive.rs`、`level.rs`、`expr.rs`、`check.rs`、`env.rs`；`bignum.rs`（`Nat` 的原生運算必須與 `prelude.core` 的定義一致）；rustc、標準函式庫、配置器 | M1 完成 |
| 「沒有證出 ⊥」 | `rue-check`（無快取，每次從頭檢查）；`--show` 印出的公理清單 | M1 完成 |
| 「這個定理說的是這段文字」 | `print.rs`（`--show` 的輸出）；`syntax.rs` 不被信任：kernel 檢查的是它讀出的項，`--show` 印出的也是那個項 | M1 完成 |
| 「這段文字代表這個定理」 | elaborator（`rue-elab`），**不受任何檢查**；請用 `rue-check --show NAME` 閱讀陳述 | 尚未實作 |
| 「執行檔符合證明」 | 後端、C 編譯器、硬體 | 尚未實作 |
| 「電路符合證明」 | 硬體後端、Yosys、FPGA 工具鏈 | 尚未實作 |

## 規則

1. **整數溢位**：所有 profile 都開啟 `overflow-checks`（見根目錄 `Cargo.toml`）。kernel 中的計數器使用 `u64` 或 checked 運算。
2. **`rue-check` 只依賴 `rue-core`**：它的 `Cargo.toml` 不得加入其他相依套件。
3. **`rue-core` 不使用外部 crate。**
4. **快取**（實作後適用）：以內容雜湊為 key；先寫暫存檔再 rename；正式驗證用空的快取目錄或 `--no-cache`。
5. **公理**：只能由專案以名稱開啟，並出現在 `ruec report --json` 與 `rue-check --show` 的輸出中。
