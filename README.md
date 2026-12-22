# Rue

A Programming Language like Lean but Run Very Fast.

Rue 是一個依賴型別的函數式語言：**可以像 Lean 一樣寫證明，執行速度則以 Rust 為目標**，適合寫系統程式、應用程式與 AI 程式。

> **狀態：規劃階段。** 目前還沒有可以執行的編譯器，請先看 [路線圖](doc/roadmap.md)。

## 特色（規劃中）

- **證明零成本**：以 Quantitative Type Theory (QTT) 為核心，標成 `0` 次的證明、型別與索引在編譯後完全刪除。
- **不用 GC**：Perceus 精確參考計數，搭配 FBIP 記憶體重用，純函數式程式也能原地修改資料。
- **線性型別**：`1` 次的值對應 Rust 的 ownership，熱點路徑可以完全不做參考計數。
- **資料表示由使用者掌控**：scalar 不裝箱、struct 攤平、單態化。
- **小而可信的 kernel**：除了 kernel，其他部分都不必被信任。用 Rust 寫的 kernel 會永久保留，當作獨立的驗證器。
- **能寫系統程式**：`partial def`、`unsafe`、裸指標、`repr(C)`、C FFI。
- **AI**：在型別中檢查 tensor 形狀、編譯期自動微分、GPU 後端。
- **自舉**：第一版用 Rust 撰寫，最終以 Rue 自舉；之後只要有 C 編譯器就能重建。

## 範例（暫定語法）

```rue
inductive Vec (α : Type) : Nat → Type where
  | nil  : Vec α 0
  | cons : α → Vec α n → Vec α (n + 1)

-- n 只在編譯期存在，執行期被刪除
def head {0 n : Nat} (v : Vec α (n + 1)) : α :=
  match v with
  | cons x _ => x

-- buf 是線性的，編譯器可以原地修改
def push (1 buf : Buffer) (x : u8) : Buffer := ...

-- 可以不終止（例如伺服器主迴圈），但不能拿來當證明
partial def serve (s : Socket) : IO Unit := ...
```

## 編譯流程

```mermaid
flowchart LR
  SRC[".rue"] --> ELAB[Parser / Elaborator]
  ELAB --> CORE[(".core")]
  CORE --> KERNEL[Kernel]
  CORE --> LOWER["Erasure / 單態化 / Perceus"]
  LOWER --> IR[(".ir")]
  IR --> C[C 後端] --> BIN[執行檔]
```

`.core` 與 `.ir` 都是文字格式，可以用來除錯，也用來在自舉時比對 Rust 版與 Rue 版編譯器的輸出。

## 預計的專案結構

| 路徑 | 內容 |
|---|---|
| `crates/` | 用 Rust 寫的 stage 0 編譯器（`rue-syntax`、`rue-core`、`rue-elab`、`rue-lower`、`rue-codegen-c`、`ruec`） |
| `runtime/` | C runtime：物件標頭、參考計數、配置器、IO |
| `lib/` | 標準函式庫（`.rue`） |
| `compiler/` | 用 Rue 寫的編譯器（自舉後） |
| `stage0/` | 自舉後提交的 C 原始碼 |
| `tests/`、`bench/` | 測試與效能比較 |
| `doc/` | 設計文件 |

## 預計的用法

以下指令會在 M0 里程碑實作：

```bash
cargo build --release
```

```bash
ruec run hello.rue
```

```bash
ruec check proof.core
```

## 文件

- [路線圖](doc/roadmap.md)：目標、設計原則、自舉策略、里程碑 M0–M9

## 參考

Lean 4、Idris 2、ATS、F\*、Koka、Verus、Dex。詳見 [路線圖 §9](doc/roadmap.md#9-參考語言與文獻)。

## 授權

[MIT](LICENSE)
