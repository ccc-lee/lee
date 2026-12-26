# Lee -- Programming Language

[English](README.md) | 繁體中文

Lee 是一個依賴型別的函數式語言：**可以像 Lean 一樣寫證明，執行速度則以 Rust 為目標**。同一個語言可以寫應用程式、系統程式與 AI 程式，也可以描述電路。

作業系統、硬體、AI、數學函式庫、桌面 GUI 與資料庫由六個姊妹專案用 Lee 完成：

- [leeos](https://github.com/ccc-lee/leeos)：用 Lee 寫並證明正確的 RISC-V 作業系統。
- [leeda](https://github.com/ccc-lee/leeda)：用 Lee 寫的 EDA，涵蓋 HDL、合成、FPGA 與 RISC-V CPU。
- [leeai](https://github.com/ccc-lee/leeai)：用 Lee 寫的張量、自動微分與神經網路（CNN、Transformer、GPT）。
- [leemath](https://github.com/ccc-lee/leemath)：Lee 的小型數學函式庫，移植自 lean-minilib：數論、代數、矩陣與實分析。
- [leegui](https://github.com/ccc-lee/leegui)：用 Rust 與 Tauri 為 Lee 提供桌面 GUI 應用程式。
- [leedb](https://github.com/ccc-lee/leedb)：Lee 的資料庫：SQLite 與全文檢索（tantivy）。

> **狀態：v1.x。** `lee` 可以檢查證明、在 VM 上執行程式、編譯成原生執行檔；v1.x 的重點是證明能力與標準函式庫，見 [路線圖](https://github.com/ccc-lee/lee/blob/main/doc/roadmap.md)；v1.0 之後的規劃見 [v1.x 路線圖](https://github.com/ccc-lee/lee/blob/main/doc/roadmap1.x.md)。

```sh
cargo install lee
lee new hello && cd hello && lee run
```

## 特色

- **證明零成本**：以 Quantitative Type Theory (QTT) 為核心，標成 `0` 次的證明、型別與索引在編譯後完全刪除。
- **不用 GC**：Perceus 精確參考計數，搭配 FBIP 記憶體重用；`1` 次（線性）的值對應 Rust 的 ownership。
- **資料表示由使用者掌控**：scalar 不裝箱、struct 攤平、單態化。
- **系統程式**：freestanding 模式、`unsafe`、MMIO、inline assembly、中斷；作業系統本身在 [leeos](https://github.com/ccc-lee/leeos) 開發。
- **硬體描述**：`Bits n` 的寬度和時鐘域都寫在型別裡；合成、FPGA 與 CPU 設計在 [leeda](https://github.com/ccc-lee/leeda) 開發。
- **數學**：`examples/math/` 收錄代數、幾何、邏輯、微積分與測度論的證明，全部由 kernel 檢查；更完整的數學函式庫在 [leemath](https://github.com/ccc-lee/leemath) 開發。
- **小而可信的 kernel**：`lee-check` 是不連結 elaborator 的獨立檢查器，會印出定理的陳述與它依賴的所有公理。
- **為 AI 作者設計**：elaborator 只接受唯一解、不猜測；錯誤訊息是結構化資料；附有給 AI 讀的寫作指南。
- **AI**：在型別中檢查 tensor 形狀、自動微分；神經網路與 GPU 後端在 [leeai](https://github.com/ccc-lee/leeai) 開發。
- **用 Lean 的定理**：直接讀 Lean 工具鏈的 `.olean`，`import Lean.Init.Data.Nat.Basic` 後用 `Lean.Nat.add_comm`；每個匯入的宣告都由 Lee 的 kernel 重新檢查，不信任 Lean。
- **C FFI**：`@[extern_c "sym"]` 讓 Lee 定義在執行時呼叫 C 函數（證明仍用 Lee 本體），`@[export_c "sym"]` 讓 C 呼叫 Lee。
- **實作**：kernel、檢查器與前端用 Rust 撰寫；後端用 Lee 寫，由 VM 直譯執行。不做完整自舉，改為讓使用者用 Lee 寫 tactic 與巨集。

## 範例（暫定語法）

```lee
inductive Vec (α : Type) : Nat → Type where
  | nil  : Vec α 0
  | cons : α → Vec α n → Vec α (n + 1)

-- n 只在編譯期存在，執行期被刪除
def head {0 n : Nat} (v : Vec α (n + 1)) : α :=
  match v with
  | cons x _ => x
```

系統程式（作業系統見 [leeos](https://github.com/ccc-lee/leeos)）：

```lee
-- 頁表映射：合約說明它只改動 va 這一頁的映射
def map (1 pt : PageTable) (va : VAddr) (pa : PAddr) (f : Flags) : PageTable
  requires aligned va ∧ aligned pa
  ensures  ∀ v, lookup result v = if page v = page va then some (pa, f) else lookup pt v
```

電路（合成與 FPGA 見 [leeda](https://github.com/ccc-lee/leeda)）：

```lee
-- 8 位元計數器：軟體裡是串流函數，硬體裡是一個暫存器加一個加法器
def counter {0 d : Domain} (en : Signal d Bool) : Signal d (Bits 8) :=
  mealy (fun s e => (if e then s + 1 else s, s)) 0 en

theorem counter_spec : ∀ t, (counter (pure true)).at t = Bits.ofNat t := by
  ...
```

## 安裝

預先編好的執行檔（macOS、Linux；arm64、x86_64），裝到 `~/.lee/bin`：

```sh
curl -fsSL https://raw.githubusercontent.com/ccc-lee/lee/main/install.sh | sh
```

或用 cargo 從原始碼編譯：

```sh
cargo install lee
```

更新：`lee self update`（cargo 安裝的請再執行一次 `cargo install lee`）。

不需要 repo：標準函式庫、後端與 C runtime 都嵌入在執行檔裡，第一次執行時展開到 `~/.lee/`。`lee env` 印出 `lee` 用到的路徑。`lee build` 需要 C 編譯器（`cc`）。

## 編輯器

VS Code：[`editors/vscode`](https://github.com/ccc-lee/lee/blob/main/editors/vscode/README.md)（語法高亮；錯誤、hover 顯示型別與證明目標、跳到定義、補全）。其他編輯器：把 `lee lsp` 設為 `.lee` 檔的 language server。

## 使用

```sh
cargo build
target/debug/lee check FILE.lee          # 型別檢查
target/debug/lee run FILE.lee            # 在 VM 上執行
target/debug/lee run --ffi x.c FILE.lee  # 連同 C 程式（@[extern_c]）執行
target/debug/lee build -o OUT FILE.lee   # 編譯成原生執行檔（需要 cc）
target/debug/lee-check FILE.core          # 只用 kernel 重新檢查
target/debug/lee-lean import Init.Prelude Nat.le_trans -o x.core   # Lean 宣告 → .core
```

專案（像 git、cargo 一樣的子指令）：

```sh
lee new hello        # 建立 hello/：lee.toml、src/Main.lee、.gitignore
cd hello
lee run              # 不給檔案時，用目前目錄（或上層）lee.toml 的主程式
lee run -- a b       # 傳參數給程式
lee check            # 型別檢查整個專案（從主程式 import 到的模組）
lee build            # 編譯成 build/hello
lee doc --open       # 產生 HTML 文件（build/doc/）
lee search json       # 搜尋套件登錄
lee add NAME          # 加上登錄中的套件
lee publish           # 發佈（打標籤、列入登錄）
lee fmt              # 格式化（--check 給 CI 用）
lee test             # 執行 tests/ 中的測試（`-- expect:` 比對輸出、`-- error:` 預期錯誤）
lee init             # 在目前的目錄建立專案
lee new --lib json   # 函式庫（src/Lib.lee，沒有 main）
lee add json --path ../json                 # 相依套件：import json、import json.Parse
lee add web --git https://… --tag v1.0      # git 相依，commit 記在 lee.lock
lee update / lee tree / lee remove json
lee help             # 所有指令
```

`src/Main.lee` 的 `import Util.Math` 會找 `src/Util/Math.lee`。

`lee build` 把抹除後的程式（`lee dump --ir`）交給用 Lee 寫的後端 [`compiler/back`](https://github.com/ccc-lee/lee/blob/main/crates/lee/dist/compiler/back/Back.lee)，後端在 VM 上執行並產生 C，再與 [`runtime/lee.c`](https://github.com/ccc-lee/lee/blob/main/crates/lee/dist/runtime/lee.c) 一起編譯。

## 架構

```mermaid
flowchart LR
  SRC[".lee"] --> FE[Parser / Elaborator]
  FE --> CORE[(".core")]
  CORE --> CHECK["Kernel / lee-check"]
  CORE --> ERASE[Erasure]
  ERASE --> VM[VM]
  ERASE --> IR[(".ir")] --> C["C / RISC-V"] --> BIN["執行檔 / 作業系統映像"]
  ERASE --> RTL[(".rtl")] --> SV[SystemVerilog] --> FPGA[FPGA]
```

`.core`、`.ir`、`.rtl` 都是文字格式，可以用來除錯，也用來在自舉時比對輸出。

## 最終目標

用 Lee 寫 RISC-V 的 ISA 規格（本專案）、設計一顆 CPU（[leeda](https://github.com/ccc-lee/leeda)）、寫一個作業系統（[leeos](https://github.com/ccc-lee/leeos)），分別證明 CPU 符合 ISA、作業系統符合它的規格、Lee 編譯器保持語意，組合成一條端到端定理，再讓這個作業系統在這顆 CPU（FPGA）上開機。姊妹專案分工：Lee 提供語言、證明工具、編譯器與 ISA 規格，[leeda](https://github.com/ccc-lee/leeda) 負責硬體，[leeos](https://github.com/ccc-lee/leeos) 負責作業系統，[leeai](https://github.com/ccc-lee/leeai) 負責張量、自動微分與神經網路，[leemath](https://github.com/ccc-lee/leemath) 負責數學函式庫，[leegui](https://github.com/ccc-lee/leegui) 負責桌面 GUI，[leedb](https://github.com/ccc-lee/leedb) 負責資料庫。

## 專案結構

| 路徑 | 內容 |
|---|---|
| `crates/` | 用 Rust 寫的 stage 0：前端、kernel、`lee-check`、VM |
| `compiler/` | 用 Lee 寫的編譯器：`back/`（軟體與硬體後端）、`front/` |
| `runtime/` | C runtime |
| `lib/` | 標準函式庫：`core`、`std`、`bits`、`logic`、`hw`、`os` |
| `models/` | RISC-V ISA 與平台周邊的形式規格（可執行） |
| `examples/` | 範例：數學證明（`examples/math/`） |
| `tests/`、`bench/` | 測試與效能比較 |
| `skills/`、`AGENTS.md` | 給 AI 讀的寫作指南 |
| `doc/` | 設計文件 |

## 文件

- [路線圖](https://github.com/ccc-lee/lee/blob/main/doc/roadmap.md)：目標、核心型別論、信任基礎、里程碑 M0–M14
- [v1.x 路線圖](https://github.com/ccc-lee/lee/blob/main/doc/roadmap1.x.md)：證明能力、標準函式庫、系統程式、驗證後端
- 作業系統：[leeos](https://github.com/ccc-lee/leeos)；硬體與 EDA：[leeda](https://github.com/ccc-lee/leeda)；AI：[leeai](https://github.com/ccc-lee/leeai)；數學：[leemath](https://github.com/ccc-lee/leemath)；GUI：[leegui](https://github.com/ccc-lee/leegui)；資料庫：[leedb](https://github.com/ccc-lee/leedb)

## 參考

Rattle / AnTT、Lean 4、Idris 2、Koka、seL4、Clash、Kami、Kôika、CakeML。詳見 [路線圖 §15](https://github.com/ccc-lee/lee/blob/main/doc/roadmap.md#15-參考)。

## 授權

[MIT](https://github.com/ccc-lee/lee/blob/main/LICENSE)
