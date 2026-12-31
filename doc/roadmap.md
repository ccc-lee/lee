# Lee 路線圖

> Lee 是一個依賴型別的函數式語言：**可以像 Lean 一樣寫證明，執行速度和 Rust 同級**，並且能用同一個語言寫**作業系統、應用程式、AI 程式，以及硬體電路（HLS）**。
> kernel、檢查器與前端用 Rust 撰寫，後端用 Lee 撰寫；不做完整自舉，改以 Lee 寫的 tactic 與巨集擴充證明工具（見 M6）。

本版參考了 Anthropic 的 [Rattle](https://github.com/anthropics/rattle)（可驗證的系統語言）與其證明助理 AnTT 的經驗，見 [§12](#12-從-rattle--antt-學到的事)。

## 目錄

- [1. 目標](#1-目標)
- [2. 設計原則](#2-設計原則)
- [3. 核心型別論](#3-核心型別論)
- [4. 架構總覽](#4-架構總覽)
- [5. 自舉策略](#5-自舉策略)
- [6. 作業系統](#6-作業系統)
- [7. 硬體設計（HLS）](#7-硬體設計hls)
- [8. 端到端驗證](#8-端到端驗證)
- [9. 信任基礎](#9-信任基礎)
- [10. 專案目錄規劃](#10-專案目錄規劃)
- [11. 里程碑](#11-里程碑)
- [12. 從 Rattle / AnTT 學到的事](#12-從-rattle--antt-學到的事)
- [13. 測試策略](#13-測試策略)
- [14. 風險與對策](#14-風險與對策)
- [15. 參考](#15-參考)

---

## 1. 目標

| 面向 | 目標 |
|---|---|
| 證明 | 依賴型別、歸納型別、tactics；小而可信的 kernel；不連結 elaborator 的獨立檢查器 |
| 執行速度 | 不用 GC；證明與型別在執行期零成本；與 Rust 相比在 $1.5\times$ 以內 |
| 編譯速度 | 以宣告為單位快取、平行檢查；增量建置的目標是從存檔到執行檔 1 秒以內 |
| 系統與作業系統 | 不依賴 runtime（freestanding）、`unsafe`、MMIO、inline assembly、中斷；能寫可開機的 RISC-V 作業系統，**並在 Lee 中證明它的正確性**（隔離、trap 處理、系統呼叫符合抽象規格） |
| 硬體 | 同一份 Lee 函數可以在 CPU 上執行，也可以合成成電路（Verilog）；**在 Lee 中證明電路符合規格**（例如 CPU 符合 ISA） |
| 端到端驗證 | 作業系統的證明與 CPU 的證明在同一份 RISC-V ISA 規格上接合，組合成「這個作業系統在這顆 CPU 上的行為符合規格」（§8） |
| AI | 在型別中檢查 tensor 形狀、編譯期自動微分、GPU 後端；也可以用 HLS 設計 AI 加速器 |
| AI 作者 | 行為可預測的 elaborator、結構化的錯誤訊息、給 AI 讀的 skill 文件 |
| 可擴充 | 後端用 Lee 寫；使用者用 Lee 寫 tactic 與巨集。前端與 kernel 留在 Rust，不做完整自舉（2026-12-23 決定，見 M6） |

**最終展示目標（capstone）**：

> 用 Lee 寫 RISC-V 的 ISA 規格，用 Lee 設計一顆 RISC-V CPU 並證明它符合 ISA 規格，用 Lee 寫一個作業系統並證明它符合作業系統規格，最後在這顆 CPU（FPGA）上開機。這些證明組合成一條端到端的定理，全部由同一個 kernel 檢查。

## 2. 設計原則

1. **一個語意，三種執行方式。** 一個 Lee 函數可以由 VM 直譯、編譯成機器碼，或者（如果屬於硬體子集）合成成電路。硬體模擬就是執行這個函數。
2. **QTT（使用次數）是效能的核心。** 次數 $\sigma \in \{0, 1, \omega\}$：$0$ 在編譯後刪除，$1$ 是線性（對應 ownership，可以原地修改），$\omega$ 是一般共享值。
3. **小而可信的 kernel。** Elaborator、tactics、最佳化器都不必被信任。kernel 只看到 eliminator，沒有 metavariable，也不做終止性檢查（這些由 elaborator 轉成 eliminator 時處理）。
4. **Elaborator 行為可預測**（學 AnTT）：
   - 只接受唯一解：unification 不猜、不給預設值；推不出來就要求使用者寫明；
   - 等待而不重試：缺少型別的規則先等待，不做回溯；
   - tactic 是放在證明位置的「項」，沒有可變的 goal state；
   - 輸出相同：同樣的輸入在任何平行度下都產生逐位元相同的 `.core`。
5. **定義預設不展開。** 要在證明中展開要寫 `unfolding f`；`abbrev` 一律展開。這讓快取和平行檢查能以單一宣告為單位。
6. **語法像 Lean，但不承諾相容。** 沿用 `def`、`theorem`、`inductive`、`structure`、`match`、`fun`、`do`、`by`；與 Lean 的相容做在**證明項層級**（匯入 `lean4export` 的輸出），不做在語法層級。
7. **終止性分級。** `def` 必須終止；`partial def` 可以不終止，但對 kernel 是不透明常數；硬體子集裡的函數必須是有界的（見 §7）。
8. **把信任基礎寫清楚**，並且記錄每一個找到的 soundness 漏洞（見 §9）。

## 3. 核心型別論

M1 就要決定，之後不輕易更動：

| 項目 | 決定 |
|---|---|
| 宇宙 | `Sort u`，universe 多型，非 cumulative |
| `Prop` | `Sort 0`，impredicative，**定義上的證明無關性**；`Prop` 的值一律為 $0$ 次 |
| 函數 | Π、λ，綁定上帶有次數 $\sigma$ |
| 資料 | 歸納家族（indexed、mutual），自動產生 recursor；record 有 η |
| 商型別 | `Quot`（M8 加入，匯入 Lean 證明時需要） |
| 公理 | 預設沒有；`Classical.choice` 等由專案以名稱明確開啟，並列在信任報告中 |
| 內建值 | 大整數 `Nat`、`u8`…`u64`、`Bits n` 在 kernel 裡有原生實作，以宣告的定律約束 |

型別判斷寫作 $\Gamma \vdash t \overset{\sigma}{:} A$。`.core` 格式從第一天起就記錄次數；早期 kernel 可以先不檢查次數，但格式不必再改。

和 Lean 相同的 `Prop` 規則讓 erasure 很自然：證明全部刪除。也讓匯入 Lean／Mathlib 的證明項比 AnTT（cubical、沒有 `Prop`）容易。

## 4. 架構總覽

```mermaid
flowchart TB
  SRC[".lee 原始碼"] --> FE["前端<br/>Parser / Elaborator / match 編譯"]
  FE --> CORE[(".core<br/>核心項 + 內容雜湊")]
  CORE --> K["Kernel"]
  CORE --> CHECK["lee-check<br/>獨立檢查器，不連結 elaborator"]
  CORE --> ERASE["Erasure<br/>刪除 0 次的項"]
  ERASE --> VM["VM<br/>bytecode 直譯"]
  ERASE --> MONO["單態化 / Unboxing"]
  MONO --> IR[(".ir<br/>λ_RC，有形式語意")]
  IR --> PERCEUS["Perceus / Borrow / Reuse"]
  PERCEUS --> CGEN["C 後端"] --> BIN["執行檔 / 核心映像"]
  MONO --> HW["硬體子集檢查"]
  HW --> RTL[(".rtl<br/>同步電路 IR")]
  RTL --> SV["SystemVerilog"] --> FPGA["Verilator / Yosys / FPGA"]
  PERCEUS -.未來.-> NATIVE["RISC-V / x86 / ARM 原生後端"]
  MONO -.未來.-> MLIR["MLIR / GPU"]
```

三個**文字格式的交換點**：

| 格式 | 位置 | 用途 |
|---|---|---|
| `.core` | elaboration 之後 | kernel 與 `lee-check` 的輸入、快取、自舉比對、Lean 證明匯入 |
| `.ir` | lowering 之後 | 軟體後端輸入；有形式語意，未來可證明後端正確 |
| `.rtl` | 硬體 lowering 之後 | 硬體後端輸入；可以和軟體模擬逐週期比對 |

三者都要有**正規化的文字表示**，相同輸入產生逐位元相同的輸出。

## 5. 自舉策略

> 2026-12-23：不做完整自舉（見 M6）。本節的 5.1、5.2 已實現於 M5（後端用 Lee 寫、由 VM 執行）；用 Lee 改寫前端、stage0 等後續步驟不再列入計畫，留作記錄。

### 5.1 學 Rattle：讓 Lee 先能被直譯執行

舊版計畫是「用 Rust 寫完整編譯器，再逐段改寫成 Lee」，後端會寫兩次。新的計畫參考 Rattle 由 AnTT 直譯執行第一個編譯器的做法：

- **Rust 只寫**：parser、elaborator、kernel、erasure，以及一個 bytecode VM。
- **後端從一開始就用 Lee 寫**：單態化、λ_RC、Perceus、C 後端、硬體後端，都只寫一次。

```mermaid
flowchart LR
  subgraph A["階段 A：Rust"]
    RFE["Rust 前端 + Kernel"] --> RVM["Rust VM"]
  end
  subgraph B["階段 B：Lee 後端"]
    BACK["compiler/back（Lee 原始碼）"]
  end
  BACK -->|"Rust 前端轉成 .core"| RVM
  RVM -->|"VM 執行後端，編譯後端自己"| NB["原生的 lee-back"]
  subgraph C["階段 C：Lee 前端"]
    FRONT["compiler/front（Lee 原始碼）"]
  end
  FRONT -->|"Rust 前端 + lee-back"| NF["原生的完整 lee"]
  NF -->|"編譯自己兩次"| FIX["不動點"]
```

### 5.2 各階段

| 階段 | 由誰建置 | 結果 | 驗收 |
|---|---|---|---|
| S0 | Cargo | `leec0`：Rust 前端、kernel、VM | 子集測試在 VM 上通過 |
| S1 | `leec0` 的 VM 執行 `compiler/back` | 原生的 `lee-back`（慢的組建，但只跑一次） | 後端測試通過 |
| S2 | Rust 前端 + `lee-back` | 原生的完整 `leec1`（前端也是 Lee） | 所有測試通過；與 Rust 前端輸出的 `.core` 相同 |
| S3 | `leec1` | `leec2` | 所有測試通過 |
| S4 | `leec2` | `leec3` | `leec2` 與 `leec3` 產生的 C **逐位元相同** |

達到不動點後，把 `leec2` 產生的 C 提交到 `stage0/`，之後只需要 C 編譯器就能重建。

### 5.3 自舉之後，Rust 留下什麼

| 元件 | 去留 |
|---|---|
| `lee-check`（Rust kernel） | **永久保留**，作為獨立驗證器，不連結任何 elaborator |
| Rust 前端、VM | 退役（VM 可留作測試用的參考直譯器） |

### 5.4 自舉子集

`compiler/` 只能使用下列功能，Rust 前端與 VM 也只需要完整支援這些：

- 歸納型別、pattern matching、遞迴、`partial def`
- 參數多型、隱式參數（pattern unification）、簡單的 type class
- `u8/u32/u64/i64/bool/char`、`Nat`、`String`、`Array`、`HashMap`
- `Except` 錯誤處理、檔案與命令列 IO
- 模組系統

證明、tactics、作業系統、硬體、tensor 都在自舉之後實作。

## 6. 作業系統

### 6.1 語言需要提供的功能

| 功能 | 說明 |
|---|---|
| Freestanding 模式 | 不連結 C runtime；使用者提供 allocator 或完全不配置記憶體 |
| 不用 RC 的子集 | `#[no_alloc]`：只允許 unboxed 值、線性值與靜態資料；中斷處理器必須在這個子集內 |
| `unsafe` | 裸指標、指標運算、型別轉換 |
| MMIO | `volatileRead` / `volatileWrite`，不會被最佳化掉或重排 |
| Inline assembly | 以 effect 標記，可以寫上合約描述它的效果 |
| 資料布局 | `repr(C)`、`packed`、`align`；指定 section 與 linker script |
| 中斷與 trap | 指定呼叫慣例的進入點（`naked`、`interrupt`） |
| 合約 | `requires` / `ensures` 語法糖，編譯成 refinement（學 Rattle） |

範例（暫定語法）：

```lee
def UART0 : Addr := 0x1000_0000

-- 傳送一個位元組：等待 THR 為空，再寫入
def uartPut (c : u8) : Kernel Unit := unsafe do
  while (volatileRead (UART0 + LSR) &&& 0x20) == 0 do pure ()
  volatileWrite (UART0 + THR) c

-- 頁表映射：合約說明它只改動 va 這一頁的映射
def map (1 pt : PageTable) (va : VAddr) (pa : PAddr) (f : Flags) : PageTable
  requires aligned va ∧ aligned pa
  ensures  ∀ v, lookup result v = if page v = page va then some (pa, f) else lookup pt v
```

### 6.2 目標平台

先做 **RISC-V 64（QEMU `virt` 機器）**：ISA 簡潔、開放，最容易寫出形式規格；之後才考慮 x86-64 與 ARM64。

### 6.3 驗證

作業系統的證明方法見 [§8.3](#83-證明作業系統)，它如何與 CPU 的證明接合見 [§8.1](#81-證明鏈)。

## 7. 硬體設計（HLS）

### 7.1 硬體子集

只要函數符合以下條件，就可以合成成電路：

- 所有型別在單態化之後**大小固定**：`Bits n`、`Bool`、固定長度的 `Vec α n`、record、enum。寬度 `n` 是 $0$ 次的參數，編譯後消失，但決定了導線寬度。
- 沒有堆積配置，沒有 RC。
- 遞迴必須有界：結構遞迴的深度在編譯期已知（會展開），或者寫成狀態機。
- 沒有 IO effect；與外界的互動只透過 `Signal` 介面。

編譯器會檢查這些條件，違反時給出明確的錯誤。

### 7.2 兩種寫法

**(a) 同步電路（RTL 風格，參考 Clash）**：`Signal d α` 在證明中就是時間到值的串流 `Nat → α`，在硬體中是一條導線。時鐘域 `d` 是 $0$ 次的型別參數，所以跨時鐘域的錯誤會在型別檢查時被擋下來。

```lee
-- 8 位元計數器：軟體裡是串流函數，硬體裡是一個暫存器加一個加法器
def counter {0 d : Domain} (en : Signal d Bool) : Signal d (Bits 8) :=
  mealy (fun s e => (if e then s + 1 else s, s)) 0 en

-- 證明：致能一直為真時，第 t 個週期的輸出是 t mod 256
theorem counter_spec : ∀ t, (counter (pure true)).at t = Bits.ofNat t := by
  ...
```

**(b) 高階綜合（HLS 風格，參考 Vitis HLS）**：寫普通的函數和迴圈，編譯器自動排程（scheduling）、配置運算單元（binding），產生狀態機加資料通路。用標註控制管線化與展開：

```lee
@[hls pipeline, ii := 1]
def dot (a b : Vec (Bits 16) 64) : Bits 40 :=
  (Vec.zipWith (· * ·) a b).foldl (· + ·) 0
```

### 7.3 硬體後端

1. 硬體子集 → `.rtl`：同步電路 IR，元件包括暫存器、組合邏輯、記憶體、模組實例。
2. `.rtl` → **SystemVerilog**。直接輸出文字，不依賴 C++ 工具鏈，方便自舉。之後可加上 FIRRTL / CIRCT 後端。
3. 工具鏈：用 Verilator 模擬、Yosys 合成，再上 FPGA。

### 7.4 正確性

測試方面，同一份函數在 VM 上執行，結果與 Verilator 模擬逐週期比對。證明方法見 [§8.4](#84-證明電路)。

## 8. 端到端驗證

證明是 Lee 的核心用途，不是附加功能：作業系統和電路都要能在 Lee 裡證明正確，而且兩邊的證明要能**組合**起來。

### 8.1 證明鏈

所有證明在同一個接點會合：**用 Lee 寫的 RISC-V ISA 規格**（`models/riscv`）。它可以執行（當作指令集模擬器），也是證明中的規格。

```mermaid
flowchart TB
  OSSPEC["作業系統抽象規格<br/>（狀態機）"]
  OSSRC["作業系統原始碼（Lee）"]
  ISA["RISC-V ISA 規格<br/>models/riscv"]
  CPU["CPU 電路（Lee Signal）"]
  RTL[".rtl / Verilog"]
  OSSRC -->|"① 作業系統精化（refinement）"| OSSPEC
  OSSRC -->|"② 後端：.ir → RISC-V 機器碼"| ISA
  CPU -->|"③ CPU 符合 ISA"| ISA
  RTL -->|"④ 硬體後端保持語意"| CPU
  OSSPEC -.->|"⓪ 安全性質：隔離、不干擾"| PROP["性質 Φ"]
```

符號：$A \sqsubseteq B$ 表示「$A$ 的每一條可觀察行為（trace）都是 $B$ 允許的行為」。

| 編號 | 定理 | 何時證明 |
|---|---|---|
| ⓪ | $\mathit{OSSpec} \models \Phi$：抽象規格滿足安全性質（行程隔離、不干擾） | M10 |
| ① | $\llbracket \mathit{os} \rrbracket_{\mathit{ir}} \sqsubseteq \mathit{OSSpec}$：實作精化抽象規格 | M10 |
| ② | $\llbracket \mathrm{compile}(p) \rrbracket_{\mathit{isa}} \sqsubseteq \llbracket p \rrbracket_{\mathit{ir}}$：後端保持語意 | M9 先信任，M14 證明 |
| ③ | $\mathit{cpu} \sqsubseteq \mathit{isa}$：CPU 在每條指令退出（retire）時的狀態符合 ISA | M12 |
| ④ | $\llbracket \mathrm{verilog}(c) \rrbracket \equiv \llbracket c \rrbracket_{\mathit{Signal}}$：硬體後端保持語意 | M11 先信任，M14 證明 |

因為 $\sqsubseteq$ 有遞移性，把 ① ② ③ 接起來就得到端到端定理：

$$
\mathit{cpu}\big(\mathrm{compile}(\mathit{os})\big) \;\sqsubseteq\; \mathit{OSSpec} \quad\text{因此}\quad \mathit{cpu}\big(\mathrm{compile}(\mathit{os})\big) \models \Phi
$$

在 ② 與 ④ 證明之前，它們是**明列在信任基礎中的假設**（§9），不是默默信任。

### 8.2 共用的證明基礎

| 函式庫 | 內容 | 用在 |
|---|---|---|
| `lib/logic/refine` | trace、模擬關係（simulation）、精化的定義與組合定理 | 全部 |
| `lib/logic/sep` | 分離邏輯（separation logic），描述指標與記憶體所有權 | 作業系統、`unsafe` |
| `lib/hw/stream` | `Signal` 的語意（時間到值的串流）、對時間做歸納 | 電路 |
| `lib/bits` | `Bits n` 的代數定理；bit-blasting tactic | 作業系統（位元運算、頁表）、電路 |
| `models/riscv` | ISA 規格：RV64I/M/A、Zicsr、特權架構、Sv39 | 兩邊的接點 |
| `models/platform` | 周邊裝置規格：UART、CLINT、PLIC、virtio | 作業系統的驅動程式 |

決策程序（decision procedure）採用**「求解器不受信任、證書由 kernel 檢查」**的方式：

- `bv_decide`：把 `Bits n` 的命題轉成 SAT，交給外部 SAT 求解器，求解器回傳 LRAT 證書，由 Lee 寫的檢查器驗證。這是電路證明的主力工具。
- `omega`：線性整數算術。
- 選用的 SMT 若沒有證書，會被列為 oracle 公理，出現在信任報告裡。

### 8.3 證明作業系統

參考 seL4 的分層精化做法：

1. **抽象規格**：把作業系統寫成一個狀態機（行程表、位址空間、系統呼叫的效果），在這一層證明安全性質 ⓪。
2. **實作精化** ①：證明 Lee 寫的實作（含 `unsafe` 程式碼）精化抽象規格。指標與記憶體用分離邏輯描述；`requires` / `ensures` 合約編譯成證明義務。
3. **機器介面**：trap 進入與返回、CSR 操作、MMIO 以 `models/riscv` 和 `models/platform` 的語意描述；inline assembly 必須附上合約，並以 ISA 規格證明合約成立。
4. **第一批要證明的性質**：
   - 頁表映射正確（`map` / `unmap` 的合約）；
   - 使用者行程無法讀寫其他行程或核心的記憶體；
   - trap 處理會保存並恢復使用者暫存器；
   - 系統呼叫的效果符合抽象規格。
5. **範圍控制**：先做單一 hart（單核心）；多核心與並行之後再處理。

### 8.4 證明電路

1. **組合邏輯**：電路就是一個函數，直接證明它等於規格函數；`Bits` 的命題交給 `bv_decide`。
2. **時序電路**：`Signal` 的語意是串流 `Nat → α`，性質用「對時間做歸納」證明，或者證明一個每個週期都成立的不變量。
3. **CPU 符合 ISA** ③：定義抽象函數（abstraction function），把 CPU 的微架構狀態（管線、暫存器檔、記憶體）對應到 ISA 狀態，在指令退出時比對。管線化 CPU 用 flushing 的方法（Burch–Dill）處理還在管線中的指令。
4. **HLS 的結果**：證明 HLS 產生的狀態機計算出的值等於原本的函數。先以逐週期比對測試，之後再證明 HLS 排程保持語意。
5. **一份程式碼，兩種用途**：規格函數本身也能在 VM 上執行，所以規格可以直接拿來產生測試的預期結果。

### 8.5 驗收標準

證明不是「能寫就好」，每個里程碑都要通過：

- `lee-check` 從空快取重新檢查所有證明；
- `lee-check --show` 列出頂層定理的陳述與所有公理，除了明列的假設之外沒有其他公理；
- 沒有 hole、沒有 `sorry`。

## 9. 信任基礎

`doc/trust.md` 從 M0 開始維護，每一層都要寫清楚依賴什麼：

| 宣稱 | 依賴 |
|---|---|
| 「這個項有這個型別」 | kernel、`.core` 讀取器、內建值的原生實作、rustc |
| 「沒有證出 ⊥」（正式驗證） | `lee-check` 從空快取重新檢查，加上 `--show` 印出的公理清單 |
| 「這段文字代表這個定理」 | elaborator；用 `lee-check --show NAME` 印出陳述，由人閱讀確認 |
| 「執行檔符合證明」 | 後端（§8.1 定理 ②，M14 之前是假設）、C 編譯器或原生後端、硬體 |
| 「電路符合證明」 | 硬體後端（§8.1 定理 ④，M14 之前是假設）、Yosys、FPGA 工具鏈 |
| 「作業系統在 CPU 上符合規格」 | 以上兩項，加上 `models/riscv`、`models/platform` 確實描述了真實的晶片與周邊（以測試比對，無法證明） |

具體規則：

- 所有 Rust crate 在 release profile 一律設 `overflow-checks = true`；kernel 中的計數器用 `u64` 或 checked 運算。（AnTT 有兩個 ⊥ 漏洞來自 32 位元計數器溢位。）
- 快取以內容雜湊為 key，並記錄所依賴的一切；寫入時先寫暫存檔再 rename；提供 `--no-cache`。正式驗證一律使用空的快取目錄。（AnTT 31 次錯誤接受中有 21 次來自快取。）
- `lee report --json` 列出這次執行信任了哪些東西：快取、公理、hole、原生擴充。
- 找到的 soundness 漏洞記錄在 `doc/soundness.md`，每一條都要有編號、原因與修正方式。

## 10. 專案目錄規劃

```text
lee/
├── Cargo.toml            # Rust workspace（stage 0）
├── crates/
│   ├── lee-syntax/       # lexer、parser、AST、診斷訊息
│   ├── lee-core/         # 核心項、.core 讀寫、內容雜湊、kernel
│   ├── lee-check/        # 獨立檢查器（只依賴 lee-core）
│   ├── lee-elab/         # 名稱解析、elaborator、unification、match 編譯
│   │   └── core/         # 每個檔案都會載入的基礎模組（lib/core 是指向這裡的 symlink）
│   ├── lee-vm/           # erasure、bytecode、VM
│   └── lee/              # `lee` 指令
│       └── dist/         # 嵌入執行檔的 lib/、compiler/、runtime/
├── lib → crates/lee/dist/lib            （以下三個是 symlink）
├── compiler → crates/lee/dist/compiler
├── runtime → crates/lee/dist/runtime
├── compiler/             # 用 Lee 寫的編譯器
│   ├── back/             # 單態化、λ_RC、Perceus、C 後端、硬體後端
│   └── front/            # parser、elaborator（階段 C）
├── runtime/              # C runtime：物件標頭、RC、配置器、IO
├── lib/
│   ├── core/             # 不需要配置記憶體的部分（OS 與硬體也能用）
│   ├── std/              # String、Array、HashMap、IO
│   ├── bits/             # Bits n 的定理與 bv_decide
│   ├── logic/            # 精化（refine）、分離邏輯（sep）
│   ├── hw/               # Signal、mealy、記憶體區塊、串流語意
│   └── os/               # MMIO、中斷、頁表
├── models/
│   ├── riscv/            # RISC-V ISA 形式規格（可執行）
│   └── platform/         # UART、CLINT、PLIC、virtio 的規格
├── examples/
│   ├── os/               # RISC-V 作業系統
│   └── cpu/              # RISC-V CPU（HLS）
├── stage0/               # 自舉後提交的 C 原始碼
├── tests/                # accept/reject、golden、往返測試
├── bench/                # 與 Rust / C 對照的效能測試
├── skills/               # 給 AI 讀的 Lee 寫作指南
├── AGENTS.md
└── doc/
```

Rust 程式碼寫成**容易翻譯成 Lee** 的風格：以 `enum` + `match` + 純函數為主，用 arena + index，避免繁複的 trait 與 lifetime。

## 11. 里程碑

**v0.129 起的順序（2026-12-24 調整）**：MT 工具鏈 → MS 標準函式庫 → MF 語法凍結 → v1.0。作業系統、證明、電路等（M9–M14、Capstone）延到 v1.x。

```mermaid
flowchart LR
  M0[M0 骨架] --> M1[M1 Kernel] --> M2[M2 前端] --> M3[M3 VM] --> M4[M4 標準庫]
  M4 --> M5[M5 Lee 後端] --> M7[M7 QTT 與依賴型別]
  M7 --> M8[M8 證明工具]
  M7 --> M9[M9 系統程式]
  M8 --> M10[M10 驗證作業系統]
  M9 --> M10
  M7 --> M11[M11 HLS]
  M8 --> M12[M12 驗證 CPU]
  M11 --> M12
  M10 --> CAP[Capstone<br/>端到端定理]
  M12 --> CAP
  CAP --> M14[M14 驗證後端]
  M7 --> M13[M13 AI]
  M5 --> MT[MT 工具鏈]
  MT --> MS[MS 標準函式庫] --> MF[MF 語法凍結] --> V1[v1.0]
  V1 --> M9
  M14 --> V1X[v1.x]
  M13 --> V1X
  V1X --> M6[M6 Lee 寫的 tactic]
```

| 階段 | 里程碑 | 語言 |
|---|---|---|
| 一、基礎 | M0–M4 | Rust |
| 二、後端 | M5 | Lee（由 VM 執行，再編譯自己） |
| 三、語言與證明工具 | M7–M8 | Rust 前端 + Lee 函式庫 |
| 四、作業系統 | M9–M10 | Lee |
| 五、硬體 | M11–M12 | Lee |
| 六、端到端 | Capstone、M14 | Lee |
| 七、AI | M13 | Lee（可以和四、五平行） |
| 八、可擴充的證明工具 | M6（在 v1.0 之後；不做完整自舉） | Lee |

**v1.0**（2026-12-24 重新定義）：一個好用、穩定的語言與工具鏈。依序完成：

1. **MT 工具鏈**：`lee` 像 `cargo`、`uv` 一樣好用。
2. **MS 標準函式庫**：日常程式需要的資料結構、字串、檔案、行程、時間、JSON 等。
3. **MF 語法凍結**：先修正需要改的語法，再固定下來；v1.x 只增加、不破壞。
4. 發佈 v1.0 到 crates.io。✅（2026-12-25，v1.0.0）

作業系統（M9、M10）、硬體與 CPU（M11、M12）、AI（M13）、驗證後端（M14）與 Capstone 延到 **v1.x**。v1.x 的規劃見 [roadmap1.x.md](roadmap1.x.md)。M6 在之後，只做 Lee 寫的 tactic 與巨集，不做完整自舉（2026-12-23 決定）。

### 接下來的版本

每版一個 commit，完成時把 `Cargo.toml` 的版本號改成該版（`lee version` 會印出來）。先做簡單、只需要 Lee 函式庫的部分；順序可以隨時調整。

| 版本 | 內容 | 里程碑 |
|---|---|---|
| v0.5 ✅ | `Std.Refine`：轉移系統、trace、模擬關係；證明模擬蘊含 trace 包含、精化的遞移與組合 | M8 `lib/logic/refine` |
| v0.6 ✅ | `Std.Hw` 的時間歸納：`Signal` 的不變量原理（`mealy` 的狀態滿足歸納不變量則每個週期都滿足）、`register` 與 `map` 的引理；證明 `counter8` 在每個週期等於 `t mod 256` | M8 `lib/hw/stream` |
| v0.7 ✅ | `requires` / `ensures` 合約：`def f … requires P ensures Q := 本體`，產生 `f` 與定理 `f.spec`（證明寫在 `ensures_by …`，預設展開 `f` 後試 `rfl`／`decide`／`omega`／`simp`） | M9 合約語法 |
| v0.8 ✅ | `models/riscv`：RV32I 的可執行規格（解碼、執行一條指令、跑到停止），在 VM 上執行小程式並比對結果；證明幾條指令的語意引理 | M10 `models/riscv` |
| v0.9 ✅ | 匯入 Lean `Init` 的 `Nat`、`List`、`Bool` 引理：整批匯入、`lee-check` 重新檢查，拒絕的宣告逐一分類並補上翻譯缺的部分 | M8 Lean 匯入 |
| v0.10 ✅ | FFI 的字串與不透明指標，以及有副作用的 C 函數（結果型別為 `IO α`） | M9 FFI |
| v0.11 ✅ | `.ir` 的形式語意：用 Lee 寫 `.ir` 的大步語意求值器，對 `tests/run` 的程式與 VM 比對輸出 | M9 `.ir` 語意 |
| v0.12 ✅ | `Std.Int`：整數（`ofNat` / `negSucc`）、加減乘、比較、`toString`，環的基本定理 | M13 前置 |
| v0.13 ✅ | `Std.Tensor`：形狀寫在型別裡的張量（`Tensor α [m, n]`），`map`、`zipWith`、`matmul`、`transpose`；形狀不合在編譯期被拒絕；整數 MLP 前向傳播範例 | M13 `Tensor` |
| v0.14 ✅ | `ring` tactic：`Nat` 上交換半環的正規化（`Std.Ring`，以反射在 kernel 中檢查）；用它證明 `Int` 的乘法結合律與分配律 | M8 tactic |
| v0.15 ✅ | `Std.AD`：以程式轉換做自動微分（運算式樹的符號微分與反向模式），證明對多項式的微分規則；以整數梯度下降訓練一個小模型 | M13 自動微分 |
| v0.16 ✅ | `Std.Sep`：分離邏輯。有限堆積、points-to、分離合取、一個小指令語言的 Hoare 三元組與 frame 規則、迴圈不變量規則；證明 swap（串列反轉移到 v0.26） | M8 `lib/logic/sep` |
| v0.17 ✅ | `.ir` 核心的模型語意：以燃料遞迴的全函式 `evalN`，證明多給燃料不改變結果，因此大步關係 `Eval` 是決定性的；在 Lee 中證明小程式的求值 | M9 `.ir` 語意 |
| v0.18 ✅ | RV32 多週期 CPU：用 `Std.Hdl` 寫（無 shift 與 load/store），與 `Models.RiscV` 比對停機時的暫存器與 pc，輸出 Verilog 並以 Icarus 驗證、Yosys 合成 | M11 |
| v0.19 ✅ | RISC-V 後端：`Models.Ir` 的核心（自然數帶標記、建構子與閉包放在堆積）→ RV32I，在 `Models.RiscV` 上執行，與模型語意 `evalN` 比對結果 | M14 原生後端 |
| v0.20 ✅ | `models/platform`：UART 與計時器的規格；一個在 `Models.RiscV` 上執行、透過 UART 印字的小核心（兩個工作協作式切換） | M10 |
| v0.21 ✅ | 開發速度：`LEE_TIMINGS` 印出慢的宣告；golden、`ir_semantics`、`hw` 測試平行執行；`omega` 對 `%` 改用線性事實，不再拆減法 | 工具 |
| v0.22 ✅ | `Models.RiscV` 的記憶體與暫存器改成以位址位元分支的 trie（讀寫 O(32)，證明讀寫引理），取指不再走過所有寫入；RISC-V 後端測試加回 `fib 10`（6 分鐘 → 17 秒） | M10 `models/riscv` |
| v0.23 ✅ | 平台的 trap 與計時器中斷：`mstatus`／`mie`／`mtvec`／`mscratch`／`mepc`／`mcause` 與 `mtimecmp`，`csrrw`／`csrrs`／`csrrc`（含立即數）與 `mret`；小核心改成以計時器中斷搶占式切換 | M10 |
| v0.24 ✅ | `Std.Cpu` 加上 shift（五級桶式移位器）與 `lw`／`sw`（16 字的資料 RAM），與 `Models.RiscV` 比對暫存器、pc 與資料 | M11 |
| v0.25 ✅ | 把 `compiler/back/Ir.lee` 解析的真正 `.ir` 轉成 `Models.Ir`（`compiler/back/RvRun.lee`），`tests/run` 中標了 `-- rv:` 的程式，其 `result` 走 RISC-V 後端並與 VM 比對 | M14 |
| v0.26 ✅ | `Std.Sep`：堆積中的串列述詞 `lstIn`（以位址串列表示足跡），WP 形式的 load／store 規則，證明原地串列反轉（配置與釋放延後） | M8 `lib/logic/sep` |
| v0.27 ✅ | 開發建置用 `opt-level = 1`（debug-assertions 與溢位檢查照舊）：`import Std.Hdl` 從 18 秒降到 3 秒，測試快數倍；原訂的模組快取延後到 v0.28 再評估 | 工具 |
| v0.28 ✅ | `Std.Sep` 的配置與釋放：`alloc`（非決定地挑一個空的非零位址）與 `free`，frame 性質延伸到這兩個指令；`alloc_rule`、`free_rule`，例子證明配置、寫、讀、釋放後堆積為空 | M8 |
| v0.29 ✅ | 平台的使用者模式：`mstatus.MPP`，`mret` 回到使用者模式；使用者模式下 `ecall`（cause 8）、CSR 指令與 `mret`（2）、裝置存取（5／7）都陷入機器模式；小核心讓使用者程式以系統呼叫印字 | M10 `models/platform` |
| v0.30 ✅ | 使用者自訂的中序運算子：`infixl`／`infixr`／`infix`（優先順序、符號、函數），在宣告的檔案與匯入它的檔案中都能用；`Std.Sep` 以 `⋆` 表示 `star`。模組快取經量測後取消（見 M2） | M2 前端 |
| v0.31 ✅ | `lee lsp`：語言伺服器，開檔與存檔時檢查並回報第一個錯誤（JSON-RPC 與 JSON 自己寫，不加外部依賴） | M9 工具 |
| v0.32 ✅ | LSP 回報檔案中所有的錯誤：失敗的宣告跳過，其餘照樣檢查（`Elaborator::elab_file_all`） | M9 工具 |
| v0.33 ✅ | LSP hover：游標所在的名稱顯示全名與型別（`Elaborator::describe`） | M9 工具 |
| v0.34 ✅ | LSP 跳到定義：elaborator 記錄每個 kernel 宣告來自哪個檔案的哪個宣告（`State.decl_pos`），包括匯入的模組與核心函式庫 | M9 工具 |
| v0.35 ✅ | 括號內的 `if` 不看縮排：`then`／`else` 可以從任何欄位開始（原本 `show (if …` 換行後的 `else` 要比 `if` 更右邊） | M2 前端 |
| v0.36 ✅ | 沒有預期型別的 `match`（例如 `let x := match …`）由分支決定型別，不必再加型別註記 | M2 前端 |
| v0.37 ✅ | `omega` 證 `∧` 與 `∨` 目標：`a ∨ b` 由 `¬a` 證 `b`（不行就由 `¬b` 證 `a`），以 `Decidable` 而非古典邏輯組合 | M8 tactic |
| v0.38 ✅ | 補常用引理：`Std.List`（append、length、map、reverse 的基本性質，以 Lee 自己證明）、核心的 `Or.elim`／`Or.symm`／`Or.imp`／`And.symm`／`Ne.symm`、`Std.Arith` 的 `Nat.beq_refl`／`eq_of_beq_eq_true`／`ne_of_beq_eq_false`／`lt_irrefl`／`sub_self`／`add_sub_cancel`／`div_add_mod` | 函式庫 |
| v0.39 ✅ | 平台的 UART 接收與外部中斷：輸入佇列、UART 資料與狀態暫存器、PLIC 的 claim／complete、`mie.MEIE`，外部中斷優先於計時器；中斷驅動的回顯核心 | M10 `models/platform` |
| v0.40 ✅ | LSP 在證明中顯示目標：hover 在 tactic 那一行時顯示執行它之前的目標 | M9 工具 |
| v0.41 ✅ | 前序運算子：`prefix:max "♯" => f`（`max` 表示運算元是一個引數） | M2 前端 |
| v0.42 ✅ | `omega` 的整除：等式兩邊對變數係數的 gcd 同餘不同時直接反駁（`3x = 3y + 1`），證明由 `Omega.mod_contra` 反射檢查 | M8 證明工具 |
| v0.43 ✅ | LSP 顯示證明中區域變數的型別 | M9 工具 |
| v0.44 ✅ | RISC-V 規格加上 M 擴充（乘除法八個指令，含除以零與溢位的規定結果，定理 `divu_remu`）；後端的乘法改用 `mul` | M9 `models/riscv` |
| v0.45 ✅ | RISC-V 規格加上 A 擴充：`lr.w`／`sc.w`（保留位址，定理 `sc_fails`）與九個 AMO | M9 `models/riscv` |
| v0.46 ✅ | tactic 巨集：`macro "名稱" x:term : tactic => `(tactic| …)`，參數可以是 `term`、`ident`、`num` | M6 巨集 |
| v0.47 ✅ | term 巨集（`macro "dbl" x:term : term => `($x + $x)`）與 tactic 參數（`t:tactic`） | M6 巨集 |
| v0.48 ✅ | 巨集的關鍵字（mixfix）：`macro "bigger" a:term "than" b:term : term => …` | M6 巨集 |
| v0.49 ✅ | 後序運算子（`postfix:max "⁺" => succ`）與巨集的 `t:tacticSeq` 參數；代入的引數重新定位，排版不再互相干擾 | M6 巨集 |
| v0.50 ✅ | 平台的 Sv32 分頁：`satp`、`mtval`，user 模式的取指與記憶體存取經兩層頁表轉換，缺頁以 cause 12／13／15 陷入（定理 `step_fetch_fault`） | M10 `models/platform` |
| v0.51 ✅ | 行程與位址空間：兩個行程在同一虛擬位址執行同一程式，各有頁表與資料頁；計時器搶占時核心保存暫存器、切換 `satp`；系統呼叫印字元 | M10 作業系統 |
| v0.52 ✅ | 作業系統的抽象規格與隔離 ⓪：`Os.Spec` 的狀態機，`run_other`（時間片內其他行程不變）與 `run_agree`（非干擾） | M10 作業系統 |
| v0.53 ✅ | 大字面量的位移比較：`x + k` 減去字面量比較，不逐一展開 `succ`；`omega` 對 `2^32` 等大常數不再堆疊溢位 | kernel、M8 證明工具 |
| v0.54 ✅ | 分頁下的寫入只改轉換到的實體位元組：`step_paged_mem`、`store_byte_other`、`step_store_other`（隔離的基礎） | M10 作業系統 |
| v0.55 ✅ | `omega` 的大係數：乘以 $2^{62}$ 以下的字面量是線性項（以前 $2^{31}$ 起就變成原子），Fourier–Motzkin 的運算改成檢查溢位 | M8 證明工具 |
| v0.56 ✅ | 頁框隔離：轉換保留頁內位移（`translate_offset`），留在實體頁框內的 store 不改其他頁框（`step_store_frame`）；`x * k`（大 `k`）的定義相等與 `omega` 證明不再逐一展開乘法 | M10 作業系統、kernel |
| v0.57 ✅ | 規格的行程建立與結束：`spawn`（子行程複製記憶體，id 回傳給父行程）、`exit`；隔離與非干擾定理擴充到它們 | M10 作業系統 |
| v0.58 ✅ | 位址空間的隔離：store 不改另一個位址空間（`satp`）看到的內容，只要它的頁表項與資料頁不在 store 的頁框（`step_view_other`） | M10 作業系統 |
| v0.59 ✅ | LSP 顯示 `def` 本體中區域變數的型別（`fun`、`let`、`have` 等綁定的名稱） | M9 工具 |
| v0.60 ✅ | LSP 在 tactic 那一行同時顯示執行後的目標 | M9 工具 |
| v0.61 ✅ | `requires` 成為呼叫端的證明義務：前置條件是函數最後的參數，每次呼叫由 elaborator 從脈絡證明 | M9 合約語法 |
| v0.62 ✅ | `omega` 的巢狀餘數：`x % a % b = x % b`（`b` 整除 `a`）；比較原子時不再展開 `Nat.mod` | M7 自動化 |
| v0.63 ✅ | 精化 ① 的記憶體隔離：Sv32 機器上的 store 不改其他行程的抽象記憶體（`Os.Refine`） | M10 作業系統 |
| v0.64 ✅ | 頁框擁有權是不變量：store 之後其他行程仍擁有自己的頁框（`owns_store`、`step_store_owns`） | M10 作業系統 |
| v0.65 ✅ | load 與不存取記憶體的指令不改任何行程的抽象記憶體（`step_load_isolated`、`step_plain_isolated`） | M10 作業系統 |
| v0.66 ✅ | 原子指令與一般化：寫入限於一個頁框的任何狀態改變（`WritesOnly`）都保持其他行程的抽象記憶體與擁有權；`lr`、`sc`、`amo`（`step_mem_isolated`） | M10 作業系統 |
| v0.67 ✅ | trap 不寫記憶體：到期的中斷、取指與資料的分頁錯誤、使用者存取裝置、`ecall` 都保持每個行程的抽象記憶體與擁有權 | M10 作業系統 |
| v0.68 ✅ | RV64I 的可執行規格（`Models.Rv64`）：64 位元暫存器與位址、字指令（`addiw`、`addw`…）的符號延伸、`ld`／`sd`／`lwu`、6 位元移位量 | M10 作業系統 |
| v0.69 ✅ | RV64 的 M 擴充：`mul`、`mulh*`、`div*`、`rem*`（64 位元）與字版本 `mulw`、`divw`、`divuw`、`remw`、`remuw` | M10 作業系統 |
| v0.70 ✅ | Sv39 位址轉換（`Rv64.translate`）：三層頁表、1 GiB 與 2 MiB 超級頁（須對齊）、權限與 `U` 位元、canonical 位址、bare 模式 | M10 作業系統 |
| v0.71 ✅ | RV64 的監督者與使用者模式（`Rv64.Machine`）：每次取指與存取都經 Sv39 轉換，`stvec`／`sepc`／`scause`／`stval`／`satp`，`csrrw`／`csrrs`、`sret`，分頁錯誤、`ecall` 與非法指令的 trap | M10 作業系統 |
| v0.72 ✅ | 大數字的樣式以 `==` 比較：`| 384 => …` 不再展開成 384 層 `Nat.succ`（C 後端曾因巢狀過深而失敗） | M4 編譯器 |
| v0.73 ✅ | RV64 的 A 擴充：`lr`／`sc`／`amo*` 的字與雙字版本，經 Sv39 轉換，保留位址記在 `Machine.resv` | M10 作業系統 |
| v0.74 ✅ | RV64 的計時器中斷與 `sstatus`：`time`／`stimecmp`（Sstc），SIE／SPIE／SPP，`sret` 依 SPP 回到原本的模式 | M10 作業系統 |
| v0.75 ✅ | RV64 上的隔離定理：Sv39 查詢只讀路徑上的表項（`walkLevel_congr`），限於別人頁的寫入不改一個位址空間的轉換與它看到的位元組（`write_isolated`） | M10 作業系統 |
| v0.76 ✅ | RV64 隔離接到 `Machine.step`：`step_store` 算出儲存那一步，`step_store_isolated` 說限於別人頁的儲存不改另一位址空間 | M10 作業系統 |
| v0.77 ✅ | RV64 隔離：載入、計時器中斷與取指錯誤的步不改記憶體，載入的值只看它讀的位元組（`step_load_isolated`） | M10 作業系統 |
| v0.78 ✅ | RV64 隔離：資料分頁錯誤（載入、儲存）的步是 trap，不改記憶體；AMO 步限於別人頁時不改另一位址空間（`step_amo_isolated`） | M10 作業系統 |
| v0.79 ✅ | RV64 隔離：`sc` 的步，成功時寫入限於別人頁則不改另一位址空間，失敗時不寫記憶體 | M10 作業系統 |
| v0.80 ✅ | RV64 隔離：CSR 指令（含切換 `satp`）不改記憶體（`setCsr_cpu`、`csrOp_mem`、`step_csrrw`） | M10 作業系統 |
| v0.81 ✅ | RV64 整段執行的不變式：每步保持的性質在 `Machine.run` 後仍成立（`run_invariant`），每步保留某些頁則整段保留（`run_agree`） | M10 作業系統 |
| v0.82 ✅ | RV64 一般指令（ALU、乘除、跳躍、分支）的步不改記憶體（`Instr.plain`、`step_plain_mem`） | M10 作業系統 |
| v0.83 ✅ | RV64 每一步、每段執行的隔離：位址空間沒有可寫映射到 `P` 的頁時，任何一步都不改那些頁（`step_ok`），整段執行也不改（`run_isolated`） | M10 作業系統 |
| v0.84 ✅ | RV64 模型與 Spike 比對：同一支程式（I、M、A、字運算、載入儲存、跳躍）在兩邊寫到的 31 個暫存器全部相同 | M10 作業系統 |
| v0.85 ✅ | 監督者模式與 Sv39 分頁的 Spike 比對（`smode.S`：建頁表、`sret` 到使用者、`ecall` 回 handler），並以 `cargo test` 的 `spike_agrees` 自動執行 | M10 作業系統 |
| v0.86 ✅ | 在 QEMU `virt` 開機：機器模式程式經 UART 印字、接三次 CLINT 計時器中斷與一次 `ecall` trap，經 test 裝置關機；`cargo test` 的 `qemu_boots` 自動執行 | M10 作業系統 |
| v0.87 ✅ | RISC-V 64 交叉編譯：`lee build --target riscv64` 以 `riscv64-unknown-elf-gcc`（newlib）編出 RISC-V 執行檔，在 `spike pk` 上執行；`cargo test` 的 `riscv64_programs_run` 比對輸出 | M7 系統程式 |
| v0.88 ✅ | Lee 程式在 QEMU `virt` 上裸機執行：`lee build --target riscv64-virt`（自己的啟動程式、newlib 的系統呼叫走 UART 與 test 裝置），不經 `pk` | M7 系統程式 |
| v0.89 ✅ | `notation:65 a " ⊞ " b => body`：以運算元的式子定義的中序運算子，運算元代入本體、不被捕捉 | M8 Meta |
| v0.90 ✅ | `cc`：等式假設的同餘閉包，證明以 `congr`、`Eq.trans`、`Eq.symm` 重建，交給核心檢查 | M8 自動化 |
| v0.91 ✅ | `omega` 處理平移後的餘數：`(r + 4) % 4 = r % 4`、`(r+1) % 4 = (r+3) % 4` 的矛盾在 `r` 無界時也能證明 | M8 自動化 |
| v0.92 ✅ | `omega` 的等式消去：多條等式以整數係數組合，消去係數為 ±1 的變數，直到 gcd 不整除常數（`x = 3 * y` 與 `x % 3 = 1` 矛盾） | M8 自動化 |
| v0.93 ✅ | `omega` 把被不等式釘在單一值的變數變成等式再消去：`a = 2 * b → a % 2 = 0`、`a = 6 * b + 4 → a % 3 = 1` | M8 自動化 |
| v0.94 ✅ | Meta API 第一步：`run_tac f` 以 Lee 程式（`Meta.Goal → String`）產生 tactic；`fin_cases` 完全用 Lee 寫成（M6 驗收） | M6 擴充 |
| v0.95 ✅ | Meta API：`Meta.Expr.toTerm` 把項印回原始碼，Lee tactic 可以組出證明項（`Meta.conj`） | M6 擴充 |
| v0.96 ✅ | 以 Lee 改寫 `split`：`split_if h`（`Meta.splitIf`）在 `split.lee` 的證明上行為相同 | M6 擴充 |
| v0.97 ✅ | `split_if` 也處理 `if h : c`（`dite`，以 `dif_pos`／`dif_neg` 改寫）；`split.lee` 的四個證明都能用 Lee 版完成 | M6 擴充 |
| v0.98 ✅ | Meta API 的組合：統一與型別推導經由程式回傳的內建 tactic（`apply`、`have … ; run_tac k`），多目標用 `all_goals run_tac`；`Meta.applyHyps` | M6 擴充 |
| v0.99 ✅ | `run_tac` 的程式在 VM 上執行（`lee-elab` 依賴 `lee-vm`），程式含 local 或 VM 無法執行時才退回 whnf | M6 擴充 |
| v0.100 ✅ | 深層求值不再讓 `lee` 崩潰：`whnf` 巢狀超過 20000 層時回報錯誤；所有命令都在 1 GiB 堆疊的執行緒中執行 | 穩健性 |
| v0.101 ✅ | `lib/Std/Sat.lee`：RUP 證書檢查器以 Lee 寫成並證明正確（`Sat.unsat`），`decide` 求值；`bv_decide` 不再需要外部的 LRAT 求解器 | M8 自動化 |
| v0.102 ✅ | `sat_decide`：Rust 端的 CDCL 求解器（`lee-elab/src/sat.rs`）產生附提示的 RUP 證書，kernel 以 `Sat.checkH` 檢查；`check` 的堆疊預留降為 256 MiB | M8 自動化 |
| v0.103 ✅ | kernel 的 whnf 快取（不含自由變數的項，上限 50000 項）：`sat_decide` 快約 2.5 倍，PHP(6,5) 也能證明 | M8 自動化 |
| v0.104 ✅ | `bool_decide`：`Std.BitBlast` 的 Tseitin 編碼證明正確，布林恆等式交給 SAT 證書 | M8 自動化 |
| v0.105 ✅ | `bv_decide`：位元向量等式以 SAT sweeping 證明，32 位元加法器等於 `Bits.add`（M8 驗收前半） | M8 自動化 |
| v0.106 ✅ | `Std.SepRun`：分離邏輯證明的原地串列反轉在真實記憶體（C 的 `calloc`）上執行（M8 驗收後半） | M8 自動化 |
| v0.107 ✅ | `smt`：z3 作為 oracle，每次使用成為具名公理，列在信任報告中 | M8 自動化 |
| v0.108 ✅ | `Std.Raw`：裸指標的 primitive（VM 與原生 runtime），`Sep.rawMem` 讓分離邏輯證明的程式直接在機器記憶體上執行 | M9 系統程式 |
| v0.109 ✅ | `do` 記法：巢狀動作 `(← e)`（提到敘述之前，由內而外、由左而右），`match`／`if` 敘述之後可以接其他敘述（`match` 的 motive 不再讓結果型別的洞依賴 discriminant：elaborator 的 pruning） | 語言完整度 |
| v0.110 ✅ | `Std.Nn`：定點數的全連接層前向／反向傳播與梯度下降，2-4-1 ReLU 網路學會 XOR | M13 AI |
| v0.111 ✅ | `@[unsafe]` 的傳染與 `@[trusted]`，`lee report` 列出檔案信任的公理、unsafe／trusted 定義、primitive 與 C 函數 | M9 系統程式 |
| v0.112 ✅ | `Models.Plic`：多來源、優先權與門檻的 PLIC 模型，證明 claim 選出優先權最高（同優先權取編號最小）的可服務來源 | M10 平台模型 |
| v0.113 ✅ | Lean 匯入：Array、Fin、Option 整批匯入的回歸測試，`lee-lean` 的大堆疊與 `LEE_LEAN_TRACE`；找出 kernel 缺原生位元運算的問題 | M8 Lean 匯入 |
| v0.114 ✅ | IR 最佳化：instance 方法內聯、已知建構子的 `case`、高階遞迴函數對已知函數引數的特化；mapfold 快 30%、quicksort 快 21% | M9 效能 |
| v0.115 ✅ | 巨集的替代形式（可選部分、多種關鍵字組合）與參數優先順序 `x:term:N` | M6 |
| v0.116 ✅ | 巨集的重複參數 `xs:term,*` | M6 |
| v0.117 ✅ | kernel 原生計算位元運算 `Nat.land`／`lor`／`xor`／`shiftLeft`／`shiftRight` | M8 |
| v0.118 ✅ | `Nat.decEq` 經由 `Nat.beq`（kernel 原生計算），大數相等的 `decide` 一步完成（`tests/accept/decide_big.lee`） | M8 |
| v0.119 ✅ | `Std.TensorAD`：形狀型別的矩陣運算式的反向模式自動微分，以中央差分驗證，梯度下降擬合直線 | M13 |
| v0.120 ✅ | `.rtl` 文字格式 `Std.RtlText`：印出與解析，token 層的來回已證明 | M11 |
| v0.121 ✅ | Lee 寫的 UART／CLINT 驅動在 QEMU `virt` 裸機執行；`Raw` 的對齊存取是 `volatile` | M10 |
| v0.122 ✅ | QEMU 上的計時器中斷由 Lee 函數處理（機器模式 trap 入口、`@[export_c]` 的處理函數） | M10 |
| v0.123 ✅ | QEMU 上的使用者模式工作：C／組合語言的機制、Lee 的排程策略（`Sched.next_alive` 已證明） | M10 |
| v0.124 ✅ | 系統呼叫由 Lee 決定（`@[export_c]` 可回傳 `IO`）；`Os.Syscall` 的編碼與 C 的解碼一致已證明 | M10 |
| v0.125 ✅ | M12 起步：CPU 的加法、減法、無號比較對 ISA 已證明；elaborator：只是提到自己名字的定義不再編成遞迴、大偏移量的 Nat 運算不再逐步展開 | M12 |
| v0.126 ✅ | CPU 的有號比較對 ISA 已證明；kernel 對大偏移量的比較、除法、取餘不再逐步展開 | M12 |
| v0.127 ✅ | CPU 的 xor／or／and 對 ISA 已證明；`Std.NatBits`：`Nat` 位元運算逐位元的定理 | M12 |
| v0.128 ✅ | 指令改名為 `lee`（`leec` → `lee`），像 git／cargo 一樣的子指令：`lee new`／`lee init` 建立專案（`lee.toml`、`src/Main.lee`），不給檔案的 `lee run`／`check`／`build` 用專案的主程式；crate 可以發佈到 crates.io（版本寫在 `[workspace.dependencies]`，`lib/core` 移進 `lee-elab`，原處留 symlink） | 工具 |
| v0.129 ✅ | MT/T1 獨立安裝：`lib/`、`compiler/`、`runtime/` 移到 `crates/lee/dist/`（原處留 symlink），`build.rs` 把它們嵌入 `lee` 執行檔；不在 repo 裡時，第一次執行把它們展開到 `~/.lee/toolchains/版本-雜湊/`（`LEE_DATA_DIR` 可改），標準函式庫自動加入模組搜尋路徑，`lee build` 的 runtime 與後端也從那裡來；`lee env` 印出用到的路徑。`cargo install lee` 之後不需要 repo | 工具 |
| v0.130 ✅ | MT/T2 證明快取：定理的 kernel 項存在 `~/.lee/cache/proofs/`（key 是版本、名稱與原始碼的 SHA-256），再次檢查時只 elaborate 敘述、證明直接交給 kernel；敘述不同、kernel 拒絕或檔案損壞就重新 elaborate（快取不影響信任）。`lee clean [--cache]`、`lee env` 顯示快取位置、`LEE_CACHE_STATS=1`。修正：建構子短名稱是 `.core` 關鍵字（`RiscV.AmoOp.max`）時 `dump --core --all` 印出的檔案無法重新讀入。每個 crate 有 README（crates.io 頁面）。新的 v1.0 定義：工具鏈 → 標準函式庫 → 語法凍結 | 工具 |
| v0.131 ✅ | MT/T3 `lee test`：專案 `tests/` 中每個檔案在自己的行程中平行執行（預設最多 4 個，`-j N`），`-- expect:` 比對輸出並印出差異，`-- error:` 要求檢查失敗且錯誤訊息包含指定文字；`lee test NAME` 篩選；先確認主程式能通過檢查。專案模式下主程式所在目錄（`src/`）加入模組搜尋路徑，`tests/` 可以 import 專案的模組；`lee new` 附上 `tests/Basic.lee` | 工具 |
| v0.132 ✅ | MT/T4 相依套件：`lee.toml` 的 `[dependencies]`（`path`，或 `git` 加 `tag`／`rev`／`branch`），遞迴解析相依的相依；git 相依以 commit 為單位放在 `~/.lee/git/checkouts/`，commit 記在 `lee.lock`，`lee update` 才移動；`import NAME` 是套件的主程式、`import NAME.A.B` 是它的 `A/B.lee`（`LEE_PACKAGES`）。`lee add`／`remove`／`update`／`tree`；`lee new --lib` 建立函式庫（`src/Lib.lee`，沒有 `main`）。README 的連結改成絕對網址（crates.io 上相對連結會壞） | 工具 |
| v0.133 ✅ | MT/T5 錯誤訊息：第一行維持 `檔案:行:列: error: 訊息`（編輯器可點），接著印出原始碼那一行並用 `^^^` 標出位置，再印出其餘說明；終端機上有顏色（`NO_COLOR` 關閉）。名稱打錯時附上 `help: did you mean …?`：未知的識別字比對區域變數與全域名稱、`x.f`／`T.f` 比對該型別命名空間中的名稱（編輯距離，相鄰字母對調算一次） | 工具 |
| v0.134 ✅ | MT/T6 `lee fmt [--check]`：保守的格式化，不改縮排（Lee 依縮排解析）也不刪空白（對齊的欄位保留）：去掉行尾空白、連續空行留一行、檔尾一個換行、CRLF 改 LF，在 `:=`、`=>`、`←`、`→`、`↔`、`∧`、`∨` 兩側與 `,` 之後補上缺少的空白（字串、註解、語法宣告除外）。每個改動都要讓檔案解析出相同的宣告（不計位置），否則逐行退回；單獨無法解析的檔案只去掉行尾空白。`--check` 給 CI 用 | 工具 |
| v0.135 ✅ | MT/T7 `lee doc [--open] [-o DIR] [FILE]`：專案（或檔案）的 HTML 文件，寫到 `build/doc/`：每個模組一頁，列出宣告的種類（def、theorem、structure、field、class、instance…）、完整名稱、型別、`/-- -/` 註解（段落、`code`、粗體、程式碼區塊），歸納型別附建構子，`/-! -/` 是模組說明；首頁可即時搜尋所有名稱；深淺色主題。匯入的模組有錯時，錯誤顯示在該模組的位置並附上 `note: imported as … by …` | 工具 |
| v0.136 ✅ | MT/T8 編輯器：`lee lsp` 加上補全（`List.rev` → `List.reverse`，取代整個帶點的前綴、附型別；名稱的最後一段也能比對；關鍵字），原有診斷、hover（型別與證明目標）、跳到定義。VS Code 擴充套件 `editors/vscode/`：語法高亮（TextMate grammar）、括號與註解設定、啟動 `lee lsp`（`lee.path` 設定） | 工具 |
| v0.137 ✅ | MT/T9 安裝：GitHub Actions `release.yml`，推送 `vX.Y.Z` 標籤時為 macOS（arm64、x86_64）與 Linux（x86_64、arm64）建置 `lee`，打包成 `lee-vX.Y.Z-TARGET.tar.gz` 附在 release 上（標準函式庫與 runtime 都嵌在執行檔裡）；`install.sh`（`curl … \| sh`，裝到 `~/.lee/bin`，`LEE_VERSION`、`LEE_INSTALL_DIR`）；`lee self update [--check]` 下載最新 release、先執行確認再原子替換（cargo 安裝的請用 `cargo install lee`） | 工具 |
| v0.138 ✅ | MT/T10 套件登錄：`registry/index.toml` 是以 git 管理的索引（每個版本一筆 `[[package]]`：name、version、git、description；版本就是套件 repo 的 `vX.Y.Z` 標籤），`LEE_REGISTRY` 可換成別的檔案或 URL（URL 的副本快取在 `~/.lee/registry/`）。`lee search [QUERY]`；`lee add NAME [--version V]` 從索引加上 git 依賴（該版本的標籤）；`lee publish [--dry-run]` 檢查（`lee.toml` 有 X.Y.Z 版本與 description、沒有 path 依賴、git 工作區乾淨、`lee check` 與 `lee test` 通過、名稱屬於同一個 repo、版本沒發佈過）後打標籤並推到 origin，索引是本機檔案時直接加入，否則印出要以 PR 加入的項目。macOS 的 release 改由 `scripts/release-mac.sh` 在 Mac 上建置上傳（GitHub 的 macOS runner 不可用）；`lee self update` 以數字比較版本。**MT 工具鏈完成** | 工具 |
| v0.139 ✅ | MS 第一步，IO 的錯誤與檔案系統（`lib/core/IO.lee`，自動載入）：`IO.FS` 的 `readFile`、`writeFile`、`appendFile`、`removeFile`、`removeDir`、`removeAll`、`createDir`、`createDirAll`、`readDir`（排序）、`rename` 回傳 `Except IO.Error α`，`exists`／`isFile`／`isDir`；`IO.Error` 有 `kind`（`notFound`、`permissionDenied`、`alreadyExists`、`isDirectory`、`notDirectory`、`directoryNotEmpty`、`other`）、操作、路徑與系統的說明；`IO.ofExcept` 遇到錯誤時印到標準錯誤並以 1 結束；`IO.eprint`／`eprintln`、`IO.exit code`。`Path`：`join`、`parent`、`fileName`、`extension`、`stem`、`withExtension`、`components`、`isAbsolute`。原語在 VM（Rust）與 runtime（C）各一份，`tests/run/fs.lee` 比對兩者；裸機（RISC-V newlib）沒有檔案系統，原語回報錯誤。新語法：`do` 中的 `match ← e with`。另外補上 `String.endsWith`、`List.getLastD`、`Inhabited (Except ε α)` | 標準函式庫 |
| v0.140 ✅ | MS 集合型別：`Std.HashMap` 改用 Lean 4 的名稱（`get?`、`getD`、`get!`，取代 `find?`／`findD`），加上 `insertIfNew`、`alter`、`modify`、`keys`、`values`、`map`、`filter`、`for (k, v) in m`、`Repr`；`HashSet`（`union`、`inter`、`diff`）。`Std.TreeMap`：以 `Ord` 排序的 AVL 樹，`get?`、`insert`、`erase`、`alter`、`min?`／`max?`、`lowerBound?`（≤ k 的最大鍵）／`upperBound?`、依鍵遞增的 `toList`／`fold`／`for`；`TreeSet`。`Std.Deque`：兩端推入與取出，攤銷常數時間，定理 `toList_pushBack`、`toList_pushFront`。`tests/run/collections.lee` 在 VM 與原生比對，含一千個亂序插入的鍵（樹高在 AVL 界限內、刪除後仍有序）。核心補上 `Repr (α × β)`。Elaborator：沒有型別標註的 `let` 在值 elaborate 完後就把數字的型別定下來（預設 `Nat`，與 Lean 相同）；原本要等到宣告結束，一串這樣的 `let` 留下的 metavariable 對前面的區域變數層層抽象，檢查時間指數成長（`tests/accept/let_numeral_chain.lee`） | 標準函式庫 |
| v0.141 ✅ | MS 字串（核心，名稱與 Lean 相同）：`splitOn` 改成以字串分隔（原本是字元，與 Lean 不同；呼叫處一併更新），`replace`、`lines`（`\r\n` 亦可，結尾的換行不產生空行）、`words`、`isInfixOf`、`indexOf?`、`lastIndexOf?`、`takeWhile`、`dropWhile`、`takeRight`、`dropRight`、`front`、`back`、`capitalize`、`decapitalize`、`replicate`、`pushn`、`leftpad`、`rightpad`；`Nat.toDigits base n`、`Nat.digitChar`；`Std.Int` 的 `String.toInt?`／`toInt!`。`tests/run/text.lee` 在 VM 與原生比對 | 標準函式庫 |
| v0.142 ✅ | MS JSON：`Std.Json`（名稱仿 Lean 的 `Lean.Json`）。`Json`（null、bool、num、str、arr、obj）；數字精確（`JsonNumber`：`mantissa × 10^-exponent`，含小數與指數）；字串跳脫完整（`\uXXXX`、代理對、控制字元）；`Json.parse` 依 RFC 8259（拒絕前導零、尾隨輸入、未跳脫的控制字元），錯誤訊息是 `行:欄: 原因`；`compress`、`pretty`；`get?`、`getIdx?`、`getStr?`、`getNat?`、`getInt?`、`getBool?`、`getArr?`、`getObj?`、`setObjVal`；`ToJson`／`FromJson`（Bool、Nat、Int、String、List、Option）與 `getField`。`tests/run/stdjson.lee` 在 VM 與原生比對 | 標準函式庫 |
| v0.143 ✅ | MS 行程與時間（核心 `IO`，名稱仿 Lean）：`IO.getEnv`、`IO.currentDir`、`IO.monoNanosNow`／`monoMsNow`、`IO.unixNanos`、`IO.sleep`；`IO.Process.output`（`SpawnArgs`：`cmd`、`args`、`stdin`、`cwd`；`Output`：`exitCode`、`stdout`、`stderr`，訊號結束為 128 + n）與 `IO.Process.run`（結束碼非 0 為錯誤）。VM 以另一條執行緒寫入標準輸入，C runtime 以 `fork`／`execvp` 加 `poll` 同時讀寫，大量輸入輸出不會卡住；裸機 RISC-V 為失敗的空實作。`tests/run/process.lee` 在 VM 與原生比對。語法規格書的寫法不限 EBNF。另加 **`Float`**（核心 `lib/core/Float.lee`）：IEEE-754 double，以 `toBits : Nat` 表示，運算是原語（`Float.un`、`Float.bin` 依編號分派，`Float.ofSciPos`／`ofSciNeg` 以 `strtod` 正確捨入，`Float.toSci` 給最短往返的位數；NaN 統一為同一組位元，VM 與原生輸出相同）；`+ - * / ^`、`sqrt`、`exp`、`log`、三角與雙曲函數、`floor`、`ceil`、`round`、`trunc`、`min`、`max`、`mod`、`isNaN`、`isInf`、比較（`<` 可 `decide`）、`toNat`、`Nat.toFloat`、`Float.pi`；`toString` 是最短往返的十進位（`0.1`、`2.0`、`1e21`），在 Lee 中組字串。**小數字面值**：`2.5`、`1e-3`、`6.02e23` 是 `OfScientific.ofScientific m neg e`（與 Lean 相同），`p.1.2` 仍是投影；沒有其他型別時小數預設為 `Float`，且先於整數預設為 `Nat`（`1.5 + 1` 是 `Float`）。`tests/run/floats.lee`。原生程式連結 `-lm`。Float 目前裝箱（位元是 Nat，大於 2⁶² 時是大數），unboxing 在 v1.1 | 標準函式庫 |
| v0.144 ✅ | MS 核心型別：多元組印成 `(1, 2, 3)`（與 Lean 的 `ReprTuple` 相同，`ToStringTuple`／`ReprTuple` 收集右巢狀的各部分；最後一個位置的 pair 與多元組是同一個值，所以 `(1, (2, 3))` 也印成 `(1, 2, 3)`）。`List`：`zipWith`、`unzip`、`takeWhile`、`dropWhile`、`span`、`splitAt`、`groupBy`、`maximum?`、`minimum?`、`iota`、`rotateLeft`／`Right`、`count`、`countP`、`insert`、`erase`、`getLast!`、`dropLast`、`isPrefixOf`、`isSuffixOf`、`flatten`、`flatMap`、`set`、`findIdx?`、`indexOf?`、`and`、`or`、`mapIdx`、`mergeSort`、`mapM`、`forM`、`foldlM`、`filterM`；`Option`：`filter`、`toList`、`orElse`、`all`、`any`、`join`；`Array`：`back!`、`foldr`、`extract`、`zip`、`zipWith`、`mapIdx`、`findIdx?`、`find?`、`swap`、`qsort`。語法：`#[a, b]` 陣列字面值（`List.toArray [a, b]`，與 Lean 相同）。`tests/run/coreapi.lee` | 標準函式庫 |
| v0.145 ✅ | leeda 的需求與語法修正：`match` 一個前面 `let` 用到的值時，該 `let` 在各分支以建構子代入重新定義（原本報 `the let-bound x depends on the matched value`）；`requires` 可以不搭配 `ensures`；`where` 輔助函式回呼非 `partial` 的外層時，錯誤訊息提示改用 `partial def`；`IO.Process.SpawnArgs` 加上 `env`（`(k, some v)` 設定、`(k, none)` 移除，與 Lean 相同）與 `timeoutMs`（逾時以 SIGKILL 結束整個行程群組，結束碼 137），`IO.Process.exec` 讓子行程的輸出直接到終端並傳回結束碼。語法：`return if …`、`return match …`、`(← a, ← b)`。`lee doc` 也把檔案開頭的 `--` 註解當模組說明、宣告上方的 `--` 註解當宣告說明（標準函式庫多用 `--`）。`tests/run/match_let.lee`、`tests/run/process.lee`、`tests/reject/where_calls_back.lee`、`tests/accept/requires_only.lee` | 標準函式庫 |
| v0.146 ✅ | 語法凍結前的修正與規格：`doc/syntax.md`（詞法、縮排規則、文法、優先序表、與 Lean 的差異；45 個範例由 `syntax_doc` 測試逐一檢查）；`tests/compat/`（`compat` 測試）。語法：`!` 的優先序 40、`do` 多行 `else if`、`Type u₁`／`Type (u+1)`／`Type _`、`deriving` 在第 1 欄、`fun x : T`、`0o`、`\xHH`／`\u{…}`／`\{`、`>>=`、`let rec` 的明確錯誤。函式庫：`Char`／`String` 的順序、`#eval` 用 `Repr`、`List.mergeSort` 與 `Array.qsort` 改為真正的合併排序（原本是插入排序）、`IO.FS.removeAll` 不再跟隨符號連結刪除目標內容（`IO.FS.isSymlink`）、`Json.parse` 拒絕過大的指數、`repr` 跳脫控制字元、`"".lines` 是 `[]`；核心與常用 `Std` 模組的 API 說明。`tests/run/syntax_v1.lee`、`tests/run/orders.lee`、`tests/reject/let_rec.lee` 等 | 語法凍結 |
| v1.0 ✅ | **v1.0.0**：MT 工具鏈、MS 標準函式庫、MF 語法凍結都完成。語法以 [syntax.md](syntax.md) 為準，`tests/compat/` 的 71 個檔案（含語法文件的 45 個範例）從此凍結：v1.x 只增加，不破壞。之後依 [roadmap1.x.md](roadmap1.x.md) 進行 | v1.0 |
| v1.1.0 ✅ | 效能第一步（[roadmap1.x.md](roadmap1.x.md) v1.1）：8 位元組物件標頭、`-flto`、單一欄位型別 unboxed（`Char` 不再配置）、建構子就地拆開、單方法類別的 instance 換成方法、十進位字面值快速路徑。bintree 0.24→0.15 秒、json 0.28→0.14、floats 3.1→0.96（`bench/README.md`） | v1.1.0 |
| v1.1.1 ✅ | 效能：建構子不存證明與型別欄位（`Decidable` 是標籤）、IR 的 case of case 與 `let` 外提、Float 位元的快速配置、`bench/` 進 CI。quicksort 0.34→0.24 秒、floats 0.96→0.27。試過 TRMC（未採用：mapfold 變慢一倍，見 roadmap1.x.md） | v1.1.1 |
| v1.2.0 ✅ | 證明工具第一步（[roadmap1.x.md](roadmap1.x.md) v1.2）：使用者的語法類別（`declare_syntax_cat`、`syntax` 含優先序、`macro_rules`）；`lee cache stats`／`prune`；`omega` 以 Pugh 的例子測試整數推理 | v1.2.0 |
| v1.3.0 ✅ | 數學（[roadmap1.x.md](roadmap1.x.md) v1.3）：minimath 的 algebra、geometry、logic、calculus、measure 移植到 `examples/math/`（kernel 全部接受，每個資料夾有中文移植說明）；`ring` 支援 `Int` 與 `CommRing`、`linarith` 在 `Rat` 上（拆 `∧`、看穿 `let`、`t / k`）、`rintro`、`scoped instance`、Lean 式 `subst`、`rw [f]` 用等式引理、`simp` 的 dsimp 與 `if` 化簡、`split` 沿用 `if` 的實例；新增 `Std.Rat`、`Std.CommRing`、`Std.Gcd` | v1.3.0 |
| v1.4.0 ✅ | 標準函式庫（[roadmap1.x.md](roadmap1.x.md) v1.4）：文字（`Std.Regex`、`Std.Format`、`Std.Csv`、`Std.Url`、`Std.Toml`）、編碼（`Std.Hex`、`Std.Base64`、`Std.Utf8`）、壓縮與封存（`Std.Deflate`、`Std.Gzip`、`Std.Zip`、`Std.Tar`，與 gzip／unzip／tar 互通）、雜湊與亂數、資料結構（`Std.PriorityQueue`、`Std.BitSet`、`Std.Search`）、數學（`Std.BigInt`、`Std.Complex`、`Std.Matrix`）、系統（`Std.Time`、`Std.Args`、`Std.Log`、`Std.Test`）、並行（`Std.Thread` 協作式執行緒與 `IO.Ref`）、網路（`Std.Net` 的 TCP／UDP／DNS，`Std.Http` 伺服器與用戶端）；`Int` 的 `/`、`%`（Euclid）；`s!` 插值中可以寫字串字面值；`opaque f : T := v`；soundness S1：`partial def`、`opaque` 在 kernel 裡永不展開（`.core` 的 `opaque`） | v1.4.0 |
| v1.4.1 ✅ | 原生程式的 `IO` 迴圈只用固定的堆疊（leeos lee-requests #16：裸機上每圈約 300 位元組，閒置的 shell 幾萬次 trap 後壓過程式碼）：IR 最佳化加上傳遞 world（回傳 `IO` 的函式多一個 world 參數，`Monad IO` 實例與 `IO.bind` 內聯，`for` 迴圈對 `IO` 特化），C 後端把尾端自我呼叫編成 `goto`、尾呼叫前先做 `lee_dec`；`tests/virt/io_loop.lee` 在 QEMU 上跑四種迴圈各兩百萬圈。`s!"{← e}"` | v1.4.1 |
| v1.4.2 ✅ | leeos lee-requests #16 的後半：`←` 之後接以可判定命題為條件的 `else if` 鏈（或 `else do if`）時，續接函式是個大的 `fun`，超過單次使用內聯的大小上限，於是 `if` 裡的遞迴呼叫沒有轉成傳遞 world，每圈仍吃約 576 位元組堆疊。現在只要那個 `fun` 在任何 `fun` 之外被直接呼叫一次，就不論大小都內聯；`tests/virt/io_loop.lee` 加上這兩種形狀。v1.5 的部分 tactic：`positivity`（`Rat`）、`ac_rfl`、`norm_num`、`simp_all`；`Rat.mul_self_nonneg` 等引理 | v1.4.2 |
| v1.4.3 ✅ | v1.5 的證明工具（續）：`linarith` 支援 `Int`（`Int.lin_*`，嚴格不等式依整數取整）與 `Nat`（交給 `omega`）；`nlinarith`（事實兩兩相乘）；`grind [f, …]`（展開定義、拆 `if` 與 `∧`/`↔`、以各決策程序收尾），`EpsilonDelta.lee` 四處 `-- Lean: grind` 改用 `grind`。`Zip.writeAligned 64`（leeai lee-requests #10：資料對齊 64 位元組，`torch.load (mmap=True)` 需要） | v1.4.3 |
| v1.4.4 ✅ | `conv => …`（`lhs`、`rhs`、`arg i`、`enter [i, …]`），`Bridge.lee` 的 `-- Lean: conv` 改用它；`rw` 不再改寫洞的脈絡參數（否則 `conv` 的新右邊被改寫兩次，kernel 擋下）；`split` 後 `next h => …` 已可用。`IO.FS.readBinFileRange path off len`（leeai lee-requests #11：只讀檔案的一段，VM 與原生） | v1.4.4 |
| v1.4.5 ✅ | `Std.Utf8` 的往返定理 `Utf8.decode_encode`（v1.5 往返定理的第一個）；解碼器改為 `decodeOne` 加上燃料（結果不變）。`simp` 先對目標做 zeta（代入 `let`）與 iota（化簡作用在建構子上的 `match`），與 Lean 相同 | v1.4.5 |
| v1.4.6 ✅ | `Csv.parse_render` 與 `Url.decode_encode` 往返定理（parser 與百分比解碼改為逐字元的狀態機，結果不變）。`simp [f]` / `rw [f]` 用別的命名空間的定義的等式時，名稱在定義所在的命名空間解析；`simp` 結束時也化簡作用在建構子上的 `casesOn` | v1.4.6 |
| v1.4.7 ✅ | `field_simp`（`field_simp; ring` 證明含 `⁻¹` 的等式）；`linarith` 用 `≠` 假設（拆成兩種情形）；`grind` 最後試 `nlinarith`；`simp` 自己判定 `n < n`、`n ≤ n`、`n < n + 1`。範例中的 `-- Lean:` 手寫替代全部拿掉。`Std.Tensor`、`Std.TensorAD`、`Std.Nn` 改由 leeai 維護，Lee 的版本凍結 | v1.4.7 |
| v1.4.8 ✅ | `field_simp` 處理 `/`，自己推出 `a * b ≠ 0`、`2 ≠ 0` 等；`positivity` 支援 `Nat`（乘積、`^`）、`Int`、`Rat` 的 `/` 與 `⁻¹`；`conv` 的 `ext x`、`pattern p`、`conv in p => …`，`conv` 外的 `ext x` 是 `funext x` | v1.4.8 |
| v1.4.9 ✅ | `simp [f]`／`rw [f]` 的定義等式：重疊樣式的分支依前面分支的建構子拆開（像 Lean），帶宇宙參數的 def（核心的 `List.any`、`List.foldr` 等）也能用；`rw` 的等式可以包在 `let` 裡 | v1.4.9 |
| v1.4.10 ✅ | elaborator：`let x := …; match x with …` 在結果型別未知時不再失敗（「postponed argument」、step limit） | v1.4.10 |
| v1.4.11 ✅ | `Std.MetaRing`：`ring`（`Nat`）的前端用 Lee 寫（`run_tac Meta.ringNat`），與 Rust 的 `ring` 結果相同；v1.5 的兩項驗收都達成 | v1.4.11 |
| v1.4.12 ✅ | leeai 的請求：`do` 裡的 `if c then throw e`（`throw` 敘述的型別是 `Unit`）、`IO.throw`/`IO.userError`；`do` 裡的區域函數 `let f (x : T) : R := e`；`intercalate`/`String.join` 改為線性時間；README 分成英文 `README.md` 與繁體中文 `README.tw.md` | v1.4.12 |
| v1.4.13 ✅ | `Std.WebSocket`（`ws://`、`wss://`，用戶端與伺服器）；TLS 用 rustls（`Net.connectTls`、`listenTls`，`Http` 支援 `https://`、`serveTls`；`lee run` 限定）；`IO.netPoll`、`Thread.runServer`、`Http.serveConcurrent`；`localhost` 連線依序嘗試每個位址；`rw` 不改寫證明參數，motive 逐一檢查參數型別 | v1.4.13 |
| v1.4.14 ✅ | leegui 的請求：`lee_platform_main` 掛鉤（FFI 函式庫取得行程的主執行緒，`run_lee` 在別的執行緒跑 Lee 的 `main`；原生與 `lee run` 相同）；`lee.toml` 的 `[ffi]`（`build`、`run`，依賴的套件一併帶上）；`lee test --ffi` | v1.4.14 |
| v1.4.15 ✅ | kernel 的 whnf 快取也收含自由變數的項（`omega` 對乘以常數的目標由指數時間變成線性）；`rw [if_pos (by omega)]`；`omega` 拆 `¬(a ∧ b)` 假設 | v1.4.15 |
| v1.4.16 ✅ | leemath 的請求：`Std.OrderedField`（`LinOrdRing`、`OrderedField`），`linarith`／`nlinarith`／`positivity` 用於任何有序環；`ring` 把非定義等同的數字當原子；`omega` 計算封閉的數字項 | v1.4.16 |
| v1.4.17 ✅ | leemath 的請求：`Std.Nat`／`Function`／`Fin`／`Dvd`／`Perm`；instance 欄位可用 `by decide` 或定理；`linarith` 證 `Int` 上的 `=` 並讀 `Int.le`，`=` 假設用於一般有序體；`ring` 用 `((k : Int) : F) = 0` 之類的定理改寫數字，經別的 instance 的目標也很快；`nlinarith` 加入平方非負；`omega` 用 `a ≤ b` 與 `b + 1 ≤ a + 1` 這類等式做整數消去；`obtain … : T := e`；elaborator 的 whnf 快取 | v1.4.17 |
| v2.0.0 ✅ | **破壞相容的第一版，主題是數學證明**。`rw` 收尾的 `rfl` 只在 reducible 透明度下比較（不展開定義、不計算數字），與 Lean 相同（leemath #10）：v1.x 的證明若靠 `rw` 順便算完，要補 `; rfl`（`LEE_FIXRW=檔案 lee check …` 列出位置，`scripts/fixrw.py` 自動補上）；`apply e ?_` 的 `?_` 成為目標（#23）；`linarith` 在目標為 `False` 時依序試各假設的型別、事實太多時改用最近的幾個（#20）；移除 `Std.Tensor`、`Std.TensorAD`、`Std.Nn`（改用 leeai） | v2.0 |
| v2.1.0 ✅ | leemath 的請求：`variable` 的規則改成與 Lean 相同（定理只取敘述用到的變數 #32；instance binder 要它的變數都取到才加 #24；`inductive`／`structure` 也取 `variable` #31）；`rcases` 巢狀分支的暫時假設不再撞名（#25、#26）；模式比對定義的型別保留參數名稱，可用具名引數（#21）；`omega` 把 `¬(a ∨ b)` 讀成 `¬a`、`¬b`，證巢狀 `∨` 目標（#27）；`try`／`first`／`repeat` 失敗時撤回待解的 instance（#29）；`scripts/fixrw.py` 依實際路徑去重、`--both` 插入 `<;> rfl`（1.x 與 2.x 都能檢查） | v2.1 |
| v2.2.0 ✅ | 修正 leemath 回報的 kernel 拒絕：結構遞迴中，`have` 裡對固定參數做 `cases`、同一分支又有遞迴呼叫時，match 的 motive 在抽象被一般化的區域變數之後才代入遞迴的 `motive`（一個值用到固定參數的 let），留下指向外層變數的項；改成先代入再抽象。`LEE_DEBUG` 下 kernel 拒絕時印出完整的項 | v2.2 |
| v2.3.0 ✅ | leemath 的請求：`Std.Nat` 加 `Nat.sqrt`（`sqrt_le'`、`lt_succ_sqrt'`）、`mul_le_mul`、`pow_le_pow_right`、`div_eq_of_lt_le`、`lt_two_pow_self`、`min_eq_left`／`min_eq_right`（#28）；`omega` 對只剩幾個可能值的餘數 `x % k` 逐一拆開，再做等式消去，證 `p - 1 = 2m, m % 2 = 0 ⊢ p % 4 = 1` 這類（#18） | v2.3 |
| v2.4.0 ✅ | leemath 的請求：constructor 把型別的 instance 參數當 instance 參數（`[C α]`，不再是 `{_inst : C α}`），`P.mk [] l` 會搜尋 instance，`rw … at h` 不再卡在沒解的洞（#30）；判斷 `variable` 是否用到時，`∀`、`fun`、`∃`、`→` 的同名綁定會遮蔽它（#33） | v2.4 |
| v2.5.0 ✅ | notebook（rubook 用 Lee 當 cell 語言）：`lee run --eval-from LINE FILE` 只執行第 LINE 行以後的 `#eval`（與 `main`），前面的宣告照常檢查、可以使用；`lee run --eval-last FILE` 只執行最後一個 `#eval`。語法：`obtain ⟨a, -, b⟩`（`-` 丟掉該部分，#12）；`induction … with \| @step x y z …` 的名稱也涵蓋隱式欄位（#11） | v2.5 |
| v2.6.0 ✅ | leemath 的請求：structure instance 一行一個欄位時不必加逗號，`}` 可在任何欄（#13）；`instance : DecidableEq T` 這類型別是 `abbrev`、展開後才是 class 的 instance 可以登記與搜尋（#14），prelude `export Decidable (isTrue isFalse)`；elaborator 的 structure eta：`(e.1, e.2) = e := rfl`（#15）；`decide` 能跑過 `∀ i : Fin n, p i` 與 `∀ x, x < n → p x`（`Fin.decForall`、`Nat.decBallLT`，#17） | v2.6 |
| v2.7.0 ✅ | leemath #34：`linarith` 在任何 ordered field 上（carrier 有 `OrderedField` instance）把 `t / k`（`k` 化簡為正的常數，如 `1 + 1`）補上 `t / k * k = t`（`OrderedField.lin_div_mul`，`0 < k` 由 `linarith` 自己證），中點、`ε/2` 都能推；carrier 自己的 `One.one`／`Zero.zero` 讀成 1／0（定義上相等時直接讀，否則用 `intCast_one` 這類轉型定理補等式）。rubook：`lee run --eval-from LINE` 只在 `main` 定義於第 LINE 行以後時執行 `main`（`--eval-last` 同理） | v2.7 |
| v2.8.0 ✅ | leemath 的請求：instance 欄位直接給帶隱式與 instance 參數的定理（父欄位還是洞時，失敗那次留下的 instance 待解項目一併撤回，#35）；`unfold f at h₁ h₂ ⊢`（#37）；`rw` 把繼承來的欄位存取（`D.inv`）看成父類別的（`C.inv`，#38）；`Or.resolve_left/right`、`List.cons_ne_nil`、`List.length_nil/cons`、`foldr_nil/cons`、`foldl_nil/cons`（#39、#41）；`lee check --all-errors` 遇錯繼續、列出每個失敗的宣告（#40） | v2.8 |
| v2.9.0 ✅ | leemath 的請求：rollback 撤回的 metavariable 上掛的 instance 問題一律丟掉（#47：2.6/2.7 起，作用域裡有除法事實時，函式參數裡的 `by linarith` 會失敗）；`linarith` 的 atom 在綁定變數改名、繼承的欄位存取、instance 參數 defeq、β 之下視為相同（#42、#43）；`ring` 和 `rw` 看穿 β-redex（#44）；`Nat.Coprime` 與 gcd／整除引理、`List.Pairwise`、`Classical.axiomOfChoice`（#45、#49）；`attribute [instance] f`／`attribute [simp] f`；只透過 `open` 在多個命名空間找到的名稱，依型別挑出唯一能 elaborate 的那個（同 Lean）；不只一個能用時報 ambiguous（繼承的欄位存取不算；都不能用時照舊取最後打開的） | v2.9 |
| v2.10.0 ✅ | leemath 的請求：`rw` 的規則左邊有 `fun x => g (f x)` 時，以一階近似解出延後的 `?g (?f x) =?= g (f x)`，只出現在其他參數型別裡的參數（`β`）由已配對值的型別推出（#50）；`rw [if_pos h]` 配對 `ite`／`dite`／`decide` 時，規則的 `Decidable` instance 可由目標的填上（`open Classical` 下的 `propDecidable`，#51）；`--all-errors` 下用到先前失敗的宣告時，直接說它沒通過檢查（#52） | v2.10 |
| v2.11.0 ✅ | `main` 可以是 `List String → IO Unit` 或 `→ IO UInt32`（和 Lean 一樣）：`lee run` 和 `lee build` 的程式都會傳入命令列參數，`UInt32` 結果是結束碼；其他型別的 `main` 會報錯（原本什麼都不做、結束碼 0）。leemath 的請求：`trace_state` 印出目前的目標（#53）；Std 新增 `List.filter_nil/cons`、`filter_cons_of_pos/neg`、`mem_filter`、`List.pmap`、`List.attach`、`mem_pmap_of_mem`、`mem_attach`、`attach_eq`（#53），`Int.gcd`、`Int.gcd_eq_natAbs`、`Int.gcd_comm`（#45）；`generalize h : e = x at h' ⊢` 早已支援，寫進文件 | v2.11 |
| v2.12.0 ✅ | roadmap1.x 的函式庫項目：`{x // p}`、`{x : T // p}` 寫法（`Subtype`）。新模組 `Std.ListLemmas`：`List.Subset`、`Sublist`（`refl/subset/length_le`…）、`mem_range`、`length_range`、`mem_flatMap`、`sum_cons/sum_append`、`Decidable (a ∈ l)`（`DecidableEq` 時），以及從 `Std.List` 移過來的 v2.11 `filter`/`pmap`/`attach` 引理；新模組 `Std.Classes`：`LawfulBEq`（含 `Nat` 實例）、`NeZero`；`Std.Nat` 加 `Nat.log2`（結構遞迴，`decide` 可算）；`Std.Perm` 加 `Perm.subset`、`perm_cons`。新名稱放在要明確匯入的模組，因為 `Std.List` 幾乎人人匯入，加名稱會和下游自己的定義撞名（leemath 的 `List.Subset`、`NeZero`…）。字面值參數和預期型別衝突時，報出兩邊的值，不再是「internal: postponed argument」 | v2.12 |
| v2.13.0 ✅ | leedb 的請求：`@[extern_c]` 的參數與結果可以是 `Array UInt8`（參數在 C 端是 `const uint8_t *` 加 `uint64_t` 長度；結果是 `malloc` 的緩衝區，長度由最後一個 `uint64_t *` 參數寫回，Lee 複製後 `free`；VM 與原生執行檔都支援）（#1）；`[ffi] run` 裡以 `-` 開頭的項目（`-lsqlite3`、`-L…`、`-framework X`、`-D…`）傳給編譯 `.c` 的 `cc`（#2）；`«…»` 名稱可以是關鍵字（`def «open»`、`Sqlite.«open»`）（#3）；`[ffi] optional = true`：不存在的檔案略過，只用套件一部分的程式不必先建置全部（#4） | v2.13 |
| v2.14.0 ✅ | `omega` 支援 `Int`：每個事實改寫成原子正負部分（`Int.posPart`、`Int.negPart`）上的 `Nat` 事實（`Int.omega_le` 等），`=` 目標拆成兩個 `≤`；branch and bound 卡住時依「哪一部分為零」分割（`Int.omega_sign`，至多 4 個原子），Pugh 的例子在無界整數上也能證明；收緊（tightening）：係數最大公因數 `g ≥ 2` 的事實除以 `g` 並把常數取整（`Omega.tighten`，在 `Std.Gcd`）；`Char` 與 `UInt8`…`UInt64` 有 `DecidableEq`（leecs #1），`α × β`、`Option α`、`Sum α β` 也有（leecs #3）；`List α` 的在可選模組 `Std.DecEq`（放進核心會和以古典方式判定相等的函式庫衝突，leecs #2）；`|>.where` 這類以關鍵字為名的點記法（leedb #5）；`lee run FILE -- a b` 不再把 `--` 傳給程式（leedb #6）；發布腳本在本機安裝 `lee` 並清理舊的建置目錄 | v2.14 |
| v2.15.0 ✅ | `@[export_c]` 的 `String` 參數與結果（`const char *` 進、`malloc` 的 `char *` 出）；`@[extern_c]` 的參數可以是數字到數字的函數（閉包），C 用 `lee_callback` 呼叫，原生與 `lee run` 都支援（`lee run` 經過一個轉回 VM 的 shim 函式庫）；roadmap1.x 的相容性總檢與「留給 v2.0」整理勾選（leegui #4） | v2.15 |
| v2.16.0 ✅ | FFI 的結構參數：欄位都是數字的結構當 `@[extern_c]` 參數，C 拿到依 C 配置（對齊、補白）排好的副本指標；原生與 `lee run` 都支援 | v2.16 |
| v2.17.0 ✅ | 文件：語言教學 `doc/tutorial.md` 與證明教學 `doc/proofs.md`，程式碼區塊由測試逐一檢查；README 連到兩份教學 | v2.17 |
| v2.18.0 ✅ | Freestanding RISC-V：`--target riscv64-virt` 不連結 newlib，改用 Lee 自己的小 C 函式庫（`runtime/virt/libc.c`）；浮點輸出與數學函數和主機一致 | v2.18 |
| v2.19.0 ✅ | effect 追蹤：`Ptr` effect（傳 `Ptr` 給 C 的定義，`lee report` 列出）與 `@[safe]`（不能用到 `Ptr` effect 或 unsafe，要經過 `@[trusted]`）；freestanding 的 stdin 經過可替換的 `_read`（leeos #17） | v2.19 |
| v2.20.0 ✅ | `@[extern_c]` 的 C 宣告用精確的型別（`uint32_t`、`bool`、`void`、`void *`…，不再一律 `uint64_t`；VM 也依寬度截斷結果）；`trace_state` 在證明快取命中時也印出目標 | v2.20 |
| v2.21.0 ✅ | 速度：共同子運算式、閉合項變常數（bintree 與 Lean 相同）、有型別的 Float（floats 0.26 → 0.06 秒）；`bench/lean` 與 Lean 4 比較 | v2.21 |
| v2.22.0 ✅ | 檢查速度：遞迴定理進證明快取、定理不產生執行期本體、核心表格用 Fx 雜湊（`lib/Std/Int.lee` 快取熱時 5.5 → 1.9 秒） | v2.22 |
| v2.23.0 ✅ | 原生串列與樹：配置器快速路徑內聯、建構子格子重用（mapfold 0.26 → 0.18 秒、quicksort 0.22 → 0.15 秒） | v2.23 |
| v2.24.0 ✅ | 原生碼：單一建構子的 `case` 不產生 switch、小 `Nat` 的 `match` 內聯、`Nat.toFloat`／`Nat.repr` 更快；與 Lean 的差距在 10–20%（floats 除外） | v2.24 |
| v2.25.0 ✅ | 檢查與 VM 速度：`lee` 自己的小區塊配置器（啟動 0.22 → 0.14 秒、`Int.lee` 1.8 → 1.0 秒、`bv_decide` 14.4 → 5.3 秒、VM 4.6 → 1.2 秒） | v2.25 |
| v2.26.0 ✅ | 原生碼：回傳 Float 的函數有 `double` 版本，呼叫之間不 box（floats 0.04 秒，Lean 0.03–0.04）；測試：yosys 跳過超過 1 MB 的模組、`hw` 單獨跑 | v2.26 |
| v2.27.0 ✅ | 電路：`Circuit.verilog` 共用子電路（每個節點一條 `wire`），CPU 的 Verilog 14 MB → 0.35 MB、yosys 3 GB → 164 MB | v2.27 |
| v2.28.0 ✅ | `FloatArray`（不裝箱的 double 陣列，FFI 可收發）；陣列唯讀操作借用參數、小常數內嵌；`bench/matmul`：Lee 0.25 秒、Lean 0.22 | v2.28 |
| v2.29.0 ✅ | `@[csimp]`；建構子重用的 C 內嵌（mapfold 約快 5–8%） | v2.29 |
| v2.30.0 ✅ | 執行期：新的小物件從大塊依序配置；json 0.07（Lean 0.09）、quicksort 0.13（=）、matmul 0.22（=）、mapfold 0.15（Lean 0.12） | v2.30 |
| v2.31.0 ✅ | `@[extern_c]`：純量 `Float`、`Array Nat`／`Array UInt64`（leeai #2） | v2.31 |
| v2.32.0 ✅ | 執行期：按頁的空閒串列；尾遞迴 `List.map`／`filter`（`@[csimp]`）；mapfold 0.12–0.13（Lean 0.13） | v2.32 |
| v2.33.0 ✅ | `lee build` 快取預先編譯的執行期（每次建置省 0.22 秒；建置 0.3–0.6 秒，與 Lean 相當） | v2.33 |
| v2.34.0 ✅ | `lee run -O`（原生編譯後執行：mapfold 0.77 秒，VM 11.5、`lean --run` 4.2）；安裝時預先建好原生後端 | v2.34 |
| v2.35.0 ✅ | VM 快 20–28%（呼叫不建引數向量、原始運算不建框架、`match` 直接搬欄位、迴圈的框架狀態放在區域變數） | v2.35 |
| v2.36.0 ✅ | VM 執行 `main` 時用原生後端同一個 IR 最佳化：快 2–14 倍，接近 `lean --run` | v2.36 |
| v2.37.0 ✅ | `#eval` 也經過 IR 最佳化（leeai tensor 測試 9.0 → 4.7 秒） | v2.37 |
| v2.38.0 ✅ | 最佳化器去掉特化函數中一律傳 erased 的參數；VM 對 `Nat` 的 `match` 不配置 | v2.38 |
| v2.39.0 ✅ | 信任的快取（使用者決定）：依情境為 key 的定義與定理條目不再展開、kernel 不再檢查；匯入 Leeai 4.5 → 0.93 秒 | v2.39 |
| v2.40.0 ✅ | 快取條目改成共用子項的二進位形式（小 10–20 倍）；匯入 Leeai 0.93 → 0.64 秒；`LEE_RECHECK=1` 回到 v2.39 以前的保證 | v2.40 |
| v2.41.0 ✅ | `partial def`／`opaque` 也進快取；命中只開一次檔；`Meta` 不再每次建整個環境的高度表（`Environment::position`）；匯入 Leeai 0.64 → 0.37 秒 | v2.41 |
| v2.42.0 ✅ | 冷展開：instance 搜尋結果快取（無洞的目標；區域變數抽象化）、elaborator 與 kernel 的展開記住實例化後的值；冷檢查 Leeai 匯入 8.2 → 5.4 秒 | v2.42 |
| v2.43.0 ✅ | elaborator 的 `is_def_eq` 對無洞的項記住答案（`unfold_all` 時不記）；kernel 記住判定相等的項對；冷檢查 Leeai 匯入 5.4 → 4.4 秒 | v2.43 |
| v2.44.0 ✅ | `do`：`while`、`repeat`、`for x in ← e`、`let some x ← e \| alt`、行尾 `else` 接續區塊；`IO.exit : IO α`；`Std.DecEq` 加 `DecidableEq String`（姊妹專案需求） | v2.44 |
| v2.45.0 ✅ | 相互遞迴：`where` 輔助函式呼叫外層函式、`mutual` 裡的一般 `def`（以內嵌 arms 化為結構遞迴）；roadmap 過時項目更新（前導快照由信任快取涵蓋，啟動 0.05 秒） | v2.45 |
| v2.46.0 ✅ | elaborator：let 區域變數 zeta 時先代入值，消除 `do` 區塊 let 個數的指數成長（leeai #5：26 → 0.24 秒）；修正 v2.44–v2.45 冷檢查 leeai 時卡住 | v2.46 |
| v2.47.0 ✅ | 修正 v2.44–v2.46 的退步：拿掉 unifier 的洞修剪（leeai `rstat_tests` 冷檢查用完步數；leeos #4 重新打開）；`instantiate` 記住共用子項 | v2.47 |
| v2.48.0 ✅ | leeos #4 重做：`Id.run` 的 `for` 裡 `return none`；unifier 只對 `Type` 的洞修剪 context；`protected` 實作（以前只解析不生效），`Std.HdlSpec` 的 `mul_two_pow` 改為 protected（leeda 同時 open `Hdl`、`Bits` 時名稱不再模糊） | v2.48 |
| v2.49.0 ✅ | `Std.Raw` 的 16／32 位元存取（`load16`、`store16`、`load32`、`store32`，對齊時是單一 volatile 存取；leeos #9）；裸機 runtime 的 `-DLEE_STDIO_FILES`：檔案內容的讀寫經 stdio（leeos #13） | v2.49 |
| v2.50.0 ✅ | `--target riscv64-virt` 的 libc：`fopen`／`fread`／`fwrite`／`fseek`／`fclose` 經作業系統的 `_open`、`_read`、`_write`、`_lseek`、`_close`（weak；`_write` 在 sys.c），配合 `-DLEE_STDIO_FILES` 讓 `IO.FS` 在 leeos 這類系統上讀寫檔（leeos #13 第二步；`tests/virt/stdio_files` 在 QEMU 上測） | v2.50 |
| v2.51.0 ✅ | VM：呼叫全域函數不再先把 closure 推上堆疊（`CallG`／`TailCallG`：元數相符時直接進入或執行 primitive）；`lee run` mapfold 4.67 → 4.35 秒、quicksort 2.05 → 1.75、json 1.20 → 1.07、floats 1.38 → 1.07、matmul 17.0 → 11.3；riscv64-virt 的 weak `_open`／`_close`／`_lseek` 移到 libc.c（換掉 sys.c 的核心仍能連結，leeos 的回報） | v2.51 |
| v2.52.0 ✅ | 可互動的子行程（leeai #13）：`IO.Process.spawn` 回傳 `Child`，`write`、`getLine`、`closeStdin`、`wait`；VM 與原生執行期都有 | v2.52 |
| v2.53.0 ✅ | leecs #4：`cases` 之後 `rw … at *` 不再 panic（名稱代表的是項而不是區域變數時，`at h` 的戰術回報錯誤而不是當掉）；`rw [h] at *` 跳過 `h` 本身（同 Lean） | v2.53 |

### M0：專案骨架

- [x] Cargo workspace 與各 crate 空殼；所有 profile 設 `overflow-checks = true`
- [x] `lee` CLI：`check`、`run`、`build`、`dump --core/--ir`、`report --json`（M0 只有介面）
- [x] 測試框架：`tests/accept/`、`tests/reject/`（`-- error:`）、`tests/run/`（`-- expect:`）、`tests/core/{accept,reject}/`
- [x] `doc/trust.md`、`doc/soundness.md`、`AGENTS.md`、`skills/lee/SKILL.md`
- [x] CI：`cargo test`、`clippy`、`fmt --check`

**驗收**：`cargo test` 跑過一個空白測試範例。

### M1：Kernel 與獨立檢查器 ✅

- [x] 核心項：de Bruijn index、`Sort u`、Π、λ、application、`let`、常數；綁定帶次數
- [x] Universe 多型（含 `imax`，完整的 `≤` 判定程序）；impredicative `Prop`；定義上的證明無關性
- [x] 歸納家族（含 mutual）：正性檢查、universe 檢查、產生 recursor 與計算規則、`Prop` 的大消去限制
- [x] 型別推導、whnf（β、δ、ζ、ι）、定義等價（lazy delta、η、證明無關性）。採用 Lean kernel 的 locally nameless 做法，而不是 NbE：較簡單，也經過 Lean 與 nanoda 的實戰檢驗
- [x] 定義預設不展開：`abbrev` 一律展開，`def` 只在列出 `unfolding` 的宣告中展開，`theorem` 永不展開
- [x] 內建 `Nat`（自製大整數，無外部套件）：`add/sub/mul/div/mod/pow/beq/ble` 在字面量上原生計算
- [x] `.core` 文字格式（`doc/core-format.md`）：正規化印出、往返測試、SHA-256 內容雜湊
- [x] `lee-check`：只依賴 `lee-core`；`--show NAME` 印出陳述、依賴的定義與公理；`--allow-axioms`；`--hashes`
- [x] 測試：原生運算與 prelude 定義在 0..9 的所有輸入上比對；accept 範例（`Eq`、`Vec`、mutual `Even`/`Odd`、`Nat.add_assoc`）；9 個 reject 範例
- 延後：record 的 η 與投影（M2 或 M7，需要時加入）；定寬整數（M4，由函式庫在 `Nat` 上定義）；隨機定律測試與 mutation testing（M2 之後，有 elaborator 才容易大量產生測試項）；hash-consing 與快取（效能需要時）

**驗收**：手寫 `.core` 的 `Nat`、`Vec`、`Eq` 與加法結合律可以通過；所有反例都被拒絕；`.core` 往返測試不變。✅

### M2：前端

- [x] Lexer、parser（Lean 風格語法，以縮排決定區塊），錯誤附位置
- [x] 名稱解析：`namespace`、`section`、`open`、點記法（`xs.map f`、`.cons`）
- [x] 雙向 elaboration；pattern unification（閉合的 spine 表示法）；非 pattern 的問題延後，最後仍無唯一解就報錯
- [x] `match` → `casesOn` 決策樹；結構遞迴 → `brecOn`／`below`（逐一嘗試每個參數）；`partial def`、`opaque`（kernel 只看到 `Inhabited.default`）；另存一份遞迴呼叫未翻譯的 runtime 版本給 M3
- [x] 定義預設不展開；`unfolding`、`abbrev`、`@[reducible]`
- [x] `structure`（預設值、投影、匿名建構子 `⟨…⟩`、`{ x := … }`）、`class`／`instance`（確定性的實例搜尋）、數字字面量走 `OfNat`（預設 `Nat`）
- [x] Hole（`?name`）顯示目標；`lee check --json` 輸出 JSON 診斷；`lee dump --core [--all]` 輸出可交給 `lee-check` 的 `.core`
- [x] 開發速度（v0.21）：`LEE_TIMINGS=MS` 印出花 `MS` 毫秒以上的宣告（含 import 的模組）；golden、`ir_semantics`、`hw` 測試在所有核心上平行執行（約 4.6 核同時工作）；`omega` 對 `x % k` 改用線性事實 `x % k + k * (x / k) = x`（`Nat.mod_add_div_mul`），不再對減法拆分，`Std.Hw.mod256_succ` 從 6.8 秒降到 3 秒，`import Std.Hdl` 從約 21 秒降到 10 秒
- [x] 開發建置最佳化（v0.27）：`[profile.dev]` 設 `opt-level = 1`，debug-assertions 與 `overflow-checks` 仍開著。`lee check` 一個 `import Std.Hdl` 的檔案從 18 秒降到 3 秒（release 是 3.5 秒中 kernel 占 1.7 秒），乾淨建置約 15 秒；完整 `cargo test` 從 v0.21 的約 12 分鐘降到 3 分 20 秒（golden 683 → 175 秒）。原訂 v0.27 的模組快取因此延後：kernel 重檢無法省，快取最多省下 elaboration 的一半時間，卻要把整個 elaborator 狀態序列化，風險與收益不成比例。v0.30 量測後取消：逐一檢查所有 `tests/accept` 與 `tests/run` 檔案合計約 70 秒（最慢的 `uart_tx` 11 秒），golden 的 175 秒大多花在執行程式（RISC-V 模型、yosys、`Sem.lee`），快取幫不上
- 延後：模組、`import`、`pub`、字串、`do`、`extends`、`deriving`、`variable`、互遞迴定義（M4）；index 的 unification 與 tactic（M8）；平行 elaboration（目前是循序的，同一輸入兩次 `.core` 逐位元相同由測試檢查）

**驗收**：`Vec`、`List.map` 的定律與 `Nat.add_assoc` 都能用 `.lee` 寫出並通過 kernel（`tests/accept/`），且 `lee dump --core --all` 的輸出通過 `lee-check`；錯誤範例在 `tests/reject/`。✅

### M3：VM

- [x] Erasure：刪除型別、型別建構子與證明（以型別判斷，`Erased` 佔位），得到無型別 IR；`casesOn` 變成 `case`，`T.rec` 由它的規則產生 runtime 函式
- [x] Bytecode 編譯器與 VM：closure、部分套用、尾呼叫、多餘參數；`Nat` 以 `u64` 為快速路徑，溢位時改用大數
- [x] 基本 IO primitive：`IO.print(ln)`、`IO.getLine`、`IO.getArgs`、`IO.readFile`、`IO.writeFile`、`panic`；`@[extern "prim"]` 把定義換成 primitive
- [x] `@[macro_inline]`：`cond`、`ite`、`dite`、`and`、`or` 的分支延後求值
- [x] `lee run foo.lee [args…]`：依序執行 `#eval`，再執行 `main : IO Unit`
- [x] 為了寫得出程式而提前做的前端功能：字串與字元字面量（`String`、`Char` 是一般的 structure）、`s!"…{x}…"`、`ToString`、`Monad`、`do`（`let`、`←`、`if`、`match`、最後的 `return`）、`else if` 串接、第 1 欄的 `where`
- 延後到 M4：`let mut`、`for`、提前 `return`、互遞迴的 `partial def`（目前 `where` 的輔助函式不能回頭呼叫主函式）；VM 的效能（目前 debug build 每秒約 35 萬次呼叫，M5 前要量測並最佳化）

**驗收**：`tests/run/lisp.lee`（tokenizer、reader、動態作用域的求值器）在 VM 上正確執行；一百萬次尾呼叫以固定的堆疊空間完成。✅ 「S1 在一小時內完成」移到 M5 驗收，屆時才有 S1 可量。

### M4：標準函式庫與自舉子集 ✅

- [x] `lib/core`（隨 prelude 自動載入）：`Option`、`Except`（都有 `Monad`）、`List`、`Nat`（含位元運算）、`Char`、`String`、`Array`、定寬整數 `UInt8`–`UInt64`
- [x] `Array`：kernel 看到的是 `structure Array α where toList : List α`；VM 以向量儲存，`set!`、`push`、`pop` 在沒有其他參照時原地更新。編譯器在變數每條路徑的最後一次使用時把值移出（`Op::Move`），所以 `a := a.set! i v` 是 $O(1)$
- [x] `lib/Std/HashMap.lee`，以 `import Std.HashMap` 載入；`import A.B` 依序在檔案所在目錄、上層的 `lib/`、`LEE_PATH` 尋找 `A/B.lee`
- [x] Type class：`Ord`、`Hashable`、`Repr`、`ToString`、`BEq`、`ShiftLeft` 等；`deriving BEq, Repr, Hashable, Inhabited`
- [x] 前端：互遞迴的 `partial def`、`let mut`、`for`（`break`、`continue`、迴圈內的 `return`，經由 `ForInStep`）、`f do …`、`export`、互遞迴 `inductive`；字元與字串的 pattern；可判定的命題在需要 `Bool` 處變成 `decide p`；期望型別先傳給參數（必要時用一階近似）
- [x] 結構遞迴：在遞迴呼叫中改變的前置參數（例如 `foldl` 的累加器）放進 motive
- 延後：nested inductive 移到 M5（已完成，`tests/run/json.lee` 直接用 `List Json`）；`extends`（M7 完成）、`variable` 與 `deriving DecidableEq`（M8 完成）、`deriving Ord` 仍延後；`UIntN` 的上界目前由運算維持，`val < 2^n` 放進型別要等 M8 的證明函式庫；`Nat` 字面量 pattern 仍展開成 `succ`，大數字的 pattern 很慢；字串仍是 `List Char`，M5 改成原生字串

**驗收**：`tests/run/json.lee`，用 Lee 寫的 JSON parser 與 printer（含錯誤位置、跳脫字元、`HashMap` 統計），在 VM 上正確執行。✅

### M5：Lee 後端（`compiler/back`）✅

- [x] Nested inductive（kernel 把它翻成互遞迴型別再檢查，如 Lean；`T.rec_k` 是輔助型別的遞迴子；結構遞迴仍不支援 nested，用 `partial def`）
- [x] 原生字串：kernel 仍看到 `⟨List Char⟩`，VM 存 UTF-8；`append`、`push` 在不共享時原地進行（`tests/run/strings.lee` 逐一與 `.data` 上的計算比對）
- [x] `.ir` 文字格式：`lee dump --ir`（[ir.md](ir.md)）；字串字面值抹除成單一節點
- [x] C 後端與 `runtime/`：`compiler/back/Back.lee`（Lee 寫的，由 VM 執行）把 `.ir` 轉成 C；`lee build` 串起匯出、後端與 `cc`。值是 tagged word（小自然數、無欄位的建構子）或帶引用計數的物件；大數、字串、陣列在 `runtime/lee.c`。golden 測試要求每個 `tests/run` 程式的原生輸出與 VM 相同
- [x] 引用計數插入：參數與 let 變數各擁有一個參考；最後一次使用移交所有權，其他使用先 `inc`；變數一死就 `dec`；`case` 借用被比對的值。unique 的字串與陣列原地更新
- [x] Instance 的 method 投影在後端解析成直接呼叫（`Add.add _ instAddNat` → `Nat.add`）；runtime 的小數字運算、`tag`、`proj`、`inc`/`dec` 內聯；小物件用依大小分類的 free list（`-DLEE_PLAIN_MALLOC` 關掉，給記憶體檢查器用）
- [x] 用 VM 執行後端，編譯後端自己，得到原生 `lee-back`（S1）：`lee build` 第一次使用時建出 `target/lee-back` 並快取；原生後端編譯自己得到相同的 C（`backend_fixed_point` 測試）。`leaks` 與 Guard Malloc 下沒有洩漏或 use-after-free（這台機器的 ASan 連空程式都無法初始化，見下）

**驗收**：`bench/` 有 binary tree、JSON、quicksort、map/fold 的 Lee 與 Rust 版本，結果相同；`leaks` 與 Guard Malloc 下沒有洩漏或 use-after-free（這台機器的 ASan 無法啟動）。✅

效能記錄在 [bench/README.md](../bench/README.md)：binary tree 比 Rust 快一倍，JSON 與 quicksort 慢 6–7 倍，map/fold 慢 27 倍（Rust 把迴圈向量化）。原本「與 Rust 相比在 $1.5\times$ 以內」的目標移到 M9：它需要 unboxing，而系統程式本來就需要機器整數。

- 延後到 M9：單態化與 unboxing（機器整數、`Array` 的未裝箱元素）；Perceus 的其餘部分（借用推論、記憶體重用 FBIP、drop 特化）；已知 lambda 的直接呼叫；`bench/` 與 Rust 相比在 $1.5\times$ 以內

### M6：Lee 寫的 tactic 與巨集（取代完整自舉）

決定（2026-12-23）：不做完整自舉。前端（parser、elaborator）留在 Rust；kernel 與 `lee-check` 本來就永遠留在 Rust。理由：

- elaborator 不在信任基礎裡，用 Lee 重寫不會讓證明更可信
- 自舉最大的實際好處是讓使用者用 Lee 擴充 tactic 與語法（Lean 4 的主要收穫），這可以用擴充 API 做到，不必重寫整個前端
- 後端已經是 Lee 寫的（M5），M14 要證明的正是它
- 重寫前端、維護 stage0 與不動點的成本很高，而且會讓每個新功能都要寫兩次

工作：

- [x] Meta API 第一步（v0.94）：`lib/Std/Meta.lee` 的 `Meta.Expr`、`Meta.Hyp`、`Meta.Goal`；`run_tac f` 把目標（local context 與 target）反射成 `Meta.Goal`，在所有定義都可展開的模式下以 elaborator 的 whnf 求值 `f goal`，把得到的字串解析成 tactic 再執行，證明仍由 kernel 檢查，程式錯了只會失敗。新 tactic `fail "訊息"`；巨集本體中的字串 `"$h"` 換成 `ident` 參數的名稱。`fin_cases h`（`h : x < k`）與 `Meta.assumption'` 都是 Lee 寫的。`tests/accept/meta_tactic.lee`、`tests/reject/meta_*.lee`
- [x] 建立證明項（v0.95）：`Meta.Expr.toTerm` 把 `Meta.Expr` 印成可 elaborate 的原始碼（應用寫成一條 `(@f a b)`，所有引數都明確；數字 `(3 : Nat)`；束縛變數依名稱），Lee 程式組出證明項後回傳 `exact …`；`Meta.natText`（`toString` 在 whnf 求值下得到空字串）。`Meta.conj` 為每個合取項找假設，組出 `And.intro` 證明項
- [x] Meta API 的其餘部分（v0.98）：不另開回呼，而以組合完成：統一交給程式回傳的 `apply`（`Meta.applyHyps`：依序 `apply` 每個假設再以 `assumption` 收尾），型別推導以接續的方式（回傳 `have x := e; run_tac k`，`k` 讀到 `x` 的型別），多個目標以 `all_goals run_tac f`。`tests/accept/meta_tactic.lee` 的 `chain`、`inst`、`cont`、`both`
- [x] 較重的 Meta 程式由 VM 執行（v0.99）：`run_tac` 以 `st.runtime` 的定義建立 `lee_vm::Program` 執行 `f goal`，結果以 `to_string_value` 取回；程式含 local（fvar）或 VM 失敗時退回 whnf（`LEE_META_WHNF=1` 強制使用 whnf）。`tests/accept/meta_vm.lee` 的 `sumTo 20000` 在 whnf 下會堆疊溢位，在 VM 上不到一秒
- [x] 中序運算子（v0.30）：`infixl:65 " ⊕ " => f`、`infixr`、`infix`。符號必須由非字母數字的字元組成；比內建符號長時優先（`<+>` 不會被切成 `<`）。parser 在詞法分析前先掃描檔案裡的運算子宣告，`elab_source` 先處理 `import` 再詞法分析整個檔案，所以匯入的運算子也認得；登記的是解析後的全名，在沒有 `open` 該 namespace 的檔案中也能用。像 Lean 的 notation 一樣是全域的。`tests/accept/notation.lee`，`tests/reject/notation_*.lee`
- [x] 前序運算子（v0.41）：`prefix:N "sym" => f`，運算元以優先順序 `N` 解析；`prefix:max` 的運算元是一個引數（`♯3 + 1` 是 `(♯3) + 1`）。與中序運算子共用登記表
- [x] 括號內的 `if`（v0.35）：括號、方括號等以 `no_layout` 解析的地方，`if` 的 `then`／`else` 不再要求比 `if` 更右邊；括號已經界定範圍，巢狀的 `else` 照文法歸給最近的 `if`。do 區塊與一般縮排下的規則不變。`tests/accept/if_layout.lee`
- [x] 推論 `match` 的型別（v0.36）：沒有預期型別時以一個型別 metavariable 當作非相依的 motive，分支 elaborate 後由它決定型別。`tests/run/match_infer.lee`
- [x] `omega` 的 `∧`／`∨` 目標（v0.37）：`a ∧ b` 分別證明；`a ∨ b` 先試著從 `¬a` 證 `b`，失敗再從 `¬b` 證 `a`，以 `Omega.or_of_not`／`or_of_not_right` 加上合成的 `Decidable` 實例組成證明，`Std.Arith` 仍不依賴古典公理。`tests/accept/omega_or.lee`，`tests/reject/omega_or_false.lee`
- [x] 常用引理（v0.38）：`lib/Std/List.lee` 以結構遞迴證明 `append_nil`、`append_assoc`、`length_append`、`length_map`、`map_append`、`map_map`、`map_id`、`reverseAux_eq`、`reverse_cons`、`reverse_append`、`reverse_reverse`、`length_reverse`（`Std.LeanList` 是從 Lean 匯入同樣的事實）；`lib/core/Basic.lee` 加上 `Or.elim`、`Or.symm`、`Or.imp`、`And.symm`、`Ne.symm`；`Std.Arith` 加上 `Nat.beq_refl` 等。`tests/accept/std_list.lee`
- [x] tactic 巨集（v0.46）：`macro "name" x:term h:ident n:num : tactic => `(tactic| tactics)`。parser 解析時登記（與運算子同一套全域登記，匯入的檔案也能用）；呼叫處讀入引數，把本體裡的 `$x` 換成引數的 token（`term` 加上括號），整段包成 `( … )` 放回 token 流再解析，所以巨集可以呼叫巨集，多行的本體保留相對排版；巢狀展開超過 64 層就報錯（`tests/reject/macro_loop.lee`）。`tests/accept/macro.lee`
- [x] term 巨集與 tactic 參數（v0.47）：`macro "dbl" x:term : term => `($x + $x)` 在 `app` 開頭展開，引數只讀一個引數（`dbl 3 + 1` 是 `(dbl 3) + 1`），展開後仍可再接引數；tactic 巨集的 `t:tactic` 參數讀一個 tactic，代入時加括號。巨集與同名的定義並存時巨集優先
- [x] 巨集的關鍵字（v0.48）：參數之間可以寫字串 `"than"`（必須是一個名稱或已有的符號 token）；關鍵字前的參數讀到同一層括號內的那個關鍵字為止（暫時把它換成檔尾再解析），所以 `bigger x + 1 than y` 比較的是 `x + 1`；呼叫處缺少關鍵字時報錯（`tests/reject/macro_keyword.lee`）
- [x] 後序運算子與 tactic 序列參數（v0.49）：`postfix:N "sym" => f`；`postfix:max` 在 `postfix`（投影那一層）結合，所以 `double 2⁺` 是 `double (2⁺)`，較低的優先順序在二元運算子的迴圈裡處理（`3 + 5 ⇂` 是 `(3 + 5) ⇂`）。運算子的符號不能含 Unicode 的數字字元（`²`、`½`，`tests/reject/notation_digit.lee`）。巨集參數 `t:tacticSeq`（`;` 分隔或每行一個）。代入的引數保留自己的相對排版、移到 `$x` 所在之處，同一行本體後面的 token 依引數的寬度往右移
- [x] `notation`（v0.89）：`notation:N x " sym " y => body`（左結合）。parser 讀到符號就登記，讓逐行預掃描的詞法分析認得它，本體解析後與兩個參數名一起存進登記表；使用處展開成 `let x✝l := lhs; let y✝r := rhs; let x := x✝l; let y := y✝r; body`，型別是哨兵 `✝notation`，elaborator 遇到時直接代入值而不留下 `let`，所以目標裡看到的是代入後的本體，運算元裡同名的變數也不會被捕捉。`tests/run/notation.lee`、`tests/reject/notation_same_names.lee`
- [x] 巨集的多種形式與參數優先順序（v0.115）：同名、同類別但形狀（關鍵字與參數種類）不同的巨集是彼此的替代，呼叫處從最長的開始試，引數解析失敗就換下一個，都失敗時回報走得最遠的錯誤；所以 `"bump" x:term` 與 `"bump" x:term "by" k:term` 一起定義就是「`by k` 可省略」。`x:term:65` 以優先順序 65 解析引數（`wide 3 + 4` 讀入 `3 + 4`），沒寫時 term 巨集的引數仍是單一引數。`tests/run/macro_alt.lee`
- [x] 巨集的重複參數（v0.116）：`xs:term,*` 讀以逗號分隔的 term（可以沒有），依原樣代入（`[$xs]` 成為串列），後面接關鍵字時讀到關鍵字為止。`tests/run/macro_list.lee`
- [ ] `syntax` 宣告（新的語法類別）
- [x] 以 Lee 改寫現有的 tactic（v0.96）：`split_if h`（`Meta.splitIf`）找目標中第一個 `ite`（不進入束縛子），以 `toTerm` 印出條件，產生 `by_cases h : c <;> first | rw [if_pos h] | rw [if_neg h]`；`split.lee` 的 `le_maxN_left`、`sign_le` 與 `omega.lee` 的 `i2` 用它照樣證出（`tests/accept/meta_tactic.lee`）；v0.97 起也處理 `dite`（`if h : c`，以 `dif_pos`／`dif_neg`），`clamp_lt` 也照樣證出

不做（除非日後被 Rust 前端卡住）：用 Lee 改寫 parser 與 elaborator、S4 不動點、`stage0/*.c`、Rust 前端與 VM 退役。

**驗收**：一個只用 Lee 寫的新 tactic（例如有限範圍的窮舉 `fin_cases`）在測試中證出定理。✅ v0.94

### M7：QTT 與完整依賴型別

- [x] kernel 檢查次數（`crates/lee-core/src/usage.rs`）：次數 $0$ 的變數只能出現在被抹除的位置（型別、證明、次數 $0$ 的參數、消去子的參數、motive 與 index）；次數 $1$ 的變數在每條路徑上恰好用一次（`match` 與 `if` 的分支各算一條路徑；消去子的主要前提算用一次）。不另寫 Lee 版 kernel
- [x] 線性型別語法 `(0 x : T)`、`(1 x : T)` 與錯誤訊息；lambda 從期望的型別取得次數；執行時沒用到的隱式參數自動推論為 $0$；結構遞迴先試明確參數（避免在向量長度這類 index 上遞迴，讓長度留在執行期）
- 限制：比對一個線性值得到的欄位不是線性的（Idris 2 讓欄位繼承次數，留到需要線性資源的 M9）
- [x] 依賴型別的 pattern matching：index 不是相異變數時，先換成新的 index 與等式 `is' = ts`（原本的值變成沿等式的 cast），分完 case 後在每個分支解等式：代換、injection、conflict（不可能的分支不需要寫）、刪除；沒有 arm 剩下時，試著拆一個所有建構子都不可能的變數（`Vec.get` 的 `.nil` 與 `Fin 0`）。kernel 加上 K-like 歸約，讓目標提到被比對的值時 cast 能化簡（`tests/run/dependent.lee`）
- 限制：等式兩邊的建構子欄位互相依賴時（需要 `HEq`）不支援；index 的型別依賴前面的 index 時不支援
- [x] Well-founded 遞迴：`termination_by m`（或 `termination_by x y => m` 為 pattern 引入的參數命名）給一個 `Nat` 的度量，`decreasing_by` 給證明，省略時依序試 `assumption`、`Nat.lt_succ_self`、`decide`、`omega`。kernel 中的定義是 `WellFounded.fix Nat.lt_wf C F (m xs) xs rfl`，其中 `C k := ∀ xs, m xs = k → R xs`，參數不必打包；遞迴呼叫變成 `ih (m ys) (證明) ys rfl`。`match` 的每個分支透過 motive 拿到度量等式，所以證明目標提到的是 pattern。prelude 有 `Acc`、`WellFounded.fix` 與一般性的 `fix_eq`（由 proof irrelevance 證明）；本體不是 arms 的定義另外得到 `f.eq_def : f xs = body`（`tests/run/wf.lee`）
- 限制：只有 `Nat` 度量（字典序要自己編碼）；以 arms 寫的定義沒有 `eq_def`；互遞迴的 well-founded 定義不支援
- [x] `extends`（結構與 class）：每個父結構是一個欄位 `toP`；繼承的欄位有可歸約的存取函式 `S.g := self.toP.g`；結構實例中的繼承欄位組成父結構的值（含 `with` 與預設值）；class 的 `toP` 是 instance，`Monoid'` 的 `*` 找得到（`tests/run/extends.lee`）。限制：菱形繼承時共同的欄位只取第一個父結構的
- [x] Type class：instance 優先序 `(priority := …)`、`outParam`（搜尋時換成新的洞，找到後再 unify）、區域 instance、預設方法；`Functor` 與 `<$>`、`default`（`tests/run/classes.lee`）

### M8：證明工具

- [x] Tactics 是項：`by` 區塊跑以目標為單位的引擎，每個 tactic 產生一般的證明項，由 kernel 照常檢查（tactic 不在信任基底內）。已有：`intro`/`intros`、`exact`、`apply`、`refine`（`?_` 成為新目標）、`rfl`、`assumption`、`constructor`/`left`/`right`/`exists`、`exfalso`、`contradiction`、`trivial`、`decide`、`cases`/`rcases`/`obtain`（走 matcher，含依賴型別的 index）、`induction`（`T.rec`，自動 revert 依賴的假設）、`rw [h, ← h']`（`Eq.mpr` + `congrArg`，`at h`）、`unfold`（把定義加到該宣告的 `unfolding`）、`simp [rules]`（`@[simp]` 定理與給定的規則重寫到不動點）、`have`、`show`、`subst`、`specialize`、`revert`、`clear`、`calc`、`split`（第一個 `if`／`dite`，以 `if_pos`/`if_neg` 改寫兩邊）、`by_cases h : p`，以及 `·`、`<;>`、`first`、`try`、`repeat`、`all_goals`、`next`。目標以表層語法顯示（`0 + (k + 1) = k + 1`）
- [x] `omega`（`import Std.Arith`）：收集脈絡中 `Nat` 的 `≤`、`<`、`=`、`¬≤`、`¬<`，用 Fourier–Motzkin 找非負整數係數的組合（Farkas 證書，搜尋不受信任），再以 reflection 證明：`Omega.Term` 正規化成係數串列，`Omega.contra` 由 `ple … = true`（`rfl`，kernel 計算）與加總後的不等式推出 `False`。`lib/Std/Arith.lee` 同時提供 `Nat` 的交換、結合、分配律與序的引理。限制：實數鬆弛（`2x ≤ 1 ∧ 1 ≤ 2x` 證不出）、`-`、`/`、`%` 與 `≠` 當作原子
- [x] `variable`（宣告用到哪些就加入哪些，含相關的 instance binder；在 `section`／`namespace` 結束時移除）；`deriving DecidableEq`（含遞迴與參數化型別，證明以 `subst`、`cases` 產生）；prelude 加入 `¬`、`∧`、`∨` 的 `Decidable` instance；instance 搜尋會套用函數型別的區域 instance（`[DecidableEq α]`）（`tests/run/variable.lee`、`tests/run/deceq.lee`）
- [x] 條件重寫：有前提的規則（`h : b ≤ a → a - b + b = a`），`simp` 用 `assumption`、`rfl`、`decide`、`omega` 證明前提，證不出就不用這條規則；`rw` 把前提留成新的目標
- [x] `omega` 處理除以常數與取餘數：`x / k`、`x % k`（`k` 是 ≥ 1 的字面值）自動加入 `k·(x/k) ≤ x < k·(x/k) + k` 與 `x % k = x - k·(x/k)`（`Std.Arith` 的 `Nat.div_mul_le`、`Nat.lt_div_mul_add`，由 kernel 的 `Nat.div` 定義證出）；假設中的 `∧` 會拆開
- [x] `omega` 的整數性：branch and bound。實數鬆弛可行時，以 Fourier–Motzkin 回代求出有理數解，對非整數的變數分 `x ≤ ⌊v⌋`、`⌊v⌋+1 ≤ x` 兩種情況（`Omega.le_split`）；變數有界時會終止（`2x ≤ 1 ∧ 1 ≤ 2x`、`x < 4 → (x+1) % 4 = …`）。消去順序改成每次選新列最少的變數
- [x] `ring`（v0.14，`lib/Std/Ring.lee`）：`Nat` 上由 `+`、`*`、`^ 數字`、數字與原子組成的等式。兩邊化成多項式（係數與排序過的原子下標），`Ring.prove ctx a b rfl` 的布林比較由 kernel 計算；健全性 `Ring.norm_sound` 在 Lee 中證明。`tests/accept/ring.lee`、`tests/reject/ring_false.lee`
- [x] 等式的同餘反駁（v0.42）：`l = r` 兩邊的變數係數的 gcd 為 `g ≥ 2`，而常數項模 `g` 不同時無解（`3x = 3y + 1`、`4a + 6b = 9`、`x + x = 7`）。Fourier–Motzkin 在有理數上做，找不到這種矛盾；`omega_mod` 先檢查每一對 `l ≤ r`、`r ≤ l`，以 `Omega.mod_contra` 產生證明（兩邊寫成 `餘數 + g·多項式`，由 `peq` 反射檢查，`mod_core` 證明餘數不同的兩數不相等）
- [x] 大字面量（v0.53）：`x + k`（`Nat.succ`、`Nat.add x k`，以及 `Nat.add` 展開後的 `Nat.rec`；`k` 本身也可以是位移，`x + (y + n) ≡ (x + y) + n`）在 kernel 與 elaborator 都先剝掉所有字面量再比較，`x + j ≡ y + k` 在 `j ≠ k` 且兩邊的底都不是 `succ` 時直接不等。以前逐一展開 `succ`，`k ≥ 32768` 就堆疊溢位（`omega` 證 `x % 4294967296 < 4294967296` 會當掉）。`tests/accept/omega_large.lee`、`tests/core/accept/nat_offset.core`、`tests/core/reject/nat_offset_*.core`、`tests/reject/nat_offset_ne.lee`
- [x] `omega` 的大係數（v0.55）：`k * x` 在 `k < 2^62` 時是線性項（以前 `k ≥ 2^31` 就成了原子，`x < 2^32 → x % 2^32 = x` 證不出來）；係數超過 $2^{100}$ 時退回原子。`fourier_motzkin` 與 `fm_witness` 的乘加一律檢查溢位，溢位的組合丟棄而不是 panic，乘數上限由 $2^{40}$ 放寬到 $2^{100}$。`tests/accept/omega_large.lee`
- [x] 巢狀餘數（v0.62）：`omega` 看到 `x % a % b`（`a`、`b` 是字面值且 `b` 整除 `a`）時自動加入 `Nat.mod_mod_of_dvd` 給的 `x % a % b = x % b`，所以 `x % 2^32 % 4096 = x % 4096` 對無界的 `x` 也證得出來。順便修正一個舊錯：`omega`／`ring` 以定義相等比較同一個 head 的原子，`x % 16 % 8` 與 `x % 8` 的比較會展開 `Nat.mod` 而超過步數限制（連目標就是假設時都失敗）；`/`、`%` 的原子改成逐一比較參數（`omega_same`）。`tests/accept/omega_modmod.lee`
- [x] `cc`（v0.90）：目標的兩邊與等式假設的兩邊的子項登記成節點（函數型別不相依的應用才拆成函數與引數，否則當作原子），union-find 合併假設，再反覆加上同餘的合併直到不動；解釋時在合併的邊上找路徑，同餘邊以更早的邊遞迴解釋（保證終止），證明以 `Eq.refl`、`Eq.symm`、`Eq.trans`、`congr` 組成。`tests/accept/cc.lee`、`tests/reject/cc_unproved.lee`
- [x] 平移後的餘數（v0.91）：`omega_div_facts` 遇到 `(t + c) % k`（`c`、`k` 是字面值）時加上 `(t % k + c) % k = (t + c) % k`（`Nat.mod_add_mod`），新餘數的商有界；branch and bound 先分割有上界的分數變數（`fm_bounded`：以 Fourier–Motzkin 檢查 $x_j \ge 2^{40}$ 不可行），不再在無界的商上無止境地分割。`tests/accept/omega_shift.lee`
- [x] 等式消去（v0.92）：`omega_elim` 對等式列做整數消去（樞軸取係數 ±1 的變數），找到變數係數的 gcd 不整除常數的組合時，以兩個加總與 `Omega.mod_contra_common`（消去兩邊共同部分 `C` 後的 `mod_contra`）作為證書；也加了 `(k * t) % k = 0`（`Nat.mul_mod_self`）。`tests/accept/omega_elim.lee`、`tests/reject/omega_elim_sat.lee`
- [x] 釘住的變數（v0.93）：branch and bound 之前，以 Fourier–Motzkin 檢查有理解中取整數值 `v` 的變數是否只能等於 `v`（`x ≥ v+1` 與 `x ≤ v-1` 都不可行），是的話以 `omega_le` 證明兩個方向，加成等式後再做 `omega_elim`。`tests/accept/omega_elim.lee`
- [ ] 完整的 Presburger：區間大於一點的變數消去後的收緊、係數都不是 ±1 時的消去（Omega test 的 σ 技巧）與 dark shadow
- [x] `Std.Bits`（`import Std.Bits`）：`Bits n` 是長度 `n` 的位元向量（最低位在前），`toNat`、`ofNat`、`and`/`or`/`xor`/`not`、全加器與漣波進位加法器；`Bits.adc_spec` 對任意寬度證明加法器正確（`toNat (adcSum a b c) + carry·2ⁿ = toNat a + toNat b + c`），`toNat_lt`（`tests/run/bits.lee`：32 位元加法器的正確性直接由它得到）。運算子（`&&`、`!`、`+`…）一律指根命名空間的函式，不會被 `Bits.and` 之類的名字捕獲；`omega` 的原子以定義相等比較
- [x] SAT 證書檢查器（v0.101）：`lib/Std/Sat.lee` 的 `Sat.check` 檢查 RUP 子句序列（每個子句由公式與先前子句經單元傳播推出，以空子句結尾），`Sat.check_sound`／`Sat.unsat` 證明檢查通過時公式沒有模型；檢查由 kernel 以 `decide` 求值，求解器不受信任。改變計劃：不等 cadical 的 LRAT，接下來由 Rust 端自己的求解器產生 RUP 證書。`tests/accept/sat_check.lee`（含鴿籠 PHP(3,2)）、`tests/reject/sat_bad_certificate.lee`
- [x] `sat_decide`（v0.102）：`crates/lee-elab/src/sat.rs` 是不受信任的 CDCL 求解器（first-UIP 學習），學到的子句各附上單元傳播用到的子句編號（類似 LRAT 的提示），並自空子句往回刪去用不到的子句；`Sat.checkH` 只在提示的子句上做單元傳播，`Sat.checkH_sound`／`Sat.unsatH` 證明它正確。tactic 讀出公式（記下展開過的定義並加進宣告的 `unfolding`，讓 kernel 能確認 `F` 化簡為常值公式）、直接交出 `of_decide_eq_true` 由 kernel 求值（elaborator 的化簡慢約十倍，故不先求值）。可滿足時回報模型。`tests/accept/sat_decide.lee`（PHP(4,3)、PHP(5,4)）、`tests/reject/sat_decide_sat.lee`。v0.103 在 kernel 加上 whnf 快取（只快取不含自由變數的項，與上下文無關；滿 50000 項就清空，峰值約 175 MB）後，PHP(6,5)（50 個證書子句、985 個提示）約 10 秒，`sat_decide.lee` 由 6 秒降到 2.3 秒
- [x] `bool_decide`（v0.104）：`lib/Std/BitBlast.lee` 定義布林運算式 `BExp`（變數、常數、not／and／or／xor）、求值 `evalB`、Tseitin 編碼 `enc`（每個閘一個新變數加 2～4 個子句）與 `tseitin`，並證明 `Sat.tautology`：若 `tseitin base e` 沒有模型，則 `e` 對所有指派為真（主引理 `enc_ok` 對 `e` 歸納，用 `ext` 為各閘指定值）；`Sat.equiv_of` 把 `¬(x ⊕ y)` 恆真轉成兩式相等。tactic 讀出運算式、在 Rust 端照 `enc` 算出相同的子句、交給 `sat_refute`（與 `sat_decide` 共用），kernel 以 `Sat.unsat_of_eq` 確認 `tseitin …` 化簡為這些子句。可滿足時只列輸入變數。`tests/accept/bool_decide.lee`（交換律、De Morgan、全加器進位的兩種寫法、4 位元漣波加法器第 2 位元）、`tests/reject/bool_decide_false.lee`。限制：沒有共用子項，運算式重複的子樹會重複編碼；第 3 位元（69 變數、1843 個提示）超過 kernel 步數上限
- [x] `bv_decide`（v0.105）：`lib/Std/BvDecide.lee`（`Bits.get`／`Bits.ofFun`、`Bits.forall_intro`、`Sat.equiv_env`）。tactic 把每個 `Bits n` 變數換成 `Bits.ofFun n f`，兩邊化簡成位元串列（`Bits`／`List Bool`／單一 `Bool`），每個位元讀成雜湊共用的 DAG：逐步展開定義直到看見 `&&`、`||`、`!`、`!=`，其他的是輸入。再做 SAT sweeping：隨機模擬找出計算同一函數的節點，由下而上逐一以小 SAT 證明相等（已合併的類別當作變數；反例若與類別的實際值不符就展開該類別重試），證明以 `let` 假設加入目標，各證明的環境只含用到的變數，左右兩邊取各自的成員，以 `List.cons_congr` 與類別假設接起來。結果線性成長：32 位元加法器兩種寫法相等約 3 秒（峰值約 700 MB）。修正：`have` 若用 `(fun h => …) p`，`instantiate` 會在每一層把證明代入其餘部分（32 位元時 11 秒），改成 `let`。`evalB` 的 xor 改用 `bne`，與 `!=` 定義相等。`tests/accept/bv_decide.lee`（`Std.Hdl` 的加法器等於 `Bits.add`；另一種進位寫法的 32 位元加法器等於 `Bits.add`）、`tests/reject/bv_decide_wrong.lee`（錯的進位，回報反例）。**M8 驗收的前半完成**
- [x] `lib/logic/refine`（v0.5，`lib/Std/Refine.lee`）：帶標籤的轉移系統 `Refine.System`、`Run`、`Trace`、`Reachable`、`Refines`；`sim_refines`（前向模擬蘊含 trace 包含）、`sim_trans`、`mapping_refines`（精化映射）、`Inductive` 不變量與 `inductive_reachable`、`sim_with_invariant`、同步積 `prod` 與 `sim_prod`（精化可組合）。範例 `tests/accept/refine.lee`：十進位兩位數計數器精化一般計數器。順帶修正：`induction … with` 的名稱只給明確欄位（與 `cases` 一致）；`show 5 < 10` 中型別未定的數字能與目標的 `Nat` 字面值統一
- [x] `lib/logic/sep`（v0.16，`lib/Std/Sep.lee`）：堆積是 `Nat → Option Nat`，小指令語言（賦值、`x := [y]`、`[x] := e`、`if`、`while`）的大步語意 `Exec`，存取未配置位址會 abort。`frame`（小堆積上安全的執行延伸到加上不相交部分的堆積）與 `safe_mono`（大堆積上 abort 則小堆積上也 abort）對推導做歸納；由它們證明 frame rule `triple_frame`（旁側條件：框住的斷言不讀 `mods c`），以及 `triple_seq`、`triple_conseq`、`triple_while`（不變量）、`assign_rule`、`load_rule`、`store_rule`、`star_comm`。`swap_spec`：交換兩格的程式對任何內容都正確。`tests/accept/sep.lee`
- [x] 原地串列反轉（v0.26）：`lstIn vs p h A` 表示從 `p` 起 `h` 以 `[值, 下一個]` 的格子存著 `vs`（以 0 結尾），`A` 是它用到的位址；分離就是位址串列不相交（`Disj`），寫在足跡外的位址不影響串列（`lstIn_hupd`），所以不必做堆積 union 的代數。WP 形式的 `load_wp`、`store_wp` 配合 `assign_rule`、`triple_seq` 由後往前串起迴圈體；不變量 `RevInv`：剩下的串列在 `x`、已反轉的在 `y`、兩者分離、`reverseAux as bs = L.reverse`。`rev_spec`：對任意 `L`，執行後 `y` 指向 `L.reverse`，用的是同一批格子
- [x] 配置與釋放（v0.28）：`Cmd.alloc x` 非決定地挑一個空的非零位址並寫入 0，`Cmd.free x` 釋放 `x` 指向的格子（未配置則中止）。非決定的配置讓 frame 性質仍然成立：大堆積上挑到的位址在小堆積上也是空的。`alloc_rule`：`emp` 下 `alloc x` 之後 `x ↦ 0` 且 `x ≠ 0`；`free_rule`：`x ↦ v` 釋放後 `emp`。`tests/accept/sep.lee` 證明配置、寫 5、讀回、釋放之後堆積為空（沒有洩漏）且讀到 5
- [x] `requires` 產生呼叫端的證明義務（v0.61）：`requires h : P` 成為 `f` 最後的明確參數 `(h : P)`（`State.auto_params` 記下哪些參數是前置條件），呼叫沒給它時，elaborator 在呼叫處的脈絡以 `first | assumption | decide | omega` 證明（`if h : … then`、`have`、函數自己的前提都算），證不出來就是錯誤；遞迴呼叫也一樣。證明項是一般的參數，由 kernel 檢查，執行時抹除。`f.spec` 的結論變成 `Q[result := f xs h]`。`tests/run/requires.lee`、`tests/reject/requires_unproved.lee`
- [x] `lib/hw/stream`（v0.6，`lib/Std/Hw.lee`）：`Signal` 的串流語意與時間歸納。`Signal.ext`、`pure_at`、`map_at`、`map2_at`、`register_zero`／`register_succ`、`mealy_at`；`mealy_invariant`（狀態不變量對每個週期成立）、`mealy_related`、`mealy_equiv`（以狀態間的關係證明兩個 Mealy 機產生相同訊號：等價檢查，例如狀態編碼不同或暫存器複製的電路）；`Hw.counter8_spec`：一直致能的 8 位元計數器在第 `t` 個週期是 `t mod 256`。範例 `tests/accept/hw_time.lee`
- [x] `Quot` 與 opt-in 的古典公理：kernel 指令 `init_quot`（`#init_quot`）宣告 `Quot`、`Quot.mk`、`Quot.lift`、`Quot.ind` 並加入歸約規則；prelude 有公理 `Quot.sound` 與由它證出的 `funext`；`import Std.Classical` 加入公理 `propext`、`Classical.choice`，並證出 `Classical.em`（Diaconescu）、`byContradiction`、`not_not`、`choose_spec`（`tests/run/quot.lee`、`tests/accept/classical.lee`、`tests/core/accept/quot.core`）
- [ ] 匯入 Lean 證明項：沿用 ruolean（`/Users/Shared/ccc/project/lean/ruolean`，作者自己的專案）讀取 `.olean` 的程式碼，直接解出宣告的 `Expr`（不必經 `lean4export`），翻成 `.core`，由 Lee 的 kernel 與 `lee-check` 重新檢查。Lee 不信任 Lean：翻譯或 Lean 本身有誤都會被 kernel 拒絕。步驟：
  - [x] `crates/lee-lean`：讀 `.olean` 的物件圖（`olean.rs` 取自 ruolean，改為不用 mmap、無外部依賴），解出 `Name`、`Level`、`Expr`（`mdata` 去除）與 `ConstantInfo` 的八種宣告；共享的子項依位址記憶，解出來仍共享。Lean 4.36 起公開的 `X.olean` 只把定理當公理存，證明在 `X.olean.private`，`open_module` 會改讀它。`lee-lean decls|stats <x.olean>`；工具鏈的 `Init` 與 `Std` 共 1180 個模組、122,564 個宣告全部解碼成功。`Init.Prelude` 裡的公理除了 `Classical.choice`、`Quot.sound` 之外都是編譯器用的（`lcProof`、`sorryAx`、`lcCast`…），匯入時必須拒絕依賴它們的宣告
  - [x] Lean 宣告 → Lee kernel（`lee_lean::to_core`、`lee-lean import <模組> <名稱>… -o x.core`）：依賴先匯入（非遞迴的深度優先），每個宣告由 `add_command` 檢查，輸出的 `.core` 由 `lee-check` 重新檢查。名稱中 Lee 讀不了的片段改寫（`0` → `_0`）；Lean 的定義是 `abbrev`、`opaque` 維持不透明；inductive 由型別與建構子宣告，Lee 產生的遞迴子型別須與 Lean 的相同（比較時忽略隱式與次數標記：Lean 沒有次數）；Lee prelude 已有的 `Nat`、`Bool`、`Nat.add`… 只比對型別。字串字面值翻成 `String.ofList [Char.ofNat …]`（Lean 4.37 的展開方式）。`Eq.symm`、`congrArg`、`Eq.trans`、`eq_of_heq` 匯入並重新檢查通過；`sorryAx`、`lcProof` 被拒絕
  - [x] Kernel 的投影與 structure eta（`proj S i e`，`.core` 語法同名）：只用於 structure-like 型別（一個建構子、無 index、非遞迴）；`Prop` 的 structure 只能投影出證明；`proj` 在建構子上歸約；定義相等有 structure eta；遞迴子遇到非建構子的 structure 值（非 `Prop`）時先 eta 展開（Lean 的 `toCtorWhenStructure`）。`tests/core/accept/proj.core`、`unit_eta.core`，`tests/core/reject/proj_*.core` 五個。`k_like_type.core` 原本要求 `Type` 中單一建構子型別的遞迴子不在變數上歸約，有了 structure eta 後這是對的（Lean 也接受），改用有 index 的 `EqT` 測 K-like 只用於 `Prop`
  - [x] Universe 比較的指數爆炸：`imax` 化簡把 `imax` 分配到 `max` 時複製子項，七個欄位的 `Applicative.mk._flat_ctor` 就跑不完；改成去重的 `max` 項列表（`tests/core/accept/imax_chain.core`，16 個欄位）
  - [x] 匯入整個 `Init.Prelude`（`lee-lean import Init.Prelude --all`）：新增 1548、與 Lee prelude 相符 237、拒絕 566；拒絕的幾乎都是 `unsafe`／`partial`、編譯器公理（`lcProof`、`sorryAx`…）及依賴它們的宣告，kernel 真正拒絕的只剩 `Nat.mod_lt`（展開 Lean 的 `Nat.mod` 定義，見下一項）。輸出的 `.core` 由 `lee-check` 一秒內重新檢查通過
  - [x] Lee 與 Lean 定義不同的內建：Lean 4.37 的 `Nat.div` 是 `dite (0 < y) (Nat.div.go …)`、`Nat.mod` 經 `Nat.modCore`，與 Lee prelude 的定義不是定義相等，而 Lean 的證明會拆開它們（`Nat.mod_lt`）。`Nat.div`、`Nat.mod`（`RENAME_BUILTINS`）的值與 Lee 的比較，不同時 Lean 的定義以 `Lean.Builtin.Nat.div` 之名宣告，匯入的宣告都改指它。其他內建（`Nat.add`、`Nat.ble`…）Lean 用 `brecOn` 編譯，值也不定義相等，但 Lean 的證明只用到它們在建構子上的歸約，Lee 的定義一樣成立，所以仍以型別認同，保留原生運算。結果：`Init.Prelude` 整個匯入（新增 1989、相符 298、改名 2、拒絕 62，拒絕的全是 `unsafe`／`partial`、編譯器公理與依賴它們的宣告），1.5 秒；輸出由 `lee-check` 2 秒內重新檢查通過（`tests/olean.rs::import_all_of_prelude`）。`.core` 語法加上 `| _root_.c : …`：不在型別命名空間下的建構子（Lean 的 private 建構子）
  - [x] 銜接定理：`lib/Std/LeanNat.lee` 證明 `Lean.Nat.div x y = x / y`、`Lean.Nat.mod x y = x % y`（用 Lean 的 `Nat.div_eq_of_lt_le`、`Nat.mod_add_div` 與 `Std.Arith` 的 `div_mul_le`、`lt_div_mul_add`），以及 Lean 的 `≤`（inductive `Lean.Nat.le`）與 Lee 的 `≤`（`Nat.ble n m = true`）互推（用 Lean 自己的 `Nat.le_of_ble_eq_true`、`Nat.ble_eq_true_of_le`）。`tests/lean/nat_bridge.lee` 把 Lean 的 `Nat.mod_lt`、`Nat.div_le_self` 移到 Lee 的 `%`、`/`、`≤`
  - [x] 匯入 `Init` 的 `Nat`、`List`、`Bool` 引理（v0.9）：`Init.Data.Bool`、`Init.Data.Nat.Basic`、`Init.Data.List.Basic`、`Init.Data.Nat.Lemmas`、`Init.Data.List.Lemmas` 整批匯入（`Init.Data.List.Lemmas`：新增約 12 700、與 Lee 相符 671），輸出由 `lee-check` 重新檢查通過。拒絕的宣告分類：
    - `unsafe`／`partial` 定義、Lee 不接受的公理（`sorryAx`、`lcProof` 等編譯器公理），以及依賴它們的宣告：預期的拒絕
    - Lee kernel 缺的功能：unit-like 型別的定義相等（`Unit.ext`、`PUnit.ext_iff` 的證明是 `rfl`）。已補上（`tc.rs` 的 `def_eq_unit_like`，`tests/core/accept/unit_eta.core`、`tests/core/reject/unit_like_field.core`）
    - 翻譯錯誤：`.core` 輸出把投影裡用到的變數印成 `_`（`print.rs` 的 `uses_bvar0` 沒有走進 `proj`）。已修正
    - Lee 的內建與 Lean 的編譯形式不同（不是錯誤）：`Nat.beq.eq_def` 展開 Lean 用 `brecOn` 編譯的 `Nat.beq`，Lee 的 `Nat.beq` 是 kernel 內建；`Nat.rec_eq_recCompiled` 的 motive 次數為 0
    - 測試：`crates/lee-lean/tests/olean.rs` 的 `import_list_lemmas`（只允許上述兩個拒絕，輸出重新檢查）
  - [x] `Std.LeanList`（v0.9）：Lean 的遞迴定義以 `brecOn` 編譯，與 Lee 的不是定義相等，所以匯入成 `Lean.List.length`、`Lean.List.append`、`Lean.List.map`、`Lean.List.reverse`。`length_eq`、`append_eq`、`map_eq`、`reverse_eq` 以歸納法（用 Lean 自己的 `length_cons` 等方程式）證明兩者相等，再把 Lean 的定理搬到 Lee 的運算上：`length_append'`、`reverse_reverse'`、`length_reverse'`、`length_map'`、`map_append'`。`tests/lean/list_lemmas.lee`
  - [x] `import Lean.…` 讓 Lee 程式直接使用匯入的定理（`import Lean.Init.Data.Nat.Basic`）：`lee-elab` 依賴 `lee-lean`。檔案提到的每個 `Lean.n` 連同依賴由 kernel 檢查後加入環境（掃描原始碼裡的 `Lean.` 名稱，取最長的宣告名稱前綴；匯入 `.lee` 模組後也掃描，所以 `import Std.LeanNat` 的檔案也能寫 `Lean.n`）。Lean 的宣告若與 Lee 同名者相同（定理：型別相同；定義：型別與值定義相等；inductive：型別與建構子都相同）就是 Lee 的那個，`Lean.n` 是它的別名（`Lean.Eq.symm` 即 `Eq.symm`，`Lean.instAddNat` 即 Lee 的 `instAddNat`）；否則以 `Lean.n` 宣告（`Lean.HAdd`、`Lean.Nat.le`、`Lean.Nat.div`）。因為 `Add`、`instAddNat` 相同，Lean 的 `+` 展開後就是 Lee 的，`Lean.Nat.add_comm a b : a + b = b + a` 直接可用。被拒絕的名稱報出最初被拒絕的宣告與原因（`tests/lean/reject_sorry.lee`）。順帶修正：elaborator 的 `whnf_core` 不歸約套用在引數上的投影 `(proj S i x) a`（kernel 會）。測試 `tests/lean/*.lee`（`golden.rs::lean`，沒有 Lean 工具鏈時略過）。尚未：Lean 的 instance 不登記為 Lee 的 instance、Lean 的 structure 不能用 `.1`／欄位語法、`open Lean`
  - [x] 更大的匯入（v0.113）：`Init.Data.Array.Basic`（新增 7981）、`Init.Data.Fin.Basic`（5675）、`Init.Data.Option.Lemmas`（10274）整批匯入，拒絕的只有預期的種類與已知的兩個（`crates/lee-lean/tests/olean.rs::import_array_fin_option`）。`lee-lean` 改在 512 MiB 堆疊的執行緒中執行（`Lean.Data.Json.Basic` 的深層項原本會讓它堆疊溢位），`LEE_LEAN_TRACE=1` 逐一印出正在檢查的宣告
  - [x] kernel 原生計算 `Nat.land`／`lor`／`xor`／`shiftLeft`／`shiftRight`（v0.117）：定義移到 kernel 的 `prelude.core`（`Nat.bitwiseRec f a b` 以 `a + b + 1` 為燃料逐位元計算；位移是乘、除以 `2 ^ b`），`tc.rs` 的 `nat_binop`（elaborator 也用它）在字面量上以 `bignum.rs` 原生計算，`tests.rs` 比對兩者；`rfl`／`decide` 證明大數的位元事實立即完成（`tests/run/bitwise_kernel.lee`）。Lean 匯入時這五個與 `Nat.div` 一樣比對定義，不同就以 `Lean.Builtin.` 改名，所以 Lean 自己的定義與證明照舊；`Lean.Data.Json.Basic` 的 `trailingZeros_lowWord_eq_mod` 談的是 Lean 的 `Nat.land`，仍然要逐步展開，另外處理
  - [ ] Lee kernel 尚缺而 Lean 有的其他功能（nested／mutual inductive 的完整支援等）依匯入的需要補上
  - [ ] 匯入 lean-minilib 的實測（v2.10，Lean 4.37 編譯；251 個模組跑了 122 個，因為每次重新匯入依賴太慢而中止）：Minilib 自己的 8232 個宣告中 3263 個由 kernel 接受，14 個模組全數通過，輸出由 `lee-check` 重新檢查通過（抽查 `Fibonacci` 3393、`Integral` 3861 個宣告）。拒絕的幾乎都是 Minilib 自訂的公理（`Minilib.em`、`Minilib.Real`、`instLinearOrderedFieldReal`、`completeness`）及依賴它們的宣告，這是信任規則，不是錯誤；另有編譯器的 `_unsafe_rec` 輔助定義。待解：
    - `grind` 產生的反射證明（`Lean.Grind.CommRing…`，如 `Minilib.Log.choose_mul_fact._proof_1_11`）讓 kernel 遞迴到堆疊溢位（`BinomLog`、`CLT` 兩個模組崩潰），一個證明撞到步數上限（`NumberTheory.pythag_classification._proof_1_4`）；`--all` 匯入整個 `Init` 時 `Nat.trailingZeros_lowWord_eq_mod` 也溢位。需要 kernel 對這類計算的原生加速或非遞迴的歸約
    - 每次執行都重新匯入全部依賴（一個模組約 3500 個宣告、數分鐘）：需要匯入結果的快取，才能跑完整個函式庫
    - 是否提供選項接受使用者自訂的公理（`lee-check` 有 `--any-axiom`，`lee-lean import` 沒有）
- [x] LSP 第一步（v0.31）：`lee lsp` 在 stdin/stdout 上說 LSP。開檔（`didOpen`）與存檔（`didSave`）時以新的 elaborator 檢查整個檔案（在 1 GB 堆疊的執行緒中，panic 也回報成診斷），把第一個錯誤以 `publishDiagnostics` 送出，檔案通過時送空清單；`didChange` 只記下文字（大檔案每次按鍵都檢查太慢）；`shutdown`／`exit` 照規範，不支援的 request 回 `-32601`。JSON 與 URI 解碼自己寫，`lee` 仍不需外部套件。`crates/lee/tests/lsp.rs` 跑完整的一次對話
- [x] 一個檔案回報多個錯誤（v0.32）：`decls::elab_source_all` 在宣告失敗時記下錯誤、跳過它、繼續下一個宣告（之後用到它的宣告也會失敗）；LSP 用它，`lee check` 仍在第一個錯誤停下
- [x] LSP hover（v0.33）：取游標所在的名稱（含點與下標），以目前文字重新 elaborate 後由 `Elaborator::describe` 解析成全名、印出型別；帶點的名稱（`h.symm`、`xs.map`）找不到時逐次去掉前面的部分再試。只認得全域名稱，區域變數與證明目標還沒有
- [x] LSP 跳到定義（v0.34）：`elab_decl_at` 比較宣告前後的 kernel 宣告群組，把新加入的名稱（含建構子、recursor 等輔助宣告）記到 `State.decl_pos`：檔案與來源宣告的位置；`Elaborator::locate` 解析名稱後查表。kernel 內建的 prelude（如 `Nat.add`）沒有來源位置
- [x] 證明中的目標（v0.40）：LSP 開啟 `Elaborator::record_goals` 後，`run_tac` 在每個 tactic 執行前記下目標（只記最上層檔案，不記匯入的模組；一般編譯不記錄）；hover 在某一行時顯示該行第一個 tactic 之前的目標，游標下若有名稱也一併顯示其型別
- [x] 證明中區域變數的型別（v0.43）：hover 在沒有 tactic 的行上的名稱時，從記錄的目標（該行之前最近的 tactic，或下一個 tactic，例如 `intro` 之後）找出 `名稱 : 型別`；找不到才當作全域名稱
- [x] `def` 本體中區域變數的型別（v0.59）：記錄目標時，`push_scope_local` 也記下每個由項綁定的區域變數（行、名稱、型別，`State.local_log`）；`local_at` 在證明的目標中找不到時，取該行或之前最近的同名綁定。`crates/lee/tests/lsp.rs` 測 `fun` 與 `let` 的變數
- [x] tactic 之後的目標（v0.60）：`run_tac` 在 tactic 成功後把目標記到 `State.after_log`；hover 在 tactic 那一行時，先列執行前的目標，再以 `after:` 列該行最後一個 tactic 執行後的目標
- [x] SMT（z3）作為選用的 oracle（v0.107）：`smt` 把命題連接詞、`Nat` 的 `=`／`≤`／`<`（`+`、`*`、截斷的 `-`、除以常數的 `/`／`%`）與 `Bool` 譯成 SMT-LIB，其他的項當作原子（`Nat` 原子加上 `≥ 0`）；z3 回答 `unsat` 時，目標連同它用到的區域變數成為公理 `<定理>.smt_<k>`，在定理之前宣告，`lee-check` 預設拒絕並列出這些公理（`doc/trust.md`）。測試以 `-- needs: z3` 標記，沒有 z3 時略過。`tests/accept/smt.lee`（非線性、`%`、`Bool`、截斷減法、未解釋的項）、`tests/reject/smt_false.lee`

**驗收**：用 `bv_decide` 證明 32 位元加法器電路等於 `Bits.add`；用分離邏輯證明一個以裸指標實作的鏈結串列。

**驗收完成（v0.106）**：`tests/accept/bv_decide.lee` 的 `add2_32`（另一種進位寫法的 32 位元加法器等於 `Bits.add`，v0.105）；`tests/ffi/sep_list.lee`：`Std.SepRun` 的 `Sep.run` 把 `Std.Sep` 的指令在真實記憶體上執行（位址 `a` 是位元組位址 `8 * a` 的字組，讀寫經 `@[extern_c]` 的 C 函數），以 C 的 `calloc` 建出 `[值, 下一個]` 格子的串列，執行 `Sep.rev_spec` 以分離邏輯證明的同一個 `Sep.rev`，VM 與原生執行檔都印出反轉後的串列。直譯器與 `Exec` 一致是信任的（`doc/trust.md`）

### MT：工具鏈（優先）

目標：`lee` 像 `cargo`、`uv` 一樣好用。一個執行檔、不需要 repo；一個指令做一件事；快；錯誤訊息清楚。

- [x] 一個指令、git 式子指令（v0.128）：`lee new`／`init`／`run`／`check`／`build`／`dump`／`report`／`lsp`／`help`／`version`；`lee.toml` 專案，不給檔案時用專案的主程式，`build` 輸出 `build/NAME`；crate 可發佈到 crates.io
- [x] T1 獨立安裝（v0.129）：`cargo install lee` 之後不需要 repo。標準函式庫（`lib/`）、後端（`compiler/`）、runtime（`runtime/`）嵌入執行檔，第一次用到時展開到 `~/.lee/toolchains/<版本>/`；`LEE_HOME`／`LEE_PATH` 只用來覆寫。`lee env` 印出用到的路徑
- [x] T2 證明快取（v0.130；以定理為單位而不是模組，見 doc/trust.md 規則 4）：原計畫的 模組快取：檢查過的模組存成 `.core`（鍵是原始碼與所有相依模組的雜湊），`import` 時讀快取、只讓 kernel 重新檢查，不再重新 elaborate；`lee clean` 清除。信任不變：快取的項一樣經過 kernel
- [x] T3 `lee test`（v0.131）：專案的 `tests/*.lee`（以及 `src/` 中的 `#eval`、`theorem`）逐檔檢查並執行，以 `-- expect:` 註解比對輸出（golden 測試的機制給使用者用），平行執行、失敗時印差異；`lee test NAME` 篩選
- [x] T4 相依套件（v0.132）：`lee.toml` 的 `[dependencies]`（`path`、`git` 加 `rev`／`tag`），`lee.lock` 鎖定版本，`lee add`／`remove`／`update`／`tree`；git 相依快取在 `~/.lee/git/`；相依套件的模組以套件名稱為前綴匯入
- [x] T5 錯誤訊息（v0.133）：像 rustc 一樣印出原始碼片段與底線，`lee check` 的輸出有顏色（終端機時）；常見錯誤附上建議
- [x] T6 `lee fmt`（v0.134；保守版：只補空白、不改縮排）：格式化（縮排、運算子空白、行寬），`--check` 給 CI 用
- [x] T7 `lee doc`（v0.135）：從 doc comment 產生 HTML（定義、定理與型別），`--open`
- [x] T8 編輯器（v0.136）：VS Code 擴充套件（語法高亮、啟動 `lee lsp`）；LSP 加上 hover 型別、跳到定義、補全
- [x] T9 （v0.137）發佈與安裝：預先編好的執行檔（GitHub Releases，macOS／Linux），`curl … | sh` 安裝腳本，`lee self update`
- [x] T10（v0.138） 套件登錄：`lee publish` 發佈 Lee 套件、`lee search`（先用 git 倉庫當索引）

**驗收**：在沒有 repo 的機器上，`cargo install lee`（或安裝腳本）之後，`lee new demo && cd demo && lee add <git 套件> && lee test && lee build` 都能用；第二次 `lee check` 因為快取而明顯變快。

### MS：標準函式庫（v1.0）

**用 Lee 寫，少量原語用 Rust 與 C。** `lee run` 在 VM（Rust）上執行，`lee build` 產生 C，所以標準函式庫用 Lee 寫才能兩邊都用，也才能寫定理證明它；只有作業系統介面（檔案、行程、時間、環境變數）與需要速度的部分是原語：VM 中用 Rust 實作、原生程式中用 C（`runtime/lee.c`）實作，兩邊行為相同（`tests/run` 同時跑 VM 與原生）。

- [x] 核心型別整理（v0.144）：`Option`、`List`、`Array` 補齊 Lean 的日常 API；`#[a, b]` 陣列字面值
  - [x] 多元組的 `toString`／`repr` 印成 `(a, b, c)`（v0.144）
- [x] 集合（v0.140）：`HashMap`、`HashSet`、`TreeMap`／`TreeSet`（有序，AVL）、`Deque`
- [x] 字串（v0.141）：切割、搜尋、取代、補齊、數字的進位制與解析（浮點數的格式化隨 `Float` 一起做）
- [x] IO 的錯誤與檔案系統（v0.139）：`IO.Error`、`IO.FS`、`Path`、`IO.eprintln`、`IO.exit`、`IO.ofExcept`
- [x] IO 的其餘部分（v0.143）：環境變數、目前目錄、子行程、時間
- [x] 資料格式：JSON（v0.142，`Std.Json`）
- [x] 浮點數 `Float`（v0.143）：IEEE-754 double、小數字面值、數學函數、最短往返的 `toString`
- [x] 文件（v0.146）：每個模組有開頭說明，核心與常用 `Std` 模組（List、String、Array、Option、Float、IO、Char、Nat、HashMap、TreeMap、Deque、Json、Int）的公開函數都有說明（405 行），`lee doc` 顯示；`skills/lee/SKILL.md` 列出 API
- [x] leeda 的需求（v0.145，`leeda/doc/lee-requests.md`）：#7 `let` 綁定依賴被比對的值時，每個分支以建構子代入重新定義該 `let`；#5 只有 `requires`；#1、#2、#8 `IO.Process` 的環境變數、串流輸出（`exec`）、逾時；#4 已可用（字串字面值的 `match`）；#3 非 `partial` 的 `where` 回呼外層要等 M8 的互遞迴，先給出提示改用 `partial def`；#6 動態載入與 #9 WebAssembly 排在 v1.x

### MF：語法凍結（v1.0）

**版本規則（2026-12-24 決定）**：v1.0 之前語法可以隨時修改，該改的要盡早改；v1.0 之後，任何讓既有程式無法通過的語法改動都必須升主版本（v2.0、v3.0…），v1.x 只能增加、不能破壞。所以 v1.0 前要把語法檢視清楚。

- [x] 檢視語法（v0.145–v0.146）：與 Lean 4 不同而容易出錯的地方、不一致的關鍵字、錯誤訊息差的寫法；先修改再凍結
  - 已修（v0.145）：`return if …`／`return match …`、`(← a, ← b)`；`return (← e)` 其實可用
  - 已修（v0.146）：`!` 的運算元優先序改為 40（與 Lean 相同：`!a == b` 是 `!(a == b)`，原本是 `(!a) == b`，兩者都能通過型別檢查而結果不同）；`do` 裡多行的 `else if`；`Type u₁`、`Type (u+1)`、`Type _`；`infixl : 65` 有空白的運算子宣告；`deriving` 在第 1 欄；`fun x y : T => e`；`0o17` 與大寫前綴，進位前綴之後不讀小數與指數；跳脫 `\xHH`、`\u{H…}`，插值字串的 `\{`；`>>=` 是 `Monad.bind`；`let rec` 改為明確的錯誤（v1.x 再加入）；未結束的 `«` 不再讓 lexer panic；小數樣式的錯誤訊息；`show … by decide` 與 `(by decide : T)` 先套用數字預設型別；`Char` 與 `String` 的 `<`／`≤`；`#eval` 用型別的 `Repr`；`ToString (Except ε α)`、`Repr Ordering`
  - 檢視後不改：`show` 是關鍵字（Lean 也是）；比較運算子左結合（Lean 不可結合，Lee 只是多接受）；多個 scrutinee 的 `match` 與 `let` 裡的閉包 `==` 已無法重現
  - 延到 v1.x（只增加）：`let rec`、項中的 `calc`、項中不寫型別的 `have h := e`、預設值參數 `(x : Nat := 0)`、`rw … at *`、`match h : e with`
- [x] 語法規格書 [syntax.md](syntax.md)（v0.146）：
  - 詞法：字元集、識別字、關鍵字、數字與字串字面值、註解、運算子，以及縮排（layout）規則的精確定義
  - 文法：完整寫出（宣告、項、模式、tactic、`do`、巨集與 notation），每條規則附範例；寫法自行選擇（EBNF 或其他更清楚的形式皆可），重點是精確且能對照 parser 驗證
  - 運算子優先序與結合性表
  - 與 parser 一致：規格中的每個範例都放進測試，由 parser 解析；文法與 `crates/lee-syntax/src/parser.rs` 不符即視為錯誤
- [x] 相容性測試（v0.146）：`tests/compat/`（`golden.rs::compat`），v1.0 起檔案凍結，v1.x 必須全部通過；`doc/syntax.md` 的範例由 `golden.rs::syntax_doc` 逐一檢查

### M9：系統程式

- [x] 已知 lambda 的直接呼叫（v0.114，`crates/lee-vm/src/opt.rs`，`dump --ir` 的輸出經過它）：小的非遞迴全域函數內聯（class 方法是 instance 紀錄的投影，`Add.add _ instAddNat x y` 變成 `Nat.add x y`）、beta 歸約、已知建構子上的 `case`；遞迴的高階函數收到已知函數、且遞迴時原樣傳遞時，產生特化的副本（函數的自由變數成為額外參數），裡面的呼叫成為直接呼叫。引數不是原子時以 `let` 綁定，保持嚴格求值的順序與效果。`bench/`：mapfold 0.54→0.38 秒、quicksort 0.52→0.38、json 0.32→0.28；`LEE_NO_OPT=1` 關閉
- [ ] 從 M5 延後：單態化與 unboxing、Perceus 的借用推論與記憶體重用；驗收加上 `bench/` 與 Rust 相比在 $1.5\times$ 以內
  - 試過（未採用）：Perceus 的 reuse（`case` 的 scrutinee 死掉後，同一路徑上配置的建構子重用它的格子）。產生的程式正確，但 mapfold 從 0.38 秒變成 1.83 秒：filter 的重用讓 token 跨過遞迴呼叫、不保留的格子依序回到 free list，之後配置的串列失去空間局部性（指令數少了 7%，週期數多了 5 倍）；其他基準沒有變快。要先改配置器（例如依位址排序的 free list 或 bump 配置區）再試

- [ ] Freestanding 模式、`#[no_alloc]` 子集、自訂 allocator
- [x] 裸指標（v0.108）：`lib/Std/Raw.lee` 的 `Raw.alloc`／`free`／`load64`／`store64`／`load8`／`store8` 是 VM（`vm.rs` 的 `raw`，unsafe Rust 與 libc 的 `calloc`／`free`）與原生 runtime（`lee_Raw_*`）的 primitive，位址是位元組位址的 `Nat`，只拒絕位址 0。`Std.SepRun` 加上 `Sep.rawMem`：分離邏輯證明的程式不必寫 C 就能在機器記憶體上執行。`tests/run/raw_list.lee`（VM 與原生都印出反轉後的串列；超過 64 位元的值取模 $2^{64}$ 存入）
- [x] `unsafe` 標記（v0.111）：`@[unsafe]` 會傳染，使用它的定義（定理除外）必須也標 `@[unsafe]`，或標 `@[trusted]` 擔保自己的使用對所有呼叫者都安全；`Std.Raw` 的操作都是 `@[unsafe]`。`lee report [--json] FILE` 列出檔案在 kernel 之外信任的東西：公理（含 `smt` 產生的）、`@[trusted]`、`@[unsafe]`、primitive、C 函數
- [ ] `volatile`、inline assembly、`repr(C)`、section、linker script
- [x] C FFI（雙向），沿用 ruolean 的作法（`@[extern]` 加上把 C 實作包成共享程式庫載入）：`@[extern_c "sym"] def f (a : UInt32) … : UInt64 := 本體`，證明用本體，執行呼叫 C（使用者擔保兩者一致，列在 [trust.md](trust.md)）。參數與結果限 `UInt8`…`UInt64`、`Bool`，C 層一律是 `uint64_t`，Lee 產生的包裝負責轉換與依寬度取模，所以接受較窄無號型別的 C 函數也能正確呼叫。VM 以 `dlopen`／`dlsym` 呼叫（`lee-vm/src/ffi.rs`，不加外部依賴），`lee run --ffi x.c` 會先把 `.c` 編成共享程式庫；原生後端產生 `lee_ffi_<sym>` 包裝，`lee build --ffi x.c` 把 C 檔交給 cc。`@[export_c "sym"]` 產生 C 可呼叫的 `uint64_t sym(uint64_t…)`（只在原生執行檔）。測試 `tests/ffi/`（`golden.rs::ffi`，VM 與原生都比對輸出；`callback.lee` 是 Lee → C → Lee），`tests/reject/ffi_types.lee`。順帶修正：非字面值的 `String.mk cs` 在原生執行檔裡是建構子而非字串，`splitOn`、`trim`、`map` 會 panic；erasure 改成呼叫 `String.ofList`（`tests/run/string_mk.lee`）
- [x] FFI 的字串、不透明指標與有副作用的 C 函數（v0.10）：`@[extern_c]` 的參數與結果可以是 `String`（C 端是 NUL 結尾的 `const char *`，兩個方向都複製）與 `Ptr`（`lib/core/UInt.lee` 的不透明位址，`Ptr.null`、`isNull`）；結果型別為 `IO T`（`T` 也可以是 `Unit`）時，呼叫是副作用，在動作執行時才發生，可以沒有參數。primitive 名稱改為 `ffi:CODES:sym`（每個參數一個 `n`／`s`，`>`，結果的 `n`／`s`／`u`，`IO` 加 `!`）。VM 在有副作用的呼叫前後清空 Lee 與 C 的輸出緩衝，輸出順序正確。`tests/ffi/effects.lee`（字串、計數器、C 的輸出、`calloc`／`free` 的記憶體）、`tests/reject/ffi_unit.lee`
- [ ] FFI 的結構參數；effect 追蹤 `Alloc` / `Unsafe`（`Ptr` 的使用目前完全由使用者負責）
- [ ] JIT：沿用 ruolean 把 λ_RC IR 降到 Cranelift 的程式（`lower.rs`、`jit.rs`），讓 `lee run` 與後端的不動點測試不必經 C 編譯器。放在 `lee-vm` 之外的 crate，`lee-core`、`lee-check` 仍無外部依賴。不用於 kernel 歸約（否則要擴大信任基礎）
- [x] `requires` / `ensures` 合約語法（v0.7）：`def f xs : T requires h : P ensures Q := 本體`，`Q` 裡的 `result` 是 `f xs`；elaborator 產生定理 `f.spec xs (h : P) : Q₁ ∧ Q₂ …`，證明寫在本體後的 `ensures_by tactics`（定理可以展開 `f`），沒寫時預設展開 `f` 後對每個 `ensures` 試 `rfl`、`decide`、`omega`、`simp`。前置條件不在呼叫端檢查：它們是 `f.spec` 的前提（像 Dafny 的 `requires` 但不強制呼叫者）。`tests/accept/contracts.lee`、`tests/reject/contract_false.lee`
- [x] `.ir` 的形式語意（v0.11）：`compiler/back/Sem.lee` 是用 Lee 寫的大步語意求值器（值：自然數、字串、陣列、建構子、閉包、部分套用的 primitive；`case` 對 `Nat`、`String`、`Array` 的看法與 VM 相同），每個 primitive 由證明看到的程式庫定義計算（`String.extract`、`Nat.land`、`Array.setAux`…）。解析器拆到 `compiler/back/Ir.lee`，後端與求值器共用。golden 測試 `ir_semantics` 要求每個有 `main` 的 `tests/run` 程式，Sem.lee 印出的與 VM 相同（19 個程式），所以 VM 的 primitive 也與它們的規格比對過
- [x] `.ir` 核心的模型語意（v0.17，`lib/Models/Ir.lee`）：`Ir`（變數、全域定義、自然數、`lam`、`app`、`let`、建構子、`case`、primitive）與 `Val`（自然數、建構子、閉包）。`evalN fuel g env e` 對燃料遞迴所以是全函式；`evalN_mono` 證明多給燃料結果不變，所以「某個燃料算出 `v`」的關係 `Eval` 是決定性的（`eval_det`）。`tests/accept/ir_model.lee` 在模型裡跑一個遞迴的全域定義並證明結果唯一。選燃料而不選歸納關係：同一個定義既能 `rfl` 計算，也能拿來證明
- [ ] 證明 `Sem.lee` 的求值在核心子集上與 `Models.Ir` 一致（定理 ② 的起點）
- [x] RISC-V 64 交叉編譯（v0.87）：`lee build --target riscv64`（編譯器 `riscv64-unknown-elf-gcc`，可用 `LEE_TARGET_CC` 換掉；後端本身仍以主機的 `cc` 建置）；newlib 沒有執行緒，執行時期以 `LEE_NO_THREADS` 在主堆疊上執行 `main`，不連結 `-lpthread`。`crates/lee/tests/cross.rs` 把 `tests/run` 的五支程式（含 RV64 模型本身）交叉編譯後在 `spike pk` 上執行，比對 `-- expect:` 行
- [x] QEMU 裸機執行（v0.88）：`runtime/virt/`：`crt.S`（機器模式、設堆疊、開 FPU、清 `.bss`、`gp`，呼叫 `main` 後 `exit`）、`sys.c`（`_write` 到 16550 UART、`_sbrk` 在程式與堆疊之間、`_exit` 寫 test 裝置）、`link.ld`（`0x80000000` 起 512 MiB）。`lee build --target riscv64-virt` 以 `-nostdlib` 連結 newlib 的 `libc`、`libm`、`libgcc`。`cross.rs` 的 `riscv64_programs_boot_on_qemu` 把同樣五支程式在 QEMU 上開機執行（60 秒逾時）

### M10：驗證作業系統（`examples/os`）

- [x] `models/riscv` 第一步（v0.8，`lib/Models/RiscV.lee`，`import Models.RiscV`）：RV32I 的可執行規格（不含 fence 與 CSR）。`decode`（32 位元字 → `Instr`）、`execute`、`step`（`ecall`／`ebreak` 停止，無法解碼的字回報 `illegal`）、`run fuel`；值是 $< 2^{32}$ 的 `Nat`，記憶體是位元組位址到位元組的函數（little-endian）；`x0` 恆為 0（`setReg_zero`）。另有組譯器 `encode` 與 `load`，供測試用。引理：`setReg_same`、`setReg_other`、`execute_addi`、`execute_branch_taken`／`not_taken`。`tests/run/riscv.lee` 在 VM 與原生執行檔上跑三個程式（迴圈、記憶體與符號延伸、`jal`／`jalr` 函數呼叫），並檢查 `decode (encode i) = some i`
- [x] 記憶體與暫存器改成 trie（v0.22，`RiscV.Mem`）：`leaf v` 表示底下每個位址都是 `v`，`node l r` 依位址最低位分支；`Mem.get`、`Mem.set` 走過位址的位元（記憶體 32 層、暫存器 5 層）。`get_set_same`、`get_set_other`（位址都小於 `2 ^ d` 且不同）證明讀寫的語意；`setReg_same`、`setReg_other` 改由它們證明（需要暫存器編號小於 32）。原本是一串閉包，每次讀取都要走過之前所有的寫入
- [x] M 擴充（v0.44）：`Instr.mulop` 與 `MulOp`（`mul`、`mulh`、`mulhsu`、`mulhu`、`div`、`divu`、`rem`、`remu`），編碼與解碼；除以零得全 1（`div`、`divu`）或被除數（`rem`、`remu`），`-2^31 / -1` 得 `-2^31`、餘數 0；定理 `divu_remu`。`Compiler.Rv` 的乘法由重複加法的迴圈改成 `mul`。`tests/run/riscv_m.lee`
- [x] A 擴充（v0.45）：`State.resv` 是 `lr.w` 保留的位址；`sc.w` 只在位址被保留時寫入（`rd` 得 0），否則 `rd` 得 1，兩種情形都清掉保留（定理 `sc_fails`）；`amo` 的 `swap`、`add`、`xor`、`and`、`or`、`min`、`max`、`minu`、`maxu` 讀出舊值寫回運算結果。只有一個 hart，所以不模擬其他 hart 讓保留失效；aq/rl 位元忽略。`tests/run/riscv_a.lee`
- [x] RV64I 的可執行規格（v0.68，`lib/Models/Rv64.lee`）：值是小於 $2^{64}$ 的 `Nat`；`aluW` 在低 32 位元上計算再符號延伸（`sextW`）；解碼 OP-IMM-32（27）與 OP-32（59）、`ld`／`sd`／`lwu`，OP-IMM 的移位量是 6 位元；暫存器與記憶體是函數（未寫的位元組為 0），`step`、`run`、`load`；運算種類、分支條件與編碼器沿用 RV32 模型。`tests/run/rv64.lee`（含 kernel 檢查的解碼與溢位例子）
- [x] RV64 的 M 擴充（v0.69）：`Rv64.mulop`（128 位元乘積的高位、除以零與 $-2^{63}/-1$ 的溢位如規格）、`mulopW`（在低 32 位元上用 RV32 的運算再符號延伸），解碼 OP（`funct7` 1）與 OP-32 的乘除；`divu_remu`
- [x] Sv39（v0.70）：`Rv64.translate s satp va acc user`：`satp` 模式 8 時從根表（頁號 `satp % 2^44`）走三層（`walkLevel`，每層 9 位元的 `vpn`，8 位元組的表項）；表項無效或「可寫不可讀」就失敗；葉節點（R 或 X）檢查權限（`allows`：load 要 R、store 要 W、取指要 X，使用者模式要 U）與超級頁的對齊（`leafAddr`）；位址的 38 到 63 位元須相同（`canonical`）；模式 0 不轉換。`tests/run/sv39.lee`
- [x] 大數字樣式（v0.72）：一欄裡只有數字與變數、且有數字 ≥ 64 時，match 編譯器以 `BEq` 逐一比較（`compile_lit`，與字串、字元的樣式相同），不再把 `384` 當成 384 層 `Nat.succ` 建構子；小的數字與 `k + 1` 照舊以建構子分解，證明不受影響。v0.71 的 `tests/run/smode.lee`（CSR 編號 261…384）因此能經 C 編譯器。`tests/run/big_patterns.lee`
- [x] 監督者模式（v0.71）：`Rv64.Machine` 有 S 模式的 CSR 與 `user` 旗標；`Machine.step` 以 `satp` 轉換取指，`exec` 轉換 load／store 的位址（`memAccess`、在實體位址執行的 `memExec`），分頁錯誤以 12／13／15 trap 並把位址放進 `stval`；`ecall`（使用者 8、監督者 9）、使用者模式的 CSR 指令與 `sret`、未知的 CSR 都 trap；`sret` 回到 `sepc` 並進入使用者模式。`tests/run/smode.lee`：小核心設定 `sepc`、`stvec`、`satp` 後 `sret` 進入使用者程式，使用者的 `ecall` 與寫入核心頁（沒有 U）都回到核心
- [x] RV64 的 A 擴充（v0.73）：`Instr.lr`／`sc`／`amo` 帶 `d`（雙字）旗標，解碼 AMO（47，`funct3` 2 或 3）；`Machine.exec` 經轉換存取，`lr` 記下實體位址（`resv`），`sc` 在保留相符時寫入並回 0、否則回 1，兩者都清除保留；字版本的結果符號延伸（`amoop` 為 64 位元，字版本用 RV32 的運算）。`tests/run/rv64_atomic.lee`
- [x] 計時器與 `sstatus`（v0.74）：`Machine` 多了 `sie`、`spie`、`spp`、`time`、`stimecmp`（`Machine.boot` 給初值）；每步 `time` 加一，`stimecmp ≤ time` 且（使用者模式或 SIE）時以 $2^{63}+5$ trap；trap 把 SIE 存進 SPIE、清掉 SIE、在 SPP 記下來源模式，`sret` 反向恢復；CSR 0x100（`sstatus`）、0x14D（`stimecmp`）、0xC01（`time`）。`tests/run/rv64_timer.lee`：使用者迴圈被計時器打斷；監督者模式在 SIE 關閉時不被打斷
- [x] RV64 的隔離（v0.75）：`write_mem_other`、`read_congr`（`Nat.mod_add_mod`、`wrap_add_wrap`）；`walkLevel` 改寫成沒有 `let` 的 `node`；`Agree P s t`（在 `P` 接受的頁上記憶體相同）、`TablesIn s P va level table`（查詢讀到的每個表項都在 `P` 的頁）；`walkLevel_congr` 以對層數歸納證明、`translate_congr`；`write_agree` 與 `write_isolated`：寫入的位元組都在 `P` 拒絕的頁時，表項在 `P` 頁的位址空間轉換不變、它到達的位元組也不變。`tests/accept/rv64_isolation.lee`
- [x] 隔離接到一步（v0.76）：`step_store`（沒有中斷、取指與資料轉換都成功時，`Machine.step` 的結果是寫入後 `pc + 4`，`time + 1`）；`step_store_isolated`：這一步的儲存位元組都在 `P` 拒絕的頁時，表項與目標位元組在 `P` 頁的位址空間轉換與內容都不變。`tests/accept/rv64_isolation.lee` 以具體的頁歸屬套用
- [x] 載入與 trap 的步（v0.77）：`step_interrupt`、`step_fetch_fault`（算出 trap 步）、`trap_mem`；`step_load` 與 `step_load_isolated`：載入步不改記憶體，且在載入頁上相同的記憶體載入相同的值
- [x] 資料錯誤與 AMO 的步（v0.78）：`step_store_fault`、`step_load_fault`；`amoNew`、`step_amo`、`step_amo_isolated`
- [x] `sc` 的步（v0.79）：`step_sc`、`step_sc_fail`、`step_sc_isolated`
- [x] CSR 的步（v0.80）：`cond_cpu`、`setCsr_cpu`（寫 CSR 不動 hart 狀態）、`csrOp_mem`、`step_csrrw`
- [x] 整段執行（v0.81）：`runFrom`、`run_step_of`、`run_invariant`（對步數歸納）、`agree_trans`、`run_agree`
- [x] 一般指令（v0.82）：`Instr.plain`、`exec_plain`、`execute_plain_mem`、`step_plain`、`step_plain_mem`；至此每一種步（一般、載入、儲存、原子、`sc`、CSR、trap）都有對應的引理
- [x] 每一步的隔離（v0.83）：`SafeWrites P m`（目前的位址空間沒有可寫映射到 `P` 的頁）；`OptAgree`、`optCase`（把 match 包成函式，讓引理保留等式）、`ok_cond`／`ok_opt`／`ok_some`／`ok_mem`／`ok_trap`；`exec_ok` 對每一種指令證明，`step_ok`、`step_agree`；`run_isolated`：`Good` 在每步保持、且 `Good` 蘊含 `SafeWrites` 時，整段執行不改 `P` 的頁
- [x] 與 Spike 比對（v0.84）：`tests/spike/compare.py` 以 `riscv64-unknown-elf-gcc` 組譯、以 `spike --log-commits` 取得每個暫存器最後寫入的值，再產生一支 Lee 程式在模型上跑同樣的指令字，逐一比對；`tests/spike/alu.S` 的 31 個暫存器全部相同（故意拿掉位址暫存器的修正時，比對會報出差異）
- [x] 監督者模式與分頁的比對（v0.85）：`tests/spike/smode.S`，18 個暫存器（含 `scause`、`sepc`、`stval`、`sstatus`）全部相同；`compare.py` 支援 `# entry:`；`crates/lee/tests/spike.rs` 在有 Spike 與 GCC 時於 `cargo test` 中比對
- [ ] RV64：具體核心（切換 `satp` 的排程器）滿足 `Good`；M 模式、外部中斷
- [x] `models/platform` 第一步（v0.20，`lib/Models/Platform.lee`）：在 `Models.RiscV` 外加記憶體對映裝置。`sw` 寫到 `uartAddr`（0x10000000，同 QEMU `virt`）就從 UART 送出低位元組，`lw` 讀 `mtimeAddr`（CLINT 的 `mtime`）得到已執行的步數，其餘指令照 `RiscV.step`。引理 `device_uart`（寫 UART 送出位元組並前進）、`step_isa`（不碰裝置的指令與 ISA 相同）。`tests/run/kernel.lee`：小核心以 `Compiler.Rv` 的組譯器組成，兩個工作各印三次字母並呼叫 `yield`（在自己的堆疊存返回位址與計數器、堆疊指標存進工作表、換另一個工作），輸出 `ABABAB`，再以計時器確認時間前進
- [x] trap 與計時器中斷（v0.23，`Models.Platform`）：機器模式 CSR（`mstatus` 的 MIE／MPIE、`mie` 的 MTIE、`mtvec`、`mscratch`、`mepc`、`mcause`）與 CLINT 的 `mtimecmp`（MMIO）。`RiscV.decode` 不認得的字由平台處理：`csrrw`／`csrrs`／`csrrc` 與立即數版本、`mret`。每一步先看計時器中斷是否到期且開啟（`pending`），是就 trap：`mepc` 存 pc、關中斷、跳到 `mtvec`（`step_pending`；`step_isa` 多了「沒有待處理的中斷」的前提）。`tests/run/preempt.lee`：兩個從不讓出的工作，各印自己的字母與計數，計時器中斷的 handler 經 `mscratch` 騰出 `t0`，把暫存器與 `mepc` 存進工作的 context、換工作、設下一個期限、`mret`；輸出顯示中斷落在字母與數字之間，而兩個計數都連續。`Rv.assemble` 改為輸出機器字，`Rv.Asm.raw` 放 `Instr` 沒有的指令
- [x] 使用者模式（v0.29）：`Csr` 加上目前模式 `user` 與 `mstatus.MPP`（`mppUser`，讀寫第 11、12 位元）。trap 一律以 `trapWith m cause` 進入：`mepc` 存 pc、`MPP` 存目前模式、關中斷、切到機器模式；`mret` 回到 `MPP` 的模式並把 `MPP` 設成使用者。使用者模式下 `ecall` 陷入（cause 8，定理 `step_ecall_user`），CSR 指令與 `mret` 是非法指令（2），裝置存取是 access fault（load 5、store 7），機器模式的中斷一律開啟；機器模式的 `ecall` 仍是平台的關機。`tests/run/usermode.lee`：核心經 `mret` 進入使用者程式，使用者以系統呼叫印 `Hi`，試著寫 `mtvec` 與直接寫 UART 都被擋下（印出 `!2!7`），最後以 exit 系統呼叫結束
- [x] UART 接收與外部中斷（v0.39）：`Machine.inp` 是 UART 已收到的位元組；`lw` 讀 `uartAddr` 取出一個（定理 `device_uart_read`），讀 LSR（`uartLsrAddr`）得到資料就緒與傳送端空的位元；簡化的 PLIC 只有 hart 0 機器模式的 claim／complete 暫存器（`plicClaimAddr`，UART 是來源 10）。`mie.MEIE` 開啟外部中斷，有輸入時以 cause 0x8000000B 陷入，優先於計時器。`Platform.bootWith prog input`。`tests/run/uart_irq.lee`：核心在迴圈中空轉，每個位元組觸發一次中斷，handler claim、讀取、以大寫回顯、complete
- [x] 多個中斷來源與優先權（v0.112，`lib/Models/Plic.lee`）：一個 context 的 PLIC，來源 1..n 各有優先權、pending、enable，context 有門檻；`claim` 給出可服務的來源中優先權最高者（相同時取編號小的），清掉它的 pending 並標為服務中，`complete` 解除。定理 `best_eligible`、`best_max`（每個可服務來源的優先權不超過答案的）、`best_first`（同優先權取最小編號）、`best_none`、`claim_fst`、`claim_served`、`claim_other`、`complete_served`。`tests/run/plic.lee`
- [ ] `models/platform`：virtio；把 `Models.Plic` 接到 `Models.Platform` 的裝置
- [x] 在 QEMU `virt` 開機（v0.86，`tests/qemu/boot.S`）：`-bios none` 從 `0x80000000` 以機器模式開始，16550 UART（`0x10000000`）印字，`mtvec` 的 trap 處理同時處理 CLINT 計時器中斷（`mtimecmp` = `mtime` + 週期，`mie.MTIE`、`mstatus.MIE`）與同步 trap（印 `mcause`，`mepc` + 4），三次中斷後 `ecall`，最後寫 `0x5555` 到 test 裝置（`0x100000`）關機。`crates/lee/tests/qemu.rs` 在有 QEMU 與 GCC 時組譯、開機、比對 `# expect:` 行
- [ ] 在 QEMU 上執行 Lee 編譯出的程式（RISC-V 64 後端）與 RV64 的監督者模式核心
- [x] Sv32 分頁（v0.50，RV32 版的 Sv39，在 `Models.Platform`）：`satp`（0x180，bit 31 開啟分頁，低 22 位元是根頁表的頁號）與 `mtval`（0x343）；user 模式且分頁開啟時 `pagedStep` 先轉換 pc 再取指，load／store／`lr`／`sc`／AMO 的位址也經 `translate`（兩層，第一層可以是 4 MiB 的 superpage；葉節點要有 U 位元與對應的 R／W／X）。轉換失敗以 cause 12（取指）、13（load）、15（store、AMO）陷入，`mtval` 是虛擬位址；轉換到裝置位址仍是 access fault。A／D 位元不模擬，跨頁的存取只轉換第一個位元組。定理 `step_fetch_fault`。`tests/run/paging.lee`：核心建頁表、開分頁、以虛擬位址進入使用者程式，使用者程式讀寫自己的資料頁，再碰未映射的頁（13）或寫自己的程式碼頁（15）
- [x] 行程（v0.51，`tests/run/processes.lee`）：兩個行程執行同一段使用者程式、同一個虛擬位址，各有自己的頁表，資料頁 0x401000 對應到不同的實體頁；`ecall`（a7 = 1）是印字元的系統呼叫；計時器中斷時核心把暫存器存進行程的 context、換 `satp` 與暫存器、重設 `mtimecmp`、`mret`。兩個行程的計數器在同一虛擬位址卻互不干擾
- [x] Lee 寫的裝置驅動在 QEMU 上執行（v0.121，`lib/Os/Virt.lee`）：16550 UART 的輸出（輪詢 LSR 的傳送端空位元）與 CLINT 的 `mtime`，經 `Std.Raw` 存取記憶體對映的暫存器；runtime 的 `Raw` 對齊存取改為單一的 `volatile` 讀寫（CLINT 不接受逐位元組讀取 `mtime`），裸機的 `IO.println` 之後 `fflush`，讓 C 函式庫與 Lee 驅動的輸出依序出現。`tests/virt/mmio.lee` 只在裸機執行，`crates/lee/tests/cross.rs` 在 QEMU 上開機比對輸出
- [x] trap 進入 Lee 的處理函數（v0.122）：`runtime/virt/trap.S` 是機器模式的 trap 入口（存呼叫者保存的暫存器、呼叫 `lee_virt_trap`、`mret`），`sys.c` 的 `lee_virt_timer` 設定 `mtvec` 與 CLINT 的 `mtimecmp`，只在 `wfi` 的前後開啟中斷，所以處理函數不會打斷其他 Lee 程式碼（runtime 不可重入）；每次計時器中斷呼叫程式以 `@[export_c "lee_on_timer"]` 匯出的 Lee 函數，它的結果是到下一次中斷的延遲（0 停止）。`Os.Virt.runTimer`／`tickLog`；`tests/virt/timer.lee` 在 QEMU 上收到 5 次中斷，延遲由 Lee 函數算出
- [x] 使用者模式的工作與 Lee 的排程策略（v0.123）：機制在 C 與組合語言（`runtime/virt/sys.c` 的 `lee_virt_spawn`／`lee_virt_run_user`，`trap.S` 的 `lee_user_trap_entry` 以 `mscratch` 換到核心的 trap 堆疊、存全部暫存器、恢復核心的 `gp`／`tp`；`ecall` a7 = 1 輸出位元組、2 結束；計時器搶占；錯誤殺掉工作並記下 cause；PMP 開放記憶體給使用者模式），策略是 Lee：每次搶占與結束時呼叫程式以 `@[export_c "lee_schedule"]` 匯出的函數。`lib/Os/Sched.lee` 的輪轉策略 `Sched.next` 有定理 `next_alive`（選出的工作一定還活著）。`tests/virt/tasks.lee`：三個以 `Compiler.Rv` 組譯的使用者工作輪流執行、被搶占，第四個執行非法指令被殺（cause 2）
- [x] 系統呼叫由 Lee 決定（v0.124）：`@[export_c]` 的結果可以是數字的 `IO`（C 呼叫時執行）；核心把每個 `ecall` 交給程式匯出的 `lee_syscall(task, num, arg) : IO UInt64`，它自己做輸出並回傳動作（繼續並設定 a0、結束、讓出、殺掉）。`lib/Os/Syscall.lee`：策略 `decide`（1 輸出、2 結束、3 getpid、4 讓出、其他殺掉）、編碼 `Action.code`；`decode_code` 證明 C 端的解碼（`decode` 是 `sys.c` 的 `switch` 的模型）得回原動作，`exit_only` 證明只有 2 號呼叫正常結束工作。`tests/virt/syscalls.lee`：三個工作以 getpid 與讓出輪流印出 `ABCABCABC`，未知呼叫的工作被殺；`tests/ffi/callback.lee` 在主機上測試 `IO` 的匯出
- [ ] 用 Lee 寫的核心（目前機制是 C 與組合語言，排程與系統呼叫的策略是 Lee；下一步：行程的建立、等待與記憶體配置由 Lee 決定，並與 `Os.Spec` 對應），RV64 與 Sv39
- [ ] 簡單檔案系統與 shell
- [x] 抽象規格與隔離 ⓪（v0.52，`lib/Os/Spec.lee`）：每個行程有自己的記憶體與暫存器（`Nat → Nat`），執行中的行程做 `li`／`add`／`load`／`store`，`switch` 換行程。`step_other`、`run_other`：一個時間片（不含 `switch` 的指令串）不改變其他行程；`step_agree`、`run_agree`（非干擾）：兩個系統在行程 `p` 上相同，`p` 執行後仍相同，與其他行程的內容無關。`tests/accept/os_spec.lee`
- [x] 分頁寫入的局部性（v0.54）：`RiscV.write_byte_other`（寫 `n` 個位元組不改其他位元組）、`wrap_lt`、`wrap_of_lt`；`Platform.step_paged_mem`（分頁開啟時，取指與資料位址都轉換成功、且不是裝置的記憶體指令，在實體位址執行）、`store_byte_other`、`step_store_other`（使用者的 store 不改轉換到的實體位元組以外的任何位元組）。`Nat.mod_eq_of_lt` 加入 `Std.Arith`。`tests/accept/paging_store.lee`
- [x] 頁框隔離（v0.56）：`Platform.translate_offset`（以 `keepsOffset` 表示：轉換的結果與虛擬位址有相同的 4 KiB 頁內位移，superpage 亦同）、`frame_ne`、`step_store_frame`（store 的位元組都在自己的實體頁框內時，其他頁框的位元組不變）。`Std.Arith` 加上 `div_unique`、`mod_unique`、`mod_lt`、`mod_mod_of_mul`、`mod_add_mul_left`。順帶修正：`x * k`（`k` 為大字面量）在 kernel 與 elaborator 都會逐一展開乘法而堆疊溢位或超過步數上限（`omega` 證 `a * 4194304 = 4096 * (a * 1024)` 失敗）：kernel 的同字面量 `Nat.rec` 先比較引數；`reduce_nat` 先看非算術的引數，不是字面量就不再正規化另一個；同一個函數的兩個應用若有一對引數明顯不同（不同的字面量、字面量對上沒有值的區域變數）就不再比較其他引數；`omega` 也看 `≠` 假設中的 `/`、`%`。`tests/accept/paging_frames.lee`、`tests/accept/nat_mul_big.lee`、`tests/core/accept/nat_mul_big.core`
- [x] 規格的行程建立與結束（v0.57，`Os.Spec`）：`Proc.alive`、`Sys.next`（下一個行程 id，id 不重複使用：`step_next`）；`spawn r` 建立 id 為 `next` 的子行程（複製父行程的記憶體、暫存器為零），父行程的 `r` 得到子行程 id（`step_spawn`）；`exit` 結束目前的行程（`step_exit`）。`step_other`、`run_other` 改為「已存在的（id 小於 `next`）其他行程不變」；`step_agree`、`run_agree` 多了兩個系統的 `next` 相同的前提：`spawn` 回傳的 id 是行程唯一看得到的全域狀態。`tests/accept/os_spec.lee`
- [x] 位址空間的隔離（v0.58）：`translate` 拆成任意 `satp` 的表格查詢 `walk`（`walk1`、`walk0`，表項位址 `l1Addr`、`l0Addr`）；`RiscV.read_congr`；`walk_congr`（查詢只讀路徑上的兩個表項）、`store_read_other`、`view`（位址空間在 `va` 看到的位元組）與 `store_view_other`／`step_view_other`：留在自己頁框內的 store，不改另一個位址空間在 `va` 看到的內容，只要 `va` 路徑上的表項與資料頁都不在那個頁框。`tests/accept/address_spaces.lee` 以「另一個行程擁有的頁框」表述：store 寫到它不擁有的頁框時，它看到的一切不變
- [x] 把 Sv32 的頁表不相交性連到規格（v0.63，`lib/Os/Refine.lee`）：`Layout` 給每個行程的 `satp` 與每個頁框的擁有者；行程的抽象記憶體 `absMem cpu satp`（`Os.Spec` 的 `Proc.mem`，未對應的位址讀成 0）是它的位址空間看到的內容；`Owns` 表示行程擁有它轉換時讀到的每個頁框（兩層表項與資料頁）。`step_store_isolated`：行程 `p` 在分頁模式下、寫入自己擁有的頁框時，其他擁有自己頁框的行程 `q` 的抽象記憶體不變，也就是 `Os.step_other` 的記憶體部分。`tests/accept/os_refine.lee`
- [x] 擁有權是不變量（v0.64）：`owns_store`：寫入 `p` 的頁框後，其他行程 `q` 的表項沒被寫，查詢結果不變，所以 `Owns` 仍成立；`step_store_owns` 是對應的一步，讓 `step_store_isolated` 在下一步再次適用
- [x] load 與其他指令（v0.65）：記憶體相同的兩個狀態在每個位址空間看到的都相同（`view_of_mem`、`absMem_of_mem`）；分頁模式下的 load（`step_load_isolated`）與不存取記憶體的指令（`Platform.step_paged_plain`、`step_plain_isolated`，`ecall`／`ebreak` 除外）不改任何行程的抽象記憶體
- [x] 原子指令（v0.66）：`WritesOnly s t pa n`（`t` 只在 `pa` 起的 `n` 個位元組與 `s` 不同）；`other_of_writes`：限於 `p` 的一個頁框的寫入，保持其他行程 `q` 的抽象記憶體與 `Owns`。`lr_mem`、`amo_writes`、`sc_writes`（成功或失敗都只寫 `pa` 的字）；`step_mem_isolated` 涵蓋分頁模式下所有存取記憶體的指令
- [x] trap 進入（v0.67）：`other_of_mem`（記憶體相同時每個行程的抽象記憶體與 `Owns` 都不變）、`happens_mem`；`step_pending_mem`（到期的中斷）、`step_fetch_fault_mem`、`step_data_fault_mem`、`step_device_fault_mem`、`step_ecall_mem`：使用者模式下每一種 trap 都不寫記憶體。至此分頁模式下的每一種步驟都有對應的隔離定理
- [ ] 精化 ① 的其餘部分：暫存器（trap 時保存、返回時恢復）與核心的 trap 處理、`satp` 切換（`switch`）；需要以 Lee 或組合語言寫的核心程式
- [ ] 證明實作精化抽象規格 ①：頁表 `map` / `unmap`、trap 進出、系統呼叫
- [ ] inline assembly 的合約以 ISA 規格證明

**驗收**：在 QEMU 上開機進入 shell，執行用 Lee 寫的使用者程式；定理 ⓪、① 通過 §8.5 的標準。

### M11：HLS（`lib/hw`、`compiler/back/hw`）

- [x] `Std.Hw`：`Signal d α`（時鐘域 `d` 不同就是不同的型別；證明中就是 `Nat → α`）、`register`、`mealy`、`Signal.pure`/`map`/`map2`/`sample`；`Hw.counter_spec` 證明計數器在致能恆真時輸出週期數；`counter8` 是 `Bits 8` 上的暫存器加漣波進位加法器（`tests/run/hw.lee`）
- [x] `Std.Rtl`：一位元閘（`inp`、`reg`、`lit`、`not`、`and`、`or`、`xor`）與暫存器組成的 `Circuit`，週期語意 `Circuit.run : Signal d (List Bool)`，SystemVerilog 輸出 `Circuit.verilog` 與測試平台 `Circuit.testbench`；`tests/hw/`：Icarus Verilog 執行輸出的 Verilog，逐週期與 Lee 的模擬相同（計數器、8 位元加法器；Verilator `-Wall` 無警告）。`Rtl.ripple_eval` 證明 `ripple` 產生的閘計算的正是 `Std.Bits` 的漣波進位加法器，`Rtl.adder_correct` 證明 `adder n` 電路的輸出是和與進位：印成 Verilog 的 netlist 本身有證明，只剩印表機與模擬器被信任
- [x] `Std.Hdl`：電路只寫一次，對位元運算的 class `Hdl.Bit β` 泛型（`mux`、`addc`、`add`、`incr`、`muxN`、`eqN`）。在 `Bool` 上執行就是模擬，在 `Rtl.Gate` 上執行就得到 netlist；`Hdl.Design`（輸入寬度、初始狀態、泛型的 `step`）產生 `Rtl.Circuit`。`tests/hw/accum.lee`：8 位元累加器的 `Bool` 執行結果與 Icarus Verilog 執行產生的 Verilog 逐週期相同，Yosys 也能合成
- [x] FIFO（`Std.Fifo`，深度 4、8 位元）：規格是有界佇列 `specStep`；字組層級的控制器（四個槽加計數，pop 時移位）以 `Fifo.step_refines` 證明每個週期都實作佇列，`step_cnt` 證明不變量。位元層級的電路 `Fifo.design` 由 `tests/run/fifo.lee` 逐週期與佇列及控制器比對，`tests/hw/fifo.lee` 與 Icarus Verilog 比對並由 Yosys 合成。尚未證明：位元層級電路等於控制器（目前是測試）
- [x] UART 傳送端（`Std.Uart`，8N1，每位元 4 個時脈）：規格 `txSpec` 是「待送位元與已停留週期」；控制器 `txStep`（busy、位元索引、計數、資料暫存器）以 `tx_refines` 證明每週期實作規格且輸出同一條線，`tx_ok` 證明不變量。位元層級電路 `txDesign` 由 `tests/run/uart_tx.lee` 與規格、控制器逐週期比對（兩個 frame 0xA5、0x3C），`tests/hw/uart_tx.lee` 與 Icarus Verilog 比對並由 Yosys 合成。`tx_refines` 是 40 個 `rfl` 分支，debug 版檢查約 33 秒
- [x] UART 接收端（`rxStep`，在每個位元的第三個週期取樣，取樣停止位元時就結束 frame，所以背靠背的 frame 也接得到）。`Uart.loopback`：對**任意**位元組 `d`，傳送端控制器的線接到接收端，第 39 週期接收端得到 `d` 的 8 個資料位元並標示 valid。證明分成起始位元、8 個位元格、停止位元，以 `link_add` 串接（一次展開 39 個週期會因重複計算而爆炸）。位元層級的 `rxCircuit` 與 `loopCircuit`（TX 接 RX）由 `tests/run/uart_rx.lee` 與控制器比對（5 個 frame），`tests/hw/uart_loop.lee` 與 Icarus Verilog 比對並由 Yosys 合成
- [x] Kernel：`Expr` 節點快取結構雜湊。原本每次查快取都把共享很多的項當樹走一遍（指數時間）；`loopback` 的檢查從 425 秒降到 55 秒
- [x] `Std.HdlSpec`：`Std.Hdl` 的運算子在 `Bool` 上的意義以 `Nat` 證明（`val`：位元串列的值，最低位在前）。`mux_spec`、`muxN_spec`（等於 `if s then a else b`）、`addc_spec`（和的位元加上進位輸出等於 `val xs + val ys + c`）、`add_spec`、`incr_spec`、`eqN_spec`（`eqN xs ys = true ↔ xs = ys`），長度相同為前提（`tests/accept/hdl_spec.lee`）。同一份定義在 `Rtl.Gate` 上產生 netlist，`tests/hw` 以模擬比對兩者；netlist 等於 `Bool` 執行的證明見下一項
- [x] RV32 多週期 CPU（v0.18，`lib/Std/Cpu.lee`）：每條指令四個週期（取指、讀暫存器、執行、寫回），階段之間的暫存器讓閘樹保持小（閘是樹、不共用子式，單週期的寫法會讓 netlist 爆量）。支援 lui、auipc、jal、jalr、六種分支、addi/slti/sltiu/xori/ori/andi、add/sub/slt/sltu/xor/or/and、ecall（停機）；暫存器 x0–x15；程式是電路內的 ROM。`tests/run/cpu.lee`：迴圈、呼叫與返回、有號與無號比較的程式，`Bool` 模擬停機時 16 個暫存器與 pc 都等於 `Models.RiscV.run`。`tests/hw/cpu.lee`：6 MB 的 Verilog，Icarus 逐週期與 `Bool` 執行相同，Yosys 合成約 26 秒。v0.24 加上 shift（`shifter`：五級，每級依 shamt 的一個位元移 `2^k` 位；`sra` 以符號位元填補）與 `lw`／`sw`（16 個字的資料 RAM，與 ROM 分開，以位址第 2–5 位元定址；位元組與半字存取會停機），比對擴充到 shift 與記憶體，Verilog 14 MB、Yosys 約 90 秒。尚未做：位元組與半字存取、證明符合 ISA（M12）
- [ ] 記憶體區塊；編譯器把一般的 Lee 函數（`Bits`、`Signal`）lowering 到 `Rtl.Circuit`（目前用 `Std.Hdl` 的嵌入式寫法）；證明泛型設計在 `Gate` 上的求值等於在 `Bool` 上的執行
- [ ] 硬體子集檢查與錯誤訊息
- [x] `.rtl` 檔案格式（v0.120，`lib/Std/RtlText.lee`）：`Rtl.Circuit` 的 s-expression 文字（`(circuit NIN (reg INIT GATE)… (out GATE)…)`，`;` 註解），`print` 與 `parse`。token 層的來回是定理：`parse_print : parseToks (toks c) = some c`（`parse_emit` 對閘歸納，parser 的燃料是 token 數，`len_emit` 證明它夠用）；文字與 token 之間（`lex`、`Tok.text`）由 `tests/run/rtl_text.lee` 測試：counter、adder 印出再讀回相同，手寫的 netlist 讀入後模擬，錯誤的文字得到 `none`
- [ ] HLS：迴圈排程、管線化、展開
- [x] VM 與 Verilog 模擬器逐週期比對測試（`cargo test` 的 `hw`，用 Icarus Verilog；沒有 `iverilog` 時略過）
- [x] Yosys 合成進入測試：`hw` 測試先以 `check -assert` 檢查（沒有驅動的導線、多重驅動、組合迴路），再 `synth`（沒有 `yosys` 時略過）。4 位元計數器合成為 11 個 cell（含 4 個同步重置正反器），8 位元加法器 44 個 cell

**驗收**：UART、FIFO、RV32I 單週期 CPU 合成成功，且通過與軟體模擬的比對；證明 UART 與 FIFO 符合規格。

### M12：驗證 CPU（`examples/cpu`）

- [ ] 先證明 M11 的 RV32I CPU 符合 ISA 規格（練習抽象函數的寫法）。v0.125 起步：`lib/Std/CpuSpec.lee` 證明 `Std.Cpu` 執行階段的電路在 `Bool` 上對任意 32 位元運算元符合 `Models.RiscV`：加法 `add_spec32`、減法 `sub_spec`（`a + ~b + 1`，`val_notN`）、無號比較 `ltu_spec`（進位取反，即 `sltu`／`bltu`／`bgeu`）、符號位元 `top_bit`；v0.126 加上有號比較 `lt_spec`（即 `slt`／`blt`／`bge`，先要 kernel 不再對大偏移量的 `Nat.ble`／`Nat.mod` 逐一展開 `succ`）；v0.127 加上邏輯運算 `val_xorN`／`val_orN`／`val_andN`（等於 `Nat.xor`／`lor`／`land`；`lib/Std/NatBits.lee` 把 prelude 以燃料定義的 `Nat.bitwiseRec` 拆出最低位元：`bitwise_low`）。尚未、shifter、解碼、整個 `step`
- [ ] RV64IMA + Zicsr + S 模式 + Sv39 的管線化 CPU（作業系統需要這些功能）
- [ ] 證明定理 ③：CPU 在指令退出時符合 `models/riscv`（Burch–Dill flushing）
- [ ] 周邊電路（UART、CLINT、PLIC）證明符合 `models/platform`
- [ ] 上 FPGA

**驗收**：定理 ③ 通過 §8.5 的標準；CPU 在 FPGA 上通過 riscv-tests 與 riscv-arch-test。

### Capstone：端到端定理

- [ ] 用 `lib/logic/refine` 的組合定理，把 ① ② ③ 接成 $\mathit{cpu}(\mathrm{compile}(\mathit{os})) \models \Phi$
- [ ] 在 M12 的 CPU（FPGA）上執行 M10 的作業系統

**驗收**：`lee-check --show` 印出端到端定理，除了 ②、④ 與模型符合真實硬體這幾個明列的假設外，沒有其他公理。

### M13：AI

- [x] `Std.Int`（v0.12）：整數 `ofNat n | negSucc n`，運算都經過 `subNatNat a b`（a − b），所以整數的定律化成 `posPart`、`negPart` 上的線性等式，由 `omega` 證明：加法交換群（`add_comm`、`add_assoc`、`add_left_neg`、`neg_neg`）、全序（`le_total`、`le_antisymm`、`add_le_add_right`）、`mul_comm`、`mul_one`、`mul_zero`；`#eval` 印成 `-5`。`tests/accept/int.lee`、`tests/run/int.lee`
- [x] `Int` 的乘法結合律與分配律（v0.14）：`Int.mul_assoc`、`mul_add`、`add_mul`。證明把假設乘開（展開式由 `ring` 證明），再由 `omega` 把單項式當原子做線性組合
- [x] `Tensor α [d₀, …, dₙ]` 在編譯期檢查形狀（v0.13，`lib/Std/Tensor.lee`）：`Vec α n` 是長度寫在型別裡的歸納族（模式比對不需要長度的證明），`Matrix α m n`，`Tensor α s` 是對形狀 `s` 遞迴的 `@[reducible]` 型別函數。`Vec.map`／`zipWith`／`dot`／`fromList`／`ofList`、`Matrix.transpose`／`mulVec`／`mul`／`identity`、`Tensor.map`／`zipWith`／`fill`／`flatten`；定理 `map_id`、`map_map`、`zipWith_comm`、`Tensor.map_id`。`tests/run/mlp.lee`：整數權重的兩層感知器算出 XOR；`tests/reject/tensor_shape.lee`：內維不合的矩陣乘法被型別檢查拒絕
- [x] 自動微分（v0.15，`lib/Std/AD.lee`）：整數運算式的符號微分 `deriv`（程式轉換）、前向模式（對偶數 `fwd`）與反向模式（伴隨量的 backprop `back`／`grad`）；定理 `fwd_val`、`fwd_dot`、`back_spec`、`grad_spec`：兩種模式在每一點都算出符號導數（反向模式的證明用到 `Int` 的環定律）。`tests/run/ad.lee` 以梯度方向的整數步長把 `y = wx + b` 擬合到 `w = 3, b = 2`。`Std.Int` 加上運算子形式的定律（`Int.add_assoc'`、`mul_add'`、`neg_mul'`…）
- [x] 矩陣運算式的反向模式自動微分（v0.119，`lib/Std/TensorAD.lee`）：`TExpr m n` 是形狀寫在型別裡的 `m × n` 矩陣運算式（參數、常數、加減、矩陣乘法、逐項乘積、轉置、`relu`），`grad` 以伴隨矩陣反向傳播（`c = a b` 時 $\bar a \mathrel{+}= \bar c\, b^\top$、$\bar b \mathrel{+}= a^\top \bar c$）求所有參數的梯度；`numGrad` 是中央差分。`tests/run/tensor_ad.lee`：平方誤差的梯度等於中央差分（線性與兩層 `relu` 網路），梯度下降擬合出 `y = 3x + 2`
- [ ] 以編譯器轉換對一般 Lee 函數微分；`TensorAD` 與 `Std.AD` 的對應定理（每個元素的梯度等於純量運算式的梯度）
- [ ] MLIR（linalg → GPU）後端
- [ ] 用 HLS 設計 systolic array 加速器
- [x] 範例：MLP 訓練（v0.110）：`lib/Std/Nn.lee` 以定點數（256 = 1）在形狀寫在型別裡的張量上實作全連接層的前向、反向傳播（`Dense.backward` 給出 $dy\,x^\top$、$dy$、$W^\top dy$）與梯度下降；`tests/run/mlp_train.lee` 的 2-4-1 ReLU 網路 40 個 epoch 學會 XOR（VM 與原生相同）。`Std.Int` 加上 `Int.divNat`
- [ ] 範例：小型 Transformer 訓練

### M14：驗證後端

把端到端定理中的假設 ② 和 ④ 換成證明（學 Rattle 的 verified backend）：

- [x] RISC-V 後端的第一版（v0.19，`lib/Compiler/Rv.lee`）：把 `Models.Ir` 的核心（變數、全域定義、`lam`、`app`、`let`、建構子、`case`、`add`/`sub`/`mul`/`beq`）編成 RV32I。自然數 `n` 存成 `2n+1`（`case` 用最低位分辨數字與指標，零是 `1`、`succ` 的欄位是 `w-2`），建構子是堆積上的 `[2 tag+1, arity, 欄位…]`，閉包是 `[程式位址, 捕捉的值…]`（閉包轉換時計算自由變數），變數都在 frame pointer 下方的堆疊槽；`mul` 是迴圈。帶標籤的組合語言 `Asm` 由兩趟組譯解析，分支一律寫成反向分支加 `jal`，所以沒有距離限制。`tests/run/rv.lee`：遞迴、串列、閉包、柯里化、`fib`、`map` 七個程式在 `Models.RiscV` 上的結果與 `evalN` 相同。`Models.RiscV` 的記憶體是閉包鏈，每次取指都走過所有寫入，所以測試程式要小（`fib 10` 要 6 分鐘；v0.22 改成 trie 之後 17 秒）
- [x] 真正的 `.ir` 走 RISC-V 後端（v0.25，`compiler/back/RvRun.lee`）：讀 `lee dump --ir` 的輸出，把定義翻成 `Models.Ir` 的核心（多參數函數柯里化、`erased` 當 0、`Nat.add`／`sub`／`mul`／`beq`／`decEq` 包成小函數；用到字串或其他 primitive 的定義成為會停住的項），以 `Compiler.Rv` 編譯，在 `Models.RiscV` 上執行 `result` 並印出。golden 測試 `rv_backend`：`tests/run` 中有 `-- rv:` 的程式，RISC-V 上的結果與 VM 印的相同（`tests/run/rv_ir.lee`：串列、`map`、`foldl`、structure、`Option`、閉包、`==` 與 type class，經過核心函式庫）。`Rv.lee` 對 `Models.Ir` 的名稱一律寫全名，避免與 `compiler/back/Ir.lee` 的 `Ir` 衝突
- [ ] 證明定理 ②：`Compiler.Rv` 保持 `Models.Ir` 的語意（可以先證一個簡單、不做最佳化的後端，像 Rattle 的 bootstrap backend）
- [ ] 硬體後端：`.rtl` → Verilog 的子集語意，證明定理 ④（參考 Kôika）
- [ ] HLS 排程保持語意

## 12. 從 Rattle / AnTT 學到的事

| 學到的事 | 在 Lee 的落實 |
|---|---|
| Rattle 由 AnTT 直譯一個小編譯器來自舉 | §5：Rust 只寫前端、kernel、VM；後端只用 Lee 寫一次 |
| 主 kernel 之外有 proved kernel 與不連結 elaborator 的 `antt-core` | `lee-check` 只依賴 `lee-core`，永久保留 |
| Elaborator 才決定「文字代表哪個定理」，沒有人能驗證這一步 | `lee-check --show NAME` 印出陳述與公理 |
| 31 次錯誤接受中有 21 次來自快取 | §9 的快取規則 |
| 32 位元計數器溢位可以證出 ⊥ | `overflow-checks = true`、`u64` 計數器 |
| 為 AI 作者設計：只接受唯一解、tactic 是項、錯誤是資料、提供 skill | §2 原則 4；M2 的 JSON 診斷；`skills/` |
| 定義預設不展開，以宣告為單位快取，平行檢查 | §2 原則 5 |
| Kernel 只看 eliminator，不做終止性檢查 | §2 原則 3、M2 的 match 編譯 |
| Mathlib 以翻譯證明項的方式匯入 | M8 的 Lean 匯入 |
| 證明針對有形式語意的 MIR，後端證明保持語意 | M9 的 `.ir` 語意、§8 |
| 有可執行的 x86 / Linux 形式模型 | `models/riscv` |
| `requires` / `ensures` 讓系統程式容易上手 | §6.1 |
| 以對抗方式測試：植入錯誤、隨機測試、AI 攻擊 | §13 |

刻意**不學**的部分：cubical 型別論（Lee 的目標不在 univalence，`Prop` 加上證明無關性更適合 erasure）；把程式語言和證明語言分成兩個（Lee 是一個語言）。

## 13. 測試策略

| 類型 | 內容 |
|---|---|
| Kernel accept/reject | 每條型別規則都要有正例與反例 |
| 定律測試 | 隨機產生項，檢查 conversion 是等價關係、在代換下穩定、計算保持型別 |
| Mutation testing | 故意在 kernel 植入錯誤，統計測試的偵測率 |
| Golden | `.lee` → `.core` / `.ir` / `.rtl` / 執行輸出 |
| 往返 | 三種文字格式解析後再印出，結果不變 |
| 決定性 | 不同 `-j` 下輸出逐位元相同 |
| 交叉驗證 | Rust kernel 與 Lee kernel 判斷一致；VM 與原生執行結果一致；軟體與 Verilator 逐週期一致 |
| 記憶體 | 所有原生測試在 ASan 下再跑一次 |
| 效能 | `bench/` 與 Rust 對照；記錄編譯時間 |
| 對抗 | 定期讓 AI agent 嘗試讓 `lee-check` 接受 ⊥，結果記在 `doc/soundness.md` |

## 14. 風險與對策

| 風險 | 對策 |
|---|---|
| 範圍極大（語言、證明、OS、硬體、AI） | 不做完整自舉；每個里程碑都要有可展示的成果，難的部分可以延後 |
| VM 太慢，S1 跑不完 | M3 就做效能測試；必要時改進 VM（例如 bytecode 的 superinstruction） |
| Elaborator 過度複雜 | 只做 pattern unification，不猜測；寧可要求使用者多寫標註 |
| Kernel 有 soundness 漏洞 | 兩個獨立實作、定律測試、mutation testing、對抗測試、漏洞紀錄 |
| 快取造成錯誤接受 | §9 的快取規則；正式驗證用空快取 |
| 硬體子集太受限 | 先求能寫出 UART、FIFO、CPU；HLS 排程之後再加強 |
| 驗證的工作量遠大於寫程式 | 先證明小而關鍵的部分（頁表、trap、CPU 退出點）；決策程序（`bv_decide`、`omega`）負責繁瑣的部分；規格寫成可執行程式，先測試再證明；讓 AI 協助寫證明 |
| 依賴外部工具（Verilator、Yosys、QEMU） | 只當作測試與合成工具；Lee 自己的輸出是文字格式，不綁定工具版本 |

## 15. 參考

| 名稱 | 參考重點 |
|---|---|
| [Rattle / AnTT](https://github.com/anthropics/rattle) | 自舉方式、雙 kernel、信任基礎、為 AI 設計的 elaborator、x86 形式模型 |
| Lean 4 | 語法、λ_RC、stage0 |
| Idris 2 | QTT、erasure |
| Koka | Perceus、FBIP、algebraic effects |
| ATS | 線性型別加依賴型別，速度可達 C 等級 |
| F\* / Low\* | 經過驗證的程式碼輸出成 C |
| seL4、CertiKOS | 經過驗證的作業系統核心 |
| Clash | 以 Haskell 函數描述同步電路 |
| Kami、Kôika | 在 Coq 中設計與驗證硬體 |
| Bluespec、Chisel | 高階硬體描述語言 |
| Vitis HLS | 迴圈排程、管線化的 HLS |
| CIRCT | MLIR 上的硬體編譯基礎設施 |
| Sail RISC-V | 形式化的 RISC-V ISA 規格 |
| CompCert、CakeML | 經過驗證的編譯器後端 |
| CakeML + Silver、Kami | 從 ISA 到電路的端到端驗證 |
| Lean `bv_decide` | bit-blasting 加 LRAT 證書檢查 |
| Dex | 有型別的陣列與自動微分 |

- R. Atkey, *Syntax and Semantics of Quantitative Type Theory*, LICS 2018.
- E. Brady, *Idris 2: Quantitative Type Theory in Practice*, ECOOP 2021.
- A. Reinking et al., *Perceus: Garbage Free Reference Counting with Reuse*, PLDI 2021.
- S. Ullrich, L. de Moura, *Counting Immutable Beans*, IFL 2019.
- D. Gratzer et al., *Controlling unfolding in type theory*, MSCS 2025.
- T. Bourgeat et al., *The Essence of Bluespec: A Core Language for Rule-Based Hardware Design*, PLDI 2020.
- C. Baaij, *Digital Circuits in CλaSH*, 2015.
- G. Klein et al., *seL4: Formal Verification of an OS Kernel*, SOSP 2009.
- J. Burch, D. Dill, *Automatic Verification of Pipelined Microprocessor Control*, CAV 1994.
- X. Leroy, *Formal Verification of a Realistic Compiler*, CACM 2009.
- A. Lööw et al., *Verified Compilation on a Verified Processor*, PLDI 2019.
- J. Choi et al., *Kami: A Platform for High-Level Parametric Hardware Specification and Its Modular Verification*, ICFP 2017.
