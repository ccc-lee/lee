# Rue 路線圖

> Rue 是一個依賴型別的函數式語言，目標是**能證明（類似 Lean）、執行速度和 Rust 一樣**，可以寫系統程式、應用程式與 AI 程式。
> 第一版編譯器用 Rust 撰寫，最終以 Rue 自舉 (self-hosting)。

## 目錄

- [1. 目標](#1-目標)
- [2. 設計原則](#2-設計原則)
- [3. 架構總覽](#3-架構總覽)
- [4. 專案目錄規劃](#4-專案目錄規劃)
- [5. 自舉策略](#5-自舉策略)
- [6. 里程碑](#6-里程碑)
- [7. 測試策略](#7-測試策略)
- [8. 風險與對策](#8-風險與對策)
- [9. 參考語言與文獻](#9-參考語言與文獻)

---

## 1. 目標

| 面向 | 目標 |
|---|---|
| 證明 | 依賴型別、歸納型別、tactics、SMT 自動證明，小而可信的 kernel |
| 效能 | 不用 GC；證明與型別在執行期**零成本**；資料不強制裝箱；與 Rust 相比在 $1.5\times$ 以內 |
| 系統 | 線性型別（對應 ownership）、`unsafe`、裸指標、`repr(C)`、C FFI |
| AI | 以型別檢查 tensor 形狀、編譯期自動微分、GPU 後端 |
| 自舉 | Rust 只是跳板；自舉後只需 C 編譯器即可重建 |

暫定語法（之後仍可能調整）：

```rue
inductive Vec (α : Type) : Nat → Type where
  | nil  : Vec α 0
  | cons : α → Vec α n → Vec α (n + 1)

-- n 標成 0 次：只在編譯期存在，執行期被刪除
def head {0 n : Nat} (v : Vec α (n + 1)) : α :=
  match v with
  | cons x _ => x

-- buf 是線性的（1 次），編譯器可以原地修改
def push (1 buf : Buffer) (x : u8) : Buffer := ...

partial def serve (s : Socket) : IO Unit := ...   -- 允許不終止，但不能當證明
```

## 2. 設計原則

1. **Quantitative Type Theory (QTT) 是核心。** 每個綁定都帶有使用次數 $\sigma \in \{0, 1, \omega\}$：
   - $0$：只在編譯期存在（證明、型別、索引），編譯後刪除；
   - $1$：線性，恰好使用一次，對應 Rust 的 move 語意，允許原地更新；
   - $\omega$：不限次數，一般的共享值。

   型別判斷寫作 $\Gamma \vdash t \overset{\sigma}{:} A$。**`.core` 格式從第一天起就在綁定上記錄次數**，即使早期 kernel 尚未檢查，日後也不必改動格式。
2. **小而可信的 kernel**（De Bruijn 準則）。Elaborator、tactics、最佳化器都可以很複雜，只有 kernel 需要被信任。
3. **不用 GC**：Perceus 精確參考計數、FBIP 記憶體重用、借用推論，熱點路徑再用線性型別完全省掉 RC。
4. **資料表示由使用者掌控**：scalar 不裝箱、struct 攤平、單態化、niche 最佳化。
5. **終止性分級**：`def` 必須證明會終止，可以出現在型別與證明中；`partial def` 可以不終止，但在 kernel 眼中是不透明常數。
6. **在 Rue 內做 metaprogramming**：tactics、巨集都用 Rue 撰寫（Lean 4 的做法）。

## 3. 架構總覽

```mermaid
flowchart LR
  SRC[".rue 原始碼"] --> PARSE[Parser]
  PARSE --> ELAB["Elaborator<br/>隱式參數 / unification / match / tactics"]
  ELAB --> CORE[(".core<br/>核心項")]
  CORE --> KERNEL["Kernel<br/>型別檢查"]
  CORE --> ERASE["Erasure<br/>刪除 0 次的項"]
  ERASE --> MONO["單態化 + Unboxing"]
  MONO --> IR[(".ir<br/>λ_RC")]
  IR --> RC["Perceus / Borrow / Reuse"]
  RC --> CGEN["C 後端"]
  CGEN --> CC["cc + runtime"] --> BIN[執行檔]
  RC -.未來.-> LLVM["LLVM / Cranelift / MLIR"]
```

兩個**文字格式的交換點**是整個專案的骨幹：

| 格式 | 位置 | 用途 |
|---|---|---|
| `.core` | Elaboration 之後 | kernel 輸入、模組快取、Rust kernel 獨立驗證、自舉比對 |
| `.ir` | Lowering 之後 | 後端輸入、除錯、自舉比對 |

兩者都要有**正規化的文字表示**（同樣的輸入必須產生逐位元相同的輸出），自舉時才能拿來 diff。

關於 pattern matching：`match` 會產生兩種形式。給 kernel 的版本編譯成 recursor（eliminator），保證可信度；給後端的版本保留 case tree，保證效率。這是 Lean 的做法。

## 4. 專案目錄規劃

```text
rue/
├── Cargo.toml            # Rust workspace（stage 0）
├── crates/
│   ├── rue-syntax/       # lexer、parser、AST、錯誤訊息
│   ├── rue-core/         # 核心項、.core 讀寫、kernel（長期保留）
│   ├── rue-elab/         # name resolution、elaborator、unification、match 編譯
│   ├── rue-lower/        # erasure、單態化、λ_RC、Perceus
│   ├── rue-codegen-c/    # .ir → C
│   └── ruec/             # 命令列驅動程式
├── runtime/              # C runtime：物件標頭、RC、配置器、IO
├── lib/                  # 標準函式庫（.rue）
├── compiler/             # 用 Rue 寫的編譯器（stage 1 之後）
├── stage0/               # 自舉後提交的 C 原始碼
├── tests/                # 依階段分類的測試（.rue + 預期輸出）
├── bench/                # 與 Rust / C 對照的效能測試
└── doc/
```

Rust 程式碼要寫成**容易翻譯成 Rue** 的風格：以 `enum` + `match` + 純函數為主，用 arena + index 取代交錯的 `&'a mut`，避免繁複的 trait 體系；一個 Rust 模組對應一個未來的 Rue 模組。

## 5. 自舉策略

### 5.1 自舉子集

寫編譯器**不需要**證明、tactics、tensor。用 Rue 寫的編譯器只能使用下列「自舉子集」，Rust 版編譯器 `c0` 也只需要完整支援這個子集：

- 歸納型別、pattern matching、遞迴、`partial def`
- 參數多型、隱式參數（簡單的 unification）
- `u8/u32/u64/i64/bool/char`、`String`、`Array`（FBIP 原地更新）、`HashMap`
- `Result` 錯誤處理、檔案與命令列 IO
- 模組系統

依賴型別的進階功能（QTT 檢查、tactics、SMT……）在**自舉之後**由 Rue 版編譯器實作。

唯一的例外是 **kernel**：它從一開始就支援完整的依賴型別論，因為它很小，而且會永久保留。

### 5.2 逐段替換

```mermaid
flowchart LR
  subgraph R["Rust（c0）"]
    RP[Parser] --> RE[Elaborator] --> RK[Kernel]
    RE --> RL[Lowering] --> RC[C 後端]
  end
  subgraph U["Rue（c1）"]
    UP[Parser] --> UE[Elaborator] --> UL[Lowering] --> UC[C 後端]
  end
  UE -. ".core" .-> RK
  UE -. ".core" .-> RL
  UL -. ".ir" .-> RC
```

每次只替換一個階段，新舊兩版對同一組測試產生的 `.core` / `.ir` 必須相同。

### 5.3 不動點

| 階段 | 動作 | 驗收 |
|---|---|---|
| S0 | 用 Rust 建置 `c0` | 通過子集測試 |
| S1 | `c0` 編譯 `compiler/`，得到 `c1` | 通過全部測試 |
| S2 | `c1` 編譯 `compiler/`，得到 `c2` | 通過全部測試 |
| S3 | `c2` 編譯 `compiler/`，得到 `c3` | `c2` 與 `c3` 產生的 C **逐位元相同** |

達到不動點後，把 `c2` 產生的 C 提交到 `stage0/`。從此只要有 C 編譯器就能重建 Rue，不再依賴 Rust 或舊版 Rue。

### 5.4 Rust kernel 永久保留

自舉後主要的 kernel 改用 Rue 撰寫，但 `rue-core` 的 Rust kernel 會作為**獨立驗證器** (`ruec check foo.core`) 保留下來。兩個由不同語言、不同程式碼寫成的 kernel 都接受同一個證明，可以大幅提高可信度，也能防範編譯器自我欺騙的 trusting-trust 問題。

## 6. 里程碑

```mermaid
flowchart LR
  M0[M0 骨架] --> M1[M1 Kernel] --> M2[M2 前端] --> M3[M3 後端] --> M4[M4 標準庫]
  M4 --> M5[M5 自舉]
  M5 --> M6[M6 QTT 與依賴型別]
  M6 --> M7[M7 證明]
  M6 --> M8[M8 系統程式]
  M6 --> M9[M9 AI]
```

M0–M4 用 Rust（stage 0），M5 之後用 Rue。

### M0：專案骨架

- [ ] Cargo workspace 與各 crate 空殼
- [ ] `ruec` CLI：`ruec build`、`ruec run`、`ruec check`、`ruec dump --core/--ir`
- [ ] 測試框架：`tests/**/*.rue` 搭配 `// expect:` 註解，自動比對輸出
- [ ] CI：`cargo test`、`cargo clippy`、`cargo fmt --check`

**驗收**：`cargo test` 可以跑過一個空白測試範例。

### M1：核心演算與 Kernel（`rue-core`）

- [ ] 核心項：變數（de Bruijn index）、`Sort u`、Π、λ、application、`let`、常數，綁定上帶有 $\sigma \in \{0,1,\omega\}$
- [ ] Universe 層級（含 universe 多型）
- [ ] 歸納型別的宣告、正性檢查 (positivity)，自動產生 recursor 與計算規則
- [ ] NbE（normalization by evaluation）與定義等價 (definitional equality) 判定，包含 η
- [ ] `.core` 文字格式：解析器與正規化印出器
- [ ] 手寫的 `.core` 測試：`Nat`、`Vec`、`Eq`，以及加法結合律的證明

**驗收**：kernel 接受正確的證明、拒絕錯誤的證明；`.core` 讀進再印出，結果與原檔相同。

### M2：前端（`rue-syntax`、`rue-elab`）

- [ ] Lexer、parser（以縮排或 `:=` 為主的 Lean 風格語法），錯誤訊息要附位置
- [ ] 名稱解析與模組
- [ ] 雙向型別推導 (bidirectional elaboration)
- [ ] Metavariable 與 pattern unification，處理隱式參數 `{x : A}`
- [ ] `match`：編譯成 kernel 用的 recursor，另外保留 case tree
- [ ] 結構遞迴的終止性檢查；`partial def`
- [ ] `structure`（record）與欄位存取

**驗收**：`Vec`、`List.map`、`Nat` 加法結合律都可以用 `.rue` 寫出，並通過 kernel 檢查。

### M3：後端（`rue-lower`、`rue-codegen-c`、`runtime/`）

- [ ] Erasure：刪除 $\sigma = 0$ 的項與所有型別
- [ ] 單態化，scalar 型別不裝箱
- [ ] λ_RC IR 與 `.ir` 文字格式
- [ ] Perceus：精確插入 `inc`/`dec`
- [ ] 借用推論 (borrow inference)
- [ ] Reuse 分析：refcount 為 1 時重用記憶體（FBIP）
- [ ] C 程式碼產生
- [ ] C runtime：物件標頭、RC、配置器、panic、基本 IO

**驗收**：`bench/` 中 `map`、`fold`、binary tree、quicksort 等測試與對應的 Rust 版本相比，執行時間在 $1.5\times$ 以內，記憶體沒有洩漏（以 ASan / valgrind 檢查）。

### M4：標準函式庫與自舉子集

- [ ] `lib/`：`Option`、`Result`、`List`、`Array`、`String`、`Char`、`HashMap`、`IO`、`FS`、`Process`
- [ ] 字串格式化、`Ord`/`Eq`/`Hash` 等 type class（或 instance 解析）
- [ ] 用 Rue 寫一個小型範例：JSON parser，或一個 Lisp 直譯器

**驗收**：用 Rue 寫的 JSON parser 正確，而且速度接近 Rust 版（`serde_json` 的非 SIMD 路徑）。

### M5：自舉（`compiler/`）

- [ ] 依序以 Rue 改寫：parser → elaborator → lowering → C 後端
- [ ] 每換掉一段，就用全部測試比對 `.core` / `.ir`
- [ ] 達成 S3 不動點
- [ ] 提交 `stage0/*.c`，建立更新流程（`make stage0`）
- [ ] Rust 版除了 kernel 以外全部退役

**驗收**：$c_2 \equiv c_3$；記錄 $T_{c_2} / T_{c_0}$（Rue 版編譯器與 Rust 版編譯同一份原始碼的時間比），目標 $\le 1.5$。

### M6：QTT 與完整依賴型別

- [ ] Kernel 檢查次數 $\sigma$（Rust kernel 與 Rue kernel 同步加入）
- [ ] 線性型別的使用者語法與錯誤訊息
- [ ] Well-founded 遞迴
- [ ] 依賴型別的 pattern matching（含 inaccessible pattern）
- [ ] 型別類別 (type class) 完整化

### M7：證明

- [ ] 以 Rue 撰寫的 metaprogramming API 與 tactic 框架
- [ ] 常用 tactics：`intro`、`apply`、`exact`、`rw`、`simp`、`induction`、`cases`
- [ ] Refinement 語法 `{x : T // P x}` 與 SMT（Z3 / cvc5）後端，以證書或 oracle 形式接入
- [ ] LSP：互動顯示證明目標

### M8：系統程式

- [ ] `unsafe` 區塊、裸指標、`repr(C)`、對齊
- [ ] C FFI（雙向）
- [ ] Algebraic effects，或以 effect row 追蹤 `IO`/`Alloc`/`Unsafe`
- [ ] 不依賴 runtime 的 `no_std` 模式
- [ ] LLVM 或 Cranelift 後端

### M9：AI

- [ ] `Tensor α [d₀, …, dₙ]`，在編譯期檢查形狀
- [ ] 以編譯器轉換實作的自動微分（前向與反向）
- [ ] MLIR（linalg → GPU）後端
- [ ] 範例：MLP、小型 Transformer 訓練

## 7. 測試策略

| 類型 | 內容 |
|---|---|
| Kernel 測試 | 正例必須接受、反例必須拒絕（每一條型別規則都要有反例） |
| Golden 測試 | `.rue` → `.core` / `.ir` / 執行輸出，與存檔結果比對 |
| 往返測試 | `.core`、`.ir` 解析後再印出，結果不變 |
| 交叉驗證 | Rust kernel 與 Rue kernel 對同一批 `.core` 判斷一致 |
| 記憶體 | 所有執行測試都在 ASan 下再跑一次，確認沒有洩漏或 use-after-free |
| 效能 | `bench/` 與 Rust 對照，結果記錄在 `doc/bench.md` |

## 8. 風險與對策

| 風險 | 對策 |
|---|---|
| 範圍過大 | 嚴守自舉子集；M5 之前不做 tactics、SMT、tensor |
| Elaborator 複雜度爆炸 | 先做 pattern unification，不追求完整的高階 unification |
| 依賴型別檢查很慢 | NbE、hash-consing、`.core` 模組快取 |
| RC 效能不如預期 | 盡早建立 benchmark（M3），用 reuse、borrow、線性型別逐步改善 |
| 兩套編譯器不同步 | 透過 `.core` / `.ir` 比對來逐段替換，不平行開發兩套完整編譯器 |
| 自舉鏈斷裂 | 提交 `stage0/*.c`，只依賴 C 編譯器 |

## 9. 參考語言與文獻

| 名稱 | 參考重點 |
|---|---|
| Lean 4 | Elaborator、tactics、λ_RC、stage0 自舉流程 |
| Idris 2 | QTT、erasure |
| ATS | 線性型別加依賴型別，速度可達 C 等級 |
| F\* / Low\* | 經驗證的程式碼輸出為 C（HACL\*） |
| Koka | Perceus、FBIP、algebraic effects |
| Verus / Creusot | 驗證 Rust 風格的系統程式 |
| Dex | 有型別的陣列與自動微分 |
| nanoda | 以 Rust 撰寫的 Lean 外部型別檢查器 |

- R. Atkey, *Syntax and Semantics of Quantitative Type Theory*, LICS 2018.
- E. Brady, *Idris 2: Quantitative Type Theory in Practice*, ECOOP 2021.
- A. Reinking, N. Xie, L. de Moura, D. Leijen, *Perceus: Garbage Free Reference Counting with Reuse*, PLDI 2021.
- S. Ullrich, L. de Moura, *Counting Immutable Beans: Reference Counting Optimized for Purely Functional Programming*, IFL 2019.
- A. Abel, *Normalization by Evaluation: Dependent Types and Impredicativity*, 2013.
- L. de Moura, S. Ullrich, *The Lean 4 Theorem Prover and Programming Language*, CADE 2021.
