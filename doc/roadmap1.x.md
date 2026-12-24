# Lee v1.x 路線圖

v1.0 是好用、穩定的語言與工具鏈（見 [roadmap.md](roadmap.md) 的 MT、MS、MF）。v1.x 把 v1.0 前延後的主題做完：系統程式、驗證作業系統、硬體與 CPU、端到端定理、AI、驗證後端，以及 Lee 寫的 tactic。

本規劃隨時可以修改：做的過程中發現順序不對、某一項太大或不值得，就直接改這份文件（在[修改紀錄](#修改紀錄)記一行）。

## 規則

- **v1.x 只增加、不破壞**：v1.0 能通過的程式，在每個 v1.x 都要通過（MF 的相容性測試集）。需要破壞相容的語法改動留到 v2.0，先記在[留給 v2.0](#留給-v20)。
- 新語法可以加，但不能改變既有程式的意義；新關鍵字只能是 contextual（在既有程式中仍可當名稱）。
- 標準函式庫只增加；要淘汰的名稱先標 `@[deprecated]`，到 v2.0 才移除。
- 每一版照舊：roadmap 加一行、`skills/lee/SKILL.md`、完整測試、commit、push、`cargo publish`、推 tag 建 GitHub release。
- 修補版（v1.x.y）只修 bug，不加功能。
- 證明相關的里程碑，驗收沿用 roadmap.md §8.5：`lee-check --show` 列出的公理只有明列的假設。

## 總覽

```mermaid
flowchart LR
  V10[v1.0] --> V11[v1.1 效能]
  V10 --> V12[v1.2 證明工具]
  V12 --> V13[v1.3 小型數學系統]
  V11 --> V14[v1.4 系統程式]
  V14 --> V15[v1.5 Lee 寫的核心]
  V12 --> V16[v1.6 驗證作業系統]
  V15 --> V16
  V10 --> V17[v1.7 HLS]
  V17 --> V18[v1.8 驗證 CPU]
  V12 --> V18
  V12 --> V19[v1.9 驗證後端]
  V16 --> V110[v1.10 端到端]
  V18 --> V110
  V19 --> V110
  V11 --> V111[v1.11 MLIR 後端]
  V111 --> V112[v1.12 神經網路套件]
  V17 --> V112
  V12 --> V113[v1.13 Lee 寫的 tactic]
  V110 --> V114[v1.14 收尾]
  V112 --> V114
  V113 --> V114
```

| 版本 | 主題 | 來自 roadmap.md |
|---|---|---|
| v1.1 | 效能：單態化、unboxing、Perceus 重用、JIT | M9 |
| v1.2 | 證明工具：`syntax` 宣告、完整 Presburger、匯入 Lean 證明 | M8 |
| v1.3 | 小型數學系統：邏輯、代數、幾何、微積分、測度，各兩套公理化體系 | 新增 |
| v1.4 | 系統程式：freestanding、`volatile`、inline assembly、FFI 結構、effect | M9 |
| v1.5 | Lee 寫的核心：在 QEMU 開機進入 shell | M10 |
| v1.6 | 驗證作業系統：定理 ⓪、① | M10 |
| v1.7 | HLS 交給 leeda；Lee 只做 leeda 需要的語言與工具鏈改動 | M11 |
| v1.8 | 驗證 CPU 交給 leeda；Lee 提供穩定的 `Models.RiscV` | M12 |
| v1.9 | 驗證後端：定理 ②、④ | M14 |
| v1.10 | 端到端定理（Capstone） | Capstone |
| v1.11 | MLIR 後端：浮點張量、自動微分、CPU 與 GPU | M13 |
| v1.12 | 神經網路套件：CNN、Transformer、GPT、Diffusion | M13 |
| v1.13 | Lee 寫的 tactic 與巨集 | M6 |
| v1.14 | 收尾：文件、效能、相容性總檢 | — |

版本號只表示順序；彼此獨立的主題（例如 v1.7 與 v1.2）可以交錯進行，完成時再依完成順序編號。每個主題通常需要好幾個 v1.x 小版本（v1.1 可能是 v1.1、v1.1.x 加上幾個中間版），表中的編號是目標，不是一版一個。

## v1.1：效能

v1.0 的 `lee run` 與 `lee build` 是正確優先。這一版讓原生程式接近 Rust。

- [ ] 單態化：泛型函數依型別引數複製，讓 `Nat`、`UInt64` 等不經過 box
- [ ] Unboxing：`UInt8`…`UInt64`、`Float`、`Char` 與只有一個欄位的結構在 IR 中不配置（`Float` 在 v0.143 是 `⟨toBits : Nat⟩`，多數 double 的位元超過 2⁶²，原生程式中每個值都配置大數，是浮點運算最需要改的地方）
  - [x] v1.1.0：只有一個欄位、非遞迴、沒有 index 的歸納型別在執行時就是那個欄位（`Char`、`UInt*`、`Float` 的外殼與 newtype），`Char` 不再配置
  - [x] v1.1.1：建構子中的證明與型別欄位不存（`Decidable` 是標籤，比較不再配置；只有一個資料欄位加上證明的結構也 unboxed）；IR 最佳化加上 case of case、`let` 外提；Float 的位元直接由物件配置器配置（floats 0.96→0.27 秒）
  - [ ] `Float` 的位元本身仍是 `Nat`：需要有型別的程式碼產生（double 放在暫存器）
- 試過（未採用，v1.1.1）：尾遞迴模建構子（TRMC：`map`、`filter` 寫成迴圈，經 `dst` 指標填欄位）。結果正確、堆疊固定，但 mapfold 從 0.32 秒變成 0.69 秒：filter 邊走邊釋放、邊配置，保留的格子間隔一格，串列在記憶體中散開；遞迴版先釋放全部再反向配置，輸出連續。與 M9 的 reuse 是同一個問題：鏈結串列的速度取決於格子在記憶體中的順序
- [ ] Perceus 的借用推論（參數只讀時不增減參考計數）與記憶體重用。roadmap.md M9 記錄過一次失敗的 reuse（filter 讓 token 跨過遞迴呼叫）：這次要在重用前判斷 token 會不會活過呼叫
- [ ] JIT：沿用 ruolean 把 λ_RC IR 降到 Cranelift 的程式，`lee run` 不必經 C 編譯器；放在獨立 crate，`lee-core`、`lee-check` 仍無外部依賴
- [x] `bench/`：與 Rust 版本比較的基準測試，加進 CI（只記錄、不讓 CI 失敗）：v1.1.1，`ci.yml` 的 `bench` job 把結果寫進 job summary
- [x] v1.1.0 其他：8 位元組的物件標頭、`lee build` 使用 `-flto`、最後一個參考的建構子就地拆開（`lee_free_shell`）、只有一個方法的類別的 instance 換成方法本身、十進位字面值的 Clinger 快速路徑；新增 `bench/floats.lee`

**驗收**：`bench/` 中的程式與 Rust 相比在 $1.5\times$ 以內；完整測試的時間不增加。

## v1.2：證明工具

- [x] `syntax` 宣告：使用者定義新的語法類別（目前只有 `macro` 與 `notation`）：v1.2.0，`declare_syntax_cat`、`syntax`（含優先序與左遞迴）、`macro_rules`（`term` 類別的模式，`$x`、`$x:c`）；`doc/syntax.md` 3.13、`tests/run/syntax_cat.lee`
- [ ] 完整的 Presburger：`omega` 的 dark shadow 與係數不是 ±1 時的消去（Omega test 的 σ 技巧）
  - 現況（v1.2 檢查）：v0.93 的 branch and bound、gcd 矛盾（`omega_mod`）與等式消去（`omega_elim`）已能證明 Pugh 論文的例子（有理解、無整數解，`tests/accept/omega_pugh.lee`）；dark shadow 留給無界變數的情形
- [ ] 匯入 Lean 證明項：沿用 ruolean 讀 `.olean`，翻成 `.core`，由 Lee 的 kernel 重新檢查（Lee 不信任 Lean）；需要時補上 kernel 的 nested／mutual inductive
- [x] 證明快取的跨專案共用（`~/.lee/cache` 已是全域；加上統計與清理策略）：`lee cache stats`、`lee cache prune [--days N]`（命中時更新檔案時間，依最後使用時間清理）

**驗收**：匯入一份 Lean 標準函式庫的子集（例如 `Nat` 的基本定理）並通過 `lee-check`。

## v1.3：小型數學系統

用幾套小型的數學系統檢驗 Lee 的證明能力與正確性；不做 Mathlib 那樣的大型函式庫。參考作者的 minimath（`/Users/Shared/ccc/project/muse/lean/minimath`，Lean 4、不依賴 Mathlib，約 5500 行）：每個領域用**兩套不同的公理化體系**處理同一主題，並證明兩者相通，所以兩套互相檢查。放在 `examples/math/`（或獨立套件），每個系統都要通過 `lee check` 與 `lee-check`，且 `lee report` 列出的公理只有該體系的公理。

- [ ] 先備：`Std.Rat`（有理數，分子分母互質的正規形）與序域的引理（加減乘除、序的相容性、絕對值、`min`／`max`）；`omega`／`ring` 對 `Int` 與 `Rat` 夠用（不夠就補，這正是檢驗的目的）
- [ ] 邏輯：Hilbert 式公理系統與 Gentzen 自然演繹；可靠性、演繹定理、一致性，兩套互相轉換；命題邏輯的完備性
- [ ] 代數：傳統群公理與只用「除法」的公理（D1–D3），兩種定義互推；環的基本性質
- [ ] 幾何：Tarski 公理與 Hilbert 公理；兩套各證畢氏定理（或其中一部分）
- [ ] 微積分：ε–δ 極限（Weierstrass）與序列式極限（Heine／柯西），兩者等價；極限的四則運算、唯一性、連續；以數列定義導數
- [ ] 測度：σ-代數與 Daniell 積分，兩者的對應
- [ ] 每個領域一份中文說明（數學背景與程式對照），與 minimath 相同的形式
- [ ] 記錄移植中遇到的證明工具不足（tactic、自動化、錯誤訊息），在 v1.3 內修正或列入後續版本

**驗收**：五個領域、十套體系都通過 `lee check` 與獨立檢查器 `lee-check`；每個領域兩套體系的對應定理都證出來；`lee report` 沒有多出的公理。

## v1.4：系統程式

- [ ] Freestanding 模式：不連結 libc、`#[no_alloc]` 子集（編譯期檢查不配置）、自訂 allocator
- [ ] `volatile` 存取、inline assembly、`repr(C)`、section、linker script
- [ ] FFI 的結構參數
- [ ] effect 追蹤：`Alloc`、`Unsafe`（`Ptr` 的使用不再完全由使用者負責）
- [ ] 在 QEMU 上執行 Lee 編譯出的 RISC-V 64 程式（freestanding，沒有 newlib）

**驗收**：一個不連結 libc 的 Lee 程式在 QEMU `virt` 上印出字並結束。

## v1.5：Lee 寫的核心

目前（v0.124）核心的機制是 C 與組合語言，只有排程與系統呼叫的策略是 Lee。

- [ ] 行程的建立、等待、結束與記憶體配置由 Lee 決定
- [ ] RV64 與 Sv39：切換 `satp` 的排程器
- [ ] `models/platform`：virtio（區塊裝置），把 `Models.Plic` 接到 `Models.Platform`
- [ ] 簡單的檔案系統（在 virtio 區塊裝置上）
- [ ] shell：讀一行、執行使用者程式、`ls`、`cat`

**驗收**：在 QEMU 上開機進入 shell，執行一個用 Lee 寫的使用者程式。

## v1.6：驗證作業系統

- [ ] 精化 ① 的其餘部分：暫存器在 trap 時保存、返回時恢復；`satp` 切換對應 `Os.Spec` 的 `switch`
- [ ] 證明實作精化抽象規格 ①：頁表 `map`／`unmap`、trap 進出、系統呼叫
- [ ] RV64：v1.5 的核心滿足 `Good`；M 模式、外部中斷
- [ ] inline assembly 的合約以 ISA 規格證明

**驗收**：定理 ⓪、① 通過 §8.5 的標準。

## v1.7：HLS（交給 leeda）

**硬體設計流程由 [leeda](https://github.com/ccc2027/leeda) 負責（2026-12-24 決定）**：Lee 寫的 HDL、RTL 模擬、合成到閘級網表、yosys 輸出與等價檢查、FPGA（iCE40／nextpnr）與 ASIC（sky130／OpenROAD）流程都在 leeda。原則是一項功能只在一邊做；若在 Lee 這邊做明顯更順（例如需要改編譯器或核心函式庫、或 Lee 自己的驗證需要它），兩邊都做也可以。這一版只做 leeda 需要、而必須改 Lee 本身才能做到的部分：

- [ ] leeda 的需求清單（`leeda/doc/lee-requests.md`）：屬於語言或工具鏈的項目在 Lee 做，做完通知 leeda 移除 workaround
- [ ] 若 leeda 需要「一般 Lee 函數 lowering 到電路」（真正的 HLS）而必須改編譯器，再在這裡做；否則由 leeda 以函式庫完成

**驗收**：leeda 的需求清單中屬於 Lee 的項目都已完成或排入版本。

## v1.8：驗證 CPU（交給 leeda）

**RISC-V CPU 這個硬體交給 leeda（2026-12-24 決定）**；RISC-V 當作編譯目標與平台（`lee build --target riscv64`、`RvRun.lee`、ISA 模型 `Models.RiscV`、在 QEMU 上跑的作業系統）留在 Lee。leeda 用 Lee 寫，`import` Lee 的 `Models.RiscV` 敘述並證明定理 ③，CPU 與它的證明放在同一處。下列各項在 leeda 的 roadmap 中完成：

- M11 的 RV32I CPU 完整符合 `Models.RiscV`；RV64IMA + Zicsr + S 模式 + Sv39 的管線化 CPU
- 定理 ③：CPU 在指令退出時符合 ISA 模型（Burch–Dill flushing）
- 周邊電路（UART、CLINT、PLIC）符合 `models/platform`
- 上 FPGA，通過 riscv-tests 與 riscv-arch-test

Lee 這邊只做：

- [ ] `Models.RiscV` 與 `models/platform` 成為穩定、可被外部套件 `import` 的 API（leeda 以 `lee add` 相依）
- [ ] leeda 證明定理 ③ 時需要的 Lee 改動（證明工具、效能），依 leeda 的需求清單處理

既有的 `Std.Cpu`、`CpuSpec`、`Hdl` 留在 Lee，當作證明能力的範例與回歸測試，不再擴充。

**驗收**：leeda 的定理 ③ 以 Lee 的 `Models.RiscV` 敘述並通過 §8.5。

## v1.9：驗證後端

把端到端定理的假設 ②、④ 換成證明。

- [ ] 證明 `Sem.lee` 的求值在核心子集上與 `Models.Ir` 一致
- [ ] 定理 ②：`Compiler.Rv` 保持 `Models.Ir` 的語意（先證不做最佳化的後端）
- [ ] 定理 ④：`.rtl` → Verilog 子集的語意保持（參考 Kôika）
- [ ] HLS 排程保持語意

**驗收**：定理 ②、④ 通過 §8.5。

## v1.10：端到端定理

- [ ] 用 `lib/logic/refine` 的組合定理把 ①②③ 接成 $\mathit{cpu}(\mathrm{compile}(\mathit{os})) \models \Phi$；定理 ③ 來自 leeda（以 `lee add leeda` 相依）
- [ ] 在 leeda 的 CPU（FPGA）上執行 v1.5 的作業系統

**驗收**：`lee-check --show` 印出端到端定理，除了「模型符合真實硬體」這類明列的假設外沒有其他公理。

## v1.11：MLIR 後端

神經網路需要浮點運算、大型張量與 GPU；現有的 C 後端與定點數（`Std.Nn`）只適合小例子。這一版讓張量程式經 MLIR 編譯到 CPU 與 GPU。

- [ ] 浮點張量 `Tensor Float [d₀, …]`（形狀仍寫在型別裡），儲存是連續的記憶體，不是巢狀串列
- [ ] 張量運算的 IR：逐項運算、broadcast、`matmul`、reduce、reshape／transpose、卷積、gather／scatter
- [ ] 對一般 Lee 函數的自動微分（編譯器轉換，前向與反向模式）；`TensorAD` 與 `Std.AD` 的對應定理
- [ ] MLIR 後端：張量 IR 降到 `linalg`／`tensor`／`arith`，再經 MLIR 的 pass 到 CPU（LLVM）與 GPU（`gpu` dialect：CUDA、Metal 或 Vulkan，視機器而定）
- [ ] 執行時期：裝置記憶體、主機與裝置間的傳輸、與 C 後端的程式互相呼叫
- [ ] 沒有 MLIR 時退回 C 後端（慢，但結果相同）；測試比對兩者的輸出（浮點容許誤差）
- [ ] 基準測試：矩陣乘法、卷積與 PyTorch（CPU／GPU）相比

**驗收**：一個 MLP 在 MLIR 後端（CPU 與 GPU）與 C 後端上訓練出相同的結果（誤差內）；`matmul` 在 GPU 上的速度與 PyTorch 同級。

## v1.12：神經網路套件

`Std.Nn` 擴充成完整的套件（可以是獨立的 `lee` 套件，以 `lee add` 使用），模型的形狀錯誤在編譯期報出。

- [ ] 層：Linear、Conv1d／Conv2d、池化、Embedding、LayerNorm／BatchNorm／GroupNorm、Dropout、注意力（multi-head、causal mask）、殘差
- [ ] 激活與損失：ReLU、GELU、SiLU、softmax、cross-entropy、MSE
- [ ] 最佳化器：SGD（momentum）、Adam／AdamW；學習率排程；梯度裁剪
- [ ] 資料：資料集與 batch、隨機打亂、讀取 MNIST 等常見格式；權重的儲存與載入（safetensors）
- [ ] 模型與範例，每個都能訓練並收斂：
  - [ ] CNN：MNIST 分類（LeNet）、CIFAR-10（小型 ResNet）
  - [ ] Transformer：序列到序列的小任務
  - [ ] GPT：字元級語言模型（nanoGPT 規模）訓練與文字生成（取樣、temperature、top-k）
  - [ ] Diffusion：在 MNIST 上的 DDPM（U-Net、noise schedule、取樣）
- [ ] 推論：載入預先訓練的權重（例如 GPT-2 small）並產生文字，結果與參考實作相同
- [ ] 用 HLS（v1.7）設計 systolic array 加速器，執行矩陣乘法
- [ ] 證明：層的形狀正確（型別已保證）；梯度的正確性（自動微分對應定理）；選幾個運算子（softmax、LayerNorm）證明數值性質

**驗收**：上面四個範例在 GPU 上訓練並達到參考實作的準確率或 loss；GPT-2 small 推論與參考實作輸出相同的 token。

## v1.13：Lee 寫的 tactic 與巨集

不做完整自舉（2026-12-23 決定）；只讓使用者用 Lee 擴充證明工具。

- [ ] tactic 的 API：讀目標、建立 metavariable、呼叫既有 tactic
- [ ] 用 Lee 寫的 tactic 由 VM 執行；產生的證明照舊由 kernel 檢查，所以不影響信任
- [ ] 把一兩個 Rust 寫的 tactic 改寫成 Lee，作為範例與測試
- [ ] 巨集可以執行 Lee 程式（elaboration 期的計算）

**驗收**：`ring` 或 `omega` 的一部分用 Lee 寫，在函式庫中與 Rust 版本結果相同。

## v1.14：收尾

- [ ] 文件：語言教學、標準函式庫參考（`lee doc`）、證明教學
- [ ] 相容性總檢：v1.0 的相容性測試集與所有 v1.x 的範例
- [ ] 整理[留給 v2.0](#留給-v20)，決定 v2.0 的範圍

## 留給 v2.0

v1.x 期間發現、但會破壞相容的語法或函式庫改動記在這裡，不在 v1.x 做。

（目前沒有）

## 修改紀錄

| 日期 | 改動 |
|---|---|
| 2026-12-24 | 初版：v1.1–v1.12，來自 roadmap.md 延到 v1.x 的 M6、M8 未完成項、M9–M14 與 Capstone |
| 2026-12-24 | AI 擴大成兩版（使用者要求）：v1.10 MLIR 後端（浮點張量、自動微分、CPU 與 GPU），v1.11 完整的神經網路套件（CNN、Transformer、GPT、Diffusion）；tactic 改為 v1.12，收尾改為 v1.13 |
| 2026-12-24 | 新增 v1.3 小型數學系統（使用者要求，參考 minimath：邏輯、代數、幾何、微積分、測度各兩套體系）；原 v1.3 起的版本號各加一 |
| 2026-12-24 | 硬體流程交給 leeda（使用者：leeda 已做的功能 Lee 不重做；若 Lee 這邊做更順手，兩邊都做也可以，沒有必要就只做一邊）：v1.7 改為只處理 leeda 對 Lee 的需求，v1.8 的 FPGA 步驟用 leeda |
| 2026-12-24 | RISC-V CPU 硬體交給 leeda（使用者同意）：v1.8 的 CPU、周邊、FPGA 與定理 ③ 在 leeda 做；RISC-V 當編譯目標、ISA 模型、作業系統與 v1.10 端到端定理留在 Lee |
| 2026-12-25 | v1.1.0 的量測：list 為主的程式（mapfold、quicksort）瓶頸是鏈結串列的記憶體存取，不經融合（fusion）或改用陣列，$1.5\times$ 的驗收在這兩項上達不到；$1.5\times$ 仍是目標，`bench/README.md` 逐版記錄每項與 Rust 的比值；v1.1 的其他項目完成時不以這兩項為阻擋 |
| 2026-12-25 | v1.1 先發布 v1.1.0、v1.1.1（表頭、unboxing、證明欄位、IR 化簡）；單態化、Float 放進暫存器、借用推論與 JIT（Cranelift 是新的外部相依，下載前要先問使用者）留到 v1.x 完成後的效能階段，先做 v1.2 |
