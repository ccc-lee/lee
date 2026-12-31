# Lee v1.x 路線圖

v1.0 是好用、穩定的語言與工具鏈（見 [roadmap.md](roadmap.md) 的 MT、MS、MF）。v1.x 把 v1.0 前延後的主題做完，證明能力與標準函式庫優先：標準函式庫、證明能力（含 Lee 寫的 tactic）、系統程式、硬體與 CPU、驗證後端、AI。作業系統與端到端定理交給 [leeos](#作業系統交給-leeos)。作業系統與端到端定理交給 [leeos](#作業系統交給-leeos)。

本規劃隨時可以修改：做的過程中發現順序不對、某一項太大或不值得，就直接改這份文件（在[修改紀錄](#修改紀錄)記一行）。

> **v1.x 在 v1.4.17 結束（2026-12-26）。** 使用者決定數學優先、直接升到 v2.x（「就做吧，直接升到 v2.x」「要改什麼都可以，在 v2.x 把數學證明都搞定」）。下面仍未勾選的 v1.x 項目全部移到 v2.x，排在[留給 v2.0](#留給-v20)的數學項目之後，依序處理：v1.5 的證明能力（併入數學）、v1.2 的 Presburger 與 Lean 證明匯入、v1.1 效能、v1.6 系統程式、v1.9 驗證後端、v1.12 收尾；v1.7、v1.8 仍依 leeda 的需求清單處理。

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
  V10 --> V14[v1.4 標準函式庫]
  V13 --> V15[v1.5 證明能力]
  V11 --> V16[v1.6 系統程式]
  V10 --> V17[v1.7 HLS]
  V17 --> V18[v1.8 驗證 CPU]
  V15 --> V19[v1.9 驗證後端]
  V11 --> V110[v1.10–v1.11 AI：交給 leeai]
  V14 --> V112[v1.12 收尾]
  V15 --> V112
  V16 --> V112
  V18 --> V112
  V19 --> V112
```

| 版本 | 主題 | 來自 roadmap.md |
|---|---|---|
| v1.1 | 效能：單態化、unboxing、Perceus 重用、JIT | M9 |
| v1.2 | 證明工具：`syntax` 宣告、完整 Presburger、匯入 Lean 證明 | M8 |
| v1.3 | 小型數學系統：邏輯、代數、幾何、微積分、測度，各兩套公理化體系 | 新增 |
| v1.4 | 完整的標準函式庫：網路、regex、壓縮、編碼、檔案系統、並行…… | 新增 |
| v1.5 | 證明能力：`grind` 式自動化、`field_simp` 等、Lee 寫的 tactic 與巨集 | M6 |
| v1.6 | 系統程式：freestanding、`volatile`、inline assembly、FFI 結構、effect | M9 |
| v1.7 | HLS 交給 leeda；Lee 只做 leeda 需要的語言與工具鏈改動 | M11 |
| v1.8 | 驗證 CPU 交給 leeda；Lee 提供穩定的 `Models.RiscV` | M12 |
| v1.9 | 驗證後端：定理 ②、④ | M14 |
| leeai | MLIR 後端：浮點張量、自動微分、CPU 與 GPU | M13 |
| leeai | 神經網路套件：CNN、Transformer、GPT、Diffusion（交給 leeai） | M13 |
| v1.12 | 收尾：文件、效能、相容性總檢 | — |
| leeos | 作業系統：Lee 寫的核心、驗證作業系統（定理 ⓪、①）、端到端定理（交給 leeos） | M10、Capstone |

版本號只表示順序；彼此獨立的主題（例如 v1.7 與 v1.2）可以交錯進行，完成時再依完成順序編號。每個主題通常需要好幾個 v1.x 小版本（v1.1 可能是 v1.1、v1.1.x 加上幾個中間版），表中的編號是目標，不是一版一個。

## v1.1：效能

> **v2.21 起的目標（2026-12-30，使用者）：速度至少和 Lean 相當，編譯也要快。** 基準：`bench/lean/run.sh` 把 `bench/*.lee` 與同一程式的 Lean 4 版本（`bench/lean/*.lean`，`lean -c` + `leanc -O3`）都編成原生程式比較。v2.20 時 Lee 慢 2–17 倍（bintree 0.17 對 0.01、floats 0.26 對 0.03、mapfold 0.33 對 0.15、quicksort 0.25 對 0.13、json 0.16 對 0.09，user 秒）。

- [x] 共同子運算式（CSE）：已算過的純函數呼叫不再算、同一節點的參數中重複的呼叫只算一次：v2.21（`opt.rs` 的 `cse`；Lean 的編譯器也這樣做）
- [x] 閉合項提出：只有字面值與全域名稱的呼叫或建構子變成自己的常數，第一次用到時算、之後保留（Lean 的 `extractClosed`）：v2.21。bintree 0.17 → 0.01 秒（與 Lean 相同）
- [x] 有型別的 Float（見下面 Unboxing 的子項目）：v2.21，floats 0.26 → 0.06 秒
- [x] 電路的 Verilog 輸出不共用子運算式：`tests/hw/cpu.lee` 印出 14 MB（一行可達 35 萬字元），yosys 要約 3 GB 記憶體。v2.27：`Circuit.verilog` 把每個內部節點變成一條純量 `wire`，共用的子電路只印一次（用向量 `wire [N:0] w` 時 Icarus 每改一位元就重算所有讀者，CPU 模擬一小時跑不完）。CPU 的 Verilog 13.9 MB → 0.35 MB，yosys 3 GB → 164 MB、1.8 秒
- [x] 串列與樹的程式（mapfold、quicksort、json）慢約 2 倍：v2.23 把配置器的快速路徑內聯到產生的 C（1–3 個欄位的建構子直接從大小類別的空閒串列取格子，欄位全部移出的格子直接放回），並加入建構子重用（拆開的唯一格子在同一條直線路徑上的建構子中重建）。mapfold 0.26 → 0.18 秒（Lean 0.15）、quicksort 0.22 → 0.15 秒（Lean 0.13）、json 0.13 → 0.12 秒（Lean 0.09）
  - 重用只用在拆開之後、分支之前就建構的格子：放進分支裡（filter 留下的元素）時 mapfold 反而變成 0.55 秒，和 M9 記錄的一樣是格子在記憶體中的順序變差
  - [x] v2.24：只有一個建構子的 `case`（結構、序對）直接取欄位，不產生 switch 與 join；小 `Nat` 的 `match` 內聯（不呼叫 `lee_tag_slow`、`lee_proj_slow`）；`Nat.toFloat` 不經過 box；`Nat.repr` 不用 `printf`。mapfold 0.17、quicksort 0.14、json 0.10、floats 0.05 秒（Lean 0.15、0.13、0.09、0.03）
  - [x] v2.28：`FloatArray`（leeai #1、#2）：原生碼裡是一塊 C `double`，`get!` 直接給 double，`push`／`set!` 直接收 double，迴圈不配置；`@[extern_c]` 能收（`const double *` 加長度，不複製）與回傳（`malloc` 的 `double *`）。借用推論的第一步：`inc x` 緊接著只讀 `x` 的陣列操作（`size`、`get!`，`Array` 與 `FloatArray`）時改呼叫不消耗 `x` 的版本，省下一對 inc/dec；值是小數字的常數直接內嵌。新基準 `bench/matmul`（400×400）：Lee 0.25 秒、Lean 0.22、Rust 0.06（`Array Float` 版 0.64 → 0.41）
  - [x] 差距（v2.32，與 Lean 並排量）：mapfold 0.11–0.13／Lean 0.13、json 0.07–0.08／0.09、quicksort 0.12–0.13／0.13、matmul 0.22–0.25／0.22、floats、bintree 相當：基準程式上已與 Lean 相當
  - [x] 前導快照不再需要（v2.44 量）：v2.39 起已檢查的宣告由信任的快取還原（使用者決定「Trust module snapshots」），空檔案 `lee check` 0.05 秒（前導 9 ms、`lib/core` 約 30 ms），`lean` 同一檔案 0.35 秒以上。剩下需要使用者決定的只有 JIT（Cranelift 依賴）
  - [x] v2.39：同一個決定也管匯入的成本（v2.37 量）：leeai 每個測試檔都重新展開並由核心重新檢查 `import Leeai`（4108 行，連同 `Std.Int`、`Std.Json` 等）約 4.5 秒，37 個檔案就是 leeai 測試時間的大部分；`Std.Int` 一個匯入約 0.9 秒，分散在許多宣告上，核心已有 infer／whnf 快取。Lean 信任 `.olean` 而不重新檢查；Lee 若允許「已檢查模組的快照」（同前導快照的信任規則，推廣到每個模組，以內容雜湊為鍵），匯入可降到數十毫秒
  - [x] v2.39（使用者選擇信任快取）：試做了「定義快取」（`doc/patches/def-cache.patch`）：定義的展開結果（型別、值、執行期本體）以「已匯入檔案的雜湊＋模組全文＋宣告文字」為鍵存起來，命中時跳過展開、核心照樣檢查。匯入 Leeai 4.5 → 2.7 秒，leeai 測試檔各快約 40%。但它的測試顯示它需要新的信任：被改過的快取條目只要值的型別對（例如把 `h` 的值換成另一個同型別的函數），核心就接受，於是檢查過的環境和原始碼不一樣（證明快取沒有這個問題，因為證明可以互換）。所以它屬於同一個信任決定，等使用者同意後再套用（並在 `doc/trust.md` 寫明：快取目錄必須可信）
  - [x] 量過、價值低（v2.37）：結構遞迴依序試每個引數，失敗的嘗試只佔匯入 Leeai 的 3.4%（0.15／4.5 秒），記住成功的引數不值得；展開其餘時間分散在各宣告；核心已有 infer／whnf 快取、雜湊預先算好。原生程式在全部基準上已與 Lean 相當，借用推論、單態化、unboxing 的剩餘收益小（v2.28 手動實驗：移除抹除參數無增益）
  - [x] v2.39：信任的快取（`doc/trust.md` 規則 4）：依情境 key 命中的定義與定理不再展開、kernel 不再檢查。匯入 Leeai 4.5 → 0.93 秒（`LEE_RECHECK=1` 2.8 秒）；leeai 測試檔 tensor 4.7 → 0.94、grad 5.1 → 1.4、conv 4.7 → 0.93 秒
  - [x] v2.40：命中的時間大多花在解析 `.core` 文字：印出的項不共用子項，一個定理的條目可達 419 KB。改成二進位、共用子項：300 個 tactic 證明的檔 3.6 → 0.14 秒，快取 265 → 15 MB；匯入 Leeai 0.93 → 0.64 秒，空檔 0.09 → 0.07 秒
  - [x] v2.41：剩下的 0.64 秒依宣告種類量：structure 159 ms（`Meta::new` 每次把整個環境的名稱建成高度表；改由 `Environment::position` 查，structure 降到 60 ms，未快取的展開也受益）、`partial def` 114 ms（未快取；改成也進快取）、快取讀取 21%（兩次 open 加設定時間；改成一次 open，超過一天才更新時間）。匯入 Leeai 0.64 → 0.37 秒，leeai 測試檔 0.4–1 秒
  - [x] v2.42：冷展開（沒有快取，或改了被匯入的模組之後）：`is_def_eq` 佔 64%，instance 搜尋 38%。28000 次頂層搜尋中 87% 沒有洞，只有 390 種：記住答案（指紋涵蓋 instance、優先序、scoping、opens、namespace、`unfolding`；目標中型別封閉、無值的區域變數抽象成束縛變數，例如 `Decidable (x < y)` 每次 3 ms）；elaborator 的 `unfold_head` 與 kernel 的 `delta` 記住常數依 universe 引數實例化後的值。冷檢查 Leeai 匯入 8.2 → 5.4 秒
  - [x] v2.43：`is_def_eq` 快取（elaborator：無洞的項，key 含透明度設定；kernel：只記相等）。冷檢查 5.4 → 4.4 秒（v2.38 時 8.2 秒）
  - [x] 量過、價值低（v2.43）：instance 快取放寬（`let` 區域變數、依賴型別的區域變數一起抽象、與目標無關的 instance 參數不擋快取）沒有可見的收益：剩下的 2700 次未命中是各不相同的算術條件（`Decidable (a + b * c < d)`），每次約 220 µs，共 0.59 秒；詞法分析的符號比對改成不配置：約 1%
  - [ ] 等使用者決定：instance 搜尋現在逐一以完整 unification（預設透明度）比對每個 instance，所以以 `Nat.lt` 寫的 instance 也能匹配 `<` 的目標。像 Lean 那樣只在 reducible 透明度下匹配、並依目標結構建索引（discrimination tree），可以讓這 0.59 秒的大部分消失，但會改變哪些 instance 匹配、選到哪一個（語言語意的改變，v2.x 只能新增，所以要作為選項或等 v3）
  - 冷檢查 Leeai 匯入：v2.41 8.2 秒 → v2.43 4.4 秒；暖（有快取）0.37 秒；leeai 測試檔暖 0.4–1 秒、冷 5–9 秒
  - [x] （見 v2.51 的量測）剩下的 0.37 秒：structure 60 ms（產生投影與輔助定義，每次重做）、約 4000 個快取命中各約 50 µs（讀檔與解碼）；可改成每個模組一個快取檔
  - [x] 前導快照：由 v2.39 的信任快取涵蓋，啟動 0.05 秒（v2.44 量）；JIT 仍等使用者同意新依賴
  - [x] v2.29：`@[csimp]`（像 Lean：定理 `f x₁ … xₙ = g x₁ … xₙ` 讓編譯後的程式執行 `g`，由核心檢查，不增加信任）；`ctorAt` 的重用在 C 裡內嵌（`lee_ctor_at1/2/3`），mapfold 約快 5–8%
  - [x] v2.30：新的小物件從 256 KB 大塊依序切出（以前每個都 `malloc`，位址分散）：json 0.11 → 0.07（Lean 0.09）、quicksort 0.15 → 0.13（Lean 0.13）、mapfold 0.18 → 0.15（Lean 0.12）、matmul 0.25 → 0.22（Lean 0.22）、floats 0.03
  - [x] v2.32：小物件改為每頁（64 KB）一種大小、各頁有自己的空閒串列（像 mimalloc／Lean 的配置器），釋放的格子回到自己的頁，配置依頁進行，順序不再被打散；於是 `@[csimp]` 的尾遞迴 `List.map`／`filter`（`mapTR`／`filterTR`）變快：mapfold 0.15 → 0.12–0.13（Lean 0.13），長串列也不再需要深堆疊
  - [x] v2.31： leeai #2 的另一半：`@[extern_c]` 收發 `Array Nat`
  - [x] v2.31： `@[extern_c]` 的純量 `Float` 參數與結果：VM 以整數暫存器呼叫 C，double 要走浮點暫存器，需要另一條呼叫路徑
  - [ ] 還沒做：借用推論（唯讀參數不增減計數）、`List.range`／`map`／`filter` 的融合；~~Float 在非尾呼叫之間仍要 box~~（v2.26：每個回傳都是 Float 的函數有回傳 C `double` 的版本 `name_d`，結果只進 Float 運算的呼叫直接用它；互相遞迴的函數一起算。floats 0.05 → 0.04 秒，Lean 0.03–0.04）
- [x] 編譯速度（v2.33 量）：`lee check` 0.14–0.18 秒／`lean` 0.13–0.21；`lee build` 0.32–0.57 秒／`lean -c` + `leanc` 0.35–0.53。v2.33 把執行期預先編成 LTO 目的檔放在快取（每次建置省 0.22 秒）
  - [x] v2.34：新版本第一次 `lee build` 要重建後端（約 15 秒）：現在會說明原因，`release-mac.sh` 安裝後就先建好
  - [x] v2.34：`lee run -O`：VM 比 `lean --run` 慢 2–5 倍（Lean 的直譯器呼叫預先編譯的核心函式庫）；`-O` 原生編譯後執行，含編譯時間仍比 `lean --run` 快 1.5–5 倍
  - [x] v2.35：VM 快 20–28%（floats 8.6 → 6.3、quicksort 6.8 → 4.9、json 4.6 → 3.7 秒）
  - [x] v2.36：VM 原本執行未最佳化的定義（型別類別字典在執行期查表）：floats 一輪 9.7 億個指令，換成最佳化後的 IR 後 2.5 億。user 秒數 VM／`lean --run`：floats 1.61／1.85、json 1.37／1.28、bintree 0.27／0.23、quicksort 2.32／1.34、mapfold 5.26／2.29
  - [x] v2.52 之後：CI 加 `unoptimized` 工作，以 `LEE_NO_OPT=1` 跑 golden 測試（本機 13 項全過，約 18 分鐘）。原文：VM 與原生比對的 golden 測試現在兩邊都經過最佳化器；最佳化器本身的語意由 `Sem.lee` 測試與 `LEE_NO_OPT` 檢查，可考慮在 CI 加一輪 `LEE_NO_OPT=1` 的 VM 測試
  - [x] v2.51：全域函數的呼叫不推 closure（`CallG`）：VM 各基準快 7–33%（mapfold 4.35 秒，`lean --run` 2.52；quicksort 1.75 對 1.51；json 1.07 對 1.40）。量過、沒有效果：把目前函數的指令放在區域變數（少一次索引）。mapfold 的 4 億個指令中 168M 是 `Move`、86M 是呼叫，每個指令約 11 ns：差距在直譯器本身（`Rc` 值、堆疊式），要再縮小得改暫存器式位元組碼或 JIT
  - [x] 量過、價值低（v2.51）：暖檢查 leeai 的 attention.lee 0.35–0.42 秒，其中核心加入宣告 76 ms（1505 個，各 < 1.3 ms），其餘是逐宣告的解析與快取命中；與 Lean 啟動（0.35 秒）相當，每個模組一個快照的改寫（elaborator 的狀態表都要序列化）暫不做
  - [ ] VM 仍比 `lean --run` 慢的部分（mapfold、quicksort）：核心函式庫在 VM 裡直譯（Lean 呼叫預先編譯的程式）；暫存器式位元組碼或 JIT（新依賴，需使用者同意）
    - 量過（v2.43）：`lee run -O` 已經涵蓋需要速度的情況：mapfold 第一次（含原生建置）1.22 秒、之後 0.57 秒（含檢查），`lean --run` 2.29 秒、VM 4.7 秒。所以暫存器式 VM（重寫位元組碼編譯器，收益不確定）價值低；剩下的是 JIT（需使用者同意新依賴）。VM 的時間大多在指令分派，其次是建構子配置
  - [x] v2.22：遞迴定理的證明也進證明快取（結果同樣是一個核心項，核心照樣重新檢查）；定理不再產生執行期本體；核心的表格（運算式雜湊、`infer`／`whnf` 快取、環境）改用 Fx 雜湊（SipHash 原本是最大的單一成本）。`lib/Std/Int.lee` 快取熱時 5.5 → 1.9 秒；空檔案 0.25 → 0.22 秒（Lean 0.11）。`LEE_TIME=1` 印出前導各部分的時間
  - [x] v2.25：`lee` 用自己的全域配置器（16 位元組的大小類別、64 KiB 的區塊、一個行程共用一個池，以自旋鎖保護；沒有新的依賴）。系統的 malloc／free 原本約占前導載入時間的 40%。空檔案 0.22 → 0.14 秒（Lean 0.11）；`lib/Std/Int.lee` 快取熱時 1.8 → 1.0 秒；`tests/accept/bv_decide.lee` 14.4 → 5.3 秒；VM 執行 `tests/run/std_math.lee` 4.6 → 1.2 秒。小區塊不還給系統，峰值記憶體約多 5–13%
  - [x] ~~剩下的時間：快取熱時約三分之二是核心重新檢查快取的證明~~（v2.39 起改為信任快取，`LEE_RECHECK=1` 才重新檢查；`lee-check` 永遠完整檢查，見 `doc/trust.md`）；啟動 0.22 → 0.05 秒

v1.0 的 `lee run` 與 `lee build` 是正確優先。這一版讓原生程式接近 Rust。

- [ ] 單態化：泛型函數依型別引數複製，讓 `Nat`、`UInt64` 等不經過 box
- [ ] Unboxing：`UInt8`…`UInt64`、`Float`、`Char` 與只有一個欄位的結構在 IR 中不配置（`Float` 在 v0.143 是 `⟨toBits : Nat⟩`，多數 double 的位元超過 2⁶²，原生程式中每個值都配置大數，是浮點運算最需要改的地方）
  - [x] v1.1.0：只有一個欄位、非遞迴、沒有 index 的歸納型別在執行時就是那個欄位（`Char`、`UInt*`、`Float` 的外殼與 newtype），`Char` 不再配置
  - [x] v1.1.1：建構子中的證明與型別欄位不存（`Decidable` 是標籤，比較不再配置；只有一個資料欄位加上證明的結構也 unboxed）；IR 最佳化加上 case of case、`let` 外提；Float 的位元直接由物件配置器配置（floats 0.96→0.27 秒）
  - [x] `Float` 的位元本身仍是 `Nat`：需要有型別的程式碼產生（double 放在暫存器）：v2.21。`compiler/back/Back.lee` 在每個函數裡找出只流進 Float 運算的值，宣告成 C 的 `double`（不計數、不 box）；自身尾呼叫的迴圈中只當 Float 用的參數，進入時拆箱一次、迴圈中都是 `double`；離開 Float 運算（回傳、傳給別的函數、放進資料結構）時才 box。`bench/floats` 從 0.26 秒變 0.06 秒（Lean 0.03）。還沒做：非尾呼叫之間傳 double（函數的 double 版本與包裝）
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
  - v2.14：`omega` 支援 `Int`（正負部分的轉換、符號分割），並加上收緊（係數的 gcd 除下去、常數取整，`Omega.tighten`）；dark shadow 與 σ 技巧仍未做，無界又需要它們的問題還證不出來
- [ ] 巢狀與互相的結構遞迴（v2.52 後評估，量大、暫不做）：`inductive Tree | node : List Tree → Tree` 的 `size`／`sizes` 現在報「no `Tree.brecOn`」；kernel 已有多 motive 的 `Tree.rec`。可行做法：遞迴呼叫只在建構子的直接欄位上時，直接用 `T.rec`（每個函數一個 motive，minor 拿到的 IH 取代遞迴呼叫，iota 可化簡，`rfl` 可用），執行期用 arms 的版本；完整做法是為巢狀／mutual 型別產生 `below_k`／`brecOn_k` 並讓 `struct_rec` 處理一組函數。目前沒有姊妹專案提出這個需求
- [ ] 匯入 Lean 證明項：沿用 ruolean 讀 `.olean`，翻成 `.core`，由 Lee 的 kernel 重新檢查（Lee 不信任 Lean）；需要時補上 kernel 的 nested／mutual inductive
- [x] 證明快取的跨專案共用（`~/.lee/cache` 已是全域；加上統計與清理策略）：`lee cache stats`、`lee cache prune [--days N]`（命中時更新檔案時間，依最後使用時間清理）

**驗收**：匯入一份 Lean 標準函式庫的子集（例如 `Nat` 的基本定理）並通過 `lee-check`。

## v1.3：小型數學系統

用幾套小型的數學系統檢驗 Lee 的證明能力與正確性；不做 Mathlib 那樣的大型函式庫。參考作者的 minimath（`/Users/Shared/ccc/project/muse/lean/minimath`，Lean 4、不依賴 Mathlib，約 5500 行）：每個領域用**兩套不同的公理化體系**處理同一主題，並證明兩者相通，所以兩套互相檢查。放在 `examples/math/`（或獨立套件），每個系統都要通過 `lee check` 與 `lee-check`，且 `lee report` 列出的公理只有該體系的公理。

- [x] 先備：`Std.Rat`（有理數，分子分母互質的正規形）與序域的引理（加減乘除、序的相容性、絕對值、`min`／`max`）；`omega`／`ring` 對 `Int` 與 `Rat` 夠用（不夠就補，這正是檢驗的目的）
- [x] 邏輯：Hilbert 式公理系統與 Gentzen 自然演繹；可靠性、演繹定理、一致性，兩套互相轉換；命題邏輯的完備性
- [x] 代數：傳統群公理與只用「除法」的公理（D1–D3），兩種定義互推；環的基本性質
- [x] 幾何：Tarski 公理與 Hilbert 公理；兩套各證畢氏定理（或其中一部分）
- [x] 微積分：ε–δ 極限（Weierstrass）與序列式極限（Heine／柯西），兩者等價；極限的四則運算、唯一性、連續；以數列定義導數
- [x] 測度：σ-代數與 Daniell 積分，兩者的對應
- [x] 每個領域一份中文說明（數學背景與程式對照），與 minimath 相同的形式
- [x] 記錄移植中遇到的證明工具不足（tactic、自動化、錯誤訊息），在 v1.3 內修正或列入後續版本

**驗收**：五個領域、十套體系都通過 `lee check` 與獨立檢查器 `lee-check`；每個領域兩套體系的對應定理都證出來；`lee report` 沒有多出的公理。

## v1.4：標準函式庫

- [x] 完整的標準函式庫（v1.4.0；參考 Rust std、Go、Python 與 Lean 的 Std／Batteries；能用純 Lee 寫的就用純 Lee，並盡量附正確性定理）：
  - 文字：`Std.String`（切割、搜尋、取代、修剪、Unicode 類別與大小寫）、`Std.Format`（printf 式格式化）、`Std.Regex`（Thompson NFA／DFA，線性時間，含擷取群組；定理：比對結果符合正規式語意）
  - 編碼：`Std.Base64`、`Std.Hex`、`Std.Utf8`、`Std.Csv`、`Std.Toml`、`Std.Url`（已有 `Std.Json`；各附編碼與解碼的往返定理）
  - 壓縮與封存：`Std.Deflate`（inflate 與 deflate）、`Std.Gzip`、`Std.Zip`（讀寫 zip 檔）、`Std.Tar`；定理：解壓縮（壓縮 x）= x
  - 雜湊與亂數：`Std.Crc32`、`Std.Sha256`、`Std.Sha1`、`Std.Md5`、`Std.Random`（可設種子的 PCG／xoshiro）
  - 資料結構：`Std.HashSet`、`Std.TreeSet`、`Std.PriorityQueue`（heap）、`Std.Array` 的排序與二分搜尋、`Std.BitSet`（已有 HashMap、TreeMap、Deque）
  - 數學：`Std.BigInt`（數論：`modPow`、`isqrt`、Miller–Rabin、Pollard rho、任意進位）、`Std.Complex`（含 FFT）、`Std.Float` 的數學函數（三角、指數、對數）、`Std.Matrix`（`Mat`：行列式、解線性方程、反矩陣）
  - 系統：`Std.FS`（檔案、目錄、路徑 `Std.Path`）、`Std.Env`（環境變數、命令列參數與 `Std.Args` 解析）、`Std.Process`（啟動子行程、管線）、`Std.Time`（時鐘、時間長度、日期與格式）
  - 並行：`Std.Thread`（協作式執行緒 `Thread.Co`、`spawn`、`yield`，以及 `Thread.Chan`、`Mutex`、`Atomic`、`WaitGroup`；底層是新的 `IO.Ref`）
  - 網路（託管模式，經 FFI 呼叫 POSIX socket）：`Std.Net`（位址、DNS、`IO (Except NetError α)`）、`Std.Tcp`（`listen`、`accept`、`connect`、`send`、`recv`）、`Std.Udp`（`bind`、`sendTo`、`recvFrom`）、`Std.Http`（HTTP/1.1 請求與回應解析為純 Lee，可證明往返；簡單的用戶端與伺服器）；v1.4.13 加上 `Std.WebSocket`（RFC 6455 握手、frame、分段、ping/close，用戶端與伺服器）、TLS（VM 以 rustls 實作：`Net.connectTls`、`listenTls`，`https://` 與 `wss://`；原生執行檔尚未支援）、`IO.netPoll`（`s.readable`）、`Thread.runServer` 與以 fiber 同時服務多個連線的 `Http.serveConcurrent`、`serveTls`
  - 其他：`Std.Log`、`Std.Test`（單元測試與性質測試）
  - 每個套件有範例、測試與 `doc/` 中的說明；`lee doc` 產生 API 文件

**驗收**：Lee 寫的 HTTP 伺服器在本機回應 `curl`；`Std.Zip` 寫出的檔案能被 `unzip` 解開，`Std.Regex` 通過一組常見正規式測試；編碼與壓縮套件有往返定理。

## v1.5：證明能力

補齊 v1.3 移植時記下的工具缺口，並讓使用者用 Lee 擴充證明工具（不做完整自舉，2026-12-23 決定）。

- [x] `grind [f, …]`：展開定義、拆 `if`（三層）與 `∧`/`↔`，再以 `rfl`、`assumption`、`contradiction`、`linarith`、`omega`、`ring`、`positivity`、`cc` 收尾；`examples/math/calculus/EpsilonDelta.lee` 的四處 `-- Lean: grind` 改用它
- [ ] `grind` 的 e-matching（依引理實例化）與非線性情形（`rabs_mul`）
- [x] `ac_rfl`（`rfl`、`ring`、`omega` 依序嘗試）、`positivity`（`Rat`：乘積與平方的符號事實交給 `linarith`）、`norm_num`（`omega`、`linarith`、`positivity`、`ring`、`decide`、`rfl`，最後 `simp`）；`tests/accept/v15_tactics.lee`
- [x] `nlinarith [facts]`：`linarith` 加上事實兩兩相乘（含平方；否定的目標也算一個事實，最多前 8 個），`Rat` 與 `Int`
- [x] `field_simp`：`Rat` 上的等式，用假設中的 `a ≠ 0` 消去 `a * a⁻¹`（把兩邊的差對 `a * a⁻¹ - 1` 做多項式除法），留下給 `ring` 的恆等式，`field_simp; ring` 和 Lean 一樣；`linarith` 會把 `a ≠ b` 假設拆成 `a < b` 或 `b < a`（`Rat`、`Int`）；`grind` 最後試 `nlinarith`
- [x] `field_simp` 處理 `/`（改寫成 `* ⁻¹`），先把 `(a * b)⁻¹`、`(-a)⁻¹` 拆開，並自己推出乘積、負號、正數字面值、非零乘積的因子 `≠ 0`；`positivity` 支援 `Nat`（乘積、`^`、和，其餘交給 `omega`）、`Int`（乘積的符號事實）與 `Rat` 的 `/`、`⁻¹`
- [x] `linarith` 支援 `Int`（同一套證明憑證，`Int.lin_*` 引理；嚴格不等式依整數取整：`a < b` 即 `a + 1 ≤ b`）與 `Nat`（交給 `omega`）
- [x] `simp` 自己判定 `if` 的條件 `n < n`、`n ≤ n`、`n < n + 1`（`Nat`），並有 `Nat.lt_self_iff_false` 等 `@[simp]` 引理
- [x] `linarith` 支援一般有序體（v1.4.16，leemath #1：`Std.OrderedField` 的 `LinOrdRing`／`OrderedField` 類別與 `Rat` 實例；`linarith`、`nlinarith`、`positivity` 在任何有 `LinOrdRing` 實例的型別上可用；`ring` 把不是 `((k : Int) : R)` 的數字當原子（leemath #2）；`omega` 計算封閉的數字項（leemath #4））
- [x] `simp_all`：`simp at *` 之後以 `rfl`、`assumption`、`contradiction`、`cc`、`omega`、`decide` 收尾（還不會用一個假設改寫另一個，例如由 `hp : p` 與 `hq : p → q` 得到 `q`）
- [x] `split` 與 `next h => …`（已可用）；`conv => …`（`lhs`、`rhs`、`arg i`、`enter [i, …]`，裡面可用任何 tactic，最後語法上的 `rfl`）；`rw` 不再改寫洞的脈絡參數（`conv` 用 `?u` 時會遇到）
- [x] `conv` 的 `ext x`（用 `funext` 進入 `fun`）、`pattern p` 與 `conv in p => …`；`conv` 外的 `ext x` 就是 `funext x`；`tests/accept/v15_conv_ext.lee`
- [x] `rw` 支援 `@f R _ _` 的實例洞（`tests/accept/v15_rw_inst.lee`）
- [x] `simp` 與 `rw` 不改寫證明項內部：`rw` 第一次失敗時（規則的第一個實例在證明裡，或改寫後 motive 不正確），把目標中的證明參數暫時換成區域變數再試，改寫證明以外的實例；motive 會逐一檢查參數型別，真的依賴被改寫項的證明在 `rw` 當下報「motive is not type correct」，不再等 kernel 擋下；`simp` 原本就不進入證明（`tests/accept/v15_rw_proofs.lee`、`tests/reject/rw_motive_dep.lee`）
- [x] `Std.Utf8` 的往返定理：`Utf8.decode_encode`（字元都是 Unicode 純量值時 `decode (encode s) = some s`）。為了好證明，解碼器改成非遞迴的 `decodeOne` 加上以長度為燃料的 `decodeGo`（結果不變）
- [x] `Std.Csv` 的往返定理 `Csv.parse_render`（沒有空列時 `parse (render rows) = some rows`；parser 改成每次讀一個字元的狀態機，結構遞迴、可證明）；`Std.Url` 的 `Url.decode_encode`（字元都是純量值時 `decode (encode s) = some s`；百分比解碼同樣改成逐字元）
- [ ] v1.4 標準函式庫留下的往返定理：`Std.Toml`、`Std.Deflate`（`inflate (deflate x) = some x`）、`Std.Regex` 符合正規式語意；用它們檢驗新的自動化
- [x] 證明工具的缺口（寫 Utf8 證明時遇到；v1.4.15 全部修好：kernel 也快取含自由變數項的 whnf，`omega` 對 `(192 + n / 64 - 192) * 64 + n % 64 = n` 由超過步數上限變成不到一秒（`tests/accept/omega_open_whnf.lee`）；`rw` 規則裡等待比對結果的 `by` 在比對後才執行；`omega` 把 `¬(a ∧ b)` 拆成 `¬a ∨ ¬b`（`tests/accept/v15_omega_gaps.lee`））：`omega` 對含乘法與 `/`、`%` 的目標產生的證明超過 kernel 的步數上限（`(192 + n / 64 - 192) * 64 + n % 64 = n`）；`rw [if_pos (by omega)]` 在比對樣式前就展開 `by`；`simp [f]` 對有重疊樣式的定義（`[f]` 之後的 `f :: fs`）產生的等式不成立（v1.4.9 已修：後面的分支在前面分支用建構子的位置拆開，`xs@(_ :: _)` 保留變數名；帶宇宙參數的 def（`List.any` 等）的等式也能用了，`tests/accept/v15_simp_eqns.lee`）（Lean 會把後面的樣式拆開）；別的命名空間的定義的等式已修好（等式的右邊在定義所在的命名空間解析名稱）；`omega` 不會處理否定的合取假設
- [x] v2.46 elaborator 效能（leeai #5）：`do` 區塊裡內層 `if` 同時更新兩個 `let mut` 時，前面每多一個 `let` 時間約變成 3.5 倍（6 個 26 秒）。根源：unifier 把 let 綁定的區域變數換成值（`zeta_fvars`）時用的是未代入的值，值裡的洞的 spine 帶著前面所有的 let，反覆代換使項指數成長。先代入值之後 0.24 秒，與 let 的個數無關；v2.44 的洞修剪讓這條路徑更常走到，v2.45 冷檢查 leeai 的 `tests/attention.lee` 因此卡住（v2.46 修正，約 5 秒）。重現檔移到 `tests/accept/leeai5_do_lets.lee`
- [x] v2.47：拿掉 v2.44 加在 unifier 的洞修剪（leeos #4 用的）。它讓 leeai 的 `tests/rstat_tests.lee` 冷檢查用完 elaborator 的步數（v2.44–v2.46 都受影響；在 leeai 之外重現不出來）；leeos #4 在 v2.48 以只修剪型別洞的方式重做。`instantiate` 改成記住同一次呼叫裡做過的共用子項（對共用很多子項的項不再指數成長；leeai 冷檢查時間不變）。發布前固定用新版冷檢查 leeai 全部測試檔
- [x] elaborator：`match` 的判別式是 `let` 綁定的區域變數（`let after := …; match after with …`）而結果型別未知時失敗（「internal: postponed argument」或 step limit）。修法：判別式被一般化時，事先建立的洞若依賴那個 `let` 變數，也把它從洞的脈絡中去掉（和一般區域變數判別式相同）；`tests/accept/v15_match_let.lee`

- [x] tactic 的 API：讀目標、建立 metavariable、呼叫既有 tactic（`run_tac f`，`f : Meta.Goal → String`，`Std.Meta`）
- [x] 用 Lee 寫的 tactic 由 VM 執行；產生的證明照舊由 kernel 檢查，所以不影響信任
- [x] 把一兩個 Rust 寫的 tactic 改寫成 Lee，作為範例與測試（`split_if` 即 `split`、`fin_cases`；`tests/accept/meta_tactic.lee`）
- [x] 巨集可以執行 Lee 程式（elaboration 期的計算；`fin_cases` 是展開成 `run_tac` 的巨集）
- [x] `ring`（`Nat`）的前端用 Lee 寫：`Std.MetaRing` 的 `Meta.ringNat` 在 Lee 裡把目標兩邊讀成 `Ring.Term` 與原子表（和 Rust 的 `ring_reify` 相同的規則），產生 `exact Ring.prove …`；正規化 `Ring.norm` 本來就是 Lee。`tests/accept/v15_ring_lee.lee` 的每個目標都用 Rust 的 `ring` 與 `run_tac Meta.ringNat` 各證一次，結果相同；錯的等式兩者都失敗（`tests/reject/ring_lee_false.lee`）

**驗收**：v1.3 的範例拿掉「`-- Lean: grind`」等手寫替代後仍能通過（至少大部分）；`ring` 或 `omega` 的一部分用 Lee 寫，在函式庫中與 Rust 版本結果相同。（兩項都已達成：範例中的 `-- Lean:` 替代全部拿掉（v1.4.7）；`Std.MetaRing`（v1.4.11）。）

## v1.6：系統程式

- [ ] Freestanding 模式：不連結 libc（v2.18 的 `riscv64-virt` 已做到）、`#[no_alloc]` 子集（編譯期檢查不配置）、自訂 allocator
- [ ] `volatile` 存取、inline assembly、`repr(C)`、section、linker script
- [x] FFI 的結構參數：v2.16。欄位都是 `UInt8`…`UInt64`、`Bool` 的結構（沒有參數、不 `extends`）當 `@[extern_c]` 的參數時，C 拿到依 C 的配置（對齊與補白）排好的副本的指標（`const struct S *`，在那次呼叫期間有效）；原生與 `lee run` 都支援（`tests/ffi/struct_arg.lee`）。結構當結果還沒做
- [x] FFI 函式庫取得行程主執行緒的掛鉤 `lee_platform_main`（GUI 事件迴圈，leegui #1、#2；原生與 `lee run`）；`lee.toml` 的 `[ffi]` 連結參數，依賴套件一併帶上（leegui #3）；`lee test --ffi`（leeai #3）
- [x] `@[export_c]` 的 `String` 參數與結果、把 Lee 閉包交給 C 當回呼（leegui #4，低優先）：v2.15。`String` 參數是 `const char *`（Lee 複製），結果是 `malloc` 的 `char *`（C 端 `free`）（`tests/ffi/export_str.lee`）；`@[extern_c]` 的參數可以是數字到數字的函數（閉包也行，至多 4 個參數），C 拿到 handle、在那次呼叫期間用 `lee_callback(f, n, …)` 呼叫；原生執行期直接套用閉包，`lee run` 由一個小 shim 函式庫轉回 VM（`tests/ffi/closure.lee`）
- [ ] 作業系統執行緒上的背景工作（leegui #5，像 Lean 的 `IO.asTask`）：原生執行期的參考計數不是 atomic、VM 的值是 `Rc`，所以要設計跨執行緒的值：交給工作的物件標成共用、改用 atomic 計數（Lean 的作法），VM 端每條執行緒一個 `Program`、值複製過去；在那之前 GUI 用 `Std.Thread` 把長工作切段
- [x] effect 追蹤：`Unsafe`（`Ptr` 的使用不再完全由使用者負責）：v2.19。`@[unsafe]` 早已傳遞；新增 `Ptr` effect：參數或結果有 `Ptr` 的 `@[extern_c]` 函數與用到它們的定義帶有它（`@[trusted]` 擔保後停止傳遞），`lee report` 列出；`@[safe]` 的定義不能用到帶 `Ptr` effect 或 unsafe 的定義（`tests/accept/v219_ptr_effect.lee`、`tests/reject/safe_ptr.lee`、`safe_unsafe.lee`）。不強制，所以既有的 C 包裝（leedb）不受影響
- [ ] effect 追蹤：`Alloc`（與 `#[no_alloc]` 同一件事）：要等 unboxing 與有型別的程式碼產生，現在 `UInt64` 的運算是 `Nat` 取餘數，中間值可能配置大數，所以「不配置」還說不準
- [x] 在 QEMU 上執行 Lee 編譯出的 RISC-V 64 程式（freestanding，沒有 newlib）：v2.18。`lee build --target riscv64-virt` 不再連結 newlib：`runtime/virt/libc.c`（記憶體、字串、`printf`／`strtod`、數學函數、串流到 UART）、`include/` 的標頭與 `setjmp.S`，只用 libgcc 的編譯器輔助函數（128 位元整數、quad 浮點）；浮點轉換與數學函數以 quad 精度計算再捨入成 double。`tests/virt` 的程式（計時器中斷、使用者模式工作、系統呼叫）與新的 `tests/virt/freestanding.lee`（大數、浮點輸出與數學函數，和主機上一樣）都在 QEMU 上通過

**驗收**：一個不連結 libc 的 Lee 程式在 QEMU `virt` 上印出字並結束。

## v1.7：HLS（交給 leeda）

**硬體設計流程由 [leeda](https://github.com/ccc-lee/leeda) 負責（2026-12-24 決定）**：Lee 寫的 HDL、RTL 模擬、合成到閘級網表、yosys 輸出與等價檢查、FPGA（iCE40／nextpnr）與 ASIC（sky130／OpenROAD）流程都在 leeda。原則是一項功能只在一邊做；若在 Lee 這邊做明顯更順（例如需要改編譯器或核心函式庫、或 Lee 自己的驗證需要它），兩邊都做也可以。這一版只做 leeda 需要、而必須改 Lee 本身才能做到的部分：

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

## v1.10、v1.11：AI 交給 leeai

**AI 由 [leeai](https://github.com/ccc-lee/leeai) 負責（2026-12-25 決定）**：浮點張量、張量 IR、自動微分、MLIR 後端（CPU／GPU）與神經網路套件（CNN、Transformer、GPT、Diffusion）都在 leeai 做。Lee 只做 leeai 需求清單（`leeai/doc/lee-requests.md`）中屬於語言、編譯器與執行時期的項目。既有的 `Std.Tensor`、`Std.TensorAD`、`Std.AD`、`Std.Nn` 留在 Lee 當作範例，不再擴充。

## v1.12：收尾

- [x] 文件：語言教學、標準函式庫參考（`lee doc`）、證明教學：v2.17，[tutorial.md](tutorial.md)（函數、資料型別、型別類別、`IO`、標準函式庫、C）與 [proofs.md](proofs.md)（`rfl`、不透明的定義、tactic、改寫、歸納法、`omega`、合約、信任）；兩份的 `lee` 程式碼區塊和 syntax.md 一樣由完整測試逐一檢查；標準函式庫參考由 `lee doc` 產生
- [x] 相容性總檢：v1.0 的相容性測試集與所有 v1.x 的範例：v2.14 的完整測試中，`tests/compat` 的 72 個 v1.0 程式與 `tests/accept`、`tests/run`、`tests/reject` 的 v1.x 範例全部通過（v2.0 改了 `rw` 收尾的透明度，依賴舊行為的證明已一併修好，見留給 v2.0）
- [x] 整理[留給 v2.0](#留給-v20)，決定 v2.0 的範圍：2026-12-26 決定 v2.x 的主題是數學證明（以 leemath 為驗收），留給 v2.0 的項目已全部完成（v2.0–v2.12）

## 作業系統交給 leeos

**作業系統由 [leeos](https://github.com/ccc-lee/leeos) 負責（2026-12-25 決定）**，就像硬體交給 leeda：Lee 寫的核心（行程、Sv39 排程、virtio、檔案系統、shell）、驗證作業系統（定理 ⓪、①、inline assembly 合約）與端到端定理（①②③ 組合、在 leeda 的 FPGA CPU 上開機）都在 leeos 做。Lee 這邊只做：

- v1.6 的 freestanding、`volatile`、inline assembly、QEMU 執行等語言與工具鏈功能
- v1.8 穩定的 `Models.RiscV`、`models/platform` API；v1.9 的定理 ②④（編譯器與 RTL 的語意保持）
- [x] v2.52 leeai #13：可互動的子行程（`IO.Process.spawn`、`Child.write`／`getLine`／`closeStdin`／`wait`），閉迴路驅動 Python 不必再經 TCP 與連接埠檔
- leeos 的需求清單（`leeos/doc/lee-requests.md`）中屬於 Lee 的項目
  - [x] v2.50：#13 第二步：leeos 用的是 `--target riscv64-virt` 自帶的 libc，它的 `fopen` 一律失敗；改為經 weak 的 `_open`／`_read`／`_write`／`_lseek`／`_close`
  - [x] v2.49：#9 `Raw.load16`／`store16`／`load32`／`store32`；#13 裸機 runtime 加 `-DLEE_STDIO_FILES`（放進 `[ffi] build`），`IO.FS` 的讀寫檔經 newlib 的 stdio，由作業系統提供 `_open` 等系統呼叫；目錄、socket、行程仍回 "no file system"。#14（`s!` 插值裡的字串字面值）早已可用
  - [x] v2.44：`while`、`repeat`、`for x in ← e`、`let some x ← e | alt`、行尾 `else`、`IO.exit : IO α`、`DecidableEq String`；`s!"{← g}"` 在 `do` 裡本來就可以
  - [x] v2.48：`protected` 生效（以前只解析）；發布前冷檢查姊妹專案的測試時找到 leeda `tests/proofs.lee` 的模糊名稱（`Std.Bits` 與 `Std.HdlSpec` 都有 `mul_two_pow`），HdlSpec 的改為 protected
  - [x] v2.48 leeos #4：`Id.run do` 的 `for` 裡 `return none`。`none` 的型別洞在迴圈本體裡建立，context 比外層的型別洞多了迴圈變數；unifier 解型別洞（型別是 `Sort` 的洞）失敗時，把右邊的洞修剪到外層 context（Lean 的作法）。只對型別洞、且右邊不是單獨的洞：v2.44 對所有洞修剪，leeai 的 `rstat_tests` 會用完步數（那裡修剪的是 `?m := List.cons …` 這類項的洞）
  - [x] v2.45 相互遞迴（leeda #3）：`where` 輔助函式以 arms 定義（`|` 前沒有參數）且呼叫外層函式時，外層函式在呼叫處內嵌它的 arms（`g a` 變成 `match a with …`），遞迴成為外層函式自己的結構遞迴，輔助函式之後再定義；`mutual` 裡的一般 `def` 同樣處理（第一個以外的成員要以 arms 定義）。輔助函式呼叫自己時不內嵌（報 unknown identifier）；一般情形（標籤分派＋良基遞迴）仍未做，等有需求
  - 不做（v2.44）：`ByteArray`。Lee 的二進位檔 API 是 `IO.FS.readBinFile`／`writeBinFile`，用 `Array UInt8`，結果是 `Except`

既有的 `lib/Os`、`runtime/virt` 與 `tests/virt` 留在 Lee 當作範例與回歸測試，不再擴充；leeos 需要時可搬過去。

## 留給 v2.0

v1.x 期間發現、但會破壞相容的語法或函式庫改動記在這裡，不在 v1.x 做。

**v2.x 的主題是數學證明（2026-12-26 使用者決定：「要改什麼都可以，在 v2.x 把數學證明都搞定」）。** 以 leemath（移植 lean-minilib）為驗收：它的需求清單 `leemath/doc/lee-requests.md` 全部處理完，約 170 個依賴 Real 的模組能順利移植。

- [x] v2.0：`rw` 收尾的 `rfl` 改用 reducible 透明度（只展開 abbrev 與 instance、不計算數字），與 Lean 相同（leemath #10）；修好依賴舊行為的證明（標準函式庫 76 處、測試與範例 10 處，各補一個 `rfl`），移植工具 `LEE_FIXRW` + `scripts/fixrw.py`；移除 v1.x 標記淘汰的模組（`Std.Tensor`、`Std.TensorAD`、`Std.Nn`）；`apply e ?_` 的 `?_` 成為目標（#23）
- [x] `omega`：解 `p - 1 = 2m, m % 2 = 0 ⊢ p % 4 = 1` 這類（leemath #18，v2.3：逐一拆開範圍小的餘數）
- [x] 長上下文裡 `linarith` 失敗（#20，v2.0）：目標是 `False` 時依序試各假設的型別（最新的先），Fourier–Motzkin 放棄時改用最近的幾個事實
- [x] 具名引數指定模式綁定的隱式參數（#21，v2.1）
- [x] `variable` 的 instance binder 只在它的變數都用到時才加（#24）；定理只取敘述用到的變數（#32）；`inductive`／`structure` 取 `variable`（#31）；`rcases` 巢狀分支（#25、#26）；`omega` 巢狀 `∨` 目標（#27）；`try` 失敗撤回待解 instance（#29）（v2.1）
- [x] `rw … at h` 推不出含 lambda／instance 的規則參數（#30：constructor 的 instance 參數原本是普通隱式參數，v2.4）；同名綁定遮蔽 `variable`（#33，v2.4）
- [x] elaborator：結構遞迴中 `have` 內 `cases` 固定參數又有遞迴呼叫時，產生 kernel 拒絕的項（leemath 回報；kernel 有擋下，非可靠性問題；v2.2）
- [x] 函式庫：`Nat.sqrt`、`Nat.mul_le_mul`、`Nat.pow_le_pow_right`、`Nat.div_eq_of_lt_le`、`Nat.lt_two_pow_self`、`Nat.min_eq_right`（#28，v2.3）
- [x] 語法：`induction … with | @step x y z …` 命名隱式欄位（#11）、`obtain ⟨a, -, b⟩`（#12）（v2.5）
- [x] 語法：多行 structure instance 不用逗號（#13）、`instance : DecidableEq T`（#14）（v2.6）
- [x] elaborator 的 structure eta（#15，v2.6）
- [x] 函式庫（v2.12）：`Subtype`（`{x // p x}`）、`NeZero`、`List.Sublist`、`List.Nodup`／`Perm`／`Subset` 的引理、`LawfulBEq`、`Decidable (a ∈ l)`、`List.sum` 不限 `Nat`、`Nat.log2`、`List.filter`／`flatMap`／`range` 的引理（#16、#22 與 leemath 移植時自行補上的項目）
- [x] `decide` 能跑過 `Fin n` 與有界的 `∀ x < n`（#17，v2.6）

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
| 2026-12-25 | v1.4 加入網路套件 `Std.Net`、`Std.Tcp`、`Std.Udp`、`Std.Http`（使用者要求：標準函式庫原本沒有 socket、TCP、UDP、HTTP） |
| 2026-12-25 | 標準函式庫加入 WebSocket 與 TLS（使用者要求 http client/server、websocket；加解密交給 Rust：VM 用 rustls + ring，`lee-core` 與 `lee-check` 仍無外部依賴；原生後端的 TLS 之後再做） |
| 2026-12-25 | v1.4 的網路套件擴大成完整的標準函式庫（使用者要求，參考其他語言：regex、zip 等都要有）：文字、編碼、壓縮與封存、雜湊與亂數、資料結構、數學、系統、並行、網路 |
| 2026-12-25 | 作業系統移到 v2.x（使用者要求：v1.x 先完成其他主題）：原 v1.5 Lee 寫的核心、v1.6 驗證作業系統、v1.10 端到端定理移到[作業系統交給 leeos](#作業系統交給-leeos)；其餘依序重新編號為 v1.5 HLS、v1.6 驗證 CPU、v1.7 驗證後端、v1.8 MLIR、v1.9 神經網路、v1.10 tactic、v1.11 收尾 |
| 2026-12-25 | 證明能力與標準函式庫優先（使用者要求）：v1.4 只做標準函式庫；新 v1.5 證明能力（v1.3 記下的缺口：`grind` 式自動化、`ac_rfl`、`field_simp` 等，加上原 v1.10 的 Lee 寫的 tactic）；系統程式改為 v1.6，其後 v1.7 HLS、v1.8 驗證 CPU、v1.9 驗證後端、v1.10 MLIR、v1.11 神經網路、v1.12 收尾 |
| 2026-12-25 | 作業系統不放 v2.x，整個交給新專案 leeos（使用者要求，<https://github.com/ccc-lee/leeos>）：核心、定理 ⓪①、端到端定理都在 leeos；Lee 只做它需要的語言與工具鏈改動 |
| 2026-12-25 | AI 交給新專案 leeai（使用者要求，<https://github.com/ccc-lee/leeai>）：v1.10 MLIR 後端與 v1.11 神經網路套件都在 leeai；Lee 只做它需要的語言與工具鏈改動 |
| 2026-12-25 | `Std.Tensor`、`Std.TensorAD`、`Std.Nn` 交給 leeai 維護（使用者要求：Lee 本身沒用到 tensor）。v1.x 只能新增，所以 Lee 的這三個模組凍結不再修改、保留給現有程式，v2.0 移除；`Std.Matrix`、`Std.Complex` 是一般數學，留在 Lee |
| 2026-12-25 | v1.4 的並行改為協作式執行緒（`Std.Thread`）：C runtime 的參照計數不是原子操作、VM 用 `Rc`，真正的 OS 執行緒要先改這兩者，留到 v1.x 完成後的效能階段；協作式執行緒的 API（`spawn`、`Chan`、`Mutex`、`Atomic`）之後改成真執行緒時不變。編碼與壓縮套件的往返定理只有 `Std.Hex`、`Std.Base64` 完成，其他（Utf8、Csv、Url、Toml、Deflate、Regex 語意）以測試驗證，定理移到 v1.5，作為證明自動化的試金石 |
| 2026-12-26 | v2.x 主題定為數學證明（使用者要求：「要改什麼都可以，在 v2.x 把數學證明都搞定」）；leemath #10（`rw` 收尾的 `rfl`）在 v2.0 改成與 Lean 相同 |
| 2026-12-26 | v1.x 在 v1.4.17 結束，v2.0.0 發布；未完成的 v1.x 項目移到 v2.x，排在數學項目之後 |

## 檢討（v2.52，2026-12-31）

逐項看過所有未勾的項目，結論：目前沒有高價值、值得立即做的改良，所以暫停；有新的需求（姊妹專案的需求清單、使用者的決定）再重新開始。

| 項目 | 判斷 |
|---|---|
| instance 只在 reducible 透明度下比對 | 等使用者決定（語意改變）；收益約 0.5 秒的冷檢查 |
| JIT（Cranelift） | 等使用者同意新依賴；`lee run -O` 已比 Lean 快 |
| 暫存器式 VM | VM 慢 `lean --run` 約 1.2–1.7 倍；是重寫直譯器的大工程，需要速度時用 `lee run -O` |
| unboxing、單態化、借用推論 | 原生程式已與 Lean 相當（bench/README.md）；收益小、工作量大 |
| 巢狀／互相結構遞迴 | 做法已記在上面；沒有姊妹專案需要 |
| 背景執行緒（leegui #5） | 要重新設計跨執行緒的值；leegui 目前有替代做法 |
| `omega`、`grind` 加強，往返定理，編譯器正確性定理 | 證明工具與研究性工作，依 leemath／leeda 的需求再做 |
| 暖檢查快照 | 0.35–0.42 秒，與 Lean 啟動相當 |
