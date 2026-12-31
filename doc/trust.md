# 信任基礎

這份文件列出 Lee 的每一種宣稱依賴哪些程式碼與假設。任何改動信任基礎的提交，都要同步更新這份文件。

## 目前狀態

| 宣稱 | 依賴 | 狀態 |
|---|---|---|
| 「這個項有這個型別」 | `lee-core`：`tc.rs`、`inductive.rs`、`nested.rs`（nested inductive 先翻成互遞迴區塊、檢查後再翻回；翻回的遞迴子型別會在有原型別的環境中重新檢查）、`level.rs`、`expr.rs`、`check.rs`、`env.rs`；`usage.rs`（次數檢查：被抹除的變數沒有在執行期被使用、線性變數恰好用一次）；`tc.rs` 的 K-like 歸約（`Prop` 中只有一個無欄位建構子的型別，如 `Eq`，其遞迴子在主要前提的型別與建構子相符時就歸約，與 Lean 相同）；`tc.rs` 的投影與 structure eta（`proj S i e` 只用於 structure-like 型別：一個建構子、無 index、非遞迴；`Prop` 的 structure 只能投影出證明；`proj S i (S.mk ps fs) ↦ fs[i]`；`e ≡ S.mk ps (proj S 0 e) …`；unit-like 型別（structure-like 且建構子沒有欄位，如 `Unit`、`PUnit`）的任兩個值在型別相同時定義相等，與 Lean 相同；遞迴子遇到非建構子的 structure 值時先 eta 展開，但不用於 `Prop`；規則與 Lean 相同）；`level.rs` 的 universe 比較（`imax` 化簡把重複項合併，避免指數爆炸）；`bignum.rs`（`Nat` 的原生運算必須與 `prelude.core` 的定義一致；v0.117 起包括 `Nat.land`／`lor`／`xor`／`shiftLeft`／`shiftRight`，`tests.rs` 在小的數上比對原生結果與定義展開的結果）；`tc.rs` 的位移比較（`x + k`，`k` 為字面量，含 `Nat.succ` 與 `Nat.add` 展開後的 `Nat.rec`，比較時減去字面量而不逐一展開 `succ`；這是 `k` 次 iota 歸約的捷徑，與 Lean kernel 的 `Nat.succ` 位移處理相同）；`tc.rs` 的同字面量 `Nat.rec` 比較（`Nat.rec m z s k` 兩邊的 `k` 是同一個字面量且其餘引數相等時直接相等，是一般的同餘，不展開 `k` 次）；`tc.rs` 的大字面量比較不展開（v0.126：`Nat.ble`／`beq`／`mod`／`div` 的引數不全是字面量、卻含超過 2^24 的字面量時，whnf 不展開它，例如 `Nat.ble (A + 2147483648) B`；展開會逐一走過 `succ`，必定超過步數上限。這只讓檢查更早放棄、比較改看引數，不會多接受任何項）；`tc.rs` 的快取（v2.42／v2.43：`delta_cache` 記住常數依 universe 引數實例化後的值；`eq_cache` 只記住**判定為相等**的項對，判定不等不記；兩者以項節點為 key，區域變數的 id 不重用、環境固定，`set_unfold` 會清掉它們）；rustc、標準函式庫、配置器 | M1 完成 |
| 「沒有證出 ⊥」 | `lee-check`（無快取，每次從頭檢查）；`--show` 印出的公理清單 | M1 完成 |
| 「商型別是一致的」 | `check.rs` 的 `init_quot`：確認 `Eq` 是通常的等式後，宣告 `Quot`、`Quot.mk`、`Quot.lift`、`Quot.ind`（型別固定，與 Lean 相同）；`tc.rs` 的 `reduce_quot`：`Quot.lift f h (Quot.mk r a) ↦ f a`、`Quot.ind p (Quot.mk r a) ↦ p a`。公理 `Quot.sound` 由 prelude 宣告，`lee-check` 預設接受，但 `--show` 會列出；`funext` 由它證明 | M8 |
| 「這個定理說的是這段文字」 | `print.rs`（`--show` 的輸出）；`syntax.rs` 不被信任：kernel 檢查的是它讀出的項，`--show` 印出的也是那個項 | M1 完成 |
| 「這段文字代表這個定理」 | elaborator（`lee-elab`），**不受任何檢查**；請用 `lee-check --show NAME` 閱讀陳述 | M2 完成 |
| 「`lee check`／`lee run` 用快取接受的宣告是對的」 | v2.39 起：快取目錄的內容（見規則 4，信任的快取）；`LEE_RECHECK=1` 或 `lee-check` 不依賴它 | v2.39 |
| 「從 Lean 匯入的定理成立」 | 只有 kernel：`lee-lean`（讀 `.olean`、翻譯）**不受信任**，翻出的每個宣告都由 `add_command` 檢查，輸出的 `.core` 可再交給 `lee-check`。Lean 的定義變成 `abbrev`；`unsafe`、`partial` 與 `propext`、`Classical.choice`、`Quot.sound` 以外的公理一律拒絕，依賴它們的宣告也拒絕；Lee prelude 已有的名稱（`Nat`、`Nat.add`…）不重新宣告，只比對型別（忽略隱式與次數標記）；`Nat.div`、`Nat.mod`（以及 `Nat.land`、`lor`、`xor`、`shiftLeft`、`shiftRight`）的 Lean 定義與 Lee 的不同時，以 `Lean.Builtin.Nat.div` 等名稱另外宣告並檢查（所以 Lean 關於 `/`、`%` 的定理說的是 Lean 的定義，不是 Lee 的；`Std.LeanNat` 證明兩者相等）。在 Lee 程式裡 `import Lean.…` 時，與 Lee 同名而內容不同的 Lean 宣告一律以 `Lean.n` 宣告，同名且相同（型別、值或建構子定義相等，由 kernel 比較）才當作同一個：認同只影響名稱，被認同的宣告仍是 Lee 那個已檢查過的。翻譯錯誤只會讓宣告被拒絕，或讓定理說的不是 Lean 的那一條：請用 `lee-check --show` 閱讀陳述 | M8 |
| 「`by` 區塊證明了目標」 | 只有 kernel：tactic（`tactic.rs`）產生一般的證明項，與手寫的項一樣交給 kernel 檢查；tactic 寫錯只會讓證明被拒絕。`unfold` 會把定義加到宣告的 `unfolding` 清單，`--show` 會列出 | M8 |
| 「`smt` 證明了目標」 | **z3**（外部 SMT 求解器）：`smt` 把目標與能翻譯的假設送給 z3，z3 回答 `unsat` 時，目標連同它用到的區域變數成為公理 `<定理>.smt_<k>`，在定理之前宣告。所以 z3 的每個宣稱都是具名公理：`lee-check` 預設拒絕公理（`--allow-axioms` 才接受），並列出它們；翻譯（`tactic.rs` 的 `smt_prop`／`smt_nat`）不必被信任，因為公理寫的是 Lee 的目標本身，信任的是「z3 對這個目標的判斷」 | v0.107 |
| 「次數 $0$ 的參數在執行期不需要」 | `usage.rs`；但 VM 與後端的抹除只依型別判斷（型別、證明），不依次數，所以違反次數不會產生錯誤的值 | M7 |
| 「`lee run` 的結果符合證明」 | 見下方〈執行〉 | M3 完成 |
| 「執行檔符合證明」 | 後端、C 編譯器、硬體 | 尚未實作 |
| 「電路符合證明」 | `Std.Rtl` 的 `Circuit.verilog`（Lee 寫的 SystemVerilog 印表機，未經證明；`tests/hw/` 以 Icarus Verilog 逐週期比對它的輸出與 `Circuit.run`）、Verilog 模擬器或合成工具、FPGA 工具鏈 | M11 開始 |

## 執行

`lee run` 執行的不是 kernel 檢查過的項，而是下列信任元件的產物：

- **runtime 版本**：遞迴定義在 kernel 裡是 `brecOn` 展開（well-founded 遞迴則是 `WellFounded.fix`，終止證明由 kernel 檢查），VM 執行的是 elaborator 另外產生、遞迴呼叫直接指向自己的版本。兩者由同一段原始碼產生，但沒有人檢查它們相等。`partial def` 與 `opaque` 在 kernel 裡的值是 `Inhabited.default`（`opaque f : T := v` 則是 `v`），只有 runtime 版本才有真正的內容；kernel 把它們記為 `Sealed`（`.core` 的 `opaque`），永不展開，所以沒有定理能談到它們的值（v1.4 起，見 [soundness.md](soundness.md) S1）。
- **`@[extern "prim"]`**：VM 用 Rust 寫的 primitive 取代定義（`bytecode.rs` 的 `Prim::lookup`、`vm.rs` 的 `prim`）。primitive 必須符合定義；`Nat.decEq` 是一例。kernel 內建的 `Nat` 運算也走這條路，與 kernel 的 `bignum.rs` 共用同一份實作。
- **有 Lee 定義的 `extern`**：`Array` 的 `ofList`、`empty`、`size`、`get!`、`getD`、`get?`、`set!`、`push`、`pop`，`Nat` 的 `land`、`lor`、`xor`、`shiftLeft`、`shiftRight`，以及 `String` 的 `append`、`length`、`push`、`beq`、`get?`、`take`、`drop`、`extract`、`isPrefixOf`、`toList`、`ofList`、`singleton`、`hash`：kernel 看到的是 `lib/core` 裡的 Lee 定義，VM 執行的是 primitive。兩者必須一致；`String` 的 primitive 由 `tests/run/strings.lee` 與 Lee 定義比對。
- **C 函數（`@[extern_c "sym"]`）**：執行時呼叫 C 函數 `sym`，證明看到的是 Lee 的定義本體；兩者一致**完全由使用者擔保**，C 程式碼不受任何檢查（可以有副作用、可以當掉、可以寫壞記憶體）。Lee 這邊只擔保轉換：數字參數與結果在 C 層是 `uint64_t`，elaborator 產生的包裝把 `UInt8`…`UInt64`、`Bool`、`Ptr` 轉成 `Nat`，結果再依型別寬度取模；`String` 以 NUL 結尾的複本傳入，回傳的 `const char *` 立刻複製（C 端的字串含 NUL 會被截斷）。`Ptr` 只是位址：用錯（重複 `free`、越界）是 C 的未定義行為，Lee 不檢查。結果型別為 `IO T` 的函數在動作執行時呼叫；其他的被當成純函數，VM 與原生執行檔都可能省略或重複呼叫，所以有副作用的 C 函數必須宣告成 `IO`（`ffi.rs` 用 `dlsym` 找符號；原生後端產生 `lee_ffi_<sym>` 包裝）。`@[export_c "sym"]` 反過來產生 C 可呼叫的 `uint64_t sym(uint64_t…)`，只在原生執行檔中存在；結果型別可以是數字的 `IO`，每次 C 呼叫時以 unit 世界執行一次（與 `main` 相同的執行方式），所以它的效果發生在 C 呼叫的當下。
- **`Std.Raw`（裸記憶體）**：`Raw.alloc`／`free`／`load64`／`store64`／`load8`／`store8` 是 primitive（VM 的 `vm.rs` 的 `raw`，原生執行檔的 `runtime/lee.c` 的 `lee_Raw_*`），位址是位元組位址（對齊的 64 位元與位元組存取是單一的 `volatile` 讀寫，所以也能存取記憶體對映的裝置暫存器，見 `lib/Os/Virt.lee`），除了拒絕位址 0 之外**完全不檢查**：錯的位址是未定義行為，與 C 相同。它們是 `IO` 動作，Lee 裡沒有模型，所以沒有定理談到它們；指標程式的證明經由模型（`Std.Sep`）與下一條的直譯器。它們標為 `@[unsafe]`：使用它們的定義必須也是 `@[unsafe]`，或標 `@[trusted]` 由作者擔保；`lee report FILE` 列出檔案的公理、`@[trusted]`／`@[unsafe]` 定義、帶 `Ptr` effect 的定義、primitive 與 C 函數，是檢查信任範圍的起點
- **`Ptr` effect（v2.19）**：參數或結果有 `Ptr` 的 `@[extern_c]` 函數，以及（不經過 `@[trusted]` 定義而）用到它們的定義，帶有 `Ptr` effect，`lee report` 的 `Ptr` 一欄列出它們。這不是錯誤（C 函式庫的包裝多半如此），但標了 `@[safe]` 的定義不能用到帶 `Ptr` effect 或 `@[unsafe]` 的定義：要經過一個 `@[trusted]` 的定義，由它的作者擔保那些指標的用法正確（`lee report` 列在 trusted）。這讓「指標用得對」從整個程式的責任縮小到 trusted 的那幾個定義
- **`Std.SepRun` 的直譯器**（`Sep.run`）：在真實記憶體上執行 `Std.Sep` 的指令，位址 `a` 是位元組位址 `8 * a` 的字組。證明（`Sep.rev_spec` 等）談的是 `Exec` 語意；`Sep.run` 在程式擁有的格子上與 `Exec` 一致（包括 `alloc` 給出清為 0 的新格子、`while`／`ite` 以 0 為假）是**信任**的，沒有證明，記憶體操作本身是 `Std.Raw`（`Sep.rawMem`）或使用者的 C 函數。燃料用完時回傳 `none`，不會給出錯的結果
- **`Op::Move`**：變數在一條路徑上最後一次使用時，VM 把值移出 slot 而不複製，讓只被參照一次的陣列能原地更新。這只改變共享，不改變值；錯誤的移動會讓程式讀到 `Erased` 而當掉，不會產生錯誤的值。
- **`deriving`**：遞迴型別的 `BEq`、`Repr`、`Hashable` 產生為 `partial def`，kernel 只看到 `Inhabited.default`，證明無法展開它們。
- **商型別**：`Quot.mk r a` 在執行期就是 `a`，`Quot.lift f h q` 就是 `f q`。
- **`@[macro_inline]`**：erasure 把這些定義代入後再抹除，讓 `cond`、`ite`、`dite`、`and`、`or` 的分支只在需要時才求值。代入本身是 β 化簡，不改變值。
- **erasure**（`erase.rs`）：判斷一個項是型別或證明時用 kernel 的 `TypeChecker`，把它換成 `Erased`。判斷錯會讓程式在執行時當掉（`case on a value that is not data`），不會產生錯誤的值。
- **bytecode 編譯器與 VM**（`bytecode.rs`、`vm.rs`）。
- `IO α` 在 kernel 裡是不透明定義 `Unit → α`；證明看不到 IO 動作的效果。

`lee build` 產生的執行檔另外信任：

- **匯出**（`export.rs`）：把 erasure 的結果寫成 `.ir` 文字（[ir.md](ir.md)）。它與 VM 共用 `global_ir`，所以兩者執行同一份抹除結果。
- **Lee 後端**（`compiler/back/Back.lee`，由 VM 執行）：A-normal form、lambda lifting、引用計數插入、C 程式碼產生。引用計數錯誤會造成記憶體洩漏或 use-after-free，不是錯誤的值，但 use-after-free 可能讀到任何東西。
- **檔案系統與行程的 primitive**（`IO.fsRead`、`fsWrite`、`fsAppend`、`fsRemoveFile`、`fsRemoveDir`、`fsCreateDir`、`fsReadDir`、`fsRename`、`fsKind`、`errno`、`errmsg`、`eprint`、`exit`）：`opaque` 的 `IO` 動作，Lee 裡沒有模型，所以沒有定理談到它們；VM 與 C runtime 各實作一份，`tests/run/fs.lee` 比對兩者。
- **C runtime**（`runtime/lee.c`）：值的表示、引用計數、大數運算，以及與 VM 同名的 primitive。primitive 必須與 VM 一致；golden 測試比對每個 `tests/run` 程式在 VM 與原生執行檔的輸出，也比對 VM 與 `compiler/back/Sem.lee`（`.ir` 的語意，primitive 由 `lib/core` 的定義計算）的輸出。這些是測試，不是證明。
- **C 編譯器**（`cc`）與 C 標準函式庫、pthread。

M14 用經過驗證的後端取代這一節的大部分內容。

## 規則

1. **整數溢位**：所有 profile 都開啟 `overflow-checks`（見根目錄 `Cargo.toml`）。kernel 中的計數器使用 `u64` 或 checked 運算。
2. **`lee-check` 只依賴 `lee-core`**：它的 `Cargo.toml` 不得加入其他相依套件。
3. **`lee-core` 不使用外部 crate。**
4. **快取**（v2.39 起是**信任的快取**，使用者決定）：快取目錄（`~/.lee/cache/proofs/`，或 `LEE_CACHE_DIR`）**必須可信**，只有自己能寫入。條目是宣告的二進位形式（v2.40 起，`lee_elab::cache_bin`：名稱、universe、項各一張表，共用的子項只存一次；讀取時檢查每個索引，格式不對就當作沒有條目；舊的 `.core` 文字條目仍可讀），先寫暫存檔再 rename。有兩種 key：
   - **依情境的 key**：版本＋宣告名稱＋已匯入檔案的雜湊（依匯入順序）＋所在模組全文的雜湊＋宣告的原始碼＋elaboration 階段。這些決定了 elaboration 看到的一切，所以命中的條目就是這個 kernel 在同樣的情境下檢查過的結果：定義（型別、值、執行期本體）與定理以 `lee_core::check::add_trusted` 加入環境，**kernel 不再檢查**（只檢查名稱未重複、項是封閉的）。只有 elaboration 沒有產生訊息、沒有用到 tactic 公理的宣告才會存。
   - **只看文字的 key**（v0.130 的證明快取）：版本＋定理名稱＋原始碼。命中時仍重新 elaborate 敘述並要求與快取的敘述逐字相同，證明照常交給 kernel 檢查（例如匯入的定義改了，敘述文字不變而證明失效，kernel 會拒絕）；通過後才另存一份依情境的條目。
   - 後果：快取被竄改時，依情境的條目可以讓錯的定義或證明被接受（例如把定義的值換成另一個同型別的函數），所以快取目錄與 Lee 的執行檔同樣屬於信任基礎；過期或損壞的條目（讀不出來）只會讓宣告重新 elaborate。
   - 不信任快取時：`LEE_RECHECK=1`（不讀依情境的條目，只用只看文字的條目：敘述重新 elaborate 並比對、證明由 kernel 檢查，即 v2.39 以前的保證）、`LEE_CACHE_DIR=`（空字串，完全不用快取），或用 `lee-check`（不讀快取，每次從頭檢查；「沒有證出 ⊥」只依賴它）。
5. **公理**：只能由專案以名稱開啟，並出現在 `lee report --json` 與 `lee-check --show` 的輸出中。唯一的例外是 `Quot.sound`（標準的商型別公理）：`lee-check` 預設接受它，`--show` 仍會列出。`propext` 與 `Classical.choice` 在 `lib/Std/Classical.lee`，要 `import Std.Classical` 才有，`lee-check` 需要 `--allow-axioms propext,Classical.choice`。
