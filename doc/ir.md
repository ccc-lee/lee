# 抹除後的程式：`.ir` 格式

`leec dump --ir FILE` 印出從 `main` 可達的、已抹除型別與證明的程式。這是 Rust 前端與用 Lee 寫的後端（`compiler/back`，M5）之間的介面：前端負責檢查與抹除，後端讀這份文字，做 A-normal form、lambda lifting、引用計數插入與 C 程式碼產生（`leec build`）。

```text
file  ::= item*                       每行一個 item
item  ::= (def "name" ir)
        | (prim "name" "primitive" arity)
        | (export "symbol" "name" arity)
ir    ::= xN                          區域變數
        | (global "name")
        | (nat 123)                   任意大小的自然數
        | (str "…")                   UTF-8 字串
        | erased                      型別、證明、或沒有計算內容的值
        | (fun (x1 x2) ir)
        | (app ir ir+)
        | (let xN ir ir)
        | (ctor tag ir*)              建構子：tag 是它在型別中的序號，參數已移除
        | (case ir ((x1 x2) ir)*)     第 i 個分支對應 tag i，綁定建構子的欄位
        | (panic "…")
```

字串的跳脫只有 `\"`、`\\`、`\n` 與 `\u{…}`（其他控制字元）。item 依照從 `main` 第一次到達的順序排列；`prim` 是由 VM 用 Rust 實作的 primitive，後端必須在 `runtime/` 提供同名、同語意的實作（見 [trust.md](trust.md) 的執行一節）。primitive 名稱 `ffi:CODES:sym` 是 `@[extern_c]` 的 C 函數 `sym`：`CODES` 是每個參數一個字元（`n` 數字，C 端 `uint64_t`；`s` 字串，C 端 `const char *`）、`>`、結果的字元（`n`、`s`，或 `u` 表示沒有結果），結尾的 `!` 表示 `IO` 動作（primitive 多一個 world 參數）。後端產生做這些轉換的包裝 `lee_ffi_sym`。`(export "sym" "name" N)` 放在最後（`leec build` 加上），要後端定義 C 函數 `uint64_t sym(uint64_t…)`，呼叫取 `N` 個 `Nat` 的 `name`。

## 值的表示

- `Nat` 是任意大小的自然數；`Char` 是 `ctor 0` 包一個 `Nat`。
- `String` 在 IR 中是不透明的值：只透過 `(str …)` 與 `String.*` primitive 產生與使用。對 `String` 做 `case` 時，它的唯一欄位是 `List Char`。
- `Array` 同理，`case` 時唯一欄位是 `List α`。
- 沒有欄位的建構子（`Bool.true`、`List.nil`）是 `(ctor tag)`。

## 例子

```text
(def "main" (app (global "IO.println") (str "hello, world")))
(prim "IO.println" "IO.println" 2)
```

`IO α` 抹除成接受一個 world 參數的函數，所以 `IO.println` 的 arity 是 2。

## 語意

`compiler/back/Sem.lee` 定義這個格式的意義：一個大步求值器，`leec run compiler/back/Sem.lee IN.ir` 執行 `main`，印出它印的東西（執行期錯誤在最後一行 `error: …`）。

- 值是自然數、字串、陣列、建構子（tag 與欄位）、閉包（環境、參數、本體），或還沒拿到全部參數的 primitive；`erased` 套用任何參數仍是 `erased`。
- `(app f a…)` 先求 `f` 再由左到右求參數；閉包與 primitive 只取需要的參數，多的套用到結果上，不夠的成為部分套用。
- `(global "n")` 每次都重新求 `def` 的本體（程式是純的，所以這與共用結果相同）。
- `case` 看值的方式：`Nat` 是 `zero`（tag 0）或 `succ n`（tag 1），字串是 `String.mk` 包一個 `List Char`，陣列是 `Array.mk` 包一個 `List`；`erased` 是只有一個建構子的命題的證明，走第一個分支，欄位都是 `erased`。
- primitive 的結果由 `lib/core` 中同名的定義計算，也就是證明所用的定義。

## 測試

`tests/run` 中有 `main` 的檔案，golden 測試都會跑 `leec dump --ir`，要求成功且每行是平衡的 s-expression；`ir_semantics` 測試再要求 `Sem.lee` 對這份輸出印出的與 VM 相同。
