# `.core` 格式

`.core` 是 Lee kernel 的輸入格式：elaborator 的輸出、`lee-check` 的輸入，也是自舉時比對用的格式。

- **解析器不被信任**：kernel 檢查解析出來的結果；`lee-check --show` 印出 kernel 實際看到的陳述。
- **正規化印出**：`lee_core::print` 的輸出是固定的；印出後再解析、再印出，結果逐位元相同。宣告群組的內容雜湊是這段文字的 SHA-256。

## 詞法

| 元素 | 寫法 |
|---|---|
| 註解 | `--` 到行尾 |
| 名稱 | 字母、數字、`_`、`'`、`!`、`?`，以 `.` 連接：`Nat.add` |
| 數字 | `0`、`42`、`1_000`（`Nat` 字面量，任意大小） |
| 符號 | `( ) { } [ ] : := => → -> , \| ; + λ ∀` |
| 關鍵字 | `fun let Sort Type Prop axiom def abbrev opaque theorem inductive mutual end unfolding max imax _` |

## 項

```text
term   ::= fun binder+ => term
         | binder+ → term                  -- 依賴函數型別（Π）
         | ∀ binder+, term
         | let x : term := term; term
         | app → term                      -- 非依賴函數型別
         | app
app    ::= atom atom*
atom   ::= name | name.{level, …} | number | Prop | Type | Sort level-atom | ( term )
binder ::= ( mult? x+ : term )             -- 顯式
         | { mult? x+ : term }             -- 隱式
         | [ mult? x+ : term ]             -- instance
mult   ::= 0 | 1                           -- 省略表示 ω（不限次數）
```

- 名稱先找區域綁定，再找全域常數。
- `Type` 是 `Sort 1`，`Prop` 是 `Sort 0`。
- 有 universe 參數的常數必須寫出全部 universe 引數：`Eq.{1}`、`List.{u}`。
- binder 的 `info`（顯式／隱式／instance）只給 elaborator 用，kernel 忽略。次數 `mult` 在 M7 之前不被檢查，但兩個 Π 型別的次數不同時，它們不相等。

## Universe

```text
level      ::= max level-atom level-atom | imax level-atom level-atom | level-atom (+ number)*
level-atom ::= number | name | ( level )
```

`imax u v` 在 `v = 0` 時是 `0`，否則是 `max u v`。

## 宣告

```text
axiom NAME lparams? : TYPE
def NAME lparams? : TYPE (unfolding NAME+)? := VALUE
abbrev NAME lparams? : TYPE := VALUE
opaque NAME lparams? : TYPE (unfolding NAME+)? := VALUE
theorem NAME lparams? : PROP (unfolding NAME+)? := PROOF
inductive NAME lparams? binder* : TYPE (| CTOR : TYPE)*
mutual inductive … inductive … end
lparams ::= .{u, v, …}
```

| 宣告 | kernel 是否展開它的值 |
|---|---|
| `abbrev` | 一律展開 |
| `def` | 只在列出 `unfolding NAME` 的宣告裡展開 |
| `opaque` | 永不展開，也不能列在 `unfolding`（v1.4 起；Lee 的 `partial def`、`opaque`：值只證明型別有元素，不一定是執行的內容） |
| `theorem` | 永不展開（證明無關性讓這不影響任何事） |

`theorem` 的型別必須是命題（型別在 `Prop` 裡）。

### 歸納型別

`inductive` 標頭中的 binder 是**參數**；冒號後的型別寫出**索引**與結果的 universe。建構子的型別寫在參數的作用域內，不重複寫參數；建構子名稱自動加上型別名稱作為前綴。

```text
inductive Vec.{u} (α : Sort (u+1)) : Nat → Sort (u+1)
  | nil : Vec.{u} α 0
  | cons : (n : Nat) → α → Vec.{u} α n → Vec.{u} α (Nat.succ n)
```

kernel 會檢查：

- 所有型別的參數相同，結果的 universe 相同；
- 嚴格正性（strict positivity）：區塊內的型別只能出現在欄位型別最後的結論位置，而且參數不變；巢狀出現（例如 `List Rose`）目前會被拒絕；
- 欄位的 universe 不超過型別的 universe（`Prop` 例外）；
- 建構子回傳區塊內對應的型別。

每個型別 `T` 會產生遞迴子 `T.rec`，引數依序為：參數、所有 motive、所有建構子的 minor premise、索引、主要引數。若可以大消去（large elimination），`T.rec` 的第一個 universe 參數是 motive 的 universe（名稱為 `u_elim`）。

`Prop` 中的型別只能消去到 `Prop`，除非它不是 mutual、而且沒有建構子，或只有一個建構子，且其每個欄位要嘛是證明，要嘛出現在結果型別的索引中（例如 `Eq`、`And`、`False`）。

## Prelude

每個環境都從 `crates/lee-core/src/prelude.core` 開始：`Bool`、`Nat`，以及 `Nat.add`、`sub`、`mul`、`div`、`mod`、`pow`、`beq`、`ble`。kernel 在字面量上用原生運算計算這些函數；原生運算與 prelude 定義的一致性由 `lee-core` 的測試在大量輸入上比對。任何輸入都不能重新宣告這些名稱。

## `lee-check`

```sh
lee-check FILE.core…                       # 依序檢查
lee-check --show NAME FILE.core…           # 印出 NAME 的陳述、它依賴的定義，以及公理
lee-check --allow-axioms A,B FILE.core…    # 允許這些公理
lee-check --hashes FILE.core…              # 印出每個宣告群組的內容雜湊
```

結束碼：0 通過、1 拒絕、2 呼叫錯誤或檔案無法讀取、3 達到步數上限。
