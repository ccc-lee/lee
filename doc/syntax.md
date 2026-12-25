# Lee 語法規格

這份文件描述 Lee 的剖析器（`crates/lee-syntax`）實際接受的表面語法。Lee 的語法長得像 Lean 4，但不是 Lean：這裡只寫 Lee 接受的寫法，Lean 有而 Lee 沒有的，會明白標出。

本文件以程式碼為準：詞法依 `lexer.rs`，文法與縮排依 `parser.rs`，運算子依 `parser.rs` 的 `binop_info` 與 `notation.rs`。兩者不一致時，是文件錯了。

標成 `lee` 的程式碼區塊都是完整的原始檔，`lee check` 必須接受；片段或被拒絕的寫法標成 `text`。

全部文法集中成一份 EBNF、以及哪些部分 EBNF 寫不出來，見 [grammar.md](grammar.md)。

## 目錄

- [0. 記號](#0-記號)
- [1. 詞法](#1-詞法)
- [2. 縮排](#2-縮排)
- [3. 宣告](#3-宣告)
- [4. 項](#4-項)
- [5. 模式與 match](#5-模式與-match)
- [6. do 區塊](#6-do-區塊)
- [7. Tactic](#7-tactic)
- [8. 運算子優先序與結合性](#8-運算子優先序與結合性)
- [9. 與 Lean 不同之處](#9-與-lean-不同之處)

---

## 0. 記號

文法用下列記號寫在 `text` 區塊裡：

| 寫法 | 意義 |
|---|---|
| `"def"`、`":="`、`"\|"` | 字面 token（關鍵字或符號），照寫。Lee 本身的 `\|`、`[`、`{`、`(` 一律加引號 |
| `term`、`binder` | 非終端符號（英文小寫，可含 `_`） |
| `NAME`、`NUM`、`STR`、`CHAR`、`SCI` | 詞法單元：名稱、整數、字串、字元、小數 |
| `[ x ]` | `x` 可有可無 |
| `{ x }` | `x` 重複零次以上 |
| `x \| y` | 二選一 |
| `( x )` | 分組 |
| `x ,*` | 以逗號分隔的零個以上 `x` |
| `x ,+` | 以逗號分隔的一個以上 `x` |
| `-- …` | 說明 |

文法只描述 token 的順序；行與欄的限制另外寫在第 2 節與各條規則的說明中。

---

## 1. 詞法

### 1.1 原始檔與空白

原始檔是 UTF-8 文字。詞法分析以 Unicode 字元為單位；位置記成「行:欄」，從 1 起算，**欄以字元計**：一個 tab 或一個全形字都只算一欄。縮排請只用空白。

空白是 Unicode 的任一空白字元（`char::is_whitespace`），包括換行。每個 token 記錄它前面是否緊接著空白；這只影響三件事：`.`（見 [4.6](#46-投影與點號)）、模式中的 `@`（見 [5.1](#51-模式)），以及 `.{`（見 [1.3](#13-名稱)）。

### 1.2 註解

| 形式 | 說明 |
|---|---|
| `-- …` | 到行尾 |
| `/- … -/` | 區塊註解，可以巢狀；沒有關上是錯誤 |
| `/-- … -/` | 文件註解；對剖析器就是區塊註解，`lee doc` 把它當成下一個宣告的說明 |
| `/-! … -/` | 模組說明；對剖析器同樣是區塊註解 |

註解在任何 token 可以開始的地方開始：`a--b` 是 `a` 加上註解。字串裡的 `--` 不是註解。

```lee
/-! 模組說明 -/

/-- `two` 的說明 -/
def two : Nat := 2 -- 行尾註解

/- 外層 /- 內層 -/ 仍在外層註解中 -/
def three : Nat := two + 1
```

### 1.3 名稱

```text
NAME       = part { "." part }          -- 點號前後不得有空白
           | "«" 任意非 » 字元 "»"
part       = ident_start { ident_rest }
ident_start = Unicode 字母（λ、Π、Σ 除外）| "_"
ident_rest  = ident_start | 0-9 | "'" | "!" | "?" | ₀-₉
```

- `Nat.succ`、`List.map` 這種帶點的名稱是**一個** token。`.` 後面必須緊接著字母或 `_` 才算名稱的一部分，所以 `p.1` 是 `p`、`.`、`1` 三個 token。帶點的名稱是命名空間路徑還是欄位投影（`xs.length`），由 elaborator 決定。
- `«…»` 取得括號中的原文（可以有空白），不再切分。
- `λ` 是 `fun` 的符號；`Π`、`Σ` 既不是名稱也不是符號，出現就是詞法錯誤。
- `!` 與 `?` 可以出現在名稱中：`a!=b` 會切成 `a!`、`=`、`b`。運算子兩邊請加空白。
- 單獨的 `_` 是洞（hole），`_x` 是名稱。
- 名稱後面緊接 `.{`（中間無空白）是明示 universe：`List.{0}`、`def f.{u}`。
- 上標數字（`²`）不是名稱字元；它只能當使用者定義的後綴運算子（見 [3.12](#312-運算子與-notation)）。

```lee
def x₁ : Nat := 1
def x' : Nat := 2
def ok? : Bool := true
def get! : Nat := 3
def «two words» : Nat := 4
def 數量 : Nat := x₁ + x' + get! + «two words»
```

### 1.4 關鍵字

下列名稱是保留字，不能當名稱使用（來自 `lexer.rs` 的 `KEYWORDS`）：

```text
abbrev    axiom       break       by          class       continue
decreasing_by         def         deriving    do          else
end       ensures     ensures_by  example     export      extends
for       from        fun         have        if          import
in        inductive   instance    let         match       mut
mutual    namespace   noncomputable           opaque      open
partial   private     Prop        protected   requires    return
section   show
Sort      termination_by          then        theorem     Type
unfolding unless      universe    variable    where       with
```

下列字只在特定位置有特殊意義，其他地方是普通名稱：`at`、`only`（tactic 中）、`rec`（`let` 之後，見 [4.9](#49-letshowhave)）、`max`、`imax`（universe 中）、`priority`、`low`、`mid`、`default`、`high`（`instance` 中）、`macro`、`macro_rules`、`syntax`、`declare_syntax_cat`、`notation`、`infix`、`infixl`、`infixr`、`prefix`、`postfix`（宣告開頭）、`result`（`ensures` 中，由 elaborator 處理）、`scoped`（`instance` 之前）、`generalizing`（`induction` 中）、所有 tactic 名稱。

### 1.5 數字

```text
NUM = dec | ("0x" | "0X") hex { hex | "_" } | ("0o" | "0O") oct { oct | "_" }
    | ("0b" | "0B") bin { bin | "_" }
dec = 0-9 { 0-9 | "_" }
SCI = dec [ "." 0-9 { 0-9 | "_" } ] [ ("e" | "E") [ "+" | "-" ] 0-9 { 0-9 } ]
                                     -- 至少要有小數部分或指數其中之一
```

- `_` 是分隔符號，不影響值：`1_000_000`。
- 十六進位、八進位、二進位的前綴是 `0x`、`0o`、`0b`（大寫亦可）；它們之後不讀小數部分與指數（`0x1.5` 是 `0x1` 的投影 `.5`，因而是錯誤）。
- 小數點後必須是數字：`1.` 是 `1` 後接 `.`。緊接在 `.` token 之後的數字不讀小數部分與指數，所以 `p.1.2` 是兩次投影。
- 沒有負數字面量：`-3` 是前綴 `-` 套用到 `3`。
- 整數字面量 `NUM` 的型別由 elaborator 依 `OfNat` 決定，沒有其他線索時是 `Nat`。小數 `SCI` 讀成 `OfScientific.ofScientific m e? k`（尾數、指數正負、指數），沒有其他線索時是 `Float`。

```lee
def a : Nat := 1_000 + 0xFF + 0b1010 + 0o17
def b : Float := 2.5
def c : Float := 1e-3 + 6.02E23
def d : Nat × Nat := (3, 4)
def e : Nat := d.1 + d.2
```

### 1.6 字元與字串

```text
CHAR = "'" 任一字元 "'" | "'" "\" esc "'"
STR  = '"' { 非 " 非 \ 的字元 | "\" esc } '"'
esc  = "n" | "t" | "r" | "0" | "\" | '"' | "'"
     | "x" hex hex             -- 恰好兩位十六進位，值小於 0x80
     | "u" "{" hex { hex } "}"  -- 一到六位十六進位，須是 Unicode 純量值
```

- 跳脫序列只有上面幾種：`\n`、`\t`、`\r`、`\0`、`\\`、`\"`、`\'`、`\xHH`、`\u{H…}`，插值字串另有 `\{`；其他（`\xFF`、`\u0041`）都是錯誤。
- 字串可以跨行，換行照原樣保留。
- 字元字面量的判斷：`'` 之後第二個字元是 `'`，或第一個字元是 `\`。其餘的 `'` 只能出現在名稱裡（`x'`）。

**字串插值**：名稱 `s!` 後接字串字面量（中間可以有空白）是插值字串。

```text
interp = "s!" STR      -- STR 中 { term } 是要插入的項
```

- 先在原文中找 `{ … }`，再處理其餘部分的跳脫；大括號可以巢狀計數，`{` 到對應的 `}` 之間的文字以**新的剖析器**讀成一個項（不受外層縮排影響）。沒有對應 `}` 的 `{` 是錯誤。
- 字面的 `{` 寫成 `\{`（`\u{7b}` 也是字面的 `{`）。單獨的 `}` 是普通字元。
- 項裡可以直接寫字串字面量（v1.4 起）：`s!"{f "x"}"`、`s!"{"{" ++ "}"}"`。在 `{ … }` 之內，`"` 開始的是項的字串，不會結束外層字串，裡面的大括號也不計數。舊寫法 `\"`（`s!"{f \"x\"}"`）仍然接受。

```lee
def name : String := "Lee"
def greet : String := s!"hello, {name}! {1 + 2} {String.length "ab"} {String.length \"cd\"} \{braces}"
def tab : Char := '\t'
def lines : String := "a\nb\\c \"q\""
def esc : String := "\x41\u{3b1}\u{1F600}"
def bigA : Char := '\x41'
```

### 1.7 符號

內建符號（最長者優先）：

```text
<;>  <$>  <<<  >>>  &&&  |||  ^^^  ...  :=  =>  ->  <-  <|  |>  >>=  `(
==   !=   <=   >=   &&   ||   ++   ::   ..  ⟨   ⟩   (   )   {   }   [   ]
,    :    ;    |    .    @    _    +    -   *   /   %   ^   <   >   =   !
→    ←    ↔    ∧    ∨    ¬    ≠    ≤    ≥   ×   ∘   ∀   ∃   λ   ▸   $   #
·    ?    &    ∈    ∉    ⊢
```

- ASCII 寫法與 Unicode 寫法等價：`->` 即 `→`，`<-` 即 `←`，`<=` 即 `≤`，`>=` 即 `≥`，`$` 即 `<|`。
- 使用者用 `infixl` 等宣告的運算子符號也是 token；比內建符號**長**時優先（例如使用者的 `+++` 勝過 `++`）。
- `...`、`..`、`&` 會被切成 token，但目前沒有任何文法用到它們。
- `` `( `` 只出現在 `macro` 與 `macro_rules` 中。
- `_` 實際上總是讀成名稱 token `_`（見 1.3）。

---

## 2. 縮排

Lee 用欄位決定一個結構在哪裡結束。規則全部來自剖析器的「框架」（frame）堆疊。

### 2.1 模型

每個框架有三個欄位：

| 欄位 | 意義 |
|---|---|
| `min_col` | 最小欄：欄位 ≥ `min_col` 的 token 可見 |
| `exc_col` | 例外欄：恰好在這一欄的 `\|`、`then`、`else` 也可見 |
| `start` | 某個特定 token（一個陳述或 tactic 的第一個 token）不論欄位都可見 |

剖析器只看最上層的框架。**不可見的 token 對目前的結構而言就是輸入的結尾**：結構在那裡結束，剖析回到外層，外層用自己的框架重新判斷同一個 token。

建立框架的方式有三種：

- `indented(c)`：新框架的 `min_col` 是 `max(c, 外層 min_col)`，沒有例外欄。縮排只會越來越深。
- `no_layout`：`min_col = 0`，沒有例外欄；括號內使用，所有 token 都可見。
- 特別的框架：`if`、`do` 區塊、tactic 序列、`termination_by` 等，各自說明於下。

錯誤訊息中的「the end of the expression (the next token, at L:C, is not indented enough)」就是指 L:C 的 token 不可見。

### 2.2 宣告層

- 每個宣告（含修飾字 `@[…]`、`private`、`protected`）必須從**第 1 欄**開始。不是第 1 欄的 token 出現在宣告該開始的地方，就是錯誤（「a declaration must start at the beginning of a line」）。
- 宣告的內容在 `min_col = 2` 的框架中剖析：**宣告的第二行起，每一行至少縮排一格**。第 1 欄的 token 結束這個宣告。
- 例外：`where`、`termination_by`、`decreasing_by`、`ensures_by`、`deriving` 可以寫在第 1 欄，仍屬於上面的宣告。
- 修飾字可以獨佔一行，宣告的關鍵字寫在下一行的第 1 欄。

```lee
@[simp]
theorem one_eq : 1 = 1 := rfl

def long (a b : Nat) : Nat :=
  a +
  b
```

```text
def bad : Nat := 1 +
2              -- 錯誤：第 1 欄的 2 不可見，`1 +` 缺右運算元
```

### 2.3 括號

在 `( )`、`[ ]`、`{ }`、`⟨ ⟩`、`#[ ]`、binder 群組、`.( )` 之內，縮排不起作用（`no_layout`）：內容可以從任何一欄開始，包括第 1 欄。但括號內部若再出現 `do`、`by`、`match` 的分支等，它們會再建立自己的框架。

```lee
def xs : List Nat := [1,
2, 3]

def y : Nat := (1 +
2)
```

### 2.4 `let` 與 `have`

`let` 位於第 `c` 欄時：

- 名稱之後的型別與值在 `indented(c + 1)` 中剖析：值的續行必須比 `let` 更右邊。
- 之後的主體在 `indented(c)` 中剖析：主體可以寫在與 `let` 同一欄的下一行。
- 值與主體之間可以寫 `;`，就能寫在同一行。

`have` 相同。

```lee
def f (n : Nat) : Nat :=
  let a := n
    + 1
  let b := a * 2; b + a
```

```text
def f (n : Nat) : Nat :=
  let x := n
  + 1          -- 錯誤：`+` 在第 3 欄，值已在此結束；主體不能以 `+` 開始
  x
```

### 2.5 `match` 的分支

- 分支的 `|` 必須在目前框架中可見。
- `|` 位於第 `c` 欄時，`=>` 之後的右邊在 `indented(c + 1)` 中剖析：右邊的續行必須比 `|` 更右邊。
- 因此巢狀 `match` 的分支要比外層分支的 `|` 縮排更深；遇到外層的 `|`（不可見於內層分支的右邊）時，內層結束。

```lee
def f (x y : Nat) : Nat :=
  match x with
  | 0 =>
    match y with
    | 0 => 1
    | _ => 2
  | _ => 3
```

### 2.6 `if`

項中的 `if` 位於第 `c` 欄時：

- 條件與 `then` 分支在框架 `min_col = max(外層, c + 1)`、`exc_col = c` 中剖析：續行要比 `if` 更右，但第 `c` 欄的 `then`、`else` 可見。
- `else` 分支在框架 `min_col = 外層`、`exc_col = c` 中剖析。
- `else if`：內層 `if` 沿用外層 `if` 的欄當作 `c`，所以整串 `else if` 可以對齊同一欄。
- 在括號之內（外層框架是 `no_layout`）的 `if` 不加任何欄位限制。

```lee
def sign (n : Nat) : Nat :=
  if n == 0 then 0
  else if n == 1 then
    1
  else
    2

def g (n : Nat) : Nat :=
  if n == 0
  then 1
  else 2
```

`do` 區塊中的 `if` 陳述有自己的規則，見 [6.3](#63-if-與-unless)。

### 2.7 陳述序列：`do` 區塊與 tactic 序列

`do` 區塊與 tactic 序列（`by` 之後、`·` 之後、`cases` 的分支等）使用同一套規則。設第一個陳述的第一個 token 在第 `c` 欄（它必須在外層框架中可見；可以和 `do`、`by` 在同一行）：

1. 每個陳述在框架 `min_col = c + 1`、`exc_col = c`、`start = 該陳述的第一個 token` 中剖析。所以陳述的續行要比 `c` 更右；第 `c` 欄的 `then`、`else`、`|` 仍屬於這個陳述。
2. 陳述結束後，若下一個 token 是 `;`，接著讀下一個陳述。
3. 否則，若下一個 token 恰好在第 `c` 欄、行號大於本陳述第一個 token 的行號、且在外層框架中可見，它開始下一個陳述。tactic 序列中，第 `c` 欄的 `|` 不開始新的 tactic（它屬於外層的 `cases … with` 等）。
4. 否則序列結束。

```lee
def main : IO Unit := do
  let x := 1
  IO.println
    (toString x)
  IO.println "a"; IO.println "b"

def g : IO Nat := do let a := 1
                     pure a

theorem t (p q : Prop) (hp : p) (hq : q) : p ∧ q := by
  constructor
  · exact hp
  · exact hq
```

### 2.8 其他位置

| 位置 | 規則 |
|---|---|
| `structure` 的欄位 | 欄位名稱在第 `c` 欄時，型別與預設值在 `indented(c + 1)` 中 |
| `instance … where` 的欄位 | 欄位名稱在第 `c` 欄時，值在 `indented(c + 1)` 中 |
| `where` 的輔助定義 | 名稱在第 `c` 欄時，簽名在 `indented(c)`、本體在 `indented(c + 1)` 中 |
| `termination_by`、`decreasing_by`、`ensures_by` | 關鍵字在第 `c` 欄時，內容在 `min_col = c + 1` 的框架中（第一個 token 例外，可以在同一行） |
| `calc` 的步驟 | 一步的證明結束於：下一行以 `_` 開頭時，證明只能用比那個 `_` 更右的欄 |
| 應用 | 引數一直讀到不可見的 token 為止：可見的下一行會被當成更多引數 |

---

## 3. 宣告

### 3.1 檔案

```text
file = { decl }                  -- 每個 decl 從第 1 欄開始
decl = modifiers decl_body
     | command
modifiers = { attributes | "private" | "protected" | "noncomputable" | "scoped" }
                                 -- scoped 只放在 instance 前；noncomputable 不影響意義
```

宣告的種類：

```text
decl_body = def_like | axiom | inductive | structure | mutual
          | namespace | section | end | open | export | universe | variable | import
          | infix_decl | notation_decl | macro_decl
```

### 3.2 修飾字與屬性

```text
attributes = "@" "[" attr ,+ "]"
attr       = NAME { NAME | STR }      -- 屬性名稱，加上名稱或字串引數
```

剖析器接受任何屬性名稱。elaborator 目前認得的有：

| 屬性 | 意義 |
|---|---|
| `simp` | 定理加入 `simp` 規則；用在 `def` 上等同 `reducible` |
| `reducible` | 定義在任何地方都展開 |
| `instance`、`class` | 把定義登記為 instance／把結構登記為 class |
| `macro_inline` | 呼叫處展開 |
| `extern "prim"` | VM 用內建 primitive 取代定義 |
| `extern_c "sym"`、`export_c "sym"` | C 函數介面（見 `skills/lee/SKILL.md`） |
| `unsafe`、`trusted` | 不安全定義與其擔保者 |

其餘名稱（例如 `inline`）會被剖析器接受，但不起作用。`private` 與 `protected` 目前也只被剖析、記在語法樹中，elaborator 不使用它們。

```lee
@[reducible] def two : Nat := 2
@[simp] theorem two_eq : two = 2 := rfl
private def secret : Nat := 7
protected def Nat.myDouble (n : Nat) : Nat := 2 * n
@[extern_c "lee_add"] def add64 (a b : UInt64) : UInt64 := a + b
```

### 3.3 `def`、`theorem`、`abbrev`、`example`、`opaque`、`partial def`、`instance`

```text
def_like = ("def" | "theorem" | "abbrev" | "opaque" | "partial" "def") NAME def_rest
         | "example" def_rest
         | "instance" [ "(" "priority" ":=" prio ")" ] [ NAME ] def_rest
prio     = "low" | "mid" | "default" | "high" | NUM     -- 100、500、1000、10000

def_rest = [ univ_params ] { binder_group } [ ":" term ]
           { contract }
           [ "unfolding" { NAME } ]
           body
           { termination }
           [ "where" { where_helper } ]
           { termination }
univ_params = ".{" NAME ,+ "}"
body = ":=" term
     | arm { arm }                                -- 以模式定義，見 5.2
     | "where" { NAME { binder } (":=" term | arm { arm }) }   -- 只限 instance
     | (無)                                        -- 只限 opaque
```

- 宣告的參數只能是 binder 群組（`(x : T)`、`{x : T}`、`[C α]` 等，見 [4.2](#42-binder)）；`def f x := x` 這種裸名稱參數不被接受。
- `instance` 的名稱可省；下一個 token 是非關鍵字名稱時才當成名稱。`example` 沒有名稱。
- `unfolding a b` 讓證明可以展開 `a`、`b`（Lee 的定義預設不透明）。
- `instance … where` 的欄位可以有裸名稱參數：`add a b := …` 即 `add := fun a b => …`。
- `opaque` 可以沒有本體。

```lee
def add (a b : Nat) : Nat := a + b
theorem add_zero' (n : Nat) : add n 0 = n unfolding add := rfl
abbrev N := Nat
example : (2 : N) = 2 := rfl
opaque seed : Nat
partial def grow (n : Nat) : Nat := if n > 100 then n else grow (n * 2)
def id'.{u} {α : Sort u} (a : α) : α := a

structure P where
  x : Nat
  y : Nat

instance : Add P where
  add p q := ⟨p.x + q.x, p.y + q.y⟩
instance (priority := low) pInh : Inhabited P := ⟨⟨0, 0⟩⟩
```

### 3.4 契約：`requires`、`ensures`、`ensures_by`

```text
contract    = "requires" [ NAME ":" ] term
            | "ensures" term                 -- 用 result 指函數的值
termination = "termination_by" [ { NAME } "=>" ] term
            | "decreasing_by" tactic_seq
            | "ensures_by" tactic_seq
```

契約子句寫在型別之後、`:=` 之前，習慣上各佔一行。`ensures_by` 寫在本體之後，證明 `f.spec`。

```lee
def clampHi (hi x : Nat) : Nat
    ensures result ≤ hi :=
  if x ≤ hi then x else hi
  ensures_by
    unfold clampHi
    split
    · assumption
    · exact Nat.le_refl hi

def half (n : Nat) : Nat
  requires n % 2 = 0
  := n / 2
```

### 3.5 `termination_by` 與 `decreasing_by`

`termination_by m` 給出一個 `Nat` 量度；以模式定義的函數用 `termination_by x y => m` 為最後幾個參數命名。`decreasing_by` 給出遞減的證明。兩者都可以寫在第 1 欄。

```lee
import Std.Arith

def sumTo (n : Nat) : Nat :=
  if h : n = 0 then 0 else n + sumTo (n - 1)
termination_by n
decreasing_by omega

def count : Nat → Nat
  | 0 => 0
  | k + 1 => count k + 1
termination_by k => k
```

### 3.6 `where`

`where` 之後是輔助定義，每個是 `NAME [univ_params] { binder_group } [: T]`，接 `:= term` 或分支。輔助定義不能有修飾字、契約或 `termination_by`；`partial def` 的輔助定義也是 partial。`where` 可以在第 1 欄、可以接在本體同一行，輔助定義本身要縮排。

```lee
def f (n : Nat) : Nat := g n + h n
where
  g (k : Nat) : Nat := k + 1
  h : Nat → Nat
    | 0 => 0
    | _ => 1
```

### 3.7 `axiom`

```text
axiom = "axiom" NAME [ univ_params ] { binder_group } ":" term
```

```lee
axiom Secret : Prop
axiom secret_holds : Secret
```

### 3.8 `inductive`

```text
inductive = "inductive" NAME [ univ_params ] { binder_group } [ ":" term ] [ "where" ]
            { "|" NAME { binder_group } [ ":" term ] }
            [ deriving ]
deriving  = "deriving" NAME ,+
```

`where` 可省略；建構子可以寫在同一行。`deriving` 可以縮排，也可以在第 1 欄。

```lee
inductive Color where
  | red | green | blue
  deriving BEq, Repr

inductive Dir where
  | up | down
deriving Repr

inductive Vec (α : Type) : Nat → Type
  | nil : Vec α 0
  | cons {n : Nat} (a : α) (v : Vec α n) : Vec α (n + 1)
```

### 3.9 `structure` 與 `class`

```text
structure = ("structure" | "class") NAME [ univ_params ] { binder_group }
            [ "extends" term ,+ ]            -- 每一項在優先序 51 剖析
            [ ":" term ]
            [ "where" [ NAME "::" ] { field } ]
            [ deriving ]
field     = NAME { NAME } { binder_group } ":" term [ ":=" term ]
```

- `NAME ::` 為建構子命名（預設是 `mk`）。
- 一行可以宣告幾個同型別的欄位：`x y : Nat`。
- 欄位可以有 binder 與預設值。

```lee
structure Point where
  x y : Nat
  z : Nat := 0
  deriving Repr

structure Point3 extends Point where
  mk3 ::
  w : Nat

class Shape (α : Type) where
  area : α → Nat
  name : String := "shape"
  scaled (k : Nat) (a : α) : Nat := k * area a
```

### 3.10 `mutual`

```text
mutual = "mutual" { decl } "end"
```

區塊內的宣告不必從第 1 欄開始。目前 elaborator 只接受互遞迴的 `inductive` 與 `partial def`。

```lee
mutual
  inductive Tree where
    | node : Forest → Tree
  inductive Forest where
    | nil : Forest
    | cons : Tree → Forest → Forest
end
```

### 3.11 命名空間與其他指令

```text
namespace = "namespace" NAME
section   = "section" [ NAME ]
end       = "end" [ NAME ]
open      = "open" NAME { NAME }
          | "open" NAME "(" { NAME } ")"     -- 只開放這幾個名稱（同 export，但只在本檔）
          | "open" NAME { NAME } "in" decl   -- 只對下一個宣告有效
export    = "export" NAME "(" { NAME } ")"
universe  = "universe" { NAME }
variable  = "variable" { binder_group }
import    = "import" NAME              -- 一次一個模組，例如 import Std.Arith
```

```lee
import Std.Arith

universe u
namespace Geo
def unit : Nat := 1
end Geo

section S
variable (n : Nat)
def addN (m : Nat) : Nat := n + m
end S

open Geo
export Geo (unit)
def total : Nat := unit + addN 1 2
```

`open` 不接受 Lean 的 `hiding`、`renaming`。

### 3.12 運算子與 notation

```text
infix_decl    = ("infixl" | "infixr" | "infix" | "prefix" | "postfix") ":" (NUM | "max") STR "=>" NAME
notation_decl = "notation" ":" NUM NAME STR NAME "=>" term
```

- 字串去掉前後空白後是運算子符號，必須全由非字母數字、非空白的字元組成。
- `max` 是 1024，與函數應用同級。
- `infixl`、`infix` 是左結合，`infixr` 是右結合。
- `notation:N x " op " y => body` 定義左結合的中綴運算子，`x op y` 表示把兩個運算元代入 `body`。只支援這種二元中綴形式。
- 運算子是全域的：宣告之後在本檔與所有 import 本檔的檔案中都有效。剖析器在切 token 之前先掃描以 `infixl:`、`infixr:`、`infix:`、`prefix:`、`postfix:`、`notation:` **開頭**的行，所以同一個檔案中，運算子在宣告之前也能被切成 token；這些前綴必須照寫（冒號前不能有空白）。
- 與內建運算子同符號時，內建的優先。

```lee
def twice (n : Nat) : Nat := 2 * n
def bump (n : Nat) : Nat := n + 1
infixl:65 " ⊕ " => Nat.add
infixr:75 " ⊗ " => Nat.mul
prefix:max "♯" => twice
postfix:max "⁺" => bump
notation:65 a " ⊞ " b => a * 10 + b

def r1 : Nat := 1 ⊕ 2 ⊗ 3
def r2 : Nat := ♯3 + 2⁺
def r3 : Nat := 1 ⊞ 2
```

### 3.13 巨集

```text
macro_decl = "macro" STR { param | STR } ":" ("term" | "tactic") "=>" "`(" body ")"
           | "macro" STR { param | STR } ":" "tactic" "=>" "`(" "tactic" "|" body ")"
param      = NAME ":" kind
kind       = "term" [ ":" NUM ]     -- 以該優先序讀引數
           | "term" "," "*"         -- 以逗號分隔的項，可為零個
           | "ident" | "num" | "tactic" | "tacticSeq"
```

- 第一個 `STR` 是巨集名稱，呼叫時當成名稱（term 巨集）或 tactic 名稱使用。參數之間的 `STR` 是關鍵字，必須是一個名稱或一個符號；關鍵字之前的參數取到該關鍵字為止。
- 本體是到對應右括號為止的 token，`$x` 代入參數 `x`。`term`、`tactic`、`tacticSeq` 參數代入時加括號。
- term 巨集的 `term` 參數（沒有指定優先序時）只取一個引數：`dbl 3 + 1` 是 `(dbl 3) + 1`。
- 同名、形狀不同的巨集是互為替代的版本，長的先試。巨集與運算子一樣是全域的。

```lee
macro "dbl" x:term : term => `($x + $x)
macro "total" xs:term,* : term => `(List.foldl (· + ·) 0 [$xs])
macro "triv" : tactic => `(tactic| first | rfl | decide)

def six : Nat := dbl 3
def sum3 : Nat := total 1, 2, 3
theorem small : 2 + 2 = 4 := by triv
```

**語法類別**（v1.2）：自己的小語言用 `declare_syntax_cat` 宣告類別，`syntax` 寫它的規則，`macro_rules` 把用到它的項展開成一般的項。

```text
syntax_cat  = "declare_syntax_cat" NAME
syntax_decl = "syntax" [ ":" NUM ] { STR | cat [ ":" NUM ] } ":" NAME
cat         = NAME                  -- 宣告過的類別，或 term、num、ident、str
macro_rules = "macro_rules" { "|" "`(" pattern ")" "=>" "`(" body ")" }
```

- `syntax:p` 是規則的優先序（沒寫是最高的 1024），規則中的 `cat:q` 只接受優先序至少 `q` 的語法；開頭是自己類別的規則是左遞迴的（`syntax:60 arith:60 " + " arith:61 : arith` 是左結合的加法）。
- 類別 `term` 的規則必須以關鍵字開頭，那個關鍵字出現在項的位置時就照規則讀。
- `macro_rules` 的模式寫在 `term` 類別中，`$x` 對應任何語法，`$x:c` 只對應類別 `c` 的語法或規則 `syntax c : …`。用到時取第一個符合的分支，本體中的 `$x` 換成對應的原文；本體可以再用同一個語法（`[Arith| $a]`），展開時遞迴處理。沒有分支符合是錯誤。
- 與 `macro` 一樣是全域的；展開後的項放在使用處的同一行。

```lee
inductive Ex where
  | lit (n : Nat)
  | add (a b : Ex)
  | mul (a b : Ex)

def Ex.eval : Ex → Nat
  | .lit n => n
  | .add a b => a.eval + b.eval
  | .mul a b => a.eval * b.eval

declare_syntax_cat ex
syntax num : ex
syntax:60 ex:60 " + " ex:61 : ex
syntax:70 ex:70 " * " ex:71 : ex
syntax "(" ex ")" : ex
syntax "[Ex| " ex "]" : term

macro_rules
  | `([Ex| $n:num]) => `(Ex.lit $n)
  | `([Ex| $a + $b]) => `(Ex.add [Ex| $a] [Ex| $b])
  | `([Ex| $a * $b]) => `(Ex.mul [Ex| $a] [Ex| $b])
  | `([Ex| ($a)]) => `([Ex| $a])

example : [Ex| 2 + 3 * 4] = Ex.add (Ex.lit 2) (Ex.mul (Ex.lit 3) (Ex.lit 4)) := rfl
```

### 3.14 命令

```text
command = "#" NAME term
```

| 命令 | 作用 |
|---|---|
| `#check e` | 印出 `e` 與它的型別 |
| `#eval e` | `lee run` 時求值並印出；命題以 `Decidable` 判定 |
| `#aux T`、`#init_quot` | prelude 內部使用：產生 `T` 的輔助定義、宣告商型別 |

沒有 `#print`。

```lee
def n : Nat := 3
#check n + 1
#eval n * 2
```

---

## 4. 項

### 4.1 結構總覽

項用 Pratt 剖析，分成五層：

```text
term    = expr(0)
expr(p) = leading                                 -- 一律向右延伸到底
        | prefix { binop_or_arrow }               -- 依優先序 p 決定可接哪些運算子
prefix  = "¬" expr(40) | "-" expr(75) | "!" expr(40)
        | user_prefix expr(該運算子優先序)
        | app
app     = term_macro_call | postfix { arg }
postfix = atom { "." (NAME | NUM) | user_postfix_max }
```

`leading` 是以關鍵字或 binder 開頭的形式：`fun`／`λ`、`let`、`have`、`show`、`if`、`match`、`do`、`by`、`∀`、`∃`、`(x : A) → B`。它們出現在項的開頭或二元運算子的右邊時，向右讀到底（直到不可見的 token、右括號、逗號等無法繼續的地方）。

注意 `!`、`-`、`¬` 的運算元是完整的應用：`!f x` 是 `!(f x)`，`-f x` 是 `-(f x)`。優先序限制運算元裡能出現哪些二元運算子：與 Lean 相同，`!a == b` 是 `!(a == b)`，`!a && b` 是 `(!a) && b`。

### 4.2 Binder

```text
binder_group = "(" [ mult ] NAME { NAME } ":" term ")"     -- 顯式
             | "{" [ mult ] NAME { NAME } [ ":" term ] "}"   -- 隱式
             | "[" [ NAME ":" ] term "]"                     -- instance
mult         = "0" | "1"
```

- `mult` 是次數：`0` 表示被抹除（只能出現在型別、證明等位置），`1` 表示線性（每條路徑恰好使用一次）。不寫是不受限。
- 隱式群組可以沒有型別：`{α}`。顯式群組一定要有型別。
- 沒有預設值參數（Lean 的 `(x : Nat := 0)`）。
- `fun`、`let` 的參數、`∀`、`∃`、`instance … where` 的欄位還接受裸名稱 binder（`x`）。

```lee
def keep {α : Type} [Inhabited α] (0 n : Nat) (x : α) : α := x
def lin (1 x : Nat) : Nat := x
def imp {α} (a : α) : α := a
def useInst [inst : Inhabited Nat] : Nat := @Inhabited.default Nat inst
```

### 4.3 函數型別、`∀`、`∃`

```text
pi     = binder_group { binder_group } "→" expr(25)
arrow  = expr "→" expr                                     -- 右結合，優先序 25
forall = "∀" binders [ ":" term ] "," term
exists = "∃" binders [ ":" term ] "," term
binders = { binder_group | NAME }                           -- 至少一個
```

`∀ x y : T, p` 中的 `: T` 只給沒有型別的裸名稱。`∀`、`∃` 的主體向右延伸到底。

```lee
def T1 : Type := Nat → Nat → Nat
def T2 : Type := (n : Nat) → {m : Nat} → n + m = m + n → Nat
theorem all : ∀ x y : Nat, x + y = x + y := fun _ _ => rfl
theorem some' : ∃ x, x = 1 := ⟨1, rfl⟩
theorem mixed : ∀ (n : Nat) {m : Nat}, n + m = n + m := fun _ => rfl
```

### 4.4 Universe 與 sort

```text
level      = "max" level_atom level_atom
           | "imax" level_atom level_atom
           | level_atom { "+" NUM }
level_atom = NUM | NAME | "_" | "(" level ")"

sort = "Prop" | "Sort" level_atom | "Type" [ type_level ]
type_level = NUM | "_" | 以 universe 宣告的名稱
           | 至多 3 個字元、小寫字母開頭、由小寫字母、數字、下標數字與 ' 組成的名稱（u、v₁、u'）
           | "(" level ")"      -- 括號裡不是 level 時，`Type` 不取它
explicit_univ = NAME ".{" level ,* "}" | "@" NAME ".{" level ,* "}"
```

`Type u` 是 `Sort (u+1)`；`Type (u+1)`、`Type u₁`、`Type _` 都可以。`Type` 本身不是函數，所以其後的名稱若是 level 就當作 level。

```lee
universe u v
def F (α : Sort (max u v)) (β : Type u) : Sort (imax u v) := PUnit
def G : Type 1 := Type
def H := List.{0} Nat
universe w₁
def I (α : Type w₁) (β : Type (v + 1)) (γ : Type _) := α × β × γ
```

### 4.5 應用與引數

```text
arg = "(" NAME ":=" term ")"              -- 具名引數
    | "fun" … | "λ" … | "do" …            -- 尾隨的 lambda 或 do 區塊，必是最後一個引數
    | postfix
```

能開始一個引數的 token：非關鍵字的名稱、`Type`、`Prop`、`Sort`、`fun`、`do`（在 `for … in e do`、`unless e do` 的 `e` 中除外）、數字、字串、字元、`(`、`⟨`、`[`、`@`、`·`、`λ`、`?`、後接 `[` 的 `#`、不是 binder 群組開頭的 `{`，以及**前面有空白**且後接名稱的 `.`。

`-`、`!`、`¬` 不能開始引數：`f -1` 是 `f - 1`，要寫 `f (-1)`。

```lee
def k {α : Type} (x : α) : α := x
def a : Nat := k (α := Nat) 3
def b : Nat := @k Nat 4
def c : List Nat := [1, 2, 3].map fun x => x + 1
def d : Option Nat := Option.map (· + 1) .none
```

### 4.6 投影與點號

```text
postfix = atom { "." NAME | "." NUM }   -- . 之前不可有空白
atom   ⊇ "." NAME                        -- 由預期型別決定的建構子或函數
```

- `e.f`、`e.1`：`.` 緊接在前一個 token 之後（無空白）。`.` 後的帶點名稱是多次投影：`e.a.b`。
- `.c`：前面有空白（或在項的開頭）的 `.` 加名稱，是從預期型別找 `c`：`.some 1`、`f .none`。
- `e |>.f x` 是 `e.f x`。

```lee
def p : Nat × Nat := (1, 2)
def s : Nat := p.1 + p.2
def len : Nat := [1, 2, 3].length
def o : Option Nat := .some 1
def l : Nat := [1, 2] |>.map (· + 1) |>.length
```

### 4.7 Atom 一覽

```text
atom = NUM | SCI | STR | CHAR | interp
     | NAME [ explicit_univ ]            -- 不是關鍵字的名稱
     | "@" NAME [ ".{" level ,* "}" ]     -- 所有引數改為顯式
     | "_"                                -- 洞
     | "?" NAME                           -- 具名洞，如 ?_、?h
     | "·"                                -- 見 4.12
     | "." NAME
     | sort
     | "(" ")"                            -- Unit.unit
     | "(" term ")"
     | "(" term ":" term ")"              -- 型別標註
     | "(" part "," part ,+ ")"           -- tuple，右巢狀
     | "(" "←" term ")"                   -- 只在 do 陳述中
     | "⟨" term ,* "⟩"                    -- 匿名建構子
     | "[" term ,* "]"                    -- List
     | "#" "[" term ,* "]"                -- Array，即 List.toArray [...]
     | "{" struct_inst "}"
part = term | "←" term
```

### 4.8 `fun`

```text
fun     = ("fun" | "λ") fun_binder { fun_binder } "=>" term
        | ("fun" | "λ") arm { arm }
fun_binder = binder_group | NAME | "⟨" pattern ,* "⟩" | "(" pattern ,* ")"
```

- 以模式為參數時，整個 lambda 是一個單一分支的 `match`。
- `fun | p => e | q => e'` 是以模式比對的 lambda。
- `fun x y : T => e` 讓所有沒有型別的名稱都是型別 `T`（與 Lean 相同）。

```lee
def f1 := fun (x : Nat) => x + 1
def f2 : Nat → Nat → Nat := λ x y => x * y
def f2' := fun x y : Nat => x * y
def f3 : Nat × Nat → Nat := fun (a, b) => a + b
def f4 : Nat × Nat → Nat := fun ⟨a, b⟩ => a * b
def f5 : Nat → Bool := fun | 0 => true | _ => false
def f6 := fun {α : Type} (a : α) => a
```

### 4.9 `let`、`show`、`have`

```text
let  = "let" NAME { binder_group | NAME } [ ":" term ] ":=" term [ ";" ] term
     | "let" ("⟨" … "⟩" | "(" … ")") ":=" term [ ";" ] term     -- 模式
have = "have" [ NAME ] ":" term ":=" term [ ";" ] term
show = "show" term ("from" term | "by" tactic_seq)
```

- `let rec` 刻意不支援（錯誤：「`let rec` is not supported」）；請改用 `where` 或另一個 `def`。
- 項中的 `have` 必須寫型別；省略名稱時是 `this`。（tactic 的 `have` 可以不寫型別。）
- 欄位規則見 [2.4](#24-let-與-have)。

```lee
def f (n : Nat) : Nat :=
  let sq (k : Nat) : Nat := k * k
  let x : Nat := sq n
  let (a, b) := (x, n)
  have h : a = a := rfl
  have : b = b := rfl
  a + b

def g (n : Nat) : Nat := show Nat from n
theorem t : (1 + 1 : Nat) = 2 := show (1 + 1 : Nat) = 2 by decide
```

### 4.10 `if`

```text
if = "if" term "then" term "else" term
   | "if" NAME ":" term "then" term "else" term     -- h 在兩個分支中分別是 c 與 ¬c 的證明
```

項中的 `if` 一定要有 `else`。欄位規則見 [2.6](#26-if)。

```lee
def pred' (n : Nat) : Nat := if h : n > 0 then n - 1 else 0
def maxOf (a b : Nat) : Nat := if a < b then b else a
```

### 4.11 結構實例與匿名建構子

```text
struct_inst = [ term "with" ] [ field_val ,+ [ "," ] ] [ ":" term ]
field_val   = NAME ":=" term
```

- `{ x := 1, y := 2 }`：欄位值；最後可以多一個逗號。
- `{ s with y := 2 }`：複製 `s` 並更新。
- `{ x := 1, y := 2 : Point }`：在大括號內標註型別。
- `⟨a, b⟩`：依預期型別的唯一建構子；可以巢狀。

```lee
structure Pt where
  x : Nat
  y : Nat := 0

def p : Pt := { x := 1, }
def q : Pt := { p with y := 2 }
def r := { x := 3, y := 4 : Pt }
def s : Pt := ⟨5, 6⟩
def t : Pt × Nat := ⟨⟨7, 8⟩, 9⟩
```

### 4.12 `·` 函數簡寫

括號內的 `·` 使整個括號變成 lambda：`(· + 1)` 是 `fun x => x + 1`，多個 `·` 由左到右成為多個參數。只在括號內的項由應用、二元運算子、一元運算子、投影組成時才轉換（`has_cdot`）；`·` 出現在 tuple、型別標註、lambda 等裡面時不轉換，會得到錯誤「`·` is only allowed inside parentheses」。

```lee
def inc : Nat → Nat := (· + 1)
def add : Nat → Nat → Nat := (· + ·)
def fst3 : List (Nat × Nat) → List Nat := List.map (·.1)
def neg : Bool → Bool := (! ·)
```

### 4.13 List、Array、tuple

```lee
def xs : List Nat := [1, 2, 3]
def none' : List Nat := []
def arr : Array Nat := #[1, 2]
def tup : Nat × String × Bool := (1, "a", true)
def u : Unit := ()
def cons : List Nat := 0 :: xs ++ [4]
```

### 4.14 其他

| 形式 | 意義 |
|---|---|
| `h ▸ e` | 以等式 `h` 改寫 `e` 的型別 |
| `f <\| x`、`f $ x` | `f x` |
| `x \|> f` | `f x` |
| `(e : T)` | 型別標註 |

```lee
theorem pos (a b : Nat) (h : a = b) (p : a > 0) : b > 0 := h ▸ p
def l1 : Nat := List.length <| [1, 2].map (· * 2)
def l2 : Nat := [1, 2, 3] |> List.length
```

---

## 5. 模式與 match

### 5.1 模式

```text
pattern = NAME "@" pattern_atom                      -- @ 前不可有空白
        | NAME { pattern_atom }                      -- 變數，或建構子套用到引數
        | "." NAME { pattern_atom }
        | pattern_atom
        然後可接：  "+" NUM                          -- n + 1
                  | "::" pattern                     -- 右結合
pattern_atom = "_" | NAME | NUM | STR | CHAR
             | "." NAME | ".(" term ")"              -- 不可及模式
             | "(" ")" | "(" pattern ")" | "(" pattern "," pattern ,+ ")"
             | "⟨" pattern ,* "⟩"
             | "[" pattern ,* "]"
```

- 沒有引數的名稱是變數還是建構子，由 elaborator 決定。
- `(a, b, c)` 是 `Prod.mk a (Prod.mk b c)`；`()` 是 `Unit.unit`；`[a, b]` 是 `a :: b :: []`。
- 沒有負數、小數模式，也沒有 `|` 的或模式（`| 0 | 1 => …`）。

```lee
def f : List Nat → Nat
  | [] => 0
  | [x] => x
  | x :: y :: _ => x + y

def g : Nat → String
  | 0 => "zero"
  | n + 1 => s!"succ {n}"

def h : String → Char → Nat
  | "a", 'b' => 1
  | _, _ => 0

def dup : List Nat → List Nat
  | l@(x :: _) => x :: l
  | [] => []

def opt : Option (Nat × Nat) → Nat
  | some (a, b) => a + b
  | .none => 0

def anon : Nat × Nat → Unit → Nat
  | ⟨a, b⟩, () => a * b
```

### 5.2 `match` 與分支

```text
match = "match" term ,+ "with" arm { arm }
arm   = "|" pattern ,+ "=>" term
```

- 多個判別式以逗號分隔，每個分支的模式數目相同。
- 沒有 Lean 的 `match h : e with` 與 `(motive := …)`。
- 宣告也可以直接以分支當本體（`def f : A → B` 後接 `| … => …`）。

```lee
def both (x y : Nat) : Nat :=
  match x, y with
  | 0, _ => 0
  | _, m => m

def isZero (n : Nat) : Bool :=
  match n with
  | 0 => true
  | _ => false
```

---

## 6. do 區塊

```text
do        = "do" stmt_seq                     -- 縮排見 2.7
stmt      = "let" [ "mut" ] NAME [ ":" term ] ":=" term
          | "let" [ "mut" ] NAME [ ":" term ] "←" term
          | "let" ("⟨" … "⟩" | "(" … ")") (":=" | "←") term
          | NAME "←" term
          | NAME ":=" term                    -- 重新指定 mut 變數
          | "if" term "then" branch [ "else" (stmt_if | branch) ]
          | "unless" term "do" stmt_seq
          | "for" pattern "in" term "do" stmt_seq
          | "match" scrut ,+ "with" { "|" pattern ,+ "=>" branch }
          | "return" [ term ]
          | "break" | "continue"
          | term
scrut     = term | "←" term
branch    = "do" stmt_seq | 換行後的 stmt_seq | 同一行的單一 stmt
```

- `let (a, b) := e` 是純值的解構；`let (a, b) ← e` 先執行 `e`。
- `return` 後面可以接任何項，包括 `if`、`match`：`return if c then a else b`。
- 項中的 `(← e)` 在所屬陳述之前執行（最內、最左者先）；`(← a, ← b)` 是 tuple 的每一部分各自執行。`(← e)` 不會被提出 `fun`、巢狀的 `do`、項中的 `if`／`match` 分支。
- `match ← e with` 比對執行 `e` 的結果。
- 沒有 `while`、`repeat`、`try … catch`、`if let`、`x += 1`。

```lee
def get : IO Nat := pure 5

def main : IO Unit := do
  let x := 1
  let mut y : Nat := 2
  y := y + x
  let z ← get
  w ← get
  let (a, b) := (x, y)
  let ⟨c, _⟩ ← pure (z, w)
  IO.println s!"{a + b + c}"
  IO.println (toString (← get))
  let p := (← get, ← get)
  IO.println (toString p.1); IO.println "done"
  return
```

### 6.1 `for`、`break`、`continue`

`for x in e do` 與 `unless c do` 的 `e`、`c` 中，`do` 結束該項（不會被當成尾隨的 `do` 引數）。

```lee
def main : IO Unit := do
  let mut s := 0
  for (k, v) in [(1, 2), (3, 4)] do
    s := s + k * v
  for i in [1, 2, 3, 4] do
    if i == 2 then continue
    if i == 4 then break
    IO.println s!"i = {i}"
  unless s == 0 do
    IO.println (toString s)
```

### 6.2 陳述中的 `match`

`match` 陳述的分支 `|` 可以與 `match` 同欄；分支的內容在 `indented(| 的欄 + 1)` 中，可以是多個陳述。

```lee
def main : IO Unit := do
  let n : Nat ← pure 3
  match n with
  | 0 => IO.println "zero"
  | _ =>
    IO.println "many"
    IO.println "!"
  match ← pure (some 1) with
  | some k => IO.println (toString k)
  | none => pure ()
```

### 6.3 `if` 與 `unless`

`if` 陳述位於第 `c` 欄時：條件在 `min_col = c + 1`、`exc_col = c` 的框架中；`then` 之後的分支是 `do` 加陳述序列、換行後的陳述序列（必須比 `c` 更右），或同一行的單一陳述。`else` 可省略，可以在第 `c` 欄。`if` 陳述之後可以接更多陳述。

```lee
def classify (n : Nat) : IO Unit := do
  if n > 2 then
    IO.println "big"
  else
    IO.println "small"
  if n == 0 then IO.println "zero" else IO.println "nonzero"
  if n == 1 then
    IO.println "one"
  IO.println "end"

def f (n : Nat) : IO Nat := do
  if n == 0 then
    return 1
  return if n == 1 then 10 else 20
```

`else` 之後的 `if` 沿用外層 `if` 的欄為 `c`（與項層的 `if` 相同），所以整串 `else if` 可以對齊同一欄，分支可以換行：

```lee
def size (n : Nat) : IO Unit := do
  if n > 2 then
    IO.println "big"
  else if n > 1 then
    IO.println "mid"
  else
    IO.println "small"
```

---

## 7. Tactic

### 7.1 `by` 與 tactic 序列

```text
by          = "by" tactic_seq
tactic_seq  = tactic_then { ";" tactic_then | 換行後同欄的 tactic_then }   -- 見 2.7
tactic_then = tactic { "<;>" tactic }                                       -- 左結合
```

`t <;> u` 在 `t` 產生的每個目標上執行 `u`，比 `;` 結合得緊。

```lee
theorem t1 (p q : Prop) (hp : p) (hq : q) : p ∧ q := by constructor <;> assumption
theorem t2 (p : Prop) (hp : p) : p := by skip; exact hp
```

### 7.2 Tactic 一覽

```text
tactic = ("·" | ".") tactic_seq                    -- 聚焦第一個目標
       | "(" tactic_seq ")"
       | "intro" { NAME | "_" | "⟨" rpat ,* "⟩" } | "intros"
       | "rintro" { NAME | "_" | rpat_atom }
       | "funext" { NAME | "_" }
       | "let" NAME { binder_group | NAME } [ ":" term ] ":=" term
       | "linarith" [ "[" term ,* "]" ]
       | "generalize" [ NAME ":" ] expr(51) "=" NAME [ at ]
       | "match" term ,+ "with" { "|" pattern ,+ "=>" tactic_seq }
       | "rwa" rules [ "at" NAME ]
       | "exact" term | "apply" term | "refine" term | "specialize" term | "show" term
       | "exists" term ,+
       | "rfl" | "assumption" | "constructor" | "trivial" | "contradiction" | "exfalso"
       | "left" | "right" | "decide" | "omega" | "ring" | "cc" | "skip" | "split"
       | "sat_decide" | "bool_decide" | "bv_decide" | "smt"
       | "fail" [ STR ]
       | "by_cases" [ NAME ":" ] term
       | "cases" term [ "with" alt { alt } ]
       | "induction" NAME [ "generalizing" NAME { NAME } ] [ "with" alt { alt } ]
       | "rcases" term "with" rpat
       | "obtain" rpat ":=" term
       | ("rw" | "rewrite") rules [ at ]
       | "simp" [ "only" ] [ rules ] [ at ]
       | "unfold" NAME { NAME } [ at ]
       | "have" "⟨" rpat ,* "⟩" ":=" term
       | ("have" | "haveI") [ NAME ] [ ":" term ] ":=" term
       | "subst" NAME
       | "revert" { NAME } | "clear" { NAME }
       | "first" "|" tactic_seq { "|" tactic_seq }
       | "try" tactic_seq | "repeat" tactic_seq | "all_goals" tactic_seq
       | "next" { NAME } "=>" tactic_seq
       | "calc" step { step }
       | "run_tac" term
       | tactic_macro_call
at    = "at" ( "*" | ( NAME | "⊢" ) { NAME | "⊢" } )
alt   = "|" [ "." ] NAME { NAME | "_" } "=>" tactic_seq
rules = "[" [ rule ,+ ] "]"
rule  = [ "←" ] term
rpat  = rpat_atom { "|" rpat_atom }
rpat_atom = "_" | NAME | "⟨" rpat ,* "⟩" | "(" rpat ")"
step  = term ":=" term        -- 第一步寫完整關係，之後各步以 _ 開頭
```

- `at` 可列多個位置，`⊢` 是目標，`at *` 是所有假設與目標；`rwa` 只接受一個假設。
- `try`、`repeat`、`all_goals` 取一個 tactic 序列：`try a; b` 是 `try (a; b)`。
- `calc` 只是 tactic，沒有 `calc` 項。
- 意義見 `skills/lee/SKILL.md`。

```lee
theorem t1 (p q : Prop) : p ∧ q → q ∧ p := by
  intro h
  obtain ⟨hp, hq⟩ := h
  exact ⟨hq, hp⟩

theorem t2 (p q : Prop) (h : p ∨ q) : q ∨ p := by
  cases h with
  | inl hp => right; exact hp
  | inr hq => left; exact hq

theorem t3 (n : Nat) : n + 0 = n := by
  induction n with
  | zero => rfl
  | succ k ih => rfl

theorem t4 (a b c : Nat) (h1 : a = b) (h2 : b = c) : a = c := by
  calc a = b := h1
    _ = c := h2

theorem t5 (a b : Nat) (h : a = b) (h2 : b = 3) : a = 3 := by
  rw [h2] at h
  exact h

theorem t6 (p : Prop) (hp : p) : p ∧ p := by
  refine ⟨?_, ?_⟩
  all_goals exact hp

theorem t7 (p q : Prop) (h : p ∧ q) : q := by
  rcases h with ⟨_, hq⟩
  exact hq

theorem t8 (n : Nat) (h : n = 1) : n = 1 := by
  by_cases hn : n = 1
  · exact hn
  · exact h

theorem t9 (p q : Prop) (hp : p) (hpq : p → q) : q := by
  have hq : q := hpq hp
  have h2 := hq
  show q
  first | rfl | exact h2

theorem t10 (a : Nat) (f : Nat → Nat) (h : ∀ x, f x = x) : f a = a := by
  specialize h a
  try rfl
  exact h

theorem t11 (a b : Nat) (h : a = b) : b = a := by
  subst h
  next => rfl

theorem t12 : ∃ n : Nat, n = 2 := by
  exists 2

theorem t13 (a b : Nat) (h : a = b) : b = a := by
  simp only [h]

theorem t14 (p : Prop) (h : False) : p := by
  exfalso
  (skip; contradiction)
```

---

## 8. 運算子優先序與結合性

數字越大結合越緊。「左」表示 `a op b op c` 是 `(a op b) op c`；比較運算子也是左結合（`a < b < c` 是 `(a < b) < c`），不是 Lean 的不可結合。

| 優先序 | 運算子 | 結合 | 形式 |
|---|---|---|---|
| 10 | `<\|`、`$` | 右 | `f <\| x` = `f x` |
| 10 | `\|>` | 左 | `x \|> f` = `f x` |
| 20 | `↔` | 左 | |
| 25 | `→`、`->` | 右 | 函數型別 |
| 30 | `∨`、`\|\|` | 右 | |
| 35 | `∧`、`&&`、`×` | 右 | |
| 40 | `¬`、`!` | 前綴 | 運算元在優先序 40 |
| 50 | `=`、`==`、`!=`、`≠`、`<`、`>`、`≤`、`<=`、`≥`、`>=`、`∈`、`∉` | 左 | |
| 55 | `>>=` | 左 | `Monad.bind` |
| 55 | `\|\|\|` | 左 | 位元 or |
| 58 | `^^^` | 左 | 位元 xor |
| 60 | `&&&` | 左 | 位元 and |
| 65 | `+`、`-`、`++` | 左 | |
| 67 | `::` | 右 | |
| 70 | `*`、`/`、`%` | 左 | |
| 75 | `^`、`▸` | 右 | |
| 75 | `<<<`、`>>>` | 左 | |
| 75 | `-` | 前綴 | `-a * b` 是 `(-a) * b` |
| 90 | `∘` | 右 | |
| 100 | `<$>` | 右 | |
| 應用 | `f x y` | 左 | 比所有中綴運算子緊 |
| 最高 | `e.f`、`e.1`、`postfix:max` 運算子 | 後綴 | `f x⁺` 是 `f (x⁺)` |

使用者的運算子：

- `infixl:N`、`infix:N`、`notation:N` 是優先序 `N` 的左結合中綴；`infixr:N` 右結合。
- `prefix:N "op"`：運算元在優先序 `N` 剖析；`prefix:max` 的運算元是一個完整的應用。
- `postfix:N`：`N` 為 `max`（1024）以上時與投影同級；否則在中綴的迴圈中，優先序 ≥ 目前下限時套用。

`fun`、`let`、`if`、`match`、`do`、`by`、`∀`、`∃`、`have`、`show` 與 Π 型別沒有優先序：它們出現在二元運算子的右邊時向右延伸到底，例如 `1 + if c then 1 else 2` 與 `p ∧ ∀ x, q x`。

```lee
theorem prec1 : (2 ^ 3 ^ 2 : Nat) = 512 := by decide
theorem prec2 : (10 - 3 - 2 : Nat) = 5 := by decide
theorem prec3 : (1 :: [2] ++ [3] : List Nat) = (1 :: [2]) ++ [3] := rfl
theorem prec4 : (true && false || true) = true := by decide
theorem prec5 : (1 + 2 * 3 : Nat) = 7 := by decide
def prec6 : Nat → Nat := (· + 1) ∘ (· * 2)
def prec7 (c : Bool) : Nat := 1 + if c then 1 else 2
```

---

## 9. 與 Lean 不同之處

剖析器層面上，常見的差異整理如下（elaboration 的差異見 `skills/lee/SKILL.md`）：

| Lean | Lee |
|---|---|
| `def f x := …`（裸名稱參數） | `def f (x : T) := …` |
| `(x : Nat := 0)` 預設值參數 | 不支援 |
| `have h := e`（項中） | 項中的 `have` 要寫型別；tactic 的 `have` 可省 |
| `let rec` | 不支援，用 `where` |
| `calc` 項 | 只有 `calc` tactic |
| `match h : e with`、`(motive := …)`、`\| p \| q => …` | 不支援 |
| `while`、`try … catch`、`if let`、`x += 1`（do 中） | 不支援 |
| 比較運算子不可結合 | 左結合 |
| `Type foo`（任意名稱的 universe） | 長名稱要先 `universe foo` |
