# Lee 文法（EBNF 總表）

這份文件把 Lee 的表面語法集中寫成一份 EBNF，並說明哪些部分 EBNF 寫不出來、實作用什麼方式處理。

- 逐條說明、範例與縮排細節在 [syntax.md](syntax.md)。它的 `lee` 範例由 `cargo test` 檢查。
- 兩份文件都以程式碼為準：詞法依 `crates/lee-syntax/src/lexer.rs`，文法與縮排依 `parser.rs`，使用者運算子依 `notation.rs`。文件和程式不一致時，是文件錯了。
- 本表對應 v1.4 的剖析器。

## 目錄

- [1. 能不能只用 EBNF](#1-能不能只用-ebnf)
- [2. 記號](#2-記號)
- [3. 詞法](#3-詞法)
- [4. 檔案與宣告](#4-檔案與宣告)
- [5. 項](#5-項)
- [6. 模式](#6-模式)
- [7. do 區塊](#7-do-區塊)
- [8. Tactic](#8-tactic)
- [9. 語法擴充](#9-語法擴充)
- [10. 運算子表](#10-運算子表)
- [11. 縮排規則摘要](#11-縮排規則摘要)

---

## 1. 能不能只用 EBNF

不能完整描述。Lee 的語法由下列四部分組成，只有第一部分是上下文無關文法：

| 部分 | 能否寫成 EBNF | 實作方式 | 本文寫法 |
|---|---|---|---|
| 核心文法：宣告、項、模式、`do`、tactic | 能 | 遞迴下降加 Pratt | 第 4–8 節 |
| 縮排（layout） | 不能：要看 token 的欄位 | 剖析器的框架堆疊（frame） | 第 11 節以文字說明，EBNF 只寫 token 順序 |
| 運算子優先序 | 能，但要拆成很多層 | Pratt 剖析加優先序表 | 第 10 節的表，EBNF 中寫成帶參數的 `expr(p)` |
| 使用者語法擴充 | 不能：文法在剖析時被改寫 | 全域的運算子表與巨集表 | 第 9 節寫宣告本身的文法和擴充的掛載點 |

詳細原因如下。

### 1.1 縮排決定結構

token 帶有行號與欄位。剖析器維護一個框架堆疊，每個框架規定哪些欄位的 token「可見」。不可見的 token 對目前的結構而言就是輸入結尾。例如：

- 宣告從第 1 欄開始；
- `match` 的分支、`do` 的陳述、tactic 序列靠對齊分組；
- `let x := v` 的值要縮排得比 `let` 深，主體則可以和 `let` 同欄。

這類規則和上下文無關文法無法表達。EBNF 只能描述縮排處理後的 token 順序，規則本身寫在第 11 節與 syntax.md 第 2 節。

### 1.2 優先序是一張表

項用 Pratt 剖析，二元運算子的優先序與結合性查表決定（`parser.rs` 的 `binop_info`，加上使用者宣告的運算子）。本文用帶參數的非終端符號 `expr(p)`，意思是「只接受優先序 ≥ p 的運算子」。這已經超出標準 EBNF，但比拆成十幾層規則清楚得多。

### 1.3 文法在剖析時會改變

下列宣告會改變之後程式碼的文法：

- `infixl`、`infixr`、`infix`、`prefix`、`postfix`、`notation` 新增運算子。
- `macro` 新增項或 tactic 的關鍵字形式。
- `declare_syntax_cat`、`syntax`、`macro_rules` 新增語法類別與規則。

它們有三個特性，EBNF 都表達不出來：

- **連詞法也會變。** 使用者運算子會讓 lexer 多認得一個符號，而且符號比內建的長時優先（最長匹配）。所以連 token 集合都依賴前面的宣告。
- **運算子在剖析前登記。** 剖析器在 lex 整個檔案之前，先逐行掃描以 `infixl:` 等開頭的行並登記運算子。因此同一檔案中、宣告之前的程式也能用它。巨集與 `syntax` 規則則是剖析到該宣告時才登記，只對之後的程式碼有效。
- **全域、跨檔。** 登記表是行程層級的全域表，import 了宣告檔的檔案也能用。

所以 Lee 的文法其實是「基礎文法」加上「目前生效的擴充」。本文的 EBNF 描述的是基礎文法，以及擴充接到哪些位置：`user_infix`、`user_prefix`、`user_postfix`、`term_macro_call`、`tactic_macro_call`、`term_syntax`。

### 1.4 其他需要額外說明的地方

| 地方 | 說明 |
|---|---|
| 空白敏感 | 三個 token 的意義取決於前面有沒有空白：`.`（`e.f` 是投影，`f .ctor` 是點號名稱）、模式中的 `@`、`.{`（顯式 universe） |
| 字串插值 | `s!"…{e}…"`：lexer 把整個字串當一個 token，剖析器再把 `{…}` 裡的文字當成項剖析。lexer 必須計算 `{…}` 的深度：在大括號內，`"` 開始的是項裡的字串（v1.4 起），不會結束外層字串。這是詞法層的狀態，正規文法描述不了 |
| 需要長距離前看 | `(x y : T)` 是 binder 群組還是 `(x y)` 加型別標註，要讀到 `:` 才知道；`(x := e)` 是具名引數；`{` 是隱式 binder 還是結構實例；`if h : c` 與 `have h : T`。剖析器用不限長度的前看判斷 |
| 回溯 | `(x : A) → B`：剖析器先試 binder 群組，後面不是 `→` 就退回，改當一般的項 |
| 情境關鍵字 | `at`、`only`、`generalizing`、`priority`、`scoped`、`max`、`imax`、`syntax`、`macro`、`macro_rules`、`declare_syntax_cat`、`notation`、`infixl` 等不在關鍵字表中，只在特定位置有意義，其他地方仍是一般名稱。v1.x 新增的關鍵字都必須如此 |

---

## 2. 記號

| 寫法 | 意義 |
|---|---|
| `"def"`、`":="` | 字面 token（關鍵字或符號） |
| `term`、`decl` | 非終端符號 |
| `NAME`、`NUM`、`SCI`、`STR`、`CHAR` | 詞法單元：名稱、整數、小數、字串、字元 |
| `[ x ]` | 可有可無 |
| `{ x }` | 零次以上 |
| `x \| y` | 二選一 |
| `( x )` | 分組 |
| `x ,*`、`x ,+` | 以逗號分隔的零個以上、一個以上 `x` |
| `expr(p)` | 優先序下限為 `p` 的項（第 10 節） |
| `-- …` | 說明 |

---

## 3. 詞法

```text
token      = NAME | NUM | SCI | STR | CHAR | SYM | ".{"
skip       = whitespace | line_comment | block_comment
line_comment  = "--" { 非換行字元 }
block_comment = "/-" { block_comment | 任一字元 } "-/"     -- 可巢狀；/-- 與 /-! 也是區塊註解

NAME        = part { "." part }                 -- 點號前後不得有空白
            | "«" { 非 » 字元 } "»"
part        = ident_start { ident_rest }
ident_start = Unicode 字母（λ Π Σ 除外） | "_"
ident_rest  = ident_start | "0"…"9" | "'" | "!" | "?" | "₀"…"₉"

NUM  = dec | ("0x" | "0X") hex { hex | "_" } | ("0o" | "0O") oct { oct | "_" }
     | ("0b" | "0B") bin { bin | "_" }
dec  = digit { digit | "_" }
SCI  = dec [ "." digit { digit | "_" } ] [ ("e" | "E") [ "+" | "-" ] digit { digit } ]
                                     -- 至少有小數或指數其一；緊接在 "." 之後的數字不算（p.1.2 是兩次投影）

CHAR = "'" 字元 "'" | "'" "\" esc "'"
STR  = '"' { 非 " 非 \ 的字元 | "\" esc } '"'
esc  = "n" | "t" | "r" | "0" | "\" | '"' | "'"
     | "x" hex hex                    -- 兩位十六進位，小於 0x80
     | "u" "{" hex { hex } "}"         -- 一到六位，須是 Unicode 純量值
                                     -- s! 之後的字串另有 "\{" 表示字面的 {；
                                     -- 在其 { … } 之內，"…" 是項的字串，不結束外層字串

SYM  = 內建符號 | 使用者運算子符號            -- 最長匹配；使用者符號較長時優先
內建符號 = "<;>" | "<$>" | "<<<" | ">>>" | "&&&" | "|||" | "^^^" | "..." | ":=" | "=>"
        | "->" | "<-" | "<|" | "|>" | ">>=" | "`(" | "==" | "!=" | "<=" | ">="
        | "&&" | "||" | "++" | "::" | ".." | "⟨" | "⟩" | "(" | ")" | "{" | "}"
        | "[" | "]" | "," | ":" | ";" | "|" | "." | "@" | "_" | "+" | "-" | "*"
        | "/" | "%" | "^" | "<" | ">" | "=" | "!" | "→" | "←" | "↔" | "∧" | "∨"
        | "¬" | "≠" | "≤" | "≥" | "×" | "∘" | "∀" | "∃" | "λ" | "▸" | "$" | "#"
        | "·" | "?" | "&" | "∈" | "∉" | "⊢"
```

關鍵字（不能當名稱用）：

```text
abbrev axiom break by class continue decreasing_by def deriving do else end
ensures ensures_by example export extends for from fun have if import in
inductive instance let match mut mutual namespace noncomputable opaque open
partial private Prop protected requires return section show Sort
termination_by then theorem Type unfolding unless universe variable where with
```

---

## 4. 檔案與宣告

```text
file      = { decl }                              -- 每個 decl 從第 1 欄開始
decl      = { modifier } decl_body
modifier  = "@" "[" attr ,+ "]" | "private" | "protected" | "noncomputable"
          | "scoped"                              -- 只在 "instance" 之前
attr      = NAME { NAME | STR }

decl_body = def_like | axiom | inductive | structure | mutual
          | namespace | section | end | open | export | universe | variable | import
          | infix_decl | notation_decl | macro_decl | syntax_cat | syntax_decl | macro_rules
          | command

def_like  = ("def" | "theorem" | "abbrev" | "opaque") NAME def_rest
          | "partial" "def" NAME def_rest
          | "example" def_rest
          | "instance" [ "(" "priority" ":=" prio ")" ] [ NAME ] def_rest
prio      = "low" | "mid" | "default" | "high" | NUM

def_rest  = [ univ_params ] { binder_group } [ ":" term ]
            { contract }
            [ "unfolding" { NAME } ]
            [ body ]                              -- 只有 opaque 可以沒有主體
            { termination }
            [ "where" { where_helper } ]
            { termination }
univ_params = ".{" NAME ,+ "}"
body      = ":=" term
          | arm { arm }                            -- 以模式定義
          | "where" { struct_field_def }           -- instance、以及型別為結構的 def
struct_field_def = NAME { binder_group | NAME } ( ":=" term | arm { arm } )
where_helper = NAME { binder_group } [ ":" term ] ( ":=" term | arm { arm } )
contract  = "requires" [ NAME ":" ] term
          | "ensures" term                         -- result 指函數的值
termination = "termination_by" [ { NAME } "=>" ] term
            | "decreasing_by" tactic_seq
            | "ensures_by" tactic_seq

axiom     = "axiom" NAME [ univ_params ] { binder_group } ":" term

inductive = "inductive" NAME [ univ_params ] { binder_group } [ ":" term ] [ "where" ]
            { "|" NAME { binder_group } [ ":" term ] }
            [ deriving ]
structure = ("structure" | "class") NAME [ univ_params ] { binder_group }
            [ "extends" expr(51) ,+ ]
            [ ":" term ]
            [ "where" [ NAME "::" ] { field } ]
            [ deriving ]
field     = NAME { NAME } { binder_group } ":" term [ ":=" term ]
deriving  = "deriving" NAME ,+                     -- 可寫在第 1 欄

mutual    = "mutual" { decl } "end"
namespace = "namespace" NAME
section   = "section" [ NAME ]
end       = "end" [ NAME ]
open      = "open" NAME { NAME }
          | "open" NAME "(" { NAME } ")"            -- 只開放這幾個名稱
          | "open" NAME { NAME } "in" decl          -- 只對下一個宣告有效
export    = "export" NAME "(" { NAME } ")"
universe  = "universe" NAME { NAME }
variable  = "variable" { binder_group }
import    = "import" NAME
command   = "#" NAME term                           -- #eval、#check、#print axioms n
          | "#" "init_quot"
```

---

## 5. 項

```text
term      = expr(0)
expr(p)   = leading                                -- 向右延伸到底，沒有優先序
          | prefix { infix_tail(p) }
infix_tail(p) = op(q, assoc) ( leading | expr(q + 1 若左結合，否則 q) )   -- q ≥ p
          | ("→" | "->") expr(25)                  -- 需 p ≤ 25
          | user_postfix(q)                        -- 優先序 q 介於 p 與 max 之間
op(q, assoc) = 第 10 節表中的二元運算子 | user_infix

prefix    = "¬" expr(40) | "!" expr(40) | "-" expr(75)
          | user_prefix expr(該運算子的優先序)
          | app
app       = term_macro_call
          | postfix { arg }
arg       = "(" NAME ":=" term ")"                  -- 具名引數
          | ("fun" | "λ" | "do") …                 -- 尾隨的 lambda 或 do，必為最後一個引數
          | postfix
postfix   = atom { "." (NAME | NUM) | user_postfix_max }   -- "." 前不可有空白

leading   = fun | let | have | show | if | match
          | "do" stmt_seq
          | "by" tactic_seq
          | ("∀" | "∃") binders [ ":" term ] [ bound ] "," term
          | binder_group { binder_group } ("→" | "->") expr(25)
binders   = ( binder_group | NAME ) { binder_group | NAME }
bound     = ("∈" | "∉" | "<" | "≤" | ">" | "≥" | "≠") expr(51)   -- ∀ x ∈ s, p

binder_group = "(" [ mult ] NAME { NAME } ":" term ")"
             | "{" [ mult ] NAME { NAME } [ ":" term ] "}"
             | "[" [ NAME ":" ] term "]"
mult      = "0" | "1"                               -- 抹除、線性

fun       = ("fun" | "λ") fun_binder { fun_binder } [ ":" term ] "=>" term
          | ("fun" | "λ") arm { arm }
fun_binder = binder_group | NAME | "⟨" pattern ,* "⟩" | "(" pattern ,* ")"
let       = "let" NAME { binder_group | NAME } [ ":" term ] ":=" term [ ";" ] term
          | "let" pattern_atom ":=" term [ ";" ] term          -- "⟨…⟩" 或 "(…)"
have      = "have" [ NAME ] ":" term ":=" term [ ";" ] term
show      = "show" term ( "from" term | "by" tactic_seq )
if        = "if" [ NAME ":" ] term "then" term "else" term
match     = "match" term ,+ "with" arm { arm }
arm       = "|" pattern ,+ "=>" term

atom      = NUM | SCI | STR | CHAR
          | "s!" STR                                -- 字串插值
          | NAME [ ".{" level ,* "}" ]
          | "@" NAME [ ".{" level ,* "}" ]          -- 引數全部顯式
          | "_" | "?" NAME | "·" | "." NAME
          | sort
          | "(" ")"
          | "(" term ")"
          | "(" term ":" term ")"                   -- 型別標註
          | "(" part "," part { "," part } ")"      -- tuple
          | "(" "←" term ")"                        -- 只在 do 中
          | "⟨" term ,* "⟩"
          | "[" term ,* "]"
          | "#" "[" term ,* "]"
          | "{" struct_inst "}"
          | term_syntax                             -- 第 9 節
part      = term | "←" term
struct_inst = [ term "with" ] [ NAME ":=" term { "," NAME ":=" term } [ "," ] ] [ ":" term ]

sort      = "Prop" | "Sort" level_atom | "Type" [ type_level ]
type_level = NUM | "_" | "(" level ")" | universe 宣告過的名稱
           | 至多 3 字元、小寫開頭的名稱（u、v₁、u'）
level     = "max" level_atom level_atom | "imax" level_atom level_atom
          | level_atom { "+" NUM }
level_atom = NUM | NAME | "_" | "(" level ")"
```

`(… · …)` 裡的 `·` 會把整個括號變成 lambda，例如 `(· + 1)`。

---

## 6. 模式

```text
pattern      = pattern_head [ "+" NUM | "::" pattern ]
pattern_head = NAME "@" pattern_atom                -- "@" 前不可有空白
             | NAME { pattern_atom }                -- 變數，或建構子套用到引數
             | "." NAME { pattern_atom }
             | pattern_atom
pattern_atom = "_" | NAME | NUM | STR | CHAR
             | "." NAME | "." "(" term ")"          -- 不可及模式
             | "(" ")" | "(" pattern ")" | "(" pattern "," pattern { "," pattern } ")"
             | "⟨" pattern ,* "⟩"
             | "[" pattern ,* "]"
```

小數（`SCI`）不能當模式。

---

## 7. do 區塊

```text
stmt_seq  = stmt { ( ";" | 換行後同欄 ) stmt }
stmt      = "let" [ "mut" ] NAME [ ":" term ] ( ":=" | "←" | "<-" ) term
          | "let" [ "mut" ] pattern_atom ( ":=" | "←" | "<-" ) term
          | NAME ( "←" | "<-" ) term
          | NAME ":=" term                          -- 重新指定 mut 變數
          | "if" term "then" branch [ "else" ( stmt_if | branch ) ]   -- 沒有 if h : c 形式
          | "unless" term "do" stmt_seq
          | "for" pattern "in" term "do" stmt_seq
          | "match" scrut ,+ "with" { "|" pattern ,+ "=>" branch }
          | "return" [ term ]
          | "break" | "continue"
          | term
stmt_if   = "if" …                                  -- else if 連鎖，與外層 if 對齊
scrut     = term | ( "←" | "<-" ) term
branch    = "do" stmt_seq | 換行後的 stmt_seq | 同一行的單一 stmt
```

---

## 8. Tactic

```text
tactic_seq  = tactic_then { ( ";" | 換行後同欄 ) tactic_then }
tactic_then = tactic { "<;>" tactic }

tactic = ( "·" | "." ) tactic_seq
       | "(" tactic_seq ")"
       | "intro" { NAME | "_" | rpat_tuple }
       | "intros"
       | "rintro" { NAME | "_" | rpat_atom }
       | "exact" term | "apply" term | "refine" term | "specialize" term
       | "show" term | "run_tac" term
       | "exists" term ,+
       | "funext" { NAME | "_" }
       | "let" NAME { binder_group | NAME } [ ":" term ] ":=" term
       | "have" rpat_tuple ":=" term
       | ( "have" | "haveI" ) [ NAME ] [ ":" term ] ":=" term
       | "rfl" | "assumption" | "cc" | "constructor" | "trivial" | "contradiction"
       | "exfalso" | "left" | "right" | "decide" | "omega" | "ring" | "skip" | "split"
       | "sat_decide" | "bool_decide" | "bv_decide" | "smt"
       | "linarith" [ "[" term ,* "]" ]
       | "fail" [ STR ]
       | "by_cases" [ NAME ":" ] term
       | "generalize" [ NAME ":" ] expr(51) "=" NAME [ at ]
       | "cases" term [ "with" alt { alt } ]
       | "induction" NAME [ "generalizing" NAME { NAME } ] [ "with" alt { alt } ]
       | "match" term ,+ "with" { "|" pattern ,+ "=>" tactic_seq }
       | "rcases" term "with" rpat
       | "obtain" rpat ":=" term
       | ( "rw" | "rewrite" ) rules [ at ]
       | "rwa" rules [ "at" NAME ]
       | "simp" [ "only" ] [ rules ] [ at ]
       | "unfold" NAME { NAME } [ at ]
       | "subst" NAME
       | "revert" { NAME } | "clear" { NAME }
       | "first" "|" tactic_seq { "|" tactic_seq }
       | "try" tactic_seq | "repeat" tactic_seq | "all_goals" tactic_seq
       | "next" { NAME | "_" } "=>" tactic_seq
       | "calc" step { step }
       | tactic_macro_call                          -- 第 9 節

at       = "at" ( "*" | ( NAME | "⊢" ) { NAME | "⊢" } )
alt      = "|" [ "." ] NAME { NAME | "_" } "=>" tactic_seq
rules    = "[" [ rule ,+ ] "]"
rule     = [ "←" | "<-" ] term
rpat     = rpat_atom { "|" rpat_atom }
rpat_atom = "_" | NAME | rpat_tuple | "(" rpat ")"
rpat_tuple = "⟨" rpat ,* "⟩"
step     = term ":=" term                           -- 之後各步以 _ 開頭
```

---

## 9. 語法擴充

這些宣告本身的文法是固定的，但它們會改變其他規則：在 `user_infix`、`user_prefix`、`user_postfix`、`user_postfix_max`、`term_macro_call`、`tactic_macro_call`、`term_syntax` 這幾個掛載點加入新的選項（見 1.3）。

```text
infix_decl    = ( "infixl" | "infixr" | "infix" | "prefix" | "postfix" ) ":" ( NUM | "max" )
                STR "=>" NAME
notation_decl = "notation" ":" NUM NAME STR NAME "=>" term

macro_decl    = "macro" STR { macro_param | STR } ":" ( "term" | "tactic" ) "=>" "`(" body ")"
              | "macro" STR { macro_param | STR } ":" "tactic" "=>" "`(" "tactic" "|" body ")"
macro_param   = NAME ":" ( "term" [ ":" NUM ] | "term" "," "*" | "ident" | "num"
                         | "tactic" | "tacticSeq" )

syntax_cat    = "declare_syntax_cat" NAME
syntax_decl   = "syntax" [ ":" NUM ] { STR | NAME [ ":" NUM ] } ":" NAME
macro_rules   = "macro_rules" { "|" "`(" pattern_text ")" "=>" "`(" body ")" }
```

掛載點的意義：

| 掛載點 | 宣告來源 | 位置 |
|---|---|---|
| `user_infix` | `infixl`、`infixr`、`infix`、`notation` | `infix_tail` 的運算子 |
| `user_prefix` | `prefix` | `prefix` |
| `user_postfix` / `user_postfix_max` | `postfix:N` / `postfix:max` | `infix_tail` / `postfix` |
| `term_macro_call` | `macro … : term` | `app` 開頭，以巨集名稱開始 |
| `tactic_macro_call` | `macro … : tactic` | `tactic`，以巨集名稱開始 |
| `term_syntax` | `syntax … : term`（以關鍵字字串開頭） | `atom` |

`body` 與 `pattern_text` 是巨集展開前的原始 token 序列。其中的 `$x` 或 `$x:cat` 代表參數，展開後再依一般文法剖析。

---

## 10. 運算子表

數字越大結合越緊。比較運算子是左結合，不是 Lean 的不可結合。

| 優先序 | 運算子 | 結合 |
|---|---|---|
| 10 | `<\|`、`$` | 右 |
| 10 | `\|>` | 左 |
| 20 | `↔` | 左 |
| 25 | `→`、`->` | 右 |
| 30 | `∨`、`\|\|` | 右 |
| 35 | `∧`、`&&`、`×` | 右 |
| 40 | `¬`、`!`（前綴） | — |
| 50 | `=`、`==`、`!=`、`≠`、`<`、`>`、`≤`、`<=`、`≥`、`>=`、`∈`、`∉` | 左 |
| 55 | `>>=`、`\|\|\|` | 左 |
| 58 | `^^^` | 左 |
| 60 | `&&&` | 左 |
| 65 | `+`、`-`、`++` | 左 |
| 67 | `::` | 右 |
| 70 | `*`、`/`、`%` | 左 |
| 75 | `^`、`▸` | 右 |
| 75 | `<<<`、`>>>` | 左 |
| 75 | `-`（前綴） | — |
| 90 | `∘` | 右 |
| 100 | `<$>` | 右 |
| 應用 | `f x y` | 左 |
| 最高 | `e.f`、`e.1`、`postfix:max` | 後綴 |

使用者運算子依宣告的數字插入這張表；`max` 是 1024。

---

## 11. 縮排規則摘要

完整規則與範例見 [syntax.md 第 2 節](syntax.md#2-縮排)。

剖析器維護框架堆疊，每個框架有三個欄位：

- `min_col`：欄位 ≥ `min_col` 的 token 可見。
- `exc_col`：恰好在這一欄的 `|`、`then`、`else` 也可見。
- `start`：一個陳述或 tactic 的第一個 token 不論欄位都可見。

不可見的 token 會結束目前的結構。各處的框架如下：

| 位置 | 規則 |
|---|---|
| 宣告 | 從第 1 欄開始；內容的 `min_col` 是 2。`where`、`termination_by`、`decreasing_by`、`ensures_by`、`deriving` 可寫在第 1 欄，仍屬於上面的宣告 |
| 括號 `( ) [ ] { } ⟨ ⟩ #[ ]` | 縮排失效（`min_col` 為 0），但裡面的 `do`、`by`、分支會再建立自己的框架 |
| `let`／`have` 在第 c 欄 | 型別與值的 `min_col` 是 c + 1；主體的 `min_col` 是 c |
| `match` 分支在第 c 欄 | `=>` 右邊的 `min_col` 是 c + 1 |
| `if` 在第 c 欄（不在括號內） | 條件與分支的 `min_col` 是 c + 1；`then`、`else` 可以寫在第 c 欄 |
| `do`、tactic 序列 | 第一個陳述的欄位 c 是對齊欄：下一行同在第 c 欄的 token 開始新陳述，更右邊的是續行 |
| `calc` | 每一步的證明延伸到下一個以 `_` 開頭的行 |
