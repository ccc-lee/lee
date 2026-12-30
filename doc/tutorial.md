# Lee 語言教學

這份教學從零開始介紹 Lee：怎麼寫函數、資料型別、型別類別與 `IO` 程式，怎麼執行與編譯。證明另見[證明教學](proofs.md)；完整的語法規格見 [syntax.md](syntax.md)，標準函式庫的參考用 `lee doc` 產生。

Lee 的語法長得像 Lean 4，但它不是 Lean。最大的差別有三個：elaborator 從不猜測、定義預設不展開（證明要用到定義的內容時要明說）、每個變數有乘數（0、1、ω）決定它是否留到執行期。

標成 `lee` 的程式碼區塊都是完整的原始檔，`lee check` 必須接受（完整測試會檢查）。

## 1. 第一個程式

建立專案並執行：

```sh
lee new hello
cd hello
lee run
```

`src/Main.lee` 的 `main` 是程式的進入點。也可以直接執行單一檔案：`lee run File.lee`。`lee check` 只檢查型別與證明，`lee build` 透過 C 編譯成原生執行檔。

```lee
def main : IO Unit := do
  IO.println "hello, Lee"
  let n := 6 * 7
  IO.println s!"the answer is {n}"
```

`s!"…{e}…"` 是字串內插，`{e}` 裡的值要有 `ToString`。

## 2. 值與函數

`def` 定義一個名稱。參數寫在名稱後面，型別寫在冒號後面：

```lee
def square (n : Nat) : Nat := n * n

def hyp (a b : Nat) : Nat := square a + square b

-- 匿名函數：`fun x => …`，`·` 是單一參數的簡寫
def twice (f : Nat → Nat) (x : Nat) : Nat := f (f x)

def main : IO Unit := do
  IO.println (toString (hyp 3 4))
  IO.println (toString (twice (fun x => x + 3) 10))
  IO.println (toString (twice (· * 2) 5))
```

`Nat` 是任意大小的自然數，`Int` 在 `import Std.Int` 之後可用；固定寬度的 `UInt8`…`UInt64`、`Float`、`Char`、`String`、`Bool` 都在核心裡。

`let` 在函數裡命名中間值，`if … then … else …` 是運算式：

```lee
def collatz (n : Nat) : Nat :=
  if n % 2 == 0 then n / 2 else 3 * n + 1

def describe (n : Nat) : String :=
  let parity := if n % 2 == 0 then "even" else "odd"
  s!"{n} is {parity}"

def main : IO Unit := do
  IO.println (describe (collatz 7))
```

## 3. 模式比對與遞迴

`match` 依建構子分情形；函數也可以直接用 `|` 列出各情形。遞迴預設是結構遞迴（參數變小），Lee 會自己檢查：

```lee
def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib n + fib (n + 1)

def sum : List Nat → Nat
  | [] => 0
  | x :: xs => x + sum xs

def firstOr (d : Nat) (xs : List Nat) : Nat :=
  match xs with
  | [] => d
  | x :: _ => x

def main : IO Unit := do
  IO.println (toString (fib 20))
  IO.println (toString (sum [1, 2, 3, 4]))
  IO.println (toString (firstOr 0 []))
```

參數不是結構上變小時，用 `termination_by` 給一個遞減的 `Nat` 量度；`decreasing_by` 可以自己證明它遞減（預設會試 `omega`，需要 `import Std.Arith`）：

```lee
import Std.Arith

def digits (n : Nat) : Nat :=
  if h : n < 10 then 1 else 1 + digits (n / 10)
termination_by n

def main : IO Unit := do
  IO.println (toString (digits 12345))
```

## 4. 資料型別

`structure` 是有名欄位的紀錄，`inductive` 列出建構子：

```lee
structure Point where
  x : Nat
  y : Nat

def Point.add (p q : Point) : Point := ⟨p.x + q.x, p.y + q.y⟩

inductive Shape where
  | circle (r : Nat)
  | rect (w h : Nat)

def Shape.area : Shape → Nat
  | .circle r => 3 * r * r
  | .rect w h => w * h

inductive Tree where
  | leaf
  | node (l : Tree) (v : Nat) (r : Tree)

def Tree.size : Tree → Nat
  | .leaf => 0
  | .node l _ r => l.size + 1 + r.size

def main : IO Unit := do
  let p := Point.add ⟨1, 2⟩ { x := 10, y := 20 }
  IO.println s!"({p.x}, {p.y})"
  IO.println (toString (Shape.area (.rect 3 4)))
  IO.println (toString (Tree.node .leaf 5 (.node .leaf 6 .leaf)).size)
```

`p.add q` 是 `Point.add p q` 的簡寫（以型別的名稱空間找函數）；`⟨…⟩` 依序填欄位，`{ x := …, y := … }` 依名稱填。

型別可以帶參數，`Option`、`List`、`Prod`（`α × β`）就是這樣定義的：

```lee
inductive MyList (α : Type) where
  | nil
  | cons (head : α) (tail : MyList α)

def MyList.length {α : Type} : MyList α → Nat
  | .nil => 0
  | .cons _ t => 1 + t.length

def safeDiv (a b : Nat) : Option Nat :=
  if b == 0 then none else some (a / b)

def main : IO Unit := do
  IO.println (toString (MyList.cons 1 (.cons 2 .nil)).length)
  match safeDiv 7 0 with
  | some q => IO.println s!"quotient {q}"
  | none => IO.println "division by zero"
```

`{α : Type}` 是隱式參數：呼叫時不寫，由其他參數推出來。

## 5. 型別類別

`class` 宣告一組運算，`instance` 給某個型別的實作；`[ToString α]` 這種方括號參數要求呼叫端的型別有實例：

```lee
class Describe (α : Type) where
  describe : α → String

instance : Describe Bool where
  describe b := if b then "yes" else "no"

instance : Describe Nat where
  describe n := s!"the number {n}"

def describeAll {α : Type} [Describe α] (xs : List α) : List String :=
  xs.map Describe.describe

def main : IO Unit := do
  IO.println (toString (describeAll [true, false]))
  IO.println (toString (describeAll [1, 2]))
```

核心已有的類別包括 `ToString`、`BEq`（`==`）、`Ord`、`Hashable`、`Inhabited`、`Add`／`Mul` 等運算子、`DecidableEq`（`if a = b then …`）。

## 6. `IO` 與 `do`

`IO α` 是會產生副作用、最後給出 `α` 的動作。`do` 區塊依序執行動作：`let x ← act` 取出結果，`let mut` 宣告可重新指派的變數，`for x in xs do` 是迴圈。Lee 沒有 `while`：用 `for` 走過一個範圍，或寫遞迴函數。

```lee
def countdown : Nat → IO Unit
  | 0 => IO.println "liftoff"
  | n + 1 => do
    IO.println (toString (n + 1))
    countdown n

def main : IO Unit := do
  countdown 3
  let mut total := 0
  for x in [1, 2, 3, 4, 5] do
    if x % 2 == 1 then
      total := total + x
  IO.println s!"sum of odd numbers: {total}"
```

`main` 可以帶參數並傳回結束碼：`def main (args : List String) : IO UInt32`。命令列參數用 `lee run File.lee a b` 或 `lee run File.lee -- a b` 傳入。

## 7. 標準函式庫

`import Std.X` 載入模組。常用的有：

| 模組 | 內容 |
|---|---|
| `Std.Arith`、`Std.Nat`、`Std.Int` | 自然數與整數的引理，`omega` |
| `Std.List`、`Std.ListLemmas` | list 的運算與引理 |
| `Std.HashMap`、`Std.TreeMap`、`Std.Deque`、`Std.PriorityQueue` | 資料結構 |
| `Std.Json`、`Std.Toml`、`Std.Csv`、`Std.Regex` | 文字格式 |
| `Std.Http`、`Std.Tcp`、`Std.WebSocket` | 網路 |

```lee
import Std.TreeMap

def wordCounts (ws : List String) : TreeMap String Nat :=
  ws.foldl (fun m w => m.insert w (m.getD w 0 + 1)) TreeMap.empty

def main : IO Unit := do
  let m := wordCounts ["a", "b", "a", "c", "a"]
  for (w, n) in m.toList do
    IO.println s!"{w}: {n}"
```

所有宣告的型別與文件用 `lee doc --open` 瀏覽。

## 8. 編譯與 C

`lee build -o out File.lee` 把程式編譯成原生執行檔（經過 C 編譯器）。`@[extern_c "sym"]` 讓一個 Lee 函數在執行時呼叫 C 函數 `sym`，而證明看到的是 Lee 的定義（兩者一致由你保證，見 [trust.md](trust.md)）：

```lee
@[extern_c "lee_add_u64"]
def addU64 (a b : UInt64) : UInt64 := a + b

theorem addU64_def (a b : UInt64) : addU64 a b = a + b unfolding addU64 := rfl
```

C 端寫 `uint64_t lee_add_u64(uint64_t a, uint64_t b)`，用 `lee run --ffi add.c File.lee` 或 `lee build --ffi add.c` 帶入。參數可以是數字（`UInt8`…`UInt64` 是 `uint8_t`…`uint64_t`，`Bool` 是 `bool`）、`String`（`const char *`）、`Ptr`（任何指標；當結果是 `void *`）、`Array UInt8`、數字的結構（`const struct S *`）與數字到數字的函數（C 以 `lee_callback` 呼叫）。C 函數要依這些型別定義：`lee build` 依它們宣告 C 函數，型別不符在 C 裡是未定義行為。

## 9. 接下來

- [證明教學](proofs.md)：替程式寫定理並證明。
- [syntax.md](syntax.md)：完整的語法規格。
- [trust.md](trust.md)：一個「通過」的結果信任了哪些東西。
- `skills/lee/SKILL.md`：與 Lean 的差異與各版本新增功能的速查。
