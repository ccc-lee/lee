# Lee 證明教學

Lee 的定理就是型別，證明就是那個型別的項；`lee check` 讓核心（kernel）重新檢查每一個證明。這份教學從等式開始，一路到歸納法與自動化 tactic。先讀過[語言教學](tutorial.md)會比較好懂。

標成 `lee` 的程式碼區塊都是完整的原始檔，`lee check` 必須接受（完整測試會檢查）。

## 1. 命題與證明

`theorem 名稱 : 命題 := 證明`。最簡單的證明是 `rfl`：兩邊算完相同。

```lee
theorem two_plus_two : 2 + 2 = 4 := rfl

theorem and_example : 1 < 2 ∧ 3 ≠ 4 := by decide
```

`decide` 對可判定的封閉命題直接計算真假。`∧`、`∨`、`¬`、`→`、`↔`、`∀`、`∃` 都可以用。

## 2. 定義預設不展開

和 Lean 最大的不同：一般的 `def` 對證明是不透明的。要讓證明看到定義的內容，用 `unfolding` 列出它（或在 tactic 裡 `unfold`）：

```lee
def double (n : Nat) : Nat := n + n

theorem double_two : double 2 = 4 unfolding double := rfl

theorem double_three : double 3 = 6 := by
  unfold double
  rfl
```

`abbrev`、`instance` 與 `@[reducible]` 的定義在任何地方都會展開。這個規則讓證明不會因為某個定義的內部改了就悄悄變慢或改變意義。

## 3. Tactic

`by` 之後是一串 tactic，每個把目前的目標（goal）換成更簡單的目標：

```lee
theorem imp_trans (p q r : Prop) (hpq : p → q) (hqr : q → r) : p → r := by
  intro hp
  apply hqr
  apply hpq
  exact hp

theorem and_swap (p q : Prop) (h : p ∧ q) : q ∧ p := by
  obtain ⟨hp, hq⟩ := h
  constructor
  · exact hq
  · exact hp

theorem or_swap (p q : Prop) (h : p ∨ q) : q ∨ p := by
  cases h with
  | inl hp => exact Or.inr hp
  | inr hq => exact Or.inl hq
```

常用的有：`intro`（引入假設）、`exact`（直接給項）、`apply`（用一條引理，剩下它的前提）、`constructor`（拆 `∧`、`↔`）、`left`／`right`（選 `∨` 的一邊）、`cases`、`obtain ⟨a, b⟩ := h`（拆開假設）、`exists`（給 `∃` 的見證）、`·`（處理一個子目標）。

## 4. 改寫

`rw [h]` 用等式 `h : a = b` 把目標中的 `a` 換成 `b`（`← h` 反方向）。改寫完 `rw` 只試「可化約的」`rfl`（只展開 `abbrev` 與 instance），所以目標裡有不透明的定義時要再補一步：

```lee
theorem rw_example (a b c : Nat) (h1 : a = b) (h2 : b = c) : a = c := by
  rw [h1, h2]

def double (n : Nat) : Nat := n + n

theorem rw_then (a : Nat) (h : a = 3) : double a = 6 := by
  rw [h]
  unfold double
  rfl
```

`simp [規則]` 反覆改寫到不能再改；標了 `@[simp]` 的定理會自動使用。

## 5. 歸納法

對遞迴定義的函數，證明通常也用歸納法。`induction n with` 分成基本情形與歸納步驟，歸納步驟有歸納假設 `ih`：

```lee
import Std.List

def sumTo : Nat → Nat
  | 0 => 0
  | n + 1 => sumTo n + (n + 1)

theorem sumTo_succ (n : Nat) : sumTo (n + 1) = sumTo n + (n + 1) unfolding sumTo := rfl

def len {α : Type} : List α → Nat
  | [] => 0
  | _ :: xs => len xs + 1

theorem len_append {α : Type} (xs ys : List α) : len (xs ++ ys) = len xs + len ys
    unfolding len := by
  induction xs with
  | nil =>
    rw [List.nil_append]
    show len ys = 0 + len ys
    rw [Nat.zero_add]
  | cons x xs ih =>
    rw [List.cons_append]
    show len (xs ++ ys) + 1 = (len xs + 1) + len ys
    rw [ih]
    omega
```

`unfolding len` 讓證明能計算 `len`；`List.nil_append`、`List.cons_append`（`Std.List`）先把 `++` 化開，`show` 再把目標換成定義上相等的寫法（`len` 的一步計算明白寫出來），最後 `omega` 處理加法的重排。

## 6. 算術自動化

`omega`（`import Std.Arith`）證明自然數與整數上的線性算術：`+`、常數倍、`≤ < = ≠`、常數的 `/` 與 `%`，並使用脈絡中的假設。`Int` 要 `import Std.Int`：

```lee
import Std.Int

theorem lin (a b : Nat) (h1 : a + 2 ≤ b) (h2 : b < 10) : a < 8 := by omega

theorem parity (n : Nat) (h : n % 2 = 1) : (n + 1) % 2 = 0 := by omega

theorem ints (x y : Int) (h1 : 2 * x + 3 * y = 7) (h2 : x - y = 1) : x = 2 := by omega
```

其他自動化：`linarith`（有序體上的線性不等式）、`ring`（交換環的恆等式，`import Std.Ring`）、`positivity`、`norm_num`、`simp_all`、`grind`。`smt` 把目標交給 z3，結果被當成公理，`lee-check` 預設拒絕（見 [trust.md](trust.md)）。

## 7. 程式與規格

定理可以談論程式。`requires`／`ensures` 把前置條件與保證寫進定義，Lee 產生 `f.spec` 定理並嘗試自動證明：

```lee
import Std.Arith

def safeSub (a b : Nat) : Nat
  requires h : b ≤ a
  ensures result + b = a
  := a - b

def useIt (x : Nat) : Nat :=
  if h : 3 ≤ x then safeSub x 3 else 0

theorem safeSub_ok : safeSub 5 3 (by decide) + 3 = 5 := safeSub.spec 5 3 (by decide)
```

呼叫 `safeSub a b` 時，`b ≤ a` 要能從脈絡證出（這裡由 `if h : 3 ≤ x` 提供）；證不出來是編譯錯誤。

## 8. 檢查與信任

- `lee check File.lee`：elaborate 並讓核心檢查每個證明。
- `lee dump --core File.lee > File.core`，再 `lee-check File.core`：只用核心（沒有 elaborator）重新檢查。
- `lee report File.lee`：列出每個定理依賴的公理與被信任的部分（`@[extern_c]`、`smt`）。

一個證明不依賴 `sorry` 一類的東西：Lee 沒有 `sorry`，寫不完的證明就是錯誤。完整的信任基礎見 [trust.md](trust.md)。
