# calculus：Cauchy 序列、函數極限、連續與導數

本目錄是 minimath（Lean 4）的 `calculus/` 移植到 Lee 的版本，只使用 Lee 的 `Std.Rat`，並以兩種不同的進路研究極限：

- `calculus/Cauchy.lee` 從數列收斂、柯西性與 Heine 序列判別法出發。
- `calculus/EpsilonDelta.lee` 從 Weierstrass 的 ε–δ 定義、鄰域與連續性出發。

嚴格來說，兩套體系沒有各自宣告一套新的公理；它們共享 Lean 核心所提供的 `Rat` 有序域接口。
差異主要在「定義極限時先量化什麼」：前者先談數列及其行為，後者先談一點附近的全部輸入。
兩者並列，是為了說明 Cauchy 的序列觀點與 Weierstrass 的鄰域觀點其實相容，並讓兩個檔案互相提供輔助引理。

| 比較面向 | `CauchyCalculus` | `EpsilonDelta` |
|---|---|---|
| 核心物件 | 數列 `Nat → Rat` | 函數 `Rat → Rat` |
| 逼近方式 | 存在自然數 `N`，使之後各項接近極限 | 存在正有理數 `δ`，控制一點附近的所有輸入 |
| 函數極限 | 所有逼近 `a` 的數列都使函數值逼近 `L` | 直接要求附近的 `x` 都使 `f x` 逼近 `L` |
| 連續性 | 透過 Heine 極限與直接定義對照 | 直接定義 `Continuous`，並證明其等價於極限值等於函數值 |
| 導數 | 以差商的序列極限定義 | 本檔不處理導數 |

## 體系一：`CauchyCalculus`——序列、柯西性與 Heine 極限

### 數學背景與基礎進路

原始碼直接採用柯西序列、Heine 序列式極限與 Weierstrass ε–δ 極限的傳統名稱。
其數學背景是：

- 數列 $`(s_n)`$ 收斂到 $`L`$ ，表示對每個 $`\varepsilon>0`$ ，從某個指標以後，所有 $`s_n`$ 都落在 $`(L-\varepsilon,L+\varepsilon)`$ 中。
- 柯西序列不預先指定極限，只要求任意兩項在充分靠後的位置都能互相靠近。
- Heine 判別法把函數極限改寫為：每一個逼近 $`a`$ 且不等於 $`a`$ 的數列，其函數值都逼近 $`L`$ 。
- 導數則由差商 $`\frac{f(x+h)-f(x)}{h}`$ 的極限給出；這裡要求對每一個非零且趨近 $`0`$ 的增量數列 $`h_n`$ ，差商數列都收斂。

因此這個體系的核心不是直接檢查某個函數鄰域，而是先建立「尾部可控」的序列觀點，再把函數極限與導數都表述成序列命題。

### 底層公理接口與定義的數學意義

本檔沒有 `axiom` 宣告。
它使用的底層數學契約來自 Lean 核心的 `Rat`，原始碼透過下列介面呼叫：

| 底層契約 | 數學意義 | 原始碼中的例子 |
|---|---|---|
| `Rat` 的全序與三歧性 | 任意兩數可比較；配合反自反性可處理唯一性 | `Rat.le_total`、`Rat.lt_iff_le_and_ne` |
| 有理域運算 | 加法、乘法及非負性與大小關係相容 | `Rat.add_lt_add_left`、`Rat.mul_le_mul_of_nonneg_left` |
| 乘法消去與非零元素可逆 | 支援除法、分式及倒數的代數恆等式 | `Rat.inv_mul_cancel`、`Rat.mul_inv_cancel` |
| 除法是乘以倒數 | 把 $`a/b`$ 化為 $`a\cdot b^{-1}`$ ，統一代數證明 | `Rat.div_def` |
| 自然數、整數轉為有理數 | 連接序數指標與有理數量，支援取整 | `Rat.natCast_add`、`Rat.le_ceil` |
| 古典選擇 | 從非空存在性敘述中選出具體反例 | `Classical.choose`、`Classical.choose_spec` |

其中「取整」並非只作形式上的轉換。
`archimedean` 令 $`c=\lceil 1/\eta\rceil`$ ，並以 `c.toNat` 取得自然數上界，證明任意正有理數 $`\eta`$ 都存在 $`N`$ ，使所有 $`n\ge N`$ 都滿足
$`\frac1{n+1}<\eta`$ 。
這正是由序列逼近轉入點鄰域時所需的阿基米德性。

五個主要定義的數學意義如下：

- `Converges s L`： $`s_n\to L`$ 的 ε–N 定義，即對每個 $`\varepsilon>0`$ ，存在 $`N`$ ，使 $`n\ge N`$ 時
  $`L-\varepsilon<s_n<L+\varepsilon`$ 。
- `IsCauchy s`：對每個 $`\varepsilon>0`$ ，存在共同起點 $`N`$ ，使所有 $`m,n\ge N`$ 都滿足
  $`|s_m-s_n|<\varepsilon`$ 的雙邊不等式形式。
- `SeqLimit f a L`：Heine 序列式極限；所有 $`s_n\ne a`$ 且 $`s_n\to a`$ 的數列，都使 $`f(s_n)\to L`$ 。
- `EpsDeltaLimit f a L`：Weierstrass 直接極限；每個輸出誤差 $`\varepsilon`$ 都由某個正半徑 $`\delta`$ 控制。
- `HasDerivAt f x df`：差商序列的極限定義；對每個逐項非零且 $`h_n\to0`$ 的數列，都有
  $`\frac{f(x+h_n)-f(x)}{h_n}\to df`$ 。

### 主要定理與證明想法

#### 數列極限的唯一性

若數列同時收斂到 $`L<M`$ ，取
$`\varepsilon=(M-L)/2>0`$ 。
收斂到 $`L`$ 的尾部落在 $`(L-\varepsilon,L+\varepsilon)`$ ，收斂到 $`M`$ 的尾部落在 $`(M-\varepsilon,M+\varepsilon)`$ 。
這兩個區間在端點相接但不相交，於是同一個尾項必須同時嚴格大於 $`M-\varepsilon`$ 且小於 $`L+\varepsilon`$ ，得到矛盾。
`converges_unique_lt` 保存這個矛盾步驟，`converges_unique` 再依全序性分成 $`L=M`$ 、 $`L<M`$ 、 $`M<L`$ 三種情況。

#### 極限的代數運算

- `converges_add` 對兩個數列各用 $`\varepsilon/2`$ ，再取兩者門檻的最大值。
  若 $`|s_n-L|<\varepsilon/2`$ 且 $`|t_n-M|<\varepsilon/2`$ ，則兩者相加的誤差小於 $`\varepsilon`$ 。
- `converges_neg` 不必縮小 $`\varepsilon`$ ；把不等式反向並套用負號運算即可。
- `converges_sub` 由加法與負號法則合成。

#### 收斂數列必為柯西序列

`converges_cauchy` 對給定 $`\varepsilon`$ 改用 $`\varepsilon/2`$ 。
兩個尾項都位於極限 $`L`$ 的 $`\varepsilon/2`$ 鄰域內，因此彼此相距小於 $`\varepsilon`$ 。
`near_near` 將這個「同一中心、同一半徑」的情況化成兩個所需的雙邊不等式。

#### Heine 極限與 ε–δ 極限的等價

`seqLimit_of_epsDelta` 是容易方向：

1. 對輸出誤差 $`\varepsilon`$ 取得輸入半徑 $`\delta`$ 。
2. 數列既然收斂到 $`a`$ ，便存在 $`N`$ ，使之後各項都進入 $`(a-\delta,a+\delta)`$ 。
3. 對每個尾項套用 $`\delta`$ 的控制，便得到 $`f(s_n)`$ 位於 $`L`$ 的 $`\varepsilon`$ 鄰域內。

`epsDelta_of_seqLimit` 是反向方向，證明採反證法：

1. 若 ε–δ 極限失敗，則存在固定 $`\varepsilon>0`$ ，使每個 $`\delta>0`$ 都有靠近 $`a`$ 、但其函數值不在 $`L`$ 的 $`\varepsilon`$ 鄰域內的反例。
2. 對每個 $`n`$ 選擇半徑 $`\delta_n=1/(n+1)`$ 的反例，組成數列 $`(s_n)`$ 。
3. `archimedean` 保證 $`s_n\to a`$ ；`near_mono` 把較大的 $`\varepsilon`$ 鄰域縮小到 $`\delta_n`$ 鄰域。
4. 序列式極限於是要求 $`f(s_n)`$ 最終進入 $`L`$ 的 $`\varepsilon`$ 鄰域，與每個 $`s_n`$ 都是反例矛盾。

原始碼註解特別指出，反方向需要阿基米德性與選擇公理。
阿基米德性已由 `archimedean` 對 `Rat` 證明；選擇部分則由 `Classical.choose` 實現。

#### 導數的基本法則

- `deriv_const` 直接把差商化為 $`0/h=0`$ 。
- `deriv_id` 使用 $`(x+h)-x=h`$ ，所以差商恆為 $`1`$ 。
- `deriv_add` 先把差商拆成兩個差商之和，再套用數列極限的加法法則。
- `deriv_neg` 把負號移到差商外，再套用收斂數列的負號法則。

### 數學 ↔ 程式對照表

| 數學概念／定理 | Lean 名稱 | 檔案 |
|---|---|---|
| 數列收斂 $`s_n\to L`$ | `CauchyCalculus.Converges` | `calculus/Cauchy.lee` |
| 常數數列收斂到自身 | `CauchyCalculus.converges_const` | `calculus/Cauchy.lee` |
| 不同極限不可能同時成立 | `CauchyCalculus.converges_unique_lt` | `calculus/Cauchy.lee` |
| 數列極限唯一 | `CauchyCalculus.converges_unique` | `calculus/Cauchy.lee` |
| 和數列的極限 | `CauchyCalculus.converges_add` | `calculus/Cauchy.lee` |
| 負號數列的極限 | `CauchyCalculus.converges_neg` | `calculus/Cauchy.lee` |
| 差數列的極限 | `CauchyCalculus.converges_sub` | `calculus/Cauchy.lee` |
| 柯西序列 | `CauchyCalculus.IsCauchy` | `calculus/Cauchy.lee` |
| 收斂數列必為柯西序列 | `CauchyCalculus.converges_cauchy` | `calculus/Cauchy.lee` |
| 同一鄰域內兩點的距離界 | `CauchyCalculus.near_near` | `calculus/Cauchy.lee` |
| Heine 序列式函數極限 | `CauchyCalculus.SeqLimit` | `calculus/Cauchy.lee` |
| 比較用 ε–δ 極限 | `CauchyCalculus.EpsDeltaLimit` | `calculus/Cauchy.lee` |
| ε–δ 極限推出序列式極限 | `CauchyCalculus.seqLimit_of_epsDelta` | `calculus/Cauchy.lee` |
| 正有理數的阿基米德性 | `CauchyCalculus.archimedean` | `calculus/Cauchy.lee` |
| 序列式極限推出 ε–δ 極限 | `CauchyCalculus.epsDelta_of_seqLimit` | `calculus/Cauchy.lee` |
| Heine 與 Weierstrass 極限等價 | `CauchyCalculus.seqLimit_iff_epsDelta` | `calculus/Cauchy.lee` |
| 以差商序列定義導數 | `CauchyCalculus.HasDerivAt` | `calculus/Cauchy.lee` |
| 常數函數的導數 | `CauchyCalculus.deriv_const` | `calculus/Cauchy.lee` |
| 恆等函數的導數 | `CauchyCalculus.deriv_id` | `calculus/Cauchy.lee` |
| 導數的加法法則 | `CauchyCalculus.deriv_add` | `calculus/Cauchy.lee` |
| 導數的負號法則 | `CauchyCalculus.deriv_neg` | `calculus/Cauchy.lee` |

### 設計取捨

- 本體系以數列為起點，能自然地表達柯西性，也讓導數定義涵蓋「所有」非零增量序列，而非只選一條特定逼近路徑。
- 函數只取 `Rat → Rat`，因而所有輸出都能由同一套有理數代數處理，但沒有處理實數或無理數輸入。
- `Converges` 與 `IsCauchy` 直接寫雙邊嚴格不等式，避免在第一階段引入絕對值。
- `EpsDeltaLimit` 特意放在本檔，作為 Heine 定義與另一檔直接定義之間的比較介面。
- 反向 Heine 證明使用 `Classical.choose` 選取每個半徑的反例；代價是證明依賴 Lean 的古典選擇機制。
- 導數目前只建立常數、恆等函數、加法與負號法則，沒有把乘除、鏈式法則納入本檔。

## 體系二：`EpsilonDelta`——鄰域、直接極限與連續性

### 數學背景與基礎進路

這個體系採 Weierstrass 的 ε–δ 語言。
極限不是先寫成「對每條逼近數列」，而是直接說：對每個輸出誤差 $`\varepsilon>0`$ ，存在輸入半徑 $`\delta>0`$ ，使 $`a`$ 附近的所有 $`x`$ 都得到同樣的控制。

連續性則把極限值固定為 $`f(a)`$ ：
$`\lim_{x\to a}f(x)=f(a)`$ 。
在此觀點下，連續性是函數在某一點的局部性質，而極限的四則運算可以直接透過誤差估計完成。

原始碼的主要順序是：

1. 建立 `Near` 鄰域與誤差運算。
2. 定義 `Limit` 與 `Continuous`。
3. 證明極限唯一及連續性判準。
4. 加入乘法所需的絕對值。
5. 證明乘法、倒數與除法的極限。
6. 與 `Cauchy.lee` 的 Heine 定義接上。

### 底層公理接口與定義的數學意義

本檔同樣沒有另立公理，並直接沿用 `Cauchy.lee` 與 Lean 核心 `Rat` 的有序域接口。

| 底層契約 | 數學意義 | 原始碼中的例子 |
|---|---|---|
| 雙邊鄰域 | $`a-r<x<a+r`$ 表示 $`x`$ 距 $`a`$ 小於 $`r`$ | `Near` |
| 正數的最小值 | 同時保留兩條誤差限制時，取較嚴格者 | `rmin` |
| 絕對值 | 將正負數統一成非負距離 | `rabs` |
| 三角不等式 | 估計和的誤差 | `rabs_add` |
| 絕對值與乘法相容 | 估計乘積誤差 | `rabs_mul` |
| 非零數可逆 | 倒數與除法極限所需 | `rabs_inv`、`Rat.div_def` |

`Near` 是本體系的基本語言：
`Near a r x` 展開後就是 $`a-r<x<a+r`$ 。
由於不預先要求 $`r>0`$ ，型別本身不保證半徑有效；各個定理會另外提供 $`r>0`$ 或其他所需條件。

`rmin a b` 定義為「若 $`a\le b`$ 則取 $`a`$ ，否則取 $`b`$ 」。
它是只依賴核心有序域的兩數最小值，不需要 Mathlib 的通用 `min` 抽象。

`rabs` 定義為
$`|x|=x`$ （若 $`x\ge0`$ ），否則 $`|x|=-x`$ 。
檔首註解說明基本鄰域刻意不用絕對值；到了乘法極限，三項誤差估計需要三角不等式與乘法相容性，因此才補上 `rabs`。

`Limit` 與 `Continuous` 的差別在於：

- `Limit f a L` 要求 $`x\ne a`$ ，只控制從函數極限中排除的點。
- `Continuous f a` 允許 $`x=a`$ ，並要求極限值就是 $`f(a)`$ 。

### 主要定理與證明想法

#### 極限的加、負與減

`limit_add` 對兩個函數各取 $`\varepsilon/2`$ ，再以 `rmin` 合併兩個 $`\delta`$ 。
`near_add` 證明兩個誤差不超過 $`\varepsilon/2`$ 的點，其和距 $`L+M`$ 不超過 $`\varepsilon`$ 。

`limit_neg` 把輸入的 $`\delta`$ 原樣保留，只把輸出區間反射到 $`-L`$ 。
`limit_sub` 再由加法與負號合成。

#### 極限唯一性

若同一函數在 $`a`$ 有兩個不同極限 $`L<M`$ ，則分別選取正半徑 $`\delta_1,\delta_2`$ 。
令
$`\delta=\min(\delta_1,\delta_2)`$ ，
並取共同見證點
$`x=a+\delta/2`$ 。
此點滿足 $`x\ne a`$ ，且位於 $`a`$ 的 $`\delta`$ 鄰域內，因此同時落入兩個極限所要求的鄰域。
但以 $`\varepsilon=(M-L)/2`$ 分隔兩個極限時，這會要求同一點同時位於兩個不相交的區域，形成矛盾。

#### 連續性的判準

`continuous_iff_limit` 證明
\[
f\text{ 在 }a\text{ 連續}\quad\Longleftrightarrow\quad
\lim_{x\to a}f(x)=f(a).
\]
其中：

- 從連續性到極限，只需忽略極限定義中的 $`x\ne a`$ 限制。
- 從極限到連續性時，額外處理 $`x=a`$ ；此時函數值正是 $`f(a)`$ ，由 `near_self` 保證它在目標鄰域內。

#### 乘法極限

`limit_mul` 是本檔最長的誤差估計。
令
$`K=|L|+|M|+1`$ ，
並取
$`\eta=\min\left(1,\frac{\varepsilon/2}{K}\right)`$ 。
要求 $`|f(x)-L|<\eta`$ 且 $`|g(x)-M|<\eta`$ 。

由 $`\eta\le1`$ 得 $`\eta^2\le\eta`$ ，再使用
\[
fg-LM=(f-L)(g-M)+L(g-M)+M(f-L)
\]
逐項估計：

- $`|(f-L)(g-M)|\le\eta^2\le\eta`$ ；
- $`|L(g-M)|\le|L|\eta`$ ；
- $`|M(f-L)|\le|M|\eta`$ 。

三項總和至多為
$`\eta(|L|+|M|+1)=\eta K\le\varepsilon/2`$ ，
因此嚴格小於所需的 $`\varepsilon`$ 。

#### 倒數與除法極限

`limit_inv` 假設極限值 $`M\ne0`$ ，令 $`m=|M|`$ 。
先取
$`\eta=\min\left(\frac m2,\frac{\varepsilon m^2}{2}\right)`$ ，
使 $`|g(x)-M|<\eta`$ 蘊含 $`|g(x)|>m/2`$ ，從而 $`g(x)\ne0`$ 。

接著使用
\[
g(x)^{-1}-M^{-1}
=(M-g(x))\bigl(g(x)^{-1}M^{-1}\bigr)
\]
以及
$`\left|\frac1{g(x)}\right|<\frac1{m/2}`$
估計倒數的誤差。

`limit_div` 把除法改寫成乘法與倒數，再套用 `limit_mul` 與 `limit_inv`。

### 數學 ↔ 程式對照表

| 數學概念／定理 | Lean 名稱 | 檔案 |
|---|---|---|
| 雙邊鄰域 $`a-r<x<a+r`$ | `EpsilonDelta.Near` | `calculus/EpsilonDelta.lee` |
| 兩個有理數的最小值 | `EpsilonDelta.rmin` | `calculus/EpsilonDelta.lee` |
| 最小值不大於左、右引數 | `EpsilonDelta.rmin_le_left`、`EpsilonDelta.rmin_le_right` | `calculus/EpsilonDelta.lee` |
| 正數的最小值仍為正 | `EpsilonDelta.rmin_pos` | `calculus/EpsilonDelta.lee` |
| 中心點位於自己的正半徑鄰域 | `EpsilonDelta.near_self` | `calculus/EpsilonDelta.lee` |
| 增大半徑會擴大鄰域 | `EpsilonDelta.near_mono_le` | `calculus/EpsilonDelta.lee` |
| 兩個半徑誤差的和 | `EpsilonDelta.near_add` | `calculus/EpsilonDelta.lee` |
| 鄰域的負號像 | `EpsilonDelta.near_neg` | `calculus/EpsilonDelta.lee` |
| 兩個不同極限的鄰域不能重疊 | `EpsilonDelta.near_near_false` | `calculus/EpsilonDelta.lee` |
| Weierstrass ε–δ 極限 | `EpsilonDelta.Limit` | `calculus/EpsilonDelta.lee` |
| 函數在點 $`a`$ 連續 | `EpsilonDelta.Continuous` | `calculus/EpsilonDelta.lee` |
| 常數函數的極限 | `EpsilonDelta.limit_const` | `calculus/EpsilonDelta.lee` |
| 恆等函數的極限 | `EpsilonDelta.limit_id` | `calculus/EpsilonDelta.lee` |
| 和函數的極限 | `EpsilonDelta.limit_add` | `calculus/EpsilonDelta.lee` |
| 負函數的極限 | `EpsilonDelta.limit_neg` | `calculus/EpsilonDelta.lee` |
| 差函數的極限 | `EpsilonDelta.limit_sub` | `calculus/EpsilonDelta.lee` |
| 函數極限唯一 | `EpsilonDelta.limit_unique` | `calculus/EpsilonDelta.lee` |
| 連續等價於極限值等於函數值 | `EpsilonDelta.continuous_iff_limit` | `calculus/EpsilonDelta.lee` |
| 常數函數連續 | `EpsilonDelta.continuous_const` | `calculus/EpsilonDelta.lee` |
| 恆等函數連續 | `EpsilonDelta.continuous_id` | `calculus/EpsilonDelta.lee` |
| 和函數連續 | `EpsilonDelta.continuous_add` | `calculus/EpsilonDelta.lee` |
| 負函數連續 | `EpsilonDelta.continuous_neg` | `calculus/EpsilonDelta.lee` |
| 差函數連續 | `EpsilonDelta.continuous_sub` | `calculus/EpsilonDelta.lee` |
| 有理數絕對值 | `EpsilonDelta.rabs` | `calculus/EpsilonDelta.lee` |
| 絕對值的非負性 | `EpsilonDelta.rabs_nonneg` | `calculus/EpsilonDelta.lee` |
| $`|x|<r\iff-r<x<r`$ | `EpsilonDelta.rabs_lt` | `calculus/EpsilonDelta.lee` |
| 絕對值三角不等式 | `EpsilonDelta.rabs_add` | `calculus/EpsilonDelta.lee` |
| 絕對值與乘法相容 | `EpsilonDelta.rabs_mul` | `calculus/EpsilonDelta.lee` |
| 鄰域等價於絕對值距離 | `EpsilonDelta.near_iff_rabs` | `calculus/EpsilonDelta.lee` |
| 乘積函數的極限 | `EpsilonDelta.limit_mul` | `calculus/EpsilonDelta.lee` |
| 常數倍函數的極限 | `EpsilonDelta.limit_const_mul` | `calculus/EpsilonDelta.lee` |
| 乘積函數連續 | `EpsilonDelta.continuous_mul` | `calculus/EpsilonDelta.lee` |
| 倒數函數的極限 | `EpsilonDelta.limit_inv` | `calculus/EpsilonDelta.lee` |
| 商函數的極限 | `EpsilonDelta.limit_div` | `calculus/EpsilonDelta.lee` |

### 設計取捨

- 以 `Near` 作為基本語言能讓基本極限定理只依賴雙邊不等式，符合檔首「避免絕對值」的設計。
- 乘法極限需要三角不等式與乘法相容性，因此後段仍需引入 `rabs`；這不是另建實數絕對值型別，而是在 `Rat` 上定義所需運算。
- `rmin` 只處理兩個正半徑，避免引入 Mathlib 的一般最小值抽象。
- 乘法極限使用常數 $`K=|L|+|M|+1`$ ，把乘積誤差拆成三項；證明較長，但每一步都直接對應標準 $`\varepsilon`$ – $`\delta`$ 估計。
- 倒數與除法極限必須要求極限值非零；這是有理域中倒數存在的必要限制。
- `Continuous` 包含 $`x=a`$ ，而 `Limit` 排除 $`x=a`$ ；`continuous_iff_limit` 明確處理這個差異。

## 跨檔對照與橋接

原始碼中沒有獨立的 `Bridge` 檔；兩種定義的接線直接放在 `Cauchy.lee` 與 `EpsilonDelta.lee`。

| 對照項目 | Lean 名稱 | 檔案 |
|---|---|---|
| `Cauchy.lee` 中的直接 ε–δ 定義 | `CauchyCalculus.EpsDeltaLimit` | `calculus/Cauchy.lee` |
| `EpsilonDelta.lee` 中的直接極限定義 | `EpsilonDelta.Limit` | `calculus/EpsilonDelta.lee` |
| 兩個直接極限定義等價 | `EpsilonDelta.limit_iff_epsDeltaLimit` | `calculus/EpsilonDelta.lee` |
| Heine 序列式極限 | `CauchyCalculus.SeqLimit` | `calculus/Cauchy.lee` |
| 直接極限與 Heine 極限等價 | `CauchyCalculus.seqLimit_iff_epsDelta` | `calculus/Cauchy.lee` |
| `EpsilonDelta` 極限與 Heine 極限等價 | `EpsilonDelta.limit_iff_seqLimit` | `calculus/EpsilonDelta.lee` |

`limit_iff_epsDeltaLimit` 的證明是 `Iff.rfl`，表示 `Limit` 與 `EpsDeltaLimit` 不只是命題相容，而是定義相同。
`limit_iff_seqLimit` 則利用 `Cauchy.lee` 已證明的 `seqLimit_iff_epsDelta`。

依賴方向是單向的：

1. `calculus/EpsilonDelta.lee` 匯入 `calculus.Cauchy`。
2. `Cauchy.lee` 提供有理數的 `div_two_pos`、`div_two_add_div_two`、`add_sub_add`、`add_add_add`、`sub_half_eq_add_half` 等共用引理。
3. `EpsilonDelta.lee` 复用這些引理完成自己的鄰域誤差估計。
4. 最後由 `limit_iff_epsDeltaLimit` 與 `limit_iff_seqLimit` 把兩條進路接回同一個函數極限概念。

## 已知限制與目前範圍

- 兩個體系都只處理 `Rat` 上的數列與 `Rat → Rat` 函數，沒有處理無理數、實數或實數的完備性。
- `Cauchy.lee` 證明「收斂 $`\Rightarrow`$ 柯西」，但沒有提供「柯西 $`\Rightarrow`$ 收斂」；在 `Rat` 上也不能把後者當成實數完備性的替代物。
- `HasDerivAt` 只涵蓋有序增量序列的差商極限；目前沒有在此檔證明乘積、商、鏈式等導數法則。
- `EpsilonDelta.lee` 專注於極限、連續、乘除法；導數的內容集中於 `Cauchy.lee`。
- `limit_inv` 與 `limit_div` 要求極限值不為零，沒有處理在零附近發散或未定義倒數的情形。
- Heine 與 ε–δ 極限的反向證明依賴古典選擇；原始碼註解已明確標出此依賴。
- `Near`、極限與連續性都採嚴格不等式；等號情形不是這些定義的一部分。
- 本原始碼沒有獨立的橋接檔案；跨檔等價性分別由 `seqLimit_iff_epsDelta`、`limit_iff_epsDeltaLimit` 和 `limit_iff_seqLimit` 承擔。

## 移植到 Lee 的差異

本目錄從 minimath 的 `calculus/*.lean` 移植而來，定理與證明結構不變。改動處如下：

- **謂詞定義改為 `abbrev`。** `Converges`、`IsCauchy`、`SeqLimit`、`EpsDeltaLimit`、`Near`、`Limit`、`Continuous` 等在 Lean 是 `def`，證明中隨處展開。Lee 的 `def` 預設不展開，而這些只是命題的縮寫，所以改為 `abbrev`。
- **`grind`。** v1.5 起 Lee 有 `grind [定義]`（展開定義、拆 `if` 與 `∧`/`↔`，再用 `linarith`、`omega`、`ring`、`cc`、`nlinarith` 等收尾；是固定的搜尋，不是 Lean 的 e-matching）：`rabs_nonneg`、`rabs_lt`、`rabs_add`、`rabs_mul`、`rabs_pos`、`near_iff_rabs` 直接寫 `grind`。`rabs_mul` 的各個符號情形靠 `nlinarith`（事實兩兩相乘），`rabs_pos` 靠 `linarith` 把 `x ≠ 0` 拆成 `x < 0` 或 `0 < x`。
- **`field_simp`。** 含 `⁻¹` 的恆等式（`(g x)⁻¹ - M⁻¹ = (M - g x) * ((g x)⁻¹ * M⁻¹)`）寫成 `field_simp; ring`，和 Lean 一樣：`field_simp` 用假設中的 `a ≠ 0` 消去 `a * a⁻¹`，剩下交換環上的恆等式給 `ring`。
- **`ac_rfl`。** v1.3 時 Lee 沒有 `ac_rfl`，三處加法結合／交換律的等式用 `Rat.add_assoc`、`Rat.add_comm` 逐步改寫；v1.5 起直接寫 `ac_rfl`。
- **`simp [rabs]` 換成 `if_pos`／`if_neg`。** 改寫 `rabs` 的條件分支時直接指名分支。
- **`next h => …` 換成 `by_cases`。** v1.3 時 Lee 的 `split` 產生的假設不能用 `next` 命名；v1.5 起可以。
- **`Std.lt_of_le_of_lt` 等換成 `Rat.` 版本。** Lee 的 `Std.Rat` 把有理數的序關係引理放在 `Rat` 名稱空間。

### 移植中補上的 Lee 功能

- `Std.Rat`：有理數的有序體引理（`le_trans`、`mul_pos`、`inv_pos`、`mul_inv_cancel`、`inv_neg`、`mul_inv` 等），以及 `CommRing Rat` 實例。
- `Std.CommRing`：交換環類別，`ring` 對任何 `CommRing` 實例都能用（不只 `Nat`、`Int`）。
- `linarith`：`Rat` 上的線性算術（Fourier–Motzkin），會拆開 `∧`、看穿 `let`，並知道 `t / k * k = t`（`k` 為正整數字面值）。
- 戰術 `funext x`、`let x := v`、`have ⟨a, b⟩ := e`；`@f _` 在實例參數的位置由實例搜尋填入；`Iff.symm`、`Iff.trans`、`if_true`、`if_false`。

### 尚未支援（工具缺口）

- `grind`、`ac_rfl`、`field_simp`：以上述手寫證明代替。
- `linarith` 只用於 `Rat`；不使用 `≠` 假設，也不處理非線性項（乘積被當成原子）。

## 檢查

在 Lee 的根目錄執行：

```sh
lee check examples/math/calculus/Cauchy.lee
lee check examples/math/calculus/EpsilonDelta.lee
lee report examples/math/calculus/EpsilonDelta.lee
```

`lee report` 列出的公理只有 `propext` 與 `Classical.choice`（Heine 與 ε–δ 等價的反向需要選擇）。核心檢查器 `lee-check --allow-axioms propext,Classical.choice` 接受兩個檔案匯出的全部宣告。
