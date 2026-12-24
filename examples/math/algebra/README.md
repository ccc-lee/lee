# `algebra/`：群、除法群與環

本目錄是 minimath（`/Users/Shared/ccc/project/muse/lean/minimath`，Lean 4）的 `algebra/` 移植到 Lee 的版本：以等式公理刻畫基本代數結構，只用 Lee 的核心庫與 `Std.Int`。內容分為兩條互相對照的主線：

- `Group.lee` 採用傳統的**乘法群**觀點：把乘法、么元與逆元列為基本資料，並直接列出結合律、么元律與逆元律。
- `DivisionGroup.lee` 採用只含一個二元運算 `div` 的**除法群**觀點：以三條公理代替傳統群公理，再從 `div` 推導么元、逆元與乘法。

兩套體系並非重複表述同一份程式碼，而是從不同角度呈現「群」。前者直接暴露群公理，後者則展示如何用單一形式的除法運算重新編碼整個群理論，並在兩者之間建立互逆轉換。`Group.lee` 另外收錄一個補充體系 `Ring`，用於刻畫帶單位元的環。

## 檔案導覽

- `Group.lee`
  - `GroupAlgebra.Group`：傳統乘法群。
  - `GroupAlgebra.Ring`：加法交換群、乘法么半群及分配律所構成的環。
- `DivisionGroup.lee`
  - 匯入 `Group.lee`。
  - `DivisionGroup.DivGroup`：只以 `div` 為原始操作的群。
  - 提供 `toGroup`、`ofGroup`，並證明每個群都滿足 Higman–Neumann 單一公理（反方向未形式化）。

## 體系一：傳統乘法群

### 數學背景與公理

群的抽象公理化始於 Cayley（1854），在 19 世紀末由 Dyck、Weber 等人整理成今日的形式。原始碼以么元、乘法、逆元與四條公理定義群；就數學內容而言，這是標準的群公理化：載體上的每個元素都有唯一的逆元，而乘法具有么半群結構。

`GroupAlgebra.Group` 的資料包括：

- 載體 `Carrier : Type`。
- 二元運算 `mul : Carrier → Carrier → Carrier`。
- 么元 `one : Carrier`。
- 逆元 `inv : Carrier → Carrier`。

各欄位分別表示以下數學等式，其中等式對所有相關元素成立：

1. **結合律**：`mul_assoc` 表示
   \[
   (ab)c=a(bc).
   \]

2. **左么元律**：`one_mul` 表示
   \[
   1a=a.
   \]

3. **右么元律**：`mul_one` 表示
   \[
   a1=a.
   \]

4. **左逆元律**：`inv_mul` 表示
   \[
   a^{-1}a=1.
   \]

5. **右逆元律**：`mul_inv` 表示
   \[
   aa^{-1}=1.
   \]

原始碼把逆元唯一性、雙重逆元、左右消去律及反序公式都視為可推出的定理，而不是額外公理。

### 主要定理與證明想法

- **么元唯一性**：若某元素 $`e`$ 滿足 $`ea=a`$ 對所有 $`a`$ 成立，則令 $`a=1`$ ，再使用右么元律，可得 $`e1=1`$ ，因此 $`e=1`$ 。
- **逆元唯一性**：若 $`ab=1`$ ，則由 $`a^{-1}a=1`$ 和結合律，
  \[
  b=1b=(a^{-1}a)b=a^{-1}(ab)=a^{-1}1=a^{-1}.
  \]
- **雙重逆元**：把 $`a^{-1}a=1`$ 套用逆元唯一性，即得 $`(a^{-1})^{-1}=a`$ 。
- **消去律**：從 $`ab=ac`$ 出發，左乘 $`a^{-1}`$ ；從 $`ba=ca`$ 出發，右乘 $`a^{-1}`$ ，即可消去共同的因子。
- **反序公式**：先證明
  \[
  ab\,b^{-1}a^{-1}=1,
  \]
  再以逆元唯一性得出
  \[
  (ab)^{-1}=b^{-1}a^{-1}.
  \]

### 數學 ↔ 程式對照表

| 數學概念/定理 | Lee 名稱 | 檔案 |
|---|---|---|
| 群結構 | `GroupAlgebra.Group` | `Group.lee` |
| 載體 | `GroupAlgebra.Group.Carrier` | `Group.lee` |
| 乘法 | `GroupAlgebra.Group.mul` | `Group.lee` |
| 么元 | `GroupAlgebra.Group.one` | `Group.lee` |
| 逆元 | `GroupAlgebra.Group.inv` | `Group.lee` |
| 結合律 | `GroupAlgebra.Group.mul_assoc` | `Group.lee` |
| 左么元律 | `GroupAlgebra.Group.one_mul` | `Group.lee` |
| 右么元律 | `GroupAlgebra.Group.mul_one` | `Group.lee` |
| 左逆元律 | `GroupAlgebra.Group.inv_mul` | `Group.lee` |
| 右逆元律 | `GroupAlgebra.Group.mul_inv` | `Group.lee` |
| 么元唯一性 | `GroupAlgebra.one_unique` | `Group.lee` |
| 逆元唯一性 | `GroupAlgebra.inv_unique` | `Group.lee` |
| 雙重逆元 | `GroupAlgebra.inv_inv` | `Group.lee` |
| 左消去律 | `GroupAlgebra.left_cancel` | `Group.lee` |
| 右消去律 | `GroupAlgebra.right_cancel` | `Group.lee` |
| 反序公式 | `GroupAlgebra.mul_inv_rev` | `Group.lee` |

### 設計取捨

- 群被直接定義為含有運算與公理的 `structure`，而非依賴外部類別階層，因此每條等式都能在結構欄位中清楚看見。
- 逆元唯一性與消去律不列為公理，避免把可由既有等式推出的內容重複假設。
- `one_unique` 只要求左么元性質，是因為結構本身已有右么元律；兩者結合便足以確定同一個么元。
- 結構只描述群本身，尚未引入同態、子群、商群或自由群等概念。

## 體系二：只以除法為原始操作的群

### 數學背景與公理

`DivisionGroup.lee` 把除法解讀為

\[
a/b=a\cdot b^{-1},
\]

但公理化時不先假定乘法、么元或逆元存在。原始碼明確將最後的恆等式歸於 **Higman–Neumann（1952）單一公理**。

`DivisionGroup.DivGroup` 的原始資料只有載體與二元運算

\[
\operatorname{div}:G\times G\to G.
\]

其餘內容由三條等式公理給出：

1. **D1：所有自除結果相同**  
   `div_self_eq` 表示
   \[
   x/x=y/y.
   \]
   因此可以將共同值記為么元 $`1`$ 。

2. **D2：么元可從右側消去**  
   `div_e` 表示
   \[
   x/(x/x)=x.
   \]
   配合 D1，這就是 $`x/1=x`$ 。

3. **D3：共同右除數可消去**  
   `div_div_div` 表示
   \[
   (x/z)/(y/z)=x/y.
   \]

由 D1–D3，原始碼定義

\[
1:=a/a,\qquad y^{-1}:=1/y,\qquad x\cdot y:=x/y^{-1}.
\]

如此便可重建傳統群的么元、逆元、乘法與全部群公理。

### 主要定理與證明想法

- **么元與右除法**：由 D1 得到 $`x/x=1`$ ，再由 D2 得到 $`x/1=x`$ 。
- **反序除法**：將 D3 用於 $`x=b,y=a,z=b`$ ，可得
  \[
  1/(a/b)=b/a.
  \]
- **雙重逆元**：因為 $`y^{-1}=1/y`$ ，而 $`1/(a/b)=b/a`$ ，所以
  \[
  (y^{-1})^{-1}=1/(1/y)=y.
  \]
- **關鍵除法恆等式**：`div_div_eq` 證明
  \[
  x/(b/y)=(x/y^{-1})/b.
  \]
  證明中先由 D3 消去共同的右因數，再把 $`1/y`$ 展開成逆元。
- **乘法結合律**：`mul_assoc` 以傳統群乘法展開目標，然後利用反序公式與 `div_div_eq` 重新排列括號；這是從除法公理重建傳統群公理的核心步驟。
- **轉換為傳統群**：`toGroup` 把推導出的乘法、么元與逆元組裝成 `GroupAlgebra.Group`。
- **由傳統群建立除法群**：`ofGroup` 定義
  \[
  a/b:=a\cdot b^{-1},
  \]
  並直接驗證 D1–D3。
- **互逆性**：`ofGroup_toGroup_div` 證明先群、後除法群不會改變 `div`；另外三個定理分別證明反方向轉換保留乘法、么元與逆元。
- **Higman–Neumann 恆等式**：先由
  \[
  (x/x)/y=y^{-1},\qquad (x/x)/x=x^{-1},
  \]
  再以 D3 消去共同的 $`z`$ ，把內層商化為 $`y^{-1}/x^{-1}`$ 。最後使用 `div_div_eq` 與雙重逆元得到目標 $`y`$ 。
- **整數減法模型**：`intDivGroup` 取
  \[
  a/b:=a-b.
  \]
  此時 D1 是 $`x-x=0`$ ，D2 是 $`x-(x-x)=x`$ ，D3 是 $`(x-z)-(y-z)=x-y`$ ；由推導出的乘法即為整數加法。

### 數學 ↔ 程式對照表

| 數學概念/定理 | Lee 名稱 | 檔案 |
|---|---|---|
| 除法群結構 | `DivisionGroup.DivGroup` | `DivisionGroup.lee` |
| 載體 | `DivisionGroup.DivGroup.Carrier` | `DivisionGroup.lee` |
| 原始除法運算 | `DivisionGroup.DivGroup.div` | `DivisionGroup.lee` |
| D1：自除結果相同 | `DivisionGroup.DivGroup.div_self_eq` | `DivisionGroup.lee` |
| D2：右除么元 | `DivisionGroup.DivGroup.div_e` | `DivisionGroup.lee` |
| D3：消去共同右因數 | `DivisionGroup.DivGroup.div_div_div` | `DivisionGroup.lee` |
| 推導出的么元 | `DivisionGroup.one` | `DivisionGroup.lee` |
| 推導出的逆元 | `DivisionGroup.inv` | `DivisionGroup.lee` |
| 推導出的乘法 | `DivisionGroup.mul` | `DivisionGroup.lee` |
| $`x/x=1`$ | `DivisionGroup.div_self` | `DivisionGroup.lee` |
| $`x/1=x`$ | `DivisionGroup.div_one` | `DivisionGroup.lee` |
| $`1/(a/b)=b/a`$ | `DivisionGroup.one_div_div` | `DivisionGroup.lee` |
| 雙重逆元 | `DivisionGroup.inv_inv` | `DivisionGroup.lee` |
| $`x/y=x\cdot y^{-1}`$ | `DivisionGroup.div_eq_mul_inv` | `DivisionGroup.lee` |
| 除法重排恆等式 | `DivisionGroup.div_div_eq` | `DivisionGroup.lee` |
| 推導出的乘法結合律 | `DivisionGroup.mul_assoc` | `DivisionGroup.lee` |
| 推導出的左么元律 | `DivisionGroup.one_mul` | `DivisionGroup.lee` |
| 么元的逆元 | `DivisionGroup.inv_one` | `DivisionGroup.lee` |
| 推導出的右么元律 | `DivisionGroup.mul_one` | `DivisionGroup.lee` |
| 推導出的左逆元律 | `DivisionGroup.inv_mul` | `DivisionGroup.lee` |
| 推導出的右逆元律 | `DivisionGroup.mul_inv` | `DivisionGroup.lee` |
| 除法群轉為傳統群 | `DivisionGroup.toGroup` | `DivisionGroup.lee` |
| 群中么元的逆元 | `DivisionGroup.group_inv_one` | `DivisionGroup.lee` |
| 傳統群轉為除法群 | `DivisionGroup.ofGroup` | `DivisionGroup.lee` |
| 轉換保留除法 | `DivisionGroup.ofGroup_toGroup_div` | `DivisionGroup.lee` |
| 轉換保留乘法 | `DivisionGroup.toGroup_ofGroup_mul` | `DivisionGroup.lee` |
| 轉換保留么元 | `DivisionGroup.toGroup_ofGroup_one` | `DivisionGroup.lee` |
| 轉換保留逆元 | `DivisionGroup.toGroup_ofGroup_inv` | `DivisionGroup.lee` |
| Higman–Neumann 恆等式 | `DivisionGroup.higman_neumann` | `DivisionGroup.lee` |
| 群中的 Higman–Neumann 恆等式 | `DivisionGroup.group_higman_neumann` | `DivisionGroup.lee` |
| 整數減法模型 | `DivisionGroup.intDivGroup` | `DivisionGroup.lee` |

### 設計取捨

- 原始介面只有 `div`，使 D1–D3 成為唯一需要檢查的公理；么元、逆元和乘法均由定義產生。
- D3 直接編碼共同右除數的消去性，這是傳統群公理在除法語言中的強烈對應。
- `one` 的定義需要從載體選出一個元素，因此推導區段要求 `Inhabited G.Carrier`，並以 `default` 作為 $`a/a`$ 中的 $`a`$ 。
- `div` 本身沒有被假定具有結合律；需要的是 D1–D3 所帶來的不同結構。
- `ofGroup` 與 `toGroup` 保留具體運算值，而不是只主張兩種結構在型別層面上「相同」。
- 整數減法提供容易核對的具體模型：推導出的么元是 $`0`$ ，逆元是 $`-a`$ ，乘法是加法。

## 兩套群體系的對照

| 數學問題 | 傳統群 | 除法群 |
|---|---|---|
| 基本運算 | $`a\cdot b`$ | $`a/b`$ |
| 么元 | `GroupAlgebra.Group.one` | `DivisionGroup.one` |
| 逆元 | `GroupAlgebra.Group.inv` | `DivisionGroup.inv` |
| 群公理 | 結合律、么元律、雙側逆元律 | D1、D2、D3 |
| 從本体系取得另一体系 | `DivisionGroup.ofGroup` | `DivisionGroup.toGroup` |
| 轉換後保留的資料 | 乘法、么元、逆元 | `div` |

這種對照顯示，兩套公理化在本目錄中可互相重建。它也讓 Higman–Neumann 恆等式可以直接用 D1–D3 表述，而不先引入傳統群的乘法符號。

## 補充體系：環

### 數學背景與公理

環的公理化由 Fraenkel（1914）與 Noether（1920 年代）奠定。原始碼把 `Ring` 註解為「加法交換群、乘法么半群與分配律」；數學上採用的是帶乘法單位元的標準環公理化。

`GroupAlgebra.Ring` 的資料包括加法、乘法、零元、乘法單位元與加法負元，並要求：

- 加法結合律、交換律及零元律。
- 加法逆元律。
- 乘法結合律。
- 乘法單位元的左右律。
- 左右分配律。

程式碼只把 `zero_add` 與 `add_neg` 分別列為基本等式；`a+0=a` 與 `(-a)+a=0` 可由交換律推出，因此沒有重複列為公理。

### 主要定理與證明想法

- `neg_add` 以加法交換律把 `(-a)+a=0` 改寫成 `a+(-a)=0`。
- `add_left_cancel` 在等式兩側加上 $`(-a)`$ ，再利用結合律把括號移到適當位置。
- `neg_unique` 證明若 $`a+b=0`$ ，則 $`b=-a`$ 。
- `neg_neg` 由負元唯一性推出。
- `mul_zero` 使用分配律得到 $`a0=a(0+0)=a0+0`$ ，再以加法消去律推出 $`a0=0`$ 。
- `zero_mul` 對右分配律作完全類似的推導。
- `mul_neg`、`neg_mul` 說明負號可移過乘法。
- `neg_mul_neg` 結合兩種負號公式與雙重負元，得出
  \[
  (-a)(-b)=ab.
  \]

### 數學 ↔ 程式對照表

| 數學概念/定理 | Lee 名稱 | 檔案 |
|---|---|---|
| 環結構 | `GroupAlgebra.Ring` | `Group.lee` |
| 載體 | `GroupAlgebra.Ring.Carrier` | `Group.lee` |
| 加法 | `GroupAlgebra.Ring.add` | `Group.lee` |
| 乘法 | `GroupAlgebra.Ring.mul` | `Group.lee` |
| 加法零元 | `GroupAlgebra.Ring.zero` | `Group.lee` |
| 乘法單位元 | `GroupAlgebra.Ring.one` | `Group.lee` |
| 加法負元 | `GroupAlgebra.Ring.neg` | `Group.lee` |
| 加法結合律 | `GroupAlgebra.Ring.add_assoc` | `Group.lee` |
| 加法交換律 | `GroupAlgebra.Ring.add_comm` | `Group.lee` |
| 零元律 | `GroupAlgebra.Ring.zero_add` | `Group.lee` |
| 加法逆元律 | `GroupAlgebra.Ring.add_neg` | `Group.lee` |
| 乘法結合律 | `GroupAlgebra.Ring.mul_assoc` | `Group.lee` |
| 左單位元律 | `GroupAlgebra.Ring.one_mul` | `Group.lee` |
| 右單位元律 | `GroupAlgebra.Ring.mul_one` | `Group.lee` |
| 左分配律 | `GroupAlgebra.Ring.left_distrib` | `Group.lee` |
| 右分配律 | `GroupAlgebra.Ring.right_distrib` | `Group.lee` |
| 反向加法零元 | `GroupAlgebra.neg_add` | `Group.lee` |
| 加法消去律 | `GroupAlgebra.add_left_cancel` | `Group.lee` |
| 負元唯一性 | `GroupAlgebra.neg_unique` | `Group.lee` |
| 雙重負元 | `GroupAlgebra.neg_neg` | `Group.lee` |
| 乘法吸收零元 | `GroupAlgebra.mul_zero` | `Group.lee` |
| 零元吸收乘法 | `GroupAlgebra.zero_mul` | `Group.lee` |
| 乘法分配負號 | `GroupAlgebra.mul_neg` | `Group.lee` |
| 乘法分配負號 | `GroupAlgebra.neg_mul` | `Group.lee` |
| 雙負號乘積 | `GroupAlgebra.neg_mul_neg` | `Group.lee` |

### 設計取捨

- `mul_zero`、`zero_mul`、雙重負元及負號與乘法的公式都留作定理，以便展示它們如何由分配律、交換律與消去律推出。
- 結構沒有要求 $`0\ne1`$ ，因此也涵蓋零環。
- 結構沒有要求乘法交換，因此涵蓋一般環而非僅交換環。
- `Ring` 是 `Group.lee` 中的獨立補充結構；原始碼尚未把它接到群、除法群或同態理論上。

## 已知限制

原始碼註解沒有以 `TODO` 或其他方式標示未完成部分。就目前實作可確認的邊界如下：

- Higman–Neumann 區段證明的是「每個除法群、因而每個群，都滿足該單一公理」；目前沒有證明其逆向蘊含，即尚未證明只採用此等式便足以重建 D1–D3 或傳統群。
- `DivGroup` 本身不包含非空性資料；推導么元與傳統群時必須另外提供 `Inhabited` 實例。
- 兩種群體系尚未加入同態、嵌入、子群、商群或自由群等結構。
- `Ring` 尚未提供整數、多項式等具體模型，也尚未與 `Group` 或 `DivGroup` 建立轉換。
- 目前的具體除法模型只有整數減法 `intDivGroup`。

## 移植到 Lee 的差異

證明幾乎逐行照搬 minimath；改動的地方都來自 Lee 與 Lean 的設計差異：

- **定義預設不展開。** Lean 的 `def` 在定義等同的檢查中會展開；Lee 的 `def` 只在定理寫了 `unfolding f`（或用 `unfold f`、`simp [f]`）時展開，`abbrev` 與 `@[reducible]` 則處處展開。所以 `one`、`inv`、`mul` 仍是 `def`，用到它們定義的定理加上 `unfolding one inv mul`；只是包裝結構的 `toGroup`、`ofGroup`、`intDivGroup` 標成 `@[reducible]`。
- **整數。** `Int` 在 `Std.Int`，要 `import`；Lee 的 `simp` 與 `omega` 還不處理 `Int`，所以 `intDivGroup` 的三條公理改用 `Std.Int` 的引理（`Int.sub_self'`、`Int.sub_zero'`、`Int.sub_sub_sub_cancel'`）證明。
- **匯入。** `import algebra.Group` 改成同目錄的 `import Group`。

移植中補上的 Lee 功能：`open X (a b)`、`rwa`、`def … where`、`haveI`；`rw` 會用實例搜尋補上規則中的實例參數；結構欄位的值是 λ 時，後面欄位的型別會做 β 化簡；`rw` 先只展開 `abbrev` 找比對，找不到才展開 `unfolding` 列出的定義。

## 檢查

在 Lee 的根目錄執行：

```sh
lee check examples/math/algebra/DivisionGroup.lee
```

獨立檢查器：`lee dump --core --all` 輸出整個環境，再交給 `lee-check`。
