# measure：兩種測度論公理化進路

本目錄是 minimath（Lean 4）的 `measure/` 移植到 Lee 的版本。本領域以兩套不同的公理化體系呈現測度論。`SigmaAlgebra.lee` 採取**集合優先**的進路：先定義哪些集合可測，再以測度賦予它們大小；`Daniell.lee` 採取**積分優先**的進路：先抽象可積函數族與其上的正線性泛函，再由指示函數導出測度。`Bridge.lee` 則連接兩者：一方面把 Daniell 積分轉成可數可加測度，另一方面從測度建立有限表示的簡單函數積分。這種對照能顯示同一套測度論概念可以由不同對象出發，同時也清楚標出目前實作真正建立的對應範圍。

| 面向 | 集合優先 | 積分優先 |
|---|---|---|
| 基本對象 | 可測集合 | 可積函數族 `L` |
| 測度如何出現 | 直接由測度公理給定 | 定義為指示函數的積分 |
| 核心無窮性 | 可數聯集與部分和的極限 | 逐點收斂與 Daniell 條件 |
| 主要優點 | 集合運算與測度公式直接 | 能先處理函數的向量格結構 |
| 原始碼 | `measure/SigmaAlgebra.lee` | `measure/Daniell.lee` |

## 體系一：σ-代數與可數可加測度

### 數學背景與公理

Lebesgue 在 1902 年建立以可測集合、測度及可測函數積分為核心的現代測度論骨架；Kolmogorov 在 1933 年則把概率論建立在 σ-代數與可數可加測度的公理之上。本節把這種「先選集合，再量集合」的觀點直接編碼為 Lean 結構。

集合以 `Set α := α → Prop` 表示。若 `S : SigmaAlg α`，則 `S.Meas A` 表示集合 `A` 可測。σ-代數公理是：

1. **空集可測**： $`\varnothing\in S`$ 。
2. **對補集封閉**：若 $`A\in S`$ ，則 $`A^c\in S`$ 。
3. **對可數聯集封閉**：若 $`A_n\in S`$ 對所有 $`n`$ 成立，則 $`\bigcup_n A_n\in S`$ 。

`Measure S` 再賦予每個可測集合一個有理數測度 $`\mu(A)`$ ：

1. **非負性**： $`\mu(A)\ge 0`$ 。
2. **空集為零**： $`\mu(\varnothing)=0`$ 。
3. **可數可加性**：若 $`(A_n)`$ 兩兩不相交且皆可測，則

$$
\lim_{N\to\infty}\sum_{n<N}\mu(A_n)=\mu\!\left(\bigcup_n A_n\right).
$$

Lee 與 Lean 核心一樣沒有實數，因此原始碼使用 `Rat`，並只處理有限測度；可數和的極限沿用 `calculus/Cauchy.lee` 中的 `Converges`。

### 主要定理與證明想法

- **σ-代數的封閉性**：有限並集由把序列後面補上無窮多個空集來表示。交集則透過 De Morgan 律

$$
A\cap B=(A^c\cup B^c)^c
$$

化成補集與聯集。
- **有限可加性**：把兩個不相交集合嵌入 `seq2 A B`，再由可數可加性推出

$$
\mu(A\cup B)=\mu(A)+\mu(B).
$$

證明中將部分和與由 `psum_two` 給出的最終值比較，再利用極限的唯一性。
- **差集、補集與單調性**：若 $`A\subseteq B`$ ，先分解

$$
B=A\cup(B\setminus A),
$$

再由可加性得到 $`\mu(B\setminus A)=\mu(B)-\mu(A)`$ 。非負性隨即推出 $`\mu(A)\le\mu(B)`$ 。
- **容斥原理**：同時使用

$$
A\cup B=A\cup(B\setminus A),\qquad
  B=(A\cap B)\cup(B\setminus A),
$$

得到 $`\mu(A\cup B)+\mu(A\cap B)=\mu(A)+\mu(B)`$ 。
- **下方連續性**：對遞增序列 $`A_n`$ ，建立互不相交的「差分層」

$$
D_0=A_0,\qquad D_{n+1}=A_{n+1}\setminus A_n.
$$

對 $`D_n`$ 使用可數可加性，再以差集公式整理部分和，即得

$$
\mu(A_n)\longrightarrow\mu\!\left(\bigcup_n A_n\right).
$$

- **上方連續性**：對遞減序列考慮補集，利用

$$
\mu(A^c)=\mu(\Omega)-\mu(A)
$$

轉回下方連續性。這一步使用總集測度為有限值，故此定理只適用於有限測度。
- **模型測度**：`dirac x` 給包含 $`x`$ 的集合測度 1，其餘集合測度 0；`zeroMeasure` 把每個集合的測度都定為 0。

### 數學 ↔ 程式對照表

| 數學概念／定理 | Lean 名稱 | 檔案 |
|---|---|---|
| 集合 `α → Prop` | `SigmaAlgebra.Set` | `measure/SigmaAlgebra.lee` |
| 空集、全集、補集 | `SigmaAlgebra.empty`、`SigmaAlgebra.univ`、`SigmaAlgebra.compl` | `measure/SigmaAlgebra.lee` |
| 聯集、交集、差集 | `SigmaAlgebra.union`、`SigmaAlgebra.inter`、`SigmaAlgebra.diff` | `measure/SigmaAlgebra.lee` |
| 可數聯集與可數交集 | `SigmaAlgebra.iUnion`、`SigmaAlgebra.iInter` | `measure/SigmaAlgebra.lee` |
| 子集與不相交 | `SigmaAlgebra.Subset`、`SigmaAlgebra.Disjoint`、`SigmaAlgebra.PairwiseDisjoint` | `measure/SigmaAlgebra.lee` |
| σ-代數結構 | `SigmaAlgebra.SigmaAlg` | `measure/SigmaAlgebra.lee` |
| 「集合可測」欄位 | `SigmaAlgebra.SigmaAlg.Meas` | `measure/SigmaAlgebra.lee` |
| 空集可測 | `SigmaAlgebra.SigmaAlg.meas_empty` | `measure/SigmaAlgebra.lee` |
| 對補集封閉 | `SigmaAlgebra.SigmaAlg.meas_compl` | `measure/SigmaAlgebra.lee` |
| 對可數聯集封閉 | `SigmaAlgebra.SigmaAlg.meas_iUnion` | `measure/SigmaAlgebra.lee` |
| 全集可測 | `SigmaAlgebra.SigmaAlg.meas_univ` | `measure/SigmaAlgebra.lee` |
| 有限並集可測 | `SigmaAlgebra.SigmaAlg.meas_union` | `measure/SigmaAlgebra.lee` |
| 交集、差集可測 | `SigmaAlgebra.SigmaAlg.meas_inter`、`SigmaAlgebra.SigmaAlg.meas_diff` | `measure/SigmaAlgebra.lee` |
| 可數交集可測 | `SigmaAlgebra.SigmaAlg.meas_iInter` | `measure/SigmaAlgebra.lee` |
| 冪集模型 | `SigmaAlgebra.powerset` | `measure/SigmaAlgebra.lee` |
| 部分和 | `SigmaAlgebra.psum` | `measure/SigmaAlgebra.lee` |
| 測度結構 | `SigmaAlgebra.Measure` | `measure/SigmaAlgebra.lee` |
| 測度函數欄位 | `SigmaAlgebra.Measure.μ` | `measure/SigmaAlgebra.lee` |
| 非負性與空集為零 | `SigmaAlgebra.Measure.nonneg`、`SigmaAlgebra.Measure.empty_zero` | `measure/SigmaAlgebra.lee` |
| 可數可加性公理 | `SigmaAlgebra.Measure.countably_additive` | `measure/SigmaAlgebra.lee` |
| 有限可加性 | `SigmaAlgebra.Measure.additive` | `measure/SigmaAlgebra.lee` |
| 差集公式 | `SigmaAlgebra.Measure.measure_diff` | `measure/SigmaAlgebra.lee` |
| 測度單調性 | `SigmaAlgebra.Measure.mono` | `measure/SigmaAlgebra.lee` |
| 補集公式 | `SigmaAlgebra.Measure.measure_compl` | `measure/SigmaAlgebra.lee` |
| 測度不超過全集測度 | `SigmaAlgebra.Measure.le_univ` | `measure/SigmaAlgebra.lee` |
| 容斥原理 | `SigmaAlgebra.Measure.inclusion_exclusion` | `measure/SigmaAlgebra.lee` |
| 次可加性 | `SigmaAlgebra.Measure.subadditive` | `measure/SigmaAlgebra.lee` |
| 下方連續性 | `SigmaAlgebra.Measure.continuous_from_below` | `measure/SigmaAlgebra.lee` |
| 上方連續性 | `SigmaAlgebra.Measure.continuous_from_above` | `measure/SigmaAlgebra.lee` |
| Dirac 測度與零測度 | `SigmaAlgebra.dirac`、`SigmaAlgebra.zeroMeasure` | `measure/SigmaAlgebra.lee` |

### 設計取捨

- `Set` 直接採用 `α → Prop`，集合相等則以逐點命題等價及 `propext` 處理，避免引入依賴 Mathlib 的集合型別。
- 可數性一律索引於 `Nat`；這足以表達可數族，並讓部分和直接成為自然數遞迴函數。
- 測度值使用 `Rat`，換取 Lean 核心可編譯性，但代價是無法表示無窮測度或以實數完成極限。
- `psum` 表示的是有限部分和，而「無窮和」由其收斂極限表達；因此可數可加性需要同時指定可測性、不相交性與收斂目標。
- 冪集模型把所有集合都視為可測，使基本定理容易實作，也提供檢查公理一致性的簡單例子。

## 體系二：Daniell 積分

### 數學背景與公理

Daniell 在 1918 年提出積分優先的公理化進路：不必先指定可測集合，而是先選擇一族「可積」函數，並在其上定義具有適當連續性的正線性泛函。集合的測度可日後由指示函數的積分導出。

`DaniellSpace α` 包含：

1. 一族可積函數 `L : (α → Rat) → Prop`。
2. `L` 對零函數、加法、數乘、`fmax` 與 `fmin` 封閉，故在逐點運算下形成向量格。
3. 一個積分泛函 `I : (α → Rat) → Rat`。
4. 線性：

$$
I(f+g)=I(f)+I(g),\qquad I(cf)=cI(f).
$$

5. 正性：若 $`f\ge0`$ ，則 $`I(f)\ge0`$ 。
6. **Daniell 條件**：若每個 $`F_n\in L`$ 、逐點遞減

$$
F_{n+1}(x)\le F_n(x),
$$

且對每個 $`x`$ 都有 $`F_n(x)\to0`$ ，則

$$
I(F_n)\longrightarrow0.
$$

### 主要定理與證明想法

- **格運算與絕對值**：由 `max_mem`、`min_mem` 得到 $`f\vee g`$ 、 $`f\wedge g`$ 仍屬於 `L`。又因

$$
|f|=\max(f,-f),
$$

可得絕對值也可積。
- **積分的絕對值估計**：由單調性分別比較 $`f`$ 與 $`|f|`$ 、 $`-f`$ 與 $`|f|`$ ，得到

$$
-I(|f|)\le I(f)\le I(|f|).
$$

- **向量格中的單調收斂定理**：若 $`F_n\uparrow f`$ ，令

$$
G_n=f-F_n.
$$

則 $`G_n`$ 逐點遞減至 0，因此 Daniell 條件給出 $`I(G_n)\to0`$ 。再由線性

$$
I(f)-I(F_n)=I(G_n)
$$

得到 $`I(F_n)\to I(f)`$ 。
- **點估值模型**：`pointEval x₀` 定義 $`I(f)=f(x₀)`$ ，對應離散點上的 Dirac 測度。
- **兩點和模型**：`twoPoint a b` 定義 $`I(f)=f(a)+f(b)`$ ，展示有限原子測度的另一個例子。

### 數學 ↔ 程式對照表

| 數學概念／定理 | Lean 名稱 | 檔案 |
|---|---|---|
| 函數的最大值、最小值 | `Daniell.fmax`、`Daniell.fmin` | `measure/Daniell.lee` |
| Daniell 空間結構 | `Daniell.DaniellSpace` | `measure/Daniell.lee` |
| 可積函數族欄位 | `Daniell.DaniellSpace.L` | `measure/Daniell.lee` |
| 零函數屬於 `L` | `Daniell.DaniellSpace.zero_mem` | `measure/Daniell.lee` |
| `L` 對加法封閉 | `Daniell.DaniellSpace.add_mem` | `measure/Daniell.lee` |
| `L` 對數乘封閉 | `Daniell.DaniellSpace.smul_mem` | `measure/Daniell.lee` |
| `L` 對最大值、最小值封閉 | `Daniell.DaniellSpace.max_mem`、`Daniell.DaniellSpace.min_mem` | `measure/Daniell.lee` |
| 積分泛函欄位 | `Daniell.DaniellSpace.I` | `measure/Daniell.lee` |
| 積分的加法與數乘 | `Daniell.DaniellSpace.I_add`、`Daniell.DaniellSpace.I_smul` | `measure/Daniell.lee` |
| 積分的正性 | `Daniell.DaniellSpace.I_nonneg` | `measure/Daniell.lee` |
| Daniell 條件 | `Daniell.DaniellSpace.daniell` | `measure/Daniell.lee` |
| 零函數的積分 | `Daniell.DaniellSpace.I_zero` | `measure/Daniell.lee` |
| 負函數與差函數仍在 `L` | `Daniell.DaniellSpace.neg_mem`、`Daniell.DaniellSpace.sub_mem` | `measure/Daniell.lee` |
| 負號與差號的積分公式 | `Daniell.DaniellSpace.I_neg`、`Daniell.DaniellSpace.I_sub` | `measure/Daniell.lee` |
| 積分的單調性 | `Daniell.DaniellSpace.mono` | `measure/Daniell.lee` |
| 最大值與最小值之和 | `Daniell.DaniellSpace.max_add_min` | `measure/Daniell.lee` |
| 格運算的積分恆等式 | `Daniell.DaniellSpace.I_max_add_min` | `measure/Daniell.lee` |
| 函數絕對值 | `Daniell.DaniellSpace.fabs` | `measure/Daniell.lee` |
| 絕對值可積 | `Daniell.DaniellSpace.abs_mem` | `measure/Daniell.lee` |
| 積分的絕對值估計 | `Daniell.DaniellSpace.I_abs_bound` | `measure/Daniell.lee` |
| 絕對值積分非負 | `Daniell.DaniellSpace.I_fabs_nonneg` | `measure/Daniell.lee` |
| 單調收斂定理 | `Daniell.DaniellSpace.monotone_convergence` | `measure/Daniell.lee` |
| 點估值模型 | `Daniell.pointEval` | `measure/Daniell.lee` |
| 兩點和模型 | `Daniell.twoPoint` | `measure/Daniell.lee` |

### 設計取捨

- 基本對象是函數而非集合，因此可先使用向量格中的加法、數乘、最大值與最小值。
- `L` 是公理給出的抽象函數族；`pointEval` 與 `twoPoint` 則把 `L` 設為所有函數，作為容易檢查的模型。
- 正線性只保證非負函數的積分非負；它並不預先保證每個函數都可積，可積性必須由 `L` 明確指定。
- Daniell 條件以「遞減至零」代替對一般極限交換的額外假設，使單調收斂定理能從公理直接推出。
- 與集合體系相同，此體系使用 `Rat`，所以積分值與測度值都限於有理數。

## 對照與補充：Daniell 積分與測度

### 數學背景

Daniell 積分可以看成從函數世界通往集合世界的一座橋。若一個 Daniell 空間的 `L` 含有某 σ-代數中每個集合的指示函數，則自然定義

$$
\mu(A)=I(\mathbf 1_A).
$$

本檔案也處理反方向的基本情形：給定測度，定義有限表示的簡單函數

$$
s=\sum_i c_i\mathbf 1_{A_i}
$$

的積分為

$$
\int s\,d\mu=\sum_i c_i\mu(A_i).
$$

### 主要定理與證明想法

- **Daniell 積分導出測度**：`measureOfDaniell` 先定義 $`\mu(A)=I(\mathbf 1_A)`$ ，再驗證非負性與空集為零。
- **可數可加性**：令 $`B_n=\bigcup_{i<n}A_i`$ 。在 $`A_n`$ 兩兩不相交時，

$$
\mathbf 1_{B_{n+1}}=\mathbf 1_{B_n}+\mathbf 1_{A_n},
$$

所以前 $`n`$ 項部分和等於 $`I(\mathbf 1_{B_n})`$ 。各 $`\mathbf 1_{B_n}`$ 逐點遞增到 $`\mathbf 1_{\bigcup_nA_n}`$ ，遂由 Daniell 單調收斂定理得到可數可加性。
- **點估值對應 Dirac 測度**：`pointEval x₀` 對指示函數的積分正是 $`\mathbf 1_A(x₀)`$ ，即 Dirac 測度的值。
- **簡單函數積分**：`SimpleFn α` 是有限串列 `List (Rat × Set α)`；`integ` 逐項計算 $`c\,\mu(A)`$ 。
- **限制在集合上的積分**：`integOn E` 計算 $`\sum_i c_i\mu(A_i\cap E)`$ 。
- **分解引理**：把 $`E`$ 分成 $`E\cap A`$ 與 $`E\setminus A`$ ，利用測度的可加性得到 `integOn_split` 與 `measure_split`。
- **常數與不等式引理**：若簡單函數在 $`E`$ 上恆為 $`k`$ ，則其在 $`E`$ 上的積分為 $`k\mu(E)`$ ；若逐點至少為 $`k`$ ，則積分至少為 $`k\mu(E)`$ 。
- **表示法無關**：若同一函數有兩種串列表示 `s`、`t`，則比較

$$
u=s+(-1)t.
$$

此函數逐點為零，故 $`u`$ 的積分為零；線性隨即推出 `integ s = integ t`。
- **單調性**：若 $`s\le t`$ ，則 $`t+(-1)s\ge0`$ ，以非負函數的積分非負推出 `integ s ≤ integ t`。

### 數學 ↔ 程式對照表

| 數學概念／定理 | Lean 名稱 | 檔案 |
|---|---|---|
| 指示函數 $`\mathbf 1_A`$ | `MeasureBridge.ind` | `measure/Bridge.lee` |
| 指示函數非負 | `MeasureBridge.ind_nonneg` | `measure/Bridge.lee` |
| 空集的指示函數 | `MeasureBridge.ind_empty` | `measure/Bridge.lee` |
| 前 $`n`$ 個集合的聯集 | `MeasureBridge.finUnion` | `measure/Bridge.lee` |
| 有限聯集仍可測 | `MeasureBridge.finUnion_meas` | `measure/Bridge.lee` |
| 不相交時的指示函數恆等式 | `MeasureBridge.ind_finUnion_succ` | `measure/Bridge.lee` |
| Daniell 積分導出的測度 | `MeasureBridge.measureOfDaniell` | `measure/Bridge.lee` |
| 點估值導出 Dirac 測度 | `MeasureBridge.pointEval_is_dirac` | `measure/Bridge.lee` |
| 簡單函數的資料表示 | `MeasureBridge.SimpleFn` | `measure/Bridge.lee` |
| 簡單函數的逐點值 | `MeasureBridge.eval` | `measure/Bridge.lee` |
| 所有出現的集合均可測 | `MeasureBridge.AllMeas` | `measure/Bridge.lee` |
| 簡單函數積分 | `MeasureBridge.integ` | `measure/Bridge.lee` |
| 集合 $`E`$ 上的簡單函數積分 | `MeasureBridge.integOn` | `measure/Bridge.lee` |
| 將 $`E`$ 分成兩部分的積分公式 | `MeasureBridge.integOn_split` | `measure/Bridge.lee` |
| 集合的測度分解 | `MeasureBridge.measure_split` | `measure/Bridge.lee` |
| 常數函數的積分引理 | `MeasureBridge.integOn_const` | `measure/Bridge.lee` |
| 下界函數的積分引理 | `MeasureBridge.integOn_ge` | `measure/Bridge.lee` |
| 全集上的限制積分 | `MeasureBridge.integOn_univ` | `measure/Bridge.lee` |
| 簡單函數的數乘 | `MeasureBridge.smul` | `measure/Bridge.lee` |
| 串列拼接後的逐點值 | `MeasureBridge.eval_append` | `measure/Bridge.lee` |
| 積分的線性加法 | `MeasureBridge.integ_append` | `measure/Bridge.lee` |
| 數乘後的逐點值 | `MeasureBridge.eval_smul` | `measure/Bridge.lee` |
| 積分的數乘線性 | `MeasureBridge.integ_smul` | `measure/Bridge.lee` |
| 積分與表示法無關 | `MeasureBridge.integ_well_defined` | `measure/Bridge.lee` |
| 簡單函數積分的單調性 | `MeasureBridge.integ_mono` | `measure/Bridge.lee` |
| 指示函數的積分等於測度 | `MeasureBridge.integ_ind` | `measure/Bridge.lee` |

### 設計取捨

- 從 Daniell 空間導出測度時，必須額外假設所有可測集合的指示函數都屬於 `L`；這是橋接條件，而不是 `DaniellSpace` 公理本身。
- 簡單函數以「係數與集合」的串列表示，而不是先建立唯一正規形，因此必須用 `integ_well_defined` 證明不同表示法得到相同積分。
- 反方向只先處理有限、有限表示的簡單函數，係數限於 `Rat`；這讓每個積分都可由有限次加法與乘法直接計算。
- `AllMeas` 集中記錄「串列中每個集合均可測」的條件，使表示法無關性與單調性等定理不必在每個定義中重複攜帶額外假設。

## 已知限制

- 原始碼註解明確指出：Lean 核心沒有實數，因此測度與積分值使用 `Rat`，只處理有限測度；目前不能表示 $`\infty`$ 或使用實數極限。
- `continuous_from_above` 依賴 $`\mu(\Omega)-\mu(A)`$ ，原始碼註解也將其限定為有限測度情形。
- 可數族一律由 `Nat` 索引；這涵蓋通常的可數和、可數聯集與可數交集，但沒有引入更一般的索引類別。
- `Bridge.lee` 的「測度 ⇒ 積分」只涵蓋有限表示的簡單函數，尚未建立一般可測函數的積分。
- Daniell 體系中的 `pointEval` 與 `twoPoint` 是基本模型；原始碼中沒有實作由 Lebesgue 測度構造完整 Daniell 空間的步驟。
- 從 Daniell 積分導出測度需要「所有可測集合的指示函數都在 `L` 中」；這個假設不能從抽象的 `DaniellSpace` 公理單獨推出。

## 移植到 Lee 的差異

定理與證明結構與 Lean 版相同。改動處如下：

- **集合運算與謂詞改為 `abbrev`。** `Set`、`empty`、`union`、`inter`、`diff`、`iUnion`、`Subset`、`Disjoint`、`PairwiseDisjoint`、`finUnion`、`AllMeas` 在 Lean 是 `def`，證明中靠定義透明直接展開；Lee 的 `def` 預設不展開，這些只是縮寫，改為 `abbrev`。
- **計算型定義加 `unfolding`。** 需要展開 `seq2`、`psum`、`disjointed`、`fabs`、`integ`、`integOn`、`eval`、`powerset`、`pointEval`、`twoPoint`、`dirac` 的宣告，在敘述後列出 `unfolding …`。
- **`grind` 換成 `(first | ring | linarith)`。** 三個檔案中 Lean 的 `grind`（約 60 處）幾乎都是有理數的恆等式或線性不等式，換成 `ring` 或 `linarith` 即可。
- **少數 `simp` 補上 Lean simp 自己會用的事實。** 例如 `simp [Rat.zero_add, Nat.lt_irrefl n, Nat.lt_succ_self n]`：Lean 的 simp 用內建的算術化簡判定 `n < n`、`n < n + 1`。
- **`conv => lhs; rw [e]` 改為 `rw [congrArg m.μ e]`。** Lee 沒有 `conv`。
- **`pointEval_L` 引理。** Lean 在定理敘述中直接用 `trivial` 證明 `(pointEval x₀).L f`（定義透明）；Lee 的 kernel 檢查敘述時不展開定義，所以先證成引理。
- **`Bridge.lee` 匯入 `Std.List`。** `List.nil_append`、`List.map_nil`、`List.mem_map` 在 Lean 核心裡，在 Lee 是 `Std.List`。

### 移植中補上的 Lee 功能

- 戰術：`rintro`；`open X in` 修正；`subst` 照 Lean 的方式（保留原式、`a = b` 優先消去 `b`）；`split` 一次改寫同一條件的所有 `if`，並沿用 `if` 本身的 `Decidable` 實例；`simp` 化簡結構字面值的投影與 beta（Lean 的 dsimp），並用給定的假設決定 `if`；`rw [f]` 對以分支定義的 `f` 用等式引理走一步；`rw` 能比對 `fun x => …` 樣式並在比對前做 beta；`omega`、`linarith` 先做 beta。
- 繁飾器：`scoped instance`（`open Classical` 時 `Classical.propDecidable` 成為低優先序實例，與 Lean 相同）；遞迴呼叫可省略 `variable` 參數（Lean 的固定參數）；`@f _` 在實例位置做實例搜尋；高階合一做 eta 化簡（`?f x =?= g x` 得 `?f := g`）；匯入時也從上層資料夾找模組（`import calculus.Cauchy`）；`unfolding` 會連帶展開被展開定義自己的 `unfolding`。
- 函式庫：前置的 `trivial`、`if_true`、`if_false`；`Std.Rat` 的 `inv_neg`、`mul_inv`；`Std.List` 的 `map_nil`、`map_cons`、`mem_map`；`Std.Classical` 的 scoped 實例。

### 尚未支援（工具缺口，排入 v1.5）

`grind`、`conv`、`nomatch`、`simp` 的算術化簡（simproc）；`simp`／`rw` 不應改寫證明項內部（目前由 kernel 擋下）。

## 檢查

在 Lee 的根目錄執行：

```sh
lee check examples/math/measure/SigmaAlgebra.lee
lee check examples/math/measure/Daniell.lee
lee check examples/math/measure/Bridge.lee
lee report examples/math/measure/Bridge.lee
```

`lee report` 列出的公理只有 `propext` 與 `Classical.choice`（集合外延用 `propext`，指示函數用古典可判定性）。核心檢查器 `lee-check --allow-axioms propext,Classical.choice` 接受三個檔案匯出的全部宣告。
