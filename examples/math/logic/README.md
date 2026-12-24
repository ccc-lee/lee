# logic/：兩套命題邏輯的公理化、推論規則與完備性

## 導言

本目錄是 minimath（`/Users/Shared/ccc/project/muse/lean/minimath`，Lean 4）的 `logic/` 移植到 Lee 的版本。`logic/` 領域以兩套不同的公理化方式處理命題邏輯：

- `Hilbert.lee` 使用 **Hilbert 式公理與 MP（modus ponens）**，著重於「哪些公式是公理，以及如何由公理推出定理」。
- `NaturalDeduction.lee` 使用 **自然演繹推論規則**，直接表示「引入假設」「推出蘊含」「由析取分情形」等推理步驟。

兩套系統使用相同的命題語言：原子命題、 $`\bot`$ 、蘊含、合取與析取；否定統一表示為 $`\neg\varphi \equiv \varphi\to\bot`$ 。但兩者對「直覺主義」與「古典」邏輯的取捨不同：Hilbert 系統沒有歸謬法（RAA），屬於直覺主義命題邏輯；自然演繹加入 RAA，因此是古典命題邏輯。

將兩套系統並列，是為了把同一套語意分別譯成「公理演算」與「推論規則演算」，並由定理精確指出兩者能證明哪些相同的命題。

## `Hilbert.lee`：Hilbert 式命題邏輯

### 歷史來源與基本概念

Hilbert 式系統源自 Frege（1879）與 Hilbert–Ackermann（1928）的公理化傳統：先列出少數邏輯公理（公理模式），唯一的推理規則是 MP，其餘定理都由公理經 MP 組合而成。K、S 兩條公理與組合子邏輯中的 K、S 組合子同名，經 Curry–Howard 對應，它們正是這兩個組合子的型別。本檔的公理集（K、S、∧、∨ 公理與爆炸公理，不含雙重否定）刻畫的是直覺主義命題邏輯。

此系統的基本物件是 `HilbertLogic.Form`。其語法可寫成：

$$
\varphi ::= p_n \mid \bot \mid \varphi\to\psi
          \mid \varphi\land\psi \mid \varphi\lor\psi .
$$

語意賦值 `Val` 將每個命題變數解讀成命題；`eval` 則以通常的古典真值條件解讀公式。`Tautology` 表示公式在每一個賦值下都為真。

### 公理的數學意義

- **K 公理** `axK`： $`\varphi\to(\psi\to\varphi)`$ 。它表示可以引入一個與結論無關的假設 $`\psi`$ ，而仍保留 $`\varphi`$ 。
- **S 公理** `axS`：

$$
\bigl(\varphi\to(\psi\to\chi)\bigr)
  \to\bigl((\varphi\to\psi)\to(\varphi\to\chi)\bigr).
$$

這是假設演繹的命題形式；配合 MP，即為三段論。
- **合取引入** `axAndI`： $`\varphi\to(\psi\to(\varphi\land\psi))`$ 。
- **合取消去** `axAndE1`、`axAndE2`： $`\varphi\land\psi\to\varphi`$ 與 $`\varphi\land\psi\to\psi`$ 。
- **析取引入** `axOrI1`、`axOrI2`： $`\varphi\to(\varphi\lor\psi)`$ 與 $`\psi\to(\varphi\lor\psi)`$ 。
- **析取消去** `axOrE`：

$$
(\varphi\to\chi)\to
  ((\psi\to\chi)\to((\varphi\lor\psi)\to\chi)).
$$

若兩支都能推出 $`\chi`$ ，則由 $`\varphi\lor\psi`$ 可推出 $`\chi`$ 。
- **爆炸公理** `axBot`： $`\bot\to\varphi`$ 。一旦推出矛盾，就可推出任意命題。
- **MP 規則** `mp`：若已證 $`\varphi\to\psi`$ 並證 $`\varphi`$ ，即可推出 $`\psi`$ 。

`Proof` 表示不依賴任何命題假設的封閉證明。若要處理「在假設 $`\Gamma`$ 下推出 $`\varphi`$ 」，系統另外使用 `Deriv Γ φ`。

### 主要定理與證明想法

- `soundness` 對證明結構作歸納。每個公理在所有語意賦值下都成立；MP 的可靠性則由「若整個蘊含為真且前提為真，則後件為真」得到。
- `id_proof` 以 S、K 與 MP 推出 $`\varphi\to\varphi`$ ；`id_sound` 隨即取得其語意可靠性。
- `deduction` 是演繹定理：若 $`\Gamma,\varphi\vdash\psi`$ ，則 $`\Gamma\vdash\varphi\to\psi`$ 。證明時對 `Deriv` 結構歸納，分別處理定理、假設與 MP。
- `deduction_inv` 給出反向操作：若 $`\Gamma\vdash\varphi\to\psi`$ ，則可把 $`\varphi`$ 加為假設而推出 $`\psi`$ 。
- `proof_of_deriv_nil` 證明無假設的 `Deriv` 可轉回封閉的 `Proof`；`deriv_sound` 則證明假設集全部為真時，結論也必為真。
- `syllogism` 以演繹定理和 MP 證明三段論；`conj_comm` 以合取引入與兩個合取消去證明交換律。
- `taut_lem`、`taut_dne`、`taut_peirce`、`taut_de_morgan` 證明的是**語意重言式**。它們使用 `Std.Classical` 的 `Classical.em`，因此不表示 Hilbert 系統自身可證相應的公式。

### 數學 ↔ 程式對照表

| 數學概念／定理 | Lee 名稱 | 檔案 |
|---|---|---|
| 原子命題 $`p_n`$ | `HilbertLogic.Form.atom` | `Hilbert.lee` |
| 矛盾 $`\bot`$ | `HilbertLogic.Form.bot` | `Hilbert.lee` |
| 蘊含、合取、析取 | `HilbertLogic.Form.imp`、`HilbertLogic.Form.conj`、`HilbertLogic.Form.disj` | `Hilbert.lee` |
| 真值賦值 | `HilbertLogic.Val` | `Hilbert.lee` |
| 公式的語意求值 | `HilbertLogic.eval` | `Hilbert.lee` |
| 重言式 | `HilbertLogic.Tautology` | `Hilbert.lee` |
| K、S 公理 | `HilbertLogic.Proof.axK`、`HilbertLogic.Proof.axS` | `Hilbert.lee` |
| 合取引入與消去 | `HilbertLogic.Proof.axAndI`、`HilbertLogic.Proof.axAndE1`、`HilbertLogic.Proof.axAndE2` | `Hilbert.lee` |
| 析取引入與消去 | `HilbertLogic.Proof.axOrI1`、`HilbertLogic.Proof.axOrI2`、`HilbertLogic.Proof.axOrE` | `Hilbert.lee` |
| 爆炸公理 | `HilbertLogic.Proof.axBot` | `Hilbert.lee` |
| Modus ponens | `HilbertLogic.Proof.mp` | `Hilbert.lee` |
| 封閉證明的可靠性 | `HilbertLogic.soundness` | `Hilbert.lee` |
| 自反公式 $`\varphi\to\varphi`$ | `HilbertLogic.id_proof`、`HilbertLogic.id_sound` | `Hilbert.lee` |
| 排中律、雙重否定、Peirce、De Morgan 的語意重言式 | `HilbertLogic.taut_lem`、`HilbertLogic.taut_dne`、`HilbertLogic.taut_peirce`、`HilbertLogic.taut_de_morgan` | `Hilbert.lee` |
| 在假設集下的推導 | `HilbertLogic.Deriv` | `Hilbert.lee` |
| 演繹定理及其逆 | `HilbertLogic.deduction`、`HilbertLogic.deduction_inv` | `Hilbert.lee` |
| 無假設推導轉為封閉證明 | `HilbertLogic.proof_of_deriv_nil` | `Hilbert.lee` |
| 帶假設推導的可靠性 | `HilbertLogic.deriv_sound` | `Hilbert.lee` |
| 三段論與合取交換律 | `HilbertLogic.syllogism`、`HilbertLogic.conj_comm` | `Hilbert.lee` |
| 一致性 $`\nvdash\bot`$ | `HilbertLogic.consistency` | `Hilbert.lee` |

### 設計取捨

- `Proof` 只承載封閉證明；帶假設的推理交給 `Deriv`，使「公理定理」與「暫時假設」在資料型別上分開。
- 系統沒有獨立的否定建構子，而以 $`\varphi\to\bot`$ 表示否定，使 `axBot` 能直接扮演爆炸規則。
- 公式、賦值與求值均獨立定義於 `HilbertLogic` 命名空間；`Bridge.lee` 另外負責與自然演繹互相翻譯，而不是直接共用同一個公式型別。
- `Tautology` 與 `Proof` 是不同性質的命題：前者是語意有效性，後者才是此 Hilbert 演算中的可證性。

## `NaturalDeduction.lee`：古典自然演繹

### 歷史來源與基本概念

自然演繹由 Gentzen（1934–35）與 Jaśkowski（1934）各自提出，目的是讓形式證明貼近數學家實際的推理方式：每個連詞各有「引入」與「消去」規則，假設可以暫時引入、之後再被消除（例如 →I）。Prawitz（1965）之後成為證明論的標準系統。本檔再加上歸謬法 RAA，使之成為古典命題邏輯。

這裡的 `Derives Γ φ` 表示「在命題假設清單 $`\Gamma`$ 下可推出 $`\varphi`$ 」。與只列公理及 MP 的 Hilbert 進路不同，自然演繹把假設管理、蘊含引入、析取分情形等直接放進證明物件。

### 推論規則的數學意義

- **假設** `hyp`：若 $`\varphi\in\Gamma`$ ，則 $`\Gamma\vdash\varphi`$ 。
- **蘊含引入** `impI`：若 $`\Gamma,\varphi\vdash\psi`$ ，則 $`\Gamma\vdash\varphi\to\psi`$ 。
- **蘊含消去** `impE`：若 $`\Gamma\vdash\varphi\to\psi`$ 且 $`\Gamma\vdash\varphi`$ ，則 $`\Gamma\vdash\psi`$ 。
- **合取引入** `andI` 與 **合取消去** `andE1`、`andE2`：分別表達 $`\varphi\land\psi`$ 的建立與兩個投影。
- **析取引入** `orI1`、`orI2`：由任一支建立析取。
- **析取消去** `orE`：若 $`\Gamma\vdash\varphi\lor\psi`$ ，且兩支分別在 $`\Gamma,\varphi`$ 與 $`\Gamma,\psi`$ 下推出 $`\chi`$ ，則 $`\Gamma\vdash\chi`$ 。
- **爆炸** `botE`：若 $`\Gamma\vdash\bot`$ ，則 $`\Gamma\vdash\varphi`$ 。
- **反駁式** `raa`：若 $`\Gamma,\neg\varphi\vdash\bot`$ ，則 $`\Gamma\vdash\varphi`$ 。

最後的 RAA 是兩套系統的關鍵差異：`Derives` 包含 RAA，因此是古典命題邏輯；`Bridge.lee` 中不含 RAA 的 `IDerives` 則對應直覺主義系統。

語意方面，`Entails Γ φ` 定義為：每個使 $`\Gamma`$ 中所有公式都成立的賦值，也都使 $`\varphi`$ 成立。

### 主要定理與證明想法

- `soundness` 對 `Derives` 的每個建構子作歸納。蘊含引入需處理新增的假設，析取消去則分別檢查兩個分支；RAA 的可靠性使用古典的「若結論不真，則否定前提為真」。
- `weakening` 證明增加更多命題假設不會破壞既有推導。
- `d_id`、`d_K`、`d_S` 分別給出恆等式、K 公理與 S 公理在自然演繹中的推導。
- `d_and_comm`、`d_or_comm` 分別以合取消去與析取消去證明交換律。
- `d_contra` 證明反證式 $`(\varphi\to\psi)\to(\neg\psi\to\neg\varphi)`$ 。
- `d_lem` 以 RAA 證明 $`\varphi\lor\neg\varphi`$ ；`d_dne` 以 RAA 證明 $`\neg\neg\varphi\to\varphi`$ 。
- `consistency` 利用可靠性證明 $`\nvdash\bot`$ ：不存在使 $`\bot`$ 為真的賦值。

### 數學 ↔ 程式對照表

| 數學概念／定理 | Lee 名稱 | 檔案 |
|---|---|---|
| 命題公式 | `NaturalDeduction.Form` | `NaturalDeduction.lee` |
| 否定 $`\neg\varphi=\varphi\to\bot`$ | `NaturalDeduction.Form.neg` | `NaturalDeduction.lee` |
| 蘊含、合取、析取 | `NaturalDeduction.Form.imp`、`NaturalDeduction.Form.conj`、`NaturalDeduction.Form.disj` | `NaturalDeduction.lee` |
| 真值賦值與求值 | `NaturalDeduction.Val`、`NaturalDeduction.eval` | `NaturalDeduction.lee` |
| 蘊含語意 | `NaturalDeduction.Entails` | `NaturalDeduction.lee` |
| 假設規則 | `NaturalDeduction.Derives.hyp` | `NaturalDeduction.lee` |
| 蘊含引入與消去 | `NaturalDeduction.Derives.impI`、`NaturalDeduction.Derives.impE` | `NaturalDeduction.lee` |
| 合取引入與消去 | `NaturalDeduction.Derives.andI`、`NaturalDeduction.Derives.andE1`、`NaturalDeduction.Derives.andE2` | `NaturalDeduction.lee` |
| 析取引入與消去 | `NaturalDeduction.Derives.orI1`、`NaturalDeduction.Derives.orI2`、`NaturalDeduction.Derives.orE` | `NaturalDeduction.lee` |
| 爆炸與反駁式 | `NaturalDeduction.Derives.botE`、`NaturalDeduction.Derives.raa` | `NaturalDeduction.lee` |
| 推導的可靠性 | `NaturalDeduction.soundness` | `NaturalDeduction.lee` |
| 弱化規則 | `NaturalDeduction.weakening` | `NaturalDeduction.lee` |
| 恆等式、K 公理、S 公理 | `NaturalDeduction.d_id`、`NaturalDeduction.d_K`、`NaturalDeduction.d_S` | `NaturalDeduction.lee` |
| 合取與析取交換律 | `NaturalDeduction.d_and_comm`、`NaturalDeduction.d_or_comm` | `NaturalDeduction.lee` |
| 反證式 | `NaturalDeduction.d_contra` | `NaturalDeduction.lee` |
| 排中律與雙重否定消去 | `NaturalDeduction.d_lem`、`NaturalDeduction.d_dne` | `NaturalDeduction.lee` |
| 一致性 $`\nvdash\bot`$ | `NaturalDeduction.consistency` | `NaturalDeduction.lee` |

### 設計取捨

- 推導物件直接攜帶 `List Form` 形式的假設集，因此引入假設與移除假設不必再透過另一套封閉證明語言。
- `Form.neg` 採蘊含至 $`\bot`$ 的定義，使否定、爆炸與 RAA 能直接互相配合。
- 規則集合加入 RAA，故此系統能證明排中律、雙重否定消去與 Peirce 定律；這正是它與 Hilbert 系統的差異。
- `Entails` 對所有 `Val` 定義語意蘊含，不把真值限制為有限布林值；這讓公式可使用命題作真值，也方便後續用排除中律作證明。

## `Bridge.lee`：兩套體系的對照

### 背景與基本概念

此檔是兩套系統之間的翻譯層。`Hilbert.lee` 與 `NaturalDeduction.lee` 各自定義了 `Form`，因此 Bridge 以 `toN` 與 `toH` 逐項翻譯公式，而不以強制轉型隱藏兩套不同的語法。

`IDerives` 另行定義一套不含 RAA 的自然演繹。其規則與 `Derives` 相同，但沒有 `raa` 建構子，因此可用來精確表示 Hilbert 系統所對應的直覺主義推導。

### 主要定理與證明想法

- `toH_toN` 與 `toN_toH` 證明兩次翻譯都回到原公式，保證翻譯在此公式語言上互逆。
- `ideriv_to_deriv` 逐規則歸納，證明每個 `IDerives` 推導也是古典 `Derives` 推導。
- `hilbert_to_ind` 將每個 Hilbert 公理逐一改寫為 `IDerives` 推導，並把 MP 對應到 `impE`。
- `hilbert_to_nd` 結合前兩個方向，證明每個 Hilbert 封閉證明都可轉成古典自然演繹證明。
- `ind_to_hilbert` 走相反方向。自然演繹規則被轉成 Hilbert 的公理、MP 與演繹定理；`orE` 使用 `axOrE` 結合兩個分支的演繹定理結果。
- `ideriv_iff_hilbert` 合併兩個方向，證明在沒有外部假設時，直覺主義自然演繹與 Hilbert 系統恰好等價。

### 數學 ↔ 程式對照表

| 數學概念／定理 | Lee 名稱 | 檔案 |
|---|---|---|
| Hilbert 公式的別名 | `LogicBridge.HForm` | `Bridge.lee` |
| Hilbert 公式翻譯為自然演繹公式 | `LogicBridge.toN` | `Bridge.lee` |
| 自然演繹公式翻譯為 Hilbert 公式 | `LogicBridge.toH` | `Bridge.lee` |
| 翻譯的互逆性 | `LogicBridge.toH_toN`、`LogicBridge.toN_toH` | `Bridge.lee` |
| 不含 RAA 的直覺主義自然演繹 | `LogicBridge.IDerives` | `Bridge.lee` |
| 直覺主義推導包含於古典推導 | `LogicBridge.ideriv_to_deriv` | `Bridge.lee` |
| Hilbert 公理可轉成直覺主義自然演繹 | `LogicBridge.hilbert_to_ind` | `Bridge.lee` |
| Hilbert 可證蘊含古典自然演繹可推導 | `LogicBridge.hilbert_to_nd` | `Bridge.lee` |
| 直覺主義自然演繹可轉成 Hilbert 推導 | `LogicBridge.ind_to_hilbert` | `Bridge.lee` |
| 無假設時兩套直覺主義系統等價 | `LogicBridge.ideriv_iff_hilbert` | `Bridge.lee` |

### 設計取捨

- 保留兩套獨立的 `Form`，可以真實比較兩套公理化系統，而不是先把公式型別統一後掩蓋差異。
- 另建 `IDerives` 而非直接刪除 `Derives.raa`，使「不含 RAA」成為可由型別檢查的性質。
- 等價定理限定在無外部假設的情況；帶假設的 `ind_to_hilbert` 則透過 `Γ.map toH` 保留假設結構。

## `Completeness.lee`：古典命題邏輯的完備性

### 背景與基本概念

此檔證明自然演繹系統的語意完備性：

$$
\Gamma\models\varphi\quad\Longleftrightarrow\quad\Gamma\vdash\varphi.
$$

原始碼採用的證法是反駁式，註解將其描述為類似 Wang 演算法或語意樹：先假設前提集合與待證公式的否定不能同時成立，再以強歸納把不可滿足的公式串列化約到只剩文字。

### 不可滿足性與複雜度

- `Unsat Δ` 表示沒有賦值能同時滿足 $`\Delta`$ 中所有公式。
- `size φ` 為公式大小： $`\bot`$ 為 $`0`$ ，原子為 $`1`$ ，蘊含取兩子式大小之和再加 $`1`$ ，合取與析取則再加 $`2`$ 。
- `msr Δ` 是公式串列中各公式大小之和；`msr_append` 證明串列拼接時大小可以相加。
- `isLit` 判定文字：原子、 $`\bot`$ 或否定原子。

把 $`\bot`$ 的大小定為 $`0`$ ，可確保 $`\neg\varphi=\varphi\to\bot`$ 比一般的 $`\varphi\to\psi`$ （其中 $`\psi\ne\bot`$ ）小，使否定案例能落入歸納假設。

### 主要定理與證明想法

- `derives_of_nil` 使用弱化規則，把無假設推導搬到任意假設集。
- `cut` 證明切消定理：若 $`\Gamma,\alpha\vdash\chi`$ 且從 $`\Delta`$ 可推出 $`\alpha`$ ，便可在 $`\Delta`$ 中推出 $`\chi`$ ；`cut2` 是兩個前提的版本。
- `by_cases_on` 使用排中律，將證明分為 $`\alpha`$ 與 $`\neg\alpha`$ 兩支。
- `lift` 把較小串列上的矛盾推導提升回原串列，同時保持原串列中的其他假設。
- `reduce_step` 是核心化約步驟：
  - 遇到 $`\alpha\land\beta`$ ，分別取出 $`\alpha`$ 、 $`\beta`$ ，再以 `cut2` 合併。
  - 遇到 $`\alpha\lor\beta`$ ，分別處理 $`\alpha`$ 與 $`\beta`$ 兩個分支。
  - 遇到 $`\alpha\to\beta`$ 且 $`\beta\ne\bot`$ ，分成 $`\alpha`$ 與 $`\neg\alpha`$ 兩支。
  - 遇到 $`\neg(\alpha\land\beta)`$ 、 $`\neg(\alpha\lor\beta)`$ 或 $`\neg(\alpha\to\beta)`$ 時，分別化為否定命題、兩個否定分支，或 $`\alpha`$ 與 $`\neg\beta`$ 。
- `lit_case` 處理只剩文字的最後一步。若串列不含 $`\bot`$ ，也不含互補的 $`p`$ 與 $`\neg p`$ ，則令 $`v(n)`$ 為「原子 $`n`$ 是否在串列中」即可構造滿足整個串列的賦值，與不可滿足性矛盾。
- `unsat_derives_bot` 以 `msr` 作強歸納：化約後的串列更小，故可套用歸納假設得到 $`\bot`$ ，再以相應推論規則組回原串列。
- `completeness` 對 $`\neg\varphi`$ 與 $`\Gamma`$ 使用 RAA；若某賦值同時滿足它們，便違反 $`\Gamma\models\varphi`$ ，所以這組公式必不可滿足，從而可推出 $`\bot`$ 。
- `derives_iff_entails` 結合自然演繹的可靠性與完備性。

### 數學 ↔ 程式對照表

| 數學概念／定理 | Lee 名稱 | 檔案 |
|---|---|---|
| 公式複雜度 | `NaturalDeduction.size` | `Completeness.lee` |
| 串列複雜度 | `NaturalDeduction.msr` | `Completeness.lee` |
| 串列大小可加 | `NaturalDeduction.msr_append` | `Completeness.lee` |
| 大小為零的公式必為 $`\bot`$ | `NaturalDeduction.size_eq_zero` | `Completeness.lee` |
| 文字判定 | `NaturalDeduction.isLit` | `Completeness.lee` |
| 公式串列不可滿足 | `NaturalDeduction.Unsat` | `Completeness.lee` |
| 切消定理 | `NaturalDeduction.cut`、`NaturalDeduction.cut2` | `Completeness.lee` |
| 排中律分情形 | `NaturalDeduction.by_cases_on` | `Completeness.lee` |
| 化約一步 | `NaturalDeduction.reduce_step` | `Completeness.lee` |
| 只含文字時推出矛盾 | `NaturalDeduction.lit_case` | `Completeness.lee` |
| 不可滿足串列可推出 $`\bot`$ | `NaturalDeduction.unsat_derives_bot` | `Completeness.lee` |
| 語意蘊含推出可推導 | `NaturalDeduction.completeness` | `Completeness.lee` |
| 可推導等價於語意蘊含 | `NaturalDeduction.derives_iff_entails` | `Completeness.lee` |

### 設計取捨

- 證明以「不可滿足性」作為強歸納的不變量，而不是枚舉所有有限真值表；此作法能直接利用公式結構產生更小的子問題。
- `size` 與 `msr` 只負責保證化約嚴格變小；公式的語意結構則由 `Unsat` 和 `eval` 表達。
- 基礎情形不需回頭枚舉所有賦值：對只剩文字的串列，直接依原子是否出現構造一個滿足賦值。
- 此完備性證明屬於含 RAA 的 `NaturalDeduction.Derives`，因此不能直接移用為 Hilbert 或 `IDerives` 的古典完備性。

## 已知限制

- `logic/` 處理的是**命題邏輯**；`Form` 只包含原子、 $`\bot`$ 、蘊含、合取與析取，沒有謂詞或量詞。
- Hilbert 系統不含 RAA，故不能把它與完整古典自然演繹視為等價；Bridge 證明的是它與無 RAA 的 `IDerives` 等價。
- `ideriv_iff_hilbert` 只處理沒有外部假設的情況；帶假設的轉換由 `ind_to_hilbert` 單向提供。
- `Completeness.lee` 只為包含 RAA 的 `NaturalDeduction.Derives` 證明古典完備性，沒有為 Hilbert 系統或 `IDerives` 提供相同定理。
- `taut_lem`、`taut_dne`、`taut_peirce` 與 `taut_de_morgan` 是用 `Classical.em` 證出的語意重言式，不應解讀為 Hilbert 封閉證明。
- 原始碼的註解沒有列出 TODO 或其他明確標記為未完成的部分；以上邊界均可由現有公式、規則與定理直接確認。

## 移植到 Lee 的差異

- **定義預設不展開。** `Val`、`Tautology`、`Entails` 只是型別的別名，改為 `abbrev`；遞迴定義 `eval`、`toN`、`toH`，以及 `Form.neg`、`List.map`，在需要依定義計算的定理上寫 `unfolding`。
- **古典邏輯要匯入。** Lean 環境自帶 `Classical.em`、`propext`；Lee 要 `import Std.Classical`，`lee report` 因此會列出 `propext` 與 `Classical.choice`。
- **匯入。** `import logic.Hilbert` 改成同目錄的 `import Hilbert`。

移植中補上的 Lee 功能：

- `∈`、`∉`（`Membership` 類別與 `List.Mem`，以及 `mem_cons`、`mem_append`、`append_of_mem` 等引理）；`∀ x ∈ s, p`、`∃ x ∈ s, p` 這類有界量詞（也接受 `< ≤ > ≥ ≠ ∉`）。
- `induction h generalizing Δ`、`generalize h : e = x at …`、`open X (a b) in`、`simp … at h ⊢`、`subst x`（`x` 是變數時找 `x = e` 或 `e = x`）、`by intro x …` 對隱式參數取名。
- `simp [f]`：`f` 由多個分支定義時，改用每個分支的等式（`f (.imp a b) = …`），遞迴呼叫保持 `f x` 的樣子；`simp [h]` 中 `h : p` 把 `p` 改寫成 `True`、`h : ¬p` 改寫成 `False`；`simp` 的預設引理集合加入 `or_false`、`true_or`、`eq_self_iff_true` 等；`a ∈ [x, y, …]`、`a ∈ l₁ ++ l₂` 這類目標由 `simp` 直接證出。
- `↔` 的改寫在沒有 `propext` 時仍可用在整個目標或整個假設（用 `Iff.mpr`、`Iff.mp`）。
- 輸出參數（`outParam`）的實例搜尋：先統一其他參數，再定輸出參數。
- 一個項中的 `by` 區塊在其餘部分都推導完後才執行（與 Lean 相同）。

## 檢查

在 Lee 的根目錄執行：

```sh
lee check examples/math/logic/Completeness.lee
lee check examples/math/logic/Bridge.lee
```
