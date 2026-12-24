# `geometry/`：Hilbert 與 Tarski 幾何

本目錄是 minimath（`/Users/Shared/ccc/project/muse/lean/minimath`，Lean 4）的 `geometry/` 與 `geometry2/` 移植到 Lee 的版本。本領域以兩套不同的公理化體系描述平面幾何：Hilbert 幾何與 Tarski 幾何。

兩者的出發點並不相同。Hilbert 幾何把「點」「直線」「點在直線上」列為基本對象，再加入次序、全等、角全等與平行公理；Tarski 幾何則只保留「點」以及 `Bet`（介於）與 `Cong`（線段全等）兩個基本關係，連線與共線都試著由它們推導。

並列這兩套體系，是為了觀察同一批幾何內容如何依賴不同的原始概念。Hilbert 體系較接近熟悉的「點—線—關聯」語彙，Tarski 體系則顯示哪些概念其實可以從介於與全等推出，以及每個推導需要哪些額外公理。

本 README 面向熟悉大學數學、但不一定熟悉 Lee 的讀者。表中的 Lee 名稱省略目前所在的命名空間，例如 `Plane.inc_exists` 指 `HilbertGeometry.Plane.inc_exists`。

## 1. Hilbert 幾何

### 1.1 歷史背景與原始概念

Hilbert 的幾何公理化發表於 1899 年的《Grundlagen der Geometrie》。本檔採用其中以關聯、次序、全等與平行為主的骨架，但沒有實作完整的連續性部分。

Hilbert 體系的基本資料如下：

- `Plane.P`：點的類型。
- `Plane.L`：直線的類型。
- `Plane.Inc A l`：點 $`A`$ 位於直線 $`l`$ 上。
- `Plane.Btw A B C`： $`B`$ 介於 $`A`$ 與 $`C`$ 之間。
- `Plane.Cong A B C D`：線段 $`AB`$ 與線段 $`CD`$ 全等。
- `Plane.CongA A B C D E F`：角 $`\angle ABC`$ 與角 $`\angle DEF`$ 全等。

因此，直線與其關聯關係在此體系中是明確的原始資料，而非從其他關係定義所得。

### 1.2 公理的數學意義

#### 公理 I：關聯公理

- `inc_exists`：任意兩個相異點 $`A,B`$ ，都存在一條同時通過兩點的直線。
- `inc_unique`：任意兩個相異點至多決定一條直線。
- `line_has_two`：每條直線至少包含兩個相異點。
- `exists_noncollinear`：存在三個不在同一條直線上的點。

前三項分別表達「直線存在」「直線唯一」及「直線不是空殼」；第四項則排除所有點都在同一直線上的退化情形。

#### 公理 II：次序與 Pasch 公理

- `bt_symm`：若 $`B`$ 介於 $`A,C`$ 之間，則 $`B`$ 也介於 $`C,A`$ 之間。
- `bt_ne_left`、`bt_ne_ends`、`bt_ne_right`：有效的介於關係中，三個點兩兩相異。
- `bt_not_left`、`bt_not_right`：排除互相矛盾的介於次序。
- `bt_exists`：任意兩個相異點之間還有第三點。
- `bt_collinear`：若 $`B`$ 介於 $`A,C`$ 之間，則 $`A,B,C`$ 共線。
- `pasch`：若 $`A,B,C`$ 不共線，且直線 $`l`$ 穿過邊 $`AB`$ 的內部點 $`D`$ ，但不經過三個頂點，則 $`l`$ 必再與 $`AC`$ 或 $`BC`$ 相交。

其中 `pasch` 是三角形截線形式的 Pasch 公理，也是後續推出許多平面內部幾何性質的核心。

#### 公理 III：全等公理

- `cong_refl`： $`AB=AB`$ 。
- `cong_symm`：若 $`AB=CD`$ ，則 $`CD=AB`$ 。
- `cong_trans`：若 $`AB=CD`$ 且 $`CD=EF`$ ，則 $`AB=EF`$ 。
- `cong_swap_left`、`cong_swap_right`：交換端點不改變線段長度。
- `seg_construct`：可在以 $`A'`$ 為起點、經過 $`C'`$ 的射線上截取與 $`AB`$ 全等的線段 $`A'B'`$ 。
- `seg_add`：若 $`B`$ 介於 $`A,C`$ 之間，且 $`AB`$ 、 $`BC`$ 分別與 $`A'B'`$ 、 $`B'C'`$ 全等，則 $`AC=A'C'`$ 。

角的全等另以 `CongA` 表示，並有自反、對稱、傳遞及交換角邊等規則。

`sas` 是 SAS 全等判定：兩個三角形若相應的兩邊與夾角全等，則第三個相應角也全等。前提要求兩個三角形均不共線。

#### 公理 IV：Playfair 平行公理

`playfair` 表示：給定不在直線 $`l`$ 上的點 $`A`$ ，恰有一條通過 $`A`$ 且不與 $`l`$ 相交的直線。

這正是現代教材常用的 Playfair 表述：過線外一點有且只有一條平行線。

### 1.3 主要定理與證明想法

- `line_unique` 與 `inter_unique` 直接來自「兩點決定唯一直線」；若兩條相異直線共有兩個點，就會違反該唯一性。
- `bt_asymm`、`bt_irrefl`、`bt_exists_ne` 把次序公理整理成非對稱、非自反及端點相異等常用形式。
- `bt_collinear_perm` 與 `bt_on_line` 說明介於三點共線，而且只要其中兩點已位於某條直線，第三點也必在該直線上。
- `cong_swap_both` 與 `cong_refl'` 由線段全等的交換規則推出。
- `not_parallel_self` 利用每條直線含兩個相異點，證明一行不可能與自身平行。
- `parallel_exists`、`parallel_unique` 是 Playfair 公理的直接介面；`parallel_symm` 則只交換兩條直線的角色。
- `parallel_trans` 的關鍵是平行線的唯一性：若兩條同樣平行於第三條直線的直線相交，就會在交點違反唯一性。
- `exists_point_not_on` 使用不共線三點，證明任意直線外都有點。
- `pons_asinorum` 是等腰三角形兩底角相等，直接套用 SAS。
- `pasch'` 是 `pasch` 在非共線三角形與線段內點條件下的具體推論。

### 1.4 數學 ↔ 程式對照表

| 數學概念／定理 | Lee 名稱 | 檔案 |
|---|---|---|
| 平面結構 | `Plane` | `Hilbert.lee` |
| 點的類型 | `Plane.P` | `Hilbert.lee` |
| 直線的類型 | `Plane.L` | `Hilbert.lee` |
| 點與直線的關聯 | `Plane.Inc` | `Hilbert.lee` |
| 任意兩相異點存在共同直線 | `Plane.inc_exists` | `Hilbert.lee` |
| 任意兩相異點決定唯一直線 | `Plane.inc_unique` | `Hilbert.lee` |
| 每條直線含兩個相異點 | `Plane.line_has_two` | `Hilbert.lee` |
| 存在不共線三點 | `Plane.exists_noncollinear` | `Hilbert.lee` |
| 介於關係 | `Plane.Btw` | `Hilbert.lee` |
| 介於關係的對稱性 | `Plane.bt_symm` | `Hilbert.lee` |
| 介於端點相異 | `Plane.bt_ne_left` | `Hilbert.lee` |
| 介於關係推出共線 | `Plane.bt_collinear` | `Hilbert.lee` |
| Pasch 公理 | `Plane.pasch` | `Hilbert.lee` |
| 線段全等關係 | `Plane.Cong` | `Hilbert.lee` |
| 線段全等的傳遞性 | `Plane.cong_trans` | `Hilbert.lee` |
| 截取指定長度線段 | `Plane.seg_construct` | `Hilbert.lee` |
| 線段加法 | `Plane.seg_add` | `Hilbert.lee` |
| 角全等關係 | `Plane.CongA` | `Hilbert.lee` |
| 角全等的對稱性 | `Plane.congA_symm` | `Hilbert.lee` |
| SAS 全等判定 | `Plane.sas` | `Hilbert.lee` |
| Playfair 平行公理 | `Plane.playfair` | `Hilbert.lee` |
| 共線的定義 | `Collinear` | `Hilbert.lee` |
| 平行的定義 | `Parallel` | `Hilbert.lee` |
| 不共線的定義 | `NonCollinear` | `Hilbert.lee` |
| 兩相異直線不能共有兩點 | `inter_unique` | `Hilbert.lee` |
| 兩點決定唯一直線 | `line_unique` | `Hilbert.lee` |
| 介於次序不對稱 | `bt_asymm` | `Hilbert.lee` |
| 介於三點共線 | `bt_collinear'` | `Hilbert.lee` |
| 介於三點均在指定直線上 | `bt_on_line` | `Hilbert.lee` |
| 直線外存在點 | `exists_point_not_on` | `Hilbert.lee` |
| 平行關係的對稱性 | `parallel_symm` | `Hilbert.lee` |
| 過線外一點的平行線唯一 | `parallel_unique` | `Hilbert.lee` |
| 平行關係的傳遞性 | `parallel_trans` | `Hilbert.lee` |
| 等腰三角形兩底角相等 | `pons_asinorum` | `Hilbert.lee` |
| Pasch 公理的三角形形式 | `pasch'` | `Hilbert.lee` |

### 1.5 設計取捨

- 直線與關聯關係被明確列為原始資料，使「兩點唯一決定直線」及「平行線」能直接以幾何語句表述。
- `Cong` 與 `CongA` 分開：前者只處理線段，後者直接處理角；本檔沒有再從線段公理推導角全等。
- `Parallel` 被定義成沒有公共點的兩條直線，而非只針對某一指定交點。
- 本檔只接受公理化證明，沒有引入座標、實數或笛卡兒平面作為替代模型。

## 2. Tarski 幾何

### 2.1 歷史背景與原始概念

Tarski 幾何採點與度量關係的公理化路線。本檔採用 Szmielew–Tarski 版本，原始碼註解引用 Schwabhäuser、Szmielew 與 Tarski 的《Metamathematische Methoden in der Geometrie》。

Tarski 體系的基本資料只有：

- `Plane.P`：點的類型。
- `Plane.Bet A B C`： $`B`$ 介於 $`A`$ 與 $`C`$ 之間。
- `Plane.Cong A B C D`：線段 $`AB`$ 與線段 $`CD`$ 全等。

直線不是獨立的原始對象；共線則定義為三點中至少一點介於其餘兩點之間。這種安排把「點、直線、線段」的傳統直覺拆開，要求幾何結構由較少但更細緻的關係重新建立。

### 2.2 公理的數學意義

- `cong_pseudo_refl`： $`AB=BA`$ 。這是「偽自反性」，一般的 $`AB=AB`$ 仍須另外推導。
- `cong_inner_trans`：若 $`AB=CD`$ 且 $`AB=EF`$ ，則 $`CD=EF`$ 。
- `cong_id`：若 $`AB`$ 與退化線段 $`CC`$ 全等，則 $`A=B`$ 。
- `seg_construction`：可在射線 $`AB`$ 上截取線段 $`BE`$ ，使 $`BE=CD`$ 。
- `five_segment`：五線段公理。已知 $`A\ne B`$ 、兩組介於關係及四組對應線段全等，可推出第五組 $`CD=C'D'`$ 。
- `bet_id`：若 $`B`$ 介於 $`A,A`$ 之間，則 $`A=B`$ 。
- `inner_pasch`：內 Pasch 公理，是推導介於關係對稱性及各種傳遞性的主要工具。
- `lower_dimension`：存在三個點，任何一點都不介於其餘兩點之間，即存在非共線三點。
- `upper_dimension`：平面性限制；若 $`M\ne Q`$ ，且 $`A,B,C`$ 分別與 $`M,Q`$ 等距，則 $`A,B,C`$ 共線。
- `euclid`：Tarski 形式的歐幾里得平行公理。給定圖中的兩條相反方向射線後，存在 $`X,Y`$ ，分別位於 $`AB,AC`$ 的延長方向上，並使 $`T`$ 介於 $`X,Y`$ 之間。

與 Hilbert 體系相比，這裡沒有獨立的直線、全等角或 `Parallel` 資料。

### 2.3 主要定理與證明想法

- `cong_trivial` 以 `cong_pseudo_refl` 和 `cong_inner_trans` 推出一般的全等自反性。
- `cong_symm`、`cong_trans`、`cong_swap_left`、`cong_swap_right` 顯示常用的全等對稱與傳遞性都可從精簡公理推出。
- `cong_diag` 先作線段構造，再用退化線段的同一性推出所有零線段 $`AA`$ 都等長。
- `bet_trivial_right` 與 `bet_trivial_left` 建立端點介於關係 `Bet A B B` 與 `Bet A A B`。
- `bet_symm` 把內 Pasch 公理用於退化介於關係，從而推出介於關係的對稱性。
- `bet_eq_of_bet` 與 `bet_eq_ends` 用 `bet_id` 排除互不相容的介於次序。
- `col_perm_231` 至 `col_perm_321` 顯示共線性不受點的排列影響。
- `seg_add` 以五線段公理完成；退化情形則先處理零線段。
- `seg_construction_unique` 先把兩條等長線段轉換成同一射線上的等距關係，再以五線段公理推出截取點唯一。
- `bet_inner_trans`、`bet_inner_trans'` 與 `bet_outer_trans`、`bet_outer_trans'` 分別處理介於關係的內、外傳遞性。
- `bet_trans_left` 與 `bet_trans_right` 合併內、外傳遞情形，形成常用的介於傳遞定理。
- `seg_sub` 是線段減法（Satz 2.10）：先以 `seg_construction` 在射線上作出差額，再用 `seg_add` 與 `seg_construction_unique` 證明兩個截取點重合。
- `symmetric_point_construction` 以 `seg_construction` 延長 $`PA`$，得到 $`P`$ 關於 $`A`$ 的對稱點；`symmetric_point_unique` 則由 `seg_construction_unique` 推出對稱點唯一。
- `bet_cong_eq`（Satz 2.9）與 `col_cong_midpoint` 把「同一射線上等距」與「共線且等距」化為點重合或中點。
- `Midpoint` 只以 `Bet` 與 `Cong` 定義；`midpoint_symm`、`midpoint_trivial`、`is_midpoint_id` 給出基本退化情形。
- `lower_dimension'` 與 `upper_dimension'` 把維度公理包裝成較容易使用的定理介面。

### 2.4 數學 ↔ 程式對照表

| 數學概念／定理 | Lee 名稱 | 檔案 |
|---|---|---|
| 平面結構 | `Plane` | `Tarski.lee` |
| 點的類型 | `Plane.P` | `Tarski.lee` |
| 介於關係 | `Plane.Bet` | `Tarski.lee` |
| 線段全等關係 | `Plane.Cong` | `Tarski.lee` |
| 全等的偽自反性 | `Plane.cong_pseudo_refl` | `Tarski.lee` |
| 全等的內傳遞性 | `Plane.cong_inner_trans` | `Tarski.lee` |
| 退化線段的同一性 | `Plane.cong_id` | `Tarski.lee` |
| 線段建構公理 | `Plane.seg_construction` | `Tarski.lee` |
| 五線段公理 | `Plane.five_segment` | `Tarski.lee` |
| 介於關係的同一性 | `Plane.bet_id` | `Tarski.lee` |
| 內 Pasch 公理 | `Plane.inner_pasch` | `Tarski.lee` |
| 下維度公理 | `Plane.lower_dimension` | `Tarski.lee` |
| 上維度公理 | `Plane.upper_dimension` | `Tarski.lee` |
| 歐幾里得平行公理 | `Plane.euclid` | `Tarski.lee` |
| 共線的定義 | `Col` | `Tarski.lee` |
| 三角形全等關係 | `Cong_3` | `Tarski.lee` |
| 全等自反性 | `cong_refl` | `Tarski.lee` |
| 全等對稱性 | `cong_symm` | `Tarski.lee` |
| 全等傳遞性 | `cong_trans` | `Tarski.lee` |
| 零線段全等 | `cong_diag` | `Tarski.lee` |
| 介於關係的對稱性 | `bet_symm` | `Tarski.lee` |
| 介於次序的相容性 | `bet_eq_of_bet` | `Tarski.lee` |
| 介於關係推出共線 | `col_of_bet` | `Tarski.lee` |
| 線段加法 | `seg_add` | `Tarski.lee` |
| 線段減法 | `seg_sub` | `Tarski.lee` |
| 射線上定長截取唯一 | `seg_construction_unique` | `Tarski.lee` |
| 射線上等距兩點重合 | `bet_cong_eq` | `Tarski.lee` |
| 內五線段定理 | `l4_2` | `Tarski.lee` |
| 由外邊反推第三邊 | `l4_3` | `Tarski.lee` |
| 線段減法（另名） | `l4_3_1` | `Tarski.lee` |
| 線段上截取全等點 | `l4_5` | `Tarski.lee` |
| 全等保持介於關係 | `l4_6` | `Tarski.lee` |
| 全等保持共線性 | `l4_13` | `Tarski.lee` |
| 五線段定理的共線推廣 | `l4_16` | `Tarski.lee` |
| 共線點等距傳遞 | `l4_17` | `Tarski.lee` |
| 等距共線點唯一 | `l4_18` | `Tarski.lee` |
| 中點 | `Midpoint` | `Tarski.lee` |
| 中點的對稱性 | `midpoint_symm` | `Tarski.lee` |
| 退化中點 | `midpoint_trivial` | `Tarski.lee` |
| 對稱點存在 | `symmetric_point_construction` | `Tarski.lee` |
| 對稱點唯一 | `symmetric_point_unique` | `Tarski.lee` |
| 共線等距推出中點 | `col_cong_midpoint` | `Tarski.lee` |
| 介於關係的內傳遞性 | `bet_inner_trans` | `Tarski.lee` |
| 介於關係的內傳遞性（另一形式） | `bet_inner_trans'` | `Tarski.lee` |
| 介於關係的外傳遞性 | `bet_outer_trans` | `Tarski.lee` |
| 介於關係的外傳遞性（另一形式） | `bet_outer_trans'` | `Tarski.lee` |
| 左側介於傳遞定理 | `bet_trans_left` | `Tarski.lee` |
| 右側介於傳遞定理 | `bet_trans_right` | `Tarski.lee` |
| 存在非共線三點 | `lower_dimension'` | `Tarski.lee` |
| 上維度條件推出共線 | `upper_dimension'` | `Tarski.lee` |

### 2.5 設計取捨

- 只以點、`Bet` 與 `Cong` 為基本資料，減少了獨立的直線與關聯公理，但使內 Pasch、五線段等公理承擔更多推導責任。
- 全等的對稱性、傳遞性及真正的自反性不直接列為公理，而由偽自反性與內傳遞性推出。
- 沒有獨立的角度全等關係；本檔的幾何內容集中在線段、介於、維度與平行公理。
- 維度公理分成下維度與上維度兩部分，既保證存在非共線三點，也限制幾何不能具有更高維度的配置。
- 同樣沒有使用座標或實數模型，而是直接操作公理結構。

## 3. 兩套體系的對照

| 比較面向 | Hilbert 體系 | Tarski 體系 |
|---|---|---|
| 基本對象 | 點、直線 | 點 |
| 基本關聯 | `Inc` 明確記錄點線關係 | 無獨立關聯關係 |
| 介於 | `Btw`，並另以 `bt_collinear` 推出共線 | `Bet`，`Col` 直接由三種介於排列定義 |
| 線段全等 | `Cong` | `Cong` |
| 角全等 | 有獨立的 `CongA` | 未定義 |
| 平行 | `Parallel` 與 `playfair` | 以 `euclid` 表述，無獨立 `Parallel` 定義 |
| 維度 | 有存在非共線三點的條件 | 同時列上下維度公理 |
| 連續性 | 省略阿基米德／完備性部分 | 省略 Dedekind 型連續性公理模式 |
| 證明風格 | 幾何語彙較直接，保留關聯、次序與角 | 偏向從介於及全等逐步重建幾何概念 |

這種對照是概念上的，而不是形式化的等價證明。本目錄沒有對照檔，因此目前沒有把 Hilbert 的 `Inc`、`Btw`、`CongA` 與 Tarski 的 `Bet`、`Cong` 互相轉換的正式橋接定理。

## 4. 已知限制

### 原始碼明確註記的省略

- `Tarski.lee` 註明：Dedekind 型連續性公理在初階版本中本來是公理模式，此處省略。
- 同一註解指出，`Hilbert.lee` 也省略阿基米德公理與完備性公理。
- 因此，這兩個檔案本身不提供完整歐氏幾何的連續性、Archimedean 性質或順序完備性保證。

### 範圍限制

- 兩套體系都沒有提供具體的 `Plane` 實例；目前內容是公理、定義與由公理推出的定理，不是笛卡兒平面模型。
- Hilbert 檔列出存在非共線三點的下維度條件，但未見限制全體點只能構成二維的上維度公理；不能僅由本檔列出內容宣稱二維性。
- Tarski 檔有完整的上、下維度公理，但沒有角全等或獨立的平行關係定義。
- Tarski 檔尚未證明畢氏定理。目前在 SST 的進度到大約第 4 章的开端（全等與介於的交互）以及第 7 章的對稱點、線段減法、中點基本性質；要走到畢氏定理，還需要第 7 章的一般中點存在性（Satz 8.22）、第 8 章的正交與直角、第 11 章的角度、第 12 章的平行、第 13–14 章的線段算術（幾何乘法與有序體），以及第 15 章的長度與座標。這是一條數千行以上的正式化路線，並非在本檔末端加幾個引理就能完成。
- 沒有跨體系的正式翻譯層，也沒有連續性或完備性補充檔。

## 5. 畢氏定理

`HilbertPythagoras.lee` 與 `TarskiPythagoras.lee`（minimath 的 `geometry2/`）各自從自己的公理出發，經線段算術、三角形全等、平行與相似證到畢氏定理。線段長度所在的有序體 `F` 以公理給出（`F`、`fadd`、`fmul`、`flt` 及其公理），所以 `lee report` 會列出它們：這些是該體系的公理，不是 Lee 多出的。

## 6. 移植到 Lee 的差異

- **謂詞定義改為 `abbrev`。** `Col`、`Midpoint`、`Cong_3`、`Collinear`、`Parallel`、`NonCollinear` 在 Lean 是 `def`，證明中隨處展開；Lee 的 `def` 預設不展開，這些只是命題的縮寫，改為 `abbrev`。
- **`by_cases` 用古典邏輯。** 命題不可判定時，Lee 的 `by_cases` 與 Lean 一樣退回 `Classical.em`（需要 `import Std.Classical`）。

移植中補上的 Lee 功能：`intro A ⟨h₁, h₂⟩`（模式）、`rcases h with a | b | c` 對巢狀的 `∨`、`noncomputable`、`Zero`／`One` 類別。

## 7. 檢查

在 Lee 的根目錄執行：

```sh
lee check examples/math/geometry/Hilbert.lee
lee check examples/math/geometry/Tarski.lee
lee check examples/math/geometry/HilbertPythagoras.lee
lee check examples/math/geometry/TarskiPythagoras.lee
```
