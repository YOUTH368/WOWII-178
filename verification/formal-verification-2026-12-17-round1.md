# WOWII 178 形式化验证 — 第一轮（2026-12-17）

## 结论：有条件通过（数学证明链无误；Lean 形式化未完成，不能声称机器验证）

- 主证明的逻辑链（定义 → 引理 1 → 引理 2 → 两情形 → n=2 边界 → 等号二分）
  逐条审计**未发现数学错误、量词错误或隐藏假设**。
- Lean 骨架是**条件式组装**：主定理在三条外部接口假设下成立，
  其中引理 1（树构造）是真缺口、尚未形式化；其余多为定义对齐。
  在接口假设被真正证明并编译通过之前，**不得**对外声称"已机器验证"。

## 1. 工具链

- 初始状态：本机无 lean/lake/elan。
- 本轮已安装 elan + Lean **4.37.0**（`~/.elan/bin/lean --version` 可查），
  并在 `hidden_files/lean-project/` 建了依赖 Mathlib v4.37.0 的 Lake 项目。
  （注：`/tmp` 只有 512M tmpfs，首次在 /tmp 拉 Mathlib 缓存时爆盘，
  已迁移到 workspace；后续轮次不要在 /tmp 建 Lean 项目。）
- 编译结果：见文末"编译记录"（本轮更新）。

## 2. 形式化命题链审计

记号：n=|V|≥2，G 连通简单图；λ=max_v l(v)，l(v)=α(G[N(v)])（开邻域）；
t=max_{e=uv}|N(u)∪N(v)|（开邻域之并，含 u、v 本身）；
Ls=生成树最大叶子数；b=最大导出二部子图顶点数；universal=与所有其他点相邻。

### 定义层
- λ、t 的最大值取得：V 有限非空、边集非空（连通+n≥2 ⇒ 有边），取得无问题。
  形式化中 t178 用"非边贡献 0"的嵌套 sup' 定义，必须先证最大值在真边取得
  且 2≤t≤n——骨架 `exists_t178_attained` 已组装此步，逻辑正确。
- λ≥1（任一边 uv 给出 l(v)≥1）证明中未被用到；引理 2 在 λ=0 时也成立
  （I=∅，I∪{v} 单点二部），无隐藏假设。
- 叶子约定：n=2 时 Ls=2（两点皆度 1）；即使某定义把 Ls(K2) 记为 1，
  主不等式与星形界 n≤Ls+1 仍成立。等号结论才依赖约定，论文已单独处理 n=2。

### 引理 1（Ls ≥ t−2，即 t ≤ Ls+2）
- 取 t 边 uv，S=N(u)∪N(v)，u∈N(v)、v∈N(u) ⇒ u,v∈S，|S|=t。✓
- T0：边 uv + 每 s∈S∖{u,v} 连一条到 u 或 v 的边（由 S 定义存在）。
  连通、t 点 t−1 边 ⇒ 树；S∖{u,v} 中每点度 1 ⇒ 叶子 ≥t−2。
  （t=2 时 S={u,v}，叶子 2≥0，无边角问题。）✓
- 扩张：连通 ⇒ S 外顶点可排序使每点与已加入集合有邻边（BFS/生成树顺序）；
  逐点挂叶，叶子数不减（新点成叶；挂点至多失去叶身份）。
  挂在叶上时计数不变、挂在内部点时 +1，无第三种情形。✓
- 形式化难度集中在此：排序存在性 + 归纳追踪叶子数，是骨架中唯一的真缺口。
  替代路线 Ls=n−γc（n≥3）需先证该等式，未必更省。

### 引理 2（b ≥ λ+1；λ 点非 universal 时 b ≥ λ+2）
- I⊆N(v) 独立、|I|=λ；v∉I（无环）；I∪{v} 导出星形（λ=0 时单点），二部。✓
- 非 universal ⇒ ∃x≠v 与 v 不相邻；x∉I（I⊆N(v)）；|I∪{v,x}|=λ+2；
  划分 {v,x}|I：I 内无边、vx 无边、其余边跨划分。✓ 量词无误：
  假设是"存在一个非 universal 的 λ 点"，主证明取的正是该点。

### 主定理两情形
- 情形 1（所取 λ 点非 universal）：(t−2)+(λ+2)=λ+t。✓
- 情形 2（所取 λ 点 universal）：任一邻居 x 存在（n≥2 连通）；
  N(v)=V∖{v}、v∈N(x) ⇒ N(v)∪N(x)=V ⇒ t=n（t≤n 显然）；
  星形生成树叶子 ≥n−1（n=2 时 2≥1）；b≥λ+1；合计 λ+n=λ+t。✓
- 两情形对所取 λ 点穷尽，无"混合 λ 点"漏洞：证明只需任取一个 λ 点分情形。

### n=2 边界
Ls=2，b=2，λ=1，t=2，4≥3 严格成立；两情形论证本身也覆盖 n=2。✓

### 等号二分（n≥3）
- 等号且所取 λ 点非 universal ⇒ Ls=t−2、b=λ+2；且无 λ 点 universal
  （否则 t=n、Ls≥n−1=t−1，矛盾）。✓
- 等号且所取 λ 点 universal ⇒ t=n、Ls=n−1、b=λ+1；且每 λ 点 universal
  （否则 b≥λ+2，矛盾）。✓ 混合情形不可能取等，论证闭合。

## 3. Lean 骨架 sorry / 接口假设清单

骨架文件 `wowii-178-lean-skeleton.lean` 现状：
- **无 import，且 Ls、b、lam、t、l、Universal、indepNeighborsCard 均未定义**
  ——原文件整体不可编译，前半部分（lemma_leaves 等 5 处 sorry）是占位陈述。
- 后半部分（lam178/t178/Universal178 定义起）自包含程度较高：
  b 见证引理 ×2、λ 取得、t 取得与界、必有边、universal⇒t=n、
  主定理组装（强/弱接口两版）均有组装好的证明文本，**此前从未编译**。

接口假设（`conjecture178_of_weak_interfaces`）逐条定性：
1. `hLs_t`（λ 点非 universal 时 t178 ≤ Ls+2）：**真缺口**。
   弱化只加了情形假设，数学内容仍是引理 1 全部树构造，未被证明。
2. `hLs_star`（universal λ 点时 n ≤ Ls+1）：定义对齐 + 小构造。
   需 Ls 定义后证星形树叶子数；n=2 约定需核对。难度低但未做。
3. `hb`（可 2-染色导出集大小 ≤ b）：定义对齐。b 若为 sup' 形式则
   一行 `Finset.le_sup'`；需先确认仓库 b 的确切定义。
4. `hI`（λ 点处提取 |I|=l(v) 的邻域独立集）：定义对齐。
   需 indepNeighborsCard 的展开定义；本质是有限集最大值取得。

即：骨架证明的是"接口 ⇒ 猜想"，接口 1 是核心数学、2–4 是对齐工作。
在 1–4 全部落地并编译前，形式化验证状态为**未完成**。

## 4. 问题清单（按严重程度）

1. **[阻断]** 引理 1 未形式化（接口 1）：树构造+叶子单调扩张无 Lean 证明。
2. **[阻断]** Ls、b、indepNeighborsCard 定义未与 formal-conjectures 仓库对齐；
   骨架中为未定义标识符/占位，无法直接编译原文件。
3. **[已解决]** 骨架后半部分已于本轮编译通过（修复 loopless/symm 等签名问题），
   且接口 3、4 已用具体定义证明；见文末编译记录。
4. **[中]** 星形界与 n=2 叶子约定依赖 Ls 定义，定义落地时须复核。
5. **[低]** `t178_eq_card_of_universal` 的 hG 假设实际未用（Nontrivial 即可），
   编译时会有 unused variable 警告，不影响正确性。
6. 数学证明本身：**未发现问题**。

## 5. 建议的后续轮次

1. 在 lean-project 中把骨架后半部分编译通过（本轮进行中），修签名错误。
2. 给出 Ls、b、indepNeighborsCard 的自包含定义（或对齐 formal-conjectures），
   证明接口 2、3、4。
3. 攻接口 1：优先尝试"连通支配集"路线或直接归纳扩张；这是数百行量级。
4. 全部 sorry 清零且 `#print axioms` 只剩标准公理后，才可称机器验证，
   才适合把 Lean 部分上传 GitHub 并如此宣称。

## 编译记录（2026-12-17 本轮完成）

- 已安装 elan + Lean 4.37.0 + Mathlib v4.37.0 缓存
  （项目：`hidden_files/lean-project/`，注意不要在 512M 的 /tmp 里建项目）。
- 把骨架后半部分抽成 `lean-project/Skeleton178.lean` 并修复编译错误后，
  **`lake env lean Skeleton178.lean` 编译通过（EXIT 0，仅警告）**。
  修复项：`G.loopless v`→`G.irrefl`、`G.symm h`→`h.symm`、
  rcases 分情形缩进、`le_t178_of_adj` 的 simpa 改写、窄 import
  （Connected + Finset.Lattice.Fold + Tactic.Push，避免 import Mathlib 的内存/耗时）。
- 进一步给 `b` 与 `indepNeighborsCard` 写了自包含具体定义
  （可 2-染色集 / 邻域独立集上的 sup'），并证明了接口 3（hb）与接口 4（hI）；
  新增 `conjecture178_of_Ls_interfaces`：猜想只剩两条 Ls 接口假设
  （引理 1 的 t ≤ Ls+2、universal 星形界 n ≤ Ls+1）。
  `#print axioms` 输出仅 [propext, Classical.choice, Quot.sound]，无 sorryAx。
- 仍未完成：Ls 的具体定义 + 两条 Ls 接口的证明（引理 1 树构造为核心）。
  因此当前状态是"除 Ls 部分外已机器验证"，**还不能**声称整题已机器验证。
- 原骨架文件 `wowii-178-lean-skeleton.lean` 保持历史原样并加了指向说明；
  后续轮次应在 lean-project/Skeleton178.lean 上继续。
