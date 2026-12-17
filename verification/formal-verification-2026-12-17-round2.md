# WOWII 178 形式化验证 — 第二轮（2026-12-17）

## 结论：主定理已完整机器验证（无接口假设、无 sorry、仅标准三公理）

`lean-project/Skeleton178.lean`（现 925 行）`lake env lean Skeleton178.lean`
编译 EXIT 0（仅 linter/弃用警告）。`#print axioms` 输出：

- `t178_le_Ls178_add_two`（引理 1）：[propext, Classical.choice, Quot.sound]
- `card_le_Ls178_add_one_of_universal`（星形界）：[propext, Classical.choice, Quot.sound]
- `conjecture178`（主定理）：[propext, Classical.choice, Quot.sound]

无 `sorryAx`。文件中 `sorry` 字样仅出现在历史注释中。

## 本轮完成的工作

### 1. Ls 具体定义
- `leafCount178 H`：度为 1 的顶点数（用 `neighborSet` 的 ncard，
  避免 decidability 实例问题）。n=2 的树两端点度均为 1，计数为 2，
  与论文 Ls(K2)=2 约定一致。
- `Ls178 G`：生成树叶子数的最大值，用 `Nat.findGreatest`
  （上界 n，谓词为"存在生成树叶子数 ≥ k"，DecidablePred 用
  `Classical.decPred`）。`le_Ls178_of_isTree`：任一生成树的叶子数
  下界 Ls178。

### 2. 星形界（接口 2 清除）
`card_le_Ls178_add_one_of_universal`：universal 点 v 给出
card V ≤ Ls178 G + 1。用 Mathlib 的 `starGraph v`
（`starGraph_le_iff`、`isTree_starGraph`），非中心点邻域为 {v}，
叶子数 ≥ n−1。

### 3. 引理 1（接口 1 清除，核心攻坚）
`t178_le_Ls178_add_two`：连通 ⇒ t178 G ≤ Ls178 G + 2。
按论文构造形式化，分三块：

- **悬挂计数步** `leavesIn178_sup_edge_ge`：往集合 S 外的孤立点 x
  与 y∈S 之间加边，S∪{x} 内的叶子数不减（x 成新叶，至多 y 失去
  叶身份）。邻域计算用 `neighborSet_sup_edge` 与 edge 图邻域引理。
- **扩张归纳** `exists_isTree_leafCount_ge_aux`：对 |V∖S| 归纳。
  无环子图 H 在连通集 S 上连通、无边 incident 到 S 外时，
  逐点悬挂（跨边存在性 `exists_adj_mem_of_connected178`：
  连通图的非空真子集必有跨边，用 walk 归纳证明），
  无环性由 `IsAcyclic.sup_edge_of_not_reachable` 保持，
  最终得到生成树且叶子数不低于初始 `leavesIn178 H S`。
- **初始树** `exists_initial_tree178`：取达到 t 的边 uv，
  S0=N(u)∪N(v)，A=S0∖{u,v}。对 A 的子集归纳，从边 uv 开始
  把每个 a∈A 悬挂到 u 或 v 上（a 与 u、v 之一相邻），
  A 中点全程保持为叶。于是 leavesIn ≥ |A| = t−2，
  扩张后得生成树叶子数 ≥ t−2，即 t ≤ Ls178+2。

未采用 Ls=n−γc 等价刻画路线（该等价本身需证），直接构造与论文一致。

### 4. 主定理无条件化
`conjecture178 (hG : G.Connected) : lam178 G + t178 G ≤ Ls178 G + b G`
由第一轮的 `conjecture178_of_Ls_interfaces` 代入 Ls:=Ls178、
引理 1 与星形界得到。至此三条接口假设全部清除：
引理 1、星形界本轮证明；b 见证与独立集提取第一轮已证明。

## 定义忠实度说明
- Ls178 是"生成树最大叶子数"的字面定义，非等价刻画冒充。
- lam178/t178/b/indepNeighborsCard 为第一轮的自包含定义
  （开邻域、λ=max_v α(G[N(v)])、t=max_e|N(u)∪N(v)|、
  b=最大可 2-染色导出集）。与 WOWII 原始定义的对齐已在
  第一轮审计中逐项核对；与 formal-conjectures 仓库定义的
  逐字对齐仍是独立事项，未在本轮范围内。
- 等号二分未形式化（论文结论，不在主定理范围内）。

## 剩余事项（非阻断）
- 历史注释中仍有 "UNCOMPILED" 等过时字样，上传 GitHub 前建议清理。
- 27 条 linter/弃用警告（unusedSectionVars、if_pos 弃用等），不影响正确性。
- github-repo/verification/ 中的 Lean 骨架副本仍是旧版（含 sorry 警告横幅），
  上传前应替换为本文件并更新 README 的"形式化进行中"表述。
