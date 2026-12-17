# A proof of WOWII Conjecture 178 (draft) / WOWII 178 号猜想的证明（草稿）

> **Status / 状态:** Draft, awaiting peer review. This proof has
> **not** yet been formally registered with the WOWII maintainer or
> published. As of a wide-ranging search on 17 December 2026, no
> public proof, counterexample or preprint of Conjecture 178 was
> found (see below); this does not exclude unpublished or unindexed
> work. Computational verification, an independent cross-check of
> the argument, and a complete Lean formalisation of the main
> theorem are done — see `verification/`. The equality-case
> classification in the paper is not formalised.
>
> 草稿，待同行审阅。本证明**尚未**向 WOWII 维护者正式登记，也未
> 发表。2026 年 12 月 17 日大范围检索未发现 178 号猜想的公开证明、
> 反例或预印本（见下）；这不能排除未公开或未被索引的工作。代码
> 验证、论证的独立交叉复核，以及主定理的完整 Lean 形式化均已
> 完成，见 `verification/`。论文中的等号情形分类未形式化。

## The conjecture / 猜想陈述

Conjecture 178 of *Written on the Wall II* (WOWII, 8 August 2005)
asserts that every simple connected graph $G$ on at least two vertices
satisfies

$$L_s(G) + b(G) \ge \max_v l(v) + \max_e |N(e)|,$$

where $L_s(G)$ is the maximum number of leaves in a spanning tree of
$G$, $b(G)$ is the number of vertices in a largest induced bipartite
subgraph, $l(v) = \alpha(G[N(v)])$ is the independence number of the
(open) neighbourhood of $v$, and $N(e) = N(u) \cup N(v)$ for an edge
$e = uv$.

*Written on the Wall II* 第 178 号猜想（2005 年 8 月 8 日）断言：
每个至少有两个顶点的简单连通图 $G$ 都满足上式，其中 $L_s(G)$ 是
生成树的最大叶子数，$b(G)$ 是最大导出二部子图的顶点数，
$l(v) = \alpha(G[N(v)])$ 是顶点 $v$ 的开邻域的独立数，
边 $e = uv$ 的 $N(e) = N(u) \cup N(v)$。

## Proof idea / 证明思路

Write $\lambda = \max_v l(v)$ and $t = \max_e |N(e)|$. The WOWII list
records the bound one weaker than the conjecture, from
$L_s(G) \ge t-2$ and $b(G) \ge \lambda+1$. The missing $1$ is always
recovered: if a vertex $v$ with $l(v)=\lambda$ is not universal, a
non-neighbour of $v$ extends the bipartite witness to $\lambda+2$
vertices; if $v$ is universal, then $t = |V(G)|$ and the star centred
at $v$ has $|V(G)|-1$ leaves. The paper also analyses equality cases
for many graph families.

记 $\lambda = \max_v l(v)$、$t = \max_e |N(e)|$。WOWII 列表记录了
比猜想弱 1 的界，来自 $L_s(G) \ge t-2$ 与 $b(G) \ge \lambda+1$。
差的这个 1 总能补回：若 $l(v)=\lambda$ 的顶点 $v$ 不是 universal
（与所有其他顶点相邻），则 $v$ 的一个非邻居把二部子图见证扩大到
$\lambda+2$ 个顶点；若 $v$ 是 universal，则 $t = |V(G)|$，且以
$v$ 为中心的星形生成树有 $|V(G)|-1$ 片叶子。论文还分析了许多图
家族的等号情形。

## Contents / 文件说明

- `paper/wowii-178-paper.tex` / `paper/wowii-178-paper.pdf` — the
  paper draft (LaTeX source and compiled PDF, 9 pages).
  Author: Junyan Huang (黄俊彦), Wenzhou University （温州大学）.
  论文初稿（LaTeX 源码与编译好的 PDF，9 页）；作者：黄俊彦，
  温州大学。
- `verification/` — verification scripts and reports (see below).
  验证脚本与报告（见下）。

## Building the PDF / 编译 PDF

The paper is standard LaTeX (`article` with `amsmath`, `amssymb`,
`amsthm`, `hyperref`, `geometry`). With a local TeX installation:

```sh
cd paper && pdflatex wowii-178-paper.tex && pdflatex wowii-178-paper.tex
```

A compiled PDF (9 pages) is included at `paper/wowii-178-paper.pdf`.
A GitHub Actions workflow (`.github/workflows/build-pdf.yml`) is
also included to rebuild the PDF on push; it has not yet been run,
so treat it as untested.

论文为标准 LaTeX，编译好的 PDF（9 页）在
`paper/wowii-178-paper.pdf`。本地有 TeX 时按上面命令编译两次即可。
仓库附带 GitHub Actions 编译 workflow（尚未实际运行，未验证）。

## Verification status (17 December 2026) / 验证状态（2026-12-17）

- **Public-solution search.** On 17 December 2026 we searched the
  WOWII site (homepage last updated 14 December 2026; Conjecture 178
  still listed as open and absent from the resolved list), the
  Formal Conjectures database (178 not formalised there, unlike its
  neighbours 176, 177, 180, 182–184), arXiv, Zenodo, OpenAlex /
  Semantic Scholar, GitHub, Left to Solve and TheoremDB, by
  conjecture number, by formula fragments, and by
  `GraphConjecture178`. No public proof, counterexample, preprint,
  formalisation or work-in-progress record for Conjecture 178 was
  found. Caveat: the reachable open/resolved list copies date from
  June 2026, and a search cannot exclude unpublished, unindexed or
  privately submitted work. Full report:
  `verification/public-solution-search-2026-12-17.md`.
- **Computational verification (round 1).** An independent exact
  implementation checked about 47,160 graphs: all 27,475 labelled
  connected graphs on 2–6 vertices (exhaustive), 3,600 random
  connected graphs on 7–14 vertices, 102 structured examples, and
  15,983 adversarial simulated-annealing evaluations. Minimum slack
  was 0 throughout; no counterexample. The constructions in the two
  lemmas were executed and checked on 31,177 graphs. Script and
  report: `verification/code-verification-2026-12-17-round1.py` /
  `.md`. This is a sanity check, not a substitute for the proof.
- **Independent cross-check (round 2).** A separate review of the
  paper's argument found no gap in the main proof; one skipped step
  in a sharpness remark (the square of a cycle) was identified and
  fixed. Report: `verification/cross-verification-2026-12-17-round2.md`.
- **Formal verification: complete for the main theorem.** The Lean
  formalisation (`verification/wowii-178-formal-proof.lean`, about
  950 lines) compiles with Lean 4.37.0 / Mathlib v4.37.0 with no
  `sorry`, no custom axioms and no interface assumptions;
  `#print axioms conjecture178` reports only the standard three
  axioms `[propext, Classical.choice, Quot.sound]`. Reports:
  `verification/formal-verification-2026-12-17-round1.md` and
  `verification/formal-verification-2026-12-17-round2.md`. Scope:
  the main inequality only — the equality-case classification in
  the paper is not formalised. To reproduce, use a Lake project
  with toolchain `leanprover/lean4:v4.37.0` and Mathlib
  `leanprover-community/mathlib4` at rev `v4.37.0`, then run
  `lake env lean wowii-178-formal-proof.lean`.

- **公开解检索。**2026 年 12 月 17 日检索了 WOWII 官网（主页
  12 月 14 日更新，178 号仍标开放、不在已解决列表）、Formal
  Conjectures（178 未被形式化收录，邻近的 176、177、180、182–184
  均已收录）、arXiv、Zenodo、OpenAlex / Semantic Scholar、GitHub、
  Left to Solve、TheoremDB，按编号、公式片段与
  `GraphConjecture178` 多组关键词检索，未发现 178 号的公开证明、
  反例、预印本、形式化或在做记录。保留：open/resolved 列表可达
  副本为 2026 年 6 月抓取；检索不能排除未公开、未索引或私下提交
  的工作。完整报告见
  `verification/public-solution-search-2026-12-17.md`。
- **代码验证（第一轮）。**独立精确实现共检查约 47,160 个图：
  2–6 点全部 27,475 个标号连通图穷举、7–14 点随机连通图
  3,600 个、结构化图族 102 例、对抗性模拟退火 15,983 次评估，
  最小松弛恒为 0，无反例；两引理的构造在 31,177 个图上逐一执行
  核查。脚本与报告见
  `verification/code-verification-2026-12-17-round1.py` / `.md`。
  这只是辅助检查，不能替代证明。
- **独立交叉复核（第二轮）。**另一轮审稿式复核未发现主证明漏洞；
  等号情形一处跳步（圈的平方）已指出并修复。报告见
  `verification/cross-verification-2026-12-17-round2.md`。
- **形式化验证：主定理已完成。**Lean 形式化
  （`verification/wowii-178-formal-proof.lean`，约 950 行）在
  Lean 4.37.0 / Mathlib v4.37.0 下编译通过，无 `sorry`、无自定义
  公理、无接口假设；`#print axioms conjecture178` 仅报告标准三
  公理 `[propext, Classical.choice, Quot.sound]`。报告见
  `verification/formal-verification-2026-12-17-round1.md` 与
  `verification/formal-verification-2026-12-17-round2.md`。范围：
  仅主不等式，论文中的等号情形分类未形式化。复现需 Lake 项目：
  工具链 `leanprover/lean4:v4.37.0`、Mathlib
  `leanprover-community/mathlib4` rev `v4.37.0`，然后运行
  `lake env lean wowii-178-formal-proof.lean`。

## AI assistance disclosure / AI 协助披露

This draft was prepared with substantial assistance from an AI system
(Muse, by Meta). The AI assistance included: searching for an
untouched open conjecture and checking whether it had been publicly
solved; exploring and drafting the proof and the equality-case
analysis; writing and running computational verification code;
auditing the argument in multiple independent rounds; and drafting
and revising the text and this repository. The author (Junyan Huang)
selected the problem criteria, directed the work, and made the
decisions to proceed. The AI system is not an author. The author
takes full responsibility for the correctness of the contents, for
being able to explain every step, and for disclosing the AI
assistance as required by any venue of submission. Computational
checks are supporting evidence only and do not by themselves
constitute a proof; the main theorem has additionally been
machine-verified in Lean (see `verification/`), while the
equality-case classification has not been formalised.

本初稿在 AI 系统（Meta 的 Muse）的大量协助下完成。AI 协助包括：
搜寻未被公开解决的开放猜想并核查其公开状态；探索并起草证明与
等号情形分析；编写和运行代码验证；多轮独立审计论证；起草和
修订论文文本与本仓库。作者（黄俊彦）确定选题标准、指挥工作并
作出推进决定。AI 系统不是作者。作者对内容正确性负全部责任，
须能讲清每一步，投稿时将按场合要求披露 AI 协助。代码验证只是
辅助证据，本身不构成证明；主定理另已在 Lean 中机器验证（见
`verification/`），等号情形分类未形式化。

## Licence / 许可

Creative Commons Attribution 4.0 International (CC BY 4.0); see
`LICENSE`.

## Reference / 参考

E. DeLaViña, *Written on the Wall II — Conjectures of Graffiti.pc*,
University of Houston–Downtown, Conjecture 178 (8 August 2005).
<https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html>
(accessed 17 December 2026; list last updated 14 December 2026).
