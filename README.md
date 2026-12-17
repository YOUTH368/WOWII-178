# WOWII Conjecture 178: an independent reproduction, Lean formalisation and equality-case analysis (draft) / WOWII 178 号猜想：独立复现、Lean 形式化与等号情形分析（草稿）

"> **Status / 状态 — correction (17 December 2026).** Conjecture 178
> is **closed, proven**: the WOWII site records a proof by
> **Austin Stubbs, 23 July 2026**, whose core argument (the two
> lower bounds, the universal/non-universal case split, and the
> separate $K_2$ case) is the same as the one reproduced here
> (<https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/>).
> The proof in this repository, derived independently on
> 12 December 2026, is therefore an **independent reproduction, not
> a first proof**, and must not be cited as one. An earlier version
> of this README incorrectly stated that the conjecture was still
> open with no public proof found; our search had relied on stale
> June 2026 cached copies of the WOWII open/resolved lists and the
> Stubbs record was not indexed by search engines (see the
> correction note in
> `verification/public-solution-search-2026-12-17.md`). What this
> repository adds is the independent reproduction, a complete Lean
> formalisation of the main theorem, computational verification,
> and an equality-case analysis (not formalised). Draft, not
> published.
>
> **状态更正（2026-12-17）。**178 号猜想已**关闭、已证明**：
> WOWII 官网记录 **Austin Stubbs 于 2026 年 7 月 23 日**给出的
> 证明，其核心论证（两下界、universal/非 universal 分情形、
> $K_2$ 单独处理）与本仓库复现的论证相同
> （<https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/>）。
> 本仓库的证明于 2026 年 12 月 12 日独立导出，因此是**独立复现，
> 不是首证**，不得作为首证引用。本 README 早期版本误称该猜想
> 仍开放、未找到公开证明；此前检索依赖 2026 年 6 月的官网
> open/resolved 列表旧缓存，且 Stubbs 的记录未被搜索引擎索引
> （见 `verification/public-solution-search-2026-12-17.md` 的
> 更正说明）。本仓库的增量是独立复现、主定理的完整 Lean
> 形式化、代码验证与等号情形分析（未形式化）。草稿，未发表。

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
  paper draft (LaTeX source and compiled PDF, 10 pages).
  Author: Junyan Huang (黄俊彦), Wenzhou University （温州大学）.
  论文初稿（LaTeX 源码与编译好的 PDF，10 页）；作者：黄俊彦，
  温州大学。
- `verification/` — verification scripts and reports (see below).
  验证脚本与报告（见下）。

## Building the PDF / 编译 PDF

The paper is standard LaTeX (`article` with `amsmath`, `amssymb`,
`amsthm`, `hyperref`, `geometry`). With a local TeX installation:

```sh
cd paper && pdflatex wowii-178-paper.tex && pdflatex wowii-178-paper.tex
```

A compiled PDF (10 pages) is included at `paper/wowii-178-paper.pdf`.
A GitHub Actions workflow (`.github/workflows/build-pdf.yml`) is
also included to rebuild the PDF on push; it has not yet been run,
so treat it as untested.

论文为标准 LaTeX，编译好的 PDF（10 页）在
`paper/wowii-178-paper.pdf`。本地有 TeX 时按上面命令编译两次即可。
仓库附带 GitHub Actions 编译 workflow（尚未实际运行，未验证）。

## Verification status (17 December 2026) / 验证状态（2026-12-17）

- **Prior proof (correction).** Conjecture 178 was already proved
  by Austin Stubbs (23 July 2026) and is recorded as closed,
  proven on the WOWII site
  (<https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/>).
  Our 17 December 2026 public-solution search missed this record:
  the reachable open/resolved list copies dated from June 2026
  (before Stubbs's proof) and the record was not indexed by search
  engines. The search report is retained with a correction note:
  `verification/public-solution-search-2026-12-17.md`. Priority
  for the proof belongs to Stubbs; this repository is an
  independent reproduction plus formalisation and equality-case
  analysis.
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

- **先行证明（更正）。**178 号已由 Austin Stubbs 于 2026 年
  7 月 23 日证明，WOWII 官网标为 closed, proven
  （<https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/>）。
  我们 2026 年 12 月 17 日的公开解检索漏检了这一记录：可达的
  open/resolved 列表副本为 2026 年 6 月抓取（早于 Stubbs 的
  证明），且该记录未被搜索引擎索引。检索报告保留原文并加更正
  说明：`verification/public-solution-search-2026-12-17.md`。
  证明的优先权归 Stubbs；本仓库是独立复现加形式化与等号分析。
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
open conjecture and checking whether it had been publicly solved
(a check that, as corrected above, missed Stubbs's prior proof); exploring and drafting the proof and the equality-case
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
搜寻开放猜想并核查其公开状态（如上更正，该核查漏检了
Stubbs 的先行证明）；探索并起草证明与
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
University of Houston–Downtown, Conjecture 178 (8 August 2005),
recorded there as closed, proven, with proof by Austin Stubbs
(23 July 2026).
<https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/>
(accessed 17 December 2026).
