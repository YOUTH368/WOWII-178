# Verification / 验证

Materials verifying the draft proof in `../paper/wowii-178-paper.tex`,
as of 17 December 2026. / 截至 2026 年 12 月 17 日，对
`../paper/wowii-178-paper.tex` 草稿证明的验证材料。

## Files / 文件

- `public-solution-search-2026-12-17.md` — wide-ranging search for a
  prior public solution, **with a correction note**: the search
  missed the prior proof by Austin Stubbs (23 July 2026), recorded
  as closed, proven on the WOWII site
  (<https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/>),
  because the reachable WOWII list copies were stale June 2026
  caches and the record was not search-indexed. The original
  report is retained for the record; its "no public solution"
  conclusion is superseded. This repository is an independent
  reproduction, not a first proof.
  公开解检索报告，**含更正说明**：检索漏检了 Austin Stubbs
  2026-07-23 的先行证明（官网标 closed, proven），原因是官网
  列表可达副本为 2026 年 6 月旧缓存且记录未被索引。原报告保留，
  其“未发现公开解”结论已被更正。本仓库为独立复现，非首证。
- `code-verification-2026-12-17-round1.py` /
  `code-verification-2026-12-17-round1.md` — independent exact
  computational check (fixed seed, reproducible): all 27,475 labelled
  connected graphs on 2–6 vertices, 3,600 random graphs on 7–14
  vertices, 102 structured examples, 15,983 adversarial
  simulated-annealing evaluations; minimum slack 0, no
  counterexample; lemma constructions checked on 31,177 graphs.
  A sanity check, not a substitute for the proof.
  独立精确代码验证（固定种子可复现）：约 47,160 个图最小松弛恒为
  0、无反例。只是辅助检查，不能替代证明。
- `cross-verification-2026-12-17-round2.md` — independent
  referee-style review of the paper: no gap found in the main proof;
  one skipped step in a sharpness remark identified (and since
  fixed in the paper).
  独立审稿式复核：主证明无漏洞；等号情形一处跳步已指出并修复。
- `formal-verification-2026-12-17-round1.md` /
  `formal-verification-2026-12-17-round2.md` — two rounds of formal
  verification. Round 1 audited the proof chain and compiled
  everything except the `Ls` part; round 2 defined `Ls178`
  concretely, proved the star bound and Lemma 1, and completed the
  main theorem with no interface assumptions.
  两轮形式化验证报告：第一轮审计证明链并编译除 `Ls` 外的全部
  内容；第二轮给出 `Ls178` 具体定义，证明星形界与引理 1，
  主定理无接口假设完成。
- `wowii-178-formal-proof.lean` — **complete Lean formalisation of
  the main theorem** (`conjecture178`), about 950 lines. Compiles
  with Lean 4.37.0 / Mathlib v4.37.0, EXIT 0, no `sorry`, no custom
  axioms; `#print axioms conjecture178` reports only
  `[propext, Classical.choice, Quot.sound]`. Depends on Mathlib:
  reproduce in a Lake project with toolchain
  `leanprover/lean4:v4.37.0` and Mathlib
  `leanprover-community/mathlib4` rev `v4.37.0`, then
  `lake env lean wowii-178-formal-proof.lean`. Scope: the main
  inequality only; the equality-case classification is not
  formalised.
  **主定理的完整 Lean 形式化**（`conjecture178`，约 950 行）。
  Lean 4.37.0 / Mathlib v4.37.0 下编译通过，无 `sorry`、无自定义
  公理，仅标准三公理。依赖 Mathlib，复现需上述 Lake 项目配置。
  范围仅主不等式，等号情形分类未形式化。
