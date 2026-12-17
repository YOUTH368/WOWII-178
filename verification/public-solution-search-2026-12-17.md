# WOWII Conjecture 178 公开解大范围检索报告

> **更正说明（2026-12-17 晚，实时核查后追加）。**本报告的结论
> “未发现公开解”是**错误的**。UHD 官网
> https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/
> 已将 Conjecture 178 标为 **closed, proven**，证明记录为
> **Austin Stubbs，2026-07-23**，核心论证与我们 2026-12-12 独立
> 导出的证明相同（两下界 + universal/非 universal 分情形 +
> K2 单独处理）。我们的证明是独立复现，**不是首证**，优先权归
> Stubbs。漏检原因：检索时可达的 WOWII open/resolved 列表副本为
> 2026 年 6 月抓取的旧缓存（早于 Stubbs 的证明，178 仍标 O），
> 且官网的证明记录未被搜索引擎索引，编号/公式/姓名关键词检索均
> 无命中。教训：选题核查必须查官网实时版本并核对抓取日期，
> 不能以旧缓存列表为据。以下为原始报告，保留备查，其结论已被
> 本更正取代。

- 检索时间：2026-12-17 晚（Asia/Singapore）
- 对象：Written on the Wall II（DeLaViña, Graffiti.pc）第 178 号猜想（2005-08-08）
  Ls(G)+b(G) ≥ max_v l(v) + max_e |N(e)|，连通简单图 n≥2。
- 结论分级：**未发现公开解**（无公开证明、反例、预印本、形式化条目或在做记录）。
  本检索不能排除未公开、未被索引或私下进行的工作。

## 1. WOWII 官网直查

- 主页 https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html
  抓取于 2026-12-17，页面标注 “Last updated: December 14, 2026”；说明每条记录当前状态，
  证明/推翻/改进者可邮件维护者登记 credit。主页本身不逐条列状态。
- open 列表 http://cms.uhd.edu/faculty/delavinae/research/wowII/open.html
  可达副本抓取于 2026-06-25（约 174 天前，偏旧）：178 号标 **O**（open），原文与
  维护者备注（弱界 λ+t−1）俱在，无解决注记。
- resolved 列表 http://cms.uhd.edu/faculty/delavinae/research/wowII/resolved.htm
  可达副本抓取于 2026-06-27：全文检索 “178.” 无命中，即不在已解决列表中。
- 注意：open/resolved 副本偏旧（2026 年 6 月），主页 12 月 14 日更新说明维护者近期
  更新过目录；邻近编号在 Formal Conjectures 中引用的 register 核查日期为
  2026-12-09/10（见下），均未涉及 178 的解决。

## 2. 编号与公式关键词网页搜索

逐组检索（均无 178 本身的解决记录）：

- `WOWII Conjecture 178 DeLaVina proof`：首命中即 open 列表 178 条目（O）；
  其余为 438b/448a/449、154/165/166、19 等其他编号，以及 Jonas Gebendorfer
  证明目录（2026-12-15 更新，称 12 月 14 日版 WOWII 目录提及其 20 条猜想工作；
  目录页内检索 “WOWII 178” 无命中）。
- `"Written on the Wall II" 178 conjecture leaves bipartite`：open 列表 O 178；
  Formal Conjectures 的 177（proof submitted 2026-11-20, unreviewed）、183
  （proof submitted 2026-11-26, unreviewed, Zenodo doi:10.5281/zenodo.24696228）等邻近编号。
- `"Ls(G) + b(G)" graph conjecture` / `"Ls(G)+b(G)" "maximum of l(v)"`：
  公式片段只命中 open 列表本身（174/176/177/178/179 批次）与邻近编号
  176（已否证）、177、180、182、183、184（已否证）的形式化条目；无 178。
- `"maximum number of leaves" "largest induced bipartite subgraph" conjecture 178`：
  命中 177/180/182/183/184，无 178。
- `GraphConjecture178`、`"WrittenOnTheWallII.GraphConjecture178" OR "conjecture178" Lean`：
  无相关命中（结果为 Ramanujan 图、LeetCode 178、OEIS、W(2,5)≤178、其他 WOWII 编号）。
- `"WOWII 178" proof OR counterexample OR Lean OR preprint`、
  `"WOWII-178" OR "wowii178" OR "WOWII178"`：无相关命中。
- `"178" "Ls(G)" "b(G)" DeLaVina Waller`：仅 open/resolved 列表与无关结果。

### 重要假阳性（已核实排除）

- “Opus 5 #115 WOW 178 FALSE” https://grok-ai-village-news-496089.gitlab.io/articles/opus5-wow-conj178-false-one-hundred-fifteen
  这是**一代 Written on the Wall（WOW，非 WOWII）第 178 号**（Shearer, 1988-10，
  −λ₂ ≤ ν 谱猜想），与 WOWII 178 毫无关系。上传/宣传时须避免混淆。

## 3. 学术源

- arXiv：`site:arxiv.org "Written on the Wall II" 178 OR "Ls(G)" bipartite leaves`
  命中 Conjecture 2 的证明（arXiv:2607.24020）、189 部分进展、329 等，无 178。
- Google Scholar 式检索（DeLaViña–Waller “Spanning Trees with Many Leaves and
  Average Distance”, EJC 15 (2008) #R33）：该文处理 173 等 Ls+b 相关结果与平均距离，
  未声称解决 178；后续引用检索未见 178 解决记录。
- Semantic Scholar / OpenAlex / Crossref 式检索
  （`Semantic Scholar "Written on the Wall II" conjecture 178`、
  `OpenAlex Crossref "Graffiti.pc Conjecture 178"`）：
  命中 40、165、434a/b、434c/444、438b/448a/449、450 等 2026 年预印本，无 178。
- Zenodo：`site:zenodo.org "Written on the Wall II" 178 conjecture`
  命中 194、198a、268/269、319/352/358/359/427、431a/b/c、252、66 等，无 178。
  （2026 年 WOWII 解决预印本大量走 Zenodo，此处无 178 是较强的阴性证据。）

## 4. 代码与开放问题站

- GitHub 网页搜索 `site:github.com WOWII 178 OR GraphConjecture178 OR "conjecture178"`：
  无相关命中（仅 formal-conjectures 其他 issue 与无关仓库）。
- Formal Conjectures（google-deepmind）WOWII 目录页
  https://google-deepmind.github.io/formal-conjectures/browse/?collection=Written%20on%20the%20Wall%20II
  2026-12-17 抓取：266 statements / 133 files；页内检索 `GraphConjecture178` 与
  `Conjecture 178` 均无命中——178 尚未被形式化收录。邻近的 176（solved, false）、
  177（open, proof submitted 2026-11-20 unreviewed）、180/182（research open）、
  183（open, proof submitted 2026-11-26 unreviewed）、184（refuted）均已收录，
  说明该批次正被集中处理，但 178 不在其中。
- Left to Solve：`site:lefttosolve.com WOWII OR "Written on the Wall" 178`
  命中 40、133、199 等条目，无 178 条目（与 formal-conjectures 未收录一致，
  因其题目源自该库）。
- TheoremDB 式检索：无 178 条目命中；结果为官网、Formal Conjectures、OpenAlex 其他编号。
- 其他 2026 年 WOWII 动态聚合（Palomar registry、Lemryn、Hexagon、MathWorld
  Maximum Leaf Number / Induced Bipartite Subgraph Number 页）：检索结果中出现的
  编号均非 178（MathWorld 提及 154/155/162/165/166/171、13/17/18/19/24/25 等）。

## 5. 邻近编号状态（区分用，均非 178）

- 176：已否证（barbell/D₇ 反例，Formal Conjectures 标 solved）。
- 177：open；2026-11-20 有证明提交未审（Formal Conjectures 引 register 2026-12-02）。
- 179：open 列表仍 O（本轮未见解决记录）。
- 180、182：research open（Formal Conjectures，2026-12-09 核查 register）。
- 183：open；2026-11-26 证明提交未审，Zenodo 预印本 doi:10.5281/zenodo.24696228。
- 184：已否证（Calzavara，Zenodo doi:10.5281/zenodo.24659187）。
- 174：弱版本已由 DeLaViña–Waller 证明，本身仍标 O。

## 结论

**未发现公开解。** 截至 2026-12-17 晚，WOWII 178 在官网 open 列表仍标 O、
不在 resolved 列表、未被 Formal Conjectures 收录，arXiv/Zenodo/OpenAlex/GitHub/
Left to Solve 均无其证明、反例、预印本、形式化或在做记录；公式与编号多组关键词
只命中原列表与邻近编号。唯一带 “178 FALSE” 字样的记录是一代 WOW 178（Shearer
谱猜想），与本题无关。

保留意见：open/resolved 列表可达副本为 2026 年 6 月抓取，主页 12 月 14 日更新的
逐条状态未能直接读到；邻近编号 register 核查至 12 月 9–10 日未提 178。
检索不能排除未公开、未索引或私下在做的工作，也不能排除维护者已收到但未登记的提交。
就公开记录而言，可以按“尚未被公开解决”上传 GitHub，并在 README 中如实写明
检索日期与上述保留。
