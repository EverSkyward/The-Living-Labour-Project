# Contributing to the Living Labour Project · 参与活劳动计划

[Research questions](README.md#research-questions) · [中文指南](#中文指南) · [首批研究问题](README.zh-CN.md#首批研究问题) · [Feedback · 意见与建议](https://github.com/EverSkyward/The-Living-Labour-Project/discussions/categories/意见与建议-feedback)

[Live threads, dependencies and handovers · 接题、依赖与交接](研究任务.md) · [Licensing · 许可边界](LICENSE)

Submit only material you can share under the [applicable terms](LICENSE). Identify third-party quotations or data and their sources separately. Software and Lean: GPL-3.0-only. Original writing and research records: CC BY-SA 4.0. The project logo is excluded.

## Start with one checkable claim

Search **Issues** for the research ID or a key phrase, including closed threads. If there is a relevant thread, reply there. Otherwise open **Issues → New issue**. Use `[LLP-03]` for an existing topic or `[Proposal]` for a new one. The ID groups related work; it does not give anyone exclusive ownership of a question.

For example:

> **[LLP-01] Does a separate payroll line change the result?**  
> In the opening example, dividing profit by wages gives the two rates of surplus value. This works because profit equals surplus value and wages equal the monetary expression of necessary labour here. It does not follow from the existence of payroll records alone. Could someone construct two cases with the same payroll and profit but different necessary labour, and say which assumption changes?

That is a contribution even without a file or a proof. To hand over unfinished work, give the last step you can defend and the first step you cannot.

**A possible review:** “I checked the [three fields of `Return`](Praxis/Measure.lean#L16-L25). They do not include payroll. The original theorem still holds. The proposal asks a new question about a richer record. [The wage identity](Praxis/Living.lean#L35-L48) shows where to start if pay departs from the value of labour-power.”

If a question grows too large, open a linked issue for one part. Name the claim it depends on and say what result would change the original argument. Leave a link back in the first thread so that another person can trace the reasoning in both directions.

## What makes a result reviewable?

| Contribution | Include |
|---|---|
| Text or translation | Author, work, edition, chapter or dated letter, page or stable locator, a short passage and your reading. Identify your own translations. |
| Philosophy | A distinction, the concrete case in which it matters, and a consequence of accepting or rejecting it. |
| Economic argument | The people involved, what they do, the historical conditions, and how one step leads to the next. Mark any premise you introduce. |
| Workplace or historical case | Time span, units, source and limits of the observation. Remove identifying details. Label hypothetical examples as such. |
| Proof or counterexample | Exact claim, definitions, hypotheses, calculation or proof, and what remains true if the claim fails. |
| Reproduction | Revision, environment, command, expected and actual result. For a failure, include the smallest example or first relevant error. |

**Whenever a Chinese translation differs from the original, we follow the original.** Identify the version and the speaker. Give the original and the published translation side by side, with a locator for each. Label your own rendering and explain which inference changes. If the original wording is uncertain, record the variants and the evidence still needed. See [examples from Marx, Engels and Lenin](原本与中译.md).

Distinguish **source, interpretation, assumption, deduction and observation**. For instance, a proof can be correct while the interpretation of one variable is disputed. If reviewing, identify which part you checked, how you checked it and what you would change. Link the affected claims.

For a long thread, summarise the result in a comment with **Checked / Disputed / Next step / Credit**. Link the exact version, passage or calculation you reviewed. If a line of inquiry failed, keep the counterexample or the first unsupported step. People should be able to resume the work without repeating the failure.

**Scope of the reconstruction.** We use mathematical tools freely. We develop the economic argument independently of the economic results of mathematical Marxism, the neoclassical synthesis, neo-Ricardian economics, Sraffa and Laibman. We do not use input–output analysis, including equivalent formulations in equations or code. Show how the activities and social relations under study give rise to each quantity. If a crucial record is missing, state what can still be established, as in [the shift example](从签约到开工.md). If you question a premise, state it explicitly and show where a different choice would change the argument.

## Submit a file

1. Fork the repository and create a branch. For a short note, GitHub’s web editor is enough.
2. For a new research note use `contributions/LLP-03/short-title.md`, replacing the ID and title. For a correction edit the relevant file. Link the earlier work and include your preferred public credit.
3. Open a pull request against the original repository. Link the issue with `Refs #23` (replace `23` with the actual GitHub issue number) and describe the remaining question. A PR can contribute a partial result without closing the whole topic.

Credit the people who posed the question, supplied evidence, found an error or checked the result. If an AI assistant helped, say which parts you verified yourself.

## Check the formal work

- **Numerical replay:** `python3 replay.py` checks both tables and the transaction log using only the standard library. `python3 benchmark.py` separately displays the seven legacy paths. Run `python3 -m unittest discover -s tests` for counterfactuals.
- **Unmodified checkout:** install Git, Python 3.9+ and [elan](https://lean-lang.org/install/). Run `lake exe cache get`, then `python3 verify.py`. This builds the project, checks the pinned versions and axiom dependencies, runs the replay and compares file hashes against the recorded snapshot.
- **Modified proof:** run `lake build` and `python3 replay.py`. Import new modules through [Praxis.lean](Praxis.lean). Name the theorem and explain any changes to its hypotheses. Keep the original statement visible if proposing a weaker claim.
- **Full audit after edits:** classify new public statements in [the review table](新增声明分类.csv). `python3 verify.py --record` rewrites the index, audit log and checksums. Inspect the diff, then run `python3 verify.py` without flags. `python3 replay.py --record` separately regenerates the current CSV and JSONL. An expected hash mismatch after editing is different from a failed proof.

## 中文指南

请只提交有权按[相应许可](LICENSE)公开的成果，单列第三方引文、数据和来源。代码与 Lean 证明按 GPL-3.0-only，原创文稿和研究记录按 CC BY-SA 4.0，标志除外。

### 从一个可以核对的问题开始

先按编号或关键词搜索 **Issues**，包括已关闭的讨论。找到相关讨论就直接回复；没有就选 **Issues → New issue**。标题中用 `[LLP-03]` 标记已有主题，自拟问题则写 `[提案]`。同一题可以有多位研究者独立推进。

例如，下面这段话就能作为一次投稿：

> **[LLP-01] 工资单列会不会改变结论？**  
> 首页的算例里，拿利润除以工资，确实能得到两种剩余价值率。这依赖利润等于剩余价值、工资等于必要劳动的货币表现两个条件。仅凭企业保留了工资记录，推不出这两个条件。谁能构造工资与利润相同、必要劳动量却不同的两个例子，并指出改变了哪个假定？

未完成的研究可以直接交接：写清最后一个有把握的步骤，以及第一个无法确定的步骤。

**一条可能的复核意见：** “我核对了 [`Return` 的三个字段](Praxis/Measure.lean#L16-L25)，其中没有工资明细。原定理依然成立。投稿提出了一个新问题：增加记录后能推出什么？如果要考虑工资偏离劳动力价值，可以从[这个等式](Praxis/Living.lean#L35-L48)接着做。”

大问题可以拆开。另开一条讨论，写明它依赖原题中的哪个判断，得到什么结果会改变原论证。回到原讨论补上新链接，让后来者能沿两个方向追溯。

### 让其他人能复核

| 工作 | 请附上 |
|---|---|
| 原典与翻译 | 作者、篇名、版本、章节或信件日期、页码或稳定定位、必要短引及解释。自译请注明。 |
| 哲学辨析 | 要区分的概念、这个区分发生作用的具体事例，以及接受或否定它会改变什么判断。 |
| 经济论证 | 涉及哪些人、他们做了什么、历史条件、各步之间的中介，以及你新增的前提。 |
| 现实与历史案例 | 观察时段、单位、来源和局限。隐去可识别信息，虚构的例子注明为假设算例。 |
| 证明与反例 | 原命题、定义、假设、计算或证明，以及命题不成立时仍可保留的结论。 |
| 复算 | 版本、环境、命令、预期结果和实际结果。如失败，给出最小例子或首条相关错误。 |

**凡中译本与原本不一致，一律以原本为准。** 请先说明哪一稿、谁的话。并列原文与所引中译，分别标出版本和位置；中译照录，改译另标“自译”，说明哪一步推论会改变。原字未定时，列出异文和仍需查明的依据。参看[马克思、恩格斯、列宁的校读实例](原本与中译.md)。

请区分**原文、解释、假定、推论与观察**。一条推论在数学上成立，其中某个变量的经济含义仍可能有争议。复核者请说明核对了哪一层、怎样核对、建议修改什么，以及影响到哪些后续结论。

讨论较长时，用一条回复归纳**已核对／仍有争议／下一步／署名**，附上所核对的具体版本、段落或算式。走不通的路线也请留下反例或第一个缺乏根据的步骤，让下一位研究者可以从断点出发。

**重构的范围。** 纯数学工具不限。经济论证由本计划独立构建，不采用数理马克思主义、新古典综合派、新李嘉图主义、斯拉法或莱布曼的经济学成果。不使用投入产出分析，包括把同一方法改写成方程或程序。请说明每个量从哪些现实活动和社会关系中取得；缺少关键记录时，写清还能确定什么，参看[停机和补班的例子](从签约到开工.md)。任何人都可以质疑研究前提，请指出具体的前提，以及改变它会影响哪一步论证。

### 怎样提交文件

1. Fork 仓库并建立自己的分支。只写短文时可直接使用 GitHub 网页编辑器。
2. 新研究笔记可放在 `contributions/LLP-03/短标题.md`，按实际编号和标题替换。纠错可直接改原文件。附上前人工作链接和你希望公开使用的署名。
3. 向原仓库提交 Pull Request，用 `Refs #23` 关联讨论（把 `23` 换成实际的 GitHub 工单号），并写明遗留问题。提交阶段性成果不必关闭整项研究。

提出问题、提供材料、发现错误、独立复核都值得署名。使用 AI 辅助时，请写明自己核验了哪些部分。

### 怎样核验数学工作

- **数值复算：** `python3 replay.py` 用标准库核对两张表和支付流水。`python3 benchmark.py` 单独展示七条旧基准路径。运行 `python3 -m unittest discover -s tests` 检查反事实。
- **未修改的副本：** 安装 Git、Python 3.9 或更高版本和 [elan](https://lean-lang.org/install/)，先运行 `lake exe cache get`，再运行 `python3 verify.py`。后者构建工程、核对固定版本和公理依赖、执行复算，并与存档校验值比对。
- **修改证明后：** 运行 `lake build` 和 `python3 replay.py`。新模块应能从 [Praxis.lean](Praxis.lean) 导入。说明定理名称及假设的变化。若建议弱化命题，请保留原命题供比较。
- **修改后做完整审计：** 新增公开命题须在[分类表](新增声明分类.csv)说明主要作用。`python3 verify.py --record` 更新索引、复核记录和校验值。请检查差异，再运行不带参数的 `python3 verify.py`。`python3 replay.py --record` 单独更新新实验的 CSV 和 JSONL。编辑导致的校验值变化与证明失败是两回事。
