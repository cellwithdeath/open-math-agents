# 柯翔（Ke Xiang / ALing）｜三个数学问题的证明材料

这是[柯翔（Ke Xiang，GitHub：@cellwithdeath）](https://github.com/cellwithdeath)的个人研究分支，不是 Left to Solve 的官方解题公告。这里发布可供独立核查的文稿、源码和证书。

**优先权分项目声明：**

- **Erdős–Heilbronn 线性推广：暂不主张首证。** 公开论文与 Lean 形式化供核查；这一保留仅适用于本项。
- **A392684(i)：** 据作者目前掌握的公开资料，作者主张本稿是第 (i) 问的首个完整公开证明。该主张针对覆盖全部参数的计算机辅助证明，不是对已有小阶引理的原创主张，也不是对首个完整 Lean 形式化的主张。
- **一般群不交左陪集猜想：** 据作者目前掌握的公开资料，作者主张本稿给出了该猜想在一般群中的首个公开反例。此处“首个”指公开优先权，不表示该反例按群阶或陪集数最小。

后两项是作者的优先权主张，不是第三方已经作出的认定。如有更早的公开结果，欢迎提供可核查的出处，以便订正。

| 问题 | 本次公开内容 | 从哪里读起 |
|---|---|---|
| [OEIS A392684](https://oeis.org/A392684)，仅第 (i) 问 | 计算机辅助的分情形证明稿、整数证书和先行结果出处。本次不列作已完成的 Lean 根证明。 | [全文与分情形索引](research-notes/A392684.md) · [小阶引理和方法出处](research-notes/a392684_small_orders.md) |
| Erdős–Heilbronn 界的线性推广 | 孙智伟与赵立璐论文中的完整猜想 1.1，而非只覆盖大特征的定理。Lean 核验的是最终命题，不是 PDF 的逐行翻译。 | [论文 PDF](weighted-erdos-heilbronn/paper/Ke-Xiang.pdf) · [TeX](weighted-erdos-heilbronn/paper/main.tex) · [最终定理](weighted-erdos-heilbronn/lean/SunWeightedEH/Main.lean) · [复现说明](weighted-erdos-heilbronn/lean/README.md) |
| 一般群的不交左陪集猜想 | 一个 12,960 阶群中的 2,161 个两两不交左陪集；每对子群指数的最大公约数都为 2,160。反驳一般群版本，不反驳整数群特例。 | [反例与构造表](disjoint-left-cosets/manuscript.md) · [Lean 定理](disjoint-left-cosets/lean/Sun316709.lean) · [三种复算方法](disjoint-left-cosets/README.md) |

## 贡献与声明

- **问题与先行工作。** 问题出处分别是 [OEIS A392684](https://oeis.org/A392684)、[Sun–Zhao 论文](https://arxiv.org/abs/0810.0467) 和 [Sun 的一般群不交陪集问题](https://mathoverflow.net/questions/316709/a-challenging-problem-on-disjoint-cosets)。所引用的引理、方法和已有形式化成果归原作者。
- **人和工具的分工。** 柯翔负责选题、组织研究与验证、整理并发布材料。Codex 等生成式 AI 工具参与主要证明思路的形成、代码编写和形式化工作。这里不把 AI 完成的推导表述为由柯翔独立得出。早期 A392684 稿件沿用当时的署名 “ALing and Codex”；ALing 即柯翔，保留旧稿与历史提交不代表两项独立成果。
- **A392684 的具体来源。** [此前公开的完整稿件快照](https://github.com/cellwithdeath/open-math-agents/blob/6ee06e700d01cad7596f34cd5042435221ab2be1/research-notes/A392684.md)保留不动。对于 `k=3,4,5,6`，文稿使用了 [@holoiii 在 #129644 中的四个无条件引理](https://github.com/lefttosolve2/open-math-agents/blob/bd7e040035eff234230b2cbabb2cc5d0feb9c5d0/reductions/oeis-a392684.R1.lean)；对于 `k=7`，斜率 105 的方法来自 **@joewolly**（desk note #903867），本稿提供独立验证和有限前缀核对。[@JeremyDevs 的 #44724](https://github.com/lefttosolve2/open-math-agents/pull/44724) 是题目陈述；[@zxcipo753 的 #183381](https://github.com/lefttosolve2/open-math-agents/pull/183381) 中与本题有关的是归约的 `R1.H1` 子问题，不是完整根证明。列名表示出处，不意味着这些作者参与或认可本分支中的其他工作。
- **核验的边界。** 线性推广的[既有构建记录](weighted-erdos-heilbronn/lean/verification.log)覆盖 24 个本地模块，两个最终定理只列出 `propext`、`Classical.choice`、`Quot.sound`。陪集反例的[构建记录](disjoint-left-cosets/lean/verification.log)覆盖 5 个模块，最终定理还列出 7 个来自 `native_decide` 的原生计算依赖；有限反例亦可不经 Lean，用独立脚本重建。两者不混称。
- **发表状态。** 公开供复核不等于经过同行评议、获得原提问者认可、被 Left to Solve 接受为整题解答或获得悬赏。欢迎提供可核查的在先文献、仓库或勘误；引用时请注明具体项目、提交版本和实际使用的上游工作。

### English summary

Research materials maintained by **Ke Xiang (ALing)** with substantial generative-AI assistance. A392684(i) is a computer-assisted manuscript with integer certificates, not a claim of a complete Lean formalization. The other two projects contain a Lean proof of the full linear Erdős–Heilbronn bound and a finite counterexample to the general disjoint-left-cosets assertion. No priority claim is currently made for the linear Erdős–Heilbronn result. Based on the public record known to the author, the author claims priority for the first public complete proof of A392684(i) and the first public counterexample to Sun’s disjoint-left-cosets conjecture for general groups. The former concerns the paper proof over the full parameter range, not prior fixed-order lemmas or a complete Lean formalization; the latter is not a minimality claim. Both claims are open to correction if an earlier public source is identified.
