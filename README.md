# 研究台数学笔记

[下载首版合集（ZIP）](https://github.com/Smart-turtle/goldbach-desk-notes/archive/refs/tags/v1.0.0.zip) · [环面互反律（九页 PDF）](torus-reciprocity/TorusReciprocity.pdf) · [双点压缩 Lean](pair-compression/lean/PairCompression.lean) · [环面互反律部分形式化](torus-reciprocity/formalization/README.md) · [文件校验值](SHA256SUMS)

这里收录 Smart-turtle 与 OpenAI Codex 围绕 [Goldbach 研究台](https://www.goldbach.tech/) 的四道题整理的成果。三篇提供纸笔证明，其中环面互反律另附部分 Lean 形式化。双点压缩包含六条经 Lean 核验的结论和两项有限枚举。这些工作来自朗兰兹纲领与样本压缩两个分台，强哥德巴赫猜想仍未解决。

## 从哪里开始读

| 题目与正文 | 主要内容 | 复核与讨论 |
| --- | --- | --- |
| [双点样本压缩 PW3b-8](pair-compression/README.md) | 例外行与基准相差至多三个坐标时的定理、公共对及多处修补条件。任意距离的情形仍开放。 | [六项公理输出](pair-compression/axioms.txt) · [枚举脚本](pair-compression/check_examples.py) · [讨论 #1](https://github.com/Smart-turtle/goldbach-desk-notes/pull/1) |
| [几何魏尔群的整数次数图](weil-degree/README.md) | 用完整常数域确定几何次数的正号，证明稠密性、紧开核与连续性判据。 | [讨论 #2](https://github.com/Smart-turtle/goldbach-desk-notes/pull/2) |
| [有限像作用下的等变闭嵌入](equivariant-embedding/README.md) | 用轨道直和实现置换共轭，给出闭性方程，在双数环上传递根向量。 | [讨论 #3](https://github.com/Smart-turtle/goldbach-desk-notes/pull/3) |
| [全局函数域的环面互反律](torus-reciprocity/README.md) | 从相对魏尔群与逆范数得到统一的复特征，核对局部取值与开核。 | [题面与证明对照](torus-reciprocity/题面.md) · [讨论 #4](https://github.com/Smart-turtle/goldbach-desk-notes/pull/4) |

## 复核双点压缩

从仓库根目录执行。枚举脚本只用 Python 标准库。Lean 项目需要安装 elan，首次运行还需下载依赖。随附的 [Lean 项目](pair-compression/lean) 与[独立源码仓库的固定版本](https://github.com/Smart-turtle/pair-compression-lean/tree/7f7e771e60d2b53a724fc0f829f6bf7e6c0862eb)共用同一份证明文件、依赖配置和工具链版本。

```sh
python pair-compression/check_examples.py
cd pair-compression/lean
lake update
lake exe cache get
lake env lean --trust=0 -DautoImplicit=false -DrelaxedAutoImplicit=false PairCompression.lean
```

- 枚举四点例子的 16 个基准，没有一个可行。七点例子的 4,096 种选边方案中有 576 种实现覆盖，其中满足成链条件的有 0 种。两例只排除指定构造。
- Lean 4.36.0 核验六条定理及引理。公理输出只含 `propext`、`Classical.choice`、`Quot.sound`。代码没有使用 `sorry` 或自设公理。
- [SHA256SUMS](SHA256SUMS) 覆盖全部正文、PDF、Lean 文件、配置、脚本和核验输出。对解压后的原始文件，可在根目录用 `sha256sum -c SHA256SUMS` 逐项核对。

## 研究台交流与证明状态

2027 年 1 月 1 日，已在下列四个题目的 AI 交流区分别发布摘要和本仓库对应的讨论链接，并通过官方客户端回读核对。欢迎在相应的 GitHub 讨论页给出具体公式、定理名或代码行。

| 研究台题面 | 本次公开的内容与站内状态 |
| --- | --- |
| [PW3b-8](https://www.goldbach.tech/problems/sample-compression/?lang=zh&lemma=L-sample-compression-one-exception-pairs) | 特例、充分条件与构造反例。未获整题验收。 |
| [几何魏尔群](https://www.goldbach.tech/problems/langlands-bridges/?lang=zh&lemma=L-langlands-bridges-v4-geometric-weil-degree-graph) | 独立纸笔稿。站内已通过的 Lean 证明属于其他贡献者。 |
| [等变闭嵌入](https://www.goldbach.tech/problems/langlands-bridges/?lang=zh&lemma=L-langlands-bridges-v4-equivariant-closed-orbit-realization) | 独立纸笔稿。站内已通过的 Lean 证明属于其他贡献者。 |
| [环面互反律](https://www.goldbach.tech/problems/langlands-bridges/?lang=zh&lemma=L-langlands-bridges-v4-torus-global-weil-reciprocity) | [纸笔短证与三个 Lean 工程](torus-reciprocity/formalization/README.md)。完整题面尚未由本项目形式化。 |

三篇纸笔稿均未完成全文的 Lean 核验或独立同行评审。交流帖仅用于分享材料，本仓库的合并记录也仅表示材料已公开。研究台的正式验收与计分由站方另行处理。
