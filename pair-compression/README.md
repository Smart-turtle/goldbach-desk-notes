# 加入一条例外行后的双点压缩

[研究台原题 PW3b-8](https://www.goldbach.tech/problems/sample-compression/?lang=zh&lemma=L-sample-compression-one-exception-pairs) · [Lean 源码](https://github.com/Smart-turtle/pair-compression-lean/blob/7f7e771e60d2b53a724fc0f829f6bf7e6c0862eb/PairCompression.lean) · [六项公理检查](axioms.txt) · [有限例子的复核程序](check_examples.py)

**已证明的特例**　设 $X$ 有限，$H$ 是一族从 $X$ 到 $\{0,1\}$ 的标记。若在 $H$ 中加入基准标记 $a$ 以及 $a$ 的全部单点翻转后，所得类的 VC 维至多为 2，则对任意与 $a$ 相差至多三个坐标的标记 $f$，$H\cup\{f\}$ 可以做双点压缩。

双点压缩要求对整个类固定同一张解码表。对任意大小至少为 2 的可实现样本，可以从中选出恰好两个无序的带标签点，使解码结果在全部已观测位置上与样本一致。没有额外比特，允许输出类外函数。[形式定义](https://github.com/Smart-turtle/pair-compression-lean/blob/7f7e771e60d2b53a724fc0f829f6bf7e6c0862eb/PairCompression.lean#L171-L174)

**与原题的区别**　特例限制了 $f$ 的距离，无需再假设加入 $f$ 后的 VC 维至多为 2。原题允许任意距离，但要求加入 $f$ 后的 VC 维至多为 2。后一个问题尚未解决。

## 解码器的构造

把与 $a$ 不同的坐标称为正点，记 $F$ 为 $f$ 的正支撑。令 $C(i,j)$ 是同时在 $i,j$ 为正的旧行集合，$Q(i,j)$ 是这些行的正支撑的交。若没有这样的旧行，取 $Q(i,j)=X$。

在给定正点集内选取使 $|C(i,j)|$ 最小的一对。若某个旧行正点集包含这一对，最小性就能迫使所有同组旧行在给定正点集上取值一致。证明用到加入基准和单点翻转后的三点限制。具体地说，若三点可以全正，三种恰有两个正点的模式中至少缺少一种。否则，连同基准和单点翻转在内，三点会被打散。

若 $F$ 中每个没有旧行同时覆盖的三元组都含有某一固定对 $r,s$，则仅在收到这对正标签时，将初始输出 $Q(r,s)$ 扩大到 $Q(r,s)\cup F$。若一次旧样本因而错报了负点 $k$，改发正点 $r$ 和负点 $k$ 就可恢复原预测。含至多一个正点的样本及新行的混合标签情形也由同一个解码器处理。$|F|\leq 3$ 时没有两个不同的三元组需要协调，故满足这一条件。

## 六条经过 Lean 核验的结论

| 源码 | 作用 |
| --- | --- |
| [constant_on_min_pair](https://github.com/Smart-turtle/pair-compression-lean/blob/7f7e771e60d2b53a724fc0f829f6bf7e6c0862eb/PairCompression.lean#L145) | 最小行集中的旧行在指定正点集上逐点一致。 |
| [pair_transfer](https://github.com/Smart-turtle/pair-compression-lean/blob/7f7e771e60d2b53a724fc0f829f6bf7e6c0862eb/PairCompression.lean#L215) | 将正点、负点上的覆盖条件转为无序带标签双点解码器。 |
| [one_pair_repair](https://github.com/Smart-turtle/pair-compression-lean/blob/7f7e771e60d2b53a724fc0f829f6bf7e6c0862eb/PairCompression.lean#L393) | 若指定正点对覆盖所有需要修补的正点集，则可加入新行。 |
| [common_pair](https://github.com/Smart-turtle/pair-compression-lean/blob/7f7e771e60d2b53a724fc0f829f6bf7e6c0862eb/PairCompression.lean#L430) | 用未覆盖三元组的公共对给出可检验的充分条件。 |
| [short_exception](https://github.com/Smart-turtle/pair-compression-lean/blob/7f7e771e60d2b53a724fc0f829f6bf7e6c0862eb/PairCompression.lean#L445) | 与基准相差至多三个坐标时，双点压缩成立。 |
| [many_repairs](https://github.com/Smart-turtle/pair-compression-lean/blob/7f7e771e60d2b53a724fc0f829f6bf7e6c0862eb/PairCompression.lean#L554) | 在 [Marking](https://github.com/Smart-turtle/pair-compression-lean/blob/7f7e771e60d2b53a724fc0f829f6bf7e6c0862eb/PairCompression.lean#L543) 的显式条件下可同时修补多对。未假设这些条件总能成立。 |

## 两个有限例子

这两项是对候选构造的反例。它们不反驳 PW3b-8。以下均以全零行为基准，以全一行为新行，坐标从 0 开始。程序直接枚举全部三点投影和全部待检选择，无需 SAT 求解器。

### 四点上不能总靠更换基准

取旧行 `0000 1000 0100 1100 0010 1010 1110 0101 0011`。旧行满足基准条件，加入新行后仍然没有打散三点。然而穷举 16 个可能的基准，逐个补入基准及其全部单点翻转，每次都有三点被打散。

### 七点上给定的最小行不能总用来分组

取旧行 `1110000 0111100 1001010 0011010 0001101 0011101 1100011 0000111 1000111`。两项 VC 条件均满足。选择正支撑最小的行之一 `1110000`，记其正支撑为 $I=\{0,1,2\}$。

考察旧行在三点上能实现全部六种非常值模式的三元组。共有 9 个。试从 $i\notin I$ 向 $j\in I$ 选取若干有向边，要求每个这样的三元组内都有一条选中的边，且对固定的 $i$，所有被选的 $C(i,j)$ 按包含关系成链。

共有 12 条候选边。枚举 $2^{12}=4096$ 种选择，576 种能覆盖全部三元组，其中没有一种同时满足成链条件。此检查只针对所指定的最小行。

## 复核

在本目录运行 `python check_examples.py` 复核有限例子。它们与下列 Lean 核验彼此独立。

```sh
git clone https://github.com/Smart-turtle/pair-compression-lean.git
cd pair-compression-lean
git checkout --detach 7f7e771e60d2b53a724fc0f829f6bf7e6c0862eb
lake update
lake exe cache get
lake env lean --trust=0 -DautoImplicit=false -DrelaxedAutoImplicit=false PairCompression.lean
```

复核使用 Lean 4.36.0，mathlib 固定于 [fc4f59e5](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)。六项公理打印结果只含 `propext`、`Classical.choice`、`Quot.sound`。两例的枚举结果由 Python 复核。

- Lean 文件 SHA-256 为 `1592e6637c61f1c251e9e0888b2f483ce82c3d8ce5bf4820d50e73142ceb82d4`。
- 题号为 `L-sample-compression-one-exception-pairs`。本笔记供研究交流，未作为整题证明提交。
