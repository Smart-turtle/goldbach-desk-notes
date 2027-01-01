# 环面互反律的部分形式化与核验表

[12 页 PDF 讲义](output/pdf/Torus-transfer.pdf)　·　[题面和首版证明](https://github.com/Smart-turtle/goldbach-desk-notes/tree/v1.0.0/torus-reciprocity)　·　[按原题量词写成的转移短证](转移短证.md)　·　[原构造与转移的等式](原构造与转移.md)　·　[Lean 入口](Lean/Verify.lean)　·　[公理报告](Lean/axioms.txt)

## 三个工程的核验范围

研究台原题的完整 Lean 证明仍未完成。三个工程各有锁定的版本，不能拼接公理报告来代替原题检查。下表统计 `#print axioms` 的查询次数，包含重用的上游声明与不同工程间的重复查询。

| 工程 | 已核验 | 还需要什么 |
| --- | --- | --- |
| [原题归约](Lean/LiftReduction.lean) | 选取几何 Frobenius 提升。由固定取值条件推出原题。[76 项](Lean/axioms.txt) 与 [17 项](Lean/lift-axioms.txt) | 构造满足 `FixedValueStep` 的全局特征 |
| [代数转移](Nakayama/README.md) | 对类模扩张构造同调转移同构，证明特征限制公式。103 项 | 对照题面实际扩张，证明一般情形的连续性与局部公式 |
| [分裂情形](Split/README.md) | 在 Deicyde 所用模型和假设下得到特征、单处取值及开核。[24 项](Split/axioms.txt) | 比较常数域、魏尔群和局部点的定义，推广到非平凡格作用 |

**最直接的办法是采用 Birkbeck 的转移同构。** 它给出一个具体的、连续的特征。对单处嵌入计算转移，再核对好处的几何 Frobenius 值和坏处的共同开邻域，就能得到题设中的同一个特征。短证沿这条路重写了首版的第 4 至 8 节。若目标是继续形式化首版的范数构造，可走下表中的 Tate–Nakayama 路线。两条路线是替代关系，使用短证时无需先形式化整套分裂模。

**Lean 最新入口**　[几何提升](几何提升.md) 和 [LiftReduction.lean](Lean/LiftReduction.lean) 已经给出任意赋值延拓处的几何 Frobenius，并将原题归约到 `FixedValueStep`。它通过[基础归约](条件归约.md)接回题面。PDF 讲义聚焦数学短证，后续形式化进度以这里的核验表为准。

**代数转移定理**　独立的 [Nakayama 工程](Nakayama/README.md) 将转移、分裂模和 mathlib 的一阶群同调接通，已证明一般类模扩张上的转移同构以及任意目标交换群的取值公式。见 [ClassTransfer](Nakayama/ClassTransfer.lean)。四个补充模块给出换截面不变性、[特征限制公式](Nakayama/Restriction.lean)及[拓扑群扩张上的代数结论](Nakayama/FromExtension.lean)。[基础报告](Nakayama/axioms.txt)和[四份补充报告](Nakayama/README.md#截面与局部限制)共记录 103 项查询。这部分在另一份 mathlib 提交上核验。

**分裂环面**　[Split 工程](Split/README.md) 已将 Deicyde 的函数域互反同构应用于任意有限秩的分裂环面。参见 [Split.lean](Split/Split.lean) 和 [24 项公理报告](Split/axioms.txt)。它从次数零子群上的连续性出发，在 ℓ 进拓扑下得到一个全局特征。该工程单独使用 Lean 4.38.0-rc2。

**当前范围**　短证按数学论文的惯例引用类域论及环面的同调转移。形式化给出了可单独重用的引理，尚未得到研究台完整定理 `Conjectures.LanglandsBridges.V4TorusGlobalWeilReciprocity` 的 Lean 项。下文的“源码已定位”仅表示读过相应源码和声明，不等于本地复编。

## 1　论文中的可用结论

| 原稿中的步骤 | 可以引用的具体证明 | 在本题里如何使用 |
| --- | --- | --- |
| §3　函数域魏尔群阿贝尔化 | [Zywina，推论 3.7](https://arxiv.org/pdf/1110.3779#page=9)，另见 [Tate，§1](https://ncatlab.org/nlab/files/TateNumberTheory.pdf) | 在分裂域 $K$ 上应用，保留取值于整数的次数。推论与前面的完备化结论须区分。 |
| §3　相对魏尔扩张与局部映射 | [Birkbeck，命题 1.0.3 和 1.0.5](https://arxiv.org/pdf/1811.04819v2#page=3) 及 [Tate，§1.6](https://ncatlab.org/nlab/files/TateNumberTheory.pdf) | 选相容的局部延拓。到核上的映射是单处分量取伊代尔类。 |
| §§4–5　构造特征 | [Birkbeck，定理 2.0.1](https://arxiv.org/pdf/1811.04819v2#page=4)、[注 2.0.5 和命题 2.0.8](https://arxiv.org/pdf/1811.04819v2#page=5) | 用 $M$ 作字符格，$Y$ 作对偶格。把余循环与转移的逆像配对，再限制到阿代尔点模有理点。 |
| §§6–7　计算单处取值 | [Birkbeck，命题 2.1.1](https://arxiv.org/pdf/1811.04819v2#page=7) | 取局部陪集代表为几何提升的各次幂。短证式 (C) 给出局部和全局的相容性，式 (E) 给出全部局部点的值。 |
| §8　连续性 | [Birkbeck，命题 2.3.1](https://arxiv.org/pdf/1811.04819v2#page=15) | 先用可除拓扑群 $k^\times$。在特征 $p$ 局部域上用 $p$ 次幂收缩，在 $\ell$ 进主单位群上用 $p$ 次幂保距，推出开核。 |
| 保留首版 §4 的做法 | [Milne，Arithmetic Duality Theorems，I.0.2](https://jmilne.org/math/Books/ADTnot.pdf#page=11) | 结合基本类和两条短正合列对分裂模作维数移位，得到负一次和零次 Tate 群消失。 |

[Langlands 的原始论文](https://publications.ias.edu/sites/default/files/representations-of-abelian-algebraic-groups_rpl.pdf) 和 [de Martino–Opdam 的命题 8](https://arxiv.org/pdf/2410.06346#page=6) 有助于核对环面参数及下降。使用复系数的文献时，不能把题给的抽象域同构当成连续同构。短证明确保留了 $\ell$ 进拓扑。

## 2　已经编译的 Lean 4.36.0 代码

本目录的 [Lean](Lean/) 工程使用研究台当时锁定的 [mathlib fc4f59e5](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)。下列 17 个本地文件共查询 72 个本地声明，另显式查询 Formal Frontier 的两个同构和 mathlib 的两条赋值引理，共 76 项。所有查询结果均包含在 [axioms.txt](Lean/axioms.txt) 中。

| 文件 | 结论 | 仍由上层提供的输入 |
| --- | --- | --- |
| [FrozenReduction](Lean/FrozenReduction.lean) | `frozen_reduction` 从 `ArithmeticStep` 推出冻结命题。冒号后的目标表达式逐字保留 | 必须另证 `ArithmeticStep`，见[精确说明](条件归约.md) |
| [Assembly](Lean/Assembly.lean) | 从每个好处一组代表的坐标赋值公式推出全部素元、全部提升及同一个实际商群复特征 | 一个在有理点平凡的连续特征和 `localInput` |
| [Adelic](Lean/Adelic.lean) | 原题点群与 mathlib 限制直积的乘法同构，单处映射的连续性，题面实际完备域上的共同邻域 | 连续特征和好处整点平凡性。后者在 Assembly 中由零余特征推出 |
| [FrozenPoints](Lean/FrozenPoints.lean) | 按原题的图闭包与整性构造局部子群、阿代尔点群和有理点子群。两个成员判据均为定义等价 | 处集、分裂域、延拓赋值和格作用，无需先识别标准环面 |
| [Uniformizer](Lean/Uniformizer.lean) | 素元在原题闭包中仍生成开单位球。任意不变余特征和任意非零基域闭包元素给出唯一单处点 | 原赋值环为 DVR，延拓赋值限制到原赋值环。单处点本身甚至无需离散性 |
| [FrozenFrob](Lean/FrozenFrob.lean) | 题中每个几何提升均属于题给魏尔集，任意两个提升相差惯性。余循环在好处对所有提升取相同值 | 给定满足题面谓词的提升。存在性另需验证 |
| [ValueRange](Lean/ValueRange.lean) | 离散赋值延拓到任意代数扩张，值群具有阿基米德性质 | 延拓条件，允许无限扩张及纯不可分扩张 |
| [ValuedBox](Lean/ValuedBox.lean) | 赋值拓扑中主单位经 Frobenius 幂趋于 1。任意多坐标的子群也有一个共同开邻域 | 阿基米德值群以及连续的局部特征，无需在源域选范数 |
| [WeilDescent](Lean/WeilDescent.lean) | 从开邻域推广余循环的连续性，消去闭交换子群，作用和扭曲余循环一起下降到拓扑商群 | 分裂域对应的闭正规子群在格上平凡，核为伊代尔类群的算术识别另需类域论 |
| [NormBridge](Lean/NormBridge.lean) | 两个 Tate 群消失当且仅当范数是同构，以及任意线性映射沿范数的唯一下降 | 原稿的具体算术模满足相应消失条件 |
| [Cycle](Lean/Cycle.lean) | 带权进位递推，单符号公式，循环求和消去修正项 | 周期作用及循环的零边界条件 |
| [LocalTransfer](Lean/LocalTransfer.lean) | 用实际群元素构成转移因子，算出次数，证明同次数取值相同和非分歧转移公式 | 几何次数、余循环和惯性平凡性。把相对魏尔群及其同调转移识别为这里的输入还需算术接口 |
| [TransferCompat](Lean/TransferCompat.lean) | 核因子、复合截面、共轭公式、张量转移的局部与全局相容性，以及逆转移的限制 | 陪集分解与核上的单处映射相容。这里只证明显式求和的等式，不预设局部到全局映射单射 |
| [NormTransfer](Lean/NormTransfer.lean) | 核对原构造和转移构造，证明任意链上的差值恰为边界项，一循环上为零 | 分裂模上的交叉同态与核嵌入相容，格的群作用和给定截面 |
| [PrincipalUnits](Lean/PrincipalUnits.lean) | 互异剩余特征下的主单位保距及收敛判别 | $p$ 与 $\ell$ 互异以及主单位条件 |
| [KernelBox](Lean/KernelBox.lean) | 特征 $p$ 的 Frobenius 幂收敛，连续同态在一个共同坐标邻域上平凡 | 有限个诱导给定拓扑的乘法坐标。题面完备域与此处范数域的识别须另证 |
| [RestrictedKernel](Lean/RestrictedKernel.lean) | 在 mathlib 的限制直积拓扑中有限截断收敛，连续特征消去所有单处分量就消去整个点 | 局部群和指定子群，连续性，目标为 Hausdorff 空间。不要求处集可数 |

**直接复用 mathlib。** [Algebraic.lean 第 28 行](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Valuation/Algebraic.lean#L28-L48) 证明代数元的赋值取某个正整数次幂后，恰好等于某个基域元素的赋值。[离散赋值环的分解定理](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/DiscreteValuationRing/Basic.lean#L336-L340) 将基域整元写成单位乘素元幂。由此证明对延拓值群中任意大于 1 的值，取适当正整数次幂后都能写成同一素元的赋值的负整数次幂，得到阿基米德性质。再用 [WithZeroMulInt.lean 第 30 行](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Valued/WithZeroMulInt.lean#L30-L41) 的收敛定理直接处理主单位。这里没有假设代数闭包上的赋值离散。

**上游代码。** [Formal Frontier 的 Basic.lean 第 302–312 行](https://github.com/FormalFrontier/finite-group-tate-cohomology/blob/c0c9d563d45adfa81bff78821042089f750b1d44/FiniteGroupTateCohomology/Basic.lean#L302-L312) 给出了负一次的核和零次的余核描述。其 [Norm.lean](https://github.com/FormalFrontier/finite-group-tate-cohomology/blob/c0c9d563d45adfa81bff78821042089f750b1d44/FiniteGroupTateCohomology/Norm.lean) 为 4.36.0 调整了三处投影，Basic 保持原样。见[来源和许可证](Lean/NOTICE.md)。

### 已经接到原题的赋值论补充

[几何提升的四步证明](几何提升.md) 使用 Nyll 的 60 个原始模块和 mathlib 的有限层 Frobenius。以下 4 个本地文件增加了 14 项本地声明和 3 项上游声明的公理查询。连同主包为 93 项。查询计数不代表 93 个相互独立的数学结论。

| 文件 | 已经证明的内容 |
| --- | --- |
| [FiniteLift](Lean/FiniteLift.lean) | 将整闭包上的算术 Frobenius 同余式推广到整个延拓赋值环 |
| [NormalLift](Lean/NormalLift.lean) | 由紧性得到无限层提升，消去纯不可分部分，验证分解群条件并取逆 |
| [AllLifts](Lean/AllLifts.lean) | 从原题假设推出每一个 DVR 剩余域有限，并证明每处都有题设几何提升 |
| [LiftReduction](Lean/LiftReduction.lean) | 固定由上述定理给出的提升及素元，将 `FixedValueStep` 接回原题 |

[补充入口](Lean/LiftVerify.lean)　·　[补充报告](Lean/lift-axioms.txt)　·　[上游许可和原始提交](Lean/NOTICE.md)

### 本地复核

在有 elan、Git 和 Python 3 的机器上，进入解压后的 `Lean` 目录。也可在 WSL、Linux 或 macOS 中把下面的 python 改为 python3。

```console
lake exe cache get
lake env python replay.py
lake env python replay_lifts.py
```

第一次需要下载依赖。脚本独立生成临时编译产物，按依赖顺序调用 `lean --trust=0`，再对 `Verify.lean` 和 `LiftVerify.lean` 中的每条查询核对依赖。只允许 `propext`、`Classical.choice`、`Quot.sound` 的子集。脚本不会把预编译的本地证明拿来代替重编。mathlib 及其基础依赖沿用锁定版本的标准编译产物。

## 3　GitHub 上进一步可复用的结果

| 工程 | 锁定环境 | 已核验的主结论 |
| --- | --- | --- |
| [主包](Lean/) | Lean 4.36.0，mathlib fc4f59e5 | 原题几何提升，固定值公式至原题的条件归约 |
| [Nakayama](Nakayama/) | Lean 4.36.0，mathlib 6c9a0a07 | 类模扩张的代数转移同构、特征公式与相容扩张下的限制 |
| [Split](Split/) | Lean 4.38.0-rc2，mathlib 3b556f81 | Deicyde 模型中分裂环面的连续特征、单处公式和开核 |

各工程可分别重放。公理查询中有重复声明，不能把三份报告相加解释成独立定理数。

### 函数域全局互反

[Deicyde/Langlands，ReciprocityMap.lean](https://github.com/Deicyde/Langlands/blob/f87adee19535a35624028a8eb037f29617cfff54/Functoriality/ClassField/ReciprocityMap.lean#L353-L403) 的 `reciprocityEquiv` 给出伊代尔类群与魏尔群拓扑阿贝尔化的同构。`reciprocityHomEquiv` 允许任意满足 $T_1$ 的交换拓扑群作系数。[第 223–248 行](https://github.com/Deicyde/Langlands/blob/f87adee19535a35624028a8eb037f29617cfff54/Functoriality/ClassField/ReciprocityMap.lean#L223-L248) 还处理次数、几何 Frobenius 和惯性。其次数以算术提升为正，素元像的次数为 $-1$，与短证的几何次数相反。[IdeleCharacter.lean 第 93–105 行](https://github.com/Deicyde/Langlands/blob/f87adee19535a35624028a8eb037f29617cfff54/Functoriality/ClassField/IdeleCharacter.lean#L91-L106) 还直接证明了复系数非分歧公式，量词覆盖所有几何提升和所有局部元素。其输入为连续的复特征，题设连续性仅在 $\ell$ 进拓扑给出。[Geometric.lean](Split/Geometric.lean) 已应用任意系数同构，并把非分歧公式推广到任意豪斯多夫交换拓扑群。[合成定理](Split/Split.lean) 处理分裂情形的所有坐标。还可在分裂域 $K$ 上用同构来识别相对扩张的核。一般非分裂环面还需要等变性和转移。该提交为 Lean 4.38.0-rc2，和本目录主工程版本不同。

[Nyll，LocalGlobal.lean](https://github.com/n-yamaguchi-0729/ClassFieldTheory/blob/dd6dad148c10d51f94b4d1972d89a4fcaff89314/Nyll/ClassFieldTheory/Theorems/FunctionField/LocalGlobal.lean#L52-L141) 处理有限阿贝尔扩张的单处 Artin 映射、单位和素元。[FiniteReciprocity.lean](https://github.com/n-yamaguchi-0729/ClassFieldTheory/blob/dd6dad148c10d51f94b4d1972d89a4fcaff89314/Nyll/ClassFieldTheory/Theorems/FunctionField/FiniteReciprocity.lean#L75) 给出有限层互反的商群等价。它使用算术 Frobenius，应在全局和局部同时取逆。单靠有限商不能自动恢复魏尔群的整数次数。

### 首版分裂模和 Tate–Nakayama

[mathlib-initiative/CFT_clean 的 Theorem.lean](https://github.com/mathlib-initiative/CFT_clean/blob/79ff3682002c2e8a5af3d399d23bbfef71361397/CFT/RepresentationTheory/Homological/TateCohomology/Nakayama/Theorem.lean#L3079-L3096) 中的 `cohomologicallyTrivial_splittingModule_tensor` 直接给出了分裂模与自由格的张量积上同调平凡。交换张量因子后与首版 §4 对应。输入含类模和基本类条件，还要证明原稿实际相对扩张的余循环代表所需基本类。新证明允许非规范化截面。[TensorSes.lean](https://github.com/mathlib-initiative/CFT_clean/blob/79ff3682002c2e8a5af3d399d23bbfef71361397/CFT/RepresentationTheory/Homological/TateCohomology/Nakayama/TensorSes.lean#L571-L590) 给出了格系数的 Tate–Nakayama 同构。这一历史版本也用 Lean 4.36.0，但 [mathlib 6c9a0a07](https://github.com/leanprover-community/mathlib4/tree/6c9a0a07bbbce9b0205b16c83a17b8458f4bcdf9) 和研究台的提交不同。两个库的 Tate 群定义也要分别对待。

已复编 [CFT_clean](https://github.com/mathlib-initiative/CFT_clean/tree/79ff3682002c2e8a5af3d399d23bbfef71361397) 的 400 个依赖模块。[新证明](Nakayama/README.md) 用非单位元的基向量读出边界以证满射，用一链模二边界的通用交叉同态证单射，得到短证式 (A) 在一般正合类模扩张上的代数形式。

### 伊代尔类群和基本类

全局类域论仓库在 [73e1b3e0](https://github.com/mathlib-initiative/global-class-field-theory/blob/73e1b3e0498c88d5d8172690c6c01c0642482de9/lake-manifest.json) 锁定了上述同一版本的 CFT_clean。其 [ArtinMap.lean 第 388–427 行](https://github.com/mathlib-initiative/global-class-field-theory/blob/73e1b3e0498c88d5d8172690c6c01c0642482de9/GlobalClassFieldTheory/Reciprocity/ArtinMap.lean#L388-L427) 证明了实际伊代尔类群满足类模条件，且典范基本类是生成元。它允许任意有限伽罗瓦扩张。其 [FormationModule/Basic.lean](https://github.com/mathlib-initiative/global-class-field-theory/blob/73e1b3e0498c88d5d8172690c6c01c0642482de9/GlobalClassFieldTheory/FormationModule/Basic.lean#L383-L393) 还构造了全局类形成。[原构造与转移](原构造与转移.md) 给出如何接上分裂模及如何逐项核对转移的证明。

### 局部相对魏尔群

[TauCeti 的 Basic.lean](https://github.com/TauCetiProject/TauCeti/blob/5434c912132b5018c8595730abaa13164a69a990/TauCeti/NumberTheory/ClassFieldTheory/WeilGroup/Relative/Basic.lean#L55-L86) 给出了有限伽罗瓦局部扩张的相对魏尔群。[Reciprocity.lean 第 83–142 行](https://github.com/TauCetiProject/TauCeti/blob/5434c912132b5018c8595730abaa13164a69a990/TauCeti/NumberTheory/ClassFieldTheory/WeilGroup/Relative/Reciprocity.lean#L83-L142) 把核上的取值和域范数联系起来。[Inertia.lean 第 76–84 行](https://github.com/TauCetiProject/TauCeti/blob/5434c912132b5018c8595730abaa13164a69a990/TauCeti/NumberTheory/ClassFieldTheory/WeilGroup/Relative/Inertia.lean#L76-L89) 的 `relativeLocalWeilInertia_eq_map_of_isUnramified` 正好处理短证第四节所需的非分歧惯性群描述。该组文件来自更晚的 TauCeti 源码，与 Deicyde 所锁定的旧快照不同，当前按源码定位计。

### 适用范围检查

[另一个函数域 Artin 构造](https://github.com/mathlib-initiative/global-class-field-theory/blob/3b8f90cfa506b601de43127a657efdbd8dd27420/GlobalClassFieldTheory/FunctionField/ArtinMap.lean#L721-L727) 可辅助核对常数域上的作用。[TauCeti 的相对魏尔群文件](https://github.com/TauCetiProject/TauCeti/blob/5434c912132b5018c8595730abaa13164a69a990/TauCeti/NumberTheory/ClassFieldTheory/Global/WeilGroup/Relative.lean#L77) 该处假设数域，不能只凭文件名移植到全局函数域。

## 4　完整形式化还缺什么

1. 题面上的两个子群、单处点与素元已直接构造。所有选定赋值延拓处的几何提升也已构造。还需与选定库中的环面点建立算术等价。
2. 接上完整常数域、局部分解群、拓扑阿贝尔化的等变与局部相容性，把已经形式化的抽象下降应用于题面的相对魏尔群。
3. 代数转移同构和特征取值已在类模扩张的假设下形式化。已证明给定相容扩张间映射时的局部限制公式。还要为题面的实际相对魏尔扩张构造这些映射，验证基本类和连续性，推导非分歧处的具体取值。
4. 把第 2、3 项产生的连续特征及其局部公式接到 `FixedValueStep`。从这一步到原题的商群、共同邻域及所有好处的量词，已经由 `fixed_reduction` 核验。

本包只整理和验证与该题有关的证明。各仓库的名称归原项目，数学参考文献采用链接和定理号。没有以检索结果代替研究台完整题目的验证。
