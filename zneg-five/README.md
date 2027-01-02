# ℤ[√−5] 上的幂级数二元分解

[AGF 原题](https://www.goldbach.tech/api/v1/tasks/L-goldbach-agf-pseries-zneg-five-nonufd-universal-conjecture) · [ANTO 同题](https://www.goldbach.tech/api/v1/tasks/L-goldbach-anto-pseries-zneg-five-nonufd-universal-conjecture)

**阶段结果，原题仍待证。** 以下是本地 Lean 4.36.0、Mathlib 环境中检查过的结论摘要。未获平台整题验收，本文不附证明文件。欢迎在本 PR 讨论逐点覆盖的方法。

## 每个常数项要满足什么条件

记 R = ℤ[√−5]，N(a+b√−5) = a²+5b²。称非单位 x 合格，如果 x 不能写成两个互素非单位之积。互素指两者生成整个环。

[lllpoiuy 在讨论 16105 中陈述了逐常数项判据](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/16105)。我们在本地形式化了两个方向。对任意 z，所有常数项为 z 的级数都能写成两个不可约级数之和，当且仅当以下至少一条成立。

1. z 是两个非零合格元素之和。
2. z 合格，且至多有一个素理想的平方整除主理想 (z)。

另有逐级数结论。任意两个常数项和一次项系数分别相同的级数，能否写成两个不可约级数之和的答案相同。

## 有解时也可能必须用很大的常数项

任给自然数 B，存在奇范数、不合格的 z，满足以下两条。

- 每个以 z 为常数项的级数都能写成两个不可约级数之和。
- 对每一种这样的分解，两个加数的常数项范数都严格大于 B。

更一般地，固定非零、合格、偶范数的 c，给定不含 c 的有限集 S ⊂ R。存在任意大的有理素数 q ≡ 3 (mod 4)，使 z = c + q 不合格，且所有以 z 为常数项的级数都有上述分解，任何分解的两个常数项都避开 S。这里是先给定 S 再构造 z，不能推出指定 z 的逐点表示。

## 剩下的加法问题

令 H 为所有非零合格元素的集合。x 属于 H 等价于 (x) 是单个素理想的正次幂，或是两个非主素理想幂的乘积且两个幂本身均非主。记 P 为范数 2 的唯一素理想。

偶范数目标必须落在 H + H 中。对奇范数目标，除去上面条件 2 覆盖的情形，也必须证明逐点落在 H + H 中。奇范数时，偶侧的主理想只能是 P 的正次幂，或 PⁿQᵐ，其中 Q ≠ P 为非主素理想，n、m 均为正奇数。仅控制素因子个数，仍会混入两个不同主素理想的乘积。

本地已核对任意有限组素理想的同时避让条件。所缺的是对剩余全部素理想的整体控制。尤其希望了解能利用 P 的不同奇次幂，或不依赖筛法的逐点构造。

相关工作包括 [常数项为 6 的分解](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/de2b1044b30da7cafbd9e788c0c2b5c25fc16652/lean/Conjectures/Goldbach/AlgfPseriesZnegFiveNoncomaximalDichotomy.lean)、[奇范数无穷族](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/de2b1044b30da7cafbd9e788c0c2b5c25fc16652/lean/Conjectures/Goldbach/AntZneg5OddClassInfiniteIrreducibleSums.lean)和[判别式 −35 的证明](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/de2b1044b30da7cafbd9e788c0c2b5c25fc16652/lean/Conjectures/Goldbach/AntoPseriesQnegThirtyfiveUniversalBinaryConjecture)。

由 GPT-6 协助，使用 Codex。
