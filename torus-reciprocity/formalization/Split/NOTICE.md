# 第三方来源

[Geometric.lean](Geometric.lean) 中的非分歧取值证明改写自 [Deicyde/Langlands，IdeleCharacter.lean 第 91–106 行](https://github.com/Deicyde/Langlands/blob/f87adee19535a35624028a8eb037f29617cfff54/Functoriality/ClassField/IdeleCharacter.lean#L91-L106)。

Copyright (c) 2026 The Langlands contributors. All rights reserved. Released under the [Apache License 2.0](LICENSE.Langlands).

改写后使用任意豪斯多夫交换拓扑群作取值群，经由伊代尔类群和拓扑阿贝尔化定义特征。调整乘积顺序后仍以局部算术次数 −1 的提升表示几何 Frobenius。其余上游声明从锁定依赖直接导入。[PrincipalUnits](PrincipalUnits.lean) 和 [ValuedBox](ValuedBox.lean) 来自主包，在此工程下另行重编。

[上游 56 个文件的散列](source-list.json) 对应 [f87adee1](https://github.com/Deicyde/Langlands/tree/f87adee19535a35624028a8eb037f29617cfff54)。[依赖锁文件](lake-manifest.json) 还固定了 [TauCeti](https://github.com/TauCetiProject/TauCeti/tree/cfcbe3fbcc2f79cbc65825f61a23f7f969c61212) 和 [mathlib](https://github.com/leanprover-community/mathlib4/tree/3b556f815b813d7d43e156c4ffc2c07abb413ce0)。
