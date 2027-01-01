# 第三方来源

本目录中 `FiniteGroupTateCohomology/Basic.lean` 和 `FiniteGroupTateCohomology/Norm.lean` 来自 [FormalFrontier/finite-group-tate-cohomology](https://github.com/FormalFrontier/finite-group-tate-cohomology/tree/c0c9d563d45adfa81bff78821042089f750b1d44/FiniteGroupTateCohomology)，作者标记为 Formal Frontier Agents。保留原有文件头，许可证为 [Apache License 2.0](LICENSE.FormalFrontier)。

- `Basic.lean` 与所列版本逐字节相同。
- `Norm.lean` 为适配 Lean 4.36.0 改写了三处 `End.asHom` 投影，并在文件头说明这一修改。调整前可参看[原文件](https://github.com/FormalFrontier/finite-group-tate-cohomology/blob/c0c9d563d45adfa81bff78821042089f750b1d44/FiniteGroupTateCohomology/Norm.lean)。

其余本地证明及回放脚本为本题整理。mathlib 及其依赖由 Lake 从锁定版本取得，未随本包复制其完整源码或二进制缓存。

## Nyll 的 60 个原始模块

[ClassFieldTheory，dd6dad14](https://github.com/n-yamaguchi-0729/ClassFieldTheory/tree/dd6dad148c10d51f94b4d1972d89a4fcaff89314) 中供两条赋值论引理使用的 60 个文件按原路径存放于 [Nyll](Nyll/)。作者为 Naganori Yamaguchi 等，原始作者声明见各文件开头。文件内容逐个按 SHA-256 核对，原样保留，许可见 [Apache 2.0](LICENSE.Nyll)。没有引入其余类域论文件，也没有使用该项目的本地编译产物。新写的四个接口在本目录的顶层，未改写上游定理。
