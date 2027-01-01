# 分裂环面的连续特征

[主索引](../README.md)　·　[合成定理](Split.lean)　·　[公理报告](axioms.txt)　·　[来源和许可](NOTICE.md)

在 Deicyde 的全局函数域模型内，[`split_reciprocity`](Split.lean) 证明了有限秩分裂环面的特征存在性、所有好点上的赋值公式和坏点处的共同开邻域。`split_abstract` 在最后一步用抽象域同构把系数送到另一域，例如复数域。

## 定理的输入和输出

$F$ 是以 $k$ 为**完整常数域**的全局函数域，特征为素数 $p$。有限集 $I$ 是分裂环面的坐标，允许 $I$ 为空。$B$ 是 $\mathbf Q_\ell$ 上的赋范域，$p\ne\ell$。给定 $c:W_F\times\mathbf Z^I\to B^\times$，假设它对第一变量乘法、对第二变量加法都取乘积。对每个 $y$，只要求 $c(-,y)$ 的域值在次数为零的魏尔子群上连续。在好点集合 $U$ 的每一处，假设所有惯性元在每个 $y$ 上都取值 1。

得到单个连续同态 $\psi:C_F^I\to B^\times$，其中 $C_F$ 为伊代尔类群。因此主伊代尔自动落入核。对每个 $v\in U$、每个几何 Frobenius 提升 $\Phi$、每个局部元组 $x_i\in F_v^\times$，若 $\operatorname{ord}_v x_i=y_i$，则

$$
\psi\big(([\iota_v x_i])_{i\in I}\big)=c(\Phi,y).
$$

另外可为每个 $v$ 选取 $F_v$ 中含 1 的开集 $N_v$。如果每个好点的全部坐标赋值为 0，且每个坏点的全部坐标在该处同一 $N_v$ 中，那么这些伊代尔的类组成的元组在核内。这里允许同时有无穷多个好点分量非平凡。若坏点有限，就得到限制直积的开邻域。

## 证明中直接复用的部分

1. [SplitParameter](SplitParameter.lean) 通过次数映射连续且目标离散，把几何子群上的连续性推广为各坐标在整个魏尔群上的连续性。用整数标准基分解任意 $y$。
2. [Geometric](Geometric.lean) 使用 [`reciprocityHomEquiv`](https://github.com/Deicyde/Langlands/blob/f87adee19535a35624028a8eb037f29617cfff54/Functoriality/ClassField/ReciprocityMap.lean#L353-L403)，保留 $\ell$ 进拓扑。给定 $x$，取局部 Weil–Artin 类的代表 $u$，其算术次数是 $n=\operatorname{ord}_v x$。[几何提升](https://github.com/Deicyde/Langlands/blob/f87adee19535a35624028a8eb037f29617cfff54/Functoriality/Weil/Global.lean#L129-L139) 的局部次数为 $-1$，所以 $u\Phi^n$ 属于惯性。全局映射在单处按逆向归一化，给出 $c(\Phi)^n$。用 `HasProd` 的唯一性从每处平凡推到整个伊代尔平凡。
3. [LocalKernel](LocalKernel.lean) 把 [PrincipalUnits](PrincipalUnits.lean) 和 [ValuedBox](ValuedBox.lean) 应用到上游的实际完备化。局部主单位的 $p^m$ 次幂趋于 1，而 $\ell$ 进目标在足够小的邻域内取 $p$ 次幂保持至 1 的距离。结合连续性得到开核，再对有限坐标取交。
4. [Split](Split.lean) 在同一特征上合并两组局部条件。向复系数的最后一步未使用域同构的连续性。

## 对照题面与重放

[上游函数域假设](https://github.com/Deicyde/Langlands/blob/f87adee19535a35624028a8eb037f29617cfff54/Functoriality/FunctionField/Basic.lean#L26-L36) 要求 $k$ 在 $F$ 中相对代数闭。[魏尔群](https://github.com/Deicyde/Langlands/blob/f87adee19535a35624028a8eb037f29617cfff54/Functoriality/Weil/Global.lean#L62-L104) 记录 Galois 元素及其整数次数。[惯性元](https://github.com/Deicyde/Langlands/blob/f87adee19535a35624028a8eb037f29617cfff54/Functoriality/Statement.lean#L40-L42) 通过局部魏尔群和嵌入描述。这些模型与研究台使用的素域、指定赋值延拓、局部图闭包以及具体格仍需作形式化对照。此项目只处理格作用平凡的情形。

在此目录运行

~~~text
lake exe cache get
lake env python replay.py
~~~

工程使用 Lean 4.38.0-rc2。`lake env python replay.py --source` 另行逐个编译锁定的 56 个 Functoriality 源文件。`python replay.py --audit` 只核对已保存的报告。实际验证使用锁定版本的 mathlib 与 TauCeti 缓存，核过 3,929 个相关 TauCeti 文件的版本，未逐一重编该库。56 个 Functoriality 模块与本地文件是逐个编译的。24 项查询中有 7 项还在主包中以另一版本出现。
