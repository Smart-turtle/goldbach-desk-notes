# 一阶同调的显式转移同构

[主索引](../README.md)　·　[主定理](ClassTransfer.lean)　·　[同构及逆向取值](H1Transfer.lean)　·　[基础报告](axioms.txt)　·　[源码清单](source-list.json)

**结论**　对任意满足下列假设的群扩张，`class_transfer` 构造由经典公式唯一指定的转移同构，`class_character` 构造由全部循环值唯一指定的特征。所用的 $H_1$ 是 mathlib 的 `groupHomology.H1`。代数部分已经接上 CFT 的 Tate–Nakayama 定理。这里没有给特征附加拓扑结论。

## 假设和记号

设 $1\to C\xrightarrow{i} E\xrightarrow{p} G\to1$ 正合，$G$ 有限，$C$ 是加法类模，$Y$ 是带 $G$ 作用的自由整数模。$E$ 可以是无限群。$s_g$ 是截面，$s_gs_h=i(q(g,h))s_{gh}$，扩张在核上的共轭作用为指定作用。$q$ 的上同调类须为基本类。允许 $s_1\ne1$。对应的 Lean 数据是 [Presentation](Parameter.lean)、[Exact](Schreier.lean)、`IsClassModule`、`IsFundamentalClass` 和 `Module.Free`。

在 $Y$ 上沿 $p$ 拉回作用。置 $b(r,u)=i^{-1}(s_ru s_{rp(u)}^{-1})$。主定理给出

$$
T:H_1(E,Y)\xrightarrow{\sim}(C\otimes_{\mathbf Z}Y)^G,\qquad
T[z]=\sum_{u\in\mathrm{supp}(z)}\sum_{r\in G}
 b(r,u)\otimes r z(u).
$$

对任意交换加法群 $D$，设 $c(u,-)$ 加性，满足 $c(uv,y)=c(u,y)+c(v,p(u)^{-1}y)$。那么有唯一同态 $\chi:(C\otimes Y)^G\to D$ 满足

$$
\chi(T[z])=\sum_u c(u,z(u)).
$$

$D$ 不需要可除。证明从给定交叉同态出发，未断言每个特征都能被任意指定的系数群上的参数实现。应用于环面时可取 `Additive kˣ`。张量因子次序与[原构造说明](../原构造与转移.md)一致。

## 从范数到转移

**先取得范数同构。** [CFT 的分裂模张量定理](https://github.com/mathlib-initiative/CFT_clean/blob/79ff3682002c2e8a5af3d399d23bbfef71361397/CFT/RepresentationTheory/Homological/TateCohomology/Nakayama/Theorem.lean#L3079-L3096) 给出 $V=B_q\otimes Y$ 上同调平凡。[CftBridge](CftBridge.lean) 用负一次和零次 Tate 群分别控制范数的核与余核，得到 $N:V_G\simeq V^G$。这个论证没有除以 $|G|$。

**在链上保留误差。** 令 $u_j=i(a_j)s_{t_j}$，在分裂模写 $\beta(u_j)=(a_j,0)+b_{t_j}$。$b_1=(q(1,1),0)$，其余 $b_t$ 对应自由因子基向量。由[作用公式](https://github.com/mathlib-initiative/CFT_clean/blob/79ff3682002c2e8a5af3d399d23bbfef71361397/CFT/RepresentationTheory/Homological/TateCohomology/Nakayama/SplittingModule.lean#L106-L148)，有

$$
r\beta(u_j)=i_B\big(r a_j+q(r,t_j)\big)+b_{rt_j}-b_r.
$$

其中 $i_B:C\to B_q$ 是分裂模的包含映射。将指标 $r$ 右移 $t_j$，得到 [Formula](Formula.lean) 中的精确恒等式

$$
N\left[\sum_j\beta(u_j)\otimes y_j\right]
=(i_B\otimes1)Tz+\sum_r b_r\otimes r\partial z,\qquad
\partial z=\sum_j(t_j^{-1}y_j-y_j).
$$

这里 $Tz$ 也表示在商群之前对任意一链计算的双和。对一循环，误差消失。[Schreier](Schreier.lean) 给出 $b(r,uv)=b(r,u)+b(rp(u),v)$，故该双和消去二边界。

**反向从范数原像提取循环。** 对任意不变张量 $x$，先提升 $(i_B\otimes1)x$ 到 $V_G$，再在 $V$ 取代表。[Spanning](Spanning.lean) 把它写成上述符号之和，其中 $C$ 上的向量 $(a,0)$ 用 $a-q(1,1)$ 和 $t=1$ 表示。若 $G\ne1$，取 $r_0\ne1$，对恒等式两侧投影到 $b_{r_0}$ 坐标，得到 $r_0\partial z=0$。若 $G=1$，边界恒为零。最后用张量后的包含映射单射性得到 $Tz=x$。这一步在 [Onto](Onto.lean) 中完成。

**用一个余循环检测全部同调类。** 对给定 $c$，[WeilPairing](WeilPairing.lean)、[Parameter](Parameter.lean) 和 [Evaluation](Evaluation.lean) 构造不变泛函并验证它和双和相容。因此对任何目标 $D$ 都有 $\chi_c(T[z])=\sum c(u,z(u))$。专取

$$
D=C_1(E,Y)/\operatorname{im}d_2,\qquad
c_*(u,y)=[\mathrm{single}(u,y)].
$$

单个符号未必是循环，所以此处必须先用全体一链。由 [mathlib 的二边界公式](https://github.com/leanprover-community/mathlib4/blob/6c9a0a07bbbce9b0205b16c83a17b8458f4bcdf9/Mathlib/RepresentationTheory/Homological/GroupHomology/LowDegree.lean#L141-L157)，$c_*$ 是交叉同态。若转移为零，则 $z$ 在 $D$ 中为零，正是 [H1π_eq_zero_iff](https://github.com/leanprover-community/mathlib4/blob/6c9a0a07bbbce9b0205b16c83a17b8458f4bcdf9/Mathlib/RepresentationTheory/Homological/GroupHomology/LowDegree.lean#L925-L937) 的判据。这给出单射性。Lean 见 [Universal](Universal.lean)、[H1Pairing](H1Pairing.lean) 与 [H1Transfer](H1Transfer.lean)。

这也给出两种取值计算的一致性。若 $\lambda_c$ 是分裂模泛函，那么 [character_formula](H1Transfer.lean) 证明 $\lambda_c N^{-1}(i_B\otimes1)=\langle c,T^{-1}(-)\rangle$。最后 [ClassTransfer](ClassTransfer.lean) 消去显式的范数同构假设。

## 截面与局部限制

设局部扩张与全局扩张间给定群同态，并使核与商群上的映射都相容。选择陪集代表后，局部转移可以沿陪集求和送入全局不变张量。对任意局部不变张量，沿该映射取全局特征，等于把参数限制到局部扩张后构造的特征。这是给定扩张映射的代数结论。题面的局部嵌入是否满足这些条件，仍需另证。

| 文件 | 经检查的结论 | 公理报告 |
| --- | --- | --- |
| [ChangeSection](ChangeSection.lean) | 换截面引入的项在一循环上抵消 | [4 项](ChangeSection-axioms.txt) |
| [Compare](Compare.lean) | 给定相容扩张映射时，单链求和给出转移的比较公式 | [7 项](Compare-axioms.txt) |
| [Restriction](Restriction.lean) | `pairing_restriction` 给出局部与全局特征的相容性 | [4 项](Restriction-axioms.txt) |
| [FromExtension](FromExtension.lean) | 从 CFT 的拓扑群扩张及其基本类得到代数转移同构 | [7 项](FromExtension-axioms.txt) |

最后一个文件用 [CFT 的扩张分类](https://github.com/mathlib-initiative/CFT_clean/blob/79ff3682002c2e8a5af3d399d23bbfef71361397/CFT/RepresentationTheory/Homological/TateCohomology/ExtensionClassification.lean#L1632) 为有限离散商群选择连续归一化截面。截面的连续性与所构造特征的连续性是两个命题。后者在一般环面情形仍有缺口。

## 可重复检查

工程锁定在 Lean 4.36.0 与 [mathlib 6c9a0a07](https://github.com/leanprover-community/mathlib4/tree/6c9a0a07bbbce9b0205b16c83a17b8458f4bcdf9)。请在本目录中运行以下命令，保留所附的 Lake 锁文件。

~~~text
lake exe cache get
lake env python replay.py
~~~

第一行取得 mathlib 缓存。第二行检查上游文件散列、编译所需依赖，并在临时目录以 `--trust=0` 重编本项目各模块。用 `lake env python replay.py --source` 可逐个重编清单里的上游源文件。`python replay.py --audit` 只检查已保存的公理报告。两个重编模式都沿用锁定的 mathlib 和基础依赖。

代数部分已本地重编 400 个 [CFT_clean](https://github.com/mathlib-initiative/CFT_clean/tree/79ff3682002c2e8a5af3d399d23bbfef71361397) 模块、16 个衔接文件和 [TransferVerify](TransferVerify.lean)。[基础报告](axioms.txt) 有 81 项查询，以上四份报告另有 22 项。共 98 项来自本地声明，5 项来自上游。上游按锁定提交导入，不随包分发编译缓存。这里的 103 项与主目录的 93 项在不同的 mathlib 提交中检查。不能把两份报告当成一次端到端证明。
