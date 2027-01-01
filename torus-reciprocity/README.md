# 全局函数域上环面互反律的一个构造

[研究台题面](https://www.goldbach.tech/problems/langlands-bridges/?lang=zh&lemma=L-langlands-bridges-v4-torus-global-weil-reciprocity) · [九页 PDF](TorusReciprocity.pdf) · [题面与证明对照](题面.md) · [笔记目录](../README.md)

**部分 Lean 形式化**　[三个工程和核验表](formalization/README.md) · [12 页转移讲义](formalization/output/pdf/Torus-transfer.pdf) · [转移短证](formalization/转移短证.md) · [原题的剩余条件](formalization/几何提升.md)

已证明几何提升的存在性、类模扩张上的代数转移同构、给定相容扩张映射时的特征限制公式，以及另一套函数域模型下的分裂情形。一般环面的连续性与逐处取值仍未接回研究台题面。

**结论概览**　从一个对偶环面取值的魏尔余循环出发，在环面的阿代尔点模有理点上构造一个复特征。它在所有共同非分歧处的整点上同时平凡，并且对每个这样的处、每个不变余特征、每个素元和每个几何 Frobenius 提升给出指定的取值。第 3 节列明采用的经典定理，式 (7) 给出构造。

本文是独立整理的纸笔证明，尚未完成 Lean 形式化或独立同行评审。2027 年 1 月 1 日查阅时，研究台题目标为开放。欢迎检验第 4 节的范数同构，以及第 7、8 节的局部与整体相容性。

## 1　问题、记号与证明主线

给定一元全局函数域 $F/\mathbf F_p$、有限伽罗瓦扩张 $L/F$、字符格 $M=\mathbf Z^n$ 及题面的作用 $a$。设 $Y=\operatorname{Hom}(M,\mathbf Z)$ 为余字符格，$E$ 为 $F$ 的代数闭包，$G=\operatorname{Aut}_F(E)$。题中的 $k$ 是 $\mathbf Q_\ell$ 的代数闭扩域，$p\ne\ell$，$\iota:k\to\mathbf C$ 是域同构。把题目中每个乘法群元素与它的值相认。

记 $W_F$ 为题面集合 $\mathrm{weil}$。给出的 $c$ 关于 $Y$ 是特征，关于 $W_F$ 满足

```math
c(gh,\mu)=c(g,\mu)c(h,\mu\circ a_g).
```

令 $U$ 为作用与余循环在惯性上都平凡的那些处，已知 $U^c$ 有限。目标是在题设逐点定义的群 $A/H$ 上给出一个特征 $\chi$。它须有题设的统一开核，并在全部 $v\in U$ 满足

```math
\chi([\mu(t)_v])=\iota(c(\gamma,\mu)).
 \tag{1}
```

这里 $\mu$ 在分解群下不变，$t$ 为任意局部素元，$\gamma$ 为任意几何弗罗贝尼乌斯提升。下标 $v$ 表示其他分量全取单位元。

**构造的关键。** 先按作用核缩小分裂域，记结果为 $K$，$\Delta=\operatorname{Gal}(K/F)$，$C_K$ 为伊代尔类群。利用相对魏尔群构造一个包含 $C_K$ 的 $\Delta$ 模 $B_0$。对角作用给出范数同构

```math
\mathcal N:(Y\otimes B_0)_\Delta
      \ \xrightarrow{\;\sim\;}\ (Y\otimes B_0)^\Delta .
 \tag{2}
```

题给余循环恰好能在左边取值，阿代尔点模有理点则自然映入右边。逆用一次范数就得到同一个全局特征。再把一个局部提升的范数按陪集求和，直接得到式 (1)。

**证明范围。** 以下为使用经典局部与全局类域论、Tate-Nakayama 定理的数学证明。第 3 节明确列出输入。环面下降、特征构造、全部好处的取值和开核均在下文推导。无需假定 $\iota$ 连续，也无需先给出环面上的自守特征。所有张量积均在 $\mathbf Z$ 上取。秩零时张量群均为零、特征恒为一，第 7 节关于提升与素元的论证仍适用。

## 2　从题面给出的闭包恢复阿代尔点

令 $K$ 是 $L$ 中由 $\operatorname{Gal}(L/F)$ 在 $M$ 上作用的核所固定的域。题设保证该作用良定义。$K/F$ 有限伽罗瓦，$\Delta$ 忠实作用于 $M$。规定左作用和相应的右作用为

```math
s\mu=\mu\circ a_{s^{-1}},\qquad
 \mu\cdot s=s^{-1}\mu=\mu\circ a_s.
```

于是 $Y\otimes D$ 与 $\operatorname{Hom}(M,D)$ 自然同构，$\mu\otimes u$ 对应 $m\mapsto u^{\mu(m)}$。当 $D$ 有 $\Delta$ 作用时，不变量恰为等变同态。用 $M$ 的标准基及对偶基即可逐坐标验证这些断言。

题中的离散赋值环正好给出 $F$ 的各处。有限常数域上的非零常数都是单位，离散赋值环给出非平凡赋值。反过来全局函数域每一处的赋值环都是离散赋值环。对每个 $v$，把题面的完备化大域记为 $\Omega_v$，以免与 $K$ 混淆。由选定的 $W(v)$ 得到 $L$ 上的处 $u$ 和 $K$ 上的处 $w$。题中 $\mathrm{base}(v)$ 就是 $F_v$，$j_v(L)$ 在 $\Omega_v$ 内的闭包为 $L_u$。

每个 $\delta\in D_v$ 保持 $u$，故等距地作用在 $L_u$ 上。该作用的图闭，且由稠密性，$L$ 上图的闭包就是整张图。因此题设 $\mathrm{points}$ 精确表示 $M\to L_u^\times$ 的 $D_v$ 等变同态。这里相乘条件也推出零元映到一。分解群在有限层满射到 $\operatorname{Gal}(L_u/F_v)$，其中固定 $K_w$ 的部分在 $M$ 上平凡，故取值自动属于 $K_w^\times$。反向延用同一嵌入就恢复题设条件。

记 $\Delta_w=\operatorname{Gal}(K_w/F_v)$，$\mathbf I_K$ 为伊代尔群。把一个选定的 $w$ 分量按 $\Delta$ 搬到 $v$ 上方的所有处，所得分量与搬运元选择无关，正因为原分量由 $\Delta_w$ 固定。整性只需检验 $M$ 的一组基。由此得到

```math
A\simeq(Y\otimes\mathbf I_K)^\Delta,\qquad
 H\simeq(Y\otimes K^\times)^\Delta .
 \tag{3}
```

第二式用同样的全局固定域论证。有理点的有限个基坐标仅在有限多处非单位。因而这两个点集确为题设中的子群。由 $Y$ 自由及取不变量的左正合性得到单射

```math
j:A/H\hookrightarrow(Y\otimes C_K)^\Delta,\qquad
 C_K=\mathbf I_K/K^\times.
 \tag{4}
```

这里不需要 $j$ 满射。若 $v\in U$，惯性在 $M$ 上平凡，忠实性说明 $K_w/F_v$ 非分歧。原来较大的 $L_u/F_v$ 可能仍有分歧。

## 3　魏尔群与用到的标准定理

纯不可分扩张上的自同构延拓唯一。因此 $G$ 限制到可分闭包后就是绝对伽罗瓦群，拓扑亦相符。固定一个元素等价于固定它落入可分闭包的某个 $p$ 次幂的迭代。题面 $\mathrm{consts}$ 给出 $E$ 中的 $\overline{\mathbf F}_p$。若 $F$ 的完整常数域为 $\mathbf F_{p^b}$，固定它的 $p$ 次弗罗贝尼乌斯整数幂，其指数必为 $b$ 的倍数。所以题面的集合正是通常的 $W_F$，含正负两种次数。

取魏尔拓扑，使几何核 $G_{\rm geom}$ 开且带原有拓扑。题设连续性和余循环式推出 $c(-,\mu)$ 在每个这样的开陪集都连续，因而在 $W_F$ 上连续，此处值域仍取 $\ell$ 进拓扑。$W_F$ 在 $G$ 中稠密，限制到 $\Delta$ 满射，核是 $W_K$。这些结论也可由常数域伽罗瓦群是 $\widehat{\mathbf Z}$、整数稠密及紧群商映射开直接得到。

**类域论输入 [1,2]。** 以下固定局部素元对应几何弗罗贝尼乌斯的归一化。局部与全局互反分别把 $K_w^\times$、$C_K$ 与对应魏尔群的拓扑阿贝尔化同构。局部单位对应惯性像，局部嵌入全局对应单处伊代尔，局部域扩张的元素包含对应群转移。在函数域情形有相对魏尔群

```math
1\longrightarrow C_K\longrightarrow
 \Pi=W_F/\overline{[W_K,W_K]}
 \longrightarrow \Delta\longrightarrow 1 .
 \tag{5}
```

共轭作用是自然的伽罗瓦作用。此扩张的类 $u$ 是类域论基本类，改用逆互反时相应变号。对任意子群 $J\le\Delta$，有 $H^1(J,C_K)=0$，且 $H^2(J,C_K)$ 为由限制类生成的 $|J|$ 阶循环群。正负号均给出生成元。

**上同调输入 [3]。** Tate-Nakayama 定理给出对每个整数 $i$ 的同构

```math
\widehat H^i(\Delta,Y)\ \xrightarrow{\ \cup u\ }\
 \widehat H^{i+2}(\Delta,Y\otimes C_K).
 \tag{6}
```

其群上同调假设已在上段说明，张量无挠条件由格 $Y$ 自由保证。这里使用有限群的普通 Tate 上同调。

## 4　把相对魏尔群写成一个可取逆范数的模

本节把 $C_K$ 的运算写成加法。选归一化截面 $s\mapsto \widetilde s$，记 $\widetilde s\widetilde t=u(s,t)\widetilde{st}$。设

```math
B_0=C_K\oplus\bigoplus_{s\in\Delta,\ s\ne1}\mathbf Z e_s,
 \qquad e_1=0,\qquad
 s e_t=e_{st}-e_s+u(s,t).
```

在第一项上取原作用。由关系
$u(s,t)+u(st,h)=s u(t,h)+u(s,th)$，
有 $s(t e_h)=(st)e_h$，故这确实是群作用。定义

```math
P:\Pi\longrightarrow B_0,\qquad
 P(z\widetilde s)=z+e_s .
```

直接乘开得 $P(ww')=P(w)+\bar w P(w')$，其中 $\bar w$ 是 $w$ 在 $\Delta$ 中的像，且 $P|_{C_K}$ 是包含。

记 $I$ 为 $\mathbf Z[\Delta]$ 的增广理想。有两条短正合列

```math
0\to C_K\to B_0\xrightarrow{\,e_s\mapsto s-1\,} I\to0,
 \qquad
 0\to I\to\mathbf Z[\Delta]\to\mathbf Z\to0 .
```

第一条的等变性来自 $st-1-(s-1)=s(t-1)$。两列拼接代表 $u$，因为提升 $1$ 后得到差 $s-1$，再提升到 $e_s$，其二阶差 $s e_t-e_{st}+e_s$ 正好是 $u(s,t)$。

与 $Y$ 张量后仍正合。对角模 $Y\otimes\mathbf Z[\Delta]$ 经 $y\otimes s\mapsto s^{-1}y\otimes s$ 化为只在第二因子上平移的诱导模，故 Tate 上同调为零。于是第二列的连接映射是同构。两次连接的复合为式 (6) 的杯积，亦可用上面的二阶差在完全分解中逐项提升来算。因此第一列的连接映射在所有次数也都是同构。长正合列给出

```math
\widehat H^i(\Delta,Y\otimes B_0)=0\qquad(i\in\mathbf Z).
```

取 $i=-1,0$，分别是从余不变量到不变量的范数映射的核与余核，正得式 (2)。具体地 $\mathcal N([b])=\sum_{s\in\Delta}s b$。整个过程没有除以群的阶。

## 5　从余循环到商群特征

在 $W_K$ 上，$c(-,\mu)$ 为连续同态，因为该群对 $M$ 作用平凡。它杀掉闭交换子群。余循环式说明 $c$ 在 $W_F$ 上按式 (5) 下降到 $\Pi$，仍写作 $c$。定义一个双线性配对，第二变量用加法书写，值域用乘法书写。

```math
\langle\mu,z\rangle=c(z,\mu)\quad(z\in C_K),\qquad
 \langle\mu,e_s\rangle=c(\widetilde s,\mu).
```

第一式仅使用 $W_K$ 上的同态，第二式可以在自由部分按基延拓。$c(1,\mu)=1$。故对一切 $w\in\Pi$，

```math
\langle\mu,P(w)\rangle=c(w,\mu).
```

利用 $sP(w)=P(\widetilde s w)-P(\widetilde s)$，可得

```math
\langle\mu,sP(w)\rangle
 =c(\widetilde s w,\mu)c(\widetilde s,\mu)^{-1}
 =c(w,\mu\cdot s)
 =\langle s^{-1}\mu,P(w)\rangle .
```

由于 $P(w)$ 生成 $B_0$，对角作用下配对不变，故得到同态
$\lambda:(Y\otimes B_0)_\Delta\to k^\times$。令 $\jmath$ 为 $C_K\subset B_0$ 诱导的不变量包含。定义

```math
\boxed{\displaystyle
 \chi=\iota^\times\circ\lambda\circ\mathcal N^{-1}
        \circ\jmath\circ j .}
 \tag{7}
```

这是定义在原题群商 $A/H$ 上的一个同态。有理点已在式 (4) 处消掉。以下只计算这个同态的值。

记 $f(x)=\chi([x])$。设 $z\in Y\otimes\mathbf I_K$，$\bar z$ 是其在 $Y\otimes C_K$ 中的像，$Nz=\sum_{s\in\Delta}sz$。由式 (7) 有

```math
f(Nz)=\iota^\times\!\left(\lambda([\bar z])\right).
 \tag{8}
```

右侧将 $\bar z$ 看成 $Y\otimes B_0$ 的元素。这个等式将用于处理同时涉及无限多个好处的开核条件。

## 6　局部范数的两条精确性质

固定 $v$，记 $D=\Delta_w$，$R=\mathcal O_{K_w}$，极大理想为 $\mathfrak p$。置 $V_0=Y\otimes R^\times$，对 $j\ge1$ 置 $V_j=Y\otimes(1+\mathfrak p^j)$。局部范数为 $N_D=\sum_{\delta\in D}\delta$，在坐标中即作乘积。我们证明

```math
\begin{aligned}
 &\text{每个 }r\ge1\text{ 都有某个 } j\ge1
       \text{ 使 } V_j^D\subset N_D V_r,\\
 &K_w/F_v\text{ 非分歧时}\qquad V_0^D=N_D V_0 .
 \end{aligned}
 \tag{9}
```

**主单位上的纠错。** 取 $d\in K_w$ 使 $\operatorname{Tr}(d)=1$，这是有限可分扩张。取 $h\ge0$ 使 $d\in\mathfrak p^{-h}$。令 $j>2h$ 且 $j-h\ge r$。若 $x\in V_j^D$，写成坐标 $1+\xi_i$，取 $z_i=1+d\xi_i$。在模 $\mathfrak p^{2(j-h)}$ 下，乘法的一次项是相加，任意整数幂的一次项是按该整数相乘，负指数同样成立。对 $Y$ 的整矩阵作用记为 $\rho$。由 $x$ 不变得到

```math
\rho(\delta)\delta(\xi)=\xi\pmod{\mathfrak p^{2j}} .
```

因此 $N_D z$ 的一次项为
$\sum_\delta\delta(d)\rho(\delta)\delta(\xi)\equiv\xi$
模 $\mathfrak p^{2(j-h)}$，这里 $2j-h\ge2(j-h)$。故 $x/(N_Dz)\in V_{2(j-h)}^D$。反复纠错，深度按 $j\mapsto2(j-h)$ 趋于无穷。各修正因子的乘积在 $V_r$ 收敛，连续范数给出第一式。

**非分歧时的剩余域。** 此时可令 $h=0$，因为有限域迹满射，提升迹为一的剩余元素后再除以其单位迹即可。因此主单位从第一层起均可提升。设 $q=|\kappa(v)|$，$d_0=|D|$，在 $Y\otimes\overline{\kappa(v)}^\times$ 上令 $\Phi$ 为算术弗罗贝尼乌斯的对角作用。则 $\Phi^{d_0}$ 为逐坐标 $q^{d_0}$ 次幂。给定不变的剩余点 $x$，逐坐标取 $y$ 满足 $y^{q^{d_0}-1}=x$，令 $z=\Phi(y)y^{-1}$。连乘得 $N_Dz=x$，且 $\Phi^{d_0}(z)=z$，所以 $z$ 已在 $\kappa(w)$ 上。将 $z$ 提为单位，再修正主单位误差即得第二式。

## 7　全部素元和全部几何提升

固定 $v\in U$。$F_v$ 是完备离散赋值域，故有素元。题面 $\mathrm{uniform}$ 正是非零的 $t\in F_v$ 生成极大理想的条件。分解群到剩余域绝对伽罗瓦群满射，故存在几何弗罗贝尼乌斯提升。经过 $W(v)$ 约化，题面 $\mathrm{frob}$ 表示 $\gamma^{-1}$ 在剩余域上为 $q_v$ 次幂，其中 $q_v=|\kappa(v)|$。非零代数常数具有有限乘法阶，故均为赋值单位，约化在常数域上单射。因此对每个这样的提升，$\gamma^{-1}(x)=x^{q_v}$ 在全部常数上成立，即 $\gamma\in W_F$。惯性同理落在几何核内。

给定 $\Delta_w$ 不变的 $\mu$ 和任意素元 $t$，局部分量 $m\mapsto t^{\mu(m)}$ 显然等变，别处取一，得到题面要求的 $x\in A$，而且逐坐标唯一。$\Delta_w$ 是由几何弗罗贝尼乌斯 $d$ 生成的循环群，设其阶为 $h=[K_w:F_v]$。取局部魏尔群中代表 $\operatorname{rec}_{F_v}(t)$ 的提升 $\gamma_0$，并记其在 $\Pi$ 中的像为 $b$。其在 $\Delta$ 中的像为 $d$。由局部转移与全局相容性，

```math
b^h=[t_w]\in C_K.
 \tag{10}
```

事实上，局部子群 $W_{K_w}$ 的陪集代表可取 $1,\gamma_0,\ldots,\gamma_0^{h-1}$。转移 $\gamma_0$ 时只有最后一个因子留下 $\gamma_0^h$。按类域论，转移对应把同一个 $t$ 包含进 $K_w^\times$，再映到单处伊代尔类 $[t_w]$。

对 $\Delta/\Delta_w$ 取左陪集代表集 $R$。由 $d\mu=\mu$ 和 $P$ 的余循环式，

```math
\begin{aligned}
 \mathcal N([\mu\otimes P(b)])
 &=\sum_{s\in R}s\left(\mu\otimes\sum_{i=0}^{h-1}d^iP(b)\right)\\
 &=\sum_{s\in R}s(\mu\otimes P(b^h))
 =\sum_{s\in R}s(\mu\otimes[t_w])=\jmath j([x]).
 \end{aligned}
```

最后一步就是式 (3) 中把一个分量搬到所有共轭处。代入式 (7) 得 $f(x)=\iota(c(\gamma_0,\mu))$。任一其他几何提升都可写为 $\gamma_0\eta$，其中 $\eta$ 属于惯性群。由 $v\in U$ 及余循环式，特征值不变。这证明了式 (1) 的全部量词。

## 8　同时控制所有好处的整点和坏处的开邻域

取 $Y$ 的一组基 $\mu_1,\ldots,\mu_n$。式 (7) 中 $\lambda$ 在 $Y\otimes C_K$ 上由有限个连续的 $\ell$ 进特征

```math
\theta_i:C_K\longrightarrow B^\times,\qquad z\longmapsto c(z,\mu_i)
```

决定。这里 $B$ 是题给有限维 $\mathbf Q_\ell$ 子代数。它是域，因为任一非零元素的乘法是有限维空间的单射，因而满射。逆值也可由 $-\mu_i$ 取得。连续性来自 $W_K$ 上的连续性和拓扑阿贝尔化，有限维子空间拓扑就是其有限扩域拓扑。

在每个 $v\in U$ 上方的选定 $w$，局部单位映到惯性像，故全部 $\theta_i$ 在这些单位上平凡。在 $v\notin U$ 上方，局部主单位群是 pro-$p$ 群。取 $B^\times$ 的开 pro-$\ell$ 主单位子群，其原像在局部主单位群中为开子群，该子群的像同时是 pro-$p$ 与 pro-$\ell$ 群，故平凡。取共同深度 $r_v\ge1$，使所选 $w$ 的 $1+\mathfrak p_w^{r_v}$ 被全部 $\theta_i$ 杀掉。

对每个坏处据式 (9) 取 $j_v$。在题面大域 $\Omega_v$ 中取开球 $N_v$，令
$N_v\cap K_w=1+\mathfrak p_w^{j_v}$。这是可行的，因为局部域带子空间拓扑，具体可取以一为中心、严格小于 $|\pi_w|^{j_v-1}$ 的球。好处取 $N_v=\Omega_v$。

若 $x\in A$ 满足题设邻域条件，则其各选定分量在好处属于 $V_0^{\Delta_w}$，在坏处属于 $V_{j_v}^{\Delta_w}$。由式 (9) 逐处取范数原像 $z_w$，好处取在 $V_0$，坏处取在 $V_{r_v}$。在同一 $v$ 上方的其余各处一律填单位，得到 $z\in Y\otimes\mathbf I_K$。在每个选定 $w$，全群范数的非平凡贡献恰来自 $\Delta_w$，故 $Nz=x$。

每个基坐标的伊代尔都落在相应局部单位子群的乘积内。有限支撑元在此乘积中稠密，$\ell$ 进特征连续且在有限支撑元上平凡，故在整个乘积上平凡。于是式 (8) 给出 $f(x)=1$。这里先在 $\ell$ 进值域中得到等式，最后才施加 $\iota$，没有对复数值的无限乘积作任何假设。至此所有结论均已证明。

## 9　核对与文献

**秩一检验。** 若 $M=\mathbf Z$ 且作用平凡，则 $K=F$，$\Delta=1$，$B_0=C_F$，范数为恒等。式 (7) 就是把 $c(-,1)$ 沿几何归一化的互反同构拉回。式 (10) 中 $h=1$，所得为 $c(\gamma,1)$，没有额外逆号或剩余次数因子。

**非分裂情形。** 式 (10) 在未分歧分裂扩张中先出现 $h$ 次幂，随后在第 7 节的陪集求和中，$h$ 项被合并成一个 $P(b^h)$。因此回到原处时只需对 $b$ 取一次余循环值，不需要在复数中选择 $h$ 次根。

**经典输入与可查来源**

[1] John Tate, [Number Theoretic Background](https://ncatlab.org/nlab/files/TateNumberTheory.pdf), 1979, §1。魏尔群、相对魏尔扩张、基本类以及转移与互反的相容性。

[2] Chao Li, [Class field theory](https://www.math.columbia.edu/~chaoli/docs/ClassFieldTheory.html)，魏尔群段、定理 20、21、26 与命题 7、9。使用时将素元归一化统一为几何弗罗贝尼乌斯。另参见 [Class field theory: proofs](https://www.math.columbia.edu/~chaoli/docs/ClassFieldTheory2.html)，定理 5。

[3] J. S. Milne, [Arithmetic Duality Theorems](https://jmilne.org/math/Books/ADTnot.pdf)，第一章定理 0.2。式 (6) 采用其格系数形式。

[4] R. P. Langlands, [Representations of Abelian Algebraic Groups](https://publications.ias.edu/sites/default/files/representations-of-abelian-algebraic-groups_rpl.pdf)，定理 1、2 及证明。用于对照环面、格与转移的约定。本文直接给出所需特征的构造，不把环面互反律本身列作前提。

---

**版本**　题号 `L-langlands-bridges-v4-torus-global-weil-reciprocity`。原题的 statement_sha256 为 `fde3b3c7af8122affe8aa4f75a72ef6e5a4b9287a9ae390d0a6fe06727d29c7b`。
