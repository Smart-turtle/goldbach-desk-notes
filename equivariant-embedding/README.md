# 有限像作用下的等变闭嵌入

[研究台题面](https://www.goldbach.tech/problems/langlands-bridges/?lang=zh&lemma=L-langlands-bridges-v4-equivariant-closed-orbit-realization) · [笔记目录](../README.md)

**结论概览**　按作用像中的不同元素作直和，得到任意足够大维数的等变闭嵌入。这里有两个可能不同的核。块置换的核是原群作用的核，保持每个位置的权不变的元素组成权格作用的核。整个构造还保持根、余根和根向量，并在整系数假设下给出整系数方程。

本文是独立整理的纸笔证明，尚未完成 Lean 形式化或独立同行评审。2027 年 1 月 1 日查阅时，研究台已收录其他贡献者的 Lean 证明。该验收记录归原提交者。

本文对应研究台命题 `Conjectures.LanglandsBridges.V4EquivariantClosedOrbitRealization`，保留原题中 $\Gamma$ 可能无限、作用可能不忠实、$m$ 可严格大于下界等条件。题中的 $\operatorname{pt}$ 同时记录矩阵及其逆，以下多项式均使用这两组坐标。

## 假设与目标

设 $k$ 为代数闭域，$X=\mathbb Z^r$，$G\subseteq \mathrm{GL}_n(k)$ 为子群，$n>0$。对 $t\in(k^\times)^r$ 和 $a\in X$ 记 $\chi_a(t)=\prod_j t_j^{a_j}$。对权列 $w$ 记 $T_w(t)=\operatorname{diag}(\chi_{w_i}(t))$。题中的 $\mathrm{model}(G,w,D)$ 要求下列条件同时成立。

1. 在矩阵及其逆的坐标里，$G$ 的消失理想是素理想，且在可逆矩阵中切出 $G$。只含幺幂元的正规子群必平凡。
2. 权 $w_i$ 生成 $X$。全部 $T_w(t)$ 构成 $G$ 内的一个子群，它在 $G$ 中的中心化子就是自身。
3. 记 $\mathrm{pin}(G,w,a,y)$ 表示 $y$ 是单位元处的非零切向量，且 $y_{ij}\ne 0$ 只可能发生在 $w_i-w_j=a$ 的位置。切向量的多项式判据见第 4 节。有限集 $D$ 恰由以下的 $(a,b')\in X^2$ 组成。要求 $a\ne0$、存在这样的 $y$、$\langle a,b'\rangle=2$，并且有同一个 $x\in G$ 对所有 $t$ 实现

```math
xT_w(t)x^{-1}=T_w\left(\left(t_j/\chi_a(t)^{b'_j}\right)_j\right).
```

给定两个群同态 $\alpha:\Gamma\to\operatorname{Aut}(G)$ 和 $d:\Gamma\to\mathrm{GL}(X)$，其中 $\operatorname{im}\alpha$ 有限。每个 $\alpha_g$ 在两组坐标上均由题设的多项式 $F(g,-)$ 表示，并且

```math
\alpha_g(T_w(t))=T_{(d_{g^{-1}}w_i)_i}(t).
```

对每个 $m\ge n|\operatorname{im}\alpha|$，要在 $\mathrm{GL}_m(k)$ 中构造像群 $H$ 和权列 $W$，使 $\mathrm{model}(H,W,D)$ 成立，且 $\Gamma$ 的作用由坐标置换共轭实现。还要给出环面参数、整系数方程及微分的传递公式。

## 1　指标、权与两个核

记 $L=\operatorname{im}\alpha$，在题设的 $m$ 个位置中选取一个单射 $L\times\{1,\dots,n\}\hookrightarrow\{1,\dots,m\}$，并写 $b(g,i)$ 为 $(\alpha_g,i)$ 的位置，其余位置称为补位。这给出题目的指标等价式。在这些块上令 $\sigma_g b(h,i)=b(gh,i)$，在补位上取恒等。左乘给出群同态，且由 $n>0$，$\sigma_g=1$ 当且仅当 $\alpha_g=1$。

不同整数向量给出不同的特征。只需逐个坐标改变 $t_j$，非零指数差会令某个非常数幂在无限群 $k^\times$ 上恒等于 $1$，与多项式根数有限矛盾。若 $\alpha_g=\alpha_h$，把题设的环面作用用于 $g^{-1},h^{-1}$，得 $\chi_{d_g w_i}=\chi_{d_h w_i}$，故 $d_g w_i=d_h w_i$。这样

```math
W_{b(g,i)}=d_g w_i,\qquad W_{\text{补位}}=0
```

是良定义的。$W_{\sigma_g j}=d_g W_j$。单位块上的权就是 $w_i$，它们生成整个格，因此全部位置的权在 $\sigma_g$ 下不变当且仅当 $d_g=1$。这也验证了新权的整数生成条件。

## 2　轨道直和与像的闭性

定义 $e(x)$ 在 $g$ 块上等于 $\alpha_{g^{-1}}x$，在补位为恒等，各块之间的项为零。逆矩阵用 $x^{-1}$ 的相同公式。相同作用像产生完全相同的块。它是群同态，单位块读回 $x$，故取 $H=e(G)$ 即得 $G\simeq H$。题中所有不在同一有效块内的位置均取单位矩阵相应条目，等变式由

```math
\alpha_{(gh)^{-1}}\alpha_g=\alpha_{h^{-1}}
```

逐块成立，其他位置也因置换保持相等关系而成立。若 $x=T_w(t)$，则每块都是对应权的对角阵，从而 $e(x)=T_W(t)$。逆向只读单位块即可。原有环面元素存在的条件因而传递给 $H$。

为每一块固定一个代表 $g$，单位块取 $1$。记 $P$ 为同时投影两组坐标到单位块的线性投影。记 $B$ 为把小坐标送到大坐标的多项式组，单位块直接抄入，其余各块使用 $F(g^{-1},-)$，块外取单位矩阵的坐标。于是

```math
P B=\mathrm{id},\qquad B(\operatorname{pt} x)=\operatorname{pt} e(x).
```

特别地，每个大坐标都是题设要求的多项式。若 $H$ 上两个多项式的积恒零，沿 $B$ 代入，用 $G$ 的消失理想为素理想，便知其中之一在 $H$ 恒零。

现在给出闭性方程。在大坐标 $z=(Y,Z)$ 上施加

```math
z=B(Pz),\qquad U V=V U=I_n\quad ((U,V)=Pz),\qquad f(Pz)=0\quad(f\in I(G)).
```

它们都在 $H$ 上成立。反过来，第二组先保证小坐标确实是某可逆矩阵及其逆，第三组再用 $G$ 的闭性得到该矩阵属于 $G$，第一组恢复整个大坐标。故满足 $H$ 一切消失式的可逆矩阵必在 $H$。若另有题中的整系数方程和整系数作用坐标，就把第三组改成给定整系数定义式，把 $B$ 改用给定整系数代表，其余方程本身即为整系数。这个论证同时给出 $\mathrm{integral}(H)$。

## 3　正规子群、中心化子和余根

若 $N\triangleleft H$ 中每个 $y$ 满足 $(y-1)^m=0$，在单位块得 $(e^{-1}y-1)^m=0$。在 $n$ 维空间中，幂零算子的像链在到达零以前每一步都严格下降，否则后续像全相等。因此 $(e^{-1}y-1)^n=0$。原群的条件应用于 $e^{-1}N$，得到 $N=1$。

若 $e(x)$ 与每个 $T_W(t)$ 交换，读单位块可知 $x$ 与每个 $T_w(t)$ 交换，故 $x$ 来自原环面，这就给出新环面的中心化条件。对任意 $a,b'$，原题反射公式中环面参数的变换只用到 $a,b'$。因 $e$ 是同构且保持同一参数的环面，存在实现该变换的共轭元在两群中等价。配对条件也完全相同。只余核对根的判定。

## 4　以一次项证明切空间和根向量的双向传递

在双数环 $k[\epsilon]/(\epsilon^2)$ 内写

```math
p_n(t)=(I_n+\epsilon t,I_n-\epsilon t).
```

代入题设的任一多项式，$\epsilon$ 系数恰为 $\mathrm{diff}(f,t)$。称 $t$ 为切向量，若所有在原群上消失的多项式的一次项都为零。大群同理。定义 $A(t)$ 为 $B(p_n(t))$ 中第一组矩阵的 $\epsilon$ 系数。取一次项对方向线性，这给出定义在全部矩阵上的 $k$ 线性映射。单位块为 $t$，块外为零。

若 $t$ 是原群切向量，任一大群消失式经 $B$ 拉回是原群消失式。特别把大矩阵和其逆相乘等于单位阵的方程拉回，得第二组的一次项必为 $-A(t)$。常数项是单位元，故 $B(p_n(t))=p_m(A(t))$，从而 $A(t)$ 是大群切向量。反过来若 $y$ 是大群切向量，沿 $P$ 拉回原群消失式得其单位块 $t$ 为原群切向量。图像方程 $z=B(Pz)$ 取一次项给出 $y=A(t)$。单位块读回也证明非零性双向保持。

以下使用同一条一次项原则。两组多项式在群的所有点上逐坐标相等，则其差是消失式，所以在任意群切向量上一次项相等。由此对任意代表 $g$ 都有

```math
A(t)_{b(g,i),b(g,j)}=\mathrm{diff}\big(F(g^{-1},(\mathrm{true},i,j)),t\big).
```

即使 $g$ 不是定义 $B$ 时挑的代表，等式也成立。

对固定环面参数 $u$，将恒等式
$e(T_w(u)xT_w(u)^{-1})=T_W(u)e(x)T_W(u)^{-1}$
按这条原则取一次项，得到

```math
A(T_w(u)tT_w(u)^{-1})=T_W(u)A(t)T_W(u)^{-1}.
```

若 $t$ 的非零项都满足 $w_i-w_j=a$，左端等于 $\chi_a(u) A(t)$。逐项比较并用特征分离，得 $A(t)$ 的每个非零项满足对应权差为 $a$。反向限制到单位块即可。于是对任意 $a$，包括 $a=0$，有

```math
\mathrm{pin}(H,W,a,y)\ \Longleftrightarrow\
 \exists t,\ \mathrm{pin}(G,w,a,t)\ \land\ y=A(t).
```

结合第 3 节得到根和余根的整套判别，故 $D$ 无需改变，$\mathrm{model}(H,W,D)$ 成立。

最后，令 $t_g$ 的条目为 $\mathrm{diff}(F(g,(\mathrm{true},p,q)),t)$。作用的坐标多项式在单位元取单位元，且在 $G$ 上保逆矩阵关系，故代入 $p_n(t)$ 后得到 $p_n(t_g)$。对第 2 节的等变式取一次项，得到

```math
A(t_g)_{\sigma_g i,\sigma_g j}=A(t)_{ij}.
```

题中最后两个等式均已核对。证明只用消失式与一次项，允许正特征，也无需对作用像的阶做除法。证毕。

---

**版本**　题号 `L-langlands-bridges-v4-equivariant-closed-orbit-realization`。原题的 statement_sha256 为 `8740605c98e556e9c6fd1df993b5ed830a4b7cfd95a5e95ab04663df6b9e036e`。
