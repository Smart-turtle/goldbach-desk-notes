# 函数域几何魏尔群的整数次数图

[研究台题面](https://www.goldbach.tech/problems/langlands-bridges/?lang=zh&lemma=L-langlands-bridges-v4-geometric-weil-degree-graph) · [笔记目录](../README.md)

**结论概览**　以 $F$ 的完整常数域为基准，把几何 Frobenius 的幂次作为第二坐标。所得群在可分闭包的伽罗瓦群中有稠密像，次数映射的核紧且开。几何提升的次数等于相应的留数域次数。对仅在魏尔群上保乘的函数，拉回到次数图后的连续性可以只在几何核上检验。

本文是独立整理的纸笔证明，尚未完成 Lean 形式化或独立同行评审。2027 年 1 月 1 日查阅时，研究台已收录其他贡献者的 Lean 证明。该验收记录归原提交者。

对应研究台命题 `Conjectures.LanglandsBridges.V4GeometricWeilDegreeGraph`。以下使用题面给定的代数闭包和可分闭包。记号 $\mathbb Z$ 按加法书写，作为直积的第二分量时与题面的 $\mathrm{Multiplicative}\,\mathbb Z$ 相同，带离散拓扑。伽罗瓦群取 Krull 拓扑。

**要证的构造。** 设 $k$ 有 $q$ 个元素，$F/k(t)$ 有限，$E$ 为 $F$ 的代数闭包，$S$ 为 $E$ 中的可分闭包，$G=\operatorname{Aut}_F(E)$，$A=\operatorname{Aut}_F(S)$。令

```math
C=\bigcup_{r\ge1}\{x\in E:x^{q^r}=x\},\qquad K=F\cap C.
```

我们将证明 $|K|=q^b$，其中 $b>0$。以 $\Phi:x\mapsto x^{q^b}$ 表示完整常数域 $K$ 的算术 Frobenius 在 $C$ 上的作用。所求的群为

```math
W=\{(\sigma,n)\in A\times\mathbb Z:\ \sigma|_C=\Phi^{-n}\}.
```

负号使几何 Frobenius 具有正次数。下文验证这一式子涉及的对象存在，并逐项证明题目的断言。

**原题中的三个集合条件**　对 $g\in G$ 和 $n\in\mathbb N$，谓词 $\mathrm{deg}(g,n)$ 表示每个 $x\in C$ 都满足 $(gx)^{q^n}=x$。逐点固定 $C$ 的元素组成 $\mathrm{geomKer}$。若 $g$ 或 $g^{-1}$ 满足某个这样的次数条件，则称 $g\in\mathrm{weil}$。

对 $F$ 的离散赋值环 $v$，记 $\mathrm{size}(v)$ 为留数域的基数。所谓 $v$ 的几何提升 $s\in G$，是指存在 $E$ 中限制为 $v$ 的赋值环 $T$，使 $s$ 稳定 $T$，并使所有 $x\in T$ 满足 $(sx)^{\mathrm{size}(v)}-x\in\mathfrak m_T$。

## 1　有限常数域和两个伽罗瓦群

$E$ 中 $X^{q^r}-X$ 的根正好构成 $q^r$ 元域，记为 $k_r$，因为导数是 $-1$，并且根对加、减、乘和非零求逆封闭。$k_r$ 在 $r\mid s$ 时包含于 $k_s$。于是 $C$ 是域，恰为所有在 $k$ 上代数的元素。每个这样的元素在 $F$ 上仍可分，因为其极小多项式整除某个 $X^{q^r}-X$。因此 $C\subset S$，且 $C$ 在两群下稳定。

设 $d=[F:k(t)]$。任取 $K$ 中在 $k$ 上线性无关的有限列 $u_1,\dots,u_m$，它在 $k(t)$ 上仍无关。否则清分母得到 $\sum_i P_i(t)u_i=0$，其中 $P_i\in k[T]$ 不全为零。$t$ 在代数扩张 $K/k$ 上仍超越，逐次幂比较系数即得矛盾。故 $m\le d$，于是 $b=[K:k]$ 满足 $1\le b\le d$，且 $K=k_b$。这就核对了题目中按 $F$ 的子类型取的基数，包括 $k$ 严格小于 $K$ 的情形。

记限制映射为 $R:G\to A$。$E/S$ 纯不可分，故每个 $\sigma\in A$ 向 $E$ 的延拓唯一。具体地，对 $x\in E$，取 $r$ 使 $x^{p^r}\in S$，其中 $p=\operatorname{char}(k)$，令延拓值为 $\sigma(x^{p^r})$ 唯一的 $p^r$ 次根。这样的 $r$ 来自把 $x$ 的不可约多项式写成 $g(X^{p^r})$ 且 $g$ 可分。取共同的 $r$ 即可验证此定义与选择无关、保加乘，且对 $\sigma^{-1}$ 的构造给出逆。$R$ 因而是群同构，也是同胚。事实上，两边恒等元的邻域基是有限集的逐点稳定子。固定 $x$ 等价于固定 $x^{p^r}$，反向只需用 $S\subset E$。

## 2　常数上的作用与稠密性

令 $\rho:A\to\operatorname{Gal}(C/K)$ 为限制。它连续，因有限集的逐点稳定子在限制下原像仍开。对每个 $m\ge1$，$K_m=k_{bm}$，有限域扩张 $K_m/K$ 的群循环，$\Phi$ 在其上阶为 $m$。$\rho(A)$ 在 $K_m$ 上的像的固定域是 $K_m\cap S^A=K_m\cap F=K$，这里用到 $S/F$ 是可分正规扩张。由有限伽罗瓦对应，这个像是整个 $\operatorname{Gal}(K_m/K)$。

$A$ 是紧群。可直接把它写成 $S/F$ 所有有限伽罗瓦子扩张的有限伽罗瓦群的逆极限，因为任意有限个可分元素都落在一个这样的子扩张中，且相容的自同构族能逐元素拼合。因此 $\rho(A)$ 在 Hausdorff 群 $\operatorname{Gal}(C/K)$ 内闭。任意有限组常数同时落在某个 $K_m$ 中，刚证明的有限层满射给出稠密性，故 $\rho$ 满射。特别地，可以选 $\sigma_1\in A$ 使 $\rho(\sigma_1)=\Phi^{-1}$。

群 $\langle\Phi\rangle$ 在 $\operatorname{Gal}(C/K)$ 中稠密，且 $\Phi$ 有无限阶，这两点都由有限层上的阶恰为 $m$ 得到。后面还要用 $\varphi:x\mapsto x^q$ 在 $C$ 上有无限阶，取有限层 $k_m/k$ 即可。它未必逐点固定 $K$，但 $\varphi^b=\Phi$。

## 3　次数图逐项核对

因 $\rho$ 是同态且 $\Phi^n\Phi^m=\Phi^{n+m}$，上式 $W$ 是子群。写 $i(\sigma,n)=\sigma$，$D(\sigma,n)=n$，并把 $D$ 的乘法记号版本记作 $d_W$。乘积拓扑确保两投影连续。若 $i(w)=i(w')$，则 $\Phi^{D(w)-D(w')}=1$，无限阶给出 $D(w)=D(w')$，从而 $w=w'$。取 $w_1=(\sigma_1,1)$ 就有 $D(w_1)=1$。

对任意 $g\in G$ 和自然数 $n$，题中的 $\mathrm{deg}(g,n)$ 恰是 $g|_C=\varphi^{-n}$。因 $g$ 固定 $K=k_b$，$\varphi$ 在 $K$ 上阶为 $b$，必有 $b\mid n$。故 $(Rg,n/b)\in W$。反向若 $i(w)=Rg$ 且 $bD(w)=n$，则 $g|_C=\Phi^{-D(w)}=\varphi^{-n}$。这也包括 $n=0$。将 $D(w)$ 分成非负和负两种，负时取逆，可得

```math
g\in\mathrm{weil}\ \Longleftrightarrow\ Rg\in i(W),\qquad
 g\in\mathrm{geomKer}\ \Longleftrightarrow\ (Rg,0)\in W .
```

每个 $w$ 的提升 $g$ 唯一，等于 $R^{-1}i(w)$。

令 $B=\ker\rho$。$d_W$ 的核是 $B\times\{0\}$，它在 $W$ 中开，因为第二因子离散。它紧，因为 $B$ 是紧群 $A$ 的闭子群。为证 $i(W)$ 稠密，注意它等于 $\rho^{-1}(\langle\Phi\rangle)$。$\rho$ 是从紧群到 Hausdorff 群的连续满同态，因而是商映射。任意开集 $O\subset A$ 有 $\rho^{-1}(\rho(O))=OB$ 开，所以 $\rho(O)$ 开。非空时 $\rho(O)$ 遇到 $\langle\Phi\rangle$，于是 $O$ 遇到 $i(W)$。

给定 $m>0$，取 $U$ 为 $K_m$ 的逐点稳定子。这是 $A$ 的开单位邻域。若 $i(w)\in U$，则 $\Phi^{-D(w)}$ 在 $K_m$ 上平凡，因而 $m\mid D(w)$，这里是整数整除。实际上反向也成立。

## 4　每个离散赋值的留数域和几何符号

令 $v$ 为题中任一赋值环，记极大理想为 $\mathfrak m$，留数域为 $\kappa(v)$。非零常数乘法阶有限，故在乘法赋值下取值为 $1$，常数域 $K$ 因此单射到 $\kappa(v)$。取非零 $\pi\in\mathfrak m$，它不可能在 $k$ 上代数。函数域超越次数为一，$t$ 在 $k(\pi)$ 上代数，从 $F/k(t)$ 有限得 $F/k(\pi)$ 有限。

这里可以直接证明留数域有限。若 $\bar z_1,\ldots,\bar z_s$ 在 $k$ 上线性无关，取环中提升 $z_j$。任何非平凡的 $k(\pi)$ 线性关系清分母后写成 $\sum_j P_j(\pi)z_j=0$。除去所有非零 $P_j$ 的公共最大 $T$ 幂，至少一个常数项非零。模 $\mathfrak m$ 约化得到非平凡 $k$ 线性关系，矛盾。于是

```math
[\kappa(v):k]\le [F:k(\pi)]<\infty,\qquad
 \mathrm{size}(v)=(q^b)^e,\quad e=[\kappa(v):K]\ge1.
```

若 $s\in G$ 是题设的提升，取其见证赋值环 $T$。对 $C$ 中任意非零元素，因其有有限乘法阶，在 $T$ 中也是单位，所以 $C\subset T$ 且 $C\cap\mathfrak m_T=\{0\}$。对 $x\in C$，元素 $(s x)^{\mathrm{size}(v)}-x$ 既在 $C$ 内又由几何条件落入 $\mathfrak m_T$，故为零。这给出 $s|_C=\Phi^{-e}$。于是

```math
w=(Rs,e)\in W,\qquad i(w)=Rs,\qquad
 D(w)>0,\qquad \mathrm{size}(v)=(q^b)^{D(w).\mathrm{toNat}} .
```

这里用的是题目给出的提升，题面并未要求另证每处存在这样的提升。

## 5　连续性判据

给定题设中任意 $r:W\to G$，唯一性迫使 $r=R^{-1}\circ i$。故 $r$ 连续且保乘。它将开子群 $\ker d_W$ 同胚地映到 $\mathrm{geomKer}$，逆由 $g\mapsto(Rg,0)$ 给出。

对任意拓扑群 $H$ 和题设的函数 $a:G\to H$，设 $u=a\circ r$。由于 $r(W)\subset\mathrm{weil}$，受限的保乘条件已足以推出 $u(xy)=u(x)u(y)$。若 $u$ 连续，限制到 $\ker d_W$ 并用上述同胚，便得 $a$ 在 $\mathrm{geomKer}$ 上连续。反过来，若 $a$ 在该子集连续，则 $u$ 在 $\ker d_W$ 上连续。对任意 $w\in W$，在开集 $w\ker d_W$ 上有 $u(y)=u(w)u(w^{-1}y)$。右边是连续映射的复合。这些开集覆盖 $W$，故 $u$ 连续。整个论证没有对 $a$ 在 $\mathrm{weil}$ 之外的取值施加条件，也无需 $H$ 为 Hausdorff。证毕。

---

**版本**　题号 `L-langlands-bridges-v4-geometric-weil-degree-graph`。原题的 statement_sha256 为 `731877cedcfcefdf2339513c1c11c786c82c1594a0cbc522dd8ac486a9472ce8`。
