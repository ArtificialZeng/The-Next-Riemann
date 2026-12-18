# 猜中一个串和获得整串信息相差多少？

2026-12-18 · 独立证明稿，供审查 · [有限矩阵转换](local-entropy-duality.md) · [线性规划界](local-entropy-bounds.md) · [精确复检](verify_endpoint.py) · [数值输出](endpoint.txt)

设 $M(n,k)$ 是所有 $n$ 位、任意 $k$ 位都独立均匀的分布所能达到的最大单点质量。给定 $0<\delta<1$ ，令 $d=\lceil n\delta\rceil,k=d-1$ 。

**本文给出的结论不需要 09。**

1. 最大单点质量的指数为 $-\log_2 M(n,k)/n\to h(\delta/2)$ 。
2. 令 $G_n$ 是汉明距离至少 $d$ 才连边的图。其 Lovász 数满足 $\log_2\vartheta(G_n)=-\log_2 M(n,k)$ 。
3. 在 $\delta=1/2-1/\pi$ 时，图的最小 Holevo 容量与 Lovász 数的对数每个位置相差至少 $0.0607157652\ldots$ 比特，按极限下界理解。结论亦适用于经典分布的最小 Rényi 二阶熵与最小无穷阶熵之间的差。两侧极值可由不同分布给出。这里使用 [Salmon，定理 1.1](https://arxiv.org/pdf/2610.21263#page=3) 的线性规划指数。若不使用该预印本，由[已给谱界](spectral-smoothing.md)仍有严格正的差距。

[Peled、Yadin 和 Yehudayoff 的问题与定理 1.1](https://arxiv.org/pdf/0801.0059#page=4) 考虑一般偏置，以下只处理公平情形。[Berend 等](https://doi.org/10.1007/s10959-026-01487-4) 研究端点偏置时的精确表达式。下面给出依赖相邻根结构的短证明。查重仍需覆盖其他语言的编码界、离散正交多项式和极值矩问题文献。未据检索空白认定首创。

## 1　相邻根带来的一个对角化

设 $k=2m\le n$ ， $B=\sum _ {j=0}^m\binom nj$ 。有有限界

$$
\boxed{\frac{n+1-2m}{(n+1)\binom nm}\ \le\ M(n,2m)\ \le\ \frac1B.}\tag{1}
$$

**上界。** 取重量不超过 $m$ 的二元字符之和。它在零点为 $B$ ，在任何 $2m$ 阶均匀分布下平方期望为 $B$ 。可先翻转任意比特把目标点移到零，结论成立。

**下界的准备。** 将分布对坐标置换平均，零点质量不变。记重量为 $X$ ， $T\sim\mathrm{Bin}(n,1/2)$ 。交换性下 $2m$ 阶均匀等价于 $X$ 的前 $2m$ 阶矩匹配 $T$ 。这是因为阶乘矩恰给出指定位置全为一的概率，其他模式用容斥恢复。有限线性规划对偶给

$$
M(n,2m)=\min\lbrace \mathbb E P(T):\deg P\le2m,\ P(0)=1,\ P(j)\ge0\quad(1\le j\le n)\rbrace .
$$

原本 $P(0)\ge1$ 可缩放到等号。最小值可取在顶点，因为所有网格权重为正，任意非空次水平集的网格值有界，且网格值决定系数。顶点至少有 $2m$ 个不同的活跃零点，故恰有 $2m$ 个单根并按顺序两两相邻，否则符号为负处会有网格点。取各对中较小的根 $a_i$ ，写 $g(x)=\prod_i(x-a_i)$ 。于是

$$
P(x)=\frac{g(x)g(x-1)}{g(0)g(-1)},\qquad g(0)g(-1)>0.
$$

以下不再限制 $g$ 的根。令

$$
F_x(u)=(1+u)^{n-x}(1-u)^{x+1},\qquad L_i(x)=[u^i] F_x(u).
$$

这些是次数为 $i$ 的多项式（前导项 $(-2)^i/i!$ ）。对任意两个多项式定义

$$
[g,h]=\tfrac12\mathbb E[g(T)h(T-1)+h(T)g(T-1)].
$$

关键计算为

```math
\begin{aligned}
\mathbb E F_T(u) F_{T-1}(v)&=(1-u)(1+v)(1+uv)^n,\\
[F_\cdot(u),F_\cdot(v)]&=(1-uv)(1+uv)^n .
\end{aligned}
```

故 $[L_i,L_j]=\mathbf 1 _ {i=j}D_i$ ，其中 $D_i=\binom ni-\binom n{i-1}$ ，约定负下标二项式为零。只要 $i\le m\le n/2$ 就有 $D_i>0$ ，这个原本含移位的双线性型在该子空间上是真内积。两处端点分别为

$$
L_i(0)=D_i,\qquad L_i(-1)=\binom{n+1}i
 =D_i\thinspace\frac{n+1}{n+1-2i}.
$$

设 $C=\sum _ {i=0}^m D_i=\binom nm$ ， $r=(n+1)/(n+1-2m)$ 。将 $g$ 在此基展开，分别对端点用 Cauchy–Schwarz，

$$
|g(0)|\le\sqrt{C[g,g]},\qquad |g(-1)|\le r\sqrt{C[g,g]}.
$$

故 $\mathbb E P(T)=[g,g]/(g(0)g(-1))\ge1/(rC)$ ，证毕。取 $m=0$ 时也正确。奇数 $k$ 可用相邻的偶数阶夹住，固定 $\delta<1$ 时最终均可用。由二项式指数得到所称极限。

**复检中较强的界。** 设 $R=\sum _ {i=0}^m\binom{n+1}i^2/D_i$ ， $J=\sum _ {i=0}^m\binom{n+1}i$ 。两个端点评价向量的范数分别为 $\sqrt C,\sqrt R$ ，内积为 $J$ 。对两向量各自归一化后，利用两者和的平方，得到 $g(0)g(-1)\le(J+\sqrt{CR})[g,g]/2$ 。此处内积是 $J$ ，不是 $C$ 。程序初版在 $n=2,m=1$ 把内积错误写成 $C$ ，现已移除该错误。式 (1) 的证明无需此增强界。

## 2　图上的精确等价

采用 Lovász 数的标准半正定形式，最大化 $\sum _ {xy}K _ {xy}$ ，约束为 $K\succeq0,\mathrm{Tr}K=1$ 和边上为零。关于等价定义见 [Knuth](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v1i1a1)。记 $\bar G_n$ 为距离在 $[1,d-1]$ 的近距图， $N=2^n$ 。

在 $\bar G_n$ 上将 $K$ 按所有平移平均，约束与目标不变。所得 $K _ {xy}=f(x+y)/N$ ， $f(0)=1$ 。正定性等价于存在概率分布 $P$ 使 $f$ 为其 Fourier 变换。零带正好是 $k$ 阶均匀，目标为 $NP(0)$ ，故 $\vartheta(\bar G_n)=NM(n,k)$ 。顶点传递图的互补乘积为顶点数，这里的特殊情形也可直接看出。对于 $G_n$ 和 $\bar G_n$ 各取最优平移不变解 $f,g$ ，有 $fg=\mathbf 1_0$ ，所以两者对应分布的零点质量乘积至多 $1/N$ 。反向，对近距图的最大零点质量问题取一个最优对偶函数 $P(|x|)$ ，其次数至多 $k$ 且 $P(0)=1$ ，全网格非负，平均为 $M(n,k)$ 。将 $P(|x|)/(NM(n,k))$ 作为概率分布，其 Fourier 变换在所有重量 $>k$ 处为零，于是给远距图一个目标值 $1/M(n,k)$ 的可行解。这里对奇数阶用同样的对偶式即可，无需成对零点。故

$$
\vartheta(G_n)=1/M(n,k).
$$

## 3　二阶熵和最小 Holevo 容量同时越过零阶图界

对于任意 $k$ 阶均匀分布 $P$ ，取 $f(a)=\mathbb E_P(-1)^{a\cdot X}$ 。 $\lvert f\rvert^2$ 为独立副本和的特征函数，故正定、非负、低重量为零。按层相加得 [Delsarte 线性规划](local-entropy-bounds.md) 的可行解，因此

$$
N\sum_xP(x)^2=\sum_a |f(a)|^2\le\mathcal L_2(n,d).
$$

等价地， $H_2(P)=-\log_2\sum_xP(x)^2\ge n-\log_2\mathcal L_2(n,d)$ ，此处下标二表示 Rényi 阶数。

图上也有直接证明。取任意与 $G_n$ 相容的混态族 $\omega_x$ ，即近距支撑正交。令 $A=N^{-1}\sum_x\sqrt{\omega_x}$ 。则 $W _ {xy}=N^{-1}\mathrm{Tr}\sqrt{\omega_x}\sqrt{\omega_y}$ 非负、半正定、迹一、近距为零，故 $N\mathrm{Tr}A^2\le\mathcal L_2(n,d)$ 。对任意密度矩阵 $\sigma$ ，

$$
\min_x\mathrm{Tr}\sqrt{\omega_x}\sqrt\sigma
\le \mathrm{Tr}A\sqrt\sigma
\le \sqrt{\mathcal L_2(n,d)/N}.
$$

于是由 [Mghirbi–Douglas，定义 2.2 和式 (7)](https://arxiv.org/pdf/2610.20775#page=9) 的 Petz–Rényi 信息半径， $\log_2\vartheta _ {1/2}(G_n)\ge n-\log_2\mathcal L_2(n,d)$ 。阶数从 $1/2$ 增至一时信息半径不减，故 $C _ {\min}(G_n)$ 也满足该界。无需使用新预印本的乘法定理。更直接地，在最后一个不等式中取 $\sigma$ 为族平均态，对每个 $x$ 用 $D _ {\rm rel}(\omega_x\Vert\sigma)\ge-2\log_2\mathrm{Tr}\sqrt{\omega_x}\sqrt\sigma$ ，然后对 $x$ 平均并用 Jensen 就得到同一 Holevo 界。

写 $\delta_c=1/2-1/\pi$ 。由 [Salmon，第 2–3 页](https://arxiv.org/pdf/2610.21263#page=3) 给出的 $\mathcal L_2$ 渐近指数 $1/2$ 以及 §1，得到

$$
\liminf_n\frac{C _ {\min}(G_n)-\log_2\vartheta(G_n)}n
\ \ge\ \tfrac12-h(\delta_c/2)=0.06071576522\ldots .
$$

将分子替换为 $\min_P H_2(P)-\min_P H _ \infty(P)$ ，或 $\log_2\vartheta _ {1/2}(G_n)-\log_2\vartheta_0(G_n)$ ，同样成立。 $P$ 取遍 $k$ 阶均匀分布。若只用本项目的谱证明，结合[块矩阵转换](local-entropy-duality.md)与[任意记忆的指数平滑](local-entropy-bounds.md)，至少对 $C _ {\min}$ 仍给出 $1-0.513079381-0.439284235>0.0476$ 的差距。

**尚待检验的强预言。** 增强假说 (M) 将把 $C _ {\min}$ 的差距精确决定为 $h(\delta_c)-h(\delta_c/2)=0.24447622335\ldots$ ，这超过现有下界。它没有预言二阶熵也必须取同一指数。仅从优化单点概率无法推出主问题的结论。

## 4　核验边界

运行 python3 verify_endpoint.py，用标准库有理数枚举 $2\le n\le20$ 全部正偶数 $k\le n$ 的 28,635 组相邻根，验证 (1) 和增强下界，并核验 504 个移位内积恒等式。python-flint 用于数值常数的球算术。结果在 [endpoint.txt](endpoint.txt)。有限检验不承担渐近证明。
