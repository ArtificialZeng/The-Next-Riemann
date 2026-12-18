# 局部完全均匀的二元分布能留下多大的空球？

2026-12-18 · 供独立复核的证明稿 · [审读提要](../s-tier-arena/deliverables/review-request-covering.md) · [最大单点质量](endpoint-and-entropy.md) · [精确复检](verify_covering.py) · [运行记录](covering.txt)

设 $\mathcal P _ {n,k}$ 为立方体 $\lbrace 0,1\rbrace ^n$ 上任意不超过 $k$ 位均匀独立的概率分布，允许任意实权重， $1\le k\le n$ 。定义

$$
R(n,k)=\max _ {\mu\in\mathcal P _ {n,k}}\max_y\min _ {x\in\mathrm{supp}\mu} d_H(x,y).
$$

若 $R=r$ ，则某个中心到支撑的最近距离为 $r$ ，空的是半径 $r-1$ 的闭球。下面的界涉及支撑集，不要求它为子空间或等权设计。

**定理 1.** 若 $k=2s-1$ 取 $N=n$ ，若 $k=2s$ 取 $N=n-1$ 。记 $\xi=\xi_s(N)$ 为 $[u^s]\thinspace(1+u)^{N-x}(1-u)^x$ 的最小零点。则

$$
\boxed{\lfloor\xi\rfloor-1\ \le R(n,k)\le\lfloor\xi\rfloor.}
$$

在整数网格上至多损失一层。两端均可能取到，见复检。若 $k/n\to\delta\in(0,1)$ ，则

$$
R(n,k)/n\longrightarrow b _ \delta=\tfrac12-\sqrt{(\delta/2)(1-\delta/2)} .
$$

[Bazzi 的论文第 10 节](https://arxiv.org/pdf/1707.00552) 问及线性阶数下任意 $k$ 阶独立分布的覆盖界能否渐近改进。以上结论若复核无误，将排除对该类分布改进首项常数的可能性。文献优先权尚待核查。第 2 部分给出加噪后的两个转变点。

## 1　覆盖界的证明

把中心平移到零并对坐标置换平均。令 $X$ 为重量， $T_n\sim\mathrm{Bin}(n,1/2)$ 。通过匹配阶乘矩和容斥，所需条件等价于

$$
\mathbb E q(X)=\mathbb E q(T_n)\qquad(\deg q\le k).
$$

反向只需在每个重量层内均匀分配。故 $R\ge r$ 当且仅当这些矩可由 $\lbrace r,\ldots,n\rbrace$ 上的概率分布实现。

**连续上界。** 记 $T=T_N$ 。若支撑落在 $[r,n]$ ，对 $\deg g\le s-1$ 测试 $(x-r)g^2$ （奇数阶）或 $(n-x)(x-r)g^2$ （偶数阶）。后者用 $\mathbb E(n-T_n)f(T_n)=(n/2)\mathbb E f(T _ {n-1})$ 。两者均给

$$
r\le\min _ {g\ne0}\frac{\mathbb E T g(T)^2}{\mathbb E g(T)^2}=\xi.
$$

确切地，用归一化的 Krawtchouk 多项式为基，压缩乘法矩阵 $J_s(N)$ 的对角元为 $N/2$ ，相邻 $(j-1,j)$ 项为 $-\sqrt{j(N+1-j)}/2$ ， $1\le j<s$ 。由生成函数求导得到递推 $(N-2x)K_i=(i+1)K _ {i+1}+(N+1-i)K _ {i-1}$ ，且 $\mathbb E K_i(T)^2=\binom Ni$ 。行列式递推说明最小特征值即 $\xi$ 。

**网格上的充分条件。** 先取 $0\le r\le n-k$ 。有限维凸分离说明，可实现性等价于每个次数至多 $k$ 、在 $\lbrace r,\ldots,n\rbrace$ 上非负的多项式在 $T_n$ 下期望非负。将所有网格值之和归一为 1，所得多面体紧，因为网格点至少 $k+1$ 个。每个顶点必须有至少 $k$ 个网格零点，否则有保持活跃约束的非零双向微扰。因此恰有 $k$ 个不同单根。

只需考察在 $r$ 左侧为负的顶点，其他顶点自动通过。第一个根必须是 $r$ 。其后每个开放负区间都不能含网格点，两端必须是相邻整数。偶数阶时最右端根必须是 $n$ 。于是除正因子外，仅有

$$
(x-r)g(x)g(x-1),\qquad (n-x)(x-r)g(x)g(x-1)
$$

分别对应奇、偶数阶， $\deg g=s-1$ 。这里 $g$ 取每对根中较小的那个作根。故若

$$
\mathbb E[(T-r)g(T)g(T-1)]\ge0\qquad (\deg g\le s-1) \tag{1}
$$

对所有实多项式成立，便足够。

**移位内积。** 记 $D_i^N=\binom Ni-\binom N{i-1}$ ， $F_x(u)=(1+u)^{N-x}(1-u)^{x+1}$ ， $L_i(x)=[u^i]F_x(u)$ 。令 $\mathrm{Sym}$ 表示交换 $u,v$ 后与原式取平均。二项式求和给出

```math
\begin{aligned}
\mathrm{Sym}\,\mathbb E F_T(u)F_{T-1}(v)&=(1-uv)(1+uv)^N,\\
\mathrm{Sym}\,\mathbb E T F_T(u)F_{T-1}(v)
&=\tfrac N2(1-uv)(1+uv)^{N-1}(1-u)(1-v).
\end{aligned}
```

第一式系数矩阵为 $\mathrm{diag}(D_i^N)$ ，在 $0\le i<s$ 上正定。用 $L_i/\sqrt{D_i^N}$ 作基，第二式系数对应的矩阵 $\widetilde J$ 具有相同的对角元 $N/2$ ，相邻项为

$$
-\frac{N D _ {j-1}^{N-1}}{2\sqrt{D _ {j-1}^N D_j^N}}
=-\frac12\sqrt{j(N+2-j)}\thinspace\frac{b_j}{\sqrt{b_j^2-1}},
\qquad b_j=N+2-2j.
$$

所以只需 $r\le\lambda _ {\min}(\widetilde J)$ 。

**比较及整数边界。** 若 $N-2s\ge\sqrt N$ ，则 $b_j\ge\sqrt N+4$ 。两矩阵相邻项差的绝对值乘 2 至多为

$$
\frac{\sqrt j}{\sqrt{N+2-j}+\sqrt{N+1-j}}
+\frac{N+2}{2(b_j^2-1)}<1 .
$$

这里用了 $b/\sqrt{b^2-1}-1\le1/(b^2-1)$ 。对称矩阵的范数不超过最大绝对行和，故 $\lambda _ {\min}(\widetilde J)>\xi-1$ 。

要取 $r=\lfloor\xi\rfloor-1$ ，还需核对网格点数。若 $s\ge2$ ，与 $J_s(2s-2)$ 比较，去掉对角元后，相邻项的绝对值随参数增加。最小 Rayleigh 商可取系数同号的向量，故

$$
\xi_s(N)\le (N-2s+2)/2+\xi_s(2s-2)<(N-2s+2)/2+1 .
$$

最后一步因为在参数 $2s-2$ 下， $K_s(0)>0>K_s(1)$ 。而 $n-k=N-2s+1$ ，在本情形所需网格条件成立。若 $s=1$ ，直接用 $\xi=N/2$ 。若 $r\le0$ 无须检查。

剩余情形 $-1\le N-2s<\sqrt N$ 中，若 $N\ge2$ ，

$$
K_s(2)/\binom Ns=\big((N-2s)^2-N\big)/(N(N-1))<0.
$$

故 $\xi<2$ ，下界由 $R\ge0$ 自动成立。 $N=1$ 时 $s=1$ 也直接成立。至此全范围得证。

**首项常数。** 最大绝对行和给出 $\xi\ge N/2-\sqrt{(s-1)(N+2-s)}$ 。在末尾 $\lfloor\sqrt{s}\rfloor$ 个坐标上取常数、其余为零的试探向量给出相同首项。因此 $s\to\infty$ 时 $\xi=N/2-(1+o(1))\sqrt{s(N-s)}$ ，包括 $k\to\infty,\ k=o(n)$ 。另由行和界和取整， $R\ge n/2-\sqrt{kn}-O(1)$ 对全范围成立。

这也能把 [Bazzi 定理 1.5](https://arxiv.org/pdf/1707.00552#page=3) 的下界写成没有加性损失的形式。由于 $s-1\le k/2$ ，当 $s\ge2$ 时 $N+2-s\le n$ ，故 $R\ge n/2-\sqrt{nk/2}-5/2$ 。因此 $nk\ge 73$ 即有 $R\ge n/2-\sqrt{nk}$ ，无需限制 $k$ 的增长速度。 $s=1$ 可直接套用 $\xi=N/2$ 。

**双侧区间与 Bazzi 定理 1.6。** 该定理要求更强的结论。若 $nk\ge73$ ，则存在匹配前 $k$ 阶矩、完全支撑在 $|X-n/2|\le\sqrt{nk}$ 的分布。因此任何在此整数区间上非正的次数至多 $k$ 的多项式，在全二项分布下期望非正。

证明如下。若 $k\ge n/4$ ，整个网格都在区间内。否则令 $\ell$ 是不小于 $k$ 的最小奇数， $s=(\ell+1)/2$ ， $N=n$ ， $r=\max(0,\lfloor\xi_s(n)\rfloor-1)$ 。因为 $s-1\le k/2$ ，同一行和估计给 $r\ge n/2-\sqrt{nk/2}-2\ge n/2-\sqrt{nk}$ 。若 $r=0$ 已完成。因 $nk\ge73$ 且 $k<n/4$ ，可知 $n\ge18$ ， $n-2s\ge n-k-2>\sqrt n$ 。再由 $s\ge2$ 时上面的比较 $\xi_s(n)<(n-2s+2)/2+1$ 得 $r<(n-\ell+1)/2$ ，所以 $n-2r\ge\ell$ 。 $s=1$ 时由 $r=\lfloor n/2\rfloor-1$ 直接得到同样的网格点数。

在网格 $\lbrace r,\dots,n-r\rbrace$ 对次数 $\ell$ 重做顶点论证。由于 $\ell$ 为奇数，顶点多项式在网格两侧恰有一侧为负。若是左侧，仍然是 $(x-r)g(x)g(x-1)$ 的正倍数，式 (1) 已证其期望非负。若在右侧为负，则换元 $x\mapsto n-x$ ，二项分布和网格都保持不变。这给出前 $\ell$ 阶矩的实现，也给出所需的前 $k$ 阶。由此去掉该定理对 $k$ 增长速度的限制。这个论证没有构造满足额外代数性质的支撑集。

**差一层的证书。** $n=9,k=5$ 时 $K_3$ 的三个根为 $2,9/2,7$ ，但

$$
q(x)=(x-2)(x-4)(x-5)(x-7)(x-8)
$$

在 $2,\ldots,9$ 非负， $\mathbb E q(T_9)=-7/2$ 。故 $R\le1$ ，均匀奇校验分布达到 1。取 $n=10,k=6$ ，用 $(10-x)q(x)$ 即得同样现象。上界在 $k=1$ 时总是取到，取重量集中在均值两侧最近整数的交换分布即可。

## 2　加独立噪声的最大、最小相对点概率

令 $Y\sim\mu$ ，令 $Z_p$ 为独立的逐位翻转，翻转率 $0<p<1/2$ 。定义

$$
L _ {n,k}(p)=\min _ {\mu,y}2^n\Pr(Y\oplus Z_p=y),\qquad
U _ {n,k}(p)=\max _ {\mu,y}2^n\Pr(Y\oplus Z_p=y).
$$

这里 $\mu\in\mathcal P _ {n,k}$ 。用 $h$ 表示二进制熵， $M=M(n,k)=\max _ {\mu,y}\Pr(Y=y)$ ，取 $z=p/(1-p)$ ， $t=-\log z$ （无下标对数为自然对数）， $B_n(t)=((1+e^{-t})/2)^n$ 。所求恰为 $\mathbb E e^{-tX}/B_n(t)$ 的两个极值。令

$$
b=b _ \delta,\qquad c=1-2^{h(\delta/2)-1}.
$$

**定理 2.** 若 $k/n\to\delta\in(0,1)$ ，则 $0<b<c<1/2$ 。对固定 $0<p<1/2$ ，

```math
\begin{array}{ll}
p<b & L_{n,k}(p)\le e^{-\Omega(n)},\\
p>b & 1-e^{-\Omega(n)}\le L_{n,k}(p)\le1 .
\end{array}
```

对所有有限参数，令 $A=M[2(1-p)]^n$ ，则

$$
\max(1,A)\le U _ {n,k}(p)\le1+A.
$$

在 $p$ 属于 $(b,1/2)$ 内任意固定紧区间时，还有

$$
0\le1+A-U _ {n,k}(p)\le e^{-\Omega(n)}. \tag{2}
$$

从而 $p<c$ 时 $U$ 指数增大， $p>c$ 时 $U-1$ 指数小。定义 $p_n=1-1/(2M^{1/n})$ 。对固定 $a\in\mathbb R$ ，

$$
U _ {n,k}\big(p_n+(1-p_n)a/n\big)\longrightarrow 1+e^{-a}.
$$

若进一步 $k=\delta n+O(1)$ ，则 $U _ {n,k}(c)=\Theta(\sqrt n)$ ，且

$$
p_n=c+\frac{(1-c)\log n}{2n}+O(1/n).
$$

两个转变之间，每个点都至少接近均匀下限，同时最坏点仍可能以指数倍数高于均匀值。下限临界窗口由第 4 节定理 3 给出。第 5 节给出对 09 信道的解释，第 6 节确定临界点以下的衰减率。

### 2.1　同一对分布同时给出所有翻转率的极值

当 $k=n$ 只有二项式分布，下述极值结论直接成立。设 $k<n$ 。对于 $f_t(x)=e^{-tx}$ ，最小化期望的对偶是最大化 $\mathbb E P(T_n)$ ，限制 $\deg P\le k$ 且 $P(j)\le f_t(j)$ ， $0\le j\le n$ 。最大化则反向。由于每个网格点都有正权，最优解可取顶点，至少有 $k+1$ 个不同接触点。由插值余项与 $f_t^{(k+1)}$ 严格定号，不会有更多接触点。

在这些接触点对任意另一 $t'>0$ 重新插值，余项在网格上的符号不变。原来极值分布由互补松弛支撑在这些点上，继续达到相应界。矩条件唯一确定这些权重，允许其中部分为零。这是有限矩空间中离散凸序极值的直接证明。令 $t\to\infty$ ，最小化分布的最小支撑点必为 $R$ ，否则更大最小支撑点的分布最终给出严格更小的目标。最大化分布的零点质量必为 $M$ 。

取 $p<q<b$ ，写 $z_p=p/(1-p)$ 。以上共同最小化分布满足

$$
L(p)\le L(q)\left(\frac{1-p}{1-q}\right)^n(z_p/z_q)^R.
$$

由于 $L(q)\le1$ ，且 $u\mapsto b\log u+(1-b)\log(1-u)$ 在 $(0,b)$ 严格递增，定理 1 给出 $L(p)$ 指数小。

### 2.2　上侧误差的精确式

共同最大化分布的接触点含 0。令其余 $k$ 个为 $a_1,\ldots,a_k$ 。令 $P(x)=\prod _ {i=1}^k(1-x/a_i)$ 。用 $I_t$ 表示在这些点及零点对 $f_t$ 的插值。令 $t\to\infty$ 可得 $P\ge0$ 于网格， $\mathbb E P(T_n)=M$ 。对整数 $j\ge1$ ，

$$
I_t(j)-e^{-tj}
=P(j)\Pr\left(E_j+\sum _ {i=1}^k E _ {a_i}\le t\right), \tag{3}
$$

其中每个 $E_a$ 为速率 $a$ 的独立指数变量。若 $j$ 是接触点两边同为零。其余情形，对 $t$ 作 Laplace 变换， $e^{-tx}$ 变为 $1/(v+x)$ 。将插值多项式乘以 $v+x$ 再减 1，用其所有根和 $x=-v$ 处的值确定系数，得到

$$
P(j)\frac1v\frac{j}{v+j}\prod_i\frac{a_i}{v+a_i},
$$

正是右边变换。 $j=0$ 时误差恒为 0。取期望即知

$$
0\le B_n(t)(U-1)\le M-2^{-n}\le M.
$$

最大化分布零点的贡献又给 $U\ge A$ 。这一步只给出加性常数 1 内的比较，过渡窗口还需下一步。

### 2.3　下侧界来自一条条件随机路径

取 $m=\lfloor(k+1)/2\rfloor$ 。在 $J_m(n)$ 的 $m$ 个特征值上对 $f_t$ 作每点重数二的 Hermite 插值，次数至多 $2m-1$ 。余项是非负平方积乘以正的高阶导数及正系数，故所得多项式在实轴下托 $f_t$ 。而对任何次数不超过 $2m-1$ 的多项式 $q$ ，

$$
\mathbb E q(T_n)=(q(J _ {n+1}(n))) _ {00}=(q(J_m(n))) _ {00}.
$$

第一步是正交基中乘法算子作用在常数上，第二步是三对角矩阵中从 0 走到 $m$ 再回来至少需要 $2m$ 步。故

$$
L(p)\ge\frac{(\exp(-tJ_m(n))) _ {00}}{(\exp(-tJ _ {n+1}(n))) _ {00}}. \tag{4}
$$

令 $W(u)$ 为从全零出发、每位独立以速率 $1/2$ 翻转的重量过程。由二项式可逆权作对角相似变换，它的生成元成为 $-J _ {n+1}(n)$ 。到达 $m$ 时杀死过程得到左上 $m$ 阶子矩阵。因此 (4) 右边等于

$$
\Pr\big\lbrace \sup _ {0\le u\le t} W(u)<m\mid W(t)=0\big\rbrace .
$$

条件下各位仍是独立的单比特桥。在时刻 $u$ ，重量服从二项分布，单比特为一的概率为

$$
a_t(u)=\frac{(1-e^{-u})(1-e^{-(t-u)})}{2(1+e^{-t})}
\le a_t(t/2)=\tfrac12-\sqrt{p(1-p)}.
$$

当 $p>b$ 时，右边严格小于 $\delta/2$ ，因为 $x\mapsto1/2-\sqrt{x(1-x)}$ 在 $[0,1/2]$ 上是递减对合。桥从 $j$ 向上跳的速率为 $(n-j)\tanh((t-u)/2)/2\le n/2$ ，由单比特到终点的转移概率比直接得到。因此穿过 $m$ 的概率至多为从 $m-1$ 到 $m$ 的期望跳数，后者至多

$$
(nt/2)\sup _ {u\in[0,t]}\Pr\lbrace \mathrm{Bin}(n,a_t(u))\ge m-1\rbrace .
$$

由二项式尾界，它在任何指定的上述紧区间上一致指数小。这也避免了把单个时刻的集中误当成整条路径的集中。

### 2.4　将非零点的贡献与零点同时计入

对任何可行的 $X$ ，令 $\Pr(X^{\ast}=j)=2j\Pr(X=j)/n$ 。则 $X^{\ast}-1$ 匹配 $T _ {n-1}$ 的前 $k-1$ 阶矩。并且

$$
\mathbb E[e^{-tX}\mathbf 1 _ {X>0}]
=\tfrac n2\int_t^\infty\mathbb E e^{-vX^{\ast}}\thinspace dv.
$$

取固定 $\epsilon>0$ 足够小，使 $v\in[t,t+\epsilon]$ 对应的噪声率仍在 $(b,1/2)$ 内某个固定紧区间。用第 2.3 节对 $n-1,k-1$ 的结论，右边至少为

$$
(1-e^{-\Omega(n)})\tfrac n2\int_t^{t+\epsilon} e^{-v} B _ {n-1}(v)\thinspace dv
=(1-e^{-\Omega(n)})(B_n(t)-B_n(t+\epsilon)).
$$

最后一项 $B_n(t+\epsilon)/B_n(t)$ 一致指数小。取零点质量为 $M$ 的分布，再加回零点并除以 $B_n(t)$ ，得到 (2)。

由[端点估计第 1 节](endpoint-and-entropy.md)， $M=2^{-(h(\delta/2)+o(1))n}$ 。在 $k=\delta n+O(1)$ 时，同一估计、奇偶夹逼和 Stirling 公式给出 $M=\Theta(\sqrt n\thinspace 2^{-nh(\delta/2)})$ 。令 $u=\delta/2$ ，严格 Jensen 不等式给

$$
h(u)<2\log_2(\sqrt u+\sqrt{1-u})=\log_2(2(1-b)),
$$

故 $c>b$ 。代入 $A$ ，由 $A(p_n)=1$ 和 $A(p_n+(1-p_n)a/n)=(1-a/n)^n$ ，证毕。

### 2.5　保留量子记忆也不改变逐点极值

令 $D_x\succeq0$ 为未归一的记忆态， $\sum_x D_x=D$ ， $\mathrm{Tr}D=1$ ，要求任意 $|S|\le k$ 和模式 $a$ 下有 $\sum _ {x:x_S=a}D_x=2^{-|S|}D$ 。加噪后 $D' _ y=\sum_x\Pr(Z_p=x\oplus y)D_x$ 。则

$$
L _ {n,k}(p)D\preceq 2^n D' _ y\preceq U _ {n,k}(p)D .
$$

任取向量 $v$ ，用 $\langle v,D_xv\rangle/\langle v,Dv\rangle$ 得到经典可行分布。分母为零时所有项均零。对所有向量成立即给出矩阵序，两端常数都由一维记忆达到。这不能推出对一般条件熵的同样极值结论。

## 3　可复查边界

在本目录运行 `python3 -B verify_covering.py`。对 $1\le k\le n\le13$ 的全部 91 个参数，用所有 $k+1$ 点支撑候选解矩方程。较少点的顶点可用零权补齐。剔除负权并去重，在共 2,409 个顶点上用有理数检验覆盖界、共同极值与有限上界。对 $n\le120$ 的 6,216 组非平凡下界，另用整数顺序主子式检验 (1)。有限验证没有检验极限，也没有代替独立数学审查。

**文献定位。** 覆盖问题参见 [Bazzi 第 10 节第 19 页](https://arxiv.org/pdf/1707.00552#page=19)。端点问题参见 [Peled、Yadin、Yehudayoff](https://arxiv.org/abs/0801.0059)。离散凸序极值已有一般理论，见 [离散随机变量矩界文献](https://arxiv.org/abs/1209.2074)。本文不将共同极值、正交多项式求积或 Ehrenfest 过程本身列作新发现。待检索和审读的重点是有限一层差、两种逐点阈值与窗口的组合。

## 4　最小点概率在临界窗口的极限

**定理 3（供单独复核）。** 令 $k/n\to\delta\in(0,1)$ ， $\alpha_n=k/(2n)$ ， $b_n=1/2-\sqrt{\alpha_n(1-\alpha_n)}$ ， $\sigma_n^2=b_n(1-b_n)$ 。若

$$
p=b_n+x\sigma_n/\sqrt n+o(n^{-1/2}),\quad x\in\mathbb R,
$$

则

$$
\boxed{L _ {n,k}(p)\longrightarrow\Phi(x)}
$$

其中 $\Phi$ 是标准正态分布函数。特别地，若 $k=\delta n+O(1)$ 且 $p=b _ \delta$ ，极限为 $1/2$ 。这一过渡的宽度是 $n^{-1/2}$ ，与最大点概率的 $n^{-1}$ 窗口不同。以下给出证明。关键是不能把连续节点求积直接当成网格最优解。

### 4.1　只用桥过程给出下界

沿本节序列令 $t=t_n=\log((1-p)/p)$ ， $u_0=t/2$ 。仍在 $W(t)=0$ 条件下。证明

$$
\sup _ {0\le u\le t}W(u)=W(u_0)+o _ {\Pr}(\sqrt n). \tag{5}
$$

$t$ 在 $(0,\infty)$ 的紧区间内。显式公式给出

$$
a_t(u_0)-a_t(u)=\frac{e^{-t/2}(\cosh(u-u_0)-1)}{1+e^{-t}}\ge C(u-u_0)^2
$$

且 $C>0$ 一致。取 $h_n=n^{-1/5}$ 。在中段 $|u-u_0|\le h_n$ 外，均值至少低 $C n^{3/5}$ 。在左段起点、右段起点检查重量，再计算两段内向上穿越 $\lfloor n a_t(u_0)-C n^{3/5}/2\rfloor$ 的期望次数。由第 2.3 节的速率界和二项式集中，超过该阈值的概率至多 $O(n e^{-c_0 n^{1/5}})$ 。而中点低于该阈值的概率亦趋于零。

中段内，从状态 $j$ 的向上、向下速率分别为 $(n-j)A(u)$ 和 $jB(u)$ ，其中 $A=\tfrac12\tanh((t-u)/2)$ ， $B=\tfrac12\coth((t-u)/2)$ ，均一致有界。令 $H(u)=W(u)-n a_t(u)$ ， $v=u_0-h_n$ 。减去均值方程，得到

$$
H(u)-H(v)=M(u)-\int_v^u (A+B)H(w)\thinspace dw,\quad M(v)=0 .
$$

此处 $M$ 为补偿跳跃鞅，期望二次变差为 $O(nh_n)$ ，由二阶最大不等式 $\sup|M|=O _ {\Pr}(\sqrt{nh_n})$ 。又 $H(v)=O _ {\Pr}(\sqrt n)$ 。由积分不等式 $\sup|H|=O _ {\Pr}(\sqrt n)$ ，进而 $\sup|H(u)-H(v)|=o _ {\Pr}(\sqrt n)$ 。期望在中点最大，结合外段估计得 (5)。

令 $a(p)=1/2-\sqrt{p(1-p)}$ ， $\tau_n^2=\alpha_n(1-\alpha_n)$ 。有 $a(b_n)=\alpha_n$ ， $a'(b_n)=-\tau_n/\sigma_n$ 。所以 $m-n a(p)=x\tau_n\sqrt n+o(\sqrt n)$ 。中点二项分布的中心极限定理、(4) 和 (5) 给出

$$
\liminf_n L _ {n,k}(p)\ge\Phi(x). \tag{6}
$$

### 4.2　离散最小化分布的单侧性

令 $X$ 取第 2.1 节的共同最小化分布。记 $\lambda_n=\log(b_n/(1-b_n))$ 、 $V_n=(X-nb_n)/(\sigma_n\sqrt n)$ 。定义有限正测度

$$
\nu_n(C)=\frac{\mathbb E[e^{\lambda_n X}\mathbf1 _ {V_n\in C}]}{\mathbb E e^{\lambda_n T_n}} .
$$

总质量至多 1。由定理 1 的行和估计和 $k/n$ 远离两端， $X\ge R(n,k)\ge n b_n-O(1)$ ，故任意弱极限均支撑于 $[0,\infty)$ 。

对实数 $y$ ，取 $\mathrm{logit}(p_n(y))=\lambda_n+y/(\sigma_n\sqrt n)$ 。有

$$
\int e^{yv}\thinspace d\nu_n(v)=L _ {n,k}(p_n(y))
\thinspace\mathbb E\exp\left(y\frac{B-nb_n}{\sigma_n\sqrt n}\right),\qquad
B\sim\mathrm{Bin}(n,b_n).
$$

右侧第二因子趋于 $e^{y^2/2}$ ，第一因子至多为 1。对每个固定 $y$ 均有一致指数矩界，因此测度紧，且取任意弱收敛子列后所有实指数矩都收敛，复指数矩在紧集上一致收敛。记极限测度为 $\nu$ ，其整函数 $F(z)=\int e^{zv}d\nu(v)$ 满足

$$
e^{y^2/2}\Phi(y)\le F(y)\le e^{y^2/2}\qquad(y\in\mathbb R). \tag{7}
$$

下界由 (6) 给出，因为 $p_n(y)=b_n+y\sigma_n/\sqrt n+O(n^{-1})$ 。

### 4.3　整函数唯一性给出匹配上界

取 $G(z)=\int_0^\infty e^{zv-v^2/2}\thinspace dv/\sqrt{2\pi}$ ，则 $G(y)=e^{y^2/2}\Phi(y)$ 。令 $D=F-G$ 。由 (7)，对 $y\ge0$ 有 $0\le D(y)\le G(-y)\le1/2$ ，且 $D(y)\to0$ 。由两测度都支撑于正半轴， $\Re z\le0$ 时 $|D(z)|\le 2$ 。在右半平面，有更强于径向增长界的估计

$$
|D(z)|\le 2\exp((\Re z)^2/2).
$$

为处理恰好二阶的临界情形，在 $0\le\arg z\le\pi/2-\epsilon$ 考察

$$
D(z)\exp\left(i\thinspace\tfrac14\tan\epsilon\thinspace z^2\right).
$$

两条边上模均至多为 2。在上边界，指数因子的模恰为 $\exp(-(\Re z)^2/2)$ 。扇形张角严格小于 $\pi/2$ ，故二阶增长足以用 Phragmén–Lindelöf 原理。也可直接取 $2<q<\pi/(\pi/2-\epsilon)$ 、扇形中线角 $\theta$ ，再乘 $\exp[-\eta(e^{-i\theta}z)^q]$ ，在截断扇形上用最大模原理，先让半径趋于无穷，再令 $\eta\downarrow0$ 。故整个扇形上模至多 2。固定第一象限内部任意 $z$ ，令 $\epsilon\downarrow0$ 得 $|D(z)|\le2$ 。共轭对称处理第四象限。于是 $D$ 是有界整函数，并在正实轴上趋于零，故恒零。

所有子列的极限变换均为 $G$ 。用第 4.2 节的紧集一致收敛，也允许 $y=x+o(1)$ ，给出定理 3。证明没有假设最优整数节点和连续求积节点逐一配对。

### 4.4　有限长度的偏差有多大

以 $k/n=1/4$ 为例。[独立复检](verify_windows.py)从连续求积节点给出相邻整数对的初值，按权重符号移动，再用整数和有理数重算并验证所有非负权重。位置两两相邻本身即保证在这些点的插值是网格上的下界，因而每次得到的都有最优性证书。选点迭代未声称对一般参数必定成功。翻转率和最终函数值用双精度计算。[全部输出](windows.txt)中的最大实例 $n=2044,k=511$ 在 $x=0$ 处给出 $0.30421317$ ，与极限 $1/2$ 尚有明显距离。不能把这些数当作已经观测到 $1/2$ 。

一个可以证明的有限尺寸效应是

$$
R(n,k)=nb_n+\Theta _ \delta(n^{1/3}).
$$

确实，记 $a_j=\sqrt{j(N+1-j)}/2$ ，包括 $a_0=0$ 和 $a_s$ 。对实单位向量 $v=(v_0,\ldots,v _ {s-1})$ 补 $v_s=0$ ，则

$$
v^\top [J_s(N)-(N/2-2a_s)I]v
=\sum _ {j=1}^s a_j(v_j-v _ {j-1})^2+
\sum _ {i=0}^{s-1}(2a_s-a_i-a _ {i+1})v_i^2 .
$$

因 $s/N\to\delta/2\in(0,1/2)$ ， $a_j-a _ {j-1}$ 在此范围内有一致正下界，末端 $l=\lfloor n^{1/3}\rfloor$ 项的相邻差还有一致上界，且末端 $a_j\asymp _ \delta n$ 。若末端 $l$ 项的质量少于一半，第二项至少为常数乘以 $l$ 。否则从 $v_s=0$ 回推，用 Cauchy–Schwarz 得
$\sum _ {i=s-l}^{s-1}v_i^2\le l^2\sum _ {j=s-l+1}^s(v_j-v _ {j-1})^2$ ，第一项至少为常数乘以 $n/l^2$ 。反向在末端 $l$ 项放归一化的 $\sin(\pi j/(l+1))$ ， $1\le j\le l$ ，其他位置为零。相邻差平方之和为 $O(l^{-2})$ ，第二项为 $O(l)$ 。用 $N/2-2a_s=nb_n+O(1)$ 和定理 1 得证。

所以按标准差计，首个允许支撑点相对渐近分界的偏移是 $\Theta _ \delta(n^{-1/6})$ 。上述最大实例中， $nb_n=346.01054\ldots$ ，最小支撑点为 362，相差约 0.943 个标准差。这只解释了积分区间端点为何移动缓慢，未证明函数值误差具有相同阶数。

## 5　09 中可精确求解的信道比较问题

取 [09 原文](../s-tier-arena/deliverables/DELIV-04.md) 的 $d=k+1$ ， $G\succeq0$ 对角线全一，且 $0<d_H(x,y)\le k$ 时 $G _ {xy}=0$ 。记 $D$ 为完全去相干信道， $\Phi _ {G,p}$ 的 Schur 乘子矩阵是 $G^{(p)} _ {xy}=(1-2p)^{d_H(x,y)}G _ {xy}$ ，距离零时取因子 1。用 $\preceq _ {\rm CP}$ 表示右侧映射减左侧映射完全正。则在每个有限长度有

$$
\boxed{L _ {n,k}(p)D\preceq _ {\rm CP}\Phi _ {G,p}\preceq _ {\rm CP} U _ {n,k}(p)D}
$$

且两侧常数在所有 $G$ 上同时为最优。任意辅助空间的维数都不会改变它们。

**证明。** Schur 乘子完全正当且仅当乘子矩阵半正定。必要性可输入全一矩阵，充分性用正矩阵的 Gram 分解给出对角 Kraus 算子。故只需比较 $G^{(p)}$ 与单位阵。令 $V_a$ 为第 $x$ 个对角元等于 $(-1)^{a\cdot x}$ 的对角矩阵。对单位向量 $v$ 定义

$$
P_v(a)=2^{-n}\langle v,V_aGV_a^{\ast}v\rangle.
$$

该概率分布的重量 $1,\ldots,k$ 的 Fourier 系数都为零，因为计算它们时只会留下相应距离的 $G$ 元素。所以 $P_v\in\mathcal P _ {n,k}$ 。又

$$
\langle v,G^{(p)}v\rangle=2^n\sum_a\Pr(Z_p=a)P_v(a),
$$

即所求的相对点概率。反向，任给 $P\in\mathcal P _ {n,k}$ ，取 $G _ {xy}=\mathbb E_P(-1)^{a\cdot(x+y)}$ 和均匀单位向量，就得到 $P_v=P$ 。把目标点平移到零，两个常数都能分别取到。证毕。

**可观测的区别。** $L$ 是每个信道都可以保证抽出的完全去相干成分的最大比例。若 $\Phi-LD$ 完全正且 $L<1$ ，则 $(\Phi-LD)/(1-L)$ 是一个信道。 $U$ 是完全去相干信道支配所有允许信道所需的最小倍数。所以定理 3 也给出前一种比例的临界极限，定理 2 给出后一种倍数的临界极限。

甚至在 $p\in(b,c)$ ，每个信道都含有权重 $1-e^{-\Omega(n)}$ 的完全去相干成分，支配倍数的最坏值仍指数大。反过来，对 $0<\delta<1/2$ ，令 $r=1/2-\sqrt{\delta(1-\delta)}<b$ 。取 $p\in(r,b)$ ，由[无条件谱界](spectral-smoothing.md)和[信道恒等式](../s-tier-arena/deliverables/DELIV-04.md)，所有这些信道到 $D$ 的钻石范数距离一致指数小，但最坏的可抽出比例 $L$ 已指数小。后一事实不能由距离趋零排除。

因此即便以上结果全部通过审查，也不能把 09 的熵阈值换成任一完全正序阈值。三个问题对稀有方向的敏感度不同。

## 6　空球内部的衰减率和有限长度修正

若 $k/n\to\delta\in(0,1)$ ，对固定 $0<p<b _ \delta$ ，令 $D _ {\rm bin}(u\Vert p)=u\log(u/p)+(1-u)\log((1-u)/(1-p))$ （本节为自然对数）。有

$$
\boxed{\log L _ {n,k}(p)=-nD _ {\rm bin}(R(n,k)/n\Vert p)+O _ {\delta,p}(\log n).} \tag{8}
$$

特别地，第 4.4 节给出 $\log L _ {n,k}(p)=-nD _ {\rm bin}(b_n\Vert p)-\Theta _ {\delta,p}(n^{1/3})$ 。首项和修正项的负号都由 $p<b _ \delta$ 决定。

**上界。** 充分大时 $p<R/n<1/2$ 。第 2.1 节取 $q=R/n$ 即得右边无误差项的上界。

**下界。** 取 $m=\lfloor(k+1)/2\rfloor$ ， $\zeta=\xi_m(n)$ 。奇数阶有 $|\zeta-R|\le2$ 。偶数阶对比 $J_m(n)$ 与 $J_m(n-1)$ ，对角差 $1/2$ 、相邻项绝对差有界，故也有 $|\zeta-R|=O(1)$ 。式 (4) 中只保留 $\zeta$ 对应项，得

$$
B_n(t)L _ {n,k}(p)\ge w e^{-t\zeta},\qquad
w=\left(\sum _ {j=0}^{m-1}\frac{K_j(\zeta)^2}{\binom nj}\right)^{-1}.
$$

权重公式直接来自三对角递推给出的归一特征向量首坐标平方。

设 $u=\zeta/n$ 。对 $j\ge1$ 取 $r=\sqrt{j/(n-j)}<1$ 。在 $|z|=r$ 上，由 $|1+z|^2+|1-z|^2=2(1+r^2)$ 和加权算术几何均值不等式，

$$
|(1+z)^{n-\zeta}(1-z)^\zeta|^2
\le[2(1+r^2)]^n(1-u)^{n(1-u)}u^{nu}.
$$

实指数时用单位圆内取值在零点为 1 的解析分支。Cauchy 系数估计给

$$
K_j(\zeta)^2/\binom nj
\le e^{nD _ {\rm bin}(u\Vert1/2)}
\frac{(1+r^2)^n}{r^{2j}\binom nj}
\le (n+1)e^{nD _ {\rm bin}(u\Vert1/2)} .
$$

最后因子为参数 $j/n$ 的二项分布在众数处的质量倒数。 $j=0$ 时同样成立。因此

$$
L _ {n,k}(p)\ge \frac{1}{m(n+1)}e^{-nD _ {\rm bin}(\zeta/n\Vert p)}.
$$

$R$ 和 $\zeta$ 仅差常数，两者占比都趋于 $b _ \delta$ ，可用导数有界替换，得 (8)。整个证明只用到了连续求积的首项，未假设整数最优分布在首点的权重与连续求积相等。
