# 为什么有限块的贪心放大无法推翻距离与退相干猜想

2026-12-18 · 第四轮补充定理 · 作者证明，待独立复核 · [主问题与式 (5)](../s-tier-arena/deliverables/DELIV-03.md) · [第四轮](../s-tier-arena/deliverables/DELIV-04.md)

**结论。** [原稿 §6](../s-tier-arena/deliverables/DELIV-03.md) 的式 (5) 不可能成立，任意大块长、非均匀先验和非交换复相位都一样。因此停止针对该判据的进一步构型搜索。这个结果限制的是一种构造方法，仍未证明主猜想 (C)。另附[浮点回归程序](check_obstruction.py)和[输出](check_obstruction.txt)，覆盖 501 个临界参数对、150 组复矩阵。程序只检查中间不等式。

## 1　一个更强的有限不等式

取 $b\ge1$ ， $P$ 是 $\lbrace 0,1\rbrace ^b$ 上的任意分布，仅保留正权支撑。对各点任取复单位向量 $v_i$ ，写 $g _ {ij}=\langle v_i,v_j\rangle,\ d _ {ij}=d_H(i,j)$ 。令

$$
R _ {ij}=\sqrt{P_iP_j}\thinspace g _ {ij},\qquad R_p=\mathcal D_p R,\qquad
(R_p) _ {ij}=R _ {ij}(1-2p)^{d _ {ij}},
$$

保持对角线。所有熵与对数均以二为底。对 $0<\delta<1/2$ 定义

```math
L(\delta)=\min_{\substack{Q_X=Q_Y=P\\\sum_{ij}Q_{ij}d_{ij}\le b\delta}}
\left[D(Q\Vert P\otimes P)+\sum_{ij} Q_{ij}\log\frac{1}{|g_{ij}|^2}\right].
```

若 $g _ {ij}=0$ ，必须有 $Q _ {ij}=0$ ，在这种位置的代价按零处理。距离约束保持不变。因为还对非零小内积收费， $J_b^\perp(P,\delta)\le L(\delta)$ 。

**定理。** 无需距离零带，对于每个 $0\le p\le1/2$ ，

$$
\boxed{L(\delta)\le S(R_p)+b[1-h(\delta)-h(p)] _ +.} \tag{T}
$$

等号的一个例子是 $P$ 为均匀、所有向量相同且 $h(\delta)+h(p)\le1$ 。此时独立逐位翻转给出最优耦合， $L=b(1-h(\delta))$ ， $S(R_p)=bh(p)$ 。若向量两两正交且 $h(\delta)+h(p)\ge1$ 也取等号。

由[第三轮增量引理](../s-tier-arena/deliverables/DELIV-03.md)知 $S(R_p)$ 单调不减，任意 $p<q$ 下熵增至多 $b[h(q)-h(p)]$ 。因此右端在 $h(p)+h(\delta)=1$ 时达到最小值。以下只证此临界情形，故 $0<p<1/2$ 。

## 2　耦合对偶与非对易估计

取 $u_i>0$ ， $U=\mathrm{diag}u$ ， $0<z\le1$ ，记

$$
Z(z)=\sum _ {ij}P_iP_j u_i u_j |g _ {ij}|^2 z^{d _ {ij}} .
$$

有精确对偶式

$$
L(\delta)=\sup _ {u,z}\Big\lbrace 2\sum_iP_i\log u_i+b\delta\log z-\log Z(z)\Big\rbrace . \tag{1}
$$

一边由相对于 $P_iP_j u_i u_j|g _ {ij}|^2 z^{d _ {ij}}/Z(z)$ 的相对熵非负立即得到。另一边，在允许边上取一个很小的对称正非对角质量，由对角补齐边缘，成本严格小于 $b\delta$ 。故有相对内点。最优解在所有允许边上严格正，否则与该内点混合时零元产生的 $\epsilon\log\epsilon$ 严格改善目标。于是线性约束的拉格朗日乘子条件给出 $Q _ {ij}\propto P_iP_j a_i b_j |g _ {ij}|^2 z^{d _ {ij}}$ ， $z=2^{-\lambda}$ ， $\lambda\ge0$ 。严格凸性与对称性给出 $Q=Q^\top$ ，取 $u_i=\sqrt{a_i b_i}$ 即可，最后用成本约束的互补松弛。这也处理只有对角边的情形。

**矩阵估计。** 对任意 $0<q<1/2$ 令 $t=1-2q$ 。则

$$
2\sum_iP_i\log u_i-\log Z(t^2)
\le S(R_p)+2D(R_p\Vert R_q)
\le S(R_p)+2bD _ {\rm bin}(p\Vert q). \tag{2}
$$

为免非对易问题，逐步证明。记 $A=R_q,\ \tau=R_p$ 。二者在支撑上正定，因为非退化相位分布的混合包含严格正比例的完全去相干态。直接展开有 $Z(t^2)=\mathrm{Tr}[(U^{1/2} A U^{1/2})^2]$ 。

令 $m$ 为正整数，按 $U^{\otimes m}$ 的不同本征值分块，将 $A^{\otimes m}$ 的块外元抹掉，记所得为 $B_m$ 。块数 $k_m\le(m+1)^{|\mathrm{supp}P|}$ 。由对各块向量作 Cauchy–Schwarz 得 $A^{\otimes m}\preceq k_m B_m$ ，故由对数的算子单调性有
$\log A^{\otimes m}\preceq\log B_m+(\log k_m)I$ 。
现在 $B_m$ 与 $U^{\otimes m}$ 对易。令 $K_m=(U^{\otimes m})^{1/2} B_m (U^{\otimes m})^{1/2}$ 。以 $\tau^{\otimes m}$ 对 $K_m^2/\mathrm{Tr}(K_m^2)$ 的相对熵非负得

```math
\begin{aligned}
\log\mathrm{Tr}(K_m^2)
&\ge m S(\tau)+2\mathrm{Tr}\tau^{\otimes m}(\log B_m+\log U^{\otimes m})\\
&\ge m\left[S(\tau)+2\mathrm{Tr}\tau\log A+2\sum_iP_i\log u_i\right]-2\log k_m .
\end{aligned}
```

$K_m$ 正是 $(U^{1/2} A U^{1/2})^{\otimes m}$ 在这些块上的压缩之和，抹去块外元不会增加 Hilbert–Schmidt 范数。左侧至多 $m\log Z(t^2)$ 。固定 $b$ ，除以 $m$ 令其趋无穷，得到 (2) 第一式。第二式用[量子相对熵的数据处理不等式，定理 7.4](https://markwilde.com/PQCT-khatri-lami-wilde.pdf#page=339)。把相位串 $a$ 映到 $Z_a R Z_a^{\ast}$ ，其中 $Z_a$ 是对角符号 $(-1)^{a\cdot x}$ 。同一个经典到量子信道将两组独立 Bernoulli 分布分别映为 $R_p,R_q$ ，输入相对熵正是 $bD _ {\rm bin}(p\Vert q)$ 。

## 3　把碰撞核移到正确的参数

当 $0<z\le t^2<1$ 时，有

$$
Z(z)\ge\left(\frac{1+z}{1+t^2}\right)^b Z(t^2). \tag{3}
$$

证明是逐本征值比较。全立方体核 $K_s(i,j)=s^{d _ {ij}}$ 在次数 $k$ 的字符处本征值为 $(1+s)^{b-k}(1-s)^k$ ，故 $K_z\succeq[(1+z)/(1+t^2)]^b K _ {t^2}$ 。限制到支撑后与矩阵 $(P_i u_iP_j u_j |g _ {ij}|^2) _ {ij}\succeq0$ 取迹内积即得。这里相位不需实数性，正定性来自 Gram 矩阵与其复共轭的 Schur 乘积。另有简单的逐项单调性 $Z(z)\ge Z(t^2)$ 当 $z\ge t^2$ 。

写

$$
a=1-2p,\qquad
t_0=\frac{\sqrt{1-p}-\sqrt p}{\sqrt{1-p}+\sqrt p},\qquad
q_0=\frac{1-t_0}{2}.
$$

有 $0<t_0<a<1$ ， $a=2t_0/(1+t_0^2)$ ， $p=q_0^2/(q_0^2+(1-q_0)^2)$ 。于是

$$
2D _ {\rm bin}(p\Vert q_0)=1-h(p)-\log(1+t_0^2).
$$

**小参数 $0<z\le t_0^2$ 。** 在 (2) 取 $q_0$ ，并用 (3)。式 (1) 中被极大的量减去 $S(R_p)$ 后，除以 $b$ ，至多

$$
1-h(p)-\log(1+z)+\delta\log z\le 1-h(p)-h(\delta)=0. \tag{4}
$$

最后一步由 $\delta\log z-\log(1+z)$ 的全局最大值在 $z=\delta/(1-\delta)$ 处取得。

**大参数 $a^2\le z\le1$ 。** 取 $q=p$ ，以 $Z(z)\ge Z(a^2)$ 和 (2) 直接得到上界 $\delta\log z\le0$ 。

**中间段 $z=t^2,\ t_0\le t\le a$ 。** 式 (2) 使同一差商至多

$$
f(t)=2D _ {\rm bin}\left(p\middle\Vert(1-t)/2\right)+2\delta\log t .
$$

其导数的符号为 $(1-\delta)t^2-at+\delta$ 的符号，因为正因子为 $2/[(\ln 2)t(1-t^2)]$ 。在 $t_0$ 这个二次式的值为 $(1-t_0^2)[\delta-t_0^2/(1+t_0^2)]$ ，它非正。理由如下。令 $r=t_0^2/(1+t_0^2)=1/2-\sqrt{p(1-p)}$ 。对任意 $x\in[0,1]$ 有 $h(x)\ge4x(1-x)$ 。例如设 $u=1-2x$ ，从
$1-h(x)=\sum _ {j\ge1}u^{2j}/[(\ln2)2j(2j-1)]$
的系数非负且总和为一可得。于是 $h(r)+h(p)\ge 4r(1-r)+4p(1-p)=1$ 。由 $h(\delta)=1-h(p)$ 和单调性即 $\delta\le r$ 。

二次式开口向上且在左端非正，所以 $f$ 在本段的最大值取于某个端点。左端由 (4) 至多零，右端为 $2\delta\log a<0$ 。三段合并后取 (1) 的上确界，证毕。

## 4　为什么这仍未证明主猜想

式 (T) 控制的量是一个**最小耦合代价**减去谱熵，主猜想需要控制的是**先验熵**减去谱熵。对角耦合只给 $L\le H(P)$ ，方向不能倒用。即使原记录在近距离正交，仍允许在成本约束内把质量挪到远处。

例如取一列渐近达到贪心下界的码或更大的码，令 $P$ 在码上均匀、原记录全同、码距至少 $b\delta$ 。耦合 $Q=(1-\delta)\mathrm{diag}P+\delta P\otimes P$ 的期望距离至多 $b\delta$ ，且由凸性 $L\le(1-\delta)H(P)$ 。两目标可以差线性量。仅靠把块长取大无法填掉这个缺口。

**下一步请独立核对** (2) 的分块压缩、(3) 比较的方向、中间区间的端点。若证明成立，第四轮的数值结果只是实现回归测试，应停止用 (5) 搜索反例。新的攻击必须超过以单个联合型计数并贪心选独立集的保证，或直接对原问题构造一列有距离零带的态。
