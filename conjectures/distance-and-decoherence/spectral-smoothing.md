# 退相干后的迹范数界　从逐点邻接不等式到统一指数平滑

2026-12-18 · [第三轮交换稿](../s-tier-arena/deliverables/DELIV-03.md) §4 的加强 · 证明草稿

**定理。** 设 $0<\delta<1/2$ ， $p _ {\rm LP}(\delta)=1/2-\sqrt{\delta(1-\delta)}$ 。在 $n$ 位二元串上取任意密度矩阵 $R$ ，满足 $R _ {xy}=0$ 若 $0<d_H(x,y)<\delta n$ 。对任意固定 $p _ {\rm LP}(\delta)<p\le 1/2$ ，存在仅依赖 $\delta,p$ 的 $c,C>0$ ，使得

$$
\Vert \mathcal D_p R-D(R)\Vert _ 1\le C e^{-cn}.
$$

范数为迹范数， $D$ 抹去非对角元， $(\mathcal D_pR) _ {xy}=(1-2p)^{d_H(x,y)}R _ {xy}$ 。指数结论不假设等对角、实矩阵、线性码、群对称或等权。参数 $p _ {\rm LP}$ 对应经典第一 MRRW 界。以下不声称改进该码率界。

## 1　改动一个指数小的尾部

$p=1/2$ 直接成立。固定 $p_0\in(p _ {\rm LP},p)$ 。记 $A$ 为二元立方体未归一化邻接算子， $P(z)=p_0^{|z|}(1-p_0)^{n-|z|}$ 。取常数

$$
1-2\delta<\lambda<2\sqrt{p_0(1-p_0)},\qquad
0<u<v<p_0,\qquad 2\sqrt{u(1-u)}>\lambda .
$$

我们要把 $P$ 改成概率 $w$ ，使得 $\Vert w-P\Vert _ {\ell^1}=e^{-\Omega(n)}$ 且 $Aw\ge\lambda n w$ **处处**成立。这里 $\ell^1$ 用求和。只知道该不等式对典型串成立，不足以进行下一步。

令 $t=p_0/(1-p_0)$ 。取连续分段线性函数 $r:[0,1]\to[t,1]$ ，在 $[0,u]$ 取一，在 $[v,1]$ 取 $t$ ，中间线性插值。令 $b_n=P(1^n)$ ，递推 $b _ {j+1}/b_j=r(j/n)$ ， $0\le j<n$ 。定义 $b(z)=b _ {|z|}$ 。因为所有比率都至少为 $t$ ，从右往左递推可见 $0<b(z)\le P(z)$ ，在 $|z|\ge\lceil vn\rceil$ 时相等。被删质量 $\alpha$ 至多 $\Pr[\mathrm{Bin}(n,p_0)<\lceil vn\rceil]$ ，是指数小量。令 $w=b/(1-\alpha)$ ，其 $\ell^1$ 偏差至多 $2\alpha$ 。

令 $x=j/n$ 。若 $0<j<n$ ，则

$$
\frac{(Aw)(z)}{nw(z)}
=(1-x)r(x)+x/r(x-1/n)
=(1-x)r(x)+x/r(x)+O(1/n).
$$

误差一致，因为 $1/r$ 是 Lipschitz 函数。两端点缺失项系数为零，仍可用最右表达式。 $x\le u$ 时主项等于一。 $u\le x\le v$ 时由算术几何平均至少为 $2\sqrt{x(1-x)}\ge2\sqrt{u(1-u)}$ 。 $x\ge v$ 时主项是斜率 $1/t-t>0$ 的仿射函数，在 $v$ 处仍有前述下界。全部下界严格超过 $\lambda$ ，故对充分大 $n$ 得所需不等式。

## 2　利用零带消去中间距离

定义 $\widehat w(a)=\sum_z w(z)(-1)^{a\cdot z}$ ，卷积也用求和。函数

$$
f(a)=(1-2|a|/n-\lambda)\widehat w(a)^2
$$

是非负函数 $(Aw/n-\lambda w)\ast w$ 的 Fourier 变换，所以 $K _ {xy}=f(x+y)$ 是半正定矩阵， $+$ 为逐位异或。直接把它写成字符外积的非负线性组合即可验证。

删去 $R _ {xx}=0$ 的整行整列，记 $D=D(R)$ ， $L=D^{-1/4}R D^{-1/4}$ 。矩阵 $W _ {xy}=|L _ {xy}|^2$ 是 $L$ 与其复共轭的 Schur 乘积，故半正定，且 $\sum_x W _ {xx}=1$ 。从 $\mathrm{Tr}(KW)\ge0$ 、 $f(0)=1-\lambda$ 和 $R$ 的零带得到

$$
\sum _ {x\ne y}\frac{|R _ {xy}|^2}{\sqrt{R _ {xx}R _ {yy}}}
\widehat w(x+y)^2
\le \frac{1-\lambda}{\lambda-(1-2\delta)}=:B .
\tag{S}
$$

此处无须估计任一特定汉明层上的码字数。正规化选择保证右端不含矩阵的秩或最小先验。

## 3　用任意小的附加噪声把常数变成指数

相位串 $z$ 对应对角酉 $U_z(x,x)=(-1)^{x\cdot z}$ 。令 $\mathcal M_wR=\sum_z w(z)U_z R U_z^{\ast}$ 。由三角不等式， $\Vert \mathcal M_wR-\mathcal D _ {p_0}R\Vert _ 1\le 2\alpha$ 。取 $q$ 使 $\theta=1-2q=(1-2p)/(1-2p_0)<1$ 。记 $E=\mathcal D_q\mathcal M_wR-D$ 。由 (S) 及零带，

$$
\Vert D^{-1/4}ED^{-1/4}\Vert _ 2^2\le B\theta^{2\delta n}.
$$

$\Vert \cdot\Vert _ 2$ 为 Hilbert–Schmidt 范数。用 Schatten Hölder 不等式与 $\Vert D^{1/4}\Vert _ 4=1$ 得 $\Vert E\Vert _ 1\le \sqrt B\theta^{\delta n}$ 。 $\mathcal D_q$ 是随机酉混合，在迹范数上收缩。再用 $\mathcal D_q\mathcal D _ {p_0}=\mathcal D_p$ ，得到

$$
\Vert \mathcal D_pR-D\Vert _ 1\le 2\alpha+\sqrt B\theta^{\delta n}.
$$

调大常数吸收有限小规模，证毕。

## 4　直接推论和界限

1. 若 $Z$ 任意加权分布有 $\lceil\delta n\rceil-1$ 阶完全均匀的边缘，按[主稿 §5.2](../s-tier-arena/deliverables/DELIV-03.md) 作 Hadamard 共轭，得到 $Z$ 加独立翻转率 $p>p _ {\rm LP}$ 的噪声后距均匀的总变差为 $e^{-\Omega(n)}$ 。这里不需要 $Z$ 具有线性或均匀支撑。
2. 对 [主稿 §2](../s-tier-arena/deliverables/DELIV-03.md) 的任意近邻正交记录，熵连续性使残余条件熵为 $e^{-\Omega(n)}$ 。在 $p _ {\rm LP}$ 和 $p$ 之间另取固定参数，随后用[整串恢复引理](entropy-to-error.md)即可得 $p$ 时最小整串错误为 $e^{-\Omega(n)}$ 。也能直接以平方根测量和 $\Vert \sqrt A-\sqrt B\Vert _ 2^2\le\Vert A-B\Vert _ 1$ 得出。
3. 由主稿的增量引理， $\limsup_n F_n(\delta,p)\le[h(p _ {\rm LP})-h(p)] _ +$ 。这里先取任意高于 $p _ {\rm LP}$ 的固定参数，再令它下降。临界点的指数小误差不在本证明范围内。
4. 上述逐点邻接方法在该参数处有真正的限制。若 $w$ 是正概率且与 $P=\mathrm{Ber}(p_0)^{\otimes n}$ 的 $\ell^1$ 距离趋零，要求 $Aw\ge\lambda n w$ ，则必有 $\lambda\le2\sqrt{p_0(1-p_0)}+o(1)$ 。证明如下。

固定 $p_0<a'<a<1/2$ ，取 $z$ 上的正测试函数 $g(z)=s^{|z|}$ ，其中 $s=\sqrt{a/(1-a)}<1$ 。由邻接算子对称性，

$$
\lambda\le \frac{\langle w,Ag/n\rangle}{\langle w,g\rangle}
=\mathbb E _ {wg/\langle w,g\rangle}\left[(1-X)s+X/s\right],\qquad X=|z|/n.
$$

在 $X\le a$ 时括号内至多为 $2\sqrt{a(1-a)}$ 。由于 $w(X\le a')=1-o(1)$ ，加权概率在 $X>a$ 的质量至多 $s^{(a-a')n}/(1-o(1))$ ，其贡献趋零。先取上极限，再令 $a\downarrow p_0$ ，即得。该障碍甚至不要求 $w$ 径向，但只限制逐点邻接不等式这一种证明方法。

**文献边界。** 这是经典立方体邻接谱和 Delsarte 正性的方法，相关历史见 [Barg 的比较说明](https://arxiv.org/abs/2609.01860) 和 [Alrabiah–Guruswami §1.5](https://arxiv.org/pdf/2608.09347#page=10)。本文要核对的是调整乘积噪声的稀有尾部后得到的全体零带密度矩阵迹范数结论。方法来源与这个结论的优先权需要分开查证。
