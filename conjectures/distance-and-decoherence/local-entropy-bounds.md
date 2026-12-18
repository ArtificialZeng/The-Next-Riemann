# 任意量子记忆下的熵上界与一个不成立的推广

2026-12-18 · [记号、对偶与猜想 (M)](local-entropy-duality.md) · [复核代码](verify_local_entropy.py) · [输出](local_entropy.txt)

## 1　把二点线性规划用于块矩阵

字母群为 $\mathbb F_2$ 或 $\mathbb F_2^2$ ，其大小为 $q$ 。令 $R$ 为正半定、迹一、近距零带的任意大小块矩阵。写 $D=DR$ 代表其对角块矩阵，本节不再用 $D$ 表示映射。 $R_p=T_pR$ ， $\theta_p=1-qp/(q-1)$ 。令 $\mathcal L_q(n,d)$ 是通常的 Delsarte 线性规划值，变量 $A_j$ 满足

$$
A_0=1,\quad A_j\ge0,\quad A_j=0\ (0<j<d),\quad
\sum_j K _ \ell^{(q)}(j) A_j\ge0\quad(0\le\ell\le n).
$$

这里 $K _ \ell^{(q)}(j)$ 是 $(1+(q-1)z)^{n-j}(1-z)^j$ 中 $z^\ell$ 的系数。目标为极大化 $\sum_j A_j$ 。**不要求 $A_j$ 来自码。**

**有限界。** 若 $0\le p\le1-1/q$ ，则

$$
B _ {n,d,p}\le\log_2\max _ {A\ {\rm feasible}}\sum _ {j=0}^n A_j\theta_p^{2j}
\le \log_2[1+(\mathcal L_q(n,d)-1)\theta_p^{2d}]. \tag{1}
$$

**证明。** 在每一块上限制到对角块的支撑。令 $L=D^{-1/4}R D^{-1/4}$ ， $W _ {xy}=\mathrm{Tr}L _ {xy}L _ {yx}=\Vert L _ {xy}\Vert _ 2^2$ 。矩阵 $W$ 各项非负且半正定。事实上若 $L _ {xy}=V_x^{\ast}V_y$ ，则 $W$ 是 $V_xV_x^{\ast}$ 的 Hilbert–Schmidt Gram 矩阵。故置 $A_j=\sum _ {d_H(x,y)=j}W _ {xy}$ ，得到 $A_0=\sum_x\mathrm{Tr}R _ {xx}=1$ 和零带。 $K _ \ell^{(q)}(d_H(x,y))$ 是所有重量为 $\ell$ 的字符外积之和，与 $W$ 取迹内积非负。于是 $A$ 可行。

最后

$$
S(D)-S(R_p)=D _ {\rm rel}(R_p\Vert D)
\le \log_2\mathrm{Tr}[(D^{-1/4}R_pD^{-1/4})^2]
=\log_2\sum_j A_j\theta_p^{2j}.
$$

中间是二阶夹心 Rényi 相对熵上界。亦可直接用[分块证明](finite-obstruction.md) §2 的分块步骤，取其中的 $A=\tau=R_p,\ U=D^{-1/2}$ ，按此 $U$ 的本征值分块即可；该步骤不要求 $U$ 在原基为标量或 $R_p$ 满秩，可先把 $R_p$ 换成 $(1-\epsilon)R_p+\epsilon D$ 再取极限。取极大值即证。

**进一步可调的界。** 令 $0<r<1-1/q$ ，在同一分块证明中改取 $A=R_r,\tau=R_p$ ，使用把随机相位串映成对 $R$ 的酉共轭的同一信道，有

$$
B _ {n,d,p}\le 2nD _ {\rm bin}(p\Vert r)
+\log_2\max _ {A\ {\rm feasible}}\sum_j A_j\theta_r^{2j}. \tag{2}
$$

此处 $D _ {\rm bin}$ 是二元相对熵，因为两种噪声在非零字母上的条件分布相同。式 (2) 中的 $A_j$ 仍指线性规划变量。两界没有任何关于最小先验或辅助系统的项。

**对原 09 的定量影响。** 取 $\delta=1/2-1/\pi$ ，由 [Salmon，第 2–3 页，定理 1.1](https://arxiv.org/pdf/2610.21263#page=3) 报告的线性规划渐近值 $\log_2\mathcal L_2/n\to1/2$ ，式 (1) 在 $p=0$ 得

$$
0.31623954\ldots=1-h(\delta)\ \le\ \liminf F_n(\delta,0)
\ \le\ \limsup F_n(\delta,0)\ \le\ 0.5 .
$$

此前[第一 MRRW 谱证明](spectral-smoothing.md)给约 $0.51307938$ 。在 $p=0.001$ 时，取 $r=0.00157$ ，式 (2) 与 $\sum A_j\theta_r^{2j}\le1+(\mathcal L_2-1)\theta_r^{2d}$ 给出极限上界小于 $0.49870$ ，此前谱证明约 $0.50167$ 。这里改善的是本项目的熵界，并未改进经典码率线性规划。零噪声下任何只保留上述二点可行性的论证，其松弛问题在这个参数的答案就是 $0.5$ 。要得到猜想值，必须用到松弛丢失的信息。

## 2　四元和二元的无条件指数平滑区

令

$$
a_q(x)=\frac{(q-2)x+2\sqrt{(q-1)x(1-x)}}{q-1},\qquad
r_q(\delta)=\frac{(\sqrt{(q-1)(1-\delta)}-\sqrt{\delta})^2}{q}.
$$

在 $[0,1-1/q]$ 上 $a_q$ 单调递增， $a_q(r_q(\delta))=1-q\delta/(q-1)$ 。**若 $p>r_q(\delta)$ ，则对任意记忆维数， $R_p$ 与 $D$ 的迹范数差统一为 $e^{-\Omega(n)}$ 。** 因[有限对偶](local-entropy-duality.md)，(L) 的态和相应经典带记忆分布也成立。下面补足 [二元证明](spectral-smoothing.md) 所需的修改。

完全随机端点直接成立。取 $r_q(\delta)<p_0<p$ ， $1-q\delta/(q-1)<\lambda<a_q(p_0)$ ，选 $0<u<v<p_0$ 使 $a_q(u)>\lambda$ 。原始噪声每个重量 $j$ 串的质量 $P_j=(1-p_0)^{n-j}(p_0/(q-1))^j$ ，比率 $t=p_0/((q-1)(1-p_0))$ 。让 $b_n=P_n$ ，自右向左设 $b _ {j+1}/b_j=f(j/n)$ ，其中 $f=1$ 在 $[0,u]$ ， $f=t$ 在 $[v,1]$ ，中间线性。只有重量低于 $\lceil vn\rceil$ 的指数小尾部被下调，归一化为 $w$ 。以 $\mathcal A$ 表示除以 $n(q-1)$ 的 Hamming 邻接算子，写 $x=j/n$ 。则

$$
\frac{\mathcal A w}{w}=(1-x)f(x)+\frac{x}{(q-1)f(x)}+\frac{(q-2)x}{q-1}+O(1/n).
$$

误差一致，两端按缺失项为零处理。第一段主项为一，中间段由算术几何平均至少 $a_q(x)$ ，最后一段为递增仿射函数。因此 $\mathcal A w\ge\lambda w$ 。由 Fourier 变换，核

$$
K _ {xy}=(1-q d_H(x,y)/((q-1)n)-\lambda)|\widehat w(x+y)|^2
$$

半正定，因为它来自非负卷积 $(\mathcal A w-\lambda w)\ast w$ 。与 §1 的 $W$ 取迹内积，得到 $\sum _ {x\ne y}W _ {xy}|\widehat w(x+y)|^2\le(1-\lambda)/(\lambda-1+q\delta/(q-1))$ 。追加乘子 $\theta_p/\theta _ {p_0}<1$ ，所有非对角贡献至少有 $d$ 次衰减。用 $\Vert D^{1/4}\Vert _ 4=1$ 和 Schatten Hölder 得到迹范数指数小。改回真实噪声只付出两种相位分布的 $\ell^1$ 差。证毕。

## 3　拒绝过度推广的一个严格反例

**要检验的额外假说。** 在四元系统中对三个非零字符给不同代价 $1,1,w$ 。把 (L) 改为所有非零且总代价 $<n\delta$ 的 Fourier 系数为零。让单位置卷积核在这三个字符上的乘子为 $e^{-s},e^{-s},e^{-ws}$ 。把 (M) 右边机械替成 $[2-V(\delta)-H(\mu_s)] _ +$ ，其中 $V$ 是平均代价不超过 $\delta$ 时四元分布的最大熵。这个额外假说为假。以下反例只用经典信息，排除了可疑的非对易误差。

取 $w=1/100,\ z=1/500,\ s=6/5$ 。令

$$
P=\frac{(1,z,z,z^w)}{1+2z+z^w},\quad
\delta=P_1+P_2+wP_3,\quad
c=e^{-s},\quad f=e^{-ws},\quad
\mu_s=\frac14(1+2c+f,1-f,1-f,1-2c+f).
$$

字符按 $00,10,01,11$ 排序。 $\mu_s$ 是正概率，直接变换得所需乘子。由对 $P$ 的相对熵非负和 $\log z<0$ ， $V(\delta)=H(P)$ 。令 $e=(1-c)/2$ 。[192 位区间核验](local_entropy.txt)给出

$$
H(P)+H(\mu_s)-2>0.0064,\qquad 1-h(\delta)-h(e)>0.0070 .
$$

于是额外假说预言每位置剩余信息趋零。但取二元线性码 $C\subseteq\mathbb F_2^n$ ，距离至少 $\lceil n\delta\rceil$ 且 $\dim C\ge n(1-h(\delta))-o(n)$ 。这由随机校验矩阵与低重量串并合界得到。让四元串每个位置的第一位来自均匀 $C^\perp$ 串，第二位来自独立均匀的二元串。其 Fourier 支撑只有 $(x,0)$ 、 $x\in C$ ，所有非零频率的代价至少 $n\delta$ 。卷积后第一位恰受翻转率 $e$ 的独立噪声，第二位仍均匀且独立。总熵至多 $n+n h(\delta)+n h(e)+o(n)$ ，所以实际保留每位置至少 $0.0070-o(1)$ 比特。

由[对应的 Bell 编码](local-entropy-duality.md)也可将它翻译成带量子记忆的 Pauli 方向反例，依对偶配对重标 Pauli 轴即可。各向同性的 (M) 和原 09 不受此例影响。这个例子解释了只计算整个球体积为何有风险，信息可以只落在一个代价与噪声搭配特殊的子群中。

## 4　复算

在本目录运行 python3 verify_local_entropy.py。需要 NumPy 和 python-flint，断言必须启用。临界点和反例两组不等式用 Arb 区间算术，其余双向变换是带固定种子的浮点回归检查。任意维数的结论依赖上面的证明。对称版本若被否决，需要满足原先的未加权汉明条件。改变代价函数的反例不够。
