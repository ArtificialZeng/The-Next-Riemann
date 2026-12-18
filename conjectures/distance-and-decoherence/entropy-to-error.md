# 从次线性条件熵到整串恢复

2026-12-18 · 独立引理，供交叉审读 · 除特别说明外熵以比特计

令 $X$ 取值于 $\{0,1\}^n$，先验 $p_x$ 任意。手中的记录是给定 $X=x$ 时的纯态 $|v_x\rangle$。假设有 $d>0$ 使得

$$
0<d_H(x,y)<d\quad\Longrightarrow\quad\langle v_x,v_y\rangle=0 .
$$

这只要求距离近的不同串能两两准确区分，远处可以完全相同。允许连续附加任意独立的逐位纯态记录。给每位再附一对内积为 $1-s$ 的单位向量，$0<s\le1$，得到增强记录 $V'$。下列估计对任意先验成立。

**引理。** 设 $P_e^*(X|V')$ 是使用任意联合测量的最小整串错误概率，则

$$
P_e^*(X|V')\le \frac{4\ln 2}{sd}\,H(X|V).
$$

特别地，$d\ge\delta n$、$H(X|V)=o(n)$ 时，增加任意固定强度的这种读数都使整串可恢复，误差趋于零。这里没有算法效率保证。

## 一　局部正交性如何约束整串错误

删掉先验为零的行列。记 $\rho_{xy}=\sqrt{p_xp_y}\langle v_x,v_y\rangle$，$D=\operatorname{diag}\rho$，$A=\sqrt\rho$。用 $\|\cdot\|_2$ 表示 Hilbert–Schmidt 范数。平方根测量（PGM）给出真实串和猜测串的联合分布 $|A_{xy}|^2$。确实，若 $L$ 的第 $x$ 列为 $\sqrt{p_x}v_x$，则 $L^*(LL^*)^{-1/2}L=\sqrt{L^*L}$，逆在支撑上取。记 $M=\sum_{x,y}d_H(x,y)|A_{xy}|^2$。

**2026-12-18 修订。** [第三轮审查](../s-tier-arena/reviews/ACCEPTANCE-03.md)正确指出，旧证明在非均匀先验时错误交换了 $D^{-1/2}$ 与截断矩阵。以下用局部主子矩阵的不等式重证，结论和常数不变。

记 $q_x=\sqrt{p_x}$，$F=\sqrt D$，$N_x=\{y:d_H(x,y)<d/2\}$，$r=\sum_x\sum_{y\notin N_x}|A_{xy}|^2$。固定 $x$，写 $N=N_x$、$S=A_{N,N}$、$F_N=F_{N,N}$。因为 $N$ 的直径严格小于 $d$，

$$
S^2\preceq S^2+A_{N,N^c}A_{N^c,N}=(A^2)_{N,N}=D_{N,N}=F_N^2.
$$

由正平方根的算子单调性，$0\preceq S\preceq F_N$。于是 $T=F_N^{-1/2}S F_N^{-1/2}$ 满足 $0\preceq T\preceq I$，由 $T^2\preceq T$ 合同变换得到 $S F_N^{-1}S\preceq S$。取中心 $x$ 的对角元，乘以 $q_x$，再对所有中心求和，得

$$
\sum_x q_x A_{xx}\ge
\sum_x\sum_{y\in N_x}\frac{q_x}{q_y}|A_{xy}|^2
\ge \sum_x\sum_{y\in N_x}|A_{xy}|^2=1-r.
$$

第二个不等式把每对 $(x,y)$ 与 $(y,x)$ 合并，使用 $q_x/q_y+q_y/q_x\ge2$。因此 $\|A-F\|_2^2=2-2\sum_xq_x A_{xx}\le2r$，且 $M\ge rd/2$。得到

$$
P_e^*(X|V)\le P_e^{\rm pgm}
=\sum_{x\ne y}|A_{xy}|^2
\le\|A-F\|_2^2\le 2r\le 4M/d. \tag{1}
$$

不能直接从 $\rho$ 在近处为零推断 $A$ 在近处也为零。上面这一步专门处理开平方填充零元的问题。

## 二　随机揭示坐标

令 $\Delta_i$ 抹去矩阵中 $x_i\ne y_i$ 的项，$\Delta_J=\prod_{i\in J}\Delta_i$，$S$ 是 von Neumann 熵。对任意密度矩阵 $\tau$，写 $M_i(\tau)=\sum_{x_i\ne y_i}|(\sqrt\tau)_{xy}|^2$。有

$$
S(\Delta_i\tau)-S(\tau)=D_{\rm rel}(\tau\Vert\Delta_i\tau)
\ge -2\log_2\operatorname{Tr}(\sqrt\tau\sqrt{\Delta_i\tau})
\ge -\log_2(1-M_i(\tau))\ge M_i(\tau)/\ln 2 .
$$

第一步是不变块上的迹恒等式。中间的相对熵界可直接证明。设 $\tau,\sigma=\Delta_i\tau$ 的本征值为 $a_j,b_k$，本征向量为 $e_j,f_k$。在概率 $a_j|\langle e_j,f_k\rangle|^2$ 下对 $\sqrt{b_k/a_j}$ 应用对数凹性即得。第二个不等式用 $\sqrt{\Delta_i\tau}$ 只在同位块内非零，再用 Cauchy–Schwarz。

令 $J_t$ 以概率 $t$ 独立选入每个位，$g(t)=\mathbb E S(\Delta_{J_t}\rho)$。对有限多项式逐项求导，有

$$
(1-t)g'(t)
=\mathbb E\sum_i[S(\Delta_i\Delta_{J_t}\rho)-S(\Delta_{J_t}\rho)]
\ge \frac{1}{\ln 2}\mathbb E\sum_i M_i(\Delta_{J_t}\rho).
$$

$\Delta_J\rho$ 正是附加了正交记录 $|x_J\rangle$ 的纯态族的 Gram 矩阵，仍有同一距离零带。对每个 $J$ 应用 (1)。记随机揭示且告知 $J_t$ 的最优平均整串错误为 $e(t)$。多给信息不会变差，故 $e(t)$ 不增，且

$$
H(X|V)=S(D)-S(\rho)\ge g(s)-g(0)
\ge \frac{d}{4\ln 2}\int_0^s e(t)\,dt
\ge \frac{sd}{4\ln 2}e(s).
$$

最后，内积 $1-s$ 的二元纯态可等距写成 $\sqrt{1-s}|\ast\rangle+\sqrt{s}|b\rangle$，其中 $|\ast\rangle,|0\rangle,|1\rangle$ 两两正交。测量这份额外记录即以概率 $s$ 揭示准确位，失败时只给擦除符号，与位值无关。故 $P_e^*(X|V')\le e(s)$，证毕。

## 三　矩阵形式

给定任一密度矩阵 $\rho$，取 $p_x=\rho_{xx}$ 并由其 Gram 分解恢复纯态族。任一零对角元的整行整列均为零。令 $\mathcal D_p(\rho)_{xy}=(1-2p)^{d_H(x,y)}\rho_{xy}$，$0\le p<q<1/2$。从 $p$ 到 $q$ 对应 $s=1-(1-2q)/(1-2p)$。

若 $S(D)-S(\mathcal D_p\rho)=o(n)$ 且 $d\ge\delta n$，则上述结论在 $q$ 给出最优整串错误 $o(1)$，还可直接推出 $\|\mathcal D_q\rho-D\|_1=o(1)$。将最优测量通过等距扩张实现为投影测量。每个加权态向量投影到其正确输出子空间后，列矩阵 $L$ 变成列两两正交的 $L_0$，且 $\|L-L_0\|_2^2=P_e^*$。于是

$$
\|L^*L-D\|_1\le (\|L\|_2+\|L_0\|_2)\|L-L_0\|_2+\|L_0^*L_0-D\|_1
\le2\sqrt{P_e^*}+P_e^* .
$$

所有估计都与记录空间维度、非零先验的最小值无关。反过来，迹范数趋零蕴含熵差 $o(n)$，这是维数至多 $2^n$ 的熵连续性。转换需要任意小的固定参数余量，不声称在临界点仍可无损转化。
