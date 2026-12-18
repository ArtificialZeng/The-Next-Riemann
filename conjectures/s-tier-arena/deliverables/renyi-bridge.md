# 从猜中一串到识别整体结构　汉明图上整段 Rényi 阶数的精确转换

2026-12-18 · 独立推导，待复核 · [局部完全随机](local-entropy-duality.md) · [两个端点的分离](endpoint-and-entropy.md) · [36 组浮点复检](verify_renyi.py) · [运行结果](renyi.txt)

**问题。** 09 约束的是普通熵，而最大单点概率属于无穷阶熵。两者之间变化的量有什么意义？本稿给出从普通熵到无穷阶熵的统一表达，图上恰好从最小 Holevo 容量走到 Lovász 数。前两篇出现的两种不同估计正好落在它的不同阶数。

## 1　有限长度恒等式

采用 [局部完全随机稿](local-entropy-duality.md) 的字母群和噪声， $q=2,4$ ， $N=q^n$ 。设 $1<r<\infty$ ， $S_r(A)=(1-r)^{-1}\log_2\mathrm{Tr} A^r$ ，输入为密度矩阵。这里的条件量**始终取两个 Rényi 熵之差**，不替换成其他条件 Rényi 熵。设

$$
m_r(p)=\inf _ {Y,F}\left[S_r(Y+Z,F)-S_r(F)\right]
$$

其中 $Y$ 为经典 $q$ 元串， $F$ 为任意有限维量子系统，任意少于 $d$ 个位置均匀且与 $F$ 独立。 $Z$ 是独立噪声。设 $\alpha=1/r$ ，令

$$
\log_2\Theta _ {\alpha,p}=
\inf _ {\omega,\sigma}\max_x D _ \alpha(\omega_x\otimes\Psi_x(p)\Vert \sigma),\qquad
D _ \alpha(\rho\Vert\sigma)=\frac{\log_2\mathrm{Tr}\rho^\alpha\sigma^{1-\alpha}}{\alpha-1}.
$$

$\omega_x$ 是任意混态，近距异点支撑正交， $\Psi_x(p)=|\psi_x(p)\rangle\langle\psi_x(p)|$ 为前稿 §2 第 3 项的纯态。中心 $\sigma$ 为信号所在共同空间的密度矩阵，允许以正定矩阵逼近。 $p=0$ 时这正是 [Mghirbi–Douglas 定义 2.2](https://arxiv.org/pdf/2610.20775#page=9) 的远距图 $\vartheta _ \alpha(G _ {\rm far})$ 。加噪时半径的定义包含指定的附加纯态，不声称此时仍为通常的图参数。

**定理。** 令 $R$ 取任意块大小的近距零带密度矩阵， $D$ 是保留对角块， $T_p$ 是前稿的距离乘子。则

$$
\boxed{\quad \log_2\Theta _ {1/r,p}=m_r(p)
=\log_2 N-\sup_R\big[S_r(DR)-S_r(T_pR)\big].\quad} \tag{R}
$$

等价地，取不全为零的正半定算符族 $A_x$ ，要求 $A_x A_y=0$ 当 $0<d_H(x,y)<d$ 。大小、秩、迹皆自由。则

$$
\log_2 N-m_r(p)=\frac1{r-1}\log_2
\sup _ {A_x}\frac{\mathrm{Tr}[(\sum_x A_x\otimes\Psi_x(p))^r]}{\sum_x\mathrm{Tr} A_x^r}. \tag{S}
$$

算符是有限维的，最优值使用上确界。 $r=1$ 的 (R) 直接用 [前稿 §2](local-entropy-duality.md) 的熵证明，无需交换极限和上确界。

**步骤一。** 对任一 cq 阵列在标签寄存器上 Fourier 共轭，得到 $R$ ， $DR=I/N\otimes\rho_F$ ， $T_pR$ 与输出 cq 态酉等价。反向取均匀相位轨道 $U_yRU_y^{\ast}$ ，平均态 $DR$ ，加噪后条件态均与 $T_pR$ 酉等价。因此两方向都有 $S_r(Y+Z,F)-S_r(F)=\log_2 N+S_r(T_pR)-S_r(DR)$ 。这也使得计算 $m_r$ 时可要求 $Y$ 全局均匀。对 $q=4$ 同样可用前稿的 Bell 基和 Pauli 轨道，两方向的条件熵差仍相差 $n$ ，因为只用了张量乘完全混合态、酉共轭与正交块。

**步骤二。** 分解 $R _ {xy}=L_x^{\ast} L_y$ ，取 $A_x=L_xL_x^{\ast}$ ，则 $\mathrm{Tr}(DR)^r=\sum_x\mathrm{Tr}A_x^r$ ， $\mathrm{Tr}(T_pR)^r=\mathrm{Tr}[(\sum_x A_x\otimes\Psi_x(p))^r]$ 。反向取 $L_x=\sqrt{A_x}$ ，再整体归一化，商不变。于是 (S) 成立。

**步骤三。** 对一组允许的信号 $\rho_x=\omega_x\otimes\Psi_x$ ，记 $M=N^{-1}\sum_x\rho_x^\alpha$ 。对任意中心，最小重叠至多平均重叠

$$
\min_x\mathrm{Tr}\rho_x^\alpha\sigma^{1-\alpha}
\le\mathrm{Tr}M\sigma^{1-\alpha}\le(\mathrm{Tr}M^r)^{1/r}
$$

由 Schatten Hölder 得最后一步，因 $\alpha<1$ ，这是最坏散度的**下界**。置 $A_x=\omega_x^\alpha$ 则 $\sum_x\mathrm{Tr}A_x^r=N$ 。若 (S) 中的上确界为 $K_r$ ，则 $\mathrm{Tr}M^r\le N^{1-r}K_r$ ，故每一组的半径至少 $\log_2N-(r-1)^{-1}\log_2 K_r$ 。

反向取任意候选 $A_x$ ，缩放至 $\sum_x\mathrm{Tr}A_x^r=1$ ，定义 $B_x=\bigoplus_u A _ {x+u}$ 。则 $\mathrm{Tr}B_x^r=1$ ，近距约束保持。取 $\omega_x=B_x^r$ 。每个旗标 $u$ 块中 $\sum_x A _ {x+u}\otimes\Psi_x$ 与 $\sum_x A_x\otimes\Psi_x$ 酉等价，因为输入平移只改变附加纯态的相位。于是用 $B$ 的商与原商相同。新信号族是平移协变的，取中心 $\sigma=M^r/\mathrm{Tr}M^r$ ，它对平移不变，全部重叠相等，Hölder 也取等。必要时在全空间加入趋零的均匀噪声。最后令商趋上确界即证。关于量子 Rényi 容量一般理论可参见 [Mosonyi–Hiai](https://arxiv.org/abs/0912.1286)。本证明不假设优化中心一定为完全混合态。

## 2　端点与二阶

当 $r=\infty$ ，直接令 $S _ \infty(\rho)=-\log_2\Vert \rho\Vert _ {\rm op}$ 。对任一 cq 态的加噪输出正块 $B_y$ ，取使 $\Vert B_y\Vert _ {\rm op}$ 最大的标签及其最大本征向量 $v$ 。对记忆作这一方向的投影，按该结果条件化后，原标签仍满足所有低阶均匀约束。该标签的加噪概率为 $\Vert B_y\Vert _ {\rm op}/\langle v|\rho_F|v\rangle\ge\Vert B_y\Vert _ {\rm op}/\Vert \rho_F\Vert _ {\rm op}$ 。故最优值无需量子记忆，正是经典加噪最大单点质量的负对数。特别在 $q=2,p=0$ ，由[相邻根证明](endpoint-and-entropy.md)得 $m _ \infty(0)=\log_2\vartheta(G _ {\rm far})$ 。这是独立的端点证明，不对任意维度的收敛作一致性假设。

当 $r=2,p=0$ ，

$$
N/\vartheta _ {1/2}(G _ {\rm far})=
\sup\left\lbrace \sum _ {xy}W _ {xy}:\ W _ {xy}=\mathrm{Tr}A_x A_y,\quad A_x\succeq0,\quad
\mathrm{Tr} W=1,\quad W _ {xy}=0\ \text{若 }0<d_H(x,y)<d\right\rbrace .
$$

因为正矩阵间的迹内积为零等价于支撑正交。右侧是近距图上把 Gram 向量要求为正半定矩阵的 theta 优化，相关矩阵锥见 [Laurent–Piovesan](https://arxiv.org/abs/1312.6643)。若文献采用实矩阵，可用实化再除以 $\sqrt2$ 保持迹内积。允许闭包时应另核对零约束与取闭包的顺序。此处只取确切有限分解的上确界。放宽到任意非负半正定 $W$ 得 [Delsarte 上界](local-entropy-bounds.md)，丢掉的恰是存在一套正矩阵 Gram 因子的要求。

## 3　一个可判别的新问题

在无噪声下， $m_r(0)$ 由 (R) 随 $r$ 增大单调不增。这个结论针对所有输入的下确界，不要求每个固定输入的熵差都有此单调性。由[已证分离](endpoint-and-entropy.md)，在 $\delta_c=1/2-1/\pi$ ，无穷阶给每位 $0.439284\ldots$ ，二阶至少 $0.5$ ，增强假说在一阶预言 $0.683760\ldots$ 。

最有信息量的下一步是确定 $K_2$ 的指数能否严格低于非负半正定松弛的 $1/2$ 。若能给出任一固定 $\epsilon>0$ 的改进，则在同一点不仅改善 09 的零噪声界，还给出了不同于单位阶 Holevo 下界的路径。若能构成逼近 $1/2$ 的正矩阵族，说明二阶方法本身仍然损失线性量。任何一面都不会直接证明或反驳 (M)。尤其不能把一阶熵和二阶熵未经证明地画等号。
