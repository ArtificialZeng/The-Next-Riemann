# 修订附录 · 从速度分布匹配两棵树

2026-12-18。补充 [trees.md](trees.md) §§1–4 的证明草稿。[原猜想](proposal.md)原样保留。本文只处理理想分枝过程及其线性传播。下文一切条件起始速度均按 $M$ 几乎处处解释。假设原稿 §§2–4 的谱和鞅结论，记 $S_t=e^{tL}$ ， $c=\Vert h\Vert _ 2^2$ ， $\int h\thinspace dM=1$ 。取绝对值改善 Rayleigh 商的论证直接用 $G+K-\nu$ ，其中 $G$ 核非负、 $K$ 核几乎处处严格正，取绝对值保持乘法算子的二次型域。碰撞耗散中的平方无需逐点比较。

## 1. 从一阶矩到随机经验测度

在 F 树给根一个正负号。同一次替换中 $v',w'$ 两个子代继承符号， $w$ 子代反号。记 $Z_t(f)$ 为叶子上 $f$ 的和， $D_t(f)$ 为带符号的和。单根初速依 $M$ 分布。对每个固定的 $|f|\le C h$ ，以下是理想树的结论，收敛取 $L^1$ 。

$$
e^{-\lambda t} Z_t(f)\ \longrightarrow\
W_F\thinspace\langle h,f\rangle_M/c,\qquad
e^{-\lambda t} D_t(f)\ \longrightarrow\ 0. \tag{A}
$$

**证明。** 带符号的一阶矩半群为 $R_t=e^{t(G-K-\nu)}$ ，初始负根再乘以负号。可按第一次分枝展开，逐项由无符号级数控制。原稿二次型给出

$$
\langle f,(G-K-\nu)f\rangle=-\tfrac14\iint(f'+f _ {\ast}'-f-f _ {\ast})^2\thinspace M(dv)dK_v\le0 .
$$

所以 $\Vert R_t\Vert _ {2\to2}\le1$ 。这只控制条件均值。要处理随机和，固定 $r>0$ ，在 $u=t-r$ 时截断，对每个现存叶子独立运行剩余 $r$ 。用 $B_r(v)=\mathbb E_v Z_r(h)^2$ 。由原稿 §4 的平方跳跃补偿，

$$
e^{-2\lambda r}B_r=h^2+\int_0^r e^{-2\lambda a}S_a Q\thinspace da .
$$

右边在 $L^2(M)$ 中一致有界，因 $h^2,Q\in L^2$ 且 $\Vert S_a\Vert \le e^{\lambda a}$ 。该恒等式可先在有界初态密度下用鞅等距，再对起点析取条件期望。于是两种和归一化后的条件方差之期望都至多

$$
C^2 e^{-2\lambda t}\langle 1,S_u B_r\rangle\le C' e^{-\lambda u}.
$$

去掉条件均值的误差因此在 $L^2$ 趋零。对无符号和的条件均值，将 $f$ 分成沿 $h$ 的投影和 $f _ \perp$ 。投影部分由原稿的鞅极限给出。剩余项的 $L^1$ 范数至多

$$
e^{-\lambda u}\langle1,S_u|e^{-\lambda r}S_r f _ \perp|\rangle
\le\Vert e^{-\lambda r} S_r f _ \perp\Vert _ 2
\le e^{-\delta r}\Vert f _ \perp\Vert _ 2,
$$

其中 $\delta>0$ 是顶谱间隙。对带符号和的条件均值，用 $|R_r f|$ 代替 $|S_r f _ \perp|$ ，得到 $e^{-\lambda r}\Vert f\Vert _ 2$ 。先令 $u$ 、再令 $r$ 趋于无穷即得 (A)。也可令 $r=t/3$ ，得带符号部分归一化后的 $L^1$ 上界 $O_f(e^{-\lambda t/3})$ 。这不是最优速率主张。审查稿的 $e^{-\lambda t}$ 比值可用于归一化带符号的**一阶矩**，上述论证没有把它提升为样本路径速率。

## 2. 只除一次 $c$

两边各 $m$ 个独立根，正负各半。将 (A) 在所有根相加后取和差各半。对于任一侧和每个上述固定测试函数，有

$$
e^{-\lambda t_1}\sum _ {\text{该侧}} f(v_j)
\ \longrightarrow\ A_m\thinspace\langle h,f\rangle_M/c .
$$

取 $f=1$ 给出普通计数的系数 $A_m/c$ ，取 $f=h$ 给出加权计数的系数 $A_m$ 。有限经验测度是原子测度。这里的 $hM$ 是测试函数意义下的极限，不能在有限时刻把它当作经验测度的逐点密度。

为明确匹配到底额外假设了什么，考虑一个理想接口。给定 $A_m$ ，让独立 B 树每个叶子速度 $v$ 的存活概率为 $\exp[-a_N h(v)]$ ，叶子条件独立，其中 $a_N=A_m e^{\lambda t_1}/(Nc)$ 。则其联合存活概率是

$$
\mathbb E_B\exp[-a_N Z _ {t_2}^B(h)]\to \Phi(e^s A_m/c)
$$

只要 $t_1,t_2\to\infty$ 且 $\lambda(t_1+t_2)=\log N+s$ 。直接应用 B 的鞅极限和有界收敛。若改为 $\max(0,1-a_N h)$ ，乘积差至多 $a_N^2 Z _ {t_2}^B(h^2)$ ，其均值为 $O(e^{-\lambda t_2})$ ，用 $h^2\in L^2$ 及 $\mathbb E A_m^2<\infty$ 。两种接口给出相同极限。将 $h$ 错换成常数 $1$ 则确会再投影一次。

**仍缺的定理。** (A) 只对固定测试成立。它不允许直接在越来越窄的碰撞管或越来越多的随机叶子上评价经验测度。要证明 08，需要真实硬球的前后探索交会时，给定极限权重，零次有效交会的概率确为上述指数，并控制共同祖先、漏碰、回碰及空间集中。单份气体的平衡性不足以推出这一点。

## 3. 空间模式有间隙，但数值大小需要另证

在理想线性传播中把 $h$ 归一成单位向量 $e$ 。令 $A _ \xi=L-\lambda-i\xi V$ ， $V(v)=\hat k\cdot v$ ， $\xi=2\pi|k|\ge2\pi$ 。则存在与 $k$ 无关的 $C,\eta>0$ 使 $\Vert \exp(t A _ \xi)\Vert \le C e^{-\eta t}$ 。

**证明。** 取复 Hilbert 空间，内积第二项线性。乘法部分 $-\nu-\lambda-i\xi V$ 的域为 $D(\nu)$ ，加上有界 $G+K$ 后生成半群，耗散给出压缩性。若时间一的范数无统一严格收缩，取单位初态的解 $f$ 形成序列，末态范数趋一。对各自方向写 $f=a e+g$ ， $g\perp e$ ， $b=\langle Ve,f\rangle$ 。耗散和谱隙给出 $\int_0^1\Vert g\Vert ^2\to0$ ，而 $\int_0^1 |a|^2\to1$ 。由径向性 $\langle Ve,e\rangle=0$ ，故 $b\to0$ 于 $L^2[0,1]$ 。多项式界保证 $Ve\in D(L)$ ， $V^2e\in L^2$ ，各方向范数一致有界。弱方程为

$$
a'=-i\xi b,\qquad b'=\langle(L-\lambda)Ve,g\rangle-i\xi\big(\sigma^2 a+\langle V^2e,g\rangle\big),
\quad\sigma^2=\Vert Ve\Vert ^2>0 .
$$

将第二式乘以 $\chi\bar a/\xi$ 积分， $\chi$ 为任意固定光滑非负非零紧支撑函数，支撑包含于 $(0,1)$ 。左侧分部积分后由 $\Vert \chi'\Vert _ \infty\Vert b\Vert _ {L^1}/\xi+\Vert \chi\Vert _ \infty\Vert b\Vert _ {L^2}^2$ 控制，右侧除 $-i\sigma^2\int\chi |a|^2$ 外各项趋零。该积分却趋于 $\int\chi>0$ ，矛盾。密度逼近允许一般初态。迭代时间一的严格收缩即得结论。

这补上了只用实部二次型无法推出的一致间隙。它未给出 $1.8$ 、 $0.12$ 或有限气体的非线性误差常数。

## 4. 允许分格与粒子数同时增长的匹配检验

这里补强第二节的**理想接口**。前向与后向树的叶子在单位环面以各自速度匀速直线传播，分枝发生在母粒子的位置。后向树反向传播。每根的初态边缘为 $\mu=dx\thinspace M(dv)$ ，成对的前向根可以共享位置。后向根及其树独立于所有前向树。以下仍限定 $m$ 固定。令 $h(x,v)=h(v)$ 。

在 $L^2(\mu)$ 上，空间一阶矩半群 $U_t$ 的生成元为 $\pm v\cdot\nabla_x+L$ 。第一事件展开与 [trees.md 第四节](trees.md) 相同，自由段加平移，不改变范数。沿树的符号差把 $L$ 换成 $G-K-\nu$ ，故其半群为压缩。按空间作 Fourier 分解，第三节及零频谱隙给出某个 $0<\eta\le\lambda$ 和 $C<\infty$ ，

$$
\Vert e^{-\lambda t}U_t-\Pi\Vert _ {2\to2}\le C e^{-\eta t},
\qquad \Pi f=h\langle h,f\rangle _ \mu/c .
$$

这里还可取 $\Vert e^{-\lambda t}U_t\Vert _ {2\to2}\le1$ 。每个空间频率上输运项的实二次型为零，解的平方范数导数至多为 $2\lambda$ 倍平方范数。先对生成元域中的有限 Fourier 和积分，再用稠密性延拓。这说明下文式 (B) 证明中的常数一来自耗散性，并不需要输运半群自伴。

取任意 $J$ 个等 $\mu$ 质量的格子， $f_j=\sqrt J\thinspace 1 _ {C_j}$ ， $b_j=\int _ {C_j}h\thinspace d\mu$ 。一侧前向叶数记 $F_j(t)$ ，后向叶数记 $B_j(t)$ 。令 $H_j=\sqrt J b_j$ 。两种情形分别取 $(Y_j,W)=(F_j,A_m)$ 或 $(B_j,W_B)$ 。有以下**一致误差界**，常数不依赖分格，

$$
\mathbb E\Big\Vert \big(\sqrt J e^{-\lambda t} Y_j(t)\big) _ j-W H/c\Big\Vert _ {\ell^2}
\le C_m\sqrt J\thinspace\big(e^{-\lambda u/2}+e^{-\eta r}\big),\qquad t=u+r .
\tag{B}
$$

证明先对单根进行。在 $u$ 时截断，用第一节的独立子树论证。所有分量条件方差相加时，对每棵余树用

$$
\sum_j |Z_r(f_j)|^2\le J Z_r(1)^2\le J c_0^{-2}Z_r(h)^2,\qquad c_0=\inf h>0.
$$

带符号和也有同一上界。故归一化后的总条件方差的期望至多 $CJ e^{-\lambda u}$ 。对条件均值，令 $g_j=(e^{-\lambda r}U_r-\Pi)f_j$ 。三角不等式和一阶矩公式给出余项的平均向量长度上界

$$
e^{-\lambda u}\left\langle 1,U_u\Big(\sum_j|g_j|^2\Big)^{1/2}\right\rangle _ \mu
\le \Big(\sum_j\Vert g_j\Vert _ 2^2\Big)^{1/2}\le C\sqrt J e^{-\eta r}.
$$

对符号差改用归一化的压缩半群，无投影项。投影项中用终值替换时刻 $u$ 的鞅，平方跳跃补偿积分从 $u$ 起算给出均方误差 $O(e^{-\lambda u})$ ，且 $\Vert H\Vert _ 2\le\sqrt c$ 。各根分别估计后求和差，得 (B)。

现在取 $t_1=t_2=(\log N+s)/(2\lambda)$ ， $\theta=\eta/\lambda$ ， $r=t_i/(1+2\theta)$ 。取嵌套、等质量、生成相空间 Borel 族的分格，满足

$$
J=J_N\longrightarrow\infty,\qquad J=o\big(N^{\theta/(1+2\theta)}\big).
$$

例如对三个位置坐标和经高斯分布函数变换的三个速度坐标轮流二分，取 $J$ 为不超过 $(\log N)^2$ 的最大二次幂即可，无须知道谱隙数值。于是 (B) 的右端趋零。每格库容 $n_j=N/J+O(1)$ ，总数为 $N$ 。由两个向量的 $\ell^2$ 范数均为 $O_P(1)$ 及 $\Vert H\Vert _ 2^2\to c$ ，

$$
\max_j\frac{F_j+B_j}{n_j}=O_P\big(\sqrt{J/N}\big),\qquad
\sum_j\frac{F_j B_j}{n_j}\ \xrightarrow{\ P\ }\ e^s A_mW_B/c .
$$

第二式用两向量的内积，取整引起的相对误差为 $O(J/N)$ 。在格内均匀无放回、格间独立的配对规则下，零交会概率的负对数与上式的和之差至多为该和乘以首式最大值的常数倍，概率趋一。因此条件于两树的零交会概率在 $L^1$ 趋于 $\exp(-e^s A_mW_B/c)$ ，再对独立后向树积分就得到 $\Phi(e^s A_m/c)$ 。这里把同一组无限树用于各个 $N$ 。

**边界。** 这一步允许位置与速度同时细化，消除了必须先固定格数再过极限的要求。它既未达到直径 $N^{-1/2}$ 的碰撞面分辨率，也未从确定性流证明格内均匀无放回。由真实探索史推导条件交会概率仍是缺口。
