# 第 10 题 · 素数域上的局部平方根律

[英文主命题](10-square-root-law.md) · [作者中文短版](10-local-square-root.zh.md) · [英文专论 I：全特征平方根正则性](algebraic-regularity-1-2.md)（ $q^{-1/2}$ ） · [英文专论 II：局部近似刚性、量子通信权衡与拉回障碍](local-rigidity-and-communication.md) · [英文专论 III：存在量词严格扩充与唯一三次根核](quantifier-hierarchy-and-cubic-kernel.md) · [英文专论 IV：残差约束网络阈值与单子集闭游走等价律](local-pattern-counting.md) · [终审验收报告](../s-tier-arena/reviews/ACCEPTANCE-13.md)

**在素数域 $\mathbb F_p$ 上，把任意一条固定的一阶环公式（允许嵌套量词与域参数）算出的函数套上任意乘性特征，扣除有界多个秩一退化项之后，Weil–Deligne 的平方根谱抵消能否遗传到每一个微观与介观子矩阵？**

这是本仓库目前位列 **全榜第 1 名** 的旗舰候选命题（项目内部最高等级：**`S` 级架构候选 / `S-candidate`**，严格位居第 `09` 题 `A+` 之上；按学术准则，外部历史地位不作自封）。

## 精确命题与已证的两端夹逼基准

固定纯一阶环语言 $\mathcal L _ {\mathrm{ring}} = (+,\times,=,0,1)$ 中的公式 $\Phi(x,y,z;\mathbf c)$ （不含顺序、外部子集谓词或随 $p$ 增长的描述）。对奇素数 $p$ ，取任意使 $\Phi$ 定义全函数 $f:\mathbb F_p^2\to\mathbb F_p$ 的域参数 $\mathbf c$ 及任意乘性特征 $\chi\bmod p$ （含主特征，统一令 $\chi(0)=0$ ），记 $K _ {xy} = \chi(f(x,y))$ 及局部谱比值

$$
\Lambda(M) := \max _ {\varnothing\ne A,B\subseteq\mathbb F_p}\frac{\Vert M _ {A,B}\Vert _ {2\to 2}}{\sqrt{\max(|A|,|B|)}} .
$$

* **已证全局基准定理 `(G)` 与全特征 $q^{-1/2}$ 代数及非交换算术正则性英文独立专论（[`algebraic-regularity-1-2.md`](algebraic-regularity-1-2.md)）：** 在任意特征有限域 $\mathbb F_q$ 与任意维数 $V\subseteq\mathbb F_q^m, W\subseteq\mathbb F_q^n$ 上**无条件证出**切范数–算子范数尖锐二分（要么 $\Vert 1_E-\rho J\Vert _ {\mathrm{op}}\le C_M\sqrt{vw/q}$ ，要么归一化切范数 $\ge c_M$ ）：不仅在任意特征、任意维数下解决了**陶哲轩 `arXiv:1211.2894` 例 7 后的 $q^{-1/2}$ 正则性公开问题**，还将 **Pillay–Stonestrom（2026 年 2 月，`arXiv:2412.11206`）** 可定义群非交换算术正则性的 Fourier 界从 $O_M(q^{-1/8})$ 升级至最优 $O_M(q^{-1/2})$ （四圈拟随机性从 $q^{-1/2}$ 升至 $q^{-1}$ ），并给出混合加乘特征扭转的全局有界秩平方根界（`Tao Remark 8`）与二维 $B\otimes J_p$ 抗任意固定秩的局部反例。
* **主猜想 `(L)`（局部平方根律）：** 存在仅依赖 $\Phi$ 的有限整数 $r = r(\Phi)$ ，使对任意 $\varepsilon > 0$ 存在 $C _ {\Phi,\varepsilon}$ ，对一切素数 $p$ 、全函数参数 $\mathbf c$ 与乘性特征 $\chi\bmod p$ ，都有

  $$\boxed{\quad \inf _ {\mathrm{rank} _ {\mathbb C} D \le r}\ \Lambda(K - D) \ \le \ C _ {\Phi,\varepsilon}\thinspace p^\varepsilon . \quad} \tag{L}$$

* **已证超多对数下界 `(11)`（[`DELIV-06.md` §2.2](../s-tier-arena/deliverables/DELIV-06.md)）：** 即便对最简差核 $K _ \chi = (\chi(x-y))$ ，利用小素数平滑因子正交放大亦**无条件成立**

  $$\max _ {\chi\ne 1}\inf _ {\mathrm{rank} _ {\mathbb C}D\le r}\Lambda(K _ \chi - D) \ \ge \ \exp\left(c_1\frac{\sqrt{\log p}}{\log\log p}\right) ,$$

  证明当允许特征变化时，一致上界**绝不可能收紧为任何固定次幂的多对数 $(\log p)^C$**（注：`(11)` 仅给出排除固定多对数损失的下界，不主张匹配上界或刷新大特征和纪录）。
* **已证同谱证明屏障（[`DELIV-05.md` §7.1](../s-tier-arena/deliverables/DELIV-05.md)）：** 未归一化加性 Fourier 阵 $F _ {xy}=e^{2\pi i xy/p}$ 与缩放 Haar 随机酉阵 $\sqrt p U$ 拥有完全相同的全局奇异值谱与逐元模界，但前者 $\inf _ {\mathrm{rank}D\le r}\Lambda(F-D)\gg_r p^{1/4}$ 而后者为 $O(\sqrt{\log p})$——单凭全局奇异值与逐元模界绝无可能证明 `(L)`；同理平方素数幂域 $\mathbb F _ {s^2}$ 因真子域 $\mathbb F_s$ 亦在 $q^{1/4}$ 处失效。

## 仅由 $f(x,y)=x-y$ 导出的五大领域连锁推论

| 领域 | 严格导出的定量后果 | 突破的经典屏障 |
|---|---|---|
| **解析数论与 $L$-函数** | 任意长度 $1\le H\le p$ 的单个短区间特征和 $\sup _ {u,\chi\ne 1}\vert\sum _ {j<H}\chi(u+j)\vert\le\sqrt H p^{o(1)}$ 、Vinogradov 最小非剩余 $n_p\le p^{o(1)}$ 、素数导子方向 **Lindelöf 界** $\vert L(1/2+it,\chi)\vert\le C_t p^{o(1)}$ | Pólya–Vinogradov $\sqrt p$ 屏障（1918）与 Burgess $p^{1/4}$ 屏障（1957） |
| **有限域模型论与代数几何** | 将全局 Weil–Deligne 与 Tao 代数正则性引理推进至任意 $p^\alpha\times p^\beta$ 子矩形的自身尺度谱消去，给出任意一阶可定义集在短等差数列上的 $\sqrt H p^{o(1)}$ 偏差律 | Tao 代数正则性引理（`arXiv:1211.2894`）的宏观 $p^{-1/4}$ 误差极限 |
| **理论计算机与量子通信** | 以 `(L)` 为条件，显式差核达到任意线性最小熵 **Chor–Goldreich 强双源提取器**、**Paley 图团数 $p^{o(1)}$**、稀疏度达 $p^{1-\varepsilon}$ 的**确定性 RIP**、任意多项式子块**抗噪近似刚性** $s\ge \frac{ab}{r}p^{-o(1)}$ ，以及任意公开子集特征预测的精确**经典 vs 纠缠量子通信指数曲线** $-\frac{(\alpha-\beta) _ +}{2}$ vs $-(\frac{\alpha}{2}-\beta) _ +$ （双向充要等价！） | 确定性 RIP 的 $\sqrt p$ 瓶颈、Paley Ramsey 猜想及超密编码 2 倍量子通信压缩律 |
| **加性组合与和积理论** | **任意乘性子群的最优加性能量** $E _ +(H)-M^2-\frac{M^2(M-1)^2}{p-1}\le M^2 p^{o(1)}$ ；小积集最优和扩张 $\vert A\pm A\vert\ge \vert A\vert^2 p^{-o(1)}$ ；普适三变量扩张 $\vert A(A\pm A)\vert\ge p^{-o(1)}\min(p,\vert A\vert^2)$ | 与 2026 年 5 月 BSSZ（`arXiv:2605.28781`）推翻二元和积猜想相容且直指三变量核心 |
| **概率混合与纯整数等价律** | 差核局部律**充要等价于**三次独立取样混合 $\mathcal E((X-Y)Z)\le p^{o(1)}\mathrm{cp}(Z)\max(\mathrm{cp}(X),\mathrm{cp}(Y))$ ，亦**充要等价于**零复数、零特征的半群乘差整数计数方差 $D_p \le p^{o(1)}$ | 将抽象代数谱猜想完全转化为初等整数计数极值问题 |

## 本地一键复核

在本目录可直接运行 `python3 certify_06.py`（192 位 Arb 认证 $p=1009$ 量词核下界）、`python3 variance_05.py`（穷举核验直至 $p=13$ 的 $6.20\times 10^{10}$ 组子集三元组精确极值 $D_p$ ）、`python3 verify_07.py`（八次域 $\mathbb Q(\sqrt 2,\sqrt 3,\sqrt 5)$ 碰撞拆解）、`python3 verify_08.py small`（三项单位方程 384 位 Arb 精确归约与退化/非退化穷举验证；完整 16 次域 $\mathbb Q(\sqrt 2,\sqrt 3,\sqrt 5,\sqrt 7)$ 、15 方向 $g=32,768$ 、 $p=4,001,639$ 记录 $\Upsilon \approx 0.000876$ 见 [`units_mod_08.txt`](units_mod_08.txt) 与 [`DELIV-08.md`](../s-tier-arena/deliverables/DELIV-08.md)）、`python3 verify_10.py`（三阶射影轨道 Gram 与三次核 $P_3$ 障碍）、`python3 verify_11.py`（48 组零浮点精确有理数经典协议树与 $\gamma_2$ 量子通信界复算）、`python3 verify_12.py`（19 个素数唯一三次根核 Gram 与固定字典投影残差）与 `python3 verify_13.py`（56 组高斯/艾森斯坦整数无分数 Hermitian 消元扭转谱范数区间）。
