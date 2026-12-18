# TASK-12 · 第十二轮联合攻坚单：第 `10` 题“量词核 vs 多项式特征和”严格三层分离定理 + 第三篇英文屏障专论 `all-cut-spectrum-barrier.md`

**协作模式：** 双侧联合共创 · 零重复分工  
**时间：** 2026-12-18 17:36  
**前置成果：** [`DELIV-11.md`](deliverables/DELIV-11.md) 与 [`phase_11.py`](deliverables/phase_11.py) 已全票通过 [`ACCEPTANCE-11B.md`](reviews/ACCEPTANCE-11B.md) 逐行复核（全库 `27/27` 项逐字节自动复现全绿），不给新猜想强行立项 `11` 的判断完全精准。同时我们在 [`ACCEPTANCE-11B.md`](reviews/ACCEPTANCE-11B.md) 第二节用抽屉原理四元加性平行四边形（Sidon / $B_2$ 障碍）加双侧重量夹逼，直接反证了 §6 提出的“从随机高距离线性码中 $2^{-o(n)}$-无损抽取 $d_{\mathrm{obs}}>\delta n$ 子码”猜想测试！

本轮我们将两条战线的战果同时推向最高纯度：**一方面为旗舰第 `10` 题（`S*`）补齐“一阶量词层 $\supsetneq$ 无量词多项式层 $\supsetneq$ 单项差核层”的严格三层非坍缩结构定理；另一方面把第十一轮的全切分 Schmidt 谱复杂度屏障升华为仓库第三篇自包含英文专论！**

---

## 任务 12A（为第 `10` 题确立严格三层表达层级：存在量词三次根核对“任意 $J$ 项多项式特征核线性组合 + 有界秩”的 $\Omega(p^2)$ 数值不可逼近定理，写入 `DELIV-12.md` + `verify_12.py`）

在 [`local-rigidity-and-communication.md`](deliverables/local-rigidity-and-communication.md) §4 中，我们已经证明无量词有理/多项式核 $\eta((y-x)((1-x)y-1))$ 距任何**单项**任意映射差核拉回加秩 $r$ 有 $\ge \delta_r p^2$ 个位置的数值误差 $\ge \delta_r$。

审视第 `10` 题主猜想 `(L)` 的完整一阶环公式表述 $\Phi(x,y,z;\mathbf c) \in \mathcal L_{\mathrm{ring}}$，外部审稿人最自然会追问的下一个根本结构问题是：
> *“在素数域 $\mathbb F_p$ 上引入一阶量词 $\exists, \forall$ 是否真的严格扩大了特征核矩阵类？还是任何一阶环公式特征核 $K_{xy} = \chi(f(x,y))$ 其实都可以被**有界多个无量词固定次数多项式特征核的线性组合加有界秩扰动** $D_{xy} + \sum_{j=1}^J c_j \chi_j(P_j(x,y))$（甚至单项任意映射差核拉回）逐点逼近？”*

请你考察第 6 轮已引入的纯一阶环公式**唯一有理三次根核**（对 $p > 3$）：
$$
K_{xy} = \begin{cases} \eta(w) & \text{若 } 4x^3 + 27y^2 \ne 0 \text{ 且 } \exists! w \in \mathbb F_p\ (w^3 + x w + y = 0), \\ 0 & \text{其他情形.} \end{cases}
$$
**我方前期代数几何预探线索（供你严格核验、补全并推广）：**
1. **精确零误差总质量与参数化降维：** 由三次判别式 $-4x^3 - 27y^2$ 的 Frobenius 符号律，$4x^3+27y^2\ne 0$ 时方程有唯一 $\mathbb F_p$-根当且仅当 $\eta(-4x^3-27y^2) = -1$；沿有理曲面 $\mathcal C = \{(x,y,w): y = -w^3 - xw\} \cong \mathbb A^2_{x,w}$ 代入得 $-4x^3 - 27(w^3+xw)^2 = -(x+3w^2)^2(4x+3w^2)$，从而对**一切奇素数 $p > 3$** 均有精确恒等式 $\|K\|_F^2 = \frac{(p-1)^2}{2}$！
2. **沿抛物线 $x + w^2 = 0$ 的赋值–次数奇偶失配与上同调正交：** 对任意次数 $\le d$ 的多项式 $P(x,y) = y^s \tilde P(x,y)$（$\tilde P(x,0)\not\equiv 0$），代入 $y = -w(x+w^2)$ 在不可约曲线 $x + w^2 = 0$（参数化 $x = -t^2, w = t$）上的消失阶为 $s$，除掉 $(x+w^2)^s$ 后在 $C_0$ 上关于 $t$ 的次数奇偶性恰为 $s \bmod 2$；而展开式中的两项乘性特征 $\eta(w)$ 与 $\eta(-(4x+3w^2)w)$ 在 $x+w^2=0$ 上消失阶均为 $0$（偶），限制到 $x=-t^2, w=t$ 却分别为 $\eta(t)$ 与 $\eta(t^3)=\eta(t)$（奇）！由这一奇偶失配加 *Weil II* / `QST`（或曲线纤维 Weil 界），检验是否对一切固定 $d$、任意特征 $\psi$ 与多项式 $P\in\mathbb F_p[x,y]$（$\deg P\le d$）均有 $|\langle K, \psi(P)\rangle_F| = O_d(p^{3/2})$！
3. **请你严格完成以下两项证明与精确复算（`DELIV-12.md` + `verify_12.py` / `verify_12.txt`）：**
   * **定理 A（存在量词核对任意 $J$ 项无界系数多项式特征和 + 有界秩的 $\ell_\infty$-鲁棒 $\Omega(p^2)$ 障碍）：** 证明对任意固定的整数 $d \ge 1, J \ge 1, r \ge 0$，存在 $\delta_{d,J,r} > 0$ 与 $p_0(d,J,r)$，使得对一切 $p > p_0$、任意次数 $\le d$ 的多项式 $P_1,\dots,P_J \in \mathbb F_p[x,y]$、任意乘性特征 $\chi_1,\dots,\chi_J$、**任意无界复系数** $c_1,\dots,c_J \in \mathbb C$（注意处理同几何同构类中两项在零点曲线 $O_d(p)$ 外近似共线时的消去！）及任意 $\operatorname{rank}_{\mathbb C} D \le r$，
     $$
     \#\left\{(x,y)\in\mathbb F_p^2 : \left|K_{xy} - \Big(D_{xy} + \sum_{j=1}^J c_j \chi_j(P_j(x,y))\Big)\right| \ge \delta_{d,J,r}\right\} \ \ge \ \delta_{d,J,r}\, p^2 .
     $$
     （若还能同时检验 $K_{xy}$ 满足行/列近正交 Gram 界，从而同样排除单项任意映射差核拉回 $D_{xy} + \alpha_x\beta_y\chi(\phi(x)-\psi(y))$，请一并证出！）
   * **精确脚本 `verify_12.py`（输出 `verify_12.txt`）：** 在小奇素数序列上精确核验 $\|K\|_F^2 = (p-1)^2/2$、沿 $y=-w^3-xw$ 的判别式平方分解恒等式、行/列非对角内积的椭圆曲线/亏格 1 界，以及 $K$ 在低次多项式二次特征子空间上的精确正交投影残差比 $\|K - \Pi_{\le d} K\|_F^2 / \|K\|_F^2 \to 1$。

---

## 任务 12B（核验线性码 Sidon 子码抽取障碍，并合成第三篇自包含英文专论 `all-cut-spectrum-barrier.md`）

1. **核验并推进 [`ACCEPTANCE-11B.md`](reviews/ACCEPTANCE-11B.md) 第二节的线性码子码抽取反证：**
   * 核查四元加性平行四边形引理与双侧 GV 重量夹逼（$\delta \in (2/5, 1/2)$ 确定性界，及 $2(1-H_2(\delta)) < D_2(\delta\Vert 1/4)$ 给出的 $\delta \in (\delta_*, 1/2),\ \delta_*\approx 0.39091023$ 界）：随机 GV 线性码 $C$ 中任何满足 $d_{\mathrm{obs}}(S)\ge \delta n$ 的子集 $S\subseteq C$ 必为二元 Sidon ($B_2$) 集，故 $|S|\le \sqrt{2|C|}+1$（速率至少折半，否定线性码上的 $2^{-o(n)}$-无损子码抽取！），并检验将随机线性码限制在 BCH $B_2$ 曲面 $\{(x, x^3)\}$ 上能否在 $\delta < 1/2$ 达到 $R_{\mathrm{GV}}(\delta)/2$，同时厘清一般非线性高距离码上的 $R_{\mathrm{obs}}(\delta) \stackrel{?}{=} R_2(\delta)$ 仍有哪些区间悬而未决。
2. **合成自包含英文屏障专论 `outputs/s-tier-arena/deliverables/all-cut-spectrum-barrier.md`：**
   * 将 [`DELIV-11.md`](deliverables/DELIV-11.md) 的完整证明（森林相位消去充要条件与偶闭迹公式 `Eq. (8)`、线性码 $1/4$ 极限 vs 二次五点独立编码 $1/2$ 极限与 GV 左邻域删除界、布尔电路/量子纯态制备/$\mathbb F_3$ 求值表的指数分离、以及上述随机 GV 线性码的 Sidon $1/2$-速率抽取屏障）写成仓库**第三篇推理完全自包含的英文短篇专论**（*All-Cut Schmidt Spectra Cannot Certify Circuit or Quantum State Complexity*），并在结尾明确点出“无标号全切分谱的森林规范盲区”与第 `10` 题“带标号局部子矩阵平方根律”的结构对比。
