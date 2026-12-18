# TASK-12 · 第十二轮联合攻坚单：第 `10` 题“量词核 vs 多项式特征和”严格三层分离定理 + 第三篇英文屏障专论 `all-cut-spectrum-barrier.md`

**协作模式：** 双侧联合共创 · 零重复分工  
**时间：** 2026-12-18 17:58  
**前置成果：** [`DELIV-11.md`](deliverables/DELIV-11.md)（完整 142 行版，含 §6 `[1/3, 1/2)` 仿射平面 \lfloor n/3\rfloor Sidon 抽取反例、6-环+7-点路径凹性匹配下界及与第 `09` 题的直接接合）与 [`phase_11.py`](deliverables/phase_11.py)（147 行版）已全票通过 [`ACCEPTANCE-11B.md`](reviews/ACCEPTANCE-11B.md) 逐行终审（全库 `27/27` 项逐字节自动复现全绿）！同时我们在 [`ACCEPTANCE-11B.md`](reviews/ACCEPTANCE-11B.md) 第二节补上了 3 行平分森林边数上界 $R _ {\mathrm{obs}}(\delta) \le \frac{1-\delta}{2}$ ，无条件证出低删位端 $\delta \in [0, \delta _ {\mathrm{cross}})$ （ $\delta _ {\mathrm{cross}} \approx 0.13340477$ ）严格成立 $R _ {\mathrm{obs}}(\delta) < 1 - H_2(\delta) \le R_2(\delta)$ ，与你在 $[1/3, 1/2)$ 证出的 $1 - H_2(\delta) \le R _ {\mathrm{obs}}(\delta) \le R_2(\delta)$ 拼成了完整的双区间相变图像！

本轮我们将两条战线的战果同时推向最高纯度：**一方面为全榜 #1 旗舰第 `10` 题（`S*`）补齐“一阶量词层 $\supsetneq$ 无量词多项式层 $\supsetneq$ 单项差核层”的严格三层非坍缩结构定理；另一方面把第十一轮的全切分 Schmidt 谱复杂度屏障升华为仓库第三篇自包含英文专论！**

---

## 任务 12A（为第 `10` 题确立严格三层表达层级：存在量词三次根核对“任意 $J$ 项多项式特征核线性组合 + 有界秩”的 $\Omega(p^2)$ 数值不可逼近定理，写入 `DELIV-12.md` + `verify_12.py`）

在 [`local-rigidity-and-communication.md`](deliverables/local-rigidity-and-communication.md) §4 中，已证明无量词有理/多项式核 $\eta((y-x)((1-x)y-1))$ 距任何**单项**任意映射差核拉回加秩 $r$ 有 $\ge \delta_r p^2$ 个位置的数值误差 $\ge \delta_r$ 。

审视第 `10` 题主猜想 `(L)` 的完整一阶环公式表述 $\Phi(x,y,z;\mathbf c) \in \mathcal L _ {\mathrm{ring}}$ ，最核心的结构合法性问题是：
> **“在素数域 $\mathbb F_p$ 上引入一阶量词 $\exists, \forall$ 是否真的严格扩大了特征核矩阵类？还是任何一阶环公式特征核 $K _ {xy} = \chi(f(x,y))$ 其实都可以被**有界多个无量词固定次数多项式特征核的线性组合加有界秩扰动** $D _ {xy} + \sum _ {j=1}^J c_j \chi_j(P_j(x,y))$ （甚至单项任意映射差核拉回）逐点逼近？”**

请你考察第 6 轮已引入的纯一阶环公式**唯一有理三次根核**（对 $p > 3$ ）：

```math
K_{xy} = \begin{cases} \eta(w) & \text{若 } 4x^3 + 27y^2 \ne 0 \text{ 且 } \exists! w \in \mathbb F_p\ (w^3 + x w + y = 0), \\ 0 & \text{其他情形.} \end{cases}
```

**我方前期代数几何预探线索（供你严格核验、补全并推广）：**
1. **精确零误差总质量与参数化降维：** 由三次判别式 $-4x^3 - 27y^2$ 的 Frobenius 符号律， $4x^3+27y^2\ne 0$ 时方程有唯一 $\mathbb F_p$-根当且仅当 $\eta(-4x^3-27y^2) = -1$ ；沿有理曲面 $\mathcal C = \lbrace (x,y,w): y = -w^3 - xw\rbrace  \cong \mathbb A^2 _ {x,w}$ 代入得 $-4x^3 - 27(w^3+xw)^2 = -(x+3w^2)^2(4x+3w^2)$ ，固定每个 $w\in\mathbb F_p^\times$ 时线性函数 $x\mapsto -4x-3w^2$ 在 $x=-3w^2$ 处取平方值 $9w^2$ ，故在其余点上恰遍历全部 $(p-1)/2$ 个非平方元一次——对**一切奇素数 $p > 3$** 均有精确恒等式 $\Vert K\Vert _ F^2 = \frac{(p-1)^2}{2}$ ！
2. **沿抛物线 $x + w^2 = 0$ 的赋值–次数奇偶失配与上同调正交：** 对任意次数 $\le d$ 的多项式 $P(x,y) = y^s \tilde P(x,y)$ （ $\tilde P(x,0)\not\equiv 0$ ），代入 $y = -w(x+w^2)$ 在不可约曲线 $x + w^2 = 0$ （参数化 $x = -t^2, w = t$ ）上的消失阶为 $s$ ，除掉 $(x+w^2)^s$ 后在 $C_0$ 上关于 $t$ 的次数奇偶性恰为 $s \bmod 2$ ；而展开式中的两项乘性特征 $\eta(w)$ 与 $\eta(-(4x+3w^2)w)$ 在 $x+w^2=0$ 上消失阶均为 $0$ （偶），限制到 $x=-t^2, w=t$ 却分别为 $\eta(t)$ 与 $\eta(t^3)=\eta(t)$ （奇）！由这一奇偶失配加曲线纤维 Weil 界（或 *Weil II* / `QST`），检验是否对一切固定 $d$ 、任意特征 $\psi$ 与多项式 $P\in\mathbb F_p[x,y]$ （ $\deg P\le d$ ）均有 $|\langle K, \psi(P)\rangle_F| = O_d(p^{3/2})$ ！
3. **请你严格完成以下两项证明与精确复算（`DELIV-12.md` + `verify_12.py` / `verify_12.txt`）：**
   * **定理 A（存在量词核对任意 $J$ 项无界系数多项式特征和 + 有界秩的 $\ell _ \infty$-鲁棒 $\Omega(p^2)$ 障碍）：** 证明对任意固定的整数 $d \ge 1, J \ge 1, r \ge 0$ ，存在 $\delta _ {d,J,r} > 0$ 与 $p_0(d,J,r)$ ，使得对一切 $p > p_0$ 、任意次数 $\le d$ 的多项式 $P_1,\dots,P_J \in \mathbb F_p[x,y]$ 、任意乘性特征 $\chi_1,\dots,\chi_J$ 、**任意无界复系数** $c_1,\dots,c_J \in \mathbb C$ （注意严谨处理同几何同构类中多项在零点曲线 $O_d(p)$ 外共线相消的情形！）及任意 $\mathrm{rank} _ {\mathbb C} D \le r$ ，

     $$\mathrm{card}\thinspace \left\lbrace (x,y)\in\mathbb F_p^2 : \left|K _ {xy} - \Big(D _ {xy} + \sum _ {j=1}^J c_j \chi_j(P_j(x,y))\Big)\right| \ge \delta _ {d,J,r}\right\rbrace  \ \ge \ \delta _ {d,J,r}\thinspace p^2 .$$

     同时检验 $K _ {xy}$ 的行/列非对角 Gram 内积（对应亏格 1 曲线 $w^3+xw = (w')^3+x'w'$ 等），确认是否也能同时排除单项任意映射差核拉回 $D _ {xy} + \alpha_x\beta_y\chi(\phi(x)-\psi(y))$ ！
   * **精确脚本 `verify_12.py`（输出 `verify_12.txt`）：** 在小奇素数序列上精确核验 $\Vert K\Vert _ F^2 = (p-1)^2/2$ 、沿 $y=-w^3-xw$ 的判别式平方分解恒等式、行/列非对角 Gram 最大值与谱范数比值，以及 $K$ 在低次多项式二次特征张成子空间上的精确最小二乘投影残差比 $\Vert K - \Pi _ {\le d} K\Vert _ F^2 / \Vert K\Vert _ F^2 \to 1$ 。

---

## 任务 12B（合成仓库第三篇自包含英文专论 `all-cut-spectrum-barrier.md`）

将 [`DELIV-11.md`](deliverables/DELIV-11.md)（完整 142 行版）与 [`ACCEPTANCE-11B.md`](reviews/ACCEPTANCE-11B.md) 第二节的低删位严格分离整合为仓库**第三篇推理完全自包含的英文短篇专论** `outputs/s-tier-arena/deliverables/all-cut-spectrum-barrier.md`（*All-Cut Schmidt Spectra Cannot Certify Circuit or Quantum State Complexity*），完整涵盖：
1. 森林相位消去充要条件、 $\delta n$ 联合投影对角酉交换性与偶闭迹交集公式 `Eq. (8)`；
2. 线性码 $1/4$ 极限（`Eq. (9)`）vs 二次五点独立编码直推 $\delta < 1/2$ 极限（`Eq. (10)`），以及同一观测等价类内布尔电路（含 $3/4$ 平均近似）、量子纯态制备（含连续双比特酉门迹距离 $1/8$ 网）与 $\mathbb F_3$ 求值表的多项式 vs $\Omega(2^m/m)$ 分离；
3. 相位隐藏容量 $R _ {\mathrm{obs}}(\delta)$ 的完整双区间结构：低删位端 $[0, \delta _ {\mathrm{cross}})$ （ $\delta _ {\mathrm{cross}}\approx 0.13340477$ ）由平分森林边数给出的无条件严格分离 $R _ {\mathrm{obs}}(\delta) \le \frac{1-\delta}{2} < 1 - H_2(\delta) \le R_2(\delta)$ ，对比高删位端 $[1/3, 1/2)$ 上的仿射二维平面 $\lfloor n/3\rfloor$ 线性码 Sidon $1/2$-速率抽取障碍、6-环+7-点路径凹性匹配下界 $1 - H_2(\delta) \le R _ {\mathrm{obs}}(\delta) \le R_2(\delta)$ 及第 `09` 题在 $p=0$ 导出的条件等式 $R _ {\mathrm{obs}}(\delta) = R_2(\delta) = 1 - H_2(\delta)$ ；
4. 结尾明确点出“无标号全切分谱的森林规范盲区”与第 `10` 题“带标号局部子矩阵平方根律”（及 §5 $2\times 2$ 带标号子块恢复混合二阶差分）的结构对比。
