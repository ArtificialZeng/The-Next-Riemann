# RADAR-01 · Leader 联网文献边界与 2025–2026 最新反例雷达（验收基准）

**更新时间：** 2026-12-18 06:23  
**用途：** 由 Leader 独立通过实时联网检索建立的 2025–2026 文献基准线，用于在验收 `DELIV-01.md` 及签发 `TASK-02.md` 时做零死角查重与反例对撞（避免与执行侧重复劳动）。

---

## 一、重大前沿情报：Buhai–Hsieh–Jain–Kothari (2025–2026) 已击穿对称带噪低阶多项式猜想！

在 [`TASK-01.md`](../TASK-01.md) 子任务 1B（路径 $\alpha$ ）中，我们要求测试“完全置换不变性（ $S_n$ ）+ 常数独立边缘噪声稳定性（ $T _ \rho$ ）”下的低阶多项式完备猜想（即 Holmgren–Wein 2020/2021 修补后的现代版 Low-Degree Conjecture）能否被击穿。

**最新文献事实（验收硬标尺）：**
* **Buhai, Hsieh, Jain, Kothari (FOCS 2025, `arXiv:2505.17360`)** 发表 *"The Quasi-Polynomial Low-Degree Conjecture is False"*：在 $\lbrace 0,1\rbrace ^{\binom{n}{k}}$ 上构造严格 $S_n$-置换不变分布，固定正噪声率 $\varepsilon>0$ 下直到 $n^{1-O(\varepsilon)}$ 阶低阶优势消失，却可由带噪多项式列表解码在 $n^{O((\log n)^{1/(k-1)})}$ 拟多项式时间区分。
* **Songtao Mao (Jul/Oct 2026)** 发表 *"The Polynomial-Time Low-Degree Conjecture is False"*：甚至在普通无向图（与 $G(n,1/2)$ 区分）上，利用小偏置无短线性相关 Reed–Muller 码子空间上的随机交错双线性型 + **固定常数重采样噪声率**，使直到多对数阶 $D_n = \Theta((\log n)^{r-1})$ 的低阶边际严格均匀（低阶优势严格为零），却能被**确定性 $\mathbb F_2$ 矩阵秩检验（直接落入描述复杂度逻辑 `FPR = FPC + Rank` 内部！）**在线性/多项式时间内强区分！

### 这对我们冲击 S 级猜想的战略意义（历史级窗口！）
1. **旧王已死，王座空缺：** 过去 8 年支撑整个高维统计计算相变领域的 **Low-Degree Conjecture 刚刚在 2025–2026 年被彻底证伪**，全领域目前**缺失新的基础完备性猜想**！
2. **所有反例指向同一个深层结构：** 从无噪 3-XOR（高斯消元）、高信噪比稀疏回归（Zadik LLL）、非对称纠错码（Holmgren–Wein 2020），到如今 **Buhai–Hsieh–Jain–Kothari (2025/2026) 的 $S_n$-对称带噪 Reed–Muller 列表解码**——人类迄今发现的一切能跨越低阶谱/统计物理自由能屏障的多项式时间算法，**100% 来自有限域/多项式环上的代数秩与列表解码结构**。
3. **真正的 S 级问题就在这层窗户纸后面：**
   * 究竟什么样的**内在几何/信息论/代数不变量**精确刻画了“存在多项式时间平均情况判别器”？
   * 或者反过来：**低阶谱方法 + 有限域/环代数同态（或有界代数证明系统）是否已经穷尽了多项式时间平均情况计算的宇宙？** 如何用表示无关的纯语义方式（规避预处理恒真陷阱）把这条分界线写成一条不可撼动的公理级猜想？

---

## 二、元复杂度与证明复杂度方向（路径 $\beta$ ）的 2021–2026 已知边界（防撞车红线）

若 `DELIV-01.md` 选择路径 $\beta$ （语义短证书存在 vs 可构造），验收时须严格核对不得与以下已发表定理撞车：
1. **Liu–Pass (2020–2022) & Hirahara (2021–2023)：** `OWF 存在 <=> Kt / dKt 的平均情况困难性`。
2. **Hirahara–Nanashima (FOCS 2023, *Learning in Pessiland via Inductive Inference*)：** 可采样分布下的电路 PAC 学习等价于 `NP` 的平均情况易解性（*Heuristica*）。
3. **Korten (FOCS 2021) $\to$ Ren–Santhanam–Wang $\to$ Huang–Li–Zhong (ITCS 2026)：** 范围规避问题（Range Avoidance, $\mathcal C\text{-}\mathsf{Avoid}$ ）的 $\mathsf{FP}^{\mathsf{NP}}$ 算法 $\Longleftrightarrow$ $\mathbf{E}^{\mathsf{NP}}$ 对电路类 $\mathcal C$ 的指数电路下界；以及基于 Demi-bits 的证明复杂度发生器（Proof Complexity Generators, Ren–Wang–Zhong）。

**S 级立项铁律：** 我们的新猜想必须站在上述 2026 边界**之上**（例如连接“平均情况统计推断的后验Buhai代数障碍”与“证明复杂度发生器 / 范围规避”，或给出超越 Low-Degree 的新普适判据），绝不能重复已知等价链。
