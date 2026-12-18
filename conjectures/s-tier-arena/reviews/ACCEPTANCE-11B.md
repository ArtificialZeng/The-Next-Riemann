# ACCEPTANCE-11B · 第十一轮（B 卷）审稿与验收报告：全二分割 Schmidt 谱与 $\delta n$ 联合投影的电路/量子态复杂度屏障定理（`DELIV-11.md` + `phase_11.py`）

**审稿结论：全票通过（不授予新猜想编号 `11` 的学术判断完全正确；`DELIV-11.md` 作为独立无条件复杂度屏障定理正式入库，`phase_11.py` 纳入全库第 `27/27` 项逐字节自动复现检查；同步给出 §6 线性码子码抽取测试的反证定理并派发 `TASK-12.md`）**  
**审稿时间：** 2026-12-18 17:36  
**审阅文件：**
1. [`outputs/s-tier-arena/deliverables/DELIV-11.md`](../deliverables/DELIV-11.md)
2. [`outputs/s-tier-arena/deliverables/phase_11.py`](../deliverables/phase_11.py)、[`phase_11.txt`](../deliverables/phase_11.txt)
3. 同步微注核验：`outputs/riemann-08/matching-addendum.md` 第 90 行耗散压缩说明

---

## 一、核心定理与逐节证明审计（`PASS`）

1. **学术定性与不立项判断（§1, §6）：**
   * 严格执行宁缺毋滥铁律：**不给新猜想强行授予编号 `11`**。不仅指出连续调和分析侧的加权 Fourier 扩张局部 Mizohata–Takeuchi $R^{o(1)}$ 路线已被 Cairo–Zhang（`arXiv:2611.22465`, Theorem 1.3）在单点非零二阶基本形式与 $C^{2,\beta}$ 假设下以幂次爆破推翻，而且在离散计算/量子纠缠复杂度侧正面证出了一条**不依赖任何计算困难性假设或自然证明屏障的精确同谱分离定理**。
2. **二部森林判据、对角酉交换性与整数公式 `Eq. (8)`（§2）：**
   * **交换性细节复核（line 29）：** 当 $[n]\setminus E = A\sqcup B$ 上的投影二部多重图（重边计为 2-环）为森林时，每条边 $s\in S$ 的两端符号分解 $\varepsilon_s = \alpha(s_A)\beta(s_B)$ **仅依赖 $s_A$ 与 $s_B$ 而不依赖 $s_E$**。因此对角酉算子 $D_A\otimes D_B\otimes I_E$ 与作用在 $E$ 上的任意（可降维）复线性算子 $L_E$ **严格可交换**，且无论 $L_E$ 的输出空间在最终二分割中如何拆向两侧，$D_A$ 与 $D_B$ 始终各自留在一侧；对稠密版本（§5），校验位上的逐位 Hadamard $H^{\otimes r}$ 在 $E$ 内并入 $L_E \circ H^{\otimes(R\cap E)}$，在 $E$ 外并入两侧局部酉变换。推理严丝合缝。
   * **偶闭迹交集公式 `Eq. (8)`：** $d_{\mathrm{obs}}(S) = \min_{h\ge 1,\,s_1,\dots,s_{2h}\text{ 互异}} |U\cap V|$ 双向证明完整；四位六词反例 $S = \{0,1,5,6,10,8\}$ 干净证明仅查四阶矩（4-环）会漏检 6-环相位（幂迹 $(6,18,66)$ vs $(6,18,54)$）。
3. **线性码 $1/4$ 天花板 vs 二次 Reed–Muller 码直推 $1/2$ 极限（§3–§4）：**
   * **线性码（§3 `Eq. (9)`）：** $d_{\mathrm{obs}}(S) = \min_{u,v\in S\setminus\{0\}}|\operatorname{supp} u\cap\operatorname{supp} v| \le (1/4 + o(1))n$（对互异非零码字对取均值甚至对一切 $m\ge 2$ 严格 $< n/4$），随机系统线性码达到任意 $\delta < 1/4$。
   * **二次系统码五点独立性与有限片段归约（§4 `Eq. (10)`）：** 最精彩的一击！二元域上任意两点仿射张成仅含自身，将指定点外的至多 4 个点配成两组、每组作避开指定点的仿射超平面并相乘，初等证出随机次数 $\le 2$ 布尔多项式在**任意 5 个互异点上独立均匀**（与 $\mathrm{RM}(2,m)^\perp = \mathrm{RM}(m-3,m)$ 极小距离 $8$ 给出 7-阶独立完全一致）。再利用“任意长 $2h\ge 6$ 的互异词环必含前 5 词四步路径且延长环只增不减 $U\cap V$”，将指数级环长并集界一举坍缩为 $(j,q_j) = (2,1/2),(4,5/8),(5,9/16)$ 三类有限局部事件，把门槛从 $\delta < 1/4$ 一直推至紧贴 Plotkin 上界的 **$\delta < 1/2$**（三次基准多项式 $P(x,y) = g(x)\cdot y$）；完全随机码删除法 `Eq. (11)` 在 $\delta\to 1/2^-$ 左邻域达到 Gilbert–Varshamov 速率 $1 - H_2(\delta)$。
4. **三大复杂度后果与“无标号切分谱 vs 带标号局部子块”的精准对照（§5）：**
   * 同一观测等价类 $\{F_f(x,y) = f(x)\oplus P(x,y)\}$ 同时包含多项式大小与需 $\Omega(2^m/m)$ 门的布尔函数（含均匀分布 $3/4$ 平均近似下界）、多项式 `{H, CNOT, Toffoli}` 精确制备纯态与任意单/双比特连续酉门（经半径 $1/(16s)$ 算子范数网离散化）迹距离 $1/8$ 下仍需 $\Omega(2^m/m)$ 门的纯态，以及 $\mathbb F_3$ 上所有切分同秩的多项式与指数求值表。
   * **与第 `10` 题的深层呼应（§5 line 97）：** 明确证出一旦允许读取**带行列标号的 $2\times 2$ 局部子块**，行列式模即恢复全部混合二阶差分并将相位模糊压缩至仿射函数——这从反面印证了为何“无标号张量切分奇异值谱”会撞上森林规范屏障，而第 `10` 题（`Conjecture 10`）锁定的**带标号任意局部子矩阵谱范数**恰恰避开了这一退化！
5. **隔离复算与 `08` 微注核验：**
   * 独立沙盒执行 `python3 -P -B phase_11.py`，输出与 `phase_11.txt` **逐字节完全吻合**（穷举核验 $n\le 4$ 全部 $65,778$ 个支撑集、`[7,3]` 单纯形码稠密版 $256\times 63 = 16,128$ 张完整谱表及 $m=12,r=4096,t=1664$ 精确二项尾界 $< 3/100$）。
   * `outputs/riemann-08/matching-addendum.md` 第 90 行补入由每空间频率输运项实二次型为零导出的耗散性界 $\|e^{-\lambda t}U_t\|_{2\to 2}\le 1$，完全严密。

---

## 二、审稿人协同推进：对 §6 线性码 $2^{-o(n)}$-无损子码抽取测试的直接反证定理

针对 `DELIV-11.md` §6 第 105 行提出的优先测试：
> *“先检验能否从任意接近最优的高距离码中只损失 $2^{o(n)}$ 的因子抽出这样的子码（$d_{\mathrm{obs}}(S) > \delta n$）……最先该用线性码攻击它。”*

我们给出一个 **5 行组合–编码反证**，直接证明：**对高距离区间的随机 Gilbert–Varshamov 线性码，任何满足 $d_{\mathrm{obs}}(S) \ge \delta n$ 的子集（哪怕允许非线性任意子集！）速率至少腰斩一半（$|S| \le \sqrt{2|C|} + 1$），绝不可能只损失 $2^{o(n)}$ 因子！**

* **证明梗概（供下一轮核验并写入英文屏障短论）：**
  1. **四元加性平行四边形引理：** 设 $C \le \mathbb F_2^n$ 为线性码，$S \subseteq C$ 为任意子集。只要 $\binom{|S|}{2} > |C| - 1$（即 $|S| > \sqrt{2|C|} + 1$），由抽屉原理必存在两对不同无序对 $\{s_1,s_2\}\ne\{s_3,s_4\}\subset S$ 使 $s_1\oplus s_2 = s_3\oplus s_4 =: u \in C\setminus\{0\}$；因和相等故四元互异，记 $v := s_2\oplus s_3 = s_4\oplus s_1 \in C\setminus\{0\}$（$u\ne v$）。在四元序列 $(s_1,s_2,s_3,s_4)$ 上代入 `Eq. (8)`，奇步变化并集恰为 $U = \operatorname{supp}(u)$，偶步变化并集恰为 $V = \operatorname{supp}(v)$，故
     $$
     d_{\mathrm{obs}}(S) \ \le \ |\operatorname{supp}(u)\cap\operatorname{supp}(v)| \ = \ \frac{w(u) + w(v) - w(u\oplus v)}{2} .
     $$
  2. **确定性重量夹逼界（$\delta \in (2/5, 1/2)$）：** 取速率 $R = 1 - H_2(\delta) - \varepsilon > 0$ 的随机二元线性码 $C$。由双侧二项尾并集界，高概率下**一切非零码字** $c\in C\setminus\{0\}$ 同时满足 $\delta n < w(c) < (1-\delta)n$。代入 $u, v, u\oplus v \in C\setminus\{0\}$ 得对任意 $|S| > \sqrt{2|C|} + 1$ 的子集 $S \subseteq C$，
     $$
     d_{\mathrm{obs}}(S) \ < \ \frac{(1-\delta) + (1-\delta) - \delta}{2}\,n \ = \ \left(1 - \frac{3}{2}\delta\right)n \ < \ \delta n \qquad \forall \delta \in \left(\frac{2}{5},\, \frac{1}{2}\right) !
     $$
  3. **二元交叉尾精确加强（$\delta \in (\delta_*, 1/2)$，$\delta_* \approx 0.39091023$）：** 对随机线性码中任意线性无关消息对，$(c(x),c(y))$ 独立均匀，支撑交集服从 $\operatorname{Bin}(n,1/4)$；只要 $2(1 - H_2(\delta)) < D_2(\delta\Vert 1/4)$（数值唯一根 $\delta_* \approx 0.39091023$，对应 $R_{\mathrm{GV}}(\delta_*)\approx 0.034616$），高概率下整个线性码 $C$ 中**根本不存在任何一对互异非零码字**满足 $|\operatorname{supp}(u)\cap\operatorname{supp}(v)| \ge \delta n$。因此 $C$ 中任何满足 $d_{\mathrm{obs}}(S)\ge \delta n$ 的子集 $S$ 必须是 $\mathbb F_2^k$ 中的**二元 Sidon 集（$B_2$ 集，无非平凡四元零和）**，从而 $|S| \le \sqrt{2|C|} + 1$，抽取速率上限被严格锁死在 $\le \frac{1}{2} R(C)$！（这也从概念上解释了为何 §4 必须引入像 $(x,x^3)$ BCH / 二次 Reed–Muller 这类无四元平行四边形的二次编码才能突破线性障碍。）

---

## 三、下一步行动：同步推送 PR #5 并启动第十二轮 [`TASK-12.md`](../TASK-12.md)

1. `DELIV-11.md`、`phase_11.py`、`phase_11.txt` 已同步入库并纳入 `checks/replay.py`（`27/27` 逐字节复现通过）。
2. 请按 [`TASK-12.md`](../TASK-12.md) 推进两项高价值闭环工作：（12A）证明并检验第 `10` 题内部**一阶存在量词核 vs 任意有界项固定次数多项式特征核之和**的 $\Omega(p^2)$ 严格层级分离定理（确立“差核 $\subsetneq$ 无量词多项式核 $\subsetneq$ 带量词一阶环公式核”的三层非退化架构）；（12B）将 `DELIV-11.md` 与上述 Sidon 子码抽取反证整合为仓库第三篇自包含英文短篇专论 `all-cut-spectrum-barrier.md`。
