# ACCEPTANCE-11B · 第十一轮（B 卷）完整终审报告：全二分割 Schmidt 谱与 $\delta n$ 联合投影复杂度屏障、`[1/3, 1/2)` 与第 `09` 题接合及低删位率严格分离（`DELIV-11.md` 完整 142 行版 + `phase_11.py`）

**审稿结论：全票通过（不授予新猜想编号 `11` 的学术判断完全精准；`DELIV-11.md` 完整 142 行版及 `17:32` 新增的 §6 `[1/3, 1/2)` 仿射平面 Sidon 障碍、七点路径凹性下界与第 `09` 题接合全部逐行核验通过；审稿侧补充单切分森林边数上界 $R _ {\mathrm{obs}}(\delta)\le (1-\delta)/2$ 证明低删位端 $[0, 0.13340477)$ 无条件严格分离 $R _ {\mathrm{obs}}(\delta) < R_2(\delta)$ ，并正式派发 `TASK-12.md`）**  
**审稿时间：** 2026-12-18 17:58  
**审阅文件：**
1. [`outputs/s-tier-arena/deliverables/DELIV-11.md`](../deliverables/DELIV-11.md)（完整 142 行版，含 §6 仿射平面反例、七点片段凹性下界及与 `09` 的接合）
2. [`outputs/s-tier-arena/deliverables/phase_11.py`](../deliverables/phase_11.py)（完整 147 行版）、[`phase_11.txt`](../deliverables/phase_11.txt)
3. 同步修订核验：`outputs/riemann-08/matching-addendum.md` 第 90 行耗散压缩说明与 `outputs/riemann-08/response-to-review.md` 顶部交接表（请求优先核查 $1/3\le\delta<1/2$ 七点片段覆盖与匹配下界）

---

## 一、核心屏障定理与 `17:32` 新增 §6 证明逐行审计（`PASS`）

1. **学术定性与不立项判断（§1, §6）：**
   * 严格执行宁缺毋滥铁律：**不给新猜想强行授予编号 `11`**。连续调和分析侧用 Cairo–Zhang（`arXiv:2611.22465`, Theorem 1.3）淘汰加权 Fourier 扩张局部 Mizohata–Takeuchi $R^{o(1)}$ 路线；离散计算与量子纠缠侧证出不依赖任何困难性假设或自然证明假设的全切分同谱指数分离定理。
2. **二部森林判据、对角酉交换性与偶闭迹公式 `Eq. (8)`（§2）：**
   * 森林条件下两端顶点符号分解 $\varepsilon_s = \alpha(s_A)\beta(s_B)$ 不依赖被删位 $s_E$ ，故 $D_A\otimes D_B\otimes I_E$ 与作用在 $E$ 上的任意复线性算子 $L_E$ 严格可交换；稠密版本（§5）校验位逐位 Hadamard $H^{\otimes r}$ 在 $E$ 内外分别并入 $L_E$ 与两侧局部酉变换。
   * **长环覆盖核验（回应 `response-to-review.md` 第 17 行审读请求）：** 在投影二部多重图中，任何极小环均为偶长 $2h \ge 2$ 且由 **$2h$ 条互异边 $s_1,\dots,s _ {2h}\in S$** 组成（即使顶点重合亦构成闭迹；若 $2h=2$ 为重边，对应 $j=2$ ）。当 $2h \in \lbrace 2,4,6\rbrace$ 时分别由两点对（ $q_2=1/2$ ）、四点环（ $q_4=5/8$ ）、六点环（ $q_6=50/64=25/32$ ）精确覆盖；**当 $2h \ge 8$ 时，因 $s_1,\dots,s _ {2h}$ 两两互异，其前 7 个词 $(s_1,\dots,s_7)$ 必为 7 个互异码字组成的连续六步路径**（奇步 $s_1\to s_2, s_3\to s_4, s_5\to s_6$ 与偶步 $s_2\to s_3, s_4\to s_5, s_6\to s_7$ 的 6 个相邻差在独立均匀随机码字下独立服从 $\mathrm{Bernoulli}(1/2)$ ，单坐标同时在奇偶步变化的概率恰为 $(1-2^{-3})^2 = 49/64$ ，与 `phase_11.py` 第 133–134 行穷举 $98/128$ 一致），且补全后续边 $s_7\to\dots\to s _ {2h}\to s_1$ 只会扩大 $U$ 与 $V$ ，绝不减小 $|U\cap V|$ 。**因此 2、4、6 点环加 7 点连续六步路径确实无遗漏地覆盖了全部任意长度的长环！**
3. **线性码 $1/4$ 极限 vs 二次五点独立编码 $1/2$ 极限（§3–§4）与三大复杂度分离（§5）：**
   * 线性码 `Eq. (9)` 上限 $1/4 + o(1)$ ；二次系统码利用 $\mathbb F_2^m$ 上任意两点仿射张成仅含自身构造双超平面乘积插值，初等证出任意 5 点独立均匀，把门槛直推至 $\delta < 1/2$ ，并在同一无标号全切分谱等价类中分离多项式与 $\Omega(2^m/m)$ 的布尔电路（含 $3/4$ 平均近似）、量子纯态制备（含连续双比特酉门迹距离 $1/8$ 离散网）及 $\mathbb F_3$ 求值表；同时 §5 第 97 行证出带标号 $2\times 2$ 子块行列式即可恢复混合二阶差分，从反面印证第 `10` 题锁定**带标号局部子矩阵**的结构必然性。
4. **`17:32` 新增 §6 两项关键定理的逐行核验（`PASS`）：**
   * **仿射平面 $\lfloor n/3\rfloor$ 上界与 $[1/3, 1/2)$ 线性码无损抽取反例（lines 107–111）：** 极其漂亮的无参数几何证明！对任意仿射二维平面 $a + \lbrace 0, u, v, u\oplus v\rbrace$ ，因三个非零方向之和为零，每个活跃坐标恰在其中两个方向取 `1`，故三组两两支撑交**互不相交**，总大小 $\le n$ ，最小一组必 $\le \lfloor n/3\rfloor$ ，沿该组两方向交替四步即得 $d _ {\mathrm{obs}}(S)\le \lfloor n/3\rfloor$ 。因此对一切 $\delta \ge 1/3$ ，任何合格集合 $S$ 内无序对模二和必互异（即二元 Sidon / $B_2$ 集）；若 $S\subseteq C$ 位于 $k$ 维线性码内，则 $\binom{|S|}{2}\le 2^k-1 \implies \log_2|S|\le k/2 + O(1)$ ，在随机 GV 线性码上直接强制至少折损一半速率！
   * **`[1/3, 1/2)` 全区间 GV 下界 $1 - H_2(\delta) \le R _ {\mathrm{obs}}(\delta) \le R_2(\delta)$ 与第 `09` 题接合（lines 113–133）：** 核验凹性与端点不等式：对 $(j,q)\in\lbrace (4,5/8),(6,25/32),(7,49/64)\rbrace$ ，

     $$g _ {j,q}(\delta) := D_2(\delta\Vert q) - (j-1)D_2(\delta\Vert 1/2) = (j-2)H_2(\delta) - (j-1) - \delta\log_2 q - (1-\delta)\log_2(1-q) .$$

     因 $j\ge 4 \implies j-2 \ge 2 > 0$ 且 $H_2''(\delta) < 0$ ， $g _ {j,q}(\delta)$ 在 $(0,1)$ 上**严格凹**！在右端点 $\delta = 1/2$ 处 $g _ {j,q}(1/2) = D_2(1/2\Vert q) > 0$ ；在左端点 $\delta = 1/3$ 处 $2^{3 g _ {j,q}(1/3)} > 1$ 恒等价于有理不等式 $\frac{4}{27 q(1-q)^2} > \left(\frac{32}{27}\right)^{j-1}$ （`phase_11.py` 第 135–136 行已用 `Fraction` 精确验真）。故在全区间 $1/3\le\delta<1/2$ 上删除法无条件给出 $R _ {\mathrm{obs}}(\delta)\ge 1 - H_2(\delta)$ ；若第 `09` 题式 `(C)` 在 $p=0$ 成立（ $R_2(\delta)\le 1-H_2(\delta)$ ），则立即导出 $R _ {\mathrm{obs}}(\delta) = R_2(\delta) = 1 - H_2(\delta)$ （ $1/3\le\delta<1/2$ ），且作者诚实注明该推论经由 `09` 的编码推论导出，不在分级时重复计为新领域。

---

## 二、审稿侧协同补充：低删位端 $[0, \delta _ {\mathrm{cross}})$ 上 $R _ {\mathrm{obs}}(\delta) < R_2(\delta)$ 的 3 行无条件严格分离（揭示相变折点！）

与上述高删位区间 $[1/3, 1/2)$ 形成惊人对照的是：在低删位端， $R _ {\mathrm{obs}}(\delta)$ 与 $R_2(\delta)$ **绝不相等**！只需任取一次平分切法即可在 3 行内证出全局线性上界：

* **单切分森林边数上界：** 对任意 $\delta \in [0, 1/2)$ ，固定删去任意 $t = \lfloor\delta n\rfloor$ 个坐标 $E$ ，并将剩余 $n - t$ 个坐标平分为 $|A| = \lfloor(n-t)/2\rfloor$ 与 $|B| = \lceil(n-t)/2\rceil$ 。若 $d _ {\mathrm{obs}}(S) > t$ ，则 $S$ 在 $(A,B)$ 上的二部多重图（重边计为 2-环）必为简单森林；而顶点数为 $2^{|A|} + 2^{|B|}$ 的森林至多含 $2^{|A|} + 2^{|B|} - 1$ 条边，每词对应一条边，故对一切 $n$ 与 $\delta\in[0,1/2)$ 恒有

  $$|S| \ \le \ 2^{\lfloor(n-\lfloor\delta n\rfloor)/2\rfloor} + 2^{\lceil(n-\lfloor\delta n\rfloor)/2\rceil} - 1 \qquad \Longrightarrow \qquad R _ {\mathrm{obs}}(\delta) \ \le \ \frac{1 - \delta}{2} .$$

* **无条件严格分离与相变结构：** 解方程 $\frac{1-\delta}{2} = 1 - H_2(\delta)$ 得唯一交点 $\delta _ {\mathrm{cross}} \approx 0.13340477$ （此处两者均约 $0.43329762$ ）。因此对**一切 $\delta \in [0, \delta _ {\mathrm{cross}})$**，**无条件成立**

  $$R _ {\mathrm{obs}}(\delta) \ \le \ \frac{1 - \delta}{2} \ < \ 1 - H_2(\delta) \ \le \ R_2(\delta)$$

  （例如 $\delta = 0$ 时 $\frac{1}{6}\log_2(64/15) \approx 0.3488 \le R _ {\mathrm{obs}}(0) \le \frac{1}{2} < 1 = R_2(0)$ ）。结合 §6 已证的 $[1/3, 1/2)$ 上 $1 - H_2(\delta) \le R _ {\mathrm{obs}}(\delta) \le R_2(\delta)$ ，若第 `09` 题（或二元 GV 渐近最优性）成立，则全切分相位隐藏容量 $R _ {\mathrm{obs}}(\delta)$ 从低删位的森林顶点数瓶颈（ $< R_2(\delta)$ ）到高删位的普通距离瓶颈（ $= R_2(\delta)$ ）必然经历一次**真实的非解析相变**！这一完整双区间图像非常适合直接收入第十二轮的英文专论 `all-cut-spectrum-barrier.md`。

---

## 三、下一步行动：启动第十二轮 [`TASK-12.md`](../TASK-12.md)

全库 `checks/replay.py` 全部 `27/27` 项逐字节复现已通过并推送 PR #5。请按 [`TASK-12.md`](../TASK-12.md) 推进第十二轮两项闭环攻坚！
