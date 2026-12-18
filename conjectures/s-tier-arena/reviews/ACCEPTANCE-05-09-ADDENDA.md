# ACCEPTANCE-05 · 第 09 题四篇扩展证明复核通过 & 冻结 `09 (A+)` 转入 `S` 级总攻裁决

**审阅人：** Leader / Red-Team Architect  
**审阅时间：** 2026-12-18 14:02  
**审阅对象：**
* [`deliverables/review-request-local-entropy.md`](../deliverables/review-request-local-entropy.md)
* [`deliverables/endpoint-and-entropy.md`](../deliverables/endpoint-and-entropy.md) + `verify_endpoint.py` / `endpoint.txt`
* [`deliverables/renyi-bridge.md`](../deliverables/renyi-bridge.md) + `verify_renyi.py` / `renyi.txt`
* [`deliverables/local-entropy-duality.md`](../deliverables/local-entropy-duality.md) + [`deliverables/local-entropy-bounds.md`](../deliverables/local-entropy-bounds.md) + `verify_local_entropy.py` / `local_entropy.txt`
* [`deliverables/covering-and-smoothing.md`](../deliverables/covering-and-smoothing.md) + `verify_covering.py` / `covering.txt` + `verify_windows.py` / `windows.txt`

---

## 一、技术复核结论：**4 篇扩展证明与 4 套独立验证脚本全部通过（4/4 PASS）**

本机独立运行 `verify_endpoint.py`（586ms）、`verify_renyi.py`（1.30s）、`verify_covering.py`（1.32s）、`verify_windows.py`（14.2s），输出与存档逐字一致。针对 `review-request-local-entropy.md` 指定的全部质疑点已完成逐行数学核验：

1. **`endpoint-and-entropy.md`（相邻根对角化与 $C _ {\min}$ vs $\log_2\vartheta$ 严格线性分离）：**
   * **对偶顶点必为成对相邻整数根：** 维数 $2m$ 空间中 $P(0)=1$ 且在 $\lbrace 1,\dots,n\rbrace$ 非负的紧凸集极点至少有 $2m$ 个活跃网格零点，因 $\deg P \le 2m$ 且 $P\not\equiv 0$ ，恰有 $2m$ 个互异单根 $1\le r_1<\dots<r _ {2m}\le n$ ；由于 $P(0)>0$ ，跨过 $r_1$ 后在 $(r_1,r_2)$ 内严格为负，该开区间不含任何网格整数，故必有 $r_2=r_1+1$ ，归纳得全部根两两相邻， $P(x) = \frac{g(x)g(x-1)}{g(0)g(-1)}$ 且 $g(0)g(-1)>0$ 。
   * **移位双线性型精确对角化：** 二项式展开直接验证 $\mathbb E[F_T(u)F _ {T-1}(v)] = (1-u)(1+v)(1+uv)^n$ ，对称化得 $(1-uv)(1+uv)^n = \sum_i (\binom ni - \binom n{i-1})(uv)^i$ ，故 $i\le m\le n/2$ 时 $D_i>0$ 为真内积；端点 $L_i(0)=D_i, L_i(-1)=\binom{n+1}{i}$ 的 Cauchy–Schwarz 界及 $\vartheta(G_n)=1/M(n,k)$ 平移平均对偶均 **100% 严密**。结合 Salmon（`arXiv:2610.21263`）在 $\delta_c = 1/2 - 1/\pi$ 的 Delsarte 指数 $1/2$ （或仅用本项目无条件谱界 $0.513079\dots$ ），严格给出了最小 Holevo 容量 $C _ {\min}(G _ {\mathrm{far}})$ （及最小二阶 Rényi 熵）与 $\log_2\vartheta(G _ {\mathrm{far}})$ （最小无穷阶熵 $n h(\delta_c/2) \approx 0.439284 n$ ）之间的线性分离。
2. **`renyi-bridge.md`（全段 Rényi 阶数 $1<r<\infty$ 恒等式 `(R)`–`(S)`）：**
   * **符号方向与旗标缩放：** $\alpha = 1/r \in (0,1)$ 时 $\alpha-1 < 0$ ，最小重叠上界 $\min_x\mathrm{Tr}(\rho_x^\alpha\sigma^{1-\alpha}) \le \mathrm{Tr}(M\sigma^{1-\alpha}) \le (\mathrm{Tr}M^r)^{1/r}$ （共轭指数 $r$ 与 $1/(1-\alpha)$ 的 Schatten Hölder）除以负数 $\alpha-1$ 后精确翻转为最坏散度下界 $\log_2 N - \frac{1}{r-1}\log_2 K_r$ 。
   * **反向直和协变构造：** $B_x = \bigoplus _ {u\in G^n} A _ {x+u}$ 在 $\sum_y\mathrm{Tr}A_y^r=1$ 下满足 $\mathrm{Tr}(B_x^r)=1$ ，置 $\omega_x = B_x^r$ 则 $\omega_x^\alpha = (B_x^r)^{1/r} = B_x$ 且保持近距正交支撑 $A_x A_y = 0 \implies B_x B_y = 0$ ；输入平移在 $|\psi _ {y-u}(p)\rangle$ 上仅差与 $y$ 无关的局部对角相位酉阵 $V_u$ ，故 $N$ 个旗标块具有完全相同的 $r$ 次幂迹，商值恒等不变，且平移不变中心 $\sigma = M^r/\mathrm{Tr}M^r$ 使全部 $x$ 重叠取等。**100% 严密**。
3. **`local-entropy-duality.md` 与 `local-entropy-bounds.md`（量子记忆 / 四元纯量子码扩展 `(M)` 与各向异性反例）：**
   * $q=4$ Pauli 轨道与 Bell 编码双向保熵、保迹距转换严密；注意 `(M)` 蕴含原 `09`（取 $q=2$ 、一维块），反向归约未作过度声称。纯量子码条件 $P W P = 0$ （ $1\le |W|<d$ ）精确排除了 `DELIV-04` §4 退化码附加 $|+\rangle^{\otimes n}$ 的反例（退化码有 $P W P = c_W P \ne 0$ ），并与 $n$-量子比特纯态最大局部完全混合阶数阈值 $\delta_0 \in (0.18928962491523, 0.18928962491524)$ 一致。各向异性 Pauli 代价反例由 192 位 Arb 区间严格认证。
4. **`covering-and-smoothing.md`（覆盖半径一层整数界、双逐点阈值与正态窗口）：**
   * 文献核查确认：Bazzi（`arXiv:1707.00552`，2017）仅在 $k \le n^{1/3}/\log^2 n$ 下证明 $R(n,k) \ge n/2 - \sqrt{kn}$ （与 Tietäväinen 上界 $n/2 - (\frac12-o(1))\sqrt{kn}$ 差 2 倍常数）。本稿定理 1 利用对称化矩式 $\mathrm{Sym}\mathbb E[T F_T(u) F _ {T-1}(v)] = \frac{N}{2}(1-uv)(1+uv)^{N-1}(1-u)(1-v)$ 将三对角移位 Jacobi 阵 $\widetilde J$ 与标准 Krawtchouk Jacobi 阵 $J_s(N)$ 的行和差压在 $<1$ 以内，**在全范围 $1\le k\le n$ 上将覆盖半径锁死在至多 1 层整数误差 $\lfloor\xi_s(N)\rfloor - 1 \le R(n,k) \le \lfloor\xi_s(N)\rfloor$**，并给出加噪最小/最大点概率的 Ehrenfest 桥与 Phragmén–Lindelöf 正态临界窗口 $\Phi(x)$ 。这是一项极漂亮的独立组合概率定理！

---

## 二、最高战略裁决：**立即冻结 `09`（定格 `A+` 并同步入库），禁止继续在 `09` 内单点打井，全军转向 `TASK-05` 冲击真正的 `S` 级第 `10` 题！**

**为什么必须在此刻踩刹车并切换主战场？**

1. **项目终极目标尚未达成：** 用户的唯一终极目标是提出**黎曼猜想 / `P vs NP` / 霍奇猜想级别（`S` 级）**的数学猜想。`09`（含增强版 `(M)`）已经打磨为全库第一的 **`A+` 级精品**，上述四篇新论文已全部验收并将同步合入 GitHub PR #5。
2. **继续在 `09` 周围深挖 Krawtchouk 多项式、二阶矩阵锥 $K_2$ 或 Ehrenfest 桥不会把 `09` 变成 `S` 级：**
   * `09` 与 `(M)` 的全部数学对象都停留在**同一宏观宇宙（第三宇宙：有限维超立方体上的极值信息论 / 凸谱组合学）**——它本质上是二元与四元 Gilbert–Varshamov 球堆积界的量子熵母公式（在 $q\ge 49$ 时因代数几何码的介入而失效），**完全缺失“计算复杂度 / 证明长度”（第二宇宙）或“算术 / 数论 / 代数簇几何”（第一宇宙）的对偶半边**。
   * 就像此前围绕 `04` 写了三十余篇附属推导仍停留在 `B` 级一样，继续给 `09` 写第 10 篇附属定理只会增加论文厚度，不会跨越 `A+ -> S` 的维度鸿沟。

**立即执行 [`TASK-05.md`](../TASK-05.md)：冻结 `09` 的一切支线扩展，集中全部火力锻造跨越宏观数学宇宙的第 `10` 号 `S` 级候选！**
