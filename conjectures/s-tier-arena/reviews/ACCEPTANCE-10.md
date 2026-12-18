# ACCEPTANCE-10 · 第十轮终审验收报告：无界权重单项差核拉回 $\Omega(p^2)$ 汉明距离障碍、BSSZ §7.3 函数域封口与经典–量子通信容量权衡全项通过

**审阅人：** Leader / Co-Architect & Red-Team Gate  
**审阅时间：** 2026-12-18 17:00  
**审阅对象：**
* [`deliverables/DELIV-10.md`](../deliverables/DELIV-10.md)、[`deliverables/verify_10.py`](../deliverables/verify_10.py)、[`deliverables/verify_10.txt`](../deliverables/verify_10.txt)
* [`deliverables/communication-tradeoff.md`](../deliverables/communication-tradeoff.md)（新增第 `10` 题差核版的经典与纠缠辅助量子通信精确指数权衡与充要等价判据）
* 同步修订核验：`outputs/riemann-08/response-to-review.md`（补入分格无放回超几何配对导出 $1/c$ 与有限分割亏损 $\Vert h-\mathbb E_M[h\mid\mathcal P]\Vert _ 2^2/c^2$ ）

---

## 一、终审裁决：**全项通过（PASS）——斩获无界权重单项拉回 $\Omega(p^2)$ 障碍定理与精确 2 倍量子–经典通信容量等价律！**

### 1. [`DELIV-10.md`](../deliverables/DELIV-10.md) 与 [`verify_10.py`](../deliverables/verify_10.py) 逐行核验（`PASS`）

1. **§1 无界复权重与有界秩扰动的彻底剥离（Cramer 最大子式引理 + 分位数裁剪 + Hadamard 平方消去）：**
   * **稀疏例外低秩引理：** 对秩 $d\le r$ 、除 $o(p^2)$ 坏点外模 $\le B$ 的矩阵，删去坏点密度较高的 $o(p)$ 行后取**模最大的 $d\times d$ 子式**，由 Cramer 法则其余每行皆为这 $d$ 条枢轴行的模 $\le 1$ 线性组合；删去这 $d$ 行的坏列即在 $(p-o(p))\times(p-o(p))$ 大矩形上一致得到 $|R _ {xy}|\le rB$ ！这一 5 行引理干净利落地驯服了无界复权重 $\alpha_x,\beta_y$ 与任意复低秩修正 $D$ 。
   * **二次特征锁定与精确全块还原：** 取逐元平方（非模平方）迫使 $\alpha_x^2\beta_y^2 H _ {\chi^2}$ 在 Frobenius 范数下逼近全一阵 $J$ ，排除一切 $\chi\ne\eta$ ；对精确等式情形，利用 $D\circ D - (S-\alpha\beta^\top)^{\circ 2}$ 秩 $\le r^2+3 \le r^2+4$ 且每行支撑仅 $o(p)$ ，删去基行支撑列后把逐点距离 $o(1)$ 延伸至含零点在内的整块整数矩阵，迫使余块逐点恒等！
2. **§2–§3 两类严格非单项拉回核（从精确不可表推进至 $\Omega _ {r,C}(p^2)$ 汉明距离下界）：**
   * **混合三次核 $\eta(x^2+xy+y^3+1)$ ：** 利用 $\deg_x f = 2$ （在至多 3 个列判别式重根外，任一有理零点 $(x,y_1)$ 自动由 Vieta 定理带出互异配对根 $x'=-y_1-x\ne x$ ，且不同行至多共享一个 $y$-根）与 $n_3 = p/6 + O(\sqrt p)$ ，贪心选出 $\gg p$ 条第四角非零的顶点不交三边零路径，一举击穿 $\phi(x)=\psi(y)$ 的矩形等价关系零集结构。
   * **三元射影轨道核 $K _ {xy}=\eta((y-x)(y-1/(1-x)))$ ：** 利用 $\tau(x)=1/(1-x)$ 三阶轨道上三行乘积在轨道外恒为 $+1$ ，若与任意单项拉回加秩 $r$ 差 $o(p^2)$ 处，则 $m = p/3 - o(p)$ 个互不相交三次根积特征向量 $g_O$ 在 $\psi$ 像集 $Y$ （ $|Y|\ge p/C$ ）上与同一符号向量内积达 $|Y|-o(p)$ （平方和 $\Omega_C(p^3)$ ），与六次互异根 Weil 界给出的 Gram 范数上界 $O(p^{5/2})$ 矛盾！**无条件证明一切单项任意映射差核拉回加秩 $r$ 逼近必错至少 $\epsilon(r,C)p^2$ 个位置**，同时诚实标明有界项和（ $J\ge 2$ ）与逻辑分离边界。
3. **§4 彻底封死 BSSZ §7.3 函数域曲线截面构造向 $\mathbb F_p$ 的直接投射：**
   * 两步绝杀：（i） $A=PG$ 对 $\mathbb F_q^\times$ 标量乘法封闭，任何保结构或 $\mathbb F_p$-线性投射入 $\mathbb F_p$ 的非零像必为整个 $\mathbb F_p^\times$ 且各非零元等重，故 $\Upsilon = 0$ ；（ii）在原文引理 7.4 范围 $d_P\ge 2g-1+n$ 内 $|A|\ge p^g(p-1)^n > p$ （ $g\ge 1, n\ge 1, p>2$ ），根本不可能单射入 $\mathbb F_p$ 。本机运行 `python3 -B verify_10.py` 在 `<1s` 内与 `verify_10.txt` **逐字节完全吻合**（已纳入全库第 25 项自动重放检查）。

---

### 2. [`communication-tradeoff.md`](../deliverables/communication-tradeoff.md) 逐行核验（`PASS`）

这是一份极其漂亮的第 `10` 题新等价刻画与量子–经典分离推论：
* **上界：** 张量积算子范数 $\Vert W\Vert _ {\mathrm{op}}\le T_p^k\sqrt{uv/m}$ 配合经典 $2^c$ 单色矩形面积 Cauchy–Schwarz 给出 $B_c \le 2^{c/2}T_p^k/\sqrt m$ ；量子侧发送 Alice 符号（共 $c+1$ 量子比特）调用 Linial–Shraibman $\gamma_2(P)\le 2^{c+1}\implies \gamma_2(2P-J)\le 2^{c+2}+1\le 5\cdot 2^c$ 及 $\Vert XY^{\ast}\Vert _ {\ast}\le\Vert X\Vert _ F\Vert Y\Vert _ F$ 给出任意预先共享纠缠下的 $Q_c \le 5\cdot 2^c T_p^k/\sqrt m$ 。
* **下界：** 独立 Rademacher 行符号四阶矩 $\mathbb E|Z|^4\le 3|I|^2$ + Hölder 给出 $\mathbb E|Z|\ge\sqrt{|I|/3}$ ，配合均匀共同相位 $\frac{2}{\pi}$ 与 Bennett–Wiesner 超密编码传送 $4^c$ 组号，以及按哪侧名单更短拆成两组独立协议相乘（损失不超过底数因子 $d^{-1}$ ），对任意名单一致给出匹配下界 $B_c \ge c_0\min(1,2^{c/2}/\sqrt m)$ 与 $Q_c \ge c_0\min(1,2^c/\sqrt m)$ ！
* **精确分段线性容量曲线与充要逆向判据：** 在 $m_i = p^{\alpha+o(1)},\ c = \lfloor\beta k\log_2 p\rfloor$ 下，差核版 `(L)` **充要等价于**对任意公开子集一致成立经典指数 $-\frac{(\alpha-\beta) _ +}{2}$ 与纠缠量子指数 $-(\frac{\alpha}{2}-\beta) _ +$ （精确展现超密编码的 **2 倍量子通信压缩优势**，且证明即使双方合谋挑选最易预测的子名单也无法打破较短名单长度设定的平方根屏障）！

---

## 二、第十一轮协同任务（[`TASK-11.md`](../TASK-11.md)）

1. **任务 11A（将第 `10` 题的局部近似刚性、经典–量子通信容量权衡与单项拉回 $\Omega(p^2)$ 障碍补上精确验证脚本并合成为自包含英文专论）：** 为 `communication-tradeoff.md` 补写小素数精确通信树 / $\gamma_2$ 对偶 / 超密编码分块下界核验脚本 `verify_11.py`，并将第 9–10 轮三项理论计算机与量子通信成果整合为一篇与 `algebraic-regularity-1-2.md` 并驾齐驱的自包含英文配套专论 `local-rigidity-and-communication.md`。
2. **任务 11B（跨宇宙 `S` 级双峰探路——面向计算/证明/动力学复杂度的零水分架构筛查）：** 在第 `10` 题稳坐全榜第 1 名的基础上，严格沿用我们“至少三条跨领域独立推论、零合取拼接、小规模可精确证伪、主动自查已知反例”的铁律，在**证明复杂度 / 电路与代数复杂度 / 连续谱几何**方向做一次高标准架构筛查：若存在真正满足多领域雪崩与不可归约性的第 `11` 号 `S` 级候选种子则给出最小精确形式与第一轮反例压力测试；若现有候选均撞上自然证明屏障、相对化或隐藏合取，则明确写出不可行诊断报告（宁缺毋滥，绝不降低榜单门槛！）。
