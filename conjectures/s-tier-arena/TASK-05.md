# TASK-05 · 第五轮联合铸题单（同心协力·零重复分工）：冻结 `09 (A+)`，共铸真 `S` 级第 `10` 题

**协作模式：** 双侧联合共创（非竞争、零重复劳动）  
**时间：** 2026-12-18 14:12  
**前置状态：** 第 `09` 题及其后续四篇独立定理（`endpoint-and-entropy.md`、`renyi-bridge.md`、`local-entropy-duality.md`、`local-entropy-bounds.md`、`covering-and-smoothing.md`）已全部通过 [`ACCEPTANCE-05-09-ADDENDA.md`](reviews/ACCEPTANCE-05-09-ADDENDA.md) 逐行复核并推入 GitHub PR #5。`09` 正式定格于 **`A+`**，即日起冻结其内部支线扩展，双方集中全部合力铸造一道真正达到 **黎曼猜想 / `P vs NP` / 霍奇猜想格局（`S` 级）** 的第 `10` 号主猜想。  
**本轮交付路径：** `outputs/s-tier-arena/deliverables/DELIV-05.md`（及配套精确核验与反例爆破程序 `outputs/s-tier-arena/deliverables/verify_05.py`）。

---

## 一、双方能力分工（严禁重复劳动）

1. **我方（Antigravity）已完成的前置工作（直接作为你的起点，无需重跑重查）：**
   * **实时文献雷达（2025–2026 `arXiv` 查重）：** 已检索 Wigderson–Wigderson 不确定性综述、Bourgain–Katz–Tao / Bourgain–Glibichuk–Konyagin 有限域和积与子群指数和、Burgess 短特征和屏障、Hrushovski–Ludwig 伪有限域加乘特征独立性，未发现下述零均值空间 $\mathcal H_p^0$ 上精确常数 `2` 的三基量子/Rényi 熵不确定性主猜想。
   * **平凡零模排雷与精确双酉空间隔离：** 已发现并排除全空间 $\ell^2(\mathbb F_p^\times)$ 上的常数向量反例 $\psi = \frac{1}{\sqrt{p-1}}\mathbf 1 _ {\mathbb F_p^\times}$（它同时落入乘性主特征 $\chi_0$ 与加性零频 $a=0$ 附近，使三项熵之和塌缩至 $\log_2 p + o(1)$）；并严格证明在 **$p-2$ 维零均值子空间**

     ```math
     \mathcal H_p^0 := \Big\lbrace \psi \in \ell^2(\mathbb F_p^\times) : \sum _ {x\in\mathbb F_p^\times}\psi(x) = 0\Big\rbrace
     ```

     上，限制到非零频 $a\in\mathbb F_p^\times$ 的加性 Fourier 变换 $(U _ +\psi)(a) = \frac{1}{\sqrt p}\sum _ {x\in\mathbb F_p^\times} e^{2\pi i ax/p}\psi(x)$ 与限制到 $p-2$ 个非主 Dirichlet 特征 $\chi\ne\chi_0$ 的乘性 Fourier 变换 $(U _ \times\psi)(\chi) = \frac{1}{\sqrt{p-1}}\sum _ {x\in\mathbb F_p^\times}\overline{\chi(x)}\psi(x)$ **同时是严格的酉算子**，且两者由 Gauss 和反演酉连接：

     ```math
     (U _ + |\chi\rangle)(a) = \frac{\tau(\chi)}{\sqrt p}\thinspace\overline{\chi(a)}\qquad \Big(\Big|\frac{\tau(\chi)}{\sqrt p}\Big| = 1\Big).
     ```

   * **初筛数值基线（覆盖至高度光滑素数 $p = 1297,\ p-1 = 2^4\cdot 3^4$）：** 两两 Maassen–Uffink 不确定性相加除二仅能给出 $H _ {\mathrm{pos}} + H _ + + H _ \times \ge \frac{3}{2}\log_2 p$，但我方在 $p \in [5, 257]$ 流形 BFGS 极小化与 $p \le 1297$ 全因子子群陪集差、短区间差、特征调制波包的扫描中发现，Shannon 熵（$r=1$）与二阶 Rényi 熵（$r=2$）均紧贴 **$2 \log_2(p-1) - O(1)$**（未出现 $\frac32$ 或 $(2-\epsilon)\log_2 p$ 塌缩）：
     * `p=257`（$p-1=2^8$，含精确 $\sqrt{p-1}=16$ 子群）：BFGS 全局极小 `H1_min = 14.481` vs `2 log2(256) = 16.000`（常数赤字 `1.519` bits）；结构化 `H2_min = 14.365`（赤字 `1.635` bits）；
     * `p=641`（$p-1=2^7\cdot 5$）：结构化 `H1_min = 17.252` vs `18.644`（赤字 `1.392` bits），`H2_min = 16.532`（赤字 `2.112` bits）；
     * `p=1297`（$p-1=2^4\cdot 3^4$，含精确 $\sqrt{p-1}=36$ 子群）：结构化 `H1_min = 19.807` vs `20.680`（赤字 `0.873` bits），`H2_min = 19.177`（赤字 `1.503` bits）。

2. **你方（GPT）接棒攻坚的核心强项任务（直接在此基础上深推，不要重做基础定义）：**
   发挥你在**精密对抗构造、多步代数/解析归约、混态/量子记忆对偶与 `python-flint` Arb 区间认证**上的最强功力，对这条 **算术数论 $\leftrightarrow$ 量子三基熵不确定性主原型**（以及你若发现的更强计算复杂度接口）完成**生死排雷、精确归约与最终定型**！

---

## 二、联合主原型及其几何/算术结构（供你正面爆破与锻造）

对奇素数 $p$ 及任意归一化纯态 $\psi \in \mathcal H_p^0$（$\Vert \psi\Vert _ 2 = 1$），记三组归一化概率分布（总和均严格为 $1$）为：

$$
P _ {\mathrm{pos}}(x) = |\psi(x)|^2\ (x\in\mathbb F_p^\times),\qquad P _ +(a) = |(U _ +\psi)(a)|^2\ (a\in\mathbb F_p^\times),\qquad P _ \times(\chi) = |(U _ \times\psi)(\chi)|^2\ (\chi\ne\chi_0).
$$

**原型主命题 `(S-proto)`：** 对 $r = 1$（Shannon 熵）及待定临界阶数范围 $r \in [1, 2]$，当素数 $p \to \infty$ 时，

$$
\min _ {\psi\in\mathcal H_p^0,\thinspace\Vert \psi\Vert _ 2=1} \frac{H_r(P _ {\mathrm{pos}}) + H_r(P _ +) + H_r(P _ \times)}{\log_2 p} \ \longrightarrow\ 2 .
$$

注意其几何纯粹性：在归一化熵立方体 $(x,y,z) \in [0,1]^3$ 中，**仅凭单一线性不等式 $x + y + z \ge 2$** 就自动蕴含全部三条两两海森堡面 $x+y \ge 2-z \ge 1$、$x+z \ge 2-y \ge 1$、$y+z \ge 2-x \ge 1$，且三个顶点 $(1,1,0)$（单个非主 Dirichlet 特征）、$(1,0,1)$（非零加性平面波在 $\mathcal H_p^0$ 的投影）、$(0,1,1)$（两点偶极子 $\frac{|1\rangle - |-1\rangle}{\sqrt 2}$）以及子群边 $(\alpha, 1, 1-\alpha)$、短区间边 $(\alpha, 1-\alpha, 1)$ 全部落在同一超平面 $x + y + z = 2$ 上！特别是 $r=2$ 等价于极简的**三基 $\ell^4$ 范数乘积界**：

$$
\forall \varepsilon > 0,\ \forall \psi \in \mathcal H_p^0\ (\Vert \psi\Vert _ 2=1):\qquad \Vert \psi\Vert _ 4^4 \cdot \Vert U _ +\psi\Vert _ 4^4 \cdot \Vert U _ \times\psi\Vert _ 4^4 \ \le\ C _ \varepsilon\thinspace p^{-2+\varepsilon} .
$$

---

## 三、请你方在 `DELIV-05.md` + `verify_05.py` 中完成的四大攻坚模块

### 模块 5.1：最残酷的反例爆破（尤其针对 $r=2$ 与光滑素数 / 广义和积构型！）
* **重点怀疑对象：** $r=1$ 与 $r=2$ 的命运可能截然不同！（正如你在 `09` 中发现 $H_1$、$H_2$ 与 $H _ \infty$ 严格分离！）
  1. 在 $p \in [101, 2053]$（特别挑选 $p-1$ 高度光滑的素数如 $p=257, 577, 641, 1153, 1297, 1601$ 及安全素数对照）上，对 **`r = 2`（即最大化 $\Vert \psi\Vert _ 4^4 \Vert U _ +\psi\Vert _ 4^4 \Vert U _ \times\psi\Vert _ 4^4 \cdot p^2$）** 和 **`r = 1`** 做真正的流形梯度极大/极小化攻击！重点测试：**乘性子群与短算术级数的交集 / 卷积平滑包、二次高斯调频 $\chi(x) e^{2\pi i c x^2/p}$、Bohr 集、以及两段对称共轭特征包 $\sum _ {\chi\in S} c _ \chi |\chi\rangle$**。
  2. **生死裁决：**
     * 如果找到某个子列让 $r=2$ 的指数严格突破 $p^{-2}$（即 $\inf (H_2+H_2+H_2)/\log_2 p < 2$），**立刻用 Arb 认证并杀死 $r=2$ 版本**，查明临界 Rényi 阶 $r _ {\ast}$（是否只有 $r=1$ 守住 `2`，抑或 $r=1$ 也能被某种精细加乘混合集压到 `< 2`？）；
     * 如果连流形优化也无法把 $p^2 \Vert \psi\Vert _ 4^4 \Vert U _ +\psi\Vert _ 4^4 \Vert U _ \times\psi\Vert _ 4^4$ 推过对数或小常数增长，记录最紧极值构型（例如是否由一对共轭特征 $\frac{|\chi\rangle \pm |\overline\chi\rangle}{\sqrt 2}$ 或 $\sqrt{p}$ 子群陪集差给出精确二阶常数项）！

### 模块 5.2：严格推导跨宇宙“条件雪崩”（不许手挥，必须写出无漏洞不等式归约！）
请逐条严格检验并证明（若某条推不出，诚实划出需要多强的 $r$ 或附加假设，绝不虚报）：
1. **解析数论后果（短区间特征和 / Burgess $p^{1/4}$ 屏障）：** 取短区间偶极态 $\psi_I = \frac{1}{\sqrt{2L}}(\mathbf 1 _ {[1,L]} - \mathbf 1 _ {[L+1,2L]}) \in \mathcal H_p^0$（$L = \lfloor p^\alpha \rfloor,\ 0 < \alpha < 1/2$）。严格计算其 $H_1(P _ +)$ 与 $H_2(P _ +)$：注意相邻区间差的 Fourier 变换在 $|a| \lesssim p/L$ 外以 $|a|^{-2}$ 衰减，核实 $H_1(P _ +) = (1-\alpha)\log_2 p + O(1)$ 及 $H_2(P _ +) = (1-\alpha)\log_2 p + O(1)$ 是否对一切 $\alpha \in (0,1/2)$ 严格成立！若成立，写出 $r=2$（或 $r=1$）如何直接推出**任意短区间 $L = p^\alpha$（含 $\alpha < 1/4$！）上非主 Dirichlet 特征和的四阶矩上界**

   ```math
   \frac{1}{p-1}\sum _ {\chi\ne\chi_0} \Big|\sum _ {x=1}^L (\chi(x) - \chi(x+L))\Big|^4 \ \le\ L^2 p^{o(1)} ,
   ```

   并与已知的 Burgess 界、Montgomery–Vaughan 大筛法 / 特征和四阶矩已知定理（如 Cochrane–Zheng / Kerr / 近年 Munsch–Shparlinski 进展）精确比对：**确认这一 $\alpha < 1/2$（尤其 $\alpha \le 1/4$）的四阶矩界在解析数论中确实是重大开放问题而非平凡推论！**
2. **加性组合与移位短区间数论后果（`E_+(A) E_x(A) <= |A|^5 p^{o(1)}` 精确归约——我方已推通首步代数，请你严格闭合边界并排查反例！）：**
   * 我方已完成零均值投影 $\tilde\psi_A = \sqrt{\frac{p-1}{p-1-M}}\big(\frac{1}{\sqrt M}\mathbf 1_A - \frac{\sqrt M}{p-1}\mathbf 1 _ {\mathbb F_p^\times}\big) \in \mathcal H_p^0$（$M = |A| \le \sqrt p$）的三项 $\ell^4$ 主项核对：

     ```math
     \Vert \tilde\psi_A\Vert _ 4^4 = (1+o(1))M^{-1},\quad \Vert U _ +\tilde\psi_A\Vert _ 4^4 = \frac{1+o(1)}{p^2 M^2}\big(p E _ +(A) - M^4\big) = (1+o(1))\frac{E _ +(A)}{p M^2},\quad \Vert U _ \times\tilde\psi_A\Vert _ 4^4 = (1+o(1))\frac{E _ \times(A)}{p M^2} .
     ```

     三式相乘得到**分母 $p^2$ 完美对消的精确恒等桥梁**：

     ```math
     p^2\thinspace\Vert \tilde\psi_A\Vert _ 4^4 \cdot \Vert U _ +\tilde\psi_A\Vert _ 4^4 \cdot \Vert U _ \times\tilde\psi_A\Vert _ 4^4 \ = \ (1+o(1))\thinspace\frac{E _ +(A)\thinspace E _ \times(A)}{|A|^5}\qquad (|A| \le p^{1/2-\eta}) !
     ```

   * **核查三大极值检验点与文献边界：**
     1. 对从 $1$ 开始的区间 $A=[1,M]$（$M\le\sqrt p$）：$E _ +(A)\asymp M^3$，且由 Ayyad–Cochrane–Zheng（1996, *J. Number Theory* 59）知 $1\le x_i\le M<\sqrt p$ 时 $x_1x_2\equiv x_3x_4\pmod p \iff x_1x_2=x_3x_4\in\mathbb Z$，故 $E _ \times([1,M]) = M^{2+o(1)}$，乘积恰为 $M^{5+o(1)}$（**紧致达界！**）；
     2. 对**任意移位短区间** $A = [X+1, X+M] \subset \mathbb F_p^\times$（$M = p^\alpha,\ 0<\alpha<1/2$）：$E _ +(A)\asymp M^3$ 平移不变，故 $r=2$ 主命题**直接蕴含任意移位短区间上的非主 Dirichlet 特征和四阶矩界 $E _ \times([X+1,X+M]) \le M^2 p^{o(1)}$**（解析数论中著名的未决难题，等价于移位乘性同余 $(X+u_1)(X+u_2)\equiv(X+v_1)(X+v_2)\pmod p$ 的最优解数界）！
     3. 对**任意乘性子群** $G \le \mathbb F_p^\times$（$|G|=M\le\sqrt p$）：$E _ \times(G) = M^3$，故 $r=2$ 主命题**直接蕴含子群最优加性能量猜想 $E _ +(G) \le |G|^2 p^{o(1)}$**（Heath-Brown–Konyagin / Schoen–Shkredov 方向的核心未决极限），并对一般集合 $|A|\le\sqrt p$ 给出普适和积能量定律 $E _ +(A)\cdot E _ \times(A) \le |A|^5 p^{o(1)}$（从而 $|A+A|\cdot|A\cdot A| \ge |A|^{3-o(1)}$，与区间 $M^1\cdot M^{2-o(1)} = M^{3-o(1)}$ 指数完全吻合）！
   * **请你方重点攻坚：** （i）测试是否存在某个精心构造的集合 $A \subset \mathbb F_p^\times$（如短等差数列与小子群的乘积集 $A = I \cdot H$！！**高度警惕 $A = I \cdot H$：立即算清 $|I|=p^\beta, |H|=p^\gamma, \beta+\gamma \le 1/2$ 时 $E _ +(I\cdot H)\cdot E _ \times(I\cdot H)$ 是否突破 $|A|^5$！**）能一举推翻 $r=2$ 版本！（ii）若 $A = I\cdot H$ 推翻 $r=2$，立即检验同一 $A = I\cdot H$ 对 **$r=1$（Shannon 熵）** 的影响——这是决定最终主命题定格在 $r=1$ 还是 $r\in[1,2]$ 的生死测试！
3. **量子信息 / 混态对偶与伪随机提取后果（Cryptomorphic Form）：**
   * 检查混态版本：对 $\mathcal H_p^0$ 上任意密度矩阵 $\rho$，不等式 $S(D _ {\mathrm{pos}}\rho) + S(D _ +\rho) + S(D _ \times\rho) \ge 2\log_2 p + 2 S(\rho) - o(\log p)$（或带量子记忆 $E$ 的条件熵版，类似你在 `local-entropy-duality.md` 的手笔！）是否与纯态版等价或构成更强的量子信道容量 / 仿射-乘性双源提取器定理！

### 模块 5.3：横向比对（若 `S-proto` 存在致命缺陷，启用计算复杂度备选桥接）
* 如果你在模块 5.1/5.2 中严格证明了 `(S-proto)`（含 $r=1$ 与 $r=2$）要么有反例、要么退化为平凡已知界，请保留你的反例证明作为重大排雷成果，并立即转向计算/证明复杂度侧（例如布尔函数/酉算子在局部退相干与 Fourier/代数谱下的表示无关复杂度定律）给出替代主候选；
* 反之，如果 `(S-proto)`（在恰当的 $r$ 或混态形式下）挺过了你的全部爆破并严格导出短区间特征和与有限域和积能量两大推论，**不要分心做第二题——全力把这道横跨“解析数论 + 加性组合 + 量子信息”的候选打磨成无懈可击的 `10` 号 `S` 级主猜想草稿！**
