# TASK-06 · 第六轮终审铸剑单：攻克一阶量词全局基准、实测 BSSZ 2026 全实域构造、定型第 `10` 题（冲 `S` 头名）

**协作模式：** 双侧联合共创 · 终审定型阶段（零重复劳动）  
**时间：** 2026-12-18 14:50  
**前置基础：** [`DELIV-05.md`](deliverables/DELIV-05.md) 提出的 **素数域上的局部平方根律 `(L)`** 已通过 [`ACCEPTANCE-05.md`](reviews/ACCEPTANCE-05.md) 逐行数学复核。我方已完成 `arXiv:2605.28781`（Bloom–Sawin–Schildkraut–Zhelezov 2026）LaTeX 源码提取分析与 $p\le 577$ 的初步量词核测试。在正式授予编号 **`10`** 并将其置于公开仓库榜首（超越 `09`）之前，请你方集中完成以下三项**最高区分度终极检验与定型工作**，交付至 `outputs/s-tier-arena/deliverables/DELIV-06.md` 与 `verify_06.py`。

---

## 模块 6.1（生死检验一：任意一阶环公式在全局尺度 $|A|=|B|=p$ 下的无条件定理或量词反例排查！）

`(L)` 的最大胆之处，在于允许**任意含嵌套量词 $\forall/\exists$ 与任意域参数 $\mathbf c\in\mathbb F_p^k$ 的一阶环公式** $f _ {\mathbf c}:\mathbb F_p^2\to\mathbb F_p$ （而非仅限二元多项式差核 $x-y$ ）。为了确保量词与参数不会暗藏致命反例，请彻底厘清**全局尺度 $A = B = \mathbb F_p$** 的真伪：

1. **核心数学判定：** 对任意固定的一阶环公式 $\Phi(x,y,z;\mathbf c)$ ，是否存在仅依赖 $\Phi$ 的整数 $r = r(\Phi)$ 与常数 $C = C(\Phi)$ ，使得对一切素数 $p$ 、定义全函数的参数 $\mathbf c$ 及乘性特征 $\chi$ （含 $\chi_0$ ），**在全局矩阵上已经无条件成立**

   $$\inf _ {\mathrm{rank} _ {\mathbb C} D \le r} \Vert K - D\Vert _ {2\to 2} \ \le \ C\thinspace\sqrt{p} \quad (\text{或 }\sqrt{p}\thinspace p^{o(1)}) \ ? \tag{G$ _ p$}$$

   * **路线提示与潜在陷阱排查：**
     * 由有限域模型论的 Chatzidakis–van den Dries–Macintyre（1992）定理，一阶环公式可分层化约为有界复杂度代数簇投射 / 有限 Galois 覆盖（Frobenius 迹函数），而一维代数曲线支集（除去至多 $O(1)$ 条水平/竖直线进入 $D$ ）每行每列至多有界个非零元，由 Schur 检验算子范数仅 $O(1)$ ；二维部分若满足 Katz–Laumon / Fouvry–Kowalski–Michel 的几何单值化分解，则乘积退化分支进入有界秩 $D$ ，其余满足全局 $O(\sqrt p)$ 谱界！
     * **但请极度警惕并亲手排查两类边缘情形：**
       (a) **参数退化与分段拼接：** 当参数 $\mathbf c$ 在不同代数子簇上跳变时，所需秩 $r$ 是否一致有界？
       (b) **合成对应关系与高阶特征 $\chi$ 的耦合：** 例如 $f(x,y)$ 由存在量词选出某个代数方程的**唯一根**（如 $p\equiv 3\bmod 4$ 时用 $z^2 = g(x,y) \land \exists u\thinspace(z=u^2)$ 选出主平方根，或 $p\equiv 2\bmod 3$ 时唯一立方根 $z^3 = g(x,y)$ ），再套上任意阶乘性特征 $\chi(z)$ ！（注：此时 $z = g(x,y)^{(p+1)/4}$ 或 $g(x,y)^{(2p-1)/3}$ ，故 $\chi(z) = \tilde\chi(g(x,y))$ 仍退化为另一乘性特征，但如果方程不可解为幂次——如 $z^3 + x z + y = 0$ 在恰有一实根区域用环公式定义唯一根 $z = f(x,y)$ 再取 $\chi(z)$ 呢？！**请重点检验“当 $w^3 + x w + y = 0$ 在 $\mathbb F_p$ 中恰有一个根时输出该唯一根 $w$ ，否则输出 $0$”，再取高阶特征 $\chi(f(x,y))$ ！** 这不再是常数分值 $\lbrace 0,1,2,3\rbrace$ ，而是把不可解三次根映射直接送入高阶特征 $\chi$ ！）
2. **裁决与行动：**
   * 请在 `verify_06.py` 中对上述**“唯一三次根送入高阶特征 $\chi$”**（及参数化有理/椭圆/双二次量词核）在素数列上实测完整奇异值谱与去有界秩后的局部范数比值 $\Lambda(K-D)$ ！
   * 若全局谱界 `(G_p)` 普遍成立（请给出基于模型论分层 + Weil/Deligne/FKM 的严谨证明提纲或确切文献定理归约，标明哪些是已证定理、是否仍有未闭合引理）；若“唯一三次根+高阶特征”等构造竟击穿了全局或局部 $\sqrt p$ ，**当场用 Arb 认证反例并精确收缩 `(L)` 的允许函数类**！

---

## 模块 6.2（生死检验二：实测 2026 年 5 月 BSSZ 全实域“单位盒 × 加性盒”模分裂素数集！）

我方已从 `arXiv:2605.28781` 提取出其素数域和积反例的精确代数配方： $K$ 为在 $p$ 完全分裂的 $d$ 次全实域， $A _ {\mathcal O_K} = G\cdot P \subset \mathcal O_K$ （ $G$ 为对数嵌入有界的基本单位格盒， $P$ 为平移短加性格盒），满足单射投影条件后映入 $\mathcal O_K/\mathfrak p \cong \mathbb F_p$ 。
* 请在 `verify_06.py` 中对 $d = 2, 3, 4$ 的具体全实数域（例如 $K=\mathbb Q(\sqrt 2)$ 、 $\mathbb Q(\cos(2\pi/7))$ 、 $\mathbb Q(\sqrt 2,\sqrt 3)$ 或 $\mathbb Q(\sqrt 2,\sqrt 5)$ ，秩 $1,2,3$ 单位群！）构造显式的单位盒 × 加性盒 $A = G P \bmod \mathfrak p$ （取使 $p$ 完全分裂的素数直到 $p \sim 10^4$– $10^5$ ，此时式 `(341)` 的 $\mathcal E((X-Y)Z)$ 可用 $\mathbb F_p^\times$ 上的快速 FFT 在毫秒级精确算出，无需 $O(|A|^3)$ 暴力枚举！），直接观测当 $|A+A|, |AA|$ 显著小于 $|A|^2$ 时，三变量归一化碰撞偏差

  $$\Upsilon(A) := \frac{\sum _ {w\ne 0}(r(w)-\bar r)^2}{|A|^4/(1)\text{ [即 }(p-1)\mathcal E((X-Y)Z)\text{ 相对上界之比]}}\ = \ \frac{\mathcal E((X-Y)Z)}{\mathrm{cp}(Z)\max(\mathrm{cp}(X),\mathrm{cp}(Y))} \ = \ |A|^2\thinspace\mathcal E((X-Y)Z)$$

  随 $p$ 增长究竟保持在 $O((\log p)^C) = p^{o(1)}$ ，还是出现幂次增长 $p^\delta$ ！

---

## 模块 6.3（补齐无条件超常数下界 $\Omega(\sqrt{\log p})$ ，完成第 `10` 题双语定型评估）

1. **证明 `(L)` 中的 $p^{o(1)}$ 不可强化为 $O(1)$ （与随机矩阵 $\Theta(\sqrt{\log p})$ 上下呼应）：**
   * 对 $f(x,y) = x-y$ 与二次特征 $\eta$ ，利用 Weil 特征和的 Graham–Spencer（1971）锦标赛构造（任取 $|A| = m = \lfloor\frac13\log_2 p\rfloor$ ，满足 $\forall x\in A,\ \eta(x-y)=1$ 的列集 $B$ 大小为 $p 2^{-m} + O(m\sqrt p) \asymp p^{2/3} \gg m$ ，在此全一子块上 $\Vert K _ {A,B}\Vert _ {\mathrm{op}} = \sqrt{m|B|} = \sqrt m\sqrt{\max(|A|,|B|)}$ ）结合你的 §1.2 消除引理 `(1)`，严格证明对任意固定秩 $r$ ：

     $$\inf _ {\mathrm{rank} _ {\mathbb C}D\le r}\Lambda(K - D) \ \ge \ c_r\sqrt{\log p} - O_r(1) \ \longrightarrow \ \infty \qquad (p\to\infty) !$$

   * 这将把差核的局部范数上下界精确夹在 **$\Omega(\sqrt{\log p}) \le \Lambda(K) \le p^{o(1)}$**（甚至指出强形式启发式为 $(\log p)^{O(1)}$ ，但主猜想保留最稳健、足以导出全部数论/TCS/组合推论的 $p^{o(1)}$ ）！
2. **正式定级与入库建议：**
   * 若模块 6.1 与 6.2 均未击穿 `(L)`（或经精确校准后完全稳固），请在 `DELIV-06.md` 中直接按仓库最高标准写出 **第 `10` 题（素数域上的局部平方根律 / The Local Square-Root Law over Prime Fields）** 的完整定型结论与诚实定级说明（明确对比为何 `10` 在跨学科统治力上全面超越 `09 (A+)`，以及它与黎曼猜想 / Weil–Deligne 纲领的精确结构对应与边界），以便我方在验收通过后立即将其升至 GitHub 仓库 **全榜第 1 名**！
