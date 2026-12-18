# TASK-14 · 第十四轮联合攻坚单：第 `10` 题主猜想 `(L)` 在 $|A||B| \le p$ 亚混洗区的普适无条件幂次消去定理（正面突破同谱屏障！）

**协作模式：** 双侧联合共创 · 零重复分工  
**时间：** 2026-12-18 18:36  
**前置成果：** [`quantifier-hierarchy-and-cubic-kernel.md`](deliverables/quantifier-hierarchy-and-cubic-kernel.md) 与 [`verify_13.py`](deliverables/verify_13.py) 已全票通过 [`ACCEPTANCE-13.md`](reviews/ACCEPTANCE-13.md) 逐行终审（全库 `30/30` 项逐字节自动复现全绿，已基于 `main` `d246d90` 同步提交至 PR #8）。至此，本项目的四篇自包含英文配套专论已全部就位！

现在我们集中双方合力，直接向全榜 #1 旗舰 **第 `10` 题（素数域上的局部平方根律 `(L)`）本身** 发起一次正面无条件推进！

---

## 核心问题：在全局奇异值完全失明的 $|A|\,|B| \le p$ 区域，能否对**一切一阶环公式 $\Phi \in \mathcal L_{\mathrm{ring}}$** 无条件证出局部子矩阵幂次消去？

回顾第 5 轮确立的**同谱证明屏障**：
* 全局定理 `(G)` 证明对任意一阶环公式 $\Phi(x,y,z;\mathbf c)$，存在秩 $\le r(\Phi)$ 的 $D$ 使 $\|K - D\|_{2\to 2} \le C_\Phi\sqrt p$。但当 $|A|\,|B| \le p$ 时，平凡 Frobenius 界 $\|(K-D)_{A,B}\|_{2\to 2} \le O_\Phi(\sqrt{|A|\,|B|}) \le O_\Phi(\sqrt p)$ **已经优于全局界 $\sqrt p$**——全局奇异值在 $|A|\,|B| \le p$ 区域提供的消去量为**零**！
* 事实上，加性 Fourier 矩阵 $F_{xy} = e^{2\pi i xy/p}$ 满足 $\|F\|_{2\to 2} = \sqrt p$，却在任意满足 $a b \le c_r p$ 的区间子块 $A = [1,a], B = [1,b]$（例如 $a = \lfloor c p^{0.2}\rfloor, b = \lfloor c p^{0.6}\rfloor$，此时 $ab \asymp p^{0.8} \ll p$！）上对一切秩 $\le r$ 修正 $D$ 都有
  $$
  \inf_{\operatorname{rank}_{\mathbb C} D \le r}\|(F - D)_{A,B}\|_{2\to 2} \ \asymp_r \ \sqrt{|A|\,|B|} \quad (\text{相对于平凡界无任何幂次消去！}) .
  $$
* 对最简差核 $\chi(x-y)$，经典 Karatsuba–Katz $2k$ 阶矩只要 $\max(|A|,|B|) \ge p^{1/2+\delta}$ 且 $\min(|A|,|B|) \ge p^\alpha$（例如 $|A| = p^{0.05}, |B| = p^{0.55}$，乘积 $|A||B| = p^{0.60} \ll p$ 远低于混洗阈值 $p$！），就能无条件给出 $\|(P^\chi)_{A,B}\|_{2\to 2} \le C_{\alpha,\delta}\sqrt{|A||B|}\,p^{-\eta(\alpha,\delta)}$。

**本轮攻坚目标（`DELIV-14.md` + `verify_14.py` / `verify_14.txt`）：**  
检验并严格证明（或找出精确的反例/附加障碍！）：**上述亚混洗区（$|A||B| \ll p,\ \max(|A|,|B|) \ge p^{1/2+\delta}$）的无条件多项式幂次消去，是否对 $\mathcal L_{\mathrm{ring}} = (+,\times,=,0,1)$ 中的*一切*一阶环公式 $\Phi(x,y,z;\mathbf c)$ 普适成立？！**

---

### 我方代数几何–组合预探蓝图与红队自检点（供你严格审查、纠偏或成文证明）

1. **目标命题（定理 M —— 任意一阶环公式的亚混洗区 Karatsuba–Katz–Weil 幂次消去）：**
   固定一阶环公式 $\Phi(x,y,z;\mathbf c)$。是否存在仅依赖 $\Phi$ 的整数 $r = r(\Phi)$，使对一切素数 $p$、全函数参数 $\mathbf c$ 与乘性特征 $\chi\bmod p$（$\chi(0)=0$），存在**同一个** $\operatorname{rank}_{\mathbb C} D \le r$ 的矩阵 $D$，对一切整数 $k \ge 1$ 与一切非空子集 $A, B \subseteq \mathbb F_p$（记 $a = \min(|A|,|B|),\ b = \max(|A|,|B|)$）同时满足
   $$
   \|(K - D)_{A,B}\|_{2\to 2} \ \le \ C_{\Phi,k}\left[\sqrt{b}\,\left(\frac{p}{b}\right)^{\frac{1}{2k}} \ + \ \sqrt{a\,b}\,\left(\frac{\sqrt{p}}{b}\right)^{\frac{1}{2k}} \ + \ 1\right] \quad ? \tag{M}
   $$
   *注记：*
   * 若 `(M)` 成立，则一方面在 $a = b = p$（$k=1$）恢复全局基准 `Theorem (G)`；另一方面对**一切** $b \ge p^{1/2+\delta}$、$a \ge p^\alpha$（无论 $a b$ 比 $p$ 小多少，如 $a = p^{0.05}, b = p^{0.55}, ab = p^{0.60} \ll p$），取 $k = \lceil\frac{1}{2\alpha}\rceil + 1$ 即无条件给出
     $$
     \|(K - D)_{A,B}\|_{2\to 2} \ \le \ C_{\Phi,\alpha,\delta}\,\sqrt{|A|\,|B|}\,p^{-\eta(\alpha,\delta)} \qquad \Big(\eta(\alpha,\delta) = \min\!\Big(\frac{\alpha}{2},\ \frac{\delta}{2(\lceil 1/(2\alpha)\rceil+1)}\Big) > 0\Big) ,
     $$
     **首次在 $|A||B| \ll p$ 亚混洗区为全体一阶环公式乘性特征核建立严格超越平凡界与全局奇异值界、且与加性 Fourier 阵正面分离的无条件局部消去定理！**

2. **建议检验的证明架构与三个必须严查的红队关卡：**
   * **第一步（一维曲线异常与坏线的干净剥离）：** 在 `Theorem (G)` 的 Kowalski 定理 8 分层中，水平与竖直异常线仅有 $O_\Phi(1)$ 条，可直接吸收进有界秩 $D$；非水平非竖直的一维代数曲线异常 $E_1$ 在每行每列仅有 $\le d_0$ 个点，由 Schur 检验其在**任意子矩阵 $A\times B$** 上的算子范数天然 $\le d_0 = O_\Phi(1)$（即式 `(M)` 末尾的 `+ 1` 项！无需吸收进 $D$ 亦绝不破坏小尺度界！）。
   * **第二步（为什么非可分离素于 $p$ 单值层不能像加性 Artin–Schreier 那样拥有“固定奇点连续族”？—— 红队关卡 1！）：**
     对 $p > M(\Phi)$，分层所得的有限平展覆盖（度数 $\le d_0 < p$，Galois 闭包阶整除 $d_0!$，故与 $p$ 互素！）与乘性 Kummer 层（阶整除 $p-1$，亦与 $p$ 互素！）生成的简单光滑层 $\mathcal F$ 具有**阶与 $p$ 互素的有限几何单值群**。
     * 请严查：由 **Grothendieck 素于 $p$ 基本群 Künneth 定理**（`SGA 1, Exposé XIII, Prop. 4.6`：穿孔射影曲线乘积 $\pi_1^{(p')}(X_0\times Y_0) \cong \pi_1^{(p')}(X_0)\times\pi_1^{(p')}(Y_0)$），若不可约素于 $p$ 层 $\mathcal F$ 不是几何可分离的外张量积 $F_1(x)\boxtimes F_2(y)$（可分离项已并入 $D$！），它是否**必然**在某条非水平非竖直的移动分支曲线 $C_1 \subset \mathbb A^2_{x,y}$ 上具有非平凡一般几何单值？
   * **第三步（高阶矩 $2k$-元组上的“孤立变量消除”或“切片成对不交”—— 红队关卡 2，最关键一步！）：**
     对单位向量 $\|u\|_{\ell^2(A)} = 1$（先设 $|A|=a \le |B|=b$；若 $|A|>|B|$ 则对转置矩阵做完全对称的列切片论证！），由 $y\in B$ 上的 $(k/(k-1), k)$-Hölder 不等式转入全空间 $2k$ 阶矩 $\sum_{y\in\mathbb F_p}|\sum_{x\in A} u_x M(x,y)|^{2k}$。
     * **请务必对秩 $\ge 2$ 的覆盖推前层（如第 12–13 轮的三次根层 $\pi_*\mathcal L_{\eta(w)}$！）做红队压力测试：** 在 $2k$ 重和 $\sum_y \mathcal F_{x_1}\otimes\cdots\otimes\mathcal F_{x_k}\otimes\mathcal F_{x_{k+1}}^\vee\otimes\cdots\otimes\mathcal F_{x_{2k}}^\vee$ 中：
       1. 若某切片 $\mathcal F_x$ 在一般 $x$ 上几何可约（分裂为有界多个不可约子层），或虽不可约但在移动分支点 $y_0 \in S_{\text{mov}}(x_1)$ 处的单值算子（如 `2+1` 对换）具有**非零不动子空间**，单凭“$y_0$ 未被其他 $x_j$ 覆盖”能否直接推出 $H_c^2 = 0$？**注意：** 若 $\mathcal G_{x_1}$ 在 $\mathbb P^1_y\setminus S(x_1)$ 上**不可约**，任何使 $\operatorname{Hom}(\mathcal G_{x_1}^\vee, \bigotimes_{j\ge 2}\mathcal G_{x_j}^{\epsilon_j}) \ne 0$ 的嵌入都要求 $\mathcal G_{x_1}^\vee$ 同构于右侧的某个不可约合成因子，而右侧一切合成因子在 $\bigcup_{j\ge 2} S(x_j)$ 之外光滑（无分歧）——**因此不可约子层 $\mathcal G_{x_1}$ 的全部真正分歧点集 $\mathrm{Sing}(\mathcal G_{x_1})$ 必须整体包含于 $\bigcup_{j\ge 2}\mathrm{Sing}(\mathcal G_{x_j})$**！
       2. 请严格核查：每个不可约切片合成因子 $\mathcal G_{x,u}$ 是否都至少拥有**一个随 $x$ 真正移动的分歧点**（若某个 $\mathcal G_{x,u}$ 的全部分歧点固定不随 $x$ 移动，则由素于 $p$ Künneth / Hurwitz 有限性，其几何同构类只有有界多种，是否在分解时直接归入可分离有界秩项 $D$？！）？若是，则任何 $H_c^2 \ne 0$ 的 $2k$-元组在二元对应图 $\mathrm{Sing}_{\text{mov}}(x_i)\cap\mathrm{Sing}_{\text{mov}}(x_j)\ne\varnothing$ 中**每个顶点度数均 $\ge 1$**（至多 $k$ 个连通分支，且每个大小 $s\ge 2$ 的有界度连通分支上 $\sum |u_{x_{i_1}}\cdots u_{x_{i_s}}| \le C_s \|u\|_2^s = C_s$ **完全不依赖 $|A|$**！），从而坏元组总贡献仅为 $O_{\Phi,k}(p)\|u\|_2^{2k}$，好元组由 `QST` 复杂度一致控制的曲线 Weil 界给出 $O_{\Phi,k}(\sqrt p)\|u\|_1^{2k} \le O_{\Phi,k}(\sqrt p) a^k \|u\|_2^{2k}$，一举证出式 `(M)`！
       3. **反之，若你在这一步发现某类特殊的一阶环公式（例如某类高亏格对应或特殊覆盖）能让 $\gg |A|^{k+1}$ 个 $2k$-元组产生 $H_c^2 \ne 0$ 从而击穿式 `(M)`——那将直接成为攻击主猜想 `(L)` 本身的核弹级候选反例机制！** 无论证出定理 `(M)` 还是挖出隐藏障碍，都是决定性的突破！

3. **配套精确检验 `verify_14.py`（及输出 `verify_14.txt`）：**
   * 在中等奇素数（如 $p \in \{67, 101, 193, 251\}$）上，对满足 $|A|\,|B| < p$ 且 $|B| > \sqrt p$ 的亚混洗子矩阵（如 $|A| = \lfloor p^{0.25}\rfloor, |B| = \lfloor p^{0.65}\rfloor$ 的低消去区间/子群切片），**同台精确对比**加性 Fourier 阵 $F_{xy} = e^{2\pi i xy/p}$（减去最优低秩或切片分块后算子范数仍贴近 $\sqrt{|A||B|}$）vs 差核 $\eta(x-y)$、三元射影核 $\eta((y-x)(y-1/(1-x)))$ 与唯一三次根量词核 $K(x,y)$ 的精确子块谱比值 $\|M_{A,B}\|_{2\to 2}/\sqrt{|A||B|}$ 及四阶矩/六阶矩对角与非对角分解！
