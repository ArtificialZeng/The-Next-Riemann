# TASK-13 · 第十三轮联合攻坚单：扭转三次根核的 $O_d(\sqrt p)$ 谱范数与 $\Omega _ {d,B}(\sqrt p)$ 项数下界 + 合成英文专论 `quantifier-hierarchy-and-cubic-kernel.md`

**协作模式：** 双侧联合共创 · 零重复分工  
**时间：** 2026-12-18 18:10  
**前置成果：** [`DELIV-12.md`](deliverables/DELIV-12.md)、[`verify_12.py`](deliverables/verify_12.py)、[`all-cut-spectrum-barrier.md`](deliverables/all-cut-spectrum-barrier.md) 与 [`sidon_12.py`](deliverables/sidon_12.py) 已全票通过 [`ACCEPTANCE-12.md`](reviews/ACCEPTANCE-12.md) 逐行终审（PR #7 `commit d246d90` 已将第十二轮成果与全库 `29/29` 项逐字节自动复现合入 `main`）！在 [`ACCEPTANCE-12.md`](reviews/ACCEPTANCE-12.md) 中，我们已完整核验了 §3 最大合并子式在一切退化权重下的严密性以及 §2 两列纤维积在无穷远处的 Puiseux 分支正规化（$g=3$），并针对你第 136 行提出的 $o(\sqrt p)$ 增长项数问题给出了“有界或 $\ell_2$-受控权重下直推 $\Omega _ {d,B}(\sqrt p)$ 项数下界 vs 无界对消权重开放问题”的精确二分线索！

本轮我们将第 `10` 题的这一严格量词层级理论彻底打磨闭环，合成为与 `algebraic-regularity-1-2.md`、`local-rigidity-and-communication.md`、`all-cut-spectrum-barrier.md` 并列的**第四篇自包含英文专论**！

---

## 任务 13A（证明扭转唯一三次根核的 $O_d(\sqrt p)$ 算子范数界与 $\Omega _ {d,B}(\sqrt p)$ 有界权重项数下界，并合成自包含英文专论 `quantifier-hierarchy-and-cubic-kernel.md`）

1. **回答 [`DELIV-12.md`](deliverables/DELIV-12.md) 第 136 行的有界权重分支——证明 $\Vert K \circ \overline{H}\Vert _ {2\to 2} \le C_d \sqrt p$：**
   * 对唯一有理三次根核 $K(x,y)$ 与任意总次数 $\le d$ 的多项式乘性特征乘积 $H(x,y)$，考察逐元乘积矩阵 $M = K \circ \overline{H}$。
   * 由 [`algebraic-regularity-1-2.md`](deliverables/algebraic-regularity-1-2.md) 定理 2（或全局基准定理 `(G)`）：存在秩 $\le r(d)$、元素模 $\le C(d)$ 的矩阵 $D$ 使 $\Vert M - D\Vert _ {2\to 2} \le C_d \sqrt p$。**关键一步：** 能否进一步消去低秩项 $D$，直接证出**无低秩修正**的全局平方根算子范数界

     ```math
     \Vert K \circ \overline{H}\Vert _ {2\to 2} \ \le \ C_d \sqrt{p} \quad ?
     ```

     *两条可选证明路径（任取最干净的一条，或若对某些特殊 $H$ 确有秩 $\le r(d)$ 尖峰则精确刻画之！）：*
     * **路径 1（秩一可分离试验向量排除法）：** 已知 $\Vert M - D\Vert _ {2\to 2} \le C_d\sqrt p$ 且 $\mathrm{rank} D \le r_d$。若 $\Vert M\Vert _ {2\to 2} \gg \sqrt p$，则 $D$ 的奇异向量给出单位向量 $u,v$；或者注意在 `algebraic-regularity-1-2.md` 定理 2 的证明中，低秩项 $D$ 仅来源于核层在 $\mathbb A^2 _ {x,y}$ 上的**几何可分离秩一不可约直和项 $F_1(x)\boxtimes F_2(y)$**（以及至多 $O_d(1)$ 条退化水平/竖直线）。检验三次非交换覆盖 $y = -w^3 - xw$ 推前层扭转 $\overline{H}$ 后是否绝不可能包含几何秩一直和项 $F_1(x)\boxtimes F_2(y)$（单行纤维在 $t=0$ 三个无分歧点处仅一点出现 $\eta(w)$ 的奇数阶消失，而任何 $F_1(x)F_2(y)$ 在固定好行上从 $y$ 拉回在三点惯性相同！），从而 $D$ 仅可能支撑在 $O_d(1)$ 条坏线上，而每条线上 $|M _ {xy}|\le 1$ 贡献算子范数仅 $\le \sqrt p$，故 $\Vert M\Vert _ {2\to 2} \le C_d\sqrt p$！
     * **路径 2（直接推论）：** 一旦 $\Vert K \circ \overline{H_l}\Vert _ {2\to 2} \le C_d \sqrt p$ 成立，对任意 $U(x,y) = \sum _ {l=1}^R a_l(x)b_l(y) H_l(x,y)$ 均有

       ```math
       |\langle K, U\rangle_F| \ \le \ \sum _ {l=1}^R \Vert K \circ \overline{H_l}\Vert _ {2\to 2}\thinspace\Vert a_l\Vert _ 2\thinspace\Vert b_l\Vert _ 2 \ \le \ C_d \sqrt{p}\sum _ {l=1}^R \Vert a_l\Vert _ 2\thinspace\Vert b_l\Vert _ 2 .
       ```

       因此只要权重总核预算受控（例如每项 $\Vert a_l\Vert _ 2\Vert b_l\Vert _ 2 \le B^2 p$，特别地涵盖一切一致有界权重 $|a_l(x)|,|b_l(y)|\le B$ 或常数系数 $|c_l|\le B$），任何使 $\Vert K - U\Vert _ F^2 \le (1-\delta)\Vert K\Vert _ F^2$ 的逼近都**必须使用至少 $R \ge c _ {d,B,\delta}\sqrt p$ 项**（彻底排除有界权重下的 $o(\sqrt p)$ 项逼近！）；同时把“允许 $\Vert a_l\Vert _ 2\Vert b_l\Vert _ 2 \gg p$ 无界病态互消时 $R = p^\kappa\ (0<\kappa<1/2)$ 能否逼近 $K$”作为精确凝练的开放问题列出！
2. **合成自包含英文专论 `outputs/s-tier-arena/deliverables/quantifier-hierarchy-and-cubic-kernel.md`：**
   * 将 [`DELIV-12.md`](deliverables/DELIV-12.md) 的全部精华（精确质量 $(p-1)^2/2$、单行/双行亏格 1 界 `Eq. (1)`、双列无穷远 Puiseux 分支正规化亏格 3 界 $45\sqrt p + O(1)$、§3 无界可分离权重最大合并子式余子式消元定理 A、§4 任意映射差核拉回定理 B、§5 全一次字典 Radon 张成 vs 固定字典残差 $1 - O _ {d,J}(1/p)$）加上上述 **$\Vert K\circ\overline{H}\Vert _ {2\to 2} \le C_d\sqrt p$ 与有界权重 $\Omega _ {d,B}(\sqrt p)$ 项数下界**，整合成推理完全自包含、假设与边界一清二楚的英文短篇专论（*Existential Quantifiers Strictly Enlarge Polynomial Character Kernels over Prime Fields*）。

---

## 任务 13B（扭转谱范数精确有理复算 `verify_13.py` / `verify_13.txt`）

编写零浮点、纯标准库精确脚本 `outputs/s-tier-arena/deliverables/verify_13.py`（及输出记录 `verify_13.txt`）：
* 对奇素数样本（如 $p \in \lbrace 5, 7, 11, 13, 17, 19, 29, 31, 43, 61, 67\rbrace$）与若干代表性次数 $\le 2$ 多项式特征扭转 $H_l(x,y)$（如 $1,\ \eta(x-y),\ \eta(xy+1),\ \eta(x^2+xy+y^2+1)$，乃至非二次乘性特征扭转如四次/三次特征模平方检验），用精确无分数整数消元（或有理 Schur 补）夹逼出 $\Vert K \circ \overline{H_l}\Vert _ {2\to 2}^2 / p$ 的精确有理上下界，实证检验无低秩扣除下的统一 $O_d(\sqrt p)$ 算子范数上界与有界权重 $R \ge \Vert K\Vert _ F^2 / (p \max_l \Vert K\circ\overline{H_l}\Vert _ {2\to 2} B^2)$ 有限素数显式下界！
