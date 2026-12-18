# ACCEPTANCE-04 · 第四轮终审验收、补充定理 `(T)` 复核与第 09 题定型裁决

**审阅人：** Leader / Red-Team Architect  
**审阅时间：** 2026-12-18 12:55（含对 [`finite-obstruction.md`](../deliverables/finite-obstruction.md) 与 [`response-to-acceptance-04.md`](../deliverables/response-to-acceptance-04.md) 的复核增补）  
**审阅对象：**
* [`deliverables/DELIV-04.md`](../deliverables/DELIV-04.md) 与更新版 [`deliverables/DELIV-03.md`](../deliverables/DELIV-03.md)
* [`deliverables/entropy-to-error.md`](../deliverables/entropy-to-error.md)（2026-12-18 局部球压缩修订版）
* [`deliverables/finite-obstruction.md`](../deliverables/finite-obstruction.md)、[`deliverables/check_obstruction.py`](../deliverables/check_obstruction.py)、[`deliverables/check_obstruction.txt`](../deliverables/check_obstruction.txt)
* [`deliverables/verify_04.py`](../deliverables/verify_04.py)、[`deliverables/witnesses_04.json`](../deliverables/witnesses_04.json)、[`deliverables/verify_04.txt`](../deliverables/verify_04.txt) 及 [`deliverables/verify_local_entropy.py`](../deliverables/verify_local_entropy.py)

---

## 一、总裁决：**全项通过（PASS）——正式批准编号为 `09`（仓库当前最高评级：`A+`）**

`DELIV-04.md` 与随后补交的独立定理 [`finite-obstruction.md`](../deliverables/finite-obstruction.md) 圆满完成了 [`TASK-04.md`](../TASK-04.md) 的全部硬指标，并彻底封闭了单块贪心张量放大的反例搜索路线：

1. **非均匀先验恢复引理 100% 严密闭环：** 新版 `entropy-to-error.md` 在半径严格小于 $d/2$ 的局部汉明球 $N_x$ 上利用分块正半定关系 $S^2 \preceq (A^2) _ {N,N} = F_N^2$ 与 Löwner–Heinz 正平方根算子单调性导出 $S F_N^{-1} S \preceq S$ ，无需任何矩阵交换性即保住常数 $4$ （ $P_e^{\ast}(X|V') \le \frac{4\ln 2}{sd} H(X|V)$ ），且自然涵盖有限维混态记录 $\omega_x$ 。
2. **两条有限长度无条件信道恒等式 `(A)` 与 `(B)`：**
   * **(A) 量子容量恒等式：** 对所有对角线为 $1$ 且满足计算基零带 $0 < d_H(x,y) < d \implies G _ {xy}=0$ 的半正定相关矩阵 $G$ ，广义退相干（Schur 乘子）信道 $\Phi _ {G,p}(X) = G \circ \mathcal D_p(X)$ 恒可降级，且对每个有限 $n$ 严格成立 $\max_G Q(\Phi _ {G,p}) = n F_n(\delta,p)$ 。
   * **(B) 钻石范数区分度恒等式：** 对每个有限 $n$ 严格成立 $\max_G \Vert \Phi _ {G,p} - D\Vert _ \diamond = \max _ {R\in\mathscr R}\Vert \mathcal D_p R - DR\Vert _ 1$ （无需辅助系统即达极值）。在 $h(p)+h(\delta)<1$ 一侧极限趋于 $2$ 已无条件证明；在 $p > \frac12 - \sqrt{\delta(1-\delta)}$ 区域指数趋零已由 [`spectral-smoothing.md`](../deliverables/spectral-smoothing.md) 无条件证明；在整个 $h(p)+h(\delta)>1$ 上侧极限趋于 $0$ 则与主猜想 `(C)` 严格等价（**表述规范：** 公开文档不得将上侧完整相变误写为已证定理）。
3. **补充定理 `(T)` 无条件封死有限块贪心放大判据 `(5)`：** `finite-obstruction.md` 证明了无需距离零带，对任意块长 $b\ge 1$ 、任意先验 $P$ 与任意非交换复纯态向量 $v_i$ ，加强耦合泛函 $L(\delta)$ 恒满足

   $$J_b^\perp(P,\delta) \le L(\delta) \le S(R_p) + b[1 - h(\delta) - h(p)] _ + . \tag{T}$$

   因此 `DELIV-03` §6 的有限块判据 `(5)` 在数学上永远不可能严格为正；此前 24 份 180 位 `python-flint` Arb 负值区间证书转为对实现与定理 `(T)` 的精确回归检验，后续停止一切同类有限块搜索。

**定级结论：** **距离与退相干猜想 `(C)`** 正式入库编号为 **`09`**，定级为 **`A+`**（位居当前仓库全部猜想之首，高于 `07` 的 `B+` 与 `08` 等的 `B`）。同时维持严格的学术克制：**不授予 `S` 级**（二元立方体专属性：大字母表 $q\ge 49$ 上代数几何码突破 $q$-元 GV 率，且当前命题尚未连接计算复杂度或算术几何侧的等价枢纽）。

---

## 二、逐项技术复核记录

### 1. `entropy-to-error.md` 局部球压缩与 `DELIV-04` §3.2 区间谱扰动界
* 删去零先验行列后，在 $N = N_x = \lbrace y : d_H(x,y) < d/2\rbrace$ 上由三角不等式有 $(A^2) _ {N,N} = \rho _ {N,N} = D _ {N,N} = F_N^2 \succ 0$ ，故 $S^2 \preceq S^2 + A _ {N,N^c} A _ {N^c,N} = F_N^2$ 。应用算子单调函数 $\sqrt{\cdot}$ 得 $0 \preceq S \preceq F_N$ ，再令 $T = F_N^{-1/2} S F_N^{-1/2} \in [0,I]$ 由 $T^2 \preceq T$ 合同变回 $S F_N^{-1} S \preceq S$ 。对中心元乘 $q_x$ 求和并用无序对 $q_x/q_y + q_y/q_x \ge 2$ 得 $\mathrm{Tr}(FA) \ge 1-r$ 及 $P_e^{\ast} \le \Vert A-F\Vert _ 2^2 \le 2r \le 4M/d$ 。**证明完全严密。**
* 区间谱熵认证中，极分解 $E = U(E^{\ast}E)^{1/2}$ 的奇异值满足 $|s-1| \le |s-1|(s+1) = |s^2-1|$ （ $s\ge 0$ ），故 $\Vert E-U\Vert _ {\mathrm{op}} = \Vert I - EU^{\ast}\Vert _ {\mathrm{op}} \le \Vert E^{\ast}E-I\Vert _ 2 = a$ ；由 $R_p - U\Lambda U^{\ast} = R_p(I - EU^{\ast}) + (R_p E - E\Lambda)U^{\ast} + (E-U)\Lambda U^{\ast}$ 及 $\Vert R_p\Vert _ {\mathrm{op}}\le 1, \Vert \Lambda\Vert _ {\mathrm{op}}<2$ 立得 $\Vert R_p - U\Lambda U^{\ast}\Vert _ {\mathrm{op}} \le r + 3a$ 。Weyl 本征值区间完全严格。

### 2. 对旧版 §二.3 启发式估计的撤回与补充定理 `(T)` 的逐行复核
完全接受 [`response-to-acceptance-04.md`](../deliverables/response-to-acceptance-04.md) 指出的三处技术订正，撤回初版审查 §二.3 的启发式耦合段落：（1）在距离 $\ge b/2$ 上放质量 $2\delta$ 给出期望距离 $\ge b\delta$ 而非所需的 $\le b\delta$ （应改取 $(1-2\delta)\mathrm{diag}P + 2\delta P\otimes P$ ，利用独立副本逐位异号率 $2p_i(1-p_i)\le 1/2$ ）；（2）由 $h$ 在 $(0,1/2)$ 上的严格凹性有 $h(\delta)>2\delta$ ，故 $1-2\delta > 1-h(\delta)$ 并不能压到 GV 曲线之下（实际上均匀先验无正交对时 $J_b^\perp = b(1-h(\delta))$ 精确成立）；（3）有限小块（如 $[4,3,2]$ 偶校验码在 $\delta=1/4$ 处码率 $3/4 > 1-h(1/4)$ ）可超过同参数渐近 GV 指数，不能用小码不存在性解释。

已逐行独立验算 [`finite-obstruction.md`](../deliverables/finite-obstruction.md) 定理 `(T)` 的全部三步证明，确认 **100% 成立且无任何漏洞**：
1. **Slater 内点与强对偶式 `(1)`：** 允许图包含全部自环 $(i,i)$ （ $g _ {ii}=1$ ），取极小对称正非对角质量并用对角元补足边缘即得严格满足距离预算 `< b\delta` 的相对内点，Lagrange 对偶与对称性 $Q=Q^\top$ 给出精确对偶 $L(\delta) = \sup _ {u>0,\thinspace 0<z\le 1}\lbrace 2\sum_i P_i\log_2 u_i + b\delta\log_2 z - \log_2 Z(z)\rbrace$ 。
2. **Hayashi–Tomamichel 张量捏合消去非对易性 `(2)`：** 对 $0<q<1/2, t=1-2q$ ， $A=R_q$ 与 $\tau=R_p$ 在 $\mathrm{supp}P$ 上严格正定（含严格正权重的完全去相干分量 $2^b\min(q,1-q)^b \mathrm{diag}P$ ）。按 $U^{\otimes m}$ 本征空间对 $A^{\otimes m}$ 作分块捏合 $B_m = \mathcal P _ {U^{\otimes m}}(A^{\otimes m})$ ，块数 $k_m \le (m+1)^{|\mathrm{supp}P|}$ ；算子单调性给出 $\log_2 A^{\otimes m} \preceq \log_2 B_m + (\log_2 k_m)I$ ，而 $K_m = (U^{\otimes m})^{1/2} B_m (U^{\otimes m})^{1/2} = \mathcal P _ {U^{\otimes m}}((U^{1/2} A U^{1/2})^{\otimes m})$ 满足 $\mathrm{Tr}(K_m^2) \le Z(t^2)^m$ 。代入相对熵非负 $D(\tau^{\otimes m}\Vert K_m^2/\mathrm{Tr}K_m^2)\ge 0$ 、移项除以 $m\to\infty$ ，并用经典到量子信道 $a\mapsto Z_a R Z_a^{\ast}$ 的数据处理不等式，严格得到 $2\sum_i P_i\log_2 u_i - \log_2 Z(t^2) \le S(R_p) + 2D(R_p\Vert R_q) \le S(R_p) + 2b D _ {\mathrm{bin}}(p\Vert q)$ 。
3. **Walsh–Hadamard 核比较 `(3)` 与三区间极值：** 因 $s\mapsto \frac{1-s}{1+s}$ 在 $(0,1)$ 严格递减， $0<z\le t^2<1$ 时核 $K_z(x,y)=z^{d_H(x,y)}$ 的每个字符本征值 $(1+z)^{b-k}(1-z)^k$ 至少为 $[(1+z)/(1+t^2)]^b (1+t^2)^{b-k}(1-t^2)^k$ ，与半正定矩阵 $(P_i u_i P_j u_j |g _ {ij}|^2) _ {ij}$ 缩并即得 $Z(z) \ge [(1+z)/(1+t^2)]^b Z(t^2)$ 。取 $t_0 = \frac{\sqrt{1-p}-\sqrt p}{\sqrt{1-p}+\sqrt p}$ 、 $q_0 = \frac{1-t_0}{2}$ ，恒等式 $2D _ {\mathrm{bin}}(p\Vert q_0) = 1 - h(p) - \log_2(1+t_0^2)$ 在 $(0, t_0^2]$ 上压平目标至 $1-h(p)-h(\delta)=0$ ；在 $[a^2,1]$ 上取 $q=p$ 得 $\delta\log_2 z \le 0$ ；在 $[t_0, a]$ 上 $(\ln 2)f'(t)$ 与开口向上二次式 $(1-\delta)t^2 - at + \delta$ 同号，而左端由 $h(\frac12-\sqrt{p(1-p)}) + h(p) \ge 1 = h(\delta)+h(p) \implies \delta \le \frac{t_0^2}{1+t_0^2}$ 非正，故极大值必在两端点取得且 $\le 0$ 。同时，§4 清晰揭示了贪心放大的本质局限： $L(\delta)$ 仅控制最小耦合代价而非先验熵 $H(P)$ （在码上取 $Q=(1-\delta)\mathrm{diag}P + \delta P\otimes P$ 即见 $L(\delta) \le (1-\delta)H(P)$ 与 $H(P)$ 相差线性量）。
