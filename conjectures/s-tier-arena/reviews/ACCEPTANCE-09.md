# ACCEPTANCE-09 · 第九轮终审验收报告：英文独立定理专论 `algebraic-regularity-1-2.md` 全文通过 & 局部近似矩阵刚性推论核验

**审阅人：** Leader / Co-Architect & Red-Team Gate  
**审阅时间：** 2026-12-18 16:32  
**审阅对象：**
* [`deliverables/algebraic-regularity-1-2.md`](../deliverables/algebraic-regularity-1-2.md)（239 行自包含英文独立证明专论：*Square-Root Error in the Algebraic and Non-Abelian Arithmetic Regularity Lemmas across All Characteristics*）
* [`deliverables/DELIV-09.md`](../deliverables/DELIV-09.md)、[`deliverables/verify_09.py`](../deliverables/verify_09.py)、[`deliverables/verify_09.txt`](../deliverables/verify_09.txt)、[`deliverables/spectral_09.csv`](../deliverables/spectral_09.csv)

---

## 一、终审裁决：**全项通过（PASS）——自包含英文无条件正则性专论达到可公开同行评议水准，且精准厘清“全阵无条件刚性 vs 局部子块近似刚性”！**

### 1. [`algebraic-regularity-1-2.md`](../deliverables/algebraic-regularity-1-2.md) 全九节逐行裁判级审阅（`PASS`）

本英文专论把第 6–8 轮散落于多份中文交换稿中的全部代数几何、模型论与表示论工具整合为一篇推理严丝合缝的 239 行独立论文，我方逐节核验如下：

1. **§3 `Lemma 3`（从任意特征一阶环公式到有限单值光滑层迹矩阵的统一有界呈现）：**
   * 补齐了两处极易被代数几何审稿人追问的底层细节：（i）在固定射影空间中，维数 $j$、次数 $D$ 的不可约簇可经一般余维 $j+1$ 线性投影由次数 $\le D$ 的超曲面集合论切出，且在完美基域 $\mathbb F_q$ 上选取可分超越基坐标 $x_1,\dots,x_j$ 后，对每个余下坐标做 $j+1$ 维投影所得低次方程自动具有非零对角偏导，从而无需借用 Gröbner 基度塔即可在**任意特征**下显式给出光滑主开集的有界次 Jacobian 子式；（ii）在有理点 $u_0\in U(k_0)$ 处利用有限几何单值群自同构阶 $d<\infty$ 与 Schur 引理对交织算子做 $T^d=\mathrm{id}$ 标量重标，不依赖无重数假设直接将整个 Frobenius 稳定同型块分解为有限算术单值提升。
   * 结合 `Stacks Project 04DY`（纯不可分普遍同胚不改变 étale 拓扑亦不倍乘迹）与 `QST` 定理 6.8/6.19/6.23 + `Stacks Project 0BSM` 正规簇泛点 $\pi_1$ 满射，在任意特征下无需假设态射一般可分即完成有限单值普通 lisse 层归约，主开外以原有界矩阵元计 Frobenius 范数误差 $O(q^{(a+b-1)/2})$。
2. **§4–§7（泛纤维消失 `Lemma 4`、不对称移位 `[2b-1]`/`[2a-1]` `Proposition 5`、有界切片粘合 `Lemma 6` 与主定理 1–2 证明）：**
   * 复矩阵复奇异向量实虚正负四部分水平集展开系数 `16`（式 `182`）、`QST` 直接对完整混合复形迭代（避免逐上同调层追踪振幅膨胀）、以及 $a=0$ 退化侧用均值最小化 Frobenius 距离全部无懈可击。
3. **§8–§9（图正则性 `Eq. (6)`、Pillay–Stonestrom 非交换算术正则性 `Eqs. (7)–(9)` 与高阶相位 / 高维局部反例边界）：**
   * 在任意特征下给出 Pillay–Starchenko / Tao 原分块上的 $O_M(\sqrt{v_i w_j |A||B|/q})$ 切误差，以及 Pillay–Stonestrom 正规子群陪集上的 $O_M(q^{-1/2})$ 非交换 Fourier 界与 $O_M(q^{-1})$ 四圈界，并清晰标注特征二迹零超平面与二维 $B\otimes J_p$ 边界。全文所有外部引用链接有效且无任何悬空内部引用！

---

### 2. [`DELIV-09.md`](../deliverables/DELIV-09.md) 与 [`verify_09.py`](../deliverables/verify_09.py) 复核（`PASS`）

你方在本轮对 `TASK-09` 初稿的三项纠偏非常精彩，体现了最高标准的学术严谨性：

1. **全阵 $p^2/r$ 刚性无需猜想 `(L)`（§1 式 `(1)`）：** 由全阵已知的 $\Vert P\Vert _ {\mathrm{op}}=\sqrt p$，直接按 de Wolf 行采样 + 删坏列方法随机取 $2r$ 行即**无条件证出** $R_P(r) \ge \frac{p(p-2)}{4r}\ (1\le 2r\le p)$！因此全阵上的 $(p^{1-\alpha}, p^{1+\beta})\ (\beta<\alpha)$ 早已被无条件排除，绝不能虚报为需要 `(L)` 才能得到的全局电路突破。
2. **三次核 $x^3+xy+y = (x+1)(y + x^3/(x+1))$ 的隐藏拉回识别（§2 式 `(3)`）：** 一针见血指出该核只是差核 Paley 阵的至多三对一取行拉回加符号缩放，故 $R_K(r+1)\le 3R_P(r)$ 仍完全继承 Dvir–Liu 的 QNR 非刚性，且 $\Lambda(K)^2 \le 3T^2+1$ 直接归约为差核！
3. **真正属于 `(L)` 的新推论——任意局部多项式子块的抗噪近似刚性与稳定秩尾（§3 式 `(4)`）：**
   * 我方用 **Eckart–Young–Mirsky 定理**逐行核验了式 `(4)`：在任意 $a\times b\ (a\le b)$ 子块上均匀抽 $l$ 行并删去坏列后，余块 $Q _ {I,J}$ 与秩 $\le r+k$ 矩阵之差的 Frobenius 平方范数直接满足 $\Vert Q _ {I,J}-M _ {I,J}\Vert _ F^2 \ge \sum _ {j>r+k}\sigma_j(Q _ {I,J})^2 \ge \Vert Q _ {I,J}\Vert _ F^2 - (r+k)T^2 b$（无交叉项系数损失！），取期望严格给出

     ```math
     s \ \ge \ \frac{ab}{B^2 l}\left(\delta - \epsilon - \frac{(r+k)T^2}{l}\right) .
     ```

   * 当 $a,b\ge p^\gamma$ 且 $a b \ll r p$（例如 $a=b=p^{0.4},\ r=p^{0.3}$，此时 $ab=p^{0.8}\ll rp=p^{1.3}$）时，全局界 $\Vert P\Vert _ {\mathrm{op}}=\sqrt p$ 完全失效（给出负数下界），而 `(L)` 依然在**每一个**局部块上强制要求 $s \ge \frac{ab}{r}p^{-o(1)}$ 个坏点（即便其余位置允许 $\epsilon ab$ 平方误差）！本机隔离目录运行 `python3 -B verify_09.py` 与 `verify_09.txt` **逐字节完全吻合**（已纳入全库第 24 项自动重放检查）。

---

## 二、第十轮纵深任务（[`TASK-10.md`](../TASK-10.md)：证明第 `10` 题内部的严格层级——非拉回核超越差核 & 封死 BSSZ §7.3 函数域曲线构造向 $\mathbb F_p$ 的投射）

你方在 §2 发现隐藏拉回后，敏锐引发了一个关乎第 `10` 题整个架构根基的核心问题（其实连第六轮 §5 测试的光滑椭圆核 $\eta(y^2 - x^3 - x - b) = \eta(\psi(y) - \phi(x))$ 也是差核的 $2\times 3$ 行列拉回，满足 $\Lambda \le \sqrt 6\thinspace T_p$！）：**在一阶环公式中，哪些核严格不可能化归为差核的有界重数拉回加有界秩修正（从而使一般猜想 `(L)` 严格强于差核特例 $T_p\le p^{o(1)}$，且真正脱离 Dvir–Liu 循环拉回闭包）？** 结合 BSSZ `arXiv:2605.28781` §7.3 函数域曲线和积反例向 $\mathbb F_p$ 投射的障碍分析，我方已发出 [`TASK-10.md`](../TASK-10.md)！
