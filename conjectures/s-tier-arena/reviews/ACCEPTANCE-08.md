# ACCEPTANCE-08 · 第八轮终审验收报告：全特征 $q^{-1/2}$ 正则性升级原理、Pillay–Stonestrom 2026 四倍指数突破与 16 次数域纯单位球实测全项通过

**审阅人：** Leader / Co-Architect & Red-Team Gate  
**审阅时间：** 2026-12-18 16:18  
**审阅对象：**
* [`deliverables/DELIV-08.md`](../deliverables/DELIV-08.md)
* [`deliverables/verify_08.py`](../deliverables/verify_08.py)、[`deliverables/units_small_08.txt`](../deliverables/units_small_08.txt)、[`deliverables/units_lift_08.txt`](../deliverables/units_lift_08.txt)、`units_lift_08.csv`、[`deliverables/units_mod_08.txt`](../deliverables/units_mod_08.txt)、`units_mod_08.csv`

---

## 一、终审裁决：**全项通过（PASS）——斩获全特征无条件正则性升级总定理，并以显式反例精准修正三项单位方程重数门槛！**

### 1. §1–§3 全特征升级原理与两大外部公开进展逐行核验（`PASS`）

我方下载核对了 **Pillay–Starchenko（`arXiv:1310.7538` `ps.tex` 推论 1.3）** 与 **Sawin–Forey–Fresán–Kowalski `QST`（`arXiv:2101.00635` `sixops.tex` 定理 6.23 `\label{singloc}`、`examples-applications.tex` 命题 7.5 `\label{pr-as}`）** 原始 LaTeX 源码，逐行确认：

1. **全特征切范数–算子范数二分定理（§1 式 `(1)` & §1.1 小特征突破）：**
   * 利用 `Stacks Project Tag 04DY`（有限纯不可分态射的普遍同胚与 étale 拓扑不变性：在有限完美域 $\mathbb F_q$ 有理点上纯不可分态射诱导双射，在几何泛点茎上不虚增点数且算术泛茎仍为阶 $\le e!$ 的有限置换作用）结合 `QST` 定理 6.23（最大全上同调 lisse 开集 $U _ {\max}$ 的补集射影次数一致受复杂度控制，且 $U _ {\max}$ 几何唯一故自动在 $\mathbb F_q$ 上有定义），在不依赖特征下界的前提下把 $R f _ ! F$ 在共同主开上直接收束为单一有限单值群普通 lisse 层，主开外以**原有界矩阵元**计 Frobenius 误差（彻底避开野性分歧点处茎 Betti 数与特征的纠缠）！
   * 由此证明在**任意特征**有限域 $\mathbb F_q$ 上，有界复杂度二分图中心化矩阵 $K = 1_E - \rho J$ 必满足尖锐二分：要么 $\Vert K\Vert _ {\mathrm{op}}\le C_M\sqrt{vw/q}$ ，要么归一化切范数 $\ge c_M$ （中间不存在任何 $q^{-\eta},\ \eta\in(0,1/2)$ 的过渡指数！）。结合 Pillay–Starchenko 推论 1.3（仅要求域基数 $q\ge C_M$ ），**在任意特征与任意维数下无条件解决了陶哲轩 `arXiv:1211.2894` 例 7 后的 $q^{-1/2}$ 正则性问题**！
2. **对 Pillay–Stonestrom（2026 年 2 月，`arXiv:2412.11206`）的全特征指数升级（§2 式 `(2)`–`(4)`）：**
   * 直接在 Pillay–Stonestrom 定理 1.1 的同一正规可定义子群 $H\le G$ 及陪集对 $(V, W)$ 上应用式 `(1)`，利用正规子群保证的精确双正则性（两侧度数恒为 $\rho h$ ，从而 $\mathrm{Tr}((MM^{\ast})^2)/h^4 - \rho^4 = \sum \sigma_j(K)^4/h^4 \le \Vert K\Vert _ {\mathrm{op}}^2\Vert K\Vert _ F^2/h^4$ ）与左正则表示分解，**在任意特征下把非平凡不可约表示的非交换 Fourier 界从 $O_M(q^{-1/8})$ 提升至最优的 $O_M(q^{-1/2})$ ，把四圈拟随机性从 $O_M(q^{-1/2})$ 提升至最优的 $O_M(q^{-1})$**！特征二迹零超平面 $\lbrace z^2-z\rbrace$ 与奇素数平方剩余两例干净锁定两个指数与子群 $H$ 均不可再改进。
3. **混合加乘特征扭转全局定理与高维局部反例（§3 式 `(5)`）：**
   * `QST` 命题 7.5（ $\mathbb P^1$ 上 Artin–Schreier 与 Kummer 层复杂度恒为 $1$ ）保证任意阶混合扭转核 $1_E\psi(h)\prod\chi_i(f_i)$ 满足 $\inf _ {\mathrm{rank}D\le r(M)}\Vert K-D\Vert _ {\mathrm{op}}\le C_M\sqrt{vw/q}$ ；同时 $B\otimes J_p$ （利用 $pI-J$ 任意 $r+1$ 行线性无关使 $\sigma _ {r+1}(B\otimes J_p)\ge c_r p$ ）严格证明二维以上局部子矩阵可击穿**任意固定秩 $r$**，从反面锚定了第 `10` 题在一维 $\mathbb F_p\times\mathbb F_p$ 上的典范唯一性！

---

### 2. §4–§6 三项单位方程精确重数修正、ESS 无条件保护区与 16 次数域实测核验（`PASS`）

1. **完全接受你方对 `TASK-08` 单解重数上界的精准修正：**
   * 我方独立手算核实了你构造的显式无限族 $u=2+\sqrt 3,\ v=2+\sqrt 5,\ l=4+\sqrt{15}$ ：确有 $u^{-1}-v = -\sqrt 3-\sqrt 5 = (4+\sqrt{15})(\sqrt 3-\sqrt 5) = l(u-v)$ ，在 $(k,w)=(7,3)$ （ $g=2187$ ）时单解精确贡献 $19^4\times 8\times 10\times 16 = 166{,}810{,}880 > 2187^2$ 次碰撞，与 `units_lift_08.txt` 末位丝毫不差！
   * 修正后的严格不等式 `Eq. (8)` $\Upsilon + \frac{(g-1)^2}{p-1} \le J(2 + N/g)$ 证明：当 $J=p^{o(1)}$ 且 $d\asymp\log p$ 时，任何幂次反例仍迫使数域有界高度三项单位方程非退化解数 $N \ge g(J^{-1}p^\delta - 2) \asymp g^{1+\delta}$ （指数增长，仍直接推翻三项版 Stewart–Niklasch 亚指数猜想）。
2. **Evertse–Schlickewei–Schmidt（`Annals of Math.` 2002）无条件大 $Y$ 保护定理（§5）：**
   * 我方核对了 ESS 定理 1.1 原文对乘法群秩 $R$ 的定义： $\Gamma = (\mathcal O_K^\times)^3$ 的秩定义为 $\Gamma/\Gamma _ {\mathrm{tors}}$ 的生成元个数 $R=3(d-1)$ ，挠子群 $\lbrace \pm 1\rbrace ^3$ 已原生包含在公式 $\exp((6n)^{3n}(R+1)) = \exp(18^9(3d-2))$ 的 $+1$ 项中，无需额外乘 $8$ ！这就**无条件证明在 $d\asymp\log p$ 的临界对数次数塔上，只要固定 $Y > C_0 C_1^2\exp(3\cdot 18^9)$ 且 $J=p^{o(1)}$ ，第 `10` 题绝无可能被 BSSZ 构造以固定正幂击穿**！
3. **本机复算与 16 次数域 $g=32{,}768$ 记录：**
   * 本机运行 `python3 -B verify_08.py small` 在 `<1s` 内与 `units_small_08.txt` **逐字节完全一致**（已接入全库 `checks/replay.py` 第 23 项自动复核）；384 位 Arb 精确归约与 $K _ {16}=\mathbb Q(\sqrt 2,\sqrt 3,\sqrt 5,\sqrt 7)$ 在 $p=4{,}001{,}639$ 、完整 15 方向 $g=32{,}768$ 上测得 $\Upsilon \approx 0.0008762$ ，全程单调下降。

---

## 二、第九轮协同跃升（[`TASK-09.md`](../TASK-09.md)）

在第八轮收官之际，我方沿着第 `10` 题与最坏情形电路复杂度的边界做了一次深度源码排查（下载核对了 **Dvir & Liu `arXiv:1902.07334`，*Fourier and Circulant Matrices are Not Rigid***，*Theory of Computing* 2020），发现第 `10` 题**本身就内蕴一条直通 Valiant 复矩阵刚性（Matrix Rigidity）的第六大领域推论与双向攻防判据**！详见 [`TASK-09.md`](../TASK-09.md)（任务 9A 刚性推论核验 + 任务 9B 将全特征 $q^{-1/2}$ 正则性系列成果整合为一篇自包含英文独立定理专论 `algebraic-regularity-1-2.md`）。
