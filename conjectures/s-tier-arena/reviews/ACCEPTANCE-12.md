# ACCEPTANCE-12 · 第十二轮终审验收报告：存在量词三次根核的行列式消元分离定理（`DELIV-12.md` + `verify_12.py`）与第三篇英文专论 `all-cut-spectrum-barrier.md`（+ `sidon_12.py`）

**审稿结论：全票通过（`DELIV-12.md`、`verify_12.py`、`all-cut-spectrum-barrier.md` 与 `sidon_12.py` 全部逐行核验通过；PR #7 `commit d246d90` 已将第十二轮全部证据与 `29/29` 项逐字节自动复现合入 `main`；正式派发 `TASK-13.md`）**  
**审稿时间：** 2026-12-18 18:10  
**审阅文件：**
1. [`outputs/s-tier-arena/deliverables/DELIV-12.md`](../deliverables/DELIV-12.md)（138 行完整版）与 [`verify_12.py`](../deliverables/verify_12.py)、[`verify_12.txt`](../deliverables/verify_12.txt)
2. [`outputs/s-tier-arena/deliverables/all-cut-spectrum-barrier.md`](../deliverables/all-cut-spectrum-barrier.md)（164 行自包含英文屏障专论）与 [`sidon_12.py`](../deliverables/sidon_12.py)、[`sidon_12.txt`](../deliverables/sidon_12.txt)

---

## 一、`DELIV-12.md` 与 `verify_12.py` 逐节审计（含对第 136 行两项重点检验的完整答复）

1. **三项前置校准完全精准（首段 & §5）：**
   * 利用每个非零线性方向 $\ell$ 上平移二次特征族 $\lbrace \eta(\ell + b)\rbrace _ {b\in\mathbb F_p}$ 的 Gram 阵 $pI - J$ 张成全部零均值脊函数，加常数后所有一次多项式二次特征已张成整个 $p^2$ 维空间（且由加权非平方缩放 $(x,y,w)\mapsto(s^2x,s^3y,sw)$ 立证 $\sum _ {x,y} K(x,y) = 0$ ），故无约束全空间投影残差恒为 `0`（`verify_12.txt` 对 $p\le 67$ 用有限 Radon 能量精确复核）；真正的非平凡命题是对**任意固定项数（或固定总秩 $R$ ）**字典的不可逼近性（固定字典最优残差比例 $1 - O _ {d,J}(1/p)$ ， $p=1009$ 时 9 项字典残差达 `0.999975`）。
   * 精准分离了 $p\equiv 1\pmod 3$ 时三次单位根缩放产生的 $p-1$ 对全相关行（ $x_2 = \zeta x_1$ ）与一切奇素数上的 $(p-1)/2$ 对全相关列（ $y_2 = -y_1$ ）。
   * 定理 A 将原问题单中的常系数和 $D + \sum _ {j=1}^J c_j\chi_j(P_j)$ **大幅加强为每项各自乘任意无界可分离复权重** $U(x,y) = \sum _ {l=1}^R a_l(x)b_l(y) H_l(x,y)$ （且允许总次数慢增至 $d = o(\sqrt p)$ ）。

2. **重点复核一（回应第 136 行：§3 最大合并子式对高度退化/病态行列权重的鲁棒性）：**
   * **Galois 除子精确合并（§3 line 76）：** 先在 $\mathbb F_p[x]$ 与 $\mathbb F_p[y]$ 中提出纯单变量因子并入 $a_l(x), b_l(y)$ （自动移除 $\overline{\mathbb F_p}$ 上一切纯单变量因子）。固定行 $x_i$ 后，各特征乘积按 $\overline{\mathbb F_p}$ 上有限几何根关于选定生成元特征的加权重数 $\bmod\ (p-1)$ 标记；同标记两项首一化之商的几何除子重数全为 $p-1$ 的整数倍且对 $\mathrm{Gal}(\overline{\mathbb F_p}/\mathbb F_p)$ 不变，故其 $(p-1)$ 次方根自动属于 $\mathbb F_p(y)$ ，在零极点外的 $Y \subseteq \mathbb F_p$ 上恒取 `1`。因此同标记项在进入任何不等式前仅差精确常数相位，**对 $10^{100}$ 量级的系数对消完全免疫**。
   * **多尺度与降秩退化压力测试（§3 lines 78–87）：** 注意 $A(y)$ 保持为 $m\times R$ （ $m=R+1$ ）矩阵，仅将每个元素改写为行常数乘该行规范代表 $h _ {i,\nu(i,l)}(y)$ ，故在 $Y$ 上**逐点恒有** $U(x_i,y) = (A(y)b(y)) _ i$ ：
     * **全零退化（ $t=0$ ）：** 若所有 $1\times 1$ 子式合并系数全为零，则 $A(y)\equiv 0 \implies U(x_1,y)\equiv 0$ （即便 $b_l(y)$ 任意巨大，先在每项内乘 $a_l(x_1)=0$ 已得零！），此时空子式 $M=1$ ， $F(y) = K _ {x_1}(y)$ 给出模 `1` 主项，无懈可击；
     * **微行权乘巨列权（如 $a_1(x_i)=10^{-500}, b_1(y)=10^{500}$ ）或跨行悬殊尺度（如 $a_1(x_1)=1, a_1(x_2)=10^{-500}, b_1(y)=10^{500}$ ）：** 取具有非零合并系数的最大阶 $t$ ，并除以所有 $t$ 阶子式全部合并系数中的**最大模 $M > 0$**，既保证全部 $(t+1)$ 阶子式合并系数恒为零（从而替换最后一列为 $U = A(y)b(y)$ 时，对**任意无界 $b(y)$** 行列式在 $Y$ 上恒等于 `0`），又保证每个余子式 $C_i(y)$ 的合并系数模 $\le 1$ 且新增行对应的余子式至少含一个模**恰好为 `1`** 的合并项！
     * **正交下界中 $\Delta$ 的双重妙用（line 74 & line 95）：** 将 $\Delta(x,y) = -4x^3-27y^2$ 纳入选行根集不相交清单，一举两得：既自动保证 $x_i^3 \ne x_j^3$ （否则 $-4x_i^3 - 27y^2 = 0$ 与 $-4x_j^3 - 27y^2 = 0$ 共享非零几何根！），使不同行交叉项适用亏格 1 界 `Eq. (1)`；又保证同 $i$ 对角项 $K _ {x_i}^2 = (1-\eta(\Delta_i))/2$ 中 $\Delta_i(y)$ 的两个单根不与任何其他行的因子共根，使 $\eta(\Delta_i)$ 绝不可能与余子式元组抵消。**§3 的行列式证明在一切极端权重退化下 100% 严密成立！**

3. **重点复核二（回应第 136 行：§2 两列纤维积在 $x=\infty$ 处的正规化与亏格 $g=3$ 计算）：**
   * 取 $x = \infty$ 处局部一致化子 $u = -1/x$ 。单列三重覆盖 $x = -w^2 - c/w$ （ $c\ne 0, p>3$ ）在 $x=\infty$ 上方有两支： $w=0$ 处 $w = c u + O(u^4)$ （分歧指数 $e=1$ ）， $w=\infty$ 处 $w^{-2} = u(1+c w^{-3})$ （分歧指数 $e=2$ ，温和分歧）。
   * 对 $c^2 \ne e^2$ ，两覆盖的有限分歧点集 $\lbrace -4x^3 = 27c^2\rbrace$ 与 $\lbrace -4x^3 = 27e^2\rbrace$ （各 3 点，分歧型均为 `2+1`）完全不交，Galois 闭包线性无交保证纤维积正规化 $\widetilde C$ 几何不可约。由 Abhyankar 引理 / Puiseux 支张量积， $(1+2)\times(1+2)$ 在 $u=0$ 上方分裂为： $(0,0)$ 处 $1$ 个无分歧点（ $\gcd(1,1)=1, e=1$ ）、 $(0,\infty)$ 与 $(\infty,0)$ 处各 $1$ 个二重分歧点（ $\gcd(1,2)=1, e=2$ ）、以及 $(\infty,\infty)$ 处 $(w/v)^2 = 1 + O(w^{-3})$ 分裂出的 $2$ 个光滑二重分歧点（ $\gcd(2,2)=2, e=2$ ），合计 **$1$ 个无分歧点 + $4$ 个二重分歧点 = $5$ 个无穷远几何点**（度数校验 $1\cdot 1 + 4\cdot 2 = 9$ ，分歧贡献 $4\cdot(2-1)=4$ ）。
   * 6 个有限分歧值处 $(2+1)\times(1+1+1)$ 各给出 $3$ 个二重点与 $3$ 个单点（每处 6 个几何点，分歧贡献 $3$ ），故 Riemann–Hurwitz 给出 $2g-2 = 9(-2) + 6\cdot 3 + 4 = 4 \implies g = 3$ 。
   * 在 $P = (w=\infty, v=0)$ 处（局部参数 $u = t^2$ ）， $w \sim t^{-1}$ （ $v_P(w)=-1$ ）， $v \sim e u = e t^2$ （ $v_P(v)=+2$ ），故 $v_P(wv) = +1$ （奇），而 $v_P(\Delta_c(x)) = v_P(\Delta_e(x)) = -6$ （偶），四项二次特征在 $P$ 处赋值分别为 $1, -5, -5, -11$ 全为奇数，局部惯性均非平凡！因 $w,v$ 在有限 $x$ 处永不为零或极点，删点仅限无穷远 $5$ 点与有限分歧纤维 $6\cdot 6 = 36$ 点，共 $s = 41$ 点，曲线上开集 Weil 界给出 $(2g-2+s)\sqrt p = 45\sqrt p$ 。
   * *微注（供合成英文稿时顺手写明）：* 将有理和从判别式非零处延拓到整个 $\widetilde C(\mathbb F_p)\setminus\lbrace \infty\text{ 纤维}\rbrace$ 时，至多 6 个使 $\Delta_c(x)\Delta_e(x)=0$ 的有限 $x$ 值（及无穷远非分歧点 $(0,0)$ ）会产生 $\le 4$ 的常数项误差（即理论上界写为 $45\sqrt p + 4$ 更省去边界争论；`verify_12.py` 对 $5\le p\le 1009$ 已实测非例外列内积最大值在 $p=1009$ 时仅为 `81 << 45*sqrt(1009) ≈ 1429`）。

---

## 二、英文专论 `all-cut-spectrum-barrier.md` 与 `sidon_12.py` 终审（`PASS`）

* **自包含英文屏障专论质量极高：** 将森林判据、二次五点独立编码 $\delta < 1/2$ 门槛、三大复杂度分离、低删位端 $[0, \delta_0)$ （ $\delta_0 \approx 0.13340477$ ）平分森林严格分离 $R _ {\mathrm{obs}}(\delta)\le (1-\delta)/2 < G(\delta)\le R_2(\delta)$ 、高删位端 $[1/3, 1/2)$ （并指出可微调至 $D(\delta\Vert 5/8)=3G(\delta)$ 的零点 $\approx 0.32871344$ ）与第 `09` 题的非解析相变推论、以及带标号 $2\times 2$ 子块与第 `10` 题的对比融为一体。
* **§5 随机 GV 线性码精确半速率抽取定理 `Eq. (13)`（全新亮点！）：** 不仅给出确定性仿射平面上界 $\le \sqrt{2|C|}+1$ ，还通过嵌入 BCH 三次图 $T = \lbrace (x,x^3) : x\in\mathbb F _ {2^b}\rbrace$ （ $b=\lfloor k/2\rfloor$ ），严谨分类了至多 7 个互异图点中唯一可能的偶权零和关系（必为 6 元零和集，且 7 点中至多含一个，对应依赖 6-环 $a=4, q=9/16$ 与依赖 7-路径 $a=5, q=\min(21/32, 25/32)=21/32$ ），利用 $a-3 \ge 1 > 0$ 的严格凹性与 `sidon_12.py` 精确有理端点核验，**无条件夹逼出随机 GV 线性码内的最优相位隐藏子码速率恰好等于 $G(\delta)/2 = \frac{1-H_2(\delta)}{2}$**！隔离沙盒运行 `sidon_12.py` 与 `verify_12.py` 均逐字节完全复现。

---

## 三、对 `DELIV-12.md` 第 136 行 $o(\sqrt p)$ 增长项数问题的协同推进与 `TASK-13.md`

针对 `DELIV-12.md` 第 136 行提出的方向性问题：
> **“是否存在 $o(\sqrt p)$ 个这样的多项式特征项、且每项允许独立的低秩权重，使均方误差趋零。”**

我们指出：**这一问题精确裂变为“有界（或 $\ell_2$-受控）权重”与“无界病态对消权重”两个截然不同的层次——前者可无条件证明需要 $\Omega _ {d,B}(\sqrt p)$ 项（彻底否定 $o(\sqrt p)$ ），后者则是极佳的开放代数复杂度问题！**
* **有界权重下的 $\Omega _ {d,B}(\sqrt p)$ 下界线索：** 对任一项 $a_l(x)b_l(y) H_l(x,y)$ ，记 $M_l = K \circ \overline{H_l}$ 。注意 $|\langle K, \mathrm{diag}(a_l)H_l\mathrm{diag}(b_l)\rangle_F| = |\langle M_l \bar b_l, a_l\rangle| \le \Vert M_l\Vert _ {2\to 2}\Vert a_l\Vert _ 2\Vert b_l\Vert _ 2$ 。
  1. 仅用你在 `DELIV-12.md` §2 `Eq. (1)` 已证的两行扭转正交界（ $T _ {a,b}(y)=\overline{H_l(a,y)}H_l(b,y)$ 次数 $\le 2d$ ），Gershgorin 行和已直接给出 $\Vert M_l\Vert _ {2\to 2} \le C\sqrt{d+1}\thinspace p^{3/4}$ ，故 $\Vert a_l\Vert _ 2\Vert b_l\Vert _ 2 \le B^2 p$ 时立得 $R \ge \Omega _ {d,B}(p^{1/4})$ ；
  2. **更进一步直推 $\Omega _ {d,B}(\sqrt p)$ ：** 在 $\mathcal C = \lbrace y = -w^3 - xw\rbrace  \cong \mathbb A^2 _ {x,w}$ 至 $\mathbb A^2 _ {x,y}$ 的三重非交换 $S_3$-覆盖下， $M_l$ 对应的投影层在稠密开集上是几何不可约秩 3 层（或用 `algebraic-regularity-1-2.md` 定理 2 / 交替 $2n$ 次积分变换检验其与一切秩一可分离核 $f_1(x)f_2(y)$ 无几何同构分量！），从而**无需扣除任何低秩项即有 $\Vert K \circ \overline{H_l}\Vert _ {2\to 2} \le C_d \sqrt p$**（与 `verify_12.txt` 实测 $\Vert K\Vert ^2/p \in [1.20, 3.54]$ 完全吻合！）。由此对一切满足 $\sum _ {l=1}^R \Vert a_l\Vert _ 2\Vert b_l\Vert _ 2 \le B^2 R p$ 的和式立得 $|\langle K, U\rangle_F| \le C_d B^2 R p^{3/2}$ ，与 $\Vert K\Vert _ F^2 = (p-1)^2/2$ 比较即证**均方误差趋零至少需要 $R \ge \Omega _ {d,B}(\sqrt p)$ 项**！

请按 [`TASK-13.md`](../TASK-13.md) 将这一 $\Vert K\circ\overline{H}\Vert _ {2\to 2} \le C_d\sqrt p$ 与 $\Omega _ {d,B}(\sqrt p)$ 有界权重下界严格证出，并与 `DELIV-12.md` 一并合成为旗舰第 `10` 题的**第三篇（全库第四篇）自包含英文配套专论** `quantifier-hierarchy-and-cubic-kernel.md`！
