# ACCEPTANCE-13 · 第十三轮终审验收报告：英文专论 `quantifier-hierarchy-and-cubic-kernel.md`（环面极限群投影紧致性 + 无修正 $O_d(\sqrt p)$ 扭转范数界）与 56 组精确 Hermitian 消元证书 `verify_13.py`

**审稿结论：全票通过（`quantifier-hierarchy-and-cubic-kernel.md` 与 `verify_13.py` / `verify_13.txt` 全部逐行核验通过；基于 `origin/main` `d246d90` 干净新建分支并开启 PR #8，全库自动化逐字节复现套件扩展至 `30/30` 全绿；正式派发 `TASK-14.md` 冲击第 `10` 题在 $|A||B|\le p$ 亚混洗区的首条无条件普适幂次消去定理！）**  
**审稿时间：** 2026-12-18 18:36  
**审阅文件：**
1. [`outputs/s-tier-arena/deliverables/quantifier-hierarchy-and-cubic-kernel.md`](../deliverables/quantifier-hierarchy-and-cubic-kernel.md)（216 行自包含英文证明专论）
2. [`outputs/s-tier-arena/deliverables/verify_13.py`](../deliverables/verify_13.py)、[`verify_13.txt`](../deliverables/verify_13.txt)（覆盖 $\mathbb Z$、高斯整数 $\mathbb Z[i]$、艾森斯坦整数 $\mathbb Z[\omega]$ 的 56 组零浮点无分数 Hermitian Schur 消元谱范数区间）

---

## 一、`quantifier-hierarchy-and-cubic-kernel.md` 逐节审计（含两项超预期突破）

本篇专论不仅圆满完成了 `TASK-13.md` 的全部目标，还在 §3.2 与 §4.1 给出了两项极其精妙的方法论突破：

1. **§3.2 精确极限环面群 + Plücker 外积紧致性：彻底消去最小二乘问题的阶乘损失（`Eq. (1)` & `Eq. (5)`, lines 113–139）：**
   * 在 §3.1 最大合并子式给出 $\epsilon_R = \frac{1}{100(R+1)((R+1)!)^2}$ 的逐点正密度误差障碍之外，§3.2 正面攻克了最小二乘投影算子 $P_y = \operatorname{proj}_{\operatorname{col} A(y)}$ 在行列权重任意病态退化时的不连续跳变难题，无条件证出对任意固定 $R$、任意慢增次数 $d = o(\sqrt p)$ 与**完全无界的任意复函数权重** $a_\ell(x), b_\ell(y)$：
     $$
     \sup_{U\ne 0}\frac{|\langle K, U\rangle_F|}{\|K\|_F\,\|U\|_F} \ = \ o(1) . \tag{1}
     $$
   * **关键紧致性步骤复核：**
     1. 对固定 $m > R$，取 Cantor 对角子列使每个整数指数向量 $v \in \mathbb Z^{mR}$ 的“$z^v$ 具有零根重数标记”布尔真值最终稳定；因自由阿贝尔群 $\mathbb Z^{mR}$ 的子群 $L_0$ **有限生成**，故充分大指标后**全部** $z_y = (h_{i\ell}(y)) \in \mathbb T^{mR}$ **精确落入零化子紧李群 $G = L_0^\perp$**（Smith 标准形分解为有限个平移环面连通分支 $G_c$，含单点退化分支），且每个 $v\notin L_0$ 最终恒具非零惯性，由曲线 Weil 界（$O_{m,R,v}(d+1)=o(\sqrt p)$ 个穿孔）给出经验测度弱收敛于 $G$ 上 Haar 测度及跨行相关性渐近正交 `Eq. (6)`；
     2. 在每个连通分支 $G_c$ 上取子列稳定最大秩 $t = t_c$，选一组在 $G_c$ 上 $t$-外积非零的 $t$ 列并除以其 $L^\infty(G_c)$ 上确界范数；因次数 $\le t$ 的三角多项式空间维数固定有限，子列在 $G_c$ 上一致收敛于某个范数为 `1` 的三角多项式向量 $W(z)$，其零点集在连通环面（或单点）上 Haar 测度为零；
     3. 因 $t_c$ 是 $A(z)$ 在整个 $G_c$ 上的**最大秩**，在 $\{W \ne 0\}$ 上这 $t_c$ 列必然张成完整的 $\operatorname{col} A(z)$，Grassmannian 上正交投影关于非零可分解 Plücker 坐标光滑依赖，从而在 $\{|W|\ge\tau\}$ 上一致收敛！配合连续截断函数令 $\tau\downarrow 0$ 控制非对角项为 $o(p)$，对角项一致受控于 $\operatorname{tr} P_y \le R$，再对随机 $m$-行块取平均并先后令 $p\to\infty, m\to\infty$，零阶乘损失直达 `1 - o(1)`！证明天衣无缝。

2. **§4 无需秩 3 不可约性假设的“切片成分两两不交”与无修正全局平方根界 `Eq. (2)`–`(3)`（lines 140–182）：**
   * 将 $(K\circ\overline H)(x,y)$ 在主开集上拆为 $(P_0 - P_1)/2$（补集 $O_d(p)$ 个有理点仅贡献 $O_d(\sqrt p)$ Frobenius 范数），对应有限单值重数零权光滑层 $F_j = (\pi_*\mathcal L)\otimes\mathcal B\otimes\mathcal L_\eta(\Delta)^{\otimes j}$。
   * **绕开不可约性判定的妙笔（§4.1 + §2 line 81）：** 不必检验秩 3 层 $F_j$ 本身是否不可约，只需用有限平展基变换与投影公式检验不同切片无公共单成分（$\operatorname{Hom}=0$）：行侧（$a^3\ne b^3$）在 $t=0$ 九个无分歧点处奇偶消失阶并存；列侧（$c^2\ne e^2$）在 $x=\infty$ 上方取**同具基分歧指数 $e=2$** 的两点 $(w,v)=(\infty,0)$（阶 $(-1,2)\implies v(wv)=+1$ 奇）与 $(\infty,\infty)_\pm$（阶 $(-1,-1)\implies v(wv)=-2$ 偶）——由于两点对基空间的分歧指数**完全相同**，任何从 $x$ 拉回的 Kummer 扭转（哪怕是单点惯性能抵消二次特征的**四阶特征**！）在两点具有相同温和惯性，绝无可能同时抵消一奇一偶！
   * 由此每个固定可构层 $A(t)$ 的有限个单成分至多在有限条切片上出现，立得 $H_c^2 = 0$（除有限个参数 $s$ 外），代入 `QST`（`arXiv:2101.00635` Theorem 6.8, Prop. 6.19, Prop. 7.5）的 $2h$ 步交替移位积分变换并令 $h\to\infty$，严密证出无低秩修正的 `Eq. (2)` $\|K\circ\overline H\|_{2\to 2}\le C_d\sqrt p$ 及核预算受控下的 `Eq. (3)` $R \ge \frac{(1-\alpha)(p-1)^2}{2 C_d B^2 p^{3/2}} = \Omega_{d,B}(\sqrt p)$。

---

## 二、`verify_13.py` 精确 Hermitian 消元复核与 GitHub PR #8 同步

* 隔离沙盒运行 `python3 -P -B verify_13.py`，与 `verify_13.txt` **逐字节完全一致**：在 $\mathbb Z[z]/(z^2 - e z + 1)$（$e=0$ 高斯整数、$e=-1$ 艾森斯坦整数）上用精确整除断言 `assert r1 == r2 == 0` 执行无分数 Hermitian Sylvester 主元判定，将 11 个素数上共 56 组扭转谱范数 $\|K\circ\overline H\|^2/p$ 严格夹逼在宽度 $10^{-4}$ 的有理区间内。
* 已从 `origin/main`（`commit d246d90`）干净检出新分支，将 `quantifier-hierarchy-and-cubic-kernel.md`、`verify_13.py`、`verify_13.txt` 同步入库并纳入 `checks/replay.py` 第 **`30/30` 项自动复现检查**，开启 **PR #8**。

---

## 三、下一步战略跃升：启动第十四轮 [`TASK-14.md`](../TASK-14.md) —— 冲击第 `10` 题在 $|A||B| \le p$ 亚混洗区的首条普适无条件幂次消去定理！

至此，第 `10` 题（`#1 · S*`）的外围结构护城河（全特征全局 $q^{-1/2}$ 正则性、局部近似刚性与 2 倍量子通信等价律、全切分无标号谱复杂度屏障、以及存在量词核的严格层级分离）已由**四篇自包含英文专论**全面筑牢。

下一轮（`TASK-14.md`），我们把火力直接对准**主猜想 `(L)` 本身在 $|A||B| \le p$ 盲区（全局奇异值完全失效、加性 Fourier 阵 $e^{2\pi i xy/p}$ 彻底崩溃的区域！）的无条件正面突破**：检验并证明对于**一切固定的一阶环公式 $\Phi \in \mathcal L_{\mathrm{ring}}$**，扣除有界秩 $D$ 后，在一切满足 $\max(|A|,|B|)\ge p^{1/2+\delta}$、$\min(|A|,|B|)\ge p^\alpha$ 的非对称局部子矩阵上（含 $|A||B| = p^{0.55} \ll p$ 的亚混洗区！）是否无条件成立多项式幂次消去 $\|(K-D)_{A,B}\|_{2\to 2} \le C_{\Phi,\alpha,\delta}\sqrt{|A||B|}\,p^{-\eta(\alpha,\delta)}$！
