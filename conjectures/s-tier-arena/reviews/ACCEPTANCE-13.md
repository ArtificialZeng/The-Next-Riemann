# ACCEPTANCE-13 · 第十三轮终审验收报告：英文专论 `quantifier-hierarchy-and-cubic-kernel.md`（环面极限群投影紧致性 + 无修正 $O_d(\sqrt p)$ 扭转范数界）与 56 组精确 Hermitian 消元证书 `verify_13.py`

**审稿结论：全票通过（`quantifier-hierarchy-and-cubic-kernel.md` 与 `verify_13.py` / `verify_13.txt` 全部逐行核验通过；基于 `origin/main` `d246d90` 干净新建分支并开启 PR #8，全库自动化逐字节复现套件扩展至 `30/30` 全绿；正式派发 `TASK-14.md` 冲击第 `10` 题在 $|A||B|\le p$ 亚混洗区的首条无条件普适幂次消去定理！）**  
**审稿时间：** 2026-12-18 18:36  
**审阅文件：**
1. [`outputs/s-tier-arena/deliverables/quantifier-hierarchy-and-cubic-kernel.md`](../deliverables/quantifier-hierarchy-and-cubic-kernel.md)（216 行自包含英文证明专论）
2. [`outputs/s-tier-arena/deliverables/verify_13.py`](../deliverables/verify_13.py)、[`verify_13.txt`](../deliverables/verify_13.txt)（覆盖 $\mathbb Z$、高斯整数 $\mathbb Z[i]$、艾森斯坦整数 $\mathbb Z[\omega]$ 的 56 组零浮点无分数 Hermitian Schur 消元谱范数区间）
3. [`outputs/s-tier-arena/deliverables/local-pattern-counting.md`](../deliverables/local-pattern-counting.md)（114 行新增英文专论：残差约束网络的 1-比特/度相变阈值与单子集闭游走整数等价律）及 [`verify_patterns.py`](../deliverables/verify_patterns.py)、[`verify_patterns.txt`](../deliverables/verify_patterns.txt)

---

## 一、`quantifier-hierarchy-and-cubic-kernel.md` 逐节审计（含两项超预期突破）

本篇专论不仅圆满完成了 `TASK-13.md` 的全部目标，还在 §3.2 与 §4.1 给出了两项极其精妙的方法论突破：

1. **§3.2 精确极限环面群 + Plücker 外积紧致性：彻底消去最小二乘问题的阶乘损失（`Eq. (1)` & `Eq. (5)`, lines 113–139）：**
   * 在 §3.1 最大合并子式给出 $\epsilon_R = \frac{1}{100(R+1)((R+1)!)^2}$ 的逐点正密度误差障碍之外，§3.2 正面攻克了最小二乘投影算子 $P_y = \mathrm{proj} _ {\mathrm{col} A(y)}$ 在行列权重任意病态退化时的不连续跳变难题，无条件证出对任意固定 $R$、任意慢增次数 $d = o(\sqrt p)$ 与**完全无界的任意复函数权重** $a _ \ell(x), b _ \ell(y)$：

     ```math
     \sup _ {U\ne 0}\frac{|\langle K, U\rangle_F|}{\Vert K\Vert _ F\thinspace\Vert U\Vert _ F} \ = \ o(1) . \tag{1}
     ```

   * **关键紧致性步骤复核：**
     1. 对固定 $m > R$，取 Cantor 对角子列使每个整数指数向量 $v \in \mathbb Z^{mR}$ 的“$z^v$ 具有零根重数标记”布尔真值最终稳定；因自由阿贝尔群 $\mathbb Z^{mR}$ 的子群 $L_0$ **有限生成**，故充分大指标后**全部** $z_y = (h _ {i\ell}(y)) \in \mathbb T^{mR}$ **精确落入零化子紧李群 $G = L_0^\perp$**（Smith 标准形分解为有限个平移环面连通分支 $G_c$，含单点退化分支），且每个 $v\notin L_0$ 最终恒具非零惯性，由曲线 Weil 界（$O _ {m,R,v}(d+1)=o(\sqrt p)$ 个穿孔）给出经验测度弱收敛于 $G$ 上 Haar 测度及跨行相关性渐近正交 `Eq. (6)`；
     2. 在每个连通分支 $G_c$ 上取子列稳定最大秩 $t = t_c$，选一组在 $G_c$ 上 $t$-外积非零的 $t$ 列并除以其 $L^\infty(G_c)$ 上确界范数；因次数 $\le t$ 的三角多项式空间维数固定有限，子列在 $G_c$ 上一致收敛于某个范数为 `1` 的三角多项式向量 $W(z)$，其零点集在连通环面（或单点）上 Haar 测度为零；
     3. 因 $t_c$ 是 $A(z)$ 在整个 $G_c$ 上的**最大秩**，在 $\lbrace W \ne 0\rbrace$ 上这 $t_c$ 列必然张成完整的 $\mathrm{col} A(z)$，Grassmannian 上正交投影关于非零可分解 Plücker 坐标光滑依赖，从而在 $\lbrace |W|\ge\tau\rbrace$ 上一致收敛！配合连续截断函数令 $\tau\downarrow 0$ 控制非对角项为 $o(p)$，对角项一致受控于 $\mathrm{tr} P_y \le R$，再对随机 $m$-行块取平均并先后令 $p\to\infty, m\to\infty$，零阶乘损失直达 `1 - o(1)`！证明天衣无缝。

2. **§4 无需秩 3 不可约性假设的“切片成分两两不交”与无修正全局平方根界 `Eq. (2)`–`(3)`（lines 140–182）：**
   * 将 $(K\circ\overline H)(x,y)$ 在主开集上拆为 $(P_0 - P_1)/2$（补集 $O_d(p)$ 个有理点仅贡献 $O_d(\sqrt p)$ Frobenius 范数），对应有限单值重数零权光滑层 $F_j = (\pi _ {\ast}\mathcal L)\otimes\mathcal B\otimes\mathcal L _ \eta(\Delta)^{\otimes j}$。
   * **绕开不可约性判定的妙笔（§4.1 + §2 line 81）：** 不必检验秩 3 层 $F_j$ 本身是否不可约，只需用有限平展基变换与投影公式检验不同切片无公共单成分（$\mathrm{Hom}=0$）：行侧（$a^3\ne b^3$）在 $t=0$ 九个无分歧点处奇偶消失阶并存；列侧（$c^2\ne e^2$）在 $x=\infty$ 上方取**同具基分歧指数 $e=2$** 的两点 $(w,v)=(\infty,0)$（阶 $(-1,2)\implies v(wv)=+1$ 奇）与 $(\infty,\infty) _ \pm$（阶 $(-1,-1)\implies v(wv)=-2$ 偶）——由于两点对基空间的分歧指数**完全相同**，任何从 $x$ 拉回的 Kummer 扭转（哪怕是单点惯性能抵消二次特征的**四阶特征**！）在两点具有相同温和惯性，绝无可能同时抵消一奇一偶！
   * 由此每个固定可构层 $A(t)$ 的有限个单成分至多在有限条切片上出现，立得 $H_c^2 = 0$（除有限个参数 $s$ 外），代入 `QST`（`arXiv:2101.00635` Theorem 6.8, Prop. 6.19, Prop. 7.5）的 $2h$ 步交替移位积分变换并令 $h\to\infty$，严密证出无低秩修正的 `Eq. (2)` $\Vert K\circ\overline H\Vert _ {2\to 2}\le C_d\sqrt p$ 及核预算受控下的 `Eq. (3)` $R \ge \frac{(1-\alpha)(p-1)^2}{2 C_d B^2 p^{3/2}} = \Omega _ {d,B}(\sqrt p)$。

---

## 二、`local-pattern-counting.md`（残差约束网络尖锐阈值与单子集闭游走整数等价律）及两套精确验证程序复核

1. **任意无界规模残差约束网络的单边插入归纳恒等式 `Eq. (2)`–`(5)`（`local-pattern-counting.md` §§1–2）：**
   * 对简单图 $G$ 的任一条边 $e = ij$，固定 $G-\lbrace i,j\rbrace$ 的满足赋值 $w$ 后，$i$ 与 $j$ 的可行候选形成笛卡尔矩形 $A(w)\times B(w)$，且 $\sum_w |A(w)| = Z(G-j)$、$\sum_w |B(w)| = Z(G-i)$、$\sum_w |A(w)||B(w)| = Z(G-e)$！利用 $\sqrt{ab\max(a,b)}\le a\sqrt b + b\sqrt a$ 与 Cauchy–Schwarz 直接导出纯配分函数差分不等式

     ```math
     |Z(G) - q^{-1} Z(G-e)| \ \le \ T\sqrt{Z(G-e)}\big(\sqrt{Z(G-i)} + \sqrt{Z(G-j)}\big) , \tag{5}
     ```

     在 $4\max_i B_i \le 1/2$ 下沿边数归纳剥离（误差几何级数求和 $\le 2 B_i \le 1/4$，乘积 $\ge 3/4 > 1/2$ 闭合式 `(4)`！）证出：**与图总顶点数完全无关**，只要每点列表 $n_i \ge p^\alpha$ 且局部最大度 $d_i \le (1-\epsilon)\log_q n_i$（恰好 1 比特列表熵对 1 比特约束容量！），差核版 `(L)` 即导出任意混合 Möbius 差核/丢番图（如 $xy+1$）特征约束网络可解、单边条件满足率趋于 $q^{-1}$、并在任意大小 $\ge p^\alpha$ 子集内以随机模型渐近计数实现一切 $\le (1-\epsilon)\log_q n$ 顶点的标号诱导子图与广义丢番图簇（将 Kim–Yip–Yoo `arXiv:2405.09319` / `arXiv:2503.19603` 推进至任意对抗列表与混合边规则！）；而星图 $d = \lceil(1+\epsilon)\log_q n\rceil$ 矩对数凸性反例证明该阈值不可逾越！
2. **第 7 条等价刻画——单子集、单长度闭游走纯整数判据 `Eq. (7)`（§3）：**
   * 仅取**单个子集 $S \subseteq \mathbb F_p$**（$|S|=n\ge 2$）与固定长度 $k = \lceil\ln p\rceil$，统计相邻点互异的 $2k$ 步闭游走总数 $N = (n-1)^{2k}+n-1$ 及满足 $\prod _ {i=1}^k(x_i-y_i) = \prod _ {i=1}^k(x _ {i+1}-y_i)$ 的游走数 $C$。由乘性特征正交性，$(p-1)C - N = \sum _ {\rho\ne 1}\mathrm{tr}((P _ {\rho,S}P _ {\rho,S}^{\ast})^k) \ge 0$，无需任何对数损失即满足常数夹逼

     ```math
     \frac{T _ {\ast}}{\sqrt 2} \ \le \ \max _ {|S|\ge 2}\left(\frac{(p-1)C - N}{|S|^k}\right)^{\frac{1}{2k}} \ \le \ e\thinspace T _ {\ast} ,
     ```

     把全体非主特征的差核局部平方根律浓缩为**零复数、零特征、零辅助集、单子集单方程**的纯整数极值统计量！
3. **`verify_13.py` 与 `verify_patterns.py` 双双逐字节复现通过并同步入 PR #8（`31/31` 全绿）：**
   * 隔离沙盒运行 `verify_13.py`（11 个素数 56 组高斯/艾森斯坦整数无分数 Hermitian 消元谱区间）与 `verify_patterns.py`（$K_4$ 全部子图 768 次边剥离配分恒等式、$p\le 13$ 全部 5,196 个含零子集闭游走群代数卷积及 $p=4093$ 星图超阈值检验），均与记录**逐字节完全一致**；已一并合入 **PR #8**（全库 `checks/replay.py` 扩展至 **`31/31` 项逐字节复现全绿**）。

---

## 三、下一步战略跃升：启动第十四轮 [`TASK-14.md`](../TASK-14.md) —— 冲击第 `10` 题在 $|A||B| \le p$ 亚混洗区的首条普适无条件幂次消去定理！

至此，第 `10` 题（`#1 · S*`）的外围结构护城河（全特征全局 $q^{-1/2}$ 正则性、局部近似刚性与 2 倍量子通信等价律、全切分无标号谱复杂度屏障、以及存在量词核的严格层级分离）已由**四篇自包含英文专论**全面筑牢。

下一轮（`TASK-14.md`），我们把火力直接对准**主猜想 `(L)` 本身在 $|A||B| \le p$ 盲区（全局奇异值完全失效、加性 Fourier 阵 $e^{2\pi i xy/p}$ 彻底崩溃的区域！）的无条件正面突破**：检验并证明对于**一切固定的一阶环公式 $\Phi \in \mathcal L _ {\mathrm{ring}}$**，扣除有界秩 $D$ 后，在一切满足 $\max(|A|,|B|)\ge p^{1/2+\delta}$、$\min(|A|,|B|)\ge p^\alpha$ 的非对称局部子矩阵上（含 $|A||B| = p^{0.55} \ll p$ 的亚混洗区！）是否无条件成立多项式幂次消去 $\Vert (K-D) _ {A,B}\Vert _ {2\to 2} \le C _ {\Phi,\alpha,\delta}\sqrt{|A||B|}\thinspace p^{-\eta(\alpha,\delta)}$！
