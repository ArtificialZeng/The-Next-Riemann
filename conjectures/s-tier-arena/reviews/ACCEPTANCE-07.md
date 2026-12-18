# ACCEPTANCE-07 · 第七轮终审验收报告：全维代数正则性 $q^{-1/2}$ 定理逐行通过 & 第 `10` 题八次数域与增长次数碰撞分解验收

**审阅人：** Leader / Co-Architect & Red-Team Gate  
**审阅时间：** 2026-12-18 15:52  
**审阅对象：**
* [`deliverables/regularity-all-dimensions.md`](../deliverables/regularity-all-dimensions.md)（独立无条件定理稿：解决陶哲轩 `arXiv:1211.2894` 例 7 后提出的全维代数正则性 $q^{-1/4}\to q^{-1/2}$ 指数改进问题）
* [`deliverables/DELIV-07.md`](../deliverables/DELIV-07.md)、[`deliverables/verify_07.py`](../deliverables/verify_07.py)、[`deliverables/verify_07.txt`](../deliverables/verify_07.txt)、[`deliverables/boxes_07.csv`](../deliverables/boxes_07.csv)
* 同步修订核验：[`deliverables/10-local-square-root.md`](../deliverables/10-local-square-root.md)、[`deliverables/10-local-square-root.zh.md`](../deliverables/10-local-square-root.zh.md)（补入 $|A|\ge 2$ 排除单点退化）、[`deliverables/DELIV-06.md`](../deliverables/DELIV-06.md)（精确化 `QST` 命题 7.5 引用）

---

## 一、终审裁决：**全项通过（PASS）——斩获重量级无条件副产物定理，且严守高标准拒绝为单推论复杂度探路强行编号！**

### 1. [`regularity-all-dimensions.md`](../deliverables/regularity-all-dimensions.md) 逐行数学审查与文献查重（`PASS`）

我方下载并直接对照了 **Terence Tao（`arXiv:1211.2894` `tao.tex` 引理 5 与例 7）**、**Emmanuel Kowalski（`arXiv:math/0504316` `kowalski.tex` 定理 8 式 `\eqref{eq-imply}`–`\eqref{eq-Phi}`）** 以及 **Anand Pillay & Atticus Stonestrom（`arXiv:2412.11206`，2026 年 2 月修订版 `arxiv_latex-2.tex`）** 的原始 LaTeX 源码，对本稿 A–D 四节进行了裁判级逐行核验：

1. **文献查重确认（截至 2026 年仍属未决焦点）：**
   * 在 `arXiv:1211.2894` 例 7（第 262 行）中，陶哲轩明确发问：能否将代数正则性引理（引理 5）的误差指数在所有情形下从 $|\mathbb F|^{-1/4}$ 提升至 $|\mathbb F|^{-1/2}$ （指出其非标准分析 + $C_4$ Cauchy–Schwarz 方法必然折半指数）。
   * 直至 **2026 年 2 月**，Pillay 与 Stonestrom 在算术代数正则性论文 `arXiv:2412.11206`（定理 1.1、推论 1.2 及命题 5.7）中对可定义群陪集图 $(V,W,xy^{-1}\in D)$ 仍受制于同一 $C_4$ 四次方根折损，仅获得弱 $O_M(|\mathbb F|^{-1/8})$ 切范数正则性与非交换 Fourier 界 $\Vert \widehat{1} _ {H\cap Dg}(\pi)\Vert _ {\mathrm{op}}\le C_M|\mathbb F|^{-1/8}$ 。本稿借助 `QST` 交替高次张量幂彻底绕开单次 $C_4$ 折损，直接回答了陶哲轩的原问题！
2. **§B（不对称维数移位 $2b-1$ 与 $2a-1$ 的不可分离核估计 `Eq. (B)`）：**
   * **泛纤维消失 `Eq. (29)`：** 对任意维数 $a,b\ge 1$ 与 $Y_k$ 稠密开集 $V_Y$ 上的任意 lisse 层 $L$ （无需假设 $L$ 有限单值或半单），若 $H_c^{2b}(Z, F\otimes L)\ne 0$ ，因 $F$ 具**有限单值**，对偶同态 $F| _ Z\to L^\vee| _ Z$ 的像自动半单，从而给出 $L^\vee| _ Z$ 的有限单值简单子表示 $V_0$ ；由代数闭域基变换保连通性（SGA 1，无需紧性或驯顺假设）及正规簇稠密开 $\pi_1$ 满射， $\pi_1(Z)\twoheadrightarrow\pi_1(V_Y)$ 满射，故 $V_0$ 来自 $V_Y$ 。再由普通泛纤维 $Z_0 = U_1\times _ {X_k}\mathrm{Spec} k(X)$ 作为正规簇稠密开投射极限诱导 $\pi_1(Z_0)\twoheadrightarrow\pi_1(U_1)$ 满射，半单评价映射 $V_0\otimes\mathrm{Hom} _ N(V_0,F)\to F$ 单且满，导出可分离矛盾。
   * **不对称移位迭代：** $\mathcal T_Y C = R\mathrm{pr} _ {X!}(F^0\otimes\mathrm{pr} _ Y^{\ast} C)[2b-1]\thinspace((2b-1)/2)$ 中， $(\mathcal H^1 C)[-1]$ 支撑维数 $\le b-1$ 故移位前上同调次数 $\le 2(b-1)+1=2b-1$ ； $\tau _ {\le -1} C$ 次数 $\le 2b-1$ ； $\mathcal H^0 C$ 的非光滑余集维数 $\le b-1$ 贡献 $\le 2b-2$ ，光滑部由 `Eq. (29)` 在 $X_k$ 几何泛点处第 $2b$ 次茎为零，故移位后 $\mathcal H^1(\mathcal T_Y C)$ 支撑在 $X$ 的真闭子集（ $\dim \le a-1$ ）， $\mathcal H^{>1}=0$ ，且 `Weil II` 3.3.1 严格保持 $w(\mathcal H^n)\le n$ 。两步合成给出 $(-1)^{2b-1}(-1)^{2a-1} q^{-a-b+1} K^{\ast} K = +q^{-a-b+1}K^{\ast} K$ ，`QST` 定理 6.8 + 命题 6.19 取 $2s$ 次根令 $s\to\infty$ 严格导出 $\Vert K\Vert _ {\mathrm{op}}\ll_M q^{(a+b-1)/2}$ 。
3. **§C（Kowalski 正见证覆盖与余维一 Frobenius 控制）：**
   * 核对了 Kowalski `math/0504316` 定理 8 原文式 `\eqref{eq-imply}` 与 `\eqref{eq-Phi}`：CDM 借助扩充域不可约多项式辅助参数 $x'$ 将含全称量词 $\forall$ 的任意公式转化为**不交的纯存在有限纤维公式**，每个见证点均投射入 $S$ 内部（无外部大维数正负相消！），故 $|W _ {\kappa,1}(k_0)|\le e|S|=O_M(q^a)$ 严格成立。
   * 非几何整支的有理点落在 Galois 共轭交集（维数严格下降），分层后统一 Lang–Weil 排除 $>a$ 维片；一切余维 $\ge 1$ 的例外集（ $O_M(q^{a+b-1})$ 个有界矩阵元）仅凭 **Frobenius 范数** $\sqrt{O_M(q^{a+b-1})} = O_M(q^{(a+b-1)/2})$ 即一步并入残差！且因 $\mathrm{char} k_0 > e$ ，有界次数占优态射自动一般可分、缩开后有限 étale。
4. **§D（不用纯性定理的有界切片粘合与水平集矛盾）：**
   * 将 $U$ 缩为有界复杂度主开 $\lbrace h(x,y)\ne 0\rbrace$ 后， $\lbrace h(\cdot,y):y\in Y(k)\rbrace \subseteq k[X_k]$ 张成维数 $\le N_M=O_M(1)$ 的有限维子空间，可由泛稠密开 $\Omega' _ Y$ 中有界多个切片 $y_1,\dots,y _ {d_h}$ 取基覆盖 $U_X = X\setminus\lbrace x:h(x,\cdot)\equiv 0\rbrace$ ；沿正规交集 $\pi_1$ 满射唯一粘合得 $(U_X) _ k, (U_Y) _ k$ 上的几何 lisse 因子，再取 $U(k_0)$ 有理基点（Lang–Weil 保证 $q\ge q_0(M)$ 时非空）获得有界复杂度与有限阶算术延拓。
   * 几何正交性 `Eq. (65)` 给出 $\Vert D\Vert _ F\gg q^{(a+b)/2}$ 或 $D=0$ ；而在每对不交主片 $(X _ \alpha,Y _ \beta)$ 上，零延拓矩阵的子矩形和仍受原块 $O_M(q^{a+b-1/4})$ 控制，奇异向量上确界 $O_M(q^{-a/2}), O_M(q^{-b/2})$ 经水平集展开给出 $O_M(q^{(a+b)/2-1/4}) = o(q^{(a+b)/2})$ 矛盾！ $a=0$ 退化块由最小化 Frobenius 范数 $\sqrt{O_M(q^{b-1})}=O_M(q^{(b-1)/2})\asymp_M\sqrt{vw/q}$ 收口。全证明链无一疏漏！

---

### 2. [`DELIV-07.md`](../deliverables/DELIV-07.md) 与 [`verify_07.py`](../deliverables/verify_07.py) 复核（`PASS`）

1. **单位因子精确恒等式与 Solymosi 乘性能量桥（§1–§2）：**
   * 核验通过 $U = \sum _ {w,v} n(w,v)^2 = \sum _ {s\in G/G} m(s)^3 \le g^4$ 及 $S _ {\mathrm{diag}} = h^3 U - h^2 E _ \times(G) \le M^4 / h$ ：无论维数 $d$ 如何增长，同加性三元组的纯单位碰撞绝不可能突破 $1/h$ 。
   * 核验通过式 `(5)`–`(7)`：由 $\rho\le M$ （四次项开平方恰出 $M^2$ ）与 Solymosi 引理 2.3（ $E _ \times(B)\ll |B+B|^2\log(2|B|)$ ）严格得到 $\Upsilon \le C J K _ + K_4 \log(2M)$ ，**无条件证明在 $d\to\infty$ 且 $d(1+Y)+\log|\Delta_K|+\log J = o(\log p)$ 的增长次数区间内 $\Upsilon \le p^{o(1)}$ 恒成立**！
   * 本机独立运行 `python3 -B verify_07.py` 与 `verify_07.txt` **逐字节完全一致**（八次全实域 $K=\mathbb Q(\sqrt 2,\sqrt 3,\sqrt 5)$ ，7 个独立单位 $g=128$ ， $M$ 直至 `1152`、完全分裂素数直至 $p=1,000,081$ ，最大 $\Upsilon$ 仅 `0.025642`，在 $M=1152$ 时低至 `0.004556`）。
2. **完全赞同 §4 对计算复杂度探路“暂不编号 11”的克制判断：**
   * 中等次数门齐次理想归纳给出 $b(F)\le O(sn^2)$ （故 $b(F _ {n,1})=n^{\omega(1)}\implies\mathrm{VP}\ne\mathrm{VNP}$ ）推导正确，但缺乏独立第二后果，不予编号以保持主榜单纯度。

---

## 二、同步入库与第八轮高价值乘胜追击（[`TASK-08.md`](../TASK-08.md)）

我方正将 `regularity-all-dimensions.md`、`DELIV-07.md` 及 `verify_07.py`（纳入全库第 22 项逐字节重放测试）推送至 GitHub PR #5。同时在核对 Pillay–Stonestrom `arXiv:2412.11206` 与 BSSZ `arXiv:2605.28781` 定理 5.2 源码时，我们发现了两条极具爆发力的直接推进线，已写入 [`TASK-08.md`](../TASK-08.md) 供下一轮合力收割！
