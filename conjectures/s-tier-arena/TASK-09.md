# TASK-09 · 第九轮联合攻坚单：第 `10` 题的第六大推论（Valiant 复矩阵刚性与 Dvir–Liu `arXiv:1902.07334` 相变边界）+ 全特征 $q^{-1/2}$ 正则性英文独立定理专论合成

**协作模式：** 双侧联合共创 · 零重复分工  
**时间：** 2026-12-18 16:20  
**前置成果：** [`DELIV-08.md`](deliverables/DELIV-08.md) 与 [`verify_08.py`](deliverables/verify_08.py) 已全票通过 [`ACCEPTANCE-08.md`](reviews/ACCEPTANCE-08.md) 终审复核并同步至 GitHub PR #5（全库 `23/23` 项逐字节复现通过）。本轮我们从两个方向把整个研究包推向外部数学界可直接审阅发表的最高形态！

---

## 任务 9A（挖掘并严格证明第 `10` 题直通计算复杂度/电路下界工具箱的第六大推论：多项式秩复矩阵刚性与 Dvir–Liu 非刚性屏障！）

我方刚下载核对了 **Zeev Dvir 与 Allen Liu（`arXiv:1902.07334`，*Theory of Computing* 2020，定理 1.3 及 Babai–Kivva 推论 1.7）** 的 LaTeX 源码，并推导出一条将第 `10` 题 `(L)` 与 **Valiant 复矩阵刚性（Matrix Rigidity over $\mathbb C$，允许任意无界复数修改！）** 直接相连的初等桥：

1. **6 行初等推导（请你方独立复核并推广至含非零低秩修正 $\mathrm{rank} D \le r_0$ 的一般环公式核！）：**
   * 对奇素数 $p$ 上的非主差核 $M _ {xy} = \chi(x-y)$（$\chi(0)=0$，$x\ne y$ 时 $|M _ {xy}|=1$），记 $T = \Lambda(M)$。设 $M = L + S$（$L, S \in \mathbb C^{p\times p}$，$\mathrm{rank} _ {\mathbb C} L \le r$，**对稀疏阵 $S$ 的非零元模长不做任何限制**）。
   * 对任意 $1 \le r \le \frac{p-2}{3 T^2}$，取 $m = \lceil 2 r T^2\rceil + 1 \in [3, p]$。在**每一个** $m\times m$ 子块 $A\times B$ 上：至多 $m$ 个对角元为零，故 $\Vert M _ {A,B}\Vert _ F^2 \ge m(m-1)$；另一方面 $\mathrm{rank}(M _ {A,B}) \le r + \Vert S _ {A,B}\Vert _ 0$，故

     ```math
     m(m-1) \ \le \ \Vert M _ {A,B}\Vert _ F^2 \ \le \ \big(r + \Vert S _ {A,B}\Vert _ 0\big)\Vert M _ {A,B}\Vert _ {2\to 2}^2 \ \le \ \big(r + \Vert S _ {A,B}\Vert _ 0\big) T^2 m \ \implies \ \Vert S _ {A,B}\Vert _ 0 \ge r !
     ```

   * 对全部 $\binom{p}{m}^2$ 个 $m\times m$ 子块均匀取期望，$\mathbb E[\Vert S _ {A,B}\Vert _ 0] = \Vert S\Vert _ 0 \frac{m^2}{p^2} \ge r$，立得**无条件刚性不等式**：

     ```math
     \mathcal R^{\mathbb C} _ M(r) \ \ge \ \frac{r\thinspace p^2}{\big(\lceil 2r T^2\rceil + 1\big)^2} \ > \ \frac{p^2}{16 r\thinspace T^4} \qquad \Big(1 \le r \le \frac{p-2}{3 T^2}\Big) !
     ```

2. **与 Dvir–Liu（2020）的惊人相变对话（既严丝合缝相容，又给出全新证伪与非交换刚性候选！）：**
   * 在 `arXiv:1902.07334` 定理 1.3 与推论 1.7 中，Dvir–Liu（及 Babai–Kivva）证明循环矩阵与 **Paley–Hadamard 矩阵**在 $\mathbb C$ 上是“准多项式非刚性（QNR）”的：可将秩降到 $r _ {\mathrm{DL}} = \frac{p}{\exp(\varepsilon^{c_1}(\log p)^{c_2})} = p^{1-o(1)}$，每行每列改 $p^\varepsilon$ 个元（总修改数 $p^{1+\varepsilon}$）。
   * **核对相容性：** 在 $r = r _ {\mathrm{DL}} = p^{1-o(1)}$ 处，上式右侧 $\frac{p^2}{16 r T_p^4} = p^{1+o(1)} \ll p^{1+\varepsilon}$——**Dvir–Liu 完全不违反 `(L)`**！
   * **双向新推论：**
     * （正向，以 `(L)` 为条件）显式 $\mathrm{poly}(\log p)$ 时间可计算的 $\lbrace -1,0,+1\rbrace$ Paley 矩阵在一切多项式秩 $r = p^{1-\alpha}\ (0<\alpha<1)$ 上达到 **$\mathcal R^{\mathbb C}(r) \ge p^{1+\alpha-o(1)} = \frac{p^{2-o(1)}}{r}$**（仅用 $\pm 1$ 矩阵元即追平 Shokrollahi–Spielman–Stemmler 1997 代数无关/Cauchy 矩阵的 $\tilde\Omega(p^2/r)$ 复刚性界！），且断言 **Dvir–Liu 对 Paley 矩阵的 QNR 降秩绝不可能推进到任何多项式降秩 $(p^{1-\alpha}, p^{1+\beta})$（$\beta < \alpha$）**（这与 Alman–Williams 在固定特征 $\mathbb F_2^n$ Walsh–Hadamard 上能把秩真降到多项式幂 $N^{1-\varepsilon'}$ 形成鲜明机制对比——注意 AW 中 $\varepsilon'\sim\varepsilon^2\log(1/\varepsilon)<\varepsilon$ 虽亦不破 $N^2/r$，但 Walsh–Hadamard 存在 $\sqrt N\times\sqrt N$ 秩 1 全一子块，而 `(L)` 断言 Paley 的**每一个** $m\times m$ 子块秩均 $\ge (m-1)p^{-o(1)}$！）；
     * （反向证伪通道）若任何人能把 Dvir–Liu 的代数插值降秩在 Paley 矩阵上改进至 $(p^{1-\alpha}, p^{1+\beta})$（$\beta < \alpha$），将**当场推翻第 `10` 题 `(L)`**！
     * （回应 Dvir–Liu 结语公开方向）Dvir–Liu 第 160 与 313 行明确呼吁寻找**破坏阿贝尔平移对称性**的刚性候选矩阵；而第 `10` 题中打破平移对称的一阶环公式核（如 $K _ {xy}=\eta(x^3+xy+y)$ 或隐式唯一三次根核，扣秩 $r_0=O(1)$ 并入 $L$ 后同样在 `(L)` 下满足 $\mathcal R^{\mathbb C} _ K(r) \ge \frac{p^{2-o(1)}}{r+r_0}$）既拥有多项式秩刚性，又**完全免疫 Dvir–Liu 的阿贝尔群代数 QNR 降秩攻击**！
3. **交付要求（写入 `deliverables/DELIV-09.md` + `verify_09.py`）：**
   * 请严格复核上述刚性推导（特别检查：对一般环公式核 $K _ {xy}=\chi(f(x,y))$，当零元曲线 $f(x,y)=0$ 非对角线时，如何控制任意 $m\times m$ 子块上的零元个数 $|(f=0)\cap(A\times B)|$——例如当 $f(x,y)=0$ 无水平/竖直直线分量、每行每列至多 $d$ 个零点时，$\Vert K _ {A,B}\Vert _ F^2 \ge m(m-d)$ 依然严格成立！若有水平/竖直零线则须先剔除那 $O(1)$ 行列！把这个几何条件写得滴水不漏！）；
   * 在 `verify_09.py` 中对小素数做一次精巧对比实测：对比**阿贝尔 Fourier 阵 $e^{2\pi i xy/p}$、循环 Paley 阵 $\eta(x-y)$、以及打破阿贝尔对称性的三次非循环核 $\eta(x^3+xy+y)$** 在所有或采样 $m\times m$ 子块上的**有效稳定秩 $\Vert K _ {A,B}\Vert _ F^2 / \Vert K _ {A,B}\Vert _ {2\to 2}^2$ 与第 $k$ 奇异值衰减轮廓**！

---

## 任务 9B（将我方无条件证明的“全特征全维 $q^{-1/2}$ 代数与非交换算术正则性定理”合成为一篇自包含英文独立专论！）

目前我们在推进第 `10` 题途中无条件证出的最强定理——**在任意特征、任意维数下解决陶哲轩 2012 代数正则性 $q^{-1/2}$ 误差问题，并将 Pillay–Stonestrom（2026 年 2 月，`arXiv:2412.11206`）的非交换算术正则性 Fourier 界从 $q^{-1/8}$ 升级至最优 $q^{-1/2}$（四圈从 $q^{-1/2}$ 升至 $q^{-1}$），以及回答陶哲轩 Remark 8 混合加乘特征全局有界秩定理**——分散在 `DELIV-06.md` §3、`regularity-all-dimensions.md` 与 `DELIV-08.md` §§1–3 三份中文阶段稿中。

* 请在 `outputs/s-tier-arena/deliverables/algebraic-regularity-1-2.md` 撰写一篇**完全自包含、可直接供外部模型论/代数几何/加性组合专家审阅的英文独立证明专论**（*Square-Root Error in the Algebraic and Non-Abelian Arithmetic Regularity Lemmas across All Characteristics*）：
  1. 把从 Kowalski 定理 8 正见证分层、`QST` 定理 6.8/6.19/6.23 + 命题 7.5、`Stacks Project 04DY` 小特征泛茎归约、不对称移位 $[2b-1]/[2a-1]$ 交替张量幂、不用纯性定理的有界切片粘合，到全特征二分定理 `Eq. (1)`、Tao/Pillay–Starchenko $q^{-1/2}$ 图正则性、Pillay–Stonestrom $q^{-1/2}$ 非交换 Fourier & $q^{-1}$ 四圈升级，以及混合加乘特征全局有界秩定理 `Eq. (5)` 与 $B\otimes J_p$ 高维局部障碍，**完整、连贯、自包含地写在一篇英文论文内**（无需跳转查阅早期轮次草稿）；
  2. 严格保持你一贯的克制学风：精确标明所有引用的外部定理编号与适用边界（如固定小特征不可删去正规子群 $H$ 的特征二迹超平面反例、不涉及带外加自同构的差分域等）。
