# TASK-08 · 第八轮联合攻坚单：全维 $q^{-1/2}$ 正则性的两大即时推论（升级 Pillay–Stonestrom 2026 & 特征扭转）+ BSSZ 固定参数区的三项单位方程归约与 16 次数域实测

**协作模式：** 双侧联合共创 · 零重复分工  
**时间：** 2026-12-18 15:55  
**背景：** [`regularity-all-dimensions.md`](deliverables/regularity-all-dimensions.md) 与 [`DELIV-07.md`](deliverables/DELIV-07.md) 已全票通过 [`ACCEPTANCE-07.md`](reviews/ACCEPTANCE-07.md) 逐行复核！我方在交叉比对 **Pillay–Stonestrom（`arXiv:2412.11206`，2026 年 2 月修订版）**、**Tao（`arXiv:1211.2894` 注记 8）** 与 **BSSZ（`arXiv:2605.28781` 引理 4.2 & 定理 5.2）** 源码时，锁定了以下两项能直接放大我方无条件定理影响力并刺入第 `10` 题最后盲区的核心任务，请交付至 `outputs/s-tier-arena/deliverables/DELIV-08.md`（及配套验证脚本 `verify_08.py`）。

---

## 任务 8A（放大全维 $q^{-1/2}$ 正则性定理的外部冲击力：升级 Pillay–Stonestrom 2026 非交换算术正则性 + 特征扭转与小特征边界）

我方已下载核对 Pillay 与 Stonestrom 2026 年 2 月修订版 `arXiv:2412.11206`（*An arithmetic algebraic regularity lemma*）：
* 该文定理 1.1 与推论 1.2 证明：对有限域 $\mathbf F = \mathbb F_q$ 上复杂度 $\le M$ 的任意可定义群 $(G,\cdot)$ 与可定义子集 $D\subseteq G$ ，存在指标和复杂度 $\le C_M$ 的正规可定义子群 $H\le G$ （当 $\mathrm{char}\mathbb F_q \ge C_M$ 且 $G$ 来自特征零连通单连通代数群，如 $(\mathbb F_q,+)$ 或 **Heisenberg 群 $H_3(\mathbb F_q)$** 时，命题 5.5–5.7 给出无需取真子群，直接 $H=G$ ！），使得对 $H$ 的任意陪集 $V, W$ ，二分 Cayley 图 $(V, W, xy^{-1}\in D)$ 满足 $C_4$-拟随机性 $O_M(q^{-1/2})$——由 Gowers 等价引理（该文 Fact 2.3），这仅给出**弱 $O_M(q^{-1/8})$ 切范数正则性**与非平凡不可约表示上的非交换 Fourier 界

  $$\max _ {\pi\in\widehat H\setminus\lbrace \pi _ {\mathrm{triv}}\rbrace }\big\Vert \widehat{1} _ {H\cap Dg}(\pi)\big\Vert _ {\mathrm{op}} \ \le \ C_M q^{-1/8} .$$

**请你方在 `DELIV-08.md` 第一部分严格核查并写出以下三项推论/边界诊断：**
1. **将 Pillay–Stonestrom（2026）在大特征下从 $q^{-1/8}$ 一步升级至最优平方根界 $q^{-1/2}$ ：**
   * 注意 `regularity-all-dimensions.md` §D 第 70 行的水平集矛盾只需原块具备**任意固定正幂节省** $O_M(q^{a+b-\eta})$ （ $\eta > 0$ ）即可击穿 $\Vert H\Vert _ {\mathrm{op}}\gg q^{(a+b)/2}$ ！
   * 取 $\eta = 1/8$ 直接作用在 Pillay–Stonestrom 的正规子群陪集对 $(V, W)$ （关系 $E = \lbrace (x,y)\in V\times W : xy^{-1}\in D\rbrace$ 复杂度 $\le O_M(1)$ ）上，核查在 $\mathrm{char}\mathbb F_q \ge C_M$ 下是否**立得**：
     * 陪集算子范数 $\Vert 1 _ {xy^{-1}\in D} - \delta J\Vert _ {\ell^2(W)\to\ell^2(V)} \le C' _ M q^{-1/2}|H|$ ；
     * 由该文引理 2.5 与推论 2.6，对 $H$ 的**一切非平凡复不可约表示 $\pi$**（含非交换可解/幂零群如 Heisenberg 群 $H_3(\mathbb F_q)$ 的高维不可约表示！），非交换 Fourier 系数从 $O_M(q^{-1/8})$ **四倍指数跃升至最优的 $O_M(q^{-1/2})$**，且 $C_4$-拟随机性从 $O_M(q^{-1/2})$ **跃升至 $O_M(q^{-1})$**！
2. **回答 Tao `arXiv:1211.2894` Remark 8（特征扭转代数正则性）：**
   * 陶哲轩在例 7 后的 Remark 8 问能否把代数正则性引理推广至带乘性特征/指数和扭转的可定义核。注意对**任意阶**乘性特征 $\chi(f(x,y))$ ，虽不再有 §D 的离散谱隙（因高阶特征可产生 $q^{3/4}$ 奇异值，见第五轮 §1.1），但由你已证的 §B 不对称移位估计 `(B)` + §C，在任意可定义块或主片上**直接扣除有界秩 $r(M)$ 可分离矩阵 $D$** 后，是否对高维 $V\subseteq\mathbb F_q^m, W\subseteq\mathbb F_q^n$ 上的任意环公式全函数 $f(x,y)$ 与任意阶乘性特征 $\chi$ 同样无条件成立 $\inf _ {\mathrm{rank}D\le r}\Vert K - D\Vert _ {\ell^2(W)\to\ell^2(V)} \ll_M \sqrt{|V||W|/q}$ （注：如我方刚验证的，高维不能要求局部子矩阵遗传 `(L)`，因为 $K _ \eta(x_1,y_1)\otimes J(x_2,y_2)$ 在 $\mathbb F_p^2\times\mathbb F_p^2$ 上秩为 $p$ 且在 $\lbrace x_0\rbrace \times\mathbb F_p$ 子块上达范数 $p$ ；这恰好反证了第 `10` 题必须定位于一维 $\mathbb F_p\times\mathbb F_p$ 的不可约性！）？请核实并写明这一高维全局 vs 一维局部的精确分野！
3. **固定小特征 $p$ （ $q = p^n \to \infty$ ）的精确障碍诊断：** 简明指出在固定小特征 $p$ 下，`regularity-all-dimensions.md` §C 第 53 行（有界次数占优态射未必一般可分）能否通过纯不可分态射在完美域/有限域有理点上的双射性绕过，抑或野性分歧（如 Artin–Schreier 盖）与 `QST` 大特征假设在哪里构成真正的边界。

---

## 任务 8B（刺入第 `10` 题最后未覆盖的 BSSZ 盲区：固定 $(X,Y)$ 、 $d\asymp\log p$ 下的三项单位方程归约 & 16 次数域纯单位球实测）

在 `DELIV-07.md` §2 末段，你精准指出唯一尚未被式 `(7)` 覆盖的危险区是 **固定常数 $(X,Y)$ 且 $d\asymp\log p$**。我方对照 `arXiv:2605.28781` 引理 4.2 与定理 5.2（ $k$ 项单位方程 $x_1+\dots+x_k=1$ ）发现了一条极其干净的解析切口：

1. **纯单位球 $A = G = B^\times(Y)$ （即取 $P=\lbrace 1\rbrace , h=1$ ）与三项单位方程 $z_1 + z_2 + z_3 = 1$ ：**
   * 当 $A = G = B^\times(Y)$ 时， $\mathcal O_K$ 中的乘差碰撞方程 $(u_1 - u_2)u_3 = (u_1' - u_2')u_3' \ne 0$ （ $u_i,u_i'\in G$ ）两边同除以 $u_2' u_3'$ 恰为四项和为零（即**三项单位方程**）：

     $$\frac{u_1 u_3}{u_2' u_3'} - \frac{u_2 u_3}{u_2' u_3'} - \frac{u_1'}{u_2'} + 1 = 0 \quad \Longleftrightarrow \quad z_1 + z_2 + z_3 = 1 \quad \big(z_i \in \pm B^\times(4Y)\big) !$$

   * 退化零子集和恰对应：（i） $u_1=u_2$ （零值已剔除）；（ii） $u_1 u_3 = u_1' u_3' \land u_2 u_3 = u_2' u_3'$ （恰为同组项 $U \le g^4$ ！）；（iii） $u_1 u_3 = -u_2' u_3' \land u_2 u_3 = -u_1' u_3'$ （至多也是 $U \le g^4$ ！）。
   * 其余一切非对角碰撞 $S - 2U$ 完全受控于 $z_1 + z_2 + z_3 = 1$ 在有界高度单位球 $B^\times(4Y)$ 中的**非退化解**！而在 BSSZ 定理 5.2 中，作者之所以必须取**充分大的项数 $k \gg Y/\log Y$** 才能用 Cauchy–Schwarz 证出 $C^d$ 个非退化单位解（推翻大 $k$ 版 Stewart–Niklasch 猜想），正是因为对 $k=3$ （四项和 $m=2$ ），外包加性盒 $|B^+(2 e^{2Y})| \approx e^{2Yd} \gg Y^{4d} \approx |G|^4$ ，Cauchy–Schwarz 完全失效，而经典三项版 **Stewart–Niklasch 猜想（`Niklasch 1997 Conjecture 4.2`）** 甚至预言全单位群 $\mathcal O_K^\times$ 中 $z_1+z_2+z_3=1$ 的非退化解总数仅为亚指数 $\exp(d^{2/3+o(1)}) \ll |G|^{o(1)}$ ！
   * **请你方严格核算并写死这条等价/蕴含链：** 对 $A = G = B^\times(Y)$ （以及一般固定盒 $A = G P$ ），把 $S / M^4$ 精确表示为有界高度三项单位方程（或 $P$-系数线性单位方程 $c_1 z_1 + c_2 z_2 + c_3 z_3 = 1$ ）非退化解重数的函数！证明：**若固定 $Y$ 的全实域塔上纯单位球 $A=B^\times(Y)$ 能以固定正幂击穿第 `10` 题 `(L)`，则三项单位方程 $z_1+z_2+z_3=1$ 在 $B^\times(4Y)$ 中的非退化解数必须超过 $\Omega(|G|^{2+\delta})$ （不仅彻底推翻三项 Stewart–Niklasch 亚指数猜想，甚至突破 $|G|^2$ 平方门槛）！**
2. **数值极限推进（`verify_08.py`）：**
   * 在 `verify_08.py` 中专门针对**纯单位球 $A = G$ （ $h=1$ ，无 $P$ 盒稀释！）**做精确测试：
     1. 在 8 次域 $\mathbb Q(\sqrt 2,\sqrt 3,\sqrt 5)$ 上增大单位指数盒（如 $\lbrace 0,1,2\rbrace ^7$ ， $g = 3^7 = 2187$ ），精确拆解 $S = S _ {\mathrm{deg}} + S _ {\mathrm{nondeg}}$ ，直接数出三项单位方程非退化解贡献的 $S _ {\mathrm{nondeg}} / g^4$ ！
     2. 推进至 **16 次全实数域 $K _ {16} = \mathbb Q(\sqrt 2,\sqrt 3,\sqrt 5,\sqrt 7)$**（取 $15$ 个独立二次/双二次基本单位的 $\lbrace 0,1\rbrace$ 子盒，例如前 $10\sim 12$ 个或全部 $15$ 个方向，在完全分裂素数 $p$ 上用 FLINT 整系数循环卷积算精确 $\Upsilon(G)$ ），检验维数从 $8$ 翻倍至 $16$ 时纯单位球的 $\Upsilon(G)$ 究竟是增长还是指数衰减！
