# TASK-10 · 第十轮联合攻坚单：证明第 `10` 题一般公式核严格超越阿贝尔差核拉回（非拉回刚性判据）& 封死 BSSZ §7.3 函数域 Riemann–Roch 和积构造向素数域的投射

**协作模式：** 双侧联合共创 · 零重复分工  
**时间：** 2026-12-18 16:35  
**背景：** [`algebraic-regularity-1-2.md`](deliverables/algebraic-regularity-1-2.md) 与 [`DELIV-09.md`](deliverables/DELIV-09.md) 已通过 [`ACCEPTANCE-09.md`](reviews/ACCEPTANCE-09.md) 全文复核并同步推送至 GitHub PR #5（全库 `24/24` 项逐字节复现通过）。本轮聚焦两个关乎第 `10` 题架构完整性的决定性理论问题，交付至 `outputs/s-tier-arena/deliverables/DELIV-10.md`（及配套验证脚本 `verify_10.py`）。

---

## 任务 10A（建立第 `10` 题内部的严格结构层级：哪些一阶环公式核绝不能化归为阿贝尔差核拉回？）

在 `DELIV-09.md` §2 中，你揭示了 $\eta(x^3+xy+y) = \eta(-(x+1))\eta(-x^3/(x+1) - y)$ 其实是差核 Paley 阵的 3 对 1 行拉回；我方进一步注意到，连第六轮 §5 的非奇异椭圆曲线核 $\eta(y^2 - x^3 - ax - b) = \eta(\psi(y) - \phi(x))$ （ $\psi(y)=y^2,\ \phi(x)=x^3+ax+b$ ）也是差核的 $(2\text{ 对 }1)\times(3\text{ 对 }1)$ 行列双侧拉回（故同样满足 $\Lambda(K) \le \sqrt{6}\thinspace T_p$ 且 $R_K(r) \le 6 R_P(r)$ ，继承 Dvir–Liu 准多项式非刚性）！

这就提出了一个对第 `10` 题至关重要的**架构非退化问题**：如果大部分常见代数核都暗中化归为差核 $\chi(u-v)$ 的有界重数拉回，外界可能会问“全量词环公式版 `(L)` 是否只是差核特例 $T_p\le p^{o(1)}$ 的简单包装？”

**请你方在 `DELIV-10.md` 第一部分给出严格代数几何/单值群证明，彻底打消这一疑虑：**
1. **定义差核拉回闭包（Abelian Difference-Pullback Closure）：** 考虑一切形如

   $$M _ {xy} = \sum _ {j=1}^J \alpha_j(x)\beta_j(y)\thinspace\chi_j\big(\phi_j(x) - \psi_j(y)\big) + D _ {xy}$$

   的矩阵族（其中 $J, \mathrm{rank} _ {\mathbb C} D \le C$ 一致有界，或更一般地：单项 $\alpha(x)\beta(y)\chi(\phi(x)-\psi(y)) + D$ ，其中 $\phi,\psi:\mathbb F_p\to\mathbb F_p$ 为纤维大小 $\le C$ 的任意映射，甚至无需假设 $\phi,\psi$ 为有理函数！注意任意单项有界纤维拉回同样满足 $\Lambda \le C' T_p + O(1)$ 且继承 Dvir–Liu QNR！）。
2. **严格不可能性定理：** 证明像 **`verify_09.py` 中的混合三次核 $K _ {xy} = \eta(x^2 + xy + y^3 + 1)$**（或第六轮 §4 的**隐式唯一三次根核** $K _ {xy}=\eta(w)$ ， $w^3+xw+y=0$ ，或更显式的双二次/高亏格不可分离核，任选最干净的一类或给出一般几何判据！）：
   * **绝不可能**在大素数 $p$ 上表示为**单一项**有界纤维阿贝尔差核拉回 $\alpha(x)\beta(y)\chi(\phi(x)-\psi(y))$ 加有界秩矩阵 $D$ （提示：若能仅靠代数函数层面排除有理函数拉回 $f(x,y) = u(x)v(y)(\phi(x)-\psi(y))H(x,y)^2$ 固然漂亮，但若能直接对**任意集合映射** $\phi,\psi:\mathbb F_p\to\mathbb F_p$ 排除——例如比较两者零轨迹 $\lbrace K _ {xy}=0\rbrace$ ！！**快看零轨迹 `{K_{xy} = 0}`！！**
     * 在 $\alpha(x)\beta(y)\chi(\phi(x)-\psi(y))$ 中（去除了 $\alpha=0$ 或 $\beta=0$ 的有界行/列后），零元位置 $\lbrace  (x,y) : \chi(\phi(x)-\psi(y)) = 0 \rbrace$ 恰为 **$\phi(x) = \psi(y)$——即由光纤对 $\phi^{-1}(z)\times\psi^{-1}(z)$ 组成的若干不交小矩形并，只有 $O(p)$ 个零元且其零元示性矩阵 $1 _ {\phi(x)=\psi(y)}$ 在每个纤维块上秩为 $1$ （总支撑大小 $\le C^2 p$ ，且任意三条边 $(x_1,y_1),(x_1,y_2),(x_2,y_1)$ 在零集里必迫使第四角 $(x_2,y_2)$ 也在零集里——即零集是部分等价关系 / 矩形块并！）**！
     * 更犀利的是：即使允许加一个有界秩矩阵 $D$ ，在 $p\times p$ 全阵层面，单一项或**有界多项和** $\sum _ {j=1}^J \alpha_j(x)\beta_j(y)\chi_j(\phi_j(x)-\psi_j(y)) + D$ 的**非可分离几何单值 / 四点交叉相关 / 或有理函数层面的 Blaschke–Bol 三网曲率**能否直接证伪？！注意若 $\phi,\psi$ 为任意集合映射而非代数映射，单靠零集只能管单一项且 $D$ 在 $O(p)$ 位置可能被当作稀疏误差，而在**谱/四阶矩或代数拉回**层面哪个判据最彻底？请你严密裁决并证出最强版本！）。
   * 在 `verify_10.py` 中对选定的非拉回核做精确检验（例如核查其不存在小素数有界纤维差核分解，或对比其四行四列子阵秩结构）。

---

## 任务 10B（封死 `arXiv:2605.28781` 另一半版图：为何 BSSZ §7.3 的函数域 Drinfeld–Vlăduț 曲线和积强反例无法投射击穿素数域第 `10` 题？）

在 Bloom–Sawin–Schildkraut–Zhelezov（`arXiv:2605.28781`）中，除 §7.2 全实数域塔（指数仅 $2 - 10^{-4}$ 量级，已被我们在第 7–8 轮用 Solymosi、ESS 与 16 次域实测层层围堵）外，其 §7.3（定理 7.3–7.4）利用有限域代数曲线 $C/\mathbb F_q$ 上线丛截面 $A = P G \subseteq H^0(C, L_P\otimes L_G)$ 构造了和积指数低至 $\approx 1.9$ 的强得多反例（嵌入 $\mathbb F_q((t))$ ）。

* 请在 `DELIV-10.md` 第二部分简明严格地分析：若试图将 BSSZ §7.3 的曲线 Riemann–Roch 截面构造 $A = P G \subseteq H^0(C, L)$ 通过**模某个一阶有理点 / 高次素除子求值**投射到**素数域 $\mathbb F_p$**（注意不是扩域 $\mathbb F _ {q^n}$ ！第 `10` 题早已指出扩域因真子域在 $q^{1/4}$ 失效），为什么基域大小与亏格/有理点数的 Drinfeld–Vlăduț / Weil 约束从根本上阻止了该构造在保持单射入 $\mathbb F_p$ 的同时产生幂次反例？（若反而发现某种曲线求值子集能在 $\mathbb F_p$ 上给出大 $\Upsilon$ ，更要立即在 `verify_10.py` 中实测报警！）
