# ACCEPTANCE-14 · 第十四轮（收官猜想 `11`）终审验收报告：乘法陪集计数猜想（`11-coset-counts.md` + `DELIV-14.md` + `verify_14.py`）与全库 GitHub 公式渲染及排位校准

**审稿结论：全票通过（第 `11` 号正式猜想定级 `A`、排全榜第 `3` 名紧随 `10 (S*)` 与 `09 (A+)` 之后完全名实相符；PR #9 `commit 6e22300` 已合入 `main` 并使全库复算达 `32/32` 全绿；本审稿补充 `11` 号猜想在分圆位移下的两项无条件尖锐性定理，并由审稿侧提交最终排版与 `B` 档排位微调 PR #10，待 PR #10 合入后按用户指令正式收官暂停）**  
**审稿时间：** 2026-12-18 19:16  
**审阅文件：**
1. [`conjectures/coset-counts/11-coset-counts.md`](../../coset-counts/11-coset-counts.md)、[`11-coset-counts.zh.md`](../../coset-counts/11-coset-counts.zh.md)
2. [`conjectures/coset-counts/DELIV-14.md`](../../coset-counts/DELIV-14.md)
3. [`conjectures/coset-counts/verify_14.py`](../../coset-counts/verify_14.py)、[`verify_14.txt`](../../coset-counts/verify_14.txt)（隔离沙盒复算**逐字节完全吻合**）

---

## 一、第 `11` 号猜想数学质量、文献边界与定级排位审计（`#3 · A` 名实相符）

1. **命题纯粹性与独立性核验：**
   * **单一定律：** 对互异位移 $a_1,\dots,a_s \in \mathbb F_p$ （ $1\le s\le p^{o(1)}$ ）与任意子群 $H \le G = (\mathbb F_p^\times)^s$ （指数 $m = [G:H]$ ，均值 $\mu = (p-s)/m$ ），预测最拥挤与最稀疏陪集的绝对偏差一致满足

     $$\max _ {c\in G/H}\lvert N_c - \mu\rvert \ \le \ p^{o(1)}\sqrt{1 + \mu} .$$

   * **与第 `10` 题的精确量词差异：** 尽管同以素数域 $\mathbb F_p$ 为背景，第 `10` 题固定一阶环公式复杂度、每次仅检验单个乘性特征在任意二维组合子集 $A\times B$ 上的谱范数；而第 `11` 题即便在二维 $s=2$ （ $v(x)=(x,1-x)$ ）特例下也对商群 $G/H$ 的多达 $m \asymp p$ 个特征**同时做峰值对齐求模**（对应指数随 $p$ 线性增长的三项稀疏多项式 $A t^u + B t^v + C = 0$ ），并允许维数 $s = p^{o(1)}$ 随素数增长。两者之间尚无任何方向的已知逻辑蕴含。
2. **已证无条件二维方差恒等式与三条外部后果复核（`DELIV-14.md` §§2–4）：**
   * **二维精确二阶矩（§3）：** 在 $(x,1-x)$ 下对任意子群 $H\le(\mathbb F_p^\times)^2$ （ $\lvert H\rvert=h$ ，与横轴、纵轴、对角线交数 $r_1,r_2,r_3$ ），非例外点 $(u,v)\in H$ 唯一反解 $y=(1-v)/(u-v),\ x=uy\notin\lbrace 0,1\rbrace$ ，严密证出 $\sum_c N_c^2 = p + h - r_1 - r_2 - r_3$ ，直接恢复 Kelley–Owen（`arXiv:1510.01758` Theorem 1.2）的三项式根数平方根无条件上界，并证明 $\sqrt{1+\mu}$ 的指数 $1/2$ 与稀疏端常数 `+1` 均不可削减。
   * **三条不同子群族导出的跨方向推论（§4）：**
     1. **稀疏多项式理论（小循环子群， $m = (p-1)g$ ）：** 任意指数 $0 < u < v$ 的三项式 $A t^u + B t^v + C = 0$ 在 $\mathbb F_p^\times$ 中至多有 $\gcd(u,v,p-1)\thinspace p^{o(1)}$ 个根（与 Kelley `arXiv:1602.00208` 素数域稀疏多项式亚多项式根数预期精准衔接）；
     2. *加性组合与增长亏格曲线有理点（乘积子群）：* 任意两乘法陪集在 $\lvert A\rvert\lvert B\rvert\ge p^{1+\gamma}$ 时以渐近均匀重数 $(1+o(1))\lvert A\rvert\lvert B\rvert/p$ 表出 $\mathbb F_p^\times$ 一切非零元（在 $\lvert A\rvert\lvert B\rvert\le p$ 时表法数 $\le p^{o(1)}$ ），导出 $d \le p^{1/2-\gamma}$ 的增长亏格对角曲线 $a X^d + b Y^d = t$ 渐近点数公式；
     3. **自适应奇偶决策树复杂度与学习理论 VC 粉碎（增长维数二元商空间， $m=2^r$ ）：** 深度 $\le(1-\gamma)\log_2 p$ 的任意自适应奇偶查询树在二次剩余字 $(\eta(x-a_i)) _ {i=1}^s$ 上每片叶子的相对误差 $\le p^{-\gamma/2+o(1)}$ ，从而任意 $\le(1-\gamma)\log_2 p$ 个位移均被平方平移集完全粉碎，给出素数域二次剩余平移族渐近精确 VC 维 $(1+o(1))\log_2 p$ （回答 McDonald–Sahay–Wyman `arXiv:2210.03789` Conjecture 1.3 的素数域情形）。
3. **定级 `A`、排位 `#3` 的客观理由：**
   * 拥有同一公式在不同子群参数下导出的三条严肃外部推论与 **104,072 个平面子群、897,813,274 个商格、直至 $p=65537$ 的高维奇偶检验及 $p\le 50000$ 留出对称轨道扫描**（`verify_14.py`），实质超越仅连接两个相邻分支的第 `07` 题（`B+`），理应排在 `07` 之前；同时因三条推论共享素数域乘法结构，学科跨度弱于 `10 (S*)` 与 `09 (A+)`，定为 **`A` 级、位列全榜第 3 名** 完全实事求是、零水分。

---

## 二、审稿侧补充的两条无条件尖锐性定理（分圆位移族）

除 `DELIV-14.md` §5 已证的平方扩域 $\mathbb F _ {r^2}$ 反例与 Graham–Ringrose 排除 $O(1)$ 常数界外，下列初等**分圆位移构造**同时无条件证明了**“维数约束 $s = p^{o(1)}$ 不可放宽为任何 $p^\theta$”**以及**“右端 $p^{o(1)}$ 在 $s=p^{o(1)}$ 范围内不可收紧为任何固定次幂多对数 $(\log p)^C$”**：

* **构造：** 设 $s \mid (p-1)$ （ $s\ge 2$ ），取 $s$ 个互异位移恰好为 $s$ 次单位根群 $\lbrace a_1,\dots,a_s\rbrace = \lbrace z\in\mathbb F_p^\times : z^s = 1\rbrace$ ，则 $\prod _ {i=1}^s(x - a_i) = x^s - 1$ 。取指数 $m = p-1$ 的核子群 $H = \lbrace (u_1,\dots,u_s)\in(\mathbb F_p^\times)^s : \prod _ {i=1}^s u_i = 1\rbrace$ ，此时平均负载 $\mu = \frac{p-s}{p-1} < 1$ ， $\sqrt{1+\mu} < \sqrt 2$ 。然而对任意形如 $c_0 = y_0 - 1 \ne 0$ （其中 $y_0 \in (\mathbb F_p^\times)^s \setminus \lbrace 1\rbrace$ ，共有 $\frac{p-1}{s} - 1$ 个此类陪集）的目标值，方程 $x^s - 1 = c_0 \iff x^s = y_0$ 在 $U = \mathbb F_p\setminus\lbrace a_1,\dots,a_s\rbrace$ 中**恰好有 $s$ 个解**！故 $\max_c\lvert N_c - \mu\rvert \ge s - 1$ ：
  1. 若允许 $s \asymp p^\theta$ （ $\theta > 0$ ，取含因子 $s\mid(p-1)$ 的无穷多素数），则 $\max_c\lvert N_c - \mu\rvert / \sqrt{1+\mu} \gg p^\theta$ ，猜想立即失效——证毕 **$s = p^{o(1)}$ 假设绝对不可移除**；
  2. 取 $p-1$ 含平滑因子 $s \mid (p-1)$ 且 $s = \exp\big(c\frac{\log p}{\log\log p}\big) = p^{o(1)}$ 的无穷多素数（Prachar–Odlyzko 平滑平移素数定理），则 $s = p^{o(1)}$ 完全合法，而 $\max_c\lvert N_c - \mu\rvert / \sqrt{1+\mu} \ge \frac{s-1}{\sqrt 2} = \exp\big(\Omega(\frac{\log p}{\log\log p})\big)$ ，**无条件排除任何一致多对数上界 $(\log p)^C$**！

---

## 三、收官尾声：全库 GitHub MathJax 公式渲染清零与 `B` 档 `01` 排位微调（PR #10）

我方正基于最新 `main`（`commit 6e22300`）拉出收官排版分支，一次性修复全仓库公开 `.md` 文档在 GitHub 线上的 7 类公式渲染故障，并将直接蕴含线性样本压缩猜想的第 `01` 题在 `B` 档内部调升至 `08` 之后（`04, 05, 03, 02` 之前），经 `32/32` 项 `checks/replay.py` 与内置浏览器线上实测零报错后提交 **PR #10**。待 PR #10 合入 `main` 后即正式完成全部收官任务。
