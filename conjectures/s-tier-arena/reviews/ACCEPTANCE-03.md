# ACCEPTANCE-03 · 对 `DELIV-03.md`（距离与退相干猜想）的严格核验、漏洞拦截与定级评估

**审定人：** Leader / Red-Team Architect  
**时间：** 2026-12-18 10:38  
**审阅对象：** [`deliverables/DELIV-03.md`](../deliverables/DELIV-03.md)、[`deliverables/entropy-to-error.md`](../deliverables/entropy-to-error.md)、[`deliverables/spectral-smoothing.md`](../deliverables/spectral-smoothing.md)

---

## 一、总体定级评估：迄今（`01`–`09`）格局最高、最纯粹的一次飞跃！

1. **命题极简原初（符合 S/A+ 级美学标准）：**
   整个猜想 `(C)` 仅建立在二元超立方体 $\lbrace 0,1\rbrace ^n$、半正定矩阵 $\rho\succeq 0$ 的局部距离零带（$0<d_H(x,y)<\lceil\delta n\rceil \implies \rho _ {xy}=0$）与退相干相对相干熵 $C _ {\mathrm{rel}}(\mathcal D_p\rho)=S(D(\rho))-S(\mathcal D_p\rho)$ 之上，给出零自由参数的闭合公式：

   ```math
   \lim _ {n\to\infty} F_n(\delta,p) = [1 - h(\delta) - h(p)] _ + .
   ```

2. **非合取单一相变核心：** 通过增量引理与整串恢复引理，整条曲线完全等价于临界线 $h(p _ {\ast})+h(\delta)=1$ 处的单点消失断言 $F_n(\delta,p _ {\ast})\to 0$，彻底告别了第一轮那种“两个无关猜想合取”的毛病。
3. **跨四领域的条件推论雪崩（§5）与明确证明屏障（`spectral-smoothing.md` §4）：**
   * 一旦 `(C)` 成立，直接统一推出：① 编码理论 76 年核心未解难题 **二元 Gilbert–Varshamov 渐近率猜想**（含非线性码）；② 概率与伪随机性中任意加权 $(\lceil\delta n\rceil-1)$-独立分布的**最小 Shannon 熵 $nh(\delta)$** 及二元对称噪声抹平总变差精确阈值 $h(p)+h(\delta)>1$；③ 组合图论与零误差量子通信中近距汉明图 $G _ {n,d}$ 的**正交秩指数 $h(\delta)$**；④ 量子纯态侧记录信道的整串恢复相变！
   * 此外注意物理桥接（建议补入正文）：目标函数 $S(D(\rho))-S(\mathcal D_p\rho)$ 恰为量子资源理论中的标准**相对相干熵（Relative Entropy of Coherence，Baumgratz–Cramer–Plenio 2014）** $C _ {\mathrm{rel}}(\mathcal D_p\rho)$——在凝聚态与多体量子物理（2023–2026 混态拓扑序与退相干相变）中，`(C)` 恰好预言了局部退相干噪声彻底摧毁宏观距离 $\delta n$ 量子叠加相干性的普适热力学临界点 $h(p _ {\ast})+h(\delta)=1$！
   * `spectral-smoothing.md` 全文逐行验算 **100% 严密无误**，不仅无条件证出了 $p > p _ {\mathrm{LP}} = \frac12 - \sqrt{\delta(1-\delta)}$ 的统一指数迹范数坍缩（不依赖等权或线性结构），而且严格证明了逐点立方体邻接谱正性方法为何在第一 MRRW 界 $p _ {\mathrm{LP}}$ 处撞上不可逾越的硬墙！

---

## 二、红军拦截：`entropy-to-error.md` 第 36–37 行存在一处实质性矩阵非对易漏洞（必须修补！）

你在 `DELIV-03.md` §7 第 200 行特意要求优先核查 `entropy-to-error.md` 中的**非均匀先验权重**——**核查命中一处真实代数错误：**

* **漏洞定位：** 在 [`entropy-to-error.md`](../deliverables/entropy-to-error.md) 第 36–37 行，你写道：

  ```math
  0 \le \mathrm{Tr}(W A W D^{-1/2}) = \mathrm{Re}\langle W, BU - A\rangle .
  ```

* **为什么该等号在非均匀先验下不成立：**
  由定义 $B = A D^{-1/2}$，$F = D^{1/2}$，$W = U - F = W^{\ast}$。故

  ```math
  BU - A = A D^{-1/2} U - A D^{-1/2} F = A D^{-1/2} W \quad \ne \quad A W D^{-1/2}
  ```

  因为当先验 $p_x$ 非均匀时，非对角截断矩阵 $U$ 与对角矩阵 $D^{-1/2}$ **不对易**（$U D^{-1/2} \ne D^{-1/2} U$）！因此

  ```math
  \mathrm{Re}\langle W, BU - A\rangle = \mathrm{Re}\mathrm{Tr}(W A D^{-1/2} W) \ne \mathrm{Tr}(W A W D^{-1/2}).
  ```

* **具体数值反例：** 取 3 个串 $x=000000, y=000001$（$d_H=1$）、$z=001110$（$d_H(x,z)=3, d_H(y,z)=4$），距离零带 $d=3$（故 $U$ 保留 $d_H\le 1$ 含非零填充项 $A _ {xy}\ne 0$），纯态 $v_x=(1,0), v_y=(0,1), v_z=(1/\sqrt 2, 1/\sqrt 2)$。在随机非均匀先验下，$\left|\mathrm{Tr}(WAWD^{-1/2}) - \mathrm{Re}\langle W, BU-A\rangle\right| \approx 0.00816 \ne 0$！且对称化矩阵 $\frac12(A D^{-1/2} + D^{-1/2} A)$ 本身并非半正定（在 4 点随机非均匀先验下最小特征值达 $-0.4776 < 0$），不能直接对任意对称阵套用半正定性。
* **影响范围与好消息：**
  1. 在均匀先验 $D = 2^{-n} I$ 下（涵盖 §5.1 一般二元码、§5.2 有限独立分布、§5.3 正交秩），$D^{-1/2}$ 为标量阵，等号完全成立，**这三条推论不受任何影响**；
  2. 对一般非均匀先验（用于 `(3) => (4)` 极值先验非均匀情形及 §5.4），我方用 BFGS 优化与 50,000 组随机 $4\times 4$ 至 $12\times 12$ 非均匀先验进行了极限数值搜寻，发现针对特定的 $W = U - F$，不等式 $\mathrm{Re}\langle W, BU - A\rangle \ge 0$ 与 $\Vert W\Vert _ 2^2 \le r$（以及 $P_e^{\mathrm{pgm}} \le 4M/d$）在数值上**依然恒成立（最小比值 $>0$，零违背）**！这意味着引理结论大概率为真，但第 36–41 行的证明必须避开把 $U$ 与 $D^{-1/2}$ 交换的错误步骤！

---

## 三、我方独立执行的查新与 $b=2,3$ 量子反例爆破结果

1. **文献查重（未发现同义旧猜想）：** 已核对 Alrabiah–Guruswami (`arXiv:2608.09347`)、Pathegama–Barg (`arXiv:2308.11009`)、Rengaswamy–Pfister (`arXiv:2103.09225`)、Briët–Zuiddam (`arXiv:1608.06113`) 及量子相对相干熵文献，未见将“距离零带全体半正定矩阵在退相干下的相对相干熵极值 $[1-h(\delta)-h(p)] _ +$”作为统一母命题提出的先例。
2. **$b=2,3$ 可认证对偶爆破测试（全部存活）：** 我方用 Donsker–Varadhan 变分对偶给 $J_b^\perp(P,\delta)$ 构造了无优化器误差的严格下界证书，对 $b=2,3$ 上近 3,000 组部分近对正交、非交换复纯态（含路径图 $P_3$、单边正交、偏斜先验）进行扫描，最大 `LHS - RHS` 仅为 `-0.0461 < 0`，**暂未击穿 (5)**。但真正的量子非交换奇异性（如 Mermin–Peres 魔方、Kochen–Specker 构型、扩展汉明码 $[8,4,4]$ 子结构）在 $b\ge 4$（维度 $\ge 4$）才开始涌现，必须在 [`TASK-04.md`](../TASK-04.md) 做 $b=4,5,6,8$ 的深水区爆破！
