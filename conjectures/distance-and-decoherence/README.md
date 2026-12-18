# 第 09 题 · 距离与退相干猜想

[英文主命题](09-decoherence.md) · [非均匀整串恢复引理](entropy-to-error.md) · [无条件谱平滑界](spectral-smoothing.md) · [有限块贪心放大阻碍定理](finite-obstruction.md) · [量子记忆与四元纯码扩展 `(M)`](local-entropy-duality.md) · [Delsarte–Rényi 上界与各向异性反例](local-entropy-bounds.md) · [180 位区间认证日志](verify_04.txt) · [四轮对抗筛选档案](../s-tier-arena/reviews/ACCEPTANCE-04.md)

**环境已经能完美分清任意两个汉明距离不足 $d$ 的经典二元串；再让每一位独立向环境泄露一点相位信息，整个系统最多还能保住多少量子相干性（或可靠传递多少量子比特）？**

这是本仓库经过四轮红蓝对抗筛选后目前排名第一的候选命题（项目内部评级 **`A+`**，尚未授予 `S` 级）。它不含任何人为凑出的电路限制、维度截断或正则性假设，仅用二元立方体 $\lbrace 0,1\rbrace ^n$ 上的矩阵、汉明距离与 von Neumann 熵给出一条零自由参数的主公式。

## 精确猜想与两条有限长度等价信道形式

固定 $0 < \delta < 1/2,\ d = \lceil \delta n \rceil,\ 0 \le p \le 1/2$ ，对数与二元熵 $h$ 均以 $2$ 为底。令 $\mathscr R _ {n,d}$ 为以 $\lbrace 0,1\rbrace ^n$ 标号、迹为 $1$ 且满足近距零带条件（ $0 < d_H(x,y) < d \implies R _ {xy} = 0$ ）的复半正定矩阵全体。记 $D(R)$ 为保留计算基对角线， $(\mathcal D_p R) _ {xy} = (1-2p)^{d_H(x,y)} R _ {xy}$ 为独立单比特相位翻转退相干。主猜想断言计算基相对相干熵的最大每位密度满足：

$$
F_n(\delta,p) := \frac{1}{n}\max _ {R \in \mathscr R _ {n,d}} \big\lbrace  S(D(R)) - S(\mathcal D_p R) \big\rbrace
\ \longrightarrow\ \big[1 - h(\delta) - h(p)\big] _ + . \tag{C}
$$

取对角线全为 $1$ 、满足同一近距零带的半正定相关矩阵 $G \in \mathscr G _ {n,d}$ ，定义广义退相干（Schur 乘子）量子信道 $\Phi _ {G,p}(X) = G \circ \mathcal D_p(X)$ 。无需渐近极限，**在每个有限长度 $n$ 上已无条件成立两条精确恒等式**（证明见 [`DELIV-04.md` §1](../s-tier-arena/deliverables/DELIV-04.md)）：

1. **最大无辅助量子容量：** $\displaystyle \max _ {G \in \mathscr G _ {n,d}} Q(\Phi _ {G,p}) = n F_n(\delta,p)$ 。
2. **任意辅助系统下的钻石范数区分度：** $\displaystyle \max _ {G \in \mathscr G _ {n,d}} \Vert \Phi _ {G,p} - D\Vert _ \diamond = \max _ {R \in \mathscr R _ {n,d}} \Vert \mathcal D_p R - D(R)\Vert _ 1$ （无需辅助系统即达上确界）。

记临界噪声 $p _ {\ast}(\delta) \in (0,1/2)$ 满足 $h(p _ {\ast}) + h(\delta) = 1$ 。结合单比特熵增上界与[非均匀整串恢复引理](entropy-to-error.md)，主猜想 `(C)` 严格等价于： $p = p _ {\ast}$ 处最大量子容量为 $o(n)$ ，亦严格等价于任意固定 $p > p _ {\ast}$ 处最大钻石范数距离趋于 $0$ （阈值下侧 $h(p)+h(\delta)<1$ 处钻石范数趋于 $2$ 已无条件得证；上侧 $p > \frac12 - \sqrt{\delta(1-\delta)}$ 处的指数衰减已由[谱方法](spectral-smoothing.md)无条件得证，中间区间 $(p _ {\ast}, \frac12-\sqrt{\delta(1-\delta)}]$ 仍开放）。

## 四项跨领域推论与适用边界

| 领域 | 主猜想 `(C)` 蕴含的定量结论 | 已知边界与注意事项 |
|---|---|---|
| **经典编码理论** | 取 $p=0$ 与码上均匀叠加态，直接推出一切二元码（含非线性码）的最大渐近码率恰为 **Gilbert–Varshamov 界 $1 - h(\delta)$** | 仅对二元（及小字母表）成立； $q \ge 49$ 时代数几何码已知突破 $q$-元 GV 指数 |
| **高维统计与伪随机性** | 经归一化 Hadamard 共轭，任意加权 $(\lceil\delta n\rceil-1)$-wise 均匀分布 $Z$ 的最小 Shannon 熵至少为 $n h(\delta) - o(n)$ ；且经翻转率 $p$ 加噪后，当 $h(p)+h(\delta)>1$ 时 $d _ {\mathrm{TV}}(Z\oplus E_p, U_n) \to 0$ （对侧 `< 1` 无条件趋于 $1$ ） | 需固定正比例阶数与精确低阶边缘；不能直接代入 $t=o(n)$ 多对数阶独立分布 |
| **极值图论与零误差量子通信** | 近距禁边汉明图 $G _ {n,d}$ 的正交秩满足 $\lim _ {n\to\infty}\frac{1}{n}\log_2 \xi(G _ {n,d}) = h(\delta)$ ，决定无共享纠缠单向零误差量子消歧的精确渐近比特数 | Carathéodory 稀疏独立分布构造给出匹配的渐近上界 |
| **量子测量与整串读出** | 对任意非均匀先验及近距正交纯态/混态侧记录，只要 $p > p _ {\ast}(\delta)$ ，平方根测量（PGM）即以 $o(1)$ 错误恢复整条二元串 | 计算基零带不可替换为一般量子纠错码距离（附加 $\vert+\rangle^{\otimes n}$ 的稳定子码在任意 $p<1/2$ 下测 $X$ 基均给出迹范数距离 $\to 2$ ） |

## 已证进展、被封死的反例路线与复核方式

* **局部汉明球 Löwner–Heinz 压缩（[`entropy-to-error.md`](entropy-to-error.md)）：** 在半径 `< d/2` 的局部球上直接证明 $S F_N^{-1} S \preceq S$ ，彻底消除非均匀先验下的矩阵非对易障碍。
* **有限块贪心放大的普遍阻碍定理（[`finite-obstruction.md`](finite-obstruction.md)）：** 在 $b=4,5,6,8$ 上对互无偏基（MUB）、Mermin–Peres 魔方与 $U(4)^k$ 流形梯度下降完成 969 组扫描与 24 份 180 位 `python-flint` Arb 球算术负值证书后，进一步严格证明了任意块长 $b$ 、任意先验与非交换相位下的不等式 $J_b^\perp(P,\delta) \le L(\delta) \le S(R_p) + b[1-h(\delta)-h(p)] _ +$ 。这从理论上解释了为何单块联合型贪心独立集放大永远无法击穿 `(C)`。
* **量子记忆、四元纯码扩展与夹心 Rényi–Delsarte 上界（[`local-entropy-duality.md`](local-entropy-duality.md)、[`local-entropy-bounds.md`](local-entropy-bounds.md)）：** 将零带矩阵推广为任意辅助量子记忆下的局部完全随机条件 $\rho _ {A_S E} = (I_2/2)^{\otimes |S|}\otimes\rho_E$ （ $|S|<d$ ），给出 $q\in\lbrace 2,4\rbrace$ 的四种有限长度等价形式（连向 Duan–Winter 图参数、纯量子码率 $1-H_4(\delta)$ 与多体纯态最大局部最大纠缠阶数 $\delta_0 \approx 0.18928962491523$ ），通过夹心二阶 Rényi 相对熵导出在 $\delta=1/2-1/\pi$ 处优于第一 MRRW 谱界的 Delsarte 线性规划熵上界，并用 192 位 Arb 认证构造反例严格否决了各向异性 Pauli 代价推广。
* **本地一键复核：** 在本目录运行 `python3 verify_04.py --replay` 复核 241 组非均匀引理矩阵测试与 24 份 Arb 区间证书；运行 `python3 check_obstruction.py` 复核阻碍定理 `(T)`；运行 `python3 verify_local_entropy.py` 复核量子记忆对偶与各向异性反例的 192 位 Arb 区间不等式。
