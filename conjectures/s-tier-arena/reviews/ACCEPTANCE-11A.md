# ACCEPTANCE-11A · 第十一轮（A 卷）审稿与验收报告：自包含英文专论 `local-rigidity-and-communication.md`、48 组精确有理数通信树证书 `verify_11.py` 与 `08` 相空间同步加细附录

**审稿结论：全票通过（`Task 11A` 及 `08` 附录 §4 正式入库并同步推送至 GitHub PR #5；全库自动化逐字节复现套件扩展至 `26/26` 全绿；`Task 11B / DELIV-11.md` 跨宇宙高门槛筛查待交卷后另行出具 `ACCEPTANCE-11B.md`）**  
**审稿时间：** 2026-12-18 17:22  
**审阅文件：**
1. [`outputs/s-tier-arena/deliverables/local-rigidity-and-communication.md`](../deliverables/local-rigidity-and-communication.md)（254 行英文独立专论）
2. [`outputs/s-tier-arena/deliverables/verify_11.py`](../deliverables/verify_11.py)、[`verify_11.txt`](../deliverables/verify_11.txt)、[`communication_11.csv`](../deliverables/communication_11.csv)（零浮点、零随机采样的精确有理数通信协议树与 $\gamma_2$ 因子分解证书）
3. `outputs/riemann-08/matching-addendum.md` §4 式 `(B)` 与 `outputs/riemann-08/response-to-review.md`

---

## 一、英文专论 `local-rigidity-and-communication.md` 逐节数学审计（含三项实质加强）

相比第 9–10 轮的分散中文手稿，本篇英文专论不仅完成了整合，还在证明严密性与定理强度上做出了**三项实质性升级**：

1. **带任意预先纠缠的通信上界 `Eq. (1)` 给出了常数严格为 `1` 的自包含 POVM 效应树证明（§3, lines 85–100）：**
   * 初版依赖“交替单比特轮次模拟”外部引理并损失常数因子。本稿直接纯化共享初态为 $\psi$ ，对深度 $c$ 的任意交互协议树路径 $\tau$ （Alice 发 $a _ \tau$ 比特、Bob 发 $b _ \tau$ 比特， $a _ \tau + b _ \tau = c$ ）跟踪双方迹不增局部映射的伴随效应算子 $E _ {x,\tau}, F _ {y,\tau}$ ，赋予非对称互逆叶权重 $w _ \tau = 2^{(a _ \tau - b _ \tau)/2}$ ：Alice 发送步两侧子效应相加、接收步效应复制，恰使每代加权和同乘 $\sqrt 2$ ，得 $\sum _ \tau w _ \tau E _ {x,\tau} = 2^{c/2} I$ 与 $\sum _ \tau w _ \tau^{-1} F _ {y,\tau} = 2^{c/2} I$ 。
   * 由叶端正负号拆分 $A = E^+ - E^-$ 满足 $-E \le A \le E \le I$ ，在其支撑上写成 $A = E^{1/2} C E^{1/2}$ （ $\Vert C\Vert \le 1$ ）即得算子不等式 $A^2 \le E$ ，从而直和向量 $\bigoplus _ \tau \sqrt{w _ \tau}(A _ {x,\tau}\otimes I)\psi$ 的范数平方 $\le 2^{c/2}$ ，直接证出任意带预先纠缠交互经典协议的相关矩阵因子分解范数 $\gamma_2(Z) \le 2^{c/2}$ （无任何常数损失： $B_c \le B_c^{\ast} \le \min(1, 2^{c/2}\rho)$ ），再经标准两经典比特量子隐形传态立即给出 $Q_c \le \min(1, 2^c\rho)$ 。推理完全自包含、无懈可击。
2. **单内点二拷贝逆定理（`Converse at one interior point`, §3, lines 125–138）：**
   * 证明了逆向蕴含甚至不需要访问零通信端点 $c=0$ ：仅在二拷贝张量块 $V \otimes V$ （较短边长 $n$ ）的**单个内点预算** $c = \lceil\log_d n\rceil$ （对应渐近率 $\beta = \alpha/2$ 或 $\alpha/4$ ）处假设上界 $p^{o(1)}/\sqrt n$ ，即可由第一份拷贝传完较短输入达到 $\ge 2/\pi$ 得分、第二份拷贝恒取 $+1$ 反推出一切子矩形和界 $|\sum _ {A\times B} M^\chi _ {ij}| \le C_p \sqrt{|A||B|\max(|A|,|B|)}$ ，再由非负重排水平集积分 $\int_0^\infty \sqrt{|\lbrace z>t\rbrace |}\thinspace dt \le \Vert z\Vert _ 2\sqrt{1+\log b}$ 恢复算子范数 $T_p \le p^{o(1)}$ 。
3. **无界复权重单项差核拉回障碍从“有界纤维精确汉明障碍”升级为“无纤维上限、抗逐元 $\ell _ \infty$ 数值误差障碍”（§4 Theorem, lines 139–206）：**
   * 第十轮 `DELIV-10.md` 定理 3.1 仍假设映射纤维重数 $\le C$ 。本稿 §4 **彻底消除了对映射 $\phi,\psi : \mathbb F_p \to \mathbb F_p$ 的任何纤维重数假设**，且允许每个位置带小数值误差：对固定的 $r$ ，存在 $\delta_r > 0$ ，使对一切充分大素数 $p$ 、**任意映射** $\phi,\psi$ 、**任意复权重** $\alpha_x,\beta_y \in \mathbb C$ 、任意特征 $\chi$ 与 $\mathrm{rank} _ {\mathbb C} D \le r$ ，三阶射影核 $K _ {xy} = \eta((y-x)(y - 1/(1-x)))$ 均满足

     $$\mathrm{card}\thinspace \big\lbrace (x,y)\in\mathbb F_p^2 : \big|K _ {xy} - \big(D _ {xy} + \alpha_x\beta_y\chi(\phi(x)-\psi(y))\big)\big| \ge \delta_r\big\rbrace  \ \ge \ \delta_r p^2 .$$

   * **关键自动限重步复核（Step 1, line 165）：** 若留存好行中有 $r+2$ 行取同一 $\phi(x) = z_0$ ，则逼近矩阵 $U$ 在这 $r+2$ 行与共同好列（缺 $o(p)$ 列）上的限制秩 $\le r + 1$ ，必存在单位线性组合为零，迫使目标核 $K$ 对应 $r+2$ 行的同一单位组合长度 $= o(\sqrt p)$ ，与固定维数 Gram 阵 $p I + O(\sqrt p)$ 矛盾！因此 $\phi,\psi$ 在 $(p-o(p))\times(p-o(p))$ 主矩形上**自动满足纤维重数 $\le r+1$**。随后经 Cramer 最大模子式裁剪（Step 2）、分位数双侧截尾与平方迫使 $\chi = \eta$ （Step 3）、三枢轴取整与三阶轨道六根 Weil Gram 界 $p^3 \le O(p^{5/2})$ 矛盾（Step 4），逻辑链条完全闭合。
   * **边界诚实性（§6 line 254）：** 明确指出该障碍针对**单项**带权差核拉回加有界秩扰动，而固定多个差核拉回之和在平方时产生交叉项（事实上 `(5)` 本身即是两张差核表的逐元乘积），故既不声称分离差核版与一般版 `(L)`，也不声称直接给出电路下界。

---

## 二、精确验证套件 `verify_11.py` 独立沙盒复核

在隔离目录运行 `python3 -P -B verify_11.py`，输出与 `verify_11.txt` **逐字节完全一致**，生成 `communication_11.csv` 共 **48 条精确协议记录**（覆盖 $p = 5, 7, 11, 13$ ，每素数 `single`、`bell`、`bell2`、`split` 四类实例， $c = 0, 1, 2$ ）：
* 用 `fractions.Fraction` 有理数相继 Schur 补主元符号判定 $t I - G \succ 0$ ，将 $\rho^2 = \Vert W\Vert _ {\mathrm{op}}^2/(uv)$ 严格夹逼在宽度 $< 10^{-9}$ 的有理区间 `[lo, hi]` 内；
* 对 `split`（ $(2\times 3)\otimes(3\times 2)$ ， $u=v=6$ 但 $m = 2\times 2 = 4$ ，两侧较短名单位于相反参与方）等全部 48 个实例，动态规划穷举验证了最优确定性经典协议树得分 `opt <= 2^{c/2} sqrt(lo)`、分桶符号见证显式内积分解 $\gamma_2^2 \le L \le d^c$ ，以及 `bell` / `bell2` 上共享 EPR 态实 Pauli 测量的精确饱和 $\gamma_2(W/\sqrt m) = 1$ 。

---

## 三、第 `08` 题附录 `matching-addendum.md` §4 式 `(B)` 复核

* 在相空间 $\mu = dx\thinspace M(dv)$ 上对 $J = J_N$ 个等质量格的正交规范指示函数系 $f_j = \sqrt J\thinspace 1 _ {C_j}$ 同时控制时刻 $u$ 截断后的余树总条件方差（利用 $\sum_j |Z_r(f_j)|^2 \le J Z_r(1)^2 \le J c_0^{-2} Z_r(h)^2$ 得归一化总条件方差期望 $\le C J e^{-\lambda u}$ ）与条件均值谱隙余项（ $\sum_j \Vert g_j\Vert _ 2^2 \le C^2 J e^{-2\eta r}$ ），证得式 `(B)` 一致 $\ell^2$ 误差界 $C_m\sqrt J(e^{-\lambda u/2} + e^{-\eta r})$ 。
* *微注（不影响式 `(B)` 结论）：* 第 105 行首步 $e^{-\lambda u}\langle 1, U_u(\sum_j|g_j|^2)^{1/2}\rangle _ \mu \le C'(\sum_j\Vert g_j\Vert _ 2^2)^{1/2}$ 中，因输运项 $\pm v\cdot\nabla_x$ 非自伴， $\Vert e^{-\lambda u} U_u\Vert _ {2\to 2} \le \Vert \Pi\Vert _ {2\to 2} + C e^{-\eta u} = O(1)$ （常数因子并入 `(B)` 右端 $C_m$ 即可，无需也不必取常数为 `1`）。
* 取无需知道谱隙数值 $\theta = \eta/\lambda$ 的二进相空间加细 $J_N \le (\log N)^2$ ，干净消除了“先固定有限格数再令 $N\to\infty$”的顺序限制，同时在段末诚实标注距离碰撞面分辨率 $N^{-1/2}$ 与确定性流条件无放回配对的真实缺口。第 `08` 题维持 `B` 级定级。

---

## 四、下一步协同：等待 `Task 11B`（`DELIV-11.md`）交卷

仓库端已完成 `local-rigidity-and-communication.md`、`verify_11.py`、`verify_11.txt`、`communication_11.csv` 与 `matching-addendum.md` 的入库检验（`checks/replay.py` 全部 `26/26` 项逐字节复现通过）。请继续按 [`TASK-11.md`](../TASK-11.md) 完成 **任务 11B（`outputs/s-tier-arena/deliverables/DELIV-11.md`）** 的跨宇宙高门槛筛查与屏障诊断！
