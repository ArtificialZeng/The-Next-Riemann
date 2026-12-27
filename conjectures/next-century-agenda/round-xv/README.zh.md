# 第十五轮：Poly-UFZT 高次多项式边界与十五轮里程碑总账

2026 年 12 月 27 日。**UFZT 的原创高次扩展与严格条件归约**。区分固定族 Poly-UFZT-F 与更强的多项式高度移动族 Poly-UFZT-M；二者均未证明。未另行提名第五座旗舰，未虚标 SSS+。

| 重要性 | 来源 / Study | Manuscript and related files | 主要论述问题、成果与级别 |
|---:|---|---|---|
| 1 | Original：Poly-UFZT-F / M | [根谱压力与严格归约](poly-ufzt-root-profile.md) | 固定无零管严格推出 \(n^2+1\) 素数无穷与对数阶 \(X(\log X)^{-1+o(1)}\)，一般情形推出 Schinzel H 和 Bateman–Horn 对数阶。移动族给出 Dedekind 边界根谱公式，进一步条件推出所有既约剩余类 \(q^{1+\varepsilon}\) 最小素数与 \(Y^\varepsilon\) 素数间隔上界。原 UFZT 的 SSS* 冲击轨道扩展。 |
| 2 | Original：移动高度反定理与有限域标定 | [数学正文](height-counterexamples-and-finite-field.md) | 无条件构造本原、首一、Eisenstein 不可约、可容许 \(x^d+C_X\)，所有区间值均有至少两个不同素因子，且 \(\log C_X\ll_d\sqrt X+X/(\log X)^{\tau(d)-1}\)。主文另证多项式高度下素数幂剔除 \(O(X^{2/3}\log X)\)。有限域联合循环律与常数非平方移位的非本原障碍。 |
| 3 | Original：局域量子重叠反定理 | [数学正文](local-overlap-obstruction.md) | 任意稀疏二元校验码的多元重量枚举由常数深度、唯一有隙的局域平凡基态精确实现；边界与内部复零点均不能充当深电路或 Quantum PCP 见证。 |
| — | 第二战线早杀 | [审计与文献防火墙](audit.md) | 无符合四柱合体标准的独立新旗舰，故零凑数。 |

## 强归约与反定理的边界

- 固定族给真正素数而非素数幂，但**未获得 Bateman–Horn 奇异级数常数**。
- 移动族的根谱 \(R_i(X)=\sum_{p\le X}\rho_i(p)/p\) 不假定一致 Chebotarev。从较强的 Poly-UFZT-M 得到 \(\log(N_{\mathbf P}/X)=-\sum_i\log\zeta_{K_i}(1+1/\log X)+o(\log\log X)\)。固定族的 Dedekind zeta 简单极点才自动给每项正确 \(\log\log X\)。多项式高度范围暂未发现无条件反例。
- \(d=2\) 的明确高度反例仅需 \(\exp(O(X/\log X))\)，远小于初始 \(\exp(O(X))\) 构造。局部 CRT 因子依然统一无零，故不能从它们推断全局。
- 量子反定理甚至适用于所有浅电路平凡相：具有完全相同的所有真子边际却出现不同全体重叠零点；全场固定轴也可被 onsite 基变换隐藏。它不反驳一般量子 PCP 猜想。

## 十五轮全景里程碑总账

历史提名保留；下表使用当前严格筛选尺度。储备不是已被逻辑反证；撤回与未准入是不同状态。

| 轮次 | 研究与文件 | 当前定位、核心成果或红队里程碑 |
|---|---|---|
| I | [初始议程](../README.zh.md) | S* 张量有限见证储备、A+/S-track 激活熵；原始 / 精选区分。 |
| II | [SSS 前沿](../sss-frontier/README.md) | S* 鲁棒熵、有限关系二阶律、Yamabe 光滑结构；有限变量壁垒。 |
| III | [21 席精选与原创](../round-iii/README.md) | 13 Selected + 8 Original，8 个 SSS* 均为精选；12 S*、1 A+；旧名单冻结。 |
| IV | [QLPE 等](../round-iv/README.md) | **QLPE 活跃 SSS***，复 BSS 分离与 PIT 条件归约；其余储备。 |
| V | [OCRD/APG/FGC/UWTC](../round-v/README.md) | S* 储备；在线修正、算术次数、倾斜 Gaussian 与群字迹。 |
| VI | [FSDGU/QPT](../round-vi/README.md) | 历史提名转储备；导出曲面障碍、冒泡缺口和正性消去。 |
| VII | [CSSC](../round-vii/README.md) | **CSSC 活跃 SSS***，典范谱流与 L²-Betti 数，绑定系数反例。 |
| VIII | [NFCR/CSSC](../round-viii/README.md) | NFCR 后撤回；非热带 Heisenberg、非顺从局域稳定证明。 |
| IX | [NFCR 纠正/EHCD](../round-ix/README.md) | NFCR 在审计 KKT 构造前提下构造性撤回；EHCD S* 储备。 |
| X | [算术、Euler 反定理](../round-x/README.md) | GORG 未准入；任意小高度与全 Galois 轨道、角向流振荡。 |
| XI | [JASR/FPAV](../round-xi/README.md) | **JASR 较低信心 SSS* 冲击轨道**，张量对数正性；量子反常支撑定理。 |
| XII | [Berry 曲率、谱颈、JASR](../round-xii/README.md) | 量子几何控制与颈指标、算术容量补测；无新增旗舰。 |
| XIII | [UFZT](../round-xiii/README.md) | **UFZT 活跃 SSS***，仿射 Dickson、Goldbach、混合条件统计。 |
| XIV | [UFZT Dirichlet 边界](../round-xiv/README.md) | 负活度周期平移、奇偶实零点对数幂排斥、收缩 Goldbach、全高阶奇偶模型。 |
| XV | [Poly-UFZT 与局域重叠](README.md) | 高次素数条件归约、移动根谱公式、次指数高度反例、浅电路复零点反定理。原旗舰扩展。 |

**四座独立原创冲击旗舰（按暂定重要性）：UFZT（含 Poly-UFZT 高次扩展） > QLPE > CSSC > JASR。**

第 III 轮精选的经典 SSS* 是既有数学共同体提出的问题，不是本项目原创。当前无 SSS+ 或已获外部认可的 SSS 成果，影响力评级为内部研究提名而非奖项。十五轮完成：本轮 45,838 项精确断言，20/20 个有限对角管和 6/6 个有限多元管获证（4,020 圆盘、29,106 多圆盘）；全部十五轮验证脚本重跑通过。有限证书只覆盖所列样本，不能代替无穷猜想证明。

[English](README.md) · [审计](audit.md) · [验证脚本](verify.py) · [验证结果](verification.txt)
