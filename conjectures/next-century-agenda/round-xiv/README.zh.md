# 第十四轮：因子分解无零管的 Dirichlet 边界与奇偶零点试炼

2026 年 12 月 27 日。**已有原创旗舰冲击候选 UFZT 的两条独立条件归约**。本轮不凑第五座旗舰，不宣称 UFZT 已证明，不宣称推出 RH/GRH 或完整的 Landau–Siegel 零点排除端点，更不虚标 SSS+。

| 重要性 | 来源 / Study | Manuscript and related files | 主要问题、严格结果与级别 |
|---:|---|---|---|
| 1 | Original：负活度到 Dirichlet L 值 | [完整数学正文](ufzt-dirichlet-boundary.md) | 固定对角无零管，经一致符号因子数相关、周期平移 Cauchy–Schwarz 与 Euler 积，严格推出 \(\lvert L(1+iv,\chi)\rvert\gg 1/\log(q(2+|v|))\)。对两种奇偶本原实特征的实零点均有 \(1-\beta\gg_\varepsilon(\log q)^{-1-\varepsilon}\)，并推出条件虚二次类数下界 \(h(-q)\gg\sqrt q/\log q\)。UFZT 的条件深化。 |
| 2 | Original：收缩管与 Goldbach 平均 | [第 4–5 节](ufzt-dirichlet-boundary.md#4-an-independent-odd-parity-goldbach-bridge-including-shrinking-widths) | 不用未证奇偶近似，直接证明正卷积的例外素数稀缺、初等筛法及 Goldbach 多尺度平均；若 \(r_X\log\log X\to\infty\)，对奇特征推出 \((1-\beta)\log q\ge\exp[-(\log q)^\varepsilon]\)（每个固定 \(\varepsilon>0\)，充分大 \(q\)）。条件定理。 |
| 3 | Original：奇偶零点模型与 primorial 压力 | [精确模型正文](parity-collision-zero-geometry.md) | 严格有限正系数奇偶倾斜模型产生 \(O(1/\log\log X)\) 零点，甚至所有真子边际完全不变；primorial 的高阶碰撞有明确局域对数漂移，不能独自证明或反证全局 UFZT。无条件模型定理。 |
| — | 第二战线早杀 | [审计](audit.md#4-independent-second-front-early-kill-screen-no-nominated-fifth-flagship) | 局域稳定子量子能谱配分多项式甚至不能识别是否有乘积基态；熵壳层推论与已知方向过近；几何流未找到同时满足典范性和重大归约的候选。本轮零新增旗舰。 |

**关键判断：** 原始奇二次特征的 Goldbach 偏置链成立到上述量级，但从“大素数稀缺”跳到“所有整数在稀有角点加权测度下具有强奇偶偏置”并不严谨。本轮走了更强的独立路径，不依赖小非剩余数或未经核验的 2026 新预印本。本原实特征的完整 \(c/\log q\) 排斥端点仍未从 UFZT 证明。此外，[2026 年 10 月相关证明报告](https://github.com/openai/math/tree/main/preprints/Uniform-exclusion-of-Landau-Siegel-zeros-October-1-2026)、[Banks 的独立显式论证](https://arxiv.org/abs/2610.15483) 与 [Guo 的显式工作](https://arxiv.org/abs/2610.30476) 已报告更强结论，故不能把本条件归约包装成首次解决 Siegel 零点历史难题。

**验证：** 4,447 项精确断言通过；20/20 个有限对角管、8/8 个有限多元管获证（4,020 个圆盘、38,808 个多圆盘），全十四轮脚本重跑。含 \(H=510510\) 及 \(k=2,3,4,5\)。仅证有限实例，不替代无限猜想的证明。

暂定旗舰研究序（影响力潜力而非学术奖项）：**UFZT > QLPE > CSSC > JASR**。证后研究主线为加性—乘性传递、复因子化相结构、稀有事件精确统计与常数问题。相关路线与最危险反证点见 [红队审计](audit.md)。[English](README.md) · [脚本](verify.py) · [结果](verification.txt)。
