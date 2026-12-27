# 第三十五轮：ACR 第四次纵向攻坚 Phase 2

**原创探索性综合，Open *，当前 SSS* 研究轨；SSS+ 仍是攻坚目标，尚未纳入第九座旗舰。** 原猜想未证、未被本轮击穿；不得把已有 Ruan / Burago–Ivanov 构造冒充原创。

| 论文 | 核心结论 |
|---|---|
| [无穷小最优性](infinitesimal.md) | Frechet 可微点的最优线性算子当且仅当各向同性正测度表示；明确非光滑校准实例；一、二阶必要条件 |
| [秩一对称空间](rank-one-calibration.md) | 复、四元数、Cayley、实双曲的全局严格 Jacobian 校准；正确注明 Ruan 的先驱 a=2；扩展指数区间；CH² 错误权重的精确反例 2048/2025 |
| [变负曲率](variable-curvature.md) | 共形流与 Riccati 一、二阶真实变分定理；一般可积性仍未解决 |
| [球冠](spherical-caps.md) | 两种显式投影超预算及非扩张收缩障碍；全局收缩预算上界 min(sec r, sec^n(r/2))；模二次数及非定向填充审计；预算恰为 1 尚无证明 |
| [带标长度支配](dominance.md) | 等变连续作用探针的 Lipschitz 常数下确界为 L=sup ℓ_X/ℓ_Y；临界包络可不连续；条件推出 Vol(X) ≤ L^n Vol(Y)。一般等号刚性仍需临界连续探针或可测扩展 |
| [红队判决](phase-two-audit.md) | C1–C5 与 BI/Ruan 直接比较；未证明原始类别内严格非等价；第三阶段三大生死门槛 |

新增长度支配体积不等式是第四条条件桥梁，不是已解决的猜想。对一般球冠、可变负曲率仍不能由某个候选公式失败推断整个 ACR 失败。八座既有旗舰全部锁定。

运行 `python3 verify.py` 复核精确代数支持断言；有限检查不能替代分析证明。[全部验证日志](verification-all-rounds.txt) · [英文](README.md) · [Phase 1](../round-xxxiv/README.zh.md)
