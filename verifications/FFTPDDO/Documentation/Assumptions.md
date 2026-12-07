# FFT-PDDO 假设清单

- 物质点索引为有限类型 `ι`（离散网格卷积与 FFT 模块具体取有限加法交换群 `G` 及 `ZMod n`，其中 `NeZero n`）。
- 粒子体积 `vol j ≥ 0`（允许域外虚拟网格点 `χ j = 0`）。
- 形状矩阵可逆性由调用者通过 `ShapeMatrixCertificate` 显式提供左右逆矩阵证书，不在定义中隐式假定非奇异。
- 断键 Woodbury 更新假设 `k × k` 电容矩阵 `I_k + C Uᵀ A_i⁻¹ U` 的左右逆由调用者提供（无需假设对角权矩阵 `C` 本身可逆）。
- 周期边界截断卷积对应背景网格已作足够零填充（zero-padding），避免非物理环绕重叠。
- 傅里叶符号与中心差分 CFL 稳定性在实数/复数精确算术下证明，不替代浮点舍入误差分析。
- 收敛定理（`Convergence`）中的稳定性（`DirectStable`、`EulerStable`、`ThetaStable`）与相容性（截断误差界 `C_δ δ^a + C_x Δx^b`）均为显式假设；加密收敛要求这些常数关于 `δ, Δx` 一致。`explicitEuler_stable_of_pdNorm` 给出的 `K` 依赖 PD 函数 `ℓ¹` 范数（通常随 `δ⁻ᵖ` 增长），不是一致常数。
