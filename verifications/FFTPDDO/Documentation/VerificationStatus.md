# FFT-PDDO 验证状态

## 当前已完成的形式化证明

`verifications/FFTPDDO` 已在 Lean 4.36.0 + Mathlib v4.36.0 下完成 7 个核心模块的形式化验证，全部通过 `lake build` 构建和 `PeriLean/FFTPDDO/AxiomAudit.lean` 公理审计：

- 45 项核心定理与构造全部仅依赖 Lean 标准公理 `[propext, Classical.choice, Quot.sound]`，无任何 `sorry`、`admit` 或自定义公理。
- 覆盖范围包括：
  1. PDDO 核心正交性条件、形状矩阵对称半正定性、矩向量因式分解 `D^b f(x_i) = bᵀ A_i⁻¹ m_i`、多项式精确重构。
  2. 截断边界族与域指示函数 `χ` 全局卷积的严格等价性，以及一维单项式基的 Hankel 归约。
  3. `ZMod n` 上 DFT/IDFT 反演、圆周卷积定理与 FFT-PDDO 零误差等价定理。
  4. 断键低秩分解、Sherman-Morrison 秩 1 与 Woodbury 秩 `k` 矩阵逆恒等式、受损形状矩阵逆证书构造。
  5. 平面波特征函数定理、傅里叶符号零点任意阶导数与 `σ_p(k) = (ik)^p + O(k^m)` Taylor 阶数一致性、一致谱界、偶/奇对称性（纯实/纯虚符号）。
  6. 离散 `ℓ^∞` 算子界、中心差分显式时间步 von Neumann CFL 条件、断键与边界截断下的 Loewner 单调性、强制性逆矩阵范数上界。
  7. 二维 `ZMod nx × ZMod ny` / 三维 `ZMod nx × ZMod ny × ZMod nz` 张量积 DFT 行列可分离分解、反演、圆周卷积定理与 FFT-PDDO 零误差等价（`TensorFFT.lean`）。
  8. 非均匀粒子 NUFFT-PDDO（`NUFFT.lean`）：等效粒子核、摄动误差恒等式、一阶 `O(hS + hT)` 与二阶 `O((hS + hT)²)` 误差界、零半径精确性、NUFFT 形状矩阵强制性保持（11 项定理，同样仅依赖标准公理）。
- `Convergence` 模块（V01–V05）：Lax 型"相容性 + 稳定性 ⇒ 收敛性"定理。由多项式重构与 horizon 内 Taylor 余项推出局部相容阶 `O(δ^{N-p})`；在显式给出的稳定性常数下，定常 BVP、显式前向欧拉与隐式 `θ`-格式的离散 PDDO 解满足 `C_stab (C_δ δ^a + C_x Δx^b)` 或 `exp(K T)(e₀ + T (C_δ δ^a + C_x Δx^b))` 误差界，并在 `δ, Δx → 0` 加密下一致收敛；结论经精确等价定理直接适用于 FFT-PDDO。稳定性常数（关于 `δ, Δx` 一致）作为显式假设由调用者提供。

## 后续扩展方向

- 连续 horizon Bochner 积分框架下的 `δ`-收敛定理。
- 二维/三维张量积 FFT-PDDO 的数值算例对标。
