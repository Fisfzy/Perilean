# FFTPDDO

这是独立的快速傅里叶变换近场动力学微分算子（FFT-PDDO）形式化验证包，直接依赖 Lean 4.36.0 和 Mathlib v4.36.0，不依赖 `BBPD`、`SBPD`、`PDComposite` 或 `SolidMechanics`。

## 构建与公理审计

```bash
cd verifications/FFTPDDO
lake exe cache get
lake build
lake env lean PeriLean/FFTPDDO/AxiomAudit.lean
```

入口模块是 `FFTPDDO`。核心模块包括：

- `PeriLean.FFTPDDO.Basic`：通用有限粒子 PDDO 系统、形状矩阵 `A_i` 对称性与半正定性、矩向量 `m_i`、PD 函数 `g^b`、正交性条件、矩向量因式分解 `D^b f(x_i) = bᵀ A_i⁻¹ m_i` 和多项式精确重构。
- `PeriLean.FFTPDDO.Convolution`：背景网格群 `G` 上的域指示函数 `χ`、截断边界族与全局网格卷积的严格等价性、一维单项式基下的 Hankel 核归约（`m² → 2m - 1`）。
- `PeriLean.FFTPDDO.FFT`：`ZMod n` 上一维 DFT/IDFT 反演、圆周卷积定理、实核反射共轭恒等式以及 FFT-PDDO 与直接求和 PDDO 的零误差等价定理。
- `PeriLean.FFTPDDO.BrokenBonds`：断键后的形状矩阵与矩向量分解、单键 Sherman-Morrison 秩 1 求逆、多键 Woodbury 秩 `k` 矩阵恒等式，以及由未损证书直接构造受损形状矩阵逆证书。
- `PeriLean.FFTPDDO.Symbol`：平面波特征函数定理、傅里叶符号 `σ_b(k)` 在 `k = 0` 处的任意阶导数与 Taylor 阶数一致性（`σ_p(k) = (ik)^p + O(k^m)`）、一致谱界与奇偶对称性（纯实/纯虚符号）。
- `PeriLean.FFTPDDO.Stability`：离散 `ℓ^∞` 算子界、中心差分显式时间步 von Neumann 稳定性充要与充分条件、断键与边界截断下形状矩阵的 Loewner 单调性以及强制性逆矩阵稳定性上界。
- `PeriLean.FFTPDDO.PDE`：任意阶线性 PDE 空间算子、带任意阶 PDDO 边界条件的定常边值问题、显式 1 步/2 步时间推进轨迹以及隐式 `θ`-格式下 FFT-PDDO 与原直接求和 PDDO 的严格等价定理。
- `PeriLean.FFTPDDO.NUFFT`：非均匀粒子经扩散/插值转移到背景网格的 NUFFT-PDDO 误差界：等效粒子核与 `ZMod n` 精确 FFT 表达、近似形状矩阵/矩向量摄动恒等式 `D^b f - bᵀ c̃ = a_iᵀ(m_i - A_i c̃)`、Lipschitz 核下一阶 `O(hS + hT)` 误差界、线性精确插值下二阶 `O((hS + hT)²)` 误差界、零半径精确性以及 NUFFT 形状矩阵强制性保持。
- `scripts/verify_pde_equivalence.py`：1D 二阶 BVP、1D 四阶 Euler-Bernoulli 梁 PDE、1D 波动方程 200 步显式推进、2D L 形区域 `χ`-掩码 Poisson PDE 与断键 Woodbury 更新的数值对照验证脚本。

连续 horizon Bochner 积分极限、浮点 FFT 舍入误差和二维/三维张量积 FFT 属于后续扩展模块。
