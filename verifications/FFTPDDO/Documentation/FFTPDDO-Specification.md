# FFT-PDDO 形式化规范

## 模型层次

1. **核心算子层（`Basic.lean`）**：`PDDOSystem ι m E` 在任意有限索引类型 `ι`、任意有限基数 `m` 与任意加法交换群 `E` 上定义近场动力学微分算子（PDDO），给出形状矩阵 `A_i`、矩向量 `m_i`、逆矩阵证书 `ShapeMatrixCertificate`、PD 函数 `g^b` 与微分算子 `D^b`。
2. **截断族卷积层（`Convolution.lean`）**：在有限加法交换群 `G`（如 `ZMod n` 或 `ZMod nx × ZMod ny`）上构造 `GridPDDOSystem`，用域指示函数 `χ` 吸收任意几何边界上的截断族 `H_i = Ω ∩ (x_i + B_δ)`，将 `m_i` 和 `A_i` 分别改写为平移不变核与 `χ·f`、`χ` 的圆周卷积，并在一维单项式基下归约为 Hankel 结构。
3. **离散傅里叶变换层（`FFT.lean`）**：在 `ZMod n`（`n > 0`）上显式定义复数 DFT/IDFT，证明反演定理、圆周卷积定理与实核反射共轭关系，从而证明背景网格节点重合情形下 FFT-PDDO 与直接求和 PDDO 的零误差等价性。
4. **断键低秩更新层（`BrokenBonds.lean`）**：用 `damagedSystem` 描述断键集合 `B_i`，证明形状矩阵的秩 `k` 减法分解与矩向量的稀疏修正，形式化不要求 `C` 可逆的 Woodbury 矩阵恒等式与 Sherman-Morrison 秩 1 特化，并直接构造受损形状矩阵的 `ShapeMatrixCertificate`。
5. **傅里叶符号与色散层（`Symbol.lean`）**：对一维系统定义复化算子与傅里叶符号 `σ_b(k)`，证明平面波 `e^{ikx}` 是精确特征函数，证明在单项式基下 `σ_b^{(r)}(0) = i^r b_r`（对 `b_r = p! δ_{p,r}` 即 `σ_p(k) = (ik)^p + O(k^m)`），并给出一致谱上界及偶/奇对称 PD 函数对应的纯实（无耗散）/纯虚符号定理。
6. **稳定性与条件数层（`Stability.lean`）**：建立离散 `ℓ^∞` 算子界、中心差分显式时间步 von Neumann 稳定性条件 `Δt² c² (-σ₂(k)) ≤ 4` 及其由 `∑_j |g²(ξ_{ij})| V_j` 控制的一波数无关充分上界，证明断键与边界截断下形状矩阵的 Loewner 单调下降以及强制性下的逆矩阵范数上界。
7. **张量积多维 FFT 层（`TensorFFT.lean`）**：在任意有限交换群上抽象 `DFTPairing`（乘法性、对称、酉性与单位根正交性），一次性证明反演、圆周卷积、实核反射共轭与 FFT-PDDO 零误差等价；`zmodPairing` 复用一维 `dftKernel`，`prodPairing` 给出张量积及行列可分离分解，从而得到以迭代一维 `dft`/`idft` 定义的 `dft2`/`dft3` 上的二维/三维等价定理，并给出多元单项式基的多重指标核归约与二维/三维 PDE 等价。
8. **非均匀粒子 NUFFT 层（`NUFFT.lean`）**：用 `NUFFTTransfer` 描述粒子→网格扩散权 `S_j(y)` 与网格→粒子插值权 `T_i(z)`，证明 NUFFT 管线等于等效核 `K̃(i,j) = ∑_z ∑_y T_i(z) K(y - z) S_j(y)` 的直接求和；由残差恒等式 `D^b f - bᵀ c̃ = a_iᵀ((m_i - m̃) + (Ã - A_i) c̃)` 得到 `|D^b f - D̃^b f| ≤ ‖a_i‖₁ (εm + εA ‖c̃‖₁)`，并在非负单位分解、支撑半径 `hS`/`hT` 与 Lipschitz 核假设下给出一阶误差界，在线性精确插值与二次 Taylor 余项假设下给出二阶误差界。

## 设计边界

- 本包聚焦有限离散代数、离散傅里叶变换、矩阵低秩更新、一维傅里叶符号与显式时间步稳定性。
- 与文献 FC-RKPM（Jafarzadeh & Hillman 2025）共享的 `χ`-掩码卷积因式分解在 `Convolution.lean` / `FFT.lean` 中完成；PDDO 特有的强形式高阶导数、断键 Woodbury 更新与傅里叶符号色散分析在 `BrokenBonds.lean` / `Symbol.lean` / `Stability.lean` 中独立形式化。
- 连续 Bochner 积分与浮点求解器验证属于后续模块。
