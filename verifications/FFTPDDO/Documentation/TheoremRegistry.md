# FFT-PDDO 定理注册表

状态含义：`已证明` 表示已有 Lean 4 声明与证明，通过 `lake build` 构建与 `AxiomAudit.lean` 审计（无 `sorry` 与自定义公理）；`后续` 表示后续扩展目标。

| 编号 | 模块 | 内容 | Lean 名称 | 状态 |
| --- | --- | --- | --- | --- |
| B01 | `Basic` | 形状矩阵对称 `A_iᵀ = A_i` | `shapeMatrix_symmetric` | 已证明 |
| B02 | `Basic` | 非负权重下形状矩阵半正定 | `shapeMatrix_quadForm_nonneg` | 已证明 |
| B03 | `Basic` | 形状矩阵逆矩阵对称 `(A_i⁻¹)ᵀ = A_i⁻¹` | `ShapeMatrixCertificate.invMatrix_symmetric` | 已证明 |
| B04 | `Basic` | PD 函数正交性条件 `∑ P_r g^b V_j = b_r` | `pdFunction_orthogonality` | 已证明 |
| B05 | `Basic` | 矩向量因式分解 `D^b f(x_i) = bᵀ A_i⁻¹ m_i` | `pddoOperator_eq_moment_form` | 已证明 |
| B06 | `Basic` | 多项式基线性组合精确重构 | `pddoOperator_reproduces_basis` | 已证明 |
| C01 | `Convolution` | 离散相关等于反射核卷积 | `discreteCorr_eq_conv_reflect` | 已证明 |
| C02 | `Convolution` | 截断边界族求和等于域指示函数全局网格求和 | `truncated_family_sum_eq_full_grid` | 已证明 |
| C03 | `Convolution` | 矩向量卷积恒等式 `m_i(q) = (K_q^~ * (χf))_i` | `grid_momentVector_eq_conv` | 已证明 |
| C04 | `Convolution` | 形状矩阵卷积恒等式 `A_i(q,r) = (K_{q,r}^~ * χ)_i` | `grid_shapeMatrix_eq_conv` | 已证明 |
| C05 | `Convolution` | 一维单项式基 Hankel 核归约（`m² → 2m - 1`） | `monomial_shapeMatrix_hankel` | 已证明 |
| C06 | `Convolution` | 截断族卷积形式 PDDO 等价 | `grid_pddoOperator_eq_conv_form` | 已证明 |
| F01 | `FFT` | 1D DFT/IDFT 反演定理 | `idft_dft` | 已证明 |
| F02 | `FFT` | 圆周卷积定理 `ℱ(K * g) = ℱ(K) · ℱ(g)` | `dft_convC` | 已证明 |
| F03 | `FFT` | 实核反射 DFT 等于复共轭 | `dft_reflect_real` | 已证明 |
| F04 | `FFT` | 矩向量精确 FFT 公式 | `fft_momentVector_eq` | 已证明 |
| F05 | `FFT` | 形状矩阵精确 FFT 公式 | `fft_shapeMatrix_eq` | 已证明 |
| F06 | `FFT` | FFT-PDDO 与直接求和 PDDO 零误差等价 | `fft_pddo_exact_equivalence` | 已证明 |
| W01 | `BrokenBonds` | 断键形状矩阵减法分解 | `damaged_shapeMatrix_eq_sub` | 已证明 |
| W02 | `BrokenBonds` | 断键矩向量稀疏修正 | `damaged_momentVector_eq_sub` | 已证明 |
| W03 | `BrokenBonds` | Woodbury 秩 `k` 右逆恒等式 | `woodbury_right_inv` | 已证明 |
| W04 | `BrokenBonds` | Woodbury 秩 `k` 左逆恒等式 | `woodbury_left_inv` | 已证明 |
| W05 | `BrokenBonds` | Sherman-Morrison 秩 1 左右逆恒等式 | `sherman_morrison_right_inv`, `sherman_morrison_left_inv` | 已证明 |
| W06 | `BrokenBonds` | 断键形状矩阵 `A_i + U C Uᵀ` 形式 | `damaged_shapeMatrix_eq_woodbury_form` | 已证明 |
| W07 | `BrokenBonds` | 受损形状矩阵逆证书构造 | `damagedShapeMatrixCertificate` | 已证明 |
| S01 | `Symbol` | 平面波精确特征函数定理 | `pddoOperatorC_planeWave` | 已证明 |
| S02 | `Symbol` | 单项式基傅里叶符号零点各阶导数 `σ_b^{(r)}(0) = i^r b_r` | `fourierSymbol_iteratedDeriv_zero_monomial` | 已证明 |
| S03 | `Symbol` | `p` 阶导数符号 Taylor 阶数匹配 `σ_p(k) = (ik)^p + O(k^m)` | `fourierSymbol_taylor_match_p`, `fourierSymbol_taylor_vanish_ne` | 已证明 |
| S04 | `Symbol` | 傅里叶符号一致模长上界 | `fourierSymbol_norm_le` | 已证明 |
| S05 | `Symbol` | 偶对称 PD 函数对应纯实符号（无耗散） | `fourierSymbol_im_eq_zero_of_even` | 已证明 |
| S06 | `Symbol` | 奇对称 PD 函数对应纯虚符号 | `fourierSymbol_re_eq_zero_of_odd` | 已证明 |
| S07 | `SymbolTruncation` | 复指数纯虚自变量精确 Taylor 余项上界 `‖e^{it} - ∑_{r<n} (it)^r/r!‖ ≤ |t|^n/n!` | `norm_exp_I_mul_sub_taylor_le` | 已证明 |
| S08 | `SymbolTruncation` | 1D 傅里叶符号显式 `O(δ^{N+1-p} |k|^{N+1})` 截断误差界与自相似尺度缩放定理 | `fourierSymbol_truncation_error_delta_le`, `fourierSymbol_scaled1D_truncation_error_le` | 已证明 |
| S09 | `SymbolTruncation` | 多维平面波特征函数、一致谱界与 Hermitian 对称性 | `pddoOperatorCMD_planeWaveMD`, `fourierSymbolMD_norm_le`, `fourierSymbolMD_conj_neg` | 已证明 |
| S10 | `SymbolTruncation` | 多维多指标基 `O(δ^{N+1-|α|} ‖k‖₂^{N+1})` 显式符号截断误差界与自相似缩放定理 | `fourierSymbolMD_truncation_error_delta_le`, `fourierSymbolMD_scaledMD_truncation_error_le` | 已证明 |
| T01 | `Stability` | 离散 `ℓ^∞` 算子界 | `pddoOperator_abs_le` | 已证明 |
| T02 | `Stability` | 中心差分 von Neumann CFL 充要条件 | `centralDifference_cfl_iff` | 已证明 |
| T03 | `Stability` | 由 PD 函数 `ℓ¹` 范数给出的一致充分 CFL 上界 | `centralDifference_cfl_of_pdNorm` | 已证明 |
| T04 | `Stability` | 断键下形状矩阵 Loewner 单调性 | `damaged_shapeMatrix_quadForm_le` | 已证明 |
| T05 | `Stability` | 边界截断下形状矩阵 Loewner 单调性 | `truncated_shapeMatrix_quadForm_le` | 已证明 |
| T06 | `Stability` | 形状矩阵强制性下的逆矩阵范数上界 | `shapeMatrix_inv_sq_norm_le` | 已证明 |
| P01 | `PDE` | 实值 FFT-PDDO 算子等于直接求和 PDDO | `fftPddoOperator_eq_direct` | 已证明 |
| P02 | `PDE` | 任意阶线性 PDE 空间算子等价 | `linearPDE_fft_eq_direct` | 已证明 |
| P03 | `PDE` | 定常边值问题（含任意阶边界条件）解集等价 | `stationaryPDE_fft_iff_direct` | 已证明 |
| P04 | `PDE` | 显式 1 步前向欧拉时间推进全轨迹一致 | `explicitEulerTraj_fft_eq_direct` | 已证明 |
| P05 | `PDE` | 显式 2 步中心差分时间推进全轨迹一致 | `centralDiffTraj_fft_eq_direct` | 已证明 |
| P06 | `PDE` | 隐式 `θ`-格式单步方程等价 | `thetaStep_fft_iff_direct` | 已证明 |
| V01 | `Convergence` | 多项式重构与 horizon Taylor 余项推出局部相容性及 `O(δ^{N-p})` / `O(Δx^{N-p})` 阶 | `pddoOperator_consistency`, `pddoOperator_consistency_horizon`, `pddoOperator_consistency_rate`, `pddoOperator_consistency_grid_rate` | 已证明 |
| V02 | `Convergence` | 定常 BVP 相容性 + 稳定性推出 `(δ, Δx)` 误差界与加密收敛（直接 PDDO / FFT-PDDO） | `stationaryBVP_error_le`, `stationaryBVP_error_rate`, `stationaryBVP_converges`, `stationaryBVP_fft_error_rate`, `stationaryBVP_fft_converges` | 已证明 |
| V03 | `Convergence` | 离散 Gronwall 不等式与有限时间指数上界 | `discrete_gronwall_sup`, `discrete_gronwall_sup_exp` | 已证明 |
| V04 | `Convergence` | 显式前向欧拉时间推进 `(δ, Δx)` 误差界与加密收敛（直接 PDDO / FFT-PDDO） | `explicitEuler_stable_of_pdNorm`, `explicitEuler_error_le`, `explicitEuler_error_rate`, `explicitEuler_fft_error_rate`, `explicitEuler_fft_converges` | 已证明 |
| V05 | `Convergence` | 隐式 `θ`-格式时间推进 `(δ, Δx)` 误差界与加密收敛（直接 PDDO / FFT-PDDO） | `thetaMethod_error_le`, `thetaMethod_error_rate`, `thetaMethod_fft_error_rate`, `thetaMethod_fft_converges` | 已证明 |
| E01 | `NUFFT` | 非均匀粒子云 NUFFT-PDDO 一阶误差界与零半径精确性 | `nufft_pddo_error_bound`, `nufft_pddo_exact_of_zero_radius` | 已证明 |
| N01 | `NUFFT` | NUFFT 管线等效粒子核与 `ZMod n` 精确 FFT 表达 | `nufftCorr_eq_effectiveKernel`, `nufftCorr_fft_eq` | 已证明 |
| N02 | `NUFFT` | 近似形状矩阵与矩向量摄动误差恒等式及上界 | `perturbed_pddo_error_identity`, `perturbed_pddo_error_bound` | 已证明 |
| N03 | `NUFFT` | 线性精确插值下 NUFFT-PDDO 二阶 `O((hS + hT)²)` 误差界 | `effectiveKernel_quadratic_error`, `nufft_pddo_quadratic_error_bound` | 已证明 |
| N04 | `NUFFT` | NUFFT 形状矩阵强制性保持下界 | `nufft_shapeMatrix_coercive`, `nufft_shapeMatrix_coercive_of_lipschitz` | 已证明 |
| E02 | 后续 | 连续 horizon Bochner 积分与 `δ → 0` 收敛 | `continuum_pddo_delta_convergence` | 后续 |
| M01 | `TensorFFT` | 有限交换群 DFT 配对反演与圆周卷积定理 | `idftG_dftG`, `dftG_idftG`, `dftG_convG` | 已证明 |
| M02 | `TensorFFT` | 张量积 DFT/IDFT 行列可分离分解 | `prodPairing_dftG`, `prodPairing_idftG`, `dft2_swap_order` | 已证明 |
| M03 | `TensorFFT` | 二维 `ZMod nx × ZMod ny` FFT-PDDO 零误差等价（矩向量、形状矩阵与算子） | `fft2_momentVector_eq`, `fft2_shapeMatrix_eq`, `fft2_pddo_exact_equivalence` | 已证明 |
| M04 | `TensorFFT` | 三维 `ZMod nx × ZMod ny × ZMod nz` FFT-PDDO 零误差等价（矩向量、形状矩阵与算子） | `fft3_momentVector_eq`, `fft3_shapeMatrix_eq`, `fft3_pddo_exact_equivalence` | 已证明 |
| M05 | `TensorFFT` | 多元单项式基形状矩阵核的多重指标加法归约 | `multiMonomial_shapeKernel_eq_add`, `multiMonomial_shapeMatrix_eq_conv` | 已证明 |
| M06 | `TensorFFT` | 二维/三维线性 PDE 空间算子、定常边值问题与显/隐式时间推进等价 | `linearPDE2_fft_eq_direct`, `linearPDE3_fft_eq_direct`, `gridStationaryPDE_fft_iff_direct`, `gridExplicitEulerTraj_fft_eq_direct`, `gridCentralDiffTraj_fft_eq_direct`, `gridThetaStep_fft_iff_direct` | 已证明 |
| H01 | `HighOrderCFL` | 四阶梁/板蛙跳格式 von Neumann CFL 充要条件与单位圆特征根 | `fourthOrder_cfl_iff`, `leapfrog_charPoly_roots_norm_one` | 已证明 |
| H02 | `HighOrderCFL` | 一维梁与二维 Kirchhoff-Love 板 PD 函数 `ℓ¹`-范数充分 CFL 界与 `Δt = O(δ²)` 标度律 | `fourthOrder_cfl_of_pdNorm`, `plateBiharmonic_cfl_of_pdNorms`, `fourthOrder_cfl_delta_sq_scaling` | 已证明 |
| H03 | `HighOrderCFL` | 任意对称半正定算子蛙跳离散能量守恒、CFL 非负性、速度一致有界性与 Gershgorin 行和充分条件 | `leapfrog_discreteEnergy_conserved`, `leapfrog_discreteEnergy_nonneg_of_cfl`, `leapfrog_velocity_bound_of_cfl`, `leapfrog_cfl_of_rowSum` | 已证明 |
| K01 | `Conditioning` | 对称半正定矩阵广义 Cauchy-Schwarz、算子 `ℓ²`-范数界与形状矩阵迹上界 | `symm_psd_cauchy_schwarz`, `symm_psd_mulVec_sq_norm_le`, `shapeMatrix_quadForm_le_trace` | 已证明 |
| K02 | `Conditioning` | 裂尖断键与边界截断下形状矩阵 Weyl 型强制性下界与条件数上界 `κ ≤ Λ / (λ - β)` | `damaged_shapeMatrix_spectralBounds`, `truncated_shapeMatrix_spectralBounds` | 已证明 |
| K03 | `Conditioning` | 逆矩阵谱界、线性方程相对误差放大界与 PDDO 矩向量扰动灵敏度界 | `inv_spectralBounds`, `linearSystem_relative_error_ratio_le`, `pddoOperator_moment_perturbation_bound` | 已证明 |
| U01 | `WoodburyPerturbation` | 累积断键 Woodbury 逆矩阵扰动界 `‖A_dmg⁻¹ - A⁻¹‖₂ ≤ β / (λ (λ - β))` 与导数扰动界 | `woodbury_inv_perturbation_bound`, `woodbury_pddo_diff_bound` | 已证明 |
| U02 | `WoodburyPerturbation` | 断键电容矩阵加权强制性与 `β < λ` 下的非奇异性保证 | `capacitance_weighted_coercivity`, `capacitance_injective_of_energy_lt` | 已证明 |
| U03 | `WoodburyPerturbation` | 分批累积断键与一次性断键 Woodbury 逆证书精确等价及断键能量次可加性 | `sequential_woodbury_inv_eq_single_shot`, `accumulated_brokenBondEnergy_union_le` | 已证明 |
