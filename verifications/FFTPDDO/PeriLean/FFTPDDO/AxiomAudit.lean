import FFTPDDO

/-!
This module is an audit entry point. Run
`lake env lean PeriLean/FFTPDDO/AxiomAudit.lean` to inspect kernel-level
axiom dependencies of the FFT-PDDO core theorems.
-/

-- Basic PDDO
#print axioms PeriLean.FFTPDDO.shapeMatrix_symmetric
#print axioms PeriLean.FFTPDDO.shapeMatrix_quadForm_nonneg
#print axioms PeriLean.FFTPDDO.ShapeMatrixCertificate.invMatrix_symmetric
#print axioms PeriLean.FFTPDDO.pdFunction_orthogonality
#print axioms PeriLean.FFTPDDO.pddoOperator_eq_moment_form
#print axioms PeriLean.FFTPDDO.pddoOperator_reproduces_basis

-- Convolution & Truncated Families
#print axioms PeriLean.FFTPDDO.discreteCorr_eq_conv_reflect
#print axioms PeriLean.FFTPDDO.truncated_family_sum_eq_full_grid
#print axioms PeriLean.FFTPDDO.grid_momentVector_eq_conv
#print axioms PeriLean.FFTPDDO.grid_shapeMatrix_eq_conv
#print axioms PeriLean.FFTPDDO.monomial_shapeMatrix_hankel
#print axioms PeriLean.FFTPDDO.grid_pddoOperator_eq_conv_form

-- DFT / FFT Exact Equivalence
#print axioms PeriLean.FFTPDDO.idft_dft
#print axioms PeriLean.FFTPDDO.dft_convC
#print axioms PeriLean.FFTPDDO.dft_reflect_real
#print axioms PeriLean.FFTPDDO.fft_momentVector_eq
#print axioms PeriLean.FFTPDDO.fft_shapeMatrix_eq
#print axioms PeriLean.FFTPDDO.fft_pddo_exact_equivalence

-- Broken Bonds & Sherman-Morrison-Woodbury
#print axioms PeriLean.FFTPDDO.damaged_shapeMatrix_eq_sub
#print axioms PeriLean.FFTPDDO.damaged_momentVector_eq_sub
#print axioms PeriLean.FFTPDDO.woodbury_right_inv
#print axioms PeriLean.FFTPDDO.woodbury_left_inv
#print axioms PeriLean.FFTPDDO.sherman_morrison_right_inv
#print axioms PeriLean.FFTPDDO.sherman_morrison_left_inv
#print axioms PeriLean.FFTPDDO.damaged_shapeMatrix_eq_woodbury_form
#print axioms PeriLean.FFTPDDO.damagedShapeMatrixCertificate

-- Fourier Symbol & Dispersion
#print axioms PeriLean.FFTPDDO.pddoOperatorC_planeWave
#print axioms PeriLean.FFTPDDO.fourierSymbol_iteratedDeriv_zero_monomial
#print axioms PeriLean.FFTPDDO.fourierSymbol_taylor_match_p
#print axioms PeriLean.FFTPDDO.fourierSymbol_taylor_vanish_ne
#print axioms PeriLean.FFTPDDO.fourierSymbol_norm_le
#print axioms PeriLean.FFTPDDO.fourierSymbol_im_eq_zero_of_even
#print axioms PeriLean.FFTPDDO.fourierSymbol_re_eq_zero_of_odd

-- Explicit δ Truncation Error (1D & Multi-Dimensional Multi-Index)
#print axioms PeriLean.FFTPDDO.norm_exp_I_mul_sub_taylor_le
#print axioms PeriLean.FFTPDDO.fourierSymbol_truncation_error_le
#print axioms PeriLean.FFTPDDO.fourierSymbol_truncation_error_horizon_le
#print axioms PeriLean.FFTPDDO.fourierSymbol_truncation_error_delta_le
#print axioms PeriLean.FFTPDDO.fourierSymbol_scaled1D_eq
#print axioms PeriLean.FFTPDDO.fourierSymbol_scaled1D_truncation_error_le
#print axioms PeriLean.FFTPDDO.pddoOperatorCMD_planeWaveMD
#print axioms PeriLean.FFTPDDO.fourierSymbolMD_norm_le
#print axioms PeriLean.FFTPDDO.fourierSymbolMD_conj_neg
#print axioms PeriLean.FFTPDDO.fourierSymbolMD_general_truncation_error_le
#print axioms PeriLean.FFTPDDO.fourierSymbolMD_truncation_error_le
#print axioms PeriLean.FFTPDDO.fourierSymbolMD_truncation_error_euclid_le
#print axioms PeriLean.FFTPDDO.fourierSymbolMD_truncation_error_delta_le
#print axioms PeriLean.FFTPDDO.fourierSymbolMD_scaledMD_eq
#print axioms PeriLean.FFTPDDO.fourierSymbolMD_scaledMD_truncation_error_le

-- Stability & Conditioning
#print axioms PeriLean.FFTPDDO.pddoOperator_abs_le
#print axioms PeriLean.FFTPDDO.centralDifference_cfl_iff
#print axioms PeriLean.FFTPDDO.centralDifference_cfl_of_pdNorm
#print axioms PeriLean.FFTPDDO.damaged_shapeMatrix_quadForm_le
#print axioms PeriLean.FFTPDDO.truncated_shapeMatrix_quadForm_le
#print axioms PeriLean.FFTPDDO.shapeMatrix_inv_sq_norm_le

-- Arbitrary-Order PDE Equivalence
#print axioms PeriLean.FFTPDDO.fftPddoOperator_eq_direct
#print axioms PeriLean.FFTPDDO.linearPDE_fft_eq_direct
#print axioms PeriLean.FFTPDDO.stationaryPDE_fft_iff_direct
#print axioms PeriLean.FFTPDDO.explicitEulerTraj_fft_eq_direct
#print axioms PeriLean.FFTPDDO.centralDiffTraj_fft_eq_direct
#print axioms PeriLean.FFTPDDO.thetaStep_fft_iff_direct

-- 2D/3D Tensor-Product DFT & FFT-PDDO Equivalence
#print axioms PeriLean.FFTPDDO.idftG_dftG
#print axioms PeriLean.FFTPDDO.dftG_idftG
#print axioms PeriLean.FFTPDDO.dftG_convG
#print axioms PeriLean.FFTPDDO.dftG_reflect_real
#print axioms PeriLean.FFTPDDO.prodPairing_dftG
#print axioms PeriLean.FFTPDDO.prodPairing_idftG
#print axioms PeriLean.FFTPDDO.idft2_dft2
#print axioms PeriLean.FFTPDDO.dft2_idft2
#print axioms PeriLean.FFTPDDO.dft2_swap_order
#print axioms PeriLean.FFTPDDO.dft2_convG
#print axioms PeriLean.FFTPDDO.fft2_momentVector_eq
#print axioms PeriLean.FFTPDDO.fft2_shapeMatrix_eq
#print axioms PeriLean.FFTPDDO.fft2_pddo_exact_equivalence
#print axioms PeriLean.FFTPDDO.idft3_dft3
#print axioms PeriLean.FFTPDDO.dft3_idft3
#print axioms PeriLean.FFTPDDO.dft3_convG
#print axioms PeriLean.FFTPDDO.fft3_momentVector_eq
#print axioms PeriLean.FFTPDDO.fft3_shapeMatrix_eq
#print axioms PeriLean.FFTPDDO.fft3_pddo_exact_equivalence
#print axioms PeriLean.FFTPDDO.multiMonomial_shapeMatrix_eq_conv
#print axioms PeriLean.FFTPDDO.linearPDE2_fft_eq_direct
#print axioms PeriLean.FFTPDDO.linearPDE3_fft_eq_direct
#print axioms PeriLean.FFTPDDO.gridStationaryPDE_fft_iff_direct
#print axioms PeriLean.FFTPDDO.gridExplicitEulerTraj_fft_eq_direct
#print axioms PeriLean.FFTPDDO.gridCentralDiffTraj_fft_eq_direct
#print axioms PeriLean.FFTPDDO.gridThetaStep_fft_iff_direct
-- Fourth-Order (Beam / Plate) CFL Conditions
#print axioms PeriLean.FFTPDDO.fourthOrder_cfl_iff
#print axioms PeriLean.FFTPDDO.leapfrog_charPoly_roots_norm_one
#print axioms PeriLean.FFTPDDO.fourthOrder_cfl_of_pdNorm
#print axioms PeriLean.FFTPDDO.plateBiharmonic_cfl_of_pdNorms
#print axioms PeriLean.FFTPDDO.fourthOrder_cfl_delta_sq_scaling
#print axioms PeriLean.FFTPDDO.leapfrog_discreteEnergy_conserved
#print axioms PeriLean.FFTPDDO.leapfrog_discreteEnergy_nonneg_of_cfl
#print axioms PeriLean.FFTPDDO.leapfrog_velocity_bound_of_cfl
#print axioms PeriLean.FFTPDDO.symm_quadForm_le_rowSum
#print axioms PeriLean.FFTPDDO.leapfrog_cfl_of_rowSum

-- Shape-Matrix Conditioning Bounds Near Boundaries & Crack Tips
#print axioms PeriLean.FFTPDDO.symm_psd_cauchy_schwarz
#print axioms PeriLean.FFTPDDO.symm_psd_mulVec_sq_norm_le
#print axioms PeriLean.FFTPDDO.shapeMatrix_trace_eq
#print axioms PeriLean.FFTPDDO.shapeMatrix_quadForm_le_trace
#print axioms PeriLean.FFTPDDO.damaged_shapeMatrix_coercivity_lower_bound
#print axioms PeriLean.FFTPDDO.damaged_shapeMatrix_spectralBounds
#print axioms PeriLean.FFTPDDO.truncated_shapeMatrix_coercivity_lower_bound
#print axioms PeriLean.FFTPDDO.truncated_shapeMatrix_spectralBounds
#print axioms PeriLean.FFTPDDO.inv_spectralBounds
#print axioms PeriLean.FFTPDDO.linearSystem_relative_error_bound
#print axioms PeriLean.FFTPDDO.linearSystem_relative_error_ratio_le
#print axioms PeriLean.FFTPDDO.pddoOperator_moment_perturbation_bound

-- Woodbury Perturbation Bounds for Accumulated Broken Bonds
#print axioms PeriLean.FFTPDDO.inv_sub_inv_eq
#print axioms PeriLean.FFTPDDO.woodbury_inv_perturbation_bound
#print axioms PeriLean.FFTPDDO.woodbury_pddo_diff_bound
#print axioms PeriLean.FFTPDDO.capacitance_weighted_coercivity
#print axioms PeriLean.FFTPDDO.capacitance_injective_of_energy_lt
#print axioms PeriLean.FFTPDDO.sequential_damagedSystem_shapeMatrix_eq
#print axioms PeriLean.FFTPDDO.sequential_woodbury_inv_eq_single_shot
#print axioms PeriLean.FFTPDDO.accumulated_brokenBondEnergy_union_le
-- Consistency + Stability => Convergence
#print axioms PeriLean.FFTPDDO.pddoOperator_consistency
#print axioms PeriLean.FFTPDDO.pddoOperator_consistency_horizon
#print axioms PeriLean.FFTPDDO.pddoOperator_consistency_rate
#print axioms PeriLean.FFTPDDO.pddoOperator_consistency_grid_rate
#print axioms PeriLean.FFTPDDO.stationaryBVP_error_le
#print axioms PeriLean.FFTPDDO.stationaryBVP_error_rate
#print axioms PeriLean.FFTPDDO.stationaryBVP_converges
#print axioms PeriLean.FFTPDDO.stationaryBVP_fft_error_rate
#print axioms PeriLean.FFTPDDO.stationaryBVP_fft_converges
#print axioms PeriLean.FFTPDDO.discrete_gronwall_sup
#print axioms PeriLean.FFTPDDO.discrete_gronwall_sup_exp
#print axioms PeriLean.FFTPDDO.explicitEuler_stable_of_pdNorm
#print axioms PeriLean.FFTPDDO.explicitEuler_error_le
#print axioms PeriLean.FFTPDDO.explicitEuler_error_rate
#print axioms PeriLean.FFTPDDO.explicitEuler_fft_error_rate
#print axioms PeriLean.FFTPDDO.explicitEuler_fft_converges
#print axioms PeriLean.FFTPDDO.thetaMethod_error_le
#print axioms PeriLean.FFTPDDO.thetaMethod_error_rate
#print axioms PeriLean.FFTPDDO.thetaMethod_fft_error_rate
#print axioms PeriLean.FFTPDDO.thetaMethod_fft_converges

-- Non-Uniform FFT-PDDO (NUFFT) Error Bounds
#print axioms PeriLean.FFTPDDO.nufftCorr_eq_effectiveKernel
#print axioms PeriLean.FFTPDDO.nufftCorr_fft_eq
#print axioms PeriLean.FFTPDDO.perturbed_pddo_error_identity
#print axioms PeriLean.FFTPDDO.perturbed_pddo_error_bound
#print axioms PeriLean.FFTPDDO.effectiveKernel_lipschitz_error
#print axioms PeriLean.FFTPDDO.nufft_pddo_error_bound
#print axioms PeriLean.FFTPDDO.nufft_pddo_exact_of_zero_radius
#print axioms PeriLean.FFTPDDO.effectiveKernel_quadratic_error
#print axioms PeriLean.FFTPDDO.nufft_pddo_quadratic_error_bound
#print axioms PeriLean.FFTPDDO.nufft_shapeMatrix_coercive
#print axioms PeriLean.FFTPDDO.nufft_shapeMatrix_coercive_of_lipschitz
