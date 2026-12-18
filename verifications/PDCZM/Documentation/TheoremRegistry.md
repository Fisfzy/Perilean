# PDCZM Theorem Registry

Mapping between the CUF-LW interlayer PD-CZM derivation report (`Documentation/CUF-LW层间PD-CZM理论推导与验收报告.md`) and machine-checked Lean 4 theorems in `verifications/PDCZM`.

| Report Section / Eq. | Lean Module | Lean Theorem | What Is Proved |
|---|---|---|---|
| §0 (0-1)–(0-3) | `ScalarLaw` | `a_lt_b_iff` | Bilinear validity `a < b ↔ N²/(2 K_n) < G_Ic` |
| §0 (0-4)–(0-5) | `ScalarLaw` | `damage_mono`, `delta_dissipation_nonneg` | Damage & cumulative dissipation monotonicity (`ΔQ ≥ 0`) |
| §0 (0-6) | `ScalarLaw` | `hasDerivAt_damage`, `hasDerivAt_dissipation`, `drivingForce_mul_damageDeriv` | Exact derivatives and Clausius-Duhem identity `Y D'(H) = Q'(H)` |
| §0 / C3.2 | `ScalarLaw` | `GIc_mul_damage_sub_dissipation`, `GIc_mul_damage_gt_dissipation` | Exact excess `G_Ic D(H) - Q(H) > 0` for `a < H < b` |
| §0 Brittle | `ScalarLaw` | `N_lt_brittleTraction`, `a_lt_brittleOpening_lt_b` | Ideal brittle peak traction `t_c = √(2 K_n G_Ic) > N` |
| T0 | `ScalarLaw` | `T0_midpoint_values` | Exact midpoint `H = 0.055`: `D = 10/11, t = 5, ψ = 11/80, Q = 1/4` |
| A1 (A1-1) | `NonlocalBond` | `metricMatrix_transpose`, `bondOpeningSq_eq_quadForm`, `bondOpeningSq_pos_of_ne_zero` | `M(β)` symmetry, `h² = zᵀ M z`, positive definiteness for `β > 0` |
| A1 | `NonlocalBond` | `propFactor_bounds` | Proportional-path factor `λ ≤ c_λ ≤ 1` for `β ∈ (0, 1), λ ∈ [0, 1]` |
| A1 / T1 | `NonlocalBond` | `A1_peak_overshoot_counterexample` | Single-end nodal peak strictly exceeds `N` at cross-bond initiation |
| A1 / T1 | `NonlocalBond` | `secondaryStiffness_decomposition` | Exact two-term decomposition of neighbor-damaged secondary stiffness |
| A2 (A2-3) | `NonlocalBond` | `colocated_opening_rigidBody_zero`, `rigidBody_zero_bond_state` | Common rigid-body motion invariance of same-point gaps |
| A2 / T2 | `NonlocalBond` | `A2_crossPoint_diff_refutation` | Cross-point rigid rotation produces spurious damage `D = 10/27 > 0` |
| A2 (A2-2) / T2 | `NonlocalBond` | `T2_closed_branch_KKT`, `T2_detached_branch_KKT`, `T2_fixed_support_nonunique` | Exact unilateral contact KKT (closed/detached) & reaction non-uniqueness |
| A2 (A2-5) / T2 | `NonlocalBond` | `T2_penalty_penetration_and_slope_jump` | Penalty contact penetration `-0.0005` mm and slope jump `2000 ≠ 875` |
| B1 (B1-2) | `EvolutionTangent` | `bondOpeningSq_linear_segment`, `bondOpeningSq_linear_le_max_endpoints`, `bondOpening_linear_le_max_endpoints` | Convexity of `h²` along linear segments & endpoint-maximum theorem |
| B1 | `EvolutionTangent` | `history_subdivision_invariant` | Exact invariance of history update under linear-step subdivision |
| B1 (B1-4) | `EvolutionTangent` | `fixed_damage_energy_balance`, `active_softening_energy_balance`, `hasDerivAt_softening_total_work` | Exact work-energy balance for fixed-damage and active-softening branches |
| T3 | `EvolutionTangent` | `T3_path_dissipation_difference` | Two-path dissipation difference `Q_B - Q_A = 1/90` at `x = 1.2 a` |
| B2 (B2-2) | `EvolutionTangent` | `surfaceForce_net_force_zero`, `surfaceForce_net_moment_zero`, `bondForceZ_swap` | Four-surface self-equilibrium (force & moment) and endpoint-swap equivariance |
| B2 (B2-4)–(B2-6) | `EvolutionTangent` | `tangentZSecant_symm`, `tangentZActive_symm`, `surfaceTangent_symm`, `surfaceTangent_rigidBody_zero` | Tangent symmetry & rigid-body nullspace |
| B2 (B2-5) | `EvolutionTangent` | `tangentZActive_radial`, `tangentZActive_orthogonal`, `hasDerivAt_bondForceZ_active` | Radial negative softening, orthogonal positive stiffness, and exact directional derivative `K_{z,tan} δz` |
| A3 (A3-2) | `GraphArea` | `liveWeight_eq_self_add_cross`, `liveWeight_eq_area_sub_cut`, `liveWeight_univ`, `precrack_energy_deficit` | Cross-boundary half-weight identity `W_live(I) = ∑ A_i - C(I)` & precrack deficit |
| B3 (B3-1) | `GraphArea` | `uniform_opening_exact`, `selfBondOnly_recovers_local`, `intact_elastic_beta_one_eq_local` | Uniform macroscopic fracture energy, self-bond local limit, intact `β = 1` equivalence |
| C2 (C2-1)–(C2-3) | `GraphArea` | `intactNodalForce_eq`, `totalIntactForce_independent_of_nonlocal` | Total intact force `∑ p_i = K_n ∑ A_i g_i` independent of `(β, δ_x, δ_y)` |
| C2 (C2-4)–(C2-6) / T7 | `GraphArea` | `C2_T7_analytic_inversion` | Closed-form analytic inversion of `(1 - β, p_x, p_y)` from `(α_x, α_y, α_xy)` |
| C3.1–C3.5 | `GraphArea` | `C3_1_*` through `C3_5_*` | All five counterexamples (irreversibility, `G_Ic D ≠ Q`, `β = 1` softening, double-charging, sub-threshold neighbor unloading) |
