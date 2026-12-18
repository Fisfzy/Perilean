import PDCZM

/-!
This module is an audit entry point. Run
`lake env lean PeriLean/PDCZM/AxiomAudit.lean` to inspect kernel-level
axiom dependencies of the CUF-LW interlayer PD-CZM core theorems.
-/

-- Section 0 & T0: Scalar Bilinear Cohesive Law & Brittle Reference
#print axioms PeriLean.PDCZM.BilinearParams.a_lt_b_iff
#print axioms PeriLean.PDCZM.BilinearParams.damage_mono
#print axioms PeriLean.PDCZM.BilinearParams.delta_dissipation_nonneg
#print axioms PeriLean.PDCZM.BilinearParams.hasDerivAt_damage
#print axioms PeriLean.PDCZM.BilinearParams.hasDerivAt_dissipation
#print axioms PeriLean.PDCZM.BilinearParams.drivingForce_mul_damageDeriv
#print axioms PeriLean.PDCZM.BilinearParams.GIc_mul_damage_sub_dissipation
#print axioms PeriLean.PDCZM.BilinearParams.GIc_mul_damage_gt_dissipation
#print axioms PeriLean.PDCZM.BilinearParams.N_lt_brittleTraction
#print axioms PeriLean.PDCZM.T0_midpoint_values
#print axioms PeriLean.PDCZM.T0_degenerate_GIc

-- Task A1 & T1: Nonlocal Bond Metric, Initiation, Peak Overshoot & Pre-Damage
#print axioms PeriLean.PDCZM.metricMatrix_transpose
#print axioms PeriLean.PDCZM.bondOpeningSq_eq_quadForm
#print axioms PeriLean.PDCZM.bondOpeningSq_pos_of_ne_zero
#print axioms PeriLean.PDCZM.propFactor_bounds
#print axioms PeriLean.PDCZM.A1_peak_overshoot_counterexample
#print axioms PeriLean.PDCZM.secondaryStiffness_decomposition

-- Task A2 & T2: Rigid-Body Invariance, Exact Contact KKT & Penalty Comparison
#print axioms PeriLean.PDCZM.colocated_opening_rigidBody_zero
#print axioms PeriLean.PDCZM.rigidBody_zero_bond_state
#print axioms PeriLean.PDCZM.A2_crossPoint_diff_refutation
#print axioms PeriLean.PDCZM.T2_closed_branch_KKT
#print axioms PeriLean.PDCZM.T2_detached_branch_KKT
#print axioms PeriLean.PDCZM.T2_fixed_support_nonunique
#print axioms PeriLean.PDCZM.T2_fixed_support_F12_nonunique
#print axioms PeriLean.PDCZM.penalty_proj_negative_decouples
#print axioms PeriLean.PDCZM.T2_penaltyEnergyDiff_eq_intact
#print axioms PeriLean.PDCZM.T2_penalty_no_zero_force_penetration
#print axioms PeriLean.PDCZM.T2_penalty_closed_loop_work

-- Task B1 & T3: Irreversible History Evolution & Work-Energy Balance
#print axioms PeriLean.PDCZM.bondOpeningSq_linear_segment
#print axioms PeriLean.PDCZM.bondOpeningSq_linear_le_max_endpoints
#print axioms PeriLean.PDCZM.bondOpening_linear_le_max_endpoints
#print axioms PeriLean.PDCZM.history_subdivision_invariant
#print axioms PeriLean.PDCZM.fixed_damage_energy_balance
#print axioms PeriLean.PDCZM.active_softening_energy_balance
#print axioms PeriLean.PDCZM.hasDerivAt_softening_total_work
#print axioms PeriLean.PDCZM.T3_path_dissipation_difference

-- Task B2: Four-Surface Forces & Consistent Algorithmic Tangent
#print axioms PeriLean.PDCZM.surfaceForce_net_force_zero
#print axioms PeriLean.PDCZM.surfaceForce_net_moment_zero
#print axioms PeriLean.PDCZM.bondForceZ_swap
#print axioms PeriLean.PDCZM.tangentZSecant_symm
#print axioms PeriLean.PDCZM.tangentZActive_symm
#print axioms PeriLean.PDCZM.surfaceTangent_symm
#print axioms PeriLean.PDCZM.surfaceTangent_rigidBody_zero
#print axioms PeriLean.PDCZM.tangentZActive_radial
#print axioms PeriLean.PDCZM.tangentZActive_orthogonal
#print axioms PeriLean.PDCZM.hasDerivAt_bondForceZ_active

-- Task A3: Pre-Crack Cross-Boundary Half-Weight Area Identity
#print axioms PeriLean.PDCZM.NormalizedGraph.liveWeight_eq_self_add_cross
#print axioms PeriLean.PDCZM.NormalizedGraph.liveWeight_eq_area_sub_cut
#print axioms PeriLean.PDCZM.NormalizedGraph.liveWeight_univ
#print axioms PeriLean.PDCZM.NormalizedGraph.precrack_energy_deficit

-- Task B3: Macroscopic Fracture Energy & Local Limit
#print axioms PeriLean.PDCZM.NormalizedGraph.uniform_opening_exact
#print axioms PeriLean.PDCZM.NormalizedGraph.selfBondOnly_recovers_local
#print axioms PeriLean.PDCZM.NormalizedGraph.intact_elastic_beta_one_eq_local

-- Task C2 & T7: Parameter Non-Identifiability & Analytic Inversion
#print axioms PeriLean.PDCZM.NormalizedGraph.intactNodalForce_eq
#print axioms PeriLean.PDCZM.NormalizedGraph.totalIntactForce_independent_of_nonlocal
#print axioms PeriLean.PDCZM.C2_T7_analytic_inversion

-- Task C3: Five Counterexamples (C3.1–C3.5)
#print axioms PeriLean.PDCZM.C3_1_current_opening_violates_irreversibility
#print axioms PeriLean.PDCZM.C3_2_GIc_mul_damage_ne_dissipation
#print axioms PeriLean.PDCZM.C3_3_beta_one_ne_local_in_softening
#print axioms PeriLean.PDCZM.C3_4_double_charging_fracture_energy
#print axioms PeriLean.PDCZM.C3_5_subthreshold_neighbor_unloading

-- 12-Item Rework Theorems & Counterexamples (Items 02, 05–11)
#print axioms PeriLean.PDCZM.T0_unloading_distinction_from_Dh
#print axioms PeriLean.PDCZM.T5_liveBondCount_values
#print axioms PeriLean.PDCZM.varying_weight_energy_creation_counterexample
#print axioms PeriLean.PDCZM.T6_step_dissipation_sum
#print axioms PeriLean.PDCZM.T6_process_zone_necessity_counterexample
#print axioms PeriLean.PDCZM.bondOpening_bracket
#print axioms PeriLean.PDCZM.shrinking_horizon_intact_traction_bound
#print axioms PeriLean.PDCZM.C1_field_not_second_order_counterexample
#print axioms PeriLean.PDCZM.ellipse_euclidean_half_axes
#print axioms PeriLean.PDCZM.T1_simultaneous_event_root
#print axioms PeriLean.PDCZM.T1_peakTraction_deriv_and_opt
#print axioms PeriLean.PDCZM.T1_mixed_BC_comparison
#print axioms PeriLean.PDCZM.C2_T7_feasibility_counterexample
#print axioms PeriLean.PDCZM.L_two_equilibrium_roots_at_F5
#print axioms PeriLean.PDCZM.L_series_spring_stability
