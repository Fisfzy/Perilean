import PeriLean.PDCZM.ScalarLaw
import PeriLean.PDCZM.NonlocalBond
import PeriLean.PDCZM.EvolutionTangent
import PeriLean.PDCZM.GraphArea

/-!
# PDCZM (CUF-LW Interlayer Peridynamic Cohesive Zone Model)

The entry point for the CUF-LW interlayer PD-CZM formal verification package:
- `PeriLean.PDCZM.ScalarLaw`: Bilinear cohesive law admissibility (`b > a ↔ G_Ic > N²/(2 K_n)`),
  damage `D(H)` and cumulative dissipation `Q(H)` monotonicity, exact derivatives,
  thermodynamic Clausius-Duhem dissipation identity `Y D'(H) = Q'(H)`, refutation of
  `G_Ic D = Q`, ideal brittle reference (`h_c, t_c`), and T0 midpoint benchmark.
- `PeriLean.PDCZM.NonlocalBond`: Metric matrix `M(β)` symmetry, positive definiteness,
  proportional-path bounds, initiation/failure event ordering, A1 single-end peak overshoot
  and secondary stiffness decomposition, and A2 common rigid-body invariance, cross-point
  displacement counterexample, exact unilateral contact KKT, fixed-support reaction
  non-uniqueness, and penalty contact penetration/slope jump (T1, T2).
- `PeriLean.PDCZM.EvolutionTangent`: Quadratic linear-segment convexity, endpoint-maximum
  history update theorem, subdivision invariance, exact work-energy balance along fixed-damage
  and active-softening branches, T3 two-path dissipation excess (`Q_B - Q_A = 1/90`),
  four-surface element forces, self-equilibrium, rigid-body nullspace, consistent algorithmic
  tangent symmetry, radial softening and orthogonal positive directions, and exact
  directional derivative verification `d/dε f_z(z + ε δz)|_{ε=0} = K_{z,tan} δz` (B1, B2).
- `PeriLean.PDCZM.GraphArea`: Normalized symmetric bond graphs, A3 cross-boundary half-weight
  area identity `W_live(I) = ∑_{i ∈ I} A_i - C(I)` and precrack energy deficit, B3 uniform
  macroscopic fracture energy normalization, self-bond local limit, and intact `β = 1`
  elastic equivalence, C2 total-force parameter non-identifiability and T7 closed-form
  analytic inversion, and all five counterexamples C3.1–C3.5.
-/
