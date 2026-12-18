# PeriLean — PDCZM

Standalone Lean 4 formal verification package for the **CUF-LW Interlayer Peridynamic Cohesive Zone Model (PD-CZM)** theoretical derivation and audit (Tasks 0, A1–A3, B1–B3, C2–C3, benchmarks T0–T7).

## Toolchain & Dependencies

- Lean: `leanprover/lean4:v4.36.0`
- Mathlib: `v4.36.0` (locked in `lake-manifest.json`)
- Zero `sorry`, zero custom axioms (standard Lean axioms only: `propext`, `Classical.choice`, `Quot.sound`).

## Build & Axiom Audit

```bash
cd verifications/PDCZM
lake exe cache get
lake build
lake env lean PeriLean/PDCZM/AxiomAudit.lean
```

## Independent Python Numerical Verification (T0–T7)

```bash
python3 scripts/verify_cuf_lw_pd_czm.py
```

## Package Layout

- `PeriLean/PDCZM/ScalarLaw.lean`: Bilinear cohesive law admissibility (`b > a`), damage/dissipation monotonicity, Clausius-Duhem identity `Y D'(H) = Q'(H)`, `G_Ic D ≠ Q`, brittle reference, and T0 midpoint values.
- `PeriLean/PDCZM/NonlocalBond.lean`: Metric matrix `M(β)`, proportional-path bounds, A1 peak overshoot & secondary stiffness decomposition, A2 rigid-body invariance, cross-point counterexample, exact contact KKT, fixed-support non-uniqueness (`F_j ∈ [0, 1]` and `F_j = 1.2`), and corrected potential-derived penalty contact (`Jᵀ f_+`, `[0, 1]` subdifferential, zero closed-loop work vs buggy `-0.0005` N·mm).
- `PeriLean/PDCZM/EvolutionTangent.lean`: B1 quadratic segment convexity, endpoint-maximum history update, subdivision invariance, exact work-energy balance, T3 path dissipation difference; B2 four-surface forces, self-equilibrium, consistent algorithmic tangent symmetry, radial/orthogonal eigen-directions, and exact directional derivative `d/dε f_z(z + ε δz)|_{ε=0} = K_{z,tan} δz`.
- `PeriLean/PDCZM/GraphArea.lean`: A3 cross-boundary half-weight area identity & precrack deficit, B3 uniform macroscopic fracture energy & local limit, C2 total-force parameter non-identifiability & T7 closed-form inversion, and all five counterexamples C3.1–C3.5.
- `PeriLean/PDCZM/ReworkAudit.lean`: 12-item rework theorems & counterexamples (T0 unloading distinction, T5 live-bond count `6n + 9(n-1) + 9(n-2)`, varying-weight `+0.004r` energy creation, T6 `β = 0.21` process-zone counterexample, shrinking-horizon `O(ρ)` traction bound & `C¹` order-1.5 counterexample, exact ellipse half-axes, simultaneous event `λ = (1+2√598)/797`, exact peak `λ = 1/15`, mixed-BC B-vs-L comparison, T7 feasibility-domain counterexample, and series-spring stability `k_s = 50` vs `200`).
- `PeriLean/PDCZM/AxiomAudit.lean`: Kernel-level `#print axioms` audit across all core theorems.
- `Documentation/CUF-LW层间PD-CZM理论推导需求与验收任务书.md`: Original specification.
- `Documentation/CUF-LW层间PD-CZM理论推导与验收报告.md`: Original A/B/C derivation & audit report.
- `Documentation/PD-CZM理论推导缺陷与返修任务书.md`: 12-item defect-and-rework specification.
- `Documentation/CUF-LW层间PD-CZM理论推导与验收报告_修订版.md`: Revised derivation & verification report (incorporating Items 01–12).
- `Documentation/PD-CZM理论推导返修逐项答复表_01-12.md`: Item-by-item response table (Items 01–12).
- `Documentation/TheoremRegistry.md`: Mapping from report equations/rework items to Lean 4 theorems.
- `scripts/verify_cuf_lw_pd_czm.py`: Independent T0–T7 & 12-item rework numerical verification script.
