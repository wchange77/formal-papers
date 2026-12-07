# Designing Capacitated Subnetworks for Shortest Path Routing (`arXiv:2605.06319`)

## Source & Attribution

- **Title**: *Designing Capacitated Subnetworks for Shortest Path Routing*
- **Author(s)**: Markus Chimani, Max Ilsen
- **Copyright**: \Copyright{Markus Chimani and Max Ilsen}
- **Source**: https://arxiv.org/abs/2605.06319 (`arXiv:2605.06319`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes the mathematical definitions, models, algorithmic soundness properties,
and theorems in Sections 1–3 of Markus Chimani and Max Ilsen, *Designing Capacitated Subnetworks
for Shortest Path Routing* (`arXiv:2605.06319`), including **Theorem 1**
(`th:strengthening_inequality`) and **Observation 1**. Section 4 of the paper presents empirical
computational experiments and plots on benchmark networks rather than mathematical theorems, and
is therefore not formalized.

All declarations live in `namespace Papers.arxiv_2605_06319` (exported via
`Papers/arxiv_2605_06319.lean`), reuse canonical `Mathlib` and `TauCeti` graph, walk, flow, and
minimum-cut carriers, and are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Modules and Formalized Results

| Source item (`main.tex`) | Module | Lean declaration(s) |
| :--- | :--- | :--- |
| Networks, subnetworks, SPR, SPND, F-SPND, MCF, TOCA (`L248-285`, `L360-383`) | `Defs.lean` | `CapacitatedNetwork`, `SimplePath`, `PathOrder`, `PathOrder.IsSubpathConsistent`, `PathOrder.IsOneShortest`, `CapacitatedNetwork.IsSPRRoutable`, `CapacitatedNetwork.IsSPNDFeasible`, `CapacitatedNetwork.IsFSPNDFeasible`, `CapacitatedNetwork.IsMCFRoutable`, `CapacitatedNetwork.IsTOCAFeasible`, `CapacitatedNetwork.isMCFRoutable_of_isSPRRoutable` |
| Braess's paradox: deactivating links can restore SPR-routability (`L268-272`) | `IntroResults.lean` | `braessNetwork`, `braessNetwork_not_isSPRRoutable_full`, `braessNetwork_isSPRRoutable_deactivated`, `exists_braess_paradox` |
| Linear gap `n(n - 1)` vs. `n` between F-SPND and SPND (`L276-277`) | `IntroResults.lean` | `completeUnitNetwork`, `allPairsUnitTraffic`, `cycleSubnetwork`, `fspnd_spnd_linear_gap` |
| `MCPS` ILP exactness via max-flow / min-cut (`L300-336`) | `MCPS.lean` | `minCutCap`, `IsMCPSCutFeasible`, `IsMCPSCapPreserving`, `IsMCPSILPFeasible`, `isMCPSCutFeasible_iff_capPreserving`, `isMCPSCutFeasible_iff_exists_flow` |
| Front-cut and back-cut separation (`L337-345`) | `MCPS.lean` | `frontCut`, `frontCut_spec`, `backCut`, `backCut_spec`, `mcps_separation_complete` |
| Cut-perturbation order preservation & fractional counterexample (`L348-349`) | `MCPS.lean` | `perturbCap`, `perturbed_cut_preserves_order`, `perturbed_cut_preserves_order_nat`, `perturbed_cut_fractional_counterexample` |
| Lower-bound fixing & literal-formula counterexample (`L350-355`) | `MCPS.lean` | `mcps_lower_bound_removed_sound`, `mcps_lower_bound_remaining_sound`, `mcps_skip_pair_of_lower_bound`, `mcps_lower_bound_literal_counterexample` |
| `TOCA` and `TOCA+` relation (`L360-383`) | `MCPS.lean` | `isMCPSILPFeasible_of_isTOCAFeasible`, `toca_plus_totalConnections_le_toca` |
| Exact `MSPND` ILP `(4a)`–`(4i)`, implicit `z_P ≤ 1`, automatic binarity of `z`, SPND equivalence (`L386-453`) | `MSPND.lean` | `MSPNDSolution`, `IsMSPNDLPFeasible`, `IsMSPNDILPFeasible`, `z_le_one_of_lpFeasible`, `z_eq_indicator_of_integral_xy`, `isMSPNDILPFeasible_of_lpFeasible_integral_xy`, `exists_ilpFeasible_of_lpFeasible_integral_xy`, `isSPNDFeasible_iff_exists_ilpFeasible` |
| Dual program & eq. `(5)`, weak duality, pricing-plus-`(4d)` optimality, dual arc-cost superset, abort check, pruning, heap-key monotonicity (`L454-545`) | `ColumnGeneration.lean` | `MSPNDDual`, `dualPathLHS`, `IsMSPNDDualFeasible`, `IsRMPPrimalFeasible`, `IsRMPDualFeasible`, `rmp_weak_duality`, `mspnd_weak_duality`, `rmp_optimal_for_full_lp_of_pricing_and_shortest`, `dualPathCost_lt_of_violates_dual5`, `pricing_abort_sound`, `label_pruning_sound`, `labelKey_strict_mono_extend`, `labelKey_target_order_iff` |
| Counterexample to pricing termination without `(4d)` separation (`L459-462`) | `PricingCounterexample.lean` | `CGVertex`, `cgNetwork`, `cgRMPSet`, `cgRMPSol`, `cgRMPDual`, `cgRMPChi_not_isSPRRoutable`, `column_generation_pricing_termination_not_optimal` |
| Subpath strengthening inequalities `(6)` and integer validity (`L550-559`) | `Strengthening.lean` | `SatisfiesSubpathInequalities`, `satisfiesSubpathInequalities_of_ilpFeasible` |
| **Theorem 1**: constraint `(6)` polyhedrally strengthens MSPND even for unit arc lengths (`L611-685`, Fig. 1) | `Strengthening.lean` | `StrengthVertex`, `strengthNetwork`, `strengthILPSol`, `strengthFractionalSol`, `strengthening_inequality_polyhedrally_strengthening` |
| **Observation 1**: single-arc subpath constraints are implied by the original LP for one-shortest arc lengths (`L691-710`) | `Strengthening.lean` | `observation_one_shortest_prefix_implied`, `observation_one_shortest_suffix_implied`, `observation_one_shortest_implied` |

## Formalization Notes

During formalization of the algorithmic prose in Sections 2.1 and 3.1 of `arXiv:2605.06319`,
three small quantitative/formulation nuances were identified. None affect the paper's numbered
results (**Theorem 1** and **Observation 1** both hold verbatim as stated). For each item below,
we include both a compiling counterexample to the literal prose statement and the sharp repaired
theorem, all proved under standard Lean axioms.

1. **Cut-perturbation bound `ε < 1 / |A|` on fractional capacities (`main.tex:348-349`, `arXiv:2605.06319`).**
   Section 2.1 suggests adding `ε < 1 / |A|` to every arc capacity when separating fractional LP
   solutions `(x̂_a)` so that minimum cuts with fewer arcs are preferred without reversing the
   strict ordering of distinct cut capacities. For integer-valued capacities (where any two
   distinct cut capacities differ by at least `Δ = 1`), any `ε < 1 / |A|` indeed preserves strict
   cut-capacity order (`Papers.arxiv_2605_06319.perturbed_cut_preserves_order_nat`), and more
   generally any `0 ≤ ε < Δ / |A|` preserves a strict gap `Δ > 0`
   (`Papers.arxiv_2605_06319.perturbed_cut_preserves_order`). However, on fractional LP
   relaxation values `ecap(a) = ccap(a) · x̂_a`, two distinct cuts can differ by less than `1`,
   allowing `ε < 1 / |A|` to strictly invert their order. This is witnessed on a 4-vertex, 4-arc
   network with `ε = 1/5 < 1/4 = 1/|A|` in
   `Papers.arxiv_2605_06319.perturbed_cut_fractional_counterexample`.

2. **Lower-bound variable fixing formula (`main.tex:351-353`, `arXiv:2605.06319`).**
   Section 2.1 defines `ψ_a` as the maximum number of connections that may be *removed* from arc
   `a` while preserving the `ρ`-scaled `u`–`v` minimum cut, and writes the resulting lower bound
   as `x_a ≥ ψ_a + 1`. Removing `ψ_a` connections from `λ_a` leaves `λ_a - ψ_a` connections, so if
   removing `ψ_a` connections drops the cut below the threshold, every feasible solution must
   satisfy `x_a ≥ λ_a - ψ_a + 1` (`Papers.arxiv_2605_06319.mcps_lower_bound_removed_sound`; if
   `ψ_a` instead denotes the number of *remaining* connections on `a`, then `x_a ≥ ψ_a + 1` holds
   by `Papers.arxiv_2605_06319.mcps_lower_bound_remaining_sound`). On a single-arc network with
   `λ_a = 5`, `ccap = 1`, `ρ = 3/10`, removing `ψ_a = 4` connections leaves capacity `1 < 3/2`,
   while `χ_a = 2` is MCPS-feasible yet violates `χ_a ≥ ψ_a + 1 = 5`
   (`Papers.arxiv_2605_06319.mcps_lower_bound_literal_counterexample`).

3. **Column-generation pricing termination without separating omitted `(4d)` constraints (`main.tex:459-462`, `arXiv:2605.06319`).**
   In Section 3.1, when a path `P ∈ P_{s,t} \ P'_{s,t}` is absent from the restricted master
   problem (RMP), both its variable `z_P` and its shortest-path constraint `(4d)` are absent from
   the RMP (`main.tex:459`). Because the omitted rows `(4d)` can cut off the current RMP solution,
   the absence of any path violating dual constraint `(5)` does not by itself guarantee full-LP
   feasibility or optimality. In `Papers.arxiv_2605_06319.column_generation_pricing_termination_not_optimal`,
   we exhibit a 14-vertex DAG satisfying Standing Assumption 1 (full-network SPR-routability) in
   which `P'_{s,t}` contains all five shortest `s`–`t` paths (`R_0`..`R_4`) plus `P₂` (omitting
   only the 6th shortest path `P₁ = (s → v → t)`), `(cgRMPSol, cgRMPDual)` is primal-dual optimal
   for the RMP with equal objective `4`, and every path in the graph satisfies dual constraint
   `(5)`, yet `cgRMPSol` violates `(4d)` on `P₁`, its integral connection vector is not
   SPR-routable (`Papers.arxiv_2605_06319.cgRMPChi_not_isSPRRoutable`), and every full-LP
   feasible solution has objective at least `5 > 4`. Adding separation of omitted `(4d)`
   constraints restores full-LP feasibility and global optimality
   (`Papers.arxiv_2605_06319.rmp_optimal_for_full_lp_of_pricing_and_shortest`).
