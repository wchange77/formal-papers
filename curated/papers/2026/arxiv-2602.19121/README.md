# Asymptotic Subspace Consensus in Dynamic Networks

Lean 4 formalization of Matthias Függer and Thomas Nowak, *Asymptotic Subspace Consensus in Dynamic Networks* (`arXiv:2602.19121v1`). Every compiled definition, algorithm, lemma, theorem, and corollary in `main.tex` — including the `((π² + 6) / 6) * n + 1` rooted-to-broadcastable bound (Theorem 1), the impossibility theorem (Theorem 2), the codimension-one convergence and volume contraction rate (Theorem 6), the macro-round and arbitrary-round relayed convergence bounds (Corollary 12), the general `d`-to-`(k - 1)` subspace convergence theorem (Theorem 13), and the complete solvability characterization (Corollary 20) — is formalized in `namespace Papers.arxiv_2602_19121` and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorem axioms.

## Source & Attribution

- **Title**: *Asymptotic Subspace Consensus in Dynamic Networks*
- **Author(s)**: Matthias Függer, Thomas Nowak
- **Copyright**: © M. Függer and T. Nowak
- **Source**: https://arxiv.org/abs/2602.19121v1 (`arXiv:2602.19121v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Libraries Used

- **`Mathlib`**: Euclidean spaces `EuclideanSpace ℝ (Fin d)`, Lebesgue volume (`MeasureTheory.volume`), `EuclideanSpace.volume_ball`, `MeasureTheory.volume_preserving_piFinSuccAbove`, `PiLp.volume_preserving_ofLp`, `convexHull`, `AffineSubspace`, `Submodule.starProjection`, `Orthonormal.exists_orthonormalBasis_extension_of_card_eq`, `Convex.interior_nonempty_iff_affineSpan_eq_top`, `MeasureTheory.Measure.addHaar_affineSubspace`, `IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed`, and `IsCompact.tendsto_subseq`.
- **`TauCeti`**: Brunn–Minkowski inequality `TauCeti.mul_volume_real_rpow_add_mul_volume_real_rpow_le` (`TauCeti.MeasureTheory.Measure.Lebesgue.BrunnMinkowski.Basic`), used to prove concavity of slice radii in the Steiner-type symmetrization argument for Lemma 10 (`lem:contract`).
- **`CslibFrontier`**: König's matching–vertex-cover theorem `Cslib.Algorithms.Lean.MaxFlow.bipartiteMatching_correct` (`CslibFrontier.Algorithms.Lean.MaxFlow.BipartiteMatching`), used to prove the half-integral 2-packing lemma in the unconditional proof of Theorem 1 (`thm:rooted:to:broadcastable`).

## Module Structure

- `Papers/arxiv_2602_19121.lean`: Package entrypoint re-exporting all seven submodules.
- `Papers/arxiv_2602_19121/Model.lean`: Communication graphs (`CommGraph`), `k`-rooted and `k`-broadcastable oblivious message adversaries (`ObliviousAdversary`), synchronous deterministic algorithms (`Algorithm`), asymptotic subspace consensus (`SubspaceAgreement`, `Validity`, `SolvesSubspaceConsensus`), averaging algorithms (`AveragingAlgorithm`, `equalNeighborAlgorithm`), averaging executions (`AveragingExec`), minimum broadcasting weight (`AveragingExec.HasMinBroadcastWeight`), block executions (`AveragingExec.blockExec`), and `R`-round message relaying (`AveragingExec.relayAlgorithm`).
- `Papers/arxiv_2602_19121/RootedToBroadcastable.lean`: Elementary `n ^ (k + 1)` polynomial product bound (`listProd_isKBroadcastable_of_pow_bound`) and unconditional proof of Theorem 1 (`thm:rooted:to:broadcastable`) via `relayPeriod` and weighted backward double-counting (`rangeProd_isKBroadcastable_of_pi_bound`, `listProd_isKBroadcastable_of_pi_bound`).
- `Papers/arxiv_2602_19121/Impossibility.lean`: In-closed vertex subsets and Theorem 2 (`lem:imposs`, `impossibility_not_rooted`).
- `Papers/arxiv_2602_19121/HalfspaceDistance.lean`: Open half-space distance formula (`lem:halfspace:distance:formula`, `setDist_singleton_openHalfspace`) and broadcasting-set attraction (`lem:halfspace:zone`, `halfspace_zone`).
- `Papers/arxiv_2602_19121/Symmetrization.lean`: Concave affine bounds (`lem:concave:line`, `lem:concave:line:zero`) and rotational body volume bounds (`lem:volumes`, `symBody_volumes`).
- `Papers/arxiv_2602_19121/ZeroVolume.lean`: One-round volume contraction (`lem:contract`, `volume_poly_contract`), convex zero-volume hyperplane characterization (`lem:convex:zero:hyperplane`, `convex_volume_zero_iff_subset_hyperplane`), Theorem 6 (`thm:poss`, `solves_codim_one_of_broadcastable`), Corollary 12 (`cor:bound`), and the macro-round boundary witness (`cor_bound_unrounded_counterexample`).
- `Papers/arxiv_2602_19121/SubspaceConvergence.lean`: Value and difference decompositions (`lem:xi_xip`, `lem:differences`), orthogonal projections and thickness (`def:thickness`, `broadcastProj`, `thickness`), accumulation points (`lem:accumulation_point`), Lipschitz continuity (`lem:continuity`), thickness contraction (`lem:Delta-contraction`), Theorem 13 (`thm:solving`, `solves_subspace_consensus_of_broadcastable`), Corollary 20 (`solvable_subspace_consensus_iff_rooted`), and a non-degenerate joint-hypothesis witness (`nonvacuity_subspace_consensus_witness`).

## Source-to-Lean Correspondence

All declarations live in `namespace Papers.arxiv_2602_19121`.

| Source item (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Section 2 computational model (`main.tex:342–412`) | `CommGraph`, `CommGraph.comp`, `CommGraph.IsKRooted`, `CommGraph.IsKBroadcastable`, `ObliviousAdversary`, `Algorithm` | `Model` |
| Elementary polynomial product bound (`main.tex:413–424`) | `listProd_isKBroadcastable_of_pow_bound` | `RootedToBroadcastable` |
| Theorem 1 (`thm:rooted:to:broadcastable`, `main.tex:428–431`) | `relayPeriod`, `relayPeriod_le_pi_bound`, `rangeProd_isKBroadcastable_of_pi_bound`, `listProd_isKBroadcastable_of_pi_bound` | `RootedToBroadcastable` |
| Section 3 problem definition (`main.tex:434–466`) | `setDist`, `ConvergesOnto`, `IsAffineSubspaceDim`, `SubspaceAgreement`, `Validity`, `SolvesSubspaceConsensus` | `Model` |
| Theorem 2 (`lem:imposs`, `main.tex:474–501`) | `not_isKRooted_exists_disjoint_inClosed`, `impossibility_not_rooted` | `Impossibility` |
| Algorithm 1 (`alg:averaging`, `main.tex:516–535`) | `AveragingAlgorithm`, `AveragingAlgorithm.IsAlphaSafe`, `equalNeighborAlgorithm`, `equalNeighborAlgorithm_isAlphaSafe`, `AveragingExec` | `Model` |
| Definition 3 (Minimum broadcasting weight, `main.tex:539–545`) | `AveragingExec.HasMinBroadcastWeight`, `AveragingExec.hasMinBroadcastWeight_of_isAlphaSafe` | `Model` |
| Lemma 4 (`lem:halfspace:distance:formula`, `main.tex:570–618`) | `openHalfspace`, `setDist_singleton_openHalfspace` | `HalfspaceDistance` |
| Lemma 5 (`lem:halfspace:zone`, `main.tex:628–678`) | `halfspace_zone_of_subset`, `halfspace_zone` | `HalfspaceDistance` |
| Theorem 6 (`thm:poss`, `main.tex:687–691`) | `volume_poly_le_of_log_bound`, `poly_converges_onto_hyperplane_of_mbw`, `subspaceConsensus_of_mbw`, `solves_codim_one_of_broadcastable` | `ZeroVolume` |
| Lemma 7 (`lem:concave:line`, `main.tex:722–775`) | `concave_line` | `Symmetrization` |
| Lemma 8 (`lem:concave:line:zero`, `main.tex:780–811`) | `concave_line_zero` | `Symmetrization` |
| Lemma 9 (`lem:volumes`, `main.tex:817–889`) | `symBody`, `symBody_volumes` | `Symmetrization` |
| Lemma 10 (`lem:contract`, `main.tex:899–1036`) | `volume_poly_contract`, `volume_poly_div_contract` | `ZeroVolume` |
| Lemma 11 (`lem:convex:zero:hyperplane`, `main.tex:1041–1072`) | `convex_volume_zero_iff_subset_hyperplane` | `ZeroVolume` |
| Corollary 12 (`cor:bound`, `main.tex:1093–1098`) | `cor_bound_alphaSafe_rooted`, `cor_bound_relayAlgorithm_rooted`, `cor_bound_relayAlgorithm_volume_rate_macro`, `cor_bound_relayAlgorithm_volume_rate` | `ZeroVolume` |
| Theorem 13 (`thm:solving`, `main.tex:1109–1112`) | `poly_converges_onto_subspace_of_mbw`, `subspaceConsensus_k_of_mbw`, `solves_subspace_consensus_of_broadcastable` | `SubspaceConvergence` |
| Lemma 14 (`lem:xi_xip`, `main.tex:1134–1175`) | `val_succ_decomp` | `SubspaceConvergence` |
| Lemma 15 (`lem:differences`, `main.tex:1186–1196`) | `val_succ_sub_decomp` | `SubspaceConvergence` |
| Definition 16 (`def:thickness`, `main.tex:1198–1212`) | `orthoProjections`, `broadcastProj`, `thickness` | `SubspaceConvergence` |
| Lemma 17 (`lem:accumulation_point`, `main.tex:1216–1228`) | `broadcastProj_has_accumulation_point` | `SubspaceConvergence` |
| Lemma 18 (`lem:continuity`, `main.tex:1232–1246`) | `thickness_lipschitz` | `SubspaceConvergence` |
| Lemma 19 (`lem:Delta-contraction`, `main.tex:1249–1368`) | `thickness_one_step_contract`, `thickness_contraction` | `SubspaceConvergence` |
| Corollary 20 (Characterization of Asymptotic Subspace Consensus, `main.tex:1382–1386`) | `solves_subspace_consensus_alphaSafe_rooted`, `solves_subspace_consensus_relayAlgorithm_rooted`, `solves_subspace_consensus_equalNeighbor_rooted`, `solvable_subspace_consensus_iff_rooted` | `SubspaceConvergence` |

## Formalization Notes

1. **Macro-round rounding in Corollary 12 (`cor:bound`, `main.tex:1093–1098`, `arXiv:2602.19121v1`)**:
   In the relayed algorithm (`AveragingExec.relayAlgorithm (relayPeriod n) A`), `R = relayPeriod n` communication rounds are grouped into each macro-round (with `R ≤ ((π² + 6) / 6) * n + 1`), and process values are updated once per completed macro-round.
   - At every macro-round boundary (`relayPeriod n ∣ t`), the literal threshold `t ≥ (((π² + 6) / 6) * n + 1) * α⁻¹ ^ d * log (vol(P(0)) / ε)` holds verbatim: see `Papers.arxiv_2602_19121.cor_bound_relayAlgorithm_volume_rate_macro`.
   - For rounds strictly between macro-round boundaries (in particular, `t < relayPeriod n`), zero averaging updates have yet been applied, so the literal unrounded threshold can be satisfied while `vol(P(t)) = vol(P(0)) > ε`. This is witnessed under standard Lean axioms by `Papers.arxiv_2602_19121.cor_bound_unrounded_counterexample` (with `n = 2`, `d = 1`, `α = 1 / 2`, `t = 1 < relayPeriod 2`).
   - Adding one macro-round period, `t ≥ (((π² + 6) / 6) * n + 1) * (α⁻¹ ^ d * log (vol(P(0)) / ε) + 1)`, gives the sharp volume bound for all `t : ℕ`: see `Papers.arxiv_2602_19121.cor_bound_relayAlgorithm_volume_rate`.

2. **Positivity of `α` in Corollary 12 (`main.tex:1094` vs. `main.tex:533`, `arXiv:2602.19121v1`)**:
   Line 1094 writes `0 ≤ α < 1`, whereas `α`-safe averaging algorithms are defined at `main.tex:533` with `α > 0` (at `α = 0` an algorithm may keep initial values unchanged forever and `α⁻¹ ^ d` in `main.tex:1097` is undefined). Consistent with `main.tex:533`, our formalization assumes `A.IsAlphaSafe α` (which enforces `0 < α`) and applies for all `0 < α ≤ 1`.

3. **Dimension hypothesis `2 ≤ d` in Lemma 9 (`symBody_volumes`, `lem:volumes`, `main.tex:817–889`)**:
   The rotational-body volume equality `Papers.arxiv_2602_19121.symBody_volumes` requires `2 ≤ d` (since `(d - 1)`-dimensional cross-sectional balls degenerate at `d = 1, r = 0`), whereas `Papers.arxiv_2602_19121.integral_concave_left_right`, Lemma 10 (`volume_poly_contract`, `volume_poly_div_contract`), and Theorem 6 (`solves_codim_one_of_broadcastable`, `volume_poly_le_of_log_bound`, `poly_converges_onto_hyperplane_of_mbw`, `subspaceConsensus_of_mbw`) all hold for all `1 ≤ d` (with `d = 1` handled directly).

4. **Non-vacuity witness**:
   `Papers.arxiv_2602_19121.nonvacuity_subspace_consensus_witness` constructs a concrete 3-process, 3-dimensional, 2-broadcastable (and non-1-rooted) oblivious message adversary with affinely independent initial points in `ℝ^3` and the equal-neighbor averaging algorithm (`α = 1 / 3`), jointly witnessing the hypotheses and conclusions of both the possibility and impossibility sides of the main characterization.

## Verification

Build and verify the package with:

```bash
lake build
lake exe module-system Papers.arxiv_2602_19121
lake exe axioms --module Papers.arxiv_2602_19121
lake exe runLinter --no-build
```
