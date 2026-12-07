# Termination Analysis of Programs with Multiphase Control-Flow

Lean 4 (`v4.36.0`) formalization of *Termination Analysis of Programs with Multiphase Control-Flow*
by Jesús J. Domenech and Samir Genaim (`arXiv:2109.04630`, HCVS 2021, EPTCS 344).

## Source & Attribution

- **Title**: *Termination Analysis of Programs with Multiphase Control-Flow*
- **Author(s)**: Jesús J. Domenech, Samir Genaim
- **Copyright**: Copyright © 2021 Jesús J. Domenech, Samir Genaim (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.04630 (`arXiv:2109.04630`); DOI: https://doi.org/10.4204/EPTCS.344.2
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Libraries Reused

- `Cslib.Foundations.Relation.Termination` (`Relation.Terminating`, `Relation.SN`,
  `Relation.Normal`, `Relation.Terminating.iff_isEmpty_chain`)
- `Cslib.Foundations.Semantics.LTS.Basic` & `Cslib.Foundations.Semantics.LTS.Bisimulation`
  (`Cslib.LTS`, `Cslib.LTS.Terminating`, `Cslib.LTS.IsBisimulation`, `Cslib.LTS.Bisimilarity`)
- `CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas` (`Matrix.not_exists_mulVec_le_iff`)
- `CslibFrontier.Foundations.LinearAlgebra.Matrix.FourierMotzkin`
  (`Matrix.FourierMotzkin.exists_projection`)
- `Mathlib` linear algebra, ordered fields, trigonometry, and finiteness libraries

## Module Structure

All declarations live in `namespace Papers.arxiv_2109_04630` and are re-exported by
`Papers/arxiv_2109_04630.lean`.

| Module | Contents |
| --- | --- |
| `Defs.lean` | Runs, recurrent sets, affine functions, `SLCLoop`, `DispLoop`, `Cslib.LTS` semantics, `IsLRF`, `IsMPhiRF`, `IsNRF`, `IsLLRF`, and foundational termination theorems over ordered fields and `ℤ`. |
| `MultiphaseTheory.lean` | Displacement chains (`DispWitness`), Farkas characterization of depth-`d` MΦRFs (`exists_isMPhiRF_iff_not_dispWitness`), exact depth-`d` MΦRF–NRF equivalence, strict inclusion NRF ⊂ MΦRF, and MΦRF–LLRF equivalence for rational SLC loops. |
| `EliminationAndBounds.lean` | Binomial NRF descent, linear iteration bounds for MΦRFs (`mPhiRF_linear_iteration_bound`), iterative transition elimination (`elimStep`, `elimIter`), polyhedrality via Fourier–Motzkin projection, completeness, and recurrent sets from nonempty fixed points. |
| `BoundedAndDepth.lean` | Bounded rational SLC loop collapse (`bounded_slc_terminating_iff_exists_isLRF`, `bounded_slc_not_terminating_iff_exists_fixpoint`) and the 2-variable 5-constraint `spiralLoop` family (`no_depth_bound_of_vars_and_constraints`). |
| `TransitionSystems.lean` | Polyhedral `TransitionSystem`, per-location/cutset LRF and LLRF termination, finite-CFG SCC decomposition (`ts_terminating_of_scc_cutsetLRF`), `LinearCHC` roundtrip bisimulation, and `IsCFRefinement` soundness (`Cslib.LTS.IsBisimulation` over `ℚ` and `ℤ`). |
| `Examples.lean` | Loop (1), Loop (2) (over `ℤ` and `ℚ`), and non-degenerate joint-hypothesis witnesses. |
| `Phases1.lean` | Figure 1 `phases1` loop, transition systems `𝒯` and `𝒯_pe`, CHC encodings, CFR bisimulation, SCC-LRF termination proof, and Section 3 two-loop analysis. |

## Paper-to-Lean Correspondence

| Paper Reference (`main.tex`, `arXiv:2109.04630`) | Lean Declaration (`Papers.arxiv_2109_04630`) |
| --- | --- |
| Loop (1) (`eq:intro:loop`, L178–181, L346–347) | `loop1`, `loop1LRF`, `loop1_isLRF`, `loop1_terminating`, `loop1_int_terminating`, `loop1_iteration_bound` |
| Loop (2) (`eq:intro:loop_xyz`, L375–381, L400–402) | `loop2`, `loop2_no_isLRF`, `loop2_int_no_isLRF`, `loop2_no_mPhiRF_depth2`, `loop2_int_isMPhiRF_zyx`, `loop2_rat_isNRF`, `loop2_terminating`, `loop2_int_terminating`, `loop2_linear_iteration_bound` |
| Figure 1 `phases1` loop (L222–230, L367–370, L414–418) | `phases1Step`, `phases1_no_isLRF`, `phases1_isLLRF_zy_x`, `phases1_zy_x_not_isMPhiRF`, `phases1_terminating` |
| MΦRF / NRF / LLRF hierarchy (L452–458) | `isNRF_imp_isMPhiRF`, `isMPhiRF_imp_isLLRF`, `exists_isMPhiRF_iff_exists_isNRF`, `exists_isMPhiRF_not_isNRF`, `exists_isMPhiRF_iff_exists_isLLRF` |
| Linear iteration bounds for MΦRFs (L458–459) | `nrf_binomial_descent`, `nrf_step_bound`, `nrf_linear_iteration_bound`, `mPhiRF_linear_iteration_bound` |
| Unbounded depth vs. variables & constraints (L469–475) | `spiralLoop`, `spiralLoop_no_mPhiRF_of_le`, `spiralLoop_exists_mPhiRF`, `no_depth_bound_of_vars_and_constraints` |
| Iterative transition elimination & recurrent sets (L479–506) | `elimStep`, `elimIter`, `mem_elimIter_iff_hasDispChain`, `exists_isMPhiRF_iff_elimIter_empty`, `elimIter_is_polyhedron`, `recurrentSet_of_elimStep_fixed`, `not_terminating_of_elimIter_fixed` |
| Displacement LP characterization of MΦRFs (L518–532) | `SLCLoop.toDisp`, `DispWitness`, `exists_isMPhiRF_iff_not_dispWitness` |
| Bounded rational SLC loops (L534–542) | `recession_eq_zero_of_isBounded`, `bounded_slc_terminating_iff_exists_isLRF`, `bounded_slc_not_terminating_iff_exists_fixpoint`, `bounded_slc_exists_isMPhiRF_iff_exists_isLRF` |
| CFR soundness & CHC partial evaluation (L623–699) | `TransitionSystem`, `LinearCHC`, `tsToCHC_isBisimulation`, `ts_terminating_iff_chc`, `IsCFRefinement.isBisimulation`, `IsCFRefinement.sn_iff`, `IsCFRefinement.int_sn_iff`, `IsCFRefinement.reachable_normal_iff`, `ts_terminating_of_scc_cutsetLRF` |
| Figure 1 `𝒯`, `𝒯_pe`, CHCs & SCC-LRF proof (L237–318, L658–699) | `tsPhases1`, `tsPhases1PE`, `chcPhases1`, `chcPhases1PE`, `tsPhases1_no_isLRF`, `tsPhases1_isCFRefinement`, `tsPhases1PE_terminating`, `tsPhases1_sn_init`, `tsPhases1_int_sn_init` |

## Formalization Notes

1. **Section 3 two-loop guard boundary (`main.tex:593-594`, `arXiv:2109.04630`)**:
   In the informal C snippet illustrating the two-phase rewrite of `phases1`, `main.tex:593-594`
   writes the loop guards as `x >= 0` (`while (x >= 0 and y <= z-1)` and
   `while (x >= 0 and y >= z)`), whereas the source program in Figure 1 (`main.tex:223`), the
   transition systems `𝒯` and `𝒯_pe` (`main.tex:303, 307-309`), and both CHC encodings
   (`main.tex:667, 683-691`) all use the guard `x >= 1`. With the literal `x >= 0` guard, starting
   at integer state `(0, 0, 1)` halts immediately at `(0, 0, 1)` in `phases1`, whereas the literal
   two-loop program transitions to `(-1, 1, 1)` and halts there. We formalize this counterexample
   unconditionally in `Papers.arxiv_2109_04630.phases1TwoLoopLiteral_not_equiv`, and prove that
   with the aligned guard `x >= 1` (`phases1Q5` followed by `phases1Q6`), both loops admit LRFs
   (`phases1Q5_isLRF`, `phases1Q6_isLRF`) and reach the exact same unique final state as `phases1`
   for every integer input (`phases1TwoLoop_int_equiv`).
2. **Loop (2) tuple `⟨z, y, x⟩` over `ℤ` vs. `ℚ` (`main.tex:375-381, 400-402`, `arXiv:2109.04630`)**:
   For Loop (2), the unshifted tuple `⟨z, y, x⟩` is a genuine depth-3 MΦRF over `ℤ` (proved in
   `loop2_int_isMPhiRF_zyx`), because `z < 0` implies `z ≤ -1` and hence `y - y' = -z ≥ 1`. Over
   `ℚ`, however, `z = -1/2 < 0` yields `y - y' = 1/2 < 1`, so `⟨z, y, x⟩` is not a rational MΦRF
   (`loop2_rat_zyx_not_isMPhiRF`); shifting by `+1` yields the depth-3 rational NRF and MΦRF
   `⟨z + 1, y + 1, x⟩` (`loop2_rat_isNRF`, `loop2_rat_isMPhiRF`).
