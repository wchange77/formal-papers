module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitor Gelsleichter Probst Curtarelli,
   Stephan Paul, and Anderson Wedderhoff Spengler, "Direction-of-Arrival and Noise Covariance
   Matrix joint estimation for beamforming", arXiv:2511.10639 (v1),
   https://arxiv.org/abs/2511.10639. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2511_10639.VarianceEstimation

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Orthant Boundary Curve Analysis, Active-Set Reduction, and Sharpness Counterexamples

Formalizes Section 3.1.2 and Appendix B of Curtarelli, Paul, and Spengler, *"Direction-of-Arrival
and Noise Covariance Matrix joint estimation for beamforming"* (`arXiv:2511.10639v1`), proved
under standard Lean axioms:

1. **One-dimensional segment curve and boundary minimum theorem**: linear interpolation
   `segmentVariances`, restricted quadratic objective `segmentCost`, vanishing linear slope at
   `unconstrainedVariances` (`segmentCost_eq_quadratic`), strict positive curvature under
   positive-definite `gramMatrix` (`segmentQuadCoeff_pos_of_ne`), and the direct curve proof of
   `constrainedMin_has_zero_entry_of_neg`.
2. **Finite active-set reduction over `16` constraint subsets**: reduced subproblem solver
   `activeSetSolve`, worst-case all-active zero solution `activeSetSolve_univ`, principal-subsystem
   normal equations `gramMatrix_mulVec_activeSetSolve_eq_of_submatrix_posDef`, cardinality
   `fintype_card_finset_sourceTag = 16`, and exhaustive recovery of `constrainedVariances`
   (`exists_subset_activeSetSolve_eq`, `activeSetSolve_eq_constrainedVariances_of_isMin`).
3. **Physical ULA counterexamples**: a coherent DC-bin (`k = 0`) `3`-sensor ULA counterexample
   `exists_singular_gram_interior_minimizer` showing `gramMatrix.PosDef` is essential for the
   boundary theorem, and a positive-definite `3`-sensor ULA counterexample
   `exists_ula3_posDef_positive_unconstrained_active` showing that a strictly positive
   unconstrained variance coordinate can become active at the constrained optimum.

## Main declarations

- `Papers.arxiv_2511_10639.segmentVariances`, `Papers.arxiv_2511_10639.segmentCost`,
  `Papers.arxiv_2511_10639.segmentCost_eq_add_mul_add_sq`,
  `Papers.arxiv_2511_10639.hasDerivAt_segmentCost_zero`,
  `Papers.arxiv_2511_10639.segmentCost_eq_quadratic`,
  `Papers.arxiv_2511_10639.segmentQuadCoeff_pos_of_ne`,
  `Papers.arxiv_2511_10639.segmentCost_lt_one`,
  `Papers.arxiv_2511_10639.constrainedMin_has_zero_entry_of_neg`.
- `Papers.arxiv_2511_10639.activeSetSolve`, `Papers.arxiv_2511_10639.activeSetSolve_univ`,
  `Papers.arxiv_2511_10639.gramMatrix_mulVec_activeSetSolve_eq_of_submatrix_posDef`,
  `Papers.arxiv_2511_10639.fintype_card_finset_sourceTag`,
  `Papers.arxiv_2511_10639.exists_subset_activeSetSolve_eq`,
  `Papers.arxiv_2511_10639.activeSetSolve_eq_constrainedVariances_of_isMin`.
- `Papers.arxiv_2511_10639.exists_singular_gram_interior_minimizer`,
  `Papers.arxiv_2511_10639.exists_ula3_posDef_positive_unconstrained_active`.

## Source correspondence

- `parts/3.DoaEstimation.tex` (`arXiv:2511.10639v1`): active-inactive complementarity discussion
  and Algorithm 1 (`\label{alg:active_inactive_analysis}`, lines 102–121), plus the `2^4 = 16`
  active-set subset bound and worst-case zero solution (lines 123–125).
- `parts/B.Theorems.tex` (`arXiv:2511.10639v1`): segment curve `σ(t)` and restricted quadratic
  cost `J(t)` (lines 8–29), boundary minimum theorem (`\label{thm:constrained_min_boundary}`,
  lines 10–38), and positive-entry subset claim
  (`\label{thm:no-constraints_global_min_positive_values}`, lines 40–46).

## Formalization Notes

- Theorem `\label{thm:constrained_min_boundary}` in `parts/B.Theorems.tex` (`arXiv:2511.10639v1`,
  lines 10–38) requires positive definiteness of `gramMatrix`
  (`exists_singular_gram_interior_minimizer`), and lines 28 & 37 have minor sign/notation typos.
- Theorem `\label{thm:no-constraints_global_min_positive_values}` (`parts/B.Theorems.tex`,
  lines 40–46) and Algorithm 1 (`\label{alg:active_inactive_analysis}`,
  `parts/3.DoaEstimation.tex`, lines 105–121) fail even under positive-definite `gramMatrix` and
  `Ry` (`exists_ula3_posDef_positive_unconstrained_active`); testing all `16` subsets of
  `SourceTag` recovers `constrainedVariances` (`exists_subset_activeSetSolve_eq`). See
  `README.md#formalization-notes`.
-/

public section

open Complex Matrix PaperLib
open scoped BigOperators ComplexOrder Matrix.Norms.Frobenius

namespace Papers.arxiv_2511_10639

/-! ### 1. One-dimensional segment curve and boundary minimum theorem -/

/-- Affine line segment `z ↦ σstar z + (σdag z - σstar z) * t` interpolating from `σstar` at
`t = 0` to `σdag` at `t = 1`. -/
def segmentVariances (σstar σdag : SourceTag → ℝ) (t : ℝ) : SourceTag → ℝ :=
  fun z ↦ σstar z + (σdag z - σstar z) * t

theorem segmentVariances_def (σstar σdag : SourceTag → ℝ) (t : ℝ) :
    segmentVariances σstar σdag t = fun z ↦ σstar z + (σdag z - σstar z) * t := by rfl

@[simp]
theorem segmentVariances_apply (σstar σdag : SourceTag → ℝ) (t : ℝ) (z : SourceTag) :
    segmentVariances σstar σdag t z = σstar z + (σdag z - σstar z) * t := by rfl

@[simp]
theorem segmentVariances_zero (σstar σdag : SourceTag → ℝ) :
    segmentVariances σstar σdag 0 = σstar := by ext z; simp

@[simp]
theorem segmentVariances_one (σstar σdag : SourceTag → ℝ) :
    segmentVariances σstar σdag 1 = σdag := by ext z; simp

/-- Vector-addition decomposition `segmentVariances σstar σdag t = σstar + t • (σdag - σstar)`. -/
theorem segmentVariances_eq_add_smul (σstar σdag : SourceTag → ℝ) (t : ℝ) :
    segmentVariances σstar σdag t = σstar + t • (σdag - σstar) := by ext z; simp [mul_comm]

/-- One-dimensional Frobenius cost `freqCost ... (segmentVariances σstar σdag t)` along the segment
joining `σstar` and `σdag`. -/
noncomputable def segmentCost {M : ℕ} (Ry barRx barRp barRγ barRv : Matrix (Fin M) (Fin M) ℂ)
    (ε : ℝ) (σstar σdag : SourceTag → ℝ) (t : ℝ) : ℝ :=
  freqCost Ry barRx barRp barRγ barRv ε (segmentVariances σstar σdag t)

theorem segmentCost_def {M : ℕ} (Ry barRx barRp barRγ barRv : Matrix (Fin M) (Fin M) ℂ)
    (ε : ℝ) (σstar σdag : SourceTag → ℝ) (t : ℝ) :
    segmentCost Ry barRx barRp barRγ barRv ε σstar σdag t =
      freqCost Ry barRx barRp barRγ barRv ε (segmentVariances σstar σdag t) := by rfl

@[simp]
theorem segmentCost_zero {M : ℕ} (Ry barRx barRp barRγ barRv : Matrix (Fin M) (Fin M) ℂ)
    (ε : ℝ) (σstar σdag : SourceTag → ℝ) :
    segmentCost Ry barRx barRp barRγ barRv ε σstar σdag 0 =
      freqCost Ry barRx barRp barRγ barRv ε σstar := by simp [segmentCost_def]

@[simp]
theorem segmentCost_one {M : ℕ} (Ry barRx barRp barRγ barRv : Matrix (Fin M) (Fin M) ℂ)
    (ε : ℝ) (σstar σdag : SourceTag → ℝ) :
    segmentCost Ry barRx barRp barRγ barRv ε σstar σdag 1 =
      freqCost Ry barRx barRp barRγ barRv ε σdag := by simp [segmentCost_def]

/-- Quadratic polynomial expansion `A * t ^ 2 + B * t + C` of `segmentCost` along any segment from
`σstar` to `σdag`. -/
theorem segmentCost_eq_add_mul_add_sq {M : ℕ}
    (Ry barRx barRp barRγ barRv : Matrix (Fin M) (Fin M) ℂ) (ε : ℝ)
    (σstar σdag : SourceTag → ℝ) (t : ℝ) :
    segmentCost Ry barRx barRp barRγ barRv ε σstar σdag t =
      ‖∑ z : SourceTag,
          ((σdag z - σstar z : ℝ) : ℂ) • sourceMatrices barRx barRp barRγ barRv z‖ ^ 2 * t ^ 2 +
        ((σdag - σstar) ⬝ᵥ
          (gramMatrix barRx barRp barRγ barRv *ᵥ σstar -
            gramRhs Ry barRx barRp barRγ barRv ε)) * t +
        freqCost Ry barRx barRp barRγ barRv ε σstar := by
  rw [segmentCost_def, segmentVariances_eq_add_smul, freqCost_add_eq, smul_dotProduct,
    smul_dotProduct, mulVec_smul, dotProduct_smul, dotProduct_mulVec_gramMatrix_eq]
  simp only [smul_eq_mul, Pi.sub_apply]; ring

/-- Derivative of `segmentCost` at `t = 0`, equal to the directional Gram residual inner product
`(σdag - σstar) ⬝ᵥ (A *ᵥ σstar - q₀)`. -/
theorem hasDerivAt_segmentCost_zero {M : ℕ}
    (Ry barRx barRp barRγ barRv : Matrix (Fin M) (Fin M) ℂ) (ε : ℝ)
    (σstar σdag : SourceTag → ℝ) :
    HasDerivAt (segmentCost Ry barRx barRp barRγ barRv ε σstar σdag)
      ((σdag - σstar) ⬝ᵥ
        (gramMatrix barRx barRp barRγ barRv *ᵥ σstar -
          gramRhs Ry barRx barRp barRγ barRv ε)) 0 := by
  let Acoeff := ‖∑ z : SourceTag,
    ((σdag z - σstar z : ℝ) : ℂ) • sourceMatrices barRx barRp barRγ barRv z‖ ^ 2
  let Bcoeff := (σdag - σstar) ⬝ᵥ
    (gramMatrix barRx barRp barRγ barRv *ᵥ σstar - gramRhs Ry barRx barRp barRγ barRv ε)
  let Ccoeff := freqCost Ry barRx barRp barRγ barRv ε σstar
  have hfun : segmentCost Ry barRx barRp barRγ barRv ε σstar σdag =
      fun t : ℝ ↦ Acoeff * (t * t) + Bcoeff * t + Ccoeff := by
    ext t; rw [segmentCost_eq_add_mul_add_sq]; dsimp only [Acoeff, Bcoeff, Ccoeff]; ring
  rw [hfun]
  have hid : HasDerivAt (fun t : ℝ ↦ t) 1 0 := hasDerivAt_id 0
  have hquad : HasDerivAt (fun t : ℝ ↦ Acoeff * (t * t)) 0 0 := by
    simpa using (hid.mul hid).const_mul Acoeff
  have hlin : HasDerivAt (fun t : ℝ ↦ Bcoeff * t) Bcoeff 0 := by
    simpa using hid.const_mul Bcoeff
  convert (hquad.add hlin).add (hasDerivAt_const (0 : ℝ) Ccoeff) using 1
  ring

/-- Pure quadratic form `J(t) = A * t ^ 2 + J(0)` of `segmentCost` when anchored at
`unconstrainedVariances` under positive-definite `gramMatrix`. -/
theorem segmentCost_eq_quadratic {M : ℕ}
    {Ry barRx barRp barRγ barRv : Matrix (Fin M) (Fin M) ℂ}
    (hA : (gramMatrix barRx barRp barRγ barRv).PosDef) (ε : ℝ)
    (σdag : SourceTag → ℝ) (t : ℝ) :
    segmentCost Ry barRx barRp barRγ barRv ε
        (unconstrainedVariances Ry barRx barRp barRγ barRv ε) σdag t =
      ‖∑ z : SourceTag,
          ((σdag z -
              unconstrainedVariances Ry barRx barRp barRγ barRv ε z : ℝ) : ℂ) •
            sourceMatrices barRx barRp barRγ barRv z‖ ^ 2 * t ^ 2 +
        freqCost Ry barRx barRp barRγ barRv ε
          (unconstrainedVariances Ry barRx barRp barRγ barRv ε) := by
  rw [segmentCost_eq_add_mul_add_sq, gramMatrix_mulVec_unconstrainedVariances hA ε, sub_self,
    dotProduct_zero, zero_mul, add_zero]

/-- Strict positivity of the quadratic coefficient of `segmentCost` whenever `gramMatrix` is
positive definite and `σdag ≠ σstar`. -/
theorem segmentQuadCoeff_pos_of_ne {M : ℕ}
    {barRx barRp barRγ barRv : Matrix (Fin M) (Fin M) ℂ}
    (hA : (gramMatrix barRx barRp barRγ barRv).PosDef)
    {σstar σdag : SourceTag → ℝ} (hne : σdag ≠ σstar) :
    0 < ‖∑ z : SourceTag,
      ((σdag z - σstar z : ℝ) : ℂ) • sourceMatrices barRx barRp barRγ barRv z‖ ^ 2 := by
  refine sq_pos_of_pos (norm_pos_iff.mpr fun hsum ↦ hne (sub_eq_zero.mp ?_))
  exact (posDef_gramMatrix_iff barRx barRp barRγ barRv).mp hA (σdag - σstar) hsum

/-- Strict monotonicity of `segmentCost` on `[0, ∞)` when anchored at `unconstrainedVariances` with
`σdag ≠ unconstrainedVariances` and positive-definite `gramMatrix`. -/
theorem segmentCost_lt_of_lt {M : ℕ}
    {Ry barRx barRp barRγ barRv : Matrix (Fin M) (Fin M) ℂ}
    (hA : (gramMatrix barRx barRp barRγ barRv).PosDef) (ε : ℝ)
    {σdag : SourceTag → ℝ}
    (hne : σdag ≠ unconstrainedVariances Ry barRx barRp barRγ barRv ε)
    {t' t : ℝ} (ht' : 0 ≤ t') (hlt : t' < t) :
    segmentCost Ry barRx barRp barRγ barRv ε
        (unconstrainedVariances Ry barRx barRp barRγ barRv ε) σdag t' <
      segmentCost Ry barRx barRp barRγ barRv ε
        (unconstrainedVariances Ry barRx barRp barRγ barRv ε) σdag t := by
  rw [segmentCost_eq_quadratic hA ε σdag t', segmentCost_eq_quadratic hA ε σdag t]
  have hApos := segmentQuadCoeff_pos_of_ne hA hne
  have hsq : t' ^ 2 < t ^ 2 := by nlinarith
  nlinarith

/-- For every `t' ∈ [0, 1)`, `segmentCost` at `t'` is strictly smaller than at `t = 1` whenever
`gramMatrix` is positive definite and `σdag ≠ unconstrainedVariances`. -/
theorem segmentCost_lt_one {M : ℕ}
    {Ry barRx barRp barRγ barRv : Matrix (Fin M) (Fin M) ℂ}
    (hA : (gramMatrix barRx barRp barRγ barRv).PosDef) (ε : ℝ)
    {σdag : SourceTag → ℝ}
    (hne : σdag ≠ unconstrainedVariances Ry barRx barRp barRγ barRv ε)
    {t' : ℝ} (ht'0 : 0 ≤ t') (ht'1 : t' < 1) :
    segmentCost Ry barRx barRp barRγ barRv ε
        (unconstrainedVariances Ry barRx barRp barRγ barRv ε) σdag t' <
      segmentCost Ry barRx barRp barRγ barRv ε
        (unconstrainedVariances Ry barRx barRp barRγ barRv ε) σdag 1 := by
  exact segmentCost_lt_of_lt hA ε hne ht'0 ht'1

/-- Feasibility threshold along the segment from `σstar` (having at least one negative entry) to a
strictly positive `σdag`: there exists `t' ∈ (0, 1)` such that `segmentVariances σstar σdag t` is
coordinatewise nonnegative for every `t ∈ [t', 1]`. -/
theorem exists_threshold_segmentVariances_nonneg {σstar σdag : SourceTag → ℝ}
    (hneg : ∃ z, σstar z < 0) (hpos : ∀ z, 0 < σdag z) :
    ∃ t' : ℝ, 0 < t' ∧ t' < 1 ∧
      ∀ t : ℝ, t' ≤ t → t ≤ 1 → ∀ z : SourceTag, 0 ≤ segmentVariances σstar σdag t z := by
  let tz : SourceTag → ℝ := fun z ↦
    if σstar z < 0 then (-σstar z) / (σdag z - σstar z) else 0
  have huniv : (Finset.univ : Finset SourceTag).Nonempty := ⟨.desired, Finset.mem_univ _⟩
  let t' : ℝ := Finset.univ.sup' huniv tz
  obtain ⟨z₀, hz₀⟩ := hneg
  have hpos_t' : 0 < t' := by
    have htz₀ : 0 < tz z₀ := by
      simp only [tz, hz₀, ↓reduceIte]
      exact div_pos (neg_pos.mpr hz₀) (by linarith [hpos z₀])
    exact lt_of_lt_of_le htz₀ (Finset.le_sup' tz (Finset.mem_univ z₀))
  have hlt_one : t' < 1 := by
    rw [Finset.sup'_lt_iff]
    intro z _; simp only [tz]
    split_ifs with hz
    · rw [div_lt_one (by linarith [hpos z])]; linarith [hpos z]
    · exact zero_lt_one
  refine ⟨t', hpos_t', hlt_one, fun t ht_lo ht_hi z ↦ ?_⟩
  rw [segmentVariances_apply]
  by_cases hz : σstar z < 0
  · have htz_le : tz z ≤ t := le_trans (Finset.le_sup' tz (Finset.mem_univ z)) ht_lo
    simp only [tz, hz, ↓reduceIte] at htz_le
    have hmul := (div_le_iff₀ (by linarith [hpos z] : 0 < σdag z - σstar z)).mp htz_le
    linarith
  · rw [show σstar z + (σdag z - σstar z) * t = (1 - t) * σstar z + t * σdag z by ring]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht_hi) (not_lt.mp hz))
      (mul_nonneg (le_trans hpos_t'.le ht_lo) (hpos z).le)

/-- Boundary minimum theorem: when `gramMatrix` is positive definite and `unconstrainedVariances`
has at least one negative coordinate, `constrainedVariances` has at least one zero coordinate
(proved directly via the one-dimensional quadratic curve `segmentCost`). -/
theorem constrainedMin_has_zero_entry_of_neg {M : ℕ}
    {Ry barRx barRp barRγ barRv : Matrix (Fin M) (Fin M) ℂ}
    (hA : (gramMatrix barRx barRp barRγ barRv).PosDef) (ε : ℝ)
    (hneg : ∃ z, unconstrainedVariances Ry barRx barRp barRγ barRv ε z < 0) :
    ∃ z, constrainedVariances Ry barRx barRp barRγ barRv ε z = 0 := by
  set σstar := unconstrainedVariances Ry barRx barRp barRγ barRv ε
  set σdag := constrainedVariances Ry barRx barRp barRγ barRv ε
  obtain ⟨hfeas, hmin⟩ := isMinOn_nonneg_constrainedVariances hA ε
  by_contra hno_zero
  push Not at hno_zero
  have hpos : ∀ z : SourceTag, 0 < σdag z := fun z ↦
    lt_of_le_of_ne (hfeas z) (hno_zero z).symm
  have hne : σdag ≠ σstar := fun heq ↦ by
    obtain ⟨z₀, hz₀⟩ := hneg; have hpos₀ := hpos z₀; rw [heq] at hpos₀; linarith
  obtain ⟨t', ht'_pos, ht'_lt_one, hseg_nonneg⟩ :=
    exists_threshold_segmentVariances_nonneg hneg hpos
  have hlt := segmentCost_lt_one hA ε hne ht'_pos.le ht'_lt_one
  rw [segmentCost_def, segmentCost_one] at hlt
  linarith [hmin (segmentVariances σstar σdag t') (hseg_nonneg t' le_rfl ht'_lt_one.le)]

/-! ### 2. Exhaustive `16`-subset active-set reduction -/

/-- Candidate variance vector for an active constraint set `C : Finset SourceTag`: sets `σ z = 0`
for `z ∈ C` and solves the principal Gram subsystem on the inactive complement `Cᶜ`. -/
noncomputable def activeSetSolve {M : ℕ}
    (Ry barRx barRp barRγ barRv : Matrix (Fin M) (Fin M) ℂ) (ε : ℝ)
    (C : Finset SourceTag) : SourceTag → ℝ :=
  let A := gramMatrix barRx barRp barRγ barRv
  let q := gramRhs Ry barRx barRp barRγ barRv ε
  let A_II := A.submatrix (↑· : ↥Cᶜ → SourceTag) (↑· : ↥Cᶜ → SourceTag)
  let sol_I := A_II⁻¹ *ᵥ (q ∘ (↑· : ↥Cᶜ → SourceTag))
  fun z ↦ if hz : z ∈ Cᶜ then sol_I ⟨z, hz⟩ else 0

theorem activeSetSolve_def {M : ℕ}
    (Ry barRx barRp barRγ barRv : Matrix (Fin M) (Fin M) ℂ) (ε : ℝ)
    (C : Finset SourceTag) (z : SourceTag) :
    activeSetSolve Ry barRx barRp barRγ barRv ε C z =
      if hz : z ∈ Cᶜ then
        (((gramMatrix barRx barRp barRγ barRv).submatrix
          (↑· : ↥Cᶜ → SourceTag) (↑· : ↥Cᶜ → SourceTag))⁻¹ *ᵥ
          (gramRhs Ry barRx barRp barRγ barRv ε ∘ (↑· : ↥Cᶜ → SourceTag))) ⟨z, hz⟩
      else 0 := by rfl

/-- Every coordinate in the active set `C` is set to zero by `activeSetSolve`. -/
theorem activeSetSolve_eq_zero_of_mem {M : ℕ}
    (Ry barRx barRp barRγ barRv : Matrix (Fin M) (Fin M) ℂ) (ε : ℝ)
    {C : Finset SourceTag} {z : SourceTag} (hz : z ∈ C) :
    activeSetSolve Ry barRx barRp barRγ barRv ε C z = 0 := by
  simp [activeSetSolve_def, Finset.notMem_compl.mpr hz]

/-- When all four constraints are active (`C = Finset.univ`), `activeSetSolve` returns `0`. -/
@[simp]
theorem activeSetSolve_univ {M : ℕ}
    (Ry barRx barRp barRγ barRv : Matrix (Fin M) (Fin M) ℂ) (ε : ℝ) :
    activeSetSolve Ry barRx barRp barRγ barRv ε Finset.univ = 0 := by
  ext z; exact activeSetSolve_eq_zero_of_mem Ry barRx barRp barRγ barRv ε (Finset.mem_univ z)

/-- Whenever the inactive principal Gram submatrix on `Cᶜ` is positive definite (without requiring
full-matrix positive definiteness), `activeSetSolve` satisfies the exact Gram normal equation on
every inactive coordinate `z ∉ C`. -/
theorem gramMatrix_mulVec_activeSetSolve_eq_of_submatrix_posDef {M : ℕ}
    (Ry : Matrix (Fin M) (Fin M) ℂ) {barRx barRp barRγ barRv : Matrix (Fin M) (Fin M) ℂ}
    {C : Finset SourceTag}
    (hA_II : ((gramMatrix barRx barRp barRγ barRv).submatrix
      (↑· : ↥Cᶜ → SourceTag) (↑· : ↥Cᶜ → SourceTag)).PosDef)
    (ε : ℝ) {z : SourceTag} (hz : z ∉ C) :
    (gramMatrix barRx barRp barRγ barRv *ᵥ
        activeSetSolve Ry barRx barRp barRγ barRv ε C) z =
      gramRhs Ry barRx barRp barRγ barRv ε z := by
  let A := gramMatrix barRx barRp barRγ barRv
  let q := gramRhs Ry barRx barRp barRγ barRv ε
  let sol := activeSetSolve Ry barRx barRp barRγ barRv ε C
  let A_II := A.submatrix (↑· : ↥Cᶜ → SourceTag) (↑· : ↥Cᶜ → SourceTag)
  have hA_II' : A_II.PosDef := hA_II
  let _ := hA_II'.isUnit.invertible
  have hz_compl : z ∈ Cᶜ := Finset.mem_compl.mpr hz
  have hcomp : sol ∘ (↑· : ↥Cᶜ → SourceTag) = A_II⁻¹ *ᵥ (q ∘ (↑· : ↥Cᶜ → SourceTag)) := by
    ext j; simp [sol, activeSetSolve_def, j.2, A_II, A, q]
  have hblock : (A_II *ᵥ (sol ∘ (↑· : ↥Cᶜ → SourceTag))) ⟨z, hz_compl⟩ = q z := by
    rw [hcomp, mulVec_mulVec, mul_inv_of_invertible, one_mulVec]; rfl
  have hsum : (∑ j : ↥Cᶜ, A z j.1 * sol j.1) = ∑ j : SourceTag, A z j * sol j := by
    calc (∑ j : ↥Cᶜ, A z j.1 * sol j.1)
        = ∑ j ∈ Cᶜ, A z j * sol j := Finset.sum_coe_sort Cᶜ (fun j ↦ A z j * sol j)
      _ = (∑ j ∈ C, A z j * sol j) + ∑ j ∈ Cᶜ, A z j * sol j := by
          have hC0 : ∑ j ∈ C, A z j * sol j = 0 := Finset.sum_eq_zero fun j hj ↦ by
            simp [sol, activeSetSolve_eq_zero_of_mem Ry barRx barRp barRγ barRv ε hj]
          rw [hC0, zero_add]
      _ = ∑ j : SourceTag, A z j * sol j := Finset.sum_add_sum_compl C _
  dsimp only [A_II, mulVec, dotProduct, submatrix_apply, Function.comp_apply] at hblock
  exact hsum.symm.trans hblock

/-- On every inactive coordinate `z ∉ C`, `activeSetSolve` satisfies the exact Gram normal equation
`(A *ᵥ activeSetSolve ... C) z = q₀ z`. -/
theorem gramMatrix_mulVec_activeSetSolve_eq_of_notMem {M : ℕ}
    (Ry : Matrix (Fin M) (Fin M) ℂ) {barRx barRp barRγ barRv : Matrix (Fin M) (Fin M) ℂ}
    (hA : (gramMatrix barRx barRp barRγ barRv).PosDef) (ε : ℝ)
    {C : Finset SourceTag} {z : SourceTag} (hz : z ∉ C) :
    (gramMatrix barRx barRp barRγ barRv *ᵥ
        activeSetSolve Ry barRx barRp barRγ barRv ε C) z =
      gramRhs Ry barRx barRp barRγ barRv ε z :=
  gramMatrix_mulVec_activeSetSolve_eq_of_submatrix_posDef Ry
    (OrthantQuadraticProgram.posDef_submatrix_coe hA Cᶜ) ε hz

/-- There are `2 ^ 4 = 16` active-inactive constraint subsets of `SourceTag`. -/
theorem fintype_card_finset_sourceTag : Fintype.card (Finset SourceTag) = 16 := by simp

/-- Whenever `gramMatrix` is positive definite, `constrainedVariances` equals `activeSetSolve` on
some active subset `C : Finset SourceTag`. -/
theorem exists_subset_activeSetSolve_eq {M : ℕ}
    {Ry barRx barRp barRγ barRv : Matrix (Fin M) (Fin M) ℂ}
    (hA : (gramMatrix barRx barRp barRγ barRv).PosDef) (ε : ℝ) :
    ∃ C : Finset SourceTag,
      activeSetSolve Ry barRx barRp barRγ barRv ε C =
        constrainedVariances Ry barRx barRp barRγ barRv ε := by
  set A := gramMatrix barRx barRp barRγ barRv
  set q := gramRhs Ry barRx barRp barRγ barRv ε
  set σdag := constrainedVariances Ry barRx barRp barRγ barRv ε
  set C : Finset SourceTag := Finset.univ.filter fun z ↦ σdag z = 0
  have hkkt := (eq_constrainedVariances_iff_kkt hA ε σdag).mp rfl
  refine ⟨C, sub_eq_zero.mp ((OrthantQuadraticProgram.quadForm_eq_zero_iff_of_posDef hA).mp ?_)⟩
  set sol := activeSetSolve Ry barRx barRp barRγ barRv ε C
  rw [OrthantQuadraticProgram.quadForm_apply, dotProduct]
  refine Finset.sum_eq_zero fun z _ ↦ ?_
  by_cases hz : z ∈ C
  · have hσ0 : σdag z = 0 := (Finset.mem_filter.mp hz).2
    have hs0 : sol z = 0 := activeSetSolve_eq_zero_of_mem Ry barRx barRp barRγ barRv ε hz
    simp [hs0, hσ0]
  · have hσ_ne : σdag z ≠ 0 := by simpa [C] using hz
    have hAq : (A *ᵥ σdag) z = q z :=
      sub_eq_zero.mp ((mul_eq_zero.mp (hkkt.2.2 z)).resolve_left hσ_ne)
    have hAs : (A *ᵥ sol) z = q z := gramMatrix_mulVec_activeSetSolve_eq_of_notMem Ry hA ε hz
    rw [mulVec_sub, Pi.sub_apply, Pi.sub_apply, hAs, hAq, sub_self, mul_zero]

/-- Any nonnegative `activeSetSolve` candidate minimizing `freqCost` across all nonnegative
`activeSetSolve` candidates among the `16` subsets of `SourceTag` equals `constrainedVariances`. -/
theorem activeSetSolve_eq_constrainedVariances_of_isMin {M : ℕ}
    {Ry barRx barRp barRγ barRv : Matrix (Fin M) (Fin M) ℂ}
    (hA : (gramMatrix barRx barRp barRγ barRv).PosDef) (ε : ℝ) {C : Finset SourceTag}
    (hfeas : ∀ z, 0 ≤ activeSetSolve Ry barRx barRp barRγ barRv ε C z)
    (hmin : ∀ D : Finset SourceTag,
      (∀ z, 0 ≤ activeSetSolve Ry barRx barRp barRγ barRv ε D z) →
      freqCost Ry barRx barRp barRγ barRv ε (activeSetSolve Ry barRx barRp barRγ barRv ε C) ≤
        freqCost Ry barRx barRp barRγ barRv ε (activeSetSolve Ry barRx barRp barRγ barRv ε D)) :
    activeSetSolve Ry barRx barRp barRγ barRv ε C =
      constrainedVariances Ry barRx barRp barRγ barRv ε := by
  obtain ⟨C₀, hC₀_eq⟩ := exists_subset_activeSetSolve_eq hA ε
  obtain ⟨hfeas_dag, hmin_dag⟩ := isMinOn_nonneg_constrainedVariances hA ε
  refine eq_constrainedVariances_of_isMinOn hA ε hfeas fun τ hτ ↦ ?_
  have hC₀_feas : ∀ z, 0 ≤ activeSetSolve Ry barRx barRp barRγ barRv ε C₀ z := by
    rw [hC₀_eq]; exact hfeas_dag
  exact (hmin C₀ hC₀_feas).trans (by rw [hC₀_eq]; exact hmin_dag τ hτ)

/-! ### 3. Physical ULA counterexamples -/

/-- Coherent DC-bin (`k = 0`) counterexample on `ula3Array 1` with distinct arrival azimuths
`0 ≠ π / 2`, positive regularization `ε = 1 > 0`, and positive-definite `Ry`: because `gramMatrix`
is singular at `k = 0`, an unconstrained global minimizer `σstar = (-1, 3, 1, 1)` has a negative
entry while the strictly positive interior point `σdag = (1, 1, 1, 1)` also attains global minimum
cost `0`. -/
theorem exists_singular_gram_interior_minimizer :
    ∃ (Ry barRx barRp barRγ barRv : Matrix (Fin 3) (Fin 3) ℂ) (ε : ℝ)
      (σstar σdag : SourceTag → ℝ),
      (0 : ℝ) ≠ Real.pi / 2 ∧
      barRx = outerSelf (binSteeringVec (ula3Array 1) 0 16000 64 343 0 0) ∧
      barRp = outerSelf (binSteeringVec (ula3Array 1) 0 16000 64 343 (Real.pi / 2) 0) ∧
      barRγ = sphericalIsotropicCov (ula3Array 1) (waveNumberBin 0 16000 64 343) ∧
      barRv = 1 ∧ 0 < ε ∧
      Ry = modeledCM barRx barRp barRγ 1 1 1 1 ε ∧
      barRx.PosSemidef ∧ barRp.PosSemidef ∧ barRγ.PosSemidef ∧ barRv.PosSemidef ∧
      Ry.PosDef ∧ ¬ (gramMatrix barRx barRp barRγ barRv).PosDef ∧
      (∀ τ : SourceTag → ℝ, freqCost Ry barRx barRp barRγ barRv ε σstar ≤
        freqCost Ry barRx barRp barRγ barRv ε τ) ∧
      (∃ z, σstar z < 0) ∧ (∀ z, 0 < σdag z) ∧
      (∀ τ : SourceTag → ℝ, freqCost Ry barRx barRp barRγ barRv ε σdag ≤
        freqCost Ry barRx barRp barRγ barRv ε τ) := by
  let barRx := outerSelf (binSteeringVec (ula3Array 1) 0 16000 64 343 0 0)
  let barRp := outerSelf (binSteeringVec (ula3Array 1) 0 16000 64 343 (Real.pi / 2) 0)
  let barRγ := sphericalIsotropicCov (ula3Array 1) (waveNumberBin 0 16000 64 343)
  let barRv : Matrix (Fin 3) (Fin 3) ℂ := 1
  let ε : ℝ := 1
  let Ry := modeledCM barRx barRp barRγ 1 1 1 1 ε
  let σstar : SourceTag → ℝ := fun
    | .desired => -1 | .interferer => 3 | .isotropic => 1 | .white => 1
  let σdag : SourceTag → ℝ := fun _ ↦ 1
  have hRx_eq_Rp : barRx = barRp := by simp [barRx, barRp]
  have hRγ_psd : barRγ.PosSemidef := by
    rw [show barRγ = outerSelf (fun _ : Fin 3 ↦ (1 : ℂ)) by simp [barRγ]]
    exact posSemidef_outerSelf _
  have hRy_pd : Ry.PosDef := by
    have hRy_eq : Ry = (barRx + barRp + barRγ + 1) + (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
      simp only [Ry, modeledCM_def, modeledNCM_def, modeledNCMWith_def, ε, Complex.ofReal_one,
        one_smul]; abel
    rw [hRy_eq]
    exact Matrix.PosDef.posSemidef_add
      ((((posSemidef_outerSelf _).add (posSemidef_outerSelf _)).add hRγ_psd).add
        Matrix.PosSemidef.one) Matrix.PosDef.one
  refine ⟨Ry, barRx, barRp, barRγ, barRv, ε, σstar, σdag, (div_pos Real.pi_pos two_pos).ne,
    rfl, rfl, rfl, rfl, zero_lt_one, rfl, posSemidef_outerSelf _, posSemidef_outerSelf _,
    hRγ_psd, Matrix.PosSemidef.one, hRy_pd, ?_, ?_, ⟨.desired, by simp [σstar]⟩,
    fun _ ↦ zero_lt_one, ?_⟩
  · rw [posDef_gramMatrix_iff]; intro hli
    let x : SourceTag → ℝ := fun
      | .desired => 1 | .interferer => -1 | .isotropic => 0 | .white => 0
    have h0 : ∑ z : SourceTag, (x z : ℂ) • sourceMatrices barRx barRp barRγ barRv z = 0 := by
      rw [sum_sourceTag]; simp [x, hRx_eq_Rp]
    have hx0 := congrFun (hli x h0) .desired; simp [x] at hx0
  · intro τ
    have hres : modelResidual Ry barRx barRp barRγ barRv ε σstar = 0 := by
      rw [modelResidual_eq_modeledCMWith_sub]
      simp only [barRv, modeledCMWith_one, Ry, modeledCM_def, modeledNCM_def, modeledNCMWith_def,
        σstar, hRx_eq_Rp]
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.zero_apply]; push_cast; ring
    rw [freqCost_def, hres, norm_zero, zero_pow (by norm_num : 2 ≠ 0)]
    exact freqCost_nonneg _ _ _ _ _ _ _
  · intro τ
    have hres : modelResidual Ry barRx barRp barRγ barRv ε σdag = 0 := by
      rw [modelResidual_eq_modeledCMWith_sub]; simp [barRv, Ry, σdag]
    rw [freqCost_def, hres, norm_zero, zero_pow (by norm_num : 2 ≠ 0)]
    exact freqCost_nonneg _ _ _ _ _ _ _

/-! ### 4. Positive-definite `3`-sensor ULA counterexample for active positive coordinates -/

private lemma ula3Array_dist (i j : Fin 3) :
    ‖(ula3Array 1).euclideanPos i - (ula3Array 1).euclideanPos j‖ = |(i : ℝ) - (j : ℝ)| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, SensorArray.euclideanPos_def,
    SphericalCoord.toEuclideanPos_zero, ula3Array_sensors, Real.cos_zero, mul_one, mul_zero,
    SphericalCoord.toEuclideanPos_one, Real.sin_zero, sub_self,
    zero_pow (by norm_num : 2 ≠ 0), SphericalCoord.toEuclideanPos_two, add_zero]
  exact Real.sqrt_sq_eq_abs _

private lemma ula3_barRγ_eval :
    sphericalIsotropicCov (ula3Array 1) (Real.pi / 2) =
      Matrix.of ![![1, ((2 / Real.pi : ℝ) : ℂ), 0],
        ![((2 / Real.pi : ℝ) : ℂ), 1, ((2 / Real.pi : ℝ) : ℂ)],
        ![0, ((2 / Real.pi : ℝ) : ℂ), 1]] := by
  ext i j
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hs1 : Real.sinc (Real.pi / 2) = 2 / Real.pi := by
    rw [Real.sinc_of_ne_zero (div_ne_zero hpi_ne (by norm_num)), Real.sin_pi_div_two]; field_simp
  have hs2 : Real.sinc Real.pi = 0 := by
    rw [Real.sinc_of_ne_zero hpi_ne, Real.sin_pi, zero_div]
  fin_cases i <;> fin_cases j <;>
    simp only [sphericalIsotropicCov_def, ula3Array_dist, Matrix.of_apply] <;>
    norm_num [abs_of_neg, abs_of_pos, hs1, hs2]

private lemma ula3_barRx_eval :
    outerSelf (steeringVec (ula3Array 1) (Real.pi / 2) (Real.pi / 2) 0) =
      Matrix.of ![![1, 1, 1], ![1, 1, 1], ![1, 1, 1]] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [outerSelf_apply, steeringVec_def, ula3Array_sensors, Real.cos_pi_div_two]

private lemma ula3_barRp_eval :
    outerSelf (steeringVec (ula3Array 1) (Real.pi / 2) 0 0) =
      Matrix.of ![![1, Complex.I, -1], ![-Complex.I, 1, Complex.I], ![-1, -Complex.I, 1]] := by
  have h1 : Complex.exp (-((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = -Complex.I := by
    rw [show -((Real.pi / 2 : ℝ) : ℂ) * Complex.I = ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.cos_pi_div_two,
      Real.sin_neg, Real.sin_pi_div_two]; push_cast; ring
  have h2 : Complex.exp (-((Real.pi : ℝ) : ℂ) * Complex.I) = -1 := by
    rw [show -((Real.pi : ℝ) : ℂ) * Complex.I = ((-Real.pi : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.cos_pi,
      Real.sin_neg, Real.sin_pi]; push_cast; ring
  have hpi2 : (Real.pi / 2 * 2 : ℝ) = Real.pi := by ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [outerSelf_apply, steeringVec_def, ula3Array_sensors, Nat.cast_zero, Nat.cast_one,
      Nat.cast_ofNat, sub_zero, Real.cos_zero, mul_one, Matrix.of_apply]
  · simp
  · rw [h1, Complex.star_def, map_neg, Complex.conj_I, neg_neg]; simp
  · rw [hpi2, h2, Complex.star_def, map_neg, map_one]; simp
  · rw [h1]; simp
  · rw [h1, Complex.star_def, map_neg, Complex.conj_I, neg_neg, neg_mul, Complex.I_mul_I, neg_neg]
    simp
  · rw [hpi2, h1, h2, Complex.star_def, map_neg, map_one]; simp
  · rw [hpi2, h2]; simp
  · rw [hpi2, h1, h2, Complex.star_def, map_neg, Complex.conj_I, neg_neg]; simp
  · rw [hpi2, h2, Complex.star_def, map_neg, map_one]; simp

private lemma ula3_barRγ_posDef :
    (sphericalIsotropicCov (ula3Array 1) (Real.pi / 2)).PosDef := by
  have hherm := isHermitian_sphericalIsotropicCov (ula3Array 1) (Real.pi / 2)
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hherm fun z hz ↦ ?_
  have hpi : 3 < Real.pi := Real.pi_gt_three
  set a : ℝ := 2 / Real.pi
  have hid : (star z ⬝ᵥ (sphericalIsotropicCov (ula3Array 1) (Real.pi / 2) *ᵥ z)).re =
      Complex.normSq (z 0 + (a : ℂ) * z 1) + Complex.normSq (z 2 + (a : ℂ) * z 1) +
        (1 - 2 * a ^ 2) * Complex.normSq (z 1) := by
    rw [ula3_barRγ_eval]
    simp only [dotProduct, mulVec, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.star_apply, Complex.star_def, Complex.add_re,
      Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re,
      Complex.zero_im, Complex.normSq_apply]; ring
  have hc : 0 < 1 - 2 * a ^ 2 := by
    have hsq : 9 < Real.pi ^ 2 := by nlinarith
    rw [show 2 * a ^ 2 = 8 / Real.pi ^ 2 by simp only [a]; ring, sub_pos,
      div_lt_one (by positivity)]; linarith
  have hnz : 0 < Complex.normSq (z 0 + (a : ℂ) * z 1) + Complex.normSq (z 2 + (a : ℂ) * z 1) +
      (1 - 2 * a ^ 2) * Complex.normSq (z 1) := by
    by_cases h1 : z 1 = 0
    · have h02 : z 0 ≠ 0 ∨ z 2 ≠ 0 := by
        by_contra h; push Not at h
        exact hz (funext fun i ↦ by fin_cases i <;> simp [h.1, h1, h.2])
      rcases h02 with h0 | h2
      · rw [show z 0 + (a : ℂ) * z 1 = z 0 by simp [h1]]
        nlinarith [Complex.normSq_pos.mpr h0, Complex.normSq_nonneg (z 2 + (a : ℂ) * z 1),
          Complex.normSq_nonneg (z 1)]
      · rw [show z 2 + (a : ℂ) * z 1 = z 2 by simp [h1]]
        nlinarith [Complex.normSq_pos.mpr h2, Complex.normSq_nonneg (z 0 + (a : ℂ) * z 1),
          Complex.normSq_nonneg (z 1)]
    · nlinarith [Complex.normSq_pos.mpr h1, Complex.normSq_nonneg (z 0 + (a : ℂ) * z 1),
        Complex.normSq_nonneg (z 2 + (a : ℂ) * z 1)]
  have hcoe :
      (((star z ⬝ᵥ (sphericalIsotropicCov (ula3Array 1) (Real.pi / 2) *ᵥ z)).re : ℝ) : ℂ) =
        star z ⬝ᵥ (sphericalIsotropicCov (ula3Array 1) (Real.pi / 2) *ᵥ z) :=
    Complex.conj_eq_iff_re.mp (hherm.star_dotProduct_mulVec_comm z z)
  rw [← hcoe, Complex.zero_lt_real]; linarith [hid]

/-- Positive-definite `3`-sensor uniform linear array witness where both `gramMatrix` and `Ry` are
strictly positive definite and `unconstrainedVariances` has a strictly positive `.desired`
coordinate (`σstar .desired = 1 > 0`), yet `constrainedVariances` activates `.desired`
(`σdag .desired = 0`) and cannot be obtained by `activeSetSolve` on any subset of the negative
entries of `σstar`. -/
theorem exists_ula3_posDef_positive_unconstrained_active :
    ∃ (Ry barRx barRp barRγ barRv : Matrix (Fin 3) (Fin 3) ℂ) (ε : ℝ)
      (σstar σdag : SourceTag → ℝ),
      barRx = outerSelf (steeringVec (ula3Array 1) (Real.pi / 2) (Real.pi / 2) 0) ∧
      barRp = outerSelf (steeringVec (ula3Array 1) (Real.pi / 2) 0 0) ∧
      barRγ = sphericalIsotropicCov (ula3Array 1) (Real.pi / 2) ∧
      barRv = 1 ∧ 0 < ε ∧
      barRx.PosSemidef ∧ barRp.PosSemidef ∧ barRγ.PosSemidef ∧ barRv.PosSemidef ∧
      Ry.PosDef ∧ (gramMatrix barRx barRp barRγ barRv).PosDef ∧
      unconstrainedVariances Ry barRx barRp barRγ barRv ε = σstar ∧
      0 < σstar .desired ∧ 0 < σstar .interferer ∧ σstar .isotropic < 0 ∧ 0 < σstar .white ∧
      constrainedVariances Ry barRx barRp barRγ barRv ε = σdag ∧ σdag .desired = 0 ∧
      (∀ C : Finset SourceTag, (∀ z ∈ C, σstar z < 0) →
        activeSetSolve Ry barRx barRp barRγ barRv ε C ≠ σdag) := by
  let arr := ula3Array 1
  let barRx := outerSelf (steeringVec arr (Real.pi / 2) (Real.pi / 2) 0)
  let barRp := outerSelf (steeringVec arr (Real.pi / 2) 0 0)
  let barRγ := sphericalIsotropicCov arr (Real.pi / 2)
  let barRv : Matrix (Fin 3) (Fin 3) ℂ := 1
  let ε : ℝ := 1
  let σstar : SourceTag → ℝ := fun
    | .desired => 1 | .interferer => 1 | .isotropic => -10 | .white => 50
  let σdag : SourceTag → ℝ := fun
    | .desired => 0 | .interferer => 2 / 3 | .isotropic => 0 | .white => 124 / 3
  let Ry : Matrix (Fin 3) (Fin 3) ℂ :=
    (∑ z : SourceTag, (σstar z : ℂ) • sourceMatrices barRx barRp barRγ barRv z) +
      (ε : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hbarRx : barRx = Matrix.of ![![1, 1, 1], ![1, 1, 1], ![1, 1, 1]] := ula3_barRx_eval
  have hbarRp : barRp = Matrix.of
      ![![1, Complex.I, -1], ![-Complex.I, 1, Complex.I], ![-1, -Complex.I, 1]] := ula3_barRp_eval
  have hbarRγ : barRγ = Matrix.of
      ![![1, ((2 / Real.pi : ℝ) : ℂ), 0],
        ![((2 / Real.pi : ℝ) : ℂ), 1, ((2 / Real.pi : ℝ) : ℂ)],
        ![0, ((2 / Real.pi : ℝ) : ℂ), 1]] := ula3_barRγ_eval
  have hRy_pos : Ry.PosDef := by
    let w : ℂ := ((1 - 20 / Real.pi : ℝ) : ℂ) + Complex.I
    have hRy_eval : Ry = Matrix.of ![![43, w, 0], ![star w, 43, w], ![0, star w, 43]] := by
      have hRy_sum : Ry =
          (σstar .desired : ℂ) • barRx + (σstar .interferer : ℂ) • barRp +
            (σstar .isotropic : ℂ) • barRγ + (σstar .white : ℂ) • barRv +
            (ε : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
        dsimp only [Ry]; rw [sum_sourceTag]; simp
      rw [hRy_sum]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [σstar, hbarRx, hbarRp, hbarRγ, barRv, ε, w, Complex.ofReal_sub,
          Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] <;> ring
    have hherm : Ry.IsHermitian := by
      rw [hRy_eval]; ext i j; fin_cases i <;> fin_cases j <;> simp [w]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hherm fun z hz ↦ ?_
    have hid : (star z ⬝ᵥ (Ry *ᵥ z)).re =
        4 * Complex.normSq (z 0 + (w / 4) * z 1) + 4 * Complex.normSq (z 2 + (star w / 4) * z 1) +
          39 * Complex.normSq (z 0) + (43 - Complex.normSq w / 2) * Complex.normSq (z 1) +
          39 * Complex.normSq (z 2) := by
      rw [hRy_eval, show (43 : ℂ) = ((43 : ℝ) : ℂ) by norm_num,
        show w / 4 = ((1 / 4 : ℝ) : ℂ) * w by push_cast; ring,
        show star w / 4 = ((1 / 4 : ℝ) : ℂ) * star w by push_cast; ring]
      simp only [dotProduct, mulVec, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.star_apply, Complex.star_def, Complex.add_re,
        Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, Complex.zero_im,
        Complex.normSq_apply]; ring
    have hw_bound : Complex.normSq w < 38 := by
      have hlt : 20 / Real.pi < 20 / 3 := div_lt_div_of_pos_left (by norm_num) (by norm_num) hpi3
      have hgt : 5 < 20 / Real.pi := by rw [lt_div_iff₀ hpi_pos]; linarith
      have hsq : (1 - 20 / Real.pi) ^ 2 < 36 := by nlinarith
      simp only [w, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, add_zero, zero_add]; linarith
    have hnz : 0 < 4 * Complex.normSq (z 0 + (w / 4) * z 1) +
        4 * Complex.normSq (z 2 + (star w / 4) * z 1) + 39 * Complex.normSq (z 0) +
        (43 - Complex.normSq w / 2) * Complex.normSq (z 1) + 39 * Complex.normSq (z 2) := by
      by_cases h0 : z 0 = 0
      · by_cases h1 : z 1 = 0
        · have h2 : z 2 ≠ 0 := fun h ↦ hz (funext fun i ↦ by fin_cases i <;> simp [h0, h1, h])
          nlinarith [Complex.normSq_pos.mpr h2, Complex.normSq_nonneg (z 0 + (w / 4) * z 1),
            Complex.normSq_nonneg (z 2 + (star w / 4) * z 1), Complex.normSq_nonneg (z 0),
            Complex.normSq_nonneg (z 1)]
        · nlinarith [Complex.normSq_pos.mpr h1, Complex.normSq_nonneg (z 0 + (w / 4) * z 1),
            Complex.normSq_nonneg (z 2 + (star w / 4) * z 1), Complex.normSq_nonneg (z 0),
            Complex.normSq_nonneg (z 2)]
      · nlinarith [Complex.normSq_pos.mpr h0, Complex.normSq_nonneg (z 0 + (w / 4) * z 1),
          Complex.normSq_nonneg (z 2 + (star w / 4) * z 1), Complex.normSq_nonneg (z 1),
          Complex.normSq_nonneg (z 2)]
    have hcoe : (((star z ⬝ᵥ (Ry *ᵥ z)).re : ℝ) : ℂ) = star z ⬝ᵥ (Ry *ᵥ z) :=
      Complex.conj_eq_iff_re.mp (hherm.star_dotProduct_mulVec_comm z z)
    rw [← hcoe, Complex.zero_lt_real]; linarith [hid]
  have hA_pos : (gramMatrix barRx barRp barRγ barRv).PosDef := by
    rw [posDef_gramMatrix_iff]; intro x hsum; rw [sum_sourceTag] at hsum
    have h01 := congrFun (congrFun hsum 0) 1
    have h02 := congrFun (congrFun hsum 0) 2
    have h11 := congrFun (congrFun hsum 1) 1
    simp only [sourceMatrices_desired, sourceMatrices_interferer, sourceMatrices_isotropic,
      sourceMatrices_white, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply,
      hbarRx, hbarRp, hbarRγ, barRv, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Matrix.one_apply_ne (by decide : (0 : Fin 3) ≠ 1),
      Matrix.one_apply_ne (by decide : (0 : Fin 3) ≠ 2),
      Matrix.one_apply_eq, mul_zero, add_zero, mul_one] at h01 h02 h11
    have hx_p : x .interferer = 0 := by simpa using congrArg Complex.im h01
    have hx_x : x .desired = 0 := by simpa [hx_p] using congrArg Complex.re h02
    have hx_γ : x .isotropic = 0 := by
      have hprod : x .isotropic * (2 / Real.pi) = 0 := by
        simpa [hx_x, hx_p] using congrArg Complex.re h01
      exact (mul_eq_zero.mp hprod).resolve_right (div_ne_zero (by norm_num) hpi_pos.ne')
    have hx_v : x .white = 0 := by simpa [hx_x, hx_p, hx_γ] using congrArg Complex.re h11
    ext z; cases z <;> simp [hx_x, hx_p, hx_γ, hx_v]
  have hshifted : shiftedObsCov Ry ε =
      ∑ z : SourceTag, (σstar z : ℂ) • sourceMatrices barRx barRp barRγ barRv z := by
    simp [shiftedObsCov_def, Ry]
  have hq : gramRhs Ry barRx barRp barRγ barRv ε =
      gramMatrix barRx barRp barRγ barRv *ᵥ σstar := by
    ext z; rw [gramRhs_apply, hshifted, entryInner_sum_left]
    simp only [mulVec, dotProduct, gramMatrix_apply, entryInner_smul_real_left]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hσstar : unconstrainedVariances Ry barRx barRp barRγ barRv ε = σstar := by
    let _ := hA_pos.isUnit.invertible
    rw [unconstrainedVariances_def, hq, mulVec_mulVec, inv_mul_of_invertible, one_mulVec]
  have hgrad_eval : gramMatrix barRx barRp barRγ barRv *ᵥ σdag -
      gramRhs Ry barRx barRp barRγ barRv ε =
      fun z ↦ match z with
        | .desired => 160 / Real.pi - 32 / 3 | .interferer => 0
        | .isotropic => 320 / Real.pi ^ 2 - 16 / Real.pi | .white => 0 := by
    rw [hq, ← mulVec_sub]
    have hdiff : ∀ z, (gramMatrix barRx barRp barRγ barRv *ᵥ (σdag - σstar)) z =
        entryInner (∑ w : SourceTag,
          ((σdag w - σstar w : ℝ) : ℂ) • sourceMatrices barRx barRp barRγ barRv w)
          (sourceMatrices barRx barRp barRγ barRv z) := fun z ↦ by
      rw [entryInner_sum_left, mulVec, dotProduct]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [entryInner_smul_real_left, gramMatrix_apply, Pi.sub_apply]; ring
    ext z; rw [hdiff z]
    have hS : (∑ w : SourceTag,
        ((σdag w - σstar w : ℝ) : ℂ) • sourceMatrices barRx barRp barRγ barRv w) =
        Matrix.of
          ![![0, ((-1 + 20 / Real.pi : ℝ) : ℂ) - Complex.I / 3, -2 / 3],
            ![((-1 + 20 / Real.pi : ℝ) : ℂ) + Complex.I / 3, 0,
              ((-1 + 20 / Real.pi : ℝ) : ℂ) - Complex.I / 3],
            ![-2 / 3, ((-1 + 20 / Real.pi : ℝ) : ℂ) + Complex.I / 3, 0]] := by
      rw [sum_sourceTag]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [σdag, σstar, hbarRx, hbarRp, hbarRγ, barRv, Complex.ofReal_add,
          Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_one,
          Complex.ofReal_ofNat] <;> ring
    rw [hS]
    cases z <;> simp only [sourceMatrices_desired, sourceMatrices_interferer,
      sourceMatrices_isotropic, sourceMatrices_white, entryInner_def, hbarRx, hbarRp, hbarRγ,
      barRv, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 3) ≠ 1),
      Matrix.one_apply_ne (by decide : (0 : Fin 3) ≠ 2),
      Matrix.one_apply_ne (by decide : (1 : Fin 3) ≠ 2)] <;>
      simp [Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im] <;>
      field_simp [hpi_pos.ne'] <;> ring
  have hσdag : constrainedVariances Ry barRx barRp barRγ barRv ε = σdag := by
    symm
    rw [eq_constrainedVariances_iff_kkt hA_pos ε σdag, hgrad_eval]
    refine ⟨fun z ↦ by cases z <;> norm_num [σdag], fun z ↦ ?_,
      fun z ↦ by cases z <;> simp [σdag]⟩
    cases z
    · have hpi15 : 32 / 3 ≤ 160 / Real.pi := by rw [le_div_iff₀ hpi_pos]; linarith
      linarith
    · exact le_rfl
    · have h320 : 16 / Real.pi < 320 / Real.pi ^ 2 := by
        rw [div_lt_div_iff₀ hpi_pos (sq_pos_of_pos hpi_pos)]; nlinarith
      linarith
    · exact le_rfl
  refine ⟨Ry, barRx, barRp, barRγ, barRv, ε, σstar, σdag, rfl, rfl, rfl, rfl, zero_lt_one,
    posSemidef_outerSelf _, posSemidef_outerSelf _, ula3_barRγ_posDef.posSemidef,
    Matrix.PosSemidef.one, hRy_pos, hA_pos, hσstar, by norm_num [σstar], by norm_num [σstar],
    by norm_num [σstar], by norm_num [σstar], hσdag, rfl, ?_⟩
  intro C hC hsol
  have hdes_not : .desired ∉ C := fun hmem ↦ by
    have hlt := hC .desired hmem; norm_num [σstar] at hlt
  have hrow := gramMatrix_mulVec_activeSetSolve_eq_of_notMem Ry hA_pos ε hdes_not
  rw [hsol] at hrow
  have hzero_des : (gramMatrix barRx barRp barRγ barRv *ᵥ σdag -
      gramRhs Ry barRx barRp barRγ barRv ε) .desired = 0 := sub_eq_zero.mpr hrow
  have hdes_eval := congrFun hgrad_eval .desired
  simp only at hdes_eval
  rw [hdes_eval] at hzero_des
  have hgt : 32 / 3 < 160 / Real.pi := by rw [lt_div_iff₀ hpi_pos]; linarith
  linarith

end Papers.arxiv_2511_10639
