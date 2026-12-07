module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niladri Das, Raktim Bhattacharya, "Utility
   and Privacy in Object Tracking from Video Stream using Kalman Filter", arXiv:2006.08098 (v1),
   https://arxiv.org/abs/2006.08098. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2006_08098.ProblemSetup
public import Papers.arxiv_2006_08098.PrivacyTheorem

import PaperLib.Optimization.Control.DiscreteLyapunov.Detectable
import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
import PaperLib.Optimization.Control.Riccati.InfiniteHorizon
import Mathlib.Tactic.FinCases
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Counterexamples and Exact Spatial Covariance Verification

Formalizes under standard Lean axioms concrete counterexamples and exact arithmetic
verifications documenting mathematical discrepancies in `arXiv:2006.08098v1`
(`conference_101719.tex`):

1. **Utility LMI equivalence failure for an arbitrary target covariance**:
   `Papers.arxiv_2006_08098.theorem1_counterexample_arbitrary_target` constructs an observable
   and controllable `Fin 2` state, `Fin 1` output system with `Q = 1 > 0` and target covariance
   `SigmaD > 0` where every `Ups > 0` yields a stabilizing DARE solution `SigmaInf < SigmaD`
   (`UtilityCovFeasible`), yet `UtilityLMIFeasible` fails for every `Ups` because `SigmaD` itself
   does not satisfy the one-step Riccati dissipation inequality.
2. **Utility LMI equivalence failure even when `SigmaD` is a stabilizing DARE solution**:
   `Papers.arxiv_2006_08098.theorem1_counterexample_dare_target` constructs an observable and
   controllable `Fin 2` state, `Fin 2` output system with `Q > 0` and `SigmaD` solving the
   stabilizing Kalman DARE for `UpsD > 0`, together with `Ups > 0` whose stabilizing Kalman DARE
   solution `SigmaInf` satisfies `SigmaInf < SigmaD` strictly (`UtilityCovFeasible`), yet
   `UtilityLMIFeasible` fails because `SigmaD - kalmanCovStep F H Q Ups⁻¹ SigmaD` is indefinite.
3. **Noiseless Kalman DARE singularity under positive-semidefinite process noise**:
   `Papers.arxiv_2006_08098.section3_1_noiseless_dare_singular_cov_counterexample` constructs an
   observable and controllable `Fin 2` state, `Fin 1` output system with positive-semidefinite
   rank-1 process noise `Q = G * Gᵀ` whose unique stabilizing noiseless Kalman DARE solution
   `SigmaInf` satisfies `(H * SigmaInf * Hᵀ).PosDef` yet `¬ SigmaInf.PosDef`.
4. **Predicted vs. posterior covariance discrepancy in privacy formulation**:
   `Papers.arxiv_2006_08098.section4_predicted_vs_posterior_privacy_counterexample` constructs
   an observable and controllable `Fin 2` state, `Fin 1` output system with positive-definite
   `Q`, `Rs`, `SigmaK`, `SigmaD`, and `Rp` where `PrivacyLMIFeasible` and `PrivacyCovFeasible`
   hold for the predicted error covariance $\Sigma_{k+1}^- \succeq \Sigma^d$, yet
   `PrivacyPosteriorCovFeasible` and `PrivacyPosteriorLMIFeasible` fail both for the step-$k$
   posterior covariance $\Sigma_k^+$ and for the step-$(k+1)$ posterior covariance
   $\Sigma_{k+1}^+$.
5. **Exact spatial covariance lower-bound conversion**:
   `Papers.arxiv_2006_08098.section5_1_spatial_conversion_exact` computes
   `U⁻¹ * SigmaXP * (U⁻¹)ᵀ` in exact rational arithmetic for `n_r = 425, n_c = 570`, showing that
   the diagonal entries are `6099 / 2256250 ∈ (0.0027031, 0.0027032)` and
   `109782 / 22578125 ∈ (0.0048623, 0.0048624)`, matching Subsection V-B rather than the rounded
   values reported in Subsection V-A.

## Main declarations

- `Papers.arxiv_2006_08098.theorem1_counterexample_arbitrary_target`
- `Papers.arxiv_2006_08098.theorem1_counterexample_dare_target`
- `Papers.arxiv_2006_08098.section3_1_noiseless_dare_singular_cov_counterexample`
- `Papers.arxiv_2006_08098.section4_predicted_vs_posterior_privacy_counterexample`
- `Papers.arxiv_2006_08098.section5_1_spatial_conversion_exact`

## Source correspondence

- Source preprint `arXiv:2006.08098v1` (`conference_101719.tex`):
  - Section III, Theorem 1, Eq. (3):
    `theorem1_counterexample_arbitrary_target`, `theorem1_counterexample_dare_target`.
  - Subsection III-A, Theoretical Bound on Utility, Eq. (8):
    `section3_1_noiseless_dare_singular_cov_counterexample`.
  - Section II (Privacy), Section IV, Theorem 2, Eq. (9), and Remark 2:
    `section4_predicted_vs_posterior_privacy_counterexample`.
  - Subsections V-A & V-B, Numerical Results:
    `section5_1_spatial_conversion_exact`.

## Implementation notes

See the Formalization Notes section of `README.md` for full mathematical explanations of each
discrepancy.
-/

@[expose] public section

open scoped Matrix MatrixOrder

namespace Papers.arxiv_2006_08098

section PrivateHelpers

private lemma posDef_fin_one_of {M : Matrix (Fin 1) (Fin 1) ℝ} (h00 : 0 < M 0 0) :
    M.PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun x hx ↦ ?_⟩
  · ext i j
    fin_cases i
    fin_cases j
    rfl
  · have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i; exact h0)
    have hquad : star x ⬝ᵥ (M *ᵥ x) = M 0 0 * (x 0) ^ 2 := by
      simp [dotProduct, Matrix.mulVec, star_trivial, sq]
      ring
    rw [hquad]
    exact mul_pos h00 (sq_pos_of_ne_zero hx0)

private lemma posDef_fin_two_of {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hsymm : M 1 0 = M 0 1) (h00 : 0 < M 0 0)
    (hdet : 0 < M 0 0 * M 1 1 - M 0 1 * M 0 1) : M.PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun x hx ↦ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [hsymm]
  · have hquad : M 0 0 * (star x ⬝ᵥ (M *ᵥ x)) =
        (M 0 0 * x 0 + M 0 1 * x 1) ^ 2 +
          (M 0 0 * M 1 1 - M 0 1 * M 0 1) * (x 1) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial, hsymm]
      ring
    have hpos : 0 < M 0 0 * (star x ⬝ᵥ (M *ᵥ x)) := by
      rw [hquad]
      by_cases hx1 : x 1 = 0
      · have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i <;> assumption)
        have hsq0 : 0 < (M 0 0 * x 0 + M 0 1 * x 1) ^ 2 := by
          rw [hx1, mul_zero, add_zero]
          exact sq_pos_of_ne_zero (mul_ne_zero h00.ne' hx0)
        linarith [mul_nonneg hdet.le (sq_nonneg (x 1))]
      · have hsq1 : 0 < (M 0 0 * M 1 1 - M 0 1 * M 0 1) * (x 1) ^ 2 :=
          mul_pos hdet (sq_pos_of_ne_zero hx1)
        linarith [sq_nonneg (M 0 0 * x 0 + M 0 1 * x 1)]
    exact (mul_pos_iff_of_pos_left h00).mp hpos

private lemma posSemidef_fin_two_of {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hsymm : M 1 0 = M 0 1) (h00 : 0 ≤ M 0 0) (h11 : 0 ≤ M 1 1)
    (hdet : 0 ≤ M 0 0 * M 1 1 - M 0 1 * M 0 1) : M.PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x ↦ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [hsymm]
  · rw [star_trivial]
    by_cases h0 : M 0 0 = 0
    · have h01 : M 0 1 = 0 := by nlinarith [sq_nonneg (M 0 1)]
      have hquad : x ⬝ᵥ (M *ᵥ x) = M 1 1 * (x 1) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, hsymm, h0, h01]
        ring
      rw [hquad]
      exact mul_nonneg h11 (sq_nonneg (x 1))
    · have h00_pos : 0 < M 0 0 := lt_of_le_of_ne h00 (Ne.symm h0)
      have hquad : M 0 0 * (x ⬝ᵥ (M *ᵥ x)) =
          (M 0 0 * x 0 + M 0 1 * x 1) ^ 2 +
            (M 0 0 * M 1 1 - M 0 1 * M 0 1) * (x 1) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, hsymm]
        ring
      have hpos : 0 ≤ M 0 0 * (x ⬝ᵥ (M *ᵥ x)) := by
        rw [hquad]
        exact add_nonneg (sq_nonneg _) (mul_nonneg hdet (sq_nonneg (x 1)))
      exact nonneg_of_mul_nonneg_right hpos h00_pos

private lemma not_posSemidef_fin_two_of_det_neg {D : Matrix (Fin 2) (Fin 2) ℝ}
    (hdet : D 0 0 * D 1 1 - D 0 1 * D 1 0 < 0) : ¬ D.PosSemidef := by
  intro hD
  have hnonneg : 0 ≤ D.det := hD.det_nonneg
  rw [Matrix.det_fin_two] at hnonneg
  linarith

open scoped MatrixOrder in
private lemma isStabilizable_cfc_sqrt_of_posDef {n : Type*} [Fintype n] [DecidableEq n]
    (F : Matrix n n ℝ) {Q : Matrix n n ℝ} (hQ : Q.PosDef) :
    Matrix.IsStabilizable F (CFC.sqrt Q) := by
  have hfac : CFC.sqrt Q * (CFC.sqrt Q)ᵀ = Q := hQ.posSemidef.sqrt_mul_transpose_sqrt
  have hunit : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hQ.isUnit
  rw [Matrix.isStabilizable_iff]
  refine ⟨(CFC.sqrt Q)ᵀ * Q⁻¹ * F, ?_⟩
  have hzero : F - CFC.sqrt Q * ((CFC.sqrt Q)ᵀ * Q⁻¹ * F) = 0 := by
    calc F - CFC.sqrt Q * ((CFC.sqrt Q)ᵀ * Q⁻¹ * F)
        = F - (CFC.sqrt Q * (CFC.sqrt Q)ᵀ) * Q⁻¹ * F := by simp only [Matrix.mul_assoc]
      _ = F - Q * Q⁻¹ * F := by rw [hfac]
      _ = F - 1 * F := by rw [Matrix.mul_nonsing_inv Q hunit]
      _ = 0 := by rw [Matrix.one_mul, sub_self]
  rw [hzero]
  exact Matrix.isSchurStable_zero

private lemma isControllable_of_posDef {n : Type*} [Fintype n] [DecidableEq n]
    (F : Matrix n n ℝ) {Q : Matrix n n ℝ} (hQ : Q.PosDef) :
    Matrix.IsControllable F Q := by
  have hunit : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hQ.isUnit
  rw [Matrix.isControllable_iff, Submodule.eq_top_iff']
  intro x
  have hx : (F ^ 0 * Q) *ᵥ (Q⁻¹ *ᵥ x) = x := by
    rw [pow_zero, Matrix.one_mul, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv Q hunit, Matrix.one_mulVec]
  exact hx ▸ Matrix.pow_mul_mulVec_mem_reachableSubmodule F Q 0 (Q⁻¹ *ᵥ x)

private lemma isSchurStable_of_one_sub_transpose_mul_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (h : (1 - Aᵀ * A).PosDef) : A.IsSchurStable := by
  refine Matrix.isSchurStable_iff_exists_posDef_steinLinearMap.mpr
    ⟨1, 1 - Aᵀ * A, Matrix.PosDef.one, h, ?_⟩
  rw [Matrix.steinLinearMap_apply, Matrix.mul_one]

private lemma inv_fin_one_of_ne_zero {a : ℝ} (ha : a ≠ 0) :
    (Matrix.of fun _ _ : Fin 1 ↦ a)⁻¹ = Matrix.of fun _ _ : Fin 1 ↦ a⁻¹ := by
  refine Matrix.inv_eq_left_inv ?_
  ext i j
  fin_cases i
  fin_cases j
  simp [Matrix.mul_apply, inv_mul_cancel₀ ha]

end PrivateHelpers

/-- Disproof of the full equivalence claimed for the steady-state utility LMI when the target
covariance $\Sigma^d_\infty \succ 0$ is arbitrary: on an observable and controllable `Fin 2`
system with `Q = 1`, every positive-definite precision `Ups` achieves steady-state covariance
`SigmaInf < SigmaD` (`UtilityCovFeasible`), yet `UtilityLMIFeasible` fails for every `Ups`. -/
theorem theorem1_counterexample_arbitrary_target :
    let F : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 0 else 1) else 0
    let H : Matrix (Fin 1) (Fin 2) ℝ :=
      Matrix.of fun _ j ↦ if j = 0 then 1 else 0
    let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
    let SigmaD : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then 5 / 2 else 1 / 2) else (if j = 0 then 1 / 2 else 2)
    let SigmaInf : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then 2 else 0) else (if j = 0 then 0 else 1)
    Matrix.IsObservable F H ∧
      Matrix.IsDetectable F H ∧
      Q.PosDef ∧
      Q * Qᵀ = Q ∧
      Matrix.IsControllable F Q ∧
      Matrix.IsStabilizable F (CFC.sqrt Q) ∧
      SigmaD.PosDef ∧
      (H * SigmaD * Hᵀ).PosDef ∧
      (SigmaD - SigmaInf).PosDef ∧
      (∀ Ups : Matrix (Fin 1) (Fin 1) ℝ, Ups.PosDef →
        Matrix.IsStabilizingKalmanDARE F H Q Ups⁻¹ SigmaInf ∧
          Matrix.kalmanSteadyCov F H Q Ups⁻¹ = SigmaInf ∧
          UtilityCovFeasible F H Q SigmaD Ups) ∧
      (∀ Ups : Matrix (Fin 1) (Fin 1) ℝ, ¬ UtilityLMIFeasible F H Q SigmaD Ups) := by
  intro F H Q SigmaD SigmaInf
  have hObs : Matrix.IsObservable F H := by
    rw [Matrix.isObservable_iff_forall_eq_zero]
    intro x hx
    have h0 := congrFun (hx 0) 0
    have h1 := congrFun (hx 1) 0
    simp [F, H, Matrix.mulVec, Matrix.mul_apply] at h0 h1
    ext i
    fin_cases i <;> assumption
  have hDet : Matrix.IsDetectable F H := hObs.isDetectable
  have hQ : Q.PosDef := Matrix.PosDef.one
  have hQfac : Q * Qᵀ = Q := by simp [Q]
  have hCtrl : Matrix.IsControllable F Q := isControllable_of_posDef F hQ
  have hStab : Matrix.IsStabilizable F (CFC.sqrt Q) := isStabilizable_cfc_sqrt_of_posDef F hQ
  have hSigmaD : SigmaD.PosDef :=
    posDef_fin_two_of (by norm_num [SigmaD]) (by norm_num [SigmaD]) (by norm_num [SigmaD])
  have hL : (H * SigmaD * Hᵀ).PosDef := by
    refine posDef_fin_one_of ?_
    simp [H, SigmaD, Matrix.mul_apply]
  have hSigmaInf : SigmaInf.PosDef :=
    posDef_fin_two_of (by norm_num [SigmaInf]) (by norm_num [SigmaInf]) (by norm_num [SigmaInf])
  have hDiff : (SigmaD - SigmaInf).PosDef :=
    posDef_fin_two_of (by norm_num [SigmaD, SigmaInf]) (by norm_num [SigmaD, SigmaInf])
      (by norm_num [SigmaD, SigmaInf])
  have hF2 : F ^ 2 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [F, sq, Matrix.mul_apply]
  have hF_stab : F.IsSchurStable := IsNilpotent.isSchurStable ⟨2, hF2⟩
  refine ⟨hObs, hDet, hQ, hQfac, hCtrl, hStab, hSigmaD, hL, hDiff, ?_, ?_⟩
  · intro Ups hUps
    set u : ℝ := Ups 0 0
    have hu_pos : 0 < u := hUps.diag_pos
    have hu_ne : u ≠ 0 := hu_pos.ne'
    have hUps_eq : Ups = Matrix.of fun _ _ : Fin 1 ↦ u := by
      ext i j
      fin_cases i
      fin_cases j
      rfl
    have hUpsInv : Ups⁻¹ = Matrix.of fun _ _ : Fin 1 ↦ u⁻¹ := by
      rw [hUps_eq]
      exact inv_fin_one_of_ne_zero hu_ne
    have hS_eq : Matrix.kalmanInnovationCov H SigmaInf Ups⁻¹ =
        Matrix.of fun _ _ : Fin 1 ↦ 2 + u⁻¹ := by
      rw [Matrix.kalmanInnovationCov_def, hUpsInv]
      ext i j
      fin_cases i
      fin_cases j
      simp [H, SigmaInf, Matrix.mul_apply]
    have h2u_ne : 2 + u⁻¹ ≠ 0 := by positivity
    have hSInv : (Matrix.kalmanInnovationCov H SigmaInf Ups⁻¹)⁻¹ =
        Matrix.of fun _ _ : Fin 1 ↦ (2 + u⁻¹)⁻¹ := by
      rw [hS_eq]
      exact inv_fin_one_of_ne_zero h2u_ne
    have hcl : F - F * Matrix.kalmanGain H SigmaInf Ups⁻¹ * H = F := by
      rw [Matrix.kalmanGain_def, hSInv]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [F, H, SigmaInf, Matrix.mul_apply]
    have hdare : Matrix.kalmanCovStep F H Q Ups⁻¹ SigmaInf = SigmaInf := by
      rw [Matrix.kalmanCovStep_def, Matrix.kalmanCovUpdate_eq_sub, hSInv]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [F, H, Q, SigmaInf, Matrix.mul_apply]; ring
    have hIsDARE : Matrix.IsStabilizingKalmanDARE F H Q Ups⁻¹ SigmaInf := by
      rw [Matrix.isStabilizingKalmanDARE_iff]
      refine ⟨hSigmaInf.posSemidef, hdare, ?_⟩
      rwa [hcl]
    have hSteady : Matrix.kalmanSteadyCov F H Q Ups⁻¹ = SigmaInf := by
      have hSteadDARE := Matrix.isStabilizingKalmanDARE_kalmanSteadyCov
        hQ.posSemidef hUps.inv hDet hStab
      exact Matrix.eq_of_isStabilizingKalmanDARE hQ.posSemidef hUps.inv hSteadDARE hIsDARE
    refine ⟨hIsDARE, hSteady, ?_⟩
    rw [utilityCovFeasible_iff, hSteady]
    exact ⟨hUps, hDiff.posSemidef⟩
  · intro Ups hLMI
    rw [utilityLMIFeasible_iff, utilityLMIBlock_def] at hLMI
    obtain ⟨hUps, hBlock⟩ := hLMI
    have hSchur :=
      (Matrix.posSemidef_kalmanUtilityLMI_iff F H hSigmaD.isHermitian.isSymm hUps hL).mp hBlock
    set u : ℝ := Ups 0 0
    have hu_nonneg : 0 ≤ u := hUps.diag_nonneg
    have hUps_eq : Ups = Matrix.of fun _ _ : Fin 1 ↦ u := by
      ext i j
      fin_cases i
      fin_cases j
      rfl
    have hILU_eq : 1 + (H * SigmaD * Hᵀ) * Ups =
        Matrix.of fun _ _ : Fin 1 ↦ 1 + (5 / 2 : ℝ) * u := by
      rw [hUps_eq]
      ext i j
      fin_cases i
      fin_cases j
      simp [H, SigmaD, Matrix.mul_apply]
    have hden_pos : 0 < 1 + (5 / 2 : ℝ) * u := by linarith
    have hILU_inv : (1 + (H * SigmaD * Hᵀ) * Ups)⁻¹ =
        Matrix.of fun _ _ : Fin 1 ↦ (1 + (5 / 2 : ℝ) * u)⁻¹ := by
      rw [hILU_eq]
      exact inv_fin_one_of_ne_zero hden_pos.ne'
    have hdiag : 0 ≤ ((SigmaD - F * SigmaD * Fᵀ - Q +
        F * SigmaD * Hᵀ * (Ups * (1 + (H * SigmaD * Hᵀ) * Ups)⁻¹) *
          H * SigmaD * Fᵀ : Matrix (Fin 2) (Fin 2) ℝ) 0 0) :=
      hSchur.diag_nonneg
    have hdiag' : 0 ≤ 5 / 2 - 2 - 1 + 2⁻¹ * (u * (1 + 5 / 2 * u)⁻¹) * 2⁻¹ := by
      rw [hILU_inv, hUps_eq] at hdiag
      simpa [F, H, SigmaD, Q, Matrix.mul_apply] using hdiag
    have hmul_nonneg : 0 ≤ (-1 / 2 + 1 / 2 * (u * (1 + 5 / 2 * u)⁻¹) * (1 / 2)) *
        (4 * (1 + 5 / 2 * u)) :=
      mul_nonneg (by linarith) (by linarith)
    have hsim : (-1 / 2 + 1 / 2 * (u * (1 + 5 / 2 * u)⁻¹) * (1 / 2)) * (4 * (1 + 5 / 2 * u)) =
        -(2 + 4 * u) := by
      have hne : 1 + 5 / 2 * u ≠ 0 := hden_pos.ne'
      field_simp
      ring
    linarith

/-- Disproof of the full equivalence claimed for the steady-state utility LMI even when
$\Sigma^d_\infty$ is itself the exact stabilizing Kalman DARE solution for an observable and
controllable `Fin 2` system with `Q > 0`. -/
theorem theorem1_counterexample_dare_target :
    let F : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 then 1 else (if j = 0 then 0 else 1)
    let H : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Q : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then 5 / 2 else -2) else (if j = 0 then -2 else 2)
    let SigmaD : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then 6 else 0) else (if j = 0 then 0 else 4)
    let UpsD : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then 1 / 2 else 0) else (if j = 0 then 0 else 1 / 4)
    let Ups : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then 224 / 195 else -136 / 195)
        else (if j = 0 then -136 / 195 else 194 / 195)
    let SigmaInf : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then 11 / 2 else -1 / 2) else (if j = 0 then -1 / 2 else 3)
    Matrix.IsObservable F H ∧
      Matrix.IsDetectable F H ∧
      Q.PosDef ∧
      Matrix.IsControllable F Q ∧
      Matrix.IsStabilizable F (CFC.sqrt Q) ∧
      SigmaD.PosDef ∧
      UpsD.PosDef ∧
      (H * SigmaD * Hᵀ).PosDef ∧
      Matrix.IsStabilizingKalmanDARE F H Q UpsD⁻¹ SigmaD ∧
      Matrix.kalmanSteadyCov F H Q UpsD⁻¹ = SigmaD ∧
      Ups.PosDef ∧
      Matrix.IsStabilizingKalmanDARE F H Q Ups⁻¹ SigmaInf ∧
      Matrix.kalmanSteadyCov F H Q Ups⁻¹ = SigmaInf ∧
      (SigmaD - SigmaInf).PosDef ∧
      UtilityCovFeasible F H Q SigmaD Ups ∧
      ¬ UtilityLMIFeasible F H Q SigmaD Ups := by
  intro F H Q SigmaD UpsD Ups SigmaInf
  have hObs : Matrix.IsObservable F H := by
    rw [Matrix.isObservable_iff_forall_eq_zero]
    intro x hx
    simpa [H] using hx 0
  have hDet : Matrix.IsDetectable F H := hObs.isDetectable
  have hQ : Q.PosDef :=
    posDef_fin_two_of (by norm_num [Q]) (by norm_num [Q]) (by norm_num [Q])
  have hCtrl : Matrix.IsControllable F Q := isControllable_of_posDef F hQ
  have hStab : Matrix.IsStabilizable F (CFC.sqrt Q) := isStabilizable_cfc_sqrt_of_posDef F hQ
  have hSigmaD : SigmaD.PosDef :=
    posDef_fin_two_of (by norm_num [SigmaD]) (by norm_num [SigmaD]) (by norm_num [SigmaD])
  have hUpsD : UpsD.PosDef :=
    posDef_fin_two_of (by norm_num [UpsD]) (by norm_num [UpsD]) (by norm_num [UpsD])
  have hL : (H * SigmaD * Hᵀ).PosDef := by
    simpa [H] using hSigmaD
  have hUps : Ups.PosDef :=
    posDef_fin_two_of (by norm_num [Ups]) (by norm_num [Ups]) (by norm_num [Ups])
  have hSigmaInf : SigmaInf.PosDef :=
    posDef_fin_two_of (by norm_num [SigmaInf]) (by norm_num [SigmaInf]) (by norm_num [SigmaInf])
  have hDiff : (SigmaD - SigmaInf).PosDef :=
    posDef_fin_two_of (by norm_num [SigmaD, SigmaInf]) (by norm_num [SigmaD, SigmaInf])
      (by norm_num [SigmaD, SigmaInf])
  -- Target DARE verification for `(SigmaD, UpsD⁻¹)`
  let RD : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 2 else 0) else (if j = 0 then 0 else 4)
  have hUpsDInv : UpsD⁻¹ = RD := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [UpsD, RD, Matrix.mul_apply]
  have hSDInv : (Matrix.kalmanInnovationCov H SigmaD RD)⁻¹ =
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then 1 / 8 else 0) else (if j = 0 then 0 else 1 / 8) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.kalmanInnovationCov_def]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [H, SigmaD, RD, Matrix.mul_apply] <;> norm_num
  have hdareD : Matrix.kalmanCovStep F H Q UpsD⁻¹ SigmaD = SigmaD := by
    rw [hUpsDInv, Matrix.kalmanCovStep_def, Matrix.kalmanCovUpdate_eq_sub, hSDInv]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [F, H, Q, SigmaD, Matrix.mul_apply] <;> norm_num
  let A₁ : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 1 / 4 else 1 / 2) else (if j = 0 then 0 else 1 / 2)
  have hcl₁ : F - F * Matrix.kalmanGain H SigmaD UpsD⁻¹ * H = A₁ := by
    rw [hUpsDInv, Matrix.kalmanGain_def, hSDInv]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [F, H, SigmaD, A₁, Matrix.mul_apply] <;> norm_num
  have hstab₁ : (F - F * Matrix.kalmanGain H SigmaD UpsD⁻¹ * H).IsSchurStable := by
    rw [hcl₁]
    exact isSchurStable_of_one_sub_transpose_mul_posDef
      (posDef_fin_two_of (by norm_num [A₁, Matrix.mul_apply])
        (by norm_num [A₁, Matrix.mul_apply]) (by norm_num [A₁, Matrix.mul_apply]))
  have hIsDARE_D : Matrix.IsStabilizingKalmanDARE F H Q UpsD⁻¹ SigmaD :=
    Matrix.isStabilizingKalmanDARE_iff.mpr ⟨hSigmaD.posSemidef, hdareD, hstab₁⟩
  have hSteadyD : Matrix.kalmanSteadyCov F H Q UpsD⁻¹ = SigmaD :=
    Matrix.eq_of_isStabilizingKalmanDARE hQ.posSemidef hUpsD.inv
      (Matrix.isStabilizingKalmanDARE_kalmanSteadyCov hQ.posSemidef hUpsD.inv hDet hStab)
      hIsDARE_D
  -- Counterexample DARE verification for `(SigmaInf, Ups⁻¹)`
  let R : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 97 / 64 else 17 / 16)
      else (if j = 0 then 17 / 16 else 7 / 4)
  have hUpsInv : Ups⁻¹ = R := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Ups, R, Matrix.mul_apply] <;> norm_num
  have hSInfInv : (Matrix.kalmanInnovationCov H SigmaInf R)⁻¹ =
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then 608 / 4225 else -72 / 4225)
        else (if j = 0 then -72 / 4225 else 898 / 4225) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.kalmanInnovationCov_def]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [H, SigmaInf, R, Matrix.mul_apply] <;> norm_num
  have hdareInf : Matrix.kalmanCovStep F H Q Ups⁻¹ SigmaInf = SigmaInf := by
    rw [hUpsInv, Matrix.kalmanCovStep_def, Matrix.kalmanCovUpdate_eq_sub, hSInfInv]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [F, H, Q, SigmaInf, Matrix.mul_apply] <;> norm_num
  let A₂ : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 21 / 65 else 36 / 65)
      else (if j = 0 then 8 / 65 else 23 / 65)
  have hcl₂ : F - F * Matrix.kalmanGain H SigmaInf Ups⁻¹ * H = A₂ := by
    rw [hUpsInv, Matrix.kalmanGain_def, hSInfInv]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [F, H, SigmaInf, A₂, Matrix.mul_apply] <;> norm_num
  have hstab₂ : (F - F * Matrix.kalmanGain H SigmaInf Ups⁻¹ * H).IsSchurStable := by
    rw [hcl₂]
    exact isSchurStable_of_one_sub_transpose_mul_posDef
      (posDef_fin_two_of (by norm_num [A₂, Matrix.mul_apply])
        (by norm_num [A₂, Matrix.mul_apply]) (by norm_num [A₂, Matrix.mul_apply]))
  have hIsDARE_Inf : Matrix.IsStabilizingKalmanDARE F H Q Ups⁻¹ SigmaInf :=
    Matrix.isStabilizingKalmanDARE_iff.mpr ⟨hSigmaInf.posSemidef, hdareInf, hstab₂⟩
  have hSteadyInf : Matrix.kalmanSteadyCov F H Q Ups⁻¹ = SigmaInf :=
    Matrix.eq_of_isStabilizingKalmanDARE hQ.posSemidef hUps.inv
      (Matrix.isStabilizingKalmanDARE_kalmanSteadyCov hQ.posSemidef hUps.inv hDet hStab)
      hIsDARE_Inf
  have hCovFeas : UtilityCovFeasible F H Q SigmaD Ups := by
    rw [utilityCovFeasible_iff, hSteadyInf]
    exact ⟨hUps, hDiff.posSemidef⟩
  have hNotLMI : ¬ UtilityLMIFeasible F H Q SigmaD Ups := by
    rw [utilityLMIFeasible_iff, utilityLMIBlock_def]
    rintro ⟨-, hBlock⟩
    have hSchur := (Matrix.posSemidef_kalmanUtilityLMI_iff_of_posDef F H
      hSigmaD.isHermitian.isSymm hUps hL).mp hBlock
    have hSD_R_inv : (Matrix.kalmanInnovationCov H SigmaD R)⁻¹ =
        Matrix.of fun i j ↦
          if i = 0 then (if j = 0 then 736 / 5387 else -136 / 5387)
          else (if j = 0 then -136 / 5387 else 962 / 5387) := by
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.kalmanInnovationCov_def]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [H, SigmaD, R, Matrix.mul_apply] <;> norm_num
    let D : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then 689 / 10774 else 1354 / 5387)
        else (if j = 0 then 1354 / 5387 else 4618 / 5387)
    have hDeq : SigmaD - Matrix.kalmanCovStep F H Q Ups⁻¹ SigmaD = D := by
      rw [hUpsInv, Matrix.kalmanCovStep_def, Matrix.kalmanCovUpdate_eq_sub, hSD_R_inv]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [F, H, Q, SigmaD, D, Matrix.mul_apply] <;> norm_num
    rw [hDeq] at hSchur
    exact not_posSemidef_fin_two_of_det_neg (by norm_num [D]) hSchur
  exact ⟨hObs, hDet, hQ, hCtrl, hStab, hSigmaD, hUpsD, hL, hIsDARE_D, hSteadyD,
    hUps, hIsDARE_Inf, hSteadyInf, hDiff, hCovFeas, hNotLMI⟩

/-- Counterexample showing that the stabilizing noiseless Kalman DARE (`R = 0`) solution
$\Sigma_\infty$ need not be strictly positive definite when the process noise covariance
$Q \succeq 0$ is singular, even when `(F, H)` is observable, `(F, G)` is controllable
(`Q = G * Gᵀ`), and `H * SigmaInf * Hᵀ` is positive definite. -/
theorem section3_1_noiseless_dare_singular_cov_counterexample :
    let F : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 0 else 1) else (if j = 0 then 1 else 0)
    let H : Matrix (Fin 1) (Fin 2) ℝ :=
      Matrix.of fun _ j ↦ if j = 0 then 1 else 0
    let G : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 1 else 0) else 0
    let Q : Matrix (Fin 2) (Fin 2) ℝ := G * Gᵀ
    let SigmaInf : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 1 else 0) else 0
    Matrix.IsObservable F H ∧
      Matrix.IsDetectable F H ∧
      Matrix.IsControllable F G ∧
      Matrix.IsStabilizable F G ∧
      Q.PosSemidef ∧
      CFC.sqrt Q = Q ∧
      Matrix.IsControllable F (CFC.sqrt Q) ∧
      Matrix.IsStabilizable F (CFC.sqrt Q) ∧
      (H * SigmaInf * Hᵀ).PosDef ∧
      Matrix.IsStabilizingNoiselessKalmanDARE F H Q SigmaInf ∧
      ¬ SigmaInf.PosDef := by
  intro F H G Q SigmaInf
  have hQ_eq : Q = SigmaInf := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Q, G, SigmaInf, Matrix.mul_apply]
  have hObs : Matrix.IsObservable F H := by
    rw [Matrix.isObservable_iff_forall_eq_zero]
    intro x hx
    have h0 := congrFun (hx 0) 0
    have h1 := congrFun (hx 1) 0
    simp [F, H, Matrix.mulVec, Matrix.mul_apply] at h0 h1
    ext i
    fin_cases i <;> assumption
  have hDet : Matrix.IsDetectable F H := hObs.isDetectable
  have hCtrlG : Matrix.IsControllable F G := by
    rw [Matrix.isControllable_iff, Submodule.eq_top_iff']
    intro x
    let v₀ : Fin 2 → ℝ := fun j ↦ if j = 0 then x 0 else 0
    let v₁ : Fin 2 → ℝ := fun j ↦ if j = 0 then x 1 else 0
    have hv₀ : (F ^ 0 * G) *ᵥ v₀ = fun i ↦ if i = 0 then x 0 else 0 := by
      ext i
      fin_cases i <;> simp [F, G, v₀, Matrix.mulVec, Matrix.mul_apply]
    have hv₁ : (F ^ 1 * G) *ᵥ v₁ = fun i ↦ if i = 0 then 0 else x 1 := by
      ext i
      fin_cases i <;> simp [F, G, v₁, Matrix.mulVec, Matrix.mul_apply]
    have hx_decomp : x = (F ^ 0 * G) *ᵥ v₀ + (F ^ 1 * G) *ᵥ v₁ := by
      rw [hv₀, hv₁]
      ext i
      fin_cases i <;> simp
    rw [hx_decomp]
    exact add_mem (Matrix.pow_mul_mulVec_mem_reachableSubmodule F G 0 v₀)
      (Matrix.pow_mul_mulVec_mem_reachableSubmodule F G 1 v₁)
  have hStabG : Matrix.IsStabilizable F G := hCtrlG.isStabilizable
  have hQ_psd : Q.PosSemidef := by
    dsimp only [Q]
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.posSemidef_self_mul_conjTranspose G
  have hQ_sq : Q * Q = Q := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hQ_eq, SigmaInf, Matrix.mul_apply]
  have hSqrtQ : CFC.sqrt Q = Q :=
    CFC.sqrt_unique hQ_sq (Matrix.nonneg_iff_posSemidef.mpr hQ_psd)
  have hCtrlSqrt : Matrix.IsControllable F (CFC.sqrt Q) := by
    rw [hSqrtQ, hQ_eq]
    exact hCtrlG
  have hStabSqrt : Matrix.IsStabilizable F (CFC.sqrt Q) := hCtrlSqrt.isStabilizable
  have hHS : (H * SigmaInf * Hᵀ).PosDef := by
    refine posDef_fin_one_of ?_
    simp [H, SigmaInf, Matrix.mul_apply]
  have hS0Inv : (Matrix.kalmanInnovationCov H SigmaInf 0)⁻¹ = 1 := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.kalmanInnovationCov_def, add_zero]
    ext i j
    fin_cases i
    fin_cases j
    simp [H, SigmaInf, Matrix.mul_apply]
  have hdare : Matrix.kalmanCovStep F H Q 0 SigmaInf = SigmaInf := by
    rw [Matrix.kalmanCovStep_def, Matrix.kalmanCovUpdate_eq_sub, hS0Inv]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hQ_eq, F, H, SigmaInf, Matrix.mul_apply]
  let A_cl : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 0 else 1) else 0
  have hcl : F - F * Matrix.kalmanGain H SigmaInf 0 * H = A_cl := by
    rw [Matrix.kalmanGain_def, hS0Inv]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [F, H, SigmaInf, A_cl, Matrix.mul_apply]
  have hAcl2 : A_cl ^ 2 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A_cl, sq, Matrix.mul_apply]
  have hstab_cl : (F - F * Matrix.kalmanGain H SigmaInf 0 * H).IsSchurStable := by
    rw [hcl]
    exact IsNilpotent.isSchurStable ⟨2, hAcl2⟩
  have hIsNoiseless : Matrix.IsStabilizingNoiselessKalmanDARE F H Q SigmaInf := by
    rw [Matrix.isStabilizingNoiselessKalmanDARE_iff]
    exact ⟨hQ_eq ▸ hQ_psd, hHS, hdare, hstab_cl⟩
  have hNotPosDef : ¬ SigmaInf.PosDef := by
    intro hPos
    have h11 : 0 < SigmaInf 1 1 := hPos.diag_pos
    simp [SigmaInf] at h11
  exact ⟨hObs, hDet, hCtrlG, hStabG, hQ_psd, hSqrtQ, hCtrlSqrt, hStabSqrt, hHS,
    hIsNoiseless, hNotPosDef⟩

/-- Counterexample separating predicted-covariance privacy feasibility (`PrivacyLMIFeasible` and
`PrivacyCovFeasible` for $\Sigma_{k+1}^- \succeq \Sigma^d$) from posterior-covariance privacy
feasibility (`PrivacyPosteriorCovFeasible` and `PrivacyPosteriorLMIFeasible` for
$\Sigma^+ \succeq \Sigma^d$) at both step $k$ and step $k + 1$ on an observable and controllable
`Fin 2` system with strictly positive-definite `Q`, `Rs`, `SigmaK`, `SigmaD`, and `Rp`. -/
theorem section4_predicted_vs_posterior_privacy_counterexample :
    let F : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then 1 / 3 else 2 / 3) else (if j = 0 then -4 / 3 else 1 / 3)
    let H : Matrix (Fin 1) (Fin 2) ℝ :=
      Matrix.of fun _ j ↦ if j = 0 then 1 else 0
    let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Rs : Matrix (Fin 1) (Fin 1) ℝ := 1
    let SigmaK : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
    let SigmaD : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then 3 / 2 else 0) else (if j = 0 then 0 else 2)
    let Rp : Matrix (Fin 1) (Fin 1) ℝ := 1
    Matrix.IsObservable F H ∧
      Matrix.IsDetectable F H ∧
      Q.PosDef ∧
      Matrix.IsControllable F Q ∧
      Matrix.IsStabilizable F (CFC.sqrt Q) ∧
      Rs.PosDef ∧
      SigmaK.PosDef ∧
      SigmaD.PosDef ∧
      Rp.PosDef ∧
      PrivacyLMIFeasible F H Q Rs SigmaK SigmaD Rp ∧
      PrivacyCovFeasible F H Q Rs SigmaK SigmaD Rp ∧
      ¬ PrivacyPosteriorCovFeasible H Rs SigmaK SigmaD Rp ∧
      ¬ PrivacyPosteriorLMIFeasible H Rs SigmaK SigmaD Rp ∧
      ¬ PrivacyPosteriorCovFeasible H Rs
        (Matrix.kalmanCovStep F H Q (Rs + Rp) SigmaK) SigmaD Rp ∧
      ¬ PrivacyPosteriorLMIFeasible H Rs
        (Matrix.kalmanCovStep F H Q (Rs + Rp) SigmaK) SigmaD Rp := by
  intro F H Q Rs SigmaK SigmaD Rp
  have hObs : Matrix.IsObservable F H := by
    rw [Matrix.isObservable_iff_forall_eq_zero]
    intro x hx
    have h0 : x 0 = 0 := by
      simpa [F, H, Matrix.mulVec, Matrix.mul_apply] using congrFun (hx 0) 0
    have h1 : 3⁻¹ * x 0 + 2 / 3 * x 1 = 0 := by
      simpa [F, H, Matrix.mulVec, Matrix.mul_apply] using congrFun (hx 1) 0
    have hx1 : x 1 = 0 := by linarith
    ext i
    fin_cases i
    · exact h0
    · exact hx1
  have hDet : Matrix.IsDetectable F H := hObs.isDetectable
  have hQ : Q.PosDef := Matrix.PosDef.one
  have hCtrl : Matrix.IsControllable F Q := isControllable_of_posDef F hQ
  have hStab : Matrix.IsStabilizable F (CFC.sqrt Q) := isStabilizable_cfc_sqrt_of_posDef F hQ
  have hRs : Rs.PosDef := Matrix.PosDef.one
  have hSigmaK : SigmaK.PosDef := Matrix.PosDef.one.smul (by norm_num)
  have hSigmaD : SigmaD.PosDef :=
    posDef_fin_two_of (by norm_num [SigmaD]) (by norm_num [SigmaD]) (by norm_num [SigmaD])
  have hRp : Rp.PosDef := Matrix.PosDef.one
  have hS : (H * SigmaK * Hᵀ + Rs + Rp).PosDef := by
    refine posDef_fin_one_of ?_
    simp [H, SigmaK, Rs, Rp, Matrix.mul_apply]
    norm_num
  have hSkInv : (Matrix.kalmanInnovationCov H SigmaK (Rs + Rp))⁻¹ =
      Matrix.of fun _ _ : Fin 1 ↦ 1 / 4 := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.kalmanInnovationCov_def]
    ext i j
    fin_cases i
    fin_cases j
    simp [H, SigmaK, Rs, Rp, Matrix.mul_apply]
    norm_num
  let PostK : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 1 else 0) else (if j = 0 then 0 else 2)
  have hPostK : Matrix.kalmanCovUpdate H SigmaK (Rs + Rp) = PostK := by
    rw [Matrix.kalmanCovUpdate_eq_sub, hSkInv]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [H, SigmaK, PostK, Matrix.mul_apply]; norm_num
  let PredK1 : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 2 else 0) else (if j = 0 then 0 else 3)
  have hPredK1 : Matrix.kalmanCovStep F H Q (Rs + Rp) SigmaK = PredK1 := by
    rw [Matrix.kalmanCovStep_def, hPostK]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [F, Q, PostK, PredK1, Matrix.mul_apply] <;> norm_num
  have hCovFeas : PrivacyCovFeasible F H Q Rs SigmaK SigmaD Rp := by
    rw [privacyCovFeasible_iff, hPredK1]
    refine ⟨hRp.posSemidef, posSemidef_fin_two_of (by norm_num [PredK1, SigmaD])
      (by norm_num [PredK1, SigmaD]) (by norm_num [PredK1, SigmaD])
      (by norm_num [PredK1, SigmaD])⟩
  have hLMIFeas : PrivacyLMIFeasible F H Q Rs SigmaK SigmaD Rp :=
    (privacyLMIFeasible_iff_privacyCovFeasible F H Q Rs SigmaK SigmaD
      hSigmaK.isHermitian.isSymm hS).mpr hCovFeas
  have hNotPostCov : ¬ PrivacyPosteriorCovFeasible H Rs SigmaK SigmaD Rp := by
    rw [privacyPosteriorCovFeasible_iff, hPostK]
    rintro ⟨-, hPos⟩
    have h00 : 0 ≤ (PostK - SigmaD) 0 0 := hPos.diag_nonneg
    simp [PostK, SigmaD] at h00
    norm_num at h00
  have hNotPostLMI : ¬ PrivacyPosteriorLMIFeasible H Rs SigmaK SigmaD Rp := by
    rw [privacyPosteriorLMIFeasible_iff_privacyPosteriorCovFeasible
      H Rs SigmaK SigmaD hSigmaK.isHermitian.isSymm hS]
    exact hNotPostCov
  have hPredK1_pos : PredK1.PosDef :=
    posDef_fin_two_of (by norm_num [PredK1]) (by norm_num [PredK1]) (by norm_num [PredK1])
  have hS1 : (H * PredK1 * Hᵀ + Rs + Rp).PosDef := by
    refine posDef_fin_one_of ?_
    simp [H, PredK1, Rs, Rp, Matrix.mul_apply]
    norm_num
  have hSk1Inv : (Matrix.kalmanInnovationCov H PredK1 (Rs + Rp))⁻¹ =
      Matrix.of fun _ _ : Fin 1 ↦ 1 / 4 := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.kalmanInnovationCov_def]
    ext i j
    fin_cases i
    fin_cases j
    simp [H, PredK1, Rs, Rp, Matrix.mul_apply]
    norm_num
  let PostK1 : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 1 else 0) else (if j = 0 then 0 else 3)
  have hPostK1 : Matrix.kalmanCovUpdate H PredK1 (Rs + Rp) = PostK1 := by
    rw [Matrix.kalmanCovUpdate_eq_sub, hSk1Inv]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [H, PredK1, PostK1, Matrix.mul_apply]; norm_num
  have hNotPostCov1 : ¬ PrivacyPosteriorCovFeasible H Rs
      (Matrix.kalmanCovStep F H Q (Rs + Rp) SigmaK) SigmaD Rp := by
    rw [hPredK1, privacyPosteriorCovFeasible_iff, hPostK1]
    rintro ⟨-, hPos⟩
    have h00 : 0 ≤ (PostK1 - SigmaD) 0 0 := hPos.diag_nonneg
    simp [PostK1, SigmaD] at h00
    norm_num at h00
  have hNotPostLMI1 : ¬ PrivacyPosteriorLMIFeasible H Rs
      (Matrix.kalmanCovStep F H Q (Rs + Rp) SigmaK) SigmaD Rp := by
    rw [hPredK1, privacyPosteriorLMIFeasible_iff_privacyPosteriorCovFeasible
      H Rs PredK1 SigmaD hPredK1_pos.isHermitian.isSymm hS1]
    rw [hPredK1] at hNotPostCov1
    exact hNotPostCov1
  exact ⟨hObs, hDet, hQ, hCtrl, hStab, hRs, hSigmaK, hSigmaD, hRp,
    hLMIFeas, hCovFeas, hNotPostCov, hNotPostLMI, hNotPostCov1, hNotPostLMI1⟩

/-- Exact rational arithmetic verification of the spatial covariance lower-bound conversion
$\Sigma_{\mathbf{x}\mathbf{x}}^{\mathrm{lb}} = U^{-1}
\Sigma_{\mathbf{x}^p\mathbf{x}^p}^{\mathrm{lb}} (U^{-1})^\top$ for $n_r = 425, n_c = 570$,
showing that the exact diagonal entries are `6099 / 2256250 ∈ (0.0027031, 0.0027032)` and
`109782 / 22578125 ∈ (0.0048623, 0.0048624)`, strictly exceeding the rounded values `2.693e-3`
and `4.845e-3`. -/
theorem section5_1_spatial_conversion_exact :
    let nr : ℝ := 425
    let nc : ℝ := 570
    let U : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then 0 else nr / 4) else (if j = 0 then -nc / 4 else 0)
    let SigmaXP : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.diagonal ![54891 / 1000, 54891 / 1000]
    let SigmaXX : Matrix (Fin 2) (Fin 2) ℝ := U⁻¹ * SigmaXP * (U⁻¹)ᵀ
    IsUnit U ∧
      U * SigmaXX * Uᵀ = SigmaXP ∧
      SigmaXX = Matrix.diagonal ![6099 / 2256250, 109782 / 22578125] ∧
      SigmaXX.PosDef ∧
      SigmaXX 0 0 ∈ Set.Ioo (27031 / 10000000 : ℝ) (27032 / 10000000) ∧
      SigmaXX 1 1 ∈ Set.Ioo (48623 / 10000000 : ℝ) (48624 / 10000000) ∧
      (2693 / 1000000 : ℝ) < SigmaXX 0 0 ∧
      (4845 / 1000000 : ℝ) < SigmaXX 1 1 := by
  intro nr nc U SigmaXP SigmaXX
  let V : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 0 else -4 / nc) else (if j = 0 then 4 / nr else 0)
  have hUV : U * V = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [U, V, nr, nc, Matrix.mul_apply]; norm_num
  have hVU : V * U = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [U, V, nr, nc, Matrix.mul_apply]; norm_num
  have hUnitU : IsUnit U := ⟨⟨U, V, hUV, hVU⟩, rfl⟩
  have hUInv : U⁻¹ = V := Matrix.inv_eq_right_inv hUV
  have hSigmaXX_eq : SigmaXX = Matrix.diagonal ![6099 / 2256250, 109782 / 22578125] := by
    change U⁻¹ * SigmaXP * (U⁻¹)ᵀ = _
    rw [hUInv]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [V, SigmaXP, nr, nc, Matrix.mul_apply] <;> norm_num
  have hConj : U * SigmaXX * Uᵀ = SigmaXP := by
    change U * (U⁻¹ * SigmaXP * (U⁻¹)ᵀ) * Uᵀ = SigmaXP
    rw [hUInv]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [U, V, SigmaXP, nr, nc, Matrix.mul_apply] <;> norm_num
  have hPosDef : SigmaXX.PosDef := by
    rw [hSigmaXX_eq, Matrix.posDef_diagonal_iff]
    intro i
    fin_cases i <;> norm_num
  have h00_mem : SigmaXX 0 0 ∈ Set.Ioo (27031 / 10000000 : ℝ) (27032 / 10000000) := by
    rw [hSigmaXX_eq]
    refine ⟨?_, ?_⟩ <;> norm_num
  have h11_mem : SigmaXX 1 1 ∈ Set.Ioo (48623 / 10000000 : ℝ) (48624 / 10000000) := by
    rw [hSigmaXX_eq]
    refine ⟨?_, ?_⟩ <;> norm_num
  have h00_gt : (2693 / 1000000 : ℝ) < SigmaXX 0 0 := by
    rw [hSigmaXX_eq]
    norm_num
  have h11_gt : (4845 / 1000000 : ℝ) < SigmaXX 1 1 := by
    rw [hSigmaXX_eq]
    norm_num
  exact ⟨hUnitU, hConj, hSigmaXX_eq, hPosDef, h00_mem, h11_mem, h00_gt, h11_gt⟩

end Papers.arxiv_2006_08098
