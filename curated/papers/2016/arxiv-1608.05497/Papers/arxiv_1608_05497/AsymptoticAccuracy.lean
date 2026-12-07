module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanat Biswas, Li Qiao, Andrew Dempster, "A
   Novel a priori State Computation Strategy for the Unscented Kalman Filter to Improve
   Computational Efficiency", arXiv:1608.05497 (v1), https://arxiv.org/abs/1608.05497, DOI:
   https://doi.org/10.1109/TAC.2016.2599291. Original paper copyright (c) 2016 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_1608_05497.ExactErrorDecomposition

/-!
# Asymptotic Taylor Accuracy of SPUKF and Multi-Dimensional Richardson Extrapolation (ESPUKF)

Rigorous asymptotic error analysis for the Single Propagation Unscented Kalman Filter (SPUKF,
second-order $O(\varepsilon^2)$ accuracy) and the Extrapolated Single Propagation Unscented
Kalman Filter (ESPUKF, third-order $O(\varepsilon^3)$ accuracy via multi-dimensional Richardson
extrapolation).

## Main declarations

* `Papers.arxiv_1608_05497.spukfApproxPoint_sub_isBigO`:
  pointwise $O(\|\bm{v}\|^2)$ error bound for the first-order SPUKF propagation operator under
  `PeanoTaylor.IteratedDifferentiableAt 2 G y₀`.
* `Papers.arxiv_1608_05497.richardsonExtrap_sub_isBigO`:
  cancellation of first- and second-order Taylor terms and $O(\|\bm{v}\|^3)$ error bound for
  the two-stage multi-dimensional Richardson extrapolation $2 N_2(\bm{v}/2) - N_1(\bm{v})$ under
  `PeanoTaylor.IteratedDifferentiableAt 3 G y₀`.
* `Papers.arxiv_1608_05497.meanError_isBigO`,
  `Papers.arxiv_1608_05497.crossCovError_isBigO`,
  `Papers.arxiv_1608_05497.measPointError_isBigO`,
  `Papers.arxiv_1608_05497.kalmanGainError_isBigO`,
  `Papers.arxiv_1608_05497.postMeanError_isBigO`,
  `Papers.arxiv_1608_05497.postCovError_isBigO`:
  general $O(|\varepsilon|^p)$ propagation of sigma-point truncation errors through predicted
  mean, predicted covariance, measurement prediction, cross-covariance, innovation covariance,
  Kalman gain, posterior state estimate, and posterior error covariance.
* `Papers.arxiv_1608_05497.approxFilter_postError_isBigO`,
  `Papers.arxiv_1608_05497.spukf_postError_isBigO`,
  `Papers.arxiv_1608_05497.espukf_postError_isBigO`:
  end-to-end $O(\varepsilon^2)$ (SPUKF) and $O(\varepsilon^3)$ (ESPUKF) posterior state and
  covariance error theorems.

## Source correspondence

* Sections III-A-1 and III-A-2 (`Proposed_Strategy.tex`, `arXiv:1608.05497v1`): second-order
  Taylor error conclusions for the SPUKF predicted mean, predicted covariance, cross-covariance,
  innovation covariance, Kalman gain, posterior mean, and posterior covariance.
* Section III-B (`richardson.tex`): eqs. (39), (41), and (43), and third-order Taylor accuracy
  of the ESPUKF.

## Formalization notes

* Section III-B, eq. (43) in `richardson.tex` applies a heuristic midpoint substitution giving
  leading cubic remainder coefficient $-(1/2) D^3 / 3!$ instead of the exact midpoint remainder
  $+(1/4) D^3 / 3!$; the paper's $O(\|\bm{v}\|^3)$ accuracy claim holds unconditionally and is
  proved directly from `PeanoTaylor.IteratedDifferentiableAt 3 G y₀`.
-/

@[expose] public section

namespace Papers.arxiv_1608_05497

noncomputable section

open Asymptotics Filter Matrix PaperLib.PeanoTaylor PaperLib.Quadrature Topology
open scoped Matrix.Norms.Elementwise

/-! ### 1. Pointwise Taylor error bounds for SPUKF and Richardson extrapolation -/

section PointwiseTaylor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The SPUKF first-order Taylor propagation $G(\bm{y}_0) + DG(\bm{y}_0)(\bm{v})$ has
$O(\|\bm{v}\|^2)$ error as $\bm{v} \to 0$ whenever $G$ is twice Fréchet differentiable at
$\bm{y}_0$. -/
theorem spukfApproxPoint_sub_isBigO {G : E → E} {y₀ : E}
    (hG : IteratedDifferentiableAt 2 G y₀) :
    (fun v : E ↦ G (y₀ + v) - spukfApproxPoint G y₀ v) =O[𝓝 0] fun v : E ↦ ‖v‖ ^ 2 := by
  have htend : Tendsto (fun v : E ↦ y₀ + v) (𝓝 0) (𝓝 y₀) := by
    simpa using (tendsto_const_nhds (x := y₀)).add
      (tendsto_id : Tendsto (fun v : E ↦ v) (𝓝 0) (𝓝 0))
  have hlo : (fun v : E ↦ G (y₀ + v) - peanoTaylorPoly G 2 y₀ (y₀ + v)) =o[𝓝 0]
      fun v : E ↦ ‖v‖ ^ 2 := by
    simpa [Function.comp_def, add_sub_cancel_left] using
      (hG.taylor_isLittleO (by omega : 1 ≤ 2)).comp_tendsto htend
  have hquad : (fun v : E ↦ (2 : ℝ)⁻¹ • fderiv ℝ (fderiv ℝ G) y₀ v v) =O[𝓝 0]
      fun v : E ↦ ‖v‖ ^ 2 := by
    refine IsBigO.of_bound ((2 : ℝ)⁻¹ * ‖fderiv ℝ (fderiv ℝ G) y₀‖)
      (Filter.Eventually.of_forall ?_)
    intro v
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg v) 2)]
    calc
      ‖(2 : ℝ)⁻¹ • fderiv ℝ (fderiv ℝ G) y₀ v v‖
        = (2 : ℝ)⁻¹ * ‖fderiv ℝ (fderiv ℝ G) y₀ v v‖ := by
            rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      _ ≤ (2 : ℝ)⁻¹ * (‖fderiv ℝ (fderiv ℝ G) y₀ v‖ * ‖v‖) := by
            gcongr
            exact (fderiv ℝ (fderiv ℝ G) y₀ v).le_opNorm v
      _ ≤ (2 : ℝ)⁻¹ * (‖fderiv ℝ (fderiv ℝ G) y₀‖ * ‖v‖ * ‖v‖) := by
            gcongr
            exact (fderiv ℝ (fderiv ℝ G) y₀).le_opNorm v
      _ = (2 : ℝ)⁻¹ * ‖fderiv ℝ (fderiv ℝ G) y₀‖ * ‖v‖ ^ 2 := by ring
  have hdiff : ∀ v : E, G (y₀ + v) - spukfApproxPoint G y₀ v =
      (G (y₀ + v) - peanoTaylorPoly G 2 y₀ (y₀ + v)) +
        (2 : ℝ)⁻¹ • fderiv ℝ (fderiv ℝ G) y₀ v v := by
    intro v
    rw [peanoTaylorPoly_two, spukfApproxPoint_def, add_sub_cancel_left]
    abel
  simpa only [← hdiff] using hlo.isBigO.add hquad

private lemma richardson_second_order_cancel {G : E → E} {y₀ : E} (v : E) :
    peanoTaylorPoly G 2 y₀ (y₀ + v) - richardsonExtrap G y₀ v =
      -(2 : ℝ) • (fderiv ℝ G (y₀ + (2 : ℝ)⁻¹ • v) ((2 : ℝ)⁻¹ • v) -
        ((2 : ℝ)⁻¹ • fderiv ℝ G y₀ v + (4 : ℝ)⁻¹ • fderiv ℝ (fderiv ℝ G) y₀ v v)) := by
  rw [peanoTaylorPoly_two, richardsonExtrap_def, richardsonN2_def, richardsonN1_def,
    add_sub_cancel_left]
  have h1 : fderiv ℝ G y₀ ((2 : ℝ)⁻¹ • v) = (2 : ℝ)⁻¹ • fderiv ℝ G y₀ v :=
    map_smul _ _ _
  have h2 : fderiv ℝ (fderiv ℝ G) y₀ ((2 : ℝ)⁻¹ • v) ((2 : ℝ)⁻¹ • v) =
      (4 : ℝ)⁻¹ • fderiv ℝ (fderiv ℝ G) y₀ v v := by
    rw [map_smul, map_smul, smul_apply, smul_smul]
    norm_num
  rw [h1]
  module

/-- Two-stage multi-dimensional Richardson extrapolation $2 N_2(\bm{v}/2) - N_1(\bm{v})$
cancels both the first-order and second-order Taylor terms of $G(\bm{y}_0 + \bm{v})$, yielding
an $O(\|\bm{v}\|^3)$ error bound whenever $G$ is three times Fréchet differentiable at
$\bm{y}_0$. -/
theorem richardsonExtrap_sub_isBigO {G : E → E} {y₀ : E}
    (hG : IteratedDifferentiableAt 3 G y₀) :
    (fun v : E ↦ G (y₀ + v) - richardsonExtrap G y₀ v) =O[𝓝 0] fun v : E ↦ ‖v‖ ^ 3 := by
  have htend1 : Tendsto (fun v : E ↦ y₀ + v) (𝓝 0) (𝓝 y₀) := by
    simpa using (tendsto_const_nhds (x := y₀)).add
      (tendsto_id : Tendsto (fun v : E ↦ v) (𝓝 0) (𝓝 0))
  have hlo3 : (fun v : E ↦ G (y₀ + v) - peanoTaylorPoly G 3 y₀ (y₀ + v)) =o[𝓝 0]
      fun v : E ↦ ‖v‖ ^ 3 := by
    simpa [Function.comp_def, add_sub_cancel_left] using
      (hG.taylor_isLittleO (by omega : 1 ≤ 3)).comp_tendsto htend1
  have hcub : (fun v : E ↦ ((6 : ℝ)⁻¹ • iteratedFDeriv ℝ 3 G y₀ (fun _ : Fin 3 ↦ v))) =O[𝓝 0]
      fun v : E ↦ ‖v‖ ^ 3 := by
    refine IsBigO.of_bound ((6 : ℝ)⁻¹ * ‖iteratedFDeriv ℝ 3 G y₀‖)
      (Filter.Eventually.of_forall fun v ↦ ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg v) 3)]
    calc
      ‖(6 : ℝ)⁻¹ • iteratedFDeriv ℝ 3 G y₀ (fun _ : Fin 3 ↦ v)‖
        = (6 : ℝ)⁻¹ * ‖iteratedFDeriv ℝ 3 G y₀ (fun _ : Fin 3 ↦ v)‖ := by
            rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      _ ≤ (6 : ℝ)⁻¹ * (‖iteratedFDeriv ℝ 3 G y₀‖ * ∏ _i : Fin 3, ‖v‖) := by
            gcongr
            exact (iteratedFDeriv ℝ 3 G y₀).le_opNorm _
      _ = (6 : ℝ)⁻¹ * ‖iteratedFDeriv ℝ 3 G y₀‖ * ‖v‖ ^ 3 := by
            simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            ring
  have hG2 : (fun v : E ↦ G (y₀ + v) - peanoTaylorPoly G 2 y₀ (y₀ + v)) =O[𝓝 0]
      fun v : E ↦ ‖v‖ ^ 3 := by
    have hsplit : ∀ v : E, G (y₀ + v) - peanoTaylorPoly G 2 y₀ (y₀ + v) =
        (G (y₀ + v) - peanoTaylorPoly G 3 y₀ (y₀ + v)) +
          ((6 : ℝ)⁻¹ • iteratedFDeriv ℝ 3 G y₀ (fun _ : Fin 3 ↦ v)) := by
      intro v
      rw [peanoTaylorPoly_succ G 2 y₀ (y₀ + v), add_sub_cancel_left]
      norm_num
      abel
    simpa only [← hsplit] using hlo3.isBigO.add hcub
  have hDG : IteratedDifferentiableAt 2 (fderiv ℝ G) y₀ := hG.fderiv (by omega)
  have htend2 : Tendsto (fun v : E ↦ y₀ + (2 : ℝ)⁻¹ • v) (𝓝 0) (𝓝 y₀) := by
    simpa using (tendsto_const_nhds (x := y₀)).add
      ((tendsto_id : Tendsto (fun v : E ↦ v) (𝓝 0) (𝓝 0)).const_smul (2 : ℝ)⁻¹)
  have hDG_O2 : (fun v : E ↦ fderiv ℝ G (y₀ + (2 : ℝ)⁻¹ • v) -
      peanoTaylorPoly (fderiv ℝ G) 1 y₀ (y₀ + (2 : ℝ)⁻¹ • v)) =O[𝓝 0]
      fun v : E ↦ ‖(2 : ℝ)⁻¹ • v‖ ^ 2 := by
    have hlo2 : (fun v : E ↦ fderiv ℝ G (y₀ + (2 : ℝ)⁻¹ • v) -
        peanoTaylorPoly (fderiv ℝ G) 2 y₀ (y₀ + (2 : ℝ)⁻¹ • v)) =o[𝓝 0]
        fun v : E ↦ ‖(2 : ℝ)⁻¹ • v‖ ^ 2 := by
      simpa [Function.comp_def, add_sub_cancel_left] using
        (hDG.taylor_isLittleO (by omega : 1 ≤ 2)).comp_tendsto htend2
    have hquad2 : (fun v : E ↦ (2 : ℝ)⁻¹ • fderiv ℝ (fderiv ℝ (fderiv ℝ G)) y₀
        ((2 : ℝ)⁻¹ • v) ((2 : ℝ)⁻¹ • v)) =O[𝓝 0] fun v : E ↦ ‖(2 : ℝ)⁻¹ • v‖ ^ 2 := by
      refine IsBigO.of_bound ((2 : ℝ)⁻¹ * ‖fderiv ℝ (fderiv ℝ (fderiv ℝ G)) y₀‖)
        (Filter.Eventually.of_forall fun v ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      calc
        ‖(2 : ℝ)⁻¹ • fderiv ℝ (fderiv ℝ (fderiv ℝ G)) y₀ ((2 : ℝ)⁻¹ • v) ((2 : ℝ)⁻¹ • v)‖
          = (2 : ℝ)⁻¹ * ‖fderiv ℝ (fderiv ℝ (fderiv ℝ G)) y₀ ((2 : ℝ)⁻¹ • v) ((2 : ℝ)⁻¹ • v)‖ := by
              rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
        _ ≤ (2 : ℝ)⁻¹ * (‖fderiv ℝ (fderiv ℝ (fderiv ℝ G)) y₀ ((2 : ℝ)⁻¹ • v)‖ *
              ‖(2 : ℝ)⁻¹ • v‖) := by
              gcongr
              exact (fderiv ℝ (fderiv ℝ (fderiv ℝ G)) y₀ ((2 : ℝ)⁻¹ • v)).le_opNorm _
        _ ≤ (2 : ℝ)⁻¹ * (‖fderiv ℝ (fderiv ℝ (fderiv ℝ G)) y₀‖ *
              ‖(2 : ℝ)⁻¹ • v‖ * ‖(2 : ℝ)⁻¹ • v‖) := by
              gcongr
              exact (fderiv ℝ (fderiv ℝ (fderiv ℝ G)) y₀).le_opNorm _
        _ = (2 : ℝ)⁻¹ * ‖fderiv ℝ (fderiv ℝ (fderiv ℝ G)) y₀‖ * ‖(2 : ℝ)⁻¹ • v‖ ^ 2 := by ring
    have hpoly2 : ∀ v : E, fderiv ℝ G (y₀ + (2 : ℝ)⁻¹ • v) -
        peanoTaylorPoly (fderiv ℝ G) 1 y₀ (y₀ + (2 : ℝ)⁻¹ • v) =
        (fderiv ℝ G (y₀ + (2 : ℝ)⁻¹ • v) -
          peanoTaylorPoly (fderiv ℝ G) 2 y₀ (y₀ + (2 : ℝ)⁻¹ • v)) +
        (2 : ℝ)⁻¹ • fderiv ℝ (fderiv ℝ (fderiv ℝ G)) y₀ ((2 : ℝ)⁻¹ • v) ((2 : ℝ)⁻¹ • v) := by
      intro v
      rw [peanoTaylorPoly_two, peanoTaylorPoly_one, add_sub_cancel_left]
      abel
    simpa only [← hpoly2] using hlo2.isBigO.add hquad2
  have hmid : (fun v : E ↦ peanoTaylorPoly G 2 y₀ (y₀ + v) - richardsonExtrap G y₀ v) =O[𝓝 0]
      fun v : E ↦ ‖v‖ ^ 3 := by
    rw [isBigO_iff] at hDG_O2 ⊢
    obtain ⟨C, hC⟩ := hDG_O2
    refine ⟨(2 : ℝ) * (C * (8 : ℝ)⁻¹), ?_⟩
    filter_upwards [hC] with v hv
    rw [richardson_second_order_cancel, norm_smul, norm_neg, Real.norm_of_nonneg (by norm_num),
      Real.norm_of_nonneg (pow_nonneg (norm_nonneg v) 3)]
    have hrew : peanoTaylorPoly (fderiv ℝ G) 1 y₀ (y₀ + (2 : ℝ)⁻¹ • v) ((2 : ℝ)⁻¹ • v) =
        (2 : ℝ)⁻¹ • fderiv ℝ G y₀ v + (4 : ℝ)⁻¹ • fderiv ℝ (fderiv ℝ G) y₀ v v := by
      rw [peanoTaylorPoly_one, add_sub_cancel_left, add_apply]
      simp only [map_smul, smul_apply, smul_smul]
      norm_num
    rw [← hrew, ← sub_apply]
    have hhalf : ‖(2 : ℝ)⁻¹ • v‖ = (2 : ℝ)⁻¹ * ‖v‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    calc
      2 * ‖(fderiv ℝ G (y₀ + (2 : ℝ)⁻¹ • v) -
            peanoTaylorPoly (fderiv ℝ G) 1 y₀ (y₀ + (2 : ℝ)⁻¹ • v)) ((2 : ℝ)⁻¹ • v)‖
        ≤ 2 * (‖fderiv ℝ G (y₀ + (2 : ℝ)⁻¹ • v) -
              peanoTaylorPoly (fderiv ℝ G) 1 y₀ (y₀ + (2 : ℝ)⁻¹ • v)‖ *
            ‖(2 : ℝ)⁻¹ • v‖) := by
            gcongr
            exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ 2 * ((C * ‖(2 : ℝ)⁻¹ • v‖ ^ 2) * ‖(2 : ℝ)⁻¹ • v‖) := by
            gcongr
            simpa [Real.norm_of_nonneg (sq_nonneg _)] using hv
      _ = 2 * (C * (8 : ℝ)⁻¹) * ‖v‖ ^ 3 := by
            rw [hhalf]; ring
  have htotal : ∀ v : E, G (y₀ + v) - richardsonExtrap G y₀ v =
      (G (y₀ + v) - peanoTaylorPoly G 2 y₀ (y₀ + v)) +
        (peanoTaylorPoly G 2 y₀ (y₀ + v) - richardsonExtrap G y₀ v) := by
    intro v; abel
  simpa only [← htotal] using hG2.add hmid

end PointwiseTaylor

/-! ### 2. Matrix sup-norm inequalities and inversion continuity -/

section MatrixNorms

private lemma norm_vecMulVec_le {n m : ℕ} (u : Fin n → ℝ) (v : Fin m → ℝ) :
    ‖vecMulVec u v‖ ≤ ‖u‖ * ‖v‖ := by
  rw [Matrix.norm_le_iff (by positivity)]
  intro r c
  simp only [vecMulVec_apply, Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (norm_le_pi_norm u r) (norm_le_pi_norm v c) (abs_nonneg _) (norm_nonneg _)

private lemma norm_matrix_mul_le {n k m : ℕ} (A : Matrix (Fin n) (Fin k) ℝ)
    (B : Matrix (Fin k) (Fin m) ℝ) :
    ‖A * B‖ ≤ (k : ℝ) * ‖A‖ * ‖B‖ := by
  rw [Matrix.norm_le_iff (by positivity)]
  intro r c
  simp only [Matrix.mul_apply, Real.norm_eq_abs]
  calc
    |∑ j : Fin k, A r j * B j c|
      ≤ ∑ j : Fin k, |A r j * B j c| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin k, ‖A‖ * ‖B‖ := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul]
          have hA : |A r j| ≤ ‖A‖ := by simpa using Matrix.norm_apply_le_norm A (i := r) (j := j)
          have hB : |B j c| ≤ ‖B‖ := by simpa using Matrix.norm_apply_le_norm B (i := j) (j := c)
          exact mul_le_mul hA hB (abs_nonneg _) (norm_nonneg _)
    _ = (k : ℝ) * ‖A‖ * ‖B‖ := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, mul_assoc]

private lemma norm_mulVec_le {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (x : Fin m → ℝ) :
    ‖A *ᵥ x‖ ≤ (m : ℝ) * ‖A‖ * ‖x‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro r
  simp only [mulVec, dotProduct, Real.norm_eq_abs]
  calc
    |∑ j : Fin m, A r j * x j|
      ≤ ∑ j : Fin m, |A r j * x j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin m, ‖A‖ * ‖x‖ := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul]
          have hA : |A r j| ≤ ‖A‖ := by simpa using Matrix.norm_apply_le_norm A (i := r) (j := j)
          exact mul_le_mul hA (norm_le_pi_norm x j) (abs_nonneg _) (norm_nonneg _)
    _ = (m : ℝ) * ‖A‖ * ‖x‖ := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, mul_assoc]

private lemma norm_transpose_le {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    ‖Aᵀ‖ ≤ ‖A‖ :=
  (Matrix.norm_transpose A).le

private lemma continuousAt_matrix_inv {m : ℕ} {S₀ : Matrix (Fin m) (Fin m) ℝ}
    (hS₀ : IsUnit S₀) :
    ContinuousAt (fun A : Matrix (Fin m) (Fin m) ℝ ↦ A⁻¹) S₀ := by
  have hdet : S₀.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det S₀).mp hS₀).ne_zero
  have hinv_eq : (fun A : Matrix (Fin m) (Fin m) ℝ ↦ A⁻¹) =
      fun A ↦ (A.det)⁻¹ • A.adjugate := by
    ext A r c
    simp [Matrix.inv_def]
  rw [hinv_eq]
  exact ((continuous_id.matrix_det.continuousAt).inv₀ hdet).smul
    continuous_id.matrix_adjugate.continuousAt

private lemma isBigO_vecMulVec_of_isBigO {n m : ℕ} {f g : ℝ → ℝ}
    {u : ℝ → (Fin n → ℝ)} {v : ℝ → (Fin m → ℝ)}
    (hu : u =O[𝓝 0] f) (hv : v =O[𝓝 0] g) :
    (fun ε ↦ vecMulVec (u ε) (v ε)) =O[𝓝 0] fun ε ↦ f ε * g ε := by
  rw [isBigO_iff] at hu hv ⊢
  obtain ⟨Cu, hCu⟩ := hu
  obtain ⟨Cv, hCv⟩ := hv
  refine ⟨|Cu| * |Cv|, ?_⟩
  filter_upwards [hCu, hCv] with ε h1 h2
  have h1_nn : 0 ≤ Cu * ‖f ε‖ := le_trans (norm_nonneg _) h1
  calc
    ‖vecMulVec (u ε) (v ε)‖ ≤ ‖u ε‖ * ‖v ε‖ := norm_vecMulVec_le _ _
    _ ≤ (Cu * ‖f ε‖) * (Cv * ‖g ε‖) :=
          mul_le_mul h1 h2 (norm_nonneg _) h1_nn
    _ ≤ (|Cu| * ‖f ε‖) * (|Cv| * ‖g ε‖) :=
          mul_le_mul
            (mul_le_mul_of_nonneg_right (le_abs_self Cu) (norm_nonneg _))
            (mul_le_mul_of_nonneg_right (le_abs_self Cv) (norm_nonneg _))
            (le_trans (norm_nonneg _) h2)
            (mul_nonneg (abs_nonneg _) (norm_nonneg _))
    _ = |Cu| * |Cv| * ‖f ε * g ε‖ := by
          rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
          ring

private lemma isBigO_matrix_mul_of_isBigO {n k m : ℕ} {f g : ℝ → ℝ}
    {A : ℝ → Matrix (Fin n) (Fin k) ℝ} {B : ℝ → Matrix (Fin k) (Fin m) ℝ}
    (hA : A =O[𝓝 0] f) (hB : B =O[𝓝 0] g) :
    (fun ε ↦ A ε * B ε) =O[𝓝 0] fun ε ↦ f ε * g ε := by
  rw [isBigO_iff] at hA hB ⊢
  obtain ⟨CA, hCA⟩ := hA
  obtain ⟨CB, hCB⟩ := hB
  refine ⟨(k : ℝ) * |CA| * |CB|, ?_⟩
  filter_upwards [hCA, hCB] with ε h1 h2
  have h1_nn : 0 ≤ CA * ‖f ε‖ := le_trans (norm_nonneg _) h1
  have h2_nn : 0 ≤ CB * ‖g ε‖ := le_trans (norm_nonneg _) h2
  calc
    ‖A ε * B ε‖ ≤ (k : ℝ) * ‖A ε‖ * ‖B ε‖ := norm_matrix_mul_le _ _
    _ ≤ (k : ℝ) * (CA * ‖f ε‖) * (CB * ‖g ε‖) := by
          rw [mul_assoc (k : ℝ), mul_assoc (k : ℝ)]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul h1 h2 (norm_nonneg _) h1_nn) (Nat.cast_nonneg k)
    _ ≤ (k : ℝ) * (|CA| * ‖f ε‖) * (|CB| * ‖g ε‖) := by
          rw [mul_assoc (k : ℝ), mul_assoc (k : ℝ)]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul
              (mul_le_mul_of_nonneg_right (le_abs_self CA) (norm_nonneg _))
              (mul_le_mul_of_nonneg_right (le_abs_self CB) (norm_nonneg _))
              h2_nn (mul_nonneg (abs_nonneg _) (norm_nonneg _)))
            (Nat.cast_nonneg k)
    _ = (k : ℝ) * |CA| * |CB| * ‖f ε * g ε‖ := by
          rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
          ring

private lemma isBigO_mulVec_of_isBigO {n m : ℕ} {f g : ℝ → ℝ}
    {A : ℝ → Matrix (Fin n) (Fin m) ℝ} {x : ℝ → (Fin m → ℝ)}
    (hA : A =O[𝓝 0] f) (hx : x =O[𝓝 0] g) :
    (fun ε ↦ A ε *ᵥ x ε) =O[𝓝 0] fun ε ↦ f ε * g ε := by
  rw [isBigO_iff] at hA hx ⊢
  obtain ⟨CA, hCA⟩ := hA
  obtain ⟨Cx, hCx⟩ := hx
  refine ⟨(m : ℝ) * |CA| * |Cx|, ?_⟩
  filter_upwards [hCA, hCx] with ε h1 h2
  have h1_nn : 0 ≤ CA * ‖f ε‖ := le_trans (norm_nonneg _) h1
  have h2_nn : 0 ≤ Cx * ‖g ε‖ := le_trans (norm_nonneg _) h2
  calc
    ‖A ε *ᵥ x ε‖ ≤ (m : ℝ) * ‖A ε‖ * ‖x ε‖ := norm_mulVec_le _ _
    _ ≤ (m : ℝ) * (CA * ‖f ε‖) * (Cx * ‖g ε‖) := by
          rw [mul_assoc (m : ℝ), mul_assoc (m : ℝ)]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul h1 h2 (norm_nonneg _) h1_nn) (Nat.cast_nonneg m)
    _ ≤ (m : ℝ) * (|CA| * ‖f ε‖) * (|Cx| * ‖g ε‖) := by
          rw [mul_assoc (m : ℝ), mul_assoc (m : ℝ)]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul
              (mul_le_mul_of_nonneg_right (le_abs_self CA) (norm_nonneg _))
              (mul_le_mul_of_nonneg_right (le_abs_self Cx) (norm_nonneg _))
              h2_nn (mul_nonneg (abs_nonneg _) (norm_nonneg _)))
            (Nat.cast_nonneg m)
    _ = (m : ℝ) * |CA| * |Cx| * ‖f ε * g ε‖ := by
          rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
          ring

private lemma isBigO_transpose_of_isBigO {n m : ℕ} {f : ℝ → ℝ}
    {A : ℝ → Matrix (Fin n) (Fin m) ℝ} (hA : A =O[𝓝 0] f) :
    (fun ε ↦ (A ε)ᵀ) =O[𝓝 0] f := by
  rw [isBigO_iff] at hA ⊢
  obtain ⟨C, hC⟩ := hA
  refine ⟨C, ?_⟩
  filter_upwards [hC] with ε h1
  exact (norm_transpose_le _).trans h1

private lemma isBigO_pow_two_of_pow (p : ℕ) :
    (fun ε : ℝ ↦ |ε| ^ p * |ε| ^ p) =O[𝓝 0] fun ε : ℝ ↦ |ε| ^ p := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with ε hε
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hε
  have hpow_le : |ε| ^ p ≤ 1 := pow_le_one₀ (abs_nonneg _) hε.le
  have hnonneg : 0 ≤ |ε| ^ p := pow_nonneg (abs_nonneg _) p
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hnonneg hnonneg),
    abs_of_nonneg hnonneg]
  nlinarith

end MatrixNorms

/-! ### 3. General $O(|\varepsilon|^p)$ filter error propagation and SPUKF / ESPUKF theorems -/

section FilterAsymptotics

private lemma tendsto_sum_finset {ι α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    [ContinuousAdd α] (s : Finset ι) {f : ι → ℝ → α} {a : ι → α}
    (hf : ∀ i ∈ s, Tendsto (f i) (𝓝 0) (𝓝 (a i))) :
    Tendsto (fun ε ↦ ∑ i ∈ s, f i ε) (𝓝 0) (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

variable {ι : Type*} [Fintype ι] {n m : ℕ}

private lemma weightedMean_isBigO_of_pointwise {p : ℕ} (w : ι → ℝ)
    {E_seq : ℝ → ι → (Fin n → ℝ)}
    (hE : ∀ i, (fun ε ↦ E_seq ε i) =O[𝓝 0] fun ε ↦ |ε| ^ p) :
    (fun ε ↦ weightedMean w (E_seq ε)) =O[𝓝 0] fun ε ↦ |ε| ^ p := by
  simp_rw [weightedMean_def]
  have hsum := IsBigO.sum (s := Finset.univ) fun i _ ↦ (hE i).const_smul_left (w i)
  have heq : (∑ i ∈ Finset.univ, w i • fun ε ↦ E_seq ε i) =
      fun ε ↦ ∑ i ∈ Finset.univ, w i • E_seq ε i := by
    ext ε j; simp
  rwa [heq] at hsum

/-- If pointwise sigma-point errors are $O(|\varepsilon|^p)$ as $\varepsilon \to 0$, then the
predicted mean error $\bar{\bm{e}}(\varepsilon)$ is $O(|\varepsilon|^p)$. -/
theorem meanError_isBigO {p : ℕ} (w : ι → ℝ) {Y YTil : ℝ → ι → (Fin n → ℝ)}
    (hE : ∀ i, (fun ε ↦ sigmaPointError (Y ε) (YTil ε) i) =O[𝓝 0] fun ε ↦ |ε| ^ p) :
    (fun ε ↦ meanError w (Y ε) (YTil ε)) =O[𝓝 0] fun ε ↦ |ε| ^ p := by
  simpa only [← meanError_eq_weightedMean] using weightedMean_isBigO_of_pointwise w hE

private lemma centered_isBigO_one_of_isBigO_one (w : ι → ℝ)
    {U' : ℝ → ι → (Fin n → ℝ)} {u₀ : Fin n → ℝ}
    (hU'_bdd : ∀ i, (fun ε ↦ U' ε i - u₀) =O[𝓝 0] fun _ : ℝ ↦ (1 : ℝ)) :
    ∀ i, (fun ε ↦ U' ε i - weightedMean w (U' ε)) =O[𝓝 0] fun _ : ℝ ↦ (1 : ℝ) := by
  intro i
  have hmean_sub : (fun ε ↦ weightedMean w (U' ε) - (∑ j, w j) • u₀) =O[𝓝 0]
      fun _ : ℝ ↦ (1 : ℝ) := by
    have hrew : ∀ ε, weightedMean w (U' ε) - (∑ j, w j) • u₀ =
        ∑ j, w j • (U' ε j - u₀) := by
      intro ε
      rw [weightedMean_def, Finset.sum_smul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_sub]
    simp_rw [hrew]
    have hsum := IsBigO.sum (s := Finset.univ) fun j _ ↦ (hU'_bdd j).const_smul_left (w j)
    have heq : (∑ j ∈ Finset.univ, w j • fun ε ↦ U' ε j - u₀) =
        fun ε ↦ ∑ j ∈ Finset.univ, w j • (U' ε j - u₀) := by
      ext ε r; simp
    rwa [heq] at hsum
  have hsplit : ∀ ε, U' ε i - weightedMean w (U' ε) =
      (U' ε i - u₀) - (weightedMean w (U' ε) - (∑ j, w j) • u₀) +
        (1 - ∑ j, w j) • u₀ := by
    intro ε; module
  have h3 : (fun _ : ℝ ↦ (1 - ∑ j, w j) • u₀) =O[𝓝 0] fun _ : ℝ ↦ (1 : ℝ) :=
    (tendsto_const_nhds (x := (1 - ∑ j, w j) • u₀)).isBigO_one ℝ
  simpa only [← hsplit] using ((hU'_bdd i).sub hmean_sub).add h3

/-- If approximate sigma points remain locally bounded near $u_0, v_0$ as $\varepsilon \to 0$
and pointwise truncation errors are $O(|\varepsilon|^p)$, then the bilinear cross-covariance
perturbation `crossCovErrorTerm` is $O(|\varepsilon|^p)$. -/
theorem crossCovError_isBigO {p : ℕ} (w : ι → ℝ)
    {U U' : ℝ → ι → (Fin n → ℝ)} {V V' : ℝ → ι → (Fin m → ℝ)}
    {u₀ : Fin n → ℝ} {v₀ : Fin m → ℝ}
    (hU'_bdd : ∀ i, (fun ε ↦ U' ε i - u₀) =O[𝓝 0] fun _ : ℝ ↦ (1 : ℝ))
    (hV'_bdd : ∀ i, (fun ε ↦ V' ε i - v₀) =O[𝓝 0] fun _ : ℝ ↦ (1 : ℝ))
    (hEU : ∀ i, (fun ε ↦ sigmaPointError (U ε) (U' ε) i) =O[𝓝 0] fun ε ↦ |ε| ^ p)
    (hEV : ∀ i, (fun ε ↦ sigmaPointError (V ε) (V' ε) i) =O[𝓝 0] fun ε ↦ |ε| ^ p) :
    (fun ε ↦ crossCovErrorTerm w (U ε) (U' ε) (V ε) (V' ε)) =O[𝓝 0] fun ε ↦ |ε| ^ p := by
  have heBarU : (fun ε ↦ meanError w (U ε) (U' ε)) =O[𝓝 0] fun ε ↦ |ε| ^ p :=
    meanError_isBigO w hEU
  have heBarV : (fun ε ↦ meanError w (V ε) (V' ε)) =O[𝓝 0] fun ε ↦ |ε| ^ p :=
    meanError_isBigO w hEV
  have hU'_cent := centered_isBigO_one_of_isBigO_one w hU'_bdd
  have hV'_cent := centered_isBigO_one_of_isBigO_one w hV'_bdd
  simp_rw [crossCovErrorTerm_def]
  suffices hterm : ∀ i, (fun ε ↦ w i •
      (vecMulVec (sigmaPointError (U ε) (U' ε) i - meanError w (U ε) (U' ε))
          (V' ε i - weightedMean w (V' ε)) +
        vecMulVec (U' ε i - weightedMean w (U' ε))
          (sigmaPointError (V ε) (V' ε) i - meanError w (V ε) (V' ε)) +
        vecMulVec (sigmaPointError (U ε) (U' ε) i - meanError w (U ε) (U' ε))
          (sigmaPointError (V ε) (V' ε) i - meanError w (V ε) (V' ε)))) =O[𝓝 0]
      fun ε ↦ |ε| ^ p by
    have hsum := IsBigO.sum (s := Finset.univ) fun i _ ↦ hterm i
    have heq : (∑ i ∈ Finset.univ, fun ε ↦ w i •
        (vecMulVec (sigmaPointError (U ε) (U' ε) i - meanError w (U ε) (U' ε))
            (V' ε i - weightedMean w (V' ε)) +
          vecMulVec (U' ε i - weightedMean w (U' ε))
            (sigmaPointError (V ε) (V' ε) i - meanError w (V ε) (V' ε)) +
          vecMulVec (sigmaPointError (U ε) (U' ε) i - meanError w (U ε) (U' ε))
            (sigmaPointError (V ε) (V' ε) i - meanError w (V ε) (V' ε)))) =
        fun ε ↦ ∑ i ∈ Finset.univ, w i •
          (vecMulVec (sigmaPointError (U ε) (U' ε) i - meanError w (U ε) (U' ε))
              (V' ε i - weightedMean w (V' ε)) +
            vecMulVec (U' ε i - weightedMean w (U' ε))
              (sigmaPointError (V ε) (V' ε) i - meanError w (V ε) (V' ε)) +
            vecMulVec (sigmaPointError (U ε) (U' ε) i - meanError w (U ε) (U' ε))
              (sigmaPointError (V ε) (V' ε) i - meanError w (V ε) (V' ε))) := by
      ext ε r c; simp
    rwa [heq] at hsum
  intro i
  have ht1 : (fun ε ↦ vecMulVec (sigmaPointError (U ε) (U' ε) i - meanError w (U ε) (U' ε))
      (V' ε i - weightedMean w (V' ε))) =O[𝓝 0] fun ε ↦ |ε| ^ p := by
    simpa using isBigO_vecMulVec_of_isBigO ((hEU i).sub heBarU) (hV'_cent i)
  have ht2 : (fun ε ↦ vecMulVec (U' ε i - weightedMean w (U' ε))
      (sigmaPointError (V ε) (V' ε) i - meanError w (V ε) (V' ε))) =O[𝓝 0] fun ε ↦ |ε| ^ p := by
    simpa using isBigO_vecMulVec_of_isBigO (hU'_cent i) ((hEV i).sub heBarV)
  have ht3 : (fun ε ↦ vecMulVec (sigmaPointError (U ε) (U' ε) i - meanError w (U ε) (U' ε))
      (sigmaPointError (V ε) (V' ε) i - meanError w (V ε) (V' ε))) =O[𝓝 0] fun ε ↦ |ε| ^ p :=
    (isBigO_vecMulVec_of_isBigO ((hEU i).sub heBarU) ((hEV i).sub heBarV)).trans
      (isBigO_pow_two_of_pow p)
  exact ((ht1.add ht2).add ht3).const_smul_left (w i)

/-- Under $C^1$ regularity `ContDiffAt ℝ 1 h y₀`, if $U'(\varepsilon) \to y_0$ and
$U(\varepsilon) - U'(\varepsilon) = O(|\varepsilon|^p)$ ($p \ge 1$), then the propagated
measurement error $h(U(\varepsilon)) - h(U'(\varepsilon))$ is also $O(|\varepsilon|^p)$. -/
theorem measPointError_isBigO {p : ℕ} (hp : 1 ≤ p)
    {h : (Fin n → ℝ) → (Fin m → ℝ)} {y₀ : Fin n → ℝ} (hh : ContDiffAt ℝ 1 h y₀)
    {U U' : ℝ → (Fin n → ℝ)}
    (hU'_tend : Tendsto U' (𝓝 0) (𝓝 y₀))
    (hEU : (fun ε ↦ U ε - U' ε) =O[𝓝 0] fun ε ↦ |ε| ^ p) :
    (fun ε ↦ h (U ε) - h (U' ε)) =O[𝓝 0] fun ε ↦ |ε| ^ p := by
  obtain ⟨K, s, hs_mem, hK⟩ := hh.exists_lipschitzOnWith
  have hU_tend : Tendsto U (𝓝 0) (𝓝 y₀) := by
    have hpow_tend : Tendsto (fun ε : ℝ ↦ |ε| ^ p) (𝓝 0) (𝓝 0) := by
      have h0 : (|0| : ℝ) ^ p = 0 := by
        rcases Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0) with ⟨k, rfl⟩
        simp
      have ht : Tendsto (fun ε : ℝ ↦ |ε| ^ p) (𝓝 0) (𝓝 ((|0| : ℝ) ^ p)) :=
        (continuous_abs.continuousAt.tendsto (x := (0 : ℝ))).pow p
      rwa [h0] at ht
    simpa using hU'_tend.add (hEU.trans_tendsto hpow_tend)
  rw [isBigO_iff] at hEU ⊢
  obtain ⟨C, hC⟩ := hEU
  refine ⟨(K : ℝ) * C, ?_⟩
  filter_upwards [hU_tend hs_mem, hU'_tend hs_mem, hC] with ε hU_in hU'_in hdiff
  calc
    ‖h (U ε) - h (U' ε)‖ ≤ (K : ℝ) * ‖U ε - U' ε‖ := hK.norm_sub_le hU_in hU'_in
    _ ≤ (K : ℝ) * (C * ‖|ε| ^ p‖) := mul_le_mul_of_nonneg_left hdiff K.coe_nonneg
    _ = (K : ℝ) * C * ‖|ε| ^ p‖ := by ring

/-- If $\widetilde{\bm{P}}_{YZ}(\varepsilon) = O(1)$, $\bm{P}_{e_{YZ}}(\varepsilon) =
O(|\varepsilon|^p)$, $\widetilde{\bm{S}}(\varepsilon) \to \bm{S}_0$ with $\bm{S}_0$
invertible, and $\bm{S}_e(\varepsilon) = O(|\varepsilon|^p)$ ($p \ge 1$), then the Kalman-gain
perturbation $\bm{K}_e(\varepsilon)$ is $O(|\varepsilon|^p)$. -/
theorem kalmanGainError_isBigO {p : ℕ} (hp : 1 ≤ p)
    {P_tilde P_e : ℝ → Matrix (Fin n) (Fin m) ℝ}
    {S_tilde S_e : ℝ → Matrix (Fin m) (Fin m) ℝ}
    {S₀ : Matrix (Fin m) (Fin m) ℝ} (hS₀ : IsUnit S₀)
    (hP_tilde : P_tilde =O[𝓝 0] fun _ : ℝ ↦ (1 : ℝ))
    (hP_e : P_e =O[𝓝 0] fun ε ↦ |ε| ^ p)
    (hS_tilde_tend : Tendsto S_tilde (𝓝 0) (𝓝 S₀))
    (hS_e : S_e =O[𝓝 0] fun ε ↦ |ε| ^ p) :
    (fun ε ↦ kalmanGainError (P_tilde ε) (P_e ε) (S_tilde ε) (S_e ε)) =O[𝓝 0]
      fun ε ↦ |ε| ^ p := by
  have hpow_tend : Tendsto (fun ε : ℝ ↦ |ε| ^ p) (𝓝 0) (𝓝 0) := by
    have h0 : (|0| : ℝ) ^ p = 0 := by
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0) with ⟨k, rfl⟩
      simp
    have ht : Tendsto (fun ε : ℝ ↦ |ε| ^ p) (𝓝 0) (𝓝 ((|0| : ℝ) ^ p)) :=
      (continuous_abs.continuousAt.tendsto (x := (0 : ℝ))).pow p
    rwa [h0] at ht
  have hS_sum_tend : Tendsto (fun ε ↦ S_tilde ε + S_e ε) (𝓝 0) (𝓝 S₀) := by
    simpa using hS_tilde_tend.add (hS_e.trans_tendsto hpow_tend)
  have hS_tilde_inv_bdd : (fun ε ↦ (S_tilde ε)⁻¹) =O[𝓝 0] fun _ : ℝ ↦ (1 : ℝ) :=
    ((continuousAt_matrix_inv hS₀).tendsto.comp hS_tilde_tend).isBigO_one ℝ
  have hS_sum_inv_bdd : (fun ε ↦ (S_tilde ε + S_e ε)⁻¹) =O[𝓝 0] fun _ : ℝ ↦ (1 : ℝ) :=
    ((continuousAt_matrix_inv hS₀).tendsto.comp hS_sum_tend).isBigO_one ℝ
  have hP_e_bdd : P_e =O[𝓝 0] fun _ : ℝ ↦ (1 : ℝ) :=
    hP_e.trans (hpow_tend.isBigO_one ℝ)
  have ht1 : (fun ε ↦ P_e ε * (S_tilde ε)⁻¹) =O[𝓝 0] fun ε ↦ |ε| ^ p := by
    simpa using isBigO_matrix_mul_of_isBigO hP_e hS_tilde_inv_bdd
  have hmid : (fun ε ↦ (S_tilde ε)⁻¹ * S_e ε * (S_tilde ε + S_e ε)⁻¹) =O[𝓝 0]
      fun ε ↦ |ε| ^ p := by
    have h12 : (fun ε ↦ (S_tilde ε)⁻¹ * S_e ε) =O[𝓝 0] fun ε ↦ |ε| ^ p := by
      simpa using isBigO_matrix_mul_of_isBigO hS_tilde_inv_bdd hS_e
    simpa using isBigO_matrix_mul_of_isBigO h12 hS_sum_inv_bdd
  have ht2 : (fun ε ↦ (P_tilde ε + P_e ε) * ((S_tilde ε)⁻¹ * S_e ε * (S_tilde ε + S_e ε)⁻¹)) =O[𝓝 0]
      fun ε ↦ |ε| ^ p := by
    simpa using isBigO_matrix_mul_of_isBigO (hP_tilde.add hP_e_bdd) hmid
  simpa only [kalmanGainError_def] using ht1.sub ht2

/-- If $\bar{\bm{e}} = O(|\varepsilon|^p)$, $\bm{K}_e = O(|\varepsilon|^p)$,
$\widetilde{\bm{K}} = O(1)$, $\bar{\bm{e}}_z = O(|\varepsilon|^p)$, and
$\Delta\widetilde{\bm{Z}} = O(1)$, then the posterior state error `postMeanError` is
$O(|\varepsilon|^p)$. -/
theorem postMeanError_isBigO {p : ℕ}
    {K_tilde K_e : ℝ → Matrix (Fin n) (Fin m) ℝ}
    {eBar : ℝ → (Fin n → ℝ)} {eBarZ ΔZTil : ℝ → (Fin m → ℝ)}
    (heBar : eBar =O[𝓝 0] fun ε ↦ |ε| ^ p)
    (hK_tilde : K_tilde =O[𝓝 0] fun _ : ℝ ↦ (1 : ℝ))
    (hK_e : K_e =O[𝓝 0] fun ε ↦ |ε| ^ p)
    (heBarZ : eBarZ =O[𝓝 0] fun ε ↦ |ε| ^ p)
    (hΔZTil : ΔZTil =O[𝓝 0] fun _ : ℝ ↦ (1 : ℝ)) :
    (fun ε ↦ postMeanError (K_tilde ε) (K_e ε) (eBar ε) (eBarZ ε) (ΔZTil ε)) =O[𝓝 0]
      fun ε ↦ |ε| ^ p := by
  have ht1 : (fun ε ↦ K_e ε *ᵥ ΔZTil ε) =O[𝓝 0] fun ε ↦ |ε| ^ p := by
    simpa using isBigO_mulVec_of_isBigO hK_e hΔZTil
  have ht2 : (fun ε ↦ K_tilde ε *ᵥ eBarZ ε) =O[𝓝 0] fun ε ↦ |ε| ^ p := by
    simpa using isBigO_mulVec_of_isBigO hK_tilde heBarZ
  have ht3 : (fun ε ↦ K_e ε *ᵥ eBarZ ε) =O[𝓝 0] fun ε ↦ |ε| ^ p :=
    (isBigO_mulVec_of_isBigO hK_e heBarZ).trans (isBigO_pow_two_of_pow p)
  simpa only [postMeanError_def] using ((heBar.add ht1).sub ht2).sub ht3

/-- If $\bm{P}_{YY_e} = O(|\varepsilon|^p)$, $\widetilde{\bm{K}} = O(1)$,
$\bm{K}_e = O(|\varepsilon|^p)$, $\widetilde{\bm{S}} = O(1)$, and
$\bm{S}_e = O(|\varepsilon|^p)$, then the posterior covariance error `postCovError` is
$O(|\varepsilon|^p)$. -/
theorem postCovError_isBigO {p : ℕ}
    {P_YY_e : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {K_tilde K_e : ℝ → Matrix (Fin n) (Fin m) ℝ}
    {S_tilde S_e : ℝ → Matrix (Fin m) (Fin m) ℝ}
    (hP_YY_e : P_YY_e =O[𝓝 0] fun ε ↦ |ε| ^ p)
    (hK_tilde : K_tilde =O[𝓝 0] fun _ : ℝ ↦ (1 : ℝ))
    (hK_e : K_e =O[𝓝 0] fun ε ↦ |ε| ^ p)
    (hS_tilde : S_tilde =O[𝓝 0] fun _ : ℝ ↦ (1 : ℝ))
    (hS_e : S_e =O[𝓝 0] fun ε ↦ |ε| ^ p) :
    (fun ε ↦ postCovError (P_YY_e ε) (K_tilde ε) (K_e ε) (S_tilde ε) (S_e ε)) =O[𝓝 0]
      fun ε ↦ |ε| ^ p := by
  have hK_tildeT := isBigO_transpose_of_isBigO hK_tilde
  have hK_eT := isBigO_transpose_of_isBigO hK_e
  have h1 : (fun ε ↦ K_tilde ε * S_e ε * (K_tilde ε)ᵀ) =O[𝓝 0] fun ε ↦ |ε| ^ p := by
    have h1a : (fun ε ↦ K_tilde ε * S_e ε) =O[𝓝 0] fun ε ↦ |ε| ^ p := by
      simpa using isBigO_matrix_mul_of_isBigO hK_tilde hS_e
    simpa using isBigO_matrix_mul_of_isBigO h1a hK_tildeT
  have h2 : (fun ε ↦ K_tilde ε * S_tilde ε * (K_e ε)ᵀ) =O[𝓝 0] fun ε ↦ |ε| ^ p := by
    have h2a : (fun ε ↦ K_tilde ε * S_tilde ε) =O[𝓝 0] fun _ : ℝ ↦ (1 : ℝ) := by
      simpa using isBigO_matrix_mul_of_isBigO hK_tilde hS_tilde
    simpa using isBigO_matrix_mul_of_isBigO h2a hK_eT
  have h3 : (fun ε ↦ K_tilde ε * S_e ε * (K_e ε)ᵀ) =O[𝓝 0] fun ε ↦ |ε| ^ p := by
    have h3a : (fun ε ↦ K_tilde ε * S_e ε) =O[𝓝 0] fun ε ↦ |ε| ^ p := by
      simpa using isBigO_matrix_mul_of_isBigO hK_tilde hS_e
    exact (isBigO_matrix_mul_of_isBigO h3a hK_eT).trans (isBigO_pow_two_of_pow p)
  have h4 : (fun ε ↦ K_e ε * S_tilde ε * (K_tilde ε)ᵀ) =O[𝓝 0] fun ε ↦ |ε| ^ p := by
    have h4a : (fun ε ↦ K_e ε * S_tilde ε) =O[𝓝 0] fun ε ↦ |ε| ^ p := by
      simpa using isBigO_matrix_mul_of_isBigO hK_e hS_tilde
    simpa using isBigO_matrix_mul_of_isBigO h4a hK_tildeT
  have h5 : (fun ε ↦ K_e ε * S_e ε * (K_tilde ε)ᵀ) =O[𝓝 0] fun ε ↦ |ε| ^ p := by
    have h5a : (fun ε ↦ K_e ε * S_e ε) =O[𝓝 0] fun ε ↦ |ε| ^ p :=
      (isBigO_matrix_mul_of_isBigO hK_e hS_e).trans (isBigO_pow_two_of_pow p)
    simpa using isBigO_matrix_mul_of_isBigO h5a hK_tildeT
  have h6 : (fun ε ↦ K_e ε * S_tilde ε * (K_e ε)ᵀ) =O[𝓝 0] fun ε ↦ |ε| ^ p := by
    have h6a : (fun ε ↦ K_e ε * S_tilde ε) =O[𝓝 0] fun ε ↦ |ε| ^ p := by
      simpa using isBigO_matrix_mul_of_isBigO hK_e hS_tilde
    exact (isBigO_matrix_mul_of_isBigO h6a hK_eT).trans (isBigO_pow_two_of_pow p)
  have h7 : (fun ε ↦ K_e ε * S_e ε * (K_e ε)ᵀ) =O[𝓝 0] fun ε ↦ |ε| ^ p := by
    have h7a : (fun ε ↦ K_e ε * S_e ε) =O[𝓝 0] fun ε ↦ |ε| ^ p :=
      (isBigO_matrix_mul_of_isBigO hK_e hS_e).trans (isBigO_pow_two_of_pow p)
    exact (isBigO_matrix_mul_of_isBigO h7a hK_eT).trans (isBigO_pow_two_of_pow p)
  simpa only [postCovError_def] using
    hP_YY_e.sub ((((((h1.add h2).add h3).add h4).add h5).add h6).add h7)

/-! ### 4. End-to-end SPUKF ($O(\varepsilon^2)$) and ESPUKF ($O(\varepsilon^3)$) accuracy -/

private lemma continuousAt_fderiv_of_iteratedDifferentiableAt_two
    {G : (Fin n → ℝ) → (Fin n → ℝ)} {y₀ : Fin n → ℝ}
    (hG : IteratedDifferentiableAt 2 G y₀) :
    ContinuousAt (fderiv ℝ G) y₀ := by
  have h1 : DifferentiableAt ℝ (iteratedFDeriv ℝ 1 G) y₀ :=
    hG.differentiableAt_iteratedFDeriv (by omega : 1 < 2)
  have heq : fderiv ℝ G =
      (continuousMultilinearCurryFin1 ℝ (Fin n → ℝ) (Fin n → ℝ)) ∘ iteratedFDeriv ℝ 1 G := by
    ext y v
    simp [iteratedFDeriv_one_apply]
  rw [heq]
  exact ((continuousMultilinearCurryFin1 ℝ (Fin n → ℝ) (Fin n → ℝ)).continuous.continuousAt).comp
    h1.continuousAt

private lemma tendsto_smul_const_zero {n : ℕ} (v : Fin n → ℝ) :
    Tendsto (fun ε : ℝ ↦ ε • v) (𝓝 0) (𝓝 0) := by
  simpa using (tendsto_id : Tendsto (fun ε : ℝ ↦ ε) (𝓝 0) (𝓝 0)).smul (tendsto_const_nhds (x := v))

private lemma tendsto_half_smul_zero {n : ℕ} (v : Fin n → ℝ) :
    Tendsto (fun ε : ℝ ↦ (2 : ℝ)⁻¹ • (ε • v)) (𝓝 0) (𝓝 0) := by
  simpa using (tendsto_smul_const_zero v).const_smul (2 : ℝ)⁻¹

private lemma tendsto_clm_apply_zero {n : ℕ} (L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))
    {u : ℝ → (Fin n → ℝ)} (hu : Tendsto u (𝓝 0) (𝓝 0)) :
    Tendsto (fun ε : ℝ ↦ L (u ε)) (𝓝 0) (𝓝 0) := by
  have h0 : L 0 = 0 := map_zero L
  simpa [Function.comp_def, h0] using L.continuous.continuousAt.tendsto.comp hu

private lemma isBigO_norm_smul_pow {n : ℕ} (p : ℕ) (v : Fin n → ℝ) :
    (fun ε : ℝ ↦ ‖ε • v‖ ^ p) =O[𝓝 0] fun ε : ℝ ↦ |ε| ^ p := by
  refine IsBigO.of_bound (‖v‖ ^ p) (Filter.Eventually.of_forall fun ε ↦ ?_)
  have hnonneg : 0 ≤ |ε| ^ p := pow_nonneg (abs_nonneg _) p
  rw [norm_smul, Real.norm_eq_abs, mul_pow, mul_comm, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) p) hnonneg),
    abs_of_nonneg hnonneg]

private lemma spukf_pointwise_error_isBigO {n : ℕ}
    {G : (Fin n → ℝ) → (Fin n → ℝ)} {y₀ : Fin n → ℝ}
    (hG : IteratedDifferentiableAt 2 G y₀)
    (δ : SigmaPointIdx n → (Fin n → ℝ)) (hδ0 : δ none = 0)
    (i : SigmaPointIdx n) :
    (fun ε : ℝ ↦ sigmaPointError (fun j ↦ G (y₀ + ε • δ j))
      (spukfSigmaPoints G y₀ (fun j ↦ ε • δ j)) i) =O[𝓝 0] fun ε : ℝ ↦ |ε| ^ 2 := by
  cases i with
  | none =>
    have hfunc : (fun ε : ℝ ↦ sigmaPointError (fun j ↦ G (y₀ + ε • δ j))
        (spukfSigmaPoints G y₀ (fun j ↦ ε • δ j)) none) =
        fun _ : ℝ ↦ (0 : Fin n → ℝ) := by
      ext ε j; simp [sigmaPointError_def, hδ0]
    rw [hfunc]
    exact isBigO_zero _ _
  | some p =>
    have hcomp :=
      (spukfApproxPoint_sub_isBigO hG).comp_tendsto (tendsto_smul_const_zero (δ (some p)))
    simpa [sigmaPointError_def] using hcomp.trans (isBigO_norm_smul_pow 2 (δ (some p)))

private lemma espukf_pointwise_error_isBigO {n : ℕ}
    {G : (Fin n → ℝ) → (Fin n → ℝ)} {y₀ : Fin n → ℝ}
    (hG : IteratedDifferentiableAt 3 G y₀)
    (δ : SigmaPointIdx n → (Fin n → ℝ)) (hδ0 : δ none = 0)
    (i : SigmaPointIdx n) :
    (fun ε : ℝ ↦ sigmaPointError (fun j ↦ G (y₀ + ε • δ j))
      (espukfSigmaPoints G y₀ (fun j ↦ ε • δ j)) i) =O[𝓝 0] fun ε : ℝ ↦ |ε| ^ 3 := by
  cases i with
  | none =>
    have hfunc : (fun ε : ℝ ↦ sigmaPointError (fun j ↦ G (y₀ + ε • δ j))
        (espukfSigmaPoints G y₀ (fun j ↦ ε • δ j)) none) =
        fun _ : ℝ ↦ (0 : Fin n → ℝ) := by
      ext ε j; simp [sigmaPointError_def, hδ0]
    rw [hfunc]
    exact isBigO_zero _ _
  | some p =>
    have hcomp :=
      (richardsonExtrap_sub_isBigO hG).comp_tendsto (tendsto_smul_const_zero (δ (some p)))
    simpa [sigmaPointError_def] using hcomp.trans (isBigO_norm_smul_pow 3 (δ (some p)))

/-- **Second-Order Mean & Covariance Accuracy of SPUKF** (`Proposed_Strategy.tex`,
Section III-A-1): for a $C^2$ propagator $G$ and scaled sigma-point deviations
$\Delta \bm{Y}_i(\varepsilon) = \varepsilon \bm{\delta}_i$, both the predicted mean error
$\widehat{\bm{Y}}^- - \widetilde{\bm{Y}}^-$ and the predicted error covariance discrepancy
$\bm{P}_{YY}^- - \widetilde{\bm{P}}_{YY}^-$ are $O(\varepsilon^2)$ as $\varepsilon \to 0$. -/
theorem spukf_mean_and_predCov_error_isBigO {n : ℕ} (κ : ℝ)
    {G : (Fin n → ℝ) → (Fin n → ℝ)} {y₀ : Fin n → ℝ}
    (hG : IteratedDifferentiableAt 2 G y₀)
    (δ : SigmaPointIdx n → (Fin n → ℝ)) (hδ0 : δ none = 0) :
    let w := ukfWeight n κ
    let Y := fun (ε : ℝ) (i : SigmaPointIdx n) ↦ G (y₀ + ε • δ i)
    let YTil := fun (ε : ℝ) ↦ spukfSigmaPoints G y₀ (fun i ↦ ε • δ i)
    ((fun ε ↦ meanError w (Y ε) (YTil ε)) =O[𝓝 0] fun ε ↦ |ε| ^ 2) ∧
    ((fun ε ↦ crossCovErrorTerm w (Y ε) (YTil ε) (Y ε) (YTil ε)) =O[𝓝 0] fun ε ↦ |ε| ^ 2) := by
  dsimp only
  have hE := spukf_pointwise_error_isBigO hG δ hδ0
  refine ⟨meanError_isBigO (ukfWeight n κ) hE, ?_⟩
  have hYTil_bdd : ∀ i,
      (fun ε : ℝ ↦ spukfSigmaPoints G y₀ (fun j ↦ ε • δ j) i - G y₀) =O[𝓝 0]
        fun _ : ℝ ↦ (1 : ℝ) := by
    intro i
    cases i with
    | none =>
      have hfunc : (fun ε : ℝ ↦ spukfSigmaPoints G y₀ (fun j ↦ ε • δ j) none - G y₀) =
          fun _ : ℝ ↦ (0 : Fin n → ℝ) := by
        ext ε j; simp
      rw [hfunc]
      exact isBigO_zero _ _
    | some p =>
      have htend := tendsto_clm_apply_zero (fderiv ℝ G y₀) (tendsto_smul_const_zero (δ (some p)))
      simpa [spukfSigmaPoints_some, spukfApproxPoint_def] using htend.isBigO_one ℝ
  exact crossCovError_isBigO (ukfWeight n κ) hYTil_bdd hYTil_bdd hE hE

/-- **Third-Order Mean & Covariance Accuracy of ESPUKF** (`richardson.tex`,
Section III-B): for a $C^3$ propagator $G$ and scaled sigma-point deviations
$\Delta \bm{Y}_i(\varepsilon) = \varepsilon \bm{\delta}_i$, both the predicted mean error
$\widehat{\bm{Y}}^- - \widehat{\bm{Y}}^{\mathrm{ESP},-}$ and the predicted error covariance
discrepancy $\bm{P}_{YY}^- - \bm{P}_{YY}^{\mathrm{ESP},-}$ are $O(\varepsilon^3)$ as
$\varepsilon \to 0$. -/
theorem espukf_mean_and_predCov_error_isBigO {n : ℕ} (κ : ℝ)
    {G : (Fin n → ℝ) → (Fin n → ℝ)} {y₀ : Fin n → ℝ}
    (hG : IteratedDifferentiableAt 3 G y₀)
    (δ : SigmaPointIdx n → (Fin n → ℝ)) (hδ0 : δ none = 0) :
    let w := ukfWeight n κ
    let Y := fun (ε : ℝ) (i : SigmaPointIdx n) ↦ G (y₀ + ε • δ i)
    let YEsp := fun (ε : ℝ) ↦ espukfSigmaPoints G y₀ (fun i ↦ ε • δ i)
    ((fun ε ↦ meanError w (Y ε) (YEsp ε)) =O[𝓝 0] fun ε ↦ |ε| ^ 3) ∧
    ((fun ε ↦ crossCovErrorTerm w (Y ε) (YEsp ε) (Y ε) (YEsp ε)) =O[𝓝 0] fun ε ↦ |ε| ^ 3) := by
  dsimp only
  have hE := espukf_pointwise_error_isBigO hG δ hδ0
  refine ⟨meanError_isBigO (ukfWeight n κ) hE, ?_⟩
  have hDG_cont : ContinuousAt (fderiv ℝ G) y₀ :=
    continuousAt_fderiv_of_iteratedDifferentiableAt_two (hG.of_le (by omega : 2 ≤ 3))
  have hYEsp_bdd : ∀ i,
      (fun ε : ℝ ↦ espukfSigmaPoints G y₀ (fun j ↦ ε • δ j) i - G y₀) =O[𝓝 0]
        fun _ : ℝ ↦ (1 : ℝ) := by
    intro i
    cases i with
    | none =>
      have hfunc : (fun ε : ℝ ↦ espukfSigmaPoints G y₀ (fun j ↦ ε • δ j) none - G y₀) =
          fun _ : ℝ ↦ (0 : Fin n → ℝ) := by
        ext ε j; simp
      rw [hfunc]
      exact isBigO_zero _ _
    | some p =>
      have htend : Tendsto (fun ε : ℝ ↦ richardsonExtrap G y₀ (ε • δ (some p)) - G y₀)
          (𝓝 0) (𝓝 0) := by
        have h1 := tendsto_clm_apply_zero (fderiv ℝ G y₀) (tendsto_smul_const_zero (δ (some p)))
        have h2 := tendsto_clm_apply_zero (fderiv ℝ G y₀) (tendsto_half_smul_zero (δ (some p)))
        have h3 : Tendsto (fun ε : ℝ ↦ fderiv ℝ G (y₀ + (2 : ℝ)⁻¹ • (ε • δ (some p)))
            ((2 : ℝ)⁻¹ • (ε • δ (some p)))) (𝓝 0) (𝓝 0) := by
          have harg : Tendsto (fun ε : ℝ ↦ y₀ + (2 : ℝ)⁻¹ • (ε • δ (some p))) (𝓝 0) (𝓝 y₀) := by
            simpa using tendsto_const_nhds.add (tendsto_half_smul_zero (δ (some p)))
          have hpair : Tendsto (fun ε : ℝ ↦ (fderiv ℝ G (y₀ + (2 : ℝ)⁻¹ • (ε • δ (some p))),
              (2 : ℝ)⁻¹ • (ε • δ (some p)))) (𝓝 0) (𝓝 (fderiv ℝ G y₀, 0)) :=
            (hDG_cont.tendsto.comp harg).prodMk_nhds (tendsto_half_smul_zero (δ (some p)))
          have heval : Continuous (fun q : ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) × (Fin n → ℝ) ↦
              q.1 q.2) := isBoundedBilinearMap_apply.continuous
          have h03 : (fderiv ℝ G y₀, (0 : Fin n → ℝ)).1 (fderiv ℝ G y₀, (0 : Fin n → ℝ)).2 = 0 := by
            simp
          simpa [Function.comp_def, h03] using heval.continuousAt.tendsto.comp hpair
        have hrew : ∀ ε : ℝ, richardsonExtrap G y₀ (ε • δ (some p)) - G y₀ =
            (2 : ℝ) • (fderiv ℝ G y₀ ((2 : ℝ)⁻¹ • (ε • δ (some p))) +
              fderiv ℝ G (y₀ + (2 : ℝ)⁻¹ • (ε • δ (some p))) ((2 : ℝ)⁻¹ • (ε • δ (some p)))) -
              fderiv ℝ G y₀ (ε • δ (some p)) := by
          intro ε
          rw [richardsonExtrap_def, richardsonN2_def, richardsonN1_def]
          module
        simp_rw [hrew]
        simpa using ((h2.add h3).const_smul (2 : ℝ)).sub h1
      simpa [espukfSigmaPoints_some] using htend.isBigO_one ℝ
  exact crossCovError_isBigO (ukfWeight n κ) hYEsp_bdd hYEsp_bdd hE hE

/-- General $O(|\varepsilon|^p)$ posterior state and covariance error theorem for any sigma-point
approximation $\widetilde{\bm{Y}}_i(\varepsilon) \to G(\bm{y}_0)$ whose pointwise truncation
error is $O(|\varepsilon|^p)$ ($p \ge 1$), under $C^1$ observation map $h$ and invertible
measurement noise covariance $R$. -/
theorem approxFilter_postError_isBigO {p : ℕ} (hp : 1 ≤ p) (κ : ℝ)
    (hκ : (n : ℝ) + κ ≠ 0)
    {G : (Fin n → ℝ) → (Fin n → ℝ)} {y₀ : Fin n → ℝ}
    {h : (Fin n → ℝ) → (Fin m → ℝ)} (hh : ContDiffAt ℝ 1 h (G y₀))
    {R : Matrix (Fin m) (Fin m) ℝ} (hR : IsUnit R) (zMeas : Fin m → ℝ)
    (δ : SigmaPointIdx n → (Fin n → ℝ))
    (YTil : ℝ → SigmaPointIdx n → (Fin n → ℝ))
    (hYTil_tend : ∀ i, Tendsto (fun ε ↦ YTil ε i) (𝓝 0) (𝓝 (G y₀)))
    (hE : ∀ i, (fun ε ↦ sigmaPointError (fun j ↦ G (y₀ + ε • δ j)) (YTil ε) i) =O[𝓝 0]
      fun ε ↦ |ε| ^ p) :
    let w := ukfWeight n κ
    let Y := fun (ε : ℝ) (i : SigmaPointIdx n) ↦ G (y₀ + ε • δ i)
    let Z := fun (ε : ℝ) (i : SigmaPointIdx n) ↦ h (Y ε i)
    let ZTil := fun (ε : ℝ) (i : SigmaPointIdx n) ↦ h (YTil ε i)
    let P_YZ_tilde := fun ε ↦ weightedCrossCov w (YTil ε) (ZTil ε)
    let P_e_YZ := fun ε ↦ crossCovErrorTerm w (Y ε) (YTil ε) (Z ε) (ZTil ε)
    let S_tilde := fun ε ↦ utInnovCov w (ZTil ε) R
    let S_e := fun ε ↦ crossCovErrorTerm w (Z ε) (ZTil ε) (Z ε) (ZTil ε)
    let K_tilde := fun ε ↦ utKalmanGain (P_YZ_tilde ε) (S_tilde ε)
    let K_e := fun ε ↦ kalmanGainError (P_YZ_tilde ε) (P_e_YZ ε) (S_tilde ε) (S_e ε)
    let P_YY_e := fun ε ↦ crossCovErrorTerm w (Y ε) (YTil ε) (Y ε) (YTil ε)
    ((fun ε ↦ K_e ε) =O[𝓝 0] fun ε ↦ |ε| ^ p) ∧
    ((fun ε ↦ postMeanError (K_tilde ε) (K_e ε) (meanError w (Y ε) (YTil ε))
      (meanError w (Z ε) (ZTil ε)) (zMeas - weightedMean w (ZTil ε))) =O[𝓝 0]
      fun ε ↦ |ε| ^ p) ∧
    ((fun ε ↦ postCovError (P_YY_e ε) (K_tilde ε) (K_e ε) (S_tilde ε) (S_e ε)) =O[𝓝 0]
      fun ε ↦ |ε| ^ p) := by
  dsimp only
  set w := ukfWeight n κ
  have hw_sum : ∑ i : SigmaPointIdx n, w i = 1 := sum_ukfWeight n κ hκ
  have hYTil_bdd : ∀ i, (fun ε ↦ YTil ε i - G y₀) =O[𝓝 0] fun _ : ℝ ↦ (1 : ℝ) := by
    intro i
    have hsub : Tendsto (fun ε ↦ YTil ε i - G y₀) (𝓝 0) (𝓝 0) := by
      simpa using (hYTil_tend i).sub (tendsto_const_nhds (x := G y₀))
    exact hsub.isBigO_one ℝ
  have hZTil_tend : ∀ i, Tendsto (fun ε ↦ h (YTil ε i)) (𝓝 0) (𝓝 (h (G y₀))) := fun i ↦
    hh.continuousAt.tendsto.comp (hYTil_tend i)
  have hZTil_bdd : ∀ i, (fun ε ↦ h (YTil ε i) - h (G y₀)) =O[𝓝 0] fun _ : ℝ ↦ (1 : ℝ) := by
    intro i
    have hsub : Tendsto (fun ε ↦ h (YTil ε i) - h (G y₀)) (𝓝 0) (𝓝 0) := by
      simpa using (hZTil_tend i).sub (tendsto_const_nhds (x := h (G y₀)))
    exact hsub.isBigO_one ℝ
  have hEZ : ∀ i, (fun ε ↦ sigmaPointError (fun j ↦ h (G (y₀ + ε • δ j)))
      (fun j ↦ h (YTil ε j)) i) =O[𝓝 0] fun ε ↦ |ε| ^ p := fun i ↦
    measPointError_isBigO hp hh (hYTil_tend i) (hE i)
  have hP_YY_e : (fun ε ↦ crossCovErrorTerm w (fun j ↦ G (y₀ + ε • δ j)) (YTil ε)
      (fun j ↦ G (y₀ + ε • δ j)) (YTil ε)) =O[𝓝 0] fun ε ↦ |ε| ^ p :=
    crossCovError_isBigO w hYTil_bdd hYTil_bdd hE hE
  have hP_e_YZ : (fun ε ↦ crossCovErrorTerm w (fun j ↦ G (y₀ + ε • δ j)) (YTil ε)
      (fun j ↦ h (G (y₀ + ε • δ j))) (fun j ↦ h (YTil ε j))) =O[𝓝 0] fun ε ↦ |ε| ^ p :=
    crossCovError_isBigO w hYTil_bdd hZTil_bdd hE hEZ
  have hS_e : (fun ε ↦ crossCovErrorTerm w (fun j ↦ h (G (y₀ + ε • δ j))) (fun j ↦ h (YTil ε j))
      (fun j ↦ h (G (y₀ + ε • δ j))) (fun j ↦ h (YTil ε j))) =O[𝓝 0] fun ε ↦ |ε| ^ p :=
    crossCovError_isBigO w hZTil_bdd hZTil_bdd hEZ hEZ
  have hZ_mean_tend : Tendsto (fun ε ↦ weightedMean w (fun j ↦ h (YTil ε j))) (𝓝 0)
      (𝓝 (h (G y₀))) := by
    have hsum := tendsto_sum_finset Finset.univ fun i _ ↦ (hZTil_tend i).const_smul (w i)
    simpa only [weightedMean_def, ← Finset.sum_smul, hw_sum, one_smul] using hsum
  have hS_tilde_tend : Tendsto (fun ε ↦ utInnovCov w (fun j ↦ h (YTil ε j)) R) (𝓝 0) (𝓝 R) := by
    have hcov_tend : Tendsto (fun ε ↦ weightedCov w (fun j ↦ h (YTil ε j))) (𝓝 0) (𝓝 0) := by
      have hsum : Tendsto (fun ε ↦ ∑ i : SigmaPointIdx n,
          w i • vecMulVec (h (YTil ε i) - weightedMean w (fun j ↦ h (YTil ε j)))
            (h (YTil ε i) - weightedMean w (fun j ↦ h (YTil ε j)))) (𝓝 0)
          (𝓝 (∑ i : SigmaPointIdx n, w i • vecMulVec (h (G y₀) - h (G y₀))
            (h (G y₀) - h (G y₀)))) := by
        refine tendsto_sum_finset Finset.univ fun i _ ↦ ?_
        have hdiff : Tendsto (fun ε ↦ h (YTil ε i) - weightedMean w (fun j ↦ h (YTil ε j)))
            (𝓝 0) (𝓝 (h (G y₀) - h (G y₀))) := (hZTil_tend i).sub hZ_mean_tend
        have hvec := (continuous_fst.matrix_vecMulVec continuous_snd).continuousAt.tendsto.comp
          (hdiff.prodMk_nhds hdiff)
        exact (hvec.const_smul (w i))
      have h0 : (∑ i : SigmaPointIdx n, w i • vecMulVec (h (G y₀) - h (G y₀))
          (h (G y₀) - h (G y₀))) = 0 := by simp
      simp_rw [weightedCov_def]
      rwa [h0] at hsum
    simpa only [utInnovCov_def, zero_add] using hcov_tend.add tendsto_const_nhds
  have hP_YZ_tilde_bdd : (fun ε ↦ weightedCrossCov w (YTil ε) (fun j ↦ h (YTil ε j))) =O[𝓝 0]
      fun _ : ℝ ↦ (1 : ℝ) := by
    have hY_mean_tend : Tendsto (fun ε ↦ weightedMean w (YTil ε)) (𝓝 0) (𝓝 (G y₀)) := by
      have hsum := tendsto_sum_finset Finset.univ fun i _ ↦ (hYTil_tend i).const_smul (w i)
      simpa only [weightedMean_def, ← Finset.sum_smul, hw_sum, one_smul] using hsum
    have htend : Tendsto (fun ε ↦ weightedCrossCov w (YTil ε) (fun j ↦ h (YTil ε j)))
        (𝓝 0) (𝓝 0) := by
      have hsum : Tendsto (fun ε ↦ ∑ i : SigmaPointIdx n,
          w i • vecMulVec (YTil ε i - weightedMean w (YTil ε))
            (h (YTil ε i) - weightedMean w (fun j ↦ h (YTil ε j)))) (𝓝 0)
          (𝓝 (∑ i : SigmaPointIdx n, w i • vecMulVec (G y₀ - G y₀) (h (G y₀) - h (G y₀)))) := by
        refine tendsto_sum_finset Finset.univ fun i _ ↦ ?_
        have hdy := (hYTil_tend i).sub hY_mean_tend
        have hdz := (hZTil_tend i).sub hZ_mean_tend
        have hvec := (continuous_fst.matrix_vecMulVec continuous_snd).continuousAt.tendsto.comp
          (hdy.prodMk_nhds hdz)
        exact (hvec.const_smul (w i))
      have h0 : (∑ i : SigmaPointIdx n,
          w i • vecMulVec (G y₀ - G y₀) (h (G y₀) - h (G y₀))) = 0 := by simp
      simp_rw [weightedCrossCov_def]
      rwa [h0] at hsum
    exact htend.isBigO_one ℝ
  have hK_e := kalmanGainError_isBigO hp hR hP_YZ_tilde_bdd hP_e_YZ hS_tilde_tend hS_e
  have hS_tilde_inv_bdd : (fun ε ↦ (utInnovCov w (fun j ↦ h (YTil ε j)) R)⁻¹) =O[𝓝 0]
      fun _ : ℝ ↦ (1 : ℝ) :=
    ((continuousAt_matrix_inv hR).tendsto.comp hS_tilde_tend).isBigO_one ℝ
  have hK_tilde_bdd : (fun ε ↦ utKalmanGain (weightedCrossCov w (YTil ε)
      (fun j ↦ h (YTil ε j))) (utInnovCov w (fun j ↦ h (YTil ε j)) R)) =O[𝓝 0]
      fun _ : ℝ ↦ (1 : ℝ) := by
    simpa only [utKalmanGain_def, mul_one] using
      isBigO_matrix_mul_of_isBigO hP_YZ_tilde_bdd hS_tilde_inv_bdd
  have hS_tilde_bdd : (fun ε ↦ utInnovCov w (fun j ↦ h (YTil ε j)) R) =O[𝓝 0]
      fun _ : ℝ ↦ (1 : ℝ) :=
    hS_tilde_tend.isBigO_one ℝ
  have hΔZTil_bdd : (fun ε ↦ zMeas - weightedMean w (fun j ↦ h (YTil ε j))) =O[𝓝 0]
      fun _ : ℝ ↦ (1 : ℝ) :=
    (tendsto_const_nhds.sub hZ_mean_tend).isBigO_one ℝ
  exact ⟨hK_e,
    postMeanError_isBigO (meanError_isBigO w hE) hK_tilde_bdd hK_e
      (meanError_isBigO w hEZ) hΔZTil_bdd,
    postCovError_isBigO hP_YY_e hK_tilde_bdd hK_e hS_tilde_bdd hS_e⟩

/-- **Second-Order Posterior State & Covariance Accuracy of SPUKF** (`Proposed_Strategy.tex`,
Section III-A-2): under a $C^2$ process propagator $G$, a $C^1$ measurement model
$h$, and nonsingular measurement noise covariance $R$, the SPUKF Kalman gain error, posterior
mean state error $\widehat{\bm{Y}}^+ - \widetilde{\bm{Y}}^+$, and posterior covariance error
$\bm{P}_{YY}^+ - \widetilde{\bm{P}}_{YY}^+$ are all $O(\varepsilon^2)$ as $\varepsilon \to 0$. -/
theorem spukf_postError_isBigO (κ : ℝ) (hκ : (n : ℝ) + κ ≠ 0)
    {G : (Fin n → ℝ) → (Fin n → ℝ)} {y₀ : Fin n → ℝ}
    (hG : IteratedDifferentiableAt 2 G y₀)
    {h : (Fin n → ℝ) → (Fin m → ℝ)} (hh : ContDiffAt ℝ 1 h (G y₀))
    {R : Matrix (Fin m) (Fin m) ℝ} (hR : IsUnit R) (zMeas : Fin m → ℝ)
    (δ : SigmaPointIdx n → (Fin n → ℝ)) (hδ0 : δ none = 0) :
    let w := ukfWeight n κ
    let Y := fun (ε : ℝ) (i : SigmaPointIdx n) ↦ G (y₀ + ε • δ i)
    let YTil := fun (ε : ℝ) ↦ spukfSigmaPoints G y₀ (fun i ↦ ε • δ i)
    let Z := fun (ε : ℝ) (i : SigmaPointIdx n) ↦ h (Y ε i)
    let ZTil := fun (ε : ℝ) (i : SigmaPointIdx n) ↦ h (YTil ε i)
    let P_YZ_tilde := fun ε ↦ weightedCrossCov w (YTil ε) (ZTil ε)
    let P_e_YZ := fun ε ↦ crossCovErrorTerm w (Y ε) (YTil ε) (Z ε) (ZTil ε)
    let S_tilde := fun ε ↦ utInnovCov w (ZTil ε) R
    let S_e := fun ε ↦ crossCovErrorTerm w (Z ε) (ZTil ε) (Z ε) (ZTil ε)
    let K_tilde := fun ε ↦ utKalmanGain (P_YZ_tilde ε) (S_tilde ε)
    let K_e := fun ε ↦ kalmanGainError (P_YZ_tilde ε) (P_e_YZ ε) (S_tilde ε) (S_e ε)
    let P_YY_e := fun ε ↦ crossCovErrorTerm w (Y ε) (YTil ε) (Y ε) (YTil ε)
    ((fun ε ↦ K_e ε) =O[𝓝 0] fun ε ↦ |ε| ^ 2) ∧
    ((fun ε ↦ postMeanError (K_tilde ε) (K_e ε) (meanError w (Y ε) (YTil ε))
      (meanError w (Z ε) (ZTil ε)) (zMeas - weightedMean w (ZTil ε))) =O[𝓝 0]
      fun ε ↦ |ε| ^ 2) ∧
    ((fun ε ↦ postCovError (P_YY_e ε) (K_tilde ε) (K_e ε) (S_tilde ε) (S_e ε)) =O[𝓝 0]
      fun ε ↦ |ε| ^ 2) := by
  refine approxFilter_postError_isBigO (by omega : 1 ≤ 2) κ hκ hh hR zMeas δ
    (fun ε ↦ spukfSigmaPoints G y₀ (fun i ↦ ε • δ i)) ?_
    (spukf_pointwise_error_isBigO hG δ hδ0)
  intro i
  cases i with
  | none => simp
  | some p =>
    have htend := tendsto_clm_apply_zero (fderiv ℝ G y₀) (tendsto_smul_const_zero (δ (some p)))
    simpa [spukfSigmaPoints_some, spukfApproxPoint_def] using tendsto_const_nhds.add htend

/-- **Third-Order Posterior State & Covariance Accuracy of ESPUKF** (`richardson.tex`,
Section III-B): under a $C^3$ process propagator $G$, a $C^1$ measurement model
$h$, and nonsingular measurement noise covariance $R$, the ESPUKF Kalman gain error, posterior
mean state error $\widehat{\bm{Y}}^+ - \widehat{\bm{Y}}^{\mathrm{ESP},+}$, and posterior
covariance error $\bm{P}_{YY}^+ - \bm{P}_{YY}^{\mathrm{ESP},+}$ are all $O(\varepsilon^3)$
as $\varepsilon \to 0$. -/
theorem espukf_postError_isBigO (κ : ℝ) (hκ : (n : ℝ) + κ ≠ 0)
    {G : (Fin n → ℝ) → (Fin n → ℝ)} {y₀ : Fin n → ℝ}
    (hG : IteratedDifferentiableAt 3 G y₀)
    {h : (Fin n → ℝ) → (Fin m → ℝ)} (hh : ContDiffAt ℝ 1 h (G y₀))
    {R : Matrix (Fin m) (Fin m) ℝ} (hR : IsUnit R) (zMeas : Fin m → ℝ)
    (δ : SigmaPointIdx n → (Fin n → ℝ)) (hδ0 : δ none = 0) :
    let w := ukfWeight n κ
    let Y := fun (ε : ℝ) (i : SigmaPointIdx n) ↦ G (y₀ + ε • δ i)
    let YEsp := fun (ε : ℝ) ↦ espukfSigmaPoints G y₀ (fun i ↦ ε • δ i)
    let Z := fun (ε : ℝ) (i : SigmaPointIdx n) ↦ h (Y ε i)
    let ZEsp := fun (ε : ℝ) (i : SigmaPointIdx n) ↦ h (YEsp ε i)
    let P_YZ_esp := fun ε ↦ weightedCrossCov w (YEsp ε) (ZEsp ε)
    let P_e_YZ := fun ε ↦ crossCovErrorTerm w (Y ε) (YEsp ε) (Z ε) (ZEsp ε)
    let S_esp := fun ε ↦ utInnovCov w (ZEsp ε) R
    let S_e := fun ε ↦ crossCovErrorTerm w (Z ε) (ZEsp ε) (Z ε) (ZEsp ε)
    let K_esp := fun ε ↦ utKalmanGain (P_YZ_esp ε) (S_esp ε)
    let K_e := fun ε ↦ kalmanGainError (P_YZ_esp ε) (P_e_YZ ε) (S_esp ε) (S_e ε)
    let P_YY_e := fun ε ↦ crossCovErrorTerm w (Y ε) (YEsp ε) (Y ε) (YEsp ε)
    ((fun ε ↦ K_e ε) =O[𝓝 0] fun ε ↦ |ε| ^ 3) ∧
    ((fun ε ↦ postMeanError (K_esp ε) (K_e ε) (meanError w (Y ε) (YEsp ε))
      (meanError w (Z ε) (ZEsp ε)) (zMeas - weightedMean w (ZEsp ε))) =O[𝓝 0]
      fun ε ↦ |ε| ^ 3) ∧
    ((fun ε ↦ postCovError (P_YY_e ε) (K_esp ε) (K_e ε) (S_esp ε) (S_e ε)) =O[𝓝 0]
      fun ε ↦ |ε| ^ 3) := by
  have hDG_cont : ContinuousAt (fderiv ℝ G) y₀ :=
    continuousAt_fderiv_of_iteratedDifferentiableAt_two (hG.of_le (by omega : 2 ≤ 3))
  refine approxFilter_postError_isBigO (by omega : 1 ≤ 3) κ hκ hh hR zMeas δ
    (fun ε ↦ espukfSigmaPoints G y₀ (fun i ↦ ε • δ i)) ?_
    (espukf_pointwise_error_isBigO hG δ hδ0)
  intro i
  cases i with
  | none => simp
  | some p =>
    have h1 := tendsto_clm_apply_zero (fderiv ℝ G y₀) (tendsto_smul_const_zero (δ (some p)))
    have h2 := tendsto_clm_apply_zero (fderiv ℝ G y₀) (tendsto_half_smul_zero (δ (some p)))
    have h3 : Tendsto (fun ε : ℝ ↦ fderiv ℝ G (y₀ + (2 : ℝ)⁻¹ • (ε • δ (some p)))
        ((2 : ℝ)⁻¹ • (ε • δ (some p)))) (𝓝 0) (𝓝 0) := by
      have harg : Tendsto (fun ε : ℝ ↦ y₀ + (2 : ℝ)⁻¹ • (ε • δ (some p))) (𝓝 0) (𝓝 y₀) := by
        simpa using tendsto_const_nhds.add (tendsto_half_smul_zero (δ (some p)))
      have hpair : Tendsto (fun ε : ℝ ↦ (fderiv ℝ G (y₀ + (2 : ℝ)⁻¹ • (ε • δ (some p))),
          (2 : ℝ)⁻¹ • (ε • δ (some p)))) (𝓝 0) (𝓝 (fderiv ℝ G y₀, 0)) :=
        (hDG_cont.tendsto.comp harg).prodMk_nhds (tendsto_half_smul_zero (δ (some p)))
      have heval : Continuous (fun q : ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) × (Fin n → ℝ) ↦
          q.1 q.2) := isBoundedBilinearMap_apply.continuous
      have h03 : (fderiv ℝ G y₀, (0 : Fin n → ℝ)).1 (fderiv ℝ G y₀, (0 : Fin n → ℝ)).2 = 0 := by
        simp
      simpa [Function.comp_def, h03] using heval.continuousAt.tendsto.comp hpair
    have hrew : ∀ ε : ℝ, richardsonExtrap G y₀ (ε • δ (some p)) =
        G y₀ + ((2 : ℝ) • (fderiv ℝ G y₀ ((2 : ℝ)⁻¹ • (ε • δ (some p))) +
          fderiv ℝ G (y₀ + (2 : ℝ)⁻¹ • (ε • δ (some p))) ((2 : ℝ)⁻¹ • (ε • δ (some p)))) -
          fderiv ℝ G y₀ (ε • δ (some p))) := by
      intro ε
      rw [richardsonExtrap_def, richardsonN2_def, richardsonN1_def]
      module
    simp_rw [espukfSigmaPoints_some, hrew]
    simpa using tendsto_const_nhds.add (((h2.add h3).const_smul (2 : ℝ)).sub h1)

end FilterAsymptotics

end

end Papers.arxiv_1608_05497
