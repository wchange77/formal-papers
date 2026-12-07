module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Himanshu Prabhat, Raktim Bhattacharya, "A
   Convex Optimization Framework for Computing Robustness Margins of Kalman Filters",
   arXiv:2403.02996 (v1), https://arxiv.org/abs/2403.02996v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Minimax.Filter.ContinuousRiccati
public import Papers.arxiv_2403_02996.BlockSchur

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Continuous-Time Kalman–Bucy Filter Robustness Margins via Convex Linear Matrix Inequalities

Formalization of Section II-B of Himanshu Prabhat and Raktim Bhattacharya,
*A Convex Optimization Framework for Computing Robustness Margins of Kalman Filters*
(`arXiv:2403.02996v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Model & covariance ODE** (`\elab{modelct}`, `\elab{Contss}`, `\elab{Contssineq}`):
   `contStateDeriv`, `contMeasModel`, `contCovDerivRHS`, `contCovDerivRHS_eq_symPart`,
   `contCovDerivRHS_eq_matrixRiccatiRHS_add_sq`, `contCovDerivRHS_optimalGain_eq_matrixRiccatiRHS`,
   `posSemidef_contCovDerivRHS_mono_noise`, `posSemidef_sub_of_hasDerivAt_contCovDerivRHS`,
   `IsContSteadyStateCov`, `contSteadyStateLHS`.
2. **Theorem 2 fixed-covariance LMI** (`\thmlab{thm2}`, `\elab{thm2}`, `\elab{T2Const}`):
   `contFixedCovInvLMIMatrix`, `contFixedCovLMIMatrix`, strict & boundary-inclusive Schur
   equivalences (`neg_posSemidef_contFixedCovInvLMIMatrix_iff`,
   `neg_posSemidef_contFixedCovLMIMatrix_iff`, `neg_posSemidef_contFixedCovLMIMatrix_iff_nonneg`,
   `neg_posSemidef_contFixedCovLMIMatrix_iff_contCovDerivRHS`),
   `nonneg_precision_of_neg_posSemidef_contFixedCovLMIMatrix`, `convex_contFixedCovFeasibleSet`,
   `convexOn_contFixedCovFeasibleSet_robustnessCost`,
   `convexOn_contFixedCovFeasibleSet_weightedRobustnessCost`.
3. **Corollary 2 trace-budget LMI** (`\thmlab{Cor2}`, `\elab{Cor2}`): `contCongruentLHS`,
   `contTraceBoundLMIMatrix`, `neg_posSemidef_contCongruentLHS_iff`,
   `neg_posSemidef_contTraceBoundLMIMatrix_iff`,
   `neg_posSemidef_contTraceBoundLMIMatrix_iff_nonneg`,
   `neg_posSemidef_contTraceBoundLMIMatrix_iff_contSteadyStateLHS`, `corollary2_feasible_iff`,
   `corollary2_feasible_iff_unconditional`, `corollary2_recovery_iff`,
   `convex_corollary2FeasibleSet`, `convexOn_corollary2FeasibleSet_robustnessCost`,
   `convexOn_corollary2FeasibleSet_weightedRobustnessCost`.
4. **Sparse sensing & degradation**: `col_gain_eq_zero_of_contFixedCovLMI_of_precision_eq_zero`,
   `col_recoveredGain_eq_zero_of_contTraceBoundLMI_of_precision_eq_zero`,
   `neg_posSemidef_contFixedCovLMIMatrix_mono`, `neg_posSemidef_contTraceBoundLMIMatrix_mono`.

## Source correspondence (`root.tex`, Section II-B)

- `\elab{modelct}`, `\elab{Contss}` (lines 192–211): Sections 1–2.
- Theorem 2 (`\thmlab{thm2}`, `\elab{thm2}`, `\elab{Contssineq}`, `\elab{T2Const}`, lines 213–250):
  Section 3.
- Corollary 2 (`\thmlab{Cor2}`, `\elab{Cor2}`, lines 251–274): Sections 4–5.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_02996

open Matrix Set
open PaperLib.Matrix (matrixRiccatiRHS matrixRiccatiRHS_def)
open scoped MatrixOrder

/-! ### 1. Continuous-time state dynamics and measurement model (`\elab{modelct}`) -/

section ContinuousModel

variable {n m p : Type*} [Fintype n]

/-- Continuous-time linear state dynamics $\dot{x}(t) = A x(t) + B w(t)$. -/
def contStateDeriv [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (x : n → ℝ) (w : m → ℝ) : n → ℝ := A *ᵥ x + B *ᵥ w

/-- Definitional unfolding of `contStateDeriv`. -/
theorem contStateDeriv_def [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (x : n → ℝ) (w : m → ℝ) : contStateDeriv A B x w = A *ᵥ x + B *ᵥ w := by rfl

/-- Componentwise evaluation of `contStateDeriv`. -/
@[simp, grind =]
theorem contStateDeriv_apply [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (x : n → ℝ) (w : m → ℝ) (i : n) :
    contStateDeriv A B x w i = (A *ᵥ x) i + (B *ᵥ w) i := by rfl

/-- Continuous-time linear measurement model $y(t) = C x(t) + n(t)$. -/
def contMeasModel (C : Matrix p n ℝ) (x : n → ℝ) (n_noise : p → ℝ) : p → ℝ := C *ᵥ x + n_noise

/-- Definitional unfolding of `contMeasModel`. -/
theorem contMeasModel_def (C : Matrix p n ℝ) (x : n → ℝ) (n_noise : p → ℝ) :
    contMeasModel C x n_noise = C *ᵥ x + n_noise := by rfl

/-- Componentwise evaluation of `contMeasModel`. -/
@[simp, grind =]
theorem contMeasModel_apply (C : Matrix p n ℝ) (x : n → ℝ) (n_noise : p → ℝ) (i : p) :
    contMeasModel C x n_noise i = (C *ᵥ x) i + n_noise i := by rfl

end ContinuousModel

/-! ### 2. Continuous-time Kalman–Bucy covariance dynamics and steady-state equations -/

section ContinuousCovarianceDynamics

variable {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]

/-- Continuous-time Kalman–Bucy error covariance differential operator
$\dot{\Sigma} = (A - K C)\Sigma + \Sigma (A - K C)^\top + K R K^\top + B Q B^\top$. -/
def contCovDerivRHS (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (Q : Matrix m m ℝ) (R : Matrix p p ℝ) (K : Matrix n p ℝ) (P : Matrix n n ℝ) : Matrix n n ℝ :=
  (A - K * C) * P + P * (A - K * C)ᵀ + K * R * Kᵀ + B * Q * Bᵀ

/-- Definitional unfolding of `contCovDerivRHS`. -/
theorem contCovDerivRHS_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (Q : Matrix m m ℝ) (R : Matrix p p ℝ) (K : Matrix n p ℝ) (P : Matrix n n ℝ) :
    contCovDerivRHS A B C Q R K P =
      (A - K * C) * P + P * (A - K * C)ᵀ + K * R * Kᵀ + B * Q * Bᵀ := by rfl

/-- Symmetry preservation of `contCovDerivRHS` when $\Sigma$, $Q$, and $R$ are symmetric. -/
theorem isSymm_contCovDerivRHS (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    {Q : Matrix m m ℝ} {R : Matrix p p ℝ} (K : Matrix n p ℝ) {P : Matrix n n ℝ}
    (hP : P.IsSymm) (hQ : Q.IsSymm) (hR : R.IsSymm) :
    (contCovDerivRHS A B C Q R K P).IsSymm := by
  rw [contCovDerivRHS_def, IsSymm, transpose_add, transpose_add, transpose_add]
  simp only [transpose_mul, transpose_transpose, hP.eq, hQ.eq, hR.eq, Matrix.mul_assoc]; abel

/-- For symmetric $\Sigma$, `contCovDerivRHS` rewrites the Lyapunov term via `symPart`. -/
theorem contCovDerivRHS_eq_symPart (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (Q : Matrix m m ℝ) (R : Matrix p p ℝ) (K : Matrix n p ℝ) {P : Matrix n n ℝ} (hP : P.IsSymm) :
    contCovDerivRHS A B C Q R K P = symPart ((A - K * C) * P) + K * R * Kᵀ + B * Q * Bᵀ := by
  rw [contCovDerivRHS_def, symPart_def, transpose_mul, hP.eq]

/-- Completion-of-squares identity connecting `contCovDerivRHS` to `Matrix.matrixRiccatiRHS` and
the optimal Kalman–Bucy gain $K^* = \Sigma C^\top R^{-1}$. -/
theorem contCovDerivRHS_eq_matrixRiccatiRHS_add_sq [DecidableEq p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (Q : Matrix m m ℝ)
    {R : Matrix p p ℝ} (K : Matrix n p ℝ) {P : Matrix n n ℝ} (hP : P.IsSymm) (hR : R.PosDef) :
    contCovDerivRHS A B C Q R K P =
      matrixRiccatiRHS A B Q C R⁻¹ P + (K - P * Cᵀ * R⁻¹) * R * (K - P * Cᵀ * R⁻¹)ᵀ := by
  have hRdet : IsUnit R.det := isUnit_iff_isUnit_det R |>.mp hR.isUnit
  have hRinv_symm : (R⁻¹)ᵀ = R⁻¹ := by
    rw [transpose_nonsing_inv, isHermitian_iff_isSymm.mp hR.isHermitian]
  have hT1 : (A - K * C)ᵀ = Aᵀ - Cᵀ * Kᵀ := by rw [transpose_sub, transpose_mul]
  have hT2 : (K - P * Cᵀ * R⁻¹)ᵀ = Kᵀ - R⁻¹ * C * P := by
    rw [transpose_sub, transpose_mul, transpose_mul, transpose_transpose, hRinv_symm, hP.eq,
      Matrix.mul_assoc]
  rw [contCovDerivRHS_def, matrixRiccatiRHS_def, hT1, hT2]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc R R⁻¹ (C * P), mul_nonsing_inv R hRdet, Matrix.one_mul,
    ← Matrix.mul_assoc R⁻¹ R Kᵀ, nonsing_inv_mul R hRdet, Matrix.one_mul]; abel

/-- At $K^* = \Sigma C^\top R^{-1}$, `contCovDerivRHS` reduces to `Matrix.matrixRiccatiRHS`. -/
theorem contCovDerivRHS_optimalGain_eq_matrixRiccatiRHS [DecidableEq p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (Q : Matrix m m ℝ)
    {R : Matrix p p ℝ} {P : Matrix n n ℝ} (hP : P.IsSymm) (hR : R.PosDef) :
    contCovDerivRHS A B C Q R (P * Cᵀ * R⁻¹) P = matrixRiccatiRHS A B Q C R⁻¹ P := by
  rw [contCovDerivRHS_eq_matrixRiccatiRHS_add_sq A B C Q (P * Cᵀ * R⁻¹) hP hR, sub_self,
    Matrix.zero_mul, Matrix.zero_mul, add_zero]

/-- Steady-state continuous-time Kalman–Bucy covariance equation (`\elab{Contss}`):
$(A - K C)\Sigma_\infty + \Sigma_\infty (A - K C)^\top + K R K^\top + B Q B^\top = 0$. -/
def IsContSteadyStateCov (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (Q : Matrix m m ℝ) (R : Matrix p p ℝ) (K : Matrix n p ℝ) (Pss : Matrix n n ℝ) : Prop :=
  contCovDerivRHS A B C Q R K Pss = 0

/-- Characterization of `IsContSteadyStateCov`. -/
@[simp, grind =]
theorem isContSteadyStateCov_iff (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (Q : Matrix m m ℝ) (R : Matrix p p ℝ) (K : Matrix n p ℝ) (Pss : Matrix n n ℝ) :
    IsContSteadyStateCov A B C Q R K Pss ↔ contCovDerivRHS A B C Q R K Pss = 0 := by rfl

/-- Relaxed continuous-time steady-state Lyapunov matrix expression (`\elab{Contssineq}`):
$\mathrm{sym}((A - K C)\Sigma_\infty) + B Q B^\top + K R K^\top$. -/
def contSteadyStateLHS (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (Q : Matrix m m ℝ) (R : Matrix p p ℝ) (K : Matrix n p ℝ) (Pss : Matrix n n ℝ) : Matrix n n ℝ :=
  symPart ((A - K * C) * Pss) + B * Q * Bᵀ + K * R * Kᵀ

/-- Definitional unfolding of `contSteadyStateLHS`. -/
theorem contSteadyStateLHS_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (Q : Matrix m m ℝ) (R : Matrix p p ℝ) (K : Matrix n p ℝ) (Pss : Matrix n n ℝ) :
    contSteadyStateLHS A B C Q R K Pss =
      symPart ((A - K * C) * Pss) + B * Q * Bᵀ + K * R * Kᵀ := by rfl

/-- For symmetric $\Sigma_\infty$, `contSteadyStateLHS` coincides with `contCovDerivRHS`. -/
theorem contSteadyStateLHS_eq_contCovDerivRHS (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (C : Matrix p n ℝ) (Q : Matrix m m ℝ) (R : Matrix p p ℝ) (K : Matrix n p ℝ)
    {Pss : Matrix n n ℝ} (hPss : Pss.IsSymm) :
    contSteadyStateLHS A B C Q R K Pss = contCovDerivRHS A B C Q R K Pss := by
  rw [contSteadyStateLHS_def, contCovDerivRHS_eq_symPart A B C Q R K hPss]; abel

/-- Noise Loewner monotonicity of `contCovDerivRHS`: increasing $Q$ and $R$ in the Loewner order
increases the error covariance derivative right-hand side. -/
theorem posSemidef_contCovDerivRHS_mono_noise (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (C : Matrix p n ℝ) {Q₁ Q₂ : Matrix m m ℝ} {R₁ R₂ : Matrix p p ℝ}
    (K : Matrix n p ℝ) (P : Matrix n n ℝ)
    (hQ : (Q₂ - Q₁).PosSemidef) (hR : (R₂ - R₁).PosSemidef) :
    (contCovDerivRHS A B C Q₂ R₂ K P - contCovDerivRHS A B C Q₁ R₁ K P).PosSemidef := by
  have hdiff : contCovDerivRHS A B C Q₂ R₂ K P - contCovDerivRHS A B C Q₁ R₁ K P =
      K * (R₂ - R₁) * Kᴴ + B * (Q₂ - Q₁) * Bᴴ := by
    simp only [contCovDerivRHS_def, conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub,
      Matrix.sub_mul]; abel
  rw [hdiff]
  exact (hR.mul_mul_conjTranspose_same K).add (hQ.mul_mul_conjTranspose_same B)

/-- Differential comparison bound for the continuous-time covariance ODE: if $P$ solves
$\dot{P}(t) = \mathrm{contCovDerivRHS}(P(t))$ on $[0, T]$ ($T \ge 0$), $P_{\mathrm{ss}}$ and
$P(T)$ are symmetric, $-\mathrm{contCovDerivRHS}(P_{\mathrm{ss}}) \succeq 0$, and
$P_{\mathrm{ss}} - P(0) \succeq 0$, then $P_{\mathrm{ss}} - P(T) \succeq 0$. -/
theorem posSemidef_sub_of_hasDerivAt_contCovDerivRHS (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (C : Matrix p n ℝ) (Q : Matrix m m ℝ) (R : Matrix p p ℝ) (K : Matrix n p ℝ)
    {Pss : Matrix n n ℝ} {P : ℝ → Matrix n n ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hP : ∀ t ∈ Icc 0 T, HasDerivAt P (contCovDerivRHS A B C Q R K (P t)) t)
    (hPss_symm : Pss.IsSymm) (hPT_symm : (P T).IsSymm)
    (hrelax : (-contCovDerivRHS A B C Q R K Pss).PosSemidef)
    (h0 : (Pss - P 0).PosSemidef) :
    (Pss - P T).PosSemidef := by
  let M : Matrix n n ℝ := A - K * C
  let D : ℝ → Matrix n n ℝ := fun t ↦ Pss - P t
  let S : Matrix n n ℝ := -contCovDerivRHS A B C Q R K Pss
  let L : (n → ℝ) →L[ℝ] (n → ℝ) :=
    { toFun := fun x ↦ -(Mᵀ *ᵥ x)
      map_add' := fun x y ↦ by rw [mulVec_add, neg_add]
      map_smul' := fun c x ↦ by rw [mulVec_smul, smul_neg]; rfl
      cont := continuous_pi fun i ↦ by
        change Continuous (fun x : n → ℝ ↦ -∑ j : n, M j i * x j); fun_prop }
  have hL_apply (x : n → ℝ) : L x = -(Mᵀ *ᵥ x) := rfl
  have hD_rhs (t : ℝ) : -contCovDerivRHS A B C Q R K (P t) = M * D t + D t * Mᵀ + S := by
    simp only [M, D, S, contCovDerivRHS_def, Matrix.mul_sub, Matrix.sub_mul]; abel
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_iff_isSymm.mpr (hPss_symm.sub hPT_symm)) fun u ↦ ?_
  let v : n → ℝ := NormedSpace.exp ((-T) • L) u
  let w : ℝ → n → ℝ := fun t ↦ NormedSpace.exp (t • L) v
  let g : ℝ → ℝ := fun t ↦ w t ⬝ᵥ (D t *ᵥ w t)
  have hw_deriv (t : ℝ) : HasDerivAt w (-(Mᵀ *ᵥ w t)) t := by
    simpa only [map_zero, add_zero, mul_apply_eq_comp, ContinuousLinearMap.comp_apply,
      hL_apply] using (hasDerivAt_exp_smul_const' L t).clm_apply (hasDerivAt_const t v)
  have hg_deriv (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivAt g (w t ⬝ᵥ (S *ᵥ w t)) t := by
    have hD_e (i j : n) : HasDerivAt (fun s ↦ D s i j) ((M * D t + D t * Mᵀ + S) i j) t := by
      simpa only [D, Matrix.sub_apply, zero_sub, ← Matrix.neg_apply, hD_rhs t] using
        (hasDerivAt_const t (Pss i j)).fun_sub (hasDerivAt_pi.mp (hasDerivAt_pi.mp (hP t ht) i) j)
    have hw_e (i : n) : HasDerivAt (fun s ↦ w s i) (-(Mᵀ *ᵥ w t) i) t :=
      hasDerivAt_pi.mp (hw_deriv t) i
    have hg_eq : g = fun s ↦ ∑ i : n, ∑ j : n, w s i * D s i j * w s j := by
      ext s; simp only [g, dotProduct, mulVec, Finset.mul_sum, mul_assoc]
    have hsum : HasDerivAt g (∑ i : n, ∑ j : n,
        ((-(Mᵀ *ᵥ w t) i * D t i j + w t i * (M * D t + D t * Mᵀ + S) i j) * w t j +
          w t i * D t i j * (-(Mᵀ *ᵥ w t) j))) t := by
      rw [hg_eq]
      exact HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
        ((hw_e i).mul (hD_e i j)).mul (hw_e j)
    have hval : (∑ i : n, ∑ j : n,
          ((-(Mᵀ *ᵥ w t) i * D t i j + w t i * (M * D t + D t * Mᵀ + S) i j) * w t j +
            w t i * D t i j * (-(Mᵀ *ᵥ w t) j))) = w t ⬝ᵥ (S *ᵥ w t) := by
      have h1 : (-(Mᵀ *ᵥ w t)) ⬝ᵥ (D t *ᵥ w t) = -(w t ⬝ᵥ ((M * D t) *ᵥ w t)) := by
        rw [neg_dotProduct, mulVec_transpose, ← dotProduct_mulVec, mulVec_mulVec]
      have h2 : w t ⬝ᵥ (D t *ᵥ (-(Mᵀ *ᵥ w t))) = -(w t ⬝ᵥ ((D t * Mᵀ) *ᵥ w t)) := by
        rw [mulVec_neg, dotProduct_neg, mulVec_mulVec]
      trans (-(Mᵀ *ᵥ w t)) ⬝ᵥ (D t *ᵥ w t) + w t ⬝ᵥ ((M * D t + D t * Mᵀ + S) *ᵥ w t) +
          w t ⬝ᵥ (D t *ᵥ (-(Mᵀ *ᵥ w t)))
      · simp only [dotProduct, mulVec, Pi.neg_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      · rw [h1, h2]; simp only [add_mulVec, dotProduct_add]; ring
    rwa [hval] at hsum
  have hg_mono : MonotoneOn g (Icc 0 T) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 T)
      (fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [(hg_deriv t (interior_subset ht)).deriv]
        simpa only [star_trivial] using hrelax.dotProduct_mulVec_nonneg (w t))
  have hwT : w T = u := by
    have hcomm : Commute (T • L) ((-T) • L) := ((Commute.refl L).smul_left T).smul_right (-T)
    have hrad := NormedSpace.expSeries_radius_eq_top ℝ ((n → ℝ) →L[ℝ] (n → ℝ))
    change (NormedSpace.exp (T • L) * NormedSpace.exp ((-T) • L)) u = u
    rw [← NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) hcomm
        (hrad.symm ▸ edist_lt_top _ _) (hrad.symm ▸ edist_lt_top _ _),
      ← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero, one_apply_eq_self]
  have hle := hg_mono ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT
  have hg0 : 0 ≤ g 0 := by simpa only [g, D, star_trivial] using h0.dotProduct_mulVec_nonneg (w 0)
  simpa only [g, D, hwT, star_trivial] using hg0.trans hle

end ContinuousCovarianceDynamics

/-! ### 3. Fixed steady-state covariance continuous-time LMI (`\thmlab{thm2}`, `\elab{thm2}`) -/

section Theorem2ContinuousFixedCov

variable {n m p : Type*} [Fintype n] [Fintype p]

/-- The $3 \times 3$ block matrix in the proof of Theorem 2 (`\elab{T2Const}`) with general
precision blocks $Q^{-1}$ and $R^{-1}$. -/
def contFixedCovInvLMIMatrix (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (Pss : Matrix n n ℝ) (K : Matrix n p ℝ) (Qinv : Matrix m m ℝ) (Rinv : Matrix p p ℝ) :
    Matrix (n ⊕ (m ⊕ p)) (n ⊕ (m ⊕ p)) ℝ :=
  fromBlocks (symPart ((A - K * C) * Pss)) (fromCols B K) (fromCols B K)ᵀ
    (fromBlocks (-Qinv) 0 0 (-Rinv))

/-- Definitional unfolding of `contFixedCovInvLMIMatrix`. -/
theorem contFixedCovInvLMIMatrix_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (Pss : Matrix n n ℝ) (K : Matrix n p ℝ) (Qinv : Matrix m m ℝ) (Rinv : Matrix p p ℝ) :
    contFixedCovInvLMIMatrix A B C Pss K Qinv Rinv =
      fromBlocks (symPart ((A - K * C) * Pss)) (fromCols B K) (fromCols B K)ᵀ
        (fromBlocks (-Qinv) 0 0 (-Rinv)) := by rfl

/-- The $3 \times 3$ block LMI matrix of Theorem 2 with diagonal precision vectors
$\eta \in \mathbb{R}^m$ and $\zeta \in \mathbb{R}^p$. -/
def contFixedCovLMIMatrix [DecidableEq m] [DecidableEq p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (Pss : Matrix n n ℝ)
    (K : Matrix n p ℝ) (η : m → ℝ) (ζ : p → ℝ) : Matrix (n ⊕ (m ⊕ p)) (n ⊕ (m ⊕ p)) ℝ :=
  contFixedCovInvLMIMatrix A B C Pss K (diagonal η) (diagonal ζ)

/-- Definitional unfolding of `contFixedCovLMIMatrix`. -/
theorem contFixedCovLMIMatrix_def [DecidableEq m] [DecidableEq p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (Pss : Matrix n n ℝ)
    (K : Matrix n p ℝ) (η : m → ℝ) (ζ : p → ℝ) :
    contFixedCovLMIMatrix A B C Pss K η ζ =
      contFixedCovInvLMIMatrix A B C Pss K (diagonal η) (diagonal ζ) := by rfl

/-- **Schur complement theorem for `\elab{T2Const}`**: for $Q^{-1}, R^{-1} \succ 0$,
`(-contFixedCovInvLMIMatrix A B C Pss K Qinv Rinv).PosSemidef` holds iff
`(-contSteadyStateLHS A B C Qinv⁻¹ Rinv⁻¹ K Pss).PosSemidef`. -/
theorem neg_posSemidef_contFixedCovInvLMIMatrix_iff [Fintype m] [DecidableEq m] [DecidableEq p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (Pss : Matrix n n ℝ)
    (K : Matrix n p ℝ) {Qinv : Matrix m m ℝ} {Rinv : Matrix p p ℝ}
    (hQinv : Qinv.PosDef) (hRinv : Rinv.PosDef) :
    (-contFixedCovInvLMIMatrix A B C Pss K Qinv Rinv).PosSemidef ↔
      (-contSteadyStateLHS A B C Qinv⁻¹ Rinv⁻¹ K Pss).PosSemidef := by
  rw [contFixedCovInvLMIMatrix_def, contSteadyStateLHS_def]
  exact neg_posSemidef_fromBlocks_two_diag_iff (symPart ((A - K * C) * Pss)) B K hQinv hRinv

/-- **Theorem 2 Schur complement equivalence (`\thmlab{thm2}`, `\elab{thm2}`)**: for $\eta > 0$ and
$\zeta > 0$, `contFixedCovLMIMatrix A B C Pss K η ζ ⪯ 0` holds iff `\elab{Contssineq}` holds with
$Q = (\mathrm{diag}(\eta))^{-1}$ and $R = (\mathrm{diag}(\zeta))^{-1}$. -/
theorem neg_posSemidef_contFixedCovLMIMatrix_iff [Fintype m] [DecidableEq m] [DecidableEq p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (Pss : Matrix n n ℝ)
    (K : Matrix n p ℝ) {η : m → ℝ} {ζ : p → ℝ}
    (hη : ∀ i, 0 < η i) (hζ : ∀ j, 0 < ζ j) :
    (-contFixedCovLMIMatrix A B C Pss K η ζ).PosSemidef ↔
      (-contSteadyStateLHS A B C (covFromPrecision η) (covFromPrecision ζ) K Pss).PosSemidef := by
  rw [contFixedCovLMIMatrix_def,
    neg_posSemidef_contFixedCovInvLMIMatrix_iff A B C Pss K
      (PosDef.diagonal hη) (PosDef.diagonal hζ),
    inv_diagonal_eq_covFromPrecision hη, inv_diagonal_eq_covFromPrecision hζ]

/-- **Boundary-inclusive Theorem 2 Schur complement equivalence** on the full nonnegative orthant
$\eta \in \mathbb{R}_+^m$, $\zeta \in \mathbb{R}_+^p$. -/
theorem neg_posSemidef_contFixedCovLMIMatrix_iff_nonneg [Fintype m] [DecidableEq m] [DecidableEq p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (Pss : Matrix n n ℝ)
    (K : Matrix n p ℝ) (η : m → ℝ) (ζ : p → ℝ) :
    (-contFixedCovLMIMatrix A B C Pss K η ζ).PosSemidef ↔
      (∀ i, 0 ≤ η i) ∧ (∀ j, 0 ≤ ζ j) ∧
        (∀ i, η i = 0 → ∀ r, B r i = 0) ∧ (∀ j, ζ j = 0 → ∀ r, K r j = 0) ∧
        (-contSteadyStateLHS A B C (covFromPrecision η) (covFromPrecision ζ)
          K Pss).PosSemidef := by
  rw [contFixedCovLMIMatrix_def, contFixedCovInvLMIMatrix_def,
    neg_posSemidef_fromBlocks_two_diag_nonneg_iff]
  simp only [contSteadyStateLHS_def]

/-- Symmetric-$\Sigma_\infty$ form of Theorem 2 relating `contFixedCovLMIMatrix` directly to
`contCovDerivRHS` when $\Sigma_\infty$ is symmetric and $\eta, \zeta > 0$. -/
theorem neg_posSemidef_contFixedCovLMIMatrix_iff_contCovDerivRHS
    [Fintype m] [DecidableEq m] [DecidableEq p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) {Pss : Matrix n n ℝ}
    (K : Matrix n p ℝ) {η : m → ℝ} {ζ : p → ℝ}
    (hPss : Pss.IsSymm) (hη : ∀ i, 0 < η i) (hζ : ∀ j, 0 < ζ j) :
    (-contFixedCovLMIMatrix A B C Pss K η ζ).PosSemidef ↔
      (-contCovDerivRHS A B C (covFromPrecision η) (covFromPrecision ζ) K Pss).PosSemidef := by
  rw [neg_posSemidef_contFixedCovLMIMatrix_iff A B C Pss K hη hζ,
    contSteadyStateLHS_eq_contCovDerivRHS A B C _ _ K hPss]

/-- Positive semidefiniteness of `-contFixedCovLMIMatrix` forces $\eta \ge 0$ and $\zeta \ge 0$. -/
theorem nonneg_precision_of_neg_posSemidef_contFixedCovLMIMatrix
    [Finite m] [DecidableEq m] [DecidableEq p]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ} {Pss : Matrix n n ℝ}
    {K : Matrix n p ℝ} {η : m → ℝ} {ζ : p → ℝ}
    (hLMI : (-contFixedCovLMIMatrix A B C Pss K η ζ).PosSemidef) :
    (∀ i, 0 ≤ η i) ∧ (∀ j, 0 ≤ ζ j) := by
  classical
  have := Fintype.ofFinite m
  have h := (neg_posSemidef_contFixedCovLMIMatrix_iff_nonneg A B C Pss K η ζ).mp hLMI
  exact ⟨h.1, h.2.1⟩

/-- Affine combination identity for `contFixedCovLMIMatrix` when $a + b = 1$. -/
theorem contFixedCovLMIMatrix_affine_comb [DecidableEq m] [DecidableEq p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (Pss : Matrix n n ℝ)
    (K₁ K₂ : Matrix n p ℝ) (η₁ η₂ : m → ℝ) (ζ₁ ζ₂ : p → ℝ) {a b : ℝ} (hab : a + b = 1) :
    contFixedCovLMIMatrix A B C Pss (a • K₁ + b • K₂) (a • η₁ + b • η₂) (a • ζ₁ + b • ζ₂) =
      a • contFixedCovLMIMatrix A B C Pss K₁ η₁ ζ₁ +
        b • contFixedCovLMIMatrix A B C Pss K₂ η₂ ζ₂ := by
  have hA : A - (a • K₁ + b • K₂) * C = a • (A - K₁ * C) + b • (A - K₂ * C) := by
    conv_lhs => enter [1]; rw [show A = a • A + b • A by rw [← add_smul, hab, one_smul]]
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, smul_sub, smul_sub]; abel
  have hsym : symPart ((A - (a • K₁ + b • K₂) * C) * Pss) =
      a • symPart ((A - K₁ * C) * Pss) + b • symPart ((A - K₂ * C) * Pss) := by
    rw [hA, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, symPart_add, symPart_smul,
      symPart_smul]
  have hL : fromCols B (a • K₁ + b • K₂) = a • fromCols B K₁ + b • fromCols B K₂ := by
    conv_lhs => rw [show B = a • B + b • B by rw [← add_smul, hab, one_smul]]
    exact fromCols_linear_comb B B K₁ K₂ a b
  have hD := fromBlocks_linear_comb (-diagonal η₁) (-diagonal η₂)
    (0 : Matrix m p ℝ) 0 (0 : Matrix p m ℝ) 0 (-diagonal ζ₁) (-diagonal ζ₂) a b
  simp only [← neg_diagonal_linear_comb, smul_zero, add_zero] at hD
  rw [contFixedCovLMIMatrix_def, contFixedCovLMIMatrix_def, contFixedCovLMIMatrix_def,
    contFixedCovInvLMIMatrix_def, contFixedCovInvLMIMatrix_def, contFixedCovInvLMIMatrix_def,
    hsym, hL, transpose_add, transpose_smul, transpose_smul, hD]
  exact fromBlocks_linear_comb _ _ _ _ _ _ _ _ a b

/-- **Convexity of the Theorem 2 LMI feasible set** in $(K, \eta, \zeta)$. -/
theorem convex_contFixedCovFeasibleSet [DecidableEq m] [DecidableEq p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (Pss : Matrix n n ℝ) :
    Convex ℝ {x : Matrix n p ℝ × (m → ℝ) × (p → ℝ) |
      (-contFixedCovLMIMatrix A B C Pss x.1 x.2.1 x.2.2).PosSemidef} := by
  intro x hx y hy a b ha hb hab
  simp only [mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd] at hx hy ⊢
  rw [contFixedCovLMIMatrix_affine_comb A B C Pss x.1 y.1 x.2.1 y.2.1 x.2.2 y.2.2 hab,
    neg_add, ← smul_neg, ← smul_neg]
  exact (hx.smul ha).add (hy.smul hb)

/-- **Theorem 2 convex optimization problem**: for $\gamma \ge 0$ and $\lambda \ge 1$,
`robustnessCost γ lam` is convex on the Theorem 2 LMI feasible set. -/
theorem convexOn_contFixedCovFeasibleSet_robustnessCost [Fintype m]
    [DecidableEq m] [DecidableEq p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (Pss : Matrix n n ℝ)
    {γ lam : ℝ} (hγ : 0 ≤ γ) (hlam : 1 ≤ lam) :
    ConvexOn ℝ {x : Matrix n p ℝ × (m → ℝ) × (p → ℝ) |
        (-contFixedCovLMIMatrix A B C Pss x.1 x.2.1 x.2.2).PosSemidef}
      (fun x ↦ robustnessCost γ lam x.2.1 x.2.2) := by
  refine ⟨convex_contFixedCovFeasibleSet A B C Pss, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simpa only [Prod.snd_add, Prod.smul_snd] using
    (convexOn_univ_robustnessCost hγ hlam).2 (mem_univ x.2) (mem_univ y.2) ha hb hab

/-- **Theorem 2 weighted convex optimization problem**: for $\gamma \ge 0$, $\lambda \ge 1$, and
weights $W_q, W_r$, `weightedRobustnessCost γ lam Wq Wr` is convex on the Theorem 2 feasible set. -/
theorem convexOn_contFixedCovFeasibleSet_weightedRobustnessCost [Fintype m]
    [DecidableEq m] [DecidableEq p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (Pss : Matrix n n ℝ)
    {γ lam : ℝ} (hγ : 0 ≤ γ) (hlam : 1 ≤ lam) (Wq : Matrix m m ℝ) (Wr : Matrix p p ℝ) :
    ConvexOn ℝ {x : Matrix n p ℝ × (m → ℝ) × (p → ℝ) |
        (-contFixedCovLMIMatrix A B C Pss x.1 x.2.1 x.2.2).PosSemidef}
      (fun x ↦ weightedRobustnessCost γ lam Wq Wr x.2.1 x.2.2) := by
  refine ⟨convex_contFixedCovFeasibleSet A B C Pss, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simpa only [Prod.snd_add, Prod.smul_snd] using
    (convexOn_univ_weightedRobustnessCost hγ hlam Wq Wr).2 (mem_univ x.2) (mem_univ y.2) ha hb hab

end Theorem2ContinuousFixedCov

/-! ### 4. Trace-budget continuous-time LMI (`\thmlab{Cor2}`, `\elab{Cor2}`) -/

section Corollary2ContinuousTraceBound

variable {n m p : Type*} [Fintype n] [Fintype p]

/-- The $3 \times 3$ block LMI matrix of Corollary 2 with blocks $\mathrm{sym}(Z A - W C)$,
$Z B$, $W$, $-\mathrm{diag}(\eta)$, and $-\mathrm{diag}(\zeta)$. -/
def contTraceBoundLMIMatrix [DecidableEq m] [DecidableEq p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (Z : Matrix n n ℝ)
    (W : Matrix n p ℝ) (η : m → ℝ) (ζ : p → ℝ) : Matrix (n ⊕ (m ⊕ p)) (n ⊕ (m ⊕ p)) ℝ :=
  fromBlocks (symPart (Z * A - W * C)) (fromCols (Z * B) W) (fromCols (Z * B) W)ᵀ
    (fromBlocks (-diagonal η) 0 0 (-diagonal ζ))

/-- Definitional unfolding of `contTraceBoundLMIMatrix`. -/
theorem contTraceBoundLMIMatrix_def [DecidableEq m] [DecidableEq p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (Z : Matrix n n ℝ)
    (W : Matrix n p ℝ) (η : m → ℝ) (ζ : p → ℝ) :
    contTraceBoundLMIMatrix A B C Z W η ζ =
      fromBlocks (symPart (Z * A - W * C)) (fromCols (Z * B) W) (fromCols (Z * B) W)ᵀ
        (fromBlocks (-diagonal η) 0 0 (-diagonal ζ)) := by rfl

/-- Linearity of `contTraceBoundLMIMatrix` in $(Z, W, \eta, \zeta)$. -/
theorem contTraceBoundLMIMatrix_linear_comb [DecidableEq m] [DecidableEq p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (Z₁ Z₂ : Matrix n n ℝ) (W₁ W₂ : Matrix n p ℝ) (η₁ η₂ : m → ℝ) (ζ₁ ζ₂ : p → ℝ) (a b : ℝ) :
    contTraceBoundLMIMatrix A B C (a • Z₁ + b • Z₂) (a • W₁ + b • W₂)
      (a • η₁ + b • η₂) (a • ζ₁ + b • ζ₂) =
      a • contTraceBoundLMIMatrix A B C Z₁ W₁ η₁ ζ₁ +
        b • contTraceBoundLMIMatrix A B C Z₂ W₂ η₂ ζ₂ := by
  have hsym : symPart ((a • Z₁ + b • Z₂) * A - (a • W₁ + b • W₂) * C) =
      a • symPart (Z₁ * A - W₁ * C) + b • symPart (Z₂ * A - W₂ * C) := by
    have hZAW : (a • Z₁ + b • Z₂) * A - (a • W₁ + b • W₂) * C =
        a • (Z₁ * A - W₁ * C) + b • (Z₂ * A - W₂ * C) := by
      simp only [Matrix.add_mul, Matrix.smul_mul, smul_sub]; abel
    rw [hZAW, symPart_add, symPart_smul, symPart_smul]
  have hL : fromCols ((a • Z₁ + b • Z₂) * B) (a • W₁ + b • W₂) =
      a • fromCols (Z₁ * B) W₁ + b • fromCols (Z₂ * B) W₂ := by
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, fromCols_linear_comb]
  have hD := fromBlocks_linear_comb (-diagonal η₁) (-diagonal η₂)
    (0 : Matrix m p ℝ) 0 (0 : Matrix p m ℝ) 0 (-diagonal ζ₁) (-diagonal ζ₂) a b
  simp only [← neg_diagonal_linear_comb, smul_zero, add_zero] at hD
  rw [contTraceBoundLMIMatrix_def, contTraceBoundLMIMatrix_def, contTraceBoundLMIMatrix_def,
    hsym, hL, transpose_add, transpose_smul, transpose_smul, hD]
  exact fromBlocks_linear_comb _ _ _ _ _ _ _ _ a b

/-- Positive semidefiniteness of `-contTraceBoundLMIMatrix` forces $\eta, \zeta \ge 0$. -/
theorem nonneg_precision_of_neg_posSemidef_contTraceBoundLMIMatrix
    [Finite m] [DecidableEq m] [DecidableEq p]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ} {Z : Matrix n n ℝ}
    {W : Matrix n p ℝ} {η : m → ℝ} {ζ : p → ℝ}
    (hLMI : (-contTraceBoundLMIMatrix A B C Z W η ζ).PosSemidef) :
    (∀ i, 0 ≤ η i) ∧ (∀ j, 0 ≤ ζ j) := by
  classical
  have := Fintype.ofFinite m
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · simpa [contTraceBoundLMIMatrix_def] using
      hLMI.dotProduct_mulVec_nonneg (Pi.single (Sum.inr (Sum.inl i)) (1 : ℝ))
  · simpa [contTraceBoundLMIMatrix_def] using
      hLMI.dotProduct_mulVec_nonneg (Pi.single (Sum.inr (Sum.inr j)) (1 : ℝ))

/-- **Convexity of the Corollary 2 feasible set** in $(W, \eta, \zeta, Z, X)$. -/
theorem convex_corollary2FeasibleSet [DecidableEq n] [DecidableEq m] [DecidableEq p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (θ : ℝ) :
    Convex ℝ {x : Matrix n p ℝ × (m → ℝ) × (p → ℝ) × Matrix n n ℝ × Matrix n n ℝ |
      (-contTraceBoundLMIMatrix A B C x.2.2.2.1 x.1 x.2.1 x.2.2.1).PosSemidef ∧
        (invBoundLMIMatrix x.2.2.2.2 x.2.2.2.1).PosSemidef ∧ x.2.2.2.2.trace ≤ θ} := by
  intro x ⟨hx1, hx2, hx3⟩ y ⟨hy1, hy2, hy3⟩ a b ha hb hab
  simp only [mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd]
  refine ⟨?_, ?_, ?_⟩
  · rw [contTraceBoundLMIMatrix_linear_comb, neg_add, ← smul_neg, ← smul_neg]
    exact (hx1.smul ha).add (hy1.smul hb)
  · rw [invBoundLMIMatrix_affine_comb _ _ _ _ hab]
    exact (hx2.smul ha).add (hy2.smul hb)
  · rw [trace_add, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul]
    have habθ : a * θ + b * θ = θ := by rw [← add_mul, hab, one_mul]
    linarith [mul_le_mul_of_nonneg_left hx3 ha, mul_le_mul_of_nonneg_left hy3 hb, habθ]

/-- **Corollary 2 convex optimization problem**: for $\gamma \ge 0$ and $\lambda \ge 1$,
`robustnessCost γ lam` is convex on the Corollary 2 LMI feasible set. -/
theorem convexOn_corollary2FeasibleSet_robustnessCost [Fintype m]
    [DecidableEq n] [DecidableEq m] [DecidableEq p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (θ : ℝ)
    {γ lam : ℝ} (hγ : 0 ≤ γ) (hlam : 1 ≤ lam) :
    ConvexOn ℝ {x : Matrix n p ℝ × (m → ℝ) × (p → ℝ) × Matrix n n ℝ × Matrix n n ℝ |
        (-contTraceBoundLMIMatrix A B C x.2.2.2.1 x.1 x.2.1 x.2.2.1).PosSemidef ∧
          (invBoundLMIMatrix x.2.2.2.2 x.2.2.2.1).PosSemidef ∧ x.2.2.2.2.trace ≤ θ}
      (fun x ↦ robustnessCost γ lam x.2.1 x.2.2.1) := by
  refine ⟨convex_corollary2FeasibleSet A B C θ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simpa only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd] using
    (convexOn_univ_robustnessCost hγ hlam).2
      (mem_univ (x.2.1, x.2.2.1)) (mem_univ (y.2.1, y.2.2.1)) ha hb hab

/-- **Corollary 2 weighted convex optimization problem**: for $\gamma \ge 0$, $\lambda \ge 1$, and
weights $W_q, W_r$, `weightedRobustnessCost γ lam Wq Wr` is convex on the Corollary 2 set. -/
theorem convexOn_corollary2FeasibleSet_weightedRobustnessCost [Fintype m]
    [DecidableEq n] [DecidableEq m] [DecidableEq p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (θ : ℝ)
    {γ lam : ℝ} (hγ : 0 ≤ γ) (hlam : 1 ≤ lam) (Wq : Matrix m m ℝ) (Wr : Matrix p p ℝ) :
    ConvexOn ℝ {x : Matrix n p ℝ × (m → ℝ) × (p → ℝ) × Matrix n n ℝ × Matrix n n ℝ |
        (-contTraceBoundLMIMatrix A B C x.2.2.2.1 x.1 x.2.1 x.2.2.1).PosSemidef ∧
          (invBoundLMIMatrix x.2.2.2.2 x.2.2.2.1).PosSemidef ∧ x.2.2.2.2.trace ≤ θ}
      (fun x ↦ weightedRobustnessCost γ lam Wq Wr x.2.1 x.2.2.1) := by
  refine ⟨convex_corollary2FeasibleSet A B C θ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simpa only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd] using
    (convexOn_univ_weightedRobustnessCost hγ hlam Wq Wr).2
      (mem_univ (x.2.1, x.2.2.1)) (mem_univ (y.2.1, y.2.2.1)) ha hb hab

variable [Fintype m]

/-- Congruence-transformed continuous-time Lyapunov expression under $Z = \Sigma_\infty^{-1}$ and
$W = Z K$: $\mathrm{sym}(Z A - W C) + Z B Q B^\top Z^\top + W R W^\top$. -/
def contCongruentLHS (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (Q : Matrix m m ℝ) (R : Matrix p p ℝ) (Z : Matrix n n ℝ) (W : Matrix n p ℝ) : Matrix n n ℝ :=
  symPart (Z * A - W * C) + Z * B * Q * Bᵀ * Zᵀ + W * R * Wᵀ

/-- Definitional unfolding of `contCongruentLHS`. -/
theorem contCongruentLHS_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (Q : Matrix m m ℝ) (R : Matrix p p ℝ) (Z : Matrix n n ℝ) (W : Matrix n p ℝ) :
    contCongruentLHS A B C Q R Z W =
      symPart (Z * A - W * C) + Z * B * Q * Bᵀ * Zᵀ + W * R * Wᵀ := by rfl

/-- **Schur complement theorem for Corollary 2**: for $\eta > 0$ and $\zeta > 0$,
`(-contTraceBoundLMIMatrix A B C Z W η ζ).PosSemidef` iff `(-contCongruentLHS ...).PosSemidef`. -/
theorem neg_posSemidef_contTraceBoundLMIMatrix_iff [DecidableEq m] [DecidableEq p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (Z : Matrix n n ℝ)
    (W : Matrix n p ℝ) {η : m → ℝ} {ζ : p → ℝ}
    (hη : ∀ i, 0 < η i) (hζ : ∀ j, 0 < ζ j) :
    (-contTraceBoundLMIMatrix A B C Z W η ζ).PosSemidef ↔
      (-contCongruentLHS A B C (covFromPrecision η) (covFromPrecision ζ) Z W).PosSemidef := by
  rw [contTraceBoundLMIMatrix_def,
    neg_posSemidef_fromBlocks_two_diag_iff (symPart (Z * A - W * C)) (Z * B) W
      (PosDef.diagonal hη) (PosDef.diagonal hζ),
    inv_diagonal_eq_covFromPrecision hη, inv_diagonal_eq_covFromPrecision hζ]
  simp only [contCongruentLHS_def, transpose_mul, Matrix.mul_assoc]

/-- **Boundary-inclusive Schur complement theorem for Corollary 2** on the full nonnegative orthant
$\eta \in \mathbb{R}_+^m$, $\zeta \in \mathbb{R}_+^p$. -/
theorem neg_posSemidef_contTraceBoundLMIMatrix_iff_nonneg [DecidableEq m] [DecidableEq p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (Z : Matrix n n ℝ)
    (W : Matrix n p ℝ) (η : m → ℝ) (ζ : p → ℝ) :
    (-contTraceBoundLMIMatrix A B C Z W η ζ).PosSemidef ↔
      (∀ i, 0 ≤ η i) ∧ (∀ j, 0 ≤ ζ j) ∧
        (∀ i, η i = 0 → ∀ r, (Z * B) r i = 0) ∧ (∀ j, ζ j = 0 → ∀ r, W r j = 0) ∧
        (-contCongruentLHS A B C (covFromPrecision η) (covFromPrecision ζ) Z W).PosSemidef := by
  rw [contTraceBoundLMIMatrix_def, neg_posSemidef_fromBlocks_two_diag_nonneg_iff]
  simp only [contCongruentLHS_def, transpose_mul, Matrix.mul_assoc]

variable [DecidableEq n]

/-- Congruence identity relating `contCongruentLHS` and `contSteadyStateLHS` for $Z \succ 0$. -/
theorem contCongruentLHS_eq_mul_contSteadyStateLHS (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (C : Matrix p n ℝ) (Q : Matrix m m ℝ) (R : Matrix p p ℝ) {Z : Matrix n n ℝ}
    (W : Matrix n p ℝ) (hZ : Z.PosDef) :
    contCongruentLHS A B C Q R Z W =
      Z * contSteadyStateLHS A B C Q R (Z⁻¹ * W) Z⁻¹ * Zᵀ := by
  have hZdet : IsUnit Z.det := isUnit_iff_isUnit_det Z |>.mp hZ.isUnit
  have hZsymm : Zᵀ = Z := isHermitian_iff_isSymm.mp hZ.isHermitian
  have hZW : Z * (Z⁻¹ * W) = W := mul_nonsing_inv_cancel_left Z W hZdet
  have hZAW : Z * ((A - Z⁻¹ * W * C) * Z⁻¹) * Zᵀ = Z * A - W * C := by
    rw [Matrix.mul_assoc, hZsymm, Matrix.mul_assoc (A - Z⁻¹ * W * C) Z⁻¹ Z,
      nonsing_inv_mul Z hZdet, Matrix.mul_one, Matrix.mul_sub, ← Matrix.mul_assoc Z _ C, hZW]
  have hZAW_T : Z * ((A - Z⁻¹ * W * C) * Z⁻¹)ᵀ * Zᵀ = (Z * A - W * C)ᵀ := by
    rw [← hZAW]; simp only [transpose_mul, hZsymm, Matrix.mul_assoc]
  have hWRW : Z * (Z⁻¹ * W * R * (Z⁻¹ * W)ᵀ) * Zᵀ = W * R * Wᵀ := by
    rw [← Matrix.mul_assoc Z, ← Matrix.mul_assoc Z, hZW, Matrix.mul_assoc, ← transpose_mul, hZW]
  simp only [contSteadyStateLHS_def, symPart_def, Matrix.mul_add, Matrix.add_mul]
  rw [hZAW, hZAW_T, hWRW]
  simp only [contCongruentLHS_def, symPart_def, Matrix.mul_assoc]

/-- Congruence equivalence between `contCongruentLHS ⪯ 0` and `contSteadyStateLHS ⪯ 0` for
$Z \succ 0$. -/
theorem neg_posSemidef_contCongruentLHS_iff (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (C : Matrix p n ℝ) (Q : Matrix m m ℝ) (R : Matrix p p ℝ) {Z : Matrix n n ℝ}
    (W : Matrix n p ℝ) (hZ : Z.PosDef) :
    (-contCongruentLHS A B C Q R Z W).PosSemidef ↔
      (-contSteadyStateLHS A B C Q R (Z⁻¹ * W) Z⁻¹).PosSemidef := by
  rw [contCongruentLHS_eq_mul_contSteadyStateLHS A B C Q R W hZ, ← Matrix.neg_mul,
    ← Matrix.mul_neg]
  simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
    hZ.isUnit.posSemidef_star_right_conjugate_iff

/-- Direct equivalence between `contTraceBoundLMIMatrix` and recovered `contSteadyStateLHS`. -/
theorem neg_posSemidef_contTraceBoundLMIMatrix_iff_contSteadyStateLHS
    [DecidableEq m] [DecidableEq p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) {Z : Matrix n n ℝ}
    (W : Matrix n p ℝ) {η : m → ℝ} {ζ : p → ℝ}
    (hZ : Z.PosDef) (hη : ∀ i, 0 < η i) (hζ : ∀ j, 0 < ζ j) :
    (-contTraceBoundLMIMatrix A B C Z W η ζ).PosSemidef ↔
      (-contSteadyStateLHS A B C (covFromPrecision η) (covFromPrecision ζ)
        (Z⁻¹ * W) Z⁻¹).PosSemidef :=
  (neg_posSemidef_contTraceBoundLMIMatrix_iff A B C Z W hη hζ).trans
    (neg_posSemidef_contCongruentLHS_iff A B C _ _ W hZ)

/-- **Corollary 2 full equivalence**: for $Z \succ 0$, $\eta > 0$, and $\zeta > 0$, existence of
$X$ satisfying the trace-budget LMIs holds iff the recovered $(\Sigma_\infty, K) = (Z^{-1}, Z^{-1}
W)$ satisfy `contSteadyStateLHS ⪯ 0` and $\mathrm{tr}(\Sigma_\infty) \le \theta$. -/
theorem corollary2_feasible_iff [DecidableEq m] [DecidableEq p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) {Z : Matrix n n ℝ}
    (W : Matrix n p ℝ) {η : m → ℝ} {ζ : p → ℝ} (θ : ℝ)
    (hZ : Z.PosDef) (hη : ∀ i, 0 < η i) (hζ : ∀ j, 0 < ζ j) :
    (∃ X : Matrix n n ℝ,
      (-contTraceBoundLMIMatrix A B C Z W η ζ).PosSemidef ∧
        (invBoundLMIMatrix X Z).PosSemidef ∧ X.trace ≤ θ) ↔
      (-contSteadyStateLHS A B C (covFromPrecision η) (covFromPrecision ζ)
        (Z⁻¹ * W) Z⁻¹).PosSemidef ∧ Z⁻¹.trace ≤ θ := by
  rw [exists_and_left,
    neg_posSemidef_contTraceBoundLMIMatrix_iff_contSteadyStateLHS A B C W hZ hη hζ,
    trace_inv_le_iff_exists_invBoundLMI hZ θ]

/-- **Unconditional Corollary 2 feasibility equivalence** (without a priori $Z \succ 0$). -/
theorem corollary2_feasible_iff_unconditional [DecidableEq m] [DecidableEq p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (Z : Matrix n n ℝ)
    (W : Matrix n p ℝ) {η : m → ℝ} {ζ : p → ℝ} (θ : ℝ)
    (hη : ∀ i, 0 < η i) (hζ : ∀ j, 0 < ζ j) :
    (∃ X : Matrix n n ℝ,
      (-contTraceBoundLMIMatrix A B C Z W η ζ).PosSemidef ∧
        (invBoundLMIMatrix X Z).PosSemidef ∧ X.trace ≤ θ) ↔
      Z.PosDef ∧
        (-contSteadyStateLHS A B C (covFromPrecision η) (covFromPrecision ζ)
          (Z⁻¹ * W) Z⁻¹).PosSemidef ∧ Z⁻¹.trace ≤ θ := by
  refine ⟨fun ⟨X, hLMI, hInv, htr⟩ ↦ ?_, fun ⟨hZ, hlhs, htr⟩ ↦
    (corollary2_feasible_iff A B C W θ hZ hη hζ).mpr ⟨hlhs, htr⟩⟩
  have hZ : Z.PosDef := (posDef_of_posSemidef_invBoundLMIMatrix hInv).2
  exact ⟨hZ, (corollary2_feasible_iff A B C W θ hZ hη hζ).mp ⟨X, hLMI, hInv, htr⟩⟩

/-- **Corollary 2 existential recovery bijection**: for $\eta > 0$ and $\zeta > 0$, existence of
feasible $(W, Z, X)$ is equivalent to existence of $(K, \Sigma_\infty)$ with $\Sigma_\infty \succ
0$, `contSteadyStateLHS ⪯ 0`, and $\mathrm{tr}(\Sigma_\infty) \le \theta$. -/
theorem corollary2_recovery_iff [DecidableEq m] [DecidableEq p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    {η : m → ℝ} {ζ : p → ℝ} (θ : ℝ)
    (hη : ∀ i, 0 < η i) (hζ : ∀ j, 0 < ζ j) :
    (∃ (W : Matrix n p ℝ) (Z X : Matrix n n ℝ),
      (-contTraceBoundLMIMatrix A B C Z W η ζ).PosSemidef ∧
        (invBoundLMIMatrix X Z).PosSemidef ∧ X.trace ≤ θ) ↔
      (∃ (K : Matrix n p ℝ) (Pss : Matrix n n ℝ),
        Pss.PosDef ∧
          (-contSteadyStateLHS A B C (covFromPrecision η) (covFromPrecision ζ)
            K Pss).PosSemidef ∧ Pss.trace ≤ θ) := by
  constructor
  · rintro ⟨W, Z, X, hLMI, hInv, htr⟩
    obtain ⟨hZ, hlhs, htr'⟩ :=
      (corollary2_feasible_iff_unconditional A B C Z W θ hη hζ).mp ⟨X, hLMI, hInv, htr⟩
    exact ⟨Z⁻¹ * W, Z⁻¹, hZ.inv, hlhs, htr'⟩
  · rintro ⟨K, Pss, hPss, hlhs, htr⟩
    have hPdet : IsUnit Pss.det := (isUnit_iff_isUnit_det Pss).mp hPss.isUnit
    have hZinv : (Pss⁻¹)⁻¹ = Pss := nonsing_inv_nonsing_inv Pss hPdet
    have hKrec : (Pss⁻¹)⁻¹ * (Pss⁻¹ * K) = K := by
      rw [hZinv, mul_nonsing_inv_cancel_left Pss K hPdet]
    obtain ⟨X, hLMI, hInv, htr'⟩ :=
      (corollary2_feasible_iff_unconditional A B C Pss⁻¹ (Pss⁻¹ * K) θ hη hζ).mpr
        ⟨hPss.inv, by rwa [hKrec, hZinv], by rwa [hZinv]⟩
    exact ⟨Pss⁻¹ * K, Pss⁻¹, X, hLMI, hInv, htr'⟩

end Corollary2ContinuousTraceBound

/-! ### 5. Continuous-time sparse sensing and permissible sensor degradation -/

section ContinuousSparseSensingAndDegradation

variable {n m p : Type*} [DecidableEq m] [DecidableEq p]

private lemma neg_posSemidef_fromBlocks_two_diag_mono {A : Matrix n n ℝ} {L₁ : Matrix n m ℝ}
    {L₂ : Matrix n p ℝ} {η η_inst : m → ℝ} {ζ ζ_inst : p → ℝ}
    (hLMI : (-(fromBlocks A (fromCols L₁ L₂) (fromCols L₁ L₂)ᵀ
      (fromBlocks (-diagonal η) 0 0 (-diagonal ζ)))).PosSemidef)
    (hη : ∀ i, η i ≤ η_inst i) (hζ : ∀ j, ζ j ≤ ζ_inst j) :
    (-(fromBlocks A (fromCols L₁ L₂) (fromCols L₁ L₂)ᵀ
      (fromBlocks (-diagonal η_inst) 0 0 (-diagonal ζ_inst)))).PosSemidef := by
  classical
  let Δ : Matrix (n ⊕ (m ⊕ p)) (n ⊕ (m ⊕ p)) ℝ :=
    diagonal (Sum.elim (fun _ ↦ 0) (Sum.elim (fun i ↦ η_inst i - η i) (fun j ↦ ζ_inst j - ζ j)))
  have hΔ : Δ.PosSemidef := by
    rw [posSemidef_diagonal_iff]
    rintro (i₁ | i₂ | i₃)
    exacts [le_rfl, sub_nonneg.mpr (hη i₂), sub_nonneg.mpr (hζ i₃)]
  have hsplit : -(fromBlocks A (fromCols L₁ L₂) (fromCols L₁ L₂)ᵀ
        (fromBlocks (-diagonal η_inst) 0 0 (-diagonal ζ_inst))) =
      -(fromBlocks A (fromCols L₁ L₂) (fromCols L₁ L₂)ᵀ
        (fromBlocks (-diagonal η) 0 0 (-diagonal ζ))) + Δ := by
    ext (i₁ | i₂ | i₃) (j₁ | j₂ | j₃) <;> simp [Δ, diagonal_apply]
    · by_cases h : i₂ = j₂ <;> simp [h]
    · by_cases h : i₃ = j₃ <;> simp [h]
  rw [hsplit]
  exact hLMI.add hΔ

variable [Fintype n] [Fintype p]

/-- **Continuous-Time Sparse Sensing (Theorem 2)**: if $(K, \eta, \zeta)$ satisfies the Theorem 2
LMI and sensor $j$ has $\zeta_j = 0$, then column $j$ of $K$ is identically zero. -/
theorem col_gain_eq_zero_of_contFixedCovLMI_of_precision_eq_zero [Finite m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ} {Pss : Matrix n n ℝ}
    {K : Matrix n p ℝ} {η : m → ℝ} {ζ : p → ℝ}
    (hLMI : (-contFixedCovLMIMatrix A B C Pss K η ζ).PosSemidef) {j : p} (hζ : ζ j = 0)
    (i : n) :
    K i j = 0 := by
  have hdiag : (-contFixedCovLMIMatrix A B C Pss K η ζ)
      (Sum.inr (Sum.inr j)) (Sum.inr (Sum.inr j)) = 0 := by
    simp [contFixedCovLMIMatrix_def, contFixedCovInvLMIMatrix_def, hζ]
  simpa [contFixedCovLMIMatrix_def, contFixedCovInvLMIMatrix_def] using
    entry_eq_zero_of_posSemidef_of_diag_eq_zero hLMI (Sum.inl i) (Sum.inr (Sum.inr j)) hdiag

/-- **Continuous-Time Sparse Sensing (Corollary 2)**: if $(W, \eta, \zeta, Z)$ satisfies the
Corollary 2 LMI and sensor $j$ has $\zeta_j = 0$, then column $j$ of $W$ and $Z^{-1} W$ vanish. -/
theorem col_recoveredGain_eq_zero_of_contTraceBoundLMI_of_precision_eq_zero
    [Finite m] [DecidableEq n]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ} {Z : Matrix n n ℝ}
    {W : Matrix n p ℝ} {η : m → ℝ} {ζ : p → ℝ}
    (hLMI : (-contTraceBoundLMIMatrix A B C Z W η ζ).PosSemidef) {j : p} (hζ : ζ j = 0) :
    (∀ i : n, W i j = 0) ∧ (∀ i : n, (Z⁻¹ * W) i j = 0) := by
  have hW (i : n) : W i j = 0 := by
    have hdiag : (-contTraceBoundLMIMatrix A B C Z W η ζ)
        (Sum.inr (Sum.inr j)) (Sum.inr (Sum.inr j)) = 0 := by
      simp [contTraceBoundLMIMatrix_def, hζ]
    simpa [contTraceBoundLMIMatrix_def] using
      entry_eq_zero_of_posSemidef_of_diag_eq_zero hLMI (Sum.inl i) (Sum.inr (Sum.inr j)) hdiag
  exact ⟨hW, fun i ↦ by simp [Matrix.mul_apply, hW]⟩

/-- **Continuous-Time Precision Degradation Monotonicity (Theorem 2)**: feasibility is preserved
under componentwise precision upgrades $\eta_{\mathrm{inst}} \ge \eta$, $\zeta_{\mathrm{inst}}
\ge \zeta$. -/
theorem neg_posSemidef_contFixedCovLMIMatrix_mono
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ} {Pss : Matrix n n ℝ}
    {K : Matrix n p ℝ} {η η_inst : m → ℝ} {ζ ζ_inst : p → ℝ}
    (hLMI : (-contFixedCovLMIMatrix A B C Pss K η ζ).PosSemidef)
    (hη : ∀ i, η i ≤ η_inst i) (hζ : ∀ j, ζ j ≤ ζ_inst j) :
    (-contFixedCovLMIMatrix A B C Pss K η_inst ζ_inst).PosSemidef := by
  rw [contFixedCovLMIMatrix_def, contFixedCovInvLMIMatrix_def] at hLMI ⊢
  exact neg_posSemidef_fromBlocks_two_diag_mono hLMI hη hζ

/-- **Continuous-Time Precision Degradation Monotonicity (Corollary 2)**: feasibility is preserved
under componentwise precision upgrades $\eta_{\mathrm{inst}} \ge \eta$, $\zeta_{\mathrm{inst}}
\ge \zeta$. -/
theorem neg_posSemidef_contTraceBoundLMIMatrix_mono
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ} {Z : Matrix n n ℝ}
    {W : Matrix n p ℝ} {η η_inst : m → ℝ} {ζ ζ_inst : p → ℝ}
    (hLMI : (-contTraceBoundLMIMatrix A B C Z W η ζ).PosSemidef)
    (hη : ∀ i, η i ≤ η_inst i) (hζ : ∀ j, ζ j ≤ ζ_inst j) :
    (-contTraceBoundLMIMatrix A B C Z W η_inst ζ_inst).PosSemidef := by
  rw [contTraceBoundLMIMatrix_def] at hLMI ⊢
  exact neg_posSemidef_fromBlocks_two_diag_mono hLMI hη hζ

end ContinuousSparseSensingAndDegradation

end Papers.arxiv_2403_02996
