/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Sokolov, Abdurakhmon Sadiev, Yury
   Demidovich, Fawaz S Al-Qahtani, Peter Richtárik, "Bernoulli-LoRA: A Theoretical Framework for
   Randomized Low-Rank Adaptation", arXiv:2508.03820 (v1), https://arxiv.org/abs/2508.03820.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.PolyakStepsize
public import Papers.arxiv_2508_03820.SmoothDescent

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Jensen

/-!
# Non-Smooth Convex Convergence of Bernoulli-LoRA-GD

Formalization of the non-smooth convex analysis of `Bernoulli-LoRA-GD` from Appendix C.1.3 of
`arXiv:2508.03820v1` ("Bernoulli-LoRA: A Theoretical Framework for Randomized Low-Rank
Adaptation"):

- Uniform subgradient norm bound `‖g‖ ≤ L₀` for globally `L₀`-Lipschitz objectives
  (`norm_le_of_mem_subdifferential_of_lipschitz`), supporting-hyperplane inequality
  (`sub_le_inner_of_mem_subdifferential`), Lipschitz measurability and `L²` integrability, and
  Polyak stepsize norm/progress bounds (`norm_polyakStepsize_mul_norm_le`,
  `polyakStepsize_quad_progress_le`).
- Subproblem reformulation (`nonsmoothLeftSketchObj`, `nonsmoothLeftSketchSol`,
  `nonsmoothRightSketchObj`, `nonsmoothRightSketchSol`, `nonsmooth_left_right_sketch`): any
  minimizer of the left or right sketch subproblem produces the projected subgradient step
  `bernoulliLoraStep`.
- Expected isotropic projection scaling (`ExpectedProjectionIsScaling`: `𝔼[H_B] = 𝔼[H_A] = α I`),
  pointwise squared-distance expansion (`integral_norm_bernoulliLoraStep_sub_sq`), and filtered
  one-step inequality (`integral_norm_bernoulliLoraStep_sub_sq_filtered`) supporting both constant
  and adaptive Polyak stepsizes while inductively preserving `MatMemLpTwo`.
- Convergence theorems (`nonsmooth_convergence_const`, `nonsmooth_convergence_const_opt`,
  `nonsmooth_convergence_polyak`) establishing the `O(1 / √(α T))` rate on the averaged iterate
  `avgIterate`.

## Source correspondence

Corresponds to Appendix C.1.3 of `arXiv_p-lora.tex`
(`arXiv:2508.03820v1`): `\label{alg:Bernoulli-LoRA_nonsmooth}`,
`\label{as:existence_of_minimizer}`, `\label{as:convexity}`, `\label{as:lipschitzness}`,
`\label{eq:bounded_subgrad}`, `\label{le:nonsmooth_left_right_sketch}`,
`\label{as:expected_projection_is_scaling}`, and `\label{thm:nonsmooth_convergence}`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal InnerProductSpace Matrix MatrixOrder NNReal

namespace Papers.arxiv_2508_03820

section SubdifferentialBounds

/-- If `f : E → ℝ` is globally `L₀`-Lipschitz with `0 ≤ L₀`, then every subgradient
`g ∈ ∂f(W)` (`\label{eq:bounded_subgrad}`) satisfies `‖g‖ ≤ L₀`. -/
theorem norm_le_of_mem_subdifferential_of_lipschitz {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {L₀ : ℝ} (hL₀ : 0 ≤ L₀) {f : E → ℝ} {W g : E}
    (hlip : ∀ U V : E, |f U - f V| ≤ L₀ * ‖U - V‖)
    (hg : g ∈ TauCeti.subdifferential (innerₗ E) (fun y ↦ (f y : EReal)) W) :
    ‖g‖ ≤ L₀ := by
  have hsub := (TauCeti.mem_subdifferential_coe_iff (innerₗ E) f).mp hg (W + g)
  rw [add_sub_cancel_left, innerₗ_apply_apply, real_inner_self_eq_norm_sq] at hsub
  have habs := hlip (W + g) W
  rw [add_sub_cancel_left] at habs
  have hsq : ‖g‖ ^ 2 ≤ L₀ * ‖g‖ :=
    (by linarith [le_abs_self (f (W + g) - f W)] : ‖g‖ ^ 2 ≤ |f (W + g) - f W|).trans habs
  rcases eq_or_ne ‖g‖ 0 with h0 | hne
  · rwa [h0]
  · have hpos : 0 < ‖g‖ := lt_of_le_of_ne (norm_nonneg g) (Ne.symm hne)
    rw [sq] at hsq
    exact le_of_mul_le_mul_right hsq hpos

/-- Supporting hyperplane inequality (`\eqref{eq:non-smooth-bound}`) for any subgradient
`g ∈ ∂f(W)`: `f W - f WStar ≤ ⟪g, W - WStar⟫_ℝ`. -/
theorem sub_le_inner_of_mem_subdifferential {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → ℝ} {W WStar g : E}
    (hg : g ∈ TauCeti.subdifferential (innerₗ E) (fun y ↦ (f y : EReal)) W) :
    f W - f WStar ≤ ⟪g, W - WStar⟫_ℝ := by
  have hsub := (TauCeti.mem_subdifferential_coe_iff (innerₗ E) f).mp hg WStar
  rw [innerₗ_apply_apply, show WStar - W = -(W - WStar) by abel,
    inner_neg_left, real_inner_comm] at hsub
  linarith

section MatrixLipschitz

open scoped Matrix.Norms.Frobenius

private lemma inner_smul_left_mat {m n : ℕ} (a : ℝ) (U V : Matrix (Fin m) (Fin n) ℝ) :
    ⟪a • U, V⟫_ℝ = a * ⟪U, V⟫_ℝ := by
  rw [← inner_matToEucl, map_smul, real_inner_smul_left, inner_matToEucl]

private lemma inner_smul_right_mat {m n : ℕ} (a : ℝ) (U V : Matrix (Fin m) (Fin n) ℝ) :
    ⟪U, a • V⟫_ℝ = a * ⟪U, V⟫_ℝ := by
  rw [← inner_matToEucl, map_smul, real_inner_smul_right, inner_matToEucl]

/-- Frobenius inner-product bilinear pairing on `Matrix (Fin m) (Fin n) ℝ` built over the
canonical `Matrix.module` instance so `TauCeti.subdifferential (frobeniusPairing m n)` avoids
scalar-module diamond conflicts against `Matrix.frobeniusInnerProductSpace.toModule`. -/
def frobeniusPairing (m n : ℕ) :
    Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] ℝ where
  toFun U :=
    { toFun := fun V ↦ ⟪U, V⟫_ℝ
      map_add' := fun V₁ V₂ ↦ inner_add_right U V₁ V₂
      map_smul' := fun c V ↦ by
        simp only [RingHom.id_apply, smul_eq_mul, inner_smul_right_mat] }
  map_add' U₁ U₂ := by ext V; exact inner_add_left U₁ U₂ V
  map_smul' c U := by
    ext V
    simp only [RingHom.id_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.coe_mk,
      AddHom.coe_mk, inner_smul_left_mat]

@[simp]
theorem frobeniusPairing_apply_apply {m n : ℕ} (U V : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusPairing m n U V = ⟪U, V⟫_ℝ :=
  rfl

/-- Supporting hyperplane inequality for `TauCeti.subdifferential (frobeniusPairing m n)`. -/
theorem sub_le_inner_of_mem_subdifferential_frobenius {m n : ℕ}
    {f : Matrix (Fin m) (Fin n) ℝ → ℝ} {W WStar g : Matrix (Fin m) (Fin n) ℝ}
    (hg : g ∈ TauCeti.subdifferential (frobeniusPairing m n) (fun y ↦ (f y : EReal)) W) :
    f W - f WStar ≤ ⟪g, W - WStar⟫_ℝ := by
  have hsub := (TauCeti.mem_subdifferential_coe_iff (frobeniusPairing m n) f).mp hg WStar
  rw [frobeniusPairing_apply_apply, show WStar - W = -(W - WStar) by abel,
    inner_neg_left, real_inner_comm] at hsub
  linarith

/-- Uniform subgradient norm bound `‖g‖ ≤ L₀` (`\label{eq:bounded_subgrad}`) on matrices. -/
theorem norm_le_of_mem_subdifferential_frobenius_of_lipschitz {m n : ℕ} {L₀ : ℝ} (hL₀ : 0 ≤ L₀)
    {f : Matrix (Fin m) (Fin n) ℝ → ℝ} {W g : Matrix (Fin m) (Fin n) ℝ}
    (hlip : ∀ U V : Matrix (Fin m) (Fin n) ℝ, |f U - f V| ≤ L₀ * ‖U - V‖)
    (hg : g ∈ TauCeti.subdifferential (frobeniusPairing m n) (fun y ↦ (f y : EReal)) W) :
    ‖g‖ ≤ L₀ := by
  have hsub := (TauCeti.mem_subdifferential_coe_iff (frobeniusPairing m n) f).mp hg (W + g)
  rw [add_sub_cancel_left, frobeniusPairing_apply_apply, real_inner_self_eq_norm_sq] at hsub
  have habs := hlip (W + g) W
  rw [add_sub_cancel_left] at habs
  have hsq : ‖g‖ ^ 2 ≤ L₀ * ‖g‖ :=
    (by linarith [le_abs_self (f (W + g) - f W)] : ‖g‖ ^ 2 ≤ |f (W + g) - f W|).trans habs
  rcases eq_or_ne ‖g‖ 0 with h0 | hne
  · rwa [h0]
  · have hpos : 0 < ‖g‖ := lt_of_le_of_ne (norm_nonneg g) (Ne.symm hne)
    rw [sq] at hsq
    exact le_of_mul_le_mul_right hsq hpos

/-- Any globally `L₀`-Lipschitz matrix function is continuous under Euclidean vectorization and
hence Borel measurable. -/
theorem measurable_of_lipschitz {m n : ℕ} {L₀ : ℝ}
    {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    (hlip : ∀ U V : Matrix (Fin m) (Fin n) ℝ, |f U - f V| ≤ L₀ * ‖U - V‖) :
    Measurable f := by
  let fE : EuclideanSpace ℝ (Fin m × Fin n) → ℝ := f ∘ (matToEucl m n).symm
  have hcont : Continuous fE := by
    refine Metric.continuous_iff.mpr fun x ε hε ↦ ?_
    have hK : 0 < |L₀| + 1 := by positivity
    refine ⟨ε / (|L₀| + 1), div_pos hε hK, fun y hy ↦ ?_⟩
    rw [Real.dist_eq]
    have hxy : ‖(matToEucl m n).symm y - (matToEucl m n).symm x‖ = dist y x := by
      rw [dist_eq_norm, ← norm_matToEucl, map_sub, (matToEucl m n).apply_symm_apply,
        (matToEucl m n).apply_symm_apply]
    have hbd := hlip ((matToEucl m n).symm y) ((matToEucl m n).symm x)
    rw [hxy] at hbd
    calc
      |fE y - fE x| ≤ L₀ * dist y x := hbd
      _ ≤ |L₀| * dist y x := mul_le_mul_of_nonneg_right (le_abs_self L₀) dist_nonneg
      _ ≤ (|L₀| + 1) * dist y x := by gcongr; linarith
      _ < (|L₀| + 1) * (ε / (|L₀| + 1)) := mul_lt_mul_of_pos_left hy hK
      _ = ε := mul_div_cancel₀ _ hK.ne'
  have hcomp : f = fE ∘ matToEucl m n := by funext W; simp [fE]
  rw [hcomp]
  exact hcont.measurable.comp (measurable_matToEucl m n)

/-- If `f` is globally `L₀`-Lipschitz (`0 ≤ L₀`) and `W` is entrywise `L²`, then `f (W ·) - f WStar`
belongs to `L²`. -/
theorem memLp_two_sub_of_lipschitz {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {m n : ℕ} {L₀ : ℝ} (hL₀ : 0 ≤ L₀)
    {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    (hlip : ∀ U V : Matrix (Fin m) (Fin n) ℝ, |f U - f V| ≤ L₀ * ‖U - V‖)
    (WStar : Matrix (Fin m) (Fin n) ℝ) {W : Ω → Matrix (Fin m) (Fin n) ℝ}
    (hW : MatMemLpTwo W P) :
    MemLp (fun ω ↦ f (W ω) - f WStar) 2 P := by
  have hWm : AEStronglyMeasurable (fun ω ↦ matToEucl m n (W ω)) P :=
    (matMemLpTwo_iff_memLp_matToEucl.mp hW).aestronglyMeasurable
  have hf_meas : AEStronglyMeasurable (fun ω ↦ f (W ω) - f WStar) P :=
    ((measurable_of_lipschitz hlip).sub measurable_const).comp_aemeasurable
      ((measurable_matToEucl_symm m n).comp_aemeasurable hWm.aemeasurable |>.congr
        (ae_of_all P fun ω ↦ (matToEucl m n).symm_apply_apply (W ω)))
      |>.aestronglyMeasurable
  have hdiff_lp : MatMemLpTwo (fun ω ↦ W ω - WStar) P := fun i j ↦
    (hW i j).sub (memLp_const _)
  have hdom : MemLp (fun ω ↦ L₀ * ‖matToEucl m n (W ω - WStar)‖) 2 P :=
    (matMemLpTwo_iff_memLp_matToEucl.mp hdiff_lp).norm.const_mul L₀
  refine hdom.mono hf_meas (ae_of_all P fun ω ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (mul_nonneg hL₀ (norm_nonneg _)), norm_matToEucl]
  exact hlip (W ω) WStar

/-- For any `gU ∈ ∂f(U)` with `f WStar ≤ f U`, the Polyak step product
`polyakStepsize 1 (f WStar) f gU U * ‖gU‖` is nonnegative and bounded by `‖U - WStar‖`. -/
theorem norm_polyakStepsize_mul_norm_le {m n : ℕ}
    {f : Matrix (Fin m) (Fin n) ℝ → ℝ} {WStar U gU : Matrix (Fin m) (Fin n) ℝ}
    (hlow : f WStar ≤ f U)
    (hg : gU ∈ TauCeti.subdifferential (frobeniusPairing m n)
      (fun y ↦ (f y : EReal)) U) :
    0 ≤ TauCeti.polyakStepsize 1 (f WStar) f gU U * ‖gU‖ ∧
      TauCeti.polyakStepsize 1 (f WStar) f gU U * ‖gU‖ ≤ ‖U - WStar‖ := by
  have hnn : 0 ≤ TauCeti.polyakStepsize 1 (f WStar) f gU U * ‖gU‖ :=
    mul_nonneg (TauCeti.polyakStepsize_nonneg gU zero_le_one hlow) (norm_nonneg gU)
  refine ⟨hnn, ?_⟩
  rcases eq_or_ne gU 0 with rfl | hne
  · simp [TauCeti.polyakStepsize_zero_grad]
  · have hgn : 0 < ‖gU‖ := norm_pos_iff.mpr hne
    rw [TauCeti.polyakStepsize_def, one_mul, sq, ← div_div, div_mul_cancel₀ _ hgn.ne',
      div_le_iff₀ hgn, mul_comm]
    exact (sub_le_inner_of_mem_subdifferential_frobenius hg).trans
      (real_inner_le_norm gU (U - WStar))

/-- Pointwise quadratic Polyak progress inequality covering both `gU = 0` and `gU ≠ 0`:
for `0 < L₀`, `‖gU‖ ≤ L₀`, `f WStar ≤ f U`, and `gU ∈ ∂f(U)`,
`(f U - f WStar) ^ 2 / L₀ ^ 2 ≤ 2 * γ * (f U - f WStar) - γ ^ 2 * ‖gU‖ ^ 2`. -/
theorem polyakStepsize_quad_progress_le {m n : ℕ} {L₀ : ℝ} (hL₀ : 0 < L₀)
    {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    (hlip : ∀ U V : Matrix (Fin m) (Fin n) ℝ, |f U - f V| ≤ L₀ * ‖U - V‖)
    {WStar U gU : Matrix (Fin m) (Fin n) ℝ} (hlow : f WStar ≤ f U)
    (hg : gU ∈ TauCeti.subdifferential (frobeniusPairing m n)
      (fun y ↦ (f y : EReal)) U) :
    (f U - f WStar) ^ 2 / L₀ ^ 2 ≤
      2 * TauCeti.polyakStepsize 1 (f WStar) f gU U * (f U - f WStar) -
        TauCeti.polyakStepsize 1 (f WStar) f gU U ^ 2 * ‖gU‖ ^ 2 := by
  rcases eq_or_ne gU 0 with rfl | hne
  · have hle : f U - f WStar ≤ 0 := by
      have hsub := sub_le_inner_of_mem_subdifferential_frobenius (WStar := WStar) hg
      rwa [inner_zero_left] at hsub
    have hzero : f U - f WStar = 0 := le_antisymm hle (sub_nonneg.mpr hlow)
    simp [TauCeti.polyakStepsize_zero_grad, hzero]
  · have hgn : 0 < ‖gU‖ := norm_pos_iff.mpr hne
    have hbd : ‖gU‖ ≤ L₀ :=
      norm_le_of_mem_subdifferential_frobenius_of_lipschitz hL₀.le hlip hg
    have halg : 2 * TauCeti.polyakStepsize 1 (f WStar) f gU U * (f U - f WStar) -
        TauCeti.polyakStepsize 1 (f WStar) f gU U ^ 2 * ‖gU‖ ^ 2 =
        (f U - f WStar) ^ 2 / ‖gU‖ ^ 2 := by
      rw [TauCeti.polyakStepsize_def, one_mul]
      have hgn_ne : ‖gU‖ ≠ 0 := hgn.ne'
      field_simp [hgn_ne]
      ring
    rw [halg]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hgn)
      (pow_le_pow_left₀ hgn.le hbd 2)

end MatrixLipschitz

end SubdifferentialBounds

section NonsmoothSketch

open scoped Matrix.Norms.Frobenius

/-- Left-sketch non-smooth subproblem objective (`\label{le:nonsmooth_left_right_sketch}`):
`f W + (α / r) * ⟪gW, B_S * A⟫_ℝ + (α ^ 2 / (2 * γ * r ^ 2)) * ‖B_S * A‖ ^ 2`. -/
def nonsmoothLeftSketchObj {m n r : ℕ} (f : Matrix (Fin m) (Fin n) ℝ → ℝ) (α γ : ℝ)
    (W gW : Matrix (Fin m) (Fin n) ℝ) (B_S : Matrix (Fin m) (Fin r) ℝ)
    (A : Matrix (Fin r) (Fin n) ℝ) : ℝ :=
  f W + (α / (r : ℝ)) * ⟪gW, B_S * A⟫_ℝ + (α ^ 2 / (2 * γ * (r : ℝ) ^ 2)) * ‖B_S * A‖ ^ 2

theorem nonsmoothLeftSketchObj_def {m n r : ℕ} (f : Matrix (Fin m) (Fin n) ℝ → ℝ) (α γ : ℝ)
    (W gW : Matrix (Fin m) (Fin n) ℝ) (B_S : Matrix (Fin m) (Fin r) ℝ)
    (A : Matrix (Fin r) (Fin n) ℝ) :
    nonsmoothLeftSketchObj f α γ W gW B_S A =
      f W + (α / (r : ℝ)) * ⟪gW, B_S * A⟫_ℝ + (α ^ 2 / (2 * γ * (r : ℝ) ^ 2)) * ‖B_S * A‖ ^ 2 :=
  rfl

/-- Closed-form minimizer `-(γ * r / α) • ((B_Sᵀ * B_S)† * B_Sᵀ * gW)` of the left-sketch
non-smooth subproblem. -/
def nonsmoothLeftSketchSol {m n r : ℕ} (gW : Matrix (Fin m) (Fin n) ℝ) (α γ : ℝ)
    (B_S : Matrix (Fin m) (Fin r) ℝ) : Matrix (Fin r) (Fin n) ℝ :=
  -((γ * (r : ℝ) / α) • ((B_Sᵀ * B_S).pinv * B_Sᵀ * gW))

theorem nonsmoothLeftSketchSol_def {m n r : ℕ} (gW : Matrix (Fin m) (Fin n) ℝ) (α γ : ℝ)
    (B_S : Matrix (Fin m) (Fin r) ℝ) :
    nonsmoothLeftSketchSol gW α γ B_S =
      -((γ * (r : ℝ) / α) • ((B_Sᵀ * B_S).pinv * B_Sᵀ * gW)) :=
  rfl

/-- Right-sketch non-smooth subproblem objective (`\label{le:nonsmooth_left_right_sketch}`):
`f W + (α / r) * ⟪gW, B * A_S⟫_ℝ + (α ^ 2 / (2 * γ * r ^ 2)) * ‖B * A_S‖ ^ 2`. -/
def nonsmoothRightSketchObj {m n r : ℕ} (f : Matrix (Fin m) (Fin n) ℝ → ℝ) (α γ : ℝ)
    (W gW : Matrix (Fin m) (Fin n) ℝ) (A_S : Matrix (Fin r) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin r) ℝ) : ℝ :=
  f W + (α / (r : ℝ)) * ⟪gW, B * A_S⟫_ℝ + (α ^ 2 / (2 * γ * (r : ℝ) ^ 2)) * ‖B * A_S‖ ^ 2

theorem nonsmoothRightSketchObj_def {m n r : ℕ} (f : Matrix (Fin m) (Fin n) ℝ → ℝ) (α γ : ℝ)
    (W gW : Matrix (Fin m) (Fin n) ℝ) (A_S : Matrix (Fin r) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin r) ℝ) :
    nonsmoothRightSketchObj f α γ W gW A_S B =
      f W + (α / (r : ℝ)) * ⟪gW, B * A_S⟫_ℝ + (α ^ 2 / (2 * γ * (r : ℝ) ^ 2)) * ‖B * A_S‖ ^ 2 :=
  rfl

/-- Closed-form minimizer `-(γ * r / α) • (gW * A_Sᵀ * (A_S * A_Sᵀ)†)` of the right-sketch
non-smooth subproblem. -/
def nonsmoothRightSketchSol {m n r : ℕ} (gW : Matrix (Fin m) (Fin n) ℝ) (α γ : ℝ)
    (A_S : Matrix (Fin r) (Fin n) ℝ) : Matrix (Fin m) (Fin r) ℝ :=
  -((γ * (r : ℝ) / α) • (gW * A_Sᵀ * (A_S * A_Sᵀ).pinv))

theorem nonsmoothRightSketchSol_def {m n r : ℕ} (gW : Matrix (Fin m) (Fin n) ℝ) (α γ : ℝ)
    (A_S : Matrix (Fin r) (Fin n) ℝ) :
    nonsmoothRightSketchSol gW α γ A_S =
      -((γ * (r : ℝ) / α) • (gW * A_Sᵀ * (A_S * A_Sᵀ).pinv)) :=
  rfl

theorem nonsmoothLeftSketchObj_eq {m n r : ℕ} (f : Matrix (Fin m) (Fin n) ℝ → ℝ)
    {α γ : ℝ} (hγ : γ ≠ 0) (W gW : Matrix (Fin m) (Fin n) ℝ)
    (B_S : Matrix (Fin m) (Fin r) ℝ) (A : Matrix (Fin r) (Fin n) ℝ) :
    nonsmoothLeftSketchObj f α γ W gW B_S A =
      f W - (γ / 2) * ‖leftProj B_S * gW‖ ^ 2 +
        (1 / (2 * γ)) * ‖(α / (r : ℝ)) • (B_S * A) + γ • (leftProj B_S * gW)‖ ^ 2 := by
  have hinner : ⟪B_S * A, leftProj B_S * gW⟫_ℝ = ⟪gW, B_S * A⟫_ℝ := by
    calc
      ⟪B_S * A, leftProj B_S * gW⟫_ℝ
          = ⟪leftProj B_S * (B_S * A), leftProj B_S * gW⟫_ℝ := by
            rw [← Matrix.mul_assoc, leftProj_mul_eq_self]
      _ = ⟪gW, leftProj B_S * (B_S * A)⟫_ℝ := by
            rw [real_inner_comm, ← inner_leftProj_mul_eq]
      _ = ⟪gW, B_S * A⟫_ℝ := by
            rw [← Matrix.mul_assoc, leftProj_mul_eq_self]
  rw [nonsmoothLeftSketchObj_def, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
    Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, inner_smul_left_mat,
    inner_smul_right_mat, hinner]
  by_cases hr0 : (r : ℝ) = 0
  · simp [hr0]; field_simp [hγ]; ring
  · field_simp [hγ, hr0]; ring

theorem nonsmoothRightSketchObj_eq {m n r : ℕ} (f : Matrix (Fin m) (Fin n) ℝ → ℝ)
    {α γ : ℝ} (hγ : γ ≠ 0) (W gW : Matrix (Fin m) (Fin n) ℝ)
    (A_S : Matrix (Fin r) (Fin n) ℝ) (B : Matrix (Fin m) (Fin r) ℝ) :
    nonsmoothRightSketchObj f α γ W gW A_S B =
      f W - (γ / 2) * ‖gW * rightProj A_S‖ ^ 2 +
        (1 / (2 * γ)) * ‖(α / (r : ℝ)) • (B * A_S) + γ • (gW * rightProj A_S)‖ ^ 2 := by
  have hinner : ⟪B * A_S, gW * rightProj A_S⟫_ℝ = ⟪gW, B * A_S⟫_ℝ := by
    calc
      ⟪B * A_S, gW * rightProj A_S⟫_ℝ
          = ⟪(B * A_S) * rightProj A_S, gW * rightProj A_S⟫_ℝ := by
            rw [Matrix.mul_assoc, mul_rightProj_eq_self]
      _ = ⟪gW, (B * A_S) * rightProj A_S⟫_ℝ := by
            rw [real_inner_comm, ← inner_mul_rightProj_eq]
      _ = ⟪gW, B * A_S⟫_ℝ := by
            rw [Matrix.mul_assoc, mul_rightProj_eq_self]
  rw [nonsmoothRightSketchObj_def, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
    Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, inner_smul_left_mat,
    inner_smul_right_mat, hinner]
  by_cases hr0 : (r : ℝ) = 0
  · simp [hr0]; field_simp [hγ]; ring
  · field_simp [hγ, hr0]; ring

theorem mul_nonsmoothLeftSketchSol {m n r : ℕ} (gW : Matrix (Fin m) (Fin n) ℝ)
    (α γ : ℝ) (B_S : Matrix (Fin m) (Fin r) ℝ) :
    B_S * nonsmoothLeftSketchSol gW α γ B_S = -((γ * (r : ℝ) / α) • (leftProj B_S * gW)) := by
  rw [nonsmoothLeftSketchSol_def, Matrix.mul_neg, Matrix.mul_smul, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, ← leftProj_def]

theorem nonsmoothRightSketchSol_mul {m n r : ℕ} (gW : Matrix (Fin m) (Fin n) ℝ)
    (α γ : ℝ) (A_S : Matrix (Fin r) (Fin n) ℝ) :
    nonsmoothRightSketchSol gW α γ A_S * A_S = -((γ * (r : ℝ) / α) • (gW * rightProj A_S)) := by
  rw [nonsmoothRightSketchSol_def, Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_assoc gW,
    Matrix.mul_assoc gW, ← rightProj_def]

theorem isMinOn_nonsmoothLeftSketchObj {m n r : ℕ} (f : Matrix (Fin m) (Fin n) ℝ → ℝ)
    {α γ : ℝ} (hα : α ≠ 0) (hr : r ≠ 0) (hγ : 0 < γ)
    (W gW : Matrix (Fin m) (Fin n) ℝ) (B_S : Matrix (Fin m) (Fin r) ℝ) :
    IsMinOn (nonsmoothLeftSketchObj f α γ W gW B_S) Set.univ
      (nonsmoothLeftSketchSol gW α γ B_S) := by
  rw [isMinOn_univ_iff]
  intro A
  rw [nonsmoothLeftSketchObj_eq f hγ.ne' W gW B_S,
    nonsmoothLeftSketchObj_eq f hγ.ne' W gW B_S]
  have hr_pos : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr
  have hcancel : (α / (r : ℝ)) • (B_S * nonsmoothLeftSketchSol gW α γ B_S) +
      γ • (leftProj B_S * gW) = 0 := by
    rw [mul_nonsmoothLeftSketchSol, smul_neg, smul_smul]
    have hcoeff : (α / (r : ℝ)) * (γ * (r : ℝ) / α) = γ := by field_simp [hα, hr_pos]
    rw [hcoeff, neg_add_cancel]
  rw [hcancel, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero]
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) (sq_nonneg _))

theorem isMinOn_nonsmoothRightSketchObj {m n r : ℕ} (f : Matrix (Fin m) (Fin n) ℝ → ℝ)
    {α γ : ℝ} (hα : α ≠ 0) (hr : r ≠ 0) (hγ : 0 < γ)
    (W gW : Matrix (Fin m) (Fin n) ℝ) (A_S : Matrix (Fin r) (Fin n) ℝ) :
    IsMinOn (nonsmoothRightSketchObj f α γ W gW A_S) Set.univ
      (nonsmoothRightSketchSol gW α γ A_S) := by
  rw [isMinOn_univ_iff]
  intro B
  rw [nonsmoothRightSketchObj_eq f hγ.ne' W gW A_S,
    nonsmoothRightSketchObj_eq f hγ.ne' W gW A_S]
  have hr_pos : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr
  have hcancel : (α / (r : ℝ)) • (nonsmoothRightSketchSol gW α γ A_S * A_S) +
      γ • (gW * rightProj A_S) = 0 := by
    rw [nonsmoothRightSketchSol_mul, smul_neg, smul_smul]
    have hcoeff : (α / (r : ℝ)) * (γ * (r : ℝ) / α) = γ := by field_simp [hα, hr_pos]
    rw [hcoeff, neg_add_cancel]
  rw [hcancel, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero]
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) (sq_nonneg _))

theorem bernoulliLoraStep_eq_of_isMinOn_nonsmoothLeftSketchObj {m n r : ℕ}
    {f : Matrix (Fin m) (Fin n) ℝ → ℝ} {α γ : ℝ}
    (hα : α ≠ 0) (hr : r ≠ 0) (hγ : 0 < γ)
    {W gW : Matrix (Fin m) (Fin n) ℝ} {B_S : Matrix (Fin m) (Fin r) ℝ}
    (A_S : Matrix (Fin r) (Fin n) ℝ) {Ahat : Matrix (Fin r) (Fin n) ℝ}
    (hmin : IsMinOn (nonsmoothLeftSketchObj f α γ W gW B_S) Set.univ Ahat) :
    W + (α / (r : ℝ)) • (B_S * Ahat) = bernoulliLoraStep γ W true B_S A_S gW := by
  have hle := isMinOn_univ_iff.mp hmin (nonsmoothLeftSketchSol gW α γ B_S)
  rw [nonsmoothLeftSketchObj_eq f hγ.ne' W gW B_S] at hle
  have hr_pos : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr
  have hsol_val : nonsmoothLeftSketchObj f α γ W gW B_S (nonsmoothLeftSketchSol gW α γ B_S) =
      f W - (γ / 2) * ‖leftProj B_S * gW‖ ^ 2 := by
    rw [nonsmoothLeftSketchObj_eq f hγ.ne' W gW B_S, mul_nonsmoothLeftSketchSol,
      smul_neg, smul_smul]
    have hcoeff : (α / (r : ℝ)) * (γ * (r : ℝ) / α) = γ := by field_simp [hα, hr_pos]
    rw [hcoeff, neg_add_cancel, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero]
  rw [hsol_val] at hle
  have hq : (1 / (2 * γ)) *
      ‖(α / (r : ℝ)) • (B_S * Ahat) + γ • (leftProj B_S * gW)‖ ^ 2 ≤ 0 := by linarith
  have hnorm_sq : ‖(α / (r : ℝ)) • (B_S * Ahat) + γ • (leftProj B_S * gW)‖ ^ 2 ≤ 0 :=
    nonpos_of_mul_nonpos_right hq (by positivity)
  have hzero : (α / (r : ℝ)) • (B_S * Ahat) + γ • (leftProj B_S * gW) = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hnorm_sq (sq_nonneg _)))
  have hstep : (α / (r : ℝ)) • (B_S * Ahat) = -(γ • (leftProj B_S * gW)) :=
    eq_neg_of_add_eq_zero_left hzero
  rw [hstep, ← sub_eq_add_neg, bernoulliLoraStep_def, projEstimator_true]

theorem bernoulliLoraStep_eq_of_isMinOn_nonsmoothRightSketchObj {m n r : ℕ}
    {f : Matrix (Fin m) (Fin n) ℝ → ℝ} {α γ : ℝ}
    (hα : α ≠ 0) (hr : r ≠ 0) (hγ : 0 < γ)
    {W gW : Matrix (Fin m) (Fin n) ℝ} (B_S : Matrix (Fin m) (Fin r) ℝ)
    {A_S : Matrix (Fin r) (Fin n) ℝ} {Bhat : Matrix (Fin m) (Fin r) ℝ}
    (hmin : IsMinOn (nonsmoothRightSketchObj f α γ W gW A_S) Set.univ Bhat) :
    W + (α / (r : ℝ)) • (Bhat * A_S) = bernoulliLoraStep γ W false B_S A_S gW := by
  have hle := isMinOn_univ_iff.mp hmin (nonsmoothRightSketchSol gW α γ A_S)
  rw [nonsmoothRightSketchObj_eq f hγ.ne' W gW A_S] at hle
  have hr_pos : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr
  have hsol_val : nonsmoothRightSketchObj f α γ W gW A_S (nonsmoothRightSketchSol gW α γ A_S) =
      f W - (γ / 2) * ‖gW * rightProj A_S‖ ^ 2 := by
    rw [nonsmoothRightSketchObj_eq f hγ.ne' W gW A_S, nonsmoothRightSketchSol_mul,
      smul_neg, smul_smul]
    have hcoeff : (α / (r : ℝ)) * (γ * (r : ℝ) / α) = γ := by field_simp [hα, hr_pos]
    rw [hcoeff, neg_add_cancel, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero]
  rw [hsol_val] at hle
  have hq : (1 / (2 * γ)) *
      ‖(α / (r : ℝ)) • (Bhat * A_S) + γ • (gW * rightProj A_S)‖ ^ 2 ≤ 0 := by linarith
  have hnorm_sq : ‖(α / (r : ℝ)) • (Bhat * A_S) + γ • (gW * rightProj A_S)‖ ^ 2 ≤ 0 :=
    nonpos_of_mul_nonpos_right hq (by positivity)
  have hzero : (α / (r : ℝ)) • (Bhat * A_S) + γ • (gW * rightProj A_S) = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hnorm_sq (sq_nonneg _)))
  have hstep : (α / (r : ℝ)) • (Bhat * A_S) = -(γ • (gW * rightProj A_S)) :=
    eq_neg_of_add_eq_zero_left hzero
  rw [hstep, ← sub_eq_add_neg, bernoulliLoraStep_def, projEstimator_false]

/-- Reformulation of non-smooth Left and Right sketch subproblems as a projected subgradient step
(`\label{le:nonsmooth_left_right_sketch}`). -/
theorem nonsmooth_left_right_sketch {m n r : ℕ}
    {f : Matrix (Fin m) (Fin n) ℝ → ℝ} {α γ : ℝ}
    (hα : α ≠ 0) (hr : r ≠ 0) (hγ : 0 < γ)
    {W gW : Matrix (Fin m) (Fin n) ℝ} {B_S : Matrix (Fin m) (Fin r) ℝ}
    {A_S : Matrix (Fin r) (Fin n) ℝ} {Ahat : Matrix (Fin r) (Fin n) ℝ}
    {Bhat : Matrix (Fin m) (Fin r) ℝ} (c : Bool)
    (hA : IsMinOn (nonsmoothLeftSketchObj f α γ W gW B_S) Set.univ Ahat)
    (hB : IsMinOn (nonsmoothRightSketchObj f α γ W gW A_S) Set.univ Bhat) :
    (if c then W + (α / (r : ℝ)) • (B_S * Ahat) else W + (α / (r : ℝ)) • (Bhat * A_S)) =
      bernoulliLoraStep γ W c B_S A_S gW := by
  cases c
  · exact bernoulliLoraStep_eq_of_isMinOn_nonsmoothRightSketchObj hα hr hγ B_S hB
  · exact bernoulliLoraStep_eq_of_isMinOn_nonsmoothLeftSketchObj hα hr hγ A_S hA

end NonsmoothSketch

section ExpectedProjectionScalingAndStep

/-- Expected isotropic projection scaling (`\label{as:expected_projection_is_scaling}`):
`0 < α`, `𝔼[leftProj B] = α • 1`, and `𝔼[rightProj A] = α • 1`. -/
def ExpectedProjectionIsScaling {Ω : Type*} [MeasurableSpace Ω] {m n r : ℕ}
    (P : Measure Ω) (B : Ω → Matrix (Fin m) (Fin r) ℝ)
    (A : Ω → Matrix (Fin r) (Fin n) ℝ) (α : ℝ) : Prop :=
  0 < α ∧ matIntegral (fun ω ↦ leftProj (B ω)) P = α • 1 ∧
    matIntegral (fun ω ↦ rightProj (A ω)) P = α • 1

theorem expectedProjectionIsScaling_def {Ω : Type*} [MeasurableSpace Ω] {m n r : ℕ}
    (P : Measure Ω) (B : Ω → Matrix (Fin m) (Fin r) ℝ)
    (A : Ω → Matrix (Fin r) (Fin n) ℝ) (α : ℝ) :
    ExpectedProjectionIsScaling P B A α ↔
      0 < α ∧ matIntegral (fun ω ↦ leftProj (B ω)) P = α • 1 ∧
        matIntegral (fun ω ↦ rightProj (A ω)) P = α • 1 :=
  Iff.rfl

theorem ExpectedProjectionIsScaling.pos {Ω : Type*} [MeasurableSpace Ω] {m n r : ℕ}
    {P : Measure Ω} {B : Ω → Matrix (Fin m) (Fin r) ℝ}
    {A : Ω → Matrix (Fin r) (Fin n) ℝ} {α : ℝ}
    (h : ExpectedProjectionIsScaling P B A α) : 0 < α :=
  h.1

theorem ExpectedProjectionIsScaling.leftProj_eq {Ω : Type*} [MeasurableSpace Ω] {m n r : ℕ}
    {P : Measure Ω} {B : Ω → Matrix (Fin m) (Fin r) ℝ}
    {A : Ω → Matrix (Fin r) (Fin n) ℝ} {α : ℝ}
    (h : ExpectedProjectionIsScaling P B A α) :
    matIntegral (fun ω ↦ leftProj (B ω)) P = α • 1 :=
  h.2.1

theorem ExpectedProjectionIsScaling.rightProj_eq {Ω : Type*} [MeasurableSpace Ω] {m n r : ℕ}
    {P : Measure Ω} {B : Ω → Matrix (Fin m) (Fin r) ℝ}
    {A : Ω → Matrix (Fin r) (Fin n) ℝ} {α : ℝ}
    (h : ExpectedProjectionIsScaling P B A α) :
    matIntegral (fun ω ↦ rightProj (A ω)) P = α • 1 :=
  h.2.2

section StepDistance

open scoped Matrix.Norms.Frobenius

/-- Pointwise squared-distance identity for one projected Bernoulli-LoRA step under
`ExpectedProjectionIsScaling`. -/
theorem integral_norm_bernoulliLoraStep_sub_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m n r : ℕ} {α γ : ℝ}
    {c : Ω → Bool} (hc : Measurable c)
    {B : Ω → Matrix (Fin m) (Fin r) ℝ} (hB : Measurable B)
    {A : Ω → Matrix (Fin r) (Fin n) ℝ} (hA : Measurable A)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hpc : P.map c = bernoulliBoolMeasure p hp0 hp1)
    (hcB : IndepFun c B P) (hcA : IndepFun c A P)
    (hscal : ExpectedProjectionIsScaling P B A α)
    (W G WStar : Matrix (Fin m) (Fin n) ℝ) :
    ∫ ω, ‖bernoulliLoraStep γ W (c ω) (B ω) (A ω) G - WStar‖ ^ 2 ∂P =
      ‖W - WStar‖ ^ 2 - 2 * γ * α * ⟪G, W - WStar⟫_ℝ + γ ^ 2 * α * ‖G‖ ^ 2 := by
  have hpt : (fun ω ↦ ‖bernoulliLoraStep γ W (c ω) (B ω) (A ω) G - WStar‖ ^ 2) =
      fun ω ↦ ‖W - WStar‖ ^ 2 - 2 * γ * ⟪W - WStar, projEstimator (c ω) (B ω) (A ω) G⟫_ℝ +
        γ ^ 2 * ‖projEstimator (c ω) (B ω) (A ω) G‖ ^ 2 := by
    funext ω
    rw [bernoulliLoraStep_def,
      show W - γ • projEstimator (c ω) (B ω) (A ω) G - WStar =
        (W - WStar) - γ • projEstimator (c ω) (B ω) (A ω) G by abel,
      norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_right_mat]
    ring
  have hi_inn : Integrable (fun ω ↦ ⟪W - WStar, projEstimator (c ω) (B ω) (A ω) G⟫_ℝ) P :=
    integrable_inner_projEstimator hc hB hA (W - WStar) G
  have hi_sq : Integrable (fun ω ↦ ‖projEstimator (c ω) (B ω) (A ω) G‖ ^ 2) P :=
    integrable_norm_sq_projEstimator hc hB hA G
  have hi_sub : Integrable (fun ω ↦
      ‖W - WStar‖ ^ 2 - 2 * γ * ⟪W - WStar, projEstimator (c ω) (B ω) (A ω) G⟫_ℝ) P :=
    (integrable_const _).sub (hi_inn.const_mul _)
  rw [hpt, integral_add hi_sub (hi_sq.const_mul _),
    integral_sub (integrable_const _) (hi_inn.const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
    integral_inner_projEstimator hc hB hA hp0 hp1 hpc hcB hcA (W - WStar) G,
    integral_norm_sq_projEstimator hc hB hA hp0 hp1 hpc hcB hcA G,
    hscal.leftProj_eq, hscal.rightProj_eq,
    Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one,
    inner_smul_right_mat, inner_smul_right_mat,
    real_inner_comm (W - WStar) G, real_inner_self_eq_norm_sq]
  ring

private lemma measurable_norm_mat {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    {M : Ω → Matrix (Fin m) (Fin n) ℝ} (hM : Measurable M) :
    Measurable (fun ω ↦ ‖M ω‖) := by
  have heq : (fun ω ↦ ‖M ω‖) = fun ω ↦ ‖matToEucl m n (M ω)‖ := by
    funext ω; rw [norm_matToEucl]
  rw [heq]
  exact continuous_norm.measurable.comp ((measurable_matToEucl m n).comp hM)

private lemma integrable_sq_mul_norm_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m n : ℕ} {a : Ω → ℝ} {M : Ω → Matrix (Fin m) (Fin n) ℝ}
    (haM : MemLp (fun ω ↦ a ω * ‖M ω‖) 2 P) :
    Integrable (fun ω ↦ (a ω) ^ 2 * ‖M ω‖ ^ 2) P := by
  have heq : (fun ω ↦ ‖a ω * ‖M ω‖‖ ^ 2) = fun ω ↦ (a ω) ^ 2 * ‖M ω‖ ^ 2 := by
    funext ω; rw [Real.norm_eq_abs, sq_abs, mul_pow]
  simpa only [heq] using haM.integrable_norm_pow two_ne_zero

private lemma measurable_bernoulliLoraStep_uncurry {m n r : ℕ} :
    Measurable (fun x : ℝ × Matrix (Fin m) (Fin n) ℝ ×
      (Bool × Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin n) ℝ) ×
      Matrix (Fin m) (Fin n) ℝ ↦
      bernoulliLoraStep x.1 x.2.1 x.2.2.1.1 x.2.2.1.2.1 x.2.2.1.2.2 x.2.2.2) := by
  have hp : Measurable (fun x : ℝ × Matrix (Fin m) (Fin n) ℝ ×
      (Bool × Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin n) ℝ) ×
      Matrix (Fin m) (Fin n) ℝ ↦
      projEstimator x.2.2.1.1 x.2.2.1.2.1 x.2.2.1.2.2 x.2.2.2) :=
    measurable_projEstimator.comp (measurable_snd.snd.fst.fst.prodMk
      (measurable_snd.snd.fst.snd.fst.prodMk
        (measurable_snd.snd.fst.snd.snd.prodMk measurable_snd.snd.snd)))
  refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
  have heq : (fun x : ℝ × Matrix (Fin m) (Fin n) ℝ ×
      (Bool × Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin n) ℝ) ×
      Matrix (Fin m) (Fin n) ℝ ↦
      bernoulliLoraStep x.1 x.2.1 x.2.2.1.1 x.2.2.1.2.1 x.2.2.1.2.2 x.2.2.2 i j) =
      fun x ↦ x.2.1 i j - x.1 * projEstimator x.2.2.1.1 x.2.2.1.2.1 x.2.2.1.2.2 x.2.2.2 i j := by
    funext x
    rw [bernoulliLoraStep_def, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  rw [heq]
  exact ((Matrix.measurable_apply (i := i) (j := j)).comp measurable_snd.fst).sub
    (measurable_fst.mul ((Matrix.measurable_apply (i := i) (j := j)).comp hp))

/-- Inductive `L²` stability for a single projected step with a random stepsize `γ` whenever
`W ∈ L²` and `γ * ‖G‖ ∈ L²`. -/
theorem matMemLpTwo_bernoulliLoraStep_general {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m n r : ℕ} {γ : Ω → ℝ} (hγ : Measurable γ)
    {W : Ω → Matrix (Fin m) (Fin n) ℝ} (hWm : Measurable W) (hW_lp : MatMemLpTwo W P)
    {c : Ω → Bool} (hc : Measurable c)
    {B : Ω → Matrix (Fin m) (Fin r) ℝ} (hB : Measurable B)
    {A : Ω → Matrix (Fin r) (Fin n) ℝ} (hA : Measurable A)
    {G : Ω → Matrix (Fin m) (Fin n) ℝ} (hGm : Measurable G)
    (hγG_lp : MemLp (fun ω ↦ γ ω * ‖G ω‖) 2 P) :
    MatMemLpTwo (fun ω ↦ bernoulliLoraStep (γ ω) (W ω) (c ω) (B ω) (A ω) (G ω)) P := by
  rw [matMemLpTwo_iff_memLp_matToEucl]
  have hcomp_meas : Measurable (fun ω ↦
      matToEucl m n (bernoulliLoraStep (γ ω) (W ω) (c ω) (B ω) (A ω) (G ω))) :=
    (measurable_matToEucl m n).comp (measurable_bernoulliLoraStep_uncurry.comp
      (hγ.prodMk (hWm.prodMk ((hc.prodMk (hB.prodMk hA)).prodMk hGm))))
  have hdom : MemLp (fun ω ↦ ‖matToEucl m n (W ω)‖ + ‖γ ω * ‖G ω‖‖) 2 P :=
    (matMemLpTwo_iff_memLp_matToEucl.mp hW_lp).norm.add hγG_lp.norm
  refine hdom.mono hcomp_meas.stronglyMeasurable.aestronglyMeasurable (ae_of_all P fun ω ↦ ?_)
  rw [norm_matToEucl, Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)),
    Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg (G ω)), norm_matToEucl]
  exact norm_bernoulliLoraStep_le (γ ω) (W ω) (c ω) (B ω) (A ω) (G ω)

private lemma map_sketchTriple_props {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m n r : ℕ} {α p : ℝ}
    {c : Ω → Bool} (hc : Measurable c)
    {B : Ω → Matrix (Fin m) (Fin r) ℝ} (hB : Measurable B)
    {A : Ω → Matrix (Fin r) (Fin n) ℝ} (hA : Measurable A)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hpc : P.map c = bernoulliBoolMeasure p hp0 hp1)
    (hcB : IndepFun c B P) (hcA : IndepFun c A P)
    (hscal : ExpectedProjectionIsScaling P B A α) :
    let Y : Ω → Bool × Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin n) ℝ :=
      fun ω ↦ (c ω, B ω, A ω)
    IsProbabilityMeasure (P.map Y) ∧
      (P.map Y).map (fun s ↦ s.1) = bernoulliBoolMeasure p hp0 hp1 ∧
      IndepFun (fun s ↦ s.1) (fun s ↦ s.2.1) (P.map Y) ∧
      IndepFun (fun s ↦ s.1) (fun s ↦ s.2.2) (P.map Y) ∧
      ExpectedProjectionIsScaling (P.map Y) (fun s ↦ s.2.1) (fun s ↦ s.2.2) α := by
  intro Y
  have hYm : Measurable Y := hc.prodMk (hB.prodMk hA)
  have hPY : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hYm.aemeasurable).mpr inferInstance
  have hmap_c : (P.map Y).map (fun s ↦ s.1) = bernoulliBoolMeasure p hp0 hp1 := by
    rw [Measure.map_map measurable_fst hYm]; exact hpc
  have hmap_cB : IndepFun (fun s ↦ s.1) (fun s ↦ s.2.1) (P.map Y) := by
    have hm12 : Measurable (fun s : Bool × Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin n) ℝ ↦
        (s.1, s.2.1)) := measurable_fst.prodMk measurable_snd.fst
    rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
        measurable_snd.fst.aemeasurable,
      Measure.map_map hm12 hYm, Measure.map_map measurable_fst hYm,
      Measure.map_map measurable_snd.fst hYm]
    exact (indepFun_iff_map_prod_eq_prod_map_map hc.aemeasurable hB.aemeasurable).mp hcB
  have hmap_cA : IndepFun (fun s ↦ s.1) (fun s ↦ s.2.2) (P.map Y) := by
    have hm12 : Measurable (fun s : Bool × Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin n) ℝ ↦
        (s.1, s.2.2)) := measurable_fst.prodMk measurable_snd.snd
    rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
        measurable_snd.snd.aemeasurable,
      Measure.map_map hm12 hYm, Measure.map_map measurable_fst hYm,
      Measure.map_map measurable_snd.snd hYm]
    exact (indepFun_iff_map_prod_eq_prod_map_map hc.aemeasurable hA.aemeasurable).mp hcA
  have hmap_B_int : matIntegral (fun s ↦ leftProj s.2.1) (P.map Y) =
      matIntegral (fun ω ↦ leftProj (B ω)) P := by
    ext i j
    have hm : Measurable (fun s : Bool × Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin n) ℝ ↦
        leftProj s.2.1 i j) :=
      ((Matrix.measurable_apply (i := i) (j := j)).comp (measurable_leftProj m r)).comp
        measurable_snd.fst
    exact integral_map hYm.aemeasurable hm.stronglyMeasurable.aestronglyMeasurable
  have hmap_A_int : matIntegral (fun s ↦ rightProj s.2.2) (P.map Y) =
      matIntegral (fun ω ↦ rightProj (A ω)) P := by
    ext i j
    have hm : Measurable (fun s : Bool × Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin n) ℝ ↦
        rightProj s.2.2 i j) :=
      ((Matrix.measurable_apply (i := i) (j := j)).comp (measurable_rightProj r n)).comp
        measurable_snd.snd
    exact integral_map hYm.aemeasurable hm.stronglyMeasurable.aestronglyMeasurable
  refine ⟨hPY, hmap_c, hmap_cB, hmap_cA, ?_⟩
  rw [expectedProjectionIsScaling_def, hmap_B_int, hmap_A_int]
  exact ⟨hscal.pos, hscal.leftProj_eq, hscal.rightProj_eq⟩

private lemma integrable_mul_of_memLp_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m n : ℕ} {γ : Ω → ℝ} {W G : Ω → Matrix (Fin m) (Fin n) ℝ}
    (hγ : Measurable γ) (hW : Measurable W) (hG : Measurable G)
    (hW_lp : MatMemLpTwo W P) (hγG_lp : MemLp (fun ω ↦ γ ω * ‖G ω‖) 2 P) :
    Integrable (fun ω ↦ γ ω * ⟪G ω, W ω⟫_ℝ) P ∧
      Integrable (fun ω ↦ (γ ω) ^ 2 * ‖G ω‖ ^ 2) P := by
  have hγG_sq : Integrable (fun ω ↦ (γ ω) ^ 2 * ‖G ω‖ ^ 2) P :=
    integrable_sq_mul_norm_sq hγG_lp
  have hm_inn : Measurable (fun ω ↦ γ ω * ⟪G ω, W ω⟫_ℝ) := by
    have heq : (fun ω ↦ γ ω * ⟪G ω, W ω⟫_ℝ) =
        fun ω ↦ γ ω * ∑ i : Fin m, ∑ j : Fin n, G ω i j * W ω i j := by
      funext ω; rw [Matrix.frobenius_real_inner_eq_sum_mul]
    rw [heq]
    refine hγ.mul (Finset.measurable_sum Finset.univ fun i _ ↦
      Finset.measurable_sum Finset.univ fun j _ ↦ ?_)
    exact ((Matrix.measurable_apply (i := i) (j := j)).comp hG).mul
      ((Matrix.measurable_apply (i := i) (j := j)).comp hW)
  have hdom : Integrable (fun ω ↦ ((γ ω * ‖G ω‖) ^ 2 + ‖W ω‖ ^ 2) / 2) P := by
    have heq : ∀ ω, (γ ω * ‖G ω‖) ^ 2 = (γ ω) ^ 2 * ‖G ω‖ ^ 2 := fun ω ↦ by ring
    simp_rw [heq]
    exact (hγG_sq.add hW_lp.integrable_norm_sq).div_const 2
  refine ⟨hdom.mono' hm_inn.stronglyMeasurable.aestronglyMeasurable (ae_of_all P fun ω ↦ ?_),
    hγG_sq⟩
  rw [Real.norm_eq_abs, abs_mul]
  have hcs := abs_real_inner_le_norm (G ω) (W ω)
  have h1 : |γ ω| * |⟪G ω, W ω⟫_ℝ| ≤ (|γ ω| * ‖G ω‖) * ‖W ω‖ := by
    calc
      |γ ω| * |⟪G ω, W ω⟫_ℝ| ≤ |γ ω| * (‖G ω‖ * ‖W ω‖) :=
        mul_le_mul_of_nonneg_left hcs (abs_nonneg _)
      _ = (|γ ω| * ‖G ω‖) * ‖W ω‖ := by ring
  have h2 : (|γ ω| * ‖G ω‖) * ‖W ω‖ ≤ ((γ ω * ‖G ω‖) ^ 2 + ‖W ω‖ ^ 2) / 2 := by
    have hsq : (γ ω * ‖G ω‖) ^ 2 = (|γ ω| * ‖G ω‖) ^ 2 := by rw [mul_pow, mul_pow, sq_abs]
    rw [hsq]
    nlinarith [sq_nonneg (|γ ω| * ‖G ω‖ - ‖W ω‖)]
  exact h1.trans h2

/-- Filtered one-step squared-distance inequality supporting both constant and adaptive nonnegative
`mℱ`-measurable stepsizes `γ`. -/
theorem integral_norm_bernoulliLoraStep_sub_sq_filtered {Ω : Type*}
    {mℱ m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω} [IsProbabilityMeasure P]
    {m n r : ℕ} {α p : ℝ} (hm : mℱ ≤ m₀)
    {c : Ω → Bool} (hc : Measurable c)
    {B : Ω → Matrix (Fin m) (Fin r) ℝ} (hB : Measurable B)
    {A : Ω → Matrix (Fin r) (Fin n) ℝ} (hA : Measurable A)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hpc : P.map c = bernoulliBoolMeasure p hp0 hp1)
    (hcB : IndepFun c B P) (hcA : IndepFun c A P)
    (hscal : ExpectedProjectionIsScaling P B A α)
    (hind : Indep (MeasurableSpace.comap (fun ω ↦ (c ω, B ω, A ω)) inferInstance) mℱ P)
    {f : Matrix (Fin m) (Fin n) ℝ → ℝ} (hf_meas : Measurable f)
    (WStar : Matrix (Fin m) (Fin n) ℝ) (hmin : IsMinOn f Set.univ WStar)
    {W G : Ω → Matrix (Fin m) (Fin n) ℝ} {γ : Ω → ℝ}
    (hWm : Measurable[mℱ] W) (hGm : Measurable[mℱ] G) (hγm : Measurable[mℱ] γ)
    (hW_lp : MatMemLpTwo W P) (hγ_nn : ∀ ω, 0 ≤ γ ω)
    (hγG_lp : MemLp (fun ω ↦ γ ω * ‖G ω‖) 2 P)
    (hG_sub : ∀ ω, G ω ∈ TauCeti.subdifferential (frobeniusPairing m n)
      (fun y ↦ (f y : EReal)) (W ω)) :
    ∫ ω, ‖bernoulliLoraStep (γ ω) (W ω) (c ω) (B ω) (A ω) (G ω) - WStar‖ ^ 2 ∂P ≤
      ∫ ω, ‖W ω - WStar‖ ^ 2 ∂P -
        2 * α * ∫ ω, γ ω * (f (W ω) - f WStar) ∂P +
        α * ∫ ω, (γ ω) ^ 2 * ‖G ω‖ ^ 2 ∂P := by
  have hW_m₀ : Measurable W := hWm.mono hm le_rfl
  have hG_m₀ : Measurable G := hGm.mono hm le_rfl
  have hγ_m₀ : Measurable γ := hγm.mono hm le_rfl
  let X : Ω → ℝ × Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ :=
    fun ω ↦ (γ ω, W ω, G ω)
  let Y : Ω → Bool × Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin n) ℝ :=
    fun ω ↦ (c ω, B ω, A ω)
  have hXm : Measurable[mℱ] X := hγm.prodMk (hWm.prodMk hGm)
  have hYm : Measurable Y := hc.prodMk (hB.prodMk hA)
  let φ : (ℝ × Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ) ×
      (Bool × Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin n) ℝ) → ℝ :=
    fun z ↦ ‖bernoulliLoraStep z.1.1 z.1.2.1 z.2.1 z.2.2.1 z.2.2.2 z.1.2.2 - WStar‖ ^ 2
  let ψ : ℝ × Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ → ℝ :=
    fun x ↦ ‖x.2.1 - WStar‖ ^ 2 - 2 * α * (x.1 * ⟪x.2.2, x.2.1 - WStar⟫_ℝ) +
      α * (x.1 ^ 2 * ‖x.2.2‖ ^ 2)
  have hstep_m : Measurable (fun z :
      (ℝ × Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ) ×
      (Bool × Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin n) ℝ) ↦
      bernoulliLoraStep z.1.1 z.1.2.1 z.2.1 z.2.2.1 z.2.2.2 z.1.2.2 - WStar) := by
    have hm1 := (measurable_bernoulliLoraStep_uncurry (m := m) (n := n) (r := r)).comp
      (measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk
        (measurable_snd.prodMk measurable_fst.snd.snd)))
    exact measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
      ((Matrix.measurable_apply (i := i) (j := j)).comp hm1).sub measurable_const
  have hφ_sm : StronglyMeasurable φ := by
    have hcomp : φ = fun z ↦ ‖matToEucl m n
        (bernoulliLoraStep z.1.1 z.1.2.1 z.2.1 z.2.2.1 z.2.2.2 z.1.2.2 - WStar)‖ ^ 2 := by
      funext z; rw [norm_matToEucl]
    rw [hcomp]
    exact ((continuous_norm.pow 2).measurable.comp ((measurable_matToEucl m n).comp hstep_m))
      |>.stronglyMeasurable
  have hW_next : MatMemLpTwo (fun ω ↦
      bernoulliLoraStep (γ ω) (W ω) (c ω) (B ω) (A ω) (G ω)) P :=
    matMemLpTwo_bernoulliLoraStep_general hγ_m₀ hW_m₀ hW_lp hc hB hA hG_m₀ hγG_lp
  have hW_next_diff : MatMemLpTwo (fun ω ↦
      bernoulliLoraStep (γ ω) (W ω) (c ω) (B ω) (A ω) (G ω) - WStar) P := fun i j ↦
    (hW_next i j).sub (memLp_const _)
  have hint_φ : Integrable (fun ω ↦ φ (X ω, Y ω)) P := hW_next_diff.integrable_norm_sq
  have hW_diff_lp : MatMemLpTwo (fun ω ↦ W ω - WStar) P := fun i j ↦
    (hWm.mono hm le_rfl |> fun _ ↦ hW_lp i j).sub (memLp_const _)
  have hW_diff_sq : Integrable (fun ω ↦ ‖W ω - WStar‖ ^ 2) P := hW_diff_lp.integrable_norm_sq
  have hW_diff_m : Measurable (fun ω ↦ W ω - WStar) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
      ((Matrix.measurable_apply (i := i) (j := j)).comp hW_m₀).sub measurable_const
  obtain ⟨hi_inn, hi_sq⟩ := integrable_mul_of_memLp_two hγ_m₀ hW_diff_m hG_m₀ hW_diff_lp hγG_lp
  have hint_ψ : Integrable (fun ω ↦ ψ (X ω)) P :=
    (hW_diff_sq.sub (hi_inn.const_mul (2 * α))).add (hi_sq.const_mul α)
  obtain ⟨hP_Y, hmap_c, hmap_cB, hmap_cA, hmap_scal⟩ :=
    map_sketchTriple_props hc hB hA hp0 hp1 hpc hcB hcA hscal
  have hpt : ∀ x, ∫ y, φ (x, y) ∂(P.map Y) ≤ ψ x := fun x ↦ by
    have heq := integral_norm_bernoulliLoraStep_sub_sq (P := P.map Y) (γ := x.1)
      measurable_fst measurable_snd.fst measurable_snd.snd hp0 hp1 hmap_c
      hmap_cB hmap_cA hmap_scal x.2.1 x.2.2 WStar
    change ∫ y, ‖bernoulliLoraStep x.1 x.2.1 y.1 y.2.1 y.2.2 x.2.2 - WStar‖ ^ 2 ∂(P.map Y) ≤
      ‖x.2.1 - WStar‖ ^ 2 - 2 * α * (x.1 * ⟪x.2.2, x.2.1 - WStar⟫_ℝ) + α * (x.1 ^ 2 * ‖x.2.2‖ ^ 2)
    rw [heq]
    exact le_of_eq (by ring)
  have hcond_le := integral_comp_le_of_indep hm hXm hYm hind hφ_sm hint_φ hint_ψ hpt
  have hi_gap : Integrable (fun ω ↦ γ ω * (f (W ω) - f WStar)) P := by
    have hm_gap : Measurable (fun ω ↦ γ ω * (f (W ω) - f WStar)) :=
      hγ_m₀.mul ((hf_meas.comp hW_m₀).sub measurable_const)
    refine hi_inn.mono hm_gap.stronglyMeasurable.aestronglyMeasurable (ae_of_all P fun ω ↦ ?_)
    have hlow : 0 ≤ f (W ω) - f WStar := sub_nonneg.mpr (hmin (Set.mem_univ (W ω)))
    have hle_in := sub_le_inner_of_mem_subdifferential_frobenius (WStar := WStar) (hG_sub ω)
    rw [Real.norm_of_nonneg (mul_nonneg (hγ_nn ω) hlow), Real.norm_eq_abs]
    calc
      γ ω * (f (W ω) - f WStar) ≤ γ ω * ⟪G ω, W ω - WStar⟫_ℝ :=
        mul_le_mul_of_nonneg_left hle_in (hγ_nn ω)
      _ ≤ |γ ω * ⟪G ω, W ω - WStar⟫_ℝ| := le_abs_self _
  have hmono_gap : ∫ ω, γ ω * (f (W ω) - f WStar) ∂P ≤
      ∫ ω, γ ω * ⟪G ω, W ω - WStar⟫_ℝ ∂P :=
    integral_mono hi_gap hi_inn fun ω ↦
      mul_le_mul_of_nonneg_left
        (sub_le_inner_of_mem_subdifferential_frobenius (hG_sub ω)) (hγ_nn ω)
  have hi_sub : Integrable (fun ω ↦
      ‖W ω - WStar‖ ^ 2 - 2 * α * (γ ω * ⟪G ω, W ω - WStar⟫_ℝ)) P :=
    hW_diff_sq.sub (hi_inn.const_mul (2 * α))
  have hi_mul : Integrable (fun ω ↦ 2 * α * (γ ω * ⟪G ω, W ω - WStar⟫_ℝ)) P :=
    hi_inn.const_mul (2 * α)
  have hsplit : ∫ ω, ψ (X ω) ∂P = ∫ ω, ‖W ω - WStar‖ ^ 2 ∂P -
      2 * α * ∫ ω, γ ω * ⟪G ω, W ω - WStar⟫_ℝ ∂P + α * ∫ ω, (γ ω) ^ 2 * ‖G ω‖ ^ 2 ∂P := by
    simp only [ψ, X]
    rw [integral_add hi_sub (hi_sq.const_mul α), integral_sub hW_diff_sq hi_mul,
      integral_const_mul, integral_const_mul]
  rw [hsplit] at hcond_le
  have hα : 0 ≤ 2 * α := mul_nonneg zero_le_two hscal.pos.le
  linarith [mul_le_mul_of_nonneg_left hmono_gap hα]

end StepDistance

end ExpectedProjectionScalingAndStep

section NonsmoothConvergence

open scoped Matrix.Norms.Frobenius

/-- Non-smooth Bernoulli-LoRA-GD iterate sequence (`\label{alg:Bernoulli-LoRA_nonsmooth}`)
with state-dependent stepsize rule `γ : ℕ → Matrix (Fin m) (Fin n) ℝ → ℝ`. -/
def nonsmoothIter {Ω : Type*} {m n r : ℕ}
    (γ : ℕ → Matrix (Fin m) (Fin n) ℝ → ℝ) (c : ℕ → Ω → Bool)
    (B : ℕ → Ω → Matrix (Fin m) (Fin r) ℝ)
    (A : ℕ → Ω → Matrix (Fin r) (Fin n) ℝ)
    (g : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (W₀ : Matrix (Fin m) (Fin n) ℝ) : ℕ → Ω → Matrix (Fin m) (Fin n) ℝ
  | 0, _ => W₀
  | t + 1, ω =>
    let W := nonsmoothIter γ c B A g W₀ t ω
    bernoulliLoraStep (γ t W) W (c t ω) (B t ω) (A t ω) (g W)

@[simp]
theorem nonsmoothIter_zero {Ω : Type*} {m n r : ℕ}
    (γ : ℕ → Matrix (Fin m) (Fin n) ℝ → ℝ) (c : ℕ → Ω → Bool)
    (B : ℕ → Ω → Matrix (Fin m) (Fin r) ℝ)
    (A : ℕ → Ω → Matrix (Fin r) (Fin n) ℝ)
    (g : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (W₀ : Matrix (Fin m) (Fin n) ℝ) (ω : Ω) :
    nonsmoothIter γ c B A g W₀ 0 ω = W₀ :=
  rfl

@[simp]
theorem nonsmoothIter_succ {Ω : Type*} {m n r : ℕ}
    (γ : ℕ → Matrix (Fin m) (Fin n) ℝ → ℝ) (c : ℕ → Ω → Bool)
    (B : ℕ → Ω → Matrix (Fin m) (Fin r) ℝ)
    (A : ℕ → Ω → Matrix (Fin r) (Fin n) ℝ)
    (g : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (W₀ : Matrix (Fin m) (Fin n) ℝ) (t : ℕ) (ω : Ω) :
    nonsmoothIter γ c B A g W₀ (t + 1) ω =
      bernoulliLoraStep (γ t (nonsmoothIter γ c B A g W₀ t ω))
        (nonsmoothIter γ c B A g W₀ t ω) (c t ω) (B t ω) (A t ω)
        (g (nonsmoothIter γ c B A g W₀ t ω)) :=
  rfl

/-- Averaged iterate `Wbar^T = T⁻¹ • ∑ t < T, W^t` (`\label{thm:nonsmooth_convergence}`). -/
def avgIterate {Ω : Type*} {m n : ℕ}
    (W : ℕ → Ω → Matrix (Fin m) (Fin n) ℝ) (T : ℕ) (ω : Ω) :
    Matrix (Fin m) (Fin n) ℝ :=
  (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, W t ω

theorem avgIterate_def {Ω : Type*} {m n : ℕ}
    (W : ℕ → Ω → Matrix (Fin m) (Fin n) ℝ) (T : ℕ) (ω : Ω) :
    avgIterate W T ω = (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, W t ω :=
  rfl

private lemma nonsmoothIter_const_zero {Ω : Type*} {m n r : ℕ}
    (c : ℕ → Ω → Bool) (B : ℕ → Ω → Matrix (Fin m) (Fin r) ℝ)
    (A : ℕ → Ω → Matrix (Fin r) (Fin n) ℝ)
    (g : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (W₀ : Matrix (Fin m) (Fin n) ℝ) (t : ℕ) (ω : Ω) :
    nonsmoothIter (fun _ _ ↦ 0) c B A g W₀ t ω = W₀ := by
  induction t with
  | zero => rfl
  | succ t ih => simp [bernoulliLoraStep_def, ih]

private lemma avgIterate_const {Ω : Type*} {m n : ℕ} {T : ℕ} (hT : 0 < T)
    (W₀ : Matrix (Fin m) (Fin n) ℝ) (ω : Ω) :
    avgIterate (fun _ _ ↦ W₀) T ω = W₀ := by
  rw [avgIterate_def, Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hT.ne'), one_smul]

private lemma nonsmoothIter_measurable_and_memLp {Ω : Type*}
    {m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω} [IsFiniteMeasure P]
    {m n r T : ℕ} {ℱ : ℕ → MeasurableSpace Ω} (hℱ_le : ∀ t, ℱ t ≤ m₀)
    (hℱ_mono : Monotone ℱ)
    {c : ℕ → Ω → Bool} {B : ℕ → Ω → Matrix (Fin m) (Fin r) ℝ}
    {A : ℕ → Ω → Matrix (Fin r) (Fin n) ℝ}
    (hc_adapt : ∀ t < T, Measurable[ℱ (t + 1)] (c t))
    (hB_adapt : ∀ t < T, Measurable[ℱ (t + 1)] (B t))
    (hA_adapt : ∀ t < T, Measurable[ℱ (t + 1)] (A t))
    {g : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ} (hg_meas : Measurable g)
    {γ : ℕ → Matrix (Fin m) (Fin n) ℝ → ℝ} (hγ_meas : ∀ t < T, Measurable (γ t))
    (hγ_lp : ∀ t < T, ∀ W' : Ω → Matrix (Fin m) (Fin n) ℝ,
      Measurable W' → MatMemLpTwo W' P → MemLp (fun ω ↦ γ t (W' ω) * ‖g (W' ω)‖) 2 P)
    (W₀ : Matrix (Fin m) (Fin n) ℝ) :
    ∀ t ≤ T, Measurable[ℱ t] (nonsmoothIter γ c B A g W₀ t) ∧
      MatMemLpTwo (nonsmoothIter γ c B A g W₀ t) P := by
  intro t ht
  induction t with
  | zero =>
    refine ⟨measurable_const, fun i j ↦ memLp_const (W₀ i j)⟩
  | succ t ih =>
    have ht_lt : t < T := Nat.lt_of_succ_le ht
    obtain ⟨hWt_m, hWt_lp⟩ := ih ht_lt.le
    have hWt_m1 : Measurable[ℱ (t + 1)] (nonsmoothIter γ c B A g W₀ t) :=
      hWt_m.mono (hℱ_mono (Nat.le_succ t)) le_rfl
    have hWt_m₀ : Measurable (nonsmoothIter γ c B A g W₀ t) := hWt_m.mono (hℱ_le t) le_rfl
    have hstep_m : Measurable[ℱ (t + 1)] (nonsmoothIter γ c B A g W₀ (t + 1)) := by
      have hfn : nonsmoothIter γ c B A g W₀ (t + 1) = fun ω ↦
          bernoulliLoraStep (γ t (nonsmoothIter γ c B A g W₀ t ω))
            (nonsmoothIter γ c B A g W₀ t ω) (c t ω) (B t ω) (A t ω)
            (g (nonsmoothIter γ c B A g W₀ t ω)) := rfl
      rw [hfn]
      exact measurable_bernoulliLoraStep_uncurry.comp
        (((hγ_meas t ht_lt).comp hWt_m1).prodMk (hWt_m1.prodMk
          (((hc_adapt t ht_lt).prodMk ((hB_adapt t ht_lt).prodMk (hA_adapt t ht_lt))).prodMk
            (hg_meas.comp hWt_m1))))
    have hstep_lp : MatMemLpTwo (nonsmoothIter γ c B A g W₀ (t + 1)) P :=
      matMemLpTwo_bernoulliLoraStep_general
        ((hγ_meas t ht_lt).comp hWt_m₀) hWt_m₀ hWt_lp
        ((hc_adapt t ht_lt).mono (hℱ_le (t + 1)) le_rfl)
        ((hB_adapt t ht_lt).mono (hℱ_le (t + 1)) le_rfl)
        ((hA_adapt t ht_lt).mono (hℱ_le (t + 1)) le_rfl)
        (hg_meas.comp hWt_m₀) (hγ_lp t ht_lt _ hWt_m₀ hWt_lp)
    exact ⟨hstep_m, hstep_lp⟩

private lemma avgIterate_sub_integral_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {m n T : ℕ} (hT : 0 < T) {L₀ : ℝ} (hL₀ : 0 ≤ L₀)
    {f : Matrix (Fin m) (Fin n) ℝ → ℝ} (hconv : ConvexOn ℝ Set.univ f)
    (hlip : ∀ U V : Matrix (Fin m) (Fin n) ℝ, |f U - f V| ≤ L₀ * ‖U - V‖)
    (WStar : Matrix (Fin m) (Fin n) ℝ)
    {W : ℕ → Ω → Matrix (Fin m) (Fin n) ℝ} (hW_lp : ∀ t < T, MatMemLpTwo (W t) P) :
    ∫ ω, (f (avgIterate W T ω) - f WStar) ∂P ≤
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, (f (W t ω) - f WStar) ∂P := by
  have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  have havg_lp : MatMemLpTwo (avgIterate W T) P := fun i j ↦ by
    have heq : (fun ω ↦ avgIterate W T ω i j) =
        fun ω ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, W t ω i j := by
      funext ω
      rw [avgIterate_def, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply]
    rw [heq]
    exact (memLp_finsetSum (Finset.range T) fun t ht ↦
      hW_lp t (Finset.mem_range.mp ht) i j).const_mul _
  have hi_avg : Integrable (fun ω ↦ f (avgIterate W T ω) - f WStar) P :=
    (memLp_two_sub_of_lipschitz hL₀ hlip WStar havg_lp).integrable one_le_two
  have hi_t : ∀ t ∈ Finset.range T, Integrable (fun ω ↦ f (W t ω) - f WStar) P := fun t ht ↦
    (memLp_two_sub_of_lipschitz hL₀ hlip WStar
      (hW_lp t (Finset.mem_range.mp ht))).integrable one_le_two
  have hpt : ∀ ω : Ω, f (avgIterate W T ω) - f WStar ≤
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, (f (W t ω) - f WStar) := fun ω ↦ by
    have hw_sum : ∑ _t ∈ Finset.range T, (T : ℝ)⁻¹ = 1 := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀ hT_ne]
    have hj := hconv.map_sum_le (t := Finset.range T) (w := fun _ ↦ (T : ℝ)⁻¹)
      (p := fun t ↦ W t ω) (fun _ _ ↦ by positivity) hw_sum (fun _ _ ↦ Set.mem_univ _)
    rw [← Finset.smul_sum, ← avgIterate_def] at hj
    simp only [smul_eq_mul, ← Finset.mul_sum] at hj
    have hconst : f WStar = (T : ℝ)⁻¹ * ∑ _t ∈ Finset.range T, f WStar := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, inv_mul_cancel_left₀ hT_ne]
    rw [Finset.sum_sub_distrib, mul_sub, ← hconst]
    linarith
  have hi_rhs : Integrable (fun ω ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, (f (W t ω) - f WStar)) P :=
    (integrable_finsetSum (Finset.range T) hi_t).const_mul _
  have hmono := integral_mono hi_avg hi_rhs hpt
  rwa [integral_const_mul, integral_finsetSum (Finset.range T) hi_t] at hmono

private lemma sq_integral_le_integral_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : MemLp X 2 P) :
    (∫ ω, X ω ∂P) ^ 2 ≤ ∫ ω, X ω ^ 2 ∂P := by
  let μ := ∫ ω, X ω ∂P
  have hi1 : Integrable X P := hX.integrable one_le_two
  have hi2 : Integrable (fun ω ↦ X ω ^ 2) P := by
    have heq : (fun ω ↦ ‖X ω‖ ^ 2) = fun ω ↦ X ω ^ 2 := by
      funext ω; rw [Real.norm_eq_abs, sq_abs]
    simpa only [heq] using hX.integrable_norm_pow two_ne_zero
  have hnn : 0 ≤ ∫ ω, (X ω - μ) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have heq : (fun ω ↦ (X ω - μ) ^ 2) = fun ω ↦ X ω ^ 2 - 2 * μ * X ω + μ ^ 2 := by
    funext ω; ring
  have hint : ∫ ω, (X ω ^ 2 - 2 * μ * X ω + μ ^ 2) ∂P =
      ∫ ω, X ω ^ 2 ∂P - 2 * μ * ∫ ω, X ω ∂P + μ ^ 2 := by
    have h1 : ∫ ω, ((X ω ^ 2 - 2 * μ * X ω) + μ ^ 2) ∂P =
        ∫ ω, (X ω ^ 2 - 2 * μ * X ω) ∂P + ∫ _ : Ω, μ ^ 2 ∂P :=
      integral_add (hi2.sub (hi1.const_mul (2 * μ))) (integrable_const (μ ^ 2))
    have h2 : ∫ ω, (X ω ^ 2 - 2 * μ * X ω) ∂P =
        ∫ ω, X ω ^ 2 ∂P - ∫ ω, 2 * μ * X ω ∂P :=
      integral_sub hi2 (hi1.const_mul (2 * μ))
    rw [h1, h2, integral_const_mul, integral_const, probReal_univ, one_smul]
  rw [heq, hint] at hnn
  change 0 ≤ ∫ ω, X ω ^ 2 ∂P - 2 * μ * μ + μ ^ 2 at hnn
  linarith

/-- **Non-smooth Bernoulli-LoRA-GD convergence, constant stepsize**
(`\label{thm:nonsmooth_convergence}`, Part 1a): for `0 < T`, `0 < L₀`, `0 < γ`, and
`ExpectedProjectionIsScaling α`,
`𝔼[f(\bar{W}^T) - f(W^*)] ≤ ‖W₀ - W^*‖² / (2 γ α T) + γ L₀² / 2`. -/
theorem nonsmooth_convergence_const {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {P : Measure[m₀] Ω} [IsProbabilityMeasure P]
    {m n r T : ℕ} (hT : 0 < T) {α p L₀ γ : ℝ} (hL₀ : 0 < L₀) (hγ : 0 < γ)
    {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    (W₀ WStar : Matrix (Fin m) (Fin n) ℝ)
    (hmin : IsMinOn f Set.univ WStar) (hconv : ConvexOn ℝ Set.univ f)
    (hlip : ∀ U V : Matrix (Fin m) (Fin n) ℝ, |f U - f V| ≤ L₀ * ‖U - V‖)
    {g : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hg_meas : Measurable g)
    (hg_sub : ∀ U : Matrix (Fin m) (Fin n) ℝ,
      g U ∈ TauCeti.subdifferential (frobeniusPairing m n)
        (fun y ↦ (f y : EReal)) U)
    {ℱ : ℕ → MeasurableSpace Ω} (hℱ_le : ∀ t, ℱ t ≤ m₀) (hℱ_mono : Monotone ℱ)
    {c : ℕ → Ω → Bool} {B : ℕ → Ω → Matrix (Fin m) (Fin r) ℝ}
    {A : ℕ → Ω → Matrix (Fin r) (Fin n) ℝ}
    (hc_adapt : ∀ t < T, Measurable[ℱ (t + 1)] (c t))
    (hB_adapt : ∀ t < T, Measurable[ℱ (t + 1)] (B t))
    (hA_adapt : ∀ t < T, Measurable[ℱ (t + 1)] (A t))
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hpc : ∀ t < T, P.map (c t) = bernoulliBoolMeasure p hp0 hp1)
    (hcB : ∀ t < T, IndepFun (c t) (B t) P)
    (hcA : ∀ t < T, IndepFun (c t) (A t) P)
    (hscal : ∀ t < T, ExpectedProjectionIsScaling P (B t) (A t) α)
    (hind : ∀ t < T,
      Indep (MeasurableSpace.comap (fun ω ↦ (c t ω, B t ω, A t ω)) inferInstance) (ℱ t) P) :
    ∫ ω, (f (avgIterate (nonsmoothIter (fun _ _ ↦ γ) c B A g W₀) T ω) - f WStar) ∂P ≤
      ‖W₀ - WStar‖ ^ 2 / (2 * γ * α * (T : ℝ)) + γ * L₀ ^ 2 / 2 := by
  have hα : 0 < α := (hscal 0 hT).pos
  have hf_meas : Measurable f := measurable_of_lipschitz hlip
  let W := nonsmoothIter (fun _ _ ↦ γ) c B A g W₀
  have hγ_memLp : ∀ W' : Ω → Matrix (Fin m) (Fin n) ℝ,
      Measurable W' → MemLp (fun ω ↦ γ * ‖g (W' ω)‖) 2 P := fun W' hW'm ↦ by
    refine MemLp.of_bound
      (measurable_const.mul (measurable_norm_mat (hg_meas.comp hW'm))).aestronglyMeasurable
      (γ * L₀) (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg hγ.le (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_left
      (norm_le_of_mem_subdifferential_frobenius_of_lipschitz hL₀.le hlip (hg_sub (W' ω))) hγ.le
  have hWm_lp : ∀ t ≤ T, Measurable[ℱ t] (W t) ∧ MatMemLpTwo (W t) P :=
    nonsmoothIter_measurable_and_memLp hℱ_le hℱ_mono hc_adapt hB_adapt hA_adapt hg_meas
      (fun _ _ ↦ measurable_const) (fun _ _ W' hW'm _ ↦ hγ_memLp W' hW'm) W₀
  have hstep : ∀ t < T,
      2 * γ * α * ∫ ω, (f (W t ω) - f WStar) ∂P ≤
        (∫ ω, ‖W t ω - WStar‖ ^ 2 ∂P - ∫ ω, ‖W (t + 1) ω - WStar‖ ^ 2 ∂P) +
          α * γ ^ 2 * L₀ ^ 2 := fun t ht ↦ by
    have hWt_m := (hWm_lp t ht.le).1
    have hWt_lp := (hWm_lp t ht.le).2
    have hWt_m₀ : Measurable (W t) := hWt_m.mono (hℱ_le t) le_rfl
    have hγG_lp : MemLp (fun ω ↦ γ * ‖g (W t ω)‖) 2 P := hγ_memLp (W t) hWt_m₀
    have h1 := integral_norm_bernoulliLoraStep_sub_sq_filtered (hℱ_le t)
      ((hc_adapt t ht).mono (hℱ_le (t + 1)) le_rfl)
      ((hB_adapt t ht).mono (hℱ_le (t + 1)) le_rfl)
      ((hA_adapt t ht).mono (hℱ_le (t + 1)) le_rfl)
      hp0 hp1 (hpc t ht) (hcB t ht) (hcA t ht) (hscal t ht) (hind t ht) hf_meas WStar hmin
      hWt_m (hg_meas.comp hWt_m) measurable_const hWt_lp (fun _ ↦ hγ.le) hγG_lp
      (fun ω ↦ hg_sub (W t ω))
    have hi_g_sq : Integrable (fun ω ↦ γ ^ 2 * ‖g (W t ω)‖ ^ 2) P :=
      integrable_sq_mul_norm_sq hγG_lp
    have hg_sq_le : ∫ ω, γ ^ 2 * ‖g (W t ω)‖ ^ 2 ∂P ≤ γ ^ 2 * L₀ ^ 2 := by
      have hconst : γ ^ 2 * L₀ ^ 2 = ∫ _ : Ω, γ ^ 2 * L₀ ^ 2 ∂P := by
        rw [integral_const, probReal_univ, one_smul]
      rw [hconst]
      refine integral_mono hi_g_sq (integrable_const _) fun ω ↦ ?_
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
        (norm_le_of_mem_subdifferential_frobenius_of_lipschitz hL₀.le hlip (hg_sub (W t ω))) 2)
        (sq_nonneg γ)
    have hgap_eq : ∫ ω, γ * (f (W t ω) - f WStar) ∂P = γ * ∫ ω, (f (W t ω) - f WStar) ∂P :=
      integral_const_mul γ _
    rw [hgap_eq] at h1
    dsimp only [Function.comp_def] at h1
    have hW_succ : ∀ ω, bernoulliLoraStep γ (W t ω) (c t ω) (B t ω) (A t ω) (g (W t ω)) =
        W (t + 1) ω := fun _ ↦ rfl
    simp_rw [hW_succ] at h1
    nlinarith [mul_le_mul_of_nonneg_left hg_sq_le hα.le]
  have hsum : 2 * γ * α * ∑ t ∈ Finset.range T, ∫ ω, (f (W t ω) - f WStar) ∂P ≤
      ‖W₀ - WStar‖ ^ 2 + (T : ℝ) * (α * γ ^ 2 * L₀ ^ 2) := by
    rw [Finset.mul_sum]
    calc
      ∑ t ∈ Finset.range T, 2 * γ * α * ∫ ω, (f (W t ω) - f WStar) ∂P
          ≤ ∑ t ∈ Finset.range T,
              ((∫ ω, ‖W t ω - WStar‖ ^ 2 ∂P - ∫ ω, ‖W (t + 1) ω - WStar‖ ^ 2 ∂P) +
                α * γ ^ 2 * L₀ ^ 2) :=
            Finset.sum_le_sum fun t ht ↦ hstep t (Finset.mem_range.mp ht)
      _ = (∫ ω, ‖W 0 ω - WStar‖ ^ 2 ∂P - ∫ ω, ‖W T ω - WStar‖ ^ 2 ∂P) +
            (T : ℝ) * (α * γ ^ 2 * L₀ ^ 2) := by
          rw [Finset.sum_add_distrib, Finset.sum_range_sub' (fun t ↦ ∫ ω, ‖W t ω - WStar‖ ^ 2 ∂P) T,
            Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ‖W₀ - WStar‖ ^ 2 + (T : ℝ) * (α * γ ^ 2 * L₀ ^ 2) := by
          have h0 : ∫ ω, ‖W 0 ω - WStar‖ ^ 2 ∂P = ‖W₀ - WStar‖ ^ 2 := by
            simp [W, integral_const, probReal_univ]
          have hT_nn : 0 ≤ ∫ ω, ‖W T ω - WStar‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
          linarith
  have hj := avgIterate_sub_integral_le hT hL₀.le hconv hlip WStar
    (fun t ht ↦ (hWm_lp t ht.le).2)
  have hdiv : (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, (f (W t ω) - f WStar) ∂P ≤
      ‖W₀ - WStar‖ ^ 2 / (2 * γ * α * (T : ℝ)) + γ * L₀ ^ 2 / 2 := by
    rw [← le_div_iff₀' (by positivity : 0 < 2 * γ * α)] at hsum
    have hmul : (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, (f (W t ω) - f WStar) ∂P ≤
        (T : ℝ)⁻¹ * ((‖W₀ - WStar‖ ^ 2 + (T : ℝ) * (α * γ ^ 2 * L₀ ^ 2)) / (2 * γ * α)) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    refine hmul.trans_eq ?_
    have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
    field_simp [hγ.ne', hα.ne', hT_ne]
  exact hj.trans hdiv

/-- **Non-smooth Bernoulli-LoRA-GD convergence, optimal constant stepsize**
(`\label{thm:nonsmooth_convergence}`, Part 1b): with
`γ_* = √(‖W₀ - W^*‖² / (T α L₀²))` (covering both `W₀ ≠ W^*` and `W₀ = W^*`),
`𝔼[f(\bar{W}^T) - f(W^*)] ≤ ‖W₀ - W^*‖ L₀ / √(α T)`. -/
theorem nonsmooth_convergence_const_opt {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {P : Measure[m₀] Ω} [IsProbabilityMeasure P]
    {m n r T : ℕ} (hT : 0 < T) {α p L₀ : ℝ} (hL₀ : 0 < L₀)
    {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    (W₀ WStar : Matrix (Fin m) (Fin n) ℝ)
    (hmin : IsMinOn f Set.univ WStar) (hconv : ConvexOn ℝ Set.univ f)
    (hlip : ∀ U V : Matrix (Fin m) (Fin n) ℝ, |f U - f V| ≤ L₀ * ‖U - V‖)
    {g : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hg_meas : Measurable g)
    (hg_sub : ∀ U : Matrix (Fin m) (Fin n) ℝ,
      g U ∈ TauCeti.subdifferential (frobeniusPairing m n)
        (fun y ↦ (f y : EReal)) U)
    {ℱ : ℕ → MeasurableSpace Ω} (hℱ_le : ∀ t, ℱ t ≤ m₀) (hℱ_mono : Monotone ℱ)
    {c : ℕ → Ω → Bool} {B : ℕ → Ω → Matrix (Fin m) (Fin r) ℝ}
    {A : ℕ → Ω → Matrix (Fin r) (Fin n) ℝ}
    (hc_adapt : ∀ t < T, Measurable[ℱ (t + 1)] (c t))
    (hB_adapt : ∀ t < T, Measurable[ℱ (t + 1)] (B t))
    (hA_adapt : ∀ t < T, Measurable[ℱ (t + 1)] (A t))
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hpc : ∀ t < T, P.map (c t) = bernoulliBoolMeasure p hp0 hp1)
    (hcB : ∀ t < T, IndepFun (c t) (B t) P)
    (hcA : ∀ t < T, IndepFun (c t) (A t) P)
    (hscal : ∀ t < T, ExpectedProjectionIsScaling P (B t) (A t) α)
    (hind : ∀ t < T,
      Indep (MeasurableSpace.comap (fun ω ↦ (c t ω, B t ω, A t ω)) inferInstance) (ℱ t) P)
    (γ : ℝ) (hγ : γ = √(‖W₀ - WStar‖ ^ 2 / ((T : ℝ) * α * L₀ ^ 2))) :
    ∫ ω, (f (avgIterate (nonsmoothIter (fun _ _ ↦ γ) c B A g W₀) T ω) - f WStar) ∂P ≤
      ‖W₀ - WStar‖ * L₀ / √(α * (T : ℝ)) := by
  subst hγ
  have hα : 0 < α := (hscal 0 hT).pos
  rcases eq_or_ne W₀ WStar with rfl | hne
  · have hγ0 : √(‖W₀ - W₀‖ ^ 2 / ((T : ℝ) * α * L₀ ^ 2)) = 0 := by simp
    have hiter : nonsmoothIter (fun _ _ ↦ √(‖W₀ - W₀‖ ^ 2 / ((T : ℝ) * α * L₀ ^ 2))) c B A g W₀ =
        fun _ _ ↦ W₀ := by
      funext t ω; rw [hγ0]; exact nonsmoothIter_const_zero c B A g W₀ t ω
    have havg : ∀ ω, avgIterate
        (nonsmoothIter (fun _ _ ↦ √(‖W₀ - W₀‖ ^ 2 / ((T : ℝ) * α * L₀ ^ 2))) c B A g W₀)
        T ω = W₀ := fun ω ↦ by
      rw [hiter]; exact avgIterate_const hT W₀ ω
    simp_rw [havg]
    simp
  · have hR_pos : 0 < ‖W₀ - WStar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hγ_pos : 0 < √(‖W₀ - WStar‖ ^ 2 / ((T : ℝ) * α * L₀ ^ 2)) :=
      Real.sqrt_pos.mpr (by positivity)
    have hbound := nonsmooth_convergence_const hT hL₀ hγ_pos W₀ WStar hmin hconv hlip hg_meas
      hg_sub hℱ_le hℱ_mono hc_adapt hB_adapt hA_adapt hp0 hp1 hpc hcB hcA hscal hind
    refine hbound.trans_eq ?_
    have hS_pos : 0 < √(α * (T : ℝ)) := Real.sqrt_pos.mpr (by positivity)
    have hγ_eq : √(‖W₀ - WStar‖ ^ 2 / ((T : ℝ) * α * L₀ ^ 2)) =
        ‖W₀ - WStar‖ / (√(α * (T : ℝ)) * L₀) := by
      refine (sq_eq_sq₀ hγ_pos.le (by positivity)).mp ?_
      rw [Real.sq_sqrt (by positivity), div_pow, mul_pow, Real.sq_sqrt (by positivity)]
      ring
    rw [hγ_eq]
    have hS_ne : √(α * (T : ℝ)) ≠ 0 := hS_pos.ne'
    have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
    field_simp [hR_pos.ne', hL₀.ne', hα.ne', hT_ne, hS_ne]
    rw [Real.sq_sqrt (by positivity)]
    ring

/-- **Non-smooth Bernoulli-LoRA-GD convergence, adaptive Polyak stepsize**
(`\label{thm:nonsmooth_convergence}`, Part 2): with
`γ_t(W) = (f(W) - f(W^*)) / ‖g(W)‖²` (`TauCeti.polyakStepsize 1 (f WStar)`),
`𝔼[f(\bar{W}^T) - f(W^*)] ≤ ‖W₀ - W^*‖ L₀ / √(α T)`. -/
theorem nonsmooth_convergence_polyak {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {P : Measure[m₀] Ω} [IsProbabilityMeasure P]
    {m n r T : ℕ} (hT : 0 < T) {α p L₀ : ℝ} (hL₀ : 0 < L₀)
    {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    (W₀ WStar : Matrix (Fin m) (Fin n) ℝ)
    (hmin : IsMinOn f Set.univ WStar) (hconv : ConvexOn ℝ Set.univ f)
    (hlip : ∀ U V : Matrix (Fin m) (Fin n) ℝ, |f U - f V| ≤ L₀ * ‖U - V‖)
    {g : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hg_meas : Measurable g)
    (hg_sub : ∀ U : Matrix (Fin m) (Fin n) ℝ,
      g U ∈ TauCeti.subdifferential (frobeniusPairing m n)
        (fun y ↦ (f y : EReal)) U)
    {ℱ : ℕ → MeasurableSpace Ω} (hℱ_le : ∀ t, ℱ t ≤ m₀) (hℱ_mono : Monotone ℱ)
    {c : ℕ → Ω → Bool} {B : ℕ → Ω → Matrix (Fin m) (Fin r) ℝ}
    {A : ℕ → Ω → Matrix (Fin r) (Fin n) ℝ}
    (hc_adapt : ∀ t < T, Measurable[ℱ (t + 1)] (c t))
    (hB_adapt : ∀ t < T, Measurable[ℱ (t + 1)] (B t))
    (hA_adapt : ∀ t < T, Measurable[ℱ (t + 1)] (A t))
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hpc : ∀ t < T, P.map (c t) = bernoulliBoolMeasure p hp0 hp1)
    (hcB : ∀ t < T, IndepFun (c t) (B t) P)
    (hcA : ∀ t < T, IndepFun (c t) (A t) P)
    (hscal : ∀ t < T, ExpectedProjectionIsScaling P (B t) (A t) α)
    (hind : ∀ t < T,
      Indep (MeasurableSpace.comap (fun ω ↦ (c t ω, B t ω, A t ω)) inferInstance) (ℱ t) P) :
    ∫ ω, (f (avgIterate (nonsmoothIter
      (fun _ U ↦ TauCeti.polyakStepsize 1 (f WStar) f (g U) U) c B A g W₀) T ω) - f WStar) ∂P ≤
      ‖W₀ - WStar‖ * L₀ / √(α * (T : ℝ)) := by
  have hα : 0 < α := (hscal 0 hT).pos
  have hf_meas : Measurable f := measurable_of_lipschitz hlip
  let γFn : Matrix (Fin m) (Fin n) ℝ → ℝ :=
    fun U ↦ TauCeti.polyakStepsize 1 (f WStar) f (g U) U
  have hγFn_meas : Measurable γFn := by
    have heq : γFn = fun U ↦ 1 * (f U - f WStar) / ‖matToEucl m n (g U)‖ ^ 2 := by
      funext U; dsimp only [γFn]; rw [TauCeti.polyakStepsize_def, norm_matToEucl]
    rw [heq]
    exact (measurable_const.mul (hf_meas.sub measurable_const)).div
      ((continuous_norm.pow 2).measurable.comp ((measurable_matToEucl m n).comp hg_meas))
  let W := nonsmoothIter (fun _ ↦ γFn) c B A g W₀
  have hγ_lp : ∀ W' : Ω → Matrix (Fin m) (Fin n) ℝ,
      Measurable W' → MatMemLpTwo W' P → MemLp (fun ω ↦ γFn (W' ω) * ‖g (W' ω)‖) 2 P :=
    fun W' hW'm hW'lp ↦ by
      have hm : Measurable (fun ω ↦ γFn (W' ω) * ‖g (W' ω)‖) :=
        (hγFn_meas.comp hW'm).mul (measurable_norm_mat (hg_meas.comp hW'm))
      have hdiff_lp : MatMemLpTwo (fun ω ↦ W' ω - WStar) P := fun i j ↦
        (hW'lp i j).sub (memLp_const _)
      have hdom : MemLp (fun ω ↦ ‖matToEucl m n (W' ω - WStar)‖) 2 P :=
        (matMemLpTwo_iff_memLp_matToEucl.mp hdiff_lp).norm
      refine hdom.mono hm.stronglyMeasurable.aestronglyMeasurable (ae_of_all P fun ω ↦ ?_)
      have hbd := norm_polyakStepsize_mul_norm_le (hmin (Set.mem_univ (W' ω))) (hg_sub (W' ω))
      rw [Real.norm_of_nonneg hbd.1, Real.norm_of_nonneg (norm_nonneg _), norm_matToEucl]
      exact hbd.2
  have hWm_lp : ∀ t ≤ T, Measurable[ℱ t] (W t) ∧ MatMemLpTwo (W t) P :=
    nonsmoothIter_measurable_and_memLp hℱ_le hℱ_mono hc_adapt hB_adapt hA_adapt hg_meas
      (fun _ _ ↦ hγFn_meas) (fun _ _ ↦ hγ_lp) W₀
  have hstep : ∀ t < T,
      (α / L₀ ^ 2) * ∫ ω, (f (W t ω) - f WStar) ^ 2 ∂P ≤
        ∫ ω, ‖W t ω - WStar‖ ^ 2 ∂P - ∫ ω, ‖W (t + 1) ω - WStar‖ ^ 2 ∂P := fun t ht ↦ by
    have hWt_m := (hWm_lp t ht.le).1
    have hWt_lp := (hWm_lp t ht.le).2
    have hWt_m₀ : Measurable (W t) := hWt_m.mono (hℱ_le t) le_rfl
    have hγG_lp : MemLp (fun ω ↦ γFn (W t ω) * ‖g (W t ω)‖) 2 P := hγ_lp (W t) hWt_m₀ hWt_lp
    have h1 := integral_norm_bernoulliLoraStep_sub_sq_filtered (hℱ_le t)
      ((hc_adapt t ht).mono (hℱ_le (t + 1)) le_rfl)
      ((hB_adapt t ht).mono (hℱ_le (t + 1)) le_rfl)
      ((hA_adapt t ht).mono (hℱ_le (t + 1)) le_rfl)
      hp0 hp1 (hpc t ht) (hcB t ht) (hcA t ht) (hscal t ht) (hind t ht) hf_meas WStar hmin
      hWt_m (hg_meas.comp hWt_m) (hγFn_meas.comp hWt_m) hWt_lp
      (fun ω ↦ TauCeti.polyakStepsize_nonneg _ zero_le_one (hmin (Set.mem_univ (W t ω))))
      hγG_lp (fun ω ↦ hg_sub (W t ω))
    have hi_g_sq : Integrable (fun ω ↦ (γFn (W t ω)) ^ 2 * ‖g (W t ω)‖ ^ 2) P :=
      integrable_sq_mul_norm_sq hγG_lp
    have hi_gap : Integrable (fun ω ↦ γFn (W t ω) * (f (W t ω) - f WStar)) P := by
      have hm_gap : Measurable (fun ω ↦ γFn (W t ω) * (f (W t ω) - f WStar)) :=
        (hγFn_meas.comp hWt_m₀).mul ((hf_meas.comp hWt_m₀).sub measurable_const)
      have hdiff_lp : MatMemLpTwo (fun ω ↦ W t ω - WStar) P := fun i j ↦
        (hWt_lp i j).sub (memLp_const _)
      have hdom : Integrable (fun ω ↦
          ((γFn (W t ω) * ‖g (W t ω)‖) ^ 2 + ‖W t ω - WStar‖ ^ 2) / 2) P := by
        have heq : ∀ ω, (γFn (W t ω) * ‖g (W t ω)‖) ^ 2 =
            (γFn (W t ω)) ^ 2 * ‖g (W t ω)‖ ^ 2 := fun ω ↦ by ring
        simp_rw [heq]
        exact (hi_g_sq.add hdiff_lp.integrable_norm_sq).div_const 2
      refine hdom.mono' hm_gap.stronglyMeasurable.aestronglyMeasurable (ae_of_all P fun ω ↦ ?_)
      have hnn := TauCeti.polyakStepsize_nonneg (g (W t ω)) zero_le_one
        (hmin (Set.mem_univ (W t ω)))
      have hlow : 0 ≤ f (W t ω) - f WStar := sub_nonneg.mpr (hmin (Set.mem_univ (W t ω)))
      rw [Real.norm_of_nonneg (mul_nonneg hnn hlow)]
      have hprod : γFn (W t ω) * (f (W t ω) - f WStar) ≤
          (γFn (W t ω) * ‖g (W t ω)‖) * ‖W t ω - WStar‖ := by
        calc
          γFn (W t ω) * (f (W t ω) - f WStar)
              ≤ γFn (W t ω) * ⟪g (W t ω), W t ω - WStar⟫_ℝ :=
                mul_le_mul_of_nonneg_left
                  (sub_le_inner_of_mem_subdifferential_frobenius (hg_sub (W t ω))) hnn
          _ ≤ γFn (W t ω) * (‖g (W t ω)‖ * ‖W t ω - WStar‖) :=
                mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) hnn
          _ = (γFn (W t ω) * ‖g (W t ω)‖) * ‖W t ω - WStar‖ := by ring
      exact hprod.trans (by nlinarith [sq_nonneg (γFn (W t ω) * ‖g (W t ω)‖ - ‖W t ω - WStar‖)])
    have hi_f_sq : Integrable (fun ω ↦ (f (W t ω) - f WStar) ^ 2 / L₀ ^ 2) P := by
      have heq : (fun ω ↦ ‖f (W t ω) - f WStar‖ ^ 2) = fun ω ↦ (f (W t ω) - f WStar) ^ 2 := by
        funext ω; rw [Real.norm_eq_abs, sq_abs]
      have hf_sq : Integrable (fun ω ↦ (f (W t ω) - f WStar) ^ 2) P := by
        simpa only [heq] using
          (memLp_two_sub_of_lipschitz hL₀.le hlip WStar hWt_lp).integrable_norm_pow two_ne_zero
      exact hf_sq.div_const _
    have hpt_prog : ∫ ω, (f (W t ω) - f WStar) ^ 2 / L₀ ^ 2 ∂P ≤
        2 * ∫ ω, γFn (W t ω) * (f (W t ω) - f WStar) ∂P -
          ∫ ω, (γFn (W t ω)) ^ 2 * ‖g (W t ω)‖ ^ 2 ∂P := by
      rw [← integral_const_mul, ← integral_sub (hi_gap.const_mul 2) hi_g_sq]
      refine integral_mono hi_f_sq ((hi_gap.const_mul 2).sub hi_g_sq) fun ω ↦ ?_
      dsimp only [γFn]
      rw [← mul_assoc]
      exact polyakStepsize_quad_progress_le hL₀ hlip (hmin (Set.mem_univ (W t ω)))
        (hg_sub (W t ω))
    rw [integral_div] at hpt_prog
    have hmul := mul_le_mul_of_nonneg_left hpt_prog hα.le
    have halg : α * ((∫ ω, (f (W t ω) - f WStar) ^ 2 ∂P) / L₀ ^ 2) =
        (α / L₀ ^ 2) * ∫ ω, (f (W t ω) - f WStar) ^ 2 ∂P := by ring
    rw [halg] at hmul
    dsimp only [Function.comp_def] at h1
    have hW_succ : ∀ ω, bernoulliLoraStep (γFn (W t ω)) (W t ω)
        (c t ω) (B t ω) (A t ω) (g (W t ω)) = W (t + 1) ω := fun _ ↦ rfl
    simp_rw [hW_succ] at h1
    linarith
  have hsum_sq : (α / L₀ ^ 2) * ∑ t ∈ Finset.range T, ∫ ω, (f (W t ω) - f WStar) ^ 2 ∂P ≤
      ‖W₀ - WStar‖ ^ 2 := by
    rw [Finset.mul_sum]
    calc
      ∑ t ∈ Finset.range T, (α / L₀ ^ 2) * ∫ ω, (f (W t ω) - f WStar) ^ 2 ∂P
          ≤ ∑ t ∈ Finset.range T,
              (∫ ω, ‖W t ω - WStar‖ ^ 2 ∂P - ∫ ω, ‖W (t + 1) ω - WStar‖ ^ 2 ∂P) :=
            Finset.sum_le_sum fun t ht ↦ hstep t (Finset.mem_range.mp ht)
      _ = ∫ ω, ‖W 0 ω - WStar‖ ^ 2 ∂P - ∫ ω, ‖W T ω - WStar‖ ^ 2 ∂P :=
          Finset.sum_range_sub' (fun t ↦ ∫ ω, ‖W t ω - WStar‖ ^ 2 ∂P) T
      _ ≤ ‖W₀ - WStar‖ ^ 2 := by
          have h0 : ∫ ω, ‖W 0 ω - WStar‖ ^ 2 ∂P = ‖W₀ - WStar‖ ^ 2 := by
            simp [W, integral_const, probReal_univ]
          have hT_nn : 0 ≤ ∫ ω, ‖W T ω - WStar‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
          linarith
  have hj := avgIterate_sub_integral_le hT hL₀.le hconv hlip WStar
    (fun t ht ↦ (hWm_lp t ht.le).2)
  have havg_nn : 0 ≤ ∫ ω, (f (avgIterate W T ω) - f WStar) ∂P :=
    integral_nonneg fun ω ↦ sub_nonneg.mpr (hmin (Set.mem_univ _))
  have ha_sq : (∫ ω, (f (avgIterate W T ω) - f WStar) ∂P) ^ 2 ≤
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, (f (W t ω) - f WStar) ^ 2 ∂P := by
    have hsq1 : (∫ ω, (f (avgIterate W T ω) - f WStar) ∂P) ^ 2 ≤
        ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, (f (W t ω) - f WStar) ∂P) ^ 2 :=
      pow_le_pow_left₀ havg_nn hj 2
    have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.range T)
      (f := fun t ↦ ∫ ω, (f (W t ω) - f WStar) ∂P)
    rw [Finset.card_range] at hcs
    have hvar : ∑ t ∈ Finset.range T, (∫ ω, (f (W t ω) - f WStar) ∂P) ^ 2 ≤
        ∑ t ∈ Finset.range T, ∫ ω, (f (W t ω) - f WStar) ^ 2 ∂P :=
      Finset.sum_le_sum fun t ht ↦
        sq_integral_le_integral_sq (memLp_two_sub_of_lipschitz hL₀.le hlip WStar
          (hWm_lp t (Finset.mem_range.mp ht).le).2)
    have hsq2 : ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, (f (W t ω) - f WStar) ∂P) ^ 2 ≤
        (T : ℝ)⁻¹ ^ 2 *
          ((T : ℝ) * ∑ t ∈ Finset.range T, ∫ ω, (f (W t ω) - f WStar) ^ 2 ∂P) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left
        (hcs.trans (mul_le_mul_of_nonneg_left hvar (Nat.cast_nonneg T))) (sq_nonneg _)
    have heq : (T : ℝ)⁻¹ ^ 2 * ((T : ℝ) * ∑ t ∈ Finset.range T, ∫ ω, (f (W t ω) - f WStar) ^ 2 ∂P) =
        (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, (f (W t ω) - f WStar) ^ 2 ∂P := by
      have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
      field_simp [hT_ne]
    exact hsq1.trans (hsq2.trans_eq heq)
  have hsum_le : ∑ t ∈ Finset.range T, ∫ ω, (f (W t ω) - f WStar) ^ 2 ∂P ≤
      ‖W₀ - WStar‖ ^ 2 * L₀ ^ 2 / α := by
    have hcoef_pos : 0 < α / L₀ ^ 2 := div_pos hα (sq_pos_of_pos hL₀)
    have h1 := mul_le_mul_of_nonneg_left hsum_sq (inv_nonneg.mpr hcoef_pos.le)
    rw [← mul_assoc, inv_mul_cancel₀ hcoef_pos.ne', one_mul] at h1
    refine h1.trans_eq ?_
    field_simp [hα.ne', hL₀.ne']
  have hfinal_sq : (∫ ω, (f (avgIterate W T ω) - f WStar) ∂P) ^ 2 ≤
      (‖W₀ - WStar‖ * L₀ / √(α * (T : ℝ))) ^ 2 := by
    have h1 := ha_sq.trans (mul_le_mul_of_nonneg_left hsum_le (by positivity))
    refine h1.trans_eq ?_
    have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
    field_simp [hα.ne', hT_ne]
  have hrhs_nn : 0 ≤ ‖W₀ - WStar‖ * L₀ / √(α * (T : ℝ)) := by positivity
  simpa only [Real.sqrt_sq havg_nn, Real.sqrt_sq hrhs_nn] using Real.sqrt_le_sqrt hfinal_sq

end NonsmoothConvergence

end Papers.arxiv_2508_03820
