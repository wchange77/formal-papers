module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunmei Chen, Chi Ding, Xiaojing Ye,
   "Transferable Optimization Network for Cross-Domain Image Reconstruction", arXiv:2603.07831
   (v1), https://arxiv.org/abs/2603.07831. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_07831.Defs
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.FDeriv.Pi.Lp
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Vector Huber Gradient, Smoothness Bounds, and Clarke Subdifferentials (`arXiv:2603.07831v1`)

Differentiability and Lipschitz gradient estimates for the smoothed regularizer
$r_\varepsilon$ and smoothed objective $\phi_\varepsilon$, the exact Clarke subdifferential
formulas for $r$ and $\phi$, and the Erratum 1 counterexample showing that row-wise Jacobian
regularity does not yield the $\sqrt{d_1} L_{\mathbf{q}}$ Lipschitz gradient constant without
stacking.

## Main declarations

* **Vector Huber gradient**: `vectorHuberGrad`, `vectorHuber_quad_sandwich`,
  `hasFDerivAt_vectorHuber`, `hasLipschitzGrad_vectorHuber`.
* **Smoothed gradient & Lipschitz bounds**: `gradSmoothedReg`, `gradSmoothedReg_eq_split`,
  `hasFDerivAt_smoothedReg`, `gradSmoothedReg_eq_adjoint_fderiv`,
  `hasLipschitzGrad_smoothedReg_stacked`, `hasLipschitzGrad_smoothedObj_stacked`,
  `hasLipschitzGrad_smoothedReg_row`, `hasLipschitzGrad_smoothedObj_row`.
* **Erratum 1 witness**: `not_lipschitz_gradSmoothedReg_sqrt_of_row`.
* **Clarke subdifferentials**: `hasStrictFDerivAt_of_hasRowwiseLipschitzJac`,
  `clarkeGradSubdiff_groupL21_eq`, `clarkeGradSubdiff_lowerObj_eq`.

## Source correspondence

* `paper.tex` Section `4.2`, Eq. `(4.12)` (`\label{eq:r_subdiff}`): `clarkeGradSubdiff_groupL21_eq`.
* `paper.tex` Section `4.2`, Lemma `4.4` (`\label{lemma1}`): `hasLipschitzGrad_smoothedReg_stacked`,
  `hasLipschitzGrad_smoothedObj_stacked` (stacked `(A2)`), `hasLipschitzGrad_smoothedReg_row`,
  `hasLipschitzGrad_smoothedObj_row` (repaired row-wise `(A2)`), and
  `not_lipschitz_gradSmoothedReg_sqrt_of_row` (Erratum 1).
* `paper.tex` Section `4.2`, Eq. `(4.33)` (`\label{eq:phi_subdiff}`):
  `clarkeGradSubdiff_lowerObj_eq`.
* `paper.tex` Section `4.2`, Eq. `(4.34)` (`\label{eq:d_r_epsj}`): `gradSmoothedReg_eq_split`.
-/

public section

noncomputable section

open Filter Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2603_07831

/-! ### 1. Vector Huber Gradient -/

section VectorHuberGrad

variable {H₂ : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

/-- Gradient of the vector Huber smoothing `vectorHuber ε`, given by projecting `ε⁻¹ • u` onto
the closed unit ball `Metric.closedBall 0 1`. -/
def vectorHuberGrad (ε : ℝ) (u : H₂) : H₂ :=
  TauCeti.projClosedBall (0 : H₂) 1 (ε⁻¹ • u)

/-- Definitional unfolding of `vectorHuberGrad`. -/
theorem vectorHuberGrad_def (ε : ℝ) (u : H₂) :
    vectorHuberGrad ε u = TauCeti.projClosedBall (0 : H₂) 1 (ε⁻¹ • u) := by
  unfold vectorHuberGrad; rfl

/-- Evaluation of `vectorHuberGrad` in the quadratic regime `‖u‖ ≤ ε`. -/
@[simp, grind =]
theorem vectorHuberGrad_of_norm_le {ε : ℝ} (hε : 0 < ε) {u : H₂} (h : ‖u‖ ≤ ε) :
    vectorHuberGrad ε u = ε⁻¹ • u := by
  rw [vectorHuberGrad_def]
  refine TauCeti.projClosedBall_of_norm_sub_le ?_
  rw [sub_zero, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hε.le), inv_mul_le_iff₀ hε, mul_one]
  exact h

/-- Evaluation of `vectorHuberGrad` in the linear regime `ε < ‖u‖`. -/
@[simp, grind =]
theorem vectorHuberGrad_of_lt_norm {ε : ℝ} (hε : 0 < ε) {u : H₂} (h : ε < ‖u‖) :
    vectorHuberGrad ε u = ‖u‖⁻¹ • u := by
  have hun : 0 < ‖u‖ := hε.trans h
  rw [vectorHuberGrad_def, TauCeti.projClosedBall_of_lt_norm_sub ?_]
  · rw [sub_zero, zero_add, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hε.le), smul_smul]
    congr 1; field_simp [hε.ne', hun.ne']
  · rw [sub_zero, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hε.le), lt_inv_mul_iff₀ hε, mul_one]
    exact h

/-- The vector Huber gradient always has norm at most `1`. -/
theorem norm_vectorHuberGrad_le_one (ε : ℝ) (u : H₂) : ‖vectorHuberGrad ε u‖ ≤ 1 := by
  rw [vectorHuberGrad_def]
  have h := TauCeti.norm_projClosedBall_sub_le (c := (0 : H₂)) zero_le_one (ε⁻¹ • u)
  rwa [sub_zero] at h

/-- For `ε > 0`, `vectorHuberGrad ε` is globally `ε⁻¹`-Lipschitz. -/
theorem norm_vectorHuberGrad_sub_le {ε : ℝ} (hε : 0 < ε) (u v : H₂) :
    ‖vectorHuberGrad ε u - vectorHuberGrad ε v‖ ≤ ε⁻¹ * ‖u - v‖ := by
  rw [vectorHuberGrad_def, vectorHuberGrad_def]
  calc ‖TauCeti.projClosedBall (0 : H₂) 1 (ε⁻¹ • u) - TauCeti.projClosedBall (0 : H₂) 1 (ε⁻¹ • v)‖
      ≤ ‖ε⁻¹ • u - ε⁻¹ • v‖ :=
        TauCeti.norm_projClosedBall_sub_projClosedBall_le 0 zero_le_one _ _
    _ = ε⁻¹ * ‖u - v‖ := by
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hε.le)]

/-- Quadratic first-order sandwich for `vectorHuber ε`:
`0 ≤ vectorHuber ε y - vectorHuber ε u - ⟪vectorHuberGrad ε u, y - u⟫ ≤ (2 * ε)⁻¹ * ‖y - u‖ ^ 2`.
-/
theorem vectorHuber_quad_sandwich {ε : ℝ} (hε : 0 < ε) (u y : H₂) :
    0 ≤ vectorHuber ε y - vectorHuber ε u - ⟪vectorHuberGrad ε u, y - u⟫ ∧
      vectorHuber ε y - vectorHuber ε u - ⟪vectorHuberGrad ε u, y - u⟫ ≤
        (2 * ε)⁻¹ * ‖y - u‖ ^ 2 := by
  have hnorm_sq : ‖y - u‖ ^ 2 = ‖y‖ ^ 2 - 2 * ⟪u, y⟫ + ‖u‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm]
  have hcs : ⟪u, y⟫ ≤ ‖u‖ * ‖y‖ := real_inner_le_norm u y
  by_cases hu : ‖u‖ ≤ ε <;> by_cases hy : ‖y‖ ≤ ε
  · rw [vectorHuber_of_norm_le hy, vectorHuber_of_norm_le hu, vectorHuberGrad_of_norm_le hε hu,
      real_inner_smul_left, inner_sub_right, real_inner_self_eq_norm_sq]
    have hid : ‖y‖ ^ 2 / (2 * ε) - ‖u‖ ^ 2 / (2 * ε) - ε⁻¹ * (⟪u, y⟫ - ‖u‖ ^ 2) =
        (2 * ε)⁻¹ * ‖y - u‖ ^ 2 := by
      rw [hnorm_sq]; field_simp [hε.ne']; ring
    rw [hid]; exact ⟨by positivity, le_rfl⟩
  · have hylt : ε < ‖y‖ := not_le.1 hy
    rw [vectorHuber_of_lt_norm hylt, vectorHuber_of_norm_le hu, vectorHuberGrad_of_norm_le hε hu,
      real_inner_smul_left, inner_sub_right, real_inner_self_eq_norm_sq]
    have hmul : ε⁻¹ * ⟪u, y⟫ ≤ ε⁻¹ * (‖u‖ * ‖y‖) :=
      mul_le_mul_of_nonneg_left hcs (inv_nonneg.2 hε.le)
    have hlow_id : ‖y‖ - ε / 2 - ‖u‖ ^ 2 / (2 * ε) - ε⁻¹ * (‖u‖ * ‖y‖ - ‖u‖ ^ 2) =
        (2 * (ε - ‖u‖) * (‖y‖ - ε) + (ε - ‖u‖) ^ 2) / (2 * ε) := by field_simp [hε.ne']; ring
    have hpos1 : 0 ≤ (2 * (ε - ‖u‖) * (‖y‖ - ε) + (ε - ‖u‖) ^ 2) / (2 * ε) :=
      div_nonneg (by nlinarith [hu, hylt]) (by positivity)
    have hupp_id : (2 * ε)⁻¹ * ‖y - u‖ ^ 2 -
        (‖y‖ - ε / 2 - ‖u‖ ^ 2 / (2 * ε) - ε⁻¹ * (⟪u, y⟫ - ‖u‖ ^ 2)) =
        (‖y‖ - ε) ^ 2 / (2 * ε) := by rw [hnorm_sq]; field_simp [hε.ne']; ring
    have hpos2 : 0 ≤ (‖y‖ - ε) ^ 2 / (2 * ε) := by positivity
    exact ⟨by linarith, by linarith⟩
  · have hult : ε < ‖u‖ := not_le.1 hu
    have hun : 0 < ‖u‖ := hε.trans hult
    rw [vectorHuber_of_norm_le hy, vectorHuber_of_lt_norm hult, vectorHuberGrad_of_lt_norm hε hult,
      real_inner_smul_left, inner_sub_right, real_inner_self_eq_norm_sq]
    have hmul1 : ‖u‖⁻¹ * ⟪u, y⟫ ≤ ‖u‖⁻¹ * (‖u‖ * ‖y‖) :=
      mul_le_mul_of_nonneg_left hcs (inv_nonneg.2 hun.le)
    have hlow_id : ‖y‖ ^ 2 / (2 * ε) - (‖u‖ - ε / 2) - ‖u‖⁻¹ * (‖u‖ * ‖y‖ - ‖u‖ ^ 2) =
        (‖y‖ - ε) ^ 2 / (2 * ε) := by field_simp [hε.ne', hun.ne']; ring
    have hpos1 : 0 ≤ (‖y‖ - ε) ^ 2 / (2 * ε) := by positivity
    have hmul2 : (‖u‖⁻¹ - ε⁻¹) * (‖u‖ * ‖y‖) ≤ (‖u‖⁻¹ - ε⁻¹) * ⟪u, y⟫ :=
      mul_le_mul_of_nonpos_left hcs (sub_nonpos.2 (inv_anti₀ hε hult.le))
    have hupp_id : (2 * ε)⁻¹ * ‖y - u‖ ^ 2 -
        (‖y‖ ^ 2 / (2 * ε) - (‖u‖ - ε / 2) - ‖u‖⁻¹ * (⟪u, y⟫ - ‖u‖ ^ 2)) =
        (‖u‖ ^ 2 - ε ^ 2) / (2 * ε) + (‖u‖⁻¹ - ε⁻¹) * ⟪u, y⟫ := by
      rw [hnorm_sq]; field_simp [hε.ne', hun.ne']; ring
    have hupp_rhs : (‖u‖ ^ 2 - ε ^ 2) / (2 * ε) + (‖u‖⁻¹ - ε⁻¹) * (‖u‖ * ‖y‖) =
        (‖u‖ - ε) * (‖u‖ + ε - 2 * ‖y‖) / (2 * ε) := by field_simp [hε.ne', hun.ne']; ring
    have hpos2 : 0 ≤ (‖u‖ - ε) * (‖u‖ + ε - 2 * ‖y‖) / (2 * ε) :=
      div_nonneg (mul_nonneg (sub_nonneg.2 hult.le) (by linarith)) (by positivity)
    exact ⟨by linarith, by linarith⟩
  · have hult : ε < ‖u‖ := not_le.1 hu
    have hylt : ε < ‖y‖ := not_le.1 hy
    have hun : 0 < ‖u‖ := hε.trans hult
    rw [vectorHuber_of_lt_norm hylt, vectorHuber_of_lt_norm hult,
      vectorHuberGrad_of_lt_norm hε hult, real_inner_smul_left, inner_sub_right,
      real_inner_self_eq_norm_sq]
    have hmul1 : ‖u‖⁻¹ * ⟪u, y⟫ ≤ ‖u‖⁻¹ * (‖u‖ * ‖y‖) :=
      mul_le_mul_of_nonneg_left hcs (inv_nonneg.2 hun.le)
    have hlow_id : ‖y‖ - ε / 2 - (‖u‖ - ε / 2) - ‖u‖⁻¹ * (‖u‖ * ‖y‖ - ‖u‖ ^ 2) = 0 := by
      field_simp [hun.ne']; ring
    have hmul2 : (‖u‖⁻¹ - ε⁻¹) * (‖u‖ * ‖y‖) ≤ (‖u‖⁻¹ - ε⁻¹) * ⟪u, y⟫ :=
      mul_le_mul_of_nonpos_left hcs (sub_nonpos.2 (inv_anti₀ hε hult.le))
    have hupp_id : (2 * ε)⁻¹ * ‖y - u‖ ^ 2 -
        (‖y‖ - ε / 2 - (‖u‖ - ε / 2) - ‖u‖⁻¹ * (⟪u, y⟫ - ‖u‖ ^ 2)) =
        (‖y‖ ^ 2 + ‖u‖ ^ 2) / (2 * ε) - ‖y‖ + (‖u‖⁻¹ - ε⁻¹) * ⟪u, y⟫ := by
      rw [hnorm_sq]; field_simp [hε.ne', hun.ne']; ring
    have hupp_rhs : (‖y‖ ^ 2 + ‖u‖ ^ 2) / (2 * ε) - ‖y‖ + (‖u‖⁻¹ - ε⁻¹) * (‖u‖ * ‖y‖) =
        (‖y‖ - ‖u‖) ^ 2 / (2 * ε) := by field_simp [hε.ne', hun.ne']; ring
    have hpos2 : 0 ≤ (‖y‖ - ‖u‖) ^ 2 / (2 * ε) := by positivity
    exact ⟨by linarith, by linarith⟩

/-- Fréchet differentiability of `vectorHuber ε` at every `u : H₂` with gradient
`vectorHuberGrad ε u`. -/
theorem hasFDerivAt_vectorHuber {ε : ℝ} (hε : 0 < ε) (u : H₂) :
    HasFDerivAt (vectorHuber ε) (innerSL ℝ (vectorHuberGrad ε u)) u := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.isLittleO_iff.2 fun c hc ↦ ?_
  filter_upwards [Metric.ball_mem_nhds (0 : H₂) (mul_pos (by positivity : 0 < 2 * ε) hc)]
    with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hs := vectorHuber_quad_sandwich hε u (u + h)
  rw [add_sub_cancel_left] at hs
  have hnorm : ‖vectorHuber ε (u + h) - vectorHuber ε u -
      (innerSL ℝ (vectorHuberGrad ε u)) h‖ ≤ (2 * ε)⁻¹ * ‖h‖ ^ 2 := by
    simp only [innerSL_apply_apply]; rw [Real.norm_of_nonneg hs.1]; exact hs.2
  refine hnorm.trans ?_
  rw [sq, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg h)
  rw [inv_mul_le_iff₀ (by positivity : 0 < 2 * ε)]
  nlinarith

/-- For `ε > 0`, `vectorHuber ε` has `ε⁻¹`-Lipschitz gradient `vectorHuberGrad ε`. -/
theorem hasLipschitzGrad_vectorHuber {ε : ℝ} (hε : 0 < ε) :
    TauCeti.HasLipschitzGrad ε⁻¹ (vectorHuber (H₂ := H₂) ε) (vectorHuberGrad ε) :=
  ⟨inv_nonneg.2 hε.le, hasFDerivAt_vectorHuber hε, norm_vectorHuberGrad_sub_le hε⟩

end VectorHuberGrad

/-! ### 2. Smoothed Regularizer Gradient and Lemma 1 -/

section SmoothedRegGrad

private lemma hasLipschitzGrad_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L₁ L₂ : ℝ} {f₁ f₂ : E → ℝ} {g₁ g₂ : E → E}
    (h₁ : TauCeti.HasLipschitzGrad L₁ f₁ g₁) (h₂ : TauCeti.HasLipschitzGrad L₂ f₂ g₂) :
    TauCeti.HasLipschitzGrad (L₁ + L₂) (fun x ↦ f₁ x + f₂ x) (fun x ↦ g₁ x + g₂ x) := by
  refine ⟨add_nonneg h₁.nonneg h₂.nonneg, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hfd := (h₁.hasFDerivAt x).fun_add (h₂.hasFDerivAt x); rwa [map_add]
  · calc ‖(g₁ x + g₂ x) - (g₁ y + g₂ y)‖ = ‖(g₁ x - g₁ y) + (g₂ x - g₂ y)‖ := by congr 1; abel
      _ ≤ ‖g₁ x - g₁ y‖ + ‖g₂ x - g₂ y‖ := norm_add_le _ _
      _ ≤ L₁ * ‖x - y‖ + L₂ * ‖x - y‖ := add_le_add (h₁.lipschitz x y) (h₂.lipschitz x y)
      _ = (L₁ + L₂) * ‖x - y‖ := by ring

private lemma innerSL_comp_eq_adjoint {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (T : E →L[ℝ] F) (u : F) :
    (innerSL ℝ u).comp T = innerSL ℝ (ContinuousLinearMap.adjoint T u) := by
  ext h; simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    ContinuousLinearMap.adjoint_inner_left]

variable {H H₂ : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- Gradient $\nabla r_\varepsilon(\mathbf{x})$ of the smoothed $(2,1)$-norm regularizer:
$\sum_{k=1}^{d_1} (D\mathbf{q}_k(\mathbf{x}))^*
\nabla \mathrm{huber}_\varepsilon(\mathbf{q}_k(\mathbf{x}))$. -/
def gradSmoothedReg {d₁ : ℕ} (q : H → PiLp 2 (fun _ : Fin d₁ ↦ H₂)) (ε : ℝ) (x : H) : H :=
  ∑ k : Fin d₁, ContinuousLinearMap.adjoint (fderiv ℝ (fun z ↦ q z k) x) (vectorHuberGrad ε (q x k))

/-- Definitional unfolding of `gradSmoothedReg`. -/
theorem gradSmoothedReg_def {d₁ : ℕ} (q : H → PiLp 2 (fun _ : Fin d₁ ↦ H₂))
    (ε : ℝ) (x : H) :
    gradSmoothedReg q ε x =
      ∑ k : Fin d₁, ContinuousLinearMap.adjoint (fderiv ℝ (fun z ↦ q z k) x)
        (vectorHuberGrad ε (q x k)) := by
  unfold gradSmoothedReg; rfl

/-- Evaluation formula for `gradSmoothedReg`. -/
@[simp, grind =]
theorem gradSmoothedReg_apply {d₁ : ℕ} (q : H → PiLp 2 (fun _ : Fin d₁ ↦ H₂))
    (ε : ℝ) (x : H) :
    gradSmoothedReg q ε x =
      ∑ k : Fin d₁, ContinuousLinearMap.adjoint (fderiv ℝ (fun z ↦ q z k) x)
        (vectorHuberGrad ε (q x k)) := by
  unfold gradSmoothedReg; rfl

/-- Explicit `activeSetZero` / `activeSetPos` decomposition of `gradSmoothedReg`. -/
theorem gradSmoothedReg_eq_split {d₁ : ℕ} (q : H → PiLp 2 (fun _ : Fin d₁ ↦ H₂))
    {ε : ℝ} (hε : 0 < ε) (x : H) :
    gradSmoothedReg q ε x =
      (∑ k ∈ activeSetZero q ε x,
        ContinuousLinearMap.adjoint (fderiv ℝ (fun z ↦ q z k) x) (ε⁻¹ • q x k)) +
      (∑ k ∈ activeSetPos q ε x,
        ContinuousLinearMap.adjoint (fderiv ℝ (fun z ↦ q z k) x) (‖q x k‖⁻¹ • q x k)) := by
  classical
  rw [gradSmoothedReg_def, ← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
    (p := fun k ↦ ‖q x k‖ ≤ ε)]
  have h1 : ∑ k ∈ Finset.univ with ‖q x k‖ ≤ ε,
      ContinuousLinearMap.adjoint (fderiv ℝ (fun z ↦ q z k) x) (vectorHuberGrad ε (q x k)) =
      ∑ k ∈ activeSetZero q ε x,
        ContinuousLinearMap.adjoint (fderiv ℝ (fun z ↦ q z k) x) (ε⁻¹ • q x k) :=
    Finset.sum_congr (by ext k; simp) fun k hk ↦ by
      rw [vectorHuberGrad_of_norm_le hε (mem_activeSetZero_iff.1 hk)]
  have h2 : ∑ k ∈ Finset.univ with ¬‖q x k‖ ≤ ε,
      ContinuousLinearMap.adjoint (fderiv ℝ (fun z ↦ q z k) x) (vectorHuberGrad ε (q x k)) =
      ∑ k ∈ activeSetPos q ε x,
        ContinuousLinearMap.adjoint (fderiv ℝ (fun z ↦ q z k) x) (‖q x k‖⁻¹ • q x k) :=
    Finset.sum_congr (by ext k; simp [not_le]) fun k hk ↦ by
      rw [vectorHuberGrad_of_lt_norm hε (mem_activeSetPos_iff.1 hk)]
  rw [h1, h2]

/-- Fréchet differentiability of `smoothedReg q ε` at `x` with gradient `gradSmoothedReg q ε x`
when every component `q_k` is Fréchet differentiable at `x`. -/
theorem hasFDerivAt_smoothedReg {d₁ : ℕ} {q : H → PiLp 2 (fun _ : Fin d₁ ↦ H₂)}
    {ε : ℝ} (hε : 0 < ε) {x : H} (hq : ∀ k : Fin d₁, DifferentiableAt ℝ (fun z ↦ q z k) x) :
    HasFDerivAt (smoothedReg q ε) (innerSL ℝ (gradSmoothedReg q ε x)) x := by
  have hfun : smoothedReg q ε = fun z ↦ ∑ k : Fin d₁, vectorHuber ε (q z k) :=
    funext fun z ↦ smoothedReg_def q ε z
  rw [hfun]
  have hsum : HasFDerivAt (fun z ↦ ∑ k : Fin d₁, vectorHuber ε (q z k))
      (∑ k : Fin d₁, innerSL ℝ (ContinuousLinearMap.adjoint (fderiv ℝ (fun z ↦ q z k) x)
        (vectorHuberGrad ε (q x k)))) x := by
    refine HasFDerivAt.fun_sum fun k _ ↦ ?_
    have hcomp := (hasFDerivAt_vectorHuber hε (q x k)).comp x (hq k).hasFDerivAt
    rwa [innerSL_comp_eq_adjoint] at hcomp
  refine hsum.congr_fderiv ?_
  rw [gradSmoothedReg_def, map_sum]

/-- Equivalence between `gradSmoothedReg q ε x` and the adjoint of the stacked Jacobian
`fderiv ℝ q x` applied to `WithLp.toLp 2 (fun k ↦ vectorHuberGrad ε (q x k))`. -/
theorem gradSmoothedReg_eq_adjoint_fderiv {d₁ : ℕ} {q : H → PiLp 2 (fun _ : Fin d₁ ↦ H₂)}
    (ε : ℝ) {x : H} (hq : DifferentiableAt ℝ q x) :
    gradSmoothedReg q ε x =
      ContinuousLinearMap.adjoint (fderiv ℝ q x)
        (WithLp.toLp 2 (fun k ↦ vectorHuberGrad ε (q x k))) := by
  refine ext_inner_right ℝ fun h ↦ ?_
  rw [gradSmoothedReg_def, sum_inner, ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, hq.fderiv_piLp_apply k h, real_inner_comm]

/-- Stacked Jacobian Lipschitz gradient bound for `smoothedReg q ε`: under
`HasStackedLipschitzJac L_q M q`, `gradSmoothedReg q ε` is `(Real.sqrt d₁ * L_q + M ^ 2 / ε)`-
Lipschitz. -/
theorem hasLipschitzGrad_smoothedReg_stacked {d₁ : ℕ} {L_q M : ℝ}
    {q : H → PiLp 2 (fun _ : Fin d₁ ↦ H₂)} (hq : HasStackedLipschitzJac L_q M q)
    {ε : ℝ} (hε : 0 < ε) :
    TauCeti.HasLipschitzGrad (Real.sqrt d₁ * L_q + M ^ 2 / ε)
      (smoothedReg q ε) (gradSmoothedReg q ε) := by
  have hrow := hq.hasRowwiseLipschitzJac
  rw [hasStackedLipschitzJac_iff] at hq
  rw [hasRowwiseLipschitzJac_iff] at hrow
  rcases hq with ⟨hLq, hM, hdiff, hlip, hbd⟩
  rcases hrow with ⟨_, _, hrow_k⟩
  refine ⟨by positivity, fun x ↦ hasFDerivAt_smoothedReg hε fun k ↦ (hrow_k k).1 x, fun x y ↦ ?_⟩
  let v : H → PiLp 2 (fun _ : Fin d₁ ↦ H₂) := fun z ↦
    WithLp.toLp 2 (fun k ↦ vectorHuberGrad ε (q z k))
  rw [gradSmoothedReg_eq_adjoint_fderiv ε (hdiff x),
    gradSmoothedReg_eq_adjoint_fderiv ε (hdiff y)]
  have hsplit : ContinuousLinearMap.adjoint (fderiv ℝ q x) (v x) -
      ContinuousLinearMap.adjoint (fderiv ℝ q y) (v y) =
      ContinuousLinearMap.adjoint (fderiv ℝ q x - fderiv ℝ q y) (v x) +
      ContinuousLinearMap.adjoint (fderiv ℝ q y) (v x - v y) := by
    rw [map_sub, sub_apply, map_sub]; abel
  have hv_norm : ‖v x‖ ≤ Real.sqrt d₁ := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [PiLp.norm_sq_eq_of_L2]
    calc ∑ k : Fin d₁, ‖v x k‖ ^ 2
        ≤ ∑ _k : Fin d₁, (1 : ℝ) ^ 2 := Finset.sum_le_sum fun k _ ↦ by
          have hk : ‖v x k‖ ≤ 1 := norm_vectorHuberGrad_le_one ε (q x k)
          nlinarith [norm_nonneg (v x k)]
      _ = d₁ := by simp
  have hq_diff : ‖q x - q y‖ ≤ M * ‖x - y‖ :=
    convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hdiff z)
      (fun z _ ↦ hbd z) (mem_univ y) (mem_univ x)
  have hv_diff : ‖v x - v y‖ ≤ ε⁻¹ * (M * ‖x - y‖) := by
    have hsq : ‖v x - v y‖ ^ 2 ≤ (ε⁻¹ * ‖q x - q y‖) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      calc ∑ k : Fin d₁, ‖(v x - v y) k‖ ^ 2
          ≤ ∑ k : Fin d₁, (ε⁻¹ * ‖q x k - q y k‖) ^ 2 := Finset.sum_le_sum fun k _ ↦
            pow_le_pow_left₀ (norm_nonneg _) (norm_vectorHuberGrad_sub_le hε (q x k) (q y k)) 2
        _ = (ε⁻¹) ^ 2 * ∑ k : Fin d₁, ‖q x k - q y k‖ ^ 2 := by simp_rw [mul_pow, ← Finset.mul_sum]
        _ = (ε⁻¹ * ‖q x - q y‖) ^ 2 := by
            have hq_sq : ‖q x - q y‖ ^ 2 = ∑ k : Fin d₁, ‖q x k - q y k‖ ^ 2 := by
              rw [PiLp.norm_sq_eq_of_L2]; rfl
            rw [← hq_sq, mul_pow]
    have h1 : ‖v x - v y‖ ≤ ε⁻¹ * ‖q x - q y‖ := by
      nlinarith [norm_nonneg (v x - v y), mul_nonneg (inv_nonneg.2 hε.le) (norm_nonneg (q x - q y))]
    exact h1.trans (mul_le_mul_of_nonneg_left hq_diff (inv_nonneg.2 hε.le))
  have hterm1 : ‖ContinuousLinearMap.adjoint (fderiv ℝ q x - fderiv ℝ q y) (v x)‖ ≤
      Real.sqrt d₁ * L_q * ‖x - y‖ :=
    ((ContinuousLinearMap.le_opNorm _ _).trans_eq (by rw [ContinuousLinearMap.adjoint.norm_map])
      ).trans ((mul_le_mul (hlip x y) hv_norm (norm_nonneg _)
        (mul_nonneg hLq (norm_nonneg _))).trans_eq (by ring))
  have hterm2 : ‖ContinuousLinearMap.adjoint (fderiv ℝ q y) (v x - v y)‖ ≤
      (M ^ 2 / ε) * ‖x - y‖ :=
    ((ContinuousLinearMap.le_opNorm _ _).trans_eq (by rw [ContinuousLinearMap.adjoint.norm_map])
      ).trans ((mul_le_mul (hbd y) hv_diff (norm_nonneg _) hM.le).trans_eq
        (by rw [div_eq_mul_inv]; ring))
  rw [hsplit]
  exact (norm_add_le _ _).trans ((add_le_add hterm1 hterm2).trans_eq (by ring))

/-- Stacked Jacobian Lipschitz gradient bound for `smoothedObj f q ε`. -/
theorem hasLipschitzGrad_smoothedObj_stacked {d₁ : ℕ} {L_f L_q M : ℝ} {f : H → ℝ} {grad_f : H → H}
    {q : H → PiLp 2 (fun _ : Fin d₁ ↦ H₂)}
    (hf : TauCeti.HasLipschitzGrad L_f f grad_f) (hq : HasStackedLipschitzJac L_q M q)
    {ε : ℝ} (hε : 0 < ε) :
    TauCeti.HasLipschitzGrad (L_f + Real.sqrt d₁ * L_q + M ^ 2 / ε)
      (smoothedObj f q ε) (fun x ↦ grad_f x + gradSmoothedReg q ε x) := by
  have hobj : smoothedObj f q ε = fun x ↦ f x + smoothedReg q ε x :=
    funext fun x ↦ smoothedObj_def f q ε x
  rw [hobj, add_assoc]
  exact hasLipschitzGrad_add hf (hasLipschitzGrad_smoothedReg_stacked hq hε)

/-- Repaired row-wise Lipschitz gradient bound for `smoothedReg q ε` under
`HasRowwiseLipschitzJac L_q M q`. -/
theorem hasLipschitzGrad_smoothedReg_row {d₁ : ℕ} {L_q M : ℝ}
    {q : H → PiLp 2 (fun _ : Fin d₁ ↦ H₂)} (hq : HasRowwiseLipschitzJac L_q M q)
    {ε : ℝ} (hε : 0 < ε) :
    TauCeti.HasLipschitzGrad ((d₁ : ℝ) * L_q + (d₁ : ℝ) * M ^ 2 / ε)
      (smoothedReg q ε) (gradSmoothedReg q ε) := by
  rw [hasRowwiseLipschitzJac_iff] at hq
  rcases hq with ⟨hLq, hM, hrow⟩
  refine ⟨by positivity, fun x ↦ hasFDerivAt_smoothedReg hε fun k ↦ (hrow k).1 x, fun x y ↦ ?_⟩
  rw [gradSmoothedReg_def, gradSmoothedReg_def, ← Finset.sum_sub_distrib]
  have hk_bound : ∀ k : Fin d₁,
      ‖ContinuousLinearMap.adjoint (fderiv ℝ (fun z ↦ q z k) x) (vectorHuberGrad ε (q x k)) -
        ContinuousLinearMap.adjoint (fderiv ℝ (fun z ↦ q z k) y) (vectorHuberGrad ε (q y k))‖ ≤
        (L_q + M ^ 2 / ε) * ‖x - y‖ := fun k ↦ by
    rcases hrow k with ⟨hdiff_k, hlip_k, hbd_k⟩
    let Dqx := fderiv ℝ (fun z ↦ q z k) x
    let Dqy := fderiv ℝ (fun z ↦ q z k) y
    let vx := vectorHuberGrad ε (q x k)
    let vy := vectorHuberGrad ε (q y k)
    have hsplit : ContinuousLinearMap.adjoint Dqx vx - ContinuousLinearMap.adjoint Dqy vy =
        ContinuousLinearMap.adjoint (Dqx - Dqy) vx +
        ContinuousLinearMap.adjoint Dqy (vx - vy) := by
      rw [map_sub, sub_apply, map_sub]; abel
    have hq_diff : ‖q x k - q y k‖ ≤ M * ‖x - y‖ :=
      convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hdiff_k z)
        (fun z _ ↦ hbd_k z) (mem_univ y) (mem_univ x)
    have hv_diff : ‖vx - vy‖ ≤ ε⁻¹ * (M * ‖x - y‖) :=
      (norm_vectorHuberGrad_sub_le hε (q x k) (q y k)).trans
        (mul_le_mul_of_nonneg_left hq_diff (inv_nonneg.2 hε.le))
    have h1 : ‖ContinuousLinearMap.adjoint (Dqx - Dqy) vx‖ ≤ L_q * ‖x - y‖ :=
      ((ContinuousLinearMap.le_opNorm _ _).trans_eq (by rw [ContinuousLinearMap.adjoint.norm_map])
        ).trans ((mul_le_mul (hlip_k x y) (norm_vectorHuberGrad_le_one ε (q x k))
          (norm_nonneg _) (mul_nonneg hLq (norm_nonneg _))).trans_eq (mul_one _))
    have h2 : ‖ContinuousLinearMap.adjoint Dqy (vx - vy)‖ ≤ (M ^ 2 / ε) * ‖x - y‖ :=
      ((ContinuousLinearMap.le_opNorm _ _).trans_eq (by rw [ContinuousLinearMap.adjoint.norm_map])
        ).trans ((mul_le_mul (hbd_k y) hv_diff (norm_nonneg _) hM.le).trans_eq
          (by rw [div_eq_mul_inv]; ring))
    rw [hsplit]
    exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ ↦ hk_bound k).trans_eq ?_)
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring

/-- Repaired row-wise Lipschitz gradient bound for `smoothedObj f q ε`. -/
theorem hasLipschitzGrad_smoothedObj_row {d₁ : ℕ} {L_f L_q M : ℝ} {f : H → ℝ} {grad_f : H → H}
    {q : H → PiLp 2 (fun _ : Fin d₁ ↦ H₂)}
    (hf : TauCeti.HasLipschitzGrad L_f f grad_f) (hq : HasRowwiseLipschitzJac L_q M q)
    {ε : ℝ} (hε : 0 < ε) :
    TauCeti.HasLipschitzGrad (L_f + (d₁ : ℝ) * L_q + (d₁ : ℝ) * M ^ 2 / ε)
      (smoothedObj f q ε) (fun x ↦ grad_f x + gradSmoothedReg q ε x) := by
  have hobj : smoothedObj f q ε = fun x ↦ f x + smoothedReg q ε x :=
    funext fun x ↦ smoothedObj_def f q ε x
  rw [hobj, add_assoc]
  exact hasLipschitzGrad_add hf (hasLipschitzGrad_smoothedReg_row hq hε)

end SmoothedRegGrad

section Erratum1Witness

/-- Counterexample showing that under literal row-wise boundedness and Lipschitzness of each
component Jacobian `fderiv ℝ (fun z ↦ q z k)`, `gradSmoothedReg q 1` fails to be Lipschitz with
constant `Real.sqrt 2 * (1 / 2) + 1`. -/
theorem not_lipschitz_gradSmoothedReg_sqrt_of_row :
    ∃ (q : ℝ → PiLp 2 (fun _ : Fin 2 ↦ ℝ)),
      HasRowwiseLipschitzJac (1 / 2) 1 q ∧
        ¬ TauCeti.HasLipschitzGrad (Real.sqrt (2 : ℕ) * (1 / 2) + 1 ^ 2 / 1)
          (smoothedReg q 1) (gradSmoothedReg q 1) := by
  let q : ℝ → PiLp 2 (fun _ : Fin 2 ↦ ℝ) := fun x ↦ WithLp.toLp 2 (fun _ : Fin 2 ↦ x)
  refine ⟨q, ?_, ?_⟩
  · rw [hasRowwiseLipschitzJac_iff]
    refine ⟨by norm_num, by norm_num, fun k ↦ ?_⟩
    have hid : (fun z : ℝ ↦ q z k) = id := rfl
    have hfderiv : ∀ x : ℝ, fderiv ℝ (fun z : ℝ ↦ q z k) x = ContinuousLinearMap.id ℝ ℝ :=
      fun x ↦ by rw [hid]; exact (hasFDerivAt_id x).fderiv
    refine ⟨fun x ↦ by rw [hid]; exact differentiableAt_id, fun x y ↦ ?_, fun x ↦ ?_⟩
    · rw [hfderiv x, hfderiv y, sub_self, norm_zero]; positivity
    · rw [hfderiv x]
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp
  · intro h
    have hid : ∀ k : Fin 2, (fun z : ℝ ↦ q z k) = id := fun _ ↦ rfl
    have hfderiv : ∀ (k : Fin 2) (x : ℝ),
        fderiv ℝ (fun z : ℝ ↦ q z k) x = ContinuousLinearMap.id ℝ ℝ :=
      fun k x ↦ by rw [hid k]; exact (hasFDerivAt_id x).fderiv
    have hadj_id : ContinuousLinearMap.adjoint (ContinuousLinearMap.id ℝ ℝ) =
        ContinuousLinearMap.id ℝ ℝ := by
      refine ContinuousLinearMap.ext fun v ↦ ext_inner_right ℝ fun u ↦ ?_
      rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.id_apply, real_inner_comm]
    have hg0 : gradSmoothedReg q 1 0 = 0 := by
      rw [gradSmoothedReg_def]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hq0 : q 0 k = 0 := rfl
      rw [hq0, vectorHuberGrad_of_norm_le zero_lt_one (by norm_num), smul_zero, map_zero]
    have hg1 : gradSmoothedReg q 1 1 = 2 := by
      rw [gradSmoothedReg_def]
      have hterm : ∀ k : Fin 2,
          ContinuousLinearMap.adjoint (fderiv ℝ (fun z ↦ q z k) 1)
            (vectorHuberGrad 1 (q 1 k)) = 1 := fun k ↦ by
        have hq1 : q 1 k = 1 := rfl
        rw [hfderiv k 1, hadj_id, hq1, vectorHuberGrad_of_norm_le zero_lt_one (by norm_num)]
        norm_num
      simp only [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one, Nat.cast_ofNat]
    have hlip := h.lipschitz 1 0
    rw [hg1, hg0, sub_zero, sub_zero, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      Real.norm_of_nonneg zero_le_one, mul_one] at hlip
    norm_num at hlip
    have hsqrt : Real.sqrt (2 : ℝ) < 2 := by norm_num [Real.sqrt_lt']
    linarith

end Erratum1Witness

/-! ### 3. Clarke Subdifferentials of `r` and `φ` -/

section ClarkeSubdiff

private lemma hasStrictFDerivAt_norm_of_ne {H₂ : Type*}
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] {u : H₂} (hu : u ≠ 0) :
    HasStrictFDerivAt (fun y : H₂ ↦ ‖y‖) (‖u‖⁻¹ • innerSL ℝ u) u := by
  refine hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt
      (f' := fun y : H₂ ↦ ‖y‖⁻¹ • innerSL ℝ y) ?_ ?_
  · filter_upwards [eventually_ne_nhds hu] with y hy
    exact TauCeti.hasFDerivAt_norm_of_ne hy
  · exact ((continuous_norm (E := H₂)).continuousAt.inv₀ (norm_ne_zero_iff.2 hu)).smul
      (innerSL ℝ : H₂ →L[ℝ] StrongDual ℝ H₂).continuous.continuousAt

/-- Any map satisfying `HasRowwiseLipschitzJac` is strictly Fréchet differentiable componentwise at
every point. -/
theorem hasStrictFDerivAt_of_hasRowwiseLipschitzJac {H H₂ : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    {d₁ : ℕ} {L_q M : ℝ} {q : H → PiLp 2 (fun _ : Fin d₁ ↦ H₂)}
    (hq : HasRowwiseLipschitzJac L_q M q) (x : H) (k : Fin d₁) :
    HasStrictFDerivAt (fun z ↦ q z k) (fderiv ℝ (fun z ↦ q z k) x) x := by
  rw [hasRowwiseLipschitzJac_iff] at hq
  rcases hq with ⟨hLq, _, hrow⟩
  rcases hrow k with ⟨hdiff, hlip, _⟩
  have hcont : ContinuousAt (fun z ↦ fderiv ℝ (fun z' ↦ q z' k) z) x := by
    have hL : LipschitzWith (Real.toNNReal L_q) (fun z ↦ fderiv ℝ (fun z' ↦ q z' k) z) :=
      LipschitzWith.of_dist_le_mul fun a b ↦ by
        simpa only [dist_eq_norm, Real.coe_toNNReal L_q hLq] using hlip a b
    exact hL.continuous.continuousAt
  exact hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt
    (Eventually.of_forall fun z ↦ (hdiff z).hasFDerivAt) hcont

/-- Any `HasLipschitzGrad` function is strictly Fréchet differentiable at every point. -/
theorem hasStrictFDerivAt_of_hasLipschitzGrad {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {L_f : ℝ} {f : H → ℝ} {grad_f : H → H}
    (hf : TauCeti.HasLipschitzGrad L_f f grad_f) (x : H) :
    HasStrictFDerivAt f (innerSL ℝ (grad_f x)) x :=
  hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt
    (Eventually.of_forall hf.hasFDerivAt)
    ((innerSL ℝ).continuous.continuousAt.comp hf.continuous_grad.continuousAt)

private lemma tendsto_finset_sum_real {ι : Type*} (s : Finset ι) {l : Filter ℝ}
    {f : ι → ℝ → ℝ} {a : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun t ↦ ∑ i ∈ s, f i t) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma ereal_eq_of_approx {a : EReal} {L : ℝ}
    (hlo : ∀ ε > (0 : ℝ), ((L - ε : ℝ) : EReal) ≤ a)
    (hhi : ∀ ε > (0 : ℝ), a ≤ ((L + ε : ℝ) : EReal)) :
    a = (L : EReal) := by
  induction a using EReal.rec with
  | bot => exact absurd (hlo 1 zero_lt_one) (not_le_of_gt (EReal.bot_lt_coe _))
  | top => exact absurd (hhi 1 zero_lt_one) (not_le_of_gt (EReal.coe_lt_top _))
  | coe r =>
    rw [EReal.coe_eq_coe_iff]
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ EReal.coe_le_coe_iff.1 (hhi ε hε))
      (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    have h := EReal.coe_le_coe_iff.1 (hlo ε hε)
    linarith

private lemma clarkeDirDeriv_sum_norm_eq {H H₂ : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    {d₁ : ℕ} {q : H → PiLp 2 (fun _ : Fin d₁ ↦ H₂)} {x : H}
    (hq : ∀ k : Fin d₁, HasStrictFDerivAt (fun z ↦ q z k) (fderiv ℝ (fun z ↦ q z k) x) x)
    (v : H) :
    VariationalAnalysis.clarkeDirDeriv
        (fun z ↦ ∑ k ∈ activeSetZero q 0 x, ‖q z k‖) x v =
      ((∑ k ∈ activeSetZero q 0 x, ‖fderiv ℝ (fun z ↦ q z k) x v‖ : ℝ) : EReal) := by
  let K₀ := activeSetZero q 0 x
  let r₀ : H → ℝ := fun z ↦ ∑ k ∈ K₀, ‖q z k‖
  let L : ℝ := ∑ k ∈ K₀, ‖fderiv ℝ (fun z ↦ q z k) x v‖
  have hq0 : ∀ k ∈ K₀, q x k = 0 := fun k hk ↦
    norm_eq_zero.1 (le_antisymm (mem_activeSetZero_iff.1 hk) (norm_nonneg _))
  have hr₀_x : r₀ x = 0 := Finset.sum_eq_zero fun k hk ↦ by rw [hq0 k hk, norm_zero]
  refine ereal_eq_of_approx (fun ε hε ↦ ?_) (fun ε hε ↦ ?_)
  · have hlim_k : ∀ k ∈ K₀, Tendsto (fun t : ℝ ↦ ‖q (x + t • v) k‖ / t) (𝓝[>] (0 : ℝ))
        (𝓝 ‖fderiv ℝ (fun z ↦ q z k) x v‖) := fun k hk ↦ by
      have hpath : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
      have hfd := ((by simp : x + (0 : ℝ) • v = x) ▸ (hq k).hasFDerivAt).comp_hasDerivAt 0 hpath
      have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ • (q (x + t • v) k - q x k))
          (𝓝[>] (0 : ℝ)) (𝓝 (fderiv ℝ (fun z ↦ q z k) x v)) := by
        simpa [hasDerivAt_iff_tendsto_slope, slope_def_module] using hfd.tendsto_slope_zero_right
      refine hslope.norm.congr' ?_
      filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
      rw [hq0 k hk, sub_zero, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (ht : 0 < t).le),
        div_eq_inv_mul]
    have hlim : Tendsto (fun t : ℝ ↦ (r₀ (x + t • v) - r₀ x) / t) (𝓝[>] (0 : ℝ)) (𝓝 L) := by
      refine (tendsto_finset_sum_real K₀ hlim_k).congr fun t ↦ ?_
      simp only [r₀, hr₀_x, sub_zero, Finset.sum_div]
    by_contra! hlt
    rw [VariationalAnalysis.clarkeDirDeriv_def] at hlt
    obtain ⟨P, hP, Q, hQ, hPQ⟩ :=
      Filter.eventually_prod_iff.1 (eventually_lt_of_limsup_lt hlt)
    have hxP : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), (r₀ (x + t • v) - r₀ x) / t < L - ε := by
      filter_upwards [hQ] with t ht
      exact EReal.coe_lt_coe_iff.1 (hPQ (mem_of_mem_nhds hP) ht)
    obtain ⟨t, ht1, ht2⟩ := (hxP.and (hlim.eventually (Ioi_mem_nhds (sub_lt_self L hε)))).exists
    linarith
  · let δ : ℝ := ε / (2 * ((d₁ : ℝ) + 1) * (‖v‖ + 1))
    have hδ : 0 < δ := div_pos hε (by positivity)
    have hψ : Tendsto (fun p : H × ℝ ↦ (p.1 + p.2 • v, p.1))
        (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (x, x)) := by
      have h0 : Tendsto (fun p : H × ℝ ↦ (p.1 + p.2 • v, p.1)) (𝓝 (x, (0 : ℝ))) (𝓝 (x, x)) := by
        simpa using ((continuous_fst.add (continuous_snd.smul continuous_const)).prodMk
          continuous_fst).tendsto (x, (0 : ℝ))
      exact h0.mono_left (by rw [nhds_prod_eq]; exact prod_mono_right _ nhdsWithin_le_nhds)
    have hev_all : ∀ k : Fin d₁, ∀ᶠ p : H × ℝ in 𝓝 x ×ˢ 𝓝[>] (0 : ℝ),
        ‖q (p.1 + p.2 • v) k - q p.1 k - fderiv ℝ (fun z ↦ q z k) x (p.2 • v)‖ ≤
          δ * ‖p.2 • v‖ := fun k ↦ by
      filter_upwards [hψ.eventually ((hq k).isLittleO.bound hδ)] with p hp
      simpa only [add_sub_cancel_left] using hp
    have hev : ∀ᶠ p : H × ℝ in 𝓝 x ×ˢ 𝓝[>] (0 : ℝ),
        (((r₀ (p.1 + p.2 • v) - r₀ p.1) / p.2 : ℝ) : EReal) ≤ ((L + ε : ℝ) : EReal) := by
      filter_upwards [Filter.eventually_all.2 hev_all,
        prod_mem_prod univ_mem (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))] with p hp ht_pos
      have ht0 : 0 < p.2 := ht_pos.2
      rw [EReal.coe_le_coe_iff]
      have hk_le : ∀ k ∈ K₀,
          ‖q (p.1 + p.2 • v) k‖ - ‖q p.1 k‖ ≤
            p.2 * (‖fderiv ℝ (fun z ↦ q z k) x v‖ + δ * ‖v‖) := fun k _ ↦ by
        have htri := norm_sub_norm_le (q (p.1 + p.2 • v) k) (q p.1 k)
        have hT : ‖q (p.1 + p.2 • v) k - q p.1 k‖ ≤
            ‖fderiv ℝ (fun z ↦ q z k) x (p.2 • v)‖ +
              ‖q (p.1 + p.2 • v) k - q p.1 k - fderiv ℝ (fun z ↦ q z k) x (p.2 • v)‖ := by
          simpa only [add_sub_cancel] using
            norm_add_le (fderiv ℝ (fun z ↦ q z k) x (p.2 • v))
              (q (p.1 + p.2 • v) k - q p.1 k - fderiv ℝ (fun z ↦ q z k) x (p.2 • v))
        have hlin : ‖fderiv ℝ (fun z ↦ q z k) x (p.2 • v)‖ =
            p.2 * ‖fderiv ℝ (fun z ↦ q z k) x v‖ := by
          rw [map_smul, norm_smul, Real.norm_of_nonneg ht0.le]
        have hrem : ‖p.2 • v‖ = p.2 * ‖v‖ := by rw [norm_smul, Real.norm_of_nonneg ht0.le]
        nlinarith [hp k]
      have hsum_le : r₀ (p.1 + p.2 • v) - r₀ p.1 ≤
          p.2 * (L + (K₀.card : ℝ) * (δ * ‖v‖)) := by
        calc r₀ (p.1 + p.2 • v) - r₀ p.1
            = ∑ k ∈ K₀, (‖q (p.1 + p.2 • v) k‖ - ‖q p.1 k‖) := by
              simp only [r₀, Finset.sum_sub_distrib]
          _ ≤ ∑ k ∈ K₀, p.2 * (‖fderiv ℝ (fun z ↦ q z k) x v‖ + δ * ‖v‖) :=
              Finset.sum_le_sum hk_le
          _ = p.2 * (L + (K₀.card : ℝ) * (δ * ‖v‖)) := by
              rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      have hcard : (K₀.card : ℝ) ≤ (d₁ : ℝ) + 1 := by
        exact_mod_cast (Finset.card_le_univ K₀).trans (by simp)
      have herr : (K₀.card : ℝ) * (δ * ‖v‖) < ε := by
        have h1 : (K₀.card : ℝ) * (δ * ‖v‖) ≤ ((d₁ : ℝ) + 1) * (δ * (‖v‖ + 1)) :=
          mul_le_mul hcard (mul_le_mul_of_nonneg_left (by linarith) hδ.le)
            (mul_nonneg hδ.le (norm_nonneg _)) (by positivity)
        have h2 : ((d₁ : ℝ) + 1) * (δ * (‖v‖ + 1)) = ε / 2 := by dsimp [δ]; field_simp
        linarith
      rw [div_le_iff₀ ht0]; nlinarith [ht0]
    rw [VariationalAnalysis.clarkeDirDeriv_def]
    exact Filter.limsup_le_of_le (by isBoundedDefault) hev

private lemma adjoint_starProjection_eq {H H₂ : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (T : H →L[ℝ] H₂) [(LinearMap.range (T : H →ₗ[ℝ] H₂)).HasOrthogonalProjection] (w : H₂) :
    ContinuousLinearMap.adjoint T
        ((LinearMap.range (T : H →ₗ[ℝ] H₂)).starProjection w) =
      ContinuousLinearMap.adjoint T w := by
  refine ext_inner_right ℝ fun h ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]
  have hzero : ⟪T h, w - (LinearMap.range (T : H →ₗ[ℝ] H₂)).starProjection w⟫ = 0 :=
    (Submodule.mem_orthogonal _ _).1
      (Submodule.sub_starProjection_mem_orthogonal w) (T h) ⟨h, rfl⟩
  rw [inner_sub_right] at hzero
  linarith [real_inner_comm (T h) w,
    real_inner_comm (T h) ((LinearMap.range (T : H →ₗ[ℝ] H₂)).starProjection w)]

private lemma clarkeGradSubdiff_sum_norm_eq {H H₂ : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {d₁ : ℕ} {q : H → PiLp 2 (fun _ : Fin d₁ ↦ H₂)} {x : H}
    (hq : ∀ k : Fin d₁, HasStrictFDerivAt (fun z ↦ q z k) (fderiv ℝ (fun z ↦ q z k) x) x) :
    VariationalAnalysis.clarkeGradSubdiff (fun z ↦ ∑ k ∈ activeSetZero q 0 x, ‖q z k‖) x =
      {g : H | ∃ u : Fin d₁ → H₂,
        (∀ k ∈ activeSetZero q 0 x,
          u k ∈ LinearMap.range (fderiv ℝ (fun z ↦ q z k) x : H →ₗ[ℝ] H₂) ∧ ‖u k‖ ≤ 1) ∧
        g = ∑ k ∈ activeSetZero q 0 x,
          ContinuousLinearMap.adjoint (fderiv ℝ (fun z ↦ q z k) x) (u k)} := by
  classical
  let K₀ := activeSetZero q 0 x
  let r₀ : H → ℝ := fun z ↦ ∑ k ∈ K₀, ‖q z k‖
  let T : Fin d₁ → (H →L[ℝ] H₂) := fun k ↦ fderiv ℝ (fun z ↦ q z k) x
  let R : Fin d₁ → Submodule ℝ H₂ := fun k ↦ LinearMap.range (T k : H →ₗ[ℝ] H₂)
  let S : Set H := {g : H | ∃ u : Fin d₁ → H₂,
    (∀ k ∈ K₀, u k ∈ R k ∧ ‖u k‖ ≤ 1) ∧
    g = ∑ k ∈ K₀, ContinuousLinearMap.adjoint (T k) (u k)}
  change VariationalAnalysis.clarkeGradSubdiff r₀ x = S
  have hS_conv_compact : Convex ℝ S ∧ IsCompact S := by
    let U : Fin d₁ → Set H₂ := fun k ↦
      if k ∈ K₀ then {u : H₂ | u ∈ R k ∧ ‖u‖ ≤ 1} else {0}
    let Φ : (Fin d₁ → H₂) →L[ℝ] H :=
      ∑ k ∈ K₀, (ContinuousLinearMap.adjoint (T k)).comp (ContinuousLinearMap.proj k)
    have hS_eq : S = Φ '' (Set.univ.pi U) := by
      ext g
      simp only [S, Φ, Set.mem_image, Set.mem_pi, Set.mem_univ, forall_true_left,
        Set.mem_ofPred_eq]
      constructor
      · rintro ⟨u, hu, rfl⟩
        refine ⟨fun k ↦ if k ∈ K₀ then u k else 0, fun k ↦ ?_, ?_⟩
        · by_cases hk : k ∈ K₀
          · simp only [U, hk, ite_true, Set.mem_ofPred_eq]; exact hu k hk
          · simp only [U, hk, ite_false, Set.mem_singleton_iff]
        · simp only [sum_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
          exact Finset.sum_congr rfl fun k hk ↦ by simp [hk]
      · rintro ⟨u, hu, rfl⟩
        refine ⟨u, fun k hk ↦ ?_, ?_⟩
        · simpa [U, hk] using hu k
        · simp only [sum_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
    have hU_conv : ∀ k : Fin d₁, Convex ℝ (U k) := fun k ↦ by
      by_cases hk : k ∈ K₀
      · simp only [U, hk, ite_true]
        have heq : {u : H₂ | u ∈ R k ∧ ‖u‖ ≤ 1} = (R k : Set H₂) ∩ Metric.closedBall 0 1 := by
          ext u; simp [Metric.mem_closedBall, dist_zero_right]
        rw [heq]; exact (R k).convex.inter (convex_closedBall (0 : H₂) 1)
      · simp only [U, hk, ite_false]; exact convex_singleton 0
    have hU_comp : ∀ k : Fin d₁, IsCompact (U k) := fun k ↦ by
      by_cases hk : k ∈ K₀
      · simp only [U, hk, ite_true]
        have : FiniteDimensional ℝ (R k) := (T k : H →ₗ[ℝ] H₂).finiteDimensional_range
        have himg : {u : H₂ | u ∈ R k ∧ ‖u‖ ≤ 1} =
            (R k).subtypeL '' Metric.closedBall (0 : R k) 1 := by
          ext u
          simp only [Set.mem_ofPred_eq, Set.mem_image, Metric.mem_closedBall, dist_zero_right]
          exact ⟨fun ⟨hm, hn⟩ ↦ ⟨⟨u, hm⟩, hn, rfl⟩, fun ⟨⟨v, hm⟩, hn, h⟩ ↦ h ▸ ⟨hm, hn⟩⟩
        rw [himg]; exact (isCompact_closedBall (0 : R k) 1).image (R k).subtypeL.continuous
      · simp only [U, hk, ite_false]; exact isCompact_singleton
    rw [hS_eq]
    exact ⟨(convex_pi fun k _ ↦ hU_conv k).linear_image Φ.toLinearMap,
      (isCompact_univ_pi hU_comp).image Φ.continuous⟩
  ext g
  constructor
  · intro hg
    by_contra hg_not
    obtain ⟨φ, α, hφg, hφS⟩ :=
      geometric_hahn_banach_point_closed hS_conv_compact.1 hS_conv_compact.2.isClosed hg_not
    let v : H := -((InnerProductSpace.toDual ℝ H).symm φ)
    have hv_inner : ∀ h : H, ⟪h, v⟫ = -φ h := fun h ↦ by
      rw [real_inner_comm, show v = -((InnerProductSpace.toDual ℝ H).symm φ) from rfl,
        inner_neg_left, InnerProductSpace.toDual_symm_apply]
    let u : Fin d₁ → H₂ := fun k ↦ if T k v = 0 then 0 else ‖T k v‖⁻¹ • T k v
    have hu_mem : ∀ k ∈ K₀, u k ∈ R k ∧ ‖u k‖ ≤ 1 := fun k _ ↦ by
      dsimp only [u]; split_ifs with h0
      · exact ⟨(R k).zero_mem, by simp⟩
      · refine ⟨⟨‖T k v‖⁻¹ • v, by simp [map_smul]⟩, ?_⟩
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
          inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)]
    let b : H := ∑ k ∈ K₀, ContinuousLinearMap.adjoint (T k) (u k)
    have hb_inner : ⟪b, v⟫ = ∑ k ∈ K₀, ‖T k v‖ := by
      simp only [b, sum_inner]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [ContinuousLinearMap.adjoint_inner_left]
      dsimp only [u]; split_ifs with h0
      · simp [h0]
      · rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
          inv_mul_cancel₀ (norm_ne_zero_iff.2 h0), one_mul]
    have hdir := (VariationalAnalysis.mem_clarkeGradSubdiff_iff_forall_inner_le.1 hg) v
    rw [clarkeDirDeriv_sum_norm_eq hq v, EReal.coe_le_coe_iff] at hdir
    have hlt1 : ⟪b, v⟫ < -α := by rw [hv_inner b]; linarith [hφS b ⟨u, hu_mem, rfl⟩]
    have hlt2 : -α < ⟪g, v⟫ := by rw [hv_inner g]; linarith
    linarith [hb_inner]
  · rintro ⟨u, hu, rfl⟩
    rw [VariationalAnalysis.mem_clarkeGradSubdiff_iff_forall_inner_le]
    intro v
    rw [clarkeDirDeriv_sum_norm_eq hq v, EReal.coe_le_coe_iff, sum_inner]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    calc ⟪u k, T k v⟫ ≤ ‖u k‖ * ‖T k v‖ := real_inner_le_norm _ _
      _ ≤ 1 * ‖T k v‖ := mul_le_mul_of_nonneg_right (hu k hk).2 (norm_nonneg _)
      _ = ‖T k v‖ := one_mul _

/-- Exact Clarke generalized gradient characterization for `groupL21Norm q` when each row `q_k` is
strictly Fréchet differentiable at `x`. -/
theorem clarkeGradSubdiff_groupL21_eq {H H₂ : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {d₁ : ℕ} {q : H → PiLp 2 (fun _ : Fin d₁ ↦ H₂)} {x : H}
    (hq : ∀ k : Fin d₁, HasStrictFDerivAt (fun z ↦ q z k) (fderiv ℝ (fun z ↦ q z k) x) x) :
    VariationalAnalysis.clarkeGradSubdiff (groupL21Norm q) x =
      {g : H | ∃ w : Fin d₁ → H₂,
        (∀ k ∈ activeSetZero q 0 x,
          ‖(LinearMap.range (fderiv ℝ (fun z ↦ q z k) x : H →ₗ[ℝ] H₂)).starProjection
            (w k)‖ ≤ 1) ∧
        g = (∑ k ∈ activeSetZero q 0 x,
              ContinuousLinearMap.adjoint (fderiv ℝ (fun z ↦ q z k) x) (w k)) +
            (∑ k ∈ activeSetPos q 0 x,
              ContinuousLinearMap.adjoint (fderiv ℝ (fun z ↦ q z k) x)
                (‖q x k‖⁻¹ • q x k))} := by
  classical
  let K₀ := activeSetZero q 0 x
  let K₁ := activeSetPos q 0 x
  let r₀ : H → ℝ := fun z ↦ ∑ k ∈ K₀, ‖q z k‖
  let r₁ : H → ℝ := fun z ↦ ∑ k ∈ K₁, ‖q z k‖
  let c₁ : H := ∑ k ∈ K₁, ContinuousLinearMap.adjoint (fderiv ℝ (fun z ↦ q z k) x)
    (‖q x k‖⁻¹ • q x k)
  have hsplit : groupL21Norm q = r₀ + r₁ := by
    ext z
    rw [groupL21Norm_def, Pi.add_apply,
      ← Finset.sum_sdiff (s₁ := K₀) (s₂ := Finset.univ) (Finset.subset_univ K₀),
      ← activeSetPos_eq_sdiff q 0 x]
    exact add_comm _ _
  have hr₁_deriv : HasStrictFDerivAt r₁ (innerSL ℝ c₁) x := by
    have hterm : ∀ k ∈ K₁, HasStrictFDerivAt (fun z ↦ ‖q z k‖)
        (innerSL ℝ (ContinuousLinearMap.adjoint (fderiv ℝ (fun z ↦ q z k) x)
          (‖q x k‖⁻¹ • q x k))) x := fun k hk ↦ by
      have hne : q x k ≠ 0 := norm_ne_zero_iff.1 (mem_activeSetPos_iff.1 hk).ne'
      have hcomp := (hasStrictFDerivAt_norm_of_ne hne).comp x (hq k)
      rw [ContinuousLinearMap.smul_comp, innerSL_comp_eq_adjoint] at hcomp
      exact hcomp.congr_fderiv (by
        rw [← (innerSL ℝ : H →L[ℝ] StrongDual ℝ H).map_smul,
          ← (ContinuousLinearMap.adjoint (fderiv ℝ (fun z ↦ q z k) x)).map_smul])
    exact (HasStrictFDerivAt.fun_sum hterm).congr_fderiv (by rw [map_sum])
  rw [hsplit, VariationalAnalysis.clarkeGradSubdiff_add_eq_of_hasStrictFDerivAt hr₁_deriv,
    clarkeGradSubdiff_sum_norm_eq hq]
  ext g
  simp only [Set.mem_add, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨s, ⟨u, hu, rfl⟩, _, rfl, rfl⟩
    refine ⟨u, fun k hk ↦ ?_, rfl⟩
    rw [Submodule.starProjection_eq_self_iff.2 (hu k hk).1]
    exact (hu k hk).2
  · rintro ⟨w, hw, rfl⟩
    refine ⟨∑ k ∈ K₀, ContinuousLinearMap.adjoint (fderiv ℝ (fun z ↦ q z k) x)
      ((LinearMap.range (fderiv ℝ (fun z ↦ q z k) x : H →ₗ[ℝ] H₂)).starProjection (w k)),
      ⟨fun k ↦ (LinearMap.range (fderiv ℝ (fun z ↦ q z k) x : H →ₗ[ℝ] H₂)).starProjection
        (w k), fun k hk ↦ ⟨Submodule.starProjection_apply_mem _ _, hw k hk⟩, rfl⟩,
      c₁, rfl, ?_⟩
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦
      adjoint_starProjection_eq (fderiv ℝ (fun z ↦ q z k) x) (w k)

/-- Exact Clarke generalized gradient characterization for `lowerObj f q` when `f` has strict
Fréchet gradient `grad_f_x` at `x` and each row `q_k` is strictly Fréchet differentiable at `x`.
-/
theorem clarkeGradSubdiff_lowerObj_eq {H H₂ : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {d₁ : ℕ} {f : H → ℝ} {grad_f_x : H} {q : H → PiLp 2 (fun _ : Fin d₁ ↦ H₂)} {x : H}
    (hf : HasStrictFDerivAt f (innerSL ℝ grad_f_x) x)
    (hq : ∀ k : Fin d₁, HasStrictFDerivAt (fun z ↦ q z k) (fderiv ℝ (fun z ↦ q z k) x) x) :
    VariationalAnalysis.clarkeGradSubdiff (lowerObj f q) x =
      {g : H | ∃ w : Fin d₁ → H₂,
        (∀ k ∈ activeSetZero q 0 x,
          ‖(LinearMap.range (fderiv ℝ (fun z ↦ q z k) x : H →ₗ[ℝ] H₂)).starProjection
            (w k)‖ ≤ 1) ∧
        g = grad_f_x +
          (∑ k ∈ activeSetZero q 0 x,
            ContinuousLinearMap.adjoint (fderiv ℝ (fun z ↦ q z k) x) (w k)) +
          (∑ k ∈ activeSetPos q 0 x,
            ContinuousLinearMap.adjoint (fderiv ℝ (fun z ↦ q z k) x) (‖q x k‖⁻¹ • q x k))} := by
  have hobj : lowerObj f q = groupL21Norm q + f := by
    ext z; rw [lowerObj_def, Pi.add_apply, add_comm]
  rw [hobj, VariationalAnalysis.clarkeGradSubdiff_add_eq_of_hasStrictFDerivAt hf,
    clarkeGradSubdiff_groupL21_eq hq]
  ext g
  simp only [Set.mem_add, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨s, ⟨w, hw, rfl⟩, _, rfl, rfl⟩
    exact ⟨w, hw, by abel⟩
  · rintro ⟨w, hw, rfl⟩
    refine ⟨(∑ k ∈ activeSetZero q 0 x,
        ContinuousLinearMap.adjoint (fderiv ℝ (fun z ↦ q z k) x) (w k)) +
      (∑ k ∈ activeSetPos q 0 x,
        ContinuousLinearMap.adjoint (fderiv ℝ (fun z ↦ q z k) x) (‖q x k‖⁻¹ • q x k)),
      ⟨w, hw, rfl⟩, grad_f_x, rfl, by abel⟩

end ClarkeSubdiff

end Papers.arxiv_2603_07831
