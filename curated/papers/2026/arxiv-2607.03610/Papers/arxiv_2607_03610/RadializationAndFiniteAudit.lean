module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faruk Alpay, Levent Sarioglu,
   "Observer-Quotient Security: Composable Leakage Bounds for Hidden State Continuations",
   arXiv:2607.03610 (v1), https://arxiv.org/abs/2607.03610. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Papers.arxiv_2607_03610.BoundaryFunctionals
public import Papers.arxiv_2607_03610.ErrataRadialization
public import Papers.arxiv_2607_03610.TraceAndComposability

import PaperLib.Probability.StatisticalMechanics.DobrushinRetraction
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.LiminfLimsup

/-!
# Observer-Quotient Security: Orientation-Free Radialization and Finite Audits

Formalizes conditional orientation-free excitation, directional cancellation, repaired
conditional second-order radialization, boundary-observed side-channel hardening, and finite
audit bounds from `main.tex` (`arXiv:2607.03610v1`).
-/

public section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped Topology BigOperators ENNReal InnerProductSpace

namespace Papers.arxiv_2607_03610

universe u v w

/-! ### Orientation-Free Excitation and Hidden-Manifold Side-Channel Hardening -/

section OrientationFreeExcitation

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Conditional orientation-free excitation with respect to a sub-σ-algebra `m` on
`EuclideanSpace ℝ (Fin d)`: `P[η | m] =ᵐ[P] 0` and
`P[fun ω ↦ η ω i * η ω j | m] =ᵐ[P] fun ω ↦ if i = j then σ ω ^ 2 else 0`. -/
def IsCondOrientationFree {d : ℕ} (P : Measure Ω) (m : MeasurableSpace Ω)
    (η : Ω → EuclideanSpace ℝ (Fin d)) (σ : Ω → ℝ) : Prop :=
  P[η | m] =ᵐ[P] 0 ∧
    ∀ i j : Fin d, P[fun ω ↦ η ω i * η ω j | m] =ᵐ[P] fun ω ↦ if i = j then σ ω ^ 2 else 0

/-- Definitional unfolding of `IsCondOrientationFree`. -/
theorem isCondOrientationFree_def {d : ℕ} (P : Measure Ω) (m : MeasurableSpace Ω)
    (η : Ω → EuclideanSpace ℝ (Fin d)) (σ : Ω → ℝ) :
    IsCondOrientationFree P m η σ =
      (P[η | m] =ᵐ[P] 0 ∧
        ∀ i j : Fin d,
          P[fun ω ↦ η ω i * η ω j | m] =ᵐ[P] fun ω ↦ if i = j then σ ω ^ 2 else 0) := by
  rfl

/-- Characterization of `IsCondOrientationFree`. -/
@[simp, grind =]
theorem isCondOrientationFree_iff {d : ℕ} {P : Measure Ω} {m : MeasurableSpace Ω}
    {η : Ω → EuclideanSpace ℝ (Fin d)} {σ : Ω → ℝ} :
    IsCondOrientationFree P m η σ ↔
      P[η | m] =ᵐ[P] 0 ∧
        ∀ i j : Fin d,
          P[fun ω ↦ η ω i * η ω j | m] =ᵐ[P] fun ω ↦ if i = j then σ ω ^ 2 else 0 := by
  exact Iff.rfl

/-- Unconditional orientation-free excitation on `EuclideanSpace ℝ (Fin d)` with variance `σ ^ 2`:
`∫ ω, η ω ∂P = 0` and `covMatrix P η = (σ ^ 2) • 1`. -/
def IsUncondOrientationFree {d : ℕ} (P : Measure Ω)
    (η : Ω → EuclideanSpace ℝ (Fin d)) (σ : ℝ) : Prop :=
  ∫ ω, η ω ∂P = 0 ∧ ∀ i j : Fin d, ∫ ω, η ω i * η ω j ∂P = if i = j then σ ^ 2 else 0

/-- Definitional unfolding of `IsUncondOrientationFree`. -/
theorem isUncondOrientationFree_def {d : ℕ} (P : Measure Ω)
    (η : Ω → EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    IsUncondOrientationFree P η σ =
      (∫ ω, η ω ∂P = 0 ∧
        ∀ i j : Fin d, ∫ ω, η ω i * η ω j ∂P = if i = j then σ ^ 2 else 0) := by rfl

/-- Characterization of `IsUncondOrientationFree`. -/
@[simp, grind =]
theorem isUncondOrientationFree_iff {d : ℕ} {P : Measure Ω}
    {η : Ω → EuclideanSpace ℝ (Fin d)} {σ : ℝ} :
    IsUncondOrientationFree P η σ ↔
      ∫ ω, η ω ∂P = 0 ∧ ∀ i j : Fin d, ∫ ω, η ω i * η ω j ∂P = if i = j then σ ^ 2 else 0 := by
  exact Iff.rfl

/-- An adapted process `η : ℕ → Ω → EuclideanSpace ℝ (Fin d)` is orientation-free with
respect to filtration `ℱ` and variance process `σ` when
`IsCondOrientationFree P (ℱ k) (η k) (σ k)` holds at every step `k`. -/
def IsOrientationFree {d : ℕ} (P : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (η : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (σ : ℕ → Ω → ℝ) : Prop :=
  ∀ k : ℕ, IsCondOrientationFree P (ℱ k) (η k) (σ k)

/-- Definitional unfolding of `IsOrientationFree`. -/
theorem isOrientationFree_def {d : ℕ} (P : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (η : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (σ : ℕ → Ω → ℝ) :
    IsOrientationFree P ℱ η σ =
      (∀ k : ℕ, IsCondOrientationFree P (ℱ k) (η k) (σ k)) := by rfl

/-- Characterization of `IsOrientationFree`. -/
@[simp, grind =]
theorem isOrientationFree_iff {d : ℕ} {P : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {η : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {σ : ℕ → Ω → ℝ} :
    IsOrientationFree P ℱ η σ ↔
      ∀ k : ℕ, IsCondOrientationFree P (ℱ k) (η k) (σ k) := by exact Iff.rfl

/-- Under `IsUncondOrientationFree P η σ`, `covMatrix P η = (σ ^ 2) • 1`. -/
theorem covMatrix_eq_smul_one_of_isUncondOrientationFree {d : ℕ} (P : Measure Ω)
    {η : Ω → EuclideanSpace ℝ (Fin d)} {σ : ℝ} (hη : IsUncondOrientationFree P η σ) :
    covMatrix P η = (σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  ext i j
  rw [covMatrix_apply, (isUncondOrientationFree_iff.mp hη).2 i j, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  split_ifs with hij <;> simp

/-- A conditionally orientation-free perturbation with constant `σ` is unconditionally
orientation-free over a probability measure. -/
theorem IsCondOrientationFree.isUncondOrientationFree {d : ℕ} {P : Measure Ω}
    [IsProbabilityMeasure P] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {η : Ω → EuclideanSpace ℝ (Fin d)} {σ : ℝ} (hη : IsCondOrientationFree P m η (fun _ ↦ σ)) :
    IsUncondOrientationFree P η σ := by
  obtain ⟨hmean, hcov⟩ := isCondOrientationFree_iff.mp hη
  refine isUncondOrientationFree_iff.mpr ⟨?_, fun i j ↦ ?_⟩
  · calc ∫ ω, η ω ∂P = ∫ ω, P[η | m] ω ∂P := (integral_condExp hm).symm
      _ = ∫ _, (0 : EuclideanSpace ℝ (Fin d)) ∂P := integral_congr_ae hmean
      _ = 0 := integral_zero _ _
  · calc ∫ ω, η ω i * η ω j ∂P
        = ∫ ω, P[fun ω' ↦ η ω' i * η ω' j | m] ω ∂P := (integral_condExp hm).symm
      _ = ∫ _, (if i = j then σ ^ 2 else 0) ∂P := integral_congr_ae (hcov i j)
      _ = if i = j then σ ^ 2 else 0 := by simp [integral_const]

private lemma integrable_of_norm_sq_loc {E : Type*} [NormedAddCommGroup E] (P : Measure Ω)
    [IsFiniteMeasure P] {η : Ω → E} (hη_meas : AEStronglyMeasurable η P)
    (hη_sq : Integrable (fun ω ↦ ‖η ω‖ ^ 2) P) : Integrable η P := by
  refine (hη_sq.add (integrable_const (1 : ℝ))).mono' hη_meas (Eventually.of_forall fun ω ↦ ?_)
  have hn : 0 ≤ ‖η ω‖ := norm_nonneg (η ω)
  change ‖η ω‖ ≤ ‖η ω‖ ^ 2 + 1; nlinarith [sq_nonneg (‖η ω‖ - 1)]

private lemma integrable_norm_sq_of_cube_loc {E : Type*} [NormedAddCommGroup E] (P : Measure Ω)
    [IsFiniteMeasure P] {η : Ω → E} (hη_meas : AEStronglyMeasurable η P)
    (hη_cube : Integrable (fun ω ↦ ‖η ω‖ ^ 3) P) : Integrable (fun ω ↦ ‖η ω‖ ^ 2) P := by
  refine (hη_cube.add (integrable_const (1 : ℝ))).mono' ((hη_meas.norm).pow 2)
    (Eventually.of_forall fun ω ↦ ?_)
  have hn : 0 ≤ ‖η ω‖ := norm_nonneg (η ω)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  change ‖η ω‖ ^ 2 ≤ ‖η ω‖ ^ 3 + 1; nlinarith [sq_nonneg (‖η ω‖ - 1)]

/-- **Directional cancellation (conditional form)**: if `g` is `m`-strongly measurable and
square-integrable, `η` is square-integrable, and `P[η | m] =ᵐ[P] 0`, then
`P[fun ω ↦ ⟪g ω, η ω⟫_ℝ | m] =ᵐ[P] 0`. -/
theorem directional_cancellation_cond {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (P : Measure Ω) [IsFiniteMeasure P] (g η : Ω → E)
    (hg_sq : Integrable (fun ω ↦ ‖g ω‖ ^ 2) P) (hη_meas : AEStronglyMeasurable η P)
    (hη_sq : Integrable (fun ω ↦ ‖η ω‖ ^ 2) P) {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    (hg_meas : StronglyMeasurable[m] g) (hη_mean : P[η | m] =ᵐ[P] 0) :
    P[fun ω ↦ ⟪g ω, η ω⟫_ℝ | m] =ᵐ[P] 0 := by
  let _ : MeasurableSpace Ω := mΩ
  have hg_aem : AEStronglyMeasurable g P := (hg_meas.mono hm).aestronglyMeasurable
  have hη_int : Integrable η P := integrable_of_norm_sq_loc P hη_meas hη_sq
  have hinner_int : Integrable (fun ω ↦ ⟪g ω, η ω⟫_ℝ) P := by
    refine ((hg_sq.add hη_sq).const_mul (1 / 2 : ℝ)).mono'
      (hg_aem.inner hη_meas) (Eventually.of_forall fun ω ↦ ?_)
    have hcs := abs_real_inner_le_norm (g ω) (η ω)
    have hsq : ‖g ω‖ * ‖η ω‖ ≤ (1 / 2 : ℝ) * (‖g ω‖ ^ 2 + ‖η ω‖ ^ 2) := by
      nlinarith [sq_nonneg (‖g ω‖ - ‖η ω‖)]
    exact hcs.trans hsq
  have hpull : P[fun ω ↦ innerSL ℝ (g ω) (η ω) | m] =ᵐ[P]
      fun ω ↦ innerSL ℝ (g ω) (P[η | m] ω) :=
    condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hg_meas hinner_int hη_int
  filter_upwards [hpull, hη_mean] with ω hω₁ hω₂
  rw [innerSL_apply_apply ℝ] at hω₁
  change P[fun ω ↦ innerSL ℝ (g ω) (η ω) | m] ω = 0
  rw [hω₁, hω₂, Pi.zero_apply, inner_zero_right]

/-- **Directional cancellation (filtration form)**: for an adapted square-integrable
`g k` (`StronglyMeasurable[ℱ k] (g k)`) and square-integrable orientation-free `η k`,
`P[fun ω ↦ ⟪g k ω, η k ω⟫_ℝ | ℱ k] =ᵐ[P] 0`. -/
theorem directional_cancellation {d : ℕ} (P : Measure Ω) [IsFiniteMeasure P]
    (ℱ : Filtration ℕ mΩ) (g η : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (σ : ℕ → Ω → ℝ) (hg_adp : StronglyAdapted ℱ g)
    (hg_sq : ∀ k, Integrable (fun ω ↦ ‖g k ω‖ ^ 2) P)
    (hη_meas : ∀ k, AEStronglyMeasurable (η k) P)
    (hη_sq : ∀ k, Integrable (fun ω ↦ ‖η k ω‖ ^ 2) P)
    (hη_of : IsOrientationFree P ℱ η σ) (k : ℕ) :
    P[fun ω ↦ ⟪g k ω, η k ω⟫_ℝ | ℱ k] =ᵐ[P] 0 :=
  directional_cancellation_cond P (g k) (η k) (hg_sq k) (hη_meas k) (hη_sq k)
    (ℱ.le k) (hg_adp k) ((isCondOrientationFree_iff.mp ((isOrientationFree_iff.mp hη_of) k)).1)

/-- Conditional covariance matrix `P[η_i η_j | m] ω` on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def condCovMatrix {d : ℕ} (P : Measure Ω) (m : MeasurableSpace Ω)
    (η : Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ (P[fun ω' ↦ η ω' i * η ω' j | m]) ω

/-- Definitional unfolding of `condCovMatrix`. -/
theorem condCovMatrix_def {d : ℕ} (P : Measure Ω) (m : MeasurableSpace Ω)
    (η : Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    condCovMatrix P m η ω = Matrix.of fun i j ↦ (P[fun ω' ↦ η ω' i * η ω' j | m]) ω := by rfl

/-- Entrywise evaluation of `condCovMatrix`. -/
@[simp, grind =]
theorem condCovMatrix_apply {d : ℕ} (P : Measure Ω) (m : MeasurableSpace Ω)
    (η : Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) (i j : Fin d) :
    condCovMatrix P m η ω i j = (P[fun ω' ↦ η ω' i * η ω' j | m]) ω := by rfl

private lemma clm_bilin_norm_le_loc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →L[ℝ] E →L[ℝ] ℝ) {M : ℝ} (hT : ‖T‖ ≤ M) (u : E) : ‖T u u‖ ≤ M * ‖u‖ ^ 2 := by
  calc ‖T u u‖ ≤ ‖T u‖ * ‖u‖ := (T u).le_opNorm u
    _ ≤ (‖T‖ * ‖u‖) * ‖u‖ := mul_le_mul_of_nonneg_right (T.le_opNorm u) (norm_nonneg u)
    _ ≤ (M * ‖u‖) * ‖u‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hT (norm_nonneg u)) (norm_nonneg u)
    _ = M * ‖u‖ ^ 2 := by ring

private lemma integral_one_sub_loc : ∫ t in (0 : ℝ)..1, (1 - t) = (1 / 2 : ℝ) := by
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ s - s * s / 2) (1 - t) t :=
    fun t _ ↦ ((hasDerivAt_id t).sub
      (((hasDerivAt_id t).mul (hasDerivAt_id t)).div_const 2)).congr_deriv
      (by simp only [id_eq]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_const.sub continuous_id).intervalIntegrable 0 1)]
  norm_num

private lemma taylor_second_order_remainder_loc
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : E → ℝ) (hh_c2 : ContDiff ℝ 2 h) (x u : E) (σ : ℝ) :
    let B := fderiv ℝ (fderiv ℝ h) x
    let W := ∫ t in (0 : ℝ)..1, (1 - t) *
      (fderiv ℝ (fderiv ℝ h) (x + (t * σ) • u) u u - B u u)
    h (x + σ • u) - h x - σ * fderiv ℝ h x u - (σ ^ 2 / 2) * B u u = σ ^ 2 * W := by
  intro B W
  let v : E := σ • u
  let γ : ℝ → E := fun t ↦ x + t • v
  have hγ : ∀ t : ℝ, HasDerivAt γ v t := fun t ↦ by
    simpa [γ] using ((hasDerivAt_id t).smul_const v).const_add x
  have hf1 : ContDiff ℝ 1 (fderiv ℝ h) := hh_c2.fderiv_right (m := 1) le_rfl
  have hcont_f2 : Continuous (fderiv ℝ (fderiv ℝ h)) := hf1.continuous_fderiv (by decide)
  have hg1 : ∀ t : ℝ, HasDerivAt (fun s ↦ fderiv ℝ h (γ s) v)
      (fderiv ℝ (fderiv ℝ h) (γ t) v v) t := fun t ↦
    (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt t
      ((hf1.differentiable (by decide) (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ t))
  let F : ℝ → ℝ := fun t ↦ h (γ t) + (1 - t) * fderiv ℝ h (γ t) v
  have hF : ∀ t : ℝ, HasDerivAt F ((1 - t) * fderiv ℝ (fderiv ℝ h) (γ t) v v) t := fun t ↦ by
    have h0 := (hh_c2.differentiable (by decide) (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ t)
    have h1t : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub 1
    exact (h0.add (h1t.mul (hg1 t))).congr_deriv (by ring)
  have hcont_arg : Continuous (fun t : ℝ ↦ x + (t * σ) • u) :=
    continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const)
  have hint1 : IntervalIntegrable
      (fun t : ℝ ↦ (1 - t) * fderiv ℝ (fderiv ℝ h) (x + (t * σ) • u) u u) volume 0 1 :=
    ((continuous_const.sub continuous_id).mul
      (((hcont_f2.comp hcont_arg).clm_apply continuous_const).clm_apply
        continuous_const)).intervalIntegrable 0 1
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ (1 - t) * B u u) volume 0 1 :=
    ((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable 0 1
  have hftc : ∫ t in (0 : ℝ)..1, (1 - t) * fderiv ℝ (fderiv ℝ h) (γ t) v v = F 1 - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hF t)
      (((continuous_const.sub continuous_id).mul
        (((hcont_f2.comp (continuous_const.add (continuous_id.smul continuous_const))).clm_apply
          continuous_const).clm_apply continuous_const)).intervalIntegrable 0 1)
  have hF_sub : F 1 - F 0 = h (x + σ • u) - h x - σ * fderiv ℝ h x u := by
    simp only [F, γ, v, one_smul, zero_smul, add_zero, sub_self, zero_mul, sub_zero, one_mul]
    rw [(fderiv ℝ h x).map_smul σ u, smul_eq_mul]; ring
  have hscale : ∀ t : ℝ, (1 - t) * fderiv ℝ (fderiv ℝ h) (γ t) v v =
      σ ^ 2 * ((1 - t) * fderiv ℝ (fderiv ℝ h) (x + (t * σ) • u) u u) := fun t ↦ by
    simp only [γ, v, smul_smul]
    rw [(fderiv ℝ (fderiv ℝ h) (x + (t * σ) • u)).map_smul σ u, smul_apply,
      (fderiv ℝ (fderiv ℝ h) (x + (t * σ) • u) u).map_smul σ u, smul_eq_mul, smul_eq_mul]; ring
  have hsub_int : W =
      (∫ t in (0 : ℝ)..1, (1 - t) * fderiv ℝ (fderiv ℝ h) (x + (t * σ) • u) u u) -
        (1 / 2 : ℝ) * B u u := by
    have hfun : (fun t : ℝ ↦ (1 - t) *
        (fderiv ℝ (fderiv ℝ h) (x + (t * σ) • u) u u - B u u)) =
        fun t ↦ (1 - t) * fderiv ℝ (fderiv ℝ h) (x + (t * σ) • u) u u - (1 - t) * B u u := by
      ext t; ring
    dsimp only [W]
    rw [hfun, intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_mul_const,
      integral_one_sub_loc]
  rw [hF_sub] at hftc
  simp_rw [hscale, intervalIntegral.integral_const_mul] at hftc
  rw [hsub_int, mul_sub, ← hftc]; ring

private lemma aestronglyMeasurable_radialRemainder_loc {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Measure Ω) (h : E → ℝ) (hh_c2 : ContDiff ℝ 2 h) (x : E)
    (η : Ω → E) (hη_meas : AEStronglyMeasurable η P) (σ : ℝ) :
    AEStronglyMeasurable (fun ω ↦ ∫ t in (0 : ℝ)..1, (1 - t) *
      (fderiv ℝ (fderiv ℝ h) (x + (t * σ) • η ω) (η ω) (η ω) -
        fderiv ℝ (fderiv ℝ h) x (η ω) (η ω))) P := by
  let B : E →L[ℝ] E →L[ℝ] ℝ := fderiv ℝ (fderiv ℝ h) x
  by_cases hσ : σ = 0
  · subst hσ; simp only [mul_zero, zero_smul, add_zero, sub_self, intervalIntegral.integral_zero]
    exact aestronglyMeasurable_zero
  · have hfn : (fun ω ↦ ∫ t in (0 : ℝ)..1, (1 - t) *
        (fderiv ℝ (fderiv ℝ h) (x + (t * σ) • η ω) (η ω) (η ω) - B (η ω) (η ω))) =
        fun ω ↦ (σ ^ 2)⁻¹ * (h (x + σ • η ω) - h x - σ * fderiv ℝ h x (η ω) -
          (σ ^ 2 / 2) * B (η ω) (η ω)) := by
      ext ω
      rw [taylor_second_order_remainder_loc h hh_c2 x (η ω) σ,
        inv_mul_cancel_left₀ (pow_ne_zero 2 hσ)]
    rw [hfn]
    have hcont_shift : Continuous (fun y : E ↦ h (x + σ • y)) :=
      hh_c2.continuous.comp (continuous_const.add (continuous_const.smul continuous_id))
    have h1 : AEStronglyMeasurable (fun ω ↦ h (x + σ • η ω) - h x) P :=
      (hcont_shift.comp_aestronglyMeasurable hη_meas).sub aestronglyMeasurable_const
    have h2 : AEStronglyMeasurable (fun ω ↦ σ * fderiv ℝ h x (η ω)) P :=
      ((fderiv ℝ h x).continuous.comp_aestronglyMeasurable hη_meas).const_mul σ
    have h3 : AEStronglyMeasurable (fun ω ↦ B (η ω) (η ω)) P :=
      (B.isBoundedBilinearMap.continuous.comp
        (continuous_id.prodMk continuous_id)).comp_aestronglyMeasurable hη_meas
    exact ((h1.sub h2).sub (h3.const_mul (σ ^ 2 / 2))).const_mul (σ ^ 2)⁻¹

private lemma secondDeriv_coord_integrable {d : ℕ} (P : Measure Ω)
    (η : Ω → EuclideanSpace ℝ (Fin d)) (hη_meas : AEStronglyMeasurable η P)
    (hη_sq : Integrable (fun ω ↦ ‖η ω‖ ^ 2) P) (i j : Fin d) :
    Integrable (fun ω ↦ η ω i * η ω j) P := by
  have hi := (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp_aestronglyMeasurable hη_meas
  have hj := (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).comp_aestronglyMeasurable hη_meas
  refine hη_sq.mono' (hi.mul hj) (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  calc |η ω i| * |η ω j| ≤ ‖η ω‖ * ‖η ω‖ :=
      mul_le_mul (PiLp.norm_apply_le (η ω) i) (PiLp.norm_apply_le (η ω) j)
        (abs_nonneg _) (norm_nonneg _)
    _ = ‖η ω‖ ^ 2 := by ring

/-- Conditional trace identity for the Hessian quadratic form on `EuclideanSpace ℝ (Fin d)`:
`P[fun ω ↦ D²h(x)(η ω, η ω) | m] =ᵐ[P] fun ω ↦ tr(hessianMatrix h x * condCovMatrix P m η ω)`.
-/
theorem condExp_secondDeriv_eq_trace_condCov {d : ℕ} (P : Measure Ω)
    (h : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d))
    (η : Ω → EuclideanSpace ℝ (Fin d))
    (hη_meas : AEStronglyMeasurable η P) (hη_sq : Integrable (fun ω ↦ ‖η ω‖ ^ 2) P)
    (m : MeasurableSpace Ω) :
    P[fun ω ↦ fderiv ℝ (fderiv ℝ h) x (η ω) (η ω) | m] =ᵐ[P]
      fun ω ↦ Matrix.trace (hessianMatrix h x * condCovMatrix P m η ω) := by
  let _ : MeasurableSpace Ω := mΩ
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  let B := fderiv ℝ (fderiv ℝ h) x
  have hexpand : ∀ ω : Ω, B (η ω) (η ω) =
      ∑ i : Fin d, ∑ j : Fin d, B (e i) (e j) * (η ω i * η ω j) := fun ω ↦ by
    have hη_eq : η ω = ∑ i : Fin d, η ω i • e i := (e.sum_repr (η ω)).symm
    conv_lhs => arg 1; rw [hη_eq]
    rw [map_sum, sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_apply]
    conv_lhs => arg 2; rw [hη_eq]
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, smul_eq_mul, smul_eq_mul]; ring
  have hij := secondDeriv_coord_integrable P η hη_meas hη_sq
  have hfun : (fun ω ↦ B (η ω) (η ω)) =
      fun ω ↦ ∑ i : Fin d, ∑ j : Fin d, B (e i) (e j) * (η ω i * η ω j) := funext hexpand
  change P[fun ω ↦ B (η ω) (η ω) | m] =ᵐ[P] _
  rw [hfun]
  have hsum1 : P[fun ω ↦ ∑ i : Fin d, ∑ j : Fin d, B (e i) (e j) * (η ω i * η ω j) | m] =ᵐ[P]
      ∑ i : Fin d, P[fun ω ↦ ∑ j : Fin d, B (e i) (e j) * (η ω i * η ω j) | m] := by
    have hfn : (fun ω ↦ ∑ i : Fin d, ∑ j : Fin d, B (e i) (e j) * (η ω i * η ω j)) =
        ∑ i : Fin d, fun ω ↦ ∑ j : Fin d, B (e i) (e j) * (η ω i * η ω j) := by
      ext ω; simp [Finset.sum_apply]
    rw [hfn]
    exact condExp_finsetSum (μ := P) (s := Finset.univ)
      (fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ (hij i j).const_mul _) m
  have hinner : ∀ i : Fin d,
      P[fun ω ↦ ∑ j : Fin d, B (e i) (e j) * (η ω i * η ω j) | m] =ᵐ[P]
        ∑ j : Fin d, B (e i) (e j) • P[fun ω ↦ η ω i * η ω j | m] := fun i ↦ by
    have hfn : (fun ω ↦ ∑ j : Fin d, B (e i) (e j) * (η ω i * η ω j)) =
        ∑ j : Fin d, fun ω ↦ B (e i) (e j) * (η ω i * η ω j) := by
      ext ω; simp [Finset.sum_apply]
    rw [hfn]
    have hs := condExp_finsetSum (μ := P) (s := Finset.univ)
      (fun j _ ↦ (hij i j).const_mul (B (e i) (e j))) m
    have hsm : ∀ j : Fin d, P[fun ω ↦ B (e i) (e j) * (η ω i * η ω j) | m] =ᵐ[P]
        B (e i) (e j) • P[fun ω ↦ η ω i * η ω j | m] :=
      fun j ↦ condExp_smul (B (e i) (e j)) (fun ω ↦ η ω i * η ω j) m
    filter_upwards [hs, ae_all_iff.mpr hsm] with ω hsω hsmω
    rw [hsω]; simp only [Finset.sum_apply]; exact Finset.sum_congr rfl fun j _ ↦ hsmω j
  filter_upwards [hsum1, ae_all_iff.mpr hinner] with ω hs1 hi1
  rw [hs1]
  simp only [Finset.sum_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply, hessianMatrix_apply,
    condCovMatrix_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hi1 i]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcomm : (fun ω' ↦ η ω' i * η ω' j) = fun ω' ↦ η ω' j * η ω' i :=
    funext fun _ ↦ mul_comm _ _
  change B (e i) (e j) * P[fun ω' ↦ η ω' i * η ω' j | m] ω =
    B (e i) (e j) * P[fun ω' ↦ η ω' j * η ω' i | m] ω
  rw [hcomm]

/-- For conditionally orientation-free `η` (`IsCondOrientationFree P m η σ₀`),
`P[fun ω ↦ D²h(x)(η ω, η ω) | m] =ᵐ[P] fun ω ↦ σ₀ ω ^ 2 * tr(hessianMatrix h x)`. -/
theorem condExp_secondDeriv_eq_smul_trace_of_isCondOrientationFree {d : ℕ} (P : Measure Ω)
    (h : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d))
    (η : Ω → EuclideanSpace ℝ (Fin d)) (σ₀ : Ω → ℝ)
    (hη_meas : AEStronglyMeasurable η P) (hη_sq : Integrable (fun ω ↦ ‖η ω‖ ^ 2) P)
    (m : MeasurableSpace Ω) (hη_of : IsCondOrientationFree P m η σ₀) :
    P[fun ω ↦ fderiv ℝ (fderiv ℝ h) x (η ω) (η ω) | m] =ᵐ[P]
      fun ω ↦ σ₀ ω ^ 2 * Matrix.trace (hessianMatrix h x) := by
  have htr := condExp_secondDeriv_eq_trace_condCov P h x η hη_meas hη_sq m
  have hcov : ∀ᵐ ω ∂P, ∀ i j : Fin d,
      condCovMatrix P m η ω i j = if i = j then σ₀ ω ^ 2 else 0 :=
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ (isCondOrientationFree_iff.mp hη_of).2 i j
  filter_upwards [htr, hcov] with ω hω1 hω2
  rw [hω1]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · rw [hω2 i i, ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne, mul_comm]
  · intro j _ hji; rw [hω2 j i, ite_eq_right_iff.mpr fun heq ↦ absurd heq hji, mul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma condExp_radialRemainder_eq_loc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (P : Measure Ω) [IsFiniteMeasure P]
    (h : E → ℝ) (x : E) (hh_c2 : ContDiff ℝ 2 h)
    (η : Ω → E) (hη_meas : AEStronglyMeasurable η P)
    (hη_sq : Integrable (fun ω ↦ ‖η ω‖ ^ 2) P)
    (m : MeasurableSpace Ω) (hη_mean : P[η | m] =ᵐ[P] 0) (σ : ℝ)
    (hW_int : Integrable (fun ω ↦ ∫ t in (0 : ℝ)..1, (1 - t) *
      (fderiv ℝ (fderiv ℝ h) (x + (t * σ) • η ω) (η ω) (η ω) -
        fderiv ℝ (fderiv ℝ h) x (η ω) (η ω))) P) :
    P[fun ω' ↦ h (x + σ • η ω') - h x | m] -
      (σ ^ 2 / 2) • P[fun ω' ↦ fderiv ℝ (fderiv ℝ h) x (η ω') (η ω') | m] =ᵐ[P]
    (σ ^ 2) • P[fun ω' ↦ ∫ t in (0 : ℝ)..1, (1 - t) *
      (fderiv ℝ (fderiv ℝ h) (x + (t * σ) • η ω') (η ω') (η ω') -
        fderiv ℝ (fderiv ℝ h) x (η ω') (η ω')) | m] := by
  let _ : MeasurableSpace Ω := mΩ
  let B := fderiv ℝ (fderiv ℝ h) x
  let W : Ω → ℝ := fun ω ↦ ∫ t in (0 : ℝ)..1, (1 - t) *
    (fderiv ℝ (fderiv ℝ h) (x + (t * σ) • η ω) (η ω) (η ω) -
      fderiv ℝ (fderiv ℝ h) x (η ω) (η ω))
  have hη_int : Integrable η P := integrable_of_norm_sq_loc P hη_meas hη_sq
  have hB_meas : AEStronglyMeasurable (fun ω ↦ B (η ω) (η ω)) P :=
    (B.isBoundedBilinearMap.continuous.comp
      (continuous_id.prodMk continuous_id)).comp_aestronglyMeasurable hη_meas
  have hB_int : Integrable (fun ω ↦ B (η ω) (η ω)) P :=
    (hη_sq.const_mul ‖B‖).mono' hB_meas
      (Eventually.of_forall fun ω ↦ clm_bilin_norm_le_loc B le_rfl _)
  have h1_int : Integrable (fun ω ↦ σ * fderiv ℝ h x (η ω)) P :=
    ((fderiv ℝ h x).integrable_comp hη_int).const_mul σ
  let f₁ : Ω → ℝ := fun ω ↦ σ * fderiv ℝ h x (η ω)
  let f₂ : Ω → ℝ := fun ω ↦ (σ ^ 2 / 2) * B (η ω) (η ω)
  let f₃ : Ω → ℝ := fun ω ↦ σ ^ 2 * W ω
  have hfun : (fun ω ↦ h (x + σ • η ω) - h x) = (f₁ + f₂) + f₃ := by
    ext ω; have hid := taylor_second_order_remainder_loc h hh_c2 x (η ω) σ
    dsimp [f₁, f₂, f₃, W, B] at *; linarith
  have hce_zero : P[f₁ | m] =ᵐ[P] 0 := by
    filter_upwards [condExp_smul σ (fun ω' ↦ fderiv ℝ h x (η ω')) m,
      (fderiv ℝ h x).comp_condExp_comm hη_int (m := m), hη_mean] with ω h1 h2 h3
    change P[f₁ | m] ω = σ * P[(fderiv ℝ h x) ∘ η | m] ω at h1
    rw [h1, ← h2]
    simp only [Function.comp_apply, Pi.zero_apply] at h3 ⊢; rw [h3, map_zero, mul_zero]
  have hce1 := condExp_add (h1_int.add (hB_int.const_mul (σ ^ 2 / 2))) (hW_int.const_mul (σ ^ 2)) m
  have hce2 := condExp_add h1_int (hB_int.const_mul (σ ^ 2 / 2)) m
  have hs2 : P[f₂ | m] =ᵐ[P] fun ω ↦ (σ ^ 2 / 2) * P[fun ω' ↦ B (η ω') (η ω') | m] ω :=
    condExp_smul (σ ^ 2 / 2) (fun ω' ↦ B (η ω') (η ω')) m
  have hs3 : P[f₃ | m] =ᵐ[P] fun ω ↦ σ ^ 2 * P[W | m] ω := condExp_smul (σ ^ 2) W m
  filter_upwards [hce1, hce2, hce_zero, hs2, hs3] with ω ha1 ha2 hz hs2' hs3'
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  change P[fun ω' ↦ h (x + σ • η ω') - h x | m] ω -
      (σ ^ 2 / 2) * P[fun ω' ↦ B (η ω') (η ω') | m] ω =
    σ ^ 2 * P[W | m] ω
  have ha1' : P[(f₁ + f₂) + f₃ | m] ω = P[f₁ + f₂ | m] ω + P[f₃ | m] ω := ha1
  have ha2' : P[f₁ + f₂ | m] ω = P[f₁ | m] ω + P[f₂ | m] ω := ha2
  have hz' : P[f₁ | m] ω = 0 := hz
  rw [hfun, ha1', ha2', hz', zero_add, hs2', hs3', add_sub_cancel_left]

/-- **Repaired conditional second-order radialization (`o(σ^2)` form)** in `L¹(P)`: under global
`C^2` regularity with bounded second derivative `‖D²h(y)‖ ≤ M`, `L^2`-integrability
`𝔼[‖η‖^2] < ∞`, and conditional zero mean `P[η | m] =ᵐ[P] 0`, the conditional remainder
`R(σ) = P[fun ω ↦ h(x + σ • η ω) - h x | m] - (σ^2 / 2) • P[fun ω ↦ D²h(x)(η ω, η ω) | m]`
satisfies `𝔼‖R(σ)‖ = o(σ^2)` as `σ → 0`. -/
theorem radialization_conditional_littleO_repaired
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (P : Measure Ω) [IsFiniteMeasure P] (h : E → ℝ) (x : E) (hh_c2 : ContDiff ℝ 2 h)
    (hh_bdd : ∃ M : ℝ, ∀ y : E, ‖fderiv ℝ (fderiv ℝ h) y‖ ≤ M)
    (η : Ω → E) (hη_meas : AEStronglyMeasurable η P)
    (hη_sq : Integrable (fun ω ↦ ‖η ω‖ ^ 2) P)
    {m : MeasurableSpace Ω} (_hm : m ≤ mΩ) (hη_mean : P[η | m] =ᵐ[P] 0) :
    Asymptotics.IsLittleO (𝓝 (0 : ℝ))
      (fun σ : ℝ ↦ ∫ ω,
        |P[fun ω' ↦ h (x + σ • η ω') - h x | m] ω -
          (σ ^ 2 / 2) * P[fun ω' ↦ fderiv ℝ (fderiv ℝ h) x (η ω') (η ω') | m] ω| ∂P)
      (fun σ : ℝ ↦ σ ^ 2) := by
  let _ : MeasurableSpace Ω := mΩ
  obtain ⟨M, hM⟩ := hh_bdd
  let M' : ℝ := max M 0
  have hM' : ∀ y : E, ‖fderiv ℝ (fderiv ℝ h) y‖ ≤ M' := fun y ↦ (hM y).trans (le_max_left M 0)
  let W : ℝ → E → ℝ := fun σ u ↦ ∫ t in (0 : ℝ)..1, (1 - t) *
    (fderiv ℝ (fderiv ℝ h) (x + (t * σ) • u) u u - fderiv ℝ (fderiv ℝ h) x u u)
  have hW_bound : ∀ σ u, ‖W σ u‖ ≤ M' * ‖u‖ ^ 2 := fun σ u ↦ by
    have hnorm : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
        ‖(1 - t) * (fderiv ℝ (fderiv ℝ h) (x + (t * σ) • u) u u -
          fderiv ℝ (fderiv ℝ h) x u u)‖ ≤ (1 - t) * (2 * M' * ‖u‖ ^ 2) := fun t ht ↦ by
      rw [Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht
      have ht0 : 0 ≤ 1 - t := sub_nonneg.2 ht.2
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg ht0]
      refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) ht0
      linarith [clm_bilin_norm_le_loc _ (hM' (x + (t * σ) • u)) u,
        clm_bilin_norm_le_loc (fderiv ℝ (fderiv ℝ h) x) (hM' x) u]
    have hint_b : ∫ t in (0 : ℝ)..1, (1 - t) * (2 * M' * ‖u‖ ^ 2) = M' * ‖u‖ ^ 2 := by
      rw [intervalIntegral.integral_mul_const, integral_one_sub_loc]; ring
    exact (intervalIntegral.norm_integral_le_of_norm_le (zero_le_one : (0 : ℝ) ≤ 1)
      (Eventually.of_forall fun t ht ↦ hnorm t (Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ ht))
      (((continuous_const.sub continuous_id).mul
        continuous_const).intervalIntegrable 0 1)).trans_eq hint_b
  have hW_meas : ∀ σ : ℝ, AEStronglyMeasurable (fun ω ↦ W σ (η ω)) P :=
    fun σ ↦ aestronglyMeasurable_radialRemainder_loc P h hh_c2 x η hη_meas σ
  have hW_tendsto : ∀ u : E, Tendsto (fun σ : ℝ ↦ W σ u) (𝓝 0) (𝓝 0) := fun u ↦ by
    have hcont_f2 := (hh_c2.fderiv_right (m := 1) le_rfl).continuous_fderiv (by decide)
    have hint_meas : ∀ σ : ℝ, AEStronglyMeasurable
        (fun t : ℝ ↦ (1 - t) *
          (fderiv ℝ (fderiv ℝ h) (x + (t * σ) • u) u u - fderiv ℝ (fderiv ℝ h) x u u))
        (volume.restrict (Set.uIoc 0 1)) := fun σ ↦
      ((continuous_const.sub continuous_id).mul
        ((((hcont_f2.comp (continuous_const.add ((continuous_id.mul continuous_const).smul
          continuous_const))).clm_apply continuous_const).clm_apply continuous_const).sub
          continuous_const)).aestronglyMeasurable
    have hbound : ∀ σ : ℝ, ∀ᵐ t ∂volume, t ∈ Set.uIoc (0 : ℝ) 1 →
        ‖(1 - t) * (fderiv ℝ (fderiv ℝ h) (x + (t * σ) • u) u u -
          fderiv ℝ (fderiv ℝ h) x u u)‖ ≤ 2 * M' * ‖u‖ ^ 2 := fun σ ↦
      Eventually.of_forall fun t ht ↦ by
        rw [Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht
        have ht0 : 0 ≤ 1 - t := sub_nonneg.2 ht.2
        rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg ht0]
        have hsub : ‖fderiv ℝ (fderiv ℝ h) (x + (t * σ) • u) u u -
            fderiv ℝ (fderiv ℝ h) x u u‖ ≤ 2 * M' * ‖u‖ ^ 2 :=
          (norm_sub_le _ _).trans (by
            linarith [clm_bilin_norm_le_loc _ (hM' (x + (t * σ) • u)) u,
              clm_bilin_norm_le_loc (fderiv ℝ (fderiv ℝ h) x) (hM' x) u])
        exact (mul_le_mul (sub_le_self 1 ht.1.le) hsub (norm_nonneg _) zero_le_one).trans_eq
          (one_mul _)
    have hpt : ∀ᵐ t ∂volume, t ∈ Set.uIoc (0 : ℝ) 1 →
        Tendsto (fun σ : ℝ ↦ (1 - t) *
          (fderiv ℝ (fderiv ℝ h) (x + (t * σ) • u) u u - fderiv ℝ (fderiv ℝ h) x u u))
          (𝓝 0) (𝓝 0) :=
      Eventually.of_forall fun t _ ↦ by
        have harg : Tendsto (fun σ : ℝ ↦ x + (t * σ) • u) (𝓝 0) (𝓝 x) := by
          have hc : Continuous (fun σ : ℝ ↦ x + (t * σ) • u) :=
            continuous_const.add ((continuous_const.mul continuous_id).smul continuous_const)
          convert hc.tendsto 0 using 1; simp
        have hc : Continuous (fun T : E →L[ℝ] E →L[ℝ] ℝ ↦ T u u) :=
          (ContinuousLinearMap.apply ℝ ℝ u).continuous.comp
            (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) u).continuous
        have hf2t : Tendsto (fun σ : ℝ ↦ fderiv ℝ (fderiv ℝ h) (x + (t * σ) • u) u u)
            (𝓝 0) (𝓝 (fderiv ℝ (fderiv ℝ h) x u u)) :=
          (hc.tendsto _).comp ((hcont_f2.tendsto x).comp harg)
        have hsub0 : Tendsto (fun σ : ℝ ↦ fderiv ℝ (fderiv ℝ h) (x + (t * σ) • u) u u -
            fderiv ℝ (fderiv ℝ h) x u u) (𝓝 0) (𝓝 0) := by
          simpa only [sub_self] using hf2t.sub_const (fderiv ℝ (fderiv ℝ h) x u u)
        simpa only [mul_zero] using (tendsto_const_nhds (x := 1 - t)).mul hsub0
    simpa [W] using intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ 2 * M' * ‖u‖ ^ 2) (Eventually.of_forall hint_meas)
      (Eventually.of_forall hbound) intervalIntegrable_const hpt
  have houter : Tendsto (fun σ : ℝ ↦ ∫ ω, ‖W σ (η ω)‖ ∂P) (𝓝 0) (𝓝 0) := by
    have htend := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun ω ↦ M' * ‖η ω‖ ^ 2) (Eventually.of_forall fun σ ↦ (hW_meas σ).norm)
      (Eventually.of_forall fun σ ↦ Eventually.of_forall fun ω ↦
        (by rw [Real.norm_eq_abs, abs_norm]; exact hW_bound σ (η ω)))
      (hη_sq.const_mul M') (Eventually.of_forall fun ω ↦ (hW_tendsto (η ω)).norm)
    simpa using htend
  refine Asymptotics.isLittleO_iff.2 fun c hc ↦ ?_
  filter_upwards [houter.eventually (Metric.ball_mem_nhds 0 hc)] with σ hσ
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)] at hσ
  have hW_int : Integrable (fun ω ↦ W σ (η ω)) P :=
    (hη_sq.const_mul M').mono' (hW_meas σ) (Eventually.of_forall fun ω ↦ hW_bound σ (η ω))
  have hce_int_eq :
      ∫ ω, |P[fun ω' ↦ h (x + σ • η ω') - h x | m] ω -
        (σ ^ 2 / 2) * P[fun ω' ↦ fderiv ℝ (fderiv ℝ h) x (η ω') (η ω') | m] ω| ∂P =
      ∫ ω, ‖σ ^ 2 * P[fun ω' ↦ W σ (η ω') | m] ω‖ ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [condExp_radialRemainder_eq_loc P h x hh_c2 η hη_meas hη_sq m hη_mean σ hW_int]
      with ω hω
    simpa only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs] using congrArg abs hω
  have hnn : 0 ≤ ∫ ω, |P[fun ω' ↦ h (x + σ • η ω') - h x | m] ω -
      (σ ^ 2 / 2) * P[fun ω' ↦ fderiv ℝ (fderiv ℝ h) x (η ω') (η ω') | m] ω| ∂P :=
    integral_nonneg fun _ ↦ abs_nonneg _
  have hle_W : ∫ ω, ‖σ ^ 2 * P[fun ω' ↦ W σ (η ω') | m] ω‖ ∂P ≤ σ ^ 2 * ∫ ω, ‖W σ (η ω)‖ ∂P := by
    calc ∫ ω, ‖σ ^ 2 * P[fun ω' ↦ W σ (η ω') | m] ω‖ ∂P
        = σ ^ 2 * ∫ ω, ‖P[fun ω' ↦ W σ (η ω') | m] ω‖ ∂P := by
          simp_rw [norm_mul, Real.norm_eq_abs, abs_sq, integral_const_mul]
      _ ≤ σ ^ 2 * ∫ ω, ‖W σ (η ω)‖ ∂P :=
          mul_le_mul_of_nonneg_left (integral_norm_condExp_le (fun ω' ↦ W σ (η ω'))) (sq_nonneg σ)
  rw [Real.norm_eq_abs, abs_of_nonneg hnn, hce_int_eq, Real.norm_eq_abs, abs_sq]
  calc ∫ ω, ‖σ ^ 2 * P[fun ω' ↦ W σ (η ω') | m] ω‖ ∂P
      ≤ σ ^ 2 * ∫ ω, ‖W σ (η ω)‖ ∂P := hle_W
    _ ≤ σ ^ 2 * c := mul_le_mul_of_nonneg_left hσ.le (sq_nonneg σ)
    _ = c * σ ^ 2 := mul_comm _ _

/-- **Repaired conditional second-order radialization (`O(σ^3)` form)**: under global `C^2`
regularity with globally `L`-Lipschitz second derivative `D²h` and finite third moment
`𝔼[‖η‖^3] < ∞` (`P[η | m] =ᵐ[P] 0`), the conditional expansion holds almost surely with explicit
pointwise bound `|R(σ) ω| ≤ (L / 2) * |σ|^3 * P[‖η‖^3 | m] ω` (hence `𝔼|R(σ)| = O(σ^3)`). -/
theorem radialization_conditional_bigO_repaired
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (P : Measure Ω) [IsFiniteMeasure P] (h : E → ℝ) (x : E) (hh_c2 : ContDiff ℝ 2 h)
    {L : ℝ} (hL_nn : 0 ≤ L)
    (hh_lip : ∀ y₁ y₂ : E, ‖fderiv ℝ (fderiv ℝ h) y₁ - fderiv ℝ (fderiv ℝ h) y₂‖ ≤ L * ‖y₁ - y₂‖)
    (η : Ω → E) (hη_meas : AEStronglyMeasurable η P)
    (hη_cube : Integrable (fun ω ↦ ‖η ω‖ ^ 3) P)
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) (hη_mean : P[η | m] =ᵐ[P] 0) :
    (∀ σ : ℝ, ∀ᵐ ω ∂P,
      |P[fun ω' ↦ h (x + σ • η ω') - h x | m] ω -
        (σ ^ 2 / 2) * P[fun ω' ↦ fderiv ℝ (fderiv ℝ h) x (η ω') (η ω') | m] ω| ≤
      ((L / 2) * P[fun ω' ↦ ‖η ω'‖ ^ 3 | m] ω) * |σ| ^ 3) ∧
    Asymptotics.IsBigO (𝓝 (0 : ℝ))
      (fun σ : ℝ ↦ ∫ ω,
        |P[fun ω' ↦ h (x + σ • η ω') - h x | m] ω -
          (σ ^ 2 / 2) * P[fun ω' ↦ fderiv ℝ (fderiv ℝ h) x (η ω') (η ω') | m] ω| ∂P)
      (fun σ : ℝ ↦ σ ^ 3) := by
  let _ : MeasurableSpace Ω := mΩ
  have hη_sq := integrable_norm_sq_of_cube_loc P hη_meas hη_cube
  let W : ℝ → E → ℝ := fun σ u ↦ ∫ t in (0 : ℝ)..1, (1 - t) *
    (fderiv ℝ (fderiv ℝ h) (x + (t * σ) • u) u u - fderiv ℝ (fderiv ℝ h) x u u)
  have hW_bound : ∀ σ u, |W σ u| ≤ (L * |σ| / 2) * ‖u‖ ^ 3 := fun σ u ↦ by
    have hnorm : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
        ‖(1 - t) * (fderiv ℝ (fderiv ℝ h) (x + (t * σ) • u) u u -
          fderiv ℝ (fderiv ℝ h) x u u)‖ ≤ (1 - t) * (L * |σ| * ‖u‖ ^ 3) := fun t ht ↦ by
      rw [Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht
      have ht0 : 0 ≤ 1 - t := sub_nonneg.2 ht.2
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg ht0]
      refine mul_le_mul_of_nonneg_left ?_ ht0
      have hlip_pt : ‖fderiv ℝ (fderiv ℝ h) (x + (t * σ) • u) - fderiv ℝ (fderiv ℝ h) x‖ ≤
          L * (|σ| * ‖u‖) := by
        calc ‖fderiv ℝ (fderiv ℝ h) (x + (t * σ) • u) - fderiv ℝ (fderiv ℝ h) x‖
            ≤ L * ‖(x + (t * σ) • u) - x‖ := hh_lip _ x
          _ = L * (|t| * |σ| * ‖u‖) := by
              rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_mul, mul_assoc]
          _ ≤ L * (1 * |σ| * ‖u‖) := by gcongr; rw [abs_of_nonneg ht.1.le]; exact ht.2
          _ = L * (|σ| * ‖u‖) := by ring
      calc ‖fderiv ℝ (fderiv ℝ h) (x + (t * σ) • u) u u - fderiv ℝ (fderiv ℝ h) x u u‖
          = ‖(fderiv ℝ (fderiv ℝ h) (x + (t * σ) • u) - fderiv ℝ (fderiv ℝ h) x) u u‖ := rfl
        _ ≤ (L * (|σ| * ‖u‖)) * ‖u‖ ^ 2 := clm_bilin_norm_le_loc _ hlip_pt u
        _ = L * |σ| * ‖u‖ ^ 3 := by ring
    have hint_b : ∫ t in (0 : ℝ)..1, (1 - t) * (L * |σ| * ‖u‖ ^ 3) = (L * |σ| / 2) * ‖u‖ ^ 3 := by
      rw [intervalIntegral.integral_mul_const, integral_one_sub_loc]; ring
    calc |W σ u| = ‖W σ u‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ t in (0 : ℝ)..1, (1 - t) * (L * |σ| * ‖u‖ ^ 3) :=
          intervalIntegral.norm_integral_le_of_norm_le (zero_le_one : (0 : ℝ) ≤ 1)
            (Eventually.of_forall fun t ht ↦
              hnorm t (Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ ht))
            (((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable 0 1)
      _ = (L * |σ| / 2) * ‖u‖ ^ 3 := hint_b
  have hpt : ∀ σ : ℝ, ∀ᵐ ω ∂P,
      |P[fun ω' ↦ h (x + σ • η ω') - h x | m] ω -
        (σ ^ 2 / 2) * P[fun ω' ↦ fderiv ℝ (fderiv ℝ h) x (η ω') (η ω') | m] ω| ≤
      ((L / 2) * P[fun ω' ↦ ‖η ω'‖ ^ 3 | m] ω) * |σ| ^ 3 := fun σ ↦ by
    have hW_int : Integrable (fun ω ↦ W σ (η ω)) P :=
      (hη_cube.const_mul (L * |σ| / 2)).mono'
        (aestronglyMeasurable_radialRemainder_loc P h hh_c2 x η hη_meas σ)
        (Eventually.of_forall fun ω ↦ by simpa only [Real.norm_eq_abs] using hW_bound σ (η ω))
    have hsm : P[fun ω' ↦ (L * |σ| / 2) * ‖η ω'‖ ^ 3 | m] =ᵐ[P]
        fun ω ↦ (L * |σ| / 2) * P[fun ω' ↦ ‖η ω'‖ ^ 3 | m] ω :=
      condExp_smul (L * |σ| / 2) (fun ω' ↦ ‖η ω'‖ ^ 3) m
    have hce_pos : P[fun ω' ↦ W σ (η ω') | m] ≤ᵐ[P]
        fun ω ↦ (L * |σ| / 2) * P[fun ω' ↦ ‖η ω'‖ ^ 3 | m] ω := by
      have hm_le := condExp_mono hW_int (hη_cube.const_mul (L * |σ| / 2))
        (Eventually.of_forall fun ω ↦ (le_abs_self _).trans (hW_bound σ (η ω))) (m := m)
      filter_upwards [hm_le, hsm] with ω h1 h2; rw [h2] at h1; exact h1
    have hce_neg : P[fun ω' ↦ -W σ (η ω') | m] ≤ᵐ[P]
        fun ω ↦ (L * |σ| / 2) * P[fun ω' ↦ ‖η ω'‖ ^ 3 | m] ω := by
      have hm_le := condExp_mono hW_int.neg (hη_cube.const_mul (L * |σ| / 2))
        (Eventually.of_forall fun ω ↦ (neg_le_abs _).trans (hW_bound σ (η ω))) (m := m)
      filter_upwards [hm_le, hsm] with ω h1 h2; rw [h2] at h1; exact h1
    filter_upwards [condExp_radialRemainder_eq_loc P h x hh_c2 η hη_meas hη_sq m hη_mean σ hW_int,
      hce_pos, hce_neg, condExp_neg (fun ω' ↦ W σ (η ω')) m] with ω hω hp hn hneg
    have hneg' : P[fun ω' ↦ -W σ (η ω') | m] ω = -P[fun ω' ↦ W σ (η ω') | m] ω := hneg
    rw [hneg'] at hn
    have habs : |P[fun ω' ↦ W σ (η ω') | m] ω| ≤
        (L * |σ| / 2) * P[fun ω' ↦ ‖η ω'‖ ^ 3 | m] ω := abs_le.2 ⟨by linarith, hp⟩
    have hω' : P[fun ω' ↦ h (x + σ • η ω') - h x | m] ω -
        (σ ^ 2 / 2) * P[fun ω' ↦ fderiv ℝ (fderiv ℝ h) x (η ω') (η ω') | m] ω =
        σ ^ 2 * P[fun ω' ↦ W σ (η ω') | m] ω := hω
    have hrem : |P[fun ω' ↦ h (x + σ • η ω') - h x | m] ω -
        (σ ^ 2 / 2) * P[fun ω' ↦ fderiv ℝ (fderiv ℝ h) x (η ω') (η ω') | m] ω| =
        |σ| ^ 2 * |P[fun ω' ↦ W σ (η ω') | m] ω| := by
      rw [hω', abs_mul, abs_sq, sq_abs]
    rw [hrem]
    calc |σ| ^ 2 * |P[fun ω' ↦ W σ (η ω') | m] ω|
        ≤ |σ| ^ 2 * ((L * |σ| / 2) * P[fun ω' ↦ ‖η ω'‖ ^ 3 | m] ω) :=
          mul_le_mul_of_nonneg_left habs (sq_nonneg |σ|)
      _ = ((L / 2) * P[fun ω' ↦ ‖η ω'‖ ^ 3 | m] ω) * |σ| ^ 3 := by ring
  refine ⟨hpt, Asymptotics.isBigO_iff.2
    ⟨(L / 2) * ∫ ω, ‖η ω‖ ^ 3 ∂P, Eventually.of_forall fun σ ↦ ?_⟩⟩
  let g : Ω → ℝ := fun ω ↦ |P[fun ω' ↦ h (x + σ • η ω') - h x | m] ω -
    (σ ^ 2 / 2) * P[fun ω' ↦ fderiv ℝ (fderiv ℝ h) x (η ω') (η ω') | m] ω|
  have hg_nn : 0 ≤ ∫ ω, g ω ∂P := integral_nonneg fun _ ↦ abs_nonneg _
  have hg_int : Integrable g P :=
    ((integrable_condExp (m := m) (μ := P) (f := fun ω' ↦ h (x + σ • η ω') - h x)).sub
      (integrable_condExp.const_mul _)).abs
  have hrhs_int : Integrable (fun ω ↦ ((L / 2) * P[fun ω' ↦ ‖η ω'‖ ^ 3 | m] ω) * |σ| ^ 3) P :=
    (integrable_condExp.const_mul (L / 2)).mul_const (|σ| ^ 3)
  have hle_int := integral_mono_ae hg_int hrhs_int (hpt σ)
  have hrhs_eq : ∫ ω, ((L / 2) * P[fun ω' ↦ ‖η ω'‖ ^ 3 | m] ω) * |σ| ^ 3 ∂P =
      ((L / 2) * ∫ ω, ‖η ω‖ ^ 3 ∂P) * |σ| ^ 3 := by
    rw [integral_mul_const, integral_const_mul, integral_condExp hm]
  rw [Real.norm_eq_abs, abs_of_nonneg hg_nn, Real.norm_eq_abs, abs_pow]
  exact hle_int.trans_eq hrhs_eq

/-- Secure quotient manifold `ℳ_Pi = {q ∈ X / Pi | B_Pi_q q ≤ ε_budget}` for boundary-observed
side-channel hardening: states whose quotient-level leakage does not exceed `ε_budget`. -/
def sideChannelSecureManifold {X : Type u} [MeasurableSpace X]
    (Pi : Set (ObserverChannel.{u, v} X)) (B_q : ObsQuotient X Pi → ℝ) (ε_budget : ℝ) :
    SecureQuotientManifold X Pi where
  carrier := {q | B_q q ≤ ε_budget}

/-- Membership characterization for `sideChannelSecureManifold`. -/
@[simp, grind =]
theorem mem_sideChannelSecureManifold_iff {X : Type u} [MeasurableSpace X]
    {Pi : Set (ObserverChannel.{u, v} X)} {B_q : ObsQuotient X Pi → ℝ} {ε_budget : ℝ}
    {q : ObsQuotient X Pi} :
    q ∈ (sideChannelSecureManifold Pi B_q ε_budget).carrier ↔ B_q q ≤ ε_budget := by exact Iff.rfl

/-- **Boundary-observed side-channel hardening**: on `EuclideanSpace ℝ (Fin d)` with observer
quotient `Pi`, separating boundary gap `B_Pi` for `M_Pi`, boundary-consistent oracle-free
surrogate `z_k`, and orientation-free excitation `η_k` (`IsOrientationFree P ℱ η σ`), (1)
directional cancellation kills `P[⟪g k, η k⟫ | ℱ k] =ᵐ[P] 0` for every square-integrable
`ℱ k`-measurable `g k`; (2) conditional second-order radialization holds for every `C^2`
Lipschitz-Hessian observable `h`; (3) under summable residuals `boundary_bounded_quotient_security`
and `cryptographic_advantage_boundary_consequence` drive `z_k → 0`, `B_Pi(x_k) → 0`,
`dist(q_Pi(x_k), M_Pi) → 0`, and `Adv_k(x_k) → 0` a.s.; (4) under persistent monitor noise
`χ_k ≤ᵐ[P] χ_bar` and `iss_leakage_floor_of_dissipative`, `limsup 𝔼[z_k] ≤ r_star`. -/
theorem boundaryObservedSideChannelHardening {d : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ)
    (Pi : Set (ObserverChannel.{0, v} (EuclideanSpace ℝ (Fin d))))
    [PseudoMetricSpace (ObsQuotient (EuclideanSpace ℝ (Fin d)) Pi)]
    (M_Pi : Set (ObsQuotient (EuclideanSpace ℝ (Fin d)) Pi))
    (B_Pi : EuclideanSpace ℝ (Fin d) → ℝ)
    (x g η : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (σ : ℕ → Ω → ℝ)
    (z : ℕ → Ω → ℝ) (φ : ℝ → ℝ) (a : ℕ → ℝ) (χ : ℕ → Ω → ℝ)
    (Adv : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (L_A : ℝ) (ρ : ℕ → ℝ)
    (hB : IsSeparatingQuotientBoundaryGap Pi M_Pi B_Pi)
    (hz : IsOracleFreeQuotientSurrogate P ℱ z) (hcons : IsBoundaryConsistent P z B_Pi x)
    (hη_meas : ∀ k, AEStronglyMeasurable (η k) P)
    (hη_cube : ∀ k, Integrable (fun ω ↦ ‖η k ω‖ ^ 3) P)
    (hη_of : IsOrientationFree P ℱ η σ)
    (hg_adp : StronglyAdapted ℱ g) (hg_sq : ∀ k, Integrable (fun ω ↦ ‖g k ω‖ ^ 2) P)
    (hLA : 0 ≤ L_A) (hρ_nn : ∀ k, 0 ≤ ρ k)
    (hρ_bdd : IsBoundedUnder (· ≤ ·) atTop ρ)
    (hAdv_nn : ∀ k s, 0 ≤ Adv k s) (hAdv_le : ∀ k s, Adv k s ≤ L_A * B_Pi s + ρ k) :
    (∀ k, P[fun ω ↦ ⟪g k ω, η k ω⟫_ℝ | ℱ k] =ᵐ[P] 0) ∧
    (∀ (k : ℕ) (h : EuclideanSpace ℝ (Fin d) → ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
      (L : ℝ), ContDiff ℝ 2 h → 0 ≤ L →
      (∀ y₁ y₂, ‖fderiv ℝ (fderiv ℝ h) y₁ - fderiv ℝ (fderiv ℝ h) y₂‖ ≤ L * ‖y₁ - y₂‖) →
      Asymptotics.IsBigO (𝓝 (0 : ℝ))
        (fun σ₀ : ℝ ↦ ∫ ω,
          |P[fun ω' ↦ h (x₀ + σ₀ • η k ω') - h x₀ | ℱ k] ω -
            (σ₀ ^ 2 / 2) * P[fun ω' ↦ fderiv ℝ (fderiv ℝ h) x₀ (η k ω') (η k ω') | ℱ k] ω| ∂P)
        (fun σ₀ : ℝ ↦ σ₀ ^ 3)) ∧
    (IsQuotientBoundaryDissipative P ℱ z φ a χ →
      (∀ᵐ ω ∂P, Tendsto (fun k ↦ z k ω) atTop (𝓝 0)) ∧
        (∀ᵐ ω ∂P, Tendsto (fun k ↦ B_Pi (x k ω)) atTop (𝓝 0)) ∧
        (∀ᵐ ω ∂P, Tendsto (fun k ↦ Metric.infDist (quotientMap Pi (x k ω)) M_Pi) atTop (𝓝 0)) ∧
        (Tendsto ρ atTop (𝓝 0) → ∀ᵐ ω ∂P, Tendsto (fun k ↦ Adv k (x k ω)) atTop (𝓝 0))) ∧
    (∀ a₀ χ_bar r_star : ℝ, Continuous φ → StrictMonoOn φ (Ici 0) → ConvexOn ℝ (Ici 0) φ →
      φ 0 = 0 → 0 < a₀ → (∀ k, a₀ ≤ a k) → (∀ k, χ k ≤ᵐ[P] fun _ ↦ χ_bar) →
      0 ≤ r_star → φ r_star = χ_bar / a₀ →
      (∀ k, P[z (k + 1) | ℱ k] ≤ᵐ[P] fun ω ↦ z k ω - a k * φ (z k ω) + χ k ω) →
      (∀ u y, 0 ≤ u → u ≤ y → u - a₀ * φ u ≤ y - a₀ * φ y) →
      Filter.limsup (fun k ↦ ∫ ω, z k ω ∂P) atTop ≤ r_star) := by
  have hη_sq : ∀ k, Integrable (fun ω ↦ ‖η k ω‖ ^ 2) P :=
    fun k ↦ integrable_norm_sq_of_cube_loc P (hη_meas k) (hη_cube k)
  refine ⟨fun k ↦ directional_cancellation P ℱ g η σ hg_adp hg_sq hη_meas hη_sq hη_of k,
    fun k h x₀ L hc2 hL hlip ↦ (radialization_conditional_bigO_repaired P h x₀ hc2 hL hlip
      (η k) (hη_meas k) (hη_cube k) (ℱ.le k) ((isCondOrientationFree_iff.mp (hη_of k)).1)).2,
    fun hdiss ↦ ?_, fun a₀ χ_bar r_star hφc hφm hφv hφ0 ha₀ hak hχb hr0 hreq hd hno ↦ ?_⟩
  · obtain ⟨hz0, hB0, hdist0⟩ :=
      boundary_bounded_quotient_security P ℱ Pi M_Pi B_Pi x z φ a χ hB hz hcons hdiss
    have ⟨_, _, hAdv0⟩ := cryptographic_advantage_boundary_consequence P ℱ Pi M_Pi B_Pi
      x z φ a χ Adv L_A ρ hB hz hcons hdiss hLA hρ_nn hρ_bdd hAdv_nn hAdv_le
    exact ⟨hz0, hB0, hdist0, hAdv0⟩
  · have ⟨_, hz_nn, hz_int⟩ := isOracleFreeQuotientSurrogate_iff.mp hz
    exact (iss_leakage_floor_of_dissipative P ℱ z hz_nn hz_int φ hφc hφm hφv hφ0
      a χ a₀ χ_bar r_star ha₀ hak hχb hr0 hreq hd hno).2

/-- Concrete non-vacuous witness of orientation-free excitation and side-channel hardening on
`EuclideanSpace ℝ (Fin 1)` with `rademacherBoolMeasure`: `η b = (if b then 1 else -1) • e₀`
is unconditionally orientation-free with `σ = 1` and annihilates every linear projection. -/
theorem sideChannelHardening_concrete_witness :
    ∃ (η : Bool → EuclideanSpace ℝ (Fin 1)),
      IsUncondOrientationFree rademacherBoolMeasure η 1 ∧
      ∀ g : EuclideanSpace ℝ (Fin 1), ∫ b, ⟪g, η b⟫_ℝ ∂rademacherBoolMeasure = 0 := by
  let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.basisFun (Fin 1) ℝ 0
  let η : Bool → EuclideanSpace ℝ (Fin 1) := fun b ↦ if b then e0 else -e0
  have he0_0 : e0 0 = 1 := by simp [e0]
  refine ⟨η, isUncondOrientationFree_iff.mpr ⟨?_, fun i j ↦ ?_⟩, fun g ↦ ?_⟩
  · have hm : Integrable (fun b ↦ η b) rademacherBoolMeasure := Integrable.of_finite
    rw [MeasureTheory.integral_fintype hm, Fintype.sum_bool]
    simp [η, rademacherBoolMeasure_def, Measure.real_def]
  · fin_cases i; fin_cases j
    rw [integral_rademacherBoolMeasure]; simp [η, he0_0]; norm_num
  · rw [integral_rademacherBoolMeasure]; simp [η, inner_neg_right]

/-- Unconditional non-degenerate joint-hypothesis witness for
`boundaryObservedSideChannelHardening` on `EuclideanSpace ℝ (Fin 2)` (`d = 2`) with product
Rademacher probability space `(Bool × Bool, rademacherBoolMeasure.prod rademacherBoolMeasure)`:
the independent Rademacher perturbation `η` is unconditionally and conditionally orientation-free
with `σ = 1`, and every hypothesis of `boundaryObservedSideChannelHardening` and
`IsQuotientBoundaryDissipative` is jointly satisfied on a non-`Subsingleton` carrier. -/
theorem sideChannelHardening_nondegenerate_witness :
    let P : Measure (Bool × Bool) := rademacherBoolMeasure.prod rademacherBoolMeasure
    let ℱ : Filtration ℕ (inferInstance : MeasurableSpace (Bool × Bool)) :=
      Filtration.const ℕ ⊥ bot_le
    let Pi : Set (ObserverChannel.{0, 0} (EuclideanSpace ℝ (Fin 2))) :=
      {detObserver (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) measurable_id}
    let η : Bool × Bool → EuclideanSpace ℝ (Fin 2) := fun b ↦
      (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![if b.1 then 1 else -1, if b.2 then 1 else -1]
    ∃ (_ : PseudoMetricSpace (ObsQuotient (EuclideanSpace ℝ (Fin 2)) Pi)),
      IsUncondOrientationFree P η 1 ∧
      IsSeparatingQuotientBoundaryGap Pi {quotientMap Pi 0} (fun x ↦ ‖x‖) ∧
      IsOracleFreeQuotientSurrogate P ℱ (fun _ _ ↦ 0) ∧
      IsBoundaryConsistent P (fun _ _ ↦ 0) (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖)
        (fun _ _ ↦ 0) ∧
      IsOrientationFree P ℱ (fun _ ↦ η) (fun _ _ ↦ 1) ∧
      IsQuotientBoundaryDissipative P ℱ (fun _ _ ↦ 0) id (fun _ ↦ 1) (fun _ _ ↦ 0) ∧
      (∀ k, P[fun b ↦ ⟪(0 : EuclideanSpace ℝ (Fin 2)), η b⟫_ℝ | ℱ k] =ᵐ[P] 0) ∧
      (∀ᵐ _ ∂P, Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0)) ∧
      (∀ᵐ _ ∂P, Tendsto (fun _ : ℕ ↦ ‖(0 : EuclideanSpace ℝ (Fin 2))‖) atTop (𝓝 0)) ∧
      (∀ᵐ _ ∂P, Tendsto (fun _ : ℕ ↦
        Metric.infDist (quotientMap Pi (0 : EuclideanSpace ℝ (Fin 2)))
          ({quotientMap Pi 0} : Set (ObsQuotient (EuclideanSpace ℝ (Fin 2)) Pi)))
        atTop (𝓝 0)) := by
  intro P ℱ Pi η
  have hObs_eq : ∀ x y : EuclideanSpace ℝ (Fin 2), ObsEquiv Pi x y → x = y := fun x y h ↦ by
    have h1 := (obsEquiv_iff.mp h) _ (Set.mem_singleton _)
    rw [detObserver_apply, detObserver_apply] at h1
    by_contra hne
    have happ := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin 2)) ↦ μ {x}) h1
    simp only [id_eq] at happ
    rw [Measure.dirac_apply' _ (measurableSet_singleton _),
      Measure.dirac_apply' _ (measurableSet_singleton _),
      Set.indicator_of_mem (Set.mem_singleton _),
      Set.indicator_of_notMem (fun hy : y ∈ ({x} : Set _) ↦
        hne (Set.mem_singleton_iff.mp hy).symm)] at happ
    exact one_ne_zero happ
  let decode : ObsQuotient (EuclideanSpace ℝ (Fin 2)) Pi → EuclideanSpace ℝ (Fin 2) :=
    Quotient.lift id hObs_eq
  have hdecode_inj : Function.Injective decode := fun q₁ q₂ hq ↦ by
    induction q₁ using Quotient.inductionOn with
    | h x =>
      induction q₂ using Quotient.inductionOn with
      | h y =>
        change x = y at hq
        rw [hq]
  let _ : MetricSpace (ObsQuotient (EuclideanSpace ℝ (Fin 2)) Pi) :=
    MetricSpace.induced decode hdecode_inj inferInstance
  have hη_mean : ∫ b, η b ∂P = 0 := by
    ext i
    have hproj := ContinuousLinearMap.integral_comp_comm
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
      (Integrable.of_finite (μ := P) (f := η))
    change (EuclideanSpace.proj i) (∫ b, η b ∂P) = 0
    rw [← hproj]
    change ∫ b, η b i ∂P = 0
    rw [MeasureTheory.integral_prod _ Integrable.of_finite]
    fin_cases i <;> simp [η, integral_rademacherBoolMeasure]; norm_num
  have hη_cov : ∀ i j : Fin 2, ∫ b, η b i * η b j ∂P = if i = j then 1 ^ 2 else 0 := fun i j ↦ by
    rw [MeasureTheory.integral_prod _ Integrable.of_finite]
    fin_cases i <;> fin_cases j <;>
      simp [η, integral_rademacherBoolMeasure, -Bool.univ_eq] <;> norm_num
  have hη_uncond : IsUncondOrientationFree P η 1 :=
    isUncondOrientationFree_iff.mpr ⟨hη_mean, hη_cov⟩
  have hη_of : IsOrientationFree P ℱ (fun _ ↦ η) (fun _ _ ↦ 1) :=
    isOrientationFree_iff.mpr fun _ ↦ isCondOrientationFree_iff.mpr
      ⟨by rw [show ℱ _ = ⊥ from rfl, MeasureTheory.condExp_bot, hη_mean]; rfl,
       fun i j ↦ by rw [show ℱ _ = ⊥ from rfl, MeasureTheory.condExp_bot, hη_cov i j]⟩
  have hB : IsSeparatingQuotientBoundaryGap Pi {quotientMap Pi 0} (fun x ↦ ‖x‖) :=
    isSeparatingQuotientBoundaryGap_iff _ _ _ |>.mpr
      ⟨continuous_norm, norm_nonneg, fun x ↦ by
        rw [norm_eq_zero, Set.mem_singleton_iff, quotientMap_eq_iff]
        exact ⟨fun hx ↦ hx ▸ obsEquiv_refl Pi 0, hObs_eq x 0⟩,
       fun ε hε ↦ ⟨ε, hε, fun x hx ↦ by
        have hd : Metric.infDist (quotientMap Pi x) {quotientMap Pi 0} = ‖x‖ := by
          rw [Metric.infDist_singleton]; exact dist_zero_right (a := x)
        linarith⟩⟩
  have hz : IsOracleFreeQuotientSurrogate P ℱ (fun _ _ ↦ 0) :=
    isOracleFreeQuotientSurrogate_iff.mpr
      ⟨fun _ ↦ stronglyMeasurable_const, fun _ _ ↦ le_rfl, fun _ ↦ integrable_const 0⟩
  have hcons : IsBoundaryConsistent P (fun _ _ ↦ 0) (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖)
      (fun _ _ ↦ 0) :=
    isBoundaryConsistent_iff.mpr (Eventually.of_forall fun _ ↦ by simp)
  have hdiss : IsQuotientBoundaryDissipative P ℱ (fun _ _ ↦ 0) id (fun _ ↦ 1) (fun _ _ ↦ 0) :=
    isQuotientBoundaryDissipative_iff.mpr
      ⟨isPositiveDefiniteRate_iff.mpr ⟨continuous_id, rfl, fun _ hr ↦ hr⟩,
       fun _ ↦ stronglyMeasurable_const, fun _ ↦ integrable_const 0,
       fun _ ↦ Eventually.of_forall fun _ ↦ le_rfl, fun _ ↦ zero_le_one,
       fun h ↦ one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h.tendsto_atTop_zero),
       by simp [summable_zero],
       fun _ ↦ Eventually.of_forall fun _ ↦ by simp⟩
  have hmain := boundaryObservedSideChannelHardening P ℱ Pi {quotientMap Pi 0} (fun x ↦ ‖x‖)
    (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ ↦ η) (fun _ _ ↦ 1) (fun _ _ ↦ 0) id (fun _ ↦ 1)
    (fun _ _ ↦ 0) (fun _ x ↦ ‖x‖) 1 (fun _ ↦ 0) hB hz hcons
    (fun _ ↦ (Integrable.of_finite (μ := P) (f := η)).aestronglyMeasurable)
    (fun _ ↦ Integrable.of_finite) hη_of (fun _ ↦ stronglyMeasurable_const)
    (fun _ ↦ Integrable.of_finite) zero_le_one (fun _ ↦ le_rfl) isBoundedUnder_const
    (fun _ s ↦ norm_nonneg s) (fun _ s ↦ by simp)
  obtain ⟨hcancel, _, hconv, _⟩ := hmain
  obtain ⟨hz0, hB0, hdist0, _⟩ := hconv hdiss
  exact ⟨inferInstance, hη_uncond, hB, hz, hcons, hη_of, hdiss, hcancel, hz0, hB0, hdist0⟩

end OrientationFreeExcitation

/-! ### Finite-Model Proof Obligations -/

section FiniteModelAudit

/-- Signature-selected representative map: picks a canonical state `rep σ_Pi y` in the fiber
`σ_Pi⁻¹(y)` whenever nonempty, and falls back to `x₀` otherwise. -/
noncomputable def signatureRep {X : Type u} {α : Type*} (x₀ : X) (σ_Pi : X → α) (y : α) : X :=
  @dite _ (∃ x : X, σ_Pi x = y) (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ x₀)

/-- Definitional unfolding of `signatureRep`. -/
theorem signatureRep_def {X : Type u} {α : Type*} (x₀ : X) (σ_Pi : X → α) (y : α) :
    signatureRep x₀ σ_Pi y =
      @dite _ (∃ x : X, σ_Pi x = y) (Classical.propDecidable _)
        (fun h ↦ h.choose) (fun _ ↦ x₀) := by rfl

/-- `signatureRep x₀ σ_Pi (σ_Pi x)` lies in the same `σ_Pi`-fiber as `x`. -/
theorem signatureRep_apply_eq {X : Type u} {α : Type*} (x₀ : X) (σ_Pi : X → α) (x : X) :
    σ_Pi (signatureRep x₀ σ_Pi (σ_Pi x)) = σ_Pi x := by
  have hex : ∃ z : X, σ_Pi z = σ_Pi x := ⟨x, rfl⟩
  rw [signatureRep_def, dite_eq_left hex]; exact hex.choose_spec

/-- Quotient-compatible reference kernel constructed from a signature-selected representative:
`quotRefKernel K σ_Pi rep x = K (rep (σ_Pi x))`. -/
noncomputable def quotRefKernel {X : Type u} {α : Type*} [MeasurableSpace X]
    [Countable X] [MeasurableSingletonClass X]
    (K : Kernel X X) (σ_Pi : X → α) (rep : α → X) : Kernel X X where
  toFun := fun x ↦ K (rep (σ_Pi x))
  measurable' := fun _ hB ↦ measurable_of_countable (fun x ↦ K (rep (σ_Pi x))) hB

/-- Definitional unfolding of `quotRefKernel`. -/
theorem quotRefKernel_def {X : Type u} {α : Type*} [MeasurableSpace X]
    [Countable X] [MeasurableSingletonClass X] (K : Kernel X X) (σ_Pi : X → α) (rep : α → X) :
    (quotRefKernel K σ_Pi rep : X → Measure X) = fun x ↦ K (rep (σ_Pi x)) := by rfl

/-- Pointwise evaluation of `quotRefKernel`. -/
@[simp, grind =]
theorem quotRefKernel_apply {X : Type u} {α : Type*} [MeasurableSpace X]
    [Countable X] [MeasurableSingletonClass X] (K : Kernel X X) (σ_Pi : X → α)
    (rep : α → X) (x : X) :
    quotRefKernel K σ_Pi rep x = K (rep (σ_Pi x)) := by rfl

/-- `quotRefKernel` is a Markov kernel whenever `K` is a Markov kernel. -/
instance isMarkovKernel_quotRefKernel {X : Type u} {α : Type*} [MeasurableSpace X]
    [Countable X] [MeasurableSingletonClass X] (K : Kernel X X) [IsMarkovKernel K]
    (σ_Pi : X → α) (rep : α → X) : IsMarkovKernel (quotRefKernel K σ_Pi rep) :=
  ⟨fun x ↦ inferInstanceAs (IsProbabilityMeasure (K (rep (σ_Pi x))))⟩

/-- If equal signatures imply `ObsEquiv Pi`, then `quotRefKernel` is `Pi`-compatible. -/
theorem isQuotientCompatible_quotRefKernel {X : Type u} {α : Type*} [MeasurableSpace X]
    [Countable X] [MeasurableSingletonClass X]
    (Pi : Set (ObserverChannel.{u, v} X)) (K : Kernel X X) (σ_Pi : X → α) (rep : α → X)
    (hσ : ∀ x x' : X, ObsEquiv Pi x x' → σ_Pi x = σ_Pi x') :
    IsQuotientCompatible Pi (quotRefKernel K σ_Pi rep) := by
  rw [isQuotientCompatible_iff]; intro x x' hxx'
  rw [quotRefKernel_apply, quotRefKernel_apply, hσ x x' hxx']

private lemma measurable_prodFinSnoc_loc {α : Type*} [MeasurableSpace α]
    {Out : Type w} [MeasurableSpace Out] {n : ℕ} :
    Measurable (fun q : (α × ((s : Fin (n + 1)) → Out)) × Out ↦
      (q.1.1, (Fin.snoc q.1.2 q.2 : (s : Fin (n + 2)) → Out))) := by
  have hf : Measurable (fun p : ((s : Fin (n + 1)) → Out) × Out ↦
      (Fin.snoc p.1 p.2 : (s : Fin (n + 2)) → Out)) := by
    refine measurable_pi_iff.2 <| Fin.lastCases ?_ ?_
    · simp [measurable_snd]
    · intro j; simp only [Fin.snoc_castSucc]; exact (measurable_pi_apply j).comp measurable_fst
  exact measurable_fst.fst.prodMk (hf.comp (measurable_fst.snd.prodMk measurable_snd))

private lemma compProd_parallel_eq_bind {X : Type u} [MeasurableSpace X]
    {Out : Type w} [MeasurableSpace Out] {n : ℕ}
    (K1 : Kernel X X) [IsMarkovKernel K1]
    (obsK : Kernel (X × ((s : Fin (n + 1)) → Out)) Out) [IsMarkovKernel obsK]
    (x : X) (z : (s : Fin (n + 1)) → Out) :
    ((K1 ∥ₖ Kernel.id) ⊗ₖ obsK.comap Prod.snd measurable_snd) (x, z) =
      ((K1 x).map (fun y ↦ (y, z))).bind (Kernel.id ×ₖ obsK) := by
  have hm_id : Measurable (fun y : X ↦ (y, z)) := measurable_id.prodMk measurable_const
  ext S hS
  rw [Kernel.compProd_apply hS, Kernel.parallelComp_apply, Kernel.id_apply, Measure.prod_dirac,
    Measure.bind_apply hS (Kernel.id ×ₖ obsK).aemeasurable,
    lintegral_map (Kernel.measurable_kernel_prodMk_left' hS (x, z)) hm_id,
    lintegral_map ((Kernel.id ×ₖ obsK).measurable_coe hS) hm_id]
  refine lintegral_congr fun y ↦ ?_
  rw [Kernel.prod_apply, Kernel.id_apply, Kernel.comap_apply, Measure.dirac_prod,
    Measure.map_apply measurable_prodMk_left hS]

private lemma integrable_fst_of_finite {X : Type u} {OutT : Type*}
    [MeasurableSpace X] [Finite X] [MeasurableSingletonClass X] [MeasurableSpace OutT]
    (μ : Measure (X × OutT)) [IsProbabilityMeasure μ] (f : X → ℝ) :
    Integrable (fun p : X × OutT ↦ f p.1) μ := by
  have hne : Nonempty X := by
    by_contra h
    have he : IsEmpty X := not_nonempty_iff.mp h
    have huniv : (Set.univ : Set (X × OutT)) = ∅ :=
      Set.eq_empty_of_forall_notMem fun p _ ↦ he.false p.1
    have h1 : μ Set.univ = 1 := measure_univ
    rw [huniv, measure_empty] at h1
    exact zero_ne_one h1
  let _ : Fintype X := Fintype.ofFinite X
  let C : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun x : X ↦ |f x|)
  refine Integrable.of_bound
    ((measurable_of_countable f).comp measurable_fst).aestronglyMeasurable C
    (Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_eq_abs]
  exact Finset.le_sup' (fun x : X ↦ |f x|) (Finset.mem_univ p.1)

private lemma adaptive_quotRef_tv_bound {X : Type u} {α : Type*} [MeasurableSpace X]
    [Finite X] [MeasurableSingletonClass X]
    (Pi : Set (ObserverChannel.{u, v} X)) (K : Kernel X X) [IsMarkovKernel K]
    (σ_Pi : X → α) (rep : α → X) (hrep : ∀ x, σ_Pi (rep (σ_Pi x)) = σ_Pi x)
    (hσ_equiv : ∀ x x' : X, σ_Pi x = σ_Pi x' ↔ ObsEquiv Pi x x') {δ_K δ_post : ℝ}
    (hδK : ∀ x x' : X, σ_Pi x = σ_Pi x' →
      probTvDist ((K x).map (quotientMap Pi)) ((K x').map (quotientMap Pi)) ≤ δ_K)
    (Out : Type w) [MeasurableSpace Out]
    (T : ℕ) (ρ_sched ρ_ideal : (t : Fin (T + 1)) → ((s : Fin t) → Out) → Kernel X Out)
    (hρ_adm : IsAdmissibleAdaptivePolicy Pi Out ρ_ideal)
    (hρ_sched_mk : ∀ t z, IsMarkovKernel (ρ_sched t z))
    (hρ_ideal_mk : ∀ t z, IsMarkovKernel (ρ_ideal t z))
    (hρ_post : ∀ t z x, probTvDist (ρ_sched t z x) (ρ_ideal t z x) ≤ δ_post)
    (hρ_sched_meas : ∀ t : Fin (T + 1), ∀ B : Set Out, MeasurableSet B →
      Measurable (fun p : X × ((s : Fin t) → Out) ↦ ρ_sched t p.2 p.1 B))
    (μ₀ : Measure X) [IsProbabilityMeasure μ₀] :
    probTvDist ((adaptiveJointLawFrom μ₀ K Out T ρ_sched).map Prod.snd)
        ((adaptiveJointLawFrom μ₀ (quotRefKernel K σ_Pi rep) Out T ρ_ideal).map Prod.snd) ≤
      (T : ℝ) * δ_K + ((T + 1 : ℕ) : ℝ) * δ_post := by
  have hρ_const : ∀ (T' : ℕ) (ρ_i : (t : Fin (T' + 1)) → ((s : Fin t) → Out) → Kernel X Out),
      IsAdmissibleAdaptivePolicy Pi Out ρ_i →
      ∀ (t : Fin (T' + 1)) (z : (s : Fin t) → Out) (x x' : X),
        σ_Pi x = σ_Pi x' → ρ_i t z x = ρ_i t z x' := fun T' ρ_i hρi t z x x' hσ ↦ by
    obtain ⟨π, hπ, e, hEq⟩ := (isAdmissibleAdaptivePolicy_iff.mp hρi).1 t z
    rw [hEq, Kernel.map_apply _ e.measurable, Kernel.map_apply _ e.measurable,
      (obsEquiv_iff.mp ((hσ_equiv x x').mp hσ)) π hπ]
  let Kref := quotRefKernel K σ_Pi rep
  have hKref_compat : IsQuotientCompatible Pi Kref :=
    isQuotientCompatible_quotRefKernel Pi K σ_Pi rep fun x x' h ↦ (hσ_equiv x x').mpr h
  let Kbar := inducedQuotientKernel Pi Kref hKref_compat
  have hind : ∀ (T' : ℕ)
      (ρ_s ρ_i : (t : Fin (T' + 1)) → ((s : Fin t) → Out) → Kernel X Out),
      IsAdmissibleAdaptivePolicy Pi Out ρ_i →
      (∀ t z, IsMarkovKernel (ρ_s t z)) → (∀ t z, IsMarkovKernel (ρ_i t z)) →
      (∀ t z x, probTvDist (ρ_s t z x) (ρ_i t z x) ≤ δ_post) →
      (∀ t : Fin (T' + 1), ∀ B : Set Out, MeasurableSet B →
        Measurable (fun p : X × ((s : Fin t) → Out) ↦ ρ_s t p.2 p.1 B)) →
      probTvDist
        ((adaptiveJointLawFrom μ₀ K Out T' ρ_s).map (Prod.map (quotientMap Pi) id))
        ((adaptiveJointLawFrom μ₀ Kref Out T' ρ_i).map (Prod.map (quotientMap Pi) id)) ≤
        (T' : ℝ) * δ_K + ((T' + 1 : ℕ) : ℝ) * δ_post := by
    intro T'
    induction T' with
    | zero =>
      intro ρ_s ρ_i _ hs_mk hi_mk hpost _
      have hm1 : Measurable (fun p : X × Out ↦ (p.1, fun _ : Fin 1 ↦ p.2)) :=
        measurable_fst.prodMk (Measurable.of_eval fun _ ↦ measurable_snd)
      have hqp : Measurable (Prod.map (quotientMap Pi) (id : (Fin 1 → Out) → _)) :=
        (measurable_quotientMap Pi).prodMap measurable_id
      have _ := hs_mk 0 Fin.elim0
      have _ := hi_mk 0 Fin.elim0
      rw [adaptiveJointLawFrom_zero, adaptiveJointLawFrom_zero]
      have hbind := ((probTvDist_map_le hqp _ _).trans ((probTvDist_map_le hm1 _ _).trans
        (probTvDist_bind_right_le μ₀ (Kernel.id ×ₖ ρ_s 0 Fin.elim0)
          (Kernel.id ×ₖ ρ_i 0 Fin.elim0) fun x ↦ by
          rw [Kernel.prod_apply, Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod,
            Measure.dirac_prod]
          exact (probTvDist_map_le measurable_prodMk_left _ _).trans (hpost 0 Fin.elim0 x))))
      simpa using hbind
    | succ n ih =>
      intro ρ_s ρ_i hρi hs_mk hi_mk hpost hs_meas
      have hρi_p : IsAdmissibleAdaptivePolicy Pi Out (fun t z ↦ ρ_i t.castSucc z) :=
        isAdmissibleAdaptivePolicy_iff.mpr
          ⟨fun t z ↦ (isAdmissibleAdaptivePolicy_iff.mp hρi).1 t.castSucc z,
           fun t B hB ↦ (isAdmissibleAdaptivePolicy_iff.mp hρi).2 t.castSucc B hB⟩
      have ih' := ih (fun t z ↦ ρ_s t.castSucc z) (fun t z ↦ ρ_i t.castSucc z) hρi_p
        (fun t z ↦ hs_mk t.castSucc z) (fun t z ↦ hi_mk t.castSucc z)
        (fun t z x ↦ hpost t.castSucc z x) (fun t B hB ↦ hs_meas t.castSucc B hB)
      let ν_s := adaptiveJointLawFrom μ₀ K Out n (fun t z ↦ ρ_s t.castSucc z)
      let ν_i := adaptiveJointLawFrom μ₀ Kref Out n (fun t z ↦ ρ_i t.castSucc z)
      let h_s := hs_meas (Fin.last (n + 1))
      let h_i : ∀ B, MeasurableSet B →
          Measurable (fun p : X × ((s : Fin (n + 1)) → Out) ↦
            ρ_i (Fin.last (n + 1)) p.2 p.1 B) :=
        fun _ hB ↦ admissibleAdaptivePolicy_jointMeas hρi (Fin.last (n + 1)) hB
      have _ := isMarkovKernel_adaptiveStepKernel K Out n (ρ_s (Fin.last (n + 1)))
        (hs_mk (Fin.last (n + 1))) h_s
      have _ := isMarkovKernel_adaptiveStepKernel K Out n (ρ_i (Fin.last (n + 1)))
        (hi_mk (Fin.last (n + 1))) h_i
      have _ := isMarkovKernel_adaptiveStepKernel Kref Out n (ρ_i (Fin.last (n + 1)))
        (hi_mk (Fin.last (n + 1))) h_i
      have hν_s_prob := isProbabilityMeasure_adaptiveJointLawFrom μ₀ K Out n
        (fun t z ↦ ρ_s t.castSucc z) (fun t z ↦ hs_mk t.castSucc z)
        (fun t B hB ↦ hs_meas t.castSucc B hB)
      have hν_i_prob := isProbabilityMeasure_adaptiveJointLawFrom μ₀ Kref Out n
        (fun t z ↦ ρ_i t.castSucc z) (fun t z ↦ hi_mk t.castSucc z)
        (fun t B hB ↦ admissibleAdaptivePolicy_jointMeas hρi t.castSucc hB)
      have hqp : Measurable (Prod.map (quotientMap Pi) (id : (Fin (n + 2) → Out) → _)) :=
        (measurable_quotientMap Pi).prodMap measurable_id
      have hqp1 : Measurable (Prod.map (quotientMap Pi) (id : (Fin (n + 1) → Out) → _)) :=
        (measurable_quotientMap Pi).prodMap measurable_id
      let obsK_i : Kernel (X × ((s : Fin (n + 1)) → Out)) Out :=
        { toFun := fun p ↦ ρ_i (Fin.last (n + 1)) p.2 p.1
          measurable' := Measure.measurable_of_measurable_coe _ h_i }
      have hobs_i_mk : IsMarkovKernel obsK_i :=
        ⟨fun p ↦ (hi_mk (Fin.last (n + 1)) p.2).isProbabilityMeasure p.1⟩
      let obsK_s : Kernel (X × ((s : Fin (n + 1)) → Out)) Out :=
        { toFun := fun p ↦ ρ_s (Fin.last (n + 1)) p.2 p.1
          measurable' := Measure.measurable_of_measurable_coe _ h_s }
      have hobs_s_mk : IsMarkovKernel obsK_s :=
        ⟨fun p ↦ (hs_mk (Fin.last (n + 1)) p.2).isProbabilityMeasure p.1⟩
      let q_i : Kernel (ObsQuotient X Pi × ((s : Fin (n + 1)) → Out)) Out :=
        { toFun := fun p ↦ Quotient.lift (fun x ↦ ρ_i (Fin.last (n + 1)) p.2 x)
            (fun x x' hxx' ↦ hρ_const (n + 1) ρ_i hρi (Fin.last (n + 1)) p.2 x x'
              ((hσ_equiv x x').mpr hxx')) p.1
          measurable' := Measure.measurable_of_measurable_coe _ fun B hB ↦ by
            obtain ⟨g, hg, hgx⟩ := (isAdmissibleAdaptivePolicy_iff.mp hρi).2
              (Fin.last (n + 1)) B hB
            have heq : (fun p : ObsQuotient X Pi × ((s : Fin (n + 1)) → Out) ↦
                Quotient.lift (fun x ↦ ρ_i (Fin.last (n + 1)) p.2 x)
                  (fun x x' hxx' ↦ hρ_const (n + 1) ρ_i hρi (Fin.last (n + 1)) p.2 x x'
                    ((hσ_equiv x x').mpr hxx')) p.1 B) = g :=
              funext fun ⟨q, z⟩ ↦ Quotient.inductionOn q fun x ↦ hgx x z
            rwa [heq] }
      have hq_i_mk : IsMarkovKernel q_i := ⟨fun ⟨q, z⟩ ↦
        Quotient.inductionOn q fun x ↦ (hi_mk (Fin.last (n + 1)) z).isProbabilityMeasure x⟩
      let qstep_ref : Kernel (ObsQuotient X Pi × ((s : Fin (n + 1)) → Out))
          (ObsQuotient X Pi × ((s : Fin (n + 2)) → Out)) :=
        ((Kbar ∥ₖ Kernel.id) ⊗ₖ (q_i.comap Prod.snd measurable_snd)).map
          (fun q ↦ (q.1.1, (Fin.snoc q.1.2 q.2 : (s : Fin (n + 2)) → Out)))
      have hqstep_ref_mk : IsMarkovKernel qstep_ref :=
        Kernel.IsMarkovKernel.map _ measurable_prodFinSnoc_loc
      have hcomp_prod_eq : ∀ (K1 : Kernel X X) [IsMarkovKernel K1] x
          (z : (s : Fin (n + 1)) → Out),
          (((K1 ∥ₖ Kernel.id) ⊗ₖ obsK_i.comap Prod.snd measurable_snd) (x, z)).map
            (Prod.map (Prod.map (quotientMap Pi) id) id) =
            ((K1 x).map (quotientMap Pi)).bind
              ((Kernel.id ×ₖ q_i).comap
                (fun q : ObsQuotient X Pi ↦ (q, z)) (measurable_id.prodMk measurable_const)) := by
        intro K1 _ x z
        have hm_id : Measurable (fun y : X ↦ (y, z)) := measurable_id.prodMk measurable_const
        ext S hS
        rw [Measure.map_apply (hqp1.prodMap measurable_id) hS,
          Kernel.compProd_apply ((hqp1.prodMap measurable_id) hS), Kernel.parallelComp_apply,
          Kernel.id_apply, Measure.prod_dirac,
          Measure.bind_apply hS (Kernel.comap _ _ _).aemeasurable]
        dsimp only
        rw [lintegral_map (Kernel.measurable_kernel_prodMk_left'
            ((hqp1.prodMap measurable_id) hS) (x, z)) hm_id,
          lintegral_map ((Kernel.comap _ _ _).measurable_coe hS) (measurable_quotientMap Pi)]
        refine lintegral_congr fun y ↦ ?_
        rw [Kernel.comap_apply, Kernel.comap_apply, Kernel.prod_apply, Kernel.id_apply,
          Measure.dirac_prod, Measure.map_apply measurable_prodMk_left hS]
        have hq_pt : obsK_i (y, z) = q_i (quotientMap Pi y, z) := rfl
        rw [hq_pt]; rfl
      have hbar_bind_eq : ∀ x (z : (s : Fin (n + 1)) → Out),
          ((Kbar ∥ₖ Kernel.id) ⊗ₖ q_i.comap Prod.snd measurable_snd) (quotientMap Pi x, z) =
            ((Kref x).map (quotientMap Pi)).bind
              ((Kernel.id ×ₖ q_i).comap
                (fun q : ObsQuotient X Pi ↦ (q, z)) (measurable_id.prodMk measurable_const)) := by
        intro x z
        have hm_id : Measurable (fun y : ObsQuotient X Pi ↦ (y, z)) :=
          measurable_id.prodMk measurable_const
        ext S hS
        rw [Kernel.compProd_apply hS, Kernel.parallelComp_apply, Kernel.id_apply,
          inducedQuotientKernel_apply, Measure.prod_dirac,
          Measure.bind_apply hS (Kernel.comap _ _ _).aemeasurable]
        dsimp only
        rw [lintegral_map (Kernel.measurable_kernel_prodMk_left' hS (quotientMap Pi x, z)) hm_id]
        refine lintegral_congr fun q ↦ ?_
        rw [Kernel.comap_apply, Kernel.comap_apply, Kernel.prod_apply, Kernel.id_apply,
          Measure.dirac_prod, Measure.map_apply measurable_prodMk_left hS]
      have hstep_compat : ∀ (x : X) (z : (s : Fin (n + 1)) → Out),
          ((adaptiveStepKernel Kref Out n (ρ_i (Fin.last (n + 1)))) (x, z)).map
            (Prod.map (quotientMap Pi) id) = qstep_ref (quotientMap Pi x, z) := by
        intro x z
        rw [adaptiveStepKernel_eq_of_measurable Kref Out n (ρ_i (Fin.last (n + 1))) h_i]
        change ((((Kref ∥ₖ Kernel.id) ⊗ₖ obsK_i.comap Prod.snd measurable_snd).map _)
            (x, z)).map _ = qstep_ref (quotientMap Pi x, z)
        rw [Kernel.map_apply _ measurable_prodFinSnoc_loc,
          Measure.map_map hqp measurable_prodFinSnoc_loc]
        dsimp only [qstep_ref]; rw [Kernel.map_apply _ measurable_prodFinSnoc_loc]
        have hcomp_eq :
            (((Kref ∥ₖ Kernel.id) ⊗ₖ obsK_i.comap Prod.snd measurable_snd) (x, z)).map
              (Prod.map (Prod.map (quotientMap Pi) id) id) =
              ((Kbar ∥ₖ Kernel.id) ⊗ₖ q_i.comap Prod.snd measurable_snd)
                (quotientMap Pi x, z) := by
          rw [hcomp_prod_eq Kref x z, hbar_bind_eq x z]
        rw [← hcomp_eq, Measure.map_map measurable_prodFinSnoc_loc (hqp1.prodMap measurable_id)]
        rfl
      let H0 := (adaptiveJointLawFrom μ₀ K Out (n + 1) ρ_s).map (Prod.map (quotientMap Pi) id)
      let H1 := (ν_s.bind (adaptiveStepKernel K Out n (ρ_i (Fin.last (n + 1))))).map
        (Prod.map (quotientMap Pi) id)
      let H2 := (ν_s.bind (adaptiveStepKernel Kref Out n (ρ_i (Fin.last (n + 1))))).map
        (Prod.map (quotientMap Pi) id)
      let H3 := (adaptiveJointLawFrom μ₀ Kref Out (n + 1) ρ_i).map
        (Prod.map (quotientMap Pi) id)
      have _ := isProbabilityMeasure_adaptiveJointLawFrom μ₀ K Out (n + 1) ρ_s
        hs_mk (fun t B hB ↦ hs_meas t B hB)
      have _ := isProbabilityMeasure_adaptiveJointLawFrom μ₀ Kref Out (n + 1) ρ_i
        hi_mk (fun t _ hB ↦ admissibleAdaptivePolicy_jointMeas hρi t hB)
      have _ : IsProbabilityMeasure H0 :=
        (Measure.isProbabilityMeasure_map_iff hqp.aemeasurable).2 inferInstance
      have _ : IsProbabilityMeasure H1 :=
        (Measure.isProbabilityMeasure_map_iff hqp.aemeasurable).2 inferInstance
      have _ : IsProbabilityMeasure H2 :=
        (Measure.isProbabilityMeasure_map_iff hqp.aemeasurable).2 inferInstance
      have _ : IsProbabilityMeasure H3 :=
        (Measure.isProbabilityMeasure_map_iff hqp.aemeasurable).2 inferInstance
      have h01 : probTvDist H0 H1 ≤ δ_post := by
        have hstep_s : adaptiveStepKernel K Out n (ρ_s (Fin.last (n + 1))) =
            ((K ∥ₖ Kernel.id) ⊗ₖ obsK_s.comap Prod.snd measurable_snd).map
              (fun q ↦ (q.1.1, (Fin.snoc q.1.2 q.2 : (s : Fin (n + 2)) → Out))) :=
          adaptiveStepKernel_eq_of_measurable K Out n (ρ_s (Fin.last (n + 1))) h_s
        have hstep_i : adaptiveStepKernel K Out n (ρ_i (Fin.last (n + 1))) =
            ((K ∥ₖ Kernel.id) ⊗ₖ obsK_i.comap Prod.snd measurable_snd).map
              (fun q ↦ (q.1.1, (Fin.snoc q.1.2 q.2 : (s : Fin (n + 2)) → Out))) :=
          adaptiveStepKernel_eq_of_measurable K Out n (ρ_i (Fin.last (n + 1))) h_i
        refine (probTvDist_map_le hqp _ _).trans ?_
        rw [adaptiveJointLawFrom_succ]
        refine probTvDist_bind_right_le ν_s _ _ fun ⟨x, z⟩ ↦ ?_
        rw [hstep_s, hstep_i, Kernel.map_apply _ measurable_prodFinSnoc_loc,
          Kernel.map_apply _ measurable_prodFinSnoc_loc]
        refine (probTvDist_map_le measurable_prodFinSnoc_loc _ _).trans ?_
        rw [compProd_parallel_eq_bind K obsK_s x z, compProd_parallel_eq_bind K obsK_i x z]
        refine probTvDist_bind_right_le ((K x).map (fun y ↦ (y, z))) _ _ fun ⟨y, z'⟩ ↦ ?_
        rw [Kernel.prod_apply, Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod,
          Measure.dirac_prod]
        exact (probTvDist_map_le measurable_prodMk_left _ _).trans
          (hpost (Fin.last (n + 1)) z' y)
      have h12 : probTvDist H1 H2 ≤ δ_K := by
        have hstep_i : adaptiveStepKernel K Out n (ρ_i (Fin.last (n + 1))) =
            ((K ∥ₖ Kernel.id) ⊗ₖ obsK_i.comap Prod.snd measurable_snd).map
              (fun q ↦ (q.1.1, (Fin.snoc q.1.2 q.2 : (s : Fin (n + 2)) → Out))) :=
          adaptiveStepKernel_eq_of_measurable K Out n (ρ_i (Fin.last (n + 1))) h_i
        have _ : IsMarkovKernel ((adaptiveStepKernel K Out n (ρ_i (Fin.last (n + 1)))).map
            (Prod.map (quotientMap Pi) id)) := Kernel.IsMarkovKernel.map _ hqp
        have _ : IsMarkovKernel ((adaptiveStepKernel Kref Out n (ρ_i (Fin.last (n + 1)))).map
            (Prod.map (quotientMap Pi) id)) := Kernel.IsMarkovKernel.map _ hqp
        have hbind_eq : H1 = ν_s.bind
            ((adaptiveStepKernel K Out n (ρ_i (Fin.last (n + 1)))).map
              (Prod.map (quotientMap Pi) id)) := by
          dsimp only [H1]
          rw [Measure.map_bind (adaptiveStepKernel K Out n
            (ρ_i (Fin.last (n + 1)))).aemeasurable hqp.aemeasurable]
          exact Measure.bind_congr_right (Eventually.of_forall fun p ↦
            (Kernel.map_apply _ hqp p).symm)
        have hbind2_eq : H2 = ν_s.bind
            ((adaptiveStepKernel Kref Out n (ρ_i (Fin.last (n + 1)))).map
              (Prod.map (quotientMap Pi) id)) := by
          dsimp only [H2]
          rw [Measure.map_bind (adaptiveStepKernel Kref Out n
            (ρ_i (Fin.last (n + 1)))).aemeasurable hqp.aemeasurable]
          exact Measure.bind_congr_right (Eventually.of_forall fun p ↦
            (Kernel.map_apply _ hqp p).symm)
        rw [hbind_eq, hbind2_eq]
        refine probTvDist_bind_right_le ν_s _ _ fun ⟨x, z⟩ ↦ ?_
        rw [Kernel.map_apply _ hqp, Kernel.map_apply _ hqp, hstep_compat x z, hstep_i,
          Kernel.map_apply _ measurable_prodFinSnoc_loc,
          Measure.map_map hqp measurable_prodFinSnoc_loc]
        have hcomp_m : (Prod.map (quotientMap Pi) (id : (Fin (n + 2) → Out) → _)) ∘
            (fun q : (X × ((s : Fin (n + 1)) → Out)) × Out ↦
              (q.1.1, (Fin.snoc q.1.2 q.2 : (s : Fin (n + 2)) → Out))) =
            (fun q : (ObsQuotient X Pi × ((s : Fin (n + 1)) → Out)) × Out ↦
              (q.1.1, (Fin.snoc q.1.2 q.2 : (s : Fin (n + 2)) → Out))) ∘
            Prod.map (Prod.map (quotientMap Pi) id) id := rfl
        rw [hcomp_m, ← Measure.map_map measurable_prodFinSnoc_loc (hqp1.prodMap measurable_id)]
        dsimp only [qstep_ref]; rw [Kernel.map_apply _ measurable_prodFinSnoc_loc]
        refine (probTvDist_map_le measurable_prodFinSnoc_loc _ _).trans ?_
        rw [hcomp_prod_eq K x z, hbar_bind_eq x z]
        refine (probTvDist_bind_left_le _ _ _).trans ?_
        rw [quotRefKernel_apply]; exact hδK x (rep (σ_Pi x)) (hrep x).symm
      have h23 : probTvDist H2 H3 ≤ (n : ℝ) * δ_K + ((n + 1 : ℕ) : ℝ) * δ_post := by
        dsimp only [H2, H3]; rw [adaptiveJointLawFrom_succ]
        rw [Measure.map_bind (adaptiveStepKernel Kref Out n (ρ_i (Fin.last (n + 1)))).aemeasurable
            hqp.aemeasurable,
          Measure.map_bind (adaptiveStepKernel Kref Out n (ρ_i (Fin.last (n + 1)))).aemeasurable
            hqp.aemeasurable]
        have hcompat' : ∀ p : X × ((s : Fin (n + 1)) → Out),
            ((adaptiveStepKernel Kref Out n (ρ_i (Fin.last (n + 1)))) p).map
              (Prod.map (quotientMap Pi) id) = qstep_ref (Prod.map (quotientMap Pi) id p) :=
          fun ⟨x, z⟩ ↦ hstep_compat x z
        simp_rw [hcompat']
        rw [← Measure.bind_map hqp1.aemeasurable qstep_ref.aemeasurable,
          ← Measure.bind_map hqp1.aemeasurable qstep_ref.aemeasurable]
        exact (probTvDist_bind_left_le qstep_ref _ _).trans ih'
      have hcast : δ_post + (δ_K + ((n : ℝ) * δ_K + ((n + 1 : ℕ) : ℝ) * δ_post)) =
          ((n + 1 : ℕ) : ℝ) * δ_K + ((n + 1 + 1 : ℕ) : ℝ) * δ_post := by
        push_cast; ring
      linarith [probTvDist_triangle H0 H1 H3, probTvDist_triangle H1 H2 H3]
  have hmain := hind T ρ_sched ρ_ideal hρ_adm hρ_sched_mk hρ_ideal_mk hρ_post hρ_sched_meas
  have hsnd : (Prod.snd : ObsQuotient X Pi × ((s : Fin (T + 1)) → Out) → _) ∘
      Prod.map (quotientMap Pi) id = Prod.snd := rfl
  have _ := isProbabilityMeasure_adaptiveJointLawFrom μ₀ K Out T ρ_sched hρ_sched_mk hρ_sched_meas
  have _ := isProbabilityMeasure_adaptiveJointLawFrom μ₀ (quotRefKernel K σ_Pi rep) Out T ρ_ideal
    hρ_ideal_mk (fun t _ hB ↦ admissibleAdaptivePolicy_jointMeas hρ_adm t hB)
  have hqp : Measurable (Prod.map (quotientMap Pi) (id : (Fin (T + 1) → Out) → _)) :=
    (measurable_quotientMap Pi).prodMap measurable_id
  rw [← hsnd, ← Measure.map_map measurable_snd hqp, ← Measure.map_map measurable_snd hqp]
  exact (probTvDist_map_le measurable_snd _ _).trans hmain

/-- **Finite audit bound**: on a finite state space `X` with signature map `σ_Pi` characterizing
`ObsEquiv Pi` (`σ_Pi x = σ_Pi x' ↔ ObsEquiv Pi x x'`), suppose states with equal signature have
quotient-pushforward defect at most `δ_K` and boundary mismatch `|B_Pi x - B_Pi x'| ≤ δ_B`
(within `1 ≤ T` horizon scale), every scheduled observer step lies within `δ_post` of an
admissible ideal observer policy `ρ_ideal`, simulator/interface discrepancy is bounded by
`δ_sim`, and the ideal-transcript advantage is bounded via a monotone map `ρ_adv` applied to the
quotient-aligned terminal boundary `B_Pi (rep (σ_Pi X_T))` plus `δ_sim`. Then the real adaptive
distinguishing advantage satisfies
`Adv_real ≤ (T + 1) * δ_post + T * δ_K + ρ_adv (𝔼[z_T] + 𝔼|z_T - B_Pi(X_T)| + T * δ_B) + δ_sim`
(recovering `T * (δ_K + δ_post) + ρ_adv (𝔼[z_T] + T * δ_B) + δ_sim` when step-0 post-processing
vanishes and `z_T = B_Pi(X_T)`). -/
theorem finite_audit_bound {X : Type u} {α : Type*} [MeasurableSpace X]
    [Finite X] [MeasurableSingletonClass X]
    (Pi : Set (ObserverChannel.{u, v} X)) (K : Kernel X X) [IsMarkovKernel K]
    (σ_Pi : X → α) (rep : α → X) (hrep : ∀ x, σ_Pi (rep (σ_Pi x)) = σ_Pi x)
    (hσ_equiv : ∀ x x' : X, σ_Pi x = σ_Pi x' ↔ ObsEquiv Pi x x')
    (B_Pi : X → ℝ) {δ_K δ_B δ_post : ℝ} (hδB_nn : 0 ≤ δ_B)
    (hδK : ∀ x x' : X, σ_Pi x = σ_Pi x' →
      probTvDist ((K x).map (quotientMap Pi)) ((K x').map (quotientMap Pi)) ≤ δ_K)
    (hδB : ∀ x x' : X, σ_Pi x = σ_Pi x' → |B_Pi x - B_Pi x'| ≤ δ_B)
    (Out : Type w) [MeasurableSpace Out]
    (T : ℕ) (hT : 1 ≤ T)
    (ρ_sched ρ_ideal : (t : Fin (T + 1)) → ((s : Fin t) → Out) → Kernel X Out)
    (hρ_adm : IsAdmissibleAdaptivePolicy Pi Out ρ_ideal)
    (hρ_sched_mk : ∀ t z, IsMarkovKernel (ρ_sched t z))
    (hρ_ideal_mk : ∀ t z, IsMarkovKernel (ρ_ideal t z))
    (hρ_post : ∀ t z x, probTvDist (ρ_sched t z x) (ρ_ideal t z x) ≤ δ_post)
    (hρ_sched_meas : ∀ t : Fin (T + 1), ∀ B : Set Out, MeasurableSet B →
      Measurable (fun p : X × ((s : Fin t) → Out) ↦ ρ_sched t p.2 p.1 B))
    (μ₀ : Measure X) [IsProbabilityMeasure μ₀]
    (ρ_adv : ℝ → ℝ) (hρ_mono : Monotone ρ_adv) (δ_sim : ℝ)
    (z_T : X → ℝ)
    (Adv_real Adv_ideal : ℝ)
    (hAdv_real : Adv_real - Adv_ideal ≤
      probTvDist ((adaptiveJointLawFrom μ₀ K Out T ρ_sched).map Prod.snd)
        ((adaptiveJointLawFrom μ₀ (quotRefKernel K σ_Pi rep) Out T ρ_ideal).map Prod.snd))
    (hAdv_ideal : Adv_ideal ≤
      ρ_adv (∫ p, B_Pi (rep (σ_Pi p.1)) ∂(adaptiveJointLawFrom μ₀ K Out T ρ_sched)) +
        δ_sim) :
    Adv_real ≤ ((T + 1 : ℕ) : ℝ) * δ_post + (T : ℝ) * δ_K +
      ρ_adv ((∫ p, z_T p.1 ∂(adaptiveJointLawFrom μ₀ K Out T ρ_sched)) +
        (∫ p, |z_T p.1 - B_Pi p.1| ∂(adaptiveJointLawFrom μ₀ K Out T ρ_sched)) +
        (T : ℝ) * δ_B) + δ_sim := by
  let μ_real := adaptiveJointLawFrom μ₀ K Out T ρ_sched
  have _ := isProbabilityMeasure_adaptiveJointLawFrom μ₀ K Out T ρ_sched hρ_sched_mk hρ_sched_meas
  have htv := adaptive_quotRef_tv_bound Pi K σ_Pi rep hrep hσ_equiv hδK Out T ρ_sched ρ_ideal
    hρ_adm hρ_sched_mk hρ_ideal_mk hρ_post hρ_sched_meas μ₀
  have hB_exp : ∫ p, B_Pi (rep (σ_Pi p.1)) ∂μ_real ≤
      (∫ p, B_Pi p.1 ∂μ_real) + (T : ℝ) * δ_B := by
    have hi1 : Integrable (fun p : X × ((s : Fin (T + 1)) → Out) ↦
        B_Pi (rep (σ_Pi p.1))) μ_real :=
      integrable_fst_of_finite μ_real (fun x ↦ B_Pi (rep (σ_Pi x)))
    have hi2 : Integrable (fun p : X × ((s : Fin (T + 1)) → Out) ↦ B_Pi p.1 + δ_B) μ_real :=
      (integrable_fst_of_finite μ_real B_Pi).add (integrable_const δ_B)
    have hpt : ∀ p : X × ((s : Fin (T + 1)) → Out),
        B_Pi (rep (σ_Pi p.1)) ≤ B_Pi p.1 + δ_B := fun p ↦ by
      have hdiff := hδB (rep (σ_Pi p.1)) p.1 (hrep p.1)
      linarith [le_abs_self (B_Pi (rep (σ_Pi p.1)) - B_Pi p.1)]
    have h1 : ∫ p, B_Pi (rep (σ_Pi p.1)) ∂μ_real ≤ (∫ p, B_Pi p.1 ∂μ_real) + δ_B := by
      have hlin : ∫ p, (B_Pi p.1 + δ_B) ∂μ_real = (∫ p, B_Pi p.1 ∂μ_real) + δ_B := by
        rw [integral_add (integrable_fst_of_finite μ_real B_Pi) (integrable_const δ_B),
          integral_const]; simp
      exact (integral_mono hi1 hi2 hpt).trans_eq hlin
    have hT1 : δ_B ≤ (T : ℝ) * δ_B := by
      have hT_ge : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hT_ge hδB_nn
    linarith
  have hz_exp : ∫ p, B_Pi p.1 ∂μ_real ≤
      (∫ p, z_T p.1 ∂μ_real) + ∫ p, |z_T p.1 - B_Pi p.1| ∂μ_real := by
    have hi1 := integrable_fst_of_finite μ_real B_Pi
    have hi2 := integrable_fst_of_finite μ_real (fun x ↦ z_T x + |z_T x - B_Pi x|)
    have hadd := integral_add (integrable_fst_of_finite μ_real z_T)
      (integrable_fst_of_finite μ_real (fun x ↦ |z_T x - B_Pi x|))
    refine (integral_mono hi1 hi2 fun p ↦ ?_).trans_eq hadd
    linarith [neg_abs_le (z_T p.1 - B_Pi p.1)]
  have hρ_le := hρ_mono (hB_exp.trans (add_le_add_left hz_exp ((T : ℝ) * δ_B)))
  linarith

end FiniteModelAudit

end Papers.arxiv_2607_03610
