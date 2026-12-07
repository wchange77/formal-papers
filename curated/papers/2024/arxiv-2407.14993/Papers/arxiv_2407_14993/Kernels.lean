module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christof Schötz, Maximilian Siebel, "Lower
   Bounds for Nonparametric Estimation of Ordinary Differential Equations", arXiv:2407.14993 (v1),
   https://arxiv.org/abs/2407.14993v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Papers.arxiv_2407_14993.Smoothness

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Smooth Symmetric Kernels and Bump/Pulse Prototypes

This module constructs smooth compactly supported symmetric monotone kernels, the standard kernel
`stdKernel`, radial bump and directional pulse prototypes in `holderSeminormClass d β (1 / 2)`,
their maximum admissible scaling radius `rmaxScale`, and the dimension-independent `3^(ℓ + 1)`
bound on lower-order derivatives (`arXiv:2407.14993v1`).

## Main declarations

* `IsNonnegKernel`, `IsSymmetricKernel`, `IsMonotoneKernel`, `stdKernel`: kernel predicates and the
  standard smooth kernel `w ↦ exp(-1 / (1 - w^2)) 1_{(-1, 1)}(w)`.
* `bumpKernel`, `bumpProto`, `pulseKernel`, `pulseProto`, `rmaxScale`,
  `scaledShift_mem_holderClassScalar_of_le_rmaxScale`: smooth compactly supported bump and pulse
  prototypes and their smoothness scaling radius.
* `norm_iteratedFDeriv_le_three_pow_of_support_ball`: dimension-independent `3^(ℓ + 1)` bound on
  lower-order iterated Fréchet derivatives of unit-ball-supported functions in
  `holderSeminormClass d β 1`.

## Source correspondence

* Definition A.6 (`\label{def:app:Kernel}`, `sec_app_kernel.tex`) — `IsNonnegKernel`,
  `IsSymmetricKernel`, `IsMonotoneKernel`.
* Example A.7 (`\label{def:StandardKernel}`, `sec_app_kernel.tex`) — `stdKernel`.
* Lemma A.8 (`\label{lmm:bumpandpulse}`, `sec_app_kernel.tex`) — `bumpKernel`, `bumpProto`,
  `pulseKernel`, `pulseProto`, `rmaxScale`, `scaledShift_mem_holderClassScalar_of_le_rmaxScale`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_14993

noncomputable section

open scoped ContDiff NNReal Topology

/-! ### Kernels, standard kernel, and bump/pulse prototypes -/

/-- A kernel `K : ℝ → ℝ` is nonnegative if `K` is continuous and `0 ≤ K x` for all `x ∈ ℝ`. -/
def IsNonnegKernel (K : ℝ → ℝ) : Prop := Continuous K ∧ ∀ x : ℝ, 0 ≤ K x
lemma isNonnegKernel_def (K : ℝ → ℝ) : IsNonnegKernel K ↔ Continuous K ∧ ∀ x : ℝ, 0 ≤ K x := by rfl
@[simp, grind =] lemma isNonnegKernel_iff {K : ℝ → ℝ} :
    IsNonnegKernel K ↔ Continuous K ∧ ∀ x : ℝ, 0 ≤ K x := by rfl
lemma IsNonnegKernel.continuous {K : ℝ → ℝ} (h : IsNonnegKernel K) : Continuous K := h.1
lemma IsNonnegKernel.nonneg {K : ℝ → ℝ} (h : IsNonnegKernel K) (x : ℝ) : 0 ≤ K x := h.2 x

/-- A kernel `K : ℝ → ℝ` is symmetric if `K` is continuous and `K (-x) = K x` for all `x ∈ ℝ`. -/
def IsSymmetricKernel (K : ℝ → ℝ) : Prop := Continuous K ∧ ∀ x : ℝ, K (-x) = K x
lemma isSymmetricKernel_def (K : ℝ → ℝ) :
    IsSymmetricKernel K ↔ Continuous K ∧ ∀ x : ℝ, K (-x) = K x := by rfl
@[simp, grind =] lemma isSymmetricKernel_iff {K : ℝ → ℝ} :
    IsSymmetricKernel K ↔ Continuous K ∧ ∀ x : ℝ, K (-x) = K x := by rfl
lemma IsSymmetricKernel.continuous {K : ℝ → ℝ} (h : IsSymmetricKernel K) : Continuous K := h.1
lemma IsSymmetricKernel.apply_neg {K : ℝ → ℝ} (h : IsSymmetricKernel K) (x : ℝ) : K (-x) = K x :=
  h.2 x

/-- A kernel `K : ℝ → ℝ` is monotone (nonincreasing on `[0, ∞)`) if `K` is continuous and
`K y ≤ K x` whenever `0 ≤ x ≤ y`. -/
def IsMonotoneKernel (K : ℝ → ℝ) : Prop := Continuous K ∧ ∀ ⦃x y : ℝ⦄, 0 ≤ x → x ≤ y → K y ≤ K x
lemma isMonotoneKernel_def (K : ℝ → ℝ) :
    IsMonotoneKernel K ↔ Continuous K ∧ ∀ ⦃x y : ℝ⦄, 0 ≤ x → x ≤ y → K y ≤ K x := by rfl
@[simp, grind =] lemma isMonotoneKernel_iff {K : ℝ → ℝ} :
    IsMonotoneKernel K ↔ Continuous K ∧ ∀ ⦃x y : ℝ⦄, 0 ≤ x → x ≤ y → K y ≤ K x := by rfl
lemma IsMonotoneKernel.continuous {K : ℝ → ℝ} (h : IsMonotoneKernel K) : Continuous K := h.1
lemma IsMonotoneKernel.mono {K : ℝ → ℝ} (h : IsMonotoneKernel K) {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) : K y ≤ K x := h.2 hx hxy

/-- **Example A.7**: the standard infinitely smooth compactly
supported kernel `stdKernel w = expNegInvGlue (1 - w^2)`. -/
def stdKernel (w : ℝ) : ℝ := expNegInvGlue (1 - w ^ 2)
lemma stdKernel_def (w : ℝ) : stdKernel w = expNegInvGlue (1 - w ^ 2) := by rfl
@[simp, grind =] lemma stdKernel_apply (w : ℝ) : stdKernel w = expNegInvGlue (1 - w ^ 2) := by rfl

/-- Piecewise formula for `stdKernel` on `(-1, 1)` and outside `(-1, 1)`. -/
lemma stdKernel_eq_ite (w : ℝ) :
    stdKernel w = if w ∈ Set.Ioo (-1 : ℝ) 1 then Real.exp (-(1 - w ^ 2)⁻¹) else 0 := by
  by_cases hw : w ∈ Set.Ioo (-1 : ℝ) 1
  · have hpos : 0 < 1 - w ^ 2 := by nlinarith [hw.1, hw.2]
    simp [expNegInvGlue, hw, not_le.mpr hpos]
  · have hnonpos : 1 - w ^ 2 ≤ 0 := by
      rcases not_and_or.mp hw with h | h <;> nlinarith [not_lt.mp h]
    simp [expNegInvGlue, hw, hnonpos]

/-- `stdKernel` is `C^∞` on `ℝ`. -/
lemma contDiff_stdKernel : ContDiff ℝ ∞ stdKernel :=
  (expNegInvGlue.contDiff (n := (⊤ : ℕ∞))).of_le (by simp) |>.comp
    (contDiff_const.sub (contDiff_id.pow 2))
lemma continuous_stdKernel : Continuous stdKernel := contDiff_stdKernel.continuous
lemma isNonnegKernel_stdKernel : IsNonnegKernel stdKernel :=
  ⟨continuous_stdKernel, fun _ ↦ expNegInvGlue.nonneg _⟩
lemma isSymmetricKernel_stdKernel : IsSymmetricKernel stdKernel :=
  ⟨continuous_stdKernel, fun x ↦ by simp⟩
lemma isMonotoneKernel_stdKernel : IsMonotoneKernel stdKernel :=
  ⟨continuous_stdKernel, fun x y hx hxy ↦ by
    simp only [stdKernel_def]; exact expNegInvGlue.monotone (by nlinarith)⟩
@[simp, grind =] lemma support_stdKernel : Function.support stdKernel = Set.Ioo (-1 : ℝ) 1 := by
  ext w; rw [Function.mem_support, stdKernel_def, ne_eq, expNegInvGlue.zero_iff_nonpos, not_le]
  exact ⟨fun h ↦ ⟨by nlinarith, by nlinarith⟩, fun ⟨h1, h2⟩ ↦ by nlinarith⟩
lemma stdKernel_zero_pos : 0 < stdKernel 0 := by simp [expNegInvGlue.pos_of_pos]
private lemma contDiff_stdKernel_norm (d : ℕ) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin d) ↦ stdKernel ‖x‖) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : ‖x‖ < 1 / 2
  · have hev : (fun y : EuclideanSpace ℝ (Fin d) ↦ stdKernel ‖y‖) =ᶠ[𝓝 x]
        fun y ↦ Real.exp (-(1 - ‖y‖ ^ 2)⁻¹) := by
      have hmem : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2) := by
        simpa [Metric.mem_ball, dist_eq_norm] using hx
      filter_upwards [Metric.isOpen_ball.mem_nhds hmem] with y hy
      have hy_lt : ‖y‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
      have hy_mem : ‖y‖ ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [norm_nonneg y], by linarith⟩
      rw [stdKernel_eq_ite]; simp [hy_mem]
    have hne : 1 - ‖x‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg x]
    have hsq : ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin d) ↦ 1 - ‖y‖ ^ 2) x :=
      contDiffAt_const.sub (contDiffAt_id.norm_sq ℝ)
    exact (((hsq.inv hne).neg).exp).congr_of_eventuallyEq hev
  · have hx_ne : x ≠ 0 := fun h0 ↦ by subst h0; norm_num at hx
    exact (contDiff_stdKernel.contDiffAt).comp x (contDiffAt_norm ℝ hx_ne)
private lemma exists_scale_half_seminorm {d : ℕ} (β : ℝ)
    {base : EuclideanSpace ℝ (Fin d) → ℝ} (hbase_cd : ContDiff ℝ ∞ base)
    (hbase_supp : Function.support base ⊆ Metric.ball 0 1) :
    ∃ α : ℝ, 0 < α ∧ (fun x ↦ α * base x) ∈ holderSeminormClass d β (1 / 2) := by
  have hcs : HasCompactSupport base :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1)
      (hbase_supp.trans Metric.ball_subset_closedBall)
  obtain ⟨C0, _, hbound0⟩ := hcs.exists_bound_iteratedFDeriv hbase_cd (strictFloorNat β + 1)
  let C := max C0 1
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hbound : ∀ i ≤ strictFloorNat β + 1, ∀ y, ‖iteratedFDeriv ℝ i base y‖ ≤ C :=
    fun i hi y ↦ (hbound0 i hi y).trans (le_max_left _ _)
  by_cases hβ0 : β ≤ 0
  · refine ⟨(2 * C)⁻¹, by positivity, ?_⟩
    simp only [holderSeminormClass_def, hβ0, ↓reduceIte, Set.mem_ofPred_eq]
    intro x; rw [abs_mul, abs_of_pos (by positivity)]
    have h0 : |base x| ≤ C := by simpa [Real.norm_eq_abs] using hbound 0 (Nat.zero_le _) x
    calc (2 * C)⁻¹ * |base x| ≤ (2 * C)⁻¹ * C := by gcongr
      _ = 1 / 2 := by rw [← div_eq_inv_mul]; field_simp [hC.ne']
  · have hscale_lip : ∀ {γ : ℝ} {V : Type} [NormedAddCommGroup V]
        {F : EuclideanSpace ℝ (Fin d) → V}, 0 < γ → γ ≤ 1 →
        (∀ x, ‖F x‖ ≤ C) → (∀ x y, ‖F x - F y‖ ≤ C * ‖x - y‖) →
        ∀ x y, (4 * C)⁻¹ * ‖F x - F y‖ ≤ (1 / 2) * ‖x - y‖ ^ γ := by
      intro γ V _ F hγ0 hγ1 hF0 hFlip x y
      by_cases hxy : ‖x - y‖ ≤ 1
      · have hle1 : ‖x - y‖ ^ (1 : ℝ) ≤ ‖x - y‖ ^ γ := by
          rcases eq_or_lt_of_le (norm_nonneg (x - y)) with h0 | hpos
          · rw [← h0, Real.zero_rpow one_ne_zero, Real.zero_rpow hγ0.ne']
          · exact Real.rpow_le_rpow_of_exponent_ge hpos hxy hγ1
        rw [Real.rpow_one] at hle1
        calc (4 * C)⁻¹ * ‖F x - F y‖ ≤ (4 * C)⁻¹ * (C * ‖x - y‖) := by gcongr; exact hFlip x y
          _ ≤ (4 * C)⁻¹ * (C * ‖x - y‖ ^ γ) := by gcongr
          _ = ((4 * C)⁻¹ * C) * ‖x - y‖ ^ γ := by ring
          _ ≤ (1 / 2) * ‖x - y‖ ^ γ := by
              gcongr; rw [← div_eq_inv_mul, div_le_iff₀ (by positivity)]; linarith
      · have h1le : 1 ≤ ‖x - y‖ ^ γ := Real.one_le_rpow (not_le.mp hxy).le hγ0.le
        calc (4 * C)⁻¹ * ‖F x - F y‖ ≤ (4 * C)⁻¹ * (‖F x‖ + ‖F y‖) := by
              gcongr; exact norm_sub_le _ _
          _ ≤ (4 * C)⁻¹ * (2 * C) := by gcongr; linarith [hF0 x, hF0 y]
          _ = 1 / 2 := by rw [← div_eq_inv_mul]; field_simp [hC.ne']; norm_num
          _ ≤ (1 / 2) * ‖x - y‖ ^ γ := by linarith
    by_cases hβ1 : β ≤ 1
    · have hlip : ∀ x y : EuclideanSpace ℝ (Fin d), ‖base x - base y‖ ≤ C * ‖x - y‖ := by
        have hmem := mem_holderSeminormClass_natCast_of_norm_iteratedFDeriv_le
          (isTimesDifferentiable_of_contDiff_top hbase_cd 1) (hbound 1 (by omega))
        simpa [Real.norm_eq_abs] using hmem
      refine ⟨(4 * C)⁻¹, by positivity, ?_⟩
      rw [mem_holderSeminormClass_of_mem_Ioc ⟨not_le.mp hβ0, hβ1⟩]
      intro x y; rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]
      exact hscale_lip (not_le.mp hβ0) hβ1
        (fun w ↦ by simpa [Real.norm_eq_abs] using hbound 0 (Nat.zero_le _) w) hlip x y
    · have hβgt : 1 < β := not_le.mp hβ1
      let ℓ := strictFloorNat β
      have hlip : ∀ x y : EuclideanSpace ℝ (Fin d),
          ‖iteratedFDeriv ℝ ℓ base x - iteratedFDeriv ℝ ℓ base y‖ ≤ C * ‖x - y‖ := by
        have hmem := mem_holderSeminormClass_natCast_of_norm_iteratedFDeriv_le
          (isTimesDifferentiable_of_contDiff_top hbase_cd (ℓ + 1)) (hbound (ℓ + 1) (by omega))
        rw [mem_holderSeminormClass_natCast_iff] at hmem
        have hℓne : ℓ + 1 ≠ 0 := Nat.succ_ne_zero ℓ
        simpa [hℓne] using hmem.2
      refine ⟨(4 * C)⁻¹, by positivity, ?_⟩
      rw [mem_holderSeminormClass_of_one_lt hβgt]
      refine ⟨isTimesDifferentiable_of_contDiff_top (hbase_cd.const_smul (4 * C)⁻¹) _,
        fun x y ↦ ?_⟩
      have hderiv : ∀ w, iteratedFDeriv ℝ ℓ ((4 * C)⁻¹ • base) w =
          (4 * C)⁻¹ • iteratedFDeriv ℝ ℓ base w := fun w ↦
        iteratedFDeriv_const_smul_apply (hbase_cd.contDiffAt.of_le (by simp))
      change ‖iteratedFDeriv ℝ ℓ ((4 * C)⁻¹ • base) x -
          iteratedFDeriv ℝ ℓ ((4 * C)⁻¹ • base) y‖ ≤ (1 / 2) * ‖x - y‖ ^ (β - (ℓ : ℝ))
      rw [hderiv x, hderiv y, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact hscale_lip (sub_strictFloorNat_pos (zero_lt_one.trans hβgt))
        (sub_strictFloorNat_le_one (zero_lt_one.trans hβgt))
        (fun w ↦ hbound ℓ (Nat.le_succ _) w) hlip x y
private lemma support_stdKernel_norm (d : ℕ) :
    Function.support (fun x : EuclideanSpace ℝ (Fin d) ↦ stdKernel ‖x‖) ⊆ Metric.ball 0 1 := by
  intro x hx; rw [Function.mem_support, ← Function.mem_support (f := stdKernel),
    support_stdKernel] at hx; simpa using hx.2

/-- **Lemma A.8(i)**: smooth nonnegative symmetric monotone bump
kernel `K_β : ℝ → ℝ` with support `(-1, 1)`. -/
def bumpKernel (d : ℕ) (β : ℝ) (w : ℝ) : ℝ :=
  (Classical.choose <| exists_scale_half_seminorm β (contDiff_stdKernel_norm d)
    (support_stdKernel_norm d)) * stdKernel w
private lemma bumpScaleFactor_pos (d : ℕ) (β : ℝ) :
    0 < Classical.choose (exists_scale_half_seminorm β (contDiff_stdKernel_norm d)
      (support_stdKernel_norm d)) := (Classical.choose_spec
    (exists_scale_half_seminorm β (contDiff_stdKernel_norm d) (support_stdKernel_norm d))).1

lemma bumpKernel_zero_pos (d : ℕ) (β : ℝ) : 0 < bumpKernel d β 0 :=
  mul_pos (bumpScaleFactor_pos d β) stdKernel_zero_pos
lemma bumpKernel_eq_mul_stdKernel (d : ℕ) (β w : ℝ) :
    bumpKernel d β w = (bumpKernel d β 0 / stdKernel 0) * stdKernel w := by
  simp [bumpKernel]

/-- Bump prototype `h^{bump}_{d, β}(x) = K_β(‖x‖)` on `ℝ^d`. -/
def bumpProto (d : ℕ) (β : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ := bumpKernel d β ‖x‖
lemma bumpProto_def (d : ℕ) (β : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    bumpProto d β x = bumpKernel d β ‖x‖ := by rfl
lemma contDiff_bumpKernel (d : ℕ) (β : ℝ) : ContDiff ℝ ∞ (bumpKernel d β) :=
  contDiff_const.mul contDiff_stdKernel
lemma isNonnegKernel_bumpKernel (d : ℕ) (β : ℝ) : IsNonnegKernel (bumpKernel d β) :=
  ⟨(contDiff_bumpKernel d β).continuous,
    fun x ↦ mul_nonneg (bumpScaleFactor_pos d β).le (isNonnegKernel_stdKernel.2 x)⟩
lemma isSymmetricKernel_bumpKernel (d : ℕ) (β : ℝ) : IsSymmetricKernel (bumpKernel d β) :=
  ⟨(contDiff_bumpKernel d β).continuous, fun x ↦ by simp [bumpKernel]⟩
lemma isMonotoneKernel_bumpKernel (d : ℕ) (β : ℝ) : IsMonotoneKernel (bumpKernel d β) :=
  ⟨(contDiff_bumpKernel d β).continuous,
    fun _ _ hx hxy ↦ mul_le_mul_of_nonneg_left (isMonotoneKernel_stdKernel.2 hx hxy)
      (bumpScaleFactor_pos d β).le⟩
@[simp, grind =] lemma support_bumpKernel (d : ℕ) (β : ℝ) :
    Function.support (bumpKernel d β) = Set.Ioo (-1 : ℝ) 1 := by
  ext w; rw [Function.mem_support, bumpKernel, mul_ne_zero_iff]
  simp only [(bumpScaleFactor_pos d β).ne', ne_eq, not_false_eq_true, true_and,
    ← Function.mem_support, support_stdKernel]
lemma contDiff_bumpProto (d : ℕ) (β : ℝ) : ContDiff ℝ ∞ (bumpProto d β) :=
  contDiff_const.mul (contDiff_stdKernel_norm d)
lemma bumpProto_mem_holderSeminormClass_half (d : ℕ) (β : ℝ) :
    bumpProto d β ∈ holderSeminormClass d β (1 / 2) := (Classical.choose_spec
    (exists_scale_half_seminorm β (contDiff_stdKernel_norm d) (support_stdKernel_norm d))).2
lemma bumpProto_mem_holderSeminormClass (d : ℕ) (β : ℝ) :
    bumpProto d β ∈ holderSeminormClass d β 1 :=
  holderSeminormClass_mono (by norm_num) (bumpProto_mem_holderSeminormClass_half d β)
@[simp, grind =] lemma support_bumpProto (d : ℕ) (β : ℝ) :
    Function.support (bumpProto d β) = Metric.ball 0 1 := by
  ext x
  rw [Function.mem_support, bumpProto_def, ← Function.mem_support (f := bumpKernel d β),
    support_bumpKernel]
  simp only [Set.mem_Ioo, Metric.mem_ball, dist_zero_right, and_iff_right_iff_imp]
  exact fun _ ↦ by linarith [norm_nonneg x]
lemma bumpProto_zero_pos (d : ℕ) (β : ℝ) : 0 < bumpProto d β 0 := by
  rw [bumpProto_def, norm_zero, bumpKernel]
  exact mul_pos (bumpScaleFactor_pos d β) stdKernel_zero_pos
lemma bumpProto_nonneg (d : ℕ) (β : ℝ) (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ bumpProto d β x :=
  (isNonnegKernel_bumpKernel d β).2 ‖x‖
private def pulseBase (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if hd : 0 < d then stdKernel ‖x‖ * deriv stdKernel (x.ofLp ⟨0, hd⟩) else 0
private lemma contDiff_pulseBase (d : ℕ) : ContDiff ℝ ∞ (pulseBase d) := by
  by_cases hd : 0 < d
  · have hproj : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp ⟨0, hd⟩) :=
      (EuclideanSpace.proj ⟨0, hd⟩ : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).contDiff
    have hmul : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin d) ↦
        stdKernel ‖x‖ * deriv stdKernel (x.ofLp ⟨0, hd⟩)) :=
      (contDiff_stdKernel_norm d).mul (contDiff_stdKernel.deriv'.comp hproj)
    have heq : pulseBase d = fun x ↦ stdKernel ‖x‖ * deriv stdKernel (x.ofLp ⟨0, hd⟩) := by
      ext x; simp [pulseBase, hd]
    rwa [heq]
  · have heq : pulseBase d = fun _ ↦ 0 := by ext x; simp [pulseBase, hd]
    rw [heq]; exact contDiff_const
private lemma support_pulseBase (d : ℕ) : Function.support (pulseBase d) ⊆ Metric.ball 0 1 := by
  intro x hx
  by_cases hd : 0 < d
  · simp only [pulseBase, hd, ↓reduceDIte, Function.mem_support, ne_eq, mul_eq_zero, not_or] at hx
    exact support_stdKernel_norm d (Function.mem_support.mpr hx.1)
  · simp [pulseBase, hd] at hx

/-- **Lemma A.8(ii)**: smooth nonnegative symmetric monotone kernel
`\tilde K_β : ℝ → ℝ` with support `(-1, 1)`. -/
def pulseKernel (d : ℕ) (β : ℝ) (w : ℝ) : ℝ :=
  Real.sqrt (Classical.choose <| exists_scale_half_seminorm β (contDiff_pulseBase d)
    (support_pulseBase d)) * stdKernel w
private lemma pulseScaleFactor_pos (d : ℕ) (β : ℝ) :
    0 < Real.sqrt (Classical.choose <| exists_scale_half_seminorm β (contDiff_pulseBase d)
      (support_pulseBase d)) := Real.sqrt_pos.mpr (Classical.choose_spec
    (exists_scale_half_seminorm β (contDiff_pulseBase d) (support_pulseBase d))).1

lemma pulseKernel_zero_pos (d : ℕ) (β : ℝ) : 0 < pulseKernel d β 0 :=
  mul_pos (pulseScaleFactor_pos d β) stdKernel_zero_pos
lemma pulseKernel_eq_mul_stdKernel (d : ℕ) (β w : ℝ) :
    pulseKernel d β w = (pulseKernel d β 0 / stdKernel 0) * stdKernel w := by
  simp [pulseKernel]

/-- Pulse prototype `h^{pulse}_{d, β}(x) = \tilde K_β(‖x‖) * \tilde K_β'(x_0)` on `ℝ^d`. -/
def pulseProto (d : ℕ) (β : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if hd : 0 < d then pulseKernel d β ‖x‖ * deriv (pulseKernel d β) (x.ofLp ⟨0, hd⟩) else 0
lemma pulseProto_def (d : ℕ) (β : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    pulseProto d β x =
      if hd : 0 < d then pulseKernel d β ‖x‖ * deriv (pulseKernel d β) (x.ofLp ⟨0, hd⟩) else 0 := by
  rfl
lemma contDiff_pulseKernel (d : ℕ) (β : ℝ) : ContDiff ℝ ∞ (pulseKernel d β) :=
  contDiff_const.mul contDiff_stdKernel
lemma isNonnegKernel_pulseKernel (d : ℕ) (β : ℝ) : IsNonnegKernel (pulseKernel d β) :=
  ⟨(contDiff_pulseKernel d β).continuous,
    fun x ↦ mul_nonneg (pulseScaleFactor_pos d β).le (isNonnegKernel_stdKernel.2 x)⟩
lemma isSymmetricKernel_pulseKernel (d : ℕ) (β : ℝ) : IsSymmetricKernel (pulseKernel d β) :=
  ⟨(contDiff_pulseKernel d β).continuous, fun x ↦ by simp [pulseKernel]⟩
lemma isMonotoneKernel_pulseKernel (d : ℕ) (β : ℝ) : IsMonotoneKernel (pulseKernel d β) :=
  ⟨(contDiff_pulseKernel d β).continuous,
    fun _ _ hx hxy ↦ mul_le_mul_of_nonneg_left (isMonotoneKernel_stdKernel.2 hx hxy)
      (pulseScaleFactor_pos d β).le⟩
@[simp, grind =] lemma support_pulseKernel (d : ℕ) (β : ℝ) :
    Function.support (pulseKernel d β) = Set.Ioo (-1 : ℝ) 1 := by
  ext w; rw [Function.mem_support, pulseKernel, mul_ne_zero_iff]
  simp only [(pulseScaleFactor_pos d β).ne', ne_eq, not_false_eq_true, true_and,
    ← Function.mem_support, support_stdKernel]
lemma deriv_pulseKernel_neg (d : ℕ) (β t : ℝ) :
    deriv (pulseKernel d β) (-t) = -deriv (pulseKernel d β) t := by
  have hsymm : (fun w ↦ pulseKernel d β (-w)) = pulseKernel d β := by
    ext w; exact (isSymmetricKernel_pulseKernel d β).2 w
  have h1 : deriv (fun w ↦ pulseKernel d β (-w)) t = -deriv (pulseKernel d β) (-t) :=
    deriv_comp_neg (f := pulseKernel d β) t
  rw [hsymm] at h1; linarith
private lemma pulseProto_eq_sq_mul_pulseBase (d : ℕ) (β : ℝ) :
    pulseProto d β = fun x ↦ (Classical.choose <|
      exists_scale_half_seminorm β (contDiff_pulseBase d) (support_pulseBase d)) *
      pulseBase d x := by
  ext x
  let α := Classical.choose
    (exists_scale_half_seminorm β (contDiff_pulseBase d) (support_pulseBase d))
  have hpos : 0 < α := (Classical.choose_spec
    (exists_scale_half_seminorm β (contDiff_pulseBase d) (support_pulseBase d))).1
  by_cases hd : 0 < d
  · have hder : deriv (pulseKernel d β) (x.ofLp ⟨0, hd⟩) =
        Real.sqrt α * deriv stdKernel (x.ofLp ⟨0, hd⟩) := by
      have hK : pulseKernel d β = fun w ↦ Real.sqrt α * stdKernel w := rfl
      rw [hK]; exact deriv_const_mul_field (Real.sqrt α)
    have h1 : pulseProto d β x =
        (Real.sqrt α * stdKernel ‖x‖) * (Real.sqrt α * deriv stdKernel (x.ofLp ⟨0, hd⟩)) := by
      simp [pulseProto_def, hd, hder, pulseKernel, α]
    have h2 : α * pulseBase d x = α * (stdKernel ‖x‖ * deriv stdKernel (x.ofLp ⟨0, hd⟩)) := by
      simp [pulseBase, hd]
    rw [h1, h2]
    linear_combination
      (stdKernel ‖x‖ * deriv stdKernel (x.ofLp ⟨0, hd⟩)) * Real.mul_self_sqrt hpos.le
  · simp [pulseProto_def, pulseBase, hd]
lemma contDiff_pulseProto (d : ℕ) (β : ℝ) : ContDiff ℝ ∞ (pulseProto d β) := by
  rw [pulseProto_eq_sq_mul_pulseBase]; exact contDiff_const.mul (contDiff_pulseBase d)
lemma pulseProto_mem_holderSeminormClass_half (d : ℕ) (β : ℝ) :
    pulseProto d β ∈ holderSeminormClass d β (1 / 2) := by
  rw [pulseProto_eq_sq_mul_pulseBase]
  exact (Classical.choose_spec
    (exists_scale_half_seminorm β (contDiff_pulseBase d) (support_pulseBase d))).2
lemma pulseProto_mem_holderSeminormClass (d : ℕ) (β : ℝ) :
    pulseProto d β ∈ holderSeminormClass d β 1 :=
  holderSeminormClass_mono (by norm_num) (pulseProto_mem_holderSeminormClass_half d β)
lemma support_pulseProto_subset_ball (d : ℕ) (β : ℝ) :
    Function.support (pulseProto d β) ⊆ Metric.ball 0 1 := by
  rw [pulseProto_eq_sq_mul_pulseBase]; intro x hx; rw [Function.mem_support] at hx
  exact support_pulseBase d (Function.mem_support.mpr (right_ne_zero_of_mul hx))
lemma exists_mem_ball_pulseProto_ne_zero {d : ℕ} (hd : 0 < d) (β : ℝ) :
    ∃ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, pulseProto d β x ≠ 0 := by
  let x : EuclideanSpace ℝ (Fin d) := (1 / 2 : ℝ) • basisVec ⟨0, hd⟩
  have hx_ball : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    simp [x, Metric.mem_ball, dist_eq_norm, norm_smul, norm_basisVec]; norm_num
  have hK1 : pulseKernel d β ‖x‖ ≠ 0 := by
    have hxn : ‖x‖ = 1 / 2 := by simp [x, norm_smul, norm_basisVec]
    rw [hxn, ← Function.mem_support, support_pulseKernel]; norm_num
  have hderiv_val : deriv stdKernel (1 / 2) ≠ 0 := by
    have hev : stdKernel =ᶠ[𝓝 (1 / 2 : ℝ)] fun w ↦ Real.exp (-(1 - w ^ 2)⁻¹) := by
      filter_upwards [isOpen_Ioo.mem_nhds (show (1 / 2 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 by norm_num)]
        with w hw; rw [stdKernel_eq_ite]; simp [hw]
    have hpoly : HasDerivAt (fun w : ℝ ↦ 1 - w ^ 2) (-1 : ℝ) (1 / 2) := by
      convert (hasDerivAt_const (1 / 2 : ℝ) (1 : ℝ)).sub (hasDerivAt_pow 2 (1 / 2 : ℝ)) using 1
      norm_num
    have h1 : HasDerivAt (fun w : ℝ ↦ -(1 - w ^ 2)⁻¹) (-(-(-1 : ℝ) / (1 - (1 / 2 : ℝ) ^ 2) ^ 2))
        (1 / 2) := HasDerivAt.neg (HasDerivAt.inv hpoly (by norm_num))
    have hexp : HasDerivAt (fun w : ℝ ↦ Real.exp (-(1 - w ^ 2)⁻¹))
        (Real.exp (-(1 - (1 / 2 : ℝ) ^ 2)⁻¹) * (-(-(-1 : ℝ) / (1 - (1 / 2 : ℝ) ^ 2) ^ 2)))
        (1 / 2) := HasDerivAt.exp h1
    rw [hev.deriv_eq, hexp.deriv]; norm_num [Real.exp_ne_zero]
  have hK2 : deriv (pulseKernel d β) (x.ofLp ⟨0, hd⟩) ≠ 0 := by
    have hxc : x.ofLp ⟨0, hd⟩ = 1 / 2 := by simp [x, basisVec_ofLp]
    have heq : pulseKernel d β = fun w ↦ Real.sqrt (Classical.choose <|
        exists_scale_half_seminorm β (contDiff_pulseBase d) (support_pulseBase d)) *
        stdKernel w := rfl
    rw [hxc, heq, deriv_const_mul_field]
    exact mul_ne_zero (pulseScaleFactor_pos d β).ne' hderiv_val
  exact ⟨x, hx_ball, by simp [pulseProto_def, hd, hK1, hK2]⟩

/-- Maximum admissible scaling radius `r_max(β, L_0, …, L_ℓ, L_β, h, b)` from Lemma A.8(iii). -/
def rmaxScale (β : ℝ) (Lbound : Fin (strictFloorNat β + 1) → ℝ) (Lβ b : ℝ)
    (M : Fin (strictFloorNat β + 1) → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun k : Fin (strictFloorNat β + 1) ↦
    if k = 0 then ((Lbound 0 - |b|) / (Lβ * M 0)) ^ (1 / β)
    else (Lbound k / (Lβ * M k)) ^ (1 / (β - (k.1 : ℝ)))
lemma rmaxScale_def (β : ℝ) (Lbound : Fin (strictFloorNat β + 1) → ℝ) (Lβ b : ℝ)
    (M : Fin (strictFloorNat β + 1) → ℝ) :
    rmaxScale β Lbound Lβ b M =
      Finset.univ.inf' Finset.univ_nonempty fun k : Fin (strictFloorNat β + 1) ↦
        if k = 0 then ((Lbound 0 - |b|) / (Lβ * M 0)) ^ (1 / β)
        else (Lbound k / (Lβ * M k)) ^ (1 / (β - (k.1 : ℝ))) := by rfl
lemma rmaxScale_le {β : ℝ} {Lbound : Fin (strictFloorNat β + 1) → ℝ} {Lβ b : ℝ}
    {M : Fin (strictFloorNat β + 1) → ℝ} (k : Fin (strictFloorNat β + 1)) :
    rmaxScale β Lbound Lβ b M ≤ if k = 0 then ((Lbound 0 - |b|) / (Lβ * M 0)) ^ (1 / β)
      else (Lbound k / (Lβ * M k)) ^ (1 / (β - (k.1 : ℝ))) := Finset.inf'_le _ (Finset.mem_univ k)
lemma rmaxScale_pos {β : ℝ} {Lbound : Fin (strictFloorNat β + 1) → ℝ} {Lβ b : ℝ}
    {M : Fin (strictFloorNat β + 1) → ℝ} (hLβ : 0 < Lβ) (hb : |b| < Lbound 0)
    (hLk : ∀ k : Fin (strictFloorNat β + 1), k ≠ 0 → 0 < Lbound k) (hM : ∀ k, 0 < M k) :
    0 < rmaxScale β Lbound Lβ b M := by
  rw [rmaxScale_def, Finset.lt_inf'_iff]
  intro k _
  by_cases hk : k = 0
  · subst hk
    have hnum : 0 < Lbound 0 - |b| := sub_pos.mpr hb
    have hM0 : 0 < M 0 := hM 0
    simp only [↓reduceIte]
    exact Real.rpow_pos_of_pos (div_pos hnum (mul_pos hLβ hM0)) _
  · have hLk_pos : 0 < Lbound k := hLk k hk
    have hMk_pos : 0 < M k := hM k
    simp only [hk, ↓reduceIte]
    exact Real.rpow_pos_of_pos (div_pos hLk_pos (mul_pos hLβ hMk_pos)) _

/-- **Lemma A.8(iii)**: for `r ∈ (0, r_max]` and `|b| < L_0`, the
scaled and shifted function `x ↦ L_β r^β h((x - z)/r) + b` belongs to
`Σ^{d → 1}(β; L_0, …, L_ℓ, L_β)`. -/
theorem scaledShift_mem_holderClassScalar_of_le_rmaxScale {d : ℕ} {β : ℝ} (hβ : 0 < β)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : h ∈ holderSeminormClass d β 1)
    (hh_diff : IsTimesDifferentiable (strictFloorNat β) h) {z : EuclideanSpace ℝ (Fin d)}
    {Lbound M : Fin (strictFloorNat β + 1) → ℝ} {Lβ r b : ℝ}
    (hLβ : 0 < Lβ) (hr : 0 < r) (hb : |b| < Lbound 0)
    (hLk : ∀ k : Fin (strictFloorNat β + 1), k ≠ 0 → 0 ≤ Lbound k)
    (hM_pos : ∀ k, 0 < M k) (hM0 : ∀ x, |h x| ≤ M 0)
    (hMk : ∀ k : Fin (strictFloorNat β + 1), k ≠ 0 → ∀ x, ‖iteratedFDeriv ℝ k.1 h x‖ ≤ M k)
    (hr_le : r ≤ rmaxScale β Lbound Lβ b M) :
    scaledShift β Lβ r b z h ∈ holderClassScalar d β Lbound Lβ := by
  have hcond3 : |b| < Lbound 0 ∧ Lβ ≤ Lβ ∧ r ≤ ((Lbound 0 - |b|) / (Lβ * M 0)) ^ (1 / β) ∧
      ∀ k : Fin (strictFloorNat β + 1), k ≠ 0 →
        r ≤ (Lbound k / (Lβ * M k)) ^ (1 / (β - (k.1 : ℝ))) := by
    refine ⟨hb, le_rfl, ?_, fun k hk ↦ ?_⟩
    · simpa using hr_le.trans (rmaxScale_le 0)
    · have hk_le := rmaxScale_le (Lbound := Lbound) (Lβ := Lβ) (b := b) (M := M) k
      simp only [hk, ↓reduceIte] at hk_le; exact hr_le.trans hk_le
  have hcond1 := (scaledShift_cond_one_iff_three hβ hLβ hr hM_pos hb hLk).mpr hcond3
  exact scaledShift_mem_holderClassScalar hβ hh hh_diff hLβ hr hM0 hMk
    hcond1.1 hcond1.2.1 hcond1.2.2

/-- **Dimension-independent bound on lower-order derivatives**: any function `h ∈ Σ^{d → 1}(β; 1)`
supported in `Metric.ball 0 1` (`0 < d`, `0 < β`) satisfies `‖D^k h(x)‖ ≤ 3 ^ (ℓ + 1)` for all
`k ≤ ℓ = strictFloorNat β` and all `x ∈ ℝ^d`. -/
theorem norm_iteratedFDeriv_le_three_pow_of_support_ball {d : ℕ} (hd : 0 < d) {β : ℝ} (hβ : 0 < β)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : h ∈ holderSeminormClass d β 1)
    (hcd : ContDiff ℝ (strictFloorNat β) h) (hsupp : Function.support h ⊆ Metric.ball 0 1) :
    ∀ k ≤ strictFloorNat β, ∀ x,
      ‖iteratedFDeriv ℝ k h x‖ ≤ (3 : ℝ) ^ (strictFloorNat β + 1) := by
  let ℓ := strictFloorNat β
  let e₀ : EuclideanSpace ℝ (Fin d) := basisVec ⟨0, hd⟩
  have he₀ : ‖e₀‖ = 1 := norm_basisVec ⟨0, hd⟩
  have he₀_not : e₀ ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    simp [Metric.mem_ball, dist_eq_norm, he₀]
  have hdist_le_two : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, ‖x - e₀‖ ≤ 2 := by
    intro x hx
    have hx_norm : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hx
    linarith [norm_sub_le x e₀, he₀]
  have hpow_le_two : ∀ {γ : ℝ} (x : EuclideanSpace ℝ (Fin d)),
      x ∈ Metric.ball 0 1 → 0 < γ → γ ≤ 1 → ‖x - e₀‖ ^ γ ≤ 2 := fun {γ} x hx hγ0 hγ1 ↦
    (Real.rpow_le_rpow (norm_nonneg _) (hdist_le_two x hx) hγ0.le).trans
      (by simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hγ1)
  have htop : ∀ x, ‖iteratedFDeriv ℝ ℓ h x‖ ≤ 3 := fun x ↦ by
    by_cases hx : x ∈ Metric.ball 0 1
    · rcases le_or_gt β 1 with hβ1 | hβgt
      · have hℓ0 : ℓ = 0 := strictFloorNat_eq_zero_of_le_one hβ1
        change ‖iteratedFDeriv ℝ ℓ h x‖ ≤ 3
        rw [hℓ0, norm_iteratedFDeriv_zero, Real.norm_eq_abs]
        have hxe₀_not : h e₀ = 0 := by
          by_contra hne; exact he₀_not (hsupp (Function.mem_support.mpr hne))
        have hmem := (mem_holderSeminormClass_of_mem_Ioc ⟨hβ, hβ1⟩).mp hh x e₀
        rw [hxe₀_not, sub_zero, one_mul] at hmem; linarith [hpow_le_two x hx hβ hβ1]
      · have hDe₀_not := iteratedFDeriv_eq_zero_of_outside_ball hd hcd hsupp he₀_not
        have hmem := ((mem_holderSeminormClass_of_one_lt hβgt).mp hh).2 x e₀
        change ‖iteratedFDeriv ℝ ℓ h x - iteratedFDeriv ℝ ℓ h e₀‖ ≤ _ at hmem
        rw [hDe₀_not, sub_zero, one_mul] at hmem
        linarith [hpow_le_two x hx (sub_strictFloorNat_pos hβ)
          (sub_strictFloorNat_le_one hβ)]
    · rw [iteratedFDeriv_eq_zero_of_outside_ball hd hcd hsupp hx, norm_zero]; norm_num
  have hdiff_k : ∀ m ≤ ℓ, ∀ x, ‖iteratedFDeriv ℝ (ℓ - m) h x‖ ≤ (3 : ℝ) ^ (m + 1) := by
    intro m hm
    induction m with
    | zero => intro x; simpa using htop x
    | succ m ih =>
      have ihm := ih (Nat.le_of_succ_le hm)
      intro x
      have hle_sub : ℓ - (m + 1) ≤ ℓ := Nat.sub_le _ _
      by_cases hx : x ∈ Metric.ball 0 1
      · have hDe₀ := iteratedFDeriv_eq_zero_of_outside_ball hd
          (hcd.of_le (by exact_mod_cast hle_sub)) hsupp he₀_not
        have hlt_sub : ℓ - (m + 1) < ℓ := by omega
        have hmv := convex_univ.norm_image_sub_le_of_norm_fderiv_le
          (fun z _ ↦ hcd.differentiable_iteratedFDeriv (by exact_mod_cast hlt_sub) z)
          (fun z _ ↦ by
            rw [norm_fderiv_iteratedFDeriv, show ℓ - (m + 1) + 1 = ℓ - m by omega]; exact ihm z)
          (Set.mem_univ e₀) (Set.mem_univ x)
        rw [hDe₀, sub_zero] at hmv
        refine hmv.trans ?_
        calc (3 : ℝ) ^ (m + 1) * ‖x - e₀‖ ≤ (3 : ℝ) ^ (m + 1) * 2 := by
              gcongr; exact hdist_le_two x hx
          _ ≤ (3 : ℝ) ^ (m + 1) * 3 := by gcongr; norm_num
          _ = (3 : ℝ) ^ (m + 1 + 1) := by ring
      · rw [iteratedFDeriv_eq_zero_of_outside_ball hd (hcd.of_le (by exact_mod_cast hle_sub))
          hsupp hx, norm_zero]; positivity
  intro k hk x
  have h1 := hdiff_k (ℓ - k) (Nat.sub_le _ _) x
  rw [Nat.sub_sub_self hk] at h1; exact h1.trans (pow_le_pow_right₀ (by norm_num) (by omega))



end

end Papers.arxiv_2407_14993

end
