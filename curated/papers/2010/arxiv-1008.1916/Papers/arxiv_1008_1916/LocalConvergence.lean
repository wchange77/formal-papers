module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: O. P. Ferreira, M. L. N. Goncalves, P. R.
   Oliveira, "Local convergence analysis of inexact Gauss-Newton like methods under majorant
   condition", arXiv:1008.1916v1, https://arxiv.org/abs/1008.1916. Public domain dedication under
   CC Public Domain (https://creativecommons.org/licenses/publicdomain/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_1008_1916.MajorantOperators

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Local Convergence of Inexact Gauss–Newton Like Methods

Formalization of the inexact Gauss–Newton like iteration, well-definedness and single-step
contraction lemma, main local linear–quadratic convergence theorem under a majorant condition,
and Gauss–Newton like specialization from Ferreira, Goncalves, and Oliveira, *Local convergence
analysis of inexact Gauss-Newton like methods under majorant condition* (`arXiv:1008.1916v1`).

## Main declarations

* `Papers.«arxiv-1008.1916».inexactGaussNewtonIter`,
  `Papers.«arxiv-1008.1916».inexactGaussNewtonIter_zero`,
  `Papers.«arxiv-1008.1916».inexactGaussNewtonIter_succ`,
  `Papers.«arxiv-1008.1916».gaussNewtonLikeIter`,
  `Papers.«arxiv-1008.1916».gaussNewtonLikeIter_def`,
  `Papers.«arxiv-1008.1916».gaussNewtonLikeIter_zero`, and
  `Papers.«arxiv-1008.1916».gaussNewtonLikeIter_succ`: recursive iteration definitions and
  simplification rules for the inexact and exact-residual Gauss–Newton like processes.
* `Papers.«arxiv-1008.1916».inexactGaussNewtonStep_bounds`: single-step well-definedness,
  explicit quadratic–linear residual bound, and strict contraction inside the convergence ball.
* `Papers.«arxiv-1008.1916».inexactGaussNewton_converges`: local convergence theorem establishing
  positivity of the convergence radius, well-definedness on the entire ball, ball invariance,
  linear convergence to the stationary point, and the global majorant error recursion.
* `Papers.«arxiv-1008.1916».gaussNewtonLike_converges`: specialization to exact-residual
  Gauss–Newton like methods (`ϑ = 0`).

## Source correspondence

* Section 2, Eq. (3): `inexactGaussNewtonIter`, `gaussNewtonLikeIter`.
* Section 2.2, Lemma 15 (Eq. (13)): `inexactGaussNewtonStep_bounds`.
* Section 2 and Section 2.3, Theorem 7 (Eq. (4)):
  `inexactGaussNewton_converges`.
* Section 2, Corollary 8: `gaussNewtonLike_converges`.
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProduct InnerProductSpace

namespace Papers.arxiv_1008_1916

/-! ### Iteration sequences (Eq. (3)) -/

section Iterations

/-- Inexact Gauss–Newton like iteration sequence starting from `x₀`, solving
`B k S = -((fderiv 𝕜 F (x k)).adjoint (F (x k))) + rem k` at step `k`. -/
noncomputable def inexactGaussNewtonIter (𝕜 : Type*) [RCLike 𝕜]
    {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [CompleteSpace Y]
    (F : X → Y) (B : ℕ → (X →L[𝕜] X)) (rem : ℕ → X) (x₀ : X) : ℕ → X
  | 0 => x₀
  | k + 1 =>
    let x := inexactGaussNewtonIter 𝕜 F B rem x₀ k
    x + (B k).inverse (-((fderiv 𝕜 F x).adjoint (F x)) + rem k)

/-- Initial iterate of `inexactGaussNewtonIter`. -/
@[simp, grind =]
theorem inexactGaussNewtonIter_zero (𝕜 : Type*) [RCLike 𝕜]
    {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [CompleteSpace Y]
    (F : X → Y) (B : ℕ → (X →L[𝕜] X)) (rem : ℕ → X) (x₀ : X) :
    inexactGaussNewtonIter 𝕜 F B rem x₀ 0 = x₀ :=
  rfl

/-- Successor step of `inexactGaussNewtonIter`. -/
@[simp, grind =]
theorem inexactGaussNewtonIter_succ (𝕜 : Type*) [RCLike 𝕜]
    {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [CompleteSpace Y]
    (F : X → Y) (B : ℕ → (X →L[𝕜] X)) (rem : ℕ → X) (x₀ : X) (k : ℕ) :
    inexactGaussNewtonIter 𝕜 F B rem x₀ (k + 1) =
      inexactGaussNewtonIter 𝕜 F B rem x₀ k +
        (B k).inverse
          (-((fderiv 𝕜 F (inexactGaussNewtonIter 𝕜 F B rem x₀ k)).adjoint
              (F (inexactGaussNewtonIter 𝕜 F B rem x₀ k))) +
            rem k) :=
  rfl

/-- Exact-residual Gauss–Newton like iteration sequence, obtained from `inexactGaussNewtonIter`
with zero residual sequence. -/
noncomputable def gaussNewtonLikeIter (𝕜 : Type*) [RCLike 𝕜]
    {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [CompleteSpace Y]
    (F : X → Y) (B : ℕ → (X →L[𝕜] X)) (x₀ : X) : ℕ → X :=
  inexactGaussNewtonIter 𝕜 F B (fun _ ↦ 0) x₀

/-- Definitional unfolding of `gaussNewtonLikeIter` to `inexactGaussNewtonIter`. -/
theorem gaussNewtonLikeIter_def (𝕜 : Type*) [RCLike 𝕜]
    {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [CompleteSpace Y]
    (F : X → Y) (B : ℕ → (X →L[𝕜] X)) (x₀ : X) :
    gaussNewtonLikeIter 𝕜 F B x₀ = inexactGaussNewtonIter 𝕜 F B (fun _ ↦ 0) x₀ :=
  rfl

/-- Initial iterate of `gaussNewtonLikeIter`. -/
@[simp, grind =]
theorem gaussNewtonLikeIter_zero (𝕜 : Type*) [RCLike 𝕜]
    {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [CompleteSpace Y]
    (F : X → Y) (B : ℕ → (X →L[𝕜] X)) (x₀ : X) :
    gaussNewtonLikeIter 𝕜 F B x₀ 0 = x₀ :=
  rfl

/-- Successor step of `gaussNewtonLikeIter`. -/
@[simp, grind =]
theorem gaussNewtonLikeIter_succ (𝕜 : Type*) [RCLike 𝕜]
    {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [CompleteSpace Y]
    (F : X → Y) (B : ℕ → (X →L[𝕜] X)) (x₀ : X) (k : ℕ) :
    gaussNewtonLikeIter 𝕜 F B x₀ (k + 1) =
      gaussNewtonLikeIter 𝕜 F B x₀ k +
        (B k).inverse
          (-((fderiv 𝕜 F (gaussNewtonLikeIter 𝕜 F B x₀ k)).adjoint
              (F (gaussNewtonLikeIter 𝕜 F B x₀ k)))) := by
  simp [gaussNewtonLikeIter_def]

end Iterations

/-! ### Single-step well-definedness and error estimate (Lemma 15) -/

section StepBounds

/-- Single-step well-definedness, quadratic–linear majorant bound, and strict contraction for an
inexact Gauss–Newton like step at `x ≠ xStar` inside the convergence ball. -/
theorem inexactGaussNewtonStep_bounds {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [CompleteSpace Y]
    {Ω : Set X} {F : X → Y} {xStar x : X} {R ϑ ω₁ ω₂ : ℝ} {f f' : ℝ → ℝ}
    {B P : X →L[𝕜] X} {θ : ℝ} {rem : X}
    (hΩ : IsOpen Ω)
    (hF : ContDiffOn 𝕜 1 F Ω)
    (hR : 0 < R)
    (hClosed : IsClosed ((fderiv 𝕜 F xStar).range : Set Y))
    (hinj : Function.Injective (fderiv 𝕜 F xStar))
    (hstat : (fderiv 𝕜 F xStar).adjoint (F xStar) = 0)
    (hf0 : f 0 = 0)
    (hf'0 : f' 0 = -1)
    (hderiv : ∀ t ∈ Set.Ico 0 R, HasDerivWithinAt f (f' t) (Set.Ico 0 R) t)
    (hf'_cont : ContinuousOn f' (Set.Ico 0 R))
    (hf'_conv : ConvexOn ℝ (Set.Ico 0 R) f')
    (hf'_mono : StrictMonoOn f' (Set.Ico 0 R))
    (hmaj : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Metric.ball xStar (domainKappa Ω xStar R),
      ‖fderiv 𝕜 F y - fderiv 𝕜 F (xStar + (τ : 𝕜) • (y - xStar))‖ ≤
        f' ‖y - xStar‖ - f' (τ * ‖y - xStar‖))
    (hϑ_nn : 0 ≤ ϑ)
    (hω₁_nn : 0 ≤ ω₁)
    (hx_ball : x ∈ Metric.ball xStar (min (domainKappa Ω xStar R)
      (majorantRho ‖F xStar‖ ‖moorePenrose (fderiv 𝕜 F xStar) hClosed‖ ϑ ω₁ ω₂ f f' R)))
    (hx_ne : x ≠ xStar)
    (hB_inv : B.IsInvertible)
    (hB1 : ‖B.inverse ∘L ((fderiv 𝕜 F x).adjoint ∘L fderiv 𝕜 F x)‖ ≤ ω₁)
    (hB2 : ‖B.inverse ∘L ((fderiv 𝕜 F x).adjoint ∘L fderiv 𝕜 F x) - 1‖ ≤ ω₂)
    (hP_inv : P.IsInvertible)
    (hrem : ‖P rem‖ ≤ θ * ‖P ((fderiv 𝕜 F x).adjoint (F x))‖)
    (hθ : θ * opCond (P ∘L ((fderiv 𝕜 F x).adjoint ∘L fderiv 𝕜 F x)) ≤ ϑ) :
    ((fderiv 𝕜 F x).adjoint ∘L fderiv 𝕜 F x).IsInvertible ∧
      (∃! S : X, B S = -((fderiv 𝕜 F x).adjoint (F x)) + rem) ∧
      ‖x + B.inverse (-((fderiv 𝕜 F x).adjoint (F x)) + rem) - xStar‖ ≤
        (1 + ϑ) * ω₁ * ‖moorePenrose (fderiv 𝕜 F xStar) hClosed‖ *
            ((‖x - xStar‖ * f' ‖x - xStar‖ - f ‖x - xStar‖) /
              (‖x - xStar‖ ^ 2 *
                (1 - ‖moorePenrose (fderiv 𝕜 F xStar) hClosed‖ * (f' ‖x - xStar‖ + 1)))) *
            ‖x - xStar‖ ^ 2 +
          ((1 + ϑ) * ω₁ * Real.sqrt 2 * ‖F xStar‖ *
                ‖moorePenrose (fderiv 𝕜 F xStar) hClosed‖ ^ 2 * (f' ‖x - xStar‖ + 1) /
              (‖x - xStar‖ *
                (1 - ‖moorePenrose (fderiv 𝕜 F xStar) hClosed‖ * (f' ‖x - xStar‖ + 1))) +
            ω₁ * ϑ + ω₂) *
            ‖x - xStar‖ ∧
      ‖x + B.inverse (-((fderiv 𝕜 F x).adjoint (F x)) + rem) - xStar‖ < ‖x - xStar‖ := by
  let A : X →L[𝕜] Y := fderiv 𝕜 F xStar
  let D : X →L[𝕜] Y := fderiv 𝕜 F x
  let M : X →L[𝕜] X := D.adjoint ∘L D
  let β : ℝ := ‖moorePenrose A hClosed‖
  let t : ℝ := ‖x - xStar‖
  have ht_pos : 0 < t := norm_pos_iff.2 (sub_ne_zero.2 hx_ne)
  have hx_dist : t < min (domainKappa Ω xStar R)
      (majorantRho ‖F xStar‖ β ϑ ω₁ ω₂ f f' R) := by
    simpa only [Metric.mem_ball, dist_eq_norm, t] using hx_ball
  have ht_kappa : t < domainKappa Ω xStar R := lt_of_lt_of_le hx_dist (min_le_left _ _)
  have ht_rho : t < majorantRho ‖F xStar‖ β ϑ ω₁ ω₂ f f' R :=
    lt_of_lt_of_le hx_dist (min_le_right _ _)
  have hrho_le : majorantRho ‖F xStar‖ β ϑ ω₁ ω₂ f f' R ≤ majorantNu β f' R :=
    majorantRho_le_majorantNu hR.le hf'0 hf'_cont
  have ht_nu : t < majorantNu β f' R := ht_rho.trans_le hrho_le
  have ht_min : t < min (majorantNu β f' R) (domainKappa Ω xStar R) :=
    lt_min ht_nu ht_kappa
  obtain ⟨hinjD, hClosedD, hM_inv, hwdns⟩ := wdns_bounds hR hClosed hinj hf'0 hf'_mono hmaj ht_min
  obtain ⟨hmpD_le, hmp_diff_le⟩ := hwdns hClosedD
  have huniq : ∃! S : X, B S = -(D.adjoint (F x)) + rem := by
    refine ⟨B.inverse (-(D.adjoint (F x)) + rem), hB_inv.self_apply_inverse _, fun S hS ↦ ?_⟩
    rw [← hS]
    exact (hB_inv.inverse_apply_self S).symm
  have hM_adj : M ∘L moorePenrose D hClosedD = D.adjoint :=
    adjoint_comp_comp_moorePenrose_eq_adjoint D hClosedD
  have hA_mp_zero : moorePenrose A hClosed (F xStar) = 0 := by
    have hfac :=
      DFunLike.congr_fun
        (inverse_adjoint_comp_comp_adjoint_eq_moorePenrose A hClosed hinj)
        (F xStar)
    rw [← hfac, ContinuousLinearMap.comp_apply, hstat, map_zero]
  have herr_le : ‖linError 𝕜 F x xStar‖ ≤ majorantError f f' t 0 :=
    norm_linError_le_majorantError hΩ hF hR hf0 hderiv hf'_cont hmaj ht_kappa
  have hSF_le :=
    norm_gaussNewtonStep_le hΩ hF hR hClosed hinj hstat hf0 hf'0 hderiv hf'_cont hf'_mono hmaj
      ht_min hClosedD
  have hmp_neg_id :
      -(moorePenrose D hClosedD (F x)) =
        moorePenrose D hClosedD (linError 𝕜 F x xStar) -
          (moorePenrose D hClosedD - moorePenrose A hClosed) (F xStar) - (x - xStar) := by
    have hlin : moorePenrose D hClosedD (linError 𝕜 F x xStar) =
        moorePenrose D hClosedD (F xStar) - moorePenrose D hClosedD (F x) - (xStar - x) := by
      rw [linError_def, map_sub, map_add, moorePenrose_apply_self D hClosedD hinjD (xStar - x)]
      abel
    rw [hlin, sub_apply, hA_mp_zero, sub_zero]
    abel
  have hDadj_eq : -(D.adjoint (F x)) =
      M (moorePenrose D hClosedD (linError 𝕜 F x xStar)) -
        M ((moorePenrose D hClosedD - moorePenrose A hClosed) (F xStar)) - M (x - xStar) := by
    have h1 : D.adjoint (F x) = M (moorePenrose D hClosedD (F x)) :=
      (DFunLike.congr_fun hM_adj (F x)).symm
    rw [h1, ← map_neg, hmp_neg_id, map_sub, map_sub]
  have hnext_id :
      x + B.inverse (-(D.adjoint (F x)) + rem) - xStar =
        (B.inverse ∘L M) (moorePenrose D hClosedD (linError 𝕜 F x xStar)) -
          (B.inverse ∘L M) ((moorePenrose D hClosedD - moorePenrose A hClosed) (F xStar)) -
          (B.inverse ∘L M - 1) (x - xStar) + B.inverse rem := by
    rw [map_add, hDadj_eq, map_sub, map_sub]
    simp only [ContinuousLinearMap.comp_apply, sub_apply, one_apply_eq_self]
    abel
  have hrem_bound : ‖B.inverse rem‖ ≤ ω₁ * ϑ * ‖gaussNewtonStep 𝕜 F x hClosedD‖ := by
    by_cases hθ_neg : θ < 0
    · have hle0 : θ * ‖P (D.adjoint (F x))‖ ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hθ_neg.le (norm_nonneg _)
      have hPrem0 : P rem = 0 := norm_le_zero_iff.1 (hrem.trans hle0)
      have hrem0 : rem = 0 := by
        simpa only [hPrem0, map_zero] using (hP_inv.inverse_apply_self rem).symm
      rw [hrem0, map_zero, norm_zero]
      exact mul_nonneg (mul_nonneg hω₁_nn hϑ_nn) (norm_nonneg _)
    · have hθ_nn : 0 ≤ θ := le_of_not_gt hθ_neg
      have hPM_inv : (P ∘L M).inverse = M.inverse ∘L P.inverse := hP_inv.inverse_comp_of_left
      have hrem_fac : rem = M ((P ∘L M).inverse (P rem)) := by
        rw [hPM_inv]
        change rem = M (M.inverse (P.inverse (P rem)))
        rw [hM_inv.self_apply_inverse, hP_inv.inverse_apply_self]
      have hDadj_SF : D.adjoint (F x) = -(M (gaussNewtonStep 𝕜 F x hClosedD)) := by
        rw [gaussNewtonStep_def, map_neg, neg_neg]
        exact (DFunLike.congr_fun hM_adj (F x)).symm
      have hP_Dadj :
          ‖P (D.adjoint (F x))‖ ≤ ‖P ∘L M‖ * ‖gaussNewtonStep 𝕜 F x hClosedD‖ := by
        rw [hDadj_SF, map_neg, norm_neg]
        exact (P ∘L M).le_opNorm _
      calc
        ‖B.inverse rem‖
            = ‖(B.inverse ∘L M) ((P ∘L M).inverse (P rem))‖ := by
              rw [show (B.inverse ∘L M) ((P ∘L M).inverse (P rem)) =
                  B.inverse (M ((P ∘L M).inverse (P rem))) from rfl, ← hrem_fac]
        _ ≤ ‖B.inverse ∘L M‖ * ‖(P ∘L M).inverse (P rem)‖ :=
              ContinuousLinearMap.le_opNorm _ _
        _ ≤ ω₁ * (‖(P ∘L M).inverse‖ * ‖P rem‖) :=
              mul_le_mul hB1 (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _) hω₁_nn
        _ ≤ ω₁ * (‖(P ∘L M).inverse‖ * (θ * ‖P (D.adjoint (F x))‖)) := by
              gcongr
        _ ≤ ω₁ * (‖(P ∘L M).inverse‖ * (θ * (‖P ∘L M‖ * ‖gaussNewtonStep 𝕜 F x hClosedD‖))) := by
              gcongr
        _ = ω₁ * (θ * opCond (P ∘L M)) * ‖gaussNewtonStep 𝕜 F x hClosedD‖ := by
              rw [opCond_def]
              ring
        _ ≤ ω₁ * ϑ * ‖gaussNewtonStep 𝕜 F x hClosedD‖ := by
              gcongr
  have htri :
      ‖x + B.inverse (-(D.adjoint (F x)) + rem) - xStar‖ ≤
        ω₁ * ‖moorePenrose D hClosedD‖ * ‖linError 𝕜 F x xStar‖ +
          ω₁ * ‖moorePenrose D hClosedD - moorePenrose A hClosed‖ * ‖F xStar‖ +
          ω₂ * t + ω₁ * ϑ * ‖gaussNewtonStep 𝕜 F x hClosedD‖ := by
    have h1 : ‖(B.inverse ∘L M) (moorePenrose D hClosedD (linError 𝕜 F x xStar))‖ ≤
        ω₁ * (‖moorePenrose D hClosedD‖ * ‖linError 𝕜 F x xStar‖) := by
      calc
        ‖(B.inverse ∘L M) (moorePenrose D hClosedD (linError 𝕜 F x xStar))‖
            ≤ ‖B.inverse ∘L M‖ * ‖moorePenrose D hClosedD (linError 𝕜 F x xStar)‖ :=
              ContinuousLinearMap.le_opNorm _ _
        _ ≤ ω₁ * (‖moorePenrose D hClosedD‖ * ‖linError 𝕜 F x xStar‖) :=
              mul_le_mul hB1 (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _) hω₁_nn
    have h2 : ‖(B.inverse ∘L M) ((moorePenrose D hClosedD - moorePenrose A hClosed) (F xStar))‖ ≤
        ω₁ * (‖moorePenrose D hClosedD - moorePenrose A hClosed‖ * ‖F xStar‖) := by
      calc
        ‖(B.inverse ∘L M) ((moorePenrose D hClosedD - moorePenrose A hClosed) (F xStar))‖
            ≤ ‖B.inverse ∘L M‖ *
                ‖(moorePenrose D hClosedD - moorePenrose A hClosed) (F xStar)‖ :=
              ContinuousLinearMap.le_opNorm _ _
        _ ≤ ω₁ * (‖moorePenrose D hClosedD - moorePenrose A hClosed‖ * ‖F xStar‖) :=
              mul_le_mul hB1 (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _) hω₁_nn
    have h3 : ‖(B.inverse ∘L M - 1) (x - xStar)‖ ≤ ω₂ * t := by
      calc
        ‖(B.inverse ∘L M - 1) (x - xStar)‖
            ≤ ‖B.inverse ∘L M - 1‖ * t := ContinuousLinearMap.le_opNorm _ _
        _ ≤ ω₂ * t := mul_le_mul_of_nonneg_right hB2 (norm_nonneg _)
    calc
      ‖x + B.inverse (-(D.adjoint (F x)) + rem) - xStar‖
          = ‖(B.inverse ∘L M) (moorePenrose D hClosedD (linError 𝕜 F x xStar)) -
              (B.inverse ∘L M) ((moorePenrose D hClosedD - moorePenrose A hClosed) (F xStar)) -
              (B.inverse ∘L M - 1) (x - xStar) + B.inverse rem‖ := congrArg norm hnext_id
      _ ≤ ‖(B.inverse ∘L M) (moorePenrose D hClosedD (linError 𝕜 F x xStar)) -
            (B.inverse ∘L M) ((moorePenrose D hClosedD - moorePenrose A hClosed) (F xStar)) -
            (B.inverse ∘L M - 1) (x - xStar)‖ + ‖B.inverse rem‖ := norm_add_le _ _
      _ ≤ ‖(B.inverse ∘L M) (moorePenrose D hClosedD (linError 𝕜 F x xStar)) -
            (B.inverse ∘L M) ((moorePenrose D hClosedD - moorePenrose A hClosed) (F xStar))‖ +
            ‖(B.inverse ∘L M - 1) (x - xStar)‖ + ‖B.inverse rem‖ := by
          gcongr
          exact norm_sub_le _ _
      _ ≤ ‖(B.inverse ∘L M) (moorePenrose D hClosedD (linError 𝕜 F x xStar))‖ +
            ‖(B.inverse ∘L M) ((moorePenrose D hClosedD - moorePenrose A hClosed) (F xStar))‖ +
            ‖(B.inverse ∘L M - 1) (x - xStar)‖ + ‖B.inverse rem‖ := by
          gcongr
          exact norm_sub_le _ _
      _ ≤ ω₁ * (‖moorePenrose D hClosedD‖ * ‖linError 𝕜 F x xStar‖) +
            ω₁ * (‖moorePenrose D hClosedD - moorePenrose A hClosed‖ * ‖F xStar‖) +
            ω₂ * t + ω₁ * ϑ * ‖gaussNewtonStep 𝕜 F x hClosedD‖ := by
          gcongr
      _ = ω₁ * ‖moorePenrose D hClosedD‖ * ‖linError 𝕜 F x xStar‖ +
            ω₁ * ‖moorePenrose D hClosedD - moorePenrose A hClosed‖ * ‖F xStar‖ +
            ω₂ * t + ω₁ * ϑ * ‖gaussNewtonStep 𝕜 F x hClosedD‖ := by ring
  have hterm1 :
      ω₁ * ‖moorePenrose D hClosedD‖ * ‖linError 𝕜 F x xStar‖ ≤
        ω₁ * (β / (1 - β * (f' t + 1))) * majorantError f f' t 0 := by
    have hmul : ‖moorePenrose D hClosedD‖ * ‖linError 𝕜 F x xStar‖ ≤
        (β / (1 - β * (f' t + 1))) * majorantError f f' t 0 :=
      mul_le_mul hmpD_le herr_le (norm_nonneg _) ((norm_nonneg _).trans hmpD_le)
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left hmul hω₁_nn
  have hterm2 :
      ω₁ * ‖moorePenrose D hClosedD - moorePenrose A hClosed‖ * ‖F xStar‖ ≤
        ω₁ * (Real.sqrt 2 * β ^ 2 * (f' t + 1) / (1 - β * (f' t + 1))) * ‖F xStar‖ := by
    have hmul : ‖moorePenrose D hClosedD - moorePenrose A hClosed‖ * ‖F xStar‖ ≤
        (Real.sqrt 2 * β ^ 2 * (f' t + 1) / (1 - β * (f' t + 1))) * ‖F xStar‖ :=
      mul_le_mul_of_nonneg_right hmp_diff_le (norm_nonneg _)
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left hmul hω₁_nn
  have hterm4 :
      ω₁ * ϑ * ‖gaussNewtonStep 𝕜 F x hClosedD‖ ≤
        ω₁ * ϑ *
          ((β * majorantError f f' t 0 +
              Real.sqrt 2 * ‖F xStar‖ * β ^ 2 * (f' t + 1)) /
            (1 - β * (f' t + 1)) + t) :=
    mul_le_mul_of_nonneg_left hSF_le (mul_nonneg hω₁_nn hϑ_nn)
  have hcomb :
      ‖x + B.inverse (-(D.adjoint (F x)) + rem) - xStar‖ ≤
        ω₁ * (β / (1 - β * (f' t + 1))) * majorantError f f' t 0 +
          ω₁ * (Real.sqrt 2 * β ^ 2 * (f' t + 1) / (1 - β * (f' t + 1))) * ‖F xStar‖ +
          ω₂ * t +
          ω₁ * ϑ *
            ((β * majorantError f f' t 0 +
                Real.sqrt 2 * ‖F xStar‖ * β ^ 2 * (f' t + 1)) /
              (1 - β * (f' t + 1)) + t) :=
    htri.trans (by linarith [hterm1, hterm2, hterm4])
  have htt1_rhs :
      ω₁ * (β / (1 - β * (f' t + 1))) * majorantError f f' t 0 +
          ω₁ * (Real.sqrt 2 * β ^ 2 * (f' t + 1) / (1 - β * (f' t + 1))) * ‖F xStar‖ +
          ω₂ * t +
          ω₁ * ϑ *
            ((β * majorantError f f' t 0 +
                Real.sqrt 2 * ‖F xStar‖ * β ^ 2 * (f' t + 1)) /
              (1 - β * (f' t + 1)) + t) =
        (1 + ϑ) * ω₁ * β *
            ((t * f' t - f t) / (t ^ 2 * (1 - β * (f' t + 1)))) * t ^ 2 +
          ((1 + ϑ) * ω₁ * Real.sqrt 2 * ‖F xStar‖ * β ^ 2 * (f' t + 1) /
              (t * (1 - β * (f' t + 1))) + ω₁ * ϑ + ω₂) * t := by
    rw [majorantError_zero_right_of_zero hf0]
    field_simp [ht_pos.ne']
    ring
  have htt1 :
      ‖x + B.inverse (-(D.adjoint (F x)) + rem) - xStar‖ ≤
        (1 + ϑ) * ω₁ * β *
            ((t * f' t - f t) / (t ^ 2 * (1 - β * (f' t + 1)))) * t ^ 2 +
          ((1 + ϑ) * ω₁ * Real.sqrt 2 * ‖F xStar‖ * β ^ 2 * (f' t + 1) /
              (t * (1 - β * (f' t + 1))) + ω₁ * ϑ + ω₂) * t :=
    hcomb.trans_eq htt1_rhs
  have hfactor_eq :
      (1 + ϑ) * ω₁ * β *
            ((t * f' t - f t) / (t ^ 2 * (1 - β * (f' t + 1)))) * t ^ 2 +
          ((1 + ϑ) * ω₁ * Real.sqrt 2 * ‖F xStar‖ * β ^ 2 * (f' t + 1) /
              (t * (1 - β * (f' t + 1))) + ω₁ * ϑ + ω₂) * t =
        ((1 + ϑ) * ω₁ * β * (t * f' t - f t + Real.sqrt 2 * ‖F xStar‖ * β * (f' t + 1)) /
            (t * (1 - β * (f' t + 1))) + ω₁ * ϑ + ω₂) * t := by
    field_simp [ht_pos.ne']
    ring
  have hq_lt :
      (1 + ϑ) * ω₁ * β * (t * f' t - f t + Real.sqrt 2 * ‖F xStar‖ * β * (f' t + 1)) /
          (t * (1 - β * (f' t + 1))) + ω₁ * ϑ + ω₂ < 1 :=
    majorantContraction_lt_one_of_mem_Ioo_majorantRho hR.le hf0 hf'0 hderiv hf'_cont hf'_conv
      hf'_mono.monotoneOn (norm_nonneg _) (norm_nonneg _) hϑ_nn hω₁_nn ⟨ht_pos, ht_rho⟩
  have hstrict : ‖x + B.inverse (-(D.adjoint (F x)) + rem) - xStar‖ < t := by
    calc
      ‖x + B.inverse (-(D.adjoint (F x)) + rem) - xStar‖
          ≤ ((1 + ϑ) * ω₁ * β *
                (t * f' t - f t + Real.sqrt 2 * ‖F xStar‖ * β * (f' t + 1)) /
              (t * (1 - β * (f' t + 1))) + ω₁ * ϑ + ω₂) * t := htt1.trans_eq hfactor_eq
      _ < 1 * t := mul_lt_mul_of_pos_right hq_lt ht_pos
      _ = t := one_mul t
  exact ⟨hM_inv, huniq, htt1, hstrict⟩

end StepBounds

/-! ### Main convergence theorem and exact-residual specialization -/

section Convergence

/-- Local well-definedness and linear–quadratic convergence of inexact Gauss–Newton like methods
under a majorant condition. -/
theorem inexactGaussNewton_converges {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [CompleteSpace Y]
    {Ω : Set X} {F : X → Y} {xStar : X} {R ϑ ω₁ ω₂ : ℝ} {f f' : ℝ → ℝ}
    (hΩ : IsOpen Ω)
    (hF : ContDiffOn 𝕜 1 F Ω)
    (hxStar : xStar ∈ Ω)
    (hR : 0 < R)
    (hClosed : IsClosed ((fderiv 𝕜 F xStar).range : Set Y))
    (hstat : (fderiv 𝕜 F xStar).adjoint (F xStar) = 0)
    (hinj : Function.Injective (fderiv 𝕜 F xStar))
    (hf0 : f 0 = 0)
    (hf'0 : f' 0 = -1)
    (hderiv : ∀ t ∈ Set.Ico 0 R, HasDerivWithinAt f (f' t) (Set.Ico 0 R) t)
    (hf'_cont : ContinuousOn f' (Set.Ico 0 R))
    (hf'_conv : ConvexOn ℝ (Set.Ico 0 R) f')
    (hf'_mono : StrictMonoOn f' (Set.Ico 0 R))
    (hmaj : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Metric.ball xStar (domainKappa Ω xStar R),
      ‖fderiv 𝕜 F y - fderiv 𝕜 F (xStar + (τ : 𝕜) • (y - xStar))‖ ≤
        f' ‖y - xStar‖ - f' (τ * ‖y - xStar‖))
    (hϑ_nn : 0 ≤ ϑ)
    (hω₁_nn : 0 ≤ ω₁)
    (hcond : ω₁ * (majorantAlpha ‖F xStar‖ ‖moorePenrose (fderiv 𝕜 F xStar) hClosed‖ f' R +
      majorantAlpha ‖F xStar‖ ‖moorePenrose (fderiv 𝕜 F xStar) hClosed‖ f' R * ϑ + ϑ) + ω₂ < 1) :
    let β := ‖moorePenrose (fderiv 𝕜 F xStar) hClosed‖
    let κ := domainKappa Ω xStar R
    let ρ := majorantRho ‖F xStar‖ β ϑ ω₁ ω₂ f f' R
    let r := min κ ρ
    0 < r ∧ ∀ x₀ ∈ Metric.ball xStar r, x₀ ≠ xStar →
      ∀ (B P : ℕ → (X →L[𝕜] X)) (θ : ℕ → ℝ) (rem : ℕ → X),
        (∀ k, (B k).IsInvertible) →
        (∀ k, ‖(B k).inverse ∘L
          ((fderiv 𝕜 F (inexactGaussNewtonIter 𝕜 F B rem x₀ k)).adjoint ∘L
            fderiv 𝕜 F (inexactGaussNewtonIter 𝕜 F B rem x₀ k))‖ ≤ ω₁) →
        (∀ k, ‖(B k).inverse ∘L
          ((fderiv 𝕜 F (inexactGaussNewtonIter 𝕜 F B rem x₀ k)).adjoint ∘L
            fderiv 𝕜 F (inexactGaussNewtonIter 𝕜 F B rem x₀ k)) - 1‖ ≤ ω₂) →
        (∀ k, (P k).IsInvertible) →
        (∀ k, ‖P k (rem k)‖ ≤
          θ k * ‖P k ((fderiv 𝕜 F (inexactGaussNewtonIter 𝕜 F B rem x₀ k)).adjoint
            (F (inexactGaussNewtonIter 𝕜 F B rem x₀ k)))‖) →
        (∀ k, 0 ≤ θ k * opCond (P k ∘L
          ((fderiv 𝕜 F (inexactGaussNewtonIter 𝕜 F B rem x₀ k)).adjoint ∘L
            fderiv 𝕜 F (inexactGaussNewtonIter 𝕜 F B rem x₀ k))) ∧
          θ k * opCond (P k ∘L
            ((fderiv 𝕜 F (inexactGaussNewtonIter 𝕜 F B rem x₀ k)).adjoint ∘L
              fderiv 𝕜 F (inexactGaussNewtonIter 𝕜 F B rem x₀ k))) ≤ ϑ) →
        (∀ y ∈ Metric.ball xStar r,
          ((fderiv 𝕜 F y).adjoint ∘L fderiv 𝕜 F y).IsInvertible) ∧
        (∀ k, ∃! S : X,
          B k S = -((fderiv 𝕜 F (inexactGaussNewtonIter 𝕜 F B rem x₀ k)).adjoint
            (F (inexactGaussNewtonIter 𝕜 F B rem x₀ k))) + rem k ∧
          inexactGaussNewtonIter 𝕜 F B rem x₀ (k + 1) =
            inexactGaussNewtonIter 𝕜 F B rem x₀ k + S) ∧
        (∀ k, inexactGaussNewtonIter 𝕜 F B rem x₀ k ∈ Metric.ball xStar r) ∧
        Tendsto (inexactGaussNewtonIter 𝕜 F B rem x₀) atTop (𝓝 xStar) ∧
        ∀ k, ‖inexactGaussNewtonIter 𝕜 F B rem x₀ (k + 1) - xStar‖ ≤
          (1 + ϑ) * ω₁ * β *
              ((‖x₀ - xStar‖ * f' ‖x₀ - xStar‖ - f ‖x₀ - xStar‖) /
                (‖x₀ - xStar‖ ^ 2 * (1 - β * (f' ‖x₀ - xStar‖ + 1)))) *
              ‖inexactGaussNewtonIter 𝕜 F B rem x₀ k - xStar‖ ^ 2 +
            ((1 + ϑ) * ω₁ * Real.sqrt 2 * ‖F xStar‖ * β ^ 2 * (f' ‖x₀ - xStar‖ + 1) /
                (‖x₀ - xStar‖ * (1 - β * (f' ‖x₀ - xStar‖ + 1))) + ω₁ * ϑ + ω₂) *
              ‖inexactGaussNewtonIter 𝕜 F B rem x₀ k - xStar‖ := by
  dsimp only
  set β : ℝ := ‖moorePenrose (fderiv 𝕜 F xStar) hClosed‖
  set κ : ℝ := domainKappa Ω xStar R
  set ρ : ℝ := majorantRho ‖F xStar‖ β ϑ ω₁ ω₂ f f' R
  set r : ℝ := min κ ρ
  have hκ_pos : 0 < κ := domainKappa_pos hΩ hxStar hR
  have hρ_pos : 0 < ρ :=
    majorantRho_pos hR hf0 hf'0 hderiv hf'_cont hf'_conv hf'_mono.monotoneOn hcond
  have hr_pos : 0 < r := lt_min hκ_pos hρ_pos
  refine ⟨hr_pos, fun x₀ hx₀_ball hx₀_ne B P θ rem hB_inv hB1 hB2 hP_inv hrem hθ ↦ ?_⟩
  let x : ℕ → X := inexactGaussNewtonIter 𝕜 F B rem x₀
  have hnormal_ball :
      ∀ y ∈ Metric.ball xStar r, ((fderiv 𝕜 F y).adjoint ∘L fderiv 𝕜 F y).IsInvertible :=
    fun y hy ↦
      normal_isInvertible_on_ball_min_domainKappa_majorantRho hR hClosed hinj hf'0 hf'_cont
        hf'_mono hmaj hy
  have huniq : ∀ k : ℕ, ∃! S : X,
      B k S = -((fderiv 𝕜 F (x k)).adjoint (F (x k))) + rem k ∧
        x (k + 1) = x k + S := by
    intro k
    refine ⟨(B k).inverse (-((fderiv 𝕜 F (x k)).adjoint (F (x k))) + rem k),
      ⟨(hB_inv k).self_apply_inverse _, rfl⟩, fun S ⟨hBS, _⟩ ↦ ?_⟩
    rw [← hBS]
    exact ((hB_inv k).inverse_apply_self S).symm
  set t₀ : ℝ := ‖x₀ - xStar‖
  have ht₀_pos : 0 < t₀ := norm_pos_iff.2 (sub_ne_zero.2 hx₀_ne)
  have ht₀_lt_r : t₀ < r := by simpa only [Metric.mem_ball, dist_eq_norm, t₀] using hx₀_ball
  have ht₀_lt_κ : t₀ < κ := lt_of_lt_of_le ht₀_lt_r (min_le_left _ _)
  have ht₀_lt_ρ : t₀ < ρ := lt_of_lt_of_le ht₀_lt_r (min_le_right _ _)
  have hρ_le_ν : ρ ≤ majorantNu β f' R := majorantRho_le_majorantNu hR.le hf'0 hf'_cont
  have ht₀_lt_ν : t₀ < majorantNu β f' R := ht₀_lt_ρ.trans_le hρ_le_ν
  have ht₀_lt_R : t₀ < R := ht₀_lt_ν.trans_le (majorantNu_le hR.le)
  have hω₂_nn : 0 ≤ ω₂ := (norm_nonneg _).trans (hB2 0)
  have herr₀_nn : 0 ≤ t₀ * f' t₀ - f t₀ := by
    rw [← majorantError_zero_right_of_zero hf0 t₀]
    exact (norm_nonneg _).trans
      (norm_linError_le_majorantError hΩ hF hR hf0 hderiv hf'_cont hmaj ht₀_lt_κ)
  have hadd₁_nn : 0 ≤ f' t₀ + 1 := by
    have h0 : (0 : ℝ) ∈ Set.Ico 0 R := ⟨le_rfl, hR⟩
    have ht₀_mem : t₀ ∈ Set.Ico 0 R := ⟨ht₀_pos.le, ht₀_lt_R⟩
    linarith [hf'_mono.monotoneOn h0 ht₀_mem ht₀_pos.le, hf'0]
  have hden₀_pos : 0 < 1 - β * (f' t₀ + 1) :=
    sub_pos.2 (mul_add_one_lt_one_of_lt_majorantNu hR.le (norm_nonneg _)
      hf'_mono.monotoneOn ⟨ht₀_pos.le, ht₀_lt_ν⟩)
  set A₀ : ℝ :=
    (1 + ϑ) * ω₁ * β *
      ((t₀ * f' t₀ - f t₀) / (t₀ ^ 2 * (1 - β * (f' t₀ + 1))))
  set B₀ : ℝ :=
    (1 + ϑ) * ω₁ * Real.sqrt 2 * ‖F xStar‖ * β ^ 2 * (f' t₀ + 1) /
      (t₀ * (1 - β * (f' t₀ + 1))) + ω₁ * ϑ + ω₂
  set q : ℝ := A₀ * t₀ + B₀
  have hA₀_nn : 0 ≤ A₀ := by
    have hβ_nn : 0 ≤ β := norm_nonneg _
    positivity
  have hq_eq :
      q = (1 + ϑ) * ω₁ * β *
          (t₀ * f' t₀ - f t₀ + Real.sqrt 2 * ‖F xStar‖ * β * (f' t₀ + 1)) /
          (t₀ * (1 - β * (f' t₀ + 1))) + ω₁ * ϑ + ω₂ := by
    simp only [q, A₀, B₀]
    field_simp [ht₀_pos.ne']
    ring
  have hq_nn : 0 ≤ q := by
    rw [hq_eq]
    have hβ_nn : 0 ≤ β := norm_nonneg _
    positivity
  have hq_lt : q < 1 := by
    rw [hq_eq]
    exact majorantContraction_lt_one_of_mem_Ioo_majorantRho hR.le hf0 hf'0 hderiv hf'_cont
      hf'_conv hf'_mono.monotoneOn (norm_nonneg _) (norm_nonneg _) hϑ_nn hω₁_nn
      ⟨ht₀_pos, ht₀_lt_ρ⟩
  have hstep : ∀ k : ℕ,
      x k ∈ Metric.ball xStar r →
      ‖x k - xStar‖ ≤ t₀ →
      x (k + 1) ∈ Metric.ball xStar r ∧
        ‖x (k + 1) - xStar‖ ≤ A₀ * ‖x k - xStar‖ ^ 2 + B₀ * ‖x k - xStar‖ ∧
        ‖x (k + 1) - xStar‖ ≤ q * ‖x k - xStar‖ := by
    intro k hxk_ball hxk_le
    by_cases hxk_eq : x k = xStar
    · have hzero_adj : (fderiv 𝕜 F (x k)).adjoint (F (x k)) = 0 := by
        simpa only [hxk_eq] using hstat
      have hPrem0 : P k (rem k) = 0 := by
        have hle := hrem k
        rw [hzero_adj, map_zero, norm_zero, mul_zero] at hle
        exact norm_le_zero_iff.1 hle
      have hrem0 : rem k = 0 := by
        simpa only [hPrem0, map_zero] using ((hP_inv k).inverse_apply_self (rem k)).symm
      have hnext_eq : x (k + 1) = xStar := by
        change x k + (B k).inverse (-((fderiv 𝕜 F (x k)).adjoint (F (x k))) + rem k) = xStar
        rw [hzero_adj, hrem0, neg_zero, add_zero, map_zero, add_zero, hxk_eq]
      have hnext_ball : x (k + 1) ∈ Metric.ball xStar r := by
        simpa only [hnext_eq, Metric.mem_ball, dist_self] using hr_pos
      have hzero_norm : ‖x (k + 1) - xStar‖ = 0 := by simp [hnext_eq]
      refine ⟨hnext_ball, ?_, ?_⟩
      · simp [hnext_eq, hxk_eq]
      · simp [hnext_eq, hxk_eq]
    · obtain ⟨_, _, htt1, hstrict⟩ :=
        inexactGaussNewtonStep_bounds hΩ hF hR hClosed hinj hstat hf0 hf'0 hderiv hf'_cont
          hf'_conv hf'_mono hmaj hϑ_nn hω₁_nn hxk_ball hxk_eq (hB_inv k) (hB1 k) (hB2 k)
          (hP_inv k) (hrem k) (hθ k).2
      have hnext_lt : ‖x (k + 1) - xStar‖ < r :=
        hstrict.trans (lt_of_le_of_lt hxk_le ht₀_lt_r)
      have hnext_ball : x (k + 1) ∈ Metric.ball xStar r := by
        simpa only [Metric.mem_ball, dist_eq_norm] using hnext_lt
      set t : ℝ := ‖x k - xStar‖
      have ht_pos : 0 < t := norm_pos_iff.2 (sub_ne_zero.2 hxk_eq)
      have ht_mem_nu : t ∈ Set.Ioo 0 (majorantNu β f' R) :=
        ⟨ht_pos, hxk_le.trans_lt ht₀_lt_ν⟩
      have ht₀_mem_nu : t₀ ∈ Set.Ioo 0 (majorantNu β f' R) := ⟨ht₀_pos, ht₀_lt_ν⟩
      have hm1 :
          (t * f' t - f t) / (t ^ 2 * (1 - β * (f' t + 1))) ≤
            (t₀ * f' t₀ - f t₀) / (t₀ ^ 2 * (1 - β * (f' t₀ + 1))) :=
        monotoneOn_majorantError_div_sq_mul_one_sub hR.le hf0 hderiv hf'_cont hf'_conv
          hf'_mono.monotoneOn (norm_nonneg _) ht_mem_nu ht₀_mem_nu hxk_le
      have hm2 :
          (f' t + 1) / (t * (1 - β * (f' t + 1))) ≤
            (f' t₀ + 1) / (t₀ * (1 - β * (f' t₀ + 1))) :=
        monotoneOn_add_one_div_mul_one_sub hR.le hf'0 hf'_conv hf'_mono.monotoneOn
          (norm_nonneg _) ht_mem_nu ht₀_mem_nu hxk_le
      have hcoeff1 : 0 ≤ (1 + ϑ) * ω₁ * β := by
        have hβ_nn : 0 ≤ β := norm_nonneg _
        positivity
      have hcoeff2 : 0 ≤ (1 + ϑ) * ω₁ * Real.sqrt 2 * ‖F xStar‖ * β ^ 2 := by
        have hβ_nn : 0 ≤ β := norm_nonneg _
        positivity
      have hquad_le :
          (1 + ϑ) * ω₁ * β * ((t * f' t - f t) / (t ^ 2 * (1 - β * (f' t + 1)))) * t ^ 2 +
              ((1 + ϑ) * ω₁ * Real.sqrt 2 * ‖F xStar‖ * β ^ 2 * (f' t + 1) /
                  (t * (1 - β * (f' t + 1))) + ω₁ * ϑ + ω₂) * t ≤
            A₀ * t ^ 2 + B₀ * t := by
        have hm2' :
            (1 + ϑ) * ω₁ * Real.sqrt 2 * ‖F xStar‖ * β ^ 2 * (f' t + 1) /
                (t * (1 - β * (f' t + 1))) ≤
              (1 + ϑ) * ω₁ * Real.sqrt 2 * ‖F xStar‖ * β ^ 2 * (f' t₀ + 1) /
                (t₀ * (1 - β * (f' t₀ + 1))) := by
          rw [mul_div_assoc, mul_div_assoc]
          exact mul_le_mul_of_nonneg_left hm2 hcoeff2
        have hm1' :
            (1 + ϑ) * ω₁ * β * ((t * f' t - f t) / (t ^ 2 * (1 - β * (f' t + 1)))) * t ^ 2 ≤
              A₀ * t ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm1 hcoeff1) (sq_nonneg t)
        have hlin' :
            ((1 + ϑ) * ω₁ * Real.sqrt 2 * ‖F xStar‖ * β ^ 2 * (f' t + 1) /
                (t * (1 - β * (f' t + 1))) + ω₁ * ϑ + ω₂) * t ≤
              B₀ * t := by
          refine mul_le_mul_of_nonneg_right ?_ ht_pos.le
          exact add_le_add (add_le_add hm2' le_rfl) le_rfl
        exact add_le_add hm1' hlin'
      have hq2_k : ‖x (k + 1) - xStar‖ ≤ A₀ * t ^ 2 + B₀ * t := by
        exact htt1.trans hquad_le
      have hq_k : ‖x (k + 1) - xStar‖ ≤ q * t := by
        calc
          ‖x (k + 1) - xStar‖ ≤ A₀ * t ^ 2 + B₀ * t := hq2_k
          _ = (A₀ * t + B₀) * t := by ring
          _ ≤ (A₀ * t₀ + B₀) * t := by gcongr
          _ = q * t := rfl
      exact ⟨hnext_ball, hq2_k, hq_k⟩
  have hinv : ∀ k : ℕ, x k ∈ Metric.ball xStar r ∧ ‖x k - xStar‖ ≤ t₀ := by
    intro k
    induction k with
    | zero => exact ⟨hx₀_ball, le_rfl⟩
    | succ k ih =>
      obtain ⟨hball, _, hq_k⟩ := hstep k ih.1 ih.2
      have hle : ‖x (k + 1) - xStar‖ ≤ t₀ :=
        hq_k.trans ((mul_le_of_le_one_left (norm_nonneg _) hq_lt.le).trans ih.2)
      exact ⟨hball, hle⟩
  have hdecay : ∀ k : ℕ, ‖x k - xStar‖ ≤ q ^ k * t₀ := by
    intro k
    induction k with
    | zero =>
      dsimp only [x]
      simp [t₀]
    | succ k ih =>
      obtain ⟨_, _, hq_k⟩ := hstep k (hinv k).1 (hinv k).2
      calc
        ‖x (k + 1) - xStar‖ ≤ q * ‖x k - xStar‖ := hq_k
        _ ≤ q * (q ^ k * t₀) := mul_le_mul_of_nonneg_left ih hq_nn
        _ = q ^ (k + 1) * t₀ := by rw [pow_succ', mul_assoc]
  have htend_norm : Tendsto (fun k : ℕ ↦ ‖x k - xStar‖) atTop (𝓝 0) := by
    have hpow : Tendsto (fun k : ℕ ↦ q ^ k * t₀) atTop (𝓝 (0 * t₀)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt).mul_const t₀
    rw [zero_mul] at hpow
    exact squeeze_zero (fun k ↦ norm_nonneg _) hdecay hpow
  have htend : Tendsto x atTop (𝓝 xStar) :=
    tendsto_iff_norm_sub_tendsto_zero.2 htend_norm
  have hq2_all : ∀ k : ℕ, ‖x (k + 1) - xStar‖ ≤ A₀ * ‖x k - xStar‖ ^ 2 + B₀ * ‖x k - xStar‖ :=
    fun k ↦ (hstep k (hinv k).1 (hinv k).2).2.1
  exact ⟨hnormal_ball, huniq, fun k ↦ (hinv k).1, htend, hq2_all⟩

/-- Specialization of `inexactGaussNewton_converges` to exact-residual Gauss–Newton like
methods (`ϑ = 0`). -/
theorem gaussNewtonLike_converges {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [CompleteSpace Y]
    {Ω : Set X} {F : X → Y} {xStar : X} {R ω₁ ω₂ : ℝ} {f f' : ℝ → ℝ}
    (hΩ : IsOpen Ω)
    (hF : ContDiffOn 𝕜 1 F Ω)
    (hxStar : xStar ∈ Ω)
    (hR : 0 < R)
    (hClosed : IsClosed ((fderiv 𝕜 F xStar).range : Set Y))
    (hstat : (fderiv 𝕜 F xStar).adjoint (F xStar) = 0)
    (hinj : Function.Injective (fderiv 𝕜 F xStar))
    (hf0 : f 0 = 0)
    (hf'0 : f' 0 = -1)
    (hderiv : ∀ t ∈ Set.Ico 0 R, HasDerivWithinAt f (f' t) (Set.Ico 0 R) t)
    (hf'_cont : ContinuousOn f' (Set.Ico 0 R))
    (hf'_conv : ConvexOn ℝ (Set.Ico 0 R) f')
    (hf'_mono : StrictMonoOn f' (Set.Ico 0 R))
    (hmaj : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Metric.ball xStar (domainKappa Ω xStar R),
      ‖fderiv 𝕜 F y - fderiv 𝕜 F (xStar + (τ : 𝕜) • (y - xStar))‖ ≤
        f' ‖y - xStar‖ - f' (τ * ‖y - xStar‖))
    (hω₁_nn : 0 ≤ ω₁)
    (hcond : ω₁ * majorantAlpha ‖F xStar‖ ‖moorePenrose (fderiv 𝕜 F xStar) hClosed‖ f' R +
      ω₂ < 1) :
    let β := ‖moorePenrose (fderiv 𝕜 F xStar) hClosed‖
    let κ := domainKappa Ω xStar R
    let ρ := majorantRho ‖F xStar‖ β 0 ω₁ ω₂ f f' R
    let r := min κ ρ
    0 < r ∧ ∀ x₀ ∈ Metric.ball xStar r, x₀ ≠ xStar →
      ∀ (B : ℕ → (X →L[𝕜] X)),
        (∀ k, (B k).IsInvertible) →
        (∀ k, ‖(B k).inverse ∘L
          ((fderiv 𝕜 F (gaussNewtonLikeIter 𝕜 F B x₀ k)).adjoint ∘L
            fderiv 𝕜 F (gaussNewtonLikeIter 𝕜 F B x₀ k))‖ ≤ ω₁) →
        (∀ k, ‖(B k).inverse ∘L
          ((fderiv 𝕜 F (gaussNewtonLikeIter 𝕜 F B x₀ k)).adjoint ∘L
            fderiv 𝕜 F (gaussNewtonLikeIter 𝕜 F B x₀ k)) - 1‖ ≤ ω₂) →
        (∀ y ∈ Metric.ball xStar r,
          ((fderiv 𝕜 F y).adjoint ∘L fderiv 𝕜 F y).IsInvertible) ∧
        (∀ k, ∃! S : X,
          B k S = -((fderiv 𝕜 F (gaussNewtonLikeIter 𝕜 F B x₀ k)).adjoint
            (F (gaussNewtonLikeIter 𝕜 F B x₀ k))) ∧
          gaussNewtonLikeIter 𝕜 F B x₀ (k + 1) =
            gaussNewtonLikeIter 𝕜 F B x₀ k + S) ∧
        (∀ k, gaussNewtonLikeIter 𝕜 F B x₀ k ∈ Metric.ball xStar r) ∧
        Tendsto (gaussNewtonLikeIter 𝕜 F B x₀) atTop (𝓝 xStar) ∧
        ∀ k, ‖gaussNewtonLikeIter 𝕜 F B x₀ (k + 1) - xStar‖ ≤
          ω₁ * β *
              ((‖x₀ - xStar‖ * f' ‖x₀ - xStar‖ - f ‖x₀ - xStar‖) /
                (‖x₀ - xStar‖ ^ 2 * (1 - β * (f' ‖x₀ - xStar‖ + 1)))) *
              ‖gaussNewtonLikeIter 𝕜 F B x₀ k - xStar‖ ^ 2 +
            (ω₁ * Real.sqrt 2 * ‖F xStar‖ * β ^ 2 * (f' ‖x₀ - xStar‖ + 1) /
                (‖x₀ - xStar‖ * (1 - β * (f' ‖x₀ - xStar‖ + 1))) + ω₂) *
              ‖gaussNewtonLikeIter 𝕜 F B x₀ k - xStar‖ := by
  dsimp only
  have hcond' :
      ω₁ * (majorantAlpha ‖F xStar‖ ‖moorePenrose (fderiv 𝕜 F xStar) hClosed‖ f' R +
        majorantAlpha ‖F xStar‖ ‖moorePenrose (fderiv 𝕜 F xStar) hClosed‖ f' R * 0 + 0) +
        ω₂ < 1 := by
    simpa only [mul_zero, add_zero] using hcond
  obtain ⟨hr_pos, hmain⟩ :=
    inexactGaussNewton_converges hΩ hF hxStar hR hClosed hstat hinj hf0 hf'0 hderiv hf'_cont
      hf'_conv hf'_mono hmaj le_rfl hω₁_nn hcond'
  refine ⟨hr_pos, fun x₀ hx₀_ball hx₀_ne B hB_inv hB1 hB2 ↦ ?_⟩
  have hrem0 :
      ∀ k : ℕ, ‖(1 : X →L[𝕜] X) 0‖ ≤
        0 * ‖(1 : X →L[𝕜] X)
          ((fderiv 𝕜 F (inexactGaussNewtonIter 𝕜 F B (fun _ ↦ 0) x₀ k)).adjoint
            (F (inexactGaussNewtonIter 𝕜 F B (fun _ ↦ 0) x₀ k)))‖ := by
    intro k
    simp
  have hθ0 :
      ∀ k : ℕ, 0 ≤ 0 * opCond ((1 : X →L[𝕜] X) ∘L
        ((fderiv 𝕜 F (inexactGaussNewtonIter 𝕜 F B (fun _ ↦ 0) x₀ k)).adjoint ∘L
          fderiv 𝕜 F (inexactGaussNewtonIter 𝕜 F B (fun _ ↦ 0) x₀ k))) ∧
        0 * opCond ((1 : X →L[𝕜] X) ∘L
          ((fderiv 𝕜 F (inexactGaussNewtonIter 𝕜 F B (fun _ ↦ 0) x₀ k)).adjoint ∘L
            fderiv 𝕜 F (inexactGaussNewtonIter 𝕜 F B (fun _ ↦ 0) x₀ k))) ≤ 0 := by
    intro k
    simp
  obtain ⟨hnormal, huniq, hball, htend, hq2⟩ :=
    hmain x₀ hx₀_ball hx₀_ne B (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) hB_inv
      (fun k ↦ by simpa only [gaussNewtonLikeIter_def] using hB1 k)
      (fun k ↦ by simpa only [gaussNewtonLikeIter_def] using hB2 k)
      (fun _ ↦ ContinuousLinearMap.isInvertible_equiv
        (f := ContinuousLinearEquiv.refl 𝕜 X))
      hrem0 hθ0
  refine ⟨hnormal, ?_, ?_, ?_, ?_⟩
  · intro k
    simpa only [gaussNewtonLikeIter_def, add_zero] using huniq k
  · intro k
    simpa only [gaussNewtonLikeIter_def] using hball k
  · simpa only [gaussNewtonLikeIter_def] using htend
  · intro k
    have hk := hq2 k
    simp only [add_zero, one_mul, mul_zero] at hk
    simpa only [gaussNewtonLikeIter_def] using hk

end Convergence

end Papers.arxiv_1008_1916
