module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: O. P. Ferreira, M. L. N. Goncalves, P. R.
   Oliveira, "Local convergence analysis of inexact Gauss-Newton like methods under majorant
   condition", arXiv:1008.1916v1, https://arxiv.org/abs/1008.1916. Public domain dedication under
   CC Public Domain (https://creativecommons.org/licenses/publicdomain/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_1008_1916.LocalConvergence

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Local Convergence under a Lipschitz Condition

Formalization of the Lipschitz special case of local convergence for inexact Gauss–Newton like
methods and its exact-residual specialization, together with an explicit overdetermined nonlinear
least-squares witness, from Ferreira, Goncalves, and Oliveira, *Local convergence analysis of
inexact Gauss-Newton like methods under majorant condition* (`arXiv:1008.1916v1`, Section 3.1).

## Main declarations

* `Papers.«arxiv-1008.1916».lipschitzInexactGaussNewton_converges`: local well-definedness,
  convergence ball invariance, linear convergence, and explicit quadratic–linear error bound for
  inexact Gauss–Newton like methods when `fderiv 𝕜 F` is `K`-Lipschitz on
  `Metric.ball xStar (domainKappa Ω xStar R)`, proving `0 < r` whenever `0 < β`.
* `Papers.«arxiv-1008.1916».lipschitzInexactGaussNewton_converges_nontrivial`: specialization to
  nontrivial domain spaces `X`, establishing `0 < r` unconditionally via
  `norm_moorePenrose_pos`.
* `Papers.«arxiv-1008.1916».lipschitzGaussNewtonLike_converges` and
  `Papers.«arxiv-1008.1916».lipschitzGaussNewtonLike_converges_nontrivial`: exact-residual
  (`ϑ = 0`) specialization to Gauss–Newton like methods under the Lipschitz condition.
* `Papers.«arxiv-1008.1916».exists_overdetermined_lipschitzInexactGaussNewton_witness`:
  non-degenerate overdetermined real witness on
  `EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)` invoking
  `lipschitzInexactGaussNewton_converges` directly.

## Source correspondence

* Section 3.1, Theorem 16 and Eq. (15):
  `lipschitzInexactGaussNewton_converges`, `lipschitzInexactGaussNewton_converges_nontrivial`.
* Section 3.1, Corollary 17 and Eq. (16):
  `lipschitzGaussNewtonLike_converges`, `lipschitzGaussNewtonLike_converges_nontrivial`.
* Section 3.1, Theorem 16 intended-domain non-vacuity check:
  `exists_overdetermined_lipschitzInexactGaussNewton_witness`.
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProduct InnerProductSpace

namespace Papers.arxiv_1008_1916

/-! ### Quadratic scalar majorant reduction -/

section LipschitzMajorant

private lemma lipschitzMajorant_deriv {K κ : ℝ} :
    ∀ t ∈ Set.Ico 0 κ,
      HasDerivWithinAt (fun u : ℝ ↦ K * u ^ 2 / 2 - u) (K * t - 1) (Set.Ico 0 κ) t := by
  intro t _
  have h1 : HasDerivAt (fun u : ℝ ↦ K * u ^ 2 / 2 - u) (K * (2 * t ^ (2 - 1)) / 2 - 1) t :=
    (((hasDerivAt_pow 2 t).const_mul K).div_const 2).sub (hasDerivAt_id t)
  have h2 : K * (2 * t ^ (2 - 1)) / 2 - 1 = K * t - 1 := by ring
  exact (h2 ▸ h1).hasDerivWithinAt

private lemma lipschitzMajorant_convexOn {K κ : ℝ} :
    ConvexOn ℝ (Set.Ico 0 κ) (fun u : ℝ ↦ K * u - 1) := by
  refine ⟨convex_Ico 0 κ, fun x _ y _ a b _ _ hab ↦ ?_⟩
  simp only [smul_eq_mul]
  exact le_of_eq <| by
    calc
      K * (a * x + b * y) - 1 = K * (a * x + b * y) - (a + b) := by rw [hab]
      _ = a * (K * x - 1) + b * (K * y - 1) := by ring

private lemma lipschitzMajorant_rightDerivZero {K κ : ℝ} (hκ : 0 < κ) :
    rightDerivZero (fun u : ℝ ↦ K * u - 1) κ = K := by
  rw [rightDerivZero_def]
  have himg : ((fun u : ℝ ↦ ((K * u - 1) - (K * 0 - 1)) / u) '' Set.Ioo 0 κ) = {K} := by
    ext y
    simp only [Set.mem_image, Set.mem_Ioo, Set.mem_singleton_iff]
    constructor
    · rintro ⟨u, hu, rfl⟩
      field_simp [hu.1.ne']
      ring
    · rintro rfl
      refine ⟨κ / 2, ⟨half_pos hκ, half_lt_self hκ⟩, ?_⟩
      field_simp [hκ.ne']
      ring
  rw [himg, csInf_singleton]

private lemma lipschitzMajorant_cond {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {Ω : Set X} {F : X → Y} {xStar : X} {R K : ℝ}
    (hΩ : IsOpen Ω) (hxStar : xStar ∈ Ω) (hR : 0 < R)
    (hLip : ∀ x ∈ Metric.ball xStar (domainKappa Ω xStar R),
      ∀ y ∈ Metric.ball xStar (domainKappa Ω xStar R),
      ‖fderiv 𝕜 F x - fderiv 𝕜 F y‖ ≤ K * ‖x - y‖) :
    ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Metric.ball xStar (domainKappa Ω xStar (domainKappa Ω xStar R)),
      ‖fderiv 𝕜 F y - fderiv 𝕜 F (xStar + (τ : 𝕜) • (y - xStar))‖ ≤
        (K * ‖y - xStar‖ - 1) - (K * (τ * ‖y - xStar‖) - 1) := by
  intro τ hτ y hy
  rw [domainKappa_kappa_eq hΩ hxStar hR] at hy
  have hmid : xStar + (τ : 𝕜) • (y - xStar) ∈ Metric.ball xStar (domainKappa Ω xStar R) := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, RCLike.norm_ofReal,
      abs_of_nonneg hτ.1]
    have hy_dist : ‖y - xStar‖ < domainKappa Ω xStar R := by
      simpa only [Metric.mem_ball, dist_eq_norm] using hy
    exact (mul_le_of_le_one_left (norm_nonneg _) hτ.2).trans_lt hy_dist
  have hle := hLip y hy (xStar + (τ : 𝕜) • (y - xStar)) hmid
  have hdiff : y - (xStar + (τ : 𝕜) • (y - xStar)) = ((1 - τ : ℝ) : 𝕜) • (y - xStar) := by
    rw [RCLike.ofReal_sub, RCLike.ofReal_one, sub_smul, one_smul]
    abel
  have hnorm : ‖y - (xStar + (τ : 𝕜) • (y - xStar))‖ = (1 - τ) * ‖y - xStar‖ := by
    rw [hdiff, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (sub_nonneg.2 hτ.2)]
  rw [hnorm] at hle
  linarith

private lemma sSup_Ico_zero {a : ℝ} (ha : 0 < a) : sSup (Set.Ico 0 a) = a := by
  refine le_antisymm (csSup_le ⟨0, ⟨le_rfl, ha⟩⟩ fun _ ht ↦ ht.2.le) ?_
  refine le_of_forall_lt fun r hr ↦ ?_
  have hm : (max r 0 + a) / 2 ∈ Set.Ico 0 a := by
    refine ⟨by positivity, ?_⟩
    linarith [max_lt hr ha]
  have hle := le_csSup (⟨a, fun _ ht ↦ ht.2.le⟩ : BddAbove (Set.Ico 0 a)) hm
  have hlt : r < (max r 0 + a) / 2 := by linarith [le_max_left r 0]
  exact hlt.trans_le hle

private lemma sSup_Ioo_zero {a : ℝ} (ha : 0 < a) : sSup (Set.Ioo 0 a) = a := by
  refine le_antisymm (csSup_le ⟨a / 2, half_pos ha, half_lt_self ha⟩ fun _ ht ↦ ht.2.le) ?_
  refine le_of_forall_lt fun r hr ↦ ?_
  have hm : (max r 0 + a) / 2 ∈ Set.Ioo 0 a := by
    refine ⟨?_, ?_⟩
    · have : 0 ≤ max r 0 := le_max_right r 0
      linarith
    · linarith [max_lt hr ha]
  have hle := le_csSup (⟨a, fun _ ht ↦ ht.2.le⟩ : BddAbove (Set.Ioo 0 a)) hm
  have hlt : r < (max r 0 + a) / 2 := by linarith [le_max_left r 0]
  exact hlt.trans_le hle

private lemma lipschitz_majorantNu_eq {β K κ : ℝ} (hβ : 0 < β) (hK : 0 < K) (hκ : 0 < κ) :
    majorantNu β (fun u : ℝ ↦ K * u - 1) κ = min κ (1 / (β * K)) := by
  have hβK_pos : 0 < β * K := mul_pos hβ hK
  have hset : {t ∈ Set.Ico 0 κ | β * (K * t - 1 + 1) < 1} = Set.Ico 0 (min κ (1 / (β * K))) := by
    ext t
    simp only [mem_ofPred_eq, Set.mem_Ico, sub_add_cancel, lt_min_iff]
    constructor
    · rintro ⟨⟨ht0, htκ⟩, hlt⟩
      have hlt' : t < 1 / (β * K) := (lt_div_iff₀' hβK_pos).2 (by simpa only [mul_assoc] using hlt)
      exact ⟨ht0, ⟨htκ, hlt'⟩⟩
    · rintro ⟨ht0, ⟨htκ, hlt'⟩⟩
      have hlt : β * (K * t) < 1 := by
        simpa only [mul_assoc] using (lt_div_iff₀' hβK_pos).1 hlt'
      exact ⟨⟨ht0, htκ⟩, hlt⟩
  rw [majorantNu_def, hset]
  exact sSup_Ico_zero (lt_min hκ (one_div_pos.2 hβK_pos))

private lemma lipschitz_rho_bounds {c β K ϑ ω₁ ω₂ : ℝ}
    (hc : 0 ≤ c) (hβ : 0 < β) (hK : 0 < K) (hϑ_nn : 0 ≤ ϑ) (hω₁_nn : 0 ≤ ω₁)
    (hcond : ω₁ * (Real.sqrt 2 * c * β ^ 2 * K + Real.sqrt 2 * c * β ^ 2 * K * ϑ + ϑ) +
      ω₂ < 1) :
    let ρ :=
      (2 * (1 - ω₁ * ϑ - ω₂) - 2 * Real.sqrt 2 * c * K * β ^ 2 * ω₁ * (1 + ϑ)) /
        (β * K * (2 + ω₁ - ϑ * ω₁ - 2 * ω₂))
    0 < 2 + ω₁ - ϑ * ω₁ - 2 * ω₂ ∧ 0 < ρ ∧ ρ ≤ 1 / (β * K) := by
  dsimp only
  set α : ℝ := Real.sqrt 2 * c * β ^ 2 * K
  have hα_nn : 0 ≤ α := by positivity
  have hαϑ_le : ϑ ≤ α + α * ϑ + ϑ := by nlinarith
  have hωϑ_lt : ω₁ * ϑ + ω₂ < 1 := by
    have hmul : ω₁ * ϑ ≤ ω₁ * (α + α * ϑ + ϑ) := mul_le_mul_of_nonneg_left hαϑ_le hω₁_nn
    linarith
  have hden_lin_pos : 0 < 2 + ω₁ - ϑ * ω₁ - 2 * ω₂ := by
    have hid : 2 + ω₁ - ϑ * ω₁ - 2 * ω₂ = 2 * (1 - ω₁ * ϑ - ω₂) + ω₁ * (1 + ϑ) := by ring
    rw [hid]
    have h1 : 0 < 2 * (1 - ω₁ * ϑ - ω₂) := by linarith
    have h2 : 0 ≤ ω₁ * (1 + ϑ) := by positivity
    linarith
  have hβK_pos : 0 < β * K := mul_pos hβ hK
  have hden_pos : 0 < β * K * (2 + ω₁ - ϑ * ω₁ - 2 * ω₂) := mul_pos hβK_pos hden_lin_pos
  have hnum_pos : 0 < 2 * (1 - ω₁ * ϑ - ω₂) - 2 * Real.sqrt 2 * c * K * β ^ 2 * ω₁ * (1 + ϑ) := by
    have hid :
        2 * (1 - ω₁ * ϑ - ω₂) - 2 * Real.sqrt 2 * c * K * β ^ 2 * ω₁ * (1 + ϑ) =
          2 * (1 - (ω₁ * (α + α * ϑ + ϑ) + ω₂)) := by
      dsimp only [α]
      ring
    rw [hid]
    linarith
  have hρ_pos :
      0 < (2 * (1 - ω₁ * ϑ - ω₂) - 2 * Real.sqrt 2 * c * K * β ^ 2 * ω₁ * (1 + ϑ)) /
        (β * K * (2 + ω₁ - ϑ * ω₁ - 2 * ω₂)) :=
    div_pos hnum_pos hden_pos
  have hρ_le :
      (2 * (1 - ω₁ * ϑ - ω₂) - 2 * Real.sqrt 2 * c * K * β ^ 2 * ω₁ * (1 + ϑ)) /
          (β * K * (2 + ω₁ - ϑ * ω₁ - 2 * ω₂)) ≤
        1 / (β * K) := by
    rw [div_le_div_iff₀ hden_pos hβK_pos]
    have hdiff :
        1 * (β * K * (2 + ω₁ - ϑ * ω₁ - 2 * ω₂)) -
            (2 * (1 - ω₁ * ϑ - ω₂) - 2 * Real.sqrt 2 * c * K * β ^ 2 * ω₁ * (1 + ϑ)) * (β * K) =
          β * K * (ω₁ * (1 + ϑ) * (1 + 2 * α)) := by
      dsimp only [α]
      ring
    have hdiff_nn : 0 ≤ β * K * (ω₁ * (1 + ϑ) * (1 + 2 * α)) := by positivity
    linarith
  exact ⟨hden_lin_pos, hρ_pos, hρ_le⟩

private lemma lipschitz_majorantRho_eq {c β K κ ϑ ω₁ ω₂ : ℝ}
    (hc : 0 ≤ c) (hβ : 0 < β) (hK : 0 < K) (hκ : 0 < κ) (hϑ_nn : 0 ≤ ϑ) (hω₁_nn : 0 ≤ ω₁)
    (hcond : ω₁ * (Real.sqrt 2 * c * β ^ 2 * K + Real.sqrt 2 * c * β ^ 2 * K * ϑ + ϑ) +
      ω₂ < 1) :
    majorantRho c β ϑ ω₁ ω₂ (fun u : ℝ ↦ K * u ^ 2 / 2 - u) (fun u : ℝ ↦ K * u - 1) κ =
      min κ ((2 * (1 - ω₁ * ϑ - ω₂) - 2 * Real.sqrt 2 * c * K * β ^ 2 * ω₁ * (1 + ϑ)) /
        (β * K * (2 + ω₁ - ϑ * ω₁ - 2 * ω₂))) := by
  set N : ℝ := 2 * (1 - ω₁ * ϑ - ω₂) - 2 * Real.sqrt 2 * c * K * β ^ 2 * ω₁ * (1 + ϑ)
  set D : ℝ := β * K * (2 + ω₁ - ϑ * ω₁ - 2 * ω₂)
  set ρ : ℝ := N / D
  obtain ⟨hden_lin_pos, hρ_pos, hρ_le⟩ :=
    lipschitz_rho_bounds hc hβ hK hϑ_nn hω₁_nn hcond
  have hβK_pos : 0 < β * K := mul_pos hβ hK
  have hD_pos : 0 < D := mul_pos hβK_pos hden_lin_pos
  have hnu_eq : majorantNu β (fun u : ℝ ↦ K * u - 1) κ = min κ (1 / (β * K)) :=
    lipschitz_majorantNu_eq hβ hK hκ
  have hid (t : ℝ) (ht : t ≠ 0) (hden : 1 - β * K * t ≠ 0) :
      1 - ((1 + ϑ) * ω₁ * β * (t * (K * t - 1) - (K * t ^ 2 / 2 - t) +
          Real.sqrt 2 * c * β * (K * t - 1 + 1)) /
          (t * (1 - β * (K * t - 1 + 1))) + ω₁ * ϑ + ω₂) =
        (N - D * t) / (2 * (1 - β * K * t)) := by
    dsimp only [N, D]
    have hnum :
        (1 + ϑ) * ω₁ * β * (t * (K * t - 1) - (K * t ^ 2 / 2 - t) +
            Real.sqrt 2 * c * β * (K * t - 1 + 1)) =
          t * ((1 + ϑ) * ω₁ * β * (K * t / 2 + Real.sqrt 2 * c * β * K)) := by
      ring
    have hsub : 1 - β * (K * t - 1 + 1) = 1 - β * K * t := by ring
    rw [hnum, hsub, mul_div_mul_left _ _ ht, eq_div_iff (mul_ne_zero two_ne_zero hden),
      sub_mul, add_mul, add_mul]
    have hterm :
        (1 + ϑ) * ω₁ * β * (K * t / 2 + Real.sqrt 2 * c * β * K) / (1 - β * K * t) *
            (2 * (1 - β * K * t)) =
          (1 + ϑ) * ω₁ * β * (K * t / 2 + Real.sqrt 2 * c * β * K) * 2 := by
      rw [mul_comm 2 (1 - β * K * t), ← mul_assoc, div_mul_cancel₀ _ hden]
    rw [hterm]
    ring
  have hset :
      {t ∈ Set.Ioo 0 (majorantNu β (fun u : ℝ ↦ K * u - 1) κ) |
        (1 + ϑ) * ω₁ * β * (t * (K * t - 1) - (K * t ^ 2 / 2 - t) +
          Real.sqrt 2 * c * β * (K * t - 1 + 1)) /
          (t * (1 - β * (K * t - 1 + 1))) + ω₁ * ϑ + ω₂ < 1} =
        Set.Ioo 0 (min κ ρ) := by
    ext t
    simp only [mem_ofPred_eq, Set.mem_Ioo, hnu_eq, lt_min_iff]
    constructor
    · rintro ⟨⟨ht0, htκ, htb⟩, hlt⟩
      have hden_pos : 0 < 1 - β * K * t := by
        have h1 : β * K * t < 1 := by
          simpa only [mul_assoc] using (lt_div_iff₀' hβK_pos).1 htb
        linarith
      have hpos :
          0 < (N - D * t) / (2 * (1 - β * K * t)) := by
        rw [← hid t ht0.ne' hden_pos.ne']
        linarith
      have hnum_pos : 0 < N - D * t :=
        (div_pos_iff_of_pos_right (by linarith : 0 < 2 * (1 - β * K * t))).1 hpos
      have htρ : t < ρ := (lt_div_iff₀' hD_pos).2 (by linarith)
      exact ⟨ht0, htκ, htρ⟩
    · rintro ⟨ht0, htκ, htρ⟩
      have htb : t < 1 / (β * K) := htρ.trans_le hρ_le
      have hden_pos : 0 < 1 - β * K * t := by
        have h1 : β * K * t < 1 := by
          simpa only [mul_assoc] using (lt_div_iff₀' hβK_pos).1 htb
        linarith
      have hnum_pos : 0 < N - D * t := by
        have hDt : D * t < N := (lt_div_iff₀' hD_pos).1 htρ
        linarith
      have hpos :
          0 < (N - D * t) / (2 * (1 - β * K * t)) :=
        div_pos hnum_pos (by linarith)
      rw [← hid t ht0.ne' hden_pos.ne'] at hpos
      exact ⟨⟨ht0, htκ, htb⟩, by linarith⟩
  rw [majorantRho_def, hset]
  exact sSup_Ioo_zero (lt_min hκ hρ_pos)

end LipschitzMajorant

/-! ### Lipschitz convergence theorems (Theorem 16, Corollary 17) -/

section Convergence

/-- Local well-definedness and linear–quadratic convergence of inexact Gauss–Newton like methods
when `fderiv 𝕜 F` is `K`-Lipschitz on `Metric.ball xStar (domainKappa Ω xStar R)`. -/
theorem lipschitzInexactGaussNewton_converges {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [CompleteSpace Y]
    {Ω : Set X} {F : X → Y} {xStar : X} {R K ϑ ω₁ ω₂ : ℝ}
    (hΩ : IsOpen Ω)
    (hF : ContDiffOn 𝕜 1 F Ω)
    (hxStar : xStar ∈ Ω)
    (hR : 0 < R)
    (hClosed : IsClosed ((fderiv 𝕜 F xStar).range : Set Y))
    (hstat : (fderiv 𝕜 F xStar).adjoint (F xStar) = 0)
    (hinj : Function.Injective (fderiv 𝕜 F xStar))
    (hK : 0 < K)
    (hLip : ∀ x ∈ Metric.ball xStar (domainKappa Ω xStar R),
      ∀ y ∈ Metric.ball xStar (domainKappa Ω xStar R),
      ‖fderiv 𝕜 F x - fderiv 𝕜 F y‖ ≤ K * ‖x - y‖)
    (hϑ_nn : 0 ≤ ϑ)
    (hω₁_nn : 0 ≤ ω₁)
    (hcond :
      let β := ‖moorePenrose (fderiv 𝕜 F xStar) hClosed‖
      let α := Real.sqrt 2 * ‖F xStar‖ * β ^ 2 * K
      ω₁ * (α + α * ϑ + ϑ) + ω₂ < 1) :
    let c := ‖F xStar‖
    let β := ‖moorePenrose (fderiv 𝕜 F xStar) hClosed‖
    let κ := domainKappa Ω xStar R
    let ρ :=
      (2 * (1 - ω₁ * ϑ - ω₂) - 2 * Real.sqrt 2 * c * K * β ^ 2 * ω₁ * (1 + ϑ)) /
        (β * K * (2 + ω₁ - ϑ * ω₁ - 2 * ω₂))
    let r := min κ ρ
    (0 < β → 0 < r) ∧ ∀ x₀ ∈ Metric.ball xStar r, x₀ ≠ xStar →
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
          ((1 + ϑ) * β * ω₁ * K / (2 * (1 - β * K * ‖x₀ - xStar‖))) *
              ‖inexactGaussNewtonIter 𝕜 F B rem x₀ k - xStar‖ ^ 2 +
            ((1 + ϑ) * ω₁ * Real.sqrt 2 * c * β ^ 2 * K / (1 - β * K * ‖x₀ - xStar‖) +
                ω₁ * ϑ + ω₂) *
              ‖inexactGaussNewtonIter 𝕜 F B rem x₀ k - xStar‖ := by
  dsimp only
  set c : ℝ := ‖F xStar‖
  set β : ℝ := ‖moorePenrose (fderiv 𝕜 F xStar) hClosed‖
  set κ : ℝ := domainKappa Ω xStar R
  set ρ : ℝ :=
    (2 * (1 - ω₁ * ϑ - ω₂) - 2 * Real.sqrt 2 * c * K * β ^ 2 * ω₁ * (1 + ϑ)) /
      (β * K * (2 + ω₁ - ϑ * ω₁ - 2 * ω₂))
  set r : ℝ := min κ ρ
  by_cases hβ_pos : 0 < β
  · have hκ_pos : 0 < κ := domainKappa_pos hΩ hxStar hR
    have hcond_raw : ω₁ * (Real.sqrt 2 * c * β ^ 2 * K +
        Real.sqrt 2 * c * β ^ 2 * K * ϑ + ϑ) + ω₂ < 1 := hcond
    obtain ⟨_, hρ_pos, hρ_le⟩ :=
      lipschitz_rho_bounds (norm_nonneg _) hβ_pos hK hϑ_nn hω₁_nn hcond_raw
    have hr_pos : 0 < r := lt_min hκ_pos hρ_pos
    let f : ℝ → ℝ := fun t ↦ K * t ^ 2 / 2 - t
    let f' : ℝ → ℝ := fun t ↦ K * t - 1
    have hf0 : f 0 = 0 := by dsimp only [f]; ring
    have hf'0 : f' 0 = -1 := by dsimp only [f']; ring
    have hderiv : ∀ t ∈ Set.Ico 0 κ, HasDerivWithinAt f (f' t) (Set.Ico 0 κ) t :=
      lipschitzMajorant_deriv
    have hf'_cont : ContinuousOn f' (Set.Ico 0 κ) := by dsimp only [f']; fun_prop
    have hf'_conv : ConvexOn ℝ (Set.Ico 0 κ) f' := lipschitzMajorant_convexOn
    have hf'_mono : StrictMonoOn f' (Set.Ico 0 κ) := fun _ _ _ _ h ↦
      sub_lt_sub_right (mul_lt_mul_of_pos_left h hK) 1
    have hmaj : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Metric.ball xStar (domainKappa Ω xStar κ),
        ‖fderiv 𝕜 F y - fderiv 𝕜 F (xStar + (τ : 𝕜) • (y - xStar))‖ ≤
          f' ‖y - xStar‖ - f' (τ * ‖y - xStar‖) :=
      lipschitzMajorant_cond hΩ hxStar hR hLip
    have hα_eq : majorantAlpha c β f' κ = Real.sqrt 2 * c * β ^ 2 * K := by
      rw [majorantAlpha_def, lipschitzMajorant_rightDerivZero hκ_pos]
    have hcond' : ω₁ * (majorantAlpha c β f' κ + majorantAlpha c β f' κ * ϑ + ϑ) + ω₂ < 1 := by
      rw [hα_eq]
      exact hcond_raw
    have hκ_idem : domainKappa Ω xStar κ = κ := domainKappa_kappa_eq hΩ hxStar hR
    have hρ_eq : majorantRho c β ϑ ω₁ ω₂ f f' κ = min κ ρ :=
      lipschitz_majorantRho_eq (norm_nonneg _) hβ_pos hK hκ_pos hϑ_nn hω₁_nn hcond_raw
    have hr_eq : min (domainKappa Ω xStar κ) (majorantRho c β ϑ ω₁ ω₂ f f' κ) = r := by
      rw [hκ_idem, hρ_eq, ← min_assoc, min_self]
    obtain ⟨_, hmain⟩ :=
      inexactGaussNewton_converges hΩ hF hxStar hκ_pos hClosed hstat hinj hf0 hf'0 hderiv hf'_cont
        hf'_conv hf'_mono hmaj hϑ_nn hω₁_nn hcond'
    refine ⟨fun _ ↦ hr_pos, fun x₀ hx₀_ball hx₀_ne B P θ rem hB_inv hB1 hB2 hP_inv hrem hθ ↦ ?_⟩
    obtain ⟨hnormal, huniq, hball, htend, hq2⟩ :=
      hmain x₀ (hr_eq.symm ▸ hx₀_ball) hx₀_ne B P θ rem hB_inv hB1 hB2 hP_inv hrem hθ
    rw [hr_eq] at hnormal hball
    set t₀ : ℝ := ‖x₀ - xStar‖
    have ht₀_pos : 0 < t₀ := norm_pos_iff.2 (sub_ne_zero.2 hx₀_ne)
    have ht₀_lt_r : t₀ < r := by simpa only [Metric.mem_ball, dist_eq_norm, t₀] using hx₀_ball
    have ht₀_lt_inv : t₀ < 1 / (β * K) :=
      (ht₀_lt_r.trans_le (min_le_right _ _)).trans_le hρ_le
    have hden_ne : 1 - β * K * t₀ ≠ 0 := by
      have h1 : β * K * t₀ < 1 := by
        simpa only [mul_assoc] using (lt_div_iff₀' (mul_pos hβ_pos hK)).1 ht₀_lt_inv
      linarith
    have hq2' :
        ∀ k, ‖inexactGaussNewtonIter 𝕜 F B rem x₀ (k + 1) - xStar‖ ≤
          ((1 + ϑ) * β * ω₁ * K / (2 * (1 - β * K * t₀))) *
              ‖inexactGaussNewtonIter 𝕜 F B rem x₀ k - xStar‖ ^ 2 +
            ((1 + ϑ) * ω₁ * Real.sqrt 2 * c * β ^ 2 * K / (1 - β * K * t₀) +
                ω₁ * ϑ + ω₂) *
              ‖inexactGaussNewtonIter 𝕜 F B rem x₀ k - xStar‖ := by
      intro k
      have hk := hq2 k
      have hquad_eq :
          (1 + ϑ) * ω₁ * β * ((t₀ * f' t₀ - f t₀) / (t₀ ^ 2 * (1 - β * (f' t₀ + 1)))) =
            (1 + ϑ) * β * ω₁ * K / (2 * (1 - β * K * t₀)) := by
        dsimp only [f, f']
        have hsub : 1 - β * (K * t₀ - 1 + 1) = 1 - β * K * t₀ := by ring
        rw [hsub]
        field_simp [ht₀_pos.ne', hden_ne]
        ring
      have hlin_eq :
          (1 + ϑ) * ω₁ * Real.sqrt 2 * c * β ^ 2 * (f' t₀ + 1) /
              (t₀ * (1 - β * (f' t₀ + 1))) + ω₁ * ϑ + ω₂ =
            (1 + ϑ) * ω₁ * Real.sqrt 2 * c * β ^ 2 * K / (1 - β * K * t₀) + ω₁ * ϑ + ω₂ := by
        dsimp only [f']
        have hsub : 1 - β * (K * t₀ - 1 + 1) = 1 - β * K * t₀ := by ring
        rw [hsub]
        field_simp [ht₀_pos.ne', hden_ne]
        ring
      rw [hquad_eq, hlin_eq] at hk
      exact hk
    exact ⟨hnormal, huniq, hball, htend, hq2'⟩
  · have hβ0 : β = 0 := le_antisymm (le_of_not_gt hβ_pos) (norm_nonneg _)
    have hρ0 : ρ = 0 := by simp [ρ, hβ0]
    have hr0 : r = 0 := by
      dsimp only [r]
      rw [hρ0]
      exact min_eq_right (domainKappa_nonneg Ω xStar R)
    refine ⟨fun h ↦ False.elim (hβ_pos h), fun x₀ hx₀_ball ↦ ?_⟩
    exfalso
    rw [hr0, Metric.ball_zero] at hx₀_ball
    exact hx₀_ball

/-- Nontrivial-domain corollary of `lipschitzInexactGaussNewton_converges`, yielding `0 < r`
directly from `norm_moorePenrose_pos`. -/
theorem lipschitzInexactGaussNewton_converges_nontrivial {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X] [Nontrivial X]
    [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [CompleteSpace Y]
    {Ω : Set X} {F : X → Y} {xStar : X} {R K ϑ ω₁ ω₂ : ℝ}
    (hΩ : IsOpen Ω)
    (hF : ContDiffOn 𝕜 1 F Ω)
    (hxStar : xStar ∈ Ω)
    (hR : 0 < R)
    (hClosed : IsClosed ((fderiv 𝕜 F xStar).range : Set Y))
    (hstat : (fderiv 𝕜 F xStar).adjoint (F xStar) = 0)
    (hinj : Function.Injective (fderiv 𝕜 F xStar))
    (hK : 0 < K)
    (hLip : ∀ x ∈ Metric.ball xStar (domainKappa Ω xStar R),
      ∀ y ∈ Metric.ball xStar (domainKappa Ω xStar R),
      ‖fderiv 𝕜 F x - fderiv 𝕜 F y‖ ≤ K * ‖x - y‖)
    (hϑ_nn : 0 ≤ ϑ)
    (hω₁_nn : 0 ≤ ω₁)
    (hcond :
      let β := ‖moorePenrose (fderiv 𝕜 F xStar) hClosed‖
      let α := Real.sqrt 2 * ‖F xStar‖ * β ^ 2 * K
      ω₁ * (α + α * ϑ + ϑ) + ω₂ < 1) :
    let c := ‖F xStar‖
    let β := ‖moorePenrose (fderiv 𝕜 F xStar) hClosed‖
    let κ := domainKappa Ω xStar R
    let ρ :=
      (2 * (1 - ω₁ * ϑ - ω₂) - 2 * Real.sqrt 2 * c * K * β ^ 2 * ω₁ * (1 + ϑ)) /
        (β * K * (2 + ω₁ - ϑ * ω₁ - 2 * ω₂))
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
          ((1 + ϑ) * β * ω₁ * K / (2 * (1 - β * K * ‖x₀ - xStar‖))) *
              ‖inexactGaussNewtonIter 𝕜 F B rem x₀ k - xStar‖ ^ 2 +
            ((1 + ϑ) * ω₁ * Real.sqrt 2 * c * β ^ 2 * K / (1 - β * K * ‖x₀ - xStar‖) +
                ω₁ * ϑ + ω₂) *
              ‖inexactGaussNewtonIter 𝕜 F B rem x₀ k - xStar‖ := by
  obtain ⟨hr_imp, hmain⟩ :=
    lipschitzInexactGaussNewton_converges hΩ hF hxStar hR hClosed hstat hinj hK hLip hϑ_nn hω₁_nn
      hcond
  have hβ_pos : 0 < ‖moorePenrose (fderiv 𝕜 F xStar) hClosed‖ :=
    norm_moorePenrose_pos (fderiv 𝕜 F xStar) hClosed hinj
  exact ⟨hr_imp hβ_pos, hmain⟩

/-- Specialization of `lipschitzInexactGaussNewton_converges` to exact-residual Gauss–Newton like
methods (`ϑ = 0`). -/
theorem lipschitzGaussNewtonLike_converges {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [CompleteSpace Y]
    {Ω : Set X} {F : X → Y} {xStar : X} {R K ω₁ ω₂ : ℝ}
    (hΩ : IsOpen Ω)
    (hF : ContDiffOn 𝕜 1 F Ω)
    (hxStar : xStar ∈ Ω)
    (hR : 0 < R)
    (hClosed : IsClosed ((fderiv 𝕜 F xStar).range : Set Y))
    (hstat : (fderiv 𝕜 F xStar).adjoint (F xStar) = 0)
    (hinj : Function.Injective (fderiv 𝕜 F xStar))
    (hK : 0 < K)
    (hLip : ∀ x ∈ Metric.ball xStar (domainKappa Ω xStar R),
      ∀ y ∈ Metric.ball xStar (domainKappa Ω xStar R),
      ‖fderiv 𝕜 F x - fderiv 𝕜 F y‖ ≤ K * ‖x - y‖)
    (hω₁_nn : 0 ≤ ω₁)
    (hcond :
      let β := ‖moorePenrose (fderiv 𝕜 F xStar) hClosed‖
      let α := Real.sqrt 2 * ‖F xStar‖ * β ^ 2 * K
      ω₁ * α + ω₂ < 1) :
    let c := ‖F xStar‖
    let β := ‖moorePenrose (fderiv 𝕜 F xStar) hClosed‖
    let κ := domainKappa Ω xStar R
    let ρ :=
      (2 * (1 - ω₂) - 2 * Real.sqrt 2 * c * K * β ^ 2 * ω₁) / (β * K * (2 + ω₁ - 2 * ω₂))
    let r := min κ ρ
    (0 < β → 0 < r) ∧ ∀ x₀ ∈ Metric.ball xStar r, x₀ ≠ xStar →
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
          (β * ω₁ * K / (2 * (1 - β * K * ‖x₀ - xStar‖))) *
              ‖gaussNewtonLikeIter 𝕜 F B x₀ k - xStar‖ ^ 2 +
            (ω₁ * Real.sqrt 2 * c * β ^ 2 * K / (1 - β * K * ‖x₀ - xStar‖) + ω₂) *
              ‖gaussNewtonLikeIter 𝕜 F B x₀ k - xStar‖ := by
  dsimp only
  have hcond' :
      let β := ‖moorePenrose (fderiv 𝕜 F xStar) hClosed‖
      let α := Real.sqrt 2 * ‖F xStar‖ * β ^ 2 * K
      ω₁ * (α + α * 0 + 0) + ω₂ < 1 := by
    simpa only [mul_zero, add_zero] using hcond
  obtain ⟨hr_imp, hmain⟩ :=
    lipschitzInexactGaussNewton_converges hΩ hF hxStar hR hClosed hstat hinj hK hLip le_rfl hω₁_nn
      hcond'
  have hρ_eq :
      (2 * (1 - ω₁ * 0 - ω₂) -
          2 * Real.sqrt 2 * ‖F xStar‖ * K * ‖moorePenrose (fderiv 𝕜 F xStar) hClosed‖ ^ 2 *
            ω₁ * (1 + 0)) /
          (‖moorePenrose (fderiv 𝕜 F xStar) hClosed‖ * K * (2 + ω₁ - 0 * ω₁ - 2 * ω₂)) =
        (2 * (1 - ω₂) -
            2 * Real.sqrt 2 * ‖F xStar‖ * K * ‖moorePenrose (fderiv 𝕜 F xStar) hClosed‖ ^ 2 * ω₁) /
          (‖moorePenrose (fderiv 𝕜 F xStar) hClosed‖ * K * (2 + ω₁ - 2 * ω₂)) := by
    simp only [mul_zero, zero_mul, sub_zero, add_zero, mul_one]
  rw [hρ_eq] at hr_imp hmain
  refine ⟨hr_imp, fun x₀ hx₀_ball hx₀_ne B hB_inv hB1 hB2 ↦ ?_⟩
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
      (fun _ ↦ ContinuousLinearMap.isInvertible_equiv (f := ContinuousLinearEquiv.refl 𝕜 X))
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

/-- Nontrivial-domain corollary of `lipschitzGaussNewtonLike_converges`, yielding `0 < r` directly
from `norm_moorePenrose_pos`. -/
theorem lipschitzGaussNewtonLike_converges_nontrivial {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X] [Nontrivial X]
    [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [CompleteSpace Y]
    {Ω : Set X} {F : X → Y} {xStar : X} {R K ω₁ ω₂ : ℝ}
    (hΩ : IsOpen Ω)
    (hF : ContDiffOn 𝕜 1 F Ω)
    (hxStar : xStar ∈ Ω)
    (hR : 0 < R)
    (hClosed : IsClosed ((fderiv 𝕜 F xStar).range : Set Y))
    (hstat : (fderiv 𝕜 F xStar).adjoint (F xStar) = 0)
    (hinj : Function.Injective (fderiv 𝕜 F xStar))
    (hK : 0 < K)
    (hLip : ∀ x ∈ Metric.ball xStar (domainKappa Ω xStar R),
      ∀ y ∈ Metric.ball xStar (domainKappa Ω xStar R),
      ‖fderiv 𝕜 F x - fderiv 𝕜 F y‖ ≤ K * ‖x - y‖)
    (hω₁_nn : 0 ≤ ω₁)
    (hcond :
      let β := ‖moorePenrose (fderiv 𝕜 F xStar) hClosed‖
      let α := Real.sqrt 2 * ‖F xStar‖ * β ^ 2 * K
      ω₁ * α + ω₂ < 1) :
    let c := ‖F xStar‖
    let β := ‖moorePenrose (fderiv 𝕜 F xStar) hClosed‖
    let κ := domainKappa Ω xStar R
    let ρ :=
      (2 * (1 - ω₂) - 2 * Real.sqrt 2 * c * K * β ^ 2 * ω₁) / (β * K * (2 + ω₁ - 2 * ω₂))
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
          (β * ω₁ * K / (2 * (1 - β * K * ‖x₀ - xStar‖))) *
              ‖gaussNewtonLikeIter 𝕜 F B x₀ k - xStar‖ ^ 2 +
            (ω₁ * Real.sqrt 2 * c * β ^ 2 * K / (1 - β * K * ‖x₀ - xStar‖) + ω₂) *
              ‖gaussNewtonLikeIter 𝕜 F B x₀ k - xStar‖ := by
  obtain ⟨hr_imp, hmain⟩ :=
    lipschitzGaussNewtonLike_converges hΩ hF hxStar hR hClosed hstat hinj hK hLip hω₁_nn hcond
  have hβ_pos : 0 < ‖moorePenrose (fderiv 𝕜 F xStar) hClosed‖ :=
    norm_moorePenrose_pos (fderiv 𝕜 F xStar) hClosed hinj
  exact ⟨hr_imp hβ_pos, hmain⟩

end Convergence

/-! ### Overdetermined real witness (Theorem 16) -/

section Witness

private noncomputable def lipWitnessF
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![x 0 + x 0 ^ 2 / 2, 2 * x 1, (1 / 4 : ℝ)]

private noncomputable def lipWitnessDF (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 ![(1 + x 0) * v 0, 2 * v 1, 0]
      map_add' := fun u v ↦ by
        ext i
        fin_cases i <;> simp [mul_add]
      map_smul' := fun c v ↦ by
        ext i
        fin_cases i <;> simp <;> ring }

private lemma lipWitnessDF_apply (x v : EuclideanSpace ℝ (Fin 2)) :
    lipWitnessDF x v = WithLp.toLp 2 ![(1 + x 0) * v 0, 2 * v 1, 0] :=
  rfl

private lemma norm_sq_finTwo (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

private lemma norm_sq_finThree (v : EuclideanSpace ℝ (Fin 3)) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]

private lemma norm_toLp_finThree_zero_zero (a c : ℝ) :
    ‖(WithLp.toLp 2 ![a, 0, c] : EuclideanSpace ℝ (Fin 3))‖ = Real.sqrt (a ^ 2 + c ^ 2) := by
  have hsq : ‖(WithLp.toLp 2 ![a, 0, c] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = a ^ 2 + c ^ 2 := by
    rw [norm_sq_finThree]
    change a ^ 2 + (0 : ℝ) ^ 2 + c ^ 2 = a ^ 2 + c ^ 2
    ring
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

private lemma norm_toLp_finTwo_zero (a : ℝ) :
    ‖(WithLp.toLp 2 ![a, 0] : EuclideanSpace ℝ (Fin 2))‖ = |a| := by
  have hsq : ‖(WithLp.toLp 2 ![a, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = a ^ 2 := by
    rw [norm_sq_finTwo]
    change a ^ 2 + (0 : ℝ) ^ 2 = a ^ 2
    ring
  rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq_eq_abs]

private lemma hasFDerivAt_lipWitnessF (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt lipWitnessF (lipWitnessDF x) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 2)) (by positivity : 0 < 2 * c)]
    with h hh
  have hh_lt : ‖h‖ < 2 * c := by simpa only [Metric.mem_ball, dist_zero_right] using hh
  have hh0_le : |h 0| ≤ ‖h‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le h 0
  have hh0_sq : h 0 ^ 2 ≤ ‖h‖ ^ 2 := by
    simpa only [sq_abs] using sq_le_sq' (by linarith [abs_nonneg (h 0)]) hh0_le
  have hrem :
      lipWitnessF (x + h) - lipWitnessF x - lipWitnessDF x h =
        WithLp.toLp 2 ![h 0 ^ 2 / 2, 0, 0] := by
    ext i
    fin_cases i
    · simp [lipWitnessF, lipWitnessDF_apply]
      ring
    · simp [lipWitnessF, lipWitnessDF_apply]
      ring
    · simp [lipWitnessF, lipWitnessDF_apply]
  have hrem_norm :
      ‖lipWitnessF (x + h) - lipWitnessF x - lipWitnessDF x h‖ = h 0 ^ 2 / 2 := by
    rw [hrem, norm_toLp_finThree_zero_zero, zero_pow two_ne_zero, add_zero,
      Real.sqrt_sq (by positivity)]
  rw [hrem_norm]
  calc
    h 0 ^ 2 / 2 ≤ ‖h‖ ^ 2 / 2 := by linarith
    _ = (‖h‖ / 2) * ‖h‖ := by ring
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg h)

private lemma norm_sub_lipWitnessDF_le (x y : EuclideanSpace ℝ (Fin 2)) :
    ‖lipWitnessDF x - lipWitnessDF y‖ ≤ ‖x - y‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
  have hxy : |x 0 - y 0| ≤ ‖x - y‖ := by
    simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 0
  have hv0 : |v 0| ≤ ‖v‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v 0
  have hsq : ‖(lipWitnessDF x - lipWitnessDF y) v‖ ^ 2 ≤ (‖x - y‖ * ‖v‖) ^ 2 := by
    have h0 : ((lipWitnessDF x - lipWitnessDF y) v) 0 = (x 0 - y 0) * v 0 := by
      rw [sub_apply, PiLp.sub_apply, lipWitnessDF_apply, lipWitnessDF_apply]
      change (1 + x 0) * v 0 - (1 + y 0) * v 0 = (x 0 - y 0) * v 0
      ring
    have h1 : ((lipWitnessDF x - lipWitnessDF y) v) 1 = 0 := by
      rw [sub_apply, PiLp.sub_apply, lipWitnessDF_apply, lipWitnessDF_apply]
      change 2 * v 1 - 2 * v 1 = 0
      ring
    have h2 : ((lipWitnessDF x - lipWitnessDF y) v) 2 = 0 := by
      rw [sub_apply, PiLp.sub_apply, lipWitnessDF_apply, lipWitnessDF_apply]
      change (0 : ℝ) - 0 = 0
      ring
    rw [norm_sq_finThree, h0, h1, h2]
    have hmul : |x 0 - y 0| * |v 0| ≤ ‖x - y‖ * ‖v‖ :=
      mul_le_mul hxy hv0 (abs_nonneg _) (norm_nonneg _)
    have hsq' : (|x 0 - y 0| * |v 0|) ^ 2 ≤ (‖x - y‖ * ‖v‖) ^ 2 :=
      sq_le_sq' (by linarith [mul_nonneg (abs_nonneg (x 0 - y 0)) (abs_nonneg (v 0))]) hmul
    nlinarith [sq_abs (x 0 - y 0), sq_abs (v 0)]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq

private noncomputable def lipWitnessNormalOp (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 ![(1 + x 0) ^ 2 * v 0, 4 * v 1]
      map_add' := fun u v ↦ by
        ext i
        fin_cases i <;> simp [mul_add]
      map_smul' := fun c v ↦ by
        ext i
        fin_cases i <;> simp <;> ring }

private noncomputable def lipWitnessNormalOpInv (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 ![((1 + x 0) ^ 2)⁻¹ * v 0, (1 / 4 : ℝ) * v 1]
      map_add' := fun u v ↦ by
        ext i
        fin_cases i <;> simp [mul_add]
      map_smul' := fun c v ↦ by
        ext i
        fin_cases i <;> simp <;> ring }

private noncomputable def lipWitnessPrecond :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 ![v 0, (1 / 4 : ℝ) * v 1]
      map_add' := fun u v ↦ by
        ext i
        fin_cases i <;> simp [mul_add]
      map_smul' := fun c v ↦ by
        ext i
        fin_cases i <;> simp
        ring }

private noncomputable def lipWitnessPrecondInv :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 ![v 0, 4 * v 1]
      map_add' := fun u v ↦ by
        ext i
        fin_cases i <;> simp [mul_add]
      map_smul' := fun c v ↦ by
        ext i
        fin_cases i <;> simp
        ring }

private noncomputable def lipWitnessPM (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 ![(1 + x 0) ^ 2 * v 0, v 1]
      map_add' := fun u v ↦ by
        ext i
        fin_cases i <;> simp [mul_add]
      map_smul' := fun c v ↦ by
        ext i
        fin_cases i <;> simp
        ring }

private noncomputable def lipWitnessPMInv (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 ![((1 + x 0) ^ 2)⁻¹ * v 0, v 1]
      map_add' := fun u v ↦ by
        ext i
        fin_cases i <;> simp [mul_add]
      map_smul' := fun c v ↦ by
        ext i
        fin_cases i <;> simp
        ring }

private lemma adjoint_comp_lipWitnessDF_eq (x : EuclideanSpace ℝ (Fin 2)) :
    (fderiv ℝ lipWitnessF x).adjoint ∘L fderiv ℝ lipWitnessF x = lipWitnessNormalOp x := by
  have hfderiv : fderiv ℝ lipWitnessF x = lipWitnessDF x := (hasFDerivAt_lipWitnessF x).fderiv
  rw [hfderiv]
  ext u : 1
  apply ext_inner_right ℝ
  intro v
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
    Fin.sum_univ_two]
  have hu0 : lipWitnessDF x u 0 = (1 + x 0) * u 0 := rfl
  have hu1 : lipWitnessDF x u 1 = 2 * u 1 := rfl
  have hu2 : lipWitnessDF x u 2 = 0 := rfl
  have hv0 : lipWitnessDF x v 0 = (1 + x 0) * v 0 := rfl
  have hv1 : lipWitnessDF x v 1 = 2 * v 1 := rfl
  have hv2 : lipWitnessDF x v 2 = 0 := rfl
  have hm0 : lipWitnessNormalOp x u 0 = (1 + x 0) ^ 2 * u 0 := rfl
  have hm1 : lipWitnessNormalOp x u 1 = 4 * u 1 := rfl
  change lipWitnessDF x v 0 * lipWitnessDF x u 0 + lipWitnessDF x v 1 * lipWitnessDF x u 1 +
      lipWitnessDF x v 2 * lipWitnessDF x u 2 =
    v 0 * lipWitnessNormalOp x u 0 + v 1 * lipWitnessNormalOp x u 1
  rw [hu0, hu1, hu2, hv0, hv1, hv2, hm0, hm1]
  ring

private lemma lipWitnessPrecond_isInvertible : lipWitnessPrecond.IsInvertible := by
  refine ContinuousLinearMap.IsInvertible.of_inverse (g := lipWitnessPrecondInv) ?_ ?_
  · ext v i
    fin_cases i
    · rfl
    · change (1 / 4 : ℝ) * (4 * v 1) = v 1
      ring
  · ext v i
    fin_cases i
    · rfl
    · change 4 * ((1 / 4 : ℝ) * v 1) = v 1
      ring

private lemma lipWitnessPrecond_comp_lipWitnessNormalOp (x : EuclideanSpace ℝ (Fin 2)) :
    lipWitnessPrecond ∘L lipWitnessNormalOp x = lipWitnessPM x := by
  ext v i
  fin_cases i
  · rfl
  · change (1 / 4 : ℝ) * (4 * v 1) = v 1
    ring

private lemma lipWitnessPM_isInvertible_and_cond_le {x : EuclideanSpace ℝ (Fin 2)}
    (hx : ‖x‖ ≤ 1 / 100) :
    (lipWitnessPrecond ∘L lipWitnessNormalOp x).IsInvertible ∧
      opCond (lipWitnessPrecond ∘L lipWitnessNormalOp x) ≤ 4 := by
  have hx0_abs : |x 0| ≤ 1 / 100 := by
    have hle := PiLp.norm_apply_le x 0
    rw [Real.norm_eq_abs] at hle
    exact hle.trans hx
  have hx0_bounds : -(1 / 100 : ℝ) ≤ x 0 ∧ x 0 ≤ 1 / 100 := abs_le.1 hx0_abs
  have h1x_lo : 99 / 100 ≤ 1 + x 0 := by linarith
  have h1x_hi : 1 + x 0 ≤ 101 / 100 := by linarith
  have hsq_lo : 1 / 2 ≤ (1 + x 0) ^ 2 := by nlinarith
  have hsq_hi : (1 + x 0) ^ 2 ≤ 2 := by nlinarith
  have hsq_ne : (1 + x 0) ^ 2 ≠ 0 := by linarith
  have hinv_lo : ((1 + x 0) ^ 2)⁻¹ ≤ 2 := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    linarith
  have hinv_nn : 0 ≤ ((1 + x 0) ^ 2)⁻¹ := inv_nonneg.2 (sq_nonneg _)
  have hPM_left : lipWitnessPM x ∘L lipWitnessPMInv x = 1 := by
    ext v i
    fin_cases i
    · change (1 + x 0) ^ 2 * (((1 + x 0) ^ 2)⁻¹ * v 0) = v 0
      rw [← mul_assoc, mul_inv_cancel₀ hsq_ne, one_mul]
    · rfl
  have hPM_right : lipWitnessPMInv x ∘L lipWitnessPM x = 1 := by
    ext v i
    fin_cases i
    · change ((1 + x 0) ^ 2)⁻¹ * ((1 + x 0) ^ 2 * v 0) = v 0
      rw [← mul_assoc, inv_mul_cancel₀ hsq_ne, one_mul]
    · rfl
  have hPM_inv : (lipWitnessPM x).IsInvertible :=
    ContinuousLinearMap.IsInvertible.of_inverse hPM_left hPM_right
  have hPM_inverse_eq : (lipWitnessPM x).inverse = lipWitnessPMInv x :=
    ContinuousLinearMap.inverse_eq hPM_left hPM_right
  have hnorm_PM : ‖lipWitnessPM x‖ ≤ 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
    have hsq : ‖lipWitnessPM x v‖ ^ 2 ≤ (2 * ‖v‖) ^ 2 := by
      rw [mul_pow, norm_sq_finTwo, norm_sq_finTwo]
      have h0 : lipWitnessPM x v 0 = (1 + x 0) ^ 2 * v 0 := rfl
      have h1 : lipWitnessPM x v 1 = v 1 := rfl
      rw [h0, h1, mul_pow]
      have hsq_sq : ((1 + x 0) ^ 2) ^ 2 ≤ 4 := by nlinarith
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg v))).mp hsq
  have hnorm_PMInv : ‖lipWitnessPMInv x‖ ≤ 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
    have hsq : ‖lipWitnessPMInv x v‖ ^ 2 ≤ (2 * ‖v‖) ^ 2 := by
      rw [mul_pow, norm_sq_finTwo, norm_sq_finTwo]
      have h0 : lipWitnessPMInv x v 0 = ((1 + x 0) ^ 2)⁻¹ * v 0 := rfl
      have h1 : lipWitnessPMInv x v 1 = v 1 := rfl
      rw [h0, h1, mul_pow]
      have hinv_sq : (((1 + x 0) ^ 2)⁻¹) ^ 2 ≤ 4 := by nlinarith
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg v))).mp hsq
  rw [lipWitnessPrecond_comp_lipWitnessNormalOp x]
  refine ⟨hPM_inv, ?_⟩
  rw [opCond_def, hPM_inverse_eq]
  calc
    ‖lipWitnessPM x‖ * ‖lipWitnessPMInv x‖ ≤ 2 * 2 :=
      mul_le_mul hnorm_PM hnorm_PMInv (norm_nonneg _) (by norm_num)
    _ = 4 := by norm_num

private lemma scaled_lipWitnessNormalOp_props {x : EuclideanSpace ℝ (Fin 2)}
    (hx : ‖x‖ ≤ 1 / 100) :
    let M := lipWitnessNormalOp x
    let B := (9 / 10 : ℝ) • M
    B.IsInvertible ∧ ‖B.inverse ∘L M‖ ≤ 10 / 9 ∧ ‖B.inverse ∘L M - 1‖ ≤ 1 / 9 := by
  have hx0_abs : |x 0| ≤ 1 / 100 := by
    have hle := PiLp.norm_apply_le x 0
    rw [Real.norm_eq_abs] at hle
    exact hle.trans hx
  have hx0_bounds : -(1 / 100 : ℝ) ≤ x 0 ∧ x 0 ≤ 1 / 100 := abs_le.1 hx0_abs
  have h1x_lo : 99 / 100 ≤ 1 + x 0 := by linarith
  have hsq_ne : (1 + x 0) ^ 2 ≠ 0 := by nlinarith
  let M := lipWitnessNormalOp x
  let B := (9 / 10 : ℝ) • M
  let BInv := (10 / 9 : ℝ) • lipWitnessNormalOpInv x
  have hB_left : B ∘L BInv = 1 := by
    ext v i
    fin_cases i
    · change (9 / 10 : ℝ) * ((1 + x 0) ^ 2 * ((10 / 9 : ℝ) * (((1 + x 0) ^ 2)⁻¹ * v 0))) = v 0
      field_simp [hsq_ne]
    · change (9 / 10 : ℝ) * (4 * ((10 / 9 : ℝ) * ((1 / 4 : ℝ) * v 1))) = v 1
      ring
  have hB_right : BInv ∘L B = 1 := by
    ext v i
    fin_cases i
    · change (10 / 9 : ℝ) * (((1 + x 0) ^ 2)⁻¹ * ((9 / 10 : ℝ) * ((1 + x 0) ^ 2 * v 0))) = v 0
      field_simp [hsq_ne]
    · change (10 / 9 : ℝ) * ((1 / 4 : ℝ) * ((9 / 10 : ℝ) * (4 * v 1))) = v 1
      ring
  have hB_inv : B.IsInvertible := ContinuousLinearMap.IsInvertible.of_inverse hB_left hB_right
  have hB_inverse_eq : B.inverse = BInv := ContinuousLinearMap.inverse_eq hB_left hB_right
  have hBM : B.inverse ∘L M = (10 / 9 : ℝ) • 1 := by
    rw [hB_inverse_eq]
    ext v i
    fin_cases i
    · change (10 / 9 : ℝ) * (((1 + x 0) ^ 2)⁻¹ * ((1 + x 0) ^ 2 * v 0)) = (10 / 9 : ℝ) * v 0
      field_simp [hsq_ne]
    · change (10 / 9 : ℝ) * ((1 / 4 : ℝ) * (4 * v 1)) = (10 / 9 : ℝ) * v 1
      ring
  have hBM_sub : B.inverse ∘L M - 1 = (1 / 9 : ℝ) • 1 := by
    rw [hBM]
    ext v i
    fin_cases i <;>
    · change (10 / 9 : ℝ) * v _ - v _ = (1 / 9 : ℝ) * v _
      ring
  have hone_le : ‖(1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp
  refine ⟨hB_inv, ?_, ?_⟩
  · rw [hBM, norm_smul, Real.norm_of_nonneg (by norm_num)]
    exact mul_le_of_le_one_right (by norm_num) hone_le
  · rw [hBM_sub, norm_smul, Real.norm_of_nonneg (by norm_num)]
    exact mul_le_of_le_one_right (by norm_num) hone_le

private noncomputable def lipWitnessIterSeq
    (x₀ : EuclideanSpace ℝ (Fin 2)) : ℕ → EuclideanSpace ℝ (Fin 2)
  | 0 => x₀
  | k + 1 =>
    let x := lipWitnessIterSeq x₀ k
    let M := (fderiv ℝ lipWitnessF x).adjoint ∘L fderiv ℝ lipWitnessF x
    let B := (9 / 10 : ℝ) • M
    let rem := -(1 / 100 : ℝ) • ((fderiv ℝ lipWitnessF x).adjoint (lipWitnessF x))
    x + B.inverse (-((fderiv ℝ lipWitnessF x).adjoint (lipWitnessF x)) + rem)

/-- Overdetermined non-degenerate real witness for `lipschitzInexactGaussNewton_converges`: on
`EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)`, the map
`F(x₀, x₁) = (x₀ + x₀ ^ 2 / 2, 2 * x₁, 1 / 4)` with Lipschitz constant `K = 1`, nonzero solution
residual `‖F 0‖ = 1 / 4`, strictly approximate normal operators
`B k = (9 / 10) • F'(x k)^* F'(x k)`, non-scalar invertible preconditioner `P k = diag(1, 1 / 4)`,
positive forcing term `ϑ = 1 / 10`, and nonzero initial residual `rem 0 ≠ 0` invokes
`lipschitzInexactGaussNewton_converges` directly, remains in the convergence ball, and converges to
`0`. -/
theorem exists_overdetermined_lipschitzInexactGaussNewton_witness :
    let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) :=
      fun x ↦ WithLp.toLp 2 ![x 0 + x 0 ^ 2 / 2, 2 * x 1, (1 / 4 : ℝ)]
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Set.univ
    let xStar : EuclideanSpace ℝ (Fin 2) := 0
    let R : ℝ := 2
    let K : ℝ := 1
    let ϑ : ℝ := 1 / 10
    let ω₁ : ℝ := 10 / 9
    let ω₂ : ℝ := 1 / 9
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 100, 0]
    ∃ (hClosed : IsClosed ((fderiv ℝ F xStar).range : Set (EuclideanSpace ℝ (Fin 3))))
      (B P : ℕ → (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)))
      (θ : ℕ → ℝ) (rem : ℕ → EuclideanSpace ℝ (Fin 2)),
      let c := ‖F xStar‖
      let β := ‖moorePenrose (fderiv ℝ F xStar) hClosed‖
      let κ := domainKappa Ω xStar R
      let ρ :=
        (2 * (1 - ω₁ * ϑ - ω₂) - 2 * Real.sqrt 2 * c * K * β ^ 2 * ω₁ * (1 + ϑ)) /
          (β * K * (2 + ω₁ - ϑ * ω₁ - 2 * ω₂))
      let r := min κ ρ
      0 < ‖F xStar‖ ∧
      0 < ϑ ∧
      B 0 ≠ (fderiv ℝ F x₀).adjoint ∘L fderiv ℝ F x₀ ∧
      (P 0).IsInvertible ∧
      (∀ a : ℝ, P 0 ≠ a • 1) ∧
      0 < θ 0 ∧
      rem 0 ≠ 0 ∧
      0 < r ∧
      x₀ ∈ Metric.ball xStar r ∧
      (∀ k, inexactGaussNewtonIter ℝ F B rem x₀ k ∈ Metric.ball xStar r) ∧
      Tendsto (inexactGaussNewtonIter ℝ F B rem x₀) atTop (𝓝 xStar) := by
  dsimp only
  change
    ∃ (hClosed : IsClosed ((fderiv ℝ lipWitnessF 0).range : Set (EuclideanSpace ℝ (Fin 3))))
      (B P : ℕ → (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)))
      (θ : ℕ → ℝ) (rem : ℕ → EuclideanSpace ℝ (Fin 2)),
      let c := ‖lipWitnessF 0‖
      let β := ‖moorePenrose (fderiv ℝ lipWitnessF 0) hClosed‖
      let κ := domainKappa (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) 0 2
      let ρ :=
        (2 * (1 - (10 / 9 : ℝ) * (1 / 10) - 1 / 9) -
            2 * Real.sqrt 2 * c * 1 * β ^ 2 * (10 / 9) * (1 + 1 / 10)) /
          (β * 1 * (2 + 10 / 9 - (1 / 10) * (10 / 9) - 2 * (1 / 9)))
      let r := min κ ρ
      0 < ‖lipWitnessF 0‖ ∧
      0 < (1 / 10 : ℝ) ∧
      B 0 ≠ (fderiv ℝ lipWitnessF (WithLp.toLp 2 ![1 / 100, 0])).adjoint ∘L
        fderiv ℝ lipWitnessF (WithLp.toLp 2 ![1 / 100, 0]) ∧
      (P 0).IsInvertible ∧
      (∀ a : ℝ, P 0 ≠ a • 1) ∧
      0 < θ 0 ∧
      rem 0 ≠ 0 ∧
      0 < r ∧
      WithLp.toLp 2 ![1 / 100, 0] ∈ Metric.ball 0 r ∧
      (∀ k, inexactGaussNewtonIter ℝ lipWitnessF B rem (WithLp.toLp 2 ![1 / 100, 0]) k ∈
        Metric.ball 0 r) ∧
      Tendsto (inexactGaussNewtonIter ℝ lipWitnessF B rem (WithLp.toLp 2 ![1 / 100, 0]))
        atTop (𝓝 0)
  let K : ℝ := 1
  let ϑ : ℝ := 1 / 10
  let ω₁ : ℝ := 10 / 9
  let ω₂ : ℝ := 1 / 9
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 100, 0]
  have hfderiv_eq : ∀ x, fderiv ℝ lipWitnessF x = lipWitnessDF x :=
    fun x ↦ (hasFDerivAt_lipWitnessF x).fderiv
  have hClosed :
      IsClosed ((fderiv ℝ lipWitnessF 0).range : Set (EuclideanSpace ℝ (Fin 3))) :=
    Submodule.isClosed_of_finiteDimensional _
  have hF_cd : ContDiffOn ℝ 1 lipWitnessF Set.univ := by
    refine ContDiff.contDiffOn ?_
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun x ↦ (hasFDerivAt_lipWitnessF x).differentiableAt, ?_⟩
    rw [Metric.continuous_iff]
    intro x ε hε
    refine ⟨ε, hε, fun y hy ↦ ?_⟩
    rw [dist_eq_norm, hfderiv_eq y, hfderiv_eq x]
    exact (norm_sub_lipWitnessDF_le y x).trans_lt (by simpa only [dist_eq_norm] using hy)
  have hF0_norm : ‖lipWitnessF 0‖ = 1 / 4 := by
    have hF0_eq : lipWitnessF 0 = WithLp.toLp 2 ![0, 0, (1 / 4 : ℝ)] := by
      ext i
      fin_cases i <;> simp [lipWitnessF]
    rw [hF0_eq, norm_toLp_finThree_zero_zero, zero_pow two_ne_zero, zero_add,
      Real.sqrt_sq (by norm_num)]
  have hstat : (fderiv ℝ lipWitnessF 0).adjoint (lipWitnessF 0) = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℝ), ContinuousLinearMap.adjoint_inner_left, hfderiv_eq 0]
    set w := (lipWitnessDF 0).adjoint (lipWitnessF 0)
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]
    have hw0 : lipWitnessDF 0 w 0 = w 0 := by simp [lipWitnessDF_apply]
    have hw1 : lipWitnessDF 0 w 1 = 2 * w 1 := by simp [lipWitnessDF_apply]
    have hw2 : lipWitnessDF 0 w 2 = 0 := by simp [lipWitnessDF_apply]
    have hf0 : lipWitnessF 0 0 = 0 := by simp [lipWitnessF]
    have hf1 : lipWitnessF 0 1 = 0 := by simp [lipWitnessF]
    change lipWitnessDF 0 w 0 * lipWitnessF 0 0 + lipWitnessDF 0 w 1 * lipWitnessF 0 1 +
      lipWitnessDF 0 w 2 * lipWitnessF 0 2 = 0
    rw [hw0, hw1, hw2, hf0, hf1]
    ring
  have hnorm_lower : ∀ v : EuclideanSpace ℝ (Fin 2), ‖v‖ ≤ ‖fderiv ℝ lipWitnessF 0 v‖ := by
    intro v
    rw [hfderiv_eq 0]
    have hsq : ‖v‖ ^ 2 ≤ ‖lipWitnessDF 0 v‖ ^ 2 := by
      have hv0 : lipWitnessDF 0 v 0 = v 0 := by simp [lipWitnessDF_apply]
      have hv1 : lipWitnessDF 0 v 1 = 2 * v 1 := by simp [lipWitnessDF_apply]
      have hv2 : lipWitnessDF 0 v 2 = 0 := by simp [lipWitnessDF_apply]
      rw [norm_sq_finTwo, norm_sq_finThree, hv0, hv1, hv2]
      nlinarith [sq_nonneg (v 1)]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hinj : Function.Injective (fderiv ℝ lipWitnessF 0) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hle := hnorm_lower v
    rw [hv, norm_zero] at hle
    exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg v))
  have hβ_eq : ‖moorePenrose (fderiv ℝ lipWitnessF 0) hClosed‖ = 1 := by
    refine le_antisymm ?_ ?_
    · have : CompleteSpace (fderiv ℝ lipWitnessF 0).range := hClosed.completeSpace_coe
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ ?_
      rw [one_mul]
      calc
        ‖moorePenrose (fderiv ℝ lipWitnessF 0) hClosed y‖
            ≤ ‖fderiv ℝ lipWitnessF 0 (moorePenrose (fderiv ℝ lipWitnessF 0) hClosed y)‖ :=
              hnorm_lower _
        _ = ‖(fderiv ℝ lipWitnessF 0).range.starProjection y‖ := by
          rw [apply_moorePenrose_eq_starProjection (fderiv ℝ lipWitnessF 0) hClosed y]
        _ ≤ ‖y‖ := (fderiv ℝ lipWitnessF 0).range.norm_starProjection_apply_le y
    · let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
      have he₀_norm : ‖e₀‖ = 1 := by
        dsimp only [e₀]
        rw [norm_toLp_finTwo_zero, abs_one]
      have hFe₀_norm : ‖fderiv ℝ lipWitnessF 0 e₀‖ = 1 := by
        rw [hfderiv_eq 0]
        have hFe₀_eq : lipWitnessDF 0 e₀ = WithLp.toLp 2 ![1, 0, 0] := by
          ext i
          fin_cases i <;> simp [lipWitnessDF_apply, e₀]
        rw [hFe₀_eq, norm_toLp_finThree_zero_zero, zero_pow two_ne_zero, add_zero, one_pow,
          Real.sqrt_one]
      have hle :=
        norm_le_norm_moorePenrose_mul_norm_apply
          (fderiv ℝ lipWitnessF 0) hClosed hinj e₀
      rwa [he₀_norm, hFe₀_norm, mul_one] at hle
  have hLip :
      ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2))
          (domainKappa (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) 0 2),
        ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2))
          (domainKappa (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) 0 2),
        ‖fderiv ℝ lipWitnessF x - fderiv ℝ lipWitnessF y‖ ≤ K * ‖x - y‖ := by
    intro x _ y _
    rw [hfderiv_eq x, hfderiv_eq y, one_mul]
    exact norm_sub_lipWitnessDF_le x y
  have hsqrt_lt : Real.sqrt 2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hcond :
      let β := ‖moorePenrose (fderiv ℝ lipWitnessF 0) hClosed‖
      let α := Real.sqrt 2 * ‖lipWitnessF 0‖ * β ^ 2 * K
      ω₁ * (α + α * ϑ + ϑ) + ω₂ < 1 := by
    dsimp only
    rw [hF0_norm, hβ_eq]
    dsimp only [K, ϑ, ω₁, ω₂]
    linarith [hsqrt_lt]
  let c := ‖lipWitnessF 0‖
  let β := ‖moorePenrose (fderiv ℝ lipWitnessF 0) hClosed‖
  let κ := domainKappa (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) 0 2
  let ρ :=
    (2 * (1 - ω₁ * ϑ - ω₂) - 2 * Real.sqrt 2 * c * K * β ^ 2 * ω₁ * (1 + ϑ)) /
      (β * K * (2 + ω₁ - ϑ * ω₁ - 2 * ω₂))
  let r := min κ ρ
  have hκ_eq : κ = 2 := by
    dsimp only [κ]
    have hset :
        {t ∈ Set.Ico (0 : ℝ) 2 | Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) t ⊆ Set.univ} =
          Set.Ico 0 2 := by
      ext t
      simp
    rw [domainKappa_def, hset]
    exact sSup_Ico_zero (by norm_num)
  have hρ_ge : (1 / 10 : ℝ) ≤ ρ := by
    dsimp only [ρ, c, β]
    rw [hF0_norm, hβ_eq]
    dsimp only [K, ϑ, ω₁, ω₂]
    have hρ_simp :
        (2 * (1 - (10 / 9 : ℝ) * (1 / 10) - 1 / 9) -
            2 * Real.sqrt 2 * (1 / 4) * 1 * 1 ^ 2 * (10 / 9) * (1 + 1 / 10)) /
          (1 * 1 * (2 + 10 / 9 - 1 / 10 * (10 / 9) - 2 * (1 / 9))) =
          (14 / 9 - 11 / 18 * Real.sqrt 2) / (25 / 9) := by
      ring
    rw [hρ_simp, le_div_iff₀ (by norm_num)]
    linarith [hsqrt_lt]
  have hr_ge : (1 / 10 : ℝ) ≤ r := le_min (by linarith [hκ_eq]) hρ_ge
  have hx₀_norm : ‖x₀‖ = 1 / 100 := by
    dsimp only [x₀]
    rw [norm_toLp_finTwo_zero, abs_of_pos (by norm_num)]
  have hx₀_ball : x₀ ∈ Metric.ball 0 r := by
    rw [Metric.mem_ball, dist_zero_right, hx₀_norm]
    linarith
  have hx₀_ne : x₀ ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hx₀_norm
    norm_num at hx₀_norm
  let seq := lipWitnessIterSeq x₀
  let B : ℕ → (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
    fun k ↦ (9 / 10 : ℝ) • ((fderiv ℝ lipWitnessF (seq k)).adjoint ∘L fderiv ℝ lipWitnessF (seq k))
  let P : ℕ → (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
    fun _ ↦ lipWitnessPrecond
  let θ : ℕ → ℝ := fun _ ↦ 1 / 100
  let rem : ℕ → EuclideanSpace ℝ (Fin 2) :=
    fun k ↦ -(1 / 100 : ℝ) • ((fderiv ℝ lipWitnessF (seq k)).adjoint (lipWitnessF (seq k)))
  have hseq_eq : ∀ k : ℕ, inexactGaussNewtonIter ℝ lipWitnessF B rem x₀ k = seq k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [inexactGaussNewtonIter_succ, ih]
      rfl
  have hseq_props : ∀ k : ℕ,
      ‖seq k‖ ≤ 1 / 100 ∧
      (B k).IsInvertible ∧
      ‖(B k).inverse ∘L ((fderiv ℝ lipWitnessF (seq k)).adjoint ∘L fderiv ℝ lipWitnessF (seq k))‖ ≤
        ω₁ ∧
      ‖(B k).inverse ∘L ((fderiv ℝ lipWitnessF (seq k)).adjoint ∘L fderiv ℝ lipWitnessF (seq k)) -
          1‖ ≤
        ω₂ ∧
      0 ≤ θ k * opCond (P k ∘L
        ((fderiv ℝ lipWitnessF (seq k)).adjoint ∘L fderiv ℝ lipWitnessF (seq k))) ∧
      θ k * opCond (P k ∘L
        ((fderiv ℝ lipWitnessF (seq k)).adjoint ∘L fderiv ℝ lipWitnessF (seq k))) ≤ ϑ := by
    have hstep_props : ∀ y : EuclideanSpace ℝ (Fin 2), ‖y‖ ≤ 1 / 100 →
        let M := (fderiv ℝ lipWitnessF y).adjoint ∘L fderiv ℝ lipWitnessF y
        let By := (9 / 10 : ℝ) • M
        By.IsInvertible ∧ ‖By.inverse ∘L M‖ ≤ ω₁ ∧ ‖By.inverse ∘L M - 1‖ ≤ ω₂ ∧
          0 ≤ (1 / 100 : ℝ) * opCond (lipWitnessPrecond ∘L M) ∧
          (1 / 100 : ℝ) * opCond (lipWitnessPrecond ∘L M) ≤ ϑ := by
      intro y hy
      dsimp only
      rw [adjoint_comp_lipWitnessDF_eq y]
      obtain ⟨hB_inv, hB1, hB2⟩ := scaled_lipWitnessNormalOp_props hy
      obtain ⟨_, hcond_le⟩ := lipWitnessPM_isInvertible_and_cond_le hy
      refine ⟨hB_inv, hB1, hB2, mul_nonneg (by norm_num) (opCond_nonneg _), ?_⟩
      calc
        (1 / 100 : ℝ) * opCond (lipWitnessPrecond ∘L lipWitnessNormalOp y)
            ≤ (1 / 100 : ℝ) * 4 := mul_le_mul_of_nonneg_left hcond_le (by norm_num)
        _ ≤ ϑ := by dsimp only [ϑ]; norm_num
    let f : ℝ → ℝ := fun t ↦ K * t ^ 2 / 2 - t
    let f' : ℝ → ℝ := fun t ↦ K * t - 1
    have hf'_cont : ContinuousOn f' (Set.Ico 0 2) := by dsimp only [f']; fun_prop
    have hf'_smono : StrictMonoOn f' (Set.Ico 0 2) := fun _ _ _ _ h ↦
      sub_lt_sub_right (mul_lt_mul_of_pos_left h (by norm_num : (0 : ℝ) < K)) 1
    have hmaj_f : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
        ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2))
          (domainKappa (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) 0 2),
        ‖fderiv ℝ lipWitnessF y - fderiv ℝ lipWitnessF (0 + τ • (y - 0))‖ ≤
          f' ‖y - 0‖ - f' (τ * ‖y - 0‖) := by
      intro τ hτ y hy
      rw [← domainKappa_kappa_eq isOpen_univ (Set.mem_univ 0) (by norm_num : (0 : ℝ) < 2)] at hy
      exact lipschitzMajorant_cond isOpen_univ (Set.mem_univ 0) (by norm_num : (0 : ℝ) < 2) hLip
        τ hτ y hy
    have hρ_maj_eq :
        majorantRho ‖lipWitnessF 0‖ β ϑ ω₁ ω₂ f f' 2 = min κ ρ := by
      have h := lipschitz_majorantRho_eq (β := β) (norm_nonneg (lipWitnessF 0))
        (by dsimp only [β]; rw [hβ_eq]; exact zero_lt_one)
        (by norm_num : (0 : ℝ) < K) (by norm_num : (0 : ℝ) < 2) (by norm_num) (by norm_num)
        hcond
      simpa only [κ, c, hκ_eq] using h
    intro k
    induction k with
    | zero =>
      have h0 : ‖seq 0‖ ≤ 1 / 100 := by simpa only [seq, lipWitnessIterSeq, hx₀_norm] using le_rfl
      exact ⟨h0, hstep_props (seq 0) h0⟩
    | succ k ih =>
      obtain ⟨hk_le, hk_Binv, hk_B1, hk_B2, _, hk_θ⟩ := ih
      have hk_ball :
          seq k ∈ Metric.ball 0
            (min (domainKappa (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) 0 2)
              (majorantRho ‖lipWitnessF 0‖ β ϑ ω₁ ω₂ f f' 2)) := by
        rw [Metric.mem_ball, dist_zero_right, hρ_maj_eq]
        change ‖seq k‖ < min κ (min κ ρ)
        rw [← min_assoc, min_self]
        exact hk_le.trans_lt (by linarith [hr_ge])
      have hk_rem : ‖P k (rem k)‖ ≤
          θ k * ‖P k ((fderiv ℝ lipWitnessF (seq k)).adjoint (lipWitnessF (seq k)))‖ := by
        change ‖lipWitnessPrecond (-(1 / 100 : ℝ) •
            ((fderiv ℝ lipWitnessF (seq k)).adjoint (lipWitnessF (seq k))))‖ ≤
          (1 / 100 : ℝ) *
            ‖lipWitnessPrecond ((fderiv ℝ lipWitnessF (seq k)).adjoint (lipWitnessF (seq k)))‖
        rw [map_smul, norm_smul, Real.norm_of_nonpos (by norm_num), neg_neg]
      have hnext_le : ‖seq (k + 1)‖ ≤ 1 / 100 := by
        by_cases hk0 : seq k = 0
        · have hnext0 : seq (k + 1) = 0 := by
            change seq k + (B k).inverse
              (-((fderiv ℝ lipWitnessF (seq k)).adjoint (lipWitnessF (seq k))) + rem k) = 0
            have hrem0 : rem k = 0 := by
              change -(1 / 100 : ℝ) •
                  ((fderiv ℝ lipWitnessF (seq k)).adjoint (lipWitnessF (seq k))) = 0
              rw [hk0, hstat, smul_zero]
            rw [hk0, hstat, hrem0, neg_zero, add_zero, map_zero, add_zero]
          rw [hnext0, norm_zero]
          norm_num
        · obtain ⟨_, _, _, hstrict⟩ :=
            inexactGaussNewtonStep_bounds isOpen_univ hF_cd (by norm_num : (0 : ℝ) < 2)
              hClosed hinj hstat (by ring) (by ring)
              lipschitzMajorant_deriv hf'_cont lipschitzMajorant_convexOn hf'_smono hmaj_f
              (by norm_num) (by norm_num) (by simpa only [β] using hk_ball) hk0
              hk_Binv hk_B1 hk_B2 lipWitnessPrecond_isInvertible hk_rem hk_θ
          have hseq_succ : seq (k + 1) = seq k + (B k).inverse
              (-((fderiv ℝ lipWitnessF (seq k)).adjoint (lipWitnessF (seq k))) + rem k) := rfl
          rw [← hseq_succ] at hstrict
          simp only [sub_zero] at hstrict
          exact hstrict.le.trans hk_le
      exact ⟨hnext_le, hstep_props (seq (k + 1)) hnext_le⟩
  obtain ⟨hr_imp, hconv⟩ :=
    lipschitzInexactGaussNewton_converges isOpen_univ hF_cd (Set.mem_univ 0)
      (by norm_num : (0 : ℝ) < 2) hClosed hstat hinj (by norm_num : (0 : ℝ) < K) hLip
      (by norm_num) (by norm_num) hcond
  have hr_pos : 0 < r := hr_imp (by rw [hβ_eq]; exact zero_lt_one)
  have hrem_all : ∀ k : ℕ, ‖P k (rem k)‖ ≤
      θ k * ‖P k ((fderiv ℝ lipWitnessF (inexactGaussNewtonIter ℝ lipWitnessF B rem x₀ k)).adjoint
        (lipWitnessF (inexactGaussNewtonIter ℝ lipWitnessF B rem x₀ k)))‖ := by
    intro k
    rw [hseq_eq k]
    change ‖lipWitnessPrecond (-(1 / 100 : ℝ) •
        ((fderiv ℝ lipWitnessF (seq k)).adjoint (lipWitnessF (seq k))))‖ ≤
      (1 / 100 : ℝ) *
        ‖lipWitnessPrecond ((fderiv ℝ lipWitnessF (seq k)).adjoint (lipWitnessF (seq k)))‖
    rw [map_smul, norm_smul, Real.norm_of_nonpos (by norm_num), neg_neg]
  obtain ⟨_, _, hball_all, htend, _⟩ :=
    hconv x₀ (by simpa only [r, κ, ρ, c, β] using hx₀_ball) hx₀_ne B P θ rem
      (fun k ↦ (hseq_props k).2.1)
      (fun k ↦ by rw [hseq_eq k]; exact (hseq_props k).2.2.1)
      (fun k ↦ by rw [hseq_eq k]; exact (hseq_props k).2.2.2.1)
      (fun _ ↦ lipWitnessPrecond_isInvertible)
      hrem_all
      (fun k ↦ by rw [hseq_eq k]; exact ⟨(hseq_props k).2.2.2.2.1, (hseq_props k).2.2.2.2.2⟩)
  have hF0_pos : 0 < ‖lipWitnessF 0‖ := by
    rw [hF0_norm]
    norm_num
  have hDadj_ne : (fderiv ℝ lipWitnessF x₀).adjoint (lipWitnessF x₀) ≠ 0 := by
    intro h0
    let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    have hinner : ⟪(fderiv ℝ lipWitnessF x₀).adjoint (lipWitnessF x₀), e₀⟫_ℝ = 0 := by
      rw [h0, inner_zero_left]
    rw [ContinuousLinearMap.adjoint_inner_left, hfderiv_eq x₀] at hinner
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three] at hinner
    have hf0 : lipWitnessF x₀ 0 = 1 / 100 + (1 / 100) ^ 2 / 2 := rfl
    have hf1 : lipWitnessF x₀ 1 = 0 := by simp [lipWitnessF, x₀]
    have hd0 : lipWitnessDF x₀ e₀ 0 = 1 + 1 / 100 := by simp [lipWitnessDF_apply, e₀, x₀]
    have hd1 : lipWitnessDF x₀ e₀ 1 = 0 := by simp [lipWitnessDF_apply, e₀]
    have hd2 : lipWitnessDF x₀ e₀ 2 = 0 := by simp [lipWitnessDF_apply]
    change lipWitnessDF x₀ e₀ 0 * lipWitnessF x₀ 0 + lipWitnessDF x₀ e₀ 1 * lipWitnessF x₀ 1 +
      lipWitnessDF x₀ e₀ 2 * lipWitnessF x₀ 2 = 0 at hinner
    rw [hf0, hf1, hd0, hd1, hd2] at hinner
    norm_num at hinner
  have hrem0_ne : rem 0 ≠ 0 := by
    change -(1 / 100 : ℝ) • ((fderiv ℝ lipWitnessF x₀).adjoint (lipWitnessF x₀)) ≠ 0
    exact smul_ne_zero (by norm_num) hDadj_ne
  have hB0_ne : B 0 ≠ (fderiv ℝ lipWitnessF x₀).adjoint ∘L fderiv ℝ lipWitnessF x₀ := by
    intro hEq
    change (9 / 10 : ℝ) • ((fderiv ℝ lipWitnessF x₀).adjoint ∘L fderiv ℝ lipWitnessF x₀) =
      (fderiv ℝ lipWitnessF x₀).adjoint ∘L fderiv ℝ lipWitnessF x₀ at hEq
    let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    have hval := congrArg (fun L ↦ (L e₀) 0) hEq
    rw [smul_apply, PiLp.smul_apply, smul_eq_mul, adjoint_comp_lipWitnessDF_eq x₀] at hval
    have hm0 : lipWitnessNormalOp x₀ e₀ 0 = (1 + (1 / 100 : ℝ)) ^ 2 * 1 := rfl
    rw [hm0] at hval
    norm_num at hval
  have hP0_nonscalar : ∀ a : ℝ, P 0 ≠ a • 1 := by
    intro a ha
    let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    have h0 := congrArg (fun L ↦ (L e₀) 0) ha
    have h1 := congrArg (fun L ↦ (L e₁) 1) ha
    have hp0 : (P 0) e₀ 0 = 1 := by simp [P, lipWitnessPrecond, e₀]
    have hp1 : (P 0) e₁ 1 = 1 / 4 := by simp [P, lipWitnessPrecond, e₁]
    have hs0 :
        (a • (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))) e₀ 0 = a * 1 := by
      simp [e₀]
    have hs1 :
        (a • (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))) e₁ 1 = a * 1 := by
      simp [e₁]
    rw [hp0, hs0] at h0
    rw [hp1, hs1] at h1
    linarith
  exact ⟨hClosed, B, P, θ, rem, hF0_pos, by norm_num, hB0_ne, lipWitnessPrecond_isInvertible,
    hP0_nonscalar, by norm_num, hrem0_ne, by simpa only [r, κ, ρ, c, β] using hr_pos,
    by simpa only [r, κ, ρ, c, β, x₀] using hx₀_ball,
    by simpa only [r, κ, ρ, c, β, x₀] using hball_all, htend⟩

end Witness

end Papers.arxiv_1008_1916
