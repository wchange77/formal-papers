module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shingyu Leung, Wai Ming Chau, Young Kyu
   Lee, "SLERP-TVDRK (STVDRK) Methods for Ordinary Differential Equations on Spheres",
   arXiv:2410.10420, https://arxiv.org/abs/2410.10420, DOI:
   https://doi.org/10.1007/s10915-024-02702-2. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2410_10420.ProjectedAndSlerpRK

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Order Reduction of Internal-Projection `PTVDRK3'` on a Great Circle

Formalization of Appendix B and the great-circle local-order comparison with `SFE`, `STVDRK2`,
and `STVDRK3` under standard Lean axioms (`leuchalee24_NoFormat.tex`,
Appendix B, `\label{Fig:TVDRK2_2}`(b), and Section 3.2):

1. **Exact Great-Circle Angle Updates**: `pfeAngle`, `projConvexAngle`, `ptvdrk2PrimeAngle`, and
   `ptvdrk3PrimeAngle` matching `pfeStep`, projected chords, `ptvdrk2PrimeStep`, and
   `ptvdrk3PrimeStep` along `TauCeti.greatCircle`.
2. **Appendix B Linear-Angle Model**: exact polynomial expansions for `paperPfePoly`.
3. **Exact Cubic Expansion & Errata**: `ptvdrk3PrimeAngle_taylor_isBigO`, disproof of the omitted
   `(θ^n)^2` factor in `PFE` (`appendixB_pfe_missing_theta_cubed_erratum`), and disproof of the
   `-1/6` vs `-5/24` cubic coefficient at `θ₀ = 1` (`appendixB_ptvdrk3Prime_h3_coeff_erratum`).
4. **Order Reduction vs `SFE` / `STVDRK2` / `STVDRK3`**: for `θ₀ ≠ 0` (`|θ₀| < π`),
   `ptvdrk3PrimeStep` is `O(h^3)` and not `O(h^4)`, while `sfeStep`, `stvdrk2Step`, and
   `stvdrk3Step` achieve `O(h^2)` (not `O(h^3)`), `O(h^3)` (not `O(h^4)`), and `O(h^4)`.
-/

public section

namespace Papers.arxiv_2410_10420

open scoped RealInnerProductSpace
open Asymptotics Filter Metric Topology

/-! ### Elementary analytic and asymptotic helpers -/

private lemma abs_le_one_of_mem_ball {h : ℝ} (hh : h ∈ Metric.ball (0 : ℝ) 1) : |h| ≤ 1 := by
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh; exact hh.le

private lemma pow5_le_pow4 {x : ℝ} (hx : |x| ≤ 1) : |x| ^ 5 ≤ x ^ 4 := by
  have h4 : |x| ^ 4 = x ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
  rw [pow_succ, h4]; nlinarith [pow_nonneg (abs_nonneg x) 4]

private lemma ev_abs_lt {g : ℝ → ℝ} {a : ℝ} (hg : Continuous g) (h0 : |g 0| < a) :
    ∀ᶠ h in nhds 0, |g h| < a := (hg.abs.tendsto 0).eventually (Iio_mem_nhds h0)

private lemma abs_arctan_sub_cubic_le (x : ℝ) : |Real.arctan x - (x - x ^ 3 / 3)| ≤ |x| ^ 5 := by
  have hd : ∀ s ∈ Metric.closedBall (0 : ℝ) |x|, HasDerivWithinAt
      (fun u ↦ Real.arctan u - (u - u ^ 3 / 3)) (s ^ 4 / (1 + s ^ 2)) (closedBall 0 |x|) s := by
    intro s _
    have h3 : HasDerivAt (fun u : ℝ ↦ u ^ 3 / 3) (s ^ 2) s := by
      convert (hasDerivAt_pow 3 s).div_const (3 : ℝ) using 1; ring
    have h : HasDerivAt (fun u : ℝ ↦ Real.arctan u - (u - u ^ 3 / 3))
        (1 / (1 + s ^ 2) - (1 - s ^ 2)) s :=
      (Real.hasDerivAt_arctan s).sub ((hasDerivAt_id s).sub h3)
    have hden : (1 + s ^ 2 : ℝ) ≠ 0 := by positivity
    exact (by convert h using 1; field_simp [hden]; ring :
      HasDerivAt (fun u ↦ Real.arctan u - (u - u ^ 3 / 3)) (s ^ 4 / (1 + s ^ 2)) s).hasDerivWithinAt
  have hb : ∀ s ∈ Metric.closedBall (0 : ℝ) |x|, ‖s ^ 4 / (1 + s ^ 2)‖ ≤ |x| ^ 4 := by
    intro s hs
    have hsx : |s| ≤ |x| := by rwa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hs
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ s ^ 4 / (1 + s ^ 2))]
    refine (div_le_self (by positivity) (by nlinarith [sq_nonneg s])).trans ?_
    rw [show s ^ 4 = |s| ^ 4 by rw [← abs_pow, abs_of_nonneg (by positivity)]]
    exact pow_le_pow_left₀ (abs_nonneg s) hsx 4
  simpa [Real.norm_eq_abs, pow_succ] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
    (convex_closedBall 0 |x|) (Metric.mem_closedBall_self (abs_nonneg x))
    (by rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs])

private lemma pow_isBigO_pow_of_le {m n : ℕ} (hmn : n ≤ m) :
    (fun h : ℝ ↦ h ^ m) =O[nhds 0] (fun h : ℝ ↦ h ^ n) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with h hh
  simpa [Real.norm_eq_abs, abs_pow] using
    pow_le_pow_of_le_one (abs_nonneg h) (abs_le_one_of_mem_ball hh) hmn

private lemma isBigO_id_of_poly4 {u : ℝ → ℝ} {a₁ a₂ a₃ : ℝ}
    (hu : (fun h : ℝ ↦ u h - (a₁ * h + a₂ * h ^ 2 + a₃ * h ^ 3)) =O[nhds 0]
      (fun h : ℝ ↦ h ^ 4)) : u =O[nhds 0] (fun h : ℝ ↦ h) := by
  have hp : (fun h : ℝ ↦ a₁ * h + a₂ * h ^ 2 + a₃ * h ^ 3) =O[nhds 0] (fun h : ℝ ↦ h) :=
    (((isBigO_refl _ _).const_mul_left a₁).add
      (by simpa using (pow_isBigO_pow_of_le (m := 2) (n := 1) (by omega)).const_mul_left a₂)).add
      (by simpa using (pow_isBigO_pow_of_le (m := 3) (n := 1) (by omega)).const_mul_left a₃)
  simpa [sub_add_cancel] using
    (hu.trans (by simpa using pow_isBigO_pow_of_le (m := 4) (n := 1) (by omega))).add hp

private lemma cube_sub_cube_isBigO {u : ℝ → ℝ} {a₁ a₂ a₃ : ℝ}
    (hu : (fun h : ℝ ↦ u h - (a₁ * h + a₂ * h ^ 2 + a₃ * h ^ 3)) =O[nhds 0]
      (fun h : ℝ ↦ h ^ 4)) :
    (fun h : ℝ ↦ u h ^ 3 - a₁ ^ 3 * h ^ 3) =O[nhds 0] (fun h : ℝ ↦ h ^ 4) := by
  let r : ℝ → ℝ := fun h ↦ u h - a₁ * h
  have hr : r =O[nhds 0] (fun h : ℝ ↦ h ^ 2) :=
    (((hu.trans (pow_isBigO_pow_of_le (m := 4) (n := 2) (by omega))).add
      ((isBigO_refl _ _).const_mul_left a₂)).add
      ((pow_isBigO_pow_of_le (m := 3) (n := 2) (by omega)).const_mul_left a₃)).congr'
      (Eventually.of_forall fun _ ↦ by dsimp only [r]; ring) EventuallyEq.rfl
  have hhr : (fun h : ℝ ↦ h * r h) =O[nhds 0] (fun h : ℝ ↦ h ^ 2) :=
    (((isBigO_refl _ _).mul hr).congr' EventuallyEq.rfl
      (Eventually.of_forall fun _ ↦ by ring)).trans
      (pow_isBigO_pow_of_le (m := 3) (n := 2) (by omega))
  have hrr : (fun h : ℝ ↦ r h ^ 2) =O[nhds 0] (fun h : ℝ ↦ h ^ 2) :=
    ((hr.mul hr).congr' (Eventually.of_forall fun _ ↦ by ring)
      (Eventually.of_forall fun _ ↦ by ring)).trans
      (pow_isBigO_pow_of_le (m := 4) (n := 2) (by omega))
  exact (hr.mul ((((isBigO_refl _ _).const_mul_left (3 * a₁ ^ 2)).add
    (hhr.const_mul_left (3 * a₁))).add hrr)).congr'
    (Eventually.of_forall fun _ ↦ by dsimp only [r]; ring) (Eventually.of_forall fun _ ↦ by ring)

private lemma arctan_comp_isBigO {u : ℝ → ℝ} {a₁ a₂ a₃ : ℝ}
    (hu : (fun h : ℝ ↦ u h - (a₁ * h + a₂ * h ^ 2 + a₃ * h ^ 3)) =O[nhds 0]
      (fun h : ℝ ↦ h ^ 4)) :
    (fun h : ℝ ↦ Real.arctan (u h) - (a₁ * h + a₂ * h ^ 2 + (a₃ - a₁ ^ 3 / 3) * h ^ 3)) =O[nhds 0]
      (fun h : ℝ ↦ h ^ 4) := by
  rcases (isBigO_id_of_poly4 hu).exists_pos with ⟨C, hCpos, hC⟩
  have hu5 : (fun h : ℝ ↦ Real.arctan (u h) - (u h - u h ^ 3 / 3)) =O[nhds 0]
      (fun h : ℝ ↦ h ^ 4) := by
    refine IsBigO.of_bound (C ^ 5) ?_
    filter_upwards [hC.bound, Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with h hCh hball
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hCh
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ h ^ 4)]
    have h1 : |u h| ^ 5 ≤ C ^ 5 * |h| ^ 5 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hCh 5
    have h54 := pow5_le_pow4 (abs_le_one_of_mem_ball hball)
    exact (abs_arctan_sub_cubic_le _).trans (h1.trans (by gcongr))
  exact ((hu5.add hu).add ((cube_sub_cube_isBigO hu).const_mul_left (-(1 / 3 : ℝ)))).congr'
    (Eventually.of_forall fun _ ↦ by dsimp only; ring) EventuallyEq.rfl

private lemma projConvex_kernel_isBigO (w : ℝ) :
    (fun Δ : ℝ ↦ Real.arctan (w * Real.sin Δ / (1 - w + w * Real.cos Δ)) -
      (w * Δ - (1 / 6) * w * (1 - w) * (1 - 2 * w) * Δ ^ 3)) =O[nhds 0]
      (fun Δ : ℝ ↦ Δ ^ 4) := by
  let N : ℝ → ℝ := fun Δ ↦ w * Real.sin Δ; let D : ℝ → ℝ := fun Δ ↦ 1 - w + w * Real.cos Δ
  let p : ℝ → ℝ := fun Δ ↦ w * Δ + w * (w / 2 - 1 / 6) * Δ ^ 3
  have hD_pos : ∀ᶠ Δ in nhds (0 : ℝ), (1 / 2 : ℝ) ≤ D Δ :=
    ((by fun_prop : Continuous D).tendsto 0).eventually (Ici_mem_nhds (by simp [D]; norm_num))
  have hsin : (fun Δ : ℝ ↦ Real.sin Δ - (Δ - Δ ^ 3 / 6)) =O[nhds 0] (fun Δ : ℝ ↦ Δ ^ 4) := by
    refine IsBigO.of_bound (1 / 100) ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with Δ hΔ
    have habs := abs_le_one_of_mem_ball hΔ; have h54 := pow5_le_pow4 habs
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ Δ ^ 4)]
    linarith [Real.sin_bound habs]
  have hcos : (fun Δ : ℝ ↦ Real.cos Δ - (1 - Δ ^ 2 / 2)) =O[nhds 0] (fun Δ : ℝ ↦ Δ ^ 4) := by
    refine IsBigO.of_bound (5 / 96) ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with Δ hΔ
    have h4 : |Δ| ^ 4 = Δ ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ Δ ^ 4)]
    linarith [Real.cos_bound (abs_le_one_of_mem_ball hΔ)]
  have hnum : (fun Δ : ℝ ↦ N Δ - p Δ * D Δ) =O[nhds 0] (fun Δ : ℝ ↦ Δ ^ 4) :=
    (((hsin.const_mul_left w).add
      (((((by fun_prop : Continuous p).continuousAt.isBigO_one ℝ).const_mul_left (-w)).mul
        hcos).congr' EventuallyEq.rfl (Eventually.of_forall fun _ ↦ by ring))).add
      ((pow_isBigO_pow_of_le (m := 5) (n := 4) (by omega)).const_mul_left
        (w ^ 2 * (w / 2 - 1 / 6) / 2))).congr'
      (Eventually.of_forall fun _ ↦ by dsimp only [N, D, p]; ring) EventuallyEq.rfl
  have hu_diff : (fun Δ : ℝ ↦ N Δ / D Δ - (w * Δ + 0 * Δ ^ 2 + w * (w / 2 - 1 / 6) * Δ ^ 3))
      =O[nhds 0] (fun Δ : ℝ ↦ Δ ^ 4) := by
    rcases hnum.exists_pos with ⟨C, hCpos, hC⟩; refine IsBigO.of_bound (2 * C) ?_
    filter_upwards [hD_pos, hC.bound] with Δ hD hCΔ
    have hDpos : 0 < D Δ := by linarith
    have heq : N Δ / D Δ - (w * Δ + 0 * Δ ^ 2 + w * (w / 2 - 1 / 6) * Δ ^ 3) =
        (N Δ - p Δ * D Δ) / D Δ := by simp only [p]; field_simp [hDpos.ne']; ring
    rw [heq, Real.norm_eq_abs, abs_div, abs_of_pos hDpos, div_eq_mul_inv]
    rw [Real.norm_eq_abs] at hCΔ
    have hinv : (D Δ)⁻¹ ≤ 2 := by rw [inv_le_comm₀ hDpos (by norm_num)]; linarith
    nlinarith [abs_nonneg (N Δ - p Δ * D Δ), norm_nonneg (Δ ^ 4)]
  exact (arctan_comp_isBigO hu_diff).congr'
    (Eventually.of_forall fun _ ↦ by dsimp only [N, D]; ring) EventuallyEq.rfl

private lemma projConvex_comp_isBigO (w : ℝ) {Δ : ℝ → ℝ} {a₁ a₂ a₃ : ℝ}
    (hΔ : (fun h : ℝ ↦ Δ h - (a₁ * h + a₂ * h ^ 2 + a₃ * h ^ 3)) =O[nhds 0]
      (fun h : ℝ ↦ h ^ 4)) :
    (fun h : ℝ ↦ Real.arctan (w * Real.sin (Δ h) / (1 - w + w * Real.cos (Δ h))) -
      (w * a₁ * h + w * a₂ * h ^ 2 +
        (w * a₃ - (1 / 6) * w * (1 - w) * (1 - 2 * w) * a₁ ^ 3) * h ^ 3)) =O[nhds 0]
      (fun h : ℝ ↦ h ^ 4) := by
  have hΔ1 := isBigO_id_of_poly4 hΔ
  have hΔ4 : (fun h : ℝ ↦ Δ h ^ 4) =O[nhds 0] (fun h : ℝ ↦ h ^ 4) :=
    ((hΔ1.mul hΔ1).mul (hΔ1.mul hΔ1)).congr'
      (Eventually.of_forall fun _ ↦ by dsimp only; ring)
      (Eventually.of_forall fun _ ↦ by dsimp only; ring)
  have hcomp := ((projConvex_kernel_isBigO w).comp_tendsto
    (hΔ1.trans_tendsto (continuous_id.tendsto 0))).trans hΔ4
  exact ((hcomp.add (hΔ.const_mul_left w)).add
    ((cube_sub_cube_isBigO hΔ).const_mul_left (-((1 / 6) * w * (1 - w) * (1 - 2 * w))))).congr'
    (Eventually.of_forall fun _ ↦ by dsimp only [Function.comp_apply]; ring) EventuallyEq.rfl

private lemma mul_h_isBigO {u : ℝ → ℝ} {θ₀ a₁ a₂ a₃ : ℝ}
    (hu : (fun h : ℝ ↦ (u h - θ₀) - (a₁ * h + a₂ * h ^ 2 + a₃ * h ^ 3)) =O[nhds 0]
      (fun h : ℝ ↦ h ^ 4)) :
    (fun h : ℝ ↦ h * u h - (θ₀ * h + a₁ * h ^ 2 + a₂ * h ^ 3)) =O[nhds 0] (fun h : ℝ ↦ h ^ 4) := by
  have h1 := (((isBigO_refl (fun h : ℝ ↦ h) (nhds 0)).mul hu).congr' EventuallyEq.rfl
    (Eventually.of_forall fun _ ↦ by ring)).trans
    (pow_isBigO_pow_of_le (m := 5) (n := 4) (by omega))
  exact (h1.add ((isBigO_refl (fun h : ℝ ↦ h ^ 4) (nhds 0)).const_mul_left a₃)).congr'
    (Eventually.of_forall fun _ ↦ by dsimp only; ring) EventuallyEq.rfl

private lemma exp_sub_cubic_isBigO :
    (fun h : ℝ ↦ Real.exp h - (1 + h + h ^ 2 / 2 + h ^ 3 / 6)) =O[nhds 0] (fun h : ℝ ↦ h ^ 4) := by
  refine IsBigO.of_bound (1 : ℝ) ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with h hh
  have hb := Real.exp_bound (abs_le_one_of_mem_ball hh) (n := 4) (by norm_num)
  have hsum : ∑ m ∈ Finset.range 4, h ^ m / (m.factorial : ℝ) =
      1 + h + h ^ 2 / 2 + h ^ 3 / 6 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; ring
  have h4 : |h| ^ 4 = h ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
  rw [hsum, h4] at hb; norm_num [Nat.factorial] at hb
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ h ^ 4)]
  linarith [show (0 : ℝ) ≤ h ^ 4 by positivity]

private lemma tendsto_div_pow_zero_of_isBigO_succ {g : ℝ → ℝ} {k : ℕ}
    (hg : g =O[nhds 0] (fun h : ℝ ↦ h ^ (k + 1))) :
    Tendsto (fun h : ℝ ↦ g h / h ^ k) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
  rcases hg.bound with ⟨C, hC⟩
  have hbig : (fun h : ℝ ↦ g h / h ^ k) =O[nhdsWithin 0 {0}ᶜ] (fun h : ℝ ↦ h) := by
    refine IsBigO.of_bound C ?_
    filter_upwards [nhdsWithin_le_nhds hC, self_mem_nhdsWithin] with h hCh hne
    rw [Real.norm_eq_abs, abs_div, abs_pow, div_le_iff₀ (pow_pos (abs_pos.2 hne) k)]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, pow_succ] at hCh
    rw [Real.norm_eq_abs]; linarith
  exact hbig.trans_tendsto (continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)

private lemma tendsto_div_pow_of_isBigO_lead {g : ℝ → ℝ} {c : ℝ} {k : ℕ}
    (hg : (fun h : ℝ ↦ g h - c * h ^ k) =O[nhds 0] (fun h : ℝ ↦ h ^ (k + 1))) :
    Tendsto (fun h : ℝ ↦ g h / h ^ k) (nhdsWithin 0 {0}ᶜ) (nhds c) := by
  have h0 := (tendsto_div_pow_zero_of_isBigO_succ hg).add_const c; rw [zero_add] at h0
  refine h0.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hne; have hne' : h ≠ 0 := hne; field_simp [hne']; ring

/-! ### 1. Exact Great-Circle Angle Updates for PFE, PTVDRK2', and PTVDRK3' -/

/-- Polar-angle update of one Projected Forward Euler (`PFE`) step for `θ' = θ`. -/
noncomputable def pfeAngle (θ h : ℝ) : ℝ := θ + Real.arctan (h * θ)
/-- Definitional unfolding of `pfeAngle`. -/
theorem pfeAngle_def (θ h : ℝ) : pfeAngle θ h = θ + Real.arctan (h * θ) := by rfl

/-- Polar-angle update of a projected convex combination on a great circle. -/
noncomputable def projConvexAngle (w θ₁ θ₂ : ℝ) : ℝ :=
  θ₁ + Real.arctan (w * Real.sin (θ₂ - θ₁) / (1 - w + w * Real.cos (θ₂ - θ₁)))
/-- Definitional unfolding of `projConvexAngle`. -/
theorem projConvexAngle_def (w θ₁ θ₂ : ℝ) :
    projConvexAngle w θ₁ θ₂ =
      θ₁ + Real.arctan (w * Real.sin (θ₂ - θ₁) / (1 - w + w * Real.cos (θ₂ - θ₁))) := by rfl

/-- Exact great-circle polar-angle update of `ptvdrk2PrimeStep` for `θ' = θ`. -/
noncomputable def ptvdrk2PrimeAngle (θ h : ℝ) : ℝ :=
  let θ₁ := pfeAngle θ h; let θ₂ := pfeAngle θ₁ h; (θ + θ₂) / 2
/-- Definitional unfolding of `ptvdrk2PrimeAngle`. -/
theorem ptvdrk2PrimeAngle_def (θ h : ℝ) :
    ptvdrk2PrimeAngle θ h =
      let θ₁ := pfeAngle θ h; let θ₂ := pfeAngle θ₁ h; (θ + θ₂) / 2 := by rfl

/-- Exact great-circle polar-angle update of `ptvdrk3PrimeStep` for `θ' = θ`. -/
noncomputable def ptvdrk3PrimeAngle (θ h : ℝ) : ℝ :=
  let θ₁ := pfeAngle θ h; let θ₂ := pfeAngle θ₁ h
  let θ₃ := projConvexAngle (1 / 4) θ θ₂; let θ₄ := pfeAngle θ₃ h
  projConvexAngle (2 / 3) θ θ₄
/-- Definitional unfolding of `ptvdrk3PrimeAngle`. -/
theorem ptvdrk3PrimeAngle_def (θ h : ℝ) :
    ptvdrk3PrimeAngle θ h =
      let θ₁ := pfeAngle θ h; let θ₂ := pfeAngle θ₁ h
      let θ₃ := projConvexAngle (1 / 4) θ θ₂; let θ₄ := pfeAngle θ₃ h
      projConvexAngle (2 / 3) θ θ₄ := by rfl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma greatCircle_add_angle (p₀ q₀ : sphere (0 : E) 1) (hpq : ⟪(p₀ : E), (q₀ : E)⟫ = 0)
    (θ α : ℝ) :
    (TauCeti.greatCircle p₀ q₀ hpq (θ + α) : E) =
      Real.cos α • (TauCeti.greatCircle p₀ q₀ hpq θ : E) +
        Real.sin α • (TauCeti.greatCircle p₀ q₀ hpq (θ + Real.pi / 2) : E) := by
  rw [TauCeti.coe_greatCircle_apply, TauCeti.coe_greatCircle_apply,
    TauCeti.coe_greatCircle_add_pi_div_two, Real.cos_add, Real.sin_add]; module

private lemma sphereProj_greatCircle_add_tan (p₀ q₀ : sphere (0 : E) 1)
    (hpq : ⟪(p₀ : E), (q₀ : E)⟫ = 0) (θ a : ℝ) :
    sphereProj ((TauCeti.greatCircle p₀ q₀ hpq θ : E) +
        a • (TauCeti.greatCircle p₀ q₀ hpq (θ + Real.pi / 2) : E)) =
      (TauCeti.greatCircle p₀ q₀ hpq (θ + Real.arctan a) : E) := by
  let γ : ℝ → E := fun φ ↦ (TauCeti.greatCircle p₀ q₀ hpq φ : E)
  have horth : ⟪γ θ, γ (θ + Real.pi / 2)⟫ = 0 := by
    rw [TauCeti.inner_greatCircle]; simp [Real.cos_neg]
  have hnorm : ‖γ θ + a • γ (θ + Real.pi / 2)‖ = Real.sqrt (1 + a ^ 2) := by
    have : ‖γ θ + a • γ (θ + Real.pi / 2)‖ ^ 2 = 1 + a ^ 2 := by
      rw [norm_add_sq_real, norm_eq_of_mem_sphere _, real_inner_smul_right, horth,
        norm_smul, Real.norm_eq_abs, norm_eq_of_mem_sphere _, mul_one, sq_abs]; ring
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 1 + a ^ 2),
      norm_nonneg (γ θ + a • γ (θ + Real.pi / 2)), Real.sqrt_nonneg (1 + a ^ 2)]
  rw [sphereProj_def, hnorm]; conv_rhs => rw [greatCircle_add_angle]
  rw [Real.cos_arctan, Real.sin_arctan, smul_add, smul_smul, inv_eq_one_div]; congr 1; congr 1; ring

/-- Exact chord length between two points on a great circle:
`‖γ α - γ β‖ = 2 * |sin ((α - β) / 2)|`. -/
theorem norm_greatCircle_sub (p₀ q₀ : sphere (0 : E) 1) (hpq : ⟪(p₀ : E), (q₀ : E)⟫ = 0)
    (α β : ℝ) :
    ‖(TauCeti.greatCircle p₀ q₀ hpq α : E) - (TauCeti.greatCircle p₀ q₀ hpq β : E)‖ =
      2 * |Real.sin ((α - β) / 2)| := by
  have : ‖(TauCeti.greatCircle p₀ q₀ hpq α : E) - (TauCeti.greatCircle p₀ q₀ hpq β : E)‖ ^ 2 =
      (2 * |Real.sin ((α - β) / 2)|) ^ 2 := by
    rw [norm_sub_sq_real, norm_eq_of_mem_sphere _, norm_eq_of_mem_sphere _,
      TauCeti.inner_greatCircle]
    have hc := Real.cos_two_mul ((α - β) / 2); have hcs := Real.cos_sq_add_sin_sq ((α - β) / 2)
    rw [show 2 * ((α - β) / 2) = α - β by ring] at hc; rw [mul_pow, sq_abs]; linarith
  nlinarith [norm_nonneg ((TauCeti.greatCircle p₀ q₀ hpq α : E) -
    (TauCeti.greatCircle p₀ q₀ hpq β : E)), abs_nonneg (Real.sin ((α - β) / 2))]

/-- Exact projected convex combination angle on a great circle whenever
`0 < 1 - w + w * cos (θ₂ - θ₁)`. -/
theorem sphereProj_convex_greatCircle_eq (p₀ q₀ : sphere (0 : E) 1)
    (hpq : ⟪(p₀ : E), (q₀ : E)⟫ = 0) {w θ₁ θ₂ : ℝ}
    (hpos : 0 < 1 - w + w * Real.cos (θ₂ - θ₁)) :
    sphereProj ((1 - w) • (TauCeti.greatCircle p₀ q₀ hpq θ₁ : E) +
        w • (TauCeti.greatCircle p₀ q₀ hpq θ₂ : E)) =
      (TauCeti.greatCircle p₀ q₀ hpq (projConvexAngle w θ₁ θ₂) : E) := by
  set c := 1 - w + w * Real.cos (θ₂ - θ₁); set s := w * Real.sin (θ₂ - θ₁)
  let γ : ℝ → E := fun φ ↦ (TauCeti.greatCircle p₀ q₀ hpq φ : E)
  have h2 := greatCircle_add_angle p₀ q₀ hpq θ₁ (θ₂ - θ₁); rw [add_sub_cancel] at h2
  have hdecomp : (1 - w) • γ θ₁ + w • γ θ₂ = c • (γ θ₁ + (s / c) • γ (θ₁ + Real.pi / 2)) := by
    rw [show γ θ₂ = _ from h2, smul_add, smul_smul, smul_smul, smul_add, smul_smul,
      mul_div_cancel₀ _ hpos.ne']; simp only [c, s]; module
  rw [hdecomp, sphereProj_smul_pos _ hpos, projConvexAngle_def]
  exact sphereProj_greatCircle_add_tan p₀ q₀ hpq θ₁ (s / c)

/-- Exact midpoint projection on a great circle: for `|θ₂ - θ₁| < π`,
`sphereProj ((1 / 2) • (γ θ₁ + γ θ₂)) = γ ((θ₁ + θ₂) / 2)`. -/
theorem sphereProj_midpoint_greatCircle_eq (p₀ q₀ : sphere (0 : E) 1)
    (hpq : ⟪(p₀ : E), (q₀ : E)⟫ = 0) {θ₁ θ₂ : ℝ} (hdiff : |θ₂ - θ₁| < Real.pi) :
    sphereProj ((1 / 2 : ℝ) • ((TauCeti.greatCircle p₀ q₀ hpq θ₁ : E) +
        (TauCeti.greatCircle p₀ q₀ hpq θ₂ : E))) =
      (TauCeti.greatCircle p₀ q₀ hpq ((θ₁ + θ₂) / 2) : E) := by
  let γ : ℝ → E := fun φ ↦ (TauCeti.greatCircle p₀ q₀ hpq φ : E)
  have hcos_pos : 0 < Real.cos ((θ₂ - θ₁) / 2) :=
    Real.cos_pos_of_mem_Ioo (by have := abs_lt.1 hdiff; constructor <;> linarith)
  have h1 := greatCircle_add_angle p₀ q₀ hpq ((θ₁ + θ₂) / 2) (-(θ₂ - θ₁) / 2)
  have h2 := greatCircle_add_angle p₀ q₀ hpq ((θ₁ + θ₂) / 2) ((θ₂ - θ₁) / 2)
  rw [show (θ₁ + θ₂) / 2 + -(θ₂ - θ₁) / 2 = θ₁ by ring] at h1
  rw [show (θ₁ + θ₂) / 2 + (θ₂ - θ₁) / 2 = θ₂ by ring] at h2
  have hmid : (1 / 2 : ℝ) • (γ θ₁ + γ θ₂) = Real.cos ((θ₂ - θ₁) / 2) • γ ((θ₁ + θ₂) / 2) := by
    rw [show γ θ₁ = _ from h1, show γ θ₂ = _ from h2,
      show -(θ₂ - θ₁) / 2 = -((θ₂ - θ₁) / 2) by ring, Real.cos_neg, Real.sin_neg]; module
  rw [hmid, sphereProj_smul_pos _ hcos_pos, sphereProj_of_norm_eq_one (norm_eq_of_mem_sphere _)]

section GreatCircleSteps

variable (p₀ q₀ : sphere (0 : E) 1) (hpq : ⟪(p₀ : E), (q₀ : E)⟫ = 0) {f : E → ℝ → E}
  (hf : ∀ φ : ℝ, |φ| < Real.pi → ∀ τ : ℝ,
    f (TauCeti.greatCircle p₀ q₀ hpq φ : E) τ =
      φ • (TauCeti.greatCircle p₀ q₀ hpq (φ + Real.pi / 2) : E))
include hf

/-- Exact great-circle polar-angle update for Projected Forward Euler (`pfeStep`) along `θ' = θ`. -/
theorem pfeStep_greatCircle_eq {θ : ℝ} (hθ : |θ| < Real.pi) (h t : ℝ) :
    pfeStep f h (TauCeti.greatCircle p₀ q₀ hpq θ : E) t =
      (TauCeti.greatCircle p₀ q₀ hpq (pfeAngle θ h) : E) := by
  rw [pfeStep_def, feStep_def, hf θ hθ t, smul_smul, pfeAngle_def]
  exact sphereProj_greatCircle_add_tan p₀ q₀ hpq θ (h * θ)

/-- Exact great-circle polar-angle update of `ptvdrk2PrimeStep` along `θ' = θ`. -/
theorem ptvdrk2PrimeStep_greatCircle_eq {θ h : ℝ} (hθ : |θ| < Real.pi)
    (hθ1 : |pfeAngle θ h| < Real.pi) (hdiff : |pfeAngle (pfeAngle θ h) h - θ| < Real.pi) (t : ℝ) :
    ptvdrk2PrimeStep f h (TauCeti.greatCircle p₀ q₀ hpq θ : E) t =
      (TauCeti.greatCircle p₀ q₀ hpq (ptvdrk2PrimeAngle θ h) : E) := by
  rw [ptvdrk2PrimeStep_def, ptvdrk2PrimeAngle_def]; dsimp only
  rw [pfeStep_greatCircle_eq p₀ q₀ hpq hf hθ h t,
    pfeStep_greatCircle_eq p₀ q₀ hpq hf hθ1 h (t + h),
    sphereProj_midpoint_greatCircle_eq p₀ q₀ hpq hdiff]

/-- Exact great-circle polar-angle update of `ptvdrk3PrimeStep` along `θ' = θ`. -/
theorem ptvdrk3PrimeStep_greatCircle_eq {θ h : ℝ} (hθ : |θ| < Real.pi)
    (hθ1 : |pfeAngle θ h| < Real.pi)
    (hpos1 : 0 < 1 - (1 / 4 : ℝ) + (1 / 4 : ℝ) * Real.cos (pfeAngle (pfeAngle θ h) h - θ))
    (hθ3 : |projConvexAngle (1 / 4) θ (pfeAngle (pfeAngle θ h) h)| < Real.pi)
    (hpos2 : 0 < 1 - (2 / 3 : ℝ) + (2 / 3 : ℝ) *
      Real.cos (pfeAngle (projConvexAngle (1 / 4) θ (pfeAngle (pfeAngle θ h) h)) h - θ)) (t : ℝ) :
    ptvdrk3PrimeStep f h (TauCeti.greatCircle p₀ q₀ hpq θ : E) t =
      (TauCeti.greatCircle p₀ q₀ hpq (ptvdrk3PrimeAngle θ h) : E) := by
  rw [ptvdrk3PrimeStep_def, ptvdrk3PrimeAngle_def]; dsimp only
  rw [pfeStep_greatCircle_eq p₀ q₀ hpq hf hθ h t,
    pfeStep_greatCircle_eq p₀ q₀ hpq hf hθ1 h (t + h)]
  have hc1 : ∀ u v : E, (1 / 4 : ℝ) • ((3 : ℝ) • u + v) = (1 - (1 / 4 : ℝ)) • u + (1 / 4 : ℝ) • v :=
    fun _ _ ↦ by module
  have hc2 : ∀ u v : E, (1 / 3 : ℝ) • (u + (2 : ℝ) • v) = (1 - (2 / 3 : ℝ)) • u + (2 / 3 : ℝ) • v :=
    fun _ _ ↦ by module
  rw [hc1, sphereProj_convex_greatCircle_eq p₀ q₀ hpq hpos1,
    pfeStep_greatCircle_eq p₀ q₀ hpq hf hθ3 h (t + h / 2), hc2,
    sphereProj_convex_greatCircle_eq p₀ q₀ hpq hpos2]

/-- Near `h = 0`, `ptvdrk3PrimeStep` coincides with `ptvdrk3PrimeAngle` on the great circle
for every `|θ₀| < π`. -/
theorem ptvdrk3PrimeStep_greatCircle_eventuallyEq {θ₀ : ℝ} (hθ₀ : |θ₀| < Real.pi) (t : ℝ) :
    (fun h : ℝ ↦ ptvdrk3PrimeStep f h (TauCeti.greatCircle p₀ q₀ hpq θ₀ : E) t) =ᶠ[nhds 0]
      (fun h : ℝ ↦ (TauCeti.greatCircle p₀ q₀ hpq (ptvdrk3PrimeAngle θ₀ h) : E)) := by
  have hden0 : (1 - (1 / 4 : ℝ) + (1 / 4 : ℝ) * Real.cos
      (θ₀ + Real.arctan (0 * θ₀) + Real.arctan (0 * (θ₀ + Real.arctan (0 * θ₀))) - θ₀)) ≠ 0 := by
    simp
  have h1 : ∀ᶠ h in nhds (0 : ℝ), |pfeAngle θ₀ h| < Real.pi :=
    ev_abs_lt (g := fun h ↦ pfeAngle θ₀ h) (by simp only [pfeAngle]; fun_prop)
      (by simpa [pfeAngle_def] using hθ₀)
  have hpos1 : ∀ᶠ h in nhds (0 : ℝ),
      0 < 1 - (1 / 4 : ℝ) + (1 / 4 : ℝ) * Real.cos (pfeAngle (pfeAngle θ₀ h) h - θ₀) :=
    ((by simp only [pfeAngle]; fun_prop : Continuous fun h ↦ 1 - (1 / 4 : ℝ) +
      (1 / 4 : ℝ) * Real.cos (pfeAngle (pfeAngle θ₀ h) h - θ₀)).tendsto 0).eventually
      (Ioi_mem_nhds (by simp [pfeAngle_def]))
  have h3 : ∀ᶠ h in nhds (0 : ℝ),
      |projConvexAngle (1 / 4) θ₀ (pfeAngle (pfeAngle θ₀ h) h)| < Real.pi :=
    (by simp only [projConvexAngle, pfeAngle]; fun_prop (disch := assumption) :
      ContinuousAt (fun h ↦ |projConvexAngle (1 / 4) θ₀ (pfeAngle (pfeAngle θ₀ h) h)|) 0).tendsto
      |>.eventually (Iio_mem_nhds (by simpa [projConvexAngle_def, pfeAngle_def] using hθ₀))
  have hpos2 : ∀ᶠ h in nhds (0 : ℝ), 0 < 1 - (2 / 3 : ℝ) + (2 / 3 : ℝ) *
      Real.cos (pfeAngle (projConvexAngle (1 / 4) θ₀ (pfeAngle (pfeAngle θ₀ h) h)) h - θ₀) :=
    (by simp only [projConvexAngle, pfeAngle]; fun_prop (disch := assumption) :
      ContinuousAt (fun h ↦ 1 - (2 / 3 : ℝ) + (2 / 3 : ℝ) *
        Real.cos (pfeAngle (projConvexAngle (1 / 4) θ₀ (pfeAngle (pfeAngle θ₀ h) h)) h - θ₀)) 0)
      |>.tendsto.eventually (Ioi_mem_nhds (by simp [projConvexAngle_def, pfeAngle_def]))
  filter_upwards [h1, hpos1, h3, hpos2] with h hh1 hp1 hh3 hp2
  exact ptvdrk3PrimeStep_greatCircle_eq p₀ q₀ hpq hf hθ₀ hh1 hp1 hh3 hp2 t

end GreatCircleSteps

/-! ### 2. Paper's Linear-Angle Algebraic Model -/

/-- Truncated cubic amplification polynomial `g(h) = 1 + h - h^3 / 3` used in the Appendix B
linear-angle model. -/
noncomputable def paperPfePoly (h : ℝ) : ℝ := 1 + h - h ^ 3 / 3
/-- Definitional unfolding of `paperPfePoly`. -/
theorem paperPfePoly_def (h : ℝ) : paperPfePoly h = 1 + h - h ^ 3 / 3 := by rfl

/-- Exact polynomial expansion of the Appendix B `PTVDRK2'` linear-angle amplification factor. -/
theorem paperPtvdrk2Prime_poly_eq (h : ℝ) :
    (1 / 2 : ℝ) * (1 + paperPfePoly h ^ 2) =
      1 + h + h ^ 2 / 2 - h ^ 3 / 3 - h ^ 4 / 3 + h ^ 6 / 18 := by rw [paperPfePoly_def]; ring

/-- Fourth-order remainder of the Appendix B `PTVDRK2'` linear-angle model. -/
theorem paperPtvdrk2Prime_poly_isBigO :
    (fun h : ℝ ↦ (1 / 2 : ℝ) * (1 + paperPfePoly h ^ 2) -
      (1 + h + h ^ 2 / 2 - h ^ 3 / 3)) =O[nhds 0] (fun h : ℝ ↦ h ^ 4) :=
  ((isBigO_refl (fun h : ℝ ↦ h ^ 4) (nhds 0)).mul
    ((by fun_prop : Continuous fun h : ℝ ↦ -(1 / 3 : ℝ) + h ^ 2 / 18).continuousAt.isBigO_one
      ℝ)).congr' (Eventually.of_forall fun h ↦ by dsimp only; rw [paperPtvdrk2Prime_poly_eq]; ring)
    (Eventually.of_forall fun _ ↦ by ring)

/-- Exact polynomial expansion of the Appendix B `PTVDRK3'` linear-angle amplification factor. -/
theorem paperPtvdrk3Prime_poly_eq (h : ℝ) :
    (1 / 3 : ℝ) * (1 + 2 * ((1 / 4 : ℝ) * (3 + paperPfePoly h ^ 2) * paperPfePoly h)) =
      1 + h + h ^ 2 / 2 - h ^ 3 / 6 - h ^ 4 / 3 - h ^ 5 / 6 +
        h ^ 6 / 18 + h ^ 7 / 18 - h ^ 9 / 162 := by rw [paperPfePoly_def]; ring

/-- Fourth-order remainder of the Appendix B `PTVDRK3'` linear-angle model. -/
theorem paperPtvdrk3Prime_poly_isBigO :
    (fun h : ℝ ↦ (1 / 3 : ℝ) * (1 + 2 * ((1 / 4 : ℝ) * (3 + paperPfePoly h ^ 2) *
      paperPfePoly h)) - (1 + h + h ^ 2 / 2 - h ^ 3 / 6)) =O[nhds 0] (fun h : ℝ ↦ h ^ 4) :=
  ((isBigO_refl (fun h : ℝ ↦ h ^ 4) (nhds 0)).mul
    ((by fun_prop : Continuous fun h : ℝ ↦ -(1 / 3 : ℝ) - h / 6 + h ^ 2 / 18 +
      h ^ 3 / 18 - h ^ 5 / 162).continuousAt.isBigO_one ℝ)).congr'
    (Eventually.of_forall fun h ↦ by dsimp only; rw [paperPtvdrk3Prime_poly_eq]; ring)
    (Eventually.of_forall fun _ ↦ by ring)

/-! ### 3. Exact Cubic Expansion and Appendix B Errata Disproofs -/

/-- Exact fourth-order Taylor expansion of `ptvdrk3PrimeAngle θ₀ h` around `h = 0`:
`ptvdrk3PrimeAngle θ₀ h = θ₀ + h θ₀ + (1/2) h^2 θ₀ + ((1/6) θ₀ - (3/8) θ₀^3) h^3 + O(h^4)`. -/
theorem ptvdrk3PrimeAngle_taylor_isBigO (θ₀ : ℝ) :
    (fun h : ℝ ↦ ptvdrk3PrimeAngle θ₀ h -
      (θ₀ + h * θ₀ + (1 / 2) * h ^ 2 * θ₀ +
        ((1 / 6) * θ₀ - (3 / 8) * θ₀ ^ 3) * h ^ 3)) =O[nhds 0] (fun h : ℝ ↦ h ^ 4) := by
  have hθ1 : (fun h : ℝ ↦ (pfeAngle θ₀ h - θ₀) -
      (θ₀ * h + 0 * h ^ 2 + (-(1 / 3) * θ₀ ^ 3) * h ^ 3)) =O[nhds 0] (fun h : ℝ ↦ h ^ 4) :=
    (arctan_comp_isBigO (u := fun h ↦ h * θ₀) (a₁ := θ₀) (a₂ := 0) (a₃ := 0)
      (by convert isBigO_zero (fun h : ℝ ↦ h ^ 4) (nhds 0) using 1; ext h; ring)).congr'
      (Eventually.of_forall fun _ ↦ by dsimp only; simp only [pfeAngle_def]; ring) EventuallyEq.rfl
  have hΔ2 : (fun h : ℝ ↦ (pfeAngle (pfeAngle θ₀ h) h - θ₀) -
      ((2 * θ₀) * h + θ₀ * h ^ 2 + (-(2 / 3) * θ₀ ^ 3) * h ^ 3)) =O[nhds 0] (fun h ↦ h ^ 4) :=
    (hθ1.add (arctan_comp_isBigO (mul_h_isBigO hθ1))).congr'
      (Eventually.of_forall fun _ ↦ by dsimp only; simp only [pfeAngle_def]; ring) EventuallyEq.rfl
  have hΔ3 : (fun h : ℝ ↦ (projConvexAngle (1 / 4) θ₀ (pfeAngle (pfeAngle θ₀ h) h) - θ₀) -
      (((1 / 2) * θ₀) * h + ((1 / 4) * θ₀) * h ^ 2 + (-(7 / 24) * θ₀ ^ 3) * h ^ 3)) =O[nhds 0]
      (fun h : ℝ ↦ h ^ 4) :=
    (projConvex_comp_isBigO (1 / 4) hΔ2).congr'
      (Eventually.of_forall fun _ ↦ by dsimp only; simp only [projConvexAngle_def]; ring)
      EventuallyEq.rfl
  have hΔ4 : (fun h : ℝ ↦
      (pfeAngle (projConvexAngle (1 / 4) θ₀ (pfeAngle (pfeAngle θ₀ h) h)) h - θ₀) -
      (((3 / 2) * θ₀) * h + ((3 / 4) * θ₀) * h ^ 2 +
        ((1 / 4) * θ₀ - (5 / 8) * θ₀ ^ 3) * h ^ 3)) =O[nhds 0] (fun h : ℝ ↦ h ^ 4) :=
    (hΔ3.add (arctan_comp_isBigO (mul_h_isBigO hΔ3))).congr'
      (Eventually.of_forall fun _ ↦ by
        dsimp only; rw [pfeAngle_def (projConvexAngle _ _ _)]; ring) EventuallyEq.rfl
  exact (projConvex_comp_isBigO (2 / 3) hΔ4).congr' (Eventually.of_forall fun _ ↦ by
    dsimp only; rw [ptvdrk3PrimeAngle_def]; dsimp only; rw [projConvexAngle_def (2 / 3)]; ring)
    EventuallyEq.rfl

/-- Appendix B `PFE` erratum disproof: at `θ = 2`, `(pfeAngle 2 h - paperPfePoly h * 2) / h^3`
tends to `-2 ≠ 0` because the paper's `(1 + h - h^3 / 3 + ...) θ^n` omits `(θ^n)^2` in the
cubic term. -/
theorem appendixB_pfe_missing_theta_cubed_erratum :
    Tendsto (fun h : ℝ ↦ (pfeAngle 2 h - paperPfePoly h * 2) / h ^ 3)
      (nhdsWithin 0 {0}ᶜ) (nhds (-2)) ∧
    ¬ ((fun h : ℝ ↦ pfeAngle 2 h - paperPfePoly h * 2) =O[nhds 0] (fun h : ℝ ↦ h ^ 4)) := by
  have hlim := tendsto_div_pow_of_isBigO_lead (g := fun h ↦ pfeAngle 2 h - paperPfePoly h * 2)
    (c := -2) (k := 3)
    ((arctan_comp_isBigO (u := fun h ↦ h * 2) (a₁ := 2) (a₂ := 0) (a₃ := 0)
      (by convert isBigO_zero (fun h : ℝ ↦ h ^ 4) (nhds 0) using 1; ext h; ring)).congr'
      (Eventually.of_forall fun _ ↦ by dsimp only; rw [pfeAngle_def, paperPfePoly_def]; ring)
      EventuallyEq.rfl)
  refine ⟨hlim, fun hO ↦ ?_⟩
  have heq : (-2 : ℝ) = 0 := tendsto_nhds_unique hlim (tendsto_div_pow_zero_of_isBigO_succ hO)
  norm_num at heq

/-- Appendix B `PTVDRK3'` cubic-coefficient erratum disproof: for the actual Table 1
`ptvdrk3PrimeStep` angle map at `θ₀ = 1`, `(ptvdrk3PrimeAngle 1 h - (1 + h + h^2 / 2)) / h^3`
tends to `-5 / 24`, refuting the paper's linear-angle cubic coefficient `-1 / 6`. -/
theorem appendixB_ptvdrk3Prime_h3_coeff_erratum :
    Tendsto (fun h : ℝ ↦ (ptvdrk3PrimeAngle 1 h - (1 + h + h ^ 2 / 2)) / h ^ 3)
      (nhdsWithin 0 {0}ᶜ) (nhds (-5 / 24)) ∧
    ¬ ((fun h : ℝ ↦ ptvdrk3PrimeAngle 1 h - (1 + h + h ^ 2 / 2 - h ^ 3 / 6)) =O[nhds 0]
        (fun h : ℝ ↦ h ^ 4)) := by
  have hlim : Tendsto (fun h : ℝ ↦ (ptvdrk3PrimeAngle 1 h - (1 + h + h ^ 2 / 2)) / h ^ 3)
      (nhdsWithin 0 {0}ᶜ) (nhds (-5 / 24)) :=
    tendsto_div_pow_of_isBigO_lead ((ptvdrk3PrimeAngle_taylor_isBigO 1).congr'
      (Eventually.of_forall fun _ ↦ by dsimp only; ring) EventuallyEq.rfl)
  refine ⟨hlim, fun hO ↦ ?_⟩
  have hlim' := tendsto_div_pow_of_isBigO_lead (g := fun h ↦ ptvdrk3PrimeAngle 1 h -
      (1 + h + h ^ 2 / 2)) (c := -1 / 6) (k := 3)
    (hO.congr' (Eventually.of_forall fun _ ↦ by dsimp only; ring) EventuallyEq.rfl)
  have heq : (-5 / 24 : ℝ) = -1 / 6 := tendsto_nhds_unique hlim hlim'
  norm_num at heq

/-! ### 4. Order Reduction of `PTVDRK3'` and Order Comparison with `SFE` / `STVDRK2` / `STVDRK3` -/

private lemma greatCircle_sub_isBigO_of_angle {p₀ q₀ : sphere (0 : E) 1}
    (hpq : ⟪(p₀ : E), (q₀ : E)⟫ = 0) {α β : ℝ → ℝ} {k : ℕ}
    (hdiff : (fun h : ℝ ↦ α h - β h) =O[nhds 0] (fun h : ℝ ↦ h ^ k)) :
    (fun h : ℝ ↦ (TauCeti.greatCircle p₀ q₀ hpq (α h) : E) -
      (TauCeti.greatCircle p₀ q₀ hpq (β h) : E)) =O[nhds 0] (fun h : ℝ ↦ h ^ k) := by
  rcases hdiff.bound with ⟨C, hC⟩; refine IsBigO.of_bound C ?_
  filter_upwards [hC] with h hCh; rw [norm_greatCircle_sub]; rw [Real.norm_eq_abs] at hCh
  have h1 := Real.abs_sin_le_abs (x := (α h - β h) / 2)
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1; linarith

private lemma greatCircle_order_of_lead {p₀ q₀ : sphere (0 : E) 1}
    (hpq : ⟪(p₀ : E), (q₀ : E)⟫ = 0) {S : ℝ → E} {α : ℝ → ℝ} (β : ℝ → ℝ) (c : ℝ) {k : ℕ}
    (hk : 1 ≤ k) (hev : S =ᶠ[nhds 0] fun h ↦ (TauCeti.greatCircle p₀ q₀ hpq (α h) : E))
    (hlead : (fun h : ℝ ↦ (α h - β h) - c * h ^ k) =O[nhds 0] (fun h : ℝ ↦ h ^ (k + 1))) :
    ((fun h ↦ S h - (TauCeti.greatCircle p₀ q₀ hpq (β h) : E)) =O[nhds 0] (fun h ↦ h ^ k)) ∧
    (c ≠ 0 → ¬ ((fun h ↦ S h - (TauCeti.greatCircle p₀ q₀ hpq (β h) : E)) =O[nhds 0]
      (fun h ↦ h ^ (k + 1)))) := by
  let γ : ℝ → E := fun φ ↦ (TauCeti.greatCircle p₀ q₀ hpq φ : E)
  constructor
  · have hk' : (fun h : ℝ ↦ α h - β h) =O[nhds 0] (fun h : ℝ ↦ h ^ k) :=
      ((hlead.trans (pow_isBigO_pow_of_le (m := k + 1) (n := k) (by omega))).add
        ((isBigO_refl _ _).const_mul_left c)).congr'
        (Eventually.of_forall fun _ ↦ by dsimp only; ring) EventuallyEq.rfl
    refine (greatCircle_sub_isBigO_of_angle hpq hk').congr' ?_ EventuallyEq.rfl
    filter_upwards [hev] with h hh; rw [hh]
  · intro hc hO
    have hO' : (fun h : ℝ ↦ γ (α h) - γ (β h)) =O[nhds 0] (fun h : ℝ ↦ h ^ (k + 1)) :=
      hO.congr' (by filter_upwards [hev] with h hh; rw [hh]) EventuallyEq.rfl
    have hdiff_lim := tendsto_div_pow_of_isBigO_lead hlead
    have hdiff_zero : Tendsto (fun h : ℝ ↦ α h - β h) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
      have hpow : Tendsto (fun h : ℝ ↦ h ^ k) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
        simpa [zero_pow (by omega : k ≠ 0)] using
          ((continuous_pow k).continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      have hmul := hdiff_lim.mul hpow; rw [mul_zero] at hmul; refine hmul.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with h hne; exact div_mul_cancel₀ _ (pow_ne_zero k hne)
    have hnorm_zero : Tendsto (fun h : ℝ ↦ ‖γ (α h) - γ (β h)‖ / |h| ^ k)
        (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
      have hdiv := (tendsto_div_pow_zero_of_isBigO_succ (isBigO_norm_left.2 hO')).abs
      rw [abs_zero] at hdiv
      exact hdiv.congr' (Eventually.of_forall fun _ ↦ by
        rw [abs_div, abs_of_nonneg (norm_nonneg _), abs_pow])
    have hsmall : ∀ᶠ h in nhdsWithin (0 : ℝ) {0}ᶜ, |α h - β h| ≤ 2 := by
      have h := hdiff_zero.abs; rw [abs_zero] at h; exact h.eventually (Iic_mem_nhds (by norm_num))
    have hlow : ∀ᶠ h in nhdsWithin (0 : ℝ) {0}ᶜ,
        (1 / 2 : ℝ) * (|α h - β h| / |h| ^ k) ≤ ‖γ (α h) - γ (β h)‖ / |h| ^ k := by
      filter_upwards [hsmall, self_mem_nhdsWithin] with h hsm hne
      rw [norm_greatCircle_sub, ← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ (pow_pos (abs_pos.2 hne) k).le
      set u := (α h - β h) / 2
      have hu1 : |u| ≤ 1 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
      have hu5 : |u| ^ 5 ≤ |u| := by
        have : |u| ^ 2 ≤ 1 := by nlinarith [abs_nonneg u]
        nlinarith [abs_nonneg u, sq_nonneg |u|, pow_nonneg (abs_nonneg u) 3]
      have hu3 : |u| ^ 3 ≤ |u| := by nlinarith [abs_nonneg u, sq_nonneg |u|]
      have hdiff_sin : |u - Real.sin u| ≤ |u| ^ 3 / 6 + |u| ^ 5 / 100 := by
        have htri := abs_sub_le (u - Real.sin u) (u ^ 3 / 6) 0
        rw [sub_zero, sub_zero, show u - Real.sin u - u ^ 3 / 6 =
          -(Real.sin u - (u - u ^ 3 / 6)) by ring, abs_neg, abs_div, abs_pow,
          abs_of_pos (by norm_num : (0 : ℝ) < 6)] at htri
        linarith [Real.sin_bound hu1]
      have habs_u : |u| = |α h - β h| / 2 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [abs_sub_abs_le_abs_sub u (Real.sin u), abs_nonneg u]
    have hle := le_of_tendsto_of_tendsto ((hdiff_lim.abs.const_mul (1 / 2 : ℝ)).congr'
      (Eventually.of_forall fun _ ↦ by rw [abs_div, abs_pow])) hnorm_zero hlow
    linarith [mul_pos (show (0 : ℝ) < 1 / 2 by norm_num) (abs_pos.2 hc)]

private lemma ptvdrk3Prime_exp_lead (θ₀ : ℝ) :
    (fun h : ℝ ↦ (ptvdrk3PrimeAngle θ₀ h - θ₀ * Real.exp h) -
      (-(3 / 8) * θ₀ ^ 3) * h ^ 3) =O[nhds 0] (fun h : ℝ ↦ h ^ 4) :=
  ((ptvdrk3PrimeAngle_taylor_isBigO θ₀).add (exp_sub_cubic_isBigO.const_mul_left (-θ₀))).congr'
    (Eventually.of_forall fun _ ↦ by dsimp only; ring) EventuallyEq.rfl

section GreatCircleOrderTheorems

variable (p₀ q₀ : sphere (0 : E) 1) (hpq : ⟪(p₀ : E), (q₀ : E)⟫ = 0) {f : E → ℝ → E}
  (hf : ∀ φ : ℝ, |φ| < Real.pi → ∀ τ : ℝ,
    f (TauCeti.greatCircle p₀ q₀ hpq φ : E) τ =
      φ • (TauCeti.greatCircle p₀ q₀ hpq (φ + Real.pi / 2) : E))
include hf

/-- On the great-circle ODE `θ' = θ`, `ptvdrk3PrimeStep` has `O(h^3)` local error (globally
second-order accurate). -/
theorem ptvdrk3PrimeStep_greatCircle_local_error_isBigO {θ₀ : ℝ} (hθ₀ : |θ₀| < Real.pi) (t : ℝ) :
    (fun h : ℝ ↦ ptvdrk3PrimeStep f h (TauCeti.greatCircle p₀ q₀ hpq θ₀ : E) t -
      (TauCeti.greatCircle p₀ q₀ hpq (θ₀ * Real.exp h) : E)) =O[nhds 0] (fun h : ℝ ↦ h ^ 3) :=
  (greatCircle_order_of_lead hpq (fun h ↦ θ₀ * Real.exp h) (-(3 / 8) * θ₀ ^ 3) (by omega : 1 ≤ 3)
    (ptvdrk3PrimeStep_greatCircle_eventuallyEq p₀ q₀ hpq hf hθ₀ t) (ptvdrk3Prime_exp_lead θ₀)).1

/-- Main Appendix B order-reduction theorem: for every `θ₀ ≠ 0` with `|θ₀| < π`, the actual
`ptvdrk3PrimeStep` on the great circle `θ' = θ` fails to have `O(h^4)` local error (it is
strictly second-order, not third-order accurate). -/
theorem ptvdrk3PrimeStep_greatCircle_not_third_order {θ₀ : ℝ} (hθ₀ : |θ₀| < Real.pi)
    (hθ₀_ne : θ₀ ≠ 0) (t : ℝ) :
    ¬ ((fun h : ℝ ↦ ptvdrk3PrimeStep f h (TauCeti.greatCircle p₀ q₀ hpq θ₀ : E) t -
        (TauCeti.greatCircle p₀ q₀ hpq (θ₀ * Real.exp h) : E)) =O[nhds 0]
      (fun h : ℝ ↦ h ^ 4)) :=
  (greatCircle_order_of_lead hpq (fun h ↦ θ₀ * Real.exp h) (-(3 / 8) * θ₀ ^ 3) (by omega : 1 ≤ 3)
    (ptvdrk3PrimeStep_greatCircle_eventuallyEq p₀ q₀ hpq hf hθ₀ t) (ptvdrk3Prime_exp_lead θ₀)).2
    (mul_ne_zero (by norm_num) (pow_ne_zero 3 hθ₀_ne))

/-- Exact local error order of `sfeStep` on the great-circle ODE `θ' = θ`: `O(h^2)` and (for
`θ₀ ≠ 0`) strictly not `O(h^3)`. -/
theorem sfeStep_greatCircle_local_error_order {θ₀ : ℝ} (hθ₀ : |θ₀| < Real.pi) (t : ℝ) :
    ((fun h : ℝ ↦ sfeStep f h (TauCeti.greatCircle p₀ q₀ hpq θ₀ : E) t -
        (TauCeti.greatCircle p₀ q₀ hpq (θ₀ * Real.exp h) : E)) =O[nhds 0] (fun h : ℝ ↦ h ^ 2)) ∧
    (θ₀ ≠ 0 → ¬ ((fun h : ℝ ↦ sfeStep f h (TauCeti.greatCircle p₀ q₀ hpq θ₀ : E) t -
      (TauCeti.greatCircle p₀ q₀ hpq (θ₀ * Real.exp h) : E)) =O[nhds 0] (fun h : ℝ ↦ h ^ 3))) := by
  have hord := greatCircle_order_of_lead hpq (fun h ↦ θ₀ * Real.exp h) (-(1 / 2) * θ₀)
    (by omega : 1 ≤ 2) (Eventually.of_forall fun h ↦ sfeStep_greatCircle_eq p₀ q₀ hpq hf hθ₀ h t)
    ((((exp_sub_cubic_isBigO.const_mul_left (-θ₀)).trans
      (pow_isBigO_pow_of_le (m := 4) (n := 3) (by omega))).add
      ((isBigO_refl _ _).const_mul_left (-(1 / 6) * θ₀))).congr'
      (Eventually.of_forall fun _ ↦ by dsimp only; ring) EventuallyEq.rfl)
  exact ⟨hord.1, fun hne ↦ hord.2 (mul_ne_zero (by norm_num) hne)⟩

/-- Exact local error order of `stvdrk2Step` on the great-circle ODE `θ' = θ`: `O(h^3)` and (for
`θ₀ ≠ 0`) strictly not `O(h^4)`. -/
theorem stvdrk2Step_greatCircle_local_error_order {θ₀ : ℝ} (hθ₀ : |θ₀| < Real.pi) (t : ℝ) :
    ((fun h : ℝ ↦ stvdrk2Step f h (TauCeti.greatCircle p₀ q₀ hpq θ₀ : E) t -
        (TauCeti.greatCircle p₀ q₀ hpq (θ₀ * Real.exp h) : E)) =O[nhds 0] (fun h : ℝ ↦ h ^ 3)) ∧
    (θ₀ ≠ 0 → ¬ ((fun h : ℝ ↦ stvdrk2Step f h (TauCeti.greatCircle p₀ q₀ hpq θ₀ : E) t -
      (TauCeti.greatCircle p₀ q₀ hpq (θ₀ * Real.exp h) : E)) =O[nhds 0] (fun h : ℝ ↦ h ^ 4))) := by
  have hord := greatCircle_order_of_lead hpq (fun h ↦ θ₀ * Real.exp h) (-(1 / 6) * θ₀)
    (by omega : 1 ≤ 3) (by
      filter_upwards [ev_abs_lt (by fun_prop : Continuous fun h ↦ (1 + h) * θ₀)
          (by simpa using hθ₀), ev_abs_lt (by fun_prop : Continuous fun h ↦ (2 * h + h ^ 2) * θ₀)
          (by simpa using Real.pi_pos)] with h hh1 hh2
      exact stvdrk2Step_greatCircle_eq p₀ q₀ hpq hf hθ₀ hh1 hh2 t)
    ((exp_sub_cubic_isBigO.const_mul_left (-θ₀)).congr'
      (Eventually.of_forall fun _ ↦ by dsimp only; ring) EventuallyEq.rfl)
  exact ⟨hord.1, fun hne ↦ hord.2 (mul_ne_zero (by norm_num) hne)⟩

/-- Third-order accuracy (`O(h^4)` local error) of `stvdrk3Step` on the great-circle ODE
`θ' = θ`, in contrast to the second-order reduction of `ptvdrk3PrimeStep`. -/
theorem stvdrk3Step_greatCircle_local_error_isBigO {θ₀ : ℝ} (hθ₀ : |θ₀| < Real.pi) (t : ℝ) :
    (fun h : ℝ ↦ stvdrk3Step f h (TauCeti.greatCircle p₀ q₀ hpq θ₀ : E) t -
      (TauCeti.greatCircle p₀ q₀ hpq (θ₀ * Real.exp h) : E)) =O[nhds 0] (fun h : ℝ ↦ h ^ 4) := by
  refine (greatCircle_sub_isBigO_of_angle hpq
    (α := fun h ↦ (1 + h + h ^ 2 / 2 + h ^ 3 / 6) * θ₀) (β := fun h ↦ θ₀ * Real.exp h)
    ((exp_sub_cubic_isBigO.const_mul_left (-θ₀)).congr'
      (Eventually.of_forall fun _ ↦ by dsimp only; ring) EventuallyEq.rfl)).congr'
      ?_ EventuallyEq.rfl
  filter_upwards [ev_abs_lt (by fun_prop : Continuous fun h ↦ (1 + h) * θ₀) (by simpa using hθ₀),
    ev_abs_lt (by fun_prop : Continuous fun h ↦ (1 + h / 2 + h ^ 2 / 4) * θ₀)
      (by simpa using hθ₀),
    ev_abs_lt (by fun_prop : Continuous fun h ↦ (2 * h + h ^ 2) * θ₀)
      (by simpa using Real.pi_pos),
    ev_abs_lt (by fun_prop : Continuous fun h ↦ (3 * h / 2 + 3 * h ^ 2 / 4 + h ^ 3 / 4) * θ₀)
      (by simpa using Real.pi_pos)] with h hh1 hh3 hhd1 hhd2
  rw [stvdrk3Step_greatCircle_eq p₀ q₀ hpq hf hθ₀ hh1 hh3 hhd1 hhd2 t]

end GreatCircleOrderTheorems

end Papers.arxiv_2410_10420
