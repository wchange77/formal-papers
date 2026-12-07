module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shingyu Leung, "A Quaternion--BCH Framework for the Local Accuracy of SIDER Interpolation",
arXiv:2606.12833 (2026-06-11), https://arxiv.org/abs/2606.12833. Original paper copyright (c) 2026
Shingyu Leung, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Papers.arxiv_2606_12833.QuaternionGeometry

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Asymptotics.Lemmas
import TauCeti.Analysis.Normed.Algebra.BCH.Local
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Algebra.Logarithm.Inverse

/-!
# Analytic Baker--Campbell--Hausdorff Form of SLERP

Formalizes Section 3 (and the diagonal first-derivative lemma of Section 6) of arXiv:2606.12833v1
(*A Quaternion--BCH Framework for the Local Accuracy of SIDER Interpolation* by Shingyu Leung),
expressing SLERP in fixed-base logarithmic coordinates via the Baker--Campbell--Hausdorff map.

## Main declarations

* `bch`: local BCH map `NormedSpace.log (NormedSpace.exp A * NormedSpace.exp B)`.
* `bchSlerp`, `bchSlerpRem`: BCH representation of SLERP and its non-affine remainder, analytic
  and $C^\infty$ at $(\lambda_0, 0, 0)$ for all $\lambda_0 \in \mathbb{R}$.
* `unitLog_inv_mul_slerp_eq_bchSlerp`, `exists_delta_unitLog_slerp_eq_bchSlerp`,
  `eventually_unitLog_inv_mul_slerp_eq_bchSlerp`: exact BCH form of SLERP.
* `isBigO_bch_sub_cubic`, `exists_cubic_bchSlerp_bound`, `isBigO_bchSlerp_sub_cubic`,
  `exists_bchSlerpRem_bound`, `isBigO_bchSlerpRem_cube`: cubic BCH expansions with uniform
  bounded-$\lambda$ estimates and vanishing quadratic term.
* `bchSlerp_affine_stability_uniform`, `isBigO_bchSlerpRem_of_isBigO`: affine stability on
  $O(|h|^m)$ inputs ($m \ge 1$).
* `bchSlerp_eq_affine_of_commute`, `bchSlerp_smul_eq_affine`: exact affine linearity for
  commuting and collinear arguments.
* `hasFDerivAt_bchSlerp_diag`, `hasFDerivAt_bchSlerpRem_diag_zero`,
  `eventually_hasFDerivAt_bchSlerpRem_diag_zero`: vanishing diagonal first derivative of
  `bchSlerpRem`.

## Source correspondence

Corresponds to Section 3 (and Section 6 diagonal derivative) of
`leu26_BCH_NoFormat.tex` (arXiv:2606.12833v1):
* `\label{lem:bch_slerp}`, `\label{eq:S_lambda_BCH}`: `bch`, `bchSlerp`,
  `unitLog_inv_mul_slerp_eq_bchSlerp`, `exists_delta_unitLog_slerp_eq_bchSlerp`,
  `eventually_unitLog_inv_mul_slerp_eq_bchSlerp`.
* `\label{lem:cubic_bch}`, `\label{eq:cubic_bch}`: `isBigO_bch_sub_cubic`,
  `exists_cubic_bchSlerp_bound`, `isBigO_bchSlerp_sub_cubic`, `exists_bchSlerpRem_bound`,
  `isBigO_bchSlerpRem_cube`.
* `\label{lem:q_affine_stability}`: `bchSlerp_affine_stability_uniform`,
  `isBigO_bchSlerpRem_of_isBigO`.
* Collinear exactness (lines 768--778): `bchSlerp_eq_affine_of_commute`,
  `bchSlerpRem_eq_zero_of_commute`, `bchSlerp_smul_eq_affine`.
* Diagonal first-derivative vanishing (lines 1240--1270): `hasFDerivAt_bchSlerp_diag`,
  `hasFDerivAt_bchSlerpRem_diag_zero`, `eventually_hasFDerivAt_bchSlerpRem_diag_zero`.
-/

@[expose] public section

open Filter Topology
open scoped Asymptotics ContDiff Nat Quaternion

namespace Papers.arxiv_2606_12833

/-! ### 1. Exponential/Logarithm Ball Identities and the Local BCH Map -/

private lemma one_lt_pi : (1 : ℝ) < Real.pi :=
  lt_of_lt_of_le (by norm_num) Real.two_le_pi

private lemma norm_exp_sub_one_le_real_exp_sub_one (x : ℍ) :
    ‖NormedSpace.exp x - 1‖ ≤ Real.exp ‖x‖ - 1 := by
  let +nondep : NormedAlgebra ℚ ℍ := .restrictScalars ℚ ℝ ℍ
  have hexp_sum := NormedSpace.expSeries_summable' (𝕂 := ℝ) x
  have hreal_sum : Summable fun n : ℕ ↦ ((n ! : ℝ)⁻¹) * ‖x‖ ^ n :=
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ‖x‖).summable
  have h1 : NormedSpace.exp x - 1 = ∑' n : ℕ, (((n + 1)! : ℝ)⁻¹) • x ^ (n + 1) := by
    rw [congrFun (NormedSpace.exp_eq_tsum ℝ) x, hexp_sum.tsum_eq_zero_add]; simp
  have h2 : Real.exp ‖x‖ - 1 = ∑' n : ℕ, (((n + 1)! : ℝ)⁻¹) * ‖x‖ ^ (n + 1) := by
    rw [Real.exp_eq_exp_ℝ, ← (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ‖x‖).tsum_eq]
    simp only [smul_eq_mul]; rw [hreal_sum.tsum_eq_zero_add]; simp
  rw [h1, h2]
  have hs1 := (summable_nat_add_iff 1).mpr hexp_sum
  have hs2 := (summable_nat_add_iff 1).mpr hreal_sum
  refine (norm_tsum_le_tsum_norm hs1.norm).trans (hs1.norm.tsum_le_tsum (fun n ↦ ?_) hs2)
  rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_pow]

private lemma norm_exp_mul_exp_sub_one_le (A B : ℍ) :
    ‖NormedSpace.exp A * NormedSpace.exp B - 1‖ ≤ Real.exp (‖A‖ + ‖B‖) - 1 := by
  let +nondep : NormedAlgebra ℚ ℍ := .restrictScalars ℚ ℝ ℍ
  have hsplit : NormedSpace.exp A * NormedSpace.exp B - 1 =
      (NormedSpace.exp A - 1) * NormedSpace.exp B + (NormedSpace.exp B - 1) := by
    rw [sub_mul, one_mul, sub_add_sub_cancel]
  have hA := norm_exp_sub_one_le_real_exp_sub_one A
  have hB := norm_exp_sub_one_le_real_exp_sub_one B
  have hnB : ‖NormedSpace.exp B‖ ≤ Real.exp ‖B‖ := TauCeti.norm_exp_le_exp_norm (by norm_num) B
  calc ‖NormedSpace.exp A * NormedSpace.exp B - 1‖
      ≤ ‖NormedSpace.exp A - 1‖ * ‖NormedSpace.exp B‖ + ‖NormedSpace.exp B - 1‖ := by
        rw [hsplit, ← norm_mul]; exact norm_add_le _ _
    _ ≤ (Real.exp ‖A‖ - 1) * Real.exp ‖B‖ + (Real.exp ‖B‖ - 1) := by
        gcongr; exact sub_nonneg.mpr (Real.one_le_exp (norm_nonneg A))
    _ = Real.exp (‖A‖ + ‖B‖) - 1 := by rw [Real.exp_add]; ring

private lemma norm_exp_mul_exp_sub_one_le_of_re_eq_zero {A B : ℍ} (hA : A.re = 0) (hB : B.re = 0) :
    ‖NormedSpace.exp A * NormedSpace.exp B - 1‖ ≤ ‖A‖ + ‖B‖ := by
  have hsplit : NormedSpace.exp A * NormedSpace.exp B - 1 =
      (NormedSpace.exp A - 1) * NormedSpace.exp B + (NormedSpace.exp B - 1) := by
    rw [sub_mul, one_mul, sub_add_sub_cancel]
  have hnB : ‖NormedSpace.exp B‖ = 1 := by simp [Quaternion.norm_exp, hB]
  calc ‖NormedSpace.exp A * NormedSpace.exp B - 1‖
      ≤ ‖NormedSpace.exp A - 1‖ * ‖NormedSpace.exp B‖ + ‖NormedSpace.exp B - 1‖ := by
        rw [hsplit, ← norm_mul]; exact norm_add_le _ _
    _ ≤ ‖A‖ + ‖B‖ := by
        rw [hnB, mul_one]; exact add_le_add (norm_exp_sub_one_le hA) (norm_exp_sub_one_le hB)

private lemma ne_neg_one_of_norm_sub_one_lt_one {q : ℍ} (hball : ‖q - 1‖ < 1) : q ≠ -1 := by
  intro hneg; rw [hneg] at hball
  have h2 : ‖(-1 : ℍ) - 1‖ = 2 := by
    have heq : (-1 : ℍ) - 1 = ((-2 : ℝ) : ℍ) := by norm_cast
    rw [heq, Quaternion.norm_coe]; norm_num
  linarith

private lemma norm_unitLog_le_of_norm_sub_one_lt_one {q : ℍ} (hq : ‖q‖ = 1) (hball : ‖q - 1‖ < 1) :
    ‖unitLog q‖ ≤ (Real.pi / 2) * ‖q - 1‖ := by
  have hne := ne_neg_one_of_norm_sub_one_lt_one hball
  set Z := unitLog q
  have hθ_le : ‖Z‖ ≤ Real.pi := by rw [norm_unitLog_eq_arccos hq hne]; exact Real.arccos_le_pi _
  have hpi : 0 < Real.pi := Real.pi_pos
  have hchord : ‖q - 1‖ = 2 * Real.sin (‖Z‖ / 2) := by
    rw [← exp_unitLog_of_norm_eq_one hq hne, norm_exp_sub_one_eq (re_unitLog q),
      abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith))]
  have hsin := Real.mul_le_sin (by positivity : (0 : ℝ) ≤ ‖Z‖ / 2) (by linarith)
  have hmul := mul_le_mul_of_nonneg_left hsin hpi.le
  have hcancel : Real.pi * (2 / Real.pi * (‖Z‖ / 2)) = ‖Z‖ := by field_simp [hpi.ne']
  rw [hchord]; linarith

private lemma exp_log_of_norm_sub_one_lt_one {q : ℍ} (hq : ‖q - 1‖ < 1) :
    NormedSpace.exp (NormedSpace.log q) = q := by
  let +nondep : NormedAlgebra ℚ ℍ := .restrictScalars ℚ ℝ ℍ
  have hana_lhs : AnalyticOnNhd ℝ (fun x : ℍ ↦ NormedSpace.exp (NormedSpace.log x))
      (Metric.ball (1 : ℍ) 1) := fun w hw ↦ by
    have hw' : w ∈ Metric.eball (1 : ℍ) 1 := by
      rw [Metric.mem_eball, edist_dist, ENNReal.ofReal_lt_one]; simpa [Metric.mem_ball] using hw
    exact (NormedSpace.exp_analytic (NormedSpace.log w)).comp
      ((NormedSpace.log_hasFPowerSeriesOnBall ℝ ℍ).analyticAt_of_mem hw')
  exact hana_lhs.eqOn_of_preconnected_of_eventuallyEq (fun _ _ ↦ analyticAt_id)
    (convex_ball (1 : ℍ) 1).isPreconnected (Metric.mem_ball_self zero_lt_one)
    (NormedSpace.eventually_exp_log ℍ) (by simpa [Metric.mem_ball, dist_eq_norm] using hq)

private lemma log_exp_of_norm_lt {x : ℍ} (hx : ‖x‖ < Real.log 2) :
    NormedSpace.log (NormedSpace.exp x) = x := by
  let +nondep : NormedAlgebra ℚ ℍ := .restrictScalars ℚ ℝ ℍ
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hana_lhs : AnalyticOnNhd ℝ (fun z : ℍ ↦ NormedSpace.log (NormedSpace.exp z))
      (Metric.ball (0 : ℍ) (Real.log 2)) := fun w hw ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hw
    have hw_exp : ‖NormedSpace.exp w - 1‖ < 1 := by
      have hle := norm_exp_sub_one_le_real_exp_sub_one w
      have hexp_lt : Real.exp ‖w‖ < 2 :=
        (Real.exp_lt_exp.mpr hw).trans_eq (Real.exp_log (by norm_num))
      linarith
    have hw' : NormedSpace.exp w ∈ Metric.eball (1 : ℍ) 1 := by
      rw [Metric.mem_eball, edist_dist, dist_eq_norm, ENNReal.ofReal_lt_one]; exact hw_exp
    exact ((NormedSpace.log_hasFPowerSeriesOnBall ℝ ℍ).analyticAt_of_mem hw').comp
      (NormedSpace.exp_analytic w)
  exact hana_lhs.eqOn_of_preconnected_of_eventuallyEq (fun _ _ ↦ analyticAt_id)
    (convex_ball (0 : ℍ) (Real.log 2)).isPreconnected (Metric.mem_ball_self hlog2)
    (NormedSpace.eventually_log_exp ℍ) (by simpa [Metric.mem_ball, dist_zero_right] using hx)

private lemma log_exp_of_re_eq_zero {x : ℍ} (hre : x.re = 0) (hnorm : ‖x‖ < Real.pi)
    (hball : ‖NormedSpace.exp x - 1‖ < 1) : NormedSpace.log (NormedSpace.exp x) = x := by
  rw [← unitLog_eq_log_of_norm_sub_one_lt_one (by simp [Quaternion.norm_exp, hre]) hball]
  exact unitLog_exp_of_re_eq_zero hre hnorm

/-- The local Baker--Campbell--Hausdorff map on quaternions:
$\mathrm{BCH}(A, B) = \log(\exp A \, \exp B)$. -/
noncomputable def bch (A B : ℍ) : ℍ :=
  NormedSpace.log (NormedSpace.exp A * NormedSpace.exp B)

/-- Definitional unfolding of `bch`. -/
theorem bch_def (A B : ℍ) : bch A B = NormedSpace.log (NormedSpace.exp A * NormedSpace.exp B) := rfl

/-- At `(0, 0)`, `bch 0 0 = 0`. -/
@[simp, grind =]
theorem bch_zero_zero : bch 0 0 = 0 := by simp [bch_def]

/-- Left identity of `bch`: `bch 0 B = B` for `‖B‖ < Real.log 2`. -/
theorem bch_zero_left {B : ℍ} (hB : ‖B‖ < Real.log 2) : bch 0 B = B := by
  rw [bch_def, NormedSpace.exp_zero, one_mul]; exact log_exp_of_norm_lt hB

/-- Left identity of `bch` on pure imaginary quaternions with `‖B‖ < 1`. -/
theorem bch_zero_left_of_re_eq_zero {B : ℍ} (hre : B.re = 0) (hnorm : ‖B‖ < 1) : bch 0 B = B := by
  rw [bch_def, NormedSpace.exp_zero, one_mul]
  exact log_exp_of_re_eq_zero hre (lt_trans hnorm one_lt_pi)
    (lt_of_le_of_lt (norm_exp_sub_one_le hre) hnorm)

/-- Near `0`, `bch 0 B = B`. -/
theorem eventually_bch_zero_left : ∀ᶠ B in 𝓝 (0 : ℍ), bch 0 B = B := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [Metric.ball_mem_nhds (0 : ℍ) hlog2] with B hB
  exact bch_zero_left (by simpa [Metric.mem_ball, dist_zero_right] using hB)

/-- Right identity of `bch`: `bch A 0 = A` for `‖A‖ < Real.log 2`. -/
theorem bch_zero_right {A : ℍ} (hA : ‖A‖ < Real.log 2) : bch A 0 = A := by
  rw [bch_def, NormedSpace.exp_zero, mul_one]; exact log_exp_of_norm_lt hA

/-- Right identity of `bch` on pure imaginary quaternions with `‖A‖ < 1`. -/
theorem bch_zero_right_of_re_eq_zero {A : ℍ} (hre : A.re = 0) (hnorm : ‖A‖ < 1) : bch A 0 = A := by
  rw [bch_def, NormedSpace.exp_zero, mul_one]
  exact log_exp_of_re_eq_zero hre (lt_trans hnorm one_lt_pi)
    (lt_of_le_of_lt (norm_exp_sub_one_le hre) hnorm)

/-- Near `0`, `bch A 0 = A`. -/
theorem eventually_bch_zero_right : ∀ᶠ A in 𝓝 (0 : ℍ), bch A 0 = A := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [Metric.ball_mem_nhds (0 : ℍ) hlog2] with A hA
  exact bch_zero_right (by simpa [Metric.mem_ball, dist_zero_right] using hA)

/-- Cancellation of opposites in `bch`: `bch (-A) A = 0` unconditionally. -/
@[simp, grind =]
theorem bch_neg_self (A : ℍ) : bch (-A) A = 0 := by
  let +nondep : NormedAlgebra ℚ ℍ := .restrictScalars ℚ ℝ ℍ
  rw [bch_def, ← NormedSpace.exp_add_of_commute (Commute.refl A).neg_left, neg_add_cancel,
    NormedSpace.exp_zero, NormedSpace.log_one]

/-- Cancellation of opposites in `bch`: `bch A (-A) = 0` unconditionally. -/
@[simp, grind =]
theorem bch_self_neg (A : ℍ) : bch A (-A) = 0 := by
  let +nondep : NormedAlgebra ℚ ℍ := .restrictScalars ℚ ℝ ℍ
  rw [bch_def, ← NormedSpace.exp_add_of_commute (Commute.refl A).neg_right, add_neg_cancel,
    NormedSpace.exp_zero, NormedSpace.log_one]

/-- Pure-imaginary closure of `bch`: if `A, B` are pure imaginary and `‖exp A * exp B - 1‖ < 1`,
then `bch A B` is pure imaginary. -/
theorem re_bch_eq_zero {A B : ℍ} (hA : A.re = 0) (hB : B.re = 0)
    (hball : ‖NormedSpace.exp A * NormedSpace.exp B - 1‖ < 1) : (bch A B).re = 0 :=
  re_log_eq_zero_of_norm_eq_one (by simp [Quaternion.norm_exp, hA, hB]) hball

/-- The local BCH map `(A, B) ↦ bch A B` is real-analytic at `(0, 0)`. -/
theorem analyticAt_bch : AnalyticAt ℝ (fun p : ℍ × ℍ ↦ bch p.1 p.2) (0, 0) := by
  let +nondep : NormedAlgebra ℚ ℍ := .restrictScalars ℚ ℝ ℍ
  simpa [bch_def] using NormedSpace.analyticAt_localBCH_representative ℝ (A := ℍ)

/-- The local BCH map `(A, B) ↦ bch A B` is $C^n$ at `(0, 0)`. -/
theorem contDiffAt_bch {n : ℕ∞ω} : ContDiffAt ℝ n (fun p : ℍ × ℍ ↦ bch p.1 p.2) (0, 0) :=
  analyticAt_bch.contDiffAt.of_le le_top

/-- On commuting quaternions with `‖A + B‖ < Real.log 2`, `bch A B = A + B`. -/
theorem bch_commute_eq_add {A B : ℍ} (hcomm : Commute A B) (hnorm : ‖A + B‖ < Real.log 2) :
    bch A B = A + B := by
  let +nondep : NormedAlgebra ℚ ℍ := .restrictScalars ℚ ℝ ℍ
  rw [bch_def, ← NormedSpace.exp_add_of_commute hcomm]; exact log_exp_of_norm_lt hnorm

/-- On pure imaginary commuting quaternions with `‖A + B‖ < 1`, `bch A B = A + B`. -/
theorem bch_commute_eq_add_of_re_eq_zero {A B : ℍ} (hcomm : Commute A B)
    (hA : A.re = 0) (hB : B.re = 0) (hnorm : ‖A + B‖ < 1) : bch A B = A + B := by
  let +nondep : NormedAlgebra ℚ ℍ := .restrictScalars ℚ ℝ ℍ
  have hre : (A + B).re = 0 := by simp [hA, hB]
  rw [bch_def, ← NormedSpace.exp_add_of_commute hcomm]
  exact log_exp_of_re_eq_zero hre (lt_trans hnorm one_lt_pi)
    (lt_of_le_of_lt (norm_exp_sub_one_le hre) hnorm)

/-- Near `(0, 0)`, commuting quaternions satisfy `bch p.1 p.2 = p.1 + p.2`. -/
theorem eventually_bch_commute_eq_add :
    ∀ᶠ p in 𝓝 ((0, 0) : ℍ × ℍ), Commute p.1 p.2 → bch p.1 p.2 = p.1 + p.2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : ∀ᶠ p : ℍ × ℍ in 𝓝 (0, 0), ‖p.1‖ < Real.log 2 / 2 :=
    continuous_fst.continuousAt.norm.eventually_lt continuousAt_const
      (by simpa using half_pos hlog2)
  have h2 : ∀ᶠ p : ℍ × ℍ in 𝓝 (0, 0), ‖p.2‖ < Real.log 2 / 2 :=
    continuous_snd.continuousAt.norm.eventually_lt continuousAt_const
      (by simpa using half_pos hlog2)
  filter_upwards [h1, h2] with p hp1 hp2 hcomm
  exact bch_commute_eq_add hcomm (lt_of_le_of_lt (norm_add_le _ _) (by linarith))

/-! ### 2. The SLERP BCH Map `bchSlerp` and Its Non-Affine Remainder -/

/-- The BCH form of SLERP in fixed-base logarithmic coordinates:
$\mathcal{S}_\lambda(X, Y) = \mathrm{BCH}(X, \lambda \, \mathrm{BCH}(-X, Y))$. -/
noncomputable def bchSlerp (lam : ℝ) (X Y : ℍ) : ℍ := bch X (lam • bch (-X) Y)

/-- Definitional unfolding of `bchSlerp`. -/
theorem bchSlerp_def (lam : ℝ) (X Y : ℍ) : bchSlerp lam X Y = bch X (lam • bch (-X) Y) := rfl

/-- At `lam = 0`, `bchSlerp 0 X Y = X` for `‖X‖ < Real.log 2`. -/
theorem bchSlerp_zero_lam {X : ℍ} (hX : ‖X‖ < Real.log 2) (Y : ℍ) : bchSlerp 0 X Y = X := by
  rw [bchSlerp_def, zero_smul]; exact bch_zero_right hX

/-- Near `X = 0`, `bchSlerp 0 X Y = X` for all `Y`. -/
theorem eventually_bchSlerp_zero_lam : ∀ᶠ X in 𝓝 (0 : ℍ), ∀ Y : ℍ, bchSlerp 0 X Y = X := by
  filter_upwards [eventually_bch_zero_right] with X hX Y; rw [bchSlerp_def, zero_smul]; exact hX

/-- At `lam = 1`, `bchSlerp 1 X Y = Y` whenever `‖X‖ + ‖Y‖ < Real.log 2`. -/
theorem bchSlerp_one_lam {X Y : ℍ} (hXY : ‖X‖ + ‖Y‖ < Real.log 2) : bchSlerp 1 X Y = Y := by
  let +nondep : NormedAlgebra ℚ ℍ := .restrictScalars ℚ ℝ ℍ
  have hexp_ball : ‖NormedSpace.exp (-X) * NormedSpace.exp Y - 1‖ < 1 := by
    have hle := norm_exp_mul_exp_sub_one_le (-X) Y; rw [norm_neg] at hle
    have hexp_lt : Real.exp (‖X‖ + ‖Y‖) < 2 :=
      (Real.exp_lt_exp.mpr hXY).trans_eq (Real.exp_log (by norm_num))
    linarith
  have hY : ‖Y‖ < Real.log 2 := lt_of_le_of_lt (le_add_of_nonneg_left (norm_nonneg X)) hXY
  rw [bchSlerp_def, one_smul, bch_def, bch_def (A := -X),
    exp_log_of_norm_sub_one_lt_one hexp_ball, ← mul_assoc,
    ← NormedSpace.exp_add_of_commute (Commute.refl X).neg_right, add_neg_cancel,
    NormedSpace.exp_zero, one_mul]
  exact log_exp_of_norm_lt hY

/-- Near `(0, 0)`, `bchSlerp 1 X Y = Y`. -/
theorem eventually_bchSlerp_one_lam :
    ∀ᶠ p in 𝓝 ((0, 0) : ℍ × ℍ), bchSlerp 1 p.1 p.2 = p.2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : ∀ᶠ p : ℍ × ℍ in 𝓝 (0, 0), ‖p.1‖ < Real.log 2 / 2 :=
    continuous_fst.continuousAt.norm.eventually_lt continuousAt_const
      (by simpa using half_pos hlog2)
  have h2 : ∀ᶠ p : ℍ × ℍ in 𝓝 (0, 0), ‖p.2‖ < Real.log 2 / 2 :=
    continuous_snd.continuousAt.norm.eventually_lt continuousAt_const
      (by simpa using half_pos hlog2)
  filter_upwards [h1, h2] with p hp1 hp2; exact bchSlerp_one_lam (by linarith)

/-- On identical endpoints `Y = X` with `‖X‖ < Real.log 2`, `bchSlerp lam X X = X`. -/
theorem bchSlerp_self {X : ℍ} (hX : ‖X‖ < Real.log 2) (lam : ℝ) : bchSlerp lam X X = X := by
  rw [bchSlerp_def, bch_neg_self, smul_zero]; exact bch_zero_right hX

/-- Near `X = 0`, `bchSlerp lam X X = X` for all `lam : ℝ`. -/
theorem eventually_bchSlerp_self : ∀ᶠ X in 𝓝 (0 : ℍ), ∀ lam : ℝ, bchSlerp lam X X = X := by
  filter_upwards [eventually_bch_zero_right] with X hX lam
  rw [bchSlerp_def, bch_neg_self, smul_zero]; exact hX

/-- Joint analyticity of `(lam, X, Y) ↦ bchSlerp lam X Y` at `(lam₀, 0, 0)` for every
`lam₀ : ℝ`. -/
theorem analyticAt_bchSlerp (lam₀ : ℝ) :
    AnalyticAt ℝ (fun q : ℝ × ℍ × ℍ ↦ bchSlerp q.1 q.2.1 q.2.2) (lam₀, 0, 0) := by
  have hneg : AnalyticAt ℝ (fun q : ℝ × ℍ × ℍ ↦ (-q.2.1, q.2.2)) (lam₀, 0, 0) :=
    (analyticAt_fst.comp analyticAt_snd).neg.prod (analyticAt_snd.comp analyticAt_snd)
  have hinner := analyticAt_bch.comp_of_eq hneg (by simp)
  have hpair : AnalyticAt ℝ (fun q : ℝ × ℍ × ℍ ↦ (q.2.1, q.1 • bch (-q.2.1) q.2.2))
      (lam₀, 0, 0) :=
    (analyticAt_fst.comp analyticAt_snd).prod (analyticAt_fst.smul hinner)
  simpa only [bchSlerp_def, Function.comp_def] using analyticAt_bch.comp_of_eq hpair (by simp)

/-- Joint $C^n$ smoothness of `(lam, X, Y) ↦ bchSlerp lam X Y` at `(lam₀, 0, 0)` for every
`lam₀ : ℝ`. -/
theorem contDiffAt_bchSlerp (lam₀ : ℝ) {n : ℕ∞ω} :
    ContDiffAt ℝ n (fun q : ℝ × ℍ × ℍ ↦ bchSlerp q.1 q.2.1 q.2.2) (lam₀, 0, 0) :=
  (analyticAt_bchSlerp lam₀).contDiffAt.of_le le_top

/-- The non-affine remainder of `bchSlerp`:
$\mathcal{S}_\lambda(X, Y) - ((1 - \lambda) X + \lambda Y)$. -/
noncomputable def bchSlerpRem (lam : ℝ) (X Y : ℍ) : ℍ :=
  bchSlerp lam X Y - ((1 - lam) • X + lam • Y)

/-- Definitional unfolding of `bchSlerpRem`. -/
theorem bchSlerpRem_def (lam : ℝ) (X Y : ℍ) :
    bchSlerpRem lam X Y = bchSlerp lam X Y - ((1 - lam) • X + lam • Y) := rfl

/-- Joint analyticity of `(lam, X, Y) ↦ bchSlerpRem lam X Y` at `(lam₀, 0, 0)` for every
`lam₀ : ℝ`. -/
theorem analyticAt_bchSlerpRem (lam₀ : ℝ) :
    AnalyticAt ℝ (fun q : ℝ × ℍ × ℍ ↦ bchSlerpRem q.1 q.2.1 q.2.2) (lam₀, 0, 0) := by
  have hlin : AnalyticAt ℝ (fun q : ℝ × ℍ × ℍ ↦ (1 - q.1) • q.2.1 + q.1 • q.2.2) (lam₀, 0, 0) :=
    ((analyticAt_const.sub analyticAt_fst).smul (analyticAt_fst.comp analyticAt_snd)).add
      (analyticAt_fst.smul (analyticAt_snd.comp analyticAt_snd))
  exact (analyticAt_bchSlerp lam₀).fun_sub hlin

/-- Joint $C^n$ smoothness of `(lam, X, Y) ↦ bchSlerpRem lam X Y` at `(lam₀, 0, 0)` for every
`lam₀ : ℝ`. -/
theorem contDiffAt_bchSlerpRem (lam₀ : ℝ) {n : ℕ∞ω} :
    ContDiffAt ℝ n (fun q : ℝ × ℍ × ℍ ↦ bchSlerpRem q.1 q.2.1 q.2.2) (lam₀, 0, 0) :=
  (analyticAt_bchSlerpRem lam₀).contDiffAt.of_le le_top

/-- At `lam = 0`, `bchSlerpRem 0 X Y = 0` for `‖X‖ < Real.log 2`. -/
theorem bchSlerpRem_zero_lam {X : ℍ} (hX : ‖X‖ < Real.log 2) (Y : ℍ) :
    bchSlerpRem 0 X Y = 0 := by rw [bchSlerpRem_def, bchSlerp_zero_lam hX Y]; simp

/-- At `lam = 1`, `bchSlerpRem 1 X Y = 0` for `‖X‖ + ‖Y‖ < Real.log 2`. -/
theorem bchSlerpRem_one_lam {X Y : ℍ} (hXY : ‖X‖ + ‖Y‖ < Real.log 2) :
    bchSlerpRem 1 X Y = 0 := by rw [bchSlerpRem_def, bchSlerp_one_lam hXY]; simp

/-- On identical endpoints `Y = X` with `‖X‖ < Real.log 2`, `bchSlerpRem lam X X = 0`. -/
theorem bchSlerpRem_self {X : ℍ} (hX : ‖X‖ < Real.log 2) (lam : ℝ) :
    bchSlerpRem lam X X = 0 := by
  rw [bchSlerpRem_def, bchSlerp_self hX lam, ← add_smul, sub_add_cancel, one_smul, sub_self]

/-! ### 3. Exact BCH Representation of SLERP -/

private lemma inv_exp_mul_exp_eq_exp_neg (X Y : ℍ) :
    (NormedSpace.exp X)⁻¹ * NormedSpace.exp Y = NormedSpace.exp (-X) * NormedSpace.exp Y := by
  let +nondep : NormedAlgebra ℚ ℍ := .restrictScalars ℚ ℝ ℍ; rw [NormedSpace.exp_neg]

/-- Exact BCH representation of SLERP on the local logarithm branch: whenever both intermediate
products lie in the open unit ball around `1`,
$\mathrm{unitLog}(q_\theta^{-1} \mathrm{SLERP}(q_\theta \exp X, q_\theta \exp Y, \lambda)) =
\mathcal{S}_\lambda(X, Y)$. -/
theorem unitLog_inv_mul_slerp_eq_bchSlerp {qθ X Y : ℍ} {lam : ℝ} (hqθ : ‖qθ‖ = 1)
    (hX : X.re = 0) (hY : Y.re = 0)
    (h1 : ‖NormedSpace.exp (-X) * NormedSpace.exp Y - 1‖ < 1)
    (h2 : ‖NormedSpace.exp X * NormedSpace.exp (lam • bch (-X) Y) - 1‖ < 1) :
    unitLog (qθ⁻¹ * slerp (qθ * NormedSpace.exp X) (qθ * NormedSpace.exp Y) lam) =
      bchSlerp lam X Y := by
  have hq0 : qθ ≠ 0 := by intro h; rw [h, norm_zero] at hqθ; exact zero_ne_one hqθ
  have hnorm1 : ‖NormedSpace.exp (-X) * NormedSpace.exp Y‖ = 1 := by
    simp [Quaternion.norm_exp, hX, hY]
  have hZ_eq : unitLog (NormedSpace.exp (-X) * NormedSpace.exp Y) = bch (-X) Y :=
    unitLog_eq_log_of_norm_sub_one_lt_one hnorm1 h1
  have hZ_re : (bch (-X) Y).re = 0 := by rw [← hZ_eq]; exact re_unitLog _
  have hslerp_eq : qθ⁻¹ * slerp (qθ * NormedSpace.exp X) (qθ * NormedSpace.exp Y) lam =
      NormedSpace.exp X * NormedSpace.exp (lam • bch (-X) Y) := by
    rw [slerp_left_mul hqθ, inv_mul_cancel_left₀ hq0, slerp_def, inv_exp_mul_exp_eq_exp_neg, hZ_eq]
  have hnorm2 : ‖NormedSpace.exp X * NormedSpace.exp (lam • bch (-X) Y)‖ = 1 := by
    simp [Quaternion.norm_exp, hX, hZ_re]
  rw [hslerp_eq, unitLog_eq_log_of_norm_sub_one_lt_one hnorm2 h2, bchSlerp_def, bch_def (A := X)]

/-- Uniform small-ball version of the BCH representation of SLERP: for every `M ≥ 0`, there is
`δ > 0` such that for all `|lam| ≤ M`, unit `qθ`, and pure imaginary `X, Y` with `‖X‖, ‖Y‖ < δ`,
left-trivialized SLERP agrees with `bchSlerp lam X Y` and satisfies `(bchSlerp lam X Y).re = 0`,
`exp (bchSlerp lam X Y) = qθ⁻¹ * slerp ...`, `‖exp (bchSlerp lam X Y) - 1‖ < 1`, and
`‖bchSlerp lam X Y‖ < π`. -/
theorem exists_delta_unitLog_slerp_eq_bchSlerp {M : ℝ} (hM : 0 ≤ M) :
    ∃ δ > 0, ∀ lam : ℝ, |lam| ≤ M → ∀ qθ X Y : ℍ, ‖qθ‖ = 1 → X.re = 0 → Y.re = 0 →
      ‖X‖ < δ → ‖Y‖ < δ →
      unitLog (qθ⁻¹ * slerp (qθ * NormedSpace.exp X) (qθ * NormedSpace.exp Y) lam) =
        bchSlerp lam X Y ∧ (bchSlerp lam X Y).re = 0 ∧
      NormedSpace.exp (bchSlerp lam X Y) =
        qθ⁻¹ * slerp (qθ * NormedSpace.exp X) (qθ * NormedSpace.exp Y) lam ∧
      ‖NormedSpace.exp (bchSlerp lam X Y) - 1‖ < 1 ∧ ‖bchSlerp lam X Y‖ < Real.pi := by
  refine ⟨1 / (8 * (1 + M)), by positivity, fun lam hlam qθ X Y hqθ hX hY hXn hYn ↦ ?_⟩
  have h1 : ‖NormedSpace.exp (-X) * NormedSpace.exp Y - 1‖ < 1 / 4 := by
    have hle := norm_exp_mul_exp_sub_one_le_of_re_eq_zero (A := -X) (B := Y) (by simp [hX]) hY
    rw [norm_neg] at hle
    have hbound : 2 * (1 / (8 * (1 + M))) ≤ 1 / 4 := by
      rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have h1_lt : ‖NormedSpace.exp (-X) * NormedSpace.exp Y - 1‖ < 1 := by linarith
  have hnorm1 : ‖NormedSpace.exp (-X) * NormedSpace.exp Y‖ = 1 := by
    simp [Quaternion.norm_exp, hX, hY]
  have hZ_eq : unitLog (NormedSpace.exp (-X) * NormedSpace.exp Y) = bch (-X) Y :=
    unitLog_eq_log_of_norm_sub_one_lt_one hnorm1 h1_lt
  have hZ_re : (bch (-X) Y).re = 0 := by rw [← hZ_eq]; exact re_unitLog _
  have hZ_norm : ‖bch (-X) Y‖ < 1 / (2 * (1 + M)) := by
    have hle1 := norm_unitLog_le_of_norm_sub_one_lt_one hnorm1 h1_lt
    have hle2 := norm_exp_mul_exp_sub_one_le_of_re_eq_zero (A := -X) (B := Y) (by simp [hX]) hY
    rw [hZ_eq] at hle1; rw [norm_neg] at hle2
    have hpi4 : Real.pi / 2 < 2 := by linarith [Real.pi_lt_four]
    have hnonneg : 0 ≤ ‖NormedSpace.exp (-X) * NormedSpace.exp Y - 1‖ := norm_nonneg _
    have h2 : ‖bch (-X) Y‖ ≤ 2 * (‖X‖ + ‖Y‖) := by nlinarith
    have h4 : 4 * (1 / (8 * (1 + M))) = 1 / (2 * (1 + M)) := by field_simp; ring
    linarith
  have hlamZ_norm : ‖lam • bch (-X) Y‖ ≤ M / (2 * (1 + M)) := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul hlam hZ_norm.le (norm_nonneg _) hM).trans_eq (by ring)
  have h2 : ‖NormedSpace.exp X * NormedSpace.exp (lam • bch (-X) Y) - 1‖ < 1 := by
    have hle := norm_exp_mul_exp_sub_one_le_of_re_eq_zero (A := X) (B := lam • bch (-X) Y) hX
      (by simp [hZ_re])
    have hbound : 1 / (8 * (1 + M)) + M / (2 * (1 + M)) ≤ 1 := by
      rw [show 1 / (8 * (1 + M)) + M / (2 * (1 + M)) = (1 + 4 * M) / (8 * (1 + M)) by
        field_simp; ring, div_le_one (by positivity)]; linarith
    linarith
  have hbch_eq := unitLog_inv_mul_slerp_eq_bchSlerp hqθ hX hY h1_lt h2
  have hq0 : qθ ≠ 0 := by intro h; rw [h, norm_zero] at hqθ; exact zero_ne_one hqθ
  have hslerp_eq : qθ⁻¹ * slerp (qθ * NormedSpace.exp X) (qθ * NormedSpace.exp Y) lam =
      NormedSpace.exp X * NormedSpace.exp (lam • bch (-X) Y) := by
    rw [slerp_left_mul hqθ, inv_mul_cancel_left₀ hq0, slerp_def, inv_exp_mul_exp_eq_exp_neg, hZ_eq]
  have hr_norm : ‖qθ⁻¹ * slerp (qθ * NormedSpace.exp X) (qθ * NormedSpace.exp Y) lam‖ = 1 := by
    simp [norm_mul, hqθ, Quaternion.norm_exp, hX]
  have hr_ball : ‖qθ⁻¹ * slerp (qθ * NormedSpace.exp X) (qθ * NormedSpace.exp Y) lam - 1‖ < 1 := by
    rw [hslerp_eq]; exact h2
  have hexp_bch : NormedSpace.exp (bchSlerp lam X Y) =
      qθ⁻¹ * slerp (qθ * NormedSpace.exp X) (qθ * NormedSpace.exp Y) lam := by
    rw [← hbch_eq]
    exact exp_unitLog_of_norm_eq_one hr_norm (ne_neg_one_of_norm_sub_one_lt_one hr_ball)
  refine ⟨hbch_eq, ?_, hexp_bch, ?_, ?_⟩
  · rw [← hbch_eq]; exact re_unitLog _
  · rw [hexp_bch]; exact hr_ball
  · rw [← hbch_eq]; have hle := norm_unitLog_le_of_norm_sub_one_lt_one hr_norm hr_ball
    have hpi_pos := Real.pi_pos; nlinarith

/-- For every bound `M ≥ 0`, there is `δ > 0` such that `bchSlerp lam X Y` is purely imaginary
for all `|lam| ≤ M` and pure imaginary `X, Y` with `‖X‖ < δ` and `‖Y‖ < δ`. -/
theorem re_bchSlerp_eq_zero {M : ℝ} (hM : 0 ≤ M) :
    ∃ δ > 0, ∀ lam : ℝ, |lam| ≤ M → ∀ X Y : ℍ, X.re = 0 → Y.re = 0 →
      ‖X‖ < δ → ‖Y‖ < δ → (bchSlerp lam X Y).re = 0 := by
  obtain ⟨δ, hδ, h⟩ := exists_delta_unitLog_slerp_eq_bchSlerp hM
  exact ⟨δ, hδ, fun lam hlam X Y hX hY hXn hYn ↦ (h lam hlam 1 X Y norm_one hX hY hXn hYn).2.1⟩

/-- Filter-neighborhood version of the BCH representation of SLERP near `(lam₀, 0, 0)`. -/
theorem eventually_unitLog_inv_mul_slerp_eq_bchSlerp (lam₀ : ℝ) :
    ∀ᶠ p : ℝ × ℍ × ℍ in 𝓝 (lam₀, 0, 0), ∀ qθ : ℍ, ‖qθ‖ = 1 →
      p.2.1.re = 0 → p.2.2.re = 0 →
      unitLog (qθ⁻¹ * slerp (qθ * NormedSpace.exp p.2.1) (qθ * NormedSpace.exp p.2.2) p.1) =
        bchSlerp p.1 p.2.1 p.2.2 := by
  obtain ⟨δ, hδ, hball⟩ := exists_delta_unitLog_slerp_eq_bchSlerp (M := |lam₀| + 1) (by positivity)
  have h1 : ∀ᶠ p : ℝ × ℍ × ℍ in 𝓝 (lam₀, 0, 0), |p.1 - lam₀| < 1 :=
    (continuous_fst.continuousAt.sub continuousAt_const).norm.eventually_lt continuousAt_const
      (by simp)
  have h2 : ∀ᶠ p : ℝ × ℍ × ℍ in 𝓝 (lam₀, 0, 0), ‖p.2.1‖ < δ :=
    (continuous_fst.comp continuous_snd).continuousAt.norm.eventually_lt continuousAt_const
      (by simpa using hδ)
  have h3 : ∀ᶠ p : ℝ × ℍ × ℍ in 𝓝 (lam₀, 0, 0), ‖p.2.2‖ < δ :=
    (continuous_snd.comp continuous_snd).continuousAt.norm.eventually_lt continuousAt_const
      (by simpa using hδ)
  filter_upwards [h1, h2, h3] with p hp1 hp2 hp3 qθ hqθ hX hY
  have hlam : |p.1| ≤ |lam₀| + 1 := by
    have heq : |p.1| = |lam₀ + (p.1 - lam₀)| := by ring_nf
    linarith [abs_add_le lam₀ (p.1 - lam₀)]
  exact (hball p.1 hlam qθ p.2.1 p.2.2 hqθ hX hY hp2 hp3).1

/-! ### 4. Cubic BCH Expansion and Lemma `lem:cubic_bch` -/

private noncomputable def bchCubic (A B : ℍ) : ℍ :=
  A + B + (1 / 2 : ℝ) • qComm A B + (1 / 12 : ℝ) • qComm A (qComm A B) +
    (1 / 12 : ℝ) • qComm B (qComm B A)

private def bchS1 (x y : ℍ) : ℍ := x + y
private noncomputable def bchS2 (x y : ℍ) : ℍ := (1 / 2 : ℝ) • x ^ 2 + x * y + (1 / 2 : ℝ) • y ^ 2
private noncomputable def bchS3 (x y : ℍ) : ℍ :=
  (1 / 6 : ℝ) • x ^ 3 + (1 / 2 : ℝ) • (x ^ 2 * y) + (1 / 2 : ℝ) • (x * y ^ 2) + (1 / 6 : ℝ) • y ^ 3

private lemma isBigO_prod_pow {i j k : ℕ} (hijk : k ≤ i + j) :
    (fun p : ℍ × ℍ ↦ p.1 ^ i * p.2 ^ j) =O[𝓝 ((0, 0) : ℍ × ℍ)] fun p ↦ ‖p‖ ^ k := by
  have hfst : (fun p : ℍ × ℍ ↦ p.1) =O[𝓝 ((0, 0) : ℍ × ℍ)] fun p ↦ ‖p‖ :=
    Asymptotics.isBigO_fst_prod'.norm_right
  have hsnd : (fun p : ℍ × ℍ ↦ p.2) =O[𝓝 ((0, 0) : ℍ × ℍ)] fun p ↦ ‖p‖ :=
    Asymptotics.isBigO_snd_prod'.norm_right
  exact (((hfst.pow i).mul (hsnd.pow j)).congr' .rfl
    (.of_forall fun p ↦ (pow_add ‖p‖ i j).symm)).trans
    (Asymptotics.isBigO_norm_pow_norm_pow_nhds_zero_of_le (E := ℍ × ℍ) hijk)

private lemma isBigO_exp_mul_exp_sub_one_sub_cubic :
    (fun p : ℍ × ℍ ↦ NormedSpace.exp p.1 * NormedSpace.exp p.2 - 1 -
        (bchS1 p.1 p.2 + bchS2 p.1 p.2 + bchS3 p.1 p.2))
      =O[𝓝 ((0, 0) : ℍ × ℍ)] fun p ↦ ‖p‖ ^ 4 := by
  let +nondep : NormedAlgebra ℚ ℍ := .restrictScalars ℚ ℝ ℍ
  have hps : (NormedSpace.expSeries ℝ ℍ).partialSum 4 =
      fun x : ℍ ↦ 1 + x + (1 / 2 : ℝ) • x ^ 2 + (1 / 6 : ℝ) • x ^ 3 := by
    funext x; simp only [FormalMultilinearSeries.partialSum, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, NormedSpace.expSeries_apply_eq, Nat.factorial]
    norm_num [pow_zero, pow_one]
  have hexp : (fun x : ℍ ↦ NormedSpace.exp x - (1 + x + (1 / 2 : ℝ) • x ^ 2 + (1 / 6 : ℝ) • x ^ 3))
      =O[𝓝 (0 : ℍ)] fun x ↦ ‖x‖ ^ 4 := by
    simpa only [zero_add, hps] using
      (NormedSpace.exp_hasFPowerSeriesAt_zero (𝕂 := ℝ) (𝔸 := ℍ)).isBigO_sub_partialSum_pow 4
  have htfst : Tendsto (fun p : ℍ × ℍ ↦ p.1) (𝓝 (0, 0)) (𝓝 0) := continuous_fst.tendsto' _ _ rfl
  have htsnd : Tendsto (fun p : ℍ × ℍ ↦ p.2) (𝓝 (0, 0)) (𝓝 0) := continuous_snd.tendsto' _ _ rfl
  have hexpFst := (hexp.comp_tendsto htfst).trans
    (Asymptotics.isBigO_fst_prod'.norm_right.norm_left.pow 4)
  have hexpSnd := (hexp.comp_tendsto htsnd).trans
    (Asymptotics.isBigO_snd_prod'.norm_right.norm_left.pow 4)
  have hbddExp := ((NormedSpace.tendsto_exp_nhds_zero_nhds_one ℝ (A := ℍ)).comp htsnd).isBigO_one ℝ
  have hbddPoly : (fun p : ℍ × ℍ ↦ 1 + p.1 + (1 / 2 : ℝ) • p.1 ^ 2 + (1 / 6 : ℝ) • p.1 ^ 3)
      =O[𝓝 ((0, 0) : ℍ × ℍ)] fun _ ↦ (1 : ℝ) := by
    refine Tendsto.isBigO_one ℝ (c := (1 : ℍ)) ?_
    have hc : Continuous fun p : ℍ × ℍ ↦ 1 + p.1 + (1 / 2 : ℝ) • p.1 ^ 2 + (1 / 6 : ℝ) • p.1 ^ 3 :=
      by fun_prop
    simpa using hc.tendsto' ((0, 0) : ℍ × ℍ) 1 (by simp)
  have hleft : (fun p : ℍ × ℍ ↦
      (NormedSpace.exp p.1 - (1 + p.1 + (1 / 2 : ℝ) • p.1 ^ 2 + (1 / 6 : ℝ) • p.1 ^ 3)) *
        NormedSpace.exp p.2) =O[𝓝 ((0, 0) : ℍ × ℍ)] fun p ↦ ‖p‖ ^ 4 := by
    simpa using hexpFst.mul hbddExp
  have hright : (fun p : ℍ × ℍ ↦
      (1 + p.1 + (1 / 2 : ℝ) • p.1 ^ 2 + (1 / 6 : ℝ) • p.1 ^ 3) *
        (NormedSpace.exp p.2 - (1 + p.2 + (1 / 2 : ℝ) • p.2 ^ 2 + (1 / 6 : ℝ) • p.2 ^ 3)))
      =O[𝓝 ((0, 0) : ℍ × ℍ)] fun p ↦ ‖p‖ ^ 4 := by
    simpa using hbddPoly.mul hexpSnd
  have hrem := ((((((isBigO_prod_pow (i := 2) (j := 2) (k := 4) (by norm_num)).const_smul_left
      (1 / 4 : ℝ)).add
      ((isBigO_prod_pow (i := 3) (j := 1) (k := 4) (by norm_num)).const_smul_left (1 / 6 : ℝ))).add
      ((isBigO_prod_pow (i := 1) (j := 3) (k := 4) (by norm_num)).const_smul_left (1 / 6 : ℝ))).add
      ((isBigO_prod_pow (i := 3) (j := 2) (k := 4) (by norm_num)).const_smul_left
        (1 / 12 : ℝ))).add
      ((isBigO_prod_pow (i := 2) (j := 3) (k := 4) (by norm_num)).const_smul_left
        (1 / 12 : ℝ))).add
      ((isBigO_prod_pow (i := 3) (j := 3) (k := 4) (by norm_num)).const_smul_left (1 / 36 : ℝ))
  refine ((hleft.add hright).add hrem).congr' (.of_forall fun p ↦ ?_) .rfl
  dsimp only [Pi.smul_apply]; simp only [pow_one]
  have hcancel : ∀ a b c d : ℍ, (a - c) * b + c * (b - d) = a * b - c * d := fun a b c d ↦ by
    simp only [sub_mul, mul_sub]; abel
  have hpoly : (1 + p.1 + (1 / 2 : ℝ) • p.1 ^ 2 + (1 / 6 : ℝ) • p.1 ^ 3) *
        (1 + p.2 + (1 / 2 : ℝ) • p.2 ^ 2 + (1 / 6 : ℝ) • p.2 ^ 3) - 1 -
        (bchS1 p.1 p.2 + bchS2 p.1 p.2 + bchS3 p.1 p.2) =
      (1 / 4 : ℝ) • (p.1 ^ 2 * p.2 ^ 2) + (1 / 6 : ℝ) • (p.1 ^ 3 * p.2) +
        (1 / 6 : ℝ) • (p.1 * p.2 ^ 3) + (1 / 12 : ℝ) • (p.1 ^ 3 * p.2 ^ 2) +
        (1 / 12 : ℝ) • (p.1 ^ 2 * p.2 ^ 3) + (1 / 36 : ℝ) • (p.1 ^ 3 * p.2 ^ 3) := by
    simp only [bchS1, bchS2, bchS3, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc,
      mul_smul_comm]; module
  rw [hcancel, ← hpoly]; abel

/-- **Cubic BCH expansion** at `(0, 0)`:
`bch A B = A + B + (1/2)[A, B] + (1/12)[A, [A, B]] + (1/12)[B, [B, A]] + O(‖(A, B)‖^4)`. -/
theorem isBigO_bch_sub_cubic :
    (fun p : ℍ × ℍ ↦ bch p.1 p.2 - (p.1 + p.2 + (1 / 2 : ℝ) • qComm p.1 p.2 +
        (1 / 12 : ℝ) • qComm p.1 (qComm p.1 p.2) +
        (1 / 12 : ℝ) • qComm p.2 (qComm p.2 p.1)))
      =O[𝓝 ((0, 0) : ℍ × ℍ)] fun p ↦ ‖p‖ ^ 4 := by
  let +nondep : NormedAlgebra ℚ ℍ := .restrictScalars ℚ ℝ ℍ
  let u : ℍ × ℍ → ℍ := fun p ↦ NormedSpace.exp p.1 * NormedSpace.exp p.2 - 1
  have hS1 : (fun p : ℍ × ℍ ↦ bchS1 p.1 p.2) =O[𝓝 (0, 0)] fun p ↦ ‖p‖ :=
    Asymptotics.isBigO_fst_prod'.norm_right.add Asymptotics.isBigO_snd_prod'.norm_right
  have hS2 : (fun p : ℍ × ℍ ↦ bchS2 p.1 p.2) =O[𝓝 (0, 0)] fun p ↦ ‖p‖ ^ 2 := by
    simpa [bchS2] using (((isBigO_prod_pow (i := 2) (j := 0) (k := 2) (by norm_num)).const_smul_left
      (1 / 2 : ℝ)).add (isBigO_prod_pow (i := 1) (j := 1) (k := 2) (by norm_num))).add
      ((isBigO_prod_pow (i := 0) (j := 2) (k := 2) (by norm_num)).const_smul_left (1 / 2 : ℝ))
  have hS3 : (fun p : ℍ × ℍ ↦ bchS3 p.1 p.2) =O[𝓝 (0, 0)] fun p ↦ ‖p‖ ^ 3 := by
    simpa [bchS3] using ((((isBigO_prod_pow (i := 3) (j := 0) (k := 3)
      (by norm_num)).const_smul_left (1 / 6 : ℝ)).add
      ((isBigO_prod_pow (i := 2) (j := 1) (k := 3) (by norm_num)).const_smul_left (1 / 2 : ℝ))).add
      ((isBigO_prod_pow (i := 1) (j := 2) (k := 3) (by norm_num)).const_smul_left (1 / 2 : ℝ))).add
      ((isBigO_prod_pow (i := 0) (j := 3) (k := 3) (by norm_num)).const_smul_left (1 / 6 : ℝ))
  have hu3 : (fun p : ℍ × ℍ ↦ u p - (bchS1 p.1 p.2 + bchS2 p.1 p.2)) =O[𝓝 (0, 0)] fun p ↦ ‖p‖ ^ 3 :=
    ((isBigO_exp_mul_exp_sub_one_sub_cubic.trans
      (Asymptotics.isBigO_norm_pow_norm_pow_nhds_zero_of_le (E := ℍ × ℍ)
        (show 3 ≤ 4 by norm_num))).add hS3).congr' (.of_forall fun p ↦ by dsimp [u]; abel) .rfl
  have hu2 : (fun p : ℍ × ℍ ↦ u p - bchS1 p.1 p.2) =O[𝓝 (0, 0)] fun p ↦ ‖p‖ ^ 2 :=
    ((hu3.trans (Asymptotics.isBigO_norm_pow_norm_pow_nhds_zero_of_le (E := ℍ × ℍ)
      (show 2 ≤ 3 by norm_num))).add hS2).congr' (.of_forall fun p ↦ by dsimp; abel) .rfl
  have hu1 : u =O[𝓝 (0, 0)] fun p ↦ ‖p‖ :=
    (((hu2.trans (Asymptotics.isBigO_norm_pow_norm_pow_nhds_zero_of_le (E := ℍ × ℍ)
      (show 1 ≤ 2 by norm_num))).congr' .rfl (.of_forall fun _ ↦ pow_one _)).add hS1).congr'
      (.of_forall fun p ↦ by dsimp; abel) .rfl
  have hs12 : (fun p : ℍ × ℍ ↦ bchS1 p.1 p.2 + bchS2 p.1 p.2) =O[𝓝 (0, 0)] fun p ↦ ‖p‖ :=
    hS1.add ((hS2.trans (Asymptotics.isBigO_norm_pow_norm_pow_nhds_zero_of_le (E := ℍ × ℍ)
      (show 1 ≤ 2 by norm_num))).congr' .rfl (.of_forall fun _ ↦ pow_one _))
  have hu_sq : (fun p : ℍ × ℍ ↦ u p ^ 2 -
        (bchS1 p.1 p.2 ^ 2 + bchS1 p.1 p.2 * bchS2 p.1 p.2 + bchS2 p.1 p.2 * bchS1 p.1 p.2))
      =O[𝓝 (0, 0)] fun p ↦ ‖p‖ ^ 4 := by
    have hA : (fun p : ℍ × ℍ ↦ (u p - (bchS1 p.1 p.2 + bchS2 p.1 p.2)) * u p) =O[𝓝 (0, 0)]
        fun p ↦ ‖p‖ ^ 4 := (hu3.mul hu1).congr' .rfl (.of_forall fun p ↦ by ring)
    have hB : (fun p : ℍ × ℍ ↦ (bchS1 p.1 p.2 + bchS2 p.1 p.2) *
          (u p - (bchS1 p.1 p.2 + bchS2 p.1 p.2))) =O[𝓝 (0, 0)] fun p ↦ ‖p‖ ^ 4 :=
      (hs12.mul hu3).congr' .rfl (.of_forall fun p ↦ by ring)
    have hC : (fun p : ℍ × ℍ ↦ bchS2 p.1 p.2 ^ 2) =O[𝓝 (0, 0)] fun p ↦ ‖p‖ ^ 4 :=
      (hS2.pow 2).congr' .rfl (.of_forall fun p ↦ by ring)
    refine ((hA.add hB).add hC).congr' (.of_forall fun p ↦ ?_) .rfl
    simp only [pow_two, add_mul, mul_add, sub_mul, mul_sub]; abel
  have hu_cube : (fun p : ℍ × ℍ ↦ u p ^ 3 - bchS1 p.1 p.2 ^ 3) =O[𝓝 (0, 0)] fun p ↦ ‖p‖ ^ 4 := by
    have h1 : (fun p : ℍ × ℍ ↦ (u p - bchS1 p.1 p.2) * u p ^ 2) =O[𝓝 (0, 0)] fun p ↦ ‖p‖ ^ 4 :=
      (hu2.mul (hu1.pow 2)).congr' .rfl (.of_forall fun p ↦ by ring)
    have h2 : (fun p : ℍ × ℍ ↦ bchS1 p.1 p.2 * (u p - bchS1 p.1 p.2) * u p) =O[𝓝 (0, 0)]
        fun p ↦ ‖p‖ ^ 4 := ((hS1.mul hu2).mul hu1).congr' .rfl (.of_forall fun p ↦ by ring)
    have h3 : (fun p : ℍ × ℍ ↦ bchS1 p.1 p.2 ^ 2 * (u p - bchS1 p.1 p.2)) =O[𝓝 (0, 0)]
        fun p ↦ ‖p‖ ^ 4 := ((hS1.pow 2).mul hu2).congr' .rfl (.of_forall fun p ↦ by ring)
    refine ((h1.add h2).add h3).congr' (.of_forall fun p ↦ ?_) .rfl
    simp only [pow_three, pow_two, mul_assoc, sub_mul, mul_sub]; abel
  have hlog_taylor : (fun w : ℍ ↦ NormedSpace.log (1 + w) - (w - (1 / 2 : ℝ) • w ^ 2 +
      (1 / 3 : ℝ) • w ^ 3)) =O[𝓝 (0 : ℍ)] fun w ↦ ‖w‖ ^ 4 := by
    have hps : (NormedSpace.logSeries ℝ ℍ).partialSum 4 =
        fun w : ℍ ↦ w - (1 / 2 : ℝ) • w ^ 2 + (1 / 3 : ℝ) • w ^ 3 := by
      funext w; simp only [FormalMultilinearSeries.partialSum, Finset.sum_range_succ,
        Finset.range_zero, Finset.sum_empty, NormedSpace.logSeries_apply, List.ofFn_const,
        List.prod_replicate]
      norm_num [neg_div, neg_smul]; abel
    simpa only [hps] using
      (NormedSpace.log_hasFPowerSeriesOnBall ℝ ℍ).hasFPowerSeriesAt.isBigO_sub_partialSum_pow 4
  have htend : Tendsto u (𝓝 ((0, 0) : ℍ × ℍ)) (𝓝 (0 : ℍ)) := by
    have hc : Continuous u := by
      dsimp [u]; exact ((NormedSpace.exp_continuous.comp continuous_fst).mul
        (NormedSpace.exp_continuous.comp continuous_snd)).sub continuous_const
    simpa [u] using hc.tendsto' ((0, 0) : ℍ × ℍ) 0 (by simp [u])
  have hlog := (hlog_taylor.comp_tendsto htend).trans (hu1.norm_left.pow 4)
  refine (((hlog.add isBigO_exp_mul_exp_sub_one_sub_cubic).sub
    (hu_sq.const_smul_left (1 / 2 : ℝ))).add (hu_cube.const_smul_left (1 / 3 : ℝ))).congr'
    (.of_forall fun p ↦ ?_) .rfl
  dsimp only [Pi.smul_apply, Function.comp_apply, u]
  rw [show NormedSpace.log (1 + (NormedSpace.exp p.1 * NormedSpace.exp p.2 - 1)) = bch p.1 p.2 by
    rw [bch_def, add_sub_cancel]]
  have hpoly : (bchS1 p.1 p.2 + bchS2 p.1 p.2 + bchS3 p.1 p.2) -
        (1 / 2 : ℝ) • (bchS1 p.1 p.2 ^ 2 + bchS1 p.1 p.2 * bchS2 p.1 p.2 +
          bchS2 p.1 p.2 * bchS1 p.1 p.2) +
        (1 / 3 : ℝ) • bchS1 p.1 p.2 ^ 3 = bchCubic p.1 p.2 := by
    simp only [bchCubic, qComm_def, bchS1, bchS2, bchS3, pow_two, pow_three,
      add_mul, mul_add, sub_mul, mul_sub, smul_add, smul_sub,
      smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]; module
  rw [show p.1 + p.2 + (1 / 2 : ℝ) • qComm p.1 p.2 + (1 / 12 : ℝ) • qComm p.1 (qComm p.1 p.2) +
      (1 / 12 : ℝ) • qComm p.2 (qComm p.2 p.1) = bchCubic p.1 p.2 from rfl, ← hpoly]
  simp only [smul_add, smul_sub]; abel

private lemma qComm_add_left (X Y Z : ℍ) : qComm (X + Y) Z = qComm X Z + qComm Y Z := by
  simp only [qComm_def, add_mul, mul_add]; abel
private lemma qComm_add_right (X Y Z : ℍ) : qComm X (Y + Z) = qComm X Y + qComm X Z := by
  simp only [qComm_def, add_mul, mul_add]; abel
private lemma qComm_sub_left (X Y Z : ℍ) : qComm (X - Y) Z = qComm X Z - qComm Y Z := by
  simp only [qComm_def, sub_mul, mul_sub]; abel
private lemma qComm_sub_right (X Y Z : ℍ) : qComm X (Y - Z) = qComm X Y - qComm X Z := by
  simp only [qComm_def, sub_mul, mul_sub]; abel
private lemma qComm_smul_left (r : ℝ) (X Y : ℍ) : qComm (r • X) Y = r • qComm X Y := by
  simp only [qComm_def, smul_mul_assoc, mul_smul_comm, smul_sub]
private lemma qComm_smul_right (r : ℝ) (X Y : ℍ) : qComm X (r • Y) = r • qComm X Y := by
  simp only [qComm_def, smul_mul_assoc, mul_smul_comm, smul_sub]
private lemma qComm_neg_right (X Y : ℍ) : qComm X (-Y) = -qComm X Y := by
  simp only [qComm_def, neg_mul, mul_neg, neg_sub]; abel
private lemma qComm_neg_left (X Y : ℍ) : qComm (-X) Y = -qComm X Y := by
  simp only [qComm_def, neg_mul, mul_neg, neg_sub]; abel

private lemma norm_qComm_le (X Y : ℍ) : ‖qComm X Y‖ ≤ 2 * ‖X‖ * ‖Y‖ := by
  rw [qComm_def]; calc ‖X * Y - Y * X‖ ≤ ‖X * Y‖ + ‖Y * X‖ := norm_sub_le _ _
    _ = 2 * ‖X‖ * ‖Y‖ := by rw [norm_mul, norm_mul]; ring

private lemma norm_qComm_qComm_le (A B C : ℍ) : ‖qComm A (qComm B C)‖ ≤ 4 * ‖A‖ * ‖B‖ * ‖C‖ :=
  calc ‖qComm A (qComm B C)‖ ≤ 2 * ‖A‖ * ‖qComm B C‖ := norm_qComm_le A (qComm B C)
    _ ≤ 2 * ‖A‖ * (2 * ‖B‖ * ‖C‖) := by gcongr; exact norm_qComm_le B C
    _ = 4 * ‖A‖ * ‖B‖ * ‖C‖ := by ring

private lemma norm_bchCubic_le {A B : ℍ} (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) :
    ‖bchCubic A B‖ ≤ 3 * (‖A‖ + ‖B‖) := by
  have hnA : 0 ≤ ‖A‖ := norm_nonneg A; have hnB : 0 ≤ ‖B‖ := norm_nonneg B
  have hq1 : ‖(1 / 2 : ℝ) • qComm A B‖ ≤ ‖A‖ * ‖B‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith [norm_qComm_le A B]
  have hq2 : ‖(1 / 12 : ℝ) • qComm A (qComm A B)‖ ≤ (1 / 3 : ℝ) * (‖A‖ ^ 2 * ‖B‖) := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith [norm_qComm_qComm_le A A B, show ‖A‖ * ‖A‖ * ‖B‖ = ‖A‖ ^ 2 * ‖B‖ by ring]
  have hq3 : ‖(1 / 12 : ℝ) • qComm B (qComm B A)‖ ≤ (1 / 3 : ℝ) * (‖B‖ ^ 2 * ‖A‖) := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith [norm_qComm_qComm_le B B A, show ‖B‖ * ‖B‖ * ‖A‖ = ‖B‖ ^ 2 * ‖A‖ by ring]
  have hAB : ‖A‖ * ‖B‖ ≤ ‖A‖ + ‖B‖ := by nlinarith
  have hA2B : ‖A‖ ^ 2 * ‖B‖ ≤ ‖A‖ + ‖B‖ := by nlinarith [sq_nonneg ‖A‖]
  have hB2A : ‖B‖ ^ 2 * ‖A‖ ≤ ‖A‖ + ‖B‖ := by nlinarith [sq_nonneg ‖B‖]
  rw [bchCubic]; grw [norm_add_le, norm_add_le, norm_add_le, norm_add_le, hq1, hq2, hq3]; linarith

private lemma slerp_bchCubic_identity (lam : ℝ) (X Y : ℍ) :
    let Z1 := Y - X
    let Z2 := -(1 / 2 : ℝ) • qComm X Y
    let Z3 := (1 / 12 : ℝ) • qComm X (qComm X Y) + (1 / 12 : ℝ) • qComm Y (qComm X Y)
    bchCubic X (lam • (Z1 + Z2 + Z3)) -
      ((1 - lam) • X + lam • Y + (lam * (1 - lam) / 12) • qComm (Y - X) (qComm X Y)) =
      (lam / 2) • qComm X Z3 + (lam / 12) • qComm X (qComm X (Z2 + Z3)) +
      (lam ^ 2 / 12) • (qComm (Z2 + Z3) (qComm Z1 X) +
        qComm (Z1 + Z2 + Z3) (qComm (Z2 + Z3) X)) := by
  intro Z1 Z2 Z3
  have ha1 : qComm X Z1 = qComm X Y := by dsimp [Z1]; rw [qComm_sub_right, qComm_self, sub_zero]
  have hq1 : qComm X (lam • (Z1 + Z2 + Z3)) =
      lam • (qComm X Y - (1 / 2 : ℝ) • qComm X (qComm X Y) + qComm X Z3) := by
    rw [qComm_smul_right, qComm_add_right, qComm_add_right, ha1]
    have hb : qComm X Z2 = -(1 / 2 : ℝ) • qComm X (qComm X Y) := by
      dsimp [Z2]; rw [neg_smul, qComm_neg_right, qComm_smul_right, neg_smul]
    rw [hb, sub_eq_add_neg]; simp only [neg_smul]
  have hq2 : qComm X (qComm X (lam • (Z1 + Z2 + Z3))) =
      lam • (qComm X (qComm X Y) + qComm X (qComm X (Z2 + Z3))) := by
    rw [qComm_smul_right, qComm_smul_right, add_assoc, qComm_add_right, qComm_add_right, ha1]
  have hq3 : qComm (lam • (Z1 + Z2 + Z3)) (qComm (lam • (Z1 + Z2 + Z3)) X) =
      lam ^ 2 • ((qComm X (qComm X Y) - qComm Y (qComm X Y)) +
        qComm (Z2 + Z3) (qComm Z1 X) + qComm (Z1 + Z2 + Z3) (qComm (Z2 + Z3) X)) := by
    rw [qComm_smul_left, qComm_smul_left, qComm_smul_right, smul_smul, ← sq]; congr 1
    have hsplit : qComm (Z1 + Z2 + Z3) (qComm (Z1 + Z2 + Z3) X) =
        qComm Z1 (qComm Z1 X) + qComm (Z2 + Z3) (qComm Z1 X) +
          qComm (Z1 + Z2 + Z3) (qComm (Z2 + Z3) X) := by
      rw [add_assoc Z1 Z2 Z3, qComm_add_left Z1 (Z2 + Z3) X, qComm_add_right,
        qComm_add_left Z1 (Z2 + Z3) (qComm Z1 X), ← add_assoc Z1 Z2 Z3]
    have hZ1X : qComm Z1 (qComm Z1 X) = qComm X (qComm X Y) - qComm Y (qComm X Y) := by
      have h1 : qComm Z1 X = -qComm X Y := by
        dsimp [Z1]; rw [qComm_sub_left, qComm_self, sub_zero, qComm_skew]
      rw [h1, qComm_neg_right]; dsimp [Z1]; rw [qComm_sub_left]; abel
    rw [hsplit, hZ1X]
  rw [bchCubic, hq2, hq1, hq3, qComm_sub_left Y X (qComm X Y)]
  simp only [Z1, Z2, smul_add, smul_sub, smul_neg, neg_smul, smul_smul]; module

private lemma norm_bchCubic_sub_right_le {X B₁ B₂ : ℍ}
    (hX : ‖X‖ ≤ 1) (hB₁ : ‖B₁‖ ≤ 1) (hB₂ : ‖B₂‖ ≤ 1) :
    ‖bchCubic X B₁ - bchCubic X B₂‖ ≤ 4 * ‖B₁ - B₂‖ := by
  have hdiff : bchCubic X B₁ - bchCubic X B₂ =
      (B₁ - B₂) + (1 / 2 : ℝ) • qComm X (B₁ - B₂) + (1 / 12 : ℝ) • qComm X (qComm X (B₁ - B₂)) +
        (1 / 12 : ℝ) • (qComm (B₁ - B₂) (qComm B₁ X) + qComm B₂ (qComm (B₁ - B₂) X)) := by
    simp only [bchCubic, qComm_def, sub_mul, mul_sub, smul_add, smul_sub]; abel
  have hd : 0 ≤ ‖B₁ - B₂‖ := norm_nonneg _; have hX0 : 0 ≤ ‖X‖ := norm_nonneg _
  have h1 : ‖(1 / 2 : ℝ) • qComm X (B₁ - B₂)‖ ≤ ‖B₁ - B₂‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    calc (1 / 2 : ℝ) * ‖qComm X (B₁ - B₂)‖ ≤ (1 / 2 : ℝ) * (2 * ‖X‖ * ‖B₁ - B₂‖) := by
          gcongr; exact norm_qComm_le _ _
      _ ≤ (1 / 2 : ℝ) * (2 * 1 * ‖B₁ - B₂‖) := by gcongr
      _ = ‖B₁ - B₂‖ := by ring
  have h2 : ‖(1 / 12 : ℝ) • qComm X (qComm X (B₁ - B₂))‖ ≤ ‖B₁ - B₂‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    have h4 : 4 * ‖X‖ * ‖X‖ * ‖B₁ - B₂‖ ≤ 4 * 1 * 1 * ‖B₁ - B₂‖ := by gcongr
    linarith [norm_qComm_qComm_le X X (B₁ - B₂)]
  have h3 : ‖(1 / 12 : ℝ) • (qComm (B₁ - B₂) (qComm B₁ X) +
      qComm B₂ (qComm (B₁ - B₂) X))‖ ≤ ‖B₁ - B₂‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    have hqA : 4 * ‖B₁ - B₂‖ * ‖B₁‖ * ‖X‖ ≤ 4 * ‖B₁ - B₂‖ * 1 * 1 := by gcongr
    have hqB : 4 * ‖B₂‖ * ‖B₁ - B₂‖ * ‖X‖ ≤ 4 * 1 * ‖B₁ - B₂‖ * 1 := by gcongr
    have htri := (norm_add_le _ _).trans (add_le_add (norm_qComm_qComm_le (B₁ - B₂) B₁ X)
      (norm_qComm_qComm_le B₂ (B₁ - B₂) X))
    linarith
  rw [hdiff]; grw [norm_add_le, norm_add_le, norm_add_le, h1, h2, h3]; linarith

private lemma norm_slerp_bchCubic_err_le {lam M : ℝ} {X Y : ℍ}
    (hlam : |lam| ≤ M) (hs : ‖X‖ + ‖Y‖ ≤ 1) :
    ‖bchCubic X (lam • bchCubic (-X) Y) -
      ((1 - lam) • X + lam • Y + (lam * (1 - lam) / 12) • qComm (Y - X) (qComm X Y))‖ ≤
      (4 * M + 24 * M ^ 2) * (‖X‖ + ‖Y‖) ^ 4 := by
  set s := ‖X‖ + ‖Y‖
  have hs0 : 0 ≤ s := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hXs : ‖X‖ ≤ s := le_add_of_nonneg_right (norm_nonneg _)
  have hYs : ‖Y‖ ≤ s := le_add_of_nonneg_left (norm_nonneg _)
  set Z1 := Y - X
  set Z2 := -(1 / 2 : ℝ) • qComm X Y
  set Z3 := (1 / 12 : ℝ) • qComm X (qComm X Y) + (1 / 12 : ℝ) • qComm Y (qComm X Y)
  have hZ1 : ‖Z1‖ ≤ s := (norm_sub_le Y X).trans_eq (add_comm _ _)
  have hZ2 : ‖Z2‖ ≤ s ^ 2 := by
    rw [show Z2 = -(1 / 2 : ℝ) • qComm X Y from rfl, neg_smul, norm_neg, norm_smul,
      Real.norm_of_nonneg (by norm_num)]
    calc (1 / 2 : ℝ) * ‖qComm X Y‖ ≤ (1 / 2 : ℝ) * (2 * s * s) := by
          gcongr; exact (norm_qComm_le X Y).trans (by gcongr)
      _ = s ^ 2 := by ring
  have hZ3 : ‖Z3‖ ≤ s ^ 3 := by
    have ha : ‖(1 / 12 : ℝ) • qComm X (qComm X Y)‖ ≤ (1 / 3 : ℝ) * s ^ 3 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      have h1 : 4 * ‖X‖ * ‖X‖ * ‖Y‖ ≤ 4 * s * s * s := by gcongr
      linarith [norm_qComm_qComm_le X X Y, show 4 * s * s * s = 4 * s ^ 3 by ring]
    have hb : ‖(1 / 12 : ℝ) • qComm Y (qComm X Y)‖ ≤ (1 / 3 : ℝ) * s ^ 3 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      have h1 : 4 * ‖Y‖ * ‖X‖ * ‖Y‖ ≤ 4 * s * s * s := by gcongr
      linarith [norm_qComm_qComm_le Y X Y, show 4 * s * s * s = 4 * s ^ 3 by ring]
    grw [norm_add_le, ha, hb]; nlinarith [pow_nonneg hs0 3]
  have hs3_le_s2 : s ^ 3 ≤ s ^ 2 := by nlinarith [sq_nonneg s]
  have hs2_le_s : s ^ 2 ≤ s := by nlinarith
  have hZ23 : ‖Z2 + Z3‖ ≤ 2 * s ^ 2 := by grw [norm_add_le, hZ2, hZ3]; linarith
  have hZ123 : ‖Z1 + Z2 + Z3‖ ≤ 3 * s := by
    rw [add_assoc]; grw [norm_add_le, hZ1, hZ23]; linarith
  have hbc : bchCubic (-X) Y = Z1 + Z2 + Z3 := by
    simp only [bchCubic, qComm_neg_left, qComm_neg_right, qComm_skew Y X, smul_neg, neg_neg,
      Z1, Z2, Z3]; module
  rw [hbc, slerp_bchCubic_identity]
  have hM0 : 0 ≤ M := le_trans (abs_nonneg lam) hlam
  have hlam2 : lam ^ 2 ≤ M ^ 2 := by
    rw [← sq_abs lam]; exact sq_le_sq' (by linarith [abs_nonneg lam]) hlam
  have hT1 : ‖(lam / 2) • qComm X Z3‖ ≤ M * s ^ 4 := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc (|lam| / 2) * ‖qComm X Z3‖ ≤ (M / 2) * (2 * s * s ^ 3) := by
          gcongr; exact (norm_qComm_le X Z3).trans (by gcongr)
      _ = M * s ^ 4 := by ring
  have hT2 : ‖(lam / 12) • qComm X (qComm X (Z2 + Z3))‖ ≤ 3 * M * s ^ 4 := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 12)]
    have h1 : 4 * ‖X‖ * ‖X‖ * ‖Z2 + Z3‖ ≤ 4 * s * s * (2 * s ^ 2) := by gcongr
    have hq : ‖qComm X (qComm X (Z2 + Z3))‖ ≤ 8 * s ^ 4 := by
      linarith [norm_qComm_qComm_le X X (Z2 + Z3), show 4 * s * s * (2 * s ^ 2) = 8 * s ^ 4 by ring]
    have h2 : (|lam| / 12) * ‖qComm X (qComm X (Z2 + Z3))‖ ≤ (M / 12) * (8 * s ^ 4) := by gcongr
    nlinarith [pow_nonneg hs0 4]
  have hT3 : ‖(lam ^ 2 / 12) • (qComm (Z2 + Z3) (qComm Z1 X) +
      qComm (Z1 + Z2 + Z3) (qComm (Z2 + Z3) X))‖ ≤ 24 * M ^ 2 * s ^ 4 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hq1 : ‖qComm (Z2 + Z3) (qComm Z1 X)‖ ≤ 8 * s ^ 4 := by
      have h1 : 4 * ‖Z2 + Z3‖ * ‖Z1‖ * ‖X‖ ≤ 4 * (2 * s ^ 2) * s * s := by gcongr
      linarith [norm_qComm_qComm_le (Z2 + Z3) Z1 X]
    have hq2 : ‖qComm (Z1 + Z2 + Z3) (qComm (Z2 + Z3) X)‖ ≤ 24 * s ^ 4 := by
      have h1 : 4 * ‖Z1 + Z2 + Z3‖ * ‖Z2 + Z3‖ * ‖X‖ ≤ 4 * (3 * s) * (2 * s ^ 2) * s := by gcongr
      linarith [norm_qComm_qComm_le (Z1 + Z2 + Z3) (Z2 + Z3) X]
    have hsum : ‖qComm (Z2 + Z3) (qComm Z1 X) + qComm (Z1 + Z2 + Z3) (qComm (Z2 + Z3) X)‖ ≤
        32 * s ^ 4 := by grw [norm_add_le, hq1, hq2]; linarith
    have hmul : (lam ^ 2 / 12) * ‖qComm (Z2 + Z3) (qComm Z1 X) +
        qComm (Z1 + Z2 + Z3) (qComm (Z2 + Z3) X)‖ ≤ (M ^ 2 / 12) * (32 * s ^ 4) := by gcongr
    nlinarith [pow_nonneg hs0 4]
  grw [norm_add_le, norm_add_le, hT1, hT2, hT3]; linarith

/-- **Cubic BCH expansion of SLERP** (uniform bounded-`lam` version): for any `M ≥ 0`, there
exist `C ≥ 0` and `δ > 0` such that for all `|lam| ≤ M` and all `X, Y : ℍ` with `‖X‖ < δ` and
`‖Y‖ < δ`,
$\|\mathcal{S}_\lambda(X, Y) - ((1 - \lambda) X + \lambda Y +
\frac{\lambda(1 - \lambda)}{12}[Y - X, [X, Y]])\| \le C (\|X\| + \|Y\|)^4$. -/
theorem exists_cubic_bchSlerp_bound {M : ℝ} (hM : 0 ≤ M) :
    ∃ C ≥ 0, ∃ δ > 0, ∀ lam : ℝ, |lam| ≤ M → ∀ X Y : ℍ, ‖X‖ < δ → ‖Y‖ < δ →
      ‖bchSlerp lam X Y - ((1 - lam) • X + lam • Y +
        (lam * (1 - lam) / 12) • qComm (Y - X) (qComm X Y))‖ ≤ C * (‖X‖ + ‖Y‖) ^ 4 := by
  obtain ⟨C₀, hC₀_pos, hbound⟩ := isBigO_bch_sub_cubic.exists_pos
  obtain ⟨δ₀, hδ₀_pos, hball⟩ := Metric.eventually_nhds_iff.mp hbound.bound
  set δ₁ : ℝ := min 1 δ₀; have hδ₁_pos : 0 < δ₁ := lt_min zero_lt_one hδ₀_pos
  set K : ℝ := 3 + 8 * C₀; set δ : ℝ := min (1 / 2) (δ₁ / (2 * (1 + M * K)))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hδ₁_pos (by positivity))
  refine ⟨C₀ * (1 + M * K) ^ 4 + 4 * M * C₀ + (4 * M + 24 * M ^ 2), by positivity,
    δ, hδ_pos, fun lam hlam X Y hXn hYn ↦ ?_⟩
  have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_le_δ₁ : δ ≤ δ₁ / (2 * (1 + M * K)) := min_le_right _ _
  have hs_lt : ‖X‖ + ‖Y‖ < 1 := by linarith
  have hXn1 : ‖X‖ < δ₁ :=
    lt_of_lt_of_le hXn (hδ_le_δ₁.trans (div_le_self hδ₁_pos.le (by nlinarith)))
  have hYn1 : ‖Y‖ < δ₁ :=
    lt_of_lt_of_le hYn (hδ_le_δ₁.trans (div_le_self hδ₁_pos.le (by nlinarith)))
  have hBchBound : ∀ A B : ℍ, ‖A‖ < δ₀ → ‖B‖ < δ₀ →
      ‖bch A B - bchCubic A B‖ ≤ C₀ * (‖A‖ + ‖B‖) ^ 4 := fun A B hA hB ↦ by
    have hp : dist (A, B) (0, 0) < δ₀ := by
      simpa [Prod.dist_eq, dist_zero_right, max_lt_iff] using ⟨hA, hB⟩
    have hb := hball hp
    rw [norm_pow, Prod.norm_def, Real.norm_of_nonneg (le_max_of_le_left (norm_nonneg A))] at hb
    have hmax : max ‖A‖ ‖B‖ ≤ ‖A‖ + ‖B‖ :=
      max_le (le_add_of_nonneg_right (norm_nonneg B)) (le_add_of_nonneg_left (norm_nonneg A))
    exact hb.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hmax 4) hC₀_pos.le)
  set Z := bch (-X) Y; set Z₃ := bchCubic (-X) Y
  have hZ_err : ‖Z - Z₃‖ ≤ C₀ * (‖X‖ + ‖Y‖) ^ 4 := by
    simpa [norm_neg] using hBchBound (-X) Y
      (by simpa [norm_neg] using lt_of_lt_of_le hXn1 (min_le_right _ _))
      (lt_of_lt_of_le hYn1 (min_le_right _ _))
  have hZ₃_norm : ‖Z₃‖ ≤ 3 * (‖X‖ + ‖Y‖) := by
    simpa [norm_neg] using norm_bchCubic_le (A := -X) (B := Y)
      (by simpa [norm_neg] using le_trans hXn1.le (min_le_left _ _))
      (le_trans hYn1.le (min_le_left _ _))
  have hZ_norm : ‖Z‖ ≤ K * (‖X‖ + ‖Y‖) := by
    have hs_le1 : ‖X‖ + ‖Y‖ ≤ 1 := hs_lt.le
    have hs0 : 0 ≤ ‖X‖ + ‖Y‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
    have hpow4 : (‖X‖ + ‖Y‖) ^ 4 ≤ 8 * (‖X‖ + ‖Y‖) :=
      calc (‖X‖ + ‖Y‖) ^ 4 = (‖X‖ + ‖Y‖) * (‖X‖ + ‖Y‖) ^ 3 := by ring
        _ ≤ (‖X‖ + ‖Y‖) * 1 ^ 3 := by gcongr
        _ ≤ 8 * (‖X‖ + ‖Y‖) := by linarith
    calc ‖Z‖ = ‖Z₃ + (Z - Z₃)‖ := by congr 1; abel
      _ ≤ ‖Z₃‖ + ‖Z - Z₃‖ := norm_add_le _ _
      _ ≤ 3 * (‖X‖ + ‖Y‖) + C₀ * (8 * (‖X‖ + ‖Y‖)) := by
          gcongr; exact hZ_err.trans (mul_le_mul_of_nonneg_left hpow4 hC₀_pos.le)
      _ = K * (‖X‖ + ‖Y‖) := by ring
  have h2δ_le : 2 * δ ≤ δ₁ / (1 + M * K) := by
    have hpos : 0 < 1 + M * K := by positivity
    rw [le_div_iff₀ hpos]
    have hm := mul_le_mul_of_nonneg_left hδ_le_δ₁ (by positivity : (0 : ℝ) ≤ 2 * (1 + M * K))
    have heq : 2 * (1 + M * K) * (δ₁ / (2 * (1 + M * K))) = δ₁ := by field_simp [hpos.ne']
    linarith
  have hlamZ_lt : ‖lam • Z‖ < δ₁ := by
    rcases eq_or_lt_of_le hM with rfl | hMpos
    · have hlam0 : lam = 0 := abs_nonpos_iff.mp hlam; subst hlam0; simpa using hδ₁_pos
    · rw [norm_smul, Real.norm_eq_abs]
      have h1 := mul_le_mul hlam hZ_norm (norm_nonneg _) hMpos.le
      have h2 : M * K * (‖X‖ + ‖Y‖) < M * K * (2 * δ) := by
        have hMK : 0 < M * K := by positivity
        nlinarith
      have h4 : M * K * (2 * δ) < δ₁ := by
        calc M * K * (2 * δ) ≤ M * K * (δ₁ / (1 + M * K)) :=
              mul_le_mul_of_nonneg_left h2δ_le (by positivity)
          _ = (M * K / (1 + M * K)) * δ₁ := by ring
          _ < 1 * δ₁ := by gcongr; rw [div_lt_one (by positivity)]; linarith
          _ = δ₁ := one_mul _
      linarith
  have hlamZ₃_le : ‖lam • Z₃‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs]; have hXY : ‖X‖ + ‖Y‖ ≤ 2 * δ := by linarith
    calc |lam| * ‖Z₃‖ ≤ M * (3 * (‖X‖ + ‖Y‖)) := mul_le_mul hlam hZ₃_norm (norm_nonneg _) hM
      _ ≤ M * (K * (2 * δ)) := by gcongr; linarith
      _ ≤ M * K * (δ₁ / (1 + M * K)) := by rw [← mul_assoc]; gcongr
      _ = (M * K / (1 + M * K)) * δ₁ := by ring
      _ ≤ 1 * δ₁ := by gcongr; rw [div_le_one (by positivity)]; linarith
      _ ≤ 1 := by rw [one_mul]; exact min_le_left _ _
  have hStep1 : ‖bchSlerp lam X Y - bchCubic X (lam • Z)‖ ≤
      C₀ * (1 + M * K) ^ 4 * (‖X‖ + ‖Y‖) ^ 4 := by
    rw [bchSlerp_def]; change ‖bch X (lam • Z) - bchCubic X (lam • Z)‖ ≤ _
    have h := hBchBound X (lam • Z) (lt_of_lt_of_le hXn1 (min_le_right _ _))
      (lt_of_lt_of_le hlamZ_lt (min_le_right _ _))
    have hsum_le : ‖X‖ + ‖lam • Z‖ ≤ (1 + M * K) * (‖X‖ + ‖Y‖) := by
      rw [norm_smul, Real.norm_eq_abs]
      have hmz : |lam| * ‖Z‖ ≤ M * K * (‖X‖ + ‖Y‖) :=
        (mul_le_mul hlam hZ_norm (norm_nonneg _) hM).trans_eq (by ring)
      linarith [(le_add_of_nonneg_right (norm_nonneg Y) : ‖X‖ ≤ ‖X‖ + ‖Y‖)]
    calc ‖bch X (lam • Z) - bchCubic X (lam • Z)‖ ≤ C₀ * (‖X‖ + ‖lam • Z‖) ^ 4 := h
      _ ≤ C₀ * ((1 + M * K) * (‖X‖ + ‖Y‖)) ^ 4 := by gcongr
      _ = C₀ * (1 + M * K) ^ 4 * (‖X‖ + ‖Y‖) ^ 4 := by ring
  have hStep2 : ‖bchCubic X (lam • Z) - bchCubic X (lam • Z₃)‖ ≤ 4 * M * C₀ * (‖X‖ + ‖Y‖) ^ 4 := by
    have h := norm_bchCubic_sub_right_le (X := X) (B₁ := lam • Z) (B₂ := lam • Z₃)
      (le_trans hXn1.le (min_le_left _ _)) (le_trans hlamZ_lt.le (min_le_left _ _)) hlamZ₃_le
    rw [← smul_sub, norm_smul, Real.norm_eq_abs] at h
    calc ‖bchCubic X (lam • Z) - bchCubic X (lam • Z₃)‖ ≤ 4 * (|lam| * ‖Z - Z₃‖) := h
      _ ≤ 4 * (M * (C₀ * (‖X‖ + ‖Y‖) ^ 4)) := by gcongr
      _ = 4 * M * C₀ * (‖X‖ + ‖Y‖) ^ 4 := by ring
  have hStep3 := norm_slerp_bchCubic_err_le hlam hs_lt.le
  rw [show bchSlerp lam X Y - ((1 - lam) • X + lam • Y +
        (lam * (1 - lam) / 12) • qComm (Y - X) (qComm X Y)) =
      (bchSlerp lam X Y - bchCubic X (lam • Z)) +
        (bchCubic X (lam • Z) - bchCubic X (lam • Z₃)) +
        (bchCubic X (lam • Z₃) - ((1 - lam) • X + lam • Y +
          (lam * (1 - lam) / 12) • qComm (Y - X) (qComm X Y))) by abel]
  grw [norm_add_le, norm_add_le, hStep1, hStep2, hStep3]; linarith

/-- Fixed-`lam` `IsBigO` version of the cubic BCH expansion of SLERP. -/
theorem isBigO_bchSlerp_sub_cubic (lam : ℝ) :
    (fun p : ℍ × ℍ ↦ bchSlerp lam p.1 p.2 -
        ((1 - lam) • p.1 + lam • p.2 +
          (lam * (1 - lam) / 12) • qComm (p.2 - p.1) (qComm p.1 p.2)))
      =O[𝓝 ((0, 0) : ℍ × ℍ)] fun p ↦ (‖p.1‖ + ‖p.2‖) ^ 4 := by
  obtain ⟨C, _, δ, hδ, h⟩ := exists_cubic_bchSlerp_bound (abs_nonneg lam)
  rw [Asymptotics.isBigO_iff]; refine ⟨C, ?_⟩
  have h1 : ∀ᶠ p : ℍ × ℍ in 𝓝 (0, 0), ‖p.1‖ < δ :=
    continuous_fst.continuousAt.norm.eventually_lt continuousAt_const (by simpa using hδ)
  have h2 : ∀ᶠ p : ℍ × ℍ in 𝓝 (0, 0), ‖p.2‖ < δ :=
    continuous_snd.continuousAt.norm.eventually_lt continuousAt_const (by simpa using hδ)
  filter_upwards [h1, h2] with p hp1 hp2
  rw [Real.norm_of_nonneg (by positivity)]; exact h lam le_rfl p.1 p.2 hp1 hp2

/-- Uniform cubic remainder bound for `bchSlerpRem`: the quadratic term vanishes, so for `|lam| ≤ M`
and `‖X‖, ‖Y‖ < δ`, `‖bchSlerpRem lam X Y‖ ≤ C * (‖X‖ + ‖Y‖) ^ 3`. -/
theorem exists_bchSlerpRem_bound {M : ℝ} (hM : 0 ≤ M) :
    ∃ C ≥ 0, ∃ δ > 0, ∀ lam : ℝ, |lam| ≤ M → ∀ X Y : ℍ, ‖X‖ < δ → ‖Y‖ < δ →
      ‖bchSlerpRem lam X Y‖ ≤ C * (‖X‖ + ‖Y‖) ^ 3 := by
  obtain ⟨C₁, hC₁, δ₁, hδ₁, hcubic⟩ := exists_cubic_bchSlerp_bound hM
  refine ⟨C₁ + (M * (1 + M) / 3), by positivity, min (1 / 2) δ₁, lt_min (by norm_num) hδ₁,
    fun lam hlam X Y hXn hYn ↦ ?_⟩
  have hs_lt : ‖X‖ + ‖Y‖ < 1 := by
    have h1 := lt_of_lt_of_le hXn (min_le_left _ _)
    have h2 := lt_of_lt_of_le hYn (min_le_left _ _)
    linarith
  have hcub := hcubic lam hlam X Y (lt_of_lt_of_le hXn (min_le_right _ _))
    (lt_of_lt_of_le hYn (min_le_right _ _))
  have hs0 : 0 ≤ ‖X‖ + ‖Y‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hpow4 : (‖X‖ + ‖Y‖) ^ 4 ≤ (‖X‖ + ‖Y‖) ^ 3 := by nlinarith [pow_nonneg hs0 3]
  have hqcomm : ‖(lam * (1 - lam) / 12) • qComm (Y - X) (qComm X Y)‖ ≤
      (M * (1 + M) / 3) * (‖X‖ + ‖Y‖) ^ 3 := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 12)]
    have h1m : |1 - lam| ≤ 1 + M := (abs_sub 1 lam).trans (by rw [abs_one]; linarith)
    have hYX : ‖Y - X‖ ≤ ‖X‖ + ‖Y‖ := (norm_sub_le Y X).trans_eq (add_comm _ _)
    have hXs : ‖X‖ ≤ ‖X‖ + ‖Y‖ := le_add_of_nonneg_right (norm_nonneg _)
    have hYs : ‖Y‖ ≤ ‖X‖ + ‖Y‖ := le_add_of_nonneg_left (norm_nonneg _)
    have hq_cube : ‖qComm (Y - X) (qComm X Y)‖ ≤ 4 * (‖X‖ + ‖Y‖) ^ 3 :=
      (norm_qComm_qComm_le (Y - X) X Y).trans (by
        calc 4 * ‖Y - X‖ * ‖X‖ * ‖Y‖ ≤ 4 * (‖X‖ + ‖Y‖) * (‖X‖ + ‖Y‖) * (‖X‖ + ‖Y‖) := by gcongr
          _ = 4 * (‖X‖ + ‖Y‖) ^ 3 := by ring)
    calc |lam| * |1 - lam| / 12 * ‖qComm (Y - X) (qComm X Y)‖
        ≤ (M * (1 + M) / 12) * (4 * (‖X‖ + ‖Y‖) ^ 3) := by gcongr
      _ = (M * (1 + M) / 3) * (‖X‖ + ‖Y‖) ^ 3 := by ring
  rw [show bchSlerpRem lam X Y = (bchSlerp lam X Y - ((1 - lam) • X + lam • Y +
        (lam * (1 - lam) / 12) • qComm (Y - X) (qComm X Y))) +
      (lam * (1 - lam) / 12) • qComm (Y - X) (qComm X Y) by rw [bchSlerpRem_def]; abel]
  grw [norm_add_le, hcub, hqcomm, hpow4]; ring_nf; rfl

/-- Fixed-`lam` `IsBigO` cubic remainder bound for `bchSlerpRem`. -/
theorem isBigO_bchSlerpRem_cube (lam : ℝ) :
    (fun p : ℍ × ℍ ↦ bchSlerpRem lam p.1 p.2)
      =O[𝓝 ((0, 0) : ℍ × ℍ)] fun p ↦ (‖p.1‖ + ‖p.2‖) ^ 3 := by
  obtain ⟨C, _, δ, hδ, h⟩ := exists_bchSlerpRem_bound (abs_nonneg lam)
  rw [Asymptotics.isBigO_iff]; refine ⟨C, ?_⟩
  have h1 : ∀ᶠ p : ℍ × ℍ in 𝓝 (0, 0), ‖p.1‖ < δ :=
    continuous_fst.continuousAt.norm.eventually_lt continuousAt_const (by simpa using hδ)
  have h2 : ∀ᶠ p : ℍ × ℍ in 𝓝 (0, 0), ‖p.2‖ < δ :=
    continuous_snd.continuousAt.norm.eventually_lt continuousAt_const (by simpa using hδ)
  filter_upwards [h1, h2] with p hp1 hp2
  rw [Real.norm_of_nonneg (by positivity)]; exact h lam le_rfl p.1 p.2 hp1 hp2

/-! ### 5. Affine Stability (`lem:q_affine_stability`) -/

/-- **Affine stability** (uniform bounded-`lam` version): if $X(h), Y(h) = O(|h|^m)$ with
$m \ge 1$, then uniformly for $|\lambda| \le M$,
$\|\mathcal{S}_\lambda(X(h), Y(h)) - ((1 - \lambda) X(h) + \lambda Y(h))\| \le C |h|^{3m}$ near
$h = 0$. -/
theorem bchSlerp_affine_stability_uniform {m : ℕ} (hm : 1 ≤ m) {X Y : ℝ → ℍ}
    (hX : X =O[𝓝 (0 : ℝ)] fun h ↦ |h| ^ m) (hY : Y =O[𝓝 (0 : ℝ)] fun h ↦ |h| ^ m)
    {M : ℝ} (hM : 0 ≤ M) :
    ∃ C ≥ 0, ∀ᶠ h in 𝓝 (0 : ℝ), ∀ lam : ℝ, |lam| ≤ M →
      ‖bchSlerp lam (X h) (Y h) - ((1 - lam) • X h + lam • Y h)‖ ≤ C * |h| ^ (3 * m) := by
  obtain ⟨C₀, hC₀, δ, hδ, hrem⟩ := exists_bchSlerpRem_bound hM
  obtain ⟨cX, hcX⟩ := hX.bound; obtain ⟨cY, hcY⟩ := hY.bound
  set C₁ := max cX 0; set C₂ := max cY 0
  have htend_pow : Tendsto (fun h : ℝ ↦ |h| ^ m) (𝓝 0) (𝓝 0) :=
    (continuous_abs.pow m).tendsto' 0 0 (by simp [zero_pow (Nat.ne_of_gt hm)])
  have hXδ : ∀ᶠ h in 𝓝 (0 : ℝ), ‖X h‖ < δ :=
    (hX.trans_tendsto htend_pow).norm.eventually_lt tendsto_const_nhds (by simpa using hδ)
  have hYδ : ∀ᶠ h in 𝓝 (0 : ℝ), ‖Y h‖ < δ :=
    (hY.trans_tendsto htend_pow).norm.eventually_lt tendsto_const_nhds (by simpa using hδ)
  refine ⟨C₀ * (C₁ + C₂) ^ 3, by positivity, ?_⟩
  filter_upwards [hcX, hcY, hXδ, hYδ] with h hXh hYh hXn hYn lam hlam
  have hn1 : ‖X h‖ ≤ C₁ * |h| ^ m := by
    rw [Real.norm_of_nonneg (by positivity)] at hXh
    exact hXh.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hn2 : ‖Y h‖ ≤ C₂ * |h| ^ m := by
    rw [Real.norm_of_nonneg (by positivity)] at hYh
    exact hYh.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hcube : (‖X h‖ + ‖Y h‖) ^ 3 ≤ (C₁ + C₂) ^ 3 * |h| ^ (3 * m) := by
    have hsum : ‖X h‖ + ‖Y h‖ ≤ (C₁ + C₂) * |h| ^ m := by linarith
    calc (‖X h‖ + ‖Y h‖) ^ 3 ≤ ((C₁ + C₂) * |h| ^ m) ^ 3 :=
          pow_le_pow_left₀ (add_nonneg (norm_nonneg _) (norm_nonneg _)) hsum 3
      _ = (C₁ + C₂) ^ 3 * |h| ^ (3 * m) := by rw [mul_pow, ← pow_mul, mul_comm m 3]
  calc ‖bchSlerp lam (X h) (Y h) - ((1 - lam) • X h + lam • Y h)‖
      = ‖bchSlerpRem lam (X h) (Y h)‖ := rfl
    _ ≤ C₀ * (‖X h‖ + ‖Y h‖) ^ 3 := hrem lam hlam (X h) (Y h) hXn hYn
    _ ≤ C₀ * ((C₁ + C₂) ^ 3 * |h| ^ (3 * m)) := by gcongr
    _ = C₀ * (C₁ + C₂) ^ 3 * |h| ^ (3 * m) := by ring

/-- Fixed-`lam` `IsBigO` version of affine stability (`lem:q_affine_stability`). -/
theorem isBigO_bchSlerpRem_of_isBigO {m : ℕ} (hm : 1 ≤ m) {X Y : ℝ → ℍ}
    (hX : X =O[𝓝 (0 : ℝ)] fun h ↦ |h| ^ m) (hY : Y =O[𝓝 (0 : ℝ)] fun h ↦ |h| ^ m)
    (lam : ℝ) :
    (fun h ↦ bchSlerp lam (X h) (Y h) - ((1 - lam) • X h + lam • Y h))
      =O[𝓝 (0 : ℝ)] fun h ↦ |h| ^ (3 * m) := by
  obtain ⟨C, _, hEv⟩ := bchSlerp_affine_stability_uniform hm hX hY (abs_nonneg lam)
  rw [Asymptotics.isBigO_iff]; refine ⟨C, ?_⟩
  filter_upwards [hEv] with h hh; rw [Real.norm_of_nonneg (by positivity)]; exact hh lam le_rfl

/-! ### 6. Collinear Exactness and Diagonal First-Derivative Vanishing -/

/-- Exact affine linearity of `bchSlerp` on commuting arguments with `‖Y - X‖ < Real.log 2` and
`‖(1 - lam) • X + lam • Y‖ < Real.log 2`. -/
theorem bchSlerp_eq_affine_of_commute {lam : ℝ} {X Y : ℍ} (hcomm : Commute X Y)
    (h1 : ‖Y - X‖ < Real.log 2) (h2 : ‖(1 - lam) • X + lam • Y‖ < Real.log 2) :
    bchSlerp lam X Y = (1 - lam) • X + lam • Y := by
  have hinner : bch (-X) Y = Y - X := by
    rw [bch_commute_eq_add hcomm.neg_left (by rwa [show -X + Y = Y - X by abel])]; abel
  have hcomm2 : Commute X (lam • (Y - X)) := (hcomm.sub_right (Commute.refl X)).smul_right lam
  have hsum : X + lam • (Y - X) = (1 - lam) • X + lam • Y := by
    rw [sub_smul, one_smul, smul_sub]; abel
  rw [bchSlerp_def, hinner, bch_commute_eq_add hcomm2 (by rwa [hsum]), hsum]

/-- Vanishing of `bchSlerpRem` on small commuting arguments. -/
theorem bchSlerpRem_eq_zero_of_commute {lam : ℝ} {X Y : ℍ} (hcomm : Commute X Y)
    (h1 : ‖Y - X‖ < Real.log 2) (h2 : ‖(1 - lam) • X + lam • Y‖ < Real.log 2) :
    bchSlerpRem lam X Y = 0 := by
  rw [bchSlerpRem_def, bchSlerp_eq_affine_of_commute hcomm h1 h2, sub_self]

/-- Exact affine linearity of `bchSlerp` on commuting pure imaginary arguments in the unit ball. -/
theorem bchSlerp_eq_affine_of_commute_of_re_eq_zero {lam : ℝ} {X Y : ℍ} (hcomm : Commute X Y)
    (hX : X.re = 0) (hY : Y.re = 0) (h1 : ‖Y - X‖ < 1) (h2 : ‖(1 - lam) • X + lam • Y‖ < 1) :
    bchSlerp lam X Y = (1 - lam) • X + lam • Y := by
  have hinner : bch (-X) Y = Y - X := by
    rw [bch_commute_eq_add_of_re_eq_zero hcomm.neg_left (by simp [hX]) hY
      (by rwa [show -X + Y = Y - X by abel])]; abel
  have hcomm2 : Commute X (lam • (Y - X)) := (hcomm.sub_right (Commute.refl X)).smul_right lam
  have hsum : X + lam • (Y - X) = (1 - lam) • X + lam • Y := by
    rw [sub_smul, one_smul, smul_sub]; abel
  rw [bchSlerp_def, hinner, bch_commute_eq_add_of_re_eq_zero hcomm2 hX (by simp [hX, hY])
    (by rwa [hsum]), hsum]

/-- Exact affine linearity of `bchSlerp` on collinear scalar multiples `X = a • V`, `Y = b • V`. -/
theorem bchSlerp_smul_eq_affine {lam a b : ℝ} {V : ℍ}
    (h1 : ‖(b - a) • V‖ < Real.log 2) (h2 : ‖((1 - lam) * a + lam * b) • V‖ < Real.log 2) :
    bchSlerp lam (a • V) (b • V) = ((1 - lam) * a + lam * b) • V := by
  have hcomm : Commute (a • V) (b • V) := ((Commute.refl V).smul_left a).smul_right b
  have haff : (1 - lam) • (a • V) + lam • (b • V) = ((1 - lam) * a + lam * b) • V := by
    rw [smul_smul, smul_smul, ← add_smul]
  rw [← haff]
  exact bchSlerp_eq_affine_of_commute hcomm (by rwa [← sub_smul]) (by rwa [haff])

private lemma analyticAt_bch_left_fixed {X : ℍ} (hX : ‖X‖ < Real.log 2) :
    AnalyticAt ℝ (fun u : ℍ ↦ bch X u) 0 := by
  let +nondep : NormedAlgebra ℚ ℍ := .restrictScalars ℚ ℝ ℍ
  have hball : ‖NormedSpace.exp X * NormedSpace.exp 0 - 1‖ < 1 := by
    rw [NormedSpace.exp_zero, mul_one]
    have hle := norm_exp_sub_one_le_real_exp_sub_one X
    have hexp_lt : Real.exp ‖X‖ < 2 :=
      (Real.exp_lt_exp.mpr hX).trans_eq (Real.exp_log (by norm_num))
    linarith
  have hmem : NormedSpace.exp X * NormedSpace.exp 0 ∈ Metric.eball (1 : ℍ) 1 := by
    rw [Metric.mem_eball, edist_dist, dist_eq_norm, ENNReal.ofReal_lt_one]; exact hball
  have hlog : AnalyticAt ℝ (NormedSpace.log : ℍ → ℍ) (NormedSpace.exp X * NormedSpace.exp 0) :=
    (NormedSpace.log_hasFPowerSeriesOnBall ℝ ℍ).analyticAt_of_mem hmem
  simpa only [bch_def, Function.comp_def, Pi.mul_apply] using
    hlog.comp_of_eq (analyticAt_const.mul (NormedSpace.exp_analytic 0)) rfl

private lemma analyticAt_bch_diag_inner (X : ℍ) :
    AnalyticAt ℝ (fun Δ : ℍ ↦ bch (-X) (X + Δ)) 0 := by
  let +nondep : NormedAlgebra ℚ ℍ := .restrictScalars ℚ ℝ ℍ
  have h1 : NormedSpace.exp (-X) * NormedSpace.exp (X + 0) = 1 := by
    rw [add_zero, ← NormedSpace.exp_add_of_commute (Commute.refl X).neg_left, neg_add_cancel,
      NormedSpace.exp_zero]
  have hlog : AnalyticAt ℝ (NormedSpace.log : ℍ → ℍ)
      (NormedSpace.exp (-X) * NormedSpace.exp (X + 0)) := by
    rw [h1]; exact NormedSpace.analyticAt_log_one ℝ ℍ
  have hcomp := hlog.comp_of_eq (analyticAt_const.mul ((NormedSpace.exp_analytic (X + 0)).comp_of_eq
    (analyticAt_const.add analyticAt_id) rfl)) rfl
  convert hcomp using 1; rfl

/-- First Fréchet derivative of `Δ ↦ bchSlerp lam X (X + Δ)` at `Δ = 0`:
for every `X` with `‖X‖ < Real.log 2` and every `lam : ℝ`, the derivative at `Δ = 0` is
`lam • id`. -/
theorem hasFDerivAt_bchSlerp_diag {lam : ℝ} {X : ℍ} (hX : ‖X‖ < Real.log 2) :
    HasFDerivAt (fun Δ : ℍ ↦ bchSlerp lam X (X + Δ)) (lam • ContinuousLinearMap.id ℝ ℍ) 0 := by
  let +nondep : NormedAlgebra ℚ ℍ := .restrictScalars ℚ ℝ ℍ
  let outer : ℍ → ℍ := fun u ↦ bch X u
  let inner : ℍ → ℍ := fun Δ ↦ bch (-X) (X + Δ)
  have houter := (analyticAt_bch_left_fixed hX).differentiableAt.hasFDerivAt
  have hinner := (analyticAt_bch_diag_inner X).differentiableAt.hasFDerivAt
  have hinner0 : inner 0 = 0 := by simp [inner]
  have houter0 : HasFDerivAt outer (fderiv ℝ outer 0) (inner 0) := by rwa [hinner0]
  have hcomp_one := houter0.comp (0 : ℍ) hinner
  have hev_id : (fun Δ : ℍ ↦ outer (inner Δ)) =ᶠ[𝓝 (0 : ℍ)] fun Δ ↦ X + Δ := by
    have hana : AnalyticAt ℝ (fun Δ : ℍ ↦ NormedSpace.exp (-X) * NormedSpace.exp (X + Δ)) 0 :=
      analyticAt_const.mul ((NormedSpace.exp_analytic (X + 0)).comp_of_eq
        (analyticAt_const.add analyticAt_id) rfl)
    have h0 : ‖NormedSpace.exp (-X) * NormedSpace.exp (X + 0) - 1‖ < 1 := by
      rw [add_zero, ← NormedSpace.exp_add_of_commute (Commute.refl X).neg_left, neg_add_cancel,
        NormedSpace.exp_zero, sub_self, norm_zero]; exact zero_lt_one
    have hball1 : ∀ᶠ Δ : ℍ in 𝓝 0, ‖NormedSpace.exp (-X) * NormedSpace.exp (X + Δ) - 1‖ < 1 :=
      (hana.continuousAt.sub continuousAt_const).norm.eventually_lt continuousAt_const h0
    have hball2 : ∀ᶠ Δ : ℍ in 𝓝 0, ‖X + Δ‖ < Real.log 2 :=
      (continuous_const.add continuous_id).continuousAt.norm.eventually_lt
        continuousAt_const (by simpa using hX)
    filter_upwards [hball1, hball2] with Δ hΔ1 hΔ2
    dsimp only [outer, inner]
    rw [bch_def, bch_def, exp_log_of_norm_sub_one_lt_one hΔ1, ← mul_assoc,
      ← NormedSpace.exp_add_of_commute (Commute.refl X).neg_right, add_neg_cancel,
      NormedSpace.exp_zero, one_mul]
    exact log_exp_of_norm_lt hΔ2
  have hcomp_eq : (fderiv ℝ outer 0).comp (fderiv ℝ inner 0) = ContinuousLinearMap.id ℝ ℍ :=
    hcomp_one.unique (((hasFDerivAt_id (0 : ℍ)).const_add X).congr_of_eventuallyEq hev_id)
  have houter_smul : HasFDerivAt outer (fderiv ℝ outer 0) (lam • inner 0) := by
    simpa [hinner0] using houter
  have hsmul_inner : HasFDerivAt (fun Δ : ℍ ↦ lam • inner Δ) (lam • fderiv ℝ inner 0) 0 :=
    hinner.const_smul lam
  have hfinal := houter_smul.comp (0 : ℍ) hsmul_inner
  rw [ContinuousLinearMap.comp_smul, hcomp_eq] at hfinal
  convert hfinal; rfl

/-- Vanishing of the first Fréchet derivative of `Δ ↦ bchSlerpRem lam X (X + Δ)` at `Δ = 0`
for every `X` with `‖X‖ < Real.log 2` and every `lam : ℝ`. -/
theorem hasFDerivAt_bchSlerpRem_diag_zero {lam : ℝ} {X : ℍ} (hX : ‖X‖ < Real.log 2) :
    HasFDerivAt (fun Δ : ℍ ↦ bchSlerpRem lam X (X + Δ)) (0 : ℍ →L[ℝ] ℍ) 0 := by
  have h1 := hasFDerivAt_bchSlerp_diag (lam := lam) hX
  have h2 : HasFDerivAt (fun Δ : ℍ ↦ (1 - lam) • X + lam • (X + Δ))
      (lam • ContinuousLinearMap.id ℝ ℍ) 0 := by
    have heq : (fun Δ : ℍ ↦ (1 - lam) • X + lam • (X + Δ)) = fun Δ ↦ X + lam • Δ := by
      funext Δ; rw [sub_smul, one_smul, smul_add]; abel
    rw [heq]; exact (((hasFDerivAt_id (0 : ℍ)).const_smul lam).const_add X)
  convert h1.sub h2 using 2 <;> simp [bchSlerpRem_def]

/-- Neighborhood version of diagonal first-derivative vanishing: for any `lam₀ : ℝ`, for
`(lam, X)` in a neighborhood of `(lam₀, 0)`, the Fréchet derivative of
`Δ ↦ bchSlerpRem lam X (X + Δ)` at `Δ = 0` vanishes. -/
theorem eventually_hasFDerivAt_bchSlerpRem_diag_zero (lam₀ : ℝ) :
    ∀ᶠ p : ℝ × ℍ in 𝓝 (lam₀, 0),
      HasFDerivAt (fun Δ : ℍ ↦ bchSlerpRem p.1 p.2 (p.2 + Δ)) (0 : ℍ →L[ℝ] ℍ) 0 := by
  have hX : ∀ᶠ p : ℝ × ℍ in 𝓝 (lam₀, 0), ‖p.2‖ < Real.log 2 :=
    continuous_snd.continuousAt.norm.eventually_lt continuousAt_const
      (by simpa using Real.log_pos (by norm_num))
  filter_upwards [hX] with p hp; exact hasFDerivAt_bchSlerpRem_diag_zero hp

end Papers.arxiv_2606_12833
