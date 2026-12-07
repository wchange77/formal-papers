module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Oslandsbotn, Zeljko Kereta,
   Valeriya Naumova, Yoav Freund, Alexander Cloninger, "StreaMRAK a Streaming Multi-Resolution
   Adaptive Kernel Algorithm", arXiv:2108.10411 (v1), https://arxiv.org/abs/2108.10411. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_10411.DoublingDimension
public import Papers.arxiv_2108_10411.DampedCoverTree
public import Papers.arxiv_2108_10411.KernelPyramid
public import Papers.arxiv_2108_10411.Convergence
public import PaperLib.NumericalAnalysis.ScatteredData.GaussianStability

import Mathlib.LinearAlgebra.Matrix.Gershgorin

/-!
# Spectral Convergence Rate Bounds for the Laplacian Pyramid (`StreaMRAK`)

This module formalizes the two-regime spectral convergence rate bounds for the full-KRR Laplacian
pyramid (LP) estimator of Andreas Oslandsbotn, Željko Kereta, Valeriya Naumova, Yoav Freund, and
Alexander Cloninger, *"StreaMRAK a Streaming Multi-Resolution Adaptive Kernel Algorithm"*
(`arXiv:2108.10411v1`), under standard Lean axioms:

1. **Dyadic Wendland separation-distance rate bounds and optimal resolution levels**: dyadic-level
   constants `wendlandLevelC1`, `wendlandLevelC2`, and `wendlandLevelBound`, exact specialization
   `wendland_bound_level_eq` of Wendland's minimum-eigenvalue bound
   `RadialBasis.wendland_gaussian_minEigenvalue_bound` to bandwidth $r_l = 2^{-l} r_0$, the
   resulting LP contraction bound `lp_krr_wendland_rate_bound`, Wendland's a fortiori constants
   (`wendlandAFortioriC1`, `wendlandAFortioriC2`), optimal resolution levels
   (`wendlandOptimalLevel`, `wendlandAFortioriOptimalLevel`), logarithmic decompositions
   (`wendlandOptimalLevel_eq`, `wendlandAFortioriOptimalLevel_eq`), and global maximizer and strict
   monotonicity properties (`wendlandLevelBound_le_optimalLevel`,
   `wendlandLevelBound_strictMonoOn_optimalLevel`).
2. **Gershgorin diagonal-dominance tail bounds and large-level convergence rates**: Hermitian
   Gershgorin eigenvalue localization (`hermitian_gershgorin_eigenvalue_bound`,
   `gershgorin_minEigenvalue_ge`, `gershgorin_minEigenvalue_gt`), dyadic annulus Gaussian
   off-diagonal row-sum decay (`gershgorinG`, `gershgorinC3`, `gaussian_offDiag_sum_lt`), the
   sharp repaired large-level contraction bound `lp_krr_gershgorin_rate_bound`, and two
   counterexamples (`lp_thm_5_2_second_bound_counterexample_large_level`,
   `lp_thm_5_2_second_bound_counterexample_neg_rhs`) to the un-halved exponent and insufficient
   level threshold in the printed second rate formula.

## Main declarations

* `wendlandLevelC1`, `wendlandLevelC1_def`, `wendlandLevelC1_pos`, `wendlandLevelC2`,
  `wendlandLevelC2_def`, `wendlandLevelC2_pos`, `wendlandLevelBound`, `wendlandLevelBound_def`,
  `wendlandLevelBound_zero`, `wendlandLevelBound_pos`, `wendland_bound_level_eq`,
  `wendland_gaussian_minEigenvalue_level_bound`, `lp_krr_wendland_rate_bound`.
* `wendlandAFortioriC1`, `wendlandAFortioriC2`, `wendlandOptimalLevel`,
  `wendlandAFortioriOptimalLevel`, `wendlandOptimalLevel_eq`, `wendlandAFortioriOptimalLevel_eq`,
  `wendlandLevelBound_le_optimalLevel`, `wendlandLevelBound_strictMonoOn_optimalLevel`.
* `hermitian_gershgorin_eigenvalue_bound`, `gershgorin_minEigenvalue_ge`,
  `gershgorin_minEigenvalue_gt`, `gershgorinG`, `gershgorinC3`, `exp_gershgorinC3`,
  `gershgorinG_eq_sq_div`, `add_one_le_gershgorinG_of_logb_le`, `gaussian_offDiag_sum_lt`,
  `lp_krr_gershgorin_rate_bound`, `lp_thm_5_2_second_bound_counterexample_large_level`,
  `lp_thm_5_2_second_bound_counterexample_neg_rhs`.

## Source correspondence

`manuscript.tex` and `Appendix.tex` (`arXiv:2108.10411v1`):
* Section 5.3, `Theorem 5.2`, `Eq. (5.4)` (`manuscript.tex:594-605`) & `Appendix C.2`
  (`Appendix.tex:214-235`): `wendlandLevelC1`, `wendlandLevelC2`, `wendlandLevelBound`,
  `wendland_bound_level_eq`, `wendland_gaussian_minEigenvalue_level_bound`,
  `lp_krr_wendland_rate_bound`.
* `Appendix C.2`, `Remark C.1` (`Appendix.tex:236-239`) & `Corollary C.1`
  (`Appendix.tex:241-253`): `wendlandAFortioriC1`, `wendlandAFortioriC2`,
  `wendlandOptimalLevel`, `wendlandAFortioriOptimalLevel`, `wendlandOptimalLevel_eq`,
  `wendlandAFortioriOptimalLevel_eq`, `wendlandLevelBound_le_optimalLevel`,
  `wendlandLevelBound_strictMonoOn_optimalLevel`.
* Section 5.3, `Theorem 5.2`, `Eq. (5.5)` (`manuscript.tex:607-613`) & `Appendix C.2`,
  `Eq. (C.6)`–`(C.10)` (`Appendix.tex:264-337`): `hermitian_gershgorin_eigenvalue_bound`,
  `gershgorin_minEigenvalue_ge`, `gershgorin_minEigenvalue_gt`, `gershgorinG`, `gershgorinC3`,
  `gershgorinG_eq_sq_div`, `add_one_le_gershgorinG_of_logb_le`, `gaussian_offDiag_sum_lt`,
  `lp_krr_gershgorin_rate_bound`, `lp_thm_5_2_second_bound_counterexample_large_level`,
  `lp_thm_5_2_second_bound_counterexample_neg_rhs`.

## Formalization Notes

Two discrepancies in `arXiv:2108.10411v1` Section 5.3 / Appendix C.2 are witnessed here (see
`README.md#formalization-notes`, item 2):
1. **Missing factor of $1/2$ in the exponent of Eq. (5.5)**: `Appendix.tex:309` uses the false
   inequality $\mathrm{e}^1 \ge 2^{1 + 1/\ln 2}$ (actually $2^{1 + 1/\ln 2} = 2\mathrm{e} >
   \mathrm{e}$), dropping a $2^{-T/2}$ factor and yielding $-g(l)$ instead of $-g(l)/2$ in
   `manuscript.tex:609` and `Appendix.tex:326, 330, 334`. At $D = 1, n = 2, r_0 = \delta =
   \lambda = 1, l = 2$, the printed bound fails
   (`lp_thm_5_2_second_bound_counterexample_large_level`); the sharp bound with $-g(l)/2$ is
   proved in `gaussian_offDiag_sum_lt` and `lp_krr_gershgorin_rate_bound`.
2. **Insufficient level threshold and denominator positivity in Eq. (5.5)**: `manuscript.tex:607`
   and `Appendix.tex:306, 337` assume only $l > \log_2(\sqrt{D/2}(r_0/\delta))$ ($T^* > D$), which
   neither guarantees $D - T \le -1$ (needed for $\sum_{t=0}^\infty 2^{t(D-T)} \le 2$) nor ensures
   positivity of the denominator $1 + (1 - 2^{\dots}) / (n\lambda)$ in `Appendix.tex:334`
   (`lp_thm_5_2_second_bound_counterexample_neg_rhs`). Requiring $D + 1 \le g(l)$ and
   $2^{1 + (C_3 D - g(l)/2)/\ln 2} < 1 + n\lambda$ repairs both issues
   (`lp_krr_gershgorin_rate_bound`).
-/

@[expose] public section

open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2108_10411

/-! ### 1. Dyadic Wendland Stability Constants, Rate Bound, and Optimal Scale Level -/

section WendlandRateBounds

/-- Dyadic-level Wendland prefactor constant
$C_{1,D}(r_0, \delta) = \frac{1}{2}(6\sqrt{2})^D \Gamma(D/2 + 1)^{\frac{D-1}{D+1}}
(\frac{\pi}{9})^{\frac{D}{D+1}} (\frac{r_0}{\delta})^D$. -/
noncomputable def wendlandLevelC1 (D : ℕ) (r₀ δ : ℝ) : ℝ :=
  (1 / 2) * (6 * Real.sqrt 2) ^ D *
    (Real.Gamma ((D : ℝ) / 2 + 1)) ^ (((D : ℝ) - 1) / ((D : ℝ) + 1)) *
    (Real.pi / 9) ^ ((D : ℝ) / ((D : ℝ) + 1)) * (r₀ / δ) ^ D

/-- Definitional unfolding of `wendlandLevelC1`. -/
theorem wendlandLevelC1_def (D : ℕ) (r₀ δ : ℝ) :
    wendlandLevelC1 D r₀ δ =
      (1 / 2) * (6 * Real.sqrt 2) ^ D *
        (Real.Gamma ((D : ℝ) / 2 + 1)) ^ (((D : ℝ) - 1) / ((D : ℝ) + 1)) *
        (Real.pi / 9) ^ ((D : ℝ) / ((D : ℝ) + 1)) * (r₀ / δ) ^ D := rfl

/-- Strict positivity of `wendlandLevelC1` for $r_0 > 0$ and $\delta > 0$. -/
theorem wendlandLevelC1_pos (D : ℕ) {r₀ δ : ℝ} (hr₀ : 0 < r₀) (hδ : 0 < δ) :
    0 < wendlandLevelC1 D r₀ δ := by
  rw [wendlandLevelC1_def]
  have hgam : 0 < Real.Gamma ((D : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hgp : 0 < (Real.Gamma ((D : ℝ) / 2 + 1)) ^ (((D : ℝ) - 1) / ((D : ℝ) + 1)) :=
    Real.rpow_pos_of_pos hgam _
  have hpp : 0 < (Real.pi / 9) ^ ((D : ℝ) / ((D : ℝ) + 1)) :=
    Real.rpow_pos_of_pos (by positivity) _
  positivity

/-- Dyadic-level Wendland exponential decay constant
$C_{2,D}(r_0, \delta) = 1152 \bigl(\frac{\pi \Gamma(D/2 + 1)^2}{9}\bigr)^{\frac{2}{D+1}}
(\frac{r_0}{\delta})^2$. -/
noncomputable def wendlandLevelC2 (D : ℕ) (r₀ δ : ℝ) : ℝ :=
  1152 * (Real.pi * (Real.Gamma ((D : ℝ) / 2 + 1)) ^ 2 / 9) ^ ((2 : ℝ) / ((D : ℝ) + 1)) *
    (r₀ / δ) ^ 2

/-- Definitional unfolding of `wendlandLevelC2`. -/
theorem wendlandLevelC2_def (D : ℕ) (r₀ δ : ℝ) :
    wendlandLevelC2 D r₀ δ =
      1152 * (Real.pi * (Real.Gamma ((D : ℝ) / 2 + 1)) ^ 2 / 9) ^ ((2 : ℝ) / ((D : ℝ) + 1)) *
        (r₀ / δ) ^ 2 := rfl

/-- Strict positivity of `wendlandLevelC2` for $r_0 > 0$ and $\delta > 0$. -/
theorem wendlandLevelC2_pos (D : ℕ) {r₀ δ : ℝ} (hr₀ : 0 < r₀) (hδ : 0 < δ) :
    0 < wendlandLevelC2 D r₀ δ := by
  rw [wendlandLevelC2_def]
  have hgam : 0 < Real.Gamma ((D : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hbp : 0 < (Real.pi * (Real.Gamma ((D : ℝ) / 2 + 1)) ^ 2 / 9) ^ ((2 : ℝ) / ((D : ℝ) + 1)) :=
    Real.rpow_pos_of_pos (by positivity) _
  positivity

/-- Dyadic-level Wendland Gaussian lower bound
$B(l) = C_{1,D}(r_0, \delta) \, 2^{-D l} \exp(-C_{2,D}(r_0, \delta) \, 4^{-l})$. -/
noncomputable def wendlandLevelBound (D : ℕ) (r₀ δ l : ℝ) : ℝ :=
  wendlandLevelC1 D r₀ δ * (2 : ℝ) ^ (-(D : ℝ) * l) *
    Real.exp (-wendlandLevelC2 D r₀ δ * (4 : ℝ) ^ (-l))

/-- Definitional unfolding of `wendlandLevelBound`. -/
theorem wendlandLevelBound_def (D : ℕ) (r₀ δ l : ℝ) :
    wendlandLevelBound D r₀ δ l =
      wendlandLevelC1 D r₀ δ * (2 : ℝ) ^ (-(D : ℝ) * l) *
        Real.exp (-wendlandLevelC2 D r₀ δ * (4 : ℝ) ^ (-l)) := rfl

/-- Evaluation of `wendlandLevelBound` at level $l = 0$. -/
@[simp, grind =]
theorem wendlandLevelBound_zero (D : ℕ) (r₀ δ : ℝ) :
    wendlandLevelBound D r₀ δ 0 =
      wendlandLevelC1 D r₀ δ * Real.exp (-wendlandLevelC2 D r₀ δ) := by
  simp [wendlandLevelBound_def]

/-- Strict positivity of `wendlandLevelBound` for $r_0 > 0$ and $\delta > 0$. -/
theorem wendlandLevelBound_pos (D : ℕ) {r₀ δ : ℝ} (hr₀ : 0 < r₀) (hδ : 0 < δ) (l : ℝ) :
    0 < wendlandLevelBound D r₀ δ l := by
  rw [wendlandLevelBound_def]
  have hC1 : 0 < wendlandLevelC1 D r₀ δ := wendlandLevelC1_pos D hr₀ hδ
  have h2 : 0 < (2 : ℝ) ^ (-(D : ℝ) * l) := Real.rpow_pos_of_pos zero_lt_two _
  positivity

private lemma wendlandGaussianM_sq_eq (D : ℕ) :
    (RadialBasis.wendlandGaussianM D) ^ 2 =
      144 * (Real.pi * (Real.Gamma ((D : ℝ) / 2 + 1)) ^ 2 / 9) ^ ((2 : ℝ) / ((D : ℝ) + 1)) := by
  rw [RadialBasis.wendlandGaussianM_def]
  have hgam : 0 < Real.Gamma ((D : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  let B : ℝ := Real.pi * (Real.Gamma ((D : ℝ) / 2 + 1)) ^ 2 / 9
  have hB : 0 ≤ B := by positivity
  change (12 * B ^ ((1 : ℝ) / ((D : ℝ) + 1))) ^ 2 = 144 * B ^ ((2 : ℝ) / ((D : ℝ) + 1))
  rw [mul_pow, show (12 : ℝ) ^ 2 = 144 by norm_num, ← Real.rpow_natCast (B ^ _) 2,
    ← Real.rpow_mul hB, Nat.cast_ofNat, div_mul_eq_mul_div, one_mul]

private lemma wendlandLevelC2_eq_eight_mul_M_sq (D : ℕ) (r₀ δ : ℝ) :
    wendlandLevelC2 D r₀ δ = 8 * (RadialBasis.wendlandGaussianM D) ^ 2 * (r₀ / δ) ^ 2 := by
  rw [wendlandLevelC2_def, wendlandGaussianM_sq_eq]
  ring

private lemma wendlandGaussianC_mul_two_pow (D : ℕ) :
    RadialBasis.wendlandGaussianC D * (2 : ℝ) ^ D =
      (1 / 2) * (6 * Real.sqrt 2) ^ D *
        (Real.Gamma ((D : ℝ) / 2 + 1)) ^ (((D : ℝ) - 1) / ((D : ℝ) + 1)) *
        (Real.pi / 9) ^ ((D : ℝ) / ((D : ℝ) + 1)) := by
  have hgam : 0 < Real.Gamma ((D : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hD1 : (D : ℝ) + 1 ≠ 0 := by positivity
  have hpi9 : 0 ≤ Real.pi / 9 := by positivity
  let B : ℝ := Real.pi * (Real.Gamma ((D : ℝ) / 2 + 1)) ^ 2 / 9
  have hB : 0 ≤ B := by positivity
  have h2_32 : (2 : ℝ) ^ ((3 : ℝ) / 2) = 2 * Real.sqrt 2 := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add zero_lt_two,
      Real.rpow_one, ← Real.sqrt_eq_rpow]
  have h12_div : (12 : ℝ) / (2 : ℝ) ^ ((3 : ℝ) / 2) * 2 = 6 * Real.sqrt 2 := by
    rw [h2_32]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    field_simp [hne]
    linarith [hsq]
  have hpow_B : (B ^ ((1 : ℝ) / ((D : ℝ) + 1))) ^ D =
      (Real.pi / 9) ^ ((D : ℝ) / ((D : ℝ) + 1)) *
        (Real.Gamma ((D : ℝ) / 2 + 1)) ^ (2 * ((D : ℝ) / ((D : ℝ) + 1))) := by
    rw [← Real.rpow_natCast (B ^ ((1 : ℝ) / ((D : ℝ) + 1))) D, ← Real.rpow_mul hB,
      show ((1 : ℝ) / ((D : ℝ) + 1)) * (D : ℝ) = (D : ℝ) / ((D : ℝ) + 1) by ring]
    dsimp only [B]
    rw [show Real.pi * (Real.Gamma ((D : ℝ) / 2 + 1)) ^ 2 / 9 =
        (Real.pi / 9) * (Real.Gamma ((D : ℝ) / 2 + 1)) ^ 2 by ring,
      Real.mul_rpow hpi9 (sq_nonneg _), ← Real.rpow_natCast (Real.Gamma _) 2,
      ← Real.rpow_mul hgam.le]
    push_cast
    rfl
  have hpow_M : (RadialBasis.wendlandGaussianM D / (2 : ℝ) ^ ((3 : ℝ) / 2)) ^ D * (2 : ℝ) ^ D =
      (6 * Real.sqrt 2) ^ D * (Real.pi / 9) ^ ((D : ℝ) / ((D : ℝ) + 1)) *
        (Real.Gamma ((D : ℝ) / 2 + 1)) ^ (2 * ((D : ℝ) / ((D : ℝ) + 1))) := by
    rw [← mul_pow, RadialBasis.wendlandGaussianM_def]
    change (12 * B ^ ((1 : ℝ) / ((D : ℝ) + 1)) / (2 : ℝ) ^ ((3 : ℝ) / 2) * 2) ^ D = _
    rw [show 12 * B ^ ((1 : ℝ) / ((D : ℝ) + 1)) / (2 : ℝ) ^ ((3 : ℝ) / 2) * 2 =
        (12 / (2 : ℝ) ^ ((3 : ℝ) / 2) * 2) * B ^ ((1 : ℝ) / ((D : ℝ) + 1)) by ring,
      h12_div, mul_pow, hpow_B, mul_assoc]
  rw [RadialBasis.wendlandGaussianC_def, mul_assoc, hpow_M]
  have hgam_comb : (1 / (2 * Real.Gamma ((D : ℝ) / 2 + 1))) *
      (Real.Gamma ((D : ℝ) / 2 + 1)) ^ (2 * ((D : ℝ) / ((D : ℝ) + 1))) =
      (1 / 2) * (Real.Gamma ((D : ℝ) / 2 + 1)) ^ (((D : ℝ) - 1) / ((D : ℝ) + 1)) := by
    rw [show (1 : ℝ) / (2 * Real.Gamma ((D : ℝ) / 2 + 1)) =
        (1 / 2) * (Real.Gamma ((D : ℝ) / 2 + 1)) ^ (-1 : ℝ) by
      rw [Real.rpow_neg hgam.le, Real.rpow_one]; ring,
      mul_assoc, ← Real.rpow_add hgam]
    congr 2
    field_simp [hD1]
    ring
  calc (1 / (2 * Real.Gamma ((D : ℝ) / 2 + 1))) *
          ((6 * Real.sqrt 2) ^ D * (Real.pi / 9) ^ ((D : ℝ) / ((D : ℝ) + 1)) *
            (Real.Gamma ((D : ℝ) / 2 + 1)) ^ (2 * ((D : ℝ) / ((D : ℝ) + 1))))
      = ((1 / (2 * Real.Gamma ((D : ℝ) / 2 + 1))) *
          (Real.Gamma ((D : ℝ) / 2 + 1)) ^ (2 * ((D : ℝ) / ((D : ℝ) + 1)))) *
          (6 * Real.sqrt 2) ^ D * (Real.pi / 9) ^ ((D : ℝ) / ((D : ℝ) + 1)) := by ring
    _ = (1 / 2) * (6 * Real.sqrt 2) ^ D *
          (Real.Gamma ((D : ℝ) / 2 + 1)) ^ (((D : ℝ) - 1) / ((D : ℝ) + 1)) *
          (Real.pi / 9) ^ ((D : ℝ) / ((D : ℝ) + 1)) := by rw [hgam_comb]; ring

/-- **Exact dyadic-level algebraic specialization**: for any $D \in \mathbb{N}$, $r_0 > 0$,
$\delta > 0$, and level $l \in \mathbb{N}$ with shape parameter
$\beta_l = \bigl(2 (2^{-l} r_0)^2\bigr)^{-1}$, Wendland's minimum-eigenvalue lower bound equals
`wendlandLevelBound D r₀ δ l`. -/
theorem wendland_bound_level_eq (D : ℕ) {r₀ δ : ℝ} (hr₀ : 0 < r₀) (hδ : 0 < δ) (l : ℕ) :
    let β : ℝ := (2 * ((2 : ℝ)⁻¹ ^ l * r₀) ^ 2)⁻¹
    RadialBasis.wendlandGaussianC D * (2 : ℝ) ^ D * (2 * β) ^ (-(D : ℝ) / 2) * δ ^ (-(D : ℝ)) *
        Real.exp (-4 * (RadialBasis.wendlandGaussianM D) ^ 2 / (δ ^ 2 * β)) =
      wendlandLevelBound D r₀ δ l := by
  intro β
  let s : ℝ := (2 : ℝ)⁻¹ ^ l * r₀
  have hs : 0 < s := by positivity
  have h2β : 2 * β = (s ^ 2)⁻¹ := by
    dsimp only [β, s]
    have hne : (2 * ((2 : ℝ)⁻¹ ^ l * r₀) ^ 2) ≠ 0 := by positivity
    field_simp [hne]
  have hβ_pow : (2 * β) ^ (-(D : ℝ) / 2) * δ ^ (-(D : ℝ)) =
      (r₀ / δ) ^ D * (2 : ℝ) ^ (-(D : ℝ) * (l : ℝ)) := by
    have h1 : (2 * β) ^ (-(D : ℝ) / 2) = s ^ D := by
      rw [h2β, ← Real.rpow_natCast s 2, ← Real.rpow_neg hs.le, ← Real.rpow_mul hs.le,
        ← Real.rpow_natCast s D]
      congr 1; push_cast; ring
    have h2 : δ ^ (-(D : ℝ)) = (δ ^ D)⁻¹ := by
      rw [Real.rpow_neg hδ.le, Real.rpow_natCast]
    have h3 : ((2 : ℝ)⁻¹ ^ l) ^ D = (2 : ℝ) ^ (-(D : ℝ) * (l : ℝ)) := by
      have hinv : (2 : ℝ)⁻¹ = (2 : ℝ) ^ (-1 : ℝ) := by
        rw [Real.rpow_neg zero_le_two, Real.rpow_one]
      rw [hinv, ← Real.rpow_natCast ((2 : ℝ) ^ (-1 : ℝ)) l, ← Real.rpow_mul zero_le_two,
        ← Real.rpow_natCast ((2 : ℝ) ^ _) D, ← Real.rpow_mul zero_le_two]
      congr 1; ring
    calc (2 * β) ^ (-(D : ℝ) / 2) * δ ^ (-(D : ℝ))
        = (r₀ ^ D * (δ ^ D)⁻¹) * ((2 : ℝ)⁻¹ ^ l) ^ D := by
          rw [h1, h2]; dsimp only [s]; rw [mul_pow]; ring
      _ = (r₀ / δ) ^ D * (2 : ℝ) ^ (-(D : ℝ) * (l : ℝ)) := by
          rw [← div_eq_mul_inv, ← div_pow, h3]
  have hexp_arg : -4 * (RadialBasis.wendlandGaussianM D) ^ 2 / (δ ^ 2 * β) =
      -wendlandLevelC2 D r₀ δ * (4 : ℝ) ^ (-(l : ℝ)) := by
    have h4l : ((2 : ℝ)⁻¹ ^ l) ^ 2 = (4 : ℝ) ^ (-(l : ℝ)) := by
      rw [← pow_mul, mul_comm l 2, pow_mul, show ((2 : ℝ)⁻¹) ^ 2 = (4 : ℝ)⁻¹ by norm_num,
        show (4 : ℝ)⁻¹ = (4 : ℝ) ^ (-1 : ℝ) by rw [Real.rpow_neg zero_le_four, Real.rpow_one],
        ← Real.rpow_natCast ((4 : ℝ) ^ (-1 : ℝ)) l, ← Real.rpow_mul zero_le_four]
      congr 1; ring
    rw [wendlandLevelC2_eq_eight_mul_M_sq, ← h4l]
    dsimp only [β]
    have hδ0 : δ ≠ 0 := hδ.ne'
    have h20 : (2 : ℝ)⁻¹ ^ l ≠ 0 := by positivity
    have hr0 : r₀ ≠ 0 := hr₀.ne'
    field_simp [hδ0, h20, hr0]
    ring
  calc RadialBasis.wendlandGaussianC D * (2 : ℝ) ^ D * (2 * β) ^ (-(D : ℝ) / 2) * δ ^ (-(D : ℝ)) *
          Real.exp (-4 * (RadialBasis.wendlandGaussianM D) ^ 2 / (δ ^ 2 * β))
      = (RadialBasis.wendlandGaussianC D * (2 : ℝ) ^ D) *
          ((2 * β) ^ (-(D : ℝ) / 2) * δ ^ (-(D : ℝ))) *
          Real.exp (-4 * (RadialBasis.wendlandGaussianM D) ^ 2 / (δ ^ 2 * β)) := by ring
    _ = ((1 / 2) * (6 * Real.sqrt 2) ^ D *
            (Real.Gamma ((D : ℝ) / 2 + 1)) ^ (((D : ℝ) - 1) / ((D : ℝ) + 1)) *
            (Real.pi / 9) ^ ((D : ℝ) / ((D : ℝ) + 1))) *
          ((r₀ / δ) ^ D * (2 : ℝ) ^ (-(D : ℝ) * (l : ℝ))) *
          Real.exp (-wendlandLevelC2 D r₀ δ * (4 : ℝ) ^ (-(l : ℝ))) := by
          rw [wendlandGaussianC_mul_two_pow, hβ_pow, hexp_arg]
    _ = wendlandLevelBound D r₀ δ l := by
          rw [wendlandLevelBound_def, wendlandLevelC1_def]; ring

/-- **Dyadic-level Gaussian minimum-eigenvalue lower bound**: specialization of
`RadialBasis.wendland_gaussian_minEigenvalue_bound` to shape parameter
$\beta_l = \bigl(2 (2^{-l} r_0)^2\bigr)^{-1}$ ($l \in \mathbb{N}$). -/
theorem wendland_gaussian_minEigenvalue_level_bound
    {D : ℕ} (hD : 1 ≤ D) {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {r₀ δ : ℝ} (hr₀ : 0 < r₀) (hδ : 0 < δ) (l : ℕ)
    (x : ι → EuclideanSpace ℝ (Fin D))
    (hsep : ∀ i j : ι, i ≠ j → δ ≤ ‖x i - x j‖) :
    wendlandLevelBound D r₀ δ l ≤
      (RadialBasis.isHermitian_gaussianGramMatrix
        (2 * ((2 : ℝ)⁻¹ ^ l * r₀) ^ 2)⁻¹ x).minEigenvalue := by
  rw [← wendland_bound_level_eq D hr₀ hδ l]
  exact RadialBasis.wendland_gaussian_minEigenvalue_bound hD hδ (by positivity) x hsep

/-- **Wendland separation-distance LP rate bound**: for $D \ge 1$, $n \ge 1$, $r_0, \delta,
\lambda > 0$, and $\delta$-separated sample nodes $x_1, \dots, x_n \in \mathbb{R}^D$, the
level-$l$ contraction factor satisfies
$$1 - \varepsilon(l) \le \bigl(1 + B_{D, r_0, \delta}(l) / (n\lambda)\bigr)^{-1}.$$ -/
theorem lp_krr_wendland_rate_bound {D n : ℕ} (hD : 1 ≤ D) [NeZero n]
    {r₀ δ lam : ℝ} (hr₀ : 0 < r₀) (hδ : 0 < δ) (hlam : 0 < lam)
    (x : Fin n → EuclideanSpace ℝ (Fin D))
    (hsep : ∀ i j : Fin n, i ≠ j → δ ≤ ‖x i - x j‖) (l : ℕ) :
    let σ_min :=
      (posSemidef_krrKernelMatrix
        (posSemidef_gaussianLevelKernel hr₀ l) x).isHermitian.minEigenvalue
    lpContractionFactor n lam σ_min ≤
      (1 + wendlandLevelBound D r₀ δ l / ((n : ℝ) * lam))⁻¹ := by
  intro σ_min
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  let μ : ℝ := (n : ℝ) * lam
  have hμ_pos : 0 < μ := mul_pos hn_pos hlam
  let B : ℝ := wendlandLevelBound D r₀ δ l
  have hB_pos : 0 < B := wendlandLevelBound_pos D hr₀ hδ l
  have hmat_eq : krrKernelMatrix (gaussianLevelKernel r₀ l) x =
      RadialBasis.gaussianGramMatrix (2 * ((2 : ℝ)⁻¹ ^ l * r₀) ^ 2)⁻¹ x := rfl
  have hB_le : B ≤ σ_min := by
    have hw := wendland_gaussian_minEigenvalue_level_bound hD hr₀ hδ l x hsep
    have hcongr :=
      (RadialBasis.isHermitian_gaussianGramMatrix (2 * ((2 : ℝ)⁻¹ ^ l * r₀) ^ 2)⁻¹ x)
        |>.minEigenvalue_congr hmat_eq.symm
          (posSemidef_krrKernelMatrix (posSemidef_gaussianLevelKernel hr₀ l) x).isHermitian
    exact hw.trans_eq hcongr
  have hμB_pos : 0 < μ + B := by linarith
  have hμσ_pos : 0 < μ + σ_min := by linarith
  have hdiv_le : μ / (μ + σ_min) ≤ μ / (μ + B) :=
    div_le_div_of_nonneg_left hμ_pos.le hμB_pos (by linarith)
  have hinv_eq : (1 + B / μ)⁻¹ = μ / (μ + B) := by
    have h1 : 1 + B / μ = (μ + B) / μ := by
      field_simp [hμ_pos.ne']
    rw [h1, inv_div]
  rw [lpContractionFactor_def, hinv_eq]
  exact hdiv_le

/-- Wendland's a fortiori dyadic-level prefactor constant
$C_{1,D} = \frac{1}{2}\bigl(\frac{12.76}{2^{3/2}}\bigr)^D \frac{D^D}{\Gamma(D/2 + 1)}
\bigl(\frac{r_0}{\delta}\bigr)^D$ corresponding to $M_D = 6.38 D$. -/
noncomputable def wendlandAFortioriC1 (D : ℕ) (r₀ δ : ℝ) : ℝ :=
  (1 / 2) * (12.76 / (2 : ℝ) ^ ((3 : ℝ) / 2)) ^ D *
    ((D : ℝ) ^ D / Real.Gamma ((D : ℝ) / 2 + 1)) * (r₀ / δ) ^ D

/-- Definitional unfolding of `wendlandAFortioriC1`. -/
theorem wendlandAFortioriC1_def (D : ℕ) (r₀ δ : ℝ) :
    wendlandAFortioriC1 D r₀ δ =
      (1 / 2) * (12.76 / (2 : ℝ) ^ ((3 : ℝ) / 2)) ^ D *
        ((D : ℝ) ^ D / Real.Gamma ((D : ℝ) / 2 + 1)) * (r₀ / δ) ^ D :=
  rfl

/-- Strict positivity of `wendlandAFortioriC1` for $D \ge 1$, $r_0 > 0$, and $\delta > 0$. -/
theorem wendlandAFortioriC1_pos {D : ℕ} (hD : 1 ≤ D) {r₀ δ : ℝ} (hr₀ : 0 < r₀) (hδ : 0 < δ) :
    0 < wendlandAFortioriC1 D r₀ δ := by
  have hDpos : 0 < (D : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hD)
  have hgam : 0 < Real.Gamma ((D : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have h23 : 0 < (2 : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos zero_lt_two _
  rw [wendlandAFortioriC1_def]
  positivity

/-- Wendland's a fortiori dyadic-level exponential decay constant
$C_{2,D} = (12.76\sqrt{2}\, D)^2 (r_0 / \delta)^2$ corresponding to $M_D = 6.38 D$. -/
noncomputable def wendlandAFortioriC2 (D : ℕ) (r₀ δ : ℝ) : ℝ :=
  (12.76 * Real.sqrt 2 * (D : ℝ)) ^ 2 * (r₀ / δ) ^ 2

/-- Definitional unfolding of `wendlandAFortioriC2`. -/
theorem wendlandAFortioriC2_def (D : ℕ) (r₀ δ : ℝ) :
    wendlandAFortioriC2 D r₀ δ = (12.76 * Real.sqrt 2 * (D : ℝ)) ^ 2 * (r₀ / δ) ^ 2 :=
  rfl

/-- Strict positivity of `wendlandAFortioriC2` for $D \ge 1$, $r_0 > 0$, and $\delta > 0$. -/
theorem wendlandAFortioriC2_pos {D : ℕ} (hD : 1 ≤ D) {r₀ δ : ℝ} (hr₀ : 0 < r₀) (hδ : 0 < δ) :
    0 < wendlandAFortioriC2 D r₀ δ := by
  have hDpos : 0 < (D : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hD)
  rw [wendlandAFortioriC2_def]
  positivity

/-- Optimal scale level $l^* = \frac{1}{2} \log_2\bigl(\frac{C_{2,D} \log 4}{D \log 2}\bigr)$
maximizing Wendland's dyadic lower bound $B_{D, r_0, \delta}(l)$. -/
noncomputable def wendlandOptimalLevel (D : ℕ) (r₀ δ : ℝ) : ℝ :=
  (1 / 2) * Real.logb 2 (wendlandLevelC2 D r₀ δ * Real.log 4 / ((D : ℝ) * Real.log 2))

/-- Definitional unfolding of `wendlandOptimalLevel`. -/
theorem wendlandOptimalLevel_def (D : ℕ) (r₀ δ : ℝ) :
    wendlandOptimalLevel D r₀ δ =
      (1 / 2) * Real.logb 2 (wendlandLevelC2 D r₀ δ * Real.log 4 / ((D : ℝ) * Real.log 2)) :=
  rfl

/-- Optimal scale level $l^*$ computed from Wendland's a fortiori decay constant
`wendlandAFortioriC2`. -/
noncomputable def wendlandAFortioriOptimalLevel (D : ℕ) (r₀ δ : ℝ) : ℝ :=
  (1 / 2) * Real.logb 2 (wendlandAFortioriC2 D r₀ δ * Real.log 4 / ((D : ℝ) * Real.log 2))

/-- Definitional unfolding of `wendlandAFortioriOptimalLevel`. -/
theorem wendlandAFortioriOptimalLevel_def (D : ℕ) (r₀ δ : ℝ) :
    wendlandAFortioriOptimalLevel D r₀ δ =
      (1 / 2) * Real.logb 2 (wendlandAFortioriC2 D r₀ δ * Real.log 4 / ((D : ℝ) * Real.log 2)) :=
  rfl

private lemma levelBound_eq_exp_exponent (D : ℕ) (r₀ δ l : ℝ) :
    wendlandLevelBound D r₀ δ l =
      wendlandLevelC1 D r₀ δ *
        Real.exp (-(D : ℝ) * Real.log 2 * l -
          wendlandLevelC2 D r₀ δ * Real.exp (-Real.log 4 * l)) := by
  rw [wendlandLevelBound_def, mul_assoc, Real.rpow_def_of_pos zero_lt_two,
    Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4), ← Real.exp_add]
  congr 2
  rw [show Real.log 4 * -l = -Real.log 4 * l by ring]
  ring

private lemma four_rpow_neg_optimalLevel {D : ℕ} (hD : 1 ≤ D) {r₀ δ : ℝ}
    (hr₀ : 0 < r₀) (hδ : 0 < δ) :
    wendlandLevelC2 D r₀ δ * Real.log 4 *
        Real.exp (-Real.log 4 * wendlandOptimalLevel D r₀ δ) =
      (D : ℝ) * Real.log 2 := by
  have hDpos : 0 < (D : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hD)
  have hC2 : 0 < wendlandLevelC2 D r₀ δ := wendlandLevelC2_pos D hr₀ hδ
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  let Q : ℝ := wendlandLevelC2 D r₀ δ * Real.log 4 / ((D : ℝ) * Real.log 2)
  have hQ : 0 < Q := by positivity
  have h4_eq : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    ring
  have hexp_star : Real.exp (Real.log 4 * wendlandOptimalLevel D r₀ δ) = Q := by
    have harg : Real.log 4 * wendlandOptimalLevel D r₀ δ = Real.log 2 * Real.logb 2 Q := by
      change Real.log 4 * ((1 / 2) * Real.logb 2 Q) = Real.log 2 * Real.logb 2 Q
      rw [h4_eq]
      ring
    rw [harg, ← Real.rpow_def_of_pos zero_lt_two,
      Real.rpow_logb zero_lt_two (by norm_num) hQ]
  have hneg_star : Real.exp (-Real.log 4 * wendlandOptimalLevel D r₀ δ) = Q⁻¹ := by
    rw [neg_mul, Real.exp_neg, hexp_star]
  rw [hneg_star]
  dsimp only [Q]
  field_simp [hC2.ne', hlog4.ne', hDpos.ne', hlog2.ne']

/-- **Logarithmic decomposition of `wendlandOptimalLevel`**:
$l^* = \log_2(\sqrt{D / 2} \cdot (r_0 / \delta)) + \log_2((4 M_D / D)\sqrt{2})$. -/
theorem wendlandOptimalLevel_eq {D : ℕ} (hD : 1 ≤ D) {r₀ δ : ℝ} (hr₀ : 0 < r₀) (hδ : 0 < δ) :
    wendlandOptimalLevel D r₀ δ =
      Real.logb 2 (Real.sqrt ((D : ℝ) / 2) * (r₀ / δ)) +
        Real.logb 2 (4 * RadialBasis.wendlandGaussianM D / (D : ℝ) * Real.sqrt 2) := by
  have hDpos : 0 < (D : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hD)
  have hM : 0 < RadialBasis.wendlandGaussianM D := RadialBasis.wendlandGaussianM_pos D
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let A : ℝ := Real.sqrt ((D : ℝ) / 2) * (r₀ / δ)
  let B : ℝ := 4 * RadialBasis.wendlandGaussianM D / (D : ℝ) * Real.sqrt 2
  have hA : 0 < A := by positivity
  have hB : 0 < B := by positivity
  have h4_eq : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    ring
  have hquot : wendlandLevelC2 D r₀ δ * Real.log 4 / ((D : ℝ) * Real.log 2) = (A * B) ^ 2 := by
    have hsq : (A * B) ^ 2 =
        16 * (RadialBasis.wendlandGaussianM D) ^ 2 * (r₀ / δ) ^ 2 / (D : ℝ) := by
      dsimp only [A, B]
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt zero_le_two]
      field_simp [hDpos.ne']
      ring
    rw [hsq, wendlandLevelC2_eq_eight_mul_M_sq, h4_eq]
    field_simp [hDpos.ne', hlog2.ne']
    ring
  rw [wendlandOptimalLevel_def, hquot, Real.logb_pow, Real.logb_mul hA.ne' hB.ne']
  push_cast
  ring

/-- **Logarithmic decomposition of `wendlandAFortioriOptimalLevel`**:
$l^* = \log_2(\sqrt{D / 2} \cdot (r_0 / \delta)) + \log_2(25.52\sqrt{2})$. -/
theorem wendlandAFortioriOptimalLevel_eq {D : ℕ} (hD : 1 ≤ D) {r₀ δ : ℝ}
    (hr₀ : 0 < r₀) (hδ : 0 < δ) :
    wendlandAFortioriOptimalLevel D r₀ δ =
      Real.logb 2 (Real.sqrt ((D : ℝ) / 2) * (r₀ / δ)) +
        Real.logb 2 (25.52 * Real.sqrt 2) := by
  have hDpos : 0 < (D : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hD)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let A : ℝ := Real.sqrt ((D : ℝ) / 2) * (r₀ / δ)
  let B : ℝ := 25.52 * Real.sqrt 2
  have hA : 0 < A := by positivity
  have hB : 0 < B := by positivity
  have h4_eq : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    ring
  have hquot : wendlandAFortioriC2 D r₀ δ * Real.log 4 / ((D : ℝ) * Real.log 2) = (A * B) ^ 2 := by
    have hsq : (A * B) ^ 2 = 25.52 ^ 2 * (D : ℝ) * (r₀ / δ) ^ 2 := by
      dsimp only [A, B]
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt zero_le_two]
      ring
    rw [hsq, wendlandAFortioriC2_def, h4_eq, mul_pow, mul_pow, Real.sq_sqrt zero_le_two]
    field_simp [hDpos.ne', hlog2.ne']
    ring
  rw [wendlandAFortioriOptimalLevel_def, hquot, Real.logb_pow, Real.logb_mul hA.ne' hB.ne']
  push_cast
  ring

/-- Global maximality of `wendlandOptimalLevel` for `wendlandLevelBound`. -/
theorem wendlandLevelBound_le_optimalLevel {D : ℕ} (hD : 1 ≤ D) {r₀ δ : ℝ}
    (hr₀ : 0 < r₀) (hδ : 0 < δ) (l : ℝ) :
    wendlandLevelBound D r₀ δ l ≤
      wendlandLevelBound D r₀ δ (wendlandOptimalLevel D r₀ δ) := by
  have hC1 : 0 < wendlandLevelC1 D r₀ δ := wendlandLevelC1_pos D hr₀ hδ
  have hC2 : 0 < wendlandLevelC2 D r₀ δ := wendlandLevelC2_pos D hr₀ hδ
  let lStar : ℝ := wendlandOptimalLevel D r₀ δ
  rw [levelBound_eq_exp_exponent D r₀ δ l, levelBound_eq_exp_exponent D r₀ δ lStar]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC1.le
  let uStar : ℝ := Real.exp (-Real.log 4 * lStar)
  have huStar : 0 < uStar := Real.exp_pos _
  have hstat : wendlandLevelC2 D r₀ δ * Real.log 4 * uStar = (D : ℝ) * Real.log 2 :=
    four_rpow_neg_optimalLevel hD hr₀ hδ
  let w : ℝ := -Real.log 4 * (l - lStar)
  have hexp_w : uStar * Real.exp w = Real.exp (-Real.log 4 * l) := by
    dsimp only [uStar, w]
    rw [← Real.exp_add]
    congr 1; ring
  have hconv : w + 1 ≤ Real.exp w := Real.add_one_le_exp w
  have hmul : wendlandLevelC2 D r₀ δ * uStar * w ≤
      wendlandLevelC2 D r₀ δ * uStar * (Real.exp w - 1) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hlhs : wendlandLevelC2 D r₀ δ * uStar * w = -(D : ℝ) * Real.log 2 * (l - lStar) := by
    calc wendlandLevelC2 D r₀ δ * uStar * w
        = -(wendlandLevelC2 D r₀ δ * Real.log 4 * uStar) * (l - lStar) := by
          dsimp only [w]; ring
      _ = -(D : ℝ) * Real.log 2 * (l - lStar) := by rw [hstat]; ring
  have hrhs : wendlandLevelC2 D r₀ δ * uStar * (Real.exp w - 1) =
      wendlandLevelC2 D r₀ δ * Real.exp (-Real.log 4 * l) - wendlandLevelC2 D r₀ δ * uStar := by
    rw [mul_sub, mul_one, mul_assoc, hexp_w]
  dsimp only [uStar] at hlhs hrhs hmul
  linarith

/-- Strict monotonicity of `wendlandLevelBound` on
$(-\infty, \mathrm{wendlandOptimalLevel}\ D\ r_0\ \delta]$ and
$(0, \mathrm{wendlandOptimalLevel}\ D\ r_0\ \delta)$. -/
theorem wendlandLevelBound_strictMonoOn_optimalLevel {D : ℕ} (hD : 1 ≤ D) {r₀ δ : ℝ}
    (hr₀ : 0 < r₀) (hδ : 0 < δ) :
    StrictMonoOn (wendlandLevelBound D r₀ δ) (Set.Iic (wendlandOptimalLevel D r₀ δ)) ∧
      StrictMonoOn (wendlandLevelBound D r₀ δ) (Set.Ioo 0 (wendlandOptimalLevel D r₀ δ)) := by
  let lStar : ℝ := wendlandOptimalLevel D r₀ δ
  have hC1 : 0 < wendlandLevelC1 D r₀ δ := wendlandLevelC1_pos D hr₀ hδ
  have hC2 : 0 < wendlandLevelC2 D r₀ δ := wendlandLevelC2_pos D hr₀ hδ
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hstat : wendlandLevelC2 D r₀ δ * Real.log 4 * Real.exp (-Real.log 4 * lStar) =
      (D : ℝ) * Real.log 2 := four_rpow_neg_optimalLevel hD hr₀ hδ
  have hmono_Iic : StrictMonoOn (wendlandLevelBound D r₀ δ) (Set.Iic lStar) := by
    intro l₁ _ l₂ hl₂ hlt
    rw [levelBound_eq_exp_exponent D r₀ δ l₁, levelBound_eq_exp_exponent D r₀ δ l₂]
    refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) hC1
    let w : ℝ := Real.log 4 * (l₂ - l₁)
    have hw : 0 < w := mul_pos hlog4 (sub_pos.mpr hlt)
    have hstrict : w + 1 < Real.exp w := Real.add_one_lt_exp hw.ne'
    have hu_ge : Real.exp (-Real.log 4 * lStar) ≤ Real.exp (-Real.log 4 * l₂) :=
      Real.exp_le_exp.mpr (by nlinarith [Set.mem_Iic.mp hl₂])
    have hexp_w : Real.exp (-Real.log 4 * l₂) * Real.exp w = Real.exp (-Real.log 4 * l₁) := by
      dsimp only [w]
      rw [← Real.exp_add]
      congr 1; ring
    have h1 : (D : ℝ) * Real.log 2 * (l₂ - l₁) ≤
        wendlandLevelC2 D r₀ δ * Real.exp (-Real.log 4 * l₂) * w := by
      calc (D : ℝ) * Real.log 2 * (l₂ - l₁)
          = wendlandLevelC2 D r₀ δ * Real.exp (-Real.log 4 * lStar) * w := by
            rw [← hstat]; dsimp only [w]; ring
        _ ≤ wendlandLevelC2 D r₀ δ * Real.exp (-Real.log 4 * l₂) * w := by
            gcongr
    have h2 : wendlandLevelC2 D r₀ δ * Real.exp (-Real.log 4 * l₂) * w <
        wendlandLevelC2 D r₀ δ * Real.exp (-Real.log 4 * l₂) * (Real.exp w - 1) :=
      mul_lt_mul_of_pos_left (by linarith) (by positivity)
    have h3 : wendlandLevelC2 D r₀ δ * Real.exp (-Real.log 4 * l₂) * (Real.exp w - 1) =
        wendlandLevelC2 D r₀ δ * Real.exp (-Real.log 4 * l₁) -
          wendlandLevelC2 D r₀ δ * Real.exp (-Real.log 4 * l₂) := by
      rw [mul_sub, mul_one, mul_assoc, hexp_w]
    linarith
  exact ⟨hmono_Iic, hmono_Iic.mono fun _ hx ↦ hx.2.le⟩

end WendlandRateBounds

/-! ### 2. Gershgorin Diagonal-Dominance Tail Bounds and Large-Level Rates -/

section GershgorinRateBounds

/-- **Hermitian Gershgorin eigenvalue localization**: for any real symmetric matrix
$A \in \mathbb{R}^{n \times n}$ ($n \ge 1$) and eigenvalue index $i \in \mathrm{Fin}\,n$, there
exists a row index $j \in \mathrm{Fin}\,n$ such that
$$|\lambda_i(A) - A_{jj}| \le \sum_{q \ne j} |A_{jq}|.$$ -/
theorem hermitian_gershgorin_eigenvalue_bound {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (i : Fin n) :
    ∃ j : Fin n, |hA.eigenvalues i - A j j| ≤ ∑ q ∈ Finset.univ.erase j, |A j q| := by
  let v : Fin n → ℝ := ⇑(hA.eigenvectorBasis i)
  have hv_ne : v ≠ 0 := fun h0 ↦
    hA.eigenvectorBasis.orthonormal.ne_zero i (WithLp.ofLp_injective 2 h0)
  have hv_mem : v ∈ Module.End.eigenspace (Matrix.toLin' A) (hA.eigenvalues i) :=
    Module.End.mem_eigenspace_iff.mpr
      (by simpa [Matrix.toLin'_apply] using hA.mulVec_eigenvectorBasis i)
  have heig : Module.End.HasEigenvalue (Matrix.toLin' A) (hA.eigenvalues i) := by
    rw [Module.End.hasEigenvalue_iff]
    intro hbot
    have hv0 : v ∈ (⊥ : Submodule ℝ (Fin n → ℝ)) := hbot ▸ hv_mem
    exact hv_ne (by simpa using hv0)
  obtain ⟨j, hj⟩ := eigenvalue_mem_ball heig
  rw [Metric.mem_closedBall, Real.dist_eq] at hj
  simp_rw [Real.norm_eq_abs] at hj
  exact ⟨j, hj⟩

/-- **Gershgorin lower bound on `minEigenvalue`**: if every row $j$ satisfies
$c \le A_{jj} - \sum_{q \ne j} |A_{jq}|$, then $c \le \lambda_{\min}(A)$. -/
theorem gershgorin_minEigenvalue_ge {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) {c : ℝ}
    (hc : ∀ j : Fin n, c ≤ A j j - ∑ q ∈ Finset.univ.erase j, |A j q|) :
    c ≤ hA.minEigenvalue := by
  obtain ⟨i, hi⟩ := hA.isLeast_range_eigenvalues_minEigenvalue.1
  obtain ⟨j, hj⟩ := hermitian_gershgorin_eigenvalue_bound hA i
  have hrow : A j j - ∑ q ∈ Finset.univ.erase j, |A j q| ≤ hA.eigenvalues i := by
    linarith [(abs_le.mp hj).1]
  exact (hc j).trans (hrow.trans hi.le)

/-- **Strict Gershgorin lower bound on `minEigenvalue`**: if every row $j$ satisfies
$c < A_{jj} - \sum_{q \ne j} |A_{jq}|$, then $c < \lambda_{\min}(A)$. -/
theorem gershgorin_minEigenvalue_gt {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) {c : ℝ}
    (hc : ∀ j : Fin n, c < A j j - ∑ q ∈ Finset.univ.erase j, |A j q|) :
    c < hA.minEigenvalue := by
  obtain ⟨i, hi⟩ := hA.isLeast_range_eigenvalues_minEigenvalue.1
  obtain ⟨j, hj⟩ := hermitian_gershgorin_eigenvalue_bound hA i
  have hrow : A j j - ∑ q ∈ Finset.univ.erase j, |A j q| ≤ hA.eigenvalues i := by
    linarith [(abs_le.mp hj).1]
  exact (hc j).trans_le (hrow.trans hi.le)

/-- Scale-to-separation squared ratio $g(l) = 4^{l - \log_2(r_0 / \delta)}$. -/
noncomputable def gershgorinG (r₀ δ : ℝ) (l : ℕ) : ℝ :=
  (4 : ℝ) ^ ((l : ℝ) - Real.logb 2 (r₀ / δ))

/-- Definitional unfolding of `gershgorinG`. -/
theorem gershgorinG_def (r₀ δ : ℝ) (l : ℕ) :
    gershgorinG r₀ δ l = (4 : ℝ) ^ ((l : ℝ) - Real.logb 2 (r₀ / δ)) :=
  rfl

/-- Strict positivity of `gershgorinG r₀ δ l`. -/
theorem gershgorinG_pos (r₀ δ : ℝ) (l : ℕ) : 0 < gershgorinG r₀ δ l :=
  Real.rpow_pos_of_pos (by norm_num) _

/-- Dimensional packing constant $C_3 = \ln(1 + 1/4) + 2 \ln 2 = \ln 5$. -/
noncomputable def gershgorinC3 : ℝ :=
  Real.log (1 + 1 / 4) + 2 * Real.log 2

/-- Definitional unfolding of `gershgorinC3`. -/
theorem gershgorinC3_def :
    gershgorinC3 = Real.log (1 + 1 / 4) + 2 * Real.log 2 :=
  rfl

/-- Exponential identity $\exp(C_3) = 5$. -/
theorem exp_gershgorinC3 : Real.exp gershgorinC3 = 5 := by
  rw [gershgorinC3_def, Real.exp_add, Real.exp_log (by norm_num),
    show 2 * Real.log 2 = Real.log (2 ^ 2) by rw [Real.log_pow]; ring,
    Real.exp_log (by norm_num)]
  norm_num

/-- **Exact squared-radius ratio identity**: for $r_0 > 0$ and $\delta > 0$,
$g(l) = (\delta / r_l)^2$, where $r_l = 2^{-l} r_0 = \mathrm{levelRadius}\ r_0\ l$. -/
theorem gershgorinG_eq_sq_div {r₀ δ : ℝ} (hr₀ : 0 < r₀) (hδ : 0 < δ) (l : ℕ) :
    gershgorinG r₀ δ l = (δ / levelRadius r₀ l) ^ 2 := by
  have hr_l : 0 < levelRadius r₀ l := levelRadius_pos hr₀ l
  have hdiv_pos : 0 < δ / levelRadius r₀ l := div_pos hδ hr_l
  have hrd_pos : 0 < r₀ / δ := div_pos hr₀ hδ
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have h4_eq : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    ring
  apply Real.log_injOn_pos (gershgorinG_pos r₀ δ l) (sq_pos_of_pos hdiv_pos)
  rw [gershgorinG_def, Real.log_rpow (by norm_num : (0 : ℝ) < 4), Real.logb, h4_eq,
    Real.log_pow]
  have hquot : δ / levelRadius r₀ l = (2 : ℝ) ^ l / (r₀ / δ) := by
    rw [levelRadius_def, inv_pow]
    field_simp [hr₀.ne', hδ.ne']
  rw [hquot, Real.log_div (by positivity) hrd_pos.ne', Real.log_pow]
  field_simp [hlog2]
  ring

/-- **Logarithmic threshold characterization**: for $D \in \mathbb{N}$ and $r_0, \delta > 0$,
$\log_2(\sqrt{D + 1}\, (r_0 / \delta)) \le l \implies D + 1 \le g(l)$. -/
theorem add_one_le_gershgorinG_of_logb_le (D : ℕ) {r₀ δ : ℝ} (hr₀ : 0 < r₀) (hδ : 0 < δ)
    {l : ℕ} (hl : Real.logb 2 (Real.sqrt ((D : ℝ) + 1) * (r₀ / δ)) ≤ (l : ℝ)) :
    (D : ℝ) + 1 ≤ gershgorinG r₀ δ l := by
  have hc : (0 : ℝ) < (D : ℝ) + 1 := by positivity
  have hrd : 0 < r₀ / δ := div_pos hr₀ hδ
  have hsqrt : 0 < Real.sqrt ((D : ℝ) + 1) := Real.sqrt_pos.mpr hc
  have hlog_sqrt : Real.logb 2 (Real.sqrt ((D : ℝ) + 1)) = (1 / 2) * Real.logb 2 ((D : ℝ) + 1) := by
    rw [Real.sqrt_eq_rpow, Real.logb, Real.log_rpow hc, Real.logb]
    ring
  rw [Real.logb_mul hsqrt.ne' hrd.ne', hlog_sqrt] at hl
  have hlogc : Real.logb 2 ((D : ℝ) + 1) ≤ 2 * ((l : ℝ) - Real.logb 2 (r₀ / δ)) := by linarith
  calc (D : ℝ) + 1 = (2 : ℝ) ^ (Real.logb 2 ((D : ℝ) + 1)) :=
        (Real.rpow_logb zero_lt_two (by norm_num) hc).symm
    _ ≤ (2 : ℝ) ^ (2 * ((l : ℝ) - Real.logb 2 (r₀ / δ))) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two hlogc
    _ = ((2 : ℝ) ^ (2 : ℝ)) ^ ((l : ℝ) - Real.logb 2 (r₀ / δ)) := by
        rw [← Real.rpow_mul zero_le_two]
    _ = gershgorinG r₀ δ l := by
        rw [show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num, gershgorinG_def]

private lemma exp_neg_sq_le_rpow {T r : ℝ} (hT : 0 < T) (hr : 0 < r) :
    Real.exp (-r ^ 2) ≤ (T / (2 * Real.exp 1)) ^ (T / 2) * r ^ (-T) := by
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hbase : 0 < T / (2 * Real.exp 1) := by positivity
  have hy : 0 < 2 * r ^ 2 / T := by positivity
  have hlog_ineq : Real.log (2 * r ^ 2 / T) ≤ 2 * r ^ 2 / T - 1 :=
    Real.log_le_sub_one_of_pos hy
  have hlog_div : Real.log (2 * r ^ 2 / T) = Real.log 2 + 2 * Real.log r - Real.log T := by
    rw [Real.log_div (by positivity) hT.ne', Real.log_mul two_ne_zero (sq_pos_of_pos hr).ne',
      Real.log_pow]
    ring
  have hlog_base : Real.log (T / (2 * Real.exp 1)) = Real.log T - Real.log 2 - 1 := by
    rw [Real.log_div hT.ne' (by positivity), Real.log_mul two_ne_zero he.ne', Real.log_exp]
    ring
  have hexp_le : -r ^ 2 ≤ Real.log (T / (2 * Real.exp 1)) * (T / 2) + Real.log r * (-T) := by
    have hmul : (T / 2) * Real.log (2 * r ^ 2 / T) ≤ (T / 2) * (2 * r ^ 2 / T - 1) :=
      mul_le_mul_of_nonneg_left hlog_ineq (by positivity)
    have hrhs_simpl : (T / 2) * (2 * r ^ 2 / T - 1) = r ^ 2 - T / 2 := by
      field_simp [hT.ne']
    have h1 : (T / 2) * (Real.log 2 + 2 * Real.log r - Real.log T) ≤ r ^ 2 - T / 2 := by
      rw [← hlog_div, ← hrhs_simpl]
      exact hmul
    rw [hlog_base]
    linarith
  calc Real.exp (-r ^ 2)
      ≤ Real.exp (Real.log (T / (2 * Real.exp 1)) * (T / 2) + Real.log r * (-T)) :=
        Real.exp_le_exp.mpr hexp_le
    _ = Real.exp (Real.log (T / (2 * Real.exp 1)) * (T / 2)) * Real.exp (Real.log r * (-T)) :=
        Real.exp_add _ _
    _ = (T / (2 * Real.exp 1)) ^ (T / 2) * r ^ (-T) := by
        rw [Real.rpow_def_of_pos hbase, Real.rpow_def_of_pos hr]

private lemma gaussian_annulus_entry_le {D : ℕ} {r₀ δ : ℝ} (hr₀ : 0 < r₀) (hδ : 0 < δ)
    (l m : ℕ) {x y : EuclideanSpace ℝ (Fin D)} (hdist : (2 : ℝ) ^ m * δ ≤ ‖x - y‖) :
    gaussianLevelKernel r₀ l x y ≤
      Real.exp (-gershgorinG r₀ δ l / 2) * (2 : ℝ) ^ (-(m : ℝ) * gershgorinG r₀ δ l) := by
  let T : ℝ := gershgorinG r₀ δ l
  have hT : 0 < T := gershgorinG_pos r₀ δ l
  have hr_l : 0 < levelRadius r₀ l := levelRadius_pos hr₀ l
  let u : ℝ := (2 : ℝ) ^ m * δ / (Real.sqrt 2 * levelRadius r₀ l)
  have hu : 0 < u := by positivity
  have hsq_le : u ^ 2 ≤ ‖x - y‖ ^ 2 / (2 * (levelRadius r₀ l) ^ 2) := by
    have hu_sq : u ^ 2 = ((2 : ℝ) ^ m * δ) ^ 2 / (2 * (levelRadius r₀ l) ^ 2) := by
      dsimp only [u]
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt zero_le_two]
    rw [hu_sq]
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) hdist 2) (by positivity)
  have hexp_le : gaussianLevelKernel r₀ l x y ≤ Real.exp (-u ^ 2) := by
    rw [gaussianLevelKernel_eq_exp hr₀ l x y]
    change Real.exp (-‖x - y‖ ^ 2 / (2 * (levelRadius r₀ l) ^ 2)) ≤ _
    have hdiv_le : -‖x - y‖ ^ 2 / (2 * (levelRadius r₀ l) ^ 2) ≤ -u ^ 2 := by
      rw [neg_div]
      exact neg_le_neg hsq_le
    exact Real.exp_le_exp.mpr hdiv_le
  have hpow_le : Real.exp (-u ^ 2) ≤ (T / (2 * Real.exp 1)) ^ (T / 2) * u ^ (-T) :=
    exp_neg_sq_le_rpow hT hu
  have heval_eq : (T / (2 * Real.exp 1)) ^ (T / 2) * u ^ (-T) =
      Real.exp (-T / 2) * (2 : ℝ) ^ (-(m : ℝ) * T) := by
    have he : 0 < Real.exp 1 := Real.exp_pos 1
    have hbase : 0 < T / (2 * Real.exp 1) := by positivity
    have hG_sq : (δ / levelRadius r₀ l) ^ 2 = T := (gershgorinG_eq_sq_div hr₀ hδ l).symm
    have hu_sq : u ^ 2 = (2 : ℝ) ^ (2 * m) * T / 2 := by
      calc u ^ 2 = ((2 : ℝ) ^ m) ^ 2 * (δ / levelRadius r₀ l) ^ 2 / 2 := by
            dsimp only [u]
            rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt zero_le_two]
            ring
        _ = (2 : ℝ) ^ (2 * m) * T / 2 := by
            rw [← pow_mul, mul_comm m 2, hG_sq]
    have hlog_u2 : 2 * Real.log u = Real.log (u ^ 2) := by
      rw [Real.log_pow]
      norm_num
    have hlog_2m : Real.log ((2 : ℝ) ^ (2 * m)) = (2 * (m : ℝ)) * Real.log 2 := by
      rw [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
    have h2log_u : 2 * Real.log u = (2 * (m : ℝ)) * Real.log 2 + Real.log T - Real.log 2 := by
      rw [hlog_u2, hu_sq, Real.log_div (by positivity) two_ne_zero,
        Real.log_mul (by positivity) hT.ne', hlog_2m]
    have hlog_base : Real.log (T / (2 * Real.exp 1)) = Real.log T - Real.log 2 - 1 := by
      rw [Real.log_div hT.ne' (by positivity), Real.log_mul two_ne_zero he.ne', Real.log_exp]
      ring
    rw [Real.rpow_def_of_pos hbase, Real.rpow_def_of_pos hu,
      Real.rpow_def_of_pos zero_lt_two, ← Real.exp_add, ← Real.exp_add]
    congr 1
    have hmul_u : Real.log u * (-T) = -(T / 2) * (2 * Real.log u) := by ring
    rw [hmul_u, h2log_u, hlog_base]
    ring
  exact hexp_le.trans (hpow_le.trans_eq heval_eq)

private lemma sum_half_pow_lt_two (M : ℕ) :
    ∑ m ∈ Finset.range M, (1 / 2 : ℝ) ^ m < 2 := by
  have heq : ∀ k : ℕ, ∑ m ∈ Finset.range k, (1 / 2 : ℝ) ^ m = 2 - 2 * (1 / 2 : ℝ) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  rw [heq M]
  have hpos : 0 < (1 / 2 : ℝ) ^ M := by positivity
  linarith

/-- **Repaired dyadic-annulus Gaussian off-diagonal row-sum bound**: for $D \ge 1$,
$r_0, \delta > 0$, $\delta$-separated nodes $x_1, \dots, x_n \in \mathbb{R}^D$, and
$D + 1 \le g(l)$, every row $j$ of $\mathbf{K}_{nn}^{(l)}$ satisfies
$$\sum_{q \ne j} |[\mathbf{K}_{nn}^{(l)}]_{jq}| <
  2^{1 + (C_3 D - g(l)/2) / \ln 2}.$$ -/
theorem gaussian_offDiag_sum_lt {D n : ℕ} (hD : 1 ≤ D) {r₀ δ : ℝ} (hr₀ : 0 < r₀) (hδ : 0 < δ)
    (x : Fin n → EuclideanSpace ℝ (Fin D))
    (hsep : ∀ i j : Fin n, i ≠ j → δ ≤ ‖x i - x j‖)
    {l : ℕ} (hl : (D : ℝ) + 1 ≤ gershgorinG r₀ δ l) (j : Fin n) :
    ∑ q ∈ Finset.univ.erase j, |krrKernelMatrix (gaussianLevelKernel r₀ l) x j q| <
      (2 : ℝ) ^ (1 + (gershgorinC3 * (D : ℝ) - gershgorinG r₀ δ l / 2) / Real.log 2) := by
  let T : ℝ := gershgorinG r₀ δ l
  have hD_ge1 : (1 : ℝ) ≤ (D : ℝ) := Nat.one_le_cast.mpr hD
  have hT_ge2 : (2 : ℝ) ≤ T := by linarith
  have hT_pos : 0 < T := by linarith
  have hDT : (D : ℝ) - T ≤ -1 := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let t : Fin n → ℕ := fun q ↦ Nat.floor (Real.logb 2 (‖x q - x j‖ / δ))
  have ht_bounds : ∀ q ∈ Finset.univ.erase j,
      (2 : ℝ) ^ (t q) * δ ≤ ‖x q - x j‖ ∧ ‖x q - x j‖ < (2 : ℝ) ^ (t q + 1) * δ := by
    intro q hq
    have hqj : q ≠ j := (Finset.mem_erase.mp hq).1
    have hdist : δ ≤ ‖x q - x j‖ := hsep q j hqj
    have hdiv_ge1 : 1 ≤ ‖x q - x j‖ / δ := (one_le_div hδ).mpr hdist
    have hdiv_pos : 0 < ‖x q - x j‖ / δ := zero_lt_one.trans_le hdiv_ge1
    have hlog_nn : 0 ≤ Real.logb 2 (‖x q - x j‖ / δ) := Real.logb_nonneg one_lt_two hdiv_ge1
    have hfl_le : (t q : ℝ) ≤ Real.logb 2 (‖x q - x j‖ / δ) := Nat.floor_le hlog_nn
    have hlt_fl : Real.logb 2 (‖x q - x j‖ / δ) < (t q : ℝ) + 1 := Nat.lt_floor_add_one _
    have h1 : (2 : ℝ) ^ (t q) ≤ ‖x q - x j‖ / δ := by
      calc (2 : ℝ) ^ (t q) = (2 : ℝ) ^ (t q : ℝ) := (Real.rpow_natCast 2 (t q)).symm
        _ ≤ (2 : ℝ) ^ (Real.logb 2 (‖x q - x j‖ / δ)) :=
            Real.rpow_le_rpow_of_exponent_le one_le_two hfl_le
        _ = ‖x q - x j‖ / δ := Real.rpow_logb zero_lt_two (by norm_num) hdiv_pos
    have h2 : ‖x q - x j‖ / δ < (2 : ℝ) ^ (t q + 1) := by
      calc ‖x q - x j‖ / δ
          = (2 : ℝ) ^ (Real.logb 2 (‖x q - x j‖ / δ)) :=
            (Real.rpow_logb zero_lt_two (by norm_num) hdiv_pos).symm
        _ < (2 : ℝ) ^ ((t q : ℝ) + 1) :=
            Real.rpow_lt_rpow_of_exponent_lt one_lt_two hlt_fl
        _ = (2 : ℝ) ^ (t q + 1) := by
            rw [← Real.rpow_natCast 2 (t q + 1), Nat.cast_add, Nat.cast_one]
    exact ⟨(le_div_iff₀ hδ).mp h1, (div_lt_iff₀ hδ).mp h2⟩
  let M : ℕ := (Finset.univ.erase j).sup t + 1
  have hmaps : ∀ q ∈ Finset.univ.erase j, t q ∈ Finset.range M := by
    intro q hq
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup hq))
  let C : ℝ := Real.exp (gershgorinC3 * (D : ℝ) - T / 2)
  have hC_pos : 0 < C := Real.exp_pos _
  have hannulus : ∀ m : ℕ,
      ∑ q ∈ (Finset.univ.erase j).filter (fun q ↦ t q = m),
          |krrKernelMatrix (gaussianLevelKernel r₀ l) x j q| ≤
        C * (1 / 2 : ℝ) ^ m := by
    intro m
    let S := (Finset.univ.erase j).filter (fun q ↦ t q = m)
    have hS_inj : Set.InjOn x (S : Set (Fin n)) := by
      intro q₁ _ q₂ _ hxeq
      by_contra hne
      have hsep12 := hsep q₁ q₂ hne
      rw [hxeq, sub_self, norm_zero] at hsep12
      linarith
    let P := S.image x
    have hP_card : P.card = S.card := Finset.card_image_of_injOn hS_inj
    have hP_ball : ∀ y ∈ P, y ∈ Metric.ball (x j) ((2 : ℝ) ^ (m + 1) * δ) := by
      intro y hy
      obtain ⟨q, hqS, rfl⟩ := Finset.mem_image.mp hy
      have hq_erase : q ∈ Finset.univ.erase j := (Finset.mem_filter.mp hqS).1
      have hq_t : t q = m := (Finset.mem_filter.mp hqS).2
      rw [Metric.mem_ball, dist_eq_norm]
      simpa [hq_t] using (ht_bounds q hq_erase).2
    have hP_sep : ∀ y ∈ P, ∀ z ∈ P, y ≠ z → δ ≤ ‖y - z‖ := by
      intro y hy z hz hyz
      obtain ⟨q₁, _, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨q₂, _, rfl⟩ := Finset.mem_image.mp hz
      exact hsep q₁ q₂ (fun hq12 ↦ hyz (congrArg x hq12))
    have hcard_le : (S.card : ℝ) ≤
        Real.exp (gershgorinC3 * (D : ℝ)) * (2 : ℝ) ^ ((m : ℝ) * (D : ℝ)) := by
      have hpack := card_le_pow_of_separated_in_ball D (x j) (by positivity) hδ hP_ball hP_sep
      rw [hP_card] at hpack
      have hbase_le : 2 * ((2 : ℝ) ^ (m + 1) * δ) / δ + 1 ≤
          Real.exp gershgorinC3 * (2 : ℝ) ^ m := by
        have hsimpl : 2 * ((2 : ℝ) ^ (m + 1) * δ) / δ + 1 = (2 : ℝ) ^ (m + 2) + 1 := by
          field_simp [hδ.ne']
          ring
        have hpow_ge : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ one_le_two
        rw [hsimpl, exp_gershgorinC3, pow_add]
        linarith
      calc (S.card : ℝ)
          ≤ (2 * ((2 : ℝ) ^ (m + 1) * δ) / δ + 1) ^ D := hpack
        _ ≤ (Real.exp gershgorinC3 * (2 : ℝ) ^ m) ^ D :=
            pow_le_pow_left₀ (by positivity) hbase_le D
        _ = (Real.exp gershgorinC3) ^ D * ((2 : ℝ) ^ m) ^ D := mul_pow _ _ D
        _ = Real.exp (gershgorinC3 * (D : ℝ)) * (2 : ℝ) ^ ((m : ℝ) * (D : ℝ)) := by
            rw [← Real.exp_nat_mul, mul_comm (D : ℝ) gershgorinC3,
              ← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_natCast ((2 : ℝ) ^ (m : ℝ)) D,
              ← Real.rpow_mul zero_le_two]
    have hterm_le : ∀ q ∈ S,
        |krrKernelMatrix (gaussianLevelKernel r₀ l) x j q| ≤
          Real.exp (-T / 2) * (2 : ℝ) ^ (-(m : ℝ) * T) := by
      intro q hqS
      have hq_erase : q ∈ Finset.univ.erase j := (Finset.mem_filter.mp hqS).1
      have hq_t : t q = m := (Finset.mem_filter.mp hqS).2
      have hdist_qj : (2 : ℝ) ^ m * δ ≤ ‖x j - x q‖ := by
        rw [norm_sub_rev]
        simpa [hq_t] using (ht_bounds q hq_erase).1
      rw [krrKernelMatrix_apply, abs_of_pos (gaussianLevelKernel_pos r₀ l (x j) (x q))]
      exact gaussian_annulus_entry_le hr₀ hδ l m hdist_qj
    have hpow_DT : (2 : ℝ) ^ ((m : ℝ) * ((D : ℝ) - T)) ≤ (1 / 2 : ℝ) ^ m := by
      have hexp_le : (m : ℝ) * ((D : ℝ) - T) ≤ -(m : ℝ) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) m]
      calc (2 : ℝ) ^ ((m : ℝ) * ((D : ℝ) - T))
          ≤ (2 : ℝ) ^ (-(m : ℝ)) := Real.rpow_le_rpow_of_exponent_le one_le_two hexp_le
        _ = (1 / 2 : ℝ) ^ m := by
            rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, ← inv_pow, one_div]
    calc ∑ q ∈ S, |krrKernelMatrix (gaussianLevelKernel r₀ l) x j q|
        ≤ ∑ _q ∈ S, (Real.exp (-T / 2) * (2 : ℝ) ^ (-(m : ℝ) * T)) :=
          Finset.sum_le_sum hterm_le
      _ = (S.card : ℝ) * (Real.exp (-T / 2) * (2 : ℝ) ^ (-(m : ℝ) * T)) := by
          simp
      _ ≤ (Real.exp (gershgorinC3 * (D : ℝ)) * (2 : ℝ) ^ ((m : ℝ) * (D : ℝ))) *
            (Real.exp (-T / 2) * (2 : ℝ) ^ (-(m : ℝ) * T)) :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = C * (2 : ℝ) ^ ((m : ℝ) * ((D : ℝ) - T)) := by
          dsimp only [C]
          rw [mul_mul_mul_comm, ← Real.exp_add, ← Real.rpow_add zero_lt_two]
          congr 2 <;> ring
      _ ≤ C * (1 / 2 : ℝ) ^ m := mul_le_mul_of_nonneg_left hpow_DT hC_pos.le
  have hpart : ∑ q ∈ Finset.univ.erase j, |krrKernelMatrix (gaussianLevelKernel r₀ l) x j q| =
      ∑ m ∈ Finset.range M,
        ∑ q ∈ (Finset.univ.erase j).filter (fun q ↦ t q = m),
          |krrKernelMatrix (gaussianLevelKernel r₀ l) x j q| :=
    (Finset.sum_fiberwise_of_maps_to hmaps _).symm
  have hrhs_eq : 2 * C =
      (2 : ℝ) ^ (1 + (gershgorinC3 * (D : ℝ) - T / 2) / Real.log 2) := by
    dsimp only [C]
    rw [Real.rpow_add zero_lt_two, Real.rpow_one, Real.rpow_def_of_pos zero_lt_two]
    congr 2
    field_simp [hlog2.ne']
  calc ∑ q ∈ Finset.univ.erase j, |krrKernelMatrix (gaussianLevelKernel r₀ l) x j q|
      = ∑ m ∈ Finset.range M,
          ∑ q ∈ (Finset.univ.erase j).filter (fun q ↦ t q = m),
            |krrKernelMatrix (gaussianLevelKernel r₀ l) x j q| := hpart
    _ ≤ ∑ m ∈ Finset.range M, C * (1 / 2 : ℝ) ^ m :=
        Finset.sum_le_sum fun m _ ↦ hannulus m
    _ = C * ∑ m ∈ Finset.range M, (1 / 2 : ℝ) ^ m := (Finset.mul_sum _ _ _).symm
    _ < C * 2 := mul_lt_mul_of_pos_left (sum_half_pow_lt_two M) hC_pos
    _ = 2 * C := mul_comm C 2
    _ = (2 : ℝ) ^ (1 + (gershgorinC3 * (D : ℝ) - T / 2) / Real.log 2) := hrhs_eq

/-- **Sharp repaired large-level Gershgorin LP rate bound**: for $D \ge 1$, $n \ge 1$,
$r_0, \delta, \lambda > 0$, $\delta$-separated nodes $x_1, \dots, x_n \in \mathbb{R}^D$, and
resolution level $l$ satisfying $D + 1 \le g(l)$ and
$2^{1 + (C_3 D - g(l)/2) / \ln 2} < 1 + n\lambda$, the contraction factor satisfies
$$0 < 1 - \varepsilon(l) <
  \Bigl(1 + \bigl(1 - 2^{1 + (C_3 D - g(l)/2) / \ln 2}\bigr) / (n\lambda)\Bigr)^{-1}.$$ -/
theorem lp_krr_gershgorin_rate_bound {D n : ℕ} (hD : 1 ≤ D) [NeZero n]
    {r₀ δ lam : ℝ} (hr₀ : 0 < r₀) (hδ : 0 < δ) (hlam : 0 < lam)
    (x : Fin n → EuclideanSpace ℝ (Fin D))
    (hsep : ∀ i j : Fin n, i ≠ j → δ ≤ ‖x i - x j‖)
    {l : ℕ} (hl : (D : ℝ) + 1 ≤ gershgorinG r₀ δ l)
    (hrhs : (2 : ℝ) ^ (1 + (gershgorinC3 * (D : ℝ) - gershgorinG r₀ δ l / 2) / Real.log 2) <
      1 + (n : ℝ) * lam) :
    let σ_min :=
      (posSemidef_krrKernelMatrix
        (posSemidef_gaussianLevelKernel hr₀ l) x).isHermitian.minEigenvalue
    0 < lpContractionFactor n lam σ_min ∧
      lpContractionFactor n lam σ_min <
        (1 + (1 - (2 : ℝ) ^ (1 + (gershgorinC3 * (D : ℝ) - gershgorinG r₀ δ l / 2) /
          Real.log 2)) / ((n : ℝ) * lam))⁻¹ := by
  intro σ_min
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  let μ : ℝ := (n : ℝ) * lam
  have hμ_pos : 0 < μ := mul_pos hn_pos hlam
  let hK := posSemidef_krrKernelMatrix (posSemidef_gaussianLevelKernel hr₀ l) x
  have hσ_nonneg : 0 ≤ σ_min := hK.isHermitian.posSemidef_iff_minEigenvalue_nonneg.mp hK
  let B : ℝ := (2 : ℝ) ^ (1 + (gershgorinC3 * (D : ℝ) - gershgorinG r₀ δ l / 2) / Real.log 2)
  have hrow : ∀ j : Fin n,
      1 - B < krrKernelMatrix (gaussianLevelKernel r₀ l) x j j -
        ∑ q ∈ Finset.univ.erase j, |krrKernelMatrix (gaussianLevelKernel r₀ l) x j q| := by
    intro j
    have hdiag : krrKernelMatrix (gaussianLevelKernel r₀ l) x j j = 1 :=
      gaussianLevelKernel_self r₀ l (x j)
    rw [hdiag]
    linarith [gaussian_offDiag_sum_lt hD hr₀ hδ x hsep hl j]
  have hσ_gt : 1 - B < σ_min := gershgorin_minEigenvalue_gt hK.isHermitian hrow
  have hden1_pos : 0 < μ + (1 - B) := by linarith
  have hden2_pos : 0 < μ + σ_min := by linarith
  have hinv_eq : (1 + (1 - B) / μ)⁻¹ = μ / (μ + (1 - B)) := by
    have h1 : 1 + (1 - B) / μ = (μ + (1 - B)) / μ := by field_simp [hμ_pos.ne']
    rw [h1, inv_div]
  refine ⟨?_, ?_⟩
  · rw [lpContractionFactor_def]
    positivity
  · rw [lpContractionFactor_def, hinv_eq]
    exact div_lt_div_of_pos_left hμ_pos hden1_pos (by linarith)

private lemma minEigenvalue_fin_two_unit_diag {a : ℝ} (ha : 0 ≤ a)
    {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.IsHermitian)
    (h00 : M 0 0 = 1) (h01 : M 0 1 = a) (h10 : M 1 0 = a) (h11 : M 1 1 = 1) :
    hM.minEigenvalue = 1 - a := by
  have hsymm : M.IsSymm := Matrix.isHermitian_iff_isSymm.mp hM
  have htr : M.trace = 2 := by
    rw [Matrix.trace_fin_two, h00, h11]
    norm_num
  have hdet : M.det = 1 - a ^ 2 := by
    rw [Matrix.det_fin_two, h00, h01, h10, h11]
    ring
  have hsq : M.trace ^ 2 - 4 * M.det = (2 * a) ^ 2 := by
    rw [htr, hdet]
    ring
  rw [hM.minEigenvalue_congr rfl (Matrix.isHermitian_iff_isSymm.mpr hsymm),
    Matrix.minEigenvalue_fin_two_of_isSymm hsymm, hsq, Real.sqrt_sq (by positivity), htr]
  ring

/-- **Large-level counterexample to the un-halved Gershgorin rate bound**: at $D = 1$, $n = 2$,
$r_0 = 1$, $\delta = 1$, $\lambda = 1$, $l = 2$, and $x = (0, 1)$, the level condition
$\log_2(\sqrt{D + 1}\,(r_0/\delta)) \le 2$ holds, yet the bound with $-g(l)$ instead of
$-g(l)/2$ fails because $2 / (3 - \mathrm{e}^{-8}) > 2 / (3 - 10\mathrm{e}^{-16})$. -/
theorem lp_thm_5_2_second_bound_counterexample_large_level :
    let x : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![!₂[(0 : ℝ)], !₂[1]]
    let σ_min :=
      (posSemidef_krrKernelMatrix (posSemidef_gaussianLevelKernel zero_lt_one 2) x)
        |>.isHermitian.minEigenvalue
    Real.logb 2 (Real.sqrt ((1 : ℝ) + 1) * (1 / 1)) ≤ 2 ∧
      ¬ (lpContractionFactor 2 1 σ_min <
        (1 + (1 - (2 : ℝ) ^ (1 + (gershgorinC3 * (1 : ℝ) - gershgorinG 1 1 2) /
          Real.log 2)) / ((2 : ℝ) * 1))⁻¹) := by
  intro x σ_min
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨?_, ?_⟩
  · have harg : Real.sqrt ((1 : ℝ) + 1) * (1 / 1) ≤ (2 : ℝ) ^ (2 : ℝ) := by
      have hsq : Real.sqrt 2 ≤ 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.sqrt_le_sqrt (by norm_num)
      norm_num
      linarith
    calc Real.logb 2 (Real.sqrt ((1 : ℝ) + 1) * (1 / 1))
        ≤ Real.logb 2 ((2 : ℝ) ^ (2 : ℝ)) :=
          (Real.logb_le_logb one_lt_two (by positivity) (by positivity)).mpr harg
      _ = 2 := Real.logb_rpow zero_lt_two (by norm_num)
  · intro hlt
    have hdist : ‖x 0 - x 1‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
      simp [x]
    let hK := posSemidef_krrKernelMatrix (posSemidef_gaussianLevelKernel zero_lt_one 2) x
    have hK00 : krrKernelMatrix (gaussianLevelKernel 1 2) x 0 0 = 1 :=
      gaussianLevelKernel_self 1 2 (x 0)
    have hK11 : krrKernelMatrix (gaussianLevelKernel 1 2) x 1 1 = 1 :=
      gaussianLevelKernel_self 1 2 (x 1)
    have hK01 : krrKernelMatrix (gaussianLevelKernel 1 2) x 0 1 = Real.exp (-8) := by
      rw [krrKernelMatrix_apply, gaussianLevelKernel_eq_exp zero_lt_one 2 (x 0) (x 1), hdist]
      congr 1; norm_num
    have hK10 : krrKernelMatrix (gaussianLevelKernel 1 2) x 1 0 = Real.exp (-8) := by
      rw [krrKernelMatrix_apply, gaussianLevelKernel_symm]
      exact hK01
    have hmin : σ_min = 1 - Real.exp (-8) :=
      minEigenvalue_fin_two_unit_diag (Real.exp_pos _).le hK.isHermitian hK00 hK01 hK10 hK11
    have hG2 : gershgorinG 1 1 2 = 16 := by
      rw [gershgorinG_def, div_one, Real.logb_one, sub_zero]
      norm_num
    have hpow_eq : (2 : ℝ) ^ (1 + (gershgorinC3 * (1 : ℝ) - gershgorinG 1 1 2) / Real.log 2) =
        10 * Real.exp (-16) := by
      rw [hG2, mul_one, Real.rpow_add zero_lt_two, Real.rpow_one, Real.rpow_def_of_pos zero_lt_two]
      have harg : Real.log 2 * ((gershgorinC3 - 16) / Real.log 2) = gershgorinC3 + (-16) := by
        field_simp [hlog2.ne']
        ring
      rw [harg, Real.exp_add, exp_gershgorinC3]
      ring
    have he1_gt2 : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    have he8_gt : (10 : ℝ) < Real.exp 8 := by
      have hpow : (2 : ℝ) ^ 8 < (Real.exp 1) ^ 8 :=
        pow_lt_pow_left₀ he1_gt2 zero_le_two (by norm_num)
      rw [← Real.exp_nat_mul] at hpow
      norm_num at hpow
      linarith
    have hexp_cmp : 10 * Real.exp (-16) < Real.exp (-8) := by
      have he16_pos : 0 < Real.exp (-16) := Real.exp_pos _
      calc 10 * Real.exp (-16)
          < Real.exp 8 * Real.exp (-16) := mul_lt_mul_of_pos_right he8_gt he16_pos
        _ = Real.exp (-8) := by rw [← Real.exp_add]; norm_num
    have he8_lt1 : Real.exp (-8) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have h16_pos : 0 < Real.exp (-16) := Real.exp_pos _
    have hlhs_eq : lpContractionFactor 2 1 σ_min = 2 / (3 - Real.exp (-8)) := by
      rw [lpContractionFactor_def, hmin]
      ring
    have hrhs_eq : (1 + (1 - (2 : ℝ) ^ (1 + (gershgorinC3 * (1 : ℝ) - gershgorinG 1 1 2) /
          Real.log 2)) / ((2 : ℝ) * 1))⁻¹ = 2 / (3 - 10 * Real.exp (-16)) := by
      rw [hpow_eq]
      have hden : 3 - 10 * Real.exp (-16) ≠ 0 := by linarith
      have h1 : 1 + (1 - 10 * Real.exp (-16)) / ((2 : ℝ) * 1) =
          (3 - 10 * Real.exp (-16)) / 2 := by ring
      rw [h1, inv_div]
    rw [hlhs_eq, hrhs_eq] at hlt
    have hrev : 2 / (3 - 10 * Real.exp (-16)) < 2 / (3 - Real.exp (-8)) :=
      div_lt_div_of_pos_left zero_lt_two (by linarith) (by linarith)
    exact not_lt.mpr hrev.le hlt

/-- **Negative-denominator counterexample to the low-threshold Gershgorin rate bound**: at $D = 1$,
$n = 2$, $r_0 = 1$, $\delta = 1$, $\lambda = 1/2$, and $l = 0$, the threshold condition
$\log_2(\sqrt{D/2}\,(r_0/\delta)) < 0$ holds, yet the unguarded right-hand side is strictly
negative. -/
theorem lp_thm_5_2_second_bound_counterexample_neg_rhs :
    Real.logb 2 (Real.sqrt ((1 : ℝ) / 2) * (1 / 1)) < 0 ∧
      (1 + (1 - (2 : ℝ) ^ (1 + (gershgorinC3 * (1 : ℝ) - gershgorinG 1 1 0) /
        Real.log 2)) / ((2 : ℝ) * (1 / 2)))⁻¹ < 0 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨?_, ?_⟩
  · have harg_lt : Real.sqrt ((1 : ℝ) / 2) * (1 / 1) < 1 := by
      rw [div_one, mul_one, ← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rw [← Real.logb_one (b := 2)]
    exact Real.logb_lt_logb one_lt_two (by positivity) harg_lt
  · have hG0 : gershgorinG 1 1 0 = 1 := by
      rw [gershgorinG_def, div_one, Real.logb_one, sub_zero, Nat.cast_zero, Real.rpow_zero]
    have hpow_eq : (2 : ℝ) ^ (1 + (gershgorinC3 * (1 : ℝ) - gershgorinG 1 1 0) / Real.log 2) =
        10 * Real.exp (-1) := by
      rw [hG0, mul_one, Real.rpow_add zero_lt_two, Real.rpow_one, Real.rpow_def_of_pos zero_lt_two]
      have harg : Real.log 2 * ((gershgorinC3 - 1) / Real.log 2) = gershgorinC3 + (-1) := by
        field_simp [hlog2.ne']
        ring
      rw [harg, Real.exp_add, exp_gershgorinC3]
      ring
    have he_neg_ge : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
      have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
      calc (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 := by norm_num
        _ ≤ (Real.exp (-(1 / 2 : ℝ))) ^ 2 := pow_le_pow_left₀ (by norm_num) hhalf 2
        _ = Real.exp (-1) := by rw [← Real.exp_nat_mul]; norm_num
    rw [hpow_eq]
    exact inv_lt_zero.mpr (by linarith)

end GershgorinRateBounds

end Papers.arxiv_2108_10411
