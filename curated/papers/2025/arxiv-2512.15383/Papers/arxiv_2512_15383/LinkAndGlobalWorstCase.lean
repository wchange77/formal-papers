module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunjie Fan, Matteo Sesia, "Interpretable
   Multivariate Conformal Prediction with Fast Transductive Standardization", arXiv:2512.15383
   (v1), https://arxiv.org/abs/2512.15383v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_15383.StandardizationStats
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.OrderClosed

/-!
# Explicit Link Functions and Global-Worst-Case Rescaling

Explicit monotone link functions inverting transductive standardized residual bounds, almost-sure
finiteness of transductive oracle quantiles above the sample-size threshold, and closed-form
Global-worst-case (GWC) rescaling transformations and prediction sets for `arXiv:2512.15383v1`
under standard Lean axioms.

## Main declarations

- `samuelsonBound`, `linkFunReal`, `linkFun`, `linkFun_nonneg`, `linkFun_mono`,
  `linkFun_lt_top_iff`, `linkFunReal_pos_of_gt_neg_zero_ratio`: explicit link functions
  $\omega_j(c)$ and structural monotonicity and finiteness properties.
- `zscore_le_iff_le_linkFunReal`, `oracleScore_last_le_iff_ae`, `oracleLinkPredSet`,
  `mem_oraclePredSet_iff_mem_oracleLinkPredSet_ae`, `oracleLinkPredSet_subset_of_quantile_le`,
  `oracleQuantile_lt_samuelsonBound_ae`, `linkFun_oracleQuantile_lt_top_ae`: Lemma 1 and Lemma 2.
- `gwcRatio`, `bddAbove_image_gwcRatio`, `gwcPhiSup`, `gwcCritPoint`, `gwcPhiClosed`,
  `gwcPhiSup_eq_gwcPhiClosed`, `gwcScore`, `gwcQuantile`, `gwcThresholds`, `gwcPredSet`,
  `oracleScore_le_gwcPhiSup`, `oracleQuantile_le_gwcQuantile_ae`,
  `oracleLinkPredSet_subset_gwcPredSet_ae`: Lemma 3 and GWC prediction sets.

## Source correspondence

- `body.tex:256-322`, `supplementary.tex:280-368`: `samuelsonBound`,
  `linkFunReal`, `linkFun`, `zscore_le_iff_le_linkFunReal`, `oracleScore_last_le_iff_ae`,
  `oracleLinkPredSet`, `mem_oraclePredSet_iff_mem_oracleLinkPredSet_ae`,
  `oracleLinkPredSet_subset_of_quantile_le`, `oracleQuantile_lt_samuelsonBound_ae`,
  `linkFun_oracleQuantile_lt_top_ae`.
- `body.tex:326-385`, `supplementary.tex:92-103`, `supplementary.tex:394-438`: `gwcRatio`,
  `bddAbove_image_gwcRatio`,
  `gwcPhiSup`, `gwcCritPoint`, `gwcPhiClosed`, `gwcPhiSup_eq_gwcPhiClosed`, `gwcScore`,
  `gwcQuantile`, `gwcThresholds`, `gwcPredSet`, `gwcPredSet_eq_sup`, `oracleScore_le_gwcPhiSup`,
  `oracleQuantile_le_gwcQuantile_ae`, `oracleLinkPredSet_subset_gwcPredSet_ae`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology

namespace Papers.arxiv_2512_15383

/-! ### Samuelson Cutoff and Explicit Link Functions -/

section LinkFunctions

variable {Ω X : Type*} [MeasurableSpace Ω] {n d : ℕ}

/-- Samuelson standardized deviation cutoff $n / \sqrt{n + 1}$. -/
noncomputable def samuelsonBound (n : ℕ) : ℝ := (n : ℝ) / √((n : ℝ) + 1)

theorem samuelsonBound_def (n : ℕ) : samuelsonBound n = (n : ℝ) / √((n : ℝ) + 1) := by rfl

theorem samuelsonBound_nonneg (n : ℕ) : 0 ≤ samuelsonBound n := by
  rw [samuelsonBound_def]; positivity

theorem samuelsonBound_pos {n : ℕ} (hn : 0 < n) : 0 < samuelsonBound n := by
  rw [samuelsonBound_def]; have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn; positivity

private lemma sq_samuelsonBound (n : ℕ) : samuelsonBound n ^ 2 = (n : ℝ) ^ 2 / ((n : ℝ) + 1) := by
  rw [samuelsonBound_def, div_pow, Real.sq_sqrt (by positivity)]

private lemma denom_pos_of_abs_lt_samuelsonBound {n : ℕ} {c : ℝ} (hc : |c| < samuelsonBound n) :
    0 < (n : ℝ) ^ 2 - ((n : ℝ) + 1) * c ^ 2 := by
  have hsq : c ^ 2 < samuelsonBound n ^ 2 := by
    rw [← sq_abs c]; exact pow_lt_pow_left₀ hc (abs_nonneg c) two_ne_zero
  rw [sq_samuelsonBound, lt_div_iff₀ (by positivity)] at hsq; linarith

private lemma sq_samuelsonBound_le_of_le {n : ℕ} {a : ℝ} (ha : samuelsonBound n ≤ a) :
    (n : ℝ) ^ 2 ≤ ((n : ℝ) + 1) * a ^ 2 := by
  have hp := pow_le_pow_left₀ (samuelsonBound_nonneg n) ha 2
  rw [sq_samuelsonBound, div_le_iff₀ (by positivity)] at hp; linarith

/-- Explicit link function $\omega_j(c) \in \overline{\mathbb{R}}$ on real thresholds $c \in
\mathbb{R}$. -/
noncomputable def linkFunReal (n : ℕ) (μ σ c : ℝ) : EReal :=
  if c ≤ -samuelsonBound n then (0 : EReal)
  else if c < 0 then ((max 0 (μ - σ * |c| *
    √(((n : ℝ) + 1) ^ 2 / ((n : ℝ) ^ 2 - ((n : ℝ) + 1) * c ^ 2))) : ℝ) : EReal)
  else if c < samuelsonBound n then ((μ + σ * |c| *
    √(((n : ℝ) + 1) ^ 2 / ((n : ℝ) ^ 2 - ((n : ℝ) + 1) * c ^ 2)) : ℝ) : EReal)
  else ⊤

theorem linkFunReal_def (n : ℕ) (μ σ c : ℝ) :
    linkFunReal n μ σ c = if c ≤ -samuelsonBound n then (0 : EReal)
      else if c < 0 then ((max 0 (μ - σ * |c| *
        √(((n : ℝ) + 1) ^ 2 / ((n : ℝ) ^ 2 - ((n : ℝ) + 1) * c ^ 2))) : ℝ) : EReal)
      else if c < samuelsonBound n then ((μ + σ * |c| *
        √(((n : ℝ) + 1) ^ 2 / ((n : ℝ) ^ 2 - ((n : ℝ) + 1) * c ^ 2)) : ℝ) : EReal)
      else ⊤ := by rfl

theorem linkFunReal_of_le_neg_samuelsonBound {n : ℕ} {μ σ c : ℝ} (hc : c ≤ -samuelsonBound n) :
    linkFunReal n μ σ c = 0 := by rw [linkFunReal_def, ite_eq_left_iff.mpr fun h ↦ (h hc).elim]

theorem linkFunReal_of_neg {n : ℕ} {μ σ c : ℝ} (hc_gt : -samuelsonBound n < c) (hc_neg : c < 0) :
    linkFunReal n μ σ c = ((max 0 (μ - σ * |c| *
      √(((n : ℝ) + 1) ^ 2 / ((n : ℝ) ^ 2 - ((n : ℝ) + 1) * c ^ 2))) : ℝ) : EReal) := by
  rw [linkFunReal_def]; split_ifs <;> first | rfl | linarith

theorem linkFunReal_of_nonneg_of_lt {n : ℕ} {μ σ c : ℝ}
    (hc_nonneg : 0 ≤ c) (hc_lt : c < samuelsonBound n) :
    linkFunReal n μ σ c = ((μ + σ * |c| *
      √(((n : ℝ) + 1) ^ 2 / ((n : ℝ) ^ 2 - ((n : ℝ) + 1) * c ^ 2)) : ℝ) : EReal) := by
  have hsb := samuelsonBound_nonneg n; rw [linkFunReal_def]; split_ifs <;> first | rfl | linarith

theorem linkFunReal_of_samuelsonBound_le {n : ℕ} {μ σ c : ℝ}
    (hn : 0 < n) (hc : samuelsonBound n ≤ c) : linkFunReal n μ σ c = ⊤ := by
  have hsb := samuelsonBound_pos hn; rw [linkFunReal_def]; split_ifs <;> first | rfl | linarith

/-- Extended link function $\omega_j : \overline{\mathbb{R}} \to \overline{\mathbb{R}}$ mapping
$\bot \mapsto 0$, $(c : \mathbb{R}) \mapsto \omega_j(c)$, and $\top \mapsto \top$. -/
noncomputable def linkFun (n : ℕ) (μ σ : ℝ) (q : EReal) : EReal :=
  match q with | ⊥ => 0 | (c : ℝ) => linkFunReal n μ σ c | ⊤ => ⊤

theorem linkFun_def (n : ℕ) (μ σ : ℝ) (q : EReal) :
    linkFun n μ σ q = match q with | ⊥ => 0 | (c : ℝ) => linkFunReal n μ σ c | ⊤ => ⊤ := by rfl

@[simp, grind =] theorem linkFun_bot (n : ℕ) (μ σ : ℝ) : linkFun n μ σ ⊥ = 0 := by rfl
@[simp, grind =] theorem linkFun_top (n : ℕ) (μ σ : ℝ) : linkFun n μ σ ⊤ = ⊤ := by rfl
@[simp, grind =] theorem linkFun_coe (n : ℕ) (μ σ c : ℝ) :
    linkFun n μ σ (c : EReal) = linkFunReal n μ σ c := by rfl

/-- Non-negativity of `linkFun` whenever $\mu \ge 0$ and $\sigma \ge 0$. -/
theorem linkFun_nonneg {n : ℕ} {μ σ : ℝ} (hμ : 0 ≤ μ) (hσ : 0 ≤ σ) (q : EReal) :
    (0 : EReal) ≤ linkFun n μ σ q := by
  induction q using EReal.rec with
  | bot | top => simp
  | coe c =>
    rw [linkFun_coe, linkFunReal_def]; split_ifs
    · exact le_rfl
    · exact EReal.coe_nonneg.mpr (le_max_left 0 _)
    · exact EReal.coe_nonneg.mpr (by positivity)
    · exact le_top

private lemma mul_sqrt_factor_mono {n : ℕ} {a b : ℝ}
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hb : b < samuelsonBound n) :
    a * √(((n : ℝ) + 1) ^ 2 / ((n : ℝ) ^ 2 - ((n : ℝ) + 1) * a ^ 2)) ≤
      b * √(((n : ℝ) + 1) ^ 2 / ((n : ℝ) ^ 2 - ((n : ℝ) + 1) * b ^ 2)) := by
  have hb0 : 0 ≤ b := ha0.trans hab
  have hdb := denom_pos_of_abs_lt_samuelsonBound (by rwa [abs_of_nonneg hb0] : |b| < _)
  have hsq_le : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ha0 hab 2
  have hden_le : (n : ℝ) ^ 2 - ((n : ℝ) + 1) * b ^ 2 ≤ (n : ℝ) ^ 2 - ((n : ℝ) + 1) * a ^ 2 := by
    nlinarith [show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity]
  exact mul_le_mul hab
    (Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (sq_nonneg ((n : ℝ) + 1)) hdb hden_le))
    (Real.sqrt_nonneg _) hb0

/-- Monotonicity of `linkFun` on $\overline{\mathbb{R}}$ when $n > 0$, $\mu \ge 0$, and
$\sigma \ge 0$. -/
theorem linkFun_mono {n : ℕ} {μ σ : ℝ} (hn : 0 < n) (hμ : 0 ≤ μ) (hσ : 0 ≤ σ) :
    Monotone (linkFun n μ σ) := by
  intro q₁ q₂ hq
  induction q₁ using EReal.rec with
  | bot => rw [linkFun_bot]; exact linkFun_nonneg hμ hσ q₂
  | top => rw [top_le_iff.mp hq]
  | coe c₁ =>
    induction q₂ using EReal.rec with
    | bot => exact (not_le_of_gt (EReal.bot_lt_coe c₁) hq).elim
    | top => simp
    | coe c₂ =>
      have hc : c₁ ≤ c₂ := EReal.coe_le_coe_iff.mp hq
      rw [linkFun_coe, linkFun_coe]
      by_cases h1 : c₁ ≤ -samuelsonBound n
      · rw [linkFunReal_of_le_neg_samuelsonBound h1]; simpa using linkFun_nonneg hμ hσ (c₂ : EReal)
      push Not at h1
      by_cases h2_top : samuelsonBound n ≤ c₂
      · rw [linkFunReal_of_samuelsonBound_le hn h2_top]; exact le_top
      push Not at h2_top
      by_cases hc₁_neg : c₁ < 0
      · rw [linkFunReal_of_neg h1 hc₁_neg]
        by_cases hc₂_neg : c₂ < 0
        · rw [linkFunReal_of_neg (h1.trans_le hc) hc₂_neg, EReal.coe_le_coe_iff]
          have habs : |c₂| ≤ |c₁| := by rw [abs_of_neg hc₁_neg, abs_of_neg hc₂_neg]; linarith
          have hm := mul_sqrt_factor_mono (abs_nonneg c₂) habs
            (by rw [abs_of_neg hc₁_neg]; linarith : |c₁| < samuelsonBound n)
          rw [← sq_abs c₁, ← sq_abs c₂]
          exact max_le_max_left 0 (by linarith [mul_le_mul_of_nonneg_left hm hσ])
        · push Not at hc₂_neg
          rw [linkFunReal_of_nonneg_of_lt hc₂_neg h2_top, EReal.coe_le_coe_iff]
          have h₂ : 0 ≤ σ * |c₂| *
              √(((n : ℝ) + 1) ^ 2 / ((n : ℝ) ^ 2 - ((n : ℝ) + 1) * c₂ ^ 2)) := by positivity
          have h₁ : 0 ≤ σ * |c₁| *
              √(((n : ℝ) + 1) ^ 2 / ((n : ℝ) ^ 2 - ((n : ℝ) + 1) * c₁ ^ 2)) := by positivity
          exact max_le (by positivity) (by linarith)
      · push Not at hc₁_neg
        rw [linkFunReal_of_nonneg_of_lt hc₁_neg (hc.trans_lt h2_top),
          linkFunReal_of_nonneg_of_lt (hc₁_neg.trans hc) h2_top, EReal.coe_le_coe_iff,
          abs_of_nonneg hc₁_neg, abs_of_nonneg (hc₁_neg.trans hc)]
        linarith [mul_le_mul_of_nonneg_left (mul_sqrt_factor_mono hc₁_neg hc h2_top) hσ]

/-- Finiteness characterization: for $n > 0$, $\omega_j(q) < \top$ iff $q < n / \sqrt{n + 1}$. -/
theorem linkFun_lt_top_iff {n : ℕ} (hn : 0 < n) (μ σ : ℝ) (q : EReal) :
    linkFun n μ σ q < ⊤ ↔ q < (samuelsonBound n : EReal) := by
  induction q using EReal.rec with
  | bot => simp [EReal.bot_lt_coe]
  | top => simp
  | coe c =>
    rw [linkFun_coe, EReal.coe_lt_coe_iff]
    by_cases hc : c < samuelsonBound n
    · exact ⟨fun _ ↦ hc, fun _ ↦ by rw [linkFunReal_def]; split_ifs <;> exact EReal.coe_lt_top _⟩
    · push Not at hc; rw [linkFunReal_of_samuelsonBound_le hn hc]
      exact ⟨fun h ↦ (lt_irrefl ⊤ h).elim, fun h ↦ (not_lt_of_ge hc h).elim⟩

/-- Strict positivity of `linkFunReal` above the zero-placeholder threshold
$c_0 = -(\frac{n \mu}{n + 1}) / \sqrt{\frac{\mu^2}{n + 1} + \sigma^2}$ when $n > 0$, $\mu > 0$,
and $\sigma > 0$. -/
theorem linkFunReal_pos_of_gt_neg_zero_ratio {n : ℕ} {μ σ c : ℝ} (hn : 0 < n) (hμ : 0 < μ)
    (hσ : 0 < σ) (hc : -((n : ℝ) * μ / ((n : ℝ) + 1)) / √(μ ^ 2 / ((n : ℝ) + 1) + σ ^ 2) < c) :
    (0 : EReal) < linkFunReal n μ σ c := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  let D0 : ℝ := μ ^ 2 / ((n : ℝ) + 1) + σ ^ 2; have hD0_pos : 0 < D0 := by positivity
  let c0 : ℝ := -((n : ℝ) * μ / ((n : ℝ) + 1)) / √D0
  have hc0_sq : c0 ^ 2 = (n : ℝ) ^ 2 * μ ^ 2 / (((n : ℝ) + 1) ^ 2 * D0) := by
    dsimp [c0]; rw [div_pow, neg_sq, div_pow, mul_pow, Real.sq_sqrt hD0_pos.le, div_div]
  have hrem_c0 : (n : ℝ) ^ 2 - ((n : ℝ) + 1) * c0 ^ 2 = (n : ℝ) ^ 2 * σ ^ 2 / D0 := by
    rw [hc0_sq]; dsimp [D0]; field_simp [hn1_pos.ne', hD0_pos.ne']; ring
  have hc0_neg : c0 < 0 :=
    div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (Real.sqrt_pos.mpr hD0_pos)
  have hden_c0_pos : 0 < (n : ℝ) ^ 2 - ((n : ℝ) + 1) * c0 ^ 2 := by rw [hrem_c0]; positivity
  have hc0_gt_sb : -samuelsonBound n < c0 := by
    have hsq_lt : c0 ^ 2 < samuelsonBound n ^ 2 := by
      rw [sq_samuelsonBound, lt_div_iff₀ hn1_pos]; linarith
    by_contra hge; push Not at hge
    linarith [sq_samuelsonBound_le_of_le (show samuelsonBound n ≤ -c0 by linarith), neg_sq c0]
  by_cases hc_neg : c < 0
  · rw [linkFunReal_of_neg (hc0_gt_sb.trans hc) hc_neg, EReal.coe_pos]
    have habs_lt : |c| < |c0| := by rw [abs_of_neg hc_neg, abs_of_neg hc0_neg]; linarith
    have hc_sq_lt : c ^ 2 < c0 ^ 2 := by
      rw [← sq_abs c, ← sq_abs c0]; exact pow_lt_pow_left₀ habs_lt (abs_nonneg c) two_ne_zero
    have hdiv_le := div_le_div_of_nonneg_left (sq_nonneg ((n : ℝ) + 1)) hden_c0_pos
      (by nlinarith : (n : ℝ) ^ 2 - ((n : ℝ) + 1) * c0 ^ 2 ≤ (n : ℝ) ^ 2 - ((n : ℝ) + 1) * c ^ 2)
    have hprod_lt := (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdiv_le)
      (by positivity)).trans_lt (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left habs_lt hσ)
        (Real.sqrt_pos.mpr (div_pos (by positivity) hden_c0_pos)))
    have hprod_eq_μ :
        σ * |c0| * √(((n : ℝ) + 1) ^ 2 / ((n : ℝ) ^ 2 - ((n : ℝ) + 1) * c0 ^ 2)) = μ := by
      have habs_c0 : |c0| = ((n : ℝ) * μ / ((n : ℝ) + 1)) / √D0 := by
        rw [abs_of_neg hc0_neg]; dsimp [c0]; ring
      have hdiv_eq : ((n : ℝ) + 1) ^ 2 / ((n : ℝ) ^ 2 * σ ^ 2 / D0) =
          (((n : ℝ) + 1) / ((n : ℝ) * σ)) ^ 2 * D0 := by
        field_simp [hn_pos.ne', hσ.ne', hD0_pos.ne']
      rw [hrem_c0, habs_c0, hdiv_eq, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      field_simp [hn_pos.ne', hn1_pos.ne', hσ.ne', (Real.sqrt_pos.mpr hD0_pos).ne']
    exact lt_max_of_lt_right (by linarith)
  · push Not at hc_neg
    by_cases hc_lt : c < samuelsonBound n
    · rw [linkFunReal_of_nonneg_of_lt hc_neg hc_lt, EReal.coe_pos]
      have : 0 ≤ σ * |c| *
          √(((n : ℝ) + 1) ^ 2 / ((n : ℝ) ^ 2 - ((n : ℝ) + 1) * c ^ 2)) := by positivity
      linarith
    · rw [linkFunReal_of_samuelsonBound_le hn (not_lt.mp hc_lt)]; exact EReal.coe_lt_top 0

private lemma zscore_quad_iff_le_linkFunReal {n : ℕ} (hn : 0 < n) {μ σ z : ℝ}
    (hσ : 0 < σ) (hz : 0 < z) (c : ℝ) :
    (n : ℝ) / ((n : ℝ) + 1) * (z - μ) ≤ c * √((z - μ) ^ 2 / ((n : ℝ) + 1) + σ ^ 2) ↔
      (z : EReal) ≤ linkFunReal n μ σ c := by
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn1_sq : 0 < ((n : ℝ) + 1) ^ 2 := by positivity
  have hnd : 0 ≤ (n : ℝ) / ((n : ℝ) + 1) := by positivity
  let S := (z - μ) ^ 2 / ((n : ℝ) + 1) + σ ^ 2; have hS : 0 < S := by positivity
  have hident : (c ^ 2 * S - ((n : ℝ) / ((n : ℝ) + 1)) ^ 2 * (z - μ) ^ 2) * ((n : ℝ) + 1) ^ 2 =
      c ^ 2 * σ ^ 2 * ((n : ℝ) + 1) ^ 2 - (z - μ) ^ 2 * ((n : ℝ) ^ 2 - ((n : ℝ) + 1) * c ^ 2) := by
    dsimp [S]; field_simp [hn1_pos.ne']; ring
  change (n : ℝ) / ((n : ℝ) + 1) * (z - μ) ≤ c * √S ↔ (z : EReal) ≤ linkFunReal n μ σ c
  by_cases hc_le_neg : c ≤ -samuelsonBound n
  · rw [linkFunReal_of_le_neg_samuelsonBound hc_le_neg]
    refine iff_of_false (fun hineq ↦ ?_) (not_le_of_gt (EReal.coe_pos.mpr hz))
    have hc_neg : c < 0 := by linarith [samuelsonBound_pos hn]
    have hcz := mul_neg_of_neg_of_pos hc_neg (Real.sqrt_pos.mpr hS)
    have hsq := pow_le_pow_left₀ (neg_nonneg.mpr hcz.le) (neg_le_neg hineq) 2
    rw [neg_sq, neg_sq, mul_pow, Real.sq_sqrt hS.le, mul_pow] at hsq
    have hc_sq : (n : ℝ) ^ 2 ≤ ((n : ℝ) + 1) * c ^ 2 := by
      simpa [neg_sq] using sq_samuelsonBound_le_of_le (show samuelsonBound n ≤ -c by linarith)
    have hQ : 0 < c ^ 2 * σ ^ 2 * ((n : ℝ) + 1) ^ 2 -
        (z - μ) ^ 2 * ((n : ℝ) ^ 2 - ((n : ℝ) + 1) * c ^ 2) := sub_pos.mpr (lt_of_le_of_lt
      (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith))
      (mul_pos (mul_pos (sq_pos_of_ne_zero hc_neg.ne) (sq_pos_of_pos hσ)) hn1_sq))
    linarith [hident, mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hsq) hn1_sq.le]
  push Not at hc_le_neg
  by_cases hc_lt : c < samuelsonBound n
  · have habs_lt : |c| < samuelsonBound n := abs_lt.mpr ⟨by linarith, hc_lt⟩
    have hden := denom_pos_of_abs_lt_samuelsonBound habs_lt
    let R := σ * |c| * √(((n : ℝ) + 1) ^ 2 / ((n : ℝ) ^ 2 - ((n : ℝ) + 1) * c ^ 2))
    have hR0 : 0 ≤ R := by positivity
    have hsq_fac : (c ^ 2 * S - ((n : ℝ) / ((n : ℝ) + 1)) ^ 2 * (z - μ) ^ 2) *
        ((n : ℝ) + 1) ^ 2 = (R ^ 2 - (z - μ) ^ 2) * ((n : ℝ) ^ 2 - ((n : ℝ) + 1) * c ^ 2) := by
      have hR_sq : R ^ 2 = σ ^ 2 * c ^ 2 *
          (((n : ℝ) + 1) ^ 2 / ((n : ℝ) ^ 2 - ((n : ℝ) + 1) * c ^ 2)) := by
        dsimp [R]
        rw [mul_pow, mul_pow, sq_abs, Real.sq_sqrt (div_nonneg (sq_nonneg _) hden.le)]
      rw [hR_sq, hident]
      have hcancel : σ ^ 2 * c ^ 2 * (((n : ℝ) + 1) ^ 2 / ((n : ℝ) ^ 2 - ((n : ℝ) + 1) * c ^ 2)) *
          ((n : ℝ) ^ 2 - ((n : ℝ) + 1) * c ^ 2) = c ^ 2 * σ ^ 2 * ((n : ℝ) + 1) ^ 2 := by
        rw [mul_assoc, div_mul_cancel₀ _ hden.ne']; ring
      linarith
    by_cases hc_neg : c < 0
    · rw [linkFunReal_of_neg hc_le_neg hc_neg, EReal.coe_le_coe_iff]
      constructor
      · intro hineq
        have hcz := mul_neg_of_neg_of_pos hc_neg (Real.sqrt_pos.mpr hS)
        have hzu := neg_of_mul_neg_right (hineq.trans_lt hcz) hnd
        have hsq := pow_le_pow_left₀ (neg_nonneg.mpr hcz.le) (neg_le_neg hineq) 2
        rw [neg_sq, neg_sq, mul_pow, Real.sq_sqrt hS.le, mul_pow] at hsq
        have hmul := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hsq) hn1_sq.le
        rw [hsq_fac] at hmul
        have hR_le : R ^ 2 ≤ (μ - z) ^ 2 := by
          have := nonpos_of_mul_nonpos_left hmul hden
          linarith [show (z - μ) ^ 2 = (μ - z) ^ 2 by ring]
        exact le_trans (by linarith [le_of_sq_le_sq hR_le (by linarith)]) (le_max_right 0 (μ - R))
      · intro hmax
        have hz_le : z ≤ μ - R := by rcases le_max_iff.mp hmax with h0 | h1 <;> linarith
        have hR_sq : R ^ 2 ≤ (z - μ) ^ 2 := by
          rw [show (z - μ) ^ 2 = (μ - z) ^ 2 by ring]
          exact pow_le_pow_left₀ hR0 (show R ≤ μ - z by linarith) 2
        have hmul : (R ^ 2 - (z - μ) ^ 2) * ((n : ℝ) ^ 2 - ((n : ℝ) + 1) * c ^ 2) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith) hden.le
        have hsub := sub_nonpos.mp (nonpos_of_mul_nonpos_left (hsq_fac.symm ▸ hmul) hn1_sq)
        rw [← Real.sq_sqrt hS.le, ← mul_pow, ← mul_pow, ← neg_sq (c * √S),
          ← neg_sq ((n : ℝ) / ((n : ℝ) + 1) * (z - μ))] at hsub
        linarith [le_of_sq_le_sq hsub
          (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hnd (by linarith)))]
    · push Not at hc_neg
      rw [linkFunReal_of_nonneg_of_lt hc_neg hc_lt, EReal.coe_le_coe_iff]
      constructor
      · intro hineq; by_cases hzu : z - μ ≤ 0; · linarith
        have hsq := pow_le_pow_left₀ (mul_nonneg hnd (not_le.mp hzu).le) hineq 2
        rw [mul_pow, mul_pow, Real.sq_sqrt hS.le] at hsq
        have hmul := mul_nonneg (sub_nonneg.mpr hsq) hn1_sq.le
        rw [hsq_fac] at hmul
        linarith [le_of_sq_le_sq (sub_nonneg.mp (nonneg_of_mul_nonneg_left hmul hden)) hR0]
      · intro hz_le; by_cases hzu : z - μ ≤ 0
        · exact (mul_nonpos_of_nonneg_of_nonpos hnd hzu).trans (by positivity)
        have hu_sq := pow_le_pow_left₀ (not_le.mp hzu).le (show z - μ ≤ R by linarith) 2
        have hmul : 0 ≤ (R ^ 2 - (z - μ) ^ 2) * ((n : ℝ) ^ 2 - ((n : ℝ) + 1) * c ^ 2) :=
          mul_nonneg (by linarith) hden.le
        have hsub := sub_nonneg.mp (nonneg_of_mul_nonneg_left (hsq_fac.symm ▸ hmul) hn1_sq)
        rw [← Real.sq_sqrt hS.le, ← mul_pow, ← mul_pow] at hsub
        exact le_of_sq_le_sq hsub (mul_nonneg hc_neg (Real.sqrt_nonneg S))
  · push Not at hc_lt; rw [linkFunReal_of_samuelsonBound_le hn hc_lt]; refine iff_of_true ?_ le_top
    by_cases hzu : z - μ ≤ 0
    · exact (mul_nonpos_of_nonneg_of_nonpos hnd hzu).trans
        (mul_nonneg ((samuelsonBound_nonneg n).trans hc_lt) (Real.sqrt_nonneg S))
    have hc_sq := sq_samuelsonBound_le_of_le hc_lt
    have hQ : 0 ≤ c ^ 2 * σ ^ 2 * ((n : ℝ) + 1) ^ 2 -
        (z - μ) ^ 2 * ((n : ℝ) ^ 2 - ((n : ℝ) + 1) * c ^ 2) := sub_nonneg.mpr (le_trans
      (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith)) (by positivity))
    have hsub := sub_nonneg.mp (nonneg_of_mul_nonneg_left (hident.symm ▸ hQ) hn1_sq)
    rw [← Real.sq_sqrt hS.le, ← mul_pow, ← mul_pow] at hsub
    exact le_of_sq_le_sq hsub
      (mul_nonneg ((samuelsonBound_nonneg n).trans hc_lt) (Real.sqrt_nonneg S))

/-- Deterministic inversion of the transductive z-score inequality: for $n > 0$,
$\hat{\sigma}_j > 0$, $z > 0$, and $c \in \mathbb{R}$,
$(z - \hat{\mu}_j(z)) / \hat{\sigma}_j(z) \le c$ iff $(z : \overline{\mathbb{R}}) \le
\omega_j(c)$. -/
theorem zscore_le_iff_le_linkFunReal {n d : ℕ} (hn : 0 < n) (eCal : Fin n → Fin d → ℝ)
    (j : Fin d) (hσ : 0 < calibStd eCal j) {z : ℝ} (hz : 0 < z) (c : ℝ) :
    (z - placeholderMean eCal j z) / placeholderStd eCal j z ≤ c ↔
      (z : EReal) ≤ linkFunReal n (calibMean eCal j) (calibStd eCal j) c := by
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hstd_eq := placeholderStd_eq_sqrt hn eCal j z
  have hstd_pos : 0 < placeholderStd eCal j z := by
    rw [hstd_eq]; exact Real.sqrt_pos.mpr (by positivity)
  have hnum_eq : z - placeholderMean eCal j z =
      (n : ℝ) / ((n : ℝ) + 1) * (z - calibMean eCal j) := by
    rw [placeholderMean_eq_calibMean hn]; field_simp [hn1_pos.ne']; ring
  rw [div_le_iff₀ hstd_pos, hnum_eq, hstd_eq]; exact zscore_quad_iff_le_linkFunReal hn hσ hz c

/-- Almost-sure inversion of the transductive oracle score inequality via `linkFunReal` under
`ScoreAssumption` for $n > 1$. -/
theorem oracleScore_last_le_iff_ae [NeZero d] {P : Measure Ω}
    {E : Fin (n + 1) → Ω → Fin d → ℝ} (hn : 1 < n) (h : ScoreAssumption P E) :
    ∀ᵐ ω ∂P, ∀ c : ℝ, oracleScore (fun i ↦ E i ω) (Fin.last n) ≤ c ↔
      ∀ j : Fin d, 0 ≤ E (Fin.last n) ω j ∧ (E (Fin.last n) ω j : EReal) ≤
        linkFunReal n (calibMean (fun i : Fin n ↦ E i.castSucc ω) j)
          (calibStd (fun i : Fin n ↦ E i.castSucc ω) j) c := by
  filter_upwards [h.all_pos_and_distinct_ae] with ω ⟨hpos, hdist⟩ c
  let eFull := fun i ↦ E i ω; let eCal := fun i : Fin n ↦ E i.castSucc ω
  rw [oracleScore_def, stdMaxScore_le_iff]; refine forall_congr' fun j ↦ ?_
  rw [← placeholderMean_eval_last eFull j, ← placeholderStd_eval_last eFull j]
  have hσ := calibStd_pos_of_distinct hn (eCal := eCal) (j := j)
    fun i₁ i₂ hne ↦ hdist j (Fin.castSucc_injective n |>.ne hne)
  rw [zscore_le_iff_le_linkFunReal (by omega) eCal j hσ (hpos (Fin.last n) j) c]
  exact ⟨fun hle ↦ ⟨(hpos (Fin.last n) j).le, hle⟩, fun hpair ↦ hpair.2⟩

/-- Dual link-function representation $\tilde{C}(x)$ of the transductive oracle prediction set. -/
noncomputable def oracleLinkPredSet [NeZero d] (EFn : X → (Fin d → ℝ) → (Fin d → ℝ))
    (eFull : Fin (n + 1) → Fin d → ℝ) (α : ℝ) (x : X) : Set (Fin d → ℝ) :=
  thresholdPredSet EFn (fun j ↦ linkFun n (calibMean (fun i : Fin n ↦ eFull i.castSucc) j)
    (calibStd (fun i : Fin n ↦ eFull i.castSucc) j) (oracleQuantile α eFull)) x

theorem oracleLinkPredSet_def [NeZero d] (EFn : X → (Fin d → ℝ) → (Fin d → ℝ))
    (eFull : Fin (n + 1) → Fin d → ℝ) (α : ℝ) (x : X) :
    oracleLinkPredSet EFn eFull α x = thresholdPredSet EFn
      (fun j ↦ linkFun n (calibMean (fun i : Fin n ↦ eFull i.castSucc) j)
        (calibStd (fun i : Fin n ↦ eFull i.castSucc) j) (oracleQuantile α eFull)) x := by rfl

@[simp, grind =] theorem mem_oracleLinkPredSet_iff [NeZero d]
    {EFn : X → (Fin d → ℝ) → (Fin d → ℝ)} {eFull : Fin (n + 1) → Fin d → ℝ}
    {α : ℝ} {x : X} {y : Fin d → ℝ} :
    y ∈ oracleLinkPredSet EFn eFull α x ↔ ∀ j, 0 ≤ EFn x y j ∧ (EFn x y j : EReal) ≤
      linkFun n (calibMean (fun i : Fin n ↦ eFull i.castSucc) j)
        (calibStd (fun i : Fin n ↦ eFull i.castSucc) j) (oracleQuantile α eFull) := by
  rw [oracleLinkPredSet_def, mem_thresholdPredSet_iff]

/-- Almost-sure equivalence of test-point coverage between `oraclePredSet` and `oracleLinkPredSet`
under `ScoreAssumption` for $n > 1$ and $\alpha \in (0, 1)$. -/
theorem mem_oraclePredSet_iff_mem_oracleLinkPredSet_ae [NeZero d] {P : Measure Ω}
    {EFn : X → (Fin d → ℝ) → (Fin d → ℝ)} {XObs : Fin (n + 1) → Ω → X}
    {YObs : Fin (n + 1) → Ω → Fin d → ℝ} {α : ℝ}
    (hn : 1 < n) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hassump : ScoreAssumption P (fun i ω ↦ EFn (XObs i ω) (YObs i ω))) :
    ∀ᵐ ω ∂P,
      YObs (Fin.last n) ω ∈
        oraclePredSet EFn (fun i ↦ EFn (XObs i ω) (YObs i ω)) α (XObs (Fin.last n) ω) ↔
      YObs (Fin.last n) ω ∈
        oracleLinkPredSet EFn (fun i ↦ EFn (XObs i ω) (YObs i ω)) α (XObs (Fin.last n) ω) := by
  filter_upwards [hassump.all_pos_and_distinct_ae, oracleScore_last_le_iff_ae hn hassump] with
    ω ⟨hpos, hdist⟩ hlink
  let eFull : Fin (n + 1) → Fin d → ℝ := fun i ↦ EFn (XObs i ω) (YObs i ω)
  have hσ_or : ∀ j, 0 < oracleStd eFull j :=
    fun j ↦ oracleStd_pos_of_distinct (by omega) (hdist j)
  have hq_ne_bot : oracleQuantile α eFull ≠ ⊥ := by
    rw [oracleQuantile_def, conformalQuantile_def, uniformCalibWeight_def]
    exact Statistics.weightedConformalQuantile_ne_bot
      (fun i ↦ by rw [Statistics.conformalNormWeight_const_one]; positivity)
      (uniformTestWeight n) _ (sub_pos.mpr hα.2)
  have hnonneg : ∀ j, 0 ≤ eFull (Fin.last n) j := fun j ↦ (hpos (Fin.last n) j).le
  rw [mem_oraclePredSet_iff, mem_oracleLinkPredSet_iff]
  have hlhs : (∀ j, 0 ≤ eFull (Fin.last n) j ∧ (eFull (Fin.last n) j : EReal) ≤
      affineThreshold (oracleMean eFull) (oracleStd eFull) (oracleQuantile α eFull) j) ↔
      (oracleScore eFull (Fin.last n) : EReal) ≤ oracleQuantile α eFull := by
    rw [oracleScore_def, stdMaxScore_le_quantile_iff_le_affineThreshold hσ_or hq_ne_bot]
    exact ⟨fun h j ↦ (h j).2, fun h j ↦ ⟨hnonneg j, h j⟩⟩
  change (∀ j, 0 ≤ eFull (Fin.last n) j ∧ (eFull (Fin.last n) j : EReal) ≤
      affineThreshold (oracleMean eFull) (oracleStd eFull) (oracleQuantile α eFull) j) ↔
    ∀ j, 0 ≤ eFull (Fin.last n) j ∧ (eFull (Fin.last n) j : EReal) ≤
      linkFun n (calibMean (fun i : Fin n ↦ eFull i.castSucc) j)
        (calibStd (fun i : Fin n ↦ eFull i.castSucc) j) (oracleQuantile α eFull)
  rw [hlhs]; generalize hq_eq : oracleQuantile α eFull = q; rw [hq_eq] at hq_ne_bot
  induction q using EReal.rec with
  | bot => exact (hq_ne_bot rfl).elim
  | coe c => simp only [EReal.coe_le_coe_iff, linkFun_coe]; exact hlink c
  | top => simp only [le_top, linkFun_top, and_true, true_iff]; exact hnonneg

/-- Conservative quantile upper-bound inclusion: replacing `oracleQuantile` by any upper bound
`qUpper` yields a superset of `oracleLinkPredSet`. -/
theorem oracleLinkPredSet_subset_of_quantile_le [NeZero d]
    {EFn : X → (Fin d → ℝ) → (Fin d → ℝ)} {eFull : Fin (n + 1) → Fin d → ℝ}
    {α : ℝ} {qUpper : EReal} (hn : 0 < n)
    (hμ : ∀ j, 0 ≤ calibMean (fun i : Fin n ↦ eFull i.castSucc) j)
    (hq : oracleQuantile α eFull ≤ qUpper) (x : X) :
    oracleLinkPredSet EFn eFull α x ⊆ thresholdPredSet EFn
      (fun j ↦ linkFun n (calibMean (fun i : Fin n ↦ eFull i.castSucc) j)
        (calibStd (fun i : Fin n ↦ eFull i.castSucc) j) qUpper) x := by
  rw [oracleLinkPredSet_def]
  exact thresholdPredSet_mono (fun j ↦ linkFun_mono hn (hμ j) (calibStd_nonneg _ j) hq) x

/-- Almost-sure strict Samuelson bound on the transductive oracle quantile when $n > 1$,
$\alpha \in (0, 1)$, and $1 / \alpha - 1 \le n$. -/
theorem oracleQuantile_lt_samuelsonBound_ae [NeZero d] {P : Measure Ω}
    {E : Fin (n + 1) → Ω → Fin d → ℝ} {α : ℝ}
    (hn : 1 < n) (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hn_fin : 1 / α - 1 ≤ (n : ℝ))
    (hassump : ScoreAssumption P E) :
    ∀ᵐ ω ∂P, oracleQuantile α (fun i ↦ E i ω) < (samuelsonBound n : EReal) := by
  have hall_lt : ∀ᵐ ω ∂P, ∀ i : Fin n, ∀ j : Fin d,
      |(E i.castSucc ω j - ProbabilityTheory.sampleMean (fun k ↦ E k ω j)) /
          ProbabilityTheory.unbiasedSampleStdDev (fun k ↦ E k ω j)| < samuelsonBound n :=
    Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr fun j ↦ by
      simpa [samuelsonBound_def] using
        abs_zscore_lt_ae hn (fun k ω ↦ E k ω j) (hassump.distinct_ae j) i.castSucc
  filter_upwards [hall_lt] with ω hω
  refine (oracleQuantile_def α (fun i ↦ E i ω) ▸ conformalQuantile_le_sup hα (by omega) hn_fin
    (fun i : Fin n ↦ oracleScore (fun k ↦ E k ω) i.castSucc)).trans_lt ?_
  rw [EReal.coe_lt_coe_iff, Finset.sup'_lt_iff]; intro i _
  rw [oracleScore_def, stdMaxScore_def, Finset.sup'_lt_iff]; intro j _
  rw [oracleMean_apply, oracleStd_apply]; exact (le_abs_self _).trans_lt (hω i j)

/-- Almost-sure finiteness of the link-transformed oracle upper bounds when $1 / \alpha - 1 \le
n$. -/
theorem linkFun_oracleQuantile_lt_top_ae [NeZero d] {P : Measure Ω}
    {E : Fin (n + 1) → Ω → Fin d → ℝ} {α : ℝ}
    (hn : 1 < n) (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hn_fin : 1 / α - 1 ≤ (n : ℝ))
    (hassump : ScoreAssumption P E) :
    ∀ᵐ ω ∂P, ∀ j : Fin d, linkFun n (calibMean (fun i : Fin n ↦ E i.castSucc ω) j)
      (calibStd (fun i : Fin n ↦ E i.castSucc ω) j) (oracleQuantile α (fun i ↦ E i ω)) < ⊤ := by
  filter_upwards [oracleQuantile_lt_samuelsonBound_ae hn hα hn_fin hassump] with ω hlt j
  exact (linkFun_lt_top_iff (by omega) _ _ _).mpr hlt

end LinkFunctions

/-! ### Global-Worst-Case Rescaling and Closed-Form Supremum -/

section GlobalWorstCase

variable {Ω X : Type*} [MeasurableSpace Ω] {n d : ℕ}

/-- Standardized placeholder ratio $(t_j - \hat{\mu}_j(z)) / \hat{\sigma}_j(z)$ for $z \ge 0$. -/
noncomputable def gwcRatio (eCal : Fin n → Fin d → ℝ) (j : Fin d) (t_j z : ℝ) : ℝ :=
  (t_j - placeholderMean eCal j z) / placeholderStd eCal j z

theorem gwcRatio_def (eCal : Fin n → Fin d → ℝ) (j : Fin d) (t_j z : ℝ) :
    gwcRatio eCal j t_j z = (t_j - placeholderMean eCal j z) / placeholderStd eCal j z := by rfl

private lemma gwcRatio_eq_explicit {n d : ℕ} (hn : 0 < n) (eCal : Fin n → Fin d → ℝ)
    (j : Fin d) (t_j z : ℝ) :
    gwcRatio eCal j t_j z = (t_j - calibMean eCal j - (z - calibMean eCal j) / ((n : ℝ) + 1)) /
      √((z - calibMean eCal j) ^ 2 / ((n : ℝ) + 1) + calibStd eCal j ^ 2) := by
  have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [gwcRatio_def, placeholderMean_eq_calibMean hn, placeholderStd_eq_sqrt hn]
  congr 1; field_simp [hn1_ne]; ring

private lemma gwcRatio_le_peak_bound {n d : ℕ} (hn : 0 < n) (eCal : Fin n → Fin d → ℝ)
    (j : Fin d) (hσ : 0 < calibStd eCal j) (t_j z : ℝ) :
    gwcRatio eCal j t_j z ≤
      √((t_j - calibMean eCal j) ^ 2 / calibStd eCal j ^ 2 + 1 / ((n : ℝ) + 1)) := by
  let μ := calibMean eCal j; let σ := calibStd eCal j; let δ := t_j - μ; let u := z - μ
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hσ_pos : 0 < σ := hσ
  rw [gwcRatio_eq_explicit hn, div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))]
  change δ - u / ((n : ℝ) + 1) ≤
    √(δ ^ 2 / σ ^ 2 + 1 / ((n : ℝ) + 1)) * √(u ^ 2 / ((n : ℝ) + 1) + σ ^ 2)
  by_cases hnum : δ - u / ((n : ℝ) + 1) ≤ 0; · exact hnum.trans (by positivity)
  push Not at hnum; rw [← Real.sqrt_mul (by positivity)]
  have hid : (δ ^ 2 / σ ^ 2 + 1 / ((n : ℝ) + 1)) * (u ^ 2 / ((n : ℝ) + 1) + σ ^ 2) -
      (δ - u / ((n : ℝ) + 1)) ^ 2 = (δ * u + σ ^ 2) ^ 2 / (σ ^ 2 * ((n : ℝ) + 1)) := by
    field_simp [hσ_pos.ne', hn1_pos.ne']; ring
  exact (Real.le_sqrt hnum.le (by positivity)).mpr
    (by linarith [show 0 ≤ (δ * u + σ ^ 2) ^ 2 / (σ ^ 2 * ((n : ℝ) + 1)) from by positivity])

/-- Boundedness above of `gwcRatio` over $z \in [0, \infty)$ when $n > 0$ and $\hat{\sigma}_j >
0$. -/
theorem bddAbove_image_gwcRatio {n d : ℕ} (hn : 0 < n) {eCal : Fin n → Fin d → ℝ} {j : Fin d}
    (hσ : 0 < calibStd eCal j) (t_j : ℝ) : BddAbove (gwcRatio eCal j t_j '' Set.Ici (0 : ℝ)) :=
  ⟨√((t_j - calibMean eCal j) ^ 2 / calibStd eCal j ^ 2 + 1 / ((n : ℝ) + 1)),
    by rintro _ ⟨z, _, rfl⟩; exact gwcRatio_le_peak_bound hn eCal j hσ t_j z⟩

/-- Supremum definition of the global-worst-case transformation $\hat{\Phi}^{\mathrm{gwc}}(t)$. -/
noncomputable def gwcPhiSup [NeZero d] (eCal : Fin n → Fin d → ℝ) (t : Fin d → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun j ↦ sSup (gwcRatio eCal j (t j) '' Set.Ici (0 : ℝ))

theorem gwcPhiSup_def [NeZero d] (eCal : Fin n → Fin d → ℝ) (t : Fin d → ℝ) :
    gwcPhiSup eCal t = Finset.univ.sup' Finset.univ_nonempty fun j ↦
      sSup (gwcRatio eCal j (t j) '' Set.Ici (0 : ℝ)) := by rfl

/-- Stationary candidate $z^*_j = \hat{\mu}_j - \hat{\sigma}_j^2 / (t_j - \hat{\mu}_j)$ when
$\hat{\sigma}_j^2 / (t_j - \hat{\mu}_j) \le \hat{\mu}_j$, and $0$ otherwise. -/
noncomputable def gwcCritPoint (eCal : Fin n → Fin d → ℝ) (j : Fin d) (t_j : ℝ) : ℝ :=
  let μ := calibMean eCal j; let σ := calibStd eCal j
  if σ ^ 2 / (t_j - μ) ≤ μ then μ - σ ^ 2 / (t_j - μ) else 0

theorem gwcCritPoint_def (eCal : Fin n → Fin d → ℝ) (j : Fin d) (t_j : ℝ) :
    gwcCritPoint eCal j t_j =
      if calibStd eCal j ^ 2 / (t_j - calibMean eCal j) ≤ calibMean eCal j then
        calibMean eCal j - calibStd eCal j ^ 2 / (t_j - calibMean eCal j) else 0 := by rfl

theorem gwcCritPoint_nonneg {eCal : Fin n → Fin d → ℝ} {j : Fin d} (t_j : ℝ) :
    0 ≤ gwcCritPoint eCal j t_j := by
  rw [gwcCritPoint_def]; split_ifs with h <;> linarith

/-- Closed-form global-worst-case transformation evaluating `gwcRatio` at $0$, `gwcCritPoint`, and
the asymptotic limit $-1 / \sqrt{n + 1}$. -/
noncomputable def gwcPhiClosed [NeZero d] (eCal : Fin n → Fin d → ℝ) (t : Fin d → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun j ↦
    max (max (gwcRatio eCal j (t j) 0) (gwcRatio eCal j (t j) (gwcCritPoint eCal j (t j))))
      (-1 / √((n : ℝ) + 1))

theorem gwcPhiClosed_def [NeZero d] (eCal : Fin n → Fin d → ℝ) (t : Fin d → ℝ) :
    gwcPhiClosed eCal t = Finset.univ.sup' Finset.univ_nonempty fun j ↦
      max (max (gwcRatio eCal j (t j) 0) (gwcRatio eCal j (t j) (gwcCritPoint eCal j (t j))))
        (-1 / √((n : ℝ) + 1)) := by rfl

private lemma tendsto_gwcRatio_atTop {n d : ℕ} (hn : 0 < n) (eCal : Fin n → Fin d → ℝ)
    (j : Fin d) (t_j : ℝ) : Tendsto (gwcRatio eCal j t_j) atTop (𝓝 (-1 / √((n : ℝ) + 1))) := by
  let μ := calibMean eCal j; let σ := calibStd eCal j; let δ := t_j - μ
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  refine Tendsto.congr' (f₁ := fun z : ℝ ↦ (δ / z - (1 - μ / z) / ((n : ℝ) + 1)) /
      √((1 - μ / z) ^ 2 / ((n : ℝ) + 1) + σ ^ 2 / z ^ 2)) ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
    rw [gwcRatio_eq_explicit hn]
    have hnum : δ - (z - μ) / ((n : ℝ) + 1) = z * (δ / z - (1 - μ / z) / ((n : ℝ) + 1)) := by
      field_simp [hz.ne', hn1_pos.ne']
    have hrad : (z - μ) ^ 2 / ((n : ℝ) + 1) + σ ^ 2 =
        z ^ 2 * ((1 - μ / z) ^ 2 / ((n : ℝ) + 1) + σ ^ 2 / z ^ 2) := by
      field_simp [hz.ne', hn1_pos.ne']
    change _ / √_ = (δ - (z - μ) / ((n : ℝ) + 1)) / √((z - μ) ^ 2 / ((n : ℝ) + 1) + σ ^ 2)
    rw [hnum, hrad, Real.sqrt_mul (sq_nonneg z), Real.sqrt_sq hz.le, mul_div_mul_left _ _ hz.ne']
  · have h_div (c : ℝ) : Tendsto (fun z : ℝ ↦ c / z) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := c)).mul tendsto_inv_atTop_zero
    have h_sub : Tendsto (fun z : ℝ ↦ 1 - μ / z) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (h_div μ)
    have h_num : Tendsto (fun z : ℝ ↦ δ / z - (1 - μ / z) / ((n : ℝ) + 1)) atTop
        (𝓝 (-1 / ((n : ℝ) + 1))) := by
      simpa [neg_div] using (h_div δ).sub (h_sub.div_const ((n : ℝ) + 1))
    have h_rad : Tendsto (fun z : ℝ ↦ (1 - μ / z) ^ 2 / ((n : ℝ) + 1) + σ ^ 2 / z ^ 2) atTop
        (𝓝 (1 / ((n : ℝ) + 1))) := by
      simpa [div_pow] using ((h_sub.pow 2).div_const ((n : ℝ) + 1)).add ((h_div σ).pow 2)
    have h_lim := h_num.div ((Real.continuous_sqrt.tendsto _).comp h_rad)
      (Real.sqrt_pos.mpr (by positivity)).ne'
    have hval : (-1 / ((n : ℝ) + 1)) / √(1 / ((n : ℝ) + 1)) = -1 / √((n : ℝ) + 1) := by
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
      have hsq := Real.mul_self_sqrt hn1_pos.le
      field_simp [hn1_pos.ne', (Real.sqrt_pos.mpr hn1_pos).ne']; linarith
    rwa [hval] at h_lim

private lemma hasDerivAt_gwcRatio {n d : ℕ} (hn : 0 < n) (eCal : Fin n → Fin d → ℝ)
    (j : Fin d) (hσ : 0 < calibStd eCal j) (t_j z : ℝ) :
    let μ := calibMean eCal j; let σ := calibStd eCal j
    let S := (z - μ) ^ 2 / ((n : ℝ) + 1) + σ ^ 2
    HasDerivAt (gwcRatio eCal j t_j)
      (-((σ ^ 2 + (t_j - μ) * (z - μ)) / (((n : ℝ) + 1) * √S * S))) z := by
  intro μ σ S
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hS_pos : 0 < S := by positivity
  have hsqrt_pos : 0 < √S := Real.sqrt_pos.mpr hS_pos
  rw [show gwcRatio eCal j t_j = fun x ↦
      (t_j - μ - (x - μ) / ((n : ℝ) + 1)) / √((x - μ) ^ 2 / ((n : ℝ) + 1) + σ ^ 2) by
    ext x; exact gwcRatio_eq_explicit hn eCal j t_j x]
  have h_u : HasDerivAt (fun x : ℝ ↦ x - μ) 1 z := (hasDerivAt_id z).sub_const μ
  refine (((hasDerivAt_const z (t_j - μ)).sub (h_u.div_const ((n : ℝ) + 1))).div
    ((Real.hasDerivAt_sqrt hS_pos.ne').comp z
      (((h_u.pow 2).div_const ((n : ℝ) + 1)).add_const (σ ^ 2))) hsqrt_pos.ne').congr_deriv ?_
  change ((0 - 1 / ((n : ℝ) + 1)) * √S - (t_j - μ - (z - μ) / ((n : ℝ) + 1)) *
      (1 / (2 * √S) * (((2 : ℕ) * (z - μ) ^ (2 - 1) * 1) / ((n : ℝ) + 1)))) / √S ^ 2 =
    -((σ ^ 2 + (t_j - μ) * (z - μ)) / (((n : ℝ) + 1) * √S * S))
  have hsq : √S ^ 2 = S := Real.sq_sqrt hS_pos.le
  have hS_def : S = (z - μ) ^ 2 / ((n : ℝ) + 1) + σ ^ 2 := by rfl
  rw [hsq]; field_simp [hn1_pos.ne', hsqrt_pos.ne', hS_pos.ne']; push_cast
  rw [hsq, hS_def]; field_simp [hn1_pos.ne']; ring

private lemma gwcRatio_neg_delta_tail {n d : ℕ} (hn : 0 < n) (eCal : Fin n → Fin d → ℝ)
    (j : Fin d) (hσ : 0 < calibStd eCal j) {t_j z : ℝ} (hδ : t_j - calibMean eCal j < 0)
    (hz : calibMean eCal j - calibStd eCal j ^ 2 / (t_j - calibMean eCal j) < z) :
    gwcRatio eCal j t_j z ≤ -1 / √((n : ℝ) + 1) := by
  let μ := calibMean eCal j; let σ := calibStd eCal j; let δ := t_j - μ; let u := z - μ
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hu_gt : -(σ ^ 2 / δ) < u := by dsimp [u, δ, μ]; linarith
  have hu_pos : 0 < u := lt_trans (neg_pos.mpr (div_neg_of_pos_of_neg (by positivity) hδ)) hu_gt
  rw [gwcRatio_eq_explicit hn]
  change (δ - u / ((n : ℝ) + 1)) / √(u ^ 2 / ((n : ℝ) + 1) + σ ^ 2) ≤ -1 / √((n : ℝ) + 1)
  rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr hn1_pos)]
  have hdu : -δ * u > σ ^ 2 := by
    have := mul_lt_mul_of_pos_left hu_gt (neg_pos.mpr hδ)
    have hδ_ne : δ ≠ 0 := hδ.ne
    have hc : -δ * -(σ ^ 2 / δ) = σ ^ 2 := by field_simp [hδ_ne]
    change -δ * -(σ ^ 2 / δ) < -δ * u at this; linarith
  have hexp : ((n : ℝ) + 1) * (u / ((n : ℝ) + 1) - δ) ^ 2 - (u ^ 2 / ((n : ℝ) + 1) + σ ^ 2) =
      2 * (-δ * u) + ((n : ℝ) + 1) * δ ^ 2 - σ ^ 2 := by field_simp [hn1_pos.ne']; ring
  have h1 : √(u ^ 2 / ((n : ℝ) + 1) + σ ^ 2) ≤ √((n : ℝ) + 1) * (u / ((n : ℝ) + 1) - δ) := by
    have hrhs : 0 ≤ √((n : ℝ) + 1) * (u / ((n : ℝ) + 1) - δ) :=
      mul_nonneg (Real.sqrt_nonneg _) (by linarith [show 0 < u / ((n : ℝ) + 1) by positivity])
    rw [← Real.sqrt_sq hrhs, mul_pow, Real.sq_sqrt hn1_pos.le]
    exact Real.sqrt_le_sqrt (by nlinarith [show 0 ≤ ((n : ℝ) + 1) * δ ^ 2 by positivity])
  linarith

private lemma gwcRatio_crit_peak {n d : ℕ} (hn : 0 < n) (eCal : Fin n → Fin d → ℝ)
    (j : Fin d) (hσ : 0 < calibStd eCal j) {t_j : ℝ} (hδ : 0 < t_j - calibMean eCal j)
    (hcrit : calibStd eCal j ^ 2 / (t_j - calibMean eCal j) ≤ calibMean eCal j) :
    gwcRatio eCal j t_j (gwcCritPoint eCal j t_j) =
      √((t_j - calibMean eCal j) ^ 2 / calibStd eCal j ^ 2 + 1 / ((n : ℝ) + 1)) := by
  let μ := calibMean eCal j; let σ := calibStd eCal j; let δ := t_j - μ
  have hσ_pos : 0 < σ := hσ; have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hcrit_eq : gwcCritPoint eCal j t_j = μ - σ ^ 2 / δ := by
    rw [gwcCritPoint_def, ite_eq_left_iff.mpr fun h ↦ (h hcrit).elim]
  rw [hcrit_eq, gwcRatio_eq_explicit hn]
  change (δ - (μ - σ ^ 2 / δ - μ) / ((n : ℝ) + 1)) /
      √((μ - σ ^ 2 / δ - μ) ^ 2 / ((n : ℝ) + 1) + σ ^ 2) =
    √(δ ^ 2 / σ ^ 2 + 1 / ((n : ℝ) + 1))
  rw [show μ - σ ^ 2 / δ - μ = -(σ ^ 2 / δ) by ring]
  have hK_pos : 0 < δ ^ 2 / σ ^ 2 + 1 / ((n : ℝ) + 1) := by positivity
  have hfac_pos : 0 < σ ^ 2 / δ := by positivity
  have hδ_ne : δ ≠ 0 := hδ.ne'
  have hnum_eq : δ - -(σ ^ 2 / δ) / ((n : ℝ) + 1) =
      (σ ^ 2 / δ) * (δ ^ 2 / σ ^ 2 + 1 / ((n : ℝ) + 1)) := by
    field_simp [hδ_ne, hσ_pos.ne', hn1_pos.ne']; ring
  have hrad_eq : (-(σ ^ 2 / δ)) ^ 2 / ((n : ℝ) + 1) + σ ^ 2 =
      (σ ^ 2 / δ) ^ 2 * (δ ^ 2 / σ ^ 2 + 1 / ((n : ℝ) + 1)) := by
    field_simp [hδ_ne, hσ_pos.ne', hn1_pos.ne']; ring
  rw [hnum_eq, hrad_eq, Real.sqrt_mul (by positivity), Real.sqrt_sq hfac_pos.le,
    mul_div_mul_left _ _ hfac_pos.ne']
  exact (div_eq_iff (Real.sqrt_pos.mpr hK_pos).ne').mpr (Real.mul_self_sqrt hK_pos.le).symm

private lemma sSup_gwcRatio_eq_max {n d : ℕ} (hn : 0 < n) (eCal : Fin n → Fin d → ℝ)
    (j : Fin d) (hμ : 0 ≤ calibMean eCal j) (hσ : 0 < calibStd eCal j) (t_j : ℝ) :
    sSup (gwcRatio eCal j t_j '' Set.Ici (0 : ℝ)) =
      max (max (gwcRatio eCal j t_j 0) (gwcRatio eCal j t_j (gwcCritPoint eCal j t_j)))
        (-1 / √((n : ℝ) + 1)) := by
  have hbdd := bddAbove_image_gwcRatio hn hσ t_j
  have h0_mem : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr le_rfl
  refine le_antisymm (csSup_le ⟨gwcRatio eCal j t_j 0, 0, h0_mem, rfl⟩ ?_)
    (max_le (max_le (le_csSup hbdd ⟨0, h0_mem, rfl⟩)
      (le_csSup hbdd ⟨gwcCritPoint eCal j t_j, gwcCritPoint_nonneg t_j, rfl⟩))
      (le_of_tendsto (tendsto_gwcRatio_atTop hn eCal j t_j) (by
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with z hz
        exact le_csSup hbdd ⟨z, hz, rfl⟩)))
  rintro _ ⟨z, hz, rfl⟩
  let μ := calibMean eCal j; let σ := calibStd eCal j; let δ := t_j - μ
  by_cases hpeak : 0 < δ ∧ σ ^ 2 / δ ≤ μ
  · exact (gwcRatio_crit_peak hn eCal j hσ hpeak.1 hpeak.2 ▸
      gwcRatio_le_peak_bound hn eCal j hσ t_j z).trans
        ((le_max_right _ _).trans (le_max_left _ _))
  have hderiv_all : ∀ x, DifferentiableAt ℝ (gwcRatio eCal j t_j) x :=
    fun x ↦ (hasDerivAt_gwcRatio hn eCal j hσ t_j x).differentiableAt
  by_cases hδ_nonneg : 0 ≤ δ
  · have hanti : AntitoneOn (gwcRatio eCal j t_j) (Set.Ici 0) :=
      antitoneOn_of_deriv_nonpos (convex_Ici 0)
        (fun x _ ↦ (hderiv_all x).continuousAt.continuousWithinAt)
        (fun x _ ↦ (hderiv_all x).differentiableWithinAt) fun x hx ↦ by
          rw [interior_Ici] at hx; rw [(hasDerivAt_gwcRatio hn eCal j hσ t_j x).deriv]
          refine neg_nonpos.mpr (div_nonneg ?_ (by positivity)); change 0 ≤ σ ^ 2 + δ * (x - μ)
          rcases eq_or_lt_of_le hδ_nonneg with h0 | hpos
          · rw [← h0, zero_mul, add_zero]; positivity
          · have hx0 : 0 < x := hx
            nlinarith [(lt_div_iff₀ hpos).mp (not_le.mp fun hle ↦ hpeak ⟨hpos, hle⟩)]
    exact (hanti h0_mem hz hz).trans ((le_max_left _ _).trans (le_max_left _ _))
  push Not at hδ_nonneg; let zc := μ - σ ^ 2 / δ
  have hzc_pos : 0 ≤ zc := by
    dsimp [zc]; linarith [div_neg_of_pos_of_neg (by positivity : 0 < σ ^ 2) hδ_nonneg]
  by_cases hz_le_zc : z ≤ zc
  · have hanti : AntitoneOn (gwcRatio eCal j t_j) (Set.Icc 0 zc) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 zc)
        (fun x _ ↦ (hderiv_all x).continuousAt.continuousWithinAt)
        (fun x _ ↦ (hderiv_all x).differentiableWithinAt) fun x hx ↦ by
          rw [interior_Icc] at hx; rw [(hasDerivAt_gwcRatio hn eCal j hσ t_j x).deriv]
          have hmul_gt := mul_lt_mul_of_neg_left
            (by have := hx.2; dsimp [zc] at this; linarith : x - μ < -(σ ^ 2 / δ)) hδ_nonneg
          have hcancel : δ * (-(σ ^ 2 / δ)) = -σ ^ 2 := by field_simp [hδ_nonneg.ne]
          exact neg_nonpos.mpr (div_nonneg (by linarith) (by positivity))
    exact (hanti ⟨le_rfl, hzc_pos⟩ ⟨hz, hz_le_zc⟩ hz).trans
      ((le_max_left _ _).trans (le_max_left _ _))
  exact (gwcRatio_neg_delta_tail hn eCal j hσ hδ_nonneg (not_le.mp hz_le_zc)).trans
    (le_max_right _ _)

/-- Closed-form representation of the global-worst-case transformation $\hat{\Phi}^{\mathrm{gwc}}$
for $n > 0$, $\hat{\mu}_j \ge 0$, and $\hat{\sigma}_j > 0$. -/
theorem gwcPhiSup_eq_gwcPhiClosed [NeZero d] {n : ℕ} (hn : 0 < n)
    (eCal : Fin n → Fin d → ℝ) (hμ : ∀ j, 0 ≤ calibMean eCal j)
    (hσ : ∀ j, 0 < calibStd eCal j) (t : Fin d → ℝ) : gwcPhiSup eCal t = gwcPhiClosed eCal t := by
  rw [gwcPhiSup_def, gwcPhiClosed_def]; congr 1; ext j
  exact sSup_gwcRatio_eq_max hn eCal j (hμ j) (hσ j) (t j)

/-- Global-worst-case calibration non-conformity score $S^i_{\mathrm{gwc}} =
\hat{\Phi}^{\mathrm{gwc}}(E^i)$. -/
noncomputable def gwcScore [NeZero d] (eCal : Fin n → Fin d → ℝ) (i : Fin n) : ℝ :=
  gwcPhiClosed eCal (eCal i)

theorem gwcScore_def [NeZero d] (eCal : Fin n → Fin d → ℝ) (i : Fin n) :
    gwcScore eCal i = gwcPhiClosed eCal (eCal i) := by rfl

/-- Global-worst-case empirical $(1 - \alpha)$ quantile $\hat{Q}^{\mathrm{gwc}}_{1-\alpha}$. -/
noncomputable def gwcQuantile [NeZero d] (α : ℝ) (eCal : Fin n → Fin d → ℝ) : EReal :=
  conformalQuantile α (gwcScore eCal)

theorem gwcQuantile_def [NeZero d] (α : ℝ) (eCal : Fin n → Fin d → ℝ) :
    gwcQuantile α eCal = conformalQuantile α (gwcScore eCal) := by rfl

/-- Coordinatewise global-worst-case residual upper thresholds
$\omega_j(\hat{Q}^{\mathrm{gwc}}_{1-\alpha})$. -/
noncomputable def gwcThresholds [NeZero d] (eCal : Fin n → Fin d → ℝ) (α : ℝ) : Fin d → EReal :=
  fun j ↦ linkFun n (calibMean eCal j) (calibStd eCal j) (gwcQuantile α eCal)

theorem gwcThresholds_def [NeZero d] (eCal : Fin n → Fin d → ℝ) (α : ℝ) :
    gwcThresholds eCal α =
      fun j ↦ linkFun n (calibMean eCal j) (calibStd eCal j) (gwcQuantile α eCal) := by rfl

@[simp, grind =] theorem gwcThresholds_apply [NeZero d] (eCal : Fin n → Fin d → ℝ)
    (α : ℝ) (j : Fin d) : gwcThresholds eCal α j =
      linkFun n (calibMean eCal j) (calibStd eCal j) (gwcQuantile α eCal) := by rfl

/-- Global-worst-case conformal prediction set $\hat{C}^{\mathrm{gwc}}(x)$. -/
noncomputable def gwcPredSet [NeZero d] (EFn : X → (Fin d → ℝ) → (Fin d → ℝ))
    (eCal : Fin n → Fin d → ℝ) (α : ℝ) (x : X) : Set (Fin d → ℝ) :=
  thresholdPredSet EFn (gwcThresholds eCal α) x

theorem gwcPredSet_def [NeZero d] (EFn : X → (Fin d → ℝ) → (Fin d → ℝ))
    (eCal : Fin n → Fin d → ℝ) (α : ℝ) (x : X) :
    gwcPredSet EFn eCal α x = thresholdPredSet EFn (gwcThresholds eCal α) x := by rfl

@[simp, grind =] theorem mem_gwcPredSet_iff [NeZero d] {EFn : X → (Fin d → ℝ) → (Fin d → ℝ)}
    {eCal : Fin n → Fin d → ℝ} {α : ℝ} {x : X} {y : Fin d → ℝ} :
    y ∈ gwcPredSet EFn eCal α x ↔
      ∀ j, 0 ≤ EFn x y j ∧ (EFn x y j : EReal) ≤ gwcThresholds eCal α j := by
  rw [gwcPredSet_def, mem_thresholdPredSet_iff]

/-- Equivalence of `gwcPredSet` with the supremum-score formulation whenever $n > 0$,
$\hat{\mu}_j \ge 0$, and $\hat{\sigma}_j > 0$. -/
theorem gwcPredSet_eq_sup [NeZero d] {n : ℕ} (hn : 0 < n)
    (EFn : X → (Fin d → ℝ) → (Fin d → ℝ)) (eCal : Fin n → Fin d → ℝ)
    (hμ : ∀ j, 0 ≤ calibMean eCal j) (hσ : ∀ j, 0 < calibStd eCal j) (α : ℝ) (x : X) :
    gwcPredSet EFn eCal α x = thresholdPredSet EFn (fun j ↦ linkFun n (calibMean eCal j)
      (calibStd eCal j) (conformalQuantile α (fun i ↦ gwcPhiSup eCal (eCal i)))) x := by
  have hscore : (fun i ↦ gwcPhiSup eCal (eCal i)) = gwcScore eCal := by
    ext i; rw [gwcScore_def, gwcPhiSup_eq_gwcPhiClosed hn eCal hμ hσ (eCal i)]
  rw [gwcPredSet_def, gwcThresholds_def, gwcQuantile_def, hscore]

/-- Pointwise dominance of `gwcPhiSup` over the transductive oracle standardized score whenever
$E^{n+1}_j \ge 0$ and $\hat{\sigma}_j > 0$. -/
theorem oracleScore_le_gwcPhiSup [NeZero d] {n : ℕ} (hn : 0 < n)
    {eFull : Fin (n + 1) → Fin d → ℝ}
    (hσ : ∀ j, 0 < calibStd (fun i : Fin n ↦ eFull i.castSucc) j)
    (htest_nonneg : ∀ j, 0 ≤ eFull (Fin.last n) j) (i : Fin (n + 1)) :
    oracleScore eFull i ≤ gwcPhiSup (fun k : Fin n ↦ eFull k.castSucc) (eFull i) := by
  let eCal : Fin n → Fin d → ℝ := fun k ↦ eFull k.castSucc
  rw [oracleScore_def, stdMaxScore_def, gwcPhiSup_def, Finset.sup'_le_iff]; intro j hj
  refine le_trans ?_ (Finset.le_sup'
    (fun l ↦ sSup (gwcRatio eCal l (eFull i l) '' Set.Ici (0 : ℝ))) hj)
  rw [← placeholderMean_eval_last eFull j, ← placeholderStd_eval_last eFull j, ← gwcRatio_def]
  exact le_csSup (bddAbove_image_gwcRatio hn (hσ j) (eFull i j))
    ⟨eFull (Fin.last n) j, htest_nonneg j, rfl⟩

/-- Almost-sure dominance $\hat{Q}^{\mathrm{oracle}}_{1-\alpha} \le
\hat{Q}^{\mathrm{gwc}}_{1-\alpha}$ under `ScoreAssumption` for $n > 1$. -/
theorem oracleQuantile_le_gwcQuantile_ae [NeZero d] {P : Measure Ω}
    {E : Fin (n + 1) → Ω → Fin d → ℝ} (hn : 1 < n) (α : ℝ)
    (hassump : ScoreAssumption P E) :
    ∀ᵐ ω ∂P, oracleQuantile α (fun i ↦ E i ω) ≤
      gwcQuantile α (fun i : Fin n ↦ E i.castSucc ω) := by
  filter_upwards [hassump.all_pos_and_distinct_ae] with ω ⟨hpos, hdist⟩
  let eCal : Fin n → Fin d → ℝ := fun i ↦ E i.castSucc ω
  have hμ : ∀ j, 0 ≤ calibMean eCal j :=
    fun j ↦ calibMean_nonneg (fun i l ↦ (hpos i.castSucc l).le) j
  have hσ : ∀ j, 0 < calibStd eCal j := fun j ↦ calibStd_pos_of_distinct hn
    fun i₁ i₂ hne ↦ hdist j (Fin.castSucc_injective n |>.ne hne)
  rw [oracleQuantile_def, gwcQuantile_def]; refine conformalQuantile_mono fun i ↦ ?_
  rw [gwcScore_def, ← gwcPhiSup_eq_gwcPhiClosed (by omega) eCal hμ hσ (eCal i)]
  exact oracleScore_le_gwcPhiSup (by omega) hσ (fun j ↦ (hpos (Fin.last n) j).le) i.castSucc

/-- Almost-sure inclusion $\tilde{C}(X^{n+1}) \subseteq \hat{C}^{\mathrm{gwc}}(X^{n+1})$ under
`ScoreAssumption` for $n > 1$. -/
theorem oracleLinkPredSet_subset_gwcPredSet_ae [NeZero d] {P : Measure Ω}
    {EFn : X → (Fin d → ℝ) → (Fin d → ℝ)} {XObs : Fin (n + 1) → Ω → X}
    {YObs : Fin (n + 1) → Ω → Fin d → ℝ} (hn : 1 < n) (α : ℝ)
    (hassump : ScoreAssumption P (fun i ω ↦ EFn (XObs i ω) (YObs i ω))) :
    ∀ᵐ ω ∂P,
      oracleLinkPredSet EFn (fun i ↦ EFn (XObs i ω) (YObs i ω)) α (XObs (Fin.last n) ω) ⊆
        gwcPredSet EFn (fun i : Fin n ↦ EFn (XObs i.castSucc ω) (YObs i.castSucc ω)) α
          (XObs (Fin.last n) ω) := by
  filter_upwards [hassump.all_pos_and_distinct_ae, oracleQuantile_le_gwcQuantile_ae hn α hassump]
    with ω ⟨hpos, _⟩ hq
  rw [gwcPredSet_def, gwcThresholds_def]
  exact oracleLinkPredSet_subset_of_quantile_le (by omega)
    (fun j ↦ calibMean_nonneg (fun i l ↦ (hpos i.castSucc l).le) j) hq (XObs (Fin.last n) ω)

end GlobalWorstCase

end Papers.arxiv_2512_15383
