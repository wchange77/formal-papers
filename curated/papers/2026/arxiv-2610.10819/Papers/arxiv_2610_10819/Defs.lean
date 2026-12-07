module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mantas Mikaitis, William Woolfenden,
   "Analysis and Detection of Stagnation in Floating-Point Summation", arXiv:2610.10819v1,
   https://arxiv.org/abs/2610.10819v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FloatingPoint.Binade
public import PaperLib.NumericalAnalysis.FloatingPoint.IEEEFormat
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finset.Card

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Floating-Point Format Rounding, ULP, and Stagnation Definitions

This module defines the IEEE-754 finite-format rounding, exponent, ULP spacing, preserved
significand bits, recursive summation, and stagnation notions from
Mikaitis and Woolfenden (`arXiv:2610.10819`):

1. **Finite-format exponent, ULP, and ties-to-even rounding** (`formatExponent`, `formatUlp`,
   `formatRound`): extending `FloatingPoint.binadeExponent`, `FloatingPoint.binadeUlp`, and
   `FloatingPoint.rnBinade` to the subnormal range below `FloatingPoint.smallestNormal fmt`.
2. **Preserved significand bits** (`binadePreservedBits`, `formatPreservedBits`): `max(0, p - d)`
   where `d = |e_a - e_b|` on nonzero operands.
3. **Recursive summation and stagnation definitions** (`recursiveSumAux`, `recursiveSumSeq`,
   `recursiveSum`, `IsTotalAbsorptionStep`, `IsNearTotalAbsorptionStep`,
   `IsPartialAbsorptionStep`, `HasTotalStagnation`, `HasNearTotalStagnation`,
   `HasPartialStagnation`, `avgStagnationLevel`, `longestSameSignStagnation`).
4. **Absorption characterization and sanity witnesses**: same-sign total absorption below half ULP,
   opposite-sign power-of-two counterexample, and non-vacuity / non-tautology witnesses.

## Main declarations

- `Papers.«arxiv-2610.10819».formatExponent`, `Papers.«arxiv-2610.10819».formatUlp`,
  `Papers.«arxiv-2610.10819».formatRound`.
- `Papers.«arxiv-2610.10819».binadePreservedBits`,
  `Papers.«arxiv-2610.10819».formatPreservedBits`.
- `Papers.«arxiv-2610.10819».recursiveSumAux`, `Papers.«arxiv-2610.10819».recursiveSumSeq`,
  `Papers.«arxiv-2610.10819».recursiveSum`.
- `Papers.«arxiv-2610.10819».IsTotalAbsorptionStep`,
  `Papers.«arxiv-2610.10819».IsNearTotalAbsorptionStep`,
  `Papers.«arxiv-2610.10819».IsPartialAbsorptionStep`,
  `Papers.«arxiv-2610.10819».totalStagnationCount`,
  `Papers.«arxiv-2610.10819».HasTotalStagnation`,
  `Papers.«arxiv-2610.10819».HasNearTotalStagnation`,
  `Papers.«arxiv-2610.10819».HasPartialStagnation`,
  `Papers.«arxiv-2610.10819».avgStagnationLevel`,
  `Papers.«arxiv-2610.10819».sameSignAbsorbSign`,
  `Papers.«arxiv-2610.10819».longestRunAux`,
  `Papers.«arxiv-2610.10819».longestSameSignStagnation`,
  `Papers.«arxiv-2610.10819».longestSameSignStagnation_def`.
- `Papers.«arxiv-2610.10819».totalAbsorption_of_lt_half_ulp`,
  `Papers.«arxiv-2610.10819».totalAbsorption_formatPreservedBits_of_lt_half_ulp`,
  `Papers.«arxiv-2610.10819».exists_formatPreservedBits_pos_of_lt_half_ulp`,
  `Papers.«arxiv-2610.10819».exists_not_totalAbsorption_neg_power_of_two`.

## Source correspondence

- `main.tex` (`arXiv:2610.10819`):
  - Introduction (`main.tex:121-139`, `173-180`): `formatExponent`, `formatUlp`
    (`\label{def:ulp}`), `formatRound`, `binadePreservedBits`, `formatPreservedBits`,
    `recursiveSumSeq`, `avgStagnationLevel`.
  - Partial, total, and near-total stagnation (`main.tex:141-152`, `\label{def:tot-stagn}`,
    `277-278`): `IsPartialAbsorptionStep`, `IsTotalAbsorptionStep`, `IsNearTotalAbsorptionStep`,
    `totalStagnationCount`, `HasTotalStagnation`, `HasNearTotalStagnation`,
    `HasPartialStagnation`.
  - Total absorption below half ULP (`main.tex:177`): `totalAbsorption_of_lt_half_ulp`,
    `totalAbsorption_formatPreservedBits_of_lt_half_ulp`,
    `exists_formatPreservedBits_pos_of_lt_half_ulp`,
    `exists_not_totalAbsorption_neg_power_of_two`.
  - Consecutive same-sign stagnation (`main.tex:1479-1481`): `longestSameSignStagnation`.
-/

public section

namespace Papers.arxiv_2610_10819

open FloatingPoint

/-! ### Finite-format exponent, ULP, and round-to-nearest ties-to-even -/

section FormatArithmetic

/-- Effective IEEE-754 exponent `e` of `x` in format `fmt`: `binadeExponent x` in the normal
range `smallestNormal fmt ≤ |x|`, and `fmt.minNormalExponent` in the subnormal range. -/
noncomputable def formatExponent (fmt : BinaryFormat) (x : ℝ) : ℤ :=
  if |x| < smallestNormal fmt then fmt.minNormalExponent else binadeExponent x

/-- Definitional expansion of `formatExponent`. -/
theorem formatExponent_def (fmt : BinaryFormat) (x : ℝ) :
    formatExponent fmt x =
      if |x| < smallestNormal fmt then fmt.minNormalExponent else binadeExponent x := by rfl

@[simp, grind =] theorem formatExponent_zero (fmt : BinaryFormat) :
    formatExponent fmt 0 = fmt.minNormalExponent := by
  simp [formatExponent_def, smallestNormal_pos fmt]

@[simp, grind =] theorem formatExponent_neg (fmt : BinaryFormat) (x : ℝ) :
    formatExponent fmt (-x) = formatExponent fmt x := by
  simp [formatExponent_def]

@[simp, grind =] theorem formatExponent_abs (fmt : BinaryFormat) (x : ℝ) :
    formatExponent fmt |x| = formatExponent fmt x := by
  simp [formatExponent_def]

/-- In the normal range `smallestNormal fmt ≤ |x|`, `formatExponent fmt x = binadeExponent x`. -/
theorem formatExponent_of_smallestNormal_le {fmt : BinaryFormat} {x : ℝ}
    (hx : smallestNormal fmt ≤ |x|) :
    formatExponent fmt x = binadeExponent x := by
  simp [formatExponent_def, not_lt.mpr hx]

/-- In the subnormal range `|x| < smallestNormal fmt`, `formatExponent fmt x` is
`minNormalExponent`. -/
theorem formatExponent_of_lt_smallestNormal {fmt : BinaryFormat} {x : ℝ}
    (hx : |x| < smallestNormal fmt) :
    formatExponent fmt x = fmt.minNormalExponent := by
  simp [formatExponent_def, hx]

/-- Monotonicity of `formatExponent fmt` on positive inputs `0 < a ≤ b`. -/
theorem formatExponent_mono_pos (fmt : BinaryFormat) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    formatExponent fmt a ≤ formatExponent fmt b := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  by_cases ha_n : a < smallestNormal fmt
  · rw [formatExponent_of_lt_smallestNormal (by simpa [abs_of_pos ha] using ha_n)]
    by_cases hb_n : b < smallestNormal fmt
    · rw [formatExponent_of_lt_smallestNormal (by simpa [abs_of_pos hb] using hb_n)]
    · rw [formatExponent_of_smallestNormal_le (by simpa [abs_of_pos hb] using not_lt.mp hb_n)]
      by_contra hlt
      have hlt' : binadeExponent b + 1 ≤ fmt.minNormalExponent := by omega
      have hpow : (2 : ℝ) ^ (binadeExponent b + 1) ≤ smallestNormal fmt := by
        rw [smallestNormal_def]
        exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hlt'
      have hb_lt := abs_lt_zpow_binadeExponent_add_one hb.ne'
      rw [abs_of_pos hb] at hb_lt
      linarith [not_lt.mp hb_n]
  · have ha_ge : smallestNormal fmt ≤ a := not_lt.mp ha_n
    have hb_ge : smallestNormal fmt ≤ b := le_trans ha_ge hab
    rw [formatExponent_of_smallestNormal_le (by simpa [abs_of_pos ha] using ha_ge),
      formatExponent_of_smallestNormal_le (by simpa [abs_of_pos hb] using hb_ge),
      binadeExponent_def, binadeExponent_def, abs_of_pos ha, abs_of_pos hb]
    exact Int.floor_mono (Real.logb_le_logb_of_le (by norm_num) ha hab)

/-- IEEE-754 unit in the last place `ulp(x)` in format `fmt`: `0` at `0`, `smallestSubnormal fmt`
on nonzero subnormals `|x| < smallestNormal fmt`, and `binadeUlp fmt.precision x` on normals. -/
noncomputable def formatUlp (fmt : BinaryFormat) (x : ℝ) : ℝ :=
  if x = 0 then 0
  else if |x| < smallestNormal fmt then smallestSubnormal fmt
  else binadeUlp fmt.precision x

/-- Definitional expansion of `formatUlp`. -/
theorem formatUlp_def (fmt : BinaryFormat) (x : ℝ) :
    formatUlp fmt x =
      if x = 0 then 0
      else if |x| < smallestNormal fmt then smallestSubnormal fmt
      else binadeUlp fmt.precision x := by rfl

@[simp, grind =] theorem formatUlp_zero (fmt : BinaryFormat) : formatUlp fmt 0 = 0 := by
  simp [formatUlp_def]

@[simp, grind =] theorem formatUlp_neg (fmt : BinaryFormat) (x : ℝ) :
    formatUlp fmt (-x) = formatUlp fmt x := by
  by_cases hx : x = 0
  · simp [hx]
  · simp [formatUlp_def, hx]

@[simp, grind =] theorem formatUlp_abs (fmt : BinaryFormat) (x : ℝ) :
    formatUlp fmt |x| = formatUlp fmt x := by
  by_cases hx : x = 0
  · simp [hx]
  · simp [formatUlp_def, hx]

/-- On normal magnitudes `smallestNormal fmt ≤ |x|`, `formatUlp fmt x = binadeUlp fmt.precision x`.
-/
theorem formatUlp_of_smallestNormal_le {fmt : BinaryFormat} {x : ℝ}
    (hx : smallestNormal fmt ≤ |x|) :
    formatUlp fmt x = binadeUlp fmt.precision x := by
  have hx0 : x ≠ 0 := by
    intro h0
    subst h0
    rw [abs_zero] at hx
    linarith [smallestNormal_pos fmt]
  simp [formatUlp_def, hx0, not_lt.mpr hx]

/-- On nonzero subnormal magnitudes `|x| < smallestNormal fmt`, `formatUlp fmt x` equals
`smallestSubnormal fmt`. -/
theorem formatUlp_of_lt_smallestNormal {fmt : BinaryFormat} {x : ℝ} (hx0 : x ≠ 0)
    (hx : |x| < smallestNormal fmt) :
    formatUlp fmt x = smallestSubnormal fmt := by
  simp [formatUlp_def, hx0, hx]

/-- `formatUlp fmt x` is strictly positive for nonzero `x`. -/
theorem formatUlp_pos (fmt : BinaryFormat) {x : ℝ} (hx : x ≠ 0) : 0 < formatUlp fmt x := by
  rw [formatUlp_def, ite_eq_right hx]
  split_ifs
  · exact smallestSubnormal_pos fmt
  · exact binadeUlp_pos fmt.precision hx

/-- Exact agreement with the paper formula `\ulp(x) = 2^{-(p-1)} * 2^e` (`def:ulp`) for every
nonzero `x`. -/
theorem formatUlp_eq_two_pow_formatExponent (fmt : BinaryFormat) {x : ℝ} (hx : x ≠ 0) :
    formatUlp fmt x = (2 : ℝ) ^ (-((fmt.precision - 1 : ℕ) : ℤ)) *
      (2 : ℝ) ^ formatExponent fmt x := by
  have hprec : ((fmt.precision - 1 : ℕ) : ℤ) = (fmt.fracBits : ℤ) := by
    simp [BinaryFormat.precision_def]
  rw [hprec]
  by_cases hsub : |x| < smallestNormal fmt
  · rw [formatUlp_of_lt_smallestNormal hx hsub, formatExponent_of_lt_smallestNormal hsub,
      smallestSubnormal_def, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1; ring
  · have hge := not_lt.mp hsub
    rw [formatUlp_of_smallestNormal_le hge, formatExponent_of_smallestNormal_le hge,
      binadeUlp_of_ne_zero fmt.precision hx, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1
    rw [BinaryFormat.precision_def]
    push_cast; ring

/-- Half-ULP relative upper bound `formatUlp fmt x / 2 ≤ unitRoundoff fmt.precision * |x|` in the
normal range `smallestNormal fmt ≤ |x|`. -/
theorem half_formatUlp_le_unitRoundoff_mul_abs {fmt : BinaryFormat} {x : ℝ}
    (hx : smallestNormal fmt ≤ |x|) :
    formatUlp fmt x / 2 ≤ unitRoundoff fmt.precision * |x| := by
  rw [formatUlp_of_smallestNormal_le hx]
  exact half_binadeUlp_le_unitRoundoff_mul_abs fmt.precision x

/-- Monotonicity of `formatUlp fmt` on positive inputs `0 < a ≤ b`. -/
theorem formatUlp_mono_pos (fmt : BinaryFormat) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    formatUlp fmt a ≤ formatUlp fmt b := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  rw [formatUlp_eq_two_pow_formatExponent fmt ha.ne',
    formatUlp_eq_two_pow_formatExponent fmt hb.ne']
  exact mul_le_mul_of_nonneg_left
    (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (formatExponent_mono_pos fmt ha hab))
    (by positivity)

/-- IEEE-754 round-to-nearest ties-to-even (RN) onto the finite binary floating-point grid
`IsFiniteBinaryFloat fmt` (without overflow truncation): rounds multiples of `smallestSubnormal fmt`
below `smallestNormal fmt` and matches `rnBinade fmt.precision` on normal magnitudes. -/
noncomputable def formatRound (fmt : BinaryFormat) (x : ℝ) : ℝ :=
  if |x| < smallestNormal fmt then
    (roundEven (x / smallestSubnormal fmt) : ℝ) * smallestSubnormal fmt
  else
    rnBinade fmt.precision x

/-- Definitional expansion of `formatRound`. -/
theorem formatRound_def (fmt : BinaryFormat) (x : ℝ) :
    formatRound fmt x =
      if |x| < smallestNormal fmt then
        (roundEven (x / smallestSubnormal fmt) : ℝ) * smallestSubnormal fmt
      else
        rnBinade fmt.precision x := by rfl

@[simp, grind =] theorem formatRound_zero (fmt : BinaryFormat) : formatRound fmt 0 = 0 := by
  simp [formatRound_def, smallestNormal_pos fmt]

@[simp, grind =] theorem formatRound_neg (fmt : BinaryFormat) (x : ℝ) :
    formatRound fmt (-x) = -formatRound fmt x := by
  rw [formatRound_def, formatRound_def, abs_neg]
  split_ifs
  · rw [neg_div, roundEven_neg, Int.cast_neg, neg_mul]
  · rw [rnBinade_neg]

/-- On normal magnitudes `smallestNormal fmt ≤ |x|`, `formatRound fmt x = rnBinade fmt.precision x`.
-/
theorem formatRound_of_smallestNormal_le {fmt : BinaryFormat} {x : ℝ}
    (hx : smallestNormal fmt ≤ |x|) :
    formatRound fmt x = rnBinade fmt.precision x := by
  simp [formatRound_def, not_lt.mpr hx]

/-- On subnormal magnitudes `|x| < smallestNormal fmt`, `formatRound fmt x` rounds on the
subnormal lattice with spacing `smallestSubnormal fmt`. -/
theorem formatRound_of_lt_smallestNormal {fmt : BinaryFormat} {x : ℝ}
    (hx : |x| < smallestNormal fmt) :
    formatRound fmt x = (roundEven (x / smallestSubnormal fmt) : ℝ) * smallestSubnormal fmt := by
  simp [formatRound_def, hx]

private lemma two_pow_fracBits_mul_smallestSubnormal (fmt : BinaryFormat) :
    (2 : ℝ) ^ fmt.fracBits * smallestSubnormal fmt = smallestNormal fmt := by
  rw [smallestSubnormal_def, smallestNormal_def, ← zpow_natCast,
    ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  congr 1; ring

/-- Nonnegativity of `formatRound fmt` on nonnegative inputs. -/
theorem formatRound_nonneg_of_nonneg (fmt : BinaryFormat) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ formatRound fmt x := by
  by_cases hsub : |x| < smallestNormal fmt
  · rw [formatRound_of_lt_smallestNormal hsub]
    have hdiv : 0 ≤ x / smallestSubnormal fmt := div_nonneg hx (smallestSubnormal_pos fmt).le
    have hre : 0 ≤ roundEven (x / smallestSubnormal fmt) := by
      simpa only [roundEven_zero] using roundEven_mono hdiv
    exact mul_nonneg (by exact_mod_cast hre) (smallestSubnormal_pos fmt).le
  · rw [formatRound_of_smallestNormal_le (not_lt.mp hsub)]
    simpa only [rnBinade_zero] using rnBinade_mono fmt.one_le_precision hx

private lemma formatRound_mono_nonneg (fmt : BinaryFormat) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    formatRound fmt x ≤ formatRound fmt y := by
  have hy : 0 ≤ y := le_trans hx hxy
  by_cases hsub_y : |y| < smallestNormal fmt
  · have hsub_x : |x| < smallestNormal fmt := by
      rw [abs_of_nonneg hx]
      exact lt_of_le_of_lt hxy (by simpa [abs_of_nonneg hy] using hsub_y)
    rw [formatRound_of_lt_smallestNormal hsub_x, formatRound_of_lt_smallestNormal hsub_y]
    have hre := roundEven_mono (div_le_div_of_nonneg_right hxy (smallestSubnormal_pos fmt).le)
    exact mul_le_mul_of_nonneg_right (Int.cast_le.mpr hre) (smallestSubnormal_pos fmt).le
  · have hy_ge : smallestNormal fmt ≤ |y| := not_lt.mp hsub_y
    rw [formatRound_of_smallestNormal_le hy_ge]
    by_cases hsub_x : |x| < smallestNormal fmt
    · rw [formatRound_of_lt_smallestNormal hsub_x]
      have hx_lt : x < smallestNormal fmt := by simpa [abs_of_nonneg hx] using hsub_x
      have hdiv_le : x / smallestSubnormal fmt ≤ ((2 ^ fmt.fracBits : ℤ) : ℝ) := by
        rw [div_le_iff₀ (smallestSubnormal_pos fmt)]
        push_cast
        rw [two_pow_fracBits_mul_smallestSubnormal]
        exact hx_lt.le
      have hre_le : roundEven (x / smallestSubnormal fmt) ≤ (2 ^ fmt.fracBits : ℤ) := by
        simpa only [roundEven_intCast] using roundEven_mono hdiv_le
      have hleft : (roundEven (x / smallestSubnormal fmt) : ℝ) * smallestSubnormal fmt ≤
          smallestNormal fmt := by
        calc (roundEven (x / smallestSubnormal fmt) : ℝ) * smallestSubnormal fmt
            ≤ ((2 ^ fmt.fracBits : ℤ) : ℝ) * smallestSubnormal fmt :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hre_le) (smallestSubnormal_pos fmt).le
          _ = smallestNormal fmt := by push_cast; exact two_pow_fracBits_mul_smallestSubnormal fmt
      have hy_ge' : smallestNormal fmt ≤ y := by simpa [abs_of_nonneg hy] using hy_ge
      have hright : smallestNormal fmt ≤ rnBinade fmt.precision y := by
        calc smallestNormal fmt = rnBinade fmt.precision (smallestNormal fmt) :=
              (rnBinade_eq_self_of_isBinaryFloat fmt.one_le_precision
                (isBinaryFloat_smallestNormal fmt)).symm
          _ ≤ rnBinade fmt.precision y := rnBinade_mono fmt.one_le_precision hy_ge'
      exact le_trans hleft hright
    · rw [formatRound_of_smallestNormal_le (not_lt.mp hsub_x)]
      exact rnBinade_mono fmt.one_le_precision hxy

/-- `formatRound fmt` is monotone on `ℝ`. -/
theorem formatRound_mono (fmt : BinaryFormat) : Monotone (formatRound fmt) := by
  intro x y hxy
  rcases le_total 0 x with hx | hx
  · exact formatRound_mono_nonneg fmt hx hxy
  · have hfx : formatRound fmt x ≤ 0 := by
      have := formatRound_nonneg_of_nonneg fmt (neg_nonneg.mpr hx)
      rw [formatRound_neg] at this
      linarith
    rcases le_total 0 y with hy | hy
    · exact le_trans hfx (formatRound_nonneg_of_nonneg fmt hy)
    · have := formatRound_mono_nonneg fmt (neg_nonneg.mpr hy) (neg_le_neg hxy)
      rw [formatRound_neg, formatRound_neg] at this
      linarith

/-- Half-ULP rounding error bound for `formatRound fmt`:
`|formatRound fmt x - x| ≤ formatUlp fmt x / 2` for every real `x`. -/
theorem abs_formatRound_sub_le_half_ulp (fmt : BinaryFormat) (x : ℝ) :
    |formatRound fmt x - x| ≤ formatUlp fmt x / 2 := by
  by_cases hx0 : x = 0
  · subst hx0; simp
  · by_cases hsub : |x| < smallestNormal fmt
    · rw [formatRound_of_lt_smallestNormal hsub, formatUlp_of_lt_smallestNormal hx0 hsub]
      have hs : 0 < smallestSubnormal fmt := smallestSubnormal_pos fmt
      rw [show (roundEven (x / smallestSubnormal fmt) : ℝ) * smallestSubnormal fmt - x =
          ((roundEven (x / smallestSubnormal fmt) : ℝ) - x / smallestSubnormal fmt) *
            smallestSubnormal fmt by field_simp [hs.ne'],
        abs_mul, abs_of_pos hs,
        show smallestSubnormal fmt / 2 = 1 / 2 * smallestSubnormal fmt by ring]
      exact mul_le_mul_of_nonneg_right (abs_roundEven_sub_le_half _) hs.le
    · have hge := not_lt.mp hsub
      rw [formatRound_of_smallestNormal_le hge, formatUlp_of_smallestNormal_le hge]
      exact abs_rnBinade_sub_le_half_ulp fmt.precision x

/-- Closure of `formatRound fmt` in `IsFiniteBinaryFloat fmt` whenever `rnBinade fmt.precision x`
does not exceed `largestFinite fmt`. -/
theorem isFiniteBinaryFloat_formatRound {fmt : BinaryFormat} (hexp : 2 ≤ fmt.expBits) {x : ℝ}
    (hhi : |rnBinade fmt.precision x| ≤ largestFinite fmt) :
    IsFiniteBinaryFloat fmt (formatRound fmt x) := by
  by_cases hsub : |x| < smallestNormal fmt
  · rw [formatRound_of_lt_smallestNormal hsub]
    set m : ℤ := roundEven (x / smallestSubnormal fmt)
    have hs : 0 < smallestSubnormal fmt := smallestSubnormal_pos fmt
    have hdiv_abs : |x / smallestSubnormal fmt| ≤ ((2 ^ fmt.fracBits : ℕ) : ℝ) := by
      rw [abs_div, abs_of_pos hs, div_le_iff₀ hs]
      push_cast
      rw [two_pow_fracBits_mul_smallestSubnormal]
      exact hsub.le
    have hm_abs : m.natAbs ≤ 2 ^ fmt.fracBits := by
      have hm_le : m ≤ ((2 ^ fmt.fracBits : ℕ) : ℤ) := by
        simpa only [roundEven_natCast] using
          roundEven_mono (le_trans (le_abs_self _) hdiv_abs)
      have hm_ge : -((2 ^ fmt.fracBits : ℕ) : ℤ) ≤ m := by
        have hlo : ((-((2 ^ fmt.fracBits : ℕ) : ℤ) : ℤ) : ℝ) ≤ x / smallestSubnormal fmt := by
          rw [Int.cast_neg, Int.cast_natCast]
          exact neg_le_of_abs_le hdiv_abs
        simpa only [roundEven_intCast] using roundEven_mono hlo
      rw [← Int.ofNat_le, ← Int.abs_eq_natAbs]
      exact abs_le.mpr ⟨hm_ge, hm_le⟩
    rcases eq_or_ne m 0 with hm0 | hm0
    · rw [hm0]; simp
    · rcases hm_abs.eq_or_lt with hpow | hm_lt
      · rcases Int.natAbs_eq m with hm | hm <;> rw [hpow] at hm
        · rw [hm]; push_cast
          rw [two_pow_fracBits_mul_smallestSubnormal]
          exact isFiniteBinaryFloat_smallestNormal hexp
        · rw [hm]; push_cast
          rw [neg_mul, two_pow_fracBits_mul_smallestSubnormal]
          exact (isFiniteBinaryFloat_smallestNormal hexp).neg
      · refine Or.inr (Or.inr ⟨m, Int.natAbs_pos.mpr hm0, hm_lt, ?_⟩)
        rw [smallestSubnormal_def]
  · have hge := not_lt.mp hsub
    rw [formatRound_of_smallestNormal_le hge]
    have hlo : smallestNormal fmt ≤ |rnBinade fmt.precision x| := by
      have habs : |rnBinade fmt.precision x| = rnBinade fmt.precision |x| := by
        rcases le_total 0 x with hx | hx
        · have hnn : 0 ≤ rnBinade fmt.precision x := by
            simpa [rnBinade_zero] using rnBinade_mono fmt.one_le_precision hx
          rw [abs_of_nonneg hx, abs_of_nonneg hnn]
        · have hnp : rnBinade fmt.precision x ≤ 0 := by
            simpa [rnBinade_zero] using rnBinade_mono fmt.one_le_precision hx
          rw [abs_of_nonpos hx, abs_of_nonpos hnp, rnBinade_neg]
      rw [habs, ← rnBinade_eq_self_of_isBinaryFloat fmt.one_le_precision
        (isBinaryFloat_smallestNormal fmt)]
      exact rnBinade_mono fmt.one_le_precision hge
    exact isFiniteBinaryFloat_rnBinade_of_bounds hlo hhi

/-- Every finite IEEE-754 float in `fmt` is a fixed point of `formatRound fmt`. -/
theorem formatRound_eq_self_of_isFiniteBinaryFloat {fmt : BinaryFormat}
    {x : ℝ} (hx : IsFiniteBinaryFloat fmt x) :
    formatRound fmt x = x := by
  by_cases hsub : |x| < smallestNormal fmt
  · rw [formatRound_of_lt_smallestNormal hsub]
    rcases (isFiniteBinaryFloat_iff fmt x).mp hx with rfl | ⟨e, m, helo, _, hmlo, _, rfl⟩ |
        ⟨m, _, _, rfl⟩
    · simp
    · exfalso
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (e - (fmt.fracBits : ℤ)) := by positivity
      have hm_ge : (2 : ℝ) ^ fmt.fracBits ≤ |(m : ℝ)| := by
        have : (m.natAbs : ℝ) = |(m : ℝ)| := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        rw [← this]
        exact_mod_cast hmlo
      have hle : smallestNormal fmt ≤ |(m : ℝ) * (2 : ℝ) ^ (e - (fmt.fracBits : ℤ))| := by
        rw [abs_mul, abs_of_pos hpow_pos, smallestNormal_def]
        calc (2 : ℝ) ^ fmt.minNormalExponent ≤ (2 : ℝ) ^ e :=
              zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) helo
          _ = (2 : ℝ) ^ fmt.fracBits * (2 : ℝ) ^ (e - (fmt.fracBits : ℤ)) := by
              rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; ring
          _ ≤ |(m : ℝ)| * (2 : ℝ) ^ (e - (fmt.fracBits : ℤ)) :=
              mul_le_mul_of_nonneg_right hm_ge hpow_pos.le
      linarith
    · rw [← smallestSubnormal_def, mul_div_cancel_right₀ _ (smallestSubnormal_pos fmt).ne',
        roundEven_intCast]
  · rw [formatRound_of_smallestNormal_le (not_lt.mp hsub)]
    exact rnBinade_eq_self_of_isBinaryFloat fmt.one_le_precision
      (isBinaryFloat_of_isFiniteBinaryFloat hx)

private lemma exists_int_mul_smallestSubnormal_of_isFiniteBinaryFloat {fmt : BinaryFormat}
    {x : ℝ} (hx : IsFiniteBinaryFloat fmt x) :
    ∃ m : ℤ, x = (m : ℝ) * smallestSubnormal fmt := by
  rcases (isFiniteBinaryFloat_iff fmt x).mp hx with rfl | ⟨e, m, helo, _, _, _, rfl⟩ |
      ⟨m, _, _, rfl⟩
  · exact ⟨0, by simp⟩
  · have hnonneg : 0 ≤ e - fmt.minNormalExponent := by omega
    set k : ℕ := (e - fmt.minNormalExponent).toNat
    have hk : (k : ℤ) = e - fmt.minNormalExponent := Int.toNat_of_nonneg hnonneg
    refine ⟨m * (2 : ℤ) ^ k, ?_⟩
    push_cast
    rw [smallestSubnormal_def, mul_assoc, ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
      hk]
    congr 2; ring
  · exact ⟨m, by rw [smallestSubnormal_def]⟩

/-- Relative upper bound for rounding the sum of two nonnegative finite floats `a, b`:
`formatRound fmt (a + b) ≤ (1 + unitRoundoff fmt.precision) * (a + b)`. -/
theorem formatRound_add_le_one_add_unitRoundoff_mul {fmt : BinaryFormat}
    {a b : ℝ} (ha : IsFiniteBinaryFloat fmt a) (hb : IsFiniteBinaryFloat fmt b)
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) :
    formatRound fmt (a + b) ≤ (1 + unitRoundoff fmt.precision) * (a + b) := by
  by_cases hsub : |a + b| < smallestNormal fmt
  · obtain ⟨ma, rfl⟩ := exists_int_mul_smallestSubnormal_of_isFiniteBinaryFloat ha
    obtain ⟨mb, rfl⟩ := exists_int_mul_smallestSubnormal_of_isFiniteBinaryFloat hb
    rw [formatRound_of_lt_smallestNormal hsub, ← add_mul, ← Int.cast_add,
      mul_div_cancel_right₀ _ (smallestSubnormal_pos fmt).ne', roundEven_intCast, Int.cast_add,
      add_mul]
    have hu : 0 ≤ unitRoundoff fmt.precision := (unitRoundoff_pos _).le
    nlinarith
  · have hr := (isFloatRound_rnBinade fmt.precision (a + b)).abs_le
    have hnn : 0 ≤ rnBinade fmt.precision (a + b) := by
      simpa only [rnBinade_zero] using rnBinade_mono fmt.one_le_precision (add_nonneg ha0 hb0)
    rw [abs_of_nonneg hnn, abs_of_nonneg (add_nonneg ha0 hb0)] at hr
    rwa [formatRound_of_smallestNormal_le (not_lt.mp hsub)]

/-- Same-sign absorption on the unbounded binary precision-`p` grid (`1 ≤ p`): if `x > 0` is in
`IsBinaryFloat p` and `0 ≤ y < binadeUlp p x / 2`, then `rnBinade p (x + y) = x`. -/
theorem rnBinade_add_eq_self_of_lt_half_ulp {p : ℕ} (hp : 1 ≤ p) {x y : ℝ}
    (hx : IsBinaryFloat p x) (hx0 : 0 < x) (hy0 : 0 ≤ y) (hy : y < binadeUlp p x / 2) :
    rnBinade p (x + y) = x := by
  set k : ℤ := binadeExponent x
  have hlo : (2 : ℝ) ^ k ≤ x := zpow_binadeExponent_le_abs hx0.ne' |>.trans_eq (abs_of_pos hx0)
  have hhi : x < (2 : ℝ) ^ (k + 1) :=
    (abs_of_pos hx0).symm ▸ abs_lt_zpow_binadeExponent_add_one hx0.ne'
  have hy' : y < (2 : ℝ) ^ (k - (p : ℤ)) := by
    have hhalf : binadeUlp p x / 2 = (2 : ℝ) ^ (k - (p : ℤ)) := by
      rw [binadeUlp_of_ne_zero p hx0.ne',
        show k + 1 - (p : ℤ) = (k - (p : ℤ)) + 1 by ring,
        zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
      ring
    rwa [← hhalf]
  exact rnBinade_add_eq_self_of_isBinaryFloat_of_lt_half_ulp hp k hx hlo hhi hy0 hy'

/-- Same-sign absorption in a finite IEEE-754 format `fmt`: if `0 < x` is a finite float in `fmt`
and `0 ≤ y < formatUlp fmt x / 2`, then `formatRound fmt (x + y) = x`. -/
theorem formatRound_add_eq_self_of_lt_half_ulp {fmt : BinaryFormat}
    {x y : ℝ} (hx : IsFiniteBinaryFloat fmt x) (hx0 : 0 < x)
    (hy0 : 0 ≤ y) (hy : y < formatUlp fmt x / 2) :
    formatRound fmt (x + y) = x := by
  by_cases hsub : |x| < smallestNormal fmt
  · obtain ⟨m, rfl⟩ := exists_int_mul_smallestSubnormal_of_isFiniteBinaryFloat hx
    have hs : 0 < smallestSubnormal fmt := smallestSubnormal_pos fmt
    have hy_sub : y < smallestSubnormal fmt / 2 := by
      rwa [formatUlp_of_lt_smallestNormal hx0.ne' hsub] at hy
    have hxy_sub : |(m : ℝ) * smallestSubnormal fmt + y| < smallestNormal fmt := by
      have hm_lt : (m : ℝ) < (2 ^ fmt.fracBits : ℝ) := by
        have hlt : (m : ℝ) * smallestSubnormal fmt <
            (2 : ℝ) ^ fmt.fracBits * smallestSubnormal fmt := by
          rw [two_pow_fracBits_mul_smallestSubnormal]
          simpa [abs_of_pos hx0] using hsub
        exact lt_of_mul_lt_mul_right hlt hs.le
      have hm_int : m ≤ (2 ^ fmt.fracBits : ℤ) - 1 := by
        have : m < (2 ^ fmt.fracBits : ℤ) := by exact_mod_cast hm_lt
        omega
      have hm_le : (m : ℝ) ≤ (2 ^ fmt.fracBits : ℝ) - 1 := by exact_mod_cast hm_int
      have hpos : 0 ≤ (m : ℝ) * smallestSubnormal fmt + y := by linarith
      rw [abs_of_nonneg hpos, ← two_pow_fracBits_mul_smallestSubnormal]
      nlinarith
    rw [formatRound_of_lt_smallestNormal hxy_sub]
    have hdist : |((m : ℝ) * smallestSubnormal fmt + y) / smallestSubnormal fmt - (m : ℝ)| <
        1 / 2 := by
      have heq : ((m : ℝ) * smallestSubnormal fmt + y) / smallestSubnormal fmt - (m : ℝ) =
          y / smallestSubnormal fmt := by
        field_simp [hs.ne']; ring
      rw [heq, abs_of_nonneg (div_nonneg hy0 hs.le), div_lt_iff₀ hs]
      linarith
    rw [roundEven_eq_of_abs_sub_lt_half hdist]
  · have hnorm := not_lt.mp hsub
    have hxy_norm : smallestNormal fmt ≤ |x + y| := by
      have hx_norm : smallestNormal fmt ≤ x := by simpa [abs_of_pos hx0] using hnorm
      rw [abs_of_nonneg (by linarith)]
      linarith
    rw [formatRound_of_smallestNormal_le hxy_norm]
    rw [formatUlp_of_smallestNormal_le hnorm] at hy
    exact rnBinade_add_eq_self_of_lt_half_ulp fmt.one_le_precision
      (isBinaryFloat_of_isFiniteBinaryFloat hx) hx0 hy0 hy

/-- Strict increase above a positive binary precision-`p` float `x`: if `y > binadeUlp p x / 2`,
then `x < rnBinade p (x + y)`. -/
theorem lt_rnBinade_add_of_half_ulp_lt {p : ℕ} (hp : 1 ≤ p) {x y : ℝ}
    (hx : IsBinaryFloat p x) (hx0 : 0 < x) (hy : binadeUlp p x / 2 < y) :
    x < rnBinade p (x + y) := by
  set e : ℤ := binadeExponent x
  have hlo : (2 : ℝ) ^ e ≤ x := zpow_binadeExponent_le_abs hx0.ne' |>.trans_eq (abs_of_pos hx0)
  have hhi : x < (2 : ℝ) ^ (e + 1) :=
    (abs_of_pos hx0).symm ▸ abs_lt_zpow_binadeExponent_add_one hx0.ne'
  by_cases htop : (2 : ℝ) ^ (e + 1) ≤ x + y
  · calc x < (2 : ℝ) ^ (e + 1) := hhi
      _ = rnBinade p ((2 : ℝ) ^ (e + 1)) := (rnBinade_zpow_two hp (e + 1)).symm
      _ ≤ rnBinade p (x + y) := rnBinade_mono hp htop
  · have hxy_lt : x + y < (2 : ℝ) ^ (e + 1) := not_le.mp htop
    have hu_pos : 0 < binadeUlp p x := binadeUlp_pos p hx0.ne'
    have hxy_pos : 0 < x + y := by linarith
    have hxy_exp : binadeExponent (x + y) = e := by
      rw [binadeExponent_eq_iff hxy_pos.ne', abs_of_pos hxy_pos]
      exact ⟨by linarith, hxy_lt⟩
    have hfix : rnBinade p x = x := rnBinade_eq_self_of_isBinaryFloat hp hx
    rw [rnBinade_of_ne_zero p hx0.ne'] at hfix
    set m : ℤ := roundEven (x / binadeUlp p x)
    have ht_gt : (m : ℝ) + 1 / 2 < (x + y) / binadeUlp p x := by
      rw [lt_div_iff₀ hu_pos, add_mul, one_div, hfix]
      linarith
    have hm_le : m + 1 ≤ roundEven ((x + y) / binadeUlp p x) :=
      add_one_le_roundEven_of_add_half_lt ht_gt
    have hu_eq : binadeUlp p (x + y) = binadeUlp p x := by
      rw [binadeUlp_of_ne_zero p hxy_pos.ne', binadeUlp_of_ne_zero p hx0.ne', hxy_exp]
    rw [rnBinade_of_ne_zero p hxy_pos.ne', hu_eq]
    calc x = (m : ℝ) * binadeUlp p x := hfix.symm
      _ < ((m + 1 : ℤ) : ℝ) * binadeUlp p x := by push_cast; linarith
      _ ≤ (roundEven ((x + y) / binadeUlp p x) : ℝ) * binadeUlp p x :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hm_le) hu_pos.le

/-- Strict increase above a positive finite IEEE-754 float `x`: if
`y > formatUlp fmt x / 2`, then `x < formatRound fmt (x + y)`. -/
theorem lt_formatRound_add_of_half_ulp_lt {fmt : BinaryFormat}
    {x y : ℝ} (hx : IsFiniteBinaryFloat fmt x) (hx0 : 0 < x)
    (hy : formatUlp fmt x / 2 < y) :
    x < formatRound fmt (x + y) := by
  have hy_pos : 0 < y := lt_trans (half_pos (formatUlp_pos fmt hx0.ne')) hy
  have hxy_pos : 0 < x + y := by linarith
  by_cases hnorm_xy : smallestNormal fmt ≤ |x + y|
  · rw [formatRound_of_smallestNormal_le hnorm_xy]
    by_cases hsub_x : |x| < smallestNormal fmt
    · have hx_lt : x < smallestNormal fmt := by simpa [abs_of_pos hx0] using hsub_x
      have hxy_ge : smallestNormal fmt ≤ x + y := by simpa [abs_of_pos hxy_pos] using hnorm_xy
      calc x < smallestNormal fmt := hx_lt
        _ = rnBinade fmt.precision (smallestNormal fmt) :=
            (rnBinade_eq_self_of_isBinaryFloat fmt.one_le_precision
              (isBinaryFloat_smallestNormal fmt)).symm
        _ ≤ rnBinade fmt.precision (x + y) := rnBinade_mono fmt.one_le_precision hxy_ge
    · have hnorm_x := not_lt.mp hsub_x
      rw [formatUlp_of_smallestNormal_le hnorm_x] at hy
      exact lt_rnBinade_add_of_half_ulp_lt fmt.one_le_precision
        (isBinaryFloat_of_isFiniteBinaryFloat hx) hx0 hy
  · have hsub_xy : |x + y| < smallestNormal fmt := not_le.mp hnorm_xy
    have hsub_x : |x| < smallestNormal fmt := by
      have hxy_lt : x + y < smallestNormal fmt := by
        simpa [abs_of_pos hxy_pos] using hsub_xy
      rw [abs_of_pos hx0]
      linarith
    obtain ⟨m, rfl⟩ := exists_int_mul_smallestSubnormal_of_isFiniteBinaryFloat hx
    have hs : 0 < smallestSubnormal fmt := smallestSubnormal_pos fmt
    rw [formatUlp_of_lt_smallestNormal hx0.ne' hsub_x] at hy
    rw [formatRound_of_lt_smallestNormal hsub_xy]
    have ht_gt : (m : ℝ) + 1 / 2 <
        ((m : ℝ) * smallestSubnormal fmt + y) / smallestSubnormal fmt := by
      rw [lt_div_iff₀ hs, add_mul, one_div]
      linarith
    have hm_le := add_one_le_roundEven_of_add_half_lt ht_gt
    calc (m : ℝ) * smallestSubnormal fmt
        < ((m + 1 : ℤ) : ℝ) * smallestSubnormal fmt := by push_cast; linarith
      _ ≤ (roundEven (((m : ℝ) * smallestSubnormal fmt + y) / smallestSubnormal fmt) : ℝ) *
            smallestSubnormal fmt := mul_le_mul_of_nonneg_right (by exact_mod_cast hm_le) hs.le

end FormatArithmetic

/-! ### Preserved significand bits (`u_i = max(0, p - d_i)`) -/

section PreservedBits

/-- Number of most-significant bits of the smaller addend used when adding `a` and `b` on the
unbounded radix-2 precision-`p` grid (`main.tex:130, 440`): `max(0, p - |e_a - e_b|)` for nonzero
`a, b`, and `p` when either operand is `0`. -/
noncomputable def binadePreservedBits (p : ℕ) (a b : ℝ) : ℕ :=
  if a = 0 ∨ b = 0 then p else p - (binadeExponent a - binadeExponent b).natAbs

/-- Definitional expansion of `binadePreservedBits`. -/
theorem binadePreservedBits_def (p : ℕ) (a b : ℝ) :
    binadePreservedBits p a b =
      if a = 0 ∨ b = 0 then p else p - (binadeExponent a - binadeExponent b).natAbs := by rfl

@[simp, grind =] theorem binadePreservedBits_zero_left (p : ℕ) (b : ℝ) :
    binadePreservedBits p 0 b = p := by simp [binadePreservedBits_def]

@[simp, grind =] theorem binadePreservedBits_zero_right (p : ℕ) (a : ℝ) :
    binadePreservedBits p a 0 = p := by simp [binadePreservedBits_def]

/-- Symmetry of `binadePreservedBits`. -/
theorem binadePreservedBits_comm (p : ℕ) (a b : ℝ) :
    binadePreservedBits p a b = binadePreservedBits p b a := by
  by_cases ha : a = 0 <;> by_cases hb : b = 0
  · simp [binadePreservedBits_def, ha, hb]
  · simp [binadePreservedBits_def, ha, hb]
  · simp [binadePreservedBits_def, ha, hb]
  · rw [binadePreservedBits_def, binadePreservedBits_def,
      ite_eq_right (not_or.mpr ⟨ha, hb⟩), ite_eq_right (not_or.mpr ⟨hb, ha⟩),
      ← Int.natAbs_neg (binadeExponent b - binadeExponent a), neg_sub]

/-- `binadePreservedBits p a b` never exceeds `p`. -/
theorem binadePreservedBits_le (p : ℕ) (a b : ℝ) : binadePreservedBits p a b ≤ p := by
  rw [binadePreservedBits_def]
  split_ifs <;> omega

/-- Equivalence with the integer formula `max(0, (p : ℤ) - |e_a - e_b|)` for nonzero `a, b`. -/
theorem binadePreservedBits_eq_toNat_max (p : ℕ) {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (binadePreservedBits p a b : ℤ) = max 0 ((p : ℤ) - |binadeExponent a - binadeExponent b|) := by
  rw [binadePreservedBits_def, ite_eq_right (not_or.mpr ⟨ha, hb⟩), Int.abs_eq_natAbs]
  rcases le_or_gt (binadeExponent a - binadeExponent b).natAbs p with hle | hlt
  · rw [Int.ofNat_sub hle, max_eq_right (by omega)]
  · rw [Nat.sub_eq_zero_of_le hlt.le, Nat.cast_zero, max_eq_left (by omega)]

/-- Zero-preserved-bits characterization for nonzero `a, b`. -/
theorem binadePreservedBits_eq_zero_iff (p : ℕ) {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    binadePreservedBits p a b = 0 ↔ (p : ℤ) ≤ |binadeExponent a - binadeExponent b| := by
  rw [binadePreservedBits_def, ite_eq_right (not_or.mpr ⟨ha, hb⟩), Nat.sub_eq_zero_iff_le,
    ← Int.ofNat_le, ← Int.abs_eq_natAbs]

/-- Whenever `0 < b`, `0 < a`, and `b < binadeUlp p a / 2`, all `p` bits of `b`
are shifted out (`binadePreservedBits p a b = 0`). -/
theorem binadePreservedBits_eq_zero_of_lt_half_ulp (p : ℕ) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hlt : b < binadeUlp p a / 2) :
    binadePreservedBits p a b = 0 := by
  rw [binadePreservedBits_eq_zero_iff p ha.ne' hb.ne']
  have hb_exp : (2 : ℝ) ^ binadeExponent b < (2 : ℝ) ^ (binadeExponent a - (p : ℤ)) := by
    have h1 := zpow_binadeExponent_le_abs hb.ne'
    rw [abs_of_pos hb] at h1
    have hhalf : binadeUlp p a / 2 = (2 : ℝ) ^ (binadeExponent a - (p : ℤ)) := by
      rw [binadeUlp_of_ne_zero p ha.ne',
        show binadeExponent a + 1 - (p : ℤ) = (binadeExponent a - (p : ℤ)) + 1 by ring,
        zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
      ring
    linarith
  have hexp : binadeExponent b < binadeExponent a - (p : ℤ) :=
    (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hb_exp
  exact le_trans (by omega) (le_abs_self _)

/-- Number of most-significant bits of the smaller addend used when adding `a` and `b` in finite
IEEE-754 format `fmt` (`main.tex:130, 440`). -/
noncomputable def formatPreservedBits (fmt : BinaryFormat) (a b : ℝ) : ℕ :=
  if a = 0 ∨ b = 0 then fmt.precision
  else fmt.precision - (formatExponent fmt a - formatExponent fmt b).natAbs

/-- Definitional expansion of `formatPreservedBits`. -/
theorem formatPreservedBits_def (fmt : BinaryFormat) (a b : ℝ) :
    formatPreservedBits fmt a b =
      if a = 0 ∨ b = 0 then fmt.precision
      else fmt.precision - (formatExponent fmt a - formatExponent fmt b).natAbs := by rfl

@[simp, grind =] theorem formatPreservedBits_zero_left (fmt : BinaryFormat) (b : ℝ) :
    formatPreservedBits fmt 0 b = fmt.precision := by simp [formatPreservedBits_def]

@[simp, grind =] theorem formatPreservedBits_zero_right (fmt : BinaryFormat) (a : ℝ) :
    formatPreservedBits fmt a 0 = fmt.precision := by simp [formatPreservedBits_def]

/-- Symmetry of `formatPreservedBits`. -/
theorem formatPreservedBits_comm (fmt : BinaryFormat) (a b : ℝ) :
    formatPreservedBits fmt a b = formatPreservedBits fmt b a := by
  by_cases ha : a = 0 <;> by_cases hb : b = 0
  · simp [formatPreservedBits_def, ha, hb]
  · simp [formatPreservedBits_def, ha, hb]
  · simp [formatPreservedBits_def, ha, hb]
  · rw [formatPreservedBits_def, formatPreservedBits_def,
      ite_eq_right (not_or.mpr ⟨ha, hb⟩), ite_eq_right (not_or.mpr ⟨hb, ha⟩),
      ← Int.natAbs_neg (formatExponent fmt b - formatExponent fmt a), neg_sub]

/-- `formatPreservedBits fmt a b` never exceeds `fmt.precision`. -/
theorem formatPreservedBits_le (fmt : BinaryFormat) (a b : ℝ) :
    formatPreservedBits fmt a b ≤ fmt.precision := by
  rw [formatPreservedBits_def]
  split_ifs <;> omega

/-- Equivalence with `max(0, (p : ℤ) - |e_a - e_b|)` for nonzero `a, b`. -/
theorem formatPreservedBits_eq_toNat_max (fmt : BinaryFormat) {a b : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    (formatPreservedBits fmt a b : ℤ) =
      max 0 ((fmt.precision : ℤ) - |formatExponent fmt a - formatExponent fmt b|) := by
  rw [formatPreservedBits_def, ite_eq_right (not_or.mpr ⟨ha, hb⟩), Int.abs_eq_natAbs]
  rcases le_or_gt (formatExponent fmt a - formatExponent fmt b).natAbs fmt.precision
    with hle | hlt
  · rw [Int.ofNat_sub hle, max_eq_right (by omega)]
  · rw [Nat.sub_eq_zero_of_le hlt.le, Nat.cast_zero, max_eq_left (by omega)]

/-- Zero-preserved-bits characterization for nonzero `a, b` in `fmt`. -/
theorem formatPreservedBits_eq_zero_iff (fmt : BinaryFormat) {a b : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    formatPreservedBits fmt a b = 0 ↔
      (fmt.precision : ℤ) ≤ |formatExponent fmt a - formatExponent fmt b| := by
  rw [formatPreservedBits_def, ite_eq_right (not_or.mpr ⟨ha, hb⟩), Nat.sub_eq_zero_iff_le,
    ← Int.ofNat_le, ← Int.abs_eq_natAbs]

/-- In a finite format `fmt`, if `0 < a`, `0 < b` (`IsFiniteBinaryFloat fmt b`), and
`b < formatUlp fmt a / 2`, then the normalized preserved-bit count
`binadePreservedBits fmt.precision a b = 0`. -/
theorem binadePreservedBits_eq_zero_of_lt_half_ulp_format {fmt : BinaryFormat}
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hfb : IsFiniteBinaryFloat fmt b)
    (hlt : b < formatUlp fmt a / 2) :
    binadePreservedBits fmt.precision a b = 0 := by
  have hb_min : smallestSubnormal fmt ≤ b := by
    have := smallestSubnormal_le_abs_of_isFiniteBinaryFloat hfb hb.ne'
    rwa [abs_of_pos hb] at this
  by_cases ha_sub : |a| < smallestNormal fmt
  · exfalso
    rw [formatUlp_of_lt_smallestNormal ha.ne' ha_sub] at hlt
    linarith
  · rw [formatUlp_of_smallestNormal_le (not_lt.mp ha_sub)] at hlt
    exact binadePreservedBits_eq_zero_of_lt_half_ulp fmt.precision ha hb hlt

/-- Under clamped IEEE exponents (`formatExponent`), if `0 < a`, `smallestNormal fmt ≤ b`, and
`b < formatUlp fmt a / 2`, then `formatPreservedBits fmt a b = 0`. -/
theorem formatPreservedBits_eq_zero_of_lt_half_ulp {fmt : BinaryFormat}
    {a b : ℝ} (ha : 0 < a) (hb_norm : smallestNormal fmt ≤ b)
    (hlt : b < formatUlp fmt a / 2) :
    formatPreservedBits fmt a b = 0 := by
  have hb : 0 < b := lt_of_lt_of_le (smallestNormal_pos fmt) hb_norm
  have hb_sub : ¬ |b| < smallestNormal fmt := not_lt.mpr (by simpa [abs_of_pos hb] using hb_norm)
  have ha_sub : ¬ |a| < smallestNormal fmt := by
    intro hsub
    rw [formatUlp_of_lt_smallestNormal ha.ne' hsub] at hlt
    have := smallestSubnormal_le_smallestNormal fmt
    linarith
  rw [formatUlp_of_smallestNormal_le (not_lt.mp ha_sub)] at hlt
  rw [formatPreservedBits_eq_zero_iff fmt ha.ne' hb.ne',
    formatExponent_of_smallestNormal_le (not_lt.mp ha_sub),
    formatExponent_of_smallestNormal_le (not_lt.mp hb_sub)]
  exact (binadePreservedBits_eq_zero_iff fmt.precision ha.ne' hb.ne').mp
    (binadePreservedBits_eq_zero_of_lt_half_ulp fmt.precision ha hb hlt)

/-- Under clamped IEEE exponents (`formatExponent`), if `fmt.minNormalExponent + fmt.precision ≤
formatExponent fmt a` and `0 < b < formatUlp fmt a / 2`, then `formatPreservedBits fmt a b = 0`
even when `b` is subnormal. -/
theorem formatPreservedBits_eq_zero_of_exp_ge_lt_half_ulp {fmt : BinaryFormat}
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ha_exp : fmt.minNormalExponent + (fmt.precision : ℤ) ≤ formatExponent fmt a)
    (hlt : b < formatUlp fmt a / 2) :
    formatPreservedBits fmt a b = 0 := by
  rw [formatPreservedBits_eq_zero_iff fmt ha.ne' hb.ne']
  by_cases hb_sub : |b| < smallestNormal fmt
  · rw [formatExponent_of_lt_smallestNormal hb_sub]
    exact le_trans (by omega) (le_abs_self _)
  · have ha_norm : smallestNormal fmt ≤ |a| := by
      by_contra hlt_a
      rw [formatExponent_of_lt_smallestNormal (not_le.mp hlt_a)] at ha_exp
      have h1 : 1 ≤ fmt.precision := fmt.one_le_precision
      omega
    rw [formatUlp_of_smallestNormal_le ha_norm] at hlt
    rw [formatExponent_of_smallestNormal_le ha_norm,
      formatExponent_of_smallestNormal_le (not_lt.mp hb_sub)]
    exact (binadePreservedBits_eq_zero_iff fmt.precision ha.ne' hb.ne').mp
      (binadePreservedBits_eq_zero_of_lt_half_ulp fmt.precision ha hb hlt)

end PreservedBits

/-! ### Recursive summation and stagnation definitions (`main.tex:135, 141-152, 179-180, 277`) -/

section Stagnation

/-- Auxiliary recursion computing the `k`-th prefix sum `\widehat{s}_{k+1}` (`0`-indexed) of
`x : Fin n → ℝ` under rounding `rnd`, with `\widehat{s}_1 = x_0` and
`\widehat{s}_{k+1} = rnd(\widehat{s}_k + x_k)`. -/
noncomputable def recursiveSumAux (rnd : ℝ → ℝ) {n : ℕ} (x : Fin n → ℝ) : ℕ → ℝ
  | 0 => if h : 0 < n then x ⟨0, h⟩ else 0
  | k + 1 => if h : k + 1 < n then rnd (recursiveSumAux rnd x k + x ⟨k + 1, h⟩) else
      recursiveSumAux rnd x k

/-- Definitional base equation for `recursiveSumAux`. -/
@[simp, grind =] theorem recursiveSumAux_zero (rnd : ℝ → ℝ) {n : ℕ} (x : Fin n → ℝ) :
    recursiveSumAux rnd x 0 = if h : 0 < n then x ⟨0, h⟩ else 0 := by rfl

/-- Definitional step equation for `recursiveSumAux`. -/
@[simp, grind =] theorem recursiveSumAux_succ (rnd : ℝ → ℝ) {n : ℕ} (x : Fin n → ℝ) (k : ℕ) :
    recursiveSumAux rnd x (k + 1) =
      if h : k + 1 < n then rnd (recursiveSumAux rnd x k + x ⟨k + 1, h⟩)
      else recursiveSumAux rnd x k := by rfl

/-- Sequence of partial recursive sums `\widehat{s}_1, \dots, \widehat{s}_n` (`Fin n`). -/
noncomputable def recursiveSumSeq (rnd : ℝ → ℝ) {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  recursiveSumAux rnd x i.1

/-- Definitional expansion of `recursiveSumSeq`. -/
theorem recursiveSumSeq_def (rnd : ℝ → ℝ) {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    recursiveSumSeq rnd x i = recursiveSumAux rnd x i.1 := by rfl

@[simp, grind =] theorem recursiveSumSeq_zero (rnd : ℝ → ℝ) {n : ℕ} (hn : 0 < n)
    (x : Fin n → ℝ) :
    recursiveSumSeq rnd x ⟨0, hn⟩ = x ⟨0, hn⟩ := by
  simp [recursiveSumSeq_def, hn]

/-- Total recursive sum `\widehat{s}_n` of `x : Fin n → ℝ` (`0` when `n = 0`). -/
noncomputable def recursiveSum (rnd : ℝ → ℝ) {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  if 0 < n then recursiveSumAux rnd x (n - 1) else 0

/-- Definitional expansion of `recursiveSum`. -/
theorem recursiveSum_def (rnd : ℝ → ℝ) {n : ℕ} (x : Fin n → ℝ) :
    recursiveSum rnd x = if 0 < n then recursiveSumAux rnd x (n - 1) else 0 := by rfl

/-- Nonnegativity of `recursiveSumAux` when `rnd` is monotone, fixes `0`, and `x ≥ 0`. -/
theorem recursiveSumAux_nonneg {rnd : ℝ → ℝ} (hrnd : Monotone rnd) (hr0 : rnd 0 = 0)
    {n : ℕ} (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) (k : ℕ) :
    0 ≤ recursiveSumAux rnd x k := by
  induction k with
  | zero =>
    rw [recursiveSumAux_zero]
    split_ifs
    · exact hx _
    · exact le_rfl
  | succ k ih =>
    rw [recursiveSumAux_succ]
    split_ifs with h
    · calc (0 : ℝ) = rnd 0 := hr0.symm
        _ ≤ rnd (recursiveSumAux rnd x k + x ⟨k + 1, h⟩) := hrnd (add_nonneg ih (hx _))
    · exact ih

/-- Monotonicity of `recursiveSumAux` in step index when `rnd` is monotone, fixes `x`, and `x ≥ 0`.
-/
theorem recursiveSumAux_mono {rnd : ℝ → ℝ} (hrnd : Monotone rnd)
    {n : ℕ} (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) (hfix : ∀ k, rnd (recursiveSumAux rnd x k) =
      recursiveSumAux rnd x k) :
    Monotone (recursiveSumAux rnd x) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  rw [recursiveSumAux_succ]
  split_ifs with h
  · calc recursiveSumAux rnd x k = rnd (recursiveSumAux rnd x k) := (hfix k).symm
      _ ≤ rnd (recursiveSumAux rnd x k + x ⟨k + 1, h⟩) := hrnd (le_add_of_nonneg_right (hx _))
  · exact le_rfl

/-- `recursiveSumAux (rnBinade p)` stays on the binary precision-`p` grid whenever inputs do. -/
theorem isBinaryFloat_recursiveSumAux {p : ℕ} (hp : 1 ≤ p) {n : ℕ} (x : Fin n → ℝ)
    (hx : ∀ i, IsBinaryFloat p (x i)) (k : ℕ) :
    IsBinaryFloat p (recursiveSumAux (rnBinade p) x k) := by
  induction k with
  | zero =>
    rw [recursiveSumAux_zero]
    split_ifs
    · exact hx _
    · exact isBinaryFloat_zero p
  | succ k ih =>
    rw [recursiveSumAux_succ]
    split_ifs
    · exact isBinaryFloat_rnBinade hp _
    · exact ih

/-- Single-step total absorption predicate (`def:tot-stagn`, `main.tex:145-148`) at addition
step `i : Fin (n - 1)` (`s_i + x_{i+1}`): `u_i = 0` and `fl(s_i + x_{i+1}) ∈ {s_i, x_{i+1}}`. -/
def IsTotalAbsorptionStep (rnd : ℝ → ℝ) (ubits : ℝ → ℝ → ℕ) {n : ℕ} (x : Fin n → ℝ)
    (i : Fin (n - 1)) : Prop :=
  let acc := recursiveSumAux rnd x i.1
  let addend := x ⟨i.1 + 1, by omega⟩
  let res := rnd (acc + addend)
  ubits acc addend = 0 ∧ (res = acc ∨ res = addend)

/-- Definitional expansion of `IsTotalAbsorptionStep`. -/
theorem isTotalAbsorptionStep_iff (rnd : ℝ → ℝ) (ubits : ℝ → ℝ → ℕ) {n : ℕ} (x : Fin n → ℝ)
    (i : Fin (n - 1)) :
    IsTotalAbsorptionStep rnd ubits x i ↔
      ubits (recursiveSumAux rnd x i.1) (x ⟨i.1 + 1, by omega⟩) = 0 ∧
        (rnd (recursiveSumAux rnd x i.1 + x ⟨i.1 + 1, by omega⟩) =
            recursiveSumAux rnd x i.1 ∨
          rnd (recursiveSumAux rnd x i.1 + x ⟨i.1 + 1, by omega⟩) =
            x ⟨i.1 + 1, by omega⟩) := by
  rfl

/-- Single-step near-total absorption predicate (`main.tex:150-152`) at addition step
`i : Fin (n - 1)`: `u_i = 0` and `fl(s_i + x_{i+1}) ∉ {s_i, x_{i+1}}`. -/
def IsNearTotalAbsorptionStep (rnd : ℝ → ℝ) (ubits : ℝ → ℝ → ℕ) {n : ℕ} (x : Fin n → ℝ)
    (i : Fin (n - 1)) : Prop :=
  let acc := recursiveSumAux rnd x i.1
  let addend := x ⟨i.1 + 1, by omega⟩
  let res := rnd (acc + addend)
  ubits acc addend = 0 ∧ res ≠ acc ∧ res ≠ addend

/-- Definitional expansion of `IsNearTotalAbsorptionStep`. -/
theorem isNearTotalAbsorptionStep_iff (rnd : ℝ → ℝ) (ubits : ℝ → ℝ → ℕ) {n : ℕ} (x : Fin n → ℝ)
    (i : Fin (n - 1)) :
    IsNearTotalAbsorptionStep rnd ubits x i ↔
      ubits (recursiveSumAux rnd x i.1) (x ⟨i.1 + 1, by omega⟩) = 0 ∧
        rnd (recursiveSumAux rnd x i.1 + x ⟨i.1 + 1, by omega⟩) ≠
          recursiveSumAux rnd x i.1 ∧
        rnd (recursiveSumAux rnd x i.1 + x ⟨i.1 + 1, by omega⟩) ≠
          x ⟨i.1 + 1, by omega⟩ := by
  rfl

/-- Single-step partial absorption predicate (`main.tex:141-143`) with threshold `t` at addition
step `i : Fin (n - 1)`: `0 < u_i ≤ t`. -/
def IsPartialAbsorptionStep (rnd : ℝ → ℝ) (ubits : ℝ → ℝ → ℕ) (t : ℕ) {n : ℕ} (x : Fin n → ℝ)
    (i : Fin (n - 1)) : Prop :=
  let acc := recursiveSumAux rnd x i.1
  let addend := x ⟨i.1 + 1, by omega⟩
  0 < ubits acc addend ∧ ubits acc addend ≤ t

/-- Definitional expansion of `IsPartialAbsorptionStep`. -/
theorem isPartialAbsorptionStep_iff (rnd : ℝ → ℝ) (ubits : ℝ → ℝ → ℕ) (t : ℕ) {n : ℕ}
    (x : Fin n → ℝ) (i : Fin (n - 1)) :
    IsPartialAbsorptionStep rnd ubits t x i ↔
      0 < ubits (recursiveSumAux rnd x i.1) (x ⟨i.1 + 1, by omega⟩) ∧
        ubits (recursiveSumAux rnd x i.1) (x ⟨i.1 + 1, by omega⟩) ≤ t := by
  rfl

/-- Total stagnation length `M`: number of total absorption steps in the recursive summation of
`x : Fin n → ℝ` (`main.tex:145-148, 277-278`). -/
noncomputable def totalStagnationCount (rnd : ℝ → ℝ) (ubits : ℝ → ℝ → ℕ) {n : ℕ}
    (x : Fin n → ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter fun i : Fin (n - 1) ↦ IsTotalAbsorptionStep rnd ubits x i).card

/-- Near-total stagnation length: number of near-total absorption steps (`main.tex:150-152`). -/
noncomputable def nearTotalStagnationCount (rnd : ℝ → ℝ) (ubits : ℝ → ℝ → ℕ) {n : ℕ}
    (x : Fin n → ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter fun i : Fin (n - 1) ↦ IsNearTotalAbsorptionStep rnd ubits x i).card

/-- Partial stagnation length with threshold `t`: number of partial absorption steps
(`main.tex:141-143`). -/
noncomputable def partialStagnationCount (rnd : ℝ → ℝ) (ubits : ℝ → ℝ → ℕ) (t : ℕ) {n : ℕ}
    (x : Fin n → ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter fun i : Fin (n - 1) ↦ IsPartialAbsorptionStep rnd ubits t x i).card

/-- Total stagnation occurs over the `n - 1` addition operations (`0 < M ≤ n - 1` steps satisfy
`IsTotalAbsorptionStep`, `\label{def:tot-stagn}`, `main.tex:145-148`). -/
def HasTotalStagnation (rnd : ℝ → ℝ) (ubits : ℝ → ℝ → ℕ) {n : ℕ} (x : Fin n → ℝ) : Prop :=
  0 < totalStagnationCount rnd ubits x

/-- Exact-length total stagnation (`M` total absorptions with `0 < M ≤ n - 1`, `main.tex:277`). -/
def HasTotalStagnationOfLength (rnd : ℝ → ℝ) (ubits : ℝ → ℝ → ℕ) {n : ℕ} (x : Fin n → ℝ)
    (M : ℕ) : Prop :=
  0 < M ∧ M ≤ n - 1 ∧ totalStagnationCount rnd ubits x = M

/-- Near-total stagnation occurs over the `n - 1` additions (`main.tex:150-152`). -/
def HasNearTotalStagnation (rnd : ℝ → ℝ) (ubits : ℝ → ℝ → ℕ) {n : ℕ} (x : Fin n → ℝ) : Prop :=
  0 < nearTotalStagnationCount rnd ubits x

/-- Partial stagnation with threshold `0 < t ≤ p` occurs over the `n - 1` additions
(`main.tex:141-143`). -/
def HasPartialStagnation (rnd : ℝ → ℝ) (ubits : ℝ → ℝ → ℕ) (t : ℕ) {n : ℕ}
    (x : Fin n → ℝ) : Prop :=
  0 < partialStagnationCount rnd ubits t x

/-- Definitional characterization of `HasTotalStagnation`. -/
theorem hasTotalStagnation_iff (rnd : ℝ → ℝ) (ubits : ℝ → ℝ → ℕ) {n : ℕ} (x : Fin n → ℝ) :
    HasTotalStagnation rnd ubits x ↔ 0 < totalStagnationCount rnd ubits x := by rfl

/-- Definitional characterization of `HasTotalStagnationOfLength`. -/
theorem hasTotalStagnationOfLength_iff (rnd : ℝ → ℝ) (ubits : ℝ → ℝ → ℕ) {n : ℕ}
    (x : Fin n → ℝ) (M : ℕ) :
    HasTotalStagnationOfLength rnd ubits x M ↔
      0 < M ∧ M ≤ n - 1 ∧ totalStagnationCount rnd ubits x = M := by rfl

/-- Definitional characterization of `HasNearTotalStagnation`. -/
theorem hasNearTotalStagnation_iff (rnd : ℝ → ℝ) (ubits : ℝ → ℝ → ℕ) {n : ℕ} (x : Fin n → ℝ) :
    HasNearTotalStagnation rnd ubits x ↔ 0 < nearTotalStagnationCount rnd ubits x := by rfl

/-- Definitional characterization of `HasPartialStagnation`. -/
theorem hasPartialStagnation_iff (rnd : ℝ → ℝ) (ubits : ℝ → ℝ → ℕ) (t : ℕ) {n : ℕ}
    (x : Fin n → ℝ) :
    HasPartialStagnation rnd ubits t x ↔ 0 < partialStagnationCount rnd ubits t x := by rfl

/-- Characterization of `HasTotalStagnation`: at least one addition step is a total absorption. -/
theorem hasTotalStagnation_iff_exists (rnd : ℝ → ℝ) (ubits : ℝ → ℝ → ℕ) {n : ℕ}
    (x : Fin n → ℝ) :
    HasTotalStagnation rnd ubits x ↔ ∃ i : Fin (n - 1), IsTotalAbsorptionStep rnd ubits x i := by
  classical
  simp [HasTotalStagnation, totalStagnationCount, Finset.card_pos, Finset.Nonempty]

/-- Equivalence between `HasTotalStagnation` and existence of an exact length `0 < M ≤ n - 1`. -/
theorem hasTotalStagnation_iff_exists_length (rnd : ℝ → ℝ) (ubits : ℝ → ℝ → ℕ) {n : ℕ}
    (x : Fin n → ℝ) :
    HasTotalStagnation rnd ubits x ↔ ∃ M, HasTotalStagnationOfLength rnd ubits x M := by
  classical
  constructor
  · intro h
    refine ⟨totalStagnationCount rnd ubits x, h, ?_, rfl⟩
    simpa [totalStagnationCount] using
      (Finset.card_filter_le (Finset.univ : Finset (Fin (n - 1)))
        (fun i ↦ IsTotalAbsorptionStep rnd ubits x i))
  · rintro ⟨M, hM, _, heq⟩
    rw [HasTotalStagnation, heq]
    exact hM

/-- Equivalence between `HasNearTotalStagnation` and existence of a near-total absorption step. -/
theorem hasNearTotalStagnation_iff_exists (rnd : ℝ → ℝ) (ubits : ℝ → ℝ → ℕ) {n : ℕ}
    (x : Fin n → ℝ) :
    HasNearTotalStagnation rnd ubits x ↔
      ∃ i : Fin (n - 1), IsNearTotalAbsorptionStep rnd ubits x i := by
  classical
  simp [HasNearTotalStagnation, nearTotalStagnationCount, Finset.card_pos, Finset.Nonempty]

/-- Equivalence between `HasPartialStagnation` and existence of a partial absorption step. -/
theorem hasPartialStagnation_iff_exists (rnd : ℝ → ℝ) (ubits : ℝ → ℝ → ℕ) (t : ℕ) {n : ℕ}
    (x : Fin n → ℝ) :
    HasPartialStagnation rnd ubits t x ↔
      ∃ i : Fin (n - 1), IsPartialAbsorptionStep rnd ubits t x i := by
  classical
  simp [HasPartialStagnation, partialStagnationCount, Finset.card_pos, Finset.Nonempty]

/-- `totalStagnationCount` equals the cardinality of the filtered step set on any decidable
instance. -/
theorem totalStagnationCount_eq_card (rnd : ℝ → ℝ) (ubits : ℝ → ℝ → ℕ) {n : ℕ} (x : Fin n → ℝ)
    [DecidablePred (IsTotalAbsorptionStep rnd ubits x)] :
    totalStagnationCount rnd ubits x =
      (Finset.univ.filter fun i : Fin (n - 1) ↦ IsTotalAbsorptionStep rnd ubits x i).card := by
  simp only [totalStagnationCount]
  congr 1
  ext i
  simp

/-- `nearTotalStagnationCount` equals the cardinality of the filtered step set on any decidable
instance. -/
theorem nearTotalStagnationCount_eq_card (rnd : ℝ → ℝ) (ubits : ℝ → ℝ → ℕ) {n : ℕ} (x : Fin n → ℝ)
    [DecidablePred (IsNearTotalAbsorptionStep rnd ubits x)] :
    nearTotalStagnationCount rnd ubits x =
      (Finset.univ.filter fun i : Fin (n - 1) ↦ IsNearTotalAbsorptionStep rnd ubits x i).card := by
  simp only [nearTotalStagnationCount]
  congr 1
  ext i
  simp

/-- `partialStagnationCount` equals the cardinality of the filtered step set on any decidable
instance. -/
theorem partialStagnationCount_eq_card (rnd : ℝ → ℝ) (ubits : ℝ → ℝ → ℕ) (t : ℕ) {n : ℕ}
    (x : Fin n → ℝ) [DecidablePred (IsPartialAbsorptionStep rnd ubits t x)] :
    partialStagnationCount rnd ubits t x =
      (Finset.univ.filter fun i : Fin (n - 1) ↦ IsPartialAbsorptionStep rnd ubits t x i).card := by
  simp only [partialStagnationCount]
  congr 1
  ext i
  simp

/-- Average level of stagnation `(\sum_{i=1}^{n-1} u_i) / (n - 1)` (`main.tex:179-180`; returns `0`
when `n ≤ 1`). -/
noncomputable def avgStagnationLevel (rnd : ℝ → ℝ) (ubits : ℝ → ℝ → ℕ) {n : ℕ}
    (x : Fin n → ℝ) : ℝ :=
  if n ≤ 1 then 0
  else (∑ i : Fin (n - 1), (ubits (recursiveSumAux rnd x i.1) (x ⟨i.1 + 1, by omega⟩) : ℝ)) /
    ((n - 1 : ℕ) : ℝ)

/-- Definitional expansion of `avgStagnationLevel`. -/
theorem avgStagnationLevel_def (rnd : ℝ → ℝ) (ubits : ℝ → ℝ → ℕ) {n : ℕ} (x : Fin n → ℝ) :
    avgStagnationLevel rnd ubits x =
      if n ≤ 1 then 0
      else
        (∑ i : Fin (n - 1),
          (ubits (recursiveSumAux rnd x i.1) (x ⟨i.1 + 1, by omega⟩) : ℝ)) /
          ((n - 1 : ℕ) : ℝ) := by rfl

/-- `avgStagnationLevel` lies in `[0, p]` whenever `ubits a b ≤ p`. -/
theorem avgStagnationLevel_nonneg_and_le (rnd : ℝ → ℝ) (ubits : ℝ → ℝ → ℕ) {p : ℕ}
    (hub : ∀ a b, ubits a b ≤ p) {n : ℕ} (x : Fin n → ℝ) :
    0 ≤ avgStagnationLevel rnd ubits x ∧ avgStagnationLevel rnd ubits x ≤ p := by
  rw [avgStagnationLevel_def]
  split_ifs with hn
  · exact ⟨le_rfl, Nat.cast_nonneg p⟩
  · have hpos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < n - 1)
    have hsum_nn : 0 ≤ ∑ i : Fin (n - 1),
        (ubits (recursiveSumAux rnd x i.1) (x ⟨i.1 + 1, by omega⟩) : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    have hsum_le : ∑ i : Fin (n - 1),
        (ubits (recursiveSumAux rnd x i.1) (x ⟨i.1 + 1, by omega⟩) : ℝ) ≤
        ((n - 1 : ℕ) : ℝ) * (p : ℝ) := by
      calc ∑ i : Fin (n - 1),
            (ubits (recursiveSumAux rnd x i.1) (x ⟨i.1 + 1, by omega⟩) : ℝ)
          ≤ ∑ _i : Fin (n - 1), (p : ℝ) :=
            Finset.sum_le_sum fun i _ ↦ by exact_mod_cast hub _ _
        _ = ((n - 1 : ℕ) : ℝ) * (p : ℝ) := by simp
    exact ⟨div_nonneg hsum_nn hpos.le, (div_le_iff₀ hpos).mpr (by linarith)⟩

/-- Signed indicator of the absorbed operand (`acc + addend - rnd (acc + addend)`) at step
`i : Fin (n - 1)`: `1` when positive, `-1` when negative, and `0` when not a total absorption
(or when the absorbed quantity is `0`). -/
noncomputable def sameSignAbsorbSign (rnd : ℝ → ℝ) (ubits : ℝ → ℝ → ℕ) {n : ℕ}
    (x : Fin n → ℝ) (i : Fin (n - 1)) : ℤ := by
  classical
  let acc := recursiveSumAux rnd x i.1
  let addend := x ⟨i.1 + 1, by omega⟩
  let absorbed := acc + addend - rnd (acc + addend)
  exact if IsTotalAbsorptionStep rnd ubits x i then
    if 0 < absorbed then 1 else if absorbed < 0 then -1 else 0
  else 0

/-- `sameSignAbsorbSign` is `0` when step `i` is not a total absorption step. -/
theorem sameSignAbsorbSign_eq_zero_of_not {rnd : ℝ → ℝ} {ubits : ℝ → ℝ → ℕ} {n : ℕ}
    {x : Fin n → ℝ} {i : Fin (n - 1)} (h : ¬ IsTotalAbsorptionStep rnd ubits x i) :
    sameSignAbsorbSign rnd ubits x i = 0 := by
  classical
  simp [sameSignAbsorbSign, h]

/-- `sameSignAbsorbSign` is `1` when step `i` is a total absorption with positive absorbed operand
`acc + addend - rnd (acc + addend) > 0`. -/
theorem sameSignAbsorbSign_eq_one {rnd : ℝ → ℝ} {ubits : ℝ → ℝ → ℕ} {n : ℕ}
    {x : Fin n → ℝ} {i : Fin (n - 1)} (h : IsTotalAbsorptionStep rnd ubits x i)
    (hpos : 0 < recursiveSumAux rnd x i.1 + x ⟨i.1 + 1, by omega⟩ -
      rnd (recursiveSumAux rnd x i.1 + x ⟨i.1 + 1, by omega⟩)) :
    sameSignAbsorbSign rnd ubits x i = 1 := by
  classical
  simp [sameSignAbsorbSign, h, hpos]

/-- `sameSignAbsorbSign` is `-1` when step `i` is a total absorption with negative absorbed
operand `acc + addend - rnd (acc + addend) < 0`. -/
theorem sameSignAbsorbSign_eq_neg_one {rnd : ℝ → ℝ} {ubits : ℝ → ℝ → ℕ} {n : ℕ}
    {x : Fin n → ℝ} {i : Fin (n - 1)} (h : IsTotalAbsorptionStep rnd ubits x i)
    (hneg : recursiveSumAux rnd x i.1 + x ⟨i.1 + 1, by omega⟩ -
      rnd (recursiveSumAux rnd x i.1 + x ⟨i.1 + 1, by omega⟩) < 0) :
    sameSignAbsorbSign rnd ubits x i = -1 := by
  classical
  simp [sameSignAbsorbSign, h, not_lt.mpr hneg.le, hneg]

/-- Nonzero `sameSignAbsorbSign` implies `IsTotalAbsorptionStep`. -/
theorem isTotalAbsorptionStep_of_sameSignAbsorbSign_ne_zero {rnd : ℝ → ℝ} {ubits : ℝ → ℝ → ℕ}
    {n : ℕ} {x : Fin n → ℝ} {i : Fin (n - 1)} (h : sameSignAbsorbSign rnd ubits x i ≠ 0) :
    IsTotalAbsorptionStep rnd ubits x i := by
  by_contra hnot
  exact h (sameSignAbsorbSign_eq_zero_of_not hnot)

/-- Auxiliary state machine `(currentRun, bestRun)` tracking the longest consecutive run of equal
nonzero integers in `s 0, ..., s (k - 1)`. -/
def longestRunAux (s : ℕ → ℤ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | k + 1 =>
    let (cur, best) := longestRunAux s k
    if s k = 0 then (0, best)
    else
      let cur' := if k = 0 ∨ s (k - 1) = s k then cur + 1 else 1
      (cur', max best cur')

/-- Base equation for `longestRunAux`. -/
@[simp, grind =] theorem longestRunAux_zero (s : ℕ → ℤ) : longestRunAux s 0 = (0, 0) := by rfl

/-- Step equation for `longestRunAux`. -/
@[simp, grind =] theorem longestRunAux_succ (s : ℕ → ℤ) (k : ℕ) :
    longestRunAux s (k + 1) =
      let (cur, best) := longestRunAux s k
      if s k = 0 then (0, best)
      else
        let cur' := if k = 0 ∨ s (k - 1) = s k then cur + 1 else 1
        (cur', max best cur') := by rfl

/-- Longest consecutive sequence of total absorptions of the same sign (`main.tex:1479-1481`),
resetting whenever an addition is not a total absorption or changes the absorbed sign. -/
noncomputable def longestSameSignStagnation (rnd : ℝ → ℝ) (ubits : ℝ → ℝ → ℕ) {n : ℕ}
    (x : Fin n → ℝ) : ℕ :=
  (longestRunAux (fun k ↦ if hk : k < n - 1 then sameSignAbsorbSign rnd ubits x ⟨k, hk⟩ else 0)
    (n - 1)).2

/-- Definitional expansion of `longestSameSignStagnation`. -/
theorem longestSameSignStagnation_def (rnd : ℝ → ℝ) (ubits : ℝ → ℝ → ℕ) {n : ℕ}
    (x : Fin n → ℝ) :
    longestSameSignStagnation rnd ubits x =
      (longestRunAux
        (fun k ↦ if hk : k < n - 1 then sameSignAbsorbSign rnd ubits x ⟨k, hk⟩ else 0)
        (n - 1)).2 := by rfl

/-- On a single addition step `i`, total, near-total, and partial absorption are pairwise disjoint
(`main.tex:141-152`). -/
theorem absorption_step_pairwise_disjoint (rnd : ℝ → ℝ) (ubits : ℝ → ℝ → ℕ) (t : ℕ)
    {n : ℕ} (x : Fin n → ℝ) (i : Fin (n - 1)) :
    ¬ (IsTotalAbsorptionStep rnd ubits x i ∧ IsNearTotalAbsorptionStep rnd ubits x i) ∧
    ¬ (IsTotalAbsorptionStep rnd ubits x i ∧ IsPartialAbsorptionStep rnd ubits t x i) ∧
    ¬ (IsNearTotalAbsorptionStep rnd ubits x i ∧ IsPartialAbsorptionStep rnd ubits t x i) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨⟨_, h1⟩, ⟨_, h2a, h2b⟩⟩
    rcases h1 with h | h <;> contradiction
  · rintro ⟨⟨h0, _⟩, ⟨hpos, _⟩⟩
    omega
  · rintro ⟨⟨h0, _⟩, ⟨hpos, _⟩⟩
    omega

end Stagnation

/-! ### Absorption under half ULP and sanity witnesses (`main.tex:177`) -/

section AbsorptionAndWitnesses

/-- Same-sign total absorption (`main.tex:177`): when adding `x > 0` and
`0 < y < formatUlp fmt x / 2` in finite IEEE-754 format `fmt`, normalized preserved bits vanish
(`binadePreservedBits fmt.precision x y = 0`) and `formatRound fmt (x + y) = x`. -/
theorem totalAbsorption_of_lt_half_ulp {fmt : BinaryFormat}
    {x y : ℝ} (hx : IsFiniteBinaryFloat fmt x) (hy : IsFiniteBinaryFloat fmt y)
    (hx0 : 0 < x) (hy0 : 0 < y) (hlt : y < formatUlp fmt x / 2) :
    binadePreservedBits fmt.precision x y = 0 ∧ formatRound fmt (x + y) = x :=
  ⟨binadePreservedBits_eq_zero_of_lt_half_ulp_format hx0 hy0 hy hlt,
   formatRound_add_eq_self_of_lt_half_ulp hx hx0 hy0.le hlt⟩

/-- Under clamped IEEE subnormal exponents (`formatExponent`), total absorption below half ULP also
gives `formatPreservedBits fmt x y = 0` when `y` is normal (`smallestNormal fmt ≤ y`). -/
theorem totalAbsorption_formatPreservedBits_of_lt_half_ulp {fmt : BinaryFormat}
    {x y : ℝ} (hx : IsFiniteBinaryFloat fmt x)
    (hx0 : 0 < x) (hy_norm : smallestNormal fmt ≤ y) (hlt : y < formatUlp fmt x / 2) :
    formatPreservedBits fmt x y = 0 ∧ formatRound fmt (x + y) = x :=
  ⟨formatPreservedBits_eq_zero_of_lt_half_ulp hx0 hy_norm hlt,
   formatRound_add_eq_self_of_lt_half_ulp hx hx0
     (le_trans (smallestNormal_pos fmt).le hy_norm) hlt⟩

/-- Witness showing that under clamped subnormal exponents (`formatExponent`), `0 < y < ulp(x)/2`
and `formatRound (x + y) = x` can occur while `formatPreservedBits > 0`: in `binary32` with
`x = 2^(-124)` and `y = 2^(-149)` (smallest subnormal), `formatPreservedBits = 22` even though
`binadePreservedBits = 0` and `formatRound (x + y) = x`. -/
theorem exists_formatPreservedBits_pos_of_lt_half_ulp :
    ∃ x y : ℝ, IsFiniteBinaryFloat binary32Format x ∧ IsFiniteBinaryFloat binary32Format y ∧
      0 < x ∧ 0 < y ∧ y < formatUlp binary32Format x / 2 ∧
      formatRound binary32Format (x + y) = x ∧
      binadePreservedBits binary32Format.precision x y = 0 ∧
      0 < formatPreservedBits binary32Format x y := by
  let x : ℝ := (2 : ℝ) ^ (-124 : ℤ)
  let y : ℝ := smallestSubnormal binary32Format
  have hx : IsFiniteBinaryFloat binary32Format x := by
    refine Or.inr (Or.inl ⟨-124, (2 ^ 23 : ℤ), ?_, ?_, ?_, ?_, ?_⟩)
    · rw [binary32Format_def, BinaryFormat.minNormalExponent_def]; norm_num
    · rw [binary32Format_def, BinaryFormat.maxNormalExponent_def]; norm_num
    · rw [binary32Format_def]; norm_num
    · rw [binary32Format_def]; norm_num
    · rw [binary32Format_def]; norm_num [x]
  have hy : IsFiniteBinaryFloat binary32Format y :=
    isFiniteBinaryFloat_smallestSubnormal (by rw [binary32Format_def]; norm_num)
  have hx_norm : smallestNormal binary32Format ≤ |x| := by
    rw [smallestNormal_def, binary32Format_def, BinaryFormat.minNormalExponent_def,
      abs_of_pos (by positivity : 0 < x)]
    norm_num [x]
  have hy_sub : |y| < smallestNormal binary32Format := by
    rw [abs_of_pos (smallestSubnormal_pos _), smallestSubnormal_def, smallestNormal_def,
      binary32Format_def, BinaryFormat.minNormalExponent_def]
    norm_num [y]
  have hlt : y < formatUlp binary32Format x / 2 := by
    rw [formatUlp_of_smallestNormal_le hx_norm, binadeUlp_of_ne_zero _ (by positivity),
      show binadeExponent x = -124 from binadeExponent_zpow_two (-124),
      binary32Format_params.1]
    dsimp [y]
    rw [smallestSubnormal_def, binary32Format_def, BinaryFormat.minNormalExponent_def]
    norm_num
  have hrnd : formatRound binary32Format (x + y) = x :=
    formatRound_add_eq_self_of_lt_half_ulp hx (by positivity)
      (smallestSubnormal_pos _).le hlt
  have hbin : binadePreservedBits binary32Format.precision x y = 0 :=
    binadePreservedBits_eq_zero_of_lt_half_ulp_format (by positivity)
      (smallestSubnormal_pos _) hy hlt
  have hfmt : 0 < formatPreservedBits binary32Format x y := by
    rw [formatPreservedBits_def, ite_eq_right (by
      push Not; exact ⟨(by positivity : 0 < x).ne', (smallestSubnormal_pos _).ne'⟩),
      formatExponent_of_smallestNormal_le hx_norm, formatExponent_of_lt_smallestNormal hy_sub,
      show binadeExponent x = -124 from binadeExponent_zpow_two (-124),
      binary32Format_params.1, binary32Format_params.2.2.1]
    norm_num
  exact ⟨x, y, hx, hy, by positivity, smallestSubnormal_pos _, hlt, hrnd, hbin, hfmt⟩

/-- Same-sign total absorption on the unbounded precision-`p` grid (`1 ≤ p`): if `x > 0`, `y > 0`,
and `y < binadeUlp p x / 2`, then `binadePreservedBits p x y = 0` and `rnBinade p (x + y) = x`. -/
theorem totalAbsorption_binade_of_lt_half_ulp {p : ℕ} (hp : 1 ≤ p)
    {x y : ℝ} (hx : IsBinaryFloat p x) (hx0 : 0 < x) (hy0 : 0 < y)
    (hlt : y < binadeUlp p x / 2) :
    binadePreservedBits p x y = 0 ∧ rnBinade p (x + y) = x :=
  ⟨binadePreservedBits_eq_zero_of_lt_half_ulp p hx0 hy0 hlt,
   rnBinade_add_eq_self_of_lt_half_ulp hp hx hx0 hy0.le hlt⟩

/-- Erratum witness for `main.tex:177`: when `x = 1 = 2^0` and `y = -3/32` have opposite signs in
precision `p = 3` (where `|x| > |y|` and `|y| < ulp(x)/2 = 1/8`), `rnBinade 3 (x + y) = 7/8 ≠ x`. -/
theorem exists_not_totalAbsorption_neg_power_of_two :
    ∃ (p : ℕ) (x y : ℝ), 1 ≤ p ∧ IsBinaryFloat p x ∧ IsBinaryFloat p y ∧
      |y| < |x| ∧ |y| < binadeUlp p x / 2 ∧ rnBinade p (x + y) ≠ x := by
  refine ⟨3, 1, -(3 / 32 : ℝ), by omega, isBinaryFloat_one (by omega), ?_,
    by norm_num, ?_, ?_⟩
  · refine (isBinaryFloat_iff 3 _).mpr (Or.inr ⟨(-4 : ℤ), (-6 : ℤ), by norm_num, by norm_num,
      by norm_num⟩)
  · rw [binadeUlp_one, machineEps_def]; norm_num
  · have hsum : (1 : ℝ) + -(3 / 32 : ℝ) = 29 / 32 := by norm_num
    have hexp : binadeExponent (29 / 32 : ℝ) = -1 := by
      rw [binadeExponent_eq_iff (by norm_num)]; norm_num
    have hu : binadeUlp 3 (29 / 32 : ℝ) = 1 / 8 := by
      rw [binadeUlp_of_ne_zero 3 (by norm_num), hexp]; norm_num
    have hr : roundEven ((29 / 32 : ℝ) / (1 / 8)) = 7 := by
      apply roundEven_eq_of_abs_sub_lt_half
      norm_num
    rw [hsum, rnBinade_of_ne_zero 3 (by norm_num), hu, hr]
    norm_num

/-- Non-vacuity witness: `HasTotalStagnation` is inhabited on a nontrivial 2-term sum in
`binary32`. -/
theorem exists_hasTotalStagnation :
    ∃ (n : ℕ) (x : Fin n → ℝ), 2 ≤ n ∧ (∀ i, IsFiniteBinaryFloat binary32Format (x i)) ∧
      (∀ i, 0 < x i) ∧
      HasTotalStagnation (formatRound binary32Format) (formatPreservedBits binary32Format) x := by
  have hx1 : IsFiniteBinaryFloat binary32Format ((2 : ℝ) ^ (-26 : ℤ)) := by
    refine Or.inr (Or.inl ⟨-26, (2 ^ 23 : ℤ), ?_, ?_, ?_, ?_, ?_⟩)
    · rw [binary32Format_def, BinaryFormat.minNormalExponent_def]; norm_num
    · rw [binary32Format_def, BinaryFormat.maxNormalExponent_def]; norm_num
    · rw [binary32Format_def]; norm_num
    · rw [binary32Format_def]; norm_num
    · rw [binary32Format_def]; norm_num
  refine ⟨2, ![1, (2 : ℝ) ^ (-26 : ℤ)], le_rfl, fun i ↦ ?_, fun i ↦ ?_, ?_⟩
  · fin_cases i
    · exact isFiniteBinaryFloat_one (by rw [binary32Format_def]; norm_num)
    · exact hx1
  · fin_cases i <;> simp
  · rw [hasTotalStagnation_iff_exists]
    refine ⟨⟨0, by omega⟩, ?_⟩
    rw [isTotalAbsorptionStep_iff]
    have hacc : recursiveSumAux (formatRound binary32Format) ![1, (2 : ℝ) ^ (-26 : ℤ)] 0 = 1 := by
      simp [recursiveSumAux_zero]
    have hadd :
        (![1, (2 : ℝ) ^ (-26 : ℤ)] : Fin 2 → ℝ) ⟨1, by omega⟩ = (2 : ℝ) ^ (-26 : ℤ) := rfl
    have hlt : (2 : ℝ) ^ (-26 : ℤ) < formatUlp binary32Format 1 / 2 := by
      have hnorm : smallestNormal binary32Format ≤ |(1 : ℝ)| := by
        have h := binary32_smallestNormal_bounds.2; norm_num at h ⊢; linarith
      rw [formatUlp_of_smallestNormal_le hnorm, binadeUlp_one, machineEps_def,
        binary32Format_params.1]
      norm_num
    have hnorm1 : smallestNormal binary32Format ≤ (2 : ℝ) ^ (-26 : ℤ) := by
      rw [smallestNormal_def, binary32Format_def, BinaryFormat.minNormalExponent_def]
      norm_num
    have habs := totalAbsorption_formatPreservedBits_of_lt_half_ulp
      (isFiniteBinaryFloat_one (by rw [binary32Format_def]; norm_num))
      one_pos hnorm1 hlt
    rw [hacc, hadd]
    exact ⟨habs.1, Or.inl habs.2⟩

/-- Non-vacuity witness: `HasNearTotalStagnation` is inhabited when adding `1 - 2^(-23)` and
`2^(-24)` in `binary32` (`u = 0`, rounded up to `1`). -/
theorem exists_hasNearTotalStagnation :
    ∃ (n : ℕ) (x : Fin n → ℝ), 2 ≤ n ∧ (∀ i, IsBinaryFloat 24 (x i)) ∧ (∀ i, 0 < x i) ∧
      HasNearTotalStagnation (rnBinade 24) (binadePreservedBits 24) x := by
  let x₀ : ℝ := 1 - (2 : ℝ) ^ (-24 : ℤ)
  let x₁ : ℝ := (2 : ℝ) ^ (-25 : ℤ)
  have hx₀ : IsBinaryFloat 24 x₀ := by
    refine (isBinaryFloat_iff 24 _).mpr
      (Or.inr ⟨(-1 : ℤ), (2 ^ 24 - 1 : ℤ), by norm_num, by norm_num, by norm_num [x₀]⟩)
  have hx₁ : IsBinaryFloat 24 x₁ := isBinaryFloat_zpow_two (by omega) (-25)
  refine ⟨2, ![x₀, x₁], le_rfl, fun i ↦ by fin_cases i <;> assumption,
    fun i ↦ by fin_cases i <;> norm_num [x₀, x₁], ?_⟩
  rw [hasNearTotalStagnation_iff_exists]
  refine ⟨⟨0, by omega⟩, ?_⟩
  rw [isNearTotalAbsorptionStep_iff]
  have hacc : recursiveSumAux (rnBinade 24) ![x₀, x₁] 0 = x₀ := by simp
  have hadd : (![x₀, x₁] : Fin 2 → ℝ) ⟨1, by omega⟩ = x₁ := rfl
  have he₀ : binadeExponent x₀ = -1 := by
    rw [binadeExponent_eq_iff (by norm_num [x₀])]; norm_num [x₀]
  have he₁ : binadeExponent x₁ = -25 := binadeExponent_zpow_two (-25)
  have hu : binadePreservedBits 24 x₀ x₁ = 0 := by
    rw [binadePreservedBits_eq_zero_iff 24 (by norm_num [x₀]) (by norm_num [x₁]), he₀, he₁]
    norm_num
  have hsum : x₀ + x₁ = 1 - (2 : ℝ) ^ (-25 : ℤ) := by norm_num [x₀, x₁]
  have hsum_exp : binadeExponent (x₀ + x₁) = -1 := by
    rw [binadeExponent_eq_iff (by norm_num [hsum]), hsum]; norm_num
  have hsum_ulp : binadeUlp 24 (x₀ + x₁) = (2 : ℝ) ^ (-24 : ℤ) := by
    rw [binadeUlp_of_ne_zero 24 (by norm_num [hsum]), hsum_exp]; norm_num
  have hre : roundEven ((x₀ + x₁) / binadeUlp 24 (x₀ + x₁)) = 2 ^ 24 := by
    have hval : (x₀ + x₁) / binadeUlp 24 (x₀ + x₁) = ((2 ^ 24 - 1 : ℤ) : ℝ) + 1 / 2 := by
      rw [hsum_ulp, hsum]; norm_num
    rw [hval]
    have hfl : ⌊((2 ^ 24 - 1 : ℤ) : ℝ) + 1 / 2⌋ = (2 ^ 24 - 1 : ℤ) :=
      Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
    have hfr : Int.fract (((2 ^ 24 - 1 : ℤ) : ℝ) + 1 / 2) = 1 / 2 := by
      rw [Int.fract, hfl]; ring
    rw [roundEven_def, hfr, hfl]
    norm_num
  have hrn : rnBinade 24 (x₀ + x₁) = 1 := by
    rw [rnBinade_of_ne_zero 24 (by norm_num [hsum]), hre, hsum_ulp]; norm_num
  rw [hacc, hadd, hrn]
  refine ⟨hu, by norm_num [x₀], by norm_num [x₁]⟩

/-- Non-vacuity witness: `HasPartialStagnation` is inhabited on `[1, 1/2]` in `binary32` with
threshold `t = 24`. -/
theorem exists_hasPartialStagnation :
    ∃ (n t : ℕ) (x : Fin n → ℝ), 2 ≤ n ∧ 0 < t ∧ t ≤ 24 ∧ (∀ i, IsBinaryFloat 24 (x i)) ∧
      HasPartialStagnation (rnBinade 24) (binadePreservedBits 24) t x := by
  refine ⟨2, 24, ![1, 1 / 2], le_rfl, by norm_num, le_rfl, fun i ↦ ?_, ?_⟩
  · fin_cases i
    · exact isBinaryFloat_one (by omega)
    · simpa using isBinaryFloat_zpow_two (p := 24) (by omega) (-1)
  · rw [hasPartialStagnation_iff_exists]
    refine ⟨⟨0, by omega⟩, ?_⟩
    rw [isPartialAbsorptionStep_iff]
    have hacc : recursiveSumAux (rnBinade 24) ![1, 1 / 2] 0 = 1 := by simp
    have hadd : (![1, 1 / 2] : Fin 2 → ℝ) ⟨1, by omega⟩ = 1 / 2 := rfl
    have he2 : binadeExponent (1 / 2 : ℝ) = -1 := by
      simpa using binadeExponent_zpow_two (-1)
    rw [hacc, hadd, binadePreservedBits_def, ite_eq_right (by norm_num),
      binadeExponent_one, he2]
    norm_num

/-- Non-tautology witness: `[1, 1]` does not exhibit `HasTotalStagnation` in `binary32`. -/
theorem exists_not_hasTotalStagnation :
    ∃ (n : ℕ) (x : Fin n → ℝ), 2 ≤ n ∧ (∀ i, IsFiniteBinaryFloat binary32Format (x i)) ∧
      ¬ HasTotalStagnation (formatRound binary32Format) (formatPreservedBits binary32Format) x := by
  refine ⟨2, ![1, 1], le_rfl, fun i ↦ by
    fin_cases i <;> exact isFiniteBinaryFloat_one (by rw [binary32Format_def]; norm_num), ?_⟩
  rw [hasTotalStagnation_iff_exists]
  rintro ⟨⟨i, hi⟩, hstep⟩
  have hi0 : i = 0 := by omega
  subst hi0
  rw [isTotalAbsorptionStep_iff] at hstep
  have hacc : recursiveSumAux (formatRound binary32Format) ![1, 1] 0 = 1 := by simp
  have hadd : (![1, 1] : Fin 2 → ℝ) ⟨1, by omega⟩ = 1 := rfl
  rw [hacc, hadd, formatPreservedBits_def, ite_eq_right (by norm_num),
    sub_self, Int.natAbs_zero, Nat.sub_zero, binary32Format_params.1] at hstep
  omega

end AbsorptionAndWitnesses

end Papers.arxiv_2610_10819
