module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnab Das, Ian Briggs, Ganesh
   Gopalakrishnan, Pavel Panchekha, Sriram Krishnamoorthy, "An Abstraction-guided Approach to
   Scalable and Rigorous Floating-Point Error Analysis", arXiv:2004.11960 (v1),
   https://arxiv.org/abs/2004.11960. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FloatingPoint.Basic
public import PaperLib.NumericalAnalysis.FloatingPoint.Binade
public import PaperLib.NumericalAnalysis.FloatingPoint.IEEEFormat
public import PaperLib.NumericalAnalysis.IntervalArithmetic.RealInterval
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Floating-Point Rounding Model, Affine Forms, and Path-Strength Factorization

This module formalizes the foundational arithmetic and symbolic-affine building blocks of
Satire (`arXiv:2004.11960v1`, Section 2):

1. **Binary floating-point representation & unit round-off**: canonical radix-2 grid
   `IsBinaryFloat p` and finite IEEE-754 value predicate `IsFiniteBinaryFloat fmt` characterized
   by normalized representations `s * m * 2 ^ e` (`s ∈ {-1, 1}`, `m ∈ [1, 2)`), unit round-off
   `u = (1 / 2) * 2 ^ (1 - p) = 2 ^ (-p)`, single (`p = 24`, `binary32Format`) and double
   (`p = 53`, `binary64Format`) witnesses, non-float witnesses (`√2`, `1 + u`), and rounding
   bounds for `rnBinade p`.
2. **Standard rounding model for `{+, -, *, /}` and transcendentals**:
   `∘(x ⋄ y) = (x ⋄ y) * (1 + δ) = (x ⋄ y) + (x ⋄ y) * δ` with `|δ| ≤ u` (Equation `(1)`),
   plus scaled error bounds `|δ| ≤ c * u` for library transcendental operations.
3. **Affine arithmetic forms & error cancellation**: affine forms `x₀ + ∑ i, xᵢ * εᵢ` with noise
   variables `εᵢ ∈ [-1, 1]`, worst-case radius `∑ i, |xᵢ|`, exact self-subtraction cancellation
   `(x - x) = 0`, and comparison with interval arithmetic widening on `[-1, 1]` and `x^3` on
   `[-1, 5]`.
4. **Effective path-strength factorization & canonicalization-preserving bounds**: factoring
   `∑ j, pⱼ * err = err * ∑ j, pⱼ = S * err` and bounding sums of products over input boxes
   without breaking algebraic cancellation.

## Main declarations

- `Papers.arxiv_2004_11960.isBinaryFloat_iff_normal_form`,
  `Papers.arxiv_2004_11960.abs_mem_Ico_of_normal_form`,
  `Papers.arxiv_2004_11960.binadeExponent_eq_of_normal_form`,
  `Papers.arxiv_2004_11960.isFiniteBinaryFloat_normal_iff`: canonical normalized `(s, m, e, k)`
  representations on `IsBinaryFloat` and `IsFiniteBinaryFloat`.
- `Papers.arxiv_2004_11960.binary32_normal_witnesses`,
  `Papers.arxiv_2004_11960.binary64_normal_witnesses`,
  `Papers.arxiv_2004_11960.not_isBinaryFloat_sqrt_two`,
  `Papers.arxiv_2004_11960.not_isBinaryFloat_one_add_satireUnitRoundoff`: positive single/double
  witnesses and negative non-float witnesses.
- `Papers.arxiv_2004_11960.satireUnitRoundoff`: unit round-off `(1 / 2) * 2 ^ (1 - p)`,
  format links (`satireUnitRoundoff_binary32`, `satireUnitRoundoff_binary64`), and rounding bounds
  (`isFloatRound_rnBinade_satire`, `abs_rnBinade_sub_le_satireUnitRoundoff`).
- `Papers.arxiv_2004_11960.flDiv`: rounded division `(x / y) * (1 + δ)`.
- `Papers.arxiv_2004_11960.op_round_decomp`: decomposition into exact value plus round-off error.
- `Papers.arxiv_2004_11960.AffineForm`: affine arithmetic representation with noise coefficients.
- `Papers.arxiv_2004_11960.interval_cube_widening`: interval widening on `x * x * x` over
  `[-1, 5]`.
- `Papers.arxiv_2004_11960.effectivePathStrength_mul`: factorization
  `∑ j, pⱼ * e = (∑ j, pⱼ) * e`.
- `Papers.arxiv_2004_11960.boxSupAbs_sum_le`: canonicalization-preserving supremum bound.

## Source correspondence

- `contributions.tex`:
  - Lines 1–37: `isBinaryFloat_iff_normal_form`, `abs_mem_Ico_of_normal_form`,
    `binadeExponent_eq_of_normal_form`, `isFiniteBinaryFloat_normal_iff`,
    `binary32_normal_witnesses`, `binary64_normal_witnesses`, `not_isBinaryFloat_sqrt_two`,
    `not_isBinaryFloat_one_add_satireUnitRoundoff`, `satireUnitRoundoff`,
    `satireUnitRoundoff_eq_unitRoundoff`, `satireUnitRoundoff_binary32`,
    `satireUnitRoundoff_binary64`, `isFloatRound_rnBinade_satire`,
    `abs_rnBinade_sub_le_satireUnitRoundoff`.
  - Lines 46–68, Equation `(1)`: `flDiv`, `isFloatRound_flDiv`,
    `op_round_decomp`, `isFloatRound_transcendental`.
  - Lines 71–98: `AffineForm`, `AffineForm.eval`, `AffineForm.radius`, `AffineForm.sub_self_cancel`,
    `interval_sub_self_widening`.
  - Lines 161–196: `effectivePathStrength`, `effectivePathStrength_mul`.
  - Lines 288–302: `interval_cube_widening`.
  - Lines 320–351: `boxSupAbs`, `boxSupAbs_sum_le`,
    `boxSupAbs_mul_le`.

## Formalization notes

- In `contributions.tex:337-343`, the total error over subexpressions `ℰ₁, ..., ℰ_K` is
  printed as a product `Π_{i=1}^K 𝒮_i · ℰrr_i` rather than a sum `∑_{i=1}^K 𝒮_i · ℰrr_i`.
  Here we formalize the additive aggregation `∑_{i=1}^K 𝒮_i · ℰrr_i` and prove the
  subadditivity and submultiplicativity inequalities; see `ErrataCounterexamples.lean` and
  `README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2004_11960

open FloatingPoint NumericalAnalysis

/-! ### Binary Floating-Point System and Unit Round-Off -/

section BinarySystem

/-- Normalized representation (`contributions.tex:1-22`): a nonzero real number `x` belongs to the
binary precision-`p` floating-point grid (`1 ≤ p`) if and only if `x = s * m * 2 ^ e` with
sign `s ∈ {-1, 1}`, normal mantissa `m = k * 2 ^ (1 - p) ∈ [1, 2)`, and exponent `e : ℤ`. -/
theorem isBinaryFloat_iff_normal_form {p : ℕ} (hp : 1 ≤ p) {x : ℝ} (hx : x ≠ 0) :
    IsBinaryFloat p x ↔
      ∃ s m : ℝ, ∃ e : ℤ, ∃ k : ℕ,
        (s = -1 ∨ s = 1) ∧ 1 ≤ m ∧ m < 2 ∧
          m = (k : ℝ) * (2 : ℝ) ^ (1 - (p : ℤ)) ∧ x = s * m * (2 : ℝ) ^ e := by
  rw [isBinaryFloat_iff]
  have hp1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
  have h2ne : (2 : ℝ) ≠ 0 := by norm_num
  constructor
  · rintro (rfl | ⟨e, m_int, hm_lo, hm_hi, hx_eq⟩)
    · exact False.elim (hx rfl)
    · refine ⟨if m_int < 0 then -1 else 1, (m_int.natAbs : ℝ) * (2 : ℝ) ^ (1 - (p : ℤ)), e,
        m_int.natAbs, by split_ifs <;> simp, ?_, ?_, rfl, ?_⟩
      · have hlo_r : (2 : ℝ) ^ (p - 1) ≤ (m_int.natAbs : ℝ) := by exact_mod_cast hm_lo
        calc (1 : ℝ) = (2 : ℝ) ^ ((p : ℤ) - 1) * (2 : ℝ) ^ (1 - (p : ℤ)) := by
              rw [← zpow_add₀ h2ne, sub_add_sub_cancel', sub_self, zpow_zero]
          _ = (2 : ℝ) ^ (p - 1) * (2 : ℝ) ^ (1 - (p : ℤ)) := by rw [← zpow_natCast, hp1]
          _ ≤ (m_int.natAbs : ℝ) * (2 : ℝ) ^ (1 - (p : ℤ)) :=
              mul_le_mul_of_nonneg_right hlo_r (by positivity)
      · have hhi_r : (m_int.natAbs : ℝ) < (2 : ℝ) ^ p := by exact_mod_cast hm_hi
        calc (m_int.natAbs : ℝ) * (2 : ℝ) ^ (1 - (p : ℤ))
            < (2 : ℝ) ^ p * (2 : ℝ) ^ (1 - (p : ℤ)) :=
              mul_lt_mul_of_pos_right hhi_r (by positivity)
          _ = (2 : ℝ) ^ ((p : ℤ) + (1 - (p : ℤ))) := by rw [← zpow_natCast, ← zpow_add₀ h2ne]
          _ = 2 := by
              have : (p : ℤ) + (1 - (p : ℤ)) = 1 := by ring
              rw [this, zpow_one]
      · have hsm : (if m_int < 0 then (-1 : ℝ) else 1) * (m_int.natAbs : ℝ) = (m_int : ℝ) := by
          split_ifs with hneg
          · have habs_r : (m_int.natAbs : ℝ) = -(m_int : ℝ) := by
              rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos hneg.le, Int.cast_neg]
            rw [habs_r]; ring
          · have habs_r : (m_int.natAbs : ℝ) = (m_int : ℝ) := by
              rw [← Int.cast_natCast, Int.natAbs_of_nonneg (le_of_not_gt hneg)]
            rw [habs_r]; ring
        calc x = (m_int : ℝ) * (2 : ℝ) ^ (e + 1 - (p : ℤ)) := hx_eq
          _ = ((if m_int < 0 then (-1 : ℝ) else 1) * (m_int.natAbs : ℝ)) *
                ((2 : ℝ) ^ (1 - (p : ℤ)) * (2 : ℝ) ^ e) := by
              rw [hsm, ← zpow_add₀ h2ne]; congr 2; ring
          _ = (if m_int < 0 then (-1 : ℝ) else 1) *
                ((m_int.natAbs : ℝ) * (2 : ℝ) ^ (1 - (p : ℤ))) * (2 : ℝ) ^ e := by ring
  · rintro ⟨s, m, e, k, hs, hm1, hm2, hm_eq, hx_eq⟩
    let m_int : ℤ := if s = -1 then -(k : ℤ) else (k : ℤ)
    have hnat : m_int.natAbs = k := by dsimp [m_int]; split_ifs <;> simp
    refine Or.inr ⟨e, m_int, ?_, ?_, ?_⟩
    · rw [hnat]
      have hk_ge : (2 : ℝ) ^ (p - 1) ≤ (k : ℝ) := by
        calc (2 : ℝ) ^ (p - 1) = (2 : ℝ) ^ ((p : ℤ) - 1) * 1 := by
              rw [← zpow_natCast, hp1, mul_one]
          _ ≤ (2 : ℝ) ^ ((p : ℤ) - 1) * m := mul_le_mul_of_nonneg_left hm1 (by positivity)
          _ = (k : ℝ) := by
              rw [hm_eq, mul_left_comm, ← zpow_add₀ h2ne,
                show ((p : ℤ) - 1) + (1 - (p : ℤ)) = 0 by ring, zpow_zero, mul_one]
      exact_mod_cast hk_ge
    · rw [hnat]
      have hk_lt : (k : ℝ) < (2 : ℝ) ^ p := by
        calc (k : ℝ) = m * (2 : ℝ) ^ ((p : ℤ) - 1) := by
              rw [hm_eq, mul_assoc, ← zpow_add₀ h2ne,
                show (1 - (p : ℤ)) + ((p : ℤ) - 1) = 0 by ring, zpow_zero, mul_one]
          _ < 2 * (2 : ℝ) ^ ((p : ℤ) - 1) := mul_lt_mul_of_pos_right hm2 (by positivity)
          _ = (2 : ℝ) ^ p := by
              rw [← hp1, zpow_natCast, mul_comm]
              conv_rhs => rw [show p = (p - 1) + 1 by omega, pow_succ]
      exact_mod_cast hk_lt
    · have hsm : (m_int : ℝ) = s * (k : ℝ) := by
        dsimp [m_int]
        rcases hs with rfl | rfl
        · simp
        · have hne : (1 : ℝ) ≠ -1 := by norm_num
          simp [hne]
      rw [hsm, hx_eq, hm_eq]
      calc s * ((k : ℝ) * (2 : ℝ) ^ (1 - (p : ℤ))) * (2 : ℝ) ^ e
          = s * (k : ℝ) * ((2 : ℝ) ^ (1 - (p : ℤ)) * (2 : ℝ) ^ e) := by ring
        _ = s * (k : ℝ) * (2 : ℝ) ^ (e + 1 - (p : ℤ)) := by
            rw [← zpow_add₀ h2ne]; congr 2; ring

/-- The magnitude of any normalized representation `x = s * m * 2 ^ e` with `s ∈ {-1, 1}` and
`m ∈ [1, 2)` lies in `[2 ^ e, 2 ^ (e + 1))`. -/
theorem abs_mem_Ico_of_normal_form {x s m : ℝ} {e : ℤ} (hs : s = -1 ∨ s = 1)
    (hm1 : 1 ≤ m) (hm2 : m < 2) (hx : x = s * m * (2 : ℝ) ^ e) :
    (2 : ℝ) ^ e ≤ |x| ∧ |x| < (2 : ℝ) ^ (e + 1) := by
  have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hm_nonneg : 0 ≤ m := le_trans zero_le_one hm1
  have hexp_pos : (0 : ℝ) < (2 : ℝ) ^ e := by positivity
  have habs : |x| = m * (2 : ℝ) ^ e := by
    rw [hx, abs_mul, abs_mul, hs_abs, one_mul, abs_of_nonneg hm_nonneg, abs_of_pos hexp_pos]
  rw [habs]
  refine ⟨?_, ?_⟩
  · simpa using mul_le_mul_of_nonneg_right hm1 hexp_pos.le
  · calc m * (2 : ℝ) ^ e < 2 * (2 : ℝ) ^ e := mul_lt_mul_of_pos_right hm2 hexp_pos
      _ = (2 : ℝ) ^ (e + 1) := by rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, mul_comm]

/-- A normalized representation `x = s * m * 2 ^ e` with `s ∈ {-1, 1}` and `m ∈ [1, 2)` has
binade exponent `binadeExponent x = e`. -/
theorem binadeExponent_eq_of_normal_form {x s m : ℝ} {e : ℤ} (hs : s = -1 ∨ s = 1)
    (hm1 : 1 ≤ m) (hm2 : m < 2) (hx : x = s * m * (2 : ℝ) ^ e) :
    binadeExponent x = e := by
  have hmem := abs_mem_Ico_of_normal_form hs hm1 hm2 hx
  have hx_ne : x ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hmem
    have hpos : (0 : ℝ) < (2 : ℝ) ^ e := by positivity
    linarith [hmem.1]
  exact (binadeExponent_eq_iff hx_ne).mpr hmem

/-- Exact equivalence between normal IEEE-754 finite floats (`IsFiniteBinaryFloat fmt x` with
`smallestNormal fmt ≤ |x|`) and bounded normalized representations `(s, m, e, k)` with
`fmt.minNormalExponent ≤ e ≤ fmt.maxNormalExponent` (`contributions.tex:1-22`). -/
theorem isFiniteBinaryFloat_normal_iff {fmt : BinaryFormat} {x : ℝ} :
    (IsFiniteBinaryFloat fmt x ∧ smallestNormal fmt ≤ |x|) ↔
      ∃ s m : ℝ, ∃ e : ℤ, ∃ k : ℕ,
        (s = -1 ∨ s = 1) ∧ 1 ≤ m ∧ m < 2 ∧
          fmt.minNormalExponent ≤ e ∧ e ≤ fmt.maxNormalExponent ∧
          m = (k : ℝ) * (2 : ℝ) ^ (1 - (fmt.precision : ℤ)) ∧ x = s * m * (2 : ℝ) ^ e := by
  have h2ne : (2 : ℝ) ≠ 0 := by norm_num
  have hprec : 1 - (fmt.precision : ℤ) = -(fmt.fracBits : ℤ) := by
    rw [BinaryFormat.precision_def]; push_cast; ring
  constructor
  · rintro ⟨hx_fin, hx_ge⟩
    rw [isFiniteBinaryFloat_iff] at hx_fin
    rcases hx_fin with rfl | ⟨e, m_int, helo, hehi, hmlo, hmhi, hx_eq⟩ |
        ⟨m_int, _, hmhi, hx_eq⟩
    · rw [abs_zero] at hx_ge
      exact False.elim (not_lt_of_ge hx_ge (smallestNormal_pos fmt))
    · refine ⟨if m_int < 0 then -1 else 1,
        (m_int.natAbs : ℝ) * (2 : ℝ) ^ (1 - (fmt.precision : ℤ)), e, m_int.natAbs,
        by split_ifs <;> simp, ?_, ?_, helo, hehi, rfl, ?_⟩
      · have hlo_r : (2 : ℝ) ^ fmt.fracBits ≤ (m_int.natAbs : ℝ) := by exact_mod_cast hmlo
        rw [hprec]
        calc (1 : ℝ) = (2 : ℝ) ^ fmt.fracBits * (2 : ℝ) ^ (-(fmt.fracBits : ℤ)) := by
              rw [← zpow_natCast, ← zpow_add₀ h2ne, add_neg_cancel, zpow_zero]
          _ ≤ (m_int.natAbs : ℝ) * (2 : ℝ) ^ (-(fmt.fracBits : ℤ)) :=
              mul_le_mul_of_nonneg_right hlo_r (by positivity)
      · have hhi_r : (m_int.natAbs : ℝ) < (2 : ℝ) ^ (fmt.fracBits + 1) := by exact_mod_cast hmhi
        rw [hprec]
        calc (m_int.natAbs : ℝ) * (2 : ℝ) ^ (-(fmt.fracBits : ℤ))
            < (2 : ℝ) ^ (fmt.fracBits + 1) * (2 : ℝ) ^ (-(fmt.fracBits : ℤ)) :=
              mul_lt_mul_of_pos_right hhi_r (by positivity)
          _ = 2 := by
              rw [← zpow_natCast, ← zpow_add₀ h2ne]
              have : ((fmt.fracBits + 1 : ℕ) : ℤ) + -(fmt.fracBits : ℤ) = 1 := by
                push_cast; ring
              rw [this, zpow_one]
      · have hsm : (if m_int < 0 then (-1 : ℝ) else 1) * (m_int.natAbs : ℝ) = (m_int : ℝ) := by
          split_ifs with hneg
          · have habs_r : (m_int.natAbs : ℝ) = -(m_int : ℝ) := by
              rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos hneg.le, Int.cast_neg]
            rw [habs_r]; ring
          · have habs_r : (m_int.natAbs : ℝ) = (m_int : ℝ) := by
              rw [← Int.cast_natCast, Int.natAbs_of_nonneg (le_of_not_gt hneg)]
            rw [habs_r]; ring
        rw [hprec]
        calc x = (m_int : ℝ) * (2 : ℝ) ^ (e - (fmt.fracBits : ℤ)) := hx_eq
          _ = ((if m_int < 0 then (-1 : ℝ) else 1) * (m_int.natAbs : ℝ)) *
                ((2 : ℝ) ^ (-(fmt.fracBits : ℤ)) * (2 : ℝ) ^ e) := by
              rw [hsm, ← zpow_add₀ h2ne]; congr 2; ring
          _ = (if m_int < 0 then (-1 : ℝ) else 1) *
                ((m_int.natAbs : ℝ) * (2 : ℝ) ^ (-(fmt.fracBits : ℤ))) * (2 : ℝ) ^ e := by ring
    · have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (fmt.minNormalExponent - (fmt.fracBits : ℤ)) := by
        positivity
      have hm_lt : |(m_int : ℝ)| < (2 : ℝ) ^ fmt.fracBits := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        exact_mod_cast hmhi
      have hx_lt : |x| < smallestNormal fmt := by
        rw [hx_eq, abs_mul, abs_of_pos hpow_pos, smallestNormal_def]
        calc |(m_int : ℝ)| * (2 : ℝ) ^ (fmt.minNormalExponent - (fmt.fracBits : ℤ))
            < (2 : ℝ) ^ fmt.fracBits * (2 : ℝ) ^ (fmt.minNormalExponent - (fmt.fracBits : ℤ)) :=
              mul_lt_mul_of_pos_right hm_lt hpow_pos
          _ = (2 : ℝ) ^ fmt.minNormalExponent := by
              rw [← zpow_natCast, ← zpow_add₀ h2ne]; congr 1; ring
      exact False.elim (not_lt_of_ge hx_ge hx_lt)
  · rintro ⟨s, m, e, k, hs, hm1, hm2, helo, hehi, hm_eq, hx_eq⟩
    refine ⟨?_, ?_⟩
    · rw [isFiniteBinaryFloat_iff]
      let m_int : ℤ := if s = -1 then -(k : ℤ) else (k : ℤ)
      have hnat : m_int.natAbs = k := by dsimp [m_int]; split_ifs <;> simp
      refine Or.inr (Or.inl ⟨e, m_int, helo, hehi, ?_, ?_, ?_⟩)
      · rw [hnat]
        have hk_ge : (2 : ℝ) ^ fmt.fracBits ≤ (k : ℝ) := by
          calc (2 : ℝ) ^ fmt.fracBits = (2 : ℝ) ^ fmt.fracBits * 1 := (mul_one _).symm
            _ ≤ (2 : ℝ) ^ fmt.fracBits * m := mul_le_mul_of_nonneg_left hm1 (by positivity)
            _ = (k : ℝ) := by
                rw [hm_eq, hprec, mul_left_comm, ← zpow_natCast, ← zpow_add₀ h2ne, add_neg_cancel,
                  zpow_zero, mul_one]
        exact_mod_cast hk_ge
      · rw [hnat]
        have hk_lt : (k : ℝ) < (2 : ℝ) ^ (fmt.fracBits + 1) := by
          calc (k : ℝ) = m * (2 : ℝ) ^ fmt.fracBits := by
                rw [hm_eq, hprec, mul_assoc, ← zpow_natCast, ← zpow_add₀ h2ne, neg_add_cancel,
                  zpow_zero, mul_one]
            _ < 2 * (2 : ℝ) ^ fmt.fracBits := mul_lt_mul_of_pos_right hm2 (by positivity)
            _ = (2 : ℝ) ^ (fmt.fracBits + 1) := by rw [pow_succ, mul_comm]
        exact_mod_cast hk_lt
      · have hsm : (m_int : ℝ) = s * (k : ℝ) := by
          dsimp [m_int]
          rcases hs with rfl | rfl
          · simp
          · have hne : (1 : ℝ) ≠ -1 := by norm_num
            simp [hne]
        rw [hsm, hx_eq, hm_eq, hprec]
        calc s * ((k : ℝ) * (2 : ℝ) ^ (-(fmt.fracBits : ℤ))) * (2 : ℝ) ^ e
            = s * (k : ℝ) * ((2 : ℝ) ^ (-(fmt.fracBits : ℤ)) * (2 : ℝ) ^ e) := by ring
          _ = s * (k : ℝ) * (2 : ℝ) ^ (e - (fmt.fracBits : ℤ)) := by
              rw [← zpow_add₀ h2ne]; congr 2; ring
    · have hpow_le : smallestNormal fmt ≤ (2 : ℝ) ^ e := by
        rw [smallestNormal_def]
        exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) helo
      exact le_trans hpow_le (abs_mem_Ico_of_normal_form hs hm1 hm2 hx_eq).1

private lemma isFiniteBinaryFloat_one_add_machineEps {fmt : BinaryFormat}
    (hexp : 2 ≤ fmt.expBits) (hfrac : 1 ≤ fmt.fracBits) :
    IsFiniteBinaryFloat fmt (1 + machineEps fmt.precision) := by
  have hnat : ((2 ^ fmt.fracBits + 1 : ℤ)).natAbs = 2 ^ fmt.fracBits + 1 := by
    exact_mod_cast Int.natAbs_natCast (2 ^ fmt.fracBits + 1)
  have hge2 : 2 ≤ 2 ^ fmt.fracBits :=
    le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) hfrac)
  rw [isFiniteBinaryFloat_iff]
  refine Or.inr (Or.inl ⟨0, (2 ^ fmt.fracBits + 1 : ℤ), fmt.minNormalExponent_nonpos hexp,
    by linarith [fmt.one_le_maxNormalExponent hexp], by rw [hnat]; omega, ?_, ?_⟩)
  · rw [hnat, pow_succ']
    omega
  · rw [zero_sub, machineEps_def, BinaryFormat.precision_def]
    push_cast
    rw [show 1 - ((fmt.fracBits : ℤ) + 1) = -(fmt.fracBits : ℤ) by ring, add_mul, one_mul,
      ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_neg_cancel, zpow_zero]

private lemma normal_witnesses_of_format {fmt : BinaryFormat}
    (hexp : 2 ≤ fmt.expBits) (hfrac : 1 ≤ fmt.fracBits) :
    ∀ x ∈ ({(1 : ℝ), smallestNormal fmt, largestFinite fmt,
        1 + machineEps fmt.precision} : Set ℝ),
      IsFiniteBinaryFloat fmt x ∧
        IsBinaryFloat fmt.precision x ∧
        ∃ s m : ℝ, ∃ e : ℤ, ∃ k : ℕ,
          (s = -1 ∨ s = 1) ∧ 1 ≤ m ∧ m < 2 ∧
            fmt.minNormalExponent ≤ e ∧ e ≤ fmt.maxNormalExponent ∧
            m = (k : ℝ) * (2 : ℝ) ^ (1 - (fmt.precision : ℤ)) ∧ x = s * m * (2 : ℝ) ^ e := by
  intro x hx
  have hnorm : IsFiniteBinaryFloat fmt x ∧ smallestNormal fmt ≤ |x| := by
    rcases hx with rfl | rfl | rfl | rfl
    · refine ⟨isFiniteBinaryFloat_one hexp, ?_⟩
      rw [abs_one, smallestNormal_def]
      exact zpow_le_one_of_nonpos₀ (by norm_num) (fmt.minNormalExponent_nonpos hexp)
    · exact ⟨isFiniteBinaryFloat_smallestNormal hexp,
        le_of_eq (abs_of_pos (smallestNormal_pos fmt)).symm⟩
    · refine ⟨isFiniteBinaryFloat_largestFinite hexp, ?_⟩
      rw [abs_of_pos (largestFinite_pos fmt)]
      exact smallestNormal_le_largestFinite hexp
    · refine ⟨isFiniteBinaryFloat_one_add_machineEps hexp hfrac, ?_⟩
      have hpos : 0 < 1 + machineEps fmt.precision := by
        linarith [machineEps_pos fmt.precision]
      have hmin1 : smallestNormal fmt ≤ 1 := by
        rw [smallestNormal_def]
        exact zpow_le_one_of_nonpos₀ (by norm_num) (fmt.minNormalExponent_nonpos hexp)
      rw [abs_of_pos hpos]
      linarith [machineEps_pos fmt.precision]
  exact ⟨hnorm.1, isBinaryFloat_of_isFiniteBinaryFloat hnorm.1,
    isFiniteBinaryFloat_normal_iff.mp hnorm⟩

/-- Concrete IEEE-754 single-precision (`p = 24`, `binary32Format`) witnesses for
`IsFiniteBinaryFloat`, `IsBinaryFloat 24`, and normal-form representation at `1`,
`smallestNormal binary32Format`, `largestFinite binary32Format`, and `1 + machineEps 24`. -/
theorem binary32_normal_witnesses :
    binary32Format.precision = 24 ∧
      ∀ x ∈ ({(1 : ℝ), smallestNormal binary32Format, largestFinite binary32Format,
          1 + machineEps 24} : Set ℝ),
        IsFiniteBinaryFloat binary32Format x ∧
          IsBinaryFloat 24 x ∧
          ∃ s m : ℝ, ∃ e : ℤ, ∃ k : ℕ,
            (s = -1 ∨ s = 1) ∧ 1 ≤ m ∧ m < 2 ∧
              binary32Format.minNormalExponent ≤ e ∧
              e ≤ binary32Format.maxNormalExponent ∧
              m = (k : ℝ) * (2 : ℝ) ^ (1 - (24 : ℤ)) ∧ x = s * m * (2 : ℝ) ^ e := by
  have hp : binary32Format.precision = 24 := binary32Format_params.1
  refine ⟨hp, ?_⟩
  simpa [hp] using normal_witnesses_of_format (fmt := binary32Format)
    (by simp [binary32Format_def]) (by simp [binary32Format_def])

/-- Concrete IEEE-754 double-precision (`p = 53`, `binary64Format`) witnesses for
`IsFiniteBinaryFloat`, `IsBinaryFloat 53`, and normal-form representation at `1`,
`smallestNormal binary64Format`, `largestFinite binary64Format`, and `1 + machineEps 53`. -/
theorem binary64_normal_witnesses :
    binary64Format.precision = 53 ∧
      ∀ x ∈ ({(1 : ℝ), smallestNormal binary64Format, largestFinite binary64Format,
          1 + machineEps 53} : Set ℝ),
        IsFiniteBinaryFloat binary64Format x ∧
          IsBinaryFloat 53 x ∧
          ∃ s m : ℝ, ∃ e : ℤ, ∃ k : ℕ,
            (s = -1 ∨ s = 1) ∧ 1 ≤ m ∧ m < 2 ∧
              binary64Format.minNormalExponent ≤ e ∧
              e ≤ binary64Format.maxNormalExponent ∧
              m = (k : ℝ) * (2 : ℝ) ^ (1 - (53 : ℤ)) ∧ x = s * m * (2 : ℝ) ^ e := by
  have hp : binary64Format.precision = 53 := binary64Format_params.1
  refine ⟨hp, ?_⟩
  simpa [hp] using normal_witnesses_of_format (fmt := binary64Format)
    (by simp [binary64Format_def]) (by simp [binary64Format_def])

/-- `√2` is not a binary precision-`p` float for any `p : ℕ` (via `irrational_sqrt_two`). -/
theorem not_isBinaryFloat_sqrt_two (p : ℕ) : ¬ IsBinaryFloat p (Real.sqrt 2) := by
  intro hx
  rw [isBinaryFloat_iff] at hx
  rcases hx with h0 | ⟨e, m, _, _, heq⟩
  · exact irrational_sqrt_two.ne_zero h0
  · let q : ℚ := (m : ℚ) * (2 : ℚ) ^ (e + 1 - (p : ℤ))
    have hq : Real.sqrt 2 = (q : ℝ) := by
      rw [heq]
      simp [q]
    exact irrational_sqrt_two.ne_rat q hq

/-- Unit round-off `u = (1 / 2) * 2 ^ (1 - p)` as written in `contributions.tex:30`. -/
noncomputable def satireUnitRoundoff (p : ℕ) : ℝ :=
  (1 / 2 : ℝ) * (2 : ℝ) ^ (1 - (p : ℤ))

/-- Definitional expansion of `satireUnitRoundoff`. -/
theorem satireUnitRoundoff_def (p : ℕ) :
    satireUnitRoundoff p = (1 / 2 : ℝ) * (2 : ℝ) ^ (1 - (p : ℤ)) := by
  unfold satireUnitRoundoff; rfl

/-- `satireUnitRoundoff p` coincides with `FloatingPoint.unitRoundoff p = 2 ^ (-p)`. -/
@[simp, grind =] theorem satireUnitRoundoff_eq_unitRoundoff (p : ℕ) :
    satireUnitRoundoff p = unitRoundoff p := by
  rw [satireUnitRoundoff_def, unitRoundoff_def,
    show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℤ) by norm_num,
    ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  congr 1; ring

/-- `1 + satireUnitRoundoff p` lies strictly between `1` and `1 + machineEps p`, so it is not a
precision-`p` binary float for any `1 ≤ p` (via `isLeast_isBinaryFloat_one_add`). -/
theorem not_isBinaryFloat_one_add_satireUnitRoundoff {p : ℕ} (hp : 1 ≤ p) :
    ¬ IsBinaryFloat p (1 + satireUnitRoundoff p) := by
  intro hbf
  have hle : machineEps p ≤ satireUnitRoundoff p :=
    (isLeast_isBinaryFloat_one_add hp).2
      ⟨by rw [satireUnitRoundoff_eq_unitRoundoff]; exact unitRoundoff_pos p, hbf⟩
  rw [satireUnitRoundoff_eq_unitRoundoff, machineEps_eq_two_mul_unitRoundoff] at hle
  linarith [unitRoundoff_pos p]

/-- Double-precision (`p = 53`) unit round-off equals `2 ^ (-53)`. -/
theorem satireUnitRoundoff_double : satireUnitRoundoff 53 = (2 : ℝ) ^ (-53 : ℤ) := by
  simp [unitRoundoff_def]

/-- Single-precision (`p = 24`) unit round-off equals `2 ^ (-24)`. -/
theorem satireUnitRoundoff_single : satireUnitRoundoff 24 = (2 : ℝ) ^ (-24 : ℤ) := by
  simp [unitRoundoff_def]

/-- Single-precision (`binary32Format`) unit round-off equals `satireUnitRoundoff 24`. -/
theorem satireUnitRoundoff_binary32 :
    satireUnitRoundoff 24 = formatUnitRoundoff binary32Format := by
  rw [satireUnitRoundoff_eq_unitRoundoff, formatUnitRoundoff_def, binary32Format_params.1]

/-- Double-precision (`binary64Format`) unit round-off equals `satireUnitRoundoff 53`. -/
theorem satireUnitRoundoff_binary64 :
    satireUnitRoundoff 53 = formatUnitRoundoff binary64Format := by
  rw [satireUnitRoundoff_eq_unitRoundoff, formatUnitRoundoff_def, binary64Format_params.1]

/-- IEEE-754 round-to-nearest (`rnBinade p`) satisfies `IsFloatRound (satireUnitRoundoff p)`
(`contributions.tex:27-37`). -/
theorem isFloatRound_rnBinade_satire (p : ℕ) (x : ℝ) :
    IsFloatRound (satireUnitRoundoff p) x (rnBinade p x) := by
  rw [satireUnitRoundoff_eq_unitRoundoff]
  exact isFloatRound_rnBinade p x

/-- Absolute rounding error bound `|rnBinade p x - x| ≤ satireUnitRoundoff p * |x|`
(`contributions.tex:34-37`). -/
theorem abs_rnBinade_sub_le_satireUnitRoundoff (p : ℕ) (x : ℝ) :
    |rnBinade p x - x| ≤ satireUnitRoundoff p * |x| :=
  (isFloatRound_rnBinade_satire p x).abs_sub_le

end BinarySystem

/-! ### Standard Rounding Model for `{+, -, *, /}` and Transcendentals -/

section ElementaryOperations

/-- Floating-point division `∘(x / y) = (x / y) * (1 + δ)` extending `FloatingPoint.Basic`. -/
noncomputable def flDiv (x y δ : ℝ) : ℝ := (x / y) * (1 + δ)

/-- Definitional expansion of `flDiv`. -/
@[simp, grind =] theorem flDiv_def (x y δ : ℝ) : flDiv x y δ = (x / y) * (1 + δ) := by
  unfold flDiv; rfl

/-- `flDiv x y δ` satisfies `IsFloatRound u (x / y)` whenever `|δ| ≤ u`. -/
theorem isFloatRound_flDiv {u x y δ : ℝ} (hδ : |δ| ≤ u) :
    IsFloatRound u (x / y) (flDiv x y δ) :=
  (isFloatRound_iff _ _ _).mpr ⟨δ, hδ, flDiv_def x y δ⟩

/-- Equation `(1)` (`contributions.tex:51-58`): any rounded value `x_hat = x * (1 + δ)` with
`|δ| ≤ u` decomposes as `x + x * δ` where the round-off error satisfies `|x * δ| ≤ u * |x|`. -/
theorem op_round_decomp {u x δ : ℝ} (hδ : |δ| ≤ u) :
    x * (1 + δ) = x + x * δ ∧ |x * δ| ≤ u * |x| := by
  refine ⟨by ring, ?_⟩
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right hδ (abs_nonneg x)

/-- Elementary arithmetic operations `{+, -, *, /}` satisfy Equation `(1)`. -/
theorem elementary_ops_round_bound {u x y δ : ℝ} (hδ : |δ| ≤ u) :
    IsFloatRound u (x + y) (flAdd x y δ) ∧
      IsFloatRound u (x - y) (flSub x y δ) ∧
      IsFloatRound u (x * y) (flMul x y δ) ∧
      IsFloatRound u (x / y) (flDiv x y δ) :=
  ⟨isFloatRound_flAdd hδ, isFloatRound_flSub hδ, isFloatRound_flMul hδ, isFloatRound_flDiv hδ⟩

/-- Transcendental and math-library operations (`contributions.tex:64-68`): when `|δ| ≤ c * u`,
the rounded evaluation `x * (1 + δ)` satisfies `IsFloatRound (c * u) x (x * (1 + δ))`. -/
theorem isFloatRound_transcendental {c u x δ : ℝ} (hδ : |δ| ≤ c * u) :
    IsFloatRound (c * u) x (x * (1 + δ)) :=
  (isFloatRound_iff _ _ _).mpr ⟨δ, hδ, rfl⟩

end ElementaryOperations

/-! ### Affine Arithmetic Forms and Cancellation -/

section AffineArithmetic

/-- Affine arithmetic representation `x₀ + ∑ i : Fin n, xᵢ * εᵢ` (`contributions.tex:74-82`). -/
@[ext] structure AffineForm (n : ℕ) where
  /-- Central value `x₀`. -/
  center : ℝ
  /-- Noise coefficients `x₁, ..., xₙ` multiplying formal noise variables `εᵢ ∈ [-1, 1]`. -/
  coeff : Fin n → ℝ

/-- Evaluation of an affine form at a noise assignment `ε : Fin n → ℝ`. -/
def AffineForm.eval {n : ℕ} (a : AffineForm n) (ε : Fin n → ℝ) : ℝ :=
  a.center + ∑ i : Fin n, a.coeff i * ε i

/-- Definitional expansion of `AffineForm.eval`. -/
theorem AffineForm.eval_def {n : ℕ} (a : AffineForm n) (ε : Fin n → ℝ) :
    a.eval ε = a.center + ∑ i : Fin n, a.coeff i * ε i := by
  unfold AffineForm.eval; rfl

/-- Worst-case error radius `∑ i, |xᵢ|` of an affine form over `ε ∈ [-1, 1]^n`. -/
def AffineForm.radius {n : ℕ} (a : AffineForm n) : ℝ :=
  ∑ i : Fin n, |a.coeff i|

/-- Definitional expansion of `AffineForm.radius`. -/
theorem AffineForm.radius_def {n : ℕ} (a : AffineForm n) :
    a.radius = ∑ i : Fin n, |a.coeff i| := by
  unfold AffineForm.radius; rfl

/-- Pointwise subtraction of affine forms. -/
def AffineForm.sub {n : ℕ} (a b : AffineForm n) : AffineForm n where
  center := a.center - b.center
  coeff := fun i ↦ a.coeff i - b.coeff i

/-- Evaluating `a.sub b` equals `a.eval ε - b.eval ε`. -/
@[simp, grind =] theorem AffineForm.eval_sub {n : ℕ} (a b : AffineForm n) (ε : Fin n → ℝ) :
    (a.sub b).eval ε = a.eval ε - b.eval ε := by
  simp only [AffineForm.eval_def, AffineForm.sub, Finset.sum_sub_distrib, sub_mul]
  ring

/-- Affine arithmetic enclosure theorem: whenever `|ε i| ≤ 1` for all `i`,
`|a.eval ε - a.center| ≤ a.radius`. -/
theorem AffineForm.abs_eval_sub_center_le_radius {n : ℕ} (a : AffineForm n) {ε : Fin n → ℝ}
    (hε : ∀ i, |ε i| ≤ 1) :
    |a.eval ε - a.center| ≤ a.radius := by
  rw [AffineForm.eval_def, AffineForm.radius_def, add_sub_cancel_left]
  calc |∑ i : Fin n, a.coeff i * ε i|
      ≤ ∑ i : Fin n, |a.coeff i * ε i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin n, |a.coeff i| := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [abs_mul]
        simpa using mul_le_mul_of_nonneg_left (hε i) (abs_nonneg (a.coeff i))

/-- Exact cancellation of correlated noise variables in affine subtraction
(`contributions.tex:88-91`): `(a.sub a).eval ε = 0` and `(a.sub a).radius = 0`. -/
theorem AffineForm.sub_self_cancel {n : ℕ} (a : AffineForm n) (ε : Fin n → ℝ) :
    (a.sub a).eval ε = 0 ∧ (a.sub a).radius = 0 := by
  refine ⟨by simp, ?_⟩
  simp [AffineForm.radius_def, AffineForm.sub]

/-- By contrast, naive interval subtraction on `[-1, 1]` widens to `[-2, 2]`
(`contributions.tex:91`). -/
theorem interval_sub_self_widening :
    ∃ x y : ℝ, x ∈ Set.Icc (-1 : ℝ) 1 ∧ y ∈ Set.Icc (-1 : ℝ) 1 ∧ x - y = 2 :=
  ⟨1, -1, by norm_num, by norm_num, by norm_num⟩

/-- Canonicalization of repeated variables in interval arithmetic (`contributions.tex:288-302`):
for `I = [-1, 5]`, uncanonicalized multiplication `(I.mul I).mul I` widens to `[-25, 125]`,
whereas the exact image of `x ↦ x ^ 3` over `I` is contained in `[-1, 125]` and attains both
endpoints `-1` and `125`. -/
theorem interval_cube_widening :
    let I : RealInterval := ⟨-1, 5, by norm_num⟩
    (I.mul I).mul I = ⟨-25, 125, by norm_num⟩ ∧
      (∀ x : ℝ, I.mem x → x ^ 3 ∈ Set.Icc (-1 : ℝ) 125) ∧
      ((-1 : ℝ) ^ 3 = -1 ∧ (5 : ℝ) ^ 3 = 125) := by
  intro I
  refine ⟨?_, ?_, by norm_num, by norm_num⟩
  · ext <;> simp [I, RealInterval.mul_lo, RealInterval.mul_hi] <;> norm_num
  · intro x hx
    rw [RealInterval.mem_def] at hx
    dsimp [I] at hx
    rcases le_or_gt 0 x with hx0 | hx0
    · refine ⟨le_trans (by norm_num) (pow_nonneg hx0 3), ?_⟩
      calc x ^ 3 ≤ (5 : ℝ) ^ 3 := pow_le_pow_left₀ hx0 hx.2 3
        _ = 125 := by norm_num
    · have hnx : 0 ≤ -x := by linarith
      have hnx1 : -x ≤ 1 := by linarith
      have hpow : (-x) ^ 3 ≤ (1 : ℝ) ^ 3 := pow_le_pow_left₀ hnx hnx1 3
      have hx3_lo : -1 ≤ x ^ 3 := by linarith [show (-x) ^ 3 = -(x ^ 3) by ring]
      have hx3_hi : x ^ 3 ≤ 125 := by
        have : x ^ 3 ≤ 0 := by nlinarith [sq_nonneg x]
        linarith
      exact ⟨hx3_lo, hx3_hi⟩

end AffineArithmetic

/-! ### Effective Path-Strength Factorization and Supremum Bounds -/

section PathStrength

/-- Effective path strength `𝒮_i = ∑ j, p j` aggregating all paths from a node to an output
(`contributions.tex:161-196`). -/
def effectivePathStrength {M : ℕ} (p : Fin M → ℝ) : ℝ :=
  ∑ j : Fin M, p j

/-- Definitional expansion of `effectivePathStrength`. -/
theorem effectivePathStrength_def {M : ℕ} (p : Fin M → ℝ) :
    effectivePathStrength p = ∑ j : Fin M, p j := by
  unfold effectivePathStrength; rfl

/-- Distributive factorization (`contributions.tex:170-186`):
`∑ j, p j * err = err * effectivePathStrength p`. -/
theorem effectivePathStrength_mul {M : ℕ} (p : Fin M → ℝ) (err : ℝ) :
    (∑ j : Fin M, p j * err) = err * effectivePathStrength p := by
  rw [effectivePathStrength_def, ← Finset.sum_mul, mul_comm]

/-- Supremum of `|f x|` over a non-empty bounded input box `I`. -/
noncomputable def boxSupAbs {α : Type*} (I : Set α) (f : α → ℝ) : ℝ :=
  sSup ((fun x ↦ |f x|) '' I)

/-- Definitional expansion of `boxSupAbs`. -/
theorem boxSupAbs_def {α : Type*} (I : Set α) (f : α → ℝ) :
    boxSupAbs I f = sSup ((fun x ↦ |f x|) '' I) := by
  unfold boxSupAbs; rfl

/-- Pointwise domination `|f x| ≤ boxSupAbs I f` on a bounded box `I`. -/
theorem abs_le_boxSupAbs {α : Type*} {I : Set α} {f : α → ℝ}
    (hbdd : BddAbove ((fun x ↦ |f x|) '' I)) {x : α} (hx : x ∈ I) :
    |f x| ≤ boxSupAbs I f :=
  le_csSup hbdd ⟨x, hx, rfl⟩

/-- `boxSupAbs I f` is nonnegative whenever `I` is nonempty. -/
theorem boxSupAbs_nonneg {α : Type*} {I : Set α} (hne : I.Nonempty) (f : α → ℝ) :
    0 ≤ boxSupAbs I f := by
  rcases hne with ⟨x, hx⟩
  by_cases hbdd : BddAbove ((fun y ↦ |f y|) '' I)
  · exact le_trans (abs_nonneg (f x)) (abs_le_boxSupAbs hbdd hx)
  · rw [boxSupAbs_def, Real.sSup_of_not_bddAbove hbdd]

/-- Subadditivity of `boxSupAbs` (`contributions.tex:336-351`): keeping `S i * err i` grouped
before taking suprema yields a tighter bound than splitting `|S i| * |err i|` first. -/
theorem boxSupAbs_sum_le {α : Type*} {K : ℕ} {I : Set α} (hne : I.Nonempty)
    (S err : Fin K → α → ℝ)
    (hbdd : ∀ i : Fin K, BddAbove ((fun x ↦ |S i x * err i x|) '' I)) :
    boxSupAbs I (fun x ↦ ∑ i : Fin K, S i x * err i x) ≤
      ∑ i : Fin K, boxSupAbs I (fun x ↦ S i x * err i x) := by
  rw [boxSupAbs_def]
  rcases hne with ⟨x₀, hx₀⟩
  refine csSup_le ⟨|∑ i : Fin K, S i x₀ * err i x₀|, ⟨x₀, hx₀, rfl⟩⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  calc |∑ i : Fin K, S i x * err i x|
      ≤ ∑ i : Fin K, |S i x * err i x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin K, boxSupAbs I (fun y ↦ S i y * err i y) :=
        Finset.sum_le_sum fun i _ ↦ abs_le_boxSupAbs (hbdd i) hx

/-- Submultiplicativity of `boxSupAbs` (`contributions.tex:341-343`):
`boxSupAbs I (fun x ↦ S x * err x) ≤ boxSupAbs I S * boxSupAbs I err`. -/
theorem boxSupAbs_mul_le {α : Type*} {I : Set α} (hne : I.Nonempty) (S err : α → ℝ)
    (hbddS : BddAbove ((fun x ↦ |S x|) '' I))
    (hbddE : BddAbove ((fun x ↦ |err x|) '' I)) :
    boxSupAbs I (fun x ↦ S x * err x) ≤ boxSupAbs I S * boxSupAbs I err := by
  rw [boxSupAbs_def]
  rcases hne with ⟨x₀, hx₀⟩
  refine csSup_le ⟨|S x₀ * err x₀|, ⟨x₀, hx₀, rfl⟩⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  dsimp only
  rw [abs_mul]
  exact mul_le_mul (abs_le_boxSupAbs hbddS hx) (abs_le_boxSupAbs hbddE hx)
    (abs_nonneg (err x)) (boxSupAbs_nonneg ⟨x₀, hx₀⟩ S)

end PathStrength

end Papers.arxiv_2004_11960
