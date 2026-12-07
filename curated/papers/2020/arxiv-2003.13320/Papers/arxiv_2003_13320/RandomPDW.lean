module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Niu, Yan Li, "Polar Coded Diversity on
   Block Fading Channels via Polar Spectrum", arXiv:2003.13320 (v1),
   https://arxiv.org/abs/2003.13320, DOI: https://doi.org/10.1109/TSP.2021.3094652. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2003_13320.BlockDesignAndPDW
public import Papers.arxiv_2003_13320.RandomMapping

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FinCases

/-!
# Polar Coding Based on Random Mapping: Theorem 5, Random PDW, and Witnesses

This module formalizes Section VI (Theorem 5, Eqs. (35)–(39), and Metric 2 / Eq. (40)), the
Section VII.A $L = 1$ equivalence, and a concrete $N = 16, L = 4$ witness from Section VII.B of
Kai Niu and Yan Li, "Polar Coded Diversity on Block Fading Channels via Polar Spectrum"
(`arXiv:2003.13320v1`), under standard Lean axioms.

## Main declarations

* **Active weight count and pattern factors**: `activeWeightCount`,
  `activeWeightCount_pos_of_isValidWeightPattern`, `randomPatternPaperFactor`,
  `randomPatternFactor`, `randomPatternPaperFactor_eq_randomPatternFactor`,
  `randomPatternFactor_pos`, `prod_randomPatternFactor_pow_eq`,
  `sum_mul_log_randomPatternFactor_eq`, and `theorem8_paper_factor_erratum`.
* **Theorem 5 integrals, Eq. (38), and low-SNR counterexample**:
  `prod_integral_exp_log_randomPatternFactor`, `randomMappingPolarizedErrorProb_le_integral_eq44`,
  `integral_randomPatternTail_I2_le`, `integral_randomPatternTail_I2_gt_of_lt_one`,
  `eq46_factor_lt_one_example`, `theorem8PaperApproxBound`, `theorem8ApproxBound`, and
  `theorem8_counterexample`.
* **Random-mapping logarithmic metric and PDW (Metric 2)**:
  `validWeightPatterns_minWeight_nonempty`, `randomLogUpperMetric`, `randomPdwScore`,
  `log_minWeight_theorem8Approx_sandwich`,
  `log_minWeight_theorem8Approx_sandwich_of_fullDiversity`, and
  `two_mul_randomPdwScore_le_randomLogUpperMetric`.
* **Section VII.A ($L = 1$) and Section VII.B ($N = 16, L = 4$) witnesses**:
  `randomPdwScore_one_eq_blockPdwScore_one`, `polarSubcodeMinWeight_four_fifteen`,
  `polarSpectrum_four_fifteen_sixteen`, `validWeightPatterns_four_four_sixteen`,
  `randomPdwScore_sixteen_four_fifteen`, and
  `two_mul_randomPdwScore_le_randomLogUpperMetric_sixteen_four_fifteen`.

## Source correspondence

* `TSP_Block_Fading_Polar_Spectrum.tex` (`arXiv:2003.13320v1`):
  * Section VI (Theorem 5, Eqs. (35)–(39), Metric 2, Eq. (40)): `activeWeightCount`,
    `randomPatternFactor`, `prod_integral_exp_log_randomPatternFactor`,
    `randomMappingPolarizedErrorProb_le_integral_eq44`, `integral_randomPatternTail_I2_le`,
    `theorem8ApproxBound`, `randomLogUpperMetric`, `randomPdwScore`,
    `log_minWeight_theorem8Approx_sandwich_of_fullDiversity`,
    `two_mul_randomPdwScore_le_randomLogUpperMetric`.
  * Section VII.A (line 663, $L = 1$ bridge): `randomPdwScore_one_eq_blockPdwScore_one`.
  * Section VII.B ($N = 16, L = 4$ witness): `polarSubcodeMinWeight_four_fifteen`,
    `polarSpectrum_four_fifteen_sixteen`, `validWeightPatterns_four_four_sixteen`,
    `randomPdwScore_sixteen_four_fifteen`.

## Formalization notes

* In Theorem 5 (line 604), $C_N^{(i)}(f_v)$ is written with exponent
  $\frac{1}{w f_v}$ ($w = \min(d, M)$), which fails to satisfy
  $\prod_{v=1}^w C_N^{(i)}(f_v)^{f_v} = A_N^{(i)}(d) P_d(\mathbf{f})$ whenever some positive
  block weight has $f_v = 0$ (`theorem8_paper_factor_erratum`). Replacing $w$ by the active
  nonzero-weight count $|\{ v : 0 < f_v \}|$ (`activeWeightCount`) restores the exact product
  decomposition (`prod_randomPatternFactor_pow_eq`).
* In Eq. (38) (lines 623–629), substituting $\ln C_N^{(i)}(f_v) \cdot
  (\gamma_{v,t}/\gamma)$ via $\gamma_{v,t}/\gamma \ge 1$ reverses direction whenever
  $C_N^{(i)}(f_v) < 1$ (`integral_randomPatternTail_I2_gt_of_lt_one`,
  `eq46_factor_lt_one_example`). Moreover, dropping $I_1$ at line 622 makes both
  `theorem8PaperApproxBound` and `theorem8ApproxBound` invalid as general upper bounds
  (`theorem8_counterexample`).
-/

public section

namespace Papers.arxiv_2003_13320

open Finset Matrix MeasureTheory ProbabilityTheory TauCeti

/-! ### 1. Active Weight Count and Pattern Factors (Section VI, Line 604) -/

/-- Number of nonzero positive-weight entries `f v.succ > 0` in a weight pattern
`f : Fin (w + 1) → ℕ`. -/
def activeWeightCount {w : ℕ} (f : Fin (w + 1) → ℕ) : ℕ :=
  #{ v : Fin w | 0 < f v.succ }

/-- Definitional formula for `activeWeightCount`. -/
theorem activeWeightCount_def {w : ℕ} :
    (activeWeightCount : (Fin (w + 1) → ℕ) → ℕ) =
      fun f ↦ #{ v : Fin w | 0 < f v.succ } := by rfl

@[simp, grind =]
theorem activeWeightCount_apply {w : ℕ} (f : Fin (w + 1) → ℕ) :
    activeWeightCount f = #{ v : Fin w | 0 < f v.succ } := by rfl

/-- Any valid weight pattern of positive total weight `0 < d` has `0 < activeWeightCount f`. -/
theorem activeWeightCount_pos_of_isValidWeightPattern {L M d : ℕ} (hd : 0 < d)
    {f : Fin (min d M + 1) → ℕ} (hf : IsValidWeightPattern L M d f) :
    0 < activeWeightCount f := by
  rw [activeWeightCount_apply, Finset.card_pos]
  by_contra hnone
  rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hnone
  have hzero : ∀ v : Fin (min d M), f v.succ = 0 := fun v ↦ by
    have hv := hnone (Finset.mem_univ v)
    omega
  have hsum := (isValidWeightPattern_iff L M d f).mp hf |>.2
  rw [Fin.sum_univ_succ, Fin.val_zero, zero_mul, zero_add] at hsum
  simp [hzero] at hsum
  omega

/-- Literal paper factor $C_N^{(i)}(f_v) = [a \cdot B(L, \mathbf{f}, d)]^{1/(w f_v)}
\binom{M}{v}$ with `w = min d M` (Theorem 5, line 604). -/
noncomputable def randomPatternPaperFactor (L M N d a : ℕ) (f : Fin (min d M + 1) → ℕ)
    (v : Fin (min d M)) : ℝ :=
  ((a : ℝ) * fadingPatternBinom L M N d f) ^
      (1 / (((min d M : ℕ) : ℝ) * (f v.succ : ℝ))) *
    (Nat.choose M (v.1 + 1) : ℝ)

/-- Definitional formula for `randomPatternPaperFactor`. -/
theorem randomPatternPaperFactor_def (L M N d a : ℕ) (f : Fin (min d M + 1) → ℕ) :
    randomPatternPaperFactor L M N d a f = fun v ↦
      ((a : ℝ) * fadingPatternBinom L M N d f) ^
          (1 / (((min d M : ℕ) : ℝ) * (f v.succ : ℝ))) *
        (Nat.choose M (v.1 + 1) : ℝ) := by rfl

@[simp, grind =]
theorem randomPatternPaperFactor_apply (L M N d a : ℕ) (f : Fin (min d M + 1) → ℕ)
    (v : Fin (min d M)) :
    randomPatternPaperFactor L M N d a f v =
      ((a : ℝ) * fadingPatternBinom L M N d f) ^
          (1 / (((min d M : ℕ) : ℝ) * (f v.succ : ℝ))) *
        (Nat.choose M (v.1 + 1) : ℝ) := by rfl

/-- Corrected pattern factor replacing `w = min d M` with `activeWeightCount f` so that the
product over all `v : Fin (min d M)` raised to `f v.succ` recovers `a * fadingPatternProb`. -/
noncomputable def randomPatternFactor (L M N d a : ℕ) (f : Fin (min d M + 1) → ℕ)
    (v : Fin (min d M)) : ℝ :=
  ((a : ℝ) * fadingPatternBinom L M N d f) ^
      (1 / ((activeWeightCount f : ℝ) * (f v.succ : ℝ))) *
    (Nat.choose M (v.1 + 1) : ℝ)

/-- Definitional formula for `randomPatternFactor`. -/
theorem randomPatternFactor_def (L M N d a : ℕ) (f : Fin (min d M + 1) → ℕ) :
    randomPatternFactor L M N d a f = fun v ↦
      ((a : ℝ) * fadingPatternBinom L M N d f) ^
          (1 / ((activeWeightCount f : ℝ) * (f v.succ : ℝ))) *
        (Nat.choose M (v.1 + 1) : ℝ) := by rfl

@[simp, grind =]
theorem randomPatternFactor_apply (L M N d a : ℕ) (f : Fin (min d M + 1) → ℕ)
    (v : Fin (min d M)) :
    randomPatternFactor L M N d a f v =
      ((a : ℝ) * fadingPatternBinom L M N d f) ^
          (1 / ((activeWeightCount f : ℝ) * (f v.succ : ℝ))) *
        (Nat.choose M (v.1 + 1) : ℝ) := by rfl

/-- When every positive block weight `1 ≤ v ≤ min d M` occurs (`0 < f v.succ`),
`randomPatternPaperFactor` agrees with `randomPatternFactor`. -/
theorem randomPatternPaperFactor_eq_randomPatternFactor (L M N d a : ℕ)
    {f : Fin (min d M + 1) → ℕ} (hf : ∀ v : Fin (min d M), 0 < f v.succ) :
    randomPatternPaperFactor L M N d a f = randomPatternFactor L M N d a f := by
  have hact : activeWeightCount f = min d M := by
    rw [activeWeightCount_apply, Finset.filter_true_of_mem (fun v _ ↦ hf v),
      Finset.card_univ, Fintype.card_fin]
  funext v
  rw [randomPatternPaperFactor_apply, randomPatternFactor_apply, hact]

private lemma fadingPatternBinom_pos {L M N d : ℕ} (hdN : d ≤ N)
    (f : Fin (min d M + 1) → ℕ) : 0 < fadingPatternBinom L M N d f := by
  rw [fadingPatternBinom_def]
  have hmult : 0 < Nat.multinomial Finset.univ f := by
    have hspec := Nat.multinomial_spec (Finset.univ : Finset (Fin (min d M + 1))) f
    refine Nat.pos_of_ne_zero fun h0 ↦ ?_
    rw [h0, mul_zero] at hspec
    exact (Nat.factorial_ne_zero _) hspec.symm
  exact div_pos (Nat.cast_pos.mpr hmult) (Nat.cast_pos.mpr (Nat.choose_pos hdN))

/-- Positivity of `randomPatternFactor` for `0 < a` and `d ≤ N`. -/
theorem randomPatternFactor_pos {L M N d a : ℕ} (ha : 0 < a) (hdN : d ≤ N)
    (f : Fin (min d M + 1) → ℕ) (v : Fin (min d M)) :
    0 < randomPatternFactor L M N d a f v := by
  rw [randomPatternFactor_apply]
  have hbase : 0 < (a : ℝ) * fadingPatternBinom L M N d f :=
    mul_pos (Nat.cast_pos.mpr ha) (fadingPatternBinom_pos hdN f)
  have hch : 0 < Nat.choose M (v.1 + 1) := Nat.choose_pos (by omega)
  exact mul_pos (Real.rpow_pos_of_pos hbase _) (Nat.cast_pos.mpr hch)

/-- Exact product decomposition for `randomPatternFactor`:
$\prod_{v=1}^w C_N^{(i)}(f_v)^{f_v} = a \cdot P_d(\mathbf{f})$. -/
theorem prod_randomPatternFactor_pow_eq {L M N d a : ℕ} (ha : 0 < a) (hd : 0 < d) (hdN : d ≤ N)
    {f : Fin (min d M + 1) → ℕ} (hf : IsValidWeightPattern L M d f) :
    ∏ v : Fin (min d M), (randomPatternFactor L M N d a f v) ^ (f v.succ) =
      (a : ℝ) * fadingPatternProb L M N d f := by
  let C : ℝ := (a : ℝ) * fadingPatternBinom L M N d f
  have hC : 0 < C := mul_pos (Nat.cast_pos.mpr ha) (fadingPatternBinom_pos hdN f)
  have hact : 0 < activeWeightCount f := activeWeightCount_pos_of_isValidWeightPattern hd hf
  have hactR : (activeWeightCount f : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hact.ne'
  let S : Finset (Fin (min d M)) := Finset.univ.filter fun v ↦ 0 < f v.succ
  have hterm (v : Fin (min d M)) :
      (randomPatternFactor L M N d a f v) ^ (f v.succ) =
        (if v ∈ S then C ^ (1 / (activeWeightCount f : ℝ)) else 1) *
          (Nat.choose M (v.1 + 1) : ℝ) ^ (f v.succ) := by
    rw [randomPatternFactor_apply, mul_pow]
    congr 1
    by_cases hv : v ∈ S
    · have hfv : 0 < f v.succ := (Finset.mem_filter.mp hv).2
      have hfvR : (f v.succ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hfv.ne'
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hv h), ← Real.rpow_natCast,
        ← Real.rpow_mul hC.le]
      congr 1
      field_simp [hactR, hfvR]
    · have hfv0 : f v.succ = 0 := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hv
        exact hv
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hv), hfv0, pow_zero]
  simp_rw [hterm, Finset.prod_mul_distrib]
  have hprodC : (∏ v : Fin (min d M), if v ∈ S then C ^ (1 / (activeWeightCount f : ℝ)) else 1) =
      C := by
    rw [← Finset.prod_filter (p := fun v : Fin (min d M) ↦ v ∈ S),
      Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.prod_const, ← Real.rpow_natCast,
      ← Real.rpow_mul hC.le, show S.card = activeWeightCount f from rfl,
      one_div_mul_cancel hactR, Real.rpow_one]
  have hprob : fadingPatternProb L M N d f =
      (∏ v : Fin (min d M), (Nat.choose M (v.1 + 1) : ℝ) ^ (f v.succ)) *
        fadingPatternBinom L M N d f := by
    rw [fadingPatternProb_def, Fin.prod_univ_succ, Fin.val_zero,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), one_mul]
    rfl
  rw [hprodC, hprob]
  simp only [C]
  ring

/-- Logarithmic identity for `randomPatternFactor`:
$\sum_{v=1}^w f_v \ln C_N^{(i)}(f_v) = \ln a + \ln B(L, \mathbf{f}, d) +
\sum_{v=1}^w f_v \ln \binom{M}{v}$. -/
theorem sum_mul_log_randomPatternFactor_eq {L M N d a : ℕ} (ha : 0 < a) (hd : 0 < d)
    (hdN : d ≤ N) {f : Fin (min d M + 1) → ℕ} (hf : IsValidWeightPattern L M d f) :
    ∑ v : Fin (min d M), (f v.succ : ℝ) * Real.log (randomPatternFactor L M N d a f v) =
      Real.log (a : ℝ) + Real.log (fadingPatternBinom L M N d f) +
        ∑ v : Fin (min d M), (f v.succ : ℝ) * Real.log (Nat.choose M (v.1 + 1) : ℝ) := by
  have hfac := prod_randomPatternFactor_pow_eq ha hd hdN hf
  have hlog := congrArg Real.log hfac
  have hlhs : Real.log (∏ v : Fin (min d M), (randomPatternFactor L M N d a f v) ^ (f v.succ)) =
      ∑ v : Fin (min d M), (f v.succ : ℝ) * Real.log (randomPatternFactor L M N d a f v) := by
    rw [Real.log_prod fun v _ ↦ pow_ne_zero _ (randomPatternFactor_pos ha hdN f v).ne']
    exact Finset.sum_congr rfl fun v _ ↦ Real.log_pow _ _
  have hbinom := fadingPatternBinom_pos (L := L) (M := M) hdN f
  have hprob : fadingPatternProb L M N d f =
      (∏ v : Fin (min d M), (Nat.choose M (v.1 + 1) : ℝ) ^ (f v.succ)) *
        fadingPatternBinom L M N d f := by
    rw [fadingPatternProb_def, Fin.prod_univ_succ, Fin.val_zero,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), one_mul]
    rfl
  have hprod_ch_pos :
      0 < ∏ v : Fin (min d M), (Nat.choose M (v.1 + 1) : ℝ) ^ (f v.succ) :=
    Finset.prod_pos fun v _ ↦
      pow_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) _
  have hrhs : Real.log ((a : ℝ) * fadingPatternProb L M N d f) =
      Real.log (a : ℝ) + Real.log (fadingPatternBinom L M N d f) +
        ∑ v : Fin (min d M), (f v.succ : ℝ) * Real.log (Nat.choose M (v.1 + 1) : ℝ) := by
    rw [Real.log_mul (Nat.cast_pos.mpr ha).ne' (by rw [hprob]; positivity),
      hprob, Real.log_mul hprod_ch_pos.ne' hbinom.ne',
      Real.log_prod fun v _ ↦ pow_ne_zero _ (Nat.cast_pos.mpr (Nat.choose_pos (by omega))).ne']
    simp_rw [Real.log_pow]
    ring
  rw [hlhs, hrhs] at hlog
  exact hlog

/-- **Pattern-factor witness** (Theorem 5, line 604): at `n = 2, L = 2, M = 2, j = ⟨1, _⟩, d = 2`,
the pattern `f = ![1, 0, 1]` is valid and `0 < polarSpectrum 2 ⟨1, _⟩ 2`, yet the literal
paper factor with `w = min 2 2 = 2` satisfies
$\prod_v C_N^{(i)}(f_v)^{f_v} = \sqrt{4/3} \ne 4/3 = A_4^{(2)}(2) P_2(\mathbf{f})$. -/
theorem theorem8_paper_factor_erratum :
    let f : Fin (min 2 2 + 1) → ℕ := ![1, 0, 1]
    f ∈ validWeightPatterns 2 2 2 ∧
      0 < polarSpectrum 2 ⟨1, by decide⟩ 2 ∧
      ∏ v : Fin (min 2 2),
          (randomPatternPaperFactor 2 2 4 2 (polarSpectrum 2 ⟨1, by decide⟩ 2) f v) ^
            (f v.succ) ≠
        (polarSpectrum 2 ⟨1, by decide⟩ 2 : ℝ) * fadingPatternProb 2 2 4 2 f := by
  intro f
  have hf_mem : f ∈ validWeightPatterns 2 2 2 := by
    rw [mem_validWeightPatterns_iff, isValidWeightPattern_iff]
    constructor <;> decide
  have hwt2 : ∀ x ∈ polarCosetSubcode 2 ⟨1, by decide⟩, hammingNorm x = 2 := by
    intro x hx
    rw [mem_polarCosetSubcode_iff_exists_vecMul] at hx
    obtain ⟨u, hu0, hu1, rfl⟩ := hx
    have hz (a : ZMod 2) : a = 0 ∨ a = 1 := by fin_cases a <;> [left; right] <;> rfl
    have h0 : u 0 = 0 := hu0 ⟨0, by decide⟩ (by decide)
    have h1 : u 1 = 1 := hu1
    have hcol (a b : ZMod 2) (ha : u 2 = a) (hb : u 3 = b) :
        u = ![0, 1, a, b] := by
      ext r; fin_cases r <;> [exact h0; exact h1; exact ha; exact hb]
    have heval (a b : ZMod 2) (k : Fin (2 ^ 2)) :
        ((![0, 1, a, b] : Fin (2 ^ 2) → ZMod 2) ᵥ* polarMatrix 2) k =
          ∑ i : Fin 4, (![0, 1, a, b] : Fin 4 → ZMod 2) i *
            ∏ r : Fin 2,
              if (if k.1.testBit (1 - r.1) then (1 : Fin 2) else 0) ≤
                (if i.1.testBit (1 - r.1) then 1 else 0) then 1 else 0 := by
      rw [Matrix.vecMul, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [polarMatrix_apply]
      congr 1
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      rw [arikanKernel_apply, bitIndexEquiv_apply, bitIndexEquiv_apply]
    rcases hz (u 2) with h2 | h2 <;> rcases hz (u 3) with h3 | h3
    · have hvec : u ᵥ* polarMatrix 2 = ![1, 1, 0, 0] := by
        rw [hcol 0 0 h2 h3]; ext k; rw [heval]; fin_cases k <;> decide
      rw [hvec]; decide
    · have hvec : u ᵥ* polarMatrix 2 = ![0, 0, 1, 1] := by
        rw [hcol 0 1 h2 h3]; ext k; rw [heval]; fin_cases k <;> decide
      rw [hvec]; decide
    · have hvec : u ᵥ* polarMatrix 2 = ![0, 1, 1, 0] := by
        rw [hcol 1 0 h2 h3]; ext k; rw [heval]; fin_cases k <;> decide
      rw [hvec]; decide
    · have hvec : u ᵥ* polarMatrix 2 = ![1, 0, 0, 1] := by
        rw [hcol 1 1 h2 h3]; ext k; rw [heval]; fin_cases k <;> decide
      rw [hvec]; decide
  have hspec : polarSpectrum 2 ⟨1, by decide⟩ 2 = 4 := by
    rw [polarSpectrum_def, Set.weightDistribution_eq_card_filter (Set.toFinite _)]
    have hfilt : (Set.toFinite (polarCosetSubcode 2 ⟨1, by decide⟩)).toFinset.filter
        (fun x ↦ hammingNorm x = 2) =
        (Set.toFinite (polarCosetSubcode 2 ⟨1, by decide⟩)).toFinset :=
      Finset.filter_true_of_mem fun x hx ↦ hwt2 x ((Set.Finite.mem_toFinset _).mp hx)
    rw [hfilt, ← Nat.card_eq_card_finite_toFinset (Set.toFinite _), natCard_polarCosetSubcode]
    norm_num
  have hmult : Nat.multinomial Finset.univ f = 2 := by
    have hspec_m := Nat.multinomial_spec (Finset.univ : Finset (Fin 3)) f
    have hsum : ∑ v : Fin 3, f v = 2 := by decide
    have hprod : ∏ v : Fin 3, Nat.factorial (f v) = 1 := by decide
    rw [hsum, hprod, one_mul] at hspec_m
    exact hspec_m
  have hbinom : fadingPatternBinom 2 2 4 2 f = (1 / 3 : ℝ) := by
    rw [fadingPatternBinom_def, hmult, show Nat.choose 4 2 = 6 by decide]
    norm_num
  have hprob : fadingPatternProb 2 2 4 2 f = (1 / 3 : ℝ) := by
    rw [fadingPatternProb_def, hbinom]
    change (∏ v : Fin 3, if v.1 = 0 then 1 else (Nat.choose 2 v.1 : ℝ) ^ f v) * (1 / 3) = 1 / 3
    rw [Fin.prod_univ_three]
    norm_num [f]
  have hneq : ∏ v : Fin (min 2 2),
        (randomPatternPaperFactor 2 2 4 2 (polarSpectrum 2 ⟨1, by decide⟩ 2) f v) ^
          (f v.succ) ≠
      (polarSpectrum 2 ⟨1, by decide⟩ 2 : ℝ) * fadingPatternProb 2 2 4 2 f := by
    rw [hspec, hprob]
    have hprod_eq : ∏ v : Fin (min 2 2),
          (randomPatternPaperFactor 2 2 4 2 4 f v) ^ (f v.succ) =
        (4 / 3 : ℝ) ^ (1 / 2 : ℝ) := by
      change ∏ v : Fin 2, (randomPatternPaperFactor 2 2 4 2 4 f v) ^ (f v.succ) = _
      rw [Fin.prod_univ_two]
      simp only [randomPatternPaperFactor_apply, hbinom]
      norm_num [f]
    rw [hprod_eq]
    intro hsq
    have h2 := congrArg (· ^ (2 : ℕ)) hsq
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h2
    norm_num at h2
  exact ⟨hf_mem, by rw [hspec]; decide, hneq⟩

/-! ### 2. Eq. (36), Eq. (38) Tail Decomposition, Theorem 5, and Counterexamples -/

private lemma integral_exp_log_mul {C γ d : ℝ} (hC : 0 < C) (hγ : 0 < γ) (_hd : 0 ≤ d) :
    ∫ t in Set.Ioi (0 : ℝ),
        Real.exp (Real.log C - t * d) * ((1 / γ) * Real.exp (-t / γ)) =
      C / (1 + γ * d) := by
  have hk : -(d + 1 / γ) < 0 := neg_neg_of_pos (by positivity)
  have hrew : (fun t : ℝ ↦ Real.exp (Real.log C - t * d) * ((1 / γ) * Real.exp (-t / γ))) =
      fun t : ℝ ↦ (C / γ) * Real.exp (-(d + 1 / γ) * t) := by
    funext t
    calc Real.exp (Real.log C - t * d) * ((1 / γ) * Real.exp (-t / γ))
        = (Real.exp (Real.log C) / γ) * (Real.exp (-(t * d)) * Real.exp (-t / γ)) := by
          rw [sub_eq_add_neg, Real.exp_add]; ring
      _ = (C / γ) * Real.exp (-(d + 1 / γ) * t) := by
          rw [Real.exp_log hC, ← Real.exp_add]; congr 2; ring
  rw [hrew, integral_const_mul, integral_exp_mul_Ioi hk 0]
  simp only [mul_zero, Real.exp_zero]
  field_simp [hγ.ne']
  linarith

/-- **Eq. (36)** product-of-integrals identity (lines 609–612):
$\prod_{v=1}^w \left[\int_0^\infty e^{\ln C_N^{(i)}(f_v) - t v}\frac{1}{\gamma}e^{-t/\gamma}
\,dt\right]^{f_v} = a P_d(\mathbf{f}) \prod_{v=1}^w (1 + v \gamma)^{-f_v}$. -/
theorem prod_integral_exp_log_randomPatternFactor {L M N d a : ℕ} (ha : 0 < a) (hd : 0 < d)
    (hdN : d ≤ N) {f : Fin (min d M + 1) → ℕ} (hf : IsValidWeightPattern L M d f)
    {γ : ℝ} (hγ : 0 < γ) :
    ∏ v : Fin (min d M),
        (∫ t in Set.Ioi (0 : ℝ),
          Real.exp (Real.log (randomPatternFactor L M N d a f v) - t * (v.1 + 1 : ℝ)) *
            ((1 / γ) * Real.exp (-t / γ))) ^ (f v.succ) =
      (a : ℝ) * fadingPatternProb L M N d f *
        ∏ v : Fin (min d M + 1),
          if v.1 = 0 then 1 else (1 / ((v.1 : ℝ) * γ + 1)) ^ (f v) := by
  have hfac (v : Fin (min d M)) :
      (∫ t in Set.Ioi (0 : ℝ),
        Real.exp (Real.log (randomPatternFactor L M N d a f v) - t * (v.1 + 1 : ℝ)) *
          ((1 / γ) * Real.exp (-t / γ))) ^ (f v.succ) =
        (randomPatternFactor L M N d a f v) ^ (f v.succ) *
          (1 / ((v.1 + 1 : ℝ) * γ + 1)) ^ (f v.succ) := by
    rw [integral_exp_log_mul (randomPatternFactor_pos ha hdN f v) hγ (by positivity),
      div_eq_mul_one_div, mul_pow]
    congr 2; ring_nf
  simp_rw [hfac, Finset.prod_mul_distrib, prod_randomPatternFactor_pow_eq ha hd hdN hf]
  congr 1
  rw [Fin.prod_univ_succ, Fin.val_zero, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), one_mul]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  rw [Fin.val_succ, Nat.cast_add, Nat.cast_one,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero _))]

/-- **Eq. (36)** (lines 609–612): upper bound on
`randomMappingPolarizedErrorProb` expressed via the single-exponential integrals of
`randomPatternFactor`. -/
theorem randomMappingPolarizedErrorProb_le_integral_eq44 {n L M : ℕ} (hN : L * M = 2 ^ n)
    {Es N0 : ℝ} (hEs : 0 < Es) (hN0 : 0 < N0) (j : Fin (2 ^ n)) :
    randomMappingPolarizedErrorProb hN Es N0 j ≤
      ∑ d ∈ (Finset.Icc (polarSubcodeMinWeight n j) (2 ^ n)).filter
          (fun d ↦ 0 < polarSpectrum n j d),
        ∑ f ∈ validWeightPatterns L M d,
          ∏ v : Fin (min d M),
            (∫ t in Set.Ioi (0 : ℝ),
              Real.exp (Real.log (randomPatternFactor L M (2 ^ n) d (polarSpectrum n j d) f v) -
                  t * (v.1 + 1 : ℝ)) *
                ((1 / (Es / N0)) * Real.exp (-t / (Es / N0)))) ^ (f v.succ) := by
  refine (randomMappingPolarizedErrorProb_le hN hEs.le hN0 j).trans (le_of_eq ?_)
  let g : ℕ → ℝ := fun d ↦ ∑ f ∈ validWeightPatterns L M d,
    (polarSpectrum n j d : ℝ) * fadingPatternProb L M (2 ^ n) d f *
      ∏ v : Fin (min d M + 1),
        if v.1 = 0 then 1 else (1 / ((v.1 : ℝ) * (Es / N0) + 1)) ^ (f v)
  change ∑ d ∈ Finset.Icc (polarSubcodeMinWeight n j) (2 ^ n), g d = _
  rw [← Finset.sum_filter_ne_zero]
  have hfilt : (Finset.Icc (polarSubcodeMinWeight n j) (2 ^ n)).filter (fun d ↦ g d ≠ 0) ⊆
      (Finset.Icc (polarSubcodeMinWeight n j) (2 ^ n)).filter
        (fun d ↦ 0 < polarSpectrum n j d) := by
    intro d hd
    rw [Finset.mem_filter] at hd ⊢
    refine ⟨hd.1, Nat.pos_of_ne_zero fun h0 ↦ hd.2 ?_⟩
    simp [g, h0]
  have hsub : ∑ d ∈ (Finset.Icc (polarSubcodeMinWeight n j) (2 ^ n)).filter (fun d ↦ g d ≠ 0),
        g d =
      ∑ d ∈ (Finset.Icc (polarSubcodeMinWeight n j) (2 ^ n)).filter
          (fun d ↦ 0 < polarSpectrum n j d), g d := by
    refine Finset.sum_subset hfilt fun d hd hnot ↦ ?_
    rw [Finset.mem_filter] at hd hnot
    by_contra hne
    exact hnot ⟨hd.1, hne⟩
  rw [hsub]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [Finset.mem_filter, Finset.mem_Icc] at hd
  have hd_pos : 0 < d := lt_of_lt_of_le (polarSubcodeMinWeight_pos n j) hd.1.1
  refine Finset.sum_congr rfl fun f hf ↦ ?_
  rw [prod_integral_exp_log_randomPatternFactor hd.2 hd_pos hd.1.2
    (mem_validWeightPatterns_iff.mp hf) (div_pos hEs hN0)]

/-- **Eq. (38)** (lines 623–628) when `1 ≤ C`: for `0 < γ` and
`0 < 1 + γ * (v.1 + 1) - Real.log C`,
$I_2 \le \exp(-(1 + \gamma (v + 1) - \ln C)) / (1 + \gamma (v + 1) - \ln C)$. -/
theorem integral_randomPatternTail_I2_le {w : ℕ} (v : Fin w) {γ C : ℝ} (hγ : 0 < γ)
    (hC : 1 ≤ C) (hpos : 0 < 1 + γ * (v.1 + 1 : ℝ) - Real.log C) :
    ∫ t in Set.Ioi γ, (1 / γ) * Real.exp (Real.log C - t * ((v.1 + 1 : ℝ) + 1 / γ)) ≤
      Real.exp (-(1 + γ * (v.1 + 1 : ℝ) - Real.log C)) /
        (1 + γ * (v.1 + 1 : ℝ) - Real.log C) := by
  have hpos' : 0 < γ * (v.1 + 1 : ℝ) + 1 - Real.log C := by linarith
  have h := integral_blockTail_I2_le hγ (Real.log_nonneg hC) hpos'
  simpa only [show γ * (v.1 + 1 : ℝ) + 1 - Real.log C =
    1 + γ * (v.1 + 1 : ℝ) - Real.log C by ring] using h

/-- **Reversal of Eq. (38)** (lines 623–629): whenever `0 < C < 1` (so
$\ln C < 0$), the inequality in Eq. (38) reverses strictly:
$\exp(-(1 + \gamma (v + 1) - \ln C)) / (1 + \gamma (v + 1) - \ln C) < I_2$. -/
theorem integral_randomPatternTail_I2_gt_of_lt_one {w : ℕ} (v : Fin w) {γ C : ℝ} (hγ : 0 < γ)
    (hC0 : 0 < C) (hC1 : C < 1) :
    Real.exp (-(1 + γ * (v.1 + 1 : ℝ) - Real.log C)) /
        (1 + γ * (v.1 + 1 : ℝ) - Real.log C) <
      ∫ t in Set.Ioi γ, (1 / γ) * Real.exp (Real.log C - t * ((v.1 + 1 : ℝ) + 1 / γ)) := by
  have hI2 := integral_blockTail_I2 (Real.log C) hγ (d := (v.1 + 1 : ℝ)) (by positivity)
  have hlog : Real.log C < 0 := Real.log_neg hC0 hC1
  have hnum : Real.exp (Real.log C) * Real.exp (-(γ * (v.1 + 1 : ℝ) + 1)) =
      Real.exp (-(1 + γ * (v.1 + 1 : ℝ) - Real.log C)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hI2, hnum]
  have hden1 : 0 < γ * (v.1 + 1 : ℝ) + 1 := by positivity
  have hden2 : γ * (v.1 + 1 : ℝ) + 1 < 1 + γ * (v.1 + 1 : ℝ) - Real.log C := by linarith
  exact div_lt_div_of_pos_left (Real.exp_pos _) hden1 hden2

/-- Concrete polar-code witness for `C < 1` in Eq. (38): at `n = 2, L = 2, M = 2, j = ⟨2, _⟩,
d = 2, f = ![1, 0, 1]`, we have `polarSpectrum 2 ⟨2, _⟩ 2 = 2`,
`randomPatternFactor 2 2 4 2 2 f ⟨1, _⟩ = 2 / 3 < 1`, and
`randomPatternPaperFactor 2 2 4 2 2 f ⟨1, _⟩ = √(2 / 3) < 1`. -/
theorem eq46_factor_lt_one_example :
    let f : Fin (min 2 2 + 1) → ℕ := ![1, 0, 1]
    polarSpectrum 2 ⟨2, by decide⟩ 2 = 2 ∧
      randomPatternFactor 2 2 4 2 2 f ⟨1, by decide⟩ = 2 / 3 ∧
      randomPatternFactor 2 2 4 2 2 f ⟨1, by decide⟩ < 1 ∧
      randomPatternPaperFactor 2 2 4 2 2 f ⟨1, by decide⟩ = √(2 / 3) ∧
      randomPatternPaperFactor 2 2 4 2 2 f ⟨1, by decide⟩ < 1 := by
  intro f
  have hwt2 : ∀ x ∈ polarCosetSubcode 2 ⟨2, by decide⟩, hammingNorm x = 2 := by
    intro x hx
    rw [mem_polarCosetSubcode_iff_exists_vecMul] at hx
    obtain ⟨u, hu0, hu1, rfl⟩ := hx
    have hz (a : ZMod 2) : a = 0 ∨ a = 1 := by fin_cases a <;> [left; right] <;> rfl
    have h0 : u 0 = 0 := hu0 ⟨0, by decide⟩ (by decide)
    have h1 : u 1 = 0 := hu0 ⟨1, by decide⟩ (by decide)
    have h2 : u 2 = 1 := hu1
    have hcol (a : ZMod 2) (ha : u 3 = a) : u = ![0, 0, 1, a] := by
      ext r; fin_cases r <;> [exact h0; exact h1; exact h2; exact ha]
    have heval (a : ZMod 2) (k : Fin (2 ^ 2)) :
        ((![0, 0, 1, a] : Fin (2 ^ 2) → ZMod 2) ᵥ* polarMatrix 2) k =
          ∑ i : Fin 4, (![0, 0, 1, a] : Fin 4 → ZMod 2) i *
            ∏ r : Fin 2,
              if (if k.1.testBit (1 - r.1) then (1 : Fin 2) else 0) ≤
                (if i.1.testBit (1 - r.1) then 1 else 0) then 1 else 0 := by
      rw [Matrix.vecMul, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [polarMatrix_apply]
      congr 1
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      rw [arikanKernel_apply, bitIndexEquiv_apply, bitIndexEquiv_apply]
    rcases hz (u 3) with h3 | h3
    · have hvec : u ᵥ* polarMatrix 2 = ![1, 0, 1, 0] := by
        rw [hcol 0 h3]; ext k; rw [heval]; fin_cases k <;> decide
      rw [hvec]; decide
    · have hvec : u ᵥ* polarMatrix 2 = ![0, 1, 0, 1] := by
        rw [hcol 1 h3]; ext k; rw [heval]; fin_cases k <;> decide
      rw [hvec]; decide
  have hspec : polarSpectrum 2 ⟨2, by decide⟩ 2 = 2 := by
    rw [polarSpectrum_def, Set.weightDistribution_eq_card_filter (Set.toFinite _)]
    have hfilt : (Set.toFinite (polarCosetSubcode 2 ⟨2, by decide⟩)).toFinset.filter
        (fun x ↦ hammingNorm x = 2) =
        (Set.toFinite (polarCosetSubcode 2 ⟨2, by decide⟩)).toFinset :=
      Finset.filter_true_of_mem fun x hx ↦ hwt2 x ((Set.Finite.mem_toFinset _).mp hx)
    rw [hfilt, ← Nat.card_eq_card_finite_toFinset (Set.toFinite _), natCard_polarCosetSubcode]
    norm_num
  have hmult : Nat.multinomial Finset.univ f = 2 := by
    have hspec_m := Nat.multinomial_spec (Finset.univ : Finset (Fin 3)) f
    have hsum : ∑ v : Fin 3, f v = 2 := by decide
    have hprod : ∏ v : Fin 3, Nat.factorial (f v) = 1 := by decide
    rw [hsum, hprod, one_mul] at hspec_m
    exact hspec_m
  have hbinom : fadingPatternBinom 2 2 4 2 f = (1 / 3 : ℝ) := by
    rw [fadingPatternBinom_def, hmult, show Nat.choose 4 2 = 6 by decide]
    norm_num
  have hact : activeWeightCount f = 1 := by decide
  have hfac : randomPatternFactor 2 2 4 2 2 f ⟨1, by decide⟩ = 2 / 3 := by
    rw [randomPatternFactor_apply, hact, hbinom]
    norm_num [f]
  have hpfac : randomPatternPaperFactor 2 2 4 2 2 f ⟨1, by decide⟩ = √(2 / 3) := by
    rw [randomPatternPaperFactor_apply, hbinom]
    norm_num [f, Real.sqrt_eq_rpow]
  have hlt1 : (2 / 3 : ℝ) < 1 := by norm_num
  have hlt2 : √(2 / 3 : ℝ) < 1 := by
    rw [Real.sqrt_lt' one_pos]
    norm_num
  exact ⟨hspec, hfac, hfac ▸ hlt1, hpfac, hpfac ▸ hlt2⟩

/-- Literal Theorem 5 approximation expression (Eq. (35), line 602), using
`randomPatternPaperFactor`. -/
noncomputable def theorem8PaperApproxBound (n L M : ℕ) (_hN : L * M = 2 ^ n) (Es N0 : ℝ)
    (j : Fin (2 ^ n)) : ℝ :=
  ∑ d ∈ (Finset.Icc (polarSubcodeMinWeight n j) (2 ^ n)).filter
      (fun d ↦ 0 < polarSpectrum n j d),
    ∑ f ∈ validWeightPatterns L M d,
      ∏ v : Fin (min d M),
        (Real.exp (-(1 + (v.1 + 1 : ℝ) * (Es / N0) -
            Real.log (randomPatternPaperFactor L M (2 ^ n) d (polarSpectrum n j d) f v))) /
          (1 + (v.1 + 1 : ℝ) * (Es / N0) -
            Real.log (randomPatternPaperFactor L M (2 ^ n) d (polarSpectrum n j d) f v))) ^
          (f v.succ)

/-- Definitional formula for `theorem8PaperApproxBound`. -/
theorem theorem8PaperApproxBound_def (n L M : ℕ) (hN : L * M = 2 ^ n) (Es N0 : ℝ)
    (j : Fin (2 ^ n)) :
    theorem8PaperApproxBound n L M hN Es N0 j =
      ∑ d ∈ (Finset.Icc (polarSubcodeMinWeight n j) (2 ^ n)).filter
          (fun d ↦ 0 < polarSpectrum n j d),
        ∑ f ∈ validWeightPatterns L M d,
          ∏ v : Fin (min d M),
            (Real.exp (-(1 + (v.1 + 1 : ℝ) * (Es / N0) -
                Real.log (randomPatternPaperFactor L M (2 ^ n) d (polarSpectrum n j d) f v))) /
              (1 + (v.1 + 1 : ℝ) * (Es / N0) -
                Real.log (randomPatternPaperFactor L M (2 ^ n) d (polarSpectrum n j d) f v))) ^
              (f v.succ) := by rfl

/-- Corrected Theorem 5 approximation expression (Eq. (35), line 602), using
`randomPatternFactor`. -/
noncomputable def theorem8ApproxBound (n L M : ℕ) (_hN : L * M = 2 ^ n) (Es N0 : ℝ)
    (j : Fin (2 ^ n)) : ℝ :=
  ∑ d ∈ (Finset.Icc (polarSubcodeMinWeight n j) (2 ^ n)).filter
      (fun d ↦ 0 < polarSpectrum n j d),
    ∑ f ∈ validWeightPatterns L M d,
      ∏ v : Fin (min d M),
        (Real.exp (-(1 + (v.1 + 1 : ℝ) * (Es / N0) -
            Real.log (randomPatternFactor L M (2 ^ n) d (polarSpectrum n j d) f v))) /
          (1 + (v.1 + 1 : ℝ) * (Es / N0) -
            Real.log (randomPatternFactor L M (2 ^ n) d (polarSpectrum n j d) f v))) ^
          (f v.succ)

/-- Definitional formula for `theorem8ApproxBound`. -/
theorem theorem8ApproxBound_def (n L M : ℕ) (hN : L * M = 2 ^ n) (Es N0 : ℝ)
    (j : Fin (2 ^ n)) :
    theorem8ApproxBound n L M hN Es N0 j =
      ∑ d ∈ (Finset.Icc (polarSubcodeMinWeight n j) (2 ^ n)).filter
          (fun d ↦ 0 < polarSpectrum n j d),
        ∑ f ∈ validWeightPatterns L M d,
          ∏ v : Fin (min d M),
            (Real.exp (-(1 + (v.1 + 1 : ℝ) * (Es / N0) -
                Real.log (randomPatternFactor L M (2 ^ n) d (polarSpectrum n j d) f v))) /
              (1 + (v.1 + 1 : ℝ) * (Es / N0) -
                Real.log (randomPatternFactor L M (2 ^ n) d (polarSpectrum n j d) f v))) ^
              (f v.succ) := by rfl

/-- **Counterexample to Theorem 5 as an upper bound** (Section VI, lines 599–622):
at $n = 1, L = 2, M = 1, j = \langle 1, \cdot \rangle, E_s = 1, N_0 = 100$, both
`theorem8PaperApproxBound` and `theorem8ApproxBound` are strictly less than
`randomMappingPolarizedErrorProb`. -/
theorem theorem8_counterexample :
    let hN : 2 * 1 = 2 ^ 1 := by decide
    theorem8PaperApproxBound 1 2 1 hN 1 100 ⟨1, by decide⟩ <
        randomMappingPolarizedErrorProb hN 1 100 ⟨1, by decide⟩ ∧
      theorem8ApproxBound 1 2 1 hN 1 100 ⟨1, by decide⟩ <
        randomMappingPolarizedErrorProb hN 1 100 ⟨1, by decide⟩ := by
  intro hN
  have hvec_one (u : Fin (2 ^ 1) → ZMod 2) (hu0 : u ⟨0, by decide⟩ = 0)
      (hu1 : u ⟨1, by decide⟩ = 1) : u ᵥ* polarMatrix 1 = (1 : Fin (2 ^ 1) → ZMod 2) := by
    ext k; rw [Matrix.vecMul, dotProduct]
    change ∑ i : Fin 2, u i * polarMatrix 1 i k = (1 : Fin (2 ^ 1) → ZMod 2) k
    rw [Fin.sum_univ_two, polarMatrix_one, polarMatrix_one]
    have hu0' : u 0 = 0 := hu0
    have hu1' : u 1 = 1 := hu1
    rw [hu0', hu1']
    fin_cases k <;> simp [arikanKernel_apply]
  have hlik_eq (perm : Equiv.Perm (Fin (2 ^ 1))) (α : Fin 2 → ℝ) (y : Fin 2 × Fin 1 → ℝ)
      (b : ZMod 2) :
      polarizedLikelihood hN perm 1 100 α y ⟨1, by decide⟩ 0 b =
        polarizedLikelihood hN (Equiv.refl _) 1 100 α y ⟨1, by decide⟩ 0 b := by
    rw [polarizedLikelihood_def, polarizedLikelihood_def]
    congr 1
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hw_eq : w.1 ᵥ* polarMatrix 1 = if b = 0 then 0 else (1 : Fin (2 ^ 1) → ZMod 2) := by
      split_ifs with hb
      · have hw0 : w.1 = 0 := funext fun r ↦ by
          fin_cases r <;> [exact w.2.1 ⟨0, by decide⟩ (by decide); exact w.2.2.trans hb]
        rw [hw0, Matrix.zero_vecMul]
      · have hb1 : b = 1 := by
          have : b = 0 ∨ b = 1 := by fin_cases b <;> [left; right] <;> rfl
          exact this.resolve_left hb
        exact hvec_one w.1 (w.2.1 ⟨0, by decide⟩ (by decide)) (w.2.2.trans hb1)
    rw [hw_eq]
    split_ifs
    · simp
    · have h1 : interleavedWord perm (1 : Fin (2 ^ 1) → ZMod 2) = 1 := by ext; simp
      rw [h1, interleavedWord_refl]
  have hinter (perm : Equiv.Perm (Fin (2 ^ 1))) :
      interleavedPolarizedErrorProb hN perm 1 100 ⟨1, by decide⟩ =
        polarizedChannelErrorProb hN 1 100 ⟨1, by decide⟩ := by
    rw [polarizedChannelErrorProb_def, interleavedPolarizedErrorProb_def,
      interleavedPolarizedErrorProb_def]
    refine integral_congr_ae (.of_forall fun α ↦ ?_)
    dsimp only
    rw [condPolarizedErrorProb_def, condPolarizedErrorProb_def]
    congr 1
    ext y
    simp only [mem_polarizedBitErrorSet_iff, hlik_eq perm α y 0, hlik_eq perm α y 1]
  have hrand_eq : randomMappingPolarizedErrorProb hN 1 100 ⟨1, by decide⟩ =
      polarizedChannelErrorProb hN 1 100 ⟨1, by decide⟩ := by
    rw [randomMappingPolarizedErrorProb_def]
    simp_rw [hinter, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul]
    have hfac : (Nat.factorial (2 ^ 1) : ℝ) ≠ 0 := by norm_num
    field_simp [hfac]
  have hc_mem : (1 : Fin (2 ^ 1) → ZMod 2) ∈ polarCosetSubcode 1 ⟨1, by decide⟩ := by
    rw [mem_polarCosetSubcode_iff_exists_vecMul]
    exact ⟨fun r ↦ if r.1 = 0 then 0 else 1, fun r hr ↦ by fin_cases r <;> [rfl; simp at hr],
      rfl, hvec_one _ rfl rfl⟩
  have hj_coset : (Set.toFinite (polarCosetSubcode 1 ⟨1, by decide⟩)).toFinset =
      {(1 : Fin (2 ^ 1) → ZMod 2)} := by
    ext x; rw [Set.Finite.mem_toFinset, mem_polarCosetSubcode_iff_exists_vecMul,
      Finset.mem_singleton]
    exact ⟨fun ⟨u, hu0, hu1, h⟩ ↦ h ▸ hvec_one u (hu0 ⟨0, by decide⟩ (by decide)) hu1,
      fun h ↦ h ▸ mem_polarCosetSubcode_iff_exists_vecMul.mp hc_mem⟩
  have hminwt : polarSubcodeMinWeight 1 ⟨1, by decide⟩ = 2 := by
    refine le_antisymm ((polarSubcodeMinWeight_le_of_mem hc_mem).trans_eq (by decide)) ?_
    obtain ⟨x, hx, hxwt⟩ := exists_mem_polarCosetSubcode_hammingNorm_eq 1 ⟨1, by decide⟩
    rw [← Set.Finite.mem_toFinset (Set.toFinite _), hj_coset, Finset.mem_singleton] at hx
    rw [← hxwt, hx]; decide
  have hspec2 : polarSpectrum 1 ⟨1, by decide⟩ 2 = 1 := by
    rw [polarSpectrum_def, Set.weightDistribution_eq_card_filter (Set.toFinite _), hj_coset,
      Finset.filter_singleton, ite_eq_left_iff.mpr fun h ↦ absurd (by decide) h,
      Finset.card_singleton]
  have hpat : validWeightPatterns 2 1 2 = {![0, 2]} := by
    ext f
    rw [mem_validWeightPatterns_iff, isValidWeightPattern_iff, Finset.mem_singleton]
    refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun h ↦ h ▸ ⟨by decide, by decide⟩⟩
    change ∑ v : Fin 2, f v = 2 at h1
    change ∑ v : Fin 2, v.1 * f v = 2 at h2
    rw [Fin.sum_univ_two] at h1 h2
    ext v; fin_cases v <;> [change f 0 = 0; change f 1 = 2] <;> omega
  have hsplit11 : splitPolarSpectrum 1 2 1 hN ⟨1, by decide⟩ ![1, 1] = 1 := by
    have hbwt1 : blockWeightVec hN (1 : Fin (2 ^ 1) → ZMod 2) = ![1, 1] := by
      ext l; rw [blockWeightVec_apply]
      have hslice : blockSlice hN (1 : Fin (2 ^ 1) → ZMod 2) l = (1 : Fin 1 → ZMod 2) := by
        ext m; simp [blockSlice_apply]
      rw [hslice]; fin_cases l <;> decide
    rw [splitPolarSpectrum_def, multiBlockWeightDistribution_eq_card_filter, hj_coset,
      Finset.filter_singleton, ite_eq_left_iff.mpr fun h ↦ absurd hbwt1 h, Finset.card_singleton]
  have hmult : Nat.multinomial Finset.univ (![0, 2] : Fin (min 2 1 + 1) → ℕ) = 1 := by
    have hspec_m := Nat.multinomial_spec (Finset.univ : Finset (Fin (min 2 1 + 1))) ![0, 2]
    have hsum : ∑ v : Fin (min 2 1 + 1), (![0, 2] : Fin (min 2 1 + 1) → ℕ) v = 2 := by decide
    have hprod : ∏ v : Fin (min 2 1 + 1),
        Nat.factorial ((![0, 2] : Fin (min 2 1 + 1) → ℕ) v) = 2 := by decide
    rw [hsum, hprod, mul_comm] at hspec_m
    exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2) (hspec_m.trans (by decide))
  have hbinom : fadingPatternBinom 2 1 (2 ^ 1) 2 ![0, 2] = 1 := by
    rw [fadingPatternBinom_def, hmult, show Nat.choose (2 ^ 1) 2 = 1 by decide]
    norm_num
  have happrox_eq3 : theorem8ApproxBound 1 2 1 hN 1 100 ⟨1, by decide⟩ =
      theorem3ApproxBound 1 2 1 hN 1 100 ⟨1, by decide⟩ := by
    have hfilt3 : (Fintype.piFinset fun _ : Fin 2 ↦ Finset.range (1 + 1)).filter
        (fun w ↦ ∑ l : Fin 2, w l = 2 ∧ 0 < splitPolarSpectrum 1 2 1 hN ⟨1, by decide⟩ w) =
        {![1, 1]} := by
      ext w
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Finset.mem_singleton]
      refine ⟨fun ⟨hrng, hsum, _⟩ ↦ ?_, fun h ↦ h ▸ ⟨fun l ↦ by fin_cases l <;> decide,
        by decide, by rw [hsplit11]; decide⟩⟩
      have h0 := hrng 0; have h1 := hrng 1; rw [Fin.sum_univ_two] at hsum
      ext l; fin_cases l <;> [change w 0 = 1; change w 1 = 1] <;> omega
    have hfilt8 : (Finset.Icc (polarSubcodeMinWeight 1 ⟨1, by decide⟩) (2 ^ 1)).filter
        (fun d ↦ 0 < polarSpectrum 1 ⟨1, by decide⟩ d) = {2} := by
      rw [hminwt, show Finset.Icc 2 (2 ^ 1) = {2} by decide, Finset.filter_singleton,
        ite_eq_left_iff.mpr fun h ↦ absurd (by rw [hspec2]; decide) h]
    rw [theorem8ApproxBound_def, theorem3ApproxBound_def, hfilt8, hminwt,
      show Finset.Icc 2 (2 ^ 1) = {2} by decide, Finset.sum_singleton, Finset.sum_singleton,
      hpat, hfilt3, Finset.sum_singleton, Finset.sum_singleton, hspec2, hsplit11]
    have hact : activeWeightCount (![0, 2] : Fin (min 2 1 + 1) → ℕ) = 1 := by decide
    change (∏ v : Fin 1, _) = _
    rw [Fin.prod_univ_one, Fin.prod_univ_two]
    simp only [randomPatternFactor_apply, hact, hbinom, Matrix.cons_val_one,
      Matrix.cons_val_zero, blockSpecLogScaled_apply, Real.log_one, mul_zero, sub_zero,
      Nat.cast_one, mul_one, Real.one_rpow]
    norm_num [← pow_two]
  have hpaper_eq : theorem8PaperApproxBound 1 2 1 hN 1 100 ⟨1, by decide⟩ =
      theorem8ApproxBound 1 2 1 hN 1 100 ⟨1, by decide⟩ := by
    rw [theorem8PaperApproxBound_def, theorem8ApproxBound_def]
    refine Finset.sum_congr rfl fun d hd ↦ Finset.sum_congr rfl fun f hf ↦ ?_
    have hd2 : d = 2 := by
      rw [Finset.mem_filter, Finset.mem_Icc, hminwt] at hd
      omega
    subst hd2
    rw [hpat, Finset.mem_singleton] at hf
    subst hf
    rw [randomPatternPaperFactor_eq_randomPatternFactor 2 1 (2 ^ 1) 2 _
      (fun v ↦ by fin_cases v; decide)]
  have h3 := theorem3_counterexample
  dsimp only at h3
  have hgoal : theorem8ApproxBound 1 2 1 hN 1 100 ⟨1, by decide⟩ <
      randomMappingPolarizedErrorProb hN 1 100 ⟨1, by decide⟩ := by
    rw [happrox_eq3, hrand_eq]
    convert h3
  exact ⟨hpaper_eq ▸ hgoal, hgoal⟩

/-! ### 3. Random-Mapping Logarithmic Metric, Metric 2 (Eq. (40)), and Sandwiches -/

private lemma polarSpectrum_minWeight_pos (n : ℕ) (j : Fin (2 ^ n)) :
    0 < polarSpectrum n j (polarSubcodeMinWeight n j) := by
  obtain ⟨x, hx, hwt⟩ := exists_mem_polarCosetSubcode_hammingNorm_eq n j
  rw [polarSpectrum_def]
  exact Nat.pos_of_ne_zero
    ((Set.weightDistribution_ne_zero_iff (Set.toFinite _)).mpr ⟨x, hx, hwt⟩)

private lemma polarSubcodeMinWeight_le_two_pow (n : ℕ) (j : Fin (2 ^ n)) :
    polarSubcodeMinWeight n j ≤ 2 ^ n := by
  obtain ⟨x, _, hwt⟩ := exists_mem_polarCosetSubcode_hammingNorm_eq n j
  rw [← hwt]
  simpa using hammingNorm_le_card_fintype (x := x)

/-- `validWeightPatterns L M (polarSubcodeMinWeight n j)` is nonempty whenever `L * M = 2 ^ n`. -/
theorem validWeightPatterns_minWeight_nonempty (n L M : ℕ) (hN : L * M = 2 ^ n)
    (j : Fin (2 ^ n)) :
    (validWeightPatterns L M (polarSubcodeMinWeight n j)).Nonempty := by
  obtain ⟨x, _, hwt⟩ := exists_mem_polarCosetSubcode_hammingNorm_eq n j
  exact ⟨blockWeightPattern hN (polarSubcodeMinWeight n j) x,
    blockWeightPattern_mem_validWeightPatterns hN hwt⟩

/-- Unsimplified random-mapping logarithmic metric (Section VI, lines 636–639) using
`randomPatternFactor`. -/
noncomputable def randomLogUpperMetric (n L M : ℕ) (hN : L * M = 2 ^ n) (Es N0 : ℝ)
    (j : Fin (2 ^ n)) : ℝ :=
  let dmin := polarSubcodeMinWeight n j
  let a := polarSpectrum n j dmin
  (validWeightPatterns L M dmin).sup' (validWeightPatterns_minWeight_nonempty n L M hN j)
    fun f ↦
      ∑ v : Fin (min dmin M),
          (f v.succ : ℝ) * Real.log (randomPatternFactor L M (2 ^ n) dmin a f v) -
        (dmin : ℝ) * (Es / N0) -
        ∑ v : Fin (min dmin M),
          (f v.succ : ℝ) *
            Real.log (1 + (v.1 + 1 : ℝ) * (Es / N0) -
              Real.log (randomPatternFactor L M (2 ^ n) dmin a f v))

/-- Definitional formula for `randomLogUpperMetric`. -/
theorem randomLogUpperMetric_def (n L M : ℕ) (hN : L * M = 2 ^ n) (Es N0 : ℝ)
    (j : Fin (2 ^ n)) :
    randomLogUpperMetric n L M hN Es N0 j =
      (validWeightPatterns L M (polarSubcodeMinWeight n j)).sup'
        (validWeightPatterns_minWeight_nonempty n L M hN j)
        fun f ↦
          ∑ v : Fin (min (polarSubcodeMinWeight n j) M),
              (f v.succ : ℝ) *
                Real.log (randomPatternFactor L M (2 ^ n) (polarSubcodeMinWeight n j)
                  (polarSpectrum n j (polarSubcodeMinWeight n j)) f v) -
            (polarSubcodeMinWeight n j : ℝ) * (Es / N0) -
            ∑ v : Fin (min (polarSubcodeMinWeight n j) M),
              (f v.succ : ℝ) *
                Real.log (1 + (v.1 + 1 : ℝ) * (Es / N0) -
                  Real.log (randomPatternFactor L M (2 ^ n) (polarSubcodeMinWeight n j)
                    (polarSpectrum n j (polarSubcodeMinWeight n j)) f v)) := by rfl

/-- **Random-mapping Polarized Diversity Weight (PDW)** (Metric 2, Eq. (40),
lines 649–650):
$\mathrm{PDW}_N^{(i)} = \max_{\mathbf{f},\,\sum_v v f_v = d_{\min}^{(i)}}
[L_N^{(i)}(d_{\min}^{(i)}) + \ln B(L, \mathbf{f}, d_{\min}^{(i)}) +
\sum_{v=1}^w f_v \ln \binom{M}{v} - d_{\min}^{(i)} E_s / N_0]$. -/
noncomputable def randomPdwScore (n L M : ℕ) (hN : L * M = 2 ^ n) (Es N0 : ℝ)
    (j : Fin (2 ^ n)) : ℝ :=
  let dmin := polarSubcodeMinWeight n j
  let a := polarSpectrum n j dmin
  (validWeightPatterns L M dmin).sup' (validWeightPatterns_minWeight_nonempty n L M hN j)
    fun f ↦
      Real.log (a : ℝ) + Real.log (fadingPatternBinom L M (2 ^ n) dmin f) +
        ∑ v : Fin (min dmin M), (f v.succ : ℝ) * Real.log (Nat.choose M (v.1 + 1) : ℝ) -
        (dmin : ℝ) * (Es / N0)

/-- Definitional formula for `randomPdwScore`. -/
theorem randomPdwScore_def (n L M : ℕ) (hN : L * M = 2 ^ n) (Es N0 : ℝ) (j : Fin (2 ^ n)) :
    randomPdwScore n L M hN Es N0 j =
      (validWeightPatterns L M (polarSubcodeMinWeight n j)).sup'
        (validWeightPatterns_minWeight_nonempty n L M hN j)
        fun f ↦
          Real.log (polarSpectrum n j (polarSubcodeMinWeight n j) : ℝ) +
            Real.log (fadingPatternBinom L M (2 ^ n) (polarSubcodeMinWeight n j) f) +
            ∑ v : Fin (min (polarSubcodeMinWeight n j) M),
              (f v.succ : ℝ) * Real.log (Nat.choose M (v.1 + 1) : ℝ) -
            (polarSubcodeMinWeight n j : ℝ) * (Es / N0) := by rfl

private lemma sum_succ_mul_of_isValidWeightPattern {L M d : ℕ} {f : Fin (min d M + 1) → ℕ}
    (hf : IsValidWeightPattern L M d f) :
    ∑ v : Fin (min d M), (v.1 + 1) * f v.succ = d := by
  have h := (isValidWeightPattern_iff L M d f).mp hf |>.2
  rw [Fin.sum_univ_succ, Fin.val_zero, zero_mul, zero_add] at h
  exact h

/-- Log-sum-exp sandwich for the minimum-weight partial sum of `theorem8ApproxBound`
(lines 634–641), with pattern-dependent active-block offset `-((L - f 0 : ℕ) : ℝ)`. -/
theorem log_minWeight_theorem8Approx_sandwich {n L M : ℕ} (hN : L * M = 2 ^ n)
    {Es N0 : ℝ} {j : Fin (2 ^ n)}
    (hpos : ∀ f ∈ validWeightPatterns L M (polarSubcodeMinWeight n j),
      ∀ v : Fin (min (polarSubcodeMinWeight n j) M),
        0 < 1 + (v.1 + 1 : ℝ) * (Es / N0) -
          Real.log (randomPatternFactor L M (2 ^ n) (polarSubcodeMinWeight n j)
            (polarSpectrum n j (polarSubcodeMinWeight n j)) f v)) :
    let dmin := polarSubcodeMinWeight n j
    let a := polarSpectrum n j dmin
    let S := validWeightPatterns L M dmin
    let hs := validWeightPatterns_minWeight_nonempty n L M hN j
    let g : (Fin (min dmin M + 1) → ℕ) → ℝ := fun f ↦
      -((L - f 0 : ℕ) : ℝ) +
        (∑ v : Fin (min dmin M),
            (f v.succ : ℝ) * Real.log (randomPatternFactor L M (2 ^ n) dmin a f v) -
          (dmin : ℝ) * (Es / N0) -
          ∑ v : Fin (min dmin M),
            (f v.succ : ℝ) *
              Real.log (1 + (v.1 + 1 : ℝ) * (Es / N0) -
                Real.log (randomPatternFactor L M (2 ^ n) dmin a f v)))
    let T : ℝ := ∑ f ∈ S, ∏ v : Fin (min dmin M),
      (Real.exp (-(1 + (v.1 + 1 : ℝ) * (Es / N0) -
          Real.log (randomPatternFactor L M (2 ^ n) dmin a f v))) /
        (1 + (v.1 + 1 : ℝ) * (Es / N0) -
          Real.log (randomPatternFactor L M (2 ^ n) dmin a f v))) ^ (f v.succ)
    S.sup' hs g ≤ Real.log T ∧ Real.log T ≤ S.sup' hs g + Real.log (S.card : ℝ) := by
  intro dmin a S hs g T
  have hterm : T = ∑ f ∈ S, Real.exp (g f) := by
    refine Finset.sum_congr rfl fun f hf ↦ ?_
    have hvalid := mem_validWeightPatterns_iff.mp hf
    have hsum_succ : (∑ v : Fin (min dmin M), (f v.succ : ℝ)) = ((L - f 0 : ℕ) : ℝ) := by
      exact_mod_cast sum_succ_of_isValidWeightPattern hvalid
    have hsum_wt : (∑ v : Fin (min dmin M), (f v.succ : ℝ) * (v.1 + 1 : ℝ)) = (dmin : ℝ) := by
      have hw := sum_succ_mul_of_isValidWeightPattern hvalid
      have hw' : ∑ v : Fin (min dmin M), ((f v.succ : ℝ) * (v.1 + 1 : ℝ)) =
          ∑ v : Fin (min dmin M), (((v.1 + 1) * f v.succ : ℕ) : ℝ) := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        push_cast; ring
      rw [hw']
      exact_mod_cast hw
    have hfac (v : Fin (min dmin M)) :
        (Real.exp (-(1 + (v.1 + 1 : ℝ) * (Es / N0) -
            Real.log (randomPatternFactor L M (2 ^ n) dmin a f v))) /
          (1 + (v.1 + 1 : ℝ) * (Es / N0) -
            Real.log (randomPatternFactor L M (2 ^ n) dmin a f v))) ^ (f v.succ) =
          Real.exp ((f v.succ : ℝ) * (-(1 + (v.1 + 1 : ℝ) * (Es / N0) -
              Real.log (randomPatternFactor L M (2 ^ n) dmin a f v)) -
            Real.log (1 + (v.1 + 1 : ℝ) * (Es / N0) -
              Real.log (randomPatternFactor L M (2 ^ n) dmin a f v)))) := by
      have hden := hpos f hf v
      conv_lhs =>
        arg 1; arg 2
        rw [← Real.exp_log hden]
      rw [← Real.exp_sub, ← Real.exp_nat_mul]
    simp_rw [hfac, ← Real.exp_sum]
    congr 1
    have hexp : ∑ v : Fin (min dmin M),
        (f v.succ : ℝ) * (-(1 + (v.1 + 1 : ℝ) * (Es / N0) -
            Real.log (randomPatternFactor L M (2 ^ n) dmin a f v)) -
          Real.log (1 + (v.1 + 1 : ℝ) * (Es / N0) -
            Real.log (randomPatternFactor L M (2 ^ n) dmin a f v))) =
        -(∑ v : Fin (min dmin M), (f v.succ : ℝ)) -
          (∑ v : Fin (min dmin M), (f v.succ : ℝ) * (v.1 + 1 : ℝ)) * (Es / N0) +
          ∑ v : Fin (min dmin M),
            (f v.succ : ℝ) * Real.log (randomPatternFactor L M (2 ^ n) dmin a f v) -
          ∑ v : Fin (min dmin M),
            (f v.succ : ℝ) * Real.log (1 + (v.1 + 1 : ℝ) * (Es / N0) -
              Real.log (randomPatternFactor L M (2 ^ n) dmin a f v)) := by
      simp only [mul_sub, mul_neg, mul_add, mul_one, ← mul_assoc, Finset.sum_sub_distrib,
        Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul]
      ring
    rw [hexp, hsum_succ, hsum_wt]
    dsimp only [g]
    ring
  rw [hterm]
  exact sup'_le_log_sum_exp_le S hs g

/-- Full-diversity specialization (`∀ f ∈ validWeightPatterns, f 0 = 0`) of
`log_minWeight_theorem8Approx_sandwich`, matching `-(L : ℝ) + randomLogUpperMetric`
(lines 636–642). -/
theorem log_minWeight_theorem8Approx_sandwich_of_fullDiversity {n L M : ℕ} (hN : L * M = 2 ^ n)
    {Es N0 : ℝ} {j : Fin (2 ^ n)}
    (hdiv : ∀ f ∈ validWeightPatterns L M (polarSubcodeMinWeight n j), f 0 = 0)
    (hpos : ∀ f ∈ validWeightPatterns L M (polarSubcodeMinWeight n j),
      ∀ v : Fin (min (polarSubcodeMinWeight n j) M),
        0 < 1 + (v.1 + 1 : ℝ) * (Es / N0) -
          Real.log (randomPatternFactor L M (2 ^ n) (polarSubcodeMinWeight n j)
            (polarSpectrum n j (polarSubcodeMinWeight n j)) f v)) :
    let dmin := polarSubcodeMinWeight n j;
    let a := polarSpectrum n j dmin;
    let S := validWeightPatterns L M dmin;
    let T : ℝ := ∑ f ∈ S, ∏ v : Fin (min dmin M),
      (Real.exp (-(1 + (v.1 + 1 : ℝ) * (Es / N0) -
          Real.log (randomPatternFactor L M (2 ^ n) dmin a f v))) /
        (1 + (v.1 + 1 : ℝ) * (Es / N0) -
          Real.log (randomPatternFactor L M (2 ^ n) dmin a f v))) ^ (f v.succ);
    -(L : ℝ) + randomLogUpperMetric n L M hN Es N0 j ≤ Real.log T ∧
      Real.log T ≤ -(L : ℝ) + randomLogUpperMetric n L M hN Es N0 j + Real.log (S.card : ℝ) := by
  intro dmin a S T
  have hs := log_minWeight_theorem8Approx_sandwich hN hpos
  dsimp only at hs
  let obj : (Fin (min dmin M + 1) → ℕ) → ℝ := fun f ↦
    ∑ v : Fin (min dmin M),
        (f v.succ : ℝ) * Real.log (randomPatternFactor L M (2 ^ n) dmin a f v) -
      (dmin : ℝ) * (Es / N0) -
      ∑ v : Fin (min dmin M),
        (f v.succ : ℝ) *
          Real.log (1 + (v.1 + 1 : ℝ) * (Es / N0) -
            Real.log (randomPatternFactor L M (2 ^ n) dmin a f v))
  have hsup_eq :
      S.sup' (validWeightPatterns_minWeight_nonempty n L M hN j)
          (fun f ↦ -((L - f 0 : ℕ) : ℝ) + obj f) =
        -(L : ℝ) + randomLogUpperMetric n L M hN Es N0 j := by
    rw [randomLogUpperMetric_def]
    refine le_antisymm (Finset.sup'_le _ _ fun f hf ↦ ?_) ?_
    · rw [hdiv f hf, Nat.sub_zero]
      exact add_le_add le_rfl (Finset.le_sup' obj hf)
    · obtain ⟨f, hf, hmax⟩ :=
        S.exists_mem_eq_sup' (validWeightPatterns_minWeight_nonempty n L M hN j) obj
      rw [hmax]
      have hle := Finset.le_sup' (fun f ↦ -((L - f 0 : ℕ) : ℝ) + obj f) hf
      rwa [hdiv f hf, Nat.sub_zero] at hle
  change S.sup' (validWeightPatterns_minWeight_nonempty n L M hN j)
      (fun f ↦ -((L - f 0 : ℕ) : ℝ) + obj f) ≤ Real.log T ∧
    Real.log T ≤ S.sup' (validWeightPatterns_minWeight_nonempty n L M hN j)
      (fun f ↦ -((L - f 0 : ℕ) : ℝ) + obj f) + Real.log (S.card : ℝ) at hs
  rwa [hsup_eq] at hs

/-- Relating `randomPdwScore` to `randomLogUpperMetric` via $\ln(1 + x) \le x$ (lines 643–651):
when every denominator factor is positive,
$2 \cdot \mathrm{PDW}_N^{(i)} \le \mathrm{randomLogUpperMetric}$. -/
theorem two_mul_randomPdwScore_le_randomLogUpperMetric {n L M : ℕ} (hN : L * M = 2 ^ n)
    {Es N0 : ℝ} {j : Fin (2 ^ n)}
    (hpos : ∀ f ∈ validWeightPatterns L M (polarSubcodeMinWeight n j),
      ∀ v : Fin (min (polarSubcodeMinWeight n j) M),
        0 < 1 + (v.1 + 1 : ℝ) * (Es / N0) -
          Real.log (randomPatternFactor L M (2 ^ n) (polarSubcodeMinWeight n j)
            (polarSpectrum n j (polarSubcodeMinWeight n j)) f v)) :
    2 * randomPdwScore n L M hN Es N0 j ≤ randomLogUpperMetric n L M hN Es N0 j := by
  let dmin := polarSubcodeMinWeight n j
  let a := polarSpectrum n j dmin
  let S := validWeightPatterns L M dmin
  let pdwObj : (Fin (min dmin M + 1) → ℕ) → ℝ := fun f ↦
    Real.log (a : ℝ) + Real.log (fadingPatternBinom L M (2 ^ n) dmin f) +
      ∑ v : Fin (min dmin M), (f v.succ : ℝ) * Real.log (Nat.choose M (v.1 + 1) : ℝ) -
      (dmin : ℝ) * (Es / N0)
  obtain ⟨f, hf, hmax⟩ := S.exists_mem_eq_sup'
    (validWeightPatterns_minWeight_nonempty n L M hN j) pdwObj
  rw [randomPdwScore_def]
  change 2 * S.sup' _ pdwObj ≤ _
  rw [hmax]
  have hf_valid := mem_validWeightPatterns_iff.mp hf
  have hsum_log := sum_mul_log_randomPatternFactor_eq
    (polarSpectrum_minWeight_pos n j) (polarSubcodeMinWeight_pos n j)
    (polarSubcodeMinWeight_le_two_pow n j) hf_valid
  have hsum_wt : (∑ v : Fin (min dmin M), (f v.succ : ℝ) * (v.1 + 1 : ℝ)) = (dmin : ℝ) := by
    have hw := sum_succ_mul_of_isValidWeightPattern hf_valid
    have hw' : ∑ v : Fin (min dmin M), ((f v.succ : ℝ) * (v.1 + 1 : ℝ)) =
        ∑ v : Fin (min dmin M), (((v.1 + 1) * f v.succ : ℕ) : ℝ) := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      push_cast; ring
    rw [hw']
    exact_mod_cast hw
  have hlog_le :
      ∑ v : Fin (min dmin M), (f v.succ : ℝ) *
          Real.log (1 + (v.1 + 1 : ℝ) * (Es / N0) -
            Real.log (randomPatternFactor L M (2 ^ n) dmin a f v)) ≤
        (dmin : ℝ) * (Es / N0) -
          ∑ v : Fin (min dmin M),
            (f v.succ : ℝ) * Real.log (randomPatternFactor L M (2 ^ n) dmin a f v) := by
    calc ∑ v : Fin (min dmin M), (f v.succ : ℝ) *
            Real.log (1 + (v.1 + 1 : ℝ) * (Es / N0) -
              Real.log (randomPatternFactor L M (2 ^ n) dmin a f v))
        ≤ ∑ v : Fin (min dmin M), (f v.succ : ℝ) *
            ((v.1 + 1 : ℝ) * (Es / N0) -
              Real.log (randomPatternFactor L M (2 ^ n) dmin a f v)) := by
          refine Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          linarith [Real.log_le_sub_one_of_pos (hpos f hf v)]
      _ = (dmin : ℝ) * (Es / N0) -
            ∑ v : Fin (min dmin M),
              (f v.succ : ℝ) * Real.log (randomPatternFactor L M (2 ^ n) dmin a f v) := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← mul_assoc, ← Finset.sum_mul, hsum_wt]
  have hle_term : 2 * pdwObj f ≤
      ∑ v : Fin (min dmin M),
          (f v.succ : ℝ) * Real.log (randomPatternFactor L M (2 ^ n) dmin a f v) -
        (dmin : ℝ) * (Es / N0) -
        ∑ v : Fin (min dmin M), (f v.succ : ℝ) *
          Real.log (1 + (v.1 + 1 : ℝ) * (Es / N0) -
            Real.log (randomPatternFactor L M (2 ^ n) dmin a f v)) := by
    dsimp only [pdwObj]
    linarith
  rw [randomLogUpperMetric_def]
  have hsup := Finset.le_sup' (fun f ↦
    ∑ v : Fin (min dmin M),
        (f v.succ : ℝ) * Real.log (randomPatternFactor L M (2 ^ n) dmin a f v) -
      (dmin : ℝ) * (Es / N0) -
      ∑ v : Fin (min dmin M), (f v.succ : ℝ) *
        Real.log (1 + (v.1 + 1 : ℝ) * (Es / N0) -
          Real.log (randomPatternFactor L M (2 ^ n) dmin a f v))) hf
  exact hle_term.trans hsup

/-! ### 4. Section VII.A ($L = 1$ Bridge) and Section VII.B ($N = 16, L = 4$ Witness) -/

/-- **Section VII.A ($L = 1$ equivalence)** (line 663): for a single fading block,
$\mathrm{PDW}_N^{(i)} = \ln A_N^{(i)}(d_{\min}^{(i)}) - d_{\min}^{(i)} E_s/N_0$. -/
theorem randomPdwScore_one (n : ℕ) (Es N0 : ℝ) (j : Fin (2 ^ n)) :
    randomPdwScore n 1 (2 ^ n) (one_mul (2 ^ n)) Es N0 j =
      Real.log (polarSpectrum n j (polarSubcodeMinWeight n j) : ℝ) -
        (polarSubcodeMinWeight n j : ℝ) * (Es / N0) := by
  let dmin := polarSubcodeMinWeight n j
  have hd_pos : 0 < dmin := polarSubcodeMinWeight_pos n j
  have hd_le : dmin ≤ 2 ^ n := polarSubcodeMinWeight_le_two_pow n j
  have hmin : min dmin (2 ^ n) = dmin := min_eq_left hd_le
  let f0 : Fin (min dmin (2 ^ n) + 1) → ℕ := fun v ↦ if v.1 = dmin then 1 else 0
  have hv0_lt : dmin < min dmin (2 ^ n) + 1 := by omega
  let v0 : Fin (min dmin (2 ^ n) + 1) := ⟨dmin, hv0_lt⟩
  have hf0_valid : IsValidWeightPattern 1 (2 ^ n) dmin f0 := by
    rw [isValidWeightPattern_iff]
    refine ⟨?_, ?_⟩
    · rw [Finset.sum_eq_single v0 (fun v _ hv ↦ by
        simp [f0, show v.1 ≠ dmin from fun h ↦ hv (Fin.ext h)])
        (fun h ↦ absurd (Finset.mem_univ v0) h)]
      simp [f0, v0]
    · rw [Finset.sum_eq_single v0 (fun v _ hv ↦ by
        simp [f0, show v.1 ≠ dmin from fun h ↦ hv (Fin.ext h)])
        (fun h ↦ absurd (Finset.mem_univ v0) h)]
      simp [f0, v0]
  have huniq : validWeightPatterns 1 (2 ^ n) dmin = {f0} := by
    ext f
    rw [mem_validWeightPatterns_iff, Finset.mem_singleton]
    refine ⟨fun hf ↦ ?_, fun h ↦ h ▸ hf0_valid⟩
    have hf' := (isValidWeightPattern_iff 1 (2 ^ n) dmin f).mp hf
    obtain ⟨v, _, hv_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (by rw [hf'.1]; decide : ∑ v : Fin (min dmin (2 ^ n) + 1), f v ≠ 0)
    have hfv_le : f v ≤ 1 := by
      rw [← hf'.1]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v)
    have hfv_eq : f v = 1 := by omega
    have hother : ∀ u : Fin (min dmin (2 ^ n) + 1), u ≠ v → f u = 0 := fun u hu ↦ by
      have hadd := Finset.add_sum_erase Finset.univ f (Finset.mem_univ v)
      rw [hf'.1, hfv_eq] at hadd
      have hsum0 : ∑ x ∈ Finset.univ.erase v, f x = 0 := by omega
      exact (Finset.sum_eq_zero_iff.mp hsum0) u (Finset.mem_erase.mpr ⟨hu, Finset.mem_univ u⟩)
    have hdv : v.1 = dmin := by
      have hd := hf'.2
      rw [Finset.sum_eq_single v (fun u _ hu ↦ by simp [hother u hu])
        (fun h ↦ absurd (Finset.mem_univ v) h), hfv_eq, mul_one] at hd
      exact hd
    have hv_eq : v = v0 := Fin.ext hdv
    funext u
    by_cases hu : u = v0
    · subst hu
      dsimp only [f0]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), ← hv_eq, hfv_eq]
    · have hne : u.1 ≠ dmin := fun h ↦ hu (Fin.ext h)
      dsimp only [f0]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), hother u (hv_eq ▸ hu)]
  have hmult : Nat.multinomial Finset.univ f0 = 1 := by
    have hspec := Nat.multinomial_spec (Finset.univ : Finset (Fin (min dmin (2 ^ n) + 1))) f0
    rw [(isValidWeightPattern_iff 1 (2 ^ n) dmin f0).mp hf0_valid |>.1, Nat.factorial_one] at hspec
    exact Nat.eq_one_of_mul_eq_one_left hspec
  have hbinom : fadingPatternBinom 1 (2 ^ n) (2 ^ n) dmin f0 =
      1 / ((Nat.choose (2 ^ n) dmin : ℝ)) := by
    rw [fadingPatternBinom_def, hmult, Nat.cast_one]
  have hu0_lt : dmin - 1 < min dmin (2 ^ n) := by omega
  let u0 : Fin (min dmin (2 ^ n)) := ⟨dmin - 1, hu0_lt⟩
  have hsum_ch : ∑ v : Fin (min dmin (2 ^ n)),
      (f0 v.succ : ℝ) * Real.log (Nat.choose (2 ^ n) (v.1 + 1) : ℝ) =
      Real.log (Nat.choose (2 ^ n) dmin : ℝ) := by
    rw [Finset.sum_eq_single u0 (fun v _ hv ↦ by
      have hne : v.succ.1 ≠ dmin := by
        intro h; exact hv (Fin.ext (by simp [Fin.val_succ] at h; simp [u0]; omega))
      dsimp only [f0]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), Nat.cast_zero, zero_mul])
      (fun h ↦ absurd (Finset.mem_univ u0) h)]
    have hu0_succ : u0.succ.1 = dmin := by change u0.1 + 1 = dmin; dsimp only [u0]; omega
    have hu0_val : u0.1 + 1 = dmin := by dsimp only [u0]; omega
    dsimp only [f0]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hu0_succ h), Nat.cast_one, one_mul, hu0_val]
  have hch_pos : (0 : ℝ) < (Nat.choose (2 ^ n) dmin : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hd_le)
  rw [randomPdwScore_def,
    Finset.sup'_congr (validWeightPatterns_minWeight_nonempty n 1 (2 ^ n) (one_mul (2 ^ n)) j)
      huniq (fun _ _ ↦ rfl),
    Finset.sup'_singleton, hbinom, hsum_ch, one_div, Real.log_inv]
  ring

/-- **Section VII.A ($L = 1$ bridge)** (line 663): at `L = 1`, `randomPdwScore` agrees identically
with `blockPdwScore`. -/
theorem randomPdwScore_one_eq_blockPdwScore_one (n : ℕ) (Es N0 : ℝ) (j : Fin (2 ^ n)) :
    randomPdwScore n 1 (2 ^ n) (one_mul (2 ^ n)) Es N0 j =
      blockPdwScore n 1 (2 ^ n) (one_mul (2 ^ n)) Es N0 j := by
  rw [randomPdwScore_one, blockPdwScore_one]

private lemma polarCosetSubcode_four_fifteen :
    polarCosetSubcode 4 ⟨15, by decide⟩ = {(1 : Fin (2 ^ 4) → ZMod 2)} := by
  have hlast : (polarMatrix 4).row ⟨15, by decide⟩ = (1 : Fin (2 ^ 4) → ZMod 2) := by
    ext k
    rw [Matrix.row_apply, polarMatrix_apply]
    refine Finset.prod_eq_one fun r _ ↦ ?_
    have hbit : (15 : ℕ).testBit (4 - 1 - r.1) = true := by
      rw [show (15 : ℕ) = 2 ^ 4 - 1 by decide, Nat.testBit_two_pow_sub_one]
      exact decide_eq_true (by omega)
    simp only [bitIndexEquiv_apply, hbit, ↓reduceIte, arikanKernel_apply]
    cases k.1.testBit (4 - 1 - r.1) <;> decide
  rw [polarCosetSubcode_eq_vadd,
    show (⟨15, by decide⟩ : Fin (2 ^ 4)).1 + 1 = 2 ^ 4 by decide,
    polarSubcode_two_pow, hlast]
  ext x
  simp only [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, SetLike.mem_coe,
    Submodule.mem_bot, Set.mem_singleton_iff]
  rw [neg_add_eq_zero, eq_comm]

/-- Concrete $N = 16, L = 4, M = 4$ witness (`j = ⟨15, _⟩`): `polarSubcodeMinWeight 4 ⟨15, _⟩ =
16`. -/
theorem polarSubcodeMinWeight_four_fifteen :
    polarSubcodeMinWeight 4 ⟨15, by decide⟩ = 16 := by
  have h1 : (1 : Fin (2 ^ 4) → ZMod 2) ∈ polarCosetSubcode 4 ⟨15, by decide⟩ := by
    rw [polarCosetSubcode_four_fifteen, Set.mem_singleton_iff]
  refine le_antisymm ((polarSubcodeMinWeight_le_of_mem h1).trans_eq (by decide)) ?_
  obtain ⟨x, hx, hwt⟩ := exists_mem_polarCosetSubcode_hammingNorm_eq 4 ⟨15, by decide⟩
  rw [polarCosetSubcode_four_fifteen, Set.mem_singleton_iff] at hx
  rw [← hwt, hx]
  decide

/-- Concrete $N = 16, L = 4, M = 4$ witness (`j = ⟨15, _⟩`):
`polarSpectrum 4 ⟨15, _⟩ 16 = 1`. -/
theorem polarSpectrum_four_fifteen_sixteen :
    polarSpectrum 4 ⟨15, by decide⟩ 16 = 1 := by
  rw [polarSpectrum_def, Set.weightDistribution_eq_card_filter (Set.toFinite _)]
  have hfin : (Set.toFinite (polarCosetSubcode 4 ⟨15, by decide⟩)).toFinset =
      {(1 : Fin (2 ^ 4) → ZMod 2)} := by
    ext x
    rw [Set.Finite.mem_toFinset, polarCosetSubcode_four_fifteen, Set.mem_singleton_iff,
      Finset.mem_singleton]
  rw [hfin, Finset.filter_singleton, ite_eq_left_iff.mpr fun h ↦ absurd (by decide) h,
    Finset.card_singleton]

/-- Concrete $N = 16, L = 4, M = 4$ witness (`j = ⟨15, _⟩`): the unique valid weight pattern at
`d = 16` places all 4 blocks at weight 4. -/
theorem validWeightPatterns_four_four_sixteen :
    validWeightPatterns 4 4 16 =
      {fun v : Fin (min 16 4 + 1) ↦ if v.1 = 4 then 4 else 0} := by
  ext f
  rw [mem_validWeightPatterns_iff, isValidWeightPattern_iff, Finset.mem_singleton]
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun h ↦ h ▸ ⟨by decide, by decide⟩⟩
  have hadd : ∑ v : Fin (min 16 4 + 1), (v.1 * f v + (4 - v.1) * f v) =
      ∑ v : Fin (min 16 4 + 1), 4 * f v := by
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hv : v.1 ≤ 4 := by have := v.2; omega
    rw [← add_mul, Nat.add_sub_of_le hv]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, h1, h2] at hadd
  have hzero : ∑ v : Fin (min 16 4 + 1), (4 - v.1) * f v = 0 := by omega
  have hmem0 : ∀ v : Fin (min 16 4 + 1), v.1 ≠ 4 → f v = 0 := fun v hv ↦ by
    have hmul := (Finset.sum_eq_zero_iff.mp hzero) v (Finset.mem_univ v)
    have hlt : 0 < 4 - v.1 := by have := v.2; omega
    exact (Nat.mul_eq_zero.mp hmul).resolve_left hlt.ne'
  have hsum4 : ∑ v : Fin (min 16 4 + 1), f v = f ⟨4, by decide⟩ :=
    Finset.sum_eq_single ⟨4, by decide⟩ (fun v _ hv ↦ hmem0 v (fun h ↦ hv (Fin.ext h)))
      (fun h ↦ absurd (Finset.mem_univ _) h)
  have hv4 : f ⟨4, by decide⟩ = 4 := by omega
  funext v
  by_cases hv : v.1 = 4
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hv h), show v = ⟨4, by decide⟩ from Fin.ext hv, hv4]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hv), hmem0 v hv]

private lemma fadingPatternBinom_four_four_sixteen :
    fadingPatternBinom 4 4 (2 ^ 4) 16
        (fun v : Fin (min 16 4 + 1) ↦ if v.1 = 4 then 4 else 0) = 1 := by
  have hm := Nat.multinomial_spec (Finset.univ : Finset (Fin (min 16 4 + 1)))
    (fun v ↦ if v.1 = 4 then 4 else 0)
  have hsum : ∑ v : Fin (min 16 4 + 1), (if v.1 = 4 then 4 else 0) = 4 := by decide
  have hprod : ∏ v : Fin (min 16 4 + 1), Nat.factorial (if v.1 = 4 then 4 else 0) = 24 := by
    decide
  rw [hsum, hprod] at hm
  have hmult : Nat.multinomial Finset.univ
      (fun v : Fin (min 16 4 + 1) ↦ if v.1 = 4 then 4 else 0) = 1 :=
    Nat.mul_left_cancel (by decide : 0 < 24) (hm.trans (by decide))
  rw [fadingPatternBinom_def, hmult, show Nat.choose (2 ^ 4) 16 = 1 by decide]
  norm_num

private lemma randomPdwScore_eq_sup_of_eq {n L M d a : ℕ} (hN : L * M = 2 ^ n)
    (Es N0 : ℝ) {j : Fin (2 ^ n)} (hd : polarSubcodeMinWeight n j = d)
    (ha : polarSpectrum n j d = a) :
    randomPdwScore n L M hN Es N0 j =
      (validWeightPatterns L M d).sup'
        (hd ▸ validWeightPatterns_minWeight_nonempty n L M hN j)
        fun f ↦
          Real.log (a : ℝ) + Real.log (fadingPatternBinom L M (2 ^ n) d f) +
            ∑ v : Fin (min d M), (f v.succ : ℝ) * Real.log (Nat.choose M (v.1 + 1) : ℝ) -
            (d : ℝ) * (Es / N0) := by
  subst hd ha
  rfl

private lemma randomPatternPos_of_eq {n L M d a : ℕ} (_hN : L * M = 2 ^ n) (Es N0 : ℝ)
    {j : Fin (2 ^ n)} (hd : polarSubcodeMinWeight n j = d) (ha : polarSpectrum n j d = a)
    (h : ∀ f ∈ validWeightPatterns L M d, ∀ v : Fin (min d M),
      0 < 1 + (v.1 + 1 : ℝ) * (Es / N0) -
        Real.log (randomPatternFactor L M (2 ^ n) d a f v)) :
    ∀ f ∈ validWeightPatterns L M (polarSubcodeMinWeight n j),
      ∀ v : Fin (min (polarSubcodeMinWeight n j) M),
        0 < 1 + (v.1 + 1 : ℝ) * (Es / N0) -
          Real.log (randomPatternFactor L M (2 ^ n) (polarSubcodeMinWeight n j)
            (polarSpectrum n j (polarSubcodeMinWeight n j)) f v) := by
  subst hd ha
  exact h

/-- Concrete $N = 16, L = 4, M = 4$ witness (`j = ⟨15, _⟩`, Section VII.B):
`randomPdwScore 4 4 4 _ Es N0 ⟨15, _⟩ = -(16 : ℝ) * (Es / N0)`. -/
theorem randomPdwScore_sixteen_four_fifteen (Es N0 : ℝ) :
    randomPdwScore 4 4 4 (by decide) Es N0 ⟨15, by decide⟩ = -(16 : ℝ) * (Es / N0) := by
  let f0 : Fin (min 16 4 + 1) → ℕ := fun v ↦ if v.1 = 4 then 4 else 0
  let v3 : Fin (min 16 4) := ⟨3, by decide⟩
  have hsum_ch : ∑ v : Fin (min 16 4),
      (f0 v.succ : ℝ) * Real.log (Nat.choose 4 (v.1 + 1) : ℝ) = 0 := by
    rw [Finset.sum_eq_single v3 (fun v _ hv ↦ by
      have hne : v.succ.1 ≠ 4 := fun h ↦ hv (Fin.ext (by simp [Fin.val_succ] at h; omega))
      dsimp only [f0]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), Nat.cast_zero, zero_mul])
      (fun h ↦ absurd (Finset.mem_univ v3) h)]
    have h4 : v3.succ.1 = 4 := by decide
    dsimp only [f0]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd h4 h), show v3.1 + 1 = 4 by decide, Nat.choose_self]
    simp
  rw [randomPdwScore_eq_sup_of_eq (by decide) Es N0 polarSubcodeMinWeight_four_fifteen
    polarSpectrum_four_fifteen_sixteen]
  rw [Finset.sup'_congr
      (polarSubcodeMinWeight_four_fifteen ▸
        validWeightPatterns_minWeight_nonempty 4 4 4 (by decide) ⟨15, by decide⟩)
      validWeightPatterns_four_four_sixteen (fun _ _ ↦ rfl),
    Finset.sup'_singleton, fadingPatternBinom_four_four_sixteen, hsum_ch]
  norm_num

/-- Concrete joint positivity and Metric 2 inequality witness at $N = 16, L = 4, M = 4$,
`j = 15`, and `Es = 1, N0 = 1`. -/
theorem two_mul_randomPdwScore_le_randomLogUpperMetric_sixteen_four_fifteen :
    let hN : 4 * 4 = 2 ^ 4 := rfl;
    (∀ f ∈ validWeightPatterns 4 4 (polarSubcodeMinWeight 4 (15 : Fin (2 ^ 4))),
      ∀ v : Fin (min (polarSubcodeMinWeight 4 (15 : Fin (2 ^ 4))) 4),
        0 < 1 + (v.1 + 1 : ℝ) * ((1 : ℝ) / 1) -
          Real.log (randomPatternFactor 4 4 (2 ^ 4)
            (polarSubcodeMinWeight 4 (15 : Fin (2 ^ 4)))
            (polarSpectrum 4 (15 : Fin (2 ^ 4))
              (polarSubcodeMinWeight 4 (15 : Fin (2 ^ 4)))) f v)) ∧
      2 * randomPdwScore 4 4 4 hN 1 1 (15 : Fin (2 ^ 4)) ≤
        randomLogUpperMetric 4 4 4 hN 1 1 (15 : Fin (2 ^ 4)) := by
  intro hN
  have hexp1_ge : (5 / 2 : ℝ) ≤ Real.exp 1 := by
    have hs := Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 3
    norm_num [Finset.sum_range_succ, Nat.factorial] at hs
    exact hs
  have hlog4 : Real.log (4 : ℝ) < 2 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    calc (4 : ℝ) < (5 / 2 : ℝ) ^ 2 := by norm_num
      _ ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) hexp1_ge 2
      _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
  have hlog6 : Real.log (6 : ℝ) < 3 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    calc (6 : ℝ) < (5 / 2 : ℝ) ^ 3 := by norm_num
      _ ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) hexp1_ge 3
      _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
  have hpos_core : ∀ f ∈ validWeightPatterns 4 4 16, ∀ v : Fin (min 16 4),
      0 < 1 + (v.1 + 1 : ℝ) * ((1 : ℝ) / 1) -
        Real.log (randomPatternFactor 4 4 (2 ^ 4) 16 1 f v) := by
    intro f hf v
    rw [validWeightPatterns_four_four_sixteen, Finset.mem_singleton] at hf
    subst hf
    rw [randomPatternFactor_apply, fadingPatternBinom_four_four_sixteen, Nat.cast_one,
      mul_one, Real.one_rpow, one_mul]
    fin_cases v <;> dsimp only
    · rw [show Nat.choose 4 (0 + 1) = 4 by decide]
      norm_num
      linarith
    · rw [show Nat.choose 4 (1 + 1) = 6 by decide]
      norm_num
      linarith
    · rw [show Nat.choose 4 (2 + 1) = 4 by decide]
      norm_num
      linarith
    · rw [show Nat.choose 4 (3 + 1) = 1 by decide]
      norm_num
  have hpos : ∀ f ∈ validWeightPatterns 4 4 (polarSubcodeMinWeight 4 (15 : Fin (2 ^ 4))),
      ∀ v : Fin (min (polarSubcodeMinWeight 4 (15 : Fin (2 ^ 4))) 4),
        0 < 1 + (v.1 + 1 : ℝ) * ((1 : ℝ) / 1) -
          Real.log (randomPatternFactor 4 4 (2 ^ 4)
            (polarSubcodeMinWeight 4 (15 : Fin (2 ^ 4)))
            (polarSpectrum 4 (15 : Fin (2 ^ 4))
              (polarSubcodeMinWeight 4 (15 : Fin (2 ^ 4)))) f v) :=
    randomPatternPos_of_eq hN 1 1 polarSubcodeMinWeight_four_fifteen
      polarSpectrum_four_fifteen_sixteen hpos_core
  exact ⟨hpos, two_mul_randomPdwScore_le_randomLogUpperMetric hN hpos⟩

end Papers.arxiv_2003_13320
