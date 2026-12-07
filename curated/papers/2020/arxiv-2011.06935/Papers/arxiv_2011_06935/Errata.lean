module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ishfaq Hussain, Janibul Bashir,
   "Mathematical Analysis of Path MTU Discovery With New Generation Networks", arXiv:2011.06935
   (v2), https://arxiv.org/abs/2011.06935. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Theta
public import Papers.arxiv_2011_06935.Asymptotics
public import Papers.arxiv_2011_06935.Probability

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Source Discrepancy Counterexamples and Sharp Formulations (`arXiv:2011.06935v2`)

This module provides compiling Lean 4 counterexamples on genuine carriers (`PmtudPath`,
`AdmissiblePath`, `HopDelays`, `PositiveDelays`, `StrictDropSeq`, `dropCombs`, `sumFreq`,
`probOfSubsetSum`) and sharp characterizations for the mathematical discrepancies identified in
`math.tex` (`arXiv:2011.06935v2`):

1. **Corollary 1 lower-bound constant (`math.tex`, Section V-A, line 178)**:
   - `erratum_1b_c1_counterexample`, `erratum_1b_concrete_counterexample`: proof line 178 states
     that `c₁ n^2 ≤ f(n)` holds as `n → ∞` for any `c₁ ≤ ^p T_d + ^p T'_d`, whereas the leading
     quadratic coefficient is `(^p T_d + ^p T'_d) / 2`.
   - `erratum_1b_sharp_c1_iff`: sharp characterization
     `(∀ᶠ n : ℕ in atTop, c₁ * n^2 ≤ worstCaseWastage n d) ↔ c₁ ≤ (^p T_d + ^p T'_d) / 2`.
2. **Corollary 2 unconditional `Ω(n)` wastage claim (`math.tex`, Section V-B, lines 237--257)**:
   - `erratum_2_fixed_node_not_isOmega`, `erratum_2_bestCase_concrete`: for any fixed dropping
     node index `n₁ ≥ 1` (such as best-case `n₁ = 1`), single-drop time wastage
     `n₁ (^p T_d + ^p T'_d) + T_f` is `O(1)` rather than `Ω(n)` as path length `n → ∞`.
   - `erratum_2_zero_drop_not_isOmega`: admissible zero-drop paths `dropSetPath n ∅` incur zero
     time wastage, also failing `Ω(n)`.
3. **Theorem 6 upper bound for arbitrary strictly increasing positive sequences (`math.tex`,
   Section VI-C, lines 460--464)**:
   - `erratum_theorem_6_general_upper_counterexample`: the stated upper bound
     `(a / 2)(2n - a + 1)` holds for the canonical node-position sequence `b_k = k`
     (`theorem_6_canonical_real`), but fails for arbitrary strictly increasing positive integer
     sequences such as `b k = 2 * k`.
4. **Theorem 7 proof display slip (`math.tex`, Section VI-C, line 489)**:
   - `erratum_theorem_7_proof_sum_typo`: placing `+ 1` inside the subtracted sum yields
     `∑_{k=1}^a (n - k + 1) - ∑_{k=1}^a (k + 1) = a(n - a) - a`, which differs from the true
     count `a(n - a) + 1` whenever `a ≥ 1`.
5. **Section VI-D maximum sum-frequency formula and `P(avg(S_i))` (`math.tex`, lines 889--901,
   Equation (72))**:
   - `erratum_maxFreq_counterexample_7_3`, `erratum_maxFreq_counterexample_4_2`: refutes the
     claimed closed form `max(ν(S_i)) = a(n - a) + 1 - n` for odd `nD(S_i) = a(n - a) + 1` at
     both `n = 7, a = 3` (`nD = 13`, true max frequency `5`, formula gives `6`) and `n = 4, a = 2`
     (`nD = 5`, true max frequency `2`, formula gives `1`).
   - `erratum_probAvg_counterexample_7_3`, `erratum_probAvg_counterexample_4_2`: refutes
     Equation (72) (`P(avg(S_i)) = (1/n)^a ((n-1)/n)^(n-a) (a(n-a) + 1 - n)`) at both witnesses.
-/

public section

namespace Papers.arxiv_2011_06935

open Asymptotics Filter

/-! ### 1. Corollary 1 Lower-Bound Constant (`math.tex:178`) -/

/-- For every `PositiveDelays d`, choosing `c₁ = d.fwdDelay + d.icmpDelay` violates
`c₁ * n^2 ≤ networkWastage (worstCasePath n) d` for all `n > 1 + 2 T_f / (^p T_d + ^p T'_d)`. -/
theorem erratum_1b_c1_counterexample {d : HopDelays} (hd : PositiveDelays d) :
    let c₁ : ℝ := d.fwdDelay + d.icmpDelay
    0 < c₁ ∧ c₁ ≤ d.fwdDelay + d.icmpDelay ∧
      ∀ n : ℕ, 1 + 2 * d.fragDelay / (d.fwdDelay + d.icmpDelay) < (n : ℝ) →
        networkWastage (worstCasePath n) d < c₁ * (n : ℝ) ^ 2 := by
  refine ⟨hd.roundTrip_pos, le_rfl, fun n hn ↦ ?_⟩
  rw [theorem_1_worstCasePath, corollary_1_poly_form]
  have hrt : 0 < d.fwdDelay + d.icmpDelay := hd.roundTrip_pos
  have hdiv : 1 + 2 * d.fragDelay / (d.fwdDelay + d.icmpDelay) =
      (d.fwdDelay + d.icmpDelay + 2 * d.fragDelay) / (d.fwdDelay + d.icmpDelay) := by
    field_simp [hrt.ne']
  rw [hdiv, div_lt_iff₀ hrt] at hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have h0 : 0 ≤ d.fwdDelay + d.icmpDelay + 2 * d.fragDelay := by linarith [hd.2.2]
    nlinarith
  have hdiff : 0 < ((d.fwdDelay + d.icmpDelay) * (n : ℝ) -
      (d.fwdDelay + d.icmpDelay + 2 * d.fragDelay)) * (n : ℝ) / 2 :=
    div_pos (mul_pos (by linarith) hn_pos) (by norm_num)
  linarith

/-- Explicit numerical counterexample for `d₁ = ⟨1, 1, 1⟩` and
`c₁ = 2 ≤ d₁.fwdDelay + d₁.icmpDelay`: at `n = 3`,
`networkWastage (worstCasePath 3) d₁ = 15 < 18 = 2 * 3^2`. -/
theorem erratum_1b_concrete_counterexample :
    let d₁ : HopDelays := ⟨1, 1, 1⟩
    let c₁ : ℝ := 2
    PositiveDelays d₁ ∧ c₁ ≤ d₁.fwdDelay + d₁.icmpDelay ∧
      networkWastage (worstCasePath 3) d₁ = 15 ∧
      networkWastage (worstCasePath 3) d₁ < c₁ * (3 : ℝ) ^ 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [positiveDelays_iff]
    norm_num
  · norm_num
  · rw [theorem_1_worstCasePath, theorem_1_closed_form]
    norm_num
  · rw [theorem_1_worstCasePath, theorem_1_closed_form]
    norm_num

/-- Sharp threshold for quadratic lower bounds on `worstCaseWastage`: under `PositiveDelays d`,
`c₁ * n^2 ≤ worstCaseWastage n d` holds eventually as `n → ∞` if and only if
`c₁ ≤ (d.fwdDelay + d.icmpDelay) / 2`. -/
theorem erratum_1b_sharp_c1_iff {d : HopDelays} (hd : PositiveDelays d) (c₁ : ℝ) :
    (∀ᶠ n : ℕ in atTop, c₁ * (n : ℝ) ^ 2 ≤ worstCaseWastage n d) ↔
      c₁ ≤ (d.fwdDelay + d.icmpDelay) / 2 := by
  constructor
  · intro hev
    by_contra hle
    have hlt : (d.fwdDelay + d.icmpDelay) / 2 < c₁ := lt_of_not_ge hle
    set δ : ℝ := c₁ - (d.fwdDelay + d.icmpDelay) / 2
    have hδ : 0 < δ := sub_pos.mpr hlt
    set B : ℝ := (d.fwdDelay + d.icmpDelay) / 2 + d.fragDelay
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hev
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (B / δ)
    set n : ℕ := max N₁ (max N₂ 1)
    have hn_bound : c₁ * (n : ℝ) ^ 2 ≤ worstCaseWastage n d := hN₁ n (le_max_left _ _)
    have hn_gt : B / δ < (n : ℝ) := by
      have h2 : (N₂ : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast le_trans (le_max_left N₂ 1) (le_max_right N₁ _)
      exact lt_of_lt_of_le hN₂ h2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast le_trans (le_max_right N₂ 1) (le_max_right N₁ _)
      linarith
    rw [div_lt_iff₀ hδ] at hn_gt
    rw [corollary_1_poly_form] at hn_bound
    have hgap : 0 < (δ * (n : ℝ) - B) * (n : ℝ) := mul_pos (by linarith) hn_pos
    have hid : c₁ * (n : ℝ) ^ 2 -
        (((d.fwdDelay + d.icmpDelay) / 2) * (n : ℝ) ^ 2 +
          ((d.fwdDelay + d.icmpDelay) / 2 + d.fragDelay) * (n : ℝ)) =
        (δ * (n : ℝ) - B) * (n : ℝ) := by
      simp only [δ, B]
      ring
    linarith
  · intro hc₁
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (corollary_1_explicit_bounds hn hd.nonneg hc₁ le_rfl).1

/-! ### 2. Corollary 2 Unconditional `Ω(n)` Wastage Refutation (`math.tex:237--257`) -/

/-- For any fixed dropping intermediate node `n₁ ≥ 1` and `PositiveDelays d`, the family of
admissible single-drop paths `singleDropPath (max n n₁) n₁ _` has bounded wastage `O(1)` and is
not `Ω(n)` as path length `n → ∞`. -/
theorem erratum_2_fixed_node_not_isOmega (n₁ : ℕ) (hn₁ : 1 ≤ n₁)
    {d : HopDelays} (hd : PositiveDelays d) :
    let path : ℕ → Σ m : ℕ, PmtudPath m :=
      fun n ↦ ⟨max n n₁, singleDropPath (max n n₁) n₁ ⟨hn₁, le_max_right n n₁⟩⟩
    (∀ n, AdmissiblePath (path n).2) ∧
      ((fun n ↦ networkWastage (path n).2 d) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ))) ∧
      ¬ ((fun n : ℕ ↦ (n : ℝ)) =O[atTop] (fun n ↦ networkWastage (path n).2 d)) := by
  intro path
  have hadm : ∀ n, AdmissiblePath (path n).2 :=
    fun n ↦ singleDropPath_admissible (max n n₁) n₁ ⟨hn₁, le_max_right n n₁⟩
  have hval : ∀ n, networkWastage (path n).2 d =
      (n₁ : ℝ) * (d.fwdDelay + d.icmpDelay) + d.fragDelay :=
    fun n ↦ theorem_2_singleDropPath (max n n₁) n₁ ⟨hn₁, le_max_right n n₁⟩ d
  have hconst_pos : 0 < (n₁ : ℝ) * (d.fwdDelay + d.icmpDelay) + d.fragDelay := by
    have hn₁_pos : (0 : ℝ) < (n₁ : ℝ) := by exact_mod_cast hn₁
    linarith [mul_pos hn₁_pos hd.roundTrip_pos, hd.2.2]
  have hO1 : (fun n ↦ networkWastage (path n).2 d) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
    refine IsBigO.of_bound ((n₁ : ℝ) * (d.fwdDelay + d.icmpDelay) + d.fragDelay) ?_
    filter_upwards with n
    rw [hval n, Real.norm_of_nonneg hconst_pos.le, Real.norm_of_nonneg zero_le_one, mul_one]
  refine ⟨hadm, hO1, ?_⟩
  intro homega
  have hid : (fun n : ℕ ↦ (n : ℝ)) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := homega.trans hO1
  rw [isBigO_iff] at hid
  obtain ⟨C, hC⟩ := hid
  obtain ⟨N, hN⟩ := eventually_atTop.mp hC
  obtain ⟨k, hk⟩ := exists_nat_gt C
  have hkn := hN (max N k) (le_max_left N k)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg zero_le_one, mul_one] at hkn
  have hk_le : (k : ℝ) ≤ ((max N k : ℕ) : ℝ) := by exact_mod_cast le_max_right N k
  linarith

/-- Explicit best-case single-drop path on `10` intermediate nodes with `d₁ = ⟨1, 1, 1⟩`,
experiencing `1` drop at node `1` and incurring `networkWastage = 3 < 10`. -/
theorem erratum_2_bestCase_concrete :
    let d₁ : HopDelays := ⟨1, 1, 1⟩
    let path : PmtudPath 10 := singleDropPath 10 1 (by omega)
    PositiveDelays d₁ ∧ AdmissiblePath path ∧
      pmtudExecute path = [1] ∧ networkWastage path d₁ = 3 := by
  refine ⟨?_, singleDropPath_admissible 10 1 (by omega),
    pmtudExecute_singleDropPath 10 1 (by omega), ?_⟩
  · simp only [positiveDelays_iff]
    norm_num
  · rw [theorem_2_singleDropPath 10 1 (by omega)]
    norm_num

/-- Admissible zero-drop paths `dropSetPath n ∅` incur zero PMTUD time wastage for every `n`,
providing a second refutation of an unconditional `Ω(n)` wastage lower bound. -/
theorem erratum_2_zero_drop_not_isOmega (d : HopDelays) :
    (∀ n, AdmissiblePath (dropSetPath n ∅)) ∧
      (∀ n, networkWastage (dropSetPath n ∅) d = 0) ∧
      ¬ ((fun n : ℕ ↦ (n : ℝ)) =O[atTop] (fun n ↦ networkWastage (dropSetPath n ∅) d)) := by
  have hzero : ∀ n, networkWastage (dropSetPath n ∅) d = 0 := fun n ↦ by
    rw [networkWastage_dropSetPath]
    simp
  refine ⟨fun n ↦ dropSetPath_admissible n ∅, hzero, ?_⟩
  intro homega
  rw [isBigO_iff] at homega
  obtain ⟨C, hC⟩ := homega
  obtain ⟨N, hN⟩ := eventually_atTop.mp hC
  have h1 := hN (max N 1) (le_max_left N 1)
  rw [hzero (max N 1), norm_zero, mul_zero, Real.norm_of_nonneg (Nat.cast_nonneg _)] at h1
  have hpos : (1 : ℝ) ≤ ((max N 1 : ℕ) : ℝ) := by exact_mod_cast le_max_right N 1
  linarith

/-! ### 3. Theorem 6 Literal Upper Bound for Arbitrary Sequences (`math.tex:460--464`) -/

/-- Counterexample to the literal generality of Theorem 6's upper bound (`math.tex:460--464`):
for the strictly increasing positive sequence `b k = 2 * k` on `n = 2`, `a = 1` with `drops 0 = 2`,
the subsequence sum `b 2 = 4` strictly exceeds `(1 / 2)(2 * 2 - 1 + 1) = 2`. -/
theorem erratum_theorem_6_general_upper_counterexample :
    let b : ℕ → ℕ := fun k ↦ 2 * k
    let drops : Fin 1 → ℕ := fun _ ↦ 2
    StrictMono b ∧
      (∀ k : ℕ, 1 ≤ k → 1 ≤ b k) ∧
      StrictDropSeq 2 1 drops ∧
      ((1 : ℝ) / 2) * (2 * (2 : ℝ) - (1 : ℝ) + 1) < ∑ i : Fin 1, (b (drops i) : ℝ) := by
  refine ⟨fun _ _ h ↦ by dsimp only; omega, fun _ hk ↦ by dsimp only; omega, ?_, ?_⟩
  · refine ⟨fun i ↦ by fin_cases i; exact ⟨by dsimp only; omega, by dsimp only; omega⟩,
      fun i j hij ↦ ?_⟩
    fin_cases i
    fin_cases j
    exact (lt_irrefl _ hij).elim
  · simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    norm_num

/-! ### 4. Theorem 7 Proof Display Slip (`math.tex:489`) -/

/-- Verification of the proof display slip in `math.tex:489`: putting `+ 1` inside the second
summation gives `(∑_{k=1}^a (n - k + 1)) - (∑_{k=1}^a (k + 1)) = a(n - a) - a`, which strictly
underestimates the true distinct-sum count `a(n - a) + 1` for every `1 ≤ a ≤ n`. -/
theorem erratum_theorem_7_proof_sum_typo {n a : ℕ} (ha1 : 1 ≤ a) (han : a ≤ n) :
    ((∑ k ∈ Finset.Icc 1 a, ((n - k + 1 : ℕ) : ℤ)) -
        ∑ k ∈ Finset.Icc 1 a, ((k + 1 : ℕ) : ℤ)) =
      (a : ℤ) * ((n : ℤ) - (a : ℤ)) - (a : ℤ) ∧
      ((∑ k ∈ Finset.Icc 1 a, ((n - k + 1 : ℕ) : ℤ)) -
        ∑ k ∈ Finset.Icc 1 a, ((k + 1 : ℕ) : ℤ)) ≠
        ((distinctSubsetSums n a).card : ℤ) := by
  have hmax : (∑ k ∈ Finset.Icc 1 a, ((n - k + 1 : ℕ) : ℤ)) = (maxSubsetSum n a : ℤ) := by
    rw [maxSubsetSum_eq_sum_rev han]
    push_cast
    rfl
  have hmin : (∑ k ∈ Finset.Icc 1 a, ((k + 1 : ℕ) : ℤ)) = (minSubsetSum a : ℤ) + (a : ℤ) := by
    have hsplit :
        (∑ k ∈ Finset.Icc 1 a, ((k + 1 : ℕ) : ℤ)) =
          (∑ k ∈ Finset.Icc 1 a, (k : ℤ)) + ∑ _k ∈ Finset.Icc 1 a, (1 : ℤ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by push_cast; ring
    rw [hsplit, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one,
      minSubsetSum_eq_sum_Icc]
    push_cast
    rfl
  have hdiff : (maxSubsetSum n a : ℤ) - (minSubsetSum a : ℤ) =
      (a : ℤ) * ((n : ℤ) - (a : ℤ)) := by
    have h := maxSubsetSum_eq_min_add han
    have hcast : (maxSubsetSum n a : ℤ) = (minSubsetSum a : ℤ) + (a : ℤ) * ((n - a : ℕ) : ℤ) := by
      exact_mod_cast h
    rw [Nat.cast_sub han] at hcast
    linarith
  have hcard : ((distinctSubsetSums n a).card : ℤ) = (a : ℤ) * ((n : ℤ) - (a : ℤ)) + 1 := by
    rw [theorem_7_card_distinctSubsetSums han]
    have hcast : ((a * (n - a) + 1 : ℕ) : ℤ) = (a : ℤ) * ((n - a : ℕ) : ℤ) + 1 := by push_cast; rfl
    rw [hcast, Nat.cast_sub han]
  rw [hmax, hmin, hcard]
  have ha_pos : (1 : ℤ) ≤ (a : ℤ) := by exact_mod_cast ha1
  exact ⟨by linarith, by linarith⟩

/-! ### 5. Section VI-D `max(ν(S_i))` and `P(avg(S_i))` Refutations (`math.tex:889--901`) -/

private theorem sumFreq_7_3_le_five : ∀ S ∈ distinctSubsetSums 7 3, sumFreq 7 3 S ≤ 5 := by
  decide

private theorem sumFreq_4_2_le_two : ∀ S ∈ distinctSubsetSums 4 2, sumFreq 4 2 S ≤ 2 := by
  decide

/-- Counterexample (`n = 7, a = 3`, odd `nD = 13`) refuting `max(ν(S_i)) = a(n - a) + 1 - n`
(`math.tex:889--890`): the average sum `S_avg = 12` achieves the true maximum frequency `5`,
whereas the formula `3 * (7 - 3) + 1 - 7` overestimates it as `6`. -/
theorem erratum_maxFreq_counterexample_7_3 :
    Odd (3 * (7 - 3) + 1) ∧
      sumFreq 7 3 12 = 5 ∧
      (∀ S ∈ distinctSubsetSums 7 3, sumFreq 7 3 S ≤ 5) ∧
      3 * (7 - 3) + 1 - 7 = 6 ∧
      sumFreq 7 3 12 ≠ 3 * (7 - 3) + 1 - 7 := by
  refine ⟨⟨6, by norm_num⟩, by decide, sumFreq_7_3_le_five, by omega, by decide⟩

/-- Counterexample (`n = 4, a = 2`, odd `nD = 5`) refuting `max(ν(S_i)) = a(n - a) + 1 - n`
(`math.tex:889--890`): the average sum `S_avg = 5` achieves the true maximum frequency `2`,
whereas the formula `2 * (4 - 2) + 1 - 4` underestimates it as `1`. -/
theorem erratum_maxFreq_counterexample_4_2 :
    Odd (2 * (4 - 2) + 1) ∧
      sumFreq 4 2 5 = 2 ∧
      (∀ S ∈ distinctSubsetSums 4 2, sumFreq 4 2 S ≤ 2) ∧
      2 * (4 - 2) + 1 - 4 = 1 ∧
      sumFreq 4 2 5 ≠ 2 * (4 - 2) + 1 - 4 := by
  refine ⟨⟨2, by norm_num⟩, by decide, sumFreq_4_2_le_two, by omega, by decide⟩

/-- Refutation of Equation (72) (`math.tex:897--901`) at `n = 7, a = 3`: the true probability of
the average sum `S_avg = 12` is `5 * (1 / 7)^3 * (6 / 7)^4`, strictly less than the formula's
`6 * (1 / 7)^3 * (6 / 7)^4`. -/
theorem erratum_probAvg_counterexample_7_3 :
    probOfSubsetSum 7 3 (3 * (7 + 1) / 2) =
      ((1 : ℝ) / 7) ^ 3 * (((7 : ℝ) - 1) / 7) ^ (7 - 3) * 5 ∧
      probOfSubsetSum 7 3 (3 * (7 + 1) / 2) ≠
        ((1 : ℝ) / 7) ^ 3 * (((7 : ℝ) - 1) / 7) ^ (7 - 3) *
          ((3 * (7 - 3) + 1 - 7 : ℕ) : ℝ) := by
  have htrue :
      probOfSubsetSum 7 3 (3 * (7 + 1) / 2) =
        ((1 : ℝ) / 7) ^ 3 * (((7 : ℝ) - 1) / 7) ^ (7 - 3) * 5 := by
    rw [probOfAvgSum_eq (by omega) (by omega)]
    have hf : sumFreq 7 3 12 = 5 := by decide
    have havg : 3 * (7 + 1) / 2 = 12 := by omega
    rw [havg, hf]
    norm_num
  refine ⟨htrue, ?_⟩
  rw [htrue]
  norm_num

/-- Refutation of Equation (72) (`math.tex:897--901`) at `n = 4, a = 2`: the true probability of
the average sum `S_avg = 5` is `2 * (1 / 4)^2 * (3 / 4)^2`, strictly greater than the formula's
`1 * (1 / 4)^2 * (3 / 4)^2`. -/
theorem erratum_probAvg_counterexample_4_2 :
    probOfSubsetSum 4 2 (2 * (4 + 1) / 2) =
      ((1 : ℝ) / 4) ^ 2 * (((4 : ℝ) - 1) / 4) ^ (4 - 2) * 2 ∧
      probOfSubsetSum 4 2 (2 * (4 + 1) / 2) ≠
        ((1 : ℝ) / 4) ^ 2 * (((4 : ℝ) - 1) / 4) ^ (4 - 2) *
          ((2 * (4 - 2) + 1 - 4 : ℕ) : ℝ) := by
  have htrue :
      probOfSubsetSum 4 2 (2 * (4 + 1) / 2) =
        ((1 : ℝ) / 4) ^ 2 * (((4 : ℝ) - 1) / 4) ^ (4 - 2) * 2 := by
    rw [probOfAvgSum_eq (by omega) (by omega)]
    have hf : sumFreq 4 2 5 = 2 := by decide
    have havg : 2 * (4 + 1) / 2 = 5 := by omega
    rw [havg, hf]
    norm_num
  refine ⟨htrue, ?_⟩
  rw [htrue]
  norm_num

end Papers.arxiv_2011_06935
