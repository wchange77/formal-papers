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

public import Papers.arxiv_2610_10819.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Total Stagnation Examples for Decreasing and Increasing Sequences

Formalizes negative-sign symmetry (`main.tex:302-304`), Theorem 1 (`\label{thm:stagn0}`,
`main.tex:308-322`), and Theorem 2 (`\label{thm:stagn1}`, `main.tex:324-330`) of
Mikaitis and Woolfenden (`arXiv:2610.10819`) on `IsBinaryFloat p` and `IsFiniteBinaryFloat fmt`.

## Main declarations

- `Papers.«arxiv-2610.10819».recursiveSumAux_neg`,
  `Papers.«arxiv-2610.10819».isTotalAbsorptionStep_neg_binade_iff`,
  `Papers.«arxiv-2610.10819».totalStagnationCount_neg_binade`,
  `Papers.«arxiv-2610.10819».hasTotalStagnationOfLength_neg_binade_iff`,
  `Papers.«arxiv-2610.10819».isTotalAbsorptionStep_neg_format_iff`,
  `Papers.«arxiv-2610.10819».totalStagnationCount_neg_format`,
  `Papers.«arxiv-2610.10819».hasTotalStagnationOfLength_neg_format_iff`.
- `Papers.«arxiv-2610.10819».thm_stagn0_binade_full`,
  `Papers.«arxiv-2610.10819».thm_stagn0_binade`,
  `Papers.«arxiv-2610.10819».thm_stagn0_format`,
  `Papers.«arxiv-2610.10819».thm_stagn0_binade_pos`,
  `Papers.«arxiv-2610.10819».thm_stagn0_format_pos`,
  `Papers.«arxiv-2610.10819».thm_stagn0_binary16`,
  `Papers.«arxiv-2610.10819».thm_stagn0_binary32`,
  `Papers.«arxiv-2610.10819».thm_stagn0_binary64`.
- `Papers.«arxiv-2610.10819».thm_stagn1_binade`,
  `Papers.«arxiv-2610.10819».thm_stagn1_format`,
  `Papers.«arxiv-2610.10819».thm_stagn1_binary32`,
  `Papers.«arxiv-2610.10819».thm_stagn1_binary64`.
- `Papers.«arxiv-2610.10819».longestSameSignStagnation_le_totalStagnationCount`,
  `Papers.«arxiv-2610.10819».longestSameSignStagnation_le_sub_one`,
  `Papers.«arxiv-2610.10819».longestSameSignStagnation_eq_zero_of_not`,
  `Papers.«arxiv-2610.10819».longestSameSignStagnation_sameSign_pos_witness`,
  `Papers.«arxiv-2610.10819».longestSameSignStagnation_mixedSign_left_reset_witness`,
  `Papers.«arxiv-2610.10819».longestSameSignStagnation_mixedSign_same_absorbed_witness`.

## Source correspondence

- `main.tex` (`arXiv:2610.10819`):
  - Negative-addend symmetry (`main.tex:302-304`): `NegativeSymmetry` theorems.
  - Theorem 1 (`\label{thm:stagn0}`, `main.tex:308-322`): `thm_stagn0_*`.
  - Theorem 2 (`\label{thm:stagn1}`, `main.tex:324-330`): `thm_stagn1_*`.
  - Consecutive same-sign stagnation (`\label{sssec:consecutive}`, `main.tex:1479-1481`):
    `longestSameSignStagnation_*_witness`.
-/

public section

namespace Papers.arxiv_2610_10819

open FloatingPoint

section Helpers

private lemma recursiveSumAux_eq_of_ge {rnd : ℝ → ℝ} {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) :
    ∀ d, recursiveSumAux rnd x (n - 1 + d) = recursiveSumAux rnd x (n - 1)
  | 0 => rfl
  | d + 1 => by
    rw [show n - 1 + (d + 1) = (n - 1 + d) + 1 by omega, recursiveSumAux_succ]
    split_ifs <;> first | omega | exact recursiveSumAux_eq_of_ge hn x d

private lemma hasTotalStagnationOfLength_of_iff_sub {rnd : ℝ → ℝ} {ubits : ℝ → ℝ → ℕ}
    {n M : ℕ} (a : ℕ) (hM1 : 1 ≤ M) (hMn : M ≤ n - 1) (haM : a + M ≤ n - 1) (x : Fin n → ℝ)
    (hiff : ∀ i : Fin (n - 1), IsTotalAbsorptionStep rnd ubits x i ↔ a ≤ i.1 ∧ i.1 < a + M) :
    HasTotalStagnationOfLength rnd ubits x M := by
  classical
  rw [hasTotalStagnationOfLength_iff, totalStagnationCount_eq_card]
  refine ⟨hM1, hMn, (Finset.card_bij (fun i _ ↦ i.1 - a)
    (fun i hi ↦ Finset.mem_range.mpr (by have := (hiff i).mp (Finset.mem_filter.mp hi).2; omega))
    (fun i₁ h₁ i₂ h₂ _ ↦ Fin.ext (by
      have := (hiff i₁).mp (Finset.mem_filter.mp h₁).2; have := (hiff i₂).mp
        (Finset.mem_filter.mp h₂).2; omega))
    fun j hj ↦ ⟨⟨a + j, by have := Finset.mem_range.mp hj; omega⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (hiff _).mpr (by dsimp; have := Finset.mem_range.mp hj; omega)⟩,
      by dsimp; omega⟩).trans (Finset.card_range M)⟩

private lemma isFiniteBinaryFloat_zpow_two {fmt : BinaryFormat} {e : ℤ}
    (hlo : fmt.minNormalExponent ≤ e) (hhi : e ≤ fmt.maxNormalExponent) :
    IsFiniteBinaryFloat fmt ((2 : ℝ) ^ e) :=
  (isFiniteBinaryFloat_iff fmt _).mpr (Or.inr (Or.inl ⟨e, (2 ^ fmt.fracBits : ℤ), hlo, hhi,
    by simp, by simpa using Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self fmt.fracBits), by
      push_cast; rw [← zpow_natCast, ← zpow_add₀ two_ne_zero]; congr 1; ring⟩))

private lemma nat_binary_rep {q k : ℕ} (hq : 1 ≤ q) (hk1 : 1 ≤ k) (hk2 : k ≤ 2 ^ q) :
    ∃ (d m : ℕ), d ≤ q ∧ 2 ^ (q - 1) ≤ m ∧ m < 2 ^ q ∧
      (k : ℝ) = (m : ℝ) * (2 : ℝ) ^ ((d : ℤ) + 1 - q) := by
  rcases hk2.eq_or_lt with rfl | hk_lt
  · exact ⟨q, 2 ^ (q - 1), le_rfl, le_rfl, Nat.pow_lt_pow_right one_lt_two (by omega), by
      push_cast; rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ two_ne_zero]; congr 1; omega⟩
  · have hd_lo := Nat.pow_log_le_self 2 (by omega : k ≠ 0)
    have hd_lt : Nat.log 2 k < q :=
      lt_of_not_ge fun hge ↦ absurd (Nat.pow_le_pow_right two_pos hge) (by omega)
    refine ⟨Nat.log 2 k, k * 2 ^ (q - 1 - Nat.log 2 k), hd_lt.le,
      (by rw [← pow_add]; congr 1; omega : 2 ^ (q - 1) =
        2 ^ Nat.log 2 k * 2 ^ (q - 1 - Nat.log 2 k)).trans_le (Nat.mul_le_mul_right _ hd_lo),
      (Nat.mul_lt_mul_of_pos_right (Nat.lt_pow_succ_log_self one_lt_two k)
        (pow_pos two_pos _)).trans_eq (by rw [← pow_add]; congr 1; omega), by
      push_cast; rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ two_ne_zero, show ((q - 1 -
        Nat.log 2 k : ℕ) : ℤ) + ((Nat.log 2 k : ℤ) + 1 - q) = 0 by omega, zpow_zero, mul_one]⟩

private lemma isBinaryFloat_natCast_of_le_two_pow {p k : ℕ} (hp : 1 ≤ p)
    (hk1 : 1 ≤ k) (hk2 : k ≤ 2 ^ p) : IsBinaryFloat p (k : ℝ) := by
  obtain ⟨d, m, _, hm1, hm2, heq⟩ := nat_binary_rep hp hk1 hk2
  exact (isBinaryFloat_iff p _).mpr (Or.inr ⟨_, (m : ℤ), by simpa, by simpa, heq⟩)

private lemma isFiniteBinaryFloat_natCast_mul_zpow {fmt : BinaryFormat} {k : ℕ} {e : ℤ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ 2 ^ fmt.precision) (hlo : fmt.minNormalExponent ≤ e)
    (hhi : e + (fmt.precision : ℤ) ≤ fmt.maxNormalExponent) :
    IsFiniteBinaryFloat fmt ((k : ℝ) * (2 : ℝ) ^ e) := by
  obtain ⟨d, m, hd, hm1, hm2, heq⟩ := nat_binary_rep fmt.one_le_precision hk1 hk2
  have hp := fmt.precision_def
  exact (isFiniteBinaryFloat_iff fmt _).mpr (Or.inr (Or.inl ⟨e + d, (m : ℤ), by omega, by omega,
    by simpa, by simpa, by rw [heq, mul_assoc, ← zpow_add₀ two_ne_zero]; congr 2; omega⟩))

private lemma binadeUlp_zpow_two_half (p : ℕ) (e : ℤ) :
    binadeUlp p ((2 : ℝ) ^ e) / 2 = (2 : ℝ) ^ (e - (p : ℤ)) := by
  rw [binadeUlp_of_ne_zero p (by positivity), binadeExponent_zpow_two,
    show e + 1 - (p : ℤ) = (e - (p : ℤ)) + 1 by ring, zpow_add₀ two_ne_zero, zpow_one]; ring

private lemma zpow_lt_half_binadeUlp {p : ℕ} (e : ℤ) {y : ℝ} (hy : 1 ≤ y) (he : e < -(p : ℤ)) :
    (2 : ℝ) ^ e < binadeUlp p y / 2 := by
  have hexp : 0 ≤ binadeExponent y := by_contra fun hlt ↦ by
    have hy_lt := abs_lt_zpow_binadeExponent_add_one (by linarith : y ≠ 0)
    have hp := zpow_le_zpow_right₀ (one_le_two : (1 : ℝ) ≤ 2) (by omega : binadeExponent y + 1 ≤ 0)
    rw [abs_of_pos (by linarith)] at hy_lt; rw [zpow_zero] at hp; linarith
  rw [binadeUlp_of_ne_zero p (by linarith), show binadeExponent y + 1 - (p : ℤ) =
      (binadeExponent y - (p : ℤ)) + 1 by ring, zpow_add₀ two_ne_zero, zpow_one,
    mul_div_cancel_right₀ _ two_ne_zero]
  exact zpow_lt_zpow_right₀ one_lt_two (by omega)

private lemma smallestNormal_lt_half_formatUlp (fmt : BinaryFormat) {y : ℝ}
    (hy : (2 : ℝ) ^ (fmt.minNormalExponent + (fmt.precision : ℤ) + 2) ≤ y) :
    smallestNormal fmt < formatUlp fmt y / 2 := by
  have hlt0 : smallestNormal fmt <
      formatUlp fmt ((2 : ℝ) ^ (fmt.minNormalExponent + (fmt.precision : ℤ) + 2)) / 2 := by
    rw [formatUlp_of_smallestNormal_le (by
          rw [smallestNormal_def, abs_of_pos (by positivity)]
          exact zpow_le_zpow_right₀ one_le_two (by have := fmt.one_le_precision; omega)),
      binadeUlp_zpow_two_half, smallestNormal_def]
    exact zpow_lt_zpow_right₀ one_lt_two (by ring_nf; omega)
  linarith [formatUlp_mono_pos fmt (by positivity) hy]

end Helpers

/-! ### Negative-sequence symmetry (`main.tex:302-304`) -/

section NegativeSymmetry

/-- Negating an input sequence negates every recursive prefix sum whenever `rnd` is odd. -/
theorem recursiveSumAux_neg {rnd : ℝ → ℝ} (hodd : ∀ t, rnd (-t) = -rnd t)
    {n : ℕ} (x : Fin n → ℝ) (k : ℕ) :
    recursiveSumAux rnd (-x) k = -recursiveSumAux rnd x k := by
  induction k with
  | zero => rw [recursiveSumAux_zero, recursiveSumAux_zero]; split_ifs <;> simp
  | succ k ih =>
    rw [recursiveSumAux_succ, recursiveSumAux_succ]; split_ifs <;>
      first | exact ih | rw [ih, Pi.neg_apply, ← neg_add, hodd]

private lemma neg_symm_core {rnd : ℝ → ℝ} (hodd : ∀ t, rnd (-t) = -rnd t)
    {ubits : ℝ → ℝ → ℕ} (hubev : ∀ a b, ubits (-a) (-b) = ubits a b) {n : ℕ} (x : Fin n → ℝ) :
    (∀ i, IsTotalAbsorptionStep rnd ubits (-x) i ↔ IsTotalAbsorptionStep rnd ubits x i) ∧
      totalStagnationCount rnd ubits (-x) = totalStagnationCount rnd ubits x := by
  have hs : ∀ i, IsTotalAbsorptionStep rnd ubits (-x) i ↔ IsTotalAbsorptionStep rnd ubits x i :=
    fun i ↦ by rw [isTotalAbsorptionStep_iff, isTotalAbsorptionStep_iff, recursiveSumAux_neg hodd,
      Pi.neg_apply, hubev, ← neg_add, hodd, neg_inj, neg_inj]
  exact ⟨hs, by classical simp only [totalStagnationCount_eq_card, hs]⟩

/-- Negating the addend sequence preserves single-step total absorption under `rnBinade p`. -/
theorem isTotalAbsorptionStep_neg_binade_iff (p : ℕ) {n : ℕ} (x : Fin n → ℝ) (i : Fin (n - 1)) :
    IsTotalAbsorptionStep (rnBinade p) (binadePreservedBits p) (-x) i ↔
      IsTotalAbsorptionStep (rnBinade p) (binadePreservedBits p) x i :=
  (neg_symm_core (rnBinade_neg p) (fun _ _ ↦ by simp [binadePreservedBits_def]) x).1 i

/-- Negating the addend sequence preserves `totalStagnationCount` under `rnBinade p`. -/
theorem totalStagnationCount_neg_binade (p : ℕ) {n : ℕ} (x : Fin n → ℝ) :
    totalStagnationCount (rnBinade p) (binadePreservedBits p) (-x) =
      totalStagnationCount (rnBinade p) (binadePreservedBits p) x :=
  (neg_symm_core (rnBinade_neg p) (fun _ _ ↦ by simp [binadePreservedBits_def]) x).2

/-- Negating the addend sequence preserves `HasTotalStagnation` under `rnBinade p`. -/
theorem hasTotalStagnation_neg_binade_iff (p : ℕ) {n : ℕ} (x : Fin n → ℝ) :
    HasTotalStagnation (rnBinade p) (binadePreservedBits p) (-x) ↔
      HasTotalStagnation (rnBinade p) (binadePreservedBits p) x := by
  simp only [hasTotalStagnation_iff, totalStagnationCount_neg_binade]

/-- Negating the addend sequence preserves `HasTotalStagnationOfLength` under `rnBinade p`. -/
theorem hasTotalStagnationOfLength_neg_binade_iff (p : ℕ) {n : ℕ} (x : Fin n → ℝ) (M : ℕ) :
    HasTotalStagnationOfLength (rnBinade p) (binadePreservedBits p) (-x) M ↔
      HasTotalStagnationOfLength (rnBinade p) (binadePreservedBits p) x M := by
  simp only [hasTotalStagnationOfLength_iff, totalStagnationCount_neg_binade]

/-- Negating the addend sequence preserves single-step total absorption under `formatRound fmt`. -/
theorem isTotalAbsorptionStep_neg_format_iff (fmt : BinaryFormat) {n : ℕ} (x : Fin n → ℝ)
    (i : Fin (n - 1)) :
    IsTotalAbsorptionStep (formatRound fmt) (formatPreservedBits fmt) (-x) i ↔
      IsTotalAbsorptionStep (formatRound fmt) (formatPreservedBits fmt) x i :=
  (neg_symm_core (formatRound_neg fmt) (fun _ _ ↦ by simp [formatPreservedBits_def]) x).1 i

/-- Negating the addend sequence preserves `totalStagnationCount` under `formatRound fmt`. -/
theorem totalStagnationCount_neg_format (fmt : BinaryFormat) {n : ℕ} (x : Fin n → ℝ) :
    totalStagnationCount (formatRound fmt) (formatPreservedBits fmt) (-x) =
      totalStagnationCount (formatRound fmt) (formatPreservedBits fmt) x :=
  (neg_symm_core (formatRound_neg fmt) (fun _ _ ↦ by simp [formatPreservedBits_def]) x).2

/-- Negating the addend sequence preserves `HasTotalStagnation` under `formatRound fmt`. -/
theorem hasTotalStagnation_neg_format_iff (fmt : BinaryFormat) {n : ℕ} (x : Fin n → ℝ) :
    HasTotalStagnation (formatRound fmt) (formatPreservedBits fmt) (-x) ↔
      HasTotalStagnation (formatRound fmt) (formatPreservedBits fmt) x := by
  simp only [hasTotalStagnation_iff, totalStagnationCount_neg_format]

/-- Negating the addend sequence preserves `HasTotalStagnationOfLength` under `formatRound fmt`. -/
theorem hasTotalStagnationOfLength_neg_format_iff (fmt : BinaryFormat) {n : ℕ} (x : Fin n → ℝ)
    (M : ℕ) : HasTotalStagnationOfLength (formatRound fmt) (formatPreservedBits fmt) (-x) M ↔
      HasTotalStagnationOfLength (formatRound fmt) (formatPreservedBits fmt) x M := by
  simp only [hasTotalStagnationOfLength_iff, totalStagnationCount_neg_format]

end NegativeSymmetry

/-! ### Decreasing and nonincreasing sequences (`main.tex:308-322`) -/

section DecreasingExamples

/-- Full-length (`M = n - 1`) total stagnation for a strictly positive, strictly decreasing
sequence of precision-`p` binary floats under `rnBinade p`. -/
theorem thm_stagn0_binade_full {p n : ℕ} (hp : 1 ≤ p) (hn : 2 ≤ n) :
    ∃ x : Fin n → ℝ, (∀ i, IsBinaryFloat p (x i)) ∧ (∀ i, 0 < x i) ∧
      (∀ i j : Fin n, i < j → x j < x i) ∧
      HasTotalStagnationOfLength (rnBinade p) (binadePreservedBits p) x (n - 1) ∧
      recursiveSum (rnBinade p) x = x ⟨0, by omega⟩ := by
  let x : Fin n → ℝ := fun i ↦ if i.1 = 0 then 1 else (2 : ℝ) ^ (-(p : ℤ) - 1 - (i.1 : ℤ))
  have hx_pos : ∀ i, 0 < x i := fun i ↦ by dsimp [x]; split_ifs <;> positivity
  have habs {k : ℕ} (hk : k + 1 < n) : binadePreservedBits p 1 (x ⟨k + 1, hk⟩) = 0 ∧
      rnBinade p (1 + x ⟨k + 1, hk⟩) = 1 := totalAbsorption_binade_of_lt_half_ulp hp
    (isBinaryFloat_one hp) one_pos (hx_pos _)
    (by dsimp [x]; exact zpow_lt_half_binadeUlp _ le_rfl (by omega))
  have hs : ∀ k < n, recursiveSumAux (rnBinade p) x k = 1 := fun k hk ↦ by
    induction k with
    | zero => rw [recursiveSumAux_zero]; split_ifs; simp [x]
    | succ k ih => rw [recursiveSumAux_succ]; split_ifs; rw [ih (by omega)]; exact (habs hk).2
  refine ⟨x, fun i ↦ by dsimp [x]; split_ifs; exacts [isBinaryFloat_one hp,
    isBinaryFloat_zpow_two hp _], hx_pos, fun i j hij ↦ by
      have hlt : i.1 < j.1 := hij; dsimp [x]; split_ifs <;> first | omega |
        ((try rw [← zpow_zero (2 : ℝ)]); exact zpow_lt_zpow_right₀ one_lt_two (by omega)),
    hasTotalStagnationOfLength_of_iff_sub 0 (by omega) le_rfl (by omega) x fun i ↦ by
      have hi_lt := i.isLt; rw [isTotalAbsorptionStep_iff, hs i.1 (by omega)]
      exact iff_of_true ⟨(habs (by omega)).1, Or.inl (habs (by omega)).2⟩ ⟨Nat.zero_le _, by omega⟩,
    by rw [recursiveSum_def, ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h, hs _ (by omega)]
       simp [x]⟩

private lemma stagn0_tail_zero_core (rnd : ℝ → ℝ) (ubits : ℝ → ℝ → ℕ) {n M : ℕ} (hn : 2 ≤ n)
    (hM1 : 1 ≤ M) (hMn : M ≤ n - 1) {a b : ℝ} (hb0 : 0 ≤ b) (hba : b ≤ a)
    (hfa : rnd a = a) (habs : ubits a b = 0 ∧ rnd (a + b) = a) (hub0 : ubits a 0 ≠ 0) :
    let x : Fin n → ℝ := fun i ↦ if i.1 = 0 then a else if i.1 ≤ M then b else 0
    (∀ i, 0 ≤ x i) ∧ (∀ i j : Fin n, i ≤ j → x j ≤ x i) ∧
      (∀ k : ℕ, recursiveSumAux rnd x k = a) ∧ HasTotalStagnationOfLength rnd ubits x M := by
  intro x; have ha0 : 0 ≤ a := le_trans hb0 hba; have h0n : 0 < n := by omega
  have hs : ∀ k : ℕ, recursiveSumAux rnd x k = a := fun k ↦ by
    induction k with
    | zero => rw [recursiveSumAux_zero]; split_ifs; simp [x]
    | succ k ih =>
      rw [recursiveSumAux_succ]; split_ifs <;>
        first | exact ih | (rw [ih]; dsimp [x]; split_ifs; exacts [habs.2, by rwa [add_zero]])
  refine ⟨fun i ↦ by dsimp [x]; split_ifs; exacts [ha0, hb0, le_rfl], fun i j hij ↦ by
    have hle : i.1 ≤ j.1 := hij; dsimp [x]
    split_ifs <;> first | exact le_rfl | exact hba | exact hb0 | exact ha0 | omega, hs,
    hasTotalStagnationOfLength_of_iff_sub 0 hM1 hMn (by omega) x fun i ↦ by
      have hi_lt := i.isLt; rw [isTotalAbsorptionStep_iff, hs i.1]; dsimp [x]; split_ifs
      · exact iff_of_true ⟨habs.1, Or.inl habs.2⟩ ⟨Nat.zero_le _, by omega⟩
      · exact iff_of_false (fun ⟨h0, _⟩ ↦ hub0 h0) (by omega)⟩

/-- Existence of a nonnegative, nonincreasing sequence of precision-`p` binary floats exhibiting
total stagnation of exact length `M` for any `1 ≤ M ≤ n - 1`. -/
theorem thm_stagn0_binade {p n M : ℕ} (hp : 1 ≤ p) (hn : 2 ≤ n) (hM1 : 1 ≤ M) (hMn : M ≤ n - 1) :
    ∃ x : Fin n → ℝ, (∀ i, IsBinaryFloat p (x i)) ∧ (∀ i, 0 ≤ x i) ∧
      (∀ i j : Fin n, i ≤ j → x j ≤ x i) ∧
      HasTotalStagnationOfLength (rnBinade p) (binadePreservedBits p) x M := by
  obtain ⟨hnn, hninc, _, hstag⟩ := stagn0_tail_zero_core (rnBinade p) (binadePreservedBits p) hn
    hM1 hMn (by positivity) ((zpow_le_zpow_right₀ one_le_two (by omega)).trans_eq (zpow_zero _))
    (rnBinade_one hp) (totalAbsorption_binade_of_lt_half_ulp hp (isBinaryFloat_one hp) one_pos
      (by positivity) (zpow_lt_half_binadeUlp (-(p : ℤ) - 2) le_rfl (by omega)))
    (by rw [binadePreservedBits_zero_right]; omega)
  exact ⟨_, fun i ↦ by split_ifs; exacts [isBinaryFloat_one hp,
    isBinaryFloat_zpow_two hp _, isBinaryFloat_zero p], hnn, hninc, hstag⟩

/-- Existence of a nonnegative, nonincreasing sequence of finite IEEE-754 floats in `fmt`
with all partial sums finite and exact total stagnation length `M` for any `1 ≤ M ≤ n - 1`. -/
theorem thm_stagn0_format {fmt : BinaryFormat} (hexp : 2 ≤ fmt.expBits)
    (hspan : (fmt.precision : ℤ) + 2 ≤ fmt.maxNormalExponent - fmt.minNormalExponent)
    {n M : ℕ} (hn : 2 ≤ n) (hM1 : 1 ≤ M) (hMn : M ≤ n - 1) :
    ∃ x : Fin n → ℝ, (∀ i, IsFiniteBinaryFloat fmt (x i)) ∧ (∀ i, 0 ≤ x i) ∧
      (∀ i j : Fin n, i ≤ j → x j ≤ x i) ∧
      (∀ k, IsFiniteBinaryFloat fmt (recursiveSumAux (formatRound fmt) x k)) ∧
      HasTotalStagnationOfLength (formatRound fmt) (formatPreservedBits fmt) x M := by
  let e : ℤ := fmt.minNormalExponent + (fmt.precision : ℤ) + 2
  have he_lo : fmt.minNormalExponent ≤ e := by have := fmt.one_le_precision; omega
  have he_fin := isFiniteBinaryFloat_zpow_two he_lo (by omega : e ≤ fmt.maxNormalExponent)
  obtain ⟨hnn, hninc, hs, hstag⟩ := stagn0_tail_zero_core (formatRound fmt)
    (formatPreservedBits fmt) hn hM1 hMn (smallestNormal_pos fmt).le
    (by rw [smallestNormal_def]; exact zpow_le_zpow_right₀ one_le_two he_lo)
    (formatRound_eq_self_of_isFiniteBinaryFloat he_fin)
    (totalAbsorption_formatPreservedBits_of_lt_half_ulp he_fin (by positivity) le_rfl
      (smallestNormal_lt_half_formatUlp fmt le_rfl))
    (by rw [formatPreservedBits_zero_right]; have := fmt.one_le_precision; omega)
  exact ⟨_, fun i ↦ by split_ifs; exacts [he_fin,
    isFiniteBinaryFloat_smallestNormal hexp, isFiniteBinaryFloat_zero fmt], hnn, hninc,
    fun k ↦ by rw [hs k]; exact he_fin, hstag⟩

private lemma stagn0_pos_core (rnd : ℝ → ℝ) (ubits : ℝ → ℝ → ℕ) {n M : ℕ} (hn : 2 ≤ n)
    (hM1 : 1 ≤ M) (hMn : M ≤ n - 1) {a b : ℝ} (ha0 : 0 < a) (hb0 : 0 < b) (hba : b ≤ a)
    (hfix : ∀ k : ℕ, 1 ≤ k → k ≤ n - M → rnd ((k : ℝ) * a) = (k : ℝ) * a)
    (habs : ubits (((n - M : ℕ) : ℝ) * a) b = 0 ∧
      rnd (((n - M : ℕ) : ℝ) * a + b) = ((n - M : ℕ) : ℝ) * a) :
    let x : Fin n → ℝ := fun i ↦ if i.1 < n - M then a else b
    (∀ i, 0 < x i) ∧ (∀ i j : Fin n, i ≤ j → x j ≤ x i) ∧
      (∀ k < n - M, recursiveSumAux rnd x k = ((k + 1 : ℕ) : ℝ) * a) ∧
      (∀ d : ℕ, recursiveSumAux rnd x (n - M - 1 + d) = ((n - M : ℕ) : ℝ) * a) ∧
      HasTotalStagnationOfLength rnd ubits x M := by
  intro x; have h0n : 0 < n := by omega
  have hs_lo : ∀ k < n - M, recursiveSumAux rnd x k = ((k + 1 : ℕ) : ℝ) * a := fun k hk ↦ by
    induction k with
    | zero => rw [recursiveSumAux_zero]; split_ifs; simp [x, show 0 < n - M by omega]
    | succ k ih =>
      have hkn : k + 1 < n := by omega
      rw [recursiveSumAux_succ]; split_ifs; rw [ih (by omega), show x ⟨k + 1, hkn⟩ = a by
        simp [x, hk], show ((k + 1 : ℕ) : ℝ) * a + a = ((k + 2 : ℕ) : ℝ) * a by push_cast; ring]
      exact hfix (k + 2) (by omega) (by omega)
  have hs_hi : ∀ d, recursiveSumAux rnd x (n - M - 1 + d) = ((n - M : ℕ) : ℝ) * a := fun d ↦ by
    induction d with
    | zero => simpa [show n - M - 1 + 1 = n - M by omega] using hs_lo (n - M - 1) (by omega)
    | succ d ih =>
      rw [show n - M - 1 + (d + 1) = (n - M - 1 + d) + 1 by omega, recursiveSumAux_succ]
      split_ifs with h <;> first | exact ih | (rw [ih, show x ⟨_, h⟩ = b by
        dsimp [x]; split_ifs <;> first | omega | rfl]; exact habs.2)
  refine ⟨fun i ↦ by dsimp [x]; split_ifs; exacts [ha0, hb0], fun i j hij ↦ by
    have hle : i.1 ≤ j.1 := hij; dsimp [x]; split_ifs <;>
      first | exact le_rfl | exact hba | omega, hs_lo, hs_hi,
    hasTotalStagnationOfLength_of_iff_sub (n - 1 - M) hM1 hMn (by omega) x fun i ↦ by
      have hi_lt := i.isLt; rw [isTotalAbsorptionStep_iff]
      by_cases hi : n - 1 - M ≤ i.1
      · have hsi := hs_hi (i.1 - (n - M - 1))
        rw [show n - M - 1 + (i.1 - (n - M - 1)) = i.1 by omega] at hsi
        rw [hsi, show x ⟨i.1 + 1, by omega⟩ = b by dsimp [x]; split_ifs <;> first | rfl | omega]
        exact iff_of_true ⟨habs.1, Or.inl habs.2⟩ ⟨hi, by omega⟩
      · rw [hs_lo i.1 (by omega), show x ⟨i.1 + 1, by omega⟩ = a by
            simp [x, show i.1 + 1 < n - M by omega],
          show ((i.1 + 1 : ℕ) : ℝ) * a + a = ((i.1 + 2 : ℕ) : ℝ) * a by push_cast; ring,
          hfix (i.1 + 2) (by omega) (by omega)]
        refine iff_of_false (fun ⟨_, h⟩ ↦ ?_) (by omega)
        push_cast at h; rcases h with h | h <;> nlinarith [mul_nonneg (Nat.cast_nonneg i.1) ha0.le]⟩

/-- Strictly positive version of `thm_stagn0_binade` when `n - M ≤ 2 ^ p`. -/
theorem thm_stagn0_binade_pos {p n M : ℕ} (hp : 1 ≤ p) (hn : 2 ≤ n) (hM1 : 1 ≤ M)
    (hMn : M ≤ n - 1) (hK : n - M ≤ 2 ^ p) :
    ∃ x : Fin n → ℝ, (∀ i, IsBinaryFloat p (x i)) ∧ (∀ i, 0 < x i) ∧
      (∀ i j : Fin n, i ≤ j → x j ≤ x i) ∧
      HasTotalStagnationOfLength (rnBinade p) (binadePreservedBits p) x M := by
  obtain ⟨hpos, hninc, _, _, hstag⟩ := stagn0_pos_core (rnBinade p) (binadePreservedBits p) hn
    hM1 hMn (a := (1 : ℝ)) (b := (2 : ℝ) ^ (-(p : ℤ) - 2)) one_pos (by positivity)
    ((zpow_le_zpow_right₀ one_le_two (by omega)).trans_eq (zpow_zero _))
    (fun k hk1 hk2 ↦ (mul_one (k : ℝ)).symm ▸ rnBinade_eq_self_of_isBinaryFloat hp
      (isBinaryFloat_natCast_of_le_two_pow hp hk1 (by omega)))
    (by simpa only [mul_one] using totalAbsorption_binade_of_lt_half_ulp hp
          (isBinaryFloat_natCast_of_le_two_pow hp (by omega) hK)
          (by exact_mod_cast (by omega : 0 < n - M)) (by positivity)
          (zpow_lt_half_binadeUlp _ (by exact_mod_cast (by omega : 1 ≤ n - M)) (by omega)))
  exact ⟨_, fun i ↦ by split_ifs; exacts [isBinaryFloat_one hp, isBinaryFloat_zpow_two hp _],
    hpos, hninc, hstag⟩

/-- Strictly positive version of `thm_stagn0_format` under `n - M ≤ 2 ^ fmt.precision` and
`(2 : ℤ) * fmt.precision + 2 ≤ fmt.maxNormalExponent - fmt.minNormalExponent`. -/
theorem thm_stagn0_format_pos {fmt : BinaryFormat} (hexp : 2 ≤ fmt.expBits)
    (hspan : (2 : ℤ) * fmt.precision + 2 ≤ fmt.maxNormalExponent - fmt.minNormalExponent)
    {n M : ℕ} (hn : 2 ≤ n) (hM1 : 1 ≤ M) (hMn : M ≤ n - 1) (hK : n - M ≤ 2 ^ fmt.precision) :
    ∃ x : Fin n → ℝ, (∀ i, IsFiniteBinaryFloat fmt (x i)) ∧ (∀ i, 0 < x i) ∧
      (∀ i j : Fin n, i ≤ j → x j ≤ x i) ∧
      (∀ k, IsFiniteBinaryFloat fmt (recursiveSumAux (formatRound fmt) x k)) ∧
      HasTotalStagnationOfLength (formatRound fmt) (formatPreservedBits fmt) x M := by
  let e : ℤ := fmt.minNormalExponent + (fmt.precision : ℤ) + 2
  have he_lo : fmt.minNormalExponent ≤ e := by have := fmt.one_le_precision; omega
  have he_fin := isFiniteBinaryFloat_zpow_two he_lo (by omega : e ≤ fmt.maxNormalExponent)
  have hK_fin := isFiniteBinaryFloat_natCast_mul_zpow (by omega : 1 ≤ n - M) hK he_lo (by omega)
  have hK1 : (1 : ℝ) ≤ ((n - M : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n - M)
  obtain ⟨hpos, hninc, hs_lo, hs_hi, hstag⟩ := stagn0_pos_core (formatRound fmt)
    (formatPreservedBits fmt) hn hM1 hMn (a := (2 : ℝ) ^ e) (b := smallestNormal fmt)
    (by positivity) (smallestNormal_pos fmt)
    (by rw [smallestNormal_def]; exact zpow_le_zpow_right₀ one_le_two he_lo)
    (fun k hk1 hk2 ↦ formatRound_eq_self_of_isFiniteBinaryFloat
      (isFiniteBinaryFloat_natCast_mul_zpow hk1 (by omega) he_lo (by omega)))
    (totalAbsorption_formatPreservedBits_of_lt_half_ulp hK_fin (by positivity) le_rfl
      (smallestNormal_lt_half_formatUlp fmt (le_mul_of_one_le_left (by positivity) hK1)))
  refine ⟨_, fun i ↦ by split_ifs; exacts [he_fin, isFiniteBinaryFloat_smallestNormal hexp],
    hpos, hninc, fun k ↦ by
      rcases lt_or_ge k (n - M) with hk | hk
      · rw [hs_lo k hk]
        exact isFiniteBinaryFloat_natCast_mul_zpow (by omega) (by omega) he_lo (by omega)
      · rw [show k = n - M - 1 + (k - (n - M - 1)) by omega, hs_hi _]; exact hK_fin, hstag⟩

/-- Specialization of `thm_stagn0_format_pos` to IEEE-754 `binary16`. -/
theorem thm_stagn0_binary16 {n M : ℕ} (hn : 2 ≤ n) (hM1 : 1 ≤ M) (hMn : M ≤ n - 1)
    (hK : n - M ≤ 2048) : ∃ x : Fin n → ℝ, (∀ i, IsFiniteBinaryFloat binary16Format (x i)) ∧
      (∀ i, 0 < x i) ∧ (∀ i j : Fin n, i ≤ j → x j ≤ x i) ∧ (∀ k, IsFiniteBinaryFloat
        binary16Format (recursiveSumAux (formatRound binary16Format) x k)) ∧
      HasTotalStagnationOfLength (formatRound binary16Format) (formatPreservedBits binary16Format)
        x M := thm_stagn0_format_pos (by rw [binary16Format_def]; norm_num)
  (by have := binary16Format_params; omega) hn hM1 hMn (by rw [binary16Format_params.1]; omega)

/-- Specialization of `thm_stagn0_format_pos` to IEEE-754 `binary32`. -/
theorem thm_stagn0_binary32 {n M : ℕ} (hn : 2 ≤ n) (hM1 : 1 ≤ M) (hMn : M ≤ n - 1)
    (hK : n - M ≤ 2 ^ 24) : ∃ x : Fin n → ℝ, (∀ i, IsFiniteBinaryFloat binary32Format (x i)) ∧
      (∀ i, 0 < x i) ∧ (∀ i j : Fin n, i ≤ j → x j ≤ x i) ∧ (∀ k, IsFiniteBinaryFloat
        binary32Format (recursiveSumAux (formatRound binary32Format) x k)) ∧
      HasTotalStagnationOfLength (formatRound binary32Format) (formatPreservedBits binary32Format)
        x M := thm_stagn0_format_pos (by rw [binary32Format_def]; norm_num)
  (by have := binary32Format_params; omega) hn hM1 hMn (by rw [binary32Format_params.1]; exact hK)

/-- Specialization of `thm_stagn0_format_pos` to IEEE-754 `binary64`. -/
theorem thm_stagn0_binary64 {n M : ℕ} (hn : 2 ≤ n) (hM1 : 1 ≤ M) (hMn : M ≤ n - 1)
    (hK : n - M ≤ 2 ^ 53) : ∃ x : Fin n → ℝ, (∀ i, IsFiniteBinaryFloat binary64Format (x i)) ∧
      (∀ i, 0 < x i) ∧ (∀ i j : Fin n, i ≤ j → x j ≤ x i) ∧ (∀ k, IsFiniteBinaryFloat
        binary64Format (recursiveSumAux (formatRound binary64Format) x k)) ∧
      HasTotalStagnationOfLength (formatRound binary64Format) (formatPreservedBits binary64Format)
        x M := thm_stagn0_format_pos (by rw [binary64Format_def]; norm_num)
  (by have := binary64Format_params; omega) hn hM1 hMn (by rw [binary64Format_params.1]; exact hK)

end DecreasingExamples

/-! ### Increasing sequences (`main.tex:324-330`) -/

section IncreasingExamples

private def stagn1Exp (p n M : ℕ) (e₀ : ℤ) (i : ℕ) : ℤ :=
  let K := n - M
  if K = 1 then e₀ + (i : ℤ) * ((p : ℤ) + 1) else if i = 0 then e₀ + 1
  else if i < K then e₀ + (i : ℤ) else e₀ + (K : ℤ) + ((i : ℤ) - (K : ℤ) + 1) * ((p : ℤ) + 1)

private def stagn1SumExp (p n M : ℕ) (e₀ : ℤ) (k : ℕ) : ℤ :=
  if n - M = 1 then e₀ + (k : ℤ) * ((p : ℤ) + 1)
  else if k < n - M then e₀ + (k : ℤ) + 1 else stagn1Exp p n M e₀ k

private lemma stagn1Exp_bounds {p n M : ℕ} (hp : 1 ≤ p) (hn : 2 ≤ n) (hM1 : 1 ≤ M)
    (hMn : M ≤ n - 1) (e₀ : ℤ) {i : ℕ} (hi : i < n) : e₀ ≤ stagn1Exp p n M e₀ i ∧
      stagn1Exp p n M e₀ i ≤ e₀ + ((n - M : ℕ) : ℤ) + (M : ℤ) * ((p : ℤ) + 1) := by
  have hm : 0 ≤ (M : ℤ) * ((p : ℤ) + 1) := by positivity
  have hKM : ((n - M : ℕ) : ℤ) + (M : ℤ) = (n : ℤ) := by omega
  dsimp [stagn1Exp]; split_ifs <;> exact ⟨by nlinarith, by nlinarith⟩

private lemma stagn1SumExp_bounds {p n M : ℕ} (hp : 1 ≤ p) (hn : 2 ≤ n) (hM1 : 1 ≤ M)
    (hMn : M ≤ n - 1) (e₀ : ℤ) {k : ℕ} (hk : k < n) : e₀ ≤ stagn1SumExp p n M e₀ k ∧
      stagn1SumExp p n M e₀ k ≤ e₀ + ((n - M : ℕ) : ℤ) + (M : ℤ) * ((p : ℤ) + 1) := by
  dsimp [stagn1SumExp]; split_ifs with hK1 hkK
  · simpa [stagn1Exp, hK1] using stagn1Exp_bounds hp hn hM1 hMn e₀ hk
  · exact ⟨by omega, by nlinarith [show 0 ≤ (M : ℤ) * ((p : ℤ) + 1) by positivity]⟩
  · exact stagn1Exp_bounds hp hn hM1 hMn e₀ hk

private lemma stagn1Exp_mono {p n M : ℕ} (hp : 1 ≤ p) (e₀ : ℤ) {i j : ℕ} (hij : i ≤ j) :
    stagn1Exp p n M e₀ i ≤ stagn1Exp p n M e₀ j := by
  dsimp [stagn1Exp]; split_ifs <;> first | omega | nlinarith

private lemma stagn1Exp_strictMono_tail {p n M : ℕ} (hp : 1 ≤ p) (e₀ : ℤ) {i j : ℕ}
    (hi1 : 1 ≤ i) (hij : i < j) : stagn1Exp p n M e₀ i < stagn1Exp p n M e₀ j := by
  dsimp [stagn1Exp]; split_ifs <;> first | omega | nlinarith

private lemma left_absorb_step_zpow {p : ℕ} (hp : 1 ≤ p) {e₁ e₂ : ℤ}
    (hgap : (p : ℤ) + 1 ≤ e₂ - e₁) :
    binadePreservedBits p ((2 : ℝ) ^ e₁) ((2 : ℝ) ^ e₂) = 0 ∧
      rnBinade p ((2 : ℝ) ^ e₁ + (2 : ℝ) ^ e₂) = (2 : ℝ) ^ e₂ := by
  have hlt : (2 : ℝ) ^ e₁ < binadeUlp p ((2 : ℝ) ^ e₂) / 2 := by
    rw [binadeUlp_zpow_two_half]; exact zpow_lt_zpow_right₀ one_lt_two (by omega)
  have habs := totalAbsorption_binade_of_lt_half_ulp hp (isBinaryFloat_zpow_two hp e₂)
    (by positivity) (by positivity) hlt
  exact ⟨by rw [binadePreservedBits_comm]; exact habs.1, by rw [add_comm]; exact habs.2⟩

private lemma stagn1_binade_core {p n M : ℕ} (hp : 1 ≤ p) (hn : 2 ≤ n) (hM1 : 1 ≤ M)
    (hMn : M ≤ n - 1) (e₀ : ℤ) :
    let x : Fin n → ℝ := fun i ↦ (2 : ℝ) ^ stagn1Exp p n M e₀ i.1
    (∀ i, IsBinaryFloat p (x i)) ∧ (∀ i, 0 < x i) ∧
      (∀ i j : Fin n, i ≤ j → x i ≤ x j) ∧ (∀ i j : Fin n, 1 ≤ i.1 → i < j → x i < x j) ∧
      (∀ k, ∃ E : ℤ, e₀ ≤ E ∧ E ≤ e₀ + ((n - M : ℕ) : ℤ) + (M : ℤ) * ((p : ℤ) + 1) ∧
        recursiveSumAux (rnBinade p) x k = (2 : ℝ) ^ E) ∧
      HasTotalStagnationOfLength (rnBinade p) (binadePreservedBits p) x M := by
  intro x; have h0n : 0 < n := by omega
  have hgap : ∀ k, n - M - 1 ≤ k →
      (p : ℤ) + 1 ≤ stagn1Exp p n M e₀ (k + 1) - stagn1SumExp p n M e₀ k := fun k hk ↦ by
    dsimp [stagn1SumExp, stagn1Exp]; split_ifs <;> first | omega | nlinarith
  have hs_lt : ∀ k, 2 ≤ n - M → k < n - M → stagn1SumExp p n M e₀ k = e₀ + (k : ℤ) + 1 :=
    fun k hK2 hk ↦ by dsimp [stagn1SumExp]; split_ifs <;> omega
  have hx_lt : ∀ k, 1 ≤ k → k < n - M → stagn1Exp p n M e₀ k = e₀ + (k : ℤ) := fun k h1 hk ↦ by
    dsimp [stagn1Exp]; split_ifs <;> omega
  have hstep_grow : ∀ {k : ℕ} (hk : k + 1 < n) (hlt : k + 1 < n - M), (2 : ℝ) ^ stagn1SumExp
      p n M e₀ k + x ⟨k + 1, hk⟩ = (2 : ℝ) ^ stagn1SumExp p n M e₀ (k + 1) := fun {k} hk hlt ↦ by
    dsimp [x]; rw [hs_lt _ (by omega) (by omega), hx_lt _ (by omega) hlt, hs_lt _ (by omega) hlt]
    push_cast; rw [show e₀ + ((k : ℤ) + 1) = e₀ + (k : ℤ) + 1 by ring, ← two_mul,
      ← zpow_one_add₀ two_ne_zero]; congr 1; ring
  have hs_eq : ∀ k < n,
      recursiveSumAux (rnBinade p) x k = (2 : ℝ) ^ stagn1SumExp p n M e₀ k := fun k hk ↦ by
    induction k with
    | zero =>
      rw [recursiveSumAux_zero]; split_ifs; dsimp [x, stagn1SumExp, stagn1Exp]; split_ifs <;> simp
    | succ k ih =>
      rw [recursiveSumAux_succ]; split_ifs; rw [ih (by omega)]
      by_cases hlt : k + 1 < n - M
      · rw [hstep_grow hk hlt]; exact rnBinade_zpow_two hp _
      · rw [show stagn1SumExp p n M e₀ (k + 1) = stagn1Exp p n M e₀ (k + 1) by
          dsimp [stagn1SumExp, stagn1Exp]; split_ifs <;> rfl]
        exact (left_absorb_step_zpow hp (hgap k (by omega))).2
  refine ⟨fun i ↦ isBinaryFloat_zpow_two hp _, fun i ↦ by dsimp [x]; positivity,
    fun i j hij ↦ zpow_le_zpow_right₀ one_le_two (stagn1Exp_mono hp e₀ hij),
    fun i j hi1 hij ↦ zpow_lt_zpow_right₀ one_lt_two (stagn1Exp_strictMono_tail hp e₀ hi1 hij),
    fun k ↦ by
      rcases lt_or_ge k n with hkn | hkn
      · have hb := stagn1SumExp_bounds hp hn hM1 hMn e₀ hkn; exact ⟨_, hb.1, hb.2, hs_eq k hkn⟩
      · have hb := stagn1SumExp_bounds hp hn hM1 hMn e₀ (by omega : n - 1 < n)
        rw [show k = n - 1 + (k - (n - 1)) by omega, recursiveSumAux_eq_of_ge (by omega) x]
        exact ⟨_, hb.1, hb.2, hs_eq (n - 1) (by omega)⟩,
    hasTotalStagnationOfLength_of_iff_sub (n - 1 - M) hM1 hMn (by omega) x fun i ↦ by
      have hi_lt := i.isLt; rw [isTotalAbsorptionStep_iff, hs_eq i.1 (by omega)]
      by_cases hi : n - 1 - M ≤ i.1
      · have habs := left_absorb_step_zpow hp (hgap i.1 (by omega))
        exact iff_of_true ⟨habs.1, Or.inr habs.2⟩ ⟨hi, by omega⟩
      · rw [hstep_grow (by omega) (by omega), rnBinade_zpow_two hp]
        refine iff_of_false (fun ⟨_, h⟩ ↦ ?_) (by omega)
        rcases h with h | h
        · rw [hs_lt _ (by omega) (by omega), hs_lt _ (by omega) (by omega)] at h
          exact (zpow_lt_zpow_right₀ one_lt_two (by push_cast; omega)).ne' h
        · dsimp [x] at h; rw [hs_lt _ (by omega) (by omega), hx_lt _ (by omega) (by omega)] at h
          exact (zpow_lt_zpow_right₀ one_lt_two (by push_cast; omega)).ne' h⟩

/-- Existence of a strictly positive, nondecreasing sequence of precision-`p` binary floats,
strictly increasing on `x₂, ..., xₙ`, exhibiting total stagnation of exact length `M` for any
`1 ≤ M ≤ n - 1` under `rnBinade p`. -/
theorem thm_stagn1_binade {p n M : ℕ} (hp : 1 ≤ p) (hn : 2 ≤ n) (hM1 : 1 ≤ M) (hMn : M ≤ n - 1) :
    ∃ x : Fin n → ℝ, (∀ i, IsBinaryFloat p (x i)) ∧ (∀ i, 0 < x i) ∧
      (∀ i j : Fin n, i ≤ j → x i ≤ x j) ∧
      (∀ i j : Fin n, 1 ≤ i.1 → i < j → x i < x j) ∧
      HasTotalStagnationOfLength (rnBinade p) (binadePreservedBits p) x M :=
  let c := stagn1_binade_core hp hn hM1 hMn 0
  ⟨_, c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2.2⟩

/-- Existence of a strictly positive, nondecreasing sequence of finite IEEE-754 floats in `fmt`,
strictly increasing on `x₂, ..., xₙ`, with all partial sums finite and exact total stagnation
length `M`. -/
theorem thm_stagn1_format {fmt : BinaryFormat} {n M : ℕ}
    (hn : 2 ≤ n) (hM1 : 1 ≤ M) (hMn : M ≤ n - 1)
    (hspan : ((n - M : ℕ) : ℤ) + (M : ℤ) * ((fmt.precision : ℤ) + 1) ≤
      fmt.maxNormalExponent - fmt.minNormalExponent) :
    ∃ x : Fin n → ℝ, (∀ i, IsFiniteBinaryFloat fmt (x i)) ∧ (∀ i, 0 < x i) ∧
      (∀ i j : Fin n, i ≤ j → x i ≤ x j) ∧
      (∀ i j : Fin n, 1 ≤ i.1 → i < j → x i < x j) ∧
      (∀ k, IsFiniteBinaryFloat fmt (recursiveSumAux (formatRound fmt) x k)) ∧
      HasTotalStagnationOfLength (formatRound fmt) (formatPreservedBits fmt) x M := by
  let e₀ : ℤ := fmt.minNormalExponent
  let x : Fin n → ℝ := fun i ↦ (2 : ℝ) ^ stagn1Exp fmt.precision n M e₀ i.1
  obtain ⟨_, hx_pos, hx_ndec, hx_inc, hs_pow, hstag⟩ :=
    stagn1_binade_core fmt.one_le_precision hn hM1 hMn e₀
  have hx_lo (i : Fin n) := (stagn1Exp_bounds fmt.one_le_precision hn hM1 hMn e₀ i.isLt).1
  have hs_norm (k) : smallestNormal fmt ≤ recursiveSumAux (rnBinade fmt.precision) x k := by
    obtain ⟨E, hE, _, hq⟩ := hs_pow k
    rw [hq, smallestNormal_def]; exact zpow_le_zpow_right₀ one_le_two hE
  have hs_eq (k) : recursiveSumAux (formatRound fmt) x k =
      recursiveSumAux (rnBinade fmt.precision) x k := by
    induction k with
    | zero => simp [recursiveSumAux_zero]
    | succ k ih =>
      rw [recursiveSumAux_succ, recursiveSumAux_succ]; split_ifs with hk <;> first | exact ih |
        (rw [ih]; exact formatRound_of_smallestNormal_le
          (le_trans (by linarith [hs_norm k, hx_pos ⟨k + 1, hk⟩]) (le_abs_self _)))
  have hstep_iff (i : Fin (n - 1)) : IsTotalAbsorptionStep (formatRound fmt)
      (formatPreservedBits fmt) x i ↔ IsTotalAbsorptionStep (rnBinade fmt.precision)
      (binadePreservedBits fmt.precision) x i := by
    have hi : i.1 + 1 < n := by have := i.isLt; omega
    have ha0 : recursiveSumAux (rnBinade fmt.precision) x i.1 ≠ 0 := by
      linarith [smallestNormal_pos fmt, hs_norm i.1]
    rw [isTotalAbsorptionStep_iff, isTotalAbsorptionStep_iff, hs_eq i.1,
      formatPreservedBits_def, binadePreservedBits_def,
      ite_eq_right (not_or.mpr ⟨ha0, (hx_pos _).ne'⟩),
      ite_eq_right (not_or.mpr ⟨ha0, (hx_pos _).ne'⟩),
      formatExponent_of_smallestNormal_le (le_trans (hs_norm i.1) (le_abs_self _)),
      formatExponent_of_smallestNormal_le (by
        rw [abs_of_pos (hx_pos _), smallestNormal_def]
        exact zpow_le_zpow_right₀ one_le_two (hx_lo ⟨i.1 + 1, hi⟩)),
      formatRound_of_smallestNormal_le (le_trans
        (by linarith [hs_norm i.1, hx_pos ⟨i.1 + 1, hi⟩]) (le_abs_self _))]
  refine ⟨x, fun i ↦ isFiniteBinaryFloat_zpow_two (hx_lo i) (by
      have := (stagn1Exp_bounds fmt.one_le_precision hn hM1 hMn e₀ i.isLt).2; omega),
    hx_pos, hx_ndec, hx_inc, fun k ↦ by
      obtain ⟨E, hElo, _, hk_eq⟩ := hs_pow k
      rw [hs_eq k, hk_eq]; exact isFiniteBinaryFloat_zpow_two hElo (by omega), by
    classical
    rw [hasTotalStagnationOfLength_iff, totalStagnationCount_eq_card] at hstag ⊢
    refine ⟨hstag.1, hstag.2.1, Eq.trans ?_ hstag.2.2⟩; congr 1; ext i; simp [hstep_iff]; rfl⟩

/-- Specialization of `thm_stagn1_format` to IEEE-754 `binary32`. -/
theorem thm_stagn1_binary32 {n M : ℕ} (hn : 2 ≤ n) (hM1 : 1 ≤ M) (hMn : M ≤ n - 1)
    (hspan : ((n - M : ℕ) : ℤ) + (M : ℤ) * 25 ≤ 253) : ∃ x : Fin n → ℝ,
      (∀ i, IsFiniteBinaryFloat binary32Format (x i)) ∧ (∀ i, 0 < x i) ∧
      (∀ i j : Fin n, i ≤ j → x i ≤ x j) ∧
      (∀ i j : Fin n, 1 ≤ i.1 → i < j → x i < x j) ∧ (∀ k, IsFiniteBinaryFloat
        binary32Format (recursiveSumAux (formatRound binary32Format) x k)) ∧
      HasTotalStagnationOfLength (formatRound binary32Format)
        (formatPreservedBits binary32Format) x M := thm_stagn1_format hn hM1 hMn
  (by rw [binary32Format_params.1, binary32Format_params.2.2.1, binary32Format_params.2.2.2]; omega)

/-- Specialization of `thm_stagn1_format` to IEEE-754 `binary64`. -/
theorem thm_stagn1_binary64 {n M : ℕ} (hn : 2 ≤ n) (hM1 : 1 ≤ M) (hMn : M ≤ n - 1)
    (hspan : ((n - M : ℕ) : ℤ) + (M : ℤ) * 54 ≤ 2045) : ∃ x : Fin n → ℝ,
      (∀ i, IsFiniteBinaryFloat binary64Format (x i)) ∧ (∀ i, 0 < x i) ∧
      (∀ i j : Fin n, i ≤ j → x i ≤ x j) ∧
      (∀ i j : Fin n, 1 ≤ i.1 → i < j → x i < x j) ∧ (∀ k, IsFiniteBinaryFloat
        binary64Format (recursiveSumAux (formatRound binary64Format) x k)) ∧
      HasTotalStagnationOfLength (formatRound binary64Format)
        (formatPreservedBits binary64Format) x M := thm_stagn1_format hn hM1 hMn
  (by rw [binary64Format_params.1, binary64Format_params.2.2.1, binary64Format_params.2.2.2]; omega)

end IncreasingExamples

/-! ### Consecutive same-sign stagnation witnesses (`main.tex:1479-1481`) -/

section SameSignLongestWitnesses

private lemma longestRunAux_invariant (s : ℕ → ℤ) :
    ∀ m : ℕ, (longestRunAux s m).1 ≤ (longestRunAux s m).2 ∧
      (longestRunAux s m).2 ≤ ((Finset.range m).filter (fun k ↦ s k ≠ 0)).card
  | 0 => by simp
  | m + 1 => by
    have ih := longestRunAux_invariant s m
    rw [longestRunAux_succ]
    by_cases hsm : s m = 0
    · simp only [hsm, ↓reduceIte]
      exact ⟨Nat.zero_le _, ih.2.trans (Finset.card_le_card (Finset.filter_subset_filter _
        (Finset.range_mono (Nat.le_succ m))))⟩
    · simp only [hsm, ↓reduceIte]
      have hcard : ((Finset.range (m + 1)).filter (fun k ↦ s k ≠ 0)).card =
          ((Finset.range m).filter (fun k ↦ s k ≠ 0)).card + 1 := by
        simp [Finset.range_add_one, Finset.filter_insert, hsm]
      rw [hcard]
      split_ifs
      · exact ⟨le_max_right _ _, max_le (ih.2.trans (Nat.le_succ _))
          ((Nat.succ_le_succ ih.1).trans (Nat.succ_le_succ ih.2))⟩
      · exact ⟨le_max_right _ _, max_le (ih.2.trans (Nat.le_succ _))
          (Nat.succ_le_succ (Nat.zero_le _))⟩

/-- `longestSameSignStagnation` never exceeds `totalStagnationCount`. -/
theorem longestSameSignStagnation_le_totalStagnationCount (rnd : ℝ → ℝ) (ubits : ℝ → ℝ → ℕ)
    {n : ℕ} (x : Fin n → ℝ) :
    longestSameSignStagnation rnd ubits x ≤ totalStagnationCount rnd ubits x := by
  classical
  rw [longestSameSignStagnation_def, totalStagnationCount_eq_card]
  refine (longestRunAux_invariant _ (n - 1)).2.trans ?_
  rcases Nat.eq_zero_or_pos (n - 1) with hn1 | hn1
  · simp [hn1]
  · refine Finset.card_le_card_of_injOn
      (fun k ↦ if hk : k < n - 1 then ⟨k, hk⟩ else ⟨0, hn1⟩) ?_ ?_
    · intro k hk
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hk
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, hk.1, ↓reduceDIte]
      exact isTotalAbsorptionStep_of_sameSignAbsorbSign_ne_zero (by simpa [hk.1] using hk.2)
    · intro k₁ hk₁ k₂ hk₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hk₁ hk₂
      simp only [hk₁.1, hk₂.1, ↓reduceDIte, Fin.mk.injEq] at heq
      exact heq

/-- `longestSameSignStagnation` is bounded above by `n - 1`. -/
theorem longestSameSignStagnation_le_sub_one (rnd : ℝ → ℝ) (ubits : ℝ → ℝ → ℕ) {n : ℕ}
    (x : Fin n → ℝ) :
    longestSameSignStagnation rnd ubits x ≤ n - 1 := by
  classical
  refine (longestSameSignStagnation_le_totalStagnationCount rnd ubits x).trans ?_
  rw [totalStagnationCount_eq_card]
  exact (Finset.card_filter_le (Finset.univ : Finset (Fin (n - 1)))
    (fun i ↦ IsTotalAbsorptionStep rnd ubits x i)).trans_eq (Finset.card_fin (n - 1))

/-- If no total absorption occurs, `longestSameSignStagnation` is `0`. -/
theorem longestSameSignStagnation_eq_zero_of_not (rnd : ℝ → ℝ) (ubits : ℝ → ℝ → ℕ) {n : ℕ}
    (x : Fin n → ℝ) (h : ¬ HasTotalStagnation rnd ubits x) :
    longestSameSignStagnation rnd ubits x = 0 := by
  have h0 : totalStagnationCount rnd ubits x = 0 := by
    have := mt (hasTotalStagnation_iff rnd ubits x).mpr h
    omega
  have hle := longestSameSignStagnation_le_totalStagnationCount rnd ubits x
  omega

private lemma longestRunAux_two (s : ℕ → ℤ) :
    (longestRunAux s 2).2 =
      if s 1 = 0 then (if s 0 = 0 then 0 else 1)
      else if s 0 = s 1 then 2 else 1 := by
  simp only [longestRunAux_succ, longestRunAux_zero]
  split_ifs <;> simp_all

private lemma longestSameSignStagnation_fin3 (rnd : ℝ → ℝ) (ubits : ℝ → ℝ → ℕ)
    (x : Fin 3 → ℝ) :
    longestSameSignStagnation rnd ubits x =
      if sameSignAbsorbSign rnd ubits x ⟨1, by omega⟩ = 0 then
        if sameSignAbsorbSign rnd ubits x ⟨0, by omega⟩ = 0 then 0 else 1
      else if sameSignAbsorbSign rnd ubits x ⟨0, by omega⟩ =
          sameSignAbsorbSign rnd ubits x ⟨1, by omega⟩ then 2 else 1 := by
  rw [longestSameSignStagnation_def]
  change (longestRunAux
    (fun k ↦ if hk : k < 3 - 1 then sameSignAbsorbSign rnd ubits x ⟨k, hk⟩ else 0)
    2).2 = _
  rw [longestRunAux_two]
  simp only [show (0 : ℕ) < 3 - 1 by omega, show (1 : ℕ) < 3 - 1 by omega, ↓reduceDIte]

private lemma totalStagnationCount_fin3_eq_two (rnd : ℝ → ℝ) (ubits : ℝ → ℝ → ℕ)
    (x : Fin 3 → ℝ) (h0 : IsTotalAbsorptionStep rnd ubits x ⟨0, by omega⟩)
    (h1 : IsTotalAbsorptionStep rnd ubits x ⟨1, by omega⟩) :
    totalStagnationCount rnd ubits x = 2 := by
  classical
  rw [totalStagnationCount_eq_card]
  have hall : (Finset.univ.filter fun i : Fin 2 ↦ IsTotalAbsorptionStep rnd ubits x i) =
      Finset.univ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    fin_cases i
    · exact h0
    · exact h1
  rw [hall, Finset.card_univ, Fintype.card_fin]

private lemma rnBinade24_neg_2pow26_plus_one :
    binadePreservedBits 24 1 (-(2 : ℝ) ^ 26) = 0 ∧
      rnBinade 24 ((1 : ℝ) + -(2 : ℝ) ^ 26) = -(2 : ℝ) ^ 26 := by
  have hexp1 : binadeExponent (1 : ℝ) = 0 := binadeExponent_one
  have hexp2 : binadeExponent (-(2 : ℝ) ^ 26) = 26 := by
    rw [binadeExponent_neg]
    simpa using binadeExponent_zpow_two 26
  have hub : binadePreservedBits 24 1 (-(2 : ℝ) ^ 26) = 0 := by
    rw [binadePreservedBits_eq_zero_iff 24 (by norm_num) (by norm_num), hexp1, hexp2]
    norm_num
  have hsum : (1 : ℝ) + -(2 : ℝ) ^ 26 = -(2 ^ 26 - 1 : ℝ) := by ring
  have hexp_s : binadeExponent ((2 : ℝ) ^ 26 - 1) = 25 := by
    rw [binadeExponent_eq_iff (by norm_num)]; norm_num
  have hulp_s : binadeUlp 24 (-(2 ^ 26 - 1 : ℝ)) = 4 := by
    rw [binadeUlp_neg, binadeUlp_of_ne_zero 24 (by norm_num), hexp_s]; norm_num
  have hre : roundEven ((-(2 ^ 26 - 1 : ℝ)) / 4) = -(2 ^ 24 : ℤ) := by
    apply roundEven_eq_of_abs_sub_lt_half
    norm_num
  have hrnd : rnBinade 24 ((1 : ℝ) + -(2 : ℝ) ^ 26) = -(2 : ℝ) ^ 26 := by
    rw [hsum, rnBinade_of_ne_zero 24 (by norm_num), hulp_s, hre]
    norm_num
  exact ⟨hub, hrnd⟩

private lemma rnBinade24_neg_2pow26_sub_one :
    binadePreservedBits 24 (-(2 : ℝ) ^ 26) (-1) = 0 ∧
      rnBinade 24 (-(2 : ℝ) ^ 26 + (-1 : ℝ)) = -(2 : ℝ) ^ 26 := by
  have hneg := totalAbsorption_binade_of_lt_half_ulp (p := 24) (by omega)
    (by simpa using isBinaryFloat_zpow_two (p := 24) (by omega) 26)
    (by norm_num : (0 : ℝ) < (2 : ℝ) ^ 26) one_pos (by
      rw [binadeUlp_of_ne_zero 24 (by norm_num),
        show binadeExponent ((2 : ℝ) ^ 26) = 26 by simpa using binadeExponent_zpow_two 26]
      norm_num)
  refine ⟨?_, ?_⟩
  · simpa [binadePreservedBits_def, binadeExponent_neg] using hneg.1
  · rw [show -(2 : ℝ) ^ 26 + (-1 : ℝ) = -((2 : ℝ) ^ 26 + 1) by ring, rnBinade_neg]
    linarith [hneg.2]

/-- Same-sign witness: `![1, 2^(-26), 2^(-26)]` in precision `24` has two consecutive positive
absorptions, so `longestSameSignStagnation = 2`. -/
theorem longestSameSignStagnation_sameSign_pos_witness :
    let x : Fin 3 → ℝ := ![1, (2 : ℝ) ^ (-26 : ℤ), (2 : ℝ) ^ (-26 : ℤ)]
    totalStagnationCount (rnBinade 24) (binadePreservedBits 24) x = 2 ∧
      longestSameSignStagnation (rnBinade 24) (binadePreservedBits 24) x = 2 := by
  let x : Fin 3 → ℝ := ![1, (2 : ℝ) ^ (-26 : ℤ), (2 : ℝ) ^ (-26 : ℤ)]
  have habs := totalAbsorption_binade_of_lt_half_ulp (p := 24) (by omega)
    (isBinaryFloat_one (by omega)) one_pos (by positivity : 0 < (2 : ℝ) ^ (-26 : ℤ)) (by
      rw [binadeUlp_one, machineEps_def]; norm_num)
  have hx1 : x ⟨1, by omega⟩ = (2 : ℝ) ^ (-26 : ℤ) := rfl
  have hx2 : x ⟨2, by omega⟩ = (2 : ℝ) ^ (-26 : ℤ) := rfl
  have hs0 : recursiveSumAux (rnBinade 24) x 0 = 1 := by simp [x]
  have hs1 : recursiveSumAux (rnBinade 24) x 1 = 1 := by
    rw [recursiveSumAux_succ, dite_eq_left (by omega : 0 + 1 < 3), hs0, hx1, habs.2]
  have hstep0 : IsTotalAbsorptionStep (rnBinade 24) (binadePreservedBits 24) x ⟨0, by omega⟩ := by
    rw [isTotalAbsorptionStep_iff, hs0, hx1]; exact ⟨habs.1, Or.inl habs.2⟩
  have hstep1 : IsTotalAbsorptionStep (rnBinade 24) (binadePreservedBits 24) x ⟨1, by omega⟩ := by
    rw [isTotalAbsorptionStep_iff, hs1, hx2]; exact ⟨habs.1, Or.inl habs.2⟩
  have hsign0 : sameSignAbsorbSign (rnBinade 24) (binadePreservedBits 24) x ⟨0, by omega⟩ = 1 :=
    sameSignAbsorbSign_eq_one hstep0 (by
      rw [hs0, show x ⟨0 + 1, by omega⟩ = (2 : ℝ) ^ (-26 : ℤ) from rfl, habs.2]
      norm_num)
  have hsign1 : sameSignAbsorbSign (rnBinade 24) (binadePreservedBits 24) x ⟨1, by omega⟩ = 1 :=
    sameSignAbsorbSign_eq_one hstep1 (by
      rw [hs1, show x ⟨1 + 1, by omega⟩ = (2 : ℝ) ^ (-26 : ℤ) from rfl, habs.2]
      norm_num)
  have hlong : longestSameSignStagnation (rnBinade 24) (binadePreservedBits 24) x = 2 := by
    rw [longestSameSignStagnation_fin3, hsign0, hsign1]; norm_num
  exact ⟨totalStagnationCount_fin3_eq_two _ _ x hstep0 hstep1, hlong⟩

/-- Mixed-sign left-absorption reset witness: on `![1, -(2^26), -1]` in precision `24`, step `0`
absorbs `+1` (by left absorption `fl(1 - 2^26) = -2^26`) and step `1` absorbs `-1`, so both
steps are total absorptions (`totalStagnationCount = 2`) yet `longestSameSignStagnation = 1`. -/
theorem longestSameSignStagnation_mixedSign_left_reset_witness :
    let x : Fin 3 → ℝ := ![1, -(2 : ℝ) ^ 26, -1]
    totalStagnationCount (rnBinade 24) (binadePreservedBits 24) x = 2 ∧
      longestSameSignStagnation (rnBinade 24) (binadePreservedBits 24) x = 1 := by
  let x : Fin 3 → ℝ := ![1, -(2 : ℝ) ^ 26, -1]
  obtain ⟨hub0, hrnd0⟩ := rnBinade24_neg_2pow26_plus_one
  obtain ⟨hub1, hrnd1⟩ := rnBinade24_neg_2pow26_sub_one
  have hx1 : x ⟨1, by omega⟩ = -(2 : ℝ) ^ 26 := rfl
  have hx2 : x ⟨2, by omega⟩ = -1 := rfl
  have hs0 : recursiveSumAux (rnBinade 24) x 0 = 1 := by simp [x]
  have hs1 : recursiveSumAux (rnBinade 24) x 1 = -(2 : ℝ) ^ 26 := by
    rw [recursiveSumAux_succ, dite_eq_left (by omega : 0 + 1 < 3), hs0, hx1, hrnd0]
  have hstep0 : IsTotalAbsorptionStep (rnBinade 24) (binadePreservedBits 24) x ⟨0, by omega⟩ := by
    rw [isTotalAbsorptionStep_iff, hs0, hx1]; exact ⟨hub0, Or.inr hrnd0⟩
  have hstep1 : IsTotalAbsorptionStep (rnBinade 24) (binadePreservedBits 24) x ⟨1, by omega⟩ := by
    rw [isTotalAbsorptionStep_iff, hs1, hx2]; exact ⟨hub1, Or.inl hrnd1⟩
  have hsign0 : sameSignAbsorbSign (rnBinade 24) (binadePreservedBits 24) x ⟨0, by omega⟩ = 1 :=
    sameSignAbsorbSign_eq_one hstep0 (by
      rw [hs0, show x ⟨0 + 1, by omega⟩ = -(2 : ℝ) ^ 26 from rfl, hrnd0]; norm_num)
  have hsign1 :
      sameSignAbsorbSign (rnBinade 24) (binadePreservedBits 24) x ⟨1, by omega⟩ = -1 :=
    sameSignAbsorbSign_eq_neg_one hstep1 (by
      rw [hs1, show x ⟨1 + 1, by omega⟩ = -1 from rfl, hrnd1]; norm_num)
  have hlong : longestSameSignStagnation (rnBinade 24) (binadePreservedBits 24) x = 1 := by
    rw [longestSameSignStagnation_fin3, hsign0, hsign1]; norm_num
  exact ⟨totalStagnationCount_fin3_eq_two _ _ x hstep0 hstep1, hlong⟩

/-- Mixed-sign same-absorbed-sign witness: on `![-1, 2^26, -1]` in precision `24`, step `0` absorbs
`-1` via left absorption (`fl(-1 + 2^26) = 2^26`) and step `1` absorbs `-1` via right absorption
(`fl(2^26 - 1) = 2^26`), giving `longestSameSignStagnation = 2`. -/
theorem longestSameSignStagnation_mixedSign_same_absorbed_witness :
    let x : Fin 3 → ℝ := ![-1, (2 : ℝ) ^ 26, -1]
    totalStagnationCount (rnBinade 24) (binadePreservedBits 24) x = 2 ∧
      longestSameSignStagnation (rnBinade 24) (binadePreservedBits 24) x = 2 := by
  let x : Fin 3 → ℝ := ![-1, (2 : ℝ) ^ 26, -1]
  obtain ⟨hub0_neg, hrnd0_neg⟩ := rnBinade24_neg_2pow26_plus_one
  have hub0 : binadePreservedBits 24 (-1) ((2 : ℝ) ^ 26) = 0 := by
    simpa [binadePreservedBits_def, binadeExponent_neg] using hub0_neg
  have hrnd0 : rnBinade 24 (-1 + (2 : ℝ) ^ 26) = (2 : ℝ) ^ 26 := by
    rw [show (-1 : ℝ) + (2 : ℝ) ^ 26 = -((1 : ℝ) + -(2 : ℝ) ^ 26) by ring, rnBinade_neg,
      hrnd0_neg, neg_neg]
  have hub1 : binadePreservedBits 24 ((2 : ℝ) ^ 26) (-1) = 0 := by
    simpa [binadePreservedBits_def, binadeExponent_neg] using hub0_neg
  have hrnd1 : rnBinade 24 ((2 : ℝ) ^ 26 + (-1 : ℝ)) = (2 : ℝ) ^ 26 := by
    simpa [add_comm] using hrnd0
  have hx1 : x ⟨1, by omega⟩ = (2 : ℝ) ^ 26 := rfl
  have hx2 : x ⟨2, by omega⟩ = -1 := rfl
  have hs0 : recursiveSumAux (rnBinade 24) x 0 = -1 := by simp [x]
  have hs1 : recursiveSumAux (rnBinade 24) x 1 = (2 : ℝ) ^ 26 := by
    rw [recursiveSumAux_succ, dite_eq_left (by omega : 0 + 1 < 3), hs0, hx1, hrnd0]
  have hstep0 : IsTotalAbsorptionStep (rnBinade 24) (binadePreservedBits 24) x ⟨0, by omega⟩ := by
    rw [isTotalAbsorptionStep_iff, hs0, hx1]; exact ⟨hub0, Or.inr hrnd0⟩
  have hstep1 : IsTotalAbsorptionStep (rnBinade 24) (binadePreservedBits 24) x ⟨1, by omega⟩ := by
    rw [isTotalAbsorptionStep_iff, hs1, hx2]; exact ⟨hub1, Or.inl hrnd1⟩
  have hsign0 :
      sameSignAbsorbSign (rnBinade 24) (binadePreservedBits 24) x ⟨0, by omega⟩ = -1 :=
    sameSignAbsorbSign_eq_neg_one hstep0 (by
      rw [hs0, show x ⟨0 + 1, by omega⟩ = (2 : ℝ) ^ 26 from rfl, hrnd0]; norm_num)
  have hsign1 :
      sameSignAbsorbSign (rnBinade 24) (binadePreservedBits 24) x ⟨1, by omega⟩ = -1 :=
    sameSignAbsorbSign_eq_neg_one hstep1 (by
      rw [hs1, show x ⟨1 + 1, by omega⟩ = -1 from rfl, hrnd1]; norm_num)
  have hlong : longestSameSignStagnation (rnBinade 24) (binadePreservedBits 24) x = 2 := by
    rw [longestSameSignStagnation_fin3, hsign0, hsign1]; norm_num
  exact ⟨totalStagnationCount_fin3_eq_two _ _ x hstep0 hstep1, hlong⟩

end SameSignLongestWitnesses

end Papers.arxiv_2610_10819
