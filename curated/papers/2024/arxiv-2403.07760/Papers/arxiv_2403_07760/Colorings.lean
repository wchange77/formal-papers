module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Kosolobov, "Simplified Tight Bounds
   for Monotone Minimal Perfect Hashing", arXiv:2403.07760, https://arxiv.org/abs/2403.07760.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Papers.arxiv_2403_07760.Defs

import CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb
import CslibFrontier.Foundations.Combinatorics.BinomialTail
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Colorings, Entropy Bounds, and Yao's Principle

This module formalizes Section 3, the uniform-distribution and entropy lower bounds of Sections 2
and 4, and Remark 1 of Dmitry Kosolobov's *Simplified Tight Bounds for
Monotone Minimal Perfect Hashing* (`arXiv:2403.07760`):

* **Probabilistic method for deterministic MMPHFs** (Section 4, `card_ge_of_encoding_prob_le`,
  `deterministic_space_ge_logb_of_encoding_prob_le`).
* **Uniform random sequence lower bound & Stirling/binomial entropy bounds** (Section 2 &
  Section 4, `uniformIncSeq`, `uniform_encoding_prob_le`, `logb_choose_le_entropy`,
  `logb_choose_ge_entropy`, `deterministic_space_lower_bound_entropy`,
  `deterministic_space_lower_bound_linear`, `deterministic_space_lower_bound_near_n`).
* **Deterministic $\log\log u$ lower bound** (`deterministic_space_lower_bound_loglog_u`),
  proving via pigeonhole that deterministic MMPHFs need $S \ge \log_2 \log_2 u - \log_2 \log_2 n$.
* **Yao's principle for randomized MMPHFs** (Remark 1,
  `randomized_space_lower_bound_of_encoding_prob_le`), together with the sharp bitstring-counting
  clarification (`remark1_bitstrings_le_count_counterexample`).
-/

public section

namespace Papers.arxiv_2403_07760

open scoped ENNReal

/-! ### Probabilistic Method for Deterministic MMPHFs (Section 3–4) -/

/-- If a distribution `P` on `IncSeq u n` is encoded by every fixed coloring with probability at
most `1 / C` (for `0 < C`), then every all-encoding family of colorings has size at least `C`
(Section 4, paragraph 1). -/
theorem card_ge_of_encoding_prob_le {u n : ℕ} (P : PMF (IncSeq u n)) {C : ℝ} (hC : 0 < C)
    (hP : ∀ f : Coloring u n, (P.toOuterMeasure {x | Encodes f x}).toReal ≤ 1 / C)
    (F : Finset (Coloring u n)) (hF : IsAllEncoding F) :
    C ≤ (F.card : ℝ) := by
  classical
  have hsum_one : ∑ x : IncSeq u n, (P x).toReal = 1 := by
    have hts := P.tsum_coe
    rw [tsum_fintype] at hts
    have hfin : ∀ x ∈ (Finset.univ : Finset (IncSeq u n)), P x ≠ ⊤ :=
      fun x _ => PMF.apply_ne_top P x
    have htr := congrArg ENNReal.toReal hts
    rw [ENNReal.toReal_sum hfin, ENNReal.toReal_one] at htr
    exact htr
  have hpoint : ∀ x : IncSeq u n,
      (P x).toReal ≤ ∑ f ∈ F, if Encodes f x then (P x).toReal else 0 := by
    intro x
    obtain ⟨f, hfF, hfx⟩ := isAllEncoding_iff.mp hF x
    calc
      (P x).toReal = if Encodes f x then (P x).toReal else 0 := by simp [hfx]
      _ ≤ ∑ g ∈ F, if Encodes g x then (P x).toReal else 0 := by
        refine Finset.single_le_sum (f := fun g => if Encodes g x then (P x).toReal else 0)
          (fun g _ => ?_) hfF
        split_ifs <;> positivity
  have h1 : (1 : ℝ) ≤ (F.card : ℝ) * (1 / C) := by
    calc
      (1 : ℝ) = ∑ x : IncSeq u n, (P x).toReal := hsum_one.symm
      _ ≤ ∑ x : IncSeq u n, ∑ f ∈ F, if Encodes f x then (P x).toReal else 0 :=
        Finset.sum_le_sum fun x _ => hpoint x
      _ = ∑ f ∈ F, ∑ x : IncSeq u n, if Encodes f x then (P x).toReal else 0 :=
        Finset.sum_comm
      _ = ∑ f ∈ F, (P.toOuterMeasure {x | Encodes f x}).toReal := by
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp
      _ ≤ ∑ _f ∈ F, (1 / C) := Finset.sum_le_sum fun f _ => hP f
      _ = (F.card : ℝ) * (1 / C) := by simp
  have hmul := mul_le_mul_of_nonneg_right h1 (le_of_lt hC)
  field_simp [ne_of_gt hC] at hmul
  linarith

/-- Consequently, any deterministic $S$-bit MMPHF satisfies $S \ge \log_2 C$ (Section 3–4). -/
theorem deterministic_space_ge_logb_of_encoding_prob_le {u n S : ℕ} (P : PMF (IncSeq u n))
    {C : ℝ} (hC : 0 < C)
    (hP : ∀ f : Coloring u n, (P.toOuterMeasure {x | Encodes f x}).toReal ≤ 1 / C)
    (M : DeterministicMMPHF u n S) :
    Real.logb 2 C ≤ (S : ℝ) := by
  have hcard : C ≤ (M.toColoringFamily.card : ℝ) :=
    card_ge_of_encoding_prob_le P hC hP M.toColoringFamily M.isAllEncoding_toColoringFamily
  have hle : C ≤ (2 : ℝ) ^ S := by
    calc
      C ≤ (M.toColoringFamily.card : ℝ) := hcard
      _ ≤ ((2 ^ S : ℕ) : ℝ) := Nat.cast_le.mpr M.card_toColoringFamily_le
      _ = (2 : ℝ) ^ S := by push_cast; rfl
  calc
    Real.logb 2 C ≤ Real.logb 2 ((2 : ℝ) ^ S) :=
      Real.logb_le_logb_of_le (by norm_num) hC hle
    _ = (S : ℝ) := Real.logb_two_pow S

/-! ### Uniform Sequence Distribution and Entropy Lower Bound (Section 2 & 4) -/

/-- The uniform distribution on all size-`n` increasing sequences from `[0..u)` when `n ≤ u`. -/
noncomputable def uniformIncSeq {u n : ℕ} (hnu : n ≤ u) : PMF (IncSeq u n) :=
  Cslib.Probability.PMF.uniformOfFinset (Finset.univ : Finset (IncSeq u n))
    (Finset.univ_nonempty_iff.mpr (incSeq_nonempty hnu))

/-- Point mass of `uniformIncSeq hnu` is `(u.choose n)⁻¹`. -/
theorem uniformIncSeq_apply {u n : ℕ} (hnu : n ≤ u) (x : IncSeq u n) :
    uniformIncSeq hnu x = ((u.choose n : ℕ) : ENNReal)⁻¹ := by
  unfold uniformIncSeq
  rw [Cslib.Probability.PMF.uniformOfFinset_apply]
  simp [card_incSeq]

/-- Number of universe elements in `[0..u)` receiving color `i` under coloring `f`. -/
def colorCard {u n : ℕ} (f : Coloring u n) (i : Fin n) : ℕ :=
  (Finset.univ.filter fun x : Fin u => f x = i).card

/-- The color class cardinalities partition the universe `[0..u)`. -/
theorem sum_colorCard {u n : ℕ} (f : Coloring u n) :
    ∑ i : Fin n, colorCard f i = u := by
  have h := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (Fin u))) (t := (Finset.univ : Finset (Fin n))) (f := f)
    (fun _ _ => Finset.mem_univ _)
  simpa [colorCard] using h.symm

/-- A fixed coloring `f` encodes at most $\prod_{i=0}^{n-1} c_i$ increasing sequences of size $n$
(Section 4, paragraph 2). -/
theorem card_encoded_le_prod_colorCard {u n : ℕ} (f : Coloring u n) :
    (Finset.univ.filter fun x : IncSeq u n => Encodes f x).card ≤
      ∏ i : Fin n, colorCard f i := by
  let S := Finset.univ.filter fun x : IncSeq u n => Encodes f x
  let T := Fintype.piFinset fun i : Fin n => Finset.univ.filter fun a : Fin u => f a = i
  have hcardT : T.card = ∏ i : Fin n, colorCard f i :=
    Fintype.card_piFinset fun i : Fin n => Finset.univ.filter fun a : Fin u => f a = i
  rw [← hcardT]
  refine Finset.card_le_card_of_injOn (fun x i => x i) ?_ ?_
  · intro x hx
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp only [Finset.mem_coe, T, Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_univ,
      true_and]
    intro i
    exact encodes_iff.mp hx i
  · intro x _ y _ hxy
    ext i
    exact congrArg Fin.val (congrFun hxy i)

/-- By AM-GM, $\prod_{i=0}^{n-1} c_i \le (u/n)^n$ whenever $\sum c_i = u$ (Section 4,
paragraph 2). -/
theorem prod_colorCard_le {u n : ℕ} (hn : 0 < n) (f : Coloring u n) :
    ∏ i : Fin n, (colorCard f i : ℝ) ≤ ((u : ℝ) / (n : ℝ)) ^ n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsum_w : (0 : ℝ) < ∑ _i : Fin n, (1 : ℝ) := by simp [hn_pos]
  have hamgm := Real.geom_mean_le_arith_mean (Finset.univ : Finset (Fin n))
    (fun _ => (1 : ℝ)) (fun i => (colorCard f i : ℝ))
    (fun _ _ => zero_le_one) hsum_w (fun i _ => Nat.cast_nonneg _)
  simp only [Real.rpow_one, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hamgm
  have hsum : ∑ i : Fin n, (colorCard f i : ℝ) = (u : ℝ) := by
    exact_mod_cast sum_colorCard f
  rw [hsum] at hamgm
  have hprod_nonneg : 0 ≤ ∏ i : Fin n, (colorCard f i : ℝ) :=
    Finset.prod_nonneg fun i _ => Nat.cast_nonneg _
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hprod_nonneg _) hamgm n
  rw [← Real.rpow_natCast, ← Real.rpow_mul hprod_nonneg, inv_mul_cancel₀ (ne_of_gt hn_pos),
    Real.rpow_one] at hpow
  exact hpow

/-- Under the uniform distribution on `IncSeq u n`, any fixed coloring encodes a random sequence
with probability at most $(u/n)^n / \binom{u}{n}$ (Section 4, paragraph 2). -/
theorem uniform_encoding_prob_le {u n : ℕ} (hn : 0 < n) (hnu : n ≤ u) (f : Coloring u n) :
    ((uniformIncSeq hnu).toOuterMeasure {x | Encodes f x}).toReal ≤
      ((u : ℝ) / (n : ℝ)) ^ n / (u.choose n : ℝ) := by
  have hprob :
      ((uniformIncSeq hnu).toOuterMeasure {x | Encodes f x}).toReal =
      ((Finset.univ.filter fun x : IncSeq u n => Encodes f x).card : ℝ) / (u.choose n : ℝ) := by
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    trans (∑ x : IncSeq u n, if Encodes f x then ((u.choose n : ℝ))⁻¹ else 0)
    · refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : Encodes f x
      · have hxm : x ∈ {x | Encodes f x} := hx
        simp [hxm, hx, uniformIncSeq_apply]
      · have hxm : x ∉ {x | Encodes f x} := hx
        simp [hxm, hx]
    · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  rw [hprob]
  have hchoose_pos : (0 : ℝ) < (u.choose n : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hnu)
  refine div_le_div_of_nonneg_right ?_ (le_of_lt hchoose_pos)
  calc
    ((Finset.univ.filter fun x : IncSeq u n => Encodes f x).card : ℝ)
      ≤ ((∏ i : Fin n, colorCard f i : ℕ) : ℝ) :=
        Nat.cast_le.mpr (card_encoded_le_prod_colorCard f)
    _ = ∏ i : Fin n, (colorCard f i : ℝ) := by push_cast; rfl
    _ ≤ ((u : ℝ) / (n : ℝ)) ^ n := prod_colorCard_le hn f

/-- Binomial entropy upper bound (Cover & Thomas, used in Section 2): for `1 ≤ n < u`,
$\log_2 \binom{u}{n} \le n \log_2 \frac{u}{n} + (u - n) \log_2 \frac{u}{u - n}$. -/
theorem logb_choose_le_entropy {u n : ℕ} (hn : 0 < n) (hnu : n < u) :
    Real.logb 2 (u.choose n : ℝ) ≤
      (n : ℝ) * Real.logb 2 ((u : ℝ) / (n : ℝ)) +
        ((u - n : ℕ) : ℝ) * Real.logb 2 ((u : ℝ) / ((u - n : ℕ) : ℝ)) := by
  have hu_pos : (0 : ℝ) < u := Nat.cast_pos.mpr (lt_trans hn hnu)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hun_pos : (0 : ℝ) < (u - n : ℕ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hnu)
  let p : ℝ := (n : ℝ) / (u : ℝ)
  have hp_pos : 0 < p := div_pos hn_pos hu_pos
  have h1p : 1 - p = ((u - n : ℕ) : ℝ) / (u : ℝ) := by
    simp only [p]
    rw [Nat.cast_sub (le_of_lt hnu)]
    field_simp [ne_of_gt hu_pos]
  have h1p_pos : 0 < 1 - p := by rw [h1p]; exact div_pos hun_pos hu_pos
  have hsum := Cslib.sum_choose_mul_pow_eq_one u p
  have hterm : (u.choose n : ℝ) * p ^ n * (1 - p) ^ (u - n) ≤ 1 := by
    calc
      (u.choose n : ℝ) * p ^ n * (1 - p) ^ (u - n)
        ≤ ∑ k ∈ Finset.range (u + 1), (u.choose k : ℝ) * p ^ k * (1 - p) ^ (u - k) :=
          Finset.single_le_sum
            (f := fun k => (u.choose k : ℝ) * p ^ k * (1 - p) ^ (u - k))
            (fun k _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_lt hnu))
      _ = 1 := hsum
  have hchoose_pos : (0 : ℝ) < (u.choose n : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (le_of_lt hnu))
  have hbound : (u.choose n : ℝ) ≤
      ((u : ℝ) / (n : ℝ)) ^ n * ((u : ℝ) / ((u - n : ℕ) : ℝ)) ^ (u - n) := by
    have hmul : (u.choose n : ℝ) ≤ (p ^ n * (1 - p) ^ (u - n))⁻¹ := by
      have hpos : 0 < p ^ n * (1 - p) ^ (u - n) := by positivity
      rw [inv_eq_one_div, le_div_iff₀ hpos]
      linarith
    refine le_trans hmul ?_
    rw [mul_inv, ← inv_pow, ← inv_pow, h1p, inv_div, inv_div]
  calc
    Real.logb 2 (u.choose n : ℝ)
      ≤ Real.logb 2 (((u : ℝ) / (n : ℝ)) ^ n * ((u : ℝ) / ((u - n : ℕ) : ℝ)) ^ (u - n)) :=
        Real.logb_le_logb_of_le (by norm_num) hchoose_pos hbound
    _ = (n : ℝ) * Real.logb 2 ((u : ℝ) / (n : ℝ)) +
          ((u - n : ℕ) : ℝ) * Real.logb 2 ((u : ℝ) / ((u - n : ℕ) : ℝ)) := by
        rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow]

/-- Stirling upper bound on `log (stirlingSeq m)` for `m ≥ 1`. -/
private lemma log_stirlingSeq_le {m : ℕ} (hm : 0 < m) :
    Real.log (Stirling.stirlingSeq m) ≤ 1 - Real.log 2 / 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hm)
  have hanti : Stirling.stirlingSeq (k + 1) ≤ Stirling.stirlingSeq 1 :=
    Stirling.stirlingSeq'_antitone (Nat.zero_le k)
  have hpos : 0 < Stirling.stirlingSeq (k + 1) := Stirling.stirlingSeq'_pos k
  calc
    Real.log (Stirling.stirlingSeq (k + 1))
      ≤ Real.log (Stirling.stirlingSeq 1) := Real.log_le_log hpos hanti
    _ = Real.log (Real.exp 1 / √2) := by rw [Stirling.stirlingSeq_one]
    _ = 1 - Real.log 2 / 2 := by
        rw [Real.log_div (by positivity) (by positivity), Real.log_exp, Real.log_sqrt (by norm_num)]

/-- Stirling-based binomial entropy lower bound (Cover & Thomas, used in Section 2 & 4):
for `1 ≤ n < u`,
`n * log₂(u/n) + (u - n) * log₂(u/(u - n)) - (1/2) * log₂ n - 2 ≤ log₂ (u.choose n)`. -/
theorem logb_choose_ge_entropy {u n : ℕ} (hn : 0 < n) (hnu : n < u) :
    (n : ℝ) * Real.logb 2 ((u : ℝ) / (n : ℝ)) +
      ((u - n : ℕ) : ℝ) * Real.logb 2 ((u : ℝ) / ((u - n : ℕ) : ℝ)) -
      Real.logb 2 (n : ℝ) / 2 - 2 ≤
      Real.logb 2 (u.choose n : ℝ) := by
  have hu : 0 < u := lt_trans hn hnu
  have hun : 0 < u - n := Nat.sub_pos_of_lt hnu
  have hu_pos : (0 : ℝ) < u := Nat.cast_pos.mpr hu
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hun_pos : (0 : ℝ) < (u - n : ℕ) := Nat.cast_pos.mpr hun
  have hchoose_eq :
      (u.choose n : ℝ) * (Nat.factorial n : ℝ) * (Nat.factorial (u - n) : ℝ) =
        (Nat.factorial u : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (le_of_lt hnu)
  have hchoose_pos : (0 : ℝ) < (u.choose n : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (le_of_lt hnu))
  have hlog_choose :
      Real.log (u.choose n : ℝ) =
        Real.log (Nat.factorial u : ℝ) - Real.log (Nat.factorial n : ℝ) -
          Real.log (Nat.factorial (u - n) : ℝ) := by
    have h := congrArg Real.log hchoose_eq
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)] at h
    linarith
  have hfu := Stirling.log_stirlingSeq_formula u
  have hfn := Stirling.log_stirlingSeq_formula n
  have hfun := Stirling.log_stirlingSeq_formula (u - n)
  have hsu : Real.log (√Real.pi) ≤ Real.log (Stirling.stirlingSeq u) :=
    Real.log_le_log (by positivity) (Stirling.sqrt_pi_le_stirlingSeq (ne_of_gt hu))
  have hsn : Real.log (Stirling.stirlingSeq n) ≤ 1 - Real.log 2 / 2 := log_stirlingSeq_le hn
  have hsun : Real.log (Stirling.stirlingSeq (u - n)) ≤ 1 - Real.log 2 / 2 :=
    log_stirlingSeq_le hun
  have hlog_ratio_main :
      (u : ℝ) * Real.log ((u : ℝ) / Real.exp 1) -
      (n : ℝ) * Real.log ((n : ℝ) / Real.exp 1) -
      ((u - n : ℕ) : ℝ) * Real.log (((u - n : ℕ) : ℝ) / Real.exp 1) =
      (n : ℝ) * Real.log ((u : ℝ) / (n : ℝ)) +
      ((u - n : ℕ) : ℝ) * Real.log ((u : ℝ) / ((u - n : ℕ) : ℝ)) := by
    have hu_split : (u : ℝ) = (n : ℝ) + ((u - n : ℕ) : ℝ) := by
      rw [Nat.cast_sub (le_of_lt hnu)]
      ring
    rw [Real.log_div (ne_of_gt hu_pos) (by positivity),
      Real.log_div (ne_of_gt hn_pos) (by positivity),
      Real.log_div (ne_of_gt hun_pos) (by positivity),
      Real.log_div (ne_of_gt hu_pos) (ne_of_gt hn_pos),
      Real.log_div (ne_of_gt hu_pos) (ne_of_gt hun_pos),
      Real.log_exp]
    have hm : (u : ℝ) * (Real.log (u : ℝ) - 1) =
        ((n : ℝ) + ((u - n : ℕ) : ℝ)) * (Real.log (u : ℝ) - 1) := by
      rw [hu_split]
    linarith
  have hlog_sqrt_term :
      -(1 / 2 : ℝ) * Real.log (n : ℝ) - (1 / 2 : ℝ) * Real.log 2 ≤
      (1 / 2 : ℝ) * Real.log (2 * (u : ℝ)) -
      (1 / 2 : ℝ) * Real.log (2 * (n : ℝ)) -
      (1 / 2 : ℝ) * Real.log (2 * ((u - n : ℕ) : ℝ)) := by
    have hle : ((u - n : ℕ) : ℝ) ≤ (u : ℝ) := by exact_mod_cast Nat.sub_le u n
    have hlog_le : Real.log ((u - n : ℕ) : ℝ) ≤ Real.log (u : ℝ) :=
      Real.log_le_log hun_pos hle
    rw [Real.log_mul (by norm_num) (ne_of_gt hu_pos),
      Real.log_mul (by norm_num) (ne_of_gt hn_pos),
      Real.log_mul (by norm_num) (ne_of_gt hun_pos)]
    linarith
  have hconst : -2 * Real.log 2 ≤ Real.log (√Real.pi) - 2 + (1 / 2 : ℝ) * Real.log 2 := by
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h1 : Real.exp 4 < 32 * Real.pi := by
      have he4 : Real.exp 4 = (Real.exp 1) ^ 4 := by
        rw [← Real.exp_nat_mul]
        norm_num
      rw [he4]
      have hpow : (Real.exp 1) ^ 4 < (3 : ℝ) ^ 4 := by gcongr
      nlinarith
    have hlog_ineq : (4 : ℝ) < Real.log (32 * Real.pi) := by
      rw [← Real.log_exp 4]
      exact Real.log_lt_log (by positivity) h1
    have hlog32 : Real.log (32 * Real.pi) = 5 * Real.log 2 + Real.log Real.pi := by
      rw [Real.log_mul (by norm_num) (by positivity)]
      have h32 : (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) := by norm_num
      rw [h32, Real.log_pow]
      ring
    rw [Real.log_sqrt (by positivity)]
    linarith
  have hlog_nat :
      (n : ℝ) * Real.log ((u : ℝ) / (n : ℝ)) +
      ((u - n : ℕ) : ℝ) * Real.log ((u : ℝ) / ((u - n : ℕ) : ℝ)) -
      Real.log (n : ℝ) / 2 - 2 * Real.log 2 ≤
      Real.log (u.choose n : ℝ) := by
    linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  simp only [Real.logb]
  have hdiv := div_le_div_of_nonneg_right hlog_nat (le_of_lt hlog2_pos)
  field_simp [ne_of_gt hlog2_pos] at hdiv ⊢
  linarith

/-- Entropy space lower bound for deterministic MMPHFs for arbitrary `1 ≤ n < u`
(Section 2 & Section 4, lines 110 and 146):
$(u - n) \log_2 \frac{u}{u - n} - \frac{1}{2} \log_2 n - 2 \le S$. -/
theorem deterministic_space_lower_bound_entropy {u n S : ℕ} (hn : 0 < n) (hnu : n < u)
    (M : DeterministicMMPHF u n S) :
    ((u - n : ℕ) : ℝ) * Real.logb 2 ((u : ℝ) / ((u - n : ℕ) : ℝ)) -
      Real.logb 2 (n : ℝ) / 2 - 2 ≤ (S : ℝ) := by
  have hu_pos : (0 : ℝ) < u := Nat.cast_pos.mpr (lt_trans hn hnu)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hchoose_pos : (0 : ℝ) < (u.choose n : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (le_of_lt hnu))
  let C : ℝ := (u.choose n : ℝ) / ((u : ℝ) / (n : ℝ)) ^ n
  have hC_pos : 0 < C := by positivity
  have hP : ∀ f : Coloring u n,
      ((uniformIncSeq (le_of_lt hnu)).toOuterMeasure {x | Encodes f x}).toReal ≤ 1 / C := by
    intro f
    have h := uniform_encoding_prob_le hn (le_of_lt hnu) f
    simpa [C, one_div, inv_div] using h
  have hS := deterministic_space_ge_logb_of_encoding_prob_le
    (uniformIncSeq (le_of_lt hnu)) hC_pos hP M
  have hlogC : Real.logb 2 C =
      Real.logb 2 (u.choose n : ℝ) - (n : ℝ) * Real.logb 2 ((u : ℝ) / (n : ℝ)) := by
    rw [Real.logb_div (ne_of_gt hchoose_pos) (by positivity), Real.logb_pow]
  have hent := logb_choose_ge_entropy hn hnu
  linarith

/-- Helper derivative for `t ↦ t * log ((1 + t) / t)` on `(0, ∞)`. -/
private lemma hasDerivAt_mul_log_one_add_div {t : ℝ} (ht0 : 0 < t) :
    HasDerivAt (fun x : ℝ => x * Real.log ((1 + x) / x))
      (Real.log ((1 + t) / t) - 1 / (1 + t)) t := by
  have hd1 : HasDerivAt (fun x : ℝ => (1 + x) / x) (-1 / t ^ 2) t := by
    have h := ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).div
      (hasDerivAt_id t) (ne_of_gt ht0)
    have hfun : ((fun _ : ℝ => (1 : ℝ)) + id) / id = fun x : ℝ => (1 + x) / x := by
      ext x; rfl
    rw [hfun] at h
    convert h using 1
    simp only [Pi.add_apply, id_eq]
    ring
  have hd2 : HasDerivAt (fun x : ℝ => Real.log ((1 + x) / x))
      ((-1 / t ^ 2) / ((1 + t) / t)) t :=
    hd1.log (ne_of_gt (div_pos (by linarith) ht0))
  have hmul := (hasDerivAt_id t).mul hd2
  have hfun2 : (id * fun x : ℝ => Real.log ((1 + x) / x)) =
      fun x : ℝ => x * Real.log ((1 + x) / x) := by
    ext x; rfl
  rw [hfun2] at hmul
  convert hmul using 1
  simp only [id_eq]
  field_simp [ne_of_gt ht0, show 1 + t ≠ 0 by linarith]
  ring

/-- Monotonicity of $t \mapsto t \log_2 \frac{1 + t}{t}$ on $(0, \infty)$. -/
theorem mul_logb_one_add_div_mono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    a * Real.logb 2 ((1 + a) / a) ≤ b * Real.logb 2 ((1 + b) / b) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Real.logb, Real.logb, ← mul_div_assoc, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (le_of_lt hlog2_pos)
  let g : ℝ → ℝ := fun t => t * Real.log ((1 + t) / t)
  have hmono : MonotoneOn g (Set.Ioi 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) ?_ ?_ ?_
    · refine ContinuousOn.mul continuousOn_id ?_
      refine ContinuousOn.log ?_ (fun t ht => ne_of_gt (div_pos (by linarith [Set.mem_Ioi.mp ht])
        (Set.mem_Ioi.mp ht)))
      exact ContinuousOn.div (continuousOn_const.add continuousOn_id) continuousOn_id
        (fun t ht => ne_of_gt (Set.mem_Ioi.mp ht))
    · intro t ht
      rw [interior_Ioi] at ht
      exact (hasDerivAt_mul_log_one_add_div ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ioi] at ht
      have ht0 : 0 < t := ht
      have hd := hasDerivAt_mul_log_one_add_div ht0
      change 0 ≤ deriv (fun x : ℝ => x * Real.log ((1 + x) / x)) t
      rw [hd.deriv]
      have h3 : Real.exp (1 / (1 + t)) ≤ (1 + t) / t := by
        have hx := Real.add_one_le_exp (-1 / (1 + t))
        have hneg : -1 / (1 + t) + 1 = t / (1 + t) := by
          field_simp [show 1 + t ≠ 0 by linarith]
          ring
        rw [hneg] at hx
        have hinv := inv_anti₀ (div_pos ht0 (by linarith)) hx
        rw [inv_div, ← Real.exp_neg] at hinv
        simpa [neg_div] using hinv
      have h4 := Real.log_le_log (by positivity) h3
      rw [Real.log_exp] at h4
      linarith
  exact hmono ha (lt_of_lt_of_le ha hab) hab

/-- Linear lower bound for $(1 + \epsilon) n \le u$ (Section 4, paragraph 2):
$n \cdot \epsilon \log_2 \frac{1 + \epsilon}{\epsilon} - \frac{1}{2} \log_2 n - 2 \le S$. -/
theorem deterministic_space_lower_bound_linear {u n S : ℕ} {ε : ℝ} (hε : 0 < ε) (hn : 0 < n)
    (hu : (1 + ε) * (n : ℝ) ≤ (u : ℝ)) (M : DeterministicMMPHF u n S) :
    (n : ℝ) * (ε * Real.logb 2 ((1 + ε) / ε)) - Real.logb 2 (n : ℝ) / 2 - 2 ≤ (S : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnu : n < u := by
    have : (n : ℝ) < (u : ℝ) := by nlinarith
    exact_mod_cast this
  have hbase := deterministic_space_lower_bound_entropy hn hnu M
  set t : ℝ := ((u - n : ℕ) : ℝ) / (n : ℝ)
  have ht_ge : ε ≤ t := by
    rw [le_div_iff₀ hn_pos, Nat.cast_sub (le_of_lt hnu)]
    linarith
  have ht_eq :
      ((u - n : ℕ) : ℝ) * Real.logb 2 ((u : ℝ) / ((u - n : ℕ) : ℝ)) =
      (n : ℝ) * (t * Real.logb 2 ((1 + t) / t)) := by
    have hun_pos : (0 : ℝ) < (u - n : ℕ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hnu)
    have h1 : (1 + t) / t = (u : ℝ) / ((u - n : ℕ) : ℝ) := by
      simp only [t]
      field_simp [ne_of_gt hn_pos, ne_of_gt hun_pos]
      rw [Nat.cast_sub (le_of_lt hnu)]
      ring
    rw [h1]
    simp only [t]
    field_simp [ne_of_gt hn_pos]
  have hmono := mul_logb_one_add_div_mono hε ht_ge
  have hmul : (n : ℝ) * (ε * Real.logb 2 ((1 + ε) / ε)) ≤
      (n : ℝ) * (t * Real.logb 2 ((1 + t) / t)) :=
    mul_le_mul_of_nonneg_left hmono (le_of_lt hn_pos)
  linarith

/-- Near-$n$ tight lower bound (Section 2, line 112): when $u = (1 + \alpha) n$ with
$0 < \alpha$ and $(u - n) \log_2 \frac{u}{u - n} \ge \log_2 n + 4$, any deterministic
$S$-bit MMPHF satisfies $S \ge \frac{1}{2} n \alpha \log_2 \frac{1}{\alpha}$. -/
theorem deterministic_space_lower_bound_near_n {u n S : ℕ} {α : ℝ} (hα0 : 0 < α)
    (hn : 0 < n) (hu : (u : ℝ) = (1 + α) * (n : ℝ))
    (hdom : Real.logb 2 (n : ℝ) + 4 ≤
      ((u - n : ℕ) : ℝ) * Real.logb 2 ((u : ℝ) / ((u - n : ℕ) : ℝ)))
    (M : DeterministicMMPHF u n S) :
    (1 / 2 : ℝ) * (n : ℝ) * α * Real.logb 2 (1 / α) ≤ (S : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnu : n < u := by
    have : (n : ℝ) < (u : ℝ) := by nlinarith
    exact_mod_cast this
  have hbase := deterministic_space_lower_bound_entropy hn hnu M
  have hun : ((u - n : ℕ) : ℝ) = α * (n : ℝ) := by
    rw [Nat.cast_sub (le_of_lt hnu), hu]
    ring
  have hratio : (u : ℝ) / ((u - n : ℕ) : ℝ) = (1 + α) / α := by
    rw [hu, hun]
    field_simp [ne_of_gt hn_pos, ne_of_gt hα0]
  have hlog : Real.logb 2 (1 / α) ≤ Real.logb 2 ((1 + α) / α) := by
    refine Real.logb_le_logb_of_le (by norm_num) (by positivity) ?_
    exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hα0)
  have hterm : (n : ℝ) * α * Real.logb 2 (1 / α) ≤
      ((u - n : ℕ) : ℝ) * Real.logb 2 ((u : ℝ) / ((u - n : ℕ) : ℝ)) := by
    rw [hratio, hun]
    have hmul := mul_le_mul_of_nonneg_left hlog (show 0 ≤ α * (n : ℝ) by positivity)
    linarith
  linarith

/-! ### Deterministic Pigeonhole $\log\log u$ Lower Bound -/

/-- Pigeonhole lower bound for deterministic MMPHFs: if `2 ≤ n ≤ u`, every deterministic
$S$-bit MMPHF satisfies $u \le n^{2^S}$. -/
theorem deterministic_card_le_pow_two_pow {u n S : ℕ} (hn : 2 ≤ n) (hnu : n ≤ u)
    (M : DeterministicMMPHF u n S) :
    u ≤ n ^ (2 ^ S) := by
  have hinj : Function.Injective (fun x : Fin u => fun c : Cslib.BitString S => M.rank x c) := by
    intro x y hxy
    by_contra hne
    have hne' : x ≠ y := hne
    let s0 : Finset (Fin u) := {x, y}
    have hs0_card : s0.card = 2 := Finset.card_pair hne'
    have hcompl_card : (Finset.univ \ s0).card = u - 2 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hs0_card]
    obtain ⟨t, ht_sub, ht_card⟩ :=
      Finset.exists_subset_card_eq (s := Finset.univ \ s0) (n := n - 2) (by omega)
    have hdisj : Disjoint s0 t :=
      Disjoint.mono_right ht_sub Finset.disjoint_sdiff
    let s : Finset (Fin u) := s0 ∪ t
    have hs_card : s.card = n := by
      rw [Finset.card_union_of_disjoint hdisj, hs0_card, ht_card]
      omega
    let seq : IncSeq u n := s.orderEmbOfFin hs_card
    have hrange : Set.range seq = (s : Set (Fin u)) := Finset.range_orderEmbOfFin s hs_card
    have hx_mem : x ∈ Set.range seq := by
      rw [hrange]
      exact Finset.mem_union_left t (Finset.mem_insert_self x {y})
    have hy_mem : y ∈ Set.range seq := by
      rw [hrange]
      exact Finset.mem_union_left t (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
    obtain ⟨ix, hix⟩ := hx_mem
    obtain ⟨iy, hiy⟩ := hy_mem
    have hixy : ix ≠ iy := by
      intro heq
      apply hne'
      rw [← hix, ← hiy, heq]
    obtain ⟨c, hc⟩ := M.correct seq
    have h1 : M.rank x c = ix := by rw [← hix]; exact hc ix
    have h2 : M.rank y c = iy := by rw [← hiy]; exact hc iy
    have h3 : M.rank x c = M.rank y c := congrFun hxy c
    exact hixy (h1.symm.trans (h3.trans h2))
  have hle := Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_fin, Fintype.card_fun, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin] at hle
  exact hle

/-- Logarithmic form of the deterministic pigeonhole lower bound: for `2 ≤ n ≤ u`,
any deterministic $S$-bit MMPHF satisfies $\log_2 \log_2 u - \log_2 \log_2 n \le S$. -/
theorem deterministic_space_lower_bound_loglog_u {u n S : ℕ} (hn : 2 ≤ n) (hnu : n ≤ u)
    (M : DeterministicMMPHF u n S) :
    Real.logb 2 (Real.logb 2 (u : ℝ)) - Real.logb 2 (Real.logb 2 (n : ℝ)) ≤ (S : ℝ) := by
  have hu2 : (2 : ℝ) ≤ (u : ℝ) := by exact_mod_cast le_trans hn hnu
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlogn_pos : 0 < Real.logb 2 (n : ℝ) := by
    have h1 : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
      rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hn2
    linarith
  have hlogu_pos : 0 < Real.logb 2 (u : ℝ) := by
    have h1 : (1 : ℝ) ≤ Real.logb 2 (u : ℝ) := by
      rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hu2
    linarith
  have hcard : (u : ℝ) ≤ (n : ℝ) ^ (2 ^ S) := by
    exact_mod_cast deterministic_card_le_pow_two_pow hn hnu M
  have hlog1 : Real.logb 2 (u : ℝ) ≤ ((2 : ℝ) ^ S) * Real.logb 2 (n : ℝ) := by
    calc
      Real.logb 2 (u : ℝ) ≤ Real.logb 2 ((n : ℝ) ^ (2 ^ S)) :=
        Real.logb_le_logb_of_le (by norm_num) (by linarith) hcard
      _ = ((2 ^ S : ℕ) : ℝ) * Real.logb 2 (n : ℝ) := Real.logb_pow 2 (n : ℝ) (2 ^ S)
      _ = ((2 : ℝ) ^ S) * Real.logb 2 (n : ℝ) := by push_cast; rfl
  have hlog2 :
      Real.logb 2 (Real.logb 2 (u : ℝ)) ≤
        (S : ℝ) + Real.logb 2 (Real.logb 2 (n : ℝ)) := by
    calc
      Real.logb 2 (Real.logb 2 (u : ℝ))
        ≤ Real.logb 2 (((2 : ℝ) ^ S) * Real.logb 2 (n : ℝ)) :=
          Real.logb_le_logb_of_le (by norm_num) hlogu_pos hlog1
      _ = Real.logb 2 ((2 : ℝ) ^ S) + Real.logb 2 (Real.logb 2 (n : ℝ)) :=
          Real.logb_mul (by positivity) (ne_of_gt hlogn_pos)
      _ = (S : ℝ) + Real.logb 2 (Real.logb 2 (n : ℝ)) := by rw [Real.logb_two_pow]
  linarith

/-! ### Remark 1: Yao's Principle for Randomized MMPHFs -/

/-- The finite set of all binary strings of length at most `L`. -/
def bitStringsLE (L : ℕ) : Finset (List Bool) :=
  (Finset.range (L + 1)).biUnion fun k =>
    (Finset.univ : Finset (Cslib.BitString k)).image List.ofFn

/-- Every binary string of length at most `L` belongs to `bitStringsLE L`. -/
theorem mem_bitStringsLE {L : ℕ} {s : List Bool} :
    s ∈ bitStringsLE L ↔ s.length ≤ L := by
  simp only [bitStringsLE, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k, hk, f, rfl⟩
    simp only [List.length_ofFn]
    omega
  · intro hs
    refine ⟨s.length, Nat.lt_succ_of_le hs, fun i => s[i.val], ?_⟩
    exact List.ofFn_getElem

/-- The cardinality of `bitStringsLE L` equals $2^{L + 1} - 1$. -/
theorem card_bitStringsLE (L : ℕ) : (bitStringsLE L).card = 2 ^ (L + 1) - 1 := by
  have hdisj : Set.PairwiseDisjoint (Finset.range (L + 1) : Set ℕ)
      (fun k => (Finset.univ : Finset (Cslib.BitString k)).image List.ofFn) := by
    intro a _ b _ hab
    change Disjoint ((Finset.univ : Finset (Cslib.BitString a)).image List.ofFn)
      ((Finset.univ : Finset (Cslib.BitString b)).image List.ofFn)
    rw [Finset.disjoint_left]
    intro s hsa hsb
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hsa hsb
    rcases hsa with ⟨fa, rfl⟩
    rcases hsb with ⟨fb, hfb⟩
    have hlen := congrArg List.length hfb
    simp only [List.length_ofFn] at hlen
    exact hab hlen.symm
  rw [bitStringsLE, Finset.card_biUnion hdisj]
  have hterm : ∀ k : ℕ,
      ((Finset.univ : Finset (Cslib.BitString k)).image List.ofFn).card = 2 ^ k := by
    intro k
    rw [Finset.card_image_of_injective _ List.ofFn_injective, Finset.card_univ]
    simp
  simp only [hterm]
  clear hdisj
  induction L with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow _ _ (by norm_num)
    omega

/-- Clarification witness for Remark 1 (line 167): the set $M = \{0,1\}^{\le 2d}$ of all
bitstrings of length at most $2d$ has $|M| = 2^{\lfloor 2d \rfloor + 1} - 1$, which for $d = 1$
satisfies $|M| = 7$ and $\frac{1}{2} \log_2 |M| > 1 = d$, whereas the sharp bound
$\frac{1}{2}(\log_2 |M| - 1) \le d$ always holds. -/
theorem remark1_bitstrings_le_count_counterexample :
    (bitStringsLE 2).card = 7 ∧
      (1 : ℝ) < (1 / 2 : ℝ) * Real.logb 2 ((bitStringsLE 2).card : ℝ) := by
  have hc : (bitStringsLE 2).card = 7 := by
    rw [card_bitStringsLE]
    norm_num
  refine ⟨hc, ?_⟩
  rw [hc]
  have hlog : (2 : ℝ) < Real.logb 2 (7 : ℝ) := by
    calc
      (2 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (2 : ℕ)) := by simpa using (Real.logb_two_pow 2).symm
      _ < Real.logb 2 (7 : ℝ) := Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
  linarith

/-- Averaging principle for `PMF` over an arbitrary (possibly infinite) type `R`: if
$\sum_r \mu(r) f(r) \le B$, then there exists `r : R` with $f(r) \le B$. -/
private lemma exists_le_of_tsum_mul_le {R : Type*} (μ : PMF R) (f : R → ENNReal) (B : ENNReal)
    (hB : B ≠ ⊤) (hsum : ∑' r : R, μ r * f r ≤ B) :
    ∃ r : R, f r ≤ B := by
  classical
  by_contra hall
  push Not at hall
  obtain ⟨r₀, hr₀⟩ := μ.support_nonempty
  have hr₀_ne : μ r₀ ≠ 0 := by
    simpa [PMF.support] using hr₀
  have hterm_lt : μ r₀ * B < μ r₀ * f r₀ :=
    ENNReal.mul_lt_mul_right hr₀_ne (PMF.apply_ne_top μ r₀) (hall r₀)
  have hsplit1 : B = μ r₀ * B + ∑' x : R, if x = r₀ then 0 else μ x * B := by
    calc
      B = (∑' r : R, μ r) * B := by rw [μ.tsum_coe, one_mul]
      _ = ∑' r : R, μ r * B := ENNReal.tsum_mul_right.symm
      _ = μ r₀ * B + ∑' x : R, if x = r₀ then 0 else μ x * B :=
        tsum_eq_add_tsum_ite (f := fun x => μ x * B) r₀
  have hsplit2 : ∑' r : R, μ r * f r =
      μ r₀ * f r₀ + ∑' x : R, if x = r₀ then 0 else μ x * f x :=
    tsum_eq_add_tsum_ite (f := fun x => μ x * f x) r₀
  have htail_le :
      (∑' x : R, if x = r₀ then 0 else μ x * B) ≤
        ∑' x : R, if x = r₀ then 0 else μ x * f x := by
    refine tsum_le_tsum fun x => ?_
    split_ifs
    · exact le_rfl
    · exact mul_le_mul_of_nonneg_left (le_of_lt (hall x)) zero_le
  have htail_ne_top : (∑' x : R, if x = r₀ then 0 else μ x * B) ≠ ⊤ := by
    have hle : (∑' x : R, if x = r₀ then 0 else μ x * B) ≤ B := by
      calc
        (∑' x : R, if x = r₀ then 0 else μ x * B)
          ≤ ∑' x : R, μ x * B := by
            refine tsum_le_tsum fun x => ?_
            split_ifs
            · exact zero_le
            · exact le_rfl
        _ = (∑' x : R, μ x) * B := ENNReal.tsum_mul_right
        _ = B := by rw [μ.tsum_coe, one_mul]
    exact ne_top_of_le_ne_top hB hle
  have hsum_gt : B < ∑' r : R, μ r * f r := by
    rw [hsplit1, hsplit2]
    exact ENNReal.add_lt_add_of_lt_of_le htail_ne_top hterm_lt htail_le
  exact not_lt_of_ge hsum hsum_gt

/-- Remark 1 (`\label{rem:random}`, lines 162–168): Yao's principle for randomized MMPHFs.
If a distribution `P` on `IncSeq u n` is encoded by every fixed coloring with probability at most
`1 / C` (with `0 < C`), then any randomized MMPHF `M` with tape distribution `μ` and worst-case
expected space at most `d ≥ 0` satisfies `(1 / 2) * log₂ C - 1 ≤ d`. -/
theorem randomized_space_lower_bound_of_encoding_prob_le {u n : ℕ} {R : Type*}
    (P : PMF (IncSeq u n)) {C : ℝ} (hC : 0 < C)
    (hP : ∀ f : Coloring u n, (P.toOuterMeasure {x | Encodes f x}).toReal ≤ 1 / C)
    (μ : PMF R) (M : RandomizedMMPHF u n R) {d : ℝ} (hd : 0 ≤ d)
    (hSpace : maxExpectedSpace M μ ≤ ENNReal.ofReal d) :
    (1 / 2 : ℝ) * Real.logb 2 C - 1 ≤ d := by
  classical
  have hSpace' := maxExpectedSpace_le_iff.mp hSpace
  have hdouble :
      ∑' r : R, μ r * (∑ x : IncSeq u n, P x * ((M.encode r x).length : ENNReal)) ≤
        ENNReal.ofReal d := by
    calc
      ∑' r : R, μ r * (∑ x : IncSeq u n, P x * ((M.encode r x).length : ENNReal))
        = ∑' r : R, ∑ x : IncSeq u n, P x * (μ r * ((M.encode r x).length : ENNReal)) := by
          refine tsum_congr fun r => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => by ring
      _ = ∑ x : IncSeq u n, ∑' r : R, P x * (μ r * ((M.encode r x).length : ENNReal)) :=
          Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable
      _ = ∑ x : IncSeq u n, P x * (∑' r : R, μ r * ((M.encode r x).length : ENNReal)) := by
          refine Finset.sum_congr rfl fun x _ => ENNReal.tsum_mul_left
      _ ≤ ∑ x : IncSeq u n, P x * ENNReal.ofReal d := by
          refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hSpace' x) zero_le
      _ = (∑ x : IncSeq u n, P x) * ENNReal.ofReal d := (Finset.sum_mul _ _ _).symm
      _ = ENNReal.ofReal d := by
          have h1 : ∑ x : IncSeq u n, P x = 1 := by simpa only [tsum_fintype] using P.tsum_coe
          rw [h1, one_mul]
  obtain ⟨rStar, hrStar⟩ :=
    exists_le_of_tsum_mul_le μ
      (fun r => ∑ x : IncSeq u n, P x * ((M.encode r x).length : ENNReal))
      (ENNReal.ofReal d) ENNReal.ofReal_ne_top hdouble
  have hExpReal :
      ∑ x : IncSeq u n, (P x).toReal * ((M.encode rStar x).length : ℝ) ≤ d := by
    have hfin : ∀ x ∈ (Finset.univ : Finset (IncSeq u n)),
        P x * ((M.encode rStar x).length : ENNReal) ≠ ⊤ :=
      fun x _ => ENNReal.mul_ne_top (PMF.apply_ne_top P x) (ENNReal.natCast_ne_top _)
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hrStar
    rw [ENNReal.toReal_sum hfin, ENNReal.toReal_ofReal hd] at htr
    simpa [ENNReal.toReal_mul] using htr
  let L : ℕ := Nat.floor (2 * d)
  let A : Set (IncSeq u n) := {x | (M.encode rStar x).length ≤ L}
  have hProbA : (1 / 2 : ℝ) ≤ (P.toOuterMeasure A).toReal := by
    by_cases hd0 : d = 0
    · subst hd0
      have hAc : (P.toOuterMeasure Aᶜ).toReal = 0 := by
        rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
        refine Finset.sum_eq_zero fun x _ => ?_
        split_ifs with hx
        · have hlen_pos : (1 : ℝ) ≤ ((M.encode rStar x).length : ℝ) := by
            have : 0 < (M.encode rStar x).length := by
              simp only [A, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, L] at hx
              omega
            exact_mod_cast this
          have hterm_le : (P x).toReal * ((M.encode rStar x).length : ℝ) ≤ 0 := by
            have h0 : (P x).toReal * ((M.encode rStar x).length : ℝ) ≤
                ∑ y : IncSeq u n, (P y).toReal * ((M.encode rStar y).length : ℝ) :=
              Finset.single_le_sum
                (f := fun y => (P y).toReal * ((M.encode rStar y).length : ℝ))
                (fun y _ => by positivity) (Finset.mem_univ x)
            linarith
          have hpx0 : (P x).toReal = 0 := by nlinarith [ENNReal.toReal_nonneg (a := P x)]
          exact hpx0
        · rfl
      have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl P A
      linarith
    · have hd_pos : 0 < d := lt_of_le_of_ne hd (Ne.symm hd0)
      have hmarkov : (2 * d) * (P.toOuterMeasure Aᶜ).toReal ≤ d := by
        rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Finset.mul_sum]
        refine le_trans (Finset.sum_le_sum fun x _ => ?_) hExpReal
        split_ifs with hx
        · have hgt : 2 * d < ((M.encode rStar x).length : ℝ) := by
            have hnat : L < (M.encode rStar x).length := by
              simpa [A, L] using hx
            have hlt : 2 * d < (L : ℝ) + 1 := Nat.lt_floor_add_one (2 * d)
            have hle : (L : ℝ) + 1 ≤ ((M.encode rStar x).length : ℝ) := by exact_mod_cast hnat
            linarith
          nlinarith [ENNReal.toReal_nonneg (a := P x)]
        · rw [mul_zero]
          exact mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)
      have hAc : (P.toOuterMeasure Aᶜ).toReal ≤ 1 / 2 := by nlinarith
      have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl P A
      linarith
  let Mset : Finset (List Bool) := bitStringsLE L
  have hUnion : (P.toOuterMeasure A).toReal ≤ (Mset.card : ℝ) * (1 / C) := by
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    refine le_trans (b := ∑ x : IncSeq u n, ∑ s ∈ Mset,
        if Encodes (fun a => M.rank rStar a s) x then (P x).toReal else 0) ?_ ?_
    · refine Finset.sum_le_sum fun x _ => ?_
      split_ifs with hx
      · have hs_mem : M.encode rStar x ∈ Mset := mem_bitStringsLE.mpr hx
        have henc : Encodes (fun a => M.rank rStar a (M.encode rStar x)) x :=
          encodes_iff.mpr fun i => M.correct rStar x i
        calc
          (P x).toReal =
              if Encodes (fun a => M.rank rStar a (M.encode rStar x)) x
              then (P x).toReal else 0 := by simp [henc]
          _ ≤ ∑ s ∈ Mset, if Encodes (fun a => M.rank rStar a s) x then (P x).toReal else 0 := by
            refine Finset.single_le_sum
              (f := fun s => if Encodes (fun a => M.rank rStar a s) x then (P x).toReal else 0)
              (fun s _ => ?_) hs_mem
            split_ifs <;> positivity
      · refine Finset.sum_nonneg fun s _ => ?_
        split_ifs <;> positivity
    · calc
        (∑ x : IncSeq u n, ∑ s ∈ Mset,
            if Encodes (fun a => M.rank rStar a s) x then (P x).toReal else 0)
          = ∑ s ∈ Mset, ∑ x : IncSeq u n,
              if Encodes (fun a => M.rank rStar a s) x then (P x).toReal else 0 :=
            Finset.sum_comm
        _ = ∑ s ∈ Mset, (P.toOuterMeasure {x | Encodes (fun a => M.rank rStar a s) x}).toReal := by
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
            refine Finset.sum_congr rfl fun x _ => ?_
            simp
        _ ≤ ∑ _s ∈ Mset, (1 / C) := Finset.sum_le_sum fun s _ => hP (fun a => M.rank rStar a s)
        _ = (Mset.card : ℝ) * (1 / C) := by simp
  have hC_le : C ≤ (2 : ℝ) * (Mset.card : ℝ) := by
    have h1 : (1 / 2 : ℝ) ≤ (Mset.card : ℝ) * (1 / C) := le_trans hProbA hUnion
    have hmul := mul_le_mul_of_nonneg_right h1 (le_of_lt hC)
    field_simp [ne_of_gt hC] at hmul
    linarith
  have hMcard_le : (Mset.card : ℝ) ≤ (2 : ℝ) ^ (2 * d + 1) := by
    have hc : Mset.card ≤ 2 ^ (L + 1) := by
      rw [card_bitStringsLE]
      exact Nat.sub_le _ _
    have hL : (L : ℝ) ≤ 2 * d := Nat.floor_le (by linarith)
    calc
      (Mset.card : ℝ) ≤ ((2 ^ (L + 1) : ℕ) : ℝ) := Nat.cast_le.mpr hc
      _ = (2 : ℝ) ^ ((L + 1 : ℕ) : ℝ) := by rw [Real.rpow_natCast]; push_cast; rfl
      _ ≤ (2 : ℝ) ^ (2 * d + 1) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        push_cast
        linarith
  have hC_le_pow : C ≤ (2 : ℝ) ^ (2 * d + 2) := by
    calc
      C ≤ (2 : ℝ) * (Mset.card : ℝ) := hC_le
      _ ≤ (2 : ℝ) * (2 : ℝ) ^ (2 * d + 1) := by linarith
      _ = (2 : ℝ) ^ (2 * d + 1) * (2 : ℝ) := mul_comm _ _
      _ = (2 : ℝ) ^ ((2 * d + 1) + 1) :=
        (Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0) (2 * d + 1)).symm
      _ = (2 : ℝ) ^ (2 * d + 2) := by congr 1; ring
  have hlog : Real.logb 2 C ≤ 2 * d + 2 := by
    calc
      Real.logb 2 C ≤ Real.logb 2 ((2 : ℝ) ^ (2 * d + 2)) :=
        Real.logb_le_logb_of_le (by norm_num) hC hC_le_pow
      _ = 2 * d + 2 := Real.logb_rpow (by norm_num) (by norm_num)
  linarith

end Papers.arxiv_2403_07760
