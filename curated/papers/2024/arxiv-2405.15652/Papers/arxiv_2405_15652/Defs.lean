module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simen Gaure, Stefanos Koffas, Stjepan
   Picek, Sondre Rønjom, "$$\mathbf{L^2\cdot M = C^2}$$ Large Language Models are Covert
   Channels", arXiv:2405.15652, https://arxiv.org/abs/2405.15652. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Probability.Entropy
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.StatisticalDistance
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Finset.Max

/-!
# Preliminaries for LLM Covert Channels (`arXiv:2405.15652`, Sections 2–3.1)

Core mathematical definitions from Simen Gaure, Stefanos Koffas, Stjepan Picek, and Sondre
Rønjom, *$\mathbf{L^2 \cdot M = C^2}$ Large Language Models are Covert Channels*
(`arXiv:2405.15652`, `main.tex`, Sections 2 and 3.1):

- Temperature-scaled softmax token distributions (`softmaxPMF`, `main.tex:87-90`).
- Top-$p$ (nucleus) cutoff truncation and renormalization (`topPCutoff`, `topPPMF`,
  `main.tex:92-100`).
- Token self-information (`tokenSurprisal`) and Shannon entropy (`tokenEntropy`, `main.tex:106`,
  `115`), directly reusing `Cslib.Probability.PMF.surprisal` and `Cslib.Probability.PMF.entropy`.
- Binary entropy in bits (`binaryEntropyBits`), the split-entropy imbalance function
  `splitEntropyDelta` (`h(δ)` in `main.tex:188`), subset probability mass (`subsetMass`), and
  partition split entropy (`splitEntropy`, `main.tex:132, 196`).
-/

public section

open scoped ENNReal NNReal Cslib.Probability.PMF

namespace Papers.arxiv_2405_15652

/-! ### Temperature-Scaled Softmax (`main.tex:87-90`) -/

section Softmax

variable {α : Type*} [Fintype α] [Nonempty α]

/-- Unnormalized temperature-scaled exponential weight `exp (ℓ i / T)` for token `i`
(`main.tex:89`). -/
noncomputable def softmaxWeight (ℓ : α → ℝ) (T : ℝ) (i : α) : ℝ :=
  Real.exp (ℓ i / T)

/-- Total partition function `∑ j, exp (ℓ j / T)` for temperature-scaled logits (`main.tex:89`). -/
noncomputable def softmaxDenom (ℓ : α → ℝ) (T : ℝ) : ℝ :=
  ∑ j : α, softmaxWeight ℓ T j

omit [Fintype α] [Nonempty α] in
/-- Every softmax exponential weight is strictly positive. -/
theorem softmaxWeight_pos (ℓ : α → ℝ) (T : ℝ) (i : α) : 0 < softmaxWeight ℓ T i :=
  Real.exp_pos _

/-- The softmax partition function is strictly positive on any nonempty finite alphabet. -/
theorem softmaxDenom_pos (ℓ : α → ℝ) (T : ℝ) : 0 < softmaxDenom ℓ T :=
  Finset.sum_pos (fun i _ ↦ softmaxWeight_pos ℓ T i) Finset.univ_nonempty

/-- Temperature-scaled softmax probability distribution
`q_i = exp (ℓ_i / T) / ∑_j exp (ℓ_j / T)` over a nonempty finite token alphabet
(`main.tex:87-90`). -/
noncomputable def softmaxPMF (ℓ : α → ℝ) (T : ℝ) : PMF α :=
  PMF.ofFintype
    (fun i ↦ ENNReal.ofReal (softmaxWeight ℓ T i / softmaxDenom ℓ T))
    (by
      have hnonneg : ∀ i : α, 0 ≤ softmaxWeight ℓ T i / softmaxDenom ℓ T := fun i ↦
        div_nonneg (softmaxWeight_pos ℓ T i).le (softmaxDenom_pos ℓ T).le
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hnonneg i), ← Finset.sum_div]
      change ENNReal.ofReal (softmaxDenom ℓ T / softmaxDenom ℓ T) = 1
      rw [div_self (softmaxDenom_pos ℓ T).ne', ENNReal.ofReal_one])

/-- Real-valued probability assigned to token `i` by `softmaxPMF ℓ T` (`main.tex:89`). -/
theorem softmaxPMF_apply_toReal (ℓ : α → ℝ) (T : ℝ) (i : α) :
    (softmaxPMF ℓ T i).toReal =
      Real.exp (ℓ i / T) / ∑ j : α, Real.exp (ℓ j / T) := by
  have hnonneg : 0 ≤ softmaxWeight ℓ T i / softmaxDenom ℓ T :=
    div_nonneg (softmaxWeight_pos ℓ T i).le (softmaxDenom_pos ℓ T).le
  change (ENNReal.ofReal (softmaxWeight ℓ T i / softmaxDenom ℓ T)).toReal = _
  rw [ENNReal.toReal_ofReal hnonneg]
  rfl

/-- Every token has strictly positive probability under `softmaxPMF`. -/
theorem softmaxPMF_apply_pos (ℓ : α → ℝ) (T : ℝ) (i : α) : 0 < (softmaxPMF ℓ T i).toReal := by
  rw [softmaxPMF_apply_toReal]
  exact div_pos (Real.exp_pos _) (softmaxDenom_pos ℓ T)

/-- `softmaxPMF` has full support on the token alphabet. -/
theorem support_softmaxPMF (ℓ : α → ℝ) (T : ℝ) : (softmaxPMF ℓ T).support = Set.univ := by
  ext i
  simp only [PMF.mem_support_iff, Set.mem_univ, iff_true]
  intro hzero
  have hpos := softmaxPMF_apply_pos ℓ T i
  rw [hzero, ENNReal.toReal_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Shifting all logits by a constant leaves `softmaxPMF` invariant. -/
theorem softmaxPMF_add_const (ℓ : α → ℝ) (T c : ℝ) :
    softmaxPMF (fun i ↦ ℓ i + c) T = softmaxPMF ℓ T := by
  ext i
  have hterm : ∀ j : α, Real.exp ((ℓ j + c) / T) = Real.exp (c / T) * Real.exp (ℓ j / T) := by
    intro j
    rw [add_div, Real.exp_add, mul_comm]
  have hval : (softmaxPMF (fun j ↦ ℓ j + c) T i).toReal = (softmaxPMF ℓ T i).toReal := by
    rw [softmaxPMF_apply_toReal, softmaxPMF_apply_toReal]
    simp_rw [hterm, ← Finset.mul_sum]
    exact mul_div_mul_left _ _ (Real.exp_pos (c / T)).ne'
  exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp hval

/-- At positive temperature `0 < T`, softmax preserves logit ordering. -/
theorem softmaxPMF_le_iff_le (ℓ : α → ℝ) {T : ℝ} (hT : 0 < T) (i j : α) :
    (softmaxPMF ℓ T i).toReal ≤ (softmaxPMF ℓ T j).toReal ↔ ℓ i ≤ ℓ j := by
  have hden : 0 < ∑ k : α, Real.exp (ℓ k / T) := softmaxDenom_pos ℓ T
  rw [softmaxPMF_apply_toReal, softmaxPMF_apply_toReal,
    div_le_div_iff_of_pos_right hden, Real.exp_le_exp,
    div_le_div_iff_of_pos_right hT]

end Softmax

/-! ### Top-$p$ (Nucleus) Truncation and Renormalization (`main.tex:92-100`) -/

section TopP

/-- Prefix probability mass `∑_{i < n} q_i` for a distribution `q` on `Fin K` (`main.tex:92`). -/
noncomputable def prefixMass {K : ℕ} (q : PMF (Fin K)) (n : ℕ) : ℝ :=
  ∑ i : Fin K, if i.val < n then (q i).toReal else 0

/-- The empty prefix has probability mass `0`. -/
@[simp] theorem prefixMass_zero {K : ℕ} (q : PMF (Fin K)) : prefixMass q 0 = 0 := by
  simp [prefixMass]

/-- Inductive step for `prefixMass`: extending a prefix from `n` to `n + 1` adds the probability
of token `n` when `n < K`. -/
theorem prefixMass_succ {K : ℕ} (q : PMF (Fin K)) {n : ℕ} (hn : n < K) :
    prefixMass q (n + 1) = prefixMass q n + (q ⟨n, hn⟩).toReal := by
  rw [prefixMass, prefixMass]
  have hterm : ∀ i : Fin K,
      (if i.val < n + 1 then (q i).toReal else 0) =
        (if i.val < n then (q i).toReal else 0) +
          (if i = ⟨n, hn⟩ then (q i).toReal else 0) := by
    intro i
    by_cases hlt : i.val < n
    · have hne : i ≠ ⟨n, hn⟩ := fun h ↦ by simp [h] at hlt
      have hlt1 : i.val < n + 1 := by omega
      simp [hlt, hlt1, hne]
    · by_cases heq : i = ⟨n, hn⟩
      · subst heq
        simp
      · have hval_ne : i.val ≠ n := fun h ↦ heq (Fin.ext h)
        have hnot1 : ¬ i.val < n + 1 := by omega
        simp [hlt, hnot1, heq]
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- The full prefix of length `K` has probability mass `1`. -/
@[simp] theorem prefixMass_self {K : ℕ} (q : PMF (Fin K)) : prefixMass q K = 1 := by
  simp only [prefixMass, Fin.is_lt, ↓reduceIte]
  exact Cslib.Probability.PMF.sum_toReal q

/-- `prefixMass` is monotone in the prefix length `n`. -/
theorem prefixMass_mono {K : ℕ} (q : PMF (Fin K)) : Monotone (prefixMass q) := by
  intro m n hmn
  apply Finset.sum_le_sum
  intro i _
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (lt_of_lt_of_le h1 hmn) h2
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

/-- `prefixMass` equals the real outer measure of `{i : Fin K | i.val < n}`. -/
theorem prefixMass_eq_toOuterMeasure {K : ℕ} (q : PMF (Fin K)) (n : ℕ) :
    prefixMass q n = (q.toOuterMeasure {i : Fin K | i.val < n}).toReal := by
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, prefixMass]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i.val < n <;> simp [hi]

private noncomputable def topPPrefixSet {K : ℕ} (q : PMF (Fin K)) (C : ℝ) : Finset ℕ := by
  classical
  exact (Finset.range (K + 1)).filter (fun n ↦ prefixMass q n < C)

private theorem mem_topPPrefixSet {K : ℕ} (q : PMF (Fin K)) (C : ℝ) (n : ℕ) :
    n ∈ topPPrefixSet q C ↔ n < K + 1 ∧ prefixMass q n < C := by
  classical
  simp [topPPrefixSet]

/-- Top-$p$ cutoff index `c = 1 + max { n ≤ K | ∑_{i < n} q_i < C }` (`main.tex:92`), returning
`0` if the set is empty (which cannot happen when `0 < C`). -/
noncomputable def topPCutoff {K : ℕ} (q : PMF (Fin K)) (C : ℝ) : ℕ :=
  if h : (topPPrefixSet q C).Nonempty then 1 + (topPPrefixSet q C).max' h else 0

/-- For `0 < C`, the cutoff `topPCutoff q C` is at least `1`. -/
theorem one_le_topPCutoff {K : ℕ} (q : PMF (Fin K)) {C : ℝ} (hC0 : 0 < C) :
    1 ≤ topPCutoff q C := by
  have hne : (topPPrefixSet q C).Nonempty := ⟨0, (mem_topPPrefixSet q C 0).mpr ⟨by omega, by simpa⟩⟩
  simp only [topPCutoff, hne, ↓reduceDIte]
  omega

/-- For `C ≤ 1`, the cutoff `topPCutoff q C` does not exceed `K`. -/
theorem topPCutoff_le {K : ℕ} (q : PMF (Fin K)) {C : ℝ} (hC1 : C ≤ 1) :
    topPCutoff q C ≤ K := by
  by_cases hne : (topPPrefixSet q C).Nonempty
  · simp only [topPCutoff, hne, ↓reduceDIte]
    have hmax_mem := (mem_topPPrefixSet q C _).mp (Finset.max'_mem (topPPrefixSet q C) hne)
    have hne_K : (topPPrefixSet q C).max' hne ≠ K := by
      intro hK
      have hltC : prefixMass q K < C := by
        have h := hmax_mem.2
        rw [hK] at h
        exact h
      rw [prefixMass_self] at hltC
      linarith
    omega
  · simp only [topPCutoff, hne, ↓reduceDIte]
    exact Nat.zero_le K

/-- At the top-$p$ cutoff `c = topPCutoff q C` (for `0 < C ≤ 1`), the truncated prefix mass is at
least `C`. -/
theorem le_prefixMass_topPCutoff {K : ℕ} (q : PMF (Fin K)) {C : ℝ}
    (hC0 : 0 < C) (hC1 : C ≤ 1) :
    C ≤ prefixMass q (topPCutoff q C) := by
  have hne : (topPPrefixSet q C).Nonempty := ⟨0, (mem_topPPrefixSet q C 0).mpr ⟨by omega, by simpa⟩⟩
  have hc_le : topPCutoff q C ≤ K := topPCutoff_le q hC1
  by_contra hlt
  push Not at hlt
  have hc_mem : topPCutoff q C ∈ topPPrefixSet q C :=
    (mem_topPPrefixSet q C _).mpr ⟨by omega, hlt⟩
  have hle_max := Finset.le_max' (topPPrefixSet q C) (topPCutoff q C) hc_mem
  have hdef : topPCutoff q C = 1 + (topPPrefixSet q C).max' hne := by
    simp only [topPCutoff, hne, ↓reduceDIte]
  omega

/-- Every strictly shorter prefix than `topPCutoff q C` has mass strictly less than `C`. -/
theorem prefixMass_lt_of_lt_topPCutoff {K : ℕ} (q : PMF (Fin K)) {C : ℝ}
    (hC0 : 0 < C) {m : ℕ} (hm : m < topPCutoff q C) :
    prefixMass q m < C := by
  have hne : (topPPrefixSet q C).Nonempty := ⟨0, (mem_topPPrefixSet q C 0).mpr ⟨by omega, by simpa⟩⟩
  simp only [topPCutoff, hne, ↓reduceDIte] at hm
  have hm_le : m ≤ (topPPrefixSet q C).max' hne := by omega
  exact lt_of_le_of_lt (prefixMass_mono q hm_le)
    ((mem_topPPrefixSet q C _).mp (Finset.max'_mem (topPPrefixSet q C) hne)).2

/-- The top-$p$ truncated event `{i : Fin K | i.val < topPCutoff q C}` intersects `q.support`
whenever `0 < C ≤ 1`. -/
theorem topP_support_nonempty {K : ℕ} (q : PMF (Fin K)) {C : ℝ}
    (hC0 : 0 < C) (hC1 : C ≤ 1) :
    ∃ i ∈ {i : Fin K | i.val < topPCutoff q C}, i ∈ q.support := by
  rw [← Cslib.Probability.PMF.toOuterMeasure_toReal_pos_iff, ← prefixMass_eq_toOuterMeasure]
  exact lt_of_lt_of_le hC0 (le_prefixMass_topPCutoff q hC0 hC1)

/-- Top-$p$ (nucleus) truncated and renormalized token distribution
`p_i = (if i < c then q_i else 0) / ∑_{j < c} q_j` (`main.tex:92-100`). -/
noncomputable def topPPMF {K : ℕ} (q : PMF (Fin K)) (C : ℝ) (hC0 : 0 < C) (hC1 : C ≤ 1) :
    PMF (Fin K) :=
  q.filter {i : Fin K | i.val < topPCutoff q C} (topP_support_nonempty q hC0 hC1)

/-- Exact real-valued entry formula for `topPPMF` (`main.tex:94-100`). -/
theorem topPPMF_apply_toReal {K : ℕ} (q : PMF (Fin K)) {C : ℝ}
    (hC0 : 0 < C) (hC1 : C ≤ 1) (i : Fin K) :
    (topPPMF q C hC0 hC1 i).toReal =
      (if i.val < topPCutoff q C then (q i).toReal else 0) /
        prefixMass q (topPCutoff q C) := by
  rw [topPPMF, Cslib.Probability.PMF.filter_apply_toReal, ← prefixMass_eq_toOuterMeasure]
  by_cases hi : i.val < topPCutoff q C <;> simp [hi]

/-- For `C = 1`, top-$p$ truncation retains the entire support and equals `q`. -/
theorem topPPMF_one_eq_self {K : ℕ} (q : PMF (Fin K)) :
    topPPMF q 1 zero_lt_one le_rfl = q := by
  have hmass1 : prefixMass q (topPCutoff q 1) = 1 := by
    refine le_antisymm ?_ (le_prefixMass_topPCutoff q zero_lt_one le_rfl)
    calc prefixMass q (topPCutoff q 1)
        ≤ prefixMass q K := prefixMass_mono q (topPCutoff_le q le_rfl)
      _ = 1 := prefixMass_self q
  have hzero_tail : ∀ i : Fin K, ¬ i.val < topPCutoff q 1 → (q i).toReal = 0 := by
    intro i hi
    have hsum_compl :
        ∑ j : Fin K, (if j.val < topPCutoff q 1 then (0 : ℝ) else (q j).toReal) = 0 := by
      have htot :
          prefixMass q (topPCutoff q 1) +
            ∑ j : Fin K, (if j.val < topPCutoff q 1 then (0 : ℝ) else (q j).toReal) = 1 := by
        rw [prefixMass, ← Finset.sum_add_distrib]
        have hsplit : ∀ j : Fin K,
            (if j.val < topPCutoff q 1 then (q j).toReal else 0) +
            (if j.val < topPCutoff q 1 then 0 else (q j).toReal) = (q j).toReal := by
          intro j; split_ifs <;> ring
        simp_rw [hsplit]
        exact Cslib.Probability.PMF.sum_toReal q
      linarith
    have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin K)),
        0 ≤ if j.val < topPCutoff q 1 then (0 : ℝ) else (q j).toReal := by
      intro j _; split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum_compl i (Finset.mem_univ i)
    simpa [hi] using hzero
  ext i
  refine (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp ?_
  rw [topPPMF_apply_toReal, hmass1, div_one]
  split_ifs with hi
  · rfl
  · exact (hzero_tail i hi).symm

/-- Statistical distance between `q` and its top-$p$ truncation `topPPMF q C` equals the dropped
tail mass `1 - prefixMass q (topPCutoff q C)` and is at most `1 - C`. -/
theorem dist_topPPMF_eq {K : ℕ} (q : PMF (Fin K)) {C : ℝ} (hC0 : 0 < C) (hC1 : C ≤ 1) :
    dist q (topPPMF q C hC0 hC1) = 1 - prefixMass q (topPCutoff q C) := by
  rw [topPPMF, Cslib.Probability.PMF.dist_filter, prefixMass_eq_toOuterMeasure]
  linarith [Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl q
    {i : Fin K | i.val < topPCutoff q C}]

/-- Top-$p$ truncation with cutoff `C ∈ (0, 1]` changes the distribution by statistical distance at
most `1 - C`. -/
theorem dist_topPPMF_le {K : ℕ} (q : PMF (Fin K)) {C : ℝ} (hC0 : 0 < C) (hC1 : C ≤ 1) :
    dist q (topPPMF q C hC0 hC1) ≤ 1 - C := by
  rw [dist_topPPMF_eq]
  linarith [le_prefixMass_topPCutoff q hC0 hC1]

end TopP

/-! ### Token Information Content and Shannon Entropy (`main.tex:106, 115`) -/

section Entropy

variable {α : Type*}

/-- Self-information `-log₂ p(a)` of a token outcome (`main.tex:106`), reusing
`Cslib.Probability.PMF.surprisal`. -/
public noncomputable abbrev tokenSurprisal (p : PMF α) (a : α) : ℝ :=
  Cslib.Probability.PMF.surprisal p a

/-- Explicit base-2 logarithm formula for `tokenSurprisal` (`main.tex:106`). -/
theorem tokenSurprisal_eq_neg_logb (p : PMF α) (a : α) :
    tokenSurprisal p a = -Real.logb 2 (p a).toReal := by
  rfl

/-- Shannon entropy `-∑_i p_i log₂ p_i` of a finite token distribution (`main.tex:106`), reusing
`Cslib.Probability.PMF.entropy`. -/
public noncomputable abbrev tokenEntropy [Finite α] (p : PMF α) : ℝ :=
  Cslib.Probability.PMF.entropy p

/-- Explicit finite-sum surprisal formula for `tokenEntropy` (`main.tex:106`). -/
theorem tokenEntropy_eq_sum_surprisal [Fintype α] (p : PMF α) :
    tokenEntropy p = ∑ a : α, (p a).toReal * tokenSurprisal p a :=
  Cslib.Probability.PMF.entropy_eq_sum_surprisal p

/-- A finite token distribution has zero Shannon entropy if and only if it is concentrated on a
single token (`main.tex:115`). -/
theorem tokenEntropy_eq_zero_iff [Finite α] (p : PMF α) :
    tokenEntropy p = 0 ↔ ∃ a : α, p = PMF.pure a := by
  classical
  constructor
  · intro hzero
    let _ := Fintype.ofFinite α
    rw [tokenEntropy, Cslib.Probability.PMF.entropy_eq_sum_surprisal] at hzero
    have hterm_nonneg : ∀ a ∈ (Finset.univ : Finset α),
        0 ≤ (p a).toReal * Cslib.Probability.PMF.surprisal p a := fun a _ ↦
      mul_nonneg ENNReal.toReal_nonneg (Cslib.Probability.PMF.surprisal_nonneg p a)
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hzero
    obtain ⟨a, ha⟩ := p.support_nonempty
    refine ⟨a, ?_⟩
    have hpos : 0 < (p a).toReal := ENNReal.toReal_pos ha (PMF.apply_ne_top p a)
    have hsurp : Cslib.Probability.PMF.surprisal p a = 0 := by
      have ha0 := hall a (Finset.mem_univ a)
      exact (mul_eq_zero.mp ha0).resolve_left hpos.ne'
    have hlog0 : Real.logb 2 (p a).toReal = 0 := by
      simpa [Cslib.Probability.PMF.surprisal] using hsurp
    have hp1 : (p a).toReal = 1 := by
      have hlog_eq : Real.log (p a).toReal = 0 := by
        rw [Real.logb, div_eq_zero_iff] at hlog0
        exact hlog0.resolve_right (Real.log_pos one_lt_two).ne'
      exact (Real.log_eq_zero.mp hlog_eq).resolve_left hpos.ne' |>
        fun h ↦ h.resolve_right (by linarith)
    have hpa : p a = 1 := by
      have h1 : p a = ENNReal.ofReal (p a).toReal :=
        (ENNReal.ofReal_toReal (PMF.apply_ne_top p a)).symm
      rw [h1, hp1, ENNReal.ofReal_one]
    ext b
    by_cases hba : b = a
    · subst hba
      simp [hpa]
    · simp only [PMF.pure_apply, hba, ↓reduceIte]
      have hsum := Cslib.Probability.PMF.sum_toReal p
      have hrest : ∑ x ∈ Finset.univ.erase a, (p x).toReal = 0 := by
        have hsplit := Finset.add_sum_erase Finset.univ (fun x ↦ (p x).toReal) (Finset.mem_univ a)
        linarith
      have hb0 : (p b).toReal = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg)).mp hrest b
          (Finset.mem_erase.mpr ⟨hba, Finset.mem_univ b⟩)
      exact (ENNReal.toReal_eq_zero_iff (p b)).mp hb0 |>.resolve_right (PMF.apply_ne_top p b)
  · rintro ⟨a, rfl⟩
    exact Cslib.Probability.PMF.entropy_pure a

/-- Equivalent characterization: zero Shannon entropy iff the support has at most one token
(`main.tex:115`). -/
theorem tokenEntropy_eq_zero_iff_subsingleton_support [Finite α] (p : PMF α) :
    tokenEntropy p = 0 ↔ p.support.Subsingleton := by
  rw [tokenEntropy_eq_zero_iff]
  constructor
  · rintro ⟨a, rfl⟩
    simp [Set.subsingleton_singleton]
  · intro hsub
    obtain ⟨a, ha⟩ := p.support_nonempty
    refine ⟨a, ?_⟩
    ext b
    by_cases hba : b = a
    · subst hba
      simp only [PMF.pure_apply, ↓reduceIte]
      have htsum : ∑' x, p x = 1 := p.tsum_coe
      rw [tsum_eq_single b] at htsum
      · exact htsum
      · intro x hxb
        by_contra hx
        exact hxb (hsub hx ha)
    · simp only [PMF.pure_apply, hba, ↓reduceIte]
      by_contra hb
      exact hba (hsub hb ha)

end Entropy

/-! ### Binary Entropy in Bits, Split Entropy, and Subset Mass (`main.tex:132, 188, 196`) -/

section SplitEntropyDefs

/-- Binary Shannon entropy in bits: `h_2(p) = -(p log₂ p + (1 - p) log₂ (1 - p))`, expressed via
Mathlib's natural-logarithm `Real.binEntropy` (`main.tex:132, 196`). -/
noncomputable def binaryEntropyBits (p : ℝ) : ℝ :=
  Real.binEntropy p / Real.log 2

/-- Explicit base-2 logarithm formula for `binaryEntropyBits` (`main.tex:132`). -/
theorem binaryEntropyBits_eq (p : ℝ) :
    binaryEntropyBits p = -(p * Real.logb 2 p + (1 - p) * Real.logb 2 (1 - p)) := by
  rw [binaryEntropyBits, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    Real.negMulLog, Real.negMulLog, Real.logb, Real.logb]
  ring

/-- `binaryEntropyBits` is symmetric around `1 / 2`. -/
theorem binaryEntropyBits_one_sub (p : ℝ) :
    binaryEntropyBits (1 - p) = binaryEntropyBits p := by
  rw [binaryEntropyBits, binaryEntropyBits, Real.binEntropy_one_sub]

/-- `binaryEntropyBits 0 = 0`. -/
@[simp] theorem binaryEntropyBits_zero : binaryEntropyBits 0 = 0 := by
  simp [binaryEntropyBits]

/-- `binaryEntropyBits 1 = 0`. -/
@[simp] theorem binaryEntropyBits_one : binaryEntropyBits 1 = 0 := by
  simp [binaryEntropyBits]

/-- `binaryEntropyBits 2⁻¹ = 1`. -/
@[simp] theorem binaryEntropyBits_two_inv : binaryEntropyBits 2⁻¹ = 1 := by
  rw [binaryEntropyBits, Real.binEntropy_two_inv, div_self (Real.log_pos one_lt_two).ne']

/-- `binaryEntropyBits (1 / 2) = 1`. -/
theorem binaryEntropyBits_half : binaryEntropyBits (1 / 2) = 1 := by
  rw [one_div, binaryEntropyBits_two_inv]

/-- `binaryEntropyBits` is bounded above by `1`. -/
theorem binaryEntropyBits_le_one (p : ℝ) : binaryEntropyBits p ≤ 1 := by
  rw [binaryEntropyBits, div_le_one (Real.log_pos one_lt_two)]
  exact Real.binEntropy_le_log_two

/-- `binaryEntropyBits p = 1` iff `p = 1 / 2`. -/
theorem binaryEntropyBits_eq_one_iff (p : ℝ) : binaryEntropyBits p = 1 ↔ p = 1 / 2 := by
  rw [binaryEntropyBits, div_eq_one_iff_eq (Real.log_pos one_lt_two).ne',
    Real.binEntropy_eq_log_two, one_div]

/-- `binaryEntropyBits` is nonnegative on `[0, 1]`. -/
theorem binaryEntropyBits_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ binaryEntropyBits p :=
  div_nonneg (Real.binEntropy_nonneg hp0 hp1) (Real.log_pos one_lt_two).le

/-- `binaryEntropyBits p > 0` iff `0 < p < 1`. -/
theorem binaryEntropyBits_pos_iff (p : ℝ) : 0 < binaryEntropyBits p ↔ 0 < p ∧ p < 1 := by
  rw [binaryEntropyBits, div_pos_iff_of_pos_right (Real.log_pos one_lt_two)]
  constructor
  · intro hpos
    by_contra h
    have hle : p ≤ 0 ∨ 1 ≤ p := by
      by_cases hp0 : 0 < p
      · exact Or.inr (le_of_not_gt fun hp1 ↦ h ⟨hp0, hp1⟩)
      · exact Or.inl (le_of_not_gt hp0)
    rcases hle with hp0 | hp1
    · linarith [Real.binEntropy_nonpos_of_nonpos hp0]
    · linarith [Real.binEntropy_nonpos_of_one_le hp1]
  · rintro ⟨hp0, hp1⟩
    exact Real.binEntropy_pos hp0 hp1

/-- `binaryEntropyBits` is strictly increasing on `[0, 1 / 2]`. -/
theorem binaryEntropyBits_strictMonoOn :
    StrictMonoOn binaryEntropyBits (Set.Icc 0 (1 / 2)) := by
  intro x hx y hy hxy
  rw [binaryEntropyBits, binaryEntropyBits]
  exact div_lt_div_of_pos_right
    (Real.binEntropy_strictMonoOn (by simpa [one_div] using hx) (by simpa [one_div] using hy) hxy)
    (Real.log_pos one_lt_two)

/-- `binaryEntropyBits` is strictly decreasing on `[1 / 2, 1]`. -/
theorem binaryEntropyBits_strictAntiOn :
    StrictAntiOn binaryEntropyBits (Set.Icc (1 / 2) 1) := by
  intro x hx y hy hxy
  rw [binaryEntropyBits, binaryEntropyBits]
  exact div_lt_div_of_pos_right
    (Real.binEntropy_strictAntiOn (by simpa [one_div] using hx) (by simpa [one_div] using hy) hxy)
    (Real.log_pos one_lt_two)

/-- `binaryEntropyBits` depends only on `|p - 1 / 2|` and is anti-monotone in `|p - 1 / 2|` on
`[0, 1]`. -/
theorem binaryEntropyBits_le_of_abs_sub_half_le {p q : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (habs : |q - 1 / 2| ≤ |p - 1 / 2|) :
    binaryEntropyBits p ≤ binaryEntropyBits q := by
  have hfold : ∀ r : ℝ, binaryEntropyBits r = binaryEntropyBits (1 / 2 - |r - 1 / 2|) := by
    intro r
    rcases le_total r (1 / 2) with hr | hr
    · rw [abs_of_nonpos (sub_nonpos.mpr hr)]
      ring_nf
    · rw [abs_of_nonneg (sub_nonneg.mpr hr)]
      have : 1 / 2 - (r - 1 / 2) = 1 - r := by ring
      rw [this, binaryEntropyBits_one_sub]
  rw [hfold p, hfold q]
  have hp' : 1 / 2 - |p - 1 / 2| ∈ Set.Icc (0 : ℝ) (1 / 2) := by
    constructor
    · have : |p - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hp.1], by linarith [hp.2]⟩
      linarith
    · linarith [abs_nonneg (p - 1 / 2)]
  have hq' : 1 / 2 - |q - 1 / 2| ∈ Set.Icc (0 : ℝ) (1 / 2) := by
    constructor
    · have : |q - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hq.1], by linarith [hq.2]⟩
      linarith
    · linarith [abs_nonneg (q - 1 / 2)]
  exact binaryEntropyBits_strictMonoOn.monotoneOn hp' hq' (by linarith)

/-- Split entropy as a function of the partition probability difference
`δ = ∑ P₁ - ∑ P₀`, so `∑ P₀ = (1 - δ) / 2` and `∑ P₁ = (1 + δ) / 2` (`main.tex:188`):
`h(δ) = -(((1 - δ) / 2) log₂ ((1 - δ) / 2) + ((1 + δ) / 2) log₂ ((1 + δ) / 2))`. -/
noncomputable def splitEntropyDelta (δ : ℝ) : ℝ :=
  binaryEntropyBits ((1 - δ) / 2)

/-- Express `splitEntropyDelta δ` via Mathlib's `Real.binEntropy`. -/
theorem splitEntropyDelta_eq_binEntropy_div (δ : ℝ) :
    splitEntropyDelta δ = Real.binEntropy ((1 - δ) / 2) / Real.log 2 := by
  rfl

/-- Explicit formula matching `main.tex:188`. -/
theorem splitEntropyDelta_eq (δ : ℝ) :
    splitEntropyDelta δ =
      -(((1 - δ) / 2) * Real.logb 2 ((1 - δ) / 2) +
        ((1 + δ) / 2) * Real.logb 2 ((1 + δ) / 2)) := by
  rw [splitEntropyDelta, binaryEntropyBits_eq]
  have h1 : 1 - (1 - δ) / 2 = (1 + δ) / 2 := by ring
  rw [h1]

/-- `splitEntropyDelta` is an even function of `δ`. -/
theorem splitEntropyDelta_neg (δ : ℝ) : splitEntropyDelta (-δ) = splitEntropyDelta δ := by
  rw [splitEntropyDelta, splitEntropyDelta, ← binaryEntropyBits_one_sub]
  congr 1
  ring

/-- `splitEntropyDelta 0 = 1`. -/
@[simp] theorem splitEntropyDelta_zero : splitEntropyDelta 0 = 1 := by
  rw [splitEntropyDelta, sub_zero]
  exact binaryEntropyBits_half

/-- `splitEntropyDelta 1 = 0`. -/
@[simp] theorem splitEntropyDelta_one : splitEntropyDelta 1 = 0 := by
  simp [splitEntropyDelta]

/-- `splitEntropyDelta (-1) = 0`. -/
@[simp] theorem splitEntropyDelta_neg_one : splitEntropyDelta (-1) = 0 := by
  rw [splitEntropyDelta_neg, splitEntropyDelta_one]

/-- `splitEntropyDelta` is strictly decreasing on `[0, 1]`. -/
theorem splitEntropyDelta_strictAntiOn :
    StrictAntiOn splitEntropyDelta (Set.Icc 0 1) := by
  intro x hx y hy hxy
  rw [splitEntropyDelta, splitEntropyDelta]
  refine binaryEntropyBits_strictMonoOn ?_ ?_ ?_
  · constructor <;> linarith [hy.1, hy.2]
  · constructor <;> linarith [hx.1, hx.2]
  · linarith

/-- Total probability mass of a finite subset `S` under a distribution `Q`. -/
noncomputable def subsetMass {α : Type*} (Q : PMF α) (S : Finset α) : ℝ :=
  ∑ a ∈ S, (Q a).toReal

/-- Express `subsetMass Q S` as a finite sum over `S`. -/
theorem subsetMass_eq_sum {α : Type*} (Q : PMF α) (S : Finset α) :
    subsetMass Q S = ∑ a ∈ S, (Q a).toReal := by
  rfl

/-- `subsetMass` is nonnegative. -/
theorem subsetMass_nonneg {α : Type*} (Q : PMF α) (S : Finset α) : 0 ≤ subsetMass Q S :=
  Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

/-- `subsetMass` of the empty set is `0`. -/
@[simp] theorem subsetMass_empty {α : Type*} (Q : PMF α) : subsetMass Q ∅ = 0 := by
  simp [subsetMass]

/-- `subsetMass` is additive on disjoint finite sets. -/
theorem subsetMass_union_of_disjoint {α : Type*} [DecidableEq α] (Q : PMF α)
    {S₀ S₁ : Finset α} (hdisj : Disjoint S₀ S₁) :
    subsetMass Q (S₀ ∪ S₁) = subsetMass Q S₀ + subsetMass Q S₁ :=
  Finset.sum_union hdisj

/-- `subsetMass Q Finset.univ = 1` on any finite type. -/
@[simp] theorem subsetMass_univ {α : Type*} [Fintype α] (Q : PMF α) :
    subsetMass Q Finset.univ = 1 :=
  Cslib.Probability.PMF.sum_toReal Q

/-- If `Q.support ⊆ S`, then `subsetMass Q S = 1`. -/
theorem subsetMass_eq_one_of_support_subset {α : Type*} [Finite α] (Q : PMF α)
    {S : Finset α} (hcov : Q.support ⊆ (S : Set α)) :
    subsetMass Q S = 1 := by
  let _ := Fintype.ofFinite α
  rw [← subsetMass_univ Q, subsetMass, subsetMass]
  refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha ↦ ?_
  have hQa : Q a = 0 := by
    have : a ∉ Q.support := fun haQ ↦ ha (hcov haQ)
    simpa [PMF.mem_support_iff] using this
  simp [hQa]

/-- `subsetMass Q S` equals `(Q.toOuterMeasure (S : Set α)).toReal` on any finite type. -/
theorem subsetMass_eq_toOuterMeasure {α : Type*} [Finite α] (Q : PMF α) (S : Finset α) :
    subsetMass Q S = (Q.toOuterMeasure (S : Set α)).toReal := by
  classical
  let _ := Fintype.ofFinite α
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, subsetMass]
  simp [Finset.sum_ite_mem]

/-- `subsetMass Q S` is strictly positive iff `S` contains a token in `Q.support`. -/
theorem subsetMass_pos_iff {α : Type*} (Q : PMF α) (S : Finset α) :
    0 < subsetMass Q S ↔ ∃ a ∈ S, a ∈ Q.support := by
  constructor
  · intro hpos
    by_contra hnone
    push Not at hnone
    have hzero : subsetMass Q S = 0 := Finset.sum_eq_zero fun a ha ↦ by
      have : Q a = 0 := by simpa [PMF.mem_support_iff] using hnone a ha
      simp [this]
    linarith
  · rintro ⟨a, haS, haSupp⟩
    exact Finset.sum_pos' (fun _ _ ↦ ENNReal.toReal_nonneg)
      ⟨a, haS, ENNReal.toReal_pos haSupp (PMF.apply_ne_top Q a)⟩

/-- Split entropy of a partition `(S₀, S₁)` under token weights `Q` (`main.tex:132, 196`):
`h_s = h_2(∑ P₀ / (∑ P₀ + ∑ P₁))`. -/
noncomputable def splitEntropy {α : Type*} (Q : PMF α) (S₀ S₁ : Finset α) : ℝ :=
  binaryEntropyBits (subsetMass Q S₀ / (subsetMass Q S₀ + subsetMass Q S₁))

/-- Express `splitEntropy Q S₀ S₁` via `binaryEntropyBits`. -/
theorem splitEntropy_eq_binaryEntropyBits {α : Type*} (Q : PMF α) (S₀ S₁ : Finset α) :
    splitEntropy Q S₀ S₁ =
      binaryEntropyBits (subsetMass Q S₀ / (subsetMass Q S₀ + subsetMass Q S₁)) := by
  rfl

/-- `splitEntropy` is symmetric in `S₀` and `S₁` when total mass is positive. -/
theorem splitEntropy_comm {α : Type*} (Q : PMF α) {S₀ S₁ : Finset α}
    (hpos : 0 < subsetMass Q S₀ + subsetMass Q S₁) :
    splitEntropy Q S₀ S₁ = splitEntropy Q S₁ S₀ := by
  rw [splitEntropy, splitEntropy, ← binaryEntropyBits_one_sub]
  congr 1
  rw [one_sub_div hpos.ne']
  ring

/-- `splitEntropy` equals `splitEntropyDelta` of the normalized mass difference
`(∑ P₁ - ∑ P₀) / (∑ P₀ + ∑ P₁)` (`main.tex:188, 196`). -/
theorem splitEntropy_eq_splitEntropyDelta {α : Type*} (Q : PMF α) {S₀ S₁ : Finset α}
    (hpos : 0 < subsetMass Q S₀ + subsetMass Q S₁) :
    splitEntropy Q S₀ S₁ =
      splitEntropyDelta ((subsetMass Q S₁ - subsetMass Q S₀) /
        (subsetMass Q S₀ + subsetMass Q S₁)) := by
  rw [splitEntropy, splitEntropyDelta]
  congr 1
  have hne : subsetMass Q S₀ + subsetMass Q S₁ ≠ 0 := hpos.ne'
  rw [eq_div_iff two_ne_zero, div_mul_eq_mul_div, eq_sub_iff_add_eq, ← add_div, div_eq_iff hne]
  ring

/-- Any partition with strictly positive split entropy splits into two parts of strictly positive
probability mass (hence both nonempty, ensuring strict decrease in Algorithms 1 and 2). -/
theorem subsetMass_pos_of_splitEntropy_pos {α : Type*} (Q : PMF α) {S₀ S₁ : Finset α}
    (hpos : 0 < splitEntropy Q S₀ S₁) :
    0 < subsetMass Q S₀ ∧ 0 < subsetMass Q S₁ := by
  rw [splitEntropy, binaryEntropyBits_pos_iff] at hpos
  have htot : 0 < subsetMass Q S₀ + subsetMass Q S₁ := by
    by_contra hle
    have heq : subsetMass Q S₀ + subsetMass Q S₁ = 0 :=
      le_antisymm (le_of_not_gt hle) (add_nonneg (subsetMass_nonneg Q S₀) (subsetMass_nonneg Q S₁))
    rw [heq, div_zero] at hpos
    exact lt_irrefl 0 hpos.1
  have h0 : 0 < subsetMass Q S₀ := (div_pos_iff_of_pos_right htot).mp hpos.1
  have h1 : subsetMass Q S₀ < subsetMass Q S₀ + subsetMass Q S₁ :=
    (div_lt_one htot).mp hpos.2
  exact ⟨h0, by linarith⟩

end SplitEntropyDefs

end Papers.arxiv_2405_15652
