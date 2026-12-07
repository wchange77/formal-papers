module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Myna Vajha, Vinayak Ramkumar, Mayank
   Jhamtani, P. Vijay Kumar, "On the Performance Analysis of Streaming Codes over the
   Gilbert-Elliott Channel", arXiv:2005.06921 (v1), https://arxiv.org/abs/2005.06921v1. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2005_06921.Defs

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Ring

/-!
# Gilbert–Elliott Channel State and Erasure Count Probabilities (`arXiv:2005.06921v1`)

Formalization of the definitions and probabilistic identifications in Section 3.1 (`sec:comp_prob`,
lines 285–296) of Myna Vajha, Vinayak Ramkumar, Mayank Jhamtani, and P. Vijay Kumar,
*On the Performance Analysis of Streaming Codes over the Gilbert-Elliott Channel*
(`arXiv:2005.06921v1`, `GE_rev_v11_full.tex`):

- **State occupation count**: `stateWeight`, `patternWeight_eq_stateWeight`, `stateWeight_eq_sum`,
  `stateWeight_zero`, `stateWeight_le`, `stateWeight_snoc`.
- **Bad-state count probabilities $g_B(n, r, \pi)$ and $b_B(n, r, \pi)$**: `goodBadCountProb`,
  `badBadCountProb`, base cases (`goodBadCountProb_zero`, `badBadCountProb_zero`), recurrences
  (`goodBadCountProb_succ`, `badBadCountProb_succ_zero`, `badBadCountProb_succ_succ`), and
  process-law identifications (`goodBadCountProb_eq_processLaw`, `badBadCountProb_eq_processLaw`).
- **Erasure count probabilities $g(n, k, \pi)$, $b(n, k, \pi)$, and $P(n, k)$**:
  `goodErasureCountProb`, `badErasureCountProb`, `erasureCountProb`,
  `stepProd_mulVec_eq_sum_statePathWeight`, `goodErasureCountProb_eq_processLaw`,
  `badErasureCountProb_eq_processLaw`, and `erasureCountProb_eq_measureReal`.

## Source correspondence

In `GE_rev_v11_full.tex` (Section 3.1, lines 285–296):
- `goodErasureCountProb` ($g(n, k, \pi)$), `badErasureCountProb` ($b(n, k, \pi)$),
  `erasureCountProb` ($P(n, k)$), `goodBadCountProb` ($g_B(n, r, \pi)$),
  `badBadCountProb` ($b_B(n, r, \pi)$), together with their Markov process-law identifications
  and recurrences.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2005_06921

open scoped BigOperators ENNReal Matrix
open InformationTheory MeasureTheory ProbabilityTheory Set

private lemma fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

private lemma sum_fin_snoc {n : ℕ} (f : (Fin (n + 1) → Fin 2) → ℝ) :
    (∑ s : Fin (n + 1) → Fin 2, f s) =
      ∑ p : (Fin n → Fin 2) × Fin 2, f (Fin.snoc p.1 p.2) := by
  refine (Fintype.sum_bijective
    (fun p : (Fin n → Fin 2) × Fin 2 ↦ (Fin.snoc p.1 p.2 : Fin (n + 1) → Fin 2))
    ⟨fun p q h ↦ Prod.ext (funext fun i ↦ by simpa using congrFun h i.castSucc)
      (by simpa using congrFun h (Fin.last n)),
      fun s ↦ ⟨(Fin.init s, s (Fin.last n)), Fin.snoc_init_self s⟩⟩
    (fun p ↦ f (Fin.snoc p.1 p.2)) f (fun _ ↦ rfl)).symm

/-! ### 1. State weights and bad-state count probabilities -/

section StateCounts

/-- Number of bad states `1` occurring in a binary state word `s : Fin n → Fin 2`. -/
def stateWeight {n : ℕ} (s : Fin n → Fin 2) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ s i = 1).card

/-- Definitional unfolding of `stateWeight`. -/
lemma stateWeight_def {n : ℕ} (s : Fin n → Fin 2) :
    stateWeight s = (Finset.univ.filter fun i : Fin n ↦ s i = 1).card := by rfl

/-- Total pattern Hamming weight agrees with `stateWeight`. -/
theorem patternWeight_eq_stateWeight {n : ℕ} (e : Fin n → Fin 2) :
    patternWeight e = stateWeight e := by
  rw [patternWeight_def, windowWeight_def, windowErasureFinset_def, stateWeight_def]
  congr 1
  ext i
  simp

/-- Indicator-sum representation of `stateWeight`. -/
theorem stateWeight_eq_sum {n : ℕ} (s : Fin n → Fin 2) :
    stateWeight s = ∑ i : Fin n, if s i = 1 then 1 else 0 := by
  rw [stateWeight_def, Finset.card_filter]

/-- Empty state word has weight `0`. -/
@[simp]
theorem stateWeight_zero (s : Fin 0 → Fin 2) : stateWeight s = 0 := by
  simp [stateWeight_def]

/-- `stateWeight s` never exceeds the word length `n`. -/
theorem stateWeight_le {n : ℕ} (s : Fin n → Fin 2) : stateWeight s ≤ n := by
  rw [stateWeight_def]
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- Appending one state symbol `b` adds `1` to `stateWeight` iff `b = 1`. -/
@[simp]
theorem stateWeight_snoc {n : ℕ} (s : Fin n → Fin 2) (b : Fin 2) :
    stateWeight (Fin.snoc s b) = stateWeight s + (if b = 1 then 1 else 0) := by
  simp only [stateWeight_eq_sum, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]

private def stateCountProb (ch : GilbertElliottChannel) (π : ℝ) (n r : ℕ)
    (s_last : Fin 2) : ℝ :=
  ∑ s : Fin (n + 1) → Fin 2,
    if s (Fin.last n) = s_last ∧ stateWeight (fun i : Fin n ↦ s i.succ) = r then
      ch.statePathWeight π s
    else 0

/-- Joint probability $g_B(n, r, \pi)$ that the Gilbert–Elliott channel spends `r` of the next
`n` time steps in the bad state `1` and ends in the good state `0`, given initial good-state
probability $\pi$. -/
def goodBadCountProb (ch : GilbertElliottChannel) (π : ℝ) (n r : ℕ) : ℝ :=
  ∑ s : Fin (n + 1) → Fin 2,
    if s (Fin.last n) = 0 ∧ stateWeight (fun i : Fin n ↦ s i.succ) = r then
      ch.statePathWeight π s
    else 0

/-- Definitional unfolding of `goodBadCountProb`. -/
lemma goodBadCountProb_def (ch : GilbertElliottChannel) (π : ℝ) (n r : ℕ) :
    goodBadCountProb ch π n r =
      ∑ s : Fin (n + 1) → Fin 2,
        if s (Fin.last n) = 0 ∧ stateWeight (fun i : Fin n ↦ s i.succ) = r then
          ch.statePathWeight π s
        else 0 := by rfl

/-- Joint probability $b_B(n, r, \pi)$ that the Gilbert–Elliott channel spends `r` of the next
`n` time steps in the bad state `1` and ends in the bad state `1`, given initial good-state
probability $\pi$. -/
def badBadCountProb (ch : GilbertElliottChannel) (π : ℝ) (n r : ℕ) : ℝ :=
  ∑ s : Fin (n + 1) → Fin 2,
    if s (Fin.last n) = 1 ∧ stateWeight (fun i : Fin n ↦ s i.succ) = r then
      ch.statePathWeight π s
    else 0

/-- Definitional unfolding of `badBadCountProb`. -/
lemma badBadCountProb_def (ch : GilbertElliottChannel) (π : ℝ) (n r : ℕ) :
    badBadCountProb ch π n r =
      ∑ s : Fin (n + 1) → Fin 2,
        if s (Fin.last n) = 1 ∧ stateWeight (fun i : Fin n ↦ s i.succ) = r then
          ch.statePathWeight π s
        else 0 := by rfl

private lemma goodBadCountProb_eq_stateCountProb (ch : GilbertElliottChannel) (π : ℝ) (n r : ℕ) :
    goodBadCountProb ch π n r = stateCountProb ch π n r 0 := by rfl

private lemma badBadCountProb_eq_stateCountProb (ch : GilbertElliottChannel) (π : ℝ) (n r : ℕ) :
    badBadCountProb ch π n r = stateCountProb ch π n r 1 := by rfl

private lemma stateCountProb_zero (ch : GilbertElliottChannel) (π : ℝ) (r : ℕ)
    (s_last : Fin 2) :
    stateCountProb ch π 0 r s_last = if r = 0 then stateVec π s_last else 0 := by
  rw [stateCountProb]
  by_cases hr : r = 0
  · subst hr
    simp only [↓reduceIte, Fin.last_zero]
    rw [Finset.sum_eq_single (fun _ : Fin 1 ↦ s_last)]
    · simp [GilbertElliottChannel.statePathWeight_def]
    · intro s _ hs
      have hs0 : s 0 ≠ s_last := fun h ↦ hs (funext fun i ↦ by rw [Fin.fin_one_eq_zero i, h])
      simp [hs0]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · simp only [hr, ↓reduceIte]
    exact Finset.sum_eq_zero fun s _ ↦ by simp [Ne.symm hr]

/-- Base value $g_B(0, r, \pi)$: equals $\pi$ when `r = 0` and `0` otherwise. -/
@[simp]
theorem goodBadCountProb_zero (ch : GilbertElliottChannel) (π : ℝ) (r : ℕ) :
    goodBadCountProb ch π 0 r = if r = 0 then π else 0 := by
  rw [goodBadCountProb_eq_stateCountProb, stateCountProb_zero, stateVec_zero]

/-- Base value $b_B(0, r, \pi)$: equals $1 - \pi$ when `r = 0` and `0` otherwise. -/
@[simp]
theorem badBadCountProb_zero (ch : GilbertElliottChannel) (π : ℝ) (r : ℕ) :
    badBadCountProb ch π 0 r = if r = 0 then 1 - π else 0 := by
  rw [badBadCountProb_eq_stateCountProb, stateCountProb_zero, stateVec_one]

private lemma snoc_succ_eq {n : ℕ} (s' : Fin (n + 1) → Fin 2) (b : Fin 2) :
    (fun i : Fin (n + 1) ↦ (Fin.snoc s' b : Fin (n + 2) → Fin 2) i.succ) =
      (Fin.snoc (fun j : Fin n ↦ s' j.succ) b : Fin (n + 1) → Fin 2) := by
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_last]
  · change (Fin.snoc s' b : Fin (n + 2) → Fin 2) j.succ.castSucc =
      (Fin.snoc (fun j : Fin n ↦ s' j.succ) b : Fin (n + 1) → Fin 2) j.castSucc
    rw [Fin.snoc_castSucc, Fin.snoc_castSucc]

private lemma statePathWeight_snoc (ch : GilbertElliottChannel) (π : ℝ) {n : ℕ}
    (s' : Fin (n + 1) → Fin 2) (b : Fin 2) :
    ch.statePathWeight π (Fin.snoc s' b : Fin (n + 2) → Fin 2) =
      ch.statePathWeight π s' * ch.transMatrix b (s' (Fin.last n)) := by
  have h0 : (Fin.snoc s' b : Fin (n + 2) → Fin 2) 0 = s' 0 := by
    change (Fin.snoc s' b : Fin (n + 2) → Fin 2) (0 : Fin (n + 1)).castSucc = s' 0
    exact Fin.snoc_castSucc _ _ _
  simp only [GilbertElliottChannel.statePathWeight_def, Fin.prod_univ_castSucc, h0,
    Fin.snoc_castSucc, Fin.snoc_last, Fin.succ_last, Fin.succ_castSucc]
  ring

private lemma stateCountProb_succ (ch : GilbertElliottChannel) (π : ℝ) (n r : ℕ)
    (s_last : Fin 2) :
    stateCountProb ch π (n + 1) r s_last =
      ∑ k : Fin 2,
        ch.transMatrix s_last k *
          (if s_last = 1 then if 0 < r then stateCountProb ch π n (r - 1) k else 0
           else stateCountProb ch π n r k) := by
  rw [stateCountProb, sum_fin_snoc, Fintype.sum_prod_type]
  have hinner : ∀ s' : Fin (n + 1) → Fin 2,
      (∑ b : Fin 2,
        if (Fin.snoc s' b : Fin (n + 2) → Fin 2) (Fin.last (n + 1)) = s_last ∧
            stateWeight (fun i : Fin (n + 1) ↦ (Fin.snoc s' b : Fin (n + 2) → Fin 2) i.succ) =
              r then
          ch.statePathWeight π (Fin.snoc s' b : Fin (n + 2) → Fin 2)
        else 0) =
      if stateWeight (fun j : Fin n ↦ s' j.succ) + (if s_last = 1 then 1 else 0) = r then
        ch.statePathWeight π s' * ch.transMatrix s_last (s' (Fin.last n))
      else 0 := fun s' ↦ by
    rw [Fin.sum_univ_two]
    rcases fin2_cases s_last with rfl | rfl <;>
      simp [snoc_succ_eq, stateWeight_snoc, statePathWeight_snoc]
  simp_rw [hinner]
  have hgroup : ∀ k : Fin 2,
      ch.transMatrix s_last k *
          (if s_last = 1 then if 0 < r then stateCountProb ch π n (r - 1) k else 0
           else stateCountProb ch π n r k) =
        ∑ s' : Fin (n + 1) → Fin 2,
          if s' (Fin.last n) = k ∧
              stateWeight (fun j : Fin n ↦ s' j.succ) + (if s_last = 1 then 1 else 0) = r then
            ch.statePathWeight π s' * ch.transMatrix s_last (s' (Fin.last n))
          else 0 := fun k ↦ by
    rcases fin2_cases s_last with rfl | rfl
    · simp only [Fin.reduceEq, ↓reduceIte, add_zero, stateCountProb, Finset.mul_sum, mul_ite,
        mul_zero]
      exact Finset.sum_congr rfl fun s' _ ↦ by
        by_cases h1 : s' (Fin.last n) = k ∧ stateWeight (fun j : Fin n ↦ s' j.succ) = r
        · rw [ite_eq_left_of_eq_true _ _ (eq_true h1),
            ite_eq_left_of_eq_true _ _ (eq_true h1), h1.1, mul_comm]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h1),
            ite_eq_right_of_eq_false _ _ (eq_false h1)]
    · by_cases hr : 0 < r
      · simp only [↓reduceIte, hr, stateCountProb, Finset.mul_sum, mul_ite, mul_zero]
        refine Finset.sum_congr rfl fun s' _ ↦ ?_
        have heq :
            (s' (Fin.last n) = k ∧ stateWeight (fun j : Fin n ↦ s' j.succ) = r - 1) ↔
              (s' (Fin.last n) = k ∧ stateWeight (fun j : Fin n ↦ s' j.succ) + 1 = r) := by
          omega
        by_cases h1 : s' (Fin.last n) = k ∧ stateWeight (fun j : Fin n ↦ s' j.succ) = r - 1
        · have h2 := heq.mp h1
          rw [ite_eq_left_of_eq_true _ _ (eq_true h1),
            ite_eq_left_of_eq_true _ _ (eq_true h2), h1.1, mul_comm]
        · have h2 : ¬ (s' (Fin.last n) = k ∧ stateWeight (fun j : Fin n ↦ s' j.succ) + 1 = r) :=
            fun hh ↦ h1 (heq.mpr hh)
          rw [ite_eq_right_of_eq_false _ _ (eq_false h1),
            ite_eq_right_of_eq_false _ _ (eq_false h2)]
      · have hr0 : r = 0 := by omega
        subst hr0
        simp only [↓reduceIte, lt_self_iff_false, mul_zero]
        exact (Finset.sum_eq_zero fun s' _ ↦ by simp).symm
  simp_rw [hgroup]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s' _ ↦ ?_
  rw [Fin.sum_univ_two]
  rcases fin2_cases (s' (Fin.last n)) with h0 | h0 <;> simp [h0]

/-- One-step recurrence for $g_B(n + 1, r, \pi)$. -/
theorem goodBadCountProb_succ (ch : GilbertElliottChannel) (π : ℝ) (n r : ℕ) :
    goodBadCountProb ch π (n + 1) r =
      (1 - ch.alpha) * goodBadCountProb ch π n r + ch.beta * badBadCountProb ch π n r := by
  rw [goodBadCountProb_eq_stateCountProb, stateCountProb_succ, Fin.sum_univ_two]
  simp [goodBadCountProb_eq_stateCountProb, badBadCountProb_eq_stateCountProb]

/-- Boundary recurrence $b_B(n + 1, 0, \pi) = 0$. -/
@[simp]
theorem badBadCountProb_succ_zero (ch : GilbertElliottChannel) (π : ℝ) (n : ℕ) :
    badBadCountProb ch π (n + 1) 0 = 0 := by
  rw [badBadCountProb_eq_stateCountProb, stateCountProb_succ, Fin.sum_univ_two]
  simp

/-- One-step recurrence for $b_B(n + 1, r + 1, \pi)$. -/
theorem badBadCountProb_succ_succ (ch : GilbertElliottChannel) (π : ℝ) (n r : ℕ) :
    badBadCountProb ch π (n + 1) (r + 1) =
      ch.alpha * goodBadCountProb ch π n r + (1 - ch.beta) * badBadCountProb ch π n r := by
  rw [badBadCountProb_eq_stateCountProb, stateCountProb_succ, Fin.sum_univ_two]
  simp [goodBadCountProb_eq_stateCountProb, badBadCountProb_eq_stateCountProb]

private lemma sum_erasureCondWeight_eq_one (ch : GilbertElliottChannel) {n : ℕ}
    (s : Fin (n + 1) → Fin 2) :
    ∑ e : Fin n → Fin 2, ch.erasureCondWeight s e = 1 := by
  simp only [GilbertElliottChannel.erasureCondWeight_def]
  rw [← Fintype.prod_sum fun (i : Fin n) (x : Fin 2) ↦
    if x = 1 then ch.erasureProb (s i.succ) else 1 - ch.erasureProb (s i.succ)]
  exact Finset.prod_eq_one fun i _ ↦ by simp [Fin.sum_univ_two]

private lemma stateCountProb_eq_processLaw (ch : GilbertElliottChannel) (π : ℝ)
    (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) (n r : ℕ) (s_last : Fin 2) :
    stateCountProb ch π n r s_last =
      (ch.processLaw π hπ0 hπ1).real
        {ω | (ω n).1 = s_last ∧ stateWeight (fun i : Fin n ↦ (ω (i.1 + 1)).1) = r} := by
  let C : (Fin (n + 1) → Fin 2) → (Fin n → Fin 2) → Set (ℕ → Fin 2 × Fin 2) :=
    fun s e ↦ {ω | (∀ i : Fin (n + 1), (ω i.1).1 = s i) ∧ (∀ i : Fin n, (ω (i.1 + 1)).2 = e i)}
  let T : Finset ((Fin (n + 1) → Fin 2) × (Fin n → Fin 2)) :=
    Finset.univ.filter fun p ↦ p.1 (Fin.last n) = s_last ∧
      stateWeight (fun i : Fin n ↦ p.1 i.succ) = r
  have hevent :
      {ω : ℕ → Fin 2 × Fin 2 |
        (ω n).1 = s_last ∧ stateWeight (fun i : Fin n ↦ (ω (i.1 + 1)).1) = r} =
      ⋃ p ∈ T, C p.1 p.2 := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      Prod.exists, T, C]
    constructor
    · rintro ⟨hlast, hw⟩
      exact ⟨fun i ↦ (ω i.1).1, fun i ↦ (ω (i.1 + 1)).2, ⟨hlast, hw⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    · rintro ⟨s, e, ⟨hs_last, hw⟩, hs, _⟩
      refine ⟨(hs (Fin.last n)).trans hs_last, ?_⟩
      convert hw using 2
      funext i
      exact hs i.succ
  have hdisj :
      Set.PairwiseDisjoint (T : Set ((Fin (n + 1) → Fin 2) × (Fin n → Fin 2))) fun p ↦
        C p.1 p.2 := fun p _ q _ hne ↦ by
    rw [Function.onFun, Set.disjoint_left]
    rintro ω ⟨hs₁, he₁⟩ ⟨hs₂, he₂⟩
    exact hne (Prod.ext (funext fun i ↦ (hs₁ i).symm.trans (hs₂ i))
      (funext fun i ↦ (he₁ i).symm.trans (he₂ i)))
  have hm : ∀ p ∈ T, MeasurableSet (C p.1 p.2) := fun p _ ↦ by
    have hset : C p.1 p.2 =
        (⋂ i : Fin (n + 1), (fun ω : ℕ → Fin 2 × Fin 2 ↦ (ω i.1).1) ⁻¹' {p.1 i}) ∩
          (⋂ i : Fin n, (fun ω : ℕ → Fin 2 × Fin 2 ↦ (ω (i.1 + 1)).2) ⁻¹' {p.2 i}) := by
      ext ω
      simp [C, Set.mem_iInter]
    rw [hset]
    exact MeasurableSet.inter
      (MeasurableSet.iInter fun i ↦
        (measurableSet_singleton (p.1 i)).preimage (measurable_fst.comp (measurable_pi_apply i.1)))
      (MeasurableSet.iInter fun i ↦
        (measurableSet_singleton (p.2 i)).preimage
          (measurable_snd.comp (measurable_pi_apply (i.1 + 1))))
  rw [hevent, Measure.real, measure_biUnion_finset hdisj hm,
    ENNReal.toReal_sum (fun p _ ↦ measure_ne_top _ _)]
  have hsum :
      (∑ p ∈ T, ((ch.processLaw π hπ0 hπ1) (C p.1 p.2)).toReal) =
      ∑ p : (Fin (n + 1) → Fin 2) × (Fin n → Fin 2),
        if p.1 (Fin.last n) = s_last ∧ stateWeight (fun i : Fin n ↦ p.1 i.succ) = r then
          ch.statePathWeight π p.1 * ch.erasureCondWeight p.1 p.2
        else 0 := by
    rw [← Finset.sum_filter]
    exact Finset.sum_congr rfl fun p _ ↦ ch.processLaw_real_state_erasure π hπ0 hπ1 p.1 p.2
  rw [hsum, Fintype.sum_prod_type]
  symm
  rw [stateCountProb]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  split_ifs with hs
  · dsimp only
    rw [← Finset.mul_sum, sum_erasureCondWeight_eq_one, mul_one]
  · simp

/-- Probabilistic identification of `goodBadCountProb ch π n r` with the joint process law. -/
theorem goodBadCountProb_eq_processLaw (ch : GilbertElliottChannel) (π : ℝ)
    (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) (n r : ℕ) :
    goodBadCountProb ch π n r =
      (ch.processLaw π hπ0 hπ1).real
        {ω | (ω n).1 = 0 ∧ stateWeight (fun i : Fin n ↦ (ω (i.1 + 1)).1) = r} :=
  stateCountProb_eq_processLaw ch π hπ0 hπ1 n r 0

/-- Probabilistic identification of `badBadCountProb ch π n r` with the joint process law. -/
theorem badBadCountProb_eq_processLaw (ch : GilbertElliottChannel) (π : ℝ)
    (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) (n r : ℕ) :
    badBadCountProb ch π n r =
      (ch.processLaw π hπ0 hπ1).real
        {ω | (ω n).1 = 1 ∧ stateWeight (fun i : Fin n ↦ (ω (i.1 + 1)).1) = r} :=
  stateCountProb_eq_processLaw ch π hπ0 hπ1 n r 1

end StateCounts

/-! ### 2. Erasure count probabilities and Markov chain identifications -/

section ErasureCounts

/-- Joint probability $g(n, k, \pi)$ of seeing `k` erasures in an `n`-step window and ending in
the good state `0`, given initial good-state probability $\pi$. -/
def goodErasureCountProb (ch : GilbertElliottChannel) (π : ℝ) (n k : ℕ) : ℝ :=
  ∑ e : Fin n → Fin 2, if patternWeight e = k then (ch.stepProd e *ᵥ stateVec π) 0 else 0

/-- Definitional unfolding of `goodErasureCountProb`. -/
lemma goodErasureCountProb_def (ch : GilbertElliottChannel) (π : ℝ) (n k : ℕ) :
    goodErasureCountProb ch π n k =
      ∑ e : Fin n → Fin 2, if patternWeight e = k then (ch.stepProd e *ᵥ stateVec π) 0 else 0 :=
  by rfl

/-- Joint probability $b(n, k, \pi)$ of seeing `k` erasures in an `n`-step window and ending in
the bad state `1`, given initial good-state probability $\pi$. -/
def badErasureCountProb (ch : GilbertElliottChannel) (π : ℝ) (n k : ℕ) : ℝ :=
  ∑ e : Fin n → Fin 2, if patternWeight e = k then (ch.stepProd e *ᵥ stateVec π) 1 else 0

/-- Definitional unfolding of `badErasureCountProb`. -/
lemma badErasureCountProb_def (ch : GilbertElliottChannel) (π : ℝ) (n k : ℕ) :
    badErasureCountProb ch π n k =
      ∑ e : Fin n → Fin 2, if patternWeight e = k then (ch.stepProd e *ᵥ stateVec π) 1 else 0 :=
  by rfl

/-- Stationary probability $P(n, k) = g(n, k, \pi_g) + b(n, k, \pi_g)$ of seeing `k` erasures
in an `n`-step window. -/
def erasureCountProb (ch : GilbertElliottChannel) (n k : ℕ) : ℝ :=
  goodErasureCountProb ch ch.stationaryGoodProb n k +
    badErasureCountProb ch ch.stationaryGoodProb n k

/-- Definitional unfolding of `erasureCountProb`. -/
lemma erasureCountProb_def (ch : GilbertElliottChannel) (n k : ℕ) :
    erasureCountProb ch n k =
      goodErasureCountProb ch ch.stationaryGoodProb n k +
        badErasureCountProb ch ch.stationaryGoodProb n k := by rfl

/-- Identification of `erasureCountProb ch n k` with the probability measure of
`{e | patternWeight e = k}` under `ch.stationaryErasureWindowMeasure hαβ n`. -/
theorem erasureCountProb_eq_measureReal (ch : GilbertElliottChannel)
    (hαβ : 0 < ch.alpha + ch.beta) (n k : ℕ) :
    erasureCountProb ch n k =
      (ch.stationaryErasureWindowMeasure hαβ n).real {e | patternWeight e = k} := by
  rw [GilbertElliottChannel.stationaryErasureWindowMeasure_def,
    ch.erasureWindowMeasure_real_eq_sum ch.stationaryGoodProb
      (ch.stationaryGoodProb_nonneg hαβ) (ch.stationaryGoodProb_le_one hαβ)
      {e | patternWeight e = k},
    erasureCountProb_def, goodErasureCountProb_def, badErasureCountProb_def,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases he : patternWeight e = k
  · simp [Set.indicator_of_mem, he, GilbertElliottChannel.erasurePatternProb_def, dotProduct,
      Fin.sum_univ_two]
  · simp [Set.indicator_of_notMem, he]

private lemma erasureCondWeight_snoc (ch : GilbertElliottChannel) {n : ℕ}
    (s' : Fin (n + 1) → Fin 2) (b : Fin 2) (e : Fin (n + 1) → Fin 2) :
    ch.erasureCondWeight (Fin.snoc s' b : Fin (n + 2) → Fin 2) e =
      ch.erasureCondWeight s' (Fin.init e) *
        (if e (Fin.last n) = 1 then ch.erasureProb b else 1 - ch.erasureProb b) := by
  simp only [GilbertElliottChannel.erasureCondWeight_def, Fin.prod_univ_castSucc,
    Fin.succ_castSucc, Fin.succ_last, Fin.snoc_castSucc, Fin.snoc_last, Fin.init_def]

/-- Expansion of `(ch.stepProd e *ᵥ stateVec π) s_last` as the sum over all state paths ending in
`s_last` of `statePathWeight * erasureCondWeight`. -/
theorem stepProd_mulVec_eq_sum_statePathWeight (ch : GilbertElliottChannel) (π : ℝ) :
    ∀ {n : ℕ} (e : Fin n → Fin 2) (s_last : Fin 2),
      (ch.stepProd e *ᵥ stateVec π) s_last =
        ∑ s : Fin (n + 1) → Fin 2,
          if s (Fin.last n) = s_last then
            ch.statePathWeight π s * ch.erasureCondWeight s e
          else 0
  | 0, e, s_last => by
    simp only [GilbertElliottChannel.stepProd_zero, Matrix.one_mulVec, Fin.last_zero,
      GilbertElliottChannel.statePathWeight_def, GilbertElliottChannel.erasureCondWeight_def,
      Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    rw [Finset.sum_eq_single (fun _ : Fin 1 ↦ s_last)]
    · simp
    · intro s _ hs
      have hs0 : s 0 ≠ s_last := fun h ↦ hs (funext fun i ↦ by rw [Fin.fin_one_eq_zero i, h])
      simp [hs0]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  | n + 1, e, s_last => by
    rw [sum_fin_snoc, Fintype.sum_prod_type]
    have hinner : ∀ s' : Fin (n + 1) → Fin 2,
        (∑ b : Fin 2,
          if (Fin.snoc s' b : Fin (n + 2) → Fin 2) (Fin.last (n + 1)) = s_last then
            ch.statePathWeight π (Fin.snoc s' b : Fin (n + 2) → Fin 2) *
              ch.erasureCondWeight (Fin.snoc s' b : Fin (n + 2) → Fin 2) e
          else 0) =
        ch.stepMatrix (e (Fin.last n)) s_last (s' (Fin.last n)) *
          (ch.statePathWeight π s' * ch.erasureCondWeight s' (Fin.init e)) := fun s' ↦ by
      rw [Fin.sum_univ_two]
      rcases fin2_cases s_last with rfl | rfl <;>
        simp only [Fin.snoc_last, Fin.reduceEq, ↓reduceIte, add_zero, zero_add,
          statePathWeight_snoc, erasureCondWeight_snoc, GilbertElliottChannel.stepMatrix_apply] <;>
        ring
    simp_rw [hinner]
    have hgroup :
        (∑ s' : Fin (n + 1) → Fin 2,
          ch.stepMatrix (e (Fin.last n)) s_last (s' (Fin.last n)) *
            (ch.statePathWeight π s' * ch.erasureCondWeight s' (Fin.init e))) =
        ∑ k : Fin 2,
          ch.stepMatrix (e (Fin.last n)) s_last k *
            (∑ s' : Fin (n + 1) → Fin 2,
              if s' (Fin.last n) = k then
                ch.statePathWeight π s' * ch.erasureCondWeight s' (Fin.init e)
              else 0) := by
      simp only [Finset.mul_sum, mul_ite, mul_zero]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s' _ ↦ ?_
      rw [Finset.sum_ite_eq Finset.univ (s' (Fin.last n))]
      simp
    rw [hgroup, GilbertElliottChannel.stepProd_succ_last, ← Matrix.mulVec_mulVec]
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← stepProd_mulVec_eq_sum_statePathWeight ch π (Fin.init e) k]
    simp [Matrix.mulVec, dotProduct]

private lemma erasureCountProb_state_eq_processLaw (ch : GilbertElliottChannel) (π : ℝ)
    (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) (n k : ℕ) (s_last : Fin 2) :
    (∑ e : Fin n → Fin 2,
        if patternWeight e = k then (ch.stepProd e *ᵥ stateVec π) s_last else 0) =
      (ch.processLaw π hπ0 hπ1).real
        {ω | (ω n).1 = s_last ∧ patternWeight (fun i : Fin n ↦ (ω (i.1 + 1)).2) = k} := by
  let C : (Fin (n + 1) → Fin 2) → (Fin n → Fin 2) → Set (ℕ → Fin 2 × Fin 2) :=
    fun s e ↦ {ω | (∀ i : Fin (n + 1), (ω i.1).1 = s i) ∧ (∀ i : Fin n, (ω (i.1 + 1)).2 = e i)}
  let T : Finset ((Fin (n + 1) → Fin 2) × (Fin n → Fin 2)) :=
    Finset.univ.filter fun p ↦ p.1 (Fin.last n) = s_last ∧ patternWeight p.2 = k
  have hevent :
      {ω : ℕ → Fin 2 × Fin 2 |
        (ω n).1 = s_last ∧ patternWeight (fun i : Fin n ↦ (ω (i.1 + 1)).2) = k} =
      ⋃ p ∈ T, C p.1 p.2 := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      Prod.exists, T, C]
    constructor
    · rintro ⟨hlast, hw⟩
      exact ⟨fun i ↦ (ω i.1).1, fun i ↦ (ω (i.1 + 1)).2, ⟨hlast, hw⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    · rintro ⟨s, e, ⟨hs_last, hw⟩, hs, he⟩
      refine ⟨(hs (Fin.last n)).trans hs_last, ?_⟩
      convert hw using 2
      funext i
      exact he i
  have hdisj :
      Set.PairwiseDisjoint (T : Set ((Fin (n + 1) → Fin 2) × (Fin n → Fin 2))) fun p ↦
        C p.1 p.2 := fun p _ q _ hne ↦ by
    rw [Function.onFun, Set.disjoint_left]
    rintro ω ⟨hs₁, he₁⟩ ⟨hs₂, he₂⟩
    exact hne (Prod.ext (funext fun i ↦ (hs₁ i).symm.trans (hs₂ i))
      (funext fun i ↦ (he₁ i).symm.trans (he₂ i)))
  have hm : ∀ p ∈ T, MeasurableSet (C p.1 p.2) := fun p _ ↦ by
    have hset : C p.1 p.2 =
        (⋂ i : Fin (n + 1), (fun ω : ℕ → Fin 2 × Fin 2 ↦ (ω i.1).1) ⁻¹' {p.1 i}) ∩
          (⋂ i : Fin n, (fun ω : ℕ → Fin 2 × Fin 2 ↦ (ω (i.1 + 1)).2) ⁻¹' {p.2 i}) := by
      ext ω
      simp [C, Set.mem_iInter]
    rw [hset]
    exact MeasurableSet.inter
      (MeasurableSet.iInter fun i ↦
        (measurableSet_singleton (p.1 i)).preimage (measurable_fst.comp (measurable_pi_apply i.1)))
      (MeasurableSet.iInter fun i ↦
        (measurableSet_singleton (p.2 i)).preimage
          (measurable_snd.comp (measurable_pi_apply (i.1 + 1))))
  rw [hevent, Measure.real, measure_biUnion_finset hdisj hm,
    ENNReal.toReal_sum (fun p _ ↦ measure_ne_top _ _)]
  have hsum :
      (∑ p ∈ T, ((ch.processLaw π hπ0 hπ1) (C p.1 p.2)).toReal) =
      ∑ p : (Fin (n + 1) → Fin 2) × (Fin n → Fin 2),
        if p.1 (Fin.last n) = s_last ∧ patternWeight p.2 = k then
          ch.statePathWeight π p.1 * ch.erasureCondWeight p.1 p.2
        else 0 := by
    rw [← Finset.sum_filter]
    exact Finset.sum_congr rfl fun p _ ↦ ch.processLaw_real_state_erasure π hπ0 hπ1 p.1 p.2
  rw [hsum, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases he : patternWeight e = k
  · rw [ite_eq_left_of_eq_true _ _ (eq_true he), stepProd_mulVec_eq_sum_statePathWeight]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp [he]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false he)]
    exact (Finset.sum_eq_zero fun s _ ↦ by simp [he]).symm

/-- Probabilistic identification of `goodErasureCountProb ch π n k` with the joint process law. -/
theorem goodErasureCountProb_eq_processLaw (ch : GilbertElliottChannel) (π : ℝ)
    (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) (n k : ℕ) :
    goodErasureCountProb ch π n k =
      (ch.processLaw π hπ0 hπ1).real
        {ω | (ω n).1 = 0 ∧ patternWeight (fun i : Fin n ↦ (ω (i.1 + 1)).2) = k} :=
  erasureCountProb_state_eq_processLaw ch π hπ0 hπ1 n k 0

/-- Probabilistic identification of `badErasureCountProb ch π n k` with the joint process law. -/
theorem badErasureCountProb_eq_processLaw (ch : GilbertElliottChannel) (π : ℝ)
    (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) (n k : ℕ) :
    badErasureCountProb ch π n k =
      (ch.processLaw π hπ0 hπ1).real
        {ω | (ω n).1 = 1 ∧ patternWeight (fun i : Fin n ↦ (ω (i.1 + 1)).2) = k} :=
  erasureCountProb_state_eq_processLaw ch π hπ0 hπ1 n k 1

end ErasureCounts

end Papers.arxiv_2005_06921
