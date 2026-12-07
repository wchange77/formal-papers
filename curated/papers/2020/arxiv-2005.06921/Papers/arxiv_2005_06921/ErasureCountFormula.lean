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

public import Papers.arxiv_2005_06921.StateCounts
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Ring

/-!
# Gilbert–Elliott Erasure Count Binomial Formula (`arXiv:2005.06921v1`)

Formalization of the closed-form binomial expansion (`\eqref{eq:gbnk}`) in Section 3.1
(`sec:comp_prob`, lines 297–306) of Myna Vajha, Vinayak Ramkumar, Mayank Jhamtani, and
P. Vijay Kumar, *On the Performance Analysis of Streaming Codes over the Gilbert-Elliott
Channel* (`arXiv:2005.06921v1`, `GE_rev_v11_full.tex`):

- `goodErasureCountProb_eq_sum`: closed-form binomial sum for $g(n, k, \pi)$ in terms of
  `goodBadCountProb` ($g_B(n, r, \pi)$).
- `badErasureCountProb_eq_sum`: closed-form binomial sum for $b(n, k, \pi)$ in terms of
  `badBadCountProb` ($b_B(n, r, \pi)$).
- `erasureCountProb_eq_sum`: closed-form binomial sum for the stationary probability $P(n, k)$
  in terms of `goodBadCountProb` and `badBadCountProb`.

## Source correspondence

In `GE_rev_v11_full.tex` (Section 3.1, lines 297–306):
- `\eqref{eq:gbnk}`: `goodErasureCountProb_eq_sum`, `badErasureCountProb_eq_sum`, and
  `erasureCountProb_eq_sum`.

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

private def stateCountProb (ch : GilbertElliottChannel) (π : ℝ) (n r : ℕ)
    (s_last : Fin 2) : ℝ :=
  ∑ s : Fin (n + 1) → Fin 2,
    if s (Fin.last n) = s_last ∧ stateWeight (fun i : Fin n ↦ s i.succ) = r then
      ch.statePathWeight π s
    else 0

private lemma stateCountProb_zero_eq (ch : GilbertElliottChannel) (π : ℝ) (n r : ℕ) :
    stateCountProb ch π n r 0 = goodBadCountProb ch π n r :=
  (goodBadCountProb_def ch π n r).symm

private lemma stateCountProb_one_eq (ch : GilbertElliottChannel) (π : ℝ) (n r : ℕ) :
    stateCountProb ch π n r 1 = badBadCountProb ch π n r :=
  (badBadCountProb_def ch π n r).symm

private lemma finset_prod_ite_eq {α : Type*} (A S : Finset α) [DecidableEq α] (p : ℝ) :
    (∏ i ∈ A, if i ∈ S then p else 1 - p) = p ^ (A ∩ S).card * (1 - p) ^ (A \ S).card := by
  rw [← Finset.prod_sdiff (Finset.inter_subset_left : A ∩ S ⊆ A)]
  have hset : A \ (A ∩ S) = A \ S := by
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    tauto
  rw [hset,
    Finset.prod_congr rfl fun i hi ↦ ite_eq_right_iff.mpr fun h ↦
      absurd h (Finset.mem_sdiff.mp hi).2,
    Finset.prod_congr rfl fun i hi ↦ ite_eq_left_iff.mpr fun h ↦
      absurd (Finset.mem_inter.mp hi).2 h,
    Finset.prod_const, Finset.prod_const, mul_comm]

private lemma sum_erasureCondWeight_patternWeight_eq (ch : GilbertElliottChannel) {n : ℕ}
    (s : Fin (n + 1) → Fin 2) (k : ℕ) :
    (∑ e : Fin n → Fin 2, if patternWeight e = k then ch.erasureCondWeight s e else 0) =
      ∑ b ∈ Finset.Icc (k + stateWeight (fun i : Fin n ↦ s i.succ) - n)
          (min (stateWeight (fun i : Fin n ↦ s i.succ)) k),
        ((stateWeight (fun i : Fin n ↦ s i.succ)).choose b : ℝ) *
          ((n - stateWeight (fun i : Fin n ↦ s i.succ)).choose (k - b) : ℝ) *
          (1 - ch.eps0) ^ (n + b - k - stateWeight (fun i : Fin n ↦ s i.succ)) *
          ch.eps0 ^ (k - b) *
          (1 - ch.eps1) ^ (stateWeight (fun i : Fin n ↦ s i.succ) - b) *
          ch.eps1 ^ b := by
  let s' : Fin n → Fin 2 := fun i ↦ s i.succ
  let r : ℕ := stateWeight s'
  have hrn : r ≤ n := stateWeight_le s'
  let B : Finset (Fin n) := Finset.univ.filter fun i ↦ s' i = 1
  let G : Finset (Fin n) := Finset.univ.filter fun i ↦ s' i = 0
  have hdisj : Disjoint B G := Finset.disjoint_left.mpr fun i hiB hiG ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, B, G] at hiB hiG
    rw [hiB] at hiG
    exact absurd hiG (by decide)
  have hunion : B ∪ G = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, B, G]
    rcases fin2_cases (s' i) with h | h <;> simp [h]
  have hBcard : B.card = r := (stateWeight_def s').symm
  have hGcard : G.card = n - r := by
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin, hBcard] at hsum
    omega
  have hpart_S : ∀ S : Finset (Fin n),
      Disjoint (B ∩ S) (G ∩ S) ∧ (B ∩ S) ∪ (G ∩ S) = S := fun S ↦ by
    refine ⟨hdisj.mono Finset.inter_subset_left Finset.inter_subset_left, ?_⟩
    ext i
    have hiBG : i ∈ B ∨ i ∈ G := Finset.mem_union.mp (hunion ▸ Finset.mem_univ i)
    simp only [Finset.mem_union, Finset.mem_inter]
    tauto
  let toSet : (Fin n → Fin 2) → Finset (Fin n) := fun e ↦ Finset.univ.filter fun i ↦ e i = 1
  let toWord : Finset (Fin n) → (Fin n → Fin 2) := fun S i ↦ if i ∈ S then 1 else 0
  have htoSet_bij :
      (∑ e : Fin n → Fin 2, if patternWeight e = k then ch.erasureCondWeight s e else 0) =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        ∏ i : Fin n, if i ∈ S then ch.erasureProb (s' i) else 1 - ch.erasureProb (s' i) := by
    have h1 :
        (∑ e : Fin n → Fin 2, if patternWeight e = k then ch.erasureCondWeight s e else 0) =
        ∑ S : Finset (Fin n),
          if S.card = k then
            ∏ i : Fin n, if i ∈ S then ch.erasureProb (s' i) else 1 - ch.erasureProb (s' i)
          else 0 := by
      refine Fintype.sum_bijective toSet
        ⟨fun e₁ e₂ h ↦ ?_, fun S ↦ ⟨toWord S, ?_⟩⟩ _ _ fun e ↦ ?_
      · ext i
        have hi : i ∈ toSet e₁ ↔ i ∈ toSet e₂ := by rw [h]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, toSet] at hi
        rcases fin2_cases (e₁ i) with h1 | h1 <;>
          rcases fin2_cases (e₂ i) with h2 | h2 <;> simp_all
      · ext i
        simp [toSet, toWord]
      · rw [patternWeight_eq_stateWeight e, stateWeight_def e]
        split_ifs with hc
        · rw [GilbertElliottChannel.erasureCondWeight_def]
          exact Finset.prod_congr rfl fun i _ ↦ by simp [toSet, s']
        · rfl
    rw [h1, ← Finset.sum_filter]
    congr 1
    ext S
    simp
  rw [htoSet_bij]
  have hprod_S : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      (∏ i : Fin n, if i ∈ S then ch.erasureProb (s' i) else 1 - ch.erasureProb (s' i)) =
        (1 - ch.eps0) ^ (n + (B ∩ S).card - k - r) * ch.eps0 ^ (k - (B ∩ S).card) *
          (1 - ch.eps1) ^ (r - (B ∩ S).card) * ch.eps1 ^ (B ∩ S).card := by
    intro S hS
    have hSk : S.card = k := (Finset.mem_powersetCard.mp hS).2
    have hsplit :
        (∏ i : Fin n, if i ∈ S then ch.erasureProb (s' i) else 1 - ch.erasureProb (s' i)) =
          (∏ i ∈ B, if i ∈ S then ch.eps1 else 1 - ch.eps1) *
            (∏ i ∈ G, if i ∈ S then ch.eps0 else 1 - ch.eps0) := by
      rw [← hunion, Finset.prod_union hdisj]
      congr 1
      · exact Finset.prod_congr rfl fun i hi ↦ by
          rw [(Finset.mem_filter.mp hi).2, GilbertElliottChannel.erasureProb_one]
      · exact Finset.prod_congr rfl fun i hi ↦ by
          rw [(Finset.mem_filter.mp hi).2, GilbertElliottChannel.erasureProb_zero]
    have hSsum : (B ∩ S).card + (G ∩ S).card = k := by
      rw [← Finset.card_union_of_disjoint (hpart_S S).1, (hpart_S S).2, hSk]
    have hBsum : (B ∩ S).card + (B \ S).card = r :=
      hBcard ▸ Finset.card_inter_add_card_sdiff B S
    have hGsum : (G ∩ S).card + (G \ S).card = n - r :=
      hGcard ▸ Finset.card_inter_add_card_sdiff G S
    have hGs : (G ∩ S).card = k - (B ∩ S).card := by omega
    have hBs : (B \ S).card = r - (B ∩ S).card := by omega
    have hGdiff : (G \ S).card = n + (B ∩ S).card - k - r := by omega
    rw [hsplit, finset_prod_ite_eq B S ch.eps1, finset_prod_ite_eq G S ch.eps0,
      hGs, hBs, hGdiff]
    ring
  rw [Finset.sum_congr rfl hprod_S]
  have hmaps : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      (B ∩ S).card ∈ Finset.Icc (k + r - n) (min r k) := fun S hS ↦ by
    have hSk : S.card = k := (Finset.mem_powersetCard.mp hS).2
    have h1 : (B ∩ S).card ≤ r := hBcard ▸ Finset.card_le_card Finset.inter_subset_left
    have h2 : (B ∩ S).card ≤ k := hSk ▸ Finset.card_le_card Finset.inter_subset_right
    have hSsum : (B ∩ S).card + (G ∩ S).card = k := by
      rw [← Finset.card_union_of_disjoint (hpart_S S).1, (hpart_S S).2, hSk]
    have h3 : (G ∩ S).card ≤ n - r := hGcard ▸ Finset.card_le_card Finset.inter_subset_left
    rw [Finset.mem_Icc]
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  rw [Finset.mem_Icc] at hb
  have hconst :
      (∑ S ∈ ((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun S ↦ (B ∩ S).card = b),
        (1 - ch.eps0) ^ (n + (B ∩ S).card - k - r) * ch.eps0 ^ (k - (B ∩ S).card) *
          (1 - ch.eps1) ^ (r - (B ∩ S).card) * ch.eps1 ^ (B ∩ S).card) =
      (((Finset.univ : Finset (Fin n)).powersetCard k).filter
        (fun S ↦ (B ∩ S).card = b)).card •
        ((1 - ch.eps0) ^ (n + b - k - r) * ch.eps0 ^ (k - b) *
          (1 - ch.eps1) ^ (r - b) * ch.eps1 ^ b) := by
    rw [← Finset.sum_const]
    exact Finset.sum_congr rfl fun S hS ↦ by rw [(Finset.mem_filter.mp hS).2]
  have hfib_card :
      (((Finset.univ : Finset (Fin n)).powersetCard k).filter
        (fun S ↦ (B ∩ S).card = b)).card =
      r.choose b * (n - r).choose (k - b) := by
    have hcard_eq :
        (((Finset.univ : Finset (Fin n)).powersetCard k).filter
          (fun S ↦ (B ∩ S).card = b)).card =
        ((B.powersetCard b) ×ˢ (G.powersetCard (k - b))).card := by
      refine Finset.card_bij (fun S _ ↦ (B ∩ S, G ∩ S)) (fun S hS ↦ ?_)
        (fun S₁ _ S₂ _ h ↦ ?_) (fun p hp ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS
        rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard]
        have hsum : (B ∩ S).card + (G ∩ S).card = k := by
          rw [← Finset.card_union_of_disjoint (hpart_S S).1, (hpart_S S).2, hS.1]
        have hbS : (B ∩ S).card = b := hS.2
        have hGS : (G ∩ S).card = k - b := by omega
        exact ⟨⟨Finset.inter_subset_left, hbS⟩, ⟨Finset.inter_subset_left, hGS⟩⟩
      · have hB : B ∩ S₁ = B ∩ S₂ := congrArg Prod.fst h
        have hG : G ∩ S₁ = G ∩ S₂ := congrArg Prod.snd h
        rw [← (hpart_S S₁).2, ← (hpart_S S₂).2, hB, hG]
      · rcases p with ⟨S₁, S₂⟩
        rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard] at hp
        have hBint : B ∩ (S₁ ∪ S₂) = S₁ := by
          ext i
          have hiG : i ∈ B → i ∉ S₂ := fun hiB hiS₂ ↦
            Finset.disjoint_left.mp hdisj hiB (hp.2.1 hiS₂)
          simp only [Finset.mem_inter, Finset.mem_union]
          exact ⟨fun ⟨hiB, h12⟩ ↦ h12.elim id (fun h2 ↦ absurd h2 (hiG hiB)),
            fun h1 ↦ ⟨hp.1.1 h1, Or.inl h1⟩⟩
        have hGint : G ∩ (S₁ ∪ S₂) = S₂ := by
          ext i
          have hiB : i ∈ G → i ∉ S₁ := fun hiG hiS₁ ↦
            Finset.disjoint_right.mp hdisj hiG (hp.1.1 hiS₁)
          simp only [Finset.mem_inter, Finset.mem_union]
          exact ⟨fun ⟨hiG, h12⟩ ↦ h12.elim (fun h1 ↦ absurd h1 (hiB hiG)) id,
            fun h2 ↦ ⟨hp.2.1 h2, Or.inr h2⟩⟩
        refine ⟨S₁ ∪ S₂, ?_, Prod.ext hBint hGint⟩
        rw [Finset.mem_filter, Finset.mem_powersetCard]
        have hcard : (S₁ ∪ S₂).card = k := by
          rw [Finset.card_union_of_disjoint (hdisj.mono hp.1.1 hp.2.1), hp.1.2, hp.2.2]
          omega
        exact ⟨⟨Finset.subset_univ _, hcard⟩, by rw [hBint]; exact hp.1.2⟩
    rw [hcard_eq, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
      hBcard, hGcard]
  rw [hconst, hfib_card, nsmul_eq_mul, Nat.cast_mul]
  ring

private lemma erasureCountProb_eq_sum_stateCount (ch : GilbertElliottChannel) (π : ℝ) (n k : ℕ)
    (s_last : Fin 2) :
    (∑ e : Fin n → Fin 2, if patternWeight e = k then (ch.stepProd e *ᵥ stateVec π) s_last
      else 0) =
      ∑ r ∈ Finset.Icc 0 n,
        ∑ b ∈ Finset.Icc (k + r - n) (min r k),
          (r.choose b : ℝ) * ((n - r).choose (k - b) : ℝ) *
            (1 - ch.eps0) ^ (n + b - k - r) * ch.eps0 ^ (k - b) *
            (1 - ch.eps1) ^ (r - b) * ch.eps1 ^ b *
            stateCountProb ch π n r s_last := by
  have h1 :
      (∑ e : Fin n → Fin 2, if patternWeight e = k then (ch.stepProd e *ᵥ stateVec π) s_last
        else 0) =
      ∑ s : Fin (n + 1) → Fin 2,
        if s (Fin.last n) = s_last then
          ch.statePathWeight π s *
            ∑ e : Fin n → Fin 2, if patternWeight e = k then ch.erasureCondWeight s e else 0
        else 0 := by
    simp_rw [stepProd_mulVec_eq_sum_statePathWeight]
    have hpush : ∀ e : Fin n → Fin 2,
        (if patternWeight e = k then
          ∑ s : Fin (n + 1) → Fin 2,
            if s (Fin.last n) = s_last then ch.statePathWeight π s * ch.erasureCondWeight s e
            else 0
         else 0) =
        ∑ s : Fin (n + 1) → Fin 2,
          if s (Fin.last n) = s_last then
            ch.statePathWeight π s * if patternWeight e = k then ch.erasureCondWeight s e else 0
          else 0 := fun e ↦ by split_ifs <;> simp
    simp_rw [hpush]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ ↦ by split_ifs <;> simp [Finset.mul_sum]
  rw [h1]
  have hmaps : ∀ s ∈ (Finset.univ : Finset (Fin (n + 1) → Fin 2)),
      stateWeight (fun i : Fin n ↦ s i.succ) ∈ Finset.Icc 0 n := fun s _ ↦
    Finset.mem_Icc.mpr ⟨Nat.zero_le _, stateWeight_le _⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hinner :
      (∑ s ∈ (Finset.univ : Finset (Fin (n + 1) → Fin 2)).filter
          (fun s ↦ stateWeight (fun i : Fin n ↦ s i.succ) = r),
        if s (Fin.last n) = s_last then
          ch.statePathWeight π s *
            ∑ e : Fin n → Fin 2, if patternWeight e = k then ch.erasureCondWeight s e else 0
        else 0) =
      (∑ b ∈ Finset.Icc (k + r - n) (min r k),
        (r.choose b : ℝ) * ((n - r).choose (k - b) : ℝ) *
          (1 - ch.eps0) ^ (n + b - k - r) * ch.eps0 ^ (k - b) *
          (1 - ch.eps1) ^ (r - b) * ch.eps1 ^ b) *
        stateCountProb ch π n r s_last := by
    rw [stateCountProb, Finset.mul_sum]
    have hfib_eq :
        (∑ s ∈ (Finset.univ : Finset (Fin (n + 1) → Fin 2)).filter
            (fun s ↦ stateWeight (fun i : Fin n ↦ s i.succ) = r),
          if s (Fin.last n) = s_last then
            ch.statePathWeight π s *
              ∑ e : Fin n → Fin 2, if patternWeight e = k then ch.erasureCondWeight s e else 0
          else 0) =
        ∑ s : Fin (n + 1) → Fin 2,
          if stateWeight (fun i : Fin n ↦ s i.succ) = r then
            if s (Fin.last n) = s_last then
              ch.statePathWeight π s *
                ∑ b ∈ Finset.Icc (k + r - n) (min r k),
                  (r.choose b : ℝ) * ((n - r).choose (k - b) : ℝ) *
                    (1 - ch.eps0) ^ (n + b - k - r) * ch.eps0 ^ (k - b) *
                    (1 - ch.eps1) ^ (r - b) * ch.eps1 ^ b
            else 0
          else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      split_ifs with hr hsl
      · rw [sum_erasureCondWeight_patternWeight_eq, hr]
      · rfl
      · rfl
    rw [hfib_eq]
    exact Finset.sum_congr rfl fun s _ ↦ by split_ifs with h1 h2 <;> simp_all [mul_comm]
  rw [hinner, Finset.sum_mul]

section BinomialFormula

/-- Closed-form binomial expansion (`\eqref{eq:gbnk}`) for `goodErasureCountProb` in terms of
`goodBadCountProb`. -/
theorem goodErasureCountProb_eq_sum (ch : GilbertElliottChannel) (π : ℝ) (n k : ℕ) :
    goodErasureCountProb ch π n k =
      ∑ r ∈ Finset.Icc 0 n,
        ∑ b ∈ Finset.Icc (k + r - n) (min r k),
          (r.choose b : ℝ) * ((n - r).choose (k - b) : ℝ) *
            (1 - ch.eps0) ^ (n + b - k - r) * ch.eps0 ^ (k - b) *
            (1 - ch.eps1) ^ (r - b) * ch.eps1 ^ b *
            goodBadCountProb ch π n r := by
  rw [goodErasureCountProb_def, erasureCountProb_eq_sum_stateCount]
  simp_rw [stateCountProb_zero_eq]

/-- Closed-form binomial expansion (`\eqref{eq:gbnk}`) for `badErasureCountProb` in terms of
`badBadCountProb`. -/
theorem badErasureCountProb_eq_sum (ch : GilbertElliottChannel) (π : ℝ) (n k : ℕ) :
    badErasureCountProb ch π n k =
      ∑ r ∈ Finset.Icc 0 n,
        ∑ b ∈ Finset.Icc (k + r - n) (min r k),
          (r.choose b : ℝ) * ((n - r).choose (k - b) : ℝ) *
            (1 - ch.eps0) ^ (n + b - k - r) * ch.eps0 ^ (k - b) *
            (1 - ch.eps1) ^ (r - b) * ch.eps1 ^ b *
            badBadCountProb ch π n r := by
  rw [badErasureCountProb_def, erasureCountProb_eq_sum_stateCount]
  simp_rw [stateCountProb_one_eq]

/-- Closed-form binomial expansion (`\eqref{eq:gbnk}`) for stationary `erasureCountProb` in terms
of `goodBadCountProb` and `badBadCountProb`. -/
theorem erasureCountProb_eq_sum (ch : GilbertElliottChannel) (n k : ℕ) :
    erasureCountProb ch n k =
      ∑ r ∈ Finset.Icc 0 n,
        ∑ b ∈ Finset.Icc (k + r - n) (min r k),
          (r.choose b : ℝ) * ((n - r).choose (k - b) : ℝ) *
            (1 - ch.eps0) ^ (n + b - k - r) * ch.eps0 ^ (k - b) *
            (1 - ch.eps1) ^ (r - b) * ch.eps1 ^ b *
            (goodBadCountProb ch ch.stationaryGoodProb n r +
              badBadCountProb ch ch.stationaryGoodProb n r) := by
  rw [erasureCountProb_def, goodErasureCountProb_eq_sum, badErasureCountProb_eq_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  ring

end BinomialFormula

end Papers.arxiv_2005_06921
