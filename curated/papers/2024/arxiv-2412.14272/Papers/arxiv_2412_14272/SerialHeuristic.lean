module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikos G. Evgenidis, Nikos A. Mitsiou,
   Sotiris A. Tegos, Panagiotis D. Diamantoulakis, George K. Karagiannidis, "Split Learning in
   Computer Vision for Semantic Segmentation Delay Minimization", arXiv:2412.14272 (v1),
   https://arxiv.org/abs/2412.14272. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_14272.BrokenQueue

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algorithm 1 Inner/Outer Loops and Quadratic Termination (`arXiv:2412.14272`)

Formalization of Algorithm 1, quadratic inner-loop step bounds,
termination, the full alternating-optimization outer loop keeping the best policy across `iters`
iterations, and per-device slicing evaluation counts (`Section IV-C`, `Table III`) from Nikos G.
Evgenidis, Nikos A. Mitsiou, Sotiris A. Tegos, Panagiotis D. Diamantoulakis, and George K.
Karagiannidis, *"Split Learning in Computer Vision for Semantic Segmentation Delay Minimization"*
(`arXiv:2412.14272v1`).

## Main declarations

- **Inner-Loop Termination & Quadratic Complexity (`Algorithm 1`, lines 5–10; `Section IV-C`)**:
  `secondSmallest`, `HeurSteps`, `heurSteps_trans`, `heurStep_secondSmallest_lex_lt`,
  `heurSteps_le_bound`, and `heurSteps_terminates`.
- **Full Outer Loop & Slicing Search (`\label{alg:heuristicAlgo}`, lines 1–13; `Table III`)**:
  `equalBandwidth`, `IsAlg1OuterStep`, `alg1OuterStep`, `alg1OuterStep_spec`, `exists_alg1Run`,
  and `perDeviceCutSelection_eval_count`.
-/

public section

namespace Papers.arxiv_2412_14272

open Set Real

/-! ### Second-Smallest Break Potential, `HeurSteps`, and Quadratic Termination -/

section InnerLoop

/-- Second-smallest element of a finite set `S ⊆ Fin K` of cardinality `≥ 2`. -/
def secondSmallest {K : ℕ} (S : Finset (Fin K)) (hcard : 2 ≤ S.card) : Fin K :=
  (S.erase (S.min' (Finset.card_pos.mp (by omega)))).min'
    (Finset.card_pos.mp (by rw [Finset.card_erase_of_mem (Finset.min'_mem _ _)]; omega))

lemma secondSmallest_def {K : ℕ} (S : Finset (Fin K)) (hcard : 2 ≤ S.card) :
    secondSmallest S hcard = (S.erase (S.min' (Finset.card_pos.mp (by omega)))).min'
      (Finset.card_pos.mp (by rw [Finset.card_erase_of_mem (Finset.min'_mem _ _)]; omega)) := by
  rfl

lemma min_lt_secondSmallest {K : ℕ} {S : Finset (Fin K)} (hcard : 2 ≤ S.card) :
    S.min' (Finset.card_pos.mp (by omega)) < secondSmallest S hcard := by
  rw [secondSmallest_def]
  have hm := Finset.min'_mem (S.erase (S.min' (Finset.card_pos.mp (by omega))))
    (Finset.card_pos.mp (by rw [Finset.card_erase_of_mem (Finset.min'_mem _ _)]; omega))
  exact lt_of_le_of_ne (Finset.min'_le _ _ (Finset.mem_of_mem_erase hm))
    (Finset.ne_of_mem_erase hm).symm

lemma secondSmallest_mem {K : ℕ} {S : Finset (Fin K)} (hcard : 2 ≤ S.card) :
    secondSmallest S hcard ∈ S := by
  rw [secondSmallest_def]; exact Finset.mem_of_mem_erase (Finset.min'_mem _ _)

lemma secondSmallest_le_of_gt_min {K : ℕ} {S : Finset (Fin K)} (hcard : 2 ≤ S.card)
    {x : Fin K} (hx : x ∈ S) (hgt : S.min' (Finset.card_pos.mp (by omega)) < x) :
    secondSmallest S hcard ≤ x := by
  rw [secondSmallest_def]; exact Finset.min'_le _ x (Finset.mem_erase.mpr ⟨hgt.ne', hx⟩)

/-- Multi-step execution of Algorithm 1's inner `while` loop. -/
inductive HeurSteps {n L : ℕ} (devices : Fin (n + 1) → EdgeDevice L)
    (cut : Fin (n + 1) → Fin L) (fMax : ℝ) (threshold : ℕ) :
    ℕ → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) → Prop
  | refl (B : Fin (n + 1) → ℝ) : HeurSteps devices cut fMax threshold 0 B B
  | step {s : ℕ} {B₁ B₂ B₃ : Fin (n + 1) → ℝ}
      (h₁ : HeurStep devices cut fMax threshold B₁ B₂)
      (h₂ : HeurSteps devices cut fMax threshold s B₂ B₃) :
      HeurSteps devices cut fMax threshold (s + 1) B₁ B₃

lemma heurSteps_trans {n L : ℕ} {devices : Fin (n + 1) → EdgeDevice L}
    {cut : Fin (n + 1) → Fin L} {fMax : ℝ} {threshold s₁ s₂ : ℕ} {B₁ B₂ B₃ : Fin (n + 1) → ℝ}
    (h₁ : HeurSteps devices cut fMax threshold s₁ B₁ B₂)
    (h₂ : HeurSteps devices cut fMax threshold s₂ B₂ B₃) :
    HeurSteps devices cut fMax threshold (s₁ + s₂) B₁ B₃ := by
  induction h₁ with
  | refl _ => simpa using h₂
  | step hs _ ih => rw [Nat.succ_add]; exact .step hs (ih h₂)

/-- Strict lexicographic progress of `(secondSmallest, min')` across every `HeurStep` whose
resulting break set still has cardinality `≥ 2`. -/
theorem heurStep_secondSmallest_lex_lt {n L : ℕ} {devices : Fin (n + 1) → EdgeDevice L}
    {cut : Fin (n + 1) → Fin L} {fMax : ℝ} {threshold : ℕ} {B B' : Fin (n + 1) → ℝ}
    (h : HeurStep devices cut fMax threshold B B')
    (hcard' : 2 ≤ (breakSet (fun k ↦ localTxDelay (devices k) (cut k) (B' k))
      (fun k ↦ serverWorkload (devices k) (cut k)) fMax).card) :
    let ℳ := breakSet (fun k ↦ localTxDelay (devices k) (cut k) (B k))
      (fun k ↦ serverWorkload (devices k) (cut k)) fMax
    let ℳ' := breakSet (fun k ↦ localTxDelay (devices k) (cut k) (B' k))
      (fun k ↦ serverWorkload (devices k) (cut k)) fMax
    have hcard : 2 ≤ ℳ.card := by
      have h' := h; rw [heurStep_def] at h'; rcases h' with ⟨_, h1, h2, _⟩; dsimp only [ℳ]; omega
    secondSmallest ℳ hcard < secondSmallest ℳ' hcard' ∨
      (secondSmallest ℳ' hcard' = secondSmallest ℳ hcard ∧
        (ℳ'.min' (Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_two hcard'))).val + 1 =
        (ℳ.min' (Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_two hcard))).val) := by
  intro ℳ ℳ' hcard
  have hprop := heurStep_pos_sum_delay h
  rw [heurStep_def] at h
  rcases h with ⟨hB, _, _, hne, p, hp, hBp, hCp, _, hBother⟩
  let mMin := ℳ.min' hne
  let mMax := ℳ.max' hne
  have hinv := reallocated_serialCompletion_invariants
    (C := fun k ↦ localTxDelay (devices k) (cut k) (B k))
    (C' := fun k ↦ localTxDelay (devices k) (cut k) (B' k))
    hne rfl rfl hcard hp hCp
    (antitoneOn_localTxDelay (devices mMax) (cut mMax) (hB mMax) (hprop.1 mMax)
      (by linarith [hBp.2]))
    (fun k h1 h2 ↦ congrArg (localTxDelay (devices k) (cut k)) (hBother k h1 h2))
  have hno_lt_p : ∀ x ∈ ℳ', p ≤ x := fun x hx ↦ not_lt.mp fun hxp ↦ (hinv.1 x hxp).2 hx
  have hno_mid : ∀ x ∈ ℳ', mMin ≤ x → secondSmallest ℳ hcard ≤ x := fun x hx hmx ↦ by
    have hlt_x : mMin < x :=
      lt_of_le_of_ne hmx fun h ↦ hinv.2.2.1.2.1 (by dsimp [mMin] at h; exact h ▸ hx)
    rcases lt_or_ge x mMax with hxmax | hmax_le
    · exact secondSmallest_le_of_gt_min hcard ((hinv.2.2.1.2.2 x hlt_x hxmax).mp hx) hlt_x
    · exact (Finset.le_max' ℳ _ (secondSmallest_mem hcard)).trans hmax_le
  have hne' : ℳ'.Nonempty := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_two hcard')
  by_cases hp0 : p.val = 0
  · left
    have hp_not : p ∉ ℳ' := fun hp' ↦ (hinv.2.1.2.mp hp').ne' hp0
    have hmin_ge : secondSmallest ℳ hcard ≤ ℳ'.min' hne' :=
      Finset.le_min' _ _ _ fun x hx ↦ by
        have hpx : p.val < x.val :=
          Fin.lt_def.mp (lt_of_le_of_ne (hno_lt_p x hx) fun h ↦ hp_not (h ▸ hx))
        exact hno_mid x hx (Fin.le_def.mpr (by dsimp [mMin, ℳ] at hp ⊢; omega))
    exact lt_of_le_of_lt hmin_ge (min_lt_secondSmallest hcard')
  · have hmin' : ℳ'.min' hne' = p :=
      le_antisymm (Finset.min'_le _ p (hinv.2.1.2.mpr (Nat.pos_of_ne_zero hp0)))
        (Finset.le_min' _ _ _ hno_lt_p)
    have hs'_gt_p := Fin.lt_def.mp (hmin' ▸ min_lt_secondSmallest hcard')
    rcases (hno_mid _ (secondSmallest_mem hcard')
      (Fin.le_def.mpr (by dsimp [mMin, ℳ] at hp ⊢; omega))).lt_or_eq with hlt | heq
    · exact Or.inl hlt
    · right; refine ⟨heq.symm, ?_⟩; rw [hmin']; exact hp

private def breakPotential {K : ℕ} (upper : ℕ) (S : Finset (Fin K)) (hcard : 2 ≤ S.card) : ℕ :=
  (S.min' (Finset.card_pos.mp (by omega))).val - 1 +
    ∑ j ∈ Finset.Ico ((secondSmallest S hcard).val + 1) upper, (j - 1)

private lemma breakPotential_strict_dec {n : ℕ} {S S' : Finset (Fin (n + 1))} {upper : ℕ}
    (hcard : 2 ≤ S.card) (hcard' : 2 ≤ S'.card)
    (hsup : (secondSmallest S' hcard').val < upper)
    (hlex : secondSmallest S hcard < secondSmallest S' hcard' ∨
      (secondSmallest S' hcard' = secondSmallest S hcard ∧
        (S'.min' (Finset.card_pos.mp (by omega))).val + 1 =
          (S.min' (Finset.card_pos.mp (by omega))).val))
    (hm_pos : ∀ x ∈ S, 0 < x.val) (hm'_pos : ∀ x ∈ S', 0 < x.val) :
    breakPotential upper S' hcard' < breakPotential upper S hcard := by
  have hm1 := hm_pos _ (Finset.min'_mem _ (Finset.card_pos.mp (by omega)))
  have hm'1 := hm'_pos _ (Finset.min'_mem _ (Finset.card_pos.mp (by omega)))
  have hm'_lt_s' := Fin.lt_def.mp (min_lt_secondSmallest hcard')
  dsimp only [breakPotential]
  rcases hlex with hlt | ⟨heq, hm_eq⟩
  · have hs_lt := Fin.lt_def.mp hlt
    have hsub : Finset.Ico ((secondSmallest S' hcard').val + 1) upper ⊆
        (Finset.Ico ((secondSmallest S hcard).val + 1) upper).erase
          (secondSmallest S' hcard').val := fun x hx ↦ by
      rw [Finset.mem_Ico] at hx
      exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_Ico.mpr ⟨by omega, hx.2⟩⟩
    have herase := Finset.add_sum_erase (Finset.Ico ((secondSmallest S hcard).val + 1) upper)
      (fun j ↦ j - 1) (Finset.mem_Ico.mpr ⟨by omega, hsup⟩)
    have hle := Finset.sum_le_sum_of_subset (f := fun j ↦ j - 1) hsub
    omega
  · rw [congrArg Fin.val heq]; omega

private lemma two_mul_sum_Ico_pred :
    ∀ u : ℕ, 2 * ∑ j ∈ Finset.Ico 1 u, (j - 1) = (u - 1) * (u - 2)
  | 0 => by simp
  | 1 => by simp
  | u + 2 => by
    rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ u + 1), mul_add, two_mul_sum_Ico_pred (u + 1)]
    rcases u with _ | k
    · simp
    · have : k + 1 + 2 - 1 = k + 2 := by omega
      have : k + 1 + 2 - 2 = k + 1 := by omega
      have : k + 1 + 1 - 1 = k + 1 := by omega
      have : k + 1 + 1 - 2 = k := by omega
      simp only [*]; ring

private lemma breakPotential_le_bound {n : ℕ} (upper : ℕ) (S : Finset (Fin (n + 1)))
    (hcard : 2 ≤ S.card) (hsup : (secondSmallest S hcard).val < upper)
    (hpos : ∀ x ∈ S, 0 < x.val) :
    breakPotential upper S hcard + 1 ≤ (upper - 1) * (upper - 2) / 2 := by
  have hm1 := hpos _ (Finset.min'_mem _ (Finset.card_pos.mp (by omega)))
  have hm_lt_s := Fin.lt_def.mp (min_lt_secondSmallest hcard)
  have hsub : Finset.Ico ((secondSmallest S hcard).val + 1) upper ⊆
       (Finset.Ico 1 upper).erase (secondSmallest S hcard).val := fun x hx ↦ by
    rw [Finset.mem_Ico] at hx
    exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_Ico.mpr ⟨by omega, hx.2⟩⟩
  have herase := Finset.add_sum_erase (Finset.Ico 1 upper) (fun j ↦ j - 1)
    (Finset.mem_Ico.mpr ⟨by omega, hsup⟩)
  have hle := Finset.sum_le_sum_of_subset (f := fun j ↦ j - 1) hsub
  have hsum : ∑ j ∈ Finset.Ico 1 upper, (j - 1) = (upper - 1) * (upper - 2) / 2 := by
    rw [← two_mul_sum_Ico_pred, Nat.mul_div_right _ (by omega)]
  dsimp only [breakPotential]; omega

private lemma secondSmallest_lt_of_card_ge_three {K : ℕ} {S : Finset (Fin K)} (h3 : 3 ≤ S.card) :
    let h2 : 2 ≤ S.card := by omega
    (secondSmallest S h2).val < K - 1 := by
  intro h2
  let m := S.min' (Finset.card_pos.mp (by omega))
  let s := secondSmallest S h2
  have hs_mem : s ∈ S.erase m := by
    dsimp only [s, m]; rw [secondSmallest_def]; exact Finset.min'_mem _ _
  have hm_mem : m ∈ S := Finset.min'_mem _ _
  have hne_sub : ((S.erase m).erase s).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem (s := S.erase m) (a := s) hs_mem,
      Finset.card_erase_of_mem (s := S) (a := m) hm_mem]; omega)
  obtain ⟨t, ht⟩ := hne_sub
  have ht_in : t ∈ S.erase m := Finset.mem_of_mem_erase ht
  have hs_le_t : s ≤ t := by
    change secondSmallest S h2 ≤ t; rw [secondSmallest_def]; exact Finset.min'_le _ t ht_in
  have hs_lt_t : s.val < t.val :=
    Fin.lt_def.mp (lt_of_le_of_ne hs_le_t (Finset.ne_of_mem_erase ht).symm)
  have := t.isLt; omega

private lemma heurSteps_le_potential_of_upper {n L : ℕ} {devices : Fin (n + 1) → EdgeDevice L}
    {cut : Fin (n + 1) → Fin L} {fMax : ℝ} {threshold s upper : ℕ} {B B' : Fin (n + 1) → ℝ}
    (hs : HeurSteps devices cut fMax threshold s B B') (hspos : 0 < s)
    (hup : ∀ S : Finset (Fin (n + 1)), threshold < S.card →
      ∃ hc : 2 ≤ S.card, (secondSmallest S hc).val < upper) :
    ∃ hc : 2 ≤ (breakSet (fun k ↦ localTxDelay (devices k) (cut k) (B k))
      (fun k ↦ serverWorkload (devices k) (cut k)) fMax).card,
      (secondSmallest _ hc).val < upper ∧ s ≤ breakPotential upper _ hc + 1 := by
  induction hs with
  | refl _ => omega
  | @step s B₁ B₂ B₃ h₁ h₂ ih =>
    have h₁' := h₁; rw [heurStep_def] at h₁'
    obtain ⟨hc₁, hlt₁⟩ := hup _ h₁'.2.2.1
    rcases Nat.eq_zero_or_pos s with rfl | hs'
    · exact ⟨hc₁, hlt₁, by omega⟩
    · obtain ⟨hc₂, hlt₂, hle₂⟩ := ih hs'
      have hdec := breakPotential_strict_dec (upper := upper) hc₁ hc₂ hlt₂
        (heurStep_secondSmallest_lex_lt h₁ hc₂)
        (fun _ hx ↦ pos_of_mem_breakSet hx) (fun _ hx ↦ pos_of_mem_breakSet hx)
      exact ⟨hc₁, hlt₁, by omega⟩

/-- **Quadratic Worst-Case Iteration Bound for Algorithm 1**: any execution of `s` inner-loop
steps on `K = n + 1` devices satisfies `s ≤ (K - 1) * (K - 2) / 2` for `1 ≤ threshold` and
`s ≤ (K - 2) * (K - 3) / 2` for `2 ≤ threshold` (`|ℳ| > 2`). -/
theorem heurSteps_le_bound {n L : ℕ} {devices : Fin (n + 1) → EdgeDevice L}
    {cut : Fin (n + 1) → Fin L} {fMax : ℝ} {threshold s : ℕ} {B B' : Fin (n + 1) → ℝ}
    (hs : HeurSteps devices cut fMax threshold s B B') :
    (1 ≤ threshold → s ≤ n * (n - 1) / 2) ∧
      (2 ≤ threshold → 2 ≤ n → s ≤ (n - 1) * (n - 2) / 2) := by
  constructor <;> intro hthr
  · rcases Nat.eq_zero_or_pos s with rfl | hspos
    · exact Nat.zero_le _
    · obtain ⟨hc, hlt, hle⟩ := heurSteps_le_potential_of_upper (upper := n + 1) hs hspos
        fun S hS ↦ ⟨by omega, (secondSmallest S (by omega)).isLt⟩
      have hb := breakPotential_le_bound (n + 1) _ hc hlt (fun _ hx ↦ pos_of_mem_breakSet hx)
      have hsub : n + 1 - 2 = n - 1 := by omega
      simp only [Nat.add_sub_cancel, hsub] at hb; omega
  · intro _
    rcases Nat.eq_zero_or_pos s with rfl | hspos
    · exact Nat.zero_le _
    · obtain ⟨hc, hlt, hle⟩ := heurSteps_le_potential_of_upper (upper := n) hs hspos
        fun S hS ↦ ⟨by omega, by
          have := secondSmallest_lt_of_card_ge_three (by omega : 3 ≤ S.card)
          dsimp only at this; omega⟩
      have hb := breakPotential_le_bound n _ hc hlt (fun _ hx ↦ pos_of_mem_breakSet hx)
      omega

/-- **Termination and Correctness of Algorithm 1's Inner Loop**: from any positive bandwidth
allocation `B₀` on devices with `0 < txDataBits`, Algorithm 1 reaches a terminal allocation
`B_final` with `|ℳ| ≤ threshold`, preserving total bandwidth and monotonically improving delay. -/
theorem heurSteps_terminates {n L : ℕ} (devices : Fin (n + 1) → EdgeDevice L)
    (cut : Fin (n + 1) → Fin L) (fMax : ℝ) {threshold : ℕ} (hthr : 1 ≤ threshold)
    (hD : ∀ k, 0 < (devices k).txDataBits (cut k))
    (B₀ : Fin (n + 1) → ℝ) (hB₀ : ∀ k, 0 < B₀ k) :
    ∃ (s : ℕ) (B_final : Fin (n + 1) → ℝ),
      HeurSteps devices cut fMax threshold s B₀ B_final ∧ s ≤ n * (n - 1) / 2 ∧
      (∀ k, 0 < B_final k) ∧ (∑ k, B_final k = ∑ k, B₀ k) ∧
      (breakSet (fun k ↦ localTxDelay (devices k) (cut k) (B_final k))
        (fun k ↦ serverWorkload (devices k) (cut k)) fMax).card ≤ threshold ∧
      serialCompletion (fun k ↦ localTxDelay (devices k) (cut k) (B_final k))
        (fun k ↦ serverWorkload (devices k) (cut k)) fMax (Fin.last n) ≤
        serialCompletion (fun k ↦ localTxDelay (devices k) (cut k) (B₀ k))
          (fun k ↦ serverWorkload (devices k) (cut k)) fMax (Fin.last n) := by
  let F := fun k ↦ serverWorkload (devices k) (cut k)
  suffices hrun : ∀ P B, (∀ k, 0 < B k) →
      (∀ hc : 2 ≤ (breakSet (fun k ↦ localTxDelay (devices k) (cut k) (B k)) F fMax).card,
        breakPotential (n + 1) _ hc + 1 ≤ P) →
      ∃ s B_f, HeurSteps devices cut fMax threshold s B B_f ∧
        (∀ k, 0 < B_f k) ∧ (∑ k, B_f k = ∑ k, B k) ∧
        (breakSet (fun k ↦ localTxDelay (devices k) (cut k) (B_f k)) F fMax).card ≤ threshold ∧
        serialCompletion (fun k ↦ localTxDelay (devices k) (cut k) (B_f k)) F fMax (Fin.last n) ≤
          serialCompletion (fun k ↦ localTxDelay (devices k) (cut k) (B k)) F fMax (Fin.last n) by
    by_cases hle : (breakSet (fun k ↦ localTxDelay (devices k) (cut k) (B₀ k)) F fMax).card ≤
        threshold
    · exact ⟨0, B₀, .refl B₀, Nat.zero_le _, hB₀, rfl, hle, le_rfl⟩
    · have hc₀ : 2 ≤ (breakSet (fun k ↦ localTxDelay (devices k) (cut k) (B₀ k)) F fMax).card :=
        by omega
      obtain ⟨s, B_f, hs, hpos, hsum, hterm, hdel⟩ :=
        hrun (breakPotential (n + 1) _ hc₀ + 1) B₀ hB₀ (fun _ ↦ le_rfl)
      exact ⟨s, B_f, hs, (heurSteps_le_bound hs).1 hthr, hpos, hsum, hterm, hdel⟩
  intro P; induction P with
  | zero =>
    intro B hB hP
    by_cases hle : (breakSet (fun k ↦ localTxDelay (devices k) (cut k) (B k)) F fMax).card ≤
        threshold
    · exact ⟨0, B, .refl B, hB, rfl, hle, le_rfl⟩
    · have := hP (by omega); omega
  | succ P ih =>
    intro B hB hP
    by_cases hle : (breakSet (fun k ↦ localTxDelay (devices k) (cut k) (B k)) F fMax).card ≤
        threshold
    · exact ⟨0, B, .refl B, hB, rfl, hle, le_rfl⟩
    · have hgt : threshold < (breakSet (fun k ↦ localTxDelay (devices k) (cut k) (B k))
          (fun k ↦ serverWorkload (devices k) (cut k)) fMax).card := not_le.mp hle
      have hc : 2 ≤ (breakSet (fun k ↦ localTxDelay (devices k) (cut k) (B k)) F fMax).card :=
        by omega
      obtain ⟨B', hstep⟩ := heurStep_exists devices cut fMax hthr hD hB hgt
      obtain ⟨hB'pos, hsum₁, hdel₁⟩ := heurStep_pos_sum_delay hstep
      obtain ⟨s, B_f, hs, hBf_pos, hsum₂, hterm, hdel₂⟩ := ih B' hB'pos fun hc' ↦ by
        have hdec := breakPotential_strict_dec (upper := n + 1) hc hc' (secondSmallest _ hc').isLt
          (heurStep_secondSmallest_lex_lt hstep hc')
          (fun _ hx ↦ pos_of_mem_breakSet hx) (fun _ hx ↦ pos_of_mem_breakSet hx)
        have := hP hc; omega
      exact ⟨s + 1, B_f, .step hstep hs, hBf_pos, hsum₂.trans hsum₁, hterm, hdel₂.trans hdel₁⟩

end InnerLoop

/-! ### Full Outer Loop of Algorithm 1 (`\label{alg:heuristicAlgo}`, Lines 1–13) -/

section OuterLoop

/-- Equal bandwidth allocation $B_k = B_{\mathrm{tot}} / K$ (`Algorithm 1`, line 4). -/
noncomputable def equalBandwidth (n : ℕ) (bTot : ℝ) : Fin (n + 1) → ℝ :=
  fun _ ↦ bTot / (n + 1 : ℝ)

lemma equalBandwidth_def (n : ℕ) (bTot : ℝ) :
    equalBandwidth n bTot = fun _ ↦ bTot / (n + 1 : ℝ) := by rfl

@[simp, grind =]
lemma equalBandwidth_apply (n : ℕ) (bTot : ℝ) (k : Fin (n + 1)) :
    equalBandwidth n bTot k = bTot / (n + 1 : ℝ) := by rfl

theorem isBandwidthFeasible_equalBandwidth (n : ℕ) {bTot : ℝ} (hbTot : 0 < bTot) :
    IsBandwidthFeasible bTot (equalBandwidth n bTot) := by
  have hK : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  rw [isBandwidthFeasible_iff]
  refine ⟨fun _ ↦ by rw [equalBandwidth_apply]; exact div_pos hbTot hK, ?_⟩
  simp only [equalBandwidth_apply, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  push_cast; exact mul_div_cancel₀ bTot hK.ne'

/-- Relational specification of one outer-loop iteration of Algorithm 1
(`\label{alg:heuristicAlgo}`, lines 4–12): sets equal bandwidth `B₀`, sorts devices by `C_k(B₀)`
via `σ`, runs `HeurSteps` (`while |ℳ| > 2`) to termination yielding `B₁ = B_final ∘ σ.symm`, and
updates `cut₁` by minimizing `C_{k,l}(B₁_k)` per device. -/
def IsAlg1OuterStep {n L : ℕ} (devices : Fin (n + 1) → EdgeDevice L)
    (bTot fMax : ℝ) (cut : Fin (n + 1) → Fin L)
    (σ : Equiv.Perm (Fin (n + 1))) (B₁ : Fin (n + 1) → ℝ)
    (cut₁ : Fin (n + 1) → Fin L) : Prop :=
  let B₀ := equalBandwidth n bTot
  IsArrivalSorted (fun k ↦ localTxDelay (devices k) (cut k) (B₀ k)) σ ∧
    (∃ s : ℕ,
      HeurSteps (devices ∘ σ) (cut ∘ σ) fMax 2 s (B₀ ∘ σ) (B₁ ∘ σ) ∧
      (breakSet (fun k ↦ localTxDelay (devices (σ k)) (cut (σ k)) (B₁ (σ k)))
        (fun k ↦ serverWorkload (devices (σ k)) (cut (σ k))) fMax).card ≤ 2) ∧
    IsBandwidthFeasible bTot B₁ ∧
    queueDelay devices cut B₁ fMax σ ≤ queueDelay devices cut B₀ fMax σ ∧
    ∀ k l, localTxDelay (devices k) (cut₁ k) (B₁ k) ≤ localTxDelay (devices k) l (B₁ k)

lemma isAlg1OuterStep_def {n L : ℕ} (devices : Fin (n + 1) → EdgeDevice L)
    (bTot fMax : ℝ) (cut : Fin (n + 1) → Fin L)
    (σ : Equiv.Perm (Fin (n + 1))) (B₁ : Fin (n + 1) → ℝ)
    (cut₁ : Fin (n + 1) → Fin L) :
    IsAlg1OuterStep devices bTot fMax cut σ B₁ cut₁ =
      (let B₀ := equalBandwidth n bTot
       IsArrivalSorted (fun k ↦ localTxDelay (devices k) (cut k) (B₀ k)) σ ∧
         (∃ s : ℕ,
           HeurSteps (devices ∘ σ) (cut ∘ σ) fMax 2 s (B₀ ∘ σ) (B₁ ∘ σ) ∧
           (breakSet (fun k ↦ localTxDelay (devices (σ k)) (cut (σ k)) (B₁ (σ k)))
             (fun k ↦ serverWorkload (devices (σ k)) (cut (σ k))) fMax).card ≤ 2) ∧
         IsBandwidthFeasible bTot B₁ ∧
         queueDelay devices cut B₁ fMax σ ≤ queueDelay devices cut B₀ fMax σ ∧
         ∀ k l, localTxDelay (devices k) (cut₁ k) (B₁ k) ≤
           localTxDelay (devices k) l (B₁ k)) := by rfl

private lemma exists_alg1OuterStep {n L : ℕ} [NeZero L]
    (devices : Fin (n + 1) → EdgeDevice L) {bTot : ℝ} (hbTot : 0 < bTot) (fMax : ℝ)
    (hD : ∀ k l, 0 < (devices k).txDataBits l) (cut : Fin (n + 1) → Fin L) :
    ∃ (σ : Equiv.Perm (Fin (n + 1))) (B₁ : Fin (n + 1) → ℝ) (cut₁ : Fin (n + 1) → Fin L),
      IsAlg1OuterStep devices bTot fMax cut σ B₁ cut₁ := by
  let B₀ := equalBandwidth n bTot
  have hB₀ := isBandwidthFeasible_equalBandwidth n hbTot
  have hB₀_pos := ((isBandwidthFeasible_iff bTot B₀).mp hB₀).1
  have hB₀_sum := ((isBandwidthFeasible_iff bTot B₀).mp hB₀).2
  obtain ⟨σ, hσ⟩ := exists_arrivalSortedPerm (fun k ↦ localTxDelay (devices k) (cut k) (B₀ k))
  obtain ⟨s, B_final, hs, _, hBf_pos, hBf_sum, hBf_term, hBf_del⟩ :=
    heurSteps_terminates (devices ∘ σ) (cut ∘ σ) fMax (by omega : 1 ≤ 2)
      (fun k ↦ hD (σ k) (cut (σ k))) (B₀ ∘ σ) (fun k ↦ hB₀_pos (σ k))
  let B₁ : Fin (n + 1) → ℝ := B_final ∘ σ.symm
  have hB₁_comp : B₁ ∘ σ = B_final := funext fun k ↦ by simp [B₁]
  have hB₁_feas : IsBandwidthFeasible bTot B₁ := (isBandwidthFeasible_iff bTot B₁).mpr
    ⟨fun k ↦ hBf_pos (σ.symm k), by
      calc ∑ k, B₁ k = ∑ k, B_final (σ.symm k) := rfl
        _ = ∑ k, B_final k := Equiv.sum_comp σ.symm B_final
        _ = ∑ k, B₀ (σ k) := hBf_sum
        _ = ∑ k, B₀ k := Equiv.sum_comp σ B₀
        _ = bTot := hB₀_sum⟩
  have hex_cut : ∀ k : Fin (n + 1), ∃ l₀ : Fin L, ∀ l : Fin L,
      localTxDelay (devices k) l₀ (B₁ k) ≤ localTxDelay (devices k) l (B₁ k) := fun k ↦ by
    obtain ⟨l₀, _, hl₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun l ↦ localTxDelay (devices k) l (B₁ k))
    exact ⟨l₀, fun l ↦ hl₀ ▸ Finset.inf'_le _ (Finset.mem_univ l)⟩
  choose cut₁ hcut₁ using hex_cut
  refine ⟨σ, B₁, cut₁, ?_⟩
  rw [isAlg1OuterStep_def]
  refine ⟨hσ, ⟨s, by rwa [hB₁_comp], ?_⟩, hB₁_feas, ?_, hcut₁⟩
  · simpa [B₁] using hBf_term
  · dsimp only [B₀] at hBf_del; rw [queueDelay_apply, queueDelay_apply]; simpa [B₁] using hBf_del

/-- Executable witness of one outer-loop iteration of Algorithm 1,
returning `(σ, B₁, cut₁)`. -/
noncomputable def alg1OuterStep {n L : ℕ} [NeZero L]
    (devices : Fin (n + 1) → EdgeDevice L) {bTot : ℝ} (hbTot : 0 < bTot) (fMax : ℝ)
    (hD : ∀ k l, 0 < (devices k).txDataBits l) (cut : Fin (n + 1) → Fin L) :
    Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → ℝ) × (Fin (n + 1) → Fin L) :=
  let h := exists_alg1OuterStep devices hbTot fMax hD cut
  (Classical.choose h, Classical.choose (Classical.choose_spec h),
    Classical.choose (Classical.choose_spec (Classical.choose_spec h)))

/-- Specification of `alg1OuterStep`. -/
theorem alg1OuterStep_spec {n L : ℕ} [NeZero L]
    (devices : Fin (n + 1) → EdgeDevice L) {bTot : ℝ} (hbTot : 0 < bTot) (fMax : ℝ)
    (hD : ∀ k l, 0 < (devices k).txDataBits l) (cut : Fin (n + 1) → Fin L) :
    let out := alg1OuterStep devices hbTot fMax hD cut
    IsAlg1OuterStep devices bTot fMax cut out.1 out.2.1 out.2.2 :=
  Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (exists_alg1OuterStep devices hbTot fMax hD cut)))

/-- **Full Multi-Iteration Execution of Algorithm 1 (`\label{alg:heuristicAlgo}`, lines 1–13)**:
for any `iters ≥ 1` and initial slicing policy `cut₀`, running `iters` outer-loop iterations and
keeping the minimum-delay triple `(cutBest, BBest, σBest)` yields a feasible bandwidth allocation
whose total queue delay bounds every device's completion time and is at most the initial
equal-bandwidth arrival-sorted queue delay. -/
theorem exists_alg1Run {n L : ℕ} [NeZero L]
    (devices : Fin (n + 1) → EdgeDevice L) {bTot fMax : ℝ}
    (hbTot : 0 < bTot) (hfMax : 0 < fMax) (hD : ∀ k l, 0 < (devices k).txDataBits l)
    (cut₀ : Fin (n + 1) → Fin L) {iters : ℕ} (hiters : 1 ≤ iters) :
    ∃ (cuts : ℕ → Fin (n + 1) → Fin L) (orders : ℕ → Equiv.Perm (Fin (n + 1)))
      (allocs : ℕ → Fin (n + 1) → ℝ) (cutBest : Fin (n + 1) → Fin L)
      (BBest : Fin (n + 1) → ℝ) (σBest : Equiv.Perm (Fin (n + 1))),
      cuts 0 = cut₀ ∧
      (∀ j < iters, IsAlg1OuterStep devices bTot fMax (cuts j) (orders j) (allocs j)
        (cuts (j + 1))) ∧
      IsBandwidthFeasible bTot BBest ∧
      (∀ i : Fin (n + 1),
        serialCompletion (fun k ↦ localTxDelay (devices (σBest k)) (cutBest (σBest k))
          (BBest (σBest k))) (fun k ↦ serverWorkload (devices (σBest k)) (cutBest (σBest k)))
          fMax i ≤ queueDelay devices cutBest BBest fMax σBest) ∧
      (∀ j < iters, queueDelay devices cutBest BBest fMax σBest ≤
        queueDelay devices (cuts j) (allocs j) fMax (orders j)) ∧
      queueDelay devices cutBest BBest fMax σBest ≤
        queueDelay devices cut₀ (equalBandwidth n bTot) fMax (orders 0) := by
  let cuts : ℕ → Fin (n + 1) → Fin L := fun j ↦
    Nat.rec cut₀ (fun _ c ↦ (alg1OuterStep devices hbTot fMax hD c).2.2) j
  let orders : ℕ → Equiv.Perm (Fin (n + 1)) := fun j ↦
    (alg1OuterStep devices hbTot fMax hD (cuts j)).1
  let allocs : ℕ → Fin (n + 1) → ℝ := fun j ↦
    (alg1OuterStep devices hbTot fMax hD (cuts j)).2.1
  have hstep : ∀ j, IsAlg1OuterStep devices bTot fMax (cuts j) (orders j) (allocs j)
      (cuts (j + 1)) := fun j ↦ alg1OuterStep_spec devices hbTot fMax hD (cuts j)
  have hrange : (Finset.range iters).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
  obtain ⟨jBest, hjBest_mem, hjBest_eq⟩ := Finset.exists_mem_eq_inf' hrange
    (fun j ↦ queueDelay devices (cuts j) (allocs j) fMax (orders j))
  have hjBest_step := hstep jBest; rw [isAlg1OuterStep_def] at hjBest_step
  have h0_step := hstep 0; rw [isAlg1OuterStep_def] at h0_step
  have hle_j : ∀ j < iters,
      queueDelay devices (cuts jBest) (allocs jBest) fMax (orders jBest) ≤
        queueDelay devices (cuts j) (allocs j) fMax (orders j) := fun j hj ↦ by
    rw [← hjBest_eq]; exact Finset.inf'_le _ (Finset.mem_range.mpr hj)
  refine ⟨cuts, orders, allocs, cuts jBest, allocs jBest, orders jBest, rfl,
    fun j _ ↦ hstep j, hjBest_step.2.2.1,
    fun i ↦ deviceCompletion_le_queueDelay _ _ _ hfMax _ i, hle_j,
    (hle_j 0 hiters).trans h0_step.2.2.2.1⟩

/-- Per-device slicing evaluation count (`Algorithm 1`, line 11; `Section IV-C`; `Table III`):
identifying $l_k^* \in \arg\min_{l \in \mathrm{Fin}\,L} C_{k,l}(B_k)$ across all $K$ devices
evaluates $|\mathrm{Fin}\,K \times \mathrm{Fin}\,L| = K \cdot L$ device-layer pairs and achieves
minimum `localTxDelay` simultaneously for every device. -/
theorem perDeviceCutSelection_eval_count {K L : ℕ} [NeZero L]
    (devices : Fin K → EdgeDevice L) (B : Fin K → ℝ) :
    (Finset.univ : Finset (Fin K × Fin L)).card = K * L ∧
      ∃ cut : Fin K → Fin L, ∀ k l,
        localTxDelay (devices k) (cut k) (B k) ≤ localTxDelay (devices k) l (B k) := by
  refine ⟨by simp, ?_⟩
  choose cut hcut using fun k : Fin K ↦ Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun l : Fin L ↦ localTxDelay (devices k) l (B k))
  exact ⟨cut, fun k l ↦ (hcut k).2 ▸ Finset.inf'_le _ (Finset.mem_univ l)⟩

end OuterLoop

end Papers.arxiv_2412_14272
