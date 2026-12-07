module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathalie Bertrand, Pranav Ghorpade, Sasha
   Rubin, Bernhard Scholz, Pavle Subotic, "Reusable Formal Verification of DAG-based Consensus
   Protocols", arXiv:2407.02167, https://arxiv.org/abs/2407.02167. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_02167.VVProtocols
import Mathlib.Tactic.FinCases

/-!
# Hashgraph Non-Vacuity & Genuine Byzantine Fork Witness

Unconditional, non-degenerate intended-domain witness (`n = 4` processes `Fin 4`, `f = 1`,
`F = {3}`, `3 * f < n`, `F.card ≤ f`) for **Protocol 5 (Hashgraph)** (`hashgraphLTS`,
`hashgraph_bab_safety`), exhibiting a multi-step reachable run where:

1. Honest processes `{0, 1, 2}` execute gossip-about-gossip 2-parent event creation to build
   frame-0, frame-1, and frame-2 Hashgraph witnesses (`IsWitness 1`) and prove `StronglySees 1`
   across frames.
2. Correct processes `0` and `1` decide frame `0` via Virtual Voting over the derived `Witness`
   DAG, agreeing on a non-empty set of 3 famous witnesses and delivering non-empty blocks.
3. Faulty process `3` creates a **genuine Byzantine fork** (`fork₁ ≠ fork₂`, both created by `3`,
   causally incomparable) and honest process `0` receives both forked vertices into
   `s.dagState.dag 0` while `StronglyseenConsistency`, `FameConsistency`, and `hashgraph_bab_safety`
   continue to hold.

## Main results

* `Papers.arxiv_2407_02167.hashgraph_nonvacuous_with_fork`
-/

public section

namespace Papers.arxiv_2407_02167

open Cslib

private theorem hg_canReach_single {S L : Type*} {lts : LTS S L} {s s' : S} {μ : L}
    (h : lts.Tr s μ s') : lts.CanReach s s' :=
  ⟨[μ], LTS.MTr.single lts h⟩

private theorem hg_canReach_trans {S L : Type*} {lts : LTS S L} {s₁ s₂ s₃ : S}
    (h₁ : lts.CanReach s₁ s₂) (h₂ : lts.CanReach s₂ s₃) : lts.CanReach s₁ s₃ := by
  rcases h₁ with ⟨μ₁, hm₁⟩
  rcases h₂ with ⟨μ₂, hm₂⟩
  exact ⟨μ₁ ++ μ₂, hm₁.comp lts hm₂⟩

private theorem hg_card_F_le : ({(3 : Fin 4)} : Finset (Fin 4)).card ≤ 1 := by decide
private theorem hg_thresh : 3 * 1 < Fintype.card (Fin 4) := by decide

private def hon3 (i : Fin 3) : Fin 4 := ⟨i.val, by omega⟩
private def nxt3 (i : Fin 3) : Fin 3 := ⟨(i.val + 1) % 3, Nat.mod_lt _ (by omega)⟩

private theorem hon3_ne_three (i : Fin 3) : hon3 i ≠ 3 := by
  fin_cases i <;> decide

private theorem hon3_inj : Function.Injective hon3 := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [hon3]

private def hg0 (i : Fin 3) : Vertex (Fin 4) ℕ := Vertex.mk 0 (hon3 i) i.val []
private def hgA (i : Fin 3) : Vertex (Fin 4) ℕ :=
  Vertex.mk 0 (hon3 i) (10 + i.val) [hg0 i, hg0 (nxt3 i)]
private def hgB (i : Fin 3) : Vertex (Fin 4) ℕ :=
  Vertex.mk 0 (hon3 i) (20 + i.val) [hgA i, hg0 (nxt3 (nxt3 i))]
private def hgC (i : Fin 3) : Vertex (Fin 4) ℕ :=
  Vertex.mk 0 (hon3 i) (30 + i.val) [hgB i, hgB (nxt3 i)]
private def hgW1 (i : Fin 3) : Vertex (Fin 4) ℕ :=
  Vertex.mk 0 (hon3 i) (40 + i.val) [hgC i, hgB (nxt3 (nxt3 i))]
private def hgD (i : Fin 3) : Vertex (Fin 4) ℕ :=
  Vertex.mk 0 (hon3 i) (50 + i.val) [hgW1 i, hgW1 (nxt3 i)]
private def hgE (i : Fin 3) : Vertex (Fin 4) ℕ :=
  Vertex.mk 0 (hon3 i) (60 + i.val) [hgD i, hgW1 (nxt3 (nxt3 i))]
private def hgF0 : Vertex (Fin 4) ℕ := Vertex.mk 0 0 70 [hgE 0, hgE 1]
private def hgW2 : Vertex (Fin 4) ℕ := Vertex.mk 0 0 80 [hgF0, hgE 2]

private theorem hg0_frame (i : Fin 3) : witnessFrame 1 (hg0 i) = 0 :=
  witnessFrame_eq_zero_of_references_nil 1 rfl

private theorem hg0_isWitness (i : Fin 3) : IsWitness 1 (hg0 i) := by
  intro u hu hne _
  rcases Vertex.mem_causalHistory_cases hu with rfl | ⟨w, hw, _⟩
  · exact absurd rfl hne
  · cases hw

private theorem hg0_in_hgA_self (i : Fin 3) : hg0 i ∈ (hgA i).causalHistory :=
  Vertex.mem_causalHistory_of_mem_references (by simp [hgA])

private theorem hg0_in_hgA_nxt (i : Fin 3) : hg0 (nxt3 i) ∈ (hgA i).causalHistory :=
  Vertex.mem_causalHistory_of_mem_references (by simp [hgA])

private theorem hg0_in_hgB (i j : Fin 3) : hg0 j ∈ (hgB i).causalHistory := by
  have h1 : hgA i ∈ (hgB i).causalHistory :=
    Vertex.mem_causalHistory_of_mem_references (by simp [hgB])
  have h2 : hg0 (nxt3 (nxt3 i)) ∈ (hgB i).causalHistory :=
    Vertex.mem_causalHistory_of_mem_references (by simp [hgB])
  fin_cases i <;> fin_cases j <;>
    first
    | exact Vertex.mem_causalHistory_trans h1 (hg0_in_hgA_self _)
    | exact Vertex.mem_causalHistory_trans h1 (hg0_in_hgA_nxt _)
    | exact h2

private theorem hgB_in_hgC_self (i : Fin 3) : hgB i ∈ (hgC i).causalHistory :=
  Vertex.mem_causalHistory_of_mem_references (by simp [hgC])

private theorem hgB_in_hgC_nxt (i : Fin 3) : hgB (nxt3 i) ∈ (hgC i).causalHistory :=
  Vertex.mem_causalHistory_of_mem_references (by simp [hgC])

private theorem hgB_in_hgW1 (i j : Fin 3) : hgB j ∈ (hgW1 i).causalHistory := by
  have h1 : hgC i ∈ (hgW1 i).causalHistory :=
    Vertex.mem_causalHistory_of_mem_references (by simp [hgW1])
  have h2 : hgB (nxt3 (nxt3 i)) ∈ (hgW1 i).causalHistory :=
    Vertex.mem_causalHistory_of_mem_references (by simp [hgW1])
  fin_cases i <;> fin_cases j <;>
    first
    | exact Vertex.mem_causalHistory_trans h1 (hgB_in_hgC_self _)
    | exact Vertex.mem_causalHistory_trans h1 (hgB_in_hgC_nxt _)
    | exact h2

private theorem hgW1_in_hgD_self (i : Fin 3) : hgW1 i ∈ (hgD i).causalHistory :=
  Vertex.mem_causalHistory_of_mem_references (by simp [hgD])

private theorem hgW1_in_hgD_nxt (i : Fin 3) : hgW1 (nxt3 i) ∈ (hgD i).causalHistory :=
  Vertex.mem_causalHistory_of_mem_references (by simp [hgD])

private theorem hgW1_in_hgE (i j : Fin 3) : hgW1 j ∈ (hgE i).causalHistory := by
  have h1 : hgD i ∈ (hgE i).causalHistory :=
    Vertex.mem_causalHistory_of_mem_references (by simp [hgE])
  have h2 : hgW1 (nxt3 (nxt3 i)) ∈ (hgE i).causalHistory :=
    Vertex.mem_causalHistory_of_mem_references (by simp [hgE])
  fin_cases i <;> fin_cases j <;>
    first
    | exact Vertex.mem_causalHistory_trans h1 (hgW1_in_hgD_self _)
    | exact Vertex.mem_causalHistory_trans h1 (hgW1_in_hgD_nxt _)
    | exact h2

private theorem hgE_in_hgW2 (j : Fin 3) : hgE j ∈ hgW2.causalHistory := by
  have hf : hgF0 ∈ hgW2.causalHistory :=
    Vertex.mem_causalHistory_of_mem_references (by simp [hgW2])
  fin_cases j
  · exact Vertex.mem_causalHistory_trans hf
      (Vertex.mem_causalHistory_of_mem_references (by simp [hgF0]))
  · exact Vertex.mem_causalHistory_trans hf
      (Vertex.mem_causalHistory_of_mem_references (by simp [hgF0]))
  · exact Vertex.mem_causalHistory_of_mem_references (by simp [hgW2])

private theorem hg0_ch_eq {i : Fin 3} {z : Vertex (Fin 4) ℕ} (hz : z ∈ (hg0 i).causalHistory) :
    z = hg0 i := by
  rcases Vertex.mem_causalHistory_cases hz with rfl | ⟨w, hw, _⟩
  · rfl
  · cases hw

private theorem hgA_ch_mem {i : Fin 3} {z : Vertex (Fin 4) ℕ} (hz : z ∈ (hgA i).causalHistory) :
    z = hgA i ∨ z = hg0 i ∨ z = hg0 (nxt3 i) := by
  rcases Vertex.mem_causalHistory_cases hz with rfl | ⟨w, hw, hzw⟩
  · exact Or.inl rfl
  · simp only [hgA, Vertex.references_mk, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact Or.inr (Or.inl (hg0_ch_eq hzw))
    · exact Or.inr (Or.inr (hg0_ch_eq hzw))

private theorem hgB_ch_mem {i : Fin 3} {z : Vertex (Fin 4) ℕ} (hz : z ∈ (hgB i).causalHistory) :
    z = hgB i ∨ z = hgA i ∨ z = hg0 i ∨ z = hg0 (nxt3 i) ∨ z = hg0 (nxt3 (nxt3 i)) := by
  rcases Vertex.mem_causalHistory_cases hz with rfl | ⟨w, hw, hzw⟩
  · exact Or.inl rfl
  · simp only [hgB, Vertex.references_mk, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · rcases hgA_ch_mem hzw with rfl | rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (hg0_ch_eq hzw))))

private theorem hgC_ch_mem {i : Fin 3} {z : Vertex (Fin 4) ℕ} (hz : z ∈ (hgC i).causalHistory) :
    z = hgC i ∨ z ∈ (hgB i).causalHistory ∨ z ∈ (hgB (nxt3 i)).causalHistory := by
  rcases Vertex.mem_causalHistory_cases hz with rfl | ⟨w, hw, hzw⟩
  · exact Or.inl rfl
  · simp only [hgC, Vertex.references_mk, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact Or.inr (Or.inl hzw)
    · exact Or.inr (Or.inr hzw)

private theorem hgC_no_three {i : Fin 3} {z : Vertex (Fin 4) ℕ} (hz : z ∈ (hgC i).causalHistory) :
    z.creator ≠ 3 := by
  rcases hgC_ch_mem hz with rfl | h | h
  · exact hon3_ne_three i
  · rcases hgB_ch_mem h with rfl | rfl | rfl | rfl | rfl <;> exact hon3_ne_three _
  · rcases hgB_ch_mem h with rfl | rfl | rfl | rfl | rfl <;> exact hon3_ne_three _

private theorem hgC_nn_only_gen {i : Fin 3} {z : Vertex (Fin 4) ℕ}
    (hz : z ∈ (hgC i).causalHistory) (hc : z.creator = hon3 (nxt3 (nxt3 i))) :
    z = hg0 (nxt3 (nxt3 i)) := by
  have h1 : i ≠ nxt3 (nxt3 i) := by fin_cases i <;> decide
  have h2 : nxt3 i ≠ nxt3 (nxt3 i) := by fin_cases i <;> decide
  have h3 : nxt3 (nxt3 (nxt3 i)) = i := by fin_cases i <;> decide
  rcases hgC_ch_mem hz with rfl | h | h
  · exact absurd (hon3_inj hc) h1
  · rcases hgB_ch_mem h with rfl | rfl | rfl | rfl | rfl
    · exact absurd (hon3_inj hc) h1
    · exact absurd (hon3_inj hc) h1
    · exact absurd (hon3_inj hc) h1
    · exact absurd (hon3_inj hc) h2
    · rfl
  · rcases hgB_ch_mem h with rfl | rfl | rfl | rfl | rfl
    · exact absurd (hon3_inj hc) h2
    · exact absurd (hon3_inj hc) h2
    · exact absurd (hon3_inj hc) h2
    · rfl
    · rw [h3] at hc; exact absurd (hon3_inj hc) h1

private theorem hgC_not_stronglySees_i {i : Fin 3} {u : Vertex (Fin 4) ℕ}
    (hu : u ∈ (hgC i).causalHistory) (huc : u.creator = hon3 i) :
    ¬ StronglySees 1 (hgC i) u := by
  intro hss
  have hsub : (Finset.univ.filter fun w : Fin 4 ↦
      ∃ z ∈ (hgC i).causalHistory, z.creator = w ∧ Sees z u) ⊆
      ({hon3 i, hon3 (nxt3 i)} : Finset (Fin 4)) := by
    intro w hw
    rcases (Finset.mem_filter.1 hw).2 with ⟨z, hz, hzc, hzsees⟩
    have hw3 : w ≠ 3 := hzc ▸ hgC_no_three hz
    have hwnn : w ≠ hon3 (nxt3 (nxt3 i)) := by
      intro heq
      have hzeq := hgC_nn_only_gen hz (hzc.trans heq)
      subst hzeq
      have hueq := hg0_ch_eq hzsees.1
      rw [hueq] at huc
      have : nxt3 (nxt3 i) = i := hon3_inj huc
      fin_cases i <;> simp_all [nxt3]
    fin_cases i <;> fin_cases w <;> simp_all [hon3, nxt3]
  have hcard := le_trans hss (Finset.card_le_card hsub)
  have hle2 : ({hon3 i, hon3 (nxt3 i)} : Finset (Fin 4)).card ≤ 2 := by fin_cases i <;> decide
  have : Fintype.card (Fin 4) - 1 = 3 := by decide
  omega

private theorem fin4_ne_three_ne_hon3 {i : Fin 3} {w : Fin 4}
    (hw3 : w ≠ 3) (hwi : w ≠ hon3 i) :
    w = hon3 (nxt3 i) ∨ w = hon3 (nxt3 (nxt3 i)) := by
  fin_cases i <;> fin_cases w <;> simp_all [hon3, nxt3]

private theorem fin4_ne_three_ne_nn {i : Fin 3} {w : Fin 4}
    (hw3 : w ≠ 3) (hwnn : w ≠ hon3 (nxt3 (nxt3 i))) :
    w = hon3 i ∨ w = hon3 (nxt3 i) := by
  fin_cases i <;> fin_cases w <;> simp_all [hon3, nxt3]

private theorem not_stronglySees_of_subset_two {v u : Vertex (Fin 4) ℕ} {a b : Fin 4}
    (hsub : ∀ w : Fin 4,
      (∃ z ∈ v.causalHistory, z.creator = w ∧ Sees z u) → w = a ∨ w = b) :
    ¬ StronglySees 1 v u := by
  intro hss
  have hfs : (Finset.univ.filter fun w : Fin 4 ↦
      ∃ z ∈ v.causalHistory, z.creator = w ∧ Sees z u) ⊆ ({a, b} : Finset (Fin 4)) := by
    intro w hw
    rcases hsub w (Finset.mem_filter.1 hw).2 with rfl | rfl <;> simp
  have hc := le_trans hss (Finset.card_le_card hfs)
  have h2 : ({a, b} : Finset (Fin 4)).card ≤ 2 := Finset.card_le_two
  have hcard : Fintype.card (Fin 4) - 1 = 3 := by decide
  omega

private theorem witnessFrame_eq_of_subset_two {v : Vertex (Fin 4) ℕ} {m : ℕ}
    (hne : v.references ≠ [])
    (hm : (v.references.map (witnessFrame 1)).foldr max 0 = m)
    {a b : Fin 4}
    (hsub : ∀ w : Fin 4,
      (∃ u ∈ v.causalHistory, u ≠ v ∧ u.creator = w ∧ witnessFrame 1 u = m ∧
        IsWitness 1 u ∧ StronglySees 1 v u) → w = a ∨ w = b) :
    witnessFrame 1 v = m := by
  rw [witnessFrame_eq_of_references_ne_nil 1 hne, hm]
  have hfs : (Finset.univ.filter fun w : Fin 4 ↦
      ∃ u ∈ v.causalHistory, u ≠ v ∧ u.creator = w ∧ witnessFrame 1 u = m ∧
        IsWitness 1 u ∧ StronglySees 1 v u) ⊆ ({a, b} : Finset (Fin 4)) := by
    intro w hw
    rcases hsub w (Finset.mem_filter.1 hw).2 with rfl | rfl <;> simp
  split_ifs with hge
  · exfalso
    have hc := le_trans hge (Finset.card_le_card hfs)
    have h2 : ({a, b} : Finset (Fin 4)).card ≤ 2 := Finset.card_le_two
    have hcard : Fintype.card (Fin 4) - 1 = 3 := by decide
    omega
  · rfl

private theorem hgA_frame (i : Fin 3) : witnessFrame 1 (hgA i) = 0 := by
  refine witnessFrame_eq_of_subset_two (by simp [hgA]) (by simp [hgA, hg0_frame])
    (a := hon3 (nxt3 i)) (b := hon3 (nxt3 (nxt3 i))) ?_
  rintro w ⟨u, hu, _, huc, _, _, hss⟩
  have hAC : hgA i ∈ (hgC i).causalHistory :=
    Vertex.mem_causalHistory_trans (hgB_in_hgC_self i)
      (Vertex.mem_causalHistory_of_mem_references (by simp [hgB]))
  have hw3 : w ≠ 3 := huc ▸ hgC_no_three (Vertex.mem_causalHistory_trans hAC hu)
  have hwi : w ≠ hon3 i := fun heq ↦
    hgC_not_stronglySees_i (Vertex.mem_causalHistory_trans hAC hu) (huc.trans heq) (hss.mono hAC)
  exact fin4_ne_three_ne_hon3 hw3 hwi

private theorem hgB_frame (i : Fin 3) : witnessFrame 1 (hgB i) = 0 := by
  refine witnessFrame_eq_of_subset_two (by simp [hgB]) (by simp [hgB, hgA_frame, hg0_frame])
    (a := hon3 (nxt3 i)) (b := hon3 (nxt3 (nxt3 i))) ?_
  rintro w ⟨u, hu, _, huc, _, _, hss⟩
  have hBC : hgB i ∈ (hgC i).causalHistory := hgB_in_hgC_self i
  have hw3 : w ≠ 3 := huc ▸ hgC_no_three (Vertex.mem_causalHistory_trans hBC hu)
  have hwi : w ≠ hon3 i := fun heq ↦
    hgC_not_stronglySees_i (Vertex.mem_causalHistory_trans hBC hu) (huc.trans heq) (hss.mono hBC)
  exact fin4_ne_three_ne_hon3 hw3 hwi

private theorem hgC_frame (i : Fin 3) : witnessFrame 1 (hgC i) = 0 := by
  refine witnessFrame_eq_of_subset_two (by simp [hgC]) (by simp [hgC, hgB_frame])
    (a := hon3 (nxt3 i)) (b := hon3 (nxt3 (nxt3 i))) ?_
  rintro w ⟨u, hu, _, huc, _, _, hss⟩
  have hw3 : w ≠ 3 := huc ▸ hgC_no_three hu
  have hwi : w ≠ hon3 i := fun heq ↦ hgC_not_stronglySees_i hu (huc.trans heq) hss
  exact fin4_ne_three_ne_hon3 hw3 hwi

private theorem hgW1_strict_frame_zero {i : Fin 3} {u : Vertex (Fin 4) ℕ}
    (hu : u ∈ (hgW1 i).causalHistory) (hne : u ≠ hgW1 i) : witnessFrame 1 u = 0 := by
  rcases Vertex.mem_causalHistory_cases hu with rfl | ⟨w, hw, huw⟩
  · exact absurd rfl hne
  · have hle : witnessFrame 1 u ≤ witnessFrame 1 w :=
      witnessFrame_le_of_mem_causalHistory 1 huw
    simp only [hgW1, Vertex.references_mk, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · rw [hgC_frame] at hle; omega
    · rw [hgB_frame] at hle; omega

private theorem hgW1_no_three {i : Fin 3} {z : Vertex (Fin 4) ℕ}
    (hz : z ∈ (hgW1 i).causalHistory) : z.creator ≠ 3 := by
  rcases Vertex.mem_causalHistory_cases hz with rfl | ⟨w, hw, hzw⟩
  · exact hon3_ne_three i
  · simp only [hgW1, Vertex.references_mk, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact hgC_no_three hzw
    · exact hgC_no_three (Vertex.mem_causalHistory_trans (hgB_in_hgC_self _) hzw)

private theorem hgE_no_three {i : Fin 3} {z : Vertex (Fin 4) ℕ}
    (hz : z ∈ (hgE i).causalHistory) : z.creator ≠ 3 := by
  rcases Vertex.mem_causalHistory_cases hz with rfl | ⟨w, hw, hzw⟩
  · exact hon3_ne_three i
  · simp only [hgE, Vertex.references_mk, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · rcases Vertex.mem_causalHistory_cases hzw with rfl | ⟨w', hw', hzw'⟩
      · exact hon3_ne_three i
      · simp only [hgD, Vertex.references_mk, List.mem_cons, List.not_mem_nil, or_false] at hw'
        rcases hw' with rfl | rfl <;> exact hgW1_no_three hzw'
    · exact hgW1_no_three hzw

private theorem hgW2_no_three {z : Vertex (Fin 4) ℕ} (hz : z ∈ hgW2.causalHistory) :
    z.creator ≠ 3 := by
  rcases Vertex.mem_causalHistory_cases hz with rfl | ⟨w, hw, hzw⟩
  · decide
  · simp only [hgW2, Vertex.references_mk, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · rcases Vertex.mem_causalHistory_cases hzw with rfl | ⟨w', hw', hzw'⟩
      · decide
      · simp only [hgF0, Vertex.references_mk, List.mem_cons, List.not_mem_nil, or_false] at hw'
        rcases hw' with rfl | rfl <;> exact hgE_no_three hzw'
    · exact hgE_no_three hzw

private theorem hg_build_honest_trace :
    ∃ sd : UnrelUnstructState (Fin 4) ℕ,
      (unrelUnstructLTS (B := ℕ) ({3} : Finset (Fin 4))).CanReach unrelUnstructInit sd ∧
      (∀ p : Fin 4, p ≠ 3 → hgW2 ∈ sd.dag p) ∧
      (∀ p : Fin 4, ∀ v ∈ sd.dag p, v.creator ≠ 3) := by
  have hgen : ∀ (st : UnrelUnstructState (Fin 4) ℕ) (i : Fin 3),
      st.lastCreated (hon3 i) = none →
      ∃ st', (unrelUnstructLTS ({3} : Finset (Fin 4))).Tr st
          (.honestCreateGenesis (hon3 i) i.val) st' ∧
        (∀ q, st'.dag q = if q = hon3 i then insert (hg0 i) (st.dag q) else st.dag q) ∧
        (∀ q, st'.lastCreated q = if q = hon3 i then some (hg0 i) else st.lastCreated q) := by
    intro st i hnone
    refine ⟨{
      dag := fun q ↦ if q = hon3 i then insert (hg0 i) (st.dag q) else st.dag q
      lastCreated := fun q ↦ if q = hon3 i then some (hg0 i) else st.lastCreated q
    }, ?_, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [unrelUnstructLTS_tr_iff, unrelUnstructStep_honestCreateGenesis_iff]
    exact ⟨by simpa using hon3_ne_three i, hnone, rfl⟩
  have hevt : ∀ (st : UnrelUnstructState (Fin 4) ℕ) (i : Fin 3) (b : ℕ)
      (sp other : Vertex (Fin 4) ℕ),
      other ∈ st.dag (hon3 i) → st.lastCreated (hon3 i) = some sp → sp ∈ st.dag (hon3 i) →
      ∃ st', (unrelUnstructLTS ({3} : Finset (Fin 4))).Tr st
          (.honestCreateEvent (hon3 i) b other) st' ∧
        (∀ q, st'.dag q =
          if q = hon3 i then insert (Vertex.mk 0 (hon3 i) b [sp, other]) (st.dag q)
          else st.dag q) ∧
        (∀ q, st'.lastCreated q =
          if q = hon3 i then some (Vertex.mk 0 (hon3 i) b [sp, other])
          else st.lastCreated q) := by
    intro st i b sp other hoth hlast hsp
    refine ⟨{
      dag := fun q ↦
        if q = hon3 i then insert (Vertex.mk 0 (hon3 i) b [sp, other]) (st.dag q) else st.dag q
      lastCreated := fun q ↦
        if q = hon3 i then some (Vertex.mk 0 (hon3 i) b [sp, other]) else st.lastCreated q
    }, ?_, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [unrelUnstructLTS_tr_iff, unrelUnstructStep_honestCreateEvent_iff]
    exact ⟨by simpa using hon3_ne_three i, hoth, sp, hlast, hsp, rfl⟩
  have hrecv_opt : ∀ (st : UnrelUnstructState (Fin 4) ℕ) (p q : Fin 4) (v : Vertex (Fin 4) ℕ),
      v ∈ st.dag q → (∀ u ∈ v.references, u ∈ st.dag p) →
      ∃ st', (unrelUnstructLTS ({3} : Finset (Fin 4))).CanReach st st' ∧
        v ∈ st'.dag p ∧
        (∀ r, st.dag r ⊆ st'.dag r) ∧
        (∀ r z, z ∈ st'.dag r → z = v ∨ z ∈ st.dag r) ∧
        st'.lastCreated = st.lastCreated := by
    intro st p q v hvq hrefs
    by_cases hvp : v ∈ st.dag p
    · exact ⟨st, LTS.CanReach.refl _ _, hvp, fun _ _ h ↦ h, fun _ _ h ↦ Or.inr h, rfl⟩
    · let st' : UnrelUnstructState (Fin 4) ℕ := {
        dag := fun r ↦ if r = p then insert v (st.dag r) else st.dag r
        lastCreated := st.lastCreated
      }
      have htr : (unrelUnstructLTS ({3} : Finset (Fin 4))).Tr st (.receive p v q) st' := by
        rw [unrelUnstructLTS_tr_iff, unrelUnstructStep_receive_iff]
        exact ⟨hvp, hvq, hrefs, rfl⟩
      refine ⟨st', hg_canReach_single htr, by simp [st'], ?_, ?_, rfl⟩
      · intro r z hz
        dsimp only [st']
        split_ifs
        · exact Set.mem_insert_of_mem _ hz
        · exact hz
      · intro r z hz; dsimp only [st'] at hz; split_ifs at hz
        · exact hz
        · exact Or.inr hz
  have hbcast_hon : ∀ (st : UnrelUnstructState (Fin 4) ℕ) (q : Fin 4) (v : Vertex (Fin 4) ℕ),
      v ∈ st.dag q → (∀ p : Fin 4, p ≠ 3 → ∀ u ∈ v.references, u ∈ st.dag p) →
      ∃ st', (unrelUnstructLTS ({3} : Finset (Fin 4))).CanReach st st' ∧
        (∀ p : Fin 4, p ≠ 3 → v ∈ st'.dag p) ∧
        (∀ r, st.dag r ⊆ st'.dag r) ∧
        (∀ r z, z ∈ st'.dag r → z = v ∨ z ∈ st.dag r) ∧
        st'.lastCreated = st.lastCreated := by
    intro st q v hvq hrefs
    obtain ⟨t1, hm1, hv0, hs1, ho1, hl1⟩ := hrecv_opt st 0 q v hvq (hrefs 0 (by decide))
    obtain ⟨t2, hm2, hv1, hs2, ho2, hl2⟩ := hrecv_opt t1 1 q v (hs1 q hvq)
      (fun u hu ↦ hs1 1 (hrefs 1 (by decide) u hu))
    obtain ⟨t3, hm3, hv2, hs3, ho3, hl3⟩ := hrecv_opt t2 2 q v (hs2 q (hs1 q hvq))
      (fun u hu ↦ hs2 2 (hs1 2 (hrefs 2 (by decide) u hu)))
    refine ⟨t3, hg_canReach_trans hm1 (hg_canReach_trans hm2 hm3), ?_,
      fun r z hz ↦ hs3 r (hs2 r (hs1 r hz)), fun r z hz ↦ ?_, hl3.trans (hl2.trans hl1)⟩
    · intro p hp; fin_cases p
      · exact hs3 0 (hs2 0 hv0)
      · exact hs3 1 hv1
      · exact hv2
      · exact absurd rfl hp
    · rcases ho3 r z hz with rfl | hz2
      · exact Or.inl rfl
      · rcases ho2 r z hz2 with rfl | hz1
        · exact Or.inl rfl
        · exact ho1 r z hz1
  have hlayer : ∀ (st : UnrelUnstructState (Fin 4) ℕ)
      (b : Fin 3 → ℕ) (sp other : Fin 3 → Vertex (Fin 4) ℕ),
      (∀ i : Fin 3, st.lastCreated (hon3 i) = some (sp i)) →
      (∀ i : Fin 3, ∀ p : Fin 4, p ≠ 3 → sp i ∈ st.dag p) →
      (∀ i : Fin 3, ∀ p : Fin 4, p ≠ 3 → other i ∈ st.dag p) →
      (∀ p, ∀ z ∈ st.dag p, z.creator ≠ 3) →
      ∃ st', (unrelUnstructLTS ({3} : Finset (Fin 4))).CanReach st st' ∧
        (∀ i : Fin 3, ∀ p : Fin 4, p ≠ 3 →
          Vertex.mk 0 (hon3 i) (b i) [sp i, other i] ∈ st'.dag p) ∧
        (∀ i : Fin 3, st'.lastCreated (hon3 i) =
          some (Vertex.mk 0 (hon3 i) (b i) [sp i, other i])) ∧
        (∀ r, st.dag r ⊆ st'.dag r) ∧
        (∀ p, ∀ z ∈ st'.dag p, z.creator ≠ 3) := by
    intro st b sp other hlast hsp hoth hno3
    let v : Fin 3 → Vertex (Fin 4) ℕ := fun i ↦ Vertex.mk 0 (hon3 i) (b i) [sp i, other i]
    have hv_refs : ∀ i : Fin 3, ∀ p : Fin 4, p ≠ 3 → ∀ u ∈ (v i).references, u ∈ st.dag p := by
      intro i p hp u hu
      simp only [v, Vertex.references_mk, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · exact hsp i p hp
      · exact hoth i p hp
    obtain ⟨t0, ht0, hd0, hl0⟩ := hevt st 0 (b 0) (sp 0) (other 0)
      (hoth 0 (hon3 0) (hon3_ne_three 0)) (hlast 0) (hsp 0 (hon3 0) (hon3_ne_three 0))
    have ht0_sub : ∀ r, st.dag r ⊆ t0.dag r := fun r z hz ↦ by
      rw [hd0]; split_ifs
      · exact Set.mem_insert_of_mem _ hz
      · exact hz
    have ht0_no3 : ∀ p, ∀ z ∈ t0.dag p, z.creator ≠ 3 := by
      intro p z hz; rw [hd0] at hz; split_ifs at hz
      · rcases hz with rfl | hz
        · exact hon3_ne_three 0
        · exact hno3 p z hz
      · exact hno3 p z hz
    obtain ⟨u0, hu0, hu0_all, hu0_sub, hu0_or, hu0_l⟩ := hbcast_hon t0 (hon3 0) (v 0)
      (by rw [hd0]; simp [v]) (fun p hp u hu ↦ ht0_sub p (hv_refs 0 p hp u hu))
    have hu0_no3 : ∀ p, ∀ z ∈ u0.dag p, z.creator ≠ 3 := by
      intro p z hz; rcases hu0_or p z hz with rfl | hz
      · exact hon3_ne_three 0
      · exact ht0_no3 p z hz
    obtain ⟨t1, ht1, hd1, hl1⟩ := hevt u0 1 (b 1) (sp 1) (other 1)
      (hu0_sub _ (ht0_sub _ (hoth 1 (hon3 1) (hon3_ne_three 1))))
      (by
        rw [hu0_l, hl0]
        simp only [show hon3 1 ≠ hon3 0 by decide, ↓reduceIte]
        exact hlast 1)
      (hu0_sub _ (ht0_sub _ (hsp 1 (hon3 1) (hon3_ne_three 1))))
    have ht1_sub : ∀ r, u0.dag r ⊆ t1.dag r := fun r z hz ↦ by
      rw [hd1]; split_ifs
      · exact Set.mem_insert_of_mem _ hz
      · exact hz
    have ht1_no3 : ∀ p, ∀ z ∈ t1.dag p, z.creator ≠ 3 := by
      intro p z hz; rw [hd1] at hz; split_ifs at hz
      · rcases hz with rfl | hz
        · exact hon3_ne_three 1
        · exact hu0_no3 p z hz
      · exact hu0_no3 p z hz
    obtain ⟨u1, hu1, hu1_all, hu1_sub, hu1_or, hu1_l⟩ := hbcast_hon t1 (hon3 1) (v 1)
      (by rw [hd1]; simp [v])
      (fun p hp u hu ↦ ht1_sub p (hu0_sub p (ht0_sub p (hv_refs 1 p hp u hu))))
    have hu1_no3 : ∀ p, ∀ z ∈ u1.dag p, z.creator ≠ 3 := by
      intro p z hz; rcases hu1_or p z hz with rfl | hz
      · exact hon3_ne_three 1
      · exact ht1_no3 p z hz
    obtain ⟨t2, ht2, hd2, hl2⟩ := hevt u1 2 (b 2) (sp 2) (other 2)
      (hu1_sub _ (ht1_sub _ (hu0_sub _ (ht0_sub _ (hoth 2 (hon3 2) (hon3_ne_three 2))))))
      (by
        rw [hu1_l, hl1, hu0_l, hl0]
        simp only [show hon3 2 ≠ hon3 1 by decide, show hon3 2 ≠ hon3 0 by decide, ↓reduceIte]
        exact hlast 2)
      (hu1_sub _ (ht1_sub _ (hu0_sub _ (ht0_sub _ (hsp 2 (hon3 2) (hon3_ne_three 2))))))
    have ht2_sub : ∀ r, u1.dag r ⊆ t2.dag r := fun r z hz ↦ by
      rw [hd2]; split_ifs
      · exact Set.mem_insert_of_mem _ hz
      · exact hz
    have ht2_no3 : ∀ p, ∀ z ∈ t2.dag p, z.creator ≠ 3 := by
      intro p z hz; rw [hd2] at hz; split_ifs at hz
      · rcases hz with rfl | hz
        · exact hon3_ne_three 2
        · exact hu1_no3 p z hz
      · exact hu1_no3 p z hz
    obtain ⟨u2, hu2, hu2_all, hu2_sub, hu2_or, hu2_l⟩ := hbcast_hon t2 (hon3 2) (v 2)
      (by rw [hd2]; simp [v])
      (fun p hp u hu ↦
        ht2_sub p (hu1_sub p (ht1_sub p (hu0_sub p (ht0_sub p (hv_refs 2 p hp u hu))))))
    have hu2_no3 : ∀ p, ∀ z ∈ u2.dag p, z.creator ≠ 3 := by
      intro p z hz; rcases hu2_or p z hz with rfl | hz
      · exact hon3_ne_three 2
      · exact ht2_no3 p z hz
    have hm_all : (unrelUnstructLTS ({3} : Finset (Fin 4))).CanReach st u2 :=
      hg_canReach_trans (hg_canReach_single ht0)
        (hg_canReach_trans hu0
          (hg_canReach_trans (hg_canReach_single ht1)
            (hg_canReach_trans hu1 (hg_canReach_trans (hg_canReach_single ht2) hu2))))
    refine ⟨u2, hm_all, ?_, ?_,
      fun r z hz ↦ hu2_sub r (ht2_sub r (hu1_sub r (ht1_sub r (hu0_sub r (ht0_sub r hz))))),
      hu2_no3⟩
    · intro i p hp
      fin_cases i
      · exact hu2_sub p (ht2_sub p (hu1_sub p (ht1_sub p (hu0_all p hp))))
      · exact hu2_sub p (ht2_sub p (hu1_all p hp))
      · exact hu2_all p hp
    · intro i
      rw [hu2_l, hl2, hu1_l, hl1, hu0_l, hl0]
      fin_cases i <;> simp [hon3]
  obtain ⟨g0_s, hg0_t, hg0_d, hg0_l⟩ := hgen unrelUnstructInit 0 (unrelUnstructInit_lastCreated _)
  obtain ⟨g0_b, hg0_bm, hg0_all, hg0_sub, hg0_or, hg0_bl⟩ := hbcast_hon g0_s (hon3 0) (hg0 0)
    (by rw [hg0_d]; simp) (fun _ _ _ hu ↦ by cases hu)
  obtain ⟨g1_s, hg1_t, hg1_d, hg1_l⟩ := hgen g0_b 1
    (by rw [hg0_bl, hg0_l]; simp [hon3])
  obtain ⟨g1_b, hg1_bm, hg1_all, hg1_sub, hg1_or, hg1_bl⟩ := hbcast_hon g1_s (hon3 1) (hg0 1)
    (by rw [hg1_d]; simp) (fun _ _ _ hu ↦ by cases hu)
  obtain ⟨g2_s, hg2_t, hg2_d, hg2_l⟩ := hgen g1_b 2
    (by rw [hg1_bl, hg1_l, hg0_bl, hg0_l]; simp [hon3])
  obtain ⟨s0, hs0_bm, hs0_all, hs0_sub, hs0_or, hs0_bl⟩ := hbcast_hon g2_s (hon3 2) (hg0 2)
    (by rw [hg2_d]; simp) (fun _ _ _ hu ↦ by cases hu)
  have hm_s0 : (unrelUnstructLTS ({3} : Finset (Fin 4))).CanReach unrelUnstructInit s0 :=
    hg_canReach_trans (hg_canReach_single hg0_t)
      (hg_canReach_trans hg0_bm
        (hg_canReach_trans (hg_canReach_single hg1_t)
          (hg_canReach_trans hg1_bm (hg_canReach_trans (hg_canReach_single hg2_t) hs0_bm))))
  have hg1_s_sub : ∀ r, g0_b.dag r ⊆ g1_s.dag r := fun r z hz ↦ by
    rw [hg1_d]; split_ifs
    · exact Set.mem_insert_of_mem _ hz
    · exact hz
  have hg2_s_sub : ∀ r, g1_b.dag r ⊆ g2_s.dag r := fun r z hz ↦ by
    rw [hg2_d]; split_ifs
    · exact Set.mem_insert_of_mem _ hz
    · exact hz
  have hs0_gen : ∀ i : Fin 3, ∀ p : Fin 4, p ≠ 3 → hg0 i ∈ s0.dag p := by
    intro i p hp
    fin_cases i
    · exact hs0_sub p (hg2_s_sub p (hg1_sub p (hg1_s_sub p (hg0_all p hp))))
    · exact hs0_sub p (hg2_s_sub p (hg1_all p hp))
    · exact hs0_all p hp
  have hs0_last : ∀ i : Fin 3, s0.lastCreated (hon3 i) = some (hg0 i) := by
    intro i; rw [hs0_bl, hg2_l, hg1_bl, hg1_l, hg0_bl, hg0_l]; fin_cases i <;> simp [hon3]
  have hs0_no3 : ∀ p, ∀ z ∈ s0.dag p, z.creator ≠ 3 := by
    have hg0_no3 : ∀ p, ∀ z ∈ g0_b.dag p, z.creator ≠ 3 := by
      intro p z hz
      rcases hg0_or p z hz with rfl | hz1
      · exact hon3_ne_three 0
      · rw [hg0_d] at hz1; split_ifs at hz1
        · rcases hz1 with rfl | hz2
          · exact hon3_ne_three 0
          · simp at hz2
        · simp at hz1
    have hg1_no3 : ∀ p, ∀ z ∈ g1_b.dag p, z.creator ≠ 3 := by
      intro p z hz
      rcases hg1_or p z hz with rfl | hz1
      · exact hon3_ne_three 1
      · rw [hg1_d] at hz1; split_ifs at hz1
        · rcases hz1 with rfl | hz2
          · exact hon3_ne_three 1
          · exact hg0_no3 p z hz2
        · exact hg0_no3 p z hz1
    intro p z hz
    rcases hs0_or p z hz with rfl | hz1
    · exact hon3_ne_three 2
    · rw [hg2_d] at hz1; split_ifs at hz1
      · rcases hz1 with rfl | hz2
        · exact hon3_ne_three 2
        · exact hg1_no3 p z hz2
      · exact hg1_no3 p z hz1
  obtain ⟨sA, hmA, hA_mem, hA_last, hA_sub, hA_no3⟩ := hlayer s0
    (fun i ↦ 10 + i.val) hg0 (fun i ↦ hg0 (nxt3 i))
    hs0_last hs0_gen (fun i ↦ hs0_gen (nxt3 i)) hs0_no3
  obtain ⟨sB, hmB, hB_mem, hB_last, hB_sub, hB_no3⟩ := hlayer sA
    (fun i ↦ 20 + i.val) hgA (fun i ↦ hg0 (nxt3 (nxt3 i)))
    hA_last hA_mem (fun i p hp ↦ hA_sub p (hs0_gen (nxt3 (nxt3 i)) p hp)) hA_no3
  obtain ⟨sC, hmC, hC_mem, hC_last, hC_sub, hC_no3⟩ := hlayer sB
    (fun i ↦ 30 + i.val) hgB (fun i ↦ hgB (nxt3 i))
    hB_last hB_mem (fun i ↦ hB_mem (nxt3 i)) hB_no3
  obtain ⟨sW1, hmW1, hW1_mem, hW1_last, hW1_sub, hW1_no3⟩ := hlayer sC
    (fun i ↦ 40 + i.val) hgC (fun i ↦ hgB (nxt3 (nxt3 i)))
    hC_last hC_mem (fun i p hp ↦ hC_sub p (hB_mem (nxt3 (nxt3 i)) p hp)) hC_no3
  obtain ⟨sD, hmD, hD_mem, hD_last, hD_sub, hD_no3⟩ := hlayer sW1
    (fun i ↦ 50 + i.val) hgW1 (fun i ↦ hgW1 (nxt3 i))
    hW1_last hW1_mem (fun i ↦ hW1_mem (nxt3 i)) hW1_no3
  obtain ⟨sE, hmE, hE_mem, hE_last, hE_sub, hE_no3⟩ := hlayer sD
    (fun i ↦ 60 + i.val) hgD (fun i ↦ hgW1 (nxt3 (nxt3 i)))
    hD_last hD_mem (fun i p hp ↦ hD_sub p (hW1_mem (nxt3 (nxt3 i)) p hp)) hD_no3
  obtain ⟨sF0_t, htF0, hdF0, hlF0⟩ := hevt sE 0 70 (hgE 0) (hgE 1)
    (hE_mem 1 (hon3 0) (hon3_ne_three 0)) (hE_last 0) (hE_mem 0 (hon3 0) (hon3_ne_three 0))
  have hsF0_sub : ∀ r, sE.dag r ⊆ sF0_t.dag r := fun r z hz ↦ by
    rw [hdF0]; split_ifs
    · exact Set.mem_insert_of_mem _ hz
    · exact hz
  have hsF0_no3 : ∀ p, ∀ z ∈ sF0_t.dag p, z.creator ≠ 3 := by
    intro p z hz; rw [hdF0] at hz; split_ifs at hz
    · rcases hz with rfl | hz
      · decide
      · exact hE_no3 p z hz
    · exact hE_no3 p z hz
  obtain ⟨sF0, hmF0, hF0_all, hF0_sub, hF0_or, hF0_l⟩ := hbcast_hon sF0_t 0 hgF0
    (by rw [hdF0]; simp [hgF0, hon3])
    (fun p hp u hu ↦ by
      simp only [hgF0, Vertex.references_mk, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · exact hsF0_sub p (hE_mem 0 p hp)
      · exact hsF0_sub p (hE_mem 1 p hp))
  have hsF0_b_no3 : ∀ p, ∀ z ∈ sF0.dag p, z.creator ≠ 3 := by
    intro p z hz; rcases hF0_or p z hz with rfl | hz
    · decide
    · exact hsF0_no3 p z hz
  obtain ⟨sW2_t, htW2, hdW2, _⟩ := hevt sF0 0 80 hgF0 (hgE 2)
    (hF0_sub 0 (hsF0_sub 0 (hE_mem 2 0 (by decide))))
    (by rw [hF0_l, hlF0]; simp [hon3, hgF0])
    (hF0_all 0 (by decide))
  have hsW2_sub : ∀ r, sF0.dag r ⊆ sW2_t.dag r := fun r z hz ↦ by
    rw [hdW2]; split_ifs
    · exact Set.mem_insert_of_mem _ hz
    · exact hz
  have hsW2_no3 : ∀ p, ∀ z ∈ sW2_t.dag p, z.creator ≠ 3 := by
    intro p z hz; rw [hdW2] at hz; split_ifs at hz
    · rcases hz with rfl | hz
      · decide
      · exact hsF0_b_no3 p z hz
    · exact hsF0_b_no3 p z hz
  obtain ⟨sW2, hmW2, hW2_all, _, hW2_or, _⟩ := hbcast_hon sW2_t 0 hgW2
    (by rw [hdW2]; simp [hgW2, hon3])
    (fun p hp u hu ↦ by
      simp only [hgW2, Vertex.references_mk, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · exact hsW2_sub p (hF0_all p hp)
      · exact hsW2_sub p (hF0_sub p (hsF0_sub p (hE_mem 2 p hp))))
  have hsW2_b_no3 : ∀ p, ∀ z ∈ sW2.dag p, z.creator ≠ 3 := by
    intro p z hz; rcases hW2_or p z hz with rfl | hz
    · decide
    · exact hsW2_no3 p z hz
  have hm_total : (unrelUnstructLTS ({3} : Finset (Fin 4))).CanReach unrelUnstructInit sW2 :=
    hg_canReach_trans hm_s0
      (hg_canReach_trans hmA
        (hg_canReach_trans hmB
          (hg_canReach_trans hmC
            (hg_canReach_trans hmW1
              (hg_canReach_trans hmD
                (hg_canReach_trans hmE
                  (hg_canReach_trans (hg_canReach_single htF0)
                    (hg_canReach_trans hmF0
                      (hg_canReach_trans (hg_canReach_single htW2) hmW2)))))))))
  exact ⟨sW2, hm_total, hW2_all, hsW2_b_no3⟩

private theorem hg_sees_of_mem_ch {sd : UnrelUnstructState (Fin 4) ℕ}
    (hinv : UnrelUnstructInv ({3} : Finset (Fin 4)) sd)
    (hno3 : ∀ p, ∀ z ∈ sd.dag p, z.creator ≠ 3)
    {y x : Vertex (Fin 4) ℕ} (hy : y ∈ sd.dag 0) (hxy : x ∈ y.causalHistory) :
    Sees y x := by
  refine ⟨hxy, fun z₁ hz₁ z₂ hz₂ h1 h2 ↦ ?_⟩
  have hz₁_dag := (hinv.closed 0).mem_of_reaches hy (Vertex.mem_causalHistory_iff_reaches.1 hz₁)
  have hz₂_dag := (hinv.closed 0).mem_of_reaches hy (Vertex.mem_causalHistory_iff_reaches.1 hz₂)
  exact hinv.honest_no_fork 0 0 z₁ hz₁_dag z₂ hz₂_dag
    (by simpa using hno3 0 z₁ hz₁_dag) (h1.trans h2.symm)

private theorem lift_unrelUnstruct_to_hashgraph
    {s₁ s₂ : UnrelUnstructState (Fin 4) ℕ} {o₁ : VVState (Fin 4) (Witness (Fin 4) ℕ)}
    (hm : (unrelUnstructLTS ({3} : Finset (Fin 4))).CanReach s₁ s₂) :
    ∃ o₂, (hashgraphLTS ({3} : Finset (Fin 4)) 1 (fun _ ↦ false) (fun _ ↦ true)).CanReach
        ⟨s₁, o₁⟩ ⟨s₂, o₂⟩ ∧
      o₂.decidedFrames = o₁.decidedFrames ∧
      o₂.famousWitnesses = o₁.famousWitnesses ∧
      o₂.faulty = o₁.faulty := by
  rcases hm with ⟨μs, hmtr⟩
  induction hmtr generalizing o₁ with
  | refl => exact ⟨o₁, LTS.CanReach.refl _ _, rfl, rfl, rfl⟩
  | @stepL _ a _ _ _ htr _ ih =>
    cases a with
    | honestCreateGenesis p b =>
      let o_mid := vvUpdateForVertex 1 p (Vertex.mk 0 p b []) o₁
      obtain ⟨hd, hf, hfa⟩ := vvUpdateForVertex_preserves 1 p (Vertex.mk 0 p b []) o₁
      obtain ⟨o₂, hm₂, hd₂, hf₂, hfa₂⟩ := ih (o₁ := o_mid)
      exact ⟨o₂,
        hg_canReach_trans
          (hg_canReach_single (hashgraphLTS_tr_honestCreateGenesis (s := ⟨_, o₁⟩)
            (s' := ⟨_, o_mid⟩) htr rfl))
          hm₂,
        hd₂.trans hd, hf₂.trans hf, hfa₂.trans hfa⟩
    | honestCreateEvent p b other =>
      rcases (unrelUnstructStep_honestCreateEvent_iff.1 (unrelUnstructLTS_tr_iff.1 htr)) with
        ⟨hpF, hoth, sp, hlast, hsp, hdag_eq⟩
      let o_mid := vvUpdateForVertex 1 p (Vertex.mk 0 p b [sp, other]) o₁
      obtain ⟨hd, hf, hfa⟩ := vvUpdateForVertex_preserves 1 p (Vertex.mk 0 p b [sp, other]) o₁
      obtain ⟨o₂, hm₂, hd₂, hf₂, hfa₂⟩ := ih (o₁ := o_mid)
      exact ⟨o₂,
        hg_canReach_trans
          (hg_canReach_single (hashgraphLTS_tr_honestCreateEvent (s := ⟨_, o₁⟩)
            (s' := ⟨_, o_mid⟩) hpF hoth hlast hsp hdag_eq rfl))
          hm₂,
        hd₂.trans hd, hf₂.trans hf, hfa₂.trans hfa⟩
    | receive p v q =>
      let o_mid := vvUpdateForVertex 1 p v o₁
      obtain ⟨hd, hf, hfa⟩ := vvUpdateForVertex_preserves 1 p v o₁
      obtain ⟨o₂, hm₂, hd₂, hf₂, hfa₂⟩ := ih (o₁ := o_mid)
      exact ⟨o₂,
        hg_canReach_trans
          (hg_canReach_single (hashgraphLTS_tr_receive (s := ⟨_, o₁⟩) (s' := ⟨_, o_mid⟩) htr rfl))
          hm₂,
        hd₂.trans hd, hf₂.trans hf, hfa₂.trans hfa⟩
    | faultyAdd p v =>
      let o_mid := vvUpdateForVertex 1 p v o₁
      obtain ⟨hd, hf, hfa⟩ := vvUpdateForVertex_preserves 1 p v o₁
      obtain ⟨o₂, hm₂, hd₂, hf₂, hfa₂⟩ := ih (o₁ := o_mid)
      exact ⟨o₂,
        hg_canReach_trans
          (hg_canReach_single (hashgraphLTS_tr_faultyAdd (s := ⟨_, o₁⟩)
            (s' := ⟨_, o_mid⟩) htr rfl))
          hm₂,
        hd₂.trans hd, hf₂.trans hf, hfa₂.trans hfa⟩

/-- **Protocol 5 (Hashgraph) Non-Vacuity & Genuine Byzantine Fork Separation Witness**:
there exists a reachable state `s` of `hashgraphLTS` on `Fin 4` (`f = 1`, `F = {3}`, `3 * f < n`,
`F.card ≤ f`) where:
1. Faulty process `3` genuinely forks (`fork₁ ≠ fork₂`, both created by `3`, causally incomparable,
   and both present in honest process `0`'s DAG `s.dagState.dag 0`).
2. Honest processes build frame-0, frame-1, and frame-2 witnesses; processes `0` and `1` decide
   frame `0` via Virtual Voting over `Witness P B`, agree on a non-empty famous witness set,
   deliver non-empty blocks, and satisfy `hashgraph_bab_safety`. -/
theorem hashgraph_nonvacuous_with_fork :
    ∃ (s : HashgraphState (Fin 4) ℕ) (fork₁ fork₂ : Vertex (Fin 4) ℕ),
      ReachableFrom (hashgraphLTS ({3} : Finset (Fin 4)) 1 (fun _ ↦ false) (fun _ ↦ true))
        (· = hashgraphInit {3}) s ∧
      fork₁ ≠ fork₂ ∧
      fork₁.creator = 3 ∧
      fork₂.creator = 3 ∧
      fork₁ ∉ fork₂.causalHistory ∧
      fork₂ ∉ fork₁.causalHistory ∧
      fork₁ ∈ s.dagState.dag 0 ∧
      fork₂ ∈ s.dagState.dag 0 ∧
      s.ordState.decidedFrames 0 0 = true ∧
      s.ordState.decidedFrames 1 0 = true ∧
      (s.ordState.famousWitnesses 0 0).Nonempty ∧
      s.ordState.famousWitnesses 0 0 = s.ordState.famousWitnesses 1 0 ∧
      deliverUpTo Vertex.causalHistory (fun u v ↦ u ∈ v.references)
        (hashgraphAnchor s 0) 1 ≠ [] := by
  obtain ⟨sd, hmd, hW2_all, hno3⟩ := hg_build_honest_trace
  have hinv_sd : UnrelUnstructInv ({3} : Finset (Fin 4)) sd :=
    unrelUnstruct_reachable_inv {3} (ReachableFrom.of_canReach rfl hmd)
  have hsees : ∀ {y x : Vertex (Fin 4) ℕ}, y ∈ sd.dag 0 → x ∈ y.causalHistory → Sees y x :=
    fun hy hxy ↦ hg_sees_of_mem_ch hinv_sd hno3 hy hxy
  have hW2_in0 : hgW2 ∈ sd.dag 0 := hW2_all 0 (by decide)
  have hE_in0 : ∀ i : Fin 3, hgE i ∈ sd.dag 0 := fun i ↦
    (hinv_sd.closed 0).mem_of_reaches hW2_in0
      (Vertex.mem_causalHistory_iff_reaches.1 (hgE_in_hgW2 i))
  have hW1_in0 : ∀ i : Fin 3, hgW1 i ∈ sd.dag 0 := fun i ↦
    (hinv_sd.closed 0).mem_of_reaches (hE_in0 0)
      (Vertex.mem_causalHistory_iff_reaches.1 (hgW1_in_hgE 0 i))
  have hB_in0 : ∀ i : Fin 3, hgB i ∈ sd.dag 0 := fun i ↦
    (hinv_sd.closed 0).mem_of_reaches (hW1_in0 0)
      (Vertex.mem_causalHistory_iff_reaches.1 (hgB_in_hgW1 0 i))
  have hW1_ss : ∀ i j : Fin 3, StronglySees 1 (hgW1 i) (hg0 j) := by
    intro i j
    have hsub : ({0, 1, 2} : Finset (Fin 4)) ⊆ Finset.univ.filter (fun w : Fin 4 ↦
        ∃ z ∈ (hgW1 i).causalHistory, z.creator = w ∧ Sees z (hg0 j)) := by
      intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hw_ex : ∃ k : Fin 3, hon3 k = w := by
        fin_cases w
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · simp at hw
      rcases hw_ex with ⟨k, rfl⟩
      exact ⟨hgB k, hgB_in_hgW1 i k, rfl, hsees (hB_in0 k) (hg0_in_hgB k j)⟩
    exact le_trans (by decide) (Finset.card_le_card hsub)
  have hW1_frame : ∀ i : Fin 3, witnessFrame 1 (hgW1 i) = 1 := by
    intro i
    rw [witnessFrame_eq_of_references_ne_nil 1 (by simp [hgW1])]
    have hm : ((hgW1 i).references.map (witnessFrame 1)).foldr max 0 = 0 := by
      simp [hgW1, hgC_frame, hgB_frame]
    rw [hm]
    have hsub : ({0, 1, 2} : Finset (Fin 4)) ⊆ Finset.univ.filter (fun w : Fin 4 ↦
        ∃ u ∈ (hgW1 i).causalHistory, u ≠ hgW1 i ∧ u.creator = w ∧ witnessFrame 1 u = 0 ∧
          IsWitness 1 u ∧ StronglySees 1 (hgW1 i) u) := by
      intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hw_ex : ∃ k : Fin 3, hon3 k = w := by
        fin_cases w
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · simp at hw
      rcases hw_ex with ⟨k, rfl⟩
      have hne : hg0 k ≠ hgW1 i := by intro h; simp [hg0, hgW1] at h
      exact ⟨hg0 k, Vertex.mem_causalHistory_trans (hgB_in_hgW1 i 0) (hg0_in_hgB 0 k),
        hne, rfl, hg0_frame k, hg0_isWitness k, hW1_ss i k⟩
    split_ifs with hge
    · rfl
    · exfalso
      exact hge (le_trans (by decide : Fintype.card (Fin 4) - 1 ≤ ({0, 1, 2} : Finset (Fin 4)).card)
        (Finset.card_le_card hsub))
  have hW1_isWit : ∀ i : Fin 3, IsWitness 1 (hgW1 i) := by
    intro i u hu hne _
    rw [hW1_frame i, hgW1_strict_frame_zero hu hne]
    omega
  have hD_nn_below : ∀ i : Fin 3, ∀ z ∈ (hgD i).causalHistory,
      z.creator = hon3 (nxt3 (nxt3 i)) → witnessFrame 1 z = 0 := by
    intro i z hz hzc
    rcases Vertex.mem_causalHistory_cases hz with rfl | ⟨w, hw, hzw⟩
    · have : i = nxt3 (nxt3 i) := hon3_inj hzc; fin_cases i <;> simp_all [nxt3]
    · simp only [hgD, Vertex.references_mk, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · have hne : z ≠ hgW1 i := by
          intro heq; rw [heq] at hzc
          have : i = nxt3 (nxt3 i) := hon3_inj hzc; fin_cases i <;> simp_all [nxt3]
        exact hgW1_strict_frame_zero hzw hne
      · have hne : z ≠ hgW1 (nxt3 i) := by
          intro heq; rw [heq] at hzc
          have : nxt3 i = nxt3 (nxt3 i) := hon3_inj hzc; fin_cases i <;> simp_all [nxt3]
        exact hgW1_strict_frame_zero hzw hne
  have hE_nn_no_W1 : ∀ i : Fin 3, ∀ z ∈ (hgE i).causalHistory,
      z.creator = hon3 (nxt3 (nxt3 i)) →
      ∀ u ∈ z.causalHistory, u.creator = hon3 i → witnessFrame 1 u = 0 := by
    intro i z hz hzc u huz huc
    rcases Vertex.mem_causalHistory_cases hz with rfl | ⟨w, hw, hzw⟩
    · have : i = nxt3 (nxt3 i) := hon3_inj hzc; fin_cases i <;> simp_all [nxt3]
    · simp only [hgE, Vertex.references_mk, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · have hzf : witnessFrame 1 z = 0 := hD_nn_below i z hzw hzc
        have hle := witnessFrame_le_of_mem_causalHistory 1 huz
        omega
      · have hu_in : u ∈ (hgW1 (nxt3 (nxt3 i))).causalHistory :=
          Vertex.mem_causalHistory_trans hzw huz
        have hne : u ≠ hgW1 (nxt3 (nxt3 i)) := by
          intro heq; rw [heq] at huc
          have : nxt3 (nxt3 i) = i := hon3_inj huc; fin_cases i <;> simp_all [nxt3]
        exact hgW1_strict_frame_zero hu_in hne
  have hF0_two_no_W1_0 : ∀ z ∈ hgF0.causalHistory, z.creator = 2 →
      ∀ u ∈ z.causalHistory, u.creator = 0 → witnessFrame 1 u = 0 := by
    intro z hz hzc u huz huc
    rcases Vertex.mem_causalHistory_cases hz with rfl | ⟨w, hw, hzw⟩
    · simp [hgF0] at hzc
    · simp only [hgF0, Vertex.references_mk, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact hE_nn_no_W1 0 z hzw hzc u huz huc
      · rcases Vertex.mem_causalHistory_cases hzw with rfl | ⟨w', hw', hzw'⟩
        · simp [hgE, hon3] at hzc
        · simp only [hgE, Vertex.references_mk, List.mem_cons, List.not_mem_nil, or_false] at hw'
          rcases hw' with rfl | rfl
          · rcases Vertex.mem_causalHistory_cases hzw' with rfl | ⟨w'', hw'', hzw''⟩
            · simp [hgD, hon3] at hzc
            · simp only [hgD, Vertex.references_mk, List.mem_cons, List.not_mem_nil,
                or_false] at hw''
              rcases hw'' with rfl | rfl
              · have hne : z ≠ hgW1 1 := by
                  intro heq; rw [heq] at hzc; simp [hgW1, hon3] at hzc
                have hzf := hgW1_strict_frame_zero hzw'' hne
                have hle := witnessFrame_le_of_mem_causalHistory 1 huz
                omega
              · have hu_in : u ∈ (hgW1 2).causalHistory := Vertex.mem_causalHistory_trans hzw'' huz
                have hne : u ≠ hgW1 2 := by
                  intro heq; rw [heq] at huc; simp [hgW1, hon3] at huc
                exact hgW1_strict_frame_zero hu_in hne
          · have hne : z ≠ hgW1 0 := by intro heq; rw [heq] at hzc; simp [hgW1, hon3] at hzc
            have hzf := hgW1_strict_frame_zero hzw' hne
            have hle := witnessFrame_le_of_mem_causalHistory 1 huz
            omega
  have hD_frame : ∀ i : Fin 3, witnessFrame 1 (hgD i) = 1 := by
    intro i
    refine witnessFrame_eq_of_subset_two (by simp [hgD]) (by simp [hgD, hW1_frame])
      (a := hon3 i) (b := hon3 (nxt3 i)) ?_
    rintro w ⟨u, hu, _, huc, huf, _, _⟩
    have hDE : hgD i ∈ (hgE i).causalHistory :=
      Vertex.mem_causalHistory_of_mem_references (by simp [hgE])
    have hw3 : w ≠ 3 := huc ▸ hgE_no_three (Vertex.mem_causalHistory_trans hDE hu)
    have hwnn : w ≠ hon3 (nxt3 (nxt3 i)) := by
      intro heq; have := hD_nn_below i u hu (huc.trans heq); omega
    exact fin4_ne_three_ne_nn hw3 hwnn
  have hE_frame : ∀ i : Fin 3, witnessFrame 1 (hgE i) = 1 := by
    intro i
    refine witnessFrame_eq_of_subset_two (by simp [hgE]) (by simp [hgE, hD_frame, hW1_frame])
      (a := hon3 (nxt3 i)) (b := hon3 (nxt3 (nxt3 i))) ?_
    rintro w ⟨u, hu, _, huc, huf, _, hss⟩
    have hw3 : w ≠ 3 := huc ▸ hgE_no_three hu
    have hwi : w ≠ hon3 i := by
      intro heq
      refine not_stronglySees_of_subset_two (a := hon3 i) (b := hon3 (nxt3 i)) ?_ hss
      rintro w' ⟨z, hz, hzc, hzsees⟩
      have hw'3 : w' ≠ 3 := hzc ▸ hgE_no_three hz
      have hw'nn : w' ≠ hon3 (nxt3 (nxt3 i)) := by
        intro heq'
        have := hE_nn_no_W1 i z hz (hzc.trans heq') u hzsees.1 (huc.trans heq)
        omega
      exact fin4_ne_three_ne_nn hw'3 hw'nn
    exact fin4_ne_three_ne_hon3 hw3 hwi
  have hF0_frame : witnessFrame 1 hgF0 = 1 := by
    refine witnessFrame_eq_of_subset_two (by simp [hgF0]) (by simp [hgF0, hE_frame])
      (a := (1 : Fin 4)) (b := (2 : Fin 4)) ?_
    rintro w ⟨u, hu, _, huc, huf, _, hss⟩
    have hw3 : w ≠ 3 := huc ▸ hgW2_no_three
      (Vertex.mem_causalHistory_trans
        (Vertex.mem_causalHistory_of_mem_references (by simp [hgW2])) hu)
    have hw0 : w ≠ 0 := by
      intro heq
      refine not_stronglySees_of_subset_two (a := (0 : Fin 4)) (b := (1 : Fin 4)) ?_ hss
      rintro w' ⟨z, hz, hzc, hzsees⟩
      have hw'3 : w' ≠ 3 := hzc ▸ hgW2_no_three
        (Vertex.mem_causalHistory_trans
          (Vertex.mem_causalHistory_of_mem_references (by simp [hgW2])) hz)
      have hw'2 : w' ≠ 2 := by
        intro heq'
        have := hF0_two_no_W1_0 z hz (hzc.trans heq') u hzsees.1 (huc.trans heq)
        omega
      fin_cases w' <;> simp_all
    fin_cases w <;> simp_all
  have hW2_ss : ∀ j : Fin 3, StronglySees 1 hgW2 (hgW1 j) := by
    intro j
    have hsub : ({0, 1, 2} : Finset (Fin 4)) ⊆ Finset.univ.filter (fun w : Fin 4 ↦
        ∃ z ∈ hgW2.causalHistory, z.creator = w ∧ Sees z (hgW1 j)) := by
      intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hw_ex : ∃ k : Fin 3, hon3 k = w := by
        fin_cases w
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · simp at hw
      rcases hw_ex with ⟨k, rfl⟩
      exact ⟨hgE k, hgE_in_hgW2 k, rfl, hsees (hE_in0 k) (hgW1_in_hgE k j)⟩
    exact le_trans (by decide : Fintype.card (Fin 4) - 1 ≤ ({0, 1, 2} : Finset (Fin 4)).card)
      (Finset.card_le_card hsub)
  have hW2_frame : witnessFrame 1 hgW2 = 2 := by
    rw [witnessFrame_eq_of_references_ne_nil 1 (by simp [hgW2])]
    have hm : (hgW2.references.map (witnessFrame 1)).foldr max 0 = 1 := by
      simp [hgW2, hF0_frame, hE_frame]
    rw [hm]
    have hsub : ({0, 1, 2} : Finset (Fin 4)) ⊆ Finset.univ.filter (fun w : Fin 4 ↦
        ∃ u ∈ hgW2.causalHistory, u ≠ hgW2 ∧ u.creator = w ∧ witnessFrame 1 u = 1 ∧
          IsWitness 1 u ∧ StronglySees 1 hgW2 u) := by
      intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hw_ex : ∃ k : Fin 3, hon3 k = w := by
        fin_cases w
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · simp at hw
      rcases hw_ex with ⟨k, rfl⟩
      have hne : hgW1 k ≠ hgW2 := by intro h; simp [hgW1, hgW2] at h; omega
      exact ⟨hgW1 k, Vertex.mem_causalHistory_trans (hgE_in_hgW2 0) (hgW1_in_hgE 0 k),
        hne, rfl, hW1_frame k, hW1_isWit k, hW2_ss k⟩
    split_ifs with hge
    · rfl
    · exfalso
      exact hge (le_trans (by decide : Fintype.card (Fin 4) - 1 ≤ ({0, 1, 2} : Finset (Fin 4)).card)
        (Finset.card_le_card hsub))
  have hW2_isWit : IsWitness 1 hgW2 := by
    intro u hu hne _
    rw [hW2_frame]
    rcases Vertex.mem_causalHistory_cases hu with rfl | ⟨w, hw, huw⟩
    · exact absurd rfl hne
    · have hle := witnessFrame_le_of_mem_causalHistory 1 huw
      simp only [hgW2, Vertex.references_mk, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · rw [hF0_frame] at hle; omega
      · rw [hE_frame] at hle; omega
  obtain ⟨od, hm0', hdec0, _, hfau0⟩ := lift_unrelUnstruct_to_hashgraph (o₁ := vvInit {3}) hmd
  have hm0 : (hashgraphLTS ({3} : Finset (Fin 4)) 1 (fun _ ↦ false) (fun _ ↦ true)).CanReach
      (hashgraphInit {3}) ⟨sd, od⟩ := by
    rw [hashgraphInit_eq]; exact hm0'
  let s0 : HashgraphState (Fin 4) ℕ := ⟨sd, od⟩
  have hr0 : ReachableFrom (hashgraphLTS ({3} : Finset (Fin 4)) 1 (fun _ ↦ false) (fun _ ↦ true))
      (· = hashgraphInit {3}) s0 := ReachableFrom.of_canReach rfl hm0
  have hinv0 := hr0.invariant (fun _ h ↦ h ▸ hashgraphInv_init {3} 1) (hashgraphInv_trInv {3} 1 _ _)
  have hr_vv0 := (hashgraph_refines_vv (B := ℕ) (F := ({3} : Finset (Fin 4))) (f := 1)
    (fun _ ↦ false) (fun _ ↦ true) hg_thresh hg_card_F_le).maps_reachable hr0
  have hvv_inv0 := vv_reachable_inv hg_thresh {3} hr_vv0
  let w0 : Fin 3 → Witness (Fin 4) ℕ := fun i ↦ Witness.ofVertex 1 (hg0 i)
  let w1 : Fin 3 → Witness (Fin 4) ℕ := fun i ↦ Witness.ofVertex 1 (hgW1 i)
  let w2 : Witness (Fin 4) ℕ := Witness.ofVertex 1 hgW2
  have hw2_mem : ∀ p : Fin 4, p ≠ 3 → w2 ∈ od.nodeDAG p := by
    intro p hp
    exact (hinv0.nodeDAG_iff p w2).2
      ⟨by simpa [w2] using hW2_all p hp, by simpa [w2] using hW2_isWit, by simp [w2]⟩
  have hw1_mem : ∀ p : Fin 4, p ≠ 3 → ∀ i : Fin 3, w1 i ∈ od.nodeDAG p := by
    intro p hp i
    have hmem_dag : hgW1 i ∈ sd.dag p :=
      (hinv_sd.closed p).mem_of_reaches (hW2_all p hp)
        (Vertex.mem_causalHistory_iff_reaches.1
          (Vertex.mem_causalHistory_trans (hgE_in_hgW2 0) (hgW1_in_hgE 0 i)))
    exact (hinv0.nodeDAG_iff p (w1 i)).2
      ⟨by simpa [w1] using hmem_dag, by simpa [w1] using hW1_isWit i, by simp [w1]⟩
  have hw1_in_w2 : ∀ i : Fin 3, w1 i ∈ (hashgraphView (Fin 4) ℕ 1).refs w2 := by
    intro i
    simp only [hashgraphView_refs, Witness.mem_stronglysees_iff, w1, w2, Witness.ofVertex_vertex,
      and_true]
    exact ⟨Vertex.mem_causalHistory_trans (hgE_in_hgW2 0) (hgW1_in_hgE 0 i),
      hW1_isWit i, hW2_ss i⟩
  have hw0_in_w1 : ∀ i j : Fin 3, w0 j ∈ (hashgraphView (Fin 4) ℕ 1).refs (w1 i) := by
    intro i j
    simp only [hashgraphView_refs, Witness.mem_stronglysees_iff, w0, w1, Witness.ofVertex_vertex,
      and_true]
    exact ⟨Vertex.mem_causalHistory_trans (hgB_in_hgW1 i 0) (hg0_in_hgB 0 j),
      hg0_isWitness j, hW1_ss i j⟩
  have hdec_true : ∀ o : Fin 4, o ≠ 3 →
      vvDecides (hashgraphView (Fin 4) ℕ 1) 1 (fun _ ↦ false) (fun _ ↦ true) 0 o w2 =
        some true := by
    intro o ho
    have ho_ex : ∃ j : Fin 3, hon3 j = o := by
      fin_cases o
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact absurd rfl ho
    rcases ho_ex with ⟨j, rfl⟩
    apply vvDecides_eq_some_true_base (by simp [w2, hW2_frame]) (by rfl)
    have hsub : ({0, 1, 2} : Finset (Fin 4)) ⊆ Finset.univ.filter (fun w : Fin 4 ↦
        ∃ u ∈ (hashgraphView (Fin 4) ℕ 1).refs w2,
          (hashgraphView (Fin 4) ℕ 1).frame u = 0 + 1 ∧
          (hashgraphView (Fin 4) ℕ 1).source u = w ∧
          ∃ x ∈ (hashgraphView (Fin 4) ℕ 1).refs u,
            (hashgraphView (Fin 4) ℕ 1).frame x = 0 ∧
            (hashgraphView (Fin 4) ℕ 1).source x = hon3 j) := by
      intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hw_ex : ∃ k : Fin 3, hon3 k = w := by
        fin_cases w
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · simp at hw
      rcases hw_ex with ⟨k, rfl⟩
      exact ⟨w1 k, hw1_in_w2 k, by simp [w1, hW1_frame], by simp [w1, hgW1],
        w0 j, hw0_in_w1 k j, by simp [w0, hg0_frame], by simp [w0, hg0]⟩
    exact le_trans (by decide) (Finset.card_le_card hsub)
  have hdec_false :
      vvDecides (hashgraphView (Fin 4) ℕ 1) 1 (fun _ ↦ false) (fun _ ↦ true) 0 3 w2 =
        some false := by
    apply vvDecides_eq_some_false_base (by decide) (by simp [w2, hW2_frame]) (by rfl)
    · intro u hu _
      rintro ⟨x, hx, _, hxs⟩
      simp only [hashgraphView_refs, Witness.mem_stronglysees_iff, w2,
        Witness.ofVertex_vertex] at hu
      simp only [hashgraphView_refs, Witness.mem_stronglysees_iff] at hx
      have hx_ch : x.vertex ∈ hgW2.causalHistory := Vertex.mem_causalHistory_trans hu.1 hx.1
      have hxc : x.vertex.creator = 3 := by
        have hxof := hx.2.2.2
        have : x.source = x.vertex.creator := by
          conv_lhs => rw [hxof]
          exact Witness.ofVertex_source 1 x.vertex
        simpa [hashgraphView_source, this] using hxs
      exact hgW2_no_three hx_ch hxc
    · have hsub : ({0, 1, 2} : Finset (Fin 4)) ⊆ Finset.univ.filter (fun w : Fin 4 ↦
          ∃ u ∈ (hashgraphView (Fin 4) ℕ 1).refs w2,
            (hashgraphView (Fin 4) ℕ 1).frame u = 0 + 1 ∧
              (hashgraphView (Fin 4) ℕ 1).source u = w) := by
        intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hw_ex : ∃ k : Fin 3, hon3 k = w := by
          fin_cases w
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩
          · simp at hw
        rcases hw_ex with ⟨k, rfl⟩
        exact ⟨w1 k, hw1_in_w2 k, by simp [w1, hW1_frame], by simp [w1, hgW1]⟩
      exact le_trans (by decide) (Finset.card_le_card hsub)
  let fam : Finset (Witness (Fin 4) ℕ) := {w0 0, w0 1, w0 2}
  have hdec_guard : ∀ p : Fin 4, p ≠ 3 →
      (∀ o : Fin 4, ∃ v ∈ od.nodeDAG p,
        (vvDecides (hashgraphView (Fin 4) ℕ 1) 1 (fun _ ↦ false) (fun _ ↦ true) 0 o v).isSome) ∧
      (∀ x : Witness (Fin 4) ℕ, x ∈ fam ↔
        ∃ u ∈ od.nodeDAG p, (hashgraphView (Fin 4) ℕ 1).frame u = 0 + 1 ∧
          x ∈ (hashgraphView (Fin 4) ℕ 1).refs u ∧ (hashgraphView (Fin 4) ℕ 1).frame x = 0 ∧
          ∃ v ∈ od.nodeDAG p,
            vvDecides (hashgraphView (Fin 4) ℕ 1) 1 (fun _ ↦ false) (fun _ ↦ true) 0
              ((hashgraphView (Fin 4) ℕ 1).source x) v = some true) := by
    intro p hp
    have hpF : p ∉ od.faulty := by rw [hfau0, vvInit_faulty]; simpa using hp
    refine ⟨fun o ↦ ?_, fun x ↦ ?_⟩
    · refine ⟨w2, hw2_mem p hp, ?_⟩
      by_cases ho : o = 3
      · subst ho; simp [hdec_false]
      · simp [hdec_true o ho]
    · constructor
      · intro hx
        simp only [fam, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact ⟨w1 0, hw1_mem p hp 0, by simp [w1, hW1_frame], hw0_in_w1 0 0,
            by simp [w0, hg0_frame], w2, hw2_mem p hp,
            by simpa [w0, hg0, hon3] using hdec_true 0 (by decide)⟩
        · exact ⟨w1 0, hw1_mem p hp 0, by simp [w1, hW1_frame], hw0_in_w1 0 1,
            by simp [w0, hg0_frame], w2, hw2_mem p hp,
            by simpa [w0, hg0, hon3] using hdec_true 1 (by decide)⟩
        · exact ⟨w1 0, hw1_mem p hp 0, by simp [w1, hW1_frame], hw0_in_w1 0 2,
            by simp [w0, hg0_frame], w2, hw2_mem p hp,
            by simpa [w0, hg0, hon3] using hdec_true 2 (by decide)⟩
      · rintro ⟨u, hu, _, hxu, hxf, vd, hvd, hvdec⟩
        simp only [hashgraphView_source] at hvdec
        by_cases hxs : x.source = 3
        · have hfalse : vvDecides (hashgraphView (Fin 4) ℕ 1) 1 (fun _ ↦ false) (fun _ ↦ true) 0
              x.source w2 = some false := hxs ▸ hdec_false
          have heq := vv_decision_agreement hg_thresh hvv_inv0.ref_consistent hvv_inv0.prev_closed
            hvv_inv0.quorum_degree hpF hpF hvd (hw2_mem p hp) hvdec hfalse
          cases heq
        · have hx_ex : ∃ j : Fin 3, hon3 j = x.source := by
            generalize h : x.source = c at hxs ⊢
            fin_cases c
            · exact ⟨0, rfl⟩
            · exact ⟨1, rfl⟩
            · exact ⟨2, rfl⟩
            · exact absurd rfl hxs
          rcases hx_ex with ⟨j, hj⟩
          have hxeq : x = w0 j :=
            hvv_inv0.ref_consistent.eq_of_refs hpF hpF hu (hw1_mem p hp 0) hxu (hw0_in_w1 0 j)
              (by simpa [w0, hg0_frame] using hxf) (by simp [w0, hg0, hj])
          rw [hxeq]
          fin_cases j <;> simp [fam]
  let o1 : VVState (Fin 4) (Witness (Fin 4) ℕ) := {
    nodeDAG := od.nodeDAG
    decidedFrames := fun q r' ↦ if q = 0 ∧ r' = 0 then true else od.decidedFrames q r'
    famousWitnesses := fun q r' ↦ if q = 0 ∧ r' = 0 then fam else od.famousWitnesses q r'
    faulty := od.faulty
  }
  let s1 : HashgraphState (Fin 4) ℕ := ⟨sd, o1⟩
  have htr1 :
      (hashgraphLTS ({3} : Finset (Fin 4)) 1 (fun _ ↦ false) (fun _ ↦ true)).Tr s0
        (.decideFrame 0 0 fam) s1 :=
    hashgraphLTS_tr_decideFrame rfl
      (vvLTS_tr_decideFrame (by rw [hdec0]; simp) (fun _ ↦ hdec_guard 0 (by decide)) rfl)
  let o2 : VVState (Fin 4) (Witness (Fin 4) ℕ) := {
    nodeDAG := o1.nodeDAG
    decidedFrames := fun q r' ↦ if q = 1 ∧ r' = 0 then true else o1.decidedFrames q r'
    famousWitnesses := fun q r' ↦ if q = 1 ∧ r' = 0 then fam else o1.famousWitnesses q r'
    faulty := o1.faulty
  }
  let s2 : HashgraphState (Fin 4) ℕ := ⟨sd, o2⟩
  have htr2 :
      (hashgraphLTS ({3} : Finset (Fin 4)) 1 (fun _ ↦ false) (fun _ ↦ true)).Tr s1
        (.decideFrame 1 0 fam) s2 :=
    hashgraphLTS_tr_decideFrame rfl
      (vvLTS_tr_decideFrame (by simp [s1, o1, hdec0]) (fun _ ↦ hdec_guard 1 (by decide)) rfl)
  let fork₁ : Vertex (Fin 4) ℕ := Vertex.mk 0 3 901 []
  let fork₂ : Vertex (Fin 4) ℕ := Vertex.mk 0 3 902 []
  have hfork_ne : fork₁ ≠ fork₂ := fun h ↦ by
    have := congrArg Vertex.block h
    simp [fork₁, fork₂] at this
  have hfork_nc1 : fork₁ ∉ fork₂.causalHistory := by
    intro h; rcases Vertex.mem_causalHistory_cases h with heq | ⟨_, hw, _⟩
    · exact hfork_ne heq
    · simp [fork₂] at hw
  have hfork_nc2 : fork₂ ∉ fork₁.causalHistory := by
    intro h; rcases Vertex.mem_causalHistory_cases h with heq | ⟨_, hw, _⟩
    · exact hfork_ne heq.symm
    · simp [fork₁] at hw
  let sd_f1 : UnrelUnstructState (Fin 4) ℕ := {
    dag := fun q ↦ if q = 3 then insert fork₁ (sd.dag q) else sd.dag q
    lastCreated := sd.lastCreated
  }
  have hf1 : (unrelUnstructLTS ({3} : Finset (Fin 4))).Tr sd (.faultyAdd 3 fork₁) sd_f1 := by
    rw [unrelUnstructLTS_tr_iff, unrelUnstructStep_faultyAdd_iff]
    exact ⟨by decide, by simp [fork₁], fun _ hu ↦ by simp [fork₁] at hu, rfl⟩
  let sd_f2 : UnrelUnstructState (Fin 4) ℕ := {
    dag := fun q ↦ if q = 3 then insert fork₂ (sd_f1.dag q) else sd_f1.dag q
    lastCreated := sd_f1.lastCreated
  }
  have hf2 : (unrelUnstructLTS ({3} : Finset (Fin 4))).Tr sd_f1 (.faultyAdd 3 fork₂) sd_f2 := by
    rw [unrelUnstructLTS_tr_iff, unrelUnstructStep_faultyAdd_iff]
    exact ⟨by decide, by simp [fork₂], fun _ hu ↦ by simp [fork₂] at hu, rfl⟩
  let sd_r1 : UnrelUnstructState (Fin 4) ℕ := {
    dag := fun q ↦ if q = 0 then insert fork₁ (sd_f2.dag q) else sd_f2.dag q
    lastCreated := sd_f2.lastCreated
  }
  have hrf1 : (unrelUnstructLTS ({3} : Finset (Fin 4))).Tr sd_f2 (.receive 0 fork₁ 3) sd_r1 := by
    rw [unrelUnstructLTS_tr_iff, unrelUnstructStep_receive_iff]
    refine ⟨fun h ↦ hno3 0 fork₁ (by simpa [sd_f2, sd_f1] using h) rfl,
      by simp [sd_f2, sd_f1], fun _ hu ↦ by simp [fork₁] at hu, rfl⟩
  let sd_r2 : UnrelUnstructState (Fin 4) ℕ := {
    dag := fun q ↦ if q = 0 then insert fork₂ (sd_r1.dag q) else sd_r1.dag q
    lastCreated := sd_r1.lastCreated
  }
  have hrf2 : (unrelUnstructLTS ({3} : Finset (Fin 4))).Tr sd_r1 (.receive 0 fork₂ 3) sd_r2 := by
    rw [unrelUnstructLTS_tr_iff, unrelUnstructStep_receive_iff]
    refine ⟨fun h ↦ by
        simp only [sd_r1, ↓reduceIte, Set.mem_insert_iff] at h
        rcases h with h1 | h2
        · exact hfork_ne h1.symm
        · exact hno3 0 fork₂ (by simpa [sd_f2, sd_f1] using h2) rfl,
      by simp [sd_r1, sd_f2, sd_f1], fun _ hu ↦ by simp [fork₂] at hu, rfl⟩
  have hm_fork : (unrelUnstructLTS ({3} : Finset (Fin 4))).CanReach sd sd_r2 :=
    hg_canReach_trans (hg_canReach_single hf1)
      (hg_canReach_trans (hg_canReach_single hf2)
        (hg_canReach_trans (hg_canReach_single hrf1) (hg_canReach_single hrf2)))
  obtain ⟨o_final, hm_final, hdec_f, hfam_f, _⟩ :=
    lift_unrelUnstruct_to_hashgraph (o₁ := o2) hm_fork
  let s_final : HashgraphState (Fin 4) ℕ := ⟨sd_r2, o_final⟩
  have hreach : ReachableFrom (hashgraphLTS ({3} : Finset (Fin 4)) 1 (fun _ ↦ false) (fun _ ↦ true))
      (· = hashgraphInit {3}) s_final :=
    ReachableFrom.of_canReach rfl
      (hg_canReach_trans hm0
        (hg_canReach_trans (hg_canReach_single htr1)
          (hg_canReach_trans (hg_canReach_single htr2) hm_final)))
  have hdec0_f : s_final.ordState.decidedFrames 0 0 = true := by
    change o_final.decidedFrames 0 0 = true; rw [hdec_f]; simp [o2, o1]
  have hdec1_f : s_final.ordState.decidedFrames 1 0 = true := by
    change o_final.decidedFrames 1 0 = true; rw [hdec_f]; simp [o2]
  have hfam0_f : s_final.ordState.famousWitnesses 0 0 = fam := by
    change o_final.famousWitnesses 0 0 = fam; rw [hfam_f]; simp [o2, o1]
  have hfam1_f : s_final.ordState.famousWitnesses 1 0 = fam := by
    change o_final.famousWitnesses 1 0 = fam; rw [hfam_f]; simp [o2]
  have hanc0 : hashgraphAnchor s_final 0 0 = some (fam.image Witness.vertex) :=
    hashgraphAnchor_eq_some_of_vvAnchor (vvAnchor_eq_some_iff.2 ⟨hdec0_f, hfam0_f⟩)
  have hdeliv_ne :
      deliverUpTo Vertex.causalHistory (fun u v ↦ u ∈ v.references)
        (hashgraphAnchor s_final 0) 1 ≠ [] := by
    intro hemp
    have hmem := mem_deliverUpTo_of_anchor (depEdge := fun u v ↦ u ∈ v.references)
      (by omega : 0 < 1) hanc0
      (Finset.mem_image.2 ⟨w0 0, by simp [fam], Witness.ofVertex_vertex 1 (hg0 0)⟩)
      (Vertex.self_mem_causalHistory _)
    rw [hemp] at hmem
    cases hmem
  exact ⟨s_final, fork₁, fork₂, hreach, hfork_ne, rfl, rfl, hfork_nc1, hfork_nc2,
    by simp [s_final, sd_r2, sd_r1], by simp [s_final, sd_r2],
    hdec0_f, hdec1_f, ⟨w0 0, by rw [hfam0_f]; simp [fam]⟩, hfam0_f.trans hfam1_f.symm, hdeliv_ne⟩

end Papers.arxiv_2407_02167
