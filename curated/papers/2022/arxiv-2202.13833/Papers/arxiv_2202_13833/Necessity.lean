module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohit Tekriwal, Avi Tachna-Fram,
   Jean-Baptiste Jeannin, Manos Kapritsos, Dimitra Panagou, "Formally verified asymptotic
   consensus in robust networks", arXiv:2202.13833 (v1), https://arxiv.org/abs/2202.13833.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_13833.Sufficiency

/-!
# Necessity of $(F + 1, F + 1)$-Robustness and Main Consensus Theorem

This module formalizes the counterexample construction and proof of necessity (Lemma 3 /
`necessity_proof`) as well as the main equivalence theorem (`Theorem 1` / `F_total_consensus`)
for the W-MSR algorithm under the $F$-total malicious threat model from
Tekriwal, Tachna-Fram, Jeannin, Kapritsos, and Panagou,
*Formally verified asymptotic consensus in robust networks* (`arXiv:2202.13833v1`).

## Main declarations

- `Papers.arxiv_2202_13833.necessity`
- `Papers.arxiv_2202_13833.wmsr_theorem`
- `Papers.arxiv_2202_13833.completeFourDigraph_wmsr_consensus`

## Source correspondence

- `samplepaper.tex`:
  - Section 3.3 (, Lemma 3 / `necessity_proof`) and Appendix D: `necessity`.
  - Section 3.4 (Theorem 1 / `F_total_consensus`): `wmsr_theorem`.
  - Section 2.3 (Figure 1(a)) & Section 3.4: `completeFourDigraph_wmsr_consensus`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2202_13833

open Finset Filter

section CounterexampleConstruction

variable {V : Type*} [Fintype V]

private noncomputable def ceAdv (D : Digraph V) (F : ℕ) (S₁ S₂ : Finset V) : Finset V := by
  classical exact boundarySet D S₁ (F + 1) ∪ boundarySet D S₂ (F + 1)

private noncomputable def ceInit (S₁ S₂ : Finset V) (i : V) : ℝ := by
  classical exact if i ∈ S₁ then 0 else if i ∈ S₂ then 1 else 1 / 2

private noncomputable def ceMal (S₁ : Finset V) (_ : ℕ) (i : V) : ℝ := by
  classical exact if i ∈ S₁ then 0 else 1

private noncomputable def ceState (D : Digraph V) (F : ℕ) (S₁ S₂ : Finset V) : ℕ → V → ℝ
  | 0, i => ceInit S₁ S₂ i
  | t + 1, i => by
    classical
    exact if i ∈ ceAdv D F S₁ S₂ then ceMal S₁ t i
      else (∑ j ∈ retainedNeighbors D F (ceState D F S₁ S₂ t) i, ceState D F S₁ S₂ t j) /
        ((retainedNeighbors D F (ceState D F S₁ S₂ t) i).card : ℝ)

private noncomputable def ceWeights (D : Digraph V) (F : ℕ) (S₁ S₂ : Finset V)
    (t : ℕ) (i j : V) : ℝ := by
  classical
  exact if j ∈ retainedNeighbors D F (ceState D F S₁ S₂ t) i then
    1 / ((retainedNeighbors D F (ceState D F S₁ S₂ t) i).card : ℝ)
  else 0

private lemma state_eq_ceState (D : Digraph V) (F : ℕ) (S₁ S₂ : Finset V) (t : ℕ) :
    state D F (ceAdv D F S₁ S₂) (ceMal S₁) (ceInit S₁ S₂) (ceWeights D F S₁ S₂) t =
      ceState D F S₁ S₂ t := by
  classical
  induction t with
  | zero => rfl
  | succ t ih =>
    ext i
    by_cases hadv : i ∈ ceAdv D F S₁ S₂
    · rw [state_succ_of_mem_adv hadv t]
      simp [ceState, hadv]
    · rw [state_succ_of_mem_normalNodes (mem_normalNodes_iff.mpr hadv) t, ih]
      simp only [ceState, hadv, ↓reduceIte]
      let incl := retainedNeighbors D F (ceState D F S₁ S₂ t) i
      calc
        ∑ j ∈ incl, ceWeights D F S₁ S₂ t i j * ceState D F S₁ S₂ t j
            = ∑ j ∈ incl, (1 / (incl.card : ℝ)) * ceState D F S₁ S₂ t j := by
                refine Finset.sum_congr rfl fun j hj ↦ ?_
                rw [ceWeights]
                exact congrArg (· * ceState D F S₁ S₂ t j)
                  (ite_eq_left_iff.mpr fun h ↦ False.elim (h hj))
        _ = (1 / (incl.card : ℝ)) * ∑ j ∈ incl, ceState D F S₁ S₂ t j :=
            (Finset.mul_sum _ _ _).symm
        _ = (∑ j ∈ incl, ceState D F S₁ S₂ t j) / (incl.card : ℝ) := one_div_mul_eq_div _ _

private lemma ceWeights_well_behaved (D : Digraph V) (F : ℕ) (S₁ S₂ : Finset V)
    (hV : 2 ≤ Fintype.card V) :
    WeightsWellBehaved D F (ceAdv D F S₁ S₂) (ceMal S₁) (ceInit S₁ S₂) (ceWeights D F S₁ S₂) := by
  classical
  let α : ℝ := 1 / (Fintype.card V + 1 : ℝ)
  have hcard_pos : (0 : ℝ) < Fintype.card V + 1 := by
    exact_mod_cast (by omega : 0 < Fintype.card V + 1)
  have hα0 : 0 < α := one_div_pos.mpr hcard_pos
  have hα1 : α < 1 := by
    rw [div_lt_one hcard_pos]
    exact_mod_cast (by omega : 1 < Fintype.card V + 1)
  refine ⟨α, hα0, hα1, fun t i ↦ ?_⟩
  rw [state_eq_ceState]
  let incl := retainedNeighbors D F (ceState D F S₁ S₂ t) i
  have hne : incl.Nonempty := retainedNeighbors_nonempty D F (ceState D F S₁ S₂ t) i
  have hpos : (0 : ℝ) < incl.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    simp [ceWeights, hj]
  · intro j hj
    simp only [ceWeights, hj, ↓reduceIte]
    have hle : (incl.card : ℝ) ≤ Fintype.card V + 1 := by
      have hc : incl.card ≤ Fintype.card V := Finset.card_le_univ _
      exact_mod_cast (by omega : incl.card ≤ Fintype.card V + 1)
    exact one_div_le_one_div_of_le hpos hle
  · calc
      ∑ j ∈ incl, ceWeights D F S₁ S₂ t i j
          = ∑ _j ∈ incl, (1 / (incl.card : ℝ)) := by
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              rw [ceWeights]
              exact ite_eq_left_iff.mpr fun h ↦ False.elim (h hj)
      _ = (incl.card : ℝ) * (1 / (incl.card : ℝ)) := by simp
      _ = 1 := mul_one_div_cancel hpos.ne'

private lemma ceState_invariants (D : Digraph V) (F : ℕ) {S₁ S₂ : Finset V}
    (hdisj : Disjoint S₁ S₂) (t : ℕ) :
    (∀ i : V, 0 ≤ ceState D F S₁ S₂ t i ∧ ceState D F S₁ S₂ t i ≤ 1) ∧
    (∀ k₁ ∈ S₁, ceState D F S₁ S₂ t k₁ = 0) ∧
    (∀ k₂ ∈ S₂, ceState D F S₁ S₂ t k₂ = 1) := by
  classical
  induction t with
  | zero =>
    refine ⟨fun i ↦ ?_, fun k₁ hk₁ ↦ ?_, fun k₂ hk₂ ↦ ?_⟩
    · simp only [ceState, ceInit]
      split_ifs <;> norm_num
    · simp [ceState, ceInit, hk₁]
    · have hk₂_not : k₂ ∉ S₁ := fun h ↦ Finset.disjoint_left.mp hdisj h hk₂
      simp [ceState, ceInit, hk₂, hk₂_not]
  | succ t ih =>
    rcases ih with ⟨h01, hS₁_0, hS₂_1⟩
    refine ⟨fun i ↦ ?_, fun k₁ hk₁ ↦ ?_, fun k₂ hk₂ ↦ ?_⟩
    · simp only [ceState]
      split_ifs with hadv
      · simp only [ceMal]
        split_ifs <;> norm_num
      · let incl := retainedNeighbors D F (ceState D F S₁ S₂ t) i
        have hne : incl.Nonempty := retainedNeighbors_nonempty D F (ceState D F S₁ S₂ t) i
        have hpos : (0 : ℝ) < incl.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
        constructor
        · exact div_nonneg (Finset.sum_nonneg fun j _ ↦ (h01 j).1) hpos.le
        · rw [div_le_one hpos]
          calc
            ∑ j ∈ incl, ceState D F S₁ S₂ t j ≤ ∑ _j ∈ incl, (1 : ℝ) :=
              Finset.sum_le_sum fun j _ ↦ (h01 j).2
            _ = (incl.card : ℝ) := by simp
    · simp only [ceState]
      split_ifs with hadv
      · simp [ceMal, hk₁]
      · have hnot_b₁ : k₁ ∉ boundarySet D S₁ (F + 1) :=
          fun h ↦ hadv (Finset.mem_union_left _ h)
        have hbnd : ((inNeighbors D k₁ : Set V) \ (S₁ : Set V)).ncard ≤ F := by
          rw [mem_boundarySet_iff] at hnot_b₁
          push Not at hnot_b₁
          exact Nat.lt_succ_iff.mp (hnot_b₁ hk₁)
        let incl := retainedNeighbors D F (ceState D F S₁ S₂ t) k₁
        have hall0 : ∀ j ∈ incl, ceState D F S₁ S₂ t j = 0 :=
          retainedNeighbors_all_eq_of_outside_ge hS₁_0 (fun u ↦ (h01 u).1) hk₁ hbnd
        have hsum0 : ∑ j ∈ incl, ceState D F S₁ S₂ t j = 0 :=
          Finset.sum_eq_zero hall0
        change (∑ j ∈ incl, ceState D F S₁ S₂ t j) / (incl.card : ℝ) = 0
        rw [hsum0, zero_div]
    · simp only [ceState]
      split_ifs with hadv
      · have hk₂_not : k₂ ∉ S₁ := fun h ↦ Finset.disjoint_left.mp hdisj h hk₂
        simp [ceMal, hk₂_not]
      · have hnot_b₂ : k₂ ∉ boundarySet D S₂ (F + 1) :=
          fun h ↦ hadv (Finset.mem_union_right _ h)
        have hbnd : ((inNeighbors D k₂ : Set V) \ (S₂ : Set V)).ncard ≤ F := by
          rw [mem_boundarySet_iff] at hnot_b₂
          push Not at hnot_b₂
          exact Nat.lt_succ_iff.mp (hnot_b₂ hk₂)
        let incl := retainedNeighbors D F (ceState D F S₁ S₂ t) k₂
        have hne : incl.Nonempty := retainedNeighbors_nonempty D F (ceState D F S₁ S₂ t) k₂
        have hpos : (0 : ℝ) < incl.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
        have hall1 : ∀ j ∈ incl, ceState D F S₁ S₂ t j = 1 :=
          retainedNeighbors_all_eq_of_outside_le hS₂_1 (fun u ↦ (h01 u).2) hk₂ hbnd
        have hsum1 : ∑ j ∈ incl, ceState D F S₁ S₂ t j = (incl.card : ℝ) := by
          calc
            ∑ j ∈ incl, ceState D F S₁ S₂ t j = ∑ _j ∈ incl, (1 : ℝ) :=
              Finset.sum_congr rfl hall1
            _ = (incl.card : ℝ) := by simp
        change (∑ j ∈ incl, ceState D F S₁ S₂ t j) / (incl.card : ℝ) = 1
        rw [hsum1, div_self hpos.ne']

private lemma ce_fTotalMalicious (D : Digraph V) (F : ℕ) {S₁ S₂ : Finset V}
    (hdisj : Disjoint S₁ S₂)
    (hcard_adv : (boundarySet D S₁ (F + 1)).card + (boundarySet D S₂ (F + 1)).card ≤ F) :
    FTotalMalicious D F (ceAdv D F S₁ S₂) (ceMal S₁) (ceInit S₁ S₂) (ceWeights D F S₁ S₂) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · rw [isFTotallyBounded_iff, ceAdv]
    exact le_trans (Finset.card_union_le _ _) hcard_adv
  · intro i hi
    refine ⟨0, ?_⟩
    rw [isMaliciousAt_iff, state_eq_ceState, state_eq_ceState]
    let incl := retainedNeighbors D F (ceState D F S₁ S₂ 0) i
    have hne : incl.Nonempty := retainedNeighbors_nonempty D F (ceState D F S₁ S₂ 0) i
    have hpos : (0 : ℝ) < incl.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
    have hsum_eq : ∑ j ∈ incl, ceWeights D F S₁ S₂ 0 i j * ceState D F S₁ S₂ 0 j =
        (∑ j ∈ incl, ceState D F S₁ S₂ 0 j) / (incl.card : ℝ) := by
      calc
        ∑ j ∈ incl, ceWeights D F S₁ S₂ 0 i j * ceState D F S₁ S₂ 0 j
            = ∑ j ∈ incl, (1 / (incl.card : ℝ)) * ceState D F S₁ S₂ 0 j := by
                refine Finset.sum_congr rfl fun j hj ↦ ?_
                rw [ceWeights]
                exact congrArg (· * ceState D F S₁ S₂ 0 j)
                  (ite_eq_left_iff.mpr fun h ↦ False.elim (h hj))
        _ = (1 / (incl.card : ℝ)) * ∑ j ∈ incl, ceState D F S₁ S₂ 0 j :=
            (Finset.mul_sum _ _ _).symm
        _ = (∑ j ∈ incl, ceState D F S₁ S₂ 0 j) / (incl.card : ℝ) := one_div_mul_eq_div _ _
    rw [hsum_eq]
    rcases Finset.mem_union.mp hi with hi₁ | hi₂
    · obtain ⟨hi_S₁, hbnd₁⟩ := mem_boundarySet_iff.mp hi₁
      have hlhs : ceState D F S₁ S₂ 1 i = 0 := (ceState_invariants D F hdisj 1).2.1 i hi_S₁
      rw [hlhs]
      let outFin : Finset V := (inNeighbors D i).filter (fun j ↦ j ∉ S₁)
      have hout_card : F + 1 ≤ outFin.card := by
        have hcoe : (outFin : Set V) = (inNeighbors D i : Set V) \ (S₁ : Set V) := by
          ext j; simp [outFin]
        rwa [← Set.ncard_coe_finset, hcoe]
      obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hout_card
      have hS_pos : ∀ u ∈ S, (1 / 2 : ℝ) ≤ ceState D F S₁ S₂ 0 u := by
        intro u hu
        have hu_out : u ∉ S₁ := (Finset.mem_filter.mp (hS_sub hu)).2
        simp only [ceState, ceInit, hu_out, ↓reduceIte]
        split_ifs <;> norm_num
      have hS_cover : S ⊆ incl ∪ (removedAbove D F (ceState D F S₁ S₂ 0) i).toFinset := by
        intro u hu
        rw [Finset.mem_union, mem_retainedNeighbors_iff, List.mem_toFinset]
        by_cases habv : u ∈ removedAbove D F (ceState D F S₁ S₂ 0) i
        · exact Or.inr habv
        · have hu_in : u ∈ inNeighbors D i := (Finset.mem_filter.mp (hS_sub hu)).1
          refine Or.inl ⟨mem_inclusiveNeighbors_iff.mpr (Or.inr (mem_inNeighbors_iff.mp hu_in)),
            ?_, habv⟩
          intro hbel
          have hlt := (mem_removedBelow_imp hbel).2
          have hi0 : ceState D F S₁ S₂ 0 i = 0 := (ceState_invariants D F hdisj 0).2.1 i hi_S₁
          have hu_ge := hS_pos u hu
          linarith
      have habv_card : (removedAbove D F (ceState D F S₁ S₂ 0) i).toFinset.card ≤ F :=
        le_trans (List.toFinset_card_le _) (length_removedAbove_le D F _ i)
      obtain ⟨u₀, hu₀_S, hu₀_incl⟩ := exists_in_intersection hS_card habv_card hS_cover
      have hsum_pos : 0 < ∑ j ∈ incl, ceState D F S₁ S₂ 0 j := by
        refine Finset.sum_pos' (fun j _ ↦ ((ceState_invariants D F hdisj 0).1 j).1)
          ⟨u₀, hu₀_incl, ?_⟩
        have := hS_pos u₀ hu₀_S
        linarith
      exact ne_of_lt (div_pos hsum_pos hpos)
    · obtain ⟨hi_S₂, hbnd₂⟩ := mem_boundarySet_iff.mp hi₂
      have hlhs : ceState D F S₁ S₂ 1 i = 1 := (ceState_invariants D F hdisj 1).2.2 i hi_S₂
      rw [hlhs]
      let outFin : Finset V := (inNeighbors D i).filter (fun j ↦ j ∉ S₂)
      have hout_card : F + 1 ≤ outFin.card := by
        have hcoe : (outFin : Set V) = (inNeighbors D i : Set V) \ (S₂ : Set V) := by
          ext j; simp [outFin]
        rwa [← Set.ncard_coe_finset, hcoe]
      obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hout_card
      have hS_le : ∀ u ∈ S, ceState D F S₁ S₂ 0 u ≤ 1 / 2 := by
        intro u hu
        have hu_out : u ∉ S₂ := (Finset.mem_filter.mp (hS_sub hu)).2
        simp only [ceState, ceInit, hu_out, ↓reduceIte]
        split_ifs <;> norm_num
      have hS_cover : S ⊆ incl ∪ (removedBelow D F (ceState D F S₁ S₂ 0) i).toFinset := by
        intro u hu
        rw [Finset.mem_union, mem_retainedNeighbors_iff, List.mem_toFinset]
        by_cases hbel : u ∈ removedBelow D F (ceState D F S₁ S₂ 0) i
        · exact Or.inr hbel
        · have hu_in : u ∈ inNeighbors D i := (Finset.mem_filter.mp (hS_sub hu)).1
          refine Or.inl ⟨mem_inclusiveNeighbors_iff.mpr (Or.inr (mem_inNeighbors_iff.mp hu_in)),
            hbel, ?_⟩
          intro habv
          have hgt := (mem_removedAbove_imp habv).2
          have hi1 : ceState D F S₁ S₂ 0 i = 1 := (ceState_invariants D F hdisj 0).2.2 i hi_S₂
          have hu_le := hS_le u hu
          linarith
      have hbel_card : (removedBelow D F (ceState D F S₁ S₂ 0) i).toFinset.card ≤ F :=
        le_trans (List.toFinset_card_le _) (length_removedBelow_le D F _ i)
      obtain ⟨u₀, hu₀_S, hu₀_incl⟩ := exists_in_intersection hS_card hbel_card hS_cover
      have hsum_lt : ∑ j ∈ incl, ceState D F S₁ S₂ 0 j < (incl.card : ℝ) := by
        have hsplit := (Finset.add_sum_erase incl (fun j ↦ ceState D F S₁ S₂ 0 j) hu₀_incl).symm
        have herase_le : ∑ j ∈ incl.erase u₀, ceState D F S₁ S₂ 0 j ≤
            ((incl.erase u₀).card : ℝ) := by
          calc
            ∑ j ∈ incl.erase u₀, ceState D F S₁ S₂ 0 j ≤ ∑ _j ∈ incl.erase u₀, (1 : ℝ) :=
              Finset.sum_le_sum fun j _ ↦ ((ceState_invariants D F hdisj 0).1 j).2
            _ = ((incl.erase u₀).card : ℝ) := by simp
        have hcard_er : ((incl.erase u₀).card : ℝ) = (incl.card : ℝ) - 1 := by
          rw [Finset.card_erase_of_mem hu₀_incl, Nat.cast_sub (Finset.one_le_card.mpr hne)]
          simp
        have hu₀_val := hS_le u₀ hu₀_S
        linarith
      exact ne_of_gt ((div_lt_one hpos).mpr hsum_lt)
  · intro j hj ⟨t, ht⟩
    rw [isMaliciousAt_iff, state_succ_of_mem_normalNodes hj t] at ht
    exact ht rfl

end CounterexampleConstruction

section NecessityAndMainTheorem

variable {V : Type*} [Fintype V]

/-- **Lemma 3 (Necessity, `necessity_proof`)**: in a time-invariant directed network `D` with
$n \geq 2$ nodes and $F + 1 \leq n$, if every well-behaved weight assignment achieves resilient
asymptotic consensus under the $F$-total malicious model, then `D` must be
$(F + 1, F + 1)$-robust. -/
theorem necessity {D : Digraph V} {F : ℕ}
    (hV : 2 ≤ Fintype.card V) (hcard : F + 1 ≤ Fintype.card V)
    (hcons : ∀ (adv : Finset V) (mal : ℕ → V → ℝ) (init : V → ℝ) (w : ℕ → V → V → ℝ),
      WeightsWellBehaved D F adv mal init w →
      ResilientAsymptoticConsensus D F adv mal init w) :
    IsRSRobust D (F + 1) (F + 1) := by
  classical
  by_contra hnot_rob
  rw [isRSRobust_def] at hnot_rob
  simp only [hV, hcard, le_add_iff_nonneg_left, zero_le, true_and,
    not_forall, not_or, not_le] at hnot_rob
  obtain ⟨S₁, S₂, hS₁_ne, hS₂_ne, hdisj, hc₁_ne, hc₂_ne, hsum_lt⟩ := hnot_rob
  have hc₁_lt : (boundarySet D S₁ (F + 1)).card < S₁.card :=
    lt_of_le_of_ne (Finset.card_le_card (boundarySet_subset D S₁ (F + 1))) hc₁_ne
  have hc₂_lt : (boundarySet D S₂ (F + 1)).card < S₂.card :=
    lt_of_le_of_ne (Finset.card_le_card (boundarySet_subset D S₂ (F + 1))) hc₂_ne
  have hcard_adv : (boundarySet D S₁ (F + 1)).card + (boundarySet D S₂ (F + 1)).card ≤ F := by
    omega
  have hdiff₁ : (S₁ \ boundarySet D S₁ (F + 1)).Nonempty :=
    Finset.sdiff_nonempty.mpr (fun hsub ↦ not_lt_of_ge (Finset.card_le_card hsub) hc₁_lt)
  have hdiff₂ : (S₂ \ boundarySet D S₂ (F + 1)).Nonempty :=
    Finset.sdiff_nonempty.mpr (fun hsub ↦ not_lt_of_ge (Finset.card_le_card hsub) hc₂_lt)
  obtain ⟨k₁, hk₁_diff⟩ := hdiff₁
  obtain ⟨k₂, hk₂_diff⟩ := hdiff₂
  rw [Finset.mem_sdiff] at hk₁_diff hk₂_diff
  have hk₁_norm : k₁ ∈ normalNodes (ceAdv D F S₁ S₂) := by
    rw [mem_normalNodes_iff, ceAdv, Finset.mem_union]
    rintro (h1 | h2)
    · exact hk₁_diff.2 h1
    · exact Finset.disjoint_left.mp hdisj hk₁_diff.1 (boundarySet_subset _ _ _ h2)
  have hk₂_norm : k₂ ∈ normalNodes (ceAdv D F S₁ S₂) := by
    rw [mem_normalNodes_iff, ceAdv, Finset.mem_union]
    rintro (h1 | h2)
    · exact Finset.disjoint_left.mp hdisj (boundarySet_subset _ _ _ h1) hk₂_diff.1
    · exact hk₂_diff.2 h2
  have hwts := ceWeights_well_behaved D F S₁ S₂ hV
  have hmal := ce_fTotalMalicious D F hdisj hcard_adv
  obtain ⟨⟨L, hL⟩, _⟩ := hcons _ _ _ _ hwts hmal
  have hlim₁ : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (nhds L) := by
    have h1 := hL k₁ hk₁_norm
    have heq : (fun t ↦ state D F (ceAdv D F S₁ S₂) (ceMal S₁) (ceInit S₁ S₂)
        (ceWeights D F S₁ S₂) t k₁) = fun _ : ℕ ↦ (0 : ℝ) := by
      ext t
      rw [state_eq_ceState]
      exact (ceState_invariants D F hdisj t).2.1 k₁ hk₁_diff.1
    rwa [heq] at h1
  have hlim₂ : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (nhds L) := by
    have h2 := hL k₂ hk₂_norm
    have heq : (fun t ↦ state D F (ceAdv D F S₁ S₂) (ceMal S₁) (ceInit S₁ S₂)
        (ceWeights D F S₁ S₂) t k₂) = fun _ : ℕ ↦ (1 : ℝ) := by
      ext t
      rw [state_eq_ceState]
      exact (ceState_invariants D F hdisj t).2.2 k₂ hk₂_diff.1
    rwa [heq] at h2
  have hL0 : L = 0 := tendsto_nhds_unique hlim₁ tendsto_const_nhds
  have hL1 : L = 1 := tendsto_nhds_unique hlim₂ tendsto_const_nhds
  linarith

/-- **Main Theorem (`Theorem 1` / `F_total_consensus`)**: in a time-invariant directed network
`D` with $n \geq 2$ nodes and $F + 1 \leq n$, resilient asymptotic consensus under the $F$-total
malicious model is achieved for all well-behaved weight assignments if and only if `D` is
$(F + 1, F + 1)$-robust. -/
theorem wmsr_theorem {D : Digraph V} {F : ℕ}
    (hV : 2 ≤ Fintype.card V) (hcard : F + 1 ≤ Fintype.card V) :
    (∀ (adv : Finset V) (mal : ℕ → V → ℝ) (init : V → ℝ) (w : ℕ → V → V → ℝ),
      WeightsWellBehaved D F adv mal init w →
      ResilientAsymptoticConsensus D F adv mal init w) ↔
    IsRSRobust D (F + 1) (F + 1) :=
  ⟨necessity hV hcard, fun hrob _ _ _ _ hwts ↦ sufficiency hcard hwts hrob⟩

end NecessityAndMainTheorem

section ConcreteConsensusInstantiation

/-- Concrete non-vacuity instantiation of `wmsr_theorem`: on the $(2, 2)$-robust complete
digraph `completeFourDigraph` on $4$ vertices with $F = 1$, every well-behaved weight
assignment achieves resilient asymptotic consensus under the $1$-total malicious model. -/
theorem completeFourDigraph_wmsr_consensus
    (adv : Finset (Fin 4)) (mal : ℕ → Fin 4 → ℝ) (init : Fin 4 → ℝ)
    (w : ℕ → Fin 4 → Fin 4 → ℝ)
    (hwts : WeightsWellBehaved completeFourDigraph 1 adv mal init w) :
    ResilientAsymptoticConsensus completeFourDigraph 1 adv mal init w :=
  (wmsr_theorem (D := completeFourDigraph) (F := 1) (by decide) (by decide)).mpr
    completeFourDigraph_isRSRobust adv mal init w hwts

end ConcreteConsensusInstantiation

end Papers.arxiv_2202_13833
