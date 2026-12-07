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

public import Papers.arxiv_2405_15652.BinarySplitting

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort

/-!
# Almost-Greedy Window Partitioning Algorithm (`arXiv:2405.15652`, Section 3.2)

Formalizes the almost-greedy `2^k`-window partitioning algorithm and adaptive window-size rule from
`main.tex` (`sec:splitting`, `main.tex:190-202`):

- Descending probability ordering `sortedDescList` (`main.tex:195`).
- Greedy window selection `greedyWindowStart` and exact `2^k`-subset search `bestWindowSubset`
  minimizing `|(L + ∑ S) - δ|` (`main.tex:195`).
- Equivalence of subset-sum minimization and split-entropy maximization over the search window
  (`bestWindowSubset_max_splitEntropy`, `main.tex:195-196`).
- Full partitioner `greedyWindowPartition`, unconditional validity for Algorithms 1 and 2
  (`isValidPartitioner_greedyWindowPartition`), zero-entropy / singleton obstruction
  (`greedyWindowPartition_none_of_card_le_one`, `main.tex:115-116`), adaptive window size
  `adaptiveWindowSize` (`k = clamp(⌊-log(1 - H_s) - 0.5⌋, 2, 16)`, `main.tex:199`), and end-to-end
  round-trip decoding (`decodeBits_encodeBits_greedyWindow`).
-/

public section

namespace Papers.arxiv_2405_15652

section GreedyWindow

variable {α : Type*}

private def descRel [Fintype α] (Q : PMF α) (a b : α) : Prop :=
  (Q b).toReal < (Q a).toReal ∨
    ((Q b).toReal = (Q a).toReal ∧ Fintype.equivFin α a ≤ Fintype.equivFin α b)

private theorem descRel_isTrans [Fintype α] (Q : PMF α) : IsTrans α (descRel Q) :=
  ⟨fun _ _ _ hab hbc ↦ by
    rcases hab with h1 | ⟨heq1, hle1⟩ <;> rcases hbc with h2 | ⟨heq2, hle2⟩
    · exact Or.inl (lt_trans h2 h1)
    · exact Or.inl (heq2 ▸ h1)
    · exact Or.inl (heq1 ▸ h2)
    · exact Or.inr ⟨heq2.trans heq1, le_trans hle1 hle2⟩⟩

private theorem descRel_antisymm [Fintype α] (Q : PMF α) : Std.Antisymm (descRel Q) :=
  ⟨fun _ _ hab hba ↦ by
    rcases hab with h1 | ⟨heq1, hle1⟩ <;> rcases hba with h2 | ⟨heq2, hle2⟩
    · exact absurd (lt_trans h1 h2) (lt_irrefl _)
    · exact absurd heq2 (ne_of_gt h1)
    · exact absurd heq1 (ne_of_gt h2)
    · exact (Fintype.equivFin α).injective (le_antisymm hle1 hle2)⟩

private theorem descRel_total [Fintype α] (Q : PMF α) : Std.Total (descRel Q) :=
  ⟨fun a b ↦ by
    rcases lt_trichotomy (Q b).toReal (Q a).toReal with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · rcases le_total (Fintype.equivFin α a) (Fintype.equivFin α b) with hle | hge
      · exact Or.inl (Or.inr ⟨heq, hle⟩)
      · exact Or.inr (Or.inr ⟨heq.symm, hge⟩)
    · exact Or.inr (Or.inl hgt)⟩

/-- Sort a finite token subset `S` in descending order of probability under `Q`, breaking ties
deterministically via `Fintype.equivFin α` (`main.tex:195`). -/
noncomputable def sortedDescList [Fintype α] (Q : PMF α) (S : Finset α) : List α := by
  classical
  have _ := descRel_isTrans Q
  have _ := descRel_antisymm Q
  have _ := descRel_total Q
  exact S.sort (descRel Q)

/-- `sortedDescList Q S` has no duplicate elements. -/
theorem sortedDescList_nodup [Fintype α] (Q : PMF α) (S : Finset α) :
    (sortedDescList Q S).Nodup := by
  classical
  have _ := descRel_isTrans Q
  have _ := descRel_antisymm Q
  have _ := descRel_total Q
  exact Finset.sort_nodup S (descRel Q)

/-- `sortedDescList Q S` contains the exact same elements as `S`. -/
theorem sortedDescList_toFinset [Fintype α] [DecidableEq α] (Q : PMF α) (S : Finset α) :
    (sortedDescList Q S).toFinset = S := by
  classical
  have _ := descRel_isTrans Q
  have _ := descRel_antisymm Q
  have _ := descRel_total Q
  exact Finset.sort_toFinset S (descRel Q)

/-- `sortedDescList Q S` is sorted in descending order of `(Q ·).toReal`. -/
theorem sortedDescList_pairwise_desc [Fintype α] (Q : PMF α) (S : Finset α) :
    (sortedDescList Q S).Pairwise (fun a b ↦ (Q b).toReal ≤ (Q a).toReal) := by
  classical
  have _ := descRel_isTrans Q
  have _ := descRel_antisymm Q
  have _ := descRel_total Q
  refine (Finset.pairwise_sort S (descRel Q)).imp fun {a b} h ↦ ?_
  rcases h with hlt | ⟨heq, _⟩
  · exact hlt.le
  · exact heq.le

/-- Given a descending list `xs` of tokens, select the greedy window start index `n` around the
crossing point where prefix mass reaches `δ = (∑_{a ∈ xs} Q(a)) / 2` (`main.tex:195`). -/
noncomputable def greedyWindowStart (Q : PMF α) (xs : List α) (k : ℕ) : ℕ := by
  classical
  let target : ℝ := (xs.map fun a ↦ (Q a).toReal).sum / 2
  let cross : ℕ :=
    let s := (Finset.range (xs.length + 1)).filter
      (fun m ↦ ((xs.take m).map fun a ↦ (Q a).toReal).sum < target)
    if h : s.Nonempty then s.max' h else 0
  exact cross - k / 2

/-- Exhaustive `2^k`-subset search over window `win` minimizing `|(L + ∑_{a ∈ T} Q(a)) - target|`
where `L = subsetMass Q pref` (`main.tex:195`). -/
noncomputable def bestWindowSubset (Q : PMF α) (pref win : Finset α)
    (target : ℝ) : Finset α := by
  classical
  let obj : Finset α → ℝ := fun T ↦ |(subsetMass Q pref + subsetMass Q T) - target|
  have hne : win.powerset.Nonempty := ⟨∅, Finset.empty_mem_powerset win⟩
  exact Classical.choose (Finset.exists_min_image win.powerset obj hne)

/-- `bestWindowSubset` returns a subset of the search window `win`. -/
theorem bestWindowSubset_subset (Q : PMF α) (pref win : Finset α) (target : ℝ) :
    bestWindowSubset Q pref win target ⊆ win := by
  classical
  let obj : Finset α → ℝ := fun T ↦ |(subsetMass Q pref + subsetMass Q T) - target|
  have hne : win.powerset.Nonempty := ⟨∅, Finset.empty_mem_powerset win⟩
  exact Finset.mem_powerset.mp
    (Classical.choose_spec (Finset.exists_min_image win.powerset obj hne)).1

/-- `bestWindowSubset` achieves the exact minimum distance to `target` over all `2^|win|` subsets
of `win` (`main.tex:195`). -/
theorem bestWindowSubset_optimal (Q : PMF α) (pref win : Finset α) (target : ℝ)
    {T : Finset α} (hT : T ⊆ win) :
    |(subsetMass Q pref + subsetMass Q (bestWindowSubset Q pref win target)) - target| ≤
      |(subsetMass Q pref + subsetMass Q T) - target| := by
  classical
  let obj : Finset α → ℝ := fun U ↦ |(subsetMass Q pref + subsetMass Q U) - target|
  have hne : win.powerset.Nonempty := ⟨∅, Finset.empty_mem_powerset win⟩
  exact (Classical.choose_spec (Finset.exists_min_image win.powerset obj hne)).2 T
    (Finset.mem_powerset.mpr hT)

/-- Minimizing `|(L + ∑ T) - W / 2|` over `T ⊆ win` simultaneously maximizes the split entropy
`splitEntropy Q (pref ∪ T) (S \ (pref ∪ T))` over all `T ⊆ win` (`main.tex:195-196`). -/
theorem bestWindowSubset_max_splitEntropy [DecidableEq α] (Q : PMF α) {S pref win : Finset α}
    (hpref : pref ⊆ S) (hwin : win ⊆ S) (hdisj : Disjoint pref win)
    (hpos : 0 < subsetMass Q S) {T : Finset α} (hT : T ⊆ win) :
    splitEntropy Q (pref ∪ T) (S \ (pref ∪ T)) ≤
      splitEntropy Q (pref ∪ bestWindowSubset Q pref win (subsetMass Q S / 2))
        (S \ (pref ∪ bestWindowSubset Q pref win (subsetMass Q S / 2))) := by
  set Sstar := bestWindowSubset Q pref win (subsetMass Q S / 2)
  have hSstar : Sstar ⊆ win := bestWindowSubset_subset Q pref win (subsetMass Q S / 2)
  have hU_sub : ∀ U : Finset α, U ⊆ win → pref ∪ U ⊆ S := fun U hU ↦
    Finset.union_subset hpref (hU.trans hwin)
  have hsum_eq : ∀ U : Finset α, U ⊆ win →
      subsetMass Q (pref ∪ U) + subsetMass Q (S \ (pref ∪ U)) = subsetMass Q S := by
    intro U hU
    rw [← subsetMass_union_of_disjoint Q Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset (hU_sub U hU)]
  have hmass_union : ∀ U : Finset α, U ⊆ win →
      subsetMass Q (pref ∪ U) = subsetMass Q pref + subsetMass Q U := fun U hU ↦
    subsetMass_union_of_disjoint Q (Disjoint.mono_right hU hdisj)
  have hmem01 : ∀ U : Finset α, U ⊆ win →
      subsetMass Q (pref ∪ U) / subsetMass Q S ∈ Set.Icc (0 : ℝ) 1 := by
    intro U hU
    constructor
    · exact div_nonneg (subsetMass_nonneg Q _) hpos.le
    · rw [div_le_one hpos]
      have := hsum_eq U hU
      linarith [subsetMass_nonneg Q (S \ (pref ∪ U))]
  rw [splitEntropy_eq_binaryEntropyBits, splitEntropy_eq_binaryEntropyBits,
    hsum_eq T hT, hsum_eq Sstar hSstar]
  refine binaryEntropyBits_le_of_abs_sub_half_le (hmem01 T hT) (hmem01 Sstar hSstar) ?_
  have habs : ∀ U : Finset α, U ⊆ win →
      |subsetMass Q (pref ∪ U) / subsetMass Q S - 1 / 2| =
        |(subsetMass Q pref + subsetMass Q U) - subsetMass Q S / 2| / subsetMass Q S := by
    intro U hU
    rw [hmass_union U hU]
    have hrew : (subsetMass Q pref + subsetMass Q U) / subsetMass Q S - 1 / 2 =
        ((subsetMass Q pref + subsetMass Q U) - subsetMass Q S / 2) / subsetMass Q S := by
      field_simp [hpos.ne']
    rw [hrew, abs_div, abs_of_pos hpos]
  rw [habs T hT, habs Sstar hSstar]
  exact div_le_div_of_nonneg_right
    (bestWindowSubset_optimal Q pref win (subsetMass Q S / 2) hT) hpos.le

/-- Almost-greedy window-search partitioner from Section 3.2 (`sec:splitting`, `main.tex:190-202`):
sorts `S` descending, selects prefix `pref` and window `win` of size at most `k`, picks the
optimal subset `S* ⊆ win`, sets `P₀ = pref ∪ S*`, `P₁ = S \ P₀`, and accepts iff both parts are
nonempty and `splitEntropy Q P₀ P₁ ≥ H_s`. -/
noncomputable def greedyWindowPartition [Fintype α] [DecidableEq α]
    (Q : PMF α) (k : ℕ) (H_s : ℝ) (S : Finset α) : Option (Finset α × Finset α) := by
  classical
  let xs := sortedDescList Q S
  let n := greedyWindowStart Q xs k
  let pref := (xs.take n).toFinset
  let win := ((xs.drop n).take k).toFinset
  let Sstar := bestWindowSubset Q pref win (subsetMass Q S / 2)
  let P₀ := pref ∪ Sstar
  let P₁ := S \ P₀
  exact if P₀.Nonempty ∧ P₁.Nonempty ∧ H_s ≤ splitEntropy Q P₀ P₁ then some (P₀, P₁) else none

/-- `greedyWindowPartition` is unconditionally a valid deterministic partitioner for every `Q`,
`k`, and `H_s` (`main.tex:195-196`). -/
theorem isValidPartitioner_greedyWindowPartition [Fintype α] [DecidableEq α]
    (Q : PMF α) (k : ℕ) (H_s : ℝ) :
    IsValidPartitioner Q H_s (greedyWindowPartition Q k H_s) := by
  classical
  refine IsValidPartitioner.of_forall fun S S₀ S₁ _ hsplit ↦ ?_
  simp only [greedyWindowPartition] at hsplit
  split_ifs at hsplit with hcond
  injection hsplit with hpair
  rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
  set xs := sortedDescList Q S
  set n := greedyWindowStart Q xs k
  set pref := (xs.take n).toFinset
  set win := ((xs.drop n).take k).toFinset
  set Sstar := bestWindowSubset Q pref win (subsetMass Q S / 2)
  have hpref_sub : pref ⊆ S := by
    intro a ha
    rw [← sortedDescList_toFinset Q S, List.mem_toFinset]
    exact List.mem_of_mem_take (List.mem_toFinset.mp ha)
  have hwin_sub : win ⊆ S := by
    intro a ha
    rw [← sortedDescList_toFinset Q S, List.mem_toFinset]
    exact List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_toFinset.mp ha))
  have hP0_sub : pref ∪ Sstar ⊆ S :=
    Finset.union_subset hpref_sub
      ((bestWindowSubset_subset Q pref win (subsetMass Q S / 2)).trans hwin_sub)
  exact ⟨Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hP0_sub,
    hcond.1, hcond.2.1, hcond.2.2⟩

/-- Zero-entropy / singleton obstruction (`main.tex:115-116`): when `S.card ≤ 1`,
`greedyWindowPartition` cannot produce a nontrivial split and returns `none`. -/
theorem greedyWindowPartition_none_of_card_le_one [Fintype α] [DecidableEq α]
    (Q : PMF α) (k : ℕ) (H_s : ℝ) {S : Finset α} (hcard : S.card ≤ 1) :
    greedyWindowPartition Q k H_s S = none := by
  classical
  cases h : greedyWindowPartition Q k H_s S with
  | none => rfl
  | some p =>
    rcases p with ⟨S₀, S₁⟩
    simp only [greedyWindowPartition] at h
    split_ifs at h with hcond
    injection h with hpair
    rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
    set xs := sortedDescList Q S
    set n := greedyWindowStart Q xs k
    set pref := (xs.take n).toFinset
    set win := ((xs.drop n).take k).toFinset
    set Sstar := bestWindowSubset Q pref win (subsetMass Q S / 2)
    have hpref_sub : pref ⊆ S := fun a ha ↦ by
      rw [← sortedDescList_toFinset Q S, List.mem_toFinset]
      exact List.mem_of_mem_take (List.mem_toFinset.mp ha)
    have hwin_sub : win ⊆ S := fun a ha ↦ by
      rw [← sortedDescList_toFinset Q S, List.mem_toFinset]
      exact List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_toFinset.mp ha))
    have hP0_sub : pref ∪ Sstar ⊆ S :=
      Finset.union_subset hpref_sub
        ((bestWindowSubset_subset Q pref win (subsetMass Q S / 2)).trans hwin_sub)
    have hsum : (pref ∪ Sstar).card + (S \ (pref ∪ Sstar)).card = S.card := by
      rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset hP0_sub]
    have h0 : 0 < (pref ∪ Sstar).card := Finset.card_pos.mpr hcond.1
    have h1 : 0 < (S \ (pref ∪ Sstar)).card := Finset.card_pos.mpr hcond.2.1
    omega

/-- Adaptive window-size heuristic from `main.tex:199`:
`k = clamp(⌊-log(1 - H_s) - 0.5⌋, 2, 16)`. -/
noncomputable def adaptiveWindowSize (H_s : ℝ) : ℕ :=
  max 2 (min 16 (Int.toNat ⌊-Real.log (1 - H_s) - 1 / 2⌋))

/-- `adaptiveWindowSize` is always at least `2` (`main.tex:199`). -/
theorem two_le_adaptiveWindowSize (H_s : ℝ) : 2 ≤ adaptiveWindowSize H_s :=
  le_max_left _ _

/-- `adaptiveWindowSize` is always at most `16` (`main.tex:199`). -/
theorem adaptiveWindowSize_le_sixteen (H_s : ℝ) : adaptiveWindowSize H_s ≤ 16 :=
  max_le (by omega) (min_le_left _ _)

/-- As `H_s` increases toward `1`, `adaptiveWindowSize H_s` is monotone non-decreasing
(`main.tex:199`). -/
theorem adaptiveWindowSize_mono_on_Iio_one :
    MonotoneOn adaptiveWindowSize (Set.Iio 1) := by
  intro a _ b hb hab
  have h1b : 0 < 1 - b := by linarith [Set.mem_Iio.mp hb]
  have hlog : Real.log (1 - b) ≤ Real.log (1 - a) := Real.log_le_log h1b (by linarith)
  have hfloor : ⌊-Real.log (1 - a) - 1 / 2⌋ ≤ ⌊-Real.log (1 - b) - 1 / 2⌋ :=
    Int.floor_mono (by linarith)
  have hnat : Int.toNat ⌊-Real.log (1 - a) - 1 / 2⌋ ≤ Int.toNat ⌊-Real.log (1 - b) - 1 / 2⌋ :=
    Int.toNat_le_toNat hfloor
  exact max_le_max_left 2 (min_le_min_left 16 hnat)

/-- End-to-end instantiation of Algorithms 1 and 2 with the Section 3.2 almost-greedy window
partitioner: every `(n, idx)` encoded by `encodeBitsPMF` decodes back to the exact `n`-bit prefix
of `bits`. -/
theorem decodeBits_encodeBits_greedyWindow [Fintype α] [DecidableEq α]
    (Q : PMF α) (k : ℕ) (H_s : ℝ) (bits : ℕ → Bool) {n : ℕ} {idx : α}
    (hmem : (n, idx) ∈ (encodeBitsPMF Q (greedyWindowPartition Q k H_s)
      (isValidPartitioner_greedyWindowPartition Q k H_s) bits).support) :
    decodeBits Q (greedyWindowPartition Q k H_s) idx = List.ofFn (fun j : Fin n ↦ bits j.val) :=
  decodeBits_encodeBits Q (greedyWindowPartition Q k H_s)
    (isValidPartitioner_greedyWindowPartition Q k H_s) bits hmem

end GreedyWindow

end Papers.arxiv_2405_15652
