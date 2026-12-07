module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Gawrychowski, Karol Pokorski,
   "Sublinear Dynamic Interval Scheduling (on one or multiple machines)", arXiv:2203.14310,
   https://arxiv.org/abs/2203.14310. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_14310.MultiMachineFMR
public import Papers.arxiv_2203_14310.MultiMachineSkip
public import Papers.arxiv_2203_14310.MultiMachineTwoBase
public import Mathlib.Data.List.Lex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# General `m`-Machine Per-Part Combinatorics & Invariants (§3.2)

This module establishes the sorting helpers, state invariants (`CoveredBelow`,
`ValidGeneralState`), rank-sum strict monotonicity, and compressible-state transition theorems
(Cases `(*)`, `(**)(1)–(4)`, repaired `(***)`, and the `Slot.orig ⊤` fast-exit property)
underlying the `m ≥ 3` per-part structure (`MultiMachineGeneralPart`, `main.tex:1149-1245`).

## Main definitions

- `insertSorted`, `insertSortList`, `sortVecToList`, `listToVec`, `sortVec`: `O(m²)` exact
  canonicalization of `m`-machine states.
- `CoveredBelow`, `ValidGeneralState`: local reachability invariants preserved across all
  `slotStep`, `fmrScan`, and `greedyTreeSkip` transitions.
- `slotRank`, `stateRankSum`: strictly increasing DP measure on `partSlots P` tuples.

## Main results

- `validGeneralState_orig`, `validGeneralState_nextGreedyState`,
  `validGeneralState_slotSimList_prefix`.
- `inactive_next_isCompressibleSlot`, `subcase2_isCompressibleSlot`,
  `subcase3_allActive_pairwiseOverlaps`, `subcase4_fmr_isCompressibleSlot`,
  `skip_at_star_isCompressibleSlot`.
- `no_compat_of_validOrig_top`, `stateRankSum_lt_of_step`.
-/

public section

namespace Papers.arxiv_2203_14310

universe u

/-! ### Canonical Insertion Sort on Lists & `Fin m` Vectors -/

section InsertSort

variable {β : Type u} [LinearOrder β]

/-- Insert `x` into a sorted list `l` preserving sortedness (`O(l.length)`). -/
@[expose] def insertSorted (x : β) : List β → List β
  | [] => [x]
  | a :: tl => if x ≤ a then x :: a :: tl else a :: insertSorted x tl

/-- Insertion sort on a list (`O(l.length²)`). -/
@[expose] def insertSortList : List β → List β
  | [] => []
  | a :: tl => insertSorted a (insertSortList tl)

theorem insertSorted_length (x : β) (l : List β) : (insertSorted x l).length = l.length + 1 := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    simp only [insertSorted]
    split_ifs <;> simp [ih]

theorem insertSortList_length (l : List β) : (insertSortList l).length = l.length := by
  induction l with
  | nil => rfl
  | cons a tl ih => simp [insertSortList, insertSorted_length, ih]

theorem insertSorted_perm (x : β) (l : List β) :
    (insertSorted x l : Multiset β) = (x :: l : Multiset β) := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    simp only [insertSorted]
    split_ifs
    · rfl
    · change a ::ₘ (insertSorted x tl : Multiset β) = x ::ₘ a ::ₘ (tl : Multiset β)
      rw [ih]; change a ::ₘ x ::ₘ (tl : Multiset β) = x ::ₘ a ::ₘ (tl : Multiset β)
      exact Multiset.cons_swap a x _

theorem insertSortList_perm (l : List β) :
    (insertSortList l : Multiset β) = (l : Multiset β) := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    simp only [insertSortList]
    rw [insertSorted_perm]
    change a ::ₘ (insertSortList tl : Multiset β) = a ::ₘ (tl : Multiset β)
    rw [ih]

theorem insertSorted_pairwise (x : β) {l : List β} (hpw : l.Pairwise (· ≤ ·)) :
    (insertSorted x l).Pairwise (· ≤ ·) := by
  induction l with
  | nil => exact List.pairwise_singleton _ _
  | cons a tl ih =>
    obtain ⟨ha_le, htl_pw⟩ := List.pairwise_cons.mp hpw
    simp only [insertSorted]
    split_ifs with hxa
    · exact List.pairwise_cons.mpr ⟨fun y hy => by
        rcases List.mem_cons.mp hy with rfl | hytl
        · exact hxa
        · exact le_trans hxa (ha_le y hytl), hpw⟩
    · refine List.pairwise_cons.mpr ⟨fun y hy => ?_, ih htl_pw⟩
      have hy' : y ∈ (x :: tl : Multiset β) := by
        rw [← insertSorted_perm]; exact Multiset.mem_coe.mpr hy
      rw [Multiset.mem_coe, List.mem_cons] at hy'
      rcases hy' with rfl | hytl
      · exact le_of_not_ge hxa
      · exact ha_le y hytl

theorem insertSortList_pairwise (l : List β) : (insertSortList l).Pairwise (· ≤ ·) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a tl ih => exact insertSorted_pairwise a ih

/-- Convert a list of length `m` to a vector `Fin m → β`. -/
@[expose] def listToVec (m : ℕ) (l : List β) (hl : l.length = m) : Fin m → β :=
  fun j => l[j.1]'(hl ▸ j.2)

omit [LinearOrder β] in
theorem listToVec_map_finRange {m : ℕ} (l : List β) (hl : l.length = m) :
    (List.finRange m).map (listToVec m l hl) = l := by
  apply List.ext_getElem
  · simp [hl]
  · intro i hi1 hi2
    simp [listToVec]

theorem listToVec_mono {m : ℕ} {l : List β} (hl : l.length = m) (hpw : l.Pairwise (· ≤ ·)) :
    Monotone (listToVec m l hl) := by
  intro i j hij
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact List.pairwise_iff_getElem.mp hpw i.1 j.1 (hl ▸ i.2) (hl ▸ j.2) hlt

/-- Canonical sorted list representation of a vector `Fin m → β`. -/
@[expose] def sortVecToList {m : ℕ} (G : Fin m → β) : List β :=
  insertSortList ((List.finRange m).map G)

theorem sortVecToList_length {m : ℕ} (G : Fin m → β) : (sortVecToList G).length = m := by
  simp [sortVecToList, insertSortList_length]

theorem sortVecToList_pairwise {m : ℕ} (G : Fin m → β) :
    (sortVecToList G).Pairwise (· ≤ ·) :=
  insertSortList_pairwise _

theorem sortVecToList_perm {m : ℕ} (G : Fin m → β) :
    (sortVecToList G : Multiset β) = (((List.finRange m).map G : List β) : Multiset β) :=
  insertSortList_perm _

theorem sortVecToList_eq_of_mono {m : ℕ} {G : Fin m → β} (hm : Monotone G) :
    sortVecToList G = (List.finRange m).map G := by
  have hperm := Multiset.coe_eq_coe.mp (sortVecToList_perm G)
  have hpw2 : ((List.finRange m).map G).Pairwise (· ≤ ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.length_map, List.length_finRange] at hi hj
    simp only [List.getElem_map, List.getElem_finRange]
    exact hm (Fin.mk_le_mk.mpr (le_of_lt hij))
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
    (sortVecToList_pairwise G) hpw2

/-- Canonical monotone sorting of a vector `G : Fin m → β`. -/
@[expose] def sortVec {m : ℕ} (G : Fin m → β) : Fin m → β :=
  listToVec m (sortVecToList G) (sortVecToList_length G)

theorem sortVec_mono {m : ℕ} (G : Fin m → β) : Monotone (sortVec G) :=
  listToVec_mono (sortVecToList_length G) (sortVecToList_pairwise G)

theorem sortVec_map_finRange {m : ℕ} (G : Fin m → β) :
    (List.finRange m).map (sortVec G) = sortVecToList G :=
  listToVec_map_finRange (sortVecToList G) (sortVecToList_length G)

theorem sortVec_eq_self_of_mono {m : ℕ} {G : Fin m → β} (hm : Monotone G) :
    sortVec G = G := by
  funext j
  have h1 := sortVec_map_finRange G
  rw [sortVecToList_eq_of_mono hm] at h1
  have hget := congrArg (fun l : List β => l[j.1]?) h1
  rw [List.getElem?_eq_getElem (by simp), List.getElem?_eq_getElem (by simp)] at hget
  simp only [List.getElem_map, List.getElem_finRange, Option.some.injEq] at hget
  exact hget

end InsertSort

/-! ### Slot State Multiset, Validity & `CoveredBelow` Invariant -/

section GeneralStateInvariants

variable {α : Type} [LinearOrder α]

theorem slotsMultiset_sortVec {m : ℕ} (G : Fin m → Slot α) :
    slotsMultiset (sortVec G) = slotsMultiset G := by
  rw [slotsMultiset_eq_map, slotsMultiset_eq_map, sortVec_map_finRange]
  exact sortVecToList_perm G

theorem slotsMultiset_listToVec {m : ℕ} (l : List (Slot α)) (hl : l.length = m) :
    slotsMultiset (listToVec m l hl) = (l : Multiset (Slot α)) := by
  rw [slotsMultiset_eq_map, listToVec_map_finRange]

/-- Every element of `sortVec G` is an element of `G` and vice versa. -/
theorem mem_range_sortVec_iff {m : ℕ} (G : Fin m → Slot α) (s : Slot α) :
    (∃ j, sortVec G j = s) ↔ (∃ j, G j = s) := by
  have hm := slotsMultiset_sortVec G
  constructor <;> rintro ⟨j, rfl⟩
  · have hmem : sortVec G j ∈ slotsMultiset G := by
      rw [← hm]; exact Multiset.mem_coe.mpr (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)
    rw [slotsMultiset_eq_map, Multiset.mem_coe, List.mem_map] at hmem
    obtain ⟨i, _, hi⟩ := hmem; exact ⟨i, hi⟩
  · have hmem : G j ∈ slotsMultiset (sortVec G) := by
      rw [hm]; exact Multiset.mem_coe.mpr (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)
    rw [slotsMultiset_eq_map, Multiset.mem_coe, List.mem_map] at hmem
    obtain ⟨i, _, hi⟩ := hmem; exact ⟨i, hi⟩

/-- `stateMaxReal` depends only on the multiset of slots. -/
theorem stateMaxReal_eq_of_multiset {m : ℕ} (hm : 1 ≤ m) {G₁ G₂ : Fin m → Slot α}
    (hms : slotsMultiset G₁ = slotsMultiset G₂) :
    stateMaxReal hm G₁ = stateMaxReal hm G₂ := by
  have hmax : ∀ G : Fin m → Slot α, ∃ j, listArgmax G (List.finRange m) = some j ∧
      ∀ i, G i ≤ G j := fun G => by
    have hne : List.finRange m ≠ [] := by
      intro h0; have := congrArg List.length h0; simp at this; omega
    cases hl : listArgmax G (List.finRange m) with
    | none => exact absurd ((listArgmax_eq_none_iff' G _).mp hl) hne
    | some j => exact ⟨j, rfl, fun i => le_listArgmax' hl (List.mem_finRange i)⟩
  obtain ⟨j₁, hj₁, hm₁⟩ := hmax G₁
  obtain ⟨j₂, hj₂, hm₂⟩ := hmax G₂
  have h12 : G₁ j₁ ≤ G₂ j₂ := by
    have hmem : G₁ j₁ ∈ slotsMultiset G₂ := by
      rw [← hms]; exact Multiset.mem_coe.mpr (List.mem_map.mpr ⟨j₁, List.mem_finRange j₁, rfl⟩)
    rw [slotsMultiset_eq_map, Multiset.mem_coe, List.mem_map] at hmem
    obtain ⟨i, _, hi⟩ := hmem; rw [← hi]; exact hm₂ i
  have h21 : G₂ j₂ ≤ G₁ j₁ := by
    have hmem : G₂ j₂ ∈ slotsMultiset G₁ := by
      rw [hms]; exact Multiset.mem_coe.mpr (List.mem_map.mpr ⟨j₂, List.mem_finRange j₂, rfl⟩)
    rw [slotsMultiset_eq_map, Multiset.mem_coe, List.mem_map] at hmem
    obtain ⟨i, _, hi⟩ := hmem; rw [← hi]; exact hm₁ i
  have heq : G₁ j₁ = G₂ j₂ := le_antisymm h12 h21
  rw [stateMaxReal_eq, stateMaxReal_eq]
  simp only [hj₁, hj₂, heq]

/-- For a monotone state `G : Fin m → Slot α` (`1 ≤ m`), `stateMaxReal` is read from `G (m - 1)`. -/
theorem stateMaxReal_of_mono {m : ℕ} (hm : 1 ≤ m) {G : Fin m → Slot α} (hmono : Monotone G) :
    stateMaxReal hm G = match G ⟨m - 1, by omega⟩ with | .orig _ => none | .real I => some I := by
  have hne : List.finRange m ≠ [] := by
    intro h0; have := congrArg List.length h0; simp at this; omega
  cases hl : listArgmax G (List.finRange m) with
  | none => exact absurd ((listArgmax_eq_none_iff' G _).mp hl) hne
  | some j =>
    have hle1 : G j ≤ G ⟨m - 1, by omega⟩ := hmono (Fin.mk_le_mk.mpr (by have := j.2; omega))
    have hle2 : G ⟨m - 1, by omega⟩ ≤ G j := le_listArgmax' hl (List.mem_finRange _)
    have heq : G j = G ⟨m - 1, by omega⟩ := le_antisymm hle1 hle2
    rw [stateMaxReal_eq, hl]; dsimp only; rw [heq]; rfl

/-- Availability monotonicity for valid slots on `P`: if `s₁ ≤ s₂`, `s₁` satisfies `ValidOrig`
when `orig`, and `s₂` belongs to `P` when `real`, then `s₂.avail K → s₁.avail K` for `K ∈ P`. -/
theorem slot_avail_of_le {P : Finset (Interval α)} {s₁ s₂ : Slot α} (hle : s₁ ≤ s₂)
    (hv₁ : ∀ u, s₁ = Slot.orig u → ValidOrig P u)
    (hP₂ : ∀ I, s₂ = Slot.real I → I ∈ P) {K : Interval α} (hKP : K ∈ P)
    (hav : Slot.avail s₂ K) : Slot.avail s₁ K := by
  cases s₁ with
  | orig u₁ =>
    cases s₂ with
    | orig u₂ => exact le_trans hle hav
    | real I₂ => exact hv₁ u₁ rfl I₂ (hP₂ I₂ rfl) K hKP hav
  | real I₁ =>
    cases s₂ with
    | orig _ => exact False.elim hle
    | real I₂ => exact le_trans (Interval.finish_le_of_le hle) hav

/-- Local reachability invariant ensuring every interval `K ≤ stateMaxReal G` that would be
available to `G` is already covered by a real interval `X ∈ G` (`X = K` or `K.finish ≤ X.start`).
Vacuous on all-`orig` entry states, preserved by every `NextG` step, and guarantees compressible
type `(a)` whenever an inactive interval is accepted. -/
@[expose] def CoveredBelow (P : Finset (Interval α)) {m : ℕ} (hm : 1 ≤ m)
    (G : Fin m → Slot α) : Prop :=
  ∀ Imax, stateMaxReal hm G = some Imax →
    ∀ K ∈ P, K ≤ Imax → (∃ j : Fin m, Slot.avail (G j) K) →
      ∃ q : Fin m, ∃ X ∈ P, G q = Slot.real X ∧ (X = K ∨ K.finish ≤ X.start)

/-- Full valid monotone state invariant for `§3.2` (`m ≥ 1`, no `Slot.orig ⊤`). -/
@[expose] def ValidGeneralState (P : Finset (Interval α)) {m : ℕ} (hm : 1 ≤ m)
    (G : Fin m → Slot α) : Prop :=
  Monotone G ∧
  (∀ j, G j ∈ partSlots P ∧ G j ≠ Slot.orig ⊤ ∧
    (∀ u, G j = Slot.orig u → ValidOrig P u)) ∧
  (∀ i j I, G i = Slot.real I → G j = Slot.real I → i = j) ∧
  CoveredBelow P hm G

theorem ValidGeneralState.real_mem {P : Finset (Interval α)} {m : ℕ} {hm : 1 ≤ m}
    {G : Fin m → Slot α} (hv : ValidGeneralState P hm G) {j : Fin m} {I : Interval α}
    (h : G j = Slot.real I) : I ∈ P := by
  have hm := (hv.2.1 j).1
  rw [h, mem_partSlots_iff] at hm
  rcases hm with ⟨J, hJP, hJeq⟩ | ⟨_, _, h0⟩ | htop
  · exact (Slot.real.inj hJeq) ▸ hJP
  · cases h0
  · cases htop

theorem coveredBelow_of_multiset {P : Finset (Interval α)} {m : ℕ} {hm : 1 ≤ m}
    {G₁ G₂ : Fin m → Slot α} (hms : slotsMultiset G₁ = slotsMultiset G₂)
    (hc : CoveredBelow P hm G₁) : CoveredBelow P hm G₂ := by
  intro Imax hmax2 K hKP hKle ⟨j, hj⟩
  have hmax1 : stateMaxReal hm G₁ = some Imax :=
    (stateMaxReal_eq_of_multiset hm hms).trans hmax2
  have hmem : G₂ j ∈ slotsMultiset G₁ := by
    rw [hms]; exact Multiset.mem_coe.mpr (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)
  rw [slotsMultiset_eq_map, Multiset.mem_coe, List.mem_map] at hmem
  obtain ⟨i, _, hi⟩ := hmem
  obtain ⟨q, X, hXP, hGq, hcov⟩ := hc Imax hmax1 K hKP hKle ⟨i, hi.symm ▸ hj⟩
  have hmem2 : Slot.real X ∈ slotsMultiset G₂ := by
    rw [← hms, ← hGq]; exact Multiset.mem_coe.mpr (List.mem_map.mpr ⟨q, List.mem_finRange q, rfl⟩)
  rw [slotsMultiset_eq_map, Multiset.mem_coe, List.mem_map] at hmem2
  obtain ⟨q', _, hq'⟩ := hmem2
  exact ⟨q', X, hXP, hq', hcov⟩

/-- Any monotone all-`orig` entry state without `⊤` satisfies `ValidGeneralState`. -/
theorem validGeneralState_orig {P : Finset (Interval α)} {m : ℕ} (hm : 1 ≤ m)
    {u : Fin m → WithTop α} (hmono : Monotone u)
    (hnt : ∀ j, u j ≠ ⊤) (hv : ∀ j, ValidOrig P (u j))
    (hmem : ∀ j, Slot.orig (u j) ∈ partSlots P) :
    ValidGeneralState P hm (fun j => Slot.orig (u j)) := by
  refine ⟨fun i j hij => hmono hij,
    fun j => ⟨hmem j, fun h => hnt j (Slot.orig.inj h), fun u' hu' => Slot.orig.inj hu' ▸ hv j⟩,
    (fun _ _ _ h _ => by cases h), ?_⟩
  intro Imax hmax
  have hms : Monotone (fun j => Slot.orig (u j)) := fun i j hij => hmono hij
  rw [stateMaxReal_of_mono hm hms] at hmax
  cases hmax

/-- `CoveredBelow` is preserved by a single `nextAcceptedInPart` step (`slotStep`). -/
theorem coveredBelow_nextStep {P : Finset (Interval α)} {m : ℕ} {hm : 1 ≤ m}
    {G : Fin m → Slot α} (hc : CoveredBelow P hm G)
    {Iplus : Interval α} (hnext : nextAcceptedInPart P hm G = some Iplus) :
    CoveredBelow P hm (slotStep m G Iplus).1 := by
  obtain ⟨hIP, hIav, hIgt, hImin, hmax', _⟩ := slotSimList_partTail_some hm hnext
  have hlat : ∃ jstar, latestAvailSlot m G Iplus = some jstar := by
    cases h : latestAvailSlot m G Iplus with
    | none =>
      obtain ⟨j, hj⟩ := hIav
      exact absurd hj (latestAvailSlot_eq_none_iff.mp h j)
    | some jstar => exact ⟨jstar, rfl⟩
  obtain ⟨jstar, hjstar⟩ := hlat
  have hstep_eq : (slotStep m G Iplus).1 = Function.update G jstar (Slot.real Iplus) := by
    rw [slotStep_of_some hjstar]
  intro Imax hmax K hKP hKle ⟨j, hj⟩
  rw [hmax', Option.some.injEq] at hmax; subst hmax
  rw [hstep_eq] at hj ⊢
  rcases eq_or_lt_of_le hKle with rfl | hKlt
  · exact ⟨jstar, K, hKP, Function.update_self jstar _ G, Or.inl rfl⟩
  · have hj_ne : j ≠ jstar := by
      intro heq; subst heq
      rw [Function.update_self] at hj
      exact not_lt_of_ge (le_trans (Interval.finish_le_of_lt hKlt) hj) K.lt
    rw [Function.update_of_ne hj_ne] at hj
    have hex_max : ∃ Iold, stateMaxReal hm G = some Iold ∧ K ≤ Iold := by
      cases ho : stateMaxReal hm G with
      | none =>
        exact False.elim (hImin K hKP (fun _ h => by rw [ho] at h; cases h) hKlt j hj)
      | some Iold =>
        by_cases hKI : K ≤ Iold
        · exact ⟨Iold, rfl, hKI⟩
        · exact False.elim (hImin K hKP (fun _ h => by
            rw [ho, Option.some.injEq] at h; subst h; exact lt_of_not_ge hKI) hKlt j hj)
    obtain ⟨Iold, hIold, hKIold⟩ := hex_max
    obtain ⟨q, X, hXP, hGq, hcov⟩ := hc Iold hIold K hKP hKIold ⟨j, hj⟩
    by_cases hqj : q = jstar
    · subst hqj
      have hX_av : Slot.avail (G q) Iplus := (latestAvailSlot_spec hjstar).1
      rw [hGq] at hX_av
      refine ⟨q, Iplus, hIP, Function.update_self q _ G, Or.inr ?_⟩
      rcases hcov with rfl | hKX
      · exact hX_av
      · exact le_trans hKX (le_trans (le_of_lt X.lt) hX_av)
    · exact ⟨q, X, hXP, by rw [Function.update_of_ne hqj]; exact hGq, hcov⟩

/-- Exact multiplicity of a slot `s` in `slotsMultiset G` equals the cardinality of its preimage. -/
theorem count_slotsMultiset_eq_card {m : ℕ} (G : Fin m → Slot α) (s : Slot α) :
    Multiset.count s (slotsMultiset G) =
      (Finset.univ.filter (fun j : Fin m => G j = s)).card := by
  have hfin : ((List.finRange m : List (Fin m)) : Multiset (Fin m)) = Finset.univ.val := by
    apply Multiset.ext.mpr
    intro j
    rw [Multiset.coe_count, List.Nodup.count (List.nodup_finRange m)]
    simp
  have hms : slotsMultiset G = Finset.univ.val.map G := by
    rw [slotsMultiset_eq_map, ← Multiset.map_coe, hfin]
  rw [hms, Multiset.count_map]
  change (Finset.univ.val.filter (fun a => s = G a)).card =
    (Finset.univ.val.filter (fun a => G a = s)).card
  congr 1
  exact Multiset.filter_congr fun _ _ => eq_comm

/-- Distinctness of real slots is invariant under `slotsMultiset` equality. -/
theorem distinct_reals_of_multiset {m : ℕ} {G₁ G₂ : Fin m → Slot α}
    (hms : slotsMultiset G₁ = slotsMultiset G₂)
    (hdist : ∀ i j I, G₁ i = Slot.real I → G₁ j = Slot.real I → i = j) :
    ∀ i j I, G₂ i = Slot.real I → G₂ j = Slot.real I → i = j := by
  intro i j I hi hj
  by_contra hne
  have h2 : 2 ≤ (Finset.univ.filter (fun k : Fin m => G₂ k = Slot.real I)).card := by
    have hsub : ({i, j} : Finset (Fin m)) ⊆ Finset.univ.filter (fun k => G₂ k = Slot.real I) := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rw [Finset.mem_filter]
      rcases hk with rfl | rfl
      · exact ⟨Finset.mem_univ _, hi⟩
      · exact ⟨Finset.mem_univ _, hj⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_pair hne] at hc
    exact hc
  have h1 : (Finset.univ.filter (fun k : Fin m => G₁ k = Slot.real I)).card ≤ 1 :=
    Finset.card_le_one.mpr fun a ha b hb =>
      hdist a b I (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
  have heq : (Finset.univ.filter (fun k : Fin m => G₁ k = Slot.real I)).card =
      (Finset.univ.filter (fun k : Fin m => G₂ k = Slot.real I)).card := by
    rw [← count_slotsMultiset_eq_card, ← count_slotsMultiset_eq_card, hms]
  omega

/-- Local reachability invariant parameterized by an arbitrary finish-order cutoff `cut`. -/
@[expose] def CoveredUpTo (P : Finset (Interval α)) {m : ℕ}
    (cut : Option (Interval α)) (G : Fin m → Slot α) : Prop :=
  ∀ c, cut = some c →
    ∀ K ∈ P, K ≤ c → (∃ j : Fin m, Slot.avail (G j) K) →
      ∃ q : Fin m, ∃ X ∈ P, G q = Slot.real X ∧ (X = K ∨ K.finish ≤ X.start)

theorem coveredBelow_of_coveredUpTo {P : Finset (Interval α)} {m : ℕ} {hm : 1 ≤ m}
    {cut : Option (Interval α)} {G : Fin m → Slot α}
    (hcut : ∀ Imax, stateMaxReal hm G = some Imax → ∃ c, cut = some c ∧ Imax ≤ c)
    (hcov : CoveredUpTo P cut G) : CoveredBelow P hm G := by
  intro Imax hmax K hKP hKle hav
  obtain ⟨c, hc, hIc⟩ := hcut Imax hmax
  exact hcov c hc K hKP (le_trans hKle hIc) hav

/-- Preservation of `ValidGeneralState` across ANY prefix `pre` of `partTail P hm G`. -/
theorem validGeneralState_slotSimList_prefix {P : Finset (Interval α)} {m : ℕ} {hm : 1 ≤ m}
    {G : Fin m → Slot α} (hv : ValidGeneralState P hm G)
    {pre suf : List (Interval α)} (hsplit : partTail P hm G = pre ++ suf) :
    ValidGeneralState P hm (sortVec (slotSimList m G pre).1) := by
  -- Track unsorted state `H` together with exact cutoff `cut` along `pre`
  have hgen : ∀ (L : List (Interval α)) (H : Fin m → Slot α) (cut : Option (Interval α)),
      L.Pairwise (· < ·) →
      (∀ K ∈ L, K ∈ P) →
      (∀ c, cut = some c → ∀ K ∈ L, c < K) →
      (∀ K ∈ P, (∀ c, cut = some c → c < K) → (∀ X ∈ L, K ≤ X → K ∈ L)) →
      (∀ j, H j ∈ partSlots P ∧ H j ≠ Slot.orig ⊤ ∧ (∀ u, H j = Slot.orig u → ValidOrig P u)) →
      (∀ j I, H j = Slot.real I → ∃ c, cut = some c ∧ I ≤ c) →
      (∀ i j I, H i = Slot.real I → H j = Slot.real I → i = j) →
      CoveredUpTo P cut H →
      let H' := (slotSimList m H L).1
      (∀ j, H' j ∈ partSlots P ∧ H' j ≠ Slot.orig ⊤ ∧ (∀ u, H' j = Slot.orig u → ValidOrig P u)) ∧
      (∀ i j I, H' i = Slot.real I → H' j = Slot.real I → i = j) ∧
      CoveredBelow P hm H' := by
    intro L
    induction L with
    | nil =>
      intro H cut _ _ _ _ hmem hle_cut hdist hcov
      refine ⟨hmem, hdist, coveredBelow_of_coveredUpTo (fun Imax hmax => ?_) hcov⟩
      simp only [slotSimList_nil] at hmax
      rw [stateMaxReal_eq] at hmax
      cases hl : listArgmax H (List.finRange m) with
      | none => rw [hl] at hmax; cases hmax
      | some j =>
        rw [hl] at hmax; dsimp only at hmax
        cases hHj : H j with
        | orig _ => rw [hHj] at hmax; cases hmax
        | real X =>
          rw [hHj] at hmax; dsimp only at hmax; rw [Option.some.injEq] at hmax; subst hmax
          exact hle_cut j X hHj
    | cons K tl ih =>
      intro H cut hpw hLP hcut_lt hseg hmem hle_cut hdist hcov
      obtain ⟨hK_lt_tl, htl_pw⟩ := List.pairwise_cons.mp hpw
      have hKP : K ∈ P := hLP K (List.mem_cons_self ..)
      have htl_P : ∀ X ∈ tl, X ∈ P := fun X hX => hLP X (List.mem_cons_of_mem K hX)
      have hno_between : ∀ J ∈ P, J < K → ∃ c, cut = some c ∧ J ≤ c := by
        intro J hJP hJK
        cases hc : cut with
        | none =>
          have hJm := hseg J hJP (fun _ h => by rw [hc] at h; cases h) K (List.mem_cons_self ..)
            (le_of_lt hJK)
          rcases List.mem_cons.mp hJm with rfl | hJtl
          · exact False.elim (lt_irrefl _ hJK)
          · exact False.elim (lt_asymm hJK (hK_lt_tl J hJtl))
        | some c =>
          by_cases hJc : J ≤ c
          · exact ⟨c, rfl, hJc⟩
          · have hJm := hseg J hJP (fun c' hc' => by
              rw [hc, Option.some.injEq] at hc'; subst hc'; exact lt_of_not_ge hJc)
              K (List.mem_cons_self ..) (le_of_lt hJK)
            rcases List.mem_cons.mp hJm with rfl | hJtl
            · exact False.elim (lt_irrefl _ hJK)
            · exact False.elim (lt_asymm hJK (hK_lt_tl J hJtl))
      have htl_seg : ∀ J ∈ P, (∀ c, some K = some c → c < J) →
          ∀ X ∈ tl, J ≤ X → J ∈ tl := by
        intro J hJP hKJ X hXtl hJX
        have hKJ' : K < J := hKJ K rfl
        have hcutJ : ∀ c, cut = some c → c < J := fun c hc =>
          lt_trans (hcut_lt c hc K (List.mem_cons_self ..)) hKJ'
        have hJm := hseg J hJP hcutJ X (List.mem_cons_of_mem K hXtl) hJX
        rcases List.mem_cons.mp hJm with rfl | hJtl
        · exact False.elim (lt_irrefl _ hKJ')
        · exact hJtl
      have hH_lt_K : ∀ j I, H j = Slot.real I → I < K := fun j I hHj => by
        obtain ⟨c, hc, hIc⟩ := hle_cut j I hHj
        exact lt_of_le_of_lt hIc (hcut_lt c hc K (List.mem_cons_self ..))
      simp only [slotSimList_cons]
      cases hlat : latestAvailSlot m H K with
      | none =>
        have hstep : (slotStep m H K).1 = H := by rw [slotStep_of_none hlat]
        rw [hstep]
        apply ih H (some K) htl_pw htl_P (fun c hc X hX => by
          rw [Option.some.injEq] at hc; subst hc; exact hK_lt_tl X hX)
          htl_seg hmem (fun j I hHj => ⟨K, rfl, le_of_lt (hH_lt_K j I hHj)⟩) hdist
        intro c hc J hJP hJK ⟨j, hj⟩
        rw [Option.some.injEq] at hc; subst hc
        rcases eq_or_lt_of_le hJK with rfl | hJlt
        · exact False.elim (latestAvailSlot_eq_none_iff.mp hlat j hj)
        · obtain ⟨c', hc', hJc'⟩ := hno_between J hJP hJlt
          exact hcov c' hc' J hJP hJc' ⟨j, hj⟩
      | some jstar =>
        have hstep : (slotStep m H K).1 = Function.update H jstar (Slot.real K) := by
          rw [slotStep_of_some hlat]
        rw [hstep]
        set H1 := Function.update H jstar (Slot.real K)
        have hK_ps : Slot.real K ∈ partSlots P := mem_partSlots_real hKP
        apply ih H1 (some K) htl_pw htl_P (fun c hc X hX => by
          rw [Option.some.injEq] at hc; subst hc; exact hK_lt_tl X hX) htl_seg
        · intro j
          by_cases hj : j = jstar
          · subst hj; simp only [H1, Function.update_self]
            exact ⟨hK_ps, (by intro h; cases h), fun _ h => by cases h⟩
          · simp only [H1, Function.update_of_ne hj]; exact hmem j
        · intro j I hHj
          by_cases hj : j = jstar
          · subst hj; simp only [H1, Function.update_self, Slot.real.injEq] at hHj
            exact ⟨K, rfl, hHj ▸ le_rfl⟩
          · simp only [H1, Function.update_of_ne hj] at hHj
            exact ⟨K, rfl, le_of_lt (hH_lt_K j I hHj)⟩
        · intro i j I hi hj
          by_cases hi' : i = jstar <;> by_cases hj' : j = jstar
          · exact hi'.trans hj'.symm
          · subst hi'; simp only [H1, Function.update_self, Slot.real.injEq] at hi
            simp only [H1, Function.update_of_ne hj'] at hj
            exact False.elim (ne_of_lt (hH_lt_K j I hj) hi.symm)
          · subst hj'; simp only [H1, Function.update_self, Slot.real.injEq] at hj
            simp only [H1, Function.update_of_ne hi'] at hi
            exact False.elim (ne_of_lt (hH_lt_K i I hi) hj.symm)
          · simp only [H1, Function.update_of_ne hi'] at hi
            simp only [H1, Function.update_of_ne hj'] at hj
            exact hdist i j I hi hj
        · intro c hc J hJP hJK ⟨j, hj⟩
          rw [Option.some.injEq] at hc; subst hc
          rcases eq_or_lt_of_le hJK with rfl | hJlt
          · exact ⟨jstar, J, hKP, Function.update_self jstar _ H, Or.inl rfl⟩
          · have hj_ne : j ≠ jstar := by
              intro heq; subst heq; simp only [H1, Function.update_self] at hj
              exact not_lt_of_ge (le_trans (Interval.finish_le_of_lt hJlt) hj) J.lt
            simp only [H1, Function.update_of_ne hj_ne] at hj
            obtain ⟨c', hc', hJc'⟩ := hno_between J hJP hJlt
            obtain ⟨q, X, hXP, hHq, hqcov⟩ := hcov c' hc' J hJP hJc' ⟨j, hj⟩
            by_cases hqj : q = jstar
            · subst hqj
              have hX_av : Slot.avail (H q) K := (latestAvailSlot_spec hlat).1
              rw [hHq] at hX_av
              refine ⟨q, K, hKP, Function.update_self q _ H, Or.inr ?_⟩
              rcases hqcov with rfl | hJX
              · exact hX_av
              · exact le_trans hJX (le_trans (le_of_lt X.lt) hX_av)
            · exact ⟨q, X, hXP, by simp only [H1, Function.update_of_ne hqj]; exact hHq, hqcov⟩
  -- Apply `hgen` to `pre` with `cut = stateMaxReal hm G`
  have hpw_tail : (partTail P hm G).Pairwise (· < ·) := by
    cases hsr : stateMaxReal hm G with
    | none =>
      rw [partTail_of_none P hsr]
      exact ((Finset.pairwise_sort P (· ≤ ·)).and (Finset.sort_nodup P (· ≤ ·))).imp
        fun ⟨h1, h2⟩ => lt_of_le_of_ne h1 h2
    | some Im =>
      rw [partTail_of_some P hsr]
      exact ((Finset.pairwise_sort (P.filter (fun K => Im < K)) (· ≤ ·)).and
        (Finset.sort_nodup _ _)).imp fun ⟨h1, h2⟩ => lt_of_le_of_ne h1 h2
  have hpw_pre : pre.Pairwise (· < ·) := (List.pairwise_append.mp (hsplit ▸ hpw_tail)).1
  have hmem_tail : ∀ K, K ∈ partTail P hm G ↔
      K ∈ P ∧ ∀ c, stateMaxReal hm G = some c → c < K := by
    intro K
    cases h : stateMaxReal hm G with
    | none => simp [partTail_of_none P h, Finset.mem_sort]
    | some Im => simp [partTail_of_some P h, Finset.mem_sort, Finset.mem_filter]
  have hpre_P : ∀ K ∈ pre, K ∈ P := fun K hK =>
    ((hmem_tail K).mp (hsplit ▸ List.mem_append_left suf hK)).1
  have hpre_gt : ∀ c, stateMaxReal hm G = some c → ∀ K ∈ pre, c < K := fun c hc K hK =>
    ((hmem_tail K).mp (hsplit ▸ List.mem_append_left suf hK)).2 c hc
  have hpre_seg : ∀ K ∈ P, (∀ c, stateMaxReal hm G = some c → c < K) →
      ∀ X ∈ pre, K ≤ X → K ∈ pre := by
    intro K hKP hKgt X hXpre hKX
    have hKmem : K ∈ pre ++ suf := hsplit ▸ (hmem_tail K).mpr ⟨hKP, hKgt⟩
    rcases List.mem_append.mp hKmem with h1 | h2
    · exact h1
    · have hXltK := (List.pairwise_append.mp (hsplit ▸ hpw_tail)).2.2 X hXpre K h2
      exact False.elim (not_lt_of_ge hKX hXltK)
  have hle_cut : ∀ j I, G j = Slot.real I → ∃ c, stateMaxReal hm G = some c ∧ I ≤ c := by
    intro j I hGj
    have hle : Slot.real I ≤ G ⟨m - 1, by omega⟩ :=
      hGj ▸ hv.1 (Fin.mk_le_mk.mpr (by have := j.2; omega))
    cases hlast : G ⟨m - 1, by omega⟩ with
    | orig _ => rw [hlast] at hle; exact False.elim hle
    | real Im =>
      rw [hlast] at hle
      exact ⟨Im, by rw [stateMaxReal_of_mono hm hv.1, hlast], hle⟩
  obtain ⟨hmem', hdist', hcov'⟩ := hgen pre G (stateMaxReal hm G) hpw_pre hpre_P hpre_gt hpre_seg
    hv.2.1 hle_cut hv.2.2.1 hv.2.2.2
  have hms := slotsMultiset_sortVec (slotSimList m G pre).1
  refine ⟨sortVec_mono _, fun j => ?_, distinct_reals_of_multiset hms.symm hdist',
    coveredBelow_of_multiset hms.symm hcov'⟩
  obtain ⟨i, hi⟩ :=
    (mem_range_sortVec_iff (slotSimList m G pre).1 (sortVec (slotSimList m G pre).1 j)).mp ⟨j, rfl⟩
  rw [← hi]; exact hmem' i

/-- `ValidGeneralState` is preserved by `nextAcceptedInPart` + `sortVec`, and the new maximum
slot is `Slot.real Iplus`. -/
theorem validGeneralState_nextGreedyState {P : Finset (Interval α)} {m : ℕ} {hm : 1 ≤ m}
    {G : Fin m → Slot α} (hv : ValidGeneralState P hm G)
    {Iplus : Interval α} (hnext : nextAcceptedInPart P hm G = some Iplus) :
    let G' := sortVec (slotStep m G Iplus).1
    ValidGeneralState P hm G' ∧
    G' ⟨m - 1, by omega⟩ = Slot.real Iplus ∧
    (∀ j : Fin m, G j < Slot.real Iplus) := by
  obtain ⟨hIP, hIav, hIgt, _, hmax', _⟩ := slotSimList_partTail_some hm hnext
  have hlt_all : ∀ j : Fin m, G j < Slot.real Iplus := fun j => by
    cases hGj : G j with
    | orig _ => trivial
    | real X =>
      have hle_max : Slot.real X ≤ G ⟨m - 1, by omega⟩ :=
        hGj ▸ hv.1 (Fin.mk_le_mk.mpr (by have := j.2; omega))
      cases hlast : G ⟨m - 1, by omega⟩ with
      | orig _ => rw [hlast] at hle_max; exact False.elim hle_max
      | real Im =>
        rw [hlast] at hle_max
        have hsr : stateMaxReal hm G = some Im := by
          rw [stateMaxReal_of_mono hm hv.1, hlast]
        exact lt_of_le_of_lt hle_max (hIgt Im hsr)
  have hlat : ∃ jstar, latestAvailSlot m G Iplus = some jstar := by
    cases h : latestAvailSlot m G Iplus with
    | none => obtain ⟨j, hj⟩ := hIav; exact absurd hj (latestAvailSlot_eq_none_iff.mp h j)
    | some jstar => exact ⟨jstar, rfl⟩
  obtain ⟨jstar, hjstar⟩ := hlat
  have hstep_eq : (slotStep m G Iplus).1 = Function.update G jstar (Slot.real Iplus) := by
    rw [slotStep_of_some hjstar]
  have hIplus_ps : Slot.real Iplus ∈ partSlots P := mem_partSlots_real hIP
  set Graw := (slotStep m G Iplus).1
  set G' := sortVec Graw
  have hms := slotsMultiset_sortVec Graw
  have hmem' : ∀ j, G' j ∈ partSlots P ∧ G' j ≠ Slot.orig ⊤ ∧
      (∀ u, G' j = Slot.orig u → ValidOrig P u) := fun j => by
    obtain ⟨i, hi⟩ := (mem_range_sortVec_iff Graw (G' j)).mp ⟨j, rfl⟩
    rw [← hi, hstep_eq]
    by_cases hij : i = jstar
    · subst hij; rw [Function.update_self]
      exact ⟨hIplus_ps, (by intro h; cases h), fun _ h => by cases h⟩
    · rw [Function.update_of_ne hij]; exact hv.2.1 i
  have hdist_raw : ∀ i j I, Graw i = Slot.real I → Graw j = Slot.real I → i = j := by
    intro i j I hi hj
    rw [hstep_eq] at hi hj
    by_cases hi' : i = jstar <;> by_cases hj' : j = jstar
    · exact hi'.trans hj'.symm
    · subst hi'; rw [Function.update_self] at hi; rw [Function.update_of_ne hj'] at hj
      have hIeq : Iplus = I := Slot.real.inj hi
      subst hIeq; exact absurd (hj ▸ hlt_all j) (lt_irrefl _)
    · subst hj'; rw [Function.update_self] at hj; rw [Function.update_of_ne hi'] at hi
      have hIeq : Iplus = I := Slot.real.inj hj
      subst hIeq; exact absurd (hi ▸ hlt_all i) (lt_irrefl _)
    · rw [Function.update_of_ne hi'] at hi; rw [Function.update_of_ne hj'] at hj
      exact hv.2.2.1 i j I hi hj
  have hdist' := distinct_reals_of_multiset hms.symm hdist_raw
  have hcov' : CoveredBelow P hm G' :=
    coveredBelow_of_multiset hms.symm (coveredBelow_nextStep hv.2.2.2 hnext)
  have hlast' : G' ⟨m - 1, by omega⟩ = Slot.real Iplus := by
    have hsr : stateMaxReal hm G' = some Iplus :=
      (stateMaxReal_eq_of_multiset hm hms).trans hmax'
    rw [stateMaxReal_of_mono hm (sortVec_mono Graw)] at hsr
    change (match G' ⟨m - 1, by omega⟩ with | .orig _ => none | .real I => some I) =
      some Iplus at hsr
    cases hl : G' ⟨m - 1, by omega⟩ with
    | orig _ => rw [hl] at hsr; cases hsr
    | real X => rw [hl] at hsr; exact congrArg Slot.real (Option.some.inj hsr)
  exact ⟨⟨sortVec_mono Graw, hmem', hdist', hcov'⟩, hlast', hlt_all⟩

/-- **Fast `Slot.orig ⊤` Exit**: Whenever `ValidOrig P ⊤`, no two intervals in `P` are
compatible, so no `Slot.real` slot can ever accept a subsequent interval in `P`. -/
theorem no_compat_of_validOrig_top {P : Finset (Interval α)} (hv : ValidOrig P ⊤) :
    ∀ X ∈ P, ∀ K ∈ P, ¬ X.finish ≤ K.start := by
  intro X hXP K hKP hcomp
  have htop := hv X hXP K hKP hcomp
  exact WithTop.coe_ne_top (top_le_iff.mp htop)

/-! ### Strictly Increasing Slot-Rank Sum Measure for Reverse-Sweep DP -/

/-- Index of slot `s` in the sorted list of `partSlots P`. -/
@[expose] def slotRank (P : Finset (Interval α)) (s : Slot α) : ℕ :=
  ((partSlots P).sort (· ≤ ·)).idxOf s

/-- Express `slotRank P s` as the position of `s` in `(partSlots P).sort (· ≤ ·)`. -/
theorem slotRank_eq_idxOf (P : Finset (Interval α)) (s : Slot α) :
    slotRank P s = ((partSlots P).sort (· ≤ ·)).idxOf s := rfl

theorem slotRank_lt_of_lt {P : Finset (Interval α)} {s₁ s₂ : Slot α}
    (h1 : s₁ ∈ partSlots P) (h2 : s₂ ∈ partSlots P) (hlt : s₁ < s₂) :
    slotRank P s₁ < slotRank P s₂ := by
  set L := (partSlots P).sort (· ≤ ·)
  have h1m : s₁ ∈ L := (Finset.mem_sort _).mpr h1
  have h2m : s₂ ∈ L := (Finset.mem_sort _).mpr h2
  have h1lt : L.idxOf s₁ < L.length := List.idxOf_lt_length_of_mem h1m
  have h2lt : L.idxOf s₂ < L.length := List.idxOf_lt_length_of_mem h2m
  have hpw := Finset.pairwise_sort (partSlots P) (· ≤ ·)
  by_contra hge
  have hle : L.idxOf s₂ ≤ L.idxOf s₁ := Nat.le_of_not_lt hge
  rcases eq_or_lt_of_le hle with heq | hgt
  · have hget : L[L.idxOf s₁]'h1lt = L[L.idxOf s₂]'h2lt := by simp [heq]
    rw [List.getElem_idxOf h1lt, List.getElem_idxOf h2lt] at hget
    exact ne_of_lt hlt hget
  · have h21 := List.pairwise_iff_getElem.mp hpw (L.idxOf s₂) (L.idxOf s₁) h2lt h1lt hgt
    rw [List.getElem_idxOf h1lt, List.getElem_idxOf h2lt] at h21
    exact not_lt_of_ge h21 hlt

theorem slotRank_le_of_le {P : Finset (Interval α)} {s₁ s₂ : Slot α}
    (h1 : s₁ ∈ partSlots P) (h2 : s₂ ∈ partSlots P) (hle : s₁ ≤ s₂) :
    slotRank P s₁ ≤ slotRank P s₂ := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (slotRank_lt_of_lt h1 h2 hlt)

/-- Sum of `slotRank` across all `m` machines in state `G`. -/
@[expose] def stateRankSum (P : Finset (Interval α)) {m : ℕ} (G : Fin m → Slot α) : ℕ :=
  ((List.finRange m).map (fun j => slotRank P (G j))).sum

/-- Express `stateRankSum P G` as the sum of `slotRank P (G j)` over `List.finRange m`. -/
theorem stateRankSum_eq_sum (P : Finset (Interval α)) {m : ℕ} (G : Fin m → Slot α) :
    stateRankSum P G = ((List.finRange m).map (fun j => slotRank P (G j))).sum := rfl

theorem stateRankSum_eq_of_multiset (P : Finset (Interval α)) {m : ℕ} {G₁ G₂ : Fin m → Slot α}
    (hms : slotsMultiset G₁ = slotsMultiset G₂) :
    stateRankSum P G₁ = stateRankSum P G₂ := by
  have hperm : ((List.finRange m).map G₁).Perm ((List.finRange m).map G₂) :=
    Multiset.coe_eq_coe.mp hms
  unfold stateRankSum
  have hmap : ((List.finRange m).map (fun j => slotRank P (G₁ j))).Perm
      ((List.finRange m).map (fun j => slotRank P (G₂ j))) := by
    have h1 : (List.finRange m).map (fun j => slotRank P (G₁ j)) =
        ((List.finRange m).map G₁).map (slotRank P) := by rw [List.map_map]; rfl
    have h2 : (List.finRange m).map (fun j => slotRank P (G₂ j)) =
        ((List.finRange m).map G₂).map (slotRank P) := by rw [List.map_map]; rfl
    rw [h1, h2]
    exact hperm.map (slotRank P)
  exact hmap.sum_eq

theorem stateRankSum_lt_of_update {P : Finset (Interval α)} {m : ℕ} {G : Fin m → Slot α}
    (hmem : ∀ j, G j ∈ partSlots P) {jstar : Fin m} {sNew : Slot α}
    (hnew : sNew ∈ partSlots P) (hlt : G jstar < sNew) :
    stateRankSum P G < stateRankSum P (Function.update G jstar sNew) := by
  have hgen : ∀ (js : List (Fin m)), js.Nodup → jstar ∈ js →
      (js.map (fun j => slotRank P (G j))).sum <
      (js.map (fun j => slotRank P (Function.update G jstar sNew j))).sum := by
    intro js
    induction js with
    | nil => intro _ h; cases h
    | cons a tl ih =>
      intro hnd hmem_js
      obtain ⟨ha_not, htl_nd⟩ := List.nodup_cons.mp hnd
      simp only [List.map_cons, List.sum_cons]
      by_cases haj : a = jstar
      · subst haj
        have hlt_rk := slotRank_lt_of_lt (hmem a) hnew hlt
        have htl_eq : tl.map (fun j => slotRank P (Function.update G a sNew j)) =
            tl.map (fun j => slotRank P (G j)) := by
          apply List.map_congr_left
          intro x hx
          rw [Function.update_of_ne (fun h => ha_not (by rwa [← h]))]
        rw [Function.update_self, htl_eq]
        omega
      · rw [Function.update_of_ne haj]
        have htl_mem : jstar ∈ tl := (List.mem_cons.mp hmem_js).resolve_left (Ne.symm haj)
        have hih := ih htl_nd htl_mem
        omega
  exact hgen (List.finRange m) (List.nodup_finRange m) (List.mem_finRange jstar)

theorem stateRankSum_le_of_pointwise {P : Finset (Interval α)} {m : ℕ} {G₁ G₂ : Fin m → Slot α}
    (h1 : ∀ j, G₁ j ∈ partSlots P) (h2 : ∀ j, G₂ j ∈ partSlots P) (hle : ∀ j, G₁ j ≤ G₂ j) :
    stateRankSum P G₁ ≤ stateRankSum P G₂ := by
  unfold stateRankSum
  have hgen : ∀ js : List (Fin m),
      (js.map (fun j => slotRank P (G₁ j))).sum ≤ (js.map (fun j => slotRank P (G₂ j))).sum := by
    intro js
    induction js with
    | nil => exact le_rfl
    | cons a tl ih =>
      simp only [List.map_cons, List.sum_cons]
      have := slotRank_le_of_le (h1 a) (h2 a) (hle a)
      omega
  exact hgen (List.finRange m)

theorem stateRankSum_le_max (P : Finset (Interval α)) {m : ℕ} (G : Fin m → Slot α) :
    stateRankSum P G ≤ m * (partSlots P).card := by
  unfold stateRankSum
  have hgen : ∀ js : List (Fin m),
      (js.map (fun j => slotRank P (G j))).sum ≤ js.length * (partSlots P).card := by
    intro js
    induction js with
    | nil => simp
    | cons a tl ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      have hle : slotRank P (G a) ≤ (partSlots P).card := by
        unfold slotRank
        exact (List.idxOf_le_length).trans (by rw [Finset.length_sort])
      omega
  simpa using hgen (List.finRange m)

end GeneralStateInvariants

end Papers.arxiv_2203_14310

