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

public import Papers.arxiv_2203_14310.Defs
public import Papers.arxiv_2203_14310.RangeMinTree
public import CslibFrontier.DataStructure.AVLTree.Erase
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith

/-!
# Active-Interval Maintenance & Greedy-Tree Reconnection (§2.1–2.2)

This module formalizes §2.1 and the combinatorial core of §2.2 of `arXiv:2203.14310`:
* Geometric Pareto-front equivalence (`IntervalDominates`, `isActive_iff_not_dominated`) and
  monotonicity of `activeSet`.
* `avlPredecessor` / `avlPredecessorWithCost` on `Cslib.DataStructure.AVLTree`.
* `IncActiveState`: insert-only active-set maintenance in `O(log n)` amortized visits.
* `DecActiveState`: delete-only active-set maintenance on `AVLTree` + `RangeMinTree` with
  `O(n log n)` build and `O(log n)` amortized deletion visits (`lemma_decremental_active`,
  `lemma:decremental_active`, `main.tex:439-478`).
* `proposition_predecessors_range` (`proposition:predecessors_range`, `main.tex:485-496`),
  `decremental_reconnection_partition` (`main.tex:519-538`), and
  `incremental_reconnection_partition` (Remark 9, `main.tex:601-616`).
-/

public section

namespace Papers.arxiv_2203_14310

open Cslib.DataStructure

section ActiveCombinatorics

variable {α : Type} [LinearOrder α]

/-! ### Geometric Pareto Dominance & Active-Set Order Properties -/

/-- Point-dominance relation (`main.tex:447-452`): under `(s, f) ↦ (s, -f)`, interval `J` dominates
`I` when `J ≠ I` and `J` is contained inside `I` (`I.start ≤ J.start ∧ J.finish ≤ I.finish`). -/
@[expose] def IntervalDominates (J I : Interval α) : Prop :=
  J ≠ I ∧ ContainedIn J I

/-- Under `DistinctEndpoints S`, `IntervalDominates J I` is equivalent to strict planar dominance
`I.start < J.start ∧ J.finish < I.finish` (`main.tex:448`). -/
theorem intervalDominates_iff_strict {S : Finset (Interval α)} (hd : DistinctEndpoints S)
    {I J : Interval α} (hI : I ∈ S) (hJ : J ∈ S) :
    IntervalDominates J I ↔ I.start < J.start ∧ J.finish < I.finish := by
  constructor
  · rintro ⟨hne, hs, hf⟩
    refine ⟨lt_of_le_of_ne hs ?_, lt_of_le_of_ne hf ?_⟩
    · intro heq; exact hne (hd.1 J hJ I hI heq.symm)
    · intro heq; exact hne (hd.2.1 J hJ I hI heq)
  · rintro ⟨hs, hf⟩
    exact ⟨fun heq => lt_irrefl _ (heq ▸ hs), le_of_lt hs, le_of_lt hf⟩

/-- An interval `I ∈ S` is active iff no interval in `S` dominates it (`main.tex:451-452`). -/
theorem isActive_iff_not_dominated {S : Finset (Interval α)} {I : Interval α} :
    IsActive S I ↔ I ∈ S ∧ ∀ J ∈ S, ¬ IntervalDominates J I := by
  rw [isActive_iff]
  unfold IntervalDominates
  constructor
  · rintro ⟨hI, h⟩; exact ⟨hI, fun J hJ ⟨hne, hc⟩ => h J hJ hne hc⟩
  · rintro ⟨hI, h⟩; exact ⟨hI, fun J hJ hne hc => h J hJ ⟨hne, hc⟩⟩

/-- Distinct active intervals have distinct start times. -/
theorem activeSet_start_inj {S : Finset (Interval α)} {I J : Interval α}
    (hI : I ∈ activeSet S) (hJ : J ∈ activeSet S) (hs : I.start = J.start) : I = J := by
  have hIa := mem_activeSet_iff.mp hI
  have hJa := mem_activeSet_iff.mp hJ
  by_contra hne
  rcases le_total I.finish J.finish with hle | hle
  · exact hJa.2 I hIa.1 hne ⟨le_of_eq hs.symm, hle⟩
  · exact hIa.2 J hJa.1 (Ne.symm hne) ⟨le_of_eq hs, hle⟩

/-- Distinct active intervals have distinct finish times. -/
theorem activeSet_finish_inj {S : Finset (Interval α)} {I J : Interval α}
    (hI : I ∈ activeSet S) (hJ : J ∈ activeSet S) (hf : I.finish = J.finish) : I = J := by
  have hIa := mem_activeSet_iff.mp hI
  have hJa := mem_activeSet_iff.mp hJ
  by_contra hne
  rcases le_total I.start J.start with hle | hle
  · exact hIa.2 J hJa.1 (Ne.symm hne) ⟨hle, le_of_eq hf.symm⟩
  · exact hJa.2 I hIa.1 hne ⟨hle, le_of_eq hf⟩

/-- On `activeSet S`, the `Interval` order, `StartOrd` order, `start`, and `finish` all agree. -/
theorem activeSet_order_equiv {S : Finset (Interval α)} {I J : Interval α}
    (hI : I ∈ activeSet S) (hJ : J ∈ activeSet S) :
    (I < J ↔ I.start < J.start) ∧
    (StartOrd.mk I < StartOrd.mk J ↔ I.start < J.start) ∧
    (I < J ↔ I.finish < J.finish) := by
  have hmono := activeSet_monotonic hI hJ
  have h1 : I < J ↔ I.finish < J.finish := by
    constructor
    · intro hlt
      rcases hlt with hf | ⟨hf, hs⟩
      · exact hf
      · exact absurd (activeSet_finish_inj hI hJ hf) (fun heq => lt_irrefl _ (heq ▸ hs))
    · exact Interval.lt_of_finish_lt
  have h2 : StartOrd.mk I < StartOrd.mk J ↔ I.start < J.start := by
    constructor
    · intro hlt
      rcases hlt with hs | ⟨hs, hf⟩
      · exact hs
      · exact absurd (activeSet_start_inj hI hJ hs) (fun heq => lt_irrefl _ (heq ▸ hf))
    · exact Or.inl
  exact ⟨h1.trans hmono.symm, h2, h1⟩

/-- Monotonicity of `.val.start` with respect to `StartOrd`. -/
theorem startOrd_start_le_of_le {x y : StartOrd α} (h : x ≤ y) : x.val.start ≤ y.val.start := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · exact le_rfl
  · rcases hlt with hs | ⟨hs, _⟩
    · exact le_of_lt hs
    · exact le_of_eq hs

/-- Every active interval in `S` remains active in `S.erase K` (unless it equals `K`). -/
theorem activeSet_subset_erase {S : Finset (Interval α)} {K I : Interval α}
    (hI : I ∈ activeSet S) (hne : I ≠ K) : I ∈ activeSet (S.erase K) := by
  have hIa := mem_activeSet_iff.mp hI
  rw [mem_activeSet_iff]
  exact ⟨Finset.mem_erase.mpr ⟨hne, hIa.1⟩,
    fun J hJ hJI => hIa.2 J (Finset.mem_of_mem_erase hJ) hJI⟩

/-- Deleting an inactive interval does not change `activeSet`. -/
theorem activeSet_erase_of_not_active {S : Finset (Interval α)} {K : Interval α}
    (hK : K ∉ activeSet S) : activeSet (S.erase K) = activeSet S := by
  ext I
  constructor
  · intro hI
    have hIa := mem_activeSet_iff.mp hI
    have hIS : I ∈ S := Finset.mem_of_mem_erase hIa.1
    rw [mem_activeSet_iff]
    refine ⟨hIS, fun J hJS hJI hcJI => ?_⟩
    obtain ⟨A, hAa, hcAJ⟩ := exists_active_containedIn hJS
    have hAI : ContainedIn A I := ⟨le_trans hcJI.1 hcAJ.1, le_trans hcAJ.2 hcJI.2⟩
    have hAK : A ≠ K := fun heq => hK (heq ▸ hAa)
    have hA_er : A ∈ S.erase K := Finset.mem_erase.mpr ⟨hAK, activeSet_subset S hAa⟩
    by_cases hAIeq : A = I
    · subst hAIeq
      have : J = A := Interval.ext (le_antisymm hcAJ.1 hcJI.1) (le_antisymm hcJI.2 hcAJ.2)
      exact hJI this
    · exact hIa.2 A hA_er hAIeq hAI
  · intro hI
    exact activeSet_subset_erase hI (fun heq => hK (heq ▸ hI))

/-- An interval `I` is active in `insert I S` iff no `J ∈ activeSet S` with `J ≠ I` is contained
in `I`. -/
theorem isActive_insert_self_iff {S : Finset (Interval α)} {I : Interval α} :
    IsActive (insert I S) I ↔ ∀ J ∈ activeSet S, J ≠ I → ¬ ContainedIn J I := by
  constructor
  · intro h J hJa hne
    exact h.2 J (Finset.mem_insert_of_mem (activeSet_subset S hJa)) hne
  · intro h
    refine ⟨Finset.mem_insert_self I S, fun J hJ hne hc => ?_⟩
    rcases Finset.mem_insert.mp hJ with rfl | hJS
    · exact hne rfl
    · obtain ⟨A, hAa, hcAJ⟩ := exists_active_containedIn hJS
      have hcAI : ContainedIn A I := ⟨le_trans hc.1 hcAJ.1, le_trans hcAJ.2 hc.2⟩
      by_cases hAI : A = I
      · subst hAI
        exact hne (Interval.ext (le_antisymm hcAJ.1 hc.1) (le_antisymm hc.2 hcAJ.2))
      · exact h A hAa hAI hcAI

/-- If `I` is NOT active in `insert I S`, then `activeSet (insert I S) = activeSet S`. -/
theorem activeSet_insert_of_not_active {S : Finset (Interval α)} {I : Interval α}
    (hI : ¬ IsActive (insert I S) I) : activeSet (insert I S) = activeSet S := by
  ext J
  constructor
  · intro hJ
    have hJa := mem_activeSet_iff.mp hJ
    have hne : J ≠ I := fun heq => hI (heq ▸ hJa)
    rw [mem_activeSet_iff]
    refine ⟨(Finset.mem_insert.mp hJa.1).resolve_left hne, fun K hKS hKJ => ?_⟩
    exact hJa.2 K (Finset.mem_insert_of_mem hKS) hKJ
  · intro hJ
    have hJa := mem_activeSet_iff.mp hJ
    rw [mem_activeSet_iff]
    refine ⟨Finset.mem_insert_of_mem hJa.1, fun K hK hKJ hcKJ => ?_⟩
    rcases Finset.mem_insert.mp hK with rfl | hKS
    · rw [isActive_insert_self_iff] at hI
      push Not at hI
      obtain ⟨A, hAa, hAI, hcAI⟩ := hI
      have hcAJ : ContainedIn A J := ⟨le_trans hcKJ.1 hcAI.1, le_trans hcAI.2 hcKJ.2⟩
      by_cases hAJ : A = J
      · subst hAJ
        exact hKJ (Interval.ext (le_antisymm hcAI.1 hcKJ.1) (le_antisymm hcKJ.2 hcAI.2))
      · exact hJa.2 A (activeSet_subset S hAa) hAJ hcAJ
    · exact hJa.2 K hKS hKJ hcKJ

/-- If `I` IS active in `insert I S`, then `activeSet (insert I S)` consists of `I` together with
all `J ∈ activeSet S` not dominated by `I`. -/
theorem activeSet_insert_of_active {S : Finset (Interval α)} {I : Interval α}
    (hI : IsActive (insert I S) I) :
    activeSet (insert I S) =
      insert I ((activeSet S).filter (fun J => ¬ ContainedIn I J)) := by
  ext J
  simp only [Finset.mem_insert, Finset.mem_filter, mem_activeSet_iff]
  constructor
  · intro hJa
    by_cases hJI : J = I
    · exact Or.inl hJI
    · right
      have hJS : J ∈ S := (Finset.mem_insert.mp hJa.1).resolve_left hJI
      exact ⟨⟨hJS, fun K hKS hKJ => hJa.2 K (Finset.mem_insert_of_mem hKS) hKJ⟩,
        hJa.2 I (Finset.mem_insert_self I S) (Ne.symm hJI)⟩
  · rintro (rfl | ⟨hJa, hnotc⟩)
    · exact hI
    · refine ⟨Finset.mem_insert_of_mem hJa.1, fun K hK hKJ hcKJ => ?_⟩
      rcases Finset.mem_insert.mp hK with rfl | hKS
      · exact hnotc hcKJ
      · exact hJa.2 K hKS hKJ hcKJ

end ActiveCombinatorics

/-! ### Strict Predecessor on `Cslib.DataStructure.AVLTree` -/

section AVLPredecessor

variable {κ : Type} [LinearOrder κ]

/-- Strict predecessor query on `Cslib.DataStructure.AVLTree κ`, returning `(pred?, visits)`. -/
@[expose] def avlPredWithCost (x : κ) : AVLTree κ → Option κ × ℕ
  | .nil => (none, 1)
  | .node a _ l r =>
    if a < x then
      let res := avlPredWithCost x r
      (res.1.or (some a), res.2 + 1)
    else
      let res := avlPredWithCost x l
      (res.1, res.2 + 1)

/-- Correctness and `cachedHeight + 1` visit bound of `avlPredWithCost`. -/
theorem avlPredWithCost_spec (x : κ) {t : AVLTree κ} (ht : t.Valid) :
    let res := avlPredWithCost x t
    (res.1 = none → ∀ y ∈ t.elements, x ≤ y) ∧
    (∀ p, res.1 = some p → p ∈ t.elements ∧ p < x ∧ ∀ y ∈ t.elements, y < x → y ≤ p) ∧
    res.2 ≤ t.cachedHeight + 1 := by
  induction t with
  | nil =>
    simp [avlPredWithCost, AVLTree.elements, SearchTree.elements, AVLTree.toBinaryTree,
      AVLTree.cachedHeight]
  | node a h l r ihl ihr =>
    obtain ⟨⟨hol, hor, hl_a, ha_r⟩, ⟨hh, hcl, hcr⟩, ⟨hlr, hrl, hbl, hbr⟩⟩ := ht
    have hvl : l.Valid := ⟨hol, hcl, hbl⟩
    have hvr : r.Valid := ⟨hor, hcr, hbr⟩
    dsimp only [avlPredWithCost]
    split_ifs with hax
    · obtain ⟨hnone, hsome, hcost⟩ := ihr hvr
      refine ⟨?_, ?_, by simp only [AVLTree.cachedHeight]; omega⟩
      · intro h
        cases hr1 : (avlPredWithCost x r).1 with
        | none => simp [hr1] at h
        | some p => simp [hr1] at h
      · intro p hp
        cases hr1 : (avlPredWithCost x r).1 with
        | none =>
          rw [hr1] at hp; cases hp
          refine ⟨AVLTree.mem_elements_node.mpr (Or.inl rfl), hax, fun y hy hyx => ?_⟩
          rcases AVLTree.mem_elements_node.mp hy with rfl | hyl | hyr
          · exact le_rfl
          · exact le_of_lt (hl_a y hyl)
          · exact absurd hyx (not_lt_of_ge (hnone hr1 y hyr))
        | some q =>
          rw [hr1] at hp; cases hp
          obtain ⟨hqm, hqx, hqmax⟩ := hsome p hr1
          refine ⟨AVLTree.mem_elements_node.mpr (Or.inr (Or.inr hqm)), hqx, fun y hy hyx => ?_⟩
          rcases AVLTree.mem_elements_node.mp hy with rfl | hyl | hyr
          · exact le_of_lt (ha_r p hqm)
          · exact le_of_lt (lt_trans (hl_a y hyl) (ha_r p hqm))
          · exact hqmax y hyr hyx
    · obtain ⟨hnone, hsome, hcost⟩ := ihl hvl
      have hxa : x ≤ a := le_of_not_gt hax
      refine ⟨?_, ?_, by simp only [AVLTree.cachedHeight]; omega⟩
      · intro h y hy
        rcases AVLTree.mem_elements_node.mp hy with rfl | hyl | hyr
        · exact hxa
        · exact hnone h y hyl
        · exact le_of_lt (lt_of_le_of_lt hxa (ha_r y hyr))
      · intro p hp
        obtain ⟨hpm, hpx, hpmax⟩ := hsome p hp
        refine ⟨AVLTree.mem_elements_node.mpr (Or.inr (Or.inl hpm)), hpx, fun y hy hyx => ?_⟩
        rcases AVLTree.mem_elements_node.mp hy with rfl | hyl | hyr
        · exact absurd hyx (not_lt_of_ge hxa)
        · exact hpmax y hyl hyx
        · exact absurd hyx (not_lt_of_ge (le_of_lt (lt_of_le_of_lt hxa (ha_r y hyr))))

/-- Visit-counted strict successor wrapper around `Cslib.DataStructure.AVLTree.successor`. -/
@[expose] def avlSuccWithCost (x : κ) (t : AVLTree κ) : Option κ × ℕ :=
  (AVLTree.successor x t, AVLTree.successorVisits x t + 1)

/-- Correctness and `cachedHeight + 1` visit bound of `avlSuccWithCost`. -/
theorem avlSuccWithCost_spec (x : κ) {t : AVLTree κ} (ht : t.Valid) :
    let res := avlSuccWithCost x t
    (res.1 = none → ∀ y ∈ t.elements, y ≤ x) ∧
    (∀ s, res.1 = some s → s ∈ t.elements ∧ x < s ∧ ∀ y ∈ t.elements, x < y → s ≤ y) ∧
    res.2 ≤ t.cachedHeight + 1 := by
  have hsp := AVLTree.successor_spec ht.ordered x
  have hvc := AVLTree.successorVisits_le_cachedHeight ht.heightConsistent x
  refine ⟨?_, ?_, by simp only [avlSuccWithCost]; omega⟩
  · intro hnone y hy
    rw [avlSuccWithCost] at hnone
    dsimp only at hnone
    rw [hnone] at hsp
    by_contra hlt
    have hmem : y ∈ t.elements.filter (x < ·) := Finset.mem_filter.mpr ⟨hy, lt_of_not_ge hlt⟩
    exact (Finset.eq_empty_iff_forall_notMem.mp hsp y) hmem
  · intro s hs
    rw [avlSuccWithCost] at hs
    dsimp only at hs
    rw [hs] at hsp
    have hmem := Finset.mem_filter.mp hsp.1
    exact ⟨hmem.1, hmem.2, fun y hy hxy => hsp.2 y (Finset.mem_filter.mpr ⟨hy, hxy⟩)⟩

private theorem two_pow_half_succ_le_fib_aux : ∀ h : ℕ, 2 ^ ((h + 1) / 2) ≤ Nat.fib (h + 2)
  | 0 => by decide
  | 1 => by decide
  | h + 2 => by
    have ih := two_pow_half_succ_le_fib_aux h
    have hmono : Nat.fib (h + 2) ≤ Nat.fib (h + 2 + 1) := Nat.fib_le_fib_succ
    rw [Nat.add_right_comm h 2 1, Nat.add_div_right _ zero_lt_two, pow_succ, Nat.fib_add_two]
    omega

private theorem avl_numNodes_eq_card_elements {t : AVLTree κ} (ho : t.Ordered) :
    t.numNodes = t.elements.card := by
  induction t with
  | nil => simp [AVLTree.numNodes, AVLTree.elements, SearchTree.elements]
  | node k h l r ihl ihr =>
    obtain ⟨hol, hor, hl_lt, hr_gt⟩ := ho
    have hdisj : Disjoint l.elements r.elements := by
      rw [Finset.disjoint_left]
      intro x hxl hxr
      exact lt_asymm (hl_lt x hxl) (hr_gt x hxr)
    have hnot_u : k ∉ l.elements ∪ r.elements := by
      simp only [Finset.mem_union, not_or]
      exact ⟨fun hl => lt_irrefl k (hl_lt k hl), fun hr => lt_irrefl k (hr_gt k hr)⟩
    have hel : (AVLTree.node k h l r).elements = insert k (l.elements ∪ r.elements) := by
      ext x
      simp only [AVLTree.mem_elements_node, Finset.mem_insert, Finset.mem_union]
    rw [hel, Finset.card_insert_of_notMem hnot_u, Finset.card_union_of_disjoint hdisj,
      ← ihl hol, ← ihr hor]
    simp [AVLTree.numNodes]

/-- Helper: logarithmic height bound on any valid `AVLTree κ`. -/
theorem avl_cachedHeight_le_two_mul_log {t : AVLTree κ} (ht : t.Valid) :
    t.cachedHeight ≤ 2 * Nat.log 2 (t.elements.card + 1) := by
  have hfib := AVLTree.fib_height_le_numNodes_add_one ht.heightConsistent ht.balanced
  rw [avl_numNodes_eq_card_elements ht.ordered] at hfib
  have hpow : 2 ^ ((t.cachedHeight + 1) / 2) ≤ t.elements.card + 1 :=
    le_trans (two_pow_half_succ_le_fib_aux t.cachedHeight) hfib
  have hlog : (t.cachedHeight + 1) / 2 ≤ Nat.log 2 (t.elements.card + 1) :=
    Nat.le_log_of_pow_le Nat.one_lt_two hpow
  omega

end AVLPredecessor

/-! ### Insert-Only Active-Set Maintenance (`lemma:decremental_active`, Part 1) -/

section IncActive

/-- Concrete insert-only active-set data structure (`main.tex:460-467`): stores the Pareto front
`activeSet S` ordered by `StartOrd α` in a `Cslib.DataStructure.AVLTree`. -/
@[ext]
structure IncActiveState (α : Type) [LinearOrder α] where
  /-- Balanced BST of active intervals ordered by `StartOrd α`. -/
  front : AVLTree (StartOrd α)

variable {α : Type} [LinearOrder α]

/-- Empty insert-only active-set state. -/
@[expose] def IncActiveState.empty : IncActiveState α := ⟨.nil⟩

/-- Representation invariant for `IncActiveState`. -/
@[expose] def IncActiveState.Rep (S : Finset (Interval α)) (st : IncActiveState α) : Prop :=
  st.front.Valid ∧ st.front.elements = (activeSet S).image StartOrd.mk

theorem IncActiveState.rep_empty : IncActiveState.Rep (∅ : Finset (Interval α)) .empty := by
  refine ⟨⟨trivial, trivial, trivial⟩, ?_⟩
  simp [IncActiveState.empty, AVLTree.elements, SearchTree.elements, activeSet_empty]

/-- Pop all intervals in `front` strictly preceding `⟨I⟩` whose finish time is `≥ I.finish`
(i.e., dominated by `I`), returning `(front', poppedList, visits)`. -/
@[expose] def popDominatedPredWithCost (I : Interval α) :
    ℕ → AVLTree (StartOrd α) → (AVLTree (StartOrd α) × List (Interval α)) × ℕ
  | 0, front => ((front, []), 0)
  | fuel + 1, front =>
    let pr := avlPredWithCost ⟨I⟩ front
    match pr.1 with
    | none => ((front, []), pr.2)
    | some p =>
      if I.finish ≤ p.val.finish then
        let cErase := AVLTree.eraseVisits p front + 1
        let front1 := AVLTree.erase p front
        let rest := popDominatedPredWithCost I fuel front1
        ((rest.1.1, p.val :: rest.1.2), pr.2 + cErase + rest.2)
      else
        ((front, []), pr.2)

private theorem popDominatedPredWithCost_spec {S : Finset (Interval α)} (I : Interval α) :
    ∀ (fuel : ℕ) (front : AVLTree (StartOrd α)),
      front.Valid →
      (∀ x ∈ front.elements, x.val ∈ activeSet S) →
      (front.elements.filter (fun x => x < ⟨I⟩ ∧ I.finish ≤ x.val.finish)).card ≤ fuel →
      let res := popDominatedPredWithCost I fuel front
      res.1.1.Valid ∧
      res.1.1.elements =
        front.elements.filter (fun x => ¬ (x < ⟨I⟩ ∧ I.finish ≤ x.val.finish)) ∧
      res.1.2.Nodup ∧
      (∀ K, K ∈ res.1.2 ↔ ⟨K⟩ ∈ front.elements ∧ StartOrd.mk K < ⟨I⟩ ∧ I.finish ≤ K.finish) ∧
      res.2 ≤ (4 * Nat.log 2 (front.elements.card + 1) + 2) * (res.1.2.length + 1) := by
  intro fuel
  induction fuel with
  | zero =>
    intro front hv hsub hle
    have hemp : front.elements.filter (fun x => x < ⟨I⟩ ∧ I.finish ≤ x.val.finish) = ∅ :=
      Finset.card_eq_zero.mp (Nat.le_zero.mp hle)
    have hno : ∀ x ∈ front.elements, ¬ (x < ⟨I⟩ ∧ I.finish ≤ x.val.finish) := by
      intro x hx hcond
      exact Finset.notMem_empty x (hemp ▸ Finset.mem_filter.mpr ⟨hx, hcond⟩)
    dsimp only [popDominatedPredWithCost]
    refine ⟨hv, ?_, List.nodup_nil, ?_, Nat.zero_le _⟩
    · ext x; simp only [Finset.mem_filter]
      exact ⟨fun hx => ⟨hx, hno x hx⟩, And.left⟩
    · intro K; simp only [List.mem_nil_iff, false_iff]
      rintro ⟨hKm, hlt, hfin⟩; exact hno ⟨K⟩ hKm ⟨hlt, hfin⟩
  | succ fuel ih =>
    intro front hv hsub hle
    obtain ⟨hnone, hsome, hpcost⟩ := avlPredWithCost_spec ⟨I⟩ hv
    have hh := avl_cachedHeight_le_two_mul_log hv
    dsimp only [popDominatedPredWithCost]
    cases hp : (avlPredWithCost ⟨I⟩ front).1 with
    | none =>
      have hno : ∀ x ∈ front.elements, ¬ (x < ⟨I⟩ ∧ I.finish ≤ x.val.finish) := by
        intro x hx ⟨hlt, _⟩
        exact not_lt_of_ge (hnone hp x hx) hlt
      refine ⟨hv, ?_, List.nodup_nil, ?_, ?_⟩
      · ext x; simp only [Finset.mem_filter]
        exact ⟨fun hx => ⟨hx, hno x hx⟩, And.left⟩
      · intro K; simp only [List.mem_nil_iff, false_iff]
        rintro ⟨hKm, hlt, hfin⟩; exact hno ⟨K⟩ hKm ⟨hlt, hfin⟩
      · simp only [List.length_nil]; omega
    | some p =>
      obtain ⟨hpm, hplt, hpmax⟩ := hsome p hp
      dsimp only
      by_cases hfin : I.finish ≤ p.val.finish
      · simp only [hfin, ↓reduceIte]
        have hv1 : (AVLTree.erase p front).Valid := AVLTree.valid_erase hv p
        have hel1 : (AVLTree.erase p front).elements = front.elements.erase p :=
          AVLTree.elements_erase hv.ordered p
        have hsub1 : ∀ x ∈ (AVLTree.erase p front).elements, x.val ∈ activeSet S := fun x hx =>
          hsub x (Finset.mem_of_mem_erase (hel1 ▸ hx))
        have hcard_lt : ((AVLTree.erase p front).elements.filter
            (fun x => x < ⟨I⟩ ∧ I.finish ≤ x.val.finish)).card ≤ fuel := by
          have hfilt : (AVLTree.erase p front).elements.filter
              (fun x => x < ⟨I⟩ ∧ I.finish ≤ x.val.finish) =
              (front.elements.filter (fun x => x < ⟨I⟩ ∧ I.finish ≤ x.val.finish)).erase p := by
            rw [hel1]; ext x; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
          rw [hfilt, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hpm, hplt, hfin⟩)]
          omega
        obtain ⟨hrv, hrel, hrnd, hrmem, hrcost⟩ := ih (AVLTree.erase p front) hv1 hsub1 hcard_lt
        have hecost : AVLTree.eraseVisits p front ≤ front.cachedHeight :=
          AVLTree.eraseVisits_le_cachedHeight hv.heightConsistent p
        have hcard1 : (AVLTree.erase p front).elements.card ≤ front.elements.card := by
          rw [hel1]; exact Finset.card_erase_le
        have hlog1 : Nat.log 2 ((AVLTree.erase p front).elements.card + 1) ≤
            Nat.log 2 (front.elements.card + 1) := Nat.log_mono_right (by omega)
        refine ⟨hrv, ?_, ?_, ?_, ?_⟩
        · rw [hrel, hel1]
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase]
          constructor
          · rintro ⟨⟨_, hx⟩, hnot⟩; exact ⟨hx, hnot⟩
          · rintro ⟨hx, hnot⟩
            exact ⟨⟨fun hxp => hnot (hxp ▸ ⟨hplt, hfin⟩), hx⟩, hnot⟩
        · rw [List.nodup_cons]
          refine ⟨fun hp_in => ?_, hrnd⟩
          have := (hrmem p.val).mp hp_in
          rw [hel1] at this
          exact (Finset.mem_erase.mp this.1).1 rfl
        · intro K
          rw [List.mem_cons, hrmem K, hel1, Finset.mem_erase]
          constructor
          · rintro (rfl | ⟨⟨_, hKm⟩, hlt, hf⟩)
            · exact ⟨hpm, hplt, hfin⟩
            · exact ⟨hKm, hlt, hf⟩
          · rintro ⟨hKm, hlt, hf⟩
            by_cases hKp : K = p.val
            · exact Or.inl hKp
            · exact Or.inr ⟨⟨fun h => hKp (congrArg StartOrd.val h), hKm⟩, hlt, hf⟩
        · simp only [List.length_cons]
          have hmul : (4 * Nat.log 2 ((AVLTree.erase p front).elements.card + 1) + 2) *
              ((popDominatedPredWithCost I fuel (AVLTree.erase p front)).1.2.length + 1) ≤
              (4 * Nat.log 2 (front.elements.card + 1) + 2) *
              ((popDominatedPredWithCost I fuel (AVLTree.erase p front)).1.2.length + 1) :=
            Nat.mul_le_mul_right _ (by omega)
          nlinarith only [hpcost, hecost, hh, hrcost, hmul]
      · simp only [hfin, ↓reduceIte]
        have hno : ∀ x ∈ front.elements, ¬ (x < ⟨I⟩ ∧ I.finish ≤ x.val.finish) := by
          intro x hx ⟨hlt, hxf⟩
          have hxle : x ≤ p := hpmax x hx hlt
          have hxf_le : x.val.finish ≤ p.val.finish := by
            rcases eq_or_lt_of_le hxle with rfl | hxlt
            · exact le_rfl
            · have heq := activeSet_order_equiv (hsub x hx) (hsub p hpm)
              exact le_of_lt (heq.2.2.mp (heq.1.mpr (heq.2.1.mp hxlt)))
          exact hfin (le_trans hxf hxf_le)
        refine ⟨hv, ?_, List.nodup_nil, ?_, ?_⟩
        · ext x; simp only [Finset.mem_filter]
          exact ⟨fun hx => ⟨hx, hno x hx⟩, And.left⟩
        · intro K; simp only [List.mem_nil_iff, false_iff]
          rintro ⟨hKm, hlt, hf⟩; exact hno ⟨K⟩ hKm ⟨hlt, hf⟩
        · simp only [List.length_nil]; omega

/-- Insert `I` into an insert-only active-set structure `st`, returning
`((newState, deactivatedIntervals), visits)`. -/
@[expose] def IncActiveState.insertWithCost (st : IncActiveState α) (I : Interval α) :
    (IncActiveState α × List (Interval α)) × ℕ :=
  let hc := AVLTree.contains ⟨I⟩ st.front
  let cCont := AVLTree.searchVisits ⟨I⟩ st.front + 1
  if hc then
    ((st, []), cCont)
  else
    let pr := avlPredWithCost ⟨I⟩ st.front
    let su := avlSuccWithCost ⟨I⟩ st.front
    let domByPred : Bool := match pr.1 with
      | none => false
      | some p => decide (p.val.start = I.start)
    let domBySucc : Bool := match su.1 with
      | none => false
      | some s => decide (s.val.finish ≤ I.finish)
    if domByPred || domBySucc then
      ((st, []), cCont + pr.2 + su.2)
    else
      -- Erase `s` if `s.start = I.start` (at most one such element since `front` is active).
      let (f1, deact1, c1) := match su.1 with
        | some s =>
          if s.val.start = I.start then
            (AVLTree.erase s st.front, [s.val], AVLTree.eraseVisits s st.front + 1)
          else (st.front, [], 0)
        | none => (st.front, [], 0)
      let popRes := popDominatedPredWithCost I f1.elements.card f1
      let cIns := AVLTree.searchVisits ⟨I⟩ popRes.1.1 + 1
      let fFinal := AVLTree.insert ⟨I⟩ popRes.1.1
      ((⟨fFinal⟩, deact1 ++ popRes.1.2), cCont + pr.2 + su.2 + c1 + popRes.2 + cIns)

/-- Full specification of `IncActiveState.insertWithCost`: maintains `activeSet (insert I S)`
exactly and uses `O((log₂(|S| + 2) + 1) * (deactivated.length + 1))` visits. -/
theorem IncActiveState.insertWithCost_spec {S : Finset (Interval α)} {st : IncActiveState α}
    (hr : st.Rep S) (I : Interval α) :
    let res := st.insertWithCost I
    res.1.1.Rep (insert I S) ∧
    res.1.2.Nodup ∧
    (∀ K, K ∈ res.1.2 ↔ K ∈ activeSet S ∧ K ∉ activeSet (insert I S)) ∧
    res.2 ≤ (12 * Nat.log 2 (S.card + 2) + 12) * (res.1.2.length + 1) := by
  obtain ⟨hv, hel⟩ := hr
  have hh := avl_cachedHeight_le_two_mul_log hv
  have hcard_le : st.front.elements.card ≤ S.card := by
    rw [hel, Finset.card_image_of_injective _ (fun a b h => by cases h; rfl)]
    exact Finset.card_le_card (activeSet_subset S)
  have hlog : Nat.log 2 (st.front.elements.card + 1) ≤ Nat.log 2 (S.card + 2) :=
    Nat.log_mono_right (by omega)
  have hsub : ∀ x ∈ st.front.elements, x.val ∈ activeSet S := by
    intro x hx
    rw [hel, Finset.mem_image] at hx
    obtain ⟨J, hJ, hJx⟩ := hx
    exact hJx ▸ hJ
  have hcont_iff : AVLTree.contains ⟨I⟩ st.front = true ↔ I ∈ activeSet S := by
    rw [AVLTree.contains_eq_true hv.ordered, hel, Finset.mem_image]
    exact ⟨fun ⟨J, hJ, hJI⟩ => (StartOrd.mk.inj hJI) ▸ hJ, fun h => ⟨I, h, rfl⟩⟩
  have hcCont : AVLTree.searchVisits ⟨I⟩ st.front ≤ st.front.cachedHeight :=
    AVLTree.searchVisits_le_cachedHeight hv.heightConsistent ⟨I⟩
  dsimp only
  unfold IncActiveState.insertWithCost
  dsimp only
  by_cases hIactS : AVLTree.contains ⟨I⟩ st.front = true
  · simp only [hIactS, ↓reduceIte]
    have hIS : I ∈ S := activeSet_subset S (hcont_iff.mp hIactS)
    rw [Finset.insert_eq_of_mem hIS]
    refine ⟨⟨hv, hel⟩, List.nodup_nil, by simp, ?_⟩
    simp only [List.length_nil]; omega
  · have hIactS_f : AVLTree.contains ⟨I⟩ st.front = false := Bool.eq_false_iff.mpr hIactS
    simp only [hIactS_f, Bool.false_eq_true, ↓reduceIte]
    have hInotA : I ∉ activeSet S := fun h => hIactS (hcont_iff.mpr h)
    obtain ⟨hp_none, hp_some, hp_cost⟩ := avlPredWithCost_spec ⟨I⟩ hv
    obtain ⟨hs_none, hs_some, hs_cost⟩ := avlSuccWithCost_spec ⟨I⟩ hv
    -- Characterize whether `I` is dominated by some `J ∈ activeSet S` (`J ≠ I`)
    have hdom_iff : (¬ IsActive (insert I S) I) ↔
        ((match (avlPredWithCost ⟨I⟩ st.front).1 with
          | none => false
          | some p => decide (p.val.start = I.start)) ||
         (match (avlSuccWithCost ⟨I⟩ st.front).1 with
          | none => false
          | some s => decide (s.val.finish ≤ I.finish))) = true := by
      rw [isActive_insert_self_iff]
      push Not
      simp only [Bool.or_eq_true]
      constructor
      · rintro ⟨J, hJa, hne, hst, hfin⟩
        have hJm : StartOrd.mk J ∈ st.front.elements :=
          hel ▸ Finset.mem_image.mpr ⟨J, hJa, rfl⟩
        rcases eq_or_lt_of_le hst with heq_st | hlt_st
        · have hJf_lt : J.finish < I.finish :=
            lt_of_le_of_ne hfin (fun hf => hne (Interval.ext heq_st.symm hf))
          have hJlt : StartOrd.mk J < ⟨I⟩ := Or.inr ⟨heq_st.symm, hJf_lt⟩
          cases hp : (avlPredWithCost ⟨I⟩ st.front).1 with
          | none => exact absurd hJlt (not_lt_of_ge (hp_none hp ⟨J⟩ hJm))
          | some p =>
            obtain ⟨hpm, hplt, hpmax⟩ := hp_some p hp
            have hJp : StartOrd.mk J ≤ p := hpmax ⟨J⟩ hJm hJlt
            have hp_st_ge : I.start ≤ p.val.start := by
              rw [heq_st]; exact startOrd_start_le_of_le hJp
            have hp_st_le : p.val.start ≤ I.start := startOrd_start_le_of_le (le_of_lt hplt)
            left; simp [le_antisymm hp_st_le hp_st_ge]
        · have hIltJ : StartOrd.mk I < ⟨J⟩ := Or.inl hlt_st
          cases hs : (avlSuccWithCost ⟨I⟩ st.front).1 with
          | none => exact absurd hIltJ (not_lt_of_ge (hs_none hs ⟨J⟩ hJm))
          | some s =>
            obtain ⟨hsm, hslt, hsmin⟩ := hs_some s hs
            have hsJ : s ≤ ⟨J⟩ := hsmin ⟨J⟩ hJm hIltJ
            have hs_fin : s.val.finish ≤ J.finish := by
              rcases eq_or_lt_of_le hsJ with rfl | hlt
              · exact le_rfl
              · have heq := activeSet_order_equiv (hsub s hsm) hJa
                exact le_of_lt (heq.2.2.mp (heq.1.mpr (heq.2.1.mp hlt)))
            right; simp [le_trans hs_fin hfin]
      · rintro (hp_b | hs_b)
        · cases hp : (avlPredWithCost ⟨I⟩ st.front).1 with
          | none => simp [hp] at hp_b
          | some p =>
            simp only [hp, decide_eq_true_eq] at hp_b
            obtain ⟨hpm, hplt, _⟩ := hp_some p hp
            have hp_fin : p.val.finish < I.finish := by
              rcases hplt with hlt | ⟨_, hf⟩
              · exact absurd hp_b (ne_of_lt hlt)
              · exact hf
            exact ⟨p.val, hsub p hpm, fun heq => lt_irrefl _ (heq ▸ hp_fin),
              le_of_eq hp_b.symm, le_of_lt hp_fin⟩
        · cases hs : (avlSuccWithCost ⟨I⟩ st.front).1 with
          | none => simp [hs] at hs_b
          | some s =>
            simp only [hs, decide_eq_true_eq] at hs_b
            obtain ⟨hsm, hslt, _⟩ := hs_some s hs
            exact ⟨s.val, hsub s hsm, fun heq => lt_irrefl _ (heq ▸ hslt),
              startOrd_start_le_of_le (le_of_lt hslt), hs_b⟩
    by_cases hdom : ((match (avlPredWithCost ⟨I⟩ st.front).1 with
          | none => false
          | some p => decide (p.val.start = I.start)) ||
         (match (avlSuccWithCost ⟨I⟩ st.front).1 with
          | none => false
          | some s => decide (s.val.finish ≤ I.finish))) = true
    · simp only [hdom, ↓reduceIte]
      have hnotA : ¬ IsActive (insert I S) I := hdom_iff.mpr hdom
      refine ⟨⟨hv, ?_⟩, List.nodup_nil, ?_, ?_⟩
      · rw [activeSet_insert_of_not_active hnotA]; exact hel
      · rw [activeSet_insert_of_not_active hnotA]; simp
      · simp only [List.length_nil]; omega
    · have hdom_f : ((match (avlPredWithCost ⟨I⟩ st.front).1 with
          | none => false
          | some p => decide (p.val.start = I.start)) ||
         (match (avlSuccWithCost ⟨I⟩ st.front).1 with
          | none => false
          | some s => decide (s.val.finish ≤ I.finish))) = false :=
        Bool.eq_false_iff.mpr hdom
      simp only [hdom_f, Bool.false_eq_true, ↓reduceIte]
      have hIact : IsActive (insert I S) I := by
        by_contra hnot; exact hdom (hdom_iff.mp hnot)
      have hact_eq := activeSet_insert_of_active hIact
      -- Analyze optional erasure of `s` with `s.start = I.start`
      let sRes : (AVLTree (StartOrd α) × List (Interval α) × ℕ) :=
        match (avlSuccWithCost ⟨I⟩ st.front).1 with
        | some s =>
          if s.val.start = I.start then
            (AVLTree.erase s st.front, [s.val], AVLTree.eraseVisits s st.front + 1)
          else (st.front, [], 0)
        | none => (st.front, [], 0)
      have hsRes_spec :
          sRes.1.Valid ∧
          sRes.1.elements =
            st.front.elements.filter (fun x => ¬ (⟨I⟩ < x ∧ x.val.start = I.start)) ∧
          sRes.2.1.Nodup ∧
          (∀ K, K ∈ sRes.2.1 ↔
            ⟨K⟩ ∈ st.front.elements ∧ ⟨I⟩ < StartOrd.mk K ∧ K.start = I.start) ∧
          sRes.2.2 ≤ (2 * Nat.log 2 (S.card + 2) + 1) * sRes.2.1.length := by
        dsimp only [sRes]
        cases hs : (avlSuccWithCost ⟨I⟩ st.front).1 with
        | none =>
          refine ⟨hv, ?_, List.nodup_nil, ?_, Nat.zero_le _⟩
          · ext x; simp only [Finset.mem_filter]
            exact ⟨fun hx => ⟨hx, fun h => not_lt_of_ge (hs_none hs x hx) h.1⟩, And.left⟩
          · intro K; simp only [List.mem_nil_iff, false_iff]
            rintro ⟨hKm, hlt, _⟩; exact not_lt_of_ge (hs_none hs ⟨K⟩ hKm) hlt
        | some s =>
          obtain ⟨hsm, hslt, hsmin⟩ := hs_some s hs
          by_cases hst : s.val.start = I.start
          · simp only [hst, ↓reduceIte]
            have hve := AVLTree.valid_erase hv s
            have hele := AVLTree.elements_erase hv.ordered s
            have hec := AVLTree.eraseVisits_le_cachedHeight hv.heightConsistent s
            refine ⟨hve, ?_, List.nodup_singleton s.val, ?_,
              by simp only [List.length_singleton]; omega⟩
            · rw [hele]; ext x; simp only [Finset.mem_erase, Finset.mem_filter]
              constructor
              · rintro ⟨hne, hx⟩
                refine ⟨hx, fun ⟨_, hxst⟩ => hne ?_⟩
                exact StartOrd.ext
                  (activeSet_start_inj (hsub x hx) (hsub s hsm) (hxst.trans hst.symm))
              · rintro ⟨hx, hnot⟩
                exact ⟨fun hxs => hnot ⟨hxs ▸ hslt, hxs ▸ hst⟩, hx⟩
            · intro K; simp only [List.mem_singleton]
              constructor
              · rintro rfl; exact ⟨hsm, hslt, hst⟩
              · rintro ⟨hKm, _, hKst⟩
                exact activeSet_start_inj (hsub ⟨K⟩ hKm) (hsub s hsm) (hKst.trans hst.symm)
          · simp only [hst, ↓reduceIte]
            have hno : ∀ x ∈ st.front.elements, ¬ (⟨I⟩ < x ∧ x.val.start = I.start) := by
              intro x hx ⟨hlt, hxst⟩
              have hsx : s ≤ x := hsmin x hx hlt
              have hle1 : I.start ≤ s.val.start := startOrd_start_le_of_le (le_of_lt hslt)
              have hle2 : s.val.start ≤ I.start := hxst ▸ startOrd_start_le_of_le hsx
              exact hst (le_antisymm hle2 hle1)
            refine ⟨hv, ?_, List.nodup_nil, ?_, Nat.zero_le _⟩
            · ext x; simp only [Finset.mem_filter]
              exact ⟨fun hx => ⟨hx, hno x hx⟩, And.left⟩
            · intro K; simp only [List.mem_nil_iff, false_iff]
              rintro ⟨hKm, hlt, hKst⟩; exact hno ⟨K⟩ hKm ⟨hlt, hKst⟩
      obtain ⟨hf1v, hf1el, hd1nd, hd1mem, hc1⟩ := hsRes_spec
      have hf1_sub : ∀ x ∈ sRes.1.elements, x.val ∈ activeSet S := fun x hx =>
        hsub x (Finset.mem_filter.mp (hf1el ▸ hx)).1
      have hf1_card : sRes.1.elements.card ≤ st.front.elements.card := by
        rw [hf1el]; exact Finset.card_filter_le _ _
      have hlog1 : Nat.log 2 (sRes.1.elements.card + 1) ≤ Nat.log 2 (S.card + 2) :=
        Nat.log_mono_right (by omega)
      obtain ⟨hpv, hpel, hpnd, hpmem, hpc⟩ :=
        popDominatedPredWithCost_spec I sRes.1.elements.card sRes.1 hf1v hf1_sub
          (Finset.card_filter_le _ _)
      have hfin_v :
          (AVLTree.insert ⟨I⟩
            (popDominatedPredWithCost I sRes.1.elements.card sRes.1).1.1).Valid :=
        AVLTree.valid_insert hpv ⟨I⟩
      have hpop_card : (popDominatedPredWithCost I sRes.1.elements.card sRes.1).1.1.elements.card ≤
          S.card := by
        rw [hpel]; exact (Finset.card_filter_le _ _).trans (hf1_card.trans hcard_le)
      have hcIns : AVLTree.searchVisits ⟨I⟩
          (popDominatedPredWithCost I sRes.1.elements.card sRes.1).1.1 ≤
          2 * Nat.log 2 (S.card + 2) := by
        have h1 := AVLTree.searchVisits_le_cachedHeight hpv.heightConsistent ⟨I⟩
        have h2 := avl_cachedHeight_le_two_mul_log hpv
        have h3 : Nat.log 2
            ((popDominatedPredWithCost I sRes.1.elements.card sRes.1).1.1.elements.card + 1) ≤
            Nat.log 2 (S.card + 2) := Nat.log_mono_right (by omega)
        omega
      -- Show `ContainedIn I K` for `K ∈ activeSet S` iff either `⟨I⟩ < ⟨K⟩ ∧ K.start = I.start`
      -- or `⟨K⟩ < ⟨I⟩ ∧ I.finish ≤ K.finish` (wait: `K.start ≤ I.start ∧ I.finish ≤ K.finish`!).
      have hdom_by_I : ∀ K ∈ activeSet S,
          ContainedIn I K ↔
            (⟨I⟩ < StartOrd.mk K ∧ K.start = I.start) ∨
            (StartOrd.mk K < ⟨I⟩ ∧ I.finish ≤ K.finish) := by
        intro K hKa
        have hne : K ≠ I := fun heq => hInotA (heq ▸ hKa)
        constructor
        · rintro ⟨hst, hfin⟩
          rcases eq_or_lt_of_le hst with heq | hlt
          · have hf : I.finish < K.finish :=
              lt_of_le_of_ne hfin (fun h => hne (Interval.ext heq h.symm))
            exact Or.inl ⟨Or.inr ⟨heq.symm, hf⟩, heq⟩
          · exact Or.inr ⟨Or.inl hlt, hfin⟩
        · rintro (⟨hlt, hst⟩ | ⟨hlt, hfin⟩)
          · rcases hlt with h | ⟨_, hf⟩
            · exact absurd hst (ne_of_gt h)
            · exact ⟨le_of_eq hst, le_of_lt hf⟩
          · exact ⟨startOrd_start_le_of_le (le_of_lt hlt), hfin⟩
      have hmem_comb : ∀ K, K ∈ sRes.2.1 ++
          (popDominatedPredWithCost I sRes.1.elements.card sRes.1).1.2 ↔
          K ∈ activeSet S ∧ K ∉ activeSet (insert I S) := by
        intro K
        rw [List.mem_append, hd1mem, hpmem, hf1el, Finset.mem_filter, hact_eq]
        simp only [Finset.mem_insert, Finset.mem_filter, not_or, not_and, Classical.not_not]
        constructor
        · rintro (⟨hKm, hlt, hst⟩ | ⟨⟨hKm, _⟩, hlt, hfin⟩)
          · have hKa := hsub ⟨K⟩ hKm
            have hne : K ≠ I := fun heq => hInotA (heq ▸ hKa)
            exact ⟨hKa, hne, fun _ => (hdom_by_I K hKa).mpr (Or.inl ⟨hlt, hst⟩)⟩
          · have hKa := hsub ⟨K⟩ hKm
            have hne : K ≠ I := fun heq => hInotA (heq ▸ hKa)
            exact ⟨hKa, hne, fun _ => (hdom_by_I K hKa).mpr (Or.inr ⟨hlt, hfin⟩)⟩
        · rintro ⟨hKa, _, hcont⟩
          have hKm : StartOrd.mk K ∈ st.front.elements :=
            hel ▸ Finset.mem_image.mpr ⟨K, hKa, rfl⟩
          rcases (hdom_by_I K hKa).mp (hcont hKa) with ⟨hlt, hst⟩ | ⟨hlt, hfin⟩
          · exact Or.inl ⟨hKm, hlt, hst⟩
          · refine Or.inr ⟨⟨hKm, fun hlt' _ => lt_asymm hlt hlt'⟩, hlt, hfin⟩
      refine ⟨⟨hfin_v, ?_⟩, ?_, hmem_comb, ?_⟩
      · rw [AVLTree.elements_insert, hpel, hf1el, hact_eq, Finset.image_insert]
        ext x
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_image, hel]
        constructor
        · rintro (rfl | ⟨⟨⟨K, hKa, rfl⟩, hnot1⟩, hnot2⟩)
          · exact Or.inl rfl
          · right
            refine ⟨K, ⟨hKa, fun hc => ?_⟩, rfl⟩
            rcases (hdom_by_I K hKa).mp hc with h1 | h2
            · exact hnot1 h1
            · exact hnot2 h2
        · rintro (rfl | ⟨K, ⟨hKa, hnotc⟩, rfl⟩)
          · exact Or.inl rfl
          · right
            refine ⟨⟨⟨K, hKa, rfl⟩, fun h1 => hnotc ((hdom_by_I K hKa).mpr (Or.inl h1))⟩,
              fun h2 => hnotc ((hdom_by_I K hKa).mpr (Or.inr h2))⟩
      · rw [List.nodup_append]
        refine ⟨hd1nd, hpnd, fun K hK1 K2 hK2 heq => ?_⟩
        subst heq
        have h1 := (hd1mem K).mp hK1
        have h2 := (hpmem K).mp hK2
        exact lt_asymm h1.2.1 h2.2.1
      · change (AVLTree.searchVisits ⟨I⟩ st.front + 1) + (avlPredWithCost ⟨I⟩ st.front).2 +
          (avlSuccWithCost ⟨I⟩ st.front).2 + sRes.2.2 +
          (popDominatedPredWithCost I sRes.1.elements.card sRes.1).2 +
          (AVLTree.searchVisits ⟨I⟩
            (popDominatedPredWithCost I sRes.1.elements.card sRes.1).1.1 + 1) ≤
          (12 * Nat.log 2 (S.card + 2) + 12) *
            ((sRes.2.1 ++ (popDominatedPredWithCost I sRes.1.elements.card sRes.1).1.2).length + 1)
        rw [List.length_append]
        have hmul_pop : (4 * Nat.log 2 (sRes.1.elements.card + 1) + 2) *
            ((popDominatedPredWithCost I sRes.1.elements.card sRes.1).1.2.length + 1) ≤
            (4 * Nat.log 2 (S.card + 2) + 2) *
            ((popDominatedPredWithCost I sRes.1.elements.card sRes.1).1.2.length + 1) :=
          Nat.mul_le_mul_right _ (by omega)
        have h1 := Nat.mul_le_mul_right sRes.2.1.length
          (show 2 * Nat.log 2 (S.card + 2) + 1 ≤ 12 * Nat.log 2 (S.card + 2) + 12 by omega)
        nlinarith only [hcCont, hp_cost, hs_cost, hh, hlog, hc1, hpc, hmul_pop, hcIns, h1]

/-- Amortized `O(log n)` insert-only potential bound for `IncActiveState`. -/
theorem IncActiveState.insertWithCost_amortized {S : Finset (Interval α)} {st : IncActiveState α}
    (hr : st.Rep S) (I : Interval α) {maxN : ℕ} (hmax : S.card ≤ maxN) :
    let res := st.insertWithCost I
    let pot := fun (T : Finset (Interval α)) =>
      (12 * Nat.log 2 (maxN + 2) + 12) * (activeSet T).card
    res.2 + pot (insert I S) ≤ 2 * (12 * Nat.log 2 (maxN + 2) + 12) + pot S := by
  obtain ⟨_, hnd, hmem, hcost⟩ := st.insertWithCost_spec hr I
  have hlog : Nat.log 2 (S.card + 2) ≤ Nat.log 2 (maxN + 2) := Nat.log_mono_right (by omega)
  have hcard_rel : (activeSet (insert I S)).card +
      (st.insertWithCost I).1.2.length ≤ (activeSet S).card + 1 := by
    have hdisj : Disjoint (activeSet (insert I S)) (st.insertWithCost I).1.2.toFinset := by
      rw [Finset.disjoint_left]
      intro K h1 h2
      exact ((hmem K).mp (List.mem_toFinset.mp h2)).2 h1
    have hsub : activeSet (insert I S) ∪ (st.insertWithCost I).1.2.toFinset ⊆
        insert I (activeSet S) := by
      intro K hK
      rw [Finset.mem_union] at hK
      rcases hK with h1 | h2
      · by_cases hKI : K = I
        · exact Finset.mem_insert.mpr (Or.inl hKI)
        · apply Finset.mem_insert_of_mem
          have hKa := mem_activeSet_iff.mp h1
          rw [mem_activeSet_iff]
          exact ⟨(Finset.mem_insert.mp hKa.1).resolve_left hKI,
            fun L hLS hLK => hKa.2 L (Finset.mem_insert_of_mem hLS) hLK⟩
      · exact Finset.mem_insert_of_mem ((hmem K).mp (List.mem_toFinset.mp h2)).1
    have hu := Finset.card_union_of_disjoint hdisj
    have hle := Finset.card_le_card hsub
    have hndc := List.toFinset_card_of_nodup hnd
    have hins := Finset.card_insert_le I (activeSet S)
    omega
  set C := 12 * Nat.log 2 (maxN + 2) + 12
  have hcost' : (st.insertWithCost I).2 ≤ C * ((st.insertWithCost I).1.2.length + 1) :=
    hcost.trans (Nat.mul_le_mul_right _ (by omega))
  dsimp only
  nlinarith only [hcost', hcard_rel]

end IncActive

end Papers.arxiv_2203_14310
