module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ruisong Zhou, Haijun Zou, Li Zhou, Chumin Sun, and Zaiwen Wen, "A Learning Method with
Gap-Aware Generation for Heterogeneous DAG Scheduling", arXiv:2603.23249 (v2),
https://arxiv.org/abs/2603.23249v2. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2603_23249.ActionSpace
public import Mathlib.Data.Fintype.Pi

/-!
# Schedule Orders and Canonical Action-Sequence Quotient

Formalization of schedule orders $\mathcal{B}(V, C)$ and the canonical bijection between
cross-pool commutation equivalence classes of valid action sequences
$\Omega_{\mathrm{action}}/\!\sim$ and valid schedule orders from Ruisong Zhou, Haijun Zou,
Li Zhou, Chumin Sun, and Zaiwen Wen,
*A Learning Method with Gap-Aware Generation for Heterogeneous DAG Scheduling*,
`arXiv:2603.23249v2` (`https://arxiv.org/abs/2603.23249v2`):

- **Schedule orders**: `ScheduleOrder`, `poolCount`, `IsScheduleOrder`,
  `IsScheduleOrder.compatible`, `IsScheduleOrder.image_rank_eq`, `IsScheduleOrder.one_le_rank`,
  `IsScheduleOrder.rank_pos`, `IsScheduleOrder.rank_le_poolCount`,
  `IsScheduleOrder.eq_of_pool_eq_of_rank_eq`, `IsScheduleOrder.exists_task_of_rank`,
  `finite_subtype_isScheduleOrder`.
- **Action-sequence / schedule-order bijection (Proposition 1)**: `actionSeqToOrder`,
  `actionSeqToOrder_pool_eq_iff`, `isScheduleOrder_actionSeqToOrder`, `actionSeqToOrder_congr`,
  `orderToActionSeq`, `isActionSeq_orderToActionSeq`, `orderToActionSeq_actionSeqToOrder`,
  `actionSeqToOrder_orderToActionSeq`, `actionSeqQuotientEquivScheduleOrder`.

## Main declarations

- `Papers.arxiv_2603_23249.ScheduleOrder`, `Papers.arxiv_2603_23249.poolCount`,
  `Papers.arxiv_2603_23249.IsScheduleOrder`
- `Papers.arxiv_2603_23249.actionSeqToOrder`, `Papers.arxiv_2603_23249.orderToActionSeq`,
  `Papers.arxiv_2603_23249.actionSeqQuotientEquivScheduleOrder`

## Source correspondence

- `DAG_scheduling-arxiv.tex`:
  - Section 3.1 (lines 231–275) & Proposition 1 (`\label{prop:canical-representation-action-seq}`,
    parts (a)–(c)): `ScheduleOrder`, `poolCount`, `IsScheduleOrder`, `actionSeqToOrder`,
    `orderToActionSeq`, `actionSeqQuotientEquivScheduleOrder`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2603_23249

open Finset Function Relation

section ScheduleOrders

variable {V C : Type*} {r : ℕ}

/-- A schedule order `w` specifying for each task `v` an assigned pool `pool v` and a 1-indexed
within-pool execution rank `rank v`. -/
@[ext] structure ScheduleOrder (V C : Type*) where
  /-- Assigned resource pool of each task. -/
  pool : V → C
  /-- 1-indexed execution rank of each task within its assigned pool. -/
  rank : V → ℕ

/-- Number of tasks assigned to pool `c` by schedule order `w`. -/
@[expose] def poolCount [Fintype V] [DecidableEq C] (w : ScheduleOrder V C) (c : C) : ℕ :=
  (Finset.univ.filter fun v ↦ w.pool v = c).card

lemma poolCount_def [Fintype V] [DecidableEq C] (w : ScheduleOrder V C) (c : C) :
    poolCount w c = (Finset.univ.filter fun v ↦ w.pool v = c).card := rfl

/-- Validity predicate for a schedule order `w` on instance `P`: every task's assigned pool is
action-compatible with `P`, and task ranks on each pool `c` form `{1, ..., poolCount w c}`. -/
@[expose] def IsScheduleOrder [Fintype V] [DecidableEq C] (P : Problem V C r)
    (w : ScheduleOrder V C) : Prop :=
  (∀ v : V, IsActionCompatible P (v, w.pool v)) ∧
    (∀ c : C, Finset.image w.rank (Finset.univ.filter fun v ↦ w.pool v = c) =
      Finset.Icc 1 (poolCount w c))

lemma isScheduleOrder_def [Fintype V] [DecidableEq C] (P : Problem V C r) (w : ScheduleOrder V C) :
    IsScheduleOrder P w = ((∀ v : V, IsActionCompatible P (v, w.pool v)) ∧
      (∀ c : C, Finset.image w.rank (Finset.univ.filter fun v ↦ w.pool v = c) =
        Finset.Icc 1 (poolCount w c))) := rfl

@[simp, grind =] theorem isScheduleOrder_iff [Fintype V] [DecidableEq C]
    {P : Problem V C r} {w : ScheduleOrder V C} :
    IsScheduleOrder P w ↔ (∀ v : V, IsActionCompatible P (v, w.pool v)) ∧
      (∀ c : C, Finset.image w.rank (Finset.univ.filter fun v ↦ w.pool v = c) =
        Finset.Icc 1 (poolCount w c)) := .rfl

/-- Every task's assigned pool in a valid schedule order is action-compatible with `P`. -/
theorem IsScheduleOrder.compatible [Fintype V] [DecidableEq C] {P : Problem V C r}
    {w : ScheduleOrder V C} (hw : IsScheduleOrder P w) (v : V) :
    IsActionCompatible P (v, w.pool v) := hw.1 v

/-- In a valid schedule order, the ranks of tasks assigned to pool `c` equal
`Finset.Icc 1 (poolCount w c)`. -/
theorem IsScheduleOrder.image_rank_eq [Fintype V] [DecidableEq C] {P : Problem V C r}
    {w : ScheduleOrder V C} (hw : IsScheduleOrder P w) (c : C) :
    Finset.image w.rank (Finset.univ.filter fun v ↦ w.pool v = c) =
      Finset.Icc 1 (poolCount w c) := hw.2 c

private lemma IsScheduleOrder.rank_mem_Icc [Fintype V] [DecidableEq C] {P : Problem V C r}
    {w : ScheduleOrder V C} (hw : IsScheduleOrder P w) (v : V) :
    w.rank v ∈ Finset.Icc 1 (poolCount w (w.pool v)) := by
  rw [← hw.2 (w.pool v)]; exact Finset.mem_image_of_mem w.rank (by simp)

/-- Every task in a valid schedule order has rank at least `1`. -/
theorem IsScheduleOrder.one_le_rank [Fintype V] [DecidableEq C] {P : Problem V C r}
    {w : ScheduleOrder V C} (hw : IsScheduleOrder P w) (v : V) : 1 ≤ w.rank v :=
  (Finset.mem_Icc.mp (hw.rank_mem_Icc v)).1

/-- Every task in a valid schedule order has strictly positive rank. -/
theorem IsScheduleOrder.rank_pos [Fintype V] [DecidableEq C] {P : Problem V C r}
    {w : ScheduleOrder V C} (hw : IsScheduleOrder P w) (v : V) : 0 < w.rank v :=
  Nat.succ_le_iff.mp (hw.one_le_rank v)

/-- Every task in a valid schedule order has rank at most the number of tasks on its pool. -/
theorem IsScheduleOrder.rank_le_poolCount [Fintype V] [DecidableEq C] {P : Problem V C r}
    {w : ScheduleOrder V C} (hw : IsScheduleOrder P w) (v : V) :
    w.rank v ≤ poolCount w (w.pool v) := (Finset.mem_Icc.mp (hw.rank_mem_Icc v)).2

/-- Distinct tasks assigned to the same pool in a valid schedule order have distinct ranks. -/
theorem IsScheduleOrder.rank_injOn_pool [Fintype V] [DecidableEq C] {P : Problem V C r}
    {w : ScheduleOrder V C} (hw : IsScheduleOrder P w) (c : C) :
    Set.InjOn w.rank {v : V | w.pool v = c} := by
  have hcard :
      (Finset.image w.rank (Finset.univ.filter fun v ↦ w.pool v = c)).card =
        (Finset.univ.filter fun v ↦ w.pool v = c).card := by
    rw [hw.2 c, Nat.card_Icc, poolCount_def]; omega
  simpa only [Finset.coe_filter, Finset.mem_univ, true_and] using Finset.card_image_iff.mp hcard

/-- Two tasks on the same pool with equal ranks in a valid schedule order are identical. -/
theorem IsScheduleOrder.eq_of_pool_eq_of_rank_eq [Fintype V] [DecidableEq C] {P : Problem V C r}
    {w : ScheduleOrder V C} (hw : IsScheduleOrder P w) {u v : V}
    (hp : w.pool u = w.pool v) (hr : w.rank u = w.rank v) : u = v :=
  hw.rank_injOn_pool (w.pool v) hp rfl hr

/-- For any pool `c` and any `1 ≤ k ≤ poolCount w c` in a valid schedule order `w`, there exists
a unique task assigned to pool `c` with rank `k`. -/
theorem IsScheduleOrder.exists_task_of_rank [Fintype V] [DecidableEq C] {P : Problem V C r}
    {w : ScheduleOrder V C} (hw : IsScheduleOrder P w) {c : C} {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ poolCount w c) : ∃! v : V, w.pool v = c ∧ w.rank v = k := by
  have hmem : k ∈ Finset.image w.rank (Finset.univ.filter fun v ↦ w.pool v = c) := by
    rw [hw.2 c]; exact Finset.mem_Icc.mpr ⟨hk1, hk2⟩
  obtain ⟨v, hv, hrv⟩ := Finset.mem_image.mp hmem
  have hpv : w.pool v = c := (Finset.mem_filter.mp hv).2
  exact ⟨v, ⟨hpv, hrv⟩, fun u ⟨hpu, hru⟩ ↦
    hw.eq_of_pool_eq_of_rank_eq (hpu.trans hpv.symm) (hru.trans hrv.symm)⟩

/-- On finite task and pool types, the subtype of valid schedule orders is finite. -/
theorem finite_subtype_isScheduleOrder [Fintype V] [DecidableEq C] [Finite C]
    (P : Problem V C r) : Finite {w : ScheduleOrder V C // IsScheduleOrder P w} := by
  let emb : {w : ScheduleOrder V C // IsScheduleOrder P w} →
      (V → C) × (V → Fin (Fintype.card V + 1)) :=
    fun w ↦ (w.1.pool, fun v ↦ ⟨w.1.rank v,
      Nat.lt_succ_of_le ((w.2.rank_le_poolCount v).trans (Finset.card_filter_le _ _))⟩)
  refine Finite.of_injective emb fun w₁ w₂ h ↦ Subtype.ext ?_
  ext v
  · exact congrFun (congrArg Prod.fst h) v
  · exact congrArg Fin.val (congrFun (congrArg Prod.snd h) v)

end ScheduleOrders

section ActionSeqAndOrder

variable {V C : Type*} {r : ℕ}

/-- Convert a valid action sequence `ω` into a `ScheduleOrder` by reading off each task's
assigned pool and its 1-indexed position within that pool's subsequence. -/
def actionSeqToOrder [Fintype V] [DecidableEq V] [DecidableEq C] {P : Problem V C r}
    (ω : List (V × C)) (hω : IsActionSeq P ω) : ScheduleOrder V C where
  pool v :=
    match h : ω.find? (fun a ↦ decide (a.1 = v)) with
    | some a => a.2
    | none =>
      False.elim (by
        obtain ⟨c, hc⟩ := hω.exists_mem_of_vertex v
        exact absurd (decide_eq_true rfl) (List.find?_eq_none.mp h (v, c) hc))
  rank v :=
    let c :=
      match h : ω.find? (fun a ↦ decide (a.1 = v)) with
      | some a => a.2
      | none =>
        False.elim (by
          obtain ⟨c, hc⟩ := hω.exists_mem_of_vertex v
          exact absurd (decide_eq_true rfl) (List.find?_eq_none.mp h (v, c) hc))
    ((ω.filter fun a ↦ decide (a.2 = c)).map Prod.fst).idxOf v + 1

private lemma actionSeqToOrder_pool_mem [Fintype V] [DecidableEq V] [DecidableEq C]
    {P : Problem V C r} {ω : List (V × C)} (hω : IsActionSeq P ω) (v : V) :
    (v, (actionSeqToOrder ω hω).pool v) ∈ ω := by
  dsimp only [actionSeqToOrder]
  split
  · rename_i a ha
    have hv := of_decide_eq_true (List.find?_some (p := fun a : V × C ↦ decide (a.1 = v)) ha)
    have hmem := List.mem_of_find?_eq_some ha
    rcases a with ⟨u, c⟩; dsimp at hv hmem ⊢; rwa [← hv]
  · rename_i h
    obtain ⟨c, hc⟩ := hω.exists_mem_of_vertex v
    exact absurd (decide_eq_true rfl) (List.find?_eq_none.mp h (v, c) hc)

/-- Characterization of the pool assignment produced by `actionSeqToOrder`. -/
theorem actionSeqToOrder_pool_eq_iff [Fintype V] [DecidableEq V] [DecidableEq C]
    {P : Problem V C r} {ω : List (V × C)} (hω : IsActionSeq P ω) (v : V) (c : C) :
    (actionSeqToOrder ω hω).pool v = c ↔ (v, c) ∈ ω :=
  ⟨fun h ↦ h ▸ actionSeqToOrder_pool_mem hω v,
    fun h ↦ hω.eq_of_mem_of_mem (actionSeqToOrder_pool_mem hω v) h⟩

private lemma actionSeqToOrder_rank_eq [Fintype V] [DecidableEq V] [DecidableEq C]
    {P : Problem V C r} {ω : List (V × C)} (hω : IsActionSeq P ω) (v : V) :
    (actionSeqToOrder ω hω).rank v =
      ((ω.filter fun a ↦ decide (a.2 = (actionSeqToOrder ω hω).pool v)).map Prod.fst).idxOf v + 1 :=
  rfl

private lemma nodup_filter_map_fst [Fintype V] [DecidableEq C] {P : Problem V C r}
    {ω : List (V × C)} (hω : IsActionSeq P ω) (c : C) :
    ((ω.filter fun a ↦ decide (a.2 = c)).map Prod.fst).Nodup :=
  (List.filter_sublist.map Prod.fst).nodup hω.nodup

private lemma mem_filter_map_fst_iff [Fintype V] [DecidableEq V] [DecidableEq C]
    {P : Problem V C r} {ω : List (V × C)} (hω : IsActionSeq P ω) (c : C) (v : V) :
    v ∈ (ω.filter fun a ↦ decide (a.2 = c)).map Prod.fst ↔ (actionSeqToOrder ω hω).pool v = c := by
  rw [actionSeqToOrder_pool_eq_iff]
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq, Prod.exists]
  exact ⟨fun ⟨_, _, ⟨hmem, rfl⟩, rfl⟩ ↦ hmem, fun h ↦ ⟨v, c, ⟨h, rfl⟩, rfl⟩⟩

private lemma length_filter_map_fst [Fintype V] [DecidableEq V] [DecidableEq C]
    {P : Problem V C r} {ω : List (V × C)} (hω : IsActionSeq P ω) (c : C) :
    ((ω.filter fun a ↦ decide (a.2 = c)).map Prod.fst).length =
      poolCount (actionSeqToOrder ω hω) c := by
  rw [← List.toFinset_card_of_nodup (nodup_filter_map_fst hω c), poolCount_def]
  congr 1; ext v; simp [mem_filter_map_fst_iff hω c v]

/-- The schedule order extracted from a valid action sequence satisfies `IsScheduleOrder P`. -/
theorem isScheduleOrder_actionSeqToOrder [Fintype V] [DecidableEq V] [DecidableEq C]
    {P : Problem V C r} {ω : List (V × C)} (hω : IsActionSeq P ω) :
    IsScheduleOrder P (actionSeqToOrder ω hω) := by
  refine ⟨fun v ↦ hω.compatible (actionSeqToOrder_pool_mem hω v), fun c ↦ ?_⟩
  ext k
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc]
  refine ⟨?_, ?_⟩
  · rintro ⟨v, hp, rfl⟩
    have hidx : ((ω.filter fun a ↦ decide (a.2 = c)).map Prod.fst).idxOf v <
        poolCount (actionSeqToOrder ω hω) c := by
      rw [← length_filter_map_fst hω c]
      exact List.idxOf_lt_length_iff.mpr ((mem_filter_map_fst_iff hω c v).mpr hp)
    rw [actionSeqToOrder_rank_eq, hp]; omega
  · rintro ⟨hk1, hk2⟩
    let L := (ω.filter fun a ↦ decide (a.2 = c)).map Prod.fst
    have hk_lt : k - 1 < L.length := by
      dsimp only [L]; rw [length_filter_map_fst hω c]; omega
    have hpv : (actionSeqToOrder ω hω).pool L[k - 1] = c :=
      (mem_filter_map_fst_iff hω c L[k - 1]).mp (List.getElem_mem hk_lt)
    refine ⟨L[k - 1], hpv, ?_⟩
    rw [actionSeqToOrder_rank_eq, hpv]
    change L.idxOf L[k - 1] + 1 = k
    rw [(nodup_filter_map_fst hω c).idxOf_getElem (k - 1) hk_lt]; omega

/-- `ActionSeqRel P`-equivalent action sequences induce the exact same `ScheduleOrder`. -/
theorem actionSeqToOrder_congr [Fintype V] [DecidableEq V] [DecidableEq C]
    {P : Problem V C r} {ω₁ ω₂ : List (V × C)} (hω₁ : IsActionSeq P ω₁)
    (hω₂ : IsActionSeq P ω₂) (hrel : ActionSeqRel P ω₁ ω₂) :
    actionSeqToOrder ω₁ hω₁ = actionSeqToOrder ω₂ hω₂ := by
  have hpool : ∀ v : V, (actionSeqToOrder ω₁ hω₁).pool v = (actionSeqToOrder ω₂ hω₂).pool v := by
    intro v
    rw [actionSeqToOrder_pool_eq_iff, hrel.mem_iff]
    exact actionSeqToOrder_pool_mem hω₂ v
  ext v
  · exact hpool v
  · rw [actionSeqToOrder_rank_eq, actionSeqToOrder_rank_eq, hpool v, hrel.filter_pool_eq]

private noncomputable def poolTask [Fintype V] [DecidableEq C] {P : Problem V C r}
    {w : ScheduleOrder V C} (hw : IsScheduleOrder P w) (c : C) (i : Fin (poolCount w c)) : V :=
  Classical.choose (hw.exists_task_of_rank (Nat.succ_pos i.1) i.2).exists

private lemma poolTask_pool [Fintype V] [DecidableEq C] {P : Problem V C r}
    {w : ScheduleOrder V C} (hw : IsScheduleOrder P w) (c : C) (i : Fin (poolCount w c)) :
    w.pool (poolTask hw c i) = c :=
  (Classical.choose_spec (hw.exists_task_of_rank (Nat.succ_pos i.1) i.2).exists).1

private lemma poolTask_rank [Fintype V] [DecidableEq C] {P : Problem V C r}
    {w : ScheduleOrder V C} (hw : IsScheduleOrder P w) (c : C) (i : Fin (poolCount w c)) :
    w.rank (poolTask hw c i) = i.1 + 1 :=
  (Classical.choose_spec (hw.exists_task_of_rank (Nat.succ_pos i.1) i.2).exists).2

private lemma poolTask_injective [Fintype V] [DecidableEq C] {P : Problem V C r}
    {w : ScheduleOrder V C} (hw : IsScheduleOrder P w) (c : C) :
    Function.Injective (poolTask hw c) := by
  intro i j hij
  have hr : w.rank (poolTask hw c i) = w.rank (poolTask hw c j) := congrArg w.rank hij
  rw [poolTask_rank, poolTask_rank] at hr; exact Fin.ext (by omega)

private lemma poolTask_eq_of_pool_eq [Fintype V] [DecidableEq C] {P : Problem V C r}
    {w : ScheduleOrder V C} (hw : IsScheduleOrder P w) {v : V} {c : C} (hpc : w.pool v = c) :
    poolTask hw c ⟨w.rank v - 1, by
      have := hw.one_le_rank v; have h2 := hw.rank_le_poolCount v; rw [hpc] at h2; omega⟩ =
      v := by
  have := hw.one_le_rank v; have h2 := hw.rank_le_poolCount v; rw [hpc] at h2
  let i : Fin (poolCount w c) := ⟨w.rank v - 1, by omega⟩
  apply hw.eq_of_pool_eq_of_rank_eq
  · exact (poolTask_pool hw c i).trans hpc.symm
  · rw [poolTask_rank hw c i]; dsimp [i]; omega

/-- Construct the canonical pool-sorted action sequence realizing a valid schedule order `w`. -/
noncomputable def orderToActionSeq [Fintype V] [Fintype C] [LinearOrder C] {P : Problem V C r}
    {w : ScheduleOrder V C} (hw : IsScheduleOrder P w) : List (V × C) :=
  ((Finset.univ : Finset C).sort (· ≤ ·)).flatMap fun c ↦
    (List.finRange (poolCount w c)).map fun i ↦
      (Classical.choose (hw.exists_task_of_rank (Nat.succ_pos i.1) i.2).exists, c)

private lemma orderToActionSeq_eq_flatMap [Fintype V] [Fintype C] [LinearOrder C]
    {P : Problem V C r} {w : ScheduleOrder V C} (hw : IsScheduleOrder P w) :
    orderToActionSeq hw =
      ((Finset.univ : Finset C).sort (· ≤ ·)).flatMap fun c ↦
        (List.finRange (poolCount w c)).map fun i ↦ (poolTask hw c i, c) := rfl

private lemma flatMap_ite_eq {α β : Type*} [DecidableEq α] (f : α → List β) (c : α) :
    ∀ {l : List α}, l.Nodup → c ∈ l → (l.flatMap fun x ↦ if x = c then f x else []) = f c
  | [], _, hc => by simp at hc
  | x :: xs, hnd, hc => by
    rw [List.nodup_cons] at hnd; rw [List.flatMap_cons]
    rcases List.mem_cons.mp hc with heq | hxs
    · rw [heq]
      have hnil : (xs.flatMap fun y ↦ if y = x then f y else []) = [] :=
        List.flatMap_eq_nil_iff.mpr fun y hy ↦ by
          have hne : y ≠ x := fun h ↦ hnd.1 (h ▸ hy); simp [hne]
      simp [hnil]
    · have hne : x ≠ c := fun h ↦ hnd.1 (h ▸ hxs)
      simp [hne, flatMap_ite_eq f c hnd.2 hxs]

/-- `orderToActionSeq hw` is a valid action sequence (`IsActionSeq P`). -/
theorem isActionSeq_orderToActionSeq [Fintype V] [Fintype C] [LinearOrder C] {P : Problem V C r}
    {w : ScheduleOrder V C} (hw : IsScheduleOrder P w) :
    IsActionSeq P (orderToActionSeq hw) := by
  let cs := (Finset.univ : Finset C).sort (· ≤ ·)
  have hcs_nodup : cs.Nodup := Finset.sort_nodup Finset.univ (· ≤ ·)
  have hcs_toFinset : cs.toFinset = Finset.univ := by ext c; simp [cs]
  rw [orderToActionSeq_eq_flatMap]
  refine ⟨?_, ?_, ?_⟩
  · change (cs.flatMap fun c ↦
        (List.finRange (poolCount w c)).map fun i ↦ (poolTask hw c i, c)).length = Fintype.card V
    rw [List.length_flatMap]
    simp_rw [List.length_map, List.length_finRange, ← List.sum_toFinset _ hcs_nodup, hcs_toFinset,
      poolCount_def]
    rw [← Finset.card_eq_sum_card_fiberwise (fun _ _ ↦ Finset.mem_univ _), Finset.card_univ]
  · intro a ha
    obtain ⟨c, -, ha_block⟩ := List.mem_flatMap.mp ha
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha_block
    simpa only [← poolTask_pool hw c i] using hw.compatible (poolTask hw c i)
  · change ((cs.flatMap fun c ↦
        (List.finRange (poolCount w c)).map fun i ↦ (poolTask hw c i, c)).map Prod.fst).Nodup
    rw [List.map_flatMap, List.nodup_flatMap]
    refine ⟨fun c _ ↦ ?_, ?_⟩
    · have hmap : ((List.finRange (poolCount w c)).map fun i ↦ (poolTask hw c i, c)).map Prod.fst =
          (List.finRange (poolCount w c)).map (poolTask hw c) := by simp [Function.comp_def]
      rw [hmap]
      exact (List.nodup_finRange _).map (poolTask_injective hw c)
    · refine hcs_nodup.imp_of_mem ?_
      intro c₁ c₂ _ _ hne v hv₁ hv₂
      obtain ⟨_, ha₁, rfl⟩ := List.mem_map.mp hv₁
      obtain ⟨_, ha₂, heq⟩ := List.mem_map.mp hv₂
      obtain ⟨i₁, -, rfl⟩ := List.mem_map.mp ha₁
      obtain ⟨i₂, -, rfl⟩ := List.mem_map.mp ha₂
      dsimp at heq
      exact hne ((poolTask_pool hw c₁ i₁).symm.trans ((congrArg w.pool heq).symm.trans
        (poolTask_pool hw c₂ i₂)))

/-- Applying `orderToActionSeq` to `actionSeqToOrder ω hω` yields `canonicalActionSeq ω`. -/
theorem orderToActionSeq_actionSeqToOrder [Fintype V] [DecidableEq V] [Fintype C] [LinearOrder C]
    {P : Problem V C r} {ω : List (V × C)} (hω : IsActionSeq P ω) :
    orderToActionSeq (isScheduleOrder_actionSeqToOrder hω) = canonicalActionSeq ω := by
  let hw := isScheduleOrder_actionSeqToOrder hω
  rw [orderToActionSeq_eq_flatMap, canonicalActionSeq_def]
  refine List.flatMap_congr fun c _ ↦ ?_
  let L := ω.filter fun a ↦ decide (a.2 = c)
  have hL_eq : L = (L.map Prod.fst).map (fun v ↦ (v, c)) := by
    rw [List.map_map]; conv_lhs => rw [← List.map_id L]
    exact List.map_congr_left fun a ha ↦ by
      ext <;> simp [of_decide_eq_true (List.mem_filter.mp ha).2]
  have hfst : (List.finRange (poolCount (actionSeqToOrder ω hω) c)).map (poolTask hw c) =
      L.map Prod.fst := by
    refine List.ext_getElem ?_ fun i hi1 hi2 ↦ ?_
    · rw [List.length_map, List.length_finRange, length_filter_map_fst hω c]
    · simp only [List.getElem_map, List.getElem_finRange]
      have hi_cnt : i < poolCount (actionSeqToOrder ω hω) c := by simpa using hi1
      have hi_L : i < L.length := by simpa using hi2
      have hpv : (actionSeqToOrder ω hω).pool L[i].1 = c :=
        (mem_filter_map_fst_iff hω c L[i].1).mp
          (List.mem_map.mpr ⟨L[i], List.getElem_mem hi_L, rfl⟩)
      have hidx : (L.map Prod.fst).idxOf L[i].1 = i := by
        have hget : (L.map Prod.fst)[i] = L[i].1 := List.getElem_map Prod.fst
        conv_lhs => rw [← hget]
        exact (nodup_filter_map_fst hω c).idxOf_getElem i hi2
      have hrv : (actionSeqToOrder ω hω).rank L[i].1 = i + 1 := by
        rw [actionSeqToOrder_rank_eq, hpv]; exact congrArg (· + 1) hidx
      change poolTask hw c ⟨i, hi_cnt⟩ = L[i].1
      apply hw.eq_of_pool_eq_of_rank_eq
      · exact (poolTask_pool hw c ⟨i, hi_cnt⟩).trans hpv.symm
      · rw [poolTask_rank hw c ⟨i, hi_cnt⟩, hrv]
  calc ((List.finRange (poolCount (actionSeqToOrder ω hω) c)).map fun i ↦ (poolTask hw c i, c))
      = ((List.finRange (poolCount (actionSeqToOrder ω hω) c)).map (poolTask hw c)).map
          (fun v ↦ (v, c)) := by simp [Function.comp_def]
    _ = (L.map Prod.fst).map (fun v ↦ (v, c)) := by rw [hfst]
    _ = L := hL_eq.symm

/-- Applying `actionSeqToOrder` to `orderToActionSeq hw` recovers `w`. -/
theorem actionSeqToOrder_orderToActionSeq [Fintype V] [DecidableEq V] [Fintype C] [LinearOrder C]
    {P : Problem V C r} {w : ScheduleOrder V C} (hw : IsScheduleOrder P w) :
    actionSeqToOrder (orderToActionSeq hw) (isActionSeq_orderToActionSeq hw) = w := by
  let hω := isActionSeq_orderToActionSeq hw
  let cs := (Finset.univ : Finset C).sort (· ≤ ·)
  have hcs_nodup : cs.Nodup := Finset.sort_nodup Finset.univ (· ≤ ·)
  have hpool : ∀ v : V, (actionSeqToOrder (orderToActionSeq hw) hω).pool v = w.pool v := by
    intro v
    rw [actionSeqToOrder_pool_eq_iff, orderToActionSeq_eq_flatMap, List.mem_flatMap]
    refine ⟨w.pool v, by simp, List.mem_map.mpr ?_⟩
    let i : Fin (poolCount w (w.pool v)) :=
      ⟨w.rank v - 1, by have := hw.one_le_rank v; have := hw.rank_le_poolCount v; omega⟩
    exact ⟨i, List.mem_finRange i, by simp [i, poolTask_eq_of_pool_eq hw rfl]⟩
  have hfilt : ∀ c : C,
      (orderToActionSeq hw).filter (fun a ↦ decide (a.2 = c)) =
        (List.finRange (poolCount w c)).map fun i ↦ (poolTask hw c i, c) := by
    intro c
    rw [orderToActionSeq_eq_flatMap, List.filter_flatMap]
    have hsingle : ∀ c' ∈ cs,
        ((List.finRange (poolCount w c')).map fun i ↦ (poolTask hw c' i, c')).filter
            (fun a ↦ decide (a.2 = c)) =
          if c' = c then (List.finRange (poolCount w c)).map fun i ↦ (poolTask hw c i, c)
          else [] := by
      intro c' _; split_ifs with heq
      · subst heq; exact List.filter_eq_self.mpr fun a ha ↦ by
          obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha; simp
      · exact List.filter_eq_nil_iff.mpr fun a ha ↦ by
          obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha; simp [heq]
    change (cs.flatMap fun c' ↦
        ((List.finRange (poolCount w c')).map fun i ↦ (poolTask hw c' i, c')).filter
          (fun a ↦ decide (a.2 = c))) = _
    rw [List.flatMap_congr hsingle]
    exact flatMap_ite_eq _ c hcs_nodup (by simp [cs])
  ext v
  · exact hpool v
  · rw [actionSeqToOrder_rank_eq, hpool v, hfilt (w.pool v)]
    have hmap : ((List.finRange (poolCount w (w.pool v))).map fun i ↦
          (poolTask hw (w.pool v) i, w.pool v)).map Prod.fst =
        (List.finRange (poolCount w (w.pool v))).map (poolTask hw (w.pool v)) := by
      simp [Function.comp_def]
    rw [hmap]
    let i : Fin (poolCount w (w.pool v)) :=
      ⟨w.rank v - 1, by have := hw.one_le_rank v; have := hw.rank_le_poolCount v; omega⟩
    have htask : poolTask hw (w.pool v) i = v := poolTask_eq_of_pool_eq hw rfl
    have hnodup := (List.nodup_finRange (poolCount w (w.pool v))).map
      (poolTask_injective hw (w.pool v))
    have hidx : ((List.finRange (poolCount w (w.pool v))).map
        (poolTask hw (w.pool v))).idxOf v = i.1 := by
      rw [show List.idxOf v ((List.finRange (poolCount w (w.pool v))).map
          (poolTask hw (w.pool v))) =
        List.idxOf (poolTask hw (w.pool v) i) ((List.finRange (poolCount w (w.pool v))).map
          (poolTask hw (w.pool v))) by rw [htask]]
      have hget : ((List.finRange (poolCount w (w.pool v))).map
          (poolTask hw (w.pool v)))[i.1] = poolTask hw (w.pool v) i := by simp
      rw [← hget]; exact hnodup.idxOf_getElem i.1 (by simp)
    rw [hidx]; dsimp [i]; have := hw.one_le_rank v; omega

/-- Explicit bijection between equivalence classes of valid action sequences modulo
`ActionSeqRel P` and valid schedule orders `{w : ScheduleOrder V C // IsScheduleOrder P w}`. -/
@[expose] noncomputable def actionSeqQuotientEquivScheduleOrder [Fintype V] [DecidableEq V]
    [Fintype C] [LinearOrder C] (P : Problem V C r) :
    Quotient (actionSeqSetoid P) ≃ {w : ScheduleOrder V C // IsScheduleOrder P w} where
  toFun := Quotient.lift
    (fun ω ↦ ⟨actionSeqToOrder ω.1 ω.2, isScheduleOrder_actionSeqToOrder ω.2⟩)
    (fun ω₁ ω₂ h ↦ Subtype.ext (actionSeqToOrder_congr ω₁.2 ω₂.2 h))
  invFun w :=
    Quotient.mk (actionSeqSetoid P) ⟨orderToActionSeq w.2, isActionSeq_orderToActionSeq w.2⟩
  left_inv q := by
    induction q using Quotient.ind with
    | _ ω =>
      rcases ω with ⟨ω, hω⟩
      apply Quotient.sound
      change ActionSeqRel P (orderToActionSeq (isScheduleOrder_actionSeqToOrder hω)) ω
      rw [orderToActionSeq_actionSeqToOrder hω]
      exact (actionSeqRel_canonicalActionSeq P ω).symm
  right_inv w := Subtype.ext (actionSeqToOrder_orderToActionSeq w.2)

@[simp] theorem actionSeqQuotientEquivScheduleOrder_mk [Fintype V] [DecidableEq V] [Fintype C]
    [LinearOrder C] (P : Problem V C r) (ω : {ω : List (V × C) // IsActionSeq P ω}) :
    actionSeqQuotientEquivScheduleOrder P (Quotient.mk (actionSeqSetoid P) ω) =
      ⟨actionSeqToOrder ω.1 ω.2, isScheduleOrder_actionSeqToOrder ω.2⟩ := rfl

@[simp] theorem actionSeqQuotientEquivScheduleOrder_symm_apply [Fintype V] [DecidableEq V]
    [Fintype C] [LinearOrder C] (P : Problem V C r)
    (w : {w : ScheduleOrder V C // IsScheduleOrder P w}) :
    (actionSeqQuotientEquivScheduleOrder P).symm w =
      Quotient.mk (actionSeqSetoid P) ⟨orderToActionSeq w.2, isActionSeq_orderToActionSeq w.2⟩ :=
  rfl

end ActionSeqAndOrder

end Papers.arxiv_2603_23249
