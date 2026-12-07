module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ruisong Zhou, Haijun Zou, Li Zhou, Chumin Sun, and Zaiwen Wen, "A Learning Method with
Gap-Aware Generation for Heterogeneous DAG Scheduling", arXiv:2603.23249 (v2),
https://arxiv.org/abs/2603.23249v2. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2603_23249.ScheduleOrder

/-!
# Order Compatibility, Augmented Dependency Graph, and Feasible Orders

Formalization of order compatibility, the deterministic order extraction map $T$, the augmented
dependency graph $G_w = (V, E \cup E_w^{\mathrm{pool}})$, and the feasibility characterization
of schedule orders $\mathcal{B}_f(\mathcal{P})$ from Ruisong Zhou, Haijun Zou, Li Zhou,
Chumin Sun, and Zaiwen Wen, *A Learning Method with Gap-Aware Generation for Heterogeneous DAG
Scheduling*, `arXiv:2603.23249v2` (`https://arxiv.org/abs/2603.23249v2`):

- **Order compatibility and order extraction `T`**: `IsOrderCompatible`,
  `IsOrderCompatible.pool_eq`, `IsOrderCompatible.start_le`, `extractOrder`,
  `image_extractOrder_rank`, `isScheduleOrder_extractOrder`, `isOrderCompatible_extractOrder`,
  `extractOrder_eq_of_isOrderCompatible_of_strict`.
- **Augmented dependency graph and feasibility characterization (Definition 1 & Proposition 2)**:
  `poolOrderRel`, `augmentedDigraph`, `isScheduleOrder_feasible_iff`,
  `isScheduleOrder_feasible_compatible_iff`, `IsFeasibleOrder`, `isFeasibleOrder_extractOrder`,
  `isFeasibleOrder_iff_exists_schedule`, `feasibleOrderSet`, `mem_feasibleOrderSet_iff`,
  `feasibleOrderSet_eq`, `feasibleOrderSet_nonempty_iff`.

## Main declarations

- `Papers.arxiv_2603_23249.IsOrderCompatible`, `Papers.arxiv_2603_23249.extractOrder`,
  `Papers.arxiv_2603_23249.isScheduleOrder_extractOrder`,
  `Papers.arxiv_2603_23249.isOrderCompatible_extractOrder`
- `Papers.arxiv_2603_23249.poolOrderRel`, `Papers.arxiv_2603_23249.augmentedDigraph`,
  `Papers.arxiv_2603_23249.isScheduleOrder_feasible_iff`,
  `Papers.arxiv_2603_23249.IsFeasibleOrder`,
  `Papers.arxiv_2603_23249.isFeasibleOrder_iff_exists_schedule`,
  `Papers.arxiv_2603_23249.feasibleOrderSet`,
  `Papers.arxiv_2603_23249.mem_feasibleOrderSet_iff`,
  `Papers.arxiv_2603_23249.feasibleOrderSet_eq`,
  `Papers.arxiv_2603_23249.feasibleOrderSet_nonempty_iff`

## Source correspondence

- `DAG_scheduling-arxiv.tex`:
  - Section 3.1 (lines 277–315), Definition 1 (`eq. (3)` `\label{eq:Gw}`), and Proposition 2:
    `IsOrderCompatible`, `extractOrder`, `poolOrderRel`,
    `augmentedDigraph`, `isScheduleOrder_feasible_iff`, `IsFeasibleOrder`,
    `isFeasibleOrder_iff_exists_schedule`, `feasibleOrderSet`, `mem_feasibleOrderSet_iff`,
    `feasibleOrderSet_eq`, `feasibleOrderSet_nonempty_iff`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2603_23249

open Finset Function Relation

section OrderCompatibilityAndFeasibility

variable {V C : Type*} {r : ℕ}

/-- A schedule `x` is compatible with a schedule order `w` if `x` assigns every task to the same
pool as `w` and respects within-pool rank ordering (`w.rank u < w.rank v → x.start u ≤ x.start v`).
-/
@[expose] def IsOrderCompatible (x : Schedule V C) (w : ScheduleOrder V C) : Prop :=
  (∀ v : V, x.pool v = w.pool v) ∧
    (∀ u v : V, w.pool u = w.pool v → w.rank u < w.rank v → x.start u ≤ x.start v)

lemma isOrderCompatible_def (x : Schedule V C) (w : ScheduleOrder V C) :
    IsOrderCompatible x w = ((∀ v : V, x.pool v = w.pool v) ∧
      (∀ u v : V, w.pool u = w.pool v → w.rank u < w.rank v → x.start u ≤ x.start v)) := rfl

@[simp, grind =] theorem isOrderCompatible_iff {x : Schedule V C} {w : ScheduleOrder V C} :
    IsOrderCompatible x w ↔ (∀ v : V, x.pool v = w.pool v) ∧
      (∀ u v : V, w.pool u = w.pool v → w.rank u < w.rank v → x.start u ≤ x.start v) := .rfl

/-- Pool assignment agreement for an order-compatible schedule. -/
theorem IsOrderCompatible.pool_eq {x : Schedule V C} {w : ScheduleOrder V C}
    (h : IsOrderCompatible x w) (v : V) : x.pool v = w.pool v := h.1 v

/-- Start-time monotonicity along within-pool rank order for an order-compatible schedule. -/
theorem IsOrderCompatible.start_le {x : Schedule V C} {w : ScheduleOrder V C}
    (h : IsOrderCompatible x w) {u v : V} (hp : w.pool u = w.pool v) (hr : w.rank u < w.rank v) :
    x.start u ≤ x.start v := h.2 u v hp hr

private def startLexLt [LinearOrder V] (x : Schedule V C) (u v : V) : Prop :=
  x.start u < x.start v ∨ (x.start u = x.start v ∧ u < v)

private lemma startLexLt_irrefl [LinearOrder V] (x : Schedule V C) (v : V) :
    ¬ startLexLt x v v := by rintro (h | ⟨-, h⟩) <;> exact lt_irrefl _ h

private lemma startLexLt_trans [LinearOrder V] (x : Schedule V C) {u v w : V}
    (h1 : startLexLt x u v) (h2 : startLexLt x v w) : startLexLt x u w := by
  rcases h1 with h1 | ⟨he1, h1⟩ <;> rcases h2 with h2 | ⟨he2, h2⟩
  · exact .inl (h1.trans h2)
  · exact .inl (he2 ▸ h1)
  · exact .inl (he1 ▸ h2)
  · exact .inr ⟨he1.trans he2, h1.trans h2⟩

private lemma startLexLt_trichotomy [LinearOrder V] (x : Schedule V C) (u v : V) :
    startLexLt x u v ∨ u = v ∨ startLexLt x v u := by
  rcases lt_trichotomy (x.start u) (x.start v) with hlt | heq | hgt
  · exact .inl (.inl hlt)
  · rcases lt_trichotomy u v with hlt' | heq' | hgt'
    · exact .inl (.inr ⟨heq, hlt'⟩)
    · exact .inr (.inl heq')
    · exact .inr (.inr (.inr ⟨heq.symm, hgt'⟩))
  · exact .inr (.inr (.inl hgt))

private noncomputable def lexPredFinset [Fintype V] [DecidableEq V] [DecidableEq C] [LinearOrder V]
    (x : Schedule V C) (v : V) : Finset V :=
  @Finset.filter V
    (fun u ↦ x.pool u = x.pool v ∧ (x.start u < x.start v ∨ (x.start u = x.start v ∧ u < v)))
    (fun u ↦ @instDecidableAnd _ _ (decEq (x.pool u) (x.pool v)) (Classical.propDecidable _))
    (Finset.univ.erase v)

/-- Deterministic order extraction map `T : Schedule V C → ScheduleOrder V C`, preserving each
task's assigned pool and ranking tasks on each pool `c` (1-indexed) by `(x.start v, v)`. -/
@[expose] noncomputable def extractOrder [Fintype V] [DecidableEq V] [DecidableEq C] [LinearOrder V]
    (x : Schedule V C) : ScheduleOrder V C where
  pool := x.pool
  rank v :=
    (@Finset.filter V
      (fun u ↦ x.pool u = x.pool v ∧ (x.start u < x.start v ∨ (x.start u = x.start v ∧ u < v)))
      (fun u ↦ @instDecidableAnd _ _ (decEq (x.pool u) (x.pool v)) (Classical.propDecidable _))
      (Finset.univ.erase v)).card + 1

private lemma extractOrder_rank_eq [Fintype V] [DecidableEq V] [DecidableEq C] [LinearOrder V]
    (x : Schedule V C) (v : V) : (extractOrder x).rank v = (lexPredFinset x v).card + 1 := rfl

private lemma mem_lexPredFinset [Fintype V] [DecidableEq V] [DecidableEq C] [LinearOrder V]
    (x : Schedule V C) (u v : V) :
    u ∈ lexPredFinset x v ↔ x.pool u = x.pool v ∧ startLexLt x u v := by
  simp only [lexPredFinset, startLexLt, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
    and_true]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun heq ↦ startLexLt_irrefl x v (heq ▸ h.2), h⟩⟩

private lemma extractOrder_rank_lt_of_lexLt [Fintype V] [DecidableEq V] [DecidableEq C]
    [LinearOrder V] (x : Schedule V C) {u v : V} (hp : x.pool u = x.pool v)
    (hlt : startLexLt x u v) : (extractOrder x).rank u < (extractOrder x).rank v := by
  have hsub : lexPredFinset x u ⊂ lexPredFinset x v := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun z hz ↦ ?_, fun heq ↦ ?_⟩
    · rw [mem_lexPredFinset] at hz ⊢; exact ⟨hz.1.trans hp, startLexLt_trans x hz.2 hlt⟩
    · have hu_in : u ∈ lexPredFinset x v := (mem_lexPredFinset x u v).mpr ⟨hp, hlt⟩
      rw [← heq, mem_lexPredFinset] at hu_in; exact startLexLt_irrefl x u hu_in.2
  rw [extractOrder_rank_eq, extractOrder_rank_eq]
  exact Nat.add_lt_add_right (Finset.card_lt_card hsub) 1

/-- The within-pool ranks of `extractOrder x` on any pool `c` form
`Finset.Icc 1 (poolCount (extractOrder x) c)`. -/
theorem image_extractOrder_rank [Fintype V] [DecidableEq V] [DecidableEq C] [LinearOrder V]
    (x : Schedule V C) (c : C) :
    Finset.image (extractOrder x).rank
        (Finset.univ.filter fun v ↦ (extractOrder x).pool v = c) =
      Finset.Icc 1 (poolCount (extractOrder x) c) := by
  let S := Finset.univ.filter fun v ↦ (extractOrder x).pool v = c
  have hsub :
      Finset.image (extractOrder x).rank S ⊆ Finset.Icc 1 (poolCount (extractOrder x) c) := by
    intro k hk; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hk
    have hpv : x.pool v = c := (Finset.mem_filter.mp hv).2
    have hinsert : insert v (lexPredFinset x v) ⊆ S := by
      intro u hu
      rcases Finset.mem_insert.mp hu with heq | hu'
      · rw [heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hpv⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ u,
          ((mem_lexPredFinset x u v).mp hu').1.trans hpv⟩
    have hv_not : v ∉ lexPredFinset x v := fun h ↦
      startLexLt_irrefl x v ((mem_lexPredFinset x v v).mp h).2
    have hcard_le : (lexPredFinset x v).card + 1 ≤ S.card := by
      simpa [Finset.card_insert_of_notMem hv_not] using Finset.card_le_card hinsert
    exact Finset.mem_Icc.mpr ⟨Nat.succ_pos _, hcard_le⟩
  have hinj : Set.InjOn (extractOrder x).rank S := by
    intro u hu v hv hr
    have hpu : x.pool u = c := (Finset.mem_filter.mp hu).2
    have hpv : x.pool v = c := (Finset.mem_filter.mp hv).2
    rcases startLexLt_trichotomy x u v with hlt | rfl | hgt
    · exact (Nat.ne_of_lt (extractOrder_rank_lt_of_lexLt x (hpu.trans hpv.symm) hlt) hr).elim
    · rfl
    · exact (Nat.ne_of_gt (extractOrder_rank_lt_of_lexLt x (hpv.trans hpu.symm) hgt) hr).elim
  refine Finset.eq_of_subset_of_card_le hsub ?_
  change (Finset.Icc 1 (poolCount (extractOrder x) c)).card ≤
    (Finset.image (extractOrder x).rank S).card
  rw [Finset.card_image_of_injOn hinj, Nat.card_Icc, poolCount_def]
  change poolCount (extractOrder x) c + 1 - 1 ≤ poolCount (extractOrder x) c; omega

/-- For any feasible schedule `x` on a well-formed instance `P`, `extractOrder x` is a valid
schedule order (`IsScheduleOrder P`). -/
theorem isScheduleOrder_extractOrder [Fintype V] [DecidableEq V] [DecidableEq C] [LinearOrder V]
    {P : Problem V C r} {x : Schedule V C} (hP : P.IsWellFormed) (hx : IsFeasibleSchedule P x) :
    IsScheduleOrder P (extractOrder x) := by
  refine ⟨fun v ↦ ⟨fun l ↦ ?_, hx.compat_pos v⟩, image_extractOrder_rank x⟩
  have hv_run : v ∈ runningTasks P x (x.start v) (x.pool v) := by
    rw [mem_runningTasks]; refine ⟨rfl, le_rfl, ?_⟩
    rw [Schedule.endTime_def]; linarith [P.actualTime_pos (hP.baseTime_pos v) (hx.compat_pos v)]
  exact (Finset.single_le_sum (fun u _ ↦ hP.demand_nonneg u l) hv_run).trans
    (hx.cap (hx.start_nonneg v) (x.pool v) l)

/-- Every schedule `x` is order-compatible with `extractOrder x`. -/
theorem isOrderCompatible_extractOrder [Fintype V] [DecidableEq V] [DecidableEq C] [LinearOrder V]
    (x : Schedule V C) : IsOrderCompatible x (extractOrder x) := by
  refine ⟨fun _ ↦ rfl, fun u v hp hr ↦ ?_⟩
  by_contra hnot; push Not at hnot
  have hlt := extractOrder_rank_lt_of_lexLt x hp.symm (.inl hnot); omega

/-- If `x` is compatible with a valid schedule order `w` and all tasks on the same pool have
pairwise distinct start times, then `extractOrder x = w`. -/
theorem extractOrder_eq_of_isOrderCompatible_of_strict [Fintype V] [DecidableEq V] [DecidableEq C]
    [LinearOrder V] {P : Problem V C r} {w : ScheduleOrder V C} (hw : IsScheduleOrder P w)
    {x : Schedule V C} (hcomp : IsOrderCompatible x w)
    (hstrict : ∀ u v : V, u ≠ v → w.pool u = w.pool v → x.start u ≠ x.start v) :
    extractOrder x = w := by
  ext v
  · exact hcomp.pool_eq v
  · let Q := Finset.univ.filter fun u ↦ w.pool u = w.pool v ∧ w.rank u < w.rank v
    have hpred_eq : lexPredFinset x v = Q := by
      ext u; rw [mem_lexPredFinset, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, hcomp.pool_eq]
      refine ⟨fun ⟨hp, hlex⟩ ↦ ⟨hp, ?_⟩, fun ⟨hp, hr⟩ ↦ ⟨hp, ?_⟩⟩
      · by_contra hge; push Not at hge
        rcases eq_or_lt_of_le hge with hreq | hrgt
        · exact startLexLt_irrefl x v (hw.eq_of_pool_eq_of_rank_eq hp hreq.symm ▸ hlex)
        · have hne : v ≠ u := fun h ↦ Nat.ne_of_lt hrgt (congrArg w.rank h)
          have hlt_s : x.start v < x.start u :=
            lt_of_le_of_ne (hcomp.start_le hp.symm hrgt) (hstrict v u hne hp.symm)
          rcases hlex with h1 | ⟨h2, -⟩ <;> linarith
      · exact .inl (lt_of_le_of_ne (hcomp.start_le hp hr)
          (hstrict u v (fun h ↦ Nat.ne_of_lt hr (congrArg w.rank h)) hp))
    have himg : Finset.image w.rank Q = Finset.Icc 1 (w.rank v - 1) := by
      ext k
      simp only [Finset.mem_image, Q, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc]
      refine ⟨?_, ?_⟩
      · rintro ⟨u, ⟨-, hru⟩, rfl⟩; exact ⟨hw.one_le_rank u, by omega⟩
      · rintro ⟨hk1, hk2⟩
        obtain ⟨u, ⟨hpu, hru⟩, -⟩ := hw.exists_task_of_rank (c := w.pool v) hk1
          (by have := hw.rank_le_poolCount v; omega)
        exact ⟨u, ⟨hpu, by omega⟩, hru⟩
    have hinj : Set.InjOn w.rank Q := fun u hu z hz hr ↦
      hw.eq_of_pool_eq_of_rank_eq
        ((Finset.mem_filter.mp hu).2.1.trans (Finset.mem_filter.mp hz).2.1.symm) hr
    have hcard : Q.card = w.rank v - 1 := by
      rw [← Finset.card_image_of_injOn hinj, himg, Nat.card_Icc]; omega
    have h1 := hw.one_le_rank v
    rw [extractOrder_rank_eq, hpred_eq, hcard]; omega

/-- Within-pool strict rank precedence relation induced by a schedule order `w`. -/
@[expose] def poolOrderRel (w : ScheduleOrder V C) (u v : V) : Prop :=
  w.pool u = w.pool v ∧ w.rank u < w.rank v

lemma poolOrderRel_def (w : ScheduleOrder V C) (u v : V) :
    poolOrderRel w u v = (w.pool u = w.pool v ∧ w.rank u < w.rank v) := rfl

@[simp, grind =] theorem poolOrderRel_iff {w : ScheduleOrder V C} {u v : V} :
    poolOrderRel w u v ↔ w.pool u = w.pool v ∧ w.rank u < w.rank v := .rfl

/-- Augmented dependency digraph `G_w = (V, E ∪ E_w^pool)` combining task dependencies in `P.dag`
with within-pool rank precedences in `poolOrderRel w`. -/
@[expose] def augmentedDigraph (P : Problem V C r) (w : ScheduleOrder V C) : Digraph V where
  Adj u v := P.dag.Adj u v ∨ poolOrderRel w u v

lemma augmentedDigraph_def (P : Problem V C r) (w : ScheduleOrder V C) :
    augmentedDigraph P w = ⟨fun u v ↦ P.dag.Adj u v ∨ poolOrderRel w u v⟩ := rfl

@[simp, grind =] theorem augmentedDigraph_adj (P : Problem V C r) (w : ScheduleOrder V C)
    (u v : V) : (augmentedDigraph P w).Adj u v ↔ P.dag.Adj u v ∨ poolOrderRel w u v := .rfl

private lemma transGen_poolOrderRel_rank_lt {w : ScheduleOrder V C} {u v : V}
    (h : Relation.TransGen (poolOrderRel w) u v) : w.rank u < w.rank v := by
  induction h with
  | single h1 => exact h1.2
  | tail _ h2 ih => exact ih.trans h2.2

private lemma transGen_poolOrderRel_start_le {x : Schedule V C} {w : ScheduleOrder V C}
    (hcomp : IsOrderCompatible x w) {u v : V}
    (h : Relation.TransGen (poolOrderRel w) u v) : x.start u ≤ x.start v := by
  induction h with
  | single h1 => exact hcomp.start_le h1.1 h1.2
  | tail _ h2 ih => exact ih.trans (hcomp.start_le h2.1 h2.2)

private lemma isAcyclic_augmentedDigraph_of_feasible_compatible [Fintype V] [DecidableEq C]
    {P : Problem V C r} {w : ScheduleOrder V C} {x : Schedule V C}
    (hP : P.IsWellFormed) (hx : IsFeasibleSchedule P x) (hcomp : IsOrderCompatible x w) :
    (augmentedDigraph P w).IsAcyclic := by
  have hdag_lt : ∀ {a b : V}, P.dag.Adj a b → x.start a < x.start b := by
    intro a b hdag
    have hp := hx.prec hdag
    have ha := P.actualTime_pos (hP.baseTime_pos a) (hx.compat_pos a)
    rw [Schedule.endTime_def] at hp
    linarith
  have hstep : ∀ {u v : V}, Relation.TransGen (augmentedDigraph P w).Adj u v →
      x.start u < x.start v ∨ Relation.TransGen (poolOrderRel w) u v := by
    intro u v ht
    induction ht with
    | single hadj =>
      rcases hadj with hdag | hpool
      · exact .inl (hdag_lt hdag)
      · exact .inr (.single hpool)
    | @tail z b _ hadj ih =>
      rcases ih with hlt | hpool_uz
      · rcases hadj with hdag | hpool
        · exact .inl (lt_trans hlt (hdag_lt hdag))
        · exact .inl (lt_of_lt_of_le hlt (hcomp.start_le hpool.1 hpool.2))
      · rcases hadj with hdag | hpool
        · exact .inl (lt_of_le_of_lt (transGen_poolOrderRel_start_le hcomp hpool_uz)
            (hdag_lt (a := z) hdag))
        · exact .inr (hpool_uz.tail hpool)
  intro v hvv
  rcases hstep hvv with hlt | hpool
  · exact lt_irrefl _ hlt
  · exact lt_irrefl _ (transGen_poolOrderRel_rank_lt hpool)

private noncomputable def topoPreds [Fintype V] (P : Problem V C r) (w : ScheduleOrder V C)
    (v : V) : Finset V :=
  @Finset.filter V (fun u ↦ (augmentedDigraph P w).Adj u v) (Classical.decPred _) Finset.univ

private lemma mem_topoPreds [Fintype V] {P : Problem V C r} {w : ScheduleOrder V C} {u v : V} :
    u ∈ topoPreds P w v ↔ (augmentedDigraph P w).Adj u v := by
  simp only [topoPreds]
  exact ⟨fun h ↦ ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp h).2,
    fun h ↦ (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨Finset.mem_univ u, h⟩⟩

private noncomputable def topoStart [Fintype V] (P : Problem V C r) (w : ScheduleOrder V C)
    (σ : V ≃ Fin (Fintype.card V))
    (hσ : ∀ ⦃u v : V⦄, (augmentedDigraph P w).Adj u v → σ u < σ v) (v : V) : ℝ :=
  if hne : (topoPreds P w v).Nonempty then
    ((topoPreds P w v).attach.image fun ⟨u, _⟩ ↦
      topoStart P w σ hσ u + P.actualTime u (w.pool u)).max'
      (Finset.image_nonempty.mpr (Finset.attach_nonempty_iff.mpr hne))
  else 0
termination_by (σ v).1
decreasing_by
  exact Fin.lt_def.mp (hσ (mem_topoPreds.mp ‹_›))

private lemma topoStart_nonneg [Fintype V] {P : Problem V C r} {w : ScheduleOrder V C}
    (hP : P.IsWellFormed) (hcompat : ∀ v : V, 0 < P.compat v (w.pool v))
    (σ : V ≃ Fin (Fintype.card V))
    (hσ : ∀ ⦃u v : V⦄, (augmentedDigraph P w).Adj u v → σ u < σ v) :
    ∀ (n : ℕ) (v : V), (σ v).1 = n → 0 ≤ topoStart P w σ hσ v := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro v hv; rw [topoStart.eq_1]; split_ifs with hne
    · obtain ⟨⟨u, hu⟩, hmem⟩ := Finset.attach_nonempty_iff.mpr hne
      have h0 := ih (σ u).1 (hv ▸ Fin.lt_def.mp (hσ (mem_topoPreds.mp hu))) u rfl
      have hact := (P.actualTime_pos (hP.baseTime_pos u) (hcompat u)).le
      have hle := Finset.le_max'
        ((topoPreds P w v).attach.image fun ⟨z, _⟩ ↦
          topoStart P w σ hσ z + P.actualTime z (w.pool z))
        (topoStart P w σ hσ u + P.actualTime u (w.pool u))
        (Finset.mem_image.mpr ⟨⟨u, hu⟩, hmem, rfl⟩)
      linarith
    · exact le_rfl

private lemma topoStart_adj_le [Fintype V] (P : Problem V C r) (w : ScheduleOrder V C)
    (σ : V ≃ Fin (Fintype.card V))
    (hσ : ∀ ⦃u v : V⦄, (augmentedDigraph P w).Adj u v → σ u < σ v)
    {u v : V} (hadj : (augmentedDigraph P w).Adj u v) :
    topoStart P w σ hσ u + P.actualTime u (w.pool u) ≤ topoStart P w σ hσ v := by
  conv_rhs => rw [topoStart.eq_1]
  have hu : u ∈ topoPreds P w v := mem_topoPreds.mpr hadj
  split_ifs with hne
  · exact Finset.le_max'
      ((topoPreds P w v).attach.image fun ⟨z, _⟩ ↦
        topoStart P w σ hσ z + P.actualTime z (w.pool z))
      (topoStart P w σ hσ u + P.actualTime u (w.pool u))
      (Finset.mem_image.mpr ⟨⟨u, hu⟩, Finset.mem_attach _ ⟨u, hu⟩, rfl⟩)
  · exact (hne ⟨u, hu⟩).elim

/-- Feasibility characterization for a valid schedule order `w`: `w` is realized by some feasible
schedule `x` (with `extractOrder x = w`) if and only if `augmentedDigraph P w` is acyclic and
every task's assigned pool satisfies compatibility and resource-demand bounds. -/
theorem isScheduleOrder_feasible_iff [Fintype V] [DecidableEq V] [DecidableEq C] [LinearOrder V]
    {P : Problem V C r} {w : ScheduleOrder V C} (hP : P.IsWellFormed) (hw : IsScheduleOrder P w) :
    (∃ x : Schedule V C, IsFeasibleSchedule P x ∧ extractOrder x = w) ↔
      (augmentedDigraph P w).IsAcyclic ∧
        (∀ v : V, 0 < P.compat v (w.pool v) ∧
          ∀ l : Fin r, P.demand v l ≤ P.capacity (w.pool v) l) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨isAcyclic_augmentedDigraph_of_feasible_compatible hP hx
      (isOrderCompatible_extractOrder x), fun v ↦ ?_⟩
    have hcomp := (isScheduleOrder_extractOrder hP hx).compatible v
    exact ⟨hcomp.2, hcomp.1⟩
  · rintro ⟨hacyc, hfeas⟩
    obtain ⟨σ, hσ⟩ := Digraph.isAcyclic_iff_exists_equiv_fin.mp hacyc
    let s : V → ℝ := topoStart P w σ hσ
    let x : Schedule V C := ⟨s, w.pool⟩
    have hadj_le : ∀ {u v : V}, (augmentedDigraph P w).Adj u v →
        s u + P.actualTime u (w.pool u) ≤ s v := fun hadj ↦ topoStart_adj_le P w σ hσ hadj
    have hpool_lt : ∀ {u v : V}, w.pool u = w.pool v → w.rank u < w.rank v → s u < s v := by
      intro u v hp hr
      have := hadj_le (.inr ⟨hp, hr⟩)
      have := P.actualTime_pos (hP.baseTime_pos u) (hfeas u).1
      linarith
    have hx_feas : IsFeasibleSchedule P x := by
      refine ⟨fun u v hdag ↦ hadj_le (.inl hdag), fun τ _ c l ↦ ?_, fun v ↦ (hfeas v).1,
        fun v ↦ topoStart_nonneg hP (fun u ↦ (hfeas u).1) σ hσ (σ v).1 v rfl⟩
      have hno_ov : ∀ {u u' : V}, w.pool u = c → w.pool u' = c → w.rank u < w.rank u' →
          u ∈ runningTasks P x τ c → u' ∈ runningTasks P x τ c → False := by
        intro u u' hp1 hp2 hr hu hu'
        rw [mem_runningTasks] at hu hu'
        have := hadj_le (.inr ⟨hp1.trans hp2.symm, hr⟩)
        have hend : s u + P.actualTime u (w.pool u) = x.endTime P u := by
          simp [Schedule.endTime_def, x, s]
        linarith [hu.2.2, hu'.2.1]
      have huniq : ∀ u ∈ runningTasks P x τ c, ∀ u' ∈ runningTasks P x τ c, u = u' := by
        intro u hu u' hu'
        by_contra hne
        have hp1 : w.pool u = c := (mem_runningTasks P x τ c u |>.mp hu).1
        have hp2 : w.pool u' = c := (mem_runningTasks P x τ c u' |>.mp hu').1
        rcases lt_or_gt_of_ne (fun hr ↦ hne (hw.eq_of_pool_eq_of_rank_eq (hp1.trans hp2.symm) hr))
          with hlt | hgt
        · exact hno_ov hp1 hp2 hlt hu hu'
        · exact hno_ov hp2 hp1 hgt hu' hu
      rcases (runningTasks P x τ c).eq_empty_or_nonempty with hemp | ⟨v, hv⟩
      · rw [hemp, Finset.sum_empty]; exact hP.capacity_nonneg c l
      · have heq : runningTasks P x τ c = {v} := by
          ext u; simp only [Finset.mem_singleton]
          exact ⟨fun hu ↦ huniq u hu v hv, fun h ↦ h ▸ hv⟩
        rw [heq, Finset.sum_singleton, ← (mem_runningTasks P x τ c v |>.mp hv).1]
        exact (hfeas v).2 l
    have hcompat_x : IsOrderCompatible x w := ⟨fun _ ↦ rfl, fun _ _ hp hr ↦ (hpool_lt hp hr).le⟩
    have hstrict_x : ∀ u v : V, u ≠ v → w.pool u = w.pool v → x.start u ≠ x.start v := by
      intro u v hne hp
      rcases lt_or_gt_of_ne (fun hreq ↦ hne (hw.eq_of_pool_eq_of_rank_eq hp hreq)) with hlt | hgt
      · exact (hpool_lt hp hlt).ne
      · exact (hpool_lt hp.symm hgt).ne'
    exact ⟨x, hx_feas, extractOrder_eq_of_isOrderCompatible_of_strict hw hcompat_x hstrict_x⟩

/-- Corollary characterizing realizable schedule orders via `IsOrderCompatible`: `w` admits an
order-compatible feasible schedule if and only if `augmentedDigraph P w` is acyclic and every
task's assigned pool satisfies compatibility and resource-demand bounds. -/
theorem isScheduleOrder_feasible_compatible_iff [Fintype V] [DecidableEq C] [LinearOrder V]
    {P : Problem V C r} {w : ScheduleOrder V C} (hP : P.IsWellFormed) (hw : IsScheduleOrder P w) :
    (∃ x : Schedule V C, IsFeasibleSchedule P x ∧ IsOrderCompatible x w) ↔
      (augmentedDigraph P w).IsAcyclic ∧
        (∀ v : V, 0 < P.compat v (w.pool v) ∧
          ∀ l : Fin r, P.demand v l ≤ P.capacity (w.pool v) l) := by
  classical
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨x, hx, hcomp⟩
    refine ⟨isAcyclic_augmentedDigraph_of_feasible_compatible hP hx hcomp, fun v ↦ ?_⟩
    have hc := (isScheduleOrder_extractOrder hP hx).compatible v
    change (∀ l, P.demand v l ≤ P.capacity (x.pool v) l) ∧ 0 < P.compat v (x.pool v) at hc
    rw [hcomp.pool_eq v] at hc
    exact ⟨hc.2, hc.1⟩
  · obtain ⟨x, hx, rfl⟩ := (isScheduleOrder_feasible_iff hP hw).mpr h
    exact ⟨x, hx, isOrderCompatible_extractOrder x⟩

/-- A schedule order `w` belongs to the feasible schedule order space `B_f(P)` if `w` is a valid
schedule order and its augmented dependency digraph `augmentedDigraph P w` is acyclic. -/
@[expose] def IsFeasibleOrder [Fintype V] [DecidableEq C] (P : Problem V C r)
    (w : ScheduleOrder V C) : Prop :=
  IsScheduleOrder P w ∧ (augmentedDigraph P w).IsAcyclic

lemma isFeasibleOrder_def [Fintype V] [DecidableEq C] (P : Problem V C r) (w : ScheduleOrder V C) :
    IsFeasibleOrder P w = (IsScheduleOrder P w ∧ (augmentedDigraph P w).IsAcyclic) := rfl

@[simp, grind =] theorem isFeasibleOrder_iff [Fintype V] [DecidableEq C]
    {P : Problem V C r} {w : ScheduleOrder V C} :
    IsFeasibleOrder P w ↔ IsScheduleOrder P w ∧ (augmentedDigraph P w).IsAcyclic := .rfl

/-- Underlying schedule-order validity of a feasible schedule order. -/
theorem IsFeasibleOrder.isScheduleOrder [Fintype V] [DecidableEq C] {P : Problem V C r}
    {w : ScheduleOrder V C} (hw : IsFeasibleOrder P w) : IsScheduleOrder P w := hw.1

/-- Acyclicity of the augmented dependency digraph of a feasible schedule order. -/
theorem IsFeasibleOrder.isAcyclic [Fintype V] [DecidableEq C] {P : Problem V C r}
    {w : ScheduleOrder V C} (hw : IsFeasibleOrder P w) : (augmentedDigraph P w).IsAcyclic := hw.2

/-- Every feasible schedule `x` on a well-formed instance `P` extracts to a feasible schedule
order `extractOrder x`. -/
theorem isFeasibleOrder_extractOrder [Fintype V] [DecidableEq V] [DecidableEq C] [LinearOrder V]
    {P : Problem V C r} {x : Schedule V C} (hP : P.IsWellFormed)
    (hx : IsFeasibleSchedule P x) : IsFeasibleOrder P (extractOrder x) := by
  have hw := isScheduleOrder_extractOrder hP hx
  exact ⟨hw, ((isScheduleOrder_feasible_iff hP hw).mp ⟨x, hx, rfl⟩).1⟩

/-- Characterization of the feasible schedule order space `B_f(P) = T(X(P))`: `w` is a feasible
schedule order if and only if some feasible schedule `x` extracts to `w`. -/
theorem isFeasibleOrder_iff_exists_schedule [Fintype V] [DecidableEq V] [DecidableEq C]
    [LinearOrder V] {P : Problem V C r} {w : ScheduleOrder V C} (hP : P.IsWellFormed) :
    IsFeasibleOrder P w ↔
      ∃ x : Schedule V C, IsFeasibleSchedule P x ∧ extractOrder x = w := by
  refine ⟨fun ⟨hw, hacyc⟩ ↦ ?_, ?_⟩
  · exact (isScheduleOrder_feasible_iff hP hw).mpr
      ⟨hacyc, fun v ↦ ⟨(hw.compatible v).2, (hw.compatible v).1⟩⟩
  · rintro ⟨x, hx, rfl⟩
    exact isFeasibleOrder_extractOrder hP hx

/-- Literal Definition 1 feasible schedule order set `B_f(P) = {T(x) | x ∈ X(P)}` defined as the
image of the feasible schedule set under `extractOrder`. -/
@[expose] noncomputable def feasibleOrderSet [Fintype V] [DecidableEq V] [DecidableEq C]
  [LinearOrder V]
    (P : Problem V C r) : Set (ScheduleOrder V C) :=
  extractOrder '' {x : Schedule V C | IsFeasibleSchedule P x}

lemma feasibleOrderSet_def [Fintype V] [DecidableEq V] [DecidableEq C] [LinearOrder V]
    (P : Problem V C r) :
    feasibleOrderSet P = extractOrder '' {x : Schedule V C | IsFeasibleSchedule P x} := rfl

/-- Membership in `feasibleOrderSet P` is equivalent to `IsFeasibleOrder P w` on any well-formed
instance `P`. -/
theorem mem_feasibleOrderSet_iff [Fintype V] [DecidableEq V] [DecidableEq C] [LinearOrder V]
    {P : Problem V C r} {w : ScheduleOrder V C} (hP : P.IsWellFormed) :
    w ∈ feasibleOrderSet P ↔ IsFeasibleOrder P w :=
  (isFeasibleOrder_iff_exists_schedule hP).symm

/-- On any well-formed instance `P`, the image-defined feasible schedule order set
`feasibleOrderSet P` equals `{w : ScheduleOrder V C | IsFeasibleOrder P w}`. -/
theorem feasibleOrderSet_eq [Fintype V] [DecidableEq V] [DecidableEq C] [LinearOrder V]
    {P : Problem V C r} (hP : P.IsWellFormed) :
    feasibleOrderSet P = {w : ScheduleOrder V C | IsFeasibleOrder P w} :=
  Set.ext fun _ ↦ mem_feasibleOrderSet_iff hP

/-- On any well-formed instance `P`, `feasibleOrderSet P` is nonempty if and only if `P` admits at
least one feasible schedule. -/
theorem feasibleOrderSet_nonempty_iff [Fintype V] [DecidableEq V] [DecidableEq C] [LinearOrder V]
    {P : Problem V C r} (hP : P.IsWellFormed) :
    (feasibleOrderSet P).Nonempty ↔ ∃ x : Schedule V C, IsFeasibleSchedule P x := by
  refine ⟨fun ⟨w, hw⟩ ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
  · obtain ⟨x, hx, -⟩ := (isFeasibleOrder_iff_exists_schedule hP).mp
      ((mem_feasibleOrderSet_iff hP).mp hw)
    exact ⟨x, hx⟩
  · exact ⟨extractOrder x, (mem_feasibleOrderSet_iff hP).mpr (isFeasibleOrder_extractOrder hP hx)⟩

end OrderCompatibilityAndFeasibility

end Papers.arxiv_2603_23249
