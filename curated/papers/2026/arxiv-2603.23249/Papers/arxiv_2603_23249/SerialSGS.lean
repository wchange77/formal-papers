module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ruisong Zhou, Haijun Zou, Li Zhou, Chumin Sun, and Zaiwen Wen, "A Learning Method with
Gap-Aware Generation for Heterogeneous DAG Scheduling", arXiv:2603.23249 (v2),
https://arxiv.org/abs/2603.23249v2. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2603_23249.OrderFeasibility

/-!
# Serial Schedule Generation Scheme (SGS) and Choice-Confluence

Formalization of the serial schedule generation scheme $S_{\mathrm{SGS}}$ (Algorithm 1),
choice-confluence across topological traces, feasibility, order compatibility, and exact
order-extraction inversion under distinct same-pool start times or pairwise resource conflicts
(Proposition 3) from Ruisong Zhou, Haijun Zou, Li Zhou, Chumin Sun, and Zaiwen Wen,
*A Learning Method with Gap-Aware Generation for Heterogeneous DAG Scheduling*,
`arXiv:2603.23249v2` (`https://arxiv.org/abs/2603.23249v2`):

- **Topological SGS traces**: `IsSGSTrace`, `IsSGSTrace.nodup`, `IsSGSTrace.length_eq`,
  `IsSGSTrace.not_adj`, `IsSGSTrace.mem`, `isSGSTrace_iff_take_pred_closed`.
- **Trace execution and choice-confluence (Algorithm 1)**: `sgsRunOfTrace`, `sgsRunOfTrace_pool`,
  `sgsRunOfTrace_eq`.
- **Canonical SGS schedule and Proposition 3**: `sgsSchedule`, `sgsSchedule_pool`,
  `sgsSchedule_eq_sgsRunOfTrace`, `isFeasibleSchedule_sgsSchedule`,
  `isOrderCompatible_sgsSchedule`, `extractOrder_sgsSchedule_eq_of_strict`,
  `extractOrder_sgsSchedule_eq_of_pairwise_conflict`.

## Main declarations

- `Papers.arxiv_2603_23249.IsSGSTrace`,
  `Papers.arxiv_2603_23249.isSGSTrace_iff_take_pred_closed`
- `Papers.arxiv_2603_23249.sgsRunOfTrace`, `Papers.arxiv_2603_23249.sgsRunOfTrace_eq`
- `Papers.arxiv_2603_23249.sgsSchedule`,
  `Papers.arxiv_2603_23249.isFeasibleSchedule_sgsSchedule`,
  `Papers.arxiv_2603_23249.isOrderCompatible_sgsSchedule`,
  `Papers.arxiv_2603_23249.extractOrder_sgsSchedule_eq_of_strict`,
  `Papers.arxiv_2603_23249.extractOrder_sgsSchedule_eq_of_pairwise_conflict`

## Source correspondence

- `DAG_scheduling-arxiv.tex`:
  - Section 3.2, Algorithm 1 & Proposition 3: `IsSGSTrace`, `sgsRunOfTrace`, `sgsRunOfTrace_eq`,
    `sgsSchedule`, `sgsSchedule_eq_sgsRunOfTrace`, `isFeasibleSchedule_sgsSchedule`,
    `isOrderCompatible_sgsSchedule`, `extractOrder_sgsSchedule_eq_of_strict`,
    `extractOrder_sgsSchedule_eq_of_pairwise_conflict`.

## Formalization notes

- **Tie-breaking in Proposition 3**: In Section 3.2, the source
  states $T(S_{\mathrm{SGS}}(w)) = w$ for every $w \in \mathcal{B}_f$ without excluding equal
  start times on the same resource pool. When multiple tasks on a pool fit concurrently and start
  at the same time under $S_{\mathrm{SGS}}(w)$, `extractOrder` breaks ties by task index rather
  than recovering $w$. Both `isOrderCompatible_sgsSchedule` (holding unconditionally) and exact
  inversion under distinct same-pool start times (`extractOrder_sgsSchedule_eq_of_strict`) or
  pairwise resource conflicts (`extractOrder_sgsSchedule_eq_of_pairwise_conflict`) are formalized.
-/

public section

namespace Papers.arxiv_2603_23249

open Finset Function Relation

section SerialScheduleGenerationScheme

variable {V C : Type*} {r : ℕ}

/-- An ordering `order : List V` of all tasks is a valid SGS trace for `(P, w)` if it has no
duplicates, contains all `Fintype.card V` tasks, and never places a task after one of its
successors in `augmentedDigraph P w`. -/
@[expose] def IsSGSTrace [Fintype V] (P : Problem V C r) (w : ScheduleOrder V C)
    (order : List V) : Prop :=
  order.Nodup ∧ order.length = Fintype.card V ∧
    ∀ i j : Fin order.length, i < j → ¬ (augmentedDigraph P w).Adj (order.get j) (order.get i)

lemma isSGSTrace_def [Fintype V] (P : Problem V C r) (w : ScheduleOrder V C)
    (order : List V) :
    IsSGSTrace P w order = (order.Nodup ∧ order.length = Fintype.card V ∧
      ∀ i j : Fin order.length, i < j →
        ¬ (augmentedDigraph P w).Adj (order.get j) (order.get i)) := rfl

@[simp, grind =] theorem isSGSTrace_iff [Fintype V] {P : Problem V C r}
    {w : ScheduleOrder V C} {order : List V} :
    IsSGSTrace P w order ↔ order.Nodup ∧ order.length = Fintype.card V ∧
      ∀ i j : Fin order.length, i < j →
        ¬ (augmentedDigraph P w).Adj (order.get j) (order.get i) := .rfl

/-- Duplicate-freeness of a valid SGS trace. -/
theorem IsSGSTrace.nodup [Fintype V] {P : Problem V C r} {w : ScheduleOrder V C}
    {order : List V} (h : IsSGSTrace P w order) : order.Nodup := h.1

/-- Length of a valid SGS trace equals `Fintype.card V`. -/
theorem IsSGSTrace.length_eq [Fintype V] {P : Problem V C r} {w : ScheduleOrder V C}
    {order : List V} (h : IsSGSTrace P w order) : order.length = Fintype.card V := h.2.1

/-- No later vertex in a valid SGS trace has an arc in `augmentedDigraph P w` to an earlier
vertex. -/
theorem IsSGSTrace.not_adj [Fintype V] {P : Problem V C r} {w : ScheduleOrder V C}
    {order : List V} (h : IsSGSTrace P w order) {i j : Fin order.length} (hij : i < j) :
    ¬ (augmentedDigraph P w).Adj (order.get j) (order.get i) := h.2.2 i j hij

/-- Every task appears in a valid SGS trace. -/
theorem IsSGSTrace.mem [Fintype V] {P : Problem V C r} {w : ScheduleOrder V C}
    {order : List V} (h : IsSGSTrace P w order) (v : V) : v ∈ order := by
  classical
  have hcard : order.toFinset.card = (Finset.univ : Finset V).card := by
    rw [List.toFinset_card_of_nodup h.nodup, h.length_eq, Finset.card_univ]
  have huniv : order.toFinset = Finset.univ := Finset.eq_univ_of_card _ hcard
  exact List.mem_toFinset.mp (huniv ▸ Finset.mem_univ v)

private lemma mem_take_iff_exists_fin {α : Type*} (l : List α) (k : ℕ) (x : α) :
    x ∈ l.take k ↔ ∃ i : Fin l.length, i.1 < k ∧ l.get i = x := by
  induction l generalizing k with
  | nil => cases k <;> simp
  | cons a l ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [List.take_succ_cons, List.mem_cons, ih k]
      simp only [List.length_cons, Fin.exists_fin_succ]
      simp [eq_comm]

/-- Equivalently, on an acyclic augmented graph `augmentedDigraph P w`, an ordering `order` of
all tasks is a valid SGS trace if and only if every prefix `order.take k` is closed under
predecessors in `augmentedDigraph P w`. -/
theorem isSGSTrace_iff_take_pred_closed [Fintype V] {P : Problem V C r}
    {w : ScheduleOrder V C} (hacyc : (augmentedDigraph P w).IsAcyclic) (order : List V) :
    IsSGSTrace P w order ↔ order.Nodup ∧ order.length = Fintype.card V ∧
      ∀ (k : ℕ) (u v : V), v ∈ order.take k → (augmentedDigraph P w).Adj u v →
        u ∈ order.take k := by
  refine ⟨fun h ↦ ⟨h.nodup, h.length_eq, fun k u v hv hadj ↦ ?_⟩,
    fun ⟨hnd, hlen, hclosed⟩ ↦ ⟨hnd, hlen, fun i j hij hadj ↦ ?_⟩⟩
  · obtain ⟨j, hj, rfl⟩ := (mem_take_iff_exists_fin order k v).mp hv
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp (h.mem u)
    have hne : i ≠ j := fun heq ↦ hacyc _ (.single (heq ▸ hadj))
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (mem_take_iff_exists_fin order k (order.get i)).mpr
        ⟨i, (Fin.lt_def.mp hlt).trans hj, rfl⟩
    · exact (h.not_adj hgt hadj).elim
  · have hmem : order.get i ∈ order.take (i.1 + 1) :=
      (mem_take_iff_exists_fin order (i.1 + 1) (order.get i)).mpr ⟨i, Nat.lt_succ_self _, rfl⟩
    obtain ⟨m, hm, heq⟩ :=
      (mem_take_iff_exists_fin order (i.1 + 1) (order.get j)).mp (hclosed _ _ _ hmem hadj)
    have hjm : j = m := hnd.get_inj_iff.mp heq.symm
    subst hjm; omega

private lemma zero_le_fold_max_zero {α : Type*} (f : α → ℝ) (s : Finset α) :
    0 ≤ Finset.fold max 0 f s := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.fold_cons ha]
    exact le_max_of_le_right ih

private lemma le_fold_max_zero {α : Type*} (f : α → ℝ) (s : Finset α) {u : α}
    (hu : u ∈ s) : f u ≤ Finset.fold max 0 f s := by
  induction s using Finset.cons_induction with
  | empty => simp at hu
  | cons a s ha ih =>
    rw [Finset.fold_cons ha]
    rcases Finset.mem_cons.mp hu with rfl | hu
    · exact le_max_left _ _
    · exact (ih hu).trans (le_max_right _ _)

private lemma fold_max_zero_le {α : Type*} {f : α → ℝ} {s : Finset α} {b : ℝ}
    (hb : 0 ≤ b) (hf : ∀ u ∈ s, f u ≤ b) : Finset.fold max 0 f s ≤ b := by
  induction s using Finset.cons_induction with
  | empty => simp [hb]
  | cons a s ha ih =>
    rw [Finset.fold_cons ha]
    exact max_le (hf a (Finset.mem_cons_self a s))
      (ih fun u hu ↦ hf u (Finset.mem_cons_of_mem hu))

private noncomputable def sgsDepTime
    (P : Problem V C r) (w : ScheduleOrder V C) (done : Finset V) (start : V → ℝ) (v : V) : ℝ :=
  Finset.fold max 0 (fun u ↦ start u + P.actualTime u (w.pool u))
    (@Finset.filter V (fun u ↦ P.dag.Adj u v) (Classical.decPred _) done)

private noncomputable def sgsPoolTime [DecidableEq C]
    (w : ScheduleOrder V C) (done : Finset V) (start : V → ℝ) (v : V) : ℝ :=
  Finset.fold max 0 start (done.filter fun u ↦ w.pool u = w.pool v)

private noncomputable def sgsLowerBound [DecidableEq C]
    (P : Problem V C r) (w : ScheduleOrder V C) (done : Finset V) (start : V → ℝ) (v : V) : ℝ :=
  max (sgsPoolTime w done start v) (sgsDepTime P w done start v)

private noncomputable def sgsCandTimes [DecidableEq C]
    (P : Problem V C r) (w : ScheduleOrder V C) (done : Finset V) (start : V → ℝ) (v : V) :
    Finset ℝ :=
  insert (sgsLowerBound P w done start v)
    ((done.filter fun u ↦ w.pool u = w.pool v).image
      fun u ↦ start u + P.actualTime u (w.pool u))

private noncomputable def sgsActiveSet
    (P : Problem V C r) (w : ScheduleOrder V C) (done : Finset V) (start : V → ℝ)
    (v : V) (τ : ℝ) : Finset V :=
  @Finset.filter V
    (fun u ↦ w.pool u = w.pool v ∧ start u ≤ τ ∧ τ < start u + P.actualTime u (w.pool u))
    (Classical.decPred _) done

private noncomputable def sgsFeasTimes [DecidableEq C]
    (P : Problem V C r) (w : ScheduleOrder V C) (done : Finset V) (start : V → ℝ) (v : V) :
    Finset ℝ :=
  @Finset.filter ℝ
    (fun τ ↦ sgsLowerBound P w done start v ≤ τ ∧
      ∀ l : Fin r, P.demand v l +
        ∑ u ∈ sgsActiveSet P w done start v τ, P.demand u l ≤ P.capacity (w.pool v) l)
    (Classical.decPred _) (sgsCandTimes P w done start v)

private noncomputable def sgsTaskStart [DecidableEq C]
    (P : Problem V C r) (w : ScheduleOrder V C) (done : Finset V) (start : V → ℝ) (v : V) : ℝ :=
  if hne : (sgsFeasTimes P w done start v).Nonempty then
    (sgsFeasTimes P w done start v).min' hne
  else
    sgsLowerBound P w done start v

private lemma sgsFeasTimes_nonempty [DecidableEq C]
    (P : Problem V C r) (w : ScheduleOrder V C) (done : Finset V) (start : V → ℝ) (v : V)
    (hcap : ∀ l : Fin r, P.demand v l ≤ P.capacity (w.pool v) l) :
    (sgsFeasTimes P w done start v).Nonempty := by
  let cand := sgsCandTimes P w done start v
  have hcand_ne : cand.Nonempty := Finset.insert_nonempty _ _
  let τmax := cand.max' hcand_ne
  refine ⟨τmax, (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨Finset.max'_mem _ _,
    Finset.le_max' cand _ (Finset.mem_insert_self _ _), fun l ↦ ?_⟩⟩
  have hemp : sgsActiveSet P w done start v τmax = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro u hu
    have hu' := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hu).2
    have hudone : u ∈ done := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hu).1
    have hmem_cand : start u + P.actualTime u (w.pool u) ∈ cand :=
      Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨u, Finset.mem_filter.mpr ⟨hudone, hu'.1⟩, rfl⟩)
    linarith [Finset.le_max' cand _ hmem_cand, hu'.2.2]
  rw [hemp, Finset.sum_empty, add_zero]
  exact hcap l

private lemma sgsTaskStart_mem_feasTimes [DecidableEq C]
    (P : Problem V C r) (w : ScheduleOrder V C) (done : Finset V) (start : V → ℝ) (v : V)
    (hcap : ∀ l : Fin r, P.demand v l ≤ P.capacity (w.pool v) l) :
    sgsTaskStart P w done start v ∈ sgsFeasTimes P w done start v := by
  have hne := sgsFeasTimes_nonempty P w done start v hcap
  rw [sgsTaskStart]
  split
  · exact Finset.min'_mem _ ‹_›
  · contradiction

private lemma sgsLowerBound_le_sgsTaskStart [DecidableEq C]
    (P : Problem V C r) (w : ScheduleOrder V C) (done : Finset V) (start : V → ℝ) (v : V) :
    sgsLowerBound P w done start v ≤ sgsTaskStart P w done start v := by
  rw [sgsTaskStart]
  split_ifs with hne
  · exact ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp
      (Finset.min'_mem _ hne)).2.1
  · exact le_rfl

private lemma sgsTaskStart_congr [DecidableEq C]
    (P : Problem V C r) (w : ScheduleOrder V C) {done₁ done₂ : Finset V}
    {start₁ start₂ : V → ℝ} (v : V)
    (hdep : (@Finset.filter V (fun u ↦ P.dag.Adj u v) (Classical.decPred _) done₁) =
      (@Finset.filter V (fun u ↦ P.dag.Adj u v) (Classical.decPred _) done₂))
    (hpool : (done₁.filter fun u ↦ w.pool u = w.pool v) =
      (done₂.filter fun u ↦ w.pool u = w.pool v))
    (hs_dep : ∀ u, u ∈ done₁ → P.dag.Adj u v → start₁ u = start₂ u)
    (hs_pool : ∀ u, u ∈ done₁ → w.pool u = w.pool v → start₁ u = start₂ u) :
    sgsTaskStart P w done₁ start₁ v = sgsTaskStart P w done₂ start₂ v := by
  have hdep_eq : sgsDepTime P w done₁ start₁ v = sgsDepTime P w done₂ start₂ v := by
    dsimp only [sgsDepTime]; rw [hdep]
    refine Finset.fold_congr fun u hu ↦ ?_
    rw [← hdep] at hu
    have hu' := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hu
    rw [hs_dep u hu'.1 hu'.2]
  have hpool_eq : sgsPoolTime w done₁ start₁ v = sgsPoolTime w done₂ start₂ v := by
    dsimp only [sgsPoolTime]; rw [hpool]
    refine Finset.fold_congr fun u hu ↦ ?_
    rw [← hpool] at hu
    have hu' := Finset.mem_filter.mp hu
    exact hs_pool u hu'.1 hu'.2
  have hlb_eq : sgsLowerBound P w done₁ start₁ v = sgsLowerBound P w done₂ start₂ v := by
    simp [sgsLowerBound, hpool_eq, hdep_eq]
  have hcand_eq : sgsCandTimes P w done₁ start₁ v = sgsCandTimes P w done₂ start₂ v := by
    dsimp only [sgsCandTimes]; rw [hlb_eq, hpool]
    congr 1
    refine Finset.image_congr fun u hu ↦ ?_
    rw [← hpool] at hu
    have hu' := Finset.mem_filter.mp hu
    rw [hs_pool u hu'.1 hu'.2]
  have hact_eq : ∀ τ : ℝ,
      sgsActiveSet P w done₁ start₁ v τ = sgsActiveSet P w done₂ start₂ v τ := by
    intro τ; ext u
    simp only [sgsActiveSet, @Finset.mem_filter _ _ (Classical.decPred _)]
    have hmem_iff : u ∈ done₁ ∧ w.pool u = w.pool v ↔ u ∈ done₂ ∧ w.pool u = w.pool v := by
      simpa only [Finset.mem_filter] using Finset.ext_iff.mp hpool u
    refine ⟨fun ⟨hd1, hp, h1, h2⟩ ↦ ?_, fun ⟨hd2, hp, h1, h2⟩ ↦ ?_⟩
    · rw [hs_pool u hd1 hp] at h1 h2; exact ⟨(hmem_iff.mp ⟨hd1, hp⟩).1, hp, h1, h2⟩
    · have hd1 := (hmem_iff.mpr ⟨hd2, hp⟩).1
      rw [← hs_pool u hd1 hp] at h1 h2; exact ⟨hd1, hp, h1, h2⟩
  have hfeas_eq : sgsFeasTimes P w done₁ start₁ v = sgsFeasTimes P w done₂ start₂ v := by
    dsimp only [sgsFeasTimes]; rw [hcand_eq]; congr 1; ext τ; simp only [hlb_eq, hact_eq]
  simp only [sgsTaskStart, hfeas_eq, hlb_eq]

/-- Execute the serial schedule generation scheme along a given task list `order`, assigning
each task its earliest feasible start time on its prescribed pool `w.pool v`. -/
noncomputable def sgsRunOfTrace [DecidableEq C] (P : Problem V C r)
    (w : ScheduleOrder V C) (order : List V) : Schedule V C where
  start :=
    (order.foldl
      (fun (st : Finset V × (V → ℝ)) (v : V) ↦
        let t_dep := Finset.fold max 0 (fun u ↦ st.2 u + P.actualTime u (w.pool u))
          (@Finset.filter V (fun u ↦ P.dag.Adj u v) (Classical.decPred _) st.1)
        let t_cur := Finset.fold max 0 st.2 (st.1.filter fun u ↦ w.pool u = w.pool v)
        let τ₀ := max t_cur t_dep
        let candTimes : Finset ℝ :=
          insert τ₀ ((st.1.filter fun u ↦ w.pool u = w.pool v).image
            fun u ↦ st.2 u + P.actualTime u (w.pool u))
        let feasTimes : Finset ℝ :=
          @Finset.filter ℝ
            (fun τ ↦ τ₀ ≤ τ ∧
              ∀ l : Fin r, P.demand v l +
                ∑ u ∈ (@Finset.filter V
                  (fun u ↦ w.pool u = w.pool v ∧ st.2 u ≤ τ ∧
                    τ < st.2 u + P.actualTime u (w.pool u))
                  (Classical.decPred _) st.1),
                  P.demand u l ≤ P.capacity (w.pool v) l)
            (Classical.decPred _) candTimes
        let τ := if hne : feasTimes.Nonempty then feasTimes.min' hne else τ₀
        (@insert V (Finset V) (@Finset.instInsert V (Classical.decEq V)) v st.1,
          fun u ↦ @ite ℝ (u = v) (Classical.decEq V u v) τ (st.2 u)))
      (∅, fun _ ↦ 0)).2
  pool := w.pool

private noncomputable def sgsRunStep [DecidableEq V] [DecidableEq C]
    (P : Problem V C r) (w : ScheduleOrder V C)
    (st : Finset V × (V → ℝ)) (v : V) : Finset V × (V → ℝ) :=
  let τ := sgsTaskStart P w st.1 st.2 v
  (insert v st.1, fun u ↦ if u = v then τ else st.2 u)

private noncomputable def sgsRunOfTraceAux [DecidableEq V] [DecidableEq C]
    (P : Problem V C r) (w : ScheduleOrder V C) (order : List V) : Schedule V C where
  start := (order.foldl (sgsRunStep P w) (∅, fun _ ↦ 0)).2
  pool := w.pool

private lemma sgsRunOfTrace_eq_aux [DecidableEq V] [DecidableEq C]
    (P : Problem V C r) (w : ScheduleOrder V C) (order : List V) :
    sgsRunOfTrace P w order = sgsRunOfTraceAux P w order := by
  let step : Finset V × (V → ℝ) → V → Finset V × (V → ℝ) := fun st v ↦
    let τ := sgsTaskStart P w st.1 st.2 v
    (@insert V (Finset V) (@Finset.instInsert V (Classical.decEq V)) v st.1,
      fun u ↦ @ite ℝ (u = v) (Classical.decEq V u v) τ (st.2 u))
  have hfold : ∀ (l : List V) (st₁ st₂ : Finset V × (V → ℝ)),
      st₁.1 = st₂.1 → st₁.2 = st₂.2 →
      (l.foldl step st₁).1 = (l.foldl (sgsRunStep P w) st₂).1 ∧
      (l.foldl step st₁).2 = (l.foldl (sgsRunStep P w) st₂).2 := by
    intro l
    induction l with
    | nil => intro st₁ st₂ h1 h2; exact ⟨h1, h2⟩
    | cons a l ih =>
      intro st₁ st₂ h1 h2
      rw [List.foldl_cons, List.foldl_cons]
      apply ih
      · ext u; simp only [step, sgsRunStep, Finset.mem_insert, h1]
      · ext u; simp only [step, sgsRunStep, h1, h2]
  ext v
  · exact congrFun (hfold order (∅, fun _ ↦ 0) (∅, fun _ ↦ 0) rfl rfl).2 v
  · rfl

@[simp] theorem sgsRunOfTrace_pool [DecidableEq C] (P : Problem V C r)
    (w : ScheduleOrder V C) (order : List V) :
    (sgsRunOfTrace P w order).pool = w.pool := by
  rw [sgsRunOfTrace]

private lemma foldl_sgsRunStep_fst [DecidableEq V] [DecidableEq C]
    (P : Problem V C r) (w : ScheduleOrder V C) (l : List V) (st : Finset V × (V → ℝ)) :
    (l.foldl (sgsRunStep P w) st).1 = l.toFinset ∪ st.1 := by
  induction l generalizing st with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons, ih]
    ext u; simp [sgsRunStep]

private lemma foldl_sgsRunStep_snd_of_notMem [DecidableEq V] [DecidableEq C]
    (P : Problem V C r) (w : ScheduleOrder V C) {l : List V} {u : V} (hu : u ∉ l)
    (st : Finset V × (V → ℝ)) :
    (l.foldl (sgsRunStep P w) st).2 u = st.2 u := by
  induction l generalizing st with
  | nil => rfl
  | cons a l ih =>
    rw [List.mem_cons, not_or] at hu
    rw [List.foldl_cons, ih hu.2]
    simp [sgsRunStep, hu.1]

private lemma sgsRunOfTraceAux_start_of_append [DecidableEq V] [DecidableEq C]
    (P : Problem V C r) (w : ScheduleOrder V C) {l₁ l₂ : List V} {v : V}
    (hnd : (l₁ ++ v :: l₂).Nodup) :
    (sgsRunOfTraceAux P w (l₁ ++ v :: l₂)).start v =
      sgsTaskStart P w l₁.toFinset (sgsRunOfTraceAux P w (l₁ ++ v :: l₂)).start v := by
  have hdisj := (List.nodup_append.mp hnd).2.2
  have hv_not_l2 : v ∉ l₂ := (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1
  let st₁ := l₁.foldl (sgsRunStep P w) (∅, fun _ ↦ 0)
  have hfst : st₁.1 = l₁.toFinset := by
    simpa using foldl_sgsRunStep_fst P w l₁ (∅, fun _ ↦ 0)
  have hstart_v : (sgsRunOfTraceAux P w (l₁ ++ v :: l₂)).start v =
      sgsTaskStart P w l₁.toFinset st₁.2 v := by
    change ((l₁ ++ v :: l₂).foldl (sgsRunStep P w) (∅, fun _ ↦ 0)).2 v = _
    rw [List.foldl_append, List.foldl_cons, foldl_sgsRunStep_snd_of_notMem P w hv_not_l2]
    simp [sgsRunStep, st₁, hfst]
  rw [hstart_v]
  refine sgsTaskStart_congr P w v rfl rfl (fun u hu _ ↦ ?_) (fun u hu _ ↦ ?_)
  · have hu_not : u ∉ v :: l₂ := fun hmem ↦ hdisj u (List.mem_toFinset.mp hu) u hmem rfl
    change st₁.2 u = ((l₁ ++ v :: l₂).foldl (sgsRunStep P w) (∅, fun _ ↦ 0)).2 u
    rw [List.foldl_append, foldl_sgsRunStep_snd_of_notMem P w hu_not]
  · have hu_not : u ∉ v :: l₂ := fun hmem ↦ hdisj u (List.mem_toFinset.mp hu) u hmem rfl
    change st₁.2 u = ((l₁ ++ v :: l₂).foldl (sgsRunStep P w) (∅, fun _ ↦ 0)).2 u
    rw [List.foldl_append, foldl_sgsRunStep_snd_of_notMem P w hu_not]

private lemma getElem_append_cons_right {α : Type*} (l₁ l₂ : List α) (v : α) (k : ℕ)
    (hk : k < l₂.length) :
    (l₁ ++ v :: l₂)[l₁.length + (k + 1)]'(by simp; omega) = l₂[k] := by
  rw [List.getElem_append_right (Nat.le_add_right l₁.length (k + 1))]
  simp

private lemma isSGSTrace_mem_prefix_of_adj [Fintype V] {P : Problem V C r}
    {w : ScheduleOrder V C} (hacyc : (augmentedDigraph P w).IsAcyclic) {l₁ l₂ : List V} {u v : V}
    (htrace : IsSGSTrace P w (l₁ ++ v :: l₂)) (hadj : (augmentedDigraph P w).Adj u v) :
    u ∈ l₁ := by
  have hmem := htrace.mem u
  rw [List.mem_append, List.mem_cons] at hmem
  rcases hmem with hu | rfl | hu
  · exact hu
  · exact (hacyc _ (.single hadj)).elim
  · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hu
    have hnot := htrace.not_adj (i := ⟨l₁.length, by simp⟩)
      (j := ⟨l₁.length + (k + 1), by simp; omega⟩) (Fin.mk_lt_mk.mpr (by omega))
    simp only [List.get_eq_getElem, List.getElem_append_right (Nat.le_refl l₁.length),
      Nat.sub_self, List.getElem_cons_zero, getElem_append_cons_right l₁ l₂ v k hk] at hnot
    exact (hnot hadj).elim

private lemma isSGSTrace_not_adj_of_mem_prefix [Fintype V] {P : Problem V C r}
    {w : ScheduleOrder V C} {l₁ l₂ : List V} {u v : V}
    (htrace : IsSGSTrace P w (l₁ ++ v :: l₂)) (hu : u ∈ l₁) :
    ¬ (augmentedDigraph P w).Adj v u := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hu
  have hnot := htrace.not_adj (i := ⟨k, by simp; omega⟩) (j := ⟨l₁.length, by simp⟩)
    (Fin.mk_lt_mk.mpr hk)
  simpa [List.getElem_append_left hk] using hnot

private lemma isSGSTrace_prefix_filters [Fintype V] [DecidableEq V] [DecidableEq C]
    {P : Problem V C r} {w : ScheduleOrder V C} (hw : IsFeasibleOrder P w) {l₁ l₂ : List V} {v : V}
    (htrace : IsSGSTrace P w (l₁ ++ v :: l₂)) :
    (@Finset.filter V (fun u ↦ P.dag.Adj u v) (Classical.decPred _) l₁.toFinset) =
      (@Finset.filter V (fun u ↦ P.dag.Adj u v) (Classical.decPred _) Finset.univ) ∧
    (l₁.toFinset.filter fun u ↦ w.pool u = w.pool v) =
      (@Finset.filter V (fun u ↦ poolOrderRel w u v) (Classical.decPred _) Finset.univ) := by
  refine ⟨?_, ?_⟩
  · ext u
    simp only [@Finset.mem_filter _ _ (Classical.decPred _), List.mem_toFinset, Finset.mem_univ,
      true_and]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨isSGSTrace_mem_prefix_of_adj hw.isAcyclic htrace (.inl h), h⟩⟩
  · ext u
    simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_univ, true_and, poolOrderRel_iff]
    refine ⟨fun ⟨hu, hp⟩ ↦ ⟨hp, ?_⟩, fun ⟨hp, hr⟩ ↦
      ⟨isSGSTrace_mem_prefix_of_adj hw.isAcyclic htrace (.inr ⟨hp, hr⟩), hp⟩⟩
    have hnot := isSGSTrace_not_adj_of_mem_prefix htrace hu
    have hne : u ≠ v := by
      have hv_not := (List.nodup_append.mp htrace.nodup).2.2
      exact fun heq ↦ hv_not u hu v List.mem_cons_self heq
    have hneq_r : w.rank u ≠ w.rank v :=
      fun hr ↦ hne (hw.isScheduleOrder.eq_of_pool_eq_of_rank_eq hp hr)
    rcases lt_or_gt_of_ne hneq_r with hlt | hgt
    · exact hlt
    · exact (hnot (.inr ⟨hp.symm, hgt⟩)).elim

/-- Choice-confluence of the serial schedule generation scheme: for any feasible schedule order
`w`, any two valid SGS traces produce the exact same schedule. -/
theorem sgsRunOfTrace_eq [Fintype V] [DecidableEq C] {P : Problem V C r} {w : ScheduleOrder V C}
    (hw : IsFeasibleOrder P w) {order₁ order₂ : List V}
    (h₁ : IsSGSTrace P w order₁) (h₂ : IsSGSTrace P w order₂) :
    sgsRunOfTrace P w order₁ = sgsRunOfTrace P w order₂ := by
  classical
  rw [sgsRunOfTrace_eq_aux, sgsRunOfTrace_eq_aux]
  obtain ⟨σ, hσ⟩ := Digraph.isAcyclic_iff_exists_equiv_fin.mp hw.isAcyclic
  have hmain : ∀ (n : ℕ) (v : V), (σ v).1 = n →
      (sgsRunOfTraceAux P w order₁).start v = (sgsRunOfTraceAux P w order₂).start v := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro v hv
      obtain ⟨l₁, r₁, rfl⟩ := List.append_of_mem (h₁.mem v)
      obtain ⟨l₂, r₂, rfl⟩ := List.append_of_mem (h₂.mem v)
      rw [sgsRunOfTraceAux_start_of_append P w h₁.nodup,
        sgsRunOfTraceAux_start_of_append P w h₂.nodup]
      obtain ⟨hdep₁, hpool₁⟩ := isSGSTrace_prefix_filters hw h₁
      obtain ⟨hdep₂, hpool₂⟩ := isSGSTrace_prefix_filters hw h₂
      refine sgsTaskStart_congr P w v (hdep₁.trans hdep₂.symm) (hpool₁.trans hpool₂.symm)
        (fun u _ hdag ↦ ?_) (fun u hu hp ↦ ?_)
      · exact ih (σ u).1 (hv ▸ Fin.lt_def.mp (hσ (.inl hdag))) u rfl
      · have hrel : poolOrderRel w u v := by
          have hu' : u ∈ l₁.toFinset.filter (fun z ↦ w.pool z = w.pool v) :=
            Finset.mem_filter.mpr ⟨hu, hp⟩
          rw [hpool₁] at hu'
          exact ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hu').2
        exact ih (σ u).1 (hv ▸ Fin.lt_def.mp (hσ (.inr hrel))) u rfl
  ext v
  · exact hmain (σ v).1 v rfl
  · rfl

private lemma isSGSTrace_map_finRange_symm [Fintype V] {P : Problem V C r}
    {w : ScheduleOrder V C} (σ : V ≃ Fin (Fintype.card V))
    (hσ : ∀ ⦃u v : V⦄, (augmentedDigraph P w).Adj u v → σ u < σ v) :
    IsSGSTrace P w ((List.finRange (Fintype.card V)).map σ.symm) := by
  refine ⟨(List.nodup_finRange (Fintype.card V)).map σ.symm.injective, by simp,
    fun i j hij hadj ↦ ?_⟩
  have hlt := hσ hadj
  simp only [List.get_eq_getElem, List.getElem_map, List.getElem_finRange, Equiv.apply_symm_apply]
    at hlt
  exact Nat.lt_asymm (Fin.lt_def.mp hij) (Fin.lt_def.mp hlt)

/-- Canonical serial schedule generation scheme `S_SGS(w)`: when `w` is a feasible schedule
order (`IsFeasibleOrder P w`), executes `sgsRunOfTrace P w` along the canonical topological
ordering induced by `augmentedDigraph P w`; otherwise returns the zero-start schedule
`⟨fun _ ↦ 0, w.pool⟩`. -/
noncomputable def sgsSchedule [Fintype V] [DecidableEq C]
    (P : Problem V C r) (w : ScheduleOrder V C) : Schedule V C :=
  @dite (Schedule V C) (IsFeasibleOrder P w) (Classical.propDecidable _)
    (fun hw ↦
      let σ := Classical.choose (Digraph.isAcyclic_iff_exists_equiv_fin.mp hw.isAcyclic)
      sgsRunOfTrace P w ((List.finRange (Fintype.card V)).map σ.symm))
    (fun _ ↦ ⟨fun _ ↦ 0, w.pool⟩)

lemma sgsSchedule_def [Fintype V] [DecidableEq C]
    (P : Problem V C r) (w : ScheduleOrder V C) :
    sgsSchedule P w =
      @dite (Schedule V C) (IsFeasibleOrder P w) (Classical.propDecidable _)
        (fun hw ↦
          let σ := Classical.choose (Digraph.isAcyclic_iff_exists_equiv_fin.mp hw.isAcyclic)
          sgsRunOfTrace P w ((List.finRange (Fintype.card V)).map σ.symm))
        (fun _ ↦ ⟨fun _ ↦ 0, w.pool⟩) := by
  rw [sgsSchedule]

@[simp] theorem sgsSchedule_pool [Fintype V] [DecidableEq C]
    (P : Problem V C r) (w : ScheduleOrder V C) :
    (sgsSchedule P w).pool = w.pool := by
  rw [sgsSchedule_def]
  split_ifs <;> rfl

/-- For every feasible schedule order `w` and every valid SGS trace `order`, `sgsSchedule P w`
coincides with `sgsRunOfTrace P w order`. -/
theorem sgsSchedule_eq_sgsRunOfTrace [Fintype V] [DecidableEq C]
    {P : Problem V C r} {w : ScheduleOrder V C} (hw : IsFeasibleOrder P w) {order : List V}
    (horder : IsSGSTrace P w order) :
    sgsSchedule P w = sgsRunOfTrace P w order := by
  rw [sgsSchedule_def]
  split
  · rename_i hw'
    let σ := Classical.choose (Digraph.isAcyclic_iff_exists_equiv_fin.mp hw'.isAcyclic)
    have hσ := Classical.choose_spec (Digraph.isAcyclic_iff_exists_equiv_fin.mp hw'.isAcyclic)
    exact sgsRunOfTrace_eq hw' (isSGSTrace_map_finRange_symm σ hσ) horder
  · contradiction

private lemma exists_sgsTrace_and_schedule_eq [Fintype V] [DecidableEq V] [DecidableEq C]
    {P : Problem V C r} {w : ScheduleOrder V C} (hw : IsFeasibleOrder P w) :
    ∃ (σ : V ≃ Fin (Fintype.card V)) (order : List V),
      (∀ ⦃u v : V⦄, (augmentedDigraph P w).Adj u v → σ u < σ v) ∧
      IsSGSTrace P w order ∧
      sgsSchedule P w = sgsRunOfTraceAux P w order := by
  obtain ⟨σ, hσ⟩ := Digraph.isAcyclic_iff_exists_equiv_fin.mp hw.isAcyclic
  let order := (List.finRange (Fintype.card V)).map σ.symm
  have htrace := isSGSTrace_map_finRange_symm σ hσ
  exact ⟨σ, order, hσ, htrace, (sgsSchedule_eq_sgsRunOfTrace hw htrace).trans
    (sgsRunOfTrace_eq_aux P w order)⟩

private lemma sgsRunOfTraceAux_start_eq [DecidableEq V] [DecidableEq C]
    (P : Problem V C r) (w : ScheduleOrder V C) {order : List V} (hnd : order.Nodup) (v : V)
    (hv : v ∈ order) :
    ∃ l₁ l₂ : List V, order = l₁ ++ v :: l₂ ∧ (l₁ ++ v :: l₂).Nodup ∧
      (sgsRunOfTraceAux P w order).start v =
        sgsTaskStart P w l₁.toFinset (sgsRunOfTraceAux P w order).start v := by
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hv
  exact ⟨l₁, l₂, rfl, hnd, sgsRunOfTraceAux_start_of_append P w hnd⟩

private lemma sgsRunOfTraceAux_isFeasibleSchedule [Fintype V] [DecidableEq V] [DecidableEq C]
    {P : Problem V C r} {w : ScheduleOrder V C} (hP : P.IsWellFormed) (hw : IsFeasibleOrder P w)
    {order : List V} (htrace : IsSGSTrace P w order) :
    IsFeasibleSchedule P (sgsRunOfTraceAux P w order) := by
  refine ⟨fun u v hdag ↦ ?_, fun τ _ c l ↦ ?_, fun v ↦ (hw.isScheduleOrder.compatible v).2,
    fun v ↦ ?_⟩
  · obtain ⟨l₁, l₂, hord, hnd, hv_start⟩ :=
      sgsRunOfTraceAux_start_eq P w htrace.nodup v (htrace.mem v)
    have htr' : IsSGSTrace P w (l₁ ++ v :: l₂) := hord ▸ htrace
    have hu_l1 : u ∈ l₁ := isSGSTrace_mem_prefix_of_adj hw.isAcyclic htr' (.inl hdag)
    have hu_filt : u ∈ @Finset.filter V (fun z ↦ P.dag.Adj z v) (Classical.decPred _)
        l₁.toFinset :=
      (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨List.mem_toFinset.mpr hu_l1, hdag⟩
    let st := (sgsRunOfTraceAux P w order).start
    change st v = sgsTaskStart P w l₁.toFinset st v at hv_start
    have hle1 : st u + P.actualTime u (w.pool u) ≤ sgsDepTime P w l₁.toFinset st v :=
      le_fold_max_zero (fun z ↦ st z + P.actualTime z (w.pool z)) _ hu_filt
    have hle2 : sgsDepTime P w l₁.toFinset st v ≤ sgsLowerBound P w l₁.toFinset st v :=
      le_max_right _ _
    have hle3 := sgsLowerBound_le_sgsTaskStart P w l₁.toFinset st v
    rw [Schedule.endTime_def]
    change st u + P.actualTime u (w.pool u) ≤ st v
    linarith
  · let S := runningTasks P (sgsRunOfTraceAux P w order) τ c
    let st := (sgsRunOfTraceAux P w order).start
    rcases S.eq_empty_or_nonempty with hemp | hne
    · change ∑ u ∈ S, P.demand u l ≤ P.capacity c l
      rw [hemp, Finset.sum_empty]; exact hP.capacity_nonneg c l
    · obtain ⟨v, hvS, hvmax⟩ := Finset.exists_max_image S (fun u ↦ order.idxOf u) hne
      have hv_run := (mem_runningTasks P (sgsRunOfTraceAux P w order) τ c v).mp hvS
      have hvc : w.pool v = c := hv_run.1
      obtain ⟨l₁, l₂, hord, hnd, hv_start⟩ :=
        sgsRunOfTraceAux_start_eq P w htrace.nodup v (htrace.mem v)
      change st v = sgsTaskStart P w l₁.toFinset st v at hv_start
      have hsub : S ⊆ insert v (sgsActiveSet P w l₁.toFinset st v (st v)) := by
        intro u huS
        rcases eq_or_ne u v with rfl | huv
        · exact Finset.mem_insert_self u _
        · apply Finset.mem_insert_of_mem
          have hu_run := (mem_runningTasks P (sgsRunOfTraceAux P w order) τ c u).mp huS
          have hu_l1 : u ∈ l₁ := by
            have hu_mem : u ∈ l₁ ++ v :: l₂ := hord ▸ htrace.mem u
            rw [List.mem_append, List.mem_cons] at hu_mem
            rcases hu_mem with hu1 | rfl | hu2
            · exact hu1
            · exact (huv rfl).elim
            · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hu2
              have hu_idx : order.idxOf l₂[k] = l₁.length + (k + 1) := by
                rw [hord]
                have hu_get : (l₁ ++ v :: l₂)[l₁.length + (k + 1)]'(by simp; omega) = l₂[k] :=
                  getElem_append_cons_right l₁ l₂ v k hk
                have hidx := hnd.idxOf_getElem (l₁.length + (k + 1)) (by simp; omega)
                rwa [hu_get] at hidx
              have hv_idx : order.idxOf v = l₁.length := by
                rw [hord]
                have hidx := hnd.idxOf_getElem l₁.length (by simp)
                simpa using hidx
              have hle := hvmax l₂[k] huS
              omega
          have hup : w.pool u = w.pool v := hu_run.1.trans hvc.symm
          have hu_filt : u ∈ l₁.toFinset.filter (fun z ↦ w.pool z = w.pool v) :=
            Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hu_l1, hup⟩
          have hu_le : st u ≤ st v := by
            have h1 : st u ≤ sgsPoolTime w l₁.toFinset st v := le_fold_max_zero _ _ hu_filt
            have h2 : sgsPoolTime w l₁.toFinset st v ≤ sgsLowerBound P w l₁.toFinset st v :=
              le_max_left _ _
            have h3 := sgsLowerBound_le_sgsTaskStart P w l₁.toFinset st v
            linarith
          have hu_gt : st v < st u + P.actualTime u (w.pool u) := by
            have hlt := hu_run.2.2
            rw [Schedule.endTime_def] at hlt
            change τ < st u + P.actualTime u (w.pool u) at hlt
            linarith [hv_run.2.1]
          exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
            ⟨List.mem_toFinset.mpr hu_l1, hup, hu_le, hu_gt⟩
      have hv_not : v ∉ sgsActiveSet P w l₁.toFinset st v (st v) := by
        intro hmem
        have hv_l1 : v ∈ l₁ :=
          List.mem_toFinset.mp ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hmem).1
        exact (List.nodup_append.mp hnd).2.2 v hv_l1 v List.mem_cons_self rfl
      have hfeas_v := sgsTaskStart_mem_feasTimes P w l₁.toFinset st v
        (hw.isScheduleOrder.compatible v).1
      have hcap_v := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hfeas_v).2.2 l
      rw [← hv_start] at hcap_v
      have hsum_le : ∑ u ∈ S, P.demand u l ≤
          ∑ u ∈ insert v (sgsActiveSet P w l₁.toFinset st v (st v)), P.demand u l :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ ↦ hP.demand_nonneg z l
      rw [Finset.sum_insert hv_not] at hsum_le
      change ∑ u ∈ S, P.demand u l ≤ P.capacity c l
      rw [← hvc]
      exact hsum_le.trans hcap_v
  · obtain ⟨l₁, l₂, _, _, hv_start⟩ :=
      sgsRunOfTraceAux_start_eq P w htrace.nodup v (htrace.mem v)
    let st := (sgsRunOfTraceAux P w order).start
    change st v = sgsTaskStart P w l₁.toFinset st v at hv_start
    have h0 : 0 ≤ sgsPoolTime w l₁.toFinset st v := zero_le_fold_max_zero _ _
    have h1 : sgsPoolTime w l₁.toFinset st v ≤ sgsLowerBound P w l₁.toFinset st v :=
      le_max_left _ _
    have h2 := sgsLowerBound_le_sgsTaskStart P w l₁.toFinset st v
    linarith

/-- **Proposition 3 (`\label{pro:SGS-well-defined}`, feasibility)**: on a well-formed scheduling
instance `P`, `sgsSchedule P w` is a feasible schedule (`IsFeasibleSchedule P`) for every
feasible schedule order `w`. -/
theorem isFeasibleSchedule_sgsSchedule [Fintype V] [DecidableEq C]
    {P : Problem V C r} {w : ScheduleOrder V C} (hP : P.IsWellFormed) (hw : IsFeasibleOrder P w) :
    IsFeasibleSchedule P (sgsSchedule P w) := by
  classical
  obtain ⟨_, order, _, htrace, hsched⟩ := exists_sgsTrace_and_schedule_eq hw
  rw [hsched]
  exact sgsRunOfTraceAux_isFeasibleSchedule hP hw htrace

/-- **Proposition 3 (`\label{pro:SGS-well-defined}`, order compatibility)**: for every feasible
schedule order `w`, `sgsSchedule P w` is order-compatible with `w` (`IsOrderCompatible`). -/
theorem isOrderCompatible_sgsSchedule [Fintype V] [DecidableEq C]
    {P : Problem V C r} {w : ScheduleOrder V C} (hw : IsFeasibleOrder P w) :
    IsOrderCompatible (sgsSchedule P w) w := by
  classical
  refine ⟨fun z ↦ congrFun (sgsSchedule_pool P w) z, fun u v hp hr ↦ ?_⟩
  obtain ⟨_, order, _, htrace, hsched⟩ := exists_sgsTrace_and_schedule_eq hw
  rw [hsched]
  obtain ⟨l₁, l₂, hord, _, hv_start⟩ :=
    sgsRunOfTraceAux_start_eq P w htrace.nodup v (htrace.mem v)
  have htr' : IsSGSTrace P w (l₁ ++ v :: l₂) := hord ▸ htrace
  have hu_l1 : u ∈ l₁ := isSGSTrace_mem_prefix_of_adj hw.isAcyclic htr' (.inr ⟨hp, hr⟩)
  have hu_filt : u ∈ l₁.toFinset.filter (fun z ↦ w.pool z = w.pool v) :=
    Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hu_l1, hp⟩
  have h1 : (sgsRunOfTraceAux P w order).start u ≤
      sgsPoolTime w l₁.toFinset (sgsRunOfTraceAux P w order).start v :=
    le_fold_max_zero _ _ hu_filt
  have h2 : sgsPoolTime w l₁.toFinset (sgsRunOfTraceAux P w order).start v ≤
      sgsLowerBound P w l₁.toFinset (sgsRunOfTraceAux P w order).start v := le_max_left _ _
  have h3 := sgsLowerBound_le_sgsTaskStart P w l₁.toFinset
    (sgsRunOfTraceAux P w order).start v
  linarith

/-- **Proposition 3 (`\label{pro:SGS-well-defined}`, exact `extractOrder` inversion under strict
start times)**: if tasks assigned to the same pool receive pairwise distinct start times in
`sgsSchedule P w`, then `extractOrder (sgsSchedule P w) = w`. -/
theorem extractOrder_sgsSchedule_eq_of_strict [Fintype V] [DecidableEq V] [DecidableEq C]
    [LinearOrder V] {P : Problem V C r} {w : ScheduleOrder V C} (hw : IsFeasibleOrder P w)
    (hstrict : ∀ u v : V, u ≠ v → w.pool u = w.pool v →
      (sgsSchedule P w).start u ≠ (sgsSchedule P w).start v) :
    extractOrder (sgsSchedule P w) = w :=
  extractOrder_eq_of_isOrderCompatible_of_strict hw.isScheduleOrder
    (isOrderCompatible_sgsSchedule hw) hstrict

/-- Under pairwise resource conflict on each pool (`P.capacity (w.pool u) l < P.demand u l +
P.demand v l`), same-pool tasks cannot overlap in `sgsSchedule P w`, so
`extractOrder (sgsSchedule P w) = w`. -/
theorem extractOrder_sgsSchedule_eq_of_pairwise_conflict [Fintype V] [DecidableEq V] [DecidableEq C]
    [LinearOrder V] {P : Problem V C r} {w : ScheduleOrder V C} (hP : P.IsWellFormed)
    (hw : IsFeasibleOrder P w)
    (hconf : ∀ u v : V, u ≠ v → w.pool u = w.pool v →
      ∃ l : Fin r, P.capacity (w.pool u) l < P.demand u l + P.demand v l) :
    extractOrder (sgsSchedule P w) = w := by
  refine extractOrder_sgsSchedule_eq_of_strict hw fun u v hne hp heq ↦ ?_
  obtain ⟨l, hlt⟩ := hconf u v hne hp
  have hx := isFeasibleSchedule_sgsSchedule hP hw
  let τ := (sgsSchedule P w).start u
  let c := w.pool u
  have hu_run : u ∈ runningTasks P (sgsSchedule P w) τ c := by
    rw [mem_runningTasks]
    refine ⟨congrFun (sgsSchedule_pool P w) u, le_rfl, ?_⟩
    rw [Schedule.endTime_def, congrFun (sgsSchedule_pool P w) u]
    linarith [P.actualTime_pos (hP.baseTime_pos u) ((hw.isScheduleOrder.compatible u).2)]
  have hv_run : v ∈ runningTasks P (sgsSchedule P w) τ c := by
    rw [mem_runningTasks]
    refine ⟨(congrFun (sgsSchedule_pool P w) v).trans hp.symm, heq.ge, ?_⟩
    rw [Schedule.endTime_def, congrFun (sgsSchedule_pool P w) v]
    have hact := P.actualTime_pos (hP.baseTime_pos v) ((hw.isScheduleOrder.compatible v).2)
    change τ < (sgsSchedule P w).start v + P.actualTime v (w.pool v)
    linarith [heq]
  have hsub : ({u, v} : Finset V) ⊆ runningTasks P (sgsSchedule P w) τ c := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hu_run
    · rw [Finset.mem_singleton.mp hz]; exact hv_run
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ ↦ hP.demand_nonneg z l
  rw [Finset.sum_pair hne] at hsum
  have hcap := hx.cap (hx.start_nonneg u) c l
  linarith

/-- Earliest feasible start-time characterization for `sgsSchedule P w`: for any decomposition
`order = l₁ ++ v :: l₂` of a valid SGS trace, `(sgsSchedule P w).start v` is the minimum
candidate time `τ ≥ max (max_{u ∈ l₁, pool u = pool v} start u) (max_{u ∈ l₁, u → v} endTime u)`
in `{τ₀} ∪ {endTime u | u ∈ l₁, pool u = pool v}` satisfying resource capacity for `v` together
with active tasks from `l₁` on `w.pool v`. -/
theorem sgsSchedule_start_char [Fintype V] [DecidableEq V] [DecidableEq C]
    {P : Problem V C r} {w : ScheduleOrder V C} (hw : IsFeasibleOrder P w)
    {l₁ l₂ : List V} {v : V} (htrace : IsSGSTrace P w (l₁ ++ v :: l₂)) :
    let st := (sgsSchedule P w).start
    let τ₀ := max
      (Finset.fold max 0 st (l₁.toFinset.filter fun u ↦ w.pool u = w.pool v))
      (Finset.fold max 0 (fun u ↦ st u + P.actualTime u (w.pool u))
        (@Finset.filter V (fun u ↦ P.dag.Adj u v) (Classical.decPred _) l₁.toFinset))
    let cand : Finset ℝ := insert τ₀ ((l₁.toFinset.filter fun u ↦ w.pool u = w.pool v).image
      fun u ↦ st u + P.actualTime u (w.pool u))
    st v ∈ cand ∧ τ₀ ≤ st v ∧
      (∀ l : Fin r, P.demand v l +
        ∑ u ∈ (@Finset.filter V (fun u ↦ w.pool u = w.pool v ∧ st u ≤ st v ∧
          st v < st u + P.actualTime u (w.pool u)) (Classical.decPred _) l₁.toFinset),
          P.demand u l ≤ P.capacity (w.pool v) l) ∧
      (∀ τ ∈ cand, τ₀ ≤ τ →
        (∀ l : Fin r, P.demand v l +
          ∑ u ∈ (@Finset.filter V (fun u ↦ w.pool u = w.pool v ∧ st u ≤ τ ∧
            τ < st u + P.actualTime u (w.pool u)) (Classical.decPred _) l₁.toFinset),
            P.demand u l ≤ P.capacity (w.pool v) l) →
        st v ≤ τ) := by
  have hsched : sgsSchedule P w = sgsRunOfTraceAux P w (l₁ ++ v :: l₂) :=
    (sgsSchedule_eq_sgsRunOfTrace hw htrace).trans (sgsRunOfTrace_eq_aux P w (l₁ ++ v :: l₂))
  dsimp only
  rw [hsched]
  have hv_start := sgsRunOfTraceAux_start_of_append P w htrace.nodup
  have hfeas := sgsTaskStart_mem_feasTimes P w l₁.toFinset
    (sgsRunOfTraceAux P w (l₁ ++ v :: l₂)).start v (hw.isScheduleOrder.compatible v).1
  have hfeas' := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hfeas
  refine ⟨hv_start ▸ hfeas'.1, hv_start ▸ hfeas'.2.1, hv_start ▸ hfeas'.2.2, ?_⟩
  intro τ hτ_cand hτ_lb hτ_cap
  have hτ_mem : τ ∈ sgsFeasTimes P w l₁.toFinset
      (sgsRunOfTraceAux P w (l₁ ++ v :: l₂)).start v :=
    (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hτ_cand, hτ_lb, hτ_cap⟩
  have hne : (sgsFeasTimes P w l₁.toFinset
      (sgsRunOfTraceAux P w (l₁ ++ v :: l₂)).start v).Nonempty := ⟨τ, hτ_mem⟩
  rw [hv_start, sgsTaskStart]
  split
  · exact Finset.min'_le _ _ hτ_mem
  · exact absurd hne ‹_›

end SerialScheduleGenerationScheme

end Papers.arxiv_2603_23249
