module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ruisong Zhou, Haijun Zou, Li Zhou, Chumin Sun, and Zaiwen Wen, "A Learning Method with
Gap-Aware Generation for Heterogeneous DAG Scheduling", arXiv:2603.23249 (v2),
https://arxiv.org/abs/2603.23249v2. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2603_23249.SerialSGS

/-!
# SGS Event-Time Structure, Monotone Traces, and Schedule Dominance

Formalization of the event-time properties of $S_{\mathrm{SGS}}(w)$, existence of
start-time-monotone topological traces, active completion witnesses for skip steps (Theorem 1(2)),
and componentwise start-time and makespan dominance over order-compatible feasible schedules
(Proposition 5) from Ruisong Zhou, Haijun Zou, Li Zhou, Chumin Sun, and Zaiwen Wen,
*A Learning Method with Gap-Aware Generation for Heterogeneous DAG Scheduling*,
`arXiv:2603.23249v2` (`https://arxiv.org/abs/2603.23249v2`):

- **Event-time properties and monotone traces**: `sgsSchedule_start_eq_zero_or_exists_endTime`,
  `exists_monotone_sgsTrace`, `exists_running_endTime_le_of_lt_start`.
- **Componentwise start-time and makespan dominance (Proposition 5)**:
  `sgsSchedule_dominates_compatible`.

## Main declarations

- `Papers.arxiv_2603_23249.sgsSchedule_start_eq_zero_or_exists_endTime`
- `Papers.arxiv_2603_23249.exists_monotone_sgsTrace`
- `Papers.arxiv_2603_23249.exists_running_endTime_le_of_lt_start`
- `Papers.arxiv_2603_23249.sgsSchedule_dominates_compatible`

## Source correspondence

- `DAG_scheduling-arxiv.tex`:
  - Section 3.4, Proposition 5: `sgsSchedule_dominates_compatible`.
  - Section 4.2, Theorem 1(2) proof (lines 666–700):
    `sgsSchedule_start_eq_zero_or_exists_endTime`, `exists_monotone_sgsTrace`,
    `exists_running_endTime_le_of_lt_start`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2603_23249

open Finset Function Relation

section SGSTraceAndDominance

variable {V C : Type*} {r : ℕ}

private lemma fold_max_zero_le {α : Type*} {f : α → ℝ} {s : Finset α} {b : ℝ}
    (hb : 0 ≤ b) (hf : ∀ u ∈ s, f u ≤ b) : Finset.fold max 0 f s ≤ b := by
  induction s using Finset.cons_induction with
  | empty => simp [hb]
  | cons a s ha ih =>
    rw [Finset.fold_cons ha]
    exact max_le (hf a (Finset.mem_cons_self a s))
      (ih fun u hu ↦ hf u (Finset.mem_cons_of_mem hu))

private lemma fold_max_zero_eq_zero_or_exists {α : Type*} (f : α → ℝ)
    (s : Finset α) : Finset.fold max 0 f s = 0 ∨ ∃ u ∈ s, Finset.fold max 0 f s = f u := by
  induction s using Finset.cons_induction with
  | empty => exact .inl (by simp)
  | cons a s ha ih =>
    rw [Finset.fold_cons ha]
    rcases max_cases (f a) (Finset.fold max 0 f s) with ⟨hmax, _⟩ | ⟨hmax, _⟩
    · exact .inr ⟨a, Finset.mem_cons_self a s, hmax⟩
    · rcases ih with h0 | ⟨u, hu, heq⟩
      · exact .inl (hmax.trans h0)
      · exact .inr ⟨u, Finset.mem_cons_of_mem hu, hmax.trans heq⟩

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

private lemma isSGSTrace_not_adj_of_mem_prefix [Fintype V] {P : Problem V C r}
    {w : ScheduleOrder V C} {l₁ l₂ : List V} {u v : V}
    (htrace : IsSGSTrace P w (l₁ ++ v :: l₂)) (hu : u ∈ l₁) :
    ¬ (augmentedDigraph P w).Adj v u := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hu
  have hnot := htrace.not_adj (i := ⟨k, by simp; omega⟩) (j := ⟨l₁.length, by simp⟩)
    (Fin.mk_lt_mk.mpr hk)
  simpa [List.getElem_append_left hk] using hnot

/-- **Event-time property of SGS**: every task `v` in `sgsSchedule P w` either starts at time `0`
or starts at the completion time `(sgsSchedule P w).endTime P u` of some task `u` with strictly
earlier start time. -/
theorem sgsSchedule_start_eq_zero_or_exists_endTime [Fintype V] [DecidableEq C]
    {P : Problem V C r} {w : ScheduleOrder V C} (hP : P.IsWellFormed) (hw : IsFeasibleOrder P w)
    (v : V) :
    (sgsSchedule P w).start v = 0 ∨
      ∃ u : V, (sgsSchedule P w).start u < (sgsSchedule P w).start v ∧
        (sgsSchedule P w).start v = (sgsSchedule P w).endTime P u := by
  classical
  obtain ⟨σ, hσ⟩ := Digraph.isAcyclic_iff_exists_equiv_fin.mp hw.isAcyclic
  have htrace0 := isSGSTrace_map_finRange_symm σ hσ
  generalize (List.finRange (Fintype.card V)).map σ.symm = order at htrace0
  let st := (sgsSchedule P w).start
  have hmain : ∀ (k : ℕ) (hk : k < order.length),
      st (order[k]) = 0 ∨
        ∃ u : V, st u < st (order[k]) ∧ st (order[k]) = (sgsSchedule P w).endTime P u := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk
      let z := order[k]
      obtain ⟨l₁, l₂, hord⟩ := List.append_of_mem (List.getElem_mem hk)
      have htr' : IsSGSTrace P w (l₁ ++ z :: l₂) := hord ▸ htrace0
      obtain ⟨hz_cand, _, _, _⟩ := sgsSchedule_start_char hw htr'
      rcases Finset.mem_insert.mp hz_cand with hlb | himg
      · rcases max_cases
            (Finset.fold max 0 st (l₁.toFinset.filter fun u ↦ w.pool u = w.pool z))
            (Finset.fold max 0 (fun u ↦ st u + P.actualTime u (w.pool u))
              (@Finset.filter V (fun u ↦ P.dag.Adj u z) (Classical.decPred _) l₁.toFinset))
            with ⟨hmax, _⟩ | ⟨hmax, _⟩
        · have hlb_pool : st z =
              Finset.fold max 0 st (l₁.toFinset.filter fun u ↦ w.pool u = w.pool z) :=
            hlb.trans hmax
          rcases fold_max_zero_eq_zero_or_exists st
              (l₁.toFinset.filter fun u ↦ w.pool u = w.pool z) with h0 | ⟨u, hu, heq⟩
          · exact .inl (hlb_pool.trans h0)
          · have hu_l1 : u ∈ l₁ := List.mem_toFinset.mp (Finset.mem_filter.mp hu).1
            obtain ⟨j, hj, hju⟩ := List.mem_iff_getElem.mp hu_l1
            have hk_len : l₁.length = k := by
              have hidx1 : order.idxOf z = k := htrace0.nodup.idxOf_getElem k hk
              have hidx2 : (l₁ ++ z :: l₂).idxOf z = l₁.length := by
                have htmp := htr'.nodup.idxOf_getElem l₁.length (by simp)
                simpa using htmp
              rw [← hord] at hidx2; omega
            have hj_lt : j < order.length := by omega
            have hj_ord : order[j]'hj_lt = u := by
              rw [← hju]
              have htmp : (l₁ ++ z :: l₂)[j]'(by simp; omega) = l₁[j] :=
                List.getElem_append_left hj
              have hord_get : order[j]'hj_lt = (l₁ ++ z :: l₂)[j]'(by simp; omega) := by congr 1
              exact hord_get.trans htmp
            have hj_lt_k : j < k := by omega
            rcases ih j hj_lt_k hj_lt with hu0 | ⟨u', hlt', heq'⟩
            · rw [hj_ord] at hu0; exact .inl (hlb_pool.trans (heq.trans hu0))
            · rw [hj_ord] at hlt' heq'
              exact .inr ⟨u', hlt'.trans_eq (hlb_pool.trans heq).symm,
                (hlb_pool.trans heq).trans heq'⟩
        · have hlb_dep : st z =
              Finset.fold max 0 (fun u ↦ st u + P.actualTime u (w.pool u))
                (@Finset.filter V (fun u ↦ P.dag.Adj u z) (Classical.decPred _) l₁.toFinset) :=
            hlb.trans hmax
          rcases fold_max_zero_eq_zero_or_exists
              (fun u ↦ st u + P.actualTime u (w.pool u))
              (@Finset.filter V (fun u ↦ P.dag.Adj u z) (Classical.decPred _) l₁.toFinset) with
              h0 | ⟨u, hu, heq⟩
          · exact .inl (hlb_dep.trans h0)
          · have hact := P.actualTime_pos (hP.baseTime_pos u) ((hw.isScheduleOrder.compatible u).2)
            have hend : (sgsSchedule P w).endTime P u = st u + P.actualTime u (w.pool u) := by
              rw [Schedule.endTime_def, sgsSchedule_pool]
            exact .inr ⟨u, by linarith [hlb_dep.trans heq], (hlb_dep.trans heq).trans hend.symm⟩
      · obtain ⟨u, _, heq⟩ := Finset.mem_image.mp himg
        have hact := P.actualTime_pos (hP.baseTime_pos u) ((hw.isScheduleOrder.compatible u).2)
        have hend : (sgsSchedule P w).endTime P u = st u + P.actualTime u (w.pool u) := by
          rw [Schedule.endTime_def, sgsSchedule_pool]
        exact .inr ⟨u, by linarith, heq.symm.trans hend.symm⟩
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp (htrace0.mem v)
  exact hmain k hk

/-- Existence of a start-time-monotone SGS trace: for any well-formed `P` and feasible order `w`,
there exists a valid SGS trace `order` along which start times under `sgsSchedule P w` are
non-decreasing and every positive start time equals the completion time of a strictly earlier
task in `order`. -/
theorem exists_monotone_sgsTrace [Fintype V] [DecidableEq C]
    {P : Problem V C r} {w : ScheduleOrder V C} (hP : P.IsWellFormed)
    (hw : IsFeasibleOrder P w) :
    ∃ order : List V, IsSGSTrace P w order ∧
      (∀ i j : Fin order.length, i < j →
        (sgsSchedule P w).start (order.get i) ≤ (sgsSchedule P w).start (order.get j)) ∧
      (∀ i : Fin order.length, (sgsSchedule P w).start (order.get i) = 0 ∨
        ∃ j : Fin order.length, j < i ∧
          (sgsSchedule P w).start (order.get i) = (sgsSchedule P w).endTime P (order.get j)) := by
  classical
  obtain ⟨σ, hσ⟩ := Digraph.isAcyclic_iff_exists_equiv_fin.mp hw.isAcyclic
  let x := sgsSchedule P w
  let le : V → V → Prop := fun u v ↦ x.start u < x.start v ∨ (x.start u = x.start v ∧ σ u ≤ σ v)
  have htrans : IsTrans V le := ⟨fun a b c hab hbc ↦ by
    rcases hab with h1 | ⟨he1, h1⟩ <;> rcases hbc with h2 | ⟨he2, h2⟩
    · exact .inl (h1.trans h2)
    · exact .inl (he2 ▸ h1)
    · exact .inl (he1 ▸ h2)
    · exact .inr ⟨he1.trans he2, h1.trans h2⟩⟩
  have hantisymm : Std.Antisymm le := ⟨fun a b hab hba ↦ by
    rcases hab with h1 | ⟨he1, h1⟩ <;> rcases hba with h2 | ⟨he2, h2⟩
    · exact (lt_asymm h1 h2).elim
    · linarith
    · linarith
    · exact σ.injective (le_antisymm h1 h2)⟩
  have htotal : Std.Total le := ⟨fun a b ↦ by
    rcases lt_trichotomy (x.start a) (x.start b) with hlt | heq | hgt
    · exact .inl (.inl hlt)
    · rcases le_total (σ a) (σ b) with h1 | h2
      · exact .inl (.inr ⟨heq, h1⟩)
      · exact .inr (.inr ⟨heq.symm, h2⟩)
    · exact .inr (.inl hgt)⟩
  let order := Finset.univ.sort le
  have hnd : order.Nodup := Finset.sort_nodup Finset.univ le
  have hlen : order.length = Fintype.card V := by simp [order]
  have hpair : order.Pairwise le := Finset.pairwise_sort Finset.univ le
  have hle_ij : ∀ i j : Fin order.length, i < j → le (order.get i) (order.get j) := by
    intro i j hij
    rw [List.pairwise_iff_get] at hpair
    exact hpair i j hij
  have hx_feas := isFeasibleSchedule_sgsSchedule hP hw
  have hx_comp := isOrderCompatible_sgsSchedule hw
  have htrace : IsSGSTrace P w order := by
    refine ⟨hnd, hlen, fun i j hij hadj ↦ ?_⟩
    have h1 := hle_ij i j hij
    have hσ_lt : σ (order.get j) < σ (order.get i) := hσ hadj
    have hstart_le : x.start (order.get j) ≤ x.start (order.get i) := by
      rcases hadj with hdag | hpool
      · have hp := hx_feas.prec hdag
        have hact := P.actualTime_pos (hP.baseTime_pos (order.get j))
          (hx_feas.compat_pos (order.get j))
        rw [Schedule.endTime_def] at hp; linarith
      · exact hx_comp.start_le hpool.1 hpool.2
    rcases h1 with hlt | ⟨heq, hσ_le⟩
    · linarith
    · exact not_lt_of_ge hσ_le hσ_lt
  refine ⟨order, htrace, fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · rcases hle_ij i j hij with hlt | ⟨heq, _⟩
    · exact hlt.le
    · exact heq.le
  · rcases sgsSchedule_start_eq_zero_or_exists_endTime hP hw (order.get i) with h0 | ⟨u, hlt, heq⟩
    · exact .inl h0
    · obtain ⟨j, rfl⟩ := List.mem_iff_get.mp (htrace.mem u)
      refine .inr ⟨j, ?_, heq⟩
      by_contra hnot
      push Not at hnot
      rcases eq_or_lt_of_le hnot with rfl | hij
      · exact lt_irrefl _ hlt
      · rcases hle_ij i j hij with h1 | ⟨h2, _⟩ <;> linarith

/-- Active completion-event witness for SGS skip steps: along any start-time-monotone SGS trace,
whenever a non-negative time `t` precedes the start time of `order.get i`, some earlier task
`order.get j` (`j < i`) is running at `t` and completes no later than the start of `order.get i`.
-/
theorem exists_running_endTime_le_of_lt_start [Fintype V] [DecidableEq C]
    {P : Problem V C r} {w : ScheduleOrder V C} (hP : P.IsWellFormed) (hw : IsFeasibleOrder P w)
    {order : List V} (horder : IsSGSTrace P w order)
    (hmono : ∀ i j : Fin order.length, i < j →
      (sgsSchedule P w).start (order.get i) ≤ (sgsSchedule P w).start (order.get j))
    (i : Fin order.length) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t < (sgsSchedule P w).start (order.get i)) :
    ∃ j : Fin order.length, j < i ∧
      (sgsSchedule P w).start (order.get j) ≤ t ∧
      t < (sgsSchedule P w).endTime P (order.get j) ∧
      (sgsSchedule P w).endTime P (order.get j) ≤ (sgsSchedule P w).start (order.get i) := by
  have hx_feas := isFeasibleSchedule_sgsSchedule hP hw
  have hmain : ∀ (n : ℕ) (i : Fin order.length), i.1 = n →
      t < (sgsSchedule P w).start (order.get i) →
      ∃ j : Fin order.length, j < i ∧
        (sgsSchedule P w).start (order.get j) ≤ t ∧
        t < (sgsSchedule P w).endTime P (order.get j) ∧
        (sgsSchedule P w).endTime P (order.get j) ≤ (sgsSchedule P w).start (order.get i) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro i hi hti
      rcases sgsSchedule_start_eq_zero_or_exists_endTime hP hw (order.get i) with
        h0 | ⟨u, hlt, heq⟩
      · linarith
      · obtain ⟨k, rfl⟩ := List.mem_iff_get.mp (horder.mem u)
        have hki : k < i := by
          by_contra hnot; push Not at hnot
          rcases eq_or_lt_of_le hnot with rfl | hik
          · exact lt_irrefl _ hlt
          · exact not_lt_of_ge (hmono i k hik) hlt
        rcases le_or_gt ((sgsSchedule P w).start (order.get k)) t with hle_t | hgt_t
        · exact ⟨k, hki, hle_t, heq ▸ hti, heq.ge⟩
        · obtain ⟨j, hjk, hj1, hj2, hj3⟩ := ih k.1 (hi ▸ Fin.lt_def.mp hki) k rfl hgt_t
          have hact := P.actualTime_pos (hP.baseTime_pos (order.get k))
            (hx_feas.compat_pos (order.get k))
          have hend_k : (sgsSchedule P w).endTime P (order.get k) =
              (sgsSchedule P w).start (order.get k) +
                P.actualTime (order.get k) ((sgsSchedule P w).pool (order.get k)) := rfl
          exact ⟨j, hjk.trans hki, hj1, hj2, by linarith⟩
  exact hmain i.1 i rfl ht

/-- **Proposition 5 (`\label{pro:SGS-oco}`, componentwise start-time and makespan dominance)**:
for any well-formed `P`, feasible schedule order `w`, and feasible schedule `x` order-compatible
with `w`, `sgsSchedule P w` starts every task no later than `x` and achieves makespan at most
`makespan P x`. -/
theorem sgsSchedule_dominates_compatible [Fintype V] [DecidableEq C]
    {P : Problem V C r} {w : ScheduleOrder V C} {x : Schedule V C} (hP : P.IsWellFormed)
    (hw : IsFeasibleOrder P w) (hx : IsFeasibleSchedule P x) (hcomp : IsOrderCompatible x w) :
    (∀ v : V, (sgsSchedule P w).start v ≤ x.start v) ∧
      makespan P (sgsSchedule P w) ≤ makespan P x := by
  classical
  obtain ⟨σ, hσ⟩ := Digraph.isAcyclic_iff_exists_equiv_fin.mp hw.isAcyclic
  have htrace := isSGSTrace_map_finRange_symm σ hσ
  generalize (List.finRange (Fintype.card V)).map σ.symm = order at htrace
  let st := (sgsSchedule P w).start
  have hstart : ∀ v : V, st v ≤ x.start v := by
    have hmain : ∀ (n : ℕ) (v : V), (σ v).1 = n → st v ≤ x.start v := by
      intro n
      induction n using Nat.strongRecOn with
      | ind n ih =>
        intro v hv
        obtain ⟨l₁, l₂, hord⟩ := List.append_of_mem (htrace.mem v)
        have htr' : IsSGSTrace P w (l₁ ++ v :: l₂) := hord ▸ htrace
        obtain ⟨_, _, _, hmin_cand⟩ := sgsSchedule_start_char hw htr'
        have hdep_le :
            Finset.fold max 0 (fun u ↦ st u + P.actualTime u (w.pool u))
              (@Finset.filter V (fun u ↦ P.dag.Adj u v) (Classical.decPred _) l₁.toFinset) ≤
            x.start v := by
          refine fold_max_zero_le (hx.start_nonneg v) fun u hu ↦ ?_
          have hu' := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hu
          have hih := ih (σ u).1 (hv ▸ Fin.lt_def.mp (hσ (.inl hu'.2))) u rfl
          have hp := hx.prec hu'.2
          rw [Schedule.endTime_def, hcomp.pool_eq u] at hp
          linarith
        have hpool_le :
            Finset.fold max 0 st (l₁.toFinset.filter fun u ↦ w.pool u = w.pool v) ≤
            x.start v := by
          refine fold_max_zero_le (hx.start_nonneg v) fun u hu ↦ ?_
          have hu' := Finset.mem_filter.mp hu
          have hu_l1 : u ∈ l₁ := List.mem_toFinset.mp hu'.1
          have hne : u ≠ v := by
            have hv_not := (List.nodup_append.mp htr'.nodup).2.2
            exact fun heq ↦ hv_not u hu_l1 v List.mem_cons_self heq
          have hrank_lt : w.rank u < w.rank v := by
            rcases lt_or_gt_of_ne (fun hr ↦
              hne (hw.isScheduleOrder.eq_of_pool_eq_of_rank_eq hu'.2 hr)) with hlt | hgt
            · exact hlt
            · exact (isSGSTrace_not_adj_of_mem_prefix htr' hu_l1 (.inr ⟨hu'.2.symm, hgt⟩)).elim
          have hih := ih (σ u).1 (hv ▸ Fin.lt_def.mp (hσ (.inr ⟨hu'.2, hrank_lt⟩))) u rfl
          linarith [hcomp.start_le hu'.2 hrank_lt]
        let τ₀ := max
          (Finset.fold max 0 st (l₁.toFinset.filter fun u ↦ w.pool u = w.pool v))
          (Finset.fold max 0 (fun u ↦ st u + P.actualTime u (w.pool u))
            (@Finset.filter V (fun u ↦ P.dag.Adj u v) (Classical.decPred _) l₁.toFinset))
        have hlb_le : τ₀ ≤ x.start v := max_le hpool_le hdep_le
        let cand : Finset ℝ := insert τ₀ ((l₁.toFinset.filter fun u ↦ w.pool u = w.pool v).image
          fun u ↦ st u + P.actualTime u (w.pool u))
        let candLe := @Finset.filter ℝ (fun τ ↦ τ ≤ x.start v) (Classical.decPred _) cand
        have hlb_mem : τ₀ ∈ candLe :=
          (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
            ⟨Finset.mem_insert_self _ _, hlb_le⟩
        have hcandLe_ne : candLe.Nonempty := ⟨_, hlb_mem⟩
        let τStar := candLe.max' hcandLe_ne
        have hτ_mem_cand : τStar ∈ cand :=
          ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp
            (Finset.max'_mem candLe hcandLe_ne)).1
        have hτ_le_x : τStar ≤ x.start v :=
          ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp
            (Finset.max'_mem candLe hcandLe_ne)).2
        have hτ_ge_lb : τ₀ ≤ τStar := Finset.le_max' candLe _ hlb_mem
        have hτ_cap : ∀ l : Fin r, P.demand v l +
            ∑ u ∈ (@Finset.filter V (fun u ↦ w.pool u = w.pool v ∧ st u ≤ τStar ∧
              τStar < st u + P.actualTime u (w.pool u)) (Classical.decPred _) l₁.toFinset),
              P.demand u l ≤ P.capacity (w.pool v) l := by
          intro l
          let actSet := @Finset.filter V (fun u ↦ w.pool u = w.pool v ∧ st u ≤ τStar ∧
            τStar < st u + P.actualTime u (w.pool u)) (Classical.decPred _) l₁.toFinset
          have hsub : insert v actSet ⊆ runningTasks P x (x.start v) (w.pool v) := by
            intro u hu
            rcases Finset.mem_insert.mp hu with huv | hu_act
            · rw [huv, mem_runningTasks]
              refine ⟨hcomp.pool_eq v, le_rfl, ?_⟩
              rw [Schedule.endTime_def]
              linarith [P.actualTime_pos (hP.baseTime_pos v) (hx.compat_pos v)]
            · have hu' := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hu_act
              have hu_l1 : u ∈ l₁ := List.mem_toFinset.mp hu'.1
              have hne : u ≠ v := by
                have hv_not := (List.nodup_append.mp htr'.nodup).2.2
                exact fun heq ↦ hv_not u hu_l1 v List.mem_cons_self heq
              have hrank_lt : w.rank u < w.rank v := by
                rcases lt_or_gt_of_ne (fun hr ↦
                  hne (hw.isScheduleOrder.eq_of_pool_eq_of_rank_eq hu'.2.1 hr)) with hlt | hgt
                · exact hlt
                · exact (isSGSTrace_not_adj_of_mem_prefix htr' hu_l1
                    (.inr ⟨hu'.2.1.symm, hgt⟩)).elim
              have hih := ih (σ u).1 (hv ▸ Fin.lt_def.mp (hσ (.inr ⟨hu'.2.1, hrank_lt⟩))) u rfl
              have hnot_le : ¬ (st u + P.actualTime u (w.pool u) ≤ x.start v) := by
                intro hle_end
                have hend_mem : st u + P.actualTime u (w.pool u) ∈ candLe :=
                  (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
                    ⟨Finset.mem_insert_of_mem (Finset.mem_image.mpr
                      ⟨u, Finset.mem_filter.mpr ⟨hu'.1, hu'.2.1⟩, rfl⟩), hle_end⟩
                linarith [Finset.le_max' candLe _ hend_mem, hu'.2.2.2]
              rw [mem_runningTasks]
              refine ⟨(hcomp.pool_eq u).trans hu'.2.1, hcomp.start_le hu'.2.1 hrank_lt, ?_⟩
              rw [Schedule.endTime_def, hcomp.pool_eq u]
              linarith
          have hv_not : v ∉ actSet := by
            intro hmem
            have hv_l1 : v ∈ l₁ :=
              List.mem_toFinset.mp ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hmem).1
            exact (List.nodup_append.mp htr'.nodup).2.2 v hv_l1 v List.mem_cons_self rfl
          have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub
            fun z _ _ ↦ hP.demand_nonneg z l
          rw [Finset.sum_insert hv_not] at hsum
          exact hsum.trans (hx.cap (hx.start_nonneg v) (w.pool v) l)
        exact (hmin_cand τStar hτ_mem_cand hτ_ge_lb hτ_cap).trans hτ_le_x
    intro v; exact hmain (σ v).1 v rfl
  refine ⟨hstart, ?_⟩
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [makespan_def, makespan_def, dite_eq_right fun ⟨v⟩ ↦ isEmptyElim v,
      dite_eq_right fun ⟨v⟩ ↦ isEmptyElim v]
  · refine (makespan_le_iff P (sgsSchedule P w) (makespan P x)).mpr fun v ↦ ?_
    have hend_le : (sgsSchedule P w).endTime P v ≤ x.endTime P v := by
      rw [Schedule.endTime_def, Schedule.endTime_def, sgsSchedule_pool, hcomp.pool_eq v]
      linarith [hstart v]
    exact hend_le.trans (endTime_le_makespan P x v)

end SGSTraceAndDominance

end Papers.arxiv_2603_23249
