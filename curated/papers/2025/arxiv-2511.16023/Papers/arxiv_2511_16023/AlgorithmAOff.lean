module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nadim A. Mottu, "Real Time Proportional
   Throughput Maximization: How much advance notice should you give your scheduler?",
   arXiv:2511.16023, https://arxiv.org/abs/2511.16023. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_16023.Defs

import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith

/-!
# Algorithm 1 (`code` A_Off): Formal Definition, Validity, and Causality

Faithful event-driven formalization of Algorithm 1 (`code` `A_Off`, `main.tex:130-155`) from
Section 2.1 of Nadim A. Mottu, *"Real Time Proportional Throughput Maximization: How much advance
notice should you give your scheduler?"* (`arXiv:2511.16023`), parameterized by an arbitrary
optimal offline algorithm `Off`.

## Main definitions

- `Papers.arxiv_2511_16023.OfflineOptimalOracle`: an arbitrary optimal offline proportional
  throughput scheduler `Off`.
- `Papers.arxiv_2511_16023.cutoffJob`: release-time cutoff `max J.r L` (`main.tex:149`).
- `Papers.arxiv_2511_16023.AOffState`, `Papers.arxiv_2511_16023.announcementTimes`,
  `Papers.arxiv_2511_16023.commitPlan`, `Papers.arxiv_2511_16023.aOffStep`,
  `Papers.arxiv_2511_16023.aOffRun`: event-driven transition system of Algorithm 1.
- `Papers.arxiv_2511_16023.algorithmAOff`: Algorithm 1 packaged as a genuine valid causal
  `OnlineAlgorithm`.

## Main results

- `Papers.arxiv_2511_16023.offlineOptimalOracle_nonempty`: unconditional existence of an
  optimal offline oracle.
- `Papers.arxiv_2511_16023.aOffRun_valid` and `Papers.arxiv_2511_16023.aOffRun_causal`:
  soundness and online causality of Algorithm 1 for every `OfflineOptimalOracle`.

## References

- Nadim A. Mottu, *Real Time Proportional Throughput Maximization: How much advance notice should
  you give your scheduler?*, `arXiv:2511.16023`.
-/

public section

namespace Papers.arxiv_2511_16023

/-- An arbitrary optimal offline algorithm `Off` for proportional throughput (`main.tex:123-128`):
on every finite job sequence `Js`, `run Js` is a valid schedule attaining `optValue Js`. -/
structure OfflineOptimalOracle where
  /-- Offline schedule returned on `Js`. -/
  run : (Js : List Job) → Fin Js.length → Option ℝ
  /-- Every returned schedule is valid. -/
  valid : ∀ Js, IsValidSchedule Js (run Js)
  /-- Every returned schedule achieves the optimal proportional throughput. -/
  optimal : ∀ Js, scheduleValue Js (run Js) = optValue Js

/-- Unconditional existence of an optimal offline proportional throughput oracle. -/
theorem offlineOptimalOracle_nonempty : Nonempty OfflineOptimalOracle := by
  classical
  exact ⟨⟨fun Js ↦ (exists_optimal_schedule Js).choose,
    fun Js ↦ (exists_optimal_schedule Js).choose_spec.1,
    fun Js ↦ (exists_optimal_schedule Js).choose_spec.2⟩⟩

/-- Cut off a job's release time to `max J.r L` (`main.tex:149`). -/
noncomputable def cutoffJob (L : ℝ) (J : Job) : Job :=
  ⟨J.a, max J.r L, J.p, J.d, J.ha, le_trans J.hr (le_max_left _ _), J.hp, J.hd⟩

theorem cutoffJob_a (L : ℝ) (J : Job) : (cutoffJob L J).a = J.a := by rfl
theorem cutoffJob_r (L : ℝ) (J : Job) : (cutoffJob L J).r = max J.r L := by rfl
theorem cutoffJob_p (L : ℝ) (J : Job) : (cutoffJob L J).p = J.p := by rfl
theorem cutoffJob_d (L : ℝ) (J : Job) : (cutoffJob L J).d = J.d := by rfl

/-- Execution state of Algorithm 1 (`main.tex:133-135`):
- `exec`: jobs already started (immutable once started),
- `busyUntil`: completion time of the latest started job (`0` if none),
- `plan`: current planned schedule `S` for unstarted jobs. -/
@[ext]
structure AOffState (n : ℕ) where
  /-- Jobs already committed to execute and their start times. -/
  exec : Fin n → Option ℝ
  /-- Earliest time at which the machine is free from committed jobs. -/
  busyUntil : ℝ
  /-- Currently planned schedule `S` for unstarted jobs. -/
  plan : Fin n → Option ℝ

/-- Sorted deduplicated list of distinct announcement times occurring in `Js`. -/
noncomputable def announcementTimes (Js : List Job) : List ℝ := by
  classical
  exact (Finset.univ.image fun i : Fin Js.length ↦ (Js[i]).a).sort (· ≤ ·)

theorem mem_announcementTimes_iff {Js : List Job} {x : ℝ} :
    x ∈ announcementTimes Js ↔ ∃ i : Fin Js.length, (Js[i]).a = x := by
  classical
  unfold announcementTimes
  simp only [Finset.mem_sort, Finset.mem_image, Finset.mem_univ, true_and]

theorem announcementTimes_pairwise_lt (Js : List Job) :
    (announcementTimes Js).Pairwise (· < ·) := by
  classical
  have hle : (announcementTimes Js).Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  have hnd : (announcementTimes Js).Nodup := Finset.sort_nodup _ _
  rw [List.Nodup] at hnd
  rw [List.pairwise_iff_getElem] at hle hnd ⊢
  intro i j hi hj hij
  exact lt_of_le_of_ne (hle i j hi hj hij) (hnd i j hi hj hij)

/-- Commit all jobs in `st.plan` whose planned start time satisfies `p s`, updating `exec` and
`busyUntil`. -/
noncomputable def commitPlan (Js : List Job) (st : AOffState Js.length)
    (p : ℝ → Prop) [DecidablePred p] : AOffState Js.length :=
  let newExec : Fin Js.length → Option ℝ := fun i ↦
    match st.exec i with
    | some s => some s
    | none =>
      match st.plan i with
      | some s => if p s then some s else none
      | none => none
  let newBusy : ℝ :=
    (List.finRange Js.length).foldl (fun acc i ↦
      match st.exec i, st.plan i with
      | none, some s => if p s then max acc (s + (Js[i]).p) else acc
      | _, _ => acc) st.busyUntil
  ⟨newExec, newBusy, fun _ ↦ none⟩

theorem commitPlan_exec (Js : List Job) (st : AOffState Js.length)
    (p : ℝ → Prop) [DecidablePred p] (i : Fin Js.length) :
    (commitPlan Js st p).exec i =
      match st.exec i with
      | some s => some s
      | none =>
        match st.plan i with
        | some s => if p s then some s else none
        | none => none := by
  rfl

theorem commitPlan_busyUntil (Js : List Job) (st : AOffState Js.length)
    (p : ℝ → Prop) [DecidablePred p] :
    (commitPlan Js st p).busyUntil =
      (List.finRange Js.length).foldl (fun acc i ↦
        match st.exec i, st.plan i with
        | none, some s => if p s then max acc (s + (Js[i]).p) else acc
        | _, _ => acc) st.busyUntil := by
  rfl

theorem commitPlan_plan (Js : List Job) (st : AOffState Js.length)
    (p : ℝ → Prop) [DecidablePred p] (i : Fin Js.length) :
    (commitPlan Js st p).plan i = none := by
  rfl

/-- Active announced, unstarted, feasible job indices at announcement time `τ` and cutoff `L`. -/
noncomputable def aOffActiveIdx (Js : List Job) (exec : Fin Js.length → Option ℝ)
    (τ L : ℝ) : List (Fin Js.length) := by
  classical
  exact (List.finRange Js.length).filter fun i ↦
    decide ((Js[i]).a ≤ τ ∧ exec i = none ∧ max (Js[i]).r L + (Js[i]).p ≤ (Js[i]).d)

theorem aOffActiveIdx_eq_filter (Js : List Job) (exec : Fin Js.length → Option ℝ)
    (τ L : ℝ) (p : Fin Js.length → Bool)
    (hp : ∀ i : Fin Js.length,
      p i = true ↔ ((Js[i]).a ≤ τ ∧ exec i = none ∧ max (Js[i]).r L + (Js[i]).p ≤ (Js[i]).d)) :
    aOffActiveIdx Js exec τ L = (List.finRange Js.length).filter p := by
  classical
  unfold aOffActiveIdx
  apply List.filter_congr
  intro i _
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  exact (hp i).symm

theorem mem_aOffActiveIdx_iff {Js : List Job} {exec : Fin Js.length → Option ℝ}
    {τ L : ℝ} {i : Fin Js.length} :
    i ∈ aOffActiveIdx Js exec τ L ↔
      (Js[i]).a ≤ τ ∧ exec i = none ∧ max (Js[i]).r L + (Js[i]).p ≤ (Js[i]).d := by
  classical
  unfold aOffActiveIdx
  simp [List.mem_finRange]

theorem aOffActiveIdx_nodup (Js : List Job) (exec : Fin Js.length → Option ℝ) (τ L : ℝ) :
    (aOffActiveIdx Js exec τ L).Nodup := by
  classical
  unfold aOffActiveIdx
  exact (List.nodup_finRange Js.length).filter _

/-- Planned schedule produced by running `off` on `activeIdx` with release cutoff `L`. -/
noncomputable def aOffPlanFromIdx (off : OfflineOptimalOracle) (Js : List Job)
    (activeIdx : List (Fin Js.length)) (L : ℝ) : Fin Js.length → Option ℝ :=
  let activeJobs : List Job := activeIdx.map fun i ↦ cutoffJob L (Js[i])
  fun i ↦
    match activeIdx.idxOf? i with
    | none => none
    | some idx =>
      if h : idx < activeJobs.length then off.run activeJobs ⟨idx, h⟩ else none

theorem aOffPlanFromIdx_apply (off : OfflineOptimalOracle) (Js : List Job)
    (activeIdx : List (Fin Js.length)) (L : ℝ) (i : Fin Js.length) :
    aOffPlanFromIdx off Js activeIdx L i =
      match activeIdx.idxOf? i with
      | none => none
      | some idx =>
        if h : idx < (activeIdx.map fun j ↦ cutoffJob L (Js[j])).length then
          off.run (activeIdx.map fun j ↦ cutoffJob L (Js[j])) ⟨idx, h⟩
        else none := by
  rfl

/-- One announcement event of Algorithm 1 at time `τ` (`main.tex:137-151`):
1. Commit all currently planned jobs with start time `≤ τ` (L137-140).
2. Set `L := max busyUntil τ` (L148), filter all announced unstarted feasible jobs with cutoff
   release time `max r L` (L141-143, L147-149), and set `plan ← Off(Js')` (L150). -/
noncomputable def aOffStep (off : OfflineOptimalOracle) (Js : List Job)
    (st : AOffState Js.length) (τ : ℝ) : AOffState Js.length := by
  classical
  let st1 := commitPlan Js st (fun s ↦ s ≤ τ)
  let L : ℝ := max st1.busyUntil τ
  let activeIdx := aOffActiveIdx Js st1.exec τ L
  exact ⟨st1.exec, st1.busyUntil, aOffPlanFromIdx off Js activeIdx L⟩

theorem aOffStep_eq (off : OfflineOptimalOracle) (Js : List Job)
    (st : AOffState Js.length) (τ : ℝ) :
    aOffStep off Js st τ =
      let st1 := @commitPlan Js st (fun s ↦ s ≤ τ) (Classical.decPred _)
      let L : ℝ := max st1.busyUntil τ
      ⟨st1.exec, st1.busyUntil, aOffPlanFromIdx off Js (aOffActiveIdx Js st1.exec τ L) L⟩ := by
  classical
  rfl

/-- Full execution of Algorithm 1 (`code` `A_Off`, `main.tex:130-155`) on `Js`:
fold `aOffStep` over all distinct announcement times in increasing order, then commit all
remaining planned jobs. -/
noncomputable def aOffRun (off : OfflineOptimalOracle) (Js : List Job) :
    Fin Js.length → Option ℝ := by
  classical
  let init : AOffState Js.length := ⟨fun _ ↦ none, 0, fun _ ↦ none⟩
  let afterAnn := (announcementTimes Js).foldl (aOffStep off Js) init
  exact (commitPlan Js afterAnn (fun _ ↦ True)).exec

theorem aOffRun_eq (off : OfflineOptimalOracle) (Js : List Job) :
    aOffRun off Js =
      (commitPlan Js ((announcementTimes Js).foldl (aOffStep off Js)
        ⟨fun _ ↦ none, 0, fun _ ↦ none⟩) (fun _ ↦ True)).exec := by
  classical
  rfl

/-- Invariant maintained by `AOffState` throughout Algorithm 1's event loop. -/
private def AOffInv (Js : List Job) (st : AOffState Js.length) : Prop :=
  IsValidSchedule Js st.exec ∧
  0 ≤ st.busyUntil ∧
  (∀ i s, st.exec i = some s → s + (Js[i]).p ≤ st.busyUntil) ∧
  IsValidSchedule Js st.plan ∧
  (∀ i s, st.plan i = some s → st.exec i = none ∧ st.busyUntil ≤ s)

private theorem foldl_max_ge {α : Type*} (l : List α) (f : ℝ → α → ℝ)
    (hf : ∀ acc x, acc ≤ f acc x) (init : ℝ) :
    init ≤ l.foldl f init := by
  induction l generalizing init with
  | nil => exact le_rfl
  | cons x xs ih =>
    exact le_trans (hf init x) (ih (f init x))

private theorem foldl_max_mem {α : Type*} (l : List α) (g : α → ℝ) (init : ℝ)
    {x : α} (hx : x ∈ l) :
    g x ≤ l.foldl (fun acc y ↦ max acc (g y)) init := by
  induction l generalizing init with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.foldl_cons]
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact le_trans (le_max_right init (g x))
        (foldl_max_ge ys (fun acc z ↦ max acc (g z)) (fun a z ↦ le_max_left a (g z)) _)
    · exact ih (max init (g y)) hx

private theorem commitPlan_preserves_inv (Js : List Job) (st : AOffState Js.length)
    (p : ℝ → Prop) [DecidablePred p] (hinv : AOffInv Js st) :
    AOffInv Js (commitPlan Js st p) := by
  rcases hinv with ⟨hex_val, hbusy0, hex_le, hpl_val, hpl_after⟩
  have hstep_le : ∀ (acc : ℝ) (i : Fin Js.length),
      acc ≤ match st.exec i, st.plan i with
        | none, some s => if p s then max acc (s + (Js[i]).p) else acc
        | _, _ => acc := by
    intro acc i
    cases st.exec i <;> cases st.plan i <;> dsimp only
    · exact le_rfl
    · split_ifs
      · exact le_max_left _ _
      · exact le_rfl
    · exact le_rfl
    · exact le_rfl
  have hbusy_mono : st.busyUntil ≤ (commitPlan Js st p).busyUntil := by
    rw [commitPlan_busyUntil]
    exact foldl_max_ge (List.finRange Js.length) _ hstep_le st.busyUntil
  have hbusy_new : ∀ i s, st.exec i = none → st.plan i = some s → p s →
      s + (Js[i]).p ≤ (commitPlan Js st p).busyUntil := by
    intro i s hex_i hpl_i hps
    let g : Fin Js.length → ℝ := fun j ↦
      match st.exec j, st.plan j with
      | none, some s' => if p s' then s' + (Js[j]).p else st.busyUntil
      | _, _ => st.busyUntil
    have hfold_eq : ∀ (l : List (Fin Js.length)) (init : ℝ),
        st.busyUntil ≤ init →
        l.foldl (fun acc j ↦
          match st.exec j, st.plan j with
          | none, some s' => if p s' then max acc (s' + (Js[j]).p) else acc
          | _, _ => acc) init =
        l.foldl (fun acc j ↦ max acc (g j)) init := by
      intro l
      induction l with
      | nil => intro init _; rfl
      | cons j js ih =>
        intro init hinit
        simp only [List.foldl_cons]
        have hstep_eq :
            (match st.exec j, st.plan j with
              | none, some s' => if p s' then max init (s' + (Js[j]).p) else init
              | _, _ => init) = max init (g j) := by
          simp only [g]
          cases st.exec j <;> cases st.plan j <;> dsimp only
          · exact (max_eq_left hinit).symm
          · split_ifs
            · rfl
            · exact (max_eq_left hinit).symm
          · exact (max_eq_left hinit).symm
          · exact (max_eq_left hinit).symm
        rw [hstep_eq]
        exact ih (max init (g j)) (le_trans hinit (le_max_left _ _))
    have hmem : i ∈ List.finRange Js.length := List.mem_finRange i
    have h1 := foldl_max_mem (List.finRange Js.length) g st.busyUntil hmem
    have h2 : g i = s + (Js[i]).p := by simp [g, hex_i, hpl_i, hps]
    rw [h2] at h1
    rw [commitPlan_busyUntil]
    exact le_of_le_of_eq h1 (hfold_eq (List.finRange Js.length) st.busyUntil le_rfl).symm
  refine ⟨?_, le_trans hbusy0 hbusy_mono, ?_, isValidSchedule_empty Js,
    fun _ _ h ↦ (by cases h)⟩
  · rw [isValidSchedule_iff]
    refine ⟨?_, ?_⟩
    · intro i s hs
      rw [commitPlan_exec] at hs
      cases h1 : st.exec i with
      | some s' =>
        rw [h1] at hs
        have hss : s' = s := Option.some.inj hs
        subst hss
        exact (isValidSchedule_iff.mp hex_val).1 i s' h1
      | none =>
        rw [h1] at hs
        cases h2 : st.plan i with
        | none => rw [h2] at hs; cases hs
        | some s' =>
          rw [h2] at hs
          dsimp only at hs
          by_cases hp : p s'
          · simp only [hp, ↓reduceIte, Option.some.injEq] at hs
            subst hs
            exact (isValidSchedule_iff.mp hpl_val).1 i s' h2
          · simp only [hp, ↓reduceIte] at hs; cases hs
    · intro i j si sj hij hsi hsj
      rw [commitPlan_exec] at hsi hsj
      cases hi1 : st.exec i with
      | some s1 =>
        rw [hi1] at hsi
        have h1 : s1 = si := Option.some.inj hsi
        subst h1
        cases hj1 : st.exec j with
        | some s2 =>
          rw [hj1] at hsj
          have h2 : s2 = sj := Option.some.inj hsj
          subst h2
          exact (isValidSchedule_iff.mp hex_val).2 i j s1 s2 hij hi1 hj1
        | none =>
          rw [hj1] at hsj
          cases hj2 : st.plan j with
          | none => rw [hj2] at hsj; cases hsj
          | some s2 =>
            rw [hj2] at hsj
            dsimp only at hsj
            by_cases hp2 : p s2
            · simp only [hp2, ↓reduceIte, Option.some.injEq] at hsj
              subst hsj
              exact Job.disjoint_execInterval_of_le
                (le_trans (hex_le i s1 hi1) (hpl_after j s2 hj2).2)
            · simp only [hp2, ↓reduceIte] at hsj; cases hsj
      | none =>
        rw [hi1] at hsi
        cases hi2 : st.plan i with
        | none => rw [hi2] at hsi; cases hsi
        | some s1 =>
          rw [hi2] at hsi
          dsimp only at hsi
          by_cases hp1 : p s1
          · simp only [hp1, ↓reduceIte, Option.some.injEq] at hsi
            subst hsi
            cases hj1 : st.exec j with
            | some s2 =>
              rw [hj1] at hsj
              have h2 : s2 = sj := Option.some.inj hsj
              subst h2
              exact (Job.disjoint_execInterval_of_le
                (le_trans (hex_le j s2 hj1) (hpl_after i s1 hi2).2)).symm
            | none =>
              rw [hj1] at hsj
              cases hj2 : st.plan j with
              | none => rw [hj2] at hsj; cases hsj
              | some s2 =>
                rw [hj2] at hsj
                dsimp only at hsj
                by_cases hp2 : p s2
                · simp only [hp2, ↓reduceIte, Option.some.injEq] at hsj
                  subst hsj
                  exact (isValidSchedule_iff.mp hpl_val).2 i j s1 s2 hij hi2 hj2
                · simp only [hp2, ↓reduceIte] at hsj; cases hsj
          · simp only [hp1, ↓reduceIte] at hsi; cases hsi
  · intro i s hs
    rw [commitPlan_exec] at hs
    cases h1 : st.exec i with
    | some s' =>
      rw [h1] at hs
      have hss : s' = s := Option.some.inj hs
      subst hss
      exact le_trans (hex_le i s' h1) hbusy_mono
    | none =>
      rw [h1] at hs
      cases h2 : st.plan i with
      | none => rw [h2] at hs; cases hs
      | some s' =>
        rw [h2] at hs
        dsimp only at hs
        by_cases hp : p s'
        · simp only [hp, ↓reduceIte, Option.some.injEq] at hs
          subst hs
          exact hbusy_new i s' h1 h2 hp
        · simp only [hp, ↓reduceIte] at hs; cases hs

private theorem aOffPlanFromIdx_spec (off : OfflineOptimalOracle) (Js : List Job)
    (activeIdx : List (Fin Js.length)) (L : ℝ) (i : Fin Js.length) (s : ℝ)
    (hs : aOffPlanFromIdx off Js activeIdx L i = some s) :
    let activeJobs := activeIdx.map fun j ↦ cutoffJob L (Js[j])
    ∃ (idx : Fin activeJobs.length),
      activeIdx[idx.1]'(by simpa [activeJobs] using idx.2) = i ∧
      i ∈ activeIdx ∧
      activeJobs[idx] = cutoffJob L (Js[i]) ∧
      off.run activeJobs idx = some s := by
  intro activeJobs
  rw [aOffPlanFromIdx_apply] at hs
  cases hidx : activeIdx.idxOf? i with
  | none => rw [hidx] at hs; cases hs
  | some k =>
    rw [hidx] at hs
    have h1 := List.idxOf?_eq_some_iff.mp hidx
    have hlt : k < activeIdx.length := h1.1
    have hget : activeIdx[k]'hlt = i := h1.2.1
    have hmem : i ∈ activeIdx := hget ▸ List.getElem_mem hlt
    have hlt' : k < activeJobs.length := by simpa [activeJobs] using hlt
    have hoff : off.run activeJobs ⟨k, hlt'⟩ = some s := by
      dsimp only [activeJobs] at hlt'
      dsimp only at hs
      simp only [hlt', ↓reduceDIte] at hs
      exact hs
    refine ⟨⟨k, hlt'⟩, hget, hmem, ?_, hoff⟩
    change (activeIdx.map fun j ↦ cutoffJob L (Js[j]))[k]'hlt' = cutoffJob L (Js[i])
    rw [List.getElem_map, hget]

private theorem aOffStep_preserves_inv (off : OfflineOptimalOracle) (Js : List Job)
    (st : AOffState Js.length) (τ : ℝ) (hinv : AOffInv Js st) :
    AOffInv Js (aOffStep off Js st τ) := by
  classical
  have hinv1 := commitPlan_preserves_inv Js st (fun s ↦ s ≤ τ) hinv
  rcases hinv1 with ⟨hex_val, hbusy0, hex_le, -, -⟩
  let st1 := commitPlan Js st (fun s ↦ s ≤ τ)
  let L : ℝ := max st1.busyUntil τ
  let activeIdx := aOffActiveIdx Js st1.exec τ L
  have hstep : aOffStep off Js st τ =
      ⟨st1.exec, st1.busyUntil, aOffPlanFromIdx off Js activeIdx L⟩ := aOffStep_eq off Js st τ
  rw [hstep]
  refine ⟨hex_val, hbusy0, hex_le, ?_, ?_⟩
  · rw [isValidSchedule_iff]
    refine ⟨?_, ?_⟩
    · intro i s hs
      rcases aOffPlanFromIdx_spec off Js activeIdx L i s hs with ⟨idx, -, -, hjob, hoff⟩
      have hvf := (isValidSchedule_iff.mp (off.valid _)).1 idx s hoff
      rw [hjob] at hvf
      simp only [cutoffJob_r, cutoffJob_p, cutoffJob_d] at hvf
      exact ⟨le_trans (le_max_left _ _) hvf.1, hvf.2⟩
    · intro i j si sj hij hsi hsj
      rcases aOffPlanFromIdx_spec off Js activeIdx L i si hsi with ⟨idx₁, hget₁, -, hjob₁, hoff₁⟩
      rcases aOffPlanFromIdx_spec off Js activeIdx L j sj hsj with ⟨idx₂, hget₂, -, hjob₂, hoff₂⟩
      have hne : idx₁ ≠ idx₂ := by
        intro heq
        apply hij
        have hv : idx₁.1 = idx₂.1 := congrArg Fin.val heq
        rw [← hget₁, ← hget₂]
        congr 1
      have hdisj := (isValidSchedule_iff.mp (off.valid _)).2 idx₁ idx₂ si sj hne hoff₁ hoff₂
      rw [hjob₁, hjob₂] at hdisj
      have heq1 : (cutoffJob L (Js[i])).execInterval si = (Js[i]).execInterval si := by
        ext x; simp [Job.mem_execInterval_iff, cutoffJob_p]
      have heq2 : (cutoffJob L (Js[j])).execInterval sj = (Js[j]).execInterval sj := by
        ext x; simp [Job.mem_execInterval_iff, cutoffJob_p]
      rwa [heq1, heq2] at hdisj
  · intro i s hs
    rcases aOffPlanFromIdx_spec off Js activeIdx L i s hs with ⟨idx, -, hmem, hjob, hoff⟩
    have hvf := (isValidSchedule_iff.mp (off.valid _)).1 idx s hoff
    rw [hjob] at hvf
    simp only [cutoffJob_r] at hvf
    have hact := mem_aOffActiveIdx_iff.mp hmem
    exact ⟨hact.2.1, le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hvf.1)⟩

/-- Validity of Algorithm 1 (`code` `A_Off`) for every optimal offline oracle `off`. -/
theorem aOffRun_valid (off : OfflineOptimalOracle) (Js : List Job) :
    IsValidSchedule Js (aOffRun off Js) := by
  classical
  let init : AOffState Js.length := ⟨fun _ ↦ none, 0, fun _ ↦ none⟩
  have hinit : AOffInv Js init :=
    ⟨isValidSchedule_empty Js, le_rfl, fun _ _ h ↦ (by cases h),
      isValidSchedule_empty Js, fun _ _ h ↦ (by cases h)⟩
  have hfold : ∀ (ts : List ℝ) (st : AOffState Js.length),
      AOffInv Js st → AOffInv Js (ts.foldl (aOffStep off Js) st) := by
    intro ts
    induction ts with
    | nil => intro st h; exact h
    | cons τ rest ih =>
      intro st h
      exact ih _ (aOffStep_preserves_inv off Js st τ h)
  rw [aOffRun_eq]
  exact (commitPlan_preserves_inv Js _ (fun _ ↦ True) (hfold (announcementTimes Js) init hinit)).1

private theorem list_idxOf?_map_of_injective {α β : Type*} [BEq α] [LawfulBEq α]
    [BEq β] [LawfulBEq β] {f : α → β} (hf : Function.Injective f) (l : List α) (x : α) :
    (l.map f).idxOf? (f x) = l.idxOf? x := by
  cases h : l.idxOf? x with
  | none =>
    rw [List.idxOf?_eq_none_iff] at h ⊢
    rw [List.mem_map]
    rintro ⟨a, ha, hfa⟩
    exact h (hf hfa ▸ ha)
  | some k =>
    rw [List.idxOf?_eq_some_iff] at h ⊢
    rcases h with ⟨hk, hget, hfirst⟩
    refine ⟨by simpa using hk, ?_, ?_⟩
    · simp [List.getElem_map, hget]
    · intro j hj hfj
      simp only [List.getElem_map] at hfj
      exact hfirst j hj (hf hfj)

/-- Agreement relation between states of `Js` and `Js ++ rest` when all jobs in `rest` are
announced strictly after `τ₀`. -/
private def StateAgree (Js rest : List Job) (st₁ : AOffState Js.length)
    (st₂ : AOffState (Js ++ rest).length) : Prop :=
  st₁.busyUntil = st₂.busyUntil ∧
  (∀ i : Fin Js.length, st₁.exec i = st₂.exec (i.castLE (by simp))) ∧
  (∀ i : Fin Js.length, st₁.plan i = st₂.plan (i.castLE (by simp))) ∧
  (∀ i : Fin (Js ++ rest).length, Js.length ≤ i.1 → st₂.exec i = none ∧ st₂.plan i = none)

private theorem finRange_append_split (Js rest : List Job) :
    List.finRange (Js ++ rest).length =
      (List.finRange Js.length).map (Fin.castLE (by simp)) ++
      (List.finRange rest.length).map fun k ↦ ⟨Js.length + k.1, by simp⟩ := by
  apply List.ext_getElem
  · simp
  · intro n hn₁ hn₂
    apply Fin.ext
    by_cases hlt : n < Js.length
    · rw [List.getElem_append_left (by simp [hlt])]
      simp
    · rw [List.getElem_append_right (by simp; omega)]
      simp
      omega

private theorem commitPlan_agree (Js rest : List Job)
    (st₁ : AOffState Js.length) (st₂ : AOffState (Js ++ rest).length)
    (p : ℝ → Prop) [DecidablePred p] (hag : StateAgree Js rest st₁ st₂) :
    StateAgree Js rest (commitPlan Js st₁ p) (commitPlan (Js ++ rest) st₂ p) := by
  rcases hag with ⟨hbusy, hex, hpl, hrest⟩
  have hle_len : Js.length ≤ (Js ++ rest).length := by simp
  have hgetL : ∀ i : Fin Js.length, (Js ++ rest)[i.castLE hle_len] = Js[i] := by
    intro i
    change (Js ++ rest)[i.1] = Js[i.1]
    exact List.getElem_append_left i.2
  have hfold_busy :
      (commitPlan Js st₁ p).busyUntil = (commitPlan (Js ++ rest) st₂ p).busyUntil := by
    rw [commitPlan_busyUntil, commitPlan_busyUntil]
    rw [finRange_append_split Js rest, List.foldl_append, List.foldl_map, List.foldl_map]
    have hpref_eq :
        (List.finRange Js.length).foldl (fun acc i ↦
          match st₁.exec i, st₁.plan i with
          | none, some s => if p s then max acc (s + (Js[i]).p) else acc
          | _, _ => acc) st₁.busyUntil =
        (List.finRange Js.length).foldl (fun acc i ↦
          match st₂.exec (i.castLE hle_len), st₂.plan (i.castLE hle_len) with
          | none, some s =>
            if p s then max acc (s + ((Js ++ rest)[i.castLE hle_len]).p) else acc
          | _, _ => acc) st₂.busyUntil := by
      rw [hbusy]
      congr 1
      funext acc i
      rw [hex i, hpl i, hgetL i]
    have hsuf_eq : ∀ (l : List (Fin rest.length)) (acc : ℝ),
        l.foldl (fun a k ↦
          let idx : Fin (Js ++ rest).length := ⟨Js.length + k.1, by simp⟩
          match st₂.exec idx, st₂.plan idx with
          | none, some s =>
            if p s then max a (s + ((Js ++ rest)[idx]).p) else a
          | _, _ => a) acc = acc := by
      intro l
      induction l with
      | nil => intro acc; rfl
      | cons k ks ih =>
        intro acc
        simp only [List.foldl_cons]
        have hr := hrest ⟨Js.length + k.1, by simp⟩ (Nat.le_add_right _ _)
        rw [hr.1, hr.2]
        exact ih acc
    exact hpref_eq.trans (hsuf_eq (List.finRange rest.length) _).symm
  refine ⟨hfold_busy, ?_, fun _ ↦ rfl, ?_⟩
  · intro i
    rw [commitPlan_exec, commitPlan_exec, hex i, hpl i]
  · intro i hi
    rw [commitPlan_exec, commitPlan_plan]
    have hr := hrest i hi
    rw [hr.1, hr.2]
    exact ⟨rfl, rfl⟩

private theorem aOffStep_agree (off : OfflineOptimalOracle) (Js rest : List Job)
    {τ₀ τ : ℝ} (hrest_a : ∀ J ∈ rest, τ₀ < J.a) (hτ : τ ≤ τ₀)
    (st₁ : AOffState Js.length) (st₂ : AOffState (Js ++ rest).length)
    (hag : StateAgree Js rest st₁ st₂) :
    StateAgree Js rest (aOffStep off Js st₁ τ) (aOffStep off (Js ++ rest) st₂ τ) := by
  classical
  let : DecidablePred (fun s : ℝ ↦ s ≤ τ) := Classical.decPred (fun s : ℝ ↦ s ≤ τ)
  have hle_len : Js.length ≤ (Js ++ rest).length := by simp
  have hag1 := commitPlan_agree Js rest st₁ st₂ (fun s ↦ s ≤ τ) hag
  rcases hag1 with ⟨hbusy1, hex1, -, hrest1⟩
  let st₁' := commitPlan Js st₁ (fun s ↦ s ≤ τ)
  let st₂' := commitPlan (Js ++ rest) st₂ (fun s ↦ s ≤ τ)
  have hex1' : ∀ i : Fin Js.length, st₁'.exec i = st₂'.exec (i.castLE hle_len) := hex1
  let L₁ : ℝ := max st₁'.busyUntil τ
  let L₂ : ℝ := max st₂'.busyUntil τ
  have hL : L₁ = L₂ := congrArg (max · τ) hbusy1
  have hgetL : ∀ i : Fin Js.length, (Js ++ rest)[i.castLE hle_len] = Js[i] := by
    intro i
    change (Js ++ rest)[i.1] = Js[i.1]
    exact List.getElem_append_left i.2
  let active₁ := aOffActiveIdx Js st₁'.exec τ L₁
  let active₂ := aOffActiveIdx (Js ++ rest) st₂'.exec τ L₂
  have hact_eq : active₂ = active₁.map (Fin.castLE hle_len) := by
    let p₁ : Fin Js.length → Bool := fun i ↦
      decide ((Js[i]).a ≤ τ ∧ st₁'.exec i = none ∧ max (Js[i]).r L₁ + (Js[i]).p ≤ (Js[i]).d)
    let p₂ : Fin (Js ++ rest).length → Bool := fun i ↦
      decide (((Js ++ rest)[i]).a ≤ τ ∧ st₂'.exec i = none ∧
        max ((Js ++ rest)[i]).r L₂ + ((Js ++ rest)[i]).p ≤ ((Js ++ rest)[i]).d)
    have ha1 : active₁ = (List.finRange Js.length).filter p₁ :=
      aOffActiveIdx_eq_filter Js st₁'.exec τ L₁ p₁ (fun _ ↦ decide_eq_true_iff)
    have ha2 : active₂ = (List.finRange (Js ++ rest).length).filter p₂ :=
      aOffActiveIdx_eq_filter (Js ++ rest) st₂'.exec τ L₂ p₂ (fun _ ↦ decide_eq_true_iff)
    rw [ha1, ha2, finRange_append_split Js rest, List.filter_append, List.filter_map,
      List.filter_map]
    have hrest_nil : ((List.finRange rest.length).filter
        (p₂ ∘ fun k ↦ ⟨Js.length + k.1, by simp⟩)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro k _
      simp only [Function.comp_apply, p₂, decide_eq_true_eq]
      intro h
      have hidx_lt : Js.length + k.1 < (Js ++ rest).length := by simp
      have hmem : (Js ++ rest)[(⟨Js.length + k.1, hidx_lt⟩ : Fin (Js ++ rest).length)] ∈ rest := by
        change (Js ++ rest)[Js.length + k.1] ∈ rest
        rw [List.getElem_append_right (Nat.le_add_right _ _)]
        exact List.getElem_mem (by omega)
      linarith [hrest_a _ hmem, h.1]
    rw [hrest_nil, List.map_nil, List.append_nil]
    congr 1
    apply List.filter_congr
    intro i _
    simp only [Function.comp_apply, p₁, p₂, hgetL i, ← hex1' i, hL]
  have hjobs_eq : active₁.map (fun i ↦ cutoffJob L₁ (Js[i])) =
      active₂.map (fun i ↦ cutoffJob L₂ ((Js ++ rest)[i])) := by
    rw [hact_eq, List.map_map]
    refine List.map_congr_left fun i _ ↦ ?_
    simp only [Function.comp_apply, hgetL i, hL]
  have hinj : Function.Injective (Fin.castLE hle_len) := Fin.castLE_injective hle_len
  have hidx_cast : ∀ i : Fin Js.length,
      active₂.idxOf? (i.castLE hle_len) = active₁.idxOf? i := by
    intro i
    rw [hact_eq]
    exact list_idxOf?_map_of_injective hinj active₁ i
  have hidx_rest : ∀ i : Fin (Js ++ rest).length, Js.length ≤ i.1 →
      active₂.idxOf? i = none := by
    intro i hi
    rw [List.idxOf?_eq_none_iff, hact_eq, List.mem_map]
    rintro ⟨j, -, hj⟩
    have hv := congrArg Fin.val hj
    dsimp at hv
    omega
  rw [aOffStep_eq, aOffStep_eq]
  refine ⟨hbusy1, hex1, ?_, ?_⟩
  · intro i
    change aOffPlanFromIdx off Js active₁ L₁ i =
      aOffPlanFromIdx off (Js ++ rest) active₂ L₂ (i.castLE hle_len)
    rw [aOffPlanFromIdx_apply, aOffPlanFromIdx_apply, hidx_cast i]
    cases active₁.idxOf? i with
    | none => rfl
    | some idx =>
      have hcast_run : ∀ (l₁ l₂ : List Job), l₁ = l₂ →
          (if h : idx < l₁.length then off.run l₁ ⟨idx, h⟩ else none) =
          (if h : idx < l₂.length then off.run l₂ ⟨idx, h⟩ else none) := by
        intro l₁ l₂ h; subst h; rfl
      exact hcast_run _ _ hjobs_eq
  · intro i hi
    refine ⟨(hrest1 i hi).1, ?_⟩
    change aOffPlanFromIdx off (Js ++ rest) active₂ L₂ i = none
    rw [aOffPlanFromIdx_apply, hidx_rest i hi]

private theorem foldl_aOffStep_gt_preserve (off : OfflineOptimalOracle) (Js : List Job)
    (τ₀ : ℝ) (ts : List ℝ) (hts : ∀ τ ∈ ts, τ₀ < τ) (st : AOffState Js.length)
    (hinv : AOffInv Js st) (i : Fin Js.length) {s : ℝ} (hs : s ≤ τ₀) :
    ((commitPlan Js (ts.foldl (aOffStep off Js) st) (fun _ ↦ True)).exec i = some s) ↔
    ((@commitPlan Js st (fun x ↦ x ≤ τ₀) (Classical.decPred _)).exec i = some s) := by
  classical
  induction ts generalizing st with
  | nil =>
    simp only [List.foldl_nil, commitPlan_exec]
    cases st.exec i with
    | some s' => simp
    | none =>
      cases st.plan i with
      | none => simp
      | some s' =>
        simp only [ite_true]
        constructor
        · intro h
          have hss : s' = s := Option.some.inj h
          subst hss
          simp [hs]
        · intro h
          by_cases hp : s' ≤ τ₀
          · simpa [hp] using h
          · simp [hp] at h
  | cons τ rest ih =>
    simp only [List.foldl_cons]
    have hτgt : τ₀ < τ := hts τ (List.mem_cons_self ..)
    have hrest_gt : ∀ x ∈ rest, τ₀ < x := fun x hx ↦ hts x (List.mem_cons_of_mem _ hx)
    have hinv_next : AOffInv Js (aOffStep off Js st τ) := aOffStep_preserves_inv off Js st τ hinv
    rw [ih hrest_gt (aOffStep off Js st τ) hinv_next]
    have hnew_plan_gt : ∀ s', (aOffStep off Js st τ).plan i = some s' → τ₀ < s' := by
      intro s' hs'
      rw [aOffStep_eq] at hs'
      dsimp only at hs'
      rcases aOffPlanFromIdx_spec off Js _ _ i s' hs' with ⟨idx, -, -, hjob, hoff⟩
      have hvf := (isValidSchedule_iff.mp (off.valid _)).1 idx s' hoff
      rw [hjob] at hvf
      simp only [cutoffJob_r] at hvf
      have hτle : τ ≤ s' := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hvf.1)
      linarith
    have hex_eq : (aOffStep off Js st τ).exec i =
        (commitPlan Js st (fun x ↦ x ≤ τ)).exec i := by
      rw [aOffStep_eq]
    rw [commitPlan_exec, commitPlan_exec, hex_eq, commitPlan_exec]
    cases hst_exec : st.exec i with
    | some s' => simp
    | none =>
      cases hst_plan : st.plan i with
      | none =>
        dsimp only
        cases hnp : (aOffStep off Js st τ).plan i with
        | none => rfl
        | some s' =>
          have hnot : ¬ s' ≤ τ₀ := not_le.mpr (hnew_plan_gt s' hnp)
          simp [hnot]
      | some s' =>
        dsimp only
        by_cases hs'τ : s' ≤ τ
        · simp only [hs'τ, ↓reduceIte]
          by_cases hs'0 : s' ≤ τ₀
          · simp [hs'0]
          · simp only [hs'0, ↓reduceIte, Option.some.injEq, reduceCtorEq, iff_false]
            intro h
            exact hs'0 (h ▸ hs)
        · have hnot0 : ¬ s' ≤ τ₀ := fun h ↦ hs'τ (le_trans h (le_of_lt hτgt))
          simp only [hs'τ, hnot0, ↓reduceIte]
          cases hnp : (aOffStep off Js st τ).plan i with
          | none => rfl
          | some s'' =>
            have hnot'' : ¬ s'' ≤ τ₀ := not_le.mpr (hnew_plan_gt s'' hnp)
            simp [hnot'']

private theorem announcementTimes_split (Js rest : List Job) {τ₀ : ℝ}
    (hrest_a : ∀ J ∈ rest, τ₀ < J.a) :
    (announcementTimes (Js ++ rest)).filter (fun x ↦ decide (x ≤ τ₀)) =
    (announcementTimes Js).filter (fun x ↦ decide (x ≤ τ₀)) := by
  classical
  have hlt1 := (announcementTimes_pairwise_lt (Js ++ rest)).filter (fun x ↦ decide (x ≤ τ₀))
  have hlt2 := (announcementTimes_pairwise_lt Js).filter (fun x ↦ decide (x ≤ τ₀))
  have hmem_iff : ∀ x, x ∈ (announcementTimes (Js ++ rest)).filter (fun y ↦ decide (y ≤ τ₀)) ↔
      x ∈ (announcementTimes Js).filter (fun y ↦ decide (y ≤ τ₀)) := by
    intro x
    simp only [List.mem_filter, mem_announcementTimes_iff, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨i, rfl⟩, hle⟩
      by_cases hi : i.1 < Js.length
      · refine ⟨⟨⟨i.1, hi⟩, ?_⟩, hle⟩
        change (Js[i.1]).a = ((Js ++ rest)[i.1]).a
        rw [List.getElem_append_left hi]
      · exfalso
        have hmem : (Js ++ rest)[i] ∈ rest := by
          change (Js ++ rest)[i.1] ∈ rest
          rw [List.getElem_append_right (by omega)]
          exact List.getElem_mem (by have := i.2; simp at this; omega)
        linarith [hrest_a _ hmem]
    · rintro ⟨⟨i, rfl⟩, hle⟩
      refine ⟨⟨i.castLE (by simp), ?_⟩, hle⟩
      change ((Js ++ rest)[i.1]).a = (Js[i]).a
      rw [List.getElem_append_left i.2]
      rfl
  have hperm := (List.perm_ext_iff_of_nodup
    (hlt1.imp fun h ↦ ne_of_lt h) (hlt2.imp fun h ↦ ne_of_lt h)).mpr hmem_iff
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2)
    (hlt1.imp fun h ↦ le_of_lt h) (hlt2.imp fun h ↦ le_of_lt h)

private theorem sorted_eq_filter_le_append_gt (l : List ℝ) (hl : l.Pairwise (· ≤ ·)) (τ₀ : ℝ) :
    l = l.filter (fun x ↦ decide (x ≤ τ₀)) ++ l.filter (fun x ↦ decide (τ₀ < x)) := by
  induction l with
  | nil => rfl
  | cons a xs ih =>
    rcases List.pairwise_cons.mp hl with ⟨ha, hxs⟩
    by_cases hle : a ≤ τ₀
    · have hnot : ¬ τ₀ < a := not_lt.mpr hle
      simp only [List.filter_cons, decide_eq_true hle, decide_eq_false hnot, ↓reduceIte,
        Bool.false_eq_true, List.cons_append]
      congr 1
      exact ih hxs
    · have hgt : τ₀ < a := lt_of_not_ge hle
      have hall_gt : ∀ x ∈ xs, τ₀ < x := fun x hx ↦ lt_of_lt_of_le hgt (ha x hx)
      have hfil_le : xs.filter (fun x ↦ decide (x ≤ τ₀)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx
        simp only [decide_eq_true_eq]
        exact not_le.mpr (hall_gt x hx)
      have hfil_gt : xs.filter (fun x ↦ decide (τ₀ < x)) = xs := by
        rw [List.filter_eq_self]
        intro x hx
        exact decide_eq_true (hall_gt x hx)
      simp [hle, hgt, hfil_le, hfil_gt]

/-- Online causality of Algorithm 1 (`code` `A_Off`) for every optimal offline oracle `off`. -/
theorem aOffRun_causal (off : OfflineOptimalOracle) (Js rest : List Job) (τ₀ : ℝ)
    (hrest_a : ∀ J ∈ rest, τ₀ < J.a) (i : Fin Js.length) (s : ℝ) (hs : s ≤ τ₀) :
    aOffRun off Js i = some s ↔
      aOffRun off (Js ++ rest) (i.castLE (by simp)) = some s := by
  classical
  let ts1 := announcementTimes Js
  let ts2 := announcementTimes (Js ++ rest)
  have hle1 : ts1.Pairwise (· ≤ ·) := (announcementTimes_pairwise_lt Js).imp fun h ↦ le_of_lt h
  have hle2 : ts2.Pairwise (· ≤ ·) :=
    (announcementTimes_pairwise_lt (Js ++ rest)).imp fun h ↦ le_of_lt h
  let p := ts1.filter (fun x ↦ decide (x ≤ τ₀))
  let q1 := ts1.filter (fun x ↦ decide (τ₀ < x))
  let q2 := ts2.filter (fun x ↦ decide (τ₀ < x))
  have hts1 : ts1 = p ++ q1 := sorted_eq_filter_le_append_gt ts1 hle1 τ₀
  have hts2 : ts2 = p ++ q2 := by
    have h1 := sorted_eq_filter_le_append_gt ts2 hle2 τ₀
    have h2 := announcementTimes_split Js rest hrest_a
    rwa [h2] at h1
  let init1 : AOffState Js.length := ⟨fun _ ↦ none, 0, fun _ ↦ none⟩
  let init2 : AOffState (Js ++ rest).length := ⟨fun _ ↦ none, 0, fun _ ↦ none⟩
  have hinv1_0 : AOffInv Js init1 :=
    ⟨isValidSchedule_empty Js, le_rfl, fun _ _ h ↦ (by cases h),
      isValidSchedule_empty Js, fun _ _ h ↦ (by cases h)⟩
  have hinv2_0 : AOffInv (Js ++ rest) init2 :=
    ⟨isValidSchedule_empty _, le_rfl, fun _ _ h ↦ (by cases h),
      isValidSchedule_empty _, fun _ _ h ↦ (by cases h)⟩
  have hag0 : StateAgree Js rest init1 init2 :=
    ⟨rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ ⟨rfl, rfl⟩⟩
  have hfold_p : ∀ (l : List ℝ), (∀ x ∈ l, x ≤ τ₀) →
      ∀ st₁ st₂, AOffInv Js st₁ → AOffInv (Js ++ rest) st₂ → StateAgree Js rest st₁ st₂ →
      AOffInv Js (l.foldl (aOffStep off Js) st₁) ∧
      AOffInv (Js ++ rest) (l.foldl (aOffStep off (Js ++ rest)) st₂) ∧
      StateAgree Js rest (l.foldl (aOffStep off Js) st₁)
        (l.foldl (aOffStep off (Js ++ rest)) st₂) := by
    intro l
    induction l with
    | nil => intro _ st₁ st₂ h1 h2 hag; exact ⟨h1, h2, hag⟩
    | cons τ xs ih =>
      intro hl st₁ st₂ h1 h2 hag
      have hτ : τ ≤ τ₀ := hl τ (List.mem_cons_self ..)
      have hxs : ∀ x ∈ xs, x ≤ τ₀ := fun x hx ↦ hl x (List.mem_cons_of_mem _ hx)
      exact ih hxs _ _ (aOffStep_preserves_inv off Js st₁ τ h1)
        (aOffStep_preserves_inv off (Js ++ rest) st₂ τ h2)
        (aOffStep_agree off Js rest hrest_a hτ st₁ st₂ hag)
  have hp_le : ∀ x ∈ p, x ≤ τ₀ := fun x hx ↦ of_decide_eq_true (List.mem_filter.mp hx).2
  have hq1_gt : ∀ x ∈ q1, τ₀ < x := fun x hx ↦ of_decide_eq_true (List.mem_filter.mp hx).2
  have hq2_gt : ∀ x ∈ q2, τ₀ < x := fun x hx ↦ of_decide_eq_true (List.mem_filter.mp hx).2
  rcases hfold_p p hp_le init1 init2 hinv1_0 hinv2_0 hag0 with ⟨hinv1_p, hinv2_p, hag_p⟩
  rw [aOffRun_eq, aOffRun_eq]
  change (commitPlan Js (ts1.foldl (aOffStep off Js) init1) (fun _ ↦ True)).exec i = some s ↔
    (commitPlan (Js ++ rest) (ts2.foldl (aOffStep off (Js ++ rest)) init2) (fun _ ↦ True)).exec
      (i.castLE (by simp)) = some s
  rw [hts1, hts2, List.foldl_append, List.foldl_append]
  rw [foldl_aOffStep_gt_preserve off Js τ₀ q1 hq1_gt _ hinv1_p i hs]
  rw [foldl_aOffStep_gt_preserve off (Js ++ rest) τ₀ q2 hq2_gt _ hinv2_p (i.castLE (by simp)) hs]
  have hc := @commitPlan_agree Js rest _ _ (fun x ↦ x ≤ τ₀)
    (Classical.decPred (fun x : ℝ ↦ x ≤ τ₀)) hag_p
  rw [hc.2.1 i]

/-- Faithful formalization of Algorithm 1 (`code` `A_Off`, `main.tex:130-155`) as a genuine
causal non-preemptive `OnlineAlgorithm`, parameterized by any optimal offline oracle `off`. -/
noncomputable def algorithmAOff (off : OfflineOptimalOracle) : OnlineAlgorithm where
  sched := aOffRun off
  valid := aOffRun_valid off
  causal := aOffRun_causal off

theorem algorithmAOff_sched (off : OfflineOptimalOracle) (Js : List Job) :
    (algorithmAOff off).sched Js = aOffRun off Js := by
  rfl

end Papers.arxiv_2511_16023
