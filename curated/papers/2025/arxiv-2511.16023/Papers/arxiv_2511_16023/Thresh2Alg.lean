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

import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Threshold-2 Online Algorithm (`thresh2Alg`): Definition, Validity, Characterization, and Causality

Event-driven construction of a genuine valid causal online algorithm `thresh2Alg` for real-time
proportional throughput maximization, together with its complete event-time characterization used in
`Thresh2Positive.lean` to prove a strictly positive competitive ratio for every `t > 0`.

## Main definitions

- `Papers.arxiv_2511_16023.thresh2BaseTimes`, `Papers.arxiv_2511_16023.IsReady`,
  `Papers.arxiv_2511_16023.thresh2BestReady`, `Papers.arxiv_2511_16023.IsBlocker`,
  `Papers.arxiv_2511_16023.thresh2Blocker`, `Papers.arxiv_2511_16023.execBefore`:
  decision primitives of the factor-2 lookahead threshold rule.
- `Papers.arxiv_2511_16023.thresh2Run`: event-driven execution on any finite job sequence.
- `Papers.arxiv_2511_16023.thresh2Alg`: `thresh2Run` packaged as a valid causal `OnlineAlgorithm`.

## Main results

- `Papers.arxiv_2511_16023.thresh2Run_char`: validity, positivity, start maximality/non-blocking,
  and idle-event blocking characterization of `thresh2Run`.
- `Papers.arxiv_2511_16023.thresh2Run_valid` and `Papers.arxiv_2511_16023.thresh2Run_causal`:
  soundness and online prefix causality of `thresh2Run`.

## References

- Nadim A. Mottu, *Real Time Proportional Throughput Maximization: How much advance notice should
  you give your scheduler?*, `arXiv:2511.16023`.
-/

public section

namespace Papers.arxiv_2511_16023

/-- State of the threshold-2 online algorithm:
- `exec`: jobs already started (immutable once started),
- `busyUntil`: completion time of the latest started job (`none` if no job has started yet). -/
@[ext]
private structure Thresh2State (n : ℕ) where
  exec : Fin n → Option ℝ
  busyUntil : Option ℝ

/-- Base event times: `max J.a J.r` (the earliest time `J` is both announced and released). -/
noncomputable def thresh2BaseTimes (Js : List Job) : Finset ℝ := by
  classical
  exact Finset.univ.image fun i : Fin Js.length ↦ max (Js[i]).a (Js[i]).r

theorem mem_thresh2BaseTimes_iff {Js : List Job} {x : ℝ} :
    x ∈ thresh2BaseTimes Js ↔ ∃ i : Fin Js.length, max (Js[i]).a (Js[i]).r = x := by
  classical
  unfold thresh2BaseTimes
  simp only [Finset.mem_image, Finset.mem_univ, true_and]

/-- Candidate event times visible from state `st`: base times plus `st.busyUntil` if active. -/
private noncomputable def thresh2CandTimes (Js : List Job) (st : Thresh2State Js.length) :
    Finset ℝ := by
  classical
  exact match st.busyUntil with
    | none => thresh2BaseTimes Js
    | some b => insert b (thresh2BaseTimes Js)

/-- Next event time strictly after `last` (`none` means before all events). -/
private noncomputable def thresh2NextTime (Js : List Job) (st : Thresh2State Js.length)
    (last : Option ℝ) : Option ℝ := by
  classical
  let S : Finset ℝ := match last with
    | none => thresh2CandTimes Js st
    | some t => (thresh2CandTimes Js st).filter (fun x ↦ t < x)
  exact if h : S.Nonempty then some (S.min' h) else none

/-- Job `i` is unstarted, announced, released, feasible at `τ`, and has strictly positive length. -/
def IsReady (Js : List Job) (exec : Fin Js.length → Option ℝ) (τ : ℝ)
    (i : Fin Js.length) : Prop :=
  exec i = none ∧ (Js[i]).a ≤ τ ∧ (Js[i]).r ≤ τ ∧ τ + (Js[i]).p ≤ (Js[i]).d ∧ 0 < (Js[i]).p

theorem isReady_iff {Js : List Job} {exec : Fin Js.length → Option ℝ} {τ : ℝ}
    {i : Fin Js.length} :
    IsReady Js exec τ i ↔
      exec i = none ∧ (Js[i]).a ≤ τ ∧ (Js[i]).r ≤ τ ∧
      τ + (Js[i]).p ≤ (Js[i]).d ∧ 0 < (Js[i]).p := by
  rfl

private noncomputable def t2BestStep (Js : List Job) (exec : Fin Js.length → Option ℝ) (τ : ℝ)
    (acc : Option (Fin Js.length)) (i : Fin Js.length) : Option (Fin Js.length) := by
  classical
  exact if IsReady Js exec τ i then
    match acc with
    | none => some i
    | some best => if (Js[best]).p < (Js[i]).p then some i else some best
  else acc

/-- Pick the ready job of maximum processing time (tie-breaking by smallest index). -/
noncomputable def thresh2BestReady (Js : List Job) (exec : Fin Js.length → Option ℝ)
    (τ : ℝ) : Option (Fin Js.length) :=
  (List.finRange Js.length).foldl (t2BestStep Js exec τ) none

/-- Job `k` blocks candidate `j` at time `τ`: `k` is unstarted, distinct from `j`, announced by `τ`,
feasible from `max τ r_k`, strictly more than twice as long as `j`, and cannot fit after `j`. -/
def IsBlocker (Js : List Job) (exec : Fin Js.length → Option ℝ) (τ : ℝ)
    (j k : Fin Js.length) : Prop :=
  exec k = none ∧ k ≠ j ∧ (Js[k]).a ≤ τ ∧ max τ (Js[k]).r + (Js[k]).p ≤ (Js[k]).d ∧
    2 * (Js[j]).p < (Js[k]).p ∧ (Js[k]).d < τ + (Js[j]).p + (Js[k]).p

theorem isBlocker_iff {Js : List Job} {exec : Fin Js.length → Option ℝ} {τ : ℝ}
    {j k : Fin Js.length} :
    IsBlocker Js exec τ j k ↔
      exec k = none ∧ k ≠ j ∧ (Js[k]).a ≤ τ ∧ max τ (Js[k]).r + (Js[k]).p ≤ (Js[k]).d ∧
      2 * (Js[j]).p < (Js[k]).p ∧ (Js[k]).d < τ + (Js[j]).p + (Js[k]).p := by
  rfl

/-- Deterministic canonical blocker for candidate `j` at time `τ` (smallest index). -/
noncomputable def thresh2Blocker (Js : List Job) (exec : Fin Js.length → Option ℝ)
    (τ : ℝ) (j : Fin Js.length) : Option (Fin Js.length) := by
  classical
  exact ((List.finRange Js.length).filter fun k ↦ decide (IsBlocker Js exec τ j k)).head?

/-- Transition of `thresh2Alg` at event time `τ`. -/
private noncomputable def thresh2StepAt (Js : List Job) (st : Thresh2State Js.length)
    (τ : ℝ) : Thresh2State Js.length := by
  classical
  let isBusy : Prop := match st.busyUntil with
    | none => False
    | some b => τ < b
  exact if isBusy then st
  else
    match thresh2BestReady Js st.exec τ with
    | none => st
    | some j =>
      match thresh2Blocker Js st.exec τ j with
      | some _ => st
      | none => ⟨fun i ↦ if i = j then some τ else st.exec i, some (τ + (Js[j]).p)⟩

/-- Fuel-bounded event loop of `thresh2Alg`. -/
private noncomputable def thresh2Loop (Js : List Job) :
    ℕ → Thresh2State Js.length → Option ℝ → Thresh2State Js.length
  | 0, st, _ => st
  | fuel + 1, st, last =>
    match thresh2NextTime Js st last with
    | none => st
    | some τ => thresh2Loop Js fuel (thresh2StepAt Js st τ) (some τ)

/-- Full execution of `thresh2Alg` on job sequence `Js`. -/
noncomputable def thresh2Run (Js : List Job) : Fin Js.length → Option ℝ :=
  (thresh2Loop Js (3 * Js.length + 1) ⟨fun _ ↦ none, none⟩ none).exec

/-- Schedule restriction to jobs started strictly before `τ`. -/
noncomputable def execBefore {n : ℕ} (exec : Fin n → Option ℝ) (τ : ℝ) :
    Fin n → Option ℝ := by
  classical
  exact fun i ↦ match exec i with
    | some s => if s < τ then some s else none
    | none => none

theorem execBefore_none {n : ℕ} {exec : Fin n → Option ℝ} {τ : ℝ} {i : Fin n}
    (h : exec i = none) : execBefore exec τ i = none := by
  classical
  unfold execBefore
  rw [h]

theorem execBefore_of_le {n : ℕ} {exec : Fin n → Option ℝ} {τ s : ℝ} {i : Fin n}
    (h : exec i = some s) (hle : τ ≤ s) : execBefore exec τ i = none := by
  classical
  unfold execBefore
  rw [h]
  simp [not_lt.mpr hle]

/-! ### Helper Properties of `thresh2BestReady`, `thresh2Blocker`, and `thresh2NextTime` -/

theorem thresh2BestReady_spec {Js : List Job} {exec : Fin Js.length → Option ℝ} {τ : ℝ} :
    (thresh2BestReady Js exec τ = none → ∀ i, ¬ IsReady Js exec τ i) ∧
    (∀ j, thresh2BestReady Js exec τ = some j →
      IsReady Js exec τ j ∧ ∀ i, IsReady Js exec τ i → (Js[i]).p ≤ (Js[j]).p) := by
  classical
  have hfold : ∀ (l : List (Fin Js.length)) (init : Option (Fin Js.length)),
      (∀ j, init = some j → IsReady Js exec τ j) →
      (l.foldl (t2BestStep Js exec τ) init = none →
        init = none ∧ ∀ i ∈ l, ¬ IsReady Js exec τ i) ∧
      (∀ j, l.foldl (t2BestStep Js exec τ) init = some j →
        IsReady Js exec τ j ∧
        (∀ j₀, init = some j₀ → (Js[j₀]).p ≤ (Js[j]).p) ∧
        (∀ i ∈ l, IsReady Js exec τ i → (Js[i]).p ≤ (Js[j]).p)) := by
    intro l
    induction l with
    | nil =>
      intro init hinit
      refine ⟨fun h ↦ ⟨h, fun _ hi ↦ by cases hi⟩, fun j hj ↦ ?_⟩
      simp only [List.foldl_nil] at hj
      refine ⟨hinit j hj, fun j₀ hj₀ ↦ ?_, fun _ hi _ ↦ by cases hi⟩
      rw [hj] at hj₀
      cases Option.some.inj hj₀
      exact le_rfl
    | cons x xs ih =>
      intro init hinit
      have hstep_init : ∀ j, t2BestStep Js exec τ init x = some j → IsReady Js exec τ j := by
        intro j hj
        unfold t2BestStep at hj
        split_ifs at hj with hx
        · cases init with
          | none =>
            have : x = j := Option.some.inj hj
            subst this; exact hx
          | some best =>
            dsimp only at hj
            split_ifs at hj
            · have : x = j := Option.some.inj hj
              subst this; exact hx
            · have : best = j := Option.some.inj hj
              subst this; exact hinit best rfl
        · exact hinit j hj
      have hih := ih (t2BestStep Js exec τ init x) hstep_init
      simp only [List.foldl_cons]
      constructor
      · intro hnone
        rcases hih.1 hnone with ⟨hstep_none, hxs⟩
        have hinit_none : init = none ∧ ¬ IsReady Js exec τ x := by
          unfold t2BestStep at hstep_none
          split_ifs at hstep_none with hx
          · cases init with
            | none => cases hstep_none
            | some best =>
              dsimp only at hstep_none
              split_ifs at hstep_none
          · exact ⟨hstep_none, hx⟩
        refine ⟨hinit_none.1, fun i hi ↦ ?_⟩
        simp only [List.mem_cons] at hi
        rcases hi with rfl | hi
        · exact hinit_none.2
        · exact hxs i hi
      · intro j hj
        rcases hih.2 j hj with ⟨hj_ready, hge_step, hxs⟩
        have hge_init : ∀ j₀, init = some j₀ → (Js[j₀]).p ≤ (Js[j]).p := by
          intro j₀ hj₀
          unfold t2BestStep at hge_step
          rw [hj₀] at hge_step
          by_cases hx : IsReady Js exec τ x
          · simp only [hx, ↓reduceIte] at hge_step
            by_cases hlt : (Js[j₀]).p < (Js[x]).p
            · simp only [hlt, ↓reduceIte] at hge_step
              exact le_trans (le_of_lt hlt) (hge_step x rfl)
            · simp only [hlt, ↓reduceIte] at hge_step
              exact hge_step j₀ rfl
          · simp only [hx, ↓reduceIte] at hge_step
            exact hge_step j₀ rfl
        have hge_x : IsReady Js exec τ x → (Js[x]).p ≤ (Js[j]).p := by
          intro hx
          unfold t2BestStep at hge_step
          simp only [hx, ↓reduceIte] at hge_step
          cases init with
          | none => exact hge_step x rfl
          | some best =>
            dsimp only at hge_step
            by_cases hlt : (Js[best]).p < (Js[x]).p
            · simp only [hlt, ↓reduceIte] at hge_step
              exact hge_step x rfl
            · simp only [hlt, ↓reduceIte] at hge_step
              exact le_trans (not_lt.mp hlt) (hge_step best rfl)
        refine ⟨hj_ready, hge_init, fun i hi hir ↦ ?_⟩
        simp only [List.mem_cons] at hi
        rcases hi with rfl | hi
        · exact hge_x hir
        · exact hxs i hi hir
  have hmain := hfold (List.finRange Js.length) none (fun _ h ↦ by cases h)
  constructor
  · intro hnone i
    exact (hmain.1 hnone).2 i (List.mem_finRange i)
  · intro j hj
    rcases hmain.2 j hj with ⟨hjr, -, hmax⟩
    exact ⟨hjr, fun i hi ↦ hmax i (List.mem_finRange i) hi⟩

theorem thresh2Blocker_none_iff {Js : List Job} {exec : Fin Js.length → Option ℝ}
    {τ : ℝ} {j : Fin Js.length} :
    thresh2Blocker Js exec τ j = none ↔ ∀ k, ¬ IsBlocker Js exec τ j k := by
  classical
  unfold thresh2Blocker
  rw [List.head?_eq_none_iff, List.filter_eq_nil_iff]
  simp only [List.mem_finRange, true_implies, decide_eq_true_eq]

theorem thresh2Blocker_some_spec {Js : List Job} {exec : Fin Js.length → Option ℝ}
    {τ : ℝ} {j k : Fin Js.length} (h : thresh2Blocker Js exec τ j = some k) :
    IsBlocker Js exec τ j k := by
  classical
  unfold thresh2Blocker at h
  have hmem := List.mem_of_head? h
  exact of_decide_eq_true (List.mem_filter.mp hmem).2

theorem blocker_lt_r {Js : List Job} {exec : Fin Js.length → Option ℝ} {τ : ℝ}
    {j k : Fin Js.length} (hj : IsReady Js exec τ j)
    (hmax : ∀ i, IsReady Js exec τ i → (Js[i]).p ≤ (Js[j]).p)
    (hk : IsBlocker Js exec τ j k) : τ < (Js[k]).r := by
  by_contra hle
  push Not at hle
  have hkr : IsReady Js exec τ k := by
    refine ⟨hk.1, hk.2.2.1, hle, ?_, by linarith [hj.2.2.2.2, hk.2.2.2.2.1]⟩
    have hmax_eq : max τ (Js[k]).r = τ := max_eq_left hle
    have hfeas := hk.2.2.2.1
    rwa [hmax_eq] at hfeas
  have := hmax k hkr
  linarith [hj.2.2.2.2, hk.2.2.2.2.1]

private theorem execBefore_eq_self_of_lt {n : ℕ} (exec : Fin n → Option ℝ) {τ : ℝ}
    (hlt : ∀ i s, exec i = some s → s < τ) : execBefore exec τ = exec := by
  classical
  funext i
  unfold execBefore
  cases h : exec i with
  | none => rfl
  | some s => simp [hlt i s h]

private theorem execBefore_update_none_of_le {n : ℕ} (exec : Fin n → Option ℝ)
    {j : Fin n} (hj : exec j = none) {τ τ' : ℝ} (h : τ' ≤ τ) :
    execBefore (fun i ↦ if i = j then some τ else exec i) τ' = execBefore exec τ' := by
  classical
  funext i
  unfold execBefore
  by_cases hij : i = j
  · subst hij
    have hnot : ¬ τ < τ' := not_lt.mpr h
    simp [hj, hnot]
  · simp [hij]

/-! ### Invariant, Termination Potential, Validity, and Event Characterization -/

private def LastLe (last : Option ℝ) (x : ℝ) : Prop :=
  match last with
  | none => False
  | some t => x ≤ t

private def LastLt (last : Option ℝ) (x : ℝ) : Prop :=
  match last with
  | none => True
  | some t => t < x

/-- Full loop invariant for `thresh2Loop`. -/
private def T2Inv (Js : List Job) (st : Thresh2State Js.length) (last : Option ℝ) : Prop :=
  IsValidSchedule Js st.exec ∧
  (∀ i s, st.exec i = some s → 0 < (Js[i]).p ∧ LastLe last s) ∧
  (st.busyUntil = none → ∀ i, st.exec i = none) ∧
  (∀ b, st.busyUntil = some b →
    (∃ i s, st.exec i = some s ∧ s + (Js[i]).p = b) ∧
    (∀ i s, st.exec i = some s →
      s + (Js[i]).p ≤ b ∧ (s + (Js[i]).p = b ∨ LastLe last (s + (Js[i]).p)))) ∧
  (∀ j s, st.exec j = some s →
    IsReady Js (execBefore st.exec s) s j ∧
    (∀ i, IsReady Js (execBefore st.exec s) s i → (Js[i]).p ≤ (Js[j]).p) ∧
    (∀ k, ¬ IsBlocker Js (execBefore st.exec s) s j k)) ∧
  (∀ τ, (τ ∈ thresh2BaseTimes Js ∨ ∃ j s, st.exec j = some s ∧ τ = s + (Js[j]).p) →
    LastLe last τ →
    (∀ j s, st.exec j = some s → ¬ (s ≤ τ ∧ τ < s + (Js[j]).p)) →
    (∃ i, IsReady Js (execBefore st.exec τ) τ i) →
    ∃ j k, thresh2BestReady Js (execBefore st.exec τ) τ = some j ∧
      thresh2Blocker Js (execBefore st.exec τ) τ j = some k)

private theorem thresh2NextTime_some_spec {Js : List Job} {st : Thresh2State Js.length}
    {last : Option ℝ} {τ : ℝ} (h : thresh2NextTime Js st last = some τ) :
    τ ∈ thresh2CandTimes Js st ∧ LastLt last τ ∧
    ∀ x ∈ thresh2CandTimes Js st, LastLt last x → τ ≤ x := by
  classical
  unfold thresh2NextTime at h
  dsimp only at h
  split_ifs at h with hne
  have hτ : _ = τ := Option.some.inj h
  subst hτ
  cases last with
  | none =>
    refine ⟨Finset.min'_mem _ hne, trivial, fun x hx _ ↦ Finset.min'_le _ x hx⟩
  | some t =>
    have hmem := Finset.mem_filter.mp (Finset.min'_mem _ hne)
    exact ⟨hmem.1, hmem.2, fun x hx hxt ↦ Finset.min'_le _ x (Finset.mem_filter.mpr ⟨hx, hxt⟩)⟩

private theorem thresh2NextTime_none_spec {Js : List Job} {st : Thresh2State Js.length}
    {last : Option ℝ} (h : thresh2NextTime Js st last = none) :
    ∀ x ∈ thresh2CandTimes Js st, LastLe last x := by
  classical
  unfold thresh2NextTime at h
  dsimp only at h
  split_ifs at h with hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  cases last with
  | none =>
    dsimp only at hne
    intro x hx
    rw [hne] at hx
    cases hx
  | some t =>
    dsimp only at hne
    intro x hx
    by_contra hlt
    dsimp only [LastLe] at hlt
    push Not at hlt
    have hmem : x ∈ (thresh2CandTimes Js st).filter (fun y ↦ t < y) :=
      Finset.mem_filter.mpr ⟨hx, hlt⟩
    rw [hne] at hmem
    cases hmem

private theorem t2Inv_step {Js : List Job} {st : Thresh2State Js.length} {last : Option ℝ}
    {τ : ℝ} (hinv : T2Inv Js st last) (hnext : thresh2NextTime Js st last = some τ) :
    T2Inv Js (thresh2StepAt Js st τ) (some τ) := by
  classical
  rcases thresh2NextTime_some_spec hnext with ⟨hτ_cand, hτ_gt, hτ_min⟩
  rcases hinv with ⟨hval, hpos_le, hnone_exec, hsome_busy, hE1, hE2⟩
  have hlast_lt_τ : ∀ x, LastLe last x → x < τ := by
    cases last with
    | none => intro _ h; exact False.elim h
    | some t => intro x h; exact lt_of_le_of_lt h hτ_gt
  have hno_between : ∀ x,
      (x ∈ thresh2BaseTimes Js ∨ ∃ j s, st.exec j = some s ∧ x = s + (Js[j]).p) →
      x ≤ τ → x = τ ∨ LastLe last x := by
    intro x hx hxle
    rcases eq_or_lt_of_le hxle with rfl | hxlt
    · left; rfl
    · right
      by_contra hnot
      have hlt_last : LastLt last x := by
        cases last with
        | none => trivial
        | some t => exact lt_of_not_ge hnot
      have hxcand : x ∈ thresh2CandTimes Js st := by
        rcases hx with hbase | ⟨j, s, hjs, rfl⟩
        · unfold thresh2CandTimes
          cases st.busyUntil with
          | none => exact hbase
          | some b => exact Finset.mem_insert_of_mem hbase
        · cases hb : st.busyUntil with
          | none =>
            rw [hnone_exec hb j] at hjs; cases hjs
          | some b =>
            rcases (hsome_busy b hb).2 j s hjs with ⟨-, heq | hle⟩
            · unfold thresh2CandTimes
              rw [hb, heq]
              exact Finset.mem_insert_self b _
            · exact absurd hle hnot
      have := hτ_min x hxcand hlt_last
      linarith
  have hexec_lt_τ : ∀ i s, st.exec i = some s → s < τ := fun i s h ↦
    hlast_lt_τ s (hpos_le i s h).2
  have hexBefore_τ : execBefore st.exec τ = st.exec :=
    execBefore_eq_self_of_lt st.exec hexec_lt_τ
  unfold thresh2StepAt
  dsimp only
  by_cases hbusy : (match st.busyUntil with | none => False | some b => τ < b)
  · simp only [hbusy, ↓reduceIte]
    have hbusy_witness : ∃ j s, st.exec j = some s ∧ s ≤ τ ∧ τ < s + (Js[j]).p := by
      cases hb : st.busyUntil with
      | none => rw [hb] at hbusy; exact False.elim hbusy
      | some b =>
        rw [hb] at hbusy
        rcases (hsome_busy b hb).1 with ⟨j, s, hjs, hsb⟩
        exact ⟨j, s, hjs, le_of_lt (hexec_lt_τ j s hjs), by linarith⟩
    refine ⟨hval, fun i s h ↦ ⟨(hpos_le i s h).1, le_of_lt (hexec_lt_τ i s h)⟩, hnone_exec,
      fun b hb ↦ ⟨(hsome_busy b hb).1, fun i s h ↦
        ⟨((hsome_busy b hb).2 i s h).1,
          ((hsome_busy b hb).2 i s h).2.imp id fun hl ↦ le_of_lt (hlast_lt_τ _ hl)⟩⟩,
      hE1, ?_⟩
    intro τ' hτ' hτ'_le hidle hready
    rcases hno_between τ' hτ' hτ'_le with rfl | hle_last
    · rcases hbusy_witness with ⟨j, s, hjs, h1, h2⟩
      exact False.elim (hidle j s hjs ⟨h1, h2⟩)
    · exact hE2 τ' hτ' hle_last hidle hready
  · simp only [hbusy, ↓reduceIte]
    have hnot_busy : ∀ j s, st.exec j = some s → s + (Js[j]).p ≤ τ := by
      intro j s hjs
      cases hb : st.busyUntil with
      | none => rw [hnone_exec hb j] at hjs; cases hjs
      | some b =>
        rw [hb] at hbusy
        have h1 : b ≤ τ := not_lt.mp hbusy
        exact le_trans ((hsome_busy b hb).2 j s hjs).1 h1
    cases hbest : thresh2BestReady Js st.exec τ with
    | none =>
      dsimp only
      refine ⟨hval, fun i s h ↦ ⟨(hpos_le i s h).1, le_of_lt (hexec_lt_τ i s h)⟩, hnone_exec,
        fun b hb ↦ ⟨(hsome_busy b hb).1, fun i s h ↦
          ⟨((hsome_busy b hb).2 i s h).1, Or.inr (hnot_busy i s h)⟩⟩, hE1, ?_⟩
      intro τ' hτ' hτ'_le hidle hready
      rcases hno_between τ' hτ' hτ'_le with rfl | hle_last
      · rw [hexBefore_τ] at hready
        rcases hready with ⟨i, hi⟩
        exact False.elim (thresh2BestReady_spec.1 hbest i hi)
      · exact hE2 τ' hτ' hle_last hidle hready
    | some j =>
      dsimp only
      cases hblk : thresh2Blocker Js st.exec τ j with
      | some k =>
        dsimp only
        refine ⟨hval, fun i s h ↦ ⟨(hpos_le i s h).1, le_of_lt (hexec_lt_τ i s h)⟩, hnone_exec,
          fun b hb ↦ ⟨(hsome_busy b hb).1, fun i s h ↦
            ⟨((hsome_busy b hb).2 i s h).1, Or.inr (hnot_busy i s h)⟩⟩, hE1, ?_⟩
        intro τ' hτ' hτ'_le hidle hready
        rcases hno_between τ' hτ' hτ'_le with rfl | hle_last
        · rw [hexBefore_τ]
          exact ⟨j, k, hbest, hblk⟩
        · exact hE2 τ' hτ' hle_last hidle hready
      | none =>
        dsimp only
        rcases thresh2BestReady_spec.2 j hbest with ⟨hj_ready, hj_max⟩
        have hj_noblk : ∀ k, ¬ IsBlocker Js st.exec τ j k := thresh2Blocker_none_iff.mp hblk
        let newExec : Fin Js.length → Option ℝ := fun i ↦ if i = j then some τ else st.exec i
        have hval_new : IsValidSchedule Js newExec := by
          rw [isValidSchedule_iff]
          have hv := isValidSchedule_iff.mp hval
          refine ⟨?_, ?_⟩
          · intro i s hs
            by_cases hij : i = j
            · subst hij
              simp only [newExec, ↓reduceIte, Option.some.injEq] at hs
              subst hs
              exact ⟨hj_ready.2.2.1, hj_ready.2.2.2.1⟩
            · simp only [newExec, hij, ↓reduceIte] at hs
              exact hv.1 i s hs
          · intro i₁ i₂ s₁ s₂ hne hs₁ hs₂
            by_cases h1 : i₁ = j
            · subst h1
              have h2 : i₂ ≠ i₁ := hne.symm
              simp only [newExec, ↓reduceIte, Option.some.injEq] at hs₁
              simp only [newExec, h2, ↓reduceIte] at hs₂
              subst hs₁
              exact (Job.disjoint_execInterval_of_le (hnot_busy i₂ s₂ hs₂)).symm
            · by_cases h2 : i₂ = j
              · subst h2
                simp only [newExec, h1, ↓reduceIte] at hs₁
                simp only [newExec, ↓reduceIte, Option.some.injEq] at hs₂
                subst hs₂
                exact Job.disjoint_execInterval_of_le (hnot_busy i₁ s₁ hs₁)
              · simp only [newExec, h1, h2, ↓reduceIte] at hs₁ hs₂
                exact hv.2 i₁ i₂ s₁ s₂ hne hs₁ hs₂
        refine ⟨hval_new, ?_, (fun h ↦ by cases h), ?_, ?_, ?_⟩
        · intro i s hs
          by_cases hij : i = j
          · subst hij
            simp only [↓reduceIte, Option.some.injEq] at hs
            subst hs
            exact ⟨hj_ready.2.2.2.2, le_rfl⟩
          · simp only [hij, ↓reduceIte] at hs
            exact ⟨(hpos_le i s hs).1, le_of_lt (hexec_lt_τ i s hs)⟩
        · intro b hb
          have hbeq : τ + (Js[j]).p = b := Option.some.inj hb
          subst hbeq
          refine ⟨⟨j, τ, by simp, rfl⟩, ?_⟩
          intro i s hs
          by_cases hij : i = j
          · subst hij
            simp only [↓reduceIte, Option.some.injEq] at hs
            subst hs
            exact ⟨le_rfl, Or.inl rfl⟩
          · simp only [hij, ↓reduceIte] at hs
            have hle := hnot_busy i s hs
            exact ⟨by linarith [hj_ready.2.2.2.2], Or.inr hle⟩
        · intro i s hs
          by_cases hij : i = j
          · subst hij
            simp only [↓reduceIte, Option.some.injEq] at hs
            subst hs
            have heb : execBefore newExec τ = st.exec := by
              rw [execBefore_update_none_of_le st.exec hj_ready.1 le_rfl, hexBefore_τ]
            rw [heb]
            exact ⟨hj_ready, hj_max, hj_noblk⟩
          · simp only [hij, ↓reduceIte] at hs
            have hslt : s < τ := hexec_lt_τ i s hs
            have heb : execBefore newExec s = execBefore st.exec s :=
              execBefore_update_none_of_le st.exec hj_ready.1 (le_of_lt hslt)
            rw [heb]
            exact hE1 i s hs
        · intro τ' hτ' hτ'_le hidle hready
          have hτ'_old : τ' ∈ thresh2BaseTimes Js ∨
              ∃ u s, st.exec u = some s ∧ τ' = s + (Js[u]).p := by
            rcases hτ' with hbase | ⟨u, s, hus, rfl⟩
            · exact Or.inl hbase
            · by_cases huj : u = j
              · subst huj
                simp only [↓reduceIte, Option.some.injEq] at hus
                subst hus
                dsimp only [LastLe] at hτ'_le
                linarith [hj_ready.2.2.2.2]
              · simp only [huj, ↓reduceIte] at hus
                exact Or.inr ⟨u, s, hus, rfl⟩
          rcases hno_between τ' hτ'_old hτ'_le with hτeq | hle_last
          · subst hτeq
            exact False.elim
              (hidle j τ' (by simp) ⟨le_rfl, by linarith [hj_ready.2.2.2.2]⟩)
          · have hlt_τ : τ' < τ := hlast_lt_τ τ' hle_last
            have heb : execBefore newExec τ' = execBefore st.exec τ' :=
              execBefore_update_none_of_le st.exec hj_ready.1 (le_of_lt hlt_τ)
            rw [heb] at hready ⊢
            have hidle_old : ∀ u s, st.exec u = some s → ¬ (s ≤ τ' ∧ τ' < s + (Js[u]).p) := by
              intro u s hus
              have huj : u ≠ j := fun h ↦ by rw [h, hj_ready.1] at hus; cases hus
              exact hidle u s (by simp [huj, hus])
            exact hE2 τ' hτ'_old hle_last hidle_old hready

/-- Termination potential `Φ(st, last)` strictly decreasing at every `thresh2Loop` step. -/
private noncomputable def t2Pot (Js : List Job) (st : Thresh2State Js.length)
    (last : Option ℝ) : ℕ := by
  classical
  exact ((thresh2BaseTimes Js).filter fun x ↦ LastLt last x).card +
    2 * (Finset.univ.filter fun i : Fin Js.length ↦ st.exec i = none).card +
    match st.busyUntil with
    | none => 0
    | some b => if LastLt last b then 1 else 0

private theorem t2Pot_step_lt {Js : List Job} {st : Thresh2State Js.length} {last : Option ℝ}
    {τ : ℝ} (hnext : thresh2NextTime Js st last = some τ) :
    t2Pot Js (thresh2StepAt Js st τ) (some τ) < t2Pot Js st last := by
  classical
  rcases thresh2NextTime_some_spec hnext with ⟨hτ_cand, hτ_gt, -⟩
  have hB_sub : ((thresh2BaseTimes Js).filter fun x ↦ LastLt (some τ) x) ⊆
      ((thresh2BaseTimes Js).filter fun x ↦ LastLt last x) := by
    intro x hx
    simp only [Finset.mem_filter] at hx ⊢
    refine ⟨hx.1, ?_⟩
    cases last with
    | none => trivial
    | some t => exact lt_trans hτ_gt hx.2
  have hB_le := Finset.card_le_card hB_sub
  have hB_lt_of_mem : τ ∈ thresh2BaseTimes Js →
      ((thresh2BaseTimes Js).filter fun x ↦ LastLt (some τ) x).card <
      ((thresh2BaseTimes Js).filter fun x ↦ LastLt last x).card := by
    intro hmem
    refine Finset.card_lt_card ⟨hB_sub, ?_⟩
    rw [Finset.not_subset]
    exact ⟨τ, Finset.mem_filter.mpr ⟨hmem, hτ_gt⟩, fun h ↦ lt_irrefl τ (Finset.mem_filter.mp h).2⟩
  have hsame : t2Pot Js st (some τ) < t2Pot Js st last := by
    unfold t2Pot
    by_cases hbase : τ ∈ thresh2BaseTimes Js
    · have hB_lt := hB_lt_of_mem hbase
      have hC_le : (match st.busyUntil with
          | none => 0 | some b => if LastLt (some τ) b then 1 else 0) ≤
          (match st.busyUntil with
          | none => 0 | some b => if LastLt last b then 1 else 0) := by
        cases st.busyUntil with
        | none => exact le_rfl
        | some b =>
          dsimp only
          split_ifs with h1 h2
          · exact le_rfl
          · exfalso
            apply h2
            cases last with
            | none => trivial
            | some t => exact lt_trans hτ_gt h1
          · exact Nat.zero_le 1
          · exact le_rfl
      omega
    · cases hb : st.busyUntil with
      | none =>
        unfold thresh2CandTimes at hτ_cand
        rw [hb] at hτ_cand
        exact False.elim (hbase hτ_cand)
      | some b =>
        unfold thresh2CandTimes at hτ_cand
        rw [hb] at hτ_cand
        have hτb : τ = b := (Finset.mem_insert.mp hτ_cand).resolve_right hbase
        subst hτb
        have hC0 : (if LastLt (some τ) τ then 1 else 0) = 0 := by simp [LastLt]
        have hC1 : (if LastLt last τ then 1 else 0) = 1 := by simp [hτ_gt]
        dsimp only
        simp only [hC0, hC1]
        omega
  unfold thresh2StepAt
  dsimp only
  split_ifs with hbusy
  · exact hsame
  · cases hbest : thresh2BestReady Js st.exec τ with
    | none => dsimp only; exact hsame
    | some j =>
      dsimp only
      cases hblk : thresh2Blocker Js st.exec τ j with
      | some _ => dsimp only; exact hsame
      | none =>
        dsimp only
        have hj_none : st.exec j = none := (thresh2BestReady_spec.2 j hbest).1.1
        unfold t2Pot
        dsimp only
        have hU_lt : (Finset.univ.filter fun i : Fin Js.length ↦
            (if i = j then some τ else st.exec i) = none).card <
            (Finset.univ.filter fun i : Fin Js.length ↦ st.exec i = none).card := by
          refine Finset.card_lt_card ⟨?_, ?_⟩
          · intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
            by_cases hij : i = j
            · subst hij; simp at hi
            · simpa [hij] using hi
          · rw [Finset.not_subset]
            exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_none⟩,
              fun h ↦ by have := (Finset.mem_filter.mp h).2; simp at this⟩
        have hC_bound : (if LastLt (some τ) (τ + (Js[j]).p) then 1 else 0) ≤ 1 := by
          split_ifs <;> omega
        omega

private theorem thresh2Loop_inv_and_done (Js : List Job) (fuel : ℕ)
    (st : Thresh2State Js.length) (last : Option ℝ)
    (hinv : T2Inv Js st last) (hfuel : t2Pot Js st last < fuel) :
    let fin := thresh2Loop Js fuel st last
    ∃ last', T2Inv Js fin last' ∧ thresh2NextTime Js fin last' = none := by
  induction fuel generalizing st last with
  | zero => omega
  | succ f ih =>
    unfold thresh2Loop
    cases hnext : thresh2NextTime Js st last with
    | none => exact ⟨last, hinv, hnext⟩
    | some τ =>
      have hpot := t2Pot_step_lt hnext
      exact ih (thresh2StepAt Js st τ) (some τ) (t2Inv_step hinv hnext) (by omega)

private theorem thresh2Loop_fuel_indep (Js : List Job) (f₁ f₂ : ℕ)
    (st : Thresh2State Js.length) (last : Option ℝ)
    (h1 : t2Pot Js st last < f₁) (h2 : t2Pot Js st last < f₂) :
    thresh2Loop Js f₁ st last = thresh2Loop Js f₂ st last := by
  induction f₁ generalizing f₂ st last with
  | zero => omega
  | succ k₁ ih =>
    cases f₂ with
    | zero => omega
    | succ k₂ =>
      unfold thresh2Loop
      cases hnext : thresh2NextTime Js st last with
      | none => rfl
      | some τ =>
        have hpot := t2Pot_step_lt hnext
        exact ih k₂ (thresh2StepAt Js st τ) (some τ) (by omega) (by omega)

private theorem t2Pot_init_lt (Js : List Job) :
    t2Pot Js ⟨fun _ ↦ none, none⟩ none < 3 * Js.length + 1 := by
  classical
  unfold t2Pot
  dsimp only
  have hB : ((thresh2BaseTimes Js).filter fun x ↦ LastLt none x).card ≤ Js.length := by
    calc ((thresh2BaseTimes Js).filter fun x ↦ LastLt none x).card
        ≤ (thresh2BaseTimes Js).card := Finset.card_filter_le _ _
      _ ≤ (Finset.univ : Finset (Fin Js.length)).card := by
        unfold thresh2BaseTimes
        exact Finset.card_image_le
      _ = Js.length := by simp
  have hU : (Finset.univ.filter fun _ : Fin Js.length ↦ (none : Option ℝ) = none).card ≤
      Js.length := by
    calc (Finset.univ.filter fun _ : Fin Js.length ↦ (none : Option ℝ) = none).card
        ≤ (Finset.univ : Finset (Fin Js.length)).card := Finset.card_filter_le _ _
      _ = Js.length := by simp
  omega

private theorem t2Inv_init (Js : List Job) : T2Inv Js ⟨fun _ ↦ none, none⟩ none := by
  refine ⟨isValidSchedule_empty Js, fun _ _ h ↦ (by cases h), fun _ _ ↦ rfl,
    fun _ h ↦ (by cases h), fun _ _ h ↦ (by cases h), fun _ _ h ↦ False.elim h⟩

/-- Complete characterization of `thresh2Run Js`: valid schedule, positive lengths, start
maximality / non-blocking, and idle-event blocking at all event times. -/
theorem thresh2Run_char (Js : List Job) :
    let final := thresh2Run Js
    IsValidSchedule Js final ∧
    (∀ i s, final i = some s → 0 < (Js[i]).p) ∧
    (∀ j s, final j = some s →
      IsReady Js (execBefore final s) s j ∧
      (∀ i, IsReady Js (execBefore final s) s i → (Js[i]).p ≤ (Js[j]).p) ∧
      (∀ k, ¬ IsBlocker Js (execBefore final s) s j k)) ∧
    (∀ τ, (τ ∈ thresh2BaseTimes Js ∨ ∃ j s, final j = some s ∧ τ = s + (Js[j]).p) →
      (∀ j s, final j = some s → ¬ (s ≤ τ ∧ τ < s + (Js[j]).p)) →
      (∃ i, IsReady Js (execBefore final τ) τ i) →
      ∃ j k, thresh2BestReady Js (execBefore final τ) τ = some j ∧
        thresh2Blocker Js (execBefore final τ) τ j = some k) := by
  rcases thresh2Loop_inv_and_done Js (3 * Js.length + 1) ⟨fun _ ↦ none, none⟩ none
    (t2Inv_init Js) (t2Pot_init_lt Js) with ⟨last', hinv, hdone⟩
  rcases hinv with ⟨hval, hpos, hnone, hbusy, hE1, hE2⟩
  have hall_cand := thresh2NextTime_none_spec hdone
  refine ⟨hval, fun i s h ↦ (hpos i s h).1, hE1, ?_⟩
  intro τ hτ hidle hready
  have hτ_le : LastLe last' τ := by
    rcases hτ with hbase | ⟨j, s, hjs, rfl⟩
    · apply hall_cand τ
      unfold thresh2CandTimes
      cases hst : (thresh2Loop Js (3 * Js.length + 1) ⟨fun _ ↦ none, none⟩ none).busyUntil with
      | none => exact hbase
      | some b => exact Finset.mem_insert_of_mem hbase
    · unfold thresh2Run at hjs
      cases hst : (thresh2Loop Js (3 * Js.length + 1) ⟨fun _ ↦ none, none⟩ none).busyUntil with
      | none => rw [hnone hst j] at hjs; cases hjs
      | some b =>
        rcases (hbusy b hst).2 j s hjs with ⟨-, heq | hle⟩
        · rw [heq]
          apply hall_cand b
          unfold thresh2CandTimes
          rw [hst]
          exact Finset.mem_insert_self b _
        · exact hle
  exact hE2 τ hτ hτ_le hidle hready

theorem thresh2Run_valid (Js : List Job) : IsValidSchedule Js (thresh2Run Js) :=
  (thresh2Run_char Js).1

/-! ### Online Causality of `thresh2Run` -/

private def T2Agree (Js rest : List Job) (st₁ : Thresh2State Js.length)
    (st₂ : Thresh2State (Js ++ rest).length) : Prop :=
  st₁.busyUntil = st₂.busyUntil ∧
  (∀ i : Fin Js.length, st₁.exec i = st₂.exec (i.castLE (by simp))) ∧
  (∀ i : Fin (Js ++ rest).length, Js.length ≤ i.1 → st₂.exec i = none)

private theorem thresh2StepAt_agree (Js rest : List Job) {τ₀ τ : ℝ}
    (hrest_a : ∀ J ∈ rest, τ₀ < J.a) (hτ : τ ≤ τ₀)
    (st₁ : Thresh2State Js.length) (st₂ : Thresh2State (Js ++ rest).length)
    (hag : T2Agree Js rest st₁ st₂) :
    T2Agree Js rest (thresh2StepAt Js st₁ τ) (thresh2StepAt (Js ++ rest) st₂ τ) := by
  classical
  have hle_len : Js.length ≤ (Js ++ rest).length := by simp
  rcases hag with ⟨hbusy, hex, hrest⟩
  have hgetL : ∀ i : Fin Js.length, (Js ++ rest)[i.castLE hle_len] = Js[i] := by
    intro i; change (Js ++ rest)[i.1] = Js[i.1]; exact List.getElem_append_left i.2
  have hrest_gt : ∀ i : Fin (Js ++ rest).length, Js.length ≤ i.1 → τ < ((Js ++ rest)[i]).a := by
    intro i hi
    have hmem : (Js ++ rest)[i] ∈ rest := by
      change (Js ++ rest)[i.1] ∈ rest
      rw [List.getElem_append_right hi]
      exact List.getElem_mem (by have := i.2; simp at this; omega)
    linarith [hrest_a _ hmem]
  have hready_iff : ∀ i : Fin Js.length,
      IsReady Js st₁.exec τ i ↔ IsReady (Js ++ rest) st₂.exec τ (i.castLE hle_len) := by
    intro i
    simp only [IsReady, hex i, hgetL i]
  have hready_rest : ∀ i : Fin (Js ++ rest).length, Js.length ≤ i.1 →
      ¬ IsReady (Js ++ rest) st₂.exec τ i := by
    intro i hi h
    linarith [hrest_gt i hi, h.2.1]
  have hfin_split : List.finRange (Js ++ rest).length =
      (List.finRange Js.length).map (Fin.castLE hle_len) ++
      (List.finRange rest.length).map fun k ↦ ⟨Js.length + k.1, by simp⟩ := by
    apply List.ext_getElem
    · simp
    · intro n hn₁ hn₂
      apply Fin.ext
      by_cases hlt : n < Js.length
      · rw [List.getElem_append_left (by simp [hlt])]; simp
      · rw [List.getElem_append_right (by simp; omega)]; simp; omega
  have hbest_eq : thresh2BestReady (Js ++ rest) st₂.exec τ =
      (thresh2BestReady Js st₁.exec τ).map (Fin.castLE hle_len) := by
    unfold thresh2BestReady
    rw [hfin_split, List.foldl_append, List.foldl_map, List.foldl_map]
    have hpref : ∀ (l : List (Fin Js.length)) (acc : Option (Fin Js.length)),
        l.foldl (fun a i ↦ t2BestStep (Js ++ rest) st₂.exec τ a (i.castLE hle_len))
          (acc.map (Fin.castLE hle_len)) =
        (l.foldl (t2BestStep Js st₁.exec τ) acc).map (Fin.castLE hle_len) := by
      intro l
      induction l with
      | nil => intro acc; rfl
      | cons i is ih =>
        intro acc
        simp only [List.foldl_cons]
        have hstep : t2BestStep (Js ++ rest) st₂.exec τ (acc.map (Fin.castLE hle_len))
            (i.castLE hle_len) = (t2BestStep Js st₁.exec τ acc i).map (Fin.castLE hle_len) := by
          unfold t2BestStep
          by_cases hir : IsReady Js st₁.exec τ i
          · have hir2 := (hready_iff i).mp hir
            simp only [hir, hir2, ↓reduceIte]
            cases acc with
            | none => rfl
            | some b =>
              simp only [Option.map_some, hgetL b, hgetL i]
              split_ifs <;> rfl
          · have hir2 : ¬ IsReady (Js ++ rest) st₂.exec τ (i.castLE hle_len) :=
              fun h ↦ hir ((hready_iff i).mpr h)
            simp [hir, hir2]
        rw [hstep]
        exact ih _
    have hsuf : ∀ (l : List (Fin rest.length)) (acc : Option (Fin (Js ++ rest).length)),
        l.foldl (fun a k ↦
          t2BestStep (Js ++ rest) st₂.exec τ a ⟨Js.length + k.1, by simp⟩) acc = acc := by
      intro l
      induction l with
      | nil => intro acc; rfl
      | cons k ks ih =>
        intro acc
        simp only [List.foldl_cons]
        have hstep : t2BestStep (Js ++ rest) st₂.exec τ acc ⟨Js.length + k.1, by simp⟩ = acc := by
          unfold t2BestStep
          have hnr := hready_rest ⟨Js.length + k.1, by simp⟩ (Nat.le_add_right _ _)
          simp [hnr]
        rw [hstep]
        exact ih acc
    exact (hsuf (List.finRange rest.length) _).trans (hpref (List.finRange Js.length) none)
  have hblk_none_iff : ∀ j : Fin Js.length,
      thresh2Blocker Js st₁.exec τ j = none ↔
      thresh2Blocker (Js ++ rest) st₂.exec τ (j.castLE hle_len) = none := by
    intro j
    rw [thresh2Blocker_none_iff, thresh2Blocker_none_iff]
    constructor
    · intro h k hk
      by_cases hlt : k.1 < Js.length
      · apply h ⟨k.1, hlt⟩
        have hkeq : (⟨k.1, hlt⟩ : Fin Js.length).castLE hle_len = k := Fin.ext rfl
        rw [← hkeq] at hk
        refine ⟨by rw [hex]; exact hk.1, fun heq ↦ hk.2.1 (congrArg (Fin.castLE hle_len) heq), ?_⟩
        have h22 := hk.2.2
        rw [hgetL ⟨k.1, hlt⟩, hgetL j] at h22
        exact h22
      · linarith [hrest_gt k (by omega), hk.2.2.1]
    · intro h k hk
      apply h (k.castLE hle_len)
      refine ⟨by rw [← hex]; exact hk.1,
        fun heq ↦ hk.2.1 (Fin.castLE_injective hle_len heq), ?_⟩
      simpa [hgetL] using hk.2.2
  unfold thresh2StepAt
  dsimp only
  rw [← hbusy]
  by_cases hbu : (match st₁.busyUntil with | none => False | some b => τ < b)
  · simp only [hbu, ↓reduceIte]
    exact ⟨hbusy, hex, hrest⟩
  · simp only [hbu, ↓reduceIte, hbest_eq]
    cases hbest : thresh2BestReady Js st₁.exec τ with
    | none => dsimp only; exact ⟨hbusy, hex, hrest⟩
    | some j =>
      simp only [Option.map_some]
      cases hblk1 : thresh2Blocker Js st₁.exec τ j with
      | some k1 =>
        have hblk2_ne : thresh2Blocker (Js ++ rest) st₂.exec τ (j.castLE hle_len) ≠ none := by
          intro h2
          rw [(hblk_none_iff j).mpr h2] at hblk1
          cases hblk1
        cases hblk2 : thresh2Blocker (Js ++ rest) st₂.exec τ (j.castLE hle_len) with
        | none => exact False.elim (hblk2_ne hblk2)
        | some _ => dsimp only; exact ⟨hbusy, hex, hrest⟩
      | none =>
        have hblk2 := (hblk_none_iff j).mp hblk1
        rw [hblk2]
        dsimp only
        refine ⟨by simp [hgetL j], ?_, ?_⟩
        · intro i
          by_cases hij : i = j
          · subst hij; simp
          · have hij' : i.castLE hle_len ≠ j.castLE hle_len :=
              fun h ↦ hij (Fin.castLE_injective hle_len h)
            simp [hij, hij', hex i]
        · intro i hi
          have hij : i ≠ j.castLE hle_len := fun h ↦ by
            have := congrArg Fin.val h; dsimp at this; omega
          simp [hij, hrest i hi]

private theorem thresh2Loop_gt_preserve (Js : List Job) (fuel : ℕ)
    (st : Thresh2State Js.length) (last : Option ℝ) {τ₀ : ℝ}
    (hnext_gt : ∀ τ, thresh2NextTime Js st last = some τ → τ₀ < τ)
    (i : Fin Js.length) {s : ℝ} (hs : s ≤ τ₀) :
    (thresh2Loop Js fuel st last).exec i = some s ↔ st.exec i = some s := by
  induction fuel generalizing st last with
  | zero => rfl
  | succ f ih =>
    unfold thresh2Loop
    cases hnext : thresh2NextTime Js st last with
    | none => rfl
    | some τ =>
      have hτgt : τ₀ < τ := hnext_gt τ hnext
      have hnext_gt' : ∀ τ', thresh2NextTime Js (thresh2StepAt Js st τ) (some τ) = some τ' →
          τ₀ < τ' := fun τ' h' ↦ lt_trans hτgt (thresh2NextTime_some_spec h').2.1
      rw [ih (thresh2StepAt Js st τ) (some τ) hnext_gt']
      unfold thresh2StepAt
      dsimp only
      split_ifs
      · rfl
      · cases hbest : thresh2BestReady Js st.exec τ with
        | none => rfl
        | some j =>
          dsimp only
          cases hblk : thresh2Blocker Js st.exec τ j with
          | some _ => rfl
          | none =>
            dsimp only
            by_cases hij : i = j
            · subst hij
              have hj_none : st.exec i = none := (thresh2BestReady_spec.2 i hbest).1.1
              have hne : τ ≠ s := by linarith
              simp [hj_none, hne]
            · simp [hij]

/-- Online causality of `thresh2Run`: appending future jobs with `τ₀ < J.a` does not alter any
start decision at `s ≤ τ₀`. -/
theorem thresh2Run_causal (Js rest : List Job) (τ₀ : ℝ)
    (hrest_a : ∀ J ∈ rest, τ₀ < J.a) (i : Fin Js.length) (s : ℝ) (hs : s ≤ τ₀) :
    thresh2Run Js i = some s ↔ thresh2Run (Js ++ rest) (i.castLE (by simp)) = some s := by
  classical
  have hle_len : Js.length ≤ (Js ++ rest).length := by simp
  let F : ℕ := 3 * (Js ++ rest).length + 1
  have hF1 : t2Pot Js ⟨fun _ ↦ none, none⟩ none < F := by
    have := t2Pot_init_lt Js
    simp only [F, List.length_append]
    omega
  have hrun1 : thresh2Run Js = (thresh2Loop Js F ⟨fun _ ↦ none, none⟩ none).exec := by
    unfold thresh2Run
    exact congrArg Thresh2State.exec
      (thresh2Loop_fuel_indep Js (3 * Js.length + 1) F _ _ (t2Pot_init_lt Js) hF1)
  have hrun2 : thresh2Run (Js ++ rest) =
      (thresh2Loop (Js ++ rest) F ⟨fun _ ↦ none, none⟩ none).exec := rfl
  rw [hrun1, hrun2]
  have hcand_le : ∀ (st₁ : Thresh2State Js.length) (st₂ : Thresh2State (Js ++ rest).length),
      T2Agree Js rest st₁ st₂ → ∀ x, x ≤ τ₀ →
      (x ∈ thresh2CandTimes Js st₁ ↔ x ∈ thresh2CandTimes (Js ++ rest) st₂) := by
    intro st₁ st₂ hag x hx
    have hbase : x ∈ thresh2BaseTimes Js ↔ x ∈ thresh2BaseTimes (Js ++ rest) := by
      unfold thresh2BaseTimes
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨u, rfl⟩
        refine ⟨u.castLE hle_len, ?_⟩
        change max ((Js ++ rest)[u.1]).a ((Js ++ rest)[u.1]).r = max (Js[u]).a (Js[u]).r
        rw [List.getElem_append_left u.2]
        rfl
      · rintro ⟨u, rfl⟩
        by_cases hu : u.1 < Js.length
        · refine ⟨⟨u.1, hu⟩, ?_⟩
          change max (Js[u.1]).a (Js[u.1]).r = max ((Js ++ rest)[u.1]).a ((Js ++ rest)[u.1]).r
          rw [List.getElem_append_left hu]
        · exfalso
          have hmem : (Js ++ rest)[u] ∈ rest := by
            change (Js ++ rest)[u.1] ∈ rest
            rw [List.getElem_append_right (by omega)]
            exact List.getElem_mem (by have := u.2; simp at this; omega)
          have h1 := hrest_a _ hmem
          have h2 : ((Js ++ rest)[u]).a ≤ max ((Js ++ rest)[u]).a ((Js ++ rest)[u]).r :=
            le_max_left _ _
          linarith
    unfold thresh2CandTimes
    rw [← hag.1]
    cases st₁.busyUntil with
    | none => exact hbase
    | some b => simp [hbase]
  have hloop : ∀ (f : ℕ) (st₁ : Thresh2State Js.length) (st₂ : Thresh2State (Js ++ rest).length)
      (last : Option ℝ), T2Agree Js rest st₁ st₂ →
      ((thresh2Loop Js f st₁ last).exec i = some s ↔
        (thresh2Loop (Js ++ rest) f st₂ last).exec (i.castLE hle_len) = some s) := by
    intro f
    induction f with
    | zero =>
      intro st₁ st₂ _ hag
      simp only [thresh2Loop, hag.2.1 i]
    | succ k ih =>
      intro st₁ st₂ last hag
      by_cases hex : ∃ τ, thresh2NextTime Js st₁ last = some τ ∧ τ ≤ τ₀
      · rcases hex with ⟨τ, hnext1, hτle⟩
        rcases thresh2NextTime_some_spec hnext1 with ⟨hτ_c1, hτ_lt, hτ_min1⟩
        have hnext2 : thresh2NextTime (Js ++ rest) st₂ last = some τ := by
          cases h2 : thresh2NextTime (Js ++ rest) st₂ last with
          | none =>
            have hle := thresh2NextTime_none_spec h2 τ ((hcand_le st₁ st₂ hag τ hτle).mp hτ_c1)
            cases last with
            | none => exact False.elim hle
            | some t =>
              dsimp only [LastLt, LastLe] at hτ_lt hle
              linarith
          | some τ₂ =>
            rcases thresh2NextTime_some_spec h2 with ⟨hτ2_c2, hτ2_lt, hτ2_min⟩
            have hle2 : τ₂ ≤ τ := hτ2_min τ ((hcand_le st₁ st₂ hag τ hτle).mp hτ_c1) hτ_lt
            have hτ2_c1 : τ₂ ∈ thresh2CandTimes Js st₁ :=
              (hcand_le st₁ st₂ hag τ₂ (le_trans hle2 hτle)).mpr hτ2_c2
            have hle1 : τ ≤ τ₂ := hτ_min1 τ₂ hτ2_c1 hτ2_lt
            have heq : τ₂ = τ := le_antisymm hle2 hle1
            rw [heq]
        unfold thresh2Loop
        rw [hnext1, hnext2]
        exact ih _ _ (some τ) (thresh2StepAt_agree Js rest hrest_a hτle st₁ st₂ hag)
      · push Not at hex
        have hgt1 : ∀ τ, thresh2NextTime Js st₁ last = some τ → τ₀ < τ := hex
        have hgt2 : ∀ τ, thresh2NextTime (Js ++ rest) st₂ last = some τ → τ₀ < τ := by
          intro τ h2
          by_contra hle
          push Not at hle
          rcases thresh2NextTime_some_spec h2 with ⟨hτ_c2, hτ_lt, -⟩
          have hτ_c1 : τ ∈ thresh2CandTimes Js st₁ := (hcand_le st₁ st₂ hag τ hle).mpr hτ_c2
          cases h1 : thresh2NextTime Js st₁ last with
          | none =>
            have hle' := thresh2NextTime_none_spec h1 τ hτ_c1
            cases last with
            | none => exact False.elim hle'
            | some t =>
              dsimp only [LastLt, LastLe] at hτ_lt hle'
              linarith
          | some τ₁ =>
            have h1gt := hgt1 τ₁ h1
            have hle1 := (thresh2NextTime_some_spec h1).2.2 τ hτ_c1 hτ_lt
            linarith
        rw [thresh2Loop_gt_preserve Js (k + 1) st₁ last hgt1 i hs,
          thresh2Loop_gt_preserve (Js ++ rest) (k + 1) st₂ last hgt2 (i.castLE hle_len) hs,
          hag.2.1 i]
  exact hloop F ⟨fun _ ↦ none, none⟩ ⟨fun _ ↦ none, none⟩ none ⟨rfl, fun _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Genuine valid causal online algorithm `thresh2Alg` achieving a strictly positive competitive
ratio for every advance notice `t > 0`. -/
noncomputable def thresh2Alg : OnlineAlgorithm where
  sched := thresh2Run
  valid := thresh2Run_valid
  causal := thresh2Run_causal

theorem thresh2Alg_sched (Js : List Job) : thresh2Alg.sched Js = thresh2Run Js := by rfl

end Papers.arxiv_2511_16023
