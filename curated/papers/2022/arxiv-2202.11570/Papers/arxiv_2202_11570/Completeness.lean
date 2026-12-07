module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Aceto, Antonios Achilleos, Elli
   Anastasiadi, Adrian Francalanza, "Monitoring hyperproperties with circuits",
   arXiv:2202.11570, https://arxiv.org/abs/2202.11570. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.OmegaSequence.Defs
public import Mathlib.Data.Finset.Card
public import Papers.arxiv_2202_11570.CircuitMonitor
public import Papers.arxiv_2202_11570.Logic
public import Papers.arxiv_2202_11570.RegularMonitor
public import Papers.arxiv_2202_11570.Soundness

import Cslib.Foundations.Data.OmegaSequence.Init
import Mathlib.Data.Nat.Bitwise

/-!
# Violation Completeness and Proposition 1

Formalizes multi-step parallel composition for closed guarded circuit monitors and Proposition 1
(`main.tex:587-600`, `\label{{prop:viol_comp}}`) for Aceto, Achilleos, Anastasiadi, and
Francalanza, "Monitoring hyperproperties with circuits" (`arXiv:2202.11570`).

## Main results

- `Papers.arxiv_2202_11570.parallel_compose_or` and
  `Papers.arxiv_2202_11570.parallel_compose_and`: Multi-step parallel composition for closed
  guarded circuit monitors.
- `Papers.arxiv_2202_11570.syn_violationComplete_tuple` and
  `Papers.arxiv_2202_11570.syn_violationComplete`: Violation completeness of `Syn(φ)` for every
  closed guarded `φ ∈ Hyper¹-sHML` (Proposition 1, `main.tex:587-600`).
- `Papers.arxiv_2202_11570.syn_sound_and_violationComplete`: Combined soundness and violation
  completeness of `Syn(φ)` (Proposition 1, `main.tex:587-600`).
-/

public section

namespace Papers.arxiv_2202_11570

open Cslib

universe u v w

/-! ### 1. Leaf-Assignment Reachability and Multi-Step Parallel Composition -/

/-- A round-by-round execution schedule for a single regular monitor `m₀` on trace `t₀`:
at each step `n`, `state n` performs finitely many `τ`-steps (`Cslib.LTS.τSTr`) and then observes
the `n`-th trace event `t₀ n` to reach `state (n + 1)`. -/
private structure TraceSchedule {Act : Type u} {Var : Type v}
    (m₀ : RegMon Act Var) (t₀ : ωSequence Act) where
  state : ℕ → RegMon Act Var
  state_zero : state 0 = m₀
  step : ∀ n : ℕ, ∃ mid : RegMon Act Var,
    (regMonLTS Act Var).τSTr (state n) mid ∧
    RegInstrStep (mid, t₀.drop n) (.act (t₀ n)) (state (n + 1), t₀.drop (n + 1))

private theorem drop_head_eq {Act : Type u} (t : ωSequence Act) (n : ℕ) :
    (t.drop n).head = t n := by
  change t (0 + n) = t n
  rw [Nat.zero_add]

private theorem drop_tail_eq {Act : Type u} (t : ωSequence Act) (n : ℕ) :
    (t.drop n).tail = t.drop (n + 1) := by
  ext m
  change t (m + 1 + n) = t (m + (n + 1))
  congr 1
  omega

private noncomputable def scheduleOfGuarded {Act : Type u} {Var : Type v}
    {m₀ : RegMon Act Var} (hc : m₀.IsClosed) (hg : m₀.IsGuarded) (t₀ : ωSequence Act) :
    TraceSchedule m₀ t₀ := by
  classical
  let stepFn : (n : ℕ) → {m : RegMon Act Var // m.IsClosed ∧ m.IsGuarded} →
      {m : RegMon Act Var // m.IsClosed ∧ m.IsGuarded} :=
    fun n ⟨m, hm⟩ ↦
      let hex := RegMon.exists_act_step_of_guarded hm.1 hm.2 (t₀.drop n)
      ⟨Classical.choose (Classical.choose_spec hex),
        (Classical.choose_spec (Classical.choose_spec hex)).2.2⟩
  let seq : ℕ → {m : RegMon Act Var // m.IsClosed ∧ m.IsGuarded} :=
    Nat.rec ⟨m₀, hc, hg⟩ stepFn
  refine ⟨fun n ↦ (seq n).1, rfl, fun n ↦ ?_⟩
  have hspec := Classical.choose_spec
    (Classical.choose_spec (RegMon.exists_act_step_of_guarded (seq n).2.1 (seq n).2.2 (t₀.drop n)))
  refine ⟨Classical.choose (RegMon.exists_act_step_of_guarded (seq n).2.1 (seq n).2.2 (t₀.drop n)),
    hspec.1, ?_⟩
  rw [← drop_head_eq, ← drop_tail_eq]
  exact hspec.2.1

private theorem exists_schedule_reaching_verdict {Act : Type u} {Var : Type v}
    {m₀ : RegMon Act Var} {t₀ t' : ωSequence Act} {v : Verdict}
    (hreach : (regInstrLTS Act Var).CanReach (m₀, t₀) (.verdict v, t')) :
    ∃ (N : ℕ) (S : TraceSchedule m₀ t₀), ∀ n ≥ N, S.state n = .verdict v := by
  rcases hreach with ⟨μs, hmtr⟩
  suffices h : ∀ (μs : List (MonLabel Act)) (m₀ : RegMon Act Var) (t₀ : ωSequence Act),
      (regInstrLTS Act Var).MTr (m₀, t₀) μs (.verdict v, t') →
      ∃ (N : ℕ) (S : TraceSchedule m₀ t₀), ∀ n ≥ N, S.state n = .verdict v from
    h μs m₀ t₀ hmtr
  intro μs
  induction μs with
  | nil =>
    intro m₀ t₀ hmtr
    have heq := (LTS.MTr.nil_iff (regInstrLTS Act Var) (m₀, t₀) (.verdict v, t')).mp hmtr
    have hm₀ : m₀ = .verdict v := (Prod.mk.inj heq).1
    subst hm₀
    refine ⟨0, ⟨fun _ ↦ .verdict v, rfl, fun n ↦ ?_⟩, fun _ _ ↦ rfl⟩
    refine ⟨.verdict v, .refl, ?_⟩
    have hact := regInstrStep_verdict_act (Var := Var) v (t₀.drop n)
    rwa [drop_head_eq, drop_tail_eq] at hact
  | cons μ μs' ih =>
    intro m₀ t₀ hmtr
    rcases (LTS.MTr.cons_iff.mp hmtr) with ⟨⟨m₁, t₁⟩, hstep, hrest⟩
    cases hstep with
    | tau hτ =>
      rcases ih m₁ t₀ hrest with ⟨N, S, hS⟩
      refine ⟨N + 1, ?_, fun n hn ↦ ?_⟩
      · refine ⟨fun n ↦ match n with | 0 => m₀ | k + 1 => S.state (k + 1), rfl, fun n ↦ ?_⟩
        cases n with
        | zero =>
          rcases S.step 0 with ⟨mid, hτs, hact⟩
          rw [S.state_zero] at hτs
          exact ⟨mid, Relation.ReflTransGen.head hτ hτs, hact⟩
        | succ k =>
          exact S.step (k + 1)
      · cases n with
        | zero => omega
        | succ k => exact hS (k + 1) (by omega)
    | mon hhead hmon =>
      rcases ih m₁ t₀.tail hrest with ⟨N, S, hS⟩
      have hdrop : ∀ k, t₀.tail.drop k = t₀.drop (k + 1) := fun k ↦ by
        ext r; change t₀ (r + k + 1) = t₀ (r + (k + 1)); congr 1
      have hget : ∀ k, t₀.tail k = t₀ (k + 1) := fun _ ↦ rfl
      refine ⟨N + 1, ?_, fun n hn ↦ ?_⟩
      · refine ⟨fun n ↦ match n with | 0 => m₀ | k + 1 => S.state k, rfl, fun n ↦ ?_⟩
        cases n with
        | zero =>
          refine ⟨m₀, .refl, ?_⟩
          have h0 : t₀.drop 0 = t₀ := by ext r; rfl
          have h1 : t₀.drop 1 = t₀.tail := by ext r; rfl
          dsimp only
          rw [h0, h1, S.state_zero]
          subst hhead
          exact RegInstrStep.mon rfl hmon
        | succ k =>
          rcases S.step k with ⟨mid, hτs, hact⟩
          rw [hdrop k, hdrop (k + 1), hget k] at hact
          exact ⟨mid, hτs, hact⟩
      · cases n with
        | zero => omega
        | succ k => exact hS k (by omega)
    | term hhead hnoa hnoτ =>
      rcases ih (.verdict .endV) t₀.tail hrest with ⟨N, S, hS⟩
      have hdrop : ∀ k, t₀.tail.drop k = t₀.drop (k + 1) := fun k ↦ by
        ext r; change t₀ (r + k + 1) = t₀ (r + (k + 1)); congr 1
      have hget : ∀ k, t₀.tail k = t₀ (k + 1) := fun _ ↦ rfl
      refine ⟨N + 1, ?_, fun n hn ↦ ?_⟩
      · refine ⟨fun n ↦ match n with | 0 => m₀ | k + 1 => S.state k, rfl, fun n ↦ ?_⟩
        cases n with
        | zero =>
          refine ⟨m₀, .refl, ?_⟩
          have h0 : t₀.drop 0 = t₀ := by ext r; rfl
          have h1 : t₀.drop 1 = t₀.tail := by ext r; rfl
          dsimp only
          rw [h0, h1, S.state_zero]
          subst hhead
          exact RegInstrStep.term rfl hnoa hnoτ
        | succ k =>
          rcases S.step k with ⟨mid, hτs, hact⟩
          rw [hdrop k, hdrop (k + 1), hget k] at hact
          exact ⟨mid, hτs, hact⟩
      · cases n with
        | zero => omega
        | succ k => exact hS k (by omega)

private theorem instrReach_lift_tauSTr {Act : Type u} {Var : Type v}
    {M : CircuitMonitor Act Var} {k : ℕ} (ic : InstrConfig M k) (l : LeafPos M) (i : Fin k)
    {m' : RegMon Act Var} (hτ : (regMonLTS Act Var).τSTr (ic.mons l i) m') :
    InstrReach ic { ic with mons := updateMon ic.mons l i m' } := by
  generalize hm : ic.mons l i = m at hτ
  induction hτ generalizing ic with
  | refl =>
    have heq : updateMon ic.mons l i (ic.mons l i) = ic.mons := by
      funext l' j
      by_cases h : l' = l ∧ j = i
      · rcases h with ⟨rfl, rfl⟩; simp
      · have hne : l' ≠ l ∨ j ≠ i := by
          by_cases hl : l' = l
          · exact Or.inr fun hj ↦ h ⟨hl, hj⟩
          · exact Or.inl hl
        simp [updateMon_ne _ hne]
    rw [← hm, heq]
    exact instrReach_refl _
  | @tail m₁ m₂ hpre hstep ih =>
    have h₁ := ih ic hm
    have h₂ : InstrStep { ic with mons := updateMon ic.mons l i m₁ }
        { ic with mons := updateMon ic.mons l i m₂ } := by
      have hraw := InstrStep.tau { ic with mons := updateMon ic.mons l i m₁ } l i m₂
        (by simpa [updateMon_self] using RegInstrStep.tau (t := ic.traces i) hstep)
      have heq : updateMon (updateMon ic.mons l i m₁) l i m₂ = updateMon ic.mons l i m₂ := by
        funext l' j
        by_cases h : l' = l ∧ j = i
        · rcases h with ⟨rfl, rfl⟩; simp
        · have hne : l' ≠ l ∨ j ≠ i := by
            by_cases hl : l' = l
            · exact Or.inr fun hj ↦ h ⟨hl, hj⟩
            · exact Or.inl hl
          simp [updateMon_ne _ hne]
      simpa only [heq] using hraw
    exact instrReach_trans h₁ (instrReach_single h₂)

private theorem instrReach_tau_allLeaves {Act : Type u} {Var : Type v}
    {M : CircuitMonitor Act Var} {k : ℕ} (ic : InstrConfig M k) (i : Fin k)
    (mid : LeafPos M → RegMon Act Var)
    (hτ : ∀ l : LeafPos M, (regMonLTS Act Var).τSTr (ic.mons l i) (mid l)) :
    InstrReach ic { ic with mons := updateTraceMons ic.mons i mid } := by
  suffices h : ∀ (ls : List (LeafPos M)),
      InstrReach ic
        { ic with
          mons := fun l j ↦ if j = i ∧ l ∈ ls then mid l else ic.mons l j } by
    have hall := h (LeafPos.allLeaves M)
    have heq : (fun l j ↦ if j = i ∧ l ∈ LeafPos.allLeaves M then mid l else ic.mons l j) =
        updateTraceMons ic.mons i mid := by
      funext l j
      by_cases hji : j = i
      · subst hji; simp [LeafPos.mem_allLeaves]
      · simp [updateTraceMons_ne _ hji, hji]
    rwa [heq] at hall
  intro ls
  induction ls with
  | nil =>
    have heq : (fun l j ↦ if j = i ∧ l ∈ ([] : List (LeafPos M)) then mid l else ic.mons l j) =
        ic.mons := by funext l j; simp
    rw [heq]
    exact instrReach_refl _
  | cons l₀ ls' ih =>
    set ic₁ : InstrConfig M k :=
      { ic with mons := fun l j ↦ if j = i ∧ l ∈ ls' then mid l else ic.mons l j }
    by_cases hmem : l₀ ∈ ls'
    · have heq : (fun l j ↦ if j = i ∧ l ∈ l₀ :: ls' then mid l else ic.mons l j) = ic₁.mons := by
        funext l j
        by_cases h : l = l₀
        · subst h; simp [ic₁, hmem]
        · simp [ic₁, h]
      rw [heq]
      exact ih
    · have hτ₀ : (regMonLTS Act Var).τSTr (ic₁.mons l₀ i) (mid l₀) := by
        simpa [ic₁, hmem] using hτ l₀
      have hstep := instrReach_lift_tauSTr ic₁ l₀ i hτ₀
      have heq : updateMon ic₁.mons l₀ i (mid l₀) =
          fun l j ↦ if j = i ∧ l ∈ l₀ :: ls' then mid l else ic.mons l j := by
        funext l j
        by_cases hlj : l = l₀ ∧ j = i
        · rcases hlj with ⟨rfl, rfl⟩; simp
        · have hne : l ≠ l₀ ∨ j ≠ i := by
            by_cases hl : l = l₀
            · exact Or.inr fun hj ↦ hlj ⟨hl, hj⟩
            · exact Or.inl hl
          rw [updateMon_ne _ hne]
          by_cases hji : j = i
          · subst hji
            have hl : l ≠ l₀ := hne.resolve_right (not_not.mpr rfl)
            simp [ic₁, hl]
          · simp [ic₁, hji]
      rw [heq] at hstep
      exact instrReach_trans ih hstep

private theorem instrReach_sync_round {Act : Type u} {Var : Type v}
    {M : CircuitMonitor Act Var} {k : ℕ} (cfg : Config M k)
    (mons : LeafPos M → Fin k → RegMon Act Var) (T : Fin k → ωSequence Act)
    (i : Fin k) (t₀ : ωSequence Act)
    (S : (l : LeafPos M) → TraceSchedule l.initMon t₀) (n : ℕ)
    (hmons : ∀ l, mons l i = (S l).state n) (htr : T i = t₀.drop n) :
    InstrReach ⟨cfg, mons, T⟩
      ⟨cfg, updateTraceMons mons i (fun l ↦ (S l).state (n + 1)),
        updateTrace T i (t₀.drop (n + 1))⟩ := by
  classical
  let mid : LeafPos M → RegMon Act Var := fun l ↦ Classical.choose ((S l).step n)
  have hmid : ∀ l, (regMonLTS Act Var).τSTr ((S l).state n) (mid l) ∧
      RegInstrStep (mid l, t₀.drop n) (.act (t₀ n)) ((S l).state (n + 1), t₀.drop (n + 1)) :=
    fun l ↦ Classical.choose_spec ((S l).step n)
  have hτ := instrReach_tau_allLeaves ⟨cfg, mons, T⟩ i mid (fun l ↦ by
    dsimp only
    rw [hmons l]
    exact (hmid l).1)
  have hact := InstrStep.syncAct
    { cfg := cfg, mons := updateTraceMons mons i mid, traces := T } i (t₀ n)
    (fun l ↦ (S l).state (n + 1)) (fun l ↦ by
      dsimp only
      rw [updateTraceMons_self, htr, drop_tail_eq]
      exact (hmid l).2)
  have hmonEq : updateTraceMons (updateTraceMons mons i mid) i (fun l ↦ (S l).state (n + 1)) =
      updateTraceMons mons i (fun l ↦ (S l).state (n + 1)) := by
    funext l j
    by_cases hji : j = i
    · subst hji; simp
    · simp [updateTraceMons_ne _ hji]
  have htrEq : updateTrace T i (T i).tail = updateTrace T i (t₀.drop (n + 1)) := by
    rw [htr, drop_tail_eq]
  dsimp only at hact
  rw [hmonEq, htrEq] at hact
  exact instrReach_trans hτ (instrReach_single hact)

private theorem instrReach_sync_round_verdict {Act : Type u} {Var : Type v}
    {M : CircuitMonitor Act Var} {k : ℕ} (cfg : Config M k)
    (mons : LeafPos M → Fin k → RegMon Act Var) (T : Fin k → ωSequence Act)
    (i : Fin k) (t₀ : ωSequence Act)
    (S : (l : LeafPos M) → TraceSchedule l.initMon t₀) (n : ℕ)
    (hmons : ∀ l, mons l i = (S l).state n) (htr : T i = t₀.drop n)
    (l₀ : LeafPos M) (v : Verdict) (hv : (S l₀).state (n + 1) = .verdict v) :
    InstrReach ⟨cfg, mons, T⟩
      ⟨cfg.setLeaf l₀ i v, updateTraceMons mons i (fun l ↦ (S l).state (n + 1)),
        updateTrace T i (t₀.drop (n + 1))⟩ := by
  classical
  let mid : LeafPos M → RegMon Act Var := fun l ↦ Classical.choose ((S l).step n)
  have hmid : ∀ l, (regMonLTS Act Var).τSTr ((S l).state n) (mid l) ∧
      RegInstrStep (mid l, t₀.drop n) (.act (t₀ n)) ((S l).state (n + 1), t₀.drop (n + 1)) :=
    fun l ↦ Classical.choose_spec ((S l).step n)
  have hτ := instrReach_tau_allLeaves ⟨cfg, mons, T⟩ i mid (fun l ↦ by
    dsimp only
    rw [hmons l]
    exact (hmid l).1)
  have hact := InstrStep.syncAct
    { cfg := cfg, mons := updateTraceMons mons i mid, traces := T } i (t₀ n)
    (fun l ↦ (S l).state (n + 1)) (fun l ↦ by
      dsimp only
      rw [updateTraceMons_self, htr, drop_tail_eq]
      exact (hmid l).2)
  have hvp := InstrStep.verdictProp _ _ l₀ i v hact rfl (by simp [hv])
  have hmonEq : updateTraceMons (updateTraceMons mons i mid) i (fun l ↦ (S l).state (n + 1)) =
      updateTraceMons mons i (fun l ↦ (S l).state (n + 1)) := by
    funext l j
    by_cases hji : j = i
    · subst hji; simp
    · simp [updateTraceMons_ne _ hji]
  have htrEq : updateTrace T i (T i).tail = updateTrace T i (t₀.drop (n + 1)) := by
    rw [htr, drop_tail_eq]
  dsimp only at hvp
  rw [hmonEq, htrEq] at hvp
  exact instrReach_trans hτ (instrReach_single hvp)

private theorem instrReach_sync_rounds {Act : Type u} {Var : Type v}
    {M : CircuitMonitor Act Var} {k : ℕ} (cfg : Config M k)
    (mons : LeafPos M → Fin k → RegMon Act Var) (T : Fin k → ωSequence Act)
    (i : Fin k) (t₀ : ωSequence Act)
    (S : (l : LeafPos M) → TraceSchedule l.initMon t₀)
    (hmons : ∀ l, mons l i = l.initMon) (htr : T i = t₀) (N : ℕ) :
    InstrReach ⟨cfg, mons, T⟩
      ⟨cfg, updateTraceMons mons i (fun l ↦ (S l).state N),
        updateTrace T i (t₀.drop N)⟩ := by
  induction N with
  | zero =>
    have hmonEq : updateTraceMons mons i (fun l ↦ (S l).state 0) = mons := by
      funext l j
      by_cases hji : j = i
      · subst hji; rw [updateTraceMons_self, (S l).state_zero, hmons l]
      · exact updateTraceMons_ne _ hji _ _
    have htrEq : updateTrace T i (t₀.drop 0) = T := by
      funext j
      by_cases hji : j = i
      · subst hji; rw [updateTrace_self, htr]; ext r; rfl
      · exact updateTrace_ne _ hji _
    rw [hmonEq, htrEq]
    exact instrReach_refl _
  | succ n ih =>
    have hnext := instrReach_sync_round cfg
      (updateTraceMons mons i (fun l ↦ (S l).state n))
      (updateTrace T i (t₀.drop n)) i t₀ S n
      (fun l ↦ updateTraceMons_self _ _ _ _) (updateTrace_self _ _ _)
    have hmonEq : updateTraceMons (updateTraceMons mons i (fun l ↦ (S l).state n)) i
        (fun l ↦ (S l).state (n + 1)) =
        updateTraceMons mons i (fun l ↦ (S l).state (n + 1)) := by
      funext l j
      by_cases hji : j = i
      · subst hji; simp
      · simp [updateTraceMons_ne _ hji]
    have htrEq : updateTrace (updateTrace T i (t₀.drop n)) i (t₀.drop (n + 1)) =
        updateTrace T i (t₀.drop (n + 1)) := by
      funext j
      by_cases hji : j = i
      · subst hji; simp
      · simp [updateTrace_ne _ hji]
    rw [hmonEq, htrEq] at hnext
    exact instrReach_trans ih hnext

private theorem reach_single_trace_leaves {Act : Type u} {Var : Type v}
    {M : CircuitMonitor Act Var} {k : ℕ}
    (hclosed : M.IsClosed) (hguarded : M.IsGuarded)
    (L₀ : LeafPos M → Fin k → Option Verdict) (i : Fin k)
    (hL₀ : ∀ l, L₀ l i = none)
    (mons : LeafPos M → Fin k → RegMon Act Var) (T : Fin k → ωSequence Act)
    (hmons : ∀ l, mons l i = l.initMon)
    (L_i : LeafPos M → Option Verdict)
    (hL : ∀ l v, L_i l = some v →
      ∃ t', (regInstrLTS Act Var).CanReach (l.initMon, T i) (.verdict v, t')) :
    ∃ (mons' : LeafPos M → Fin k → RegMon Act Var) (T' : Fin k → ωSequence Act),
      (∀ l j, j ≠ i → mons' l j = mons l j) ∧
      (∀ j, j ≠ i → T' j = T j) ∧
      InstrReach ⟨Config.ofLeaves M L₀, mons, T⟩
        ⟨Config.ofLeaves M (fun l j ↦ if j = i then L_i l else L₀ l j), mons', T'⟩ := by
  classical
  have hsched : ∀ l : LeafPos M, ∃ (N : ℕ) (S : TraceSchedule l.initMon (T i)),
      ∀ v, L_i l = some v → ∀ n ≥ N, S.state n = .verdict v := by
    intro l
    cases hval : L_i l with
    | none =>
      exact ⟨0, scheduleOfGuarded (LeafPos.isClosed_initMon hclosed l)
        (LeafPos.isGuarded_initMon hguarded l) (T i), fun _ h ↦ by cases h⟩
    | some v =>
      rcases hL l v hval with ⟨t', ht'⟩
      rcases exists_schedule_reaching_verdict ht' with ⟨N, S, hS⟩
      exact ⟨N, S, fun w hw ↦ by cases hw; exact hS⟩
  let N_of : LeafPos M → ℕ := fun l ↦ Classical.choose (hsched l)
  let S : (l : LeafPos M) → TraceSchedule l.initMon (T i) :=
    fun l ↦ Classical.choose (Classical.choose_spec (hsched l))
  have hS : ∀ l v, L_i l = some v → ∀ n ≥ N_of l, (S l).state n = .verdict v :=
    fun l ↦ Classical.choose_spec (Classical.choose_spec (hsched l))
  let Nmax : ℕ := (LeafPos.allLeaves M).foldl (fun acc l ↦ max acc (N_of l)) 0
  have hNmax_le : ∀ l : LeafPos M, N_of l ≤ Nmax := by
    have hfold : ∀ (ls : List (LeafPos M)) (init : ℕ),
        init ≤ ls.foldl (fun acc l ↦ max acc (N_of l)) init ∧
        ∀ l ∈ ls, N_of l ≤ ls.foldl (fun acc l ↦ max acc (N_of l)) init := by
      intro ls
      induction ls with
      | nil => intro init; exact ⟨le_rfl, fun _ h ↦ by cases h⟩
      | cons a ls' ih =>
        intro init
        rcases ih (max init (N_of a)) with ⟨hinit, hmem⟩
        refine ⟨le_trans (le_max_left _ _) hinit, fun l hl ↦ ?_⟩
        rcases List.mem_cons.mp hl with rfl | hl'
        · exact le_trans (le_max_right _ _) hinit
        · exact hmem l hl'
    intro l
    exact (hfold (LeafPos.allLeaves M) 0).2 l (LeafPos.mem_allLeaves l)
  have hbase := instrReach_sync_rounds (Config.ofLeaves M L₀) mons T i (T i) S hmons rfl Nmax
  suffices hrec : ∀ (ls : List (LeafPos M)),
      ∃ (m : ℕ), Nmax ≤ m ∧
        InstrReach ⟨Config.ofLeaves M L₀, mons, T⟩
          ⟨Config.ofLeaves M (fun l j ↦ if j = i ∧ l ∈ ls then L_i l else L₀ l j),
            updateTraceMons mons i (fun l ↦ (S l).state m),
            updateTrace T i ((T i).drop m)⟩ by
    rcases hrec (LeafPos.allLeaves M) with ⟨m, _, hreach⟩
    have htable :
        (fun l j ↦ if j = i ∧ l ∈ LeafPos.allLeaves M then L_i l else L₀ l j) =
        (fun l j ↦ if j = i then L_i l else L₀ l j) := by
      funext l j
      simp [LeafPos.mem_allLeaves]
    rw [htable] at hreach
    exact ⟨_, _, fun l j hj ↦ updateTraceMons_ne _ hj _ _,
      fun j hj ↦ updateTrace_ne _ hj _, hreach⟩
  intro ls
  induction ls with
  | nil =>
    refine ⟨Nmax, le_rfl, ?_⟩
    have htable : (fun l j ↦ if j = i ∧ l ∈ ([] : List (LeafPos M)) then L_i l else L₀ l j) =
        L₀ := by funext l j; simp
    rwa [htable]
  | cons l₀ ls' ih =>
    rcases ih with ⟨m, hm, hpre⟩
    set L₁ : LeafPos M → Fin k → Option Verdict :=
      fun l j ↦ if j = i ∧ l ∈ ls' then L_i l else L₀ l j
    set L₂ : LeafPos M → Fin k → Option Verdict :=
      fun l j ↦ if j = i ∧ l ∈ l₀ :: ls' then L_i l else L₀ l j
    by_cases hmem : l₀ ∈ ls'
    · have heq : L₂ = L₁ := by
        funext l j
        by_cases hl : l = l₀
        · subst hl; simp [L₁, L₂, hmem]
        · simp [L₁, L₂, hl]
      rw [heq]
      exact ⟨m, hm, hpre⟩
    · cases hval : L_i l₀ with
      | none =>
        have heq : L₂ = L₁ := by
          funext l j
          by_cases hlj : j = i ∧ l = l₀
          · rcases hlj with ⟨rfl, rfl⟩
            simp [L₁, L₂, hmem, hval, hL₀]
          · have hiff : (j = i ∧ l ∈ l₀ :: ls') ↔ (j = i ∧ l ∈ ls') := by
              simp only [List.mem_cons]
              constructor
              · rintro ⟨rfl, rfl | hl'⟩
                · exact False.elim (hlj ⟨rfl, rfl⟩)
                · exact ⟨rfl, hl'⟩
              · rintro ⟨rfl, hl'⟩
                exact ⟨rfl, Or.inr hl'⟩
            simp only [L₁, L₂, hiff]
        rw [heq]
        exact ⟨m, hm, hpre⟩
      | some v =>
        have hv : (S l₀).state (m + 1) = .verdict v :=
          hS l₀ v hval (m + 1) (by have := hNmax_le l₀; omega)
        have hstep := instrReach_sync_round_verdict (Config.ofLeaves M L₁)
          (updateTraceMons mons i (fun l ↦ (S l).state m))
          (updateTrace T i ((T i).drop m)) i (T i) S m
          (fun l ↦ updateTraceMons_self _ _ _ _) (updateTrace_self _ _ _) l₀ v hv
        have hset : (Config.ofLeaves M L₁).setLeaf l₀ i v = Config.ofLeaves M L₂ := by
          rw [Config.setLeaf_ofLeaves]
          congr 1
          funext l j
          by_cases hlj : l = l₀ ∧ j = i
          · rcases hlj with ⟨rfl, rfl⟩
            simp [L₂, hval]
          · have hiff : (j = i ∧ l ∈ l₀ :: ls') ↔ (j = i ∧ l ∈ ls') := by
              simp only [List.mem_cons]
              constructor
              · rintro ⟨rfl, rfl | hl'⟩
                · exact False.elim (hlj ⟨rfl, rfl⟩)
                · exact ⟨rfl, hl'⟩
              · rintro ⟨rfl, hl'⟩
                exact ⟨rfl, Or.inr hl'⟩
            simp only [L₁, L₂, hlj, ↓reduceIte, hiff]
        have hmonEq : updateTraceMons (updateTraceMons mons i (fun l ↦ (S l).state m)) i
            (fun l ↦ (S l).state (m + 1)) =
            updateTraceMons mons i (fun l ↦ (S l).state (m + 1)) := by
          funext l j
          by_cases hji : j = i
          · subst hji; simp
          · simp [updateTraceMons_ne _ hji]
        have htrEq : updateTrace (updateTrace T i ((T i).drop m)) i ((T i).drop (m + 1)) =
            updateTrace T i ((T i).drop (m + 1)) := by
          funext j
          by_cases hji : j = i
          · subst hji; simp
          · simp [updateTrace_ne _ hji]
        rw [hset, hmonEq, htrEq] at hstep
        exact ⟨m + 1, by omega, instrReach_trans hpre hstep⟩

private theorem reach_leafAssignment {Act : Type u} {Var : Type v}
    {M : CircuitMonitor Act Var} {k : ℕ}
    (hclosed : M.IsClosed) (hguarded : M.IsGuarded)
    (T : Fin k → ωSequence Act)
    (L : LeafPos M → Fin k → Option Verdict)
    (hL : ∀ l i v, L l i = some v →
      ∃ t', (regInstrLTS Act Var).CanReach (l.initMon, T i) (.verdict v, t')) :
    ∃ (mons' : LeafPos M → Fin k → RegMon Act Var) (T' : Fin k → ωSequence Act),
      InstrReach (initInstrConfig M T) ⟨Config.ofLeaves M L, mons', T'⟩ := by
  suffices h : ∀ (n : ℕ), n ≤ k →
      ∃ (mons' : LeafPos M → Fin k → RegMon Act Var) (T' : Fin k → ωSequence Act),
        (∀ l (j : Fin k), n ≤ j.val → mons' l j = l.initMon) ∧
        (∀ (j : Fin k), n ≤ j.val → T' j = T j) ∧
        InstrReach (initInstrConfig M T)
          ⟨Config.ofLeaves M (fun l j ↦ if j.val < n then L l j else none), mons', T'⟩ by
    rcases h k le_rfl with ⟨mons', T', _, _, hreach⟩
    have htable : (fun l (j : Fin k) ↦ if j.val < k then L l j else none) = L := by
      funext l j; simp [j.isLt]
    rw [htable] at hreach
    exact ⟨mons', T', hreach⟩
  intro n
  induction n with
  | zero =>
    intro _
    refine ⟨fun l _ ↦ l.initMon, T, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl, ?_⟩
    have htable : (fun (l : LeafPos M) (j : Fin k) ↦ if j.val < 0 then L l j else none) =
        fun _ _ ↦ none := by funext l j; simp
    rw [htable, Config.ofLeaves_none]
    have hinit : ({ cfg := Config.init M k, mons := fun l _ ↦ l.initMon, traces := T } :
        InstrConfig M k) = initInstrConfig M T := by
      ext <;> simp
    rw [hinit]
    exact instrReach_refl (initInstrConfig M T)
  | succ n ih =>
    intro hnk
    rcases ih (Nat.le_of_succ_le hnk) with ⟨mons₁, T₁, hm₁, hT₁, hreach₁⟩
    let i : Fin k := ⟨n, hnk⟩
    set L₀ : LeafPos M → Fin k → Option Verdict :=
      fun l j ↦ if j.val < n then L l j else none
    have hL₀ : ∀ l, L₀ l i = none := fun _ ↦ by simp [L₀, i]
    have hreach₂_ex := reach_single_trace_leaves hclosed hguarded L₀ i hL₀ mons₁ T₁
      (fun l ↦ hm₁ l i le_rfl) (fun l ↦ L l i) (fun l v hv ↦ by
        rw [hT₁ i le_rfl]
        exact hL l i v hv)
    rcases hreach₂_ex with ⟨mons₂, T₂, hm₂, hT₂, hreach₂⟩
    have htable : (fun l j ↦ if j = i then L l i else L₀ l j) =
        (fun l j ↦ if j.val < n + 1 then L l j else none) := by
      funext l j
      by_cases hji : j = i
      · subst hji; simp [i]
      · have hne : j.val ≠ n := fun hv ↦ hji (Fin.ext hv)
        have hiff : j.val < n + 1 ↔ j.val < n := by omega
        simp [L₀, hji, hiff]
    rw [htable] at hreach₂
    refine ⟨mons₂, T₂, ?_, ?_, instrReach_trans hreach₁ hreach₂⟩
    · intro l j hj
      have hji : j ≠ i := fun heq ↦ by have := congrArg Fin.val heq; simp [i] at this; omega
      rw [hm₂ l j hji, hm₁ l j (by omega)]
    · intro j hj
      have hji : j ≠ i := fun heq ↦ by have := congrArg Fin.val heq; simp [i] at this; omega
      rw [hT₂ j hji, hT₁ j (by omega)]

/-- Replace all leaf gate variables of a configuration `s` with the table `L`, keeping every
internal gate value of `s` unchanged. -/
private def withLeaves {Act : Type u} {Var : Type v} {k : ℕ} :
    {M : CircuitMonitor Act Var} → Config M k → (LeafPos M → Fin k → Option Verdict) → Config M k
  | _, .bigOr val _, L => .bigOr val (fun i ↦ L .hereOr i)
  | _, .bigAnd val _, L => .bigAnd val (fun i ↦ L .hereAnd i)
  | _, .or val s₁ s₂, L =>
      .or val (withLeaves s₁ (fun l i ↦ L (.orLeft l) i))
        (withLeaves s₂ (fun l i ↦ L (.orRight l) i))
  | _, .and val s₁ s₂, L =>
      .and val (withLeaves s₁ (fun l i ↦ L (.andLeft l) i))
        (withLeaves s₂ (fun l i ↦ L (.andRight l) i))

private theorem withLeaves_init {Act : Type u} {Var : Type v} {k : ℕ}
    (M : CircuitMonitor Act Var) (L : LeafPos M → Fin k → Option Verdict) :
    withLeaves (Config.init M k) L = Config.ofLeaves M L := by
  induction M with
  | bigOr _ => simp [Config.init_bigOr, withLeaves, Config.ofLeaves_bigOr]
  | bigAnd _ => simp [Config.init_bigAnd, withLeaves, Config.ofLeaves_bigAnd]
  | or _ _ ih₁ ih₂ =>
    simp only [Config.init_or, withLeaves, Config.ofLeaves_or, ih₁, ih₂]
  | and _ _ ih₁ ih₂ =>
    simp only [Config.init_and, withLeaves, Config.ofLeaves_and, ih₁, ih₂]

private theorem withLeaves_getLeaf {Act : Type u} {Var : Type v} {k : ℕ}
    {M : CircuitMonitor Act Var} (s : Config M k) :
    withLeaves s s.getLeaf = s := by
  induction s with
  | bigOr _ _ =>
    simp only [withLeaves, Config.getLeaf_bigOr]
  | bigAnd _ _ =>
    simp only [withLeaves, Config.getLeaf_bigAnd]
  | or _ _ _ ih₁ ih₂ =>
    simp only [withLeaves, Config.getLeaf_orLeft, Config.getLeaf_orRight]
    exact congrArg₂ (Config.or _) ih₁ ih₂
  | and _ _ _ ih₁ ih₂ =>
    simp only [withLeaves, Config.getLeaf_andLeft, Config.getLeaf_andRight]
    exact congrArg₂ (Config.and _) ih₁ ih₂

private theorem rootVerdict_withLeaves {Act : Type u} {Var : Type v} {k : ℕ}
    {M : CircuitMonitor Act Var} (s : Config M k) (L : LeafPos M → Fin k → Option Verdict) :
    (withLeaves s L).rootVerdict = s.rootVerdict := by
  cases s with
  | bigOr val _ | bigAnd val _ | or val _ _ | and val _ _ =>
    cases val <;> simp [withLeaves]

private theorem withLeaves_setLeaf {Act : Type u} {Var : Type v} {k : ℕ}
    {M : CircuitMonitor Act Var} (s : Config M k) (l : LeafPos M) (i : Fin k) (v : Verdict)
    (L : LeafPos M → Fin k → Option Verdict) :
    withLeaves (s.setLeaf l i v) L = withLeaves s L := by
  induction s with
  | bigOr _ _ => cases l; simp [withLeaves]
  | bigAnd _ _ => cases l; simp [withLeaves]
  | or _ _ _ ih₁ ih₂ =>
    cases l with
    | orLeft l₁ => simp only [Config.setLeaf_orLeft, withLeaves, ih₁]
    | orRight l₂ => simp only [Config.setLeaf_orRight, withLeaves, ih₂]
  | and _ _ _ ih₁ ih₂ =>
    cases l with
    | andLeft l₁ => simp only [Config.setLeaf_andLeft, withLeaves, ih₁]
    | andRight l₂ => simp only [Config.setLeaf_andRight, withLeaves, ih₂]

private theorem gateStep_withLeaves {Act : Type u} {Var : Type v} {k : ℕ}
    {M : CircuitMonitor Act Var} {s s' : Config M k} (hgate : GateStep s s')
    (L : LeafPos M → Fin k → Option Verdict)
    (hmono : ∀ l i v, s.getLeaf l i = some v → L l i = some v) :
    GateStep (withLeaves s L) (withLeaves s' L) := by
  induction hgate with
  | bigOr_yes i hi =>
    exact GateStep.bigOr_yes i (hmono .hereOr i .yes (by simpa using hi))
  | bigOr_no i hi =>
    exact GateStep.bigOr_no i (hmono .hereOr i .no (by simpa using hi))
  | bigOr_end i hi =>
    exact GateStep.bigOr_end i (hmono .hereOr i .endV (by simpa using hi))
  | bigOr_zero h0 => exact GateStep.bigOr_zero h0
  | bigOr_allEnd h2 => exact GateStep.bigOr_allEnd h2
  | bigAnd_no i hi =>
    exact GateStep.bigAnd_no i (hmono .hereAnd i .no (by simpa using hi))
  | bigAnd_yes i hi =>
    exact GateStep.bigAnd_yes i (hmono .hereAnd i .yes (by simpa using hi))
  | bigAnd_end i hi =>
    exact GateStep.bigAnd_end i (hmono .hereAnd i .endV (by simpa using hi))
  | bigAnd_zero h0 => exact GateStep.bigAnd_zero h0
  | bigAnd_allEnd h2 => exact GateStep.bigAnd_allEnd h2
  | or_yesL h1 => exact GateStep.or_yesL (by rwa [rootVerdict_withLeaves])
  | or_yesR h2 => exact GateStep.or_yesR (by rwa [rootVerdict_withLeaves])
  | or_noL h1 => exact GateStep.or_noL (by rwa [rootVerdict_withLeaves])
  | or_noR h2 => exact GateStep.or_noR (by rwa [rootVerdict_withLeaves])
  | or_endL h1 => exact GateStep.or_endL (by rwa [rootVerdict_withLeaves])
  | or_endR h2 => exact GateStep.or_endR (by rwa [rootVerdict_withLeaves])
  | or_zero h0 => exact GateStep.or_zero h0
  | or_allEnd h2 => exact GateStep.or_allEnd h2
  | or_left _ ih =>
    exact GateStep.or_left (ih _ fun l i v hv ↦ hmono (.orLeft l) i v (by simpa using hv))
  | or_right _ ih =>
    exact GateStep.or_right (ih _ fun l i v hv ↦ hmono (.orRight l) i v (by simpa using hv))
  | and_noL h1 => exact GateStep.and_noL (by rwa [rootVerdict_withLeaves])
  | and_noR h2 => exact GateStep.and_noR (by rwa [rootVerdict_withLeaves])
  | and_yesL h1 => exact GateStep.and_yesL (by rwa [rootVerdict_withLeaves])
  | and_yesR h2 => exact GateStep.and_yesR (by rwa [rootVerdict_withLeaves])
  | and_endL h1 => exact GateStep.and_endL (by rwa [rootVerdict_withLeaves])
  | and_endR h2 => exact GateStep.and_endR (by rwa [rootVerdict_withLeaves])
  | and_zero h0 => exact GateStep.and_zero h0
  | and_allEnd h2 => exact GateStep.and_allEnd h2
  | and_left _ ih =>
    exact GateStep.and_left (ih _ fun l i v hv ↦ hmono (.andLeft l) i v (by simpa using hv))
  | and_right _ ih =>
    exact GateStep.and_right (ih _ fun l i v hv ↦ hmono (.andRight l) i v (by simpa using hv))

private def VerdictConsistent {Act : Type u} {Var : Type v} {M : CircuitMonitor Act Var} {k : ℕ}
    (ic : InstrConfig M k) : Prop :=
  ∀ l i v, ic.cfg.getLeaf l i = some v → ic.mons l i = .verdict v

private theorem regInstrStep_verdict_tau_false {Act : Type u} {Var : Type v}
    {v : Verdict} {t : ωSequence Act} {m' : RegMon Act Var}
    (h : RegInstrStep (.verdict v, t) .tau (m', t)) : False := by
  cases h with
  | tau hmon => cases hmon

private theorem regInstrStep_verdict_act_eq {Act : Type u} {Var : Type v}
    {v : Verdict} {t : ωSequence Act} {a : Act} {m' : RegMon Act Var}
    (h : RegInstrStep (.verdict v, t) (.act a) (m', t.tail)) : m' = .verdict v := by
  cases h with
  | mon _ hmon =>
    cases hmon
    rfl
  | term _ hnoa _ =>
    exact False.elim (hnoa (.verdict v) (RegMonStep.verdict v a))

private theorem verdictConsistent_and_leaf_mono {Act : Type u} {Var : Type v}
    {M : CircuitMonitor Act Var} {k : ℕ} {ic ic' : InstrConfig M k}
    (hstep : InstrStep ic ic') (hvc : VerdictConsistent ic) :
    VerdictConsistent ic' ∧
    ∀ l i v, ic.cfg.getLeaf l i = some v → ic'.cfg.getLeaf l i = some v := by
  induction hstep with
  | tau l i m' hτ =>
    refine ⟨fun l' j v hleaf ↦ ?_, fun l' j v hleaf ↦ hleaf⟩
    dsimp only at hleaf ⊢
    by_cases hlj : l' = l ∧ j = i
    · rcases hlj with ⟨rfl, rfl⟩
      have hm := hvc l' j v hleaf
      rw [hm] at hτ
      exact False.elim (regInstrStep_verdict_tau_false hτ)
    · have hne : l' ≠ l ∨ j ≠ i := by
        by_cases hl : l' = l
        · exact Or.inr fun hj ↦ hlj ⟨hl, hj⟩
        · exact Or.inl hl
      rw [updateMon_ne _ hne]
      exact hvc l' j v hleaf
  | syncAct i a ms' hsteps =>
    refine ⟨fun l j v hleaf ↦ ?_, fun l j v hleaf ↦ hleaf⟩
    dsimp only at hleaf ⊢
    by_cases hji : j = i
    · subst hji
      rw [updateTraceMons_self]
      have hm := hvc l j v hleaf
      have hs := hsteps l
      rw [hm] at hs
      exact regInstrStep_verdict_act_eq hs
    · rw [updateTraceMons_ne _ hji]
      exact hvc l j v hleaf
  | gate cfg' hgate =>
    refine ⟨fun l i v hleaf ↦ ?_, fun l i v hleaf ↦ ?_⟩
    · dsimp only at hleaf ⊢
      rw [gateStep_getLeaf hgate] at hleaf
      exact hvc l i v hleaf
    · dsimp only
      rwa [gateStep_getLeaf hgate]
  | verdictProp ic₁ l i v _ hcfg hmon ih =>
    rcases ih with ⟨hvc₁, _⟩
    refine ⟨fun l' j w hleaf ↦ ?_, fun l' j w hleaf ↦ ?_⟩
    · dsimp only at hleaf ⊢
      by_cases hlj : l' = l ∧ j = i
      · rcases hlj with ⟨rfl, rfl⟩
        rw [Config.getLeaf_setLeaf_self] at hleaf
        cases hleaf
        exact hmon
      · have hne : l' ≠ l ∨ j ≠ i := by
          by_cases hl : l' = l
          · exact Or.inr fun hj ↦ hlj ⟨hl, hj⟩
          · exact Or.inl hl
        rw [Config.getLeaf_setLeaf_ne _ hne] at hleaf
        exact hvc₁ l' j w (hcfg.symm ▸ hleaf)
    · dsimp only
      by_cases hlj : l' = l ∧ j = i
      · rcases hlj with ⟨rfl, rfl⟩
        have hm₁ := hvc₁ l' j w (hcfg.symm ▸ hleaf)
        rw [hmon] at hm₁
        cases hm₁
        exact Config.getLeaf_setLeaf_self _ _ _ _
      · have hne : l' ≠ l ∨ j ≠ i := by
          by_cases hl : l' = l
          · exact Or.inr fun hj ↦ hlj ⟨hl, hj⟩
          · exact Or.inl hl
        rw [Config.getLeaf_setLeaf_ne _ hne]
        exact hleaf

private theorem instrReach_verdictConsistent {Act : Type u} {Var : Type v}
    {M : CircuitMonitor Act Var} {k : ℕ} {T : Fin k → ωSequence Act} {ic : InstrConfig M k}
    (hreach : InstrReach (initInstrConfig M T) ic) : VerdictConsistent ic := by
  rw [instrReach_iff] at hreach
  induction hreach with
  | refl =>
    intro l i v hleaf
    simp at hleaf
  | tail _ hstep ih =>
    exact (verdictConsistent_and_leaf_mono hstep ih).1

private theorem gateReach_of_instrReach {Act : Type u} {Var : Type v}
    {M : CircuitMonitor Act Var} {k : ℕ} {T : Fin k → ωSequence Act} {ic : InstrConfig M k}
    (hreach : InstrReach (initInstrConfig M T) ic) :
    Relation.ReflTransGen GateStep (Config.ofLeaves M ic.cfg.getLeaf) ic.cfg := by
  suffices h : ∀ (ic₁ : InstrConfig M k), InstrReach (initInstrConfig M T) ic₁ →
      ∀ (L : LeafPos M → Fin k → Option Verdict),
        (∀ l i v, ic₁.cfg.getLeaf l i = some v → L l i = some v) →
        Relation.ReflTransGen GateStep (Config.ofLeaves M L) (withLeaves ic₁.cfg L) by
    simpa only [withLeaves_getLeaf] using h ic hreach ic.cfg.getLeaf (fun _ _ _ hv ↦ hv)
  intro ic₁ hreach₁
  rw [instrReach_iff] at hreach₁
  induction hreach₁ with
  | refl =>
    intro L _
    simp only [initInstrConfig_cfg, withLeaves_init]
    exact .refl
  | @tail ic₁ ic₂ hpre hstep ih =>
    intro L hL
    have hvc₁ : VerdictConsistent ic₁ := instrReach_verdictConsistent (instrReach_iff.mpr hpre)
    have hmono := (verdictConsistent_and_leaf_mono hstep hvc₁).2
    have hpreG := ih L (fun l i v hv ↦ hL l i v (hmono l i v hv))
    cases hstep with
    | tau _ _ _ _ => exact hpreG
    | syncAct _ _ _ _ => exact hpreG
    | gate cfg' hgate =>
      exact hpreG.tail (gateStep_withLeaves hgate L (fun l i v hv ↦ hL l i v (hmono l i v hv)))
    | verdictProp _ l i v _ _ _ =>
      simpa only [withLeaves_setLeaf] using hpreG

private theorem gateReach_lift_orLeft {Act : Type u} {Var : Type v}
    {M₁ M₂ : CircuitMonitor Act Var} {k : ℕ} (val : GateVal 2)
    {s₁ s₁' : Config M₁ k} (s₂ : Config M₂ k)
    (h : Relation.ReflTransGen GateStep s₁ s₁') :
    Relation.ReflTransGen GateStep (Config.or val s₁ s₂) (.or val s₁' s₂) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (GateStep.or_left hstep)

private theorem gateReach_lift_orRight {Act : Type u} {Var : Type v}
    {M₁ M₂ : CircuitMonitor Act Var} {k : ℕ} (val : GateVal 2)
    (s₁ : Config M₁ k) {s₂ s₂' : Config M₂ k}
    (h : Relation.ReflTransGen GateStep s₂ s₂') :
    Relation.ReflTransGen GateStep (Config.or val s₁ s₂) (.or val s₁ s₂') := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (GateStep.or_right hstep)

private theorem gateReach_lift_andLeft {Act : Type u} {Var : Type v}
    {M₁ M₂ : CircuitMonitor Act Var} {k : ℕ} (val : GateVal 2)
    {s₁ s₁' : Config M₁ k} (s₂ : Config M₂ k)
    (h : Relation.ReflTransGen GateStep s₁ s₁') :
    Relation.ReflTransGen GateStep (Config.and val s₁ s₂) (.and val s₁' s₂) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (GateStep.and_left hstep)

private theorem gateReach_lift_andRight {Act : Type u} {Var : Type v}
    {M₁ M₂ : CircuitMonitor Act Var} {k : ℕ} (val : GateVal 2)
    (s₁ : Config M₁ k) {s₂ s₂' : Config M₂ k}
    (h : Relation.ReflTransGen GateStep s₂ s₂') :
    Relation.ReflTransGen GateStep (Config.and val s₁ s₂) (.and val s₁ s₂') := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (GateStep.and_right hstep)

/-- Multi-step parallel composition for disjunction `M₁ ∨ M₂`: for closed guarded circuit monitors
`M₁` and `M₂`, any pair of reachable configurations `ic₁` of `M₁(T)` and `ic₂` of `M₂(T)` can be
jointly realized beneath the root `∨`-gate of `(M₁ ∨ M₂)(T)`. -/
theorem parallel_compose_or {Act : Type u} {Var : Type v}
    {M₁ M₂ : CircuitMonitor Act Var} {k : ℕ}
    (hc₁ : M₁.IsClosed) (hg₁ : M₁.IsGuarded) (hc₂ : M₂.IsClosed) (hg₂ : M₂.IsGuarded)
    {T : Fin k → ωSequence Act} {ic₁ : InstrConfig M₁ k} {ic₂ : InstrConfig M₂ k}
    (h₁ : InstrReach (initInstrConfig M₁ T) ic₁)
    (h₂ : InstrReach (initInstrConfig M₂ T) ic₂) :
    ∃ (mons' : LeafPos (.or M₁ M₂) → Fin k → RegMon Act Var) (T' : Fin k → ωSequence Act),
      InstrReach (initInstrConfig (.or M₁ M₂) T)
        ⟨Config.or (.code (GateVal.initCode 2)) ic₁.cfg ic₂.cfg, mons', T'⟩ := by
  let L : LeafPos (.or M₁ M₂) → Fin k → Option Verdict := fun l i ↦
    match l with
    | .orLeft l₁ => ic₁.cfg.getLeaf l₁ i
    | .orRight l₂ => ic₂.cfg.getLeaf l₂ i
  have hL : ∀ l i v, L l i = some v →
      ∃ t', (regInstrLTS Act Var).CanReach (l.initMon, T i) (.verdict v, t') := by
    intro l i v hv
    cases l with
    | orLeft l₁ =>
      rw [LeafPos.initMon_orLeft]
      exact instrReach_leafVerdict h₁ hv
    | orRight l₂ =>
      rw [LeafPos.initMon_orRight]
      exact instrReach_leafVerdict h₂ hv
  have hclosed : (CircuitMonitor.or M₁ M₂).IsClosed :=
    (CircuitMonitor.isClosed_or_iff M₁ M₂).mpr ⟨hc₁, hc₂⟩
  have hguarded : (CircuitMonitor.or M₁ M₂).IsGuarded :=
    (CircuitMonitor.isGuarded_or_iff M₁ M₂).mpr ⟨hg₁, hg₂⟩
  rcases reach_leafAssignment (M := .or M₁ M₂) hclosed hguarded T L hL with
    ⟨mons', T', hleaves⟩
  have hG₁ := gateReach_lift_orLeft (.code (GateVal.initCode 2))
    (Config.ofLeaves M₂ ic₂.cfg.getLeaf) (gateReach_of_instrReach h₁)
  have hG₂ := gateReach_lift_orRight (.code (GateVal.initCode 2))
    ic₁.cfg (gateReach_of_instrReach h₂)
  have hG := hG₁.trans hG₂
  rw [Config.ofLeaves_or] at hleaves
  exact ⟨mons', T', instrReach_trans hleaves (instrReach_of_gateReach hG mons' T')⟩

/-- Multi-step parallel composition for conjunction `M₁ ∧ M₂`: for closed guarded circuit monitors
`M₁` and `M₂`, any pair of reachable configurations `ic₁` of `M₁(T)` and `ic₂` of `M₂(T)` can be
jointly realized beneath the root `∧`-gate of `(M₁ ∧ M₂)(T)`. -/
theorem parallel_compose_and {Act : Type u} {Var : Type v}
    {M₁ M₂ : CircuitMonitor Act Var} {k : ℕ}
    (hc₁ : M₁.IsClosed) (hg₁ : M₁.IsGuarded) (hc₂ : M₂.IsClosed) (hg₂ : M₂.IsGuarded)
    {T : Fin k → ωSequence Act} {ic₁ : InstrConfig M₁ k} {ic₂ : InstrConfig M₂ k}
    (h₁ : InstrReach (initInstrConfig M₁ T) ic₁)
    (h₂ : InstrReach (initInstrConfig M₂ T) ic₂) :
    ∃ (mons' : LeafPos (.and M₁ M₂) → Fin k → RegMon Act Var) (T' : Fin k → ωSequence Act),
      InstrReach (initInstrConfig (.and M₁ M₂) T)
        ⟨Config.and (.code (GateVal.initCode 2)) ic₁.cfg ic₂.cfg, mons', T'⟩ := by
  let L : LeafPos (.and M₁ M₂) → Fin k → Option Verdict := fun l i ↦
    match l with
    | .andLeft l₁ => ic₁.cfg.getLeaf l₁ i
    | .andRight l₂ => ic₂.cfg.getLeaf l₂ i
  have hL : ∀ l i v, L l i = some v →
      ∃ t', (regInstrLTS Act Var).CanReach (l.initMon, T i) (.verdict v, t') := by
    intro l i v hv
    cases l with
    | andLeft l₁ =>
      rw [LeafPos.initMon_andLeft]
      exact instrReach_leafVerdict h₁ hv
    | andRight l₂ =>
      rw [LeafPos.initMon_andRight]
      exact instrReach_leafVerdict h₂ hv
  have hclosed : (CircuitMonitor.and M₁ M₂).IsClosed :=
    (CircuitMonitor.isClosed_and_iff M₁ M₂).mpr ⟨hc₁, hc₂⟩
  have hguarded : (CircuitMonitor.and M₁ M₂).IsGuarded :=
    (CircuitMonitor.isGuarded_and_iff M₁ M₂).mpr ⟨hg₁, hg₂⟩
  rcases reach_leafAssignment (M := .and M₁ M₂) hclosed hguarded T L hL with
    ⟨mons', T', hleaves⟩
  have hG₁ := gateReach_lift_andLeft (.code (GateVal.initCode 2))
    (Config.ofLeaves M₂ ic₂.cfg.getLeaf) (gateReach_of_instrReach h₁)
  have hG₂ := gateReach_lift_andRight (.code (GateVal.initCode 2))
    ic₁.cfg (gateReach_of_instrReach h₂)
  have hG := hG₁.trans hG₂
  rw [Config.ofLeaves_and] at hleaves
  exact ⟨mons', T', instrReach_trans hleaves (instrReach_of_gateReach hG mons' T')⟩

/-! ### 2. Violation Completeness and Proposition 1 (`main.tex:587-600`) -/

private theorem gateReach_bigOr_all_no {Act : Type u} {Var : Type v} {k : ℕ}
    (m : RegMon Act Var) (leaves : Fin k → Option Verdict)
    (hno : ∀ i : Fin k, leaves i = some .no) :
    Relation.ReflTransGen GateStep
      (Config.bigOr (m := m) (.code (GateVal.initCode k)) leaves)
      (.bigOr (.verdict .no) leaves) := by
  have hclear : ∀ (n : ℕ), n ≤ k →
      ∃ j : Fin (2 ^ (k + 1)),
        Relation.ReflTransGen GateStep
          (Config.bigOr (m := m) (.code (GateVal.initCode k)) leaves)
          (.bigOr (.code j) leaves) ∧
        (∀ r : ℕ, r < n → j.val.testBit r = false) ∧
        j.val.testBit k = false := by
    intro n
    induction n with
    | zero =>
      intro _
      exact ⟨GateVal.initCode k, .refl, fun _ hr ↦ by omega, by simp [GateVal.testBit_initCode]⟩
    | succ n ih =>
      intro hnk
      rcases ih (Nat.le_of_succ_le hnk) with ⟨j, hreach, hlow, hend⟩
      let idx : Fin k := ⟨n, hnk⟩
      refine ⟨GateVal.clearBit j idx, hreach.tail (GateStep.bigOr_no idx (hno idx)), ?_, ?_⟩
      · intro r hr
        rw [GateVal.testBit_clearBit]
        by_cases hrn : r = n
        · simp [idx, hrn]
        · have hlt : r < n := by omega
          simp [idx, hrn, hlow r hlt]
      · rw [GateVal.testBit_clearBit]
        have hkn : k ≠ n := by omega
        simp [idx, hkn, hend]
  rcases hclear k le_rfl with ⟨j, hreach, hlow, hend⟩
  have hj0 : j.val = 0 := (GateVal.val_eq_zero_iff j).mpr ⟨hlow, hend⟩
  exact hreach.tail (GateStep.bigOr_zero hj0)

private theorem clearBit_initCode_two :
    (GateVal.clearBit (GateVal.clearBit (GateVal.initCode 2) ⟨0, by omega⟩)
      ⟨1, by omega⟩).val = 0 := by
  rw [GateVal.val_eq_zero_iff]
  refine ⟨fun m hm ↦ ?_, ?_⟩
  · have hcases : m = 0 ∨ m = 1 := by omega
    rcases hcases with rfl | rfl <;>
      simp only [GateVal.testBit_clearBit, GateVal.testBit_initCode] <;> decide
  · simp only [GateVal.testBit_clearBit, GateVal.testBit_initCode]
    decide

/-- Tuple violation completeness of `Syn(φ)` for every closed guarded `φ ∈ Hyper¹-sHML`
(Proposition 1, `main.tex:587-600`). -/
theorem syn_violationComplete_tuple {Act : Type u} {Var : Type v} {TraceVar : Type w}
    {φ : Hyper1SHML Act Var TraceVar} (hclosed : φ.IsClosed) (hguarded : φ.IsGuarded) :
    (syn φ).IsViolationCompleteTuple φ := by
  induction φ with
  | existsTrace π ψ =>
    rw [CircuitMonitor.isViolationCompleteTuple_iff]
    intro k T hnot
    have hψc : ψ.IsClosed := (Hyper1SHML.isClosed_existsTrace_iff π ψ).mp hclosed
    have hψg : ψ.IsGuarded := (Hyper1SHML.isGuarded_existsTrace_iff π ψ).mp hguarded
    have hall : ∀ i : Fin k, ¬ ψ.Satisfies (T i) := fun i hi ↦
      hnot ((Hyper1SHML.satisfiesTuple_existsTrace_iff T π ψ).mpr ⟨i, hi⟩)
    rw [syn_existsTrace, CircuitMonitor.rejects_iff]
    let L : LeafPos (.bigOr (regSyn ψ)) → Fin k → Option Verdict := fun _ _ ↦ some .no
    have hL : ∀ l i v, L l i = some v →
        ∃ t', (regInstrLTS Act Var).CanReach (l.initMon, T i) (.verdict v, t') := by
      intro l i v hv
      cases l
      cases hv
      rw [LeafPos.initMon_hereOr]
      exact (RegMon.rejects_iff _ _).mp (regSyn_violationComplete hψc (hall i))
    rcases reach_leafAssignment (M := .bigOr (regSyn ψ))
        ((CircuitMonitor.isClosed_bigOr_iff _).mpr (regSyn_isClosed hψc))
        ((CircuitMonitor.isGuarded_bigOr_iff _).mpr (regSyn_isGuarded hψg)) T L hL with
      ⟨mons', T', hleaves⟩
    have hG := gateReach_bigOr_all_no (k := k) (regSyn ψ) (fun _ ↦ some .no) (fun _ ↦ rfl)
    rw [Config.ofLeaves_bigOr] at hleaves
    exact ⟨⟨Config.bigOr (.verdict .no) (fun _ ↦ some .no), mons', T'⟩,
      instrReach_trans hleaves (instrReach_of_gateReach hG mons' T'),
      Config.rootVerdict_bigOr_verdict _ _⟩
  | forallTrace π ψ =>
    rw [CircuitMonitor.isViolationCompleteTuple_iff]
    intro k T hnot
    have hψc : ψ.IsClosed := (Hyper1SHML.isClosed_forallTrace_iff π ψ).mp hclosed
    have hψg : ψ.IsGuarded := (Hyper1SHML.isGuarded_forallTrace_iff π ψ).mp hguarded
    have hex : ∃ i : Fin k, ¬ ψ.Satisfies (T i) := by
      by_contra hall
      push Not at hall
      exact hnot ((Hyper1SHML.satisfiesTuple_forallTrace_iff T π ψ).mpr hall)
    rcases hex with ⟨i₀, hi₀⟩
    rw [syn_forallTrace, CircuitMonitor.rejects_iff]
    let L : LeafPos (.bigAnd (regSyn ψ)) → Fin k → Option Verdict :=
      fun _ j ↦ if j = i₀ then some .no else none
    have hL : ∀ l j v, L l j = some v →
        ∃ t', (regInstrLTS Act Var).CanReach (l.initMon, T j) (.verdict v, t') := by
      intro l j v hv
      cases l
      rw [LeafPos.initMon_hereAnd]
      by_cases hj : j = i₀
      · subst hj
        simp only [L, ↓reduceIte, Option.some.injEq] at hv
        subst hv
        exact (RegMon.rejects_iff _ _).mp (regSyn_violationComplete hψc hi₀)
      · simp [L, hj] at hv
    rcases reach_leafAssignment (M := .bigAnd (regSyn ψ))
        ((CircuitMonitor.isClosed_bigAnd_iff _).mpr (regSyn_isClosed hψc))
        ((CircuitMonitor.isGuarded_bigAnd_iff _).mpr (regSyn_isGuarded hψg)) T L hL with
      ⟨mons', T', hleaves⟩
    rw [Config.ofLeaves_bigAnd] at hleaves
    have hstep := InstrStep.gate
      ⟨Config.bigAnd (.code (GateVal.initCode k)) (fun j ↦ L .hereAnd j), mons', T'⟩
      (Config.bigAnd (.verdict .no) (fun j ↦ L .hereAnd j))
      (GateStep.bigAnd_no i₀ (by simp [L]))
    exact ⟨_, instrReach_trans hleaves (instrReach_single hstep),
      Config.rootVerdict_bigAnd_verdict _ _⟩
  | sup φ₁ φ₂ ih₁ ih₂ =>
    rw [CircuitMonitor.isViolationCompleteTuple_iff]
    intro k T hnot
    have ⟨hc₁, hc₂⟩ := (Hyper1SHML.isClosed_sup_iff φ₁ φ₂).mp hclosed
    have ⟨hg₁, hg₂⟩ := (Hyper1SHML.isGuarded_sup_iff φ₁ φ₂).mp hguarded
    have hnot₁ : ¬ φ₁.SatisfiesTuple T := fun h ↦
      hnot ((Hyper1SHML.satisfiesTuple_sup_iff T φ₁ φ₂).mpr (Or.inl h))
    have hnot₂ : ¬ φ₂.SatisfiesTuple T := fun h ↦
      hnot ((Hyper1SHML.satisfiesTuple_sup_iff T φ₁ φ₂).mpr (Or.inr h))
    have hrej₁ := (CircuitMonitor.isViolationCompleteTuple_iff _ _).mp (ih₁ hc₁ hg₁) k T hnot₁
    have hrej₂ := (CircuitMonitor.isViolationCompleteTuple_iff _ _).mp (ih₂ hc₂ hg₂) k T hnot₂
    rcases (CircuitMonitor.rejects_iff _ _).mp hrej₁ with ⟨ic₁, hr₁, hv₁⟩
    rcases (CircuitMonitor.rejects_iff _ _).mp hrej₂ with ⟨ic₂, hr₂, hv₂⟩
    rcases parallel_compose_or (syn_isClosed hc₁) (syn_isGuarded hg₁)
        (syn_isClosed hc₂) (syn_isGuarded hg₂) hr₁ hr₂ with ⟨mons', T', hpar⟩
    have hs1 : GateStep
        (Config.or (.code (GateVal.initCode 2)) ic₁.cfg ic₂.cfg)
        (.or (.code (GateVal.clearBit (GateVal.initCode 2) ⟨0, by omega⟩)) ic₁.cfg ic₂.cfg) :=
      GateStep.or_noL hv₁
    have hs2 : GateStep
        (Config.or (.code (GateVal.clearBit (GateVal.initCode 2) ⟨0, by omega⟩)) ic₁.cfg ic₂.cfg)
        (.or (.code (GateVal.clearBit (GateVal.clearBit (GateVal.initCode 2) ⟨0, by omega⟩)
          ⟨1, by omega⟩)) ic₁.cfg ic₂.cfg) :=
      GateStep.or_noR hv₂
    have hs3 : GateStep
        (Config.or (.code (GateVal.clearBit (GateVal.clearBit (GateVal.initCode 2) ⟨0, by omega⟩)
          ⟨1, by omega⟩)) ic₁.cfg ic₂.cfg)
        (.or (.verdict .no) ic₁.cfg ic₂.cfg) :=
      GateStep.or_zero clearBit_initCode_two
    have hG : Relation.ReflTransGen GateStep
        (Config.or (.code (GateVal.initCode 2)) ic₁.cfg ic₂.cfg)
        (.or (.verdict .no) ic₁.cfg ic₂.cfg) :=
      ((Relation.ReflTransGen.single hs1).tail hs2).tail hs3
    rw [syn_sup, CircuitMonitor.rejects_iff]
    exact ⟨⟨Config.or (.verdict .no) ic₁.cfg ic₂.cfg, mons', T'⟩,
      instrReach_trans hpar (instrReach_of_gateReach hG mons' T'),
      Config.rootVerdict_or_verdict _ _ _⟩
  | inf φ₁ φ₂ ih₁ ih₂ =>
    rw [CircuitMonitor.isViolationCompleteTuple_iff]
    intro k T hnot
    have ⟨hc₁, hc₂⟩ := (Hyper1SHML.isClosed_inf_iff φ₁ φ₂).mp hclosed
    have ⟨hg₁, hg₂⟩ := (Hyper1SHML.isGuarded_inf_iff φ₁ φ₂).mp hguarded
    have hdisj : ¬ φ₁.SatisfiesTuple T ∨ ¬ φ₂.SatisfiesTuple T := by
      by_contra hboth
      push Not at hboth
      exact hnot ((Hyper1SHML.satisfiesTuple_inf_iff T φ₁ φ₂).mpr hboth)
    rcases hdisj with hnot₁ | hnot₂
    · have hrej₁ := (CircuitMonitor.isViolationCompleteTuple_iff _ _).mp (ih₁ hc₁ hg₁) k T hnot₁
      rcases (CircuitMonitor.rejects_iff _ _).mp hrej₁ with ⟨ic₁, hr₁, hv₁⟩
      rcases parallel_compose_and (syn_isClosed hc₁) (syn_isGuarded hg₁)
          (syn_isClosed hc₂) (syn_isGuarded hg₂) hr₁ (instrReach_refl (initInstrConfig (syn φ₂) T))
          with ⟨mons', T', hpar⟩
      have hstep := InstrStep.gate
        ⟨Config.and (.code (GateVal.initCode 2)) ic₁.cfg (initInstrConfig (syn φ₂) T).cfg,
          mons', T'⟩
        (Config.and (.verdict .no) ic₁.cfg (initInstrConfig (syn φ₂) T).cfg)
        (GateStep.and_noL hv₁)
      rw [syn_inf, CircuitMonitor.rejects_iff]
      exact ⟨_, instrReach_trans hpar (instrReach_single hstep),
        Config.rootVerdict_and_verdict _ _ _⟩
    · have hrej₂ := (CircuitMonitor.isViolationCompleteTuple_iff _ _).mp (ih₂ hc₂ hg₂) k T hnot₂
      rcases (CircuitMonitor.rejects_iff _ _).mp hrej₂ with ⟨ic₂, hr₂, hv₂⟩
      rcases parallel_compose_and (syn_isClosed hc₁) (syn_isGuarded hg₁)
          (syn_isClosed hc₂) (syn_isGuarded hg₂) (instrReach_refl (initInstrConfig (syn φ₁) T)) hr₂
          with ⟨mons', T', hpar⟩
      have hstep := InstrStep.gate
        ⟨Config.and (.code (GateVal.initCode 2)) (initInstrConfig (syn φ₁) T).cfg ic₂.cfg,
          mons', T'⟩
        (Config.and (.verdict .no) (initInstrConfig (syn φ₁) T).cfg ic₂.cfg)
        (GateStep.and_noR hv₂)
      rw [syn_inf, CircuitMonitor.rejects_iff]
      exact ⟨_, instrReach_trans hpar (instrReach_single hstep),
        Config.rootVerdict_and_verdict _ _ _⟩

/-- Violation completeness of `Syn(φ)` over finite sets of infinite traces (Proposition 1,
`main.tex:587-600`). -/
theorem syn_violationComplete {Act : Type u} {Var : Type v} {TraceVar : Type w}
    {φ : Hyper1SHML Act Var TraceVar} (hclosed : φ.IsClosed) (hguarded : φ.IsGuarded) :
    (syn φ).IsViolationComplete φ :=
  CircuitMonitor.isViolationComplete_of_isViolationCompleteTuple
    (syn_violationComplete_tuple hclosed hguarded)

/-- Proposition 1 (`main.tex:587-600`, `\label{{prop:viol_comp}}`): for every closed guarded
formula `φ ∈ Hyper¹-sHML`, the synthesized circuit monitor `Syn(φ)` is both sound and
violation-complete for `φ` over all finite sets of infinite traces. -/
theorem syn_sound_and_violationComplete {Act : Type u} {Var : Type v} {TraceVar : Type w}
    {φ : Hyper1SHML Act Var TraceVar} (hclosed : φ.IsClosed) (hguarded : φ.IsGuarded) :
    (syn φ).IsSound φ ∧ (syn φ).IsViolationComplete φ :=
  ⟨syn_sound hclosed, syn_violationComplete hclosed hguarded⟩

end Papers.arxiv_2202_11570
