module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Derrick, Simon Doherty, Brijesh
   Dongol, Gerhard Schellhorn, Heike Wehrheim, "On Strong Observational Refinement and Forward
   Simulation", arXiv:2107.14509, https://arxiv.org/abs/2107.14509. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_14509.TraceMap
import Cslib.Foundations.Data.OmegaSequence.Init
import Mathlib.Data.List.Infix
import Mathlib.Data.Nat.Find

/-!
# Constructed Scheduler `S₂`, Lemma 5, Theorem 1, and Main Refinement Theorem

Constructs the abstract deterministic admissible scheduler `S₂` from Appendix A of
`arXiv:2107.14509`, proves well-definedness, Lemma 5 (`lemma5`), Theorem 1 (`theorem1`), the
projected trace-set equality theorems (`projExt_schedTraces_eq`, `projProg_schedTraces_eq`), and
Theorem `lem:progforward` (`strongObsRefines_of_progressiveForwardSimulation`).

## Main definitions

- `liftExtSet`: canonical embedding of `Γ_P`-actions from `P × O₁` into `P × O₂`.
- `schedAtWitness`: witness-dependent specification of `S₂(σ₂)` from Definition 4 (Appendix A).
- `constructedScheduler`: the scheduler `S₂` on `P × O₂`.

## Main results

- `constructedScheduler_wellDefined`: `S₂` is independent of the choice of witness `τ₁`
  (Theorem, `main.tex:592-594`).
- `lemma5`: inductive step characterizing single-step extensions in `T(P × O₂, S₂)`
  (`lemma5`, `main.tex:624-632`).
- `theorem1_fin`, `theorem1_inf`, `theorem1`: exact characterization
  `T(P × O₂, S₂) = {σ₂ | ∃ τ₁ ∈ T(P × O₁, S₁), σ₂ ⊑ f(τ₁)}` (`theorem1`, `main.tex:697-699`).
- `constructedScheduler_isDeterministic`, `constructedScheduler_isAdmitted`: `S₂` is a
  deterministic scheduler admitted by `P × O₂`.
- `projExt_schedTraces_eq`, `projProg_schedTraces_eq`: `T(P × O₁, S₁)|Γ_P = T(P × O₂, S₂)|Γ_P`
  and `T(P × O₁, S₁)|Σ_P = T(P × O₂, S₂)|Σ_P` (Final Theorem, `main.tex:710-713`).
- `strongObsRefines_of_progressiveForwardSimulation`: Theorem `lem:progforward`
  (`main.tex:320-322`), progressive `(C ∪ R)`-forward simulation implies `O₁ ≤_S O₂`.
-/

public section

namespace Papers.arxiv_2107_14509

open Cslib

universe uP u₁ u₂ vP v₁ v₂ vC vR

section SchedulerConstruction

variable {QP : Type uP} {Q₁ : Type u₁} {Q₂ : Type u₂}
  {ActP : Type vP} {Act₁ : Type v₁} {Act₂ : Type v₂} {C : Type vC} {R : Type vR}
  {P : PointedLTS QP (ProgAct ActP C R)}
  {O₁ : PointedLTS Q₁ (ObjAct Act₁ C R)}
  {O₂ : PointedLTS Q₂ (ObjAct Act₂ C R)}
  {F : Q₁ → Q₂ → Prop} {lt : Q₁ → Q₁ → Prop}

/-- Embeds the external (`Γ_P = Σ_P ∪ C ∪ R`) actions of a set `U ⊆ ProdAct ActP Act₁ C R`
into `ProdAct ActP Act₂ C R`. -/
def liftExtSet (U : Set (ProdAct ActP Act₁ C R)) : Set (ProdAct ActP Act₂ C R) :=
  { b | ∃ (e : ProgAct ActP C R) (a₁ : ProdAct ActP Act₁ C R),
    a₁ ∈ U ∧ a₁.toProg? = some e ∧ b.toProg? = some e }

/-- Membership of a program-only action in `liftExtSet U`. -/
@[simp]
theorem mem_liftExtSet_prog (U : Set (ProdAct ActP Act₁ C R)) (p : ActP) :
    (ProdAct.prog p : ProdAct ActP Act₂ C R) ∈ liftExtSet U ↔ ProdAct.prog p ∈ U := by
  constructor
  · rintro ⟨e, a₁, ha₁, he₁, he₂⟩
    rw [ProdAct.toProg?_prog] at he₂
    injection he₂ with he
    subst he
    cases a₁ with
    | prog p' =>
      rw [ProdAct.toProg?_prog] at he₁
      injection he₁ with hp
      injection hp with hp'
      rwa [← hp']
    | obj o => rw [ProdAct.toProg?_obj] at he₁; cases he₁
    | cr c => rw [ProdAct.toProg?_cr] at he₁; injection he₁ with h; cases h
  · intro hp
    exact ⟨.inl p, .prog p, hp, ProdAct.toProg?_prog p, ProdAct.toProg?_prog p⟩

/-- Membership of a call/return action in `liftExtSet U`. -/
@[simp]
theorem mem_liftExtSet_cr (U : Set (ProdAct ActP Act₁ C R)) (c : C ⊕ R) :
    (ProdAct.cr c : ProdAct ActP Act₂ C R) ∈ liftExtSet U ↔ ProdAct.cr c ∈ U := by
  constructor
  · rintro ⟨e, a₁, ha₁, he₁, he₂⟩
    rw [ProdAct.toProg?_cr] at he₂
    injection he₂ with he
    subst he
    cases a₁ with
    | prog p => rw [ProdAct.toProg?_prog] at he₁; injection he₁ with h; cases h
    | obj o => rw [ProdAct.toProg?_obj] at he₁; cases he₁
    | cr c' =>
      rw [ProdAct.toProg?_cr] at he₁
      injection he₁ with hc
      injection hc with hc'
      rwa [← hc']
  · intro hc
    exact ⟨.inr c, .cr c, hc, ProdAct.toProg?_cr c, ProdAct.toProg?_cr c⟩

/-- Object-internal actions never belong to `liftExtSet U`. -/
@[simp]
theorem mem_liftExtSet_obj (U : Set (ProdAct ActP Act₁ C R)) (o : Act₂) :
    (ProdAct.obj o : ProdAct ActP Act₂ C R) ∈ liftExtSet U ↔ False := by
  simp only [iff_false]
  rintro ⟨e, _, _, _, he₂⟩
  rw [ProdAct.toProg?_obj] at he₂
  cases he₂

/-- `liftExtSet` maps a singleton `{.cr c}` to `{.cr c}`. -/
theorem liftExtSet_singleton_cr (c : C ⊕ R) :
    liftExtSet (ActP := ActP) (Act₁ := Act₁) (Act₂ := Act₂) ({ProdAct.cr c}) =
      {ProdAct.cr c} := by
  ext b
  cases b <;> simp

/-- `liftExtSet` maps a singleton `{.prog p}` to `{.prog p}`. -/
theorem liftExtSet_singleton_prog (p : ActP) :
    liftExtSet (ActP := ActP) (Act₁ := Act₁) (Act₂ := Act₂) (C := C) (R := R) ({ProdAct.prog p}) =
      {ProdAct.prog p} := by
  ext b
  cases b <;> simp

/-- If every element of `U` is a program action `.prog _`, then every element of `liftExtSet U`
is a program action `.prog _`. -/
theorem liftExtSet_subset_prog {U : Set (ProdAct ActP Act₁ C R)}
    (hU : ∀ a ∈ U, ∃ p : ActP, a = .prog p) :
    ∀ b ∈ liftExtSet (Act₂ := Act₂) U, ∃ p : ActP, b = .prog p := by
  intro b hb
  cases b with
  | prog p => exact ⟨p, rfl⟩
  | obj o => exact False.elim ((mem_liftExtSet_obj U o).mp hb)
  | cr c =>
    have hc : ProdAct.cr c ∈ U := (mem_liftExtSet_cr U c).mp hb
    obtain ⟨p, hp⟩ := hU (.cr c) hc
    cases hp

/-- The unique index `n` given by Lemma 3 for a finite prefix `σ₂` of `f(τ₁)`. -/
private noncomputable def lemma3Index (hO₁ : O₁.IsDeterministic)
    (hsim : IsProgressiveForwardSimulation O₁ O₂ F lt)
    {τ₁ : ωSequence (ProdAct ActP Act₁ C R)}
    (hτ₁ : Trace.inf τ₁ ∈ (syncProd P O₁).Traces)
    {σ₂ : List (ProdAct ActP Act₂ C R)}
    (hpref : (Trace.fin σ₂).IsPrefix (.inf (mapInf hO₁ hsim τ₁ hτ₁))) : ℕ :=
  (lemma3 hO₁ hsim hτ₁ hpref).choose

/-- Length bounds for `lemma3Index`: `#f(τ₁|_n) ≤ #σ₂ < #f(τ₁|_{n+1})`. -/
private theorem lemma3Index_bounds (hO₁ : O₁.IsDeterministic)
    (hsim : IsProgressiveForwardSimulation O₁ O₂ F lt)
    {τ₁ : ωSequence (ProdAct ActP Act₁ C R)}
    (hτ₁ : Trace.inf τ₁ ∈ (syncProd P O₁).Traces)
    {σ₂ : List (ProdAct ActP Act₂ C R)}
    (hpref : (Trace.fin σ₂).IsPrefix (.inf (mapInf hO₁ hsim τ₁ hτ₁))) :
    let n := lemma3Index hO₁ hsim hτ₁ hpref
    (mapFin hsim (τ₁.take n)).length ≤ σ₂.length ∧
    σ₂.length < (mapFin hsim (τ₁.take (n + 1))).length := by
  have hspec := (lemma3 hO₁ hsim hτ₁ hpref).choose_spec.1
  dsimp only at hspec
  obtain ⟨hpre, hprop, _⟩ := hspec
  rw [Trace.properPrefix_iff, Trace.isPrefix_fin_fin] at hprop
  have hsucc : mapFin hsim (τ₁.take (lemma3Index hO₁ hsim hτ₁ hpref + 1)) =
      mapFin hsim (τ₁.take (lemma3Index hO₁ hsim hτ₁ hpref)) ++
        stepMap hsim (runFin hsim O₁.init O₂.init (τ₁.take
          (lemma3Index hO₁ hsim hτ₁ hpref))).2.1
          (τ₁ (lemma3Index hO₁ hsim hτ₁ hpref))
          (runFin hsim O₁.init O₂.init (τ₁.take
            (lemma3Index hO₁ hsim hτ₁ hpref))).2.2 := by
    rw [ωSequence.take_succ', mapFin_append_singleton]
  refine ⟨hpre.length_le, ?_⟩
  rw [hsucc]
  rcases Nat.eq_or_lt_of_le hprop.1.length_le with heq | hlt
  · exfalso
    apply hprop.2
    congr 1
    rcases hprop.1 with ⟨r, hr⟩
    have hrlen : r.length = 0 := by
      have := congrArg List.length hr
      rw [List.length_append] at this
      omega
    have hrnil : r = [] := List.eq_nil_of_length_eq_zero hrlen
    simpa [hrnil] using hr
  · exact hlt

/-- Any index `m` satisfying `#f(τ₁|_m) ≤ #σ₂ < #f(τ₁|_{m+1})` equals `lemma3Index`. -/
private theorem eq_lemma3Index_of_bounds (hO₁ : O₁.IsDeterministic)
    (hsim : IsProgressiveForwardSimulation O₁ O₂ F lt)
    {τ₁ : ωSequence (ProdAct ActP Act₁ C R)}
    (hτ₁ : Trace.inf τ₁ ∈ (syncProd P O₁).Traces)
    {σ₂ : List (ProdAct ActP Act₂ C R)}
    (hpref : (Trace.fin σ₂).IsPrefix (.inf (mapInf hO₁ hsim τ₁ hτ₁)))
    {m : ℕ}
    (hle : (mapFin hsim (τ₁.take m)).length ≤ σ₂.length)
    (hlt : σ₂.length < (mapFin hsim (τ₁.take (m + 1))).length) :
    m = lemma3Index hO₁ hsim hτ₁ hpref := by
  have hsucc : mapFin hsim (τ₁.take (m + 1)) =
      mapFin hsim (τ₁.take m) ++
        stepMap hsim (runFin hsim O₁.init O₂.init (τ₁.take m)).2.1 (τ₁ m)
          (runFin hsim O₁.init O₂.init (τ₁.take m)).2.2 := by
    rw [ωSequence.take_succ', mapFin_append_singleton]
  apply (lemma3 hO₁ hsim hτ₁ hpref).choose_spec.2 m
  dsimp only
  refine ⟨Trace.isPrefix_of_length_le_of_inf
    (mapFin_take_isPrefix_mapInf hO₁ hsim hτ₁ m) hpref hle, ?_, ?_⟩
  · rw [Trace.properPrefix_iff, ← hsucc, Trace.isPrefix_fin_fin]
    refine ⟨Trace.isPrefix_of_length_le_of_inf hpref
      (mapFin_take_isPrefix_mapInf hO₁ hsim hτ₁ (m + 1)) (Nat.le_of_lt hlt), ?_⟩
    intro heq
    injection heq with hlist
    have := congrArg List.length hlist
    omega
  · intro hnil
    rw [hsucc, hnil, List.append_nil] at hlt
    omega

/-- The next action `a = f(τ₁)[#σ₂]` belongs to the step block `α` at `n = lemma3Index`. -/
private theorem next_action_mem_stepMap (hO₁ : O₁.IsDeterministic)
    (hsim : IsProgressiveForwardSimulation O₁ O₂ F lt)
    {τ₁ : ωSequence (ProdAct ActP Act₁ C R)}
    (hτ₁ : Trace.inf τ₁ ∈ (syncProd P O₁).Traces)
    {σ₂ : List (ProdAct ActP Act₂ C R)}
    (hpref : (Trace.fin σ₂).IsPrefix (.inf (mapInf hO₁ hsim τ₁ hτ₁))) :
    let n := lemma3Index hO₁ hsim hτ₁ hpref
    let r := runFin hsim O₁.init O₂.init (τ₁.take n)
    mapInf hO₁ hsim τ₁ hτ₁ σ₂.length ∈ stepMap hsim r.2.1 (τ₁ n) r.2.2 := by
  set n := lemma3Index hO₁ hsim hτ₁ hpref
  set r := runFin hsim O₁.init O₂.init (τ₁.take n)
  obtain ⟨hnle, hnlt⟩ := lemma3Index_bounds hO₁ hsim hτ₁ hpref
  change (mapFin hsim (τ₁.take n)).length ≤ σ₂.length at hnle
  change σ₂.length < (mapFin hsim (τ₁.take (n + 1))).length at hnlt
  rw [mapInf_get_eq hO₁ hsim hτ₁ hnlt]
  have hsucc : mapFin hsim (τ₁.take (n + 1)) =
      mapFin hsim (τ₁.take n) ++ stepMap hsim r.2.1 (τ₁ n) r.2.2 := by
    rw [ωSequence.take_succ', mapFin_append_singleton]
  have hidx : σ₂.length - (mapFin hsim (τ₁.take n)).length <
      (stepMap hsim r.2.1 (τ₁ n) r.2.2).length := by
    have := congrArg List.length hsucc
    rw [List.length_append] at this
    omega
  have heq : (mapFin hsim (τ₁.take (n + 1)))[σ₂.length]'hnlt =
      (stepMap hsim r.2.1 (τ₁ n) r.2.2)[σ₂.length - (mapFin hsim (τ₁.take n)).length]'hidx := by
    have h1 : (mapFin hsim (τ₁.take n) ++ stepMap hsim r.2.1 (τ₁ n) r.2.2)[σ₂.length]'(by
        rwa [← hsucc]) =
        (stepMap hsim r.2.1 (τ₁ n) r.2.2)[σ₂.length - (mapFin hsim (τ₁.take n)).length]'hidx :=
      List.getElem_append_right hnle
    simpa [hsucc] using h1
  rw [heq]
  exact List.getElem_mem hidx

/-- If the next action `a = f(τ₁)[#σ₂]` is external (`a.toProg? = some e`), then `τ₁ n` has the
same `Γ_P`-projection `some e` (and if `a = .prog p`, then `τ₁ n = .prog p` and
`σ₂ = f(τ₁|_n)`). -/
private theorem step_action_of_next_external (hO₁ : O₁.IsDeterministic)
    (hsim : IsProgressiveForwardSimulation O₁ O₂ F lt)
    {τ₁ : ωSequence (ProdAct ActP Act₁ C R)}
    (hτ₁ : Trace.inf τ₁ ∈ (syncProd P O₁).Traces)
    {σ₂ : List (ProdAct ActP Act₂ C R)}
    (hpref : (Trace.fin σ₂).IsPrefix (.inf (mapInf hO₁ hsim τ₁ hτ₁)))
    {e : ProgAct ActP C R}
    (he : (mapInf hO₁ hsim τ₁ hτ₁ σ₂.length).toProg? = some e) :
    let n := lemma3Index hO₁ hsim hτ₁ hpref
    (τ₁ n).toProg? = some e ∧
    (∀ p : ActP, mapInf hO₁ hsim τ₁ hτ₁ σ₂.length = .prog p →
      τ₁ n = .prog p ∧ mapFin hsim (τ₁.take n) = σ₂) := by
  set n := lemma3Index hO₁ hsim hτ₁ hpref
  have htrInf := hτ₁
  rw [PointedLTS.mem_traces_inf_iff, syncProd_init] at htrInf
  obtain ⟨ss, hs0, hex⟩ := htrInf
  have hmk : (syncProd P O₁).toLTS.MTr (P.init, O₁.init) (τ₁.take n) (ss n) := by
    have h1 := hex.extract_mTr (Nat.zero_le n)
    rwa [hs0, ωSequence.extract_eq_take] at h1
  obtain ⟨hr1, _, hFn, _⟩ := mapFin_spec hO₁ hsim hmk
  have hreach : O₁.toLTS.MTr O₁.init ((τ₁.take n).filterMap ProdAct.toObj?) (ss n).2 :=
    ((syncProd_mTr_iff P O₁ (P.init, O₁.init) (ss n) (τ₁.take n)).mp hmk).2
  have hmem := next_action_mem_stepMap hO₁ hsim hτ₁ hpref
  change mapInf hO₁ hsim τ₁ hτ₁ σ₂.length ∈
      stepMap hsim (runFin hsim O₁.init O₂.init (τ₁.take n)).2.1 (τ₁ n)
        (runFin hsim O₁.init O₂.init (τ₁.take n)).2.2 at hmem
  rw [hr1] at hmem
  have hproj : (τ₁ n).toProg? = some e :=
    toProg?_eq_of_mem_stepMap hO₁ hsim hreach hFn (hex n) hmem he
  refine ⟨hproj, ?_⟩
  intro p hp
  have heP : e = .inl p := by
    rw [hp, ProdAct.toProg?_prog] at he
    exact (Option.some.inj he).symm
  have hτp : τ₁ n = .prog p := by
    rw [heP] at hproj
    cases hact : τ₁ n with
    | prog p' =>
      rw [hact, ProdAct.toProg?_prog] at hproj
      injection hproj with h1
      injection h1 with h2
      rw [h2]
    | obj o => rw [hact, ProdAct.toProg?_obj] at hproj; cases hproj
    | cr c => rw [hact, ProdAct.toProg?_cr] at hproj; injection hproj with h1; cases h1
  refine ⟨hτp, ?_⟩
  obtain ⟨hnle, hnlt⟩ := lemma3Index_bounds hO₁ hsim hτ₁ hpref
  change (mapFin hsim (τ₁.take n)).length ≤ σ₂.length at hnle
  change σ₂.length < (mapFin hsim (τ₁.take (n + 1))).length at hnlt
  have hsucc : mapFin hsim (τ₁.take (n + 1)) = mapFin hsim (τ₁.take n) ++ [.prog p] := by
    rw [ωSequence.take_succ', mapFin_append_singleton, hτp, stepMap_prog]
  have hlen : (mapFin hsim (τ₁.take n)).length = σ₂.length := by
    rw [hsucc, List.length_append, List.length_singleton] at hnlt
    omega
  have hpre : mapFin hsim (τ₁.take n) <+: σ₂ :=
    Trace.isPrefix_of_length_le_of_inf (mapFin_take_isPrefix_mapInf hO₁ hsim hτ₁ n) hpref hnle
  rcases hpre with ⟨r, hr⟩
  have hr0 : r = [] := List.eq_nil_of_length_eq_zero (by
    have := congrArg List.length hr
    rw [List.length_append] at this
    omega)
  simpa [hr0] using hr

/-- Witness-dependent specification of `S₂(σ₂)` (Definition 4, `main.tex:567-588`):
using the unique `n` of Lemma 3 for `τ₁` and `σ₂`, let `a = f(τ₁)[#σ₂]`; if `a ∈ Γ_P` return
`S₁(τ₁|_n)` (lifted along `Γ_P`), otherwise return `{a}`. -/
noncomputable def schedAtWitness (hO₁ : O₁.IsDeterministic)
    (hsim : IsProgressiveForwardSimulation O₁ O₂ F lt)
    (S₁ : Scheduler (ProdAct ActP Act₁ C R))
    (τ₁ : ωSequence (ProdAct ActP Act₁ C R))
    (hτ₁ : Trace.inf τ₁ ∈ schedTraces (syncProd P O₁) S₁)
    (σ₂ : List (ProdAct ActP Act₂ C R))
    (hpref : (Trace.fin σ₂).IsPrefix
      (.inf (mapInf hO₁ hsim τ₁ (mem_traces_of_mem_schedTraces hτ₁)))) :
    Set (ProdAct ActP Act₂ C R) :=
  let n := lemma3Index hO₁ hsim (mem_traces_of_mem_schedTraces hτ₁) hpref
  let a := mapInf hO₁ hsim τ₁ (mem_traces_of_mem_schedTraces hτ₁) σ₂.length
  if a.toProg?.isSome then
    liftExtSet (S₁ (τ₁.take n))
  else
    {a}

/-- Explicit characterization of `schedAtWitness` by whether `a = f(τ₁)[#σ₂]` is a program
action `.prog p` or not (`a ∈ C ∪ R ∪ Σ_O₂`). In the latter case `schedAtWitness = {a}`. -/
theorem schedAtWitness_eq_singleton_of_not_prog (hO₁ : O₁.IsDeterministic)
    (hsim : IsProgressiveForwardSimulation O₁ O₂ F lt)
    {S₁ : Scheduler (ProdAct ActP Act₁ C R)} (hS₁ : IsDeterministicScheduler S₁)
    {τ₁ : ωSequence (ProdAct ActP Act₁ C R)}
    (hτ₁ : Trace.inf τ₁ ∈ schedTraces (syncProd P O₁) S₁)
    {σ₂ : List (ProdAct ActP Act₂ C R)}
    (hpref : (Trace.fin σ₂).IsPrefix
      (.inf (mapInf hO₁ hsim τ₁ (mem_traces_of_mem_schedTraces hτ₁))))
    (hnot : ∀ p : ActP, mapInf hO₁ hsim τ₁ (mem_traces_of_mem_schedTraces hτ₁) σ₂.length ≠
      .prog p) :
    schedAtWitness hO₁ hsim S₁ τ₁ hτ₁ σ₂ hpref =
      {mapInf hO₁ hsim τ₁ (mem_traces_of_mem_schedTraces hτ₁) σ₂.length} := by
  have htr₁ := mem_traces_of_mem_schedTraces hτ₁
  have hc₁ := isConsistent_of_mem_schedTraces hτ₁
  set n := lemma3Index hO₁ hsim htr₁ hpref
  set a := mapInf hO₁ hsim τ₁ htr₁ σ₂.length
  unfold schedAtWitness
  change (if a.toProg?.isSome then liftExtSet (S₁ (τ₁.take n)) else {a}) = {a}
  cases ha : a with
  | prog p => exact absurd ha (hnot p)
  | obj o => simp
  | cr c =>
    have he : a.toProg? = some (.inr c) := by rw [ha, ProdAct.toProg?_cr]
    have hτ := (step_action_of_next_external hO₁ hsim htr₁ hpref he).1
    have hτc : τ₁ n = .cr c := by
      cases hact : τ₁ n with
      | prog p => rw [hact, ProdAct.toProg?_prog] at hτ; injection hτ with h; cases h
      | obj o => rw [hact, ProdAct.toProg?_obj] at hτ; cases hτ
      | cr c' =>
        rw [hact, ProdAct.toProg?_cr] at hτ
        injection hτ with h1
        injection h1 with h2
        rw [h2]
    have hsing : S₁ (τ₁.take n) = {.cr c} := by
      have hmem : τ₁ n ∈ S₁ (τ₁.take n) := (isConsistent_inf_iff S₁ τ₁).mp hc₁ n
      rw [hτc] at hmem
      exact hS₁.eq_singleton_of_not_prog hmem (fun p h ↦ by cases h)
    simp [hsing, liftExtSet_singleton_cr]

/-- Theorem (Well-definedness of `S₂`, `main.tex:592-617`): `schedAtWitness` does not depend on
the choice of infinite trace `τ₁ ∈ T(P × O₁, S₁)` having `σ₂ ⊑ f(τ₁)`. -/
theorem constructedScheduler_wellDefined (hO₁ : O₁.IsDeterministic)
    (hsim : IsProgressiveForwardSimulation O₁ O₂ F lt)
    {S₁ : Scheduler (ProdAct ActP Act₁ C R)} (hS₁ : IsDeterministicScheduler S₁)
    {τ₁ τ₁' : ωSequence (ProdAct ActP Act₁ C R)}
    (hτ₁ : Trace.inf τ₁ ∈ schedTraces (syncProd P O₁) S₁)
    (hτ₁' : Trace.inf τ₁' ∈ schedTraces (syncProd P O₁) S₁)
    {σ₂ : List (ProdAct ActP Act₂ C R)}
    (hp₁ : (Trace.fin σ₂).IsPrefix (.inf (mapInf hO₁ hsim τ₁ (mem_traces_of_mem_schedTraces hτ₁))))
    (hp₂ : (Trace.fin σ₂).IsPrefix
      (.inf (mapInf hO₁ hsim τ₁' (mem_traces_of_mem_schedTraces hτ₁')))) :
    schedAtWitness hO₁ hsim S₁ τ₁ hτ₁ σ₂ hp₁ =
      schedAtWitness hO₁ hsim S₁ τ₁' hτ₁' σ₂ hp₂ := by
  have htr₁ := mem_traces_of_mem_schedTraces hτ₁
  have htr₁' := mem_traces_of_mem_schedTraces hτ₁'
  have hc₁ := isConsistent_of_mem_schedTraces hτ₁
  have hc₁' := isConsistent_of_mem_schedTraces hτ₁'
  set n := lemma3Index hO₁ hsim htr₁ hp₁
  obtain ⟨hnle, hnlt⟩ := lemma3Index_bounds hO₁ hsim htr₁ hp₁
  change (mapFin hsim (τ₁.take n)).length ≤ σ₂.length at hnle
  change σ₂.length < (mapFin hsim (τ₁.take (n + 1))).length at hnlt
  obtain ⟨htake, hstrict⟩ :=
    lemma4_at_lemma3_index hO₁ hsim hS₁ hτ₁ hτ₁' hp₁ hp₂ hnle hnlt
  have hsame_next_step : τ₁ n = τ₁' n →
      schedAtWitness hO₁ hsim S₁ τ₁ hτ₁ σ₂ hp₁ =
        schedAtWitness hO₁ hsim S₁ τ₁' hτ₁' σ₂ hp₂ := by
    intro hact
    have htake1 : τ₁.take (n + 1) = τ₁'.take (n + 1) := by
      rw [ωSequence.take_succ', ωSequence.take_succ', htake, hact]
    have hn' : n = lemma3Index hO₁ hsim htr₁' hp₂ :=
      eq_lemma3Index_of_bounds hO₁ hsim htr₁' hp₂ (by rwa [← htake]) (by rwa [← htake1])
    have haEq : mapInf hO₁ hsim τ₁ htr₁ σ₂.length = mapInf hO₁ hsim τ₁' htr₁' σ₂.length := by
      have hnlt' : σ₂.length < (mapFin hsim (τ₁'.take (n + 1))).length := by
        rwa [← htake1]
      rw [mapInf_get_eq hO₁ hsim htr₁ hnlt, mapInf_get_eq hO₁ hsim htr₁' hnlt']
      congr 1
      rw [htake1]
    unfold schedAtWitness
    change (if (mapInf hO₁ hsim τ₁ htr₁ σ₂.length).toProg?.isSome then
        liftExtSet (S₁ (τ₁.take n)) else {mapInf hO₁ hsim τ₁ htr₁ σ₂.length}) =
      (if (mapInf hO₁ hsim τ₁' htr₁' σ₂.length).toProg?.isSome then
        liftExtSet (S₁ (τ₁'.take (lemma3Index hO₁ hsim htr₁' hp₂)))
      else {mapInf hO₁ hsim τ₁' htr₁' σ₂.length})
    rw [← hn', ← htake, haEq]
  rcases Nat.eq_or_lt_of_le hnle with hEqLen | hLtLen
  · rcases hS₁.cases (τ₁.take n) with hprog | ⟨x, hx⟩
    · have ha₁ : τ₁ n ∈ S₁ (τ₁.take n) := (isConsistent_inf_iff S₁ τ₁).mp hc₁ n
      have ha₂ : τ₁' n ∈ S₁ (τ₁.take n) := by
        rw [htake]
        exact (isConsistent_inf_iff S₁ τ₁').mp hc₁' n
      obtain ⟨p₁, hp1⟩ := hprog (τ₁ n) ha₁
      obtain ⟨p₂, hp2⟩ := hprog (τ₁' n) ha₂
      have hsucc₁ : mapFin hsim (τ₁.take (n + 1)) = mapFin hsim (τ₁.take n) ++ [.prog p₁] := by
        rw [ωSequence.take_succ', mapFin_append_singleton, hp1, stepMap_prog]
      have hsucc₂ : mapFin hsim (τ₁'.take (n + 1)) = mapFin hsim (τ₁.take n) ++ [.prog p₂] := by
        rw [ωSequence.take_succ', mapFin_append_singleton, ← htake, hp2, stepMap_prog]
      have hnlt' : σ₂.length < (mapFin hsim (τ₁'.take (n + 1))).length := by
        rw [hsucc₂, List.length_append, List.length_singleton, hEqLen]
        exact Nat.lt_succ_self _
      have hn' : n = lemma3Index hO₁ hsim htr₁' hp₂ :=
        eq_lemma3Index_of_bounds hO₁ hsim htr₁' hp₂ (by rw [← htake, hEqLen]) hnlt'
      have ha1 : mapInf hO₁ hsim τ₁ htr₁ σ₂.length = .prog p₁ := by
        rw [mapInf_get_eq hO₁ hsim htr₁ hnlt]
        have hget : (mapFin hsim (τ₁.take n) ++ [ProdAct.prog p₁])[σ₂.length]'(by
            rwa [← hsucc₁]) = ProdAct.prog p₁ := by
          rw [List.getElem_append_right (Nat.le_of_eq hEqLen)]
          simp [hEqLen]
        simpa [hsucc₁] using hget
      have ha2 : mapInf hO₁ hsim τ₁' htr₁' σ₂.length = .prog p₂ := by
        rw [mapInf_get_eq hO₁ hsim htr₁' hnlt']
        have hget : (mapFin hsim (τ₁.take n) ++ [ProdAct.prog p₂])[σ₂.length]'(by
            rwa [← hsucc₂]) = ProdAct.prog p₂ := by
          rw [List.getElem_append_right (Nat.le_of_eq hEqLen)]
          simp [hEqLen]
        simpa [hsucc₂] using hget
      unfold schedAtWitness
      change (if (mapInf hO₁ hsim τ₁ htr₁ σ₂.length).toProg?.isSome then
          liftExtSet (S₁ (τ₁.take n)) else {mapInf hO₁ hsim τ₁ htr₁ σ₂.length}) =
        (if (mapInf hO₁ hsim τ₁' htr₁' σ₂.length).toProg?.isSome then
          liftExtSet (S₁ (τ₁'.take (lemma3Index hO₁ hsim htr₁' hp₂)))
        else {mapInf hO₁ hsim τ₁' htr₁' σ₂.length})
      rw [ha1, ha2, ← hn', ← htake]
      simp [ProdAct.toProg?_prog]
    · have ha₁ : τ₁ n ∈ S₁ (τ₁.take n) := (isConsistent_inf_iff S₁ τ₁).mp hc₁ n
      have ha₂ : τ₁' n ∈ S₁ (τ₁.take n) := by
        rw [htake]
        exact (isConsistent_inf_iff S₁ τ₁').mp hc₁' n
      rw [hx, Set.mem_singleton_iff] at ha₁ ha₂
      exact hsame_next_step (ha₁.trans ha₂.symm)
  · exact hsame_next_step (hstrict hLtLen)

/-- The constructed scheduler `S₂` on `P × O₂` (Definition 4, `main.tex:567-588`). -/
noncomputable def constructedScheduler (hO₁ : O₁.IsDeterministic)
    (hsim : IsProgressiveForwardSimulation O₁ O₂ F lt)
    (S₁ : Scheduler (ProdAct ActP Act₁ C R)) :
    Scheduler (ProdAct ActP Act₂ C R) := by
  classical
  exact fun σ₂ ↦
    if h : ∃ (τ₁ : ωSequence (ProdAct ActP Act₁ C R))
        (hτ₁ : Trace.inf τ₁ ∈ schedTraces (syncProd P O₁) S₁),
        (Trace.fin σ₂).IsPrefix (.inf (mapInf hO₁ hsim τ₁ (mem_traces_of_mem_schedTraces hτ₁)))
    then
      schedAtWitness hO₁ hsim S₁ h.choose h.choose_spec.choose σ₂ h.choose_spec.choose_spec
    else
      ∅

/-- For any witness `τ₁ ∈ T(P × O₁, S₁)` with `σ₂ ⊑ f(τ₁)`, `S₂(σ₂)` equals
`schedAtWitness ... τ₁`. -/
theorem constructedScheduler_eq_schedAtWitness (hO₁ : O₁.IsDeterministic)
    (hsim : IsProgressiveForwardSimulation O₁ O₂ F lt)
    {S₁ : Scheduler (ProdAct ActP Act₁ C R)} (hS₁ : IsDeterministicScheduler S₁)
    {τ₁ : ωSequence (ProdAct ActP Act₁ C R)}
    (hτ₁ : Trace.inf τ₁ ∈ schedTraces (syncProd P O₁) S₁)
    {σ₂ : List (ProdAct ActP Act₂ C R)}
    (hpref : (Trace.fin σ₂).IsPrefix
      (.inf (mapInf hO₁ hsim τ₁ (mem_traces_of_mem_schedTraces hτ₁)))) :
    constructedScheduler (P := P) hO₁ hsim S₁ σ₂ =
      schedAtWitness hO₁ hsim S₁ τ₁ hτ₁ σ₂ hpref := by
  classical
  have hex : ∃ (τ₁ : ωSequence (ProdAct ActP Act₁ C R))
      (hτ₁ : Trace.inf τ₁ ∈ schedTraces (syncProd P O₁) S₁),
      (Trace.fin σ₂).IsPrefix (.inf (mapInf hO₁ hsim τ₁ (mem_traces_of_mem_schedTraces hτ₁))) :=
    ⟨τ₁, hτ₁, hpref⟩
  unfold constructedScheduler
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  exact constructedScheduler_wellDefined hO₁ hsim hS₁ hex.choose_spec.choose hτ₁
    hex.choose_spec.choose_spec hpref

/-- `constructedScheduler` is a deterministic scheduler for `P × O₂`. -/
theorem constructedScheduler_isDeterministic (hO₁ : O₁.IsDeterministic)
    (hsim : IsProgressiveForwardSimulation O₁ O₂ F lt)
    {S₁ : Scheduler (ProdAct ActP Act₁ C R)} (hS₁ : IsDeterministicScheduler S₁) :
    IsDeterministicScheduler (constructedScheduler (P := P) hO₁ hsim S₁) := by
  classical
  rw [isDeterministicScheduler_iff]
  intro σ₂
  by_cases hex : ∃ (τ₁ : ωSequence (ProdAct ActP Act₁ C R))
      (hτ₁ : Trace.inf τ₁ ∈ schedTraces (syncProd P O₁) S₁),
      (Trace.fin σ₂).IsPrefix (.inf (mapInf hO₁ hsim τ₁ (mem_traces_of_mem_schedTraces hτ₁)))
  · obtain ⟨τ₁, hτ₁, hpref⟩ := hex
    rw [constructedScheduler_eq_schedAtWitness hO₁ hsim hS₁ hτ₁ hpref]
    have htr₁ := mem_traces_of_mem_schedTraces hτ₁
    set a := mapInf hO₁ hsim τ₁ htr₁ σ₂.length
    by_cases hprogA : ∃ p : ActP, a = .prog p
    · obtain ⟨p, hp⟩ := hprogA
      set n := lemma3Index hO₁ hsim htr₁ hpref
      have he : a.toProg? = some (.inl p) := by rw [hp, ProdAct.toProg?_prog]
      have hτp : τ₁ n = .prog p :=
        (step_action_of_next_external hO₁ hsim htr₁ hpref he).2 p hp |>.1
      have hsw : schedAtWitness hO₁ hsim S₁ τ₁ hτ₁ σ₂ hpref = liftExtSet (S₁ (τ₁.take n)) := by
        unfold schedAtWitness
        change (if a.toProg?.isSome then liftExtSet (S₁ (τ₁.take n)) else {a}) = _
        rw [hp, ProdAct.toProg?_prog]
        rfl
      rw [hsw]
      rcases hS₁.cases (τ₁.take n) with hsub | ⟨x, hx⟩
      · left
        exact liftExtSet_subset_prog hsub
      · right
        have hmem : τ₁ n ∈ S₁ (τ₁.take n) :=
          (isConsistent_inf_iff S₁ τ₁).mp (isConsistent_of_mem_schedTraces hτ₁) n
        rw [hτp, hx, Set.mem_singleton_iff] at hmem
        subst hmem
        exact ⟨.prog p, by rw [hx, liftExtSet_singleton_prog]⟩
    · push Not at hprogA
      right
      exact ⟨a, schedAtWitness_eq_singleton_of_not_prog hO₁ hsim hS₁ hτ₁ hpref hprogA⟩
  · left
    unfold constructedScheduler
    rw [dite_eq_right_of_eq_false (eq_false hex)]
    intro a ha
    cases ha

/-- Every action scheduled by `S₂(σ₂)` on a prefix `σ₂ ⊑ f(τ₁)` is enabled at the reached state
`state(σ₂)` of `P × O₂`, and `S₂(σ₂)` is nonempty. -/
theorem constructedScheduler_nonempty_and_enabled (hP : P.IsDeterministic)
    (hO₁ : O₁.IsDeterministic) (hO₂ : O₂.IsDeterministic)
    (hsim : IsProgressiveForwardSimulation O₁ O₂ F lt)
    {S₁ : Scheduler (ProdAct ActP Act₁ C R)} (hS₁ : IsDeterministicScheduler S₁)
    (hAdm₁ : IsAdmitted (syncProd P O₁) S₁)
    {τ₁ : ωSequence (ProdAct ActP Act₁ C R)}
    (hτ₁ : Trace.inf τ₁ ∈ schedTraces (syncProd P O₁) S₁)
    {σ₂ : List (ProdAct ActP Act₂ C R)} {s₂ : QP × Q₂}
    (hm₂ : (syncProd P O₂).toLTS.MTr (syncProd P O₂).init σ₂ s₂)
    (hpref : (Trace.fin σ₂).IsPrefix
      (.inf (mapInf hO₁ hsim τ₁ (mem_traces_of_mem_schedTraces hτ₁)))) :
    (constructedScheduler (P := P) hO₁ hsim S₁ σ₂).Nonempty ∧
    ∀ b ∈ constructedScheduler (P := P) hO₁ hsim S₁ σ₂,
      (syncProd P O₂).toLTS.HasOutLabel s₂ b := by
  have htr₁ := mem_traces_of_mem_schedTraces hτ₁
  have hc₁ := isConsistent_of_mem_schedTraces hτ₁
  rw [constructedScheduler_eq_schedAtWitness hO₁ hsim hS₁ hτ₁ hpref]
  set a := mapInf hO₁ hsim τ₁ htr₁ σ₂.length
  set n := lemma3Index hO₁ hsim htr₁ hpref
  have ha_enabled : (syncProd P O₂).toLTS.HasOutLabel s₂ a := by
    have hinf₂ := mapInf_mem_traces hP hO₁ hO₂ hsim htr₁
    have hfin₂ : Trace.fin (σ₂ ++ [a]) ∈ (syncProd P O₂).Traces := by
      apply PointedLTS.mem_traces_of_isPrefix hinf₂
      rw [Trace.isPrefix_fin_inf_append_iff]
      exact ⟨hpref, rfl⟩
    rw [PointedLTS.mem_traces_fin_iff] at hfin₂
    obtain ⟨s₂', hmtr'⟩ := hfin₂
    obtain ⟨smid, hmid, hstep⟩ := hmtr'.split
    have heq : smid = s₂ :=
      (PointedLTS.isDeterministic_iff _).mp (syncProd_isDeterministic hP hO₂) σ₂ smid s₂ hmid hm₂
    rw [heq] at hstep
    exact ⟨s₂', Cslib.LTS.MTr.single_invert _ _ _ _ hstep⟩
  by_cases hprogA : ∃ p : ActP, a = .prog p
  · obtain ⟨p, hp⟩ := hprogA
    have he : a.toProg? = some (.inl p) := by rw [hp, ProdAct.toProg?_prog]
    obtain ⟨hτp, hσ₂Eq⟩ := (step_action_of_next_external hO₁ hsim htr₁ hpref he).2 p hp
    have hsw : schedAtWitness hO₁ hsim S₁ τ₁ hτ₁ σ₂ hpref = liftExtSet (S₁ (τ₁.take n)) := by
      unfold schedAtWitness
      change (if a.toProg?.isSome then liftExtSet (S₁ (τ₁.take n)) else {a}) = _
      rw [hp, ProdAct.toProg?_prog]
      rfl
    rw [hsw]
    have hmem₁ : ProdAct.prog p ∈ S₁ (τ₁.take n) := by
      rw [← hτp]
      exact (isConsistent_inf_iff S₁ τ₁).mp hc₁ n
    have hsubP : ∀ x ∈ S₁ (τ₁.take n), ∃ p' : ActP, x = .prog p' := by
      rcases hS₁.cases (τ₁.take n) with hsub | ⟨x, hx⟩
      · exact hsub
      · intro y hy
        rw [hx, Set.mem_singleton_iff] at hy hmem₁
        exact ⟨p, hy.trans hmem₁.symm⟩
    refine ⟨⟨.prog p, (mem_liftExtSet_prog _ p).mpr hmem₁⟩, ?_⟩
    intro b hb
    obtain ⟨p', rfl⟩ := liftExtSet_subset_prog hsubP b hb
    have hp' : ProdAct.prog p' ∈ S₁ (τ₁.take n) := (mem_liftExtSet_prog _ p').mp hb
    have hfin₁ : Trace.fin (τ₁.take n) ∈ schedTraces (syncProd P O₁) S₁ :=
      mem_schedTraces_of_isPrefix hτ₁ (by simp)
    have htr_fin₁ := mem_traces_of_mem_schedTraces hfin₁
    rw [PointedLTS.mem_traces_fin_iff, syncProd_init] at htr_fin₁
    obtain ⟨⟨ps₁, cs₁⟩, hm₁⟩ := htr_fin₁
    have hm₁' : (syncProd P O₁).toLTS.MTr (syncProd P O₁).init (τ₁.take n) (ps₁, cs₁) := by
      rwa [syncProd_init]
    have hout₁ := ((isAdmitted_iff _ _).mp hAdm₁ (τ₁.take n) (ps₁, cs₁) hm₁'
      (isConsistent_of_mem_schedTraces hfin₁)).2 (.prog p') hp'
    obtain ⟨⟨ps₁', cs₁'⟩, htrP1⟩ := hout₁
    rw [syncProd_tr_prog] at htrP1
    have hm₂_from_f : (syncProd P O₂).toLTS.MTr (syncProd P O₂).init σ₂
        (ps₁, (runFin hsim O₁.init O₂.init (τ₁.take n)).2.2) := by
      rw [syncProd_init, ← hσ₂Eq]
      exact (mapFin_spec hO₁ hsim hm₁).2.1
    have hs₂Eq : s₂ = (ps₁, (runFin hsim O₁.init O₂.init (τ₁.take n)).2.2) :=
      (PointedLTS.isDeterministic_iff _).mp (syncProd_isDeterministic hP hO₂)
        σ₂ s₂ _ hm₂ hm₂_from_f
    rw [hs₂Eq]
    exact ⟨(ps₁', (runFin hsim O₁.init O₂.init (τ₁.take n)).2.2),
      (syncProd_tr_prog ..).mpr ⟨htrP1.1, rfl⟩⟩
  · push Not at hprogA
    rw [schedAtWitness_eq_singleton_of_not_prog hO₁ hsim hS₁ hτ₁ hpref hprogA]
    refine ⟨⟨a, Set.mem_singleton a⟩, ?_⟩
    intro b hb
    rw [Set.mem_singleton_iff] at hb
    rwa [hb]

/-- Lemma 5 (`lemma5`, `main.tex:624-632`): given `σ₂ ∈ T(P × O₂, S₂)` with `σ₂ ⊑ f(τ₁)` for
some infinite `τ₁ ∈ T(P × O₁, S₁)`, both `σ₂ · a₂ ∈ T(P × O₂, S₂)` and `a₂ ∈ S₂(σ₂)` are
equivalent to the existence of an infinite `τ₁' ∈ T(P × O₁, S₁)` with `σ₂ · a₂ ⊑ f(τ₁')`. -/
theorem lemma5 (hP : P.IsDeterministic)
    (hO₁ : O₁.IsDeterministic) (hO₂ : O₂.IsDeterministic)
    (hsim : IsProgressiveForwardSimulation O₁ O₂ F lt)
    {S₁ : Scheduler (ProdAct ActP Act₁ C R)} (hS₁ : IsDeterministicScheduler S₁)
    (hAdm₁ : IsAdmitted (syncProd P O₁) S₁)
    {σ₂ : List (ProdAct ActP Act₂ C R)}
    (hσ₂ : Trace.fin σ₂ ∈ schedTraces (syncProd P O₂) (constructedScheduler (P := P) hO₁ hsim S₁))
    {τ₁ : ωSequence (ProdAct ActP Act₁ C R)}
    (hτ₁ : Trace.inf τ₁ ∈ schedTraces (syncProd P O₁) S₁)
    (hpref : (Trace.fin σ₂).IsPrefix
      (.inf (mapInf hO₁ hsim τ₁ (mem_traces_of_mem_schedTraces hτ₁))))
    (a₂ : ProdAct ActP Act₂ C R) :
    (Trace.fin (σ₂ ++ [a₂]) ∈
        schedTraces (syncProd P O₂) (constructedScheduler (P := P) hO₁ hsim S₁) ↔
      a₂ ∈ constructedScheduler (P := P) hO₁ hsim S₁ σ₂) ∧
    (a₂ ∈ constructedScheduler (P := P) hO₁ hsim S₁ σ₂ ↔
      ∃ (τ₁' : ωSequence (ProdAct ActP Act₁ C R))
        (hτ₁' : Trace.inf τ₁' ∈ schedTraces (syncProd P O₁) S₁),
        (Trace.fin (σ₂ ++ [a₂])).IsPrefix
          (.inf (mapInf hO₁ hsim τ₁' (mem_traces_of_mem_schedTraces hτ₁')))) := by
  set S₂ := constructedScheduler (P := P) hO₁ hsim S₁
  have htr₁ := mem_traces_of_mem_schedTraces hτ₁
  have hc₁ := isConsistent_of_mem_schedTraces hτ₁
  have htr₂ := mem_traces_of_mem_schedTraces hσ₂
  have hc₂ := isConsistent_of_mem_schedTraces hσ₂
  rw [PointedLTS.mem_traces_fin_iff] at htr₂
  obtain ⟨s₂, hm₂⟩ := htr₂
  have hfirst : Trace.fin (σ₂ ++ [a₂]) ∈ schedTraces (syncProd P O₂) S₂ ↔ a₂ ∈ S₂ σ₂ := by
    constructor
    · intro h
      exact ((isConsistent_fin_append_singleton S₂ σ₂ a₂).mp
        (isConsistent_of_mem_schedTraces h)).2
    · intro ha₂
      have hout := (constructedScheduler_nonempty_and_enabled hP hO₁ hO₂ hsim hS₁ hAdm₁ hτ₁
        hm₂ hpref).2 a₂ ha₂
      obtain ⟨s₂', htr⟩ := hout
      exact mem_schedTraces_mk ((PointedLTS.mem_traces_fin_iff ..).mpr ⟨s₂', hm₂.stepR _ htr⟩)
        ((isConsistent_fin_append_singleton S₂ σ₂ a₂).mpr ⟨hc₂, ha₂⟩)
  refine ⟨hfirst, ?_⟩
  change a₂ ∈ constructedScheduler (P := P) hO₁ hsim S₁ σ₂ ↔ _
  rw [constructedScheduler_eq_schedAtWitness hO₁ hsim hS₁ hτ₁ hpref]
  set n := lemma3Index hO₁ hsim htr₁ hpref
  set a := mapInf hO₁ hsim τ₁ htr₁ σ₂.length
  obtain ⟨hnle, hnlt⟩ := lemma3Index_bounds hO₁ hsim htr₁ hpref
  change (mapFin hsim (τ₁.take n)).length ≤ σ₂.length at hnle
  change σ₂.length < (mapFin hsim (τ₁.take (n + 1))).length at hnlt
  by_cases hprogA : ∃ p : ActP, a = .prog p
  · obtain ⟨p, hp⟩ := hprogA
    have he : a.toProg? = some (.inl p) := by rw [hp, ProdAct.toProg?_prog]
    obtain ⟨hτp, hσ₂Eq⟩ := (step_action_of_next_external hO₁ hsim htr₁ hpref he).2 p hp
    have hsw : schedAtWitness hO₁ hsim S₁ τ₁ hτ₁ σ₂ hpref = liftExtSet (S₁ (τ₁.take n)) := by
      unfold schedAtWitness
      change (if a.toProg?.isSome then liftExtSet (S₁ (τ₁.take n)) else {a}) = _
      rw [hp, ProdAct.toProg?_prog]
      rfl
    rw [hsw]
    have hmem₁ : ProdAct.prog p ∈ S₁ (τ₁.take n) := by
      rw [← hτp]
      exact (isConsistent_inf_iff S₁ τ₁).mp hc₁ n
    have hsubP : ∀ x ∈ S₁ (τ₁.take n), ∃ p' : ActP, x = .prog p' := by
      rcases hS₁.cases (τ₁.take n) with hsub | ⟨x, hx⟩
      · exact hsub
      · intro y hy
        rw [hx, Set.mem_singleton_iff] at hy hmem₁
        exact ⟨p, hy.trans hmem₁.symm⟩
    constructor
    · intro ha₂
      obtain ⟨p₂, rfl⟩ := liftExtSet_subset_prog hsubP a₂ ha₂
      have hp₂ : ProdAct.prog p₂ ∈ S₁ (τ₁.take n) := (mem_liftExtSet_prog _ p₂).mp ha₂
      have hfin₁ : Trace.fin (τ₁.take n) ∈ schedTraces (syncProd P O₁) S₁ :=
        mem_schedTraces_of_isPrefix hτ₁ (by simp)
      have htr_fin₁ := mem_traces_of_mem_schedTraces hfin₁
      rw [PointedLTS.mem_traces_fin_iff] at htr_fin₁
      obtain ⟨s₁, hm₁⟩ := htr_fin₁
      obtain ⟨s₁', htr₁'⟩ := ((isAdmitted_iff _ _).mp hAdm₁ (τ₁.take n) s₁ hm₁
        (isConsistent_of_mem_schedTraces hfin₁)).2 (.prog p₂) hp₂
      have hfin₁' : Trace.fin (τ₁.take n ++ [.prog p₂]) ∈ schedTraces (syncProd P O₁) S₁ :=
        mem_schedTraces_mk ((PointedLTS.mem_traces_fin_iff ..).mpr ⟨s₁', hm₁.stepR _ htr₁'⟩)
          ((isConsistent_fin_append_singleton S₁ _ _).mpr
            ⟨isConsistent_of_mem_schedTraces hfin₁, hp₂⟩)
      obtain ⟨τ₁', hτ₁', hpre₁'⟩ := exists_inf_extends_fin hAdm₁ hfin₁'
      refine ⟨τ₁', hτ₁', ?_⟩
      have htake' : τ₁'.take (n + 1) = τ₁.take n ++ [.prog p₂] := by
        rw [Trace.isPrefix_fin_inf] at hpre₁'
        simpa [List.length_append, ωSequence.length_take] using hpre₁'
      have hmap' : mapFin hsim (τ₁'.take (n + 1)) = σ₂ ++ [.prog p₂] := by
        rw [htake', mapFin_append_singleton, stepMap_prog, hσ₂Eq]
      rw [← hmap']
      exact mapFin_take_isPrefix_mapInf hO₁ hsim (mem_traces_of_mem_schedTraces hτ₁') (n + 1)
    · rintro ⟨τ₁', hτ₁', hpre'⟩
      have htr₁' := mem_traces_of_mem_schedTraces hτ₁'
      have hp₂ : (Trace.fin σ₂).IsPrefix (.inf (mapInf hO₁ hsim τ₁' htr₁')) :=
        (Trace.isPrefix_fin_inf_append_iff.mp hpre').1
      have htake : τ₁.take n = τ₁'.take n :=
        (lemma4_at_lemma3_index hO₁ hsim hS₁ hτ₁ hτ₁' hpref hp₂ hnle hnlt).1
      have hact' : τ₁' n ∈ S₁ (τ₁.take n) := by
        rw [htake]
        exact (isConsistent_inf_iff S₁ τ₁').mp (isConsistent_of_mem_schedTraces hτ₁') n
      obtain ⟨p', hp'⟩ := hsubP (τ₁' n) hact'
      have hmap' : mapFin hsim (τ₁'.take (n + 1)) = σ₂ ++ [.prog p'] := by
        rw [ωSequence.take_succ', mapFin_append_singleton, ← htake, hp', stepMap_prog, hσ₂Eq]
      have hidx : σ₂.length < (mapFin hsim (τ₁'.take (n + 1))).length := by
        rw [hmap', List.length_append, List.length_singleton]
        exact Nat.lt_succ_self _
      have hg1 : mapInf hO₁ hsim τ₁' htr₁' σ₂.length = .prog p' := by
        rw [mapInf_get_eq hO₁ hsim htr₁' hidx]
        simp [hmap']
      have hg2 : mapInf hO₁ hsim τ₁' htr₁' σ₂.length = a₂ :=
        (Trace.isPrefix_fin_inf_append_iff.mp hpre').2
      rw [← hg2, hg1, mem_liftExtSet_prog]
      rwa [← hp']
  · push Not at hprogA
    rw [schedAtWitness_eq_singleton_of_not_prog hO₁ hsim hS₁ hτ₁ hpref hprogA]
    constructor
    · intro ha₂
      rw [Set.mem_singleton_iff] at ha₂
      subst ha₂
      refine ⟨τ₁, hτ₁, ?_⟩
      rw [Trace.isPrefix_fin_inf_append_iff]
      exact ⟨hpref, rfl⟩
    · rintro ⟨τ₁', hτ₁', hpre'⟩
      have htr₁' := mem_traces_of_mem_schedTraces hτ₁'
      have hp₂ : (Trace.fin σ₂).IsPrefix (.inf (mapInf hO₁ hsim τ₁' htr₁')) :=
        (Trace.isPrefix_fin_inf_append_iff.mp hpre').1
      have htake : τ₁.take n = τ₁'.take n :=
        (lemma4_at_lemma3_index hO₁ hsim hS₁ hτ₁ hτ₁' hpref hp₂ hnle hnlt).1
      have hτnot_prog : ∀ p : ActP, τ₁ n ≠ .prog p := by
        intro p hp
        have hsucc : mapFin hsim (τ₁.take (n + 1)) = mapFin hsim (τ₁.take n) ++ [.prog p] := by
          rw [ωSequence.take_succ', mapFin_append_singleton, hp, stepMap_prog]
        have hlen : (mapFin hsim (τ₁.take n)).length = σ₂.length := by
          rw [hsucc, List.length_append, List.length_singleton] at hnlt
          omega
        have ha_eq : a = .prog p := by
          change mapInf hO₁ hsim τ₁ htr₁ σ₂.length = .prog p
          rw [mapInf_get_eq hO₁ hsim htr₁ hnlt]
          simp [hsucc, hlen]
        exact hprogA p ha_eq
      have hsing : S₁ (τ₁.take n) = {τ₁ n} :=
        hS₁.eq_singleton_of_not_prog ((isConsistent_inf_iff S₁ τ₁).mp hc₁ n) hτnot_prog
      have hact' : τ₁' n ∈ S₁ (τ₁.take n) := by
        rw [htake]
        exact (isConsistent_inf_iff S₁ τ₁').mp (isConsistent_of_mem_schedTraces hτ₁') n
      rw [hsing, Set.mem_singleton_iff] at hact'
      have htake1 : τ₁.take (n + 1) = τ₁'.take (n + 1) := by
        rw [ωSequence.take_succ', ωSequence.take_succ', htake, hact'.symm]
      have hg2 : mapInf hO₁ hsim τ₁' htr₁' σ₂.length = a₂ :=
        (Trace.isPrefix_fin_inf_append_iff.mp hpre').2
      have haEq : mapInf hO₁ hsim τ₁' htr₁' σ₂.length = a := by
        change mapInf hO₁ hsim τ₁' htr₁' σ₂.length = mapInf hO₁ hsim τ₁ htr₁ σ₂.length
        rw [mapInf_get_eq hO₁ hsim htr₁ hnlt,
          mapInf_get_eq hO₁ hsim htr₁' (by rwa [← htake1])]
        simp [htake1]
      rw [Set.mem_singleton_iff, ← hg2, haEq]

/-- Theorem 1 (`theorem1`, finite traces): a finite trace `σ₂` belongs to `T(P × O₂, S₂)` iff
`σ₂ ⊑ f(τ₁)` for some infinite trace `τ₁ ∈ T(P × O₁, S₁)`. -/
theorem theorem1_fin (hP : P.IsDeterministic)
    (hO₁ : O₁.IsDeterministic) (hO₂ : O₂.IsDeterministic)
    (hsim : IsProgressiveForwardSimulation O₁ O₂ F lt)
    {S₁ : Scheduler (ProdAct ActP Act₁ C R)} (hS₁ : IsDeterministicScheduler S₁)
    (hAdm₁ : IsAdmitted (syncProd P O₁) S₁)
    (σ₂ : List (ProdAct ActP Act₂ C R)) :
    Trace.fin σ₂ ∈ schedTraces (syncProd P O₂) (constructedScheduler (P := P) hO₁ hsim S₁) ↔
      ∃ (τ₁ : ωSequence (ProdAct ActP Act₁ C R))
        (hτ₁ : Trace.inf τ₁ ∈ schedTraces (syncProd P O₁) S₁),
        (Trace.fin σ₂).IsPrefix
          (.inf (mapInf hO₁ hsim τ₁ (mem_traces_of_mem_schedTraces hτ₁))) := by
  set S₂ := constructedScheduler (P := P) hO₁ hsim S₁
  suffices hlen : ∀ k : ℕ, ∀ σ : List (ProdAct ActP Act₂ C R), σ.length = k →
      (Trace.fin σ ∈ schedTraces (syncProd P O₂) S₂ ↔
        ∃ (τ₁ : ωSequence (ProdAct ActP Act₁ C R))
          (hτ₁ : Trace.inf τ₁ ∈ schedTraces (syncProd P O₁) S₁),
          (Trace.fin σ).IsPrefix
            (.inf (mapInf hO₁ hsim τ₁ (mem_traces_of_mem_schedTraces hτ₁)))) by
    exact hlen σ₂.length σ₂ rfl
  intro k
  induction k with
  | zero =>
    intro σ hσlen
    have hnil : σ = [] := List.eq_nil_of_length_eq_zero hσlen
    subst hnil
    constructor
    · intro _
      have hfin0 : Trace.fin ([] : List (ProdAct ActP Act₁ C R)) ∈
          schedTraces (syncProd P O₁) S₁ :=
        mem_schedTraces_mk (PointedLTS.nil_mem_traces _) (isConsistent_nil _)
      obtain ⟨τ₁, hτ₁, _⟩ := exists_inf_extends_fin hAdm₁ hfin0
      exact ⟨τ₁, hτ₁, by simp⟩
    · intro _
      exact mem_schedTraces_mk (PointedLTS.nil_mem_traces _) (isConsistent_nil _)
  | succ k ih =>
    intro σ hσlen
    have hne : σ ≠ [] := by
      intro hnil
      simp [hnil] at hσlen
    have hsplit : σ.dropLast ++ [σ.getLast hne] = σ := List.dropLast_append_getLast hne
    set σ₀ := σ.dropLast
    set a₂ := σ.getLast hne
    have hσ₀len : σ₀.length = k := by
      have := congrArg List.length hsplit
      rw [List.length_append, List.length_singleton, hσlen] at this
      omega
    rw [← hsplit]
    constructor
    · intro hmem
      have hmem₀ : Trace.fin σ₀ ∈ schedTraces (syncProd P O₂) S₂ :=
        mem_schedTraces_of_isPrefix hmem
          (by rw [Trace.isPrefix_fin_fin]; exact List.prefix_append _ _)
      obtain ⟨τ₁, hτ₁, hpref₀⟩ := (ih σ₀ hσ₀len).mp hmem₀
      have h5 := lemma5 hP hO₁ hO₂ hsim hS₁ hAdm₁ hmem₀ hτ₁ hpref₀ a₂
      exact h5.2.mp (h5.1.mp hmem)
    · rintro ⟨τ₁, hτ₁, hpref⟩
      have hpref₀ : (Trace.fin σ₀).IsPrefix
          (.inf (mapInf hO₁ hsim τ₁ (mem_traces_of_mem_schedTraces hτ₁))) :=
        (Trace.isPrefix_fin_inf_append_iff.mp hpref).1
      have hmem₀ : Trace.fin σ₀ ∈ schedTraces (syncProd P O₂) S₂ :=
        (ih σ₀ hσ₀len).mpr ⟨τ₁, hτ₁, hpref₀⟩
      have h5 := lemma5 hP hO₁ hO₂ hsim hS₁ hAdm₁ hmem₀ hτ₁ hpref₀ a₂
      exact h5.1.mpr (h5.2.mpr ⟨τ₁, hτ₁, hpref⟩)

/-- Helper for `theorem1_inf`: if a monotone function `m : ℕ → ℕ` is bounded, it attains a
maximum at some `K`. -/
private theorem exists_max_of_bdd (m : ℕ → ℕ) (hbdd : ¬ ∀ i, ∃ k, i < m k) :
    ∃ K, ∀ k, m k ≤ m K := by
  classical
  have hnot : ∃ B, ∀ k, m k ≤ B := by
    push Not at hbdd
    exact hbdd
  obtain ⟨B, hB⟩ := hnot
  have hex : ∃ M, ∀ k, m k ≤ M := ⟨B, hB⟩
  have hM : ∀ k, m k ≤ Nat.find hex := Nat.find_spec hex
  cases hM0 : Nat.find hex with
  | zero =>
    refine ⟨0, fun k ↦ ?_⟩
    have h1 := hM k
    omega
  | succ j =>
    have hlt : ¬ ∀ k, m k ≤ j := Nat.find_min hex (by omega)
    push Not at hlt
    obtain ⟨K, hK⟩ := hlt
    refine ⟨K, fun k ↦ ?_⟩
    have h1 := hM k
    omega

/-- Theorem 1 (`theorem1`, infinite traces): an infinite trace `τ₂` belongs to `T(P × O₂, S₂)`
iff `τ₂ = f(τ₁)` for some infinite trace `τ₁ ∈ T(P × O₁, S₁)`. -/
theorem theorem1_inf (hP : P.IsDeterministic)
    (hO₁ : O₁.IsDeterministic) (hO₂ : O₂.IsDeterministic)
    (hsim : IsProgressiveForwardSimulation O₁ O₂ F lt)
    {S₁ : Scheduler (ProdAct ActP Act₁ C R)} (hS₁ : IsDeterministicScheduler S₁)
    (hAdm₁ : IsAdmitted (syncProd P O₁) S₁)
    (τ₂ : ωSequence (ProdAct ActP Act₂ C R)) :
    Trace.inf τ₂ ∈ schedTraces (syncProd P O₂) (constructedScheduler (P := P) hO₁ hsim S₁) ↔
      ∃ (τ₁ : ωSequence (ProdAct ActP Act₁ C R))
        (hτ₁ : Trace.inf τ₁ ∈ schedTraces (syncProd P O₁) S₁),
        τ₂ = mapInf hO₁ hsim τ₁ (mem_traces_of_mem_schedTraces hτ₁) := by
  classical
  set S₂ := constructedScheduler (P := P) hO₁ hsim S₁
  constructor
  · intro hτ₂
    have hfin : ∀ k, ∃ (τ₁ : ωSequence (ProdAct ActP Act₁ C R))
        (hτ₁ : Trace.inf τ₁ ∈ schedTraces (syncProd P O₁) S₁),
        (Trace.fin (τ₂.take k)).IsPrefix
          (.inf (mapInf hO₁ hsim τ₁ (mem_traces_of_mem_schedTraces hτ₁))) := fun k ↦
      (theorem1_fin hP hO₁ hO₂ hsim hS₁ hAdm₁ (τ₂.take k)).mp
        (mem_schedTraces_of_isPrefix hτ₂ (by simp))
    let w : ℕ → ωSequence (ProdAct ActP Act₁ C R) := fun k ↦ (hfin k).choose
    have hw_mem : ∀ k, Trace.inf (w k) ∈ schedTraces (syncProd P O₁) S₁ :=
      fun k ↦ (hfin k).choose_spec.choose
    have hw_pref : ∀ k, (Trace.fin (τ₂.take k)).IsPrefix
        (.inf (mapInf hO₁ hsim (w k) (mem_traces_of_mem_schedTraces (hw_mem k)))) :=
      fun k ↦ (hfin k).choose_spec.choose_spec
    have hex_m : ∀ k, ∃ m, k ≤ (mapFin hsim ((w k).take m)).length := by
      intro k
      obtain ⟨m, hm⟩ := mapFin_take_unbounded hO₁ hsim (mem_traces_of_mem_schedTraces (hw_mem k)) k
      exact ⟨m, Nat.le_of_lt hm⟩
    let m : ℕ → ℕ := fun k ↦ Nat.find (hex_m k)
    have hm_ge : ∀ k, k ≤ (mapFin hsim ((w k).take (m k))).length :=
      fun k ↦ Nat.find_spec (hex_m k)
    have hm_min : ∀ k j, j < m k → (mapFin hsim ((w k).take j)).length < k :=
      fun k j hj ↦ Nat.lt_of_not_ge (Nat.find_min (hex_m k) hj)
    have hm_mono_agree : ∀ {k₁ k₂}, k₁ ≤ k₂ →
        m k₁ ≤ m k₂ ∧ (w k₁).take (m k₁) = (w k₂).take (m k₁) := by
      intro k₁ k₂ hk
      have hp₂ : (Trace.fin (τ₂.take k₁)).IsPrefix
          (.inf (mapInf hO₁ hsim (w k₂) (mem_traces_of_mem_schedTraces (hw_mem k₂)))) := by
        have h1 : (Trace.fin (τ₂.take k₁)).IsPrefix (.fin (τ₂.take k₂)) := by
          rw [Trace.isPrefix_fin_fin]
          exact ωSequence.take_prefix_take_left k₁ k₂ τ₂ hk
        exact h1.trans (hw_pref k₂)
      obtain ⟨m₀, hm₀Eq, hm₀Pref, hm₀Min⟩ :=
        lemma4_minimal hO₁ hsim hS₁ (hw_mem k₁) (hw_mem k₂) (hw_pref k₁) hp₂
      have hm₀_eq : m₀ = m k₁ := by
        have h1 : m k₁ ≤ m₀ := by
          by_contra hgt
          have hlt := hm_min k₁ m₀ (by omega)
          have h3 := hm₀Pref.length_le
          rw [ωSequence.length_take] at h3
          omega
        have h2 : m₀ ≤ m k₁ := by
          by_contra hgt
          have hlt := hm₀Min (m k₁) (by omega)
          have h2 := hm_ge k₁
          rw [ωSequence.length_take] at hlt
          omega
        omega
      subst hm₀_eq
      refine ⟨?_, hm₀Eq⟩
      by_contra hgt
      have hlt : m k₂ < m k₁ := by omega
      have h1 : (w k₁).take (m k₂) = (w k₂).take (m k₂) := by
        have h := congrArg (List.take (m k₂)) hm₀Eq
        simpa [Nat.min_eq_right (Nat.le_of_lt hlt)] using h
      have h2 := hm_min k₁ (m k₂) hlt
      have h3 := hm_ge k₂
      rw [h1] at h2
      omega
    have hm_unb : ∀ i, ∃ k, i < m k := by
      by_contra hbdd
      obtain ⟨K, hK⟩ := exists_max_of_bdd m hbdd
      set B := (mapFin hsim ((w K).take (m K))).length
      set k := max K (B + 1)
      have hKk : K ≤ k := Nat.le_max_left _ _
      obtain ⟨hle, htake⟩ := hm_mono_agree hKk
      have hmeq : m k = m K := Nat.le_antisymm (hK k) hle
      have h1 := hm_ge k
      rw [hmeq, ← htake] at h1
      have hBk : B + 1 ≤ k := Nat.le_max_right _ _
      omega
    let τ₁ : ωSequence (ProdAct ActP Act₁ C R) :=
      ⟨fun i ↦ w (Nat.find (hm_unb i)) i⟩
    have hτ₁_agree : ∀ k i, i < m k → τ₁ i = w k i := by
      intro k i hi
      dsimp only [τ₁]
      set k' := Nat.find (hm_unb i)
      have hi' : i < m k' := Nat.find_spec (hm_unb i)
      rcases Nat.le_total k' k with hle | hle
      · have htake := (hm_mono_agree hle).2
        have hg := congrArg (fun l ↦ l[i]?) htake
        rw [ωSequence.getElem?_take hi', ωSequence.getElem?_take hi'] at hg
        exact Option.some.inj hg
      · have htake := (hm_mono_agree hle).2
        have hg := congrArg (fun l ↦ l[i]?) htake
        rw [ωSequence.getElem?_take hi, ωSequence.getElem?_take hi] at hg
        exact (Option.some.inj hg).symm
    have hτ₁_take : ∀ k, τ₁.take (m k) = (w k).take (m k) := by
      intro k
      apply List.ext_getElem (by simp)
      intro i hi₁ hi₂
      simp only [ωSequence.length_take] at hi₁
      rw [ωSequence.take_get i (m k) τ₁ (by simp [hi₁]),
        ωSequence.take_get i (m k) (w k) (by simp [hi₁])]
      exact hτ₁_agree k i hi₁
    have hτ₁_tr : Trace.inf τ₁ ∈ (syncProd P O₁).Traces := by
      rw [PointedLTS.mem_traces_inf_iff_forall_take (syncProd_isDeterministic hP hO₁)]
      intro n
      obtain ⟨k, hk⟩ := hm_unb n
      have htake_pref : τ₁.take n <+: (w k).take (m k) := by
        rw [← hτ₁_take k]
        exact ωSequence.take_prefix_take_left n (m k) τ₁ (Nat.le_of_lt hk)
      have hwk_fin : Trace.fin ((w k).take (m k)) ∈ (syncProd P O₁).Traces :=
        PointedLTS.mem_traces_of_isPrefix (mem_traces_of_mem_schedTraces (hw_mem k)) (by simp)
      exact PointedLTS.mem_traces_of_isPrefix hwk_fin (by simpa using htake_pref)
    have hτ₁_cons : IsConsistent S₁ (.inf τ₁) := by
      rw [isConsistent_inf_iff]
      intro i
      obtain ⟨k, hk⟩ := hm_unb i
      have hti : τ₁.take i = (w k).take i := by
        have h := congrArg (List.take i) (hτ₁_take k)
        simpa [Nat.min_eq_right (Nat.le_of_lt hk)] using h
      rw [hτ₁_agree k i hk, hti]
      exact (isConsistent_inf_iff S₁ (w k)).mp (isConsistent_of_mem_schedTraces (hw_mem k)) i
    have hτ₁_mem : Trace.inf τ₁ ∈ schedTraces (syncProd P O₁) S₁ :=
      mem_schedTraces_mk hτ₁_tr hτ₁_cons
    refine ⟨τ₁, hτ₁_mem, ?_⟩
    apply ωSequence.take_theorem
    intro k
    have hp1 : τ₂.take k <+: mapFin hsim ((w k).take (m k)) :=
      Trace.isPrefix_of_length_le_of_inf (hw_pref k)
        (mapFin_take_isPrefix_mapInf hO₁ hsim (mem_traces_of_mem_schedTraces (hw_mem k)) (m k))
        (by simpa using hm_ge k)
    rw [← hτ₁_take k] at hp1
    have hp2 : (Trace.fin (τ₂.take k)).IsPrefix (.inf (mapInf hO₁ hsim τ₁ hτ₁_tr)) := by
      have h1 : (Trace.fin (τ₂.take k)).IsPrefix (.fin (mapFin hsim (τ₁.take (m k)))) := by
        rwa [Trace.isPrefix_fin_fin]
      exact h1.trans (mapFin_take_isPrefix_mapInf hO₁ hsim hτ₁_tr (m k))
    rw [Trace.isPrefix_fin_inf, ωSequence.length_take] at hp2
    exact hp2.symm
  · rintro ⟨τ₁, hτ₁, rfl⟩
    have htr₁ := mem_traces_of_mem_schedTraces hτ₁
    refine mem_schedTraces_mk (mapInf_mem_traces hP hO₁ hO₂ hsim htr₁) ?_
    rw [isConsistent_inf_iff]
    intro k
    have hfin : Trace.fin ((mapInf hO₁ hsim τ₁ htr₁).take (k + 1)) ∈
        schedTraces (syncProd P O₂) S₂ :=
      (theorem1_fin hP hO₁ hO₂ hsim hS₁ hAdm₁ _).mpr ⟨τ₁, hτ₁, by simp⟩
    have hcons := (isConsistent_fin_iff S₂ _).mp (isConsistent_of_mem_schedTraces hfin) k (by simp)
    rw [ωSequence.take_get k (k + 1) _ (by simp), ωSequence.take_take,
      Nat.min_eq_right (Nat.le_succ k)] at hcons
    exact hcons

/-- Theorem 1 (`theorem1`, `main.tex:697-699`):
`T(P × O₂, S₂) = { σ₂ | ∃ τ₁ ∈ T(P × O₁, S₁) infinite, σ₂ ⊑ f(τ₁) }`, unifying both finite
and infinite traces. -/
theorem theorem1 (hP : P.IsDeterministic)
    (hO₁ : O₁.IsDeterministic) (hO₂ : O₂.IsDeterministic)
    (hsim : IsProgressiveForwardSimulation O₁ O₂ F lt)
    {S₁ : Scheduler (ProdAct ActP Act₁ C R)} (hS₁ : IsDeterministicScheduler S₁)
    (hAdm₁ : IsAdmitted (syncProd P O₁) S₁) :
    schedTraces (syncProd P O₂) (constructedScheduler (P := P) hO₁ hsim S₁) =
      { t₂ | ∃ (τ₁ : ωSequence (ProdAct ActP Act₁ C R))
        (hτ₁ : Trace.inf τ₁ ∈ schedTraces (syncProd P O₁) S₁),
        t₂.IsPrefix (.inf (mapInf hO₁ hsim τ₁ (mem_traces_of_mem_schedTraces hτ₁))) } := by
  ext t₂
  cases t₂ with
  | fin σ₂ =>
    rw [Set.mem_ofPred_eq]
    exact theorem1_fin hP hO₁ hO₂ hsim hS₁ hAdm₁ σ₂
  | inf τ₂ =>
    simp only [Set.mem_ofPred_eq, Trace.isPrefix_inf_inf]
    exact theorem1_inf hP hO₁ hO₂ hsim hS₁ hAdm₁ τ₂

/-- `constructedScheduler` is admitted by `P × O₂`. -/
theorem constructedScheduler_isAdmitted (hP : P.IsDeterministic)
    (hO₁ : O₁.IsDeterministic) (hO₂ : O₂.IsDeterministic)
    (hsim : IsProgressiveForwardSimulation O₁ O₂ F lt)
    {S₁ : Scheduler (ProdAct ActP Act₁ C R)} (hS₁ : IsDeterministicScheduler S₁)
    (hAdm₁ : IsAdmitted (syncProd P O₁) S₁) :
    IsAdmitted (syncProd P O₂) (constructedScheduler (P := P) hO₁ hsim S₁) := by
  rw [isAdmitted_iff]
  intro σ₂ s₂ hm₂ hcons₂
  have hmem₂ : Trace.fin σ₂ ∈
      schedTraces (syncProd P O₂) (constructedScheduler (P := P) hO₁ hsim S₁) :=
    mem_schedTraces_mk ((PointedLTS.mem_traces_fin_iff ..).mpr ⟨s₂, hm₂⟩) hcons₂
  obtain ⟨τ₁, hτ₁, hpref⟩ := (theorem1_fin hP hO₁ hO₂ hsim hS₁ hAdm₁ σ₂).mp hmem₂
  exact constructedScheduler_nonempty_and_enabled hP hO₁ hO₂ hsim hS₁ hAdm₁ hτ₁ hm₂ hpref

/-- Final Theorem, part 1 (`main.tex:710-713`):
`T(P × O₁, S₁) | Γ_P = T(P × O₂, S₂) | Γ_P`. -/
theorem projExt_schedTraces_eq (hP : P.IsDeterministic)
    (hO₁ : O₁.IsDeterministic) (hO₂ : O₂.IsDeterministic)
    (hsim : IsProgressiveForwardSimulation O₁ O₂ F lt)
    {S₁ : Scheduler (ProdAct ActP Act₁ C R)} (hS₁ : IsDeterministicScheduler S₁)
    (hAdm₁ : IsAdmitted (syncProd P O₁) S₁) :
    projExtSet (schedTraces (syncProd P O₁) S₁) =
      projExtSet (schedTraces (syncProd P O₂) (constructedScheduler (P := P) hO₁ hsim S₁)) := by
  set S₂ := constructedScheduler (P := P) hO₁ hsim S₁
  ext y
  simp only [mem_projExtSet_iff]
  constructor
  · rintro ⟨t₁, ht₁, rfl⟩
    cases t₁ with
    | fin σ₁ =>
      obtain ⟨τ₁, hτ₁, hpref⟩ := exists_inf_extends_fin hAdm₁ ht₁
      have htr₁ := mem_traces_of_mem_schedTraces hτ₁
      have hσ₁_eq : τ₁.take σ₁.length = σ₁ := (Trace.isPrefix_fin_inf _ _).mp hpref
      have hfσ_pref : (Trace.fin (mapFin hsim σ₁)).IsPrefix (.inf (mapInf hO₁ hsim τ₁ htr₁)) := by
        rw [← hσ₁_eq]
        exact mapFin_take_isPrefix_mapInf hO₁ hsim htr₁ σ₁.length
      have hfσ_mem : Trace.fin (mapFin hsim σ₁) ∈ schedTraces (syncProd P O₂) S₂ :=
        (theorem1_fin hP hO₁ hO₂ hsim hS₁ hAdm₁ _).mpr ⟨τ₁, hτ₁, hfσ_pref⟩
      refine ⟨.fin (mapFin hsim σ₁), hfσ_mem, ?_⟩
      simp only [Trace.filterMap_fin]
      congr 1
      exact lemma1_fin hO₁ hsim (mem_traces_of_mem_schedTraces ht₁)
    | inf τ₁ =>
      have htr₁ := mem_traces_of_mem_schedTraces ht₁
      have hmem₂ : Trace.inf (mapInf hO₁ hsim τ₁ htr₁) ∈ schedTraces (syncProd P O₂) S₂ :=
        (theorem1_inf hP hO₁ hO₂ hsim hS₁ hAdm₁ _).mpr ⟨τ₁, ht₁, rfl⟩
      exact ⟨.inf (mapInf hO₁ hsim τ₁ htr₁), hmem₂, lemma1_inf hO₁ hsim htr₁⟩
  · rintro ⟨t₂, ht₂, rfl⟩
    cases t₂ with
    | fin σ₂ =>
      obtain ⟨τ₁, hτ₁, hpref⟩ := (theorem1_fin hP hO₁ hO₂ hsim hS₁ hAdm₁ σ₂).mp ht₂
      have htr₁ := mem_traces_of_mem_schedTraces hτ₁
      set n := lemma3Index hO₁ hsim htr₁ hpref
      obtain ⟨hnle, hnlt⟩ := lemma3Index_bounds hO₁ hsim htr₁ hpref
      have hp1 : mapFin hsim (τ₁.take n) <+: σ₂ :=
        Trace.isPrefix_of_length_le_of_inf (mapFin_take_isPrefix_mapInf hO₁ hsim htr₁ n) hpref hnle
      have hp2 : σ₂ <+: mapFin hsim (τ₁.take (n + 1)) :=
        Trace.isPrefix_of_length_le_of_inf hpref
          (mapFin_take_isPrefix_mapInf hO₁ hsim htr₁ (n + 1)) (Nat.le_of_lt hnlt)
      have hf1 : (mapFin hsim (τ₁.take n)).filterMap ProdAct.toProg? <+:
          σ₂.filterMap ProdAct.toProg? :=
        Trace.filterMap_prefix_of_prefix hp1
      have hf2 : σ₂.filterMap ProdAct.toProg? <+:
          (mapFin hsim (τ₁.take (n + 1))).filterMap ProdAct.toProg? :=
        Trace.filterMap_prefix_of_prefix hp2
      have htake_n : Trace.fin (τ₁.take n) ∈ schedTraces (syncProd P O₁) S₁ :=
        mem_schedTraces_of_isPrefix hτ₁ (by simp)
      have htake_n1 : Trace.fin (τ₁.take (n + 1)) ∈ schedTraces (syncProd P O₁) S₁ :=
        mem_schedTraces_of_isPrefix hτ₁ (by simp)
      have hl1 := lemma1_fin hO₁ hsim (mem_traces_of_mem_schedTraces htake_n)
      have hl2 := lemma1_fin hO₁ hsim (mem_traces_of_mem_schedTraces htake_n1)
      rw [hl1] at hf1
      rw [hl2, ωSequence.take_succ', List.filterMap_append] at hf2
      have hlen_step : ([τ₁ n].filterMap ProdAct.toProg?).length ≤ 1 := by
        cases τ₁ n <;> simp
      rcases Nat.eq_or_lt_of_le hf1.length_le with heq | hlt
      · rcases hf1 with ⟨r, hr⟩
        have hr0 : r = [] := List.eq_nil_of_length_eq_zero (by
          have := congrArg List.length hr
          rw [List.length_append] at this
          omega)
        refine ⟨.fin (τ₁.take n), htake_n, ?_⟩
        simp only [Trace.filterMap_fin]
        congr 1
        simpa [hr0] using hr
      · rcases hf2 with ⟨r, hr⟩
        have hr0 : r = [] := List.eq_nil_of_length_eq_zero (by
          have := congrArg List.length hr
          rw [List.length_append, List.length_append] at this
          omega)
        refine ⟨.fin (τ₁.take (n + 1)), htake_n1, ?_⟩
        simp only [Trace.filterMap_fin]
        congr 1
        rw [ωSequence.take_succ', List.filterMap_append]
        simpa [hr0] using hr.symm
    | inf τ₂ =>
      obtain ⟨τ₁, hτ₁, rfl⟩ := (theorem1_inf hP hO₁ hO₂ hsim hS₁ hAdm₁ τ₂).mp ht₂
      exact ⟨.inf τ₁, hτ₁, (lemma1_inf hO₁ hsim (mem_traces_of_mem_schedTraces hτ₁)).symm⟩

/-- Final Theorem, part 2 (`main.tex:710-713`):
`T(P × O₁, S₁) | Σ_P = T(P × O₂, S₂) | Σ_P`. -/
theorem projProg_schedTraces_eq (hP : P.IsDeterministic)
    (hO₁ : O₁.IsDeterministic) (hO₂ : O₂.IsDeterministic)
    (hsim : IsProgressiveForwardSimulation O₁ O₂ F lt)
    {S₁ : Scheduler (ProdAct ActP Act₁ C R)} (hS₁ : IsDeterministicScheduler S₁)
    (hAdm₁ : IsAdmitted (syncProd P O₁) S₁) :
    projProgSet (schedTraces (syncProd P O₁) S₁) =
      projProgSet (schedTraces (syncProd P O₂) (constructedScheduler (P := P) hO₁ hsim S₁)) :=
  projProgSet_eq_of_projExtSet_eq (projExt_schedTraces_eq hP hO₁ hO₂ hsim hS₁ hAdm₁)

end SchedulerConstruction

/-- Main Theorem (`lem:progforward`, `main.tex:320-322`):
if there exists a progressive `(C ∪ R)`-forward simulation from a deterministic object `O₁` to a
deterministic object `O₂`, then `O₁` strongly observationally refines `O₂` (`O₁ ≤_S O₂`). -/
theorem strongObsRefines_of_progressiveForwardSimulation.{uP', vP', u₁', u₂', v₁', v₂', vC', vR'}
    {Q₁ : Type u₁'} {Q₂ : Type u₂'}
    {Act₁ : Type v₁'} {Act₂ : Type v₂'} {C : Type vC'} {R : Type vR'}
    {O₁ : PointedLTS Q₁ (ObjAct Act₁ C R)} {O₂ : PointedLTS Q₂ (ObjAct Act₂ C R)}
    (hO₁ : O₁.IsDeterministic) (hO₂ : O₂.IsDeterministic)
    {F : Q₁ → Q₂ → Prop} {lt : Q₁ → Q₁ → Prop}
    (hsim : IsProgressiveForwardSimulation O₁ O₂ F lt) :
    StrongObsRefines.{uP', vP'} O₁ O₂ := by
  rw [strongObsRefines_iff]
  intro QP ActP P hP S₁ hS₁ hAdm₁
  exact ⟨constructedScheduler (P := P) hO₁ hsim S₁,
    constructedScheduler_isDeterministic hO₁ hsim hS₁,
    constructedScheduler_isAdmitted hP hO₁ hO₂ hsim hS₁ hAdm₁,
    projProg_schedTraces_eq hP hO₁ hO₂ hsim hS₁ hAdm₁⟩

end Papers.arxiv_2107_14509
