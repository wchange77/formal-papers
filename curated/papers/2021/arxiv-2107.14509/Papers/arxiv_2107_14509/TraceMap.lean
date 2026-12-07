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

public import Papers.arxiv_2107_14509.Defs
import Cslib.Foundations.Data.OmegaSequence.Init
import Mathlib.Data.List.Infix
import Mathlib.Data.Nat.Find

/-!
# Trace Mapping Construction and Lemmas 1–4

Constructs the step mapping `m` (`stepMap`), the finite trace mapping `f` (`mapFin`) together with
its inductive partial graphs `f_n` (`mapFinStage`), and the infinite trace extension `mapInf` /
`mapTrace` from Appendix A of `arXiv:2107.14509`, and proves Lemmas 1–4 (`lemma1`, `lemma2`,
`lemma3`, `lemma4`).

## Main definitions

- `stepMap`: single-step abstract sequence `m(cs, a, as) ∈ (Σ_2 ∪ Σ_P)*`.
- `runFin`, `mapFin`: inductive finite trace mapping `f(σ₁)` and reached object states.
- `mapFinStage`: inductive partial-function graphs `f_n` (`#σ₁ ≤ n`) whose union agrees with
  `mapFin`.
- `mapInf`, `mapTrace`: extension of `f` to infinite and arbitrary traces in `T(P × O₁)`.

## Main results

- `mapFin_take_unbounded`: progressiveness ensures `#f(τ₁ | n)` grows without bound.
- `lemma1_fin`, `lemma1_inf`, `lemma1`: Lemma 1 (`f(σ₁) | Γ_P = σ₁ | Γ_P`).
- `lemma2`: Lemma 2 (comparable finite traces with equal `Γ_P`-projection differ only by
  internal `O₁`-actions).
- `lemma3`: Lemma 3 (unique commuting-diagram index `n` for each finite prefix `σ₂ ⊑ f(τ₁)`).
- `lemma4`: Lemma 4 (common prefix of `f(τ₁)` and `f(τ₁')` arises from a common prefix
  `τ₁|_m = τ₁'|_m`).
-/

public section

namespace Papers.arxiv_2107_14509

open Cslib

universe uP u₁ u₂ vP v₁ v₂ vC vR

section StepAndFinite

variable {QP : Type uP} {Q₁ : Type u₁} {Q₂ : Type u₂}
  {ActP : Type vP} {Act₁ : Type v₁} {Act₂ : Type v₂} {C : Type vC} {R : Type vR}
  {P : PointedLTS QP (ProgAct ActP C R)}
  {O₁ : PointedLTS Q₁ (ObjAct Act₁ C R)}
  {O₂ : PointedLTS Q₂ (ObjAct Act₂ C R)}
  {F : Q₁ → Q₂ → Prop} {lt : Q₁ → Q₁ → Prop}

/-- Helper choosing the matched abstract action sequence and next abstract state for a single
object action `ao` from `(cs, as)` when `F cs as` and `O₁` has an `ao`-transition from `cs`. -/
private noncomputable def objStepChoice
    (hsim : IsProgressiveForwardSimulation O₁ O₂ F lt)
    (cs : Q₁) (ao : ObjAct Act₁ C R) (as : Q₂) :
    List (ObjAct Act₂ C R) × Q₁ × Q₂ := by
  classical
  exact if h : F cs as ∧ ∃ cs', O₁.Tr cs ao cs' then
    let cs' := h.2.choose
    let hstep := hsim.step cs as h.1 ao cs' h.2.choose_spec
    (hstep.choose, cs', hstep.choose_spec.choose)
  else
    ([], cs, as)

/-- The single-step mapping `m(cs, a, as) ∈ (Σ₂ ∪ Σ_P)*` from Appendix A of `arXiv:2107.14509`:
maps `a ∈ Σ_P` to `[a]` and `a ∈ Σ_O₁ ∪ C ∪ R` to the abstract sequence chosen from the
progressive forward simulation. -/
noncomputable def stepMap (hsim : IsProgressiveForwardSimulation O₁ O₂ F lt)
    (cs : Q₁) (a : ProdAct ActP Act₁ C R) (as : Q₂) : List (ProdAct ActP Act₂ C R) :=
  match a with
  | .prog p => [.prog p]
  | .obj o => (objStepChoice hsim cs (.inl o) as).1.map ProdAct.ofObj
  | .cr c => (objStepChoice hsim cs (.inr c) as).1.map ProdAct.ofObj

/-- Next concrete object state tracked alongside `stepMap`. -/
noncomputable def nextObj1 (hsim : IsProgressiveForwardSimulation O₁ O₂ F lt)
    (cs : Q₁) (a : ProdAct ActP Act₁ C R) (as : Q₂) : Q₁ :=
  match a with
  | .prog _ => cs
  | .obj o => (objStepChoice hsim cs (.inl o) as).2.1
  | .cr c => (objStepChoice hsim cs (.inr c) as).2.1

/-- Next abstract object state tracked alongside `stepMap`. -/
noncomputable def nextObj2 (hsim : IsProgressiveForwardSimulation O₁ O₂ F lt)
    (cs : Q₁) (a : ProdAct ActP Act₁ C R) (as : Q₂) : Q₂ :=
  match a with
  | .prog _ => as
  | .obj o => (objStepChoice hsim cs (.inl o) as).2.2
  | .cr c => (objStepChoice hsim cs (.inr c) as).2.2

/-- On a program action `p ∈ Σ_P`, `stepMap` returns the singleton `[.prog p]`. -/
@[simp]
theorem stepMap_prog (hsim : IsProgressiveForwardSimulation O₁ O₂ F lt)
    (cs : Q₁) (p : ActP) (as : Q₂) :
    stepMap hsim cs (.prog p) as = [.prog p] := by rfl

/-- On a program action `p ∈ Σ_P`, `nextObj1` leaves `cs` unchanged. -/
@[simp]
theorem nextObj1_prog (hsim : IsProgressiveForwardSimulation O₁ O₂ F lt)
    (cs : Q₁) (p : ActP) (as : Q₂) :
    nextObj1 hsim cs (.prog p) as = cs := by rfl

/-- On a program action `p ∈ Σ_P`, `nextObj2` leaves `as` unchanged. -/
@[simp]
theorem nextObj2_prog (hsim : IsProgressiveForwardSimulation O₁ O₂ F lt)
    (cs : Q₁) (p : ActP) (as : Q₂) :
    nextObj2 hsim cs (.prog p) as = as := by rfl

/-- No element of `stepMap hsim cs a as` is a program-only action when `a` is not `.prog _`. -/
theorem stepMap_mem_not_prog (hsim : IsProgressiveForwardSimulation O₁ O₂ F lt)
    {cs : Q₁} {a : ProdAct ActP Act₁ C R} {as : Q₂}
    (hnot : ∀ p : ActP, a ≠ .prog p) {b : ProdAct ActP Act₂ C R}
    (hb : b ∈ stepMap hsim cs a as) (p : ActP) : b ≠ .prog p := by
  cases a with
  | prog p₀ => exact absurd rfl (hnot p₀)
  | obj o =>
    simp only [stepMap, List.mem_map] at hb
    obtain ⟨x, _, rfl⟩ := hb
    cases x with
    | inl y => rw [ProdAct.ofObj_inl]; intro h; cases h
    | inr y => rw [ProdAct.ofObj_inr]; intro h; cases h
  | cr c =>
    simp only [stepMap, List.mem_map] at hb
    obtain ⟨x, _, rfl⟩ := hb
    cases x with
    | inl y => rw [ProdAct.ofObj_inl]; intro h; cases h
    | inr y => rw [ProdAct.ofObj_inr]; intro h; cases h

/-- Core commuting-diagram specification for `stepMap`, `nextObj1`, and `nextObj2`. -/
theorem stepMap_spec (hO₁ : O₁.IsDeterministic)
    (hsim : IsProgressiveForwardSimulation O₁ O₂ F lt)
    {ps ps' : QP} {cs cs' : Q₁} {as : Q₂} {ρ₁ : List (ObjAct Act₁ C R)}
    {a : ProdAct ActP Act₁ C R}
    (hreach : O₁.toLTS.MTr O₁.init ρ₁ cs) (hF : F cs as)
    (htr : (syncProd P O₁).Tr (ps, cs) a (ps', cs')) :
    nextObj1 hsim cs a as = cs' ∧
    (syncProd P O₂).toLTS.MTr (ps, as) (stepMap hsim cs a as) (ps', nextObj2 hsim cs a as) ∧
    F cs' (nextObj2 hsim cs a as) ∧
    (stepMap hsim cs a as).filterMap ProdAct.toProg? = [a].filterMap ProdAct.toProg? ∧
    (stepMap hsim cs a as = [] → lt cs' cs) := by
  classical
  cases a with
  | prog p =>
    rw [syncProd_tr_prog] at htr
    rcases htr with ⟨hP, rfl⟩
    refine ⟨rfl, Cslib.LTS.MTr.single _ ((syncProd_tr_prog ..).mpr ⟨hP, rfl⟩), hF, ?_, ?_⟩
    · simp
    · intro hnil
      simp at hnil
  | obj o =>
    rw [syncProd_tr_obj] at htr
    rcases htr with ⟨rfl, hOtr⟩
    have hcond : F cs as ∧ ∃ cs'', O₁.Tr cs (.inl o) cs'' := ⟨hF, cs', hOtr⟩
    have hcs' : hcond.2.choose = cs' :=
      hO₁.eq_of_tr_reachable hreach hcond.2.choose_spec hOtr
    set hstep := hsim.step cs as hcond.1 (.inl o) hcond.2.choose hcond.2.choose_spec
    set α := hstep.choose
    set as' := hstep.choose_spec.choose
    obtain ⟨hproj, hmO₂, hF', hlt⟩ := hstep.choose_spec.choose_spec
    have hchoice : objStepChoice hsim cs (.inl o) as = (α, hcond.2.choose, as') := by
      unfold objStepChoice
      rw [dite_eq_left_of_eq_true (eq_true hcond)]
    have hsm : stepMap (ActP := ActP) hsim cs (.obj o) as = α.map ProdAct.ofObj := by
      simp only [stepMap, hchoice]
    have hn1 : nextObj1 (ActP := ActP) hsim cs (.obj o) as = cs' := by
      simp only [nextObj1, hchoice, hcs']
    have hn2 : nextObj2 (ActP := ActP) hsim cs (.obj o) as = as' := by
      simp only [nextObj2, hchoice]
    have hint : α.filterMap Sum.getRight? = [] := hproj.symm
    refine ⟨hn1, ?_, ?_, ?_, ?_⟩
    · rw [hsm, hn2]
      exact syncProd_mTr_of_obj_internal hmO₂ hint
    · rw [hn2, ← hcs']
      exact hF'
    · rw [hsm, ProdAct.filterMap_toProg?_map_ofObj, hint]
      simp
    · rw [hsm]
      intro hnil
      have hαnil : α = [] := List.map_eq_nil_iff.mp hnil
      rw [← hcs']
      exact hlt hαnil
  | cr c =>
    rw [syncProd_tr_cr] at htr
    rcases htr with ⟨hP, hOtr⟩
    have hcond : F cs as ∧ ∃ cs'', O₁.Tr cs (.inr c) cs'' := ⟨hF, cs', hOtr⟩
    have hcs' : hcond.2.choose = cs' :=
      hO₁.eq_of_tr_reachable hreach hcond.2.choose_spec hOtr
    set hstep := hsim.step cs as hcond.1 (.inr c) hcond.2.choose hcond.2.choose_spec
    set α := hstep.choose
    set as' := hstep.choose_spec.choose
    obtain ⟨hproj, hmO₂, hF', hlt⟩ := hstep.choose_spec.choose_spec
    have hchoice : objStepChoice hsim cs (.inr c) as = (α, hcond.2.choose, as') := by
      unfold objStepChoice
      rw [dite_eq_left_of_eq_true (eq_true hcond)]
    have hsm : stepMap (ActP := ActP) hsim cs (.cr c) as = α.map ProdAct.ofObj := by
      simp only [stepMap, hchoice]
    have hn1 : nextObj1 (ActP := ActP) hsim cs (.cr c) as = cs' := by
      simp only [nextObj1, hchoice, hcs']
    have hn2 : nextObj2 (ActP := ActP) hsim cs (.cr c) as = as' := by
      simp only [nextObj2, hchoice]
    have hcr : α.filterMap Sum.getRight? = [c] := hproj.symm
    refine ⟨hn1, ?_, ?_, ?_, ?_⟩
    · rw [hsm, hn2]
      exact syncProd_mTr_of_obj_cr hP hmO₂ hcr
    · rw [hn2, ← hcs']
      exact hF'
    · rw [hsm, ProdAct.filterMap_toProg?_map_ofObj, hcr]
      simp
    · rw [hsm]
      intro hnil
      have hαnil : α = [] := List.map_eq_nil_iff.mp hnil
      rw [← hcs']
      exact hlt hαnil

/-- If an external action `b` (with `b.toProg? = some e`) occurs in `stepMap hsim cs a as` for a
valid step, then `a.toProg? = some e` (in particular, `b` equals `a` on external actions). -/
theorem toProg?_eq_of_mem_stepMap (hO₁ : O₁.IsDeterministic)
    (hsim : IsProgressiveForwardSimulation O₁ O₂ F lt)
    {ps ps' : QP} {cs cs' : Q₁} {as : Q₂} {ρ₁ : List (ObjAct Act₁ C R)}
    {a : ProdAct ActP Act₁ C R} {b : ProdAct ActP Act₂ C R} {e : ProgAct ActP C R}
    (hreach : O₁.toLTS.MTr O₁.init ρ₁ cs) (hF : F cs as)
    (htr : (syncProd P O₁).Tr (ps, cs) a (ps', cs'))
    (hb : b ∈ stepMap hsim cs a as) (he : b.toProg? = some e) :
    a.toProg? = some e := by
  have hproj := (stepMap_spec hO₁ hsim hreach hF htr).2.2.2.1
  have hmem : e ∈ (stepMap hsim cs a as).filterMap ProdAct.toProg? :=
    List.mem_filterMap.mpr ⟨b, hb, he⟩
  rw [hproj] at hmem
  rw [List.mem_filterMap] at hmem
  obtain ⟨x, hx, hxe⟩ := hmem
  simp only [List.mem_singleton] at hx
  rwa [← hx]

/-- Simultaneous fold of `stepMap` along a finite trace `σ`, returning `(f(σ), cs_end, as_end)`. -/
noncomputable def runFin (hsim : IsProgressiveForwardSimulation O₁ O₂ F lt)
    (cs : Q₁) (as : Q₂) :
    List (ProdAct ActP Act₁ C R) → List (ProdAct ActP Act₂ C R) × Q₁ × Q₂
  | [] => ([], cs, as)
  | a :: σ =>
    let α := stepMap hsim cs a as
    let cs' := nextObj1 hsim cs a as
    let as' := nextObj2 hsim cs a as
    let res := runFin hsim cs' as' σ
    (α ++ res.1, res.2.1, res.2.2)

/-- Equation of `runFin` on `[]`. -/
@[simp]
theorem runFin_nil (hsim : IsProgressiveForwardSimulation O₁ O₂ F lt) (cs : Q₁) (as : Q₂) :
    runFin (ActP := ActP) hsim cs as [] = ([], cs, as) := by rfl

/-- Equation of `runFin` on `a :: σ`. -/
@[simp]
theorem runFin_cons (hsim : IsProgressiveForwardSimulation O₁ O₂ F lt) (cs : Q₁) (as : Q₂)
    (a : ProdAct ActP Act₁ C R) (σ : List (ProdAct ActP Act₁ C R)) :
    runFin hsim cs as (a :: σ) =
      let r := runFin hsim (nextObj1 hsim cs a as) (nextObj2 hsim cs a as) σ
      (stepMap hsim cs a as ++ r.1, r.2.1, r.2.2) := by rfl

/-- Concatenation law for `runFin`. -/
theorem runFin_append (hsim : IsProgressiveForwardSimulation O₁ O₂ F lt)
    (cs : Q₁) (as : Q₂) (σ₁ σ₂ : List (ProdAct ActP Act₁ C R)) :
    runFin hsim cs as (σ₁ ++ σ₂) =
      let r₁ := runFin hsim cs as σ₁
      let r₂ := runFin hsim r₁.2.1 r₁.2.2 σ₂
      (r₁.1 ++ r₂.1, r₂.2.1, r₂.2.2) := by
  induction σ₁ generalizing cs as with
  | nil => simp
  | cons a σ₁ ih =>
    simp only [List.cons_append, runFin_cons, ih, List.append_assoc]

/-- The finite trace mapping `f(σ₁)` from Appendix A of `arXiv:2107.14509`. -/
noncomputable def mapFin (hsim : IsProgressiveForwardSimulation O₁ O₂ F lt)
    (σ : List (ProdAct ActP Act₁ C R)) : List (ProdAct ActP Act₂ C R) :=
  (runFin hsim O₁.init O₂.init σ).1

/-- `f(ε) = ε`. -/
@[simp]
theorem mapFin_nil (hsim : IsProgressiveForwardSimulation O₁ O₂ F lt) :
    mapFin (ActP := ActP) hsim [] = [] := by rfl

/-- One-step recurrence `f(σ · a) = f(σ) · m(cs, a, as)`. -/
theorem mapFin_append_singleton (hsim : IsProgressiveForwardSimulation O₁ O₂ F lt)
    (σ : List (ProdAct ActP Act₁ C R)) (a : ProdAct ActP Act₁ C R) :
    mapFin hsim (σ ++ [a]) =
      mapFin hsim σ ++
        stepMap hsim (runFin hsim O₁.init O₂.init σ).2.1 a
          (runFin hsim O₁.init O₂.init σ).2.2 := by
  simp [mapFin, runFin_append]

/-- `mapFin` is prefix-monotone: `σ₁ ⊑ σ₂ → f(σ₁) ⊑ f(σ₂)`. -/
theorem mapFin_prefix_of_prefix (hsim : IsProgressiveForwardSimulation O₁ O₂ F lt)
    {σ₁ σ₂ : List (ProdAct ActP Act₁ C R)} (h : σ₁ <+: σ₂) :
    mapFin hsim σ₁ <+: mapFin hsim σ₂ := by
  rcases h with ⟨r, rfl⟩
  simp only [mapFin, runFin_append]
  exact List.prefix_append _ _

/-- Inductive invariant for `runFin` along any valid multistep transition of `P × O₁`. -/
theorem runFin_spec (hO₁ : O₁.IsDeterministic)
    (hsim : IsProgressiveForwardSimulation O₁ O₂ F lt)
    {ps ps' : QP} {cs cs' : Q₁} {as : Q₂} {ρ₁ : List (ObjAct Act₁ C R)}
    {σ : List (ProdAct ActP Act₁ C R)}
    (hreach : O₁.toLTS.MTr O₁.init ρ₁ cs) (hF : F cs as)
    (hm : (syncProd P O₁).toLTS.MTr (ps, cs) σ (ps', cs')) :
    let r := runFin hsim cs as σ
    r.2.1 = cs' ∧
    (syncProd P O₂).toLTS.MTr (ps, as) r.1 (ps', r.2.2) ∧
    F cs' r.2.2 ∧
    r.1.filterMap ProdAct.toProg? = σ.filterMap ProdAct.toProg? := by
  induction σ generalizing ps cs as ρ₁ with
  | nil =>
    have hEq := hm.nil_eq
    rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
    exact ⟨rfl, Cslib.LTS.MTr.refl, hF, rfl⟩
  | cons a σ ih =>
    rw [Cslib.LTS.MTr.cons_iff] at hm
    obtain ⟨⟨ps₁, cs₁⟩, htr, hm'⟩ := hm
    obtain ⟨hn1, hmStep, hF₁, hprojStep, _⟩ := stepMap_spec hO₁ hsim hreach hF htr
    have hreach₁ : O₁.toLTS.MTr O₁.init (ρ₁ ++ [a].filterMap ProdAct.toObj?) cs₁ := by
      have hm1 := (syncProd_mTr_iff P O₁ (ps, cs) (ps₁, cs₁) [a]).mp (Cslib.LTS.MTr.single _ htr)
      exact hreach.comp _ hm1.2
    obtain ⟨ih1, ih2, ih3, ih4⟩ := ih hreach₁ hF₁ hm'
    simp only [runFin_cons, hn1]
    refine ⟨ih1, hmStep.comp _ ih2, ih3, ?_⟩
    rw [List.filterMap_append, hprojStep, ih4, ← List.filterMap_append, List.singleton_append]

/-- Specialization of `runFin_spec` to traces starting from `(P.init, O₁.init)`. -/
theorem mapFin_spec (hO₁ : O₁.IsDeterministic)
    (hsim : IsProgressiveForwardSimulation O₁ O₂ F lt)
    {ps' : QP} {cs' : Q₁} {σ : List (ProdAct ActP Act₁ C R)}
    (hm : (syncProd P O₁).toLTS.MTr (P.init, O₁.init) σ (ps', cs')) :
    (runFin hsim O₁.init O₂.init σ).2.1 = cs' ∧
    (syncProd P O₂).toLTS.MTr (P.init, O₂.init) (mapFin hsim σ)
      (ps', (runFin hsim O₁.init O₂.init σ).2.2) ∧
    F cs' (runFin hsim O₁.init O₂.init σ).2.2 ∧
    (mapFin hsim σ).filterMap ProdAct.toProg? = σ.filterMap ProdAct.toProg? :=
  runFin_spec hO₁ hsim Cslib.LTS.MTr.refl hsim.init_rel hm

/-- Finite traces of `P × O₁` map under `mapFin` to finite traces of `P × O₂`. -/
theorem mapFin_mem_traces (hO₁ : O₁.IsDeterministic)
    (hsim : IsProgressiveForwardSimulation O₁ O₂ F lt)
    {σ : List (ProdAct ActP Act₁ C R)} (hσ : Trace.fin σ ∈ (syncProd P O₁).Traces) :
    Trace.fin (mapFin hsim σ) ∈ (syncProd P O₂).Traces := by
  rw [PointedLTS.mem_traces_fin_iff, syncProd_init] at hσ ⊢
  obtain ⟨⟨ps', cs'⟩, hm⟩ := hσ
  exact ⟨_, (mapFin_spec hO₁ hsim hm).2.1⟩

/-- In a deterministic `P × O₂`, the abstract object state tracked by `runFin` equals
`state(f(σ)).obj`, and the concrete object state equals `state(σ).obj`. -/
theorem runFin_states_eq_stateOf (hP : P.IsDeterministic)
    (hO₁ : O₁.IsDeterministic) (hO₂ : O₂.IsDeterministic)
    (hsim : IsProgressiveForwardSimulation O₁ O₂ F lt)
    {σ : List (ProdAct ActP Act₁ C R)} (hσ : Trace.fin σ ∈ (syncProd P O₁).Traces) :
    let hσ₂ := mapFin_mem_traces hO₁ hsim hσ
    (runFin hsim O₁.init O₂.init σ).2.1 = ((syncProd P O₁).stateOf σ hσ).2 ∧
    (runFin hsim O₁.init O₂.init σ).2.2 = ((syncProd P O₂).stateOf (mapFin hsim σ) hσ₂).2 ∧
    ((syncProd P O₁).stateOf σ hσ).1 = ((syncProd P O₂).stateOf (mapFin hsim σ) hσ₂).1 := by
  have hm₁ := (syncProd P O₁).mTr_stateOf σ hσ
  rw [syncProd_init] at hm₁
  set st₁ := (syncProd P O₁).stateOf σ hσ
  have hm₁' : (syncProd P O₁).toLTS.MTr (P.init, O₁.init) σ (st₁.1, st₁.2) := hm₁
  obtain ⟨h1, hm₂, _, _⟩ := mapFin_spec hO₁ hsim hm₁'
  have hm₂' : (syncProd P O₂).toLTS.MTr (syncProd P O₂).init (mapFin hsim σ)
      (st₁.1, (runFin hsim O₁.init O₂.init σ).2.2) := by
    rwa [syncProd_init]
  have hst₂ := (syncProd P O₂).stateOf_eq_of_mTr (syncProd_isDeterministic hP hO₂)
    (mapFin_mem_traces hO₁ hsim hσ) hm₂'
  refine ⟨h1, ?_, ?_⟩
  · exact (congrArg Prod.snd hst₂).symm
  · exact (congrArg Prod.fst hst₂).symm

/-- Inductive stage partial-function graph `f_n` from Appendix A of `arXiv:2107.14509`
(domain `{σ₁ ∈ T(P × O₁, S₁) | #σ₁ ≤ n}`). -/
noncomputable def mapFinStage (hsim : IsProgressiveForwardSimulation O₁ O₂ F lt)
    (S₁ : Scheduler (ProdAct ActP Act₁ C R)) :
    ℕ → Set (List (ProdAct ActP Act₁ C R) × List (ProdAct ActP Act₂ C R))
  | 0 => {([], [])}
  | n + 1 =>
    mapFinStage hsim S₁ n ∪
      { p | ∃ (σ₁ : List (ProdAct ActP Act₁ C R)) (a : ProdAct ActP Act₁ C R),
        Trace.fin (σ₁ ++ [a]) ∈ schedTraces (syncProd P O₁) S₁ ∧
        σ₁.length = n ∧
        p = (σ₁ ++ [a], mapFin hsim σ₁ ++
          stepMap hsim (runFin hsim O₁.init O₂.init σ₁).2.1 a
            (runFin hsim O₁.init O₂.init σ₁).2.2) }

/-- The inductive stages `f_n` match the graph of `mapFin` restricted to traces of length `≤ n`
in `T(P × O₁, S₁)`. -/
theorem mem_mapFinStage_iff (hsim : IsProgressiveForwardSimulation O₁ O₂ F lt)
    (S₁ : Scheduler (ProdAct ActP Act₁ C R)) (n : ℕ)
    (σ₁ : List (ProdAct ActP Act₁ C R)) (σ₂ : List (ProdAct ActP Act₂ C R)) :
    (σ₁, σ₂) ∈ mapFinStage (P := P) hsim S₁ n ↔
      Trace.fin σ₁ ∈ schedTraces (syncProd P O₁) S₁ ∧ σ₁.length ≤ n ∧ σ₂ = mapFin hsim σ₁ := by
  induction n with
  | zero =>
    simp only [mapFinStage, Set.mem_singleton_iff, Prod.mk.injEq, Nat.le_zero,
      List.length_eq_zero_iff]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨mem_schedTraces_mk (PointedLTS.nil_mem_traces _) (isConsistent_nil _), rfl, rfl⟩
    · rintro ⟨_, rfl, rfl⟩
      exact ⟨rfl, rfl⟩
  | succ n ih =>
    simp only [mapFinStage, Set.mem_union, Set.mem_ofPred_eq, Prod.mk.injEq, ih]
    constructor
    · rintro (⟨hmem, hle, hσ₂⟩ | ⟨σ₀, a, hmem, hlen, rfl, rfl⟩)
      · exact ⟨hmem, Nat.le_succ_of_le hle, hσ₂⟩
      · refine ⟨hmem, by simp [hlen], ?_⟩
        rw [mapFin_append_singleton]
    · rintro ⟨hmem, hle, rfl⟩
      rcases Nat.eq_or_lt_of_le hle with heq | hlt
      · right
        have hne : σ₁ ≠ [] := by
          intro hnil
          simp [hnil] at heq
        have hsplit : σ₁.dropLast ++ [σ₁.getLast hne] = σ₁ :=
          List.dropLast_append_getLast hne
        refine ⟨σ₁.dropLast, σ₁.getLast hne, ?_, ?_, hsplit.symm, ?_⟩
        · rwa [hsplit]
        · have hlen := congrArg List.length hsplit
          rw [List.length_append, List.length_singleton] at hlen
          omega
        · rw [← mapFin_append_singleton, hsplit]
      · left
        exact ⟨hmem, Nat.lt_succ_iff.mp hlt, rfl⟩

/-- `mapFin` is the union `⋃ n, f_n` on `T(P × O₁, S₁)`. -/
theorem mem_iUnion_mapFinStage_iff (hsim : IsProgressiveForwardSimulation O₁ O₂ F lt)
    (S₁ : Scheduler (ProdAct ActP Act₁ C R))
    (σ₁ : List (ProdAct ActP Act₁ C R)) (σ₂ : List (ProdAct ActP Act₂ C R)) :
    (σ₁, σ₂) ∈ ⋃ n, mapFinStage (P := P) hsim S₁ n ↔
      Trace.fin σ₁ ∈ schedTraces (syncProd P O₁) S₁ ∧ σ₂ = mapFin hsim σ₁ := by
  simp only [Set.mem_iUnion, mem_mapFinStage_iff]
  constructor
  · rintro ⟨_, hmem, _, heq⟩
    exact ⟨hmem, heq⟩
  · rintro ⟨hmem, heq⟩
    exact ⟨σ₁.length, hmem, Nat.le_refl _, heq⟩

end StepAndFinite

section InfiniteAndLemmas

variable {QP : Type uP} {Q₁ : Type u₁} {Q₂ : Type u₂}
  {ActP : Type vP} {Act₁ : Type v₁} {Act₂ : Type v₂} {C : Type vC} {R : Type vR}
  {P : PointedLTS QP (ProgAct ActP C R)}
  {O₁ : PointedLTS Q₁ (ObjAct Act₁ C R)}
  {O₂ : PointedLTS Q₂ (ObjAct Act₂ C R)}
  {F : Q₁ → Q₂ → Prop} {lt : Q₁ → Q₁ → Prop}

/-- For an infinite trace `τ₁ ∈ T(P × O₁)`, progressiveness ensures the length of
`f(τ₁ | n)` strictly increases again after every index `n`. -/
theorem mapFin_take_eventually_increases (hO₁ : O₁.IsDeterministic)
    (hsim : IsProgressiveForwardSimulation O₁ O₂ F lt)
    {τ₁ : ωSequence (ProdAct ActP Act₁ C R)}
    (hτ₁ : Trace.inf τ₁ ∈ (syncProd P O₁).Traces) (n : ℕ) :
    ∃ m, n < m ∧ (mapFin hsim (τ₁.take n)).length < (mapFin hsim (τ₁.take m)).length := by
  rw [PointedLTS.mem_traces_inf_iff, syncProd_init] at hτ₁
  obtain ⟨ss, hs0, hex⟩ := hτ₁
  suffices hwf : ∀ cs : Q₁, ∀ k : ℕ, (ss k).2 = cs →
      ∃ m, k < m ∧ (mapFin hsim (τ₁.take k)).length < (mapFin hsim (τ₁.take m)).length by
    exact hwf (ss n).2 n rfl
  intro cs
  induction cs using hsim.wf.induction with
  | h cs ih =>
  intro k hcs
  have hmk : (syncProd P O₁).toLTS.MTr (P.init, O₁.init) (τ₁.take k) (ss k) := by
    have h1 := hex.extract_mTr (Nat.zero_le k)
    rwa [hs0, ωSequence.extract_eq_take] at h1
  obtain ⟨hr1, _, hFk, _⟩ := mapFin_spec hO₁ hsim hmk
  have hreach : O₁.toLTS.MTr O₁.init ((τ₁.take k).filterMap ProdAct.toObj?) (ss k).2 :=
    ((syncProd_mTr_iff P O₁ (P.init, O₁.init) (ss k) (τ₁.take k)).mp hmk).2
  have hstep := stepMap_spec hO₁ hsim hreach hFk (hex k)
  have hsucc : mapFin hsim (τ₁.take (k + 1)) =
      mapFin hsim (τ₁.take k) ++
        stepMap hsim (ss k).2 (τ₁ k) (runFin hsim O₁.init O₂.init (τ₁.take k)).2.2 := by
    rw [ωSequence.take_succ', mapFin_append_singleton, hr1]
    rfl
  by_cases hnil :
      stepMap hsim (ss k).2 (τ₁ k) (runFin hsim O₁.init O₂.init (τ₁.take k)).2.2 = []
  · have hlt : lt (ss (k + 1)).2 cs := hcs ▸ hstep.2.2.2.2 hnil
    obtain ⟨m, hkm, hlen⟩ := ih (ss (k + 1)).2 hlt (k + 1) rfl
    refine ⟨m, Nat.lt_trans (Nat.lt_succ_self k) hkm, ?_⟩
    rw [hsucc, hnil, List.append_nil] at hlen
    exact hlen
  · refine ⟨k + 1, Nat.lt_succ_self k, ?_⟩
    rw [hsucc, List.length_append]
    have hpos : 0 < (stepMap hsim (ss k).2 (τ₁ k)
        (runFin hsim O₁.init O₂.init (τ₁.take k)).2.2).length :=
      List.length_pos_iff.mpr hnil
    omega

/-- Progressiveness guarantees that `#f(τ₁ | n)` grows without bound for any infinite trace
`τ₁ ∈ T(P × O₁)`. -/
theorem mapFin_take_unbounded (hO₁ : O₁.IsDeterministic)
    (hsim : IsProgressiveForwardSimulation O₁ O₂ F lt)
    {τ₁ : ωSequence (ProdAct ActP Act₁ C R)}
    (hτ₁ : Trace.inf τ₁ ∈ (syncProd P O₁).Traces) (k : ℕ) :
    ∃ n, k < (mapFin hsim (τ₁.take n)).length := by
  induction k with
  | zero =>
    obtain ⟨m, _, hlen⟩ := mapFin_take_eventually_increases hO₁ hsim hτ₁ 0
    exact ⟨m, by simpa using hlen⟩
  | succ k ih =>
    obtain ⟨n, hn⟩ := ih
    obtain ⟨m, _, hlen⟩ := mapFin_take_eventually_increases hO₁ hsim hτ₁ n
    exact ⟨m, by omega⟩

/-- The infinite trace `f(τ₁)` obtained as the limit of the prefix-monotone chain
`f(τ₁ | 0) ⊑ f(τ₁ | 1) ⊑ ⋯` (Appendix A of `arXiv:2107.14509`). -/
noncomputable def mapInf (hO₁ : O₁.IsDeterministic)
    (hsim : IsProgressiveForwardSimulation O₁ O₂ F lt)
    (τ₁ : ωSequence (ProdAct ActP Act₁ C R))
    (hτ₁ : Trace.inf τ₁ ∈ (syncProd P O₁).Traces) :
    ωSequence (ProdAct ActP Act₂ C R) := by
  classical
  exact ⟨fun k ↦
    let h := mapFin_take_unbounded hO₁ hsim hτ₁ k
    (mapFin hsim (τ₁.take (Nat.find h)))[k]'(Nat.find_spec h)⟩

/-- For every `k` and `n` with `k < #f(τ₁ | n)`, `f(τ₁)[k] = f(τ₁ | n)[k]`. -/
theorem mapInf_get_eq (hO₁ : O₁.IsDeterministic)
    (hsim : IsProgressiveForwardSimulation O₁ O₂ F lt)
    {τ₁ : ωSequence (ProdAct ActP Act₁ C R)}
    (hτ₁ : Trace.inf τ₁ ∈ (syncProd P O₁).Traces)
    {k n : ℕ} (hn : k < (mapFin hsim (τ₁.take n)).length) :
    mapInf hO₁ hsim τ₁ hτ₁ k = (mapFin hsim (τ₁.take n))[k]'hn := by
  classical
  dsimp only [mapInf]
  set m := Nat.find (mapFin_take_unbounded hO₁ hsim hτ₁ k)
  have hm : k < (mapFin hsim (τ₁.take m)).length :=
    Nat.find_spec (mapFin_take_unbounded hO₁ hsim hτ₁ k)
  rcases Nat.le_total m n with hmn | hnm
  · rcases mapFin_prefix_of_prefix hsim (ωSequence.take_prefix_take_left m n τ₁ hmn) with ⟨r, hr⟩
    have hlen' : k < (mapFin hsim (τ₁.take m) ++ r).length := by
      rw [List.length_append]
      exact Nat.lt_of_lt_of_le hm (Nat.le_add_right _ _)
    have hget : (mapFin hsim (τ₁.take m))[k]'hm = (mapFin hsim (τ₁.take m) ++ r)[k]'hlen' :=
      (List.getElem_append_left hm).symm
    simpa [hr] using hget
  · rcases mapFin_prefix_of_prefix hsim (ωSequence.take_prefix_take_left n m τ₁ hnm) with ⟨r, hr⟩
    have hlen' : k < (mapFin hsim (τ₁.take n) ++ r).length := by
      rw [List.length_append]
      exact Nat.lt_of_lt_of_le hn (Nat.le_add_right _ _)
    have hget : (mapFin hsim (τ₁.take n))[k]'hn = (mapFin hsim (τ₁.take n) ++ r)[k]'hlen' :=
      (List.getElem_append_left hn).symm
    exact (by simpa [hr] using hget : (mapFin hsim (τ₁.take n))[k]'hn = _).symm

/-- Every `f(τ₁ | n)` is a finite prefix of `f(τ₁)`. -/
theorem mapFin_take_isPrefix_mapInf (hO₁ : O₁.IsDeterministic)
    (hsim : IsProgressiveForwardSimulation O₁ O₂ F lt)
    {τ₁ : ωSequence (ProdAct ActP Act₁ C R)}
    (hτ₁ : Trace.inf τ₁ ∈ (syncProd P O₁).Traces) (n : ℕ) :
    (Trace.fin (mapFin hsim (τ₁.take n))).IsPrefix (.inf (mapInf hO₁ hsim τ₁ hτ₁)) := by
  rw [Trace.isPrefix_fin_inf_iff_forall]
  intro i hi
  exact mapInf_get_eq hO₁ hsim hτ₁ hi

/-- `f(τ₁)` is an infinite trace of `P × O₂`. -/
theorem mapInf_mem_traces (hP : P.IsDeterministic)
    (hO₁ : O₁.IsDeterministic) (hO₂ : O₂.IsDeterministic)
    (hsim : IsProgressiveForwardSimulation O₁ O₂ F lt)
    {τ₁ : ωSequence (ProdAct ActP Act₁ C R)}
    (hτ₁ : Trace.inf τ₁ ∈ (syncProd P O₁).Traces) :
    Trace.inf (mapInf hO₁ hsim τ₁ hτ₁) ∈ (syncProd P O₂).Traces := by
  rw [PointedLTS.mem_traces_inf_iff_forall_take (syncProd_isDeterministic hP hO₂)]
  intro k
  obtain ⟨n, hn⟩ := mapFin_take_unbounded hO₁ hsim hτ₁ k
  have htake : Trace.fin (τ₁.take n) ∈ (syncProd P O₁).Traces :=
    PointedLTS.mem_traces_of_isPrefix hτ₁ (by simp)
  have hm₂ : Trace.fin (mapFin hsim (τ₁.take n)) ∈ (syncProd P O₂).Traces :=
    mapFin_mem_traces hO₁ hsim htake
  have hpref : (mapInf hO₁ hsim τ₁ hτ₁).take k <+: mapFin hsim (τ₁.take n) := by
    apply Trace.isPrefix_of_length_le_of_inf (τ := mapInf hO₁ hsim τ₁ hτ₁)
    · simp
    · exact mapFin_take_isPrefix_mapInf hO₁ hsim hτ₁ n
    · simp [Nat.le_of_lt hn]
  exact PointedLTS.mem_traces_of_isPrefix hm₂ (by simpa using hpref)

/-- Unified trace mapping `f : T(P × O₁) → Trace (ProdAct ActP Act₂ C R)`. -/
noncomputable def mapTrace (hO₁ : O₁.IsDeterministic)
    (hsim : IsProgressiveForwardSimulation O₁ O₂ F lt) :
    (t : Trace (ProdAct ActP Act₁ C R)) → t ∈ (syncProd P O₁).Traces →
      Trace (ProdAct ActP Act₂ C R)
  | .fin σ, _ => .fin (mapFin hsim σ)
  | .inf τ, hτ => .inf (mapInf hO₁ hsim τ hτ)

/-- `mapTrace` on a finite trace is `Trace.fin (mapFin hsim σ)`. -/
@[simp]
theorem mapTrace_fin (hO₁ : O₁.IsDeterministic)
    (hsim : IsProgressiveForwardSimulation O₁ O₂ F lt)
    (σ : List (ProdAct ActP Act₁ C R)) (hσ : Trace.fin σ ∈ (syncProd P O₁).Traces) :
    mapTrace hO₁ hsim (.fin σ) hσ = .fin (mapFin hsim σ) := by rfl

/-- `mapTrace` on an infinite trace is `Trace.inf (mapInf hO₁ hsim τ hτ)`. -/
@[simp]
theorem mapTrace_inf (hO₁ : O₁.IsDeterministic)
    (hsim : IsProgressiveForwardSimulation O₁ O₂ F lt)
    (τ : ωSequence (ProdAct ActP Act₁ C R)) (hτ : Trace.inf τ ∈ (syncProd P O₁).Traces) :
    mapTrace hO₁ hsim (.inf τ) hτ = .inf (mapInf hO₁ hsim τ hτ) := by rfl

/-- Lemma 1 (`lemma1`, finite traces): `f(σ₁) | Γ_P = σ₁ | Γ_P`. -/
theorem lemma1_fin (hO₁ : O₁.IsDeterministic)
    (hsim : IsProgressiveForwardSimulation O₁ O₂ F lt)
    {σ₁ : List (ProdAct ActP Act₁ C R)} (hσ₁ : Trace.fin σ₁ ∈ (syncProd P O₁).Traces) :
    (mapFin hsim σ₁).filterMap ProdAct.toProg? = σ₁.filterMap ProdAct.toProg? := by
  rw [PointedLTS.mem_traces_fin_iff, syncProd_init] at hσ₁
  obtain ⟨⟨ps', cs'⟩, hm⟩ := hσ₁
  exact (mapFin_spec hO₁ hsim hm).2.2.2

/-- Lemma 1 (`lemma1`, infinite traces): `f(τ₁) | Γ_P = τ₁ | Γ_P`. -/
theorem lemma1_inf (hO₁ : O₁.IsDeterministic)
    (hsim : IsProgressiveForwardSimulation O₁ O₂ F lt)
    {τ₁ : ωSequence (ProdAct ActP Act₁ C R)} (hτ₁ : Trace.inf τ₁ ∈ (syncProd P O₁).Traces) :
    (Trace.inf (mapInf hO₁ hsim τ₁ hτ₁)).filterMap ProdAct.toProg? =
      (Trace.inf τ₁).filterMap ProdAct.toProg? := by
  apply Trace.filterMap_inf_eq_of_prefix_chain (g := fun n ↦ mapFin hsim (τ₁.take n))
  · exact mapFin_take_isPrefix_mapInf hO₁ hsim hτ₁
  · intro k
    obtain ⟨n, hn⟩ := mapFin_take_unbounded hO₁ hsim hτ₁ k
    exact ⟨n, Nat.le_of_lt hn⟩
  · intro n
    have htake : Trace.fin (τ₁.take n) ∈ (syncProd P O₁).Traces :=
      PointedLTS.mem_traces_of_isPrefix hτ₁ (by simp)
    exact lemma1_fin hO₁ hsim htake

/-- Lemma 1 (`lemma1`, `main.tex:476-478`): `f(σ₁) | Γ_P = σ₁ | Γ_P` for every finite or
infinite trace `σ₁ ∈ T(P × O₁, S₁)`. -/
theorem lemma1 (hO₁ : O₁.IsDeterministic)
    (hsim : IsProgressiveForwardSimulation O₁ O₂ F lt)
    {S₁ : Scheduler (ProdAct ActP Act₁ C R)}
    {t₁ : Trace (ProdAct ActP Act₁ C R)} (ht₁ : t₁ ∈ schedTraces (syncProd P O₁) S₁) :
    (mapTrace hO₁ hsim t₁ (mem_traces_of_mem_schedTraces ht₁)).filterMap ProdAct.toProg? =
      t₁.filterMap ProdAct.toProg? := by
  cases t₁ with
  | fin σ₁ =>
    simp only [mapTrace_fin, Trace.filterMap_fin]
    congr 1
    exact lemma1_fin hO₁ hsim (mem_traces_of_mem_schedTraces ht₁)
  | inf τ₁ =>
    exact lemma1_inf hO₁ hsim (mem_traces_of_mem_schedTraces ht₁)

/-- Lemma 2 (`lemma2`, `main.tex:489-494`): for two finite traces `σ₁, σ₁' ∈ T(P × O₁, S₁)`,
if `f(σ₁)` and `f(σ₁')` have the same `Γ_P`-actions, then one of `σ₁, σ₁'` is a prefix of the
other and the longer one adds only internal actions of `O₁`. -/
theorem lemma2 (hO₁ : O₁.IsDeterministic)
    (hsim : IsProgressiveForwardSimulation O₁ O₂ F lt)
    {S₁ : Scheduler (ProdAct ActP Act₁ C R)} (hS₁ : IsDeterministicScheduler S₁)
    {σ₁ σ₁' : List (ProdAct ActP Act₁ C R)}
    (hσ₁ : Trace.fin σ₁ ∈ schedTraces (syncProd P O₁) S₁)
    (hσ₁' : Trace.fin σ₁' ∈ schedTraces (syncProd P O₁) S₁)
    (heq : (mapFin hsim σ₁).filterMap ProdAct.toProg? =
      (mapFin hsim σ₁').filterMap ProdAct.toProg?) :
    (∃ r, σ₁' = σ₁ ++ r ∧ ∀ a ∈ r, ∃ o : Act₁, a = .obj o) ∨
    (∃ r, σ₁ = σ₁' ++ r ∧ ∀ a ∈ r, ∃ o : Act₁, a = .obj o) := by
  have hproj : σ₁.filterMap ProdAct.toProg? = σ₁'.filterMap ProdAct.toProg? := by
    rw [← lemma1_fin hO₁ hsim (mem_traces_of_mem_schedTraces hσ₁),
      ← lemma1_fin hO₁ hsim (mem_traces_of_mem_schedTraces hσ₁'), heq]
  have hagree : ∀ k (hk₁ : k < σ₁.length) (hk₂ : k < σ₁'.length), σ₁[k] = σ₁'[k] := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk₁ hk₂
      have htake : σ₁.take k = σ₁'.take k := by
        apply List.ext_getElem (by simp [Nat.le_of_lt hk₁, Nat.le_of_lt hk₂])
        intro j hj₁ hj₂
        simp only [List.getElem_take]
        have hjlt : j < k := by
          simp only [List.length_take, Nat.min_eq_left (Nat.le_of_lt hk₁)] at hj₁
          exact hj₁
        exact ih j hjlt (Nat.lt_trans hjlt hk₁) (Nat.lt_trans hjlt hk₂)
      have ha₁ : σ₁[k] ∈ S₁ (σ₁.take k) :=
        (isConsistent_fin_iff S₁ σ₁).mp (isConsistent_of_mem_schedTraces hσ₁) k hk₁
      have ha₂ : σ₁'[k] ∈ S₁ (σ₁.take k) := by
        rw [htake]
        exact (isConsistent_fin_iff S₁ σ₁').mp (isConsistent_of_mem_schedTraces hσ₁') k hk₂
      rcases hS₁.cases (σ₁.take k) with hprog | ⟨x, hx⟩
      · obtain ⟨p₁, hp₁⟩ := hprog σ₁[k] ha₁
        obtain ⟨p₂, hp₂⟩ := hprog σ₁'[k] ha₂
        have hpref₁ : (σ₁.take (k + 1)).filterMap ProdAct.toProg? <+:
            σ₁.filterMap ProdAct.toProg? :=
          Trace.filterMap_prefix_of_prefix (List.take_prefix (k + 1) σ₁)
        have hpref₂ : (σ₁'.take (k + 1)).filterMap ProdAct.toProg? <+:
            σ₁'.filterMap ProdAct.toProg? :=
          Trace.filterMap_prefix_of_prefix (List.take_prefix (k + 1) σ₁')
        rw [List.take_succ_eq_append_getElem hk₁, List.filterMap_append] at hpref₁
        rw [List.take_succ_eq_append_getElem hk₂, List.filterMap_append, ← htake, ← hproj] at hpref₂
        have h1 : (σ₁.take k).filterMap ProdAct.toProg? ++ [Sum.inl p₁] <+:
            σ₁.filterMap ProdAct.toProg? := by
          simpa [hp₁] using hpref₁
        have h2 : (σ₁.take k).filterMap ProdAct.toProg? ++ [Sum.inl p₂] <+:
            σ₁.filterMap ProdAct.toProg? := by
          simpa [hp₂] using hpref₂
        rcases h1 with ⟨r₁, hr₁⟩
        rcases h2 with ⟨r₂, hr₂⟩
        have hcancel : [Sum.inl p₁] ++ r₁ = [Sum.inl p₂] ++ r₂ := by
          have hcomb : (σ₁.take k).filterMap ProdAct.toProg? ++ ([Sum.inl p₁] ++ r₁) =
              (σ₁.take k).filterMap ProdAct.toProg? ++ ([Sum.inl p₂] ++ r₂) := by
            rw [← List.append_assoc, ← List.append_assoc, hr₁, hr₂]
          exact List.append_cancel_left hcomb
        simp only [List.cons_append, List.nil_append, List.cons.injEq, Sum.inl.injEq] at hcancel
        rw [hp₁, hp₂, hcancel.1]
      · rw [hx] at ha₁ ha₂
        simp only [Set.mem_singleton_iff] at ha₁ ha₂
        rw [ha₁, ha₂]
  have hobj_of_filterMap_nil :
      ∀ {r : List (ProdAct ActP Act₁ C R)},
        r.filterMap ProdAct.toProg? = [] → ∀ a ∈ r, ∃ o : Act₁, a = .obj o := by
    intro r hr a ha
    cases a with
    | prog p =>
      have hmem : Sum.inl p ∈ r.filterMap ProdAct.toProg? :=
        List.mem_filterMap.mpr ⟨.prog p, ha, ProdAct.toProg?_prog p⟩
      rw [hr] at hmem
      cases hmem
    | obj o => exact ⟨o, rfl⟩
    | cr c =>
      have hmem : Sum.inr c ∈ r.filterMap ProdAct.toProg? :=
        List.mem_filterMap.mpr ⟨.cr c, ha, ProdAct.toProg?_cr c⟩
      rw [hr] at hmem
      cases hmem
  rcases Nat.le_total σ₁.length σ₁'.length with hle | hle
  · left
    have hpre : σ₁' = σ₁ ++ σ₁'.drop σ₁.length := by
      apply List.ext_getElem (by simp [hle])
      intro k hk₁ hk₂
      by_cases hlt : k < σ₁.length
      · rw [List.getElem_append_left hlt]
        exact (hagree k hlt hk₁).symm
      · rw [List.getElem_append_right (Nat.le_of_not_lt hlt), List.getElem_drop]
        congr 1
        omega
    refine ⟨σ₁'.drop σ₁.length, hpre, ?_⟩
    apply hobj_of_filterMap_nil
    have hfilt : σ₁.filterMap ProdAct.toProg? ++ [] =
        σ₁.filterMap ProdAct.toProg? ++ (σ₁'.drop σ₁.length).filterMap ProdAct.toProg? := by
      rw [List.append_nil, ← List.filterMap_append, ← hpre]
      exact hproj
    exact (List.append_cancel_left hfilt).symm
  · right
    have hpre : σ₁ = σ₁' ++ σ₁.drop σ₁'.length := by
      apply List.ext_getElem (by simp [hle])
      intro k hk₁ hk₂
      by_cases hlt : k < σ₁'.length
      · rw [List.getElem_append_left hlt]
        exact hagree k hk₁ hlt
      · rw [List.getElem_append_right (Nat.le_of_not_lt hlt), List.getElem_drop]
        congr 1
        omega
    refine ⟨σ₁.drop σ₁'.length, hpre, ?_⟩
    apply hobj_of_filterMap_nil
    have hfilt : σ₁'.filterMap ProdAct.toProg? ++ [] =
        σ₁'.filterMap ProdAct.toProg? ++ (σ₁.drop σ₁'.length).filterMap ProdAct.toProg? := by
      rw [List.append_nil, ← List.filterMap_append, ← hpre]
      exact hproj.symm
    exact (List.append_cancel_left hfilt).symm

/-- Lemma 3 (`lemma3`, `main.tex:512-517`): for every finite prefix `σ₂` of `f(τ₁)`, there is a
unique index `n` such that `f(τ₁|_n) ⊑ σ₂ ⊏ f(τ₁|_n) · α` (equivalently `f(τ₁|_n) ⊑ σ₂ ⊏
f(τ₁|_{n+1})`) with `α = stepMap(...) ≠ ε`. -/
theorem lemma3 (hO₁ : O₁.IsDeterministic)
    (hsim : IsProgressiveForwardSimulation O₁ O₂ F lt)
    {τ₁ : ωSequence (ProdAct ActP Act₁ C R)}
    (hτ₁ : Trace.inf τ₁ ∈ (syncProd P O₁).Traces)
    {σ₂ : List (ProdAct ActP Act₂ C R)}
    (hpref : (Trace.fin σ₂).IsPrefix (.inf (mapInf hO₁ hsim τ₁ hτ₁))) :
    ∃! n : ℕ,
      let α := stepMap hsim (runFin hsim O₁.init O₂.init (τ₁.take n)).2.1 (τ₁ n)
        (runFin hsim O₁.init O₂.init (τ₁.take n)).2.2
      mapFin hsim (τ₁.take n) <+: σ₂ ∧
      (Trace.fin σ₂).ProperPrefix (.fin (mapFin hsim (τ₁.take n) ++ α)) ∧
      α ≠ [] := by
  classical
  have hunb := mapFin_take_unbounded hO₁ hsim hτ₁ σ₂.length
  set k := Nat.find hunb
  have hk : σ₂.length < (mapFin hsim (τ₁.take k)).length := Nat.find_spec hunb
  have hkpos : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    rw [hk0] at hk
    simp at hk
  set n := k - 1
  have hkn : k = n + 1 := by omega
  have hnle : (mapFin hsim (τ₁.take n)).length ≤ σ₂.length := by
    have hmin := Nat.find_min hunb (show n < k by omega)
    omega
  have hsucc : mapFin hsim (τ₁.take (n + 1)) =
      mapFin hsim (τ₁.take n) ++
        stepMap hsim (runFin hsim O₁.init O₂.init (τ₁.take n)).2.1 (τ₁ n)
          (runFin hsim O₁.init O₂.init (τ₁.take n)).2.2 := by
    rw [ωSequence.take_succ', mapFin_append_singleton]
  have hnlt : σ₂.length < (mapFin hsim (τ₁.take (n + 1))).length := by
    rwa [← hkn]
  refine ⟨n, ?_, ?_⟩
  · dsimp only
    refine ⟨?_, ?_, ?_⟩
    · exact Trace.isPrefix_of_length_le_of_inf
        (mapFin_take_isPrefix_mapInf hO₁ hsim hτ₁ n) hpref hnle
    · rw [Trace.properPrefix_iff, ← hsucc]
      refine ⟨?_, ?_⟩
      · rw [Trace.isPrefix_fin_fin]
        exact Trace.isPrefix_of_length_le_of_inf hpref
          (mapFin_take_isPrefix_mapInf hO₁ hsim hτ₁ (n + 1)) (Nat.le_of_lt hnlt)
      · intro heq
        injection heq with hlist
        have := congrArg List.length hlist
        omega
    · intro hnil
      rw [hsucc, hnil, List.append_nil] at hnlt
      omega
  · intro m hm
    dsimp only at hm
    obtain ⟨hmle, hmprop, _⟩ := hm
    rw [Trace.properPrefix_iff, Trace.isPrefix_fin_fin] at hmprop
    have hm1 : (mapFin hsim (τ₁.take m)).length ≤ σ₂.length := hmle.length_le
    have hm2 : σ₂.length < (mapFin hsim (τ₁.take (m + 1))).length := by
      have hsuccm : mapFin hsim (τ₁.take (m + 1)) =
          mapFin hsim (τ₁.take m) ++
            stepMap hsim (runFin hsim O₁.init O₂.init (τ₁.take m)).2.1 (τ₁ m)
              (runFin hsim O₁.init O₂.init (τ₁.take m)).2.2 := by
        rw [ωSequence.take_succ', mapFin_append_singleton]
      rw [hsuccm]
      rcases Nat.eq_or_lt_of_le hmprop.1.length_le with heq | hlt
      · exfalso
        apply hmprop.2
        congr 1
        rcases hmprop.1 with ⟨r, hr⟩
        have hrlen : r.length = 0 := by
          have := congrArg List.length hr
          rw [List.length_append] at this
          omega
        have hrnil : r = [] := List.eq_nil_of_length_eq_zero hrlen
        simpa [hrnil] using hr
      · exact hlt
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hmono := (mapFin_prefix_of_prefix hsim
        (ωSequence.take_prefix_take_left (m + 1) n τ₁ hlt)).length_le
      omega
    · have hmono := (mapFin_prefix_of_prefix hsim
        (ωSequence.take_prefix_take_left (n + 1) m τ₁ hgt)).length_le
      omega

/-- Helper: minimal index `m` such that `σ₂ <+: f(τ₁|_m)`, proving `τ₁|_m = τ₁'|_m` for any
two traces `τ₁, τ₁' ∈ T(P × O₁, S₁)` whose images share the finite prefix `σ₂`. -/
theorem lemma4_minimal (hO₁ : O₁.IsDeterministic)
    (hsim : IsProgressiveForwardSimulation O₁ O₂ F lt)
    {S₁ : Scheduler (ProdAct ActP Act₁ C R)} (hS₁ : IsDeterministicScheduler S₁)
    {τ₁ τ₁' : ωSequence (ProdAct ActP Act₁ C R)}
    (hτ₁ : Trace.inf τ₁ ∈ schedTraces (syncProd P O₁) S₁)
    (hτ₁' : Trace.inf τ₁' ∈ schedTraces (syncProd P O₁) S₁)
    {σ₂ : List (ProdAct ActP Act₂ C R)}
    (hp₁ : (Trace.fin σ₂).IsPrefix (.inf (mapInf hO₁ hsim τ₁ (mem_traces_of_mem_schedTraces hτ₁))))
    (hp₂ : (Trace.fin σ₂).IsPrefix
      (.inf (mapInf hO₁ hsim τ₁' (mem_traces_of_mem_schedTraces hτ₁')))) :
    ∃ m : ℕ,
      τ₁.take m = τ₁'.take m ∧
      σ₂ <+: mapFin hsim (τ₁.take m) ∧
      ∀ j < m, (mapFin hsim (τ₁.take j)).length < σ₂.length := by
  classical
  have htr₁ := mem_traces_of_mem_schedTraces hτ₁
  have htr₁' := mem_traces_of_mem_schedTraces hτ₁'
  have hc₁ := isConsistent_of_mem_schedTraces hτ₁
  have hc₁' := isConsistent_of_mem_schedTraces hτ₁'
  have hex : ∃ m, σ₂.length ≤ (mapFin hsim (τ₁.take m)).length := by
    obtain ⟨m, hm⟩ := mapFin_take_unbounded hO₁ hsim htr₁ σ₂.length
    exact ⟨m, Nat.le_of_lt hm⟩
  set m := Nat.find hex
  have hm : σ₂.length ≤ (mapFin hsim (τ₁.take m)).length := Nat.find_spec hex
  have hmin : ∀ j < m, (mapFin hsim (τ₁.take j)).length < σ₂.length := by
    intro j hj
    exact Nat.lt_of_not_ge (Nat.find_min hex hj)
  have htake_eq : ∀ j ≤ m, τ₁.take j = τ₁'.take j := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hjEq : τ₁.take j = τ₁'.take j := ih (Nat.le_of_succ_le hj)
      have hjlt : (mapFin hsim (τ₁.take j)).length < σ₂.length := hmin j hj
      have ha₁ : τ₁ j ∈ S₁ (τ₁.take j) := (isConsistent_inf_iff S₁ τ₁).mp hc₁ j
      have ha₂ : τ₁' j ∈ S₁ (τ₁.take j) := by
        rw [hjEq]
        exact (isConsistent_inf_iff S₁ τ₁').mp hc₁' j
      have hstepEq : τ₁ j = τ₁' j := by
        rcases hS₁.cases (τ₁.take j) with hprog | ⟨x, hx⟩
        · obtain ⟨p₁, hp1⟩ := hprog (τ₁ j) ha₁
          obtain ⟨p₂, hp2⟩ := hprog (τ₁' j) ha₂
          have hnext₁ : mapFin hsim (τ₁.take (j + 1)) =
              mapFin hsim (τ₁.take j) ++ [.prog p₁] := by
            rw [ωSequence.take_succ', mapFin_append_singleton, hp1, stepMap_prog]
          have hnext₂ : mapFin hsim (τ₁'.take (j + 1)) =
              mapFin hsim (τ₁.take j) ++ [.prog p₂] := by
            rw [ωSequence.take_succ', mapFin_append_singleton, ← hjEq, hp2, stepMap_prog]
          set idx := (mapFin hsim (τ₁.take j)).length
          have hidx₁ : idx < (mapFin hsim (τ₁.take (j + 1))).length := by
            rw [hnext₁, List.length_append, List.length_singleton]
            exact Nat.lt_succ_self idx
          have hidx₂ : idx < (mapFin hsim (τ₁'.take (j + 1))).length := by
            rw [hnext₂, List.length_append, List.length_singleton]
            exact Nat.lt_succ_self idx
          have hg₁ : mapInf hO₁ hsim τ₁ htr₁ idx = .prog p₁ := by
            rw [mapInf_get_eq hO₁ hsim htr₁ hidx₁]
            simp [hnext₁, idx]
          have hg₂ : mapInf hO₁ hsim τ₁' htr₁' idx = .prog p₂ := by
            rw [mapInf_get_eq hO₁ hsim htr₁' hidx₂]
            simp [hnext₂, idx]
          have hs₁ : mapInf hO₁ hsim τ₁ htr₁ idx = σ₂[idx]'hjlt :=
            Trace.isPrefix_fin_inf_iff_forall.mp hp₁ idx hjlt
          have hs₂ : mapInf hO₁ hsim τ₁' htr₁' idx = σ₂[idx]'hjlt :=
            Trace.isPrefix_fin_inf_iff_forall.mp hp₂ idx hjlt
          have hpp : ProdAct.prog p₁ = (ProdAct.prog p₂ : ProdAct ActP Act₂ C R) := by
            rw [← hg₁, ← hg₂, hs₁, hs₂]
          injection hpp with hpEq
          rw [hp1, hp2, hpEq]
        · rw [hx] at ha₁ ha₂
          simp only [Set.mem_singleton_iff] at ha₁ ha₂
          rw [ha₁, ha₂]
      rw [ωSequence.take_succ', ωSequence.take_succ', hjEq, hstepEq]
  refine ⟨m, htake_eq m (Nat.le_refl m), ?_, hmin⟩
  exact Trace.isPrefix_of_length_le_of_inf hp₁ (mapFin_take_isPrefix_mapInf hO₁ hsim htr₁ m) hm

/-- Lemma 4 (`lemma4`, `main.tex:531-536`): if `σ₂` is a finite prefix of both `f(τ₁)` and
`f(τ₁')` for `τ₁, τ₁' ∈ T(P × O₁, S₁)`, then there exists `m` such that `τ₁|_m = τ₁'|_m` and
`σ₂ ⊑ f(τ₁|_m)`. -/
theorem lemma4 (hO₁ : O₁.IsDeterministic)
    (hsim : IsProgressiveForwardSimulation O₁ O₂ F lt)
    {S₁ : Scheduler (ProdAct ActP Act₁ C R)} (hS₁ : IsDeterministicScheduler S₁)
    {τ₁ τ₁' : ωSequence (ProdAct ActP Act₁ C R)}
    (hτ₁ : Trace.inf τ₁ ∈ schedTraces (syncProd P O₁) S₁)
    (hτ₁' : Trace.inf τ₁' ∈ schedTraces (syncProd P O₁) S₁)
    {σ₂ : List (ProdAct ActP Act₂ C R)}
    (hp₁ : (Trace.fin σ₂).IsPrefix (.inf (mapInf hO₁ hsim τ₁ (mem_traces_of_mem_schedTraces hτ₁))))
    (hp₂ : (Trace.fin σ₂).IsPrefix
      (.inf (mapInf hO₁ hsim τ₁' (mem_traces_of_mem_schedTraces hτ₁')))) :
    ∃ m : ℕ, τ₁.take m = τ₁'.take m ∧ σ₂ <+: mapFin hsim (τ₁.take m) := by
  obtain ⟨m, h1, h2, _⟩ := lemma4_minimal hO₁ hsim hS₁ hτ₁ hτ₁' hp₁ hp₂
  exact ⟨m, h1, h2⟩

/-- Strengthening of Lemma 4 across stuttering steps: if `σ₂` is a finite prefix of both `f(τ₁)`
and `f(τ₁')`, and `n` is the unique index of Lemma 3 for `τ₁` and `σ₂`, then `τ₁|_n = τ₁'|_n`
(and moreover if `f(τ₁|_n) ≠ σ₂`, then also `τ₁ n = τ₁' n`). -/
theorem lemma4_at_lemma3_index (hO₁ : O₁.IsDeterministic)
    (hsim : IsProgressiveForwardSimulation O₁ O₂ F lt)
    {S₁ : Scheduler (ProdAct ActP Act₁ C R)} (hS₁ : IsDeterministicScheduler S₁)
    {τ₁ τ₁' : ωSequence (ProdAct ActP Act₁ C R)}
    (hτ₁ : Trace.inf τ₁ ∈ schedTraces (syncProd P O₁) S₁)
    (hτ₁' : Trace.inf τ₁' ∈ schedTraces (syncProd P O₁) S₁)
    {σ₂ : List (ProdAct ActP Act₂ C R)}
    (hp₁ : (Trace.fin σ₂).IsPrefix (.inf (mapInf hO₁ hsim τ₁ (mem_traces_of_mem_schedTraces hτ₁))))
    (hp₂ : (Trace.fin σ₂).IsPrefix
      (.inf (mapInf hO₁ hsim τ₁' (mem_traces_of_mem_schedTraces hτ₁'))))
    {n : ℕ}
    (hnle : (mapFin hsim (τ₁.take n)).length ≤ σ₂.length)
    (hnlt : σ₂.length < (mapFin hsim (τ₁.take (n + 1))).length) :
    τ₁.take n = τ₁'.take n ∧
      ((mapFin hsim (τ₁.take n)).length < σ₂.length → τ₁ n = τ₁' n) := by
  have hc₁ := isConsistent_of_mem_schedTraces hτ₁
  have hc₁' := isConsistent_of_mem_schedTraces hτ₁'
  obtain ⟨m, hmEq, hmPref, hmMin⟩ := lemma4_minimal hO₁ hsim hS₁ hτ₁ hτ₁' hp₁ hp₂
  have hm_le_succ : m ≤ n + 1 := by
    by_contra hgt
    have h1 := hmMin (n + 1) (Nat.lt_of_not_ge hgt)
    omega
  rcases Nat.eq_or_lt_of_le hm_le_succ with rfl | hm_lt_succ
  · have htn : τ₁.take n = τ₁'.take n := by
      have h1 := congrArg (List.take n) hmEq
      simpa [Nat.min_eq_right (Nat.le_succ n)] using h1
    have hact : τ₁ n = τ₁' n := by
      rw [ωSequence.take_succ', ωSequence.take_succ', htn] at hmEq
      have h2 := List.append_cancel_left hmEq
      simpa using h2
    exact ⟨htn, fun _ ↦ hact⟩
  · have hm_le_n : m ≤ n := Nat.lt_succ_iff.mp hm_lt_succ
    have hlen_m_eq : (mapFin hsim (τ₁.take n)).length = σ₂.length := by
      have hmono := (mapFin_prefix_of_prefix hsim
        (ωSequence.take_prefix_take_left m n τ₁ hm_le_n)).length_le
      have hmlen : σ₂.length ≤ (mapFin hsim (τ₁.take m)).length := hmPref.length_le
      omega
    have hstep_to_n : ∀ j, m ≤ j → j ≤ n → τ₁.take j = τ₁'.take j := by
      intro j hmj
      induction j with
      | zero =>
        intro _
        simp
      | succ j ih =>
        intro hj_le_n
        rcases Nat.eq_or_lt_of_le hmj with rfl | hmj_lt
        · exact hmEq
        · have hjEq : τ₁.take j = τ₁'.take j :=
            ih (Nat.lt_succ_iff.mp hmj_lt) (Nat.le_of_succ_le hj_le_n)
          have hlen_j : (mapFin hsim (τ₁.take j)).length = σ₂.length := by
            have h1 := (mapFin_prefix_of_prefix hsim
              (ωSequence.take_prefix_take_left m j τ₁ (Nat.lt_succ_iff.mp hmj_lt))).length_le
            have h2 := (mapFin_prefix_of_prefix hsim
              (ωSequence.take_prefix_take_left j n τ₁ (Nat.le_of_succ_le hj_le_n))).length_le
            have h3 := hmPref.length_le
            omega
          have hlen_j1 : (mapFin hsim (τ₁.take (j + 1))).length = σ₂.length := by
            have h1 := (mapFin_prefix_of_prefix hsim
              (ωSequence.take_prefix_take_left m (j + 1) τ₁ hmj)).length_le
            have h2 := (mapFin_prefix_of_prefix hsim
              (ωSequence.take_prefix_take_left (j + 1) n τ₁ hj_le_n)).length_le
            have h3 := hmPref.length_le
            omega
          have hnot_prog : ∀ p : ActP, τ₁ j ≠ .prog p := by
            intro p hp
            have hsuccj : mapFin hsim (τ₁.take (j + 1)) =
                mapFin hsim (τ₁.take j) ++ [.prog p] := by
              rw [ωSequence.take_succ', mapFin_append_singleton, hp, stepMap_prog]
            have := congrArg List.length hsuccj
            rw [List.length_append, List.length_singleton] at this
            omega
          have hsing := hS₁.eq_singleton_of_not_prog
            ((isConsistent_inf_iff S₁ τ₁).mp hc₁ j) hnot_prog
          have ha₂ : τ₁' j ∈ S₁ (τ₁.take j) := by
            rw [hjEq]
            exact (isConsistent_inf_iff S₁ τ₁').mp hc₁' j
          rw [hsing, Set.mem_singleton_iff] at ha₂
          rw [ωSequence.take_succ', ωSequence.take_succ', hjEq, ha₂]
    refine ⟨hstep_to_n n hm_le_n (Nat.le_refl n), ?_⟩
    intro hlt
    omega

end InfiniteAndLemmas

end Papers.arxiv_2107_14509
