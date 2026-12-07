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
public import Cslib.Foundations.Semantics.LTS.Basic
public import Cslib.Foundations.Semantics.LTS.HasTau
public import Papers.arxiv_2202_11570.Logic

import Cslib.Foundations.Data.OmegaSequence.Init

/-!
# Regular Monitors and sHML Monitor Synthesis

Formalizes the regular monitor language (`main.tex:323`), its labelled transition system and
trace-instrumentation semantics (`main.tex:534-538, 553`), and the monitor synthesis function
`m(-)` for `sHML` (`main.tex:584`, Aceto et al., POPL 2019), proved unconditionally sound and
violation-complete under standard Lean axioms.

## Main definitions

- `Papers.arxiv_2202_11570.Verdict`: Monitor verdicts `yes`, `no`, and `end`.
- `Papers.arxiv_2202_11570.RegMon`: Regular monitor syntax (`main.tex:323`).
- `Papers.arxiv_2202_11570.MonLabel`, `Papers.arxiv_2202_11570.regMonLTS`, and
  `Papers.arxiv_2202_11570.regInstrLTS`: Operational semantics of regular monitors and their
  single-trace instrumentation as `Cslib.LTS` instances with `Cslib.HasTau`.
- `Papers.arxiv_2202_11570.regSyn`: Regular monitor synthesis `m(-)` for `sHML`.

## Main results

- `Papers.arxiv_2202_11570.RegMon.exists_act_step_of_guarded`: Every closed guarded regular
  monitor can reach a `τ`-normal form and observe the head event of any infinite trace.
- `Papers.arxiv_2202_11570.regSyn_never_accepts`: Synthesized `sHML` monitors never emit `yes`.
- `Papers.arxiv_2202_11570.regSyn_sound_reject`: Soundness of `regSyn` for closed `sHML`.
- `Papers.arxiv_2202_11570.regSyn_violationComplete`: Violation completeness of `regSyn` for
  closed `sHML`.
-/

public section

namespace Papers.arxiv_2202_11570

open Cslib

universe u v

/-- The three verdicts a regular or circuit monitor can reach: `yes`, `no`, or `end`. -/
inductive Verdict : Type where
  /-- Acceptance verdict `yes`. -/
  | yes
  /-- Rejection verdict `no`. -/
  | no
  /-- Inconclusive termination verdict `end`. -/
  | endV
  deriving DecidableEq, Repr

/-- Syntax of regular monitors (`main.tex:323`):
`m ::= yes | no | end | a.m | m + n | rec x. m | x`. -/
inductive RegMon (Act : Type u) (Var : Type v) : Type (max u v) where
  /-- A verdict state `yes`, `no`, or `end`. -/
  | verdict (v : Verdict)
  /-- Action prefix `a.m`. -/
  | act (a : Act) (m : RegMon Act Var)
  /-- Nondeterministic choice `m₁ + m₂`. -/
  | choice (m₁ m₂ : RegMon Act Var)
  /-- Recursive binder `rec x. m`. -/
  | fix (x : Var) (m : RegMon Act Var)
  /-- Recursion variable `x`. -/
  | var (x : Var)
  deriving DecidableEq, Repr

/-- Transition labels for regular monitors: internal step `τ` or observed action `a ∈ Act`. -/
inductive MonLabel (Act : Type u) : Type u where
  /-- Silent / internal unfolding transition `τ`. -/
  | tau
  /-- Visible action transition `a ∈ Act`. -/
  | act (a : Act)
  deriving DecidableEq, Repr

/-- `MonLabel` carries the canonical silent action `τ` for `Cslib.HasTau`. -/
instance instHasTauMonLabel {Act : Type u} : HasTau (MonLabel Act) where
  τ := .tau

namespace RegMon

variable {Act : Type u} {Var : Type v}

/-- Free recursion variables of a regular monitor. -/
def freeVars : RegMon Act Var → Set Var
  | .verdict _ => ∅
  | .act _ m => freeVars m
  | .choice m₁ m₂ => freeVars m₁ ∪ freeVars m₂
  | .fix x m => freeVars m \ {x}
  | .var x => {x}

/-- Free variables of a verdict. -/
@[simp] theorem freeVars_verdict (v : Verdict) :
    (RegMon.verdict (Act := Act) (Var := Var) v).freeVars = ∅ := by rfl

/-- Free variables of an action prefix. -/
@[simp] theorem freeVars_act (a : Act) (m : RegMon Act Var) :
    (RegMon.act a m).freeVars = m.freeVars := by rfl

/-- Free variables of a choice. -/
@[simp] theorem freeVars_choice (m₁ m₂ : RegMon Act Var) :
    (RegMon.choice m₁ m₂).freeVars = m₁.freeVars ∪ m₂.freeVars := by rfl

/-- Free variables of a `rec` binder. -/
@[simp] theorem freeVars_fix (x : Var) (m : RegMon Act Var) :
    (RegMon.fix x m).freeVars = m.freeVars \ {x} := by rfl

/-- Free variables of a variable. -/
@[simp] theorem freeVars_var (x : Var) :
    (RegMon.var (Act := Act) x).freeVars = {x} := by rfl

/-- A regular monitor is closed when it has no free recursion variables. -/
def IsClosed (m : RegMon Act Var) : Prop :=
  m.freeVars = ∅

/-- Verdicts are closed. -/
@[simp] theorem isClosed_verdict (v : Verdict) :
    (RegMon.verdict (Act := Act) (Var := Var) v).IsClosed := by rfl

/-- Action prefix preserves closedness. -/
@[simp] theorem isClosed_act_iff {a : Act} {m : RegMon Act Var} :
    (RegMon.act a m).IsClosed ↔ m.IsClosed := by rfl

/-- Choice is closed iff both branches are closed. -/
theorem isClosed_choice_iff {m₁ m₂ : RegMon Act Var} :
    (RegMon.choice m₁ m₂).IsClosed ↔ m₁.IsClosed ∧ m₂.IsClosed := by
  simp [IsClosed, Set.union_empty_iff]

/-- `rec x. m` is closed iff every free variable of `m` equals `x`. -/
theorem isClosed_fix_iff {x : Var} {m : RegMon Act Var} :
    (RegMon.fix x m).IsClosed ↔ m.freeVars ⊆ {x} := by
  simp [IsClosed, Set.sdiff_eq_empty]

/-- Predicate expressing that `x` occurs free and unguarded (not beneath an action prefix)
in a regular monitor. -/
def HasUnguardedVar (x : Var) : RegMon Act Var → Prop
  | .verdict _ => False
  | .act _ _ => False
  | .choice m₁ m₂ => HasUnguardedVar x m₁ ∨ HasUnguardedVar x m₂
  | .fix y m => y ≠ x ∧ HasUnguardedVar x m
  | .var y => y = x

/-- Every unguarded variable occurrence in a regular monitor is free. -/
theorem mem_freeVars_of_hasUnguardedVar {x : Var} {m : RegMon Act Var}
    (h : m.HasUnguardedVar x) : x ∈ m.freeVars := by
  induction m with
  | verdict _ | act _ _ => exact False.elim h
  | var y => exact h.symm
  | choice m₁ m₂ ih₁ ih₂ =>
    rcases h with h₁ | h₂
    · exact Or.inl (ih₁ h₁)
    · exact Or.inr (ih₂ h₂)
  | fix y m ih =>
    exact ⟨ih h.2, fun hxy ↦ h.1 hxy.symm⟩

/-- A regular monitor is guarded when every bound recursion variable `x` in `rec x. m` occurs
only beneath an action prefix `a._`. -/
def IsGuarded : RegMon Act Var → Prop
  | .verdict _ => True
  | .act _ m => IsGuarded m
  | .choice m₁ m₂ => IsGuarded m₁ ∧ IsGuarded m₂
  | .fix x m => ¬ HasUnguardedVar x m ∧ IsGuarded m
  | .var _ => True

/-- Verdicts are guarded. -/
@[simp] theorem isGuarded_verdict (v : Verdict) :
    (RegMon.verdict (Act := Act) (Var := Var) v).IsGuarded := by trivial

/-- Action prefix preserves guardedness. -/
@[simp] theorem isGuarded_act_iff {a : Act} {m : RegMon Act Var} :
    (RegMon.act a m).IsGuarded ↔ m.IsGuarded := by rfl

/-- Choice guardedness characterization. -/
theorem isGuarded_choice_iff {m₁ m₂ : RegMon Act Var} :
    (RegMon.choice m₁ m₂).IsGuarded ↔ m₁.IsGuarded ∧ m₂.IsGuarded := by rfl

/-- Recursion guardedness characterization. -/
theorem isGuarded_fix_iff {x : Var} {m : RegMon Act Var} :
    (RegMon.fix x m).IsGuarded ↔ ¬ m.HasUnguardedVar x ∧ m.IsGuarded := by rfl

/-- Number of unguarded `rec` constructors at top level (measure strictly decreasing along
`τ`-transitions of guarded monitors). -/
def unguardedRecs : RegMon Act Var → ℕ
  | .verdict _ => 0
  | .act _ _ => 0
  | .choice m₁ m₂ => unguardedRecs m₁ + unguardedRecs m₂
  | .fix _ m => unguardedRecs m + 1
  | .var _ => 0

/-- Single-variable syntactic substitution `m[e / x]` (capture-free when `e` is closed). -/
noncomputable def subst (x : Var) (e : RegMon Act Var) : RegMon Act Var → RegMon Act Var
  | .verdict v => .verdict v
  | .act a m => .act a (subst x e m)
  | .choice m₁ m₂ => .choice (subst x e m₁) (subst x e m₂)
  | .fix y m => by
      classical
      exact if y = x then .fix y m else .fix y (subst x e m)
  | .var y => by
      classical
      exact if y = x then e else .var y

/-- Substitution into a verdict. -/
@[simp] theorem subst_verdict (x : Var) (e : RegMon Act Var) (v : Verdict) :
    subst x e (.verdict v) = .verdict v := by rfl

/-- Substitution into an action prefix. -/
@[simp] theorem subst_act (x : Var) (e : RegMon Act Var) (a : Act) (m : RegMon Act Var) :
    subst x e (.act a m) = .act a (subst x e m) := by rfl

/-- Substitution into a choice. -/
@[simp] theorem subst_choice (x : Var) (e m₁ m₂ : RegMon Act Var) :
    subst x e (.choice m₁ m₂) = .choice (subst x e m₁) (subst x e m₂) := by rfl

/-- Substitution into the target variable. -/
@[simp] theorem subst_var_self (x : Var) (e : RegMon Act Var) :
    subst x e (.var x) = e := by
  classical
  simp [subst]

/-- Substitution into a distinct variable. -/
theorem subst_var_ne {x y : Var} (h : y ≠ x) (e : RegMon Act Var) :
    subst x e (.var y) = .var y := by
  classical
  simp [subst, h]

/-- Substitution into a shadowed `rec` binder. -/
@[simp] theorem subst_fix_self (x : Var) (e m : RegMon Act Var) :
    subst x e (.fix x m) = .fix x m := by
  classical
  simp [subst]

/-- Substitution into a non-shadowing `rec` binder. -/
theorem subst_fix_ne {x y : Var} (h : y ≠ x) (e m : RegMon Act Var) :
    subst x e (.fix y m) = .fix y (subst x e m) := by
  classical
  simp [subst, h]

/-- Substitution for a non-free variable is the identity. -/
theorem subst_eq_self_of_not_mem_freeVars {x : Var} {e m : RegMon Act Var}
    (hx : x ∉ m.freeVars) : subst x e m = m := by
  induction m with
  | verdict _ => rfl
  | act a m ih =>
    simp only [subst_act]
    exact congrArg (RegMon.act a) (ih hx)
  | choice m₁ m₂ ih₁ ih₂ =>
    simp only [subst_choice]
    exact congrArg₂ RegMon.choice (ih₁ fun h ↦ hx (Or.inl h)) (ih₂ fun h ↦ hx (Or.inr h))
  | var y =>
    have hyx : y ≠ x := fun h ↦ hx (h ▸ rfl)
    exact subst_var_ne hyx e
  | fix y m ih =>
    by_cases hyx : y = x
    · subst hyx
      exact subst_fix_self y e m
    · rw [subst_fix_ne hyx]
      exact congrArg (RegMon.fix y) (ih fun h ↦ hx ⟨h, fun h' ↦ hyx h'.symm⟩)

/-- Substituting a closed monitor removes `x` from `freeVars`. -/
theorem freeVars_subst_of_isClosed {x : Var} {e m : RegMon Act Var} (he : e.IsClosed) :
    (subst x e m).freeVars = m.freeVars \ {x} := by
  induction m with
  | verdict _ => simp
  | var y =>
    by_cases hy : y = x
    · subst hy
      simpa [IsClosed] using he
    · ext z
      simp only [subst_var_ne hy, freeVars_var, Set.mem_sdiff, Set.mem_singleton_iff]
      exact ⟨fun hzy ↦ ⟨hzy, hzy ▸ hy⟩, fun h ↦ h.1⟩
  | act a m ih => simp [ih]
  | choice m₁ m₂ ih₁ ih₂ => simp [ih₁, ih₂, Set.union_sdiff_distrib]
  | fix y m ih =>
    by_cases hy : y = x
    · subst hy; ext z; simp
    · ext z
      simp only [subst_fix_ne hy, freeVars_fix, ih, Set.mem_sdiff, Set.mem_singleton_iff]
      tauto

/-- Substituting a closed monitor preserves non-occurrence of unguarded variables. -/
theorem not_hasUnguardedVar_subst_of_isClosed {x y : Var} {e m : RegMon Act Var}
    (he : e.IsClosed) (hm : ¬ m.HasUnguardedVar y) :
    ¬ (subst x e m).HasUnguardedVar y := by
  induction m with
  | verdict _ | act _ _ => exact not_false
  | var z =>
    by_cases hzx : z = x
    · subst hzx
      rw [subst_var_self]
      intro h
      have hmem := mem_freeVars_of_hasUnguardedVar h
      rw [he] at hmem
      exact hmem
    · rw [subst_var_ne hzx]
      exact hm
  | choice m₁ m₂ ih₁ ih₂ =>
    rintro (h₁ | h₂)
    · exact ih₁ (fun h ↦ hm (Or.inl h)) h₁
    · exact ih₂ (fun h ↦ hm (Or.inr h)) h₂
  | fix z m ih =>
    by_cases hzx : z = x
    · subst hzx
      rw [subst_fix_self]
      exact hm
    · rw [subst_fix_ne hzx]
      rintro ⟨hzy, hu⟩
      exact ih (fun h ↦ hm ⟨hzy, h⟩) hu

/-- Substituting a closed guarded monitor into a guarded monitor preserves guardedness. -/
theorem isGuarded_subst_of_isClosed {x : Var} {e m : RegMon Act Var}
    (heClosed : e.IsClosed) (heGuarded : e.IsGuarded) (hm : m.IsGuarded) :
    (subst x e m).IsGuarded := by
  induction m with
  | verdict _ => trivial
  | act a m ih => exact ih hm
  | var y =>
    by_cases hyx : y = x
    · subst hyx; simpa using heGuarded
    · rw [subst_var_ne hyx]; trivial
  | choice m₁ m₂ ih₁ ih₂ =>
    exact ⟨ih₁ hm.1, ih₂ hm.2⟩
  | fix y m ih =>
    by_cases hyx : y = x
    · subst hyx
      rw [subst_fix_self]
      exact hm
    · rw [subst_fix_ne hyx]
      exact ⟨not_hasUnguardedVar_subst_of_isClosed heClosed hm.1, ih hm.2⟩

/-- Substituting for a variable with no unguarded occurrences does not change `unguardedRecs`. -/
theorem unguardedRecs_subst_of_not_hasUnguardedVar {x : Var} {e m : RegMon Act Var}
    (hx : ¬ m.HasUnguardedVar x) : (subst x e m).unguardedRecs = m.unguardedRecs := by
  induction m with
  | verdict _ | act _ _ => rfl
  | var y =>
    have hyx : y ≠ x := hx
    rw [subst_var_ne hyx]
  | choice m₁ m₂ ih₁ ih₂ =>
    simp only [subst_choice, unguardedRecs]
    rw [ih₁ (fun h ↦ hx (Or.inl h)), ih₂ (fun h ↦ hx (Or.inr h))]
  | fix y m ih =>
    by_cases hyx : y = x
    · subst hyx
      rw [subst_fix_self]
    · rw [subst_fix_ne hyx]
      simp only [unguardedRecs]
      rw [ih (fun h ↦ hx ⟨hyx, h⟩)]

/-- Remove variable `x` from a monitor substitution environment (mapping `x` back to `.var x`). -/
noncomputable def eraseSubst (σ : Var → RegMon Act Var) (x : Var) : Var → RegMon Act Var :=
  fun z ↦ by
    classical
    exact if z = x then .var x else σ z

/-- Update a monitor substitution environment at `x`. -/
noncomputable def updateSubst (σ : Var → RegMon Act Var) (x : Var) (e : RegMon Act Var) :
    Var → RegMon Act Var :=
  fun z ↦ by
    classical
    exact if z = x then e else σ z

/-- Simultaneous substitution of free variables of a regular monitor by an environment `σ`. -/
noncomputable def substEnv (σ : Var → RegMon Act Var) : RegMon Act Var → RegMon Act Var
  | .verdict v => .verdict v
  | .act a m => .act a (substEnv σ m)
  | .choice m₁ m₂ => .choice (substEnv σ m₁) (substEnv σ m₂)
  | .fix y m => .fix y (substEnv (eraseSubst σ y) m)
  | .var y => σ y

/-- `substEnv` agrees for environments agreeing on all free variables. -/
theorem substEnv_congr {σ₁ σ₂ : Var → RegMon Act Var} {m : RegMon Act Var}
    (h : ∀ x ∈ m.freeVars, σ₁ x = σ₂ x) : substEnv σ₁ m = substEnv σ₂ m := by
  induction m generalizing σ₁ σ₂ with
  | verdict _ => rfl
  | var y => exact h y rfl
  | act a m ih => exact congrArg (RegMon.act a) (ih h)
  | choice m₁ m₂ ih₁ ih₂ =>
    exact congrArg₂ RegMon.choice
      (ih₁ fun x hx ↦ h x (Or.inl hx)) (ih₂ fun x hx ↦ h x (Or.inr hx))
  | fix y m ih =>
    apply congrArg (RegMon.fix y)
    apply ih
    intro z hz
    classical
    by_cases hzy : z = y
    · subst hzy; simp [eraseSubst]
    · simp [eraseSubst, hzy, h z ⟨hz, hzy⟩]

/-- Simultaneous substitution on a closed monitor is the identity. -/
theorem substEnv_of_isClosed (σ : Var → RegMon Act Var) {m : RegMon Act Var}
    (hm : m.IsClosed) : substEnv σ m = m := by
  have h1 : substEnv σ m = substEnv RegMon.var m :=
    substEnv_congr fun _ hx ↦ by rw [hm] at hx; exact False.elim hx
  rw [h1]
  clear h1 hm σ
  suffices h : ∀ (σ : Var → RegMon Act Var) (m : RegMon Act Var),
      (∀ z ∈ m.freeVars, σ z = .var z) → substEnv σ m = m from
    h RegMon.var m (fun _ _ ↦ rfl)
  intro σ m hσ
  induction m generalizing σ with
  | verdict _ => rfl
  | var y => exact hσ y rfl
  | act a m ih => exact congrArg (RegMon.act a) (ih σ hσ)
  | choice m₁ m₂ ih₁ ih₂ =>
    exact congrArg₂ RegMon.choice
      (ih₁ σ fun x hx ↦ hσ x (Or.inl hx))
      (ih₂ σ fun x hx ↦ hσ x (Or.inr hx))
  | fix y m ih =>
    apply congrArg (RegMon.fix y)
    apply ih
    intro z hz
    classical
    by_cases hzy : z = y
    · subst hzy; simp [eraseSubst]
    · simp [eraseSubst, hzy, hσ z ⟨hz, hzy⟩]

/-- Free variables of `substEnv σ m` come from the free variables of `σ z` for `z ∈ m.freeVars`. -/
theorem mem_freeVars_substEnv {σ : Var → RegMon Act Var} {m : RegMon Act Var} {w : Var}
    (hw : w ∈ (substEnv σ m).freeVars) : ∃ z ∈ m.freeVars, w ∈ (σ z).freeVars := by
  induction m generalizing σ with
  | verdict _ => exact False.elim hw
  | var y => exact ⟨y, rfl, hw⟩
  | act a m ih => exact ih hw
  | choice m₁ m₂ ih₁ ih₂ =>
    rcases hw with h₁ | h₂
    · rcases ih₁ h₁ with ⟨z, hz, hwz⟩
      exact ⟨z, Or.inl hz, hwz⟩
    · rcases ih₂ h₂ with ⟨z, hz, hwz⟩
      exact ⟨z, Or.inr hz, hwz⟩
  | fix y m ih =>
    rcases ih hw.1 with ⟨z, hz, hwz⟩
    by_cases hzy : z = y
    · subst hzy
      classical
      simp only [eraseSubst, ↓reduceIte, freeVars_var, Set.mem_singleton_iff] at hwz
      exact False.elim (hw.2 hwz)
    · classical
      simp only [eraseSubst, hzy, ↓reduceIte] at hwz
      exact ⟨z, ⟨hz, hzy⟩, hwz⟩

/-- Composing `eraseSubst` with a single-variable substitution `subst x r` reproduces
`updateSubst` whenever `x` is not free in `σ z` for `z ≠ x`. -/
theorem subst_substEnv_eraseSubst {σ : Var → RegMon Act Var} {x : Var} {r m : RegMon Act Var}
    (hσ : ∀ z ∈ m.freeVars, z ≠ x → x ∉ (σ z).freeVars) :
    subst x r (substEnv (eraseSubst σ x) m) = substEnv (updateSubst σ x r) m := by
  induction m generalizing σ with
  | verdict _ => rfl
  | var z =>
    classical
    by_cases hzx : z = x
    · subst hzx
      simp [substEnv, eraseSubst, updateSubst]
    · simp only [substEnv, eraseSubst, updateSubst, hzx, ↓reduceIte]
      exact subst_eq_self_of_not_mem_freeVars (hσ z rfl hzx)
  | act a m ih =>
    exact congrArg (RegMon.act a) (ih hσ)
  | choice m₁ m₂ ih₁ ih₂ =>
    exact congrArg₂ RegMon.choice
      (ih₁ fun z hz hzx ↦ hσ z (Or.inl hz) hzx)
      (ih₂ fun z hz hzx ↦ hσ z (Or.inr hz) hzx)
  | fix y m ih =>
    by_cases hyx : y = x
    · subst hyx
      simp only [substEnv, subst_fix_self]
      apply congrArg (RegMon.fix y)
      apply substEnv_congr
      intro z _
      classical
      by_cases hzy : z = y
      · subst hzy; simp [eraseSubst]
      · simp [eraseSubst, updateSubst, hzy]
    · simp only [substEnv, subst_fix_ne hyx]
      apply congrArg (RegMon.fix y)
      have hcomm : eraseSubst (eraseSubst σ x) y = eraseSubst (eraseSubst σ y) x := by
        funext z
        classical
        by_cases hzy : z = y <;> by_cases hzx : z = x <;>
          simp [eraseSubst, hzy, hzx, hyx, Ne.symm hyx]
      have hcomm2 : eraseSubst (updateSubst σ x r) y = updateSubst (eraseSubst σ y) x r := by
        funext z
        classical
        by_cases hzy : z = y
        · subst hzy; simp [eraseSubst, updateSubst, hyx]
        · by_cases hzx : z = x
          · subst hzx; simp [eraseSubst, updateSubst, hzy]
          · simp [eraseSubst, updateSubst, hzy, hzx]
      rw [hcomm, hcomm2]
      apply ih
      intro z hz hzx
      classical
      by_cases hzy : z = y
      · subst hzy
        simp only [eraseSubst, ↓reduceIte, freeVars_var, Set.mem_singleton_iff]
        exact fun h ↦ hyx h.symm
      · simp only [eraseSubst, hzy, ↓reduceIte]
        exact hσ z ⟨hz, hzy⟩ hzx

/-- Predicate expressing that a regular monitor contains no `yes` verdict constructor. -/
def HasNoYes : RegMon Act Var → Prop
  | .verdict .yes => False
  | .verdict .no => True
  | .verdict .endV => True
  | .act _ m => HasNoYes m
  | .choice m₁ m₂ => HasNoYes m₁ ∧ HasNoYes m₂
  | .fix _ m => HasNoYes m
  | .var _ => True

/-- `HasNoYes` is preserved under syntactic substitution. -/
theorem hasNoYes_subst {x : Var} {e m : RegMon Act Var}
    (he : e.HasNoYes) (hm : m.HasNoYes) : (subst x e m).HasNoYes := by
  induction m with
  | verdict v => exact hm
  | act _ _ ih => exact ih hm
  | choice _ _ ih₁ ih₂ => exact ⟨ih₁ hm.1, ih₂ hm.2⟩
  | fix y m ih =>
    by_cases hyx : y = x
    · subst hyx; rw [subst_fix_self]; exact hm
    · rw [subst_fix_ne hyx]; exact ih hm
  | var y =>
    by_cases hyx : y = x
    · subst hyx; rw [subst_var_self]; exact he
    · rw [subst_var_ne hyx]; trivial

end RegMon

/-- Operational semantics (one-step transitions) of regular monitors (Aceto et al., POPL 2019;
`main.tex:553`). -/
inductive RegMonStep {Act : Type u} {Var : Type v} :
    RegMon Act Var → MonLabel Act → RegMon Act Var → Prop where
  /-- Action prefix transition `a.m --a--> m`. -/
  | act (a : Act) (m : RegMon Act Var) : RegMonStep (.act a m) (.act a) m
  /-- Left nondeterministic choice `m₁ --μ--> m₁' ⟹ m₁ + m₂ --μ--> m₁'`. -/
  | choiceL {m₁ m₂ m₁' : RegMon Act Var} {μ : MonLabel Act} :
      RegMonStep m₁ μ m₁' → RegMonStep (.choice m₁ m₂) μ m₁'
  /-- Right nondeterministic choice `m₂ --μ--> m₂' ⟹ m₁ + m₂ --μ--> m₂'`. -/
  | choiceR {m₁ m₂ m₂' : RegMon Act Var} {μ : MonLabel Act} :
      RegMonStep m₂ μ m₂' → RegMonStep (.choice m₁ m₂) μ m₂'
  /-- Verdict persistence `v --a--> v` for every action `a ∈ Act`. -/
  | verdict (v : Verdict) (a : Act) : RegMonStep (.verdict v) (.act a) (.verdict v)
  /-- Recursive unfolding `rec x. m --τ--> m[rec x. m / x]`. -/
  | recUnfold (x : Var) (m : RegMon Act Var) :
      RegMonStep (.fix x m) .tau (RegMon.subst x (.fix x m) m)

/-- Regular monitors form a `Cslib.LTS` over `MonLabel Act` (`main.tex:553`). -/
@[expose] def regMonLTS (Act : Type u) (Var : Type v) : LTS (RegMon Act Var) (MonLabel Act) where
  Tr := RegMonStep

/-- One-step regular-monitor transitions preserve closedness. -/
theorem regMonStep_preserves_isClosed {Act : Type u} {Var : Type v}
    {m m' : RegMon Act Var} {μ : MonLabel Act} (h : RegMonStep m μ m')
    (hm : m.IsClosed) : m'.IsClosed := by
  induction h with
  | act _ _ => exact hm
  | verdict _ _ => exact RegMon.isClosed_verdict _
  | choiceL _ ih => exact ih ((RegMon.isClosed_choice_iff.mp hm).1)
  | choiceR _ ih => exact ih ((RegMon.isClosed_choice_iff.mp hm).2)
  | recUnfold x body =>
    rw [RegMon.IsClosed, RegMon.freeVars_subst_of_isClosed hm]
    exact hm

/-- One-step regular-monitor transitions preserve guardedness on closed monitors. -/
theorem regMonStep_preserves_isGuarded {Act : Type u} {Var : Type v}
    {m m' : RegMon Act Var} {μ : MonLabel Act} (h : RegMonStep m μ m')
    (hclosed : m.IsClosed) (hguarded : m.IsGuarded) : m'.IsGuarded := by
  induction h with
  | act _ _ => exact hguarded
  | verdict _ _ => trivial
  | choiceL _ ih =>
    exact ih (RegMon.isClosed_choice_iff.mp hclosed).1 hguarded.1
  | choiceR _ ih =>
    exact ih (RegMon.isClosed_choice_iff.mp hclosed).2 hguarded.2
  | recUnfold x body =>
    exact RegMon.isGuarded_subst_of_isClosed hclosed hguarded hguarded.2

/-- A `τ`-step from a guarded regular monitor strictly decreases `unguardedRecs`. -/
theorem regMonStep_tau_unguardedRecs_lt {Act : Type u} {Var : Type v}
    {m m' : RegMon Act Var} (h : RegMonStep m .tau m') (hguarded : m.IsGuarded) :
    m'.unguardedRecs < m.unguardedRecs := by
  generalize hμ : MonLabel.tau = μ at h
  induction h with
  | act _ _ => cases hμ
  | verdict _ _ => cases hμ
  | choiceL h₁ ih =>
    have hlt := ih hguarded.1 hμ
    simp only [RegMon.unguardedRecs]
    omega
  | choiceR h₂ ih =>
    have hlt := ih hguarded.2 hμ
    simp only [RegMon.unguardedRecs]
    omega
  | recUnfold x body =>
    rw [RegMon.unguardedRecs_subst_of_not_hasUnguardedVar hguarded.1]
    simp only [RegMon.unguardedRecs]
    omega

/-- One-step regular-monitor transitions preserve `HasNoYes`. -/
theorem regMonStep_preserves_hasNoYes {Act : Type u} {Var : Type v}
    {m m' : RegMon Act Var} {μ : MonLabel Act} (h : RegMonStep m μ m')
    (hm : m.HasNoYes) : m'.HasNoYes := by
  induction h with
  | act _ _ => exact hm
  | verdict _ _ => exact hm
  | choiceL _ ih => exact ih hm.1
  | choiceR _ ih => exact ih hm.2
  | recUnfold _ _ => exact RegMon.hasNoYes_subst hm hm

/-- Verdicts only transition to themselves under visible actions. -/
theorem regMonStep_verdict_iff {Act : Type u} {Var : Type v}
    {v : Verdict} {μ : MonLabel Act} {m' : RegMon Act Var} :
    RegMonStep (.verdict v) μ m' ↔ ∃ a : Act, μ = .act a ∧ m' = .verdict v := by
  constructor
  · intro h
    cases h with
    | verdict _ a => exact ⟨a, rfl, rfl⟩
  · rintro ⟨a, rfl, rfl⟩
    exact RegMonStep.verdict v a

/-- Single-trace instrumentation relation `m ◁ t --μ--> m' ◁ t'` (Aceto et al., POPL 2019;
`main.tex:534-538, 557`). -/
inductive RegInstrStep {Act : Type u} {Var : Type v} :
    RegMon Act Var × ωSequence Act → MonLabel Act → RegMon Act Var × ωSequence Act → Prop where
  /-- Silent monitor unfolding without advancing the trace (`main.tex:534-535`). -/
  | tau {m m' : RegMon Act Var} {t : ωSequence Act} :
      RegMonStep m .tau m' → RegInstrStep (m, t) .tau (m', t)
  /-- Matched action step advancing the trace (`main.tex:537-538`). -/
  | mon {m m' : RegMon Act Var} {a : Act} {t : ωSequence Act} :
      t.head = a → RegMonStep m (.act a) m' → RegInstrStep (m, t) (.act a) (m', t.tail)
  /-- Inconclusive termination `iTer` (Aceto et al., POPL 2019) when a `τ`-normal monitor cannot
  match the next trace event `a`. -/
  | term {m : RegMon Act Var} {a : Act} {t : ωSequence Act} :
      t.head = a → (∀ m', ¬ RegMonStep m (.act a) m') → (∀ m', ¬ RegMonStep m .tau m') →
        RegInstrStep (m, t) (.act a) (.verdict .endV, t.tail)

/-- Single-trace instrumentation as a `Cslib.LTS`. -/
@[expose] def regInstrLTS (Act : Type u) (Var : Type v) :
    LTS (RegMon Act Var × ωSequence Act) (MonLabel Act) where
  Tr := RegInstrStep

/-- One-step instrumented transitions preserve closedness. -/
theorem regInstrStep_preserves_isClosed {Act : Type u} {Var : Type v}
    {m m' : RegMon Act Var} {t t' : ωSequence Act} {μ : MonLabel Act}
    (h : RegInstrStep (m, t) μ (m', t')) (hm : m.IsClosed) : m'.IsClosed := by
  cases h with
  | tau hstep => exact regMonStep_preserves_isClosed hstep hm
  | mon _ hstep => exact regMonStep_preserves_isClosed hstep hm
  | term _ _ _ => exact RegMon.isClosed_verdict .endV

/-- One-step instrumented transitions preserve guardedness on closed monitors. -/
theorem regInstrStep_preserves_isGuarded {Act : Type u} {Var : Type v}
    {m m' : RegMon Act Var} {t t' : ωSequence Act} {μ : MonLabel Act}
    (h : RegInstrStep (m, t) μ (m', t')) (hclosed : m.IsClosed) (hguarded : m.IsGuarded) :
    m'.IsGuarded := by
  cases h with
  | tau hstep => exact regMonStep_preserves_isGuarded hstep hclosed hguarded
  | mon _ hstep => exact regMonStep_preserves_isGuarded hstep hclosed hguarded
  | term _ _ _ => trivial

/-- One-step instrumented transitions preserve `HasNoYes`. -/
theorem regInstrStep_preserves_hasNoYes {Act : Type u} {Var : Type v}
    {m m' : RegMon Act Var} {t t' : ωSequence Act} {μ : MonLabel Act}
    (h : RegInstrStep (m, t) μ (m', t')) (hm : m.HasNoYes) : m'.HasNoYes := by
  cases h with
  | tau hstep => exact regMonStep_preserves_hasNoYes hstep hm
  | mon _ hstep => exact regMonStep_preserves_hasNoYes hstep hm
  | term _ _ _ => trivial

/-- Multi-step instrumented transitions preserve `HasNoYes`. -/
theorem regInstrMTr_preserves_hasNoYes {Act : Type u} {Var : Type v}
    {m m' : RegMon Act Var} {t t' : ωSequence Act} {μs : List (MonLabel Act)}
    (h : (regInstrLTS Act Var).MTr (m, t) μs (m', t')) (hm : m.HasNoYes) : m'.HasNoYes := by
  generalize hp : (m, t) = p at h
  generalize hq : (m', t') = q at h
  induction h generalizing m t with
  | refl =>
    have heq := Prod.mk.inj (hp.trans hq.symm)
    exact heq.1 ▸ hm
  | @stepL p μ mid μs' q hstep hrest ih =>
    cases hp
    rcases mid with ⟨m₁, t₁⟩
    exact ih (regInstrStep_preserves_hasNoYes hstep hm) rfl hq

/-- A verdict monitor persists on any single instrumented step. -/
theorem regInstrStep_verdict {Act : Type u} {Var : Type v}
    {v : Verdict} {m' : RegMon Act Var} {t t' : ωSequence Act} {μ : MonLabel Act}
    (h : RegInstrStep (.verdict v, t) μ (m', t')) : m' = .verdict v := by
  cases h with
  | tau hstep =>
    rcases regMonStep_verdict_iff.mp hstep with ⟨_, hμ, _⟩
    cases hμ
  | mon _ hstep =>
    rcases regMonStep_verdict_iff.mp hstep with ⟨_, _, hm'⟩
    exact hm'
  | term _ hno _ =>
    exact False.elim (hno (.verdict v) (RegMonStep.verdict v _))

/-- A verdict monitor persists across any multi-step instrumented run. -/
theorem regInstrMTr_verdict {Act : Type u} {Var : Type v}
    {v : Verdict} {m' : RegMon Act Var} {t t' : ωSequence Act} {μs : List (MonLabel Act)}
    (h : (regInstrLTS Act Var).MTr (.verdict v, t) μs (m', t')) : m' = .verdict v := by
  generalize hp : (RegMon.verdict (Act := Act) (Var := Var) v, t) = p at h
  generalize hq : (m', t') = q at h
  induction h generalizing t with
  | refl =>
    exact (Prod.mk.inj (hp.trans hq.symm)).1.symm
  | @stepL p μ mid μs' q hstep hrest ih =>
    cases hp
    rcases mid with ⟨m₁, t₁⟩
    have hm₁ : m₁ = .verdict v := regInstrStep_verdict hstep
    subst hm₁
    exact ih rfl hq

/-- A verdict monitor can always observe the next event on any infinite trace. -/
theorem regInstrStep_verdict_act {Act : Type u} {Var : Type v}
    (v : Verdict) (t : ωSequence Act) :
    RegInstrStep (.verdict (Var := Var) v, t) (.act t.head) (.verdict v, t.tail) :=
  RegInstrStep.mon rfl (RegMonStep.verdict v t.head)

/-- Every closed guarded regular monitor reaches a `τ`-normal form via finitely many `τ`-steps
(`Cslib.LTS.τSTr`) and can then observe the head event of any infinite trace `t`. -/
theorem RegMon.exists_act_step_of_guarded {Act : Type u} {Var : Type v}
    {m : RegMon Act Var} (hclosed : m.IsClosed) (hguarded : m.IsGuarded)
    (t : ωSequence Act) :
    ∃ m' m'' : RegMon Act Var,
      (regMonLTS Act Var).τSTr m m' ∧
      RegInstrStep (m', t) (.act t.head) (m'', t.tail) ∧
      m''.IsClosed ∧ m''.IsGuarded := by
  suffices h : ∀ n (m : RegMon Act Var), m.unguardedRecs = n →
      m.IsClosed → m.IsGuarded →
      ∃ m' m'' : RegMon Act Var,
        (regMonLTS Act Var).τSTr m m' ∧
        RegInstrStep (m', t) (.act t.head) (m'', t.tail) ∧
        m''.IsClosed ∧ m''.IsGuarded from
    h m.unguardedRecs m rfl hclosed hguarded
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro m hn hclosed hguarded
    classical
    by_cases hτ : ∃ m₁, RegMonStep m .tau m₁
    · rcases hτ with ⟨m₁, hstep⟩
      have hlt : m₁.unguardedRecs < n := hn ▸ regMonStep_tau_unguardedRecs_lt hstep hguarded
      have hc₁ : m₁.IsClosed := regMonStep_preserves_isClosed hstep hclosed
      have hg₁ : m₁.IsGuarded := regMonStep_preserves_isGuarded hstep hclosed hguarded
      rcases ih m₁.unguardedRecs hlt m₁ rfl hc₁ hg₁ with ⟨m', m'', hτs, hact, hc'', hg''⟩
      exact ⟨m', m'', Relation.ReflTransGen.head hstep hτs, hact, hc'', hg''⟩
    · have hnoτ : ∀ m₁, ¬ RegMonStep m .tau m₁ := fun m₁ hm₁ ↦ hτ ⟨m₁, hm₁⟩
      by_cases ha : ∃ m'', RegMonStep m (.act t.head) m''
      · rcases ha with ⟨m'', hstep⟩
        exact ⟨m, m'', .refl, RegInstrStep.mon rfl hstep,
          regMonStep_preserves_isClosed hstep hclosed,
          regMonStep_preserves_isGuarded hstep hclosed hguarded⟩
      · have hnoa : ∀ m'', ¬ RegMonStep m (.act t.head) m'' := fun m'' hm'' ↦ ha ⟨m'', hm''⟩
        exact ⟨m, .verdict .endV, .refl, RegInstrStep.term rfl hnoa hnoτ,
          RegMon.isClosed_verdict .endV, trivial⟩

/-- Regular monitor synthesis `m(-)` for `sHML` (Aceto et al., POPL 2019; `main.tex:584`). -/
def regSyn {Act : Type u} {Var : Type v} : SHML Act Var → RegMon Act Var
  | .tt => .verdict .endV
  | .ff => .verdict .no
  | .and ψ₁ ψ₂ => .choice (regSyn ψ₁) (regSyn ψ₂)
  | .box a ψ => .act a (regSyn ψ)
  | .max x ψ => .fix x (regSyn ψ)
  | .var x => .var x

/-- Synthesis of `SHML.tt`. -/
@[simp] theorem regSyn_tt {Act : Type u} {Var : Type v} :
    regSyn (SHML.tt : SHML Act Var) = .verdict .endV := by rfl

/-- Synthesis of `SHML.ff`. -/
@[simp] theorem regSyn_ff {Act : Type u} {Var : Type v} :
    regSyn (SHML.ff : SHML Act Var) = .verdict .no := by rfl

/-- Synthesis of a conjunction. -/
@[simp] theorem regSyn_and {Act : Type u} {Var : Type v} (ψ₁ ψ₂ : SHML Act Var) :
    regSyn (.and ψ₁ ψ₂) = .choice (regSyn ψ₁) (regSyn ψ₂) := by rfl

/-- Synthesis of a box formula. -/
@[simp] theorem regSyn_box {Act : Type u} {Var : Type v} (a : Act) (ψ : SHML Act Var) :
    regSyn (.box a ψ) = .act a (regSyn ψ) := by rfl

/-- Synthesis of a greatest fixed-point formula. -/
@[simp] theorem regSyn_max {Act : Type u} {Var : Type v} (x : Var) (ψ : SHML Act Var) :
    regSyn (.max x ψ) = .fix x (regSyn ψ) := by rfl

/-- Synthesis of a variable. -/
@[simp] theorem regSyn_var {Act : Type u} {Var : Type v} (x : Var) :
    regSyn (SHML.var (Act := Act) x) = .var x := by rfl

/-- `regSyn` preserves free variables exactly. -/
theorem freeVars_regSyn {Act : Type u} {Var : Type v} (ψ : SHML Act Var) :
    (regSyn ψ).freeVars = ψ.freeVars := by
  induction ψ with
  | tt | ff | var _ => simp
  | box _ _ ih => simp [ih]
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | max _ _ ih => simp [ih]

/-- `regSyn` preserves closedness. -/
theorem regSyn_isClosed {Act : Type u} {Var : Type v} {ψ : SHML Act Var}
    (h : ψ.IsClosed) : (regSyn ψ).IsClosed := by
  rw [RegMon.IsClosed, freeVars_regSyn]
  exact SHML.isClosed_iff.mp h

/-- `regSyn` preserves unguarded variable occurrences. -/
theorem hasUnguardedVar_regSyn_iff {Act : Type u} {Var : Type v} (x : Var)
    (ψ : SHML Act Var) :
    (regSyn ψ).HasUnguardedVar x ↔ ψ.HasUnguardedVar x := by
  induction ψ with
  | tt =>
    simp [RegMon.HasUnguardedVar]
  | ff =>
    simp [RegMon.HasUnguardedVar]
  | box a ψ =>
    simp [RegMon.HasUnguardedVar]
  | var y =>
    simp [RegMon.HasUnguardedVar]
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    rw [regSyn_and, SHML.hasUnguardedVar_and_iff]
    exact or_congr ih₁ ih₂
  | max y ψ ih =>
    rw [regSyn_max, SHML.hasUnguardedVar_max_iff]
    exact and_congr Iff.rfl ih

/-- `regSyn` preserves guardedness. -/
theorem regSyn_isGuarded {Act : Type u} {Var : Type v} {ψ : SHML Act Var}
    (h : ψ.IsGuarded) : (regSyn ψ).IsGuarded := by
  induction ψ with
  | tt | ff | var _ => trivial
  | box _ _ ih => exact ih (SHML.isGuarded_box_iff.mp h)
  | and _ _ ih₁ ih₂ =>
    have ⟨h₁, h₂⟩ := SHML.isGuarded_and_iff.mp h
    exact ⟨ih₁ h₁, ih₂ h₂⟩
  | max x ψ ih =>
    have ⟨hu, hg⟩ := SHML.isGuarded_max_iff.mp h
    exact ⟨fun hu' ↦ hu ((hasUnguardedVar_regSyn_iff x ψ).mp hu'), ih hg⟩

/-- `regSyn` commutes with syntactic substitution. -/
theorem regSyn_subst {Act : Type u} {Var : Type v} (x : Var) (e ψ : SHML Act Var) :
    regSyn (SHML.subst x e ψ) = RegMon.subst x (regSyn e) (regSyn ψ) := by
  induction ψ with
  | tt | ff => simp
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | box _ _ ih => simp [ih]
  | var y =>
    by_cases hyx : y = x
    · subst hyx; simp
    · simp [SHML.subst_var_ne hyx, RegMon.subst_var_ne hyx]
  | max y ψ ih =>
    by_cases hyx : y = x
    · subst hyx; simp
    · simp [SHML.subst_max_ne hyx, RegMon.subst_fix_ne hyx, ih]

/-- Synthesized `sHML` monitors never contain the `yes` verdict. -/
theorem regSyn_hasNoYes {Act : Type u} {Var : Type v} (ψ : SHML Act Var) :
    (regSyn ψ).HasNoYes := by
  induction ψ with
  | tt | ff | var _ => trivial
  | box _ _ ih => exact ih
  | and _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | max _ _ ih => exact ih

/-- A synthesized `sHML` monitor never reaches the `yes` verdict on any trace. -/
theorem regSyn_never_accepts {Act : Type u} {Var : Type v} (ψ : SHML Act Var)
    (t t' : ωSequence Act) :
    ¬ (regInstrLTS Act Var).CanReach (regSyn ψ, t) (.verdict .yes, t') := by
  rintro ⟨μs, hmtr⟩
  exact regInstrMTr_preserves_hasNoYes hmtr (regSyn_hasNoYes ψ)

private theorem regSyn_sound_reject_aux {Act : Type u} {Var : Type v} :
    ∀ n k (ψ : SHML Act Var) (t t' : ωSequence Act) (μs : List (MonLabel Act)),
      μs.length = n → ψ.size = k → ψ.IsClosed →
      (regInstrLTS Act Var).MTr (regSyn ψ, t) μs (.verdict .no, t') →
      ¬ ψ.Satisfies t := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ihn =>
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ihk =>
      intro ψ t t' μs hn hk hclosed hmtr
      generalize hp : (regSyn ψ, t) = p at hmtr
      generalize hq : (RegMon.verdict (Act := Act) (Var := Var) .no, t') = q at hmtr
      cases hmtr with
      | refl =>
        have hm := (Prod.mk.inj (hp.trans hq.symm)).1
        cases ψ with
        | ff => exact SHML.not_satisfies_ff t
        | tt | and _ _ | box _ _ | max _ _ | var _ => simp [regSyn] at hm
      | @stepL _ μ mid μs' _ hstep hrest =>
        cases hp
        cases hq
        rcases mid with ⟨m₁, t₁⟩
        cases ψ with
        | tt =>
          have hm₁ : m₁ = .verdict .endV := regInstrStep_verdict hstep
          subst hm₁
          have hno := regInstrMTr_verdict hrest
          cases hno
        | ff =>
          exact SHML.not_satisfies_ff t
        | var x =>
          exact False.elim (SHML.not_isClosed_var x hclosed)
        | box a ψ' =>
          cases hstep with
          | tau hst => cases hst
          | mon hhead hst =>
            cases hst with
            | act _ _ =>
              intro hsat
              have hsat' : ψ'.Satisfies t.tail := (SHML.satisfies_box_iff a ψ' t).mp hsat hhead
              exact ihn μs'.length (by simp [← hn]) ψ'.size ψ' t.tail t' μs' rfl rfl
                (SHML.isClosed_box_iff.mp hclosed) hrest hsat'
          | term _ _ _ =>
            have hno := regInstrMTr_verdict hrest
            cases hno
        | and ψ₁ ψ₂ =>
          have hc₁ := (SHML.isClosed_and_iff.mp hclosed).1
          have hc₂ := (SHML.isClosed_and_iff.mp hclosed).2
          cases hstep with
          | tau hst =>
            cases hst with
            | choiceL hst₁ =>
              intro hsat
              have hmtr₁ : (regInstrLTS Act Var).MTr (regSyn ψ₁, t) (.tau :: μs')
                  (.verdict .no, t') :=
                LTS.MTr.stepL (RegInstrStep.tau hst₁) hrest
              exact ihk ψ₁.size (by simp [← hk]; omega) ψ₁ t t' (.tau :: μs') hn rfl hc₁
                hmtr₁ (SHML.satisfies_and_iff ψ₁ ψ₂ t |>.mp hsat).1
            | choiceR hst₂ =>
              intro hsat
              have hmtr₂ : (regInstrLTS Act Var).MTr (regSyn ψ₂, t) (.tau :: μs')
                  (.verdict .no, t') :=
                LTS.MTr.stepL (RegInstrStep.tau hst₂) hrest
              exact ihk ψ₂.size (by simp [← hk]; omega) ψ₂ t t' (.tau :: μs') hn rfl hc₂
                hmtr₂ (SHML.satisfies_and_iff ψ₁ ψ₂ t |>.mp hsat).2
          | mon hhead hst =>
            cases hst with
            | choiceL hst₁ =>
              intro hsat
              have hmtr₁ : (regInstrLTS Act Var).MTr (regSyn ψ₁, t) (.act _ :: μs')
                  (.verdict .no, t') :=
                LTS.MTr.stepL (RegInstrStep.mon hhead hst₁) hrest
              exact ihk ψ₁.size (by simp [← hk]; omega) ψ₁ t t' (.act _ :: μs') hn rfl hc₁
                hmtr₁ (SHML.satisfies_and_iff ψ₁ ψ₂ t |>.mp hsat).1
            | choiceR hst₂ =>
              intro hsat
              have hmtr₂ : (regInstrLTS Act Var).MTr (regSyn ψ₂, t) (.act _ :: μs')
                  (.verdict .no, t') :=
                LTS.MTr.stepL (RegInstrStep.mon hhead hst₂) hrest
              exact ihk ψ₂.size (by simp [← hk]; omega) ψ₂ t t' (.act _ :: μs') hn rfl hc₂
                hmtr₂ (SHML.satisfies_and_iff ψ₁ ψ₂ t |>.mp hsat).2
          | term _ _ _ =>
            have hno := regInstrMTr_verdict hrest
            cases hno
        | max x ψ' =>
          cases hstep with
          | tau hst =>
            cases hst with
            | recUnfold _ _ =>
              intro hsat
              have hunfold := (SHML.satisfies_max_iff_unfold hclosed t).mp hsat
              rw [← regSyn_max, ← regSyn_subst] at hrest
              exact ihn μs'.length (by simp [← hn]) _ (SHML.subst x (.max x ψ') ψ') t t' μs'
                rfl rfl (SHML.isClosed_unfold hclosed) hrest hunfold
          | mon _ hst => cases hst
          | term _ _ hnoτ =>
            exact False.elim (hnoτ _ (RegMonStep.recUnfold x (regSyn ψ')))

/-- Soundness of `regSyn` (Aceto et al., POPL 2019): if `m(ψ)` reaches `no` on trace `t`, then
`t ⊭ ψ`. -/
theorem regSyn_sound_reject {Act : Type u} {Var : Type v} {ψ : SHML Act Var}
    (hclosed : ψ.IsClosed) {t t' : ωSequence Act}
    (hreach : (regInstrLTS Act Var).CanReach (regSyn ψ, t) (.verdict .no, t')) :
    ¬ ψ.Satisfies t := by
  rcases hreach with ⟨μs, hmtr⟩
  exact regSyn_sound_reject_aux μs.length ψ.size ψ t t' μs rfl rfl hclosed hmtr

/-- Predicate expressing that regular monitor `m` rejects trace `t` (reaches `no`). -/
def RegMon.Rejects {Act : Type u} {Var : Type v} (m : RegMon Act Var)
    (t : ωSequence Act) : Prop :=
  ∃ t', (regInstrLTS Act Var).CanReach (m, t) (.verdict .no, t')

/-- Unfolding characterization of `RegMon.Rejects`. -/
theorem RegMon.rejects_iff {Act : Type u} {Var : Type v} (m : RegMon Act Var)
    (t : ωSequence Act) :
    m.Rejects t ↔ ∃ t', (regInstrLTS Act Var).CanReach (m, t) (.verdict .no, t') := by rfl

/-- The set of traces NOT rejected by regular monitor `m`. -/
def RegMon.nonRej {Act : Type u} {Var : Type v} (m : RegMon Act Var) :
    Set (ωSequence Act) :=
  {t | ¬ m.Rejects t}

private theorem regMon_rejects_choiceL {Act : Type u} {Var : Type v}
    {m₁ m₂ : RegMon Act Var} {t : ωSequence Act} (h : m₁.Rejects t) :
    (RegMon.choice m₁ m₂).Rejects t := by
  rcases h with ⟨t', μs, hmtr⟩
  cases hmtr with
  | refl =>
    exact ⟨t.tail, [.act t.head],
      LTS.MTr.stepL
        (RegInstrStep.mon rfl (RegMonStep.choiceL (RegMonStep.verdict .no t.head))) .refl⟩
  | @stepL _ μ mid μs' _ hstep hrest =>
    rcases mid with ⟨m₁', t₁⟩
    cases hstep with
    | tau hst =>
      exact ⟨t', .tau :: μs', LTS.MTr.stepL (RegInstrStep.tau (RegMonStep.choiceL hst)) hrest⟩
    | mon hhead hst =>
      exact ⟨t', .act _ :: μs',
        LTS.MTr.stepL (RegInstrStep.mon hhead (RegMonStep.choiceL hst)) hrest⟩
    | term _ _ _ =>
      have hno := regInstrMTr_verdict hrest
      cases hno

private theorem regMon_rejects_choiceR {Act : Type u} {Var : Type v}
    {m₁ m₂ : RegMon Act Var} {t : ωSequence Act} (h : m₂.Rejects t) :
    (RegMon.choice m₁ m₂).Rejects t := by
  rcases h with ⟨t', μs, hmtr⟩
  cases hmtr with
  | refl =>
    exact ⟨t.tail, [.act t.head],
      LTS.MTr.stepL
        (RegInstrStep.mon rfl (RegMonStep.choiceR (RegMonStep.verdict .no t.head))) .refl⟩
  | @stepL _ μ mid μs' _ hstep hrest =>
    rcases mid with ⟨m₂', t₁⟩
    cases hstep with
    | tau hst =>
      exact ⟨t', .tau :: μs', LTS.MTr.stepL (RegInstrStep.tau (RegMonStep.choiceR hst)) hrest⟩
    | mon hhead hst =>
      exact ⟨t', .act _ :: μs',
        LTS.MTr.stepL (RegInstrStep.mon hhead (RegMonStep.choiceR hst)) hrest⟩
    | term _ _ _ =>
      have hno := regInstrMTr_verdict hrest
      cases hno

private theorem nonRej_substEnv_regSyn_subset {Act : Type u} {Var : Type v}
    (ψ : SHML Act Var) (σ : Var → RegMon Act Var)
    (hσ : ∀ x ∈ ψ.freeVars, (σ x).IsClosed) :
    (RegMon.substEnv σ (regSyn ψ)).nonRej ⊆ SHML.eval ψ (fun x ↦ (σ x).nonRej) := by
  induction ψ generalizing σ with
  | tt =>
    intro _ _
    rw [SHML.eval_tt]
    trivial
  | ff =>
    intro t ht
    exact False.elim (ht ⟨t, [], .refl⟩)
  | var x =>
    intro t ht
    rw [SHML.eval_var]
    exact ht
  | box a ψ ih =>
    intro t ht
    rw [SHML.eval_box]
    intro ha
    apply ih σ (fun x hx ↦ hσ x (by simpa using hx))
    intro hrej
    apply ht
    rcases hrej with ⟨t', μs, hmtr⟩
    exact ⟨t', .act a :: μs,
      LTS.MTr.stepL (RegInstrStep.mon ha (RegMonStep.act a _)) hmtr⟩
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    intro t ht
    rw [SHML.eval_and]
    refine ⟨ih₁ σ (fun x hx ↦ hσ x (by simp [hx])) ?_,
      ih₂ σ (fun x hx ↦ hσ x (by simp [hx])) ?_⟩
    · intro hrej
      exact ht (regMon_rejects_choiceL hrej)
    · intro hrej
      exact ht (regMon_rejects_choiceR hrej)
  | max x ψ ih =>
    set r : RegMon Act Var := RegMon.substEnv σ (regSyn (.max x ψ))
    have hrClosed : r.IsClosed := by
      rw [RegMon.IsClosed]
      ext w
      constructor
      · intro hw
        rcases RegMon.mem_freeVars_substEnv hw with ⟨z, hz, hwz⟩
        rw [freeVars_regSyn] at hz
        have hzc : (σ z).IsClosed := hσ z hz
        rw [hzc] at hwz
        exact hwz
      · intro hw
        exact False.elim hw
    apply SHML.subset_eval_max
    have hσ' : ∀ z ∈ ψ.freeVars, (RegMon.updateSubst σ x r z).IsClosed := by
      intro z hz
      classical
      by_cases hzx : z = x
      · subst hzx
        simpa [RegMon.updateSubst] using hrClosed
      · simpa [RegMon.updateSubst, hzx] using hσ z (by simp [hz, hzx])
    have hih := ih (RegMon.updateSubst σ x r) hσ'
    have henv : (fun z ↦ (RegMon.updateSubst σ x r z).nonRej) =
        SHML.updateEnv (fun z ↦ (σ z).nonRej) x r.nonRej := by
      funext z
      classical
      by_cases hzx : z = x
      · subst hzx
        simp [RegMon.updateSubst, SHML.updateEnv_same]
      · simp [RegMon.updateSubst, SHML.updateEnv_ne _ hzx, hzx]
    rw [henv] at hih
    intro t ht
    apply hih
    intro hrej
    apply ht
    have hunfold : RegMonStep r .tau (RegMon.substEnv (RegMon.updateSubst σ x r) (regSyn ψ)) := by
      have heq : RegMon.subst x r (RegMon.substEnv (RegMon.eraseSubst σ x) (regSyn ψ)) =
          RegMon.substEnv (RegMon.updateSubst σ x r) (regSyn ψ) := by
        apply RegMon.subst_substEnv_eraseSubst
        intro z hz hzx
        rw [freeVars_regSyn] at hz
        have hzc := hσ z (by simp [hz, hzx])
        rw [hzc]
        exact id
      rw [← heq]
      exact RegMonStep.recUnfold x (RegMon.substEnv (RegMon.eraseSubst σ x) (regSyn ψ))
    rcases hrej with ⟨t', μs, hmtr⟩
    exact ⟨t', .tau :: μs, LTS.MTr.stepL (RegInstrStep.tau hunfold) hmtr⟩

/-- Violation completeness of `regSyn` (Aceto et al., POPL 2019): if `t ⊭ ψ` for closed `ψ`,
then `m(ψ)` can reject `t` (reach verdict `no`). -/
theorem regSyn_violationComplete {Act : Type u} {Var : Type v} {ψ : SHML Act Var}
    (hclosed : ψ.IsClosed) {t : ωSequence Act} (hnot : ¬ ψ.Satisfies t) :
    (regSyn ψ).Rejects t := by
  by_contra hno
  have hsub := nonRej_substEnv_regSyn_subset ψ (fun _ ↦ .verdict .endV)
    (fun _ _ ↦ RegMon.isClosed_verdict .endV)
  have hmem : t ∈ (RegMon.substEnv (fun _ ↦ .verdict .endV) (regSyn ψ)).nonRej := by
    rw [RegMon.substEnv_of_isClosed _ (regSyn_isClosed hclosed)]
    exact hno
  have hsat : t ∈ SHML.eval ψ (fun _ ↦ (RegMon.verdict (Act := Act) (Var := Var) .endV).nonRej) :=
    hsub hmem
  exact hnot ((SHML.satisfies_iff_mem_eval hclosed _ t).mpr hsat)

end Papers.arxiv_2202_11570
