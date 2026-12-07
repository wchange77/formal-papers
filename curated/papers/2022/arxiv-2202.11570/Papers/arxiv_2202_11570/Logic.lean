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
public import Mathlib.Order.FixedPoints

import Cslib.Foundations.Data.OmegaSequence.Init

/-!
# The Logics sHML and Hyper¹-sHML

Formalizes Section 2 of Aceto, Achilleos, Anastasiadi, and Francalanza,
"Monitoring hyperproperties with circuits" (`arXiv:2202.11570`, `main.tex:241-306`).

## Main definitions

- `Papers.arxiv_2202_11570.SHML`: Syntax of the safety fragment `sHML` of `μHML` over actions
  `Act` and recursion variables `Var`.
- `Papers.arxiv_2202_11570.SHML.eval` and `Papers.arxiv_2202_11570.SHML.Satisfies`: Linear-time
  semantics of `sHML` over infinite traces (`Cslib.ωSequence Act`) using greatest fixed points
  (`OrderHom.gfp`).
- `Papers.arxiv_2202_11570.Hyper1SHML`: Syntax of `Hyper¹-sHML` (Definition 1,
  `main.tex:258-289`).
- `Papers.arxiv_2202_11570.Hyper1SHML.SatisfiesTuple` and
  `Papers.arxiv_2202_11570.Hyper1SHML.SatisfiesSet`: Linear-time semantics of `Hyper¹-sHML` over
  indexed finite tuples and finite sets (`Finset (Cslib.ωSequence Act)`) of infinite traces.
- `Papers.arxiv_2202_11570.ex1Formula`: The running example formula from Example 1
  (`main.tex:305-306`, ).

## Main results

- `Papers.arxiv_2202_11570.SHML.eval_mono`: Semantic environments are interpreted monotonically.
- `Papers.arxiv_2202_11570.SHML.eval_max_unfold`: Greatest fixed-point unfolding identity.
- `Papers.arxiv_2202_11570.SHML.eval_subst_of_isClosed`: Semantic substitution lemma for closed
  formulae.
- `Papers.arxiv_2202_11570.ex1Formula_satisfiesSet_iff`: Exact characterization of Example 1
  (`main.tex:305-306`).
-/

public section

namespace Papers.arxiv_2202_11570

open Cslib

universe u v w

/-- Syntax of `sHML` (the safety fragment of `μHML`, Aceto et al. POPL 2019), parameterized by an
action alphabet `Act` and recursion variable type `Var`. -/
inductive SHML (Act : Type u) (Var : Type v) : Type (max u v) where
  /-- Logical truth `tt`. -/
  | tt
  /-- Logical falsehood `ff`. -/
  | ff
  /-- Conjunction `ψ₁ ∧ ψ₂`. -/
  | and (ψ₁ ψ₂ : SHML Act Var)
  /-- Universal action modality `[a] ψ`. -/
  | box (a : Act) (ψ : SHML Act Var)
  /-- Greatest fixed point `max x. ψ`. -/
  | max (x : Var) (ψ : SHML Act Var)
  /-- Recursion variable `x`. -/
  | var (x : Var)
  deriving DecidableEq, Repr

namespace SHML

variable {Act : Type u} {Var : Type v}

/-- Structural size of an `sHML` formula. -/
def size : SHML Act Var → ℕ
  | .tt => 1
  | .ff => 1
  | .and ψ₁ ψ₂ => size ψ₁ + size ψ₂ + 1
  | .box _ ψ => size ψ + 1
  | .max _ ψ => size ψ + 1
  | .var _ => 1

/-- Structural size of `SHML.tt`. -/
@[simp] theorem size_tt : (SHML.tt : SHML Act Var).size = 1 := by rfl

/-- Structural size of `SHML.ff`. -/
@[simp] theorem size_ff : (SHML.ff : SHML Act Var).size = 1 := by rfl

/-- Structural size of a conjunction. -/
@[simp] theorem size_and (ψ₁ ψ₂ : SHML Act Var) :
    (SHML.and ψ₁ ψ₂).size = ψ₁.size + ψ₂.size + 1 := by rfl

/-- Structural size of a box formula. -/
@[simp] theorem size_box (a : Act) (ψ : SHML Act Var) :
    (SHML.box a ψ).size = ψ.size + 1 := by rfl

/-- Structural size of a greatest fixed point formula. -/
@[simp] theorem size_max (x : Var) (ψ : SHML Act Var) :
    (SHML.max x ψ).size = ψ.size + 1 := by rfl

/-- Structural size of a variable. -/
@[simp] theorem size_var (x : Var) : (SHML.var (Act := Act) x).size = 1 := by rfl

/-- The set of free recursion variables of an `sHML` formula. -/
def freeVars : SHML Act Var → Set Var
  | .tt => ∅
  | .ff => ∅
  | .and ψ₁ ψ₂ => freeVars ψ₁ ∪ freeVars ψ₂
  | .box _ ψ => freeVars ψ
  | .max x ψ => freeVars ψ \ {x}
  | .var x => {x}

/-- Free variables of `SHML.tt`. -/
@[simp] theorem freeVars_tt : (SHML.tt : SHML Act Var).freeVars = ∅ := by rfl

/-- Free variables of `SHML.ff`. -/
@[simp] theorem freeVars_ff : (SHML.ff : SHML Act Var).freeVars = ∅ := by rfl

/-- Free variables of a conjunction. -/
@[simp] theorem freeVars_and (ψ₁ ψ₂ : SHML Act Var) :
    (SHML.and ψ₁ ψ₂).freeVars = ψ₁.freeVars ∪ ψ₂.freeVars := by rfl

/-- Free variables of a box formula. -/
@[simp] theorem freeVars_box (a : Act) (ψ : SHML Act Var) :
    (SHML.box a ψ).freeVars = ψ.freeVars := by rfl

/-- Free variables of a greatest fixed point formula. -/
@[simp] theorem freeVars_max (x : Var) (ψ : SHML Act Var) :
    (SHML.max x ψ).freeVars = ψ.freeVars \ {x} := by rfl

/-- Free variables of a variable. -/
@[simp] theorem freeVars_var (x : Var) :
    (SHML.var (Act := Act) x).freeVars = {x} := by rfl

/-- An `sHML` formula is closed when it has no free recursion variables. -/
def IsClosed (ψ : SHML Act Var) : Prop :=
  ψ.freeVars = ∅

/-- Closedness characterization via `freeVars`. -/
theorem isClosed_iff {ψ : SHML Act Var} : ψ.IsClosed ↔ ψ.freeVars = ∅ := by rfl

/-- `SHML.tt` is closed. -/
@[simp] theorem isClosed_tt : (SHML.tt : SHML Act Var).IsClosed := by rfl

/-- `SHML.ff` is closed. -/
@[simp] theorem isClosed_ff : (SHML.ff : SHML Act Var).IsClosed := by rfl

/-- A conjunction is closed iff both conjuncts are closed. -/
theorem isClosed_and_iff {ψ₁ ψ₂ : SHML Act Var} :
    (SHML.and ψ₁ ψ₂).IsClosed ↔ ψ₁.IsClosed ∧ ψ₂.IsClosed := by
  simp [IsClosed, Set.union_empty_iff]

/-- A box formula is closed iff its body is closed. -/
@[simp] theorem isClosed_box_iff {a : Act} {ψ : SHML Act Var} :
    (SHML.box a ψ).IsClosed ↔ ψ.IsClosed := by rfl

/-- A greatest fixed point formula `max x. ψ` is closed iff all free variables of `ψ` equal `x`. -/
theorem isClosed_max_iff {x : Var} {ψ : SHML Act Var} :
    (SHML.max x ψ).IsClosed ↔ ψ.freeVars ⊆ {x} := by
  simp [IsClosed, Set.sdiff_eq_empty]

/-- A variable formula is never closed. -/
@[simp] theorem not_isClosed_var (x : Var) : ¬ (SHML.var (Act := Act) x).IsClosed := by
  simp [IsClosed]

/-- Predicate expressing that `x` occurs free and unguarded (not beneath any `[a]` modality)
in an `sHML` formula. -/
def HasUnguardedVar (x : Var) : SHML Act Var → Prop
  | .tt => False
  | .ff => False
  | .and ψ₁ ψ₂ => HasUnguardedVar x ψ₁ ∨ HasUnguardedVar x ψ₂
  | .box _ _ => False
  | .max y ψ => y ≠ x ∧ HasUnguardedVar x ψ
  | .var y => y = x

/-- `HasUnguardedVar` is false for `tt`. -/
@[simp] theorem hasUnguardedVar_tt (x : Var) : ¬ (SHML.tt : SHML Act Var).HasUnguardedVar x := by
  exact not_false

/-- `HasUnguardedVar` is false for `ff`. -/
@[simp] theorem hasUnguardedVar_ff (x : Var) : ¬ (SHML.ff : SHML Act Var).HasUnguardedVar x := by
  exact not_false

/-- `HasUnguardedVar` is false for `[a] ψ`. -/
@[simp] theorem hasUnguardedVar_box (x : Var) (a : Act) (ψ : SHML Act Var) :
    ¬ (SHML.box a ψ).HasUnguardedVar x := by
  exact not_false

/-- `HasUnguardedVar` on a variable is equality. -/
@[simp] theorem hasUnguardedVar_var (x y : Var) :
    (SHML.var (Act := Act) y).HasUnguardedVar x ↔ y = x := by rfl

/-- `HasUnguardedVar` on a conjunction. -/
theorem hasUnguardedVar_and_iff (x : Var) (ψ₁ ψ₂ : SHML Act Var) :
    (SHML.and ψ₁ ψ₂).HasUnguardedVar x ↔ ψ₁.HasUnguardedVar x ∨ ψ₂.HasUnguardedVar x := by rfl

/-- `HasUnguardedVar` on a `max` binder. -/
theorem hasUnguardedVar_max_iff (x y : Var) (ψ : SHML Act Var) :
    (SHML.max y ψ).HasUnguardedVar x ↔ y ≠ x ∧ ψ.HasUnguardedVar x := by rfl

/-- Every unguarded variable occurrence is a free variable. -/
theorem mem_freeVars_of_hasUnguardedVar {x : Var} {ψ : SHML Act Var}
    (h : ψ.HasUnguardedVar x) : x ∈ ψ.freeVars := by
  induction ψ with
  | tt | ff | box _ _ => exact False.elim h
  | var y =>
    exact h.symm
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    rcases h with h₁ | h₂
    · exact Or.inl (ih₁ h₁)
    · exact Or.inr (ih₂ h₂)
  | max y ψ ih =>
    exact ⟨ih h.2, fun hxy ↦ h.1 hxy.symm⟩

/-- An `sHML` formula is guarded when every bound recursion variable `x` in a subformula `max x. ψ`
only occurs beneath a modal operator `[a]` (standing condition of `μHML` in Aceto et al.,
POPL 2019). -/
def IsGuarded : SHML Act Var → Prop
  | .tt => True
  | .ff => True
  | .and ψ₁ ψ₂ => IsGuarded ψ₁ ∧ IsGuarded ψ₂
  | .box _ ψ => IsGuarded ψ
  | .max x ψ => ¬ HasUnguardedVar x ψ ∧ IsGuarded ψ
  | .var _ => True

/-- `SHML.tt` is guarded. -/
@[simp] theorem isGuarded_tt : (SHML.tt : SHML Act Var).IsGuarded := by trivial

/-- `SHML.ff` is guarded. -/
@[simp] theorem isGuarded_ff : (SHML.ff : SHML Act Var).IsGuarded := by trivial

/-- Variables are guarded. -/
@[simp] theorem isGuarded_var (x : Var) : (SHML.var (Act := Act) x).IsGuarded := by trivial

/-- Box preserves guardedness. -/
@[simp] theorem isGuarded_box_iff {a : Act} {ψ : SHML Act Var} :
    (SHML.box a ψ).IsGuarded ↔ ψ.IsGuarded := by rfl

/-- Conjunction guardedness characterization. -/
theorem isGuarded_and_iff {ψ₁ ψ₂ : SHML Act Var} :
    (SHML.and ψ₁ ψ₂).IsGuarded ↔ ψ₁.IsGuarded ∧ ψ₂.IsGuarded := by rfl

/-- Greatest fixed-point guardedness characterization. -/
theorem isGuarded_max_iff {x : Var} {ψ : SHML Act Var} :
    (SHML.max x ψ).IsGuarded ↔ ¬ ψ.HasUnguardedVar x ∧ ψ.IsGuarded := by rfl

/-- Syntactic substitution `ψ[e / x]` replacing free occurrences of `x` in `ψ` by `e`
(capture-free whenever `e` is closed). -/
noncomputable def subst (x : Var) (e : SHML Act Var) : SHML Act Var → SHML Act Var
  | .tt => .tt
  | .ff => .ff
  | .and ψ₁ ψ₂ => .and (subst x e ψ₁) (subst x e ψ₂)
  | .box a ψ => .box a (subst x e ψ)
  | .max y ψ => by
      classical
      exact if y = x then .max y ψ else .max y (subst x e ψ)
  | .var y => by
      classical
      exact if y = x then e else .var y

/-- Substitution into `tt`. -/
@[simp] theorem subst_tt (x : Var) (e : SHML Act Var) : subst x e .tt = .tt := by rfl

/-- Substitution into `ff`. -/
@[simp] theorem subst_ff (x : Var) (e : SHML Act Var) : subst x e .ff = .ff := by rfl

/-- Substitution into a conjunction. -/
@[simp] theorem subst_and (x : Var) (e ψ₁ ψ₂ : SHML Act Var) :
    subst x e (.and ψ₁ ψ₂) = .and (subst x e ψ₁) (subst x e ψ₂) := by rfl

/-- Substitution into a box modality. -/
@[simp] theorem subst_box (x : Var) (e : SHML Act Var) (a : Act) (ψ : SHML Act Var) :
    subst x e (.box a ψ) = .box a (subst x e ψ) := by rfl

/-- Substitution into the target variable. -/
@[simp] theorem subst_var_self (x : Var) (e : SHML Act Var) : subst x e (.var x) = e := by
  classical
  simp [subst]

/-- Substitution into a distinct variable. -/
theorem subst_var_ne {x y : Var} (h : y ≠ x) (e : SHML Act Var) :
    subst x e (.var y) = .var y := by
  classical
  simp [subst, h]

/-- Substitution into a shadowed `max` binder. -/
@[simp] theorem subst_max_self (x : Var) (e ψ : SHML Act Var) :
    subst x e (.max x ψ) = .max x ψ := by
  classical
  simp [subst]

/-- Substitution into a non-shadowing `max` binder. -/
theorem subst_max_ne {x y : Var} (h : y ≠ x) (e ψ : SHML Act Var) :
    subst x e (.max y ψ) = .max y (subst x e ψ) := by
  classical
  simp [subst, h]

/-- Substituting a closed formula removes `x` from the free variables. -/
theorem freeVars_subst_of_isClosed {x : Var} {e ψ : SHML Act Var} (he : e.IsClosed) :
    (subst x e ψ).freeVars = ψ.freeVars \ {x} := by
  induction ψ with
  | tt | ff => simp
  | var y =>
    by_cases hy : y = x
    · subst hy
      simpa [IsClosed] using he
    · ext z
      simp only [subst_var_ne hy, freeVars_var, Set.mem_sdiff, Set.mem_singleton_iff]
      exact ⟨fun hzy ↦ ⟨hzy, hzy ▸ hy⟩, fun h ↦ h.1⟩
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    simp [ih₁, ih₂, Set.union_sdiff_distrib]
  | box a ψ ih =>
    simp [ih]
  | max y ψ ih =>
    by_cases hy : y = x
    · subst hy
      ext z
      simp
    · ext z
      simp only [subst_max_ne hy, freeVars_max, ih, Set.mem_sdiff, Set.mem_singleton_iff]
      tauto

/-- Unfolding a closed `max x. ψ` formula yields a closed formula. -/
theorem isClosed_unfold {x : Var} {ψ : SHML Act Var} (h : (SHML.max x ψ).IsClosed) :
    (subst x (.max x ψ) ψ).IsClosed := by
  rw [IsClosed, freeVars_subst_of_isClosed h]
  exact h

/-- Update a semantic environment at variable `x`. -/
noncomputable def updateEnv (ρ : Var → Set (ωSequence Act)) (x : Var)
    (S : Set (ωSequence Act)) : Var → Set (ωSequence Act) :=
  fun y ↦ by
    classical
    exact if y = x then S else ρ y

/-- Reading `updateEnv` at the updated variable returns the new value. -/
@[simp] theorem updateEnv_same (ρ : Var → Set (ωSequence Act)) (x : Var)
    (S : Set (ωSequence Act)) : updateEnv ρ x S x = S := by
  classical
  simp [updateEnv]

/-- Reading `updateEnv` at a distinct variable leaves the environment unchanged. -/
theorem updateEnv_ne (ρ : Var → Set (ωSequence Act)) {x y : Var} (h : y ≠ x)
    (S : Set (ωSequence Act)) : updateEnv ρ x S y = ρ y := by
  classical
  simp [updateEnv, h]

/-- Updating an environment preserves pointwise monotonicity. -/
theorem updateEnv_mono {ρ₁ ρ₂ : Var → Set (ωSequence Act)} {x : Var}
    {S₁ S₂ : Set (ωSequence Act)} (hρ : ρ₁ ≤ ρ₂) (hS : S₁ ⊆ S₂) :
    updateEnv ρ₁ x S₁ ≤ updateEnv ρ₂ x S₂ := by
  intro y
  by_cases hy : y = x
  · subst hy
    simpa using hS
  · simpa [updateEnv_ne _ hy] using hρ y

/-- Linear-time denotational semantics of `sHML` as a monotone map from recursion-variable
environments to sets of infinite traces (`Cslib.ωSequence Act`), using Knaster–Tarski greatest
fixed points (`OrderHom.gfp`). -/
noncomputable def evalHom :
    SHML Act Var → (Var → Set (ωSequence Act)) →o Set (ωSequence Act)
  | .tt => OrderHom.const _ Set.univ
  | .ff => OrderHom.const _ ∅
  | .and ψ₁ ψ₂ =>
      ⟨fun ρ ↦ evalHom ψ₁ ρ ∩ evalHom ψ₂ ρ, fun _ _ h ↦
        Set.inter_subset_inter ((evalHom ψ₁).monotone h) ((evalHom ψ₂).monotone h)⟩
  | .box a ψ =>
      ⟨fun ρ ↦ {t : ωSequence Act | t.head = a → t.tail ∈ evalHom ψ ρ},
        fun _ _ h _ ht ha ↦ (evalHom ψ).monotone h (ht ha)⟩
  | .max x ψ =>
      ⟨fun ρ ↦
        OrderHom.gfp
          ⟨fun S ↦ evalHom ψ (updateEnv ρ x S), fun _ _ hS ↦
            (evalHom ψ).monotone (updateEnv_mono le_rfl hS)⟩,
        fun ρ₁ ρ₂ hρ ↦ by
          apply OrderHom.le_gfp
          have hfp := OrderHom.map_gfp
            ⟨fun S ↦ evalHom ψ (updateEnv ρ₁ x S), fun _ _ hS ↦
              (evalHom ψ).monotone (updateEnv_mono le_rfl hS)⟩
          calc
            OrderHom.gfp ⟨fun S ↦ evalHom ψ (updateEnv ρ₁ x S), _⟩
                = evalHom ψ (updateEnv ρ₁ x
                    (OrderHom.gfp ⟨fun S ↦ evalHom ψ (updateEnv ρ₁ x S), _⟩)) := hfp.symm
            _ ⊆ evalHom ψ (updateEnv ρ₂ x
                    (OrderHom.gfp ⟨fun S ↦ evalHom ψ (updateEnv ρ₁ x S), _⟩)) :=
                (evalHom ψ).monotone (updateEnv_mono hρ Set.Subset.rfl)⟩
  | .var x => ⟨fun ρ ↦ ρ x, fun _ _ h ↦ h x⟩

/-- Denotation of an `sHML` formula under environment `ρ`. -/
noncomputable def eval (ψ : SHML Act Var) (ρ : Var → Set (ωSequence Act)) :
    Set (ωSequence Act) :=
  evalHom ψ ρ

/-- Denotation of `SHML.tt`. -/
@[simp] theorem eval_tt (ρ : Var → Set (ωSequence Act)) :
    eval (SHML.tt : SHML Act Var) ρ = Set.univ := by rfl

/-- Denotation of `SHML.ff`. -/
@[simp] theorem eval_ff (ρ : Var → Set (ωSequence Act)) :
    eval (SHML.ff : SHML Act Var) ρ = ∅ := by rfl

/-- Denotation of a conjunction. -/
@[simp] theorem eval_and (ψ₁ ψ₂ : SHML Act Var) (ρ : Var → Set (ωSequence Act)) :
    eval (.and ψ₁ ψ₂) ρ = eval ψ₁ ρ ∩ eval ψ₂ ρ := by rfl

/-- Denotation of a box modality. -/
@[simp] theorem eval_box (a : Act) (ψ : SHML Act Var) (ρ : Var → Set (ωSequence Act)) :
    eval (.box a ψ) ρ = {t : ωSequence Act | t.head = a → t.tail ∈ eval ψ ρ} := by rfl

/-- Denotation of a variable. -/
@[simp] theorem eval_var (x : Var) (ρ : Var → Set (ωSequence Act)) :
    eval (.var x) ρ = ρ x := by rfl

/-- Environment monotonicity of `SHML.eval`. -/
theorem eval_mono (ψ : SHML Act Var) {ρ₁ ρ₂ : Var → Set (ωSequence Act)} (h : ρ₁ ≤ ρ₂) :
    eval ψ ρ₁ ⊆ eval ψ ρ₂ :=
  (evalHom ψ).monotone h

/-- Greatest fixed-point unfolding equation for `max x. ψ`. -/
theorem eval_max_unfold (x : Var) (ψ : SHML Act Var) (ρ : Var → Set (ωSequence Act)) :
    eval (.max x ψ) ρ = eval ψ (updateEnv ρ x (eval (.max x ψ) ρ)) :=
  (OrderHom.map_gfp
    ⟨fun S ↦ evalHom ψ (updateEnv ρ x S), fun _ _ hS ↦
      (evalHom ψ).monotone (updateEnv_mono le_rfl hS)⟩).symm

/-- Coinduction principle for `max x. ψ`. -/
theorem subset_eval_max {x : Var} {ψ : SHML Act Var} {ρ : Var → Set (ωSequence Act)}
    {S : Set (ωSequence Act)} (hS : S ⊆ eval ψ (updateEnv ρ x S)) :
    S ⊆ eval (.max x ψ) ρ :=
  OrderHom.le_gfp (f := ⟨fun T ↦ evalHom ψ (updateEnv ρ x T), fun _ _ hT ↦
    (evalHom ψ).monotone (updateEnv_mono le_rfl hT)⟩) hS

/-- Semantics of `ψ` depends only on the values of `ρ` at free variables of `ψ`. -/
theorem eval_congr {ψ : SHML Act Var} {ρ₁ ρ₂ : Var → Set (ωSequence Act)}
    (h : ∀ x ∈ ψ.freeVars, ρ₁ x = ρ₂ x) : eval ψ ρ₁ = eval ψ ρ₂ := by
  induction ψ generalizing ρ₁ ρ₂ with
  | tt | ff => rfl
  | var x => exact h x rfl
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    simp only [eval_and]
    rw [ih₁ (fun x hx ↦ h x (Or.inl hx)), ih₂ (fun x hx ↦ h x (Or.inr hx))]
  | box a ψ ih =>
    simp only [eval_box]
    rw [ih h]
  | max x ψ ih =>
    apply Set.Subset.antisymm
    · apply subset_eval_max
      rw [← ih (ρ₁ := updateEnv ρ₁ x (eval (.max x ψ) ρ₁))
          (ρ₂ := updateEnv ρ₂ x (eval (.max x ψ) ρ₁))]
      · exact (eval_max_unfold x ψ ρ₁).subset
      · intro y hy
        by_cases hyx : y = x
        · subst hyx; simp
        · simp [updateEnv_ne _ hyx, h y ⟨hy, hyx⟩]
    · apply subset_eval_max
      rw [← ih (ρ₁ := updateEnv ρ₂ x (eval (.max x ψ) ρ₂))
          (ρ₂ := updateEnv ρ₁ x (eval (.max x ψ) ρ₂))]
      · exact (eval_max_unfold x ψ ρ₂).subset
      · intro y hy
        by_cases hyx : y = x
        · subst hyx; simp
        · simp [updateEnv_ne _ hyx, (h y ⟨hy, hyx⟩).symm]

/-- Closed `sHML` formulae are invariant under the variable environment. -/
theorem eval_of_isClosed {ψ : SHML Act Var} (hψ : ψ.IsClosed)
    (ρ₁ ρ₂ : Var → Set (ωSequence Act)) : eval ψ ρ₁ = eval ψ ρ₂ :=
  eval_congr fun _ hx ↦ by rw [hψ] at hx; exact False.elim hx

/-- Semantic substitution lemma for closed replacements `e`. -/
theorem eval_subst_of_isClosed {x : Var} {e ψ : SHML Act Var} (he : e.IsClosed)
    (ρ : Var → Set (ωSequence Act)) :
    eval (subst x e ψ) ρ = eval ψ (updateEnv ρ x (eval e ρ)) := by
  induction ψ generalizing ρ with
  | tt | ff => simp
  | var y =>
    by_cases hy : y = x
    · subst hy; simp
    · simp [subst_var_ne hy, updateEnv_ne _ hy]
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    simp [ih₁, ih₂]
  | box a ψ ih =>
    simp [ih]
  | max y ψ ih =>
    by_cases hy : y = x
    · subst hy
      rw [subst_max_self]
      apply eval_congr
      intro z hz
      exact (updateEnv_ne ρ hz.2 _).symm
    · rw [subst_max_ne hy]
      apply Set.Subset.antisymm
      · apply subset_eval_max
        have hstep := (eval_max_unfold y (subst x e ψ) ρ).subset
        rw [ih (updateEnv ρ y (eval (.max y (subst x e ψ)) ρ))] at hstep
        refine hstep.trans (Eq.subset ?_)
        apply eval_congr
        intro z _
        by_cases hzy : z = y
        · subst hzy
          simp [updateEnv_ne _ hy]
        · by_cases hzx : z = x
          · subst hzx
            rw [updateEnv_same, updateEnv_ne _ (Ne.symm hy), updateEnv_same]
            exact eval_of_isClosed he _ _
          · simp [updateEnv_ne _ hzy, updateEnv_ne _ hzx]
      · apply subset_eval_max
        have hstep := (eval_max_unfold y ψ (updateEnv ρ x (eval e ρ))).subset
        refine hstep.trans (Eq.subset ?_)
        rw [ih (updateEnv ρ y (eval (.max y ψ) (updateEnv ρ x (eval e ρ))))]
        apply eval_congr
        intro z _
        by_cases hzy : z = y
        · subst hzy
          simp [updateEnv_ne _ hy]
        · by_cases hzx : z = x
          · subst hzx
            rw [updateEnv_same, updateEnv_ne _ (Ne.symm hy), updateEnv_same]
            exact eval_of_isClosed he _ _
          · simp [updateEnv_ne _ hzy, updateEnv_ne _ hzx]

/-- Syntactic unfolding of a closed `max x. ψ` formula preserves semantics. -/
theorem eval_max_eq_eval_subst {x : Var} {ψ : SHML Act Var} (h : (SHML.max x ψ).IsClosed)
    (ρ : Var → Set (ωSequence Act)) :
    eval (.max x ψ) ρ = eval (subst x (.max x ψ) ψ) ρ := by
  rw [eval_subst_of_isClosed h, ← eval_max_unfold]

/-- Satisfaction of an `sHML` formula `ψ` by an infinite trace `t : Cslib.ωSequence Act`
(evaluated under the empty environment; independent of environment for closed formulae). -/
def Satisfies (ψ : SHML Act Var) (t : ωSequence Act) : Prop :=
  t ∈ eval ψ (fun _ ↦ ∅)

/-- `Satisfies` agrees with membership in `eval ψ ρ` for any environment `ρ` when `ψ` is closed. -/
theorem satisfies_iff_mem_eval {ψ : SHML Act Var} (hψ : ψ.IsClosed)
    (ρ : Var → Set (ωSequence Act)) (t : ωSequence Act) :
    ψ.Satisfies t ↔ t ∈ eval ψ ρ := by
  rw [Satisfies, eval_of_isClosed hψ (fun _ ↦ ∅) ρ]

/-- Every trace satisfies `SHML.tt`. -/
@[simp] theorem satisfies_tt (t : ωSequence Act) : (SHML.tt : SHML Act Var).Satisfies t := by
  trivial

/-- No trace satisfies `SHML.ff`. -/
@[simp] theorem not_satisfies_ff (t : ωSequence Act) : ¬ (SHML.ff : SHML Act Var).Satisfies t := by
  exact id

/-- Conjunction satisfaction characterization. -/
theorem satisfies_and_iff (ψ₁ ψ₂ : SHML Act Var) (t : ωSequence Act) :
    (SHML.and ψ₁ ψ₂).Satisfies t ↔ ψ₁.Satisfies t ∧ ψ₂.Satisfies t := by rfl

/-- Box satisfaction characterization. -/
theorem satisfies_box_iff (a : Act) (ψ : SHML Act Var) (t : ωSequence Act) :
    (SHML.box a ψ).Satisfies t ↔ (t.head = a → ψ.Satisfies t.tail) := by rfl

/-- Unfolding satisfaction for a closed `max` formula. -/
theorem satisfies_max_iff_unfold {x : Var} {ψ : SHML Act Var} (h : (SHML.max x ψ).IsClosed)
    (t : ωSequence Act) :
    (SHML.max x ψ).Satisfies t ↔ (subst x (.max x ψ) ψ).Satisfies t := by
  simp only [Satisfies, eval_max_eq_eval_subst h]

end SHML

/-- Syntax of `Hyper¹-sHML` (Definition 1, `main.tex:258-289`), parameterized by actions `Act`,
recursion variables `Var`, and trace variables `TraceVar`. -/
inductive Hyper1SHML (Act : Type u) (Var : Type v) (TraceVar : Type w) :
    Type (max u v w) where
  /-- Existential trace quantifier `∃_π ψ`. -/
  | existsTrace (π : TraceVar) (ψ : SHML Act Var)
  /-- Universal trace quantifier `∀_π ψ`. -/
  | forallTrace (π : TraceVar) (ψ : SHML Act Var)
  /-- Top-level disjunction `φ₁ ⊔ φ₂`. -/
  | sup (φ₁ φ₂ : Hyper1SHML Act Var TraceVar)
  /-- Top-level conjunction `φ₁ ⊓ φ₂`. -/
  | inf (φ₁ φ₂ : Hyper1SHML Act Var TraceVar)
  deriving DecidableEq, Repr

namespace Hyper1SHML

variable {Act : Type u} {Var : Type v} {TraceVar : Type w}

/-- Structural size (number of top-level connectives and quantifiers) of a `Hyper¹-sHML`
formula. -/
def size : Hyper1SHML Act Var TraceVar → ℕ
  | .existsTrace _ _ => 1
  | .forallTrace _ _ => 1
  | .sup φ₁ φ₂ => size φ₁ + size φ₂ + 1
  | .inf φ₁ φ₂ => size φ₁ + size φ₂ + 1

/-- Formula depth of a `Hyper¹-sHML` formula (nesting depth of circuit connectives). -/
def depth : Hyper1SHML Act Var TraceVar → ℕ
  | .existsTrace _ _ => 1
  | .forallTrace _ _ => 1
  | .sup φ₁ φ₂ => max (depth φ₁) (depth φ₂) + 1
  | .inf φ₁ φ₂ => max (depth φ₁) (depth φ₂) + 1

/-- Formula size on `existsTrace`. -/
@[simp] theorem size_existsTrace (π : TraceVar) (ψ : SHML Act Var) :
    (Hyper1SHML.existsTrace π ψ).size = 1 := by rfl

/-- Formula size on `forallTrace`. -/
@[simp] theorem size_forallTrace (π : TraceVar) (ψ : SHML Act Var) :
    (Hyper1SHML.forallTrace π ψ).size = 1 := by rfl

/-- Formula size on `sup`. -/
@[simp] theorem size_sup (φ₁ φ₂ : Hyper1SHML Act Var TraceVar) :
    (Hyper1SHML.sup φ₁ φ₂).size = φ₁.size + φ₂.size + 1 := by rfl

/-- Formula size on `inf`. -/
@[simp] theorem size_inf (φ₁ φ₂ : Hyper1SHML Act Var TraceVar) :
    (Hyper1SHML.inf φ₁ φ₂).size = φ₁.size + φ₂.size + 1 := by rfl

/-- Formula depth on `existsTrace`. -/
@[simp] theorem depth_existsTrace (π : TraceVar) (ψ : SHML Act Var) :
    (Hyper1SHML.existsTrace π ψ).depth = 1 := by rfl

/-- Formula depth on `forallTrace`. -/
@[simp] theorem depth_forallTrace (π : TraceVar) (ψ : SHML Act Var) :
    (Hyper1SHML.forallTrace π ψ).depth = 1 := by rfl

/-- Formula depth on `sup`. -/
@[simp] theorem depth_sup (φ₁ φ₂ : Hyper1SHML Act Var TraceVar) :
    (Hyper1SHML.sup φ₁ φ₂).depth = max φ₁.depth φ₂.depth + 1 := by rfl

/-- Formula depth on `inf`. -/
@[simp] theorem depth_inf (φ₁ φ₂ : Hyper1SHML Act Var TraceVar) :
    (Hyper1SHML.inf φ₁ φ₂).depth = max φ₁.depth φ₂.depth + 1 := by rfl

/-- Formula depth is always bounded by formula size (`main.tex:608`). -/
theorem depth_le_size (φ : Hyper1SHML Act Var TraceVar) : φ.depth ≤ φ.size := by
  induction φ with
  | existsTrace _ _ | forallTrace _ _ => exact le_rfl
  | sup _ _ ih₁ ih₂ | inf _ _ ih₁ ih₂ =>
    simp only [depth, size]
    omega

/-- Formula size is always positive. -/
theorem size_pos (φ : Hyper1SHML Act Var TraceVar) : 0 < φ.size := by
  cases φ <;> simp [size]

/-- Formula depth is always positive. -/
theorem depth_pos (φ : Hyper1SHML Act Var TraceVar) : 0 < φ.depth := by
  cases φ <;> simp [depth]

/-- Closedness of a `Hyper¹-sHML` formula (`main.tex:303`): every local `sHML` subformula is
closed. -/
def IsClosed : Hyper1SHML Act Var TraceVar → Prop
  | .existsTrace _ ψ => ψ.IsClosed
  | .forallTrace _ ψ => ψ.IsClosed
  | .sup φ₁ φ₂ => IsClosed φ₁ ∧ IsClosed φ₂
  | .inf φ₁ φ₂ => IsClosed φ₁ ∧ IsClosed φ₂

/-- Guardedness of a `Hyper¹-sHML` formula: every local `sHML` subformula is guarded. -/
def IsGuarded : Hyper1SHML Act Var TraceVar → Prop
  | .existsTrace _ ψ => ψ.IsGuarded
  | .forallTrace _ ψ => ψ.IsGuarded
  | .sup φ₁ φ₂ => IsGuarded φ₁ ∧ IsGuarded φ₂
  | .inf φ₁ φ₂ => IsGuarded φ₁ ∧ IsGuarded φ₂

/-- Closedness on `existsTrace`. -/
@[simp] theorem isClosed_existsTrace_iff (π : TraceVar) (ψ : SHML Act Var) :
    (Hyper1SHML.existsTrace π ψ).IsClosed ↔ ψ.IsClosed := by rfl

/-- Closedness on `forallTrace`. -/
@[simp] theorem isClosed_forallTrace_iff (π : TraceVar) (ψ : SHML Act Var) :
    (Hyper1SHML.forallTrace π ψ).IsClosed ↔ ψ.IsClosed := by rfl

/-- Closedness on `sup`. -/
theorem isClosed_sup_iff (φ₁ φ₂ : Hyper1SHML Act Var TraceVar) :
    (Hyper1SHML.sup φ₁ φ₂).IsClosed ↔ φ₁.IsClosed ∧ φ₂.IsClosed := by rfl

/-- Closedness on `inf`. -/
theorem isClosed_inf_iff (φ₁ φ₂ : Hyper1SHML Act Var TraceVar) :
    (Hyper1SHML.inf φ₁ φ₂).IsClosed ↔ φ₁.IsClosed ∧ φ₂.IsClosed := by rfl

/-- Guardedness on `existsTrace`. -/
@[simp] theorem isGuarded_existsTrace_iff (π : TraceVar) (ψ : SHML Act Var) :
    (Hyper1SHML.existsTrace π ψ).IsGuarded ↔ ψ.IsGuarded := by rfl

/-- Guardedness on `forallTrace`. -/
@[simp] theorem isGuarded_forallTrace_iff (π : TraceVar) (ψ : SHML Act Var) :
    (Hyper1SHML.forallTrace π ψ).IsGuarded ↔ ψ.IsGuarded := by rfl

/-- Guardedness on `sup`. -/
theorem isGuarded_sup_iff (φ₁ φ₂ : Hyper1SHML Act Var TraceVar) :
    (Hyper1SHML.sup φ₁ φ₂).IsGuarded ↔ φ₁.IsGuarded ∧ φ₂.IsGuarded := by rfl

/-- Guardedness on `inf`. -/
theorem isGuarded_inf_iff (φ₁ φ₂ : Hyper1SHML Act Var TraceVar) :
    (Hyper1SHML.inf φ₁ φ₂).IsGuarded ↔ φ₁.IsGuarded ∧ φ₂.IsGuarded := by rfl

/-- Satisfaction of a `Hyper¹-sHML` formula over an indexed finite tuple of infinite traces
`T : Fin k → Cslib.ωSequence Act` (`main.tex:291-303`). -/
def SatisfiesTuple {k : ℕ} (T : Fin k → ωSequence Act) :
    Hyper1SHML Act Var TraceVar → Prop
  | .existsTrace _ ψ => ∃ i : Fin k, ψ.Satisfies (T i)
  | .forallTrace _ ψ => ∀ i : Fin k, ψ.Satisfies (T i)
  | .sup φ₁ φ₂ => SatisfiesTuple T φ₁ ∨ SatisfiesTuple T φ₂
  | .inf φ₁ φ₂ => SatisfiesTuple T φ₁ ∧ SatisfiesTuple T φ₂

/-- Satisfaction of a `Hyper¹-sHML` formula over a finite set of infinite traces
`T : Finset (Cslib.ωSequence Act)` (`main.tex:291-303`). -/
def SatisfiesSet (T : Finset (ωSequence Act)) : Hyper1SHML Act Var TraceVar → Prop
  | .existsTrace _ ψ => ∃ t ∈ T, ψ.Satisfies t
  | .forallTrace _ ψ => ∀ t ∈ T, ψ.Satisfies t
  | .sup φ₁ φ₂ => SatisfiesSet T φ₁ ∨ SatisfiesSet T φ₂
  | .inf φ₁ φ₂ => SatisfiesSet T φ₁ ∧ SatisfiesSet T φ₂

/-- `SatisfiesTuple` characterization for `existsTrace`. -/
theorem satisfiesTuple_existsTrace_iff {k : ℕ} (T : Fin k → ωSequence Act)
    (π : TraceVar) (ψ : SHML Act Var) :
    (Hyper1SHML.existsTrace π ψ).SatisfiesTuple T ↔ ∃ i : Fin k, ψ.Satisfies (T i) := by rfl

/-- `SatisfiesTuple` characterization for `forallTrace`. -/
theorem satisfiesTuple_forallTrace_iff {k : ℕ} (T : Fin k → ωSequence Act)
    (π : TraceVar) (ψ : SHML Act Var) :
    (Hyper1SHML.forallTrace π ψ).SatisfiesTuple T ↔ ∀ i : Fin k, ψ.Satisfies (T i) := by rfl

/-- `SatisfiesTuple` characterization for `sup`. -/
theorem satisfiesTuple_sup_iff {k : ℕ} (T : Fin k → ωSequence Act)
    (φ₁ φ₂ : Hyper1SHML Act Var TraceVar) :
    (Hyper1SHML.sup φ₁ φ₂).SatisfiesTuple T ↔ φ₁.SatisfiesTuple T ∨ φ₂.SatisfiesTuple T := by rfl

/-- `SatisfiesTuple` characterization for `inf`. -/
theorem satisfiesTuple_inf_iff {k : ℕ} (T : Fin k → ωSequence Act)
    (φ₁ φ₂ : Hyper1SHML Act Var TraceVar) :
    (Hyper1SHML.inf φ₁ φ₂).SatisfiesTuple T ↔ φ₁.SatisfiesTuple T ∧ φ₂.SatisfiesTuple T := by rfl

/-- `SatisfiesSet` characterization for `existsTrace`. -/
theorem satisfiesSet_existsTrace_iff (T : Finset (ωSequence Act))
    (π : TraceVar) (ψ : SHML Act Var) :
    (Hyper1SHML.existsTrace π ψ).SatisfiesSet T ↔ ∃ t ∈ T, ψ.Satisfies t := by rfl

/-- `SatisfiesSet` characterization for `forallTrace`. -/
theorem satisfiesSet_forallTrace_iff (T : Finset (ωSequence Act))
    (π : TraceVar) (ψ : SHML Act Var) :
    (Hyper1SHML.forallTrace π ψ).SatisfiesSet T ↔ ∀ t ∈ T, ψ.Satisfies t := by rfl

/-- `SatisfiesSet` characterization for `sup`. -/
theorem satisfiesSet_sup_iff (T : Finset (ωSequence Act))
    (φ₁ φ₂ : Hyper1SHML Act Var TraceVar) :
    (Hyper1SHML.sup φ₁ φ₂).SatisfiesSet T ↔ φ₁.SatisfiesSet T ∨ φ₂.SatisfiesSet T := by rfl

/-- `SatisfiesSet` characterization for `inf`. -/
theorem satisfiesSet_inf_iff (T : Finset (ωSequence Act))
    (φ₁ φ₂ : Hyper1SHML Act Var TraceVar) :
    (Hyper1SHML.inf φ₁ φ₂).SatisfiesSet T ↔ φ₁.SatisfiesSet T ∧ φ₂.SatisfiesSet T := by rfl

/-- `SatisfiesTuple` and `SatisfiesSet` coincide along any bijection `e : Fin T.card ≃ T`. -/
theorem satisfiesTuple_iff_satisfiesSet {T : Finset (ωSequence Act)}
    (e : Fin T.card ≃ T) (φ : Hyper1SHML Act Var TraceVar) :
    SatisfiesTuple (fun i ↦ (e i).1) φ ↔ SatisfiesSet T φ := by
  induction φ with
  | existsTrace _ ψ =>
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨(e i).1, (e i).2, hi⟩
    · rintro ⟨t, ht, hsat⟩
      exact ⟨e.symm ⟨t, ht⟩, by simpa using hsat⟩
  | forallTrace _ ψ =>
    constructor
    · intro h t ht
      simpa using h (e.symm ⟨t, ht⟩)
    · intro h i
      exact h (e i).1 (e i).2
  | sup _ _ ih₁ ih₂ =>
    exact or_congr ih₁ ih₂
  | inf _ _ ih₁ ih₂ =>
    exact and_congr ih₁ ih₂

/-- `SatisfiesTuple` is invariant under reindexing by a permutation `σ : Fin k ≃ Fin k`. -/
theorem satisfiesTuple_comp_equiv {k : ℕ} (T : Fin k → ωSequence Act)
    (σ : Fin k ≃ Fin k) (φ : Hyper1SHML Act Var TraceVar) :
    SatisfiesTuple (T ∘ σ) φ ↔ SatisfiesTuple T φ := by
  induction φ with
  | existsTrace _ _ =>
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨σ i, hi⟩, fun ⟨j, hj⟩ ↦ ⟨σ.symm j, by simpa using hj⟩⟩
  | forallTrace _ _ =>
    exact ⟨fun h j ↦ by simpa using h (σ.symm j), fun h i ↦ h (σ i)⟩
  | sup _ _ ih₁ ih₂ => exact or_congr ih₁ ih₂
  | inf _ _ ih₁ ih₂ => exact and_congr ih₁ ih₂

end Hyper1SHML

/-- Two-action alphabet `{a, b}` used in Example 1 and Figure 1 (`main.tex:305-306, 363-449`). -/
inductive TwoAct : Type where
  /-- Action `a`. -/
  | a
  /-- Action `b`. -/
  | b
  deriving DecidableEq, Repr

/-- The `Hyper¹-sHML` formula from Example 1 (`main.tex:305-306`, ):
`∀_π [a] ff ⊓ ∃_π [b] (max x. ([a] ff ∧ [b] x))` over `{a, b}`. -/
def ex1Formula : Hyper1SHML TwoAct Unit Unit :=
  .inf
    (.forallTrace () (.box .a .ff))
    (.existsTrace () (.box .b (.max () (.and (.box .a .ff) (.box .b (.var ()))))))

/-- The Example 1 formula is closed. -/
theorem ex1Formula_isClosed : ex1Formula.IsClosed := by
  refine ⟨?_, ?_⟩
  · rw [Hyper1SHML.isClosed_forallTrace_iff, SHML.isClosed_box_iff]
    exact SHML.isClosed_ff
  · rw [Hyper1SHML.isClosed_existsTrace_iff, SHML.isClosed_box_iff, SHML.isClosed_max_iff]
    intro x _
    exact Set.mem_singleton_iff.mpr (Subsingleton.elim x ())

/-- The Example 1 formula is guarded. -/
theorem ex1Formula_isGuarded : ex1Formula.IsGuarded := by
  refine ⟨trivial, ?_⟩
  rw [Hyper1SHML.isGuarded_existsTrace_iff, SHML.isGuarded_box_iff, SHML.isGuarded_max_iff]
  refine ⟨?_, trivial, trivial⟩
  rw [SHML.hasUnguardedVar_and_iff]
  rintro (h | h) <;> exact h

/-- Helper characterization of the inner fixed point `max x. ([a] ff ∧ [b] x)` over `{a, b}`:
it is satisfied precisely by the constant trace `b^ω`. -/
theorem ex1Inner_satisfies_iff (t : ωSequence TwoAct) :
    (SHML.max () (.and (.box TwoAct.a .ff) (.box .b (.var ())))).Satisfies t ↔
      t = ωSequence.const .b := by
  set ψ : SHML TwoAct Unit := .max () (.and (.box .a .ff) (.box .b (.var ())))
  have hclosed : ψ.IsClosed := by
    rw [SHML.isClosed_max_iff]
    intro x _
    exact Set.mem_singleton_iff.mpr (Subsingleton.elim x ())
  constructor
  · intro ht
    ext n
    change t n = TwoAct.b
    induction n generalizing t with
    | zero =>
      have hu := (SHML.satisfies_max_iff_unfold hclosed t).mp ht
      have ha : t.head ≠ .a := fun hhead ↦ hu.1 hhead
      cases h0 : t 0 with
      | a => exact False.elim (ha h0)
      | b => rfl
    | succ n ih =>
      have hu := (SHML.satisfies_max_iff_unfold hclosed t).mp ht
      have h0 : t.head = .b := by
        have ha : t.head ≠ .a := fun hhead ↦ hu.1 hhead
        cases hhead : t.head with
        | a => exact False.elim (ha hhead)
        | b => rfl
      have htail : ψ.Satisfies t.tail := by
        have h2 := hu.2 h0
        simpa [SHML.Satisfies, SHML.eval, ψ, SHML.subst_and, SHML.subst_box,
          SHML.subst_var_self] using h2
      exact ih t.tail htail
  · rintro rfl
    have hsub : ({ωSequence.const TwoAct.b} : Set (ωSequence TwoAct)) ⊆
        SHML.eval ψ (fun _ ↦ ∅) := by
      apply SHML.subset_eval_max
      intro s hs
      have hsb : s = ωSequence.const TwoAct.b := hs
      subst hsb
      refine ⟨?_, ?_⟩
      · intro ha
        cases ha
      · intro _
        have htail : (ωSequence.const TwoAct.b).tail = ωSequence.const TwoAct.b := by
          ext n; rfl
        change (ωSequence.const TwoAct.b).tail ∈
          SHML.eval (.var ()) (SHML.updateEnv (fun _ ↦ ∅) () {ωSequence.const TwoAct.b})
        rw [htail, SHML.eval_var, SHML.updateEnv_same]
        rfl
    exact hsub rfl

/-- Exact semantics of Example 1 (`main.tex:305-306`, ): over `{a, b}`,
a finite set of traces `T` satisfies `ex1Formula` iff no trace in `T` starts with `a`
and `b^ω ∈ T`. -/
theorem ex1Formula_satisfiesSet_iff (T : Finset (ωSequence TwoAct)) :
    ex1Formula.SatisfiesSet T ↔
      (∀ t ∈ T, t.head ≠ .a) ∧ ωSequence.const .b ∈ T := by
  constructor
  · rintro ⟨hforall, t, htT, hbox⟩
    have hnoa : ∀ s ∈ T, s.head ≠ .a := fun s hs hhead ↦ hforall s hs hhead
    refine ⟨hnoa, ?_⟩
    have hthead : t.head = .b := by
      cases h0 : t.head with
      | a => exact False.elim (hnoa t htT h0)
      | b => rfl
    have htail : t.tail = ωSequence.const .b :=
      (ex1Inner_satisfies_iff t.tail).mp (hbox hthead)
    have htb : t = ωSequence.const .b := by
      ext n
      cases n with
      | zero => exact hthead
      | succ n =>
        exact congrArg (fun s : ωSequence TwoAct ↦ s n) htail
    rwa [← htb]
  · rintro ⟨hnoa, hbmem⟩
    refine ⟨fun t ht hhead ↦ hnoa t ht hhead, ωSequence.const .b, hbmem, ?_⟩
    intro _
    have htail : (ωSequence.const TwoAct.b).tail = ωSequence.const TwoAct.b := by
      ext n; rfl
    rw [htail]
    exact (ex1Inner_satisfies_iff _).mpr rfl

end Papers.arxiv_2202_11570
