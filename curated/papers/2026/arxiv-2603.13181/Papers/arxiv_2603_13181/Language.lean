module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander V. Gheorghiu, "Verification of
   Robust Properties for Access Control Policies", arXiv:2603.13181,
   https://arxiv.org/abs/2603.13181. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Logics.Propositional.Defs
public import Mathlib.Data.Finset.Union
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Image

/-! # Syntax of Robust Property Formulas and Second-Order Atomic Clauses

This module defines the syntactic carriers for Alexander V. Gheorghiu,
*Verification of Robust Properties for Access Control Policies* (`arXiv:2603.13181`), Sections 3–4:

- `Formula`: robust property formulas (`atom`, corruption `0`, robust implication `⇒`,
  robust conjunction `⊗`, robust disjunction `⊕`, and defined negation `¬φ := φ ⇒ 0`),
  reusing `Cslib.Logic.PL.Proposition` directly.
- `Clause Atom n`: well-scoped clauses of the nested clausal logic programming language
  `H ::= A | H ⊃ H | ∀ X. H` (Section 4.1, `main.tex:746-753`) with `n` bound atomic
  predicate variables in scope; closed program clauses and goals are `Clause Atom 0`.
- `Program Atom`: finite sets of closed clauses (`Finset (Clause Atom 0)`).

## Main definitions

- `Formula`: abbreviation for `Cslib.Logic.PL.Proposition`.
- `Clause`: de Bruijn-indexed second-order atomic clauses `Clause Atom n`.
- `Program`: finite sets of closed clauses `Finset (Clause Atom 0)`.
- `Clause.substVar`, `Clause.openAtom`, `Clause.weaken`, `Clause.renameAtoms`,
  `Clause.atoms`, `Clause.size`, `programAtoms`, `renameProgram`.

## Main results

- `Clause.size_openAtom`, `Clause.size_renameAtoms`: size preservation under instantiation
  and atom renaming (used for predicative cut elimination).
- `Clause.renameAtoms_openAtom`: commutation of atom renaming with atomic instantiation.
- `Clause.openAtom_weaken`: instantiating a weakened closed clause leaves it unchanged.
- `renameProgram_update_id_of_notMem`: atom renaming fixing all atoms occurring in a program
  leaves the program unchanged.
-/

public section

namespace Papers.arxiv_2603_13181

universe u

/-- Robust property formulas over ground atoms `Atom` (Section 3, `main.tex:328-660`).
We reuse `Cslib.Logic.PL.Proposition` directly:
- `.atom a` represents an atomic property `A`,
- `.falsum` represents policy corruption `0`,
- `.imp φ ψ` represents robust implication `φ ⇒ ψ`,
- `.and φ ψ` represents robust conjunction `φ ⊗ ψ`,
- `.or φ ψ` represents robust disjunction `φ ⊕ ψ`,
- `.neg φ` is `φ ⇒ 0` (negation as implication into corruption). -/
abbrev Formula (Atom : Type u) : Type u :=
  Cslib.Logic.PL.Proposition Atom

/-- Clauses of the second-order atomic logic programming language
`H ::= A | H ⊃ H | ∀ X. H` (Section 4.1, `main.tex:746-751`) with `n` bound atomic
predicate variables in scope. Closed clauses (program rules and queries) have type
`Clause Atom 0`. -/
inductive Clause (Atom : Type u) : ℕ → Type u where
  /-- A ground atomic formula `A ∈ 𝔸`. -/
  | atom {n : ℕ} (a : Atom) : Clause Atom n
  /-- A bound atomic predicate variable `X` (de Bruijn index in `Fin n`). -/
  | var {n : ℕ} (i : Fin n) : Clause Atom n
  /-- Nested implication `H₁ ⊃ H₂`. -/
  | imp {n : ℕ} (lhs rhs : Clause Atom n) : Clause Atom n
  /-- Atomic second-order universal quantification `∀ X. H`. -/
  | all {n : ℕ} (body : Clause Atom (n + 1)) : Clause Atom n

/-- A logic program (policy) is a finite set of closed clauses (`main.tex:751-752`). -/
abbrev Program (Atom : Type u) : Type u :=
  Finset (Clause Atom 0)

namespace Clause

section DecEq

variable {Atom : Type u} [DecidableEq Atom]

/-- Structural decidable equality for well-scoped clauses. -/
@[expose] def decEq : ∀ {n : ℕ} (c₁ c₂ : Clause Atom n), Decidable (c₁ = c₂)
  | _, .atom a, .atom b =>
      if h : a = b then isTrue (h ▸ rfl)
      else isFalse (fun hc => h (by cases hc; rfl))
  | _, .var i, .var j =>
      if h : i = j then isTrue (h ▸ rfl)
      else isFalse (fun hc => h (by cases hc; rfl))
  | _, .imp l₁ r₁, .imp l₂ r₂ =>
      match decEq l₁ l₂, decEq r₁ r₂ with
      | isTrue hl, isTrue hr => isTrue (hl ▸ hr ▸ rfl)
      | isFalse hl, _ => isFalse (fun hc => hl (by cases hc; rfl))
      | _, isFalse hr => isFalse (fun hc => hr (by cases hc; rfl))
  | _, .all b₁, .all b₂ =>
      match decEq b₁ b₂ with
      | isTrue hb => isTrue (hb ▸ rfl)
      | isFalse hb => isFalse (fun hc => hb (by cases hc; rfl))
  | _, .atom _, .var _ => isFalse (fun hc => by cases hc)
  | _, .atom _, .imp _ _ => isFalse (fun hc => by cases hc)
  | _, .atom _, .all _ => isFalse (fun hc => by cases hc)
  | _, .var _, .atom _ => isFalse (fun hc => by cases hc)
  | _, .var _, .imp _ _ => isFalse (fun hc => by cases hc)
  | _, .var _, .all _ => isFalse (fun hc => by cases hc)
  | _, .imp _ _, .atom _ => isFalse (fun hc => by cases hc)
  | _, .imp _ _, .var _ => isFalse (fun hc => by cases hc)
  | _, .imp _ _, .all _ => isFalse (fun hc => by cases hc)
  | _, .all _, .atom _ => isFalse (fun hc => by cases hc)
  | _, .all _, .var _ => isFalse (fun hc => by cases hc)
  | _, .all _, .imp _ _ => isFalse (fun hc => by cases hc)

instance instDecidableEq {n : ℕ} : DecidableEq (Clause Atom n) :=
  fun c₁ c₂ => Clause.decEq c₁ c₂

end DecEq

section Operations

variable {Atom : Type u}

/-- Lift a variable substitution `Fin m → Atom ⊕ Fin n` under one `∀` binder. -/
@[expose] def liftSubst {m n : ℕ} (f : Fin m → Atom ⊕ Fin n) :
    Fin (m + 1) → Atom ⊕ Fin (n + 1) :=
  Fin.cases (.inr 0) (fun i => (f i).map id Fin.succ)

@[simp]
theorem liftSubst_zero {m n : ℕ} (f : Fin m → Atom ⊕ Fin n) :
    liftSubst f 0 = .inr 0 := rfl

@[simp]
theorem liftSubst_succ {m n : ℕ} (f : Fin m → Atom ⊕ Fin n) (i : Fin m) :
    liftSubst f i.succ = (f i).map id Fin.succ := rfl

/-- Compose two atomic variable substitutions. -/
@[expose] def compSubst {k m n : ℕ} (g : Fin m → Atom ⊕ Fin n)
    (f : Fin k → Atom ⊕ Fin m) (i : Fin k) : Atom ⊕ Fin n :=
  match f i with
  | .inl a => .inl a
  | .inr j => g j

/-- Simultaneously replace each bound variable in `Fin m` with either a ground atom or a
bound variable in `Fin n`. -/
@[expose] def substVar {m n : ℕ} (f : Fin m → Atom ⊕ Fin n) :
    Clause Atom m → Clause Atom n
  | .atom a => .atom a
  | .var i =>
      match f i with
      | .inl a => .atom a
      | .inr j => .var j
  | .imp c₁ c₂ => .imp (c₁.substVar f) (c₂.substVar f)
  | .all c => .all (c.substVar (liftSubst f))

@[simp]
theorem substVar_atom {m n : ℕ} (f : Fin m → Atom ⊕ Fin n) (a : Atom) :
    (Clause.atom a).substVar f = .atom a := rfl

/-- Applying `substVar` to a bound variable mapped to a ground atom produces that atom. -/
theorem substVar_var_inl {m n : ℕ} {f : Fin m → Atom ⊕ Fin n} {i : Fin m} {a : Atom}
    (h : f i = .inl a) : (Clause.var i).substVar f = .atom a := by
  simp [substVar, h]

/-- Applying `substVar` to a bound variable mapped to another variable produces that variable. -/
theorem substVar_var_inr {m n : ℕ} {f : Fin m → Atom ⊕ Fin n} {i : Fin m} {j : Fin n}
    (h : f i = .inr j) : (Clause.var i).substVar f = .var j := by
  simp [substVar, h]

@[simp]
theorem substVar_imp {m n : ℕ} (f : Fin m → Atom ⊕ Fin n) (c₁ c₂ : Clause Atom m) :
    (c₁.imp c₂).substVar f = (c₁.substVar f).imp (c₂.substVar f) := rfl

@[simp]
theorem substVar_all {m n : ℕ} (f : Fin m → Atom ⊕ Fin n) (c : Clause Atom (m + 1)) :
    (Clause.all c).substVar f = .all (c.substVar (liftSubst f)) := rfl

/-- Instantiate the outermost bound variable `0 : Fin (n + 1)` of a clause with ground atom `a`,
corresponding to `G[a/X]` in `main.tex:773-776`. -/
@[expose] def openAtom {n : ℕ} (a : Atom) (c : Clause Atom (n + 1)) : Clause Atom n :=
  c.substVar (Fin.cases (.inl a) (fun i => .inr i))

/-- Characterization of `openAtom` as a single-variable `substVar`. -/
theorem openAtom_eq_substVar {n : ℕ} (a : Atom) (c : Clause Atom (n + 1)) :
    c.openAtom a = c.substVar (Fin.cases (.inl a) (fun i => .inr i)) := rfl

/-- Embed a closed clause `Clause Atom 0` into any binder depth `n`. -/
@[expose] def weaken {n : ℕ} (c : Clause Atom 0) : Clause Atom n :=
  c.substVar Fin.elim0

/-- Rename every ground atom occurring in a clause along `σ : Atom → Atom`, leaving bound
variables untouched. -/
@[expose] def renameAtoms (σ : Atom → Atom) : ∀ {n : ℕ}, Clause Atom n → Clause Atom n
  | _, .atom a => .atom (σ a)
  | _, .var i => .var i
  | _, .imp c₁ c₂ => .imp (c₁.renameAtoms σ) (c₂.renameAtoms σ)
  | _, .all c => .all (c.renameAtoms σ)

/-- Syntactic size of a clause, counting every atom, variable, implication, and quantifier. -/
@[expose] def size : ∀ {n : ℕ}, Clause Atom n → ℕ
  | _, .atom _ => 1
  | _, .var _ => 1
  | _, .imp c₁ c₂ => c₁.size + c₂.size + 1
  | _, .all c => c.size + 1

@[simp]
theorem size_atom {n : ℕ} (a : Atom) : (Clause.atom (n := n) a).size = 1 := rfl

@[simp]
theorem size_var {n : ℕ} (i : Fin n) : (Clause.var (Atom := Atom) i).size = 1 := rfl

@[simp]
theorem size_imp {n : ℕ} (c₁ c₂ : Clause Atom n) :
    (c₁.imp c₂).size = c₁.size + c₂.size + 1 := rfl

@[simp]
theorem size_all {n : ℕ} (c : Clause Atom (n + 1)) :
    (Clause.all c).size = c.size + 1 := rfl

/-- Variable substitution preserves clause size because variables are replaced only by atoms
or variables (predicativity of atomic second-order quantification). -/
@[simp]
theorem size_substVar {m n : ℕ} (f : Fin m → Atom ⊕ Fin n) (c : Clause Atom m) :
    (c.substVar f).size = c.size := by
  induction c generalizing n with
  | atom _ => rfl
  | var i =>
      cases h : f i with
      | inl a => simp [substVar, h]
      | inr j => simp [substVar, h]
  | imp c₁ c₂ ih₁ ih₂ => simp [substVar, ih₁, ih₂]
  | all c ih => simp [substVar, ih]

/-- Instantiating an atomic quantifier with a ground atom preserves clause size. -/
@[simp]
theorem size_openAtom {n : ℕ} (a : Atom) (c : Clause Atom (n + 1)) :
    (c.openAtom a).size = c.size :=
  size_substVar _ c

/-- Atom renaming preserves clause size. -/
@[simp]
theorem size_renameAtoms {n : ℕ} (σ : Atom → Atom) (c : Clause Atom n) :
    (c.renameAtoms σ).size = c.size := by
  induction c with
  | atom _ => rfl
  | var _ => rfl
  | imp c₁ c₂ ih₁ ih₂ => simp [renameAtoms, ih₁, ih₂]
  | all c ih => simp [renameAtoms, ih]

@[simp]
theorem openAtom_atom {n : ℕ} (a b : Atom) :
    (Clause.atom (n := n + 1) b).openAtom a = .atom b := rfl

@[simp]
theorem openAtom_var_zero {n : ℕ} (a : Atom) :
    (Clause.var (0 : Fin (n + 1))).openAtom a = .atom a := rfl

@[simp]
theorem openAtom_var_succ {n : ℕ} (a : Atom) (i : Fin n) :
    (Clause.var i.succ).openAtom a = .var i := rfl

@[simp]
theorem openAtom_imp {n : ℕ} (a : Atom) (c₁ c₂ : Clause Atom (n + 1)) :
    (c₁.imp c₂).openAtom a = (c₁.openAtom a).imp (c₂.openAtom a) := rfl

@[simp]
theorem weaken_atom {n : ℕ} (a : Atom) :
    (Clause.atom a).weaken (n := n) = .atom a := rfl

@[simp]
theorem weaken_imp {n : ℕ} (c₁ c₂ : Clause Atom 0) :
    (c₁.imp c₂).weaken (n := n) = c₁.weaken.imp c₂.weaken := rfl

@[simp]
theorem renameAtoms_atom {n : ℕ} (σ : Atom → Atom) (a : Atom) :
    (Clause.atom (n := n) a).renameAtoms σ = .atom (σ a) := rfl

@[simp]
theorem renameAtoms_var {n : ℕ} (σ : Atom → Atom) (i : Fin n) :
    (Clause.var i).renameAtoms σ = .var i := rfl

@[simp]
theorem renameAtoms_imp {n : ℕ} (σ : Atom → Atom) (c₁ c₂ : Clause Atom n) :
    (c₁.imp c₂).renameAtoms σ = (c₁.renameAtoms σ).imp (c₂.renameAtoms σ) := rfl

@[simp]
theorem renameAtoms_all {n : ℕ} (σ : Atom → Atom) (c : Clause Atom (n + 1)) :
    (Clause.all c).renameAtoms σ = .all (c.renameAtoms σ) := rfl

/-- Applying the identity atom renaming leaves any clause unchanged. -/
@[simp]
theorem renameAtoms_id {n : ℕ} (c : Clause Atom n) :
    c.renameAtoms id = c := by
  induction c with
  | atom _ => rfl
  | var _ => rfl
  | imp c₁ c₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | all c ih => simp [ih]

/-- Atom renaming is functorial under function composition. -/
theorem renameAtoms_comp {n : ℕ} (σ τ : Atom → Atom) (c : Clause Atom n) :
    (c.renameAtoms τ).renameAtoms σ = c.renameAtoms (σ ∘ τ) := by
  induction c with
  | atom _ => rfl
  | var _ => rfl
  | imp c₁ c₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | all c ih => simp [ih]

private theorem liftSubst_compSubst {k m n : ℕ} (g : Fin m → Atom ⊕ Fin n)
    (f : Fin k → Atom ⊕ Fin m) :
    compSubst (liftSubst g) (liftSubst f) = liftSubst (compSubst g f) := by
  funext i
  refine Fin.cases ?_ ?_ i
  · rfl
  · intro j
    simp only [compSubst, liftSubst_succ]
    cases f j with
    | inl a => rfl
    | inr r => rfl

/-- Composition law for `substVar`. -/
theorem substVar_substVar {k m n : ℕ} (g : Fin m → Atom ⊕ Fin n)
    (f : Fin k → Atom ⊕ Fin m) (c : Clause Atom k) :
    (c.substVar f).substVar g = c.substVar (compSubst g f) := by
  induction c generalizing m n with
  | atom _ => rfl
  | var i =>
      simp only [substVar, compSubst]
      cases f i with
      | inl a => rfl
      | inr j => rfl
  | imp c₁ c₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | all c ih =>
      simp only [substVar_all, ih, liftSubst_compSubst]

/-- Substitution by the identity variable map `Sum.inr` leaves any clause unchanged. -/
theorem substVar_inr {n : ℕ} (c : Clause Atom n) :
    c.substVar Sum.inr = c := by
  induction c with
  | atom _ => rfl
  | var _ => rfl
  | imp c₁ c₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | @all k c ih =>
      have hlift : liftSubst (Atom := Atom) (Sum.inr : Fin k → Atom ⊕ Fin k) = Sum.inr := by
        funext i
        refine Fin.cases rfl (fun _ => rfl) i
      simp [hlift, ih]

/-- Instantiating a weakened closed clause with any atom recovers the original clause. -/
@[simp]
theorem openAtom_weaken (a : Atom) (c : Clause Atom 0) :
    (c.weaken (n := 1)).openAtom a = c := by
  unfold openAtom weaken
  rw [substVar_substVar]
  have h : compSubst (Fin.cases (.inl a) (fun i : Fin 0 => .inr i)) Fin.elim0 =
      (Sum.inr : Fin 0 → Atom ⊕ Fin 0) := by
    funext i
    exact Fin.elim0 i
  rw [h, substVar_inr]

private theorem liftSubst_map_inl {m n : ℕ} (σ : Atom → Atom) (f : Fin m → Atom ⊕ Fin n) :
    liftSubst (fun i => (f i).map σ id) = fun i => (liftSubst f i).map σ id := by
  funext i
  refine Fin.cases rfl ?_ i
  intro j
  simp only [liftSubst_succ]
  cases f j <;> rfl

/-- Atom renaming commutes with `substVar`. -/
theorem renameAtoms_substVar {m n : ℕ} (σ : Atom → Atom) (f : Fin m → Atom ⊕ Fin n)
    (c : Clause Atom m) :
    (c.substVar f).renameAtoms σ = (c.renameAtoms σ).substVar (fun i => (f i).map σ id) := by
  induction c generalizing n with
  | atom _ => rfl
  | var i =>
      cases h : f i with
      | inl a => simp [substVar, h]
      | inr j => simp [substVar, h]
  | imp c₁ c₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | all c ih => simp [ih, liftSubst_map_inl]

/-- Atom renaming commutes with `openAtom`: `(G[a/X])[σ] = G[σ][σ(a)/X]`. -/
theorem renameAtoms_openAtom {n : ℕ} (σ : Atom → Atom) (a : Atom) (c : Clause Atom (n + 1)) :
    (c.openAtom a).renameAtoms σ = (c.renameAtoms σ).openAtom (σ a) := by
  unfold openAtom
  rw [renameAtoms_substVar]
  congr 1
  funext i
  refine Fin.cases rfl (fun _ => rfl) i

/-- Atom renaming commutes with `weaken`. -/
theorem renameAtoms_weaken {n : ℕ} (σ : Atom → Atom) (c : Clause Atom 0) :
    (c.weaken (n := n)).renameAtoms σ = (c.renameAtoms σ).weaken := by
  unfold weaken
  rw [renameAtoms_substVar]
  congr 1
  funext i
  exact Fin.elim0 i

end Operations

section Atoms

variable {Atom : Type u} [DecidableEq Atom]

/-- The finite set of ground atoms occurring in a clause. -/
@[expose] def atoms : ∀ {n : ℕ}, Clause Atom n → Finset Atom
  | _, .atom a => {a}
  | _, .var _ => ∅
  | _, .imp c₁ c₂ => c₁.atoms ∪ c₂.atoms
  | _, .all c => c.atoms

@[simp]
theorem atoms_atom {n : ℕ} (a : Atom) : (Clause.atom (n := n) a).atoms = {a} := rfl

@[simp]
theorem atoms_var {n : ℕ} (i : Fin n) : (Clause.var (Atom := Atom) i).atoms = ∅ := rfl

@[simp]
theorem atoms_imp {n : ℕ} (c₁ c₂ : Clause Atom n) :
    (c₁.imp c₂).atoms = c₁.atoms ∪ c₂.atoms := rfl

@[simp]
theorem atoms_all {n : ℕ} (c : Clause Atom (n + 1)) :
    (Clause.all c).atoms = c.atoms := rfl

/-- Two atom renamings that agree on `c.atoms` produce identical renamed clauses. -/
theorem renameAtoms_congr {n : ℕ} {σ τ : Atom → Atom} {c : Clause Atom n}
    (h : ∀ a ∈ c.atoms, σ a = τ a) :
    c.renameAtoms σ = c.renameAtoms τ := by
  induction c with
  | atom a =>
      simp only [renameAtoms_atom, Clause.atom.injEq]
      exact h a (Finset.mem_singleton_self a)
  | var _ => rfl
  | imp c₁ c₂ ih₁ ih₂ =>
      simp only [renameAtoms_imp]
      congr 1
      · exact ih₁ (fun a ha => h a (Finset.mem_union_left _ ha))
      · exact ih₂ (fun a ha => h a (Finset.mem_union_right _ ha))
  | all c ih =>
      simp only [renameAtoms_all]
      exact congrArg Clause.all (ih h)

/-- Updating an atom renaming at a fresh atom `α ∉ c.atoms` does not change `c.renameAtoms σ`. -/
theorem renameAtoms_update_of_notMem {n : ℕ} (σ : Atom → Atom) {α β : Atom} {c : Clause Atom n}
    (hα : α ∉ c.atoms) :
    c.renameAtoms (Function.update σ α β) = c.renameAtoms σ := by
  refine renameAtoms_congr (fun a ha => ?_)
  have hne : a ≠ α := fun heq => hα (heq ▸ ha)
  exact Function.update_of_ne hne β σ

/-- Replacing an atom `α ∉ c.atoms` by `β` leaves `c` unchanged. -/
theorem renameAtoms_update_id_of_notMem {n : ℕ} {α β : Atom} {c : Clause Atom n}
    (hα : α ∉ c.atoms) :
    c.renameAtoms (Function.update id α β) = c := by
  rw [renameAtoms_update_of_notMem id hα, renameAtoms_id]

/-- Atoms occurring in `c.renameAtoms σ` are the image of `c.atoms` under `σ`. -/
@[simp]
theorem atoms_renameAtoms {n : ℕ} (σ : Atom → Atom) (c : Clause Atom n) :
    (c.renameAtoms σ).atoms = c.atoms.image σ := by
  induction c with
  | atom _ => simp
  | var _ => simp
  | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂, Finset.image_union]
  | all _ ih => simp [ih]

/-- Weakening a closed clause preserves its set of ground atoms. -/
@[simp]
theorem atoms_weaken {n : ℕ} (c : Clause Atom 0) :
    (c.weaken (n := n)).atoms = c.atoms := by
  have h : ∀ {k m : ℕ} (f : Fin k → Atom ⊕ Fin m) (d : Clause Atom k),
      (∀ i, ∃ j, f i = .inr j) → (d.substVar f).atoms = d.atoms := by
    intro k m f d hf
    induction d generalizing m with
    | atom _ => rfl
    | var i =>
        rcases hf i with ⟨j, hj⟩
        simp [substVar, hj]
    | imp _ _ ih₁ ih₂ => simp [ih₁ _ hf, ih₂ _ hf]
    | all _ ih =>
        refine ih (liftSubst f) (fun i => ?_)
        refine Fin.cases ⟨0, rfl⟩ ?_ i
        intro j
        rcases hf j with ⟨r, hr⟩
        exact ⟨r.succ, by simp [hr]⟩
  exact h Fin.elim0 c (fun i => Fin.elim0 i)

end Atoms

end Clause

section ProgramOps

variable {Atom : Type u} [DecidableEq Atom]

/-- The finite set of all ground atoms occurring in any clause of a program `P`. -/
@[expose] def programAtoms (P : Program Atom) : Finset Atom :=
  P.biUnion Clause.atoms

/-- Rename every ground atom occurring in every clause of a program `P`. -/
@[expose] def renameProgram (σ : Atom → Atom) (P : Program Atom) : Program Atom :=
  P.image (Clause.renameAtoms σ)

/-- Membership of an atom from a clause in `programAtoms P`. -/
theorem mem_programAtoms_of_mem {P : Program Atom} {D : Clause Atom 0} {a : Atom}
    (hD : D ∈ P) (ha : a ∈ D.atoms) : a ∈ programAtoms P :=
  Finset.mem_biUnion.mpr ⟨D, hD, ha⟩

/-- Any atom fresh for `P` is fresh for every clause in `P`. -/
theorem notMem_atoms_of_notMem_programAtoms {P : Program Atom} {D : Clause Atom 0} {α : Atom}
    (hα : α ∉ programAtoms P) (hD : D ∈ P) : α ∉ D.atoms :=
  fun ha => hα (mem_programAtoms_of_mem hD ha)

@[simp]
theorem renameProgram_id (P : Program Atom) : renameProgram id P = P := by
  have hid : Clause.renameAtoms (Atom := Atom) (n := 0) id = id :=
    funext Clause.renameAtoms_id
  simp [renameProgram, hid]

@[simp]
theorem renameProgram_empty (σ : Atom → Atom) : renameProgram σ (∅ : Program Atom) = ∅ := by
  simp [renameProgram]

@[simp]
theorem renameProgram_insert (σ : Atom → Atom) (D : Clause Atom 0) (P : Program Atom) :
    renameProgram σ (insert D P) = insert (D.renameAtoms σ) (renameProgram σ P) := by
  simp [renameProgram]

@[simp]
theorem renameProgram_union (σ : Atom → Atom) (P Q : Program Atom) :
    renameProgram σ (P ∪ Q) = renameProgram σ P ∪ renameProgram σ Q := by
  simp [renameProgram, Finset.image_union]

/-- Updating an atom renaming at an atom fresh for `P` does not change `renameProgram σ P`. -/
theorem renameProgram_update_of_notMem (σ : Atom → Atom) {α β : Atom} {P : Program Atom}
    (hα : α ∉ programAtoms P) :
    renameProgram (Function.update σ α β) P = renameProgram σ P := by
  ext D
  simp only [renameProgram, Finset.mem_image]
  constructor
  · rintro ⟨E, hE, rfl⟩
    refine ⟨E, hE, ?_⟩
    exact (Clause.renameAtoms_update_of_notMem σ
      (notMem_atoms_of_notMem_programAtoms hα hE)).symm
  · rintro ⟨E, hE, rfl⟩
    refine ⟨E, hE, ?_⟩
    exact Clause.renameAtoms_update_of_notMem σ
      (notMem_atoms_of_notMem_programAtoms hα hE)

/-- Replacing an atom fresh for `P` leaves `P` unchanged. -/
theorem renameProgram_update_id_of_notMem {α β : Atom} {P : Program Atom}
    (hα : α ∉ programAtoms P) :
    renameProgram (Function.update id α β) P = P := by
  rw [renameProgram_update_of_notMem id hα, renameProgram_id]

/-- Atom renaming preserves program inclusion. -/
theorem subset_renameProgram_of_subset (σ : Atom → Atom) {P Q : Program Atom} (h : P ⊆ Q) :
    renameProgram σ P ⊆ renameProgram σ Q :=
  Finset.image_subset_image h

/-- Atom renaming preserves clause membership. -/
theorem mem_renameProgram_of_mem (σ : Atom → Atom) {D : Clause Atom 0} {P : Program Atom}
    (hD : D ∈ P) : D.renameAtoms σ ∈ renameProgram σ P :=
  Finset.mem_image_of_mem _ hD

end ProgramOps

end Papers.arxiv_2603_13181
