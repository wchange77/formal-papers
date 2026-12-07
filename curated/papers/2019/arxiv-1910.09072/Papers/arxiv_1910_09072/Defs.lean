module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vrunda Dave, Taylor Dohmen, Shankara
   Narayana Krishna, Ashutosh Trivedi, "Regular Model Checking with Regular Relations",
   arXiv:1910.09072, https://arxiv.org/abs/1910.09072. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Computability.Automata.NA.Basic
public import Cslib.Computability.Automata.DA.Basic
public import Cslib.Computability.Languages.OmegaLanguage
public import Cslib.Foundations.Data.OmegaSequence.InfOcc
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.TakeDrop
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Regular Model Checking with Regular Relations

Formalizes Section 2 (`sec:wnsst`) and core Section 3–4 definitions of
Dave, Dohmen, Krishna, and Trivedi, *"Regular Model Checking with Regular Relations"*
(`arXiv:1910.09072`):

## Main definitions

* Relational operations on `Cslib.ωSequence`: `relComp`, `relId`, `relPow`, `relStar`,
  `relDom`, `relImage`, `IsFunctionalRel`, `relabelingLift`, `IsRelabeling`.
* MSO logic over ω-strings (`OmegaMSOFormula`, `OmegaMSOFormula.Realize`) and
  deterministic/nondeterministic MSO ω-string transducers (`OmegaDMSOT`, `OmegaNMSOT`,
  `IsRegularRelation`, `IsRegularFunction`).
* Variable updates (`VarUpdate`, `VarUpdate.IsCopyless`, `VarUpdate.eval`, `VarUpdate.comp`,
  `VarUpdate.IsAppendOnly`), valuations, and nondeterministic streaming ω-string transducers
  with Büchi and Muller acceptance (`OmegaNSSTBase`, `OmegaNBT`, `OmegaNMT`,
  `IsNBTDefinable`, `IsNMTDefinable`, `IsDBTDefinable`, `IsDMTDefinable`).
* Alur–Filiot–Trivedi ω-NMTs (`AFT12NMT`) with subset-indexed output mechanism `Ω`
  (Remark 1, `remark:output`).

## Main results

* `OmegaDMSOT.isFunctional`: every ω-DMSOT defines a partial function.
* `VarUpdate.isCopyless_comp`: composition preserves the copyless property.
* `ConvergesTo.unique`: the limit of an append-only output sequence is unique.
-/

public section

namespace Papers.arxiv_1910_09072

open Cslib Cslib.ωSequence Filter

/-! ### Relations on ω-strings -/

section Relations

universe u v w

/-- Sequential composition of relations on ω-strings:
`(x, z) ∈ relComp R₂ R₁ ↔ ∃ y, (x, y) ∈ R₁ ∧ (y, z) ∈ R₂`. -/
@[expose] def relComp {A : Type u} {B : Type v} {C : Type w}
    (R₂ : Set (ωSequence B × ωSequence C)) (R₁ : Set (ωSequence A × ωSequence B)) :
    Set (ωSequence A × ωSequence C) :=
  { p | ∃ y : ωSequence B, (p.1, y) ∈ R₁ ∧ (y, p.2) ∈ R₂ }

/-- The identity relation on ω-strings over `A`. -/
@[expose] def relId (A : Type u) : Set (ωSequence A × ωSequence A) :=
  { p | p.1 = p.2 }

/-- The `k`-fold sequential composition of a relation `R` with itself. -/
@[expose] def relPow {A : Type u} (R : Set (ωSequence A × ωSequence A)) :
    ℕ → Set (ωSequence A × ωSequence A)
  | 0 => relId A
  | k + 1 => relComp R (relPow R k)

/-- The reflexive-transitive closure `R* = ⋃ k, R^k` of a relation on ω-strings. -/
@[expose] def relStar {A : Type u} (R : Set (ωSequence A × ωSequence A)) :
    Set (ωSequence A × ωSequence A) :=
  ⋃ k : ℕ, relPow R k

/-- The domain of a relation on ω-strings, as an ω-language. -/
@[expose] def relDom {A : Type u} {B : Type v} (R : Set (ωSequence A × ωSequence B)) :
    ωLanguage A :=
  { w | ∃ w' : ωSequence B, (w, w') ∈ R }

/-- The image of an ω-language `L` under a relation `R`. -/
@[expose] def relImage {A : Type u} {B : Type v}
    (R : Set (ωSequence A × ωSequence B)) (L : ωLanguage A) : ωLanguage B :=
  { w' | ∃ w ∈ L, (w, w') ∈ R }

/-- A relation on ω-strings is functional if each input has at most one output. -/
@[expose] def IsFunctionalRel {A : Type u} {B : Type v}
    (R : Set (ωSequence A × ωSequence B)) : Prop :=
  ∀ w w₁ w₂, (w, w₁) ∈ R → (w, w₂) ∈ R → w₁ = w₂

/-- The ω-string relabeling lifted pointwise from a letter-to-letter relation `ρ' ⊆ A × B`. -/
@[expose] def relabelingLift {A : Type u} {B : Type v} (ρ' : Set (A × B)) :
    Set (ωSequence A × ωSequence B) :=
  { p | ∀ n : ℕ, (p.1 n, p.2 n) ∈ ρ' }

/-- A relation on ω-strings is a relabeling (`RL`) if it is lifted pointwise from a
letter-to-letter relation. -/
@[expose] def IsRelabeling {A : Type u} {B : Type v}
    (ρ : Set (ωSequence A × ωSequence B)) : Prop :=
  ∃ ρ' : Set (A × B), ρ = relabelingLift ρ'

theorem mem_relComp {A : Type u} {B : Type v} {C : Type w}
    {R₂ : Set (ωSequence B × ωSequence C)} {R₁ : Set (ωSequence A × ωSequence B)}
    {x : ωSequence A} {z : ωSequence C} :
    (x, z) ∈ relComp R₂ R₁ ↔ ∃ y : ωSequence B, (x, y) ∈ R₁ ∧ (y, z) ∈ R₂ :=
  Iff.rfl

@[simp]
theorem mem_relId {A : Type u} {x y : ωSequence A} :
    (x, y) ∈ relId A ↔ x = y :=
  Iff.rfl

@[simp]
theorem relPow_zero {A : Type u} (R : Set (ωSequence A × ωSequence A)) :
    relPow R 0 = relId A := by
  rfl

@[simp]
theorem relPow_succ {A : Type u} (R : Set (ωSequence A × ωSequence A)) (k : ℕ) :
    relPow R (k + 1) = relComp R (relPow R k) := by
  rfl

theorem mem_relStar {A : Type u} {R : Set (ωSequence A × ωSequence A)}
    {x y : ωSequence A} :
    (x, y) ∈ relStar R ↔ ∃ k : ℕ, (x, y) ∈ relPow R k := by
  simp [relStar]

theorem mem_relDom {A : Type u} {B : Type v} {R : Set (ωSequence A × ωSequence B)}
    {w : ωSequence A} :
    w ∈ relDom R ↔ ∃ w' : ωSequence B, (w, w') ∈ R :=
  Iff.rfl

theorem mem_relImage {A : Type u} {B : Type v} {R : Set (ωSequence A × ωSequence B)}
    {L : ωLanguage A} {w' : ωSequence B} :
    w' ∈ relImage R L ↔ ∃ w ∈ L, (w, w') ∈ R :=
  Iff.rfl

theorem mem_relabelingLift {A : Type u} {B : Type v} {ρ' : Set (A × B)}
    {w : ωSequence A} {v : ωSequence B} :
    (w, v) ∈ relabelingLift ρ' ↔ ∀ n : ℕ, (w n, v n) ∈ ρ' :=
  Iff.rfl

theorem relComp_assoc {A B C D : Type*}
    (R₃ : Set (ωSequence C × ωSequence D))
    (R₂ : Set (ωSequence B × ωSequence C))
    (R₁ : Set (ωSequence A × ωSequence B)) :
    relComp R₃ (relComp R₂ R₁) = relComp (relComp R₃ R₂) R₁ := by
  ext ⟨x, u⟩
  constructor
  · rintro ⟨z, ⟨y, h₁, h₂⟩, h₃⟩
    exact ⟨y, h₁, z, h₂, h₃⟩
  · rintro ⟨y, h₁, z, h₂, h₃⟩
    exact ⟨z, ⟨y, h₁, h₂⟩, h₃⟩

theorem relImage_relComp {A B C : Type*}
    (R₂ : Set (ωSequence B × ωSequence C))
    (R₁ : Set (ωSequence A × ωSequence B))
    (L : ωLanguage A) :
    relImage (relComp R₂ R₁) L = relImage R₂ (relImage R₁ L) := by
  ext z
  constructor
  · rintro ⟨x, hx, y, h₁, h₂⟩
    exact ⟨y, ⟨x, hx, h₁⟩, h₂⟩
  · rintro ⟨y, ⟨x, hx, h₁⟩, h₂⟩
    exact ⟨x, hx, y, h₁, h₂⟩

theorem relImage_mono {A B : Type*} {R : Set (ωSequence A × ωSequence B)}
    {L₁ L₂ : ωLanguage A} (h : L₁ ≤ L₂) :
    relImage R L₁ ≤ relImage R L₂ := by
  intro w' ⟨w, hw, hR⟩
  exact ⟨w, h hw, hR⟩

theorem relComp_relabelingLift {A B C : Type*}
    (ρ₂ : Set (B × C)) (ρ₁ : Set (A × B)) :
    relComp (relabelingLift ρ₂) (relabelingLift ρ₁) =
      relabelingLift { p : A × C | ∃ b : B, (p.1, b) ∈ ρ₁ ∧ (b, p.2) ∈ ρ₂ } := by
  ext ⟨w, z⟩
  constructor
  · rintro ⟨v, h₁, h₂⟩ n
    exact ⟨v n, h₁ n, h₂ n⟩
  · intro h
    classical
    refine ⟨⟨fun n => (h n).choose⟩, ?_, ?_⟩
    · intro n
      exact (h n).choose_spec.1
    · intro n
      exact (h n).choose_spec.2

theorem isRelabeling_relComp {A B C : Type*}
    {ρ₂ : Set (ωSequence B × ωSequence C)} {ρ₁ : Set (ωSequence A × ωSequence B)}
    (h₂ : IsRelabeling ρ₂) (h₁ : IsRelabeling ρ₁) :
    IsRelabeling (relComp ρ₂ ρ₁) := by
  rcases h₂ with ⟨ρ₂', rfl⟩
  rcases h₁ with ⟨ρ₁', rfl⟩
  exact ⟨_, relComp_relabelingLift ρ₂' ρ₁'⟩

theorem isRelabeling_relId (A : Type u) : IsRelabeling (relId A) := by
  refine ⟨{ p : A × A | p.1 = p.2 }, ?_⟩
  ext ⟨w₁, w₂⟩
  simp only [mem_relId, mem_relabelingLift, Set.mem_ofPred_eq]
  exact ⟨fun h n => congrArg (fun s : ωSequence A => s n) h, fun h => by ext n; exact h n⟩

end Relations

/-! ### MSO Logic and MSO ω-String Transducers (Section 2.1) -/

section OmegaMSO

universe u

/-- Monadic second-order (MSO) formulae over the signature `S_A = {(a)_{a ∈ A}, <}`
with `m` free first-order variables and `k` free second-order variables. -/
inductive OmegaMSOFormula (A : Type u) : ℕ → ℕ → Type u where
  /-- Atomic letter predicate `a(x)`. -/
  | letter {m k : ℕ} (a : A) (x : Fin m) : OmegaMSOFormula A m k
  /-- Strict linear order predicate `x < y`. -/
  | lt {m k : ℕ} (x y : Fin m) : OmegaMSOFormula A m k
  /-- Second-order set membership `x ∈ X`. -/
  | mem {m k : ℕ} (x : Fin m) (X : Fin k) : OmegaMSOFormula A m k
  /-- Boolean negation `¬ φ`. -/
  | not {m k : ℕ} (φ : OmegaMSOFormula A m k) : OmegaMSOFormula A m k
  /-- Boolean conjunction `φ ∧ ψ`. -/
  | and {m k : ℕ} (φ ψ : OmegaMSOFormula A m k) : OmegaMSOFormula A m k
  /-- Boolean disjunction `φ ∨ ψ`. -/
  | or {m k : ℕ} (φ ψ : OmegaMSOFormula A m k) : OmegaMSOFormula A m k
  /-- First-order existential quantification `∃ x. φ`. -/
  | ex {m k : ℕ} (φ : OmegaMSOFormula A (m + 1) k) : OmegaMSOFormula A m k
  /-- Second-order existential quantification `∃ X. φ`. -/
  | exSet {m k : ℕ} (φ : OmegaMSOFormula A m (k + 1)) : OmegaMSOFormula A m k

namespace OmegaMSOFormula

variable {A : Type u}

/-- Satisfaction of an MSO formula over an ω-string `w : ωSequence A`,
first-order valuation `v : Fin m → ℕ`, and second-order valuation `V : Fin k → Set ℕ`. -/
@[expose] def Realize (w : ωSequence A) :
    {m k : ℕ} → OmegaMSOFormula A m k → (Fin m → ℕ) → (Fin k → Set ℕ) → Prop
  | _, _, .letter a x, v, _ => w (v x) = a
  | _, _, .lt x y, v, _ => v x < v y
  | _, _, .mem x X, v, V => v x ∈ V X
  | _, _, .not φ, v, V => ¬ φ.Realize w v V
  | _, _, .and φ ψ, v, V => φ.Realize w v V ∧ ψ.Realize w v V
  | _, _, .or φ ψ, v, V => φ.Realize w v V ∨ ψ.Realize w v V
  | _, _, .ex φ, v, V => ∃ i : ℕ, φ.Realize w (Fin.snoc v i) V
  | _, _, .exSet φ, v, V => ∃ S : Set ℕ, φ.Realize w v (Fin.snoc V S)

@[simp]
theorem realize_letter {m k : ℕ} {w : ωSequence A} {v : Fin m → ℕ} {V : Fin k → Set ℕ}
    (a : A) (x : Fin m) :
    (letter a x : OmegaMSOFormula A m k).Realize w v V ↔ w (v x) = a :=
  Iff.rfl

@[simp]
theorem realize_lt {m k : ℕ} {w : ωSequence A} {v : Fin m → ℕ} {V : Fin k → Set ℕ}
    (x y : Fin m) :
    (lt x y : OmegaMSOFormula A m k).Realize w v V ↔ v x < v y :=
  Iff.rfl

@[simp]
theorem realize_mem {m k : ℕ} {w : ωSequence A} {v : Fin m → ℕ} {V : Fin k → Set ℕ}
    (x : Fin m) (X : Fin k) :
    (mem x X : OmegaMSOFormula A m k).Realize w v V ↔ v x ∈ V X :=
  Iff.rfl

@[simp]
theorem realize_not {m k : ℕ} {w : ωSequence A} {v : Fin m → ℕ} {V : Fin k → Set ℕ}
    (φ : OmegaMSOFormula A m k) :
    φ.not.Realize w v V ↔ ¬ φ.Realize w v V :=
  Iff.rfl

@[simp]
theorem realize_and {m k : ℕ} {w : ωSequence A} {v : Fin m → ℕ} {V : Fin k → Set ℕ}
    (φ ψ : OmegaMSOFormula A m k) :
    (φ.and ψ).Realize w v V ↔ φ.Realize w v V ∧ ψ.Realize w v V :=
  Iff.rfl

@[simp]
theorem realize_or {m k : ℕ} {w : ωSequence A} {v : Fin m → ℕ} {V : Fin k → Set ℕ}
    (φ ψ : OmegaMSOFormula A m k) :
    (φ.or ψ).Realize w v V ↔ φ.Realize w v V ∨ ψ.Realize w v V :=
  Iff.rfl

@[simp]
theorem realize_ex {m k : ℕ} {w : ωSequence A} {v : Fin m → ℕ} {V : Fin k → Set ℕ}
    (φ : OmegaMSOFormula A (m + 1) k) :
    φ.ex.Realize w v V ↔ ∃ i : ℕ, φ.Realize w (Fin.snoc v i) V :=
  Iff.rfl

@[simp]
theorem realize_exSet {m k : ℕ} {w : ωSequence A} {v : Fin m → ℕ} {V : Fin k → Set ℕ}
    (φ : OmegaMSOFormula A m (k + 1)) :
    φ.exSet.Realize w v V ↔ ∃ S : Set ℕ, φ.Realize w v (Fin.snoc V S) :=
  Iff.rfl

/-- Logical truth `⊤`. -/
def top {m k : ℕ} : OmegaMSOFormula A m k :=
  ex (not (lt (Fin.last m) (Fin.last m)))

/-- Logical falsehood `⊥`. -/
def bot {m k : ℕ} : OmegaMSOFormula A m k :=
  not top

/-- Logical implication `φ → ψ`. -/
def imp {m k : ℕ} (φ ψ : OmegaMSOFormula A m k) : OmegaMSOFormula A m k :=
  or (not φ) ψ

/-- Logical biconditional `φ ↔ ψ`. -/
def iff {m k : ℕ} (φ ψ : OmegaMSOFormula A m k) : OmegaMSOFormula A m k :=
  and (imp φ ψ) (imp ψ φ)

/-- Universal first-order quantification `∀ x. φ`. -/
def all {m k : ℕ} (φ : OmegaMSOFormula A (m + 1) k) : OmegaMSOFormula A m k :=
  not (ex (not φ))

/-- Universal second-order quantification `∀ X. φ`. -/
def allSet {m k : ℕ} (φ : OmegaMSOFormula A m (k + 1)) : OmegaMSOFormula A m k :=
  not (exSet (not φ))

/-- First-order equality `x = y`, encoded as `¬(x < y ∨ y < x)`. -/
def eq {m k : ℕ} (x y : Fin m) : OmegaMSOFormula A m k :=
  not (or (lt x y) (lt y x))

/-- First position predicate `first(x) := ¬ ∃ y. y < x`. -/
def first {m k : ℕ} (x : Fin m) : OmegaMSOFormula A m k :=
  not (ex (lt (Fin.last m) x.castSucc))

/-- Immediate predecessor predicate `prec(x, y) := x < y ∧ ¬ ∃ z. x < z ∧ z < y`. -/
def prec {m k : ℕ} (x y : Fin m) : OmegaMSOFormula A m k :=
  and (lt x y) (not (ex (and (lt x.castSucc (Fin.last m)) (lt (Fin.last m) y.castSucc))))

/-- Strict betweenness predicate `btw(z, x, y)`. -/
def btw {m k : ℕ} (z x y : Fin m) : OmegaMSOFormula A m k :=
  or (and (lt x z) (lt z y)) (and (lt y z) (lt z x))

/-- Finite disjunction over a list of formulae. -/
def disjList {m k : ℕ} : List (OmegaMSOFormula A m k) → OmegaMSOFormula A m k
  | [] => bot
  | φ :: rest => or φ (disjList rest)

/-- Finite conjunction over a list of formulae. -/
def conjList {m k : ℕ} : List (OmegaMSOFormula A m k) → OmegaMSOFormula A m k
  | [] => top
  | φ :: rest => and φ (conjList rest)

/-- Quantifier rank of an MSO formula. -/
@[expose] def quantifierRank : {m k : ℕ} → OmegaMSOFormula A m k → ℕ
  | _, _, .letter _ _ => 0
  | _, _, .lt _ _ => 0
  | _, _, .mem _ _ => 0
  | _, _, .not φ => φ.quantifierRank
  | _, _, .and φ ψ => max φ.quantifierRank ψ.quantifierRank
  | _, _, .or φ ψ => max φ.quantifierRank ψ.quantifierRank
  | _, _, .ex φ => φ.quantifierRank + 1
  | _, _, .exSet φ => φ.quantifierRank + 1

theorem quantifierRank_ex {m k : ℕ} (φ : OmegaMSOFormula A (m + 1) k) :
    (OmegaMSOFormula.ex φ).quantifierRank = φ.quantifierRank + 1 := rfl

theorem quantifierRank_exSet {m k : ℕ} (φ : OmegaMSOFormula A m (k + 1)) :
    (OmegaMSOFormula.exSet φ).quantifierRank = φ.quantifierRank + 1 := rfl

/-- Reindex free first-order and second-order variables. -/
def reindex {m m' k k' : ℕ} (f : Fin m → Fin m') (g : Fin k → Fin k') :
    OmegaMSOFormula A m k → OmegaMSOFormula A m' k'
  | .letter a x => .letter a (f x)
  | .lt x y => .lt (f x) (f y)
  | .mem x X => .mem (f x) (g X)
  | .not φ => .not (φ.reindex f g)
  | .and φ ψ => .and (φ.reindex f g) (ψ.reindex f g)
  | .or φ ψ => .or (φ.reindex f g) (ψ.reindex f g)
  | .ex φ =>
    .ex (φ.reindex
      (Fin.snoc (fun i => (f i).castSucc) (Fin.last m'))
      g)
  | .exSet φ =>
    .exSet (φ.reindex
      f
      (Fin.snoc (fun j => (g j).castSucc) (Fin.last k')))

@[simp]
theorem realize_top {m k : ℕ} {w : ωSequence A} {v : Fin m → ℕ} {V : Fin k → Set ℕ} :
    (top : OmegaMSOFormula A m k).Realize w v V :=
  ⟨0, Nat.lt_irrefl _⟩

@[simp]
theorem realize_bot {m k : ℕ} {w : ωSequence A} {v : Fin m → ℕ} {V : Fin k → Set ℕ} :
    ¬ (bot : OmegaMSOFormula A m k).Realize w v V :=
  fun h => h realize_top

@[simp]
theorem realize_imp {m k : ℕ} {w : ωSequence A} {v : Fin m → ℕ} {V : Fin k → Set ℕ}
    (φ ψ : OmegaMSOFormula A m k) :
    (φ.imp ψ).Realize w v V ↔ (φ.Realize w v V → ψ.Realize w v V) := by
  simp only [imp, realize_or, realize_not]
  tauto

@[simp]
theorem realize_iff {m k : ℕ} {w : ωSequence A} {v : Fin m → ℕ} {V : Fin k → Set ℕ}
    (φ ψ : OmegaMSOFormula A m k) :
    (φ.iff ψ).Realize w v V ↔ (φ.Realize w v V ↔ ψ.Realize w v V) := by
  simp only [iff, realize_and, realize_imp]
  tauto

@[simp]
theorem realize_all {m k : ℕ} {w : ωSequence A} {v : Fin m → ℕ} {V : Fin k → Set ℕ}
    (φ : OmegaMSOFormula A (m + 1) k) :
    φ.all.Realize w v V ↔ ∀ i : ℕ, φ.Realize w (Fin.snoc v i) V := by
  simp only [all, realize_not, realize_ex, not_exists, not_not]

@[simp]
theorem realize_allSet {m k : ℕ} {w : ωSequence A} {v : Fin m → ℕ} {V : Fin k → Set ℕ}
    (φ : OmegaMSOFormula A m (k + 1)) :
    φ.allSet.Realize w v V ↔ ∀ S : Set ℕ, φ.Realize w v (Fin.snoc V S) := by
  simp only [allSet, realize_not, realize_exSet, not_exists, not_not]

@[simp]
theorem realize_eq {m k : ℕ} {w : ωSequence A} {v : Fin m → ℕ} {V : Fin k → Set ℕ}
    (x y : Fin m) :
    (eq x y : OmegaMSOFormula A m k).Realize w v V ↔ v x = v y := by
  simp only [eq, realize_not, realize_or, realize_lt]
  omega

@[simp]
theorem realize_first {m k : ℕ} {w : ωSequence A} {v : Fin m → ℕ} {V : Fin k → Set ℕ}
    (x : Fin m) :
    (first x : OmegaMSOFormula A m k).Realize w v V ↔ v x = 0 := by
  simp only [first, realize_not, realize_ex, realize_lt, Fin.snoc_last, Fin.snoc_castSucc]
  exact ⟨fun h => Nat.eq_zero_of_not_pos fun hp => h ⟨0, hp⟩, fun h ⟨i, hi⟩ => by omega⟩

@[simp]
theorem realize_prec {m k : ℕ} {w : ωSequence A} {v : Fin m → ℕ} {V : Fin k → Set ℕ}
    (x y : Fin m) :
    (prec x y : OmegaMSOFormula A m k).Realize w v V ↔ v y = v x + 1 := by
  simp only [prec, realize_and, realize_lt, realize_not, realize_ex,
    Fin.snoc_castSucc, Fin.snoc_last]
  constructor
  · rintro ⟨hlt, hno⟩
    by_contra hne
    exact hno ⟨v x + 1, by omega, by omega⟩
  · intro h
    exact ⟨by omega, fun ⟨z, hz1, hz2⟩ => by omega⟩

@[simp]
theorem realize_btw {m k : ℕ} {w : ωSequence A} {v : Fin m → ℕ} {V : Fin k → Set ℕ}
    (z x y : Fin m) :
    (btw z x y : OmegaMSOFormula A m k).Realize w v V ↔
      (v x < v z ∧ v z < v y) ∨ (v y < v z ∧ v z < v x) :=
  Iff.rfl

@[simp]
theorem realize_disjList {m k : ℕ} {w : ωSequence A} {v : Fin m → ℕ} {V : Fin k → Set ℕ}
    (l : List (OmegaMSOFormula A m k)) :
    (disjList l).Realize w v V ↔ ∃ φ ∈ l, φ.Realize w v V := by
  induction l with
  | nil => simp [disjList]
  | cons φ rest ih => simp [disjList, ih]

@[simp]
theorem realize_conjList {m k : ℕ} {w : ωSequence A} {v : Fin m → ℕ} {V : Fin k → Set ℕ}
    (l : List (OmegaMSOFormula A m k)) :
    (conjList l).Realize w v V ↔ ∀ φ ∈ l, φ.Realize w v V := by
  induction l with
  | nil => simp [conjList]
  | cons φ rest ih => simp [conjList, ih]

theorem realize_reindex {m m' k k' : ℕ} (f : Fin m → Fin m') (g : Fin k → Fin k')
    (φ : OmegaMSOFormula A m k) (w : ωSequence A)
    (v : Fin m' → ℕ) (V : Fin k' → Set ℕ) :
    (φ.reindex f g).Realize w v V ↔ φ.Realize w (v ∘ f) (V ∘ g) := by
  induction φ generalizing m' k' with
  | letter a x => rfl
  | lt x y => rfl
  | mem x X => rfl
  | not φ ih => simp only [reindex, realize_not, ih]
  | and φ ψ ih₁ ih₂ => simp only [reindex, realize_and, ih₁, ih₂]
  | or φ ψ ih₁ ih₂ => simp only [reindex, realize_or, ih₁, ih₂]
  | ex φ ih =>
    simp only [reindex, realize_ex]
    refine exists_congr fun i => ?_
    rw [ih]
    have hcomp :
        (Fin.snoc v i) ∘ (Fin.snoc (fun j => (f j).castSucc) (Fin.last m')) =
          Fin.snoc (v ∘ f) i := by
      ext j
      refine Fin.lastCases ?_ ?_ j
      · simp
      · intro j'
        simp
    rw [hcomp]
  | exSet φ ih =>
    simp only [reindex, realize_exSet]
    refine exists_congr fun S => ?_
    rw [ih]
    have hcomp :
        (Fin.snoc V S) ∘ (Fin.snoc (fun j => (g j).castSucc) (Fin.last k')) =
          Fin.snoc (V ∘ g) S := by
      ext j
      refine Fin.lastCases ?_ ?_ j
      · simp
      · intro j'
        simp
    rw [hcomp]

/-- Lift an MSO formula by ignoring extra trailing first-order and second-order variables. -/
def weaken {m m' k k' : ℕ} (hm : m ≤ m') (hk : k ≤ k')
    (φ : OmegaMSOFormula A m k) : OmegaMSOFormula A m' k' :=
  φ.reindex (Fin.castLE hm) (Fin.castLE hk)

/-- The ω-language defined by an MSO sentence (`m = 0, k = 0`). -/
@[expose] def language (φ : OmegaMSOFormula A 0 0) : ωLanguage A :=
  { w | φ.Realize w Fin.elim0 Fin.elim0 }

end OmegaMSOFormula

/-- A nondeterministic MSO ω-string transducer (`ω-NMSOT`) with `paramCount` free
second-order parameters and `copyCount` copy indices (Definition 2). -/
structure OmegaNMSOT (A B : Type u) where
  /-- Number of free second-order parameter variables `X₁, ..., Xₖ`. -/
  paramCount : ℕ
  /-- Number of output copies `N = {0, ..., copyCount - 1}`. -/
  copyCount : ℕ
  /-- Input domain formula `dom(X₁, ..., Xₖ)`. -/
  dom : OmegaMSOFormula A 0 paramCount
  /-- Node-labeling formulae `φⁿ_b(x, X₁, ..., Xₖ)`. -/
  node : Fin copyCount → B → OmegaMSOFormula A 1 paramCount
  /-- Output adjacency formulae `ψ^{n, m}(x, y, X₁, ..., Xₖ)`. -/
  edge : Fin copyCount → Fin copyCount → OmegaMSOFormula A 2 paramCount

/-- A deterministic MSO ω-string transducer (`ω-DMSOT`, Definition 1), having no free
second-order parameters. -/
structure OmegaDMSOT (A B : Type u) where
  /-- Number of output copies `N = {0, ..., copyCount - 1}`. -/
  copyCount : ℕ
  /-- Input domain sentence `dom`. -/
  dom : OmegaMSOFormula A 0 0
  /-- Node-labeling formulae `φⁿ_b(x)`. -/
  node : Fin copyCount → B → OmegaMSOFormula A 1 0
  /-- Output adjacency formulae `ψ^{n, m}(x, y)`. -/
  edge : Fin copyCount → Fin copyCount → OmegaMSOFormula A 2 0

/-- Embed an `ω-DMSOT` as an `ω-NMSOT` with `0` parameters. -/
@[expose] def OmegaDMSOT.toNMSOT {A B : Type u} (T : OmegaDMSOT A B) : OmegaNMSOT A B where
  paramCount := 0
  copyCount := T.copyCount
  dom := T.dom
  node := T.node
  edge := T.edge

theorem OmegaDMSOT.toNMSOT_paramCount {A B : Type u} (T : OmegaDMSOT A B) :
    T.toNMSOT.paramCount = 0 := rfl

theorem OmegaDMSOT.toNMSOT_copyCount {A B : Type u} (T : OmegaDMSOT A B) :
    T.toNMSOT.copyCount = T.copyCount := rfl

theorem OmegaDMSOT.toNMSOT_dom {A B : Type u} (T : OmegaDMSOT A B) :
    T.toNMSOT.dom = T.dom := rfl

theorem OmegaDMSOT.toNMSOT_node {A B : Type u} (T : OmegaDMSOT A B) :
    T.toNMSOT.node = T.node := rfl

theorem OmegaDMSOT.toNMSOT_edge {A B : Type u} (T : OmegaDMSOT A B) :
    T.toNMSOT.edge = T.edge := rfl

/-- Active output nodes of an `ω-NMSOT` on input `w` under parameter valuation `V`. -/
@[expose] def OmegaNMSOT.ActiveNodes {A B : Type u} (T : OmegaNMSOT A B)
    (w : ωSequence A) (V : Fin T.paramCount → Set ℕ) : Set (Fin T.copyCount × ℕ) :=
  { p | ∃ b : B, (T.node p.1 b).Realize w ![p.2] V }

theorem OmegaNMSOT.mem_activeNodes {A B : Type u} (T : OmegaNMSOT A B)
    (w : ωSequence A) (V : Fin T.paramCount → Set ℕ) (p : Fin T.copyCount × ℕ) :
    p ∈ T.ActiveNodes w V ↔ ∃ b : B, (T.node p.1 b).Realize w ![p.2] V := Iff.rfl

/-- Under parameter valuation `V`, the `ω-NMSOT` `T` maps `w` to `w'` if `w, V ⊨ dom`,
each active node carries a unique label in `B`, and the induced directed labeled graph
on active nodes is isomorphic to the string graph of `w'`. -/
@[expose] def OmegaNMSOT.RealizesOn {A B : Type u} (T : OmegaNMSOT A B)
    (w : ωSequence A) (V : Fin T.paramCount → Set ℕ) (w' : ωSequence B) : Prop :=
  T.dom.Realize w Fin.elim0 V ∧
  (∀ n i b₁ b₂,
    (T.node n b₁).Realize w ![i] V → (T.node n b₂).Realize w ![i] V → b₁ = b₂) ∧
  ∃ e : ℕ ≃ T.ActiveNodes w V,
    (∀ j : ℕ, (T.node (e j).1.1 (w' j)).Realize w ![(e j).1.2] V) ∧
    (∀ j₁ j₂ : ℕ,
      (T.edge (e j₁).1.1 (e j₂).1.1).Realize w ![(e j₁).1.2, (e j₂).1.2] V ↔ j₂ = j₁ + 1)

/-- The relation on ω-strings realized by an `ω-NMSOT`. -/
@[expose] def OmegaNMSOT.rel {A B : Type u} (T : OmegaNMSOT A B) :
    Set (ωSequence A × ωSequence B) :=
  { p | ∃ V : Fin T.paramCount → Set ℕ, T.RealizesOn p.1 V p.2 }

theorem OmegaNMSOT.mem_rel {A B : Type u} (T : OmegaNMSOT A B)
    {w : ωSequence A} {w' : ωSequence B} :
    (w, w') ∈ T.rel ↔ ∃ V : Fin T.paramCount → Set ℕ, T.RealizesOn w V w' := Iff.rfl

/-- The relation on ω-strings realized by an `ω-DMSOT`. -/
@[expose] def OmegaDMSOT.rel {A B : Type u} (T : OmegaDMSOT A B) :
    Set (ωSequence A × ωSequence B) :=
  T.toNMSOT.rel

theorem OmegaDMSOT.mem_rel {A B : Type u} (T : OmegaDMSOT A B)
    {w : ωSequence A} {w' : ωSequence B} :
    (w, w') ∈ T.rel ↔ ∃ V : Fin T.toNMSOT.paramCount → Set ℕ, T.toNMSOT.RealizesOn w V w' :=
  Iff.rfl

/-- A relation on ω-strings is a regular relation if it is definable by an `ω-NMSOT`. -/
@[expose] def IsRegularRelation {A B : Type u} (R : Set (ωSequence A × ωSequence B)) : Prop :=
  ∃ T : OmegaNMSOT A B, T.rel = R

/-- A relation on ω-strings is a regular function if it is definable by an `ω-DMSOT`. -/
@[expose] def IsRegularFunction {A B : Type u} (R : Set (ωSequence A × ωSequence B)) : Prop :=
  ∃ T : OmegaDMSOT A B, T.rel = R

theorem OmegaNMSOT.realizesOn_unique {A B : Type u} {T : OmegaNMSOT A B}
    {w : ωSequence A} {V : Fin T.paramCount → Set ℕ} {w₁ w₂ : ωSequence B}
    (h₁ : T.RealizesOn w V w₁) (h₂ : T.RealizesOn w V w₂) :
    w₁ = w₂ := by
  rcases h₁ with ⟨_, huniq, e₁, hlab₁, hedge₁⟩
  rcases h₂ with ⟨_, _, e₂, hlab₂, hedge₂⟩
  have heq : ∀ j : ℕ, e₁ j = e₂ j := by
    intro j
    induction j with
    | zero =>
      by_contra hne
      let k := e₂.symm (e₁ 0)
      have hk0 : k ≠ 0 := by
        intro hk
        apply hne
        have := congrArg e₂ hk
        simpa [k] using this
      obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := Nat.exists_eq_succ_of_ne_zero hk0
      have hpred := (hedge₂ k' k).mpr hk'
      rw [show e₂ k = e₁ 0 by simp [k]] at hpred
      let m := e₁.symm (e₂ k')
      have hm : e₁ m = e₂ k' := e₁.apply_symm_apply _
      rw [← hm] at hpred
      have hcontra := (hedge₁ m 0).mp hpred
      exact Nat.succ_ne_zero m hcontra.symm
    | succ j ih =>
      have hstep := (hedge₁ j (j + 1)).mpr rfl
      let k := e₂.symm (e₁ (j + 1))
      have hk : e₂ k = e₁ (j + 1) := e₂.apply_symm_apply _
      rw [ih, ← hk] at hstep
      have hkj : k = j + 1 := (hedge₂ j k).mp hstep
      rw [← hk, hkj]
  ext j
  have h1 := hlab₁ j
  rw [heq j] at h1
  exact huniq _ _ _ _ h1 (hlab₂ j)

/-- Every deterministic MSO ω-string transducer (`ω-DMSOT`) defines a partial function
(Section 2.1, `subsec:transducers`). -/
theorem OmegaDMSOT.isFunctional {A B : Type u} (T : OmegaDMSOT A B) :
    IsFunctionalRel T.rel := by
  intro w w₁ w₂ ⟨V₁, h₁⟩ ⟨V₂, h₂⟩
  have hV : V₁ = V₂ := funext fun i => Fin.elim0 i
  subst hV
  exact T.toNMSOT.realizesOn_unique h₁ h₂

end OmegaMSO

/-! ### Nondeterministic Streaming ω-String Transducers (Section 2.2) -/

section OmegaNSST

universe u

/-- A variable update function `u : X → (X ∪ B)*`. -/
abbrev VarUpdate (X B : Type u) : Type u :=
  X → List (X ⊕ B)

namespace VarUpdate

variable {X B : Type u}

/-- The identity variable update `x ↦ [inl x]`. -/
@[expose] def id : VarUpdate X B :=
  fun x => [Sum.inl x]

/-- Homomorphic extension `û : (X ∪ B)* → (X ∪ B)*` of a variable update `u`. -/
@[expose] def eval (u : VarUpdate X B) (w : List (X ⊕ B)) : List (X ⊕ B) :=
  w.flatMap (Sum.elim u fun b => [Sum.inr b])

/-- Sequential summary composition `û₁ ∘ û₂` of updates (`u₁` applied first, then `u₂`). -/
@[expose] def comp (u₁ u₂ : VarUpdate X B) : VarUpdate X B :=
  fun x => u₁.eval (u₂ x)

/-- An update `u` is copyless if every variable `x ∈ X` occurs at most once across all
right-hand sides `u y` (`y ∈ X`). -/
@[expose] def IsCopyless (u : VarUpdate X B) : Prop :=
  ∀ (y₁ y₂ : X) (i₁ : Fin (u y₁).length) (i₂ : Fin (u y₂).length) (x : X),
    (u y₁)[i₁] = Sum.inl x → (u y₂)[i₂] = Sum.inl x → y₁ = y₂ ∧ i₁.val = i₂.val

/-- An update `u` is append-only on the output variable `f` if `u f = f · w` for some
`w ∈ (X ∪ B)*`. -/
@[expose] def IsAppendOnly (f : X) (u : VarUpdate X B) : Prop :=
  ∃ w : List (X ⊕ B), u f = Sum.inl f :: w

@[simp]
theorem eval_nil (u : VarUpdate X B) : u.eval [] = [] := by
  rfl

@[simp]
theorem eval_cons_inl (u : VarUpdate X B) (x : X) (w : List (X ⊕ B)) :
    u.eval (Sum.inl x :: w) = u x ++ u.eval w := by
  rfl

@[simp]
theorem eval_cons_inr (u : VarUpdate X B) (b : B) (w : List (X ⊕ B)) :
    u.eval (Sum.inr b :: w) = Sum.inr b :: u.eval w := by
  rfl

@[simp]
theorem eval_append (u : VarUpdate X B) (w₁ w₂ : List (X ⊕ B)) :
    u.eval (w₁ ++ w₂) = u.eval w₁ ++ u.eval w₂ :=
  List.flatMap_append

@[simp]
theorem eval_id (w : List (X ⊕ B)) : (id : VarUpdate X B).eval w = w := by
  induction w with
  | nil => rfl
  | cons s rest ih =>
    cases s with
    | inl x => simp only [eval_cons_inl, id, List.singleton_append, ih]
    | inr b => simp only [eval_cons_inr, ih]

theorem eval_comp (u₁ u₂ : VarUpdate X B) (w : List (X ⊕ B)) :
    (u₁.comp u₂).eval w = u₁.eval (u₂.eval w) := by
  induction w with
  | nil => rfl
  | cons s rest ih =>
    cases s with
    | inl x => simp [comp, ih]
    | inr b => simp [ih]

theorem comp_assoc (u₁ u₂ u₃ : VarUpdate X B) :
    (u₁.comp u₂).comp u₃ = u₁.comp (u₂.comp u₃) := by
  funext x
  exact eval_comp u₁ u₂ (u₃ x)

@[simp]
theorem comp_id_left (u : VarUpdate X B) : id.comp u = u := by
  funext x
  exact eval_id (u x)

@[simp]
theorem comp_id_right (u : VarUpdate X B) : u.comp id = u := by
  funext x
  simp [comp, id]

theorem isCopyless_id : (id : VarUpdate X B).IsCopyless := by
  intro y₁ y₂ i₁ i₂ x h₁ h₂
  have hi₁ : i₁.val = 0 := by
    have := i₁.isLt
    simp only [id, List.length_singleton] at this
    omega
  have hi₂ : i₂.val = 0 := by
    have := i₂.isLt
    simp only [id, List.length_singleton] at this
    omega
  have h1' : y₁ = x := by
    have hget : (id y₁ : List (X ⊕ B))[0] = Sum.inl x := by simpa [hi₁] using h₁
    simpa [id] using hget
  have h2' : y₂ = x := by
    have hget : (id y₂ : List (X ⊕ B))[0] = Sum.inl x := by simpa [hi₂] using h₂
    simpa [id] using hget
  exact ⟨h1'.trans h2'.symm, hi₁.trans hi₂.symm⟩

private theorem getElem_flatMap_decomp {α β : Type*} (f : α → List β) :
    ∀ (l : List α) (i : ℕ) (hi : i < (l.flatMap f).length),
      ∃ (j : Fin l.length) (k : Fin (f l[j]).length),
        (l.flatMap f)[i] = (f l[j])[k] ∧
        i = ((l.take j.val).flatMap f).length + k.val
  | [], i, hi => by simp at hi
  | a :: rest, i, hi => by
    simp only [List.flatMap_cons, List.length_append] at hi ⊢
    by_cases hlt : i < (f a).length
    · refine ⟨⟨0, by simp⟩, ⟨i, hlt⟩, ?_, by simp⟩
      simp [List.getElem_append_left hlt]
    · have hi' : i - (f a).length < (rest.flatMap f).length := by omega
      obtain ⟨j, k, hget, hidx⟩ := getElem_flatMap_decomp f rest (i - (f a).length) hi'
      refine ⟨j.succ, k, ?_, ?_⟩
      · simpa [List.getElem_append_right (Nat.not_lt.mp hlt)] using hget
      · simp only [Fin.val_succ, List.take_succ_cons, List.flatMap_cons, List.length_append]
        omega

/-- Composition of copyless updates is copyless (Section 2.2, `subsec:wnsst`). -/
theorem isCopyless_comp {u₁ u₂ : VarUpdate X B}
    (h₁ : u₁.IsCopyless) (h₂ : u₂.IsCopyless) :
    (u₁.comp u₂).IsCopyless := by
  intro y₁ y₂ i₁ i₂ x hx₁ hx₂
  let f : X ⊕ B → List (X ⊕ B) := Sum.elim u₁ (fun b => [Sum.inr b])
  obtain ⟨j₁, k₁, hget₁, hidx₁⟩ := getElem_flatMap_decomp f (u₂ y₁) i₁.val i₁.isLt
  obtain ⟨j₂, k₂, hget₂, hidx₂⟩ := getElem_flatMap_decomp f (u₂ y₂) i₂.val i₂.isLt
  have hx₁' : (f (u₂ y₁)[j₁])[k₁] = Sum.inl x := hget₁.symm.trans hx₁
  have hx₂' : (f (u₂ y₂)[j₂])[k₂] = Sum.inl x := hget₂.symm.trans hx₂
  cases hs₁ : (u₂ y₁)[j₁] with
  | inr b₁ =>
    have hk0 : k₁.val = 0 := by
      have hklt : k₁.val < 1 := by simpa [f, hs₁] using k₁.isLt
      omega
    simp [f, hs₁, hk0] at hx₁'
  | inl z₁ =>
    cases hs₂ : (u₂ y₂)[j₂] with
    | inr b₂ =>
      have hk0 : k₂.val = 0 := by
        have hklt : k₂.val < 1 := by simpa [f, hs₂] using k₂.isLt
        omega
      simp [f, hs₂, hk0] at hx₂'
    | inl z₂ =>
      have hk₁lt : k₁.val < (u₁ z₁).length := by simpa [f, hs₁] using k₁.isLt
      have hk₂lt : k₂.val < (u₁ z₂).length := by simpa [f, hs₂] using k₂.isLt
      have hu₁₁ : (u₁ z₁)[k₁.val]'hk₁lt = Sum.inl x := by simpa [f, hs₁] using hx₁'
      have hu₁₂ : (u₁ z₂)[k₂.val]'hk₂lt = Sum.inl x := by simpa [f, hs₂] using hx₂'
      obtain ⟨hz, hk⟩ := h₁ z₁ z₂ ⟨k₁.val, hk₁lt⟩ ⟨k₂.val, hk₂lt⟩ x hu₁₁ hu₁₂
      subst hz
      obtain ⟨hy, hj⟩ := h₂ y₁ y₂ j₁ j₂ z₁ hs₁ hs₂
      subst hy
      have hj' : j₁ = j₂ := Fin.ext hj
      subst hj'
      dsimp at hk
      exact ⟨rfl, by omega⟩

theorem isAppendOnly_id (f : X) : (id : VarUpdate X B).IsAppendOnly f :=
  ⟨[], rfl⟩

theorem isAppendOnly_comp {f : X} {u₁ u₂ : VarUpdate X B}
    (h₁ : u₁.IsAppendOnly f) (h₂ : u₂.IsAppendOnly f) :
    (u₁.comp u₂).IsAppendOnly f := by
  rcases h₁ with ⟨w₁, hw₁⟩
  rcases h₂ with ⟨w₂, hw₂⟩
  exact ⟨w₁ ++ u₁.eval w₂, by simp [comp, hw₂, hw₁]⟩

end VarUpdate

/-- A valuation maps each string variable `x ∈ X` to a finite output string in `B*`. -/
abbrev Valuation (X B : Type u) : Type u :=
  X → List B

namespace Valuation

variable {X B : Type u}

/-- The initial valuation assigning the empty string `ε` to every variable. -/
@[expose] def empty : Valuation X B :=
  fun _ => []

/-- Evaluate a string in `(X ∪ B)*` under valuation `α`. -/
@[expose] def evalWord (α : Valuation X B) (w : List (X ⊕ B)) : List B :=
  w.flatMap (Sum.elim α fun b => [b])

/-- Apply a variable update `u` to a valuation `α`. -/
@[expose] def apply (u : VarUpdate X B) (α : Valuation X B) : Valuation X B :=
  fun x => α.evalWord (u x)

theorem empty_var (x : X) : (empty : Valuation X B) x = [] := rfl

theorem apply_var (u : VarUpdate X B) (α : Valuation X B) (x : X) :
    α.apply u x = α.evalWord (u x) := rfl

theorem evalWord_map_inr (α : Valuation X B) (l : List B) :
    α.evalWord (l.map Sum.inr) = l := by
  simp [evalWord, List.flatMap_map]

theorem evalWord_flatMap {γ : Type*} (α : Valuation X B) (l : List γ)
    (f : γ → List (X ⊕ B)) :
    α.evalWord (l.flatMap f) = l.flatMap (fun a => α.evalWord (f a)) := by
  exact List.flatMap_assoc

@[simp]
theorem evalWord_nil (α : Valuation X B) : α.evalWord [] = [] := by
  rfl

@[simp]
theorem evalWord_cons_inl (α : Valuation X B) (x : X) (w : List (X ⊕ B)) :
    α.evalWord (Sum.inl x :: w) = α x ++ α.evalWord w := by
  rfl

@[simp]
theorem evalWord_cons_inr (α : Valuation X B) (b : B) (w : List (X ⊕ B)) :
    α.evalWord (Sum.inr b :: w) = b :: α.evalWord w := by
  rfl

@[simp]
theorem evalWord_append (α : Valuation X B) (w₁ w₂ : List (X ⊕ B)) :
    α.evalWord (w₁ ++ w₂) = α.evalWord w₁ ++ α.evalWord w₂ :=
  List.flatMap_append

theorem evalWord_eval (α : Valuation X B) (u : VarUpdate X B) (w : List (X ⊕ B)) :
    α.evalWord (u.eval w) = (α.apply u).evalWord w := by
  induction w with
  | nil => rfl
  | cons s rest ih =>
    cases s with
    | inl x => simp [apply, ih]
    | inr b => simp [ih]

theorem apply_comp (α : Valuation X B) (u₁ u₂ : VarUpdate X B) :
    α.apply (u₁.comp u₂) = (α.apply u₁).apply u₂ := by
  funext x
  exact α.evalWord_eval u₁ (u₂ x)

theorem prefix_apply_of_appendOnly {f : X} {u : VarUpdate X B}
    (h : u.IsAppendOnly f) (α : Valuation X B) :
    α f <+: α.apply u f := by
  rcases h with ⟨w, hw⟩
  exact ⟨α.evalWord w, by simp [apply, hw]⟩

end Valuation

/-- Prefix valuations along an infinite sequence of updates `us : ωSequence (VarUpdate X B)`. -/
@[expose] def runVal {X B : Type u} (us : ωSequence (VarUpdate X B)) : ℕ → Valuation X B
  | 0 => Valuation.empty
  | n + 1 => (runVal us n).apply (us n)

@[simp]
theorem runVal_zero {X B : Type u} (us : ωSequence (VarUpdate X B)) :
    runVal us 0 = Valuation.empty := by
  rfl

@[simp]
theorem runVal_succ {X B : Type u} (us : ωSequence (VarUpdate X B)) (n : ℕ) :
    runVal us (n + 1) = (runVal us n).apply (us n) := by
  rfl

/-- A sequence of finite strings `seq : ℕ → List B` converges to the ω-string `w'`
when every `seq n` is a prefix of `w'` and lengths grow without bound. -/
@[expose] def ConvergesTo {B : Type u} (seq : ℕ → List B) (w' : ωSequence B) : Prop :=
  (∀ n : ℕ, seq n = w'.take (seq n).length) ∧ (∀ k : ℕ, ∃ n : ℕ, k ≤ (seq n).length)

theorem ConvergesTo.unique {B : Type u} {seq : ℕ → List B} {w₁ w₂ : ωSequence B}
    (h₁ : ConvergesTo seq w₁) (h₂ : ConvergesTo seq w₂) :
    w₁ = w₂ := by
  ext k
  obtain ⟨n, hn⟩ := h₁.2 (k + 1)
  have h1n := h₁.1 n
  have h2n := h₂.1 n
  have hlen1 : k < (w₁.take (seq n).length).length := by
    rw [← h1n]; omega
  have hlen2 : k < (w₂.take (seq n).length).length := by
    rw [← h2n]; omega
  have heq : (w₁.take (seq n).length)[k]'hlen1 = (w₂.take (seq n).length)[k]'hlen2 := by
    simp [← h1n, ← h2n]
  have hget : ∀ (w : ωSequence B) (m : ℕ) (hk : k < m),
      (w.take m)[k]'(by simp [hk]) = w k := by
    intro w m hk
    simp
  have h1k := hget w₁ (seq n).length (by omega)
  have h2k := hget w₂ (seq n).length (by omega)
  exact h1k.symm.trans (heq.trans h2k)

/-- Base structure of a copyless nondeterministic streaming ω-string transducer (`ω-NSST`)
without acceptance condition (Definition 3). -/
structure OmegaNSSTBase (A B S X : Type u) where
  /-- Set of initial states `I ⊆ S`. -/
  init : Set S
  /-- Set of allowed variable updates `U`. -/
  updates : Set (VarUpdate X B)
  /-- Transition relation `Δ : S × A → 2^{U × S}`. -/
  trans : S → A → Set (VarUpdate X B × S)
  /-- Append-only output variable `f ∈ X`. -/
  outVar : X
  /-- Every transition uses an update in `U`. -/
  trans_mem_updates : ∀ s a u s', (u, s') ∈ trans s a → u ∈ updates
  /-- Every update in `U` is copyless. -/
  copyless : ∀ u ∈ updates, u.IsCopyless
  /-- Every update in `U` is append-only on `outVar`. -/
  appendOnly : ∀ u ∈ updates, u.IsAppendOnly outVar

namespace OmegaNSSTBase

variable {A B S X : Type u}

/-- A transducer is deterministic (`ω-DSST`) if `|I| = 1` and `|Δ(s, a)| = 1` for all `s, a`. -/
@[expose] def IsDeterministic (T : OmegaNSSTBase A B S X) : Prop :=
  (∃! s₀ : S, s₀ ∈ T.init) ∧ (∀ (s : S) (a : A), ∃! p : VarUpdate X B × S, p ∈ T.trans s a)

/-- A run of `T` on input `w : ωSequence A` consists of state sequence `ss` and update
sequence `us` starting in `init` and following `trans`. -/
structure Run (T : OmegaNSSTBase A B S X) (w : ωSequence A)
    (ss : ωSequence S) (us : ωSequence (VarUpdate X B)) : Prop where
  /-- Initial state membership `ss 0 ∈ I`. -/
  start : ss 0 ∈ T.init
  /-- Stepwise transition validity `(us k, ss (k + 1)) ∈ Δ(ss k, w k)`. -/
  step : ∀ k : ℕ, (us k, ss (k + 1)) ∈ T.trans (ss k) (w k)

/-- The output sequence `n ↦ val_{r_n}(f)` produced along an update sequence `us`. -/
@[expose] def outputSeq (T : OmegaNSSTBase A B S X)
    (us : ωSequence (VarUpdate X B)) : ℕ → List B :=
  fun n => runVal us n T.outVar

theorem outputSeq_at (T : OmegaNSSTBase A B S X) (us : ωSequence (VarUpdate X B)) (n : ℕ) :
    T.outputSeq us n = runVal us n T.outVar := rfl

theorem outputSeq_prefix_succ (T : OmegaNSSTBase A B S X) {w : ωSequence A}
    {ss : ωSequence S} {us : ωSequence (VarUpdate X B)} (hr : T.Run w ss us) (n : ℕ) :
    T.outputSeq us n <+: T.outputSeq us (n + 1) := by
  have hu : us n ∈ T.updates := T.trans_mem_updates _ _ _ _ (hr.step n)
  exact Valuation.prefix_apply_of_appendOnly (T.appendOnly _ hu) (runVal us n)

theorem Run.unique_of_isDeterministic {T : OmegaNSSTBase A B S X} (hd : T.IsDeterministic)
    {w : ωSequence A} {ss₁ ss₂ : ωSequence S} {us₁ us₂ : ωSequence (VarUpdate X B)}
    (hr₁ : T.Run w ss₁ us₁) (hr₂ : T.Run w ss₂ us₂) :
    ss₁ = ss₂ ∧ us₁ = us₂ := by
  have hss : ∀ n : ℕ, ss₁ n = ss₂ n := by
    intro n
    induction n with
    | zero =>
      rcases hd.1 with ⟨s₀, _, hs₀⟩
      exact (hs₀ _ hr₁.start).trans (hs₀ _ hr₂.start).symm
    | succ n ih =>
      rcases hd.2 (ss₁ n) (w n) with ⟨p, _, hp⟩
      have h1 := hp _ (hr₁.step n)
      have h2 := hp _ (by rw [ih]; exact hr₂.step n)
      exact congrArg Prod.snd (h1.trans h2.symm)
  have hus : ∀ n : ℕ, us₁ n = us₂ n := by
    intro n
    rcases hd.2 (ss₁ n) (w n) with ⟨p, _, hp⟩
    have h1 := hp _ (hr₁.step n)
    have h2 := hp _ (by rw [hss n]; exact hr₂.step n)
    exact congrArg Prod.fst (h1.trans h2.symm)
  exact ⟨DFunLike.ext _ _ hss, DFunLike.ext _ _ hus⟩

end OmegaNSSTBase

/-- Nondeterministic Büchi streaming ω-string transducer (`NBT`, Definition 3). -/
structure OmegaNBT (A B S X : Type u) extends OmegaNSSTBase A B S X where
  /-- Büchi accepting state set `F ⊆ S`. -/
  accept : Set S

/-- Nondeterministic Muller streaming ω-string transducer (`NMT`, Definition 3). -/
structure OmegaNMT (A B S X : Type u) extends OmegaNSSTBase A B S X where
  /-- Muller acceptance family `𝔽 ⊆ 2^S`. -/
  accept : Set (Set S)

namespace OmegaNBT

variable {A B S X : Type u}

/-- A run `(ss, us)` of an `NBT` is accepting if states in `accept` are visited infinitely
often (`Inf(r) ∩ F ≠ ∅`). -/
@[expose] def AcceptsRun (T : OmegaNBT A B S X) (w : ωSequence A)
    (ss : ωSequence S) (us : ωSequence (VarUpdate X B)) : Prop :=
  T.Run w ss us ∧ (ss.infOcc ∩ T.accept).Nonempty

/-- The relation on ω-strings realized by an `NBT`. -/
@[expose] def rel (T : OmegaNBT A B S X) : Set (ωSequence A × ωSequence B) :=
  { p | ∃ ss us, T.AcceptsRun p.1 ss us ∧ ConvergesTo (T.outputSeq us) p.2 }

/-- The underlying `Cslib.Automata.NA.Buchi` obtained by projecting away variables and
updates. -/
@[expose] def toBuchiAutomaton (T : OmegaNBT A B S X) : Cslib.Automata.NA.Buchi S A where
  Tr s a s' := ∃ u, (u, s') ∈ T.trans s a
  start := T.init
  accept := T.accept

theorem isFunctional_of_isDeterministic (T : OmegaNBT A B S X) (hd : T.IsDeterministic) :
    IsFunctionalRel T.rel := by
  intro w w₁ w₂ ⟨ss₁, us₁, ⟨hr₁, _⟩, hc₁⟩ ⟨ss₂, us₂, ⟨hr₂, _⟩, hc₂⟩
  obtain ⟨_, hus⟩ := OmegaNSSTBase.Run.unique_of_isDeterministic hd hr₁ hr₂
  subst hus
  exact hc₁.unique hc₂

end OmegaNBT

namespace OmegaNMT

variable {A B S X : Type u}

/-- A run `(ss, us)` of an `NMT` is accepting if `Inf(r) ∈ 𝔽`. -/
@[expose] def AcceptsRun (T : OmegaNMT A B S X) (w : ωSequence A)
    (ss : ωSequence S) (us : ωSequence (VarUpdate X B)) : Prop :=
  T.Run w ss us ∧ ss.infOcc ∈ T.accept

/-- The relation on ω-strings realized by an `NMT`. -/
@[expose] def rel (T : OmegaNMT A B S X) : Set (ωSequence A × ωSequence B) :=
  { p | ∃ ss us, T.AcceptsRun p.1 ss us ∧ ConvergesTo (T.outputSeq us) p.2 }

theorem mem_rel (T : OmegaNMT A B S X) {w : ωSequence A} {w' : ωSequence B} :
    (w, w') ∈ T.rel ↔ ∃ ss us, T.AcceptsRun w ss us ∧ ConvergesTo (T.outputSeq us) w' := Iff.rfl

/-- The underlying `Cslib.Automata.NA.Muller` obtained by projecting away variables and
updates. -/
@[expose] def toMullerAutomaton (T : OmegaNMT A B S X) : Cslib.Automata.NA.Muller S A where
  Tr s a s' := ∃ u, (u, s') ∈ T.trans s a
  start := T.init
  accept := T.accept

theorem isFunctional_of_isDeterministic (T : OmegaNMT A B S X) (hd : T.IsDeterministic) :
    IsFunctionalRel T.rel := by
  intro w w₁ w₂ ⟨ss₁, us₁, ⟨hr₁, _⟩, hc₁⟩ ⟨ss₂, us₂, ⟨hr₂, _⟩, hc₂⟩
  obtain ⟨_, hus⟩ := OmegaNSSTBase.Run.unique_of_isDeterministic hd hr₁ hr₂
  subst hus
  exact hc₁.unique hc₂

end OmegaNMT

/-- A relation `R` is `NBT`-definable if realized by some finite-state, finite-variable,
finite-update `OmegaNBT`. -/
@[expose] def IsNBTDefinable {A B : Type u} (R : Set (ωSequence A × ωSequence B)) : Prop :=
  ∃ (S X : Type u) (_ : Finite S) (_ : Finite X) (T : OmegaNBT A B S X),
    T.updates.Finite ∧ T.rel = R

/-- A relation `R` is `NMT`-definable if realized by some finite-state, finite-variable,
finite-update `OmegaNMT`. -/
@[expose] def IsNMTDefinable {A B : Type u} (R : Set (ωSequence A × ωSequence B)) : Prop :=
  ∃ (S X : Type u) (_ : Finite S) (_ : Finite X) (T : OmegaNMT A B S X),
    T.updates.Finite ∧ T.rel = R

/-- A relation `R` is `DBT`-definable if realized by a deterministic finite `OmegaNBT`. -/
@[expose] def IsDBTDefinable {A B : Type u} (R : Set (ωSequence A × ωSequence B)) : Prop :=
  ∃ (S X : Type u) (_ : Finite S) (_ : Finite X) (T : OmegaNBT A B S X),
    T.updates.Finite ∧ T.IsDeterministic ∧ T.rel = R

/-- A relation `R` is `DMT`-definable if realized by a deterministic finite `OmegaNMT`. -/
@[expose] def IsDMTDefinable {A B : Type u} (R : Set (ωSequence A × ωSequence B)) : Prop :=
  ∃ (S X : Type u) (_ : Finite S) (_ : Finite X) (T : OmegaNMT A B S X),
    T.updates.Finite ∧ T.IsDeterministic ∧ T.rel = R

/-- A relation `R` is definable by a functional `NMT`. -/
@[expose] def IsFunctionalNMTDefinable {A B : Type u}
    (R : Set (ωSequence A × ωSequence B)) : Prop :=
  IsNMTDefinable R ∧ IsFunctionalRel R

/-- A relation `R` is definable by a functional `NBT`. -/
@[expose] def IsFunctionalNBTDefinable {A B : Type u}
    (R : Set (ωSequence A × ωSequence B)) : Prop :=
  IsNBTDefinable R ∧ IsFunctionalRel R

/-- Alur–Filiot–Trivedi ω-NMT (`Remark 1`, `remark:output`), whose output mechanism is a
partial function `Ω : 2^S ⇀ X*` specifying a nodup list of variables `x₁ ... xₙ` where
within each accepting Muller set `S'`, `x₁, ..., x_{n-1}` are preserved unchanged and
`xₙ` is only appended to. -/
structure AFT12NMT (A B S X : Type u) where
  /-- Set of initial states. -/
  init : Set S
  /-- Set of allowed copyless updates. -/
  updates : Set (VarUpdate X B)
  /-- Transition relation `Δ : S × A → 2^{U × S}`. -/
  trans : S → A → Set (VarUpdate X B × S)
  /-- Every transition uses an update in `updates`. -/
  trans_mem_updates : ∀ s a u s', (u, s') ∈ trans s a → u ∈ updates
  /-- Every update in `updates` is copyless. -/
  copyless : ∀ u ∈ updates, u.IsCopyless
  /-- Partial output function `Ω : 2^S ⇀ X*`. -/
  outMap : Set S → Option (List X)
  /-- Each defined output string `Ω(S')` is nonempty and copyless (no repeated variables). -/
  outMap_nodup : ∀ S' xs, outMap S' = some xs → xs ≠ [] ∧ xs.Nodup
  /-- On transitions within `S'`, prefix variables `x_k` (`k < n - 1`) are unchanged and
  the final variable `x_{n - 1}` is append-only (`Remark 1`, conditions (1)–(2)). -/
  outMap_stable : ∀ (S' : Set S) (xs : List X) (hxs : outMap S' = some xs),
    ∀ s ∈ S', ∀ s' ∈ S', ∀ a u, (u, s') ∈ trans s a →
      (∀ (i : Fin xs.length), i.val + 1 < xs.length → u xs[i] = [Sum.inl xs[i]]) ∧
      u.IsAppendOnly (xs.getLast (outMap_nodup S' xs hxs).1)

/-- Run of an `AFT12NMT` on an ω-string `w`. -/
structure AFT12NMT.Run {A B S X : Type u} (T : AFT12NMT A B S X) (w : ωSequence A)
    (ss : ωSequence S) (us : ωSequence (VarUpdate X B)) : Prop where
  /-- Initial state condition. -/
  start : ss 0 ∈ T.init
  /-- Stepwise transition condition. -/
  step : ∀ k : ℕ, (us k, ss (k + 1)) ∈ T.trans (ss k) (w k)

/-- Relation realized by an `AFT12NMT`: a run `(ss, us)` is accepting when `Ω(Inf(ss)) = some xs`
and the concatenated valuations `val_{r_n}(x₁) ++ ... ++ val_{r_n}(xₙ)` eventually stabilize
to prefixes converging to `w'`. -/
@[expose] def AFT12NMT.rel {A B S X : Type u} (T : AFT12NMT A B S X) :
    Set (ωSequence A × ωSequence B) :=
  { p | ∃ (ss : ωSequence S) (us : ωSequence (VarUpdate X B)) (xs : List X),
      T.Run p.1 ss us ∧ T.outMap ss.infOcc = some xs ∧
      ∃ N : ℕ, (∀ n ≥ N, ss n ∈ ss.infOcc) ∧
        ConvergesTo (fun n => xs.flatMap (runVal us (n + N))) p.2 }

/-- A relation `R` is definable by a finite `AFT12NMT`. -/
@[expose] def IsAFT12NMTDefinable {A B : Type u} (R : Set (ωSequence A × ωSequence B)) : Prop :=
  ∃ (S X : Type u) (_ : Finite S) (_ : Finite X) (T : AFT12NMT A B S X),
    T.updates.Finite ∧ T.rel = R

end OmegaNSST

end Papers.arxiv_1910_09072
