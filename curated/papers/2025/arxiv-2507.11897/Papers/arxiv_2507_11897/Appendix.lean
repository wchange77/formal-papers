module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tyler Hou, Shadaj Laddad, Joseph M.
   Hellerstein, "Towards Relational Contextual Equality Saturation", arXiv:2507.11897,
   https://arxiv.org/abs/2507.11897. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Logic.Relation
public import Mathlib.Order.Defs.Lattice
public import Mathlib.Order.Lattice
public import Mathlib.Order.Setoid.Basic

/-!
# Appendix A: Lattices, Binary Relations, and Equivalence Relations

Formalizes the background definitions and integer lattice example in Appendix A
(`main.tex`, lines 573–615) of
*Towards Relational Contextual Equality Saturation* (`arXiv:2507.11897`), connecting the
paper's algebraic definitions of meet semilattices, join semilattices, lattices, and
subset-of-product binary/equivalence relations directly to Mathlib's canonical carriers
`SemilatticeInf`, `SemilatticeSup`, `Lattice`, and `Setoid`.

## Main definitions

* `Papers.arxiv_2507_11897.meetSemilatticeOfAlgebraic`: constructs a `SemilatticeInf` from an
  idempotent, commutative, associative meet operation.
* `Papers.arxiv_2507_11897.joinSemilatticeOfAlgebraic`: constructs a `SemilatticeSup` from an
  idempotent, commutative, associative join operation.
* `Papers.arxiv_2507_11897.latticeOfAlgebraic`: constructs a `Lattice` from algebraic meet and
  join operations satisfying the absorption laws.
* `Papers.arxiv_2507_11897.BinaryRel`, `IsEquivRel`, `relSet`, `setoidOfEquivRel`, and
  `transClosureSet`: subset-of-product binary relations, equivalence relations, and transitive
  closure bridging Appendix A to Mathlib's `Setoid`.

## Main results

* `Papers.arxiv_2507_11897.meetSemilattice_algebraic_laws`,
  `joinSemilattice_algebraic_laws`, and `lattice_algebraic_laws`: equivalence between Mathlib's
  order-theoretic (semi)lattices and the paper's algebraic definitions.
* `Papers.arxiv_2507_11897.int_min_max_lattice_properties`: verification of all four properties
  of the integer lattice `(ℤ, min, max)` (Appendix A Example, `main.tex:597-608`).
-/

public section

namespace Papers.arxiv_2507_11897

universe u

section SemilatticesAndLattices

/-- Algebraic characterization of a meet semilattice (`SemilatticeInf`), corresponding to
Appendix A, Definition 1 (`main.tex:576-581`): the meet operator `⊓` is idempotent, commutative,
and associative, and induces the partial order via `a ≤ b ↔ a ⊓ b = a`. -/
theorem meetSemilattice_algebraic_laws {S : Type u} [SemilatticeInf S] :
    (∀ a : S, a ⊓ a = a) ∧
    (∀ a b : S, a ⊓ b = b ⊓ a) ∧
    (∀ a b c : S, a ⊓ b ⊓ c = a ⊓ (b ⊓ c)) ∧
    (∀ a b : S, a ≤ b ↔ a ⊓ b = a) :=
  ⟨inf_idem, inf_comm, inf_assoc, fun _ _ ↦ inf_eq_left.symm⟩

/-- Constructs a Mathlib `SemilatticeInf S` from an algebraic meet semilattice `(S, meet)` where
`meet` is idempotent, commutative, and associative (Appendix A, Definition 1, `main.tex:576-581`).
-/
@[expose, instance_reducible]
def meetSemilatticeOfAlgebraic {S : Type u} (meet : S → S → S)
    (h_idem : ∀ a : S, meet a a = a)
    (h_comm : ∀ a b : S, meet a b = meet b a)
    (h_assoc : ∀ a b c : S, meet (meet a b) c = meet a (meet b c)) :
    SemilatticeInf S :=
  let _ : Min S := ⟨meet⟩
  SemilatticeInf.mk' h_comm h_assoc h_idem

/-- In the meet semilattice constructed from an algebraic meet operation, `a ≤ b` holds if and
only if `meet a b = a` (Appendix A, Definition 1, `main.tex:580`). -/
theorem le_iff_meet_eq_of_algebraic {S : Type u} (meet : S → S → S)
    (h_idem : ∀ a : S, meet a a = a)
    (h_comm : ∀ a b : S, meet a b = meet b a)
    (h_assoc : ∀ a b c : S, meet (meet a b) c = meet a (meet b c))
    (a b : S) :
    @LE.le S (meetSemilatticeOfAlgebraic meet h_idem h_comm h_assoc).toLE a b ↔
      meet a b = a := by
  change meet b a = a ↔ meet a b = a
  rw [h_comm]

/-- Algebraic characterization of a join semilattice (`SemilatticeSup`), corresponding to
Appendix A, Definition 2 (`main.tex:583-588`): the join operator `⊔` is idempotent, commutative,
and associative, and induces the partial order via `a ≥ b ↔ a ⊔ b = a`. -/
theorem joinSemilattice_algebraic_laws {S : Type u} [SemilatticeSup S] :
    (∀ a : S, a ⊔ a = a) ∧
    (∀ a b : S, a ⊔ b = b ⊔ a) ∧
    (∀ a b c : S, a ⊔ b ⊔ c = a ⊔ (b ⊔ c)) ∧
    (∀ a b : S, a ≥ b ↔ a ⊔ b = a) :=
  ⟨sup_idem, sup_comm, sup_assoc, fun _ _ ↦ sup_eq_left.symm⟩

/-- Constructs a Mathlib `SemilatticeSup S` from an algebraic join semilattice `(S, join)` where
`join` is idempotent, commutative, and associative (Appendix A, Definition 2, `main.tex:583-588`).
-/
@[expose, instance_reducible]
def joinSemilatticeOfAlgebraic {S : Type u} (join : S → S → S)
    (h_idem : ∀ a : S, join a a = a)
    (h_comm : ∀ a b : S, join a b = join b a)
    (h_assoc : ∀ a b c : S, join (join a b) c = join a (join b c)) :
    SemilatticeSup S :=
  let _ : Max S := ⟨join⟩
  SemilatticeSup.mk' h_comm h_assoc h_idem

/-- In the join semilattice constructed from an algebraic join operation, `a ≥ b` holds if and
only if `join a b = a` (Appendix A, Definition 2, `main.tex:587`). -/
theorem ge_iff_join_eq_of_algebraic {S : Type u} (join : S → S → S)
    (h_idem : ∀ a : S, join a a = a)
    (h_comm : ∀ a b : S, join a b = join b a)
    (h_assoc : ∀ a b c : S, join (join a b) c = join a (join b c))
    (a b : S) :
    @GE.ge S (joinSemilatticeOfAlgebraic join h_idem h_comm h_assoc).toLE a b ↔
      join a b = a := by
  change join b a = a ↔ join a b = a
  rw [h_comm]

/-- Algebraic characterization of a lattice (`Lattice`), corresponding to Appendix A, Definition 3
(`main.tex:590-595`): `(S, ⊓)` is a meet semilattice, `(S, ⊔)` is a join semilattice, and the
absorption laws `a ⊓ (a ⊔ b) = a` and `a ⊔ (a ⊓ b) = a` hold. -/
theorem lattice_algebraic_laws {S : Type u} [Lattice S] :
    (∀ a : S, a ⊓ a = a) ∧
    (∀ a b : S, a ⊓ b = b ⊓ a) ∧
    (∀ a b c : S, a ⊓ b ⊓ c = a ⊓ (b ⊓ c)) ∧
    (∀ a : S, a ⊔ a = a) ∧
    (∀ a b : S, a ⊔ b = b ⊔ a) ∧
    (∀ a b c : S, a ⊔ b ⊔ c = a ⊔ (b ⊔ c)) ∧
    (∀ a b : S, a ⊓ (a ⊔ b) = a ∧ a ⊔ (a ⊓ b) = a) :=
  ⟨inf_idem, inf_comm, inf_assoc, sup_idem, sup_comm, sup_assoc,
    fun _ _ ↦ ⟨inf_sup_self, sup_inf_self⟩⟩

/-- Constructs a Mathlib `Lattice S` from algebraic meet and join operations satisfying
commutativity, associativity, and both absorption laws (Appendix A, Definition 3,
`main.tex:590-595`). Idempotence of both operations follows automatically from absorption. -/
@[expose, instance_reducible]
def latticeOfAlgebraic {S : Type u} (meet join : S → S → S)
    (h_meet_comm : ∀ a b : S, meet a b = meet b a)
    (h_meet_assoc : ∀ a b c : S, meet (meet a b) c = meet a (meet b c))
    (h_join_comm : ∀ a b : S, join a b = join b a)
    (h_join_assoc : ∀ a b c : S, join (join a b) c = join a (join b c))
    (h_absorb_meet : ∀ a b : S, meet a (join a b) = a)
    (h_absorb_join : ∀ a b : S, join a (meet a b) = a) :
    Lattice S :=
  let _ : Min S := ⟨meet⟩
  let _ : Max S := ⟨join⟩
  Lattice.mk' h_join_comm h_join_assoc h_meet_comm h_meet_assoc h_absorb_join h_absorb_meet

/-- In an algebraic lattice, the partial order induced by `meet` (`meet a b = a`) coincides with
the partial order induced by `join` (`join b a = b`, i.e., `b ≥ a`). -/
theorem algebraic_lattice_le_iff {S : Type u} (meet join : S → S → S)
    (h_meet_comm : ∀ a b : S, meet a b = meet b a)
    (h_meet_assoc : ∀ a b c : S, meet (meet a b) c = meet a (meet b c))
    (h_join_comm : ∀ a b : S, join a b = join b a)
    (h_join_assoc : ∀ a b c : S, join (join a b) c = join a (join b c))
    (h_absorb_meet : ∀ a b : S, meet a (join a b) = a)
    (h_absorb_join : ∀ a b : S, join a (meet a b) = a)
    (a b : S) :
    (@LE.le S (latticeOfAlgebraic meet join h_meet_comm h_meet_assoc h_join_comm h_join_assoc
        h_absorb_meet h_absorb_join).toLE a b ↔ meet a b = a) ∧
    (@LE.le S (latticeOfAlgebraic meet join h_meet_comm h_meet_assoc h_join_comm h_join_assoc
        h_absorb_meet h_absorb_join).toLE a b ↔ join b a = b) := by
  constructor
  · change join a b = b ↔ meet a b = a
    exact ⟨fun h ↦ by rw [← h, h_absorb_meet],
      fun h ↦ by rw [← h, h_join_comm, h_meet_comm a b, h_absorb_join]⟩
  · change join a b = b ↔ join b a = b
    rw [h_join_comm]

/-- Appendix A Example (`main.tex:597-608`): `(ℤ, min, max)` is a lattice, and for all
`a, b, c : ℤ`:
1. `min` and `max` are idempotent, associative, and commutative;
2. the lattice meet is `min`, and `min a b = a ↔ a ≤ b`;
3. the lattice join is `max`, and `max a b = a ↔ a ≥ b`;
4. `min a (max a b) = a` and `max a (min a b) = a`. -/
theorem int_min_max_lattice_properties (a b c : ℤ) :
    ((inferInstance : Lattice ℤ).inf a b = min a b ∧
      (inferInstance : Lattice ℤ).sup a b = max a b) ∧
    (min a a = a ∧ min (min a b) c = min a (min b c) ∧ min a b = min b a) ∧
    (max a a = a ∧ max (max a b) c = max a (max b c) ∧ max a b = max b a) ∧
    (min a b = a ↔ a ≤ b) ∧
    (max a b = a ↔ a ≥ b) ∧
    (min a (max a b) = a ∧ max a (min a b) = a) := by
  refine ⟨⟨rfl, rfl⟩,
    ⟨min_self a, min_assoc a b c, min_comm a b⟩,
    ⟨max_self a, max_assoc a b c, max_comm a b⟩,
    inf_eq_left,
    sup_eq_left,
    ⟨min_eq_left (le_max_left a b), max_eq_left (min_le_left a b)⟩⟩

end SemilatticesAndLattices

section BinaryAndEquivalenceRelations

/-- A binary relation on a type `A` viewed as a subset of `A × A` (Appendix A, Definition 4,
`main.tex:610-615`). -/
abbrev BinaryRel (A : Type u) : Type u := Set (A × A)

/-- A subset `R ⊆ A × A` is an equivalence relation if the corresponding binary predicate
`fun a b ↦ (a, b) ∈ R` is reflexive, symmetric, and transitive (Appendix A, Definition 4,
`main.tex:610-615`). -/
def IsEquivRel {A : Type u} (R : BinaryRel A) : Prop :=
  Equivalence (fun a b : A ↦ (a, b) ∈ R)

/-- Unfolding characterization of `IsEquivRel` as reflexivity, symmetry, and transitivity. -/
theorem isEquivRel_iff {A : Type u} (R : BinaryRel A) :
    IsEquivRel R ↔
      (∀ a : A, (a, a) ∈ R) ∧
      (∀ a b : A, (a, b) ∈ R → (b, a) ∈ R) ∧
      (∀ a b c : A, (a, b) ∈ R → (b, c) ∈ R → (a, c) ∈ R) := by
  exact ⟨fun h ↦ ⟨h.refl, fun _ _ hab ↦ h.symm hab, fun _ _ _ hab hbc ↦ h.trans hab hbc⟩,
    fun ⟨hr, hs, ht⟩ ↦ ⟨hr, @hs, @ht⟩⟩

/-- The subset of `A × A` corresponding to a `Setoid A`. -/
def relSet {A : Type u} (s : Setoid A) : BinaryRel A :=
  { p | s p.1 p.2 }

/-- Membership in `relSet s` is equivalent to relatedness under `s`. -/
@[simp]
theorem mem_relSet_iff {A : Type u} (s : Setoid A) (a b : A) :
    (a, b) ∈ relSet s ↔ s a b := by
  rfl

/-- The relation set `relSet s` of any `Setoid A` satisfies `IsEquivRel`. -/
theorem relSet_isEquivRel {A : Type u} (s : Setoid A) : IsEquivRel (relSet s) := by
  exact s.iseqv

/-- Converts a subset `R ⊆ A × A` satisfying `IsEquivRel R` into a `Setoid A`. -/
def setoidOfEquivRel {A : Type u} {R : BinaryRel A} (hR : IsEquivRel R) : Setoid A :=
  ⟨fun a b ↦ (a, b) ∈ R, hR⟩

/-- Relatedness in `setoidOfEquivRel hR` is membership in `R`. -/
@[simp]
theorem setoidOfEquivRel_apply {A : Type u} {R : BinaryRel A} (hR : IsEquivRel R) (a b : A) :
    setoidOfEquivRel hR a b ↔ (a, b) ∈ R := by
  rfl

/-- Round-trip identity `relSet (setoidOfEquivRel hR) = R`. -/
@[simp]
theorem relSet_setoidOfEquivRel {A : Type u} {R : BinaryRel A} (hR : IsEquivRel R) :
    relSet (setoidOfEquivRel hR) = R := by
  rfl

/-- Round-trip identity `setoidOfEquivRel (relSet_isEquivRel s) = s`. -/
@[simp]
theorem setoidOfEquivRel_relSet {A : Type u} (s : Setoid A) :
    setoidOfEquivRel (relSet_isEquivRel s) = s := by
  exact Setoid.ext fun _ _ ↦ Iff.rfl

/-- Distinct setoids have distinct underlying subsets of `A × A`. -/
theorem relSet_injective (A : Type u) : Function.Injective (relSet (A := A)) := by
  intro s₁ s₂ h
  exact Setoid.ext fun a b ↦ by
    have hmem : (a, b) ∈ relSet s₁ ↔ (a, b) ∈ relSet s₂ := by rw [h]
    exact hmem

/-- Order comparison on `Setoid A` coincides with subset inclusion on `A × A`. -/
theorem relSet_subset_iff {A : Type u} {s₁ s₂ : Setoid A} :
    relSet s₁ ⊆ relSet s₂ ↔ s₁ ≤ s₂ := by
  exact ⟨fun h x y hab ↦ h (show (x, y) ∈ relSet s₁ from hab), fun h ⟨_, _⟩ hp ↦ h hp⟩

/-- The transitive closure `B⁺` of a binary relation `B ⊆ A × A` (Section 4, `main.tex:422-427`).
-/
def transClosureSet {A : Type u} (B : BinaryRel A) : BinaryRel A :=
  { p | Relation.TransGen (fun a b ↦ (a, b) ∈ B) p.1 p.2 }

/-- Membership in `transClosureSet B` is `Relation.TransGen` on `B`. -/
@[simp]
theorem mem_transClosureSet_iff {A : Type u} (B : BinaryRel A) (a b : A) :
    (a, b) ∈ transClosureSet B ↔ Relation.TransGen (fun x y ↦ (x, y) ∈ B) a b := by
  rfl

/-- Any binary relation is contained in its transitive closure. -/
theorem subset_transClosureSet {A : Type u} (B : BinaryRel A) :
    B ⊆ transClosureSet B := by
  intro ⟨a, b⟩ hp
  exact Relation.TransGen.single hp

/-- Transitive closure is monotone with respect to subset inclusion. -/
@[gcongr]
theorem transClosureSet_mono {A : Type u} {B₁ B₂ : BinaryRel A} (h : B₁ ⊆ B₂) :
    transClosureSet B₁ ⊆ transClosureSet B₂ := by
  intro ⟨a, b⟩ hp
  exact Relation.TransGen.mono (fun _ _ hab ↦ h hab) a b hp

/-- Transitive closure is transitive. -/
theorem transClosureSet_trans {A : Type u} {B : BinaryRel A} {a b c : A}
    (hab : (a, b) ∈ transClosureSet B) (hbc : (b, c) ∈ transClosureSet B) :
    (a, c) ∈ transClosureSet B := by
  exact Relation.TransGen.trans hab hbc

/-- Transitive closure is idempotent: `(B⁺)⁺ = B⁺`. -/
@[simp]
theorem transClosureSet_idem {A : Type u} (B : BinaryRel A) :
    transClosureSet (transClosureSet B) = transClosureSet B := by
  ext ⟨a, b⟩
  simp only [mem_transClosureSet_iff]
  exact ⟨fun h ↦ Relation.TransGen.trans_induction_on h (fun hab ↦ hab)
    (fun _ _ h₁ h₂ ↦ Relation.TransGen.trans h₁ h₂),
    fun h ↦ Relation.TransGen.single h⟩

end BinaryAndEquivalenceRelations

end Papers.arxiv_2507_11897
