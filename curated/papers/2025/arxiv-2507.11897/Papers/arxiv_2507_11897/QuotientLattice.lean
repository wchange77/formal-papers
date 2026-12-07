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
public import Mathlib.Order.Setoid.Basic
public import Mathlib.Order.Setoid.Partition
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.SetTheory.Cardinal.Order
public import Papers.arxiv_2507_11897.Appendix

import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.SetTheory.Cardinal.Basic

/-!
# Section 4: Quotient Sets, Canonicalized E-Graphs, and the Equivalence-Relation Lattice

Formalizes the quotient-set, e-graph canonicalization, equivalence-relation lattice, and
coarser-quotient propositions in Section 4 (`main.tex`,
lines 386–543) of *Towards Relational Contextual Equality Saturation* (`arXiv:2507.11897`).

## Main definitions

* `Papers.arxiv_2507_11897.quotientMap` and `classQuotientMap`: quotient projections onto
  `Quotient s` and `s.classes` (Section 4 Definition, `main.tex:397-401`).
* `Papers.arxiv_2507_11897.Term`, `ENode`, `canonicalizeNode`, `canonicalizeClass`, and
  `canonicalizedDatabase`: terms over function symbols `Sym`, e-nodes, and the canonicalized
  database `(R/∼)*` (Section 4 Example and discussion, `main.tex:403-420`).
* `Papers.arxiv_2507_11897.QuotientFactors`, `QuotientCoarser`, and `QuotientCardLe`:
  the three properties of Proposition `prop:coarser` (`main.tex:475-491`).

## Main results

* `Papers.arxiv_2507_11897.equivRel_lattice_proposition`: the equivalence relations on `A`
  form a lattice with `S ⊓ T = S ∩ T`, `S ⊔ T = (S ∪ T)⁺`, and `S ≤ T ↔ S ⊆ T`
  (Section 4 Proposition, `main.tex:422-427`).
* `Papers.arxiv_2507_11897.card_canonicalizeClass_le` and
  `canonicalizeNode_factor_of_le`: e-class cardinality shrinkage under canonicalization and
  factorization of canonicalization along coarser equivalences (`main.tex:412-420`, `512-534`).
* `Papers.arxiv_2507_11897.prop_coarser` and `prop_coarser_implications`: full proof of
  Proposition `prop:coarser` (`main.tex:475-491`) and Figure `fig:factors` (`main.tex:496-507`),
  including `1 ↔ 2 → 3` and a counterexample showing `3 ↛ 2`.
-/

public section

namespace Papers.arxiv_2507_11897

universe u v w

section QuotientSet

/-- The canonical quotient projection `π : A → A / ∼` sending each element to its equivalence
class (Section 4 Definition and Example, `main.tex:397-410`). -/
@[expose]
def quotientMap {A : Type u} (s : Setoid A) : A → Quotient s :=
  Quotient.mk s

/-- Two elements have the same image under `quotientMap s` iff they are equivalent under `s`
(Section 4 Definition, `main.tex:397-401`). -/
theorem quotientMap_eq_iff {A : Type u} (s : Setoid A) (a b : A) :
    quotientMap s a = quotientMap s b ↔ s a b :=
  Quotient.eq

/-- The quotient map `π : A → A / ∼` is surjective. -/
theorem quotientMap_surjective {A : Type u} (s : Setoid A) :
    Function.Surjective (quotientMap s) :=
  Quotient.mk_surjective

/-- The quotient projection sending each `a : A` to its equivalence class `{ x | s x a }`
viewed as an element of the set of equivalence classes `s.classes` (`main.tex:397-401`). -/
def classQuotientMap {A : Type u} (s : Setoid A) (a : A) : s.classes :=
  ⟨{ x | s x a }, Setoid.mem_classes s a⟩

/-- Membership in the equivalence class `classQuotientMap s b` is equivalence with `b`. -/
@[simp]
theorem mem_classQuotientMap_iff {A : Type u} (s : Setoid A) (a b : A) :
    a ∈ (classQuotientMap s b : Set A) ↔ s a b := by
  rfl

/-- Two elements map to the same equivalence class in `s.classes` iff they are related by `s`
(Section 4 Definition, `main.tex:397-401`). -/
theorem classQuotientMap_eq_iff {A : Type u} (s : Setoid A) (a b : A) :
    classQuotientMap s a = classQuotientMap s b ↔ s a b := by
  constructor
  · intro h
    have hmem : a ∈ (classQuotientMap s b : Set A) := by
      rw [← h]
      exact s.refl' a
    exact hmem
  · intro hab
    apply Subtype.ext
    ext x
    exact ⟨fun hx ↦ s.trans' hx hab, fun hx ↦ s.trans' hx (s.symm' hab)⟩

/-- The equivalence-class projection `classQuotientMap s : A → s.classes` is surjective. -/
theorem classQuotientMap_surjective {A : Type u} (s : Setoid A) :
    Function.Surjective (classQuotientMap s) := by
  rintro ⟨c, a, rfl⟩
  exact ⟨a, rfl⟩

/-- `classQuotientMap s` agrees with `Setoid.quotientEquivClasses s ∘ quotientMap s`. -/
theorem classQuotientMap_eq_quotientEquivClasses_comp {A : Type u} (s : Setoid A) (a : A) :
    classQuotientMap s a = Setoid.quotientEquivClasses s (quotientMap s a) := by
  apply Subtype.ext
  exact (Setoid.quotientEquivClasses_mk_eq s a).symm

end QuotientSet

section EGraphTermsAndCanonicalization

/-- First-order terms `f(a, b, ...)` over a type `Sym` of function symbols
(Section 4 Example, `main.tex:403-410`). Nullary constants correspond to `args = []`. -/
inductive Term (Sym : Type u) : Type u
  | app (f : Sym) (args : List (Term Sym)) : Term Sym

/-- An e-node consisting of a function symbol `sym : Sym` applied to a list of e-class identifiers
`args : List Id` (Section 4, `main.tex:414-420`). -/
@[ext]
structure ENode (Sym : Type u) (Id : Type v) where
  /-- The head function symbol of the e-node. -/
  sym : Sym
  /-- The e-class identifiers of the subterm arguments. -/
  args : List Id

/-- Maps e-class identifiers inside an `ENode` along a function `g : Id₁ → Id₂`. -/
@[expose, simps]
def ENode.map {Sym : Type u} {Id₁ : Type v} {Id₂ : Type w} (g : Id₁ → Id₂)
    (n : ENode Sym Id₁) : ENode Sym Id₂ where
  sym := n.sym
  args := n.args.map g

/-- Mapping an `ENode` by the identity function leaves it unchanged. -/
@[simp]
theorem ENode.map_id {Sym : Type u} {Id : Type v} (n : ENode Sym Id) :
    n.map id = n := by
  ext <;> simp

/-- Mapping an `ENode` respects function composition. -/
theorem ENode.map_comp {Sym : Type u} {Id₁ : Type v} {Id₂ : Type w} {Id₃ : Type*}
    (g : Id₂ → Id₃) (f : Id₁ → Id₂) (n : ENode Sym Id₁) :
    (n.map f).map g = n.map (g ∘ f) := by
  ext <;> simp

/-- Replaces each direct subterm reference of a term `f(a, b, ...)` with its e-class
`π(a), π(b), ...` under `s` (`main.tex:415-417`). -/
def canonicalizeNode {Sym : Type u} (s : Setoid (Term Sym)) : Term Sym → ENode Sym (Quotient s)
  | .app f args => ⟨f, args.map (quotientMap s)⟩

/-- Canonicalization of a single term `Term.app f args`. -/
@[simp]
theorem canonicalizeNode_app {Sym : Type u} (s : Setoid (Term Sym)) (f : Sym)
    (args : List (Term Sym)) :
    canonicalizeNode s (.app f args) = ⟨f, args.map (quotientMap s)⟩ := by
  rfl

/-- Terms with the same head symbol and pairwise `s`-equivalent direct subterms merge to the
same canonicalized e-node (`main.tex:418-420`). -/
theorem canonicalizeNode_eq_of_args_rel {Sym : Type u} (s : Setoid (Term Sym)) (f : Sym)
    {args₁ args₂ : List (Term Sym)} (h : List.Forall₂ (fun a b ↦ s a b) args₁ args₂) :
    canonicalizeNode s (.app f args₁) = canonicalizeNode s (.app f args₂) := by
  apply ENode.ext
  · rfl
  · simp only [canonicalizeNode_app]
    induction h with
    | nil => rfl
    | cons hab _ ih =>
      simp only [List.map_cons, List.cons.injEq]
      exact ⟨(quotientMap_eq_iff s _ _).mpr hab, ih⟩

/-- Canonicalizes an e-class `c ⊆ Term Sym` by replacing every term `f(a, b, ...)` in `c` with
`f(π(a), π(b), ...)` (`main.tex:415-417`). -/
def canonicalizeClass {Sym : Type u} (s : Setoid (Term Sym)) (c : Set (Term Sym)) :
    Set (ENode Sym (Quotient s)) :=
  canonicalizeNode s '' c

/-- The canonicalized database `(R/∼)*` associated to an equivalence relation `s` on `Term Sym`
(Section 4, `main.tex:414-420`): the image of `s.classes` under `canonicalizeClass s`. -/
def canonicalizedDatabase {Sym : Type u} (s : Setoid (Term Sym)) :
    Set (Set (ENode Sym (Quotient s))) :=
  canonicalizeClass s '' s.classes

/-- Canonicalizing an e-class never increases its cardinality (`main.tex:418-420`). -/
theorem card_canonicalizeClass_le {Sym : Type u} (s : Setoid (Term Sym)) (c : Set (Term Sym)) :
    Cardinal.mk (canonicalizeClass s c) ≤ Cardinal.mk c := by
  let f : c → canonicalizeClass s c := fun x ↦ ⟨canonicalizeNode s x.1, x.1, x.2, rfl⟩
  have hf : Function.Surjective f := by
    rintro ⟨y, t, ht, rfl⟩
    exact ⟨⟨t, ht⟩, rfl⟩
  exact Cardinal.mk_le_of_surjective hf

/-- For a finite e-class `c`, canonicalization never increases its finite cardinality
(`main.tex:418-420`). -/
theorem natCard_canonicalizeClass_le {Sym : Type u} (s : Setoid (Term Sym)) (c : Set (Term Sym))
    [Finite c] :
    Nat.card (canonicalizeClass s c) ≤ Nat.card c := by
  let f : c → canonicalizeClass s c := fun x ↦ ⟨canonicalizeNode s x.1, x.1, x.2, rfl⟩
  have hf : Function.Surjective f := by
    rintro ⟨y, t, ht, rfl⟩
    exact ⟨⟨t, ht⟩, rfl⟩
  exact Nat.card_le_card_of_surjective f hf

/-- Applying the factoring map `Setoid.map_of_le h : R/s₁ → R/s₂` to a finer canonicalized
e-node recovers the coarser canonicalized e-node (`main.tex:512-529`). -/
theorem canonicalizeNode_factor_of_le {Sym : Type u} {s₁ s₂ : Setoid (Term Sym)} (h : s₁ ≤ s₂)
    (t : Term Sym) :
    (canonicalizeNode s₁ t).map (Setoid.map_of_le h) = canonicalizeNode s₂ t := by
  cases t with
  | app f args =>
    ext
    · rfl
    · simp only [ENode.map_args, canonicalizeNode_app, List.map_map]
      rfl

/-- Applying the factoring map `Setoid.map_of_le h` elementwise to a canonicalized e-class under
`s₁` yields the canonicalized e-class under the coarser relation `s₂` (`main.tex:512-529`). -/
theorem canonicalizeClass_map_of_le {Sym : Type u} {s₁ s₂ : Setoid (Term Sym)} (h : s₁ ≤ s₂)
    (c : Set (Term Sym)) :
    ENode.map (Setoid.map_of_le h) '' canonicalizeClass s₁ c = canonicalizeClass s₂ c := by
  ext n
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨t, ht, (canonicalizeNode_factor_of_le h t).symm⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨canonicalizeNode s₁ t, ⟨t, ht, rfl⟩, canonicalizeNode_factor_of_le h t⟩

/-- Non-degenerate witness of strict e-class shrinkage under canonicalization (`main.tex:418-420`):
when `a ≠ b` satisfy `a ∼ b` and `f(a) ∼ f(b)`, the uncanonicalized e-class `{f(a), f(b)}` has
cardinality `2` while its canonicalized e-class has cardinality `1`. -/
theorem exists_strict_canonicalizeClass_shrinkage :
    ∃ (s : Setoid (Term (Fin 3))) (c : Set (Term (Fin 3))) (_ : Finite c),
      c ∈ s.classes ∧
      Nat.card (canonicalizeClass s c) = 1 ∧
      Nat.card c = 2 := by
  classical
  let a : Term (Fin 3) := .app 1 []
  let b : Term (Fin 3) := .app 2 []
  let fa : Term (Fin 3) := .app 0 [a]
  let fb : Term (Fin 3) := .app 0 [b]
  let norm : Term (Fin 3) → Term (Fin 3) := fun t ↦
    if t = b then a else if t = fb then fa else t
  let s : Setoid (Term (Fin 3)) := Setoid.ker norm
  have hab : a ≠ b := fun h ↦ by
    injection h with h0
    exact absurd h0 (by decide)
  have hfafb : fa ≠ fb := by
    intro h
    have : a = b := by injection h with _ hlist; injection hlist
    exact hab this
  have hnorm_a : norm a = a := by
    simp only [norm, hab, ↓reduceIte]
    have h1 : a ≠ fb := fun h ↦ by injection h with h0; exact absurd h0 (by decide)
    simp only [h1, ↓reduceIte]
  have hnorm_b : norm b = a := by simp only [norm, ↓reduceIte]
  have hnorm_fa : norm fa = fa := by
    have h1 : fa ≠ b := fun h ↦ by injection h with h0; exact absurd h0 (by decide)
    simp only [norm, h1, hfafb, ↓reduceIte]
  have hnorm_fb : norm fb = fa := by
    have h1 : fb ≠ b := fun h ↦ by injection h with h0; exact absurd h0 (by decide)
    simp only [norm, h1, ↓reduceIte]
  have hs_ab : s a b := by
    change norm a = norm b
    rw [hnorm_a, hnorm_b]
  have hclass : { x : Term (Fin 3) | s x fa } = {fa, fb} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hx
      change norm x = norm fa at hx
      rw [hnorm_fa] at hx
      by_cases hxb : x = b
      · rw [hxb, hnorm_b] at hx
        exact absurd hx (fun h ↦ by injection h with h0; exact absurd h0 (by decide))
      · by_cases hxfb : x = fb
        · exact Or.inr hxfb
        · simp only [norm, hxb, hxfb, ↓reduceIte] at hx
          exact Or.inl hx
    · rintro (rfl | rfl)
      · exact s.refl' fa
      · change norm fb = norm fa
        rw [hnorm_fb, hnorm_fa]
  have hcanon : canonicalizeClass s {fa, fb} = {canonicalizeNode s fa} := by
    have hnode : canonicalizeNode s fa = canonicalizeNode s fb :=
      canonicalizeNode_eq_of_args_rel s 0 (List.Forall₂.cons hs_ab List.Forall₂.nil)
    ext n
    simp only [canonicalizeClass, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨t, rfl | rfl, rfl⟩
      · rfl
      · exact hnode.symm
    · rintro rfl
      exact ⟨fa, Or.inl rfl, rfl⟩
  have hpair_equiv : (({fa, fb} : Set (Term (Fin 3))) : Type) ≃ Bool :=
    { toFun := fun x ↦ if x.1 = fa then true else false
      invFun := fun v ↦ if v then ⟨fa, Or.inl rfl⟩ else ⟨fb, Or.inr rfl⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        rcases hx with rfl | rfl
        · simp
        · simp [hfafb.symm]
      right_inv := fun v ↦ by
        cases v
        · simp [hfafb.symm]
        · simp }
  have hfin : Finite ({fa, fb} : Set (Term (Fin 3))) := Finite.of_equiv Bool hpair_equiv.symm
  refine ⟨s, {fa, fb}, hfin, ⟨fa, hclass.symm⟩, ?_, ?_⟩
  · rw [hcanon]
    exact Nat.card_unique
  · rw [Nat.card_congr hpair_equiv, Nat.card_eq_fintype_card, Fintype.card_bool]

end EGraphTermsAndCanonicalization

section EquivRelLattice

/-- In the lattice `Setoid A`, relatedness under the join `S ⊔ T` coincides with the transitive
closure `(S ∪ T)⁺` (Section 4 Proposition, `main.tex:422-427`). -/
theorem equivRel_sup_iff_transGen {A : Type u} (S T : Setoid A) (x y : A) :
    (S ⊔ T) x y ↔ Relation.TransGen (fun a b ↦ S a b ∨ T a b) x y := by
  let r : A → A → Prop := fun a b ↦ S a b ∨ T a b
  have _ : Std.Refl r := ⟨fun a ↦ Or.inl (S.refl' a)⟩
  have _ : Std.Symm r :=
    ⟨fun _ _ h ↦ h.elim (fun hS ↦ Or.inl (S.symm' hS)) (fun hT ↦ Or.inr (T.symm' hT))⟩
  have hsup : (S ⊔ T) x y ↔ Relation.EqvGen r x y := by
    rw [Setoid.sup_eq_eqvGen]
    rfl
  rw [hsup, Relation.EqvGen.eqvGen_eq_reflTransGen, Relation.reflTransGen_eq_transGen]

/-- In subset-of-product form, the meet `S ⊓ T` of equivalence relations is the intersection
`S ∩ T` (Section 4 Proposition, `main.tex:424`). -/
theorem equivRel_relSet_inf {A : Type u} (S T : Setoid A) :
    relSet (S ⊓ T) = relSet S ∩ relSet T := by
  ext ⟨a, b⟩
  simp only [mem_relSet_iff, Set.mem_inter_iff]
  exact Setoid.inf_iff_and

/-- In subset-of-product form, the join `S ⊔ T` of equivalence relations is the transitive
closure `(S ∪ T)⁺` (Section 4 Proposition, `main.tex:424-425`). -/
theorem equivRel_relSet_sup {A : Type u} (S T : Setoid A) :
    relSet (S ⊔ T) = transClosureSet (relSet S ∪ relSet T) := by
  ext ⟨x, y⟩
  simp only [mem_relSet_iff, mem_transClosureSet_iff, Set.mem_union]
  exact equivRel_sup_iff_transGen S T x y

/-- Section 4 Proposition (`main.tex:422-427`): the equivalence relations on `A` form a lattice
(Mathlib's `Setoid.completeLattice`, hence `Lattice (Setoid A)`) where for all `S, T : Setoid A`:
* `S ⊓ T` has relation set `relSet S ∩ relSet T`,
* `S ⊔ T` has relation set `transClosureSet (relSet S ∪ relSet T)`, and
* `S ≤ T ↔ relSet S ⊆ relSet T`. -/
theorem equivRel_lattice_proposition (A : Type u) :
    ∀ S T : Setoid A,
      relSet (S ⊓ T) = relSet S ∩ relSet T ∧
      relSet (S ⊔ T) = transClosureSet (relSet S ∪ relSet T) ∧
      (S ≤ T ↔ relSet S ⊆ relSet T) :=
  fun S T ↦ ⟨equivRel_relSet_inf S T, equivRel_relSet_sup S T, relSet_subset_iff.symm⟩

/-- Non-degenerate witness on `Fin 3` showing that two nontrivial incomparable equivalence
relations `S, T` can have `S ⊓ T = ⊥`, `S ⊔ T = ⊤`, and `relSet S ∪ relSet T ⊂ relSet (S ⊔ T)`
strictly, confirming that transitive closure `(S ∪ T)⁺` is strictly needed in the join. -/
theorem exists_equivRel_sup_strict_transGen :
    ∃ S T : Setoid (Fin 3),
      S ≠ ⊥ ∧ T ≠ ⊥ ∧ S ≠ ⊤ ∧ T ≠ ⊤ ∧
      ¬ S ≤ T ∧ ¬ T ≤ S ∧
      S ⊓ T = ⊥ ∧ S ⊔ T = ⊤ ∧
      (relSet S ∪ relSet T) ⊂ relSet (S ⊔ T) := by
  let f : Fin 3 → Bool := fun i ↦ i == 2
  let g : Fin 3 → Bool := fun i ↦ i == 0
  let S : Setoid (Fin 3) := Setoid.ker f
  let T : Setoid (Fin 3) := Setoid.ker g
  have hS01 : S 0 1 := by simp only [S, Setoid.ker_def, f]; decide
  have hT12 : T 1 2 := by simp only [T, Setoid.ker_def, g]; decide
  have hnotS02 : ¬ S 0 2 := by simp only [S, Setoid.ker_def, f]; decide
  have hnotT02 : ¬ T 0 2 := by simp only [T, Setoid.ker_def, g]; decide
  have hnotS12 : ¬ S 1 2 := by simp only [S, Setoid.ker_def, f]; decide
  have hnotT01 : ¬ T 0 1 := by simp only [T, Setoid.ker_def, g]; decide
  have hSneBot : S ≠ ⊥ := by
    intro h
    have h01 : (⊥ : Setoid (Fin 3)) 0 1 := h ▸ hS01
    have : (0 : Fin 3) = 1 := h01
    exact absurd this (by decide)
  have hTneBot : T ≠ ⊥ := by
    intro h
    have h12 : (⊥ : Setoid (Fin 3)) 1 2 := h ▸ hT12
    have : (1 : Fin 3) = 2 := h12
    exact absurd this (by decide)
  have hSneTop : S ≠ ⊤ := fun h ↦ hnotS02 (h ▸ trivial)
  have hTneTop : T ≠ ⊤ := fun h ↦ hnotT02 (h ▸ trivial)
  have hnotST : ¬ S ≤ T := fun h ↦ hnotT01 (h hS01)
  have hnotTS : ¬ T ≤ S := fun h ↦ hnotS12 (h hT12)
  have hinf : S ⊓ T = ⊥ := by
    ext x y
    change (f x = f y ∧ g x = g y) ↔ x = y
    fin_cases x <;> fin_cases y <;> decide
  have hsup : S ⊔ T = ⊤ := by
    rw [Setoid.eq_top_iff]
    intro x y
    refine (equivRel_sup_iff_transGen S T x y).mpr ?_
    have h02 : Relation.TransGen (fun a b ↦ S a b ∨ T a b) 0 2 :=
      .trans (.single (Or.inl hS01)) (.single (Or.inr hT12))
    have h20 : Relation.TransGen (fun a b ↦ S a b ∨ T a b) 2 0 :=
      .trans (.single (Or.inr (T.symm' hT12))) (.single (Or.inl (S.symm' hS01)))
    fin_cases x <;> fin_cases y
    · exact .single (Or.inl (S.refl' 0))
    · exact .single (Or.inl hS01)
    · exact h02
    · exact .single (Or.inl (S.symm' hS01))
    · exact .single (Or.inl (S.refl' 1))
    · exact .single (Or.inr hT12)
    · exact h20
    · exact .single (Or.inr (T.symm' hT12))
    · exact .single (Or.inl (S.refl' 2))
  refine ⟨S, T, hSneBot, hTneBot, hSneTop, hTneTop, hnotST, hnotTS, hinf, hsup, ?_⟩
  rw [Set.ssubset_iff_subset_ne]
  refine ⟨?_, ?_⟩
  · rw [equivRel_relSet_sup]
    exact subset_transClosureSet _
  · intro heq
    have hmem : ((0 : Fin 3), (2 : Fin 3)) ∈ relSet (S ⊔ T) := by
      rw [mem_relSet_iff, hsup]
      trivial
    rw [← heq, Set.mem_union, mem_relSet_iff, mem_relSet_iff] at hmem
    exact hmem.elim hnotS02 hnotT02

end EquivRelLattice

section CoarserQuotient

/-- Item (1) of Proposition `prop:coarser` (`main.tex:480-483`, Figure `fig:factors`):
the quotient map `π₂ : A → A / ∼₂` factors through `π₁ : A → A / ∼₁` via some map
`q : A / ∼₁ → A / ∼₂` satisfying `π₂ = q ∘ π₁`. -/
def QuotientFactors {A : Type u} (s₁ s₂ : Setoid A) : Prop :=
  ∃ q : Quotient s₁ → Quotient s₂, quotientMap s₂ = q ∘ quotientMap s₁

/-- Item (2) of Proposition `prop:coarser` (`main.tex:484-487`):
every equivalence class `c ∈ A / ∼₂` is the union of a nonempty family `C ⊆ A / ∼₁` of
equivalence classes of `∼₁`. -/
def QuotientCoarser {A : Type u} (s₁ s₂ : Setoid A) : Prop :=
  ∀ c ∈ s₂.classes, ∃ C : Set (Set A), C.Nonempty ∧ C ⊆ s₁.classes ∧ c = ⋃₀ C

/-- Item (3) of Proposition `prop:coarser` (`main.tex:488-489`):
`A / ∼₂` has at most as many equivalence classes as `A / ∼₁`, stated in full cardinal
generality as `Cardinal.mk (Quotient s₂) ≤ Cardinal.mk (Quotient s₁)`. -/
def QuotientCardLe {A : Type u} (s₁ s₂ : Setoid A) : Prop :=
  Cardinal.mk (Quotient s₂) ≤ Cardinal.mk (Quotient s₁)

/-- Characterization of `QuotientCardLe` as the cardinal inequality on quotients. -/
theorem quotientCardLe_iff {A : Type u} (s₁ s₂ : Setoid A) :
    QuotientCardLe s₁ s₂ ↔ Cardinal.mk (Quotient s₂) ≤ Cardinal.mk (Quotient s₁) := by
  rfl

/-- Characterization of `QuotientFactors` as quotient-map factorization. -/
theorem quotientFactors_iff {A : Type u} (s₁ s₂ : Setoid A) :
    QuotientFactors s₁ s₂ ↔
      ∃ q : Quotient s₁ → Quotient s₂, quotientMap s₂ = q ∘ quotientMap s₁ := by
  rfl

/-- Characterization of `QuotientCoarser` as union-of-classes coarseness. -/
theorem quotientCoarser_iff {A : Type u} (s₁ s₂ : Setoid A) :
    QuotientCoarser s₁ s₂ ↔
      ∀ c ∈ s₂.classes, ∃ C : Set (Set A), C.Nonempty ∧ C ⊆ s₁.classes ∧ c = ⋃₀ C := by
  rfl

/-- The canonical factoring map `q : A / ∼₁ → A / ∼₂` induced by `s₁ ≤ s₂`
(Proposition `prop:coarser` (1), Figure `fig:factors`, `main.tex:480-507`). -/
@[expose]
def quotientFactorMap {A : Type u} {s₁ s₂ : Setoid A} (h : s₁ ≤ s₂) :
    Quotient s₁ → Quotient s₂ :=
  Setoid.map_of_le h

/-- Action of `quotientFactorMap h` on quotient representatives. -/
@[simp]
theorem quotientFactorMap_mk {A : Type u} {s₁ s₂ : Setoid A} (h : s₁ ≤ s₂) (a : A) :
    quotientFactorMap h (quotientMap s₁ a) = quotientMap s₂ a :=
  rfl

/-- Commutative triangle of Figure `fig:factors` (`main.tex:496-507`): `π₂ = q ∘ π₁`. -/
theorem quotientFactorMap_comp_mk {A : Type u} {s₁ s₂ : Setoid A} (h : s₁ ≤ s₂) :
    quotientMap s₂ = quotientFactorMap h ∘ quotientMap s₁ :=
  rfl

/-- Uniqueness of the factoring map `q : A / ∼₁ → A / ∼₂` in Figure `fig:factors`. -/
theorem quotientFactorMap_unique {A : Type u} {s₁ s₂ : Setoid A} (h : s₁ ≤ s₂)
    {q : Quotient s₁ → Quotient s₂} (hq : quotientMap s₂ = q ∘ quotientMap s₁) :
    q = quotientFactorMap h := by
  funext x
  induction x using Quotient.ind with
  | _ a =>
    exact (congrFun hq a).symm

/-- The factoring map `quotientFactorMap h : A / ∼₁ → A / ∼₂` is surjective. -/
theorem quotientFactorMap_surjective {A : Type u} {s₁ s₂ : Setoid A} (h : s₁ ≤ s₂) :
    Function.Surjective (quotientFactorMap h) := by
  intro y
  induction y using Quotient.ind with
  | _ a =>
    exact ⟨quotientMap s₁ a, rfl⟩

/-- `QuotientFactors s₁ s₂` holds if and only if `s₁ ≤ s₂`. -/
theorem quotientFactors_iff_le {A : Type u} (s₁ s₂ : Setoid A) :
    QuotientFactors s₁ s₂ ↔ s₁ ≤ s₂ := by
  constructor
  · rintro ⟨q, hq⟩ a b hab
    have hmk : quotientMap s₁ a = quotientMap s₁ b := (quotientMap_eq_iff s₁ a b).mpr hab
    have hmk2 : quotientMap s₂ a = quotientMap s₂ b := by
      calc quotientMap s₂ a = q (quotientMap s₁ a) := congrFun hq a
        _ = q (quotientMap s₁ b) := congrArg q hmk
        _ = quotientMap s₂ b := (congrFun hq b).symm
    exact (quotientMap_eq_iff s₂ a b).mp hmk2
  · intro h
    exact ⟨quotientFactorMap h, quotientFactorMap_comp_mk h⟩

/-- `QuotientCoarser s₁ s₂` holds if and only if `s₁ ≤ s₂`. -/
theorem quotientCoarser_iff_le {A : Type u} (s₁ s₂ : Setoid A) :
    QuotientCoarser s₁ s₂ ↔ s₁ ≤ s₂ := by
  constructor
  · intro hcoarser a b hab
    obtain ⟨C, -, hCsub, hc⟩ := hcoarser { x | s₂ x a } (Setoid.mem_classes s₂ a)
    have ha : a ∈ ⋃₀ C := hc ▸ s₂.refl' a
    obtain ⟨d, hdC, had⟩ := Set.mem_sUnion.mp ha
    obtain ⟨z, rfl⟩ := hCsub hdC
    have hbz : s₁ b z := s₁.trans' (s₁.symm' hab) had
    have hb : b ∈ ⋃₀ C := Set.mem_sUnion.mpr ⟨{ x | s₁ x z }, hdC, hbz⟩
    have hba : b ∈ { x | s₂ x a } := hc.symm ▸ hb
    exact s₂.symm' hba
  · intro hle c hc
    obtain ⟨a, rfl⟩ := hc
    let C : Set (Set A) := { d ∈ s₁.classes | d ⊆ { x | s₂ x a } }
    have hself_sub : { x | s₁ x a } ⊆ { x | s₂ x a } := fun _ hx ↦ hle hx
    refine ⟨C, ⟨{ x | s₁ x a }, Setoid.mem_classes s₁ a, hself_sub⟩, fun _ hd ↦ hd.1, ?_⟩
    ext y
    constructor
    · intro hy
      refine Set.mem_sUnion.mpr ⟨{ x | s₁ x y }, ?_, s₁.refl' y⟩
      exact ⟨Setoid.mem_classes s₁ y, fun _ hxy ↦ s₂.trans' (hle hxy) hy⟩
    · intro hy
      obtain ⟨d, hdC, hyd⟩ := Set.mem_sUnion.mp hy
      exact hdC.2 hyd

/-- Exact equivalence `1 ↔ 2` of Proposition `prop:coarser` (`main.tex:478`):
quotient-map factorization holds if and only if every `∼₂`-class is a nonempty union of
`∼₁`-classes. -/
theorem quotientFactors_iff_quotientCoarser {A : Type u} (s₁ s₂ : Setoid A) :
    QuotientFactors s₁ s₂ ↔ QuotientCoarser s₁ s₂ :=
  (quotientFactors_iff_le s₁ s₂).trans (quotientCoarser_iff_le s₁ s₂).symm

/-- `QuotientCardLe s₁ s₂` is equivalent to the cardinal inequality on sets of equivalence
classes `Cardinal.mk s₂.classes ≤ Cardinal.mk s₁.classes`. -/
theorem quotientCardLe_iff_classes_card_le {A : Type u} (s₁ s₂ : Setoid A) :
    QuotientCardLe s₁ s₂ ↔ Cardinal.mk s₂.classes ≤ Cardinal.mk s₁.classes := by
  unfold QuotientCardLe
  rw [Cardinal.mk_congr (Setoid.quotientEquivClasses s₁),
    Cardinal.mk_congr (Setoid.quotientEquivClasses s₂)]

/-- If `s₁ ≤ s₂`, then `Cardinal.mk (Quotient s₂) ≤ Cardinal.mk (Quotient s₁)`. -/
theorem quotientCardLe_of_le {A : Type u} {s₁ s₂ : Setoid A} (h : s₁ ≤ s₂) :
    QuotientCardLe s₁ s₂ :=
  Cardinal.mk_le_of_surjective (quotientFactorMap_surjective h)

/-- Implication `2 → 3` of Proposition `prop:coarser` (`main.tex:478`):
coarseness implies at most as many equivalence classes. -/
theorem quotientCardLe_of_quotientCoarser {A : Type u} {s₁ s₂ : Setoid A}
    (h : QuotientCoarser s₁ s₂) :
    QuotientCardLe s₁ s₂ :=
  quotientCardLe_of_le ((quotientCoarser_iff_le s₁ s₂).mp h)

/-- Finite-type specialization of item (3) of Proposition `prop:coarser` (`main.tex:488-489`):
for finite `A` and `s₁ ≤ s₂`, `Nat.card (Quotient s₂) ≤ Nat.card (Quotient s₁)`. -/
theorem natCard_quotient_le_of_le {A : Type u} [Finite A] {s₁ s₂ : Setoid A} (h : s₁ ≤ s₂) :
    Nat.card (Quotient s₂) ≤ Nat.card (Quotient s₁) := by
  have _ : Finite (Quotient s₁) := Finite.of_surjective _ (quotientMap_surjective s₁)
  exact Nat.card_le_card_of_surjective (quotientFactorMap h) (quotientFactorMap_surjective h)

/-- Proposition `prop:coarser` (`main.tex:475-491`): if `s₁ ≤ s₂` are equivalence relations on
`A`, then:
1. `π₂ : A → A / ∼₂` factors through `π₁ : A → A / ∼₁` via `q : A / ∼₁ → A / ∼₂`;
2. every equivalence class of `∼₂` is a nonempty union of equivalence classes of `∼₁`;
3. `|A / ∼₂| ≤ |A / ∼₁|`. -/
theorem prop_coarser {A : Type u} (s₁ s₂ : Setoid A) (h : s₁ ≤ s₂) :
    QuotientFactors s₁ s₂ ∧ QuotientCoarser s₁ s₂ ∧ QuotientCardLe s₁ s₂ :=
  ⟨(quotientFactors_iff_le s₁ s₂).mpr h,
    (quotientCoarser_iff_le s₁ s₂).mpr h,
    quotientCardLe_of_le h⟩

/-- The full implication structure `(1 ↔ 2) ∧ (2 → 3)` noted in Proposition `prop:coarser`
(`main.tex:478`), holding unconditionally for any two equivalence relations `s₁, s₂` on `A`. -/
theorem prop_coarser_implications {A : Type u} (s₁ s₂ : Setoid A) :
    (QuotientFactors s₁ s₂ ↔ QuotientCoarser s₁ s₂) ∧
    (QuotientCoarser s₁ s₂ → QuotientCardLe s₁ s₂) :=
  ⟨quotientFactors_iff_quotientCoarser s₁ s₂, quotientCardLe_of_quotientCoarser⟩

/-- Sharpness witness for Proposition `prop:coarser` (`main.tex:478`): item (3) does not imply
item (2) (nor item (1)). On `Fin 3`, equating `0 ∼₁ 1` versus `1 ∼₂ 2` yields two equivalence
relations with the same quotient cardinality `2`, yet `¬ QuotientCoarser s₁ s₂` and
`¬ QuotientFactors s₁ s₂`. -/
theorem exists_quotientCardLe_not_quotientCoarser :
    ∃ s₁ s₂ : Setoid (Fin 3),
      QuotientCardLe s₁ s₂ ∧ ¬ QuotientCoarser s₁ s₂ ∧ ¬ QuotientFactors s₁ s₂ := by
  let f : Fin 3 → Bool := fun i ↦ i == 2
  let g : Fin 3 → Bool := fun i ↦ i == 0
  let s₁ : Setoid (Fin 3) := Setoid.ker f
  let s₂ : Setoid (Fin 3) := Setoid.ker g
  have hf_surj : Function.Surjective f := fun b ↦ by
    cases b
    · exact ⟨0, rfl⟩
    · exact ⟨2, rfl⟩
  have hg_surj : Function.Surjective g := fun b ↦ by
    cases b
    · exact ⟨1, rfl⟩
    · exact ⟨0, rfl⟩
  have hcard : QuotientCardLe s₁ s₂ := by
    unfold QuotientCardLe
    rw [Cardinal.mk_congr (Setoid.quotientKerEquivOfSurjective f hf_surj),
      Cardinal.mk_congr (Setoid.quotientKerEquivOfSurjective g hg_surj)]
  have hnotle : ¬ s₁ ≤ s₂ := by
    intro h
    have h01 : s₁ 0 1 := by simp only [s₁, Setoid.ker_def, f]; decide
    have h01' : s₂ 0 1 := h h01
    have hne : g 0 ≠ g 1 := by decide
    exact hne h01'
  exact ⟨s₁, s₂, hcard, mt (quotientCoarser_iff_le s₁ s₂).mp hnotle,
    mt (quotientFactors_iff_le s₁ s₂).mp hnotle⟩

/-- Non-degenerate witness for Proposition `prop:coarser` on `Fin 4` with strictly ordered
nontrivial equivalence relations `⊥ < s₁ < s₂ < ⊤`, where the quotient cardinality drops
strictly from `3` to `2`. -/
theorem exists_strict_coarser_witness :
    ∃ s₁ s₂ : Setoid (Fin 4),
      ⊥ < s₁ ∧ s₁ < s₂ ∧ s₂ < ⊤ ∧
      QuotientFactors s₁ s₂ ∧ QuotientCoarser s₁ s₂ ∧ QuotientCardLe s₁ s₂ ∧
      Nat.card (Quotient s₂) = 2 ∧ Nat.card (Quotient s₁) = 3 := by
  let f₁ : Fin 4 → Fin 3 := fun i ↦
    match i with
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => 0
    | ⟨2, _⟩ => 1
    | ⟨3, _⟩ => 2
  let f₂ : Fin 4 → Fin 2 := fun i ↦
    match i with
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => 0
    | ⟨2, _⟩ => 1
    | ⟨3, _⟩ => 1
  let s₁ : Setoid (Fin 4) := Setoid.ker f₁
  let s₂ : Setoid (Fin 4) := Setoid.ker f₂
  have hf₁_surj : Function.Surjective f₁ := fun k ↦ by
    fin_cases k
    · exact ⟨0, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
  have hf₂_surj : Function.Surjective f₂ := fun k ↦ by
    fin_cases k
    · exact ⟨0, rfl⟩
    · exact ⟨2, rfl⟩
  have hle : s₁ ≤ s₂ := by
    intro x y hxy
    simp only [s₁, s₂, Setoid.ker_def, f₁, f₂] at hxy ⊢
    fin_cases x <;> fin_cases y <;> revert hxy <;> decide
  have hbot_lt : (⊥ : Setoid (Fin 4)) < s₁ := by
    refine lt_of_le_of_ne bot_le ?_
    intro h
    have h01 : s₁ 0 1 := rfl
    have h01' : (⊥ : Setoid (Fin 4)) 0 1 := h ▸ h01
    have : (0 : Fin 4) = 1 := h01'
    exact absurd this (by decide)
  have hs₁_lt_s₂ : s₁ < s₂ := by
    refine lt_of_le_of_ne hle ?_
    intro h
    have h23 : s₂ 2 3 := rfl
    have h23' : s₁ 2 3 := h ▸ h23
    have hne : f₁ 2 ≠ f₁ 3 := by decide
    exact hne h23'
  have hs₂_lt_top : s₂ < (⊤ : Setoid (Fin 4)) := by
    refine lt_of_le_of_ne le_top ?_
    intro h
    have h02 : (⊤ : Setoid (Fin 4)) 0 2 := trivial
    have h02' : s₂ 0 2 := h ▸ h02
    have hne : f₂ 0 ≠ f₂ 2 := by decide
    exact hne h02'
  have hcard₁ : Nat.card (Quotient s₁) = 3 := by
    rw [Nat.card_congr (Setoid.quotientKerEquivOfSurjective f₁ hf₁_surj), Nat.card_eq_fintype_card,
      Fintype.card_fin]
  have hcard₂ : Nat.card (Quotient s₂) = 2 := by
    rw [Nat.card_congr (Setoid.quotientKerEquivOfSurjective f₂ hf₂_surj), Nat.card_eq_fintype_card,
      Fintype.card_fin]
  have hcoarser := prop_coarser s₁ s₂ hle
  exact ⟨s₁, s₂, hbot_lt, hs₁_lt_s₂, hs₂_lt_top, hcoarser.1, hcoarser.2.1, hcoarser.2.2,
    hcard₂, hcard₁⟩

end CoarserQuotient

end Papers.arxiv_2507_11897
