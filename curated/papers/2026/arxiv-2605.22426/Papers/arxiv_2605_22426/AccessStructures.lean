module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vivien Bammert, Annalisa Cimatti, Orestis
   Alpos, Giuliano Losa, Christian Cachin, "Monotone Erasure Codes", arXiv:2605.22426 (v1),
   https://arxiv.org/abs/2605.22426v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Antichain
public import Mathlib.Order.Minimal

/-!
# Access Structures and Monotone Erasure Codes

This module formalizes Sections 2 and 3 of Vivien Bammert, Annalisa Cimatti, Orestis Alpos,
Giuliano Losa, and Christian Cachin, *"Monotone Erasure Codes"*, `arXiv:2605.22426v1`, under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_22426.IsAccessStructure`,
  `Papers.arxiv_2605_22426.SatisfiesAccessStructure`,
  `Papers.arxiv_2605_22426.IsNontrivialAccessStructure`: minimal access structures as
  `⊆`-antichains, upward-closed satisfaction, minimal-set recovery, and nontriviality.
* `Papers.arxiv_2605_22426.evalThreshold`, `Papers.arxiv_2605_22426.AccessTree`,
  `Papers.arxiv_2605_22426.AccessTree.IsValid`, `Papers.arxiv_2605_22426.AccessTree.Satisfies`,
  `Papers.arxiv_2605_22426.AccessTree.IsPartitioned`,
  `Papers.arxiv_2605_22426.AccessTree.toAccessStructure`: threshold operators, rooted labeled
  access trees, partitioned trees, induced access structures, and DNF expressibility.
* `Papers.arxiv_2605_22426.MonotoneErasureCode`, `Papers.arxiv_2605_22426.restrictFragments`,
  `Papers.arxiv_2605_22426.codeOverhead`: monotone erasure codes, fragment restriction,
  sufficiency, completeness, and storage overhead.
* `Papers.arxiv_2605_22426.etaChunks`, `Papers.arxiv_2605_22426.basicAndOrCode`,
  `Papers.arxiv_2605_22426.basicAndOrCode_isComplete`, `Papers.arxiv_2605_22426.example1Tree`:
  recursive AND/OR bit-chunk code, completeness proof, and five-node worked evaluation.

## Source correspondence

* Section 2, Definition 1:
  `IsAccessStructure`, `SatisfiesAccessStructure`, `IsNontrivialAccessStructure`, `evalThreshold`,
  `AccessTree`, `AccessTree.IsPartitioned`, `AccessTree.toAccessStructure`,
  `exists_isValid_accessTree_eq`.
* Section 3.1, Definition 2 and Definition 3 (`Overhead`): `MonotoneErasureCode`,
  `restrictFragments`, `MonotoneErasureCode.IsSufficientFor`,
  `MonotoneErasureCode.IsInsufficientFor`, `MonotoneErasureCode.IsSufficient`,
  `MonotoneErasureCode.IsComplete`, `codeOverhead`.
* Section 3.2 and Figure 1: `AccessTree.IsAndOr`,
  `AccessTree.andDivisor`, `etaChunks`, `basicAndOrCode`, `basicAndOrCode_isComplete`,
  `Example1Node`, `example1Tree`, `example1AccessSets`, `example1File`, `example1Chunks_fig1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_22426

/-! ### Section 2: Access structures -/

/-- An access structure on `P` is a `⊆`-antichain of subsets of `P`; each member is a minimal
access set. -/
@[expose]
def IsAccessStructure {P : Type*} (𝒜 : Set (Set P)) : Prop :=
  IsAntichain (· ⊆ ·) 𝒜

theorem isAccessStructure_def {P : Type*} (𝒜 : Set (Set P)) :
    IsAccessStructure 𝒜 = IsAntichain (· ⊆ ·) 𝒜 := rfl

@[simp, grind =]
theorem isAccessStructure_iff {P : Type*} {𝒜 : Set (Set P)} :
    IsAccessStructure 𝒜 ↔ IsAntichain (· ⊆ ·) 𝒜 := Iff.rfl

/-- No access set in an access structure is strictly contained in another. -/
theorem IsAccessStructure.eq_of_subset {P : Type*} {𝒜 : Set (Set P)} (h𝒜 : IsAccessStructure 𝒜)
    {A₁ A₂ : Set P} (h₁ : A₁ ∈ 𝒜) (h₂ : A₂ ∈ 𝒜) (hsub : A₁ ⊆ A₂) : A₁ = A₂ :=
  IsAntichain.eq h𝒜 h₁ h₂ hsub

/-- The empty family of subsets is trivially an access structure. -/
theorem isAccessStructure_empty {P : Type*} : IsAccessStructure (∅ : Set (Set P)) :=
  IsAntichain.empty

/-- Every singleton family `{A}` is an access structure. -/
theorem isAccessStructure_singleton {P : Type*} (A : Set P) :
    IsAccessStructure ({A} : Set (Set P)) := IsAntichain.singleton

/-- Upward-closed satisfaction of `𝒜` by `S ⊆ P`: `S` contains at least one access set `A ∈ 𝒜`. -/
@[expose]
def SatisfiesAccessStructure {P : Type*} (𝒜 : Set (Set P)) (S : Set P) : Prop :=
  ∃ A ∈ 𝒜, A ⊆ S

theorem satisfiesAccessStructure_def {P : Type*} (𝒜 : Set (Set P)) (S : Set P) :
    SatisfiesAccessStructure 𝒜 S = (∃ A ∈ 𝒜, A ⊆ S) := rfl

@[simp, grind =]
theorem satisfiesAccessStructure_iff {P : Type*} {𝒜 : Set (Set P)} {S : Set P} :
    SatisfiesAccessStructure 𝒜 S ↔ ∃ A ∈ 𝒜, A ⊆ S := Iff.rfl

/-- Every member of `𝒜` satisfies `𝒜`. -/
theorem SatisfiesAccessStructure.of_mem {P : Type*} {𝒜 : Set (Set P)} {A : Set P} (hA : A ∈ 𝒜) :
    SatisfiesAccessStructure 𝒜 A := ⟨A, hA, Set.Subset.rfl⟩

/-- Satisfaction of an access structure is monotone with respect to set inclusion. -/
theorem SatisfiesAccessStructure.mono {P : Type*} {𝒜 : Set (Set P)} {S₁ S₂ : Set P}
    (h : S₁ ⊆ S₂) : SatisfiesAccessStructure 𝒜 S₁ → SatisfiesAccessStructure 𝒜 S₂ :=
  fun ⟨A, hA, hAS₁⟩ ↦ ⟨A, hA, hAS₁.trans h⟩

/-- Minimal sets satisfying `SatisfiesAccessStructure 𝒜` coincide with `⊆`-minimal elements of
`𝒜`. -/
theorem minimal_satisfiesAccessStructure_iff {P : Type*} {𝒜 : Set (Set P)} {A : Set P} :
    Minimal (SatisfiesAccessStructure 𝒜) A ↔ Minimal (· ∈ 𝒜) A :=
  minimal_iff_minimal_of_imp_of_forall (fun _ ↦ SatisfiesAccessStructure.of_mem)
    (fun _ ⟨B, hB, hBA⟩ ↦ ⟨B, hBA, hB⟩)

/-- For an access structure `𝒜`, `A` is minimal for `SatisfiesAccessStructure 𝒜` iff `A ∈ 𝒜`. -/
theorem IsAccessStructure.minimal_satisfiesAccessStructure_iff {P : Type*} {𝒜 : Set (Set P)}
    (h𝒜 : IsAccessStructure 𝒜) {A : Set P} :
    Minimal (SatisfiesAccessStructure 𝒜) A ↔ A ∈ 𝒜 :=
  Iff.trans Papers.arxiv_2605_22426.minimal_satisfiesAccessStructure_iff
    (IsAntichain.minimal_mem_iff h𝒜)

/-- Every access structure equals the set of `⊆`-minimal subsets satisfying it. -/
theorem IsAccessStructure.setOf_minimal_satisfiesAccessStructure {P : Type*} {𝒜 : Set (Set P)}
    (h𝒜 : IsAccessStructure 𝒜) :
    {A : Set P | Minimal (SatisfiesAccessStructure 𝒜) A} = 𝒜 :=
  Set.ext fun _ ↦ h𝒜.minimal_satisfiesAccessStructure_iff

/-- A nontrivial access structure is a nonempty access structure not containing `∅`. -/
@[expose]
def IsNontrivialAccessStructure {P : Type*} (𝒜 : Set (Set P)) : Prop :=
  IsAccessStructure 𝒜 ∧ 𝒜.Nonempty ∧ ∅ ∉ 𝒜

theorem isNontrivialAccessStructure_def {P : Type*} (𝒜 : Set (Set P)) :
    IsNontrivialAccessStructure 𝒜 = (IsAccessStructure 𝒜 ∧ 𝒜.Nonempty ∧ ∅ ∉ 𝒜) := rfl

@[simp, grind =]
theorem isNontrivialAccessStructure_iff {P : Type*} {𝒜 : Set (Set P)} :
    IsNontrivialAccessStructure 𝒜 ↔ IsAccessStructure 𝒜 ∧ 𝒜.Nonempty ∧ ∅ ∉ 𝒜 := Iff.rfl

/-- Underlying access-structure property of a nontrivial access structure. -/
theorem IsNontrivialAccessStructure.isAccessStructure {P : Type*} {𝒜 : Set (Set P)}
    (h𝒜 : IsNontrivialAccessStructure 𝒜) : IsAccessStructure 𝒜 := h𝒜.1

/-- Nonemptiness of a nontrivial access structure. -/
theorem IsNontrivialAccessStructure.nonempty {P : Type*} {𝒜 : Set (Set P)}
    (h𝒜 : IsNontrivialAccessStructure 𝒜) : 𝒜.Nonempty := h𝒜.2.1

/-- Exclusion of `∅` from a nontrivial access structure. -/
theorem IsNontrivialAccessStructure.empty_notMem {P : Type*} {𝒜 : Set (Set P)}
    (h𝒜 : IsNontrivialAccessStructure 𝒜) : ∅ ∉ 𝒜 := h𝒜.2.2

/-- Every access set in a nontrivial access structure is nonempty. -/
theorem IsNontrivialAccessStructure.nonempty_of_mem {P : Type*} {𝒜 : Set (Set P)}
    (h𝒜 : IsNontrivialAccessStructure 𝒜) {A : Set P} (hA : A ∈ 𝒜) : A.Nonempty :=
  Set.nonempty_iff_ne_empty.mpr fun h0 ↦ h𝒜.empty_notMem (h0 ▸ hA)

/-! ### Threshold operators, monotone Boolean formulas, and access trees -/

/-- The `k`-out-of-`m` Boolean threshold operator `Θ_k^m`, returning `true` when at least `k`
entries of `vals` equal `true`. -/
@[expose]
def evalThreshold (k : ℕ) (vals : List Bool) : Bool :=
  decide (k ≤ vals.count true)

@[simp]
theorem evalThreshold_eq_true_iff {k : ℕ} {vals : List Bool} :
    evalThreshold k vals = true ↔ k ≤ vals.count true := decide_eq_true_iff

@[simp]
theorem evalThreshold_zero (vals : List Bool) : evalThreshold 0 vals = true := by
  simp [evalThreshold]

/-- The `m`-out-of-`m` threshold operator coincides with Boolean conjunction (`AND`). -/
@[simp]
theorem evalThreshold_length (vals : List Bool) :
    evalThreshold vals.length vals = vals.all id := by
  rw [Bool.eq_iff_iff, evalThreshold_eq_true_iff, List.all_eq_true]
  induction vals with
  | nil => simp
  | cons b bs ih =>
    cases b
    · have hcnt : (false :: bs).count true = bs.count true :=
        List.count_cons_of_ne Bool.false_ne_true
      have hle : bs.count true ≤ bs.length := List.count_le_length
      rw [List.length_cons, hcnt]
      simp only [List.mem_cons, id_eq, forall_eq_or_imp, Bool.false_eq_true, false_and, iff_false]
      omega
    · rw [List.length_cons, List.count_cons_self, Nat.add_le_add_iff_right, ih]
      simp

/-- The `1`-out-of-`m` threshold operator coincides with Boolean disjunction (`OR`). -/
@[simp]
theorem evalThreshold_one (vals : List Bool) :
    evalThreshold 1 vals = vals.any id := by
  rw [Bool.eq_iff_iff, evalThreshold_eq_true_iff, List.any_eq_true]
  induction vals with
  | nil => simp
  | cons b bs ih =>
    cases b
    · have hcnt : (false :: bs).count true = bs.count true :=
        List.count_cons_of_ne Bool.false_ne_true
      rw [hcnt, ih]
      simp
    · simp

/-- A rooted labeled access tree representing a monotone Boolean formula over node atoms `P`. -/
inductive AccessTree (P : Type*) : Type _
  /-- Leaf vertex labeled with a single node identifier. -/
  | leaf (node : P) : AccessTree P
  /-- Internal threshold gate labeled with threshold `1 ≤ threshold ≤ children.length`. -/
  | gate (threshold : ℕ) (children : List (AccessTree P)) : AccessTree P

/-- Structural induction principle on `AccessTree`. -/
theorem AccessTree.induct {P : Type*} {motive : AccessTree P → Prop}
    (leaf : ∀ p, motive (.leaf p))
    (gate : ∀ t ts, (∀ T ∈ ts, motive T) → motive (.gate t ts)) :
    ∀ T, motive T
  | .leaf p => leaf p
  | .gate t ts => gate t ts (inductList ts)
where
  inductList : ∀ ts : List (AccessTree P), ∀ T ∈ ts, motive T
    | [], _, h => nomatch h
    | T₀ :: ts, T, h =>
      (List.mem_cons.mp h).elim (fun hEq ↦ hEq ▸ AccessTree.induct leaf gate T₀) (inductList ts T)

/-- Well-formedness of an access tree: every internal gate has `1 ≤ t ≤ children.length` and valid
children. -/
@[expose]
def AccessTree.IsValid {P : Type*} : AccessTree P → Prop
  | .leaf _ => True
  | .gate t ts => 1 ≤ t ∧ t ≤ ts.length ∧ isValidList ts
where
  /-- Pointwise validity predicate across a child subtree list. -/
  isValidList : List (AccessTree P) → Prop
    | [] => True
    | T :: ts => T.IsValid ∧ isValidList ts

@[simp]
theorem AccessTree.isValid_leaf {P : Type*} (p : P) : (AccessTree.leaf p).IsValid := trivial

@[simp]
theorem AccessTree.isValid_gate {P : Type*} (t : ℕ) (ts : List (AccessTree P)) :
    (AccessTree.gate t ts).IsValid ↔ 1 ≤ t ∧ t ≤ ts.length ∧ ∀ T ∈ ts, T.IsValid := by
  suffices AccessTree.IsValid.isValidList ts ↔ ∀ T ∈ ts, T.IsValid by simp [IsValid, this]
  induction ts with
  | nil => simp [IsValid.isValidList]
  | cons T ts ih => simp [IsValid.isValidList, ih]

/-- Every valid internal gate has a nonempty list of children. -/
theorem AccessTree.ne_nil_of_isValid_gate {P : Type*} {t : ℕ} {ts : List (AccessTree P)}
    (h : (AccessTree.gate t ts).IsValid) : ts ≠ [] := by
  rintro rfl; simp only [isValid_gate, List.length_nil] at h; omega

/-- Computable evaluation of an access tree on a Boolean node indicator `χ : P → Bool`. -/
@[expose]
def AccessTree.evalIndicator {P : Type*} : AccessTree P → (P → Bool) → Bool
  | .leaf p, χ => χ p
  | .gate t ts, χ => evalThreshold t (evalList ts χ)
where
  /-- Evaluates `evalIndicator` across a list of child subtrees. -/
  evalList : List (AccessTree P) → (P → Bool) → List Bool
    | [], _ => []
    | T :: ts, χ => T.evalIndicator χ :: evalList ts χ

@[simp]
theorem AccessTree.evalIndicator_leaf {P : Type*} (p : P) (χ : P → Bool) :
    (AccessTree.leaf p).evalIndicator χ = χ p := rfl

@[simp]
theorem AccessTree.evalIndicator_gate {P : Type*} (t : ℕ) (ts : List (AccessTree P))
    (χ : P → Bool) :
    (AccessTree.gate t ts).evalIndicator χ =
      evalThreshold t (ts.map fun T ↦ T.evalIndicator χ) := by
  suffices AccessTree.evalIndicator.evalList ts χ = ts.map fun T ↦ T.evalIndicator χ by
    rw [evalIndicator, this]
  induction ts with
  | nil => rfl
  | cons T ts ih => simp [evalIndicator.evalList, ih]

/-- Satisfaction of an access tree `T` by `S ⊆ P`, evaluating `T` on the indicator of `S`. -/
noncomputable def AccessTree.Satisfies {P : Type*} (T : AccessTree P) (S : Set P) : Prop :=
  T.evalIndicator (fun p ↦ @decide (p ∈ S) (Classical.propDecidable _)) = true

/-- Compatibility between `AccessTree.Satisfies` and computable `evalIndicator` under decidable
membership. -/
theorem AccessTree.satisfies_iff_evalIndicator {P : Type*} (T : AccessTree P) (S : Set P)
    [DecidablePred (· ∈ S)] :
    T.Satisfies S ↔ T.evalIndicator (fun p ↦ decide (p ∈ S)) = true := by
  have hχ : (fun p ↦ @decide (p ∈ S) (Classical.propDecidable _)) = fun p ↦ decide (p ∈ S) := by
    funext p; exact Subsingleton.elim (Classical.propDecidable (p ∈ S)) _ ▸ rfl
  rw [Satisfies, hχ]

@[simp]
theorem AccessTree.satisfies_leaf {P : Type*} (p : P) (S : Set P) :
    (AccessTree.leaf p).Satisfies S ↔ p ∈ S := by simp [AccessTree.Satisfies]

private lemma card_filter_fin_succ {n : ℕ} (Q : Fin (n + 1) → Prop) [DecidablePred Q] :
    (Finset.univ.filter Q).card =
      (if Q 0 then 1 else 0) + (Finset.univ.filter fun j : Fin n ↦ Q j.succ).card := by
  let S₁ : Finset (Fin (n + 1)) :=
    (Finset.univ.filter fun j : Fin n ↦ Q j.succ).map ⟨Fin.succ, Fin.succ_injective n⟩
  by_cases h0 : Q 0
  · have hEq : Finset.univ.filter Q = insert 0 S₁ := by
      ext x; refine Fin.cases ?_ ?_ x
      · simp [h0, S₁]
      · intro j; simp [S₁]
    have hNotMem : (0 : Fin (n + 1)) ∉ S₁ := by simp [S₁]
    rw [hEq, Finset.card_insert_of_notMem hNotMem]; simp [h0, S₁, Nat.add_comm]
  · have hEq : Finset.univ.filter Q = S₁ := by
      ext x; refine Fin.cases ?_ ?_ x
      · simp [h0, S₁]
      · intro j; simp [S₁]
    rw [hEq]; simp [h0, S₁]

private lemma count_true_map_eq_card_filter {α : Type*} (l : List α) (q : α → Bool) :
    (l.map q).count true = (Finset.univ.filter fun i : Fin l.length ↦ q l[i] = true).card := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [List.map_cons, List.count_cons, ih]
    symm
    change (Finset.univ.filter fun i : Fin (as.length + 1) ↦ q (a :: as)[i] = true).card = _
    rw [card_filter_fin_succ]
    cases hqa : q a <;> simp [hqa, Nat.add_comm]

@[simp]
theorem AccessTree.satisfies_gate {P : Type*} (t : ℕ) (ts : List (AccessTree P)) (S : Set P) :
    (AccessTree.gate t ts).Satisfies S ↔
      ∃ J : Finset (Fin ts.length), J.card = t ∧ ∀ i ∈ J, ts[i].Satisfies S := by
  classical
  let q : AccessTree P → Bool := fun T ↦
    T.evalIndicator (fun p ↦ @decide (p ∈ S) (Classical.propDecidable _))
  rw [Satisfies, evalIndicator_gate, evalThreshold_eq_true_iff, count_true_map_eq_card_filter]
  refine ⟨fun hle ↦ ?_, fun ⟨J, hJc, hJ⟩ ↦ ?_⟩
  · rcases Finset.exists_subset_card_eq hle with ⟨J, hJM, hJc⟩
    exact ⟨J, hJc, fun i hi ↦ (Finset.mem_filter.mp (hJM hi)).2⟩
  · rw [← hJc]
    exact Finset.card_le_card fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJ i hi⟩

/-- A threshold-`1` (`OR`) gate is satisfied by `S` iff some child subtree is satisfied by `S`. -/
theorem AccessTree.satisfies_gate_one {P : Type*} (ts : List (AccessTree P)) (S : Set P) :
    (AccessTree.gate 1 ts).Satisfies S ↔ ∃ T ∈ ts, T.Satisfies S := by
  rw [satisfies_gate]
  refine ⟨fun ⟨J, hJc, hJ⟩ ↦ ?_, fun ⟨T, hT, hTS⟩ ↦ ?_⟩
  · rcases Finset.card_eq_one.mp hJc with ⟨i, rfl⟩
    exact ⟨ts[i], List.getElem_mem _, hJ i (Finset.mem_singleton_self i)⟩
  · rcases List.mem_iff_getElem.mp hT with ⟨n, hn, rfl⟩
    exact ⟨{⟨n, hn⟩}, Finset.card_singleton _, fun i hi ↦ Finset.mem_singleton.mp hi ▸ hTS⟩

/-- A full-threshold (`AND`) gate is satisfied by `S` iff all children are satisfied by `S`. -/
theorem AccessTree.satisfies_gate_length {P : Type*} (ts : List (AccessTree P)) (S : Set P) :
    (AccessTree.gate ts.length ts).Satisfies S ↔ ∀ T ∈ ts, T.Satisfies S := by
  rw [satisfies_gate]
  refine ⟨fun ⟨J, hJc, hJ⟩ T hT ↦ ?_, fun hAll ↦ ⟨Finset.univ, by simp, fun i _ ↦
    hAll ts[i] (List.getElem_mem _)⟩⟩
  have hJuniv := Finset.eq_univ_of_card J (hJc.trans (Fintype.card_fin ts.length).symm)
  rcases List.mem_iff_getElem.mp hT with ⟨n, hn, rfl⟩
  exact hJ ⟨n, hn⟩ (hJuniv ▸ Finset.mem_univ _)

/-- Access-tree satisfaction is monotone with respect to set inclusion. -/
theorem AccessTree.Satisfies.mono {P : Type*} {T : AccessTree P} {S₁ S₂ : Set P} (h : S₁ ⊆ S₂) :
    T.Satisfies S₁ → T.Satisfies S₂ := by
  induction T using AccessTree.induct with
  | leaf _ =>
    simp only [satisfies_leaf]
    exact fun hp ↦ h hp
  | gate t ts ih =>
    rw [satisfies_gate, satisfies_gate]
    exact fun ⟨J, hJc, hJ⟩ ↦ ⟨J, hJc, fun i hi ↦ ih ts[i] (List.getElem_mem _) (hJ i hi)⟩

/-- No valid access tree is satisfied by the empty node set. -/
theorem AccessTree.not_satisfies_empty_of_isValid {P : Type*} {T : AccessTree P}
    (hT : T.IsValid) : ¬ T.Satisfies ∅ := by
  induction T using AccessTree.induct with
  | leaf _ => simp
  | gate t ts ih =>
    rw [isValid_gate] at hT; rcases hT with ⟨ht1, _, hValid⟩
    rw [satisfies_gate]; rintro ⟨J, hJc, hJ⟩
    rcases Finset.card_pos.mp (by omega : 0 < J.card) with ⟨i, hi⟩
    exact ih ts[i] (List.getElem_mem _) (hValid ts[i] (List.getElem_mem _)) (hJ i hi)

/-- Every valid access tree is satisfied by the full node set `Set.univ`. -/
theorem AccessTree.satisfies_univ_of_isValid {P : Type*} {T : AccessTree P}
    (hT : T.IsValid) : T.Satisfies Set.univ := by
  induction T using AccessTree.induct with
  | leaf _ => simp
  | gate t ts ih =>
    rw [isValid_gate] at hT; rcases hT with ⟨_, htle, hValid⟩
    rw [satisfies_gate]
    rcases Finset.exists_subset_card_eq (by simpa using htle :
      t ≤ (Finset.univ : Finset (Fin ts.length)).card) with ⟨J, _, hJc⟩
    exact ⟨J, hJc, fun i _ ↦ ih ts[i] (List.getElem_mem _) (hValid ts[i] (List.getElem_mem _))⟩

/-- Left-to-right list of leaf node labels appearing in an access tree `T`. -/
@[expose]
def AccessTree.leaves {P : Type*} : AccessTree P → List P
  | .leaf p => [p]
  | .gate _ ts => leavesList ts
where
  /-- Concatenates leaf lists across a list of child subtrees. -/
  leavesList : List (AccessTree P) → List P
    | [] => []
    | T :: ts => T.leaves ++ leavesList ts

@[simp]
theorem AccessTree.leaves_leaf {P : Type*} (p : P) : (AccessTree.leaf p).leaves = [p] := rfl

@[simp]
theorem AccessTree.leaves_gate {P : Type*} (t : ℕ) (ts : List (AccessTree P)) :
    (AccessTree.gate t ts).leaves = ts.flatMap AccessTree.leaves := by
  change AccessTree.leaves.leavesList ts = ts.flatMap AccessTree.leaves
  induction ts with
  | nil => rfl
  | cons T ts ih => simp [AccessTree.leaves.leavesList, ih]

/-- Satisfaction of `T` by `S` depends only on the nodes of `S` appearing in `T.leaves`. -/
theorem AccessTree.satisfies_inter_leaves {P : Type*} (T : AccessTree P) (S : Set P) :
    T.Satisfies (S ∩ {p | p ∈ T.leaves}) ↔ T.Satisfies S := by
  refine ⟨AccessTree.Satisfies.mono Set.inter_subset_left, ?_⟩
  induction T using AccessTree.induct with
  | leaf _ => simp
  | gate t ts ih =>
    rw [satisfies_gate, satisfies_gate]
    rintro ⟨J, hJc, hJ⟩
    refine ⟨J, hJc, fun i hi ↦ ?_⟩
    have hsub : S ∩ {p | p ∈ ts[i].leaves} ⊆ S ∩ {p | p ∈ (AccessTree.gate t ts).leaves} :=
      fun p ⟨hpS, hpL⟩ ↦ ⟨hpS, by
        rw [leaves_gate]; exact List.mem_flatMap.mpr ⟨ts[i], List.getElem_mem _, hpL⟩⟩
    exact AccessTree.Satisfies.mono hsub ((ih ts[i] (List.getElem_mem _)) (hJ i hi))

/-- An access tree is partitioned when each node identifier appears at most once among its
leaves. -/
@[expose]
def AccessTree.IsPartitioned {P : Type*} (T : AccessTree P) : Prop :=
  T.leaves.Nodup

theorem AccessTree.isPartitioned_def {P : Type*} (T : AccessTree P) :
    T.IsPartitioned = T.leaves.Nodup := rfl

@[simp, grind =]
theorem AccessTree.isPartitioned_iff {P : Type*} {T : AccessTree P} :
    T.IsPartitioned ↔ T.leaves.Nodup := Iff.rfl

/-- Every single-leaf access tree is partitioned. -/
theorem AccessTree.isPartitioned_leaf {P : Type*} (p : P) : (AccessTree.leaf p).IsPartitioned :=
  List.nodup_singleton p

/-- Every child subtree of a partitioned gate tree is itself partitioned. -/
theorem AccessTree.IsPartitioned.of_mem_children {P : Type*} {t : ℕ} {ts : List (AccessTree P)}
    (h : (AccessTree.gate t ts).IsPartitioned) {T : AccessTree P} (hT : T ∈ ts) :
    T.IsPartitioned := by
  rw [isPartitioned_iff, leaves_gate] at h
  induction ts with
  | nil => cases hT
  | cons T₀ ts ih =>
    rw [List.flatMap_cons, List.nodup_append] at h
    exact (List.mem_cons.mp hT).elim (fun hEq ↦ hEq ▸ h.1) (ih h.2.1)

/-- Distinct child subtrees of a partitioned gate tree have disjoint leaf node sets. -/
theorem AccessTree.IsPartitioned.disjoint_leaves_of_ne {P : Type*} {t : ℕ}
    {ts : List (AccessTree P)} (h : (AccessTree.gate t ts).IsPartitioned)
    {i j : Fin ts.length} (hij : i ≠ j) :
    Disjoint {p | p ∈ ts[i].leaves} {p | p ∈ ts[j].leaves} := by
  rw [isPartitioned_iff, leaves_gate] at h
  wlog hlt : (i : ℕ) < (j : ℕ) generalizing i j
  · exact (this hij.symm (Nat.lt_of_le_of_ne (Nat.not_lt.mp hlt)
      (Fin.val_ne_of_ne hij.symm))).symm
  rw [Set.disjoint_left]; intro p hpi hpj
  have hsplit : ts = ts.take (i + 1) ++ ts.drop (i + 1) := (List.take_append_drop (i + 1) ts).symm
  rw [hsplit, List.flatMap_append, List.nodup_append] at h
  have hi_len : (i : ℕ) < (ts.take (i + 1)).length := by simp
  have hj_len : (j : ℕ) - (i + 1) < (ts.drop (i + 1)).length := by simp; omega
  have hLeft : p ∈ (ts.take (i + 1)).flatMap AccessTree.leaves :=
    List.mem_flatMap.mpr ⟨ts[i], (List.getElem_take (xs := ts) (i := i.1) (j := i + 1) ▸
      List.getElem_mem hi_len), hpi⟩
  have hgetR : (ts.drop (i + 1))[(j : ℕ) - (i + 1)]'hj_len = ts[j] := by
    rw [List.getElem_drop]; congr 1; omega
  have hRight : p ∈ (ts.drop (i + 1)).flatMap AccessTree.leaves :=
    List.mem_flatMap.mpr ⟨ts[j], hgetR ▸ List.getElem_mem hj_len, hpj⟩
  exact h.2.2 p hLeft p hRight rfl

/-- The minimal access structure induced by `T`, consisting of all `⊆`-minimal subsets satisfying
`T`. -/
@[expose]
def AccessTree.toAccessStructure {P : Type*} (T : AccessTree P) : Set (Set P) :=
  {A : Set P | Minimal T.Satisfies A}

@[simp]
theorem AccessTree.mem_toAccessStructure {P : Type*} {T : AccessTree P} {A : Set P} :
    A ∈ T.toAccessStructure ↔ Minimal T.Satisfies A := Iff.rfl

@[simp]
theorem AccessTree.toAccessStructure_leaf {P : Type*} (p : P) :
    (AccessTree.leaf p).toAccessStructure = {{p}} := by
  ext A
  have hpred : (AccessTree.leaf p).Satisfies = ({p} ⊆ ·) := by funext S; simp
  rw [mem_toAccessStructure, hpred, minimal_ge_iff, Set.mem_singleton_iff]

/-- Every minimal access set of `T` is supported on `T.leaves`. -/
theorem AccessTree.subset_leaves_of_mem_toAccessStructure {P : Type*} {T : AccessTree P}
    {A : Set P} (hA : A ∈ T.toAccessStructure) : A ⊆ {p | p ∈ T.leaves} := by
  have hEq := hA.eq_of_le ((T.satisfies_inter_leaves A).mpr hA.prop) Set.inter_subset_left
  exact hEq ▸ Set.inter_subset_right

/-- For every access tree `T`, `T.toAccessStructure` is an access structure (`⊆`-antichain). -/
theorem AccessTree.isAccessStructure_toAccessStructure {P : Type*} (T : AccessTree P) :
    IsAccessStructure T.toAccessStructure :=
  fun _ hA _ hB hne hsub ↦ hne (hsub.antisymm (hB.2 hA.prop hsub))

/-- Over a finite node set, `S` satisfies `T` iff `S` contains a set in `T.toAccessStructure`. -/
theorem AccessTree.satisfies_iff_exists_mem_toAccessStructure {P : Type*} [Finite P]
    (T : AccessTree P) (S : Set P) :
    T.Satisfies S ↔ SatisfiesAccessStructure T.toAccessStructure S := by
  refine ⟨fun hS ↦ ?_, fun ⟨A, hA, hAS⟩ ↦ AccessTree.Satisfies.mono hAS hA.prop⟩
  have : WellFoundedLT (Set P) := Finite.to_wellFoundedLT
  rcases exists_minimal_le_of_wellFoundedLT T.Satisfies S hS with ⟨A, hAS, hMin⟩
  exact ⟨A, hMin, hAS⟩

/-- Over a finite node set, every valid access tree induces a nontrivial access structure. -/
theorem AccessTree.isNontrivialAccessStructure_toAccessStructure {P : Type*} [Finite P]
    {T : AccessTree P} (hT : T.IsValid) : IsNontrivialAccessStructure T.toAccessStructure := by
  refine ⟨T.isAccessStructure_toAccessStructure, ?_, fun hE ↦
    T.not_satisfies_empty_of_isValid hT hE.prop⟩
  rcases (T.satisfies_iff_exists_mem_toAccessStructure Set.univ).mp
    (T.satisfies_univ_of_isValid hT) with ⟨A, hA, _⟩
  exact ⟨A, hA⟩

/-- Predicate asserting that every internal gate of `T` is a nonempty `OR` (`t = 1`) or `AND`
(`t = children.length`) gate. -/
@[expose]
def AccessTree.IsAndOr {P : Type*} : AccessTree P → Prop
  | .leaf _ => True
  | .gate t ts => 1 ≤ ts.length ∧ (t = 1 ∨ t = ts.length) ∧ isAndOrList ts
where
  /-- Pointwise `IsAndOr` predicate across a child subtree list. -/
  isAndOrList : List (AccessTree P) → Prop
    | [] => True
    | T :: ts => T.IsAndOr ∧ isAndOrList ts

@[simp]
theorem AccessTree.isAndOr_leaf {P : Type*} (p : P) : (AccessTree.leaf p).IsAndOr := trivial

@[simp]
theorem AccessTree.isAndOr_gate {P : Type*} (t : ℕ) (ts : List (AccessTree P)) :
    (AccessTree.gate t ts).IsAndOr ↔
      1 ≤ ts.length ∧ (t = 1 ∨ t = ts.length) ∧ ∀ T ∈ ts, T.IsAndOr := by
  suffices AccessTree.IsAndOr.isAndOrList ts ↔ ∀ T ∈ ts, T.IsAndOr by simp [IsAndOr, this]
  induction ts with
  | nil => simp [IsAndOr.isAndOrList]
  | cons T ts ih => simp [IsAndOr.isAndOrList, ih]

/-- Every AND/OR access tree is a valid threshold access tree. -/
theorem AccessTree.IsAndOr.isValid {P : Type*} {T : AccessTree P} (h : T.IsAndOr) : T.IsValid := by
  induction T using AccessTree.induct with
  | leaf _ => trivial
  | gate t ts ih =>
    rw [isAndOr_gate] at h; rw [isValid_gate]
    rcases h with ⟨hlen, rfl | rfl, hch⟩
    · exact ⟨le_rfl, hlen, fun T hT ↦ ih T hT (hch T hT)⟩
    · exact ⟨hlen, le_rfl, fun T hT ↦ ih T hT (hch T hT)⟩

/-- Every nontrivial access structure over a finite node type is represented by an explicit DNF
AND/OR access tree. -/
theorem exists_isAndOr_accessTree_eq {P : Type*} [Finite P] {𝒜 : Set (Set P)}
    (h𝒜 : IsNontrivialAccessStructure 𝒜) :
    ∃ T : AccessTree P, T.IsAndOr ∧ T.toAccessStructure = 𝒜 := by
  classical
  have := Fintype.ofFinite P
  let conjTree : Set P → AccessTree P := fun A ↦
    let ps := A.toFinset.toList
    AccessTree.gate ps.length (ps.map AccessTree.leaf)
  let as : List (Set P) := 𝒜.toFinset.toList
  let dnfTree : AccessTree P := AccessTree.gate 1 (as.map conjTree)
  have hAndOr : dnfTree.IsAndOr := by
    rw [AccessTree.isAndOr_gate]
    refine ⟨?_, Or.inl rfl, fun T hT ↦ ?_⟩
    · rcases h𝒜.nonempty with ⟨A, hA⟩
      simpa [as] using List.length_pos_of_mem (Finset.mem_toList.mpr (Set.mem_toFinset.mpr hA))
    · rcases List.mem_map.mp hT with ⟨A, hAas, rfl⟩
      rcases h𝒜.nonempty_of_mem (Set.mem_toFinset.mp (Finset.mem_toList.mp hAas)) with ⟨p, hp⟩
      rw [AccessTree.isAndOr_gate]
      refine ⟨?_, Or.inr (by simp), fun L hL ↦ ?_⟩
      · simpa using List.length_pos_of_mem (Finset.mem_toList.mpr (Set.mem_toFinset.mpr hp))
      · rcases List.mem_map.mp hL with ⟨_, _, rfl⟩; trivial
  have hSat : dnfTree.Satisfies = SatisfiesAccessStructure 𝒜 := by
    funext S; apply propext
    rw [AccessTree.satisfies_gate_one, SatisfiesAccessStructure]
    simp only [List.mem_map, exists_exists_and_eq_and]
    refine exists_congr fun A ↦ and_congr (by simp [as]) ?_
    have hlen : (A.toFinset.toList.map AccessTree.leaf).length = A.toFinset.toList.length :=
      List.length_map _
    dsimp [conjTree]; rw [← hlen, AccessTree.satisfies_gate_length]
    simp [Set.subset_def]
  refine ⟨dnfTree, hAndOr, ?_⟩
  rw [AccessTree.toAccessStructure, hSat]
  exact h𝒜.isAccessStructure.setOf_minimal_satisfiesAccessStructure

/-- Every nontrivial access structure over a finite node type is represented by a valid access
tree. -/
theorem exists_isValid_accessTree_eq {P : Type*} [Finite P] {𝒜 : Set (Set P)}
    (h𝒜 : IsNontrivialAccessStructure 𝒜) :
    ∃ T : AccessTree P, T.IsValid ∧ T.toAccessStructure = 𝒜 :=
  let ⟨T, hAO, hEq⟩ := exists_isAndOr_accessTree_eq h𝒜
  ⟨T, hAO.isValid, hEq⟩

/-! ### Section 3.1: Monotone erasure codes and overhead -/

/-- A monotone erasure code over nodes `P`, files `File`, and per-node fragment alphabets `Frag`
(with `none` modeling the empty symbol `⊥`). -/
structure MonotoneErasureCode (P : Type*) (File : Type*) (Frag : P → Type*) where
  /-- Distributes a file into an optional fragment for each node in `P`. -/
  encode : File → ∀ p : P, Option (Frag p)
  /-- Attempts to reconstruct a file from an observed vector of optional node fragments. -/
  decode : (∀ p : P, Option (Frag p)) → Option File

/-- Restriction `g_B` of a fragment vector `g` to `B ⊆ P`, keeping `g p` on `B` and `none` outside
`B`. -/
@[expose]
noncomputable def restrictFragments {P : Type*} {Frag : P → Type*}
    (g : ∀ p : P, Option (Frag p)) (B : Set P) (p : P) : Option (Frag p) :=
  @ite _ (p ∈ B) (Classical.propDecidable _) (g p) none

@[simp]
theorem restrictFragments_of_mem {P : Type*} {Frag : P → Type*}
    (g : ∀ p : P, Option (Frag p)) {B : Set P} {p : P} (hp : p ∈ B) :
    restrictFragments g B p = g p := by simp [restrictFragments, hp]

@[simp]
theorem restrictFragments_of_not_mem {P : Type*} {Frag : P → Type*}
    (g : ∀ p : P, Option (Frag p)) {B : Set P} {p : P} (hp : p ∉ B) :
    restrictFragments g B p = none := by simp [restrictFragments, hp]

@[simp]
theorem restrictFragments_univ {P : Type*} {Frag : P → Type*} (g : ∀ p : P, Option (Frag p)) :
    restrictFragments g Set.univ = g := by funext p; simp

@[simp]
theorem restrictFragments_empty {P : Type*} {Frag : P → Type*} (g : ∀ p : P, Option (Frag p)) :
    restrictFragments g ∅ = fun _ ↦ none := by funext p; simp

@[simp]
theorem restrictFragments_inter {P : Type*} {Frag : P → Type*}
    (g : ∀ p : P, Option (Frag p)) (B₁ B₂ : Set P) :
    restrictFragments (restrictFragments g B₁) B₂ = restrictFragments g (B₁ ∩ B₂) := by
  classical
  funext p; by_cases hp₂ : p ∈ B₂ <;> by_cases hp₁ : p ∈ B₁ <;> simp [hp₁, hp₂]

/-- Sufficiency of `B ⊆ P` for a specific file `f` under `C`. -/
@[expose]
def MonotoneErasureCode.IsSufficientFor {P File : Type*} {Frag : P → Type*}
    (C : MonotoneErasureCode P File Frag) (f : File) (B : Set P) : Prop :=
  C.decode (restrictFragments (C.encode f) B) = some f

@[simp]
theorem MonotoneErasureCode.isSufficientFor_iff {P File : Type*} {Frag : P → Type*}
    {C : MonotoneErasureCode P File Frag} {f : File} {B : Set P} :
    C.IsSufficientFor f B ↔ C.decode (restrictFragments (C.encode f) B) = some f := Iff.rfl

/-- Insufficiency of `B ⊆ P` for `f` under `C`. -/
@[expose]
def MonotoneErasureCode.IsInsufficientFor {P File : Type*} {Frag : P → Type*}
    (C : MonotoneErasureCode P File Frag) (f : File) (B : Set P) : Prop :=
  ¬ C.IsSufficientFor f B

@[simp]
theorem MonotoneErasureCode.isInsufficientFor_iff {P File : Type*} {Frag : P → Type*}
    {C : MonotoneErasureCode P File Frag} {f : File} {B : Set P} :
    C.IsInsufficientFor f B ↔ C.decode (restrictFragments (C.encode f) B) ≠ some f := Iff.rfl

/-- Uniform sufficiency of `B ⊆ P` across all files `f : File`. -/
@[expose]
def MonotoneErasureCode.IsSufficient {P File : Type*} {Frag : P → Type*}
    (C : MonotoneErasureCode P File Frag) (B : Set P) : Prop :=
  ∀ f : File, C.IsSufficientFor f B

@[simp]
theorem MonotoneErasureCode.isSufficient_iff {P File : Type*} {Frag : P → Type*}
    {C : MonotoneErasureCode P File Frag} {B : Set P} :
    C.IsSufficient B ↔ ∀ f : File, C.IsSufficientFor f B := Iff.rfl

/-- Completeness of `C` for an access structure `𝒜`: every `A ∈ 𝒜` is sufficient. -/
@[expose]
def MonotoneErasureCode.IsComplete {P File : Type*} {Frag : P → Type*}
    (C : MonotoneErasureCode P File Frag) (𝒜 : Set (Set P)) : Prop :=
  ∀ A ∈ 𝒜, C.IsSufficient A

@[simp]
theorem MonotoneErasureCode.isComplete_iff {P File : Type*} {Frag : P → Type*}
    {C : MonotoneErasureCode P File Frag} {𝒜 : Set (Set P)} :
    C.IsComplete 𝒜 ↔ ∀ A ∈ 𝒜, C.IsSufficient A := Iff.rfl

/-- Storage overhead `(μ - κ) / κ` of a code encoding `κ`-bit files into `μ` total fragment bits. -/
@[expose]
noncomputable def codeOverhead (κ μ : ℕ) : ℝ :=
  ((μ : ℝ) - (κ : ℝ)) / (κ : ℝ)

theorem codeOverhead_def (κ μ : ℕ) : codeOverhead κ μ = ((μ : ℝ) - (κ : ℝ)) / (κ : ℝ) := rfl

@[simp]
theorem codeOverhead_self (κ : ℕ) : codeOverhead κ κ = 0 := by simp [codeOverhead]

/-- Overhead is nonnegative whenever total fragment length `μ` is at least file length `κ`. -/
theorem codeOverhead_nonneg {κ μ : ℕ} (h : κ ≤ μ) : 0 ≤ codeOverhead κ μ :=
  div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h)) (Nat.cast_nonneg κ)

/-- Adding `1` to the storage overhead yields the expansion ratio `μ / κ` when `0 < κ`. -/
theorem codeOverhead_add_one {κ μ : ℕ} (hκ : 0 < κ) :
    codeOverhead κ μ + 1 = (μ : ℝ) / (κ : ℝ) := by
  have hκ0 : (κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hκ.ne'
  rw [codeOverhead, sub_div, div_self hκ0, sub_add_cancel]

/-! ### Section 3.2: Basic AND/OR access-tree construction and worked example -/

/-- Modulus of file lengths `κ` ensuring exact integer chunk division at every `AND` gate of `T`. -/
@[expose]
def AccessTree.andDivisor {P : Type*} : AccessTree P → ℕ
  | .leaf _ => 1
  | .gate t ts =>
    let d := andDivisorList ts
    if t = 1 then d else ts.length * d
where
  /-- Least common multiple of `andDivisor` across a list of child subtrees. -/
  andDivisorList : List (AccessTree P) → ℕ
    | [] => 1
    | T :: ts => Nat.lcm T.andDivisor (andDivisorList ts)

@[simp]
theorem AccessTree.andDivisor_leaf {P : Type*} (p : P) : (AccessTree.leaf p).andDivisor = 1 := rfl

@[simp]
theorem AccessTree.andDivisor_gate {P : Type*} (t : ℕ) (ts : List (AccessTree P)) :
    (AccessTree.gate t ts).andDivisor =
      let d := ts.foldr (fun T acc ↦ Nat.lcm T.andDivisor acc) 1
      if t = 1 then d else ts.length * d := by
  suffices AccessTree.andDivisor.andDivisorList ts =
      ts.foldr (fun T acc ↦ Nat.lcm T.andDivisor acc) 1 by simp [andDivisor, this]
  induction ts with
  | nil => rfl
  | cons T ts ih => simp [andDivisor.andDivisorList, ih]

private lemma dvd_foldr_lcm_andDivisor {P : Type*} {T : AccessTree P} {ts : List (AccessTree P)}
    (hT : T ∈ ts) : T.andDivisor ∣ ts.foldr (fun T' acc ↦ Nat.lcm T'.andDivisor acc) 1 := by
  induction ts with
  | nil => cases hT
  | cons T₀ ts ih =>
    exact (List.mem_cons.mp hT).elim (fun h ↦ h ▸ Nat.dvd_lcm_left _ _)
      (fun h ↦ dvd_trans (ih h) (Nat.dvd_lcm_right _ _))

/-- Contiguous slice `i` of length `c.length / ℓ` when splitting `c` into `ℓ` equal chunks. -/
@[expose]
def splitChunk (ℓ : ℕ) (c : List Bool) (i : ℕ) : List Bool :=
  (c.drop (i * (c.length / ℓ))).take (c.length / ℓ)

private lemma flatten_range_split {α : Type*} (k s : ℕ) :
    ∀ (c : List α), c.length = k * s →
      ((List.range k).map fun i ↦ (c.drop (i * s)).take s).flatten = c := by
  induction k with
  | zero => intro c hc; rw [Nat.zero_mul] at hc; simp [List.eq_nil_of_length_eq_zero hc]
  | succ k ih =>
    intro c hc
    rw [List.range_succ_eq_map, List.map_cons, List.flatten_cons, List.map_map]
    have hdrop : (c.drop s).length = k * s := by rw [List.length_drop, hc, Nat.succ_mul]; omega
    have hmap : ((List.range k).map (Function.comp (fun i ↦ (c.drop (i * s)).take s) (· + 1))) =
        (List.range k).map fun i ↦ ((c.drop s).drop (i * s)).take s :=
      List.map_congr_left fun i _ ↦ by
        simp [Function.comp, Nat.add_mul, Nat.add_comm s (i * s), List.drop_drop]
    rw [hmap, ih (c.drop s) hdrop, Nat.zero_mul, List.drop_zero, List.take_append_drop]

/-- Top-down bit-chunk assignment `η` on an AND/OR access tree `T`, returning the in-order list of
`(leafNode, chunk)` pairs across all leaves of `T`. -/
@[expose]
def etaChunks {P : Type*} : AccessTree P → List Bool → List (P × List Bool)
  | .leaf p, c => [(p, c)]
  | .gate t ts, c =>
    if t = 1 then etaChunksOr ts c else etaChunksAnd ts.length c ts 0
where
  /-- Replicates chunk `c` to every child subtree of an `OR` gate. -/
  etaChunksOr : List (AccessTree P) → List Bool → List (P × List Bool)
    | [], _ => []
    | T :: ts, c => etaChunks T c ++ etaChunksOr ts c
  /-- Assigns slice `splitChunk ℓ c i` to child `i` across the children of an `AND` gate. -/
  etaChunksAnd (ℓ : ℕ) (c : List Bool) : List (AccessTree P) → ℕ → List (P × List Bool)
    | [], _ => []
    | T :: ts, i => etaChunks T (splitChunk ℓ c i) ++ etaChunksAnd ℓ c ts (i + 1)

@[simp]
theorem etaChunks_leaf {P : Type*} (p : P) (c : List Bool) :
    etaChunks (.leaf p) c = [(p, c)] := rfl

/-- The leaf node labels produced by `etaChunks T c` coincide in order with `T.leaves`. -/
theorem map_fst_etaChunks {P : Type*} (T : AccessTree P) :
    ∀ c : List Bool, (etaChunks T c).map Prod.fst = T.leaves := by
  induction T using AccessTree.induct with
  | leaf _ => simp
  | gate t ts ih =>
    intro c; rw [etaChunks, AccessTree.leaves_gate]
    split_ifs
    · induction ts with
      | nil => rfl
      | cons T₀ us ihu =>
        simp [etaChunks.etaChunksOr, ih T₀ List.mem_cons_self,
          ihu fun T' hT' ↦ ih T' (List.mem_cons_of_mem _ hT')]
    · suffices ∀ (us : List (AccessTree P)), (∀ T' ∈ us, T' ∈ ts) → ∀ i,
          (etaChunks.etaChunksAnd ts.length c us i).map Prod.fst =
            us.flatMap AccessTree.leaves from this ts (fun _ h ↦ h) 0
      intro us; induction us with
      | nil => simp [etaChunks.etaChunksAnd]
      | cons T₀ us ihu =>
        intro hus i
        simp [etaChunks.etaChunksAnd, ih T₀ (hus T₀ List.mem_cons_self),
          ihu (fun T' hT' ↦ hus T' (List.mem_cons_of_mem _ hT')) (i + 1)]

private noncomputable def nodeChunks {P : Type*} (l : List (P × List Bool)) (p : P) :
    List (List Bool) :=
  (l.filter fun x ↦ @decide (x.1 = p) (Classical.propDecidable _)).map Prod.snd

private noncomputable def leafOccCount {P : Type*} (T : AccessTree P) (p : P) : ℕ :=
  (T.leaves.filter fun q ↦ @decide (q = p) (Classical.propDecidable _)).length

private lemma length_nodeChunks_etaChunks {P : Type*} (T : AccessTree P) (c : List Bool) (p : P) :
    (nodeChunks (etaChunks T c) p).length = leafOccCount T p := by
  simp [nodeChunks, leafOccCount, ← map_fst_etaChunks T c, List.filter_map, Function.comp_def]

private noncomputable def decodeAndOrAux {P : Type*} :
    AccessTree P → (P → List (List Bool)) → Option (List Bool)
  | .leaf p, s => match s p with | c :: _ => some c | [] => none
  | .gate t ts, s => if t = 1 then decodeOrList ts s else decodeAndList ts s
where
  decodeOrList : List (AccessTree P) → (P → List (List Bool)) → Option (List Bool)
    | [], _ => none
    | T :: ts, s =>
      match decodeAndOrAux T (fun p ↦ (s p).take (leafOccCount T p)) with
      | some c => some c
      | none => decodeOrList ts (fun p ↦ (s p).drop (leafOccCount T p))
  decodeAndList : List (AccessTree P) → (P → List (List Bool)) → Option (List Bool)
    | [], _ => some []
    | T :: ts, s =>
      match decodeAndOrAux T (fun p ↦ (s p).take (leafOccCount T p)),
          decodeAndList ts (fun p ↦ (s p).drop (leafOccCount T p)) with
      | some c, some rest => some (c ++ rest)
      | _, _ => none

/-- Basic recursive AND/OR monotone erasure code assigning each node `p` the list of bit-chunks at
leaves labeled `p` (or `none` if `p` does not appear), reconstructing `κ`-bit files bottom-up. -/
noncomputable def basicAndOrCode {P : Type*} (T : AccessTree P) (κ : ℕ) :
    MonotoneErasureCode P (Vector Bool κ) (fun _ ↦ List (List Bool)) where
  encode f p :=
    let cs := nodeChunks (etaChunks T f.toList) p
    if cs.isEmpty then none else some cs
  decode u :=
    match decodeAndOrAux T (fun p ↦ (u p).getD []) with
    | some out => if h : out.length = κ then some ⟨out.toArray, by simpa using h⟩ else none
    | none => none

private lemma take_drop_nodeChunks {P : Type*} (B : Set P) (T₀ : AccessTree P) (c₀ : List Bool)
    (rest : List (P × List Bool)) (s : P → List (List Bool))
    (hs : ∀ p, s p = @ite _ (p ∈ B) (Classical.propDecidable _)
      (nodeChunks (etaChunks T₀ c₀ ++ rest) p) []) :
    (∀ p, (s p).take (leafOccCount T₀ p) = @ite _ (p ∈ B) (Classical.propDecidable _)
        (nodeChunks (etaChunks T₀ c₀) p) []) ∧
      (∀ p, (s p).drop (leafOccCount T₀ p) = @ite _ (p ∈ B) (Classical.propDecidable _)
        (nodeChunks rest p) []) := by
  refine ⟨fun p ↦ ?_, fun p ↦ ?_⟩ <;> rw [hs p] <;> by_cases hp : p ∈ B
  · simp only [hp, ↓reduceIte, nodeChunks, List.filter_append, List.map_append]
    rw [← length_nodeChunks_etaChunks T₀ c₀ p]; exact List.take_left
  · simp [hp]
  · simp only [hp, ↓reduceIte, nodeChunks, List.filter_append, List.map_append]
    rw [← length_nodeChunks_etaChunks T₀ c₀ p]; exact List.drop_left
  · simp [hp]

private lemma decodeAndOrAux_spec {P : Type*} (B : Set P) (T : AccessTree P) (hAO : T.IsAndOr) :
    ∀ (c : List Bool), T.andDivisor ∣ c.length → ∀ (s : P → List (List Bool)),
      (∀ p, s p = @ite _ (p ∈ B) (Classical.propDecidable _) (nodeChunks (etaChunks T c) p) []) →
      (∀ out, decodeAndOrAux T s = some out → out = c) ∧
        (T.Satisfies B → decodeAndOrAux T s = some c) := by
  induction T using AccessTree.induct with
  | leaf q =>
    intro c _ s hs; simp only [decodeAndOrAux, hs q, AccessTree.satisfies_leaf]
    by_cases hq : q ∈ B <;> simp [hq, nodeChunks]
  | gate t ts ih =>
    rw [AccessTree.isAndOr_gate] at hAO; rcases hAO with ⟨hlen, htCase, hch⟩
    intro c hdiv s hs; rw [AccessTree.andDivisor_gate] at hdiv; dsimp only at hdiv
    by_cases ht1 : t = 1
    · subst ht1; simp only [↓reduceIte] at hdiv
      suffices ∀ (us : List (AccessTree P)), (∀ T' ∈ us, T' ∈ ts) → ∀ (s' : P → List (List Bool)),
          (∀ p, s' p = @ite _ (p ∈ B) (Classical.propDecidable _)
            (nodeChunks (etaChunks.etaChunksOr us c) p) []) →
          (∀ out, decodeAndOrAux.decodeOrList us s' = some out → out = c) ∧
            ((∃ T' ∈ us, T'.Satisfies B) → decodeAndOrAux.decodeOrList us s' = some c) by
        rw [AccessTree.satisfies_gate_one]
        simpa [decodeAndOrAux] using this ts (fun _ h ↦ h) s (by simpa [etaChunks] using hs)
      intro us; induction us with
      | nil => simp [decodeAndOrAux.decodeOrList]
      | cons T₀ us ihu =>
        intro hus s' hs'
        have hT₀ := hus T₀ List.mem_cons_self
        obtain ⟨hsH, hsT⟩ := take_drop_nodeChunks B T₀ c _ s' hs'
        obtain ⟨hS₀, hC₀⟩ := ih T₀ hT₀ (hch T₀ hT₀) c
          (dvd_trans (dvd_foldr_lcm_andDivisor hT₀) hdiv) _ hsH
        obtain ⟨hST, hCT⟩ := ihu (fun T' h ↦ hus T' (List.mem_cons_of_mem _ h)) _ hsT
        simp only [decodeAndOrAux.decodeOrList]
        cases hdec : decodeAndOrAux T₀ (fun p ↦ (s' p).take (leafOccCount T₀ p)) with
        | some c₀ => simp [hS₀ c₀ hdec]
        | none =>
          refine ⟨hST, ?_⟩
          rintro ⟨T', hTm, hTs⟩
          rcases List.mem_cons.mp hTm with rfl | h
          · rw [hC₀ hTs] at hdec; cases hdec
          · exact hCT ⟨T', h, hTs⟩
    · have hteq : t = ts.length := htCase.resolve_left ht1
      subst hteq; simp only [ht1, ↓reduceIte] at hdiv
      have hlen_dvd : ts.length ∣ c.length := dvd_of_mul_right_dvd hdiv
      have hd_dvd : ts.foldr (fun T' acc ↦ Nat.lcm T'.andDivisor acc) 1 ∣ c.length / ts.length := by
        rcases hdiv with ⟨m, hm⟩; rw [hm, mul_assoc, Nat.mul_div_cancel_left _ hlen]
        exact dvd_mul_right _ _
      have hAnd : ∀ (us : List (AccessTree P)) (i : ℕ), i + us.length = ts.length →
          (∀ T' ∈ us, T' ∈ ts) → ∀ (s' : P → List (List Bool)),
          (∀ p, s' p = @ite _ (p ∈ B) (Classical.propDecidable _)
            (nodeChunks (etaChunks.etaChunksAnd ts.length c us i) p) []) →
          (∀ out, decodeAndOrAux.decodeAndList us s' = some out →
              out = ((List.range us.length).map fun j ↦ splitChunk ts.length c (i + j)).flatten) ∧
            ((∀ T' ∈ us, T'.Satisfies B) → decodeAndOrAux.decodeAndList us s' =
              some (((List.range us.length).map fun j ↦
                splitChunk ts.length c (i + j)).flatten)) := by
        intro us; induction us with
        | nil => simp [decodeAndOrAux.decodeAndList]
        | cons T₀ us ihu =>
          intro i hi hus s' hs'
          have hT₀ := hus T₀ List.mem_cons_self
          have hdvd₀ : T₀.andDivisor ∣ (splitChunk ts.length c i).length := by
            rcases hlen_dvd with ⟨q, hq⟩
            have hi_lt : i + 1 ≤ ts.length := by simp at hi; omega
            have hle : q ≤ ts.length * q - i * q :=
              Nat.le_sub_of_add_le (by
                calc q + i * q = (i + 1) * q := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
                  _ ≤ ts.length * q := Nat.mul_le_mul_right q hi_lt)
            rw [splitChunk, List.length_take, List.length_drop, hq,
              Nat.mul_div_cancel_left _ hlen, Nat.min_eq_left hle]
            exact dvd_trans (dvd_foldr_lcm_andDivisor hT₀)
              (by rwa [hq, Nat.mul_div_cancel_left _ hlen] at hd_dvd)
          obtain ⟨hsH, hsT⟩ := take_drop_nodeChunks B T₀ (splitChunk ts.length c i) _ s' hs'
          obtain ⟨hS₀, hC₀⟩ := ih T₀ hT₀ (hch T₀ hT₀) _ hdvd₀ _ hsH
          obtain ⟨hST, hCT⟩ := ihu (i + 1) (by simp at hi; omega)
            (fun T' h ↦ hus T' (List.mem_cons_of_mem _ h)) _ hsT
          have hrange : ((List.range (T₀ :: us).length).map fun j ↦
              splitChunk ts.length c (i + j)).flatten = splitChunk ts.length c i ++
              ((List.range us.length).map fun j ↦
                splitChunk ts.length c ((i + 1) + j)).flatten := by
            rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.flatten_cons,
              List.map_map]
            exact congrArg _ (congrArg List.flatten (List.map_congr_left fun j _ ↦ by
              simp [Function.comp, Nat.add_assoc, Nat.add_comm 1 j]))
          rw [hrange]; simp only [decodeAndOrAux.decodeAndList]
          refine ⟨fun out hout ↦ ?_, fun hAll ↦ ?_⟩
          · cases h₀ : decodeAndOrAux T₀ (fun p ↦ (s' p).take (leafOccCount T₀ p)) <;>
              cases hT : decodeAndOrAux.decodeAndList us (fun p ↦ (s' p).drop (leafOccCount T₀ p))
              <;> simp only [h₀, hT, Option.some.injEq, reduceCtorEq] at hout
            rw [← hout, hS₀ _ h₀, hST _ hT]
          · rw [hC₀ (hAll T₀ List.mem_cons_self),
              hCT fun T' h ↦ hAll T' (List.mem_cons_of_mem _ h)]
      obtain ⟨hS, hC⟩ := hAnd ts 0 (Nat.zero_add _) (fun _ h ↦ h) s
        (by simpa [etaChunks, ht1] using hs)
      have hflat : ((List.range ts.length).map fun j ↦
          splitChunk ts.length c (0 + j)).flatten = c := by
        rcases hlen_dvd with ⟨q, hq⟩
        have hmap : ((List.range ts.length).map fun j ↦ splitChunk ts.length c (0 + j)) =
            (List.range ts.length).map fun j ↦ (c.drop (j * q)).take q :=
          List.map_congr_left fun j _ ↦ by simp [splitChunk, hq, Nat.mul_div_cancel_left _ hlen]
        rw [hmap]; exact flatten_range_split ts.length q c hq
      rw [hflat] at hS hC
      rw [AccessTree.satisfies_gate_length]
      simpa [decodeAndOrAux, ht1] using ⟨hS, hC⟩

/-- Every node subset `B` satisfying an AND/OR access tree `T` is sufficient for
`basicAndOrCode T κ` whenever `T.andDivisor ∣ κ`. -/
theorem basicAndOrCode_isSufficient_of_satisfies {P : Type*} {T : AccessTree P} {κ : ℕ}
    {B : Set P} (hAndOr : T.IsAndOr) (hdiv : T.andDivisor ∣ κ) (hSat : T.Satisfies B) :
    (basicAndOrCode T κ).IsSufficient B := by
  intro f; rw [MonotoneErasureCode.isSufficientFor_iff]
  have hf_len : f.toList.length = κ := f.length_toList
  have hdiv' : T.andDivisor ∣ f.toList.length := by rwa [hf_len]
  let s : P → List (List Bool) := fun p ↦
    (restrictFragments ((basicAndOrCode T κ).encode f) B p).getD []
  have hs : ∀ p, s p = @ite _ (p ∈ B) (Classical.propDecidable _)
      (nodeChunks (etaChunks T f.toList) p) [] := by
    intro p; by_cases hp : p ∈ B
    · simp only [s, restrictFragments_of_mem _ hp, hp, ↓reduceIte, basicAndOrCode]
      cases nodeChunks (etaChunks T f.toList) p <;> rfl
    · simp [s, hp]
  have hdec := (decodeAndOrAux_spec B T hAndOr f.toList hdiv' s hs).2 hSat
  dsimp [basicAndOrCode]
  change (match decodeAndOrAux T s with
      | some out => if h : out.length = κ then some ⟨out.toArray, by simpa using h⟩ else none
      | none => none) = some f
  rw [hdec]; simp only [hf_len, ↓reduceDIte]
  exact congrArg some (Vector.toList_inj.mp rfl)

/-- Completeness of the basic AND/OR tree construction: whenever `T.IsAndOr` and `T.andDivisor ∣ κ`,
`basicAndOrCode T κ` is complete for `T.toAccessStructure`. -/
theorem basicAndOrCode_isComplete {P : Type*} {T : AccessTree P} {κ : ℕ}
    (hAndOr : T.IsAndOr) (hdiv : T.andDivisor ∣ κ) :
    (basicAndOrCode T κ).IsComplete T.toAccessStructure :=
  fun _ hA ↦ basicAndOrCode_isSufficient_of_satisfies hAndOr hdiv hA.prop

/-! ### Worked five-node access tree and 12-bit chunk evaluation -/

/-- Five-element node alphabet `a, b, c, d, e` for the worked AND/OR access tree. -/
inductive Example1Node : Type
  /-- Node `a`. -/
  | a
  /-- Node `b`. -/
  | b
  /-- Node `c`. -/
  | c
  /-- Node `d`. -/
  | d
  /-- Node `e`. -/
  | e
  deriving DecidableEq

/-- Canonical five-element `Fintype` instance on `Example1Node`. -/
instance instFintypeExample1Node : Fintype Example1Node where
  elems := {.a, .b, .c, .d, .e}
  complete x := by cases x <;> decide

@[simp]
theorem card_example1Node : Fintype.card Example1Node = 5 := rfl

/-- Summation over `Example1Node` expands into the five node terms `a, b, c, d, e`. -/
theorem sum_example1Node {M : Type*} [AddCommMonoid M] (f : Example1Node → M) :
    ∑ p : Example1Node, f p = f .a + f .b + f .c + f .d + f .e := by
  change ∑ p ∈ ({.a, .b, .c, .d, .e} : Finset Example1Node), f p = _; simp [add_assoc]

/-- The AND/OR access tree `Θ_1^2(Θ_2^2(Θ_1^2(a, b), Θ_3^3(c, d, e)),
Θ_2^2(Θ_2^2(a, b), Θ_1^3(c, d, e)))` on `Example1Node`. -/
@[expose]
def example1Tree : AccessTree Example1Node :=
  .gate 1
    [ .gate 2 [.gate 1 [.leaf .a, .leaf .b], .gate 3 [.leaf .c, .leaf .d, .leaf .e]]
    , .gate 2 [.gate 2 [.leaf .a, .leaf .b], .gate 1 [.leaf .c, .leaf .d, .leaf .e]] ]

/-- `example1Tree` is a well-formed AND/OR access tree. -/
theorem example1Tree_isAndOr : example1Tree.IsAndOr := by simp [example1Tree]

/-- `example1Tree` is a valid threshold access tree. -/
theorem example1Tree_isValid : example1Tree.IsValid := example1Tree_isAndOr.isValid

@[simp]
theorem example1Tree_andDivisor : example1Tree.andDivisor = 12 := rfl

/-- The five minimal access sets `{{a,c,d,e}, {b,c,d,e}, {a,b,c}, {a,b,d}, {a,b,e}}` on
`Example1Node`. -/
@[expose]
def example1AccessSets : Set (Set Example1Node) :=
  { {.a, .c, .d, .e}, {.b, .c, .d, .e}, {.a, .b, .c}, {.a, .b, .d}, {.a, .b, .e} }

private def example1Finsets : Finset (Finset Example1Node) :=
  { {.a, .c, .d, .e}, {.b, .c, .d, .e}, {.a, .b, .c}, {.a, .b, .d}, {.a, .b, .e} }

private lemma mem_example1AccessSets_iff_exists_finset (A : Set Example1Node) :
    A ∈ example1AccessSets ↔ ∃ F ∈ example1Finsets, (F : Set Example1Node) = A := by
  simp only [example1AccessSets, example1Finsets, Set.mem_insert_iff, Set.mem_singleton_iff,
    Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, Finset.coe_insert,
    Finset.coe_singleton]
  tauto

private lemma example1Finsets_antichain :
    ∀ F₁ ∈ example1Finsets, ∀ F₂ ∈ example1Finsets, F₁ ⊆ F₂ → F₁ = F₂ := by decide

private def boolsToExample1Ind (ba bb bc bd be : Bool) : Example1Node → Bool
  | .a => ba | .b => bb | .c => bc | .d => bd | .e => be

private lemma example1Tree_evalIndicator_iff (χ : Example1Node → Bool) :
    example1Tree.evalIndicator χ = true ↔
      ((χ .a = true ∨ χ .b = true) ∧ χ .c = true ∧ χ .d = true ∧ χ .e = true) ∨
        (χ .a = true ∧ χ .b = true ∧ (χ .c = true ∨ χ .d = true ∨ χ .e = true)) := by
  have h5 : ∀ ba bb bc bd be : Bool,
      example1Tree.evalIndicator (boolsToExample1Ind ba bb bc bd be) = true ↔
        ((ba = true ∨ bb = true) ∧ bc = true ∧ bd = true ∧ be = true) ∨
          (ba = true ∧ bb = true ∧ (bc = true ∨ bd = true ∨ be = true)) := by decide
  have hχ : boolsToExample1Ind (χ .a) (χ .b) (χ .c) (χ .d) (χ .e) = χ := by
    funext p; cases p <;> rfl
  simpa [hχ] using h5 (χ .a) (χ .b) (χ .c) (χ .d) (χ .e)

/-- `example1AccessSets` is an access structure (`⊆`-antichain) on `Example1Node`. -/
theorem isAccessStructure_example1AccessSets : IsAccessStructure example1AccessSets := by
  intro A₁ h₁ A₂ h₂ hne hsub
  rcases (mem_example1AccessSets_iff_exists_finset A₁).mp h₁ with ⟨F₁, hF₁, rfl⟩
  rcases (mem_example1AccessSets_iff_exists_finset A₂).mp h₂ with ⟨F₂, hF₂, rfl⟩
  exact hne (congrArg SetLike.coe
    (example1Finsets_antichain F₁ hF₁ F₂ hF₂ (Finset.coe_subset.mp hsub)))

/-- The minimal access structure induced by `example1Tree` equals `example1AccessSets`. -/
@[simp]
theorem example1Tree_toAccessStructure :
    example1Tree.toAccessStructure = example1AccessSets := by
  have hSat : example1Tree.Satisfies = SatisfiesAccessStructure example1AccessSets := by
    funext S; apply propext
    rw [AccessTree.Satisfies, example1Tree_evalIndicator_iff, SatisfiesAccessStructure]
    simp only [decide_eq_true_eq, example1AccessSets, Set.mem_insert_iff, Set.mem_singleton_iff,
      exists_eq_or_imp, exists_eq_left, Set.insert_subset_iff, Set.singleton_subset_iff]
    tauto
  rw [AccessTree.toAccessStructure, hSat]
  exact isAccessStructure_example1AccessSets.setOf_minimal_satisfiesAccessStructure

/-- `example1AccessSets` is a nontrivial access structure on `Example1Node`. -/
theorem isNontrivialAccessStructure_example1AccessSets :
    IsNontrivialAccessStructure example1AccessSets := by
  rw [← example1Tree_toAccessStructure]
  exact example1Tree.isNontrivialAccessStructure_toAccessStructure example1Tree_isValid

/-- The 12-bit file `f = (0, 1, 1, 1, 0, 0, 1, 0, 1, 1, 0, 1)` used in the worked example. -/
@[expose]
def example1File : List Bool :=
  [false, true, true, true, false, false, true, false, true, true, false, true]

@[simp]
theorem length_example1File : example1File.length = 12 := rfl

/-- Exact evaluation of the seven named substrings `f₁, f₂, f'₁, f'₂, f'₃, f''₁, f''₂` and the
ten leaf `(node, chunk)` pairs of `etaChunks example1Tree example1File`. -/
theorem example1Chunks_fig1 :
    let f₁ := splitChunk 2 example1File 0
    let f₂ := splitChunk 2 example1File 1
    let f₁' := splitChunk 3 f₂ 0
    let f₂' := splitChunk 3 f₂ 1
    let f₃' := splitChunk 3 f₂ 2
    let f₁'' := splitChunk 2 f₁ 0
    let f₂'' := splitChunk 2 f₁ 1
    f₁ = [false, true, true, true, false, false] ∧
      f₂ = [true, false, true, true, false, true] ∧
      f₁' = [true, false] ∧
      f₂' = [true, true] ∧
      f₃' = [false, true] ∧
      f₁'' = [false, true, true] ∧
      f₂'' = [true, false, false] ∧
      etaChunks example1Tree example1File =
        [ (.a, f₁), (.b, f₁), (.c, f₁'), (.d, f₂'), (.e, f₃')
        , (.a, f₁''), (.b, f₂''), (.c, f₂), (.d, f₂), (.e, f₂) ] := by decide

/-- The basic AND/OR monotone erasure code on `example1Tree` at block length `12` is complete for
`example1AccessSets`. -/
theorem example1_basicAndOrCode_isComplete :
    (basicAndOrCode example1Tree 12).IsComplete example1AccessSets := by
  rw [← example1Tree_toAccessStructure]
  exact basicAndOrCode_isComplete example1Tree_isAndOr (by simp)

end Papers.arxiv_2605_22426

end
