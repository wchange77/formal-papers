module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michaël Cadilhac, Guillermo A. Pérez,
   "Acacia-Bonsai: A Modern Implementation of Downset-Based LTL Realizability",
   arXiv:2204.06079, https://arxiv.org/abs/2204.06079. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_06079.ActionsAndSufficient
public import Mathlib.Logic.Relation
public import Mathlib.Order.Antichain
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Preorder.Finite

/-!
# Downsets, Antichains, Algorithm 1, Preprocessing, and Boolean/Bounded States

Formalizes Sections 2, 3.1, 3.4, 4.1, 4.2, 4.3, and 4.6 of Cadilhac and Pérez,
*"Acacia-Bonsai: A Modern Implementation of Downset-Based LTL Realizability"* (`arXiv:2204.06079`):

- Downsets and their unique antichain representation by maximal elements (`maxElements`,
  `isAntichain_maxElements`, `lowerClosure_maxElements`, `antichain_unique_repr`), generating-set
  operations (`bwdDownAction_lowerClosure`, `inf_lowerClosure`, `sup_lowerClosure`), and the
  order-compatible vector sum heuristic (`vecSum`, `vecSum_strictMono`, `main.tex:358-362`).
- Concrete counterexamples showing that literal non-downward-closed `bwdImage`/`cpreLiteral`
  (`main.tex:142-146`) fails to preserve downsets (`exists_cpreLiteral_not_isLowerSet`) and can
  yield false negatives on realizable automata (`exists_cpreLiteral_false_negative`).
- Order-independent stabilization of `cpre` to `cpre*` (`cpre_seq_eq_cpreStar`,
  `main.tex:148-150`) and termination/correctness of Algorithm 1 (`main_algo`, `main.tex:281-318`)
  under both round-robin sweeps (`roundRobinAlgo_correct`) and arbitrary critical-input pickers
  (`criticalPickerLoop_correct`, `main.tex:495-506`).
- Automaton preprocessing removing unreachable states (`restrictReachable`) and non-Büchi dead
  states (`main.tex:321-326`).
- Bounded states (`IsBoundedState`, `main.tex:331-333`), Büchi-language invariance of trimming
  non-SCC Büchi states (`trimNonSCCBuchi_language`), and the exact boolean-state quotient theorem
  on split boolean/integer vectors (`SplitVec`, `backwardRealizability_iff_split`,
  `main.tex:188-228, 327-337`).

All proofs in this module use only standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2204_06079

open Cslib Cslib.Automata

/-! ## Section 2 & 4.3: Downsets, Antichains, Generating Sets, and Vector Sums -/

/-- Set of maximal (dominating) elements of a downset `S` (`main.tex:155-157`). -/
def maxElements {α : Type*} [PartialOrder α] (S : LowerSet α) : Set α :=
  {v | v ∈ S ∧ ∀ u ∈ S, v ≤ u → u = v}

/-- Membership characterization of `maxElements`. -/
theorem mem_maxElements_iff {α : Type*} [PartialOrder α] {S : LowerSet α} {v : α} :
    v ∈ maxElements S ↔ v ∈ S ∧ ∀ u ∈ S, v ≤ u → u = v :=
  Iff.rfl

/-- The maximal elements of any downset form an antichain (`main.tex:156-157`). -/
theorem isAntichain_maxElements {α : Type*} [PartialOrder α] (S : LowerSet α) :
    IsAntichain (· ≤ ·) (maxElements S) := by
  intro u hu v hv hne hle
  exact hne ((mem_maxElements_iff.mp hu).2 v (mem_maxElements_iff.mp hv).1 hle).symm

/-- Every downset on a finite partial order is the downward closure of its antichain of maximal
elements (`main.tex:155-157`). -/
theorem lowerClosure_maxElements {α : Type*} [PartialOrder α] [Finite α] (S : LowerSet α) :
    lowerClosure (maxElements S) = S := by
  apply le_antisymm
  · rw [lowerClosure_le]
    intro v hv
    exact (mem_maxElements_iff.mp hv).1
  · intro v hv
    have hfin : ({u : α | u ∈ S ∧ v ≤ u}).Finite := Set.toFinite _
    have hne : ({u : α | u ∈ S ∧ v ≤ u}).Nonempty := ⟨v, hv, le_rfl⟩
    rcases Set.Finite.exists_maximal hfin hne with ⟨m, ⟨hmS, hvm⟩, hmax⟩
    exact mem_lowerClosure.mpr
      ⟨m, mem_maxElements_iff.mpr ⟨hmS, fun u huS hmu ↦
        le_antisymm (hmax ⟨huS, le_trans hvm hmu⟩ hmu) hmu⟩, hvm⟩

/-- Distinct antichains cannot generate the same downset. -/
theorem antichain_unique_repr {α : Type*} [PartialOrder α] {A B : Set α}
    (hA : IsAntichain (· ≤ ·) A) (hB : IsAntichain (· ≤ ·) B)
    (heq : lowerClosure A = lowerClosure B) : A = B := by
  ext x
  constructor
  · intro hxA
    have hxB : x ∈ lowerClosure B := by
      rw [← heq]
      exact subset_lowerClosure hxA
    rcases mem_lowerClosure.mp hxB with ⟨y, hyB, hxy⟩
    have hyA : y ∈ lowerClosure A := by
      rw [heq]
      exact subset_lowerClosure hyB
    rcases mem_lowerClosure.mp hyA with ⟨z, hzA, hyz⟩
    have hxz : x = z := hA.eq hxA hzA (le_trans hxy hyz)
    have hxy_eq : x = y := le_antisymm hxy (hxz ▸ hyz)
    exact hxy_eq ▸ hyB
  · intro hxB
    have hxA : x ∈ lowerClosure A := by
      rw [heq]
      exact subset_lowerClosure hxB
    rcases mem_lowerClosure.mp hxA with ⟨y, hyA, hxy⟩
    have hyB : y ∈ lowerClosure B := by
      rw [← heq]
      exact subset_lowerClosure hyA
    rcases mem_lowerClosure.mp hyB with ⟨z, hzB, hyz⟩
    have hxz : x = z := hB.eq hxB hzB (le_trans hxy hyz)
    have hxy_eq : x = y := le_antisymm hxy (hxz ▸ hyz)
    exact hxy_eq ▸ hyA

/-- Exactness of computing `bwdDownAction` on any generating set `G` (antichain or redundant set)
of a downset (`main.tex:155-159, 367-376`). -/
theorem SymbolicBuchi.bwdDownAction_lowerClosure {I O Q : Type*} (A : SymbolicBuchi I O Q)
    {k : ℕ} (G : Set (Vec Q k)) (a : IOAction Q) :
    A.bwdDownAction (lowerClosure G) a = lowerClosure ((fun v ↦ A.bwdAction v a) '' G) := by
  apply le_antisymm
  · intro u hu
    rcases A.mem_bwdDownAction_iff.mp hu with ⟨v, hv, huv⟩
    rcases mem_lowerClosure.mp hv with ⟨g, hgG, hvg⟩
    exact mem_lowerClosure.mpr
      ⟨A.bwdAction g a, ⟨g, hgG, rfl⟩, le_trans huv (A.bwdAction_mono_vec hvg a)⟩
  · rw [lowerClosure_le]
    rintro _ ⟨g, hgG, rfl⟩
    exact A.mem_bwdDownAction_iff.mpr ⟨g, subset_lowerClosure hgG, le_rfl⟩

/-- Intersection of downsets via pairwise meets of generating elements (`main.tex:155-159, 317`). -/
theorem inf_lowerClosure {α : Type*} [SemilatticeInf α] (G₁ G₂ : Set α) :
    lowerClosure G₁ ⊓ lowerClosure G₂ =
      lowerClosure {w | ∃ u ∈ G₁, ∃ v ∈ G₂, w = u ⊓ v} := by
  apply le_antisymm
  · intro x ⟨hx₁, hx₂⟩
    rcases mem_lowerClosure.mp hx₁ with ⟨u, hu, hxu⟩
    rcases mem_lowerClosure.mp hx₂ with ⟨v, hv, hxv⟩
    exact mem_lowerClosure.mpr ⟨u ⊓ v, ⟨u, hu, v, hv, rfl⟩, le_inf hxu hxv⟩
  · rw [lowerClosure_le]
    rintro _ ⟨u, hu, v, hv, rfl⟩
    exact ⟨mem_lowerClosure.mpr ⟨u, hu, inf_le_left⟩,
      mem_lowerClosure.mpr ⟨v, hv, inf_le_right⟩⟩

/-- Union of downsets via union of generating sets. -/
theorem sup_lowerClosure {α : Type*} [PartialOrder α] (G₁ G₂ : Set α) :
    lowerClosure G₁ ⊔ lowerClosure G₂ = lowerClosure (G₁ ∪ G₂) :=
  (lowerClosure_union G₁ G₂).symm

/-- Checking whether a downset `lowerClosure G` contains a vector with `v_{q₀} ≥ 0` reduces to
checking its generators `G`. -/
theorem exists_init_nonneg_lowerClosure_iff {Q : Type*} {k : ℕ} (G : Set (Vec Q k)) (q₀ : Q) :
    (∃ v ∈ lowerClosure G, 0 ≤ (v q₀).val) ↔ (∃ v ∈ G, 0 ≤ (v q₀).val) := by
  constructor
  · rintro ⟨v, hv, hv0⟩
    rcases mem_lowerClosure.mp hv with ⟨g, hgG, hvg⟩
    exact ⟨g, hgG, le_trans hv0 (hvg q₀)⟩
  · rintro ⟨g, hgG, hg0⟩
    exact ⟨g, subset_lowerClosure hgG, hg0⟩

/-- In any downset `S`, containing a vector with `v_{q₀} ≥ 0` (`main.tex:167`) is equivalent to
containing a vector with `v_{q₀} = 0` (`main.tex:183-184`). -/
theorem exists_init_nonneg_iff_exists_init_zero {Q : Type*} {k : ℕ}
    (S : LowerSet (Vec Q k)) (q₀ : Q) :
    (∃ v ∈ S, 0 ≤ (v q₀).val) ↔ (∃ v ∈ S, (v q₀).val = 0) := by
  classical
  constructor
  · rintro ⟨v, hvS, hv0⟩
    let u : Vec Q k := fun q ↦ if q = q₀ then BoundedVal.zeroVal k else v q
    have huv : u ≤ v := by
      intro q
      by_cases hq : q = q₀
      · subst hq
        simpa [u] using hv0
      · simp [u, hq]
    exact ⟨u, S.lower huv hvS, by simp [u]⟩
  · rintro ⟨v, hvS, hv0⟩
    exact ⟨v, hvS, by omega⟩

/-- Sum of entries of a bounded vector (`main.tex:358-362`), an order-compatible integer key
used to organize downset bins. -/
def vecSum {Q : Type*} [Fintype Q] {k : ℕ} (v : Vec Q k) : ℤ :=
  ∑ q : Q, (v q).val

/-- `vecSum` is monotone with respect to vector domination (`main.tex:359-361`). -/
theorem vecSum_mono {Q : Type*} [Fintype Q] {k : ℕ} :
    Monotone (vecSum (Q := Q) (k := k)) := by
  intro u v huv
  exact Finset.sum_le_sum fun q _ ↦ huv q

/-- `vecSum` is strictly monotone: if `u < v` then `vecSum u < vecSum v`. -/
theorem vecSum_strictMono {Q : Type*} [Fintype Q] {k : ℕ} :
    StrictMono (vecSum (Q := Q) (k := k)) := by
  intro u v huv
  rcases lt_iff_le_and_ne.mp huv with ⟨hle, hne⟩
  have hex : ∃ q : Q, (u q).val < (v q).val := by
    by_contra hall
    push Not at hall
    apply hne
    funext q
    exact BoundedVal.ext (le_antisymm (hle q) (hall q))
  rcases hex with ⟨q₀, hq₀⟩
  exact Finset.sum_lt_sum (fun q _ ↦ hle q) ⟨q₀, Finset.mem_univ q₀, hq₀⟩

/-! ## Counterexamples to Non-Downward-Closed Literal `bwdImage` / `cpreLiteral` -/

/-- Counterexample showing that the literal pointwise image `bwdImage` (`main.tex:142`) and
literal `cpreLiteral` (`main.tex:146`) do not preserve downsets. -/
theorem exists_cpreLiteral_not_isLowerSet :
    ∃ (A : SymbolicBuchi Unit Empty Bool) (i : InputExpr Unit) (x : IOExpr Unit Empty),
      IsPureInput i ∧ IsPureIO x ∧
        ¬ IsLowerSet (A.bwdImage (safeSet Bool 1 : Set (Vec Bool 1)) x) ∧
        ¬ IsLowerSet (A.cpreLiteral i (safeSet Bool 1 : Set (Vec Bool 1))) := by
  let A : SymbolicBuchi Unit Empty Bool :=
    { init := false
      transitions := {(false, Set.univ, true), (true, Set.univ, true)}
      buchi := ∅ }
  let i : InputExpr Unit := {fun _ ↦ true}
  let x : IOExpr Unit Empty := {(fun _ ↦ true, Empty.elim)}
  have hi : IsPureInput i := isPureInput_iff.mpr ⟨fun _ ↦ true, rfl⟩
  have hx : IsPureIO x := isPureIO_iff.mpr ⟨(fun _ ↦ true, Empty.elim), rfl⟩
  have hbwd_const : ∀ (v : Vec Bool 1) (y : IOExpr Unit Empty),
      y.Nonempty → A.bwdVec v y false = A.bwdVec v y true := by
    intro v y hy
    have hact : A.ioact y = {(false, true), (true, true)} := by
      ext ⟨p, q⟩
      simp only [A.mem_ioact_iff, A, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
      constructor
      · rintro ⟨z, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩, _⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨Set.univ, Or.inl ⟨rfl, rfl, rfl⟩, compatible_iff.mpr (by simpa using hy)⟩
        · exact ⟨Set.univ, Or.inr ⟨rfl, rfl, rfl⟩, compatible_iff.mpr (by simpa using hy)⟩
    have hval : ∀ b : Bool, A.bwdVec v y b = v true := by
      intro b
      apply le_antisymm
      · rw [A.bwdVec_eq_bwdAction, hact]
        have h := (A.le_bwdAction_iff.mp
          (le_rfl : A.bwdAction v {(false, true), (true, true)} b ≤ _)) true
        have hmem : (b, true) ∈ ({(false, true), (true, true)} : Set (Bool × Bool)) := by
          cases b <;> simp
        simpa [A, clampedSub_false] using h hmem
      · rw [A.bwdVec_eq_bwdAction, A.le_bwdAction_iff]
        intro q hq
        rw [hact] at hq
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hq
        have hqt : q = true := by rcases hq with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
        subst hqt
        simp [A, clampedSub_false]
    rw [hval false, hval true]
  have htop_mem_img : (fun _ : Bool ↦ (⊤ : BoundedVal 1)) ∈
      A.bwdImage (safeSet Bool 1 : Set (Vec Bool 1)) x := by
    refine A.mem_bwdImage_iff.mpr ⟨fun _ ↦ ⊤, by rw [safeSet_eq_top]; trivial, ?_⟩
    funext b
    apply le_antisymm le_top
    rw [A.bwdVec_eq_bwdAction, A.le_bwdAction_iff]
    intro q _
    simp [A, clampedSub_false]
  let u : Vec Bool 1 := fun b ↦ if b then ⊤ else ⊥
  have hu_le : u ≤ fun _ ↦ (⊤ : BoundedVal 1) := fun _ ↦ le_top
  have hu_ne : u false ≠ u true := by
    intro h
    have hv := congrArg BoundedVal.val h
    simp [u] at hv
  refine ⟨A, i, x, hi, hx, ?_, ?_⟩
  · intro hlow
    have hu_in := hlow hu_le htop_mem_img
    rcases A.mem_bwdImage_iff.mp hu_in with ⟨v, _, hv⟩
    have hconst := hbwd_const v x ⟨(fun _ ↦ true, Empty.elim), Set.mem_singleton _⟩
    rw [hv] at hconst
    exact hu_ne hconst
  · intro hlow
    have htop_in : (fun _ : Bool ↦ (⊤ : BoundedVal 1)) ∈
        A.cpreLiteral i (safeSet Bool 1 : Set (Vec Bool 1)) := by
      refine A.mem_cpreLiteral_iff.mpr ⟨by rw [safeSet_eq_top]; trivial, x, hx,
        inputCompatibleIO_singleton.mpr (Set.mem_singleton _), htop_mem_img⟩
    have hu_in := hlow hu_le htop_in
    rcases A.mem_cpreLiteral_iff.mp hu_in with ⟨_, y, hyp, _, hyimg⟩
    rcases isPureIO_iff.mp hyp with ⟨w, rfl⟩
    rcases A.mem_bwdImage_iff.mp hyimg with ⟨v, _, hv⟩
    have hconst := hbwd_const v {w} ⟨w, Set.mem_singleton w⟩
    rw [hv] at hconst
    exact hu_ne hconst

/-- Counterexample showing that iterating the literal non-downward-closed `cpreLiteral`
(`main.tex:142-146`) collapses to `{⊥}` on a 3-state automaton where every run visits `B` at most
once and `A.BackwardRealizability 1` holds. -/
theorem exists_cpreLiteral_false_negative :
    ∃ (A : SymbolicBuchi Unit Empty (Fin 3)) (iT iF : InputExpr Unit),
      IsPureInput iT ∧ IsPureInput iF ∧
      A.BackwardRealizability 1 ∧
      ∀ v ∈ A.cpreLiteral iT (A.cpreLiteral iF (safeSet (Fin 3) 1 : Set (Vec (Fin 3) 1))),
        (v A.init).val < 0 := by
  let lblT : IOExpr Unit Empty := {w | w.1 () = true}
  let lblF : IOExpr Unit Empty := {w | w.1 () = false}
  let A : SymbolicBuchi Unit Empty (Fin 3) :=
    { init := 0
      transitions :=
        {(0, lblT, 2), (1, lblT, 1), (2, lblT, 1),
         (0, lblF, 1), (1, lblF, 1), (2, lblF, 1)}
      buchi := {2} }
  let iT : InputExpr Unit := {fun _ ↦ true}
  let iF : InputExpr Unit := {fun _ ↦ false}
  let wT : IOVal Unit Empty := (fun _ ↦ true, Empty.elim)
  let wF : IOVal Unit Empty := (fun _ ↦ false, Empty.elim)
  have hiT : IsPureInput iT := isPureInput_iff.mpr ⟨fun _ ↦ true, rfl⟩
  have hiF : IsPureInput iF := isPureInput_iff.mpr ⟨fun _ ↦ false, rfl⟩
  have hioactT : A.ioact ({wT} : IOExpr Unit Empty) = {(0, 2), (1, 1), (2, 1)} := by
    ext ⟨p, q⟩
    simp only [A.mem_ioact_iff, A, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq,
      compatible_singleton_left, lblT, lblF]
    constructor
    · rintro ⟨y, htr, hy⟩
      rcases htr with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      · exact (Bool.false_ne_true hy.symm).elim
      · exact (Bool.false_ne_true hy.symm).elim
      · exact (Bool.false_ne_true hy.symm).elim
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨lblT, Or.inl ⟨rfl, rfl, rfl⟩, rfl⟩
      · exact ⟨lblT, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩), rfl⟩
      · exact ⟨lblT, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)), rfl⟩
  have hioactF : A.ioact ({wF} : IOExpr Unit Empty) = {(0, 1), (1, 1), (2, 1)} := by
    ext ⟨p, q⟩
    simp only [A.mem_ioact_iff, A, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq,
      compatible_singleton_left, lblT, lblF]
    constructor
    · rintro ⟨y, htr, hy⟩
      rcases htr with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact (Bool.false_ne_true hy).elim
      · exact (Bool.false_ne_true hy).elim
      · exact (Bool.false_ne_true hy).elim
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨lblF, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))), rfl⟩
      · exact ⟨lblF, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))), rfl⟩
      · exact ⟨lblF, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))), rfl⟩
  have hbwdF : ∀ (v : Vec (Fin 3) 1) (p : Fin 3),
      A.bwdVec v ({wF} : IOExpr Unit Empty) p = v 1 := by
    intro v p
    apply le_antisymm
    · rw [A.bwdVec_eq_bwdAction, hioactF]
      have h := (A.le_bwdAction_iff.mp
        (le_rfl : A.bwdAction v {(0, 1), (1, 1), (2, 1)} p ≤ _)) 1
      have hmem : (p, (1 : Fin 3)) ∈ ({(0, 1), (1, 1), (2, 1)} : Set (Fin 3 × Fin 3)) := by
        fin_cases p <;> simp
      have h1notB : (1 : Fin 3) ∉ A.buchi := by simp [A]
      simpa [h1notB, clampedSub_false] using h hmem
    · rw [A.bwdVec_eq_bwdAction, A.le_bwdAction_iff]
      intro q hq
      rw [hioactF] at hq
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hq
      have hq1 : q = 1 := by rcases hq with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
      subst hq1
      have h1notB : (1 : Fin 3) ∉ A.buchi := by simp [A]
      simp [h1notB, clampedSub_false]
  have hbwdT0 : ∀ v : Vec (Fin 3) 1,
      A.bwdVec v ({wT} : IOExpr Unit Empty) 0 = clampedSub (v 2) true := by
    intro v
    apply le_antisymm
    · rw [A.bwdVec_eq_bwdAction, hioactT]
      have h := (A.le_bwdAction_iff.mp
        (le_rfl : A.bwdAction v {(0, 2), (1, 1), (2, 1)} 0 ≤ _)) 2
      have h2B : (2 : Fin 3) ∈ A.buchi := by simp [A]
      simpa [h2B] using h (Or.inl rfl)
    · rw [A.bwdVec_eq_bwdAction, A.le_bwdAction_iff]
      intro q hq
      rw [hioactT] at hq
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hq
      have hq2 : q = 2 := by
        rcases hq with ⟨_, rfl⟩ | ⟨h01, _⟩ | ⟨h02, _⟩
        · rfl
        · exact ((by decide : (0 : Fin 3) ≠ 1) h01).elim
        · exact ((by decide : (0 : Fin 3) ≠ 2) h02).elim
      subst hq2
      have h2B : (2 : Fin 3) ∈ A.buchi := by simp [A]
      simp [h2B]
  have hbwdT1 : ∀ v : Vec (Fin 3) 1, A.bwdVec v ({wT} : IOExpr Unit Empty) 1 = v 1 := by
    intro v
    apply le_antisymm
    · rw [A.bwdVec_eq_bwdAction, hioactT]
      have h := (A.le_bwdAction_iff.mp
        (le_rfl : A.bwdAction v {(0, 2), (1, 1), (2, 1)} 1 ≤ _)) 1
      have h1notB : (1 : Fin 3) ∉ A.buchi := by simp [A]
      simpa [h1notB, clampedSub_false] using h (Or.inr (Or.inl rfl))
    · rw [A.bwdVec_eq_bwdAction, A.le_bwdAction_iff]
      intro q hq
      rw [hioactT] at hq
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hq
      have hq1 : q = 1 := by
        rcases hq with ⟨h10, _⟩ | ⟨_, rfl⟩ | ⟨h12, _⟩
        · exact ((by decide : (1 : Fin 3) ≠ 0) h10).elim
        · rfl
        · exact ((by decide : (1 : Fin 3) ≠ 2) h12).elim
      subst hq1
      have h1notB : (1 : Fin 3) ∉ A.buchi := by simp [A]
      simp [h1notB, clampedSub_false]
  have hreal : A.BackwardRealizability 1 := by
    refine A.backwardRealizability_iff.mpr ⟨Nat.zero_lt_one, ?_⟩
    let v₀ : Vec (Fin 3) 1 := fun p ↦ if p = 0 then BoundedVal.zeroVal 1 else ⊤
    let T : LowerSet (Vec (Fin 3) 1) := LowerSet.Iic v₀
    have hv₀T : v₀ ∈ T := LowerSet.mem_Iic_iff.mpr le_rfl
    have hT_le : T ≤ A.cpreStar (safeSet (Fin 3) 1) := by
      refine A.le_cpreStar (by rw [safeSet_eq_top]; exact le_top) fun i hi ↦ ?_
      rcases isPureInput_iff.mp hi with ⟨α, rfl⟩
      intro u hu
      have hu_le : u ≤ v₀ := hu
      cases hα : α () with
      | false =>
        have hα_eq : α = fun _ ↦ false := funext fun () ↦ hα
        subst hα_eq
        refine A.mem_cpreDown_iff.mpr ⟨hu, {wF}, isPureIO_iff.mpr ⟨wF, rfl⟩,
          inputCompatibleIO_singleton.mpr (Set.mem_singleton _), v₀, hv₀T, ?_⟩
        intro p
        rw [hbwdF v₀ p]
        exact le_trans (hu_le p) (by fin_cases p <;> simp [v₀])
      | true =>
        have hα_eq : α = fun _ ↦ true := funext fun () ↦ hα
        subst hα_eq
        refine A.mem_cpreDown_iff.mpr ⟨hu, {wT}, isPureIO_iff.mpr ⟨wT, rfl⟩,
          inputCompatibleIO_singleton.mpr (Set.mem_singleton _), v₀, hv₀T, ?_⟩
        intro p
        refine le_trans (hu_le p) ?_
        rw [A.bwdVec_eq_bwdAction, A.le_bwdAction_iff]
        intro q hq
        rw [hioactT] at hq
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hq
        rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have h2B : (2 : Fin 3) ∈ A.buchi := by simp [A]
          simp [h2B, clampedSub_true_val, v₀]
        · have h1notB : (1 : Fin 3) ∉ A.buchi := by simp [A]
          simp [h1notB, clampedSub_false, v₀]
        · have h1notB : (1 : Fin 3) ∉ A.buchi := by simp [A]
          simp [h1notB, clampedSub_false, v₀]
    exact ⟨v₀, hT_le hv₀T, by simp [A, v₀]⟩
  refine ⟨A, iT, iF, hiT, hiF, hreal, ?_⟩
  intro v hv
  rcases A.mem_cpreLiteral_iff.mp hv with ⟨hvF, x, hxp, hix, hvimg⟩
  rcases isPureIO_iff.mp hxp with ⟨w, rfl⟩
  have hw_eq : w = wT := by
    have hw1 : w.1 = fun _ ↦ true := Set.mem_singleton_iff.mp (inputCompatibleIO_singleton.mp hix)
    exact Prod.ext hw1 (funext fun e ↦ e.elim)
  subst hw_eq
  rcases A.mem_bwdImage_iff.mp hvimg with ⟨u, huF, rfl⟩
  have hconst_of_F : ∀ z ∈ A.cpreLiteral iF (safeSet (Fin 3) 1 : Set (Vec (Fin 3) 1)),
      z 0 = z 1 ∧ z 2 = z 1 := by
    intro z hz
    rcases A.mem_cpreLiteral_iff.mp hz with ⟨_, y, hyp, hiy, hyimg⟩
    rcases isPureIO_iff.mp hyp with ⟨wy, rfl⟩
    have hwy : wy = wF := by
      have hw1 : wy.1 = fun _ ↦ false :=
        Set.mem_singleton_iff.mp (inputCompatibleIO_singleton.mp hiy)
      exact Prod.ext hw1 (funext fun e ↦ e.elim)
    subst hwy
    rcases A.mem_bwdImage_iff.mp hyimg with ⟨s, _, rfl⟩
    exact ⟨by rw [hbwdF s 0, hbwdF s 1], by rw [hbwdF s 2, hbwdF s 1]⟩
  have hv_eq : A.bwdVec u {wT} 0 = A.bwdVec u {wT} 1 := (hconst_of_F _ hvF).1
  have hu_eq : u 2 = u 1 := (hconst_of_F u huF).2
  rw [hbwdT0 u, hbwdT1 u, hu_eq] at hv_eq
  have hval_eq := congrArg BoundedVal.val hv_eq
  rw [clampedSub_true_val] at hval_eq
  have hu1_neg : (u 1).val = -1 := by
    have hlo := (u 1).neg_one_le
    omega
  change (A.bwdVec u {wT} 0).val < 0
  rw [hbwdT0 u, hu_eq, clampedSub_true_val, hu1_neg]
  omega

/-! ## Section 2 & 3.4: Order-Independent Stabilization & Algorithm 1 (`main_algo`) -/

/-- Reachability of downsets from `S₀` by applying `cpreDown i` for inputs `i ∈ E` in arbitrary
order (`main.tex:148-150`). -/
inductive CpreReachable {I O Q : Type*} (A : SymbolicBuchi I O Q) {k : ℕ}
    (E : Set (InputExpr I)) (S₀ : LowerSet (Vec Q k)) : LowerSet (Vec Q k) → Prop
  | refl : CpreReachable A E S₀ S₀
  | step {S : LowerSet (Vec Q k)} {i : InputExpr I} :
      CpreReachable A E S₀ S → i ∈ E → CpreReachable A E S₀ (A.cpreDown i S)

/-- Invariant: any downset reachable from `S₀` via valid inputs stays sandwiched between
`cpre*(S₀)` and `S₀`. -/
theorem SymbolicBuchi.cpreStar_le_of_cpreReachable {I O Q : Type*} (A : SymbolicBuchi I O Q)
    {k : ℕ} {E : Set (InputExpr I)} {S₀ S : LowerSet (Vec Q k)}
    (hvalid : ∀ i ∈ E, A.IsValidInputPure i) (hreach : CpreReachable A E S₀ S) :
    A.cpreStar S₀ ≤ S ∧ S ≤ S₀ := by
  induction hreach with
  | refl => exact ⟨A.cpreStar_le S₀, le_rfl⟩
  | @step T i _ hi ih =>
    rcases A.isValidInputPure_iff.mp (hvalid i hi) with ⟨j, hjp, heq⟩
    refine ⟨?_, le_trans (A.cpreDown_le i T) ih.2⟩
    calc A.cpreStar S₀ = A.cpreDown j (A.cpreStar S₀) := (A.cpreDown_cpreStar_eq S₀ hjp).symm
      _ = A.cpreDown i (A.cpreStar S₀) := (A.cpreDown_eq_of_iactPure_eq heq _).symm
      _ ≤ A.cpreDown i T := A.cpreDown_mono i ih.1

/-- **Order-independence of `cpre*` (`main.tex:148-150`)**: starting from `S₀` and iterating
`cpre_i` in *any* order over a pure-sufficient set `E` of inputs, once a common fixed point of
all `i ∈ E` is reached, that fixed point equals `cpre*(S₀)`. -/
theorem SymbolicBuchi.cpre_seq_eq_cpreStar {I O Q : Type*} (A : SymbolicBuchi I O Q)
    {k : ℕ} {E : Set (InputExpr I)} {S₀ S : LowerSet (Vec Q k)}
    (hE : A.IsSufficientInputsPure E) (hreach : CpreReachable A E S₀ S)
    (hfix : ∀ i ∈ E, A.cpreDown i S = S) :
    S = A.cpreStar S₀ := by
  have hvalid : ∀ i ∈ E, A.IsValidInputPure i := (A.isSufficientInputsPure_iff.mp hE).1
  rcases A.cpreStar_le_of_cpreReachable hvalid hreach with ⟨hlo, hhi⟩
  apply le_antisymm _ hlo
  refine A.le_cpreStar hhi fun j hjp ↦ ?_
  have hmem : A.iactPure j ∈ A.iactPure '' E := by
    rw [(A.isSufficientInputsPure_iff.mp hE).2]
    exact ⟨j, hjp, rfl⟩
  rcases hmem with ⟨i, hiE, heq⟩
  rw [← A.cpreDown_eq_of_iactPure_eq heq S, hfix i hiE]

/-- Corollary: `IsSufficientInputs` (with respect to `iact`) also guarantees order-independent
stabilization to `cpre*(S₀)`. -/
theorem SymbolicBuchi.cpre_seq_eq_cpreStar_of_iact {I O Q : Type*} (A : SymbolicBuchi I O Q)
    {k : ℕ} {E : Set (InputExpr I)} {S₀ S : LowerSet (Vec Q k)}
    (hE : A.IsSufficientInputs E) (hreach : CpreReachable A E S₀ S)
    (hfix : ∀ i ∈ E, A.cpreDown i S = S) :
    S = A.cpreStar S₀ := by
  have hvalid : ∀ i ∈ E, A.IsValidInput i := (A.isSufficientInputs_iff.mp hE).1
  have hbounds : ∀ {R : LowerSet (Vec Q k)},
      CpreReachable A E S₀ R → A.cpreStar S₀ ≤ R ∧ R ≤ S₀ := by
    intro R hr
    induction hr with
    | refl => exact ⟨A.cpreStar_le S₀, le_rfl⟩
    | @step T i _ hi ih =>
      rcases A.isValidInput_iff.mp (hvalid i hi) with ⟨j, hjp, heq⟩
      refine ⟨?_, le_trans (A.cpreDown_le i T) ih.2⟩
      calc A.cpreStar S₀ = A.cpreDown j (A.cpreStar S₀) := (A.cpreDown_cpreStar_eq S₀ hjp).symm
        _ = A.cpreDown i (A.cpreStar S₀) := (A.cpreDown_eq_of_iact_eq heq _).symm
        _ ≤ A.cpreDown i T := A.cpreDown_mono i ih.1
  rcases hbounds hreach with ⟨hlo, hhi⟩
  apply le_antisymm _ hlo
  refine A.le_cpreStar hhi fun j hjp ↦ ?_
  have hmem : A.iact j ∈ A.iact '' E := by
    rw [(A.isSufficientInputs_iff.mp hE).2]
    exact ⟨j, hjp, rfl⟩
  rcases hmem with ⟨i, hiE, heq⟩
  rw [← A.cpreDown_eq_of_iact_eq heq S, hfix i hiE]

/-- One round-robin sweep applying `cpreDown i` for every input `i` in `E` (`main.tex:499-500`). -/
noncomputable def SymbolicBuchi.cpreSweep {I O Q : Type*} (A : SymbolicBuchi I O Q)
    {k : ℕ} (E : List (InputExpr I)) (S : LowerSet (Vec Q k)) : LowerSet (Vec Q k) :=
  E.foldl (fun T i ↦ A.cpreDown i T) S

private theorem cpreSweep_le {I O Q : Type*} (A : SymbolicBuchi I O Q) {k : ℕ}
    (E : List (InputExpr I)) (S : LowerSet (Vec Q k)) :
    A.cpreSweep E S ≤ S := by
  induction E generalizing S with
  | nil => exact le_rfl
  | cons i tl ih =>
    simp only [SymbolicBuchi.cpreSweep, List.foldl_cons]
    exact le_trans (ih (A.cpreDown i S)) (A.cpreDown_le i S)

private theorem cpreSweep_reachable {I O Q : Type*} (A : SymbolicBuchi I O Q) {k : ℕ}
    {Eset : Set (InputExpr I)} (E : List (InputExpr I)) (hsub : ∀ i ∈ E, i ∈ Eset)
    {S₀ S : LowerSet (Vec Q k)} (hreach : CpreReachable A Eset S₀ S) :
    CpreReachable A Eset S₀ (A.cpreSweep E S) := by
  induction E generalizing S with
  | nil => exact hreach
  | cons i tl ih =>
    simp only [SymbolicBuchi.cpreSweep, List.foldl_cons]
    exact ih (fun j hj ↦ hsub j (List.mem_cons_of_mem i hj))
      (CpreReachable.step hreach (hsub i List.mem_cons_self))

private theorem cpreSweep_eq_self_iff {I O Q : Type*} (A : SymbolicBuchi I O Q) {k : ℕ}
    (E : List (InputExpr I)) (S : LowerSet (Vec Q k)) :
    A.cpreSweep E S = S ↔ ∀ i ∈ E, A.cpreDown i S = S := by
  constructor
  · intro heq
    induction E generalizing S with
    | nil => intro i hi; exact (List.not_mem_nil hi).elim
    | cons i tl ih =>
      have heq' : A.cpreSweep tl (A.cpreDown i S) = S := by
        simpa [SymbolicBuchi.cpreSweep, List.foldl_cons] using heq
      have hle : A.cpreSweep tl (A.cpreDown i S) ≤ A.cpreDown i S := cpreSweep_le A tl _
      have hi_eq : A.cpreDown i S = S :=
        le_antisymm (A.cpreDown_le i S) (le_trans (le_of_eq heq'.symm) hle)
      rw [hi_eq] at heq'
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact hi_eq
      · exact ih S heq' j hj
  · intro hall
    induction E with
    | nil => rfl
    | cons i tl ih =>
      simp only [SymbolicBuchi.cpreSweep, List.foldl_cons, hall i List.mem_cons_self]
      exact ih fun j hj ↦ hall j (List.mem_cons_of_mem i hj)

/-- Cardinality of a downset as a subset of the finite vector space `Vec Q k`. -/
noncomputable def downsetCard {Q : Type*} [Fintype Q] {k : ℕ} (S : LowerSet (Vec Q k)) : ℕ := by
  classical
  exact (Finset.univ.filter (fun v : Vec Q k ↦ v ∈ S)).card

/-- Strict monotonicity of `downsetCard`. -/
theorem downsetCard_lt_of_lt {Q : Type*} [Fintype Q] {k : ℕ}
    {S T : LowerSet (Vec Q k)} (h : S < T) :
    downsetCard S < downsetCard T := by
  classical
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun v hv ↦ ?_, fun heq ↦ ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    exact (le_of_lt h) hv
  · apply ne_of_lt h
    ext v
    have hmem : v ∈ Finset.univ.filter (fun w : Vec Q k ↦ w ∈ S) ↔
        v ∈ Finset.univ.filter (fun w : Vec Q k ↦ w ∈ T) := by rw [heq]
    simpa using hmem

/-- Upper bound `downsetCard S ≤ (k + 2) ^ |Q|`. -/
theorem downsetCard_le_pow {Q : Type*} [Fintype Q] {k : ℕ} (S : LowerSet (Vec Q k)) :
    downsetCard S ≤ (k + 2) ^ Fintype.card Q := by
  classical
  have hcard_eq : Fintype.card (Vec Q k) = (k + 2) ^ Fintype.card Q := by
    rw [Fintype.card_fun, BoundedVal.card]
  rw [← hcard_eq]
  simpa [downsetCard] using Finset.card_filter_le (Finset.univ : Finset (Vec Q k)) _

/-- Round-robin execution of Algorithm 1 (`main_algo`, `main.tex:281-305, 499-500`) with step
budget `fuel`. -/
noncomputable def SymbolicBuchi.roundRobinFixpoint {I O Q : Type*} (A : SymbolicBuchi I O Q)
    {k : ℕ} (E : List (InputExpr I)) : ℕ → LowerSet (Vec Q k) → LowerSet (Vec Q k)
  | 0, S => S
  | fuel + 1, S => by
    classical
    exact if A.cpreSweep E S = S then S else A.roundRobinFixpoint E fuel (A.cpreSweep E S)

/-- **Termination and exact correctness of Algorithm 1 under round-robin picking
(`main_algo`, `main.tex:281-305, 499-500`)**: for finite `Q`, `0 < k`, and any sufficient list `E`
of inputs, running `roundRobinFixpoint` from `safe_k` with budget `(k + 2) ^ Fintype.card Q`
terminates at `cpre*(safe_k)` and decides `BackwardRealizability A k`. -/
theorem SymbolicBuchi.roundRobinAlgo_correct {I O Q : Type*} [Fintype Q]
    (A : SymbolicBuchi I O Q) {k : ℕ} (hk : 0 < k) (E : List (InputExpr I))
    (hE : A.IsSufficientInputsPure {i | i ∈ E}) :
    let S := A.roundRobinFixpoint E ((k + 2) ^ Fintype.card Q) (safeSet Q k)
    S = A.cpreStar (safeSet Q k) ∧
      ((∃ v ∈ S, 0 ≤ (v A.init).val) ↔ A.BackwardRealizability k) := by
  classical
  have hloop : ∀ (n : ℕ) (S : LowerSet (Vec Q k)),
      downsetCard S ≤ n →
      CpreReachable A {i | i ∈ E} (safeSet Q k) S →
      A.roundRobinFixpoint E n S = A.cpreStar (safeSet Q k) := by
    intro n
    induction n with
    | zero =>
      intro S hcard hreach
      have hempty : S = ⊥ := by
        ext v
        change v ∈ S ↔ False
        simp only [iff_false]
        intro hv
        have hpos : 0 < downsetCard S := Finset.card_pos.mpr ⟨v, by simp [hv]⟩
        omega
      have hfix : ∀ i ∈ E, A.cpreDown i S = S := by
        intro i _
        rw [hempty]
        exact le_antisymm (A.cpreDown_le i ⊥) bot_le
      exact A.cpre_seq_eq_cpreStar hE hreach hfix
    | succ m ih =>
      intro S hcard hreach
      simp only [SymbolicBuchi.roundRobinFixpoint]
      by_cases hfix : A.cpreSweep E S = S
      · simp only [hfix, ↓reduceIte]
        exact A.cpre_seq_eq_cpreStar hE hreach ((cpreSweep_eq_self_iff A E S).mp hfix)
      · simp only [hfix, ↓reduceIte]
        have hlt : A.cpreSweep E S < S := lt_of_le_of_ne (cpreSweep_le A E S) hfix
        have hcard' : downsetCard (A.cpreSweep E S) ≤ m :=
          Nat.lt_succ_iff.mp (lt_of_lt_of_le (downsetCard_lt_of_lt hlt) hcard)
        exact ih (A.cpreSweep E S) hcard' (cpreSweep_reachable A E (fun _ h ↦ h) hreach)
  have hcard_eq : Fintype.card (Vec Q k) = (k + 2) ^ Fintype.card Q := by
    rw [Fintype.card_fun, BoundedVal.card]
  have hcard0 : downsetCard (safeSet Q k) ≤ (k + 2) ^ Fintype.card Q := by
    rw [← hcard_eq]
    simpa [downsetCard] using Finset.card_filter_le (Finset.univ : Finset (Vec Q k)) _
  have hS : A.roundRobinFixpoint E ((k + 2) ^ Fintype.card Q) (safeSet Q k) =
      A.cpreStar (safeSet Q k) :=
    hloop ((k + 2) ^ Fintype.card Q) (safeSet Q k) hcard0 CpreReachable.refl
  refine ⟨hS, ?_⟩
  rw [hS, A.backwardRealizability_iff]
  exact ⟨fun h ↦ ⟨hk, h⟩, fun h ↦ h.2⟩

/-- Abstract input-action picker loop for Algorithm 1 (`main_algo`, `main.tex:298-303, 501-505`),
parameterized by an arbitrary picker `pick : LowerSet (Vec Q k) → Option (InputExpr I)`. -/
noncomputable def SymbolicBuchi.criticalPickerFixpoint {I O Q : Type*} (A : SymbolicBuchi I O Q)
    {k : ℕ} (pick : LowerSet (Vec Q k) → Option (InputExpr I)) :
    ℕ → LowerSet (Vec Q k) → LowerSet (Vec Q k)
  | 0, S => S
  | fuel + 1, S =>
    match pick S with
    | none => S
    | some i => A.criticalPickerFixpoint pick fuel (A.cpreDown i S)

/-- **Termination and exact correctness of Algorithm 1 under any critical-input picker
(`main_algo`, `main.tex:281-312, 495-506`)**: if `pick S = some i` always returns a critical input
`i ∈ E` strictly shrinking `S` (`cpre_i(S) < S`), and `pick S = none` implies `S` is a fixed point
for every `i ∈ E`, then `criticalPickerFixpoint` terminates in at most `(k + 2) ^ Fintype.card Q`
steps at `cpre*(safe_k)` and decides `BackwardRealizability A k`. -/
theorem SymbolicBuchi.criticalPickerLoop_correct {I O Q : Type*} [Fintype Q]
    (A : SymbolicBuchi I O Q) {k : ℕ} (hk : 0 < k) (E : Set (InputExpr I))
    (hE : A.IsSufficientInputsPure E) (pick : LowerSet (Vec Q k) → Option (InputExpr I))
    (hpick_some : ∀ S i, pick S = some i → i ∈ E ∧ A.cpreDown i S < S)
    (hpick_none : ∀ S, pick S = none → ∀ i ∈ E, A.cpreDown i S = S) :
    let S := A.criticalPickerFixpoint pick ((k + 2) ^ Fintype.card Q) (safeSet Q k)
    S = A.cpreStar (safeSet Q k) ∧
      ((∃ v ∈ S, 0 ≤ (v A.init).val) ↔ A.BackwardRealizability k) := by
  classical
  have hloop : ∀ (n : ℕ) (S : LowerSet (Vec Q k)),
      downsetCard S ≤ n →
      CpreReachable A E (safeSet Q k) S →
      A.criticalPickerFixpoint pick n S = A.cpreStar (safeSet Q k) := by
    intro n
    induction n with
    | zero =>
      intro S hcard hreach
      have hempty : S = ⊥ := by
        ext v
        change v ∈ S ↔ False
        simp only [iff_false]
        intro hv
        have hpos : 0 < downsetCard S := Finset.card_pos.mpr ⟨v, by simp [hv]⟩
        omega
      have hfix : ∀ i ∈ E, A.cpreDown i S = S := by
        intro i _
        rw [hempty]
        exact le_antisymm (A.cpreDown_le i ⊥) bot_le
      exact A.cpre_seq_eq_cpreStar hE hreach hfix
    | succ m ih =>
      intro S hcard hreach
      simp only [SymbolicBuchi.criticalPickerFixpoint]
      cases hp : pick S with
      | none =>
        exact A.cpre_seq_eq_cpreStar hE hreach (hpick_none S hp)
      | some i =>
        rcases hpick_some S i hp with ⟨hiE, hlt⟩
        have hcard' : downsetCard (A.cpreDown i S) ≤ m :=
          Nat.lt_succ_iff.mp (lt_of_lt_of_le (downsetCard_lt_of_lt hlt) hcard)
        exact ih (A.cpreDown i S) hcard' (CpreReachable.step hreach hiE)
  have hcard_eq : Fintype.card (Vec Q k) = (k + 2) ^ Fintype.card Q := by
    rw [Fintype.card_fun, BoundedVal.card]
  have hcard0 : downsetCard (safeSet Q k) ≤ (k + 2) ^ Fintype.card Q := by
    rw [← hcard_eq]
    simpa [downsetCard] using Finset.card_filter_le (Finset.univ : Finset (Vec Q k)) _
  have hS : A.criticalPickerFixpoint pick ((k + 2) ^ Fintype.card Q) (safeSet Q k) =
      A.cpreStar (safeSet Q k) :=
    hloop ((k + 2) ^ Fintype.card Q) (safeSet Q k) hcard0 CpreReachable.refl
  refine ⟨hS, ?_⟩
  rw [hS, A.backwardRealizability_iff]
  exact ⟨fun h ↦ ⟨hk, h⟩, fun h ↦ h.2⟩

/-! ## Section 4.1 & 4.2: Reachability, Preprocessing, and Bounded/Boolean States -/

/-- Underlying directed transition edge `p → q` with a satisfiable IO label. -/
def SymbolicBuchi.GraphEdge {I O Q : Type*} (A : SymbolicBuchi I O Q) (p q : Q) : Prop :=
  ∃ y : IOExpr I O, (p, y, q) ∈ A.transitions ∧ y.Nonempty

/-- Characterization of `GraphEdge`. -/
theorem SymbolicBuchi.graphEdge_iff {I O Q : Type*} (A : SymbolicBuchi I O Q) {p q : Q} :
    A.GraphEdge p q ↔ ∃ y : IOExpr I O, (p, y, q) ∈ A.transitions ∧ y.Nonempty := by rfl

/-- Reflexive-transitive reachability in the underlying graph of `A`. -/
def SymbolicBuchi.Reachable {I O Q : Type*} (A : SymbolicBuchi I O Q) (p q : Q) : Prop :=
  Relation.ReflTransGen A.GraphEdge p q

/-- A state lies in a nontrivial strongly connected component iff it has a nonempty cycle back to
itself (`main.tex:332-333`). -/
def SymbolicBuchi.InNontrivialSCC {I O Q : Type*} (A : SymbolicBuchi I O Q) (q : Q) : Prop :=
  Relation.TransGen A.GraphEdge q q

/-- A state is *bounded* if it cannot be reached from any Büchi state lying in a nontrivial
strongly connected component (`main.tex:331-333`). -/
def SymbolicBuchi.IsBoundedState {I O Q : Type*} (A : SymbolicBuchi I O Q) (q : Q) : Prop :=
  ¬ ∃ b ∈ A.buchi, A.InNontrivialSCC b ∧ A.Reachable b q

/-- Automaton obtained by removing all states unreachable from `A.init` (`main.tex:321-326`). -/
def SymbolicBuchi.restrictReachable {I O Q : Type*} (A : SymbolicBuchi I O Q) :
    SymbolicBuchi I O {q : Q // A.Reachable A.init q} where
  init := ⟨A.init, Relation.ReflTransGen.refl⟩
  transitions := {t | (t.1.1, t.2.1, t.2.2.1) ∈ A.transitions}
  buchi := {q | q.1 ∈ A.buchi}

/-- Removing states unreachable from `q₀` preserves the Büchi language (`main.tex:321-325`). -/
theorem SymbolicBuchi.restrictReachable_language {I O Q : Type*} (A : SymbolicBuchi I O Q) :
    ωAcceptor.language A.restrictReachable.toBuchi = ωAcceptor.language A.toBuchi := by
  ext ws
  change (∃ ss, A.restrictReachable.toBuchi.Run ws ss ∧
      ∃ᶠ k in Filter.atTop, ss k ∈ A.restrictReachable.toBuchi.accept) ↔
    (∃ ss, A.toBuchi.Run ws ss ∧ ∃ᶠ k in Filter.atTop, ss k ∈ A.toBuchi.accept)
  simp only [SymbolicBuchi.toBuchi_accept]; constructor
  · rintro ⟨ss, hrun, hinf⟩; refine ⟨ss.map Subtype.val, ⟨?_, fun n ↦ ?_⟩, hinf⟩
    · have h0 := hrun.start
      simp only [SymbolicBuchi.toBuchi_start, Set.mem_singleton_iff] at h0 ⊢
      exact congrArg Subtype.val h0
    · rcases A.restrictReachable.toBuchi_tr_iff.mp (hrun.trans n) with ⟨y, htr, hwy⟩
      exact A.toBuchi_tr_iff.mpr ⟨y, htr, hwy⟩
  · rintro ⟨ss, hrun, hinf⟩
    have h0 : ss 0 = A.init := Set.mem_singleton_iff.mp (by simpa using hrun.start)
    have hreach : ∀ n, A.Reachable A.init (ss n) := fun n ↦ by
      induction n with
      | zero => rw [h0]; exact .refl
      | succ m ih =>
        rcases A.toBuchi_tr_iff.mp (hrun.trans m) with ⟨y, htr, hwy⟩
        exact .tail ih ⟨y, htr, ⟨ws m, hwy⟩⟩
    refine ⟨⟨fun n ↦ ⟨ss n, hreach n⟩⟩, ⟨?_, fun n ↦ ?_⟩, hinf⟩
    · simp only [SymbolicBuchi.toBuchi_start, Set.mem_singleton_iff]; exact Subtype.ext h0
    · rcases A.toBuchi_tr_iff.mp (hrun.trans n) with ⟨y, htr, hwy⟩
      exact A.restrictReachable.toBuchi_tr_iff.mpr ⟨y, htr, hwy⟩

/-- Removing states unreachable from `q₀` preserves `BackwardRealizability` for every `k`. -/
theorem SymbolicBuchi.restrictReachable_backwardRealizability {I O Q : Type*}
    (A : SymbolicBuchi I O Q) (k : ℕ) :
    A.restrictReachable.BackwardRealizability k ↔ A.BackwardRealizability k := by
  let R := {q : Q // A.Reachable A.init q}
  let res : Vec Q k → Vec R k := fun v p ↦ v p.1
  let extVec : Vec R k → Vec Q k := by
    classical exact fun v q ↦ if h : A.Reachable A.init q then v ⟨q, h⟩ else ⊥
  have hioact_sub : ∀ (x : IOExpr I O) (p : R) (q : Q), (p.1, q) ∈ A.ioact x →
      ∃ hq : A.Reachable A.init q, (p, ⟨q, hq⟩) ∈ A.restrictReachable.ioact x := by
    intro x p q hpq; rcases A.mem_ioact_iff.mp hpq with ⟨y, htr, hc⟩
    rcases compatible_iff.mp hc with ⟨w, hwx, hwy⟩
    exact ⟨.tail p.2 ⟨y, htr, ⟨w, hwy⟩⟩,
      A.restrictReachable.mem_ioact_iff.mpr ⟨y, htr, compatible_iff.mpr ⟨w, hwx, hwy⟩⟩⟩
  rw [A.restrictReachable.backwardRealizability_iff, A.backwardRealizability_iff]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨v, hv, hv0⟩
    let T : LowerSet (Vec Q k) :=
      lowerClosure (extVec '' (A.restrictReachable.cpreStar (safeSet R k) : _))
    have hT_le : T ≤ A.cpreStar (safeSet Q k) := by
      refine A.le_cpreStar (by rw [safeSet_eq_top]; exact le_top) fun i hi u hu ↦ ?_
      rcases mem_lowerClosure.mp hu with ⟨_, ⟨w, hwS, rfl⟩, huw⟩
      rw [← A.restrictReachable.cpreDown_cpreStar_eq _ hi] at hwS
      rcases A.restrictReachable.mem_cpreDown_iff.mp hwS with ⟨_, x, hxp, hix, w', hw'S, hww'⟩
      refine A.mem_cpreDown_iff.mpr ⟨hu, x, hxp, hix, extVec w',
        subset_lowerClosure ⟨w', hw'S, rfl⟩, le_trans huw fun p ↦ ?_⟩
      classical by_cases hp : A.Reachable A.init p
      · simp only [extVec, hp, ↓reduceDIte]; rw [A.bwdVec_eq_bwdAction, A.le_bwdAction_iff]
        intro q hpq; rcases hioact_sub x ⟨p, hp⟩ q hpq with ⟨hq, hpq'⟩
        simp only [hq, ↓reduceDIte]; rw [A.restrictReachable.bwdVec_eq_bwdAction] at hww'
        exact (A.restrictReachable.le_bwdAction_iff.mp (hww' ⟨p, hp⟩)) ⟨q, hq⟩ hpq'
      · simp only [extVec, hp, ↓reduceDIte]; exact bot_le
    refine ⟨extVec v, hT_le (subset_lowerClosure ⟨v, hv, rfl⟩), ?_⟩
    classical have hinit : A.Reachable A.init A.init := .refl
    simpa [extVec, hinit, SymbolicBuchi.restrictReachable] using hv0
  · rintro ⟨v, hv, hv0⟩
    let T : LowerSet (Vec R k) := lowerClosure (res '' (A.cpreStar (safeSet Q k) : _))
    have hT_le : T ≤ A.restrictReachable.cpreStar (safeSet R k) := by
      refine A.restrictReachable.le_cpreStar (by rw [safeSet_eq_top]; exact le_top)
        fun i hi u hu ↦ ?_
      rcases mem_lowerClosure.mp hu with ⟨_, ⟨w, hwS, rfl⟩, huw⟩
      rw [← A.cpreDown_cpreStar_eq _ hi] at hwS
      rcases A.mem_cpreDown_iff.mp hwS with ⟨_, x, hxp, hix, w', hw'S, hww'⟩
      refine A.restrictReachable.mem_cpreDown_iff.mpr ⟨hu, x, hxp, hix, res w',
        subset_lowerClosure ⟨w', hw'S, rfl⟩, le_trans huw fun p ↦ ?_⟩
      rw [A.restrictReachable.bwdVec_eq_bwdAction, A.restrictReachable.le_bwdAction_iff]
      intro q hpq; rcases A.restrictReachable.mem_ioact_iff.mp hpq with ⟨y, htr, hc⟩
      rw [A.bwdVec_eq_bwdAction] at hww'
      exact (A.le_bwdAction_iff.mp (hww' p.1)) q.1 (A.mem_ioact_iff.mpr ⟨y, htr, hc⟩)
    exact ⟨res v, hT_le (subset_lowerClosure ⟨v, hv, rfl⟩), hv0⟩

/-- A state `q` can reach some Büchi state (`main.tex:291, 321-326`). -/
def SymbolicBuchi.CanReachBuchi {I O Q : Type*} (A : SymbolicBuchi I O Q) (q : Q) : Prop :=
  ∃ b ∈ A.buchi, A.Reachable q b

/-- Characterization of `CanReachBuchi`. -/
theorem SymbolicBuchi.canReachBuchi_iff {I O Q : Type*} (A : SymbolicBuchi I O Q) {q : Q} :
    A.CanReachBuchi q ↔ ∃ b ∈ A.buchi, A.Reachable q b := by rfl

/-- If `A.init` cannot reach any Büchi state, the Büchi language of `A` is empty. -/
theorem SymbolicBuchi.language_eq_empty_of_not_canReachBuchi {I O Q : Type*}
    (A : SymbolicBuchi I O Q) (hnot : ¬ A.CanReachBuchi A.init) :
    (ωAcceptor.language A.toBuchi).toSet = ∅ := by
  ext ws; simp only [Set.mem_empty_iff_false, iff_false]; rintro ⟨ss, hrun, hinf⟩
  rw [SymbolicBuchi.toBuchi_accept, Filter.frequently_atTop] at hinf
  rcases hinf 0 with ⟨n, _, hnB⟩
  have h0 : ss 0 = A.init := Set.mem_singleton_iff.mp (by simpa using hrun.start)
  have hreach : ∀ m, A.Reachable A.init (ss m) := fun m ↦ by
    induction m with
    | zero => rw [h0]; exact .refl
    | succ k ih =>
      rcases A.toBuchi_tr_iff.mp (hrun.trans k) with ⟨y, htr, hwy⟩
      exact .tail ih ⟨y, htr, ⟨ws k, hwy⟩⟩
  exact hnot ⟨ss n, hnB, hreach n⟩

/-- If `A.init` cannot reach any Büchi state, `A.BackwardRealizability k` holds for all `k > 0`. -/
theorem SymbolicBuchi.backwardRealizability_of_not_canReachBuchi {I O Q : Type*}
    (A : SymbolicBuchi I O Q) (hnot : ¬ A.CanReachBuchi A.init) {k : ℕ} (hk : 0 < k) :
    A.BackwardRealizability k := by
  classical
  let v₀ : Vec Q k := fun q ↦ if A.CanReachBuchi q then ⊥ else ⊤
  have hT_le : lowerClosure {v₀} ≤ A.cpreStar (safeSet Q k) := by
    refine A.le_cpreStar (by rw [safeSet_eq_top]; exact le_top) fun i hi u hu ↦ ?_
    rcases isPureInput_iff.mp hi with ⟨α, rfl⟩
    let x : IOExpr I O := {(α, fun _ ↦ false)}
    have hv0_le : v₀ ≤ A.bwdVec v₀ x := fun p ↦ by
      by_cases hp : A.CanReachBuchi p
      · simp only [v₀, hp, ↓reduceIte]; exact bot_le
      · simp only [v₀, hp, ↓reduceIte]; rw [A.bwdVec_eq_bwdAction, A.le_bwdAction_iff]
        intro q hpq; rcases A.mem_ioact_iff.mp hpq with ⟨y, htr, hc⟩
        rcases compatible_iff.mp hc with ⟨w, _, hwy⟩
        have hedge : A.GraphEdge p q := ⟨y, htr, ⟨w, hwy⟩⟩
        have hq : ¬ A.CanReachBuchi q := fun ⟨b, hb, h⟩ ↦ hp ⟨b, hb, .head hedge h⟩
        have hqB : q ∉ A.buchi := fun h ↦ hp ⟨q, h, .single hedge⟩
        simp [hq, hqB]
    rcases mem_lowerClosure.mp hu with ⟨_, rfl, huv₀⟩
    exact A.mem_cpreDown_iff.mpr ⟨hu, x, isPureIO_iff.mpr ⟨(α, fun _ ↦ false), rfl⟩,
      inputCompatibleIO_singleton.mpr (Set.mem_singleton α), v₀, subset_lowerClosure rfl,
      le_trans huv₀ hv0_le⟩
  rw [A.backwardRealizability_iff]
  exact ⟨hk, v₀, hT_le (subset_lowerClosure rfl), by simp [v₀, hnot, BoundedVal.top_val]⟩

/-- Dead-state removal preprocessing (`main.tex:291, 321-326`): restrict `A` to states that can
reach at least one Büchi state. -/
def SymbolicBuchi.restrictCanReachBuchi {I O Q : Type*} (A : SymbolicBuchi I O Q)
    (hinit : A.CanReachBuchi A.init) : SymbolicBuchi I O {q : Q // A.CanReachBuchi q} where
  init := ⟨A.init, hinit⟩
  transitions := {t | (t.1.1, t.2.1, t.2.2.1) ∈ A.transitions}
  buchi := {q | q.1 ∈ A.buchi}

/-- Removing states unable to reach any Büchi state preserves the Büchi language. -/
theorem SymbolicBuchi.restrictCanReachBuchi_language {I O Q : Type*} (A : SymbolicBuchi I O Q)
    (hinit : A.CanReachBuchi A.init) :
    ωAcceptor.language (A.restrictCanReachBuchi hinit).toBuchi = ωAcceptor.language A.toBuchi := by
  ext ws
  change (∃ ss, (A.restrictCanReachBuchi hinit).toBuchi.Run ws ss ∧
      ∃ᶠ k in Filter.atTop, ss k ∈ (A.restrictCanReachBuchi hinit).toBuchi.accept) ↔
    (∃ ss, A.toBuchi.Run ws ss ∧ ∃ᶠ k in Filter.atTop, ss k ∈ A.toBuchi.accept)
  simp only [SymbolicBuchi.toBuchi_accept]; constructor
  · rintro ⟨ss, hrun, hinf⟩; refine ⟨ss.map Subtype.val, ⟨?_, fun n ↦ ?_⟩, hinf⟩
    · have h0 := hrun.start
      simp only [SymbolicBuchi.toBuchi_start, Set.mem_singleton_iff] at h0 ⊢
      exact congrArg Subtype.val h0
    · rcases (A.restrictCanReachBuchi hinit).toBuchi_tr_iff.mp (hrun.trans n) with ⟨y, htr, hwy⟩
      exact A.toBuchi_tr_iff.mpr ⟨y, htr, hwy⟩
  · rintro ⟨ss, hrun, hinf⟩
    have h0 : ss 0 = A.init := Set.mem_singleton_iff.mp (by simpa using hrun.start)
    have hreach : ∀ n m, n ≤ m → A.Reachable (ss n) (ss m) := fun n m hnm ↦ by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
      induction d with
      | zero => rw [Nat.add_zero]; exact .refl
      | succ k ih =>
        rcases A.toBuchi_tr_iff.mp (hrun.trans (n + k)) with ⟨y, htr, hwy⟩
        exact .tail (ih (by omega)) (by simpa [Nat.add_assoc] using ⟨y, htr, ⟨ws (n + k), hwy⟩⟩)
    have hcan : ∀ n, A.CanReachBuchi (ss n) := fun n ↦
      let ⟨m, hnm, hmB⟩ := (Filter.frequently_atTop.mp hinf) n; ⟨ss m, hmB, hreach n m hnm⟩
    refine ⟨⟨fun n ↦ ⟨ss n, hcan n⟩⟩, ⟨?_, fun n ↦ ?_⟩, hinf⟩
    · simp only [SymbolicBuchi.toBuchi_start, Set.mem_singleton_iff,
        SymbolicBuchi.restrictCanReachBuchi]; exact Subtype.ext h0
    · rcases A.toBuchi_tr_iff.mp (hrun.trans n) with ⟨y, htr, hwy⟩
      exact (A.restrictCanReachBuchi hinit).toBuchi_tr_iff.mpr ⟨y, htr, hwy⟩

/-- Removing states unable to reach any Büchi state preserves `BackwardRealizability`. -/
theorem SymbolicBuchi.restrictCanReachBuchi_backwardRealizability {I O Q : Type*}
    (A : SymbolicBuchi I O Q) (hinit : A.CanReachBuchi A.init) (k : ℕ) :
    (A.restrictCanReachBuchi hinit).BackwardRealizability k ↔ A.BackwardRealizability k := by
  let A' := A.restrictCanReachBuchi hinit; let R := {q : Q // A.CanReachBuchi q}
  let res : Vec Q k → Vec R k := fun v p ↦ v p.1
  let extVec : Vec R k → Vec Q k := by
    classical exact fun v q ↦ if h : A.CanReachBuchi q then v ⟨q, h⟩ else ⊤
  rw [A'.backwardRealizability_iff, A.backwardRealizability_iff]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨v, hv, hv0⟩
    let T : LowerSet (Vec Q k) := lowerClosure (extVec '' (A'.cpreStar (safeSet R k) : _))
    have hT_le : T ≤ A.cpreStar (safeSet Q k) := by
      refine A.le_cpreStar (by rw [safeSet_eq_top]; exact le_top) fun i hi u hu ↦ ?_
      rcases mem_lowerClosure.mp hu with ⟨_, ⟨w, hwS, rfl⟩, huw⟩
      rw [← A'.cpreDown_cpreStar_eq _ hi] at hwS
      rcases A'.mem_cpreDown_iff.mp hwS with ⟨_, x, hxp, hix, w', hw'S, hww'⟩
      refine A.mem_cpreDown_iff.mpr ⟨hu, x, hxp, hix, extVec w',
        subset_lowerClosure ⟨w', hw'S, rfl⟩, le_trans huw fun p ↦ ?_⟩
      classical rw [A.bwdVec_eq_bwdAction, A.le_bwdAction_iff]; intro q hpq
      rcases A.mem_ioact_iff.mp hpq with ⟨y, htr, hc⟩
      rcases compatible_iff.mp hc with ⟨z, _, hzy⟩
      have hedge : A.GraphEdge p q := ⟨y, htr, ⟨z, hzy⟩⟩
      by_cases hp : A.CanReachBuchi p
      · simp only [extVec, hp, ↓reduceDIte]
        by_cases hq : A.CanReachBuchi q
        · simp only [hq, ↓reduceDIte]; rw [A'.bwdVec_eq_bwdAction] at hww'
          exact (A'.le_bwdAction_iff.mp (hww' ⟨p, hp⟩)) ⟨q, hq⟩
            (A'.mem_ioact_iff.mpr ⟨y, htr, hc⟩)
        · have hqB : q ∉ A.buchi := fun hqb ↦ hq ⟨q, hqb, .refl⟩; simp [hq, hqB]
      · have hq : ¬ A.CanReachBuchi q := fun ⟨b, hb, h⟩ ↦ hp ⟨b, hb, .head hedge h⟩
        have hqB : q ∉ A.buchi := fun h ↦ hp ⟨q, h, .single hedge⟩; simp [extVec, hp, hq, hqB]
    refine ⟨extVec v, hT_le (subset_lowerClosure ⟨v, hv, rfl⟩), ?_⟩
    classical simpa [extVec, hinit, A', SymbolicBuchi.restrictCanReachBuchi] using hv0
  · rintro ⟨v, hv, hv0⟩
    let T : LowerSet (Vec R k) := lowerClosure (res '' (A.cpreStar (safeSet Q k) : _))
    have hT_le : T ≤ A'.cpreStar (safeSet R k) := by
      refine A'.le_cpreStar (by rw [safeSet_eq_top]; exact le_top) fun i hi u hu ↦ ?_
      rcases mem_lowerClosure.mp hu with ⟨_, ⟨w, hwS, rfl⟩, huw⟩
      rw [← A.cpreDown_cpreStar_eq _ hi] at hwS
      rcases A.mem_cpreDown_iff.mp hwS with ⟨_, x, hxp, hix, w', hw'S, hww'⟩
      refine A'.mem_cpreDown_iff.mpr ⟨hu, x, hxp, hix, res w',
        subset_lowerClosure ⟨w', hw'S, rfl⟩, le_trans huw fun p ↦ ?_⟩
      rw [A'.bwdVec_eq_bwdAction, A'.le_bwdAction_iff]; intro q hpq
      rcases A'.mem_ioact_iff.mp hpq with ⟨y, htr, hc⟩; rw [A.bwdVec_eq_bwdAction] at hww'
      exact (A.le_bwdAction_iff.mp (hww' p.1)) q.1 (A.mem_ioact_iff.mpr ⟨y, htr, hc⟩)
    exact ⟨res v, hT_le (subset_lowerClosure ⟨v, hv, rfl⟩), hv0⟩

/-- Automaton obtained by retaining only Büchi states that lie in a nontrivial SCC
(`main.tex:331-333`). -/
def SymbolicBuchi.trimNonSCCBuchi {I O Q : Type*} (A : SymbolicBuchi I O Q) :
    SymbolicBuchi I O Q where
  init := A.init
  transitions := A.transitions
  buchi := {q ∈ A.buchi | A.InNontrivialSCC q}

/-- Trimming transient (non-SCC) Büchi states leaves the Büchi language of a finite-state
automaton unchanged. -/
theorem SymbolicBuchi.trimNonSCCBuchi_language {I O Q : Type*} [Finite Q]
    (A : SymbolicBuchi I O Q) :
    ωAcceptor.language A.trimNonSCCBuchi.toBuchi = ωAcceptor.language A.toBuchi := by
  ext ws
  change (∃ ss, A.trimNonSCCBuchi.toBuchi.Run ws ss ∧
      ∃ᶠ k in Filter.atTop, ss k ∈ A.trimNonSCCBuchi.toBuchi.accept) ↔
    (∃ ss, A.toBuchi.Run ws ss ∧ ∃ᶠ k in Filter.atTop, ss k ∈ A.toBuchi.accept)
  simp only [SymbolicBuchi.toBuchi_accept]
  have hrun_iff : ∀ ss, A.trimNonSCCBuchi.toBuchi.Run ws ss ↔ A.toBuchi.Run ws ss := by
    intro ss
    constructor
    · intro h
      refine ⟨?_, fun n ↦ A.toBuchi_tr_iff.mpr (A.trimNonSCCBuchi.toBuchi_tr_iff.mp (h.trans n))⟩
      simpa [SymbolicBuchi.toBuchi_start, SymbolicBuchi.trimNonSCCBuchi] using h.start
    · intro h
      refine ⟨?_, fun n ↦ A.trimNonSCCBuchi.toBuchi_tr_iff.mpr (A.toBuchi_tr_iff.mp (h.trans n))⟩
      simpa [SymbolicBuchi.toBuchi_start, SymbolicBuchi.trimNonSCCBuchi] using h.start
  constructor
  · rintro ⟨ss, hrun, hinf⟩
    exact ⟨ss, (hrun_iff ss).mp hrun, Filter.Frequently.mono hinf fun _ h ↦ h.1⟩
  · rintro ⟨ss, hrun, hinf⟩
    rcases ωSequence.frequently_in_finite_type.mp hinf with ⟨q, hacc, hinf_q⟩
    have hscc : A.InNontrivialSCC q := by
      rcases (Filter.frequently_atTop.mp hinf_q) 0 with ⟨n, _, hn⟩
      rcases (Filter.frequently_atTop.mp hinf_q) (n + 1) with ⟨m, hnm, hm⟩
      have hstep : ∀ d : ℕ, Relation.TransGen A.GraphEdge (ss n) (ss (n + 1 + d)) := by
        intro d
        induction d with
        | zero =>
          rcases A.toBuchi_tr_iff.mp (hrun.trans n) with ⟨y, htr, hwy⟩
          exact Relation.TransGen.single ⟨y, htr, ⟨ws n, hwy⟩⟩
        | succ d ih =>
          rcases A.toBuchi_tr_iff.mp (hrun.trans (n + 1 + d)) with ⟨y, htr, hwy⟩
          exact Relation.TransGen.tail ih ⟨y, htr, ⟨ws (n + 1 + d), hwy⟩⟩
      have hm_eq : n + 1 + (m - (n + 1)) = m := by omega
      have hcycle := hstep (m - (n + 1))
      rw [hm_eq, hn, hm] at hcycle
      exact hcycle
    refine ⟨ss, (hrun_iff ss).mpr hrun, Filter.Frequently.mono hinf_q fun k hk ↦ ?_⟩
    rw [hk]
    exact ⟨hacc, hscc⟩

/-- Bounded states of `A` (`main.tex:331-333`) coincide exactly with states unreachable from any
Büchi state of `A.trimNonSCCBuchi`. -/
theorem SymbolicBuchi.isBoundedState_iff_not_reachable_from_trimBuchi {I O Q : Type*}
    (A : SymbolicBuchi I O Q) (q : Q) :
    A.IsBoundedState q ↔ ¬ ∃ b ∈ A.trimNonSCCBuchi.buchi, A.Reachable b q := by
  change (¬ ∃ b ∈ A.buchi, A.InNontrivialSCC b ∧ A.Reachable b q) ↔ _
  simp only [SymbolicBuchi.trimNonSCCBuchi, Set.mem_ofPred_eq, and_assoc]

/-- Boolean clamp of a bounded value to `{-1, 0}` (`main.tex:220-224`). -/
def boolClamp {k : ℕ} (x : BoundedVal k) : BoundedVal k :=
  if 0 ≤ x.val then BoundedVal.zeroVal k else ⊥

/-- `boolClamp` is monotone. -/
theorem boolClamp_mono {k : ℕ} : Monotone (boolClamp (k := k)) := by
  intro a b hab
  simp only [boolClamp]
  by_cases ha : 0 ≤ a.val
  · have hb : 0 ≤ b.val := le_trans ha hab
    simp [ha, hb]
  · simp [ha]

/-- `boolClamp x ≤ x`. -/
theorem boolClamp_le {k : ℕ} (x : BoundedVal k) : boolClamp x ≤ x := by
  simp only [boolClamp]
  by_cases hx : 0 ≤ x.val
  · simp [hx]
  · simp [hx]

/-- `boolClamp` preserves nonnegativity (`0 ≤ x ↔ 0 ≤ boolClamp x`). -/
theorem boolClamp_nonneg_iff {k : ℕ} (x : BoundedVal k) :
    0 ≤ (boolClamp x).val ↔ 0 ≤ x.val := by
  simp only [boolClamp]
  by_cases hx : 0 ≤ x.val <;> simp [hx]

/-- Project coordinates in `U ⊆ Q` to boolean values `{-1, 0}` while keeping `Q \ U` integer-valued
(`main.tex:223-224`). -/
noncomputable def boolProject {Q : Type*} {k : ℕ} (U : Set Q) (v : Vec Q k) : Vec Q k := by
  classical
  exact fun q ↦ if q ∈ U then boolClamp (v q) else v q

/-- `boolProject U` is monotone. -/
theorem boolProject_mono {Q : Type*} {k : ℕ} (U : Set Q) :
    Monotone (boolProject (Q := Q) (k := k) U) := by
  classical
  intro u v huv q
  by_cases hq : q ∈ U
  · simp only [boolProject, hq, ↓reduceIte]
    exact boolClamp_mono (huv q)
  · simp only [boolProject, hq, ↓reduceIte]
    exact huv q

/-- `boolProject U v ≤ v`. -/
theorem boolProject_le {Q : Type*} {k : ℕ} (U : Set Q) (v : Vec Q k) :
    boolProject U v ≤ v := by
  classical
  intro q
  by_cases hq : q ∈ U
  · simp only [boolProject, hq, ↓reduceIte]
    exact boolClamp_le (v q)
  · simp only [boolProject, hq, ↓reduceIte]
    exact le_rfl

/-- `boolProject U` is idempotent. -/
theorem boolProject_idem {Q : Type*} {k : ℕ} (U : Set Q) (v : Vec Q k) :
    boolProject U (boolProject U v) = boolProject U v := by
  classical
  funext q
  by_cases hq : q ∈ U
  · simp only [boolProject, hq, ↓reduceIte, boolClamp]
    by_cases hv : 0 ≤ (v q).val <;> simp [hv]
  · simp [boolProject, hq]

/-- `boolProject U` preserves nonnegativity at every state `q`. -/
theorem boolProject_nonneg_iff {Q : Type*} {k : ℕ} (U : Set Q) (v : Vec Q k) (q : Q) :
    0 ≤ (boolProject U v q).val ↔ 0 ≤ (v q).val := by
  classical
  by_cases hq : q ∈ U
  · simp only [boolProject, hq, ↓reduceIte, boolClamp_nonneg_iff]
  · simp only [boolProject, hq, ↓reduceIte]

/-- A subset `U ⊆ Q` of states is *boolean-eligible* if `U` contains no Büchi states and no edge
leaves `Q \ U` into `U` (equivalently, every predecessor of a state in `U` lies in `U`, which
holds for all states unreachable from `A.buchi` and all bounded states of `A.trimNonSCCBuchi`). -/
def SymbolicBuchi.IsBooleanStateSet {I O Q : Type*} (A : SymbolicBuchi I O Q) (U : Set Q) : Prop :=
  (∀ q ∈ U, q ∉ A.buchi) ∧ (∀ p q, A.GraphEdge p q → q ∈ U → p ∈ U)

/-- Characterization of `IsBooleanStateSet`. -/
theorem SymbolicBuchi.isBooleanStateSet_iff {I O Q : Type*} (A : SymbolicBuchi I O Q) {U : Set Q} :
    A.IsBooleanStateSet U ↔
      (∀ q ∈ U, q ∉ A.buchi) ∧ (∀ p q, A.GraphEdge p q → q ∈ U → p ∈ U) := by rfl

/-- States unreachable from `A.buchi` form a boolean-eligible state set (and for
`A.trimNonSCCBuchi`, this set is precisely `{q | A.IsBoundedState q}`). -/
theorem SymbolicBuchi.not_reachable_from_buchi_isBooleanStateSet {I O Q : Type*}
    (A : SymbolicBuchi I O Q) :
    A.IsBooleanStateSet {q | ¬ ∃ b ∈ A.buchi, A.Reachable b q} := by
  refine ⟨fun q hq hB ↦ hq ⟨q, hB, Relation.ReflTransGen.refl⟩, fun p q hedge hq hp ↦ ?_⟩
  rcases hp with ⟨b, hb, hbp⟩
  exact hq ⟨b, hb, Relation.ReflTransGen.tail hbp hedge⟩

/-- **Exact Boolean-State Congruence**: when `U` is boolean-eligible, projecting `U` to `{-1, 0}`
commutes strictly with `bwdVec` (`main.tex:188-228, 327-337`). -/
theorem SymbolicBuchi.boolProject_bwdVec {I O Q : Type*} (A : SymbolicBuchi I O Q)
    {k : ℕ} {U : Set Q} (hU : A.IsBooleanStateSet U) (v : Vec Q k) (x : IOExpr I O) :
    boolProject U (A.bwdVec (boolProject U v) x) = boolProject U (A.bwdVec v x) := by
  classical
  have hedge_of_ioact : ∀ p q, (p, q) ∈ A.ioact x → A.GraphEdge p q := by
    intro p q hpq
    rcases A.mem_ioact_iff.mp hpq with ⟨y, htr, hc⟩
    rcases compatible_iff.mp hc with ⟨w, _, hwy⟩
    exact ⟨y, htr, ⟨w, hwy⟩⟩
  funext p
  by_cases hp : p ∈ U
  · simp only [boolProject, hp, ↓reduceIte]
    have hiff : 0 ≤ (A.bwdVec (boolProject U v) x p).val ↔ 0 ≤ (A.bwdVec v x p).val := by
      rw [← BoundedVal.zeroVal_val (k := k), ← BoundedVal.le_iff, ← BoundedVal.le_iff,
        A.bwdVec_eq_bwdAction, A.bwdVec_eq_bwdAction, A.le_bwdAction_iff, A.le_bwdAction_iff]
      refine forall₂_congr fun q _ ↦ ?_
      by_cases hq : q ∈ U
      · have hqnotB : q ∉ A.buchi := hU.1 q hq
        simp only [hqnotB, decide_false, clampedSub_false, boolProject, hq, ↓reduceIte,
          BoundedVal.le_iff, BoundedVal.zeroVal_val]
        exact boolClamp_nonneg_iff (v q)
      · simp only [boolProject, hq, ↓reduceIte]
    simp only [boolClamp, hiff]
  · simp only [boolProject, hp, ↓reduceIte]
    apply le_antisymm
    · exact A.bwdVec_mono (boolProject_le U v) x p
    · rw [A.bwdVec_eq_bwdAction, A.bwdVec_eq_bwdAction, A.le_bwdAction_iff]
      intro q hpq
      have hq : q ∉ U := fun hqU ↦ hp (hU.2 p q (hedge_of_ioact p q hpq) hqU)
      have hsub := (A.le_bwdAction_iff.mp (le_rfl : A.bwdAction v (A.ioact x) p ≤ _)) q hpq
      simpa [boolProject, hq] using hsub

/-- Split boolean + integer vector representation (`main.tex:223-224, 356-358`): boolean states in
`U` carry `Bool`, while non-boolean states in `Q \ U` carry `BoundedVal k`. -/
abbrev SplitVec (Q : Type*) (U : Set Q) (k : ℕ) :=
  ({q : Q // q ∈ U} → Bool) × ({q : Q // q ∉ U} → BoundedVal k)

/-- Embedding a `SplitVec` into `Vec Q k` (`true ↦ 0`, `false ↦ -1` on `U`). -/
noncomputable def SplitVec.toVec {Q : Type*} {U : Set Q} {k : ℕ}
    (s : SplitVec Q U k) : Vec Q k := by
  classical
  exact fun q ↦
    if hq : q ∈ U then (if s.1 ⟨q, hq⟩ then BoundedVal.zeroVal k else ⊥) else s.2 ⟨q, hq⟩

/-- Projecting a `Vec Q k` onto `SplitVec Q U k`. -/
def Vec.toSplit {Q : Type*} {U : Set Q} {k : ℕ} (v : Vec Q k) : SplitVec Q U k :=
  (fun q ↦ decide (0 ≤ (v q.1).val), fun q ↦ v q.1)

/-- Round-trip `toVec ∘ toSplit = boolProject U`. -/
theorem SplitVec.toVec_toSplit {Q : Type*} {U : Set Q} {k : ℕ} (v : Vec Q k) :
    (Vec.toSplit (U := U) v).toVec = boolProject U v := by
  classical
  funext q
  by_cases hq : q ∈ U
  · simp only [SplitVec.toVec, Vec.toSplit, boolProject, boolClamp, hq, ↓reduceDIte, ↓reduceIte]
    by_cases hv : 0 ≤ (v q).val <;> simp [hv]
  · simp [SplitVec.toVec, Vec.toSplit, boolProject, hq]

/-- Round-trip `toSplit ∘ toVec = id`. -/
theorem SplitVec.toSplit_toVec {Q : Type*} {U : Set Q} {k : ℕ} (s : SplitVec Q U k) :
    Vec.toSplit s.toVec = s := by
  classical
  apply Prod.ext
  · funext ⟨q, hq⟩
    simp only [Vec.toSplit, SplitVec.toVec, hq, ↓reduceDIte]
    cases s.1 ⟨q, hq⟩ <;> simp
  · funext ⟨q, hq⟩
    simp [Vec.toSplit, SplitVec.toVec, hq]

/-- Split backward step operating directly on `SplitVec Q U k`. -/
noncomputable def SymbolicBuchi.bwdSplit {I O Q : Type*} (A : SymbolicBuchi I O Q)
    {U : Set Q} {k : ℕ} (s : SplitVec Q U k) (x : IOExpr I O) : SplitVec Q U k :=
  Vec.toSplit (A.bwdVec s.toVec x)

/-- Split downset `cpre` operator on `LowerSet (SplitVec Q U k)`. -/
noncomputable def SymbolicBuchi.cpreSplit {I O Q : Type*} (A : SymbolicBuchi I O Q)
    {U : Set Q} {k : ℕ} (i : InputExpr I) (S : LowerSet (SplitVec Q U k)) :
    LowerSet (SplitVec Q U k) :=
  S ⊓ ⨆ (x : IOExpr I O) (_ : IsPureIO x) (_ : InputCompatibleIO i x),
    lowerClosure ((fun s ↦ A.bwdSplit s x) '' (S : Set (SplitVec Q U k)))

/-- Greatest fixed point `cpreSplit*` on split boolean/integer downsets. -/
noncomputable def SymbolicBuchi.cpreSplitStar {I O Q : Type*} (A : SymbolicBuchi I O Q)
    (U : Set Q) (k : ℕ) : LowerSet (SplitVec Q U k) :=
  OrderHom.gfp
    ⟨fun T ↦ ⨅ (i : InputExpr I) (_ : IsPureInput i), A.cpreSplit i T,
      fun _ _ h ↦ iInf₂_mono fun _ _ ↦ inf_le_inf h (iSup₂_mono fun _ _ ↦ iSup_mono fun _ ↦
        lowerClosure_mono (Set.image_mono h))⟩

/-- `SplitBackwardRealizability`: decision problem using split boolean + integer vectors
(`main.tex:220-227, 292-294`). -/
def SymbolicBuchi.SplitBackwardRealizability {I O Q : Type*} (A : SymbolicBuchi I O Q)
    (U : Set Q) (k : ℕ) : Prop :=
  0 < k ∧ ∃ s ∈ A.cpreSplitStar U k, 0 ≤ (s.toVec A.init).val

/-- **Exact Correctness of Boolean-State Splitting (`main.tex:188-228, 327-337`)**: for any
boolean-eligible state set `U` (in particular, all bounded states of `A.trimNonSCCBuchi`),
`BackwardRealizability A k` is equivalent to `SplitBackwardRealizability A U k`. -/
theorem SymbolicBuchi.backwardRealizability_iff_split {I O Q : Type*} (A : SymbolicBuchi I O Q)
    {U : Set Q} (hU : A.IsBooleanStateSet U) (k : ℕ) :
    A.BackwardRealizability k ↔ A.SplitBackwardRealizability U k := by
  have htoVec_mono : Monotone (SplitVec.toVec (Q := Q) (U := U) (k := k)) := by
    classical
    intro s₁ s₂ hs q
    by_cases hq : q ∈ U
    · simp only [SplitVec.toVec, hq, ↓reduceDIte]
      have h1 : s₁.1 ⟨q, hq⟩ ≤ s₂.1 ⟨q, hq⟩ := hs.1 ⟨q, hq⟩
      cases h1v : s₁.1 ⟨q, hq⟩ <;> cases h2v : s₂.1 ⟨q, hq⟩
      · exact le_rfl
      · exact bot_le
      · rw [h1v, h2v] at h1; exact (Bool.false_ne_true (le_antisymm (Bool.false_le true) h1)).elim
      · exact le_rfl
    · simp only [SplitVec.toVec, hq, ↓reduceDIte]
      exact hs.2 ⟨q, hq⟩
  have htoSplit_mono : Monotone (Vec.toSplit (Q := Q) (U := U) (k := k)) := by
    intro u v huv
    refine ⟨fun q ↦ ?_, fun q ↦ huv q.1⟩
    change decide (0 ≤ (u q.1).val) ≤ decide (0 ≤ (v q.1).val)
    by_cases hu : 0 ≤ (u q.1).val
    · have hv : 0 ≤ (v q.1).val := le_trans hu (huv q.1)
      simp [hu, hv]
    · simp [hu]
  rw [A.backwardRealizability_iff]
  change (0 < k ∧ ∃ v ∈ A.cpreStar (safeSet Q k), 0 ≤ (v A.init).val) ↔
    (0 < k ∧ ∃ s ∈ A.cpreSplitStar U k, 0 ≤ (s.toVec A.init).val)
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨v, hv, hv0⟩
    let T : LowerSet (SplitVec Q U k) :=
      lowerClosure (Vec.toSplit '' (A.cpreStar (safeSet Q k) : Set (Vec Q k)))
    have hT_le : T ≤ A.cpreSplitStar U k := by
      apply OrderHom.le_gfp
      refine le_iInf₂ fun i hi ↦ ?_
      intro s hs
      rcases mem_lowerClosure.mp hs with ⟨_, ⟨w, hwS, rfl⟩, hsw⟩
      have hw' : w ∈ A.cpreDown i (A.cpreStar (safeSet Q k)) := by
        rw [A.cpreDown_cpreStar_eq _ hi]
        exact hwS
      rcases A.mem_cpreDown_iff.mp hw' with ⟨_, x, hxp, hix, w', hw'S, hww'⟩
      refine ⟨hs, ?_⟩
      simp only [LowerSet.mem_iSup_iff, mem_lowerClosure, Set.mem_image, SetLike.mem_coe]
      refine ⟨x, hxp, hix, A.bwdSplit (Vec.toSplit w') x,
        ⟨Vec.toSplit w', subset_lowerClosure ⟨w', hw'S, rfl⟩, rfl⟩, ?_⟩
      refine le_trans hsw ?_
      have hproj : boolProject U w ≤ boolProject U (A.bwdVec (boolProject U w') x) := by
        rw [A.boolProject_bwdVec hU w' x]
        exact boolProject_mono U hww'
      have hstep : Vec.toSplit (boolProject U w) ≤
          Vec.toSplit (boolProject U (A.bwdVec (boolProject U w') x)) :=
        htoSplit_mono hproj
      rw [← SplitVec.toVec_toSplit w, SplitVec.toSplit_toVec,
        ← SplitVec.toVec_toSplit (A.bwdVec (boolProject U w') x), SplitVec.toSplit_toVec,
        ← SplitVec.toVec_toSplit w'] at hstep
      exact hstep
    refine ⟨Vec.toSplit v, hT_le (subset_lowerClosure ⟨v, hv, rfl⟩), ?_⟩
    rw [SplitVec.toVec_toSplit, boolProject_nonneg_iff]
    exact hv0
  · rintro ⟨s, hs, hs0⟩
    let T : LowerSet (Vec Q k) :=
      lowerClosure (SplitVec.toVec '' (A.cpreSplitStar U k : Set (SplitVec Q U k)))
    have hT_le : T ≤ A.cpreStar (safeSet Q k) := by
      refine A.le_cpreStar (by rw [safeSet_eq_top]; exact le_top) fun i hi ↦ ?_
      intro u hu
      rcases mem_lowerClosure.mp hu with ⟨_, ⟨t, htS, rfl⟩, hut⟩
      let F : LowerSet (SplitVec Q U k) →o LowerSet (SplitVec Q U k) :=
        ⟨fun X ↦ ⨅ (j : InputExpr I) (_ : IsPureInput j), A.cpreSplit j X,
          fun _ _ h ↦ iInf₂_mono fun _ _ ↦ inf_le_inf h (iSup₂_mono fun _ _ ↦ iSup_mono fun _ ↦
            lowerClosure_mono (Set.image_mono h))⟩
      have ht_fix : t ∈ A.cpreSplit i (A.cpreSplitStar U k) := by
        have hfp : A.cpreSplitStar U k = F (A.cpreSplitStar U k) := (F.map_gfp).symm
        have htF : t ∈ F (A.cpreSplitStar U k) := hfp ▸ htS
        have hle : F (A.cpreSplitStar U k) ≤ A.cpreSplit i (A.cpreSplitStar U k) := iInf₂_le i hi
        exact hle htF
      rcases ht_fix with ⟨_, hsup⟩
      simp only [LowerSet.mem_iSup_iff, mem_lowerClosure, Set.mem_image, SetLike.mem_coe] at hsup
      rcases hsup with ⟨x, hxp, hix, _, ⟨t', ht'S, rfl⟩, htt'⟩
      refine A.mem_cpreDown_iff.mpr ⟨hu, x, hxp, hix, t'.toVec,
        subset_lowerClosure ⟨t', ht'S, rfl⟩, ?_⟩
      refine le_trans hut (le_trans (htoVec_mono htt') ?_)
      change (Vec.toSplit (A.bwdVec t'.toVec x)).toVec ≤ A.bwdVec t'.toVec x
      rw [SplitVec.toVec_toSplit]
      exact boolProject_le U _
    exact ⟨s.toVec, hT_le (subset_lowerClosure ⟨s, hs, rfl⟩), hs0⟩

/-- Counterexample showing that for a fixed bound `k = 1`, treating all bounded states
(`main.tex:331-333`) as boolean without first trimming transient (non-SCC) Büchi states can
change the fixed-`k` answer: `A.BackwardRealizability 1` holds whereas booleanizing all bounded
states makes `A.SplitBackwardRealizability {q | A.IsBoundedState q} 1` false. -/
theorem exists_bounded_booleanize_changes_fixed_k :
    ∃ (A : SymbolicBuchi Unit Empty (Fin 3)),
      A.IsBoundedState 0 ∧ A.IsBoundedState 1 ∧ A.IsBoundedState 2 ∧
      A.BackwardRealizability 1 ∧
      ¬ A.SplitBackwardRealizability {q | A.IsBoundedState q} 1 := by
  let A : SymbolicBuchi Unit Empty (Fin 3) :=
    { init := 0
      transitions := {(0, Set.univ, 1), (1, Set.univ, 2), (2, Set.univ, 2)}
      buchi := {1} }
  have hnotSCC1 : ¬ A.InNontrivialSCC 1 := by
    intro hcycle
    have hstep1 : ∀ q, A.GraphEdge 1 q → q = 2 := by
      rintro q ⟨y, hy, _⟩
      simp only [A, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hy
      rcases hy with ⟨h10, _, _⟩ | ⟨_, _, rfl⟩ | ⟨h12, _, _⟩
      · exact ((by decide : (1 : Fin 3) ≠ 0) h10).elim
      · rfl
      · exact ((by decide : (1 : Fin 3) ≠ 2) h12).elim
    have hstep2 : ∀ q, A.GraphEdge 2 q → q = 2 := by
      rintro q ⟨y, hy, _⟩
      simp only [A, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hy
      rcases hy with ⟨h20, _, _⟩ | ⟨h21, _, _⟩ | ⟨_, _, rfl⟩
      · exact ((by decide : (2 : Fin 3) ≠ 0) h20).elim
      · exact ((by decide : (2 : Fin 3) ≠ 1) h21).elim
      · rfl
    have hreach2 : ∀ q, Relation.TransGen A.GraphEdge 1 q → q = 2 := by
      intro q h
      induction h with
      | single e => exact hstep1 _ e
      | tail _ e ih => exact hstep2 _ (ih ▸ e)
    exact (by decide : (1 : Fin 3) ≠ 2) (hreach2 1 hcycle)
  have hall_bdd : ∀ q : Fin 3, A.IsBoundedState q := by
    intro q ⟨b, hb, hscc, _⟩
    have hb1 : b = 1 := Set.mem_singleton_iff.mp hb
    subst hb1
    exact hnotSCC1 hscc
  have hreal : A.BackwardRealizability 1 := by
    refine A.backwardRealizability_iff.mpr ⟨Nat.zero_lt_one, ?_⟩
    let v₀ : Vec (Fin 3) 1 := fun q ↦ if q = 0 then BoundedVal.zeroVal 1 else ⊤
    have hv₀Iic : v₀ ∈ LowerSet.Iic v₀ := LowerSet.mem_Iic_iff.mpr le_rfl
    have hT : LowerSet.Iic v₀ ≤ A.cpreStar (safeSet (Fin 3) 1) := by
      refine A.le_cpreStar (by rw [safeSet_eq_top]; exact le_top) fun i hi ↦ ?_
      rcases isPureInput_iff.mp hi with ⟨α, rfl⟩
      intro u hu
      refine A.mem_cpreDown_iff.mpr ⟨hu, {(α, Empty.elim)},
        isPureIO_iff.mpr ⟨(α, Empty.elim), rfl⟩,
        inputCompatibleIO_singleton.mpr (Set.mem_singleton α), v₀, hv₀Iic, ?_⟩
      intro p
      refine le_trans (hu p) ?_
      rw [A.bwdVec_eq_bwdAction, A.le_bwdAction_iff]
      intro q hq
      rcases A.mem_ioact_iff.mp hq with ⟨y, htr, _⟩
      simp only [A, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at htr
      rcases htr with ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩
      · have h1B : (1 : Fin 3) ∈ A.buchi := by simp [A]
        simp [h1B, clampedSub_true_val, v₀]
      · have h2notB : (2 : Fin 3) ∉ A.buchi := by simp [A]
        simp [h2notB, clampedSub_false, v₀]
      · have h2notB : (2 : Fin 3) ∉ A.buchi := by simp [A]
        simp [h2notB, clampedSub_false, v₀]
    exact ⟨v₀, hT hv₀Iic, by simp [A, v₀]⟩
  refine ⟨A, hall_bdd 0, hall_bdd 1, hall_bdd 2, hreal, ?_⟩
  rintro ⟨_, s, hs, hs0⟩
  let U := {q : Fin 3 | A.IsBoundedState q}
  let F : LowerSet (SplitVec (Fin 3) U 1) →o LowerSet (SplitVec (Fin 3) U 1) :=
    ⟨fun X ↦ ⨅ (j : InputExpr Unit) (_ : IsPureInput j), A.cpreSplit j X,
      fun _ _ h ↦ iInf₂_mono fun _ _ ↦ inf_le_inf h (iSup₂_mono fun _ _ ↦ iSup_mono fun _ ↦
        lowerClosure_mono (Set.image_mono h))⟩
  let i₀ : InputExpr Unit := {fun _ ↦ true}
  have hi₀ : IsPureInput i₀ := isPureInput_iff.mpr ⟨fun _ ↦ true, rfl⟩
  have hfp : A.cpreSplitStar U 1 = F (A.cpreSplitStar U 1) := (F.map_gfp).symm
  have hsF : s ∈ F (A.cpreSplitStar U 1) := hfp ▸ hs
  have hle_i₀ : F (A.cpreSplitStar U 1) ≤ A.cpreSplit i₀ (A.cpreSplitStar U 1) := iInf₂_le i₀ hi₀
  have hs' : s ∈ A.cpreSplit i₀ (A.cpreSplitStar U 1) := hle_i₀ hsF
  rcases hs' with ⟨_, hsup⟩
  simp only [LowerSet.mem_iSup_iff, mem_lowerClosure, Set.mem_image, SetLike.mem_coe] at hsup
  rcases hsup with ⟨x, hxp, _, _, ⟨t, _, rfl⟩, hst⟩
  rcases isPureIO_iff.mp hxp with ⟨w, rfl⟩
  have h01 : (0, 1) ∈ A.ioact ({w} : IOExpr Unit Empty) :=
    A.mem_ioact_iff.mpr ⟨Set.univ, Or.inl rfl, compatible_singleton_left.mpr (Set.mem_univ w)⟩
  have h1U : (1 : Fin 3) ∈ U := hall_bdd 1
  have h0U : (0 : Fin 3) ∈ U := hall_bdd 0
  have hval_t1 : (t.toVec 1).val ≤ 0 := by
    classical
    change (if hq : (1 : Fin 3) ∈ U then (if t.1 ⟨1, hq⟩ then BoundedVal.zeroVal 1 else ⊥)
      else t.2 ⟨1, hq⟩).val ≤ 0
    simp only [h1U, ↓reduceDIte]
    cases t.1 ⟨1, h1U⟩ <;> simp
  have hbwd_le : (A.bwdVec t.toVec ({w} : IOExpr Unit Empty) 0).val ≤ -1 := by
    have h := (A.le_bwdAction_iff.mp
      (le_rfl : A.bwdAction t.toVec (A.ioact {w}) 0 ≤ _)) 1 h01
    rw [← A.bwdVec_eq_bwdAction] at h
    have h1B : (1 : Fin 3) ∈ A.buchi := by simp [A]
    simp only [h1B, decide_true, BoundedVal.le_iff, clampedSub_true_val] at h
    omega
  have hs0_bool : s.1 ⟨0, h0U⟩ = true := by
    classical
    change 0 ≤ (if hq : (0 : Fin 3) ∈ U then (if s.1 ⟨0, hq⟩ then BoundedVal.zeroVal 1 else ⊥)
      else s.2 ⟨0, hq⟩).val at hs0
    simp only [h0U, ↓reduceDIte] at hs0
    cases h : s.1 ⟨0, h0U⟩
    · simp only [h, Bool.false_eq_true, ↓reduceIte, BoundedVal.bot_val] at hs0
      omega
    · rfl
  have hle0 : s.1 ⟨0, h0U⟩ ≤ (A.bwdSplit t ({w} : IOExpr Unit Empty)).1 ⟨0, h0U⟩ :=
    hst.1 ⟨0, h0U⟩
  rw [hs0_bool] at hle0
  have hfalse : (A.bwdSplit t ({w} : IOExpr Unit Empty)).1 ⟨0, h0U⟩ = false := by
    change decide (0 ≤ (A.bwdVec t.toVec ({w} : IOExpr Unit Empty) 0).val) = false
    simp only [decide_eq_false_iff_not]
    omega
  rw [hfalse] at hle0
  exact Bool.false_ne_true (le_antisymm (Bool.false_le true) hle0)

attribute [nolint defsWithUnderscore]
  SplitVec SplitVec.toVec SymbolicBuchi.CanReachBuchi SymbolicBuchi.GraphEdge
  SymbolicBuchi.InNontrivialSCC SymbolicBuchi.IsBooleanStateSet SymbolicBuchi.IsBoundedState
  SymbolicBuchi.Reachable SymbolicBuchi.SplitBackwardRealizability SymbolicBuchi.bwdSplit
  SymbolicBuchi.cpreSplit SymbolicBuchi.cpreSplitStar SymbolicBuchi.cpreSweep
  SymbolicBuchi.criticalPickerFixpoint SymbolicBuchi.restrictCanReachBuchi
  SymbolicBuchi.restrictReachable SymbolicBuchi.roundRobinFixpoint
  SymbolicBuchi.trimNonSCCBuchi Vec.toSplit boolClamp boolProject downsetCard maxElements
  vecSum

end Papers.arxiv_2204_06079
