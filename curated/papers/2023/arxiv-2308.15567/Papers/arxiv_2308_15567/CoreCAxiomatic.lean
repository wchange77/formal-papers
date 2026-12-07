module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Wils, Bart Jacobs, "Certifying C
   program correctness with respect to CH2O with VeriFast", arXiv:2308.15567,
   https://arxiv.org/abs/2308.15567. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_15567.CoreC
import Mathlib.Tactic.Ring

/-!
# CH2O Core C Separation Logic, Axiomatic Semantics, Adequacy, and Loop Unrolling

This module formalizes the shallowly embedded separation logic and axiomatic semantics for
CH2O Core C used in Section 4.3 of Stefan Wils and Bart Jacobs, *"Certifying C program
correctness with respect to CH2O with VeriFast"* (`arXiv:2308.15567`), following Chapter 8 of
Robbert Krebbers's CH2O formalization.

## Main definitions

- `CH2OStore`: de Bruijn indexed list store for CH2O big-step semantics (`def:ch2o_store.store`).
- `Assert`: separation-logic assertions over `(Stack, Mem)` with `emp`, `sep`, `varPointsTo`,
  `varAny`, `shift`, and `liftLocal`.
- `assertStack`: separation-logic predicate mapping a `CH2OStore` of temporaries to a separating
  conjunction of heap-allocated locals (`def:assert_stack`, `main.tex:809-818`).
- `SafeN`, `ContSafeN`, `AxStmtN`, `AxStmt`: shallowly embedded step-indexed and full axiomatic
  semantics parameterized by non-local control environments `(R, J, T, C)` (`return`, `goto`,
  `throw`, `switch`).

## Main results

- `ax_loop_unroll`: loop unrolling inference rule in CH2O Core C axiomatic semantics
  (Lemma at `main.tex:820-829`), together with step-indexed `ax_loop_unroll_step`.
- `ax_stmt_adequate`: adequacy theorem linking `AxStmt` judgments to multi-step `RCStepStar`
  safety and progress (Krebbers Theorem 8.6.12; `main.tex:807`).
- Complete structural and statement rules (`ax_weaken`, `ax_skip`, `ax_do_assign`, `ax_throw`,
  `ax_return`, `ax_comp`, `ax_if`, `ax_catch`, `ax_local`) and `assertStack` lookup/update/split
  lemmas.
-/

public section

namespace Papers.arxiv_2308_15567

/-! ### CH2O Big-Step Store and Separation-Logic Assertions -/

/-- CH2O big-step store represented as a de Bruijn indexed list of optional integers
(`none` = declared but uninitialized, `some z` = initialized integer `z`;
`def:ch2o_store.store`, `main.tex:599-608`). -/
abbrev CH2OStore : Type := List (Option ℤ)

/-- Map an optional integer in `CH2OStore` to a Core C runtime `Val`. -/
def optIntToVal : Option ℤ → Val
  | some z => .vInt z
  | none => .vIndet

@[simp] theorem optIntToVal_some (z : ℤ) : optIntToVal (some z) = .vInt z := by rfl

@[simp] theorem optIntToVal_none : optIntToVal none = .vIndet := by rfl

/-- Shallowly embedded separation-logic assertion over a Core C stack `ρ` and heap `m`. -/
abbrev Assert : Type := Stack → Mem → Prop

namespace Assert

/-- Empty-heap assertion `emp`. -/
def emp : Assert := fun _ m => m = Mem.empty

/-- Always-true assertion `⊤`. -/
def true : Assert := fun _ _ => True

/-- Always-false assertion `⊥`. -/
def false : Assert := fun _ _ => False

/-- Pure proposition lifted to an assertion (allowing arbitrary heap). -/
def pure (φ : Prop) : Assert := fun _ _ => φ

/-- Separating conjunction `P ★ Q`. -/
def sep (P Q : Assert) : Assert :=
  fun ρ m => ∃ m1 m2, Mem.Disjoint m1 m2 ∧ m = Mem.union m1 m2 ∧ P ρ m1 ∧ Q ρ m2

/-- Points-to assertion for local variable at de Bruijn index `i` holding value `v`. -/
def varPointsTo (i : ℕ) (v : Val) : Assert :=
  fun ρ m => ∃ a, ρ[i]? = some a ∧ m = Mem.singleton a v

/-- Points-to assertion for local variable at de Bruijn index `i` holding any value. -/
def varAny (i : ℕ) : Assert :=
  fun ρ m => ∃ a v, ρ[i]? = some a ∧ m = Mem.singleton a v

/-- Shift an assertion across one enclosing `sLocal` block (popping the head of `ρ`). -/
def shift (P : Assert) : Assert :=
  fun ρ m => match ρ with
    | _ :: ρ' => P ρ' m
    | [] => False

/-- Lift an outer assertion `P` into an `sLocal` body by separating off the local cell at
de Bruijn index `0`. -/
def liftLocal (P : Assert) : Assert :=
  sep (varAny 0) (shift P)

/-- Unfolding lemma for `Assert.liftLocal`. -/
theorem liftLocal_eq (P : Assert) : liftLocal P = sep (varAny 0) (shift P) := by rfl

/-- Semantic entailment `P ⊑ Q` between separation-logic assertions. -/
def entails (P Q : Assert) : Prop :=
  ∀ ρ m, P ρ m → Q ρ m

/-- Return-integer postcondition assertion `R`: holds when the returned value is an in-range
signed integer for architecture `K`. -/
def retInt (K : Arch) (v : Val) : Assert :=
  fun _ _ => ∃ z, v = .vInt z ∧ K.inRange z

/-- Shift a throw environment `T` inside a `catch` block: throw level `0` lands in `Q`,
and level `d + 1` propagates to `T d`. -/
def catchThrowEnv (Q : Assert) (T : ℕ → Assert) : ℕ → Assert
  | 0 => Q
  | d + 1 => T d

@[simp] theorem catchThrowEnv_zero (Q : Assert) (T : ℕ → Assert) :
    catchThrowEnv Q T 0 = Q := by rfl

@[simp] theorem catchThrowEnv_succ (Q : Assert) (T : ℕ → Assert) (d : ℕ) :
    catchThrowEnv Q T (d + 1) = T d := by rfl

theorem entails_refl (P : Assert) : entails P P :=
  fun _ _ h => h

theorem entails.of_forall {P Q : Assert} (h : ∀ ρ m, P ρ m → Q ρ m) : entails P Q :=
  h

theorem entails.apply {P Q : Assert} (h : entails P Q) {ρ : Stack} {m : Mem} (hP : P ρ m) :
    Q ρ m :=
  h ρ m hP

theorem entails_trans {P Q R : Assert} (h1 : entails P Q) (h2 : entails Q R) : entails P R :=
  fun ρ m h => h2 ρ m (h1 ρ m h)

theorem sep_mono {P1 P2 Q1 Q2 : Assert} (hP : entails P1 P2) (hQ : entails Q1 Q2) :
    entails (sep P1 Q1) (sep P2 Q2) := by
  rintro ρ m ⟨m1, m2, hd, hm, h1, h2⟩
  exact ⟨m1, m2, hd, hm, hP ρ m1 h1, hQ ρ m2 h2⟩

theorem sep_comm_entails (P Q : Assert) : entails (sep P Q) (sep Q P) := by
  rintro ρ m ⟨m1, m2, hd, hm, h1, h2⟩
  exact ⟨m2, m1, Mem.disjoint_symm hd, by rw [hm, Mem.union_comm hd], h2, h1⟩

theorem sep_assoc_left (P Q R : Assert) : entails (sep (sep P Q) R) (sep P (sep Q R)) := by
  rintro ρ m ⟨m12, m3, hd12_3, hm, ⟨m1, m2, hd12, hm12, h1, h2⟩, h3⟩
  subst hm12
  rw [Mem.disjoint_union_left] at hd12_3
  refine ⟨m1, Mem.union m2 m3, Mem.disjoint_union_right.mpr ⟨hd12, hd12_3.1⟩, ?_, h1,
    ⟨m2, m3, hd12_3.2, rfl, h2, h3⟩⟩
  rw [hm, Mem.union_assoc]

theorem sep_assoc_right (P Q R : Assert) : entails (sep P (sep Q R)) (sep (sep P Q) R) := by
  rintro ρ m ⟨m1, m23, hd1_23, hm, h1, ⟨m2, m3, hd23, hm23, h2, h3⟩⟩
  subst hm23
  rw [Mem.disjoint_union_right] at hd1_23
  refine ⟨Mem.union m1 m2, m3, Mem.disjoint_union_left.mpr ⟨hd1_23.2, hd23⟩, ?_,
    ⟨m1, m2, hd1_23.1, rfl, h1, h2⟩, h3⟩
  rw [hm, Mem.union_assoc]

theorem emp_sep_entails (P : Assert) : entails (sep emp P) P := by
  rintro ρ m ⟨m1, m2, _, hm, h1, h2⟩
  unfold emp at h1
  subst h1
  simpa [hm] using h2

theorem entails_emp_sep (P : Assert) : entails P (sep emp P) := by
  intro ρ m h
  exact ⟨Mem.empty, m, Mem.disjoint_empty_left m, (Mem.union_empty_left m).symm, rfl, h⟩

theorem false_sep_elim (F : Assert) (ρ : Stack) (m : Mem) : ¬ sep Assert.false F ρ m := by
  rintro ⟨_, _, _, _, h, _⟩
  exact h

theorem varPointsTo_entails_varAny (i : ℕ) (v : Val) : entails (varPointsTo i v) (varAny i) := by
  rintro ρ m ⟨a, hρ, hm⟩
  exact ⟨a, v, hρ, hm⟩

theorem false_entails (P : Assert) : entails Assert.false P :=
  fun _ _ h => False.elim h

theorem shift_mono {P Q : Assert} (h : entails P Q) : entails (shift P) (shift Q) := by
  intro ρ m hP
  cases ρ with
  | nil => exact hP
  | cons _ ρ' => exact h ρ' m hP

theorem liftLocal_mono {P Q : Assert} (h : entails P Q) : entails (liftLocal P) (liftLocal Q) :=
  sep_mono (entails_refl (varAny 0)) (shift_mono h)

theorem entails_retInt {K : Arch} {P : Assert} {z : ℤ} (hz : K.inRange z) :
    entails P (retInt K (.vInt z)) :=
  fun _ _ _ => ⟨z, rfl, hz⟩

end Assert

/-! ### `assertStack` (`def:assert_stack`) -/

/-- Auxiliary shifted stack assertion mapping `σ` to heap-allocated locals starting at
de Bruijn index `i`. -/
def assertStackAux : ℕ → CH2OStore → Assert
  | _, [] => Assert.emp
  | i, o :: σ => Assert.sep (Assert.varPointsTo i (optIntToVal o)) (assertStackAux (i + 1) σ)

/-- Separation-logic predicate mapping a `CH2OStore` of temporaries to a separating conjunction
of heap-allocated local variables (`def:assert_stack`, `main.tex:809-818`). -/
def assertStack (σ : CH2OStore) : Assert :=
  assertStackAux 0 σ

@[simp]
theorem assertStack_nil : assertStack [] = Assert.emp := by rfl

/-- Shifting `assertStackAux` by `1` matches prepending an address to the stack `ρ`. -/
theorem assertStackAux_succ_cons (i : ℕ) (σ : CH2OStore) (a : ℕ) (ρ : Stack) (m : Mem) :
    assertStackAux (i + 1) σ (a :: ρ) m ↔ assertStackAux i σ ρ m := by
  induction σ generalizing i m with
  | nil =>
    simp [assertStackAux, Assert.emp]
  | cons o σ ih =>
    simp only [assertStackAux, Assert.sep, Assert.varPointsTo]
    constructor
    · rintro ⟨m1, m2, hd, hm, ⟨addr, hρ, hm1⟩, h2⟩
      exact ⟨m1, m2, hd, hm, ⟨addr, by simpa using hρ, hm1⟩, (ih (i + 1) m2).mp h2⟩
    · rintro ⟨m1, m2, hd, hm, ⟨addr, hρ, hm1⟩, h2⟩
      exact ⟨m1, m2, hd, hm, ⟨addr, by simpa using hρ, hm1⟩, (ih (i + 1) m2).mpr h2⟩

/-- Unfolding `assertStack (o :: σ)` into cell `0` separated from `Assert.shift (assertStack σ)`. -/
theorem assertStack_cons_iff (o : Option ℤ) (σ : CH2OStore) (ρ : Stack) (m : Mem) :
    assertStack (o :: σ) ρ m ↔
      Assert.sep (Assert.varPointsTo 0 (optIntToVal o)) (Assert.shift (assertStack σ)) ρ m := by
  simp only [assertStack, assertStackAux, Assert.sep, Assert.varPointsTo]
  constructor
  · rintro ⟨m1, m2, hd, hm, ⟨a, hρ, hm1⟩, h2⟩
    cases ρ with
    | nil => simp at hρ
    | cons a' ρ' =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hρ
      subst hρ
      refine ⟨m1, m2, hd, hm, ⟨a', rfl, hm1⟩, ?_⟩
      exact (assertStackAux_succ_cons 0 σ a' ρ' m2).mp h2
  · rintro ⟨m1, m2, hd, hm, ⟨a, hρ, hm1⟩, h2⟩
    cases ρ with
    | nil => simp at hρ
    | cons a' ρ' =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hρ
      subst hρ
      refine ⟨m1, m2, hd, hm, ⟨a', rfl, hm1⟩, ?_⟩
      exact (assertStackAux_succ_cons 0 σ a' ρ' m2).mpr h2

/-- Separating cell `0` and `shift (assertStack σ)` entails `assertStack (o :: σ)`. -/
theorem sep_varPointsTo_shift_entails_assertStack_cons (o : Option ℤ) (σ : CH2OStore) :
    Assert.entails
      (Assert.sep (Assert.varPointsTo 0 (optIntToVal o)) (Assert.shift (assertStack σ)))
      (assertStack (o :: σ)) :=
  Assert.entails.of_forall fun ρ m h => (assertStack_cons_iff o σ ρ m).mpr h

/-- Any `assertStack (o :: σ)` satisfies `Assert.liftLocal (assertStack σ)`. -/
theorem assertStack_cons_entails_liftLocal (o : Option ℤ) (σ : CH2OStore) :
    Assert.entails (assertStack (o :: σ)) (Assert.liftLocal (assertStack σ)) := by
  intro ρ m h
  rw [assertStack_cons_iff] at h
  exact Assert.sep_mono (Assert.varPointsTo_entails_varAny 0 (optIntToVal o))
    (Assert.entails_refl _) ρ m h

/-- Any `assertStack (o :: σ)` entails `Assert.liftLocal (Assert.retInt K (.vInt z))` whenever
`K.inRange z`. -/
theorem assertStack_cons_entails_liftLocal_retInt (K : Arch) (o : Option ℤ) (σ : CH2OStore)
    {z : ℤ} (hz : K.inRange z) :
    Assert.entails (assertStack (o :: σ)) (Assert.liftLocal (Assert.retInt K (.vInt z))) := by
  intro ρ m h
  rw [assertStack_cons_iff] at h
  rcases h with ⟨m1, m2, hd, hm, ⟨a, hρ, hm1⟩, _⟩
  cases ρ with
  | nil => simp at hρ
  | cons a' ρ' =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hρ
    subst hρ
    exact ⟨m1, m2, hd, hm, ⟨a', optIntToVal o, rfl, hm1⟩, ⟨z, rfl, hz⟩⟩

/-- Lookup lemma for `assertStackAux`: reading entry `k` in `σ` gives an allocated heap cell at
`ρ[i + k]`. -/
theorem assertStackAux_lookup {i k : ℕ} {σ : CH2OStore} {ρ : Stack} {m : Mem} {o : Option ℤ}
    (h : assertStackAux i σ ρ m) (hk : σ[k]? = some o) :
    ∃ a, ρ[i + k]? = some a ∧ m.cells a = some (optIntToVal o) := by
  induction σ generalizing i k m with
  | nil => simp at hk
  | cons o0 σ' ih =>
    rcases h with ⟨m1, m2, hd, hm, ⟨a0, hρ0, hm1⟩, h2⟩
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk
      refine ⟨a0, by simpa using hρ0, ?_⟩
      rw [hm, hm1]
      exact Mem.cells_union_of_left (Mem.cells_singleton_self a0 (optIntToVal o0))
    | succ k' =>
      simp only [List.getElem?_cons_succ] at hk
      obtain ⟨a, hρa, hma⟩ := ih h2 hk
      refine ⟨a, by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hρa, ?_⟩
      rw [hm]
      exact Mem.cells_union_of_right hd hma

/-- Lookup lemma for `assertStack`: entry `n` of `σ` is stored at heap address `ρ[n]`. -/
theorem assertStack_lookup {n : ℕ} {σ : CH2OStore} {ρ : Stack} {m : Mem} {o : Option ℤ}
    (h : assertStack σ ρ m) (hn : σ[n]? = some o) :
    ∃ a, ρ[n]? = some a ∧ m.cells a = some (optIntToVal o) := by
  simpa using assertStackAux_lookup (i := 0) h hn

/-- Update lemma for `assertStackAux`: writing `o` to index `k < σ.length` updates the heap cell
at `ρ[i + k]` and preserves `assertStackAux`. -/
theorem assertStackAux_set {i k : ℕ} {σ : CH2OStore} {ρ : Stack} {m : Mem} (o : Option ℤ)
    (h : assertStackAux i σ ρ m) (hk : k < σ.length) :
    ∃ a v, ρ[i + k]? = some a ∧ m.cells a = some v ∧
      assertStackAux i (σ.set k o) ρ (m.insert a (optIntToVal o)) := by
  induction σ generalizing i k m with
  | nil => simp at hk
  | cons o0 σ' ih =>
    rcases h with ⟨m1, m2, hd, hm, ⟨a0, hρ0, hm1⟩, h2⟩
    cases k with
    | zero =>
      subst hm hm1
      have hm2a0 : m2.cells a0 = none := Mem.disjoint_singleton_left.mp hd
      refine ⟨a0, optIntToVal o0, by simpa using hρ0,
        Mem.cells_union_of_left (Mem.cells_singleton_self a0 _), ?_⟩
      simp only [List.set_cons_zero, assertStackAux]
      refine ⟨Mem.singleton a0 (optIntToVal o), m2,
        Mem.disjoint_singleton_left.mpr hm2a0, ?_, ⟨a0, hρ0, rfl⟩, h2⟩
      rw [Mem.insert_union_left hm2a0]
      congr 1
      ext b
      by_cases hba : b = a0
      · subst hba; simp
      · simp [hba]
    | succ k' =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at hk
      obtain ⟨a, v, hρa, hma, hset⟩ := ih h2 hk
      subst hm hm1
      have hne : a ≠ a0 := by
        intro heq
        subst heq
        have hm2a0 : m2.cells a = none := Mem.disjoint_singleton_left.mp hd
        rw [hm2a0] at hma
        cases hma
      have hm1a : (Mem.singleton a0 (optIntToVal o0)).cells a = none :=
        Mem.cells_singleton_of_ne hne (optIntToVal o0)
      have hda : Mem.Disjoint (Mem.singleton a0 (optIntToVal o0)) (m2.insert a (optIntToVal o)) :=
        Mem.disjoint_symm (Mem.disjoint_insert_left (Mem.disjoint_symm hd) hm1a)
      refine ⟨a, v, by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hρa,
        Mem.cells_union_of_right hd hma, ?_⟩
      simp only [List.set_cons_succ, assertStackAux]
      refine ⟨Mem.singleton a0 (optIntToVal o0), m2.insert a (optIntToVal o), hda, ?_,
        ⟨a0, hρ0, rfl⟩, hset⟩
      rw [Mem.union_comm hd, Mem.insert_union_left hm1a, Mem.union_comm (Mem.disjoint_symm hda)]

/-- Update lemma for `assertStack`: writing `o` to index `n < σ.length` updates the heap cell
at `ρ[n]` and preserves `assertStack`. -/
theorem assertStack_set {n : ℕ} {σ : CH2OStore} {ρ : Stack} {m : Mem} (o : Option ℤ)
    (h : assertStack σ ρ m) (hn : n < σ.length) :
    ∃ a v, ρ[n]? = some a ∧ m.cells a = some v ∧
      assertStack (σ.set n o) ρ (m.insert a (optIntToVal o)) := by
  simpa [assertStack] using assertStackAux_set (i := 0) o h hn

/-- Splitting an initialized heap stack `HeapStackInit K n ρ m₀` into a local-variable heap
satisfying `assertStack σ` plus a disjoint frame heap. -/
theorem exists_assertStack_of_heapStackInit {K : Arch} {n : ℕ} {ρ : Stack} {m₀ : Mem}
    (hinit : HeapStackInit K n ρ m₀) :
    ∃ (σ : CH2OStore) (mLocals mFrame : Mem),
      σ.length = n ∧
      (∀ o ∈ σ, ∃ z, o = some z ∧ K.inRange z) ∧
      Mem.Disjoint mLocals mFrame ∧
      m₀ = Mem.union mLocals mFrame ∧
      assertStack σ ρ mLocals := by
  rcases hinit.unpack with ⟨hlen, hnd, hall⟩
  clear hinit
  induction ρ generalizing n m₀ with
  | nil =>
    subst hlen
    exact ⟨[], Mem.empty, m₀, rfl, fun _ ho => by simp at ho,
      Mem.disjoint_empty_left m₀, (Mem.union_empty_left m₀).symm, rfl⟩
  | cons a ρ' ih =>
    cases n with
    | zero => simp at hlen
    | succ n' =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      rw [List.nodup_cons] at hnd
      obtain ⟨z, hza, hzr⟩ := hall a (List.mem_cons_self)
      have hall' : ∀ b ∈ ρ', ∃ w, (m₀.free a).cells b = some (.vInt w) ∧ K.inRange w := by
        intro b hb
        have hba : b ≠ a := fun heq => hnd.1 (heq ▸ hb)
        rw [Mem.cells_free_of_ne m₀ hba]
        exact hall b (List.mem_cons_of_mem a hb)
      obtain ⟨σ', mLoc', mFr', hlen', htyp', hd', hm0', hstk'⟩ :=
        ih (n := n') (m₀ := m₀.free a) hlen hnd.2 hall'
      have hfreea : (m₀.free a).cells a = none := Mem.cells_free_self m₀ a
      rw [hm0'] at hfreea
      have hmLocA : mLoc'.cells a = none := by
        rw [Mem.cells_union] at hfreea
        cases h1 : mLoc'.cells a with
        | none => rfl
        | some v => simp [h1] at hfreea
      have hmFrA : mFr'.cells a = none := by
        rw [Mem.cells_union, hmLocA] at hfreea
        exact hfreea
      have hdSingLoc : Mem.Disjoint (Mem.singleton a (.vInt z)) mLoc' :=
        Mem.disjoint_singleton_left.mpr hmLocA
      have hdSingFr : Mem.Disjoint (Mem.singleton a (.vInt z)) mFr' :=
        Mem.disjoint_singleton_left.mpr hmFrA
      refine ⟨some z :: σ', Mem.union (Mem.singleton a (.vInt z)) mLoc', mFr',
        by simp [hlen'], ?_, Mem.disjoint_union_left.mpr ⟨hdSingFr, hd'⟩, ?_, ?_⟩
      · intro o ho
        simp only [List.mem_cons] at ho
        rcases ho with rfl | ho'
        · exact ⟨z, rfl, hzr⟩
        · exact htyp' o ho'
      · apply Mem.ext
        funext b
        by_cases hba : b = a
        · subst hba
          rw [hza, Mem.union_assoc, Mem.cells_union_of_left (Mem.cells_singleton_self b _)]
        · have hmb : m₀.cells b = (m₀.free a).cells b := (Mem.cells_free_of_ne m₀ hba).symm
          rw [Mem.union_assoc, Mem.cells_union, Mem.cells_singleton_of_ne hba]
          rw [hmb, hm0']
      · rw [assertStack_cons_iff]
        exact ⟨Mem.singleton a (.vInt z), mLoc', hdSingLoc, rfl, ⟨a, rfl, rfl⟩, hstk'⟩

/-! ### Step-Indexed Safety and Shallowly Embedded Axiomatic Semantics (`AxStmt`) -/

/-- Step-indexed small-step safety predicate: starting from `S`, for up to `n` transitions of
`RCStep`, execution either reaches a state satisfying `Φ` or can take another step and remains
safe. -/
def SafeN (K : Arch) (Γ : TypeEnv) (δ : FunEnv) (ρ : Stack)
    (Φ : CState → Prop) : ℕ → CState → Prop
  | 0, _ => True
  | n + 1, S =>
    Φ S ∨ ((∃ S', RCStep K Γ δ ρ S S') ∧ ∀ S', RCStep K Γ δ ρ S S' → SafeN K Γ δ ρ Φ n S')

/-- Monotonicity of `SafeN` in the step budget. -/
theorem SafeN.mono {K : Arch} {Γ : TypeEnv} {δ : FunEnv} {ρ : Stack} {Φ : CState → Prop}
    {m n : ℕ} (hmn : m ≤ n) {S : CState} (h : SafeN K Γ δ ρ Φ n S) :
    SafeN K Γ δ ρ Φ m S := by
  induction m generalizing n S with
  | zero => trivial
  | succ m' ih =>
    cases n with
    | zero => omega
    | succ n' =>
      rcases h with hΦ | ⟨hprog, hnext⟩
      · exact Or.inl hΦ
      · exact Or.inr ⟨hprog, fun S' hs => ih (by omega) (hnext S' hs)⟩

/-- Helper for `SafeN`: if `S` steps to some `S₀` and every single-step successor `S'` of `S`
is `n`-safe, then `S` is `(n + 1)`-safe. -/
theorem SafeN.step {K : Arch} {Γ : TypeEnv} {δ : FunEnv} {ρ : Stack} {Φ : CState → Prop}
    {n : ℕ} {S S₀ : CState} (hstep : RCStep K Γ δ ρ S S₀)
    (hnext : ∀ S', RCStep K Γ δ ρ S S' → SafeN K Γ δ ρ Φ n S') :
    SafeN K Γ δ ρ Φ (n + 1) S :=
  Or.inr ⟨⟨S₀, hstep⟩, hnext⟩

/-- Any multi-step reduction of length `d` from a `(d + 1)`-safe state lands in a state that
either satisfies `Φ` or can take a further step (assuming `Φ`-states are terminal). -/
theorem safeN_of_reflTransGen {K : Arch} {Γ : TypeEnv} {δ : FunEnv} {ρ : Stack}
    {Φ : CState → Prop}
    (hterm : ∀ S S', Φ S → ¬ RCStep K Γ δ ρ S S')
    {S1 S2 : CState} (hstar : RCStepStar K Γ δ ρ S1 S2)
    (hsafe : ∀ n, SafeN K Γ δ ρ Φ n S1) :
    Φ S2 ∨ ∃ S', RCStep K Γ δ ρ S2 S' := by
  induction hstar using Relation.ReflTransGen.head_induction_on with
  | refl =>
    rcases hsafe 1 with hΦ | ⟨hprog, _⟩
    · exact Or.inl hΦ
    · exact Or.inr hprog
  | head hstep _ ih =>
    apply ih
    intro n
    rcases hsafe (n + 1) with hΦ | ⟨_, hnext⟩
    · exact False.elim (hterm _ _ hΦ hstep)
    · exact hnext _ hstep

/-- Safety of an execution context `k` under postcondition `Q`, non-local control environments
`(R, J, T, C)` (`return`, `goto`, `throw`, `switch`), frame `F`, and step budget `n`. -/
def ContSafeN (K : Arch) (Γ : TypeEnv) (δ : FunEnv) (ρ : Stack) (Φ : CState → Prop) (n : ℕ)
    (k : StmtCtx) (Q : Assert) (R : Val → Assert) (J : String → Assert)
    (T : ℕ → Assert) (C : Option ℤ → Assert) (F : Assert) : Prop :=
  (∀ j ≤ n, ∀ m, Assert.sep Q F (effStack k ρ) m → SafeN K Γ δ ρ Φ j ⟨k, .up, m⟩) ∧
  (∀ j ≤ n, ∀ v m, Assert.sep (R v) F (effStack k ρ) m → SafeN K Γ δ ρ Φ j ⟨k, .ret v, m⟩) ∧
  (∀ j ≤ n, ∀ l m, Assert.sep (J l) F (effStack k ρ) m → SafeN K Γ δ ρ Φ j ⟨k, .goto l, m⟩) ∧
  (∀ j ≤ n, ∀ d m, Assert.sep (T d) F (effStack k ρ) m → SafeN K Γ δ ρ Φ j ⟨k, .throw d, m⟩) ∧
  (∀ j ≤ n, ∀ c m, Assert.sep (C c) F (effStack k ρ) m → SafeN K Γ δ ρ Φ j ⟨k, .switch c, m⟩)

/-- Monotonicity of `ContSafeN` in the step budget. -/
theorem ContSafeN.mono {K : Arch} {Γ : TypeEnv} {δ : FunEnv} {ρ : Stack} {Φ : CState → Prop}
    {m n : ℕ} {k : StmtCtx} {Q : Assert} {R : Val → Assert} {J : String → Assert}
    {T : ℕ → Assert} {C : Option ℤ → Assert} {F : Assert}
    (hmn : m ≤ n) (h : ContSafeN K Γ δ ρ Φ n k Q R J T C F) :
    ContSafeN K Γ δ ρ Φ m k Q R J T C F :=
  ⟨fun j hj => h.1 j (le_trans hj hmn),
   fun j hj => h.2.1 j (le_trans hj hmn),
   fun j hj => h.2.2.1 j (le_trans hj hmn),
   fun j hj => h.2.2.2.1 j (le_trans hj hmn),
   fun j hj => h.2.2.2.2 j (le_trans hj hmn)⟩

/-- Step-indexed shallowly embedded CH2O axiomatic semantics judgment
`Γ \ δ ⊢_n {P} s {Q; R, J, T, C}`. -/
def AxStmtN (K : Arch) (Γ : TypeEnv) (δ : FunEnv) (n : ℕ)
    (R : Val → Assert) (J : String → Assert) (T : ℕ → Assert)
    (C : Option ℤ → Assert) (P : Assert) (s : CStmt) (Q : Assert) : Prop :=
  ∀ (ρ : Stack) (k : StmtCtx) (Φ : CState → Prop) (F : Assert) (m : Mem),
    ContSafeN K Γ δ ρ Φ n k Q R J T C F →
    Assert.sep P F (effStack k ρ) m →
    SafeN K Γ δ ρ Φ n ⟨k, .down s, m⟩

/-- Full shallowly embedded CH2O axiomatic semantics judgment
`Γ \ δ ⊢ {P} s {Q; R, J, T, C}` (Krebbers Ch. 8; `main.tex:807, 820-829`). -/
def AxStmt (K : Arch) (Γ : TypeEnv) (δ : FunEnv)
    (R : Val → Assert) (J : String → Assert) (T : ℕ → Assert)
    (C : Option ℤ → Assert) (P : Assert) (s : CStmt) (Q : Assert) : Prop :=
  ∀ n, AxStmtN K Γ δ n R J T C P s Q

/-- Monotonicity of `AxStmtN` in the step budget. -/
theorem AxStmtN.mono {K : Arch} {Γ : TypeEnv} {δ : FunEnv} {m n : ℕ}
    {R : Val → Assert} {J : String → Assert} {T : ℕ → Assert} {C : Option ℤ → Assert}
    {P Q : Assert} {s : CStmt}
    (hmn : m ≤ n) (h : AxStmtN K Γ δ n R J T C P s Q) :
    AxStmtN K Γ δ m R J T C P s Q := by
  intro ρ k Φ F mem hcont hPF
  have hcont' : ContSafeN K Γ δ ρ (fun S => SafeN K Γ δ ρ Φ m S) n k Q R J T C F := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro j _ mem' hQF
      cases j with
      | zero => trivial
      | succ _ => exact Or.inl (hcont.1 m le_rfl mem' hQF)
    · intro j _ v mem' hRF
      cases j with
      | zero => trivial
      | succ _ => exact Or.inl (hcont.2.1 m le_rfl v mem' hRF)
    · intro j _ l mem' hJF
      cases j with
      | zero => trivial
      | succ _ => exact Or.inl (hcont.2.2.1 m le_rfl l mem' hJF)
    · intro j _ d mem' hTF
      cases j with
      | zero => trivial
      | succ _ => exact Or.inl (hcont.2.2.2.1 m le_rfl d mem' hTF)
    · intro j _ c mem' hCF
      cases j with
      | zero => trivial
      | succ _ => exact Or.inl (hcont.2.2.2.2 m le_rfl c mem' hCF)
  have hsafe := h ρ k (fun S => SafeN K Γ δ ρ Φ m S) F mem hcont' hPF
  clear hcont' h hcont hPF
  revert mem
  have aux : ∀ j (S : CState), j ≤ n → SafeN K Γ δ ρ (fun S' => SafeN K Γ δ ρ Φ m S') j S →
      j ≤ m → SafeN K Γ δ ρ Φ j S := by
    intro j
    induction j with
    | zero => intro _ _ _ _; trivial
    | succ j' ih =>
      intro S _ hs hjle
      rcases hs with hΦ | ⟨hprog, hnext⟩
      · exact SafeN.mono hjle hΦ
      · exact Or.inr ⟨hprog, fun S' hstep => ih S' (by omega) (hnext S' hstep) (by omega)⟩
  intro mem hsafe
  exact aux m ⟨k, .down s, mem⟩ hmn (SafeN.mono hmn hsafe) le_rfl

/-- Consequence / weakening rule for `AxStmtN`. -/
theorem axN_weaken {K : Arch} {Γ : TypeEnv} {δ : FunEnv} {n : ℕ}
    {R R' : Val → Assert} {J J' : String → Assert} {T T' : ℕ → Assert}
    {C C' : Option ℤ → Assert} {P P' Q Q' : Assert} {s : CStmt}
    (hP : Assert.entails P' P) (hQ : Assert.entails Q Q')
    (hR : ∀ v, Assert.entails (R v) (R' v)) (hJ : ∀ l, Assert.entails (J l) (J' l))
    (hT : ∀ d, Assert.entails (T d) (T' d)) (hC : ∀ c, Assert.entails (C c) (C' c))
    (hax : AxStmtN K Γ δ n R J T C P s Q) :
    AxStmtN K Γ δ n R' J' T' C' P' s Q' := by
  intro ρ k Φ F m hcont hPF
  apply hax ρ k Φ F m ?_ (Assert.sep_mono hP (Assert.entails_refl F) _ m hPF)
  exact ⟨fun j hj mem h => hcont.1 j hj mem (Assert.sep_mono hQ (Assert.entails_refl F) _ mem h),
    fun j hj v mem h => hcont.2.1 j hj v mem (Assert.sep_mono (hR v) (Assert.entails_refl F) _ _ h),
    fun j hj l mem h => hcont.2.2.1 j hj l mem
      (Assert.sep_mono (hJ l) (Assert.entails_refl F) _ _ h),
    fun j hj d mem h => hcont.2.2.2.1 j hj d mem
      (Assert.sep_mono (hT d) (Assert.entails_refl F) _ _ h),
    fun j hj c mem h => hcont.2.2.2.2 j hj c mem
      (Assert.sep_mono (hC c) (Assert.entails_refl F) _ _ h)⟩

/-! ### Statement Rules in CH2O Axiomatic Semantics -/

/-- Ex-falso rule for `AxStmtN`: any statement is safe under precondition `Assert.false`. -/
theorem axN_false {K : Arch} {Γ : TypeEnv} {δ : FunEnv} {n : ℕ}
    {R : Val → Assert} {J : String → Assert} {T : ℕ → Assert} {C : Option ℤ → Assert}
    {s : CStmt} {Q : Assert} :
    AxStmtN K Γ δ n R J T C Assert.false s Q := by
  intro _ _ _ _ _ _ hPF
  exact False.elim (Assert.false_sep_elim _ _ _ hPF)

/-- Construct full `AxStmt` from step-indexed `AxStmtN` for all budgets `n`. -/
theorem AxStmt.of_forall {K : Arch} {Γ : TypeEnv} {δ : FunEnv}
    {R : Val → Assert} {J : String → Assert} {T : ℕ → Assert} {C : Option ℤ → Assert}
    {P Q : Assert} {s : CStmt}
    (h : ∀ n, AxStmtN K Γ δ n R J T C P s Q) : AxStmt K Γ δ R J T C P s Q :=
  h

/-- Zero-budget `AxStmtN` always holds. -/
theorem axN_zero {K : Arch} {Γ : TypeEnv} {δ : FunEnv}
    {R : Val → Assert} {J : String → Assert} {T : ℕ → Assert} {C : Option ℤ → Assert}
    {P Q : Assert} {s : CStmt} :
    AxStmtN K Γ δ 0 R J T C P s Q := by
  intro _ _ _ _ _ _ _
  trivial

/-- Skip rule for `AxStmtN`. -/
theorem axN_skip {K : Arch} {Γ : TypeEnv} {δ : FunEnv} {n : ℕ}
    {R : Val → Assert} {J : String → Assert} {T : ℕ → Assert} {C : Option ℤ → Assert}
    {P : Assert} :
    AxStmtN K Γ δ n R J T C P .sSkip P := by
  intro ρ k Φ F m hcont hPF
  cases n with
  | zero => trivial
  | succ n' =>
    refine SafeN.step RCStep.skip ?_
    intro S' hstep
    cases hstep
    exact hcont.1 n' (Nat.le_succ n') m hPF

/-- Throw rule for `AxStmtN`. -/
theorem axN_throw {K : Arch} {Γ : TypeEnv} {δ : FunEnv} {n d : ℕ}
    {R : Val → Assert} {J : String → Assert} {T : ℕ → Assert} {C : Option ℤ → Assert}
    {Q : Assert} :
    AxStmtN K Γ δ n R J T C (T d) (.sThrow d) Q := by
  intro ρ k Φ F m hcont hTF
  cases n with
  | zero => trivial
  | succ n' =>
    refine SafeN.step RCStep.throwDown ?_
    intro S' hstep
    cases hstep
    exact hcont.2.2.2.1 n' (Nat.le_succ n') d m hTF

/-- Return rule for `AxStmtN`: if `P` guarantees `e` evaluates to `z` and entails `R (.vInt z)`,
then `sReturn (some e)` is safe. -/
theorem axN_return {K : Arch} {Γ : TypeEnv} {δ : FunEnv} {n : ℕ}
    {R : Val → Assert} {J : String → Assert} {T : ℕ → Assert} {C : Option ℤ → Assert}
    {P Q : Assert} {e : CExpr} {z : ℤ}
    (heval : ∀ ρ m, P ρ m → evalRVal K ρ m e = some z)
    (hR : Assert.entails P (R (.vInt z))) :
    AxStmtN K Γ δ n R J T C P (.sReturn (some e)) Q := by
  intro ρ k Φ F m hcont hPF
  cases n with
  | zero => trivial
  | succ n' =>
    rcases hPF with ⟨m1, m2, hd, hm, hP1, hF2⟩
    have he : evalRVal K (effStack k ρ) m e = some z := by
      rw [hm]
      exact evalRVal_union_left (heval _ m1 hP1)
    refine SafeN.step (RCStep.retDown he) ?_
    intro S' hstep
    cases hstep with
    | retDown he' =>
      rw [he] at he'
      cases he'
      exact hcont.2.1 n' (Nat.le_succ n') (.vInt z) m
        ⟨m1, m2, hd, hm, hR _ m1 hP1, hF2⟩

/-- Assignment statement rule for `AxStmtN` (`sDo (eAssign (eVar idx) rhs)`). -/
theorem axN_do_assign {K : Arch} {Γ : TypeEnv} {δ : FunEnv} {n idx : ℕ}
    {R : Val → Assert} {J : String → Assert} {T : ℕ → Assert} {C : Option ℤ → Assert}
    {P Q : Assert} {rhs : CExpr} {z : ℤ}
    (hupd : ∀ ρ m, P ρ m →
      ∃ a v, ρ[idx]? = some a ∧ m.cells a = some v ∧
        evalRVal K ρ m rhs = some z ∧ Q ρ (m.insert a (.vInt z))) :
    AxStmtN K Γ δ n R J T C P (.sDo (.eAssign (.eVar idx) rhs)) Q := by
  intro ρ k Φ F m hcont hPF
  cases n with
  | zero => trivial
  | succ n' =>
    rcases hPF with ⟨m1, m2, hd, hm, hP1, hF2⟩
    obtain ⟨a, v, hρa, hm1a, hreval, hQ1⟩ := hupd _ m1 hP1
    have hdo : evalDo K (effStack k ρ) m (.eAssign (.eVar idx) rhs) =
        some (Mem.union (m1.insert a (.vInt z)) m2) := by
      rw [hm]
      exact evalDo_assign_union hd hρa hm1a hreval
    have hm2a : m2.cells a = none := hd.cells_eq_none_of_some hm1a
    refine SafeN.step (RCStep.doStep hdo) ?_
    intro S' hstep
    cases hstep with
    | doStep hdo' =>
      rw [hdo] at hdo'
      cases hdo'
      exact hcont.1 n' (Nat.le_succ n') _
        ⟨m1.insert a (.vInt z), m2, Mem.disjoint_insert_left hd hm2a, rfl, hQ1, hF2⟩

/-- Sequential composition rule for `AxStmtN`. -/
theorem axN_comp {K : Arch} {Γ : TypeEnv} {δ : FunEnv} {n : ℕ}
    {R : Val → Assert} {J : String → Assert} {T : ℕ → Assert} {C : Option ℤ → Assert}
    {P M Q : Assert} {s1 s2 : CStmt}
    (h1 : AxStmtN K Γ δ n R J T C P s1 M)
    (h2 : AxStmtN K Γ δ n R J T C M s2 Q) :
    AxStmtN K Γ δ n R J T C P (.sComp s1 s2) Q := by
  intro ρ k Φ F m hcont hPF
  cases n with
  | zero => trivial
  | succ n' =>
    refine SafeN.step RCStep.compDown ?_
    intro S' hstep
    cases hstep
    have h1' := AxStmtN.mono (Nat.le_succ n') h1
    apply h1' ρ (.kComp s2 :: k) Φ F m ?_ (by simpa using hPF)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro j hj mem hMF
      cases j with
      | zero => trivial
      | succ j' =>
        refine SafeN.step RCStep.compUp ?_
        intro S'' hs
        cases hs
        have h2' := AxStmtN.mono (by omega : j' ≤ n' + 1) h2
        exact h2' ρ k Φ F mem (ContSafeN.mono (by omega) hcont) (by simpa using hMF)
    · intro j hj v mem hRF
      cases j with
      | zero => trivial
      | succ j' =>
        refine SafeN.step RCStep.compRet ?_
        intro S'' hs; cases hs
        exact hcont.2.1 j' (by omega) v mem (by simpa using hRF)
    · intro j hj l mem hJF
      cases j with
      | zero => trivial
      | succ j' =>
        refine SafeN.step RCStep.compGoto ?_
        intro S'' hs; cases hs
        exact hcont.2.2.1 j' (by omega) l mem (by simpa using hJF)
    · intro j hj d mem hTF
      cases j with
      | zero => trivial
      | succ j' =>
        refine SafeN.step RCStep.compThrow ?_
        intro S'' hs; cases hs
        exact hcont.2.2.2.1 j' (by omega) d mem (by simpa using hTF)
    · intro j hj c mem hCF
      cases j with
      | zero => trivial
      | succ j' =>
        refine SafeN.step RCStep.compSwitch ?_
        intro S'' hs; cases hs
        exact hcont.2.2.2.2 j' (by omega) c mem (by simpa using hCF)

/-- Conditional true-branch rule for `AxStmtN`. -/
theorem axN_if_true {K : Arch} {Γ : TypeEnv} {δ : FunEnv} {n : ℕ}
    {R : Val → Assert} {J : String → Assert} {T : ℕ → Assert} {C : Option ℤ → Assert}
    {P Q : Assert} {e : CExpr} {s1 s2 : CStmt} {z : ℤ}
    (heval : ∀ ρ m, P ρ m → evalRVal K ρ m e = some z) (hz : z ≠ 0)
    (h1 : AxStmtN K Γ δ n R J T C P s1 Q) :
    AxStmtN K Γ δ n R J T C P (.sIf e s1 s2) Q := by
  intro ρ k Φ F m hcont hPF
  cases n with
  | zero => trivial
  | succ n' =>
    rcases hPF with ⟨m1, m2, hd, hm, hP1, hF2⟩
    have he : evalRVal K (effStack k ρ) m e = some z := by
      rw [hm]
      exact evalRVal_union_left (heval _ m1 hP1)
    refine SafeN.step (RCStep.ifTrue he hz) ?_
    intro S' hstep
    cases hstep with
    | ifTrue he' _ =>
      have h1' := AxStmtN.mono (Nat.le_succ n') h1
      exact h1' ρ k Φ F m (ContSafeN.mono (Nat.le_succ n') hcont) ⟨m1, m2, hd, hm, hP1, hF2⟩
    | ifFalse he' =>
      rw [he] at he'
      cases he'
      exact False.elim (hz rfl)

/-- Conditional false-branch rule for `AxStmtN`. -/
theorem axN_if_false {K : Arch} {Γ : TypeEnv} {δ : FunEnv} {n : ℕ}
    {R : Val → Assert} {J : String → Assert} {T : ℕ → Assert} {C : Option ℤ → Assert}
    {P Q : Assert} {e : CExpr} {s1 s2 : CStmt}
    (heval : ∀ ρ m, P ρ m → evalRVal K ρ m e = some 0)
    (h2 : AxStmtN K Γ δ n R J T C P s2 Q) :
    AxStmtN K Γ δ n R J T C P (.sIf e s1 s2) Q := by
  intro ρ k Φ F m hcont hPF
  cases n with
  | zero => trivial
  | succ n' =>
    rcases hPF with ⟨m1, m2, hd, hm, hP1, hF2⟩
    have he : evalRVal K (effStack k ρ) m e = some 0 := by
      rw [hm]
      exact evalRVal_union_left (heval _ m1 hP1)
    refine SafeN.step (RCStep.ifFalse he) ?_
    intro S' hstep
    cases hstep with
    | ifTrue he' hne =>
      rw [he] at he'
      cases he'
      exact False.elim (hne rfl)
    | ifFalse _ =>
      have h2' := AxStmtN.mono (Nat.le_succ n') h2
      exact h2' ρ k Φ F m (ContSafeN.mono (Nat.le_succ n') hcont) ⟨m1, m2, hd, hm, hP1, hF2⟩

/-- Catch block rule for `AxStmtN`. -/
theorem axN_catch {K : Arch} {Γ : TypeEnv} {δ : FunEnv} {n : ℕ}
    {R : Val → Assert} {J : String → Assert} {T : ℕ → Assert} {C : Option ℤ → Assert}
    {P Q : Assert} {s : CStmt}
    (hs : AxStmtN K Γ δ n R J (Assert.catchThrowEnv Q T) C P s Q) :
    AxStmtN K Γ δ n R J T C P (.sCatch s) Q := by
  intro ρ k Φ F m hcont hPF
  cases n with
  | zero => trivial
  | succ n' =>
    refine SafeN.step RCStep.catchDown ?_
    intro S' hstep
    cases hstep
    have hs' := AxStmtN.mono (Nat.le_succ n') hs
    apply hs' ρ (.kCatch :: k) Φ F m ?_ (by simpa using hPF)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro j hj mem hQF
      cases j with
      | zero => trivial
      | succ j' =>
        refine SafeN.step RCStep.catchUp ?_
        intro S'' hs''; cases hs''
        exact hcont.1 j' (by omega) mem (by simpa using hQF)
    · intro j hj v mem hRF
      cases j with
      | zero => trivial
      | succ j' =>
        refine SafeN.step RCStep.catchRet ?_
        intro S'' hs''; cases hs''
        exact hcont.2.1 j' (by omega) v mem (by simpa using hRF)
    · intro j hj l mem hJF
      cases j with
      | zero => trivial
      | succ j' =>
        refine SafeN.step RCStep.catchGoto ?_
        intro S'' hs''; cases hs''
        exact hcont.2.2.1 j' (by omega) l mem (by simpa using hJF)
    · intro j hj d mem hTF
      cases j with
      | zero => trivial
      | succ j' =>
        cases d with
        | zero =>
          refine SafeN.step RCStep.catchThrowZero ?_
          intro S'' hs''; cases hs''
          exact hcont.1 j' (by omega) mem (by simpa using hTF)
        | succ d' =>
          refine SafeN.step RCStep.catchThrowSucc ?_
          intro S'' hs''; cases hs''
          exact hcont.2.2.2.1 j' (by omega) d' mem (by simpa using hTF)
    · intro j hj c mem hCF
      cases j with
      | zero => trivial
      | succ j' =>
        refine SafeN.step RCStep.catchSwitch ?_
        intro S'' hs''; cases hs''
        exact hcont.2.2.2.2 j' (by omega) c mem (by simpa using hCF)

/-- Helper unpacking `Assert.sep (Assert.liftLocal A) F (a :: ρ) m`: cell `a` is allocated and
freeing `a` leaves a heap satisfying `Assert.sep A F ρ (m.free a)`. -/
private theorem sep_liftLocal_free {A F : Assert} {a : ℕ} {ρ : Stack} {m : Mem}
    (h : Assert.sep (Assert.liftLocal A) (Assert.shift F) (a :: ρ) m) :
    m.cells a ≠ none ∧ Assert.sep A F ρ (m.free a) := by
  rcases h with ⟨m1, m2, hd12, hm, ⟨m1a, m1b, hdab, hm1, ⟨a', v, hρa, hm1a⟩, hA⟩, hF⟩
  simp only [List.getElem?_cons_zero, Option.some.injEq] at hρa
  subst hρa hm1a hm1
  rw [Mem.disjoint_union_left] at hd12
  have hm1ba : m1b.cells a = none := Mem.disjoint_singleton_left.mp hdab
  have hm2a : m2.cells a = none := Mem.disjoint_singleton_left.mp hd12.1
  have hma : m.cells a = some v := by
    rw [hm, Mem.union_assoc]
    exact Mem.cells_union_of_left (Mem.cells_singleton_self a v)
  refine ⟨by simp [hma], m1b, m2, hd12.2, ?_, hA, hF⟩
  rw [hm, Mem.union_assoc, Mem.free_union_singleton]
  rw [Mem.cells_union, hm1ba, hm2a]

/-- Local variable declaration rule `sLocal τ s` for `AxStmtN`: allocates a fresh uninitialized
cell `Val.vIndet` at de Bruijn index `0` and deallocates it on every exit path. -/
theorem axN_local {K : Arch} {Γ : TypeEnv} {δ : FunEnv} {n : ℕ} {τ : CType}
    {R : Val → Assert} {J : String → Assert} {T : ℕ → Assert} {C : Option ℤ → Assert}
    {P Q : Assert} {s : CStmt}
    (hs : AxStmtN K Γ δ n (fun v => Assert.liftLocal (R v)) (fun l => Assert.liftLocal (J l))
      (fun d => Assert.liftLocal (T d)) (fun c => Assert.liftLocal (C c))
      (Assert.sep (Assert.varPointsTo 0 .vIndet) (Assert.shift P)) s (Assert.liftLocal Q)) :
    AxStmtN K Γ δ n R J T C P (.sLocal τ s) Q := by
  intro ρ k Φ F m hcont hPF
  cases n with
  | zero => trivial
  | succ n' =>
    obtain ⟨a₀, ha₀⟩ := Mem.exists_fresh m
    refine SafeN.step (RCStep.localDown ha₀) ?_
    intro S' hstep
    cases hstep with
    | @localDown _ _ _ _ a ha =>
      rcases hPF with ⟨m1, m2, hd, hm, hP1, hF2⟩
      have hm1a : m1.cells a = none := by
        rw [hm, Mem.cells_union] at ha
        cases h1 : m1.cells a with
        | none => rfl
        | some v => simp [h1] at ha
      have hm2a : m2.cells a = none := by
        rw [hm, Mem.cells_union, hm1a] at ha
        exact ha
      have hdSing1 : Mem.Disjoint (Mem.singleton a .vIndet) m1 :=
        Mem.disjoint_singleton_left.mpr hm1a
      have hdSing2 : Mem.Disjoint (Mem.singleton a .vIndet) m2 :=
        Mem.disjoint_singleton_left.mpr hm2a
      have hs' := AxStmtN.mono (Nat.le_succ n') hs
      apply hs' ρ (.kLocal a τ :: k) Φ (Assert.shift F) (m.insert a .vIndet) ?_ ?_
      · refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro j hj mem hQF
          cases j with
          | zero => trivial
          | succ j' =>
            obtain ⟨halloc, hfree⟩ := sep_liftLocal_free (by simpa using hQF)
            refine SafeN.step (RCStep.localUp halloc) ?_
            intro S'' hs''; cases hs''
            exact hcont.1 j' (by omega) (mem.free a) hfree
        · intro j hj v mem hRF
          cases j with
          | zero => trivial
          | succ j' =>
            obtain ⟨halloc, hfree⟩ := sep_liftLocal_free (by simpa using hRF)
            refine SafeN.step (RCStep.localRet halloc) ?_
            intro S'' hs''; cases hs''
            exact hcont.2.1 j' (by omega) v (mem.free a) hfree
        · intro j hj l mem hJF
          cases j with
          | zero => trivial
          | succ j' =>
            obtain ⟨halloc, hfree⟩ := sep_liftLocal_free (by simpa using hJF)
            refine SafeN.step (RCStep.localGoto halloc) ?_
            intro S'' hs''; cases hs''
            exact hcont.2.2.1 j' (by omega) l (mem.free a) hfree
        · intro j hj d mem hTF
          cases j with
          | zero => trivial
          | succ j' =>
            obtain ⟨halloc, hfree⟩ := sep_liftLocal_free (by simpa using hTF)
            refine SafeN.step (RCStep.localThrow halloc) ?_
            intro S'' hs''; cases hs''
            exact hcont.2.2.2.1 j' (by omega) d (mem.free a) hfree
        · intro j hj c mem hCF
          cases j with
          | zero => trivial
          | succ j' =>
            obtain ⟨halloc, hfree⟩ := sep_liftLocal_free (by simpa using hCF)
            refine SafeN.step (RCStep.localSwitch halloc) ?_
            intro S'' hs''; cases hs''
            exact hcont.2.2.2.2 j' (by omega) c (mem.free a) hfree
      · simp only [effStack_kLocal]
        refine ⟨Mem.union (Mem.singleton a .vIndet) m1, m2,
          Mem.disjoint_union_left.mpr ⟨hdSing2, hd⟩, ?_,
          ⟨Mem.singleton a .vIndet, m1, hdSing1, rfl, ⟨a, rfl, rfl⟩, hP1⟩, hF2⟩
        rw [hm, Mem.union_assoc, Mem.union_singleton_eq_insert]

/-! ### Loop Unrolling Lemma (`main.tex:820-829`) and Adequacy (`main.tex:807`) -/

/-- Step-indexed loop unrolling rule in CH2O Core C axiomatic semantics:
peeling one iteration of `sLoop s` strictly increases the safety budget from `n` to `n + 1`,
enabling strong induction on `n` for coinductive diverging executions. -/
theorem ax_loop_unroll_step {K : Arch} {Γ : TypeEnv} {δ : FunEnv} {n : ℕ}
    {R : Val → Assert} {J : String → Assert} {T : ℕ → Assert} {C : Option ℤ → Assert}
    {P Q Q' : Assert} {s : CStmt}
    (hbody : AxStmtN K Γ δ n R J T C P s Q)
    (hrest : AxStmtN K Γ δ n R J T C Q (.sLoop s) Q') :
    AxStmtN K Γ δ (n + 1) R J T C P (.sLoop s) Q' := by
  intro ρ k Φ F m hcont hPF
  refine SafeN.step RCStep.loopDown ?_
  intro S' hstep
  cases hstep
  apply hbody ρ (.kLoop s :: k) Φ F m ?_ (by simpa using hPF)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro j hj mem hQF
    cases j with
    | zero => trivial
    | succ j' =>
      refine SafeN.step RCStep.loopUp ?_
      intro S'' hs''; cases hs''
      have hrest' := AxStmtN.mono (by omega : j' ≤ n) hrest
      exact hrest' ρ k Φ F mem (ContSafeN.mono (by omega) hcont) (by simpa using hQF)
  · intro j hj v mem hRF
    cases j with
    | zero => trivial
    | succ j' =>
      refine SafeN.step RCStep.loopRet ?_
      intro S'' hs''; cases hs''
      exact hcont.2.1 j' (by omega) v mem (by simpa using hRF)
  · intro j hj l mem hJF
    cases j with
    | zero => trivial
    | succ j' =>
      refine SafeN.step RCStep.loopGoto ?_
      intro S'' hs''; cases hs''
      exact hcont.2.2.1 j' (by omega) l mem (by simpa using hJF)
  · intro j hj d mem hTF
    cases j with
    | zero => trivial
    | succ j' =>
      refine SafeN.step RCStep.loopThrow ?_
      intro S'' hs''; cases hs''
      exact hcont.2.2.2.1 j' (by omega) d mem (by simpa using hTF)
  · intro j hj c mem hCF
    cases j with
    | zero => trivial
    | succ j' =>
      refine SafeN.step RCStep.loopSwitch ?_
      intro S'' hs''; cases hs''
      exact hcont.2.2.2.2 j' (by omega) c mem (by simpa using hCF)

/-- Loop unrolling in CH2O Core C axiomatic semantics (Lemma at `main.tex:820-829`,
`ch2o_extensions.v`): if one iteration of `s` takes `P` to `Q` and the remaining loop
`sLoop s` takes `Q` to `Q'` under non-local control environments `(R, J, T, C)`, then
`sLoop s` takes `P` to `Q'`. -/
theorem ax_loop_unroll {K : Arch} {Γ : TypeEnv} {δ : FunEnv}
    {R : Val → Assert} {J : String → Assert} {T : ℕ → Assert} {C : Option ℤ → Assert}
    {P Q Q' : Assert} {s : CStmt}
    (hbody : AxStmt K Γ δ R J T C P s Q)
    (hrest : AxStmt K Γ δ R J T C Q (.sLoop s) Q') :
    AxStmt K Γ δ R J T C P (.sLoop s) Q' := by
  intro n
  cases n with
  | zero =>
    intro _ _ _ _ _ _ _
    trivial
  | succ n' =>
    exact ax_loop_unroll_step (hbody n') (hrest n')

/-- Adequacy theorem for CH2O Core C axiomatic semantics (`ax_stmt_adequate`,
Krebbers Theorem 8.6.12; `main.tex:807`): an `AxStmt` judgment with return postcondition
`Assert.retInt K` and unsatisfiable normal/goto/throw/switch continuations implies small-step
progress or valid integer return along every multi-step `RCStepStar` execution. -/
theorem ax_stmt_adequate {K : Arch} {Γ : TypeEnv} {δ : FunEnv} {ρ : Stack}
    {P : Assert} {s : CStmt} {mLocals mFrame : Mem}
    (hax : AxStmt K Γ δ (Assert.retInt K) (fun _ => Assert.false) (fun _ => Assert.false)
      (fun _ => Assert.false) P s Assert.false)
    (hd : Mem.Disjoint mLocals mFrame) (hP : P ρ mLocals)
    {S : CState} (hstar : RCStepStar K Γ δ ρ (CState.init s (Mem.union mLocals mFrame)) S) :
    (∃ S', RCStep K Γ δ ρ S S') ∨ (∃ z m, K.inRange z ∧ S = CState.retVal z m) := by
  let Φ : CState → Prop := fun st => ∃ z m, K.inRange z ∧ st = CState.retVal z m
  have hterm : ∀ st st', Φ st → ¬ RCStep K Γ δ ρ st st' := by
    rintro st st' ⟨z, m, _, rfl⟩
    exact not_rcStep_retVal K Γ δ ρ z m st'
  have hsafe : ∀ n, SafeN K Γ δ ρ Φ n (CState.init s (Mem.union mLocals mFrame)) := by
    intro n
    rw [CState.init_eq]
    apply hax n ρ [] Φ (fun _ m => m = mFrame) (Mem.union mLocals mFrame) ?_
      ⟨mLocals, mFrame, hd, rfl, by simpa [effStack_nil] using hP, rfl⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro _ _ _ hQF
      exact False.elim (Assert.false_sep_elim _ _ _ hQF)
    · intro j _ v mem hRF
      cases j with
      | zero => trivial
      | succ _ =>
        rcases hRF with ⟨_, _, _, _, ⟨z, rfl, hz⟩, _⟩
        exact Or.inl ⟨z, mem, hz, (CState.retVal_eq z mem).symm⟩
    · intro _ _ _ _ hJF
      exact False.elim (Assert.false_sep_elim _ _ _ hJF)
    · intro _ _ _ _ hTF
      exact False.elim (Assert.false_sep_elim _ _ _ hTF)
    · intro _ _ _ _ hCF
      exact False.elim (Assert.false_sep_elim _ _ _ hCF)
  rcases safeN_of_reflTransGen hterm hstar hsafe with hΦ | hprog
  · exact Or.inr hΦ
  · exact Or.inl hprog

end Papers.arxiv_2308_15567

