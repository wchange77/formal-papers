module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lee Zheng Han, Umang Mathur, "Fixed
   Parameter Tractable Linearizability Monitoring", arXiv:2509.05586,
   https://arxiv.org/abs/2509.05586, DOI: https://doi.org/10.1145/3808315. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_05586.Defs

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option

/-!
# Order-Oblivious and $\alpha$-Order-Oblivious Data Types (Section 4)

Formalization of Section 4 of *Fixed Parameter Tractable Linearizability Monitoring*
(`arXiv:2509.05586`, `order-oblivious.tex`, `oodt.tex`, `oodt-specs.tex`, `k-oodt.tex`,
`k-oodt-specs.tex`, `oodt-algo.tex`, `algo/oodt.tex`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **OODTs and $\alpha$-OODTs (Definitions 4.1 & 4.3)**:
   `IsOODT`, `IsAlphaOODT`, `isOODT_iff_one_oodt`, and the $\alpha$-OODT hierarchy
   `IsAlphaOODT.mono` (`OODTs = 1-OODTs ⊆ 2-OODTs ⊆ ...`).
2. **Figure 2 Sequential Specifications & Proposition 4.2 (`prop_4_2_oodt_catalog`)**:
   Full `Cslib.LTS` specifications and proofs of `IsOODT` for all nine ADTs:
   `setSpec`, `multisetSpec`, `priorityQueueSpec`, `counterSpec`, `faaRegisterSpec`,
   `semaphoreSpec`, `casRegisterSpec`, `mutexSpec`, and `sizeVisibleStackSpec`, together with
   public counterexamples for the two literal Figure-2 rule typos (`not_isOODT_literalCasSpec` for
   `oodt-specs.tex:138` and `not_isOODT_literalMutexSpec` for `oodt-specs.tex:153`).
3. **Figure 3 Sequential Specifications & Proposition 4.4 (`prop_4_4_register_and_map`)**:
   `registerSpec` (not an OODT when `|V| ≥ 2`, `(|V| + 1)`-OODT for finite `V`) and `mapSpec`
   (`(|V| + 1)`-OODT on a single key, `((|V| + 1) ^ |K|)`-OODT on finite `K, V`, plus public
   counterexample `not_remove_effective_literalMapSpec` for the conclusion typo on
   `k-oodt-specs.tex:29`).
4. **Algorithm 1 (`oodtLin`) & Theorem 4.5 (`thm_4_5_alpha_oodt_fpt`)**:
   Layered representative-pruning monitor on `frontierGraph H` with exact linearizability
   equivalence and FPT query/time complexity `O(α * n * k * 2 ^ k * mem_D(n))`.
-/

public section

namespace Papers.arxiv_2509_05586

open PaperLib
open PaperLib.FormalLanguage

section OODTDefinitions

/-- **Definition 4.1 (Order-Oblivious Data Type)** (`oodt.tex:38-44`): an ADT `D` is an OODT if
any two feasible sequential traces `w₁, w₂ ∈ D.seqSpec` that are permutations of each other are
Myhill–Nerode indistinguishable with respect to `D.seqSpec`. -/
@[expose]
def IsOODT {State Alpha : Type*} (D : ADTSpec State Alpha) : Prop :=
  IsOrderOblivious D.seqSpec

/-- **Definition 4.3 ($\alpha$-Order-Oblivious Data Type)** (`k-oodt.tex:27-39`): an ADT `D` is an
`α`-OODT if there exists a finite deterministic transition system with `α` states such that any two
feasible permutations reaching the same control state are indistinguishable in `D.seqSpec`. -/
@[expose]
def IsAlphaOODT {State Alpha : Type*} (alpha : ℕ) (D : ADTSpec State Alpha) : Prop :=
  IsAlphaOrderOblivious alpha D.seqSpec

/-- Characterization of `IsAlphaOODT`. -/
theorem isAlphaOODT_iff {State Alpha : Type*} {alpha : ℕ} {D : ADTSpec State Alpha} :
    IsAlphaOODT alpha D ↔ IsAlphaOrderOblivious alpha D.seqSpec :=
  Iff.rfl

/-- OODTs coincide with `1`-OODTs (`k-oodt.tex:58-60`). -/
theorem isOODT_iff_one_oodt {State Alpha : Type*} {D : ADTSpec State Alpha} :
    IsOODT D ↔ IsAlphaOODT 1 D :=
  isOrderOblivious_iff_one

/-- Monotonicity of the `α`-OODT hierarchy `1-OODTs ⊆ 2-OODTs ⊆ ...` (`k-oodt.tex:59-60`). -/
theorem IsAlphaOODT.mono {State Alpha : Type*} {α₁ α₂ : ℕ} {D : ADTSpec State Alpha}
    (hα₁ : 1 ≤ α₁) (hle : α₁ ≤ α₂) (h : IsAlphaOODT α₁ D) : IsAlphaOODT α₂ D :=
  IsAlphaOrderOblivious.mono hα₁ hle h

/-- Sufficient criterion for `IsOODT` on a deterministic `ADTSpec`: if any two multi-step runs from
`D.init` over permutation-equivalent words reach equal ADT states, then `D` is an OODT. -/
theorem isOODT_of_deterministic_state_eq {State Alpha : Type*} (D : ADTSpec State Alpha)
    [D.lts.Deterministic]
    (heq : ∀ {w₁ w₂ : List Alpha} {s₁ s₂ : State},
      w₁.Perm w₂ → D.lts.MTr D.init w₁ s₁ → D.lts.MTr D.init w₂ s₂ → s₁ = s₂) :
    IsOODT D := by
  rw [IsOODT, isOrderOblivious_iff]
  intro w₁ w₂ hw₁ hw₂ hperm
  obtain ⟨s₁, hm₁⟩ := hw₁
  obtain ⟨s₂, hm₂⟩ := hw₂
  have hs : s₁ = s₂ := heq hperm hm₁ hm₂
  subst hs
  exact indistinguishable_of_deterministic_mTr_eq D.lts hm₁ hm₂

end OODTDefinitions

section PermSumHelpers

private def intListSum : List ℤ → ℤ
  | [] => 0
  | x :: xs => x + intListSum xs

private theorem intListSum_eq_of_perm {l₁ l₂ : List ℤ} (hp : l₁.Perm l₂) :
    intListSum l₁ = intListSum l₂ := by
  induction hp with
  | nil => rfl
  | cons _ _ ih => simp [intListSum, ih]
  | swap _ _ _ => simp only [intListSum]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem mtr_additive_inv {State Alpha : Type*} {lts : Cslib.LTS State Alpha}
    (val : State → ℤ) (delta : Alpha → ℤ)
    (hstep : ∀ u op v, lts.Tr u op v → val v = val u + delta op)
    {s₀ s : State} {w : List Alpha} (hm : lts.MTr s₀ w s) :
    val s = val s₀ + intListSum (w.map delta) := by
  induction hm with
  | refl => simp [intListSum]
  | stepL htr _ ih =>
    rw [ih, hstep _ _ _ htr]
    simp only [List.map_cons, intListSum]
    omega

private def natListSum : List ℕ → ℕ
  | [] => 0
  | x :: xs => x + natListSum xs

private theorem natListSum_eq_of_perm {l₁ l₂ : List ℕ} (hp : l₁.Perm l₂) :
    natListSum l₁ = natListSum l₂ := by
  induction hp with
  | nil => rfl
  | cons _ _ ih => simp [natListSum, ih]
  | swap _ _ _ => simp only [natListSum]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem mtr_nat_additive_inv {State Alpha : Type*} {lts : Cslib.LTS State Alpha}
    (val : State → ℕ) (delta : Alpha → ℕ)
    (hstep : ∀ u op v, lts.Tr u op v → val v = val u + delta op)
    {s₀ s : State} {w : List Alpha} (hm : lts.MTr s₀ w s) :
    val s = val s₀ + natListSum (w.map delta) := by
  induction hm with
  | refl => simp [natListSum]
  | stepL htr _ ih =>
    rw [ih, hstep _ _ _ htr]
    simp only [List.map_cons, natListSum]
    omega

private theorem mtr_flts_eq {State Alpha : Type*} {lts : Cslib.LTS State Alpha}
    (A : Cslib.FLTS State Alpha)
    (hstep : ∀ u op v, lts.Tr u op v → A.tr u op = v)
    {s₀ s : State} {w : List Alpha} (hm : lts.MTr s₀ w s) :
    A.mtr s₀ w = s := by
  induction hm with
  | refl => rfl
  | stepL htr _ ih =>
    change A.mtr (A.tr _ _) _ = _
    rw [hstep _ _ _ htr]
    exact ih

end PermSumHelpers

section Figure2OODTSpecs

/-! ### 1. Set (`oodt-specs.tex:6-26`) -/

/-- Methods of the `Set` and `Multiset` ADTs (`oodt-specs.tex:7, 31`). -/
inductive SetMethod where
  | add
  | remove
  | contains
  deriving DecidableEq

/-- Sequential specification of `Set` over value domain `V` (`oodt-specs.tex:6-26`). -/
noncomputable def setSpec (V : Type*) : ADTSpec (Finset V) (AbstractOp SetMethod V Bool) := by
  classical
  exact
    { lts :=
        { Tr := fun s op s' ↦
            match op.method, op.ret with
            | .add, true => op.arg ∉ s ∧ s' = insert op.arg s
            | .add, false => op.arg ∈ s ∧ s' = s
            | .remove, true => op.arg ∈ s ∧ s' = s.erase op.arg
            | .remove, false => op.arg ∉ s ∧ s' = s
            | .contains, true => op.arg ∈ s ∧ s' = s
            | .contains, false => op.arg ∉ s ∧ s' = s }
      init := ∅ }

instance instDeterministicSetSpec (V : Type*) : (setSpec V).lts.Deterministic where
  deterministic s op s₁ s₂ h₁ h₂ := by
    classical
    unfold setSpec at h₁ h₂
    rcases op with ⟨m, arg, ret⟩
    cases m <;> cases ret <;> exact h₁.2.trans h₂.2.symm

theorem isOODT_setSpec (V : Type*) : IsOODT (setSpec V) := by
  classical
  refine isOODT_of_deterministic_state_eq (setSpec V) fun {w₁ w₂ s₁ s₂} hperm hm₁ hm₂ ↦ ?_
  let val (x : V) (s : Finset V) : ℤ := if x ∈ s then 1 else 0
  let delta (x : V) (op : AbstractOp SetMethod V Bool) : ℤ :=
    match op.method, op.ret with
    | .add, true => if op.arg = x then 1 else 0
    | .remove, true => if op.arg = x then -1 else 0
    | _, _ => 0
  have hstep : ∀ (x : V) u op v, (setSpec V).lts.Tr u op v →
      val x v = val x u + delta x op := by
    intro x u op v htr
    unfold setSpec at htr
    rcases op with ⟨m, arg, ret⟩
    cases m <;> cases ret <;> rcases htr with ⟨hmem, rfl⟩
    · simp [val, delta]
    · by_cases hxv : x = arg
      · subst hxv; simp [val, delta, hmem]
      · have hne : arg ≠ x := fun h ↦ hxv h.symm
        simp [val, delta, hxv, hne]
    · simp [val, delta]
    · by_cases hxv : x = arg
      · subst hxv; simp [val, delta, hmem]
      · have hne : arg ≠ x := fun h ↦ hxv h.symm
        simp [val, delta, hxv, hne]
    · simp [val, delta]
    · simp [val, delta]
  ext x
  have h1 := mtr_additive_inv (val x) (delta x) (hstep x) hm₁
  have h2 := mtr_additive_inv (val x) (delta x) (hstep x) hm₂
  have hsum := intListSum_eq_of_perm (hperm.map (delta x))
  have hinit : val x (setSpec V).init = 0 := by simp [val, setSpec]
  have heq : val x s₁ = val x s₂ := by omega
  by_cases hx₁ : x ∈ s₁ <;> by_cases hx₂ : x ∈ s₂
  · simp [hx₁, hx₂]
  · simp [val, hx₁, hx₂] at heq
  · simp [val, hx₁, hx₂] at heq
  · simp [hx₁, hx₂]

/-! ### 2. Multiset (`oodt-specs.tex:30-46`) -/

/-- Sequential specification of `Multiset` (`S_mset = [V → ℕ]`, `s_0 = λ v. 0`,
`oodt-specs.tex:30-46`). -/
noncomputable def multisetSpec (V : Type*) : ADTSpec (V → ℕ) (AbstractOp SetMethod V Bool) := by
  classical
  exact
    { lts :=
        { Tr := fun s op s' ↦
            match op.method, op.ret with
            | .add, true => s' = fun x ↦ if x = op.arg then s x + 1 else s x
            | .add, false => False
            | .remove, true => 0 < s op.arg ∧ s' = fun x ↦ if x = op.arg then s x - 1 else s x
            | .remove, false => s op.arg = 0 ∧ s' = s
            | .contains, true => 0 < s op.arg ∧ s' = s
            | .contains, false => s op.arg = 0 ∧ s' = s }
      init := fun _ ↦ 0 }

instance instDeterministicMultisetSpec (V : Type*) : (multisetSpec V).lts.Deterministic where
  deterministic s op s₁ s₂ h₁ h₂ := by
    classical
    unfold multisetSpec at h₁ h₂
    rcases op with ⟨m, arg, ret⟩
    cases m <;> cases ret
    · exact False.elim h₁
    · exact h₁.trans h₂.symm
    · exact h₁.2.trans h₂.2.symm
    · exact h₁.2.trans h₂.2.symm
    · exact h₁.2.trans h₂.2.symm
    · exact h₁.2.trans h₂.2.symm

theorem isOODT_multisetSpec (V : Type*) : IsOODT (multisetSpec V) := by
  classical
  refine isOODT_of_deterministic_state_eq (multisetSpec V) fun {w₁ w₂ s₁ s₂} hperm hm₁ hm₂ ↦ ?_
  let val (x : V) (s : V → ℕ) : ℤ := s x
  let delta (x : V) (op : AbstractOp SetMethod V Bool) : ℤ :=
    match op.method, op.ret with
    | .add, true => if x = op.arg then 1 else 0
    | .remove, true => if x = op.arg then -1 else 0
    | _, _ => 0
  have hstep : ∀ (x : V) u op v, (multisetSpec V).lts.Tr u op v →
      val x v = val x u + delta x op := by
    intro x u op v htr
    unfold multisetSpec at htr
    rcases op with ⟨m, arg, ret⟩
    cases m <;> cases ret
    · exact False.elim htr
    · subst htr
      by_cases hxv : x = arg <;> simp [val, delta, hxv]
    · rcases htr with ⟨_, rfl⟩
      simp [val, delta]
    · rcases htr with ⟨hpos, rfl⟩
      dsimp only at hpos
      by_cases hxv : x = arg
      · subst hxv; simp [val, delta]; omega
      · simp [val, delta, hxv]
    · rcases htr with ⟨_, rfl⟩
      simp [val, delta]
    · rcases htr with ⟨_, rfl⟩
      simp [val, delta]
  funext x
  have h1 := mtr_additive_inv (val x) (delta x) (hstep x) hm₁
  have h2 := mtr_additive_inv (val x) (delta x) (hstep x) hm₂
  have hsum := intListSum_eq_of_perm (hperm.map (delta x))
  have heq : (s₁ x : ℤ) = (s₂ x : ℤ) := by
    simp only [val] at h1 h2
    omega
  omega

/-! ### 3. Priority Queue (`oodt-specs.tex:50-72`) -/

/-- Methods of `PriorityQueue` (`oodt-specs.tex:51`). -/
inductive PQueueMethod where
  | enq
  | deq
  | peek
  deriving DecidableEq

/-- Return values of `PriorityQueue` (`oodt-specs.tex:58-70`). -/
inductive PQueueRet (V : Type*) where
  | ok
  | fail
  | val (v : V)
  deriving DecidableEq

private def listElemCount {V : Type*} [DecidableEq V] (x : V) : List V → ℕ
  | [] => 0
  | y :: ys => (if y = x then 1 else 0) + listElemCount x ys

private theorem listElemCount_pos_iff {V : Type*} [DecidableEq V] {x : V} {l : List V} :
    0 < listElemCount x l ↔ x ∈ l := by
  induction l with
  | nil => simp [listElemCount]
  | cons y ys ih =>
    simp only [listElemCount, List.mem_cons]
    by_cases hyx : y = x
    · subst hyx; simp
    · have hxy : x ≠ y := fun h ↦ hyx h.symm
      simp [hyx, hxy, ← ih]

private theorem listElemCount_append {V : Type*} [DecidableEq V] (x : V) (l₁ l₂ : List V) :
    listElemCount x (l₁ ++ l₂) = listElemCount x l₁ + listElemCount x l₂ := by
  induction l₁ with
  | nil => simp [listElemCount]
  | cons _ _ ih => simp only [List.cons_append, listElemCount, ih]; omega

private theorem listElemCount_eq_of_perm {V : Type*} [DecidableEq V] (x : V) {l₁ l₂ : List V}
    (hp : l₁.Perm l₂) : listElemCount x l₁ = listElemCount x l₂ := by
  induction hp with
  | nil => rfl
  | cons _ _ ih => simp [listElemCount, ih]
  | swap _ _ _ => simp only [listElemCount]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem sorted_eq_of_count_eq {V : Type*} [LinearOrder V] [DecidableEq V] :
    ∀ {l₁ l₂ : List V},
      List.Pairwise (· ≤ ·) l₁ → List.Pairwise (· ≤ ·) l₂ →
      (∀ x : V, listElemCount x l₁ = listElemCount x l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, hcnt => by
    have := hcnt b
    simp only [listElemCount, ↓reduceIte] at this
    omega
  | a :: _, [], _, _, hcnt => by
    have := hcnt a
    simp only [listElemCount, ↓reduceIte] at this
    omega
  | a :: t₁, b :: t₂, hp₁, hp₂, hcnt => by
    obtain ⟨ha₁, ht₁⟩ := List.pairwise_cons.mp hp₁
    obtain ⟨hb₂, ht₂⟩ := List.pairwise_cons.mp hp₂
    have ha_in₂ : a ∈ b :: t₂ := by
      rw [← listElemCount_pos_iff, ← hcnt a]; simp [listElemCount]
    have hb_in₁ : b ∈ a :: t₁ := by
      rw [← listElemCount_pos_iff, hcnt b]; simp [listElemCount]
    have hba : b ≤ a := by
      rcases List.mem_cons.mp ha_in₂ with rfl | hat₂
      · exact le_rfl
      · exact hb₂ a hat₂
    have hab : a ≤ b := by
      rcases List.mem_cons.mp hb_in₁ with rfl | hbt₁
      · exact le_rfl
      · exact ha₁ b hbt₁
    have heq : a = b := le_antisymm hab hba
    subst heq
    refine congrArg (a :: ·) (sorted_eq_of_count_eq ht₁ ht₂ fun x ↦ ?_)
    have hx := hcnt x
    simp only [listElemCount] at hx
    omega

/-- Sequential specification of `PriorityQueue` over `[LinearOrder V]` (`oodt-specs.tex:50-72`). -/
def priorityQueueSpec (V : Type*) [LinearOrder V] :
    ADTSpec (List V) (AbstractOp PQueueMethod (Option V) (PQueueRet V)) where
  lts :=
    { Tr := fun s op s' ↦
        match op.method, op.arg, op.ret with
        | .enq, some v, .ok =>
          List.Pairwise (· ≤ ·) s ∧ List.Pairwise (· ≤ ·) s' ∧ s'.Perm (v :: s)
        | .peek, none, .val v =>
          List.Pairwise (· ≤ ·) s ∧ s' = s ∧ ∃ s'', s = s'' ++ [v]
        | .deq, none, .val v =>
          List.Pairwise (· ≤ ·) s ∧ s = s' ++ [v]
        | .peek, none, .fail => s = [] ∧ s' = []
        | .deq, none, .fail => s = [] ∧ s' = []
        | _, _, _ => False }
  init := []

instance instDeterministicPriorityQueueSpec (V : Type*) [LinearOrder V] :
    (priorityQueueSpec V).lts.Deterministic where
  deterministic s op s₁ s₂ h₁ h₂ := by
    classical
    unfold priorityQueueSpec at h₁ h₂
    rcases op with ⟨m, arg, ret⟩
    cases m <;> cases arg <;> cases ret <;> try exact False.elim h₁
    · exact sorted_eq_of_count_eq h₁.2.1 h₂.2.1 fun x ↦
        (listElemCount_eq_of_perm x h₁.2.2).trans (listElemCount_eq_of_perm x h₂.2.2).symm
    · exact h₁.2.trans h₂.2.symm
    · exact List.append_inj_left' (h₁.2.symm.trans h₂.2) rfl
    · exact h₁.2.trans h₂.2.symm
    · exact h₁.2.1.trans h₂.2.1.symm

theorem isOODT_priorityQueueSpec (V : Type*) [LinearOrder V] :
    IsOODT (priorityQueueSpec V) := by
  classical
  refine isOODT_of_deterministic_state_eq (priorityQueueSpec V)
    fun {w₁ w₂ s₁ s₂} hperm hm₁ hm₂ ↦ ?_
  let val (x : V) (s : List V) : ℤ := listElemCount x s
  let delta (x : V) (op : AbstractOp PQueueMethod (Option V) (PQueueRet V)) : ℤ :=
    match op.method, op.arg, op.ret with
    | .enq, some v, .ok => if v = x then 1 else 0
    | .deq, none, .val v => if v = x then -1 else 0
    | _, _, _ => 0
  have hstep_sort : ∀ u op v, (priorityQueueSpec V).lts.Tr u op v →
      List.Pairwise (· ≤ ·) u → List.Pairwise (· ≤ ·) v := by
    intro u op v htr hsort
    unfold priorityQueueSpec at htr
    rcases op with ⟨m, arg, ret⟩
    cases m <;> cases arg <;> cases ret <;> try exact False.elim htr
    · exact htr.2.1
    · exact htr.2 ▸ List.Pairwise.nil
    · exact (List.pairwise_append.mp (htr.2 ▸ htr.1)).1
    · exact htr.2 ▸ List.Pairwise.nil
    · exact htr.2.1 ▸ hsort
  have hmtr_sort : ∀ {s₀ s : List V} {w : List (AbstractOp PQueueMethod (Option V) (PQueueRet V))},
      (priorityQueueSpec V).lts.MTr s₀ w s → List.Pairwise (· ≤ ·) s₀ →
        List.Pairwise (· ≤ ·) s := by
    intro s₀ s w hm
    induction hm with
    | refl => exact id
    | stepL htr _ ih => exact fun hs₀ ↦ ih (hstep_sort _ _ _ htr hs₀)
  have hstep_cnt : ∀ (x : V) u op v, (priorityQueueSpec V).lts.Tr u op v →
      val x v = val x u + delta x op := by
    intro x u op v htr
    unfold priorityQueueSpec at htr
    rcases op with ⟨m, arg, ret⟩
    cases m <;> cases arg <;> cases ret <;> try exact False.elim htr
    · rename_i elem
      have hc := listElemCount_eq_of_perm x htr.2.2
      simp only [listElemCount] at hc
      by_cases hex : elem = x
      · subst hex; simp [val, delta, hc]; omega
      · simp [val, delta, hc, hex]
    · rcases htr with ⟨rfl, rfl⟩; simp [val, delta]
    · rename_i elem
      rcases htr with ⟨_, hu_eq⟩
      have hc : listElemCount x u = listElemCount x v + listElemCount x [elem] := by
        rw [hu_eq, listElemCount_append]
      simp only [listElemCount] at hc
      by_cases hex : elem = x <;> simp [val, delta, hc, hex]
    · rcases htr with ⟨rfl, rfl⟩; simp [val, delta]
    · rcases htr with ⟨_, rfl, _⟩; simp [val, delta]
  refine sorted_eq_of_count_eq (hmtr_sort hm₁ List.Pairwise.nil)
    (hmtr_sort hm₂ List.Pairwise.nil) fun x ↦ ?_
  have h1 := mtr_additive_inv (val x) (delta x) (hstep_cnt x) hm₁
  have h2 := mtr_additive_inv (val x) (delta x) (hstep_cnt x) hm₂
  have hsum := intListSum_eq_of_perm (hperm.map (delta x))
  simp only [val] at h1 h2
  omega

/-! ### 4. Counter (`oodt-specs.tex:76-91`) -/

/-- Methods of `Counter` (`oodt-specs.tex:77`). -/
inductive CounterMethod where
  | inc
  | dec
  | get
  deriving DecidableEq

/-- Return values of `Counter` (`oodt-specs.tex:83-89`). -/
inductive CounterRet where
  | ok
  | fail
  | val (n : ℕ)
  deriving DecidableEq

/-- Sequential specification of `Counter` (`S_cnt = ℕ`, `s_0 = 0`, `oodt-specs.tex:76-91`). -/
def counterSpec : ADTSpec ℕ (AbstractOp CounterMethod Unit CounterRet) where
  lts :=
    { Tr := fun s op s' ↦
        match op.method, op.ret with
        | .inc, .ok => s' = s + 1
        | .dec, .ok => 0 < s ∧ s' = s - 1
        | .dec, .fail => s = 0 ∧ s' = 0
        | .get, .val v => s = v ∧ s' = v
        | _, _ => False }
  init := 0

instance instDeterministicCounterSpec : counterSpec.lts.Deterministic where
  deterministic s op s₁ s₂ h₁ h₂ := by
    unfold counterSpec at h₁ h₂
    rcases op with ⟨m, _, ret⟩
    cases m <;> cases ret <;> try exact False.elim h₁
    · exact h₁.trans h₂.symm
    · exact h₁.2.trans h₂.2.symm
    · exact h₁.2.trans h₂.2.symm
    · exact h₁.2.trans h₂.2.symm

theorem isOODT_counterSpec : IsOODT counterSpec := by
  refine isOODT_of_deterministic_state_eq counterSpec fun {w₁ w₂ s₁ s₂} hperm hm₁ hm₂ ↦ ?_
  let val (s : ℕ) : ℤ := s
  let delta (op : AbstractOp CounterMethod Unit CounterRet) : ℤ :=
    match op.method, op.ret with
    | .inc, .ok => 1
    | .dec, .ok => -1
    | _, _ => 0
  have hstep : ∀ u op v, counterSpec.lts.Tr u op v → val v = val u + delta op := by
    intro u op v htr
    unfold counterSpec at htr
    rcases op with ⟨m, _, ret⟩
    cases m <;> cases ret <;> try exact False.elim htr
    · subst htr; simp [val, delta]
    · rcases htr with ⟨hpos, rfl⟩; simp [val, delta]; omega
    · rcases htr with ⟨rfl, rfl⟩; simp [val, delta]
    · rcases htr with ⟨rfl, rfl⟩; simp [val, delta]
  have h1 := mtr_additive_inv val delta hstep hm₁
  have h2 := mtr_additive_inv val delta hstep hm₂
  have hsum := intListSum_eq_of_perm (hperm.map delta)
  simp only [val] at h1 h2
  omega

/-! ### 5. Fetch-and-Add Register (`oodt-specs.tex:95-105`) -/

/-- Methods of `FAARegister` (`oodt-specs.tex:96`). -/
inductive FAAMethod where
  | read
  | faa
  deriving DecidableEq

/-- Return values of `FAARegister` (`oodt-specs.tex:101-103`). -/
inductive FAARet where
  | ok
  | val (n : ℕ)
  deriving DecidableEq

/-- Sequential specification of `FAARegister` (`oodt-specs.tex:95-105`). -/
def faaRegisterSpec : ADTSpec ℕ (AbstractOp FAAMethod ℕ FAARet) where
  lts :=
    { Tr := fun s op s' ↦
        match op.method, op.ret with
        | .read, .ok => s = op.arg ∧ s' = op.arg
        | .faa, .val old => s = old ∧ s' = s + op.arg
        | _, _ => False }
  init := 0

instance instDeterministicFAARegisterSpec : faaRegisterSpec.lts.Deterministic where
  deterministic s op s₁ s₂ h₁ h₂ := by
    unfold faaRegisterSpec at h₁ h₂
    rcases op with ⟨m, _, ret⟩
    cases m <;> cases ret <;> try exact False.elim h₁
    · exact h₁.2.trans h₂.2.symm
    · exact h₁.2.trans h₂.2.symm

theorem isOODT_faaRegisterSpec : IsOODT faaRegisterSpec := by
  refine isOODT_of_deterministic_state_eq faaRegisterSpec fun {w₁ w₂ s₁ s₂} hperm hm₁ hm₂ ↦ ?_
  let delta (op : AbstractOp FAAMethod ℕ FAARet) : ℕ :=
    match op.method, op.ret with
    | .faa, .val _ => op.arg
    | _, _ => 0
  have hstep : ∀ u op v, faaRegisterSpec.lts.Tr u op v → v = u + delta op := by
    intro u op v htr
    unfold faaRegisterSpec at htr
    rcases op with ⟨m, _, ret⟩
    cases m <;> cases ret <;> try exact False.elim htr
    · rcases htr with ⟨rfl, rfl⟩; simp [delta]
    · rcases htr with ⟨rfl, rfl⟩; simp [delta]
  have h1 := mtr_nat_additive_inv id delta hstep hm₁
  have h2 := mtr_nat_additive_inv id delta hstep hm₂
  have hsum := natListSum_eq_of_perm (hperm.map delta)
  simp only [id] at h1 h2
  omega

/-! ### 6. Counting Semaphore with `ℓ` Permits (`oodt-specs.tex:109-124`) -/

/-- Synchronization methods `acq` and `rel` (`oodt-specs.tex:110, 147`). -/
inductive SyncMethod where
  | acq
  | rel
  deriving DecidableEq

/-- Sequential specification of a counting semaphore with `ℓ` permits (`oodt-specs.tex:109-124`). -/
def semaphoreSpec (ℓ : ℕ) : ADTSpec ℕ (AbstractOp SyncMethod Unit Bool) where
  lts :=
    { Tr := fun s op s' ↦
        match op.method, op.ret with
        | .acq, true => 0 < s ∧ s' = s - 1
        | .acq, false => s = 0 ∧ s' = 0
        | .rel, true => s < ℓ ∧ s' = s + 1
        | .rel, false => s = ℓ ∧ s' = ℓ }
  init := ℓ

instance instDeterministicSemaphoreSpec (ℓ : ℕ) : (semaphoreSpec ℓ).lts.Deterministic where
  deterministic s op s₁ s₂ h₁ h₂ := by
    unfold semaphoreSpec at h₁ h₂
    rcases op with ⟨m, _, ret⟩
    cases m <;> cases ret <;> exact h₁.2.trans h₂.2.symm

theorem isOODT_semaphoreSpec (ℓ : ℕ) : IsOODT (semaphoreSpec ℓ) := by
  refine isOODT_of_deterministic_state_eq (semaphoreSpec ℓ) fun {w₁ w₂ s₁ s₂} hperm hm₁ hm₂ ↦ ?_
  let val (s : ℕ) : ℤ := s
  let delta (op : AbstractOp SyncMethod Unit Bool) : ℤ :=
    match op.method, op.ret with
    | .acq, true => -1
    | .rel, true => 1
    | _, false => 0
  have hstep : ∀ u op v, (semaphoreSpec ℓ).lts.Tr u op v → val v = val u + delta op := by
    intro u op v htr
    unfold semaphoreSpec at htr
    rcases op with ⟨m, _, ret⟩
    cases m <;> cases ret <;> rcases htr with ⟨hcond, rfl⟩ <;> simp [val, delta] <;> omega
  have h1 := mtr_additive_inv val delta hstep hm₁
  have h2 := mtr_additive_inv val delta hstep hm₂
  have hsum := intListSum_eq_of_perm (hperm.map delta)
  simp only [val] at h1 h2
  omega

/-! ### 7. Compare-and-Swap Register (`oodt-specs.tex:128-142` & `oodt.tex:79-83`) -/

/-- Methods of `CASRegister` (`oodt-specs.tex:129`). -/
inductive CASMethod where
  | read
  | cas
  deriving DecidableEq

/-- Return values of `CASRegister` (`oodt-specs.tex:134-140`). -/
inductive CASRet (V : Type*) where
  | ok
  | fail
  | val (u : Option V)
  deriving DecidableEq

/-- Literal Figure-2 specification of `CASRegister` (`oodt-specs.tex:138`), where the third rule
prints `s = u ∧ s' = v` on spurious failure `cas⟨u, v⟩_fail`. -/
def literalCasRegisterSpec (V : Type*) :
    ADTSpec (Option V) (AbstractOp CASMethod (Option (Option V × V)) (CASRet V)) where
  lts :=
    { Tr := fun s op s' ↦
        match op.method, op.arg, op.ret with
        | .read, none, .val u => s = u ∧ s' = u
        | .cas, some (u, v), .ok => s = u ∧ s' = some v
        | .cas, some (u, v), .fail => (s = u ∧ s' = some v) ∨ (s ≠ u ∧ s' = s)
        | _, _, _ => False }
  init := none

/-- Public counterexample showing that the literal Figure-2 `CASRegister` rule
(`oodt-specs.tex:138`, mutating `s' = v` on `cas⟨u, v⟩_fail`) fails `IsOODT` over any value domain
with two distinct values `v₁ ≠ v₂`. -/
theorem not_isOODT_literalCasSpec {V : Type*} {v₁ v₂ : V} (hne : v₁ ≠ v₂) :
    ¬ IsOODT (literalCasRegisterSpec V) := by
  rw [IsOODT, isOrderOblivious_iff]
  intro hoodt
  let op₁ : AbstractOp CASMethod (Option (Option V × V)) (CASRet V) :=
    ⟨.cas, some (none, v₁), .fail⟩
  let op₂ : AbstractOp CASMethod (Option (Option V × V)) (CASRet V) :=
    ⟨.cas, some (none, v₂), .fail⟩
  let rd₁ : AbstractOp CASMethod (Option (Option V × V)) (CASRet V) :=
    ⟨.read, none, .val (some v₁)⟩
  have hw₁ : [op₁, op₂] ∈ (literalCasRegisterSpec V).seqSpec :=
    ⟨some v₁, Cslib.LTS.MTr.stepL (s2 := some v₁) (Or.inl ⟨rfl, rfl⟩)
      (Cslib.LTS.MTr.stepL (s2 := some v₁) (Or.inr ⟨Option.some_ne_none v₁, rfl⟩) .refl)⟩
  have hw₂ : [op₂, op₁] ∈ (literalCasRegisterSpec V).seqSpec :=
    ⟨some v₂, Cslib.LTS.MTr.stepL (s2 := some v₂) (Or.inl ⟨rfl, rfl⟩)
      (Cslib.LTS.MTr.stepL (s2 := some v₂) (Or.inr ⟨Option.some_ne_none v₂, rfl⟩) .refl)⟩
  have hperm : [op₁, op₂].Perm [op₂, op₁] := List.Perm.swap op₂ op₁ []
  have hind := (indistinguishable_iff.mp (hoodt hw₁ hw₂ hperm)) [rd₁]
  have h_in₁ : [op₁, op₂] ++ [rd₁] ∈ (literalCasRegisterSpec V).seqSpec :=
    ⟨some v₁, Cslib.LTS.MTr.stepL (s2 := some v₁) (Or.inl ⟨rfl, rfl⟩)
      (Cslib.LTS.MTr.stepL (s2 := some v₁) (Or.inr ⟨Option.some_ne_none v₁, rfl⟩)
        (Cslib.LTS.MTr.stepL (s2 := some v₁) ⟨rfl, rfl⟩ .refl))⟩
  obtain ⟨_, hm⟩ := hind.mp h_in₁
  cases hm with
  | stepL hstep₁ hm₁ =>
    rcases hstep₁ with ⟨_, hs₁⟩ | ⟨hnone, _⟩
    · subst hs₁
      cases hm₁ with
      | stepL hstep₂ hm₂ =>
        rcases hstep₂ with ⟨hsome_none, _⟩ | ⟨_, hs₂⟩
        · exact Option.some_ne_none v₂ hsome_none
        · subst hs₂
          cases hm₂ with
          | stepL hstep₃ _ =>
            exact hne (Option.some.inj hstep₃.1).symm
    · exact hnone rfl

/-- Repaired weak-exchange `CASRegister` specification (`oodt.tex:79-83`, `oodt-specs.tex:128-142`
with spurious failure leaving `s' = s`). -/
def casRegisterSpec (V : Type*) :
    ADTSpec (Option V) (AbstractOp CASMethod (Option (Option V × V)) (CASRet V)) where
  lts :=
    { Tr := fun s op s' ↦
        match op.method, op.arg, op.ret with
        | .read, none, .val u => s = u ∧ s' = u
        | .cas, some (u, v), .ok => s = u ∧ s' = some v
        | .cas, some (_, _), .fail => s' = s
        | _, _, _ => False }
  init := none

instance instDeterministicCasRegisterSpec (V : Type*) :
    (casRegisterSpec V).lts.Deterministic where
  deterministic s op s₁ s₂ h₁ h₂ := by
    unfold casRegisterSpec at h₁ h₂
    rcases op with ⟨m, arg, ret⟩
    cases m <;> cases arg <;> cases ret <;> try exact False.elim h₁
    · exact h₁.2.trans h₂.2.symm
    · exact h₁.2.trans h₂.2.symm
    · exact h₁.trans h₂.symm

theorem isOODT_casRegisterSpec (V : Type*) : IsOODT (casRegisterSpec V) := by
  classical
  refine isOODT_of_deterministic_state_eq (casRegisterSpec V)
    fun {w₁ w₂ s₁ s₂} hperm hm₁ hm₂ ↦ ?_
  let val (x s : Option V) : ℤ := if s = x then 1 else 0
  let delta (x : Option V)
      (op : AbstractOp CASMethod (Option (Option V × V)) (CASRet V)) : ℤ :=
    match op.method, op.arg, op.ret with
    | .cas, some (u, v), .ok => (if some v = x then 1 else 0) - (if u = x then 1 else 0)
    | _, _, _ => 0
  have hstep : ∀ (x : Option V) u op v, (casRegisterSpec V).lts.Tr u op v →
      val x v = val x u + delta x op := by
    intro x u op v htr
    unfold casRegisterSpec at htr
    rcases op with ⟨m, arg, ret⟩
    cases m <;> cases arg <;> cases ret <;> try exact False.elim htr
    · rcases htr with ⟨rfl, rfl⟩; simp [val, delta]
    · rename_i uv
      rcases uv with ⟨u₀, v₀⟩
      rcases htr with ⟨rfl, rfl⟩
      simp only [val, delta]; omega
    · subst htr; simp [val, delta]
  have h1 := mtr_additive_inv (val s₁) (delta s₁) (hstep s₁) hm₁
  have h2 := mtr_additive_inv (val s₁) (delta s₁) (hstep s₁) hm₂
  have hsum := intListSum_eq_of_perm (hperm.map (delta s₁))
  have hs₁ : val s₁ s₁ = 1 := by simp [val]
  have heq : (1 : ℤ) = val s₁ s₂ := by omega
  by_cases hs : s₂ = s₁
  · exact hs.symm
  · simp [val, hs] at heq

/-! ### 8. Mutex (`oodt-specs.tex:146-162` & `oodt.tex:87-91`) -/

/-- Literal Figure-2 reentrant `acq` specification of `Mutex` (`oodt-specs.tex:153`), allowing
`s ∈ {⊥, p}` on `acq(p)_ok`. -/
def literalMutexSpec (Proc : Type*) : ADTSpec (Option Proc) (AbstractOp SyncMethod Proc Bool) where
  lts :=
    { Tr := fun s op s' ↦
        match op.method, op.ret with
        | .acq, true => (s = none ∨ s = some op.arg) ∧ s' = some op.arg
        | .acq, false => s ≠ none ∧ s ≠ some op.arg ∧ s' = s
        | .rel, true => s = some op.arg ∧ s' = none
        | .rel, false => s ≠ some op.arg ∧ s' = s }
  init := none

/-- Public counterexample showing that the literal Figure-2 `Mutex` rule (`oodt-specs.tex:153`)
fails `IsOODT` over any inhabited process type `Proc`. -/
theorem not_isOODT_literalMutexSpec {Proc : Type*} (p : Proc) :
    ¬ IsOODT (literalMutexSpec Proc) := by
  rw [IsOODT, isOrderOblivious_iff]
  intro hoodt
  let a : AbstractOp SyncMethod Proc Bool := ⟨.acq, p, true⟩
  let r : AbstractOp SyncMethod Proc Bool := ⟨.rel, p, true⟩
  have hw₁ : [a, a, r] ∈ (literalMutexSpec Proc).seqSpec :=
    ⟨none, .stepL ⟨Or.inl rfl, rfl⟩ (.stepL ⟨Or.inr rfl, rfl⟩ (.stepL ⟨rfl, rfl⟩ .refl))⟩
  have hw₂ : [a, r, a] ∈ (literalMutexSpec Proc).seqSpec :=
    ⟨some p, .stepL ⟨Or.inl rfl, rfl⟩ (.stepL ⟨rfl, rfl⟩ (.stepL ⟨Or.inl rfl, rfl⟩ .refl))⟩
  have hperm : [a, a, r].Perm [a, r, a] := List.Perm.cons a (List.Perm.swap r a [])
  have hind := (indistinguishable_iff.mp (hoodt hw₁ hw₂ hperm)) [r]
  have h_in₂ : [a, r, a] ++ [r] ∈ (literalMutexSpec Proc).seqSpec :=
    ⟨none, .stepL ⟨Or.inl rfl, rfl⟩
      (.stepL ⟨rfl, rfl⟩ (.stepL ⟨Or.inl rfl, rfl⟩ (.stepL ⟨rfl, rfl⟩ .refl)))⟩
  obtain ⟨_, hm⟩ := hind.mpr h_in₂
  cases hm with
  | stepL hs₁ hm₁ =>
    rcases hs₁ with ⟨_, rfl⟩
    cases hm₁ with
    | stepL hs₂ hm₂ =>
      rcases hs₂ with ⟨_, rfl⟩
      cases hm₂ with
      | stepL hs₃ hm₃ =>
        rcases hs₃ with ⟨_, rfl⟩
        cases hm₃ with
        | stepL hs₄ _ =>
          exact Option.some_ne_none p hs₄.1.symm

/-- Repaired non-reentrant `Mutex` specification (`oodt.tex:87-91`). -/
def mutexSpec (Proc : Type*) : ADTSpec (Option Proc) (AbstractOp SyncMethod Proc Bool) where
  lts :=
    { Tr := fun s op s' ↦
        match op.method, op.ret with
        | .acq, true => s = none ∧ s' = some op.arg
        | .acq, false => s ≠ none ∧ s' = s
        | .rel, true => s = some op.arg ∧ s' = none
        | .rel, false => s ≠ some op.arg ∧ s' = s }
  init := none

instance instDeterministicMutexSpec (Proc : Type*) : (mutexSpec Proc).lts.Deterministic where
  deterministic s op s₁ s₂ h₁ h₂ := by
    unfold mutexSpec at h₁ h₂
    rcases op with ⟨m, _, ret⟩
    cases m <;> cases ret <;> exact h₁.2.trans h₂.2.symm

theorem isOODT_mutexSpec (Proc : Type*) : IsOODT (mutexSpec Proc) := by
  classical
  refine isOODT_of_deterministic_state_eq (mutexSpec Proc)
    fun {w₁ w₂ s₁ s₂} hperm hm₁ hm₂ ↦ ?_
  let val (x s : Option Proc) : ℤ := if s = x then 1 else 0
  let delta (x : Option Proc) (op : AbstractOp SyncMethod Proc Bool) : ℤ :=
    match op.method, op.ret with
    | .acq, true =>
      (if some op.arg = x then 1 else 0) - (if (none : Option Proc) = x then 1 else 0)
    | .rel, true =>
      (if (none : Option Proc) = x then 1 else 0) - (if some op.arg = x then 1 else 0)
    | _, false => 0
  have hstep : ∀ (x : Option Proc) u op v, (mutexSpec Proc).lts.Tr u op v →
      val x v = val x u + delta x op := by
    intro x u op v htr
    unfold mutexSpec at htr
    rcases op with ⟨m, p, ret⟩
    cases m <;> cases ret <;> rcases htr with ⟨hcond, hnext⟩
    · subst hnext; simp [val, delta]
    · subst hcond hnext; simp only [val, delta]; omega
    · subst hnext; simp [val, delta]
    · subst hcond hnext; simp only [val, delta]; omega
  have h1 := mtr_additive_inv (val s₁) (delta s₁) (hstep s₁) hm₁
  have h2 := mtr_additive_inv (val s₁) (delta s₁) (hstep s₁) hm₂
  have hsum := intListSum_eq_of_perm (hperm.map (delta s₁))
  have hs₁ : val s₁ s₁ = 1 := by simp [val]
  have heq : (1 : ℤ) = val s₁ s₂ := by omega
  by_cases hs : s₂ = s₁
  · exact hs.symm
  · simp [val, hs] at heq

/-! ### 9. Size-Visible Stack (`oodt-specs.tex:166-180` & `oodt.tex:94-105`) -/

/-- Methods of `Stack` and `SizeVisibleStack` (`oodt-specs.tex:167`, `stack.tex:109`). -/
inductive StackMethod where
  | push
  | pop
  | peek
  deriving DecidableEq

/-- Return values of `SizeVisibleStack` (`oodt-specs.tex:172-178`). -/
inductive SizeStackRet (V : Type*) where
  | pushOk (sz : ℕ)
  | valSize (v : V) (sz : ℕ)
  | fail
  deriving DecidableEq

/-- Sequential specification of `SizeVisibleStack` (`oodt-specs.tex:166-180`, `oodt.tex:94-105`). -/
def sizeVisibleStackSpec (V : Type*) :
    ADTSpec (List V) (AbstractOp StackMethod (Option V) (SizeStackRet V)) where
  lts :=
    { Tr := fun s op s' ↦
        match op.method, op.arg, op.ret with
        | .push, some v, .pushOk i => s' = s ++ [v] ∧ i = s'.length
        | .pop, none, .valSize v i => s = s' ++ [v] ∧ i = s'.length
        | .peek, none, .valSize v i => s' = s ∧ i = s.length ∧ ∃ s'', s = s'' ++ [v]
        | .pop, none, .fail => s = [] ∧ s' = []
        | .peek, none, .fail => s = [] ∧ s' = []
        | _, _, _ => False }
  init := []

instance instDeterministicSizeVisibleStackSpec (V : Type*) :
    (sizeVisibleStackSpec V).lts.Deterministic where
  deterministic s op s₁ s₂ h₁ h₂ := by
    unfold sizeVisibleStackSpec at h₁ h₂
    rcases op with ⟨m, arg, ret⟩
    cases m <;> cases arg <;> cases ret <;> try exact False.elim h₁
    · exact h₁.1.trans h₂.1.symm
    · exact List.append_inj_left' (h₁.1.symm.trans h₂.1) rfl
    · exact h₁.2.trans h₂.2.symm
    · exact h₁.1.trans h₂.1.symm
    · exact h₁.2.trans h₂.2.symm

private theorem list_eq_of_getElem?_eq {V : Type*} :
    ∀ {l₁ l₂ : List V}, (∀ idx : ℕ, l₁[idx]? = l₂[idx]?) → l₁ = l₂
  | [], [], _ => rfl
  | [], _ :: _, h => by have := h 0; simp at this
  | _ :: _, [], h => by have := h 0; simp at this
  | a :: _, _ :: _, h => by
    have h0 := h 0
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h0
    subst h0
    exact congrArg (a :: ·) (list_eq_of_getElem?_eq fun idx ↦ by simpa using h (idx + 1))

theorem isOODT_sizeVisibleStackSpec (V : Type*) : IsOODT (sizeVisibleStackSpec V) := by
  classical
  refine isOODT_of_deterministic_state_eq (sizeVisibleStackSpec V)
    fun {w₁ w₂ s₁ s₂} hperm hm₁ hm₂ ↦ ?_
  let val (idx : ℕ) (x : V) (s : List V) : ℤ := if s[idx]? = some x then 1 else 0
  let delta (idx : ℕ) (x : V)
      (op : AbstractOp StackMethod (Option V) (SizeStackRet V)) : ℤ :=
    match op.method, op.arg, op.ret with
    | .push, some v, .pushOk i => if idx + 1 = i ∧ v = x then 1 else 0
    | .pop, none, .valSize v i => if idx = i ∧ v = x then -1 else 0
    | _, _, _ => 0
  have hsnoc_ind : ∀ (l : List V) (v x : V) (idx : ℕ),
      val idx x (l ++ [v]) = val idx x l + (if idx = l.length ∧ v = x then 1 else 0) := by
    intro l v x idx
    dsimp only [val]
    rcases lt_trichotomy idx l.length with hlt | rfl | hgt
    · have hne : idx ≠ l.length := ne_of_lt hlt
      rw [List.getElem?_append_left hlt]; simp [hne]
    · rw [List.getElem?_append_right le_rfl]; simp
    · have hle₁ : l.length ≤ idx := le_of_lt hgt
      have hle₂ : (l ++ [v]).length ≤ idx := by
        simp only [List.length_append, List.length_singleton]; omega
      have hne : idx ≠ l.length := ne_of_gt hgt
      rw [List.getElem?_eq_none hle₁, List.getElem?_eq_none hle₂]; simp [hne]
  have hstep : ∀ (idx : ℕ) (x : V) u op st, (sizeVisibleStackSpec V).lts.Tr u op st →
      val idx x st = val idx x u + delta idx x op := by
    intro idx x u op st htr
    unfold sizeVisibleStackSpec at htr
    rcases op with ⟨m, arg, ret⟩
    cases m <;> cases arg <;> cases ret <;> try exact False.elim htr
    · rename_i v sz
      rcases htr with ⟨rfl, hsz⟩
      simp only [List.length_append, List.length_singleton] at hsz
      have hidx_iff : (idx + 1 = sz) ↔ (idx = u.length) := by omega
      rw [hsnoc_ind u v x idx]; simp only [delta, hidx_iff]
    · rename_i v sz
      rcases htr with ⟨hu, hsz⟩
      subst hsz
      rw [hu, hsnoc_ind st v x idx]
      by_cases hcond : idx = st.length ∧ v = x <;> simp [delta, hcond]
    · rcases htr with ⟨rfl, rfl⟩; simp [delta]
    · rcases htr with ⟨rfl, _, _⟩; simp [delta]
    · rcases htr with ⟨rfl, rfl⟩; simp [delta]
  refine list_eq_of_getElem?_eq fun idx ↦ ?_
  have heq_ind : ∀ x : V, val idx x s₁ = val idx x s₂ := by
    intro x
    have h1 := mtr_additive_inv (val idx x) (delta idx x) (hstep idx x) hm₁
    have h2 := mtr_additive_inv (val idx x) (delta idx x) (hstep idx x) hm₂
    have hsum := intListSum_eq_of_perm (hperm.map (delta idx x))
    omega
  cases h₁ : s₁[idx]? with
  | some x =>
    have hx := heq_ind x
    dsimp only [val] at hx
    rw [h₁] at hx
    by_cases h₂ : s₂[idx]? = some x
    · exact h₂.symm
    · simp [h₂] at hx
  | none =>
    cases h₂ : s₂[idx]? with
    | none => rfl
    | some y =>
      have hy := heq_ind y
      dsimp only [val] at hy
      rw [h₁, h₂] at hy
      simp at hy

/-- **Proposition 4.2 (OODT Catalog)** (`oodt.tex:107-111`): all nine data types `Set`, `Multiset`,
`PriorityQueue`, `Counter`, `FAARegister`, `Semaphore`, `CASRegister`, `Mutex`, and
`SizeVisibleStack` are OODTs. -/
theorem prop_4_2_oodt_catalog (V Proc : Type*) [LinearOrder V] (ℓ : ℕ) :
    IsOODT (setSpec V) ∧
    IsOODT (multisetSpec V) ∧
    IsOODT (priorityQueueSpec V) ∧
    IsOODT counterSpec ∧
    IsOODT faaRegisterSpec ∧
    IsOODT (semaphoreSpec ℓ) ∧
    IsOODT (casRegisterSpec V) ∧
    IsOODT (mutexSpec Proc) ∧
    IsOODT (sizeVisibleStackSpec V) :=
  ⟨isOODT_setSpec V, isOODT_multisetSpec V, isOODT_priorityQueueSpec V,
    isOODT_counterSpec, isOODT_faaRegisterSpec, isOODT_semaphoreSpec ℓ,
    isOODT_casRegisterSpec V, isOODT_mutexSpec Proc, isOODT_sizeVisibleStackSpec V⟩

end Figure2OODTSpecs

section Figure3AlphaOODTSpecs

/-! ### 10. Register (`k-oodt-specs.tex:6-17` & `k-oodt.tex:67-86`) -/

/-- Methods of `Register` (`k-oodt-specs.tex:7`). -/
inductive RegMethod where
  | read
  | write
  deriving DecidableEq

/-- Return values of `Register` (`k-oodt-specs.tex:13-15`). -/
inductive RegRet (V : Type*) where
  | ok
  | val (u : Option V)
  deriving DecidableEq

/-- Sequential specification of `Register` (`S_reg = V ⊎ {⊥}`, `s_0 = ⊥`,
`k-oodt-specs.tex:6-17`). -/
def registerSpec (V : Type*) :
    ADTSpec (Option V) (AbstractOp RegMethod (Option V) (RegRet V)) where
  lts :=
    { Tr := fun s op s' ↦
        match op.method, op.arg, op.ret with
        | .read, none, .val u => s = u ∧ s' = u
        | .write, some v, .ok => s' = some v
        | _, _, _ => False }
  init := none

instance instDeterministicRegisterSpec (V : Type*) : (registerSpec V).lts.Deterministic where
  deterministic s op s₁ s₂ h₁ h₂ := by
    unfold registerSpec at h₁ h₂
    rcases op with ⟨m, arg, ret⟩
    cases m <;> cases arg <;> cases ret <;> try exact False.elim h₁
    · exact h₁.2.trans h₂.2.symm
    · exact h₁.trans h₂.symm

/-- Over any value domain with two distinct values `v₁ ≠ v₂`, `Register` is NOT an OODT
(`k-oodt.tex:8-16`). -/
theorem not_isOODT_registerSpec {V : Type*} {v₁ v₂ : V} (hne : v₁ ≠ v₂) :
    ¬ IsOODT (registerSpec V) := by
  rw [IsOODT, isOrderOblivious_iff]
  intro hoodt
  let w₁_op : AbstractOp RegMethod (Option V) (RegRet V) := ⟨.write, some v₂, .ok⟩
  let w₂_op : AbstractOp RegMethod (Option V) (RegRet V) := ⟨.write, some v₁, .ok⟩
  let rd₁ : AbstractOp RegMethod (Option V) (RegRet V) := ⟨.read, none, .val (some v₁)⟩
  have hw₁ : [w₁_op, w₂_op] ∈ (registerSpec V).seqSpec :=
    ⟨some v₁, .stepL rfl (.stepL rfl .refl)⟩
  have hw₂ : [w₂_op, w₁_op] ∈ (registerSpec V).seqSpec :=
    ⟨some v₂, .stepL rfl (.stepL rfl .refl)⟩
  have hperm : [w₁_op, w₂_op].Perm [w₂_op, w₁_op] := List.Perm.swap w₂_op w₁_op []
  have hind := (indistinguishable_iff.mp (hoodt hw₁ hw₂ hperm)) [rd₁]
  have h_in₁ : [w₁_op, w₂_op] ++ [rd₁] ∈ (registerSpec V).seqSpec :=
    ⟨some v₁, .stepL rfl (.stepL rfl (.stepL ⟨rfl, rfl⟩ .refl))⟩
  obtain ⟨_, hm⟩ := hind.mp h_in₁
  cases hm with
  | stepL hs₁ hm₁ =>
    subst hs₁
    cases hm₁ with
    | stepL hs₂ hm₂ =>
      subst hs₂
      cases hm₂ with
      | stepL hs₃ _ =>
        exact hne (Option.some.inj hs₃.1).symm

/-- Last-writer deterministic finite transition system `A_reg` (`k-oodt.tex:79-86`). -/
def registerAutomaton (V : Type*) :
    Cslib.FLTS (Option V) (AbstractOp RegMethod (Option V) (RegRet V)) where
  tr q op :=
    match op.method, op.arg, op.ret with
    | .write, some v, .ok => some v
    | _, _, _ => q

theorem isAutomatonOrderOblivious_registerSpec (V : Type*) :
    IsAutomatonOrderOblivious (registerAutomaton V) none (registerSpec V).seqSpec := by
  have hstep : ∀ u op st, (registerSpec V).lts.Tr u op st →
      (registerAutomaton V).tr u op = st := by
    intro u op st htr
    unfold registerSpec at htr
    rcases op with ⟨m, arg, ret⟩
    cases m <;> cases arg <;> cases ret <;> try exact False.elim htr
    · rcases htr with ⟨rfl, rfl⟩; rfl
    · subst htr; rfl
  rw [isAutomatonOrderOblivious_iff]
  intro w₁ w₂ hw₁ hw₂ _ hmtr_eq
  obtain ⟨s₁, hm₁⟩ := hw₁
  obtain ⟨s₂, hm₂⟩ := hw₂
  have hs : s₁ = s₂ := by
    rw [← mtr_flts_eq (registerAutomaton V) hstep hm₁,
      ← mtr_flts_eq (registerAutomaton V) hstep hm₂]
    exact hmtr_eq
  subst hs
  exact indistinguishable_of_deterministic_mTr_eq (registerSpec V).lts hm₁ hm₂

/-- `Register` over a finite value domain `V` is an `(|V| + 1)`-OODT (`k-oodt.tex:72-75`). -/
theorem isAlphaOODT_registerSpec (V : Type*) [Fintype V] :
    IsAlphaOODT (Fintype.card V + 1) (registerSpec V) :=
  IsAlphaOrderOblivious.of_fintype (registerAutomaton V) none Fintype.card_option
    (isAutomatonOrderOblivious_registerSpec V)

/-! ### 11. Map (`k-oodt-specs.tex:21-36` & `k-oodt.tex:87-94, 128-134`) -/

/-- Methods of `Map` (`k-oodt-specs.tex:22`). -/
inductive MapMethod where
  | put
  | remove
  | get
  deriving DecidableEq

/-- Return values of `Map` (`k-oodt-specs.tex:27-35`). -/
inductive MapRet (V : Type*) where
  | ok
  | fail
  | val (v : V)
  deriving DecidableEq

/-- Literal Figure-3 `Map` specification (`k-oodt-specs.tex:29`), where the conclusion of the
`remove(k)_ok` rule prints target state `s` instead of `s' = s \ {k}`. -/
noncomputable def literalMapSpec (K V : Type*) :
    ADTSpec (K → Option V) (AbstractOp MapMethod (K × Option V) (MapRet V)) := by
  classical
  exact
    { lts :=
        { Tr := fun s op s' ↦
            match op.method, op.arg, op.ret with
            | .put, (k, some v), .ok => s' = Function.update s k (some v)
            | .remove, (k, none), .ok => s k ≠ none ∧ s' = s
            | .remove, (k, none), .fail => s k = none ∧ s' = s
            | .get, (k, none), .val v => s k = some v ∧ s' = s
            | .get, (k, none), .fail => s k = none ∧ s' = s
            | _, _, _ => False }
      init := fun _ ↦ none }

/-- Public witness showing that under the literal conclusion `s` on `k-oodt-specs.tex:29`,
`[put(k, v)_ok, remove(k)_ok, get(k)_v]` is accepted instead of `[put(k, v)_ok, remove(k)_ok,
get(k)_fail]`. -/
theorem not_remove_effective_literalMapSpec {K V : Type*} (k : K) (v : V) :
    [⟨.put, (k, some v), .ok⟩, ⟨.remove, (k, none), .ok⟩, ⟨.get, (k, none), .val v⟩] ∈
      (literalMapSpec K V).seqSpec ∧
    [⟨.put, (k, some v), .ok⟩, ⟨.remove, (k, none), .ok⟩, ⟨.get, (k, none), .fail⟩] ∉
      (literalMapSpec K V).seqSpec := by
  classical
  let s₁ : K → Option V := Function.update (fun _ ↦ none) k (some v)
  have hs₁k : s₁ k = some v := by simp [s₁]
  refine ⟨⟨s₁, .stepL rfl (.stepL ⟨by simp, rfl⟩ (.stepL ⟨hs₁k, rfl⟩ .refl))⟩, ?_⟩
  rintro ⟨_, hm⟩
  cases hm with
  | stepL hp hm₁ =>
    subst hp
    cases hm₁ with
    | stepL hr hm₂ =>
      rcases hr with ⟨_, rfl⟩
      cases hm₂ with
      | stepL hg _ =>
        have hnone : s₁ k = none := hg.1
        rw [hs₁k] at hnone
        cases hnone

/-- Repaired `Map` specification (`k-oodt-specs.tex:21-36`, using `s' = Function.update s k none`
as defined in the premise of `remove(k)_ok`). -/
noncomputable def mapSpec (K V : Type*) :
    ADTSpec (K → Option V) (AbstractOp MapMethod (K × Option V) (MapRet V)) := by
  classical
  exact
    { lts :=
        { Tr := fun s op s' ↦
            match op.method, op.arg, op.ret with
            | .put, (k, some v), .ok => s' = Function.update s k (some v)
            | .remove, (k, none), .ok => s k ≠ none ∧ s' = Function.update s k none
            | .remove, (k, none), .fail => s k = none ∧ s' = s
            | .get, (k, none), .val v => s k = some v ∧ s' = s
            | .get, (k, none), .fail => s k = none ∧ s' = s
            | _, _, _ => False }
      init := fun _ ↦ none }

instance instDeterministicMapSpec (K V : Type*) : (mapSpec K V).lts.Deterministic where
  deterministic s op s₁ s₂ h₁ h₂ := by
    classical
    unfold mapSpec at h₁ h₂
    rcases op with ⟨m, ⟨k, vo⟩, ret⟩
    cases m <;> cases vo <;> cases ret <;> try exact False.elim h₁
    · exact h₁.trans h₂.symm
    · exact h₁.2.trans h₂.2.symm
    · exact h₁.2.trans h₂.2.symm
    · exact h₁.2.trans h₂.2.symm
    · exact h₁.2.trans h₂.2.symm

/-- Deterministic transition system tracking the partial map `K → Option V`. -/
noncomputable def mapAutomaton (K V : Type*) :
    Cslib.FLTS (K → Option V) (AbstractOp MapMethod (K × Option V) (MapRet V)) := by
  classical
  exact
    { tr := fun q op ↦
        match op.method, op.arg, op.ret with
        | .put, (k, some v), .ok => Function.update q k (some v)
        | .remove, (k, none), .ok => Function.update q k none
        | _, _, _ => q }

theorem isAutomatonOrderOblivious_mapSpec (K V : Type*) :
    IsAutomatonOrderOblivious (mapAutomaton K V) (fun _ ↦ none) (mapSpec K V).seqSpec := by
  classical
  have hstep : ∀ u op st, (mapSpec K V).lts.Tr u op st →
      (mapAutomaton K V).tr u op = st := by
    intro u op st htr
    unfold mapSpec at htr
    rcases op with ⟨m, ⟨k, vo⟩, ret⟩
    cases m <;> cases vo <;> cases ret <;> try exact False.elim htr
    · subst htr; simp [mapAutomaton]
    · rcases htr with ⟨_, rfl⟩; simp [mapAutomaton]
    · rcases htr with ⟨_, rfl⟩; simp [mapAutomaton]
    · rcases htr with ⟨_, rfl⟩; simp [mapAutomaton]
    · rcases htr with ⟨_, rfl⟩; simp [mapAutomaton]
  rw [isAutomatonOrderOblivious_iff]
  intro w₁ w₂ hw₁ hw₂ _ hmtr_eq
  obtain ⟨s₁, hm₁⟩ := hw₁
  obtain ⟨s₂, hm₂⟩ := hw₂
  have hs : s₁ = s₂ := by
    rw [← mtr_flts_eq (mapAutomaton K V) hstep hm₁,
      ← mtr_flts_eq (mapAutomaton K V) hstep hm₂]
    exact hmtr_eq
  subst hs
  exact indistinguishable_of_deterministic_mTr_eq (mapSpec K V).lts hm₁ hm₂

/-- Single-key `Map` (`K = Unit`) over finite `V` is an `(|V| + 1)`-OODT (`k-oodt.tex:87-89`). -/
theorem isAlphaOODT_singleKey_mapSpec (V : Type*) [Fintype V] :
    IsAlphaOODT (Fintype.card V + 1) (mapSpec Unit V) := by
  refine IsAlphaOrderOblivious.of_fintype (mapAutomaton Unit V) (fun _ ↦ none) ?_
    (isAutomatonOrderOblivious_mapSpec Unit V)
  rw [Fintype.card_fun, Fintype.card_option, Fintype.card_unit, pow_one]

/-- Multi-key `Map` over finite `K` and `V` is an `((|V| + 1) ^ |K|)`-OODT
(`k-oodt.tex:128-134`). -/
theorem isAlphaOODT_mapSpec (K V : Type*) [Fintype K] [Fintype V] :
    IsAlphaOODT ((Fintype.card V + 1) ^ Fintype.card K) (mapSpec K V) := by
  classical
  refine IsAlphaOrderOblivious.of_fintype (mapAutomaton K V) (fun _ ↦ none) ?_
    (isAutomatonOrderOblivious_mapSpec K V)
  rw [Fintype.card_fun, Fintype.card_option]

/-- **Proposition 4.4 ($\alpha$-OODT Catalog)** (`k-oodt.tex:128-134`): `Register` and `Map` over
finite domains are `α`-OODTs for finite `α`. -/
theorem prop_4_4_register_and_map (K V : Type*) [Finite K] [Finite V] :
    (∃ α, IsAlphaOODT α (registerSpec V)) ∧ (∃ α, IsAlphaOODT α (mapSpec K V)) := by
  have _ := Fintype.ofFinite K
  have _ := Fintype.ofFinite V
  exact ⟨⟨Fintype.card V + 1, isAlphaOODT_registerSpec V⟩,
    ⟨(Fintype.card V + 1) ^ Fintype.card K, isAlphaOODT_mapSpec K V⟩⟩

end Figure3AlphaOODTSpecs

section Algorithm1AndTheorem45

variable {Id P M Arg Ret Q : Type*}

/-- **Algorithm 1 (`OODTLin`)** (`algo/oodt.tex:40-69`): layered representative-pruning monitor
processing ideals `I ∈ N_H` in increasing order of `|I|` (`0, …, |H|`) and retaining at most one
representative path per `(I, q)` pair. -/
noncomputable def oodtLin [Fintype Q] [DecidableEq Q]
    (A : Cslib.FLTS Q (AbstractOp M Arg Ret)) (q₀ : Q)
    (memSpec : List (AbstractOp M Arg Ret) → Bool)
    (H : History Id P M Arg Ret) : Bool := by
  classical
  exact repReach (frontierGraph H) A q₀ memSpec Finset.card ∅ H H.card

/-- Exactness of `oodtLin` against `LanguageReachable` on `frontierGraph H`. -/
theorem oodtLin_eq_true_iff_languageReachable [Fintype Q] [DecidableEq Q]
    {State : Type*} (D : ADTSpec State (AbstractOp M Arg Ret))
    (A : Cslib.FLTS Q (AbstractOp M Arg Ret)) (q₀ : Q)
    (hoodt : IsAutomatonOrderOblivious A q₀ D.seqSpec)
    (memSpec : List (AbstractOp M Arg Ret) → Bool)
    (hmem : ∀ w, memSpec w = true ↔ w ∈ D.seqSpec)
    (H : History Id P M Arg Ret) :
    oodtLin A q₀ memSpec H = true ↔ LanguageReachable (frontierGraph H) D.seqSpec ∅ H := by
  classical
  exact repReach_eq_true_iff hmem D.isPrefixClosed_seqSpec hoodt
    (isGradedPermDAG_frontierGraph H) le_rfl

/-- Exact number of `(edge, controlState)` propagation steps examined by `OODTLin` across all grade
layers (`oodt-algo.tex:105-111`). -/
noncomputable def oodtLinEdgeStateSteps (Q : Type*) [Fintype Q]
    (H : History Id P M Arg Ret) : ℕ :=
  Fintype.card Q * (frontierGraph H).edges.card

/-- Every candidate extension `τ ++ [a]` queried against `memSpec` during `oodtLin` on `H` has
length at most `H.card`. -/
theorem oodtLin_query_length_le [Fintype Q] [DecidableEq Q]
    {State : Type*} {D : ADTSpec State (AbstractOp M Arg Ret)}
    {A : Cslib.FLTS Q (AbstractOp M Arg Ret)} {q₀ : Q}
    {memSpec : List (AbstractOp M Arg Ret) → Bool}
    (hmem : ∀ w, memSpec w = true ↔ w ∈ D.seqSpec)
    {H : History Id P M Arg Ret} {lvl : ℕ} (hlvl : lvl < H.card)
    {I : Finset (Operation Id P M Arg Ret)} {q : Q} {τ : List (AbstractOp M Arg Ret)}
    (hcard_I : I.card = lvl)
    (hrep : by
      classical
      exact repTable (frontierGraph H) A q₀ memSpec Finset.card ∅ lvl I q = some τ)
    (a : AbstractOp M Arg Ret) :
    (τ ++ [a]).length ≤ H.card := by
  classical
  have hG := isGradedPermDAG_frontierGraph H
  obtain ⟨_, _, π, rfl⟩ :=
    repTable_sound hmem D.isPrefixClosed_seqSpec hG.source_mem lvl I q τ hrep
  have hgrade := hG.grade_walk π
  rw [hG.grade_source, zero_add, hcard_I, ← π.length_label] at hgrade
  simp only [List.length_append, List.length_singleton]
  omega

/-- **Theorem 4.5 (FPT Linearizability Monitoring for $\alpha$-OODTs)** (`oodt-algo.tex:113-120`):
for any ADT `D` witnessed as an `α`-OODT by a `Q`-state functional transition system `(A, q₀)`
(`|Q| = α`), membership oracle `memSpec` deciding `D.seqSpec` in monotone time `memCost`, and
well-formed history `H` with `n = H.card` operations and `k = H.procs.card` processes:
1. `oodtLin A q₀ memSpec H = true ↔ IsOrderLinearizable D.seqSpec H` (unconditionally),
2. `oodtLin A q₀ memSpec H = true ↔ IsPointLinearizable D.seqSpec H` (under `H.NoEndpointTie`), and
3. the total number of `(edge, state)` propagations / membership checks is at most
   `α * n * k * 2 ^ (k - 1) ≤ α * n * k * 2 ^ k`, bounding total oracle work by
   `α * n * k * 2 ^ k * memCost n`. -/
theorem thm_4_5_alpha_oodt_fpt [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {State : Type*} {α : ℕ} (D : ADTSpec State (AbstractOp M Arg Ret))
    (A : Cslib.FLTS Q (AbstractOp M Arg Ret)) (q₀ : Q)
    (hα : Fintype.card Q = α)
    (hoodt : IsAutomatonOrderOblivious A q₀ D.seqSpec)
    (memSpec : List (AbstractOp M Arg Ret) → Bool)
    (hmem : ∀ w, memSpec w = true ↔ w ∈ D.seqSpec)
    (memCost : ℕ → ℕ)
    {H : History Id P M Arg Ret} (hH : H.WellFormed) :
    (oodtLin A q₀ memSpec H = true ↔ IsOrderLinearizable D.seqSpec H) ∧
    (H.NoEndpointTie → (oodtLin A q₀ memSpec H = true ↔ IsPointLinearizable D.seqSpec H)) ∧
    oodtLinEdgeStateSteps Q H ≤ α * H.card * H.procs.card * 2 ^ (H.procs.card - 1) ∧
    oodtLinEdgeStateSteps Q H * memCost H.card ≤
      α * H.card * H.procs.card * 2 ^ H.procs.card * memCost H.card := by
  have hreach_iff := oodtLin_eq_true_iff_languageReachable D A q₀ hoodt memSpec hmem H
  have horder_iff : oodtLin A q₀ memSpec H = true ↔ IsOrderLinearizable D.seqSpec H :=
    hreach_iff.trans (cor_3_2_orderLinearizable_iff_languageReachable D.seqSpec H).symm
  have hpoint_iff : H.NoEndpointTie →
      (oodtLin A q₀ memSpec H = true ↔ IsPointLinearizable D.seqSpec H) :=
    fun hnotie ↦ hreach_iff.trans (cor_3_2_pointLinearizable_iff_languageReachable hnotie).symm
  have hedge_le := (lem_3_3_frontierGraph_size hH).2
  have hsteps_le :
      oodtLinEdgeStateSteps Q H ≤ α * H.card * H.procs.card * 2 ^ (H.procs.card - 1) := by
    calc
      oodtLinEdgeStateSteps Q H = α * (frontierGraph H).edges.card := by
        simp [oodtLinEdgeStateSteps, hα]
      _ ≤ α * (H.card * H.procs.card * 2 ^ (H.procs.card - 1)) :=
        Nat.mul_le_mul_left α hedge_le
      _ = α * H.card * H.procs.card * 2 ^ (H.procs.card - 1) := by ac_rfl
  have hpow_le : 2 ^ (H.procs.card - 1) ≤ 2 ^ H.procs.card :=
    Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
  have hsteps_le_2k :
      oodtLinEdgeStateSteps Q H ≤ α * H.card * H.procs.card * 2 ^ H.procs.card :=
    hsteps_le.trans (Nat.mul_le_mul_left _ hpow_le)
  exact ⟨horder_iff, hpoint_iff, hsteps_le, Nat.mul_le_mul_right _ hsteps_le_2k⟩

/-- Non-degenerate 2-process concurrent witness for **Theorem 4.5** on `counterSpec`
(`n = 3`, `k = 2`). -/
theorem nonvacuous_counter_fpt_witness :
    ∃ H : History ℕ (Fin 2) CounterMethod Unit CounterRet,
      H.WellFormed ∧ H.HasPositiveTimes ∧ H.NoEndpointTie ∧
      H.card = 3 ∧ H.procs.card = 2 ∧
      IsPointLinearizable counterSpec.seqSpec H := by
  let o₁ : Operation ℕ (Fin 2) CounterMethod Unit CounterRet :=
    ⟨0, 0, .inc, (), .ok, 1, 4, by norm_num⟩
  let o₂ : Operation ℕ (Fin 2) CounterMethod Unit CounterRet :=
    ⟨1, 1, .dec, (), .ok, 2, 5, by norm_num⟩
  let o₃ : Operation ℕ (Fin 2) CounterMethod Unit CounterRet :=
    ⟨2, 0, .get, (), .val 0, 6, 8, by norm_num⟩
  let H : History ℕ (Fin 2) CounterMethod Unit CounterRet := {o₁, o₂, o₃}
  have hne12 : o₁ ≠ o₂ := fun h ↦ by have := congrArg Operation.id h; simp [o₁, o₂] at this
  have hne13 : o₁ ≠ o₃ := fun h ↦ by have := congrArg Operation.id h; simp [o₁, o₃] at this
  have hne23 : o₂ ≠ o₃ := fun h ↦ by have := congrArg Operation.id h; simp [o₂, o₃] at this
  have hnotie : H.NoEndpointTie := by
    intro a ha b hb
    simp only [H, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> norm_num [o₁, o₂, o₃]
  refine ⟨H, ?_, ?_, hnotie, ?_, ?_, ?_⟩
  · refine ⟨fun a ha b hb hid ↦ ?_, fun a ha b hb hne hproc ↦ ?_⟩
    · simp only [H, Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        first | rfl | (exfalso; simp [o₁, o₂, o₃] at hid)
    · simp only [H, Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        first | exact False.elim (hne rfl) | (exfalso; simp [o₁, o₂, o₃] at hproc; done) |
          (norm_num [happensBefore_iff, o₁, o₂, o₃])
  · intro o ho
    simp only [H, Finset.mem_insert, Finset.mem_singleton] at ho
    rcases ho with rfl | rfl | rfl <;> norm_num [o₁, o₂, o₃]
  · simp [H, hne12, hne13, hne23]
  · have hprocs : H.procs = {0, 1} := by
      ext p
      rw [History.mem_procs_iff]
      simp only [H, Finset.mem_insert, Finset.mem_singleton]
      rcases p with ⟨_ | _ | n, hn⟩
      · exact ⟨fun _ ↦ by simp, fun _ ↦ ⟨o₁, Or.inl rfl, rfl⟩⟩
      · exact ⟨fun _ ↦ by simp, fun _ ↦ ⟨o₂, Or.inr (Or.inl rfl), rfl⟩⟩
      · omega
    rw [hprocs]
    decide
  · rw [isPointLinearizable_iff_isOrderLinearizable hnotie]
    refine ⟨{ ops := [o₁, o₂, o₃]
              nodup := by simp [hne12, hne13, hne23]
              mem_iff := fun o ↦ by simp [H]
              pairwise_not_hb := by norm_num [o₁, o₂, o₃] }, ?_⟩
    exact ⟨0, .stepL rfl (.stepL ⟨by decide, rfl⟩ (.stepL ⟨rfl, rfl⟩ .refl))⟩

end Algorithm1AndTheorem45

end Papers.arxiv_2509_05586
