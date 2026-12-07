module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Hardin, "Hardware/Software Co-Assurance
   using the Rust Programming Language and ACL2", arXiv:2205.11709 (v1),
   https://arxiv.org/abs/2205.11709 (EPTCS 359, 2022, pp. 202-216, doi:10.4204/EPTCS.359.16).
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Int.Basic
public import Papers.arxiv_2205_11709.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup

/-!
# Basic Accessor, Chain, Partition, and Invariant Lemmas for `Arrayset`

Foundational API lemmas for `Arrayset` from Section 5 of David Hardin, *Hardware/Software
Co-Assurance using the Rust
Programming Language and ACL2* (`arXiv:2205.11709v1`, EPTCS 359, 2022).
-/

public section

namespace Papers.arxiv_2205_11709

namespace Arrayset

variable {n : ℕ}

/-! ### Constants and Field-Update Accessors -/

/-- The default array capacity constant equals `256`. -/
theorem defaultArrSz_eq : defaultArrSz = 256 := rfl
/-- Unfolding lemma for `Arrayset.setNext`. -/
theorem setNext_def (a : Arrayset n) (i : Fin n) (v : ℕ) :
    a.setNext i v = { a with anext := Function.update a.anext i v } := rfl
/-- Unfolding lemma for `Arrayset.setVal`. -/
theorem setVal_def (a : Arrayset n) (i : Fin n) (v : ℤ) :
    a.setVal i v = { a with avals := Function.update a.avals i v } := rfl
/-- `setNext` updates `anext` at index `i`. -/
@[simp, grind =] theorem setNext_anext (a : Arrayset n) (i : Fin n) (v : ℕ) :
    (a.setNext i v).anext = Function.update a.anext i v := rfl
/-- `setNext` leaves `avals` unchanged. -/
@[simp, grind =] theorem setNext_avals (a : Arrayset n) (i : Fin n) (v : ℕ) :
    (a.setNext i v).avals = a.avals := rfl
/-- `setNext` leaves `freeHead` unchanged. -/
@[simp, grind =] theorem setNext_freeHead (a : Arrayset n) (i : Fin n) (v : ℕ) :
    (a.setNext i v).freeHead = a.freeHead := rfl
/-- `setNext` leaves `usedHead` unchanged. -/
@[simp, grind =] theorem setNext_usedHead (a : Arrayset n) (i : Fin n) (v : ℕ) :
    (a.setNext i v).usedHead = a.usedHead := rfl
/-- `setVal` leaves `anext` unchanged. -/
@[simp, grind =] theorem setVal_anext (a : Arrayset n) (i : Fin n) (v : ℤ) :
    (a.setVal i v).anext = a.anext := rfl
/-- `setVal` updates `avals` at index `i`. -/
@[simp, grind =] theorem setVal_avals (a : Arrayset n) (i : Fin n) (v : ℤ) :
    (a.setVal i v).avals = Function.update a.avals i v := rfl
/-- `setVal` leaves `freeHead` unchanged. -/
@[simp, grind =] theorem setVal_freeHead (a : Arrayset n) (i : Fin n) (v : ℤ) :
    (a.setVal i v).freeHead = a.freeHead := rfl
/-- `setVal` leaves `usedHead` unchanged. -/
@[simp, grind =] theorem setVal_usedHead (a : Arrayset n) (i : Fin n) (v : ℤ) :
    (a.setVal i v).usedHead = a.usedHead := rfl

/-! ### Chain Traversal and Termination Lemmas -/

/-- A zero-fuel chain is empty. -/
@[simp, grind =] theorem chain_zero (anext : Fin n → ℕ) (idx : ℕ) : chain anext 0 idx = [] := rfl
/-- Unfolding `chain` with positive fuel when `idx < n`. -/
@[simp, grind =] theorem chain_succ_of_lt (anext : Fin n → ℕ) (fuel idx : ℕ) (h : idx < n) :
    chain anext (fuel + 1) idx = ⟨idx, h⟩ :: chain anext fuel (anext ⟨idx, h⟩) := dite_eq_left h
/-- Unfolding `chain` with positive fuel when `n ≤ idx`. -/
@[simp, grind =] theorem chain_succ_of_ge (anext : Fin n → ℕ) (fuel idx : ℕ) (h : n ≤ idx) :
    chain anext (fuel + 1) idx = [] := dite_eq_right (not_lt.mpr h)
/-- A chain starting at or beyond the sentinel `n` is empty for any fuel. -/
@[simp, grind =] theorem chain_of_ge (anext : Fin n → ℕ) (fuel idx : ℕ) (h : n ≤ idx) :
    chain anext fuel idx = [] := by
  cases fuel with | zero => rfl | succ f => exact chain_succ_of_ge anext f idx h
/-- Zero-fuel chain termination holds iff `n ≤ idx`. -/
@[simp, grind =] theorem chainTerminates_zero_iff (anext : Fin n → ℕ) (idx : ℕ) :
    chainTerminates anext 0 idx ↔ n ≤ idx := Iff.rfl
/-- Unfolding `chainTerminates` with positive fuel when `idx < n`. -/
@[simp, grind =] theorem chainTerminates_succ_of_lt (anext : Fin n → ℕ) (fuel idx : ℕ)
    (h : idx < n) : chainTerminates anext (fuel + 1) idx =
      chainTerminates anext fuel (anext ⟨idx, h⟩) := dite_eq_left h
/-- A chain starting at or beyond `n` terminates for any fuel. -/
@[simp, grind ←] theorem chainTerminates_of_ge (anext : Fin n → ℕ) (fuel idx : ℕ) (h : n ≤ idx) :
    chainTerminates anext fuel idx := by
  cases fuel with
  | zero => exact h
  | succ f => exact (dite_eq_right (not_lt.mpr h)).mpr trivial

/-- Chain termination is monotone in the fuel bound. -/
theorem chainTerminates_mono {anext : Fin n → ℕ} {k m idx : ℕ}
    (h : chainTerminates anext k idx) (hle : k ≤ m) : chainTerminates anext m idx := by
  induction k generalizing m idx with
  | zero => exact chainTerminates_of_ge anext m idx h
  | succ k ih =>
    by_cases hlt : idx < n
    · cases m with | zero => omega | succ m =>
        rw [chainTerminates_succ_of_lt _ _ _ hlt] at h ⊢; exact ih h (by omega)
    · exact chainTerminates_of_ge anext m idx (not_lt.mp hlt)

/-- Increasing fuel beyond a terminating bound does not change the traversed chain. -/
theorem chain_eq_of_chainTerminates {anext : Fin n → ℕ} {k m idx : ℕ}
    (h : chainTerminates anext k idx) (hle : k ≤ m) : chain anext m idx = chain anext k idx := by
  induction k generalizing m idx with
  | zero => rw [chainTerminates_zero_iff] at h; rw [chain_zero, chain_of_ge anext m idx h]
  | succ k ih =>
    by_cases hlt : idx < n
    · cases m with | zero => omega | succ m =>
        rw [chainTerminates_succ_of_lt _ _ _ hlt] at h
        rw [chain_succ_of_lt _ _ _ hlt, chain_succ_of_lt _ _ _ hlt, ih h (by omega)]
    · have hge : n ≤ idx :=
      not_lt.mp hlt; rw [chain_of_ge anext m idx hge, chain_succ_of_ge _ _ _ hge]

/-- The length of `chain anext fuel idx` is bounded above by `fuel`. -/
theorem length_chain_le (anext : Fin n → ℕ) (fuel idx : ℕ) :
    (chain anext fuel idx).length ≤ fuel := by
  induction fuel generalizing idx with
  | zero => simp
  | succ f ih =>
    by_cases hlt : idx < n
    · rw [chain_succ_of_lt _ _ _ hlt, List.length_cons]; exact Nat.succ_le_succ (ih _)
    · simp [chain_succ_of_ge _ _ _ (not_lt.mp hlt)]

/-- If a chain has length strictly less than its fuel, it has reached the sentinel. -/
theorem chainTerminates_of_length_lt {anext : Fin n → ℕ} {fuel idx : ℕ}
    (hlt : (chain anext fuel idx).length < fuel) : chainTerminates anext fuel idx := by
  induction fuel generalizing idx with
  | zero => omega
  | succ f ih =>
    by_cases hlt_idx : idx < n
    · rw [chainTerminates_succ_of_lt _ _ _ hlt_idx]
      rw [chain_succ_of_lt _ _ _ hlt_idx, List.length_cons] at hlt; exact ih (by omega)
    · exact chainTerminates_of_ge anext (f + 1) idx (not_lt.mp hlt_idx)

/-- If a chain terminates in `m` steps and has length at most `k`, it terminates in `k` steps. -/
theorem chainTerminates_of_length_le {anext : Fin n → ℕ} {m k idx : ℕ}
    (hterm : chainTerminates anext m idx) (hle : (chain anext m idx).length ≤ k) :
    chainTerminates anext k idx := by
  induction m generalizing k idx with
  | zero => exact chainTerminates_of_ge anext k idx hterm
  | succ m ih =>
    by_cases hlt : idx < n
    · cases k with
      | zero => rw [chain_succ_of_lt _ _ _ hlt, List.length_cons] at hle; omega
      | succ k =>
        rw [chainTerminates_succ_of_lt _ _ _ hlt] at hterm ⊢
        rw [chain_succ_of_lt _ _ _ hlt, List.length_cons] at hle; exact ih hterm (by omega)
    · exact chainTerminates_of_ge anext k idx (not_lt.mp hlt)

/-- Updating `anext` at an unvisited index `i` leaves `chain anext fuel idx` unchanged. -/
theorem chain_update_of_not_mem {anext : Fin n → ℕ} {i : Fin n} {v fuel idx : ℕ}
    (hnot : i ∉ chain anext fuel idx) :
    chain (Function.update anext i v) fuel idx = chain anext fuel idx := by
  induction fuel generalizing idx with
  | zero => rfl
  | succ f ih =>
    by_cases hlt : idx < n
    · rw [chain_succ_of_lt _ _ _ hlt, List.mem_cons, not_or] at hnot
      rw [chain_succ_of_lt _ _ _ hlt, Function.update_of_ne (Ne.symm hnot.1), ih hnot.2,
        ← chain_succ_of_lt anext f idx hlt]
    · simp [chain_succ_of_ge _ _ _ (not_lt.mp hlt)]

/-- Updating `anext` at an unvisited index `i` preserves `chainTerminates`. -/
theorem chainTerminates_update_of_not_mem {anext : Fin n → ℕ} {i : Fin n} {v fuel idx : ℕ}
    (hnot : i ∉ chain anext fuel idx) :
    chainTerminates (Function.update anext i v) fuel idx ↔ chainTerminates anext fuel idx := by
  induction fuel generalizing idx with
  | zero => simp
  | succ f ih =>
    by_cases hlt : idx < n
    · rw [chain_succ_of_lt _ _ _ hlt, List.mem_cons, not_or] at hnot
      rw [chainTerminates_succ_of_lt _ _ _ hlt, chainTerminates_succ_of_lt _ _ _ hlt,
        Function.update_of_ne (Ne.symm hnot.1)]; exact ih hnot.2
    · simp [chainTerminates_of_ge, not_lt.mp hlt]

/-- Adding one extra step of fuel to a terminating chain leaves the result unchanged. -/
theorem chain_succ_eq_of_terminates {anext : Fin n → ℕ} {fuel idx : ℕ}
    (hterm : chainTerminates anext fuel idx) :
    chain anext (fuel + 1) idx = chain anext fuel idx :=
  chain_eq_of_chainTerminates hterm (Nat.le_succ fuel)

private lemma chainTerminates_pred_of_mem {anext : Fin n → ℕ} {i : Fin n} :
    ∀ (fuel idx : ℕ), i ∈ chain anext fuel idx → chainTerminates anext fuel idx →
      chainTerminates anext (fuel - 1) (anext i) := by
  intro fuel; induction fuel with
  | zero => intro idx hmem _; rw [chain_zero] at hmem; exact (List.not_mem_nil hmem).elim
  | succ f ih =>
    intro idx hmem hterm
    by_cases hlt : idx < n
    · rw [chain_succ_of_lt _ _ _ hlt, List.mem_cons] at hmem
      rw [chainTerminates_succ_of_lt _ _ _ hlt] at hterm
      rcases hmem with rfl | hmem
      · exact hterm
      · exact chainTerminates_mono (ih (anext ⟨idx, hlt⟩) hmem hterm) (Nat.sub_le f 1)
    · rw [chain_succ_of_ge _ _ _ (not_lt.mp hlt)] at hmem
      exact (List.not_mem_nil hmem).elim

private lemma not_mem_chain_of_chainTerminates {anext : Fin n → ℕ} (i : Fin n) :
    ∀ (fuel : ℕ), chainTerminates anext fuel (anext i) →
      i ∉ chain anext fuel (anext i) := by
  intro fuel; induction fuel with
  | zero => intro _ hmem; rw [chain_zero] at hmem; exact List.not_mem_nil hmem
  | succ f ih =>
    intro hterm hmem
    have hterm_f : chainTerminates anext f (anext i) :=
      chainTerminates_pred_of_mem (f + 1) (anext i) hmem hterm
    rw [chain_eq_of_chainTerminates hterm_f (Nat.le_succ f)] at hmem
    exact ih hterm_f hmem

/-- Any terminating chain has no duplicate indices. -/
theorem chain_nodup_of_chainTerminates {anext : Fin n → ℕ} :
    ∀ (fuel idx : ℕ), chainTerminates anext fuel idx → (chain anext fuel idx).Nodup := by
  intro fuel; induction fuel with
  | zero => intro idx _; rw [chain_zero]; exact List.nodup_nil
  | succ f ih =>
    intro idx hterm
    by_cases hlt : idx < n
    · rw [chainTerminates_succ_of_lt _ _ _ hlt] at hterm
      rw [chain_succ_of_lt _ _ _ hlt, List.nodup_cons]
      exact ⟨not_mem_chain_of_chainTerminates ⟨idx, hlt⟩ f hterm, ih (anext ⟨idx, hlt⟩) hterm⟩
    · rw [chain_succ_of_ge _ _ _ (not_lt.mp hlt)]; exact List.nodup_nil

/-! ### Lists, Finite Set Abstraction, and Lengths -/

/-- Unfolding lemma for `Arrayset.usedIndices`. -/
theorem usedIndices_def (a : Arrayset n) : a.usedIndices = chain a.anext n a.usedHead := rfl
/-- Unfolding lemma for `Arrayset.freeIndices`. -/
theorem freeIndices_def (a : Arrayset n) : a.freeIndices = chain a.anext n a.freeHead := rfl
/-- Unfolding lemma for `Arrayset.usedVals`. -/
theorem usedVals_def (a : Arrayset n) : a.usedVals = a.usedIndices.map a.avals := rfl
/-- Unfolding lemma for `Arrayset.toFinset`. -/
theorem toFinset_def (a : Arrayset n) : a.toFinset = a.usedVals.toFinset := rfl
/-- Unfolding lemma for `Arrayset.len`. -/
theorem len_def (a : Arrayset n) : a.len = a.usedIndices.length := rfl
/-- Unfolding lemma for `Arrayset.lenFree`. -/
theorem lenFree_def (a : Arrayset n) : a.lenFree = a.freeIndices.length := rfl
/-- Membership in `a.toFinset` coincides with membership in `a.usedVals`. -/
@[simp, grind =] theorem mem_toFinset_iff (val : ℤ) (a : Arrayset n) :
    val ∈ a.toFinset ↔ val ∈ a.usedVals := List.mem_toFinset

/-! ### Membership Predicates `isElement` and `isElementNat` -/

/-- Unfolding lemma for `Arrayset.isElement`. -/
theorem isElement_def (val : ℤ) (a : Arrayset n) :
    a.isElement val = isElementFrom a.anext a.avals val n a.usedHead := rfl
/-- Unfolding lemma for `Arrayset.isElementNat`. -/
theorem isElementNat_def (val : ℤ) (a : Arrayset n) :
    a.isElementNat val = if a.isElement val then 1 else 0 := rfl
/-- `isElementNat val a = 1` iff `isElement val a = true`. -/
@[simp, grind =] theorem isElementNat_eq_one_iff (val : ℤ) (a : Arrayset n) :
    a.isElementNat val = 1 ↔ a.isElement val = true := by
  rw [isElementNat_def]; cases a.isElement val <;> simp
/-- `isElementNat val a = 0` iff `isElement val a = false`. -/
@[simp, grind =] theorem isElementNat_eq_zero_iff (val : ℤ) (a : Arrayset n) :
    a.isElementNat val = 0 ↔ a.isElement val = false := by
  rw [isElementNat_def]; cases a.isElement val <;> simp

/-- Zero-fuel `isElementFrom` returns `false`. -/
@[simp, grind =] theorem isElementFrom_zero (anext : Fin n → ℕ) (avals : Fin n → ℤ)
    (val : ℤ) (idx : ℕ) : isElementFrom anext avals val 0 idx = false := rfl
/-- Unfolding `isElementFrom` with positive fuel when `idx < n`. -/
@[simp, grind =] theorem isElementFrom_succ_of_lt (anext : Fin n → ℕ) (avals : Fin n → ℤ)
    (val : ℤ) (fuel idx : ℕ) (h : idx < n) :
    isElementFrom anext avals val (fuel + 1) idx =
      if avals ⟨idx, h⟩ == val then true
      else isElementFrom anext avals val fuel (anext ⟨idx, h⟩) :=
  dite_eq_left h
/-- Unfolding `isElementFrom` with positive fuel when `n ≤ idx`. -/
@[simp, grind =] theorem isElementFrom_succ_of_ge (anext : Fin n → ℕ) (avals : Fin n → ℤ)
    (val : ℤ) (fuel idx : ℕ) (h : n ≤ idx) :
    isElementFrom anext avals val (fuel + 1) idx = false := dite_eq_right (not_lt.mpr h)

/-- `isElementFrom` returns `true` iff `val` appears in the mapped chain values. -/
theorem isElementFrom_eq_true_iff (anext : Fin n → ℕ) (avals : Fin n → ℤ) (val : ℤ) :
    ∀ (fuel idx : ℕ),
      isElementFrom anext avals val fuel idx = true ↔ val ∈ (chain anext fuel idx).map avals := by
  intro fuel; induction fuel with
  | zero => intro idx; rw [isElementFrom_zero, chain_zero]; simp
  | succ f ih =>
    intro idx; by_cases h : idx < n
    · rw [chain_succ_of_lt _ _ _ h, List.map_cons, List.mem_cons,
        isElementFrom_succ_of_lt _ _ _ _ _ h]
      by_cases heq : avals ⟨idx, h⟩ = val
      · simp [heq.symm]
      · simp [beq_false_of_ne heq, Ne.symm heq, ih (anext ⟨idx, h⟩)]
    · have hge : n ≤ idx := not_lt.mp h
      rw [isElementFrom_succ_of_ge _ _ _ _ _ hge, chain_succ_of_ge _ _ _ hge]; simp

/-- `a.isElement val = true` iff `val ∈ a.toFinset`. -/
@[simp, grind =] theorem isElement_eq_true_iff (val : ℤ) (a : Arrayset n) :
    a.isElement val = true ↔ val ∈ a.toFinset := by
  rw [isElement_def, isElementFrom_eq_true_iff, mem_toFinset_iff, usedVals_def, usedIndices_def]
/-- `a.isElement val = false` iff `val ∉ a.toFinset`. -/
@[simp, grind =] theorem isElement_eq_false_iff (val : ℤ) (a : Arrayset n) :
    a.isElement val = false ↔ val ∉ a.toFinset := by
  rw [← Bool.not_eq_true, isElement_eq_true_iff]

/-! ### Predecessor Search `elementPrevFromAux` and `elementPrevFrom` -/

/-- With zero fuel, `elementPrevFromAux` returns `n`. -/
@[simp, grind =] theorem elementPrevFromAux_zero (anext : Fin n → ℕ) (avals : Fin n → ℤ)
    (val : ℤ) (idx : ℕ) : elementPrevFromAux anext avals val 0 idx = n := rfl
/-- When `n ≤ idx`, `elementPrevFromAux` returns `n`. -/
@[simp, grind =] theorem elementPrevFromAux_succ_of_ge (anext : Fin n → ℕ) (avals : Fin n → ℤ)
    (val : ℤ) (fuel idx : ℕ) (h : n ≤ idx) :
    elementPrevFromAux anext avals val (fuel + 1) idx = n := dite_eq_right (not_lt.mpr h)
/-- When `idx < n` and the successor `anext ⟨idx, h⟩ ≥ n`, `elementPrevFromAux` returns `n`. -/
@[simp, grind =] theorem elementPrevFromAux_succ_of_next_ge (anext : Fin n → ℕ)
    (avals : Fin n → ℤ) (val : ℤ) (fuel idx : ℕ) (h : idx < n) (hn : n ≤ anext ⟨idx, h⟩) :
    elementPrevFromAux anext avals val (fuel + 1) idx = n :=
  (dite_eq_left h).trans (dite_eq_right (not_lt.mpr hn))
/-- When `avals ⟨anext ⟨idx, h⟩, hn⟩ = val`, `elementPrevFromAux` returns `idx`. -/
@[simp, grind =] theorem elementPrevFromAux_succ_of_eq (anext : Fin n → ℕ) (avals : Fin n → ℤ)
    (val : ℤ) (fuel idx : ℕ) (h : idx < n) (hn : anext ⟨idx, h⟩ < n)
    (heq : avals ⟨anext ⟨idx, h⟩, hn⟩ = val) :
    elementPrevFromAux anext avals val (fuel + 1) idx = idx :=
  (dite_eq_left h).trans
    ((dite_eq_left hn).trans (ite_eq_left_iff.mpr fun hne => absurd (beq_iff_eq.mpr heq) hne))
/-- When `avals ⟨anext ⟨idx, h⟩, hn⟩ ≠ val`, `elementPrevFromAux` recurses from `anext ⟨idx, h⟩`. -/
@[simp, grind =] theorem elementPrevFromAux_succ_of_ne (anext : Fin n → ℕ) (avals : Fin n → ℤ)
    (val : ℤ) (fuel idx : ℕ) (h : idx < n) (hn : anext ⟨idx, h⟩ < n)
    (hne : avals ⟨anext ⟨idx, h⟩, hn⟩ ≠ val) :
    elementPrevFromAux anext avals val (fuel + 1) idx =
      elementPrevFromAux anext avals val fuel (anext ⟨idx, h⟩) :=
  (dite_eq_left h).trans ((dite_eq_left hn).trans (ite_eq_right_iff.mpr (by simp [hne])))
/-- Unfolding lemma for `Arrayset.elementPrevFrom`. -/
theorem elementPrevFrom_def (start : ℕ) (val : ℤ) (a : Arrayset n) :
    a.elementPrevFrom start val = elementPrevFromAux a.anext a.avals val n start := rfl

/-! ### Initial State, Mutators, and Specification Operations -/

/-- `init n` sets `anext i = i.val + 1`. -/
@[simp, grind =] theorem init_anext (n : ℕ) : (init n).anext = fun i : Fin n => i.val + 1 := rfl
/-- `init n` sets all values to `0`. -/
@[simp, grind =] theorem init_avals (n : ℕ) : (init n).avals = fun _ : Fin n => 0 := rfl
/-- `init n` sets `freeHead = 0`. -/
@[simp, grind =] theorem init_freeHead (n : ℕ) : (init n).freeHead = 0 := rfl
/-- `init n` sets `usedHead = n`. -/
@[simp, grind =] theorem init_usedHead (n : ℕ) : (init n).usedHead = n := rfl

/-- Unfolding lemma for `Arrayset.add`. -/
theorem add_def (val : ℤ) (a : Arrayset n) :
    a.add val = if hfull : a.freeHead < n then
      if a.usedHead < n && a.isElement val then a
      else let i : Fin n := ⟨a.freeHead, hfull⟩
        { anext := Function.update a.anext i a.usedHead, avals := Function.update a.avals i val,
          freeHead := a.anext i, usedHead := a.freeHead } else a := rfl

/-- Unfolding lemma for `Arrayset.del`. -/
theorem del_def (val : ℤ) (a : Arrayset n) :
    a.del val = if hused : a.usedHead < n then
      let curr : Fin n := ⟨a.usedHead, hused⟩
      if a.avals curr == val then
        { a with
          usedHead := a.anext curr, anext := Function.update a.anext curr a.freeHead,
          freeHead := a.usedHead }
      else if hprev : a.elementPrevFrom a.usedHead val < n then
        let prev : Fin n := ⟨a.elementPrevFrom a.usedHead val, hprev⟩
        if hcurr : a.anext prev < n then
          let curr' : Fin n := ⟨a.anext prev, hcurr⟩
          { a with
            anext :=
              Function.update (Function.update a.anext prev (a.anext curr')) curr' a.freeHead,
            freeHead := a.anext prev } else a else a else a := rfl

/-- Applying `.add v` executes `a.add v`. -/
@[simp, grind =] theorem applyOp_add (a : Arrayset n) (v : ℤ) :
    a.applyOp (.add v) = a.add v := rfl
/-- Applying `.del v` executes `a.del v`. -/
@[simp, grind =] theorem applyOp_del (a : Arrayset n) (v : ℤ) :
    a.applyOp (.del v) = a.del v := rfl
/-- Applying the empty operation list leaves `a` unchanged. -/
@[simp, grind =] theorem applyOps_nil (a : Arrayset n) : a.applyOps [] = a := rfl
/-- Applying `op :: ops` applies `op` first and then `ops`. -/
@[simp, grind =] theorem applyOps_cons (a : Arrayset n) (op : Op) (ops : List Op) :
    a.applyOps (op :: ops) = (a.applyOp op).applyOps ops := rfl
/-- Specification of `.add v` inserts `v` when `s.card < n`. -/
@[simp, grind =] theorem specOp_add (n : ℕ) (s : Finset ℤ) (v : ℤ) :
    specOp n s (.add v) = if s.card < n then insert v s else s := rfl
/-- Specification of `.del v` erases `v` from `s`. -/
@[simp, grind =] theorem specOp_del (n : ℕ) (s : Finset ℤ) (v : ℤ) :
    specOp n s (.del v) = s.erase v := rfl
/-- Specification of the empty operation list leaves `s` unchanged. -/
@[simp, grind =] theorem specOps_nil (n : ℕ) (s : Finset ℤ) : specOps n s [] = s := rfl
/-- Specification of `op :: ops` applies `specOp n s op` first and then `ops`. -/
@[simp, grind =] theorem specOps_cons (n : ℕ) (s : Finset ℤ) (op : Op) (ops : List Op) :
    specOps n s (op :: ops) = specOps n (specOp n s op) ops := rfl

/-- When `v ∈ s`, `specOp n s (.add v) = insert v s` regardless of `s.card < n`. -/
theorem specOp_add_eq_insert_of_mem {n : ℕ} {s : Finset ℤ} {v : ℤ} (hmem : v ∈ s) :
    specOp n s (.add v) = insert v s := by
  rw [specOp_add]; split_ifs; exacts [rfl, (Finset.insert_eq_of_mem hmem).symm]

/-! ### Invariant Characterizations and Projections -/

/-- Global duplicate-freeness implies per-value duplicate-freeness for every integer `val`. -/
theorem NoDupsAll.noDups {a : Arrayset n} (h : a.NoDupsAll) (val : ℤ) : a.NoDups val := by
  rw [noDups_iff]; exact List.nodup_iff_count_le_one.mp ((noDupsAll_iff a).mp h) val
/-- `NoDupsAll a` iff `NoDups val a` holds for all `val : ℤ`. -/
theorem noDupsAll_iff_forall_noDups (a : Arrayset n) :
    a.NoDupsAll ↔ ∀ val : ℤ, a.NoDups val := by
  rw [noDupsAll_iff]; simp only [noDups_iff]; exact List.nodup_iff_count_le_one
/-- `GoodStateAll a` implies `GoodState val a` for every integer `val`. -/
theorem GoodStateAll.goodState {a : Arrayset n} (h : a.GoodStateAll) (val : ℤ) :
    a.GoodState val :=
  ⟨h.wf, h.heads_ne, h.no_dups_all.noDups val, h.len_add_lenFree⟩

/-! ### Partition, Head-Separation, and Terminator Lemmas -/

/-- If `n ≤ a.usedHead`, the used index list is empty. -/
theorem usedIndices_eq_nil_of_ge {a : Arrayset n} (h : n ≤ a.usedHead) : a.usedIndices = [] :=
  chain_of_ge a.anext n a.usedHead h
/-- If `n ≤ a.freeHead`, the free index list is empty. -/
theorem freeIndices_eq_nil_of_ge {a : Arrayset n} (h : n ≤ a.freeHead) : a.freeIndices = [] :=
  chain_of_ge a.anext n a.freeHead h

/-- When `a.len + a.lenFree = n` and `a.len < n`, the free list is nonempty (`a.freeHead < n`). -/
theorem freeHead_lt_of_len_lt {a : Arrayset n} (hsum : a.len + a.lenFree = n) (hlt : a.len < n) :
    a.freeHead < n := by
  by_contra hge
  simp [lenFree_def, freeIndices_eq_nil_of_ge (not_lt.mp hge)] at hsum
  omega

/-- In a well-formed `Arrayset` of positive capacity with `len + lenFree = n`,
`a.freeHead ≠ a.usedHead`. -/
theorem freeHeadUsedHeadRel_of_wf {a : Arrayset n} (hn_pos : 0 < n) (hwf : a.IsWellFormed)
    (hsum : a.len + a.lenFree = n) : a.FreeHeadUsedHeadRel := by
  rw [freeHeadUsedHeadRel_iff]; intro heq
  by_cases hlt : a.usedHead < n
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn_pos)
    exact hwf.disjoint_lists
      (by rw [usedIndices_def, chain_succ_of_lt _ _ _ hlt]; exact List.mem_cons_self)
      (by rw [freeIndices_def, heq, chain_succ_of_lt _ _ _ hlt]; exact List.mem_cons_self)
  · have hge : n ≤ a.usedHead := not_lt.mp hlt
    simp [len_def, lenFree_def, usedIndices_eq_nil_of_ge hge,
      freeIndices_eq_nil_of_ge (heq ▸ hge)] at hsum
    omega

/-- In a well-formed `Arrayset` with `len + lenFree = n`, every index `i : Fin n` belongs to
either `a.usedIndices` or `a.freeIndices`. -/
theorem mem_usedIndices_or_mem_freeIndices {a : Arrayset n} (hwf : a.IsWellFormed)
    (hsum : a.len + a.lenFree = n) (i : Fin n) : i ∈ a.usedIndices ∨ i ∈ a.freeIndices := by
  have hdisj := List.disjoint_toFinset_iff_disjoint.mpr hwf.disjoint_lists
  have hcard : (a.usedIndices.toFinset ∪ a.freeIndices.toFinset).card =
      (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_union_of_disjoint hdisj, List.toFinset_card_of_nodup hwf.used_nodup,
      List.toFinset_card_of_nodup hwf.free_nodup, ← len_def, ← lenFree_def, hsum, Finset.card_fin]
  have hmem : i ∈ a.usedIndices.toFinset ∪ a.freeIndices.toFinset :=
    Finset.eq_univ_of_card _ hcard ▸ Finset.mem_univ i
  simpa only [Finset.mem_union, List.mem_toFinset] using hmem

/-- In a well-formed `Arrayset` with `len + lenFree = n`, `i ∈ a.usedIndices` iff
`i ∉ a.freeIndices`. -/
theorem mem_usedIndices_iff_not_mem_freeIndices {a : Arrayset n} (hwf : a.IsWellFormed)
    (hsum : a.len + a.lenFree = n) (i : Fin n) : i ∈ a.usedIndices ↔ i ∉ a.freeIndices :=
  ⟨fun hu hf => hwf.disjoint_lists hu hf,
   fun hnot => (mem_usedIndices_or_mem_freeIndices hwf hsum i).resolve_right hnot⟩

private lemma anext_getLast_chain_eq {anext : Fin n → ℕ} (hle : ∀ i : Fin n, anext i ≤ n) :
    ∀ (fuel idx : ℕ), chainTerminates anext fuel idx →
      ∀ (hne : chain anext fuel idx ≠ []), anext ((chain anext fuel idx).getLast hne) = n := by
  intro fuel; induction fuel with
  | zero => intro idx _ hne; exact (hne (chain_zero anext idx)).elim
  | succ f ih =>
    intro idx hterm hne; by_cases hlt : idx < n
    · rw [chainTerminates_succ_of_lt _ _ _ hlt] at hterm
      have hchain := chain_succ_of_lt anext f idx hlt
      by_cases htail : chain anext f (anext ⟨idx, hlt⟩) = []
      · have hget : (chain anext (f + 1) idx).getLast hne = ⟨idx, hlt⟩ := by simp [hchain, htail]
        rw [hget]; refine le_antisymm (hle ⟨idx, hlt⟩) ?_
        cases f with
        | zero => exact hterm
        | succ f' =>
          by_contra hlt_nxt
          exact List.cons_ne_nil _ _
            (htail ▸ chain_succ_of_lt anext f' (anext ⟨idx, hlt⟩) (not_le.mp hlt_nxt)).symm
      · simp only [hchain, List.getLast_cons htail]
        exact ih (anext ⟨idx, hlt⟩) hterm htail
    · exact (hne (chain_succ_of_ge anext f idx (not_lt.mp hlt))).elim

/-- In a well-formed `Arrayset`, the last element of a nonempty `usedIndices` points to `n`. -/
theorem anext_getLast_usedIndices_eq {a : Arrayset n} (hwf : a.IsWellFormed)
    (hne : a.usedIndices ≠ []) : a.anext (a.usedIndices.getLast hne) = n :=
  anext_getLast_chain_eq hwf.anext_le n a.usedHead hwf.used_terminates hne

/-- In a well-formed `Arrayset`, the last element of a nonempty `freeIndices` points to `n`. -/
theorem anext_getLast_freeIndices_eq {a : Arrayset n} (hwf : a.IsWellFormed)
    (hne : a.freeIndices ≠ []) : a.anext (a.freeIndices.getLast hne) = n :=
  anext_getLast_chain_eq hwf.anext_le n a.freeHead hwf.free_terminates hne

end Arrayset

end Papers.arxiv_2205_11709
