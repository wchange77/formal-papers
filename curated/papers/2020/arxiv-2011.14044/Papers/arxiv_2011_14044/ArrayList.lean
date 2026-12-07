module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiago Lopes Soares, "A Deductive
   Verification Framework For Higher Order Programs", arXiv:2011.14044,
   https://arxiv.org/abs/2011.14044. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation

/-!
# Why3 ArrayList Example and Verification Conditions

Formalizes the introductory WhyML deductive verification example from Section 2 (`main.tex:105-162`)
and Appendix A (`main.tex:545-567`) of `arXiv:2011.14044`: a polymorphic `ArrayList` record
carrying the type invariant `0 ≤ size ≤ arr.size` and its `set` operation with all six
verification conditions (array-bounds safety, invariant preservation, returned previous value,
updated target slot, preserved logical size, and untouched-index frame condition).

## Main definitions

* `Papers.arxiv_2011_14044.ArrayList`: Polymorphic array-backed list with invariant
  `size ≤ arr.size`.
* `Papers.arxiv_2011_14044.ArrayList.set`: Index update returning `(oldValue, updatedList)`.

## Main results

* `Papers.arxiv_2011_14044.ArrayList.set_spec`: Full Why3 contract (all postconditions and
  type-invariant preservation) for `ArrayList.set`.
* `Papers.arxiv_2011_14044.arrayList_set_nonvacuity`: Concrete ground non-vacuity witness on a
  3-element integer array list.
-/

public section

namespace Papers.arxiv_2011_14044

universe u

/-- Polymorphic array list from Section 2 (`main.tex:110-123`), consisting of a backing array
`arr`, a logical length `size`, and the type invariant `size ≤ arr.size` (nonnegativity `0 ≤ size`
holds automatically on `ℕ`). -/
@[ext]
structure ArrayList (α : Type u) : Type u where
  /-- Backing array storing the elements. -/
  arr : Array α
  /-- Logical number of active elements in the array list. -/
  size : ℕ
  /-- Type invariant `0 ≤ size ≤ arr.length` (`main.tex:122`). -/
  size_le_arr_size : size ≤ arr.size

namespace ArrayList

/-- Empty array list witnessing canonical inhabitation of `ArrayList α`. -/
@[expose]
def empty {α : Type u} : ArrayList α where
  arr := #[]
  size := 0
  size_le_arr_size := Nat.le_refl 0

/-- Backing array of `ArrayList.empty` is empty. -/
@[simp]
theorem empty_arr {α : Type u} : (empty : ArrayList α).arr = #[] := rfl

/-- Logical size of `ArrayList.empty` is `0`. -/
@[simp]
theorem empty_size {α : Type u} : (empty : ArrayList α).size = 0 := rfl

instance instInhabitedArrayList {α : Type u} : Inhabited (ArrayList α) := ⟨empty⟩

/-- Integer-cast form of the type invariant `0 ≤ size ≤ arr.length` (`main.tex:122`). -/
theorem int_invariant {α : Type u} (al : ArrayList α) :
    (0 : ℤ) ≤ (al.size : ℤ) ∧ (al.size : ℤ) ≤ (al.arr.size : ℤ) :=
  ⟨Int.natCast_nonneg al.size, Int.ofNat_le.mpr al.size_le_arr_size⟩

/-- Safety verification condition for `set` (`main.tex:134, 161`): the precondition `i < al.size`
combined with the type invariant guarantees `i < al.arr.size`. -/
theorem index_lt_arr_size {α : Type u} (al : ArrayList α) {i : ℕ} (hi : i < al.size) :
    i < al.arr.size :=
  Nat.lt_of_lt_of_le hi al.size_le_arr_size

/-- Replace the element at index `i` with `e`, returning the previous element and the updated
array list (`main.tex:128-159`). -/
def set {α : Type u} (al : ArrayList α) (i : ℕ) (e : α) (hi : i < al.size) :
    α × ArrayList α :=
  let hlt : i < al.arr.size := al.index_lt_arr_size hi
  let ret : α := al.arr[i]'hlt
  let arr' : Array α := al.arr.set i e hlt
  (ret, ⟨arr', al.size, by
    simpa [arr', Array.size_set] using al.size_le_arr_size⟩)

/-- Postcondition 1 (`main.tex:142`): `set` returns the previous value stored at index `i`. -/
theorem set_result_eq_old {α : Type u} (al : ArrayList α) (i : ℕ) (e : α) (hi : i < al.size) :
    (al.set i e hi).1 = al.arr[i]'(al.index_lt_arr_size hi) := by
  rcases al with ⟨arr, size, hinv⟩
  simp [set]

/-- Postcondition 3 (`main.tex:149`): `set` preserves the logical `size` field. -/
@[simp]
theorem set_size_eq {α : Type u} (al : ArrayList α) (i : ℕ) (e : α) (hi : i < al.size) :
    (al.set i e hi).2.size = al.size := by
  rcases al with ⟨arr, size, hinv⟩
  simp [set]

/-- Auxiliary size preservation for the backing array under `set`. -/
@[simp]
theorem set_arr_size_eq {α : Type u} (al : ArrayList α) (i : ℕ) (e : α) (hi : i < al.size) :
    (al.set i e hi).2.arr.size = al.arr.size := by
  rcases al with ⟨arr, size, hinv⟩
  simp [set]

/-- Postcondition 2 (`main.tex:143`): after `set`, index `i` holds the new element `e`. -/
theorem set_arr_self {α : Type u} (al : ArrayList α) (i : ℕ) (e : α) (hi : i < al.size) :
    (al.set i e hi).2.arr[i]'(by
      simpa using al.index_lt_arr_size hi) = e := by
  rcases al with ⟨arr, size, hinv⟩
  simp [set]

/-- Postcondition 4 (`main.tex:150-151`): every active index `j ≠ i` retains its previous value. -/
theorem set_arr_ne {α : Type u} (al : ArrayList α) (i : ℕ) (e : α) (hi : i < al.size)
    {j : ℕ} (hj : j < al.size) (hne : j ≠ i) :
    (al.set i e hi).2.arr[j]'(by
      simpa using al.index_lt_arr_size hj) =
      al.arr[j]'(al.index_lt_arr_size hj) := by
  simp only [set]
  exact Array.getElem_set_ne (al.index_lt_arr_size hi) (al.index_lt_arr_size hj) hne.symm

/-- Type-invariant preservation for `set` (`main.tex:122, 161`). -/
theorem set_invariant {α : Type u} (al : ArrayList α) (i : ℕ) (e : α) (hi : i < al.size) :
    (al.set i e hi).2.size ≤ (al.set i e hi).2.arr.size :=
  (al.set i e hi).2.size_le_arr_size

/-- Combined Why3 verification contract for `ArrayList.set` (`main.tex:134-161`), discharging all
functional postconditions and invariant preservation from the precondition `i < al.size`. -/
theorem set_spec {α : Type u} (al : ArrayList α) (i : ℕ) (e : α) (hi : i < al.size) :
    let res := al.set i e hi
    res.1 = al.arr[i]'(al.index_lt_arr_size hi) ∧
    res.2.size = al.size ∧
    res.2.size ≤ res.2.arr.size ∧
    res.2.arr[i]'(by simpa [res] using al.index_lt_arr_size hi) = e ∧
    ∀ j (hj : j < al.size), j ≠ i →
      res.2.arr[j]'(by simpa [res] using al.index_lt_arr_size hj) =
        al.arr[j]'(al.index_lt_arr_size hj) := by
  refine ⟨al.set_result_eq_old i e hi, al.set_size_eq i e hi, al.set_invariant i e hi,
    al.set_arr_self i e hi, ?_⟩
  intro j hj hne
  exact al.set_arr_ne i e hi hj hne

end ArrayList

/-- Non-degenerate ground witness showing that `ArrayList` and the preconditions and postconditions
of `ArrayList.set` are jointly inhabited on a 3-element integer array list. -/
theorem arrayList_set_nonvacuity :
    ∃ (al : ArrayList ℤ) (i : ℕ) (e : ℤ) (hi : i < al.size),
      al.size = 3 ∧
      (al.set i e hi).1 = 20 ∧
      (al.set i e hi).2.arr = #[10, 99, 30, 0] := by
  let al : ArrayList ℤ := ⟨#[10, 20, 30, 0], 3, by decide⟩
  refine ⟨al, 1, 99, by decide, rfl, ?_, ?_⟩
  · simp [al, ArrayList.set]
  · simp [al, ArrayList.set]

end Papers.arxiv_2011_14044
