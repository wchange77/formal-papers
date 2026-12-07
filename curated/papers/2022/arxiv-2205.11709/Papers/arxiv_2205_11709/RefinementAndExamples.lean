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
public import Papers.arxiv_2205_11709.AddCorrectness
public import Papers.arxiv_2205_11709.Defs
public import Papers.arxiv_2205_11709.DelCorrectness

/-!
# Worked Example, Refinement to `Finset ℤ`, and Non-Vacuity Witnesses

Formalizes:

1. **Refinement / simulation to a finite set (`Finset ℤ`)**: for any positive capacity `n > 0`
   (including `n = defaultArrSz = 256`), starting from `init n` and applying an arbitrary sequence
   of `add` and `del` operations (`Op`, `applyOps` in `Defs`) preserves `GoodStateAll` and refines
   the bounded-capacity `Finset ℤ` specification `specOps` (`Section 2.3`, lines 306–309;
   `Section 5.1`, lines 605–615).
2. **Concrete Figure 4 / Figure 5 worked example** (`Section 5.1`, lines 617–655, Figures
   `\ref{arrayset-pic}` and `\ref{arrayset-del-pic}`): constructs the exact capacity-5 `Arrayset`
   with `usedHead = 1`, `freeHead = 2`, used chain `1 → 0 → 5` holding values `[33, 22]`, and free
   chain `2 → 3 → 4 → 5`; proves it satisfies `GoodStateAll` (joint intended-domain non-vacuity
   witness), has `toFinset = {33, 22}`, and after `del 22` transitions to the exact Figure 5 state
   with `toFinset = {33}`, `len = 1`, `lenFree = 4`, and `freeHead = 0`.
3. **Capacity-256 (`ARR_SZ = 256`) non-vacuity and sharpness**: instantiates `GoodStateAll` on
   `Arrayset defaultArrSz` after insertions and deletions, and exhibits a concrete sharpness
   counterexample showing why `a.len < n` is necessary in `aset_add-works--thm` (when the array
   is full, adding a fresh element fails to insert it).

## Main declarations

- `Arrayset.toFinset_card_eq_len`: under `GoodStateAll`, `a.toFinset.card = a.len`.
- `Arrayset.applyOp_goodStateAll`, `Arrayset.applyOp_toFinset`,
  `Arrayset.applyOps_goodStateAll_and_toFinset`: single-step and multi-step invariant preservation
  and set refinement.
- `Arrayset.applyOps_goodStateAll`: every reachable state from `init n` (`0 < n`) satisfies
  `GoodStateAll`.
- `Arrayset.applyOps_toFinset`: exact simulation theorem showing `(applyOps (init n) ops).toFinset
  = specOps n ∅ ops`.
- `Arrayset.fig4Example`: the capacity-5 `Arrayset` state with contents `{33, 22}`.
- `Arrayset.fig4Example_fields`, `Arrayset.fig4Example_goodStateAll`,
  `Arrayset.fig4Example_toFinset`, `Arrayset.fig4Example_del22_fields`,
  `Arrayset.fig4Example_del22_spec`: exact verification of the capacity-5 worked example before
  and after `del 22`.
- `Arrayset.defaultArrSz_nonvacuity_witness`: non-degenerate witness on `Arrayset 256`.
- `Arrayset.add_works_sharpness_full`: concrete sharpness witness showing `a.len < n` cannot be
  dropped from `aset_add-works--thm`.

## Source correspondence

- `hardin-rar.tex`:
  - Section 2.3 (lines 306–309, specialization of functional set by fixed-memory array set):
    `toFinset_card_eq_len`, `applyOp_goodStateAll`, `applyOp_toFinset`,
    `applyOps_goodStateAll_and_toFinset`, `applyOps_goodStateAll`, `applyOps_toFinset`.
  - Section 5.1 (lines 617–655, Figures `\ref{arrayset-pic}` and `\ref{arrayset-del-pic}`):
    `fig4Example`, `fig4Example_fields`, `fig4Example_goodStateAll`, `fig4Example_toFinset`,
    `fig4Example_del22_fields`, `fig4Example_del22_spec`.
  - Section 5.3 (lines 832–837, `aset_add-works--thm` sharpness & `ARR_SZ = 256` witness):
    `defaultArrSz_nonvacuity_witness`, `add_works_sharpness_full`.

## Formalization notes

None. See `Papers/arxiv_2205_11709/README.md`.
-/

public section

namespace Papers.arxiv_2205_11709

namespace Arrayset

/-! ### Bounded-Capacity Finite Set Refinement -/

/-- Under `GoodStateAll`, the cardinality of `a.toFinset` equals the used-list length `a.len`. -/
theorem toFinset_card_eq_len {n : ℕ} {a : Arrayset n} (hgood : a.GoodStateAll) :
    a.toFinset.card = a.len := by
  rw [toFinset_def, List.toFinset_card_of_nodup ((noDupsAll_iff a).mp hgood.no_dups_all),
      usedVals_def, List.length_map, len_def]

/-- Single-step invariant preservation for `applyOp`. -/
theorem applyOp_goodStateAll {n : ℕ} {a : Arrayset n} (hgood : a.GoodStateAll) (op : Op) :
    (a.applyOp op).GoodStateAll := by
  cases op with
  | add v => exact add_goodStateAll hgood v
  | del v => exact del_goodStateAll hgood v

/-- Single-step set-abstraction refinement for `applyOp`. -/
theorem applyOp_toFinset {n : ℕ} {a : Arrayset n} (hgood : a.GoodStateAll) (op : Op) :
    (a.applyOp op).toFinset = specOp n a.toFinset op := by
  cases op with
  | add v =>
    rw [applyOp_add, specOp_add, toFinset_card_eq_len hgood]
    by_cases hlt : a.len < n
    · simp only [hlt, ↓reduceIte]
      exact add_toFinset_of_len_lt (hgood.goodState v) hlt
    · have hle : a.len ≤ n := by have := hgood.len_add_lenFree; omega
      have heq : a.len = n := by omega
      simp only [hlt, ↓reduceIte]
      rw [add_eq_self_of_len_eq hgood.len_add_lenFree heq v]
  | del v =>
    rw [applyOp_del, specOp_del]
    exact del_toFinset (hgood.goodState v)

/-- Multi-step invariant preservation and refinement from any `GoodStateAll` state. -/
theorem applyOps_goodStateAll_and_toFinset {n : ℕ} {a : Arrayset n} (hgood : a.GoodStateAll)
    (ops : List Op) :
    (a.applyOps ops).GoodStateAll ∧
    (a.applyOps ops).toFinset = specOps n a.toFinset ops := by
  induction ops generalizing a with
  | nil =>
    exact ⟨hgood, rfl⟩
  | cons op rest ih =>
    have hgood' := applyOp_goodStateAll hgood op
    have hset' := applyOp_toFinset hgood op
    obtain ⟨h1, h2⟩ := ih hgood'
    exact ⟨h1, by simpa [applyOps_cons, specOps_cons, hset'] using h2⟩

/-- Every state reachable from `init n` (`0 < n`) via any sequence of `add`/`del` operations
satisfies `GoodStateAll`. -/
theorem applyOps_goodStateAll {n : ℕ} (hn : 0 < n) (ops : List Op) :
    ((init n).applyOps ops).GoodStateAll :=
  (applyOps_goodStateAll_and_toFinset (init_goodStateAll hn) ops).1

/-- Full refinement theorem: for any positive capacity `n > 0` and any sequence of `add`/`del`
operations, the finite set represented by `Arrayset n` starting from `init n` coincides
identically with the capacity-bounded `Finset ℤ` specification `specOps n ∅ ops`. -/
theorem applyOps_toFinset {n : ℕ} (hn : 0 < n) (ops : List Op) :
    ((init n).applyOps ops).toFinset = specOps n ∅ ops := by
  have h := (applyOps_goodStateAll_and_toFinset (init_goodStateAll hn) ops).2
  simpa [init_toFinset] using h

/-! ### Worked Capacity-5 Example -/

/-- Capacity-5 `Arrayset` constructed via `((init 5).add 22).add 33`, yielding `usedHead = 1`,
`freeHead = 2`, `anext = [5, 0, 3, 4, 5]` (used chain `1 → 0 → 5`, free chain `2 → 3 → 4 → 5`),
and `avals = [22, 33, 0, 0, 0]` (set contents `{33, 22}`). -/
@[expose] def fig4Example : Arrayset 5 :=
  ((init 5).add 22).add 33

/-- `fig4Example` has `usedHead = 1`, `freeHead = 2`, `usedIndices = [1, 0]`,
`freeIndices = [2, 3, 4]`, and `usedVals = [33, 22]`. -/
theorem fig4Example_fields :
    fig4Example.usedHead = 1 ∧
    fig4Example.freeHead = 2 ∧
    fig4Example.usedIndices = [⟨1, by omega⟩, ⟨0, by omega⟩] ∧
    fig4Example.freeIndices = [⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩] ∧
    fig4Example.usedVals = [33, 22] := by
  decide

/-- `fig4Example` satisfies `GoodStateAll` (hence `GoodState val` for every `val : ℤ`). -/
theorem fig4Example_goodStateAll : fig4Example.GoodStateAll := by
  exact add_goodStateAll (add_goodStateAll (init_goodStateAll (by omega)) 22) 33

/-- `fig4Example` represents the finite set `{33, 22}`. -/
theorem fig4Example_toFinset : fig4Example.toFinset = {33, 22} := by
  have h := applyOps_toFinset (n := 5) (by omega) [.add 22, .add 33]
  simpa [fig4Example, Finset.pair_comm] using h

/-- Executing `fig4Example.del 22` produces `usedHead = 1`, `freeHead = 0`,
`usedIndices = [1]`, `freeIndices = [0, 2, 3, 4]`, and `usedVals = [33]`. -/
theorem fig4Example_del22_fields :
    (fig4Example.del 22).usedHead = 1 ∧
    (fig4Example.del 22).freeHead = 0 ∧
    (fig4Example.del 22).usedIndices = [⟨1, by omega⟩] ∧
    (fig4Example.del 22).freeIndices =
      [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩] ∧
    (fig4Example.del 22).usedVals = [33] := by
  decide

/-- After `del 22`, the represented finite set is `{33}`, `len = 1`, `lenFree = 4`, and
`GoodStateAll` is preserved. -/
theorem fig4Example_del22_spec :
    (fig4Example.del 22).GoodStateAll ∧
    (fig4Example.del 22).toFinset = {33} ∧
    (fig4Example.del 22).len = 1 ∧
    (fig4Example.del 22).lenFree = 4 ∧
    (fig4Example.del 22).isElementNat 22 = 0 ∧
    (fig4Example.del 22).isElementNat 33 = 1 := by
  refine ⟨del_goodStateAll fig4Example_goodStateAll 22, ?_, by decide, by decide,
          by decide, by decide⟩
  rw [del_toFinset (fig4Example_goodStateAll.goodState 22), fig4Example_toFinset]
  decide

/-! ### Capacity-256 (`ARR_SZ = 256`) Non-Vacuity & Sharpness Witnesses -/

/-- Non-degenerate intended-domain inhabitation witness at capacity `defaultArrSz = 256`:
inserting three distinct integers and deleting one yields a `GoodStateAll` state with `len = 2`,
`lenFree = 254`, `toFinset = {10, 30}`, and `isElementNat 20 = 0`. -/
theorem defaultArrSz_nonvacuity_witness :
    ∃ a : Arrayset defaultArrSz,
      a.GoodStateAll ∧
      a.len = 2 ∧
      a.lenFree = 254 ∧
      a.toFinset = {10, 30} ∧
      a.isElementNat 10 = 1 ∧
      a.isElementNat 20 = 0 ∧
      a.isElementNat 30 = 1 := by
  let ops : List Op := [.add 10, .add 20, .add 30, .del 20]
  let a : Arrayset defaultArrSz := (init defaultArrSz).applyOps ops
  have hgood : a.GoodStateAll := applyOps_goodStateAll (n := defaultArrSz) (by decide) ops
  have hset : a.toFinset = {10, 30} := by
    rw [applyOps_toFinset (n := defaultArrSz) (by decide) ops]
    decide
  have hlen : a.len = 2 := by
    rw [← toFinset_card_eq_len hgood, hset]
    decide
  have hfree : a.lenFree = 254 := by
    have hsum := hgood.len_add_lenFree
    have hcap : defaultArrSz = 256 := defaultArrSz_eq
    omega
  refine ⟨a, hgood, hlen, hfree, hset, ?_, ?_, ?_⟩
  · rw [isElementNat_eq_one_iff, isElement_eq_true_iff, hset]; decide
  · rw [isElementNat_eq_zero_iff, isElement_eq_false_iff, hset]; decide
  · rw [isElementNat_eq_one_iff, isElement_eq_true_iff, hset]; decide

/-- Sharpness of the `a.len < n` hypothesis in `add_isElementNat_eq_one` (`aset_add-works--thm`):
on a full `GoodStateAll` `Arrayset 2` containing `{10, 20}`, inserting fresh value `30` leaves the
set unchanged and `isElementNat 30 = 0 ≠ 1`. -/
theorem add_works_sharpness_full :
    ∃ (a : Arrayset 2),
      a.GoodState 30 ∧
      a.len = 2 ∧
      (a.add 30).isElementNat 30 = 0 := by
  let a : Arrayset 2 := ((init 2).add 10).add 20
  have hgood : a.GoodStateAll :=
    add_goodStateAll (add_goodStateAll (init_goodStateAll (by omega)) 10) 20
  refine ⟨a, hgood.goodState 30, by decide, by decide⟩

end Arrayset

end Papers.arxiv_2205_11709
