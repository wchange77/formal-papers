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
public import Papers.arxiv_2205_11709.ChainLemmas
public import Papers.arxiv_2205_11709.Defs

/-!
# Functional Correctness of `aset_init` and `aset_add`

Formalizes the correctness and invariant-preservation theorems for `aset_init` and `aset_add` from
Sections 5.1–5.3 of David
Hardin, *Hardware/Software Co-Assurance using the Rust Programming Language and ACL2*
(`arXiv:2205.11709v1`, EPTCS 359, 2022), including the paper's headline theorem
`aset_add-works--thm` (Section 5.3, lines 832–837) and full set-semantics and invariant
preservation for `aset_init` and `aset_add`.

## Main declarations

- `Arrayset.init_isWellFormed`, `Arrayset.init_goodStateAll`, `Arrayset.init_goodState`:
  `aset_init` establishes `IsWellFormed` and, for every positive capacity `n > 0`, `GoodStateAll`
  (and hence `GoodState`), with empty set `toFinset = ∅`, `len = 0`, and `lenFree = n`.
- `Arrayset.add_isElementNat_eq_one`, `Arrayset.add_isElementNat_eq_one_defaultArrSz`:
  direct formalization of `aset_add-works--thm` (Section 5.3, lines 832–837) for arbitrary
  capacity `n` and specialized to `defaultArrSz = 256`: under `GoodState val a` and `a.len < n`,
  `(a.add val).isElementNat val = 1`.
- `Arrayset.add_isElement_eq_true`: boolean version of `aset_add-works--thm`.
- `Arrayset.add_isWellFormed_and_len_sum`, `Arrayset.add_goodStateAll`, `Arrayset.add_goodState`,
  `Arrayset.add_goodState_self`: `aset_add` preserves `IsWellFormed`, `FreeHeadUsedHeadRel`,
  `NoDupsAll`, `NoDups`, `GoodState`, and `len + lenFree = n`.
- `Arrayset.add_toFinset_of_len_lt`: when `a.len < n`, `(a.add val).toFinset = insert val
  a.toFinset`.
- `Arrayset.add_eq_self_of_len_eq`: when the Arrayset is full (`a.len = n`), `a.add val = a`.
- `Arrayset.add_eq_self_of_mem`: when `val ∈ a.toFinset`, `a.add val = a`.
- `Arrayset.add_len_and_lenFree_of_not_mem`: adding a fresh element when `a.len < n` increases
  `len` by `1` and decreases `lenFree` by `1`.
- `Arrayset.add_isElement_eq_true_iff_of_len_lt`: complete membership characterization
  `(a.add val).isElement x = true ↔ x = val ∨ a.isElement x = true`.

## Source correspondence

- `hardin-rar.tex`:
  - Section 5.1 (, lines 605–615, 657–695): `init_isWellFormed`,
    `init_goodStateAll`, `init_goodState`, `add_isWellFormed_and_len_sum`, `add_goodStateAll`,
    `add_goodState`, `add_goodState_self`, `add_toFinset_of_len_lt`,
    `add_isElement_eq_true_iff_of_len_lt`, `add_eq_self_of_len_eq`, `add_eq_self_of_mem`,
    `add_len_and_lenFree_of_not_mem`.
  - Section 5.3 (, lines 832–837, `aset_add-works--thm`):
    `add_isElementNat_eq_one`, `add_isElementNat_eq_one_defaultArrSz`, `add_isElement_eq_true`.

## Formalization notes

None. See `Papers/arxiv_2205_11709/README.md`.
-/

public section

namespace Papers.arxiv_2205_11709

namespace Arrayset

variable {n : ℕ}

/-! ### Correctness of `aset_init` -/

private lemma chain_init_aux :
    ∀ (k s : ℕ) (hs : s + k = n),
      chain (fun i : Fin n => i.val + 1) k s =
        (List.finRange k).map (fun j => ⟨s + j.val, by omega⟩) := by
  intro k
  induction k with
  | zero =>
    intro s _
    simp
  | succ k ih =>
    intro s hs
    have hlt : s < n := by omega
    rw [chain_succ_of_lt _ _ _ hlt, List.finRange_succ, List.map_cons, List.map_map]
    congr 1
    rw [ih (s + 1) (by omega)]
    apply List.map_congr_left
    intro j _
    ext
    dsimp only [Function.comp_apply, Fin.val_succ]
    omega

private lemma chainTerminates_init_aux :
    ∀ (k s : ℕ), s + k = n →
      chainTerminates (fun i : Fin n => i.val + 1) k s := by
  intro k
  induction k with
  | zero =>
    intro s hs
    rw [chainTerminates_zero_iff]
    omega
  | succ k ih =>
    intro s hs
    have hlt : s < n := by omega
    rw [chainTerminates_succ_of_lt _ _ _ hlt]
    exact ih (s + 1) (by omega)

@[simp, grind =]
lemma init_usedIndices (n : ℕ) : (init n).usedIndices = [] :=
  usedIndices_eq_nil_of_ge (le_refl n)

@[simp, grind =]
lemma init_usedVals (n : ℕ) : (init n).usedVals = [] := by
  simp [usedVals_def]

@[simp, grind =]
lemma init_toFinset (n : ℕ) : (init n).toFinset = ∅ := by
  simp [toFinset_def]

@[simp, grind =]
lemma init_len (n : ℕ) : (init n).len = 0 := by
  simp [len_def]

lemma init_freeIndices (n : ℕ) : (init n).freeIndices = List.finRange n := by
  rw [freeIndices_def, init_freeHead]
  have hanext : (init n).anext = fun i : Fin n => i.val + 1 := rfl
  rw [hanext]
  have h := chain_init_aux (n := n) n 0 (by omega)
  simpa using h

@[simp, grind =]
lemma init_lenFree (n : ℕ) : (init n).lenFree = n := by
  simp [lenFree_def, init_freeIndices]

@[simp, grind =]
lemma init_isElement (n : ℕ) (val : ℤ) : (init n).isElement val = false := by
  simp [isElement_eq_false_iff]

@[simp, grind =]
lemma init_isElementNat (n : ℕ) (val : ℤ) : (init n).isElementNat val = 0 := by
  simp [isElementNat_eq_zero_iff]

/-- `aset_init` produces a well-formed `Arrayset n` for any capacity `n`. -/
theorem init_isWellFormed (n : ℕ) : (init n).IsWellFormed where
  freeHead_le := Nat.zero_le n
  usedHead_le := le_refl n
  anext_le := fun i => Nat.succ_le_of_lt i.isLt
  used_terminates := chainTerminates_of_ge _ n n (le_refl n)
  free_terminates := chainTerminates_init_aux (n := n) n 0 (by omega)
  used_nodup := by simp
  free_nodup := by
    rw [init_freeIndices]
    exact List.nodup_finRange n
  disjoint_lists := by simp

/-- `aset_init` establishes the full `GoodStateAll` invariant for every positive capacity `n > 0`.
(When `n = 0`, `freeHead = 0 = n = usedHead`, so `FreeHeadUsedHeadRel` requires `0 < n`.) -/
theorem init_goodStateAll {n : ℕ} (hn : 0 < n) : (init n).GoodStateAll where
  wf := init_isWellFormed n
  heads_ne := by
    rw [freeHeadUsedHeadRel_iff, init_freeHead, init_usedHead]
    omega
  no_dups_all := by
    rw [noDupsAll_iff, init_usedVals]
    exact List.nodup_nil
  len_add_lenFree := by simp

/-- `aset_init` establishes `GoodState val` for every `val : ℤ` and positive capacity `n > 0`. -/
theorem init_goodState {n : ℕ} (hn : 0 < n) (val : ℤ) : (init n).GoodState val :=
  (init_goodStateAll hn).goodState val

/-! ### Helper Lemmas on `add` -/

/-- When `a.len = n` and `a.len + a.lenFree = n`, the free list is empty, so `n ≤ a.freeHead`
and `a.add val = a`. -/
theorem add_eq_self_of_len_eq {a : Arrayset n} (hsum : a.len + a.lenFree = n)
    (hfull : a.len = n) (val : ℤ) :
    a.add val = a := by
  have hge : n ≤ a.freeHead := by
    by_contra hlt
    have hlt' : a.freeHead < n := not_le.mp hlt
    have hne : a.freeIndices ≠ [] := by
      cases n with
      | zero => omega
      | succ m =>
        rw [freeIndices_def, chain_succ_of_lt _ _ _ hlt']
        exact List.cons_ne_nil _ _
    have hpos : 0 < a.lenFree := List.length_pos_iff.mpr hne
    omega
  rw [add_def]
  have hnot : ¬ a.freeHead < n := not_lt.mpr hge
  simp [hnot]

/-- If `val ∈ a.toFinset`, then `a.usedHead < n` (since `usedIndices` is nonempty). -/
lemma usedHead_lt_of_mem_toFinset {a : Arrayset n} {val : ℤ} (hmem : val ∈ a.toFinset) :
    a.usedHead < n := by
  by_contra hge
  have hnil : a.usedIndices = [] := usedIndices_eq_nil_of_ge (not_lt.mp hge)
  rw [mem_toFinset_iff, usedVals_def, hnil] at hmem
  simp at hmem

/-- When `val ∈ a.toFinset`, `a.add val` returns `a` unchanged. -/
theorem add_eq_self_of_mem {a : Arrayset n} {val : ℤ} (hmem : val ∈ a.toFinset) :
    a.add val = a := by
  have hu : a.usedHead < n := usedHead_lt_of_mem_toFinset hmem
  have hel : a.isElement val = true := (isElement_eq_true_iff val a).mpr hmem
  rw [add_def]
  simp [hu, hel]

/-- In the insertion branch (`a.freeHead < n` and `val ∉ a.toFinset`), describe the resulting
`usedIndices` and `freeIndices` explicitly. -/
private lemma add_insert_lists {a : Arrayset n} (hwf : a.IsWellFormed)
    (hsum : a.len + a.lenFree = n) (hfree : a.freeHead < n) (val : ℤ)
    (hnot : val ∉ a.toFinset) :
    let i : Fin n := ⟨a.freeHead, hfree⟩
    (a.add val).usedIndices = i :: a.usedIndices ∧
    a.freeIndices = i :: (a.add val).freeIndices ∧
    chainTerminates (a.add val).anext n (a.add val).usedHead ∧
    chainTerminates (a.add val).anext n (a.add val).freeHead := by
  intro i
  have hcond : ¬ (a.usedHead < n && a.isElement val) := by
    have hf : a.isElement val = false := (isElement_eq_false_iff val a).mpr hnot
    simp [hf]
  have hadd : a.add val =
      { anext := Function.update a.anext i a.usedHead
        avals := Function.update a.avals i val
        freeHead := a.anext i
        usedHead := a.freeHead } := by
    rw [add_def]
    simp [hfree, hcond, i]
  have hn_pos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) hfree
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn_pos)
  -- Decompose `a.freeIndices` at head `i`
  have hfree_cons : a.freeIndices = i :: chain a.anext m (a.anext i) := by
    rw [freeIndices_def, chain_succ_of_lt _ _ _ hfree]
  have hfree_term_m : chainTerminates a.anext m (a.anext i) := by
    have ht := hwf.free_terminates
    rwa [chainTerminates_succ_of_lt _ _ _ hfree] at ht
  -- `i` is not in the tail of `freeIndices` (by `free_nodup`) or `usedIndices` (by disjointness)
  have hi_not_tail : i ∉ chain a.anext m (a.anext i) := by
    have hnd := hwf.free_nodup
    rw [hfree_cons, List.nodup_cons] at hnd
    exact hnd.1
  have hi_mem_free : i ∈ a.freeIndices := by
    rw [hfree_cons]
    exact List.mem_cons_self
  have hi_not_used : i ∉ a.usedIndices := fun hu => hwf.disjoint_lists hu hi_mem_free
  -- Since `a.lenFree ≥ 1`, we have `a.len ≤ m`, so `usedIndices` terminates in `m` steps
  have hlenFree_pos : 1 ≤ a.lenFree := by
    rw [lenFree_def, hfree_cons, List.length_cons]
    omega
  have hlen_le_m : a.len ≤ m := by omega
  have hused_term_m : chainTerminates a.anext m a.usedHead :=
    chainTerminates_of_length_le hwf.used_terminates
      (by simpa [len_def, usedIndices_def] using hlen_le_m)
  have hused_eq_m : chain a.anext m a.usedHead = a.usedIndices :=
    (chain_eq_of_chainTerminates hused_term_m (Nat.le_succ m)).symm
  have hi_not_used_m : i ∉ chain a.anext m a.usedHead := by
    rwa [hused_eq_m]
  -- Compute `(a.add val).usedIndices`
  have hnew_used : (a.add val).usedIndices = i :: a.usedIndices := by
    rw [usedIndices_def, hadd]
    dsimp only
    rw [chain_succ_of_lt _ _ _ hfree, Function.update_self]
    rw [chain_update_of_not_mem hi_not_used_m, hused_eq_m]
  have hnew_used_term : chainTerminates (a.add val).anext (m + 1) (a.add val).usedHead := by
    rw [hadd]
    dsimp only
    rw [chainTerminates_succ_of_lt _ _ _ hfree, Function.update_self]
    exact (chainTerminates_update_of_not_mem hi_not_used_m).mpr hused_term_m
  -- Compute `(a.add val).freeIndices`
  have hfree_tail_eq : chain a.anext (m + 1) (a.anext i) = chain a.anext m (a.anext i) :=
    chain_eq_of_chainTerminates hfree_term_m (Nat.le_succ m)
  have hi_not_tail_succ : i ∉ chain a.anext (m + 1) (a.anext i) := by
    rwa [hfree_tail_eq]
  have hnew_free : (a.add val).freeIndices = chain a.anext m (a.anext i) := by
    rw [freeIndices_def, hadd]
    dsimp only
    rw [chain_update_of_not_mem hi_not_tail_succ, hfree_tail_eq]
  have hnew_free_term : chainTerminates (a.add val).anext (m + 1) (a.add val).freeHead := by
    rw [hadd]
    dsimp only
    rw [chainTerminates_update_of_not_mem hi_not_tail_succ]
    exact chainTerminates_mono hfree_term_m (Nat.le_succ m)
  refine ⟨hnew_used, ?_, hnew_used_term, hnew_free_term⟩
  rw [hfree_cons, hnew_free]

/-- Exact characterization of `(a.add val).usedVals` in the insertion branch. -/
private lemma add_insert_usedVals {a : Arrayset n} (hwf : a.IsWellFormed)
    (hsum : a.len + a.lenFree = n) (hfree : a.freeHead < n) (val : ℤ)
    (hnot : val ∉ a.toFinset) :
    (a.add val).usedVals = val :: a.usedVals := by
  have hlists := add_insert_lists hwf hsum hfree val hnot
  set i : Fin n := ⟨a.freeHead, hfree⟩
  have hcond : ¬ (a.usedHead < n && a.isElement val) := by
    have hf : a.isElement val = false := (isElement_eq_false_iff val a).mpr hnot
    simp [hf]
  have havals : (a.add val).avals = Function.update a.avals i val := by
    rw [add_def]
    simp [hfree, hcond, i]
  have hi_mem_free : i ∈ a.freeIndices := by
    rw [hlists.2.1]
    exact List.mem_cons_self
  have hi_not_used : i ∉ a.usedIndices := fun hu => hwf.disjoint_lists hu hi_mem_free
  rw [usedVals_def, hlists.1, List.map_cons, havals, Function.update_self, usedVals_def]
  congr 1
  apply List.map_congr_left
  intro j hj
  have hne : j ≠ i := fun heq => hi_not_used (heq ▸ hj)
  exact Function.update_of_ne hne _ _

/-! ### Main Correctness Theorems for `aset_add` -/

/-- Functional correctness of `aset_add` (`aset_add-works--thm`): given a good Arrayset state
`GoodState val a` with available space `a.len < n`, after `a.add val`, the integer-valued
membership query `(a.add val).isElementNat val` returns `1`. -/
theorem add_isElementNat_eq_one {a : Arrayset n} {val : ℤ}
    (hgood : a.GoodState val) (hlt : a.len < n) :
    (a.add val).isElementNat val = 1 := by
  rw [isElementNat_eq_one_iff, isElement_eq_true_iff]
  by_cases hmem : val ∈ a.toFinset
  · rwa [add_eq_self_of_mem hmem]
  · have hfree : a.freeHead < n := freeHead_lt_of_len_lt hgood.len_add_lenFree hlt
    have hvals := add_insert_usedVals hgood.wf hgood.len_add_lenFree hfree val hmem
    rw [mem_toFinset_iff, hvals]
    exact List.mem_cons_self

/-- Specialization of `aset_add-works--thm` (Section 5.3, lines 832–837) to the default array
capacity `ARR_SZ = 256` (`defaultArrSz`). -/
theorem add_isElementNat_eq_one_defaultArrSz {a : Arrayset defaultArrSz} {val : ℤ}
    (hgood : a.GoodState val) (hlt : a.len < defaultArrSz) :
    (a.add val).isElementNat val = 1 :=
  add_isElementNat_eq_one hgood hlt

/-- Boolean form of `aset_add` functional correctness (`aset_add-works--thm`). -/
theorem add_isElement_eq_true {a : Arrayset n} {val : ℤ}
    (hgood : a.GoodState val) (hlt : a.len < n) :
    (a.add val).isElement val = true :=
  (isElementNat_eq_one_iff val (a.add val)).mp (add_isElementNat_eq_one hgood hlt)

/-- Set-abstraction correctness for `aset_add`: when `a.len < n`, inserting `val` updates the
represented finite set to `insert val a.toFinset`. -/
theorem add_toFinset_of_len_lt {a : Arrayset n} {val : ℤ}
    (hgood : a.GoodState val) (hlt : a.len < n) :
    (a.add val).toFinset = insert val a.toFinset := by
  by_cases hmem : val ∈ a.toFinset
  · rw [add_eq_self_of_mem hmem, Finset.insert_eq_of_mem hmem]
  · have hfree : a.freeHead < n := freeHead_lt_of_len_lt hgood.len_add_lenFree hlt
    have hvals := add_insert_usedVals hgood.wf hgood.len_add_lenFree hfree val hmem
    ext x
    simp [mem_toFinset_iff, hvals]

/-- Exact membership characterization after `aset_add` when `a.len < n`. -/
theorem add_isElement_eq_true_iff_of_len_lt {a : Arrayset n} {val : ℤ}
    (hgood : a.GoodState val) (hlt : a.len < n) (x : ℤ) :
    (a.add val).isElement x = true ↔ x = val ∨ a.isElement x = true := by
  simp [isElement_eq_true_iff, add_toFinset_of_len_lt hgood hlt]

/-- `aset_add` preserves `IsWellFormed` and `len + lenFree = n` for any well-formed state with
`len + lenFree = n`. -/
theorem add_isWellFormed_and_len_sum {a : Arrayset n} (hwf : a.IsWellFormed)
    (hsum : a.len + a.lenFree = n) (val : ℤ) :
    (a.add val).IsWellFormed ∧ (a.add val).len + (a.add val).lenFree = n := by
  by_cases hfull : a.freeHead < n
  · by_cases hmem : val ∈ a.toFinset
    · rw [add_eq_self_of_mem hmem]
      exact ⟨hwf, hsum⟩
    · have hlists := add_insert_lists hwf hsum hfull val hmem
      set i : Fin n := ⟨a.freeHead, hfull⟩
      have hcond : ¬ (a.usedHead < n && a.isElement val) := by
        have hf : a.isElement val = false := (isElement_eq_false_iff val a).mpr hmem
        simp [hf]
      have hadd : a.add val =
          { anext := Function.update a.anext i a.usedHead
            avals := Function.update a.avals i val
            freeHead := a.anext i
            usedHead := a.freeHead } := by
        rw [add_def]
        simp [hfull, hcond, i]
      have hfree_nd : i ∉ (a.add val).freeIndices ∧ (a.add val).freeIndices.Nodup := by
        have hnd := hwf.free_nodup
        rw [hlists.2.1, List.nodup_cons] at hnd
        exact hnd
      have hi_mem_free : i ∈ a.freeIndices := by
        rw [hlists.2.1]
        exact List.mem_cons_self
      have hi_not_used : i ∉ a.usedIndices := fun hu => hwf.disjoint_lists hu hi_mem_free
      have hwf' : (a.add val).IsWellFormed :=
        { freeHead_le := by rw [hadd]; exact hwf.anext_le i
          usedHead_le := by rw [hadd]; exact Nat.le_of_lt hfull
          anext_le := by
            intro j
            rw [hadd]
            dsimp only
            by_cases hj : j = i
            · subst hj; simpa using hwf.usedHead_le
            · simpa [Function.update_of_ne hj] using hwf.anext_le j
          used_terminates := hlists.2.2.1
          free_terminates := hlists.2.2.2
          used_nodup := by
            rw [hlists.1, List.nodup_cons]
            exact ⟨hi_not_used, hwf.used_nodup⟩
          free_nodup := hfree_nd.2
          disjoint_lists := by
            rw [hlists.1]
            intro j hj_u hj_f
            rw [List.mem_cons] at hj_u
            rcases hj_u with rfl | hj_u
            · exact hfree_nd.1 hj_f
            · exact hwf.disjoint_lists hj_u
                (by rw [hlists.2.1]; exact List.mem_cons_of_mem _ hj_f) }
      have hsum' : (a.add val).len + (a.add val).lenFree = n := by
        have hlen1 : (a.add val).len = a.len + 1 := by
          simp [len_def, hlists.1]
        have hlen2 : a.lenFree = (a.add val).lenFree + 1 := by
          simp [lenFree_def, hlists.2.1]
        omega
      exact ⟨hwf', hsum'⟩
  · have hadd : a.add val = a := by
      rw [add_def]
      simp [hfull]
    rw [hadd]
    exact ⟨hwf, hsum⟩

/-- `aset_add` preserves `GoodStateAll` (well-formedness, `freeHead ≠ usedHead`, no duplicate
values, and `len + lenFree = n`). -/
theorem add_goodStateAll {a : Arrayset n} (hgood : a.GoodStateAll) (val : ℤ) :
    (a.add val).GoodStateAll := by
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    have hfh : a.freeHead = 0 := Nat.eq_zero_of_le_zero hgood.wf.freeHead_le
    have huh : a.usedHead = 0 := Nat.eq_zero_of_le_zero hgood.wf.usedHead_le
    exact (freeHeadUsedHeadRel_iff a).mp hgood.heads_ne (hfh.trans huh.symm)
  obtain ⟨hwf', hsum'⟩ := add_isWellFormed_and_len_sum hgood.wf hgood.len_add_lenFree val
  have hheads' : (a.add val).FreeHeadUsedHeadRel :=
    freeHeadUsedHeadRel_of_wf hn_pos hwf' hsum'
  have hnodup' : (a.add val).NoDupsAll := by
    by_cases hfull : a.freeHead < n
    · by_cases hmem : val ∈ a.toFinset
      · rw [add_eq_self_of_mem hmem]
        exact hgood.no_dups_all
      · rw [noDupsAll_iff, add_insert_usedVals hgood.wf hgood.len_add_lenFree hfull val hmem,
          List.nodup_cons]
        exact ⟨by rwa [← mem_toFinset_iff], (noDupsAll_iff a).mp hgood.no_dups_all⟩
    · have hadd : a.add val = a := by
        rw [add_def]
        simp [hfull]
      rw [hadd]
      exact hgood.no_dups_all
  exact ⟨hwf', hheads', hnodup', hsum'⟩

/-- `aset_add` preserves `GoodState val` (`good-statep val aset`) for any `Arrayset n`. -/
theorem add_goodState_self {a : Arrayset n} {val : ℤ} (hgood : a.GoodState val) :
    (a.add val).GoodState val := by
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    have hfh : a.freeHead = 0 := Nat.eq_zero_of_le_zero hgood.wf.freeHead_le
    have huh : a.usedHead = 0 := Nat.eq_zero_of_le_zero hgood.wf.usedHead_le
    exact (freeHeadUsedHeadRel_iff a).mp hgood.heads_ne (hfh.trans huh.symm)
  obtain ⟨hwf', hsum'⟩ := add_isWellFormed_and_len_sum hgood.wf hgood.len_add_lenFree val
  have hheads' : (a.add val).FreeHeadUsedHeadRel :=
    freeHeadUsedHeadRel_of_wf hn_pos hwf' hsum'
  have hnodup' : (a.add val).NoDups val := by
    by_cases hfull : a.freeHead < n
    · by_cases hmem : val ∈ a.toFinset
      · rw [add_eq_self_of_mem hmem]
        exact hgood.no_dups
      · rw [noDups_iff, add_insert_usedVals hgood.wf hgood.len_add_lenFree hfull val hmem,
          List.count_cons, beq_self_eq_true]
        simp only [↓reduceIte]
        have hcnt0 : a.usedVals.count val = 0 :=
          List.count_eq_zero.mpr (fun hm => hmem ((mem_toFinset_iff val a).mpr hm))
        omega
    · have hadd : a.add val = a := by
        rw [add_def]
        simp [hfull]
      rw [hadd]
      exact hgood.no_dups
  exact ⟨hwf', hheads', hnodup', hsum'⟩

/-- `aset_add` preserves `GoodState val` (and in fact `GoodState x` for every `x : ℤ` when
starting from `GoodStateAll`). -/
theorem add_goodState {a : Arrayset n} (hgood : a.GoodStateAll) (val x : ℤ) :
    (a.add val).GoodState x :=
  (add_goodStateAll hgood val).goodState x

/-- Adding an element not already present when `a.len < n` increases `len` by `1` and decreases
`lenFree` by `1`. -/
theorem add_len_and_lenFree_of_not_mem {a : Arrayset n} {val : ℤ}
    (hgood : a.GoodState val) (hlt : a.len < n) (hnot : val ∉ a.toFinset) :
    (a.add val).len = a.len + 1 ∧ (a.add val).lenFree + 1 = a.lenFree := by
  have hfree : a.freeHead < n := freeHead_lt_of_len_lt hgood.len_add_lenFree hlt
  have hlists := add_insert_lists hgood.wf hgood.len_add_lenFree hfree val hnot
  constructor
  · simp [len_def, hlists.1]
  · simp [lenFree_def, hlists.2.1]

end Arrayset

end Papers.arxiv_2205_11709
