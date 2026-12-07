module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Songpeng Liu, "Linked Array Tree: A
   Constant-Time Search Structure for Big Data", arXiv:2504.00828,
   https://arxiv.org/abs/2504.00828. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_00828.Delete
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.Lattice.Nat

import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Linked Array Tree: Worst-Case Time Complexity (Section 3)

This module formalizes Section 3 ("Time Complexity Analysis") of Songpeng Liu,
*"Linked Array Tree: A Constant-Time Search Structure for Big Data"* (`arXiv:2504.00828`,
`main.tex:227-272`).

## Main definitions

- `worstSearchSteps`: `sSup` of `searchSteps` over all well-formed LATs of radix `r`, height `h`,
  and keys `< maxSize r h`.
- `worstInsertSteps`: `sSup` of `insertSteps` over all well-formed LATs of radix `r`, height `h`,
  and keys `< maxSize r h`.
- `worstDeleteSteps`: `sSup` of `deleteSteps` over all well-formed LATs of radix `r`, height `h`,
  and keys `< maxSize r h`.
- `singleZeroTree`, `twoExtremeTree`: canonical well-formed witness trees realizing the exact
  best-case and worst-case step counts of Figure 5 (`main.tex:237-272`).

## Main results

- `worstSearchSteps_eq`: for `2 ≤ r` and `1 ≤ h`, `worstSearchSteps r h = h`.
- `worstInsertSteps_eq`: for `2 ≤ r` and `2 ≤ h`, `worstInsertSteps r h = h + (2 * h - 3) * r`.
- `worstDeleteSteps_eq_sharp`: for `2 ≤ r` and `3 ≤ h`,
  `worstDeleteSteps r h = 3 * h * r - 4 * r + h + 1`.
- `worstDeleteSteps_le_paper_bound`: for `2 ≤ r` and `1 ≤ h`,
  `worstDeleteSteps r h ≤ 3 * h * r - 2 * r + h + 1`.
- `theorem_3_1_search_time_complexity`: **Theorem 3.1** (`T_s = O(log_r(m))`, `main.tex:230-235`).
- `theorem_3_2_insertion_time_complexity`: **Theorem 3.2** (`T_i = O(log_r(m))`,
  `main.tex:243-258`).
- `theorem_3_3_deletion_time_complexity`: **Theorem 3.3** (`T_d = O(log_r(m))`,
  `main.tex:262-272`).
- `theorem_3_1_search_constant_in_size`, `theorem_3_2_insertion_constant_in_size`,
  `theorem_3_3_deletion_constant_in_size`: `O(1)` time complexity in stored element count `N` for
  fixed `r, h`.
- `deletion_sum_eq_sharp`, `deletion_sum_ne_paper_rhs`, `deletion_sharp_le_paper_bound`: exact
  algebraic verification of the intermediate deletion sum at `main.tex:268`.
- `figure_1_example_witness`: unconditional non-degenerate witness on a height-4, radix-4 LAT
  (`maxSize = 256`, keys `0` and `254`).

## References

- Songpeng Liu, *"Linked Array Tree: A Constant-Time Search Structure for Big Data"*,
  `arXiv:2504.00828`, 2025, Section 3 (`main.tex:227-272`).
-/

namespace Papers.arxiv_2504_00828

public section

universe u

/-! ### Worst-Case Operation Step Counts via `sSup` -/

/-- Worst-case search iteration count `I_s` over all well-formed LATs of radix `r`, height `h`
(for `h ≥ 1`, so depth index `h - 1`), and keys `k < maxSize r h`. -/
noncomputable def worstSearchSteps (r h : ℕ) : ℕ :=
  sSup {s | ∃ (t : LinkedArrayTree r (h - 1) Unit) (k : ℕ),
    t.WellFormed ∧ k < maxSize r h ∧ t.searchSteps k = s}

/-- Worst-case insertion iteration count `I_i` over all well-formed LATs of radix `r`, height `h`,
and keys `k < maxSize r h`. -/
noncomputable def worstInsertSteps (r h : ℕ) : ℕ :=
  sSup {s | ∃ (t : LinkedArrayTree r (h - 1) Unit) (k : ℕ),
    t.WellFormed ∧ k < maxSize r h ∧ t.insertSteps k () = s}

/-- Worst-case deletion iteration count `I_d` over all well-formed LATs of radix `r`, height `h`,
and keys `k < maxSize r h`. -/
noncomputable def worstDeleteSteps (r h : ℕ) : ℕ :=
  sSup {s | ∃ (t : LinkedArrayTree r (h - 1) Unit) (k : ℕ),
    t.WellFormed ∧ k < maxSize r h ∧ t.deleteSteps k = s}

/-! ### Universal Step-Count Dominance for Arbitrary Value Types `α` -/

/-- Every well-formed LAT with arbitrary value type `α : Type u` has search step count bounded by
`worstSearchSteps r t.height`. -/
theorem LinkedArrayTree.searchSteps_le_worstSearchSteps {r d : ℕ} {α : Type u}
    {t : LinkedArrayTree r d α} (ht : t.WellFormed) {k : ℕ} (hk : k < maxSize r t.height) :
    t.searchSteps k ≤ worstSearchSteps r t.height := by
  have ht_unit : (t.map (fun _ : α ↦ ())).WellFormed := LinkedArrayTree.wellFormed_map _ ht
  have hsteps_eq : (t.map (fun _ : α ↦ ())).searchSteps k = t.searchSteps k :=
    LinkedArrayTree.searchSteps_map _ t k
  rw [LinkedArrayTree.height_eq] at hk ⊢
  unfold worstSearchSteps
  have hbdd : BddAbove {s | ∃ (u : LinkedArrayTree r ((d + 1) - 1) Unit) (j : ℕ),
      u.WellFormed ∧ j < maxSize r (d + 1) ∧ u.searchSteps j = s} := by
    refine ⟨d + 1, ?_⟩
    rintro s ⟨u, j, _, _, rfl⟩
    have hle := LinkedArrayTree.searchSteps_le_height u j
    rw [LinkedArrayTree.height_eq] at hle
    omega
  exact le_csSup hbdd ⟨t.map (fun _ : α ↦ ()), k, ht_unit, hk, hsteps_eq⟩

/-- Every well-formed LAT with arbitrary value type `α : Type u` (`2 ≤ r`) has insertion step
count bounded by `worstInsertSteps r t.height`. -/
theorem LinkedArrayTree.insertSteps_le_worstInsertSteps {r d : ℕ} (hr : 2 ≤ r) {α : Type u}
    {t : LinkedArrayTree r d α} (ht : t.WellFormed) {k : ℕ} (hk : k < maxSize r t.height)
    (v : α) :
    t.insertSteps k v ≤ worstInsertSteps r t.height := by
  have ht_unit : (t.map (fun _ : α ↦ ())).WellFormed := LinkedArrayTree.wellFormed_map _ ht
  have hsteps_eq : (t.map (fun _ : α ↦ ())).insertSteps k () = t.insertSteps k v :=
    LinkedArrayTree.insertSteps_map (fun _ : α ↦ ()) t k v
  rw [LinkedArrayTree.height_eq] at hk ⊢
  unfold worstInsertSteps
  have hbdd : BddAbove {s | ∃ (u : LinkedArrayTree r ((d + 1) - 1) Unit) (j : ℕ),
      u.WellFormed ∧ j < maxSize r (d + 1) ∧ u.insertSteps j () = s} := by
    refine ⟨(2 * r + 1) * (d + 1), ?_⟩
    rintro s ⟨u, j, hu, hj, rfl⟩
    have hle := LinkedArrayTree.insertSteps_le_linear hr hu
      (by simpa [LinkedArrayTree.height_eq] using hj) ()
    simpa [LinkedArrayTree.height_eq] using hle
  exact le_csSup hbdd ⟨t.map (fun _ : α ↦ ()), k, ht_unit, hk, hsteps_eq⟩

/-- Every well-formed LAT with arbitrary value type `α : Type u` (`2 ≤ r`) has deletion step count
bounded by `worstDeleteSteps r t.height`. -/
theorem LinkedArrayTree.deleteSteps_le_worstDeleteSteps {r d : ℕ} (hr : 2 ≤ r) {α : Type u}
    {t : LinkedArrayTree r d α} (ht : t.WellFormed) {k : ℕ} (hk : k < maxSize r t.height) :
    t.deleteSteps k ≤ worstDeleteSteps r t.height := by
  have ht_unit : (t.map (fun _ : α ↦ ())).WellFormed := LinkedArrayTree.wellFormed_map _ ht
  have hsteps_eq : (t.map (fun _ : α ↦ ())).deleteSteps k = t.deleteSteps k :=
    LinkedArrayTree.deleteSteps_map (fun _ : α ↦ ()) t k
  rw [LinkedArrayTree.height_eq] at hk ⊢
  unfold worstDeleteSteps
  have hbdd : BddAbove {s | ∃ (u : LinkedArrayTree r ((d + 1) - 1) Unit) (j : ℕ),
      u.WellFormed ∧ j < maxSize r (d + 1) ∧ u.deleteSteps j = s} := by
    refine ⟨(3 * r + 1) * (d + 1), ?_⟩
    rintro s ⟨u, j, hu, hj, rfl⟩
    have hle := LinkedArrayTree.deleteSteps_le_linear hr hu
      (by simpa [LinkedArrayTree.height_eq] using hj)
    simpa [LinkedArrayTree.height_eq] using hle
  exact le_csSup hbdd ⟨t.map (fun _ : α ↦ ()), k, ht_unit, hk, hsteps_eq⟩

/-! ### Exact Tightness Witnesses (Figure 5, `main.tex:237-272`) -/

/-- Canonical single-element LAT storing only key `0`. -/
def singleZeroTree (r d : ℕ) : LinkedArrayTree r d Unit :=
  (LinkedArrayTree.empty r d Unit).insert 0 ()

/-- Canonical two-element LAT storing keys `0` and `r ^ (d' + 2) - 1`, achieving the exact
worst-case left-data-array search and deletion step counts (`main.tex:247-270`). -/
def twoExtremeTree (r d' : ℕ) : LinkedArrayTree r (d' + 1) Unit :=
  (singleZeroTree r (d' + 1)).insert (r ^ (d' + 2) - 1) ()

/-- `singleZeroTree r d` is well-formed for every `2 ≤ r` and `d : ℕ`. -/
theorem wellFormed_singleZeroTree {r : ℕ} (hr : 2 ≤ r) (d : ℕ) :
    (singleZeroTree r d).WellFormed := by
  have hk : 0 < maxSize r (LinkedArrayTree.empty r d Unit).height := by
    rw [LinkedArrayTree.height_eq, maxSize_eq_pow]
    exact Nat.pow_pos (by omega)
  exact LinkedArrayTree.wellFormed_insert hr (LinkedArrayTree.wellFormed_empty r d Unit) hk ()

/-- `twoExtremeTree r d'` is well-formed for every `2 ≤ r` and `d' : ℕ`. -/
theorem wellFormed_twoExtremeTree {r : ℕ} (hr : 2 ≤ r) (d' : ℕ) :
    (twoExtremeTree r d').WellFormed := by
  have hpos : 0 < r ^ (d' + 2) := Nat.pow_pos (by omega)
  have hk : r ^ (d' + 2) - 1 < maxSize r (singleZeroTree r (d' + 1)).height := by
    rw [LinkedArrayTree.height_eq, maxSize_eq_pow]
    change r ^ (d' + 2) - 1 < r ^ (d' + 2)
    omega
  exact LinkedArrayTree.wellFormed_insert hr (wellFormed_singleZeroTree hr (d' + 1)) hk ()

private theorem pow_sub_one_div_mod_aux {r : ℕ} (hr : 0 < r) (m : ℕ) :
    (r ^ (m + 1) - 1) / r ^ m = r - 1 ∧ (r ^ (m + 1) - 1) % r ^ m = r ^ m - 1 := by
  have hpow : 0 < r ^ m := Nat.pow_pos hr
  have h1 : r ^ (m + 1) = r ^ m * (r - 1) + r ^ m := by
    have hsub := Nat.sub_add_cancel hr
    calc r ^ (m + 1) = r ^ m * r := pow_succ r m
      _ = r ^ m * (r - 1 + 1) := by rw [hsub]
      _ = r ^ m * (r - 1) + r ^ m := by ring
  have heq : r ^ (m + 1) - 1 = r ^ m * (r - 1) + (r ^ m - 1) := by omega
  constructor
  · rw [heq, Nat.mul_add_div hpow, Nat.div_eq_of_lt (show r ^ m - 1 < r ^ m by omega), add_zero]
  · rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt (show r ^ m - 1 < r ^ m by omega)]

private theorem pow_sub_two_div_mod_aux {r : ℕ} (hr : 2 ≤ r) (m : ℕ) :
    (r ^ (m + 2) - 2) / r ^ (m + 1) = r - 1 ∧
      (r ^ (m + 2) - 2) % r ^ (m + 1) = r ^ (m + 1) - 2 := by
  have hr0 : 0 < r := by omega
  have hpow : 0 < r ^ (m + 1) := Nat.pow_pos hr0
  have hpow_ge : 2 ≤ r ^ (m + 1) := by
    have : r ^ 1 ≤ r ^ (m + 1) := Nat.pow_le_pow_right hr0 (by omega)
    rw [pow_one] at this
    omega
  have h1 : r ^ (m + 2) = r ^ (m + 1) * (r - 1) + r ^ (m + 1) := by
    have hsub := Nat.sub_add_cancel hr0
    calc r ^ (m + 2) = r ^ (m + 1) * r := pow_succ r (m + 1)
      _ = r ^ (m + 1) * (r - 1 + 1) := by rw [hsub]
      _ = r ^ (m + 1) * (r - 1) + r ^ (m + 1) := by ring
  have heq : r ^ (m + 2) - 2 = r ^ (m + 1) * (r - 1) + (r ^ (m + 1) - 2) := by omega
  constructor
  · rw [heq, Nat.mul_add_div hpow, Nat.div_eq_of_lt (show r ^ (m + 1) - 2 < r ^ (m + 1) by omega),
      add_zero]
  · rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt (show r ^ (m + 1) - 2 < r ^ (m + 1) by omega)]

private theorem pow_sub_one_div_r_aux {r : ℕ} (hr : 0 < r) (m : ℕ) :
    (r ^ (m + 1) - 1) / r = r ^ m - 1 := by
  have hpow : 0 < r ^ m := Nat.pow_pos hr
  have h1 : r ^ (m + 1) = r * (r ^ m - 1) + r := by
    have hsub := Nat.sub_add_cancel hpow
    calc r ^ (m + 1) = r * r ^ m := pow_succ' r m
      _ = r * (r ^ m - 1 + 1) := by rw [hsub]
      _ = r * (r ^ m - 1) + r := by ring
  have heq : r ^ (m + 1) - 1 = r * (r ^ m - 1) + (r - 1) := by omega
  rw [heq, Nat.mul_add_div hr, Nat.div_eq_of_lt (show r - 1 < r by omega), add_zero]

private def zNode (r : ℕ) : (d : ℕ) → LATNode r Unit d :=
  fun d ↦ ((LATNode.empty r Unit d).insertNode 0 ()).node

private def mNode (r : ℕ) : (d : ℕ) → LATNode r Unit d :=
  fun d ↦ ((LATNode.empty r Unit d).insertNode (r ^ (d + 1) - 1) ()).node

private theorem zNode_zero {r : ℕ} (hr : 0 < r) :
    zNode r 0 = .data (fun i ↦ if i = ⟨0, hr⟩ then some () else none) := by
  unfold zNode
  rw [LATNode.empty_zero, LATNode.insertNode_data]
  simp only [Nat.zero_mod, hr, ↓reduceDIte]
  rfl

private theorem zNode_succ {r : ℕ} (hr : 0 < r) (d : ℕ) :
    zNode r (d + 1) = .index (fun i ↦ if i = ⟨0, hr⟩ then .ptr (zNode r d) else .null) := by
  unfold zNode
  rw [LATNode.empty_succ, LATNode.insertNode_index]
  simp only [Nat.zero_div, Nat.zero_mod, hr, ↓reduceDIte, LATChild.elim_null]

private theorem mNode_zero {r : ℕ} (hr : 0 < r) :
    mNode r 0 =
      .data (fun i ↦ if i = ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ then some () else none) := by
  unfold mNode
  rw [LATNode.empty_zero, LATNode.insertNode_data]
  have hmod : (r ^ 1 - 1) % r = r - 1 := by
    rw [pow_one, Nat.mod_eq_of_lt (Nat.sub_lt hr Nat.one_pos)]
  simp only [hmod, Nat.sub_lt hr Nat.one_pos, ↓reduceDIte]

private theorem div_pow_mod_eq_aux {r d : ℕ} (hr : 0 < r) (k j : ℕ) (hj : j ≤ d) :
    (k / r ^ j) % r = ((k % r ^ (d + 1)) / r ^ j) % r := by
  have hpow_split : r ^ (d + 1) = r ^ j * r ^ (d + 1 - j) := by
    rw [← pow_add, Nat.add_sub_cancel' (by omega)]
  have hdm := Nat.div_add_mod k (r ^ (d + 1))
  have hposj : 0 < r ^ j := Nat.pow_pos hr
  have h1 : k / r ^ j = r ^ (d + 1 - j) * (k / r ^ (d + 1)) + (k % r ^ (d + 1)) / r ^ j := by
    calc k / r ^ j = (r ^ (d + 1) * (k / r ^ (d + 1)) + k % r ^ (d + 1)) / r ^ j := by rw [hdm]
      _ = (r ^ j * (r ^ (d + 1 - j) * (k / r ^ (d + 1))) + k % r ^ (d + 1)) / r ^ j := by
          rw [hpow_split, Nat.mul_assoc]
      _ = r ^ (d + 1 - j) * (k / r ^ (d + 1)) + (k % r ^ (d + 1)) / r ^ j :=
          Nat.mul_add_div hposj _ _
  rcases dvd_pow_self r (show d + 1 - j ≠ 0 by omega) with ⟨t, ht⟩
  rw [h1, ht, Nat.mul_assoc, Nat.mul_add_mod]

private theorem insertNode_mod_eq_aux {r d : ℕ} (hr : 0 < r) {α : Type u}
    (node : LATNode r α d) (k : ℕ) (v : α) :
    node.insertNode k v = node.insertNode (k % r ^ (d + 1)) v := by
  have aux : ∀ (m : ℕ) (n : LATNode r α m) (x y : ℕ),
      (∀ j ≤ m, (x / r ^ j) % r = (y / r ^ j) % r) → n.insertNode x v = n.insertNode y v := by
    intro m
    induction m with
    | zero =>
      intro n x y hxy
      cases n with
      | data sl =>
        have h0 := hxy 0 (Nat.le_refl 0)
        simp only [pow_zero, Nat.div_one] at h0
        rw [LATNode.insertNode_data, LATNode.insertNode_data]
        simp [h0]
    | succ m ih =>
      intro n x y hxy
      cases n with
      | index ch =>
        have htop := hxy (m + 1) (Nat.le_refl _)
        rw [LATNode.insertNode_index, LATNode.insertNode_index]
        simp only [htop]
        split
        · cases ch _ with
          | null =>
            simp only [LATChild.elim_null]
            have hsub := ih (LATNode.empty r α m) x y (fun j hj ↦ hxy j (Nat.le_succ_of_le hj))
            simp [hsub]
          | ptr ch' =>
            simp only [LATChild.elim_ptr]
            have hsub := ih ch' x y (fun j hj ↦ hxy j (Nat.le_succ_of_le hj))
            simp [hsub]
        · rfl
  exact aux d node k (k % r ^ (d + 1)) (fun j hj ↦ div_pow_mod_eq_aux hr k j hj)

private theorem deleteNode_mod_eq_aux {r d : ℕ} (hr : 0 < r) {α : Type u}
    (node : LATNode r α d) (k : ℕ) :
    node.deleteNode k = node.deleteNode (k % r ^ (d + 1)) := by
  have aux : ∀ (m : ℕ) (n : LATNode r α m) (x y : ℕ),
      (∀ j ≤ m, (x / r ^ j) % r = (y / r ^ j) % r) → n.deleteNode x = n.deleteNode y := by
    intro m
    induction m with
    | zero =>
      intro n x y hxy
      cases n with
      | data sl =>
        have h0 := hxy 0 (Nat.le_refl 0)
        simp only [pow_zero, Nat.div_one] at h0
        rw [LATNode.deleteNode_data, LATNode.deleteNode_data]
        simp [h0]
    | succ m ih =>
      intro n x y hxy
      cases n with
      | index ch =>
        have htop := hxy (m + 1) (Nat.le_refl _)
        rw [LATNode.deleteNode_index, LATNode.deleteNode_index]
        simp only [htop]
        split
        · cases ch _ with
          | null => simp only [LATChild.elim_null]
          | ptr ch' =>
            simp only [LATChild.elim_ptr]
            have hsub := ih ch' x y (fun j hj ↦ hxy j (Nat.le_succ_of_le hj))
            simp [hsub]
        · rfl
  exact aux d node k (k % r ^ (d + 1)) (fun j hj ↦ div_pow_mod_eq_aux hr k j hj)

private theorem mNode_succ {r : ℕ} (hr : 0 < r) (d : ℕ) :
    mNode r (d + 1) =
      .index (fun i ↦ if i = ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ then .ptr (mNode r d)
        else .null) := by
  unfold mNode
  rw [LATNode.empty_succ, LATNode.insertNode_index]
  rcases pow_sub_one_div_mod_aux hr (d + 1) with ⟨hdiv, hmod⟩
  have htop : (r ^ (d + 2) - 1) / r ^ (d + 1) % r = r - 1 := by
    rw [hdiv, Nat.mod_eq_of_lt (Nat.sub_lt hr Nat.one_pos)]
  simp only [htop, Nat.sub_lt hr Nat.one_pos, ↓reduceDIte, LATChild.elim_null]
  congr 1
  funext i
  split
  · congr 1
    rw [insertNode_mod_eq_aux hr (LATNode.empty r Unit d) (r ^ (d + 2) - 1) (), hmod]
  · rfl

private theorem findLeftNode_zNode_false {r : ℕ} (hr : 2 ≤ r) :
    (d' : ℕ) → (target : ℕ) →
      LATNode.findLeftNode (zNode r (d' + 1)) target false = (some 0, (d' + 1) * r + 1)
  | 0, target => by
    have hr0 : 0 < r := by omega
    rw [zNode_succ hr0 0, LATNode.findLeftNode_zero]
    have hlt : r - 1 < r := by omega
    simp only [Bool.false_eq_true, ↓reduceIte, hlt, ↓reduceDIte]
    have h0 : (if (⟨0, hr0⟩ : Fin r) = ⟨0, hr0⟩ then LATChild.ptr (zNode r 0)
        else .null).elim (none, 1) (fun _ ↦ (some (⟨0, hr0⟩ : Fin r).val, 2)) = (some 0, 2) := by
      simp
    have hscan := scanDown_false_some
      (probe := fun idx (_ : Bool) ↦ (if idx = ⟨0, hr0⟩ then LATChild.ptr (zNode r 0)
        else .null).elim (none, 1) (fun _ ↦ (some idx.val, 2)))
      hlt (i₀ := ⟨0, hr0⟩) (b := 0) (by omega) (by simp)
      (fun i h1 _ ↦ by
        have hne : i ≠ ⟨0, hr0⟩ := fun h ↦ by have hv := congrArg Fin.val h; dsimp only at hv; omega
        simp [hne])
    rw [hscan, h0]
    simp only [Prod.mk.injEq, true_and]
    omega
  | d' + 1, target => by
    have hr0 : 0 < r := by omega
    rw [zNode_succ hr0 (d' + 1), LATNode.findLeftNode_succ]
    have hlt : r - 1 < r := by omega
    simp only [Bool.false_eq_true, ↓reduceIte, hlt, ↓reduceDIte]
    have hih := findLeftNode_zNode_false hr d' (target % r ^ (d' + 1))
    let probe : Fin r → Bool → Option ℕ × ℕ := fun idx onBranch ↦
      (if idx = ⟨0, hr0⟩ then LATChild.ptr (zNode r (d' + 1)) else .null).elim (none, 1)
        fun child ↦
          let res := child.findLeftNode (target % r ^ (d' + 1)) onBranch
          (res.1.map (fun rel ↦ idx.val * r ^ (d' + 1) + rel), res.2 + 1)
    have h0 : probe ⟨0, hr0⟩ false = (some 0, (d' + 1) * r + 2) := by
      simp [probe, hih]
    have hscan := scanDown_false_some (probe := probe) hlt (i₀ := ⟨0, hr0⟩) (b := 0)
      (by omega) (by simp [h0])
      (fun i h1 _ ↦ by
        have hne : i ≠ ⟨0, hr0⟩ := fun h ↦ by have hv := congrArg Fin.val h; dsimp only at hv; omega
        simp [probe, hne])
    change scanDown probe (r - 1) hlt false = (some 0, (d' + 2) * r + 1)
    rw [hscan, h0]
    simp only [Prod.mk.injEq, true_and]
    have h1 : (d' + 2) * r = (d' + 1) * r + r := by ring
    omega

private theorem findLeftNode_zNode_zero_true {r : ℕ} (hr : 2 ≤ r) :
    (d' : ℕ) → LATNode.findLeftNode (zNode r (d' + 1)) 0 true = (some 0, d' + 2)
  | 0 => by
    have hr0 : 0 < r := by omega
    rw [zNode_succ hr0 0, LATNode.findLeftNode_zero]
    simp only [↓reduceIte, Nat.zero_mod, hr0, ↓reduceDIte, scanDown_zero, LATChild.elim_ptr]
  | d' + 1 => by
    have hr0 : 0 < r := by omega
    rw [zNode_succ hr0 (d' + 1), LATNode.findLeftNode_succ]
    simp only [↓reduceIte, Nat.zero_div, Nat.zero_mod, hr0, ↓reduceDIte, scanDown_zero,
      LATChild.elim_ptr, findLeftNode_zNode_zero_true hr d', Option.map_some, zero_mul, zero_add]

private theorem findLeftNode_mNode_pred {r : ℕ} (hr : 2 ≤ r) :
    (d' : ℕ) → LATNode.findLeftNode (mNode r (d' + 1)) (r ^ (d' + 1) - 2) true =
      (none, (d' + 1) * r - 1)
  | 0 => by
    have hr0 : 0 < r := by omega
    rw [mNode_succ hr0 0, LATNode.findLeftNode_zero]
    have hlt : r - 2 < r := by omega
    have hmod : (r ^ 1 - 2) % r = r - 2 := by rw [pow_one, Nat.mod_eq_of_lt hlt]
    simp only [↓reduceIte, hmod, hlt, ↓reduceDIte]
    let probe : Fin r → Bool → Option ℕ × ℕ := fun idx _ ↦
      (if idx = ⟨r - 1, Nat.sub_lt hr0 Nat.one_pos⟩ then LATChild.ptr (mNode r 0)
        else .null).elim (none, 1) fun _ ↦ (some idx.val, 2)
    have hcongr : scanDown probe (r - 2) hlt true = scanDown probe (r - 2) hlt false :=
      scanDown_congr hlt true false rfl (fun _ _ ↦ rfl)
    have hnone : ∀ i : Fin r, i.val ≤ r - 2 → probe i false = (none, 1) := by
      intro i hi
      have hne : i ≠ ⟨r - 1, Nat.sub_lt hr0 Nat.one_pos⟩ := fun h ↦ by
        have hv := congrArg Fin.val h; dsimp only at hv; omega
      simp [probe, hne]
    change scanDown probe (r - 2) hlt true = (none, 1 * r - 1)
    rw [hcongr, scanDown_false_none hlt hnone]
    simp only [Prod.mk.injEq, true_and]
    omega
  | d' + 1 => by
    have hr0 : 0 < r := by omega
    rw [mNode_succ hr0 (d' + 1), LATNode.findLeftNode_succ]
    rcases pow_sub_two_div_mod_aux hr d' with ⟨hdiv, hmod⟩
    have htop_mod : (r ^ (d' + 2) - 2) / r ^ (d' + 1) % r = r - 1 := by
      rw [hdiv, Nat.mod_eq_of_lt (by omega)]
    have hlt_top : r - 1 < r := by omega
    have hlt_sub : r - 2 < r := by omega
    simp only [↓reduceIte, htop_mod, hlt_top, ↓reduceDIte, hmod]
    let probe : Fin r → Bool → Option ℕ × ℕ := fun idx onBranch ↦
      (if idx = ⟨r - 1, Nat.sub_lt hr0 Nat.one_pos⟩ then LATChild.ptr (mNode r (d' + 1))
        else .null).elim (none, 1) fun child ↦
          let res := child.findLeftNode (r ^ (d' + 1) - 2) onBranch
          (res.1.map (fun rel ↦ idx.val * r ^ (d' + 1) + rel), res.2 + 1)
    have hih := findLeftNode_mNode_pred hr d'
    have htop_val : probe ⟨r - 1, hlt_top⟩ true = (none, (d' + 1) * r) := by
      simp only [probe, ↓reduceIte, LATChild.elim_ptr, hih, Option.map_none, Prod.mk.injEq,
        true_and]
      have hpos : 1 ≤ (d' + 1) * r := Nat.mul_pos (Nat.succ_pos d') hr0
      omega
    have hr1 : r - 1 = (r - 2) + 1 := by omega
    have hscan_top := scanDown_of_top_none_succ (probe := probe) (j := r - 2)
      (hj := by omega) (b := true) (by
        have hfin : (⟨(r - 2) + 1, by omega⟩ : Fin r) = ⟨r - 1, hlt_top⟩ := Fin.ext hr1.symm
        rw [hfin, htop_val])
    have hrest : scanDown probe (r - 2) hlt_sub false = (none, r - 1) := by
      have hnone : ∀ i : Fin r, i.val ≤ r - 2 → probe i false = (none, 1) := by
        intro i hi
        have hne : i ≠ ⟨r - 1, Nat.sub_lt hr0 Nat.one_pos⟩ := fun h ↦ by
          have hv := congrArg Fin.val h; dsimp only at hv; omega
        simp [probe, hne]
      rw [scanDown_false_none hlt_sub hnone]
      simp only [Prod.mk.injEq, true_and]
      omega
    change scanDown probe (r - 1) hlt_top true = (none, (d' + 2) * r - 1)
    have heq_scan : scanDown probe (r - 1) hlt_top true =
        scanDown probe ((r - 2) + 1) (by omega) true := by
      congr 1
    rw [heq_scan, hscan_top, hrest]
    have hfin : (⟨(r - 2) + 1, by omega⟩ : Fin r) = ⟨r - 1, hlt_top⟩ := Fin.ext hr1.symm
    rw [hfin, htop_val]
    simp only [Prod.mk.injEq, true_and]
    have h1 : (d' + 2) * r = (d' + 1) * r + r := by ring
    omega

private theorem deleteNode_mNode {r : ℕ} (hr : 2 ≤ r) :
    (d : ℕ) →
      let res := (mNode r d).deleteNode (r ^ (d + 1) - 1)
      res.dataFreed = true ∧ res.becameEmpty = true ∧
        res.searchSteps = d + 1 ∧ res.clearSteps = (d + 1) * r
  | 0 => by
    have hr0 : 0 < r := by omega
    have hlt : r - 1 < r := by omega
    have hmod : (r ^ 1 - 1) % r = r - 1 := by rw [pow_one, Nat.mod_eq_of_lt hlt]
    rw [mNode_zero hr0, LATNode.deleteNode_data]
    simp only [hmod, hlt, ↓reduceDIte, ↓reduceIte, Option.isSome_some]
    have hall : ∀ i : Fin r,
        (if i = ⟨r - 1, hlt⟩ then (none : Option Unit)
          else if i = ⟨r - 1, Nat.sub_lt hr0 Nat.one_pos⟩ then some () else none).isSome =
          false := by
      intro i
      by_cases hi : i = ⟨r - 1, hlt⟩ <;> simp [hi]
    have hfst : (scanUp (fun i : Fin r ↦
        (if i = ⟨r - 1, hlt⟩ then (none : Option Unit)
          else if i = ⟨r - 1, Nat.sub_lt hr0 Nat.one_pos⟩ then some () else none).isSome)).1 =
        true := (scanUp_fst_eq_true_iff _).mpr hall
    have hsnd := scanUp_snd_of_true hfst
    exact ⟨hfst, hfst, trivial, by simpa using hsnd⟩
  | d + 1 => by
    have hr0 : 0 < r := by omega
    have hlt : r - 1 < r := by omega
    rcases pow_sub_one_div_mod_aux hr0 (d + 1) with ⟨hdiv, hmod⟩
    have htop_mod : (r ^ (d + 2) - 1) / r ^ (d + 1) % r = r - 1 := by
      rw [hdiv, Nat.mod_eq_of_lt hlt]
    rw [mNode_succ hr0 d, LATNode.deleteNode_index]
    simp only [htop_mod, hlt, ↓reduceDIte, ↓reduceIte, LATChild.elim_ptr]
    have hdel_mod : (mNode r d).deleteNode (r ^ (d + 2) - 1) =
        (mNode r d).deleteNode (r ^ (d + 1) - 1) := by
      rw [deleteNode_mod_eq_aux hr0 (mNode r d) (r ^ (d + 2) - 1), hmod]
    rw [hdel_mod]
    rcases deleteNode_mNode hr d with ⟨hfreed, hbe, hss, hcs⟩
    simp only [hbe, ↓reduceIte]
    have hall : ∀ i : Fin r,
        (if i = ⟨r - 1, hlt⟩ then (LATChild.null : LATChild r Unit d)
          else if i = ⟨r - 1, Nat.sub_lt hr0 Nat.one_pos⟩ then .ptr (mNode r d) else .null).isPtr =
          false := by
      intro i
      by_cases hi : i = ⟨r - 1, hlt⟩ <;> simp [hi]
    have hfst : (scanUp (fun i : Fin r ↦
        (if i = ⟨r - 1, hlt⟩ then (LATChild.null : LATChild r Unit d)
          else if i = ⟨r - 1, Nat.sub_lt hr0 Nat.one_pos⟩ then .ptr (mNode r d)
            else .null).isPtr)).1 = true := (scanUp_fst_eq_true_iff _).mpr hall
    have hsnd := scanUp_snd_of_true hfst
    refine ⟨hfreed, hfst, by omega, ?_⟩
    rw [hcs, hsnd]
    ring

private theorem singleZeroTree_root {r : ℕ} (d : ℕ) :
    (singleZeroTree r d).root = zNode r d := by
  unfold singleZeroTree zNode
  rw [LinkedArrayTree.insert_root, LinkedArrayTree.empty_root]

private theorem twoExtremeTree_root {r : ℕ} (hr : 2 ≤ r) (d' : ℕ) :
    (twoExtremeTree r d').root =
      .index (fun i ↦
        if i = ⟨r - 1, by omega⟩ then .ptr (mNode r d')
        else if i = ⟨0, by omega⟩ then .ptr (zNode r d')
        else .null) := by
  have hr0 : 0 < r := by omega
  have hlt : r - 1 < r := by omega
  have hne : (⟨r - 1, hlt⟩ : Fin r) ≠ ⟨0, hr0⟩ := fun h ↦ by
    have hv := congrArg Fin.val h; dsimp only at hv; omega
  have hroot : (twoExtremeTree r d').root =
      ((singleZeroTree r (d' + 1)).root.insertNode (r ^ (d' + 2) - 1) ()).node :=
    LinkedArrayTree.insert_root (singleZeroTree r (d' + 1)) (r ^ (d' + 2) - 1) ()
  rw [hroot, singleZeroTree_root, zNode_succ hr0 d', LATNode.insertNode_index]
  rcases pow_sub_one_div_mod_aux hr0 (d' + 1) with ⟨hdiv, hmod⟩
  have htop_mod : (r ^ (d' + 2) - 1) / r ^ (d' + 1) % r = r - 1 := by
    rw [hdiv, Nat.mod_eq_of_lt hlt]
  simp only [htop_mod, hlt, ↓reduceDIte, hne, ↓reduceIte, LATChild.elim_null]
  congr 1
  funext i
  by_cases hi : i = ⟨r - 1, hlt⟩
  · subst hi
    simp only [↓reduceIte]
    congr 1
    rw [insertNode_mod_eq_aux hr0 (LATNode.empty r Unit d') (r ^ (d' + 2) - 1) (), hmod]
    rfl
  · simp [hi]

private theorem findLeftNode_twoExtreme {r : ℕ} (hr : 2 ≤ r) (d' : ℕ) :
    LATNode.findLeftNode (twoExtremeTree r d').root (r ^ (d' + 1) - 2) true =
      (some 0, (2 * d' + 1) * r) := by
  have hr0 : 0 < r := by omega
  have hlt_top : r - 1 < r := by omega
  have hlt_sub : r - 2 < r := by omega
  have hne_top0 : (⟨r - 1, hlt_top⟩ : Fin r) ≠ ⟨0, hr0⟩ := fun h ↦ by
    have hv := congrArg Fin.val h; dsimp only at hv; omega
  rw [twoExtremeTree_root hr d']
  cases d' with
  | zero =>
    rw [LATNode.findLeftNode_zero]
    have hmod : (r ^ 1 - 2) % r = r - 2 := by rw [pow_one, Nat.mod_eq_of_lt hlt_sub]
    simp only [↓reduceIte, hmod, hlt_sub, ↓reduceDIte]
    let probe : Fin r → Bool → Option ℕ × ℕ := fun idx _ ↦
      (if idx = ⟨r - 1, by omega⟩ then LATChild.ptr (mNode r 0)
        else if idx = ⟨0, by omega⟩ then .ptr (zNode r 0) else .null).elim
        (none, 1) fun _ ↦ (some idx.val, 2)
    have hcongr : scanDown probe (r - 2) hlt_sub true = scanDown probe (r - 2) hlt_sub false :=
      scanDown_congr hlt_sub true false rfl (fun _ _ ↦ rfl)
    have h0 : probe ⟨0, hr0⟩ false = (some 0, 2) := by
      simp [probe, hne_top0.symm]
    have hscan := scanDown_false_some (probe := probe) hlt_sub (i₀ := ⟨0, hr0⟩) (b := 0)
      (Nat.zero_le _) (by simp [h0])
      (fun i h1 h2 ↦ by
        have hne0 : i ≠ ⟨0, hr0⟩ := fun h ↦ by
          have hv := congrArg Fin.val h; dsimp only at hv; omega
        have hnet : i ≠ ⟨r - 1, hlt_top⟩ := fun h ↦ by
          have hv := congrArg Fin.val h; dsimp only at hv; omega
        simp [probe, hne0, hnet])
    change scanDown probe (r - 2) hlt_sub true = (some 0, (2 * 0 + 1) * r)
    rw [hcongr, hscan, h0]
    simp only [Prod.mk.injEq, true_and]
    omega
  | succ d' =>
    rw [LATNode.findLeftNode_succ]
    rcases pow_sub_two_div_mod_aux hr d' with ⟨hdiv, hmod⟩
    have htop_mod : (r ^ (d' + 2) - 2) / r ^ (d' + 1) % r = r - 1 := by
      rw [hdiv, Nat.mod_eq_of_lt hlt_top]
    simp only [↓reduceIte, htop_mod, hlt_top, ↓reduceDIte, hmod]
    let probe : Fin r → Bool → Option ℕ × ℕ := fun idx onBranch ↦
      (if idx = ⟨r - 1, by omega⟩ then LATChild.ptr (mNode r (d' + 1))
        else if idx = ⟨0, by omega⟩ then .ptr (zNode r (d' + 1)) else .null).elim (none, 1)
        fun child ↦
          let res := child.findLeftNode (r ^ (d' + 1) - 2) onBranch
          (res.1.map (fun rel ↦ idx.val * r ^ (d' + 1) + rel), res.2 + 1)
    have htop_val : probe ⟨r - 1, hlt_top⟩ true = (none, (d' + 1) * r) := by
      simp only [probe, ↓reduceIte, LATChild.elim_ptr, findLeftNode_mNode_pred hr d',
        Option.map_none, Prod.mk.injEq, true_and]
      have hpos : 1 ≤ (d' + 1) * r := Nat.mul_pos (Nat.succ_pos d') hr0
      omega
    have h0_val : probe ⟨0, hr0⟩ false = (some 0, (d' + 1) * r + 2) := by
      simp [probe, hne_top0.symm, findLeftNode_zNode_false hr d']
    have hr1 : r - 1 = (r - 2) + 1 := by omega
    have hfin : (⟨(r - 2) + 1, by omega⟩ : Fin r) = ⟨r - 1, hlt_top⟩ := Fin.ext hr1.symm
    have hscan_top := scanDown_of_top_none_succ (probe := probe) (j := r - 2)
      (hj := by omega) (b := true) (by rw [hfin, htop_val])
    have hrest := scanDown_false_some (probe := probe) hlt_sub (i₀ := ⟨0, hr0⟩) (b := 0)
      (Nat.zero_le _) (by simp [h0_val])
      (fun i h1 h2 ↦ by
        have hne0 : i ≠ ⟨0, hr0⟩ := fun h ↦ by
          have hv := congrArg Fin.val h; dsimp only at hv; omega
        have hnet : i ≠ ⟨r - 1, hlt_top⟩ := fun h ↦ by
          have hv := congrArg Fin.val h; dsimp only at hv; omega
        simp [probe, hne0, hnet])
    change scanDown probe (r - 1) hlt_top true = (some 0, (2 * (d' + 1) + 1) * r)
    have heq_scan : scanDown probe (r - 1) hlt_top true =
        scanDown probe ((r - 2) + 1) (by omega) true := by congr 1
    rw [heq_scan, hscan_top, hrest, hfin, htop_val, h0_val]
    simp only [Prod.mk.injEq, true_and]
    have h1 : (2 * (d' + 1) + 1) * r = (d' + 1) * r + (d' + 1) * r + r := by ring
    omega

/-- Best-case insertion tightness (`I_i = 2 * h`, `main.tex:254`): inserting key `r` into
`singleZeroTree r (d' + 1)` allocates a new data array at block `1`, finds left block `0` in
`h = d' + 2` steps, and totals exactly `2 * h` steps. -/
theorem singleZeroTree_insertSteps_best {r : ℕ} (hr : 2 ≤ r) (d' : ℕ) :
    (singleZeroTree r (d' + 1)).insertSteps r () = 2 * (d' + 2) := by
  have hr0 : 0 < r := by omega
  have hwf_s := wellFormed_singleZeroTree hr (d' + 1)
  have hne_s := ((LinkedArrayTree.wellFormed_iff _).mp hwf_s).1
  have hr_lt_pow : r < r ^ (d' + 2) := by
    have : r ^ 1 < r ^ (d' + 2) := Nat.pow_lt_pow_right (by omega) (by omega)
    rwa [pow_one] at this
  have hblocks_z : (zNode r (d' + 1)).allocatedBlocks = [0] := by
    have hb := (LATNode.insertNode_blocks hr0 (LATNode.nonEmptySubtree_empty r Unit (d' + 1))
      (Nat.pow_pos hr0) ()).1
    apply pairwise_lt_eq_of_mem_iff (LATNode.allocatedBlocks_pairwise _) (by simp)
    intro x
    rw [zNode, hb x, LATNode.allocatedBlocks_empty]
    simp
  have halloc : ((singleZeroTree r (d' + 1)).root.insertNode r ()).allocatedNew = true := by
    rw [(LATNode.insertNode_blocks hr0 hne_s hr_lt_pow ()).2, singleZeroTree_root, hblocks_z]
    simp [Nat.div_self hr0]
  have hs : ((singleZeroTree r (d' + 1)).root.insertNode r ()).searchSteps = d' + 2 :=
    LATNode.insertNode_searchSteps hr0 _ r ()
  rw [LinkedArrayTree.insertSteps_eq]
  dsimp only
  simp only [halloc, ↓reduceIte, hs, LinkedArrayTree.findLeftDataArray_succ,
    show ¬r < r by omega]
  have htarget : leftSearchKey r r / r = 0 := by
    rw [leftSearchKey_div hr0 (Nat.le_refl r), Nat.div_self hr0]
  rw [htarget, singleZeroTree_root]
  -- Inserting `r` never alters the left-most branch at index `0` when `findLeftNode` searches `0`!
  have hfl_0 : ∀ (m : ℕ),
      LATNode.findLeftNode ((zNode r (m + 1)).insertNode r ()).node 0 true = (some 0, m + 2) := by
    intro m
    induction m with
    | zero =>
      rw [zNode_succ hr0 0, LATNode.insertNode_index]
      have h1 : (r / r ^ 1) % r = 1 := by
        rw [pow_one, Nat.div_self hr0, Nat.mod_eq_of_lt (by omega)]
      have h1lt : 1 < r := by omega
      have hne10 : (⟨1, h1lt⟩ : Fin r) ≠ ⟨0, hr0⟩ := fun h ↦ by
        have hv := congrArg Fin.val h; dsimp only at hv; omega
      simp only [h1, h1lt, ↓reduceDIte, hne10, ↓reduceIte, LATChild.elim_null,
        LATNode.findLeftNode_zero, Nat.zero_mod, hr0, scanDown_zero, hne10.symm, LATChild.elim_ptr]
    | succ m ih =>
      rw [zNode_succ hr0 (m + 1), LATNode.insertNode_index]
      have hdiv0 : r / r ^ (m + 2) = 0 := by
        apply Nat.div_eq_of_lt
        have : r ^ 1 < r ^ (m + 2) := Nat.pow_lt_pow_right (by omega) (by omega)
        rwa [pow_one] at this
      simp only [hdiv0, Nat.zero_mod, hr0, ↓reduceDIte, ↓reduceIte, LATChild.elim_ptr,
        LATNode.findLeftNode_succ, Nat.zero_div, scanDown_zero, ih, Option.map_some, zero_mul,
        zero_add]
  rw [hfl_0 d']
  omega

/-- Worst-case insertion tightness (`I_i = h + (2 * h - 3) * r`, `main.tex:254`): inserting key
`r ^ (d' + 2) - 1` into `singleZeroTree r (d' + 1)` takes exactly
`(d' + 2) + (2 * d' + 1) * r` steps. -/
theorem singleZeroTree_insertSteps_worst {r : ℕ} (hr : 2 ≤ r) (d' : ℕ) :
    (singleZeroTree r (d' + 1)).insertSteps (r ^ (d' + 2) - 1) () =
      (d' + 2) + (2 * d' + 1) * r := by
  have hr0 : 0 < r := by omega
  have hwf_s := wellFormed_singleZeroTree hr (d' + 1)
  have hne_s := ((LinkedArrayTree.wellFormed_iff _).mp hwf_s).1
  have hpow_pos : 0 < r ^ (d' + 2) := Nat.pow_pos hr0
  have hpow1_ge : 2 ≤ r ^ (d' + 1) := by
    have : r ^ 1 ≤ r ^ (d' + 1) := Nat.pow_le_pow_right hr0 (by omega)
    rw [pow_one] at this; omega
  have hk_lt : r ^ (d' + 2) - 1 < r ^ (d' + 2) := by omega
  have hk_ge_r : r ≤ r ^ (d' + 2) - 1 := by
    have h2 : r * 2 ≤ r ^ (d' + 2) := by
      have hmul := Nat.mul_le_mul_left r hpow1_ge
      rwa [← pow_succ'] at hmul
    omega
  have hblocks_z : (zNode r (d' + 1)).allocatedBlocks = [0] := by
    have hb := (LATNode.insertNode_blocks hr0 (LATNode.nonEmptySubtree_empty r Unit (d' + 1))
      (Nat.pow_pos hr0) ()).1
    apply pairwise_lt_eq_of_mem_iff (LATNode.allocatedBlocks_pairwise _) (by simp)
    intro x
    rw [zNode, hb x, LATNode.allocatedBlocks_empty]
    simp
  have hdiv_k : (r ^ (d' + 2) - 1) / r = r ^ (d' + 1) - 1 := pow_sub_one_div_r_aux hr0 (d' + 1)
  have halloc :
      ((singleZeroTree r (d' + 1)).root.insertNode (r ^ (d' + 2) - 1) ()).allocatedNew = true := by
    rw [(LATNode.insertNode_blocks hr0 hne_s hk_lt ()).2, singleZeroTree_root, hblocks_z, hdiv_k]
    simp only [List.mem_singleton]
    omega
  have hs : ((singleZeroTree r (d' + 1)).root.insertNode (r ^ (d' + 2) - 1) ()).searchSteps =
      d' + 2 := LATNode.insertNode_searchSteps hr0 _ _ ()
  have hroot_eq : ((singleZeroTree r (d' + 1)).root.insertNode (r ^ (d' + 2) - 1) ()).node =
      (twoExtremeTree r d').root :=
    (LinkedArrayTree.insert_root (singleZeroTree r (d' + 1)) (r ^ (d' + 2) - 1) ()).symm
  rw [LinkedArrayTree.insertSteps_eq]
  dsimp only
  simp only [halloc, ↓reduceIte, hs, LinkedArrayTree.findLeftDataArray_succ,
    show ¬(r ^ (d' + 2) - 1 < r) by omega]
  have htarget : leftSearchKey r (r ^ (d' + 2) - 1) / r = r ^ (d' + 1) - 2 := by
    rw [leftSearchKey_div hr0 hk_ge_r, hdiv_k]
    omega
  rw [htarget, hroot_eq, findLeftNode_twoExtreme hr d']

/-- Worst-case deletion tightness (`I_d = 3 * h * r - 4 * r + h + 1`): deleting key
`r ^ (d' + 2) - 1` from `twoExtremeTree r d'` takes `I_s = h`, `I_f = (2 * h - 3) * r`, and
`I_c = (h - 1) * r + 1`, totaling exactly `(3 * d' + 2) * r + (d' + 2) + 1`. -/
theorem twoExtremeTree_deleteSteps_worst {r : ℕ} (hr : 2 ≤ r) (d' : ℕ) :
    (twoExtremeTree r d').deleteSteps (r ^ (d' + 2) - 1) =
      (3 * d' + 2) * r + (d' + 2) + 1 := by
  have hr0 : 0 < r := by omega
  have hlt : r - 1 < r := by omega
  have hne_top0 : (⟨r - 1, hlt⟩ : Fin r) ≠ ⟨0, hr0⟩ := fun h ↦ by
    have hv := congrArg Fin.val h; dsimp only at hv; omega
  have hpow1_ge : 2 ≤ r ^ (d' + 1) := by
    have : r ^ 1 ≤ r ^ (d' + 1) := Nat.pow_le_pow_right hr0 (by omega)
    rw [pow_one] at this; omega
  have hk_ge_r : r ≤ r ^ (d' + 2) - 1 := by
    have h2 : r * 2 ≤ r ^ (d' + 2) := by
      have hmul := Nat.mul_le_mul_left r hpow1_ge
      rwa [← pow_succ'] at hmul
    omega
  rcases pow_sub_one_div_mod_aux hr0 (d' + 1) with ⟨hdiv, hmod⟩
  have htop_mod : (r ^ (d' + 2) - 1) / r ^ (d' + 1) % r = r - 1 := by
    rw [hdiv, Nat.mod_eq_of_lt hlt]
  have hdel_root :
      let res := (twoExtremeTree r d').root.deleteNode (r ^ (d' + 2) - 1)
      res.dataFreed = true ∧ res.searchSteps = d' + 2 ∧ res.clearSteps = (d' + 1) * r + 1 := by
    rw [twoExtremeTree_root hr d', LATNode.deleteNode_index]
    simp only [htop_mod, hlt, ↓reduceDIte, ↓reduceIte, LATChild.elim_ptr]
    have hdel_mod : (mNode r d').deleteNode (r ^ (d' + 2) - 1) =
        (mNode r d').deleteNode (r ^ (d' + 1) - 1) := by
      rw [deleteNode_mod_eq_aux hr0 (mNode r d') (r ^ (d' + 2) - 1), hmod]
    rw [hdel_mod]
    rcases deleteNode_mNode hr d' with ⟨hfreed, hbe, hss, hcs⟩
    simp only [hbe, ↓reduceIte]
    have hzero_true :
        (if (⟨0, hr0⟩ : Fin r) = ⟨r - 1, hlt⟩ then (LATChild.null : LATChild r Unit d')
        else if (⟨0, hr0⟩ : Fin r) = ⟨r - 1, by omega⟩ then .ptr (mNode r d')
        else if (⟨0, hr0⟩ : Fin r) = ⟨0, by omega⟩ then .ptr (zNode r d')
        else .null).isPtr = true := by
      simp [hne_top0.symm]
    have hscan := scanUp_eq_of_zero_true (pred := fun i : Fin r ↦
      (if i = ⟨r - 1, hlt⟩ then (LATChild.null : LATChild r Unit d')
        else if i = ⟨r - 1, by omega⟩ then .ptr (mNode r d')
        else if i = ⟨0, by omega⟩ then .ptr (zNode r d')
        else .null).isPtr) hr0 hzero_true
    refine ⟨hfreed, by omega, ?_⟩
    rw [hcs, hscan]
  rcases hdel_root with ⟨hfreed, hss, hcs⟩
  rw [LinkedArrayTree.deleteSteps_eq]
  dsimp only
  simp only [hfreed, ↓reduceIte, hss, hcs, LinkedArrayTree.findLeftDataArray_succ,
    show ¬(r ^ (d' + 2) - 1 < r) by omega]
  have htarget : leftSearchKey r (r ^ (d' + 2) - 1) / r = r ^ (d' + 1) - 2 := by
    rw [leftSearchKey_div hr0 hk_ge_r, pow_sub_one_div_r_aux hr0 (d' + 1)]
    omega
  rw [htarget, findLeftNode_twoExtreme hr d']
  dsimp only
  ring

/-! ### Exact Closed-Form Worst-Case Evaluations -/

/-- Exact worst-case search step count: `worstSearchSteps r h = h` for all `2 ≤ r` and `1 ≤ h`
(`main.tex:229`). -/
theorem worstSearchSteps_eq {r h : ℕ} (hr : 2 ≤ r) (hh : 1 ≤ h) :
    worstSearchSteps r h = h := by
  have hpos : 0 < maxSize r h := by rw [maxSize_eq_pow]; exact Nat.pow_pos (by omega)
  have hset_nonempty : {s | ∃ (t : LinkedArrayTree r (h - 1) Unit) (k : ℕ),
      t.WellFormed ∧ k < maxSize r h ∧ t.searchSteps k = s}.Nonempty := by
    refine ⟨(singleZeroTree r (h - 1)).searchSteps 0, singleZeroTree r (h - 1), 0,
      wellFormed_singleZeroTree hr (h - 1), hpos, rfl⟩
  have hbdd : BddAbove {s | ∃ (t : LinkedArrayTree r (h - 1) Unit) (k : ℕ),
      t.WellFormed ∧ k < maxSize r h ∧ t.searchSteps k = s} := by
    refine ⟨h, ?_⟩
    rintro s ⟨t, k, _, _, rfl⟩
    have hle := LinkedArrayTree.searchSteps_le_height t k
    rw [LinkedArrayTree.height_eq] at hle
    omega
  apply le_antisymm
  · apply csSup_le hset_nonempty
    rintro s ⟨t, k, _, _, rfl⟩
    have hle := LinkedArrayTree.searchSteps_le_height t k
    rw [LinkedArrayTree.height_eq] at hle
    omega
  · apply le_csSup hbdd
    refine ⟨singleZeroTree r (h - 1), 0, wellFormed_singleZeroTree hr (h - 1), hpos, ?_⟩
    have hfound : (singleZeroTree r (h - 1)).search 0 = some () := by
      have hk0 : 0 < maxSize r (LinkedArrayTree.empty r (h - 1) Unit).height := by
        rw [LinkedArrayTree.height_eq, maxSize_eq_pow]; exact Nat.pow_pos (by omega)
      exact LinkedArrayTree.search_insert_self (by omega)
        (LinkedArrayTree.empty r (h - 1) Unit) hk0 ()
    have heq := LinkedArrayTree.searchSteps_eq_height_of_search_eq_some hfound
    rw [LinkedArrayTree.height_eq] at heq
    omega

/-- Exact worst-case insertion step count: `worstInsertSteps r h = h + (2 * h - 3) * r` for all
`2 ≤ r` and `2 ≤ h` (`main.tex:254`). -/
theorem worstInsertSteps_eq {r h : ℕ} (hr : 2 ≤ r) (hh : 2 ≤ h) :
    worstInsertSteps r h = h + (2 * h - 3) * r := by
  obtain ⟨d', rfl⟩ : ∃ d', h = d' + 2 := ⟨h - 2, by omega⟩
  have hsub : (d' + 2) - 1 = d' + 1 := by omega
  have hcoef : 2 * (d' + 2) - 3 = 2 * d' + 1 := by omega
  rw [hcoef]
  have hk_lt : r ^ (d' + 2) - 1 < maxSize r (d' + 2) := by
    rw [maxSize_eq_pow]
    have : 0 < r ^ (d' + 2) := Nat.pow_pos (by omega)
    omega
  have hmem : (d' + 2) + (2 * d' + 1) * r ∈
      {s | ∃ (t : LinkedArrayTree r (d' + 1) Unit) (k : ℕ),
        t.WellFormed ∧ k < maxSize r (d' + 2) ∧ t.insertSteps k () = s} :=
    ⟨singleZeroTree r (d' + 1), r ^ (d' + 2) - 1, wellFormed_singleZeroTree hr (d' + 1),
      hk_lt, singleZeroTree_insertSteps_worst hr d'⟩
  have hupper : ∀ s ∈ {s | ∃ (t : LinkedArrayTree r (d' + 1) Unit) (k : ℕ),
      t.WellFormed ∧ k < maxSize r (d' + 2) ∧ t.insertSteps k () = s},
      s ≤ (d' + 2) + (2 * d' + 1) * r := by
    rintro s ⟨t, k, ht, hk, rfl⟩
    have hle := LinkedArrayTree.insertSteps_le_worst hr ht (by
      simpa [LinkedArrayTree.height_eq] using hk) ()
    rw [LinkedArrayTree.height_eq] at hle
    simpa [hcoef] using hle
  unfold worstInsertSteps
  rw [hsub]
  exact le_antisymm (csSup_le ⟨_, hmem⟩ hupper) (le_csSup ⟨_, hupper⟩ hmem)

/-- Linear upper bound on `worstInsertSteps`: `worstInsertSteps r h ≤ (2 * r + 1) * h` for all
`2 ≤ r` and `1 ≤ h`. -/
theorem worstInsertSteps_le_linear {r h : ℕ} (hr : 2 ≤ r) (hh : 1 ≤ h) :
    worstInsertSteps r h ≤ (2 * r + 1) * h := by
  have hpos : 0 < maxSize r h := by rw [maxSize_eq_pow]; exact Nat.pow_pos (by omega)
  have hne : {s | ∃ (t : LinkedArrayTree r (h - 1) Unit) (k : ℕ),
      t.WellFormed ∧ k < maxSize r h ∧ t.insertSteps k () = s}.Nonempty :=
    ⟨(singleZeroTree r (h - 1)).insertSteps 0 (), singleZeroTree r (h - 1), 0,
      wellFormed_singleZeroTree hr (h - 1), hpos, rfl⟩
  apply csSup_le hne
  rintro s ⟨t, k, ht, hk, rfl⟩
  have ht_h : t.height = h := by rw [LinkedArrayTree.height_eq]; omega
  have hle := LinkedArrayTree.insertSteps_le_linear hr ht (by rwa [ht_h]) ()
  rwa [ht_h] at hle

/-- Exact worst-case deletion step count for `3 ≤ h`:
`worstDeleteSteps r h = 3 * h * r - 4 * r + h + 1` (`main.tex:266-268`). -/
theorem worstDeleteSteps_eq_sharp {r h : ℕ} (hr : 2 ≤ r) (hh : 3 ≤ h) :
    worstDeleteSteps r h = 3 * h * r - 4 * r + h + 1 := by
  obtain ⟨d', rfl⟩ : ∃ d', h = d' + 3 := ⟨h - 3, by omega⟩
  have hsub : (d' + 3) - 1 = (d' + 1) + 1 := by omega
  have hcoef : 3 * (d' + 3) * r - 4 * r = (3 * (d' + 1) + 2) * r := by
    have : 3 * (d' + 3) * r = (3 * (d' + 1) + 2) * r + 4 * r := by ring
    omega
  rw [hcoef]
  have hk_lt : r ^ ((d' + 1) + 2) - 1 < maxSize r (d' + 3) := by
    rw [maxSize_eq_pow]
    change r ^ (d' + 3) - 1 < r ^ (d' + 3)
    have : 0 < r ^ (d' + 3) := Nat.pow_pos (by omega)
    omega
  have hmem : (3 * (d' + 1) + 2) * r + (d' + 3) + 1 ∈
      {s | ∃ (t : LinkedArrayTree r ((d' + 1) + 1) Unit) (k : ℕ),
        t.WellFormed ∧ k < maxSize r (d' + 3) ∧ t.deleteSteps k = s} :=
    ⟨twoExtremeTree r (d' + 1), r ^ ((d' + 1) + 2) - 1, wellFormed_twoExtremeTree hr (d' + 1),
      hk_lt, twoExtremeTree_deleteSteps_worst hr (d' + 1)⟩
  have hupper : ∀ s ∈ {s | ∃ (t : LinkedArrayTree r ((d' + 1) + 1) Unit) (k : ℕ),
      t.WellFormed ∧ k < maxSize r (d' + 3) ∧ t.deleteSteps k = s},
      s ≤ (3 * (d' + 1) + 2) * r + (d' + 3) + 1 := by
    rintro s ⟨t, k, ht, hk, rfl⟩
    have hle := LinkedArrayTree.deleteSteps_le_sharp hr ht (by
      simpa [LinkedArrayTree.height_eq] using hk) (Or.inl (by omega))
    rw [LinkedArrayTree.height_eq] at hle
    simpa [hcoef] using hle
  unfold worstDeleteSteps
  rw [hsub]
  exact le_antisymm (csSup_le ⟨_, hmem⟩ hupper) (le_csSup ⟨_, hupper⟩ hmem)

/-- Universal upper bound matching `main.tex:270`:
`worstDeleteSteps r h ≤ 3 * h * r - 2 * r + h + 1` for all `2 ≤ r` and `1 ≤ h`. -/
theorem worstDeleteSteps_le_paper_bound {r h : ℕ} (hr : 2 ≤ r) (hh : 1 ≤ h) :
    worstDeleteSteps r h ≤ 3 * h * r - 2 * r + h + 1 := by
  have hpos : 0 < maxSize r h := by rw [maxSize_eq_pow]; exact Nat.pow_pos (by omega)
  have hne : {s | ∃ (t : LinkedArrayTree r (h - 1) Unit) (k : ℕ),
      t.WellFormed ∧ k < maxSize r h ∧ t.deleteSteps k = s}.Nonempty :=
    ⟨(singleZeroTree r (h - 1)).deleteSteps 0, singleZeroTree r (h - 1), 0,
      wellFormed_singleZeroTree hr (h - 1), hpos, rfl⟩
  apply csSup_le hne
  rintro s ⟨t, k, ht, hk, rfl⟩
  have ht_h : t.height = h := by rw [LinkedArrayTree.height_eq]; omega
  have hle := LinkedArrayTree.deleteSteps_le_paper_bound hr ht (by rwa [ht_h])
  rwa [ht_h] at hle

/-- Linear upper bound on `worstDeleteSteps`: `worstDeleteSteps r h ≤ (3 * r + 1) * h` for all
`2 ≤ r` and `1 ≤ h`. -/
theorem worstDeleteSteps_le_linear {r h : ℕ} (hr : 2 ≤ r) (hh : 1 ≤ h) :
    worstDeleteSteps r h ≤ (3 * r + 1) * h := by
  have hpos : 0 < maxSize r h := by rw [maxSize_eq_pow]; exact Nat.pow_pos (by omega)
  have hne : {s | ∃ (t : LinkedArrayTree r (h - 1) Unit) (k : ℕ),
      t.WellFormed ∧ k < maxSize r h ∧ t.deleteSteps k = s}.Nonempty :=
    ⟨(singleZeroTree r (h - 1)).deleteSteps 0, singleZeroTree r (h - 1), 0,
      wellFormed_singleZeroTree hr (h - 1), hpos, rfl⟩
  apply csSup_le hne
  rintro s ⟨t, k, ht, hk, rfl⟩
  have ht_h : t.height = h := by rw [LinkedArrayTree.height_eq]; omega
  have hle := LinkedArrayTree.deleteSteps_le_linear hr ht (by rwa [ht_h])
  rwa [ht_h] at hle

/-! ### Main Theorems 3.1, 3.2, and 3.3 (`main.tex:230-272`) -/

/-- Exact logarithm identity from Lemma 2.1 (`main.tex:229`):
`log_r(maxSize r h) = h` for all `2 ≤ r` and `h : ℕ`. -/
theorem logb_maxSize_eq {r h : ℕ} (hr : 2 ≤ r) :
    Real.logb (r : ℝ) (maxSize r h : ℝ) = (h : ℝ) := by
  have hr1 : (1 : ℝ) < (r : ℝ) := by exact_mod_cast (show 1 < r by omega)
  rw [maxSize_eq_pow, Nat.cast_pow, Real.logb_pow, Real.logb_self_eq_one hr1, mul_one]

/-- **Theorem 3.1** (`main.tex:230-235`): For any fixed radix `r ≥ 2`, the worst-case search
iteration count `T_s(h)` of a Linked Array Tree satisfies `T_s = O(log_r(m))` as `h → ∞`, where
`m = maxSize r h = r ^ h`. -/
theorem theorem_3_1_search_time_complexity {r : ℕ} (hr : 2 ≤ r) :
    (fun h : ℕ ↦ (worstSearchSteps r h : ℝ)) =O[Filter.atTop]
      (fun h : ℕ ↦ Real.logb (r : ℝ) (maxSize r h : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, Filter.eventually_atTop.mpr ⟨1, fun h hh ↦ ?_⟩⟩
  rw [worstSearchSteps_eq hr hh, logb_maxSize_eq hr, one_mul]

/-- **Theorem 3.2** (`main.tex:243-258`): For any fixed radix `r ≥ 2`, the worst-case insertion
iteration count `T_i(h)` of a Linked Array Tree satisfies `T_i = O(log_r(m))` as `h → ∞`, where
`m = maxSize r h = r ^ h`. -/
theorem theorem_3_2_insertion_time_complexity {r : ℕ} (hr : 2 ≤ r) :
    (fun h : ℕ ↦ (worstInsertSteps r h : ℝ)) =O[Filter.atTop]
      (fun h : ℕ ↦ Real.logb (r : ℝ) (maxSize r h : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨(2 * r + 1 : ℝ), Filter.eventually_atTop.mpr ⟨1, fun h hh ↦ ?_⟩⟩
  rw [logb_maxSize_eq hr, Real.norm_natCast, Real.norm_natCast]
  have hle : (worstInsertSteps r h : ℝ) ≤ (((2 * r + 1) * h : ℕ) : ℝ) := by
    exact_mod_cast worstInsertSteps_le_linear hr hh
  simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] using hle

/-- **Theorem 3.3** (`main.tex:262-272`): For any fixed radix `r ≥ 2`, the worst-case deletion
iteration count `T_d(h)` of a Linked Array Tree satisfies `T_d = O(log_r(m))` as `h → ∞`, where
`m = maxSize r h = r ^ h`. -/
theorem theorem_3_3_deletion_time_complexity {r : ℕ} (hr : 2 ≤ r) :
    (fun h : ℕ ↦ (worstDeleteSteps r h : ℝ)) =O[Filter.atTop]
      (fun h : ℕ ↦ Real.logb (r : ℝ) (maxSize r h : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨(3 * r + 1 : ℝ), Filter.eventually_atTop.mpr ⟨1, fun h hh ↦ ?_⟩⟩
  rw [logb_maxSize_eq hr, Real.norm_natCast, Real.norm_natCast]
  have hle : (worstDeleteSteps r h : ℝ) ≤ (((3 * r + 1) * h : ℕ) : ℝ) := by
    exact_mod_cast worstDeleteSteps_le_linear hr hh
  simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] using hle

/-! ### Constant-Time Complexity in Stored Element Count `N` (Fixed `r, h`) -/

/-- Constant-time search in stored element count `N` (`main.tex:234`): for fixed radix `r`
and height `h ≥ 1`, every LAT `t` of arbitrary stored element count `t.size` and any key `k`
performs at most `h` search steps (independent of `t.size`). -/
theorem theorem_3_1_search_constant_in_size {r h : ℕ} (hh : 1 ≤ h) {α : Type u}
    (t : LinkedArrayTree r (h - 1) α) (k : ℕ) :
    t.searchSteps k ≤ h := by
  have h1 := LinkedArrayTree.searchSteps_le_height t k
  rw [LinkedArrayTree.height_eq] at h1
  omega

/-- Constant-time insertion in stored element count `N` (`main.tex:257`): for fixed `r ≥ 2` and
`h ≥ 1`, every well-formed LAT `t` of arbitrary stored element count `t.size`, key
`k < maxSize r h`, and value `v : α` performs at most `(2 * r + 1) * h` insertion steps
(independent of `t.size`). -/
theorem theorem_3_2_insertion_constant_in_size {r h : ℕ} (hr : 2 ≤ r) (hh : 1 ≤ h)
    {α : Type u} {t : LinkedArrayTree r (h - 1) α} (ht : t.WellFormed)
    {k : ℕ} (hk : k < maxSize r h) (v : α) :
    t.insertSteps k v ≤ (2 * r + 1) * h := by
  have ht_h : t.height = h := by rw [LinkedArrayTree.height_eq]; omega
  have h1 := LinkedArrayTree.insertSteps_le_linear hr ht (by rwa [ht_h]) v
  rwa [ht_h] at h1

/-- Constant-time deletion in stored element count `N` (`main.tex:271`): for fixed `r ≥ 2` and
`h ≥ 1`, every well-formed LAT `t` of arbitrary stored element count `t.size` and key
`k < maxSize r h` performs at most `(3 * r + 1) * h` deletion steps (independent of
`t.size`). -/
theorem theorem_3_3_deletion_constant_in_size {r h : ℕ} (hr : 2 ≤ r) (hh : 1 ≤ h)
    {α : Type u} {t : LinkedArrayTree r (h - 1) α} (ht : t.WellFormed)
    {k : ℕ} (hk : k < maxSize r h) :
    t.deleteSteps k ≤ (3 * r + 1) * h := by
  have ht_h : t.height = h := by rw [LinkedArrayTree.height_eq]; omega
  have h1 := LinkedArrayTree.deleteSteps_le_linear hr ht (by rwa [ht_h])
  rwa [ht_h] at h1

/-! ### Formalization Note on the Intermediate Deletion Sum (`main.tex:268`) -/

/-- Exact value of the intermediate deletion sum `I_s + I_w + I_c` at `main.tex:268`:
for `h ≥ 2`, `h + (2h - 3) * r + (h * r - r + 1) = 3 * h * r - 4 * r + h + 1`. -/
theorem deletion_sum_eq_sharp (r h : ℕ) (hh : 2 ≤ h) :
    h + (2 * h - 3) * r + (h * r - r + 1) = 3 * h * r - 4 * r + h + 1 := by
  have h1 : 3 ≤ 2 * h := by omega
  have h2 : r ≤ h * r := by
    calc r = 1 * r := (Nat.one_mul r).symm
      _ ≤ h * r := Nat.mul_le_mul_right r (by omega)
  have h3 : 4 * r ≤ 3 * h * r := by
    calc 4 * r ≤ (3 * h) * r := Nat.mul_le_mul_right r (by omega)
      _ = 3 * h * r := rfl
  zify [h1, h2, h3]
  ring

/-- Counterexample witness for the intermediate algebraic identity at `main.tex:268`: for every
`0 < r` and `2 ≤ h`, the sum `h + (2h - 3) * r + (h * r - r + 1)` strictly differs from
`3 * h * r - 2 * r + h + 1` (by `2 * r`). -/
theorem deletion_sum_ne_paper_rhs (r h : ℕ) (hr : 0 < r) (hh : 2 ≤ h) :
    h + (2 * h - 3) * r + (h * r - r + 1) ≠ 3 * h * r - 2 * r + h + 1 := by
  rw [deletion_sum_eq_sharp r h hh]
  have h4r : 4 * r ≤ 3 * h * r := Nat.mul_le_mul_right r (by omega)
  omega

/-- The sharper sum `3 * h * r - 4 * r + h + 1` is always bounded above by the paper's bound
`3 * h * r - 2 * r + h + 1` (`main.tex:270`), so Theorem 3.3 holds unconditionally. -/
theorem deletion_sharp_le_paper_bound (r h : ℕ) :
    3 * h * r - 4 * r + h + 1 ≤ 3 * h * r - 2 * r + h + 1 := by
  have hsub : 3 * h * r - 4 * r ≤ 3 * h * r - 2 * r := Nat.sub_le_sub_left (by omega) _
  omega

/-! ### Non-Degenerate Intended-Domain Witness (Figure 1: `r = 4`, `h = 4`, `m = 256`) -/

/-- Unconditional non-degenerate witness on a Figure 1 Linked Array Tree (`r = 4`, `h = 4`,
`maxSize = 256`, `α = ℕ`): inserting distinct values at keys `0` and `254` and then deleting
`254` preserves well-formedness, linked-list iteration order `[0, 63] → [0]`, exact lookup
semantics, and exact `4`-step search. -/
theorem figure_1_example_witness :
    let t0 := LinkedArrayTree.empty 4 3 ℕ
    let t1 := t0.insert 0 10
    let t2 := t1.insert 254 42
    let t3 := t2.delete 254
    t2.WellFormed ∧
    t2.search 0 = some 10 ∧
    t2.search 254 = some 42 ∧
    t2.search 100 = none ∧
    t2.iterateBlocks = [0, 63] ∧
    t2.searchSteps 254 = 4 ∧
    t3.WellFormed ∧
    t3.search 254 = none ∧
    t3.search 0 = some 10 ∧
    t3.iterateBlocks = [0] := by
  dsimp only
  set t0 := LinkedArrayTree.empty 4 3 ℕ
  set t1 := t0.insert 0 10
  set t2 := t1.insert 254 42
  set t3 := t2.delete 254
  have hmax : maxSize 4 4 = 256 := by rw [maxSize_eq_pow]; norm_num
  have ht0_wf : t0.WellFormed := LinkedArrayTree.wellFormed_empty 4 3 ℕ
  have hk0 : 0 < maxSize 4 t0.height := by rw [LinkedArrayTree.height_eq, hmax]; omega
  have hk254_1 : 254 < maxSize 4 t1.height := by rw [LinkedArrayTree.height_eq, hmax]; omega
  have hk254_2 : 254 < maxSize 4 t2.height := by rw [LinkedArrayTree.height_eq, hmax]; omega
  have hk0_1 : 0 < maxSize 4 t1.height := by rw [LinkedArrayTree.height_eq, hmax]; omega
  have hk0_2 : 0 < maxSize 4 t2.height := by rw [LinkedArrayTree.height_eq, hmax]; omega
  have hk100_0 : 100 < maxSize 4 t0.height := by rw [LinkedArrayTree.height_eq, hmax]; omega
  have hk100_1 : 100 < maxSize 4 t1.height := by rw [LinkedArrayTree.height_eq, hmax]; omega
  have ht1_wf : t1.WellFormed := LinkedArrayTree.wellFormed_insert (by omega) ht0_wf hk0 10
  have ht2_wf : t2.WellFormed := LinkedArrayTree.wellFormed_insert (by omega) ht1_wf hk254_1 42
  have ht3_wf : t3.WellFormed := LinkedArrayTree.wellFormed_delete (by omega) ht2_wf hk254_2
  have hs_t1_0 : t1.search 0 = some 10 :=
    LinkedArrayTree.search_insert_self (by omega) t0 hk0 10
  have hs_t2_0 : t2.search 0 = some 10 := by
    rw [LinkedArrayTree.search_insert_ne (by omega) t1 hk254_1 hk0_1 (by omega) 42, hs_t1_0]
  have hs_t2_254 : t2.search 254 = some 42 :=
    LinkedArrayTree.search_insert_self (by omega) t1 hk254_1 42
  have hsearch_empty : ∀ k, t0.search k = none := fun k ↦ by
    rw [LinkedArrayTree.search_eq, LinkedArrayTree.empty_root, LATNode.empty_succ,
      LATNode.searchWithSteps_index]
    split <;> simp
  have hs_t2_100 : t2.search 100 = none := by
    rw [LinkedArrayTree.search_insert_ne (by omega) t1 hk254_1 hk100_1 (by omega) 42,
      LinkedArrayTree.search_insert_ne (by omega) t0 hk0 hk100_0 (by omega) 10]
    exact hsearch_empty 100
  have hs_t3_254 : t3.search 254 = none :=
    LinkedArrayTree.search_delete_self (by omega) ht2_wf hk254_2
  have hs_t3_0 : t3.search 0 = some 10 := by
    rw [LinkedArrayTree.search_delete_ne (by omega) ht2_wf hk254_2 hk0_2 (by omega), hs_t2_0]
  have hsteps_254 : t2.searchSteps 254 = 4 := by
    simpa [LinkedArrayTree.height_eq] using
      LinkedArrayTree.searchSteps_eq_height_of_search_eq_some hs_t2_254
  have hroot_t1 : t1.root = (t0.root.insertNode 0 10).node :=
    LinkedArrayTree.insert_root t0 0 10
  have hroot_t2 : t2.root = (t1.root.insertNode 254 42).node :=
    LinkedArrayTree.insert_root t1 254 42
  have hroot_t3 : t3.root = (t2.root.deleteNode 254).node :=
    LinkedArrayTree.delete_root t2 254
  have hb1 : t1.root.allocatedBlocks = [0] := by
    have hmem := (LATNode.insertNode_blocks (by omega)
      ((LinkedArrayTree.wellFormed_iff t0).mp ht0_wf).1 (by norm_num : 0 < 4 ^ 4) 10).1
    apply pairwise_lt_eq_of_mem_iff (LATNode.allocatedBlocks_pairwise _) (by simp)
    intro x
    rw [hroot_t1, hmem x, LinkedArrayTree.empty_root, LATNode.allocatedBlocks_empty]
    simp
  have hb2 : t2.root.allocatedBlocks = [0, 63] := by
    have hmem := (LATNode.insertNode_blocks (by omega)
      ((LinkedArrayTree.wellFormed_iff t1).mp ht1_wf).1 (by norm_num : 254 < 4 ^ 4) 42).1
    apply pairwise_lt_eq_of_mem_iff (LATNode.allocatedBlocks_pairwise _) (by simp)
    intro x
    rw [hroot_t2, hmem x, hb1]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  have hb3 : t3.root.allocatedBlocks = [0] := by
    have hinv := LATNode.deleteNode_inv (by omega)
      ((LinkedArrayTree.wellFormed_iff t2).mp ht2_wf).1 (by norm_num : 254 < 4 ^ 4)
    cases hfreed : (t2.root.deleteNode 254).dataFreed with
    | true =>
      have hmem := (hinv.2.2.2.1 hfreed).2
      apply pairwise_lt_eq_of_mem_iff (LATNode.allocatedBlocks_pairwise _) (by simp)
      intro x
      rw [hroot_t3, hmem x, hb2]
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega
    | false =>
      -- Deleting `254` actually frees block `63` since `254` was the only key in block `63`!
      exfalso
      have hblocks_same : t3.root.allocatedBlocks = t2.root.allocatedBlocks := by
        rw [hroot_t3]; exact hinv.2.2.2.2 hfreed
      have h63_in : 63 ∈ t3.root.allocatedBlocks := by rw [hblocks_same, hb2]; simp
      have hwf3 := (LinkedArrayTree.wellFormed_iff t3).mp ht3_wf
      -- Wait: if 63 is allocated in t3, some key in [252, 255] must be present in t3!
      have hsearch_none_all : ∀ j < 4, t3.search (63 * 4 + j) = none := by
        intro j hj
        by_cases hj2 : j = 2
        · subst hj2; exact hs_t3_254
        · have hk_lt : 63 * 4 + j < maxSize 4 t2.height := by
            rw [LinkedArrayTree.height_eq, hmax]; omega
          rw [LinkedArrayTree.search_delete_ne (by omega) ht2_wf hk254_2 hk_lt (by omega)]
          have hk_lt1 : 63 * 4 + j < maxSize 4 t1.height := by
            rw [LinkedArrayTree.height_eq, hmax]; omega
          have hk_lt0 : 63 * 4 + j < maxSize 4 t0.height := by
            rw [LinkedArrayTree.height_eq, hmax]; omega
          rw [LinkedArrayTree.search_insert_ne (by omega) t1 hk254_1 hk_lt1 (by omega) 42,
            LinkedArrayTree.search_insert_ne (by omega) t0 hk0 hk_lt0 (by omega) 10]
          exact hsearch_empty _
      -- Any allocated block `b` has some `j < r` with `search (b * r + j) ≠ none`!
      have hex_key : ∀ {m : ℕ} (n : LATNode 4 ℕ m) (b : ℕ), b ∈ n.allocatedBlocks →
          ∃ j < 4, ((n.searchWithSteps (b * 4 + j)).1).isSome = true := by
        intro m
        induction m with
        | zero =>
          intro n b hb
          cases n with
          | data sl =>
            rw [LATNode.allocatedBlocks_data] at hb
            split at hb
            · rename_i hany
              simp only [List.mem_singleton] at hb
              subst hb
              rcases List.any_eq_true.mp hany with ⟨i, _, hi⟩
              refine ⟨i.val, i.isLt, ?_⟩
              simp [LATNode.searchWithSteps_data, Nat.mod_eq_of_lt i.isLt, hi]
            · simp at hb
        | succ m ih =>
          intro n b hb
          cases n with
          | index ch =>
            rw [LATNode.mem_allocatedBlocks_index_iff] at hb
            rcases hb with ⟨i, c, rel, hci, hrel, rfl⟩
            rcases ih c rel hrel with ⟨j, hj, hsome⟩
            have hrellt : rel < 4 ^ m := c.mem_allocatedBlocks_lt hrel
            have hkey_lt : rel * 4 + j < 4 ^ (m + 1) := by
              have h1 : (rel + 1) * 4 ≤ 4 ^ m * 4 := Nat.mul_le_mul_right 4 hrellt
              rw [← pow_succ] at h1
              omega
            have hkey_eq : (i.val * 4 ^ m + rel) * 4 + j =
                4 ^ (m + 1) * i.val + (rel * 4 + j) := by
              rw [pow_succ]; ring
            have hdiv_top : ((i.val * 4 ^ m + rel) * 4 + j) / 4 ^ (m + 1) = i.val := by
              rw [hkey_eq, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hkey_lt, add_zero]
            have hmod_top : ((i.val * 4 ^ m + rel) * 4 + j) % 4 ^ (m + 1) = rel * 4 + j := by
              rw [hkey_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hkey_lt]
            refine ⟨j, hj, ?_⟩
            rw [LATNode.searchWithSteps_index]
            have hi_mod : ((i.val * 4 ^ m + rel) * 4 + j) / 4 ^ (m + 1) % 4 = i.val := by
              rw [hdiv_top, Nat.mod_eq_of_lt i.isLt]
            simp only [hi_mod, i.isLt, ↓reduceDIte, Fin.eta, hci, LATChild.elim_ptr]
            -- Search depends only on `k % 4^(m+1)`
            have hsearch_eq : (c.searchWithSteps ((i.val * 4 ^ m + rel) * 4 + j)).1 =
                (c.searchWithSteps (rel * 4 + j)).1 := by
              have hmod_aux : ∀ (p : ℕ) (nd : LATNode 4 ℕ p) (x y : ℕ),
                  (∀ l ≤ p, (x / 4 ^ l) % 4 = (y / 4 ^ l) % 4) →
                    (nd.searchWithSteps x).1 = (nd.searchWithSteps y).1 := by
                intro p
                induction p with
                | zero =>
                  intro nd x y hxy
                  cases nd with
                  | data sl =>
                    have h0 := hxy 0 (Nat.le_refl 0)
                    simp only [pow_zero, Nat.div_one] at h0
                    simp [LATNode.searchWithSteps_data, h0]
                | succ p ihp =>
                  intro nd x y hxy
                  cases nd with
                  | index ch' =>
                    have htop := hxy (p + 1) (Nat.le_refl _)
                    simp only [LATNode.searchWithSteps_index, htop]
                    split
                    · cases ch' _ with
                      | null => simp only [LATChild.elim_null]
                      | ptr c' =>
                        simp only [LATChild.elim_ptr]
                        exact ihp c' x y (fun l hl ↦ hxy l (Nat.le_succ_of_le hl))
                    · rfl
              apply hmod_aux m c _ (rel * 4 + j)
              intro l hl
              have hpow_s : 4 ^ (m + 1) = 4 ^ l * 4 ^ (m + 1 - l) := by
                rw [← pow_add, Nat.add_sub_cancel' (by omega)]
              have h1 : ((i.val * 4 ^ m + rel) * 4 + j) / 4 ^ l =
                  4 ^ (m + 1 - l) * i.val + (rel * 4 + j) / 4 ^ l := by
                calc ((i.val * 4 ^ m + rel) * 4 + j) / 4 ^ l
                    = (4 ^ (m + 1) * i.val + (rel * 4 + j)) / 4 ^ l := by rw [hkey_eq]
                  _ = (4 ^ l * (4 ^ (m + 1 - l) * i.val) + (rel * 4 + j)) / 4 ^ l := by
                      rw [hpow_s, Nat.mul_assoc]
                  _ = 4 ^ (m + 1 - l) * i.val + (rel * 4 + j) / 4 ^ l :=
                      Nat.mul_add_div (by positivity) _ _
              rcases dvd_pow_self 4 (show m + 1 - l ≠ 0 by omega) with ⟨t, ht⟩
              rw [h1, ht, Nat.mul_assoc, Nat.mul_add_mod]
            rwa [hsearch_eq]
      rcases hex_key t3.root 63 h63_in with ⟨j, hj, hsome⟩
      have hnone := hsearch_none_all j hj
      rw [LinkedArrayTree.search_eq] at hnone
      rw [hnone] at hsome
      simp at hsome
  refine ⟨ht2_wf, hs_t2_0, hs_t2_254, hs_t2_100, ?_, hsteps_254, ht3_wf, hs_t3_254, hs_t3_0, ?_⟩
  · rw [LinkedArrayTree.iterateBlocks_eq_allocatedBlocks ht2_wf, hb2]
  · rw [LinkedArrayTree.iterateBlocks_eq_allocatedBlocks ht3_wf, hb3]

end

end Papers.arxiv_2504_00828
