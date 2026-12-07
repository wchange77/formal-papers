module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Solon P. Pissis, "Text Indexing and Pattern
   Matching with Ephemeral Edits", arXiv:2508.05124, https://arxiv.org/abs/2508.05124. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_05124.IntegerSort
public import CslibFrontier.Algorithms.Lean.Sort.Bitonic.Basic
public import CslibFrontier.Algorithms.Lean.Sort.Bitonic.Correctness
import Mathlib.Tactic.Ring

/-!
# Deterministic Merge Sort and SWAR-Packed Bitonic Merge Sort

Sorting primitives for Andersson–Hagerup–Nilsson–Raman (1998) signature sorting in Regime 3
(`b > 128 * (sortLog m)^2 * (sortLogLog m)^2`):

1. **Deterministic `O(m log m)` `mergeSortPairs`**: worst-case fallback used with probability
   `≤ 1 / (q * m)` when signature hashing collides.
2. **SWAR-Packed Bitonic Merge Sort (`packedBitonicMergeSort`)**: directly invokes
   `Cslib.BitonicSort.sort` and `Cslib.BitonicSort.merge` on blocks of size
   `B = Cslib.BitonicSort.arity d = 2 ^ d` packed in a single `b`-bit word, merged via the
   Albers–Hagerup block-stream merge in `O(N + (N / B + 1) * d * (log N + d))` word-RAM steps.

## Main definitions

* `clog2`: ceiling base-2 logarithm `⌈log₂ n⌉`.
* `mergeSortPairs`: deterministic `O(m * sortLog m)` merge sort on `Array (ℕ × β)`.
* `PackedBlock`, `packedBitonicSortWord`, `packedBitonicMergeWord`, `packedBitonicMergeSort`:
  SWAR-packed bitonic merge sort on `Array (ℕ × β)` via `Cslib.BitonicSort.{sort, merge}`.

## Main results

* `clog2_le_sortLog`, `clog2_half_add_one`, `clog2_mono`.
* `mergeSortPairs_spec`: `Perm`, `Pairwise (≤)`, and `≤ 8 * m * sortLog m + 4` steps.
* `packedBitonicMergeSort_spec`: `Perm`, `Pairwise (≤)`, and exact word-RAM block-merge cost.
-/

public section

namespace Papers.arxiv_2508_05124

open Cslib.BitonicSort

/-! ## Ceiling Base-2 Logarithm -/

/-- Ceiling base-2 logarithm `⌈log₂ n⌉` (0 for `n ≤ 1`). -/
@[expose] def clog2 (n : ℕ) : ℕ :=
  if n ≤ 1 then 0 else Nat.log 2 (n - 1) + 1

theorem clog2_eq_ite (n : ℕ) : clog2 n = if n ≤ 1 then 0 else Nat.log 2 (n - 1) + 1 := rfl

theorem clog2_le_sortLog (n : ℕ) : clog2 n ≤ sortLog n := by
  unfold clog2
  rw [sortLog_eq_log_add_one]
  split_ifs with h
  · omega
  · have hle : n - 1 ≤ max n 2 := by omega
    have hlog := Nat.log_mono_right (b := 2) hle
    omega

theorem clog2_half_add_one {n : ℕ} (hn : 2 ≤ n) : clog2 ((n + 1) / 2) + 1 ≤ clog2 n := by
  unfold clog2
  have hnot : ¬ n ≤ 1 := by omega
  simp only [hnot, ↓reduceIte]
  split_ifs with hhalf
  · omega
  · have hsub : (n + 1) / 2 - 1 = (n - 1) / 2 := by omega
    have hge2 : 2 ≤ n - 1 := by omega
    rw [hsub]
    have hdiv : Nat.log 2 ((n - 1) / 2) + 1 = Nat.log 2 (n - 1) := by
      have h := Nat.log_div_base 2 (n - 1)
      have hpos : 1 ≤ Nat.log 2 (n - 1) := Nat.le_log_of_pow_le (by omega) (by omega)
      omega
    omega

theorem clog2_mono {a b : ℕ} (hab : a ≤ b) : clog2 a ≤ clog2 b := by
  unfold clog2
  split_ifs with h1 h2
  · omega
  · omega
  · omega
  · have := Nat.log_mono_right (b := 2) (show a - 1 ≤ b - 1 by omega)
    omega

/-! ## Deterministic `O(m log m)` Merge Sort Fallback -/

private def mergePairs {β : Type} : List (ℕ × β) → List (ℕ × β) → CostM (List (ℕ × β))
  | [], ys => CostM.charge 1 ys
  | xs, [] => CostM.charge 1 xs
  | x :: xs, y :: ys =>
    if x.1 ≤ y.1 then
      (mergePairs xs (y :: ys)).bind fun r => CostM.charge 2 (x :: r)
    else
      (mergePairs (x :: xs) ys).bind fun r => CostM.charge 2 (y :: r)
termination_by xs ys => xs.length + ys.length

private theorem mergePairs_spec {β : Type} (xs ys : List (ℕ × β)) :
    let res := mergePairs xs ys
    res.val.Perm (xs ++ ys) ∧
    (xs.Pairwise (fun a b => a.1 ≤ b.1) → ys.Pairwise (fun a b => a.1 ≤ b.1) →
      res.val.Pairwise (fun a b => a.1 ≤ b.1)) ∧
    res.cost ≤ 2 * (xs.length + ys.length) + 1 := by
  induction hn : xs.length + ys.length using Nat.strong_induction_on generalizing xs ys with
  | ind n ih =>
    cases xs with
    | nil =>
      simp only [mergePairs, CostM.val_charge, CostM.cost_charge, List.nil_append]
      exact ⟨List.Perm.refl _, fun _ hy => hy, by omega⟩
    | cons x xs' =>
      cases ys with
      | nil =>
        simp only [mergePairs, CostM.val_charge, CostM.cost_charge, List.append_nil]
        exact ⟨List.Perm.refl _, fun hx _ => hx, by omega⟩
      | cons y ys' =>
        simp only [mergePairs]
        split_ifs with hxy
        · simp only [CostM.val_bind, CostM.cost_bind, CostM.val_charge, CostM.cost_charge]
          obtain ⟨hperm, hpw, hcost⟩ := ih (xs'.length + (y :: ys').length)
            (by simp only [List.length_cons] at hn ⊢; omega) xs' (y :: ys') rfl
          refine ⟨(hperm.cons x), fun hx hy => ?_, by simp only [List.length_cons] at *; omega⟩
          rw [List.pairwise_cons] at hx hy ⊢
          refine ⟨fun z hz => ?_, hpw hx.2 (List.pairwise_cons.mpr hy)⟩
          rcases List.mem_append.mp (hperm.subset hz) with hz1 | hz2
          · exact hx.1 z hz1
          · rcases List.mem_cons.mp hz2 with rfl | hz2'
            · exact hxy
            · exact le_trans hxy (hy.1 z hz2')
        · simp only [CostM.val_bind, CostM.cost_bind, CostM.val_charge, CostM.cost_charge]
          obtain ⟨hperm, hpw, hcost⟩ := ih ((x :: xs').length + ys'.length)
            (by simp only [List.length_cons] at hn ⊢; omega) (x :: xs') ys' rfl
          have hyx : y.1 ≤ x.1 := by omega
          refine ⟨(hperm.cons y).trans ?_, fun hx hy => ?_,
            by simp only [List.length_cons] at *; omega⟩
          · exact List.perm_middle.symm
          · rw [List.pairwise_cons] at hx hy ⊢
            refine ⟨fun z hz => ?_, hpw (List.pairwise_cons.mpr hx) hy.2⟩
            rcases List.mem_append.mp (hperm.subset hz) with hz1 | hz2
            · rcases List.mem_cons.mp hz1 with rfl | hz1'
              · exact hyx
              · exact le_trans hyx (hx.1 z hz1')
            · exact hy.1 z hz2

private def mergeSortList {β : Type} (xs : List (ℕ × β)) : CostM (List (ℕ × β)) :=
  if h : xs.length ≤ 1 then
    CostM.charge 1 xs
  else
    let mid := xs.length / 2
    let l := xs.take mid
    let r := xs.drop mid
    (mergeSortList l).bind fun sl =>
      (mergeSortList r).bind fun sr =>
        (mergePairs sl sr).bind fun out => CostM.charge (xs.length + 2) out
termination_by xs.length
decreasing_by
  all_goals
    simp only [List.length_take, List.length_drop]
    omega

private theorem mergeSortList_spec {β : Type} (xs : List (ℕ × β)) :
    let res := mergeSortList xs
    res.val.Perm xs ∧
    res.val.Pairwise (fun a b => a.1 ≤ b.1) ∧
    res.cost ≤ 6 * xs.length * clog2 xs.length + 2 * xs.length + 1 := by
  induction hn : xs.length using Nat.strong_induction_on generalizing xs with
  | ind n ih =>
    subst hn
    by_cases h1 : xs.length ≤ 1
    · have hbody : mergeSortList xs = CostM.charge 1 xs := by
        conv_lhs => unfold mergeSortList
        simp only [h1, ↓reduceDIte]
      dsimp only
      rw [hbody, CostM.val_charge, CostM.cost_charge]
      refine ⟨List.Perm.refl _, ?_, by omega⟩
      cases xs with
      | nil => exact List.Pairwise.nil
      | cons a tl =>
        cases tl with
        | nil => exact List.pairwise_singleton _ _
        | cons _ _ => simp at h1
    · have hge2 : 2 ≤ xs.length := by omega
      have hbody : mergeSortList xs =
          (mergeSortList (xs.take (xs.length / 2))).bind fun sl =>
            (mergeSortList (xs.drop (xs.length / 2))).bind fun sr =>
              (mergePairs sl sr).bind fun out => CostM.charge (xs.length + 2) out := by
        conv_lhs => unfold mergeSortList
        simp only [h1, ↓reduceDIte]
      dsimp only
      rw [hbody]
      simp only [CostM.val_bind, CostM.cost_bind, CostM.val_charge, CostM.cost_charge]
      set l := xs.take (xs.length / 2)
      set r := xs.drop (xs.length / 2)
      have hl_len : l.length = xs.length / 2 := by simp [l]; omega
      have hr_len : r.length = xs.length - xs.length / 2 := by simp [r]
      obtain ⟨hpl, hpwl, hcl⟩ := ih l.length (by omega) l rfl
      obtain ⟨hpr, hpwr, hcr⟩ := ih r.length (by omega) r rfl
      obtain ⟨hpm, hpwm, hcm⟩ := mergePairs_spec (mergeSortList l).val (mergeSortList r).val
      have hperm : (mergePairs (mergeSortList l).val (mergeSortList r).val).val.Perm xs := by
        refine hpm.trans ?_
        have hcat := hpl.append hpr
        rwa [List.take_append_drop] at hcat
      refine ⟨hperm, hpwm hpwl hpwr, ?_⟩
      have hlog_l : clog2 l.length + 1 ≤ clog2 xs.length :=
        le_trans (Nat.add_le_add_right (clog2_mono (by omega)) 1) (clog2_half_add_one hge2)
      have hlog_r : clog2 r.length + 1 ≤ clog2 xs.length :=
        le_trans (Nat.add_le_add_right (clog2_mono (by omega)) 1) (clog2_half_add_one hge2)
      have hsl_len : (mergeSortList l).val.length = l.length := hpl.length_eq
      have hsr_len : (mergeSortList r).val.length = r.length := hpr.length_eq
      have hmul_l : 6 * l.length * (clog2 l.length + 1) ≤ 6 * l.length * clog2 xs.length :=
        Nat.mul_le_mul_left _ hlog_l
      have hmul_r : 6 * r.length * (clog2 r.length + 1) ≤ 6 * r.length * clog2 xs.length :=
        Nat.mul_le_mul_left _ hlog_r
      have hsum_lr : l.length + r.length = xs.length := by omega
      have hmul_sum :
          6 * l.length * clog2 xs.length + 6 * r.length * clog2 xs.length =
            6 * xs.length * clog2 xs.length := by
        rw [← hsum_lr]; ring
      have hexp_l : 6 * l.length * (clog2 l.length + 1) =
          6 * l.length * clog2 l.length + 6 * l.length := by ring
      have hexp_r : 6 * r.length * (clog2 r.length + 1) =
          6 * r.length * clog2 r.length + 6 * r.length := by ring
      omega

/-- Deterministic `O(m * sortLog m)` merge sort on `Array (ℕ × β)`. -/
def mergeSortPairs {β : Type} (items : Array (ℕ × β)) : CostM (Array (ℕ × β)) :=
  (CostM.charge (items.size + 1) items.toList).bind fun xs =>
    (mergeSortList xs).bind fun sorted =>
      CostM.charge (sorted.length + 1) sorted.toArray

/-- Exact deterministic specification of `mergeSortPairs`. -/
theorem mergeSortPairs_spec {β : Type} (items : Array (ℕ × β)) :
    let res := mergeSortPairs items
    res.val.size = items.size ∧
    res.val.toList.Perm items.toList ∧
    res.val.toList.Pairwise (fun a b => a.1 ≤ b.1) ∧
    res.cost ≤ 8 * items.size * sortLog items.size + 4 := by
  unfold mergeSortPairs
  simp only [CostM.val_bind, CostM.cost_bind, CostM.val_charge, CostM.cost_charge,
    List.size_toArray, List.toList_toArray]
  obtain ⟨hperm, hpw, hcost⟩ := mergeSortList_spec items.toList
  have hlen : (mergeSortList items.toList).val.length = items.size := by
    simpa using hperm.length_eq
  refine ⟨hlen, hperm, hpw, ?_⟩
  have hlog := clog2_le_sortLog items.size
  have h2 := one_le_sortLog items.size
  have h1 : 6 * items.size * clog2 items.size ≤ 6 * items.size * sortLog items.size :=
    Nat.mul_le_mul_left _ hlog
  have h3 : 4 * items.size ≤ 2 * items.size * sortLog items.size := by
    calc 4 * items.size = 2 * items.size * 2 := by ring
      _ ≤ 2 * items.size * sortLog items.size := Nat.mul_le_mul_left _ h2
  have h4 : 6 * items.size * sortLog items.size + 2 * items.size * sortLog items.size =
      8 * items.size * sortLog items.size := by ring
  simp only [Array.length_toList] at hcost
  omega

/-! ## SWAR-Packed Bitonic Merge Sort via `Cslib.BitonicSort` -/

/-- A single SWAR word holding `B = arity d = 2 ^ d` key-value pairs packed in one `b`-bit word. -/
abbrev PackedBlock (d : ℕ) (β : Type) := Fin (arity d) → ℕ × β

/-- Word-parallel bitonic sort of a single `B = 2^d`-item packed word via `Cslib.BitonicSort.sort`,
charging `d * (d + 1) + 1` word-RAM operations (`d * (d + 1) / 2` compare-exchange layers). -/
def packedBitonicSortWord {β : Type} (d : ℕ) (blk : PackedBlock d β) :
    CostM (PackedBlock d β) :=
  CostM.charge (d * (d + 1) + 1) (Cslib.BitonicSort.sort Prod.fst d true blk)

private theorem packedBitonicSortWord_spec {β : Type} (d : ℕ) (blk : PackedBlock d β) :
    let res := packedBitonicSortWord d blk
    (List.ofFn res.val).Perm (List.ofFn blk) ∧
    Monotone (Prod.fst ∘ res.val) ∧
    res.cost = d * (d + 1) + 1 :=
  ⟨Cslib.BitonicSort.sort_perm Prod.fst d true blk,
   Cslib.BitonicSort.monotone_sort Prod.fst d blk, rfl⟩

/-- Word-parallel bitonic merge of two sorted `B = 2^d`-item packed words `a, b` via
`Cslib.BitonicSort.merge`, returning `(lo, hi)` in `2 * (d + 1) + 1` word-RAM operations. -/
def packedBitonicMergeWord {β : Type} (d : ℕ) (a b : PackedBlock d β) :
    CostM (PackedBlock d β × PackedBlock d β) :=
  let inp : Fin (arity d + arity d) → ℕ × β := Fin.append a (fun i => b i.rev)
  let merged : Fin (arity d + arity d) → ℕ × β := Cslib.BitonicSort.merge Prod.fst (d + 1) true inp
  let lo : PackedBlock d β := fun i => merged (Fin.castAdd (arity d) i)
  let hi : PackedBlock d β := fun i => merged (Fin.natAdd (arity d) i)
  CostM.charge (2 * (d + 1) + 1) (lo, hi)

private theorem list_ofFn_append {α : Type} {m n : ℕ} (f : Fin m → α) (g : Fin n → α) :
    List.ofFn (Fin.append f g) = List.ofFn f ++ List.ofFn g := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [List.length_ofFn] at hi1
    simp only [List.getElem_ofFn]
    by_cases h : i < m
    · rw [List.getElem_append_left (by simp [h]), List.getElem_ofFn]
      have heq : (⟨i, hi1⟩ : Fin (m + n)) = Fin.castAdd n ⟨i, h⟩ := rfl
      rw [heq, Fin.append_left]
    · rw [List.getElem_append_right (by simp; omega), List.getElem_ofFn]
      have heq : (⟨i, hi1⟩ : Fin (m + n)) = Fin.natAdd m ⟨i - m, by omega⟩ := by
        ext; simp; omega
      rw [heq, Fin.append_right]
      congr 1; ext; simp

private theorem list_ofFn_rev_perm {α : Type} {n : ℕ} (f : Fin n → α) :
    (List.ofFn fun i : Fin n => f i.rev).Perm (List.ofFn f) := by
  have heq : (List.ofFn fun i : Fin n => f i.rev) = (List.ofFn f).reverse := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.getElem_ofFn, List.getElem_reverse, List.length_ofFn, Fin.rev]
      congr 1; ext; simp; omega
  rw [heq]
  exact List.reverse_perm _

private theorem packedBitonicMergeWord_spec {β : Type} (d : ℕ) (a b : PackedBlock d β)
    (ha : Monotone (Prod.fst ∘ a)) (hb : Monotone (Prod.fst ∘ b)) :
    let res := packedBitonicMergeWord d a b
    (List.ofFn res.val.1 ++ List.ofFn res.val.2).Perm (List.ofFn a ++ List.ofFn b) ∧
    Monotone (Prod.fst ∘ res.val.1) ∧
    Monotone (Prod.fst ∘ res.val.2) ∧
    (∀ i j, (res.val.1 i).1 ≤ (res.val.2 j).1) ∧
    res.cost = 2 * (d + 1) + 1 := by
  unfold packedBitonicMergeWord
  simp only [CostM.val_charge, CostM.cost_charge]
  set inp : Fin (arity d + arity d) → ℕ × β := Fin.append a (fun i => b i.rev)
  set merged : Fin (arity d + arity d) → ℕ × β := Cslib.BitonicSort.merge Prod.fst (d + 1) true inp
  set lo : PackedBlock d β := fun i => merged (Fin.castAdd (arity d) i)
  set hi : PackedBlock d β := fun i => merged (Fin.natAdd (arity d) i)
  have hcomp : Prod.fst ∘ inp = Fin.append (Prod.fst ∘ a) (Prod.fst ∘ fun i => b i.rev) := by
    funext x
    refine Fin.addCases (fun i => ?_) (fun j => ?_) x
    · simp [inp]
    · simp only [Function.comp_apply, inp, Fin.append_right]
  have hanti : Antitone (Prod.fst ∘ fun i : Fin (arity d) => b i.rev) := fun i j hij =>
    hb (Fin.rev_le_rev.mpr hij)
  have hbit : IsBitonic (Prod.fst ∘ inp) := by
    rw [hcomp]
    exact Cslib.BitonicSort.isBitonic_append ha hanti
  have hmono : Monotone (Prod.fst ∘ merged) := by
    have h := Cslib.BitonicSort.merge_sorted Prod.fst (d + 1) true inp hbit
    simp only [↓reduceIte] at h
    exact fun i j hij => h hij
  have hsplit : List.ofFn merged = List.ofFn lo ++ List.ofFn hi := by
    have heq : merged = Fin.append lo hi := by
      funext x
      by_cases hx : x.val < arity d
      · have h1 : x = Fin.castAdd (arity d) ⟨x.val, hx⟩ := by ext; rfl
        rw [h1, Fin.append_left]
      · have h1 : x = Fin.natAdd (arity d) ⟨x.val - arity d, by omega⟩ := by
          ext; simp only [Fin.val_natAdd]; omega
        rw [h1, Fin.append_right]
    conv_lhs => rw [heq]
    exact list_ofFn_append lo hi
  have hperm : (List.ofFn lo ++ List.ofFn hi).Perm (List.ofFn a ++ List.ofFn b) := by
    rw [← hsplit]
    have hm : (List.ofFn merged).Perm (List.ofFn inp) :=
      Cslib.BitonicSort.merge_perm Prod.fst (d + 1) true inp
    refine hm.trans ?_
    change (List.ofFn (Fin.append a fun i => b i.rev)).Perm (List.ofFn a ++ List.ofFn b)
    rw [list_ofFn_append]
    exact (List.Perm.refl _).append (list_ofFn_rev_perm b)
  refine ⟨hperm, fun i j hij => hmono (show Fin.castAdd (arity d) i ≤ Fin.castAdd (arity d) j by
      change i.val ≤ j.val; exact hij),
    fun i j hij => hmono (show Fin.natAdd (arity d) i ≤ Fin.natAdd (arity d) j by
      change arity d + i.val ≤ arity d + j.val; exact Nat.add_le_add_left hij _),
    fun i j => hmono (show Fin.castAdd (arity d) i ≤ Fin.natAdd (arity d) j by
      change i.val ≤ arity d + j.val; omega), trivial⟩

private theorem bitonic_lo_le_of_left_le {β : Type} {d M : ℕ} {a b lo hi : PackedBlock d β}
    (hperm : (List.ofFn lo ++ List.ofFn hi).Perm (List.ofFn a ++ List.ofFn b))
    (hle_hi : ∀ i j, (lo i).1 ≤ (hi j).1)
    (ha : ∀ i, (a i).1 ≤ M) :
    ∀ i, (lo i).1 ≤ M := by
  intro i
  by_contra hgt
  have hlt : M < (lo i).1 := Nat.lt_of_not_le hgt
  let p : ℕ × β → Bool := fun x => decide (M < x.1)
  have hcnt_eq := (hperm.filter p).length_eq
  have hlo_ge : 1 ≤ ((List.ofFn lo).filter p).length := by
    have hmem : lo i ∈ (List.ofFn lo).filter p := by
      rw [List.mem_filter]
      exact ⟨List.mem_ofFn.mpr ⟨i, rfl⟩, by simp [p, hlt]⟩
    exact List.length_pos_of_mem hmem
  have hhi_eq : ((List.ofFn hi).filter p).length = arity d := by
    have hall : (List.ofFn hi).filter p = List.ofFn hi := by
      rw [List.filter_eq_self]
      intro x hx
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
      have hmj : M < (hi j).1 := lt_of_lt_of_le hlt (hle_hi i j)
      simp [p, hmj]
    rw [hall, List.length_ofFn]
  have ha_nil : (List.ofFn a).filter p = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
    have := ha j
    simp [p]; omega
  have hb_le : ((List.ofFn b).filter p).length ≤ arity d := by
    calc ((List.ofFn b).filter p).length ≤ (List.ofFn b).length := List.length_filter_le _ _
      _ = arity d := List.length_ofFn
  rw [List.filter_append, List.filter_append, List.length_append, List.length_append,
    ha_nil, List.length_nil] at hcnt_eq
  omega

private theorem list_ofFn_pairwise_of_monotone {β : Type} {n : ℕ} {f : Fin n → ℕ × β}
    (hf : Monotone (Prod.fst ∘ f)) :
    (List.ofFn f).Pairwise (fun x y => x.1 ≤ y.1) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [List.getElem_ofFn]
  exact hf (show (⟨i, by simpa using hi⟩ : Fin n) ≤ ⟨j, by simpa using hj⟩ by
    change i ≤ j; omega)

private theorem arity_pos (d : ℕ) : 0 < arity d := by
  rw [arity_eq_two_pow]; exact Nat.two_pow_pos d

/-- Albers–Hagerup block-stream merge loop: merges sorted block streams `A[i..]` and `C[j..]`
with sorted carry block `cur`, emitting one sorted `B`-block per `packedBitonicMergeWord` call. -/
private def mergeBlockStreamsLoop {β : Type} (d : ℕ)
    (A C : Array (PackedBlock d β)) (i j : ℕ) (cur : PackedBlock d β)
    (out : Array (PackedBlock d β)) : CostM (Array (PackedBlock d β)) :=
  if hi : i < A.size then
    if hj : j < C.size then
      let f0 : Fin (arity d) := ⟨0, arity_pos d⟩
      if ((A[i]'hi) f0).1 ≤ ((C[j]'hj) f0).1 then
        (packedBitonicMergeWord d cur (A[i]'hi)).bind fun (lo, hiBlk) =>
          (mergeBlockStreamsLoop d A C (i + 1) j hiBlk (out.push lo)).bind fun ans =>
            CostM.charge 3 ans
      else
        (packedBitonicMergeWord d cur (C[j]'hj)).bind fun (lo, hiBlk) =>
          (mergeBlockStreamsLoop d A C i (j + 1) hiBlk (out.push lo)).bind fun ans =>
            CostM.charge 3 ans
    else
      (packedBitonicMergeWord d cur (A[i]'hi)).bind fun (lo, hiBlk) =>
        (mergeBlockStreamsLoop d A C (i + 1) j hiBlk (out.push lo)).bind fun ans =>
          CostM.charge 3 ans
  else if hj : j < C.size then
    (packedBitonicMergeWord d cur (C[j]'hj)).bind fun (lo, hiBlk) =>
      (mergeBlockStreamsLoop d A C i (j + 1) hiBlk (out.push lo)).bind fun ans =>
        CostM.charge 3 ans
  else
    CostM.charge 2 (out.push cur)
termination_by (A.size - i) + (C.size - j)

private def blocksToList {β : Type} {d : ℕ} (bs : List (PackedBlock d β)) : List (ℕ × β) :=
  bs.flatMap List.ofFn

private theorem blocksToList_append {β : Type} {d : ℕ} (xs ys : List (PackedBlock d β)) :
    blocksToList (xs ++ ys) = blocksToList xs ++ blocksToList ys :=
  List.flatMap_append

private theorem blocksToList_cons {β : Type} {d : ℕ} (x : PackedBlock d β)
    (xs : List (PackedBlock d β)) :
    blocksToList (x :: xs) = List.ofFn x ++ blocksToList xs :=
  List.flatMap_cons

private theorem block_all_le_next_of_pairwise {β : Type} {d : ℕ}
    {A : Array (PackedBlock d β)}
    (hA : (blocksToList A.toList).Pairwise (fun x y => x.1 ≤ y.1))
    {i : ℕ} (hi : i + 1 < A.size) (t : Fin (arity d)) :
    ((A[i]'(by omega)) t).1 ≤ ((A[i + 1]'hi) ⟨0, arity_pos d⟩).1 := by
  have h1 : A.toList = A.toList.take i ++ (A[i]'(by omega) :: A[i + 1]'hi ::
      A.toList.drop (i + 2)) := by
    have htake : A.toList.take i ++ A.toList.drop i = A.toList := List.take_append_drop i A.toList
    have hd1 : A.toList.drop i = A[i]'(by omega) :: A.toList.drop (i + 1) := by
      rw [← Array.getElem_toList,
        List.drop_eq_getElem_cons (by simpa using (by omega : i < A.size))]
    have hd2 : A.toList.drop (i + 1) = A[i + 1]'hi :: A.toList.drop (i + 2) := by
      rw [← Array.getElem_toList, List.drop_eq_getElem_cons (by simpa using hi)]
    conv_lhs => rw [← htake, hd1, hd2]
  rw [h1, blocksToList_append, List.pairwise_append] at hA
  have htail := hA.2.1
  rw [blocksToList_cons, blocksToList_cons, List.pairwise_append] at htail
  exact htail.2.2 _ (List.mem_ofFn.mpr ⟨t, rfl⟩) _
    (List.mem_append_left _ (List.mem_ofFn.mpr ⟨⟨0, arity_pos d⟩, rfl⟩))

private theorem head_le_all_drop_of_pairwise {β : Type} {d : ℕ}
    {A : Array (PackedBlock d β)}
    (hA : (blocksToList A.toList).Pairwise (fun x y => x.1 ≤ y.1))
    {i : ℕ} (hi : i < A.size) :
    ∀ x ∈ blocksToList (A.toList.drop i), ((A[i]'hi) ⟨0, arity_pos d⟩).1 ≤ x.1 := by
  have hsplit : A.toList = A.toList.take i ++ A.toList.drop i := (List.take_append_drop i _).symm
  rw [hsplit, blocksToList_append, List.pairwise_append] at hA
  have hdrop_pw := hA.2.1
  have hd : A.toList.drop i = A[i]'hi :: A.toList.drop (i + 1) := by
    rw [← Array.getElem_toList, List.drop_eq_getElem_cons (by simpa using hi)]
  rw [hd, blocksToList_cons] at hdrop_pw ⊢
  have hne : List.ofFn (A[i]'hi) = (A[i]'hi) ⟨0, arity_pos d⟩ :: (List.ofFn (A[i]'hi)).tail := by
    cases h : List.ofFn (A[i]'hi) with
    | nil =>
      have := congrArg List.length h
      rw [List.length_ofFn, List.length_nil] at this
      have := arity_pos d; omega
    | cons a as =>
      have h0 : a = (A[i]'hi) ⟨0, arity_pos d⟩ := by
        have := congrArg (fun l => l[0]?) h
        simp at this
        exact this.symm
      rw [h0]; rfl
  rw [hne, List.cons_append, List.pairwise_cons] at hdrop_pw
  intro x hx
  rw [hne, List.cons_append] at hx
  rcases List.mem_cons.mp hx with rfl | hx'
  · exact le_rfl
  · exact hdrop_pw.1 x hx'

private theorem block_monotone_of_pairwise {β : Type} {d : ℕ}
    {A : Array (PackedBlock d β)}
    (hA : (blocksToList A.toList).Pairwise (fun x y => x.1 ≤ y.1))
    {i : ℕ} (hi : i < A.size) :
    Monotone (Prod.fst ∘ A[i]'hi) := by
  have hsplit : A.toList = A.toList.take i ++ A[i]'hi :: A.toList.drop (i + 1) := by
    have h1 := (List.take_append_drop i A.toList).symm
    have hd : A.toList.drop i = A[i]'hi :: A.toList.drop (i + 1) := by
      rw [← Array.getElem_toList, List.drop_eq_getElem_cons (by simpa using hi)]
    rw [← hd]; exact h1
  rw [hsplit, blocksToList_append, blocksToList_cons, List.pairwise_append,
    List.pairwise_append] at hA
  have hpw := List.pairwise_iff_getElem.mp hA.2.1.1
  intro a b hab
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · have := hpw a.val b.val (by rw [List.length_ofFn]; exact a.isLt)
      (by rw [List.length_ofFn]; exact b.isLt) hlt
    simpa [List.getElem_ofFn] using this

private theorem mergeBlockStreamsLoop_spec {β : Type} (d : ℕ)
    (A C : Array (PackedBlock d β))
    (hA : (blocksToList A.toList).Pairwise (fun x y => x.1 ≤ y.1))
    (hC : (blocksToList C.toList).Pairwise (fun x y => x.1 ≤ y.1)) :
    ∀ rem i j (cur : PackedBlock d β) (out : Array (PackedBlock d β)),
      (A.size - i) + (C.size - j) = rem →
      i ≤ A.size → j ≤ C.size →
      Monotone (Prod.fst ∘ cur) →
      (blocksToList out.toList).Pairwise (fun x y => x.1 ≤ y.1) →
      (∀ x ∈ blocksToList out.toList, ∀ y ∈ List.ofFn cur, x.1 ≤ y.1) →
      (∀ x ∈ blocksToList out.toList, ∀ y ∈ blocksToList (A.toList.drop i), x.1 ≤ y.1) →
      (∀ x ∈ blocksToList out.toList, ∀ y ∈ blocksToList (C.toList.drop j), x.1 ≤ y.1) →
      (∀ (hi : i < A.size) (hj : j < C.size) (t : Fin (arity d)),
        (cur t).1 ≤ max ((A[i]'hi) ⟨0, arity_pos d⟩).1 ((C[j]'hj) ⟨0, arity_pos d⟩).1) →
      let res := mergeBlockStreamsLoop d A C i j cur out
      res.val.size = out.size + 1 + (A.size - i) + (C.size - j) ∧
      (blocksToList res.val.toList).Perm
        (blocksToList out.toList ++ List.ofFn cur ++
          blocksToList (A.toList.drop i) ++ blocksToList (C.toList.drop j)) ∧
      (blocksToList res.val.toList).Pairwise (fun x y => x.1 ≤ y.1) ∧
      res.cost ≤ (2 * d + 6) * ((A.size - i) + (C.size - j)) + 2 := by
  intro rem
  induction rem with
  | zero =>
    intro i j cur out hrem hi hj hcur hout hox hoa hoc _
    have hi_eq : i = A.size := by omega
    have hj_eq : j = C.size := by omega
    subst hi_eq; subst hj_eq
    have hbody : mergeBlockStreamsLoop d A C A.size C.size cur out =
        CostM.charge 2 (out.push cur) := by
      conv_lhs => unfold mergeBlockStreamsLoop
      simp
    dsimp only
    rw [hbody, CostM.val_charge, CostM.cost_charge]
    have hdA : A.toList.drop A.size = [] := List.drop_eq_nil_of_le (by simp)
    have hdC : C.toList.drop C.size = [] := List.drop_eq_nil_of_le (by simp)
    rw [Array.size_push, Array.toList_push, blocksToList_append, hdA, hdC]
    simp only [blocksToList, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    refine ⟨by omega, List.Perm.refl _, ?_, by omega⟩
    exact List.pairwise_append.mpr ⟨hout, list_ofFn_pairwise_of_monotone hcur, hox⟩
  | succ rem ih =>
    intro i j cur out hrem hi hj hcur hout hox hoa hoc hinv
    have hstep_A : ∀ (hi_lt : i < A.size)
        (hcur_le_C : ∀ (hj_lt : j < C.size) (t : Fin (arity d)),
          (cur t).1 ≤ ((C[j]'hj_lt) ⟨0, arity_pos d⟩).1),
        let m := packedBitonicMergeWord d cur (A[i]'hi_lt)
        let lo := m.val.1
        let hiBlk := m.val.2
        let res := mergeBlockStreamsLoop d A C (i + 1) j hiBlk (out.push lo)
        res.val.size = out.size + 1 + (A.size - i) + (C.size - j) ∧
        (blocksToList res.val.toList).Perm
          (blocksToList out.toList ++ List.ofFn cur ++
            blocksToList (A.toList.drop i) ++ blocksToList (C.toList.drop j)) ∧
        (blocksToList res.val.toList).Pairwise (fun x y => x.1 ≤ y.1) ∧
        m.cost + (res.cost + 3) ≤ (2 * d + 6) * ((A.size - i) + (C.size - j)) + 2 := by
      intro hi_lt hcur_le_C
      obtain ⟨hmp, hmlo, hmhi, hmlh, hmcost⟩ :=
        packedBitonicMergeWord_spec d cur (A[i]'hi_lt) hcur (block_monotone_of_pairwise hA hi_lt)
      set lo := (packedBitonicMergeWord d cur (A[i]'hi_lt)).val.1
      set hiBlk := (packedBitonicMergeWord d cur (A[i]'hi_lt)).val.2
      have hdA : A.toList.drop i = A[i]'hi_lt :: A.toList.drop (i + 1) := by
        rw [← Array.getElem_toList, List.drop_eq_getElem_cons (by simpa using hi_lt)]
      have hlo_sub : ∀ y ∈ List.ofFn lo, y ∈ List.ofFn cur ∨ y ∈ List.ofFn (A[i]'hi_lt) :=
        fun y hy => List.mem_append.mp (hmp.subset (List.mem_append_left _ hy))
      have hhi_sub : ∀ y ∈ List.ofFn hiBlk, y ∈ List.ofFn cur ∨ y ∈ List.ofFn (A[i]'hi_lt) :=
        fun y hy => List.mem_append.mp (hmp.subset (List.mem_append_right _ hy))
      have hout' : (blocksToList (out.push lo).toList).Pairwise (fun x y => x.1 ≤ y.1) := by
        rw [Array.toList_push, blocksToList_append]
        simp only [blocksToList, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        refine List.pairwise_append.mpr
          ⟨hout, list_ofFn_pairwise_of_monotone hmlo, fun x hx y hy => ?_⟩
        rcases hlo_sub y hy with hy1 | hy2
        · exact hox x hx y hy1
        · exact hoa x hx y (by rw [hdA, blocksToList_cons]; exact List.mem_append_left _ hy2)
      have hox' : ∀ x ∈ blocksToList (out.push lo).toList, ∀ y ∈ List.ofFn hiBlk, x.1 ≤ y.1 := by
        intro x hx y hy
        rw [Array.toList_push, blocksToList_append] at hx
        simp only [blocksToList, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hx
        rcases List.mem_append.mp hx with hx1 | hx2
        · rcases hhi_sub y hy with hy1 | hy2
          · exact hox x hx1 y hy1
          · exact hoa x hx1 y (by rw [hdA, blocksToList_cons]; exact List.mem_append_left _ hy2)
        · obtain ⟨t1, rfl⟩ := List.mem_ofFn.mp hx2
          obtain ⟨t2, rfl⟩ := List.mem_ofFn.mp hy
          exact hmlh t1 t2
      have hoa' : ∀ x ∈ blocksToList (out.push lo).toList,
          ∀ y ∈ blocksToList (A.toList.drop (i + 1)), x.1 ≤ y.1 := by
        intro x hx y hy
        rw [Array.toList_push, blocksToList_append] at hx
        simp only [blocksToList, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hx
        rcases List.mem_append.mp hx with hx1 | hx2
        · exact hoa x hx1 y (by rw [hdA, blocksToList_cons]; exact List.mem_append_right _ hy)
        · by_cases hi1 : i + 1 < A.size
          · have hlo_le : ∀ t, (lo t).1 ≤ ((A[i + 1]'hi1) ⟨0, arity_pos d⟩).1 :=
              bitonic_lo_le_of_left_le
                (hmp.trans (List.perm_append_comm)) hmlh
                (fun t => block_all_le_next_of_pairwise hA hi1 t)
            obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hx2
            exact le_trans (hlo_le t) (head_le_all_drop_of_pairwise hA hi1 y hy)
          · have hnil : A.toList.drop (i + 1) = [] := List.drop_eq_nil_of_le (by simp; omega)
            rw [hnil] at hy; simp [blocksToList] at hy
      have hoc' : ∀ x ∈ blocksToList (out.push lo).toList,
          ∀ y ∈ blocksToList (C.toList.drop j), x.1 ≤ y.1 := by
        intro x hx y hy
        rw [Array.toList_push, blocksToList_append] at hx
        simp only [blocksToList, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hx
        rcases List.mem_append.mp hx with hx1 | hx2
        · exact hoc x hx1 y hy
        · by_cases hj1 : j < C.size
          · have hlo_le : ∀ t, (lo t).1 ≤ ((C[j]'hj1) ⟨0, arity_pos d⟩).1 :=
              bitonic_lo_le_of_left_le hmp hmlh (hcur_le_C hj1)
            obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hx2
            exact le_trans (hlo_le t) (head_le_all_drop_of_pairwise hC hj1 y hy)
          · have hnil : C.toList.drop j = [] := List.drop_eq_nil_of_le (by simp; omega)
            rw [hnil] at hy; simp [blocksToList] at hy
      have hinv' : ∀ (hi1 : i + 1 < A.size) (hj1 : j < C.size) (t : Fin (arity d)),
          (hiBlk t).1 ≤ max ((A[i + 1]'hi1) ⟨0, arity_pos d⟩).1
            ((C[j]'hj1) ⟨0, arity_pos d⟩).1 := by
        intro hi1 hj1 t
        rcases hhi_sub (hiBlk t) (List.mem_ofFn.mpr ⟨t, rfl⟩) with h1 | h2
        · obtain ⟨s, hs⟩ := List.mem_ofFn.mp h1
          rw [← hs]; exact le_trans (hcur_le_C hj1 s) (le_max_right _ _)
        · obtain ⟨s, hs⟩ := List.mem_ofFn.mp h2
          rw [← hs]; exact le_trans (block_all_le_next_of_pairwise hA hi1 s) (le_max_left _ _)
      obtain ⟨r1, r2, r3, r4⟩ := ih (i + 1) j hiBlk (out.push lo) (by omega) (by omega) hj
        hmhi hout' hox' hoa' hoc' hinv'
      refine ⟨by rw [r1, Array.size_push]; omega, ?_, r3, ?_⟩
      · refine r2.trans ?_
        have hbl_s : blocksToList [lo] = List.ofFn lo := by simp [blocksToList]
        rw [Array.toList_push, blocksToList_append, hbl_s, hdA, blocksToList_cons]
        simp only [List.append_assoc]
        refine List.Perm.append_left _ ?_
        have hassoc : List.ofFn lo ++ (List.ofFn hiBlk ++
            (blocksToList (A.toList.drop (i + 1)) ++ blocksToList (C.toList.drop j))) =
            (List.ofFn lo ++ List.ofFn hiBlk) ++
              (blocksToList (A.toList.drop (i + 1)) ++ blocksToList (C.toList.drop j)) := by
          simp [List.append_assoc]
        have hassoc2 : List.ofFn cur ++ (List.ofFn (A[i]'hi_lt) ++
            (blocksToList (A.toList.drop (i + 1)) ++ blocksToList (C.toList.drop j))) =
            (List.ofFn cur ++ List.ofFn (A[i]'hi_lt)) ++
              (blocksToList (A.toList.drop (i + 1)) ++ blocksToList (C.toList.drop j)) := by
          simp [List.append_assoc]
        rw [hassoc, hassoc2]
        exact hmp.append_right _
      · dsimp only [lo, hiBlk] at r4
        have hstep_m : (2 * d + 6) * (A.size - i + (C.size - j)) =
            (2 * d + 6) * (A.size - (i + 1) + (C.size - j)) + (2 * d + 6) := by
          have : A.size - i + (C.size - j) = A.size - (i + 1) + (C.size - j) + 1 := by omega
          rw [this]; ring
        omega
    have hstep_C : ∀ (hj_lt : j < C.size)
        (hcur_le_A : ∀ (hi_lt : i < A.size) (t : Fin (arity d)),
          (cur t).1 ≤ ((A[i]'hi_lt) ⟨0, arity_pos d⟩).1),
        let m := packedBitonicMergeWord d cur (C[j]'hj_lt)
        let lo := m.val.1
        let hiBlk := m.val.2
        let res := mergeBlockStreamsLoop d A C i (j + 1) hiBlk (out.push lo)
        res.val.size = out.size + 1 + (A.size - i) + (C.size - j) ∧
        (blocksToList res.val.toList).Perm
          (blocksToList out.toList ++ List.ofFn cur ++
            blocksToList (A.toList.drop i) ++ blocksToList (C.toList.drop j)) ∧
        (blocksToList res.val.toList).Pairwise (fun x y => x.1 ≤ y.1) ∧
        m.cost + (res.cost + 3) ≤ (2 * d + 6) * ((A.size - i) + (C.size - j)) + 2 := by
      intro hj_lt hcur_le_A
      obtain ⟨hmp, hmlo, hmhi, hmlh, hmcost⟩ :=
        packedBitonicMergeWord_spec d cur (C[j]'hj_lt) hcur (block_monotone_of_pairwise hC hj_lt)
      set lo := (packedBitonicMergeWord d cur (C[j]'hj_lt)).val.1
      set hiBlk := (packedBitonicMergeWord d cur (C[j]'hj_lt)).val.2
      have hdC : C.toList.drop j = C[j]'hj_lt :: C.toList.drop (j + 1) := by
        rw [← Array.getElem_toList, List.drop_eq_getElem_cons (by simpa using hj_lt)]
      have hlo_sub : ∀ y ∈ List.ofFn lo, y ∈ List.ofFn cur ∨ y ∈ List.ofFn (C[j]'hj_lt) :=
        fun y hy => List.mem_append.mp (hmp.subset (List.mem_append_left _ hy))
      have hhi_sub : ∀ y ∈ List.ofFn hiBlk, y ∈ List.ofFn cur ∨ y ∈ List.ofFn (C[j]'hj_lt) :=
        fun y hy => List.mem_append.mp (hmp.subset (List.mem_append_right _ hy))
      have hout' : (blocksToList (out.push lo).toList).Pairwise (fun x y => x.1 ≤ y.1) := by
        rw [Array.toList_push, blocksToList_append]
        simp only [blocksToList, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        refine List.pairwise_append.mpr
          ⟨hout, list_ofFn_pairwise_of_monotone hmlo, fun x hx y hy => ?_⟩
        rcases hlo_sub y hy with hy1 | hy2
        · exact hox x hx y hy1
        · exact hoc x hx y (by rw [hdC, blocksToList_cons]; exact List.mem_append_left _ hy2)
      have hox' : ∀ x ∈ blocksToList (out.push lo).toList, ∀ y ∈ List.ofFn hiBlk, x.1 ≤ y.1 := by
        intro x hx y hy
        rw [Array.toList_push, blocksToList_append] at hx
        simp only [blocksToList, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hx
        rcases List.mem_append.mp hx with hx1 | hx2
        · rcases hhi_sub y hy with hy1 | hy2
          · exact hox x hx1 y hy1
          · exact hoc x hx1 y (by rw [hdC, blocksToList_cons]; exact List.mem_append_left _ hy2)
        · obtain ⟨t1, rfl⟩ := List.mem_ofFn.mp hx2
          obtain ⟨t2, rfl⟩ := List.mem_ofFn.mp hy
          exact hmlh t1 t2
      have hoa' : ∀ x ∈ blocksToList (out.push lo).toList,
          ∀ y ∈ blocksToList (A.toList.drop i), x.1 ≤ y.1 := by
        intro x hx y hy
        rw [Array.toList_push, blocksToList_append] at hx
        simp only [blocksToList, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hx
        rcases List.mem_append.mp hx with hx1 | hx2
        · exact hoa x hx1 y hy
        · by_cases hi1 : i < A.size
          · have hlo_le : ∀ t, (lo t).1 ≤ ((A[i]'hi1) ⟨0, arity_pos d⟩).1 :=
              bitonic_lo_le_of_left_le hmp hmlh (hcur_le_A hi1)
            obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hx2
            exact le_trans (hlo_le t) (head_le_all_drop_of_pairwise hA hi1 y hy)
          · have hnil : A.toList.drop i = [] := List.drop_eq_nil_of_le (by simp; omega)
            rw [hnil] at hy; simp [blocksToList] at hy
      have hoc' : ∀ x ∈ blocksToList (out.push lo).toList,
          ∀ y ∈ blocksToList (C.toList.drop (j + 1)), x.1 ≤ y.1 := by
        intro x hx y hy
        rw [Array.toList_push, blocksToList_append] at hx
        simp only [blocksToList, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hx
        rcases List.mem_append.mp hx with hx1 | hx2
        · exact hoc x hx1 y (by rw [hdC, blocksToList_cons]; exact List.mem_append_right _ hy)
        · by_cases hj1 : j + 1 < C.size
          · have hlo_le : ∀ t, (lo t).1 ≤ ((C[j + 1]'hj1) ⟨0, arity_pos d⟩).1 :=
              bitonic_lo_le_of_left_le
                (hmp.trans (List.perm_append_comm)) hmlh
                (fun t => block_all_le_next_of_pairwise hC hj1 t)
            obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hx2
            exact le_trans (hlo_le t) (head_le_all_drop_of_pairwise hC hj1 y hy)
          · have hnil : C.toList.drop (j + 1) = [] := List.drop_eq_nil_of_le (by simp; omega)
            rw [hnil] at hy; simp [blocksToList] at hy
      have hinv' : ∀ (hi1 : i < A.size) (hj1 : j + 1 < C.size) (t : Fin (arity d)),
          (hiBlk t).1 ≤ max ((A[i]'hi1) ⟨0, arity_pos d⟩).1
            ((C[j + 1]'hj1) ⟨0, arity_pos d⟩).1 := by
        intro hi1 hj1 t
        rcases hhi_sub (hiBlk t) (List.mem_ofFn.mpr ⟨t, rfl⟩) with h1 | h2
        · obtain ⟨s, hs⟩ := List.mem_ofFn.mp h1
          rw [← hs]; exact le_trans (hcur_le_A hi1 s) (le_max_left _ _)
        · obtain ⟨s, hs⟩ := List.mem_ofFn.mp h2
          rw [← hs]; exact le_trans (block_all_le_next_of_pairwise hC hj1 s) (le_max_right _ _)
      obtain ⟨r1, r2, r3, r4⟩ := ih i (j + 1) hiBlk (out.push lo) (by omega) hi (by omega)
        hmhi hout' hox' hoa' hoc' hinv'
      refine ⟨by rw [r1, Array.size_push]; omega, ?_, r3, ?_⟩
      · refine r2.trans ?_
        have hbl_s : blocksToList [lo] = List.ofFn lo := by simp [blocksToList]
        rw [Array.toList_push, blocksToList_append, hbl_s, hdC, blocksToList_cons]
        simp only [List.append_assoc]
        refine List.Perm.append_left _ ?_
        have hperm1 : (List.ofFn lo ++ List.ofFn hiBlk ++ blocksToList (A.toList.drop i) ++
            blocksToList (C.toList.drop (j + 1))).Perm
            (List.ofFn cur ++ List.ofFn (C[j]'hj_lt) ++ blocksToList (A.toList.drop i) ++
              blocksToList (C.toList.drop (j + 1))) :=
          (hmp.append_right _).append_right _
        have hperm2 : (List.ofFn cur ++ List.ofFn (C[j]'hj_lt) ++ blocksToList (A.toList.drop i) ++
            blocksToList (C.toList.drop (j + 1))).Perm
            (List.ofFn cur ++ blocksToList (A.toList.drop i) ++ List.ofFn (C[j]'hj_lt) ++
              blocksToList (C.toList.drop (j + 1))) := by
          simp only [List.append_assoc]
          refine List.Perm.append_left _ ?_
          have hsw : (List.ofFn (C[j]'hj_lt) ++ blocksToList (A.toList.drop i)).Perm
              (blocksToList (A.toList.drop i) ++ List.ofFn (C[j]'hj_lt)) := List.perm_append_comm
          have hsw' := hsw.append_right (blocksToList (C.toList.drop (j + 1)))
          simpa [List.append_assoc] using hsw'
        simpa [List.append_assoc] using hperm1.trans hperm2
      · dsimp only [lo, hiBlk] at r4
        have hstep_m : (2 * d + 6) * (A.size - i + (C.size - j)) =
            (2 * d + 6) * (A.size - i + (C.size - (j + 1))) + (2 * d + 6) := by
          have : A.size - i + (C.size - j) = A.size - i + (C.size - (j + 1)) + 1 := by omega
          rw [this]; ring
        omega
    by_cases hi_lt : i < A.size
    · by_cases hj_lt : j < C.size
      · by_cases hcmp : ((A[i]'hi_lt) ⟨0, arity_pos d⟩).1 ≤ ((C[j]'hj_lt) ⟨0, arity_pos d⟩).1
        · have hbody : mergeBlockStreamsLoop d A C i j cur out =
              (packedBitonicMergeWord d cur (A[i]'hi_lt)).bind fun (lo, hiBlk) =>
                (mergeBlockStreamsLoop d A C (i + 1) j hiBlk (out.push lo)).bind fun ans =>
                  CostM.charge 3 ans := by
            conv_lhs => unfold mergeBlockStreamsLoop
            simp only [hi_lt, hj_lt, hcmp, ↓reduceDIte, ↓reduceIte]
          dsimp only; rw [hbody]
          simp only [CostM.val_bind, CostM.cost_bind, CostM.val_charge, CostM.cost_charge]
          exact hstep_A hi_lt (fun _ t => by
            have := hinv hi_lt hj_lt t; omega)
        · have hbody : mergeBlockStreamsLoop d A C i j cur out =
              (packedBitonicMergeWord d cur (C[j]'hj_lt)).bind fun (lo, hiBlk) =>
                (mergeBlockStreamsLoop d A C i (j + 1) hiBlk (out.push lo)).bind fun ans =>
                  CostM.charge 3 ans := by
            conv_lhs => unfold mergeBlockStreamsLoop
            simp only [hi_lt, hj_lt, hcmp, ↓reduceDIte, ↓reduceIte]
          dsimp only; rw [hbody]
          simp only [CostM.val_bind, CostM.cost_bind, CostM.val_charge, CostM.cost_charge]
          exact hstep_C hj_lt (fun _ t => by
            have := hinv hi_lt hj_lt t; omega)
      · have hbody : mergeBlockStreamsLoop d A C i j cur out =
            (packedBitonicMergeWord d cur (A[i]'hi_lt)).bind fun (lo, hiBlk) =>
              (mergeBlockStreamsLoop d A C (i + 1) j hiBlk (out.push lo)).bind fun ans =>
                CostM.charge 3 ans := by
          conv_lhs => unfold mergeBlockStreamsLoop
          simp only [hi_lt, hj_lt, ↓reduceDIte]
        dsimp only; rw [hbody]
        simp only [CostM.val_bind, CostM.cost_bind, CostM.val_charge, CostM.cost_charge]
        exact hstep_A hi_lt (fun h => absurd h hj_lt)
    · have hj_lt : j < C.size := by omega
      have hbody : mergeBlockStreamsLoop d A C i j cur out =
          (packedBitonicMergeWord d cur (C[j]'hj_lt)).bind fun (lo, hiBlk) =>
            (mergeBlockStreamsLoop d A C i (j + 1) hiBlk (out.push lo)).bind fun ans =>
              CostM.charge 3 ans := by
        conv_lhs => unfold mergeBlockStreamsLoop
        simp only [hi_lt, hj_lt, ↓reduceDIte]
      dsimp only; rw [hbody]
      simp only [CostM.val_bind, CostM.cost_bind, CostM.val_charge, CostM.cost_charge]
      exact hstep_C hj_lt (fun h => absurd h hi_lt)

private def mergeBlockStreams {β : Type} (d : ℕ) (A C : Array (PackedBlock d β)) :
    CostM (Array (PackedBlock d β)) :=
  if hA : A.size = 0 then CostM.charge 1 C
  else if C.size = 0 then CostM.charge 1 A
  else mergeBlockStreamsLoop d A C 1 0 (A[0]'(Nat.pos_of_ne_zero hA)) #[]

private theorem mergeBlockStreams_spec {β : Type} (d : ℕ) (A C : Array (PackedBlock d β))
    (hA : (blocksToList A.toList).Pairwise (fun x y => x.1 ≤ y.1))
    (hC : (blocksToList C.toList).Pairwise (fun x y => x.1 ≤ y.1)) :
    let res := mergeBlockStreams d A C
    res.val.size = A.size + C.size ∧
    (blocksToList res.val.toList).Perm (blocksToList A.toList ++ blocksToList C.toList) ∧
    (blocksToList res.val.toList).Pairwise (fun x y => x.1 ≤ y.1) ∧
    res.cost ≤ (2 * d + 6) * (A.size + C.size) + 2 := by
  unfold mergeBlockStreams
  by_cases hA0 : A.size = 0
  · simp only [hA0, ↓reduceDIte, CostM.val_charge, CostM.cost_charge]
    have hAnil : A.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using hA0)
    rw [hAnil]
    simp only [blocksToList, List.flatMap_nil, List.nil_append]
    exact ⟨by omega, List.Perm.refl _, hC, by omega⟩
  · by_cases hC0 : C.size = 0
    · simp only [hA0, hC0, ↓reduceDIte, ↓reduceIte, CostM.val_charge, CostM.cost_charge]
      have hCnil : C.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using hC0)
      rw [hCnil]
      simp only [blocksToList, List.flatMap_nil, List.append_nil]
      exact ⟨by omega, List.Perm.refl _, hA, by omega⟩
    · simp only [hA0, hC0, ↓reduceDIte, ↓reduceIte]
      have hApos : 0 < A.size := Nat.pos_of_ne_zero hA0
      obtain ⟨r1, r2, r3, r4⟩ := mergeBlockStreamsLoop_spec d A C hA hC
        ((A.size - 1) + (C.size - 0)) 1 0 (A[0]'hApos) #[] rfl (by omega) (Nat.zero_le _)
        (block_monotone_of_pairwise hA hApos) List.Pairwise.nil
        (by simp [blocksToList]) (by simp [blocksToList]) (by simp [blocksToList])
        (fun hi1 _ t => le_trans (block_all_le_next_of_pairwise hA hi1 t) (le_max_left _ _))
      refine ⟨by simp at r1; omega, ?_, r3, ?_⟩
      · simp only [blocksToList, List.flatMap_nil, List.nil_append,
          List.drop_zero] at r2
        have hAcons : A.toList = A[0]'hApos :: A.toList.drop 1 := by
          have := List.drop_eq_getElem_cons (l := A.toList) (i := 0) (by simpa using hApos)
          simpa using this
        rw [hAcons, blocksToList_cons]
        simpa [blocksToList, List.append_assoc] using r2
      · have hle : (A.size - 1) + (C.size - 0) ≤ A.size + C.size := by omega
        have := Nat.mul_le_mul_left (2 * d + 6) hle
        omega

/-- Binary merge sort over an array of packed `B = 2^d`-item blocks. -/
private def mergeSortBlocks {β : Type} (d : ℕ) (bs : Array (PackedBlock d β)) :
    CostM (Array (PackedBlock d β)) :=
  if h0 : bs.size = 0 then
    CostM.charge 1 #[]
  else if h1 : bs.size = 1 then
    (packedBitonicSortWord d (bs[0]'(by omega))).bind fun s => CostM.charge 1 #[s]
  else
    let mid := bs.size / 2
    let l := bs.extract 0 mid
    let r := bs.extract mid bs.size
    (mergeSortBlocks d l).bind fun sl =>
      (mergeSortBlocks d r).bind fun sr =>
        (mergeBlockStreams d sl sr).bind fun out => CostM.charge (bs.size + 2) out
termination_by bs.size
decreasing_by
  all_goals
    simp only [Array.size_extract]
    omega

private theorem array_extract_append_toList {α : Type} (a : Array α) {mid : ℕ}
    (hmid : mid ≤ a.size) :
    (a.extract 0 mid).toList ++ (a.extract mid a.size).toList = a.toList := by
  apply List.ext_getElem
  · simp; omega
  · intro i hi1 hi2
    simp only [List.length_append, Array.length_toList, Array.size_extract] at hi1 hi2
    by_cases h : i < mid
    · rw [List.getElem_append_left (by simp; omega), Array.getElem_toList, Array.getElem_extract,
        Array.getElem_toList]
      simp
    · rw [List.getElem_append_right (by simp; omega), Array.getElem_toList, Array.getElem_extract,
        Array.getElem_toList]
      congr 1; simp; omega

private theorem mergeSortBlocks_spec {β : Type} (d : ℕ) (bs : Array (PackedBlock d β)) :
    let res := mergeSortBlocks d bs
    res.val.size = bs.size ∧
    (blocksToList res.val.toList).Perm (blocksToList bs.toList) ∧
    (blocksToList res.val.toList).Pairwise (fun x y => x.1 ≤ y.1) ∧
    res.cost ≤ bs.size * ((2 * d + 12) * clog2 bs.size + d * (d + 1) + 4) + 1 := by
  induction hn : bs.size using Nat.strong_induction_on generalizing bs with
  | ind n ih =>
    subst hn
    by_cases h0 : bs.size = 0
    · have hbody : mergeSortBlocks d bs = CostM.charge 1 #[] := by
        conv_lhs => unfold mergeSortBlocks
        simp only [h0, ↓reduceDIte]
      dsimp only; rw [hbody, CostM.val_charge, CostM.cost_charge]
      have hnil : bs.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using h0)
      rw [hnil]; simp only [blocksToList, List.flatMap_nil, Array.size_empty]
      exact ⟨by omega, List.Perm.refl _, List.Pairwise.nil, by omega⟩
    · by_cases h1 : bs.size = 1
      · have hbody : mergeSortBlocks d bs =
            (packedBitonicSortWord d (bs[0]'(by omega))).bind fun s => CostM.charge 1 #[s] := by
          conv_lhs => unfold mergeSortBlocks
          simp only [h0, ↓reduceDIte]
          simp only [h1, ↓reduceDIte]
        dsimp only; rw [hbody]
        simp only [CostM.val_bind, CostM.cost_bind, CostM.val_charge, CostM.cost_charge]
        obtain ⟨hsp, hsm, hsc⟩ := packedBitonicSortWord_spec d (bs[0]'(by omega))
        have hlist : bs.toList = [bs[0]'(by omega)] := by
          apply List.ext_getElem
          · simp [h1]
          · intro i hi1 hi2
            have hi0 : i = 0 := by simp at hi2; omega
            subst hi0; simp
        refine ⟨by simp [h1], ?_, ?_, ?_⟩
        · rw [hlist]; simpa [blocksToList] using hsp
        · simpa [blocksToList] using list_ofFn_pairwise_of_monotone hsm
        · have hge1 : 1 * ((2 * d + 12) * clog2 bs.size + d * (d + 1) + 4) =
              bs.size * ((2 * d + 12) * clog2 bs.size + d * (d + 1) + 4) := by rw [h1]
          omega
      · have hge2 : 2 ≤ bs.size := by omega
        set mid := bs.size / 2
        have hbody : mergeSortBlocks d bs =
            (mergeSortBlocks d (bs.extract 0 mid)).bind fun sl =>
              (mergeSortBlocks d (bs.extract mid bs.size)).bind fun sr =>
                (mergeBlockStreams d sl sr).bind fun out => CostM.charge (bs.size + 2) out := by
          conv_lhs => unfold mergeSortBlocks
          simp only [h0, h1, ↓reduceDIte]; rfl
        dsimp only; rw [hbody]
        simp only [CostM.val_bind, CostM.cost_bind, CostM.val_charge, CostM.cost_charge]
        set l := bs.extract 0 mid
        set r := bs.extract mid bs.size
        have hl_sz : l.size = mid := by simp [l, mid]; omega
        have hr_sz : r.size = bs.size - mid := by simp [r, mid]
        obtain ⟨hsl_sz, hsl_p, hsl_pw, hsl_c⟩ := ih l.size (by omega) l rfl
        obtain ⟨hsr_sz, hsr_p, hsr_pw, hsr_c⟩ := ih r.size (by omega) r rfl
        obtain ⟨hm_sz, hm_p, hm_pw, hm_c⟩ :=
          mergeBlockStreams_spec d (mergeSortBlocks d l).val (mergeSortBlocks d r).val
            hsl_pw hsr_pw
        refine ⟨by omega, ?_, hm_pw, ?_⟩
        · refine hm_p.trans ((hsl_p.append hsr_p).trans ?_)
          rw [← blocksToList_append, array_extract_append_toList bs (by omega)]
        · have hlog_l : clog2 l.size + 1 ≤ clog2 bs.size :=
            le_trans (Nat.add_le_add_right (clog2_mono (by omega)) 1) (clog2_half_add_one hge2)
          have hlog_r : clog2 r.size + 1 ≤ clog2 bs.size :=
            le_trans (Nat.add_le_add_right (clog2_mono (by omega)) 1) (clog2_half_add_one hge2)
          have hsum_lr : l.size + r.size = bs.size := by omega
          have hl_b : l.size * ((2 * d + 12) * clog2 l.size + d * (d + 1) + 4) +
              l.size * (2 * d + 12) ≤
              l.size * ((2 * d + 12) * clog2 bs.size + d * (d + 1) + 4) := by
            have h1 := Nat.mul_le_mul_left (2 * d + 12) hlog_l
            have h2 : (2 * d + 12) * clog2 l.size + d * (d + 1) + 4 + (2 * d + 12) ≤
                (2 * d + 12) * clog2 bs.size + d * (d + 1) + 4 := by
              have : (2 * d + 12) * (clog2 l.size + 1) =
                  (2 * d + 12) * clog2 l.size + (2 * d + 12) := by ring
              omega
            have h3 := Nat.mul_le_mul_left l.size h2
            have h4 : l.size * ((2 * d + 12) * clog2 l.size + d * (d + 1) + 4 + (2 * d + 12)) =
                l.size * ((2 * d + 12) * clog2 l.size + d * (d + 1) + 4) +
                  l.size * (2 * d + 12) := by ring
            omega
          have hr_b : r.size * ((2 * d + 12) * clog2 r.size + d * (d + 1) + 4) +
              r.size * (2 * d + 12) ≤
              r.size * ((2 * d + 12) * clog2 bs.size + d * (d + 1) + 4) := by
            have h1 := Nat.mul_le_mul_left (2 * d + 12) hlog_r
            have h2 : (2 * d + 12) * clog2 r.size + d * (d + 1) + 4 + (2 * d + 12) ≤
                (2 * d + 12) * clog2 bs.size + d * (d + 1) + 4 := by
              have : (2 * d + 12) * (clog2 r.size + 1) =
                  (2 * d + 12) * clog2 r.size + (2 * d + 12) := by ring
              omega
            have h3 := Nat.mul_le_mul_left r.size h2
            have h4 : r.size * ((2 * d + 12) * clog2 r.size + d * (d + 1) + 4 + (2 * d + 12)) =
                r.size * ((2 * d + 12) * clog2 r.size + d * (d + 1) + 4) +
                  r.size * (2 * d + 12) := by ring
            omega
          have hdist :
              l.size * ((2 * d + 12) * clog2 bs.size + d * (d + 1) + 4) +
                r.size * ((2 * d + 12) * clog2 bs.size + d * (d + 1) + 4) =
              bs.size * ((2 * d + 12) * clog2 bs.size + d * (d + 1) + 4) := by
            rw [← hsum_lr]; ring
          have hlin : l.size * (2 * d + 12) + r.size * (2 * d + 12) =
              (2 * d + 6) * bs.size + 6 * bs.size := by
            rw [← hsum_lr]; ring
          have hm_c' : (mergeBlockStreams d (mergeSortBlocks d l).val
              (mergeSortBlocks d r).val).cost ≤ (2 * d + 6) * bs.size + 2 := by
            rw [hsl_sz, hsr_sz, hsum_lr] at hm_c; exact hm_c
          omega

/-- Compute the strict upper sentinel key `1 + max_i items[i].1` in `O(items.size)` steps. -/
private def maxKeyLoop {β : Type} (items : Array (ℕ × β)) (i cur : ℕ) : CostM ℕ :=
  if h : i < items.size then
    (maxKeyLoop items (i + 1) (max cur (items[i]'h).1)).bind fun ans => CostM.charge 2 ans
  else
    CostM.charge 1 cur
termination_by items.size - i

private theorem maxKeyLoop_spec {β : Type} (items : Array (ℕ × β)) :
    ∀ i cur, i ≤ items.size →
      let res := maxKeyLoop items i cur
      cur ≤ res.val ∧
      (∀ j (hj : j < items.size), i ≤ j → (items[j]'hj).1 ≤ res.val) ∧
      res.cost ≤ 2 * (items.size - i) + 1 := by
  intro i
  induction hrem : items.size - i generalizing i with
  | zero =>
    intro cur hi
    have heq : i = items.size := by omega
    subst heq
    unfold maxKeyLoop
    simp only [lt_irrefl, ↓reduceDIte, CostM.val_charge, CostM.cost_charge]
    exact ⟨le_rfl, fun _ hj hij => by omega, by omega⟩
  | succ rem ih =>
    intro cur hi
    have hilt : i < items.size := by omega
    have hbody : maxKeyLoop items i cur =
        (maxKeyLoop items (i + 1) (max cur (items[i]'hilt).1)).bind fun ans =>
          CostM.charge 2 ans := by
      conv_lhs => unfold maxKeyLoop
      simp only [hilt, ↓reduceDIte]
    dsimp only; rw [hbody]
    simp only [CostM.val_bind, CostM.cost_bind, CostM.val_charge, CostM.cost_charge]
    obtain ⟨h1, h2, h3⟩ := ih (i + 1) (by omega) (max cur (items[i]'hilt).1) (by omega)
    refine ⟨le_trans (le_max_left _ _) h1, fun j hj hij => ?_, by omega⟩
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_trans (le_max_right _ _) h1
    · exact h2 j hj (by omega)

/-- SWAR-packed bitonic merge sort of `items : Array (ℕ × β)` using block size
`B = Cslib.BitonicSort.arity d = 2 ^ d` (packing `B` items per word). -/
def packedBitonicMergeSort {β : Type} [Inhabited β] (d : ℕ) (items : Array (ℕ × β)) :
    CostM (Array (ℕ × β)) :=
  if items.size = 0 then
    CostM.charge 1 #[]
  else
    let B := arity d
    let numBlocks := (items.size + B - 1) / B
    (maxKeyLoop items 0 0).bind fun maxK =>
      let sentinel : ℕ × β := (maxK + 1, default)
      let blocks : Array (PackedBlock d β) :=
        Array.ofFn fun (b : Fin numBlocks) =>
          fun (t : Fin (arity d)) =>
            let idx := b.val * B + t.val
            if h : idx < items.size then items[idx]'h else sentinel
      (CostM.charge (items.size + numBlocks + 1) blocks).bind fun bs =>
        (mergeSortBlocks d bs).bind fun sortedBs =>
          let flat := (blocksToList sortedBs.toList).take items.size
          CostM.charge (items.size + numBlocks + 1) flat.toArray

/-- Exact deterministic specification of `packedBitonicMergeSort` (`Perm`, `Pairwise (≤)`,
and exact SWAR block-merge cost). -/
theorem packedBitonicMergeSort_spec {β : Type} [Inhabited β] (d : ℕ) (items : Array (ℕ × β)) :
    let res := packedBitonicMergeSort d items
    let B := arity d
    let k := (items.size + B - 1) / B
    res.val.size = items.size ∧
    res.val.toList.Perm items.toList ∧
    res.val.toList.Pairwise (fun a b => a.1 ≤ b.1) ∧
    res.cost ≤ 4 * items.size + 2 * k +
      k * ((2 * d + 12) * clog2 k + d * (d + 1) + 4) + 5 := by
  unfold packedBitonicMergeSort
  by_cases h0 : items.size = 0
  · simp only [h0, ↓reduceIte, CostM.val_charge, CostM.cost_charge, Array.size_empty,
      Array.toList_empty]
    have hnil : items.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using h0)
    rw [hnil]
    exact ⟨trivial, List.Perm.refl _, List.Pairwise.nil, by omega⟩
  · simp only [h0, ↓reduceIte, CostM.val_bind, CostM.cost_bind, CostM.val_charge,
      CostM.cost_charge, List.size_toArray, List.toList_toArray]
    set B := arity d
    have hBpos : 0 < B := arity_pos d
    set k := (items.size + B - 1) / B
    have hkB_ge : items.size ≤ k * B := by
      have hdiv := Nat.div_add_mod (items.size + B - 1) B
      have hmod := Nat.mod_lt (items.size + B - 1) hBpos
      rw [Nat.mul_comm] at hdiv
      dsimp only [k]; omega
    obtain ⟨_, hmax_ge, hmax_cost⟩ := maxKeyLoop_spec items 0 0 (Nat.zero_le _)
    set maxK := (maxKeyLoop items 0 0).val
    set sentinel : ℕ × β := (maxK + 1, default)
    set blocks : Array (PackedBlock d β) :=
      Array.ofFn fun (b : Fin k) =>
        fun (t : Fin (arity d)) =>
          let idx := b.val * B + t.val
          if h : idx < items.size then items[idx]'h else sentinel
    have hbs_sz : blocks.size = k := Array.size_ofFn
    have hflat_eq : blocksToList blocks.toList =
        items.toList ++ List.replicate (k * B - items.size) sentinel := by
      have hlen_bl : (blocksToList blocks.toList).length = k * B := by
        have hlen_map : ∀ (L : List (PackedBlock d β)), (blocksToList L).length = L.length * B := by
          intro L
          induction L with
          | nil => simp [blocksToList]
          | cons b bs ihL =>
            rw [blocksToList_cons, List.length_append, List.length_ofFn, ihL, List.length_cons]
            change B + bs.length * B = (bs.length + 1) * B
            ring
        rw [hlen_map, Array.length_toList, hbs_sz]
      apply List.ext_getElem
      · simp [hlen_bl]; omega
      · intro idx hi1 hi2
        have hidx_lt : idx < k * B := by omega
        have hq : idx / B < k := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
        have hr : idx % B < B := Nat.mod_lt idx hBpos
        have hget_bl : (blocksToList blocks.toList)[idx]'hi1 =
            (blocks[idx / B]'(hbs_sz.symm ▸ hq)) ⟨idx % B, hr⟩ := by
          have hgen : ∀ (L : List (PackedBlock d β)) (m : ℕ)
              (hm : m < (blocksToList L).length) (hmq : m / B < L.length),
              (blocksToList L)[m]'hm = (L[m / B]'hmq) ⟨m % B, Nat.mod_lt m hBpos⟩ := by
            intro L
            induction L with
            | nil => intro m hm; simp [blocksToList] at hm
            | cons x xs ihL =>
              intro m hm hmq
              have hm'0 : m < (List.ofFn x ++ blocksToList xs).length := by
                simpa [blocksToList_cons] using hm
              change (List.ofFn x ++ blocksToList xs)[m]'hm'0 = _
              by_cases hmB : m < B
              · rw [List.getElem_append_left (by rw [List.length_ofFn]; exact hmB),
                  List.getElem_ofFn]
                have hdiv0 : m / B = 0 := Nat.div_eq_of_lt hmB
                have hmod : m % B = m := Nat.mod_eq_of_lt hmB
                have hget : (x :: xs)[m / B]'hmq = x := by
                  simp only [hdiv0, List.getElem_cons_zero]
                rw [hget]
                congr 1; ext; exact hmod.symm
              · rw [List.getElem_append_right (by rw [List.length_ofFn]; omega)]
                have hm' : m - B < (blocksToList xs).length := by
                  rw [List.length_append, List.length_ofFn] at hm'0; omega
                have hdiv_s : m / B = (m - B) / B + 1 := by
                  have hge : B ≤ m := by omega
                  rw [Nat.div_eq_sub_div hBpos hge]
                have hmod_s : m % B = (m - B) % B := by
                  have hge : B ≤ m := by omega
                  rw [Nat.mod_eq_sub_mod hge]
                have hmq' : (m - B) / B < xs.length := by
                  rw [List.length_cons] at hmq; omega
                have h1 := ihL (m - B) hm' hmq'
                have hlen_fn : (List.ofFn x).length = B := List.length_ofFn
                simp only [hlen_fn]
                rw [h1]
                have hget : (x :: xs)[m / B]'hmq = xs[(m - B) / B]'hmq' := by
                  simp only [hdiv_s, List.getElem_cons_succ]
                rw [hget]
                exact congrArg (xs[(m - B) / B]'hmq') (Fin.ext hmod_s.symm)
          have hq' : idx / B < blocks.toList.length := by rw [Array.length_toList, hbs_sz]; exact hq
          have := hgen blocks.toList idx hi1 hq'
          simpa [Array.getElem_toList] using this
        rw [hget_bl]
        have hblk_get : (blocks[idx / B]'(hbs_sz.symm ▸ hq)) ⟨idx % B, hr⟩ =
            if h : (idx / B) * B + idx % B < items.size then items[(idx / B) * B + idx % B]'h
            else sentinel := by
          simp [blocks]
        have hdm : (idx / B) * B + idx % B = idx := by
          rw [Nat.mul_comm]; exact Nat.div_add_mod idx B
        rw [hblk_get]
        simp only [hdm]
        by_cases hlt : idx < items.size
        · simp only [hlt, ↓reduceDIte]
          rw [List.getElem_append_left (by simpa using hlt), Array.getElem_toList]
        · simp only [hlt, ↓reduceDIte]
          rw [List.getElem_append_right (by simpa using (show items.size ≤ idx by omega)),
            List.getElem_replicate]
    obtain ⟨hsm_sz, hsm_perm, hsm_pw, hsm_cost⟩ := mergeSortBlocks_spec d blocks
    set flat := blocksToList (mergeSortBlocks d blocks).val.toList
    have hflat_perm : flat.Perm (items.toList ++ List.replicate (k * B - items.size) sentinel) := by
      rw [← hflat_eq]; exact hsm_perm
    have hflat_len : flat.length = k * B := by
      rw [hflat_perm.length_eq, List.length_append, Array.length_toList, List.length_replicate]
      omega
    have hlt_sent : ∀ x ∈ items.toList, x.1 < sentinel.1 := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
      have := hmax_ge j (by simpa using hj) (Nat.zero_le _)
      simp only [Array.getElem_toList, sentinel]
      omega
    have hdrop_sent : ∀ x ∈ flat.drop items.size, x = sentinel := by
      intro x hx
      have hmem_flat : x ∈ flat := List.mem_of_mem_drop hx
      rcases List.mem_append.mp (hflat_perm.subset hmem_flat) with hx_it | hx_rep
      · exfalso
        have hlt_x : x.1 < sentinel.1 := hlt_sent x hx_it
        obtain ⟨t, ht, htx⟩ := List.mem_iff_getElem.mp hx
        have ht_flat : items.size + t < flat.length := by rw [List.length_drop] at ht; omega
        have hget_t : flat[items.size + t]'ht_flat = x := by
          rw [← htx, List.getElem_drop]
        let p : ℕ × β → Bool := fun z => decide (z.1 < sentinel.1)
        have hcnt_all : (flat.filter p).length = items.size := by
          rw [(hflat_perm.filter p).length_eq, List.filter_append, List.length_append]
          have h1 : items.toList.filter p = items.toList := by
            rw [List.filter_eq_self]
            intro z hz; simp [p, hlt_sent z hz]
          have h2 : (List.replicate (k * B - items.size) sentinel).filter p = [] := by
            rw [List.filter_eq_nil_iff]
            intro z hz
            have hz' := List.eq_of_mem_replicate hz
            subst hz'; simp [p]
          rw [h1, h2, List.length_nil, Array.length_toList, Nat.add_zero]
        have hpw_get := List.pairwise_iff_getElem.mp hsm_pw
        have htake_all : (flat.take (items.size + t + 1)).filter p =
            flat.take (items.size + t + 1) := by
          rw [List.filter_eq_self]
          intro z hz
          obtain ⟨u, hu, rfl⟩ := List.mem_iff_getElem.mp hz
          rw [List.length_take] at hu
          rw [List.getElem_take]
          have hle_x : (flat[u]'(by omega)).1 ≤ x.1 := by
            rw [← hget_t]
            rcases eq_or_lt_of_le (show u ≤ items.size + t by omega) with rfl | hlt_u
            · exact le_rfl
            · exact hpw_get u (items.size + t) (by omega) ht_flat hlt_u
          simp [p]; omega
        have hsub_len : (flat.take (items.size + t + 1)).length ≤ (flat.filter p).length := by
          have hsp : flat = flat.take (items.size + t + 1) ++ flat.drop (items.size + t + 1) :=
            (List.take_append_drop _ _).symm
          conv_rhs => rw [hsp, List.filter_append, List.length_append, htake_all]
          omega
        rw [List.length_take, hcnt_all] at hsub_len
        omega
      · exact List.eq_of_mem_replicate hx_rep
    have hdrop_eq : flat.drop items.size = List.replicate (k * B - items.size) sentinel := by
      apply List.ext_getElem
      · rw [List.length_drop, hflat_len, List.length_replicate]
      · intro i hi1 hi2
        rw [List.getElem_replicate]
        exact hdrop_sent _ (List.getElem_mem hi1)
    have htake_perm : (flat.take items.size).Perm items.toList := by
      have h1 : (flat.take items.size ++ List.replicate (k * B - items.size) sentinel).Perm
          (items.toList ++ List.replicate (k * B - items.size) sentinel) := by
        conv_lhs => rw [← hdrop_eq, List.take_append_drop]
        exact hflat_perm
      exact (List.perm_append_right_iff _).mp h1
    have htake_pw : (flat.take items.size).Pairwise (fun a b => a.1 ≤ b.1) :=
      hsm_pw.sublist (List.take_sublist _ _)
    refine ⟨by rw [List.length_take, hflat_len]; omega, htake_perm, htake_pw, ?_⟩
    rw [hbs_sz] at hsm_cost
    omega

end Papers.arxiv_2508_05124
