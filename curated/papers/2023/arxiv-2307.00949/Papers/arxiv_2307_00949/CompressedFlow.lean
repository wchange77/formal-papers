module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gunther Bidlingmaier, "Greedy
   Minimum-Energy Scheduling", arXiv:2307.00949, https://arxiv.org/abs/2307.00949. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.MaxFlow.Basic
public import Mathlib.Data.Fintype.Sum
public import Papers.arxiv_2307_00949.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Interval-Compressed Flow Network (`arXiv:2307.00949`, Section 6)

Formalizes the compressed `O(n)`-node flow network of Section 6 (`main.tex:748–756`) on the
canonical upstream carrier `Cslib.Algorithms.Lean.MaxFlow.Network`:

- `boundChangePoints`: set of time slots where processor bounds `(l, u)` change.
- `splitPoints` and `intervalCount`: partition of `{0, ..., d}` into `K` homogeneous time
  intervals induced by release times, deadlines + 1, and bound-change points.
- `CompressedVertex` and `compressedFlowNetwork`: compressed flow network with
  `3 + n + K ≤ 4 + 3 * n + |boundChangePoints|` vertices (so `≤ 5 * n + 6` whenever there are
  at most `2 * n + 2` bound-change points).
- `compressedFlowNetwork_feasible_iff`: `BoundedInstanceFeasible I l u` holds iff
  `∑ t, l t ≤ P` and `compressedFlowNetwork I l u` admits a maximum flow of value `P`,
  proved via McNaughton's wrap-around schedule extraction inside each homogeneous interval.

## Main definitions

- `boundChangePoints`: discontinuity slots of `(l, u)`.
- `splitPoints`, `intervalCount`, `intervalLo`, `intervalHi`, `intervalLen`, `intervalFinset`:
  homogeneous interval decomposition of `{0, ..., d}`.
- `CompressedVertex`, `compressedFlowNetwork`: compressed `Cslib.Algorithms.Lean.MaxFlow.Network`.

## Main results

- `card_compressedVertex_le`: exact node-count bound
  `Fintype.card (CompressedVertex J (intervalCount I l u)) ≤ 4 + 3 * n + |boundChangePoints|`.
- `compressedFlowNetwork_feasible_iff`: equivalence between bounded schedule feasibility and
  maximum flow value `P` in `compressedFlowNetwork I l u`.

## References

* Gunther Bidlingmaier, *Greedy Minimum-Energy Scheduling*, `arXiv:2307.00949`.
-/

public section

namespace Papers.arxiv_2307_00949

open Cslib.Algorithms.Lean.MaxFlow

/-! ### Homogeneous Interval Partition (`main.tex:749–755`) -/

/-- Set of positive time slots where lower or upper processor bounds `(l, u)` change value. -/
def boundChangePoints {d : ℕ} (l u : Fin (d + 1) → ℕ) : Finset (Fin (d + 1)) :=
  Finset.univ.filter fun t ↦
    ∃ h : 0 < t.val, l t ≠ l ⟨t.val - 1, by omega⟩ ∨ u t ≠ u ⟨t.val - 1, by omega⟩

/-- Membership characterization of `boundChangePoints`. -/
theorem mem_boundChangePoints_iff {d : ℕ} {l u : Fin (d + 1) → ℕ} {t : Fin (d + 1)} :
    t ∈ boundChangePoints l u ↔
      ∃ h : 0 < t.val, l t ≠ l ⟨t.val - 1, by omega⟩ ∨ u t ≠ u ⟨t.val - 1, by omega⟩ := by
  simp [boundChangePoints]

/-- Splitting points in `{0, ..., d + 1}` induced by job release times, job deadlines `+ 1`,
and bound-change points (`main.tex:752–753`). -/
def splitPoints {J : Type*} [Fintype J] (I : Instance J)
    (l u : Fin (I.horizon + 1) → ℕ) : Finset ℕ :=
  ({0, I.horizon + 1} : Finset ℕ) ∪
    (Finset.univ.image I.release) ∪
    (Finset.univ.image fun j ↦ I.deadline j + 1) ∪
    ((boundChangePoints l u).image Fin.val)

/-- `0` is always a splitting point. -/
theorem zero_mem_splitPoints {J : Type*} [Fintype J] (I : Instance J)
    (l u : Fin (I.horizon + 1) → ℕ) : 0 ∈ splitPoints I l u :=
  Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_insert_self 0 {I.horizon + 1})))

/-- `I.horizon + 1` is always a splitting point. -/
theorem horizon_succ_mem_splitPoints {J : Type*} [Fintype J] (I : Instance J)
    (l u : Fin (I.horizon + 1) → ℕ) : I.horizon + 1 ∈ splitPoints I l u :=
  Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self (I.horizon + 1)))))

/-- Every splitting point is at most `I.horizon + 1`. -/
theorem le_horizon_succ_of_mem_splitPoints {J : Type*} [Fintype J] (I : Instance J)
    {l u : Fin (I.horizon + 1) → ℕ} {x : ℕ} (hx : x ∈ splitPoints I l u) :
    x ≤ I.horizon + 1 := by
  simp only [splitPoints, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_image, Finset.mem_univ, true_and] at hx
  rcases hx with (((rfl | rfl) | ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨t, _, rfl⟩
  · omega
  · omega
  · have := I.release_le_deadline j; have := I.deadline_le_horizon j; omega
  · have := I.deadline_le_horizon j; omega
  · have := t.isLt; omega

/-- There are at least 2 splitting points (`0` and `I.horizon + 1`). -/
theorem two_le_card_splitPoints {J : Type*} [Fintype J] (I : Instance J)
    (l u : Fin (I.horizon + 1) → ℕ) : 2 ≤ (splitPoints I l u).card := by
  have hsub : ({0, I.horizon + 1} : Finset ℕ) ⊆ splitPoints I l u := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact zero_mem_splitPoints I l u
    · exact horizon_succ_mem_splitPoints I l u
  have hle := Finset.card_le_card hsub
  rw [Finset.card_pair (by omega)] at hle
  exact hle

/-- Number of homogeneous time intervals `K = |splitPoints| - 1`. -/
def intervalCount {J : Type*} [Fintype J] (I : Instance J)
    (l u : Fin (I.horizon + 1) → ℕ) : ℕ :=
  (splitPoints I l u).card - 1

/-- `intervalCount` is always positive (`≥ 1`). -/
theorem intervalCount_pos {J : Type*} [Fintype J] (I : Instance J)
    (l u : Fin (I.horizon + 1) → ℕ) : 1 ≤ intervalCount I l u := by
  unfold intervalCount
  have := two_le_card_splitPoints I l u
  omega

/-- Upper bound on `intervalCount`: `K ≤ 1 + 2 * n + |boundChangePoints|`. -/
theorem intervalCount_le {J : Type*} [Fintype J] (I : Instance J)
    (l u : Fin (I.horizon + 1) → ℕ) :
    intervalCount I l u ≤ 1 + 2 * Fintype.card J + (boundChangePoints l u).card := by
  unfold intervalCount splitPoints
  have h1 := Finset.card_union_le
    (({0, I.horizon + 1} : Finset ℕ) ∪ Finset.univ.image I.release ∪
      Finset.univ.image fun j ↦ I.deadline j + 1)
    ((boundChangePoints l u).image Fin.val)
  have h2 := Finset.card_union_le
    (({0, I.horizon + 1} : Finset ℕ) ∪ Finset.univ.image I.release)
    (Finset.univ.image fun j ↦ I.deadline j + 1)
  have h3 := Finset.card_union_le ({0, I.horizon + 1} : Finset ℕ) (Finset.univ.image I.release)
  have h4 : ({0, I.horizon + 1} : Finset ℕ).card = 2 := Finset.card_pair (by omega)
  have h5 : (Finset.univ.image I.release).card ≤ Fintype.card J := by
    simpa [Finset.card_univ] using Finset.card_image_le (f := I.release) (s := Finset.univ)
  have h6 : (Finset.univ.image fun j ↦ I.deadline j + 1).card ≤ Fintype.card J := by
    simpa [Finset.card_univ] using
      Finset.card_image_le (f := fun j ↦ I.deadline j + 1) (s := Finset.univ)
  have h7 : ((boundChangePoints l u).image Fin.val).card ≤ (boundChangePoints l u).card :=
    Finset.card_image_le
  omega

/-- The `i`-th sorted splitting point (`0 ≤ i ≤ intervalCount I l u`). -/
noncomputable def splitPt {J : Type*} [Fintype J] (I : Instance J) (l u : Fin (I.horizon + 1) → ℕ)
    (i : Fin (intervalCount I l u + 1)) : ℕ :=
  (splitPoints I l u).orderEmbOfFin (by
    unfold intervalCount
    have := two_le_card_splitPoints I l u
    omega) i

private theorem splitPt_strictMono {J : Type*} [Fintype J] (I : Instance J)
    (l u : Fin (I.horizon + 1) → ℕ) : StrictMono (splitPt I l u) :=
  ((splitPoints I l u).orderEmbOfFin _).strictMono

private theorem splitPt_mem {J : Type*} [Fintype J] (I : Instance J)
    (l u : Fin (I.horizon + 1) → ℕ) (i : Fin (intervalCount I l u + 1)) :
    splitPt I l u i ∈ splitPoints I l u :=
  Finset.orderEmbOfFin_mem _ _ i

private theorem range_splitPt {J : Type*} [Fintype J] (I : Instance J)
    (l u : Fin (I.horizon + 1) → ℕ) :
    Set.range (splitPt I l u) = (splitPoints I l u : Set ℕ) :=
  Finset.range_orderEmbOfFin (splitPoints I l u) _

private theorem splitPt_zero {J : Type*} [Fintype J] (I : Instance J)
    (l u : Fin (I.horizon + 1) → ℕ) :
    splitPt I l u ⟨0, Nat.succ_pos _⟩ = 0 := by
  have hrange : 0 ∈ Set.range (splitPt I l u) := by
    rw [range_splitPt]
    exact zero_mem_splitPoints I l u
  obtain ⟨i, hi⟩ := hrange
  have hle : splitPt I l u ⟨0, Nat.succ_pos _⟩ ≤ splitPt I l u i :=
    (splitPt_strictMono I l u).monotone (Nat.zero_le _)
  omega

private theorem splitPt_last {J : Type*} [Fintype J] (I : Instance J)
    (l u : Fin (I.horizon + 1) → ℕ) :
    splitPt I l u ⟨intervalCount I l u, Nat.lt_succ_self _⟩ = I.horizon + 1 := by
  have hrange : I.horizon + 1 ∈ Set.range (splitPt I l u) := by
    rw [range_splitPt]
    exact horizon_succ_mem_splitPoints I l u
  obtain ⟨i, hi⟩ := hrange
  have hle1 : splitPt I l u i ≤ splitPt I l u ⟨intervalCount I l u, Nat.lt_succ_self _⟩ :=
    (splitPt_strictMono I l u).monotone (Nat.le_of_lt_succ i.isLt)
  have hle2 := le_horizon_succ_of_mem_splitPoints I
    (splitPt_mem I l u ⟨intervalCount I l u, Nat.lt_succ_self _⟩)
  omega

/-- Left endpoint `a_r` of the `r`-th homogeneous interval `[a_r, a_{r+1})`. -/
noncomputable def intervalLo {J : Type*} [Fintype J] (I : Instance J)
    (l u : Fin (I.horizon + 1) → ℕ) (r : Fin (intervalCount I l u)) : ℕ :=
  splitPt I l u ⟨r.val, by omega⟩

/-- Exclusive right endpoint `a_{r+1}` of the `r`-th homogeneous interval `[a_r, a_{r+1})`. -/
noncomputable def intervalEnd {J : Type*} [Fintype J] (I : Instance J)
    (l u : Fin (I.horizon + 1) → ℕ) (r : Fin (intervalCount I l u)) : ℕ :=
  splitPt I l u ⟨r.val + 1, by omega⟩

/-- Length `L_r = a_{r+1} - a_r ≥ 1` of the `r`-th homogeneous interval. -/
noncomputable def intervalLen {J : Type*} [Fintype J] (I : Instance J)
    (l u : Fin (I.horizon + 1) → ℕ) (r : Fin (intervalCount I l u)) : ℕ :=
  intervalEnd I l u r - intervalLo I l u r

/-- Set of discrete time slots belonging to the `r`-th homogeneous interval. -/
noncomputable def intervalFinset {J : Type*} [Fintype J] (I : Instance J)
    (l u : Fin (I.horizon + 1) → ℕ) (r : Fin (intervalCount I l u)) :
    Finset (Fin (I.horizon + 1)) :=
  Finset.univ.filter fun t ↦ intervalLo I l u r ≤ t.val ∧ t.val < intervalEnd I l u r

/-- Representative first slot `a_r ∈ Fin (I.horizon + 1)` of the `r`-th interval. -/
noncomputable def intervalRep {J : Type*} [Fintype J] (I : Instance J)
    (l u : Fin (I.horizon + 1) → ℕ) (r : Fin (intervalCount I l u)) : Fin (I.horizon + 1) :=
  ⟨intervalLo I l u r, by
    have hlt : intervalLo I l u r < intervalEnd I l u r :=
      splitPt_strictMono I l u (show (⟨r.val, by omega⟩ : Fin _) < ⟨r.val + 1, by omega⟩ by
        change r.val < r.val + 1; omega)
    have hle : intervalEnd I l u r ≤ I.horizon + 1 :=
      le_horizon_succ_of_mem_splitPoints I (splitPt_mem I l u ⟨r.val + 1, by omega⟩)
    omega⟩

private theorem intervalLo_lt_end {J : Type*} [Fintype J] (I : Instance J)
    (l u : Fin (I.horizon + 1) → ℕ) (r : Fin (intervalCount I l u)) :
    intervalLo I l u r < intervalEnd I l u r :=
  splitPt_strictMono I l u (by change r.val < r.val + 1; omega)

private theorem intervalEnd_le_horizon_succ {J : Type*} [Fintype J] (I : Instance J)
    (l u : Fin (I.horizon + 1) → ℕ) (r : Fin (intervalCount I l u)) :
    intervalEnd I l u r ≤ I.horizon + 1 :=
  le_horizon_succ_of_mem_splitPoints I (splitPt_mem I l u ⟨r.val + 1, by omega⟩)

private theorem intervalLen_pos {J : Type*} [Fintype J] (I : Instance J)
    (l u : Fin (I.horizon + 1) → ℕ) (r : Fin (intervalCount I l u)) :
    1 ≤ intervalLen I l u r := by
  unfold intervalLen
  have := intervalLo_lt_end I l u r
  omega

private theorem no_splitPt_strict_between {J : Type*} [Fintype J] (I : Instance J)
    {l u : Fin (I.horizon + 1) → ℕ} (r : Fin (intervalCount I l u))
    {x : ℕ} (hx : x ∈ splitPoints I l u) :
    ¬ (intervalLo I l u r < x ∧ x < intervalEnd I l u r) := by
  intro ⟨h1, h2⟩
  have hrange : x ∈ Set.range (splitPt I l u) := by
    rw [range_splitPt]; exact hx
  obtain ⟨i, rfl⟩ := hrange
  have hmono := splitPt_strictMono I l u
  have hlt1 : r.val < i.val := hmono.lt_iff_lt.mp h1
  have hlt2 : i.val < r.val + 1 := hmono.lt_iff_lt.mp h2
  omega

private theorem card_intervalFinset {J : Type*} [Fintype J] (I : Instance J)
    (l u : Fin (I.horizon + 1) → ℕ) (r : Fin (intervalCount I l u)) :
    (intervalFinset I l u r).card = intervalLen I l u r := by
  have hle := intervalEnd_le_horizon_succ I l u r
  have hlt := intervalLo_lt_end I l u r
  have hbij : (intervalFinset I l u r).card =
      (Finset.Ico (intervalLo I l u r) (intervalEnd I l u r)).card := by
    refine Finset.card_bij (fun t _ ↦ t.val) (fun t ht ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
      (fun x hx ↦ ?_)
    · simp only [intervalFinset, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      exact Finset.mem_Ico.mpr ht
    · rw [Finset.mem_Ico] at hx
      refine ⟨⟨x, by omega⟩, ?_, rfl⟩
      simp only [intervalFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hx
  rw [hbij, Nat.card_Ico]
  rfl

private theorem intervalFinset_disjoint {J : Type*} [Fintype J] (I : Instance J)
    (l u : Fin (I.horizon + 1) → ℕ) {r₁ r₂ : Fin (intervalCount I l u)} (hne : r₁ ≠ r₂) :
    Disjoint (intervalFinset I l u r₁) (intervalFinset I l u r₂) := by
  rw [Finset.disjoint_left]
  intro t ht₁ ht₂
  simp only [intervalFinset, Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
  have hmono := splitPt_strictMono I l u
  rcases lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h)) with hlt | hgt
  · have hle : intervalEnd I l u r₁ ≤ intervalLo I l u r₂ :=
      hmono.monotone (show (⟨r₁.val + 1, by omega⟩ : Fin _) ≤ ⟨r₂.val, by omega⟩ by
        change r₁.val + 1 ≤ r₂.val; omega)
    omega
  · have hle : intervalEnd I l u r₂ ≤ intervalLo I l u r₁ :=
      hmono.monotone (show (⟨r₂.val + 1, by omega⟩ : Fin _) ≤ ⟨r₁.val, by omega⟩ by
        change r₂.val + 1 ≤ r₁.val; omega)
    omega

private theorem existsUnique_interval_of_slot {J : Type*} [Fintype J] (I : Instance J)
    (l u : Fin (I.horizon + 1) → ℕ) (t : Fin (I.horizon + 1)) :
    ∃! r : Fin (intervalCount I l u), t ∈ intervalFinset I l u r := by
  let S : Finset (Fin (intervalCount I l u + 1)) :=
    Finset.univ.filter fun i ↦ splitPt I l u i ≤ t.val
  have h0 : (⟨0, Nat.succ_pos _⟩ : Fin _) ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, splitPt_zero]
    exact Nat.zero_le _
  let iMax := S.max' ⟨_, h0⟩
  have hiMax_le : splitPt I l u iMax ≤ t.val := (Finset.mem_filter.mp (Finset.max'_mem S _)).2
  have hiMax_lt : iMax.val < intervalCount I l u := by
    by_contra hge
    have hiLt := iMax.isLt
    have heq : iMax = ⟨intervalCount I l u, Nat.lt_succ_self _⟩ := Fin.ext (by dsimp only; omega)
    rw [heq, splitPt_last] at hiMax_le
    have := t.isLt; omega
  let r : Fin (intervalCount I l u) := ⟨iMax.val, hiMax_lt⟩
  have hr_mem : t ∈ intervalFinset I l u r := by
    simp only [intervalFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hiMax_le, ?_⟩
    by_contra hge
    dsimp only [intervalEnd, r] at hge
    have hmem_succ : (⟨iMax.val + 1, by omega⟩ : Fin _) ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    have hle := Finset.le_max' S ⟨iMax.val + 1, by omega⟩ hmem_succ
    change iMax.val + 1 ≤ iMax.val at hle
    omega
  refine ⟨r, hr_mem, fun r' hr' ↦ ?_⟩
  by_contra hne
  exact Finset.disjoint_left.mp (intervalFinset_disjoint I l u hne) hr' hr_mem

private theorem biUnion_intervalFinset {J : Type*} [Fintype J] (I : Instance J)
    (l u : Fin (I.horizon + 1) → ℕ) :
    Finset.univ.biUnion (intervalFinset I l u) = Finset.univ := by
  ext t
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
  exact (existsUnique_interval_of_slot I l u t).exists

/-- Homogeneity of bounds `(l, u)` on each interval `r`: `l t = l (intervalRep r)` and
`u t = u (intervalRep r)` for all `t ∈ intervalFinset I l u r`. -/
private theorem bounds_const_on_interval {J : Type*} [Fintype J] (I : Instance J)
    {l u : Fin (I.horizon + 1) → ℕ} (r : Fin (intervalCount I l u))
    {t : Fin (I.horizon + 1)} (ht : t ∈ intervalFinset I l u r) :
    l t = l (intervalRep I l u r) ∧ u t = u (intervalRep I l u r) := by
  simp only [intervalFinset, Finset.mem_filter, Finset.mem_univ, true_and] at ht
  have hstep : ∀ d : ℕ, ∀ hlt : intervalLo I l u r + d < intervalEnd I l u r,
      l ⟨intervalLo I l u r + d, by have := intervalEnd_le_horizon_succ I l u r; omega⟩ =
        l (intervalRep I l u r) ∧
      u ⟨intervalLo I l u r + d, by have := intervalEnd_le_horizon_succ I l u r; omega⟩ =
        u (intervalRep I l u r) := by
    intro d
    induction d with
    | zero => intro _; exact ⟨rfl, rfl⟩
    | succ d ih =>
      intro hlt
      let s : Fin (I.horizon + 1) :=
        ⟨intervalLo I l u r + (d + 1), by have := intervalEnd_le_horizon_succ I l u r; omega⟩
      have hnot_chg : s ∉ boundChangePoints l u := by
        intro hmem
        have hsp : s.val ∈ splitPoints I l u := by
          simp only [splitPoints, Finset.mem_union, Finset.mem_image]
          exact Or.inr ⟨s, hmem, rfl⟩
        exact no_splitPt_strict_between I r hsp ⟨by dsimp [s]; omega, hlt⟩
      have hno : ¬ (l s ≠ l ⟨s.val - 1, by omega⟩ ∨ u s ≠ u ⟨s.val - 1, by omega⟩) := fun h ↦
        hnot_chg (mem_boundChangePoints_iff.mpr ⟨by dsimp [s]; omega, h⟩)
      push Not at hno
      have hprev_eq : (⟨s.val - 1, by omega⟩ : Fin (I.horizon + 1)) =
          ⟨intervalLo I l u r + d, by have := intervalEnd_le_horizon_succ I l u r; omega⟩ :=
        Fin.ext rfl
      have hrec := ih (by omega)
      rw [hprev_eq] at hno
      exact ⟨hno.1.trans hrec.1, hno.2.trans hrec.2⟩
  have h := hstep (t.val - intervalLo I l u r) (by omega)
  have ht_eq : (⟨intervalLo I l u r + (t.val - intervalLo I l u r),
      by have := intervalEnd_le_horizon_succ I l u r; omega⟩ : Fin (I.horizon + 1)) = t :=
    Fin.ext (by dsimp; omega)
  rwa [ht_eq] at h

/-- Homogeneity of job execution intervals on each interval `r`: `t ∈ E_j ↔ intervalRep r ∈ E_j`. -/
private theorem mem_execInterval_iff_rep {J : Type*} [Fintype J] (I : Instance J)
    {l u : Fin (I.horizon + 1) → ℕ} (r : Fin (intervalCount I l u)) (j : J)
    {t : Fin (I.horizon + 1)} (ht : t ∈ intervalFinset I l u r) :
    t ∈ I.execInterval j ↔ intervalRep I l u r ∈ I.execInterval j := by
  simp only [intervalFinset, Finset.mem_filter, Finset.mem_univ, true_and] at ht
  rw [Instance.mem_execInterval_iff, Instance.mem_execInterval_iff]
  have hrel_mem : I.release j ∈ splitPoints I l u := by
    simp [splitPoints]
  have hdead_mem : I.deadline j + 1 ∈ splitPoints I l u := by
    simp [splitPoints]
  have hno_rel := no_splitPt_strict_between I r hrel_mem
  have hno_dead := no_splitPt_strict_between I r hdead_mem
  dsimp [intervalRep]
  omega

/-- Sum of `l t` over all slots equals `∑ r, intervalLen r * l (intervalRep r)`. -/
private theorem sum_lo_eq_compressed {J : Type*} [Fintype J] (I : Instance J)
    (l u : Fin (I.horizon + 1) → ℕ) :
    ∑ t : Fin (I.horizon + 1), l t =
      ∑ r : Fin (intervalCount I l u), intervalLen I l u r * l (intervalRep I l u r) := by
  have hpair : Set.PairwiseDisjoint
      ((Finset.univ : Finset (Fin (intervalCount I l u))) : Set _)
      (intervalFinset I l u) := fun _ _ _ _ hne ↦ intervalFinset_disjoint I l u hne
  conv_lhs => rw [← biUnion_intervalFinset I l u]
  rw [Finset.sum_biUnion hpair]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  calc ∑ t ∈ intervalFinset I l u r, l t
      = ∑ _t ∈ intervalFinset I l u r, l (intervalRep I l u r) :=
        Finset.sum_congr rfl fun t ht ↦ (bounds_const_on_interval I r ht).1
    _ = (intervalFinset I l u r).card * l (intervalRep I l u r) := by simp
    _ = intervalLen I l u r * l (intervalRep I l u r) := by rw [card_intervalFinset]

/-! ### Compressed Flow Network (`main.tex:748–756`) -/

/-- Vertex set of the interval-compressed feasibility flow network (`main.tex:748–754`):
source `α`, job nodes `u_j`, interval nodes `v_r`, auxiliary slack node `γ`, and sink `ω`. -/
inductive CompressedVertex (J : Type*) (K : ℕ) where
  /-- Source node `α`. -/
  | source
  /-- Job node `u_j`. -/
  | job (j : J)
  /-- Compressed homogeneous time-interval node `v_r`. -/
  | interval (r : Fin K)
  /-- Auxiliary slack node `γ`. -/
  | aux
  /-- Sink node `ω`. -/
  | sink
  deriving DecidableEq

namespace CompressedVertex

/-- `Fintype` instance on `CompressedVertex J K`. -/
instance instFintype {J : Type*} [Fintype J] {K : ℕ} : Fintype (CompressedVertex J K) :=
  Fintype.ofEquiv (Unit ⊕ J ⊕ Fin K ⊕ Unit ⊕ Unit)
    { toFun := fun
        | .inl () => .source
        | .inr (.inl j) => .job j
        | .inr (.inr (.inl r)) => .interval r
        | .inr (.inr (.inr (.inl ()))) => .aux
        | .inr (.inr (.inr (.inr ()))) => .sink
      invFun := fun
        | .source => .inl ()
        | .job j => .inr (.inl j)
        | .interval r => .inr (.inr (.inl r))
        | .aux => .inr (.inr (.inr (.inl ())))
        | .sink => .inr (.inr (.inr (.inr ())))
      left_inv := fun x ↦ by rcases x with ⟨⟩ | j | r | ⟨⟩ | ⟨⟩ <;> rfl
      right_inv := fun x ↦ by cases x <;> rfl }

/-- Exact cardinality of `CompressedVertex J K`: `3 + Fintype.card J + K`. -/
theorem card_eq {J : Type*} [Fintype J] (K : ℕ) :
    Fintype.card (CompressedVertex J K) = 3 + Fintype.card J + K := by
  let e : (Unit ⊕ J ⊕ Fin K ⊕ Unit ⊕ Unit) ≃ CompressedVertex J K :=
    { toFun := fun
        | .inl () => CompressedVertex.source
        | .inr (.inl j) => .job j
        | .inr (.inr (.inl r)) => .interval r
        | .inr (.inr (.inr (.inl ()))) => .aux
        | .inr (.inr (.inr (.inr ()))) => .sink
      invFun := fun
        | .source => .inl ()
        | .job j => .inr (.inl j)
        | .interval r => .inr (.inr (.inl r))
        | .aux => .inr (.inr (.inr (.inl ())))
        | .sink => .inr (.inr (.inr (.inr ())))
      left_inv := fun x ↦ by rcases x with ⟨⟩ | j | r | ⟨⟩ | ⟨⟩ <;> rfl
      right_inv := fun x ↦ by cases x <;> rfl }
  rw [← Fintype.card_congr e]
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
  omega

/-- Sum over all `CompressedVertex J K` split by the five vertex kinds. -/
theorem sum_univ {J : Type*} [Fintype J] {K : ℕ} {M : Type*} [AddCommMonoid M]
    (g : CompressedVertex J K → M) :
    ∑ v : CompressedVertex J K, g v =
      g .source + (∑ j : J, g (.job j)) + (∑ r : Fin K, g (.interval r)) + g .aux + g .sink := by
  classical
  let e : (Unit ⊕ J ⊕ Fin K ⊕ Unit ⊕ Unit) ≃ CompressedVertex J K :=
    { toFun := fun
        | .inl () => .source
        | .inr (.inl j) => .job j
        | .inr (.inr (.inl r)) => .interval r
        | .inr (.inr (.inr (.inl ()))) => .aux
        | .inr (.inr (.inr (.inr ()))) => .sink
      invFun := fun
        | .source => .inl ()
        | .job j => .inr (.inl j)
        | .interval r => .inr (.inr (.inl r))
        | .aux => .inr (.inr (.inr (.inl ())))
        | .sink => .inr (.inr (.inr (.inr ())))
      left_inv := fun x ↦ by rcases x with ⟨⟩ | j | r | ⟨⟩ | ⟨⟩ <;> rfl
      right_inv := fun x ↦ by cases x <;> rfl }
  rw [← Fintype.sum_equiv e (fun x ↦ g (e x)) g (fun _ ↦ rfl)]
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, e, Equiv.coe_fn_mk]
  abel

end CompressedVertex

/-- Vertex count bound for the compressed network: at most
`4 + 3 * n + (boundChangePoints l u).card` nodes (`main.tex:754`). -/
theorem card_compressedVertex_le {J : Type*} [Fintype J] (I : Instance J)
    (l u : Fin (I.horizon + 1) → ℕ) :
    Fintype.card (CompressedVertex J (intervalCount I l u)) ≤
      4 + 3 * Fintype.card J + (boundChangePoints l u).card := by
  rw [CompressedVertex.card_eq]
  have := intervalCount_le I l u
  omega

/-- The interval-compressed feasibility flow network (`main.tex:748–754`) on
`Cslib.Algorithms.Lean.MaxFlow.Network`: each homogeneous interval `r` of length `L_r` has
edge capacities scaled by `L_r`. -/
noncomputable def compressedFlowNetwork {J : Type*} [Fintype J] (I : Instance J)
    (l u : Fin (I.horizon + 1) → ℕ) : Network (CompressedVertex J (intervalCount I l u)) where
  s := .source
  t := .sink
  cap
    | .source, .job j => I.procVol j
    | .job j, .interval r =>
        if intervalRep I l u r ∈ I.execInterval j then intervalLen I l u r else 0
    | .interval r, .aux =>
        intervalLen I l u r * (u (intervalRep I l u r) - l (intervalRep I l u r))
    | .interval r, .sink => intervalLen I l u r * l (intervalRep I l u r)
    | .aux, .sink => I.totalProcVol - ∑ t : Fin (I.horizon + 1), l t
    | _, _ => 0

/-- Every feasible flow in `compressedFlowNetwork I l u` has value at most `I.totalProcVol`. -/
theorem compressedFlow_value_le {J : Type*} [Fintype J] (I : Instance J)
    (l u : Fin (I.horizon + 1) → ℕ) (f : (compressedFlowNetwork I l u).Flow) :
    f.value ≤ (I.totalProcVol : ℤ) := by
  classical
  have hle := f.value_le_source_outCap
  have hcap : (compressedFlowNetwork I l u).cutCapacity {.source} = I.totalProcVol := by
    simp only [Network.cutCapacity, Finset.sum_singleton]
    have h1 : ∑ v ∈ Finset.univ \
        ({CompressedVertex.source} : Finset (CompressedVertex J (intervalCount I l u))),
        (compressedFlowNetwork I l u).cap .source v =
        ∑ v : CompressedVertex J (intervalCount I l u),
          (compressedFlowNetwork I l u).cap .source v := by
      have hsplit := Finset.sum_sdiff
        (s₁ := ({CompressedVertex.source} : Finset (CompressedVertex J (intervalCount I l u))))
        (s₂ := Finset.univ) (f := fun v ↦ (compressedFlowNetwork I l u).cap .source v)
        (Finset.subset_univ _)
      simp only [Finset.sum_singleton, compressedFlowNetwork, add_zero] at hsplit
      exact hsplit
    rw [h1, CompressedVertex.sum_univ, Instance.totalProcVol_eq_sum]
    simp [compressedFlowNetwork]
  change f.value ≤ ((compressedFlowNetwork I l u).cutCapacity {.source} : ℤ) at hle
  rw [hcap] at hle
  exact hle

/-! ### McNaughton Wrap-Around Schedule Extraction (`main.tex:755–756`) -/

/-- McNaughton wrap-around assignment inside a single homogeneous interval of length `L ≥ 1`:
given job volumes `x : Fin n → ℕ` with `x i ≤ L` and `∑ i, x i ≤ L * m`, assigns slot
`off < L` on processor `p < m` to the unique job `i` whose cumulative interval
`[prefixSum i, prefixSum (i + 1))` contains `p * L + off`. -/
private noncomputable def mcnaughtonAssign {n m L : ℕ} (x : Fin n → ℕ) (p : Fin m) (off : Fin L) :
    Option (Fin n) :=
  let idx := p.val * L + off.val
  let pref : ℕ → ℕ := fun k ↦ ∑ i ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < k), x i
  if h : ∃ i : Fin n, pref i.val ≤ idx ∧ idx < pref i.val + x i then
    some (Classical.choose h)
  else
    none

private theorem mcnaughton_spec {n m L : ℕ} (hL : 1 ≤ L) (x : Fin n → ℕ)
    (hx_le : ∀ i : Fin n, x i ≤ L) {lo hi : ℕ} (hlo_le : lo ≤ hi) (hhi_le : hi ≤ m)
    (hsum_lo : L * lo ≤ ∑ i : Fin n, x i) (hsum_hi : ∑ i : Fin n, x i ≤ L * hi) :
    -- (1) No parallel execution of the same job `i` at any slot `off`:
    (∀ (off : Fin L) (p₁ p₂ : Fin m) (i : Fin n),
      mcnaughtonAssign x p₁ off = some i → mcnaughtonAssign x p₂ off = some i → p₁ = p₂) ∧
    -- (2) Total slots assigned to job `i` equals `x i`:
    (∀ i : Fin n,
      (Finset.univ.filter fun off : Fin L ↦ ∃ p : Fin m, mcnaughtonAssign x p off = some i).card =
        x i) ∧
    -- (3) Busy processor count at every slot `off` lies in `[lo, hi]`:
    (∀ off : Fin L,
      lo ≤ (Finset.univ.filter fun p : Fin m ↦ (mcnaughtonAssign x p off).isSome = true).card ∧
      (Finset.univ.filter fun p : Fin m ↦ (mcnaughtonAssign x p off).isSome = true).card ≤ hi) := by
  classical
  let pref : ℕ → ℕ := fun k ↦ ∑ i ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < k), x i
  have hpref0 : pref 0 = 0 := by
    simp [pref]
  have hpref_succ : ∀ i : Fin n, pref (i.val + 1) = pref i.val + x i := by
    intro i
    have hpart : (Finset.univ.filter fun j : Fin n ↦ j.val < i.val + 1) =
        insert i (Finset.univ.filter fun j : Fin n ↦ j.val < i.val) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro h; by_cases heq : j = i
        · exact Or.inl heq
        · right; have : j.val ≠ i.val := fun hv ↦ heq (Fin.ext hv); omega
      · rintro (rfl | h) <;> omega
    have hnot : i ∉ Finset.univ.filter fun j : Fin n ↦ j.val < i.val := by simp
    simp only [pref, hpart, Finset.sum_insert hnot, add_comm]
  have hpref_n : pref n = ∑ i : Fin n, x i := by
    have : (Finset.univ.filter fun j : Fin n ↦ j.val < n) = Finset.univ := by
      ext j; simp
    simp [pref]
  have hpref_mono : ∀ a b, a ≤ b → pref a ≤ pref b := by
    intro a b hab
    exact Finset.sum_le_sum_of_subset fun j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; omega
  -- Key characterization: `idx < ∑ x` iff `∃! i, pref i ≤ idx ∧ idx < pref i + x i`.
  have huniq : ∀ (idx : ℕ) (i₁ i₂ : Fin n),
      pref i₁.val ≤ idx → idx < pref i₁.val + x i₁ →
      pref i₂.val ≤ idx → idx < pref i₂.val + x i₂ → i₁ = i₂ := by
    intro idx i₁ i₂ h1l h1r h2l h2r
    by_contra hne
    rcases lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h)) with hlt | hgt
    · have : pref (i₁.val + 1) ≤ pref i₂.val := hpref_mono _ _ (by omega)
      rw [hpref_succ i₁] at this; omega
    · have : pref (i₂.val + 1) ≤ pref i₁.val := hpref_mono _ _ (by omega)
      rw [hpref_succ i₂] at this; omega
  have hex_iff : ∀ idx : ℕ, (∃ i : Fin n, pref i.val ≤ idx ∧ idx < pref i.val + x i) ↔
      idx < ∑ i : Fin n, x i := by
    intro idx
    constructor
    · rintro ⟨i, _, hir⟩
      have h1 : pref (i.val + 1) ≤ pref n := hpref_mono _ _ (by omega)
      rw [hpref_succ i, hpref_n] at h1; omega
    · intro hlt
      let good := (Finset.range (n + 1)).filter fun k ↦ pref k ≤ idx
      have h0 : 0 ∈ good := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos n), by omega⟩
      let kMax := good.max' ⟨0, h0⟩
      have hk_mem := Finset.mem_filter.mp (Finset.max'_mem good ⟨0, h0⟩)
      have hk_lt : kMax < n := by
        have hk_le : kMax ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_mem.1)
        by_contra hge
        have hkn : kMax = n := by omega
        have hk_pref : pref kMax ≤ idx := hk_mem.2
        rw [hkn, hpref_n] at hk_pref; omega
      refine ⟨⟨kMax, hk_lt⟩, hk_mem.2, ?_⟩
      by_contra hge
      have hsucc : kMax + 1 ∈ good := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
        rw [hpref_succ ⟨kMax, hk_lt⟩]; omega
      have hle := Finset.le_max' good (kMax + 1) hsucc
      omega
  have hassign_iff : ∀ (p : Fin m) (off : Fin L) (i : Fin n),
      mcnaughtonAssign x p off = some i ↔
        pref i.val ≤ p.val * L + off.val ∧ p.val * L + off.val < pref i.val + x i := by
    intro p off i
    simp only [mcnaughtonAssign]
    by_cases h : ∃ j : Fin n, pref j.val ≤ p.val * L + off.val ∧
        p.val * L + off.val < pref j.val + x j
    · rw [dite_eq_left h]
      constructor
      · intro heq
        have := Option.some.inj heq
        rw [← this]
        exact Classical.choose_spec h
      · intro hi
        congr 1
        exact huniq _ _ i (Classical.choose_spec h).1 (Classical.choose_spec h).2 hi.1 hi.2
    · rw [dite_eq_right h]
      exact Iff.intro (fun hc ↦ nomatch hc) (fun hi ↦ absurd ⟨i, hi⟩ h)
  refine ⟨?_, ?_, ?_⟩
  · -- (1) No parallel execution of the same job `i` at the same slot `off`:
    intro off p₁ p₂ i h1 h2
    have h1' := (hassign_iff p₁ off i).mp h1
    have h2' := (hassign_iff p₂ off i).mp h2
    have hxi := hx_le i
    by_contra hne
    rcases lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h)) with hlt | hgt
    · have : (p₁.val + 1) * L ≤ p₂.val * L := Nat.mul_le_mul_right L (by omega)
      nlinarith
    · have : (p₂.val + 1) * L ≤ p₁.val * L := Nat.mul_le_mul_right L (by omega)
      nlinarith
  · -- (2) Total slots assigned to job `i` equals `x i`:
    intro i
    have hbij : (Finset.univ.filter fun off : Fin L ↦
        ∃ p : Fin m, mcnaughtonAssign x p off = some i).card =
        (Finset.Ico (pref i.val) (pref i.val + x i)).card := by
      symm
      refine Finset.card_bij (fun idx _ ↦ ⟨idx % L, Nat.mod_lt idx (by omega)⟩)
        (fun idx hidx ↦ ?_) (fun a ha b hb heq ↦ ?_) (fun off hoff ↦ ?_)
      · rw [Finset.mem_Ico] at hidx
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hidx_lt : idx < ∑ j : Fin n, x j := by
          have h1 : pref (i.val + 1) ≤ pref n := hpref_mono _ _ (by omega)
          rw [hpref_succ i, hpref_n] at h1; omega
        have hp_lt : idx / L < m := by
          have hlt_Lm : idx < m * L := by
            have : L * hi ≤ m * L := by rw [mul_comm L hi]; exact Nat.mul_le_mul_right L hhi_le
            omega
          exact Nat.div_lt_of_lt_mul (by rwa [mul_comm] at hlt_Lm)
        refine ⟨⟨idx / L, hp_lt⟩, (hassign_iff ⟨idx / L, hp_lt⟩ ⟨idx % L, _⟩ i).mpr ?_⟩
        have hdm : idx / L * L + idx % L = idx := by
          rw [mul_comm]; exact Nat.div_add_mod idx L
        dsimp only; rw [hdm]; exact hidx
      · rw [Finset.mem_Ico] at ha hb
        have hmod : a % L = b % L := congrArg Fin.val heq
        have hxi := hx_le i
        have hda := Nat.div_add_mod a L
        have hdb := Nat.div_add_mod b L
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hdiv_lt : a / L < b / L := by
            by_contra hge
            have hge' : b / L ≤ a / L := Nat.le_of_not_lt hge
            have : L * (b / L) ≤ L * (a / L) := Nat.mul_le_mul_left L hge'
            omega
          have : L * (a / L + 1) ≤ L * (b / L) := Nat.mul_le_mul_left L (by omega)
          nlinarith
        · have hdiv_lt : b / L < a / L := by
            by_contra hge
            have hge' : a / L ≤ b / L := Nat.le_of_not_lt hge
            have : L * (a / L) ≤ L * (b / L) := Nat.mul_le_mul_left L hge'
            omega
          have : L * (b / L + 1) ≤ L * (a / L) := Nat.mul_le_mul_left L (by omega)
          nlinarith
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hoff
        obtain ⟨p, hp⟩ := hoff
        have hp' := (hassign_iff p off i).mp hp
        refine ⟨p.val * L + off.val, Finset.mem_Ico.mpr hp', Fin.ext ?_⟩
        dsimp only
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt off.isLt]
    rw [hbij, Nat.card_Ico]
    omega
  · -- (3) Busy processor count at slot `off` lies in `[lo, hi]`:
    intro off
    have hisSome : ∀ p : Fin m, (mcnaughtonAssign x p off).isSome = true ↔
        p.val * L + off.val < ∑ i : Fin n, x i := by
      intro p
      simp only [mcnaughtonAssign]
      by_cases h : ∃ i : Fin n, pref i.val ≤ p.val * L + off.val ∧
          p.val * L + off.val < pref i.val + x i
      · rw [dite_eq_left h]; exact ⟨fun _ ↦ (hex_iff _).mp h, fun _ ↦ rfl⟩
      · rw [dite_eq_right h]
        exact Iff.intro (fun hc ↦ nomatch hc) (fun hlt ↦ absurd ((hex_iff _).mpr hlt) h)
    have hlow_sub : (Finset.univ.filter fun p : Fin m ↦ p.val < lo) ⊆
        Finset.univ.filter fun p : Fin m ↦ (mcnaughtonAssign x p off).isSome = true := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hisSome] at hp ⊢
      have h1 : (p.val + 1) * L ≤ lo * L := Nat.mul_le_mul_right L (by omega)
      have h2 : off.val < L := off.isLt
      nlinarith
    have hhi_sub : (Finset.univ.filter fun p : Fin m ↦ (mcnaughtonAssign x p off).isSome = true) ⊆
        Finset.univ.filter fun p : Fin m ↦ p.val < hi := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hisSome] at hp ⊢
      by_contra hge
      have h1 : hi * L ≤ p.val * L := Nat.mul_le_mul_right L (by omega)
      nlinarith
    have hcard_lt : ∀ b : ℕ, b ≤ m →
        (Finset.univ.filter fun p : Fin m ↦ p.val < b).card = b := by
      intro b hb
      have hbij : (Finset.univ.filter fun p : Fin m ↦ p.val < b).card = (Finset.range b).card := by
        refine Finset.card_bij (fun p _ ↦ p.val) (fun p hp ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
          (fun k hk ↦ ?_)
        · exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
        · rw [Finset.mem_range] at hk
          exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, rfl⟩
      rw [hbij, Finset.card_range]
    exact ⟨by rw [← hcard_lt lo (le_trans hlo_le hhi_le)]; exact Finset.card_le_card hlow_sub,
      by rw [← hcard_lt hi hhi_le]; exact Finset.card_le_card hhi_sub⟩

/-! ### Exact Feasibility Equivalence for `compressedFlowNetwork` -/

/-- **Compressed Flow Feasibility Equivalence** (`main.tex:748–756`): for bounds `(l, u)` with
`l t ≤ u t ≤ m`, there exists a bounded-feasible schedule if and only if `∑ t, l t ≤ P` and
`compressedFlowNetwork I l u` admits a maximum flow of value `P`. -/
theorem compressedFlowNetwork_feasible_iff {J : Type*} [Fintype J] (I : Instance J)
    {l u : Fin (I.horizon + 1) → ℕ}
    (hl_le_u : ∀ t, l t ≤ u t) (hu_le_m : ∀ t, u t ≤ I.numProcs) :
    Schedule.BoundedInstanceFeasible I l u ↔
      (∑ t : Fin (I.horizon + 1), l t ≤ I.totalProcVol) ∧
      ∃ f : (compressedFlowNetwork I l u).Flow,
        f.IsMaxFlow ∧ f.value = (I.totalProcVol : ℤ) := by
  classical
  let N := compressedFlowNetwork I l u
  rw [Schedule.boundedInstanceFeasible_iff]
  constructor
  · rintro ⟨S, hS⟩
    have hsum_le : ∑ t : Fin (I.horizon + 1), l t ≤ I.totalProcVol := by
      rw [← hS.feasible.vol_univ, hS.feasible.vol_eq_sum_busyCount]
      exact Finset.sum_le_sum fun t _ ↦ (hS.bounds t).1
    refine ⟨hsum_le, ?_⟩
    -- Build the compressed flow directly by aggregating `S.volJob j (intervalFinset r)`.
    have hvol_interval : ∀ r : Fin (intervalCount I l u),
        ∑ j : J, S.volJob j (intervalFinset I l u r) =
          ∑ t ∈ intervalFinset I l u r, busyCount S.busyPattern t := fun r ↦ by
      rw [← hS.feasible.vol_eq_sum_busyCount, Schedule.vol_eq_sum]
    have hvol_bounds : ∀ r : Fin (intervalCount I l u),
        intervalLen I l u r * l (intervalRep I l u r) ≤
          ∑ t ∈ intervalFinset I l u r, busyCount S.busyPattern t ∧
        ∑ t ∈ intervalFinset I l u r, busyCount S.busyPattern t ≤
          intervalLen I l u r * u (intervalRep I l u r) := by
      intro r
      have h1 : intervalLen I l u r * l (intervalRep I l u r) =
          ∑ _t ∈ intervalFinset I l u r, l (intervalRep I l u r) := by
        rw [Finset.sum_const, smul_eq_mul, card_intervalFinset]
      have h2 : intervalLen I l u r * u (intervalRep I l u r) =
          ∑ _t ∈ intervalFinset I l u r, u (intervalRep I l u r) := by
        rw [Finset.sum_const, smul_eq_mul, card_intervalFinset]
      rw [h1, h2]
      exact ⟨Finset.sum_le_sum fun t ht ↦ by
          rw [← (bounds_const_on_interval I r ht).1]; exact (hS.bounds t).1,
        Finset.sum_le_sum fun t ht ↦ by
          rw [← (bounds_const_on_interval I r ht).2]; exact (hS.bounds t).2⟩
    let f : N.Flow :=
      { toFun := fun
          | .source, .job j => I.procVol j
          | .job j, .interval r => S.volJob j (intervalFinset I l u r)
          | .interval r, .aux =>
              (∑ t ∈ intervalFinset I l u r, busyCount S.busyPattern t) -
                intervalLen I l u r * l (intervalRep I l u r)
          | .interval r, .sink => intervalLen I l u r * l (intervalRep I l u r)
          | .aux, .sink => I.totalProcVol - ∑ t : Fin (I.horizon + 1), l t
          | _, _ => 0
        le_cap := fun x y ↦ by
          cases x <;> cases y <;> simp only [N, compressedFlowNetwork, le_refl]
          · rename_i j r
            by_cases hrep : intervalRep I l u r ∈ I.execInterval j
            · rw [ite_eq_left hrep, ← card_intervalFinset I l u r]
              exact S.volJob_le_card j _
            · rw [ite_eq_right hrep]
              rw [Schedule.volJob_eq_card]
              have hemp : (intervalFinset I l u r).filter (fun t ↦ S.runsAt j t) = ∅ := by
                rw [Finset.eq_empty_iff_forall_notMem]
                intro t ht
                have hm := Finset.mem_filter.mp ht
                obtain ⟨p, hp⟩ := hm.2
                exact hrep ((mem_execInterval_iff_rep I r j hm.1).mp (hS.feasible.in_exec p t j hp))
              rw [hemp, Finset.card_empty]
          · rename_i r
            have hb := hvol_bounds r
            rw [Nat.mul_sub]
            omega
        conserve := fun v hvs hvt ↦ by
          cases v with
          | source => exact absurd rfl hvs
          | sink => exact absurd rfl hvt
          | job j =>
            rw [CompressedVertex.sum_univ, CompressedVertex.sum_univ]
            simp only [Finset.sum_const_zero, add_zero, zero_add]
            have hsum_j : ∑ r : Fin (intervalCount I l u),
                S.volJob j (intervalFinset I l u r) = I.procVol j := by
              have hcomp := hS.feasible.complete j
              rw [Schedule.volJob_eq_card, ← biUnion_intervalFinset I l u, Finset.filter_biUnion,
                Finset.card_biUnion (fun r₁ _ r₂ _ hne ↦
                  (intervalFinset_disjoint I l u hne).mono
                    (Finset.filter_subset _ _) (Finset.filter_subset _ _))] at hcomp
              simpa only [Schedule.volJob_eq_card] using hcomp
            exact hsum_j.symm
          | interval r =>
            rw [CompressedVertex.sum_univ, CompressedVertex.sum_univ]
            simp only [Finset.sum_const_zero, add_zero, zero_add]
            rw [hvol_interval r]
            exact (Nat.sub_add_cancel (hvol_bounds r).1).symm
          | aux =>
            rw [CompressedVertex.sum_univ, CompressedVertex.sum_univ]
            simp only [Finset.sum_const_zero, add_zero, zero_add]
            have hpair : Set.PairwiseDisjoint
                ((Finset.univ : Finset (Fin (intervalCount I l u))) : Set _)
                (intervalFinset I l u) := fun _ _ _ _ hne ↦ intervalFinset_disjoint I l u hne
            have hsum_all : ∑ r : Fin (intervalCount I l u),
                ∑ t ∈ intervalFinset I l u r, busyCount S.busyPattern t = I.totalProcVol := by
              rw [← Finset.sum_biUnion hpair, biUnion_intervalFinset,
                ← hS.feasible.vol_eq_sum_busyCount, hS.feasible.vol_univ]
            have hsum_sub :
                ∑ r : Fin (intervalCount I l u),
                  ((∑ t ∈ intervalFinset I l u r, busyCount S.busyPattern t) -
                    intervalLen I l u r * l (intervalRep I l u r)) +
                ∑ r : Fin (intervalCount I l u),
                  intervalLen I l u r * l (intervalRep I l u r) = I.totalProcVol := by
              rw [← Finset.sum_add_distrib]
              trans ∑ r : Fin (intervalCount I l u),
                ∑ t ∈ intervalFinset I l u r, busyCount S.busyPattern t
              · refine Finset.sum_congr rfl fun r _ ↦ Nat.sub_add_cancel (hvol_bounds r).1
              · exact hsum_all
            rw [← sum_lo_eq_compressed I l u] at hsum_sub
            omega }
    have hfval : f.value = (I.totalProcVol : ℤ) := by
      simp only [Network.Flow.value, Network.Flow.netOut]
      rw [CompressedVertex.sum_univ, CompressedVertex.sum_univ, Instance.totalProcVol_eq_sum]
      simp [f, N, compressedFlowNetwork]
    exact ⟨f, fun g ↦ hfval ▸ compressedFlow_value_le I l u g, hfval⟩
  · -- Reverse direction: extract bounded-feasible schedule via McNaughton wrap-around!
    rintro ⟨hsum_le, f, _, hfval⟩
    -- Step 1: Analyze flow values on all edges of `compressedFlowNetwork I l u`.
    have hzero_other : ∀ x y : CompressedVertex J (intervalCount I l u),
        N.cap x y = 0 → f x y = 0 :=
      fun x y h0 ↦ Nat.eq_zero_of_le_zero (by have := f.le_cap x y; exact h0 ▸ this)
    have hsrc_sum : ∑ j : J, f .source (.job j) = I.totalProcVol := by
      have hval' : f.value =
          (∑ w : CompressedVertex J (intervalCount I l u), (f .source w : ℤ)) -
          ∑ v : CompressedVertex J (intervalCount I l u), (f v .source : ℤ) := rfl
      rw [hval'] at hfval
      have hz_in : ∀ v : CompressedVertex J (intervalCount I l u), f v .source = 0 := fun v ↦
        hzero_other v .source (by cases v <;> rfl)
      have hin : ∑ v : CompressedVertex J (intervalCount I l u), (f v .source : ℤ) = 0 := by
        simp [hz_in]
      rw [hin, sub_zero, CompressedVertex.sum_univ] at hfval
      have hz2 : f .source .source = 0 := hz_in .source
      have hz3 : ∀ r, f .source (.interval r) = 0 := fun r ↦ hzero_other _ _ rfl
      have hz4 : f .source .aux = 0 := hzero_other _ _ rfl
      have hz5 : f .source .sink = 0 := hzero_other _ _ rfl
      simp only [hz2, hz3, hz4, hz5, Nat.cast_zero, Finset.sum_const_zero, add_zero,
        zero_add] at hfval
      have hcast : ((∑ j : J, f .source (.job j) : ℕ) : ℤ) = (I.totalProcVol : ℤ) := by
        simpa [Nat.cast_sum] using hfval
      exact Int.ofNat.inj hcast
    have hsrc_sat : ∀ j : J, f .source (.job j) = I.procVol j := by
      have hle : ∀ j ∈ (Finset.univ : Finset J), f .source (.job j) ≤ I.procVol j :=
        fun j _ ↦ f.le_cap .source (.job j)
      have heq : ∑ j ∈ (Finset.univ : Finset J), f .source (.job j) =
          ∑ j ∈ (Finset.univ : Finset J), I.procVol j := by
        rw [hsrc_sum, Instance.totalProcVol_eq_sum]
      exact fun j ↦ (Finset.sum_eq_sum_iff_of_le hle).mp heq j (Finset.mem_univ j)
    have hjob_out : ∀ j : J, ∑ r : Fin (intervalCount I l u), f (.job j) (.interval r) =
        I.procVol j := by
      intro j
      have hc := f.conserve (.job j) (by simp [compressedFlowNetwork])
        (by simp [compressedFlowNetwork])
      rw [CompressedVertex.sum_univ, CompressedVertex.sum_univ] at hc
      have hz_out1 : f (.job j) .source = 0 := hzero_other _ _ rfl
      have hz_out2 : ∀ j', f (.job j) (.job j') = 0 := fun _ ↦ hzero_other _ _ rfl
      have hz_out3 : f (.job j) .aux = 0 := hzero_other _ _ rfl
      have hz_out4 : f (.job j) .sink = 0 := hzero_other _ _ rfl
      have hz_in1 : ∀ j', f (.job j') (.job j) = 0 := fun _ ↦ hzero_other _ _ rfl
      have hz_in2 : ∀ r, f (.interval r) (.job j) = 0 := fun _ ↦ hzero_other _ _ rfl
      have hz_in3 : f .aux (.job j) = 0 := hzero_other _ _ rfl
      have hz_in4 : f .sink (.job j) = 0 := hzero_other _ _ rfl
      simp only [hz_out1, hz_out2, hz_out3, hz_out4, hz_in1, hz_in2, hz_in3, hz_in4,
        Finset.sum_const_zero, add_zero, zero_add] at hc
      rw [← hc, hsrc_sat j]
    -- Sink incoming sum equals `f.value = I.totalProcVol`!
    have hsink_sum : (∑ r : Fin (intervalCount I l u), f (.interval r) .sink) + f .aux .sink =
        I.totalProcVol := by
      let S_cut : Finset (CompressedVertex J (intervalCount I l u)) := Finset.univ.erase .sink
      have hScut : N.IsCut S_cut := by
        simp [Network.IsCut, N, compressedFlowNetwork, S_cut]
      have hnet := f.value_eq_netFlow_across_cut hScut
      have hsdiff : Finset.univ \ S_cut =
          ({CompressedVertex.sink} : Finset (CompressedVertex J (intervalCount I l u))) := by
        ext v; simp [S_cut]
      have hz_sink : ∀ v, f .sink v = 0 := fun v ↦ hzero_other .sink v (by cases v <;> rfl)
      rw [hsdiff, hfval] at hnet
      simp only [Finset.sum_singleton, hz_sink, Nat.cast_zero, Finset.sum_const_zero,
        sub_zero] at hnet
      have hsum_all : ∑ v ∈ S_cut, (f v .sink : ℤ) =
          ∑ v : CompressedVertex J (intervalCount I l u), (f v .sink : ℤ) := by
        have := Finset.add_sum_erase
          (Finset.univ : Finset (CompressedVertex J (intervalCount I l u)))
          (fun v ↦ (f v .sink : ℤ)) (Finset.mem_univ .sink)
        simp only [hz_sink, Nat.cast_zero, zero_add] at this
        exact this
      rw [hsum_all, CompressedVertex.sum_univ] at hnet
      have hz1 : f .source .sink = 0 := hzero_other _ _ rfl
      have hz2 : ∀ j, f (.job j) .sink = 0 := fun _ ↦ hzero_other _ _ rfl
      have hz3 : f .sink .sink = 0 := hz_sink .sink
      simp only [hz1, hz2, hz3, Nat.cast_zero, Finset.sum_const_zero, add_zero, zero_add] at hnet
      have hcast :
          (((∑ r : Fin (intervalCount I l u), f (.interval r) .sink) + f .aux .sink : ℕ) : ℤ) =
            (I.totalProcVol : ℤ) := by
        simpa [Nat.cast_sum, Nat.cast_add] using hnet.symm
      exact Int.ofNat.inj hcast
    have hsink_sat : ∀ r : Fin (intervalCount I l u),
        f (.interval r) .sink = intervalLen I l u r * l (intervalRep I l u r) := by
      have hle_r : ∀ r ∈ (Finset.univ : Finset (Fin (intervalCount I l u))),
          f (.interval r) .sink ≤ intervalLen I l u r * l (intervalRep I l u r) :=
        fun r _ ↦ f.le_cap (.interval r) .sink
      have hle_aux : f .aux .sink ≤ I.totalProcVol - ∑ t : Fin (I.horizon + 1), l t :=
        f.le_cap .aux .sink
      have hsum_cap : ∑ r : Fin (intervalCount I l u),
          intervalLen I l u r * l (intervalRep I l u r) = ∑ t : Fin (I.horizon + 1), l t :=
        (sum_lo_eq_compressed I l u).symm
      have hsum_r_le : ∑ r : Fin (intervalCount I l u), f (.interval r) .sink ≤
          ∑ r : Fin (intervalCount I l u), intervalLen I l u r * l (intervalRep I l u r) :=
        Finset.sum_le_sum hle_r
      have hsum_r_eq : ∑ r : Fin (intervalCount I l u), f (.interval r) .sink =
          ∑ r : Fin (intervalCount I l u), intervalLen I l u r * l (intervalRep I l u r) := by
        omega
      exact fun r ↦ (Finset.sum_eq_sum_iff_of_le hle_r).mp hsum_r_eq r (Finset.mem_univ r)
    -- Flow conservation at each interval node `r` gives `L_r * l_r ≤ ∑ j, f(j, r) ≤ L_r * u_r`.
    have hint_bounds : ∀ r : Fin (intervalCount I l u),
        intervalLen I l u r * l (intervalRep I l u r) ≤ ∑ j : J, f (.job j) (.interval r) ∧
        ∑ j : J, f (.job j) (.interval r) ≤ intervalLen I l u r * u (intervalRep I l u r) := by
      intro r
      have hc := f.conserve (.interval r) (by simp [compressedFlowNetwork])
        (by simp [compressedFlowNetwork])
      rw [CompressedVertex.sum_univ, CompressedVertex.sum_univ] at hc
      have hz_out1 : f (.interval r) .source = 0 := hzero_other _ _ rfl
      have hz_out2 : ∀ j, f (.interval r) (.job j) = 0 := fun _ ↦ hzero_other _ _ rfl
      have hz_out3 : ∀ r', f (.interval r) (.interval r') = 0 := fun _ ↦ hzero_other _ _ rfl
      have hz_in1 : f .source (.interval r) = 0 := hzero_other _ _ rfl
      have hz_in2 : ∀ r', f (.interval r') (.interval r) = 0 := fun _ ↦ hzero_other _ _ rfl
      have hz_in3 : f .aux (.interval r) = 0 := hzero_other _ _ rfl
      have hz_in4 : f .sink (.interval r) = 0 := hzero_other _ _ rfl
      simp only [hz_out1, hz_out2, hz_out3, hz_in1, hz_in2, hz_in3, hz_in4,
        Finset.sum_const_zero, add_zero, zero_add] at hc
      have haux_le : f (.interval r) .aux ≤
          intervalLen I l u r * (u (intervalRep I l u r) - l (intervalRep I l u r)) :=
        f.le_cap (.interval r) .aux
      have hsink_eq := hsink_sat r
      have hlu := hl_le_u (intervalRep I l u r)
      rw [Nat.mul_sub] at haux_le
      have hmul_le : intervalLen I l u r * l (intervalRep I l u r) ≤
          intervalLen I l u r * u (intervalRep I l u r) :=
        Nat.mul_le_mul_left _ hlu
      omega
    -- Step 2: Stitch McNaughton wrap-around sub-schedules across all `K` homogeneous intervals!
    let eJ : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
    let slotIdx (t : Fin (I.horizon + 1)) : Fin (intervalCount I l u) :=
      Classical.choose (existsUnique_interval_of_slot I l u t)
    have hslotIdx_mem : ∀ t : Fin (I.horizon + 1), t ∈ intervalFinset I l u (slotIdx t) :=
      fun t ↦ (Classical.choose_spec (existsUnique_interval_of_slot I l u t)).1
    have hslotIdx_eq : ∀ {t : Fin (I.horizon + 1)} {r : Fin (intervalCount I l u)},
        t ∈ intervalFinset I l u r → slotIdx t = r := fun {t r} ht ↦
      ((Classical.choose_spec (existsUnique_interval_of_slot I l u t)).2 r ht).symm
    let xVol (r : Fin (intervalCount I l u)) (i : Fin (Fintype.card J)) : ℕ :=
      f (.job (eJ i)) (.interval r)
    have hmc : ∀ r : Fin (intervalCount I l u),
        (∀ (off : Fin (intervalLen I l u r)) (p₁ p₂ : Fin I.numProcs) (i : Fin (Fintype.card J)),
          mcnaughtonAssign (xVol r) p₁ off = some i →
          mcnaughtonAssign (xVol r) p₂ off = some i → p₁ = p₂) ∧
        (∀ i : Fin (Fintype.card J),
          (Finset.univ.filter fun off : Fin (intervalLen I l u r) ↦
            ∃ p : Fin I.numProcs, mcnaughtonAssign (xVol r) p off = some i).card = xVol r i) ∧
        (∀ off : Fin (intervalLen I l u r),
          l (intervalRep I l u r) ≤
            (Finset.univ.filter fun p : Fin I.numProcs ↦
              (mcnaughtonAssign (xVol r) p off).isSome = true).card ∧
          (Finset.univ.filter fun p : Fin I.numProcs ↦
            (mcnaughtonAssign (xVol r) p off).isSome = true).card ≤
            u (intervalRep I l u r)) := by
      intro r
      have hsum_eq : ∑ i : Fin (Fintype.card J), xVol r i = ∑ j : J, f (.job j) (.interval r) :=
        Fintype.sum_equiv eJ (xVol r) (fun j ↦ f (.job j) (.interval r)) (fun _ ↦ rfl)
      have hx_le : ∀ i : Fin (Fintype.card J), xVol r i ≤ intervalLen I l u r := by
        intro i
        have hc := f.le_cap (.job (eJ i)) (.interval r)
        dsimp only [N, compressedFlowNetwork] at hc
        change xVol r i ≤ _ at hc
        split_ifs at hc <;> omega
      exact mcnaughton_spec (intervalLen_pos I l u r) (xVol r) hx_le
        (hl_le_u (intervalRep I l u r)) (hu_le_m (intervalRep I l u r))
        (hsum_eq ▸ (hint_bounds r).1) (hsum_eq ▸ (hint_bounds r).2)
    let S : Schedule I :=
      { assign := fun p t ↦
          let off : Fin (intervalLen I l u (slotIdx t)) :=
            ⟨t.val - intervalLo I l u (slotIdx t), by
              have ht := hslotIdx_mem t
              simp only [intervalFinset, Finset.mem_filter, Finset.mem_univ, true_and] at ht
              unfold intervalLen; omega⟩
          (mcnaughtonAssign (xVol (slotIdx t)) p off).map eJ }
    refine ⟨S, ⟨?_, ?_, ?_⟩, ?_⟩
    · -- Execution interval feasibility:
      intro p t j hassign
      dsimp only [S] at hassign
      cases hm : mcnaughtonAssign (xVol (slotIdx t)) p _ with
      | none => rw [hm] at hassign; cases hassign
      | some i =>
        rw [hm] at hassign
        have hj : eJ i = j := Option.some.inj hassign
        subst hj
        rw [mem_execInterval_iff_rep I (slotIdx t) (eJ i) (hslotIdx_mem t)]
        by_contra hnot
        have hcap0 : N.cap (.job (eJ i)) (.interval (slotIdx t)) = 0 := by
          simp [N, compressedFlowNetwork, hnot]
        have hx0 : xVol (slotIdx t) i = 0 := hzero_other _ _ hcap0
        have hpos : 0 < xVol (slotIdx t) i := by
          rw [← (hmc (slotIdx t)).2.1 i]
          exact Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p, hm⟩⟩
        omega
    · -- No parallel execution:
      intro t k₁ k₂ j h1 h2
      dsimp only [S] at h1 h2
      cases hm1 : mcnaughtonAssign (xVol (slotIdx t)) k₁ _ with
      | none => rw [hm1] at h1; cases h1
      | some i₁ =>
        cases hm2 : mcnaughtonAssign (xVol (slotIdx t)) k₂ _ with
        | none => rw [hm2] at h2; cases h2
        | some i₂ =>
          rw [hm1] at h1; rw [hm2] at h2
          have hi : i₁ = i₂ := eJ.injective ((Option.some.inj h1).trans (Option.some.inj h2).symm)
          subst hi
          exact (hmc (slotIdx t)).1 _ k₁ k₂ i₁ hm1 hm2
    · -- Exact job completion volume:
      intro j
      rw [Schedule.volJob_eq_card, ← biUnion_intervalFinset I l u, Finset.filter_biUnion,
        Finset.card_biUnion (fun r₁ _ r₂ _ hne ↦
          (intervalFinset_disjoint I l u hne).mono
            (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
      rw [← hjob_out j]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      let i := eJ.symm j
      have hi_eq : eJ i = j := eJ.apply_symm_apply j
      rw [← hi_eq]
      change ((intervalFinset I l u r).filter fun t ↦ S.runsAt (eJ i) t).card = xVol r i
      rw [← (hmc r).2.1 i]
      refine Finset.card_bij
        (fun t ht ↦ ⟨t.val - intervalLo I l u r, by
          have ht' := (Finset.mem_filter.mp ht).1
          simp only [intervalFinset, Finset.mem_filter, Finset.mem_univ, true_and] at ht'
          unfold intervalLen; omega⟩)
        (fun t ht ↦ ?_) (fun t₁ ht₁ t₂ ht₂ heq ↦ ?_) (fun off hoff ↦ ?_)
      · have htm := Finset.mem_filter.mp ht
        have hr_eq : slotIdx t = r := hslotIdx_eq htm.1
        obtain ⟨p, hp⟩ := htm.2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, p, ?_⟩
        dsimp only [S] at hp
        cases hm : mcnaughtonAssign (xVol (slotIdx t)) p _ with
        | none => rw [hm] at hp; cases hp
        | some i' =>
          rw [hm] at hp
          have hi' : i' = i := eJ.injective (Option.some.inj hp)
          subst hi'; subst hr_eq
          exact hm
      · have h1 := (Finset.mem_filter.mp ht₁).1
        have h2 := (Finset.mem_filter.mp ht₂).1
        simp only [intervalFinset, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        have hval := congrArg Fin.val heq
        dsimp only at hval
        exact Fin.ext (by omega)
      · obtain ⟨p, hp⟩ := (Finset.mem_filter.mp hoff).2
        have hlt_end : intervalLo I l u r + off.val < intervalEnd I l u r := by
          have := off.isLt; unfold intervalLen at this; have := intervalLo_lt_end I l u r; omega
        have hlt_h : intervalLo I l u r + off.val < I.horizon + 1 := by
          have := intervalEnd_le_horizon_succ I l u r; omega
        let t : Fin (I.horizon + 1) := ⟨intervalLo I l u r + off.val, hlt_h⟩
        have ht_in : t ∈ intervalFinset I l u r := by
          simp only [intervalFinset, Finset.mem_filter, Finset.mem_univ, true_and, t]
          exact ⟨Nat.le_add_right .., hlt_end⟩
        have hr_eq : slotIdx t = r := hslotIdx_eq ht_in
        refine ⟨t, Finset.mem_filter.mpr ⟨ht_in, p, ?_⟩, Fin.ext (by dsimp [t]; omega)⟩
        dsimp only [S]
        have h1 : ∀ (r' : Fin (intervalCount I l u)) (hr' : r' = r)
            (hpf : t.val - intervalLo I l u r' < intervalLen I l u r'),
            mcnaughtonAssign (xVol r') p ⟨t.val - intervalLo I l u r', hpf⟩ = some i := by
          rintro r' rfl hpf
          have heq_off : (⟨t.val - intervalLo I l u r', hpf⟩ : Fin (intervalLen I l u r')) = off :=
            Fin.ext (by dsimp [t]; omega)
          rw [heq_off]
          exact hp
        rw [h1 (slotIdx t) hr_eq _]
        rfl
    · -- Processor bounds at every slot `t`:
      intro t
      have ht_mem := hslotIdx_mem t
      have hlt_off : t.val - intervalLo I l u (slotIdx t) < intervalLen I l u (slotIdx t) := by
        have ht' := ht_mem
        simp only [intervalFinset, Finset.mem_filter, Finset.mem_univ, true_and] at ht'
        unfold intervalLen; omega
      have hbc_eq : busyCount S.busyPattern t =
          (Finset.univ.filter fun p : Fin I.numProcs ↦
            (mcnaughtonAssign (xVol (slotIdx t)) p
              ⟨t.val - intervalLo I l u (slotIdx t), hlt_off⟩).isSome = true).card := by
        rw [busyCount_eq_card]
        congr 1; ext p
        simp [Schedule.busyPattern_eq_isSome, S]
      rw [hbc_eq, (bounds_const_on_interval I (slotIdx t) ht_mem).1,
        (bounds_const_on_interval I (slotIdx t) ht_mem).2]
      exact (hmc (slotIdx t)).2.2 _

attribute [nolint defsWithUnderscore]
  boundChangePoints splitPoints intervalCount splitPt intervalLo intervalEnd
  intervalLen intervalRep intervalFinset instDecidableEqCompressedVertex
  instDecidableEqCompressedVertex.decEq CompressedVertex.instFintype compressedFlowNetwork

end Papers.arxiv_2307_00949

end
