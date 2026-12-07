module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haozhou Hu, Harpreet S. Dhillon, R. Michael
   Buehrer, "Foundations of Vision-Based Localization: A New Approach to Localizability Analysis
   Using Stochastic Geometry", arXiv:2409.09525 (v1), https://arxiv.org/abs/2409.09525. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_09525.RadialLaw
public import TauCeti.MeasureTheory.MeasurableSpace.List

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import TauCeti.Analysis.Normed.Module.Normalize
import TauCeti.Analysis.Normed.Module.Normalize.Measurable

/-!
# Clockwise Polar Ordering, List Measurability, and Radial Law Invariance (`arXiv:2409.09525v1`)

This module develops the clockwise angular ordering from true north `(0, 1)`, list strata
measurability, and invariance of the i.i.d. radial distribution under clockwise ordering required by
Section IV (`\label{sec:case1}`, `\label{lem4}`, `\label{lem5}`) and list transport for Sections V
and VI:

- **Clockwise angle from true north**: `clockwiseAngle p ∈ [0, 2 * π)` vanishes at north `(0, 1)`,
  equals `π / 2` at east `(1, 0)`, equals `π` at south `(0, -1)`, equals `3 * π / 2` at west
  `(-1, 0)`, and is scaling-invariant (`clockwiseAngle (r • p) = clockwiseAngle p` for `0 < r`).
- **Injective polar sorting key and clockwise-ordered points**: `polarSortKey p := toLex
  (clockwiseAngle p, ‖p‖)` is strictly injective on `PlanarPoint`, yielding canonical clockwise
  lists `clockSortedPoints s` and range vectors `clockSortedNorms s`.
- **Measurability into `List` and out of `List × List`**: `measurable_to_list_iff`,
  `measurableSet_image_list_ofFn`, `measurableSet_image_prodMap_list_ofFn`, and
  `measurable_from_list_prod_iff`.
- **Invariance of i.i.d. radial law under clockwise ordering**:
  `map_clockSortedNorms_uniformDisk_pi` proves that for `k` i.i.d. points on `uniformDisk dv`,
  sorting them by `polarSortKey` produces `k` i.i.d. `uniformDiskRadiusLaw dv` radii.

## Main declarations

- `clockwiseAngle`, `polarSortKey`, `polarSortKey_injective`: clockwise angle from north and
  injective polar lexicographic key.
- `clockSortedPoints`, `clockSortedNorms`: clockwise-sorted visible landmark list and range list.
- `measurable_to_list_iff`, `measurable_from_list_prod_iff`: list measurability characterizations.
- `map_clockSortedNorms_uniformDisk_pi`: radial distribution invariance under clockwise sorting.

## Source correspondence

- `IEEE-2024_Final.tex` (`arXiv:2409.09525v1`):
  - Section IV (`\label{sec:case1}`, Fig. 2a `\label{fig:c1-model-1}`, `\label{def:c1-f}`,
    `\label{lem4}`, `\label{lem5}`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_2409_09525

/-! ### Clockwise Angle from True North and Injective Polar Sorting Key -/

/-- Complex helper encoding `p = (x, y) ∈ ℝ²` as `y + x * I` so `Complex.arg` measures signed
clockwise angle from true north `(0, 1)`. -/
def northComplex (p : PlanarPoint) : ℂ :=
  (p 1 : ℂ) + (p 0 : ℂ) * Complex.I

theorem northComplex_def (p : PlanarPoint) :
    northComplex p = (p 1 : ℂ) + (p 0 : ℂ) * Complex.I := by
  unfold northComplex
  rfl

@[simp, grind =]
theorem northComplex_re (p : PlanarPoint) : (northComplex p).re = p 1 := by
  simp [northComplex_def]

@[simp, grind =]
theorem northComplex_im (p : PlanarPoint) : (northComplex p).im = p 0 := by
  simp [northComplex_def]

@[simp, grind =]
theorem northComplex_zero : northComplex 0 = 0 := by
  simp [northComplex_def]

theorem northComplex_injective : Function.Injective northComplex := by
  intro p q hpq
  ext i
  fin_cases i
  · simpa using congrArg Complex.im hpq
  · simpa using congrArg Complex.re hpq

theorem norm_northComplex (p : PlanarPoint) : ‖northComplex p‖ = ‖p‖ := by
  have h1 : ‖northComplex p‖ ^ 2 = p 1 ^ 2 + p 0 ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [sq]
  have h2 : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
    simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  nlinarith [norm_nonneg (northComplex p), norm_nonneg p]

theorem northComplex_smul (r : ℝ) (p : PlanarPoint) :
    northComplex (r • p) = (r : ℂ) * northComplex p := by
  apply Complex.ext
  · simp [northComplex_def, PiLp.smul_apply, smul_eq_mul]
  · simp [northComplex_def, PiLp.smul_apply, smul_eq_mul]

@[fun_prop]
theorem continuous_northComplex : Continuous northComplex := by
  unfold northComplex
  have h0 : Continuous fun p : PlanarPoint ↦ p 0 :=
    (continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)
  have h1 : Continuous fun p : PlanarPoint ↦ p 1 :=
    (continuous_apply 1).comp (PiLp.continuous_ofLp 2 _)
  fun_prop

@[fun_prop]
theorem measurable_northComplex : Measurable northComplex :=
  continuous_northComplex.measurable

/-- Clockwise angle `θ(p) ∈ [0, 2 * π)` measured clockwise from true north `(0, 1)` (with
`clockwiseAngle 0 = 0`). -/
def clockwiseAngle (p : PlanarPoint) : ℝ :=
  let a := Complex.arg (northComplex p)
  if 0 ≤ a then a else a + 2 * π

theorem clockwiseAngle_def (p : PlanarPoint) :
    clockwiseAngle p =
      let a := Complex.arg (northComplex p)
      if 0 ≤ a then a else a + 2 * π := by
  unfold clockwiseAngle
  rfl

theorem clockwiseAngle_nonneg (p : PlanarPoint) : 0 ≤ clockwiseAngle p := by
  rw [clockwiseAngle_def]
  dsimp only
  split_ifs with h
  · exact h
  · have hgt := Complex.neg_pi_lt_arg (northComplex p)
    linarith [Real.pi_pos]

theorem clockwiseAngle_lt_two_pi (p : PlanarPoint) : clockwiseAngle p < 2 * π := by
  rw [clockwiseAngle_def]
  dsimp only
  split_ifs with h
  · have hle := Complex.arg_le_pi (northComplex p)
    linarith [Real.pi_pos]
  · linarith

theorem clockwiseAngle_mem_Ico (p : PlanarPoint) : clockwiseAngle p ∈ Ico 0 (2 * π) :=
  ⟨clockwiseAngle_nonneg p, clockwiseAngle_lt_two_pi p⟩

@[simp, grind =]
theorem clockwiseAngle_zero : clockwiseAngle 0 = 0 := by
  simp [clockwiseAngle_def]

/-- Clockwise angle of true north `(0, 1)` is `0`. -/
theorem clockwiseAngle_north : clockwiseAngle (!₂[0, 1] : PlanarPoint) = 0 := by
  have hn : northComplex (!₂[0, 1] : PlanarPoint) = 1 := by
    apply Complex.ext
    · simp [northComplex_def]
    · simp [northComplex_def]
  simp [clockwiseAngle_def, hn]

/-- Clockwise angle of east `(1, 0)` is `π / 2`. -/
theorem clockwiseAngle_east : clockwiseAngle (!₂[1, 0] : PlanarPoint) = π / 2 := by
  have he : northComplex (!₂[1, 0] : PlanarPoint) = Complex.I := by
    apply Complex.ext
    · simp [northComplex_def]
    · simp [northComplex_def]
  rw [clockwiseAngle_def, he]
  dsimp only
  rw [Complex.arg_I, ite_eq_left_iff.mpr fun h ↦ absurd (by positivity) h]

/-- Clockwise angle of south `(0, -1)` is `π`. -/
theorem clockwiseAngle_south : clockwiseAngle (!₂[0, -1] : PlanarPoint) = π := by
  have hs : northComplex (!₂[0, -1] : PlanarPoint) = -1 := by
    apply Complex.ext
    · simp [northComplex_def]
    · simp [northComplex_def]
  rw [clockwiseAngle_def, hs]
  dsimp only
  rw [Complex.arg_neg_one, ite_eq_left_iff.mpr fun h ↦ absurd Real.pi_pos.le h]

/-- Clockwise angle of west `(-1, 0)` is `3 * π / 2`. -/
theorem clockwiseAngle_west : clockwiseAngle (!₂[-1, 0] : PlanarPoint) = 3 * π / 2 := by
  have hw : northComplex (!₂[-1, 0] : PlanarPoint) = -Complex.I := by
    apply Complex.ext
    · simp [northComplex_def]
    · simp [northComplex_def]
  have hneg : ¬ (0 : ℝ) ≤ -(π / 2) := by
    linarith [Real.pi_pos]
  rw [clockwiseAngle_def, hw]
  dsimp only
  rw [Complex.arg_neg_I, ite_eq_right_iff.mpr fun h ↦ absurd h hneg]
  ring

/-- Clockwise angle is invariant under positive radial scaling `r • p` (`0 < r`). -/
theorem clockwiseAngle_smul_of_pos {r : ℝ} (hr : 0 < r) (p : PlanarPoint) :
    clockwiseAngle (r • p) = clockwiseAngle p := by
  rw [clockwiseAngle_def, clockwiseAngle_def, northComplex_smul, Complex.arg_real_mul _ hr]

@[fun_prop]
theorem measurable_clockwiseAngle : Measurable clockwiseAngle := by
  unfold clockwiseAngle
  have hm : Measurable fun p : PlanarPoint ↦ Complex.arg (northComplex p) :=
    Complex.measurable_arg.comp measurable_northComplex
  exact Measurable.ite (measurableSet_le measurable_const hm) hm (hm.add_const (2 * π))

theorem arg_northComplex_eq_of_clockwiseAngle_eq {p q : PlanarPoint}
    (h : clockwiseAngle p = clockwiseAngle q) :
    Complex.arg (northComplex p) = Complex.arg (northComplex q) := by
  rw [clockwiseAngle_def, clockwiseAngle_def] at h
  dsimp only at h
  have hp_le := Complex.arg_le_pi (northComplex p)
  have hq_le := Complex.arg_le_pi (northComplex q)
  have hp_gt := Complex.neg_pi_lt_arg (northComplex p)
  have hq_gt := Complex.neg_pi_lt_arg (northComplex q)
  split_ifs at h with hp hq hq
  · exact h
  · exfalso
    linarith
  · exfalso
    linarith
  · linarith

/-- Canonical lexicographic polar sorting key `(clockwiseAngle p, ‖p‖)` on `PlanarPoint`. -/
def polarSortKey (p : PlanarPoint) : ℝ ×ₗ ℝ :=
  toLex (clockwiseAngle p, ‖p‖)

theorem polarSortKey_def (p : PlanarPoint) :
    polarSortKey p = toLex (clockwiseAngle p, ‖p‖) := by
  unfold polarSortKey
  rfl

/-- `polarSortKey` is strictly injective on `PlanarPoint`: distinct points in `ℝ²` never share both
clockwise angle and Euclidean norm. -/
theorem polarSortKey_injective : Function.Injective polarSortKey := by
  intro p q hpq
  rw [polarSortKey_def, polarSortKey_def] at hpq
  have hpair : (clockwiseAngle p, ‖p‖) = (clockwiseAngle q, ‖q‖) :=
    congrArg ofLex hpq
  have hang := arg_northComplex_eq_of_clockwiseAngle_eq (congrArg Prod.fst hpair)
  have hnorm_p : ‖p‖ = ‖q‖ := congrArg Prod.snd hpair
  have hnorm : ‖northComplex p‖ = ‖northComplex q‖ := by
    rw [norm_northComplex, norm_northComplex, hnorm_p]
  exact northComplex_injective (Complex.ext_norm_arg hnorm hang)

/-- Clockwise-sorted list of a finite landmark set `s : Finset PlanarPoint`, ordered by
`polarSortKey` (`clockwiseAngle` from north, with radial tie-breaker). -/
def clockSortedPoints (s : Finset PlanarPoint) : List PlanarPoint :=
  s.toList.mergeSort (fun p q ↦ decide (polarSortKey p ≤ polarSortKey q))

theorem clockSortedPoints_def (s : Finset PlanarPoint) :
    clockSortedPoints s =
      s.toList.mergeSort (fun p q ↦ decide (polarSortKey p ≤ polarSortKey q)) := by
  unfold clockSortedPoints
  rfl

theorem clockSortedPoints_perm (s : Finset PlanarPoint) :
    (clockSortedPoints s).Perm s.toList := by
  rw [clockSortedPoints_def]
  exact List.mergeSort_perm _ _

@[simp, grind =]
theorem length_clockSortedPoints (s : Finset PlanarPoint) :
    (clockSortedPoints s).length = s.card :=
  (clockSortedPoints_perm s).length_eq.trans s.length_toList

@[simp, grind =]
theorem clockSortedPoints_empty : clockSortedPoints ∅ = [] := by
  simp [clockSortedPoints_def]

theorem nodup_clockSortedPoints (s : Finset PlanarPoint) :
    (clockSortedPoints s).Nodup :=
  (clockSortedPoints_perm s).nodup_iff.mpr s.nodup_toList

@[simp, grind =]
theorem mem_clockSortedPoints {s : Finset PlanarPoint} {p : PlanarPoint} :
    p ∈ clockSortedPoints s ↔ p ∈ s :=
  (clockSortedPoints_perm s).mem_iff.trans Finset.mem_toList

theorem pairwise_le_clockSortedPoints (s : Finset PlanarPoint) :
    (clockSortedPoints s).Pairwise (fun p q ↦ polarSortKey p ≤ polarSortKey q) := by
  rw [clockSortedPoints_def]
  exact (List.pairwise_mergeSort
    (fun _ _ _ hab hbc ↦ decide_eq_true ((of_decide_eq_true hab).trans (of_decide_eq_true hbc)))
    (fun a b ↦ by simp [le_total (polarSortKey a) (polarSortKey b)]) s.toList).imp
    of_decide_eq_true

theorem pairwise_lt_clockSortedPoints (s : Finset PlanarPoint) :
    (clockSortedPoints s).Pairwise (fun p q ↦ polarSortKey p < polarSortKey q) :=
  ((pairwise_le_clockSortedPoints s).and (nodup_clockSortedPoints s)).imp
    fun {_ _} ⟨hle, hne⟩ ↦ lt_of_le_of_ne hle (fun heq ↦ hne (polarSortKey_injective heq))

/-- Uniqueness of `clockSortedPoints s`: any permutation of `s.toList` sorted by `polarSortKey`
equals `clockSortedPoints s`. -/
theorem eq_clockSortedPoints_of_perm_of_pairwise {s : Finset PlanarPoint} {l : List PlanarPoint}
    (hperm : l.Perm s.toList) (hpair : l.Pairwise (fun p q ↦ polarSortKey p ≤ polarSortKey q)) :
    l = clockSortedPoints s :=
  List.Perm.eq_of_pairwise
    (fun _ _ _ _ hab hba ↦ polarSortKey_injective (le_antisymm hab hba))
    hpair (pairwise_le_clockSortedPoints s) (hperm.trans (clockSortedPoints_perm s).symm)

/-- Clockwise-ordered list of Euclidean ranges `[‖p_1‖, ..., ‖p_k‖]` for `s : Finset PlanarPoint`.
-/
def clockSortedNorms (s : Finset PlanarPoint) : List ℝ :=
  (clockSortedPoints s).map (‖·‖)

theorem clockSortedNorms_def (s : Finset PlanarPoint) :
    clockSortedNorms s = (clockSortedPoints s).map (‖·‖) := by
  unfold clockSortedNorms
  rfl

@[simp, grind =]
theorem length_clockSortedNorms (s : Finset PlanarPoint) :
    (clockSortedNorms s).length = s.card := by
  rw [clockSortedNorms_def, List.length_map, length_clockSortedPoints]

@[simp, grind =]
theorem clockSortedNorms_empty : clockSortedNorms ∅ = [] := by
  simp [clockSortedNorms_def]

/-! ### List Strata Measurability Infrastructure -/

/-- A map `L : Ω → List α` is measurable (for `TauCeti.instMeasurableSpaceList`) if and only if
`ω ↦ (L ω).length` is measurable and `ω ↦ (L ω).getD i a₀` is measurable for every `i : ℕ`
(given an inhabited default `a₀ : α`). -/
theorem measurable_to_list_iff {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] (a₀ : α)
    {L : Ω → List α} :
    Measurable L ↔
      Measurable (fun ω ↦ (L ω).length) ∧ ∀ i : ℕ, Measurable (fun ω ↦ (L ω).getD i a₀) := by
  refine ⟨fun hL ↦ ⟨measurable_list_length.comp hL, fun i ↦ (measurable_list_getD i a₀).comp hL⟩,
    ?_⟩
  rintro ⟨hlen, hget⟩
  rw [instMeasurableSpaceList, measurable_comap_iff]
  intro s hs
  let mkSigma (n : ℕ) : (Fin n → α) → Σ m : ℕ, Fin m → α :=
    Sigma.mk (β := fun m ↦ Fin m → α) n
  have hmk (n : ℕ) : Measurable (mkSigma n) := measurable_iff_le_map.2 (iInf_le _ n)
  have hpre : (List.equivSigmaTuple ∘ L) ⁻¹' s =
      ⋃ n : ℕ, {ω | (L ω).length = n} ∩
        (fun ω (i : Fin n) ↦ (L ω).getD i.1 a₀) ⁻¹' (mkSigma n ⁻¹' s) := by
    ext ω
    simp only [mem_preimage, Function.comp_apply, mem_iUnion, mem_inter_iff, mem_ofPred_eq,
      mkSigma]
    have hfun : (fun i : Fin (L ω).length ↦ (L ω).getD i.1 a₀) =
        fun i : Fin (L ω).length ↦ (L ω)[i.1] := by
      ext i
      exact List.getD_eq_getElem (L ω) a₀ i.isLt
    have heq : (⟨(L ω).length, fun i : Fin (L ω).length ↦ (L ω).getD i.1 a₀⟩ :
        Σ m : ℕ, Fin m → α) = List.equivSigmaTuple (L ω) := by
      rw [hfun]
      rfl
    constructor
    · intro hmem
      refine ⟨(L ω).length, rfl, ?_⟩
      rw [heq]
      exact hmem
    · rintro ⟨n, hn, hmem⟩
      subst hn
      rw [← heq]
      exact hmem
  rw [hpre]
  refine MeasurableSet.iUnion fun n ↦
    (hlen (measurableSet_singleton n)).inter ?_
  exact (measurable_pi_iff.mpr fun i ↦ hget i.1) (hs.preimage (hmk n))

/-- Single-list strata image measurability: for any measurable set `s ⊆ Fin m → α`,
`List.ofFn '' s` is measurable in `List α`. -/
theorem measurableSet_image_list_ofFn {α : Type*} [MeasurableSpace α] {m : ℕ}
    {s : Set (Fin m → α)} (hs : MeasurableSet s) :
    MeasurableSet (List.ofFn '' s : Set (List α)) := by
  classical
  let ind : List α → Bool := fun l ↦
    if hm : l.length = m then
      decide ((fun i : Fin m ↦ l[i.1]'(i.2.trans_eq hm.symm)) ∈ s)
    else false
  have hind : Measurable ind := by
    refine measurable_from_list_iff.mpr fun k ↦ ?_
    by_cases hk : k = m
    · subst hk
      have heq : (fun g : Fin k → α ↦ ind (List.ofFn g)) = fun g ↦ decide (g ∈ s) := by
        ext g
        simp [ind]
      rw [heq]
      refine fun u _ ↦ ?_
      have hu : (fun g : Fin k → α ↦ decide (g ∈ s)) ⁻¹' u =
          if true ∈ u then (if false ∈ u then univ else s)
          else (if false ∈ u then sᶜ else ∅) := by
        ext g
        by_cases hg : g ∈ s
        · by_cases ht : true ∈ u
          · by_cases hf : false ∈ u
            · simp [hg, ht, hf]
            · simp [hg, ht, hf]
          · by_cases hf : false ∈ u
            · simp [hg, ht, hf]
            · simp [hg, ht, hf]
        · by_cases ht : true ∈ u
          · by_cases hf : false ∈ u
            · simp [hg, ht, hf]
            · simp [hg, ht, hf]
          · by_cases hf : false ∈ u
            · simp [hg, ht, hf]
            · simp [hg, ht, hf]
      rw [hu]
      split_ifs
      · exact MeasurableSet.univ
      · exact hs
      · exact hs.compl
      · exact MeasurableSet.empty
    · have heq : (fun g : Fin k → α ↦ ind (List.ofFn g)) = fun _ ↦ false := by
        ext g
        simp [ind, hk]
      rw [heq]
      exact measurable_const
  have himg : (List.ofFn '' s : Set (List α)) = ind ⁻¹' {true} := by
    ext l
    simp only [mem_image, mem_preimage, mem_singleton_iff, ind]
    constructor
    · rintro ⟨g, hg, rfl⟩
      simp [hg]
    · intro hl
      split_ifs at hl with hm
      · subst hm
        exact ⟨fun i ↦ l[i.1], of_decide_eq_true hl, List.ofFn_getElem⟩
  rw [himg]
  exact hind (measurableSet_singleton true)

/-- Product strata image measurability: for any measurable `s ⊆ (Fin m → α) × (Fin n → β)`,
`Prod.map List.ofFn List.ofFn '' s` is measurable in `List α × List β`. -/
theorem measurableSet_image_prodMap_list_ofFn {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {m n : ℕ} {s : Set ((Fin m → α) × (Fin n → β))} (hs : MeasurableSet s) :
    MeasurableSet (Prod.map List.ofFn List.ofFn '' s : Set (List α × List β)) := by
  let C : Set (Set ((Fin m → α) × (Fin n → β))) :=
    Set.image2 (· ×ˢ ·) {u : Set (Fin m → α) | MeasurableSet u}
      {v : Set (Fin n → β) | MeasurableSet v}
  have hs' : MeasurableSet[MeasurableSpace.generateFrom C] s := by
    rwa [← generateFrom_prod] at hs
  refine MeasurableSpace.generateFrom_induction C
    (fun t _ ↦ MeasurableSet (Prod.map List.ofFn List.ofFn '' t : Set (List α × List β)))
    ?_ ?_ ?_ ?_ s hs'
  · rintro _ ⟨u, hu, v, hv, rfl⟩ _
    have hprod : (Prod.map List.ofFn List.ofFn '' (u ×ˢ v) : Set (List α × List β)) =
        (List.ofFn '' u) ×ˢ (List.ofFn '' v) := Set.prodMap_image_prod List.ofFn List.ofFn u v
    rw [hprod]
    exact (measurableSet_image_list_ofFn hu).prod (measurableSet_image_list_ofFn hv)
  · simp
  · intro t _ ht
    have hinj : Function.Injective (Prod.map (List.ofFn : (Fin m → α) → List α)
        (List.ofFn : (Fin n → β) → List β)) :=
      List.ofFn_injective.prodMap List.ofFn_injective
    have hdiff : Prod.map List.ofFn List.ofFn '' tᶜ =
        (Prod.map List.ofFn List.ofFn '' (univ : Set ((Fin m → α) × (Fin n → β)))) \
          (Prod.map List.ofFn List.ofFn '' t) := by
      rw [← image_sdiff hinj, compl_eq_univ_sdiff]
    have huniv : Prod.map List.ofFn List.ofFn '' (univ : Set ((Fin m → α) × (Fin n → β))) =
        (List.ofFn '' (univ : Set (Fin m → α))) ×ˢ (List.ofFn '' (univ : Set (Fin n → β))) := by
      rw [← Set.prodMap_image_prod, univ_prod_univ]
    rw [hdiff, huniv]
    exact ((measurableSet_image_list_ofFn MeasurableSet.univ).prod
      (measurableSet_image_list_ofFn MeasurableSet.univ)).diff ht
  · intro g _ hg
    rw [Set.image_iUnion]
    exact MeasurableSet.iUnion hg

/-- A map out of `List α × List β` is measurable if and only if it is measurable on every pair of
fixed-length tuple strata `(Fin m → α) × (Fin n → β)`. -/
theorem measurable_from_list_prod_iff {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {f : List α × List β → γ} :
    Measurable f ↔
      ∀ m n : ℕ, Measurable fun p : (Fin m → α) × (Fin n → β) ↦ f (List.ofFn p.1, List.ofFn p.2) :=
  by
  refine ⟨fun hf m n ↦ hf.comp (measurable_list_ofFn.prodMap measurable_list_ofFn),
    fun h t ht ↦ ?_⟩
  have hpre : f ⁻¹' t =
      ⋃ (m : ℕ) (n : ℕ),
        Prod.map List.ofFn List.ofFn ''
          ((fun p : (Fin m → α) × (Fin n → β) ↦ f (List.ofFn p.1, List.ofFn p.2)) ⁻¹' t) := by
    ext ⟨l₁, l₂⟩
    simp only [mem_preimage, mem_iUnion, mem_image, Prod.exists, Prod.map_apply, Prod.mk.injEq]
    constructor
    · intro hmem
      refine ⟨l₁.length, l₂.length, fun i ↦ l₁[i], fun j ↦ l₂[j], ?_, List.ofFn_getElem,
        List.ofFn_getElem⟩
      simpa [List.ofFn_getElem] using hmem
    · rintro ⟨m, n, g₁, g₂, hmem, rfl, rfl⟩
      exact hmem
  rw [hpre]
  exact MeasurableSet.iUnion fun m ↦ MeasurableSet.iUnion fun n ↦
    measurableSet_image_prodMap_list_ofFn (h m n ht)

/-! ### Invariance of the Conditional Radial Product Law Under Clockwise Ordering -/

/-- Reference north unit vector `(0, 1) ∈ sphere 0 1` on `PlanarPoint`. -/
def northUnitSphere : sphere (0 : PlanarPoint) 1 :=
  ⟨!₂[0, 1], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two]⟩

/-- `uniformSphereMeasure PlanarPoint` has no atoms (`NullSingletonClass`). -/
theorem nullSingletonClass_uniformSpherePlanar :
    NullSingletonClass (uniformSphereMeasure PlanarPoint) := by
  refine ⟨fun u₀ ↦ ?_⟩
  have hmap := map_sphereDirection_uniformBallMeasure northUnitSphere (0 : PlanarPoint) one_pos
  simp only [sub_zero] at hmap
  rw [← hmap, Measure.map_apply (measurable_sphereDirection northUnitSphere)
    (measurableSet_singleton u₀)]
  have hsub : sphereDirection northUnitSphere ⁻¹' {u₀} ⊆
      (ℝ ∙ (u₀ : PlanarPoint) : Submodule ℝ PlanarPoint) := by
    intro z hz
    rw [mem_preimage, mem_singleton_iff] at hz
    have hsmul := norm_smul_sphereDirection northUnitSphere z
    rw [hz] at hsmul
    exact hsmul ▸ Submodule.smul_mem _ ‖z‖ (Submodule.mem_span_singleton_self _)
  have hlt_top : (ℝ ∙ (u₀ : PlanarPoint) : Submodule ℝ PlanarPoint) ≠ ⊤ := by
    intro htop
    have hfin_top : Module.finrank ℝ (⊤ : Submodule ℝ PlanarPoint) = 2 := by
      rw [finrank_top, finrank_euclideanSpace_fin]
    have hle := finrank_span_le_card ({(u₀ : PlanarPoint)} : Set PlanarPoint) (R := ℝ)
    simp only [Set.toFinset_singleton, Finset.card_singleton] at hle
    rw [htop, hfin_top] at hle
    omega
  have hvol : (volume : Measure PlanarPoint)
      (ℝ ∙ (u₀ : PlanarPoint) : Submodule ℝ PlanarPoint) = 0 :=
    Measure.addHaar_submodule volume _ hlt_top
  exact measure_mono_null hsub (uniformBallMeasure_absolutelyContinuous one_ne_zero hvol)

/-- Sorting `k` i.i.d. uniform points in `Metric.ball 0 dv` by `polarSortKey` preserves the i.i.d.
`uniformDiskRadiusLaw dv` product distribution of their norms (`\label{lem4}`, `\label{lem5}`). -/
theorem map_clockSortedNorms_uniformDisk_pi {dv : ℝ} (hdv : 0 < dv) (k : ℕ) :
    (Measure.pi fun _ : Fin k ↦ uniformDisk dv).map
        (fun x : Fin k → PlanarPoint ↦
          fun i : Fin k ↦ (clockSortedNorms (Finset.univ.image x)).getD i.1 0) =
      Measure.pi fun _ : Fin k ↦ uniformDiskRadiusLaw dv := by
  have : IsProbabilityMeasure (uniformDisk dv) := isProbabilityMeasure_uniformDisk hdv.le
  have : IsProbabilityMeasure (uniformDiskRadiusLaw dv) :=
    isProbabilityMeasure_uniformDiskRadiusLaw hdv.le
  have : IsProbabilityMeasure (uniformSphereMeasure PlanarPoint) :=
    isProbabilityMeasure_uniformSphereMeasure
  have : NullSingletonClass (uniformSphereMeasure PlanarPoint) :=
    nullSingletonClass_uniformSpherePlanar
  have : IsProbabilityMeasure (betaMeasure 2 1) := isProbabilityMeasureBeta two_pos one_pos
  let polar1 : PlanarPoint → sphere (0 : PlanarPoint) 1 × ℝ :=
    fun z ↦ (sphereDirection northUnitSphere z, ‖z‖)
  have hpolar1_meas : Measurable polar1 :=
    (measurable_sphereDirection northUnitSphere).prodMk measurable_norm
  have hpolar1_map : (uniformDisk dv).map polar1 =
      (uniformSphereMeasure PlanarPoint).prod (uniformDiskRadiusLaw dv) := by
    have hbase := map_sphereDirection_prod_uniformBallMeasure northUnitSphere (0 : PlanarPoint) hdv
    have hfin_eq : (Module.finrank ℝ PlanarPoint : ℝ) = 2 := by
      rw [finrank_euclideanSpace_fin]
      norm_num
    let polarNorm : PlanarPoint → sphere (0 : PlanarPoint) 1 × ℝ :=
      fun z ↦ (sphereDirection northUnitSphere (z - 0), ‖z - 0‖ / dv)
    have hpN : Measurable polarNorm :=
      ((measurable_sphereDirection northUnitSphere).comp
          (measurable_id.sub measurable_const)).prodMk
        ((measurable_norm.comp (measurable_id.sub measurable_const)).div_const dv)
    have hcomp : polar1 = Prod.map id (dv * ·) ∘ polarNorm := by
      ext z
      · simp [polar1, polarNorm]
      · simp [polar1, polarNorm, mul_div_cancel₀ _ hdv.ne']
    have hmul : Measurable fun t : ℝ ↦ dv * t := by fun_prop
    rw [uniformDisk_def, hcomp, ← Measure.map_map (measurable_id.prodMap hmul) hpN]
    change Measure.map (Prod.map id (dv * ·))
        (Measure.map (fun x ↦ (sphereDirection northUnitSphere (x - 0), ‖x - 0‖ / dv))
          (uniformBallMeasure 0 dv)) = _
    rw [hbase, hfin_eq, ← Measure.map_prod_map _ _ measurable_id hmul, Measure.map_id,
      ← uniformDiskRadiusLaw_eq_map_beta hdv.le]
  let μS : Measure (Fin k → sphere (0 : PlanarPoint) 1) :=
    Measure.pi fun _ : Fin k ↦ uniformSphereMeasure PlanarPoint
  let μR : Measure (Fin k → ℝ) :=
    Measure.pi fun _ : Fin k ↦ uniformDiskRadiusLaw dv
  let polarTuple : (Fin k → PlanarPoint) →
      (Fin k → sphere (0 : PlanarPoint) 1) × (Fin k → ℝ) :=
    fun x ↦ (fun i ↦ sphereDirection northUnitSphere (x i), fun i ↦ ‖x i‖)
  have hpolarK_mp : MeasurePreserving polarTuple
      (Measure.pi fun _ : Fin k ↦ uniformDisk dv) (μS.prod μR) := by
    have hpi_mp : MeasurePreserving (fun x : Fin k → PlanarPoint ↦ fun i ↦ polar1 (x i))
        (Measure.pi fun _ : Fin k ↦ uniformDisk dv)
        (Measure.pi fun _ : Fin k ↦
          (uniformSphereMeasure PlanarPoint).prod (uniformDiskRadiusLaw dv)) := by
      refine ⟨measurable_pi_iff.mpr fun i ↦ hpolar1_meas.comp (measurable_pi_apply i), ?_⟩
      have := MeasureTheory.Measure.pi_map_pi (fun _ : Fin k ↦ hpolar1_meas.aemeasurable)
        (μ := fun _ : Fin k ↦ uniformDisk dv)
      simpa [hpolar1_map] using this
    exact (measurePreserving_arrowProdEquivProdArrow
      (sphere (0 : PlanarPoint) 1) ℝ (Fin k)
      (fun _ : Fin k ↦ uniformSphereMeasure PlanarPoint)
      (fun _ : Fin k ↦ uniformDiskRadiusLaw dv)).comp hpi_mp
  let sortBySphere :
      (Fin k → sphere (0 : PlanarPoint) 1) × (Fin k → ℝ) → (Fin k → ℝ) :=
    fun p ↦ p.2 ∘ Tuple.sort (fun j : Fin k ↦ clockwiseAngle (p.1 j : PlanarPoint))
  have hsortBySphere_meas : Measurable sortBySphere := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    let permSet (σ : Equiv.Perm (Fin k)) : Set (Fin k → sphere (0 : PlanarPoint) 1) :=
      {u | Tuple.sort (fun j : Fin k ↦ clockwiseAngle (u j : PlanarPoint)) = σ}
    have hpermSet_meas (σ : Equiv.Perm (Fin k)) : MeasurableSet (permSet σ) := by
      have hset : permSet σ =
          ⋂ (a : Fin k) (b : Fin k) (_ : a < b),
            {u | clockwiseAngle (u (σ a) : PlanarPoint) <
                  clockwiseAngle (u (σ b) : PlanarPoint) ∨
                (clockwiseAngle (u (σ a) : PlanarPoint) =
                  clockwiseAngle (u (σ b) : PlanarPoint) ∧ σ a ≤ σ b)} := by
        ext u
        simp only [permSet, mem_ofPred_eq, mem_iInter]
        rw [eq_comm, Tuple.eq_sort_iff]
        constructor
        · rintro ⟨hmono, hstab⟩ a b hab
          rcases (hmono hab.le).lt_or_eq with hlt | heq
          · exact Or.inl hlt
          · exact Or.inr ⟨heq, hstab hab.le heq⟩
        · intro h
          refine ⟨fun a b hab ↦ ?_, fun a b hab heq ↦ ?_⟩
          · rcases hab.eq_or_lt with rfl | hlt
            · exact le_rfl
            · rcases h a b hlt with hlt' | ⟨heq', _⟩
              · exact hlt'.le
              · exact heq'.le
          · rcases hab.eq_or_lt with rfl | hlt
            · exact le_rfl
            · rcases h a b hlt with hlt' | ⟨_, hle⟩
              · exact absurd heq hlt'.ne
              · exact hle
      rw [hset]
      refine MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun b ↦
        MeasurableSet.iInter fun _ ↦ ?_
      have hma : Measurable fun u : Fin k → sphere (0 : PlanarPoint) 1 ↦
          clockwiseAngle (u (σ a) : PlanarPoint) :=
        measurable_clockwiseAngle.comp (measurable_subtype_coe.comp (measurable_pi_apply (σ a)))
      have hmb : Measurable fun u : Fin k → sphere (0 : PlanarPoint) 1 ↦
          clockwiseAngle (u (σ b) : PlanarPoint) :=
        measurable_clockwiseAngle.comp (measurable_subtype_coe.comp (measurable_pi_apply (σ b)))
      by_cases hle : σ a ≤ σ b
      · have heq_set : {u : Fin k → sphere (0 : PlanarPoint) 1 |
            clockwiseAngle (u (σ a) : PlanarPoint) <
              clockwiseAngle (u (σ b) : PlanarPoint) ∨
            (clockwiseAngle (u (σ a) : PlanarPoint) =
              clockwiseAngle (u (σ b) : PlanarPoint) ∧ σ a ≤ σ b)} =
            {u | clockwiseAngle (u (σ a) : PlanarPoint) ≤
              clockwiseAngle (u (σ b) : PlanarPoint)} := by
          ext u
          simp [hle, le_iff_lt_or_eq]
        rw [heq_set]
        exact measurableSet_le hma hmb
      · have heq_set : {u : Fin k → sphere (0 : PlanarPoint) 1 |
            clockwiseAngle (u (σ a) : PlanarPoint) <
              clockwiseAngle (u (σ b) : PlanarPoint) ∨
            (clockwiseAngle (u (σ a) : PlanarPoint) =
              clockwiseAngle (u (σ b) : PlanarPoint) ∧ σ a ≤ σ b)} =
            {u | clockwiseAngle (u (σ a) : PlanarPoint) <
              clockwiseAngle (u (σ b) : PlanarPoint)} := by
          ext u
          simp [hle]
        rw [heq_set]
        exact measurableSet_lt hma hmb
    have hsum : (fun p : (Fin k → sphere (0 : PlanarPoint) 1) × (Fin k → ℝ) ↦
        sortBySphere p i) =
        fun p ↦ ∑ σ : Equiv.Perm (Fin k),
          (permSet σ ×ˢ (univ : Set (Fin k → ℝ))).indicator (fun q ↦ q.2 (σ i)) p := by
      ext ⟨u, r⟩
      have hsingle : ∀ σ : Equiv.Perm (Fin k),
          (permSet σ ×ˢ (univ : Set (Fin k → ℝ))).indicator (fun q ↦ q.2 (σ i)) (u, r) =
            if Tuple.sort (fun j : Fin k ↦ clockwiseAngle (u j : PlanarPoint)) = σ then r (σ i)
            else 0 := by
        intro σ
        by_cases hσ : Tuple.sort (fun j : Fin k ↦ clockwiseAngle (u j : PlanarPoint)) = σ
        · simp [permSet, hσ]
        · simp [permSet, hσ]
      simp [sortBySphere, hsingle]
    rw [hsum]
    refine Finset.measurable_sum Finset.univ fun σ _ ↦ ?_
    exact ((measurable_pi_apply (σ i)).comp measurable_snd).indicator
      ((hpermSet_meas σ).prod MeasurableSet.univ)
  have hae_pos : ∀ᵐ x ∂(Measure.pi fun _ : Fin k ↦ uniformDisk dv),
      ∀ i : Fin k, 0 < ‖x i‖ := by
    have := nullSingletonClass_uniformDisk hdv
    rw [ae_all_iff]
    intro i
    have h0 : (uniformDisk dv) {(0 : PlanarPoint)} = 0 := measure_singleton 0
    have hpre : (Measure.pi fun _ : Fin k ↦ uniformDisk dv) {x | x i = 0} = 0 := by
      have hm := (measurePreserving_eval (fun _ : Fin k ↦ uniformDisk dv) i).map_eq
      have h1 : (fun x : Fin k → PlanarPoint ↦ x i) ⁻¹' {(0 : PlanarPoint)} = {x | x i = 0} := rfl
      rw [← h1, ← Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton 0), hm, h0]
    have hae_ne : ∀ᵐ x ∂(Measure.pi fun _ : Fin k ↦ uniformDisk dv), x i ≠ 0 := by
      rw [ae_iff]
      simpa using hpre
    exact hae_ne.mono fun x hx ↦ norm_pos_iff.mpr hx
  have hae_u_inj : ∀ᵐ u ∂μS, Function.Injective u := by
    have hall : ∀ᵐ u ∂μS, ∀ i₁ i₂ : Fin k, i₁ ≠ i₂ → u i₁ ≠ u i₂ := by
      rw [ae_all_iff]
      intro i₁
      rw [ae_all_iff]
      intro i₂
      by_cases h : i₁ = i₂
      · exact Eventually.of_forall fun _ hne ↦ absurd h hne
      · have hind := (iIndepFun_pi (fun _ : Fin k ↦ measurable_id.aemeasurable)
          (μ := fun _ : Fin k ↦ uniformSphereMeasure PlanarPoint)).indepFun h
        have hm : μS.map (fun u : Fin k → sphere (0 : PlanarPoint) 1 ↦ (u i₁, u i₂)) =
            (uniformSphereMeasure PlanarPoint).prod (uniformSphereMeasure PlanarPoint) := by
          have h1 := (measurePreserving_eval
            (fun _ : Fin k ↦ uniformSphereMeasure PlanarPoint) i₁).map_eq
          have h2 := (measurePreserving_eval
            (fun _ : Fin k ↦ uniformSphereMeasure PlanarPoint) i₂).map_eq
          rw [hind.map_prod_eq_prod_map_map (measurable_pi_apply i₁).aemeasurable
            (measurable_pi_apply i₂).aemeasurable]
          exact congrArg₂ Measure.prod h1 h2
        have hdiag : MeasurableSet
            {p : sphere (0 : PlanarPoint) 1 × sphere (0 : PlanarPoint) 1 | p.1 = p.2} :=
          measurableSet_eq_fun measurable_fst measurable_snd
        have hnull : ((uniformSphereMeasure PlanarPoint).prod (uniformSphereMeasure PlanarPoint))
            {p | p.1 = p.2} = 0 := by
          rw [Measure.prod_apply hdiag]
          refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun a ↦ ?_)
          have hsec : Prod.mk a ⁻¹' {p | p.1 = p.2} = {a} := by
            ext b
            simp [eq_comm]
          dsimp only
          rw [hsec, measure_singleton]
          rfl
        have hpre : μS {u : Fin k → sphere (0 : PlanarPoint) 1 | u i₁ = u i₂} = 0 := by
          have h1 : (fun u : Fin k → sphere (0 : PlanarPoint) 1 ↦ (u i₁, u i₂)) ⁻¹'
              {p | p.1 = p.2} = {u | u i₁ = u i₂} := rfl
          rw [← h1, ← Measure.map_apply
            ((measurable_pi_apply i₁).prodMk (measurable_pi_apply i₂)) hdiag, hm, hnull]
        have hae_ne : ∀ᵐ u ∂μS, u i₁ ≠ u i₂ := by
          rw [ae_iff]
          simpa using hpre
        exact hae_ne.mono fun _ hne _ ↦ hne
    filter_upwards [hall] with u hu i₁ i₂ h12
    by_contra hne
    exact hu i₁ i₂ hne h12
  have hae_x_u_inj : ∀ᵐ x ∂(Measure.pi fun _ : Fin k ↦ uniformDisk dv),
      Function.Injective (fun i : Fin k ↦ sphereDirection northUnitSphere (x i)) := by
    have hfst : MeasurePreserving
        (fun x : Fin k → PlanarPoint ↦ fun i : Fin k ↦ sphereDirection northUnitSphere (x i))
        (Measure.pi fun _ : Fin k ↦ uniformDisk dv) μS :=
      measurePreserving_fst.comp hpolarK_mp
    exact hfst.quasiMeasurePreserving.ae hae_u_inj
  have hae_eq : (fun x : Fin k → PlanarPoint ↦
      fun i : Fin k ↦ (clockSortedNorms (Finset.univ.image x)).getD i.1 0) =ᵐ[
        Measure.pi fun _ : Fin k ↦ uniformDisk dv]
      (sortBySphere ∘ polarTuple) := by
    filter_upwards [hae_pos, hae_x_u_inj] with x hx_pos hu_inj
    let σ := Tuple.sort (fun j : Fin k ↦
      clockwiseAngle ((sphereDirection northUnitSphere (x j) : sphere (0 : PlanarPoint) 1) :
        PlanarPoint))
    have hx_angle : ∀ j : Fin k,
        clockwiseAngle (x j) =
          clockwiseAngle ((sphereDirection northUnitSphere (x j) : sphere (0 : PlanarPoint) 1) :
            PlanarPoint) := by
      intro j
      have hsmul := norm_smul_sphereDirection northUnitSphere (x j)
      conv_lhs => rw [← hsmul, clockwiseAngle_smul_of_pos (hx_pos j)]
    have hx_inj : Function.Injective x := by
      intro i₁ i₂ heq
      exact hu_inj (congrArg (sphereDirection northUnitSphere) heq)
    have hsorted : clockSortedPoints (Finset.univ.image x) = List.ofFn (x ∘ σ) := by
      symm
      refine eq_clockSortedPoints_of_perm_of_pairwise ?_ ?_
      · have h1 : (List.ofFn (x ∘ σ)).Perm (List.ofFn x) := σ.ofFn_comp_perm x
        have h2 : (List.ofFn x).Perm (Finset.univ.image x).toList := by
          refine (List.perm_ext_iff_of_nodup (List.nodup_ofFn.mpr hx_inj)
            (Finset.nodup_toList _)).mpr fun z ↦ ?_
          simp [List.mem_ofFn]
        exact h1.trans h2
      · rw [List.pairwise_ofFn]
        intro a b hab
        have hmono := Tuple.monotone_sort (fun j : Fin k ↦
          clockwiseAngle ((sphereDirection northUnitSphere (x j) : sphere (0 : PlanarPoint) 1) :
            PlanarPoint)) hab.le
        have hlt_ang : clockwiseAngle (x (σ a)) < clockwiseAngle (x (σ b)) := by
          rw [hx_angle (σ a), hx_angle (σ b)]
          rcases hmono.lt_or_eq with hlt | heq_ang
          · exact hlt
          · exfalso
            let ua := sphereDirection northUnitSphere (x (σ a))
            let ub := sphereDirection northUnitSphere (x (σ b))
            have hkey : polarSortKey (ua : PlanarPoint) = polarSortKey (ub : PlanarPoint) := by
              rw [polarSortKey_def, polarSortKey_def]
              congr 1
              ext
              · exact heq_ang
              · simp [ua, ub]
            have hua_eq : ua = ub := Subtype.ext (polarSortKey_injective hkey)
            exact absurd (σ.injective (hu_inj hua_eq)) hab.ne
        exact (Prod.Lex.toLex_lt_toLex.mpr (Or.inl hlt_ang)).le
    ext i
    have hlen_fn : i.1 < (List.ofFn ((‖·‖ : PlanarPoint → ℝ) ∘ x ∘ σ)).length := by
      rw [List.length_ofFn]
      exact i.isLt
    simp only [Function.comp_apply, sortBySphere, polarTuple, clockSortedNorms_def, hsorted,
      List.map_ofFn, List.getD_eq_getElem _ 0 hlen_fn, List.getElem_ofFn, σ]
  rw [Measure.map_congr hae_eq,
    ← Measure.map_map hsortBySphere_meas hpolarK_mp.measurable, hpolarK_mp.map_eq]
  ext s hs
  rw [Measure.map_apply hsortBySphere_meas hs,
    Measure.prod_apply (hsortBySphere_meas hs)]
  have hfib : ∀ u : Fin k → sphere (0 : PlanarPoint) 1,
      μR (Prod.mk u ⁻¹' (sortBySphere ⁻¹' s)) = μR s := by
    intro u
    let σu := Tuple.sort (fun j : Fin k ↦ clockwiseAngle (u j : PlanarPoint))
    have hmp_perm : MeasurePreserving
        (MeasurableEquiv.piCongrLeft (fun _ : Fin k ↦ ℝ) σu.symm) μR μR :=
      measurePreserving_piCongrLeft (fun _ : Fin k ↦ uniformDiskRadiusLaw dv) σu.symm
    have hpre : Prod.mk u ⁻¹' (sortBySphere ⁻¹' s) =
        (MeasurableEquiv.piCongrLeft (fun _ : Fin k ↦ ℝ) σu.symm) ⁻¹' s := by
      ext r
      have hr : (MeasurableEquiv.piCongrLeft (fun _ : Fin k ↦ ℝ) σu.symm) r = r ∘ σu := by
        ext j
        rw [MeasurableEquiv.coe_piCongrLeft]
        simpa using Equiv.piCongrLeft_apply_apply (fun _ : Fin k ↦ ℝ) σu.symm r (σu j)
      simp [sortBySphere, σu, hr]
    rw [hpre, hmp_perm.measure_preimage hs.nullMeasurableSet]
  simp_rw [hfib, lintegral_const, measure_univ, mul_one]
  rfl

end Papers.arxiv_2409_09525
