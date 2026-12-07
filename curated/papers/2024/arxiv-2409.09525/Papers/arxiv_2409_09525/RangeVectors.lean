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

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.EReal.Basic
public import Mathlib.Probability.ConditionalProbability
public import Papers.arxiv_2409_09525.PatternMeasurability

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Asymptotics
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Section IV: Range-Vector Localizability and High-Intensity Asymptotics (`arXiv:2409.09525v1`)

This module formalizes Section IV (*Case 1: Range Vectors*, lines 321–596) of `arXiv:2409.09525v1`:

- **Range-vector signature & noisy measurement sets (`\label{def:c1-f}`–`\label{def:c1-ploc}`)**:
  `rangeVector`, `paddedChebyshevDist`, `rangeVecDist`, `noisyRangeSet` (with additive-noise
  equivalence `mem_noisyRangeSet_iff_exists_add`), `rangeVectorOverlap`, and set-disjointness
  equivalence `localizabilityProb_noisyRangeSet_eq`.
- **Conditional & joint range laws (`\label{lem2}`–`\label{lem5}`)**:
  `map_cond_rangeVector_getD_eq_withDensity`, `prob_cond_abs_rangeVector_sub_le` across all three
  `ε`-regimes, `condLocalizabilityProb_rangeVector_eq`, and
  `map_rangeVector_restrict_visibleCount_eq_withDensity`.
- **Exact localizability & Bessel bounds (`\label{the1}`, `\label{cor1}`, Remark)**:
  `localizabilityProb_rangeVector_eq`, `localizabilityProb_rangeVector_eq_ite`,
  `localizabilityProb_rangeVector_eq_count_of_le`, `localizabilityProb_rangeVector_zero_eq`, and
  Yang–Chu inequalities `exp_div_one_add_two_mul_lt_besselI_zero` and
  `besselI_zero_lt_exp_div_sqrt_one_add_two_mul`.
- **High-intensity asymptotics (`\label{prop1}`)**:
  `tendsto_nonLocalizabilityProb_rangeVector_div_atTop`,
  `isBigO_nonLocalizabilityProb_rangeVector_atTop`,
  `tendsto_nonLocalizabilityProb_rangeVector_atTop`, and
  `tendsto_localizabilityProb_rangeVector_atTop`.
-/

public section

noncomputable section

open Asymptotics Filter Function MeasureTheory Metric ProbabilityTheory Set TauCeti
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_2409_09525

/-! ### Range-Vector Measurement, Padded Chebyshev Distance, and Noisy Range Sets -/

/-- Clockwise-ordered **range vector** `r_x = [r_1, ..., r_{N_x}]` (`\label{def:c1-f}`). -/
def rangeVector (s : Finset PlanarPoint) : List ℝ :=
  clockSortedNorms s

theorem rangeVector_def (s : Finset PlanarPoint) :
    rangeVector s = clockSortedNorms s := by
  unfold rangeVector
  rfl

@[simp, grind =]
theorem length_rangeVector (s : Finset PlanarPoint) :
    (rangeVector s).length = s.card :=
  length_clockSortedNorms s

@[simp, grind =]
theorem rangeVector_empty : rangeVector ∅ = [] :=
  clockSortedNorms_empty

theorem length_rangeVector_landmarkPattern (dv : ℝ) (x : PlanarPoint)
    (ω : PointConfig PlanarPoint) :
    (rangeVector (landmarkPattern dv x ω)).length = visibleCount dv x ω := by
  rw [length_rangeVector, visibleCount_def]

@[fun_prop]
theorem measurable_rangeVector_landmarkPattern (dv : ℝ) (x : PlanarPoint) :
    Measurable fun ω : PointConfig PlanarPoint ↦ rangeVector (landmarkPattern dv x ω) :=
  measurable_clockSortedNorms_landmarkPattern dv x

/-- Default-padded `i`-th entry of `r : List ℝ`, returning `dv` when `r.length ≤ i`. -/
def padRange (dv : ℝ) (r : List ℝ) (i : ℕ) : ℝ :=
  r.getD i dv

theorem padRange_def (dv : ℝ) (r : List ℝ) (i : ℕ) :
    padRange dv r i = r.getD i dv := by
  unfold padRange
  rfl

/-- Padded `ℓ_∞` (Chebyshev) distance between range lists, padding the shorter list with `dv`. -/
def paddedChebyshevDist (dv : ℝ) (r₁ r₂ : List ℝ) : ℝ :=
  ((List.range (max r₁.length r₂.length)).map fun i ↦
    |padRange dv r₁ i - padRange dv r₂ i|).foldr max 0

theorem paddedChebyshevDist_def (dv : ℝ) (r₁ r₂ : List ℝ) :
    paddedChebyshevDist dv r₁ r₂ =
      ((List.range (max r₁.length r₂.length)).map fun i ↦
        |padRange dv r₁ i - padRange dv r₂ i|).foldr max 0 := by
  unfold paddedChebyshevDist
  rfl

private lemma foldr_max_zero_nonneg : ∀ l : List ℝ, 0 ≤ l.foldr max 0
  | [] => le_rfl
  | a :: as => (foldr_max_zero_nonneg as).trans (le_max_right a _)

private lemma foldr_max_zero_le_iff {c : ℝ} :
    ∀ {l : List ℝ}, l.foldr max 0 ≤ c ↔ 0 ≤ c ∧ ∀ y ∈ l, y ≤ c
  | [] => by simp
  | _ :: _ => by
      simp only [List.foldr_cons, max_le_iff, foldr_max_zero_le_iff, List.mem_cons,
        forall_eq_or_imp]
      tauto

theorem paddedChebyshevDist_nonneg (dv : ℝ) (r₁ r₂ : List ℝ) :
    0 ≤ paddedChebyshevDist dv r₁ r₂ :=
  foldr_max_zero_nonneg _

theorem paddedChebyshevDist_le_iff (dv : ℝ) (r₁ r₂ : List ℝ) {c : ℝ} :
    paddedChebyshevDist dv r₁ r₂ ≤ c ↔
      0 ≤ c ∧ ∀ i < max r₁.length r₂.length, |padRange dv r₁ i - padRange dv r₂ i| ≤ c := by
  rw [paddedChebyshevDist_def, foldr_max_zero_le_iff]
  simp [List.mem_map, List.mem_range]

private lemma abs_padRange_sub_le (dv : ℝ) (r₁ r₂ : List ℝ) (i : ℕ) :
    |padRange dv r₁ i - padRange dv r₂ i| ≤ paddedChebyshevDist dv r₁ r₂ := by
  by_cases hi : i < max r₁.length r₂.length
  · exact ((paddedChebyshevDist_le_iff dv r₁ r₂).mp le_rfl).2 i hi
  · rw [padRange_def, padRange_def,
      List.getD_eq_default _ dv ((le_max_left _ _).trans (not_lt.mp hi)),
      List.getD_eq_default _ dv ((le_max_right _ _).trans (not_lt.mp hi)),
      sub_self, abs_zero]
    exact paddedChebyshevDist_nonneg dv r₁ r₂

@[simp, grind =]
theorem paddedChebyshevDist_self (dv : ℝ) (r : List ℝ) :
    paddedChebyshevDist dv r r = 0 :=
  le_antisymm
    ((paddedChebyshevDist_le_iff dv r r).mpr ⟨le_rfl, fun _ _ ↦ by simp⟩)
    (paddedChebyshevDist_nonneg dv r r)

theorem paddedChebyshevDist_comm (dv : ℝ) (r₁ r₂ : List ℝ) :
    paddedChebyshevDist dv r₁ r₂ = paddedChebyshevDist dv r₂ r₁ := by
  refine le_antisymm ?_ ?_
  · refine (paddedChebyshevDist_le_iff dv r₁ r₂).mpr
      ⟨paddedChebyshevDist_nonneg dv r₂ r₁, fun i _ ↦ ?_⟩
    rw [abs_sub_comm]
    exact abs_padRange_sub_le dv r₂ r₁ i
  · refine (paddedChebyshevDist_le_iff dv r₂ r₁).mpr
      ⟨paddedChebyshevDist_nonneg dv r₁ r₂, fun i _ ↦ ?_⟩
    rw [abs_sub_comm]
    exact abs_padRange_sub_le dv r₁ r₂ i

theorem paddedChebyshevDist_triangle (dv : ℝ) (r₁ r₂ r₃ : List ℝ) :
    paddedChebyshevDist dv r₁ r₃ ≤ paddedChebyshevDist dv r₁ r₂ + paddedChebyshevDist dv r₂ r₃ :=
  (paddedChebyshevDist_le_iff dv r₁ r₃).mpr
    ⟨add_nonneg (paddedChebyshevDist_nonneg dv r₁ r₂) (paddedChebyshevDist_nonneg dv r₂ r₃),
      fun i _ ↦ (abs_sub_le _ (padRange dv r₂ i) _).trans
        (add_le_add (abs_padRange_sub_le dv r₁ r₂ i) (abs_padRange_sub_le dv r₂ r₃ i))⟩

/-- On equal-length range lists, `paddedChebyshevDist dv r₁ r₂` is independent of `dv`. -/
theorem paddedChebyshevDist_eq_of_length_eq (dv₁ dv₂ : ℝ) {r₁ r₂ : List ℝ}
    (h : r₁.length = r₂.length) :
    paddedChebyshevDist dv₁ r₁ r₂ = paddedChebyshevDist dv₂ r₁ r₂ := by
  rw [paddedChebyshevDist_def, paddedChebyshevDist_def]
  congr 1
  refine List.map_congr_left fun i hi ↦ ?_
  have hi1 : i < r₁.length := by simpa [h] using List.mem_range.mp hi
  simp only [padRange_def, List.getD_eq_getElem _ _ hi1, List.getD_eq_getElem _ _ (h ▸ hi1)]

/-- Equal-length characterization of `paddedChebyshevDist dv r₁ r₂ ≤ ε`. -/
theorem paddedChebyshevDist_le_iff_of_length_eq (dv : ℝ) {r₁ r₂ : List ℝ} {k : ℕ}
    (h₁ : r₁.length = k) (h₂ : r₂.length = k) {ε : ℝ} :
    paddedChebyshevDist dv r₁ r₂ ≤ ε ↔
      0 ≤ ε ∧
        ∀ i : Fin k, |r₁[i.1]'(i.2.trans_eq h₁.symm) - r₂[i.1]'(i.2.trans_eq h₂.symm)| ≤ ε := by
  subst h₁
  rw [paddedChebyshevDist_le_iff, show max r₁.length r₂.length = r₁.length by omega]
  refine and_congr_right fun _ ↦ ⟨fun h i ↦ ?_, fun h i hi ↦ ?_⟩
  · have h' := h i.1 i.2
    rwa [padRange_def, padRange_def, List.getD_eq_getElem _ dv i.2,
      List.getD_eq_getElem _ dv (i.2.trans_eq h₂.symm)] at h'
  · rw [padRange_def, padRange_def, List.getD_eq_getElem _ dv hi,
      List.getD_eq_getElem _ dv (hi.trans_eq h₂.symm)]
    exact h ⟨i, hi⟩

@[fun_prop]
theorem measurable_paddedChebyshevDist (dv : ℝ) :
    Measurable fun p : List ℝ × List ℝ ↦ paddedChebyshevDist dv p.1 p.2 := by
  have hm (n i : ℕ) : Measurable fun v : Fin n → ℝ ↦ (List.ofFn v).getD i dv := by
    by_cases hi : i < n
    · have heq : (fun v : Fin n → ℝ ↦ (List.ofFn v).getD i dv) = fun v ↦ v ⟨i, hi⟩ := by
        ext v
        simp [hi]
      rw [heq]
      exact measurable_pi_apply (⟨i, hi⟩ : Fin n)
    · have heq : (fun v : Fin n → ℝ ↦ (List.ofFn v).getD i dv) = fun _ ↦ dv := by
        ext v
        simp [hi]
      rw [heq]
      exact measurable_const
  refine measurable_from_list_prod_iff.mpr fun m n ↦ ?_
  let g i (q : (Fin m → ℝ) × (Fin n → ℝ)) :=
    |(List.ofFn q.1).getD i dv - (List.ofFn q.2).getD i dv|
  have hg (i : ℕ) : Measurable (g i) :=
    continuous_abs.measurable.comp
      (((hm m i).comp measurable_fst).sub ((hm n i).comp measurable_snd))
  have hfold (l : List ℕ) : Measurable fun p ↦ (l.map fun i ↦ g i p).foldr max 0 := by
    induction l with
    | nil => exact measurable_const
    | cons i is ih => exact (hg i).max ih
  simpa only [paddedChebyshevDist_def, padRange_def, List.length_ofFn] using hfold (List.range _)

/-- Extended dimension-sensitive Chebyshev distance `Δ_p(r₁, r₂)` (`\label{def:c1-vec-dist}`). -/
def rangeVecDist (r₁ r₂ : List ℝ) : EReal :=
  if r₁.length = r₂.length then (paddedChebyshevDist 0 r₁ r₂ : EReal) else ⊤

theorem rangeVecDist_def (r₁ r₂ : List ℝ) :
    rangeVecDist r₁ r₂ =
      if r₁.length = r₂.length then (paddedChebyshevDist 0 r₁ r₂ : EReal) else ⊤ := by
  unfold rangeVecDist
  rfl

/-- Closed `ℓ_∞`-ball (`F_ε(x) = noisyRangeSet (ε / 2) r_x`, `\label{def:c1-fe}`). -/
def noisyRangeSet (δ : ℝ) (r : List ℝ) : Set (List ℝ) :=
  {r' | r'.length = r.length ∧ paddedChebyshevDist 0 r' r ≤ δ}

theorem noisyRangeSet_def (δ : ℝ) (r : List ℝ) :
    noisyRangeSet δ r = {r' | r'.length = r.length ∧ paddedChebyshevDist 0 r' r ≤ δ} := by
  unfold noisyRangeSet
  rfl

@[simp, grind =]
theorem mem_noisyRangeSet {δ : ℝ} {r r' : List ℝ} :
    r' ∈ noisyRangeSet δ r ↔ r'.length = r.length ∧ paddedChebyshevDist 0 r' r ≤ δ := by
  unfold noisyRangeSet
  rfl

/-- Extended-distance characterization `F_ε(x) = {r̃ | Δ_p(r̃, r_x) ≤ ε / 2}` (Eq. (13)). -/
theorem mem_noisyRangeSet_iff_rangeVecDist_le {δ : ℝ} {r r' : List ℝ} :
    r' ∈ noisyRangeSet δ r ↔ rangeVecDist r' r ≤ (δ : EReal) := by
  rw [mem_noisyRangeSet, rangeVecDist_def]
  split_ifs with h
  · simp [h]
  · simp [h]

/-- Equivalence between the additive-noise definition `r' = r + n` with `‖n‖_∞ ≤ δ`
(`\label{def:c1-fe}`) and membership in `noisyRangeSet δ r` (for `0 ≤ δ`). -/
theorem mem_noisyRangeSet_iff_exists_add {δ : ℝ} (hδ : 0 ≤ δ) (r r' : List ℝ) :
    r' ∈ noisyRangeSet δ r ↔
      ∃ n : List ℝ,
        n.length = r.length ∧
        (∀ i : Fin n.length, |n[i.1]| ≤ δ) ∧
        r' = List.zipWith (· + ·) r n := by
  rw [mem_noisyRangeSet]
  constructor
  · rintro ⟨hlen, hdist⟩
    have hcoord := ((paddedChebyshevDist_le_iff_of_length_eq 0 hlen rfl).mp hdist).2
    let n : List ℝ := List.ofFn fun i : Fin r.length ↦ r'[i.1]'(i.2.trans_eq hlen.symm) - r[i.1]
    have hn_len : n.length = r.length := List.length_ofFn
    refine ⟨n, hn_len, ?_, ?_⟩
    · intro i
      have hi : i.1 < r.length := i.2.trans_eq hn_len
      simpa [n] using hcoord ⟨i.1, hi⟩
    · refine List.ext_getElem ?_ fun i hi1 hi2 ↦ ?_
      · simp [hlen, hn_len]
      · have hi_r : i < r.length := hi1.trans_eq hlen
        simp only [List.getElem_zipWith, n, List.getElem_ofFn]
        ring
  · rintro ⟨n, hn_len, hn_bd, rfl⟩
    have hlen : (List.zipWith (· + ·) r n).length = r.length := by
      simp [hn_len]
    refine ⟨hlen, (paddedChebyshevDist_le_iff_of_length_eq 0 hlen rfl).mpr ⟨hδ, fun i ↦ ?_⟩⟩
    have hi_n : i.1 < n.length := i.2.trans_eq hn_len.symm
    have hsub : (List.zipWith (· + ·) r n)[i.1]'(i.2.trans_eq hlen.symm) - r[i.1] = n[i.1] := by
      simp
    rw [hsub]
    exact hn_bd ⟨i.1, hi_n⟩

/-- Range-vector overlap predicate `Δ_p(r₁, r₂) ≤ ε` (`\label{def:c1-ploc}`). -/
def rangeVectorOverlap (ε : ℝ) (r₁ r₂ : List ℝ) : Prop :=
  r₁.length = r₂.length ∧ paddedChebyshevDist 0 r₁ r₂ ≤ ε

theorem rangeVectorOverlap_def (ε : ℝ) (r₁ r₂ : List ℝ) :
    rangeVectorOverlap ε r₁ r₂ ↔ r₁.length = r₂.length ∧ paddedChebyshevDist 0 r₁ r₂ ≤ ε := by
  unfold rangeVectorOverlap
  rfl

@[simp, grind =]
theorem rangeVecDist_le_coe_iff {ε : ℝ} {r₁ r₂ : List ℝ} :
    rangeVecDist r₁ r₂ ≤ (ε : EReal) ↔ rangeVectorOverlap ε r₁ r₂ := by
  rw [rangeVecDist_def, rangeVectorOverlap_def]
  split_ifs with h
  · simp [h]
  · simp [h]

theorem coe_lt_rangeVecDist_iff {ε : ℝ} {r₁ r₂ : List ℝ} :
    (ε : EReal) < rangeVecDist r₁ r₂ ↔ ¬ rangeVectorOverlap ε r₁ r₂ := by
  rw [← not_le, rangeVecDist_le_coe_iff]

/-- Equivalence between `(noisyRangeSet (ε / 2) r₁ ∩ noisyRangeSet (ε / 2) r₂).Nonempty` and
`rangeVectorOverlap ε r₁ r₂` (`\label{def:c1-fe}`, `\label{def:c1-ploc}`) for `0 ≤ ε`. -/
theorem nonempty_inter_noisyRangeSet_half_iff {ε : ℝ} (hε : 0 ≤ ε) (r₁ r₂ : List ℝ) :
    (noisyRangeSet (ε / 2) r₁ ∩ noisyRangeSet (ε / 2) r₂).Nonempty ↔
      rangeVectorOverlap ε r₁ r₂ := by
  have hmid {a b : ℝ} (h : |a - b| ≤ ε) :
      |(a + b) / 2 - a| ≤ ε / 2 ∧ |(a + b) / 2 - b| ≤ ε / 2 := by
    rw [abs_le] at h
    rw [abs_le, abs_le]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  refine ⟨fun ⟨r', hr₁, hr₂⟩ ↦ ?_, fun ⟨hlen, hdist⟩ ↦ ?_⟩
  · rw [mem_noisyRangeSet] at hr₁ hr₂
    refine ⟨hr₁.1.symm.trans hr₂.1, ?_⟩
    linarith [paddedChebyshevDist_triangle 0 r₁ r' r₂, paddedChebyshevDist_comm 0 r₁ r',
      hr₁.2, hr₂.2]
  · have hk2 : r₂.length = r₁.length := hlen.symm
    have hcoord := ((paddedChebyshevDist_le_iff_of_length_eq 0 rfl hk2).mp hdist).2
    let mid := List.ofFn fun i : Fin r₁.length ↦ (r₁[i.1] + r₂[i.1]'(i.2.trans_eq hk2.symm)) / 2
    have hm : mid.length = r₁.length := List.length_ofFn
    refine ⟨mid, ?_, ?_⟩
    · refine mem_noisyRangeSet.mpr ⟨hm, (paddedChebyshevDist_le_iff_of_length_eq 0 hm rfl).mpr
        ⟨by positivity, fun i ↦ ?_⟩⟩
      simpa only [mid, List.getElem_ofFn] using (hmid (hcoord i)).1
    · refine mem_noisyRangeSet.mpr ⟨hm.trans hk2.symm,
        (paddedChebyshevDist_le_iff_of_length_eq 0 hm hk2).mpr ⟨by positivity, fun i ↦ ?_⟩⟩
      simpa only [mid, List.getElem_ofFn] using (hmid (hcoord i)).2

theorem inter_noisyRangeSet_half_eq_empty_iff {ε : ℝ} (hε : 0 ≤ ε) (r₁ r₂ : List ℝ) :
    noisyRangeSet (ε / 2) r₁ ∩ noisyRangeSet (ε / 2) r₂ = ∅ ↔ ¬ rangeVectorOverlap ε r₁ r₂ := by
  rw [← not_nonempty_iff_eq_empty, nonempty_inter_noisyRangeSet_half_iff hε]

/-- Equivalence between the set-disjointness formulation `P[F_ε(0) ∩ F_ε(x) = ∅]`
(`\label{eqdef:Ploc}`) and `localizabilityProb` under `rangeVectorOverlap ε`
(`\label{def:c1-ploc}`). -/
theorem localizabilityProb_noisyRangeSet_eq (lam : ℝ≥0) (dv : ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (x : PlanarPoint) :
    localizabilityProb lam dv x (fun s ↦ noisyRangeSet (ε / 2) (rangeVector s))
        (fun A B ↦ (A ∩ B).Nonempty) =
      localizabilityProb lam dv x rangeVector (rangeVectorOverlap ε) := by
  rw [localizabilityProb_def, localizabilityProb_def]
  congr 2
  ext ω
  simp [nonempty_inter_noisyRangeSet_half_iff hε]

theorem measurableSet_rangeVectorOverlap (ε : ℝ) :
    MeasurableSet {p : List ℝ × List ℝ | rangeVectorOverlap ε p.1 p.2} := by
  simp_rw [rangeVectorOverlap_def]
  exact (measurableSet_eq_fun
      (measurable_list_length.comp measurable_fst)
      (measurable_list_length.comp measurable_snd)).inter
    (measurableSet_le (measurable_paddedChebyshevDist 0) measurable_const)

private lemma measurableSet_overlap_prod (dv ε : ℝ) (x y : PlanarPoint) :
    MeasurableSet {p : PointConfig PlanarPoint × PointConfig PlanarPoint | rangeVectorOverlap ε
      (rangeVector (landmarkPattern dv x p.1)) (rangeVector (landmarkPattern dv y p.2))} :=
  (measurableSet_rangeVectorOverlap ε).preimage
    (((measurable_rangeVector_landmarkPattern dv x).comp measurable_fst).prodMk
      ((measurable_rangeVector_landmarkPattern dv y).comp measurable_snd))

private lemma measurableSet_overlap_diag (dv ε : ℝ) (x : PlanarPoint) :
    MeasurableSet {ω : PointConfig PlanarPoint | rangeVectorOverlap ε
      (rangeVector (landmarkPattern dv 0 ω)) (rangeVector (landmarkPattern dv x ω))} :=
  (measurableSet_rangeVectorOverlap ε).preimage
    ((measurable_rangeVector_landmarkPattern dv 0).prodMk
      (measurable_rangeVector_landmarkPattern dv x))

/-! ### Conditional & Joint Range Distributions: Lemmas 2, 3, 4, and 5 -/

private abbrev sortedRangesAt (dv : ℝ) (x : PlanarPoint) (k : ℕ) (ω : PointConfig PlanarPoint) :
    Fin k → ℝ :=
  fun i ↦ (rangeVector (landmarkPattern dv x ω)).getD i.1 0

private lemma measurable_sortedRangesAt (dv : ℝ) (x : PlanarPoint) (k : ℕ) :
    Measurable (sortedRangesAt dv x k) :=
  measurable_pi_iff.mpr fun i ↦
    (measurable_list_getD i.1 0).comp (measurable_rangeVector_landmarkPattern dv x)

private lemma sortedRangesAt_zero_shift (dv : ℝ) (x : PlanarPoint) (k : ℕ)
    (ω : PointConfig PlanarPoint) :
    sortedRangesAt dv 0 k (ω.shift x) = sortedRangesAt dv x k ω := by
  ext i
  simp only [sortedRangesAt, landmarkPattern_zero_shift]

private lemma sortedRangesAt_window_ball (dv : ℝ) (k : ℕ) (ω : PointConfig PlanarPoint) :
    sortedRangesAt dv 0 k (ω.window (ball 0 dv)) = sortedRangesAt dv 0 k ω := by
  ext i
  simp only [sortedRangesAt, landmarkPattern_window_ball]

/-- **Lemma 5 (measure form)** (`\label{lem5}`): Restricted pushforward law under `(R_x, N_x)`. -/
theorem map_rangeVector_restrict_visibleCount_eq (lam : ℝ≥0) {dv : ℝ} (hdv : 0 < dv)
    (x : PlanarPoint) (k : ℕ) :
    ((landmarkPPP lam).restrict {ω | visibleCount dv x ω = k}).map
        (fun ω (i : Fin k) ↦ (rangeVector (landmarkPattern dv x ω)).getD i.1 0) =
      ENNReal.ofReal (rexp (-meanVisibleCount lam dv) * meanVisibleCount lam dv ^ k /
        (k.factorial : ℝ)) • Measure.pi (fun _ : Fin k ↦ uniformDiskRadiusLaw dv) := by
  have := isProbabilityMeasure_uniformDisk hdv.le
  have := isProbabilityMeasure_uniformDiskRadiusLaw hdv.le
  let μd := Measure.pi fun _ : Fin k ↦ uniformDisk dv
  let μr := Measure.pi fun _ : Fin k ↦ uniformDiskRadiusLaw dv
  have hm_cnt0 : MeasurableSet {ω : PointConfig PlanarPoint | visibleCount dv 0 ω = k} :=
    measurableSet_eq_fun (measurable_visibleCount dv 0) measurable_const
  ext S hS
  have hpre_shift :
      PointConfig.shift x ⁻¹' (sortedRangesAt dv 0 k ⁻¹' S ∩ {ω | visibleCount dv 0 ω = k}) =
        sortedRangesAt dv x k ⁻¹' S ∩ {ω | visibleCount dv x ω = k} := by
    ext ω
    simp only [mem_preimage, mem_inter_iff, mem_ofPred_eq, sortedRangesAt_zero_shift,
      visibleCount_zero_shift]
  rw [Measure.map_apply (measurable_sortedRangesAt dv x k) hS,
    Measure.restrict_apply ((measurable_sortedRangesAt dv x k) hS), smul_apply, smul_eq_mul,
    ← hpre_shift,
    ← Measure.map_apply (PointConfig.measurable_shift x)
      (((measurable_sortedRangesAt dv 0 k) hS).inter hm_cnt0),
    map_shift_landmarkPPP]
  have hprob := prob_real_window_ball_inter_visibleCount_eq lam hdv k
    ((measurable_sortedRangesAt dv 0 k) hS) fun ω ↦ by simp [sortedRangesAt_window_ball]
  have hae_ball : ∀ᵐ y ∂μd, ∀ i, y i ∈ ball (0 : _) dv :=
    ae_all_iff.mpr fun i ↦
      (measurePreserving_eval (fun _ : Fin k ↦ uniformDisk dv) i).quasiMeasurePreserving.ae
        (ae_mem_ball_uniformDisk hdv)
  let tupMap (y : Fin k → PlanarPoint) (i : Fin k) : ℝ :=
    (clockSortedNorms (Finset.univ.image y)).getD i.1 0
  have hae_fn : (sortedRangesAt dv 0 k ∘ tupleToConfig) =ᵐ[μd] tupMap := by
    filter_upwards [hae_ball] with y hy
    ext i
    simp [tupMap, sortedRangesAt, rangeVector_def, landmarkPattern_tupleToConfig hy]
  have hae_set : {y | tupleToConfig y ∈ sortedRangesAt dv 0 k ⁻¹' S} =ᵐ[μd] tupMap ⁻¹' S := by
    filter_upwards [hae_fn] with y hy
    simp only [comp_apply] at hy
    simp [hy]
  have haem : AEMeasurable tupMap μd :=
    ((measurable_sortedRangesAt dv 0 k).comp (measurable_tupleToConfig k)).aemeasurable.congr hae_fn
  have hμd_eq : μd.real {y | tupleToConfig y ∈ sortedRangesAt dv 0 k ⁻¹' S} = μr.real S := by
    rw [measureReal_congr hae_set, measureReal_def, ← Measure.map_apply_of_aemeasurable haem hS,
      map_clockSortedNorms_uniformDisk_pi hdv k, ← measureReal_def]
  rw [hμd_eq] at hprob
  have hm_nn := meanVisibleCount_nonneg lam dv
  rw [← ENNReal.ofReal_toReal (measure_ne_top (landmarkPPP lam) _), ← measureReal_def, hprob,
    ENNReal.ofReal_mul (by positivity), measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ S)]

/-- **Lemma 5 (joint Lebesgue density form)** (`\label{lem5}`). -/
theorem map_rangeVector_restrict_visibleCount_eq_withDensity (lam : ℝ≥0) {dv : ℝ} (hdv : 0 < dv)
    (x : PlanarPoint) (k : ℕ) :
    ((landmarkPPP lam).restrict {ω | visibleCount dv x ω = k}).map
        (fun ω (i : Fin k) ↦ (rangeVector (landmarkPattern dv x ω)).getD i.1 0) =
      (Measure.pi fun _ : Fin k ↦ (volume : Measure ℝ)).withDensity (fun r : Fin k → ℝ ↦
        ENNReal.ofReal ((rexp (-meanVisibleCount lam dv) * meanVisibleCount lam dv ^ k /
          (k.factorial : ℝ)) * ∏ i : Fin k, rangeCondDensity dv (r i))) := by
  have := isProbabilityMeasure_uniformDiskRadiusLaw hdv.le
  have hpi_dens :
      Measure.pi (fun _ : Fin k ↦ uniformDiskRadiusLaw dv) =
        (Measure.pi fun _ : Fin k ↦ (volume : Measure ℝ)).withDensity (fun r : Fin k → ℝ ↦
          ∏ i : Fin k, ENNReal.ofReal (rangeCondDensity dv (r i))) := by
    refine Measure.pi_eq fun s hs ↦ ?_
    rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
      ← lintegral_indicator (MeasurableSet.univ_pi hs)]
    have hind : (univ.pi s).indicator (fun r : Fin k → ℝ ↦ ∏ i : Fin k,
        ENNReal.ofReal (rangeCondDensity dv (r i))) = fun r ↦ ∏ i : Fin k,
          (s i).indicator (ENNReal.ofReal ∘ rangeCondDensity dv) (r i) := by
      ext r
      by_cases hr : r ∈ univ.pi s
      · simp only [indicator_of_mem hr]
        rw [mem_univ_pi] at hr
        exact Finset.prod_congr rfl fun i _ ↦
          (indicator_of_mem (hr i) (ENNReal.ofReal ∘ rangeCondDensity dv)).symm
      · rw [indicator_of_notMem hr]
        rcases not_forall.mp (mt mem_univ_pi.mpr hr) with ⟨i₀, hi₀⟩
        exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (indicator_of_notMem hi₀ _)).symm
    rw [hind]
    dsimp only
    rw [lintegral_fintype_prod_eq_prod _ fun i ↦
      (ENNReal.measurable_ofReal.comp (measurable_rangeCondDensity dv)).indicator (hs i)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [lintegral_indicator (hs i), ← withDensity_apply _ (hs i), comp_def,
      ← uniformDiskRadiusLaw_eq_withDensity hdv]
  rw [map_rangeVector_restrict_visibleCount_eq lam hdv x k, hpi_dens,
    ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  refine withDensity_congr_ae (Eventually.of_forall fun r ↦ ?_)
  dsimp only [Pi.smul_apply, smul_eq_mul]
  have hm0 := meanVisibleCount_nonneg lam dv
  rw [ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ rangeCondDensity_nonneg dv _]

/-- Conditional joint law of all `k` clockwise-ordered ranges given `visibleCount dv x = k`. -/
theorem map_cond_rangeVector_visibleCount_eq {lam : ℝ≥0} (hlam : 0 < lam) {dv : ℝ} (hdv : 0 < dv)
    (x : PlanarPoint) (k : ℕ) :
    (cond (landmarkPPP lam) {ω | visibleCount dv x ω = k}).map
        (fun ω (i : Fin k) ↦ (rangeVector (landmarkPattern dv x ω)).getD i.1 0) =
      Measure.pi (fun _ : Fin k ↦ uniformDiskRadiusLaw dv) := by
  have hm_pos := meanVisibleCount_pos hlam hdv
  have hp_pos : 0 < rexp (-meanVisibleCount lam dv) * meanVisibleCount lam dv ^ k /
      (k.factorial : ℝ) := by positivity
  have hm_cnt : MeasurableSet {ω : PointConfig PlanarPoint | visibleCount dv x ω = k} :=
    measurableSet_eq_fun (measurable_visibleCount dv x) measurable_const
  have hmeas_ev : landmarkPPP lam {ω | visibleCount dv x ω = k} = ENNReal.ofReal
      (rexp (-meanVisibleCount lam dv) * meanVisibleCount lam dv ^ k / (k.factorial : ℝ)) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def,
      prob_visibleCount_eq lam x hdv.le k]
  ext S hS
  rw [Measure.map_apply (measurable_sortedRangesAt dv x k) hS, cond_apply hm_cnt,
    inter_comm, ← Measure.restrict_apply ((measurable_sortedRangesAt dv x k) hS),
    ← Measure.map_apply (measurable_sortedRangesAt dv x k) hS,
    map_rangeVector_restrict_visibleCount_eq lam hdv x k, hmeas_ev, smul_apply, smul_eq_mul,
    ← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top,
    one_mul]

/-- **Lemma 2 & Stationarity Remark** (`\label{lem2}`, lines 380–400). -/
theorem map_cond_rangeVector_getD_eq {lam : ℝ≥0} (hlam : 0 < lam) {dv : ℝ} (hdv : 0 < dv)
    (x : PlanarPoint) {k : ℕ} (i : Fin k) :
    (cond (landmarkPPP lam) {ω | visibleCount dv x ω = k}).map
        (fun ω ↦ (rangeVector (landmarkPattern dv x ω)).getD i.1 0) = uniformDiskRadiusLaw dv := by
  have := isProbabilityMeasure_uniformDiskRadiusLaw hdv.le
  rw [show (fun ω : PointConfig PlanarPoint ↦ (rangeVector (landmarkPattern dv x ω)).getD i.1 0) =
      (fun r : Fin k → ℝ ↦ r i) ∘ sortedRangesAt dv x k from rfl,
    ← Measure.map_map (measurable_pi_apply i) (measurable_sortedRangesAt dv x k),
    map_cond_rangeVector_visibleCount_eq hlam hdv x k,
    (measurePreserving_eval (fun _ : Fin k ↦ uniformDiskRadiusLaw dv) i).map_eq]

/-- **Lemma 2 (density form)** (`\label{lem2}`). -/
theorem map_cond_rangeVector_getD_eq_withDensity {lam : ℝ≥0} (hlam : 0 < lam) {dv : ℝ}
    (hdv : 0 < dv) (x : PlanarPoint) {k : ℕ} (i : Fin k) :
    (cond (landmarkPPP lam) {ω | visibleCount dv x ω = k}).map
        (fun ω ↦ (rangeVector (landmarkPattern dv x ω)).getD i.1 0) =
      volume.withDensity (fun r ↦ ENNReal.ofReal (rangeCondDensity dv r)) := by
  rw [map_cond_rangeVector_getD_eq hlam hdv x i, uniformDiskRadiusLaw_eq_withDensity hdv]

/-- **Lemma 3** (`\label{lem3}`): Conditional interval hit probability. -/
theorem prob_cond_abs_rangeVector_sub_le {lam : ℝ≥0} (hlam : 0 < lam) {dv ε : ℝ} (hdv : 0 < dv)
    (hε : 0 ≤ ε) (x : PlanarPoint) {k : ℕ} (i : Fin k) (r : ℝ) :
    (cond (landmarkPPP lam) {ω | visibleCount dv x ω = k}).real
      {ω | |(rangeVector (landmarkPattern dv x ω)).getD i.1 0 - r| ≤ ε} =
      rangeIntervalProb dv ε r := by
  have hf : Measurable fun ω ↦ (rangeVector (landmarkPattern dv x ω)).getD i.1 0 :=
    (measurable_list_getD i.1 0).comp (measurable_rangeVector_landmarkPattern dv x)
  have hs : MeasurableSet {R : ℝ | |R - r| ≤ ε} := measurableSet_le
    (continuous_abs.measurable.comp (measurable_id.sub measurable_const)) measurable_const
  rw [measureReal_def, show {ω | |(rangeVector (landmarkPattern dv x ω)).getD i.1 0 - r| ≤ ε} =
      (fun ω ↦ (rangeVector (landmarkPattern dv x ω)).getD i.1 0) ⁻¹' {R : ℝ | |R - r| ≤ ε} from
      rfl, ← Measure.map_apply hf hs, map_cond_rangeVector_getD_eq hlam hdv x i, ← measureReal_def,
    prob_uniformDiskRadiusLaw_abs_sub_le hdv hε r]

/-- **Lemma 3, Case 1** (`\label{eq:lem3-c1}`): `0 ≤ ε < dv / 2`. -/
theorem prob_cond_abs_rangeVector_sub_le_of_lt_half {lam : ℝ≥0} (hlam : 0 < lam) {dv ε r : ℝ}
    (hε0 : 0 ≤ ε) (hε : ε < dv / 2) (hr0 : 0 ≤ r) (hrdv : r ≤ dv) (x : PlanarPoint) {k : ℕ}
    (i : Fin k) :
    (cond (landmarkPPP lam) {ω | visibleCount dv x ω = k}).real
        {ω | |(rangeVector (landmarkPattern dv x ω)).getD i.1 0 - r| ≤ ε} =
      if r < ε then (r + ε) ^ 2 / dv ^ 2
      else if r < dv - ε then 4 * ε * r / dv ^ 2 else 1 - (r - ε) ^ 2 / dv ^ 2 := by
  rw [prob_cond_abs_rangeVector_sub_le hlam (by linarith) hε0 x i r,
    rangeIntervalProb_eq_of_lt_half hε0 hε hr0 hrdv]

/-- **Lemma 3, Case 2** (`\label{eq:lem3-c2}`): `dv / 2 ≤ ε < dv`. -/
theorem prob_cond_abs_rangeVector_sub_le_of_half_le_lt {lam : ℝ≥0} (hlam : 0 < lam) {dv ε r : ℝ}
    (hdv : 0 < dv) (hε1 : dv / 2 ≤ ε) (hε2 : ε < dv) (hr0 : 0 ≤ r) (hrdv : r ≤ dv)
    (x : PlanarPoint) {k : ℕ} (i : Fin k) :
    (cond (landmarkPPP lam) {ω | visibleCount dv x ω = k}).real
        {ω | |(rangeVector (landmarkPattern dv x ω)).getD i.1 0 - r| ≤ ε} =
      if r < dv - ε then (r + ε) ^ 2 / dv ^ 2
      else if r < ε then 1 else 1 - (r - ε) ^ 2 / dv ^ 2 := by
  rw [prob_cond_abs_rangeVector_sub_le hlam hdv (by linarith) x i r,
    rangeIntervalProb_eq_of_half_le_lt hdv hε1 hε2 hr0 hrdv]

/-- **Lemma 3, Case 3** (`\label{eq:lem3-c3}`): `dv ≤ ε`. -/
theorem prob_cond_abs_rangeVector_sub_le_of_le {lam : ℝ≥0} (hlam : 0 < lam) {dv ε r : ℝ}
    (hdv : 0 < dv) (hε : dv ≤ ε) (hr0 : 0 ≤ r) (hrdv : r ≤ dv) (x : PlanarPoint) {k : ℕ}
    (i : Fin k) :
    (cond (landmarkPPP lam) {ω | visibleCount dv x ω = k}).real
      {ω | |(rangeVector (landmarkPattern dv x ω)).getD i.1 0 - r| ≤ ε} = 1 := by
  rw [prob_cond_abs_rangeVector_sub_le hlam hdv (hdv.le.trans hε) x i r,
    rangeIntervalProb_eq_one_of_le hdv hε hr0 hrdv]

/-- **Lemma 4 (overlap probability)** (`\label{lem4}`, `\label{eq1:lem3}`, `\label{eq:pn}`). -/
theorem prob_rangeVectorOverlap_eq (lam : ℝ≥0) {dv ε : ℝ} (hdv : 0 < dv) (hε : 0 ≤ ε)
    (rx : List ℝ) :
    (landmarkPPP lam).real {ω | rangeVectorOverlap ε (rangeVector (landmarkPattern dv 0 ω)) rx} =
      (rexp (-meanVisibleCount lam dv) * meanVisibleCount lam dv ^ rx.length /
        (rx.length.factorial : ℝ)) * (rx.map (rangeIntervalProb dv ε)).prod := by
  have := isProbabilityMeasure_uniformDiskRadiusLaw hdv.le
  have hm0 := meanVisibleCount_nonneg lam dv
  let k := rx.length
  let box : Set (Fin k → ℝ) := univ.pi fun i : Fin k ↦ {R : ℝ | |R - rx[i.1]| ≤ ε}
  have hbox_meas : MeasurableSet box := MeasurableSet.univ_pi fun _ ↦ measurableSet_le
    (continuous_abs.measurable.comp (measurable_id.sub measurable_const)) measurable_const
  have hev_eq : {ω : PointConfig PlanarPoint |
      rangeVectorOverlap ε (rangeVector (landmarkPattern dv 0 ω)) rx} =
      sortedRangesAt dv 0 k ⁻¹' box ∩ {ω | visibleCount dv 0 ω = k} := by
    ext ω
    simp only [mem_ofPred_eq, rangeVectorOverlap_def, mem_inter_iff, mem_preimage, box,
      mem_univ_pi]
    refine ⟨fun ⟨hlen, hdist⟩ ↦ ⟨fun i ↦ ?_, by rwa [← length_rangeVector_landmarkPattern]⟩,
      fun ⟨hcoord, hvc⟩ ↦ ?_⟩
    · dsimp only [sortedRangesAt]
      rw [List.getD_eq_getElem _ 0 (i.2.trans_eq hlen.symm)]
      exact ((paddedChebyshevDist_le_iff_of_length_eq 0 hlen rfl).mp hdist).2 i
    · have hlen := (length_rangeVector_landmarkPattern dv 0 ω).trans hvc
      refine ⟨hlen, (paddedChebyshevDist_le_iff_of_length_eq 0 hlen rfl).mpr ⟨hε, fun i ↦ ?_⟩⟩
      simpa only [sortedRangesAt, List.getD_eq_getElem _ 0 (i.2.trans_eq hlen.symm)] using hcoord i
  rw [hev_eq, measureReal_def,
    ← Measure.restrict_apply ((measurable_sortedRangesAt dv 0 k) hbox_meas),
    ← Measure.map_apply (measurable_sortedRangesAt dv 0 k) hbox_meas,
    map_rangeVector_restrict_visibleCount_eq lam hdv 0 k, smul_apply, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), Measure.pi_pi, ENNReal.toReal_prod]
  simp_rw [← measureReal_def, prob_uniformDiskRadiusLaw_abs_sub_le hdv hε]
  congr 1
  conv_rhs => rw [← List.ofFn_getElem (xs := rx)]
  rw [List.map_ofFn, List.prod_ofFn]
  rfl

/-- **Lemma 4 (conditional localizability probability)** (`\label{lem4}`). -/
theorem prob_not_rangeVectorOverlap_eq (lam : ℝ≥0) {dv ε : ℝ} (hdv : 0 < dv) (hε : 0 ≤ ε)
    (rx : List ℝ) :
    (landmarkPPP lam).real {ω | ¬ rangeVectorOverlap ε (rangeVector (landmarkPattern dv 0 ω)) rx} =
      1 - (rexp (-meanVisibleCount lam dv) * meanVisibleCount lam dv ^ rx.length /
        (rx.length.factorial : ℝ)) * ∏ i : Fin rx.length, rangeIntervalProb dv ε rx[i.1] := by
  have hm : MeasurableSet {ω | rangeVectorOverlap ε (rangeVector (landmarkPattern dv 0 ω)) rx} :=
    (measurableSet_rangeVectorOverlap ε).preimage
      ((measurable_rangeVector_landmarkPattern dv 0).prodMk measurable_const)
  have hcompl :
      {ω | ¬ rangeVectorOverlap ε (rangeVector (landmarkPattern dv 0 ω)) rx} =
        {ω | rangeVectorOverlap ε (rangeVector (landmarkPattern dv 0 ω)) rx}ᶜ := by
    ext ω
    simp
  rw [measureReal_def, hcompl, prob_compl_eq_one_sub hm,
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top,
    ENNReal.toReal_one, ← measureReal_def, prob_rangeVectorOverlap_eq lam hdv hε rx]
  congr 2
  conv_lhs => rw [← List.ofFn_getElem (xs := rx)]
  rw [List.map_ofFn, List.prod_ofFn]
  rfl

/-- **Lemma 4 (literal `condLocalizabilityProb` & conditioned-PPP product form)** (`\label{lem4}`):
directly expresses `P_{C, Loc}` in terms of `cond (landmarkPPP lam) {ω | visibleCount dv 0 ω = k}`
for `0 < lam`, `0 < dv`, and `0 ≤ ε`. -/
theorem condLocalizabilityProb_rangeVector_eq {lam : ℝ≥0} (hlam : 0 < lam) {dv ε : ℝ}
    (hdv : 0 < dv) (hε : 0 ≤ ε) (rx : List ℝ) :
    condLocalizabilityProb lam dv rangeVector (rangeVectorOverlap ε) rx =
      1 - (rexp (-meanVisibleCount lam dv) * meanVisibleCount lam dv ^ rx.length /
        (rx.length.factorial : ℝ)) *
        ∏ i : Fin rx.length,
          (cond (landmarkPPP lam) {ω | visibleCount dv 0 ω = rx.length}).real
            {ω | |(rangeVector (landmarkPattern dv 0 ω)).getD i.1 0 - rx[i.1]| ≤ ε} := by
  rw [condLocalizabilityProb_def, prob_not_rangeVectorOverlap_eq lam hdv hε rx]
  congr 2
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact (prob_cond_abs_rangeVector_sub_le hlam hdv hε 0 i rx[i.1]).symm

/-! ### Theorem 1, Corollary 1, and Modified Bessel Function Bounds -/

/-- Range-vector localizability probability `P_Loc` under `landmarkPPP lam` (`\label{the1}`). -/
def rangeVectorLocalizabilityProb (lam : ℝ≥0) (dv ε : ℝ) (x : PlanarPoint) : ℝ :=
  localizabilityProb lam dv x rangeVector (rangeVectorOverlap ε)

theorem rangeVectorLocalizabilityProb_def (lam : ℝ≥0) (dv ε : ℝ) (x : PlanarPoint) :
    rangeVectorLocalizabilityProb lam dv ε x =
      localizabilityProb lam dv x rangeVector (rangeVectorOverlap ε) := by
  unfold rangeVectorLocalizabilityProb
  rfl

/-- Two-independent-realizations range-vector localizability probability. -/
def rangeVectorLocalizabilityProbIndep (lam : ℝ≥0) (dv ε : ℝ) (x : PlanarPoint) : ℝ :=
  localizabilityProbIndep lam dv x rangeVector (rangeVectorOverlap ε)

theorem rangeVectorLocalizabilityProbIndep_def (lam : ℝ≥0) (dv ε : ℝ) (x : PlanarPoint) :
    rangeVectorLocalizabilityProbIndep lam dv ε x =
      localizabilityProbIndep lam dv x rangeVector (rangeVectorOverlap ε) := by
  unfold rangeVectorLocalizabilityProbIndep
  rfl

/-- **Theorem 1 (independent realizations)** (`\label{the1}`). -/
theorem localizabilityProbIndep_rangeVector_eq (lam : ℝ≥0) {dv ε : ℝ} (hdv : 0 < dv) (hε : 0 ≤ ε)
    (x : PlanarPoint) :
    localizabilityProbIndep lam dv x rangeVector (rangeVectorOverlap ε) =
      1 - rexp (-2 * meanVisibleCount lam dv) *
        Real.besselI 0 (2 * meanVisibleCount lam dv * √(rangeOverlapFrac dv ε)) := by
  have := isProbabilityMeasure_uniformDiskRadiusLaw hdv.le
  have hm0 := meanVisibleCount_nonneg lam dv
  have hm_0 := measurableSet_overlap_prod dv ε 0 0
  rw [localizabilityProbIndep_eq_one_sub lam dv x rangeVector (rangeVectorOverlap ε)
      (measurableSet_overlap_prod dv ε 0 x),
    nonLocalizabilityProbIndep_eq_origin lam dv x rangeVector (rangeVectorOverlap ε) hm_0,
    prob_real_prod_landmarkPPP_eq_integral lam hm_0]
  congr 1
  let m := meanVisibleCount lam dv
  let α := rangeOverlapFrac dv ε
  let μ := landmarkPPP lam
  have hα_nn : 0 ≤ α := rangeOverlapFrac_nonneg dv ε
  let G (ω₂ : PointConfig PlanarPoint) : ℝ := μ.real {ω₁ | rangeVectorOverlap ε
    (rangeVector (landmarkPattern dv 0 ω₁)) (rangeVector (landmarkPattern dv 0 ω₂))}
  have hG_int : Integrable G μ := by
    have hsec : Measurable fun ω₂ ↦ μ {ω₁ | rangeVectorOverlap ε
        (rangeVector (landmarkPattern dv 0 ω₁)) (rangeVector (landmarkPattern dv 0 ω₂))} := by
      convert Measurable.lintegral_prod_left' (μ := μ) (measurable_one.indicator hm_0) using 1
      ext ω₂
      exact (lintegral_indicator_one (measurable_prodMk_right hm_0)).symm
    refine Integrable.of_bound hsec.ennreal_toReal.aestronglyMeasurable 1
      (Eventually.of_forall fun _ ↦ ?_)
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  have hm_cnt (k : ℕ) : MeasurableSet {ω | visibleCount dv 0 ω = k} :=
    measurableSet_eq_fun (measurable_visibleCount dv 0) measurable_const
  have hsum_int : HasSum (fun k : ℕ ↦ ∫ ω₂ in {ω | visibleCount dv 0 ω = k}, G ω₂ ∂μ)
      (∫ ω₂, G ω₂ ∂μ) := by
    have h := hasSum_integral_iUnion hm_cnt
      (fun _ _ hij ↦ disjoint_left.mpr fun _ hi hj ↦ hij (hi.symm.trans hj)) hG_int.integrableOn
    have huniv : (⋃ k : ℕ, {ω | visibleCount dv 0 ω = k}) = univ := by
      ext ω
      simp
    rwa [huniv, Measure.restrict_univ] at h
  have hterm (k : ℕ) : ∫ ω₂ in {ω | visibleCount dv 0 ω = k}, G ω₂ ∂μ = rexp (-2 * m) *
      ((2 * m * √α / 2) ^ (2 * k + (0 : ℕ)) / ((k.factorial : ℝ) * ((k + 0).factorial : ℝ))) := by
    let fk (r : Fin k → ℝ) : ℝ := ∏ i : Fin k, rangeIntervalProb dv ε (r i)
    have hfk : Measurable fk := Finset.measurable_prod Finset.univ fun i _ ↦
      (measurable_rangeIntervalProb dv ε).comp (measurable_pi_apply i)
    have hcongr : EqOn G (fun ω₂ ↦ (rexp (-m) * m ^ k / (k.factorial : ℝ)) *
        fk (sortedRangesAt dv 0 k ω₂)) {ω | visibleCount dv 0 ω = k} := fun ω₂ hω₂ ↦ by
      have hlen := (length_rangeVector_landmarkPattern dv 0 ω₂).trans hω₂
      have hl_eq : rangeVector (landmarkPattern dv 0 ω₂) = List.ofFn (sortedRangesAt dv 0 k ω₂) :=
        List.ext_getElem (by simp [hlen]) fun i hi1 _ ↦ by
          rw [List.getElem_ofFn]
          exact (List.getD_eq_getElem _ 0 hi1).symm
      dsimp only [G, μ, m, fk]
      rw [prob_rangeVectorOverlap_eq lam hdv hε,
        length_rangeVector_landmarkPattern, hω₂, hl_eq, List.map_ofFn, List.prod_ofFn, comp_def]
    have hint_fk : ∫ r, fk r ∂Measure.pi (fun _ ↦ uniformDiskRadiusLaw dv) = α ^ k := by
      simp only [fk]
      rw [integral_fintype_prod_eq_pow (rangeIntervalProb dv ε), Fintype.card_fin,
        integral_rangeIntervalProb_eq hdv hε]
    rw [setIntegral_congr_fun (hm_cnt k) hcongr, integral_const_mul,
      ← integral_map (measurable_sortedRangesAt dv 0 k).aemeasurable hfk.aestronglyMeasurable,
      map_rangeVector_restrict_visibleCount_eq lam hdv 0 k, integral_smul_measure,
      ENNReal.toReal_ofReal (by positivity), smul_eq_mul, hint_fk,
      show meanVisibleCount lam dv = m from rfl, add_zero, Nat.add_zero,
      show 2 * m * √α / 2 = m * √α by ring, mul_pow, pow_mul m 2 k, sq m, pow_mul √α 2 k,
      Real.sq_sqrt hα_nn, show -2 * m = -m + -m by ring, Real.exp_add]
    ring
  have hbes :
      HasSum
        (fun k : ℕ ↦
          rexp (-2 * m) *
            ((2 * m * √α / 2) ^ (2 * k + (0 : ℕ)) /
              ((k.factorial : ℝ) * ((k + 0).factorial : ℝ))))
        (rexp (-2 * m) * Real.besselI 0 (2 * m * √α)) := by
    simpa only [Nat.cast_zero] using
      (Real.hasSum_besselI_natCast 0 (2 * m * √α)).mul_left (rexp (-2 * m))
  exact hsum_int.unique (hbes.congr_fun hterm)

/-- **Theorem 1** (`\label{the1}`, `\label{eq:the1}`). -/
theorem localizabilityProb_rangeVector_eq (lam : ℝ≥0) {dv ε : ℝ} (hdv : 0 < dv) (hε : 0 ≤ ε)
    {x : PlanarPoint} (hx : 2 * dv ≤ ‖x‖) :
    localizabilityProb lam dv x rangeVector (rangeVectorOverlap ε) = 1 -
      rexp (-2 * meanVisibleCount lam dv) * Real.besselI 0 (2 * meanVisibleCount lam dv *
        √(rangeOverlapFrac dv ε)) := by
  rw [localizabilityProb_eq_localizabilityProbIndep lam hx rangeVector (rangeVectorOverlap ε)
      (measurableSet_overlap_prod dv ε 0 x), localizabilityProbIndep_rangeVector_eq lam hdv hε x]

/-- **Theorem 1 (two-regime display)** (`\label{eq:the1}`, `\label{thm1:case1}`–`case2`). -/
theorem localizabilityProb_rangeVector_eq_ite (lam : ℝ≥0) {dv ε : ℝ} (hdv : 0 < dv) (hε : 0 ≤ ε)
    {x : PlanarPoint} (hx : 2 * dv ≤ ‖x‖) :
    localizabilityProb lam dv x rangeVector (rangeVectorOverlap ε) =
      if ε < dv then 1 - rexp (-2 * meanVisibleCount lam dv) * Real.besselI 0
        (2 * meanVisibleCount lam dv * √((8 * dv ^ 3 * ε - 6 * dv ^ 2 * ε ^ 2 + ε ^ 4) /
          (3 * dv ^ 4)))
      else 1 - rexp (-2 * meanVisibleCount lam dv) *
        Real.besselI 0 (2 * meanVisibleCount lam dv) := by
  rw [localizabilityProb_rangeVector_eq lam hdv hε hx]
  split_ifs with hlt
  · rw [rangeOverlapFrac_of_lt hdv hε hlt]
  · rw [rangeOverlapFrac_of_le hdv (not_lt.mp hlt), Real.sqrt_one, mul_one]

/-- Zero-noise range-vector localizability (`ε = 0`) attains the universal upper bound
`1 - exp (-2 * m)` (`\label{ub}`). -/
theorem localizabilityProb_rangeVector_zero_eq (lam : ℝ≥0) {dv : ℝ} (hdv : 0 < dv)
    {x : PlanarPoint} (hx : 2 * dv ≤ ‖x‖) :
    localizabilityProb lam dv x rangeVector (rangeVectorOverlap 0) =
      1 - rexp (-2 * meanVisibleCount lam dv) := by
  rw [localizabilityProb_rangeVector_eq lam hdv le_rfl hx,
    rangeOverlapFrac_zero_right hdv, Real.sqrt_zero, mul_zero, Real.besselI_zero]
  simp

/-- **Corollary 1** (`\label{cor1}`): Count reduction when `dv ≤ ε`. -/
theorem localizabilityProb_rangeVector_eq_count_of_le (lam : ℝ≥0) {dv ε : ℝ} (hdv : 0 < dv)
    (hε : dv ≤ ε) {x : PlanarPoint} (hx : 2 * dv ≤ ‖x‖) :
    localizabilityProb lam dv x rangeVector (rangeVectorOverlap ε) =
      localizabilityProb lam dv x Finset.card (· = ·) := by
  rw [localizabilityProb_rangeVector_eq lam hdv (hdv.le.trans hε) hx,
    rangeOverlapFrac_of_le hdv hε, Real.sqrt_one, mul_one,
    localizabilityProb_count_eq lam hdv.le hx]

private lemma exp_eq_tsum_real (y : ℝ) : rexp y = ∑' n : ℕ, y ^ n / (n.factorial : ℝ) := by
  rw [Real.exp_eq_exp_ℝ]
  exact congrFun NormedSpace.exp_eq_tsum_div y

/-- Gaussian-type exponential upper bound `I_0(z) ≤ exp (z ^ 2 / 4)` valid for all `z : ℝ`. -/
theorem besselI_zero_le_exp_sq_div_four (z : ℝ) : Real.besselI 0 z ≤ rexp (z ^ 2 / 4) := by
  have hb0 : HasSum (fun k : ℕ ↦ (z / 2) ^ (2 * k) / ((k.factorial : ℝ) * (k.factorial : ℝ)))
      (Real.besselI 0 z) := by
    simpa only [Nat.cast_zero, add_zero] using Real.hasSum_besselI_natCast 0 z
  refine hasSum_le (fun k ↦ ?_) hb0
    (exp_eq_tsum_real (z ^ 2 / 4) ▸ (Real.summable_pow_div_factorial (z ^ 2 / 4)).hasSum)
  rw [pow_mul, show (z / 2) ^ 2 = z ^ 2 / 4 by ring]
  have hf_pos : (0 : ℝ) < (k.factorial : ℝ) := by positivity
  have hf1 : (1 : ℝ) ≤ (k.factorial : ℝ) := mod_cast Nat.one_le_iff_ne_zero.mpr k.factorial_ne_zero
  exact div_le_div_of_nonneg_left (by positivity) hf_pos (le_mul_of_one_le_right hf_pos.le hf1)

/-- Two-sided closed-form bounds on Theorem 1 from `1 ≤ I_0(z) ≤ exp (z ^ 2 / 4)`. -/
theorem localizabilityProb_rangeVector_bounds (lam : ℝ≥0) {dv ε : ℝ} (hdv : 0 < dv) (hε : 0 ≤ ε)
    {x : PlanarPoint} (hx : 2 * dv ≤ ‖x‖) :
    1 - rexp (meanVisibleCount lam dv ^ 2 * rangeOverlapFrac dv ε - 2 * meanVisibleCount lam dv) ≤
      localizabilityProb lam dv x rangeVector (rangeVectorOverlap ε) ∧
    localizabilityProb lam dv x rangeVector (rangeVectorOverlap ε) ≤
      1 - rexp (-2 * meanVisibleCount lam dv) := by
  rw [localizabilityProb_rangeVector_eq lam hdv hε hx]
  let m := meanVisibleCount lam dv
  let α := rangeOverlapFrac dv ε
  have hhigh := besselI_zero_le_exp_sq_div_four (2 * m * √α)
  rw [mul_pow, mul_pow, Real.sq_sqrt (rangeOverlapFrac_nonneg dv ε),
    show 2 ^ 2 * m ^ 2 * α / 4 = m ^ 2 * α by ring] at hhigh
  have hlow := mul_le_mul_of_nonneg_left (Real.one_le_besselI_zero_left (2 * m * √α))
    (Real.exp_pos (-2 * m)).le
  have hmul := mul_le_mul_of_nonneg_left hhigh (Real.exp_pos (-2 * m)).le
  rw [← Real.exp_add, show -2 * m + m ^ 2 * α = m ^ 2 * α - 2 * m by ring] at hmul
  exact ⟨by linarith, by linarith⟩

private lemma centralBinom_mul_factorial_sq (k : ℕ) :
    ((2 * k).choose k : ℝ) * (k.factorial : ℝ) ^ 2 = ((2 * k).factorial : ℝ) := by
  have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_mul_of_pos_left k two_pos)
  rw [show 2 * k - k = k by omega] at h
  exact_mod_cast (by nlinarith [h] : (2 * k).choose k * k.factorial ^ 2 = (2 * k).factorial)

private lemma centralBinom_sq_bounds (k : ℕ) :
    (2 * (k : ℝ) + 1) * ((2 * k).choose k : ℝ) ^ 2 ≤ (16 : ℝ) ^ k ∧
      (16 : ℝ) ^ k ≤ (4 * (k : ℝ) + 1) * ((2 * k).choose k : ℝ) ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : ((k : ℝ) + 1) * ((2 * k + 2).choose (k + 1) : ℝ) =
        2 * (2 * (k : ℝ) + 1) * ((2 * k).choose k : ℝ) := by
      have h1 := centralBinom_mul_factorial_sq (k + 1)
      rw [show 2 * (k + 1) = 2 * k + 2 by omega, Nat.factorial_succ (2 * k + 1),
        Nat.factorial_succ (2 * k), Nat.factorial_succ k] at h1
      push_cast at h1
      rw [← centralBinom_mul_factorial_sq k] at h1
      exact mul_right_cancel₀ (by positivity : ((k : ℝ) + 1) * (k.factorial : ℝ) ^ 2 ≠ 0)
        (by linear_combination h1)
    have hsq : ((k : ℝ) + 1) ^ 2 * ((2 * k + 2).choose (k + 1) : ℝ) ^ 2 =
        4 * (2 * (k : ℝ) + 1) ^ 2 * ((2 * k).choose k : ℝ) ^ 2 := by
      linear_combination ((k : ℝ) + 1) * ((2 * k + 2).choose (k + 1) : ℝ) * hstep +
        2 * (2 * (k : ℝ) + 1) * ((2 * k).choose k : ℝ) * hstep
    rw [show 2 * (k + 1) = 2 * k + 2 by omega]
    push_cast
    have hk_pos : (0 : ℝ) < ((k : ℝ) + 1) ^ 2 := by positivity
    have hpow : (16 : ℝ) ^ (k + 1) = 16 * (16 : ℝ) ^ k := pow_succ' 16 k
    refine ⟨le_of_mul_le_mul_left ?_ hk_pos, le_of_mul_le_mul_left ?_ hk_pos⟩
    · nlinarith [ih.1, sq_nonneg ((2 * k).choose k : ℝ), (by nlinarith :
        4 * (2 * ((k : ℝ) + 1) + 1) * (2 * (k : ℝ) + 1) ≤ 16 * ((k : ℝ) + 1) ^ 2)]
    · nlinarith [ih.2, sq_nonneg ((2 * k).choose k : ℝ), (by nlinarith : 16 * ((k : ℝ) + 1) ^ 2 *
        (4 * (k : ℝ) + 1) ≤ 4 * (4 * ((k : ℝ) + 1) + 1) * (2 * (k : ℝ) + 1) ^ 2)]

private lemma hasSum_besselI_zero_sq (x : ℝ) : HasSum (fun k : ℕ ↦ ((2 * k).choose k : ℝ) ^ 2 /
    (16 : ℝ) ^ k * ((2 * x) ^ (2 * k) / ((2 * k).factorial : ℝ))) (Real.besselI 0 x ^ 2) := by
  let a : ℕ → ℝ := fun j ↦ (x / 2) ^ (2 * j) / ((j.factorial : ℝ) * (j.factorial : ℝ))
  have ha : HasSum a (Real.besselI 0 x) := by
    simpa only [a, Nat.cast_zero, add_zero] using Real.hasSum_besselI_natCast 0 x
  have ha_norm : Summable fun j : ℕ ↦ ‖a j‖ := ha.summable.congr fun j ↦ by
    dsimp [a]
    rw [pow_mul]
    exact (Real.norm_of_nonneg (by positivity)).symm
  have hcauchy := hasSum_sum_range_mul_of_summable_norm ha_norm ha_norm
  rw [ha.tsum_eq, ← sq] at hcauchy
  refine hcauchy.congr_fun fun k ↦ ?_
  have hterm : ∀ j ∈ Finset.range (k + 1), a j * a (k - j) =
      ((k.choose j : ℝ) ^ 2) * (x ^ (2 * k) / ((4 : ℝ) ^ k * (k.factorial : ℝ) ^ 2)) := by
    intro j hj
    have hjk := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hchoose : (k.choose j : ℝ) * (j.factorial : ℝ) * ((k - j).factorial : ℝ) =
        (k.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjk
    have hpow : (x / 2) ^ (2 * j) * (x / 2) ^ (2 * (k - j)) = x ^ (2 * k) / (4 : ℝ) ^ k := by
      rw [← pow_add, show 2 * j + 2 * (k - j) = 2 * k by omega, div_pow, pow_mul 2 2 k]
      norm_num
    have hcj : (k.choose j : ℝ) ≠ 0 := mod_cast (Nat.choose_pos hjk).ne'
    dsimp only [a]
    rw [div_mul_div_comm, hpow, ← hchoose]
    field_simp [hcj]
  have hC : ((2 * k).choose k : ℝ) ≠ 0 := mod_cast (Nat.choose_pos (by omega)).ne'
  have hsum_choose : (∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) ^ 2) =
      ((2 * k).choose k : ℝ) := by
    exact_mod_cast Nat.sum_range_choose_sq k
  have hpow16 : (16 : ℝ) ^ k = (4 : ℝ) ^ k * (4 : ℝ) ^ k := by
    rw [← mul_pow]
    norm_num
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, hsum_choose,
    ← centralBinom_mul_factorial_sq k, mul_pow 2 x (2 * k), pow_mul 2 2 k, hpow16,
    show (2 : ℝ) ^ 2 = 4 by norm_num]
  field_simp [hC]

private lemma besselI_zero_sq_yang_chu {x : ℝ} (hx : 0 < x) :
    (1 + 2 * x) * Real.besselI 0 x ^ 2 < rexp (2 * x) ∧
      rexp (2 * x) - 1 < (4 * x + 4 * x ^ 2) * Real.besselI 0 x ^ 2 := by
  let e (n : ℕ) : ℝ := (2 * x) ^ n / (n.factorial : ℝ)
  let b (k : ℕ) : ℝ := ((2 * k).choose k : ℝ) ^ 2
  let c (k : ℕ) : ℝ := b k / (16 : ℝ) ^ k * e (2 * k)
  have he_nn (n : ℕ) : 0 ≤ e n := by
    dsimp [e]
    positivity
  have he1 (k : ℕ) : 2 * x * e (2 * k) = (2 * (k : ℝ) + 1) * e (2 * k + 1) := by
    dsimp [e]
    rw [pow_succ, Nat.factorial_succ]
    push_cast
    field_simp
  have he2 (k : ℕ) : 4 * x ^ 2 * e (2 * k) =
      (2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1) * e (2 * k + 2) := by
    dsimp [e]
    rw [pow_succ _ (2 * k + 1), pow_succ _ (2 * k), Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    field_simp
    ring
  have hm2 : Injective (2 * · : ℕ → ℕ) := mul_right_injective₀ two_ne_zero
  have he_sum : Summable e := Real.summable_pow_div_factorial (2 * x)
  have he_sh : Summable fun n ↦ e (n + 1) := (summable_nat_add_iff 1).mpr he_sum
  have he_ev : Summable fun k ↦ e (2 * k) := he_sum.comp_injective hm2
  have he_od : Summable fun k ↦ e (2 * k + 1) := he_sh.comp_injective hm2
  have he_ev2 : Summable fun k ↦ e (2 * k + 2) :=
    he_sh.comp_injective ((add_left_injective 1).comp hm2)
  have hc : HasSum c (Real.besselI 0 x ^ 2) := hasSum_besselI_zero_sq x
  refine ⟨?_, ?_⟩
  · have hp : HasSum (fun k ↦ e (2 * k) + e (2 * k + 1)) (rexp (2 * x)) := by
      rw [exp_eq_tsum_real (2 * x), ← tsum_even_add_odd he_ev he_od]
      exact he_ev.hasSum.add he_od.hasSum
    refine hasSum_lt (fun k ↦ ?_) (i := 1) ?_ (hc.mul_left (1 + 2 * x)) hp
    · have hb : (2 * (k : ℝ) + 1) * b k ≤ (16 : ℝ) ^ k := (centralBinom_sq_bounds k).1
      have hbk : 0 ≤ b k := sq_nonneg _
      have h0 : c k ≤ e (2 * k) := mul_le_of_le_one_left (he_nn _)
        ((div_le_one (by positivity)).mpr (by nlinarith [k.cast_nonneg (α := ℝ)]))
      have h1 : 2 * x * c k ≤ e (2 * k + 1) := by
        have h1_eq : 2 * x * c k = b k / (16 : ℝ) ^ k * (2 * x * e (2 * k)) := by
          dsimp [c]
          ring
        rw [h1_eq, he1 k, ← mul_assoc]
        refine mul_le_of_le_one_left (he_nn _) ?_
        rw [div_mul_eq_mul_div, div_le_one (by positivity), mul_comm]
        exact hb
      linarith
    · have hc1 : c 1 = x ^ 2 / 2 := by
        norm_num [c, b, e]
        ring
      have he2_1 : e (2 * 1) = 2 * x ^ 2 := by
        norm_num [e]
        ring
      have he3_1 : e (2 * 1 + 1) = 4 * x ^ 3 / 3 := by
        norm_num [e]
        ring
      rw [hc1, he2_1, he3_1]
      linarith [sq_pos_of_pos hx, pow_pos hx 3]
  · have htail : ∑' n : ℕ, e (n + 1) = rexp (2 * x) - 1 := by
      have h0 := tsum_eq_zero_add' he_sh
      have he0 : e 0 = 1 := by simp [e]
      linarith [exp_eq_tsum_real (2 * x)]
    have hp : HasSum (fun k ↦ e (2 * k + 1) + e (2 * k + 2)) (rexp (2 * x) - 1) := by
      simpa only [show ∀ k, 2 * k + 1 + 1 = 2 * k + 2 by omega,
        tsum_even_add_odd (f := fun n ↦ e (n + 1)) he_od he_ev2, htail] using
        he_od.hasSum.add he_ev2.hasSum
    refine hasSum_lt (fun k ↦ ?_) (i := 0) ?_ hp (hc.mul_left (4 * x + 4 * x ^ 2))
    · have hb : (16 : ℝ) ^ k ≤ (4 * (k : ℝ) + 1) * b k := (centralBinom_sq_bounds k).2
      have hk0 : 0 ≤ (k : ℝ) := k.cast_nonneg
      have hbk : 0 ≤ b k := sq_nonneg _
      have hb1 : (16 : ℝ) ^ k ≤ 2 * (2 * (k : ℝ) + 1) * b k := hb.trans (by nlinarith)
      have hb2 : (16 : ℝ) ^ k ≤ (2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1) * b k :=
        hb.trans (mul_le_mul_of_nonneg_right (by nlinarith) hbk)
      have h1 : e (2 * k + 1) ≤ 4 * x * c k := by
        have h1_eq : 4 * x * c k =
            (2 * (2 * (k : ℝ) + 1) * b k / (16 : ℝ) ^ k) * e (2 * k + 1) := by
          dsimp [c]
          linear_combination 2 * b k / (16 : ℝ) ^ k * he1 k
        rw [h1_eq]
        exact le_mul_of_one_le_left (he_nn _) ((one_le_div (by positivity)).mpr hb1)
      have h2 : e (2 * k + 2) ≤ 4 * x ^ 2 * c k := by
        have h2_eq : 4 * x ^ 2 * c k =
            ((2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1) * b k / (16 : ℝ) ^ k) * e (2 * k + 2) := by
          dsimp [c]
          linear_combination b k / (16 : ℝ) ^ k * he2 k
        rw [h2_eq]
        exact le_mul_of_one_le_left (he_nn _) ((one_le_div (by positivity)).mpr hb2)
      linarith
    · have hc0 : c 0 = 1 := by simp [c, b, e]
      have he1_0 : e (2 * 0 + 1) = 2 * x := by simp [e]
      have he2_0 : e (2 * 0 + 2) = 2 * x ^ 2 := by
        norm_num [e]
        ring
      rw [hc0, he1_0, he2_0]
      linarith [sq_pos_of_pos hx]

/-- **Section IV Bessel Remark, Upper Bound** (lines 546–551). -/
theorem besselI_zero_lt_exp_div_sqrt_one_add_two_mul {x : ℝ} (hx : 0 < x) :
    Real.besselI 0 x < rexp x / √(1 + 2 * x) := by
  have h12x : 0 < 1 + 2 * x := by linarith
  have hsq_lt : (√(1 + 2 * x) * Real.besselI 0 x) ^ 2 < (rexp x) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt h12x.le, ← Real.exp_nat_mul, Nat.cast_ofNat]
    exact (besselI_zero_sq_yang_chu hx).1
  rwa [lt_div_iff₀ (Real.sqrt_pos.mpr h12x), mul_comm, ← pow_lt_pow_iff_left₀
    (mul_nonneg (Real.sqrt_nonneg _) (Real.besselI_zero_left_pos x).le) (Real.exp_pos x).le
    two_ne_zero]

/-- **Section IV Bessel Remark, Lower Bound** (lines 546–551). -/
theorem exp_div_one_add_two_mul_lt_besselI_zero {x : ℝ} (hx : 0 < x) :
    rexp x / (1 + 2 * x) < Real.besselI 0 x := by
  have h12x : 0 < 1 + 2 * x := by linarith
  have hI0_pos := Real.besselI_zero_left_pos x
  have hsq_lt : (rexp x) ^ 2 < ((1 + 2 * x) * Real.besselI 0 x) ^ 2 := by
    rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_pow]
    nlinarith [(besselI_zero_sq_yang_chu hx).2, Real.one_le_besselI_zero_left x]
  rwa [div_lt_iff₀ h12x, mul_comm,
    ← pow_lt_pow_iff_left₀ (Real.exp_pos x).le (by positivity) two_ne_zero]

/-! ### Proposition 1: High-Intensity Limit and Asymptotic Decay Rate -/

private lemma rangeOverlapFrac_pos {dv ε : ℝ} (hdv : 0 < dv) (hε : 0 < ε) :
    0 < rangeOverlapFrac dv ε := by
  by_cases hlt : ε < dv
  · rw [rangeOverlapFrac_of_lt hdv hε.le hlt]
    refine div_pos ?_ (by positivity)
    have hsub : 0 < dv - ε := sub_pos.mpr hlt
    rw [show 8 * dv ^ 3 * ε - 6 * dv ^ 2 * ε ^ 2 + ε ^ 4 =
      8 * dv ^ 2 * ε * (dv - ε) + 2 * dv ^ 2 * ε ^ 2 + ε ^ 4 by ring]
    positivity
  · rw [rangeOverlapFrac_of_le hdv (not_lt.mp hlt)]
    exact one_pos

private lemma tendsto_meanVisibleCount_atTop {dv : ℝ} (hdv : 0 < dv) :
    Tendsto (fun lam : ℝ≥0 ↦ meanVisibleCount lam dv) atTop atTop :=
  ((NNReal.tendsto_coe_atTop.mpr tendsto_id).atTop_mul_const (by positivity : 0 < π * dv ^ 2)).congr
    fun lam ↦ by
      dsimp only [id]
      rw [meanVisibleCount_def, mul_assoc]

/-- **Proposition 1 (asymptotic equivalence for `0 < ε`)** (`\label{prop1}`, `\label{eq:asym}`). -/
theorem tendsto_nonLocalizabilityProb_rangeVector_div_atTop {dv ε : ℝ} (hdv : 0 < dv) (hε : 0 < ε)
    {x : PlanarPoint} (hx : 2 * dv ≤ ‖x‖) :
    Tendsto (fun lam : ℝ≥0 ↦ nonLocalizabilityProb lam dv x rangeVector (rangeVectorOverlap ε) /
        (rexp (-2 * (1 - √(rangeOverlapFrac dv ε)) * meanVisibleCount lam dv) *
          (4 * π * √(rangeOverlapFrac dv ε) * meanVisibleCount lam dv) ^ (-(1 / 2 : ℝ))))
      atTop (𝓝 1) := by
  let α : ℝ := √(rangeOverlapFrac dv ε)
  have hα_pos : 0 < α := Real.sqrt_pos.mpr (rangeOverlapFrac_pos hdv hε)
  refine ((Real.tendsto_sqrt_mul_exp_neg_mul_besselI 0).comp
    (((tendsto_meanVisibleCount_atTop hdv).const_mul_atTop two_pos).atTop_mul_const
      hα_pos)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with lam hlam
  dsimp only [comp_apply]
  let m := meanVisibleCount lam dv
  have hm_pos : 0 < m := meanVisibleCount_pos hlam hdv
  have hnloc : nonLocalizabilityProb lam dv x rangeVector (rangeVectorOverlap ε) =
      rexp (-2 * m) * Real.besselI 0 (2 * m * α) := by
    linarith [localizabilityProb_eq_one_sub_nonLocalizabilityProb lam dv x rangeVector
      (rangeVectorOverlap ε) (measurableSet_overlap_diag dv ε x),
      localizabilityProb_rangeVector_eq lam hdv hε.le hx]
  have hrpow_eq : (4 * π * α * m) ^ (-(1 / 2 : ℝ)) = (√(2 * π * (2 * m * α)))⁻¹ := by
    rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
    congr 2
    ring
  have hexp_eq : rexp (-2 * m) = rexp (-2 * (1 - α) * m) * rexp (-(2 * m * α)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  change √(2 * π * (2 * m * α)) * rexp (-(2 * m * α)) * Real.besselI 0 (2 * m * α) =
    nonLocalizabilityProb lam dv x rangeVector (rangeVectorOverlap ε) /
      (rexp (-2 * (1 - α) * m) * (4 * π * α * m) ^ (-(1 / 2 : ℝ)))
  rw [hnloc, hrpow_eq, hexp_eq]
  have hsq_ne : √(2 * π * (2 * m * α)) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity : 0 < 2 * π * (2 * m * α))).ne'
  field_simp [(Real.exp_pos _).ne', hsq_ne]

/-- **Proposition 1 (Big-O decay rate)** (`\label{prop1}`). -/
theorem isBigO_nonLocalizabilityProb_rangeVector_atTop {dv ε : ℝ} (hdv : 0 < dv) (hε : 0 < ε)
    {x : PlanarPoint} (hx : 2 * dv ≤ ‖x‖) :
    (fun lam : ℝ≥0 ↦ nonLocalizabilityProb lam dv x rangeVector (rangeVectorOverlap ε)) =O[atTop]
      (fun lam : ℝ≥0 ↦ rexp (-2 * (1 - √(rangeOverlapFrac dv ε)) * meanVisibleCount lam dv) *
        (4 * π * √(rangeOverlapFrac dv ε) * meanVisibleCount lam dv) ^ (-(1 / 2 : ℝ))) := by
  have hev := (tendsto_nonLocalizabilityProb_rangeVector_div_atTop hdv hε hx).norm.eventually
    (gt_mem_nhds (by norm_num : ‖(1 : ℝ)‖ < 2))
  refine IsBigO.of_bound 2 ?_
  filter_upwards [hev, eventually_gt_atTop (0 : ℝ≥0)] with lam hbd hlam
  let α := √(rangeOverlapFrac dv ε)
  have hα_pos : 0 < α := Real.sqrt_pos.mpr (rangeOverlapFrac_pos hdv hε)
  have hm_pos : 0 < meanVisibleCount lam dv := meanVisibleCount_pos hlam hdv
  have hg_pos : 0 < ‖rexp (-2 * (1 - α) * meanVisibleCount lam dv) *
      (4 * π * α * meanVisibleCount lam dv) ^ (-(1 / 2 : ℝ))‖ := norm_pos_iff.mpr (by positivity)
  rw [norm_div] at hbd
  exact (div_le_iff₀ hg_pos).mp hbd.le

/-- **Proposition 1 (`P_{N-Loc} → 0`)** (`\label{prop1}`): Holds for every `0 ≤ ε`. -/
theorem tendsto_nonLocalizabilityProb_rangeVector_atTop {dv ε : ℝ} (hdv : 0 < dv) (hε : 0 ≤ ε)
    {x : PlanarPoint} (hx : 2 * dv ≤ ‖x‖) :
    Tendsto (fun lam : ℝ≥0 ↦ nonLocalizabilityProb lam dv x rangeVector (rangeVectorOverlap ε))
      atTop (𝓝 0) := by
  rcases hε.eq_or_lt with rfl | hε_pos
  · have hbot : Tendsto (fun lam : ℝ≥0 ↦ -2 * meanVisibleCount lam dv) atTop atBot := by
      simpa only [comp_def, neg_mul] using tendsto_neg_atTop_atBot.comp
        ((tendsto_meanVisibleCount_atTop hdv).const_mul_atTop two_pos)
    refine (Real.tendsto_exp_atBot.comp hbot).congr fun lam ↦ ?_
    dsimp only [comp_apply]
    have h1 := localizabilityProb_eq_one_sub_nonLocalizabilityProb lam dv x rangeVector
      (rangeVectorOverlap 0) (measurableSet_overlap_diag dv 0 x)
    have h2 := localizabilityProb_rangeVector_zero_eq lam hdv hx
    linarith
  · let α := √(rangeOverlapFrac dv ε)
    have hα_pos : 0 < α := Real.sqrt_pos.mpr (rangeOverlapFrac_pos hdv hε_pos)
    have hα_le : α ≤ 1 := Real.sqrt_le_one.mpr (rangeOverlapFrac_le_one dv ε)
    exact (isBigO_nonLocalizabilityProb_rangeVector_atTop hdv hε_pos hx).trans_tendsto
      (squeeze_zero' (Eventually.of_forall fun lam ↦ by
          have := meanVisibleCount_nonneg lam dv
          positivity)
        (Eventually.of_forall fun lam ↦ by
          have := meanVisibleCount_nonneg lam dv
          exact mul_le_of_le_one_left (Real.rpow_nonneg (by positivity) _)
            (Real.exp_le_one_iff.mpr (by nlinarith)))
        ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
          ((tendsto_meanVisibleCount_atTop hdv).const_mul_atTop (by positivity))))

/-- **Proposition 1 (`P_Loc → 1`)** (`\label{prop1}`): Holds for every `0 ≤ ε`. -/
theorem tendsto_localizabilityProb_rangeVector_atTop {dv ε : ℝ} (hdv : 0 < dv) (hε : 0 ≤ ε)
    {x : PlanarPoint} (hx : 2 * dv ≤ ‖x‖) :
    Tendsto (fun lam : ℝ≥0 ↦ localizabilityProb lam dv x rangeVector (rangeVectorOverlap ε))
      atTop (𝓝 1) := by
  have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub
    (tendsto_nonLocalizabilityProb_rangeVector_atTop hdv hε hx)
  rw [sub_zero] at hsub
  exact hsub.congr fun lam ↦
    (localizabilityProb_eq_one_sub_nonLocalizabilityProb lam dv x rangeVector
      (rangeVectorOverlap ε) (measurableSet_overlap_diag dv ε x)).symm

end Papers.arxiv_2409_09525
