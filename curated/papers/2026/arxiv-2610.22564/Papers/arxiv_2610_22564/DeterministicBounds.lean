module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nina Maria Gottschling, Jakob Gawlikowski,
   Michele Caprio, "Deterministic Bounds on Accuracy and Stability of Metric-Space Regression
   and Classification", arXiv:2610.22564 (v1), https://arxiv.org/abs/2610.22564v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Papers.arxiv_2610_22564.Defs

/-!
# Deterministic Accuracy Bounds and Upper-Hemicontinuous Attainment

Formalizes Theorem `\ref{thm:lowerboundapprx}`: the universal finite-sample lower bound on
empirical regression error by half the average kernel size, strict positivity under target
ambiguity, existence of anchor-wise optimal targets via the Heine-Borel property (`ProperSpace`),
characterization and upper bound of the unrestricted empirical optimum, and explicit construction
of an upper-hemicontinuous finite-valued minimizer singleton-valued near every anchor, all under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_22564.uhcCompactClass`, `Papers.arxiv_2610_22564.nonemptyBoundedClass`:
  admissible predictor classes of UHC compact-valued and nonempty bounded-valued maps.
- `Papers.arxiv_2610_22564.half_averageKernelSize_le_empiricalEError`,
  `Papers.arxiv_2610_22564.half_averageKernelSize_le_empiricalError`,
  `Papers.arxiv_2610_22564.averageKernelSize_pos_of_ambiguous`: universal empirical lower bound
  by half the average kernel size and strict positivity under target ambiguity.
- `Papers.arxiv_2610_22564.anchorObjective`, `Papers.arxiv_2610_22564.optimalAnchorTarget`:
  anchor-wise empirical `p`-th power objective and global minimizer via `ProperSpace`.
- `Papers.arxiv_2610_22564.anchorSepRadius`, `Papers.arxiv_2610_22564.optimalUHCRegressor`,
  `Papers.arxiv_2610_22564.deterministic_accuracy_bounds`: explicit UHC finite-valued minimizer
  and two-sided deterministic accuracy bounds.

## Source correspondence

- `arXiv:2610.22564v1`, `arxiv_draft.tex`:
  - Theorem `\label{thm:lowerboundapprx}` (lines 1458-1479, proof at lines 2462-2624):
    `half_averageKernelSize_le_empiricalEError`, `half_averageKernelSize_le_empiricalError`,
    `averageKernelSize_pos_of_ambiguous`, `anchorObjective`, `optimalAnchorTarget`,
    `sum_optimalAnchorTarget_le_sum_hausdorffDist`, `optimalAnchorError_le_averageKernelSize`,
    `optimalUHCRegressor`, `deterministic_accuracy_bounds`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_22564

open scoped ENNReal NNReal Topology
open Metric Filter Set

/-! ### Predictor classes and single-valued hemicontinuity -/

/-- Class of upper hemicontinuous set-valued predictors `φ : M₂ → Set Y` with nonempty compact
values at every input. -/
def uhcCompactClass {X : Type*} [PseudoMetricSpace X] (M₂ : Set X) (Y : Type*)
    [TopologicalSpace Y] : Set (M₂ → Set Y) :=
  {φ | UpperHemicontinuous φ ∧ ∀ x, (φ x).Nonempty ∧ IsCompact (φ x)}

@[simp]
theorem mem_uhcCompactClass_iff {X : Type*} [PseudoMetricSpace X] {M₂ : Set X} {Y : Type*}
    [TopologicalSpace Y] {φ : M₂ → Set Y} :
    φ ∈ uhcCompactClass M₂ Y ↔
      UpperHemicontinuous φ ∧ ∀ x, (φ x).Nonempty ∧ IsCompact (φ x) := by rfl

/-- Class of set-valued predictors `φ : M₂ → Set Y` with nonempty bounded values everywhere. -/
def nonemptyBoundedClass {X : Type*} (M₂ : Set X) (Y : Type*) [MetricSpace Y] :
    Set (M₂ → Set Y) :=
  {φ | ∀ x, (φ x).Nonempty ∧ Bornology.IsBounded (φ x)}

@[simp]
theorem mem_nonemptyBoundedClass_iff {X : Type*} {M₂ : Set X} {Y : Type*} [MetricSpace Y]
    {φ : M₂ → Set Y} :
    φ ∈ nonemptyBoundedClass M₂ Y ↔ ∀ x, (φ x).Nonempty ∧ Bornology.IsBounded (φ x) := by rfl

theorem uhcCompactClass_subset_nonemptyBoundedClass {X : Type*} [PseudoMetricSpace X]
    (M₂ : Set X) (Y : Type*) [MetricSpace Y] :
    uhcCompactClass M₂ Y ⊆ nonemptyBoundedClass M₂ Y :=
  fun _ hφ x ↦ ⟨(hφ.2 x).1, (hφ.2 x).2.isBounded⟩

theorem upperHemicontinuous_singletonPred {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {θ : α → β} (hθ : Continuous θ) : UpperHemicontinuous (singletonPred θ) := fun x ↦
  (upperHemicontinuousAt_iff_upperInverse (φ := singletonPred θ) (x := x)).mpr fun U hU ↦ by
    rw [singletonPred_apply, nhdsSet_singleton] at hU
    filter_upwards [hθ.continuousAt hU] with z hz
    rwa [mem_upperInverse_iff, singletonPred_apply, Set.singleton_subset_iff]

theorem singletonPred_mem_uhcCompactClass {X Y : Type*} [PseudoMetricSpace X]
    [TopologicalSpace Y] {M₂ : Set X} {θ : M₂ → Y} (hθ : Continuous θ) :
    singletonPred θ ∈ uhcCompactClass M₂ Y :=
  ⟨upperHemicontinuous_singletonPred hθ, fun x ↦ by
    rw [singletonPred_apply]; exact ⟨Set.singleton_nonempty _, isCompact_singleton⟩⟩

/-- When `φ` has nonempty bounded values, the extended-real empirical regression error coincides
with `ENNReal.ofReal` of the real-valued empirical regression error. -/
theorem empiricalEError_eq_ofReal_empiricalError {X Y : Type*} [MetricSpace Y]
    {M₁ : Set Y} {M₂ : Set X} (D : Multiset (M₁ × M₂)) {φ : M₂ → Set Y} {p : ℝ}
    (hp : 0 < p) (hφ : φ ∈ nonemptyBoundedClass M₂ Y) :
    empiricalEError D φ p = ENNReal.ofReal (empiricalError D φ p) := by
  have hinv_pos : 0 < 1 / p := one_div_pos.mpr hp
  rcases eq_or_ne D 0 with rfl | hD
  · simp only [empiricalEError_def, empiricalError_def, Multiset.map_zero, Multiset.sum_zero,
      mul_zero]
    rw [← ENNReal.ofReal_rpow_of_nonneg le_rfl hinv_pos.le, ENNReal.ofReal_zero]
  · have hcard : 0 < D.card := Multiset.card_pos.mpr hD
    rw [empiricalEError_def, empiricalError_def]
    have hmsum : ∀ (s : Multiset ℝ), (∀ x ∈ s, 0 ≤ x) →
        (s.map ENNReal.ofReal).sum = ENNReal.ofReal s.sum := fun s hs ↦ by
      induction s using Multiset.induction_on with
      | empty => simp
      | cons a s ih =>
        have hs' : ∀ x ∈ s, 0 ≤ x := fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx)
        simp only [Multiset.map_cons, Multiset.sum_cons, ih hs',
          ENNReal.ofReal_add (hs a (Multiset.mem_cons_self a s)) (Multiset.sum_nonneg hs')]
    set sR := D.map fun q ↦ Metric.hausdorffDist {(q.1 : Y)} (φ q.2) ^ p
    have hsR_nn : ∀ r ∈ sR, 0 ≤ r := fun r hr ↦ by
      rcases Multiset.mem_map.mp hr with ⟨q, _, rfl⟩
      exact Real.rpow_nonneg Metric.hausdorffDist_nonneg p
    rw [← ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (by positivity) (Multiset.sum_nonneg hsR_nn))
      hinv_pos.le, ENNReal.ofReal_mul (by positivity)]
    congr 2
    · rw [one_div, one_div, ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr hcard),
        ENNReal.ofReal_natCast]
    · rw [show (D.map fun q ↦ Metric.hausdorffEDist {(q.1 : Y)} (φ q.2) ^ p) =
          sR.map ENNReal.ofReal by
        dsimp only [sR]; rw [Multiset.map_map]; refine Multiset.map_congr rfl fun q _ ↦ ?_
        rw [Function.comp_apply,
          ← ENNReal.ofReal_rpow_of_nonneg Metric.hausdorffDist_nonneg hp.le, Metric.hausdorffDist,
          ENNReal.ofReal_toReal (Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
            (Set.singleton_nonempty _) (hφ q.2).1 Bornology.isBounded_singleton (hφ q.2).2)],
        hmsum sR hsR_nn]

/-! ### Step 1: Universal lower bound by half the average kernel size -/

private theorem totalSamples_pos {X Y : Type*} {M₁ : Set Y} {M₂ : Set X} {K : ℕ} [NeZero K]
    (C : ConstructedDataset M₁ M₂ K) (hN : ∀ k, 1 ≤ C.cardFeasible k) :
    0 < C.totalSamples := by
  rw [C.totalSamples_def]
  exact lt_of_lt_of_le (hN ⟨0, NeZero.pos K⟩)
    (Finset.single_le_sum (fun k _ ↦ Nat.zero_le (C.cardFeasible k)) (Finset.mem_univ _))

private theorem two_nsmul_sum_lt_eq_sum_ne {β : Type*} [AddCommMonoid β] {N : ℕ}
    (f : Fin N → Fin N → β) (hsym : ∀ i j, f i j = f j i) :
    2 • ∑ q ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun q ↦ q.1 < q.2), f q.1 q.2 =
      ∑ q ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun q ↦ q.1 ≠ q.2), f q.1 q.2 := by
  set S₁ := (Finset.univ : Finset (Fin N × Fin N)).filter (fun q ↦ q.1 < q.2)
  set S₂ := (Finset.univ : Finset (Fin N × Fin N)).filter (fun q ↦ q.2 < q.1)
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ lt_asymm h₁ h₂
  have hunion : S₁ ∪ S₂ = (Finset.univ : Finset (Fin N × Fin N)).filter (fun q ↦ q.1 ≠ q.2) := by
    ext ⟨a, b⟩; simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, Fin.lt_def, ne_eq, Fin.ext_iff]; omega
  have hswap : ∑ q ∈ S₂, f q.1 q.2 = ∑ q ∈ S₁, f q.1 q.2 :=
    Finset.sum_equiv (Equiv.prodComm (Fin N) (Fin N))
      (fun ⟨a, b⟩ ↦ by simp [S₁, S₂]) (fun ⟨a, b⟩ _ ↦ hsym a b)
  rw [← hunion, Finset.sum_union hdisj, hswap, two_nsmul]

private theorem sum_ne_add_eq_two_mul_pred_nsmul {β : Type*} [AddCommMonoid β] {N : ℕ}
    (u : Fin N → β) :
    ∑ q ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun q ↦ q.1 ≠ q.2), (u q.1 + u q.2) =
      2 • ((N - 1) • ∑ i : Fin N, u i) := by
  set S := (Finset.univ : Finset (Fin N × Fin N)).filter (fun q ↦ q.1 ≠ q.2)
  have hfst : ∑ q ∈ S, u q.1 = (N - 1) • ∑ i : Fin N, u i := by
    have hprod : S = ((Finset.univ : Finset (Fin N)) ×ˢ (Finset.univ : Finset (Fin N))).filter
        (fun q ↦ q.1 ≠ q.2) := by simp [S]
    rw [hprod, Finset.sum_filter, Finset.sum_product]
    have hrow : ∀ i : Fin N, (∑ j : Fin N, if i ≠ j then u i else 0) = (N - 1) • u i := fun i ↦ by
      have hfilt :
          (Finset.univ : Finset (Fin N)).filter (fun j ↦ i ≠ j) = Finset.univ.erase i := by
        ext j; simp [ne_comm]
      rw [← Finset.sum_filter, hfilt, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
    simp_rw [hrow, ← Finset.smul_sum]
  have hsnd : ∑ q ∈ S, u q.2 = ∑ q ∈ S, u q.1 :=
    Finset.sum_equiv (Equiv.prodComm (Fin N) (Fin N))
      (fun ⟨a, b⟩ ↦ by simp [S, ne_comm]) (fun _ _ ↦ rfl)
  rw [Finset.sum_add_distrib, hsnd, ← two_nsmul, hfst]

section Step1

variable {X Y : Type*} [MetricSpace Y] {M₁ : Set Y} {M₂ : Set X} {K : ℕ} [NeZero K]

/-- Extended-real lower bound on empirical error: every regressor `φ : M₂ → Set Y` with nonempty
values (even if unbounded) has extended empirical error at least half the average kernel size. -/
theorem half_averageKernelSize_le_empiricalEError (C : ConstructedDataset M₁ M₂ K)
    (hN : ∀ k, 1 ≤ C.cardFeasible k) {p : ℝ} (hp : 1 ≤ p)
    {φ : M₂ → Set Y} (hne : ∀ x, (φ x).Nonempty) :
    ENNReal.ofReal ((1 / 2 : ℝ) * averageKernelSize C p) ≤ empiricalEError C.toMultiset φ p := by
  have hp0 : 0 < p := by linarith
  have hinv_nn : 0 ≤ 1 / p := by positivity
  have hM_cast_pos : (0 : ℝ) < C.totalSamples := Nat.cast_pos.mpr (totalSamples_pos C hN)
  rw [averageKernelSize_def, C.empiricalEError_eq]
  set termR : Fin K → ℝ := fun k ↦
    if 1 < C.cardFeasible k then
      (2 / ((C.cardFeasible k : ℝ) - 1)) *
        ∑ q ∈ (Finset.univ : Finset (Fin (C.cardFeasible k) × Fin (C.cardFeasible k))).filter
          (fun q ↦ q.1 < q.2), dist (C.target k q.1 : Y) (C.target k q.2 : Y) ^ p
    else 0
  have htermR_nn : ∀ k, 0 ≤ termR k := fun k ↦ by
    dsimp only [termR]; split_ifs with hk
    · have hk' : (1 : ℝ) < C.cardFeasible k := Nat.one_lt_cast.mpr hk
      exact mul_nonneg (div_nonneg zero_le_two (by linarith))
        (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg dist_nonneg p)
    · exact le_rfl
  have hterm_le : ∀ k : Fin K, ENNReal.ofReal (termR k) ≤
      (2 : ℝ≥0∞) ^ p * ∑ n : Fin (C.cardFeasible k),
        Metric.hausdorffEDist {(C.target k n : Y)} (φ (C.anchor k)) ^ p := fun k ↦ by
    dsimp only [termR]; split_ifs with hk
    · set N := C.cardFeasible k
      set S_lt := (Finset.univ : Finset (Fin N × Fin N)).filter (fun q ↦ q.1 < q.2)
      set u : Fin N → ℝ≥0∞ := fun n ↦
        Metric.hausdorffEDist {(C.target k n : Y)} (φ (C.anchor k)) ^ p
      have hpair : ∀ q ∈ S_lt, edist (C.target k q.1 : Y) (C.target k q.2 : Y) ^ p ≤
          (2 : ℝ≥0∞) ^ (p - 1) * (u q.1 + u q.2) := fun q _ ↦ by
        rcases hne (C.anchor k) with ⟨z, hz⟩
        have hz₁ : edist (C.target k q.1 : Y) z ≤
            Metric.hausdorffEDist {(C.target k q.1 : Y)} (φ (C.anchor k)) := by
          rw [edist_comm, ← Metric.infEDist_singleton, Metric.hausdorffEDist_comm]
          exact Metric.infEDist_le_hausdorffEDist_of_mem hz
        have hz₂ : edist z (C.target k q.2 : Y) ≤
            Metric.hausdorffEDist {(C.target k q.2 : Y)} (φ (C.anchor k)) := by
          rw [← Metric.infEDist_singleton, Metric.hausdorffEDist_comm]
          exact Metric.infEDist_le_hausdorffEDist_of_mem hz
        exact (ENNReal.rpow_le_rpow ((edist_triangle _ z _).trans (add_le_add hz₁ hz₂))
          hp0.le).trans (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp)
      have hsum_edist : ENNReal.ofReal
          (∑ q ∈ S_lt, dist (C.target k q.1 : Y) (C.target k q.2 : Y) ^ p) =
          ∑ q ∈ S_lt, edist (C.target k q.1 : Y) (C.target k q.2 : Y) ^ p := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Real.rpow_nonneg dist_nonneg p)]
        exact Finset.sum_congr rfl fun _ _ ↦ by
          rw [← ENNReal.ofReal_rpow_of_nonneg dist_nonneg hp0.le, ← edist_dist]
      have h2 : (2 : ℝ≥0∞) ^ (p - 1) * (2 : ℝ≥0∞) = (2 : ℝ≥0∞) ^ p := calc
        (2 : ℝ≥0∞) ^ (p - 1) * (2 : ℝ≥0∞)
          = (2 : ℝ≥0∞) ^ (p - 1) * (2 : ℝ≥0∞) ^ (1 : ℝ) := by rw [ENNReal.rpow_one]
        _ = (2 : ℝ≥0∞) ^ p := by
            rw [← ENNReal.rpow_add (p - 1) 1 (by norm_num) (by norm_num)]; ring_nf
      have hdbl : (2 : ℝ≥0∞) * ∑ q ∈ S_lt, edist (C.target k q.1 : Y) (C.target k q.2 : Y) ^ p ≤
          (2 : ℝ≥0∞) ^ p * ((N - 1 : ℕ) : ℝ≥0∞) * ∑ n : Fin N, u n := calc
        (2 : ℝ≥0∞) * ∑ q ∈ S_lt, edist (C.target k q.1 : Y) (C.target k q.2 : Y) ^ p
          ≤ (2 : ℝ≥0∞) * ∑ q ∈ S_lt, ((2 : ℝ≥0∞) ^ (p - 1) * (u q.1 + u q.2)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpair) zero_le
        _ = (2 : ℝ≥0∞) ^ (p - 1) * (2 • ∑ q ∈ S_lt, (u q.1 + u q.2)) := by
            rw [← Finset.mul_sum, two_nsmul, ← two_mul, mul_left_comm]
        _ = (2 : ℝ≥0∞) ^ (p - 1) * (2 • ((N - 1) • ∑ n : Fin N, u n)) := by
            rw [two_nsmul_sum_lt_eq_sum_ne (fun i j ↦ u i + u j) (fun _ _ ↦ add_comm _ _),
              sum_ne_add_eq_two_mul_pred_nsmul]
        _ = (2 : ℝ≥0∞) ^ p * ((N - 1 : ℕ) : ℝ≥0∞) * ∑ n : Fin N, u n := by
            rw [← h2]; simp only [nsmul_eq_mul]; ring
      have hN1_pos : 0 < N - 1 := Nat.sub_pos_of_lt hk
      have hN1_real : (N : ℝ) - 1 = ((N - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub hk.le, Nat.cast_one]
      rw [ENNReal.ofReal_mul (div_nonneg zero_le_two (by rw [hN1_real]; positivity)),
        show ENNReal.ofReal (2 / ((N : ℝ) - 1)) = ((N - 1 : ℕ) : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞) by
          rw [hN1_real, div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg _)),
            ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr hN1_pos), ENNReal.ofReal_natCast,
            ENNReal.ofReal_ofNat],
        hsum_edist, mul_assoc]
      refine (mul_le_mul_of_nonneg_left hdbl zero_le).trans_eq ?_
      have hcancel : (((N - 1 : ℕ) : ℝ≥0∞)⁻¹ * ((N - 1 : ℕ) : ℝ≥0∞)) = 1 :=
        ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hN1_pos.ne') (ENNReal.natCast_ne_top _)
      calc
        ((N - 1 : ℕ) : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞) ^ p * ((N - 1 : ℕ) : ℝ≥0∞) * ∑ n : Fin N, u n)
          = (2 : ℝ≥0∞) ^ p * ((((N - 1 : ℕ) : ℝ≥0∞)⁻¹ * ((N - 1 : ℕ) : ℝ≥0∞)) *
              ∑ n : Fin N, u n) := by ring
        _ = (2 : ℝ≥0∞) ^ p * ∑ n : Fin N, u n := by rw [hcancel, one_mul]
    · simp
  set K_base : ℝ := (1 / (C.totalSamples : ℝ)) * ∑ k : Fin K, termR k
  set E_base : ℝ≥0∞ := (1 / (C.totalSamples : ℝ≥0∞)) *
    ∑ k : Fin K, ∑ n : Fin (C.cardFeasible k),
      Metric.hausdorffEDist {(C.target k n : Y)} (φ (C.anchor k)) ^ p
  have hK_nn : 0 ≤ K_base := mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ htermR_nn k)
  have hbase_le : ENNReal.ofReal K_base ≤ (2 : ℝ≥0∞) ^ p * E_base := by
    dsimp only [K_base, E_base]
    rw [ENNReal.ofReal_mul (by positivity), one_div, ENNReal.ofReal_inv_of_pos hM_cast_pos,
      ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ htermR_nn k)]
    refine (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun k _ ↦ hterm_le k) zero_le).trans_eq ?_
    rw [← Finset.mul_sum, one_div, mul_left_comm]
  have hrpow_le : (ENNReal.ofReal K_base) ^ (1 / p) ≤ (2 : ℝ≥0∞) * E_base ^ (1 / p) := by
    refine (ENNReal.rpow_le_rpow hbase_le hinv_nn).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hinv_nn, ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne',
      ENNReal.rpow_one]
  rw [ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_rpow_of_nonneg hK_nn hinv_nn,
    show ENNReal.ofReal (1 / 2 : ℝ) = (2 : ℝ≥0∞)⁻¹ by
      rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]]
  refine (mul_le_mul_of_nonneg_left hrpow_le zero_le).trans_eq ?_
  rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

/-- Real-valued lower bound on empirical error: every regressor `φ : M₂ → Set Y` with nonempty
bounded values has empirical error at least half the average kernel size. -/
theorem half_averageKernelSize_le_empiricalError (C : ConstructedDataset M₁ M₂ K)
    (hN : ∀ k, 1 ≤ C.cardFeasible k) {p : ℝ} (hp : 1 ≤ p)
    {φ : M₂ → Set Y} (hφ : φ ∈ nonemptyBoundedClass M₂ Y) :
    (1 / 2 : ℝ) * averageKernelSize C p ≤ empiricalError C.toMultiset φ p := by
  have hext := half_averageKernelSize_le_empiricalEError C hN hp (fun x ↦ (hφ x).1)
  rw [empiricalEError_eq_ofReal_empiricalError C.toMultiset (by linarith) hφ] at hext
  exact (ENNReal.ofReal_le_ofReal_iff (empiricalError_nonneg C.toMultiset φ p)).mp hext

/-- Strict positivity of `averageKernelSize` whenever at least one anchor feasible set contains
two distinct targets. -/
theorem averageKernelSize_pos_of_ambiguous (C : ConstructedDataset M₁ M₂ K)
    (hN : ∀ k, 1 ≤ C.cardFeasible k) {p : ℝ} (hp : 1 ≤ p)
    (hamb : ∃ (k : Fin K) (n n' : Fin (C.cardFeasible k)), C.target k n ≠ C.target k n') :
    0 < averageKernelSize C p := by
  have hp_inv : 0 < 1 / p := one_div_pos.mpr (by linarith)
  rcases hamb with ⟨k₀, n₁, n₂, hne_tgt⟩
  have hne_idx : n₁ ≠ n₂ := fun h ↦ hne_tgt (congrArg (C.target k₀) h)
  have hk₀_gt : 1 < C.cardFeasible k₀ := by
    have := n₁.isLt; have := n₂.isLt; have := Fin.val_ne_of_ne hne_idx; omega
  obtain ⟨q₀, hq₀_lt, hq₀_ne⟩ : ∃ q₀ : Fin (C.cardFeasible k₀) × Fin (C.cardFeasible k₀),
      q₀.1 < q₀.2 ∧ (C.target k₀ q₀.1 : Y) ≠ (C.target k₀ q₀.2 : Y) :=
    (lt_or_gt_of_ne hne_idx).elim (fun h ↦ ⟨(n₁, n₂), h, Subtype.coe_ne_coe.mpr hne_tgt⟩)
      (fun h ↦ ⟨(n₂, n₁), h, Subtype.coe_ne_coe.mpr hne_tgt.symm⟩)
  have hM_pos : (0 : ℝ) < C.totalSamples := Nat.cast_pos.mpr (totalSamples_pos C hN)
  have hsum_pos : (0 : ℝ) < ∑ k : Fin K,
      if 1 < C.cardFeasible k then
        (2 / ((C.cardFeasible k : ℝ) - 1)) *
          ∑ q ∈ (Finset.univ : Finset (Fin (C.cardFeasible k) × Fin (C.cardFeasible k))).filter
            (fun q ↦ q.1 < q.2), dist (C.target k q.1 : Y) (C.target k q.2 : Y) ^ p
      else 0 := by
    refine Finset.sum_pos' (fun k _ ↦ ?_) ⟨k₀, Finset.mem_univ k₀, ?_⟩
    · split_ifs with hk
      · have hk' : (1 : ℝ) < C.cardFeasible k := Nat.one_lt_cast.mpr hk
        exact mul_nonneg (div_nonneg zero_le_two (by linarith))
          (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg dist_nonneg p)
      · exact le_rfl
    · simp only [hk₀_gt, ↓reduceIte]
      have hk₀' : (1 : ℝ) < C.cardFeasible k₀ := Nat.one_lt_cast.mpr hk₀_gt
      exact mul_pos (div_pos zero_lt_two (by linarith))
        (Finset.sum_pos' (fun _ _ ↦ Real.rpow_nonneg dist_nonneg p)
          ⟨q₀, Finset.mem_filter.mpr ⟨Finset.mem_univ q₀, hq₀_lt⟩,
            Real.rpow_pos_of_pos (dist_pos.mpr hq₀_ne) p⟩)
  conv_lhs => rw [← Real.zero_rpow hp_inv.ne']
  rw [averageKernelSize_def]
  exact Real.rpow_lt_rpow le_rfl (mul_pos (by positivity) hsum_pos) hp_inv

/-- Under genuine target ambiguity, every nonempty bounded-valued regressor incurs strictly
positive empirical error on `C.toMultiset`. -/
theorem empiricalError_pos_of_ambiguous (C : ConstructedDataset M₁ M₂ K)
    (hN : ∀ k, 1 ≤ C.cardFeasible k) {p : ℝ} (hp : 1 ≤ p)
    (hamb : ∃ (k : Fin K) (n n' : Fin (C.cardFeasible k)), C.target k n ≠ C.target k n')
    {φ : M₂ → Set Y} (hφ : φ ∈ nonemptyBoundedClass M₂ Y) :
    0 < empiricalError C.toMultiset φ p := by
  linarith [averageKernelSize_pos_of_ambiguous C hN hp hamb,
    half_averageKernelSize_le_empiricalError C hN hp hφ]

/-- When `C.toMultiset` is an admissible enlargement (`IsAdmissibleEnlargement`) with distinct
anchors, `averageKernelSize C p` is strictly positive. -/
theorem averageKernelSize_pos_of_admissibleEnlargement {D_M R : Multiset (M₁ × M₂)}
    (C : ConstructedDataset M₁ M₂ K) (hN : ∀ k, 1 ≤ C.cardFeasible k)
    (hinj : Function.Injective C.anchor)
    (hadm : IsAdmissibleEnlargement D_M C.toMultiset R) {p : ℝ} (hp : 1 ≤ p) :
    0 < averageKernelSize C p := by
  rw [isAdmissibleEnlargement_iff] at hadm
  rcases hadm.2.2.2 with ⟨x, y, y', hyy', hy, hy'⟩
  rw [mem_feasibleSet_iff, C.mem_toMultiset_iff] at hy hy'
  rcases hy with ⟨k, n, hkn⟩; rcases hy' with ⟨k', n', hkn'⟩
  cases hinj ((Prod.ext_iff.mp hkn).2.trans (Prod.ext_iff.mp hkn').2.symm)
  exact averageKernelSize_pos_of_ambiguous C hN hp ⟨k, n, n', fun htarget ↦
    hyy' ((Prod.ext_iff.mp hkn).1.symm.trans (htarget.trans (Prod.ext_iff.mp hkn').1))⟩

end Step1

/-! ### Steps 2, 3, and 4: Anchor-wise optimal target and unrestricted optimum bounds -/

/-- Anchor-wise empirical `p`-th power distance objective
`f_k(z) = \frac{1}{N(k)} \sum_{n=1}^{N(k)} d_Y(y_{k,n}, z)^p` for `z : Y`. -/
noncomputable def anchorObjective {X Y : Type*} [MetricSpace Y] {M₁ : Set Y} {M₂ : Set X}
    {K : ℕ} (C : ConstructedDataset M₁ M₂ K) (p : ℝ) (k : Fin K) (z : Y) : ℝ :=
  (1 / (C.cardFeasible k : ℝ)) *
    ∑ n : Fin (C.cardFeasible k), dist (C.target k n : Y) z ^ p

theorem anchorObjective_def {X Y : Type*} [MetricSpace Y] {M₁ : Set Y} {M₂ : Set X}
    {K : ℕ} (C : ConstructedDataset M₁ M₂ K) (p : ℝ) (k : Fin K) (z : Y) :
    anchorObjective C p k z =
      (1 / (C.cardFeasible k : ℝ)) *
        ∑ n : Fin (C.cardFeasible k), dist (C.target k n : Y) z ^ p := by
  rfl

theorem continuous_anchorObjective {X Y : Type*} [MetricSpace Y] {M₁ : Set Y} {M₂ : Set X}
    {K : ℕ} (C : ConstructedDataset M₁ M₂ K) {p : ℝ} (hp : 0 ≤ p) (k : Fin K) :
    Continuous (anchorObjective C p k) := by
  refine continuous_const.mul ?_
  classical
  induction (Finset.univ : Finset (Fin (C.cardFeasible k))) using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s has ih =>
    have heq : (fun z : Y ↦ ∑ n ∈ insert a s, dist (C.target k n : Y) z ^ p) =
        fun z ↦ dist (C.target k a : Y) z ^ p + ∑ n ∈ s, dist (C.target k n : Y) z ^ p :=
      funext fun _ ↦ Finset.sum_insert has
    rw [heq]
    exact (((continuous_const.dist continuous_id).rpow_const fun _ ↦ Or.inr hp).add ih)

section OptimalAnchor

variable {X Y : Type*} [MetricSpace Y] [ProperSpace Y] {M₁ : Set Y} {M₂ : Set X} {K : ℕ}

/-- Under `ProperSpace Y` (Heine-Borel), `anchorObjective C p k` attains a global minimum over
`Y` inside `closedBall y_{k,1} (2 r_k)`. -/
theorem exists_isMinOn_anchorObjective (C : ConstructedDataset M₁ M₂ K)
    {k : Fin K} (hk : 1 ≤ C.cardFeasible k) {p : ℝ} (hp : 1 ≤ p) :
    ∃ z_k : Y, IsMinOn (anchorObjective C p k) Set.univ z_k := by
  have hp0 : 0 ≤ p := by linarith
  have hN_pos : (0 : ℝ) < C.cardFeasible k := Nat.cast_pos.mpr hk
  let n₀ : Fin (C.cardFeasible k) := ⟨0, hk⟩
  let y₁ : Y := C.target k n₀
  have hne_pairs :
      (Finset.univ : Finset (Fin (C.cardFeasible k) × Fin (C.cardFeasible k))).Nonempty :=
    ⟨(n₀, n₀), Finset.mem_univ _⟩
  let r_k : ℝ := Finset.univ.sup' hne_pairs fun q ↦
    dist (C.target k q.1 : Y) (C.target k q.2 : Y)
  have hr_nn : 0 ≤ r_k := by
    simpa [y₁] using Finset.le_sup' (fun q : Fin (C.cardFeasible k) × Fin (C.cardFeasible k) ↦
      dist (C.target k q.1 : Y) (C.target k q.2 : Y)) (Finset.mem_univ (n₀, n₀))
  have hr_bound : ∀ n n' : Fin (C.cardFeasible k),
      dist (C.target k n : Y) (C.target k n' : Y) ≤ r_k := fun n n' ↦
    Finset.le_sup' (fun q : Fin (C.cardFeasible k) × Fin (C.cardFeasible k) ↦
      dist (C.target k q.1 : Y) (C.target k q.2 : Y)) (Finset.mem_univ (n, n'))
  have hy₁_obj : anchorObjective C p k y₁ ≤ r_k ^ p := by
    rw [anchorObjective_def]
    refine (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun n _ ↦ Real.rpow_le_rpow dist_nonneg (hr_bound n n₀) hp0)
      (by positivity)).trans_eq ?_
    simp [hN_pos.ne']
  set B := Metric.closedBall y₁ (2 * r_k)
  have hy₁_mem : y₁ ∈ B := Metric.mem_closedBall_self (by positivity)
  obtain ⟨z_k, _, hz_k_min⟩ := (isCompact_closedBall y₁ (2 * r_k)).exists_isMinOn ⟨y₁, hy₁_mem⟩
    (continuous_anchorObjective C hp0 k).continuousOn
  refine ⟨z_k, fun z _ ↦ ?_⟩
  by_cases hzB : z ∈ B
  · exact hz_k_min hzB
  · have hz_dist : 2 * r_k < dist z y₁ := not_le.mp (Metric.mem_closedBall.not.mp hzB)
    have hz_lower : r_k ^ p ≤ anchorObjective C p k z := by
      rw [anchorObjective_def, show r_k ^ p = (1 / (C.cardFeasible k : ℝ)) *
        ∑ _ : Fin (C.cardFeasible k), r_k ^ p by simp [hN_pos.ne']]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ ?_) (by positivity)
      have htri : dist z y₁ ≤ dist (C.target k n : Y) z + r_k := by
        linarith [dist_triangle z (C.target k n : Y) y₁, dist_comm z (C.target k n : Y),
          hr_bound n n₀]
      exact Real.rpow_le_rpow hr_nn (by linarith) hp0
    exact (hz_k_min hy₁_mem).trans (hy₁_obj.trans hz_lower)

/-- Anchor-wise optimal target `z_k \in \arg\min_{z \in Y} f_k(z)` chosen via `ProperSpace Y`. -/
noncomputable def optimalAnchorTarget (C : ConstructedDataset M₁ M₂ K) (p : ℝ)
    (k : Fin K) (hk : 1 ≤ C.cardFeasible k) : Y :=
  if hp : 1 ≤ p then (exists_isMinOn_anchorObjective C hk hp).choose
  else (C.target k ⟨0, hk⟩ : Y)

theorem optimalAnchorTarget_spec (C : ConstructedDataset M₁ M₂ K)
    {k : Fin K} (hk : 1 ≤ C.cardFeasible k) {p : ℝ} (hp : 1 ≤ p) (z : Y) :
    anchorObjective C p k (optimalAnchorTarget C p k hk) ≤ anchorObjective C p k z := by
  simp only [optimalAnchorTarget, hp, ↓reduceDIte]
  exact (exists_isMinOn_anchorObjective C hk hp).choose_spec (Set.mem_univ z)

theorem sum_dist_optimalAnchorTarget_le (C : ConstructedDataset M₁ M₂ K)
    {k : Fin K} (hk : 1 ≤ C.cardFeasible k) {p : ℝ} (hp : 1 ≤ p) (z : Y) :
    ∑ n : Fin (C.cardFeasible k),
        dist (C.target k n : Y) (optimalAnchorTarget C p k hk) ^ p ≤
      ∑ n : Fin (C.cardFeasible k), dist (C.target k n : Y) z ^ p := by
  have hobj := optimalAnchorTarget_spec C hk hp z
  rw [anchorObjective_def, anchorObjective_def] at hobj
  exact le_of_mul_le_mul_left hobj (one_div_pos.mpr (Nat.cast_pos.mpr hk))

/-- For every nonempty bounded prediction set at anchor `k`, the sum of `p`-th power Hausdorff
residuals is bounded below by the anchor-wise sum at `optimalAnchorTarget`. -/
theorem sum_optimalAnchorTarget_le_sum_hausdorffDist (C : ConstructedDataset M₁ M₂ K)
    {k : Fin K} (hk : 1 ≤ C.cardFeasible k) {p : ℝ} (hp : 1 ≤ p)
    {φ : M₂ → Set Y} (hφ : φ ∈ nonemptyBoundedClass M₂ Y) :
    ∑ n : Fin (C.cardFeasible k),
        dist (C.target k n : Y) (optimalAnchorTarget C p k hk) ^ p ≤
      ∑ n : Fin (C.cardFeasible k),
        Metric.hausdorffDist {(C.target k n : Y)} (φ (C.anchor k)) ^ p := by
  rcases (hφ (C.anchor k)).1 with ⟨a, ha⟩
  refine (sum_dist_optimalAnchorTarget_le C hk hp a).trans (Finset.sum_le_sum fun n _ ↦ ?_)
  exact Real.rpow_le_rpow dist_nonneg
    (dist_le_hausdorffDist_singleton_left ha (hφ _).2) (by linarith)

/-- The unrestricted optimal error achieved by `optimalAnchorTarget` at every anchor is bounded
above by `averageKernelSize C p`. -/
theorem optimalAnchorError_le_averageKernelSize (C : ConstructedDataset M₁ M₂ K)
    (hN : ∀ k, 1 ≤ C.cardFeasible k) {p : ℝ} (hp : 1 ≤ p) :
    ((1 / (C.totalSamples : ℝ)) *
      ∑ k : Fin K, ∑ n : Fin (C.cardFeasible k),
        dist (C.target k n : Y) (optimalAnchorTarget C p k (hN k)) ^ p) ^ (1 / p) ≤
      averageKernelSize C p := by
  have hp0 : 0 < p := by linarith
  rw [averageKernelSize_def]
  refine Real.rpow_le_rpow
    (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg dist_nonneg p))
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (by positivity)) (by positivity)
  split_ifs with hk2
  · set N := C.cardFeasible k
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (hN k)
    have hk2_real : (1 : ℝ) < N := Nat.one_lt_cast.mpr hk2
    set z_k := optimalAnchorTarget C p k (hN k)
    have havg : (N : ℝ) * ∑ n : Fin N, dist (C.target k n : Y) z_k ^ p ≤
        ∑ j : Fin N, ∑ n : Fin N, dist (C.target k n : Y) (C.target k j : Y) ^ p := by
      rw [show (N : ℝ) * ∑ n : Fin N, dist (C.target k n : Y) z_k ^ p =
        ∑ _ : Fin N, ∑ n : Fin N, dist (C.target k n : Y) z_k ^ p by simp]
      exact Finset.sum_le_sum fun j _ ↦ sum_dist_optimalAnchorTarget_le C (hN k) hp _
    have hdbl : ∑ j : Fin N, ∑ n : Fin N, dist (C.target k n : Y) (C.target k j : Y) ^ p =
        2 * ∑ q ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun q ↦ q.1 < q.2),
          dist (C.target k q.1 : Y) (C.target k q.2 : Y) ^ p := by
      let f : Fin N → Fin N → ℝ := fun n j ↦ dist (C.target k n : Y) (C.target k j : Y) ^ p
      have hdiag : ∑ j : Fin N, ∑ n : Fin N, f n j =
          ∑ q ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun q ↦ q.1 ≠ q.2), f q.1 q.2 := by
        rw [Finset.univ_product_univ.symm, Finset.sum_filter, Finset.sum_product, Finset.sum_comm]
        refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hnj : n = j <;> simp [hnj, f, Real.zero_rpow hp0.ne']
      rw [hdiag, ← two_nsmul_sum_lt_eq_sum_ne f (fun _ _ ↦ by simp [f, dist_comm]),
        nsmul_eq_mul, Nat.cast_ofNat]
    have hdiv : ∑ n : Fin N, dist (C.target k n : Y) z_k ^ p ≤
        (2 / (N : ℝ)) * ∑ q ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun q ↦ q.1 < q.2),
          dist (C.target k q.1 : Y) (C.target k q.2 : Y) ^ p := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hN_pos, mul_comm]; exact havg.trans_eq hdbl
    exact hdiv.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left zero_le_two (by linarith) (by linarith))
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg dist_nonneg p))
  · let n₀ : Fin (C.cardFeasible k) := ⟨0, hN k⟩
    refine (sum_dist_optimalAnchorTarget_le C (hN k) hp (C.target k n₀ : Y)).trans
      (Finset.sum_nonpos fun n _ ↦ ?_)
    have hn : n = n₀ := by ext; have := hN k; have := n.isLt; omega
    subst hn; simp [Real.zero_rpow hp0.ne']

end OptimalAnchor

/-! ### Step 5: Explicit upper-hemicontinuous minimizer and two-sided deterministic bounds -/

section AnchorSep

variable {X Y : Type*} [PseudoMetricSpace X] {M₁ : Set Y} {M₂ : Set X} {K : ℕ}

/-- Positive separation radius `r = \frac{1}{3} \min_{k \ne k'} d_X(x_k, x_{k'})` for `K \ge 2`
(and `r = 1` when `K \le 1`) isolating closed balls around anchor inputs. -/
noncomputable def anchorSepRadius (C : ConstructedDataset M₁ M₂ K) : ℝ :=
  if h : (Finset.univ.offDiag : Finset (Fin K × Fin K)).Nonempty then
    (1 / 3 : ℝ) * Finset.univ.offDiag.inf' h (fun q ↦ dist (C.anchor q.1) (C.anchor q.2))
  else 1

theorem anchorSepRadius_def (C : ConstructedDataset M₁ M₂ K) :
    anchorSepRadius C =
      if h : (Finset.univ.offDiag : Finset (Fin K × Fin K)).Nonempty then
        (1 / 3 : ℝ) * Finset.univ.offDiag.inf' h (fun q ↦ dist (C.anchor q.1) (C.anchor q.2))
      else 1 := by
  rfl

theorem anchorSepRadius_pos (C : ConstructedDataset M₁ M₂ K)
    (hsep : ∀ k k', k ≠ k' → 0 < dist (C.anchor k) (C.anchor k')) :
    0 < anchorSepRadius C := by
  rw [anchorSepRadius_def]; split_ifs with h
  · exact mul_pos (by norm_num)
      ((Finset.lt_inf'_iff h).mpr fun q hq ↦ hsep q.1 q.2 (Finset.mem_offDiag.mp hq).2.2)
  · exact zero_lt_one

theorem anchorSepRadius_le_third_dist (C : ConstructedDataset M₁ M₂ K)
    {k k' : Fin K} (hne : k ≠ k') :
    anchorSepRadius C ≤ (1 / 3 : ℝ) * dist (C.anchor k) (C.anchor k') := by
  have hmem : (k, k') ∈ (Finset.univ.offDiag : Finset (Fin K × Fin K)) :=
    Finset.mem_offDiag.mpr ⟨Finset.mem_univ k, Finset.mem_univ k', hne⟩
  have hne_off : (Finset.univ.offDiag : Finset (Fin K × Fin K)).Nonempty := ⟨(k, k'), hmem⟩
  rw [anchorSepRadius_def]; simp only [hne_off, ↓reduceDIte]
  exact mul_le_mul_of_nonneg_left
    (Finset.inf'_le (fun q : Fin K × Fin K ↦ dist (C.anchor q.1) (C.anchor q.2)) hmem)
    (by norm_num)

theorem disjoint_anchorClosedBall (C : ConstructedDataset M₁ M₂ K)
    (hsep : ∀ k k', k ≠ k' → 0 < dist (C.anchor k) (C.anchor k'))
    {k k' : Fin K} (hne : k ≠ k') :
    Disjoint (Metric.closedBall (C.anchor k) (anchorSepRadius C))
      (Metric.closedBall (C.anchor k') (anchorSepRadius C)) := by
  refine Set.disjoint_left.mpr fun x hxk hxk' ↦ ?_
  linarith [Metric.mem_closedBall.mp hxk, Metric.mem_closedBall.mp hxk',
    anchorSepRadius_le_third_dist C hne, hsep k k' hne,
    dist_triangle (C.anchor k) x (C.anchor k'), dist_comm (C.anchor k) x]

end AnchorSep

section Step5

variable {X Y : Type*} [PseudoMetricSpace X] [MetricSpace Y] [ProperSpace Y]
  {M₁ : Set Y} {M₂ : Set X} {K : ℕ} [NeZero K]

/-- Explicit upper-hemicontinuous finite-valued regressor `\Phi`, taking `{z_k}` on
`\mathrm{int}(C_k)`, `{z_0, z_k}` on `\partial C_k`, and `{z_0}` outside `\bigcup_k C_k`. -/
noncomputable def optimalUHCRegressor (C : ConstructedDataset M₁ M₂ K)
    (hN : ∀ k, 1 ≤ C.cardFeasible k) (p : ℝ) (x : M₂) : Set Y :=
  let r := anchorSepRadius C
  let z₀ : Y := C.target ⟨0, NeZero.pos K⟩ ⟨0, hN _⟩
  @dite _ (∃ k : Fin K, x ∈ interior (Metric.closedBall (C.anchor k) r))
    (Classical.propDecidable _)
    (fun h₁ ↦ {optimalAnchorTarget C p h₁.choose (hN h₁.choose)})
    (fun _ ↦
      @dite _ (∃ k : Fin K, x ∈ frontier (Metric.closedBall (C.anchor k) r))
        (Classical.propDecidable _)
        (fun h₂ ↦ {z₀, optimalAnchorTarget C p h₂.choose (hN h₂.choose)})
        (fun _ ↦ {z₀}))

theorem optimalUHCRegressor_nonempty (C : ConstructedDataset M₁ M₂ K)
    (hN : ∀ k, 1 ≤ C.cardFeasible k) (p : ℝ) (x : M₂) :
    (optimalUHCRegressor C hN p x).Nonempty := by
  dsimp only [optimalUHCRegressor]; split_ifs
  · exact Set.singleton_nonempty _
  · exact Set.insert_nonempty _ _
  · exact Set.singleton_nonempty _

theorem optimalUHCRegressor_finite (C : ConstructedDataset M₁ M₂ K)
    (hN : ∀ k, 1 ≤ C.cardFeasible k) (p : ℝ) (x : M₂) :
    (optimalUHCRegressor C hN p x).Finite := by
  dsimp only [optimalUHCRegressor]; split_ifs
  · exact Set.finite_singleton _
  · exact (Set.finite_singleton _).insert _
  · exact Set.finite_singleton _

private theorem optimalUHCRegressor_eq_of_mem_interior (C : ConstructedDataset M₁ M₂ K)
    (hN : ∀ k, 1 ≤ C.cardFeasible k)
    (hsep : ∀ k k', k ≠ k' → 0 < dist (C.anchor k) (C.anchor k')) (p : ℝ) {k : Fin K} {x : M₂}
    (hx : x ∈ interior (Metric.closedBall (C.anchor k) (anchorSepRadius C))) :
    optimalUHCRegressor C hN p x = {optimalAnchorTarget C p k (hN k)} := by
  have h₁ : ∃ j : Fin K, x ∈ interior (Metric.closedBall (C.anchor j) (anchorSepRadius C)) :=
    ⟨k, hx⟩
  dsimp only [optimalUHCRegressor]; rw [dite_eq_left_of_eq_true (eq_true h₁)]
  have hjk : h₁.choose = k := by
    by_contra hne; exact Set.disjoint_left.mp (disjoint_anchorClosedBall C hsep hne)
      (interior_subset h₁.choose_spec) (interior_subset hx)
  simp only [hjk]

private theorem optimalUHCRegressor_eq_of_mem_frontier (C : ConstructedDataset M₁ M₂ K)
    (hN : ∀ k, 1 ≤ C.cardFeasible k)
    (hsep : ∀ k k', k ≠ k' → 0 < dist (C.anchor k) (C.anchor k')) (p : ℝ) {k : Fin K} {x : M₂}
    (hx : x ∈ frontier (Metric.closedBall (C.anchor k) (anchorSepRadius C))) :
    optimalUHCRegressor C hN p x =
      {(C.target ⟨0, NeZero.pos K⟩ ⟨0, hN _⟩ : Y), optimalAnchorTarget C p k (hN k)} := by
  have hx_cb : x ∈ Metric.closedBall (C.anchor k) (anchorSepRadius C) := by
    have hcl := hx.1; rwa [Metric.isClosed_closedBall.closure_eq] at hcl
  have hnot_int : ¬∃ j : Fin K,
      x ∈ interior (Metric.closedBall (C.anchor j) (anchorSepRadius C)) := fun ⟨j, hj⟩ ↦ by
    by_cases hjk : j = k
    · subst hjk; exact hx.2 hj
    · exact Set.disjoint_left.mp (disjoint_anchorClosedBall C hsep hjk) (interior_subset hj) hx_cb
  have h₂ : ∃ j : Fin K, x ∈ frontier (Metric.closedBall (C.anchor j) (anchorSepRadius C)) :=
    ⟨k, hx⟩
  dsimp only [optimalUHCRegressor]
  rw [dite_eq_right_of_eq_false (eq_false hnot_int), dite_eq_left_of_eq_true (eq_true h₂)]
  have hjk : h₂.choose = k := by
    by_contra hne
    have hcl := h₂.choose_spec.1; rw [Metric.isClosed_closedBall.closure_eq] at hcl
    exact Set.disjoint_left.mp (disjoint_anchorClosedBall C hsep hne) hcl hx_cb
  simp only [hjk]

private theorem optimalUHCRegressor_eq_of_notMem_iUnion (C : ConstructedDataset M₁ M₂ K)
    (hN : ∀ k, 1 ≤ C.cardFeasible k) (p : ℝ)
    {x : M₂} (hx : x ∉ ⋃ k : Fin K, Metric.closedBall (C.anchor k) (anchorSepRadius C)) :
    optimalUHCRegressor C hN p x = {(C.target ⟨0, NeZero.pos K⟩ ⟨0, hN _⟩ : Y)} := by
  have hnot : ∀ k : Fin K, x ∉ Metric.closedBall (C.anchor k) (anchorSepRadius C) :=
    fun k hxk ↦ hx (Set.mem_iUnion.mpr ⟨k, hxk⟩)
  have h₁ : ¬∃ k : Fin K, x ∈ interior (Metric.closedBall (C.anchor k) (anchorSepRadius C)) :=
    fun ⟨k, hxk⟩ ↦ hnot k (interior_subset hxk)
  have h₂ : ¬∃ k : Fin K, x ∈ frontier (Metric.closedBall (C.anchor k) (anchorSepRadius C)) :=
    fun ⟨k, hxk⟩ ↦ by
      have hcl := hxk.1; rw [Metric.isClosed_closedBall.closure_eq] at hcl; exact hnot k hcl
  dsimp only [optimalUHCRegressor]
  rw [dite_eq_right_of_eq_false (eq_false h₁), dite_eq_right_of_eq_false (eq_false h₂)]

theorem optimalUHCRegressor_eq_singleton_on_ball (C : ConstructedDataset M₁ M₂ K)
    (hN : ∀ k, 1 ≤ C.cardFeasible k)
    (hsep : ∀ k k', k ≠ k' → 0 < dist (C.anchor k) (C.anchor k')) (p : ℝ)
    (k : Fin K) {x : M₂} (hx : x ∈ Metric.ball (C.anchor k) (anchorSepRadius C)) :
    optimalUHCRegressor C hN p x = {optimalAnchorTarget C p k (hN k)} :=
  optimalUHCRegressor_eq_of_mem_interior C hN hsep p
    (interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball hx)

theorem optimalUHCRegressor_mem_uhcCompactClass (C : ConstructedDataset M₁ M₂ K)
    (hN : ∀ k, 1 ≤ C.cardFeasible k)
    (hsep : ∀ k k', k ≠ k' → 0 < dist (C.anchor k) (C.anchor k')) (p : ℝ) :
    optimalUHCRegressor C hN p ∈ uhcCompactClass M₂ Y := by
  refine ⟨fun x ↦ (upperHemicontinuousAt_iff_upperInverse (φ := optimalUHCRegressor C hN p)
    (x := x)).mpr fun U hU ↦ ?_, fun x ↦ ⟨optimalUHCRegressor_nonempty C hN p x,
      (optimalUHCRegressor_finite C hN p x).isCompact⟩⟩
  have hsubU : optimalUHCRegressor C hN p x ⊆ U := subset_of_mem_nhdsSet hU
  set r := anchorSepRadius C
  by_cases h_union : x ∈ ⋃ k : Fin K, Metric.closedBall (C.anchor k) r
  · rcases Set.mem_iUnion.mp h_union with ⟨k, hxk⟩
    by_cases h_int : x ∈ interior (Metric.closedBall (C.anchor k) r)
    · filter_upwards [isOpen_interior.mem_nhds h_int] with x' hx'
      rwa [mem_upperInverse_iff, optimalUHCRegressor_eq_of_mem_interior C hN hsep p hx',
        ← optimalUHCRegressor_eq_of_mem_interior C hN hsep p h_int]
    · have hφx := optimalUHCRegressor_eq_of_mem_frontier C hN hsep p
        ⟨by rwa [Metric.isClosed_closedBall.closure_eq], h_int⟩
      set E := ⋃ k' : {k' : Fin K // k' ≠ k}, Metric.closedBall (C.anchor k'.1) r
      have hE_closed : IsClosed E := isClosed_iUnion_of_finite fun _ ↦ Metric.isClosed_closedBall
      have hx_notE : x ∉ E := by
        simp only [E, Set.mem_iUnion, Subtype.exists, not_exists]
        exact fun k' hk' hx' ↦ Set.disjoint_left.mp (disjoint_anchorClosedBall C hsep hk') hx' hxk
      filter_upwards [hE_closed.isOpen_compl.mem_nhds hx_notE] with x' hx'
      rw [mem_upperInverse_iff]; refine Subset.trans ?_ (hφx ▸ hsubU)
      by_cases hx'_cb : x' ∈ Metric.closedBall (C.anchor k) r
      · by_cases hx'_int : x' ∈ interior (Metric.closedBall (C.anchor k) r)
        · rw [optimalUHCRegressor_eq_of_mem_interior C hN hsep p hx'_int]
          exact Set.singleton_subset_iff.mpr (Set.mem_insert_of_mem _ rfl)
        · rw [optimalUHCRegressor_eq_of_mem_frontier C hN hsep p
            ⟨by rwa [Metric.isClosed_closedBall.closure_eq], hx'_int⟩]
      · have hx'_out : x' ∉ ⋃ j : Fin K, Metric.closedBall (C.anchor j) r := fun hmem ↦ by
          rcases Set.mem_iUnion.mp hmem with ⟨j, hxj⟩
          by_cases hjk : j = k
          · subst hjk; exact hx'_cb hxj
          · exact hx' (Set.mem_iUnion.mpr ⟨⟨j, hjk⟩, hxj⟩)
        rw [optimalUHCRegressor_eq_of_notMem_iUnion C hN p hx'_out]
        exact Set.singleton_subset_iff.mpr (Set.mem_insert _ _)
  · filter_upwards [(isClosed_iUnion_of_finite fun _ ↦
      Metric.isClosed_closedBall).isOpen_compl.mem_nhds h_union] with x' hx'
    rwa [mem_upperInverse_iff, optimalUHCRegressor_eq_of_notMem_iUnion C hN p hx',
      ← optimalUHCRegressor_eq_of_notMem_iUnion C hN p h_union]

theorem empiricalError_optimalUHCRegressor (C : ConstructedDataset M₁ M₂ K)
    (hN : ∀ k, 1 ≤ C.cardFeasible k)
    (hsep : ∀ k k', k ≠ k' → 0 < dist (C.anchor k) (C.anchor k')) (p : ℝ) :
    empiricalError C.toMultiset (optimalUHCRegressor C hN p) p =
      ((1 / (C.totalSamples : ℝ)) * ∑ k : Fin K, ∑ n : Fin (C.cardFeasible k),
        dist (C.target k n : Y) (optimalAnchorTarget C p k (hN k)) ^ p) ^ (1 / p) := by
  rw [C.empiricalError_eq]; congr 2
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  rw [optimalUHCRegressor_eq_singleton_on_ball C hN hsep p k
    (Metric.mem_ball_self (anchorSepRadius_pos C hsep))]
  have hd : Metric.hausdorffDist {(C.target k n : Y)} {optimalAnchorTarget C p k (hN k)} =
      dist (C.target k n : Y) (optimalAnchorTarget C p k (hN k)) := by
    rw [hausdorffDist_singleton_left_eq_ciSup (Set.singleton_nonempty _)
      Bornology.isBounded_singleton]; exact ciSup_unique
  rw [hd]

/-- Two-sided deterministic bounds on the best achievable empirical regression error on
`C.toMultiset`, equality of the infimum over upper hemicontinuous nonempty compact-valued
regressors and all nonempty bounded-valued regressors, attainment by `optimalUHCRegressor`, and
local singleton-valuedness near every anchor. -/
theorem deterministic_accuracy_bounds (C : ConstructedDataset M₁ M₂ K)
    (hN : ∀ k, 1 ≤ C.cardFeasible k) {p : ℝ} (hp : 1 ≤ p)
    (hsep : ∀ k k', k ≠ k' → 0 < dist (C.anchor k) (C.anchor k')) :
    let L_uhc := sInf ((empiricalError C.toMultiset · p) '' uhcCompactClass M₂ Y)
    let L_all := sInf ((empiricalError C.toMultiset · p) '' nonemptyBoundedClass M₂ Y)
    let Φ := optimalUHCRegressor C hN p
    (1 / 2 : ℝ) * averageKernelSize C p ≤ L_uhc ∧ L_uhc = L_all ∧
      L_all ≤ averageKernelSize C p ∧ Φ ∈ uhcCompactClass M₂ Y ∧
      empiricalError C.toMultiset Φ p = L_all ∧
      ∀ k : Fin K, ∃ U : Set M₂, IsOpen U ∧ C.anchor k ∈ U ∧
        ∀ x ∈ U, Φ x = {optimalAnchorTarget C p k (hN k)} := by
  dsimp only; set Φ := optimalUHCRegressor C hN p
  set S_uhc := (empiricalError C.toMultiset · p) '' uhcCompactClass M₂ Y
  set S_all := (empiricalError C.toMultiset · p) '' nonemptyBoundedClass M₂ Y
  have hΦ_uhc : Φ ∈ uhcCompactClass M₂ Y := optimalUHCRegressor_mem_uhcCompactClass C hN hsep p
  have hΦ_all : Φ ∈ nonemptyBoundedClass M₂ Y :=
    uhcCompactClass_subset_nonemptyBoundedClass M₂ Y hΦ_uhc
  have hbdd_all : BddBelow S_all :=
    ⟨0, by rintro _ ⟨φ, _, rfl⟩; exact empiricalError_nonneg _ _ _⟩
  have hbdd_uhc : BddBelow S_uhc :=
    hbdd_all.mono (Set.image_mono (uhcCompactClass_subset_nonemptyBoundedClass M₂ Y))
  have hΦ_min : ∀ φ ∈ nonemptyBoundedClass M₂ Y,
      empiricalError C.toMultiset Φ p ≤ empiricalError C.toMultiset φ p := fun φ hφ ↦ by
    rw [empiricalError_optimalUHCRegressor C hN hsep p, C.empiricalError_eq]
    exact Real.rpow_le_rpow
      (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg dist_nonneg p))
      (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun k _ ↦ sum_optimalAnchorTarget_le_sum_hausdorffDist C (hN k) hp hφ)
        (by positivity))
      (by positivity)
  have hle_all : empiricalError C.toMultiset Φ p ≤ sInf S_all :=
    le_csInf ⟨empiricalError C.toMultiset Φ p, Φ, hΦ_all, rfl⟩ fun _ ⟨φ, hφ, h⟩ ↦ h ▸ hΦ_min φ hφ
  have hle_uhc : sInf S_uhc ≤ empiricalError C.toMultiset Φ p :=
    csInf_le hbdd_uhc ⟨Φ, hΦ_uhc, rfl⟩
  have hall_le_uhc : sInf S_all ≤ sInf S_uhc :=
    csInf_le_csInf hbdd_all ⟨empiricalError C.toMultiset Φ p, Φ, hΦ_uhc, rfl⟩
      (Set.image_mono (uhcCompactClass_subset_nonemptyBoundedClass M₂ Y))
  have heq_inf : sInf S_uhc = sInf S_all := le_antisymm (hle_uhc.trans hle_all) hall_le_uhc
  have hatt : empiricalError C.toMultiset Φ p = sInf S_all :=
    le_antisymm hle_all (hall_le_uhc.trans hle_uhc)
  refine ⟨?_, heq_inf, ?_, hΦ_uhc, hatt, fun k ↦ ⟨Metric.ball (C.anchor k) (anchorSepRadius C),
    Metric.isOpen_ball, Metric.mem_ball_self (anchorSepRadius_pos C hsep),
    fun _ hx ↦ optimalUHCRegressor_eq_singleton_on_ball C hN hsep p k hx⟩⟩
  · rw [heq_inf, ← hatt]; exact half_averageKernelSize_le_empiricalError C hN hp hΦ_all
  · rw [← hatt, empiricalError_optimalUHCRegressor C hN hsep p]
    exact optimalAnchorError_le_averageKernelSize C hN hp

end Step5

end Papers.arxiv_2610_22564
