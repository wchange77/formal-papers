module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ery Arias-Castro, Jue Wang, "RANSAC
   Algorithms for Subspace Recovery and Subspace Clustering", arXiv:1711.11220v5,
   https://arxiv.org/abs/1711.11220. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1711_11220.Defs
public import TauCeti.Probability.Distributions.NegativeHypergeometric.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import TauCeti.Probability.Distributions.Geometric.Basic

/-!
# RANSAC for Single Subspace Recovery

Exactness, combinatorial success probability, geometric iteration complexity, sampling without
replacement, and dimension-sweep guarantees for canonical RANSAC subspace recovery, proved
unconditionally under standard Lean axioms.

## Main declarations

- `isTupleLinearlyDependent_iff_subset_inliers`, `tupleSpan_eq_of_isTupleLinearlyDependent`,
  `ransacRecovery_exact`: Exactness of the `(d + 1)`-tuple dependence stopping test and output
  subspace recovery.
- `filter_isTupleLinearlyDependent_powersetCard`,
  `card_filter_isTupleLinearlyDependent_powersetCard`, `card_filter_div_card_powersetCard`:
  Combinatorial count `m.choose (d + 1)` of inlier `(d + 1)`-subsets out of `n.choose (d + 1)`
  total combinations.
- `integral_posGeometricMeasure`, `integral_posGeometricMeasure_ransacRecoveryProb`: Expected
  number of independent iterations `1 / θ₁` under the positive-integer geometric distribution.
- `inv_ransacRecoveryProb_ge`, `inv_ransacRecoveryProb_le`,
  `tendsto_inv_ransacRecoveryProb_div_pow`,
  `tendsto_inv_ransacRecoveryProb_div_pow_of_sq_div_tendsto`: Finite sandwich bounds and
  asymptotic `(n / m) ^ (d + 1)` scaling for fixed `d` and in the regime
  `(d + 1) ^ 2 / m → 0`.
- `withoutReplacement_worstCase_draws`, `withoutReplacement_worstCase_sharp`,
  `integral_succ_negativeHypergeometricMeasure_eq`,
  `negHypergeometric_mean_le_inv_ransacRecoveryProb`,
  `integral_succ_negativeHypergeometricMeasure_le`: Worst-case `N - M + 1` and expected
  `(N + 1) / (M + 1) ≤ N / M` draws without replacement via `negativeHypergeometricMeasure`.
- `unknownDim_no_false_positive`, `unknownDim_sweep_guarantee`: Dimension-sweep correctness when
  `d` is unknown.

## Source correspondence

- Section 2.1 (`paper-v5.tex:159-167`, Algorithm 1):
  `isTupleLinearlyDependent_iff_subset_inliers`, `tupleSpan_eq_of_isTupleLinearlyDependent`,
  `ransacRecovery_exact`.
- Section 2.1 (`paper-v5.tex:172-184`, Proposition 1):
  `filter_isTupleLinearlyDependent_powersetCard`,
  `card_filter_isTupleLinearlyDependent_powersetCard`, `card_filter_div_card_powersetCard`,
  `integral_posGeometricMeasure`, `integral_posGeometricMeasure_ransacRecoveryProb`,
  `inv_ransacRecoveryProb_ge`, `inv_ransacRecoveryProb_le`,
  `tendsto_inv_ransacRecoveryProb_div_pow`,
  `tendsto_inv_ransacRecoveryProb_div_pow_of_sq_div_tendsto`.
- Section 2.1 (`paper-v5.tex:188-190`, Remark 2):
  `withoutReplacement_worstCase_draws`, `withoutReplacement_worstCase_sharp`,
  `integral_succ_negativeHypergeometricMeasure_eq`,
  `negHypergeometric_mean_le_inv_ransacRecoveryProb`,
  `integral_succ_negativeHypergeometricMeasure_le`.
- Section 2.1 (`paper-v5.tex:192-194`, Remark 3):
  `unknownDim_no_false_positive`, `unknownDim_sweep_guarantee`.
-/

public section

noncomputable section

namespace Papers.arxiv_1711_11220

open Filter MeasureTheory ProbabilityTheory Topology

/-! ### Exactness of RANSAC Subspace Recovery -/

/-- Under general position, a `(d + 1)`-subset of data points is linearly dependent if and only if
all `d + 1` points belong to the inlier set. -/
theorem isTupleLinearlyDependent_iff_subset_inliers {n p d m : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin p)} {L : Submodule ℝ (EuclideanSpace ℝ (Fin p))}
    {inliers : Finset (Fin n)} (h : IsSubspaceRecoverySetting x L inliers d m)
    (hdp : d + 1 ≤ p) {s : Finset (Fin n)} (hs : s.card = d + 1) :
    IsTupleLinearlyDependent x s ↔ s ⊆ inliers := by
  rw [isTupleLinearlyDependent_iff]
  constructor
  · intro hdep
    have hgt : d < (s ∩ inliers).card := by
      by_contra hle
      exact hdep (h.linearIndependent_of_card_inter_le (hs.le.trans hdp) (Nat.not_lt.mp hle))
    have heq : s ∩ inliers = s :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    exact Finset.inter_eq_left.mp heq
  · intro hsub hli
    have hleL : tupleSpan x s ≤ L :=
      (tupleSpan_le_iff x s L).mpr fun i hi ↦ (h.mem_inliers_iff i).mp (hsub hi)
    have hspan_eq : Submodule.span ℝ (Set.range (fun i : s ↦ x i)) = tupleSpan x s := by
      rw [tupleSpan_def]
      congr 1
      ext y
      simp
    have hfr_span : Module.finrank ℝ (tupleSpan x s) = d + 1 := by
      rw [← hspan_eq, finrank_span_eq_card hli, Fintype.card_coe, hs]
    have hfr_le : Module.finrank ℝ (tupleSpan x s) ≤ Module.finrank ℝ L :=
      Submodule.finrank_mono hleL
    rw [hfr_span, h.finrank_eq] at hfr_le
    omega

/-- Any linearly dependent `(d + 1)`-subset of data points spans the underlying `d`-dimensional
subspace `L`. -/
theorem tupleSpan_eq_of_isTupleLinearlyDependent {n p d m : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin p)} {L : Submodule ℝ (EuclideanSpace ℝ (Fin p))}
    {inliers : Finset (Fin n)} (h : IsSubspaceRecoverySetting x L inliers d m)
    (hdp : d + 1 ≤ p) {s : Finset (Fin n)} (hs : s.card = d + 1)
    (hdep : IsTupleLinearlyDependent x s) :
    tupleSpan x s = L := by
  have hsub : s ⊆ inliers := (isTupleLinearlyDependent_iff_subset_inliers h hdp hs).mp hdep
  have hleL : tupleSpan x s ≤ L :=
    (tupleSpan_le_iff x s L).mpr fun i hi ↦ (h.mem_inliers_iff i).mp (hsub hi)
  obtain ⟨t, hts, ht⟩ := Finset.exists_subset_card_eq (s := s) (n := d) (by omega)
  have htd_inter : (t ∩ inliers).card ≤ d :=
    (Finset.card_le_card Finset.inter_subset_left).trans ht.le
  have hli : LinearIndependent ℝ (fun i : t ↦ x i) :=
    h.linearIndependent_of_card_inter_le (by omega) htd_inter
  have hspan_eq : Submodule.span ℝ (Set.range (fun i : t ↦ x i)) = tupleSpan x t := by
    rw [tupleSpan_def]
    congr 1
    ext y
    simp
  have hfr_t : Module.finrank ℝ (tupleSpan x t) = d := by
    rw [← hspan_eq, finrank_span_eq_card hli, Fintype.card_coe, ht]
  have hfr_ge : d ≤ Module.finrank ℝ (tupleSpan x s) := by
    rw [← hfr_t]
    exact Submodule.finrank_mono (tupleSpan_mono x hts)
  have hfr_le : Module.finrank ℝ (tupleSpan x s) ≤ d := by
    rw [← h.finrank_eq]
    exact Submodule.finrank_mono hleL
  exact Submodule.eq_of_le_of_finrank_eq hleL (by rw [h.finrank_eq]; omega)

/-- Combined exactness guarantee: a `(d + 1)`-subset triggers the linear-dependence stopping
condition if and only if all `d + 1` points lie on `L`, in which case its span equals `L` and
has dimension `d`. -/
theorem ransacRecovery_exact {n p d m : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin p)} {L : Submodule ℝ (EuclideanSpace ℝ (Fin p))}
    {inliers : Finset (Fin n)} (h : IsSubspaceRecoverySetting x L inliers d m)
    (hdp : d + 1 ≤ p) {s : Finset (Fin n)} (hs : s.card = d + 1)
    (hdep : IsTupleLinearlyDependent x s) :
    tupleSpan x s = L ∧ Module.finrank ℝ (tupleSpan x s) = d ∧ ∀ i ∈ s, x i ∈ L := by
  have hspan := tupleSpan_eq_of_isTupleLinearlyDependent h hdp hs hdep
  refine ⟨hspan, ?_, ?_⟩
  · rw [hspan, h.finrank_eq]
  · intro i hi
    have hsub := (isTupleLinearlyDependent_iff_subset_inliers h hdp hs).mp hdep
    exact (h.mem_inliers_iff i).mp (hsub hi)

/-! ### Combinatorial Count and Success Probability -/

/-- The `(d + 1)`-subsets satisfying the linear-dependence stopping predicate are precisely the
`(d + 1)`-subsets of `inliers`. -/
theorem filter_isTupleLinearlyDependent_powersetCard {n p d m : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin p)} {L : Submodule ℝ (EuclideanSpace ℝ (Fin p))}
    {inliers : Finset (Fin n)} (h : IsSubspaceRecoverySetting x L inliers d m)
    (hdp : d + 1 ≤ p) [DecidablePred (IsTupleLinearlyDependent x)] :
    (Finset.univ.powersetCard (d + 1)).filter (IsTupleLinearlyDependent x) =
      inliers.powersetCard (d + 1) := by
  ext s
  simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
  constructor
  · rintro ⟨hs, hdep⟩
    exact ⟨(isTupleLinearlyDependent_iff_subset_inliers h hdp hs).mp hdep, hs⟩
  · rintro ⟨hsub, hs⟩
    exact ⟨hs, (isTupleLinearlyDependent_iff_subset_inliers h hdp hs).mpr hsub⟩

/-- Exactly `m.choose (d + 1)` out of all `(d + 1)`-subsets of `Fin n` are linearly dependent. -/
theorem card_filter_isTupleLinearlyDependent_powersetCard {n p d m : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin p)} {L : Submodule ℝ (EuclideanSpace ℝ (Fin p))}
    {inliers : Finset (Fin n)} (h : IsSubspaceRecoverySetting x L inliers d m)
    (hdp : d + 1 ≤ p) [DecidablePred (IsTupleLinearlyDependent x)] :
    ((Finset.univ.powersetCard (d + 1)).filter (IsTupleLinearlyDependent x)).card =
      m.choose (d + 1) := by
  rw [filter_isTupleLinearlyDependent_powersetCard h hdp, Finset.card_powersetCard,
    h.card_inliers]

/-- The fraction of `(d + 1)`-subsets of `Fin n` that are linearly dependent equals
`ransacRecoveryProb n m d`. -/
theorem card_filter_div_card_powersetCard {n p d m : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin p)} {L : Submodule ℝ (EuclideanSpace ℝ (Fin p))}
    {inliers : Finset (Fin n)} (h : IsSubspaceRecoverySetting x L inliers d m)
    (hdp : d + 1 ≤ p) [DecidablePred (IsTupleLinearlyDependent x)] :
    (((Finset.univ.powersetCard (d + 1)).filter (IsTupleLinearlyDependent x)).card : ℝ) /
      (((Finset.univ : Finset (Fin n)).powersetCard (d + 1)).card : ℝ) =
      ransacRecoveryProb n m d := by
  simp [card_filter_isTupleLinearlyDependent_powersetCard h hdp, ransacRecoveryProb_def]

/-- When `d + 1 ≤ m` and `m ≤ n`, the per-draw success probability `ransacRecoveryProb n m d` is
strictly positive. -/
theorem ransacRecoveryProb_pos {n m d : ℕ} (hdm : d + 1 ≤ m) (hmn : m ≤ n) :
    0 < ransacRecoveryProb n m d := by
  rw [ransacRecoveryProb_def]
  exact div_pos (Nat.cast_pos.mpr (Nat.choose_pos hdm))
    (Nat.cast_pos.mpr (Nat.choose_pos (hdm.trans hmn)))

/-- When `m ≤ n`, the per-draw success probability `ransacRecoveryProb n m d` is at most `1`. -/
theorem ransacRecoveryProb_le_one {n m d : ℕ} (hmn : m ≤ n) :
    ransacRecoveryProb n m d ≤ 1 := by
  rw [ransacRecoveryProb_def]
  exact div_le_one_of_le₀ (Nat.cast_le.mpr (Nat.choose_le_choose (d + 1) hmn))
    (Nat.cast_nonneg _)

/-- Package `ransacRecoveryProb n m d` as an element of `unitInterval` whenever `m ≤ n`. -/
def ransacRecoveryProbUnit (n m d : ℕ) (hmn : m ≤ n) : unitInterval :=
  ⟨ransacRecoveryProb n m d,
    by rw [ransacRecoveryProb_def]; exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    ransacRecoveryProb_le_one hmn⟩

/-- Coercion of `ransacRecoveryProbUnit` to `ℝ`. -/
@[simp]
theorem coe_ransacRecoveryProbUnit (n m d : ℕ) (hmn : m ≤ n) :
    ((ransacRecoveryProbUnit n m d hmn : unitInterval) : ℝ) = ransacRecoveryProb n m d := by
  unfold ransacRecoveryProbUnit
  rfl

/-- `ransacRecoveryProbUnit` is nonzero when `d + 1 ≤ m ≤ n`. -/
theorem ransacRecoveryProbUnit_ne_zero {n m d : ℕ} (hdm : d + 1 ≤ m) (hmn : m ≤ n) :
    ransacRecoveryProbUnit n m d hmn ≠ 0 := by
  intro h0
  have hpos := ransacRecoveryProb_pos hdm hmn
  have hval : ((ransacRecoveryProbUnit n m d hmn : unitInterval) : ℝ) = 0 := by
    rw [h0]
    rfl
  rw [coe_ransacRecoveryProbUnit] at hval
  linarith

/-! ### Iteration Expectation under the Positive-Integer Geometric Distribution -/

/-- For any nonzero success probability `θ : unitInterval`, the expected value of the
positive-integer-supported geometric distribution `posGeometricMeasure θ` is `1 / (θ : ℝ)`. -/
theorem integral_posGeometricMeasure (θ : unitInterval) (hθ : θ ≠ 0) :
    ∫ k : ℕ, (k : ℝ) ∂posGeometricMeasure θ = 1 / (θ : ℝ) := by
  rw [posGeometricMeasure_def,
    MeasureTheory.integral_map (Measurable.aemeasurable (measurable_add_const 1))
      AEStronglyMeasurable.of_discrete]
  have hint :
      Integrable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)) (ProbabilityTheory.geometricMeasure θ) := by
    simp only [Nat.cast_add, Nat.cast_one]
    exact TauCeti.Probability.integrable_cast_geometricMeasure.add (integrable_const 1)
  rw [ProbabilityTheory.integral_geometricMeasure' hθ hint]
  have hθ_pos : 0 < (θ : ℝ) := unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hθ)
  have hθ_le : (θ : ℝ) ≤ 1 := θ.2.2
  have hr_norm : ‖1 - (θ : ℝ)‖ < 1 := by
    rw [Real.norm_of_nonneg (sub_nonneg.mpr hθ_le)]
    linarith
  have hterm :
      (fun n : ℕ ↦ ((1 - (θ : ℝ)) ^ n * (θ : ℝ)) • ((n + 1 : ℕ) : ℝ)) =
        fun n : ℕ ↦ (θ : ℝ) * ((n : ℝ) * (1 - (θ : ℝ)) ^ n + (1 - (θ : ℝ)) ^ n) := by
    ext n
    simp only [smul_eq_mul, Nat.cast_add, Nat.cast_one]
    ring
  rw [hterm, tsum_mul_left,
    Summable.tsum_add (hasSum_coe_mul_geometric_of_norm_lt_one hr_norm).summable
      (summable_geometric_of_norm_lt_one hr_norm),
    tsum_coe_mul_geometric_of_norm_lt_one hr_norm,
    tsum_geometric_of_norm_lt_one hr_norm]
  have h1r : 1 - (1 - (θ : ℝ)) = (θ : ℝ) := by ring
  rw [h1r]
  field_simp [hθ_pos.ne']
  ring

/-- Expected number of independent draws until RANSAC discovers an inlier `(d + 1)`-tuple. -/
theorem integral_posGeometricMeasure_ransacRecoveryProb {n m d : ℕ}
    (hdm : d + 1 ≤ m) (hmn : m ≤ n) (θ₁ : unitInterval)
    (hθ₁ : (θ₁ : ℝ) = ransacRecoveryProb n m d) :
    ∫ k : ℕ, (k : ℝ) ∂posGeometricMeasure θ₁ = 1 / ransacRecoveryProb n m d := by
  have hne : θ₁ ≠ 0 := by
    apply unitInterval.coe_ne_zero.mp
    rw [hθ₁]
    exact (ransacRecoveryProb_pos hdm hmn).ne'
  rw [integral_posGeometricMeasure θ₁ hne, hθ₁]

/-! ### Finite Sandwich Bounds and Asymptotic Complexity Scaling -/

private lemma inv_ransacRecoveryProb_eq_prod {n m d : ℕ} (hdm : d + 1 ≤ m) (hmn : m ≤ n) :
    1 / ransacRecoveryProb n m d =
      ∏ i ∈ Finset.range (d + 1), (((n - i : ℕ) : ℝ) / ((m - i : ℕ) : ℝ)) := by
  rw [ransacRecoveryProb_def, one_div_div]
  have _ := hdm.trans hmn
  have hdesc_n : (n.choose (d + 1) : ℝ) * ((d + 1).factorial : ℝ) =
      (n.descFactorial (d + 1) : ℝ) := by
    have hnat : n.choose (d + 1) * (d + 1).factorial = n.descFactorial (d + 1) :=
      (mul_comm _ _).trans (Nat.descFactorial_eq_factorial_mul_choose n (d + 1)).symm
    simpa [Nat.cast_mul] using congrArg (Nat.cast : ℕ → ℝ) hnat
  have hdesc_m : (m.choose (d + 1) : ℝ) * ((d + 1).factorial : ℝ) =
      (m.descFactorial (d + 1) : ℝ) := by
    have hnat : m.choose (d + 1) * (d + 1).factorial = m.descFactorial (d + 1) :=
      (mul_comm _ _).trans (Nat.descFactorial_eq_factorial_mul_choose m (d + 1)).symm
    simpa [Nat.cast_mul] using congrArg (Nat.cast : ℕ → ℝ) hnat
  have hfac_ne : (((d + 1).factorial : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (d + 1))
  have hdiv_desc : (n.choose (d + 1) : ℝ) / (m.choose (d + 1) : ℝ) =
      (n.descFactorial (d + 1) : ℝ) / (m.descFactorial (d + 1) : ℝ) := by
    rw [← hdesc_n, ← hdesc_m, mul_div_mul_right _ _ hfac_ne]
  rw [hdiv_desc, Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range,
    Nat.cast_prod, Nat.cast_prod, Finset.prod_div_distrib]

/-- Lower bound `((n : ℝ) / (m : ℝ)) ^ (d + 1) ≤ 1 / ransacRecoveryProb n m d` whenever
`d + 1 ≤ m ≤ n`. -/
theorem inv_ransacRecoveryProb_ge {n m d : ℕ} (hdm : d + 1 ≤ m) (hmn : m ≤ n) :
    ((n : ℝ) / (m : ℝ)) ^ (d + 1) ≤ 1 / ransacRecoveryProb n m d := by
  rw [inv_ransacRecoveryProb_eq_prod hdm hmn]
  have hpow : ((n : ℝ) / (m : ℝ)) ^ (d + 1) =
      ∏ _i ∈ Finset.range (d + 1), ((n : ℝ) / (m : ℝ)) := by
    rw [Finset.prod_const, Finset.card_range]
  rw [hpow]
  apply Finset.prod_le_prod₀
  · intro _ _
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · intro i hi
    rw [Finset.mem_range] at hi
    have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmi0 : (0 : ℝ) < ((m - i : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_le_div_iff₀ hm0 hmi0, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    have hmn_r : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
    have hi_r : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
    nlinarith

/-- Upper bound `1 / ransacRecoveryProb n m d ≤ (((n - d : ℕ) : ℝ) / ((m - d : ℕ) : ℝ)) ^ (d + 1)`
whenever `d + 1 ≤ m ≤ n`. -/
theorem inv_ransacRecoveryProb_le {n m d : ℕ} (hdm : d + 1 ≤ m) (hmn : m ≤ n) :
    1 / ransacRecoveryProb n m d ≤
      (((n - d : ℕ) : ℝ) / ((m - d : ℕ) : ℝ)) ^ (d + 1) := by
  rw [inv_ransacRecoveryProb_eq_prod hdm hmn]
  have hpow : (((n - d : ℕ) : ℝ) / ((m - d : ℕ) : ℝ)) ^ (d + 1) =
      ∏ _i ∈ Finset.range (d + 1), (((n - d : ℕ) : ℝ) / ((m - d : ℕ) : ℝ)) := by
    rw [Finset.prod_const, Finset.card_range]
  rw [hpow]
  apply Finset.prod_le_prod₀
  · intro _ _
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · intro i hi
    rw [Finset.mem_range] at hi
    have hmi0 : (0 : ℝ) < ((m - i : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmd0 : (0 : ℝ) < ((m - d : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_le_div_iff₀ hmi0 hmd0]
    have hni : ((n - i : ℕ) : ℝ) = ((n - d : ℕ) : ℝ) + ((d - i : ℕ) : ℝ) := by
      exact_mod_cast (by omega : n - i = (n - d) + (d - i))
    have hmi : ((m - i : ℕ) : ℝ) = ((m - d : ℕ) : ℝ) + ((d - i : ℕ) : ℝ) := by
      exact_mod_cast (by omega : m - i = (m - d) + (d - i))
    rw [hni, hmi]
    have hdiff_le : ((m - d : ℕ) : ℝ) ≤ ((n - d : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
    have hdi_nonneg : (0 : ℝ) ≤ ((d - i : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith

/-- Asymptotic equivalence `1 / ransacRecoveryProb (n k) (m k) d ~ ((n k) / (m k)) ^ (d + 1)`
for fixed `d` as `m k → ∞` with `m k ≤ n k`. -/
theorem tendsto_inv_ransacRecoveryProb_div_pow {n m : ℕ → ℕ} (d : ℕ)
    (hm : Tendsto m atTop atTop) (hmn : ∀ᶠ k in atTop, m k ≤ n k) :
    Tendsto
      (fun k ↦ (1 / ransacRecoveryProb (n k) (m k) d) / (((n k : ℝ) / (m k : ℝ)) ^ (d + 1)))
      atTop (𝓝 1) := by
  have hn : Tendsto n atTop atTop := tendsto_atTop_mono' atTop hmn hm
  have hm_real : Tendsto (fun k ↦ (m k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hm
  have hn_real : Tendsto (fun k ↦ (n k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hn
  have hdm : ∀ᶠ k in atTop, d + 1 ≤ m k := hm.eventually_ge_atTop (d + 1)
  have hlow : ∀ᶠ k in atTop,
      (1 : ℝ) ≤ (1 / ransacRecoveryProb (n k) (m k) d) / (((n k : ℝ) / (m k : ℝ)) ^ (d + 1)) := by
    filter_upwards [hdm, hmn] with k hdm_k hmn_k
    have hpow_pos : (0 : ℝ) < ((n k : ℝ) / (m k : ℝ)) ^ (d + 1) :=
      pow_pos (div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))) _
    exact (one_le_div hpow_pos).mpr (inv_ransacRecoveryProb_ge hdm_k hmn_k)
  have hhigh : ∀ᶠ k in atTop,
      (1 / ransacRecoveryProb (n k) (m k) d) / (((n k : ℝ) / (m k : ℝ)) ^ (d + 1)) ≤
        ((1 - (d : ℝ) / (n k : ℝ)) / (1 - (d : ℝ) / (m k : ℝ))) ^ (d + 1) := by
    filter_upwards [hdm, hmn] with k hdm_k hmn_k
    have hm0 : (0 : ℝ) < (m k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn0 : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmd0 : (0 : ℝ) < ((m k - d : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hpow_pos : (0 : ℝ) < ((n k : ℝ) / (m k : ℝ)) ^ (d + 1) :=
      pow_pos (div_pos hn0 hm0) _
    refine (div_le_iff₀ hpow_pos).mpr ?_
    refine (inv_ransacRecoveryProb_le hdm_k hmn_k).trans_eq ?_
    rw [← mul_pow]
    congr 1
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    field_simp [hm0.ne', hn0.ne', hmd0.ne']
  have hlim_d_n : Tendsto (fun k ↦ (d : ℝ) / (n k : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hn_real
  have hlim_d_m : Tendsto (fun k ↦ (d : ℝ) / (m k : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hm_real
  have hlim_num : Tendsto (fun k ↦ 1 - (d : ℝ) / (n k : ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hlim_d_n
  have hlim_den : Tendsto (fun k ↦ 1 - (d : ℝ) / (m k : ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hlim_d_m
  have hlim_upper :
      Tendsto (fun k ↦ ((1 - (d : ℝ) / (n k : ℝ)) / (1 - (d : ℝ) / (m k : ℝ))) ^ (d + 1))
        atTop (𝓝 1) := by
    simpa using (hlim_num.div hlim_den one_ne_zero).pow (d + 1)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_upper hlow hhigh

/-- Asymptotic scaling `1 / ransacRecoveryProb (n k) (m k) (d k) ~ ((n k) / (m k)) ^ (d k + 1)`
when `((d k + 1) ^ 2) / (m k) → 0` with `d k + 1 ≤ m k ≤ n k`. -/
theorem tendsto_inv_ransacRecoveryProb_div_pow_of_sq_div_tendsto {n m d : ℕ → ℕ}
    (hdm : ∀ᶠ k in atTop, d k + 1 ≤ m k) (hmn : ∀ᶠ k in atTop, m k ≤ n k)
    (hsq : Tendsto (fun k ↦ ((d k + 1 : ℝ) ^ 2) / (m k : ℝ)) atTop (𝓝 0)) :
    Tendsto
      (fun k ↦ (1 / ransacRecoveryProb (n k) (m k) (d k)) /
        (((n k : ℝ) / (m k : ℝ)) ^ (d k + 1)))
      atTop (𝓝 1) := by
  have hlow : ∀ᶠ k in atTop,
      (1 : ℝ) ≤ (1 / ransacRecoveryProb (n k) (m k) (d k)) /
        (((n k : ℝ) / (m k : ℝ)) ^ (d k + 1)) := by
    filter_upwards [hdm, hmn] with k hdm_k hmn_k
    have hpow_pos : (0 : ℝ) < ((n k : ℝ) / (m k : ℝ)) ^ (d k + 1) :=
      pow_pos (div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))) _
    exact (one_le_div hpow_pos).mpr (inv_ransacRecoveryProb_ge hdm_k hmn_k)
  have hsmall : ∀ᶠ k in atTop, ((d k + 1 : ℝ) ^ 2) / (m k : ℝ) < 1 / 2 :=
    hsq.eventually (gt_mem_nhds (by norm_num))
  have hhigh : ∀ᶠ k in atTop,
      (1 / ransacRecoveryProb (n k) (m k) (d k)) /
        (((n k : ℝ) / (m k : ℝ)) ^ (d k + 1)) ≤
        Real.exp (2 * (((d k + 1 : ℝ) ^ 2) / (m k : ℝ))) := by
    filter_upwards [hdm, hmn, hsmall] with k hdm_k hmn_k hsmall_k
    have hm0 : (0 : ℝ) < (m k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn0 : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmd0 : (0 : ℝ) < ((m k - d k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hpow_pos : (0 : ℝ) < ((n k : ℝ) / (m k : ℝ)) ^ (d k + 1) :=
      pow_pos (div_pos hn0 hm0) _
    have hstep1 :
        (1 / ransacRecoveryProb (n k) (m k) (d k)) / (((n k : ℝ) / (m k : ℝ)) ^ (d k + 1)) ≤
          ((((n k - d k : ℕ) : ℝ) * (m k : ℝ)) / ((n k : ℝ) * ((m k - d k : ℕ) : ℝ))) ^
            (d k + 1) := by
      refine (div_le_iff₀ hpow_pos).mpr ?_
      refine (inv_ransacRecoveryProb_le hdm_k hmn_k).trans_eq ?_
      rw [← mul_pow]
      congr 1
      field_simp [hm0.ne', hn0.ne', hmd0.ne']
    have hd_nonneg : (0 : ℝ) ≤ (d k : ℝ) := Nat.cast_nonneg _
    have hmn_r : (m k : ℝ) ≤ (n k : ℝ) := Nat.cast_le.mpr hmn_k
    have hratio_le :
        (((n k - d k : ℕ) : ℝ) * (m k : ℝ)) / ((n k : ℝ) * ((m k - d k : ℕ) : ℝ)) ≤
          1 + (d k : ℝ) / ((m k - d k : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      have hmd_sub : (0 : ℝ) < (m k : ℝ) - (d k : ℝ) := by
        rw [← Nat.cast_sub (by omega)]
        exact hmd0
      rw [div_le_iff₀ (mul_pos hn0 hmd_sub)]
      field_simp [hmd_sub.ne']
      nlinarith
    have hexp_base :
        1 + (d k : ℝ) / ((m k - d k : ℕ) : ℝ) ≤
          Real.exp ((d k : ℝ) / ((m k - d k : ℕ) : ℝ)) :=
      (Real.add_one_le_exp _).trans_eq' (add_comm _ 1)
    have hpow_exp :
        ((((n k - d k : ℕ) : ℝ) * (m k : ℝ)) / ((n k : ℝ) * ((m k - d k : ℕ) : ℝ))) ^
          (d k + 1) ≤
          Real.exp (((d k + 1 : ℕ) : ℝ) * ((d k : ℝ) / ((m k - d k : ℕ) : ℝ))) := by
      have hnonneg :
          (0 : ℝ) ≤
            (((n k - d k : ℕ) : ℝ) * (m k : ℝ)) / ((n k : ℝ) * ((m k - d k : ℕ) : ℝ)) :=
        div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      calc
        ((((n k - d k : ℕ) : ℝ) * (m k : ℝ)) / ((n k : ℝ) * ((m k - d k : ℕ) : ℝ))) ^
            (d k + 1) ≤
            (Real.exp ((d k : ℝ) / ((m k - d k : ℕ) : ℝ))) ^ (d k + 1) :=
          pow_le_pow_left₀ hnonneg (hratio_le.trans hexp_base) _
        _ = Real.exp (((d k + 1 : ℕ) : ℝ) * ((d k : ℝ) / ((m k - d k : ℕ) : ℝ))) := by
          rw [← Real.exp_nat_mul]
    have hd_lt_half_m : (d k : ℝ) ≤ (m k : ℝ) / 2 := by
      have hd_le_sq : (d k : ℝ) ≤ (d k + 1 : ℝ) ^ 2 := by nlinarith
      have hdiv_lt : (d k : ℝ) / (m k : ℝ) ≤ 1 / 2 :=
        (div_le_div_of_nonneg_right hd_le_sq hm0.le).trans hsmall_k.le
      linarith [(div_le_iff₀ hm0).mp hdiv_lt]
    have hmd_ge : (m k : ℝ) / 2 ≤ ((m k - d k : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]
      linarith
    have hexp_bound :
        ((d k + 1 : ℕ) : ℝ) * ((d k : ℝ) / ((m k - d k : ℕ) : ℝ)) ≤
          2 * (((d k + 1 : ℝ) ^ 2) / (m k : ℝ)) := by
      have hd1_le : ((d k + 1 : ℕ) : ℝ) * (d k : ℝ) ≤ (d k + 1 : ℝ) ^ 2 := by
        push_cast
        nlinarith
      have hfrac_le :
          ((d k + 1 : ℕ) : ℝ) * (d k : ℝ) / ((m k - d k : ℕ) : ℝ) ≤
            (d k + 1 : ℝ) ^ 2 / ((m k : ℝ) / 2) :=
        div_le_div₀ (by positivity) hd1_le (half_pos hm0) hmd_ge
      calc
        ((d k + 1 : ℕ) : ℝ) * ((d k : ℝ) / ((m k - d k : ℕ) : ℝ)) =
            ((d k + 1 : ℕ) : ℝ) * (d k : ℝ) / ((m k - d k : ℕ) : ℝ) := by ring
        _ ≤ (d k + 1 : ℝ) ^ 2 / ((m k : ℝ) / 2) := hfrac_le
        _ = 2 * (((d k + 1 : ℝ) ^ 2) / (m k : ℝ)) := by ring
    exact hstep1.trans (hpow_exp.trans (Real.exp_le_exp.mpr hexp_bound))
  have h2 : Tendsto (fun k ↦ 2 * (((d k + 1 : ℝ) ^ 2) / (m k : ℝ))) atTop (𝓝 0) := by
    simpa using hsq.const_mul 2
  have hlim_exp :
      Tendsto (fun k ↦ Real.exp (2 * (((d k + 1 : ℝ) ^ 2) / (m k : ℝ)))) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_exp hlow hhigh

/-! ### Sampling Without Replacement -/

/-- Worst-case pigeonhole bound without replacement: any sequence of
`n.choose (d + 1) - m.choose (d + 1) + 1` distinct `(d + 1)`-subsets of `Fin n` contains at least
one linearly dependent `(d + 1)`-subset. -/
theorem withoutReplacement_worstCase_draws {n p d m k : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin p)} {L : Submodule ℝ (EuclideanSpace ℝ (Fin p))}
    {inliers : Finset (Fin n)} (h : IsSubspaceRecoverySetting x L inliers d m)
    (hdp : d + 1 ≤ p) (hmn : m ≤ n)
    {seq : Fin k → Finset (Fin n)} (hinj : Function.Injective seq)
    (hcard : ∀ i, (seq i).card = d + 1)
    (hk : n.choose (d + 1) - m.choose (d + 1) + 1 ≤ k) :
    ∃ i : Fin k, IsTupleLinearlyDependent x (seq i) := by
  classical
  by_contra hnone
  push Not at hnone
  let U : Finset (Finset (Fin n)) := Finset.univ.powersetCard (d + 1)
  let G : Finset (Finset (Fin n)) := U.filter (IsTupleLinearlyDependent x)
  have hGU : G ⊆ U := Finset.filter_subset _ _
  have hU_card : U.card = n.choose (d + 1) := by
    simp [U]
  have hG_card : G.card = m.choose (d + 1) :=
    card_filter_isTupleLinearlyDependent_powersetCard h hdp
  have himg_sub : Finset.univ.image seq ⊆ U \ G := by
    intro s hs
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hs
    rw [Finset.mem_sdiff, Finset.mem_filter]
    refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard i⟩, ?_⟩
    exact fun ⟨_, hdep⟩ ↦ hnone i hdep
  have himg_card : (Finset.univ.image seq).card = k := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hle : k ≤ (U \ G).card := by
    rw [← himg_card]
    exact Finset.card_le_card himg_sub
  rw [Finset.card_sdiff_of_subset hGU, hU_card, hG_card] at hle
  have _ := Nat.choose_le_choose (d + 1) hmn
  omega

/-- Sharpness of the worst-case bound without replacement: when `d + 1 ≤ m`, there exists an
injective sequence of `n.choose (d + 1) - m.choose (d + 1) + 1` distinct `(d + 1)`-subsets whose
only linearly dependent member is the very last draw. -/
theorem withoutReplacement_worstCase_sharp {n p d m : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin p)} {L : Submodule ℝ (EuclideanSpace ℝ (Fin p))}
    {inliers : Finset (Fin n)} (h : IsSubspaceRecoverySetting x L inliers d m)
    (hdp : d + 1 ≤ p) (hdm : d + 1 ≤ m) :
    ∃ seq : Fin (n.choose (d + 1) - m.choose (d + 1) + 1) → Finset (Fin n),
      Function.Injective seq ∧
      (∀ i, (seq i).card = d + 1) ∧
      (∀ i, IsTupleLinearlyDependent x (seq i) ↔
        i.val = n.choose (d + 1) - m.choose (d + 1)) := by
  classical
  let U : Finset (Finset (Fin n)) := Finset.univ.powersetCard (d + 1)
  let G : Finset (Finset (Fin n)) := U.filter (IsTupleLinearlyDependent x)
  have hU_card : U.card = n.choose (d + 1) := by simp [U]
  have hG_card : G.card = m.choose (d + 1) :=
    card_filter_isTupleLinearlyDependent_powersetCard h hdp
  have hdiff_card : (U \ G).card = n.choose (d + 1) - m.choose (d + 1) := by
    rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hU_card, hG_card]
  obtain ⟨g₀, hg₀⟩ : G.Nonempty :=
    Finset.card_pos.mp (by rw [hG_card]; exact Nat.choose_pos hdm)
  let e := (U \ G).equivFin.symm
  let K := n.choose (d + 1) - m.choose (d + 1)
  let seq : Fin (K + 1) → Finset (Fin n) := fun i ↦
    if hi : i.val < (U \ G).card then (e ⟨i.val, hi⟩).1 else g₀
  refine ⟨seq, ?_, ?_, ?_⟩
  · intro i j hij
    dsimp [seq] at hij
    split_ifs at hij with hi hj hj
    · exact Fin.ext (congrArg (Fin.val : Fin (U \ G).card → ℕ) (e.injective (Subtype.ext hij)))
    · exact False.elim ((Finset.mem_sdiff.mp (hij ▸ (e ⟨i.val, hi⟩).2)).2 hg₀)
    · exact False.elim ((Finset.mem_sdiff.mp (hij.symm ▸ (e ⟨j.val, hj⟩).2)).2 hg₀)
    · exact Fin.ext (by have := Nat.le_of_lt_succ i.isLt; have := Nat.le_of_lt_succ j.isLt; omega)
  · intro i
    dsimp [seq]
    split_ifs with hi
    · exact (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp (e ⟨i.val, hi⟩).2).1).2
    · exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hg₀).1).2
  · intro i
    dsimp [seq]
    split_ifs with hi
    · exact ⟨fun hd ↦ False.elim ((Finset.mem_sdiff.mp (e ⟨i.val, hi⟩).2).2
        (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (e ⟨i.val, hi⟩).2).1, hd⟩)),
        fun heq ↦ by omega⟩
    · exact ⟨fun _ ↦ by have := Nat.le_of_lt_succ i.isLt; omega,
        fun _ ↦ (Finset.mem_filter.mp hg₀).2⟩

/-- For sampling without replacement from a finite population of size `N` with `M` good items
(`1 ≤ M ≤ N`), the expected number of total draws until the first success (i.e., `1` plus the
failure count under `negativeHypergeometricMeasure N M 1`) equals `(N + 1) / (M + 1)`. -/
theorem integral_succ_negativeHypergeometricMeasure_eq {N M : ℕ} (hM1 : 1 ≤ M) (hMN : M ≤ N) :
    ∫ k : ℕ, ((k + 1 : ℕ) : ℝ) ∂TauCeti.Probability.negativeHypergeometricMeasure N M 1 =
      ((N + 1 : ℝ) / (M + 1 : ℝ)) := by
  have : IsProbabilityMeasure (TauCeti.Probability.negativeHypergeometricMeasure N M 1) :=
    TauCeti.Probability.isProbabilityMeasure_negativeHypergeometricMeasure hM1 hMN
  have hcast : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := fun k ↦ by push_cast; rfl
  simp_rw [hcast]
  have hint_id : Integrable (fun k : ℕ ↦ (k : ℝ))
      (TauCeti.Probability.negativeHypergeometricMeasure N M 1) :=
    TauCeti.Probability.integrable_negativeHypergeometricMeasure _ N M 1
  rw [integral_add hint_id (integrable_const 1), integral_const, probReal_univ,
    one_smul]
  have hmap : ∫ k : ℕ, (k : ℝ) ∂TauCeti.Probability.negativeHypergeometricMeasure N M 1 =
      ∫ x : ℝ, x
        ∂(TauCeti.Probability.negativeHypergeometricMeasure N M 1).map (Nat.cast : ℕ → ℝ) := by
    change ∫ k : ℕ, id (k : ℝ) ∂TauCeti.Probability.negativeHypergeometricMeasure N M 1 =
      ∫ x : ℝ, id x
        ∂(TauCeti.Probability.negativeHypergeometricMeasure N M 1).map (Nat.cast : ℕ → ℝ)
    rw [integral_map (measurable_from_top.aemeasurable) measurable_id.aestronglyMeasurable]
  rw [hmap, TauCeti.Probability.integral_id_map_cast_negativeHypergeometricMeasure hM1 hMN]
  have hM1_pos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  rw [Nat.cast_one, one_mul]
  field_simp [hM1_pos.ne']
  ring

/-- The negative hypergeometric expected number of draws `(N + 1) / (M + 1)` without replacement
is bounded above by the with-replacement expectation `N / M = 1 / ransacRecoveryProb n m d`. -/
theorem negHypergeometric_mean_le_inv_ransacRecoveryProb {n m d : ℕ}
    (hdm : d + 1 ≤ m) (hmn : m ≤ n) :
    ((n.choose (d + 1) + 1 : ℝ) / (m.choose (d + 1) + 1 : ℝ)) ≤
      1 / ransacRecoveryProb n m d := by
  rw [ransacRecoveryProb_def, one_div_div]
  have hM_pos : (0 : ℝ) < (m.choose (d + 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hdm)
  have hM1_pos : (0 : ℝ) < (m.choose (d + 1) : ℝ) + 1 := by linarith
  have hMN : (m.choose (d + 1) : ℝ) ≤ (n.choose (d + 1) : ℝ) :=
    Nat.cast_le.mpr (Nat.choose_le_choose (d + 1) hmn)
  rw [div_le_div_iff₀ hM1_pos hM_pos]
  nlinarith

/-- Combining `integral_succ_negativeHypergeometricMeasure_eq` and
`negHypergeometric_mean_le_inv_ransacRecoveryProb`: the expected number of draws without
replacement under `negativeHypergeometricMeasure` is at most the with-replacement expectation
`1 / ransacRecoveryProb n m d`. -/
theorem integral_succ_negativeHypergeometricMeasure_le {n m d : ℕ}
    (hdm : d + 1 ≤ m) (hmn : m ≤ n) :
    ∫ k : ℕ, ((k + 1 : ℕ) : ℝ)
        ∂TauCeti.Probability.negativeHypergeometricMeasure (n.choose (d + 1)) (m.choose (d + 1)) 1 ≤
      1 / ransacRecoveryProb n m d := by
  rw [integral_succ_negativeHypergeometricMeasure_eq (Nat.choose_pos hdm)
    (Nat.choose_le_choose (d + 1) hmn)]
  exact negHypergeometric_mean_le_inv_ransacRecoveryProb hdm hmn

/-! ### Sweeping Candidate Dimensions When `d` Is Unknown -/

/-- When the true subspace dimension `d` is unknown, no candidate dimension `d' < d` can trigger
a false positive on any `(d' + 1)`-subset of data points. -/
theorem unknownDim_no_false_positive {n p d m d' : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin p)} {L : Submodule ℝ (EuclideanSpace ℝ (Fin p))}
    {inliers : Finset (Fin n)} (h : IsSubspaceRecoverySetting x L inliers d m)
    (hdp : d + 1 ≤ p) (hd' : d' < d) {s : Finset (Fin n)} (hs : s.card = d' + 1) :
    ¬ IsTupleLinearlyDependent x s := by
  rw [isTupleLinearlyDependent_iff, not_not]
  have hsp : s.card ≤ p := by omega
  have hsd : (s ∩ inliers).card ≤ d :=
    (Finset.card_le_card Finset.inter_subset_left).trans (by omega)
  exact h.linearIndependent_of_card_inter_le hsp hsd

/-- Sweeping candidate dimensions `d' = 1, ..., p - 1` produces zero false positives for all
`d' < d`, reaches `d' = d` within the sweep range when `1 ≤ d` and `d + 1 ≤ p`, and succeeds at
`d' = d` with positive per-draw probability `ransacRecoveryProb n m d > 0` and exact recovery of
`L`. -/
theorem unknownDim_sweep_guarantee {n p d m : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin p)} {L : Submodule ℝ (EuclideanSpace ℝ (Fin p))}
    {inliers : Finset (Fin n)} (h : IsSubspaceRecoverySetting x L inliers d m)
    (hd1 : 1 ≤ d) (hdp : d + 1 ≤ p) (hdm : d + 1 ≤ m) (hmn : m ≤ n) :
    (∀ d' ∈ Finset.Ico 1 d, ∀ s : Finset (Fin n), s.card = d' + 1 →
      ¬ IsTupleLinearlyDependent x s) ∧
    d ∈ Finset.Ico 1 p ∧
    0 < ransacRecoveryProb n m d ∧
    ∀ s : Finset (Fin n), s.card = d + 1 → IsTupleLinearlyDependent x s → tupleSpan x s = L := by
  refine ⟨?_, Finset.mem_Ico.mpr ⟨hd1, by omega⟩, ransacRecoveryProb_pos hdm hmn, ?_⟩
  · intro d' hd' s hs
    exact unknownDim_no_false_positive h hdp (Finset.mem_Ico.mp hd').2 hs
  · intro s hs hdep
    exact tupleSpan_eq_of_isTupleLinearlyDependent h hdp hs hdep

end Papers.arxiv_1711_11220
