module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Walther, Wejdene Mansour, Johann
   Maximilian Zollner, Martin Werner, "Extending the Applicability of Bloom Filters by Relaxing
   their Parameter Constraints", arXiv:2502.02193, https://arxiv.org/abs/2502.02193, DOI:
   https://doi.org/10.1007/978-3-032-05727-3_2. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_02193.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rational Bloom Filters (`arXiv:2502.02193`, Section 3 & Section 5 Analysis)

Formalization of Section 3 (*Rational Bloom Filter*) of
*"Extending the Applicability of Bloom Filters by Relaxing their Parameter Constraints"*
(`arXiv:2502.02193`), together with an exact analysis of the operational RBF false positive rate
and Section 5's empirical finding.

## Main results

* `rbf_no_false_negatives`, `rbf_no_false_negatives_list`, `alg1_no_false_negatives`:
  Lemma 1 (`lemma:rational_no_fn`) — the Rational Bloom Filter has no false negatives.
* `bf_insertSet_le_rbf_insertSet`: monotonicity comparing RBF bit-arrays to the underlying
  `⌊k⌋₊`-hash standard Bloom filter (proof of Lemma 1).
* `alg1_activation_prob_bounds`, `alg1_activation_prob_eq`: exact uniform activation probability
  analysis for Algorithm 1 (`alg:rationalbloom`).
* `rbf_fpRateExp_le_bf_fpRateExp` (with strict cases `rbf_fpRateExp_lt_bf_case_gt`,
  `rbf_fpRateExp_lt_bf_case_lt`, and equality `rbf_fpRateExp_eq_bf_case_eq`):
  Theorem 1 under the continuous exponential formula `fpRateExp(m, n, k) = (1 - exp(-kn/m))^k`.
* `rbf_fpRateExact_le_bf_fpRateExact` and `fpRateExact_optimalK_gt_one_counterexample`:
  sharp repair (`optimalKExact`) and counterexample (`m = 2, n = 1, k = 1`) for the exact-base
  formula `fpRateExact` invoked in Theorem 1 Case b.
* `rbfActualFpRate_gt_pow`, `rbfActualFpRateExp_10_5_gt_bf_one`,
  `rbfActualFpRateExp_10_5_gt_bf_two`, `rbfActualFpRateExp_131072_60000_gt_bf_one`,
  `rbfActualFpRateExp_131072_60000_gt_bf_two`, `rbfTwoOneFpProb_gt_bf_one`, and
  `alg1TwoOneHalfFpProb_gt_bf_one`: operational RBF Jensen gap and exact finite-space &
  exponential-fill refutations of Theorem 1 for the probabilistically activated RBF of
  Definitions 1–2 and Algorithm 1, explaining the Section 5 local minima at integer `k`.
-/

public section

namespace Papers.arxiv_2502_02193

/-! ### Lemma 1 (`lemma:rational_no_fn`): No false negatives in the Rational Bloom Filter -/

section NoFalseNegatives

variable {α : Type*} {m : ℕ} {k : ℝ}

/-- Inserting an element into an RBF only flips bits from `false` to `true`. -/
theorem rbf_insert_mono (rbf : RationalBloomFilter α m k) (bits : Fin m → Bool) (x : α) :
    BitArrayLe bits (rbf.insert bits x) := by
  rw [bitArrayLe_iff]
  intro i hi
  rw [RationalBloomFilter.insert_apply_eq_true_iff]
  exact Or.inl hi

/-- Every bit set by inserting `x` into the underlying `⌊k⌋₊`-hash Bloom filter is also set by
inserting `x` into the RBF (proof of Lemma 1). -/
theorem bf_insert_le_rbf_insert (rbf : RationalBloomFilter α m k) (bits : Fin m → Bool) (x : α) :
    BitArrayLe (rbf.toBaseFilter.insert bits x) (rbf.insert bits x) := by
  rw [bitArrayLe_iff]
  intro i hi
  rw [BloomFilter.insert_apply_eq_true_iff, RationalBloomFilter.toBaseFilter_hashes] at hi
  rw [RationalBloomFilter.insert_apply_eq_true_iff]
  rcases hi with hbits | ⟨j, hj⟩
  · exact Or.inl hbits
  · exact Or.inr (Or.inl ⟨j, hj⟩)

/-- Every bit set by inserting a set `S` into the underlying `⌊k⌋₊`-hash Bloom filter is also
set by inserting `S` into the RBF (proof of Lemma 1). -/
theorem bf_insertSet_le_rbf_insertSet (rbf : RationalBloomFilter α m k) (S : Finset α) :
    BitArrayLe (rbf.toBaseFilter.insertSet S) (rbf.insertSet S) := by
  rw [bitArrayLe_iff]
  intro i hi
  rw [BloomFilter.insertSet_eq_true_iff, RationalBloomFilter.toBaseFilter_hashes] at hi
  rw [RationalBloomFilter.insertSet_eq_true_iff]
  rcases hi with ⟨x, hx, j, hj⟩
  exact ⟨x, hx, Or.inl ⟨j, hj⟩⟩

/-- Every bit set by inserting a list `xs` into the underlying `⌊k⌋₊`-hash Bloom filter is also
set by inserting `xs` into the RBF (proof of Lemma 1). -/
theorem bf_insertList_le_rbf_insertList (rbf : RationalBloomFilter α m k) (xs : List α) :
    BitArrayLe (rbf.toBaseFilter.insertList xs) (rbf.insertList xs) := by
  rw [bitArrayLe_iff]
  intro i hi
  rw [BloomFilter.insertList_eq_true_iff, RationalBloomFilter.toBaseFilter_hashes] at hi
  rw [RationalBloomFilter.insertList_eq_true_iff]
  rcases hi with ⟨x, hx, j, hj⟩
  exact ⟨x, hx, Or.inl ⟨j, hj⟩⟩

/-- Lemma 1 (`lemma:rational_no_fn`): the Rational Bloom Filter has no false negatives on any
inserted finite set `S`. -/
theorem rbf_no_false_negatives (rbf : RationalBloomFilter α m k) (S : Finset α)
    {x : α} (hx : x ∈ S) :
    rbf.query (rbf.insertSet S) x = true := by
  rw [RationalBloomFilter.query_eq_true_iff]
  refine ⟨?_, ?_⟩
  · intro j
    rw [RationalBloomFilter.insertSet_eq_true_iff]
    exact ⟨x, hx, Or.inl ⟨j, rfl⟩⟩
  · intro hact
    rw [RationalBloomFilter.insertSet_eq_true_iff]
    exact ⟨x, hx, Or.inr ⟨hact, rfl⟩⟩

/-- Lemma 1 (`lemma:rational_no_fn`), sequential list version: any element inserted via
`insertList` is reported as present by `query`. -/
theorem rbf_no_false_negatives_list (rbf : RationalBloomFilter α m k) (xs : List α)
    {x : α} (hx : x ∈ xs) :
    rbf.query (rbf.insertList xs) x = true := by
  rw [RationalBloomFilter.query_eq_true_iff]
  refine ⟨?_, ?_⟩
  · intro j
    rw [RationalBloomFilter.insertList_eq_true_iff]
    exact ⟨x, hx, Or.inl ⟨j, rfl⟩⟩
  · intro hact
    rw [RationalBloomFilter.insertList_eq_true_iff]
    exact ⟨x, hx, Or.inr ⟨hact, rfl⟩⟩

/-- Lemma 1 specialized to Algorithm 1 (`alg:rationalbloom`) with an arbitrary threshold hash. -/
theorem alg1_no_false_negatives (hk : 0 < k) (baseHashes : Fin ⌊k⌋₊ → α → Fin m)
    (extraHashFn decisionHash : α → Fin m) (S : Finset α) {x : α} (hx : x ∈ S) :
    let rbf := RationalBloomFilter.ofThreshold hk baseHashes extraHashFn decisionHash
    rbf.query (rbf.insertSet S) x = true :=
  rbf_no_false_negatives _ S hx

/-- Lemma 1 specialized to Algorithm 1 Line 6 (`H_r = H_{⌊k⌋}`) when `1 ≤ k`. -/
theorem alg1_reusedHash_no_false_negatives (hk : 1 ≤ k) (baseHashes : Fin ⌊k⌋₊ → α → Fin m)
    (extraHashFn : α → Fin m) (S : Finset α) {x : α} (hx : x ∈ S) :
    let rbf := RationalBloomFilter.ofReusedHash hk baseHashes extraHashFn
    rbf.query (rbf.insertSet S) x = true :=
  rbf_no_false_negatives _ S hx

end NoFalseNegatives

/-! ### Algorithm 1 uniform threshold activation probability bounds -/

/-- Exact count of slots `r : Fin m` satisfying the Algorithm 1 activation condition
`r < p * m` for `p < 1`: there are exactly `⌈p * m⌉₊` such slots. -/
theorem alg1_activation_card {m : ℕ} (hm : 0 < m) {p : ℝ} (hp1 : p < 1) :
    (Finset.univ.filter (fun r : Fin m ↦ (r : ℝ) < p * (m : ℝ))).card = ⌈p * (m : ℝ)⌉₊ := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hceil_le : ⌈p * (m : ℝ)⌉₊ ≤ m :=
    Nat.ceil_le.mpr (by nlinarith)
  have hfilt :
      Finset.univ.filter (fun r : Fin m ↦ (r : ℝ) < p * (m : ℝ)) =
        Finset.univ.filter (fun r : Fin m ↦ r.val < ⌈p * (m : ℝ)⌉₊) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Nat.lt_ceil.symm
  rw [hfilt]
  have hcard :
      (Finset.univ.filter (fun r : Fin m ↦ r.val < ⌈p * (m : ℝ)⌉₊)).card =
        (Finset.range ⌈p * (m : ℝ)⌉₊).card := by
    refine Finset.card_bij (fun r _ ↦ r.val) ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      exact Finset.mem_range.mpr hr
    · intro r₁ _ r₂ _ h
      exact Fin.ext h
    · intro n hn
      rw [Finset.mem_range] at hn
      exact ⟨⟨n, lt_of_lt_of_le hn hceil_le⟩, by simp [hn], rfl⟩
  rw [hcard, Finset.card_range]

/-- Under a uniform hash `H_r : α → Fin m`, the Algorithm 1 activation fraction lies in
`[p, p + 1 / m)`. -/
theorem alg1_activation_prob_bounds {m : ℕ} (hm : 0 < m) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    let frac := ((Finset.univ.filter (fun r : Fin m ↦ (r : ℝ) < p * (m : ℝ))).card : ℝ) / m
    p ≤ frac ∧ frac < p + 1 / (m : ℝ) := by
  intro frac
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hcard : frac = (⌈p * (m : ℝ)⌉₊ : ℝ) / (m : ℝ) := by
    simp only [frac, alg1_activation_card hm hp1]
  rw [hcard]
  have hpm_nonneg : 0 ≤ p * (m : ℝ) := by positivity
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ hmR]
    exact Nat.le_ceil (p * (m : ℝ))
  · rw [div_lt_iff₀ hmR]
    have hlt : (⌈p * (m : ℝ)⌉₊ : ℝ) < p * (m : ℝ) + 1 := Nat.ceil_lt_add_one hpm_nonneg
    have hmul : (p + 1 / (m : ℝ)) * (m : ℝ) = p * (m : ℝ) + 1 := by
      field_simp [hmR.ne']
    linarith

/-- When `p * m` is an exact natural number `t < m`, Algorithm 1 achieves activation probability
exactly equal to `p`. -/
theorem alg1_activation_prob_eq {m t : ℕ} (hm : 0 < m) (ht : t < m) {p : ℝ}
    (hpm : p * (m : ℝ) = (t : ℝ)) :
    ((Finset.univ.filter (fun r : Fin m ↦ (r : ℝ) < p * (m : ℝ))).card : ℝ) / (m : ℝ) = p := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hp1 : p < 1 := by
    have : p * (m : ℝ) < 1 * (m : ℝ) := by
      rw [hpm, one_mul]
      exact Nat.cast_lt.mpr ht
    exact lt_of_mul_lt_mul_right this hmR.le
  rw [alg1_activation_card hm hp1, hpm, Nat.ceil_natCast, ← hpm]
  field_simp [hmR.ne']

/-! ### Calculus minimization of `k ↦ (1 - exp(-a * k)) ^ k` (Equation (2) & Theorem 1) -/

section ContinuousMinimization

private noncomputable def entropyDiff (x : ℝ) : ℝ :=
  (1 - x) * Real.log (1 - x) - x * Real.log x

private theorem entropyDiff_symm (x : ℝ) : entropyDiff (1 - x) = -entropyDiff x := by
  unfold entropyDiff
  ring_nf

private theorem entropyDiff_zero : entropyDiff 0 = 0 := by
  simp [entropyDiff]

private theorem entropyDiff_half : entropyDiff (1 / 2) = 0 := by
  unfold entropyDiff
  ring_nf

private theorem continuous_entropyDiff : Continuous entropyDiff := by
  unfold entropyDiff
  have h1 : Continuous fun x : ℝ ↦ (1 - x) * Real.log (1 - x) :=
    Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
  exact h1.sub Real.continuous_mul_log

private theorem hasDerivAt_entropyDiff {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt entropyDiff (-Real.log (x * (1 - x)) - 2) x := by
  unfold entropyDiff
  have h1x : 0 < 1 - x := by linarith
  have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x :=
    (hasDerivAt_id x).const_sub (1 : ℝ)
  have hlog1 : HasDerivAt (fun t : ℝ ↦ Real.log (1 - t)) ((1 - x)⁻¹ * (-1)) x :=
    (Real.hasDerivAt_log h1x.ne').comp x hsub
  have hterm1 :
      HasDerivAt (fun t : ℝ ↦ (1 - t) * Real.log (1 - t))
        ((-1) * Real.log (1 - x) + (1 - x) * ((1 - x)⁻¹ * (-1))) x :=
    hsub.mul hlog1
  have hterm2 : HasDerivAt (fun t : ℝ ↦ t * Real.log t) (1 * Real.log x + x * x⁻¹) x :=
    (hasDerivAt_id x).mul (Real.hasDerivAt_log hx0.ne')
  have hdiff := hterm1.sub hterm2
  convert hdiff using 1
  rw [Real.log_mul hx0.ne' h1x.ne']
  field_simp [hx0.ne', h1x.ne']
  ring

private theorem entropyDiff_pos_of_Ioo_zero_half {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / 2) :
    0 < entropyDiff c := by
  by_contra hle
  push Not at hle
  have hcont1 : ContinuousOn entropyDiff (Set.Icc 0 c) :=
    continuous_entropyDiff.continuousOn
  have hdiff1 : DifferentiableOn ℝ entropyDiff (Set.Ioo 0 c) := fun x hx ↦
    (hasDerivAt_entropyDiff hx.1 (by linarith [hx.2])).differentiableAt.differentiableWithinAt
  obtain ⟨u, hu, hdu⟩ := exists_deriv_eq_slope entropyDiff hc0 hcont1 hdiff1
  have hcont2 : ContinuousOn entropyDiff (Set.Icc c (1 / 2)) :=
    continuous_entropyDiff.continuousOn
  have hdiff2 : DifferentiableOn ℝ entropyDiff (Set.Ioo c (1 / 2)) := fun x hx ↦
    (hasDerivAt_entropyDiff (by linarith [hx.1])
      (by linarith [hx.2])).differentiableAt.differentiableWithinAt
  obtain ⟨v, hv, hdv⟩ := exists_deriv_eq_slope entropyDiff hc1 hcont2 hdiff2
  have hu_le : deriv entropyDiff u ≤ 0 := by
    rw [hdu, entropyDiff_zero, sub_zero]
    exact div_nonpos_of_nonpos_of_nonneg hle (by linarith)
  have hv_ge : 0 ≤ deriv entropyDiff v := by
    rw [hdv, entropyDiff_half, zero_sub]
    exact div_nonneg (by linarith) (by linarith)
  have hdu_val : deriv entropyDiff u = -Real.log (u * (1 - u)) - 2 :=
    (hasDerivAt_entropyDiff hu.1 (by linarith [hu.2])).deriv
  have hdv_val : deriv entropyDiff v = -Real.log (v * (1 - v)) - 2 :=
    (hasDerivAt_entropyDiff (by linarith [hv.1]) (by linarith [hv.2])).deriv
  have huv : u < v := lt_trans hu.2 hv.1
  have hquad : u * (1 - u) < v * (1 - v) := by
    have hfactor : v * (1 - v) - u * (1 - u) = (v - u) * (1 - u - v) := by ring
    have h1 : 0 < v - u := by linarith
    have h2 : 0 < 1 - u - v := by linarith [hu.2, hv.2]
    nlinarith
  have hu_prod_pos : 0 < u * (1 - u) := mul_pos hu.1 (by linarith [hu.2])
  have hlog_lt : Real.log (u * (1 - u)) < Real.log (v * (1 - v)) :=
    Real.log_lt_log hu_prod_pos hquad
  linarith

private theorem entropyDiff_neg_of_Ioo_half_one {c : ℝ} (hc0 : 1 / 2 < c) (hc1 : c < 1) :
    entropyDiff c < 0 := by
  have hpos : 0 < entropyDiff (1 - c) :=
    entropyDiff_pos_of_Ioo_zero_half (by linarith) (by linarith)
  rw [entropyDiff_symm] at hpos
  linarith

private noncomputable def logFpGeneric (a k : ℝ) : ℝ :=
  k * Real.log (1 - Real.exp (-(a * k)))

private theorem hasDerivAt_logFpGeneric {a k : ℝ} (ha : 0 < a) (hk : 0 < k) :
    HasDerivAt (logFpGeneric a)
      (entropyDiff (Real.exp (-(a * k))) / (1 - Real.exp (-(a * k)))) k := by
  have hexp_lt : Real.exp (-(a * k)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have h1sub_pos : 0 < 1 - Real.exp (-(a * k)) := by linarith
  have hlin : HasDerivAt (fun t : ℝ ↦ -(a * t)) (-a) k := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (-a) * t) ((-a) * 1) k := (hasDerivAt_id k).const_mul (-a)
    convert h1 using 1
    · funext t; ring
    · ring
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-(a * t))) (Real.exp (-(a * k)) * (-a)) k :=
    hlin.exp
  have hsub : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-(a * t)))
      (-(Real.exp (-(a * k)) * (-a))) k :=
    hexp.const_sub (1 : ℝ)
  have hlog :
      HasDerivAt (fun t : ℝ ↦ Real.log (1 - Real.exp (-(a * t))))
        ((1 - Real.exp (-(a * k)))⁻¹ * (-(Real.exp (-(a * k)) * (-a)))) k :=
    HasDerivAt.comp k (Real.hasDerivAt_log h1sub_pos.ne') hsub
  have hprod :
      HasDerivAt (fun t : ℝ ↦ t * Real.log (1 - Real.exp (-(a * t))))
        (1 * Real.log (1 - Real.exp (-(a * k))) +
          k * ((1 - Real.exp (-(a * k)))⁻¹ * (-(Real.exp (-(a * k)) * (-a))))) k :=
    (hasDerivAt_id k).mul hlog
  have hval :
      1 * Real.log (1 - Real.exp (-(a * k))) +
        k * ((1 - Real.exp (-(a * k)))⁻¹ * (-(Real.exp (-(a * k)) * (-a)))) =
      entropyDiff (Real.exp (-(a * k))) / (1 - Real.exp (-(a * k))) := by
    unfold entropyDiff
    rw [Real.log_exp]
    field_simp [h1sub_pos.ne']
    ring
  rw [← hval]
  exact hprod

private theorem continuousOn_logFpGeneric {a : ℝ} (ha : 0 < a) :
    ContinuousOn (logFpGeneric a) (Set.Ioi 0) := fun _ hk ↦
  (hasDerivAt_logFpGeneric ha hk).continuousAt.continuousWithinAt

private theorem fpGeneric_eq_exp_logFp {a k : ℝ} (ha : 0 < a) (hk : 0 < k) :
    (1 - Real.exp (-(a * k))) ^ k = Real.exp (logFpGeneric a k) := by
  have h1sub_pos : 0 < 1 - Real.exp (-(a * k)) := by
    have : Real.exp (-(a * k)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    linarith
  rw [Real.rpow_def_of_pos h1sub_pos, logFpGeneric, mul_comm]

/-- For any positive rate `a > 0`, `k ↦ (1 - exp(-a * k)) ^ k` is strictly decreasing on
`(0, ln 2 / a]`. -/
theorem fpGeneric_strictAntiOn {a : ℝ} (ha : 0 < a) :
    StrictAntiOn (fun k : ℝ ↦ (1 - Real.exp (-(a * k))) ^ k) (Set.Ioc 0 (Real.log 2 / a)) := by
  have hlog_anti : StrictAntiOn (logFpGeneric a) (Set.Ioc 0 (Real.log 2 / a)) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioc 0 (Real.log 2 / a))
    · exact (continuousOn_logFpGeneric ha).mono (fun _ hx ↦ hx.1)
    · intro k hk
      rw [interior_Ioc] at hk
      rw [(hasDerivAt_logFpGeneric ha hk.1).deriv]
      have harg_gt : -Real.log 2 < -(a * k) := by
        have hlt : a * k < Real.log 2 := by
          have := mul_lt_mul_of_pos_left hk.2 ha
          rwa [mul_div_cancel₀ _ ha.ne'] at this
        linarith
      have hx_gt : 1 / 2 < Real.exp (-(a * k)) := by
        have h1 : Real.exp (-Real.log 2) < Real.exp (-(a * k)) := Real.exp_lt_exp.mpr harg_gt
        have h2 : Real.exp (-Real.log 2) = 1 / 2 := by
          rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]
        linarith
      have hx_lt : Real.exp (-(a * k)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [hk.1])
      exact div_neg_of_neg_of_pos (entropyDiff_neg_of_Ioo_half_one hx_gt hx_lt) (by linarith)
  intro x hx y hy hxy
  dsimp only
  rw [fpGeneric_eq_exp_logFp ha hx.1, fpGeneric_eq_exp_logFp ha hy.1]
  exact Real.exp_lt_exp.mpr (hlog_anti hx hy hxy)

/-- For any positive rate `a > 0`, `k ↦ (1 - exp(-a * k)) ^ k` is strictly increasing on
`[ln 2 / a, ∞)`. -/
theorem fpGeneric_strictMonoOn {a : ℝ} (ha : 0 < a) :
    StrictMonoOn (fun k : ℝ ↦ (1 - Real.exp (-(a * k))) ^ k) (Set.Ici (Real.log 2 / a)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hopt_pos : 0 < Real.log 2 / a := div_pos hlog2 ha
  have hlog_mono : StrictMonoOn (logFpGeneric a) (Set.Ici (Real.log 2 / a)) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici (Real.log 2 / a))
    · exact (continuousOn_logFpGeneric ha).mono (fun _ hx ↦ lt_of_lt_of_le hopt_pos hx)
    · intro k hk
      rw [interior_Ici] at hk
      have hk_pos : 0 < k := lt_trans hopt_pos hk
      rw [(hasDerivAt_logFpGeneric ha hk_pos).deriv]
      have harg_lt : -(a * k) < -Real.log 2 := by
        have hgt : Real.log 2 < a * k := by
          have := mul_lt_mul_of_pos_left hk ha
          rwa [mul_div_cancel₀ _ ha.ne'] at this
        linarith
      have hx_lt : Real.exp (-(a * k)) < 1 / 2 := by
        have h1 : Real.exp (-(a * k)) < Real.exp (-Real.log 2) := Real.exp_lt_exp.mpr harg_lt
        have h2 : Real.exp (-Real.log 2) = 1 / 2 := by
          rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]
        linarith
      have hx_pos : 0 < Real.exp (-(a * k)) := Real.exp_pos _
      exact div_pos (entropyDiff_pos_of_Ioo_zero_half hx_pos hx_lt) (by linarith)
  intro x hx y hy hxy
  dsimp only
  rw [fpGeneric_eq_exp_logFp ha (lt_of_lt_of_le hopt_pos hx),
    fpGeneric_eq_exp_logFp ha (lt_of_lt_of_le hopt_pos hy)]
  exact Real.exp_lt_exp.mpr (hlog_mono hx hy hxy)

end ContinuousMinimization

/-! ### Theorem 1 (Continuous exponential model & exact-base repair / counterexample) -/

/-- Theorem 1, Case a (continuous exponential model): for `k_BF > k* = (m / n) ln 2`,
`fpRateExp m n k* < fpRateExp m n k_BF`. -/
theorem rbf_fpRateExp_lt_bf_case_gt {m n k : ℝ} (hm : 0 < m) (hn : 0 < n)
    (hgt : optimalK m n < k) :
    fpRateExp m n (optimalK m n) < fpRateExp m n k := by
  have ha : 0 < n / m := div_pos hn hm
  have hmono := fpGeneric_strictMonoOn ha
  rw [optimalK_eq_log_div_rate hm.ne' hn.ne'] at hmono
  have hlt := hmono Set.self_mem_Ici hgt.le hgt
  rw [fpRateExp_eq_rate, fpRateExp_eq_rate]
  exact hlt

/-- Theorem 1, Case b (continuous exponential model): for `0 < k_BF < k* = (m / n) ln 2`,
`fpRateExp m n k* < fpRateExp m n k_BF`. -/
theorem rbf_fpRateExp_lt_bf_case_lt {m n k : ℝ} (hm : 0 < m) (hn : 0 < n)
    (hk : 0 < k) (hlt : k < optimalK m n) :
    fpRateExp m n (optimalK m n) < fpRateExp m n k := by
  have ha : 0 < n / m := div_pos hn hm
  have hanti := fpGeneric_strictAntiOn ha
  rw [optimalK_eq_log_div_rate hm.ne' hn.ne'] at hanti
  have hres := hanti ⟨hk, hlt.le⟩ ⟨optimalK_pos hm hn, le_rfl⟩ hlt
  rw [fpRateExp_eq_rate, fpRateExp_eq_rate]
  exact hres

/-- Theorem 1, Case c (continuous exponential model): when `k_BF = k*`, the rates are equal. -/
theorem rbf_fpRateExp_eq_bf_case_eq {m n k : ℝ} (heq : k = optimalK m n) :
    fpRateExp m n (optimalK m n) = fpRateExp m n k := by
  rw [heq]

/-- Theorem 1 (continuous exponential model, Equation (1)–(2)): choosing `k_RBF = k* = (m / n) ln 2`
globally minimizes `fpRateExp m n k` over all `k > 0`, and in particular achieves a false positive
rate less than or equal to every standard integer Bloom filter (`k_BF ∈ ℕ⁺`). -/
theorem rbf_fpRateExp_le_bf_fpRateExp {m n k : ℝ} (hm : 0 < m) (hn : 0 < n) (hk : 0 < k) :
    fpRateExp m n (optimalK m n) ≤ fpRateExp m n k := by
  rcases lt_trichotomy k (optimalK m n) with hlt | heq | hgt
  · exact (rbf_fpRateExp_lt_bf_case_lt hm hn hk hlt).le
  · exact (rbf_fpRateExp_eq_bf_case_eq heq).le
  · exact (rbf_fpRateExp_lt_bf_case_gt hm hn hgt).le

/-- Theorem 1 (continuous exponential model) specialized to integer `k_BF ≥ 1`. -/
theorem rbf_fpRateExp_le_bf_nat {m n : ℝ} (hm : 0 < m) (hn : 0 < n) {kBF : ℕ} (hk : 0 < kBF) :
    fpRateExp m n (optimalK m n) ≤ fpRateExp m n (kBF : ℝ) :=
  rbf_fpRateExp_le_bf_fpRateExp hm hn (Nat.cast_pos.mpr hk)

/-- Sharp repair for the finite-`m` exact-base formula `fpRateExact` (Equation (1) LHS / Theorem 1
Case b): for `m > 1` and `n > 0`, `optimalKExact m n = ln 2 / (-n ln(1 - 1 / m))` is the unique
global minimizer of `fpRateExact m n` on `(0, ∞)`. -/
theorem rbf_fpRateExact_le_bf_fpRateExact {m n k : ℝ} (hm : 1 < m) (hn : 0 < n) (hk : 0 < k) :
    fpRateExact m n (optimalKExact m n) ≤ fpRateExact m n k := by
  have h1 : 0 < 1 - 1 / m := by
    have : 1 / m < 1 := (div_lt_one (by linarith)).2 hm
    linarith
  have h2 : 1 - 1 / m < 1 := by
    have : 0 < 1 / m := by positivity
    linarith
  have ha : 0 < -(n * Real.log (1 - 1 / m)) := by
    have hlog_neg : Real.log (1 - 1 / m) < 0 := Real.log_neg h1 h2
    nlinarith
  rw [fpRateExact_eq_exp_form hm, fpRateExact_eq_exp_form hm]
  rcases lt_trichotomy k (optimalKExact m n) with hlt | heq | hgt
  · exact (fpGeneric_strictAntiOn ha ⟨hk, hlt.le⟩ ⟨optimalKExact_pos hm hn, le_rfl⟩ hlt).le
  · rw [heq]
  · exact (fpGeneric_strictMonoOn ha Set.self_mem_Ici hgt.le hgt).le

/-- Counterexample for Theorem 1 Case b applied to `fpRateExact` at `k* = (m / n) ln 2`:
for `m = 2`, `n = 1`, `k_BF = 1 < k* = 2 ln 2`, the exact-base formula is strictly larger at `k*`
than at `k_BF = 1` (because the true minimizer of `fpRateExact 2 1` is `optimalKExact 2 1 = 1`). -/
theorem fpRateExact_optimalK_gt_one_counterexample :
    fpRateExact 2 1 1 < fpRateExact 2 1 (optimalK 2 1) := by
  have hm : (1 : ℝ) < 2 := by norm_num
  have ha : 0 < -((1 : ℝ) * Real.log (1 - 1 / 2)) := by
    have hlog : Real.log (1 - 1 / 2 : ℝ) = -Real.log 2 := by
      have hhalf : (1 - 1 / 2 : ℝ) = (2 : ℝ)⁻¹ := by norm_num
      rw [hhalf, Real.log_inv]
    rw [hlog]
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    linarith
  have hopt_eq : Real.log 2 / -((1 : ℝ) * Real.log (1 - 1 / 2)) = 1 := by
    have hhalf : (1 - 1 / 2 : ℝ) = (2 : ℝ)⁻¹ := by norm_num
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
    rw [hhalf, Real.log_inv]
    field_simp [hlog2]
  have hlt : (1 : ℝ) < optimalK 2 1 := by
    rw [optimalK_eq_density_mul]
    have := Real.log_two_gt_d9
    linarith
  rw [fpRateExact_eq_exp_form hm, fpRateExact_eq_exp_form hm]
  have hmono := fpGeneric_strictMonoOn ha
  rw [hopt_eq] at hmono
  exact hmono Set.self_mem_Ici hlt.le hlt

/-! ### Operational RBF analysis: Jensen gap & refutations of Theorem 1 for actual RBFs -/

/-- The actual operational false positive probability of an RBF with parameter `k` when each
bit in the filter is `1` with probability `q`: with probability `1 - (k - ⌊k⌋₊)` the query tests
`⌊k⌋₊` bits, and with probability `k - ⌊k⌋₊` it tests `⌊k⌋₊ + 1` bits. -/
@[expose] noncomputable def rbfActualFpRate (q k : ℝ) : ℝ :=
  (1 - (k - (⌊k⌋₊ : ℝ))) * q ^ ⌊k⌋₊ + (k - (⌊k⌋₊ : ℝ)) * q ^ (⌊k⌋₊ + 1)

/-- The actual operational false positive rate of an RBF under the exponential bit-fill model
`q = 1 - fractionOfZerosExp m n k = 1 - exp(-k * n / m)`. -/
@[expose] noncomputable def rbfActualFpRateExp (m n k : ℝ) : ℝ :=
  rbfActualFpRate (1 - fractionOfZerosExp m n k) k

/-- For any natural number of hash functions `r`, the operational RBF false positive rate
reduces to `q ^ r`. -/
theorem rbfActualFpRate_nat (q : ℝ) (r : ℕ) :
    rbfActualFpRate q (r : ℝ) = q ^ r := by
  unfold rbfActualFpRate
  simp

/-- For any natural number of hash functions `r`, the operational RBF exponential-fill rate
equals the standard Bloom filter exponential rate `fpRateExp m n r`. -/
theorem rbfActualFpRateExp_nat (m n : ℝ) (r : ℕ) :
    rbfActualFpRateExp m n (r : ℝ) = fpRateExp m n (r : ℝ) := by
  unfold rbfActualFpRateExp
  rw [rbfActualFpRate_nat, fpRateExp_eq_one_sub_foz, Real.rpow_natCast]

/-- Strict Jensen gap for the operational Rational Bloom Filter (Definitions 1–2): for any bit-1
probability `q ∈ (0, 1)` and any non-integer `k > 0`, the actual query false positive probability
`(1 - p) * q^⌊k⌋ + p * q^(⌊k⌋ + 1)` is strictly greater than the continuous formula `q ^ k`. -/
theorem rbfActualFpRate_gt_pow {q k : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hk : 0 < k)
    (hnonint : k ≠ (⌊k⌋₊ : ℝ)) :
    q ^ k < rbfActualFpRate q k := by
  unfold rbfActualFpRate
  set p : ℝ := k - (⌊k⌋₊ : ℝ)
  have hp0 : 0 < p := by
    have hle : (⌊k⌋₊ : ℝ) ≤ k := Nat.floor_le hk.le
    have hlt : (⌊k⌋₊ : ℝ) < k := lt_of_le_of_ne hle (Ne.symm hnonint)
    linarith
  have hp1 : p < 1 := by
    have hlt : k < (⌊k⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one k
    linarith
  have hqpow_pos : 0 < q ^ ⌊k⌋₊ := pow_pos hq0 _
  have hlog_ne : (0 : ℝ) ≠ Real.log q := (Real.log_neg hq0 hq1).ne'
  have hconv :=
    strictConvexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (Real.log q)) hlog_ne
      (by linarith : 0 < 1 - p) hp0 (by ring : (1 - p) + p = 1)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one, Real.exp_log hq0] at hconv
  have hqp : q ^ p = Real.exp (p * Real.log q) := by
    rw [Real.rpow_def_of_pos hq0, mul_comm]
  rw [← hqp] at hconv
  have hsplit : q ^ k = q ^ ⌊k⌋₊ * q ^ p := by
    have hk_eq : k = (⌊k⌋₊ : ℝ) + p := by ring
    conv_lhs => rw [hk_eq]
    rw [Real.rpow_add hq0, Real.rpow_natCast]
  calc
    q ^ k = q ^ ⌊k⌋₊ * q ^ p := hsplit
    _ < q ^ ⌊k⌋₊ * ((1 - p) + p * q) := mul_lt_mul_of_pos_left hconv hqpow_pos
    _ = (1 - p) * q ^ ⌊k⌋₊ + p * q ^ (⌊k⌋₊ + 1) := by rw [pow_succ]; ring

/-- Operational RBF Jensen gap in the exponential bit-fill model (`q = 1 - exp(-k * n / m)`):
for every non-integer `k > 0`, the actual operational RBF false positive rate strictly exceeds
the continuous exponential formula `fpRateExp m n k`. -/
theorem rbfActualFpRateExp_gt_fpRateExp {m n k : ℝ} (hm : 0 < m) (hn : 0 < n) (hk : 0 < k)
    (hnonint : k ≠ (⌊k⌋₊ : ℝ)) :
    fpRateExp m n k < rbfActualFpRateExp m n k := by
  rw [fpRateExp_eq_one_sub_foz]
  unfold rbfActualFpRateExp
  have hfoz_pos : 0 < fractionOfZerosExp m n k := Real.exp_pos _
  have hfoz_lt : fractionOfZerosExp m n k < 1 := by
    have hpos : 0 < k * n / m := by positivity
    exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hpos)
  exact rbfActualFpRate_gt_pow (by linarith) (by linarith) hk hnonint

private theorem floor_optimalK_10_5 : ⌊optimalK 10 5⌋₊ = 1 := by
  rw [Nat.floor_eq_iff (optimalK_pos (by norm_num) (by norm_num)).le]
  rw [optimalK_eq_density_mul]
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  constructor <;> norm_num <;> linarith

private theorem rbfActualFpRateExp_10_5_eq :
    rbfActualFpRateExp 10 5 (optimalK 10 5) = (3 - 2 * Real.log 2) / 4 := by
  unfold rbfActualFpRateExp rbfActualFpRate
  rw [fractionOfZerosExp_optimalK (by norm_num) (by norm_num), floor_optimalK_10_5,
    optimalK_eq_density_mul]
  norm_num
  ring

/-- Refutation of Theorem 1 for the operational RBF (paper's Section 3 example `m = 10, n = 5`):
the actual RBF false positive rate at `k* = 2 ln 2` is strictly larger than the standard integer
Bloom filter at `k_BF = 1`. -/
theorem rbfActualFpRateExp_10_5_gt_bf_one :
    fpRateExp 10 5 1 < rbfActualFpRateExp 10 5 (optimalK 10 5) := by
  rw [rbfActualFpRateExp_10_5_eq, fpRateExp_one]
  have harg : -(5 / 10 : ℝ) = -(1 / 2 : ℝ) := by norm_num
  rw [harg]
  have hexp_half_lt : Real.exp (1 / 2 : ℝ) < 165 / 100 := by
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
      rw [sq, ← Real.exp_add]
      norm_num
    have h1 := Real.exp_one_lt_d9
    have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    nlinarith
  have hexp_neg_gt : (100 / 165 : ℝ) < Real.exp (-(1 / 2 : ℝ)) := by
    rw [Real.exp_neg]
    have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    rw [show (100 / 165 : ℝ) = (165 / 100 : ℝ)⁻¹ by norm_num]
    exact inv_strictAnti₀ hpos hexp_half_lt
  have hlog2 := Real.log_two_lt_d9
  linarith

/-- Refutation of Theorem 1 for the operational RBF (paper's Section 3 example `m = 10, n = 5`):
the actual RBF false positive rate at `k* = 2 ln 2` is also strictly larger than the standard
integer Bloom filter at `k_BF = 2`. -/
theorem rbfActualFpRateExp_10_5_gt_bf_two :
    fpRateExp 10 5 2 < rbfActualFpRateExp 10 5 (optimalK 10 5) := by
  rw [rbfActualFpRateExp_10_5_eq, fpRateExp_two]
  have harg : -(2 * 5 / 10 : ℝ) = -1 := by norm_num
  rw [harg]
  have hexp_neg_gt : (1 / 2.7183 : ℝ) < Real.exp (-1) := by
    rw [Real.exp_neg, one_div]
    exact inv_strictAnti₀ (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hsub_pos : 0 ≤ 1 - Real.exp (-1) := by
    have : Real.exp (-1 : ℝ) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    linarith
  have hsq_lt : (1 - Real.exp (-1)) ^ 2 < (1 - 1 / 2.7183 : ℝ) ^ 2 := by
    nlinarith
  have hlog2 := Real.log_two_lt_d9
  linarith

private theorem floor_optimalK_131072_60000 : ⌊optimalK 131072 60000⌋₊ = 1 := by
  rw [Nat.floor_eq_iff (optimalK_pos (by norm_num) (by norm_num)).le]
  rw [optimalK_eq_density_mul]
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  constructor <;> norm_num <;> linarith

private theorem rbfActualFpRateExp_131072_60000_gt :
    (0.3713 : ℝ) < rbfActualFpRateExp 131072 60000 (optimalK 131072 60000) := by
  unfold rbfActualFpRateExp rbfActualFpRate
  rw [fractionOfZerosExp_optimalK (by norm_num) (by norm_num), floor_optimalK_131072_60000,
    optimalK_eq_density_mul]
  have h2 := Real.log_two_lt_d9
  norm_num
  linarith

/-- Theoretical explanation of Section 5 (Figure 6, `m = 131,072`, `n = 60,000`): the operational
RBF false positive rate at `k* ≈ 1.514` is strictly higher than the standard Bloom filter at
`k_BF = 1`. -/
theorem rbfActualFpRateExp_131072_60000_gt_bf_one :
    fpRateExp 131072 60000 1 < rbfActualFpRateExp 131072 60000 (optimalK 131072 60000) := by
  have hgt := rbfActualFpRateExp_131072_60000_gt
  rw [fpRateExp_one]
  have harg : -(60000 / 131072 : ℝ) = -(1875 / 4096 : ℝ) := by norm_num
  rw [harg]
  have hbound : Real.exp (1875 / 4096 : ℝ) ≤ 1.585 := by
    have hb := Real.exp_bound' (x := (1875 / 4096 : ℝ)) (by norm_num) (by norm_num)
      (n := 4) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hb
    norm_num at hb ⊢
    linarith
  have hinv : (1 / 1.585 : ℝ) ≤ Real.exp (-(1875 / 4096 : ℝ)) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (Real.exp_pos _) hbound
  linarith

/-- Theoretical explanation of Section 5 (Figure 6, `m = 131,072`, `n = 60,000`): the operational
RBF false positive rate at `k* ≈ 1.514` is also strictly higher than the standard Bloom filter at
`k_BF = 2`. -/
theorem rbfActualFpRateExp_131072_60000_gt_bf_two :
    fpRateExp 131072 60000 2 < rbfActualFpRateExp 131072 60000 (optimalK 131072 60000) := by
  have hgt := rbfActualFpRateExp_131072_60000_gt
  rw [fpRateExp_two]
  have harg : -(2 * 60000 / 131072 : ℝ) = -(1875 / 2048 : ℝ) := by norm_num
  rw [harg]
  have hbound : Real.exp (1875 / 2048 : ℝ) ≤ 2.51 := by
    have hb := Real.exp_bound' (x := (1875 / 2048 : ℝ)) (by norm_num) (by norm_num)
      (n := 5) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hb
    norm_num at hb ⊢
    linarith
  have hinv : (1 / 2.51 : ℝ) ≤ Real.exp (-(1875 / 2048 : ℝ)) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (Real.exp_pos _) hbound
  have hsub_nonneg : 0 ≤ 1 - Real.exp (-(1875 / 2048 : ℝ)) := by
    have : Real.exp (-(1875 / 2048 : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    linarith
  have hsq : (1 - Real.exp (-(1875 / 2048 : ℝ))) ^ 2 ≤ (1 - 1 / 2.51 : ℝ) ^ 2 := by
    nlinarith
  linarith

/-! ### Exact finite uniform-hash probability space refutation (zero asymptotic approximation) -/

/-- Exact false positive probability of a 2-bit (`m = 2`) operational Rational Bloom Filter with
hash parameter `k = 1 + p` (`p ∈ [0, 1]`) after inserting `n = 1` element (`false : Bool`) and
querying an independent uninserted element (`true : Bool`), under uniform independent hashes on
`Fin 2` and independent Bernoulli(`p`) activation of the extra hash. -/
noncomputable def rbfTwoOneFpProb (p : ℝ) : ℝ :=
  ∑ h1x : Fin 2, ∑ h2x : Fin 2, ∑ ax : Bool,
    ∑ h1y : Fin 2, ∑ h2y : Fin 2, ∑ ay : Bool,
      let w : ℝ := (1 / 16 : ℝ) * (if ax then p else 1 - p) * (if ay then p else 1 - p)
      let bits : Fin 2 → Bool := fun i ↦ decide (h1x = i) || (ax && decide (h2x = i))
      if bits h1y && (!ay || bits h2y) then w else 0

/-- Exact false positive probability of a 2-bit (`m = 2`) standard 1-hash Bloom filter (`k = 1`)
after inserting `n = 1` element (`false`) and querying an independent element (`true`) under
uniform independent hashes on `Fin 2`. -/
noncomputable def bfTwoOneFpProb : ℝ :=
  ∑ h1x : Fin 2, ∑ h1y : Fin 2,
    let bf : BloomFilter Bool 2 1 := ⟨fun _ b ↦ if b then h1y else h1x⟩
    if bf.query (bf.insert (emptyBitArray 2) false) true then (1 / 4 : ℝ) else 0

/-- The exact finite-space false positive probability of the 1-hash Bloom filter on `m = 2, n = 1`
is `1 / 2`. -/
theorem bfTwoOneFpProb_eq_half : bfTwoOneFpProb = 1 / 2 := by
  unfold bfTwoOneFpProb
  have hterm : ∀ h1x h1y : Fin 2,
      (let bf : BloomFilter Bool 2 1 := ⟨fun _ b ↦ if b then h1y else h1x⟩
       bf.query (bf.insert (emptyBitArray 2) false) true = true) ↔ h1x = h1y := by
    intro h1x h1y
    dsimp only
    rw [BloomFilter.query_eq_true_iff]
    constructor
    · intro h
      have h0 := h 0
      rw [BloomFilter.insert_apply_eq_true_iff] at h0
      simpa using h0
    · intro heq j
      rw [BloomFilter.insert_apply_eq_true_iff]
      exact Or.inr ⟨0, by simpa using heq⟩
  simp_rw [hterm]
  simp only [Fin.sum_univ_two]
  norm_num

/-- For any realization `(h1x, h2x, ax, h1y, h2y, ay)` and `0 ≤ p < 1`, the query indicator in
`rbfTwoOneFpProb` matches `RationalBloomFilter.query (rbf.insert (emptyBitArray 2) false) true`
for the genuine `RationalBloomFilter Bool 2 (1 + p)` instance. -/
theorem rbfTwoOne_query_eq {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    (h1x h2x h1y h2y : Fin 2) (ax ay : Bool) :
    let rbf : RationalBloomFilter Bool 2 (1 + p) := {
      k_pos := by linarith
      baseHashes := fun _ b ↦ if b then h1y else h1x
      extraHash := {
        hash := fun b ↦ if b then h2y else h2x
        prob := p
        prob_nonneg := hp0
        prob_le_one := hp1.le
        activate := fun b ↦ if b then ay else ax
      }
      prob_eq := by
        have hfl : ⌊1 + p⌋₊ = 1 := by
          rw [Nat.floor_eq_iff (by linarith)]
          norm_num
          exact ⟨by linarith, by linarith⟩
        rw [hfl]
        ring
    }
    let bits : Fin 2 → Bool := fun i ↦ decide (h1x = i) || (ax && decide (h2x = i))
    rbf.query (rbf.insert (emptyBitArray 2) false) true =
      (bits h1y && (!ay || bits h2y)) := by
  intro rbf bits
  have hfl : ⌊1 + p⌋₊ = 1 := by
    rw [Nat.floor_eq_iff (by linarith)]
    norm_num
    exact ⟨by linarith, by linarith⟩
  apply Bool.eq_iff_iff.mpr
  rw [RationalBloomFilter.query_eq_true_iff]
  have hins : ∀ i : Fin 2, rbf.insert (emptyBitArray 2) false i = true ↔ bits i = true := by
    intro i
    rw [RationalBloomFilter.insert_apply_eq_true_iff]
    simp only [rbf, bits, emptyBitArray_apply, Bool.false_eq_true, false_or, Bool.false_eq_true,
      ite_false, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true]
    constructor
    · rintro (⟨_, hj⟩ | h2)
      · exact Or.inl hj
      · exact Or.inr h2
    · rintro (h1 | h2)
      · exact Or.inl ⟨⟨0, by omega⟩, h1⟩
      · exact Or.inr h2
  have hall : (∀ j : Fin ⌊1 + p⌋₊, rbf.insert (emptyBitArray 2) false
      (rbf.baseHashes j true) = true) ↔ bits h1y = true := by
    constructor
    · intro h
      have h0 := h ⟨0, by omega⟩
      simpa [rbf, hins] using h0
    · intro h j
      simpa [rbf, hins] using h
  rw [hall]
  simp only [rbf, ite_true, hins, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  cases ay <;> simp

/-- Closed form of the exact finite-space false positive probability of the 2-bit operational RBF
with `k = 1 + p`: `P_FP(m = 2, n = 1, k = 1 + p) = 1 / 2 + p ^ 2 / 8`. -/
theorem rbfTwoOneFpProb_eq (p : ℝ) : rbfTwoOneFpProb p = 1 / 2 + p ^ 2 / 8 := by
  unfold rbfTwoOneFpProb
  simp only [Fin.sum_univ_two, Fintype.sum_bool]
  norm_num
  ring

/-- Exact finite-space refutation of Theorem 1 (zero asymptotic approximation): on `m = 2, n = 1`,
for EVERY `p ∈ (0, 1]` (including both `k* = 2 ln 2` with `p = 2 ln 2 - 1` and exact rational
`k = 3 / 2` with `p = 1 / 2`), the operational RBF has strictly higher false positive probability
than the standard 1-hash Bloom filter. -/
theorem rbfTwoOneFpProb_gt_bf_one {p : ℝ} (hp : 0 < p) :
    bfTwoOneFpProb < rbfTwoOneFpProb p := by
  rw [bfTwoOneFpProb_eq_half, rbfTwoOneFpProb_eq]
  have hsq : 0 < p ^ 2 := sq_pos_of_pos hp
  linarith

/-- Specialization of `rbfTwoOneFpProb_gt_bf_one` to `k* = optimalK 2 1 = 2 ln 2`. -/
theorem rbfTwoOneFpProb_optimalK_gt_bf_one :
    bfTwoOneFpProb < rbfTwoOneFpProb (optimalK 2 1 - 1) := by
  apply rbfTwoOneFpProb_gt_bf_one
  rw [optimalK_eq_density_mul]
  have := Real.log_two_gt_d9
  linarith

/-- Exact finite-space false positive probability of Algorithm 1 Line 6 (`ofReusedHash`, where
`H_r = H_1`) on `m = 2, n = 1, k = 3 / 2` over all 16 uniform independent hash realizations
`(h1x, h2x, h1y, h2y) : Fin 2 × Fin 2 × Fin 2 × Fin 2`. -/
noncomputable def alg1TwoOneHalfFpProb : ℝ :=
  ∑ h1x : Fin 2, ∑ h2x : Fin 2, ∑ h1y : Fin 2, ∑ h2y : Fin 2,
    let rbf :=
      RationalBloomFilter.ofReusedHash (α := Bool) (m := 2) (k := (3 / 2 : ℝ)) (by norm_num)
        (fun _ b ↦ if b then h1y else h1x) (fun b ↦ if b then h2y else h2x)
    if rbf.query (rbf.insert (emptyBitArray 2) false) true then (1 / 16 : ℝ) else 0

/-- Exact finite-space evaluation of Algorithm 1 (`ofReusedHash`) at `m = 2, n = 1, k = 3 / 2`:
`alg1TwoOneHalfFpProb = 9 / 16`, strictly exceeding the standard 1-hash Bloom filter's `1 / 2`. -/
theorem alg1TwoOneHalfFpProb_eq : alg1TwoOneHalfFpProb = 9 / 16 := by
  unfold alg1TwoOneHalfFpProb
  have hfl : ⌊(3 / 2 : ℝ)⌋₊ = 1 := by
    rw [Nat.floor_eq_iff (by norm_num)]
    norm_num
  have hterm :
      ∀ (h1x h2x h1y h2y : Fin 2),
        (let rbf :=
          RationalBloomFilter.ofReusedHash (α := Bool) (m := 2) (k := (3 / 2 : ℝ)) (by norm_num)
            (fun _ b ↦ if b then h1y else h1x) (fun b ↦ if b then h2y else h2x)
        rbf.query (rbf.insert (emptyBitArray 2) false) true) =
        (let ax : Bool := decide (h1x = 0)
         let ay : Bool := decide (h1y = 0)
         let bits : Fin 2 → Bool := fun i ↦ decide (h1x = i) || (ax && decide (h2x = i))
         bits h1y && (!ay || bits h2y)) := by
    intro h1x h2x h1y h2y
    set rbf :=
      RationalBloomFilter.ofReusedHash (α := Bool) (m := 2) (k := (3 / 2 : ℝ)) (by norm_num)
        (fun _ b ↦ if b then h1y else h1x) (fun b ↦ if b then h2y else h2x)
    set ax : Bool := decide (h1x = 0)
    set ay : Bool := decide (h1y = 0)
    set bits : Fin 2 → Bool := fun i ↦ decide (h1x = i) || (ax && decide (h2x = i))
    have hact : ∀ b : Bool,
        rbf.extraHash.activate b = decide ((if b then h1y else h1x) = 0) := by
      intro b
      apply Bool.eq_iff_iff.mpr
      rw [RationalBloomFilter.ofReusedHash_activate_eq_true_iff, hfl]
      have hrhs : ((3 / 2 : ℝ) - ((1 : ℕ) : ℝ)) * (2 : ℕ) = 1 := by norm_num
      rw [hrhs]
      fin_cases h1x <;> fin_cases h1y <;> cases b <;> norm_num
    have hins : ∀ i : Fin 2, rbf.insert (emptyBitArray 2) false i = true ↔ bits i = true := by
      intro i
      rw [RationalBloomFilter.insert_apply_eq_true_iff, RationalBloomFilter.ofReusedHash_baseHashes,
        RationalBloomFilter.ofReusedHash_extraHash_hash, hact false]
      simp only [bits, ax, emptyBitArray_apply, Bool.false_eq_true, false_or, ite_false,
        Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true]
      constructor
      · rintro (⟨_, hj⟩ | h2)
        · exact Or.inl hj
        · exact Or.inr h2
      · rintro (h1 | h2)
        · exact Or.inl ⟨⟨0, by omega⟩, h1⟩
        · exact Or.inr h2
    apply Bool.eq_iff_iff.mpr
    rw [RationalBloomFilter.query_eq_true_iff, RationalBloomFilter.ofReusedHash_baseHashes,
      RationalBloomFilter.ofReusedHash_extraHash_hash, hact true]
    have hall : (∀ j : Fin ⌊(3 / 2 : ℝ)⌋₊,
        rbf.insert (emptyBitArray 2) false h1y = true) ↔ bits h1y = true := by
      constructor
      · intro h
        exact (hins h1y).mp (h ⟨0, by omega⟩)
      · intro h _
        exact (hins h1y).mpr h
    simp only [ite_true]
    rw [hall, hins h2y]
    cases hy : ay <;> simp [ay] at hy <;> simp [hy, bits]
  simp_rw [hterm]
  simp only [Fin.sum_univ_two]
  norm_num

/-- Algorithm 1 (`ofReusedHash`) at `m = 2, n = 1, k = 3 / 2` has exact false positive probability
`9 / 16 > 1 / 2`, refuting Theorem 1 directly for Algorithm 1 without asymptotic approximation. -/
theorem alg1TwoOneHalfFpProb_gt_bf_one :
    bfTwoOneFpProb < alg1TwoOneHalfFpProb := by
  rw [bfTwoOneFpProb_eq_half, alg1TwoOneHalfFpProb_eq]
  norm_num

end Papers.arxiv_2502_02193
