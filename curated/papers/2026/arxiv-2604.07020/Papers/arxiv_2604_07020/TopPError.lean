module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kaan Buyukkalayci, Kyle Pak, Merve Karakas, Xinlin Li, and Christina Fragouli,
"Top-P Sensor Selection for Target Localization", arXiv:2604.07020 (v2),
https://arxiv.org/abs/2604.07020. Original paper copyright (c) 2026 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2604_07020.Model
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Top-P Selection Error Probability (`arXiv:2604.07020`, Section III.B & Appendix A)

Formalizes Theorem 1 (`\label{thm:top-p-error}`) and its proof in Appendix A
(`\label{app:top-p-proof}`) of Kaan Buyukkalayci, Kyle Pak, Merve Karakas, Xinlin Li, and
Christina Fragouli, *Top-P Sensor Selection for Target Localization* (`arXiv:2604.07020v2`),
characterizing the exact error probability `P_e^{(p)}` of the top-`p` normalized measurement
decision rule under a uniform discrete prior over `H` and independent Gaussian sensor noise in
terms of `p(s - p)`-dimensional multivariate Gaussian orthant probabilities under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2604.07020».logDistMean_lt_logDistMean_iff`,
  `Papers.«arxiv-2604.07020».topMeasuredSensors_logDistMean_eq_closestSensors`,
  `Papers.«arxiv-2604.07020».diffPairMean_pos`,
  `Papers.«arxiv-2604.07020».existsUnique_closestSensors_of_distinct`: order-reversing
  correspondence between positive Euclidean distances and noiseless log-distance means, positive
  pairwise mean margins, and unique specification of `closestSensors`.
* `Papers.«arxiv-2604.07020».diffPairVec`,
  `Papers.«arxiv-2604.07020».card_diffPairIndex`,
  `Papers.«arxiv-2604.07020».topMeasuredSensors_eq_iff_diffPairVec_nonneg`,
  `Papers.«arxiv-2604.07020».topMeasuredSensors_eq_iff_neg_diffPairVec_nonpos`,
  `Papers.«arxiv-2604.07020».ae_topMeasuredSensors_isUniqueArgmax`: the `p(s - p)`-dimensional
  pairwise difference vector `D_K = A_K z`, orthant characterization of correct selection, and
  almost-sure uniqueness of the subset-sum maximizer.
* `Papers.«arxiv-2604.07020».hasLaw_diffPairVec`,
  `Papers.«arxiv-2604.07020».hasLaw_neg_diffPairVec`,
  `Papers.«arxiv-2604.07020».cond_topMeasuredSensors_eq_gaussianOrthantProb`: conditional
  multivariate Gaussian law of `D_{K(h)}` and orthant probability expression for
  `P(\widehat K = K(h) \mid h)`.
* `Papers.«arxiv-2604.07020».topPError_normalized`,
  `Papers.«arxiv-2604.07020».topPError_rawModel`,
  `Papers.«arxiv-2604.07020».topPError_of_closest_spec`,
  `Papers.«arxiv-2604.07020».topPError_subsetSumArgmax`: exact error probability formula
  `P_e^{(p)} = topPErrorFormula` for normalized, raw RSS path-loss, oracle-closest, and subset-sum
  argmax formulations under a uniform prior over `H`.

## Source correspondence

* Section III.B (`\label{thm:top-p-error}`): `ae_topMeasuredSensors_isUniqueArgmax`,
  `card_diffPairIndex`, `topPError_normalized`, `topPError_rawModel`,
  `topPError_of_closest_spec`, `topPError_subsetSumArgmax`.
* Appendix A (`\label{app:top-p-proof}`): `diffPairVec`,
  `topMeasuredSensors_eq_iff_diffPairVec_nonneg`,
  `topMeasuredSensors_eq_iff_neg_diffPairVec_nonpos`, `hasLaw_diffPairVec`,
  `hasLaw_neg_diffPairVec`, `cond_topMeasuredSensors_eq_gaussianOrthantProb`.

-/

public section

namespace Papers.arxiv_2604_07020

open MeasureTheory ProbabilityTheory
open scoped MatrixOrder RealInnerProductSpace NNReal ENNReal

/-! ### Noiseless Log-Distance Ordering and Positive Margin -/

section NoiselessOrdering

/-- For sensors at strictly positive Euclidean distances from `h`, `logDistMean` reverses strict
distance inequalities. -/
theorem logDistMean_lt_logDistMean_iff {d s : ℕ}
    {sensorPos : Fin s → EuclideanSpace ℝ (Fin d)} {h : EuclideanSpace ℝ (Fin d)}
    {i j : Fin s} (hi : 0 < ‖h - sensorPos i‖) (hj : 0 < ‖h - sensorPos j‖) :
    logDistMean sensorPos h j < logDistMean sensorPos h i ↔
      ‖h - sensorPos i‖ < ‖h - sensorPos j‖ := by
  rw [logDistMean_def, logDistMean_def]
  have hmul :
      -10 * Real.logb 10 ‖h - sensorPos j‖ < -10 * Real.logb 10 ‖h - sensorPos i‖ ↔
        Real.logb 10 ‖h - sensorPos i‖ < Real.logb 10 ‖h - sensorPos j‖ := by
    constructor <;> intro hlt <;> linarith
  exact hmul.trans (Real.logb_lt_logb_iff (by norm_num : (1 : ℝ) < 10) hi hj)

/-- When all sensors lie at strictly positive distance from `h`, selecting the `p` largest
noiseless normalized means `logDistMean sensorPos h` coincides with `closestSensors`. -/
theorem topMeasuredSensors_logDistMean_eq_closestSensors {d s : ℕ}
    (sensorPos : Fin s → EuclideanSpace ℝ (Fin d)) (h : EuclideanSpace ℝ (Fin d)) (p : ℕ)
    (hpos : ∀ i, 0 < ‖h - sensorPos i‖) :
    topMeasuredSensors (logDistMean sensorPos h) p = closestSensors sensorPos h p := by
  rw [topMeasuredSensors_def, closestSensors_def]
  let score : Fin s → ℝ := fun i => -‖h - sensorPos i‖
  let f : ℝ → ℝ := fun x => -10 * Real.logb 10 (-x)
  have hcomp : logDistMean sensorPos h = fun i => f (score i) := by
    ext i
    simp [logDistMean_def, f, score]
  have hf : StrictMonoOn f (score '' ((Finset.univ : Finset (Fin s)) : Set (Fin s))) := by
    rintro _ ⟨i, -, rfl⟩ _ ⟨j, -, rfl⟩ hab
    dsimp only [f, score] at hab ⊢
    have hlt : ‖h - sensorPos j‖ < ‖h - sensorPos i‖ := neg_lt_neg_iff.mp hab
    have hlog := (Real.logb_lt_logb_iff (by norm_num : (1 : ℝ) < 10) (hpos j) (hpos i)).mpr hlt
    simp only [neg_neg]; linarith
  rw [hcomp, topKBy_congr_strictMono Finset.univ score f p hf, topKBy_def]
  congr 1; ext i; simp [score]

/-- Under `DistinctSensorDistances` and strictly positive distances from `h ∈ H`, every coordinate
of the noiseless difference mean `diffPairMean` on `closestSensors` is strictly positive. -/
theorem diffPairMean_pos {d s : ℕ}
    {sensorPos : Fin s → EuclideanSpace ℝ (Fin d)}
    {H : Finset (EuclideanSpace ℝ (Fin d))} {h : EuclideanSpace ℝ (Fin d)} {p : ℕ}
    (hdist : DistinctSensorDistances sensorPos H) (hh : h ∈ H)
    (hpos : ∀ i, 0 < ‖h - sensorPos i‖)
    (idx : ↥(closestSensors sensorPos h p) × ↥(Finset.univ \ closestSensors sensorPos h p)) :
    0 < diffPairMean sensorPos (closestSensors sensorPos h p) h idx := by
  rw [diffPairMean_apply, sub_pos, logDistMean_lt_logDistMean_iff (hpos idx.1.1) (hpos idx.2.1)]
  exact closestSensors_dist_lt sensorPos h p (hdist.injective_dist hh) idx.1.2
    (Finset.mem_sdiff.mp idx.2.2).2

/-- Under `DistinctSensorDistances`, for every `h ∈ H` and `p ≤ s`, `closestSensors sensorPos h p`
is the unique subset of `Fin s` of cardinality `p` strictly closer to `h` than its complement. -/
theorem existsUnique_closestSensors_of_distinct {d s : ℕ}
    {sensorPos : Fin s → EuclideanSpace ℝ (Fin d)}
    {H : Finset (EuclideanSpace ℝ (Fin d))} {h : EuclideanSpace ℝ (Fin d)} {p : ℕ}
    (hdist : DistinctSensorDistances sensorPos H) (hh : h ∈ H) (hp : p ≤ s) :
    ∃! K : Finset (Fin s),
      K.card = p ∧ ∀ i ∈ K, ∀ j ∉ K, ‖h - sensorPos i‖ < ‖h - sensorPos j‖ := by
  have hiff : ∀ K : Finset (Fin s),
      (K.card = p ∧ ∀ i ∈ K, ∀ j ∉ K, ‖h - sensorPos i‖ < ‖h - sensorPos j‖) ↔
        K = closestSensors sensorPos h p := fun K => by
    rw [eq_closestSensors_iff sensorPos h p (hdist.injective_dist hh) K, Nat.min_eq_left hp]
  exact ⟨closestSensors sensorPos h p, (hiff _).mpr rfl, fun K hK => (hiff K).mp hK⟩

end NoiselessOrdering

/-! ### Pairwise Difference Vector and Dimension -/

section DifferenceVector

/-- Pairwise measurement difference vector `D_K(z) = A_K z` in
`EuclideanSpace ℝ (↥K × ↥(Finset.univ \ K))`. -/
noncomputable def diffPairVec {s : ℕ} (K : Finset (Fin s)) (z : Fin s → ℝ) :
    EuclideanSpace ℝ (↥K × ↥(Finset.univ \ K)) :=
  (diffPairMatrix K).toEuclideanLin (WithLp.toLp 2 z)

/-- Definitional equation for `diffPairVec`. -/
theorem diffPairVec_def {s : ℕ} (K : Finset (Fin s)) (z : Fin s → ℝ) :
    diffPairVec K z = (diffPairMatrix K).toEuclideanLin (WithLp.toLp 2 z) := by rfl

/-- Coordinatewise evaluation of `diffPairVec`. -/
@[simp]
theorem diffPairVec_apply {s : ℕ} (K : Finset (Fin s)) (z : Fin s → ℝ)
    (idx : ↥K × ↥(Finset.univ \ K)) :
    diffPairVec K z idx = z idx.1.1 - z idx.2.1 := by
  rw [diffPairVec_def, diffPairMatrix_toEuclideanLin_apply]

/-- When `p ≤ s`, the index set `K(h) × K(h)^c` of the pairwise difference vector has cardinality
`p * (s - p)`. -/
theorem card_diffPairIndex {d s : ℕ} (sensorPos : Fin s → EuclideanSpace ℝ (Fin d))
    (h : EuclideanSpace ℝ (Fin d)) {p : ℕ} (hp : p ≤ s) :
    Fintype.card
        (↥(closestSensors sensorPos h p) × ↥(Finset.univ \ closestSensors sensorPos h p)) =
      p * (s - p) := by
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe,
    Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
    card_closestSensors, Nat.min_eq_left hp]

/-- For an injective measurement vector `z` and a subset `K` of cardinality `min p s`,
`topMeasuredSensors z p = K` if and only if every coordinate of `diffPairVec K z` is
nonnegative. -/
theorem topMeasuredSensors_eq_iff_diffPairVec_nonneg {s : ℕ} {z : Fin s → ℝ}
    (hz : Function.Injective z) {p : ℕ} {K : Finset (Fin s)} (hK : K.card = min p s) :
    topMeasuredSensors z p = K ↔
      ∀ idx : ↥K × ↥(Finset.univ \ K), 0 ≤ diffPairVec K z idx := by
  rw [topMeasuredSensors_eq_iff_of_injective hz hK]
  constructor
  · intro h idx
    rw [diffPairVec_apply, sub_nonneg]
    exact h idx.1.1 idx.1.2 idx.2.1 (Finset.mem_sdiff.mp idx.2.2).2
  · intro h i hi j hj
    have hjc : j ∈ Finset.univ \ K := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩
    have hidx := h (⟨i, hi⟩, ⟨j, hjc⟩)
    rw [diffPairVec_apply, sub_nonneg] at hidx
    exact hidx

/-- For an injective measurement vector `z` and a subset `K` of cardinality `min p s`,
`topMeasuredSensors z p = K` if and only if `-diffPairVec K z` lies in the nonpositive orthant. -/
theorem topMeasuredSensors_eq_iff_neg_diffPairVec_nonpos {s : ℕ} {z : Fin s → ℝ}
    (hz : Function.Injective z) {p : ℕ} {K : Finset (Fin s)} (hK : K.card = min p s) :
    topMeasuredSensors z p = K ↔
      ∀ idx : ↥K × ↥(Finset.univ \ K), (-diffPairVec K z) idx ≤ 0 := by
  rw [topMeasuredSensors_eq_iff_diffPairVec_nonneg hz hK]
  refine forall_congr' fun idx => ?_
  rw [PiLp.neg_apply, neg_nonpos]

/-- Under independent non-degenerate Gaussian sensor laws and `p ≤ s`, `topMeasuredSensors` almost
surely has cardinality `p` and strictly maximizes the subset sum `∑ i ∈ K, Z i ω` over all
`p`-element sensor subsets. -/
theorem ae_topMeasuredSensors_isUniqueArgmax {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {s p : ℕ} {Z : Fin s → Ω → ℝ} {μ σTilde : Fin s → ℝ}
    (hZ_indep : iIndepFun Z Q)
    (hZ_law : ∀ i, HasLaw (Z i) (gaussianReal (μ i) ⟨σTilde i ^ 2, sq_nonneg _⟩) Q)
    (hσ : ∀ i, 0 < σTilde i) (hp : p ≤ s) :
    ∀ᵐ ω ∂Q,
      (topMeasuredSensors (fun i => Z i ω) p).card = p ∧
        ∀ K : Finset (Fin s), K.card = p → K ≠ topMeasuredSensors (fun i => Z i ω) p →
          ∑ i ∈ K, Z i ω < ∑ i ∈ topMeasuredSensors (fun i => Z i ω) p, Z i ω := by
  filter_upwards [ae_injective_of_iIndepFun_gaussianReal hZ_indep hZ_law hσ] with ω hinj
  refine ⟨by rw [card_topMeasuredSensors, Nat.min_eq_left hp], fun K hK hne => ?_⟩
  exact sum_lt_sum_topMeasuredSensors_of_ne hinj (hK.trans (Nat.min_eq_left hp).symm) hne

end DifferenceVector

/-! ### Conditional Multivariate Gaussian Law and Orthant Probability -/

section ConditionalOrthant

/-- Under independent Gaussian laws `Z_i ~ N(μ_i(h), σ̃_i^2)`, the pairwise difference vector
`diffPairVec K (Z ·)` has multivariate Gaussian law `N(m_K(h), Σ_K)`. -/
theorem hasLaw_diffPairVec {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {d s : ℕ} (sensorPos : Fin s → EuclideanSpace ℝ (Fin d))
    (K : Finset (Fin s)) (h : EuclideanSpace ℝ (Fin d))
    (σTilde : Fin s → ℝ) (Z : Fin s → Ω → ℝ)
    (hZ_indep : iIndepFun Z Q)
    (hZ_law : ∀ i, HasLaw (Z i)
      (gaussianReal (logDistMean sensorPos h i) ⟨σTilde i ^ 2, sq_nonneg _⟩) Q) :
    HasLaw (fun ω => diffPairVec K (fun i => Z i ω))
      (multivariateGaussian (diffPairMean sensorPos K h) (diffPairCov σTilde K)) Q := by
  have hjoint := hasLaw_toLp_of_iIndepFun_gaussianReal hZ_indep hZ_law
  have hfun : (fun ω => diffPairVec K (fun i => Z i ω)) =
      (fun x : EuclideanSpace ℝ (Fin s) => (diffPairMatrix K).toEuclideanLin x + 0) ∘
        fun ω => WithLp.toLp 2 (fun i => Z i ω) := by
    ext ω idx
    simp [diffPairVec_def]
  have hcomp : HasLaw (fun ω => diffPairVec K (fun i => Z i ω))
      ((multivariateGaussian (WithLp.toLp 2 (logDistMean sensorPos h))
        (Matrix.diagonal fun i => σTilde i ^ 2)).map
          fun x => (diffPairMatrix K).toEuclideanLin x + 0) Q := by
    rw [hfun]
    exact (hasLaw_map (by fun_prop)).comp hjoint
  have hmap :
      (multivariateGaussian (WithLp.toLp 2 (logDistMean sensorPos h))
        (Matrix.diagonal fun i => σTilde i ^ 2)).map
          (fun x => (diffPairMatrix K).toEuclideanLin x + 0) =
        multivariateGaussian (diffPairMean sensorPos K h) (diffPairCov σTilde K) := by
    rw [TauCeti.Probability.map_affine_multivariateGaussian
      (WithLp.toLp 2 (logDistMean sensorPos h))
      (Matrix.PosSemidef.diagonal fun i => sq_nonneg (σTilde i)) (diffPairMatrix K) 0,
      add_zero, diffPairMatrix_toEuclideanLin_logDistMean, diffPairMatrix_mul_diag_mul_transpose]
  rwa [hmap] at hcomp

/-- Under independent Gaussian laws `Z_i ~ N(μ_i(h), σ̃_i^2)`, the negated pairwise difference
vector `-diffPairVec K (Z ·)` has multivariate Gaussian law `N(-m_K(h), Σ_K)`. -/
theorem hasLaw_neg_diffPairVec {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {d s : ℕ} (sensorPos : Fin s → EuclideanSpace ℝ (Fin d))
    (K : Finset (Fin s)) (h : EuclideanSpace ℝ (Fin d))
    (σTilde : Fin s → ℝ) (Z : Fin s → Ω → ℝ)
    (hZ_indep : iIndepFun Z Q)
    (hZ_law : ∀ i, HasLaw (Z i)
      (gaussianReal (logDistMean sensorPos h i) ⟨σTilde i ^ 2, sq_nonneg _⟩) Q) :
    HasLaw (fun ω => -diffPairVec K (fun i => Z i ω))
      (multivariateGaussian (-diffPairMean sensorPos K h) (diffPairCov σTilde K)) Q := by
  have hlaw := hasLaw_diffPairVec sensorPos K h σTilde Z hZ_indep hZ_law
  have hfun : (fun ω => -diffPairVec K (fun i => Z i ω)) =
      (fun z : EuclideanSpace ℝ (↥K × ↥(Finset.univ \ K)) => 0 + (-1 : ℝ) • z) ∘
        fun ω => diffPairVec K (fun i => Z i ω) := by
    ext ω idx
    simp
  have hcomp : HasLaw (fun ω => -diffPairVec K (fun i => Z i ω))
      ((multivariateGaussian (diffPairMean sensorPos K h) (diffPairCov σTilde K)).map
        fun z => 0 + (-1 : ℝ) • z) Q := by
    rw [hfun]
    exact (hasLaw_map (by fun_prop)).comp hlaw
  have hmap :
      (multivariateGaussian (diffPairMean sensorPos K h) (diffPairCov σTilde K)).map
        (fun z => 0 + (-1 : ℝ) • z) =
      multivariateGaussian (-diffPairMean sensorPos K h) (diffPairCov σTilde K) := by
    simpa using TauCeti.Probability.map_add_smul_multivariateGaussian
      (diffPairMean sensorPos K h) (posSemidef_diffPairCov σTilde K) 0 (-1)
  rwa [hmap] at hcomp

/-- Under independent Gaussian laws `Z_i ~ N(μ_i(h), σ̃_i^2)` with `0 < σ̃_i`, the probability that
`topMeasuredSensors` selects `closestSensors sensorPos h p` equals the multivariate Gaussian
orthant probability `Φ_{p(s-p)}(0; -m_{K(h)}(h), Σ_{K(h)})`. -/
theorem cond_topMeasuredSensors_eq_gaussianOrthantProb
    {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {d s : ℕ} (sensorPos : Fin s → EuclideanSpace ℝ (Fin d))
    (h : EuclideanSpace ℝ (Fin d)) (p : ℕ)
    (σTilde : Fin s → ℝ) (hσ : ∀ i, 0 < σTilde i) (Z : Fin s → Ω → ℝ)
    (hZ_indep : iIndepFun Z Q)
    (hZ_law : ∀ i, HasLaw (Z i)
      (gaussianReal (logDistMean sensorPos h i) ⟨σTilde i ^ 2, sq_nonneg _⟩) Q) :
    Q.real {ω | topMeasuredSensors (fun i => Z i ω) p = closestSensors sensorPos h p} =
      gaussianOrthantProb
        (-diffPairMean sensorPos (closestSensors sensorPos h p) h)
        (diffPairCov σTilde (closestSensors sensorPos h p))
        0 := by
  set K := closestSensors sensorPos h p
  let O : Set (EuclideanSpace ℝ (↥K × ↥(Finset.univ \ K))) :=
    {u | ∀ idx, u idx ≤ (0 : EuclideanSpace ℝ (↥K × ↥(Finset.univ \ K))) idx}
  have hO_meas : MeasurableSet O := by
    have hO_eq : O = ⋂ idx : ↥K × ↥(Finset.univ \ K),
        {u | u idx ≤ (0 : EuclideanSpace ℝ (↥K × ↥(Finset.univ \ K))) idx} := by
      ext u
      simp [O]
    rw [hO_eq]
    exact MeasurableSet.iInter fun idx =>
      (isClosed_le (PiLp.continuous_apply 2 _ idx) continuous_const).measurableSet
  have hae : ({ω | topMeasuredSensors (fun i => Z i ω) p = K} : Set Ω) =ᵐ[Q]
      (fun ω => -diffPairVec K (fun i => Z i ω)) ⁻¹' O := by
    filter_upwards [ae_injective_of_iIndepFun_gaussianReal hZ_indep hZ_law hσ] with ω hinj
    change topMeasuredSensors (fun i => Z i ω) p = K ↔
      ∀ idx, (-diffPairVec K (fun i => Z i ω)) idx ≤ 0
    exact topMeasuredSensors_eq_iff_neg_diffPairVec_nonpos hinj (card_closestSensors sensorPos h p)
  have hneg := hasLaw_neg_diffPairVec sensorPos K h σTilde Z hZ_indep hZ_law
  rw [measureReal_congr hae, gaussianOrthantProb_def]
  simp only [measureReal_def,
    ← Measure.map_apply_of_aemeasurable hneg.aemeasurable hO_meas, hneg.map_eq, O]

end ConditionalOrthant

/-! ### Top-P Error Probability Under Uniform Prior -/

section UniformPriorError

private lemma ae_mem_of_hasLaw_uniformOfFinset {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSingletonClass α] {P : Measure Ω} {ℓ : Ω → α} {H : Finset α}
    (hH : H.Nonempty) (hℓ : HasLaw ℓ (Measure.uniformOfFinset H) P) :
    ∀ᵐ ω ∂P, ℓ ω ∈ H := by
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_hasLaw_uniformOfFinset hH hℓ
  let ℓ' : Ω → α := hℓ.aemeasurable.mk ℓ
  have hℓ'_meas : Measurable ℓ' := hℓ.aemeasurable.measurable_mk
  have hℓ_ae : ℓ =ᵐ[P] ℓ' := hℓ.aemeasurable.ae_eq_mk
  have hℓ' : HasLaw ℓ' (Measure.uniformOfFinset H) P := hℓ.congr hℓ_ae.symm
  have hsupp : P (ℓ' ⁻¹' (H : Set α)) = 1 := by
    rw [← Measure.map_apply hℓ'_meas H.measurableSet, hℓ'.map_eq, Measure.uniformOfFinset,
      _root_.sum_apply]
    simp only [smul_apply, smul_eq_mul]
    rw [Finset.sum_congr rfl fun a ha => by
      rw [Measure.dirac_apply' a H.measurableSet, Set.indicator_of_mem ha, Pi.one_apply, mul_one]]
    simp [Finset.sum_const, nsmul_eq_mul, ENNReal.mul_inv_cancel, hH.card_ne_zero]
  have hcompl_zero : P {ω | ℓ' ω ∉ H} = 0 := by
    change P (ℓ' ⁻¹' (H : Set α))ᶜ = 0
    rw [prob_compl_eq_one_sub (hℓ'_meas H.measurableSet), hsupp, tsub_self]
  filter_upwards [hℓ_ae, ae_iff.mpr hcompl_zero] with ω hω hωH using hω.symm ▸ hωH

private lemma hasLaw_const_add_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {μ σ : ℝ} {X : Ω → ℝ}
    (hX : HasLaw X (gaussianReal 0 ⟨σ ^ 2, sq_nonneg _⟩) Q) :
    HasLaw (fun ω => μ + X ω) (gaussianReal μ ⟨σ ^ 2, sq_nonneg _⟩) Q := by
  have hmap :
      (gaussianReal 0 ⟨σ ^ 2, sq_nonneg _⟩).map (fun x => μ + 1 * x) =
        gaussianReal μ ⟨σ ^ 2, sq_nonneg _⟩ := by
    refine (TauCeti.Probability.gaussianReal_map_const_add_const_mul
      0 (NNReal.mk (σ ^ 2) (sq_nonneg _)) μ 1).trans ?_
    congr 1
    · simp
    · exact Subtype.ext (by simp)
  have hcomp : HasLaw ((fun x => μ + 1 * x) ∘ X)
      ((gaussianReal 0 ⟨σ ^ 2, sq_nonneg _⟩).map (fun x => μ + 1 * x)) Q :=
    (hasLaw_map (by fun_prop)).comp hX
  rw [hmap] at hcomp
  simpa [Function.comp_def] using hcomp

/-- Under a uniform discrete prior `ℓ ~ uniformOfFinset H` and independent normalized Gaussian
sensor noises `epsTilde_i ~ N(0, σ̃_i^2)` independent of `ℓ`, the top-`p` error probability
`P(\widehat K ≠ K(ℓ))` equals `topPErrorFormula sensorPos H σTilde p`. -/
theorem topPError_normalized {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d s : ℕ} (sensorPos : Fin s → EuclideanSpace ℝ (Fin d))
    (H : Finset (EuclideanSpace ℝ (Fin d))) (hH : H.Nonempty)
    (σTilde : Fin s → ℝ) (p : ℕ)
    (ℓ : Ω → EuclideanSpace ℝ (Fin d)) (tildeZ epsTilde : Fin s → Ω → ℝ)
    (hℓ : HasLaw ℓ (Measure.uniformOfFinset H) P)
    (htildeZ : ∀ i ω, tildeZ i ω = logDistMean sensorPos (ℓ ω) i + epsTilde i ω)
    (hσ : ∀ i, 0 < σTilde i)
    (heps : ∀ i, HasLaw (epsTilde i) (gaussianReal 0 ⟨σTilde i ^ 2, sq_nonneg _⟩) P)
    (heps_indep : iIndepFun epsTilde P)
    (hindep : IndepFun ℓ (fun ω i => epsTilde i ω) P) :
    P.real {ω | topMeasuredSensors (fun i => tildeZ i ω) p ≠ closestSensors sensorPos (ℓ ω) p} =
      topPErrorFormula sensorPos H σTilde p := by
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_hasLaw_uniformOfFinset hH hℓ
  let ℓ' : Ω → EuclideanSpace ℝ (Fin d) := hℓ.aemeasurable.mk ℓ
  have hℓ'_meas : Measurable ℓ' := hℓ.aemeasurable.measurable_mk
  have hℓ_ae : ℓ =ᵐ[P] ℓ' := hℓ.aemeasurable.ae_eq_mk
  let eps' : Fin s → Ω → ℝ := fun i => (heps i).aemeasurable.mk (epsTilde i)
  have heps'_meas : ∀ i, Measurable (eps' i) := fun i => (heps i).aemeasurable.measurable_mk
  have heps_ae : ∀ i, epsTilde i =ᵐ[P] eps' i := fun i => (heps i).aemeasurable.ae_eq_mk
  have heps'_law : ∀ i, HasLaw (eps' i) (gaussianReal 0 ⟨σTilde i ^ 2, sq_nonneg _⟩) P :=
    fun i => (heps i).congr (heps_ae i).symm
  have heps'_indep : iIndepFun eps' P := (iIndepFun_congr heps_ae).mp heps_indep
  -- Measurable fiberwise cones agreeing a.e. with the correct-selection event.
  let Zh' : EuclideanSpace ℝ (Fin d) → Fin s → Ω → ℝ :=
    fun h i ω => logDistMean sensorPos h i + eps' i ω
  let cone : EuclideanSpace ℝ (Fin d) → Set Ω := fun h =>
    {ω | ∀ idx : ↥(closestSensors sensorPos h p) ×
        ↥(Finset.univ \ closestSensors sensorPos h p),
      (-diffPairVec (closestSensors sensorPos h p) (fun i => Zh' h i ω)) idx ≤ 0}
  have hcone_meas : ∀ h, MeasurableSet (cone h) := fun h => by
    have heq : cone h = ⋂ idx : ↥(closestSensors sensorPos h p) ×
        ↥(Finset.univ \ closestSensors sensorPos h p),
        {ω | Zh' h idx.2.1 ω - Zh' h idx.1.1 ω ≤ 0} := by
      ext ω
      simp only [cone, Set.mem_iInter]
      refine forall_congr' fun idx => ?_
      change (-diffPairVec (closestSensors sensorPos h p) (fun i => Zh' h i ω)) idx ≤ 0 ↔
        Zh' h idx.2.1 ω - Zh' h idx.1.1 ω ≤ 0
      rw [PiLp.neg_apply, diffPairVec_apply]
      constructor <;> intro hle <;> linarith
    rw [heq]
    exact MeasurableSet.iInter fun idx => measurableSet_le
      (((heps'_meas idx.2.1).const_add _).sub ((heps'_meas idx.1.1).const_add _))
      measurable_const
  let M : Set Ω := ⋃ h ∈ H, (ℓ' ⁻¹' {h} ∩ cone h)
  have hM_meas : MeasurableSet M :=
    Finset.measurableSet_biUnion H fun h _ =>
      (hℓ'_meas (measurableSet_singleton h)).inter (hcone_meas h)
  have hinj_all : ∀ᵐ ω ∂P, ∀ h ∈ H, Function.Injective (fun i => Zh' h i ω) := by
    refine (ae_ball_iff H.countable_toSet).mpr fun h _ => ?_
    have hZh'_indep : iIndepFun (Zh' h) P :=
      heps'_indep.comp (fun i x => logDistMean sensorPos h i + x) (fun _ => by fun_prop)
    have hZh'_law : ∀ i, HasLaw (Zh' h i)
        (gaussianReal (logDistMean sensorPos h i) ⟨σTilde i ^ 2, sq_nonneg _⟩) P :=
      fun i => hasLaw_const_add_gaussianReal (heps'_law i)
    exact ae_injective_of_iIndepFun_gaussianReal hZh'_indep hZh'_law hσ
  let C : Set Ω :=
    {ω | topMeasuredSensors (fun i => tildeZ i ω) p = closestSensors sensorPos (ℓ ω) p}
  have hCM_ae : C =ᵐ[P] M := by
    filter_upwards [hℓ_ae, ae_mem_of_hasLaw_uniformOfFinset hH hℓ, ae_all_iff.mpr heps_ae,
      hinj_all] with ω hℓω hmem hepsω hinjω
    have hℓ'H : ℓ' ω ∈ H := hℓω ▸ hmem
    have hZeq : (fun i => tildeZ i ω) = fun i => Zh' (ℓ' ω) i ω :=
      funext fun i => by simp [Zh', htildeZ i ω, hℓω, hepsω i]
    have hM_iff : ω ∈ M ↔ ω ∈ cone (ℓ' ω) := by
      simp only [M, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun ⟨h, _, h_eq, hcone⟩ => h_eq ▸ hcone, fun hcone => ⟨ℓ' ω, hℓ'H, rfl, hcone⟩⟩
    change topMeasuredSensors (fun i => tildeZ i ω) p = closestSensors sensorPos (ℓ ω) p ↔
      ω ∈ M
    rw [hZeq, hℓω]
    exact (topMeasuredSensors_eq_iff_neg_diffPairVec_nonpos (hinjω (ℓ' ω) hℓ'H)
      (card_closestSensors sensorPos (ℓ' ω) p)).trans hM_iff.symm
  have hC_null : NullMeasurableSet C P := hM_meas.nullMeasurableSet.congr hCM_ae.symm
  have hcond_prob : ∀ h ∈ H, (P[|ℓ ⁻¹' {h}]).real C =
      gaussianOrthantProb
        (-diffPairMean sensorPos (closestSensors sensorPos h p) h)
        (diffPairCov σTilde (closestSensors sensorPos h p)) 0 := by
    intro h hh
    let Zh : Fin s → Ω → ℝ := fun i ω => logDistMean sensorPos h i + epsTilde i ω
    have heps_cond_indep : iIndepFun epsTilde (P[|ℓ ⁻¹' {h}]) :=
      iIndepFun_cond_of_indepFun hℓ hh hindep heps_indep
    have hZh_indep : iIndepFun Zh (P[|ℓ ⁻¹' {h}]) :=
      heps_cond_indep.comp (fun i x => logDistMean sensorPos h i + x) (fun _ => by fun_prop)
    have hZh_law : ∀ i, HasLaw (Zh i)
        (gaussianReal (logDistMean sensorPos h i) ⟨σTilde i ^ 2, sq_nonneg _⟩)
        (P[|ℓ ⁻¹' {h}]) := fun i =>
      hasLaw_const_add_gaussianReal
        (hasLaw_cond_of_indepFun hℓ hh (heps i)
          (hindep.comp measurable_id (measurable_pi_apply i)))
    have hC_cond : C =ᵐ[P[|ℓ ⁻¹' {h}]]
        {ω | topMeasuredSensors (fun i => Zh i ω) p = closestSensors sensorPos h p} := by
      filter_upwards [ae_eq_of_cond_uniformOfFinset hℓ] with ω hω
      have hZω : (fun i => tildeZ i ω) = fun i => Zh i ω :=
        funext fun i => by simp [Zh, htildeZ i ω, hω]
      change (topMeasuredSensors (fun i => tildeZ i ω) p = closestSensors sensorPos (ℓ ω) p) ↔
        (topMeasuredSensors (fun i => Zh i ω) p = closestSensors sensorPos h p)
      rw [hZω, hω]
    rw [measureReal_congr hC_cond]
    exact cond_topMeasuredSensors_eq_gaussianOrthantProb sensorPos h p σTilde hσ Zh
      hZh_indep hZh_law
  have hcompl_eq :
      {ω | topMeasuredSensors (fun i => tildeZ i ω) p ≠ closestSensors sensorPos (ℓ ω) p} = Cᶜ :=
    rfl
  have hM_compl_real : P.real Mᶜ = 1 - P.real M := by
    rw [measureReal_def, prob_compl_eq_one_sub hM_meas,
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one,
      ← measureReal_def]
  rw [hcompl_eq, measureReal_congr hCM_ae.compl, hM_compl_real, ← measureReal_congr hCM_ae,
    probReal_eq_avg_cond_uniformOfFinset hH hℓ hC_null, topPErrorFormula_def]
  congr 2
  exact Finset.sum_congr rfl hcond_prob

/-- Exact top-`p` error probability for the raw log-distance path-loss RSS measurement model after
per-sensor affine normalization `normalizeRss`. -/
theorem topPError_rawModel {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d s : ℕ} (P0 η σ : Fin s → ℝ) (sensorPos : Fin s → EuclideanSpace ℝ (Fin d))
    (H : Finset (EuclideanSpace ℝ (Fin d))) (hH : H.Nonempty) (p : ℕ)
    (ℓ : Ω → EuclideanSpace ℝ (Fin d)) (z eps : Fin s → Ω → ℝ)
    (hℓ : HasLaw ℓ (Measure.uniformOfFinset H) P)
    (hz : ∀ i ω, z i ω = rawRssMean P0 η sensorPos (ℓ ω) i + eps i ω)
    (hη : ∀ i, 0 < η i) (hσ : ∀ i, 0 < σ i)
    (heps : ∀ i, HasLaw (eps i) (gaussianReal 0 ⟨σ i ^ 2, sq_nonneg _⟩) P)
    (heps_indep : iIndepFun eps P)
    (hindep : IndepFun ℓ (fun ω i => eps i ω) P) :
    P.real {ω | topMeasuredSensors (fun i => normalizeRss (P0 i) (η i) (z i ω)) p ≠
        closestSensors sensorPos (ℓ ω) p} =
      topPErrorFormula sensorPos H (fun i => normalizedNoiseStd (σ i) (η i)) p := by
  let epsTilde : Fin s → Ω → ℝ := fun i ω => eps i ω / η i
  let σTilde : Fin s → ℝ := fun i => normalizedNoiseStd (σ i) (η i)
  have htildeZ : ∀ i ω,
      normalizeRss (P0 i) (η i) (z i ω) =
        logDistMean sensorPos (ℓ ω) i + epsTilde i ω := by
    intro i ω
    have hη_ne : η i ≠ 0 := (hη i).ne'
    simp only [hz i ω, normalizeRss_def, rawRssMean_def, logDistMean_def, epsTilde]
    field_simp
    ring
  have hσTilde : ∀ i, 0 < σTilde i := fun i => by
    change 0 < normalizedNoiseStd (σ i) (η i)
    rw [normalizedNoiseStd_def]
    exact div_pos (hσ i) (hη i)
  have hepsTilde : ∀ i,
      HasLaw (epsTilde i) (gaussianReal 0 ⟨σTilde i ^ 2, sq_nonneg _⟩) P := by
    intro i
    have hfun : epsTilde i = (fun x => 0 + (η i)⁻¹ * x) ∘ eps i := by
      ext ω; simp [epsTilde, div_eq_mul_inv, mul_comm]
    have hmap :
        (gaussianReal 0 ⟨σ i ^ 2, sq_nonneg _⟩).map (fun x => 0 + (η i)⁻¹ * x) =
          gaussianReal 0 ⟨σTilde i ^ 2, sq_nonneg _⟩ := by
      refine (TauCeti.Probability.gaussianReal_map_const_add_const_mul
        0 (NNReal.mk (σ i ^ 2) (sq_nonneg _)) 0 (η i)⁻¹).trans ?_
      congr 1
      · simp
      · exact Subtype.ext
          (by simp [σTilde, normalizedNoiseStd_def, div_eq_mul_inv, mul_pow, mul_comm])
    rw [hfun, ← hmap]
    exact (hasLaw_map (by fun_prop)).comp (heps i)
  have hepsTilde_indep : iIndepFun epsTilde P :=
    heps_indep.comp (fun i x => x / η i) (fun _ => by fun_prop)
  have hindepTilde : IndepFun ℓ (fun ω i => epsTilde i ω) P := by
    have hpi : (fun ω i => epsTilde i ω) =
        (fun v : Fin s → ℝ => fun i => v i / η i) ∘ fun ω i => eps i ω := rfl
    rw [hpi]
    exact hindep.comp measurable_id (by fun_prop)
  exact topPError_normalized sensorPos H hH σTilde p ℓ
    (fun i ω => normalizeRss (P0 i) (η i) (z i ω)) epsTilde hℓ htildeZ hσTilde
    hepsTilde hepsTilde_indep hindepTilde

/-- Top-`p` error probability against any oracle map `K` assigning to each `h ∈ H` a subset of
cardinality `p ≤ s` strictly closer to `h` than its complement. -/
theorem topPError_of_closest_spec {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d s : ℕ} (sensorPos : Fin s → EuclideanSpace ℝ (Fin d))
    (H : Finset (EuclideanSpace ℝ (Fin d))) (hH : H.Nonempty)
    (σTilde : Fin s → ℝ) {p : ℕ} (hp : p ≤ s)
    (K : EuclideanSpace ℝ (Fin d) → Finset (Fin s))
    (hK_card : ∀ h ∈ H, (K h).card = p)
    (hK_lt : ∀ h ∈ H, ∀ i ∈ K h, ∀ j ∉ K h, ‖h - sensorPos i‖ < ‖h - sensorPos j‖)
    (ℓ : Ω → EuclideanSpace ℝ (Fin d)) (tildeZ epsTilde : Fin s → Ω → ℝ)
    (hℓ : HasLaw ℓ (Measure.uniformOfFinset H) P)
    (htildeZ : ∀ i ω, tildeZ i ω = logDistMean sensorPos (ℓ ω) i + epsTilde i ω)
    (hσ : ∀ i, 0 < σTilde i)
    (heps : ∀ i, HasLaw (epsTilde i) (gaussianReal 0 ⟨σTilde i ^ 2, sq_nonneg _⟩) P)
    (heps_indep : iIndepFun epsTilde P)
    (hindep : IndepFun ℓ (fun ω i => epsTilde i ω) P) :
    P.real {ω | topMeasuredSensors (fun i => tildeZ i ω) p ≠ K (ℓ ω)} =
      topPErrorFormula sensorPos H σTilde p := by
  have hK_eq : ∀ h ∈ H, K h = closestSensors sensorPos h p := by
    intro h hh
    have hcard_eq : (closestSensors sensorPos h p).card = (K h).card := by
      rw [card_closestSensors, Nat.min_eq_left hp, hK_card h hh]
    refine Finset.eq_of_subset_of_card_le (fun i hi => ?_) hcard_eq.le
    by_contra hiC
    have hnot : ¬ (closestSensors sensorPos h p ⊆ K h) := fun hsub =>
      hiC (Finset.eq_of_subset_of_card_le hsub hcard_eq.symm.le ▸ hi)
    rcases Finset.not_subset.mp hnot with ⟨j, hjC, hjK⟩
    exact absurd (hK_lt h hh i hi j hjK)
      (not_lt_of_ge (closestSensors_dist_le sensorPos h p hjC hiC))
  have hae : ({ω | topMeasuredSensors (fun i => tildeZ i ω) p ≠ K (ℓ ω)} : Set Ω) =ᵐ[P]
      {ω | topMeasuredSensors (fun i => tildeZ i ω) p ≠ closestSensors sensorPos (ℓ ω) p} := by
    filter_upwards [ae_mem_of_hasLaw_uniformOfFinset hH hℓ] with ω hω
    rw [hK_eq (ℓ ω) hω]
  rw [measureReal_congr hae]
  exact topPError_normalized sensorPos H hH σTilde p ℓ tildeZ epsTilde
    hℓ htildeZ hσ heps heps_indep hindep

/-- Subset-sum maximization form of Theorem 1: for `p ≤ s`, the probability that the true
`p`-closest sensor set `closestSensors sensorPos (ℓ ω) p` fails to strictly maximize
`∑ i ∈ K, tildeZ i ω` over all `p`-element sensor subsets `K ≠ closestSensors sensorPos (ℓ ω) p`
equals `topPErrorFormula sensorPos H σTilde p`. -/
theorem topPError_subsetSumArgmax {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d s : ℕ} (sensorPos : Fin s → EuclideanSpace ℝ (Fin d))
    (H : Finset (EuclideanSpace ℝ (Fin d))) (hH : H.Nonempty)
    (σTilde : Fin s → ℝ) {p : ℕ} (hp : p ≤ s)
    (ℓ : Ω → EuclideanSpace ℝ (Fin d)) (tildeZ epsTilde : Fin s → Ω → ℝ)
    (hℓ : HasLaw ℓ (Measure.uniformOfFinset H) P)
    (htildeZ : ∀ i ω, tildeZ i ω = logDistMean sensorPos (ℓ ω) i + epsTilde i ω)
    (hσ : ∀ i, 0 < σTilde i)
    (heps : ∀ i, HasLaw (epsTilde i) (gaussianReal 0 ⟨σTilde i ^ 2, sq_nonneg _⟩) P)
    (heps_indep : iIndepFun epsTilde P)
    (hindep : IndepFun ℓ (fun ω i => epsTilde i ω) P) :
    P.real {ω | ¬ ∀ K : Finset (Fin s), K.card = p →
        K ≠ closestSensors sensorPos (ℓ ω) p →
          ∑ i ∈ K, tildeZ i ω < ∑ i ∈ closestSensors sensorPos (ℓ ω) p, tildeZ i ω} =
      topPErrorFormula sensorPos H σTilde p := by
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_hasLaw_uniformOfFinset hH hℓ
  let eps' : Fin s → Ω → ℝ := fun i => (heps i).aemeasurable.mk (epsTilde i)
  have heps_ae : ∀ i, epsTilde i =ᵐ[P] eps' i := fun i => (heps i).aemeasurable.ae_eq_mk
  have heps'_law : ∀ i, HasLaw (eps' i) (gaussianReal 0 ⟨σTilde i ^ 2, sq_nonneg _⟩) P :=
    fun i => (heps i).congr (heps_ae i).symm
  have heps'_indep : iIndepFun eps' P := (iIndepFun_congr heps_ae).mp heps_indep
  let Zh' : EuclideanSpace ℝ (Fin d) → Fin s → Ω → ℝ :=
    fun h i ω => logDistMean sensorPos h i + eps' i ω
  have hinj_all : ∀ᵐ ω ∂P, ∀ h ∈ H, Function.Injective (fun i => Zh' h i ω) := by
    refine (ae_ball_iff H.countable_toSet).mpr fun h _ => ?_
    have hZh'_indep : iIndepFun (Zh' h) P :=
      heps'_indep.comp (fun i x => logDistMean sensorPos h i + x) (fun _ => by fun_prop)
    have hZh'_law : ∀ i, HasLaw (Zh' h i)
        (gaussianReal (logDistMean sensorPos h i) ⟨σTilde i ^ 2, sq_nonneg _⟩) P :=
      fun i => hasLaw_const_add_gaussianReal (heps'_law i)
    exact ae_injective_of_iIndepFun_gaussianReal hZh'_indep hZh'_law hσ
  have hae : ({ω | ¬ ∀ K : Finset (Fin s), K.card = p →
        K ≠ closestSensors sensorPos (ℓ ω) p →
          ∑ i ∈ K, tildeZ i ω < ∑ i ∈ closestSensors sensorPos (ℓ ω) p, tildeZ i ω} : Set Ω) =ᵐ[P]
      {ω | topMeasuredSensors (fun i => tildeZ i ω) p ≠ closestSensors sensorPos (ℓ ω) p} := by
    filter_upwards [ae_mem_of_hasLaw_uniformOfFinset hH hℓ, ae_all_iff.mpr heps_ae,
      hinj_all] with ω hmem hepsω hinjω
    have hZeq : (fun i => tildeZ i ω) = fun i => Zh' (ℓ ω) i ω :=
      funext fun i => by simp [Zh', htildeZ i ω, hepsω i]
    have hinj : Function.Injective (fun i => tildeZ i ω) := hZeq ▸ hinjω (ℓ ω) hmem
    set K₀ := closestSensors sensorPos (ℓ ω) p
    set Khat := topMeasuredSensors (fun i => tildeZ i ω) p
    have hK₀_min : K₀.card = min p s := card_closestSensors sensorPos (ℓ ω) p
    have hKhat_card : Khat.card = p := by rw [card_topMeasuredSensors, Nat.min_eq_left hp]
    change (¬ ∀ K : Finset (Fin s), K.card = p → K ≠ K₀ →
        ∑ i ∈ K, tildeZ i ω < ∑ i ∈ K₀, tildeZ i ω) ↔ ¬ (Khat = K₀)
    refine not_congr ⟨fun hall => ?_, fun hEq K hK hne => ?_⟩
    · by_contra hne
      exact absurd (hall Khat hKhat_card hne)
        (not_lt_of_ge (le_sum_topMeasuredSensors (fun i => tildeZ i ω) hK₀_min))
    · rw [← hEq] at hne ⊢
      exact sum_lt_sum_topMeasuredSensors_of_ne hinj (hK.trans (Nat.min_eq_left hp).symm) hne
  rw [measureReal_congr hae]
  exact topPError_normalized sensorPos H hH σTilde p ℓ tildeZ epsTilde
    hℓ htildeZ hσ heps heps_indep hindep

end UniformPriorError

end Papers.arxiv_2604_07020
