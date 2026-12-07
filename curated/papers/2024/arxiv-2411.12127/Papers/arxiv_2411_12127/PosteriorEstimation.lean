module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jesse Friedbaum, Sudarshan Adiga, Ravi
   Tandon, "Fine-Grained Uncertainty Quantification via Collisions", arXiv:2411.12127,
   https://arxiv.org/abs/2411.12127, DOI: https://doi.org/10.1109/tit.2026.3675977. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.StratifiedPairwiseSharpness
public import Papers.arxiv_2411_12127.ContrastiveEstimation

/-!
# Posterior Distribution Estimation, Error Bounds, and PAC Generalization

Measure-theoretic and matrix-analytic formalization of Section 4, Theorem 2,
Theorem 3, Algorithm 2, and Lemma 4 of Friedbaum, Adiga, and Tandon, *"Fine-Grained Uncertainty
Quantification via Collisions"* (`arXiv:2411.12127`):

1. **Calibration vs. posterior accuracy (Section 4.1)**: `IsWellCalibrated`, calibration of
   `posteriorProb D`, calibration of the uninformative constant prior classifier
   `fun _ ↦ classPrior D`, and explicit separation on `nonUniformMeasureThree`.
2. **Expected similarity inversion and Algorithm 2**:
   `empiricalSimVec` (`\eqref{eqn:approx_simvec}`), unbiasedness and Hoeffding concentration,
   `expectedSimVec D x = collisionMatrix D *ᵥ posteriorProb D x` (`\eqref{eqn:collision}`),
   `posteriorProb D x = (collisionMatrix D)⁻¹ *ᵥ expectedSimVec D x` (`\eqref{eqn:linear}`), and
   `estimatePosterior`.
3. **Perturbation stability and Erratum 2**: Varah conditioning of
   `collisionMatrix D`, repaired half-budget perturbation error bound
   `posterior_estimate_error_bound`, and concrete `Fin 2` counterexamples showing necessity of
   the small-perturbation budget and factor of `2`.
4. **Contrastive PAC generalization and Erratum 1**: repaired finite-class and
   covering-number PAC bounds for `contrastiveEmpiricalRisk`, bias/singularity of
   `rawContrastiveEmpiricalRisk`, and concrete `Unif[0, 1]` refutation of the `O(1/n)` rate.

## Main declarations

* `Papers.arxiv_2411_12127.IsWellCalibrated`,
  `Papers.arxiv_2411_12127.isWellCalibrated_posteriorProb`,
  `Papers.arxiv_2411_12127.isWellCalibrated_const_classPrior`,
  `Papers.arxiv_2411_12127.const_classPrior_ne_posteriorProb_nonUniformMeasureThree`.
* `Papers.arxiv_2411_12127.empiricalSimVec`,
  `Papers.arxiv_2411_12127.integral_empiricalSimVec_eq_expectedSimVec`,
  `Papers.arxiv_2411_12127.measureReal_abs_empiricalSimVec_sub_le_ge`,
  `Papers.arxiv_2411_12127.expectedSimVec_eq_collisionMatrix_mulVec`,
  `Papers.arxiv_2411_12127.posteriorProb_eq_inv_collisionMatrix_mulVec`,
  `Papers.arxiv_2411_12127.estimatePosterior`,
  `Papers.arxiv_2411_12127.estimatePosterior_eq_posteriorProb`.
* `Papers.arxiv_2411_12127.collisionMatrix_linftyCondNumber_le`,
  `Papers.arxiv_2411_12127.posterior_estimate_error_bound`,
  `Papers.arxiv_2411_12127.erratum_lemma_error_bound_counterexamples`.
* `Papers.arxiv_2411_12127.contrastive_pac_bound_finite`,
  `Papers.arxiv_2411_12127.contrastive_pac_bound_covering`,
  `Papers.arxiv_2411_12127.erratum_rawContrastiveEmpiricalRisk_singular_and_biased`,
  `Papers.arxiv_2411_12127.erratum_pac_rate_counterexample`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2411.12127`):

* `\label{sec:prior_posteriors}`: `IsWellCalibrated`, `isWellCalibrated_posteriorProb`,
  `isWellCalibrated_const_classPrior`,
  `const_classPrior_ne_posteriorProb_nonUniformMeasureThree`.
* `\label{eqn:approx_simvec}`, `\label{alg:full}`: `empiricalSimVec`,
  `integral_empiricalSimVec_eq_expectedSimVec`, `measureReal_abs_empiricalSimVec_sub_le_ge`,
  `expectedSimVec_eq_collisionMatrix_mulVec`, `isUnit_collisionMatrix_of_isStrictlyRowDiagDominant`,
  `posteriorProb_eq_inv_collisionMatrix_mulVec`, `estimatePosterior`,
  `estimatePosterior_eq_posteriorProb`, `sum_estimatePosterior_eq_one_of_mem_doublyStochastic`.
* `\label{lemma:error_bound}`,
  `\label{app:posterior_error}`: `collisionMatrix_linfty_opNorm_inv_le`,
  `collisionMatrix_linftyCondNumber_le`, `expectedSimVec_ne_zero`,
  `posterior_estimate_error_bound`, `erratum_lemma_error_bound_counterexamples`.
* `\label{thm:PAC}`, `\label{eqn:V_E_risk}`: `contrastive_pac_bound_finite`,
  `contrastive_pac_bound_covering`, `erratum_rawContrastiveEmpiricalRisk_singular_and_biased`,
  `erratum_pac_rate_counterexample`.

## Formalization Notes

1. **Empirical within-class denominator (`\eqref{eqn:V_E_risk}`, line 538) and PAC rate
   (`\label{thm:PAC}`, lines 543–552)**: `\eqref{eqn:V_E_risk}` prints `(n / K)^2 - n` instead of
   `(n / K) * ((n / K) - 1)`, which vanishes at `n = K^2` and becomes negative for `K < n < K^2`
   (`erratum_rawContrastiveEmpiricalRisk_singular_and_biased`). Moreover, `\eqref{eqn:PAC}`
   states a deviation rate `O(K * B_ℓ / √(n^2 - K^2 n)) = O(1 / n)` (and claims `n` need only grow
   faster than `√K`), whereas `n` i.i.d. points yield `Ω(1 / √n)` concentration
   (`erratum_pac_rate_counterexample`). Repaired bounds are given in `contrastive_pac_bound_finite`
   and `contrastive_pac_bound_covering`.
2. **Posterior perturbation bound (`\label{lemma:error_bound}`, lines 758–768) and geometric-series
   index (`\eqref{eqn:inverse_norm}`, line 1086)**: `\eqref{eqn:posterior_error}` omits a
   small-perturbation hypothesis ensuring `‖S⁻¹‖_∞ * ‖Shat - S‖_∞ ≤ 1 / 2` (without which `Shat`
   can be singular or violate the factor-`2` bound; `erratum_lemma_error_bound_counterexamples`),
   and `\eqref{eqn:inverse_norm}` prints `∑_{i=1}^∞ ε^i = 1 / (1 - ε)` instead of `∑_{i=0}^∞ ε^i`.
   The repaired perturbation theorem is proved in `posterior_estimate_error_bound`.
-/

public section
namespace Papers.arxiv_2411_12127

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Matrix

/-! ### Section 4.1: Calibration vs. posterior estimation accuracy -/

section Calibration

variable {X κ : Type*} [MeasurableSpace X] [MeasurableSpace κ]

/-- A probability predictor `M : X → κ → ℝ` is well calibrated under `D` if for every class `k` and
every Borel event `S : Set ℝ` on the predicted confidence `M · k`, the empirical class-`k` event
probability equals the integrated predicted confidence. -/
def IsWellCalibrated (D : Measure (X × κ)) (M : X → κ → ℝ) : Prop :=
  ∀ (k : κ) (S : Set ℝ), MeasurableSet S →
    D.real ({x : X | M x k ∈ S} ×ˢ ({k} : Set κ)) =
      ∫ x in {x : X | M x k ∈ S}, M x k ∂(D.map Prod.fst)

lemma isWellCalibrated_def (D : Measure (X × κ)) (M : X → κ → ℝ) :
    IsWellCalibrated D M =
      (∀ (k : κ) (S : Set ℝ), MeasurableSet S →
        D.real ({x : X | M x k ∈ S} ×ˢ ({k} : Set κ)) =
          ∫ x in {x : X | M x k ∈ S}, M x k ∂(D.map Prod.fst)) := by rfl

/-- The true posterior distribution `posteriorProb D` is always well calibrated. -/
theorem isWellCalibrated_posteriorProb [Fintype κ] [MeasurableSingletonClass κ]
    (D : Measure (X × κ)) [IsFiniteMeasure D] : IsWellCalibrated D (posteriorProb D) :=
  fun k _ hS ↦ (setIntegral_posteriorProb_eq D k (measurable_posteriorProb D k hS)).symm

/-- The uninformative constant classifier outputting `classPrior D` at every input is also well
calibrated. -/
theorem isWellCalibrated_const_classPrior (D : Measure (X × κ))
    [IsProbabilityMeasure D] : IsWellCalibrated D (fun _ : X ↦ classPrior D) := by
  intro k S _
  by_cases hk : classPrior D k ∈ S
  · have hset : {x : X | classPrior D k ∈ S} = Set.univ := Set.eq_univ_of_forall fun _ ↦ hk
    rw [hset, setIntegral_univ, integral_const, probReal_univ, smul_eq_mul, one_mul,
      classPrior_apply]
  · have hset : {x : X | classPrior D k ∈ S} = ∅ := Set.eq_empty_of_forall_notMem fun _ ↦ hk
    rw [hset, Set.empty_prod, measureReal_empty, setIntegral_empty]

/-- Concrete witness on `nonUniformMeasureThree` showing that the constant prior classifier is well
calibrated yet fails to recover `posteriorProb nonUniformMeasureThree`. -/
theorem const_classPrior_ne_posteriorProb_nonUniformMeasureThree :
    IsWellCalibrated nonUniformMeasureThree (fun _ : Fin 3 ↦ classPrior nonUniformMeasureThree) ∧
      (fun _ : Fin 3 ↦ classPrior nonUniformMeasureThree) 0 0 ≠
        posteriorProb nonUniformMeasureThree 0 0 := by
  have hπ_pos : ∀ k : Fin 3, 0 < nonUniformPriorThree k := fun k ↦ by fin_cases k <;> norm_num
  have hπ_nn : ∀ k : Fin 3, 0 ≤ nonUniformPriorThree k := fun k ↦ (hπ_pos k).le
  have hπ_sum : ∑ k : Fin 3, nonUniformPriorThree k = 1 := by
    simp [Fin.sum_univ_three]; norm_num
  have hf_meas : ∀ k : Fin 3, Measurable (nonUniformDensFinThree k) := fun _ ↦ .of_discrete
  have hf_nn : ∀ (k x : Fin 3), 0 ≤ nonUniformDensFinThree k x := fun k x ↦ by
    fin_cases k <;> fin_cases x <;> simp <;> norm_num
  have hf_int : ∀ k : Fin 3, ∫ x, nonUniformDensFinThree k x ∂Measure.count = 1 := fun k ↦ by
    rw [integral_count]
    fin_cases k <;> simp [Fin.sum_univ_three] <;> norm_num
  have hprob : IsProbabilityMeasure nonUniformMeasureThree := by
    rw [nonUniformMeasureThree_def]
    exact isProbabilityMeasure_mixtureJointMeasure hπ_nn hπ_sum hf_nn hf_int
  refine ⟨isWellCalibrated_const_classPrior nonUniformMeasureThree, ?_⟩
  have hprior0 : classPrior nonUniformMeasureThree 0 = 1 / 2 := by
    rw [nonUniformMeasureThree_def, classPrior_mixtureJointMeasure (hπ_nn 0) (hf_nn 0) (hf_int 0)]
    norm_num
  have hpost0 : posteriorProb nonUniformMeasureThree 0 0 = 7 / 8 := by
    have hae := posteriorProb_mixtureJointMeasure_ae_eq (μ := Measure.count)
      hπ_nn hπ_sum hf_meas hf_nn hf_int 0
    have hpos_marg :
        0 < ((mixtureJointMeasure Measure.count nonUniformPriorThree nonUniformDensFinThree).map
          Prod.fst) {0} := by
      rw [map_fst_mixtureJointMeasure hπ_nn hf_meas hf_nn,
        withDensity_apply _ (measurableSet_singleton 0), lintegral_singleton]
      refine ENNReal.mul_pos (ENNReal.ofReal_pos.mpr ?_).ne' (by simp)
      rw [bayesMarginalDensity_apply, Fin.sum_univ_three]
      simp
      norm_num
    have h0_eq : posteriorProb nonUniformMeasureThree 0 0 =
        bayesPosterior nonUniformPriorThree nonUniformDensFinThree 0 0 := by
      by_contra hne
      have hle : ((mixtureJointMeasure Measure.count nonUniformPriorThree
          nonUniformDensFinThree).map Prod.fst) {0} ≤
          ((mixtureJointMeasure Measure.count nonUniformPriorThree
            nonUniformDensFinThree).map Prod.fst)
            {x | posteriorProb nonUniformMeasureThree x 0 ≠
              bayesPosterior nonUniformPriorThree nonUniformDensFinThree 0 x} :=
        measure_mono fun x hx ↦ by rw [Set.mem_singleton_iff.mp hx]; exact hne
      rw [nonUniformMeasureThree_def] at hle
      rw [ae_iff.mp hae, nonpos_iff_eq_zero] at hle
      exact hpos_marg.ne' hle
    rw [h0_eq, bayesPosterior_apply, bayesDiscriminant_apply, bayesMarginalDensity_apply,
      Fin.sum_univ_three]
    simp
    norm_num
  change classPrior nonUniformMeasureThree 0 ≠ posteriorProb nonUniformMeasureThree 0 0
  rw [hprior0, hpost0]
  norm_num

end Calibration

/-! ### Section 4.2: Expected similarity estimation, Theorem 3, and Algorithm 2 -/

section ExpectedSimilarityInversion

/-- Empirical class-conditional expected similarity vector `qhat(x)` averaging `m` validation
comparisons per class (`\eqref{eqn:approx_simvec}`). -/
noncomputable def empiricalSimVec {X κ : Type*} (m : ℕ) (V : X × X → ℝ)
    (S : κ × Fin m → X) (x : X) (i : κ) : ℝ :=
  (m : ℝ)⁻¹ * ∑ r : Fin m, V (x, S (i, r))

lemma empiricalSimVec_def {X κ : Type*} (m : ℕ) (V : X × X → ℝ) (S : κ × Fin m → X)
    (x : X) (i : κ) :
    empiricalSimVec m V S x i = (m : ℝ)⁻¹ * ∑ r : Fin m, V (x, S (i, r)) := by rfl

@[simp, grind =] lemma empiricalSimVec_apply {X κ : Type*} (m : ℕ) (V : X × X → ℝ)
    (S : κ × Fin m → X) (x : X) (i : κ) :
    empiricalSimVec m V S x i = (m : ℝ)⁻¹ * ∑ r : Fin m, V (x, S (i, r)) := by rfl

/-- Exact unbiasedness of `empiricalSimVec m (posteriorSim D)` for `expectedSimVec D x i`. -/
theorem integral_empiricalSimVec_eq_expectedSimVec {X κ : Type*} [MeasurableSpace X]
    [MeasurableSpace κ] [Fintype κ] (D : Measure (X × κ)) [IsFiniteMeasure D]
    (hpos : ∀ k : κ, 0 < classPrior D k) {m : ℕ} (hm : 1 ≤ m) (x : X) (i : κ) :
    ∫ S, empiricalSimVec m (fun p : X × X ↦ posteriorSim D p.1 p.2) S x i
        ∂stratifiedSampleMeasure (classCondMeasure D) m = expectedSimVec D x i := by
  have hprob : ∀ k, IsProbabilityMeasure (classCondMeasure D k) := fun k ↦
    isProbabilityMeasure_classCondMeasure D (hpos k)
  have hm_meas : Measurable (fun y : X ↦ posteriorSim D x y) :=
    (measurable_posteriorSim D).comp (measurable_const.prodMk measurable_id)
  have hne : Nonempty κ := ⟨i⟩
  have hint : ∀ r : Fin m, Integrable (fun S : κ × Fin m → X ↦ posteriorSim D x (S (i, r)))
      (stratifiedSampleMeasure (classCondMeasure D) m) := fun r ↦
    Integrable.of_bound (hm_meas.comp (measurable_pi_apply (i, r))).aestronglyMeasurable 1
      (ae_of_all _ fun S ↦ by
        rw [Real.norm_of_nonneg (posteriorSim_nonneg D x _)]
        exact posteriorSim_le_one D x _)
  have heq : ∀ r : Fin m, ∫ S, posteriorSim D x (S (i, r))
      ∂stratifiedSampleMeasure (classCondMeasure D) m = expectedSimVec D x i := fun r ↦ by
    have hmap := integral_map (μ := stratifiedSampleMeasure (classCondMeasure D) m)
      (measurable_pi_apply (i, r)).aemeasurable hm_meas.aestronglyMeasurable
    rw [map_eval_stratifiedSampleMeasure (classCondMeasure D) (i, r), ← expectedSimVec_apply]
      at hmap
    exact hmap.symm
  simp_rw [empiricalSimVec_apply]
  rw [integral_const_mul, integral_finsetSum Finset.univ fun r _ ↦ hint r]
  simp_rw [heq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hm_ne]

/-- Non-asymptotic Hoeffding confidence bound for `empiricalSimVec m V S x i` whenever `V (x, ·)`
is measurable and `[0, 1]`-valued. -/
theorem measureReal_abs_empiricalSimVec_sub_le_ge {X κ : Type*} [MeasurableSpace X]
    [MeasurableSpace κ] [Fintype κ] (D : Measure (X × κ)) [IsFiniteMeasure D]
    (hpos : ∀ k : κ, 0 < classPrior D k) {m : ℕ} (hm : 1 ≤ m) {V : X × X → ℝ}
    (hV_meas : Measurable V) (hV_bdd : ∀ y₁ y₂, V (y₁, y₂) ∈ Set.Icc 0 1)
    (x : X) (i : κ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (stratifiedSampleMeasure (classCondMeasure D) m).real
      {S | |empiricalSimVec m V S x i - ∫ y, V (x, y) ∂classCondMeasure D i| ≤
        √(Real.log (2 / δ) / (2 * (m : ℝ)))} := by
  have hprob : ∀ k, IsProbabilityMeasure (classCondMeasure D k) := fun k ↦
    isProbabilityMeasure_classCondMeasure D (hpos k)
  let P : Measure (κ × Fin m → X) := stratifiedSampleMeasure (classCondMeasure D) m
  let Z : Fin m → (κ × Fin m → X) → ℝ := fun r S ↦ V (x, S (i, r))
  have hVx_meas : Measurable (fun y : X ↦ V (x, y)) :=
    hV_meas.comp (measurable_const.prodMk measurable_id)
  have hZ_meas : ∀ r : Fin m, Measurable (Z r) := fun r ↦
    hVx_meas.comp (measurable_pi_apply (i, r))
  have hindep : iIndepFun Z P := by
    have hpi : iIndepFun (fun (p : κ × Fin m) (S : κ × Fin m → X) ↦ S p) P := by
      dsimp only [P]
      rw [stratifiedSampleMeasure_def]
      exact iIndepFun_pi (μ := fun p : κ × Fin m ↦ classCondMeasure D p.1) fun _ ↦ aemeasurable_id
    have hcomp := hpi.comp (fun (p : κ × Fin m) (y : X) ↦ V (x, y)) fun _ ↦ hVx_meas
    exact hcomp.precomp fun r₁ r₂ h ↦ (Prod.ext_iff.mp h).2
  have hmap : ∀ r : Fin m, P.map (fun S : κ × Fin m → X ↦ S (i, r)) = classCondMeasure D i :=
    fun r ↦ map_eval_stratifiedSampleMeasure (classCondMeasure D) (i, r)
  have hZ_int : ∀ r : Fin m, ∫ S, Z r S ∂P = ∫ y, V (x, y) ∂classCondMeasure D i := fun r ↦ by
    change ∫ S, V (x, S (i, r)) ∂P = _
    exact (integral_map (measurable_pi_apply (i, r)).aemeasurable
      hVx_meas.aestronglyMeasurable).symm.trans (by rw [hmap r])
  have hZ_bdd : ∀ r : Fin m, ∀ᵐ S ∂P, Z r S ∈ Set.Icc (0 : ℝ) 1 := fun r ↦
    ae_of_all P fun S ↦ hV_bdd x (S (i, r))
  have hsum_pos : (0 : ℝ) < ∑ _ : Fin m, (1 - 0) ^ 2 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sub_zero,
      one_pow, mul_one]
    exact Nat.cast_pos.mpr (by omega)
  let t : ℝ := √(Real.log (2 / δ) / (2 * (m : ℝ)))
  have hlog_nn : 0 ≤ Real.log (2 / δ) := Real.log_nonneg ((one_le_div hδ).mpr (by linarith))
  have ht_nn : 0 ≤ t := Real.sqrt_nonneg _
  have hhoef := measureReal_abs_mean_sub_mean_integral_ge_le_hoeffding
    (by omega : 0 < m) hindep hZ_meas hZ_bdd hsum_pos ht_nn
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hset_eq : {S : κ × Fin m → X |
      t ≤ |((m : ℝ)⁻¹ * ∑ r, Z r S) - ((m : ℝ)⁻¹ * ∑ r, ∫ S', Z r S' ∂P)|} =
      {S | t ≤ |empiricalSimVec m V S x i - ∫ y, V (x, y) ∂classCondMeasure D i|} := by
    ext S
    simp only [Set.mem_ofPred_eq, empiricalSimVec_apply, hZ_int, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [inv_mul_cancel_left₀ hm_ne]
  rw [hset_eq] at hhoef
  have hexp_eq : 2 * Real.exp (-2 * (m : ℝ) ^ 2 * t ^ 2 / ∑ _ : Fin m, (1 - 0) ^ 2) = δ := by
    have hsum_eq : (∑ _ : Fin m, ((1 : ℝ) - 0) ^ 2) = (m : ℝ) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sub_zero,
        one_pow, mul_one]
    have harg : -2 * (m : ℝ) ^ 2 * t ^ 2 / ∑ _ : Fin m, ((1 : ℝ) - 0) ^ 2 = -Real.log (2 / δ) := by
      rw [hsum_eq]; dsimp [t]
      rw [Real.sq_sqrt (div_nonneg hlog_nn (by positivity))]; field_simp
    rw [harg, Real.exp_neg, Real.exp_log (div_pos zero_lt_two hδ)]; field_simp
  have huniv : (Set.univ : Set (κ × Fin m → X)) ⊆
      {S | |empiricalSimVec m V S x i - ∫ y, V (x, y) ∂classCondMeasure D i| ≤ t} ∪
      {S | t ≤ |empiricalSimVec m V S x i - ∫ y, V (x, y) ∂classCondMeasure D i|} :=
    fun S _ ↦ (le_total _ t).elim Or.inl Or.inr
  have hun : 1 ≤
      P.real {S | |empiricalSimVec m V S x i - ∫ y, V (x, y) ∂classCondMeasure D i| ≤ t} +
      P.real {S | t ≤ |empiricalSimVec m V S x i - ∫ y, V (x, y) ∂classCondMeasure D i|} :=
    (probReal_univ (μ := P)).symm.le.trans
      ((measureReal_mono huniv).trans (measureReal_union_le _ _))
  linarith [hhoef.trans_eq hexp_eq]

section TheoremThree

variable {X κ : Type*} [MeasurableSpace X] [MeasurableSpace κ] [Fintype κ]

/-- Coordinate expansion of Theorem 3 (`\eqref{eqn:systemofeq}`):
`q_i(x) = ∑ j, S_{i, j} * y_j(x)`. -/
theorem expectedSimVec_apply_eq_sum (D : Measure (X × κ)) (x : X) (i : κ) :
    expectedSimVec D x i = ∑ j : κ, collisionMatrix D i j * posteriorProb D x j := by
  rw [expectedSimVec_apply]
  simp_rw [posteriorSim_apply, mul_comm (posteriorProb D x _)]
  rw [integral_finsetSum (f := fun j y ↦ posteriorProb D y j * posteriorProb D x j) Finset.univ
    fun j _ ↦ (integrable_posteriorProb D (classCondMeasure D i) j).mul_const (posteriorProb D x j)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_mul_const, collisionMatrix_apply, mul_comm]

/-- **Theorem 3 (Linear relation `q(x) = S y(x)`, `\eqref{eqn:collision}`)**: for every feature
vector `x : X`, the expected similarity score vector `expectedSimVec D x` equals
`collisionMatrix D *ᵥ posteriorProb D x`. -/
theorem expectedSimVec_eq_collisionMatrix_mulVec (D : Measure (X × κ)) (x : X) :
    expectedSimVec D x = collisionMatrix D *ᵥ posteriorProb D x := by
  ext i
  rw [expectedSimVec_apply_eq_sum, Matrix.mulVec, dotProduct]

/-- Whenever `collisionMatrix D` is strictly row diagonally dominant, it is invertible (`IsUnit`).
-/
theorem isUnit_collisionMatrix_of_isStrictlyRowDiagDominant [DecidableEq κ]
    (D : Measure (X × κ)) (hstrict : (collisionMatrix D).IsStrictlyRowDiagDominant) :
    IsUnit (collisionMatrix D) :=
  hstrict.isUnit

/-- **Theorem 3 (Posterior inversion `y(x) = S⁻¹ q(x)`, `\eqref{eqn:linear}`)**: when
`collisionMatrix D` is strictly row diagonally dominant, the true posterior distribution is
recovered linearly by `(collisionMatrix D)⁻¹ *ᵥ expectedSimVec D x`. -/
theorem posteriorProb_eq_inv_collisionMatrix_mulVec [DecidableEq κ] (D : Measure (X × κ))
    (hstrict : (collisionMatrix D).IsStrictlyRowDiagDominant) (x : X) :
    posteriorProb D x = (collisionMatrix D)⁻¹ *ᵥ expectedSimVec D x := by
  have hunit := isUnit_collisionMatrix_of_isStrictlyRowDiagDominant D hstrict
  rw [expectedSimVec_eq_collisionMatrix_mulVec, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit), Matrix.one_mulVec]

end TheoremThree

/-- Algorithm 2 posterior estimator `yhat(x) = Shat⁻¹ *ᵥ qhat`. -/
noncomputable def estimatePosterior {κ : Type*} [Fintype κ] [DecidableEq κ]
    (Shat : Matrix κ κ ℝ) (qhat : κ → ℝ) : κ → ℝ :=
  Shat⁻¹ *ᵥ qhat

lemma estimatePosterior_def {κ : Type*} [Fintype κ] [DecidableEq κ]
    (Shat : Matrix κ κ ℝ) (qhat : κ → ℝ) :
    estimatePosterior Shat qhat = Shat⁻¹ *ᵥ qhat := by rfl

@[simp, grind =] lemma estimatePosterior_apply {κ : Type*} [Fintype κ] [DecidableEq κ]
    (Shat : Matrix κ κ ℝ) (qhat : κ → ℝ) (j : κ) :
    estimatePosterior Shat qhat j = ∑ i : κ, Shat⁻¹ j i * qhat i := by rfl

/-- Exact consistency of Algorithm 2 when `Shat = collisionMatrix D` and
`qhat = expectedSimVec D x`. -/
theorem estimatePosterior_eq_posteriorProb {X κ : Type*} [MeasurableSpace X] [MeasurableSpace κ]
    [Fintype κ] [DecidableEq κ] (D : Measure (X × κ))
    (hstrict : (collisionMatrix D).IsStrictlyRowDiagDominant) (x : X) :
    estimatePosterior (collisionMatrix D) (expectedSimVec D x) = posteriorProb D x :=
  (posteriorProb_eq_inv_collisionMatrix_mulVec D hstrict x).symm

/-- Whenever `Shat` is doubly stochastic and invertible and `qhat` sums to `1`, the entries of
`estimatePosterior Shat qhat` sum to `1`. -/
theorem sum_estimatePosterior_eq_one_of_mem_doublyStochastic {κ : Type*} [Fintype κ]
    [DecidableEq κ] {Shat : Matrix κ κ ℝ} (hS : Shat ∈ doublyStochastic ℝ κ)
    (hunit : IsUnit Shat) {qhat : κ → ℝ} (hq : ∑ i : κ, qhat i = 1) :
    ∑ j : κ, estimatePosterior Shat qhat j = 1 := by
  have hmul : Shat *ᵥ estimatePosterior Shat qhat = qhat := by
    rw [estimatePosterior_def, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit), Matrix.one_mulVec]
  have hcol : ∀ j : κ, ∑ i : κ, Shat i j = 1 := by
    intro j
    have htr := Matrix.sum_row_of_mem_rowStochastic
      (Matrix.transpose_mem_rowStochastic_iff_mem_colStochastic.mpr
        (mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic.mp hS).2) j
    simpa [Matrix.transpose_apply] using htr
  calc
    ∑ j : κ, estimatePosterior Shat qhat j
        = ∑ j : κ, (∑ i : κ, Shat i j) * estimatePosterior Shat qhat j := by
          simp_rw [hcol, one_mul]
    _ = ∑ i : κ, ∑ j : κ, Shat i j * estimatePosterior Shat qhat j := by
          simp_rw [Finset.sum_mul]; exact Finset.sum_comm
    _ = ∑ i : κ, (Shat *ᵥ estimatePosterior Shat qhat) i := rfl
    _ = 1 := by rw [hmul, hq]

end ExpectedSimilarityInversion

/-! ### Section 4.2 & Appendix 6.1.3: Conditioning, repaired Lemma 4, and Erratum 2 -/

section PosteriorPerturbation

open scoped Matrix.Norms.Operator

section VarahAndRepairedBound

variable {X κ : Type*} [MeasurableSpace X] [MeasurableSpace κ] [Fintype κ] [DecidableEq κ]

/-- Sharp `ℓ_∞` inverse operator-norm bound `‖(collisionMatrix D)⁻¹‖ ≤ (1 + ε) / (1 - ε)` for a
diagonally dominant collision matrix with dominance factor `ε ∈ [0, 1)`. -/
theorem collisionMatrix_linfty_opNorm_inv_le (D : Measure (X × κ)) [IsProbabilityMeasure D]
    (hpos : ∀ k : κ, 0 < classPrior D k) {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    (hdom : ∀ i : κ, (collisionMatrix D).offDiagRowSum i ≤ ε * collisionMatrix D i i) :
    ‖(collisionMatrix D)⁻¹‖ ≤ (1 + ε) / (1 - ε) :=
  Matrix.linfty_opNorm_inv_le_of_rowStochastic_diagDom
    (collisionMatrix_mem_rowStochastic D hpos) hε₀ hε₁ hdom

/-- Sharp `ℓ_∞` condition-number bound `(collisionMatrix D).linftyCondNumber ≤ (1 + ε) / (1 - ε)`.
-/
theorem collisionMatrix_linftyCondNumber_le (D : Measure (X × κ)) [IsProbabilityMeasure D]
    (hpos : ∀ k : κ, 0 < classPrior D k) {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    (hdom : ∀ i : κ, (collisionMatrix D).offDiagRowSum i ≤ ε * collisionMatrix D i i) :
    (collisionMatrix D).linftyCondNumber ≤ (1 + ε) / (1 - ε) :=
  Matrix.linftyCondNumber_le_of_rowStochastic_diagDom
    (collisionMatrix_mem_rowStochastic D hpos) hε₀ hε₁ hdom

/-- Under strict row diagonal dominance of `collisionMatrix D`, the expected similarity vector
`expectedSimVec D x` is nonzero for every `x : X`. -/
theorem expectedSimVec_ne_zero (D : Measure (X × κ)) [IsProbabilityMeasure D]
    (hstrict : (collisionMatrix D).IsStrictlyRowDiagDominant) (x : X) :
    expectedSimVec D x ≠ 0 := by
  intro h0
  have hy := posteriorProb_eq_inv_collisionMatrix_mulVec D hstrict x
  rw [h0, Matrix.mulVec_zero] at hy
  have hne : Nonempty κ := by
    by_contra h
    rw [not_nonempty_iff] at h
    have hemp : (Set.univ : Set (X × κ)) = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun ⟨_, k⟩ _ ↦ IsEmpty.false k
    exact zero_ne_one ((measure_empty (μ := D)).symm.trans (hemp ▸ measure_univ))
  have hsum := sum_posteriorProb_eq_one D x
  rw [hy] at hsum
  simp at hsum

/-- **Repaired Lemma 4**: if `collisionMatrix D` has dominance factor
`ε ∈ [0, 1)` and `Shat` lies within the half-budget regime
`((1 + ε) / (1 - ε)) * ‖Shat - collisionMatrix D‖ ≤ 1 / 2`, then `Shat` is invertible and the
Algorithm 2 posterior estimate satisfies
`‖estimatePosterior Shat qhat - posteriorProb D x‖ ≤ 2 * ((1 + ε) / (1 - ε)) *`
`(‖Shat - S‖ + ‖qhat - q(x)‖ / ‖q(x)‖)`. -/
theorem posterior_estimate_error_bound (D : Measure (X × κ)) [IsProbabilityMeasure D]
    (hpos : ∀ k : κ, 0 < classPrior D k) {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    (hdom : ∀ i : κ, (collisionMatrix D).offDiagRowSum i ≤ ε * collisionMatrix D i i)
    {Shat : Matrix κ κ ℝ} (hbudget : ((1 + ε) / (1 - ε)) * ‖Shat - collisionMatrix D‖ ≤ 1 / 2)
    (qhat : κ → ℝ) (x : X) :
    IsUnit Shat ∧
      ‖estimatePosterior Shat qhat - posteriorProb D x‖ ≤
        2 * ((1 + ε) / (1 - ε)) *
          (‖Shat - collisionMatrix D‖ +
            ‖qhat - expectedSimVec D x‖ / ‖expectedSimVec D x‖) := by
  have hstoch := collisionMatrix_mem_rowStochastic D hpos
  have hstrict : (collisionMatrix D).IsStrictlyRowDiagDominant := fun i ↦ by
    have hdiag : 0 < collisionMatrix D i i := by
      have h1 : 1 ≤ (1 + ε) * collisionMatrix D i i :=
        (Matrix.rowStochastic_offDiagRowSum_le_mul_diag_iff hstoch ε i).mp (hdom i)
      exact lt_of_le_of_ne (collisionMatrix_nonneg D i i) fun h0 ↦ by
        rw [← h0, mul_zero] at h1; linarith
    rw [Real.norm_eq_abs, abs_of_nonneg hdiag.le]
    exact (hdom i).trans_lt (mul_lt_of_lt_one_left hdiag hε₁)
  have hShat_unit : IsUnit Shat :=
    (Matrix.isUnit_and_norm_sub_le_rowStochastic_diagDom
      (xhat := estimatePosterior Shat qhat) hstoch hε₀ hε₁ hdom hbudget
      (expectedSimVec_eq_collisionMatrix_mulVec D x).symm rfl).1
  have hmul_hat : Shat *ᵥ estimatePosterior Shat qhat = qhat := by
    rw [estimatePosterior_def, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hShat_unit), Matrix.one_mulVec]
  have hy_le : ‖posteriorProb D x‖ ≤ 1 :=
    (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k ↦ by
      rw [Real.norm_of_nonneg (posteriorProb_nonneg D x k)]
      exact posteriorProb_le_one D x k
  exact Matrix.isUnit_and_norm_sub_le_rel_rowStochastic_diagDom hstoch hε₀ hε₁ hdom hbudget
    (expectedSimVec_eq_collisionMatrix_mulVec D x).symm hmul_hat
    (expectedSimVec_ne_zero D hstrict x) hy_le

end VarahAndRepairedBound

/-- **Erratum 2 counterexample**: on a genuine uniform-prior 2-class
zero-noise joint distribution `D` on `Fin 2 × Fin 2` whose collision matrix is `S = 1` (`ε = 0`)
and `y(0) = q(0) = ![1, 0]`:
1. `Shat₁ = diagonal ![0, 1]` (`‖Shat₁ - S‖ = 1`) is singular (`¬ IsUnit Shat₁`).
2. `Shat₂ = diagonal ![1 / 2, 1]` (`‖Shat₂ - S‖ = 1 / 2`, inside the half-budget) violates the
   unguarded `κ_∞(S)` bound without the factor of `2`.
3. `Shat₃ = diagonal ![1 / 4, 1]` (`‖Shat₃ - S‖ = 3 / 4`, outside the half-budget) violates
   `\eqref{eqn:posterior_error}` with `‖yhat₃ - y‖ = 3 > 3 / 2`. -/
theorem erratum_lemma_error_bound_counterexamples :
    let π : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let f : Fin 2 → Fin 2 → ℝ := Matrix.of fun k x : Fin 2 ↦ if k = x then 1 else 0
    let D : Measure (Fin 2 × Fin 2) := mixtureJointMeasure Measure.count π f
    let S := collisionMatrix D
    let y := posteriorProb D 0
    let q := expectedSimVec D 0
    let Shat₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, 1]
    let Shat₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 2, 1]
    let Shat₃ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 4, 1]
    IsProbabilityMeasure D ∧ S = 1 ∧ y = ![1, 0] ∧ q = ![1, 0] ∧
      (∀ i, S.offDiagRowSum i ≤ (0 : ℝ) * S i i) ∧
      (¬ IsUnit Shat₁ ∧ ‖Shat₁ - S‖ = 1) ∧
      (S.linftyCondNumber * (‖Shat₂ - S‖ + ‖q - q‖ / ‖q‖) <
        ‖estimatePosterior Shat₂ q - y‖) ∧
      (2 * ((1 + (0 : ℝ)) / (1 - 0)) * (‖Shat₃ - S‖ + ‖q - q‖ / ‖q‖) <
        ‖estimatePosterior Shat₃ q - y‖) := by
  dsimp only
  set π : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  set f : Fin 2 → Fin 2 → ℝ := Matrix.of fun k x : Fin 2 ↦ if k = x then 1 else 0
  set D : Measure (Fin 2 × Fin 2) := mixtureJointMeasure Measure.count π f
  set S := collisionMatrix D
  set y := posteriorProb D 0
  set q := expectedSimVec D 0
  set Shat₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, 1]
  set Shat₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 2, 1]
  set Shat₃ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 4, 1]
  have hπ_pos : ∀ k : Fin 2, 0 < π k := fun k ↦ by fin_cases k <;> norm_num [π]
  have hπ_nn : ∀ k : Fin 2, 0 ≤ π k := fun k ↦ (hπ_pos k).le
  have hπ_sum : ∑ k : Fin 2, π k = 1 := by simp [π, Fin.sum_univ_two]; norm_num
  have hf_meas : ∀ k : Fin 2, Measurable (f k) := fun _ ↦ .of_discrete
  have hf_nn : ∀ (k x : Fin 2), 0 ≤ f k x := fun k x ↦ by fin_cases k <;> fin_cases x <;> simp [f]
  have hf_int : ∀ k : Fin 2, ∫ x, f k x ∂Measure.count = 1 := fun k ↦ by
    rw [integral_count]; fin_cases k <;> simp [f]
  have hprob : IsProbabilityMeasure D :=
    isProbabilityMeasure_mixtureJointMeasure hπ_nn hπ_sum hf_nn hf_int
  have hS_eq : S = 1 := by
    ext i j
    change collisionMatrix D i j = _
    rw [collisionMatrix_mixtureJointMeasure hπ_pos hπ_sum hf_meas hf_nn hf_int i j, integral_count]
    fin_cases i <;> fin_cases j <;> simp [π, f, Fin.sum_univ_two]
  have hy_eq : y = ![1, 0] := by
    have hae := posteriorProb_mixtureJointMeasure_ae_eq (μ := Measure.count)
      hπ_nn hπ_sum hf_meas hf_nn hf_int
    have hpos0 : 0 < (D.map Prod.fst) {0} := by
      rw [map_fst_mixtureJointMeasure hπ_nn hf_meas hf_nn,
        withDensity_apply _ (measurableSet_singleton 0), lintegral_singleton]
      refine ENNReal.mul_pos (ENNReal.ofReal_pos.mpr ?_).ne' (by simp)
      rw [bayesMarginalDensity_apply, Fin.sum_univ_two, bayesDiscriminant_apply,
        bayesDiscriminant_apply]
      simp [π, f]
    ext k
    have hk : posteriorProb D 0 k = bayesPosterior π f k 0 := by
      by_contra hne
      have hle : (D.map Prod.fst) {0} ≤
          (D.map Prod.fst) {x | posteriorProb D x k ≠ bayesPosterior π f k x} :=
        measure_mono fun x hx ↦ by rw [Set.mem_singleton_iff.mp hx]; exact hne
      rw [ae_iff.mp (hae k), nonpos_iff_eq_zero] at hle
      exact hpos0.ne' hle
    change posteriorProb D 0 k = _
    rw [hk, bayesPosterior_apply, bayesDiscriminant_apply, bayesMarginalDensity_apply,
      Fin.sum_univ_two, bayesDiscriminant_apply, bayesDiscriminant_apply]
    fin_cases k <;> simp [π, f]
  have hq_eq : q = ![1, 0] := by
    change expectedSimVec D 0 = _
    rw [expectedSimVec_eq_collisionMatrix_mulVec]
    change S *ᵥ y = _
    rw [hS_eq, Matrix.one_mulVec, hy_eq]
  have hw := Matrix.perturbed_mulVec_budget_witness_fin_two
  obtain ⟨⟨_, hS_dom⟩, hW1, ⟨_, hShat₂_mul, _, hW2_lt⟩, ⟨hShat₃_mul, _, hW3_lt⟩⟩ := hw
  have hShat₂_unit : IsUnit Shat₂ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, Fin.prod_univ_two]
    norm_num [Shat₂]
  have hShat₃_unit : IsUnit Shat₃ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, Fin.prod_univ_two]
    norm_num [Shat₃]
  have hest₂ : estimatePosterior Shat₂ q = ![2, 0] := by
    rw [estimatePosterior_def, hq_eq, ← hShat₂_mul, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det Shat₂).mp hShat₂_unit),
      Matrix.one_mulVec]
  have hest₃ : estimatePosterior Shat₃ q = ![4, 0] := by
    rw [estimatePosterior_def, hq_eq, ← hShat₃_mul, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det Shat₃).mp hShat₃_unit),
      Matrix.one_mulVec]
  refine ⟨hprob, hS_eq, hy_eq, hq_eq, hS_eq ▸ hS_dom, ?_⟩
  rw [hest₂, hest₃, hS_eq, hy_eq, hq_eq]
  exact ⟨hW1, hW2_lt, hW3_lt⟩

end PosteriorPerturbation

/-! ### Section 3.2 (Theorem 2): Repaired PAC bounds and Erratum 1 disproofs -/

section ContrastivePAC

/-- **Repaired Theorem 2 (Finite-class PAC bound for `contrastiveEmpiricalRisk`)**: for a finite
measurable pairwise verifier class `ℱ` and bounded measurable
loss `ℓ : Bool → ℝ → ℝ` with values in `[0, Bℓ]`, on `m ≥ 2` i.i.d. samples per class across
`K ≥ 2` classes (`n = K * m` total points), with probability at least `1 - δ`,
`sup_{V ∈ ℱ} |Rhat(V) - R(V)| ≤ 4 * Bℓ * √(log(2 * |ℱ| / δ) / (2 * K * m))`. -/
theorem contrastive_pac_bound_finite {X κ : Type*} [MeasurableSpace X] [MeasurableSpace κ]
    [Fintype κ] (D : Measure (X × κ)) [IsFiniteMeasure D]
    (hpos : ∀ k : κ, 0 < classPrior D k) (hκ : 2 ≤ Fintype.card κ) {m : ℕ} (hm : 2 ≤ m)
    {ℓ : Bool → ℝ → ℝ} (hℓ_meas : ∀ b, Measurable (ℓ b)) {Bℓ : ℝ} (hBℓ : 0 ≤ Bℓ)
    (hℓ_bdd : ∀ b y, ℓ b y ∈ Set.Icc 0 Bℓ) {ℱ : Finset (X × X → ℝ)} (hℱ_ne : ℱ.Nonempty)
    (hℱ_meas : ∀ V ∈ ℱ, Measurable V) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (stratifiedSampleMeasure (classCondMeasure D) m).real
      {S | ∀ V ∈ ℱ, |contrastiveEmpiricalRisk m ℓ V S - contrastiveRisk D ℓ V| ≤
        4 * Bℓ * √(Real.log (2 * (ℱ.card : ℝ) / δ) /
          (2 * ((Fintype.card κ : ℝ) * (m : ℝ))))} := by
  have hprob : ∀ k, IsProbabilityMeasure (classCondMeasure D k) := fun k ↦
    isProbabilityMeasure_classCondMeasure D (hpos k)
  simp_rw [contrastiveEmpiricalRisk_def, contrastiveRisk_def]
  exact measureReal_forall_abs_empiricalPairwiseClassifierRisk_sub_le_ge
    (classCondMeasure D) hκ hm hℓ_meas hBℓ hℓ_bdd hℱ_ne hℱ_meas hδ hδ1

/-- **Repaired Theorem 2 (Uniform covering-number PAC bound for `contrastiveEmpiricalRisk`)**:
when `𝒱` has `Ω ×ˢ Ω`-uniform `η`-covering number at most `M` and `ℓ` is
`L`-Lipschitz and `[0, Bℓ]`-bounded, with probability at least `1 - δ`,
`sup_{V ∈ 𝒱} |Rhat(V) - R(V)| ≤ 8 * L * η + 4 * Bℓ * √(log(2 * M / δ) / (2 * K * m))`. -/
theorem contrastive_pac_bound_covering {X κ : Type*} [MeasurableSpace X] [MeasurableSpace κ]
    [Fintype κ] (D : Measure (X × κ)) [IsFiniteMeasure D]
    (hpos : ∀ k : κ, 0 < classPrior D k) (hκ : 2 ≤ Fintype.card κ) {m : ℕ} (hm : 2 ≤ m)
    {Ω : Set X} (hΩ : ∀ k : κ, ∀ᵐ x ∂classCondMeasure D k, x ∈ Ω)
    {ℓ : Bool → ℝ → ℝ} {L Bℓ : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ b y₁ y₂, |ℓ b y₁ - ℓ b y₂| ≤ L * |y₁ - y₂|) (hBℓ : 0 ≤ Bℓ)
    (hℓ_bdd : ∀ b y, ℓ b y ∈ Set.Icc 0 Bℓ) {𝒱 : Set (X × X → ℝ)}
    (h𝒱_meas : ∀ V ∈ 𝒱, Measurable V) {η M : ℝ} (hη : 0 ≤ η) (hM : 0 ≤ M)
    (hcov : supCoveringNumber (Ω ×ˢ Ω) η 𝒱 ≤ ENNReal.ofReal M)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (stratifiedSampleMeasure (classCondMeasure D) m).real
      {S | sSup ((fun V ↦ |contrastiveEmpiricalRisk m ℓ V S - contrastiveRisk D ℓ V|) '' 𝒱) ≤
        8 * L * η + 4 * Bℓ * √(Real.log (2 * M / δ) /
          (2 * ((Fintype.card κ : ℝ) * (m : ℝ))))} := by
  have hprob : ∀ k, IsProbabilityMeasure (classCondMeasure D k) := fun k ↦
    isProbabilityMeasure_classCondMeasure D (hpos k)
  simp_rw [contrastiveEmpiricalRisk_def, contrastiveRisk_def]
  exact measureReal_sSup_abs_empiricalPairwiseClassifierRisk_sub_le_ge
    (classCondMeasure D) hκ hm hΩ hL hlip hBℓ hℓ_bdd h𝒱_meas hη hM hcov hδ hδ1

/-- **Erratum 1a counterexample (`\eqref{eqn:V_E_risk}`)**: under same-class indicator loss
`ℓ b _ = if b then 1 else 0` on a uniform-prior `K = 3` distribution, the population risk is
`contrastiveRisk D ℓ V = 1`, whereas the source empirical formula `rawContrastiveEmpiricalRisk`
(with denominator `m^2 - K * m`) has zero denominator at `m = 3` (`n = K^2 = 9`, evaluating to
`0 ≠ 1`) and negative denominator `-2` at `m = 2` (`n = 6`, evaluating to `-1 ≠ 1`). -/
theorem erratum_rawContrastiveEmpiricalRisk_singular_and_biased :
    let π : Fin 3 → ℝ := fun _ ↦ 1 / 3
    let f : Fin 3 → Fin 3 → ℝ := fun _ _ ↦ 1 / 3
    let D : Measure (Fin 3 × Fin 3) := mixtureJointMeasure Measure.count π f
    let ℓ : Bool → ℝ → ℝ := fun b _ ↦ if b then 1 else 0
    let V : Fin 3 × Fin 3 → ℝ := fun _ ↦ 0
    IsProbabilityMeasure D ∧
      contrastiveRisk D ℓ V = 1 ∧
      (∀ S : Fin 3 × Fin 3 → Fin 3, rawContrastiveEmpiricalRisk 3 ℓ V S = 0) ∧
      (∀ S : Fin 3 × Fin 2 → Fin 3, rawContrastiveEmpiricalRisk 2 ℓ V S = -1) := by
  dsimp only
  set π : Fin 3 → ℝ := fun _ ↦ 1 / 3
  set f : Fin 3 → Fin 3 → ℝ := fun _ _ ↦ 1 / 3
  set D : Measure (Fin 3 × Fin 3) := mixtureJointMeasure Measure.count π f
  set ℓ : Bool → ℝ → ℝ := fun b _ ↦ if b then 1 else 0
  set V : Fin 3 × Fin 3 → ℝ := fun _ ↦ 0
  have hπ_pos : ∀ k : Fin 3, 0 < π k := fun _ ↦ by norm_num [π]
  have hπ_nn : ∀ k : Fin 3, 0 ≤ π k := fun k ↦ (hπ_pos k).le
  have hπ_sum : ∑ k : Fin 3, π k = 1 := by simp [π]
  have hf_nn : ∀ (k x : Fin 3), 0 ≤ f k x := fun _ _ ↦ by norm_num [f]
  have hf_int : ∀ k : Fin 3, ∫ x, f k x ∂Measure.count = 1 := fun _ ↦ by
    rw [integral_count]; simp [f]
  have hprob : IsProbabilityMeasure D :=
    isProbabilityMeasure_mixtureJointMeasure hπ_nn hπ_sum hf_nn hf_int
  have hcond_prob : ∀ k : Fin 3, IsProbabilityMeasure (classCondMeasure D k) := fun k ↦
    isProbabilityMeasure_classCondMeasure D <| by
      rw [classPrior_mixtureJointMeasure (hπ_nn k) (hf_nn k) (hf_int k)]
      exact hπ_pos k
  have hR : contrastiveRisk D ℓ V = 1 := by
    rw [contrastiveRisk_eq]
    have hprod_prob : ∀ i j : Fin 3,
        IsProbabilityMeasure ((classCondMeasure D i).prod (classCondMeasure D j)) :=
      fun _ _ ↦ inferInstance
    simp [ℓ, V]
  have hraw3 : ∀ S : Fin 3 × Fin 3 → Fin 3, rawContrastiveEmpiricalRisk 3 ℓ V S = 0 := by
    intro S
    rw [rawContrastiveEmpiricalRisk_def]
    simp [ℓ, V, Finset.card_erase_of_mem (Finset.mem_univ _)]
    norm_num
  have hraw2 : ∀ S : Fin 3 × Fin 2 → Fin 3, rawContrastiveEmpiricalRisk 2 ℓ V S = -1 := by
    intro S
    rw [rawContrastiveEmpiricalRisk_def]
    simp [ℓ, V, Finset.card_erase_of_mem (Finset.mem_univ _)]
    norm_num
  exact ⟨hprob, hR, hraw3, hraw2⟩

/-- **Erratum 1b counterexample (`\label{thm:PAC}`, `\eqref{eqn:PAC}`)**: on the continuous
two-class `Unif[0, 1]` model (`K = 2`, `B_ℓ = 1`) with `m = 100000` samples per class (`n = 200000`)
and confidence `1 - δ` at `δ = 1 / 12`:
1. The paper's stated `O(K B_ℓ / √(n^2 - K^2 n))` bound evaluates to
   `12 * 2 * 1 / √(200000^2 - 4 * 200000) * √(log(24) / 2)`, which is strictly less than
   `1 / √(48 * 100000)`.
2. Yet by Paley–Zygmund concentration (`measureReal_unitPairwiseScore_abs_sub_ge_ge`), the true
   empirical discrepancy exceeds `1 / √(48 * 100000)` with probability at least `1 / 10 > 1 / 12`,
   so the paper's bound fails with probability strictly greater than `δ`. -/
theorem erratum_pac_rate_counterexample :
    let m : ℕ := 100000
    let K : ℕ := 2
    let n : ℕ := K * m
    let δ : ℝ := 1 / 12
    let paperBound : ℝ :=
      (12 * (K : ℝ) * 1 / √((n : ℝ) ^ 2 - (K : ℝ) ^ 2 * (n : ℝ))) *
        √(Real.log (2 / δ) / 2)
    paperBound < 1 / √(48 * (m : ℝ)) ∧
      δ < (stratifiedSampleMeasure unitUniformStratifiedMeasure m).real
        {S | |empiricalPairwiseClassifierRisk m unitPairwiseLoss unitPairwiseScore S -
            pairwiseClassifierRisk unitUniformStratifiedMeasure unitPairwiseLoss
              unitPairwiseScore| ≤ paperBound}ᶜ := by
  dsimp only
  set m : ℕ := 100000
  set K : ℕ := 2
  set n : ℕ := K * m
  set δ : ℝ := 1 / 12
  set paperBound : ℝ :=
    (12 * (K : ℝ) * 1 / √((n : ℝ) ^ 2 - (K : ℝ) ^ 2 * (n : ℝ))) *
      √(Real.log (2 / δ) / 2)
  have hlog : Real.log (2 / δ) ≤ 5 := by
    have h24 : (2 / δ : ℝ) ≤ Real.exp 5 := by
      have h1 : (2 : ℝ) ≤ Real.exp 1 := by
        linarith [Real.add_one_le_exp (1 : ℝ)]
      have h5 : (2 : ℝ) ^ 5 ≤ Real.exp 5 := by
        rw [show (5 : ℝ) = (5 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (by norm_num) h1 5
      dsimp [δ]
      linarith [show (24 : ℝ) ≤ (2 : ℝ) ^ 5 by norm_num]
    exact (Real.log_le_log (by norm_num [δ]) h24).trans_eq (Real.log_exp 5)
  have hlt : paperBound < 1 / √(48 * (m : ℝ)) := by
    have hlog_div : √(Real.log (2 / δ) / 2) ≤ √(5 / 2) :=
      Real.sqrt_le_sqrt (by linarith)
    have hsqrt2 : √((5 : ℝ) / 2) ≤ 2 := by
      rw [Real.sqrt_le_iff]; norm_num
    have hden : (199995 : ℝ) ≤ √((n : ℝ) ^ 2 - (K : ℝ) ^ 2 * (n : ℝ)) := by
      rw [Real.le_sqrt (by norm_num) (by norm_num [n, K, m])]
      norm_num [n, K, m]
    have hfirst : 12 * (K : ℝ) * 1 / √((n : ℝ) ^ 2 - (K : ℝ) ^ 2 * (n : ℝ)) ≤ 24 / 199995 := by
      have hnum : 12 * (K : ℝ) * 1 = 24 := by norm_num [K]
      rw [hnum]
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden
    have hpb_le : paperBound ≤ (24 / 199995) * 2 := by
      dsimp [paperBound]
      exact mul_le_mul hfirst (hlog_div.trans hsqrt2) (Real.sqrt_nonneg _) (by norm_num)
    have hrhs_ge : (1 / 2200 : ℝ) ≤ 1 / √(48 * (m : ℝ)) := by
      refine one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by norm_num [m])) ?_
      rw [Real.sqrt_le_iff]
      norm_num [m]
    linarith
  refine ⟨hlt, ?_⟩
  let P := stratifiedSampleMeasure unitUniformStratifiedMeasure m
  let E₁ := {S : Fin 2 × Fin m → ℝ | 1 / √(48 * (m : ℝ)) ≤
    |empiricalPairwiseClassifierRisk m unitPairwiseLoss unitPairwiseScore S -
      pairwiseClassifierRisk unitUniformStratifiedMeasure unitPairwiseLoss unitPairwiseScore|}
  let E₂ := {S : Fin 2 × Fin m → ℝ |
    |empiricalPairwiseClassifierRisk m unitPairwiseLoss unitPairwiseScore S -
      pairwiseClassifierRisk unitUniformStratifiedMeasure unitPairwiseLoss
        unitPairwiseScore| ≤ paperBound}ᶜ
  have hsub : E₁ ⊆ E₂ := fun S hS ↦ by
    simp only [E₁, E₂, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hS ⊢
    exact hlt.trans_le hS
  have hp1 : (1 / 10 : ℝ) ≤ P.real E₁ :=
    measureReal_unitPairwiseScore_abs_sub_ge_ge (by omega : 2 ≤ m)
  have hp2 : P.real E₁ ≤ P.real E₂ := measureReal_mono hsub
  have hgap : δ < 1 / 10 := by
    dsimp [δ]
    norm_num
  exact lt_of_lt_of_le hgap (hp1.trans hp2)

end ContrastivePAC

end Papers.arxiv_2411_12127
