module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liangzu Peng, Uday Kiran Reddy Tadipatri,
   Ziqing Xu, Eric Eaton, René Vidal, "Recovery Guarantees for Continual Learning of Dependent
   Tasks: Memory, Data-Dependent Regularization, and Data-Dependent Weights", arXiv:2604.17578
   (v1), https://arxiv.org/abs/2604.17578. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_17578.Defs
public import Papers.arxiv_2604_17578.HighDimStats

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Papers.arxiv_2604_17578.GaussianExamples

/-!
# Public `0-sorry` Counterexamples Paired with `## Formalization Notes`

Proves public counterexamples under standard Lean axioms for every local Case 1 discrepancy
documented in `Papers/arxiv_2604_17578/README.md` (`## Formalization Notes`):

- `counterexample_subG_basic_neg_u` (`lemma:subG-basic` for `u < 0`).
- `counterexample_bernstein_two_sided_missing_two` (`lemma:Bernstein` without factor `2`).
- `counterexample_single_trajectory_missing_sq` (`lemma:single-trajectory` and
  `lemma:er-point-wise-lhs` without `(C - 1)^2` for `1 < C < 2`).
- `counterexample_finite_kappa_under_standing_assumptions` (`lemma:finite-kappa-M2`: unbounded
  `kurtosisRatioSet` under Assumptions 1–4 on an infinite bounded parameter ball).
- `counterexample_assumption_example_nonzero_at_zero` and
  `counterexample_assumption_example_two_cmax` (`lemma:assumption_example-full` origin shift and
  `4 * C_max` constant).
- `counterexample_prop_final_e1_eps_sq`, `counterexample_rpow_add_alpha_factor`, and
  `counterexample_rpow_sixteen_inv` (`prop:final_e_1_n` linear `ε` vs `ε^2` and Appendix B
  power-sum algebra).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal ENNReal BigOperators InnerProductSpace

namespace Papers.arxiv_2604_17578

/-! ## 5. Public `0-sorry` Counterexamples Paired with `## Formalization Notes` -/

section FormalizationNoteCounterexamples

private lemma abs_max_zero_sub_le (a b : ℝ) : |max a 0 - max b 0| ≤ |a - b| := by
  rw [abs_le]
  have h1 := le_abs_self (a - b)
  have h2 := neg_le_abs (a - b)
  have h3 := abs_nonneg (a - b)
  rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb <;>
    simp only [max_eq_right, max_eq_left, ha, hb] <;> constructor <;> linarith

private lemma abs_min_one_sub_le (a b : ℝ) : |min a 1 - min b 1| ≤ |a - b| := by
  rw [abs_le]
  have h1 := le_abs_self (a - b)
  have h2 := neg_le_abs (a - b)
  have h3 := abs_nonneg (a - b)
  rcases le_total a 1 with ha | ha <;> rcases le_total b 1 with hb | hb <;>
    simp only [min_eq_left, min_eq_right, ha, hb] <;> constructor <;> linarith

/-- **Counterexample (`README.md` `## Formalization Notes` Item 1, `lemma:subG-basic`)**:
the sub-Gaussian upper-tail bound `P(ξ > u) ≤ exp(-u^2 / (2 σ^2))` fails when `u < 0`. -/
theorem counterexample_subG_basic_neg_u :
    ∃ (μ : Measure Unit) (_ : IsProbabilityMeasure μ) (ξ : Unit → ℝ) (σ u : ℝ),
      0 < σ ∧ u < 0 ∧ HasSubgaussianMGF ξ (Real.toNNReal (σ ^ 2)) μ ∧
        Real.exp (-u ^ 2 / (2 * σ ^ 2)) < μ.real {ω | u < ξ ω} := by
  refine ⟨Measure.dirac (), inferInstance, fun _ ↦ 0, 1, -1, zero_lt_one, by norm_num, ?_, ?_⟩
  · exact
      { integrable_exp_mul := fun _ ↦ by simp
        mgf_le := fun t ↦ by
          simp only [mgf, mul_zero, Real.exp_zero, integral_dirac, one_pow, Real.toNNReal_one,
            NNReal.coe_one, one_mul]
          exact Real.one_le_exp (div_nonneg (sq_nonneg t) (by norm_num)) }
  · have huniv : {ω : Unit | (-1 : ℝ) < 0} = Set.univ := by ext; simp
    rw [huniv, probReal_univ]
    have hneg : -((-1 : ℝ) ^ 2) / (2 * (1 : ℝ) ^ 2) < 0 := by norm_num
    exact Real.exp_lt_one_iff.mpr hneg

/-- **Counterexample (`README.md` `## Formalization Notes` Item 2, `lemma:Bernstein`)**:
the two-sided Bernstein inequality for `|∑_{i=1}^d ξ_i| ≥ u` fails without the prefactor `2`. -/
theorem counterexample_bernstein_two_sided_missing_two :
    ∃ (μ : Measure Bool) (_ : IsProbabilityMeasure μ) (ξ : Fin 1 → Bool → ℝ) (s u : ℝ),
      0 < s ∧ 0 < u ∧ iIndepFun ξ μ ∧
        (∀ i : Fin 1, IsSubExponentialPaper (ξ i) s μ) ∧
        Real.exp (-min (u ^ 2 / (2 * (1 : ℝ) * s ^ 2)) (u / (2 * s))) <
          μ.real {ω | u ≤ |∑ i : Fin 1, ξ i ω|} := by
  let μ : Measure Bool := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac true + Measure.dirac false)
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, smul_apply, add_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul]
    rw [show (1 : ℝ≥0∞) + 1 = 2 by norm_num, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
  let ξ : Fin 1 → Bool → ℝ := fun _ b ↦ if b then 1 else -1
  refine ⟨μ, hprob, ξ, 1, 1, zero_lt_one, zero_lt_one, iIndepFun.of_subsingleton, ?_, ?_⟩
  · intro i
    have hmean : ∫ b, ξ i b ∂μ = 0 := by
      dsimp only [μ]
      rw [integral_smul_measure,
        integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
        integral_dirac, integral_dirac]
      simp [ξ]
    have hsubG : HasSubgaussianMGF (ξ i) 1 μ := by
      have h := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (μ := μ) (X := ξ i)
        (a := -1) (b := 1) Measurable.of_discrete.aemeasurable
        (.of_forall fun b ↦ by cases b <;> simp [ξ]) hmean
      have hnorm : (‖(1 : ℝ) - (-1)‖₊ / 2) ^ 2 = (1 : ℝ≥0) := by
        ext; simp; norm_num
      rwa [hnorm] at h
    exact (isSubExponentialPaper_def _ _ _).mpr
      ⟨zero_lt_one, hsubG.integrable, hmean, fun t _ ↦ hsubG.integrable_exp_mul t,
        fun t _ ↦ (hsubG.mgf_le t).trans_eq (by simp)⟩
  · have huniv : {b : Bool | (1 : ℝ) ≤ |∑ i : Fin 1, ξ i b|} = Set.univ := by
      ext b; cases b <;> simp [ξ]
    rw [huniv, @probReal_univ _ _ μ hprob]
    have hmin : -min ((1 : ℝ) ^ 2 / (2 * (1 : ℝ) * (1 : ℝ) ^ 2)) (1 / (2 * (1 : ℝ))) < 0 := by
      norm_num
    exact Real.exp_lt_one_iff.mpr hmin

/-- **Counterexample (`README.md` `## Formalization Notes` Item 3, `lemma:single-trajectory`,
`lemma:er-point-wise-lhs`)**: when `1 < C < 2`, the un-squared exponent
`-(C - 1) / (2 * C^2 * max_i (E[z_i^2] / E[z_i]^2))` is strictly violated (at `k = 1`,
`C = 10 / 9`, `P(z_1 = 9 / 10) = 99 / 100`, `P(z_1 = 109 / 10) = 1 / 100`). -/
theorem counterexample_single_trajectory_missing_sq :
    ∃ (μ : Measure (Fin 100)) (_ : IsProbabilityMeasure μ) (z : Fin 1 → Fin 100 → ℝ) (C : ℝ),
      1 < C ∧ C < 2 ∧ (∀ i ω, 0 ≤ z i ω) ∧
        (∀ i, ∫ ω, z i ω ∂μ = 1) ∧
        Real.exp (-(C - 1) /
          (2 * C ^ 2 * ((∫ ω, (z 0 ω) ^ 2 ∂μ) / (∫ ω, z 0 ω ∂μ) ^ 2))) <
          μ.real {ω | C * ∑ i : Fin 1, z i ω ≤ ∑ i : Fin 1, ∫ ω', z i ω' ∂μ} := by
  let μ : Measure (Fin 100) := (100 : ℝ≥0∞)⁻¹ • ∑ i : Fin 100, Measure.dirac i
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, smul_apply, sum_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  let z : Fin 1 → Fin 100 → ℝ := fun _ ω ↦ if ω.1 < 99 then 9 / 10 else 109 / 10
  have hint_eval : ∀ g_fn : Fin 100 → ℝ,
      ∫ ω, g_fn ω ∂μ = (1 / 100 : ℝ) * ∑ i : Fin 100, g_fn i := by
    intro g_fn
    dsimp only [μ]
    rw [integral_smul_measure,
      integral_finsetSum_measure (fun i _ ↦ integrable_dirac (by simp))]
    simp only [integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul, one_div]
  have hcard_lt : (Finset.univ.filter fun i : Fin 100 ↦ i.1 < 99).card = 99 := by decide
  have hcard_ge : (Finset.univ.filter fun i : Fin 100 ↦ ¬ i.1 < 99).card = 1 := by decide
  have hsum_ite : ∀ a b : ℝ,
      (∑ i : Fin 100, if i.1 < 99 then a else b) = 99 * a + 1 * b := by
    intro a b
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, hcard_lt, hcard_ge,
      nsmul_eq_mul, nsmul_eq_mul]
    ring
  have hz1 : ∫ ω, z 0 ω ∂μ = 1 := by
    rw [hint_eval]
    dsimp [z]
    rw [hsum_ite]
    norm_num
  have hz2 : ∫ ω, (z 0 ω) ^ 2 ∂μ = 199 / 100 := by
    rw [hint_eval]
    have hsq_ite : (fun i : Fin 100 ↦ (z 0 i) ^ 2) =
        fun i : Fin 100 ↦ if i.1 < 99 then (9 / 10 : ℝ) ^ 2 else (109 / 10 : ℝ) ^ 2 := by
      ext i; dsimp [z]; split_ifs <;> rfl
    rw [hsq_ite, hsum_ite]
    norm_num
  refine ⟨μ, hprob, z, 10 / 9, by norm_num, by norm_num,
    fun _ ω ↦ by dsimp [z]; split_ifs <;> norm_num,
    fun i ↦ by fin_cases i; exact hz1, ?_⟩
  simp_rw [Fin.sum_univ_one, hz1, hz2]
  have hexp_arg : -((10 / 9 : ℝ) - 1) /
      (2 * (10 / 9 : ℝ) ^ 2 * ((199 / 100 : ℝ) / (1 : ℝ) ^ 2)) = -9 / 398 := by
    norm_num
  rw [hexp_arg]
  have hexp_lt : Real.exp (-9 / 398) < 99 / 100 := by
    have h1 : (407 / 398 : ℝ) ≤ Real.exp (9 / 398) := by
      linarith [Real.add_one_le_exp (9 / 398 : ℝ)]
    have hinv : Real.exp (-9 / 398) ≤ 398 / 407 := by
      rw [show (-9 / 398 : ℝ) = -(9 / 398) by ring, Real.exp_neg]
      have hdiv := inv_anti₀ (by norm_num : (0 : ℝ) < 407 / 398) h1
      simpa using hdiv
    linarith
  have hmeas_eq : μ.real {ω : Fin 100 | (10 / 9 : ℝ) * z 0 ω ≤ 1} = 99 / 100 := by
    have hset : {ω : Fin 100 | (10 / 9 : ℝ) * z 0 ω ≤ 1} =
        {ω : Fin 100 | ω.1 < 99} := by
      ext ω
      simp only [Set.mem_ofPred, z]
      split_ifs with h <;> norm_num [h]
    rw [hset]
    have hm : μ {ω : Fin 100 | ω.1 < 99} = 99 / 100 := by
      simp only [μ, smul_apply, sum_apply,
        Measure.dirac_apply' _ (MeasurableSet.of_discrete), Set.indicator_apply,
        Set.mem_ofPred, Pi.one_apply, smul_eq_mul]
      rw [Finset.sum_boole, hcard_lt]
      norm_num [div_eq_mul_inv, mul_comm]
    rw [Measure.real, hm]
    norm_num
  rwa [hmeas_eq]

/-- **Counterexample (`README.md` `## Formalization Notes` Item 4, `lemma:finite-kappa-M2`)**:
under all four standing assumptions (`IsDataModel`, `IsRealizableBoundedParam`,
`HasFiniteDirectMoments`, and `IsDirectDiffLipschitz` on an infinite bounded parameter ball `Θ`),
`M_2 < ∞` holds whereas `kurtosisRatioSet` is unbounded above (`κ = ∞` without
`HasUniformMomentBounds`). -/
theorem counterexample_finite_kappa_under_standing_assumptions :
    ∃ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ)
      (Θ : Set (EuclideanSpace ℝ (Fin 1)))
      (fParam : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (g : ∀ t : Fin 1, (Fin t.1 → EuclideanSpace ℝ (Fin 1)) → EuclideanSpace ℝ (Fin 1))
      (x₁ : Fin 1 → ℝ → EuclideanSpace ℝ (Fin 1))
      (v : Fin 1 → Fin 1 → ℝ → EuclideanSpace ℝ (Fin 1)),
      IsDataModel μ g x₁ v 1 1 ∧
        IsRealizableBoundedParam Θ fParam 0 ∧
        HasFiniteDirectMoments μ (functionClass Θ fParam) 0 g (x₁ 0) ∧
        IsDirectDiffLipschitz Θ fParam 0 g (ballSupNorm 1) 1 1 (fun _ ↦ 1) ∧
        BddAbove (secondMomentSet μ (functionClass Θ fParam) 0 g (x₁ 0) (fun _ ↦ 1)) ∧
        ¬ BddAbove (kurtosisRatioSet μ (functionClass Θ fParam) 0 g (x₁ 0) (fun _ ↦ 1)) := by
  let μ : Measure ℝ := (2 : ℝ≥0∞)⁻¹ • volume.restrict (Set.Icc (-1 : ℝ) 1)
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, smul_apply, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      Real.volume_Icc, smul_eq_mul]
    rw [show (1 : ℝ) - (-1) = 2 by norm_num, ENNReal.ofReal_ofNat,
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
  let Θ : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 (1 / 2)
  let φ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun θ z ↦ max (min ‖z‖ 1 - 1 + ‖θ‖) 0
  let fParam : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun θ z ↦ EuclideanSpace.single 0 (φ θ z)
  let g : ∀ t : Fin 1, (Fin t.1 → EuclideanSpace ℝ (Fin 1)) → EuclideanSpace ℝ (Fin 1) :=
    fun _ _ ↦ 0
  let x₁ : Fin 1 → ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ω ↦ EuclideanSpace.single 0 ω
  let v : Fin 1 → Fin 1 → ℝ → EuclideanSpace ℝ (Fin 1) := fun _ _ _ ↦ 0
  have htraj0 : ∀ (t : Fin 1) (z : EuclideanSpace ℝ (Fin 1)), trajMap g t z = z := by
    intro t z; fin_cases t; simp
  have hx₁_meas : ∀ i : Fin 1, Measurable (x₁ i) :=
    fun _ ↦ continuous_euclidean_single_zero.measurable
  have hφ_nn : ∀ θ z, 0 ≤ φ θ z := fun _ _ ↦ le_max_right _ _
  have hφ_le_norm : ∀ θ z, φ θ z ≤ ‖θ‖ := fun θ z ↦ by
    dsimp [φ]
    exact max_le (by linarith [min_le_right ‖z‖ (1 : ℝ)]) (norm_nonneg θ)
  have hφ_zero : ∀ z, φ 0 z = 0 := fun z ↦ by
    dsimp [φ]
    rw [norm_zero, add_zero, max_eq_right_iff]
    linarith [min_le_right ‖z‖ (1 : ℝ)]
  have hfParam_zero : fParam 0 = 0 := by
    ext z j; fin_cases j; simp [fParam, hφ_zero]
  have hφ_lip_θ : ∀ θ θ' z, |φ θ z - φ θ' z| ≤ ‖θ - θ'‖ := fun θ θ' z ↦ by
    dsimp [φ]
    have h1 := abs_max_zero_sub_le (min ‖z‖ 1 - 1 + ‖θ‖) (min ‖z‖ 1 - 1 + ‖θ'‖)
    have h2 : |(min ‖z‖ 1 - 1 + ‖θ‖) - (min ‖z‖ 1 - 1 + ‖θ'‖)| = |‖θ‖ - ‖θ'‖| := by
      congr 1; ring
    exact (h1.trans_eq h2).trans (abs_norm_sub_norm_le θ θ')
  have hφ_lip_z : ∀ θ z z', |φ θ z - φ θ z'| ≤ ‖z - z'‖ := fun θ z z' ↦ by
    dsimp [φ]
    have hmax_lip : |max (min ‖z‖ 1 - 1 + ‖θ‖) 0 - max (min ‖z'‖ 1 - 1 + ‖θ‖) 0| ≤
        |min ‖z‖ 1 - min ‖z'‖ 1| := by
      have h1 := abs_max_zero_sub_le (min ‖z‖ 1 - 1 + ‖θ‖) (min ‖z'‖ 1 - 1 + ‖θ‖)
      have h2 : |(min ‖z‖ 1 - 1 + ‖θ‖) - (min ‖z'‖ 1 - 1 + ‖θ‖)| =
          |min ‖z‖ 1 - min ‖z'‖ 1| := by
        congr 1; ring
      exact h1.trans_eq h2
    exact (hmax_lip.trans (abs_min_one_sub_le ‖z‖ ‖z'‖)).trans (abs_norm_sub_norm_le z z')
  have hmean_zero : ∫ ω, ω ∂μ = 0 := by
    simp only [μ, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
    suffices h0 : ∫ ω in Set.Icc (-1 : ℝ) 1, ω = 0 by rw [h0, mul_zero]
    rw [← integral_indicator measurableSet_Icc]
    let h_ind : ℝ → ℝ := Set.indicator (Set.Icc (-1 : ℝ) 1) id
    change ∫ ω, h_ind ω = 0
    have hodd : ∀ ω : ℝ, h_ind (-ω) = -h_ind ω := fun ω ↦ by
      by_cases hω : ω ∈ Set.Icc (-1 : ℝ) 1
      · have hneg : -ω ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hω.2], by linarith [hω.1]⟩
        simp only [h_ind, Set.indicator_of_mem hω, Set.indicator_of_mem hneg, id_eq]
      · have hneg : -ω ∉ Set.Icc (-1 : ℝ) 1 := fun hn ↦
          hω ⟨by linarith [hn.2], by linarith [hn.1]⟩
        simp only [h_ind, Set.indicator_of_notMem hω, Set.indicator_of_notMem hneg, neg_zero]
    have hpres := (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
      (MeasurableEquiv.neg ℝ).measurableEmbedding h_ind
    simp_rw [hodd, integral_neg] at hpres
    linarith
  have hsubG_id : HasSubgaussianMGF (fun ω : ℝ ↦ x₁ 0 ω 0) (Real.toNNReal (1 ^ 2)) μ := by
    have hx0 : (fun ω : ℝ ↦ x₁ 0 ω 0) = id := by
      ext ω; simp [x₁]
    rw [hx0, one_pow, Real.toNNReal_one]
    have hae_mem : ∀ᵐ ω ∂μ, ω ∈ Set.Icc (-1 : ℝ) 1 := by
      have hr : ∀ᵐ ω ∂volume.restrict (Set.Icc (-1 : ℝ) 1), ω ∈ Set.Icc (-1 : ℝ) 1 :=
        ae_restrict_mem measurableSet_Icc
      exact Measure.ae_smul_measure hr _
    have h := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (μ := μ) (X := id)
      (a := -1) (b := 1) measurable_id.aemeasurable hae_mem hmean_zero
    have hnorm : (‖(1 : ℝ) - (-1)‖₊ / 2) ^ 2 = (1 : ℝ≥0) := by
      ext; simp; norm_num
    rwa [hnorm] at h
  have hdm : IsDataModel μ g x₁ v 1 1 :=
    { sigma_nonneg := zero_le_one
      nu_nonneg := zero_le_one
      g_meas := fun _ ↦ measurable_const
      x₁_meas := hx₁_meas
      x₁_indep := iIndepFun.of_subsingleton
      x₁_ident := fun i j ↦ by
        fin_cases i; fin_cases j; exact IdentDistrib.refl (hx₁_meas 0).aemeasurable
      x₁_subG := fun i ↦ by
        fin_cases i
        rw [isSubGaussianCoordVec_def]
        simp only [Nat.cast_one, div_one, one_pow, zero_le_one, iIndepFun.of_subsingleton,
          true_and]
        intro j; fin_cases j; simpa using hsubG_id
      v_meas := fun _ _ ↦ measurable_const
      v_cond_indep := .of_forall fun _ ↦ iIndepFun_const_zero _
      v_cond_subG := fun _ _ _ ↦
        hasCondSubgaussianMGF_zero_const hx₁_meas μ (Real.toNNReal (1 ^ 2)) }
  have hΘ_param : IsRealizableBoundedParam Θ fParam 0 :=
    { theta_bounded := Metric.isBounded_closedBall
      realizable := ⟨0, Metric.mem_closedBall_self (by norm_num), hfParam_zero⟩ }
  have hmom_bounds : ∀ θ ∈ Θ, 0 < ‖θ‖ →
      ((‖θ‖ / 2) ^ 4 * (‖θ‖ / 4) ≤ ∫ ω, ‖directDiff (fParam θ) 0 g 0 (x₁ 0 ω)‖ ^ 4 ∂μ) ∧
      (0 < ∫ ω, ‖directDiff (fParam θ) 0 g 0 (x₁ 0 ω)‖ ^ 2 ∂μ) ∧
      (∫ ω, ‖directDiff (fParam θ) 0 g 0 (x₁ 0 ω)‖ ^ 2 ∂μ ≤ ‖θ‖ ^ 3) := by
    intro θ hθ hδ_pos
    let δ := ‖θ‖
    have hδ_le : δ ≤ 1 / 2 := by simpa [Θ, δ, Metric.mem_closedBall, dist_zero_right] using hθ
    have hnorm_pt : ∀ ω : ℝ, ‖directDiff (fParam θ) 0 g 0 (x₁ 0 ω)‖ =
        max (min |ω| 1 - 1 + δ) 0 := fun ω ↦ by
      rw [directDiff_eq, htraj0, Pi.zero_apply, sub_zero]
      simp [fParam, φ, x₁, δ]
    have hcont_g : Continuous (fun ω : ℝ ↦ max (min |ω| 1 - 1 + δ) 0) :=
      ((continuous_abs.min continuous_const).sub continuous_const |>.add continuous_const).max
        continuous_const
    have hint_k : ∀ k : ℕ,
        Integrable (fun ω : ℝ ↦ ‖directDiff (fParam θ) 0 g 0 (x₁ 0 ω)‖ ^ k) μ := fun k ↦ by
      refine Integrable.of_mem_Icc 0 1 ?_ (.of_forall fun ω ↦ ?_)
      · simp_rw [hnorm_pt]; exact (hcont_g.pow k).aemeasurable
      · rw [hnorm_pt]
        have hle1 : max (min |ω| 1 - 1 + δ) 0 ≤ 1 :=
          max_le (by linarith [min_le_right |ω| 1]) zero_le_one
        exact ⟨pow_nonneg (le_max_right _ _) k, pow_le_one₀ (le_max_right _ _) hle1⟩
    let A_hi : Set ℝ := Set.Icc (1 - δ / 2) 1
    have hA_hi_sub : A_hi ⊆ Set.Icc (-1 : ℝ) 1 := fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩
    have hμ_A_hi : μ.real A_hi = δ / 4 := by
      have hm : μ A_hi = ENNReal.ofReal (δ / 4) := by
        simp only [μ, A_hi, smul_apply, Measure.restrict_apply measurableSet_Icc,
          Set.inter_eq_self_of_subset_left hA_hi_sub, Real.volume_Icc, smul_eq_mul]
        rw [show 1 - (1 - δ / 2) = δ / 2 by ring, ← ENNReal.ofReal_ofNat 2,
          ← ENNReal.ofReal_inv_of_pos (by norm_num),
          ← ENNReal.ofReal_mul (by norm_num)]
        congr 1; ring
      rw [Measure.real, hm, ENNReal.toReal_ofReal (div_nonneg hδ_pos.le (by norm_num))]
    have h4_low : (δ / 2) ^ 4 * (δ / 4) ≤ ∫ ω, ‖directDiff (fParam θ) 0 g 0 (x₁ 0 ω)‖ ^ 4 ∂μ := by
      calc (δ / 2) ^ 4 * (δ / 4)
          = ∫ _ω in A_hi, (δ / 2) ^ 4 ∂μ := by
            rw [setIntegral_const, smul_eq_mul, hμ_A_hi, mul_comm]
        _ ≤ ∫ ω in A_hi, ‖directDiff (fParam θ) 0 g 0 (x₁ 0 ω)‖ ^ 4 ∂μ := by
            refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top μ A_hi))
              (hint_k 4).integrableOn measurableSet_Icc fun ω hω ↦ ?_
            rw [hnorm_pt]
            have hω_nn : 0 ≤ ω := by linarith [hω.1]
            have hge : δ / 2 ≤ max (min |ω| 1 - 1 + δ) 0 := by
              rw [abs_of_nonneg hω_nn, min_eq_left hω.2]
              exact le_trans (by linarith [hω.1]) (le_max_left _ _)
            exact pow_le_pow_left₀ (div_nonneg hδ_pos.le (by norm_num)) hge 4
        _ ≤ ∫ ω, ‖directDiff (fParam θ) 0 g 0 (x₁ 0 ω)‖ ^ 4 ∂μ :=
            setIntegral_le_integral (hint_k 4) (.of_forall fun _ ↦ pow_nonneg (norm_nonneg _) 4)
    have h2_low : (δ / 2) ^ 2 * (δ / 4) ≤ ∫ ω, ‖directDiff (fParam θ) 0 g 0 (x₁ 0 ω)‖ ^ 2 ∂μ := by
      calc (δ / 2) ^ 2 * (δ / 4)
          = ∫ _ω in A_hi, (δ / 2) ^ 2 ∂μ := by
            rw [setIntegral_const, smul_eq_mul, hμ_A_hi, mul_comm]
        _ ≤ ∫ ω in A_hi, ‖directDiff (fParam θ) 0 g 0 (x₁ 0 ω)‖ ^ 2 ∂μ := by
            refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top μ A_hi))
              (hint_k 2).integrableOn measurableSet_Icc fun ω hω ↦ ?_
            rw [hnorm_pt]
            have hω_nn : 0 ≤ ω := by linarith [hω.1]
            have hge : δ / 2 ≤ max (min |ω| 1 - 1 + δ) 0 := by
              rw [abs_of_nonneg hω_nn, min_eq_left hω.2]
              exact le_trans (by linarith [hω.1]) (le_max_left _ _)
            exact pow_le_pow_left₀ (div_nonneg hδ_pos.le (by norm_num)) hge 2
        _ ≤ ∫ ω, ‖directDiff (fParam θ) 0 g 0 (x₁ 0 ω)‖ ^ 2 ∂μ :=
            setIntegral_le_integral (hint_k 2) (.of_forall fun _ ↦ sq_nonneg _)
    let S_supp : Set ℝ := Set.Icc (-1) (-1 + δ) ∪ Set.Icc (1 - δ) 1
    have hS_meas : MeasurableSet S_supp := measurableSet_Icc.union measurableSet_Icc
    have hμ_supp : μ.real S_supp ≤ δ := by
      have hsub1 : Set.Icc (-1 : ℝ) (-1 + δ) ⊆ Set.Icc (-1 : ℝ) 1 :=
        fun x hx ↦ ⟨hx.1, by linarith [hx.2]⟩
      have hsub2 : Set.Icc (1 - δ) 1 ⊆ Set.Icc (-1 : ℝ) 1 :=
        fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩
      have hm1 : μ.real (Set.Icc (-1 : ℝ) (-1 + δ)) = δ / 2 := by
        have hm : μ (Set.Icc (-1 : ℝ) (-1 + δ)) = ENNReal.ofReal (δ / 2) := by
          simp only [μ, smul_apply, Measure.restrict_apply measurableSet_Icc,
            Set.inter_eq_self_of_subset_left hsub1, Real.volume_Icc, smul_eq_mul]
          rw [show -1 + δ - (-1) = δ by ring, ← ENNReal.ofReal_ofNat 2,
            ← ENNReal.ofReal_inv_of_pos (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
          congr 1; ring
        rw [Measure.real, hm, ENNReal.toReal_ofReal (div_nonneg hδ_pos.le (by norm_num))]
      have hm2 : μ.real (Set.Icc (1 - δ) 1) = δ / 2 := by
        have hm : μ (Set.Icc (1 - δ) 1) = ENNReal.ofReal (δ / 2) := by
          simp only [μ, smul_apply, Measure.restrict_apply measurableSet_Icc,
            Set.inter_eq_self_of_subset_left hsub2, Real.volume_Icc, smul_eq_mul]
          rw [show 1 - (1 - δ) = δ by ring, ← ENNReal.ofReal_ofNat 2,
            ← ENNReal.ofReal_inv_of_pos (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
          congr 1; ring
        rw [Measure.real, hm, ENNReal.toReal_ofReal (div_nonneg hδ_pos.le (by norm_num))]
      calc μ.real S_supp
          ≤ μ.real (Set.Icc (-1 : ℝ) (-1 + δ)) + μ.real (Set.Icc (1 - δ) 1) :=
            measureReal_union_le _ _
        _ = δ := by rw [hm1, hm2]; ring
    have h2_up : ∫ ω, ‖directDiff (fParam θ) 0 g 0 (x₁ 0 ω)‖ ^ 2 ∂μ ≤ δ ^ 3 := by
      have hae_Icc : ∀ᵐ ω ∂μ, ω ∈ Set.Icc (-1 : ℝ) 1 :=
        Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _
      have hdom : ∀ᵐ ω ∂μ,
          ‖directDiff (fParam θ) 0 g 0 (x₁ 0 ω)‖ ^ 2 ≤ S_supp.indicator (fun _ ↦ δ ^ 2) ω := by
        filter_upwards [hae_Icc] with ω hω
        rw [hnorm_pt]
        by_cases hs : ω ∈ S_supp
        · rw [Set.indicator_of_mem hs]
          have hle : max (min |ω| 1 - 1 + δ) 0 ≤ δ :=
            max_le (by linarith [min_le_right |ω| 1]) hδ_pos.le
          exact pow_le_pow_left₀ (le_max_right _ _) hle 2
        · rw [Set.indicator_of_notMem hs]
          have hmid : -1 + δ < ω ∧ ω < 1 - δ := by
            simp only [S_supp, Set.mem_union, Set.mem_Icc, not_or, not_and, not_le] at hs
            exact ⟨hs.1 hω.1, lt_of_not_ge fun hge ↦ not_lt.mpr hω.2 (hs.2 hge)⟩
          have habs : |ω| ≤ 1 - δ := abs_le.mpr ⟨by linarith [hmid.1], hmid.2.le⟩
          have hzero : max (min |ω| 1 - 1 + δ) 0 = 0 :=
            max_eq_right (by linarith [min_le_left |ω| 1])
          rw [hzero]; norm_num
      calc ∫ ω, ‖directDiff (fParam θ) 0 g 0 (x₁ 0 ω)‖ ^ 2 ∂μ
          ≤ ∫ ω, S_supp.indicator (fun _ ↦ δ ^ 2) ω ∂μ :=
            integral_mono_ae (hint_k 2) ((integrable_const (δ ^ 2)).indicator hS_meas) hdom
        _ = μ.real S_supp * δ ^ 2 := by
            rw [integral_indicator_const _ hS_meas, smul_eq_mul]
        _ ≤ δ * δ ^ 2 := mul_le_mul_of_nonneg_right hμ_supp (sq_nonneg δ)
        _ = δ ^ 3 := by ring
    exact ⟨h4_low, lt_of_lt_of_le
      (mul_pos (sq_pos_of_pos (div_pos hδ_pos (by norm_num))) (div_pos hδ_pos (by norm_num)))
      h2_low, h2_up⟩
  have hmom : HasFiniteDirectMoments μ (functionClass Θ fParam) 0 g (x₁ 0) := by
    refine
      { directDiff_meas := fun f hf t ↦ by
          rcases Subsingleton.elim t 0 with rfl
          rcases (mem_functionClass).mp hf with ⟨θ, _, rfl⟩
          have hcont : Continuous (directDiff (fParam θ) 0 g 0) := by
            have heq : directDiff (fParam θ) 0 g 0 = fParam θ := by
              ext z j; rw [directDiff_eq, htraj0, Pi.zero_apply, sub_zero]
            rw [heq]
            refine continuous_euclidean_single_zero.comp ?_
            exact ((continuous_norm.min continuous_const).sub continuous_const
              |>.add continuous_const).max continuous_const
          exact hcont.measurable
        fourth_integrable := fun f hf t ↦ by
          rcases Subsingleton.elim t 0 with rfl
          rcases (mem_functionClass).mp hf with ⟨θ, _, rfl⟩
          refine Integrable.of_mem_Icc 0 (‖θ‖ ^ 4) ?_ (.of_forall fun ω ↦ ?_)
          · have hcont : Continuous (fun ω : ℝ ↦
                ‖directDiff (fParam θ) 0 g 0 (x₁ 0 ω)‖ ^ 4) := by
              have heq : (fun ω : ℝ ↦ ‖directDiff (fParam θ) 0 g 0 (x₁ 0 ω)‖ ^ 4) =
                  fun ω : ℝ ↦ (max (min |ω| 1 - 1 + ‖θ‖) 0) ^ 4 := by
                ext ω
                rw [directDiff_eq, htraj0, Pi.zero_apply, sub_zero]
                simp [fParam, φ, x₁]
              rw [heq]
              exact (((continuous_abs.min continuous_const).sub continuous_const
                |>.add continuous_const).max continuous_const).pow 4
            exact hcont.aemeasurable
          · refine ⟨pow_nonneg (norm_nonneg _) 4, pow_le_pow_left₀ (norm_nonneg _) ?_ 4⟩
            rw [directDiff_eq, htraj0, Pi.zero_apply, sub_zero]
            simp only [fParam, norm_euclidean_single, abs_of_nonneg (hφ_nn θ (x₁ 0 ω))]
            exact hφ_le_norm θ (x₁ 0 ω)
        second_integrable := fun f hf t ↦ by
          rcases Subsingleton.elim t 0 with rfl
          rcases (mem_functionClass).mp hf with ⟨θ, _, rfl⟩
          refine Integrable.of_mem_Icc 0 (‖θ‖ ^ 2) ?_ (.of_forall fun ω ↦ ?_)
          · have hcont : Continuous (fun ω : ℝ ↦
                ‖directDiff (fParam θ) 0 g 0 (x₁ 0 ω)‖ ^ 2) := by
              have heq : (fun ω : ℝ ↦ ‖directDiff (fParam θ) 0 g 0 (x₁ 0 ω)‖ ^ 2) =
                  fun ω : ℝ ↦ (max (min |ω| 1 - 1 + ‖θ‖) 0) ^ 2 := by
                ext ω
                rw [directDiff_eq, htraj0, Pi.zero_apply, sub_zero]
                simp [fParam, φ, x₁]
              rw [heq]
              exact (((continuous_abs.min continuous_const).sub continuous_const
                |>.add continuous_const).max continuous_const).pow 2
            exact hcont.aemeasurable
          · refine ⟨sq_nonneg _, pow_le_pow_left₀ (norm_nonneg _) ?_ 2⟩
            rw [directDiff_eq, htraj0, Pi.zero_apply, sub_zero]
            simp only [fParam, norm_euclidean_single, abs_of_nonneg (hφ_nn θ (x₁ 0 ω))]
            exact hφ_le_norm θ (x₁ 0 ω)
        second_pos := fun f hf hne t ↦ by
          rcases Subsingleton.elim t 0 with rfl
          rcases (mem_functionClass).mp hf with ⟨θ, hθ, rfl⟩
          have hθ_ne : θ ≠ 0 := fun h0 ↦ hne (h0 ▸ hfParam_zero)
          exact (hmom_bounds θ hθ (norm_pos_iff.mpr hθ_ne)).2.1 }
  have hsup_eq : ∀ θ θ',
      ∀ z : EuclideanSpace ℝ (Fin 1),
        ‖(fParam θ - fParam θ') z‖ ≤ ballSupNorm 1 (fParam θ - fParam θ') := by
    intro θ θ' z
    let z₁ := ballProj 1 z
    have hz₁_le : ‖z₁‖ ≤ 1 := norm_ballProj_le zero_le_one z
    have hmin_eq : min ‖z‖ 1 = min ‖z₁‖ 1 := by
      by_cases hz : ‖z‖ ≤ 1
      · dsimp [z₁]; rw [ballProj_of_norm_le hz]
      · have hlt : 1 < ‖z‖ := lt_of_not_ge hz
        have hz_pos : 0 < ‖z‖ := lt_trans zero_lt_one hlt
        have hz₁_norm : ‖z₁‖ = 1 := by
          dsimp [z₁]
          rw [ballProj_of_lt_norm hlt, norm_smul,
            Real.norm_of_nonneg (div_nonneg zero_le_one hz_pos.le),
            div_mul_cancel₀ 1 hz_pos.ne']
        rw [min_eq_right hlt.le, hz₁_norm, min_self]
    have hval_eq : ‖(fParam θ - fParam θ') z‖ = ‖(fParam θ - fParam θ') z₁‖ := by
      simp only [Pi.sub_apply, fParam, φ, hmin_eq]
    rw [hval_eq, ballSupNorm_def]
    refine le_csSup ⟨‖θ - θ'‖, ?_⟩ ⟨z₁, hz₁_le, rfl⟩
    rintro _ ⟨w, _, rfl⟩
    have hw_norm : ‖(fParam θ - fParam θ') w‖ = |φ θ w - φ θ' w| := by
      have hsub : (fParam θ - fParam θ') w = EuclideanSpace.single 0 (φ θ w - φ θ' w) := by
        ext j; fin_cases j; simp [fParam]
      rw [hsub, norm_euclidean_single]
    rw [hw_norm]
    exact hφ_lip_θ θ θ' w
  have hlip : IsDirectDiffLipschitz Θ fParam 0 g (ballSupNorm 1) 1 1 (fun _ ↦ 1) := by
    refine
      { normF_nonneg := ballSupNorm_nonneg 1
        normF_neg := ballSupNorm_neg 1
        L_F_pos := zero_lt_one
        L_G_pos := zero_lt_one
        K_G_nonneg := fun _ _ ↦ zero_le_one
        fParam_lipschitz := fun θ _ θ' _ ↦ by
          rw [one_mul, ballSupNorm_def]
          refine csSup_le ⟨‖(fParam θ - fParam θ') 0‖, 0, by simp, rfl⟩ ?_
          rintro _ ⟨w, _, rfl⟩
          have hw_norm : ‖(fParam θ - fParam θ') w‖ = |φ θ w - φ θ' w| := by
            have hsub : (fParam θ - fParam θ') w = EuclideanSpace.single 0 (φ θ w - φ θ' w) := by
              ext j; fin_cases j; simp [fParam]
            rw [hsub, norm_euclidean_single]
          rw [hw_norm]
          exact hφ_lip_θ θ θ' w
        directDiff_lipschitz_z := fun f hf t z z' ↦ by
          rcases Subsingleton.elim t 0 with rfl
          rcases (mem_functionClass).mp hf with ⟨θ, _, rfl⟩
          rw [one_mul, directDiff_eq, directDiff_eq, htraj0, htraj0, Pi.zero_apply, Pi.zero_apply,
            sub_zero, sub_zero]
          have hsub : fParam θ z - fParam θ z' = EuclideanSpace.single 0 (φ θ z - φ θ z') := by
            ext j; fin_cases j; simp [fParam]
          rw [hsub, norm_euclidean_single]
          exact hφ_lip_z θ z z'
        directDiff_lipschitz_f := fun _ _ f hf f' hf' t z _ ↦ by
          rcases Subsingleton.elim t 0 with rfl
          rcases (mem_functionClass).mp hf with ⟨θ, _, rfl⟩
          rcases (mem_functionClass).mp hf' with ⟨θ', _, rfl⟩
          rw [one_mul, directDiff_eq, directDiff_eq, htraj0, Pi.zero_apply, sub_zero, sub_zero]
          exact hsup_eq θ θ' z
        directDiff_sq_lipschitz_f := fun _ _ f hf f' hf' t z _ ↦ by
          rcases Subsingleton.elim t 0 with rfl
          rcases (mem_functionClass).mp hf with ⟨θ, hθ, rfl⟩
          rcases (mem_functionClass).mp hf' with ⟨θ', hθ', rfl⟩
          rw [one_mul, directDiff_eq, directDiff_eq, htraj0, Pi.zero_apply, sub_zero, sub_zero]
          have hθ_le : ‖θ‖ ≤ 1 / 2 := by
            simpa [Θ, Metric.mem_closedBall, dist_zero_right] using hθ
          have hθ'_le : ‖θ'‖ ≤ 1 / 2 := by
            simpa [Θ, Metric.mem_closedBall, dist_zero_right] using hθ'
          have hn1 : ‖fParam θ z‖ = φ θ z := by
            simp [fParam, abs_of_nonneg (hφ_nn θ z)]
          have hn2 : ‖fParam θ' z‖ = φ θ' z := by
            simp [fParam, abs_of_nonneg (hφ_nn θ' z)]
          have hn_diff : |φ θ z - φ θ' z| = ‖(fParam θ - fParam θ') z‖ := by
            have hsub : (fParam θ - fParam θ') z = EuclideanSpace.single 0 (φ θ z - φ θ' z) := by
              ext j; fin_cases j; simp [fParam]
            rw [hsub, norm_euclidean_single]
          have hsum_le1 : φ θ z + φ θ' z ≤ 1 := by
            linarith [hφ_le_norm θ z, hφ_le_norm θ' z]
          rw [hn1, hn2]
          calc |φ θ z ^ 2 - φ θ' z ^ 2|
              = |φ θ z - φ θ' z| * |φ θ z + φ θ' z| := by
                rw [← abs_mul]; congr 1; ring
            _ = |φ θ z - φ θ' z| * (φ θ z + φ θ' z) := by
                rw [abs_of_nonneg (add_nonneg (hφ_nn θ z) (hφ_nn θ' z))]
            _ ≤ |φ θ z - φ θ' z| * 1 :=
                mul_le_mul_of_nonneg_left hsum_le1 (abs_nonneg _)
            _ = ‖(fParam θ - fParam θ') z‖ := by rw [mul_one, hn_diff]
            _ ≤ ballSupNorm 1 (fParam θ - fParam θ') := hsup_eq θ θ' z }
  have hm2_bdd : BddAbove (secondMomentSet μ (functionClass Θ fParam) 0 g (x₁ 0) (fun _ ↦ 1)) :=
    bddAbove_secondMomentSet_of_assumptions (hdm.x₁_subG 0) hΘ_param hlip
  have hnot_bdd :
      ¬ BddAbove (kurtosisRatioSet μ (functionClass Θ fParam) 0 g (x₁ 0) (fun _ ↦ 1)) := by
    rintro ⟨B, hB⟩
    let M := max B 1
    have hM_ge1 : 1 ≤ M := le_max_right _ _
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge1
    have hM1_pos : 0 < M + 1 := by linarith
    let δ : ℝ := 1 / (64 * (M + 1) ^ 2)
    have hδ_pos : 0 < δ :=
      div_pos zero_lt_one (mul_pos (by norm_num) (sq_pos_of_pos hM1_pos))
    have hδ_le_half : δ ≤ 1 / 2 := by
      dsimp [δ]
      refine div_le_div_of_nonneg_left zero_le_one (by norm_num) ?_
      nlinarith
    let θ_δ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 δ
    have hθ_norm : ‖θ_δ‖ = δ := by
      simp [θ_δ, abs_of_nonneg hδ_pos.le]
    have hθ_mem : θ_δ ∈ Θ := by
      rw [Metric.mem_closedBall, dist_zero_right, hθ_norm]
      exact hδ_le_half
    have hf_ne : fParam θ_δ ≠ 0 := by
      intro h0
      have hval := congr_arg (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0)
        (congr_fun h0 (EuclideanSpace.single 0 1))
      simp [fParam, φ, hθ_norm] at hval
      linarith
    obtain ⟨h4_low, h2_pos, h2_up⟩ := hmom_bounds θ_δ hθ_mem (by rw [hθ_norm]; exact hδ_pos)
    rw [hθ_norm] at h4_low h2_up
    have hsqrt_low : δ ^ 2 * Real.sqrt δ / 8 ≤
        Real.sqrt (∫ ω, ‖directDiff (fParam θ_δ) 0 g 0 (x₁ 0 ω)‖ ^ 4 ∂μ) := by
      have hrew : (δ / 2) ^ 4 * (δ / 4) = (δ ^ 2 / 8) ^ 2 * δ := by ring
      rw [hrew] at h4_low
      calc δ ^ 2 * Real.sqrt δ / 8
          = (δ ^ 2 / 8) * Real.sqrt δ := by ring
        _ = Real.sqrt ((δ ^ 2 / 8) ^ 2 * δ) := by
            rw [Real.sqrt_mul (sq_nonneg _),
              Real.sqrt_sq (div_nonneg (sq_nonneg δ) (by norm_num))]
        _ ≤ Real.sqrt (∫ ω, ‖directDiff (fParam θ_δ) 0 g 0 (x₁ 0 ω)‖ ^ 4 ∂μ) :=
            Real.sqrt_le_sqrt h4_low
    have hrat_low : M + 1 ≤
        Real.sqrt (∫ ω, ‖directDiff (fParam θ_δ) 0 g 0 (x₁ 0 ω)‖ ^ 4 ∂μ) /
          (∫ ω, ‖directDiff (fParam θ_δ) 0 g 0 (x₁ 0 ω)‖ ^ 2 ∂μ) := by
      have hsqrt_δ : Real.sqrt δ = 1 / (8 * (M + 1)) := by
        dsimp [δ]
        have hsq : (64 : ℝ) * (M + 1) ^ 2 = (8 * (M + 1)) ^ 2 := by ring
        rw [hsq, Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq (by linarith)]
      calc M + 1
          = (δ ^ 2 * Real.sqrt δ / 8) / δ ^ 3 := by
            rw [hsqrt_δ]
            dsimp only [δ]
            field_simp [hM1_pos.ne']
            norm_num
        _ ≤ (δ ^ 2 * Real.sqrt δ / 8) /
              (∫ ω, ‖directDiff (fParam θ_δ) 0 g 0 (x₁ 0 ω)‖ ^ 2 ∂μ) :=
            div_le_div_of_nonneg_left
              (div_nonneg (mul_nonneg (sq_nonneg δ) (Real.sqrt_nonneg δ)) (by norm_num))
              h2_pos h2_up
        _ ≤ Real.sqrt (∫ ω, ‖directDiff (fParam θ_δ) 0 g 0 (x₁ 0 ω)‖ ^ 4 ∂μ) /
              (∫ ω, ‖directDiff (fParam θ_δ) 0 g 0 (x₁ 0 ω)‖ ^ 2 ∂μ) :=
            div_le_div_of_nonneg_right hsqrt_low h2_pos.le
    have hrat_le :
        Real.sqrt (∫ ω, ‖directDiff (fParam θ_δ) 0 g 0 (x₁ 0 ω)‖ ^ 4 ∂μ) /
          (∫ ω, ‖directDiff (fParam θ_δ) 0 g 0 (x₁ 0 ω)‖ ^ 2 ∂μ) ≤ B :=
      hB ((mem_kurtosisRatioSet).mpr
        ⟨fParam θ_δ, (mem_functionClass).mpr ⟨θ_δ, hθ_mem, rfl⟩, hf_ne, 0, zero_lt_one, rfl⟩)
    have hB_le_M : B ≤ M := le_max_left _ _
    linarith
  exact ⟨μ, hprob, Θ, fParam, g, x₁, v, hdm, hΘ_param, hmom, hlip, hm2_bdd, hnot_bdd⟩

/-- **Counterexample (`README.md` `## Formalization Notes` Item 5a,
`lemma:assumption_example-full`)**: when `g_2(0) ≠ 0`, `trajMap g t z` need not lie in the unshifted
ball `B_{r'}(d_x)` of radius `r' = r * max_t ∏ L_{g,i}`, so
`‖G_{f,t}(z) - G_{f',t}(z)‖ ≤ K_G * ballSupNorm r' (f - f')` can fail for every `K_G : ℝ`. -/
theorem counterexample_assumption_example_nonzero_at_zero :
    ∃ (gUnary : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (f₁ f₂ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)),
      (∀ t : Fin 2, ∀ z z', ‖gUnary t z - gUnary t z'‖ ≤ 1 * ‖z - z'‖) ∧
        (∀ z z', ‖f₁ z - f₁ z'‖ ≤ 1 * ‖z - z'‖) ∧
        (∀ z z', ‖f₂ z - f₂ z'‖ ≤ 1 * ‖z - z'‖) ∧
        ballSupNorm 1 (f₁ - f₂) = 0 ∧
        ∃ z : EuclideanSpace ℝ (Fin 1), ‖z‖ ≤ 1 ∧
          ∀ K_G : ℝ, K_G * ballSupNorm 1 (f₁ - f₂) <
            ‖directDiff f₁ 0 (markovHistory gUnary) 1 z -
              directDiff f₂ 0 (markovHistory gUnary) 1 z‖ := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let gUnary : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun _ z ↦ z + e₀
  let f₁ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun z ↦ EuclideanSpace.single 0 (max (‖z‖ - 1) 0)
  let f₂ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  have hsup0 : ballSupNorm 1 (f₁ - f₂) = 0 := by
    rw [ballSupNorm_def]
    have hset : { y : ℝ | ∃ z : EuclideanSpace ℝ (Fin 1), ‖z‖ ≤ 1 ∧ y = ‖(f₁ - f₂) z‖ } = {0} := by
      ext y
      simp only [Set.mem_ofPred, Set.mem_singleton_iff]
      constructor
      · rintro ⟨z, hz, rfl⟩
        have h0 : max (‖z‖ - 1) 0 = 0 := max_eq_right (by linarith)
        simp [f₁, f₂, h0]
      · rintro rfl
        exact ⟨0, by simp, by simp [f₁, f₂]⟩
    rw [hset, csSup_singleton]
  refine ⟨gUnary, f₁, f₂, ?_, ?_, ?_, hsup0, e₀, ?_, ?_⟩
  · intro _ z z'; rw [one_mul]; simp [gUnary]
  · intro z z'
    rw [one_mul]
    have hsub : f₁ z - f₁ z' =
        EuclideanSpace.single 0 (max (‖z‖ - 1) 0 - max (‖z'‖ - 1) 0) := by
      ext j; fin_cases j; simp [f₁]
    rw [hsub, norm_euclidean_single]
    have hmax : |max (‖z‖ - 1) 0 - max (‖z'‖ - 1) 0| ≤ |‖z‖ - ‖z'‖| := by
      have h1 := abs_max_zero_sub_le (‖z‖ - 1) (‖z'‖ - 1)
      have h2 : |(‖z‖ - 1) - (‖z'‖ - 1)| = |‖z‖ - ‖z'‖| := by congr 1; ring
      exact h1.trans_eq h2
    exact hmax.trans (abs_norm_sub_norm_le z z')
  · intro _ _; simp [f₂]
  · simp [e₀]
  · intro K_G
    rw [hsup0, mul_zero]
    have htraj : trajMap (markovHistory gUnary) 1 e₀ = (2 : ℝ) • e₀ := by
      have h1 : (1 : Fin 2) = ⟨1, by decide⟩ := rfl
      rw [h1, trajMap_markovHistory_succ, trajMap_zero]
      ext j; fin_cases j; simp [gUnary, e₀]; ring
    have hnorm_2e : ‖(2 : ℝ) • e₀‖ = 2 := by
      rw [norm_smul, norm_euclidean_single]; norm_num
    rw [directDiff_eq, directDiff_eq, htraj, Pi.zero_apply, sub_zero, sub_zero]
    simp only [f₂, sub_zero, f₁, hnorm_2e, norm_euclidean_single]
    norm_num

/-- **Counterexample (`README.md` `## Formalization Notes` Item 5b,
`lemma:assumption_example-full`)**: even with positive radius `r = 1 / 10 > 0`, `g_1 = id`
(`g_1(0) = 0`), and `1`-Lipschitz `f₁, f₂, f*` (`L_F = 1`, `L_G = 2`, `C_max = 1`), the
un-doubled constant `max 1 (2 * r * L_G + 2 * C_max) = 12 / 5` is strictly too small
(`(12 / 5) * (1 / 2) = 6 / 5 < 7 / 4`), whereas `max 1 (2 * r * L_G + 4 * C_max)` holds. -/
theorem counterexample_assumption_example_two_cmax :
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let r : ℝ := 1 / 10
    let fStar : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ -e₀
    let f₁ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ e₀
    let f₂ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ (1 / 2 : ℝ) • e₀
    let gUnary : Fin 1 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ z ↦ z
    let g := markovHistory gUnary
    0 < r ∧ gUnary 0 0 = 0 ∧
      (∀ t : Fin 1, ∀ z z', ‖gUnary t z - gUnary t z'‖ ≤ 1 * ‖z - z'‖) ∧
      (∀ z z', ‖f₁ z - f₁ z'‖ ≤ 1 * ‖z - z'‖) ∧
      (∀ z z', ‖f₂ z - f₂ z'‖ ≤ 1 * ‖z - z'‖) ∧
      (∀ z z', ‖fStar z - fStar z'‖ ≤ 1 * ‖z - z'‖) ∧
      ‖f₁ (trajMap g 0 0)‖ ≤ 1 ∧ ‖f₂ (trajMap g 0 0)‖ ≤ 1 ∧ ‖fStar (trajMap g 0 0)‖ ≤ 1 ∧
      ∃ z : EuclideanSpace ℝ (Fin 1), ‖z‖ ≤ r ∧
        max 1 (2 * r * (2 * 1 * 1) + 2 * 1) * ballSupNorm (r * 1) (f₁ - f₂) <
          |‖directDiff f₁ fStar g 0 z‖ ^ 2 - ‖directDiff f₂ fStar g 0 z‖ ^ 2| := by
  intro e₀ r fStar f₁ f₂ gUnary g
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hsup : ballSupNorm (r * 1) (f₁ - f₂) = 1 / 2 := by
    rw [ballSupNorm_def]
    have hset : { y : ℝ | ∃ z : EuclideanSpace ℝ (Fin 1), ‖z‖ ≤ r * 1 ∧ y = ‖(f₁ - f₂) z‖ } =
        {1 / 2} := by
      ext y
      simp only [Set.mem_ofPred, Set.mem_singleton_iff]
      constructor
      · rintro ⟨z, _, rfl⟩
        have hsub : (f₁ - f₂) z = (1 / 2 : ℝ) • e₀ := by
          ext j; fin_cases j; simp [f₁, f₂, e₀]; ring
        rw [hsub, norm_smul, he₀_norm, mul_one]; norm_num
      · rintro rfl
        refine ⟨0, by norm_num [r], ?_⟩
        have hsub : (f₁ - f₂) 0 = (1 / 2 : ℝ) • e₀ := by
          ext j; fin_cases j; simp [f₁, f₂, e₀]; ring
        rw [hsub, norm_smul, he₀_norm, mul_one]; norm_num
    rw [hset, csSup_singleton]
  have htraj0 : trajMap g 0 0 = 0 := by
    have h0 : (0 : Fin 1) = ⟨0, Nat.one_pos⟩ := rfl
    rw [h0, trajMap_zero]
  have hd1 : ‖directDiff f₁ fStar g 0 0‖ = 2 := by
    have hsub : directDiff f₁ fStar g 0 0 = (2 : ℝ) • e₀ := by
      ext j; fin_cases j; simp [directDiff_eq, f₁, fStar, e₀]; ring
    rw [hsub, norm_smul, he₀_norm, mul_one]; norm_num
  have hd2 : ‖directDiff f₂ fStar g 0 0‖ = 3 / 2 := by
    have hsub : directDiff f₂ fStar g 0 0 = (3 / 2 : ℝ) • e₀ := by
      ext j; fin_cases j; simp [directDiff_eq, f₂, fStar, e₀]; ring
    rw [hsub, norm_smul, he₀_norm, mul_one]; norm_num
  refine ⟨by norm_num [r], rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, 0, ?_, ?_⟩
  · intro _ z z'; simp [gUnary]
  · intro _ _; simp [f₁]
  · intro _ _; simp [f₂]
  · intro _ _; simp [fStar]
  · simp [htraj0, f₁, he₀_norm]
  · simp only [htraj0, f₂, norm_smul, he₀_norm, mul_one]; norm_num
  · simp [htraj0, fStar, he₀_norm]
  · norm_num [r]
  · rw [hsup, hd1, hd2]; dsimp [r]; norm_num

/-- **Counterexample (`README.md` `## Formalization Notes` Item 6a, `prop:final_e_1_n`)**:
under all standing hypotheses of `prop:final_e_1_n` (`IsDataModel` with `0 < σ ∧ 2 * σ < r_x`,
`IsRealizableBoundedParam`, `HasFiniteDirectMoments`, and `IsDirectDiffLipschitz` coupling `K_G`),
replacing linear `ε` by `ε^2` in `(C + 1) * w_avg * K_G(r_x) * ε` fails on the good event where
`Q(f', C) ≤ 0` on the `ε`-net and `‖x_{1i}‖ ≤ r_x` (`Bsq = 0`). -/
theorem counterexample_prop_final_e1_eps_sq :
    ∃ (μ : Measure Bool) (_ : IsProbabilityMeasure μ)
      (Θ : Set (EuclideanSpace ℝ (Fin 2)))
      (fParam :
        EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (g : ∀ t : Fin 1, (Fin t.1 → EuclideanSpace ℝ (Fin 1)) → EuclideanSpace ℝ (Fin 1))
      (x₁ : Fin 1 → Bool → EuclideanSpace ℝ (Fin 1))
      (v : Fin 1 → Fin 1 → Bool → EuclideanSpace ℝ (Fin 1))
      (σ ν L_F L_G : ℝ) (K_G : ℝ → ℝ)
      (f₀ f_eps : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) (ε : ℝ),
      0 < σ ∧ 2 * σ < 1 ∧ 0 < ε ∧ ε < 1 ∧
        IsDataModel μ g x₁ v σ ν ∧
        IsRealizableBoundedParam Θ fParam 0 ∧
        HasFiniteDirectMoments μ (functionClass Θ fParam) 0 g (x₁ 0) ∧
        IsDirectDiffLipschitz Θ fParam 0 g (ballSupNorm 1) L_F L_G K_G ∧
        f₀ ∈ functionClass Θ fParam ∧
        f_eps ∈ functionClass Θ fParam ∧
        ballSupNorm 1 (f_eps - f₀) ≤ ε ∧
        Bsq (functionClass Θ fParam) g 0 (fun _ ↦ 1) 1 (x₁ 0) μ = 0 ∧
        QTerm {(0, 0)} (fun _ ↦ 1) g 0 f₀ (x₁ 0) x₁ μ 2 false ≤ 0 ∧
        2 * Bsq (functionClass Θ fParam) g 0 (fun _ ↦ 1) 1 (x₁ 0) μ +
          (2 + 1) * wAvg 1 (fun _ ↦ 1) * K_G 1 * ε ^ 2 <
          QTerm {(0, 0)} (fun _ ↦ 1) g 0 f_eps (x₁ 0) x₁ μ 2 false := by
  let μ : Measure Bool := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac true + Measure.dirac false)
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, smul_apply, add_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul]
    rw [show (1 : ℝ≥0∞) + 1 = 2 by norm_num, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
  have hint_bool : ∀ h_fn : Bool → ℝ, ∫ b, h_fn b ∂μ = (h_fn true + h_fn false) / 2 := by
    intro h_fn
    dsimp only [μ]
    rw [integral_smul_measure,
      integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
      integral_dirac, integral_dirac]
    simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
    ring
  have hint_bool_fn : ∀ h_fn : Bool → ℝ, Integrable h_fn μ := fun h_fn ↦ by
    dsimp only [μ]
    exact ((integrable_dirac (by simp)).add_measure (integrable_dirac (by simp))).smul_measure
      (by simp)
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  let σ : ℝ := 1 / 3
  let ν : ℝ := 1
  let x₁ : Fin 1 → Bool → EuclideanSpace ℝ (Fin 1) :=
    fun _ b ↦ if b then (1 / 3 : ℝ) • e₀ else -(1 / 3 : ℝ) • e₀
  let g : ∀ t : Fin 1, (Fin t.1 → EuclideanSpace ℝ (Fin 1)) → EuclideanSpace ℝ (Fin 1) :=
    fun _ _ ↦ 0
  let v : Fin 1 → Fin 1 → Bool → EuclideanSpace ℝ (Fin 1) := fun _ _ _ ↦ 0
  have htraj0 : ∀ (t : Fin 1) (z : EuclideanSpace ℝ (Fin 1)), trajMap g t z = z := by
    intro t z; fin_cases t; simp
  have hx₁_meas : ∀ i : Fin 1, Measurable (x₁ i) := fun _ ↦ Measurable.of_discrete
  have hx_norm : ∀ b : Bool, ‖x₁ 0 b‖ ≤ 1 := fun b ↦ by
    cases b <;> simp [x₁, norm_smul, he₀_norm] <;> norm_num
  have hsubG_x : HasSubgaussianMGF (fun b : Bool ↦ x₁ 0 b 0)
      (Real.toNNReal (σ ^ 2 / ((1 : ℕ) : ℝ))) μ := by
    have hmean : ∫ b : Bool, x₁ 0 b 0 ∂μ = 0 := by
      rw [hint_bool]; simp [x₁, e₀]
    have hae_mem : ∀ᵐ b ∂μ, x₁ 0 b 0 ∈ Set.Icc (-(1 / 3 : ℝ)) (1 / 3) :=
      .of_forall fun b ↦ by cases b <;> simp [x₁, e₀]
    have h := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (μ := μ)
      (X := fun b : Bool ↦ x₁ 0 b 0) (a := -(1 / 3)) (b := 1 / 3)
      (Measurable.of_discrete.aemeasurable) hae_mem hmean
    have hnorm : (‖(1 / 3 : ℝ) - -(1 / 3)‖₊ / 2) ^ 2 =
        Real.toNNReal (σ ^ 2 / ((1 : ℕ) : ℝ)) := by
      ext; simp [σ]; norm_num
    rwa [hnorm] at h
  have hdm : IsDataModel μ g x₁ v σ ν :=
    { sigma_nonneg := by norm_num [σ]
      nu_nonneg := zero_le_one
      g_meas := fun _ ↦ measurable_const
      x₁_meas := hx₁_meas
      x₁_indep := iIndepFun.of_subsingleton
      x₁_ident := fun i j ↦ by
        fin_cases i; fin_cases j; exact IdentDistrib.refl (hx₁_meas 0).aemeasurable
      x₁_subG := fun i ↦ by
        fin_cases i
        rw [isSubGaussianCoordVec_def]
        refine ⟨by norm_num [σ], iIndepFun.of_subsingleton, fun j ↦ ?_⟩
        fin_cases j; exact hsubG_x
      v_meas := fun _ _ ↦ measurable_const
      v_cond_indep := .of_forall fun _ ↦ iIndepFun_const_zero _
      v_cond_subG := fun _ _ _ ↦
        hasCondSubgaussianMGF_zero_const hx₁_meas μ (Real.toNNReal (ν ^ 2)) }
  let Θ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 3
  let bumpPos : ℝ → ℝ := fun u ↦ min (max (3 * u) 0) 1
  let bumpNeg : ℝ → ℝ := fun u ↦ min (max (-3 * u) 0) 1
  have hbpos_nn : ∀ u, 0 ≤ bumpPos u := fun _ ↦ le_min (le_max_right _ _) zero_le_one
  have hbpos_le1 : ∀ u, bumpPos u ≤ 1 := fun _ ↦ min_le_right _ _
  have hbneg_nn : ∀ u, 0 ≤ bumpNeg u := fun _ ↦ le_min (le_max_right _ _) zero_le_one
  have hbneg_le1 : ∀ u, bumpNeg u ≤ 1 := fun _ ↦ min_le_right _ _
  have hbpos_nonpos : ∀ {u}, u ≤ 0 → bumpPos u = 0 := fun {u} hu ↦ by
    dsimp [bumpPos]; rw [max_eq_right (by linarith : 3 * u ≤ 0), min_eq_left zero_le_one]
  have hbneg_nonneg : ∀ {u}, 0 ≤ u → bumpNeg u = 0 := fun {u} hu ↦ by
    dsimp [bumpNeg]; rw [max_eq_right (by linarith : -3 * u ≤ 0), min_eq_left zero_le_one]
  have hbpos_ge : ∀ {u}, 1 / 3 ≤ u → bumpPos u = 1 := fun {u} hu ↦ by
    dsimp [bumpPos]
    rw [max_eq_left (by linarith : (0 : ℝ) ≤ 3 * u), min_eq_right (by linarith : 1 ≤ 3 * u)]
  have hbneg_le : ∀ {u}, u ≤ -(1 / 3) → bumpNeg u = 1 := fun {u} hu ↦ by
    dsimp [bumpNeg]
    rw [max_eq_left (by linarith : (0 : ℝ) ≤ -3 * u), min_eq_right (by linarith : 1 ≤ -3 * u)]
  have hbpos_lip : ∀ u v, |bumpPos u - bumpPos v| ≤ 3 * |u - v| := fun u v ↦ by
    have h1 := abs_min_one_sub_le (max (3 * u) 0) (max (3 * v) 0)
    have h2 := abs_max_zero_sub_le (3 * u) (3 * v)
    rw [show 3 * u - 3 * v = 3 * (u - v) by ring, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 3)] at h2
    exact h1.trans h2
  have hbneg_lip : ∀ u v, |bumpNeg u - bumpNeg v| ≤ 3 * |u - v| := fun u v ↦ by
    have h1 := abs_min_one_sub_le (max (-3 * u) 0) (max (-3 * v) 0)
    have h2 := abs_max_zero_sub_le (-3 * u) (-3 * v)
    rw [show -3 * u - -3 * v = -(3 * (u - v)) by ring, abs_neg, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 3)] at h2
    exact h1.trans h2
  let φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun θ z ↦ θ 0 * bumpPos (z 0) + θ 1 * bumpNeg (z 0)
  let fParam :
      EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun θ z ↦ EuclideanSpace.single 0 (φ θ z)
  have hfParam_zero : fParam 0 = 0 := by
    ext z j; fin_cases j; simp [fParam, φ]
  have hΘ_param : IsRealizableBoundedParam Θ fParam 0 :=
    { theta_bounded := Metric.isBounded_closedBall
      realizable := ⟨0, Metric.mem_closedBall_self (by norm_num), hfParam_zero⟩ }
  have hcoord_le2 : ∀ (θ : EuclideanSpace ℝ (Fin 2)) (i : Fin 2), |θ i| ≤ ‖θ‖ := fun θ i ↦ by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le θ i
  have hcoord_le1 : ∀ (z : EuclideanSpace ℝ (Fin 1)) (i : Fin 1), |z i| ≤ ‖z‖ := fun z i ↦ by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z i
  have hφ_lip_θ : ∀ θ θ' z, |φ θ z - φ θ' z| ≤ ‖θ - θ'‖ := fun θ θ' z ↦ by
    have hdiff : φ θ z - φ θ' z =
        (θ 0 - θ' 0) * bumpPos (z 0) + (θ 1 - θ' 1) * bumpNeg (z 0) := by
      dsimp [φ]; ring
    rw [hdiff]
    rcases le_total (z 0) 0 with hz | hz
    · rw [hbpos_nonpos hz, mul_zero, zero_add, abs_mul, abs_of_nonneg (hbneg_nn _)]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hbneg_le1 _)).trans
        (by simpa [Pi.sub_apply] using hcoord_le2 (θ - θ') 1)
    · rw [hbneg_nonneg hz, mul_zero, add_zero, abs_mul, abs_of_nonneg (hbpos_nn _)]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hbpos_le1 _)).trans
        (by simpa [Pi.sub_apply] using hcoord_le2 (θ - θ') 0)
  have hφ_bound : ∀ θ ∈ Θ, ∀ z, |φ θ z| ≤ 3 := fun θ hθ z ↦ by
    have hθ_le : ‖θ‖ ≤ 3 := by simpa [Θ, Metric.mem_closedBall, dist_zero_right] using hθ
    have h0 : φ 0 z = 0 := by simp [φ]
    have h1 := hφ_lip_θ θ 0 z
    rw [h0, sub_zero, sub_zero] at h1
    exact h1.trans hθ_le
  have hφ_lip_z : ∀ θ ∈ Θ, ∀ z z', |φ θ z - φ θ z'| ≤ 18 * ‖z - z'‖ := fun θ hθ z z' ↦ by
    have hθ_le : ‖θ‖ ≤ 3 := by simpa [Θ, Metric.mem_closedBall, dist_zero_right] using hθ
    have h0_le : |θ 0| ≤ 3 := (hcoord_le2 θ 0).trans hθ_le
    have h1_le : |θ 1| ≤ 3 := (hcoord_le2 θ 1).trans hθ_le
    have hz_le : |z 0 - z' 0| ≤ ‖z - z'‖ := by
      simpa [Pi.sub_apply] using hcoord_le1 (z - z') 0
    have hdiff : φ θ z - φ θ z' =
        θ 0 * (bumpPos (z 0) - bumpPos (z' 0)) +
          θ 1 * (bumpNeg (z 0) - bumpNeg (z' 0)) := by
      dsimp [φ]; ring
    rw [hdiff]
    calc |θ 0 * (bumpPos (z 0) - bumpPos (z' 0)) + θ 1 * (bumpNeg (z 0) - bumpNeg (z' 0))|
        ≤ |θ 0 * (bumpPos (z 0) - bumpPos (z' 0))| +
            |θ 1 * (bumpNeg (z 0) - bumpNeg (z' 0))| := abs_add_le _ _
      _ = |θ 0| * |bumpPos (z 0) - bumpPos (z' 0)| +
            |θ 1| * |bumpNeg (z 0) - bumpNeg (z' 0)| := by rw [abs_mul, abs_mul]
      _ ≤ 3 * (3 * |z 0 - z' 0|) + 3 * (3 * |z 0 - z' 0|) :=
          add_le_add (mul_le_mul h0_le (hbpos_lip _ _) (abs_nonneg _) (by norm_num))
            (mul_le_mul h1_le (hbneg_lip _ _) (abs_nonneg _) (by norm_num))
      _ = 18 * |z 0 - z' 0| := by ring
      _ ≤ 18 * ‖z - z'‖ := mul_le_mul_of_nonneg_left hz_le (by norm_num)
  have hsup_eq : ∀ θ θ' z,
      ‖(fParam θ - fParam θ') z‖ ≤ ballSupNorm 1 (fParam θ - fParam θ') := by
    intro θ θ' z
    let u₁ : ℝ := min (max (z 0) (-(1 / 3))) (1 / 3)
    let z₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 u₁
    have hu₁_abs : |u₁| ≤ 1 / 3 := by
      rw [abs_le]; constructor
      · exact le_min (le_max_right _ _) (by norm_num)
      · exact min_le_right _ _
    have hz₁_le : ‖z₁‖ ≤ 1 := by
      simpa [z₁, norm_euclidean_single] using hu₁_abs.trans (by norm_num)
    have hz₁_0 : z₁ 0 = u₁ := by simp [z₁]
    have hbp_eq : bumpPos (z₁ 0) = bumpPos (z 0) := by
      rw [hz₁_0]
      rcases le_total (z 0) (-(1 / 3)) with hlo | hlo
      · have hu_eq : u₁ = -(1 / 3) := by
          dsimp [u₁]; rw [max_eq_right hlo, min_eq_left (by norm_num)]
        rw [hu_eq, hbpos_nonpos (by norm_num), hbpos_nonpos (by linarith)]
      · rcases le_total (1 / 3) (z 0) with hhi | hhi
        · have hu_eq : u₁ = 1 / 3 := by
            dsimp [u₁]; rw [max_eq_left (by linarith), min_eq_right hhi]
          rw [hu_eq, hbpos_ge le_rfl, hbpos_ge hhi]
        · have hu_eq : u₁ = z 0 := by
            dsimp [u₁]; rw [max_eq_left hlo, min_eq_left hhi]
          rw [hu_eq]
    have hbn_eq : bumpNeg (z₁ 0) = bumpNeg (z 0) := by
      rw [hz₁_0]
      rcases le_total (z 0) (-(1 / 3)) with hlo | hlo
      · have hu_eq : u₁ = -(1 / 3) := by
          dsimp [u₁]; rw [max_eq_right hlo, min_eq_left (by norm_num)]
        rw [hu_eq, hbneg_le le_rfl, hbneg_le hlo]
      · rcases le_total (1 / 3) (z 0) with hhi | hhi
        · have hu_eq : u₁ = 1 / 3 := by
            dsimp [u₁]; rw [max_eq_left (by linarith), min_eq_right hhi]
          rw [hu_eq, hbneg_nonneg (by norm_num), hbneg_nonneg (by linarith)]
        · have hu_eq : u₁ = z 0 := by
            dsimp [u₁]; rw [max_eq_left hlo, min_eq_left hhi]
          rw [hu_eq]
    have hval_eq : ‖(fParam θ - fParam θ') z‖ = ‖(fParam θ - fParam θ') z₁‖ := by
      simp only [Pi.sub_apply, fParam, φ, hbp_eq, hbn_eq]
    rw [hval_eq, ballSupNorm_def]
    refine le_csSup ⟨‖θ - θ'‖, ?_⟩ ⟨z₁, hz₁_le, rfl⟩
    rintro _ ⟨w, _, rfl⟩
    have hw_norm : ‖(fParam θ - fParam θ') w‖ = |φ θ w - φ θ' w| := by
      have hsub : (fParam θ - fParam θ') w = EuclideanSpace.single 0 (φ θ w - φ θ' w) := by
        ext j; fin_cases j; simp [fParam]
      rw [hsub, norm_euclidean_single]
    rw [hw_norm]
    exact hφ_lip_θ θ θ' w
  have hmom : HasFiniteDirectMoments μ (functionClass Θ fParam) 0 g (x₁ 0) := by
    refine
      { directDiff_meas := fun f hf t ↦ by
          rcases Subsingleton.elim t 0 with rfl
          rcases (mem_functionClass).mp hf with ⟨θ, _, rfl⟩
          have heq : directDiff (fParam θ) 0 g 0 = fParam θ := by
            ext z j; rw [directDiff_eq, htraj0, Pi.zero_apply, sub_zero]
          rw [heq]
          refine continuous_euclidean_single_zero.comp ?_ |>.measurable
          have hcont0 : Continuous (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) :=
            Metric.continuous_iff.mpr fun z δ hδ ↦ ⟨δ, hδ, fun z' hz' ↦ by
              simpa [Real.dist_eq] using
                (hcoord_le1 (z' - z) 0).trans_lt (by simpa [dist_eq_norm] using hz')⟩
          have hbp_c : Continuous (fun z : EuclideanSpace ℝ (Fin 1) ↦ bumpPos (z 0)) :=
            ((continuous_const.mul hcont0).max continuous_const).min continuous_const
          have hbn_c : Continuous (fun z : EuclideanSpace ℝ (Fin 1) ↦ bumpNeg (z 0)) :=
            ((continuous_const.mul hcont0).max continuous_const).min continuous_const
          exact (continuous_const.mul hbp_c).add (continuous_const.mul hbn_c)
        fourth_integrable := fun _ _ _ ↦ hint_bool_fn _
        second_integrable := fun _ _ _ ↦ hint_bool_fn _
        second_pos := fun f hf hne t ↦ by
          rcases Subsingleton.elim t 0 with rfl
          rcases (mem_functionClass).mp hf with ⟨θ, _, rfl⟩
          have hθ_ne : θ ≠ 0 := fun h0 ↦ hne (h0 ▸ hfParam_zero)
          have hnot : ¬ (θ 0 = 0 ∧ θ 1 = 0) := by
            rintro ⟨h0, h1⟩
            apply hθ_ne
            ext j; fin_cases j <;> simp [h0, h1]
          have hφ_true : φ θ (x₁ 0 true) = θ 0 := by
            have hx_t : x₁ 0 true 0 = 1 / 3 := by simp [x₁, e₀]
            dsimp [φ]; rw [hx_t, hbpos_ge le_rfl, hbneg_nonneg (by norm_num)]; ring
          have hφ_false : φ θ (x₁ 0 false) = θ 1 := by
            have hx_f : x₁ 0 false 0 = -(1 / 3) := by simp [x₁, e₀]
            dsimp [φ]; rw [hx_f, hbpos_nonpos (by norm_num), hbneg_le le_rfl]; ring
          have heval : ∫ ω, ‖directDiff (fParam θ) 0 g 0 (x₁ 0 ω)‖ ^ 2 ∂μ =
              (θ 0 ^ 2 + θ 1 ^ 2) / 2 := by
            rw [hint_bool]
            have ht : ‖directDiff (fParam θ) 0 g 0 (x₁ 0 true)‖ ^ 2 = θ 0 ^ 2 := by
              rw [directDiff_eq, htraj0, Pi.zero_apply, sub_zero]
              simp [fParam, hφ_true]
            have hf' : ‖directDiff (fParam θ) 0 g 0 (x₁ 0 false)‖ ^ 2 = θ 1 ^ 2 := by
              rw [directDiff_eq, htraj0, Pi.zero_apply, sub_zero]
              simp [fParam, hφ_false]
            rw [ht, hf']
          rw [heval]
          have hpos_sum : 0 < θ 0 ^ 2 + θ 1 ^ 2 := by
            by_cases h0 : θ 0 = 0
            · have h1 : θ 1 ≠ 0 := fun h1 ↦ hnot ⟨h0, h1⟩
              linarith [sq_pos_of_ne_zero h1, sq_nonneg (θ 0)]
            · linarith [sq_pos_of_ne_zero h0, sq_nonneg (θ 1)]
          linarith }
  have hlip : IsDirectDiffLipschitz Θ fParam 0 g (ballSupNorm 1) 1 18 (fun _ ↦ 6) :=
    { normF_nonneg := ballSupNorm_nonneg 1
      normF_neg := ballSupNorm_neg 1
      L_F_pos := zero_lt_one
      L_G_pos := by norm_num
      K_G_nonneg := fun _ _ ↦ by norm_num
      fParam_lipschitz := fun θ _ θ' _ ↦ by
        rw [one_mul, ballSupNorm_def]
        refine csSup_le ⟨‖(fParam θ - fParam θ') 0‖, 0, by simp, rfl⟩ ?_
        rintro _ ⟨w, _, rfl⟩
        have hw_norm : ‖(fParam θ - fParam θ') w‖ = |φ θ w - φ θ' w| := by
          have hsub : (fParam θ - fParam θ') w = EuclideanSpace.single 0 (φ θ w - φ θ' w) := by
            ext j; fin_cases j; simp [fParam]
          rw [hsub, norm_euclidean_single]
        rw [hw_norm]
        exact hφ_lip_θ θ θ' w
      directDiff_lipschitz_z := fun f hf t z z' ↦ by
        rcases Subsingleton.elim t 0 with rfl
        rcases (mem_functionClass).mp hf with ⟨θ, hθ, rfl⟩
        rw [directDiff_eq, directDiff_eq, htraj0, htraj0, Pi.zero_apply, Pi.zero_apply,
          sub_zero, sub_zero]
        have hsub : fParam θ z - fParam θ z' = EuclideanSpace.single 0 (φ θ z - φ θ z') := by
          ext j; fin_cases j; simp [fParam]
        rw [hsub, norm_euclidean_single]
        exact hφ_lip_z θ hθ z z'
      directDiff_lipschitz_f := fun _ _ f hf f' hf' t z _ ↦ by
        rcases Subsingleton.elim t 0 with rfl
        rcases (mem_functionClass).mp hf with ⟨θ, _, rfl⟩
        rcases (mem_functionClass).mp hf' with ⟨θ', _, rfl⟩
        rw [directDiff_eq, directDiff_eq, htraj0, Pi.zero_apply, sub_zero, sub_zero]
        calc ‖fParam θ z - fParam θ' z‖
            ≤ ballSupNorm 1 (fParam θ - fParam θ') := hsup_eq θ θ' z
          _ ≤ 6 * ballSupNorm 1 (fParam θ - fParam θ') := by
              linarith [ballSupNorm_nonneg 1 (fParam θ - fParam θ')]
      directDiff_sq_lipschitz_f := fun _ _ f hf f' hf' t z _ ↦ by
        rcases Subsingleton.elim t 0 with rfl
        rcases (mem_functionClass).mp hf with ⟨θ, hθ, rfl⟩
        rcases (mem_functionClass).mp hf' with ⟨θ', hθ', rfl⟩
        rw [directDiff_eq, directDiff_eq, htraj0, Pi.zero_apply, sub_zero, sub_zero]
        have hn1 : ‖fParam θ z‖ ≤ 3 := by
          simpa [fParam, norm_euclidean_single] using hφ_bound θ hθ z
        have hn2 : ‖fParam θ' z‖ ≤ 3 := by
          simpa [fParam, norm_euclidean_single] using hφ_bound θ' hθ' z
        have hdiff_le : |‖fParam θ z‖ - ‖fParam θ' z‖| ≤ ballSupNorm 1 (fParam θ - fParam θ') :=
          (abs_norm_sub_norm_le _ _).trans (hsup_eq θ θ' z)
        calc |‖fParam θ z‖ ^ 2 - ‖fParam θ' z‖ ^ 2|
            = |‖fParam θ z‖ - ‖fParam θ' z‖| * (‖fParam θ z‖ + ‖fParam θ' z‖) := by
              rw [show ‖fParam θ z‖ ^ 2 - ‖fParam θ' z‖ ^ 2 =
                  (‖fParam θ z‖ - ‖fParam θ' z‖) * (‖fParam θ z‖ + ‖fParam θ' z‖) by ring,
                abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
          _ ≤ 6 * |‖fParam θ z‖ - ‖fParam θ' z‖| := by
              rw [mul_comm]
              exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
          _ ≤ 6 * ballSupNorm 1 (fParam θ - fParam θ') :=
              mul_le_mul_of_nonneg_left hdiff_le (by norm_num) }
  let ε : ℝ := 1 / 10
  let θ₀ : EuclideanSpace ℝ (Fin 2) :=
    EuclideanSpace.single 0 (Real.sqrt 3) + EuclideanSpace.single 1 1
  let θ_eps : EuclideanSpace ℝ (Fin 2) :=
    EuclideanSpace.single 0 (Real.sqrt 3 + ε) + EuclideanSpace.single 1 (1 - ε)
  have hsqrt3_lt2 : Real.sqrt 3 < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hθ₀_mem : θ₀ ∈ Θ := by
    dsimp only [Θ]
    rw [Metric.mem_closedBall, dist_zero_right,
      ← sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 3), EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two]
    simp [θ₀]
    norm_num [hsq3]
  have hθ_eps_mem : θ_eps ∈ Θ := by
    dsimp only [Θ]
    rw [Metric.mem_closedBall, dist_zero_right,
      ← sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 3), EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two]
    simp [θ_eps]
    dsimp [ε]; nlinarith [hsq3, hsqrt3_lt2]
  let f₀ := fParam θ₀
  let f_eps := fParam θ_eps
  have hbsq0 : Bsq (functionClass Θ fParam) g 0 (fun _ ↦ 1) 1 (x₁ 0) μ = 0 := by
    apply le_antisymm
    · refine Bsq_le_of_forall ⟨0, hfParam_zero ▸ mem_functionClass.mpr
          ⟨0, Metric.mem_closedBall_self (by norm_num), rfl⟩⟩ fun f _ ↦ ?_
      have htrunc : ∀ b : Bool,
          truncDirectDiff f 0 g 1 0 (x₁ 0 b) = directDiff f 0 g 0 (x₁ 0 b) :=
        fun b ↦ truncDirectDiff_eq_of_norm_le f 0 g 0 (hx_norm b)
      simp_rw [Fin.sum_univ_one, htrunc, sub_self, integral_zero, mul_zero, abs_zero, le_rfl]
    · rw [Bsq_def]
      refine le_trans (abs_nonneg _)
        (le_csSup ⟨0, ?_⟩ ⟨f₀, mem_functionClass.mpr ⟨θ₀, hθ₀_mem, rfl⟩, rfl⟩)
      rintro _ ⟨f, _, rfl⟩
      have htrunc : ∀ b : Bool,
          truncDirectDiff f 0 g 1 0 (x₁ 0 b) = directDiff f 0 g 0 (x₁ 0 b) :=
        fun b ↦ truncDirectDiff_eq_of_norm_le f 0 g 0 (hx_norm b)
      simp_rw [Fin.sum_univ_one, htrunc, sub_self, integral_zero, mul_zero, abs_zero, le_rfl]
  have hsup_le : ballSupNorm 1 (f_eps - f₀) ≤ ε := by
    have hdiff_le : ∀ z, |φ θ_eps z - φ θ₀ z| ≤ ε := fun z ↦ by
      have hdiff : φ θ_eps z - φ θ₀ z = ε * bumpPos (z 0) + (-ε) * bumpNeg (z 0) := by
        dsimp [φ, θ_eps, θ₀]; simp; ring
      rw [hdiff]
      rcases le_total (z 0) 0 with hz | hz
      · rw [hbpos_nonpos hz, mul_zero, zero_add, abs_mul, abs_neg,
          abs_of_nonneg (by dsimp [ε]; norm_num), abs_of_nonneg (hbneg_nn _)]
        exact mul_le_of_le_one_right (by dsimp [ε]; norm_num) (hbneg_le1 _)
      · rw [hbneg_nonneg hz, mul_zero, add_zero, abs_mul,
          abs_of_nonneg (by dsimp [ε]; norm_num), abs_of_nonneg (hbpos_nn _)]
        exact mul_le_of_le_one_right (by dsimp [ε]; norm_num) (hbpos_le1 _)
    rw [ballSupNorm_def]
    refine csSup_le ⟨‖(f_eps - f₀) 0‖, 0, by simp, rfl⟩ ?_
    rintro _ ⟨z, _, rfl⟩
    have hsub : (f_eps - f₀) z = EuclideanSpace.single 0 (φ θ_eps z - φ θ₀ z) := by
      ext j; fin_cases j; simp [f_eps, f₀, fParam]
    rw [hsub, norm_euclidean_single]
    exact hdiff_le z
  have hcnt1 : taskSampleCount ({(0, 0)} : Finset (Fin 1 × Fin 1)) 0 = 1 := by
    rw [taskSampleCount_def, rowSet_def]; decide
  have hφ_true : ∀ θ, φ θ (x₁ 0 true) = θ 0 := fun θ ↦ by
    have hx_t : x₁ 0 true 0 = 1 / 3 := by simp [x₁, e₀]
    dsimp [φ]; rw [hx_t, hbpos_ge le_rfl, hbneg_nonneg (by norm_num)]; ring
  have hφ_false : ∀ θ, φ θ (x₁ 0 false) = θ 1 := fun θ ↦ by
    have hx_f : x₁ 0 false 0 = -(1 / 3) := by simp [x₁, e₀]
    dsimp [φ]; rw [hx_f, hbpos_nonpos (by norm_num), hbneg_le le_rfl]; ring
  have hQ0 : QTerm {(0, 0)} (fun _ ↦ 1) g 0 f₀ (x₁ 0) x₁ μ 2 false = 0 := by
    rw [QTerm_def, Finset.sum_singleton, hcnt1, hint_bool]
    have ht : ‖directDiff f₀ 0 g 0 (x₁ 0 true)‖ ^ 2 = 3 := by
      rw [directDiff_eq, htraj0, Pi.zero_apply, sub_zero]
      simp [f₀, fParam, hφ_true, θ₀]
    have hf : ‖directDiff f₀ 0 g 0 (x₁ 0 false)‖ ^ 2 = 1 := by
      rw [directDiff_eq, htraj0, Pi.zero_apply, sub_zero]
      simp [f₀, fParam, hφ_false, θ₀]
    rw [ht, hf]; norm_num
  have hQ_eps : QTerm {(0, 0)} (fun _ ↦ 1) g 0 f_eps (x₁ 0) x₁ μ 2 false =
      ((Real.sqrt 3 + ε) ^ 2 + (1 - ε) ^ 2) / 2 - 2 * (1 - ε) ^ 2 := by
    rw [QTerm_def, Finset.sum_singleton, hcnt1, hint_bool]
    have ht : ‖directDiff f_eps 0 g 0 (x₁ 0 true)‖ ^ 2 = (Real.sqrt 3 + ε) ^ 2 := by
      rw [directDiff_eq, htraj0, Pi.zero_apply, sub_zero]
      simp [f_eps, fParam, hφ_true, θ_eps]
    have hf : ‖directDiff f_eps 0 g 0 (x₁ 0 false)‖ ^ 2 = (1 - ε) ^ 2 := by
      rw [directDiff_eq, htraj0, Pi.zero_apply, sub_zero]
      simp [f_eps, fParam, hφ_false, θ_eps]
    rw [ht, hf]; norm_num
  refine ⟨μ, hprob, Θ, fParam, g, x₁, v, σ, ν, 1, 18, fun _ ↦ 6, f₀, f_eps, ε,
    by norm_num [σ], by norm_num [σ], by norm_num [ε], by norm_num [ε],
    hdm, hΘ_param, hmom, hlip, mem_functionClass.mpr ⟨θ₀, hθ₀_mem, rfl⟩,
    mem_functionClass.mpr ⟨θ_eps, hθ_eps_mem, rfl⟩, hsup_le, hbsq0, hQ0.le, ?_⟩
  rw [hbsq0, hQ_eps, wAvg_def, Fin.sum_univ_one]
  have hsqrt3_pos : (1 : ℝ) < Real.sqrt 3 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  dsimp [ε]
  nlinarith [hsq3]

/-- **Counterexample (`README.md` `## Formalization Notes` Item 6b, Appendix B radius algebra)**:
the inequality `(a + b)^α ≤ α * (a^α + b^α)` is false for `0 < α < 1`
(e.g. `α = 1 / 2`, `a = b = 1`), where `2^α * (a^α + b^α)` is required. -/
theorem counterexample_rpow_add_alpha_factor :
    let α : ℝ := 1 / 2
    0 < α ∧ α * ((1 : ℝ) ^ α + (1 : ℝ) ^ α) < ((1 : ℝ) + 1) ^ α := by
  refine ⟨by norm_num, ?_⟩
  rw [Real.one_rpow, show (1 : ℝ) + 1 = 2 by norm_num, ← Real.sqrt_eq_rpow]
  have hlt : (1 : ℝ) < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-- **Counterexample (`README.md` `## Formalization Notes` Item 6c, Appendix B radius algebra)**:
`(16 * σ / √d_x)^α` equals `16^α * σ^α / d_x^(α / 2)` rather than
`(1 / 16)^α * σ^α / d_x^(α / 2)`. -/
theorem counterexample_rpow_sixteen_inv :
    let σ : ℝ := 1
    let d_x : ℕ := 1
    let α : ℝ := 2
    (1 / 16 : ℝ) ^ α * σ ^ α / (d_x : ℝ) ^ (α / 2) <
      (16 * σ / Real.sqrt (d_x : ℝ)) ^ α := by
  norm_num

end FormalizationNoteCounterexamples

end Papers.arxiv_2604_17578
