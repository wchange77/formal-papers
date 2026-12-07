module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olaf Yunus Laitinen Imanov, Rana Irem
   Turhan, Isgandar Jafarli, "When Does Cheap Physics Help? Gated Multi-Fidelity
   Physics-Informed Networks with Provable Sample Savings and Conformal Guarantees",
   arXiv:2602.01176 (v1), https://arxiv.org/abs/2602.01176. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_01176.ConformalCoverage
public import Papers.arxiv_2602_01176.Defs
public import Papers.arxiv_2602_01176.KernelRidgeRisk
public import Papers.arxiv_2602_01176.SampleSavings
public import Papers.arxiv_2602_01176.ValidationSelection

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Non-Vacuity Witnesses for Gated Multi-Fidelity Surrogates

Unconditional, non-degenerate joint-hypothesis non-vacuity witnesses for all four headline theorems
of `arXiv:2602.01176`, constructed on canonical `Mathlib` and `PaperLib` carriers:

- `Papers.arxiv_2602_01176.nonvacuity_thm_krr`: concrete 2D RKHS `EuclideanSpace ℝ (Fin 2)` over
  `Z = Fin 2` with `N = 2` design points, independent Rademacher noise on `Fin 2 → Bool`, and
  nonzero fields `uHF = ![4, 0]`, `uLF = ![2, 0]`, instantiating `thm_krr_exact`, `thm_krr`,
  `thm_krr_direct`, and `thm_krr_residual_learner`.
- `Papers.arxiv_2602_01176.nonvacuity_cor_savings`: polynomial effective-dimension capacity
  verification `df(λ) ≤ 2 λ^{-1/2}` on `(0, 1]`, sample bound verification `N(3; uHF - uLF) ≤ 2`,
  and exact savings ratio `N(3; uHF - uLF) / N(3; uHF) = 1 / 2`, instantiating
  `cor_savings_fixedDesignRisk`, `cor_savings_residual_risk`, and `cor_savings_ratio`.
- `Papers.arxiv_2602_01176.nonvacuity_prop_select`: two candidate predictors on `Bool` evaluated
  on `n_v = 2` independent validation samples with `[0, 1]`-bounded absolute loss, instantiating
  `prop_select_models`.
- `Papers.arxiv_2602_01176.nonvacuity_thm_conformal`: split-conformal simultaneous coverage
  `1 / 2 ≤ coverage ≤ 5 / 6` across a 2-point evaluation grid for `n = 2` calibration solves and
  `1` test solve on `unitCubeMeasure (Fin 3)` and `boolHalf.prod (unitCubeMeasure (Fin 3))` with
  non-trivial random training data, instantiating `thm_conformal_lower`, `thm_conformal_upper`,
  `thm_conformal_lower_of_indep`, and `thm_conformal_upper_of_indep`.
-/

namespace Papers.arxiv_2602_01176

open MeasureTheory ProbabilityTheory Real

open scoped ENNReal Topology

section Helpers

/-! ### 1. Concrete 2D RKHS on `EuclideanSpace ℝ (Fin 2)` -/

@[instance_reducible]
private noncomputable def instRKHSFinTwo :
    RKHS ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2) ℝ where
  coeCLM := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).toContinuousLinearMap
  coeCLM_injective := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).injective

attribute [local instance] instRKHSFinTwo

private lemma rkhsFinTwo_kerFun_one (i : Fin 2) :
    RKHS.kerFun (EuclideanSpace ℝ (Fin 2)) i (1 : ℝ) = EuclideanSpace.single i 1 := by
  refine ext_inner_left ℝ fun f ↦ ?_
  rw [RKHS.inner_kerFun, RCLike.inner_apply, conj_trivial, one_mul,
    EuclideanSpace.inner_single_right, conj_trivial, one_mul]
  rfl

private lemma rkhsFinTwo_gramMatrix_id :
    rkhsGramMatrix (EuclideanSpace ℝ (Fin 2)) (id : Fin 2 → Fin 2) =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  rw [rkhsGramMatrix_apply, id_eq, id_eq, rkhsFinTwo_kerFun_one i, rkhsFinTwo_kerFun_one j,
    EuclideanSpace.inner_single_left, conj_trivial, one_mul, Matrix.one_apply]
  change (Pi.single j (1 : ℝ) : Fin 2 → ℝ) i = if i = j then 1 else 0
  by_cases hij : i = j <;> simp [hij]

private lemma rkhsFinTwo_scaledKernel_id :
    rkhsScaledKernel (EuclideanSpace ℝ (Fin 2)) (id : Fin 2 → Fin 2) =
      (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [rkhsScaledKernel_def, rkhsFinTwo_gramMatrix_id]
  norm_num

private lemma rkhsFinTwo_effectiveDim_id {lam : ℝ} (hlam : 0 < lam) :
    effectiveDim (rkhsScaledKernel (EuclideanSpace ℝ (Fin 2)) (id : Fin 2 → Fin 2)) lam =
      2 / (2 * lam + 1) ^ 2 := by
  have hpos : 0 < 1 / 2 + lam := by linarith
  have hadd : rkhsScaledKernel (EuclideanSpace ℝ (Fin 2)) (id : Fin 2 → Fin 2) +
      lam • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      (1 / 2 + lam) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [rkhsFinTwo_scaledKernel_id, ← add_smul]
  have hinv : ((1 / 2 + lam) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ =
      (1 / 2 + lam)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul,
      Matrix.mul_one]
  rw [effectiveDim_def]
  change
    Matrix.trace
        ((rkhsScaledKernel (EuclideanSpace ℝ (Fin 2)) (id : Fin 2 → Fin 2)) ^ 2 *
          ((rkhsScaledKernel (EuclideanSpace ℝ (Fin 2)) (id : Fin 2 → Fin 2) +
              lam • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹) ^ 2) =
      2 / (2 * lam + 1) ^ 2
  rw [hadd, hinv, rkhsFinTwo_scaledKernel_id, sq, sq]
  simp only [Matrix.mul_smul, smul_smul, Matrix.mul_one,
    Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul]
  field_simp [hpos.ne']
  ring

private noncomputable def uHF_witness : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![4, 0]

private noncomputable def uLF_witness : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![2, 0]

private lemma uHF_witness_norm_sq : ‖uHF_witness‖ ^ 2 = 16 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [uHF_witness, Fin.sum_univ_two]
  norm_num

private lemma uHF_witness_norm : ‖uHF_witness‖ = 4 := by
  have hsq : ‖uHF_witness‖ ^ 2 = (4 : ℝ) ^ 2 := by linarith [uHF_witness_norm_sq]
  nlinarith [norm_nonneg uHF_witness]

private lemma uLF_witness_norm_sq : ‖uLF_witness‖ ^ 2 = 4 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [uLF_witness, Fin.sum_univ_two]
  norm_num

private lemma uLF_witness_norm : ‖uLF_witness‖ = 2 := by
  have hsq : ‖uLF_witness‖ ^ 2 = (2 : ℝ) ^ 2 := by linarith [uLF_witness_norm_sq]
  nlinarith [norm_nonneg uLF_witness]

private lemma uHF_sub_uLF_norm_sq : ‖uHF_witness - uLF_witness‖ ^ 2 = 4 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [uHF_witness, uLF_witness, Fin.sum_univ_two]
  norm_num

private lemma uHF_sub_uLF_norm : ‖uHF_witness - uLF_witness‖ = 2 := by
  have hsq : ‖uHF_witness - uLF_witness‖ ^ 2 = (2 : ℝ) ^ 2 := by linarith [uHF_sub_uLF_norm_sq]
  nlinarith [norm_nonneg (uHF_witness - uLF_witness)]

private lemma uHF_witness_ne_zero : uHF_witness ≠ 0 := by
  intro h
  have hn := uHF_witness_norm
  rw [h, norm_zero] at hn
  norm_num at hn

private lemma uLF_witness_ne_zero : uLF_witness ≠ 0 := by
  intro h
  have hn := uLF_witness_norm
  rw [h, norm_zero] at hn
  norm_num at hn

private lemma uHF_sub_uLF_ne_zero : uHF_witness - uLF_witness ≠ 0 := by
  intro h
  have hn := uHF_sub_uLF_norm
  rw [h, norm_zero] at hn
  norm_num at hn

/-! ### 2. Product Uniform `Bool` Measure and Rademacher Noise -/

private noncomputable def boolHalf : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true

private theorem instProbBoolHalf : IsProbabilityMeasure boolHalf where
  measure_univ := by
    simp only [boolHalf, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      measure_univ, smul_eq_mul, mul_one, one_div]
    exact ENNReal.inv_two_add_inv_two

attribute [local instance] instProbBoolHalf

private lemma measurable_of_bool {α : Type*} [MeasurableSpace α] (f : Bool → α) :
    Measurable f := fun _ _ ↦ trivial

private lemma integral_boolHalf (f : Bool → ℝ) :
    ∫ b, f b ∂boolHalf = (1 / 2 : ℝ) * f false + (1 / 2 : ℝ) * f true := by
  have hf : Measurable f := measurable_of_bool f
  have h1 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac false) :=
    (integrable_dirac (by simp)).smul_measure (by norm_num)
  have h2 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac true) :=
    (integrable_dirac (by simp)).smul_measure (by norm_num)
  rw [boolHalf, integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac' f false hf.stronglyMeasurable,
    integral_dirac' f true hf.stronglyMeasurable]
  simp only [smul_eq_mul, one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat]

private noncomputable def prodBoolMeasure : Measure (Fin 2 → Bool) :=
  Measure.pi fun _ : Fin 2 ↦ boolHalf

private theorem instProbProdBool : IsProbabilityMeasure prodBoolMeasure :=
  Measure.pi.instIsProbabilityMeasure _

attribute [local instance] instProbProdBool

private def radNoise : Fin 2 → (Fin 2 → Bool) → ℝ :=
  fun i ω ↦ if ω i then 1 else -1

private lemma radNoise_integrable (i : Fin 2) : Integrable (radNoise i) prodBoolMeasure := by
  refine Integrable.of_bound
    ((measurable_of_bool (fun b : Bool ↦ if b then (1 : ℝ) else -1)).comp
      (measurable_pi_apply i)).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp [radNoise]
  cases ω i <;> norm_num

private lemma radNoise_sq_eq_one (i : Fin 2) (ω : Fin 2 → Bool) :
    (radNoise i ω) ^ 2 = 1 := by
  dsimp [radNoise]
  cases ω i <;> norm_num

private lemma radNoise_sq_integrable (i : Fin 2) :
    Integrable (fun ω ↦ (radNoise i ω) ^ 2) prodBoolMeasure := by
  simp_rw [radNoise_sq_eq_one]
  exact integrable_const 1

private lemma radNoise_mean (i : Fin 2) : ∫ ω, radNoise i ω ∂prodBoolMeasure = 0 := by
  have hmp : MeasurePreserving (fun ω : Fin 2 → Bool ↦ ω i) prodBoolMeasure boolHalf :=
    measurePreserving_eval (fun _ : Fin 2 ↦ boolHalf) i
  have hg : AEStronglyMeasurable (fun b : Bool ↦ if b then (1 : ℝ) else -1)
      (Measure.map (fun ω : Fin 2 → Bool ↦ ω i) prodBoolMeasure) := by
    rw [hmp.map_eq]
    exact (measurable_of_bool _).aestronglyMeasurable
  have hcomp :
      (∫ ω, (fun b : Bool ↦ if b then (1 : ℝ) else -1) (ω i) ∂prodBoolMeasure) =
        ∫ b, (fun b : Bool ↦ if b then (1 : ℝ) else -1) b
          ∂Measure.map (fun ω : Fin 2 → Bool ↦ ω i) prodBoolMeasure := by
    symm
    exact integral_map hmp.measurable.aemeasurable hg
  change (∫ ω, (fun b : Bool ↦ if b then (1 : ℝ) else -1) (ω i) ∂prodBoolMeasure) = 0
  rw [hcomp, hmp.map_eq, integral_boolHalf]
  norm_num

private lemma radNoise_var (i : Fin 2) :
    ∫ ω, (radNoise i ω) ^ 2 ∂prodBoolMeasure = (1 : ℝ) ^ 2 := by
  simp_rw [radNoise_sq_eq_one]
  rw [integral_const, probReal_univ, one_smul]
  norm_num

private lemma radNoise_pairwise_indep :
    Pairwise (fun i j ↦ IndepFun (radNoise i) (radNoise j) prodBoolMeasure) := by
  have hi : iIndepFun (fun i (ω : Fin 2 → Bool) ↦ if ω i then (1 : ℝ) else -1)
      (Measure.pi fun _ : Fin 2 ↦ boolHalf) :=
    iIndepFun_pi (X := fun _ (b : Bool) ↦ if b then (1 : ℝ) else -1)
      fun _ ↦ (measurable_of_bool _).aemeasurable
  exact fun {i j} hij ↦ hi.indepFun hij

/-! ### 3. Split-Conformal Helpers on `unitCubeMeasure` -/

private lemma ae_mem_unitCube_fin3 :
    ∀ᵐ x ∂(unitCubeMeasure (Fin 3)), ∀ i : Fin 3, x i ∈ Set.Icc (0 : ℝ) 1 := by
  have hmeas : MeasurableSet (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (0 : ℝ) 1) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hprob : unitCubeMeasure (Fin 3) (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (0 : ℝ) 1) = 1 := by
    rw [unitCubeMeasure_univ_pi]
    simp [Real.volume_Icc]
  have hcompl : unitCubeMeasure (Fin 3) (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
    rw [measure_compl hmeas (measure_ne_top _ _), measure_univ, hprob, tsub_self]
  rw [ae_iff]
  have hset :
      {x : Fin 3 → ℝ | ¬∀ i : Fin 3, x i ∈ Set.Icc (0 : ℝ) 1} =
        (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (0 : ℝ) 1)ᶜ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_pi, Set.mem_univ, forall_true_left]
  rw [hset]
  exact hcompl

private lemma ae_injective_unitCube_fin3 :
    ∀ᵐ x ∂(unitCubeMeasure (Fin 3)), Function.Injective x := by
  refine ae_injective_of_map_absolutelyContinuous measurable_id.aemeasurable ?_
  rw [Measure.map_id']
  exact unitCubeMeasure_absolutelyContinuous_volume (Fin 3)

private lemma fieldScore_const_witness (r : ℝ) :
    fieldScore (Finset.univ : Finset (Fin 2)) Finset.univ_nonempty
      (fun x mu ↦ (if x = 0 then (1 : ℝ) else 2) * mu)
      (fun _ _ ↦ 0) (fun _ _ ↦ 1) 1 r = |r| := by
  rw [fieldScore_def]
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun x _ ↦ ?_
    fin_cases x <;> simp [abs_mul] <;> linarith [abs_nonneg r]
  · have hle :
        |(if (1 : Fin 2) = 0 then (1 : ℝ) else 2) * r - 0| / (1 + 1) ≤
          Finset.univ.sup' Finset.univ_nonempty
            (fun x : Fin 2 ↦ |(if x = 0 then (1 : ℝ) else 2) * r - 0| / (1 + 1)) :=
      Finset.le_sup'
        (fun x : Fin 2 ↦ |(if x = 0 then (1 : ℝ) else 2) * r - 0| / (1 + 1))
        (Finset.mem_univ (1 : Fin 2))
    have hval : |(if (1 : Fin 2) = 0 then (1 : ℝ) else 2) * r - 0| / (1 + 1) = |r| := by
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [h10, ↓reduceIte, sub_zero, abs_mul, Nat.abs_ofNat]
      ring
    linarith

private lemma fieldScore_trained_witness (b : Bool) {r : ℝ} (hr : 0 ≤ r) :
    fieldScore (Finset.univ : Finset (Fin 2)) Finset.univ_nonempty
      (fun x mu ↦ (if x = 0 then (1 : ℝ) else 2) * mu)
      (fun _ _ ↦ if b then 0 else -(1 / 4 : ℝ)) (fun _ _ ↦ 1) 1 r =
      if b then r else r + 1 / 8 := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [fieldScore_def]
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun x _ ↦ ?_
      fin_cases x
      · have h0 : ((if (⟨0, by decide⟩ : Fin 2) = 0 then (1 : ℝ) else 2) * r - -(1 / 4 : ℝ)) /
            (1 + 1) = (r + 1 / 4) / 2 := by
          simp; ring
        rw [abs_of_nonneg (by dsimp; linarith), h0]
        linarith
      · have h1 : ((if (⟨1, by decide⟩ : Fin 2) = 0 then (1 : ℝ) else 2) * r - -(1 / 4 : ℝ)) /
            (1 + 1) = r + 1 / 8 := by
          simp; ring
        rw [abs_of_nonneg (by dsimp; linarith), h1]
    · have hle :
          |(if (1 : Fin 2) = 0 then (1 : ℝ) else 2) * r - -(1 / 4 : ℝ)| / (1 + 1) ≤
            Finset.univ.sup' Finset.univ_nonempty
              (fun x : Fin 2 ↦
                |(if x = 0 then (1 : ℝ) else 2) * r - -(1 / 4 : ℝ)| / (1 + 1)) :=
        Finset.le_sup'
          (fun x : Fin 2 ↦
            |(if x = 0 then (1 : ℝ) else 2) * r - -(1 / 4 : ℝ)| / (1 + 1))
          (Finset.mem_univ (1 : Fin 2))
      have hval :
          |(if (1 : Fin 2) = 0 then (1 : ℝ) else 2) * r - -(1 / 4 : ℝ)| / (1 + 1) =
            r + 1 / 8 := by
        have h10 : (1 : Fin 2) ≠ 0 := by decide
        have hpos : 0 ≤ (if (1 : Fin 2) = 0 then (1 : ℝ) else 2) * r - -(1 / 4 : ℝ) := by
          simp [h10]; linarith
        rw [abs_of_nonneg hpos]
        simp [h10]
        ring
      linarith
  · simp only [↓reduceIte, fieldScore_const_witness r, abs_of_nonneg hr]

private lemma indepFun_fst_snd_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IndepFun (Prod.fst : α × β → α) (Prod.snd : α × β → β) (μ.prod ν) := by
  rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable measurable_snd.aemeasurable,
    Measure.map_fst_prod, Measure.map_snd_prod, measure_univ, measure_univ, one_smul, one_smul,
    Measure.map_id']

end Helpers

/-! ### 4. Joint-Hypothesis Non-Vacuity Theorems -/

section MainNonVacuity

/-- **Non-vacuity witness for Theorem 4.1:**
On the 2D RKHS `H = EuclideanSpace ℝ (Fin 2)` over `Z = Fin 2` with `N = 2` design points `z = id`,
independent zero-mean unit-variance Rademacher noise `eps`, regularization `lam = 1`, and nonzero
fields `uHF = ![4, 0]`, `uLF = ![2, 0]`, all hypotheses of `thm_krr_exact`, `thm_krr`,
`thm_krr_direct`, and `thm_krr_residual_learner` hold simultaneously, yielding exact direct risk
`11 / 3` (bounded by `37 / 9`) and exact residual risk `1` (bounded by `10 / 9`). -/
public theorem nonvacuity_thm_krr :
    ∃ (_instRKHS : RKHS ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2) ℝ),
      let P : Measure (Fin 2 → Bool) :=
        Measure.pi fun _ : Fin 2 ↦
          (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true
      let z : Fin 2 → Fin 2 := id
      let eps : Fin 2 → (Fin 2 → Bool) → ℝ := fun i ω ↦ if ω i then 1 else -1
      let uHF : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4, 0]
      let uLF : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
      (∀ (f : EuclideanSpace ℝ (Fin 2)) (i : Fin 2),
        RKHS.eval (EuclideanSpace ℝ (Fin 2)) i f = f.ofLp i) ∧
      uHF ≠ 0 ∧ uLF ≠ 0 ∧ uHF ≠ uLF ∧ ‖uHF‖ = 4 ∧ ‖uHF - uLF‖ = 2 ∧
      fixedDesignRisk (EuclideanSpace ℝ (Fin 2)) P z eps uHF zero_lt_one = 11 / 3 ∧
      fixedDesignRisk (EuclideanSpace ℝ (Fin 2)) P z eps uHF zero_lt_one ≤
        ((1 : ℝ) / 4) * ‖uHF‖ ^ 2 +
          ((1 : ℝ) ^ 2 / 2) *
            effectiveDim (rkhsScaledKernel (EuclideanSpace ℝ (Fin 2)) z) 1 ∧
      fixedDesignRisk (EuclideanSpace ℝ (Fin 2)) P z eps (uHF - uLF) zero_lt_one = 1 ∧
      (∫ ω, (1 / (2 : ℝ)) * ∑ i : Fin 2,
        ((uLF (z i) +
            RKHS.krrEstimator (EuclideanSpace ℝ (Fin 2)) z
              (fun j ↦ (uHF (z j) + eps j ω) - uLF (z j)) zero_lt_one (z i)) -
          uHF (z i)) ^ 2 ∂P) ≤
        ((1 : ℝ) / 4) * ‖uHF - uLF‖ ^ 2 +
          ((1 : ℝ) ^ 2 / 2) *
            effectiveDim (rkhsScaledKernel (EuclideanSpace ℝ (Fin 2)) z) 1 := by
  let _ := instRKHSFinTwo
  let _ := instProbBoolHalf
  let _ := instProbProdBool
  refine ⟨instRKHSFinTwo, ?_⟩
  have hK : rkhsScaledKernel (EuclideanSpace ℝ (Fin 2)) id +
      (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      (3 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [rkhsFinTwo_scaledKernel_id, ← add_smul]
    norm_num
  have hKinv : ((3 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ =
      (2 / 3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_one]
    norm_num
  have hdf1 : effectiveDim (rkhsScaledKernel (EuclideanSpace ℝ (Fin 2)) id) 1 = 2 / 9 := by
    rw [rkhsFinTwo_effectiveDim_id zero_lt_one]
    norm_num
  have hexact_dir := thm_krr_exact prodBoolMeasure id radNoise uHF_witness zero_lt_one 1
    radNoise_integrable radNoise_sq_integrable radNoise_mean radNoise_var radNoise_pairwise_indep
  have hbound_dir := thm_krr_direct prodBoolMeasure id radNoise uHF_witness zero_lt_one 1
    radNoise_integrable radNoise_sq_integrable radNoise_mean radNoise_var radNoise_pairwise_indep
  have hexact_res := thm_krr_exact prodBoolMeasure id radNoise (uHF_witness - uLF_witness)
    zero_lt_one 1 radNoise_integrable radNoise_sq_integrable radNoise_mean radNoise_var
    radNoise_pairwise_indep
  have hbound_res := thm_krr_residual_learner prodBoolMeasure id radNoise uHF_witness uLF_witness
    zero_lt_one 1 radNoise_integrable radNoise_sq_integrable radNoise_mean radNoise_var
    radNoise_pairwise_indep
  have hdir_val : fixedDesignRisk (EuclideanSpace ℝ (Fin 2)) prodBoolMeasure id radNoise
      uHF_witness zero_lt_one = 11 / 3 := by
    rw [hexact_dir, hK, hKinv, hdf1]
    simp only [Nat.cast_ofNat, Fin.sum_univ_two, Matrix.smul_mulVec, Matrix.one_mulVec,
      Pi.smul_apply, smul_eq_mul, id_eq]
    change 1 ^ 2 / 2 * ((2 / 3 * 4) ^ 2 + (2 / 3 * 0) ^ 2) + 1 ^ 2 / 2 * (2 / 9) = 11 / 3
    norm_num
  have hres_val : fixedDesignRisk (EuclideanSpace ℝ (Fin 2)) prodBoolMeasure id radNoise
      (uHF_witness - uLF_witness) zero_lt_one = 1 := by
    rw [hexact_res, hK, hKinv, hdf1]
    simp only [Nat.cast_ofNat, Fin.sum_univ_two, Matrix.smul_mulVec, Matrix.one_mulVec,
      Pi.smul_apply, smul_eq_mul, id_eq, RKHS.coe_sub, Pi.sub_apply]
    change
      1 ^ 2 / 2 * ((2 / 3 * (4 - 2)) ^ 2 + (2 / 3 * (0 - 0)) ^ 2) + 1 ^ 2 / 2 * (2 / 9) = 1
    norm_num
  have heval : ∀ (f : EuclideanSpace ℝ (Fin 2)) (i : Fin 2),
      RKHS.eval (EuclideanSpace ℝ (Fin 2)) i f = f.ofLp i := by
    intro f i
    rw [RKHS.eval_apply]
    rfl
  change
    (∀ (f : EuclideanSpace ℝ (Fin 2)) (i : Fin 2),
      RKHS.eval (EuclideanSpace ℝ (Fin 2)) i f = f.ofLp i) ∧
    uHF_witness ≠ 0 ∧ uLF_witness ≠ 0 ∧ uHF_witness ≠ uLF_witness ∧
    ‖uHF_witness‖ = 4 ∧ ‖uHF_witness - uLF_witness‖ = 2 ∧
    fixedDesignRisk (EuclideanSpace ℝ (Fin 2)) prodBoolMeasure id radNoise
      uHF_witness zero_lt_one = 11 / 3 ∧
    fixedDesignRisk (EuclideanSpace ℝ (Fin 2)) prodBoolMeasure id radNoise
      uHF_witness zero_lt_one ≤
      ((1 : ℝ) / 4) * ‖uHF_witness‖ ^ 2 +
        ((1 : ℝ) ^ 2 / 2) *
          effectiveDim (rkhsScaledKernel (EuclideanSpace ℝ (Fin 2)) id) 1 ∧
    fixedDesignRisk (EuclideanSpace ℝ (Fin 2)) prodBoolMeasure id radNoise
      (uHF_witness - uLF_witness) zero_lt_one = 1 ∧
    (∫ ω, (1 / (2 : ℝ)) * ∑ i : Fin 2,
      ((uLF_witness (id i) +
          RKHS.krrEstimator (EuclideanSpace ℝ (Fin 2)) id
            (fun j ↦ (uHF_witness (id j) + radNoise j ω) - uLF_witness (id j))
            zero_lt_one (id i)) -
        uHF_witness (id i)) ^ 2 ∂prodBoolMeasure) ≤
      ((1 : ℝ) / 4) * ‖uHF_witness - uLF_witness‖ ^ 2 +
        ((1 : ℝ) ^ 2 / 2) *
          effectiveDim (rkhsScaledKernel (EuclideanSpace ℝ (Fin 2)) id) 1
  refine ⟨heval, uHF_witness_ne_zero, uLF_witness_ne_zero, ?_, uHF_witness_norm,
    uHF_sub_uLF_norm, hdir_val, hbound_dir, hres_val, hbound_res⟩
  intro h
  exact uHF_sub_uLF_ne_zero (sub_eq_zero.mpr h)

/-- **Non-vacuity witness for Corollary 4.2:**
On the same 2D RKHS with `C = 2`, `gamma = 1 / 2`, and target risk `eps = 3`, the effective
dimension satisfies `df(λ) ≤ 2 λ^{-1/2}` on `(0, 1]`, the residual sample requirement satisfies
`N(3; uHF - uLF) = 1 ≤ 2`, `cor_savings_fixedDesignRisk` and `cor_savings_residual_risk` yield
optimal risk `≤ 3` at `λ^\star ∈ (0, 1]`, and `cor_savings_ratio` yields the exact sample-savings
ratio `1 / 2`. -/
public theorem nonvacuity_cor_savings :
    ∃ (_instRKHS : RKHS ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2) ℝ),
      let P : Measure (Fin 2 → Bool) :=
        Measure.pi fun _ : Fin 2 ↦
          (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true
      let z : Fin 2 → Fin 2 := id
      let eps : Fin 2 → (Fin 2 → Bool) → ℝ := fun i ω ↦ if ω i then 1 else -1
      let uHF : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4, 0]
      let uLF : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
      rkhsScaledKernel (EuclideanSpace ℝ (Fin 2)) z =
        (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      (∀ lam ∈ Set.Ioc (0 : ℝ) 1,
        effectiveDim (rkhsScaledKernel (EuclideanSpace ℝ (Fin 2)) z) lam ≤
          2 * lam ^ (-(1 / 2 : ℝ))) ∧
      sampleBound 2 1 (1 / 2) 3 (uHF - uLF) ≤ (2 : ℝ) ∧
      4 * ((1 : ℝ) / 2) * 3 ≤ (1 + (1 : ℝ) / 2) * ‖uHF - uLF‖ ^ 2 ∧
      (∃ (lam : ℝ) (hlam : 0 < lam), lam ≤ 1 ∧
        fixedDesignRisk (EuclideanSpace ℝ (Fin 2)) P z eps (uHF - uLF) hlam ≤ 3) ∧
      (∃ (lam : ℝ) (hlam : 0 < lam), lam ≤ 1 ∧
        (∫ ω, (1 / (2 : ℝ)) * ∑ i : Fin 2,
          ((uLF (z i) +
              RKHS.krrEstimator (EuclideanSpace ℝ (Fin 2)) z
                (fun j ↦ (uHF (z j) + eps j ω) - uLF (z j)) hlam (z i)) -
            uHF (z i)) ^ 2 ∂P) ≤ 3) ∧
      sampleBound 2 1 (1 / 2) 3 (uHF - uLF) / sampleBound 2 1 (1 / 2) 3 uHF = 1 / 2 := by
  let _ := instRKHSFinTwo
  let _ := instProbBoolHalf
  let _ := instProbProdBool
  refine ⟨instRKHSFinTwo, ?_⟩
  change
    rkhsScaledKernel (EuclideanSpace ℝ (Fin 2)) id =
      (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
    (∀ lam ∈ Set.Ioc (0 : ℝ) 1,
      effectiveDim (rkhsScaledKernel (EuclideanSpace ℝ (Fin 2)) id) lam ≤
        2 * lam ^ (-(1 / 2 : ℝ))) ∧
    sampleBound 2 1 (1 / 2) 3 (uHF_witness - uLF_witness) ≤ (2 : ℝ) ∧
    4 * ((1 : ℝ) / 2) * 3 ≤ (1 + (1 : ℝ) / 2) * ‖uHF_witness - uLF_witness‖ ^ 2 ∧
    (∃ (lam : ℝ) (hlam : 0 < lam), lam ≤ 1 ∧
      fixedDesignRisk (EuclideanSpace ℝ (Fin 2)) prodBoolMeasure id radNoise
        (uHF_witness - uLF_witness) hlam ≤ 3) ∧
    (∃ (lam : ℝ) (hlam : 0 < lam), lam ≤ 1 ∧
      (∫ ω, (1 / (2 : ℝ)) * ∑ i : Fin 2,
        ((uLF_witness (id i) +
            RKHS.krrEstimator (EuclideanSpace ℝ (Fin 2)) id
              (fun j ↦ (uHF_witness (id j) + radNoise j ω) - uLF_witness (id j)) hlam (id i)) -
          uHF_witness (id i)) ^ 2 ∂prodBoolMeasure) ≤ 3) ∧
    sampleBound 2 1 (1 / 2) 3 (uHF_witness - uLF_witness) /
      sampleBound 2 1 (1 / 2) 3 uHF_witness = 1 / 2
  have hcap : ∀ lam ∈ Set.Ioc (0 : ℝ) 1,
      effectiveDim (rkhsScaledKernel (EuclideanSpace ℝ (Fin 2)) id) lam ≤
        2 * lam ^ (-(1 / 2 : ℝ)) := by
    intro lam ⟨hlam0, hlam1⟩
    rw [rkhsFinTwo_effectiveDim_id hlam0]
    have hden : (1 : ℝ) ≤ (2 * lam + 1) ^ 2 := by nlinarith
    have hdf_le : 2 / (2 * lam + 1) ^ 2 ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hrpow : (1 : ℝ) ≤ lam ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_neg hlam0.le, one_le_inv₀ (Real.rpow_pos_of_pos hlam0 _)]
      exact Real.rpow_le_one hlam0.le hlam1 (by norm_num)
    linarith
  have hpref : savingsPrefactor 2 (1 / 2) = (3 : ℝ) ^ ((3 : ℝ) / 2) / 2 := by
    rw [savingsPrefactor_def]
    have h4 : (4 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    have hhalf : ((1 : ℝ) / 2) ^ (-(1 / 2 : ℝ)) = (2 : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
      norm_num
    have h32 : ((3 : ℝ) / 2) ^ ((3 : ℝ) / 2) =
        (3 : ℝ) ^ ((3 : ℝ) / 2) * (2 : ℝ) ^ (-((3 : ℝ) / 2)) := by
      rw [div_eq_mul_inv, Real.mul_rpow (by norm_num) (by norm_num),
        Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
    have h2comb : (2 : ℝ) ^ (-((3 : ℝ) / 2)) * (2 : ℝ) ^ ((1 : ℝ) / 2) = 1 / 2 := by
      rw [← Real.rpow_add (by norm_num)]
      norm_num
    norm_num [h4, hhalf, h32]
    calc
      2 * ((3 : ℝ) ^ ((3 : ℝ) / 2) * (2 : ℝ) ^ (-((3 : ℝ) / 2))) *
          (2 : ℝ) ^ ((1 : ℝ) / 2) * (1 / 2)
        = (3 : ℝ) ^ ((3 : ℝ) / 2) *
            ((2 : ℝ) ^ (-((3 : ℝ) / 2)) * (2 : ℝ) ^ ((1 : ℝ) / 2)) := by ring
      _ = (3 : ℝ) ^ ((3 : ℝ) / 2) / 2 := by rw [h2comb]; ring
  have hsb_res : sampleBound 2 1 (1 / 2) 3 (uHF_witness - uLF_witness) = 1 := by
    rw [sampleBound_def, hpref, uHF_sub_uLF_norm]
    have h3 : (3 : ℝ) ^ ((3 : ℝ) / 2) * (3 : ℝ) ^ (-((3 : ℝ) / 2)) = 1 := by
      rw [← Real.rpow_add (by norm_num)]
      norm_num
    norm_num
    exact h3
  have hN_le : sampleBound 2 1 (1 / 2) 3 (uHF_witness - uLF_witness) ≤ (2 : ℝ) := by
    linarith [hsb_res]
  have hlam1_cond : 4 * ((1 : ℝ) / 2) * 3 ≤
      (1 + (1 : ℝ) / 2) * ‖uHF_witness - uLF_witness‖ ^ 2 := by
    rw [uHF_sub_uLF_norm]
    norm_num
  have hlam_opt_le : optimalLambda (‖uHF_witness - uLF_witness‖ ^ 2 / 4)
      (2 * (1 : ℝ) ^ 2 / (2 : ℝ)) (1 / 2) ≤ 1 :=
    optimalLambda_le_one_of_sampleBound_le (by norm_num) zero_lt_one (by norm_num) (by norm_num)
      uHF_sub_uLF_ne_zero hN_le hlam1_cond
  have hrisk_ex := cor_savings_fixedDesignRisk prodBoolMeasure id radNoise
    (uHF_witness - uLF_witness) radNoise_integrable radNoise_sq_integrable radNoise_mean
    radNoise_var radNoise_pairwise_indep (by norm_num) zero_lt_one (by norm_num) (by norm_num)
    uHF_sub_uLF_ne_zero hN_le hlam_opt_le hcap
  have hres_risk := cor_savings_residual_risk prodBoolMeasure id radNoise uHF_witness
    uLF_witness radNoise_integrable radNoise_sq_integrable radNoise_mean radNoise_var
    radNoise_pairwise_indep (by norm_num) zero_lt_one (by norm_num) (by norm_num)
    uHF_sub_uLF_ne_zero hN_le hlam_opt_le hcap
  have hres_ex :
      ∃ (lam : ℝ) (hlam : 0 < lam), lam ≤ 1 ∧
        (∫ ω, (1 / (2 : ℝ)) * ∑ i : Fin 2,
          ((uLF_witness (id i) +
              RKHS.krrEstimator (EuclideanSpace ℝ (Fin 2)) id
                (fun j ↦ (uHF_witness (id j) + radNoise j ω) - uLF_witness (id j)) hlam (id i)) -
            uHF_witness (id i)) ^ 2 ∂prodBoolMeasure) ≤ 3 :=
    ⟨optimalLambda (‖uHF_witness - uLF_witness‖ ^ 2 / 4) (2 * (1 : ℝ) ^ 2 / (2 : ℝ)) (1 / 2),
      optimalLambda_pos
        (div_pos (sq_pos_of_pos (norm_pos_iff.mpr uHF_sub_uLF_ne_zero)) (by norm_num : (0 : ℝ) < 4))
        (div_pos (mul_pos (by norm_num : (0 : ℝ) < 2) (sq_pos_of_pos zero_lt_one))
          (Nat.cast_pos.mpr (NeZero.pos 2)))
        (by norm_num : (0 : ℝ) < 1 / 2),
      hlam_opt_le, hres_risk⟩
  have hratio := cor_savings_ratio (by norm_num : (0 : ℝ) < 2) zero_lt_one
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 3) uHF_witness_ne_zero uLF_witness
  have hratio_val : sampleBound 2 1 (1 / 2) 3 (uHF_witness - uLF_witness) /
      sampleBound 2 1 (1 / 2) 3 uHF_witness = 1 / 2 := by
    rw [hratio, complexityRatio_def, uHF_sub_uLF_norm, uHF_witness_norm]
    norm_num
  exact ⟨rkhsFinTwo_scaledKernel_id, hcap, hN_le, hlam1_cond, hrisk_ex, hres_ex, hratio_val⟩

/-- **Non-vacuity witness for Proposition 4.3:**
For `J = 2` candidate models on `X = Bool` (`u 0 b = if b then 1 else 0` with risk `0` and
`u 1 b = 1` with risk `1 / 2`) evaluated on `n_v = 2` independent uniform validation samples
with `[0, 1]`-bounded absolute loss and confidence `eta = 1 / 2`, `prop_select_models` guarantees
selection excess risk at most `selectionSlack 2 1 (1 / 2) 2` with probability at least `1 / 2`. -/
public theorem nonvacuity_prop_select :
    let P : Measure (Fin 2 → Bool) :=
      Measure.pi fun _ : Fin 2 ↦
        (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true
    let u : Fin 2 → Bool → ℝ := fun j b ↦ if j = 0 then (if b then 1 else 0) else 1
    let loss : ℝ → ℝ → ℝ := fun y₁ y₂ ↦ |y₁ - y₂|
    let z_val : Fin 2 → (Fin 2 → Bool) → Bool × ℝ := fun i ω ↦ (ω i, if ω i then 1 else 0)
    let R : Fin 2 → ℝ := fun j ↦ if j = 0 then 0 else 1 / 2
    let j_hat : (Fin 2 → Bool) → Fin 2 := fun ω ↦
      if empiricalRisk (fun i ↦ loss (u 0 (z_val i ω).1) (z_val i ω).2) ≤
          empiricalRisk (fun i ↦ loss (u 1 (z_val i ω).1) (z_val i ω).2) then 0 else 1
    1 - (1 / 2 : ℝ) ≤
      P.real {ω | R (j_hat ω) ≤
        Finset.univ.inf' ⟨0, Finset.mem_univ 0⟩ R + selectionSlack 2 1 (1 / 2) 2} := by
  let _ := instProbBoolHalf
  let _ := instProbProdBool
  dsimp only
  let u : Fin 2 → Bool → ℝ := fun j b ↦ if j = 0 then (if b then 1 else 0) else 1
  let loss : ℝ → ℝ → ℝ := fun y₁ y₂ ↦ |y₁ - y₂|
  let z_val : Fin 2 → (Fin 2 → Bool) → Bool × ℝ := fun i ω ↦ (ω i, if ω i then 1 else 0)
  let R : Fin 2 → ℝ := fun j ↦ if j = 0 then 0 else 1 / 2
  let j_hat : (Fin 2 → Bool) → Fin 2 := fun ω ↦
    if empiricalRisk (fun i ↦ loss (u 0 (z_val i ω).1) (z_val i ω).2) ≤
        empiricalRisk (fun i ↦ loss (u 1 (z_val i ω).1) (z_val i ω).2) then 0 else 1
  have hu : ∀ j : Fin 2, Measurable (u j) := fun j ↦ measurable_of_bool (u j)
  have hloss : Measurable (Function.uncurry loss) :=
    continuous_abs.measurable.comp (measurable_fst.sub measurable_snd)
  have hz_meas : ∀ i : Fin 2, Measurable (z_val i) := fun i ↦
    (measurable_of_bool (fun b : Bool ↦ (b, if b then (1 : ℝ) else 0))).comp
      (measurable_pi_apply i)
  have hz_indep : iIndepFun z_val prodBoolMeasure :=
    iIndepFun_pi (X := fun _ (b : Bool) ↦ (b, if b then (1 : ℝ) else 0))
      fun _ ↦ (measurable_of_bool _).aemeasurable
  have h_bound : ∀ j i, ∀ᵐ ω ∂prodBoolMeasure,
      loss (u j (z_val i ω).1) (z_val i ω).2 ∈ Set.Icc (0 : ℝ) 1 := by
    intro j i
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    rcases j with ⟨_ | _ | _, hj⟩
    · have h0 : (⟨0, hj⟩ : Fin 2) = 0 := rfl
      rw [h0]
      cases ω i <;> simp [u, loss, z_val]
    · have h1 : (⟨1, hj⟩ : Fin 2) = 1 := rfl
      rw [h1]
      dsimp only [u, loss, z_val]
      have h10 : ¬((1 : Fin 2) = 0) := by decide
      cases ω i <;> simp [h10]
    · omega
  have h_mean : ∀ j i, ∫ ω, loss (u j (z_val i ω).1) (z_val i ω).2 ∂prodBoolMeasure = R j := by
    intro j i
    have hmp : MeasurePreserving (fun ω : Fin 2 → Bool ↦ ω i)
        (Measure.pi fun _ : Fin 2 ↦ boolHalf) boolHalf :=
      measurePreserving_eval (fun _ : Fin 2 ↦ boolHalf) i
    rcases j with ⟨_ | _ | _, hj⟩
    · have h0 : (⟨0, hj⟩ : Fin 2) = 0 := rfl
      rw [h0]
      have h0_eq : (fun ω ↦ loss (u 0 (z_val i ω).1) (z_val i ω).2) = fun _ ↦ (0 : ℝ) := by
        ext ω; cases ω i <;> simp [u, loss, z_val]
      rw [h0_eq, integral_zero]
      simp [R]
    · have h1 : (⟨1, hj⟩ : Fin 2) = 1 := rfl
      rw [h1]
      have h10 : ¬((1 : Fin 2) = 0) := by decide
      have h1_eq :
          (fun ω ↦ loss (u 1 (z_val i ω).1) (z_val i ω).2) =
            fun ω : Fin 2 → Bool ↦ if ω i then (0 : ℝ) else 1 := by
        ext ω
        dsimp only [u, loss, z_val]
        cases ω i <;> simp [h10]
      have hg : AEStronglyMeasurable (fun b : Bool ↦ if b then (0 : ℝ) else 1)
          (Measure.map (fun ω : Fin 2 → Bool ↦ ω i) (Measure.pi fun _ : Fin 2 ↦ boolHalf)) := by
        rw [hmp.map_eq]
        exact (measurable_of_bool _).aestronglyMeasurable
      have hcomp :
          (∫ ω : Fin 2 → Bool, (if ω i then (0 : ℝ) else 1) ∂Measure.pi fun _ : Fin 2 ↦ boolHalf) =
            ∫ b : Bool, (if b then (0 : ℝ) else 1)
              ∂Measure.map (fun ω : Fin 2 → Bool ↦ ω i) (Measure.pi fun _ : Fin 2 ↦ boolHalf) := by
        symm
        exact integral_map hmp.measurable.aemeasurable hg
      change (∫ ω, loss (u 1 (z_val i ω).1) (z_val i ω).2 ∂Measure.pi fun _ ↦ boolHalf) = R 1
      rw [h1_eq, hcomp, hmp.map_eq, integral_boolHalf]
      dsimp only [R]
      simp [h10]
    · omega
  have h_min : ∀ ω j,
      empiricalRisk (fun i ↦ loss (u (j_hat ω) (z_val i ω).1) (z_val i ω).2) ≤
        empiricalRisk (fun i ↦ loss (u j (z_val i ω).1) (z_val i ω).2) := by
    intro ω j
    dsimp only [j_hat]
    split_ifs with hle
    · rcases j with ⟨_ | _ | _, hj⟩
      · have h0 : (⟨0, hj⟩ : Fin 2) = 0 := rfl
        rw [h0]
      · have h1 : (⟨1, hj⟩ : Fin 2) = 1 := rfl
        rw [h1]; exact hle
      · omega
    · rcases j with ⟨_ | _ | _, hj⟩
      · have h0 : (⟨0, hj⟩ : Fin 2) = 0 := rfl
        rw [h0]; linarith
      · have h1 : (⟨1, hj⟩ : Fin 2) = 1 := rfl
        rw [h1]
      · omega
  exact prop_select_models prodBoolMeasure (by omega) (by omega) zero_le_one (by norm_num)
    (by norm_num) u loss z_val R hu hloss hz_meas hz_indep h_bound h_mean j_hat h_min

/-- **Non-vacuity witness for Theorem 5.1:**
On a 2-point evaluation grid `G = Finset.univ : Finset (Fin 2)` with `n = 2` calibration solves,
`1` test solve, `s0 = 1`, `alpha = 1 / 2`, and non-constant field
`uHF x mu = (if x = 0 then 1 else 2) * mu`, both the conditional coverage bounds
`thm_conformal_lower` / `thm_conformal_upper` (on `unitCubeMeasure (Fin 3)`) and the unconditional
coverage bounds `thm_conformal_lower_of_indep` / `thm_conformal_upper_of_indep` (on
`boolHalf.prod (unitCubeMeasure (Fin 3))` with random training data `D = Prod.fst`) hold
simultaneously, sandwiching simultaneous grid coverage in `[1 / 2, 5 / 6]`. -/
public theorem nonvacuity_thm_conformal :
    let G : Finset (Fin 2) := Finset.univ
    let hG : G.Nonempty := Finset.univ_nonempty
    let uHF : Fin 2 → ℝ → ℝ := fun x mu ↦ (if x = 0 then (1 : ℝ) else 2) * mu
    let m0 : Fin 2 → ℝ → ℝ := fun _ _ ↦ 0
    let s0Fn : Fin 2 → ℝ → ℝ := fun _ _ ↦ 1
    let P1 : Measure (Fin 3 → ℝ) := ProbabilityTheory.unitCubeMeasure (Fin 3)
    let P2 : Measure (Bool × (Fin 3 → ℝ)) :=
      ((1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true).prod
        (ProbabilityTheory.unitCubeMeasure (Fin 3))
    let mTr : Bool → Fin 2 → ℝ → ℝ := fun b _ _ ↦ if b then 0 else -(1 / 4 : ℝ)
    let sTr : Bool → Fin 2 → ℝ → ℝ := fun _ _ _ ↦ 1
    (1 / 2 : ℝ) ≤
      P1.real {ω | ∀ x ∈ G,
        uHF x (ω (Fin.last 2)) ∈
          conformalBand m0 s0Fn 1
            (conformalQuantile (1 / 2)
              (fun i : Fin 2 ↦ fieldScore G hG uHF m0 s0Fn 1 (ω i.castSucc)))
            x (ω (Fin.last 2))} ∧
    P1.real {ω | ∀ x ∈ G,
        uHF x (ω (Fin.last 2)) ∈
          conformalBand m0 s0Fn 1
            (conformalQuantile (1 / 2)
              (fun i : Fin 2 ↦ fieldScore G hG uHF m0 s0Fn 1 (ω i.castSucc)))
            x (ω (Fin.last 2))} ≤
      5 / 6 ∧
    (1 / 2 : ℝ) ≤
      P2.real {ω | ∀ x ∈ G,
        uHF x (ω.2 (Fin.last 2)) ∈
          conformalBand (mTr ω.1) (sTr ω.1) 1
            (conformalQuantile (1 / 2)
              (fun i : Fin 2 ↦ fieldScore G hG uHF (mTr ω.1) (sTr ω.1) 1 (ω.2 i.castSucc)))
            x (ω.2 (Fin.last 2))} ∧
    P2.real {ω | ∀ x ∈ G,
        uHF x (ω.2 (Fin.last 2)) ∈
          conformalBand (mTr ω.1) (sTr ω.1) 1
            (conformalQuantile (1 / 2)
              (fun i : Fin 2 ↦ fieldScore G hG uHF (mTr ω.1) (sTr ω.1) 1 (ω.2 i.castSucc)))
            x (ω.2 (Fin.last 2))} ≤
      5 / 6 := by
  let _ := instProbBoolHalf
  let G : Finset (Fin 2) := Finset.univ
  have hG : G.Nonempty := Finset.univ_nonempty
  let uHF : Fin 2 → ℝ → ℝ := fun x mu ↦ (if x = 0 then (1 : ℝ) else 2) * mu
  let m0 : Fin 2 → ℝ → ℝ := fun _ _ ↦ 0
  let s0Fn : Fin 2 → ℝ → ℝ := fun _ _ ↦ 1
  let P1 : Measure (Fin 3 → ℝ) := ProbabilityTheory.unitCubeMeasure (Fin 3)
  let P2 : Measure (Bool × (Fin 3 → ℝ)) := boolHalf.prod (ProbabilityTheory.unitCubeMeasure (Fin 3))
  let mTr : Bool → Fin 2 → ℝ → ℝ := fun b _ _ ↦ if b then 0 else -(1 / 4 : ℝ)
  let sTr : Bool → Fin 2 → ℝ → ℝ := fun _ _ _ ↦ 1
  change
    (1 / 2 : ℝ) ≤
      P1.real {ω | ∀ x ∈ G,
        uHF x (ω (Fin.last 2)) ∈
          conformalBand m0 s0Fn 1
            (conformalQuantile (1 / 2)
              (fun i : Fin 2 ↦ fieldScore G hG uHF m0 s0Fn 1 (ω i.castSucc)))
            x (ω (Fin.last 2))} ∧
    P1.real {ω | ∀ x ∈ G,
        uHF x (ω (Fin.last 2)) ∈
          conformalBand m0 s0Fn 1
            (conformalQuantile (1 / 2)
              (fun i : Fin 2 ↦ fieldScore G hG uHF m0 s0Fn 1 (ω i.castSucc)))
            x (ω (Fin.last 2))} ≤
      5 / 6 ∧
    (1 / 2 : ℝ) ≤
      P2.real {ω | ∀ x ∈ G,
        uHF x (ω.2 (Fin.last 2)) ∈
          conformalBand (mTr ω.1) (sTr ω.1) 1
            (conformalQuantile (1 / 2)
              (fun i : Fin 2 ↦ fieldScore G hG uHF (mTr ω.1) (sTr ω.1) 1 (ω.2 i.castSucc)))
            x (ω.2 (Fin.last 2))} ∧
    P2.real {ω | ∀ x ∈ G,
        uHF x (ω.2 (Fin.last 2)) ∈
          conformalBand (mTr ω.1) (sTr ω.1) 1
            (conformalQuantile (1 / 2)
              (fun i : Fin 2 ↦ fieldScore G hG uHF (mTr ω.1) (sTr ω.1) 1 (ω.2 i.castSucc)))
            x (ω.2 (Fin.last 2))} ≤
      5 / 6
  have huHF : ∀ x ∈ G, Measurable (uHF x) := fun _ _ ↦ measurable_const.mul measurable_id
  have hm0 : ∀ x ∈ G, Measurable (m0 x) := fun _ _ ↦ measurable_const
  have hs0Fn : ∀ x ∈ G, Measurable (s0Fn x) := fun _ _ ↦ measurable_const
  have hinj1 : ∀ᵐ ω ∂P1,
      Function.Injective (fun i : Fin 3 ↦ fieldScore G hG uHF m0 s0Fn 1 (ω i)) := by
    filter_upwards [ae_injective_unitCube_fin3, ae_mem_unitCube_fin3] with ω hinj hmem
    intro i j hij
    dsimp only [G, uHF, m0, s0Fn] at hij
    rw [fieldScore_const_witness, fieldScore_const_witness,
      abs_of_nonneg (hmem i).1, abs_of_nonneg (hmem j).1] at hij
    exact hinj hij
  have hlow1 := thm_conformal_lower (id : (Fin 3 → ℝ) → Fin 3 → ℝ) measurable_id.aemeasurable
    (isExchangeable_id_unitCubeMeasure (Fin 3)) G hG uHF m0 s0Fn 1 zero_lt_one
    (fun _ _ ↦ zero_le_one) huHF hm0 hs0Fn (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hupp1 := thm_conformal_upper (id : (Fin 3 → ℝ) → Fin 3 → ℝ) measurable_id.aemeasurable
    (isExchangeable_id_unitCubeMeasure (Fin 3)) G hG uHF m0 s0Fn 1 zero_lt_one
    (fun _ _ ↦ zero_le_one) huHF hm0 hs0Fn hinj1 (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have hexch2 : IsExchangeable (Prod.snd : Bool × (Fin 3 → ℝ) → Fin 3 → ℝ) P2 := by
    intro σ
    have hsnd : Measure.map (Prod.snd : Bool × (Fin 3 → ℝ) → Fin 3 → ℝ) P2 = P1 := by
      dsimp only [P2, P1]
      rw [Measure.map_snd_prod, instProbBoolHalf.measure_univ, one_smul]
    have hcomp :
        (fun (ω : Bool × (Fin 3 → ℝ)) j ↦ ω.2 (σ j)) =
          (fun (x : Fin 3 → ℝ) j ↦ x (σ j)) ∘ Prod.snd := rfl
    rw [hcomp, ← Measure.map_map (Measurable.of_eval fun j ↦ measurable_pi_apply (σ j))
      measurable_snd, hsnd]
    simpa [P1] using isExchangeable_id_unitCubeMeasure (Fin 3) σ
  have hindep2 : IndepFun (Prod.snd : Bool × (Fin 3 → ℝ) → Fin 3 → ℝ)
      (Prod.fst : Bool × (Fin 3 → ℝ) → Bool) P2 :=
    (indepFun_fst_snd_prod boolHalf (ProbabilityTheory.unitCubeMeasure (Fin 3))).symm
  have hmTr : ∀ x ∈ G,
      Measurable (Function.uncurry fun (mu' : ℝ) (t : Bool) ↦ mTr t x mu') := by
    intro _ _
    exact (measurable_of_bool (fun b : Bool ↦ if b then (0 : ℝ) else -(1 / 4 : ℝ))).comp
      measurable_snd
  have hsTr : ∀ x ∈ G,
      Measurable (Function.uncurry fun (mu' : ℝ) (t : Bool) ↦ sTr t x mu') :=
    fun _ _ ↦ measurable_const
  have hinj2 : ∀ᵐ ω ∂P2,
      Function.Injective
        (fun i : Fin 3 ↦ fieldScore G hG uHF (mTr ω.1) (sTr ω.1) 1 (ω.2 i)) := by
    have hsnd_qmp : QuasiMeasurePreserving
        (Prod.snd : Bool × (Fin 3 → ℝ) → Fin 3 → ℝ) P2 P1 :=
      Measure.quasiMeasurePreserving_snd
    filter_upwards [QuasiMeasurePreserving.ae hsnd_qmp ae_injective_unitCube_fin3,
      QuasiMeasurePreserving.ae hsnd_qmp ae_mem_unitCube_fin3] with ω hinj hmem
    intro i j hij
    dsimp only [G, uHF, mTr, sTr] at hij
    rw [fieldScore_trained_witness ω.1 (hmem i).1,
      fieldScore_trained_witness ω.1 (hmem j).1] at hij
    cases hb : ω.1 <;> simp only [hb, ↓reduceIte, Bool.false_eq_true] at hij
    · exact hinj (by linarith)
    · exact hinj hij
  have hlow2 := thm_conformal_lower_of_indep
    (Prod.snd : Bool × (Fin 3 → ℝ) → Fin 3 → ℝ) measurable_snd.aemeasurable hexch2
    (Prod.fst : Bool × (Fin 3 → ℝ) → Bool) measurable_fst.aemeasurable hindep2
    G hG uHF mTr sTr 1 zero_lt_one (fun _ _ _ ↦ zero_le_one) huHF hmTr hsTr
    (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hupp2 := thm_conformal_upper_of_indep
    (Prod.snd : Bool × (Fin 3 → ℝ) → Fin 3 → ℝ) measurable_snd.aemeasurable hexch2
    (Prod.fst : Bool × (Fin 3 → ℝ) → Bool) measurable_fst.aemeasurable hindep2
    G hG uHF mTr sTr 1 zero_lt_one (fun _ _ _ ↦ zero_le_one) huHF hmTr hsTr hinj2
    (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have hlow1' :
      (1 / 2 : ℝ) ≤
        P1.real {ω | ∀ x ∈ G,
          uHF x (ω (Fin.last 2)) ∈
            conformalBand m0 s0Fn 1
              (conformalQuantile (1 / 2)
                (fun i : Fin 2 ↦ fieldScore G hG uHF m0 s0Fn 1 (ω i.castSucc)))
              x (ω (Fin.last 2))} := by
    dsimp only [P1, id_eq] at hlow1 ⊢
    linarith
  have hupp1' :
      P1.real {ω | ∀ x ∈ G,
        uHF x (ω (Fin.last 2)) ∈
          conformalBand m0 s0Fn 1
            (conformalQuantile (1 / 2)
              (fun i : Fin 2 ↦ fieldScore G hG uHF m0 s0Fn 1 (ω i.castSucc)))
            x (ω (Fin.last 2))} ≤ 5 / 6 := by
    dsimp only [P1, id_eq] at hupp1 ⊢
    have hnum : (1 : ℝ) - 1 / 2 + 1 / ((2 : ℕ) + 1) = 5 / 6 := by norm_num
    linarith
  have hlow2' :
      (1 / 2 : ℝ) ≤
        P2.real {ω | ∀ x ∈ G,
          uHF x (ω.2 (Fin.last 2)) ∈
            conformalBand (mTr ω.1) (sTr ω.1) 1
              (conformalQuantile (1 / 2)
                (fun i : Fin 2 ↦ fieldScore G hG uHF (mTr ω.1) (sTr ω.1) 1 (ω.2 i.castSucc)))
              x (ω.2 (Fin.last 2))} := by
    linarith
  have hupp2' :
      P2.real {ω | ∀ x ∈ G,
        uHF x (ω.2 (Fin.last 2)) ∈
          conformalBand (mTr ω.1) (sTr ω.1) 1
            (conformalQuantile (1 / 2)
              (fun i : Fin 2 ↦ fieldScore G hG uHF (mTr ω.1) (sTr ω.1) 1 (ω.2 i.castSucc)))
            x (ω.2 (Fin.last 2))} ≤ 5 / 6 := by
    have hnum : (1 : ℝ) - 1 / 2 + 1 / ((2 : ℕ) + 1) = 5 / 6 := by norm_num
    linarith
  exact ⟨hlow1', hupp1', hlow2', hupp2'⟩

end MainNonVacuity

end Papers.arxiv_2602_01176
