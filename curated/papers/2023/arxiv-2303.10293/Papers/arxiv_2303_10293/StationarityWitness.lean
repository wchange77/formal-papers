module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Knaup, Panagiotis Tsiotras,
   "Covariance Steering for Systems Subject to Unknown Parameters", arXiv:2303.10293 (v1),
   https://arxiv.org/abs/2303.10293. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2303_10293.SequentialConvexProgramming

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Integration

/-!
# Stationary Fixed-Point and Stochastic Feasibility Witness

Provides an explicit closed-loop two-stage parametric covariance steering problem and well-posed
stochastic ensemble ($N = 2, n_x = 2, n_u = 1, n_w = 1, n_p = 1$) with active multiplicative and
additive uncertainty, proving nonzero closed-loop state-parameter correlation alongside strictly
positive chance-constraint reference variances, global subproblem optimality, KKT fixed-point
stationarity for both `convexSubproblem` and `deterministicNLP`, Algorithm 1 fixed-point invariance,
and `IsStochasticFeasible` (`exists_stationary_fixedPoint_and_stochasticFeasible`).

## Main declarations

- `Papers.arxiv_2303_10293.exists_stationary_fixedPoint_and_stochasticFeasible`

## Source correspondence

Instantiates Equation (5), Problem (10), Problem (16), Problem (21), Algorithm 1, and Theorem 1
of `single_column.tex` (`arXiv:2303.10293v1`).

## Formalization Notes

None in this module (see `README.md#formalization-notes`).
-/

public section

open MeasureTheory PaperLib ProbabilityTheory
open scoped BigOperators ENNReal Matrix MatrixOrder Papers.arxiv_2303_10293

namespace Papers.arxiv_2303_10293

private noncomputable def coinMeasure : Measure Bool :=
  ((1 / 2 : ℝ≥0∞) • Measure.dirac true) + ((1 / 2 : ℝ≥0∞) • Measure.dirac false)

private lemma coinMeasure_univ : coinMeasure Set.univ = 1 := by
  simp only [coinMeasure, add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem
    (Set.mem_univ _)]
  norm_num [ENNReal.inv_two_add_inv_two]

private local instance instIsProbCoin : IsProbabilityMeasure coinMeasure := ⟨coinMeasure_univ⟩

private def signBool (b : Bool) : ℝ := if b then 1 else -1

private lemma integral_coinMeasure (f : Bool → ℝ) :
    ∫ b, f b ∂coinMeasure = (f true + f false) / 2 := by
  have h1 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac true) :=
    Integrable.of_finite.smul_measure (by norm_num)
  have h2 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac false) :=
    Integrable.of_finite.smul_measure (by norm_num)
  rw [coinMeasure, integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  norm_num [ENNReal.toReal_inv]
  ring

section StationaryFixedPointExample

private abbrev ExampleSample : Type := (Unit ⊕ Fin 2 ⊕ Fin 1) → Bool

private noncomputable def exampleProb : Measure ExampleSample :=
  Measure.pi fun _ ↦ coinMeasure

private local instance instIsProbExample : IsProbabilityMeasure exampleProb :=
  Measure.pi.instIsProbabilityMeasure _

private lemma integral_example_eval_comp (idx : Unit ⊕ Fin 2 ⊕ Fin 1) (f : Bool → ℝ) :
    ∫ ω : ExampleSample, f (ω idx) ∂exampleProb = (f true + f false) / 2 := by
  have hmp := MeasureTheory.measurePreserving_eval (fun _ : Unit ⊕ Fin 2 ⊕ Fin 1 ↦ coinMeasure) idx
  have hmap : ∫ x, f x ∂(exampleProb.map (Function.eval idx)) =
      ∫ ω : ExampleSample, f (ω idx) ∂exampleProb :=
    integral_map (measurable_pi_apply idx).aemeasurable
      (measurable_of_countable f).aestronglyMeasurable
  rw [← hmap, exampleProb, hmp.map_eq, integral_coinMeasure]

private noncomputable def exampleEns : StochasticSteeringEnsemble ExampleSample 2 2 1 1 where
  prob := exampleProb
  x0 ω := ![1 + signBool (ω (Sum.inl ())), 0]
  w k ω := ![signBool (ω (Sum.inr (Sum.inl k)))]
  p j ω := signBool (ω (Sum.inr (Sum.inr j)))

private local instance instIsProbExampleEns : IsProbabilityMeasure exampleEns.prob :=
  instIsProbExample

private def exampleAtom (idx : Unit ⊕ Fin 2 ⊕ Fin 1) (b : Bool) :
    EnsembleComponentType 2 1 idx :=
  match idx with
  | Sum.inl () => ![1 + signBool b, 0]
  | Sum.inr (Sum.inl _) => ![signBool b]
  | Sum.inr (Sum.inr _) => signBool b

private noncomputable def exampleDyn : LinearParametricDynamics 2 1 1 1 where
  aBar := 0
  bBar := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  dBar := Matrix.of fun i _ ↦ if i = 1 then 1 else 0
  aTilde _ := Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
  bTilde _ := 0
  dTilde _ := 0

private noncomputable def exampleProblem : CovarianceSteeringProblem 2 2 1 1 1 1 1 where
  dyn := exampleDyn
  mu0 := ![1, 0]
  sigma0 := Matrix.diagonal ![1, 0]
  muF := 0
  sigmaF := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 4 else 1) else (if j = 0 then 1 else 2)
  cost := ⟨1, 1⟩
  chance :=
    { alphaX := fun _ ↦ ![1, 1]
      betaX := fun _ ↦ 3
      deltaX := fun _ ↦ 1 / 2
      alphaU := fun _ ↦ ![1]
      betaU := fun _ ↦ 3
      deltaU := fun _ ↦ 1 / 2 }

private noncomputable def examplePolicy : AffineFeedbackPolicy 2 2 1 where
  gain k :=
    if k = 0 then Matrix.of fun _ j ↦ if j = 0 then 1 else 0
    else Matrix.of fun _ _ ↦ 1
  feedforward k := if k = 0 then ![-1] else ![0]

private lemma exampleProblem_dyn : exampleProblem.dyn = exampleDyn := rfl

private lemma castSuccWord_one_nil :
    castSuccWord (1 : Fin 2) (nilWordUpTo 1 0) = nilWordUpTo 1 1 := by ext1; simp

private lemma snocWord_one_nil :
    snocWord (1 : Fin 2) (nilWordUpTo 1 0) 0 = ⟨[0], by decide⟩ := by ext1; simp

private lemma exampleEns_isWellPosed :
    IsWellPosedEnsemble exampleEns exampleProblem.mu0 exampleProblem.sigma0 := by
  rw [isWellPosedEnsemble_def]
  have hsign : Measurable signBool := measurable_of_countable signBool
  have hx0_meas : Measurable exampleEns.x0 := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    fin_cases i
    · exact measurable_const.add (hsign.comp (measurable_pi_apply (Sum.inl ())))
    · exact measurable_const
  have hw_meas : ∀ k : Fin 2, Measurable (exampleEns.w k) := fun k ↦ by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    fin_cases i
    exact hsign.comp (measurable_pi_apply (Sum.inr (Sum.inl k)))
  have hp_meas : ∀ j : Fin 1, Measurable (exampleEns.p j) := fun j ↦
    hsign.comp (measurable_pi_apply (Sum.inr (Sum.inr j)))
  refine ⟨instIsProbExampleEns, hx0_meas, hw_meas, hp_meas,
    fun _ ↦ MemLp.of_discrete, fun _ _ ↦ MemLp.of_discrete, fun _ _ ↦ MemLp.of_discrete,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i; revert i; rw [Fin.forall_fin_two]
    constructor
    · simp only [vecMean_apply, exampleEns, exampleProblem, Fin.isValue, Matrix.cons_val_zero]
      rw [integral_example_eval_comp (Sum.inl ()) (fun b ↦ 1 + signBool b)]
      dsimp only [signBool]; norm_num
    · simp [vecMean_apply, exampleEns, exampleProblem]
  · ext i j; revert j; rw [Fin.forall_fin_two]; revert i; rw [Fin.forall_fin_two]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · rw [vecCov_apply, covariance_eq_sub MemLp.of_discrete MemLp.of_discrete]
      simp only [Pi.mul_apply, exampleEns, exampleProblem, Fin.isValue, Matrix.cons_val_zero,
        Matrix.diagonal_apply_eq]
      rw [integral_example_eval_comp (Sum.inl ()) (fun b ↦ (1 + signBool b) * (1 + signBool b)),
        integral_example_eval_comp (Sum.inl ()) (fun b ↦ 1 + signBool b)]
      dsimp only [signBool]; norm_num
    · rw [vecCov_apply, covariance_eq_sub MemLp.of_discrete MemLp.of_discrete]
      simp [exampleEns, exampleProblem]
    · rw [vecCov_apply, covariance_eq_sub MemLp.of_discrete MemLp.of_discrete]
      simp [exampleEns, exampleProblem]
    · rw [vecCov_apply, covariance_eq_sub MemLp.of_discrete MemLp.of_discrete]
      simp [exampleEns, exampleProblem]
  · intro k; ext i; revert i; rw [Fin.forall_fin_one]
    simp only [vecMean_apply, exampleEns, Fin.isValue, Matrix.cons_val_zero, Pi.zero_apply]
    rw [integral_example_eval_comp (Sum.inr (Sum.inl k)) signBool]
    dsimp only [signBool]; norm_num
  · intro k; ext i j; revert j; rw [Fin.forall_fin_one]; revert i; rw [Fin.forall_fin_one]
    rw [vecCov_apply, covariance_eq_sub MemLp.of_discrete MemLp.of_discrete]
    simp only [Pi.mul_apply, exampleEns, Fin.isValue, Matrix.cons_val_zero, Matrix.one_apply_eq]
    rw [integral_example_eval_comp (Sum.inr (Sum.inl k)) (fun b ↦ signBool b * signBool b),
      integral_example_eval_comp (Sum.inr (Sum.inl k)) signBool]
    dsimp only [signBool]; norm_num
  · intro j
    simp only [exampleEns]
    rw [integral_example_eval_comp (Sum.inr (Sum.inr j)) signBool]
    dsimp only [signBool]; norm_num
  · dsimp only [exampleEns]
    have hcomp : iIndepFun (fun idx (ω : ExampleSample) ↦ exampleAtom idx (ω idx)) exampleProb :=
      iIndepFun_pi (μ := fun _ : Unit ⊕ Fin 2 ⊕ Fin 1 ↦ coinMeasure) (X := exampleAtom)
        (fun idx ↦ (measurable_of_countable (exampleAtom idx)).aemeasurable)
    convert hcomp using 1
    funext idx ω
    rw [ensembleRandomFamily_def]
    rcases idx with ⟨⟩ | k | j <;> rfl

private lemma exampleProblem_isRegular : exampleProblem.IsRegular := by
  rw [CovarianceSteeringProblem.isRegular_iff]
  refine ⟨?_, ?_, Matrix.PosSemidef.one, Matrix.PosDef.one, ?_, ?_, ?_, ?_⟩
  · refine Matrix.PosSemidef.diagonal fun i ↦ ?_
    fin_cases i <;> norm_num
  · refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun x hx ↦ ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [exampleProblem, Matrix.conjTranspose_apply, star_trivial]
    · simp only [exampleProblem, dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial,
        Fin.isValue, Matrix.of_apply, ↓reduceIte, one_ne_zero]
      have hpos : (2 * x 0 + x 1 / 2) ^ 2 + 7 / 4 * (x 1) ^ 2 > 0 := by
        by_contra hle
        push Not at hle
        have h1 : 2 * x 0 + x 1 / 2 = 0 := by nlinarith [sq_nonneg (x 1)]
        have h2 : x 1 = 0 := by nlinarith [sq_nonneg (2 * x 0 + x 1 / 2)]
        have h0 : x 0 = 0 := by linarith
        exact hx (funext fun i ↦ by fin_cases i <;> assumption)
      linarith
  · intro ix; simp [exampleProblem]
  · intro iu; simp [exampleProblem]
  · intro ix; simp only [exampleProblem]; norm_num
  · intro iu; simp only [exampleProblem]; norm_num

private lemma paramRawMoment_exampleEns_nil : paramRawMoment exampleEns [] = 1 := by
  simp [paramRawMoment_def, exampleEns, paramWordProd_nil]

private lemma paramRawMoment_exampleEns_one : paramRawMoment exampleEns [0] = 0 := by
  rw [paramRawMoment_def]
  simp_rw [paramWordProd_singleton]
  dsimp only [exampleEns]
  rw [integral_example_eval_comp (Sum.inr (Sum.inr 0)) signBool]
  dsimp only [signBool]; norm_num

private lemma paramRawMoment_exampleEns_two : paramRawMoment exampleEns [0, 0] = 1 := by
  rw [paramRawMoment_def]
  simp_rw [paramWordProd_cons, paramWordProd_nil, mul_one]
  dsimp only [exampleEns]
  rw [integral_example_eval_comp (Sum.inr (Sum.inr 0)) (fun b ↦ signBool b * signBool b)]
  dsimp only [signBool]; norm_num

private lemma paramRawMoment_exampleEns_three : paramRawMoment exampleEns [0, 0, 0] = 0 := by
  rw [paramRawMoment_def]
  simp_rw [paramWordProd_cons, paramWordProd_nil, mul_one]
  dsimp only [exampleEns]
  rw [integral_example_eval_comp (Sum.inr (Sum.inr 0))
    (fun b ↦ signBool b * (signBool b * signBool b))]
  dsimp only [signBool]; norm_num

private lemma paramRawMoment_exampleEns_four :
    paramRawMoment exampleEns [0, 0, 0, 0] = 1 := by
  rw [paramRawMoment_def]
  simp_rw [paramWordProd_cons, paramWordProd_nil, mul_one]
  dsimp only [exampleEns]
  rw [integral_example_eval_comp (Sum.inr (Sum.inr 0))
    (fun b ↦ signBool b * (signBool b * (signBool b * signBool b)))]
  dsimp only [signBool]; norm_num

private lemma paramCrossCov_exampleEns_nil_left (β : List (Fin 1)) :
    paramCrossCov exampleEns [] β = 0 := by
  rw [paramCrossCov_def, funext (paramWordProd_nil exampleEns.p)]
  exact covariance_const_left 1

private lemma paramCrossCov_exampleEns_nil_right (α : List (Fin 1)) :
    paramCrossCov exampleEns α [] = 0 := by
  rw [paramCrossCov_def, funext (paramWordProd_nil exampleEns.p)]
  exact covariance_const_right 1

private lemma paramCrossCov_exampleEns_one_one : paramCrossCov exampleEns [0] [0] = 1 := by
  rw [paramCrossCov_def, covariance_eq_sub MemLp.of_discrete MemLp.of_discrete]
  simp only [Pi.mul_apply, ← paramWordProd_append, List.singleton_append, ← paramRawMoment_def,
    paramRawMoment_exampleEns_two, paramRawMoment_exampleEns_one]
  norm_num

private lemma paramCrossCov_exampleEns_one_two : paramCrossCov exampleEns [0] [0, 0] = 0 := by
  rw [paramCrossCov_def, covariance_eq_sub MemLp.of_discrete MemLp.of_discrete]
  simp only [Pi.mul_apply, ← paramWordProd_append, List.singleton_append, ← paramRawMoment_def,
    paramRawMoment_exampleEns_three, paramRawMoment_exampleEns_one]
  norm_num

private lemma paramCrossCov_exampleEns_two_one : paramCrossCov exampleEns [0, 0] [0] = 0 := by
  rw [paramCrossCov_def, covariance_comm, ← paramCrossCov_def, paramCrossCov_exampleEns_one_two]

private lemma paramCrossCov_exampleEns_two_two :
    paramCrossCov exampleEns [0, 0] [0, 0] = 0 := by
  rw [paramCrossCov_def, covariance_eq_sub MemLp.of_discrete MemLp.of_discrete]
  simp only [Pi.mul_apply, ← paramWordProd_append, List.cons_append, List.nil_append,
    ← paramRawMoment_def, paramRawMoment_exampleEns_four, paramRawMoment_exampleEns_two]
  norm_num

private lemma example_stage1_eq (pol : AffineFeedbackPolicy 2 2 1)
    (s0 : StageMoments 2 2 1 0) (hs0 : s0 = initStageMoments exampleEns exampleProblem.mu0
      exampleProblem.sigma0) :
    let s1 := stepStageMoments exampleDyn exampleEns (pol.gain 0) (pol.feedforward 0) 0 s0
    s1.mean (nilWordUpTo 1 1) = ![pol.gain 0 0 0 + pol.feedforward 0 0, 0] ∧
    s1.mean ⟨[0], by decide⟩ = ![0, 1] ∧
    s1.stateCov (nilWordUpTo 1 1) (nilWordUpTo 1 1) =
      Matrix.diagonal ![(pol.gain 0 0 0) ^ 2, 3] ∧
    s1.stateCov (nilWordUpTo 1 1) ⟨[0], by decide⟩ =
      (Matrix.of fun i j ↦
        if i = 0 ∧ j = 1 then pol.gain 0 0 0
        else if i = 1 ∧ j = 0 then pol.gain 0 0 0 * 2 + pol.feedforward 0 0
        else 0) ∧
    s1.stateCov ⟨[0], by decide⟩ (nilWordUpTo 1 1) =
      (Matrix.of fun i j ↦
        if i = 0 ∧ j = 1 then pol.gain 0 0 0 * 2 + pol.feedforward 0 0
        else if i = 1 ∧ j = 0 then pol.gain 0 0 0
        else 0) ∧
    s1.stateCov ⟨[0], by decide⟩ ⟨[0], by decide⟩ =
      Matrix.diagonal ![(pol.gain 0 0 0) ^ 2 * 2 + (pol.feedforward 0 0) ^ 2 +
        2 * pol.gain 0 0 0 * pol.feedforward 0 0, 2] ∧
    s1.paramCov (nilWordUpTo 1 1) (nilWordUpTo 1 1) = 0 ∧
    s1.paramCov (nilWordUpTo 1 1) ⟨[0], by decide⟩ = ![0, 1] ∧
    s1.paramCov ⟨[0], by decide⟩ (nilWordUpTo 1 1) = 0 ∧
    s1.paramCov ⟨[0], by decide⟩ ⟨[0], by decide⟩ =
      ![pol.gain 0 0 0 + pol.feedforward 0 0, 0] := by
  subst hs0
  dsimp only
  simp only [stepStageMoments_mean, stepStageMoments_stateCov, stepStageMoments_paramCov,
    meanStep_def, stateCovStep_def, paramCovStep_def, initStageMoments_mean,
    initStageMoments_stateCov, initStageMoments_paramCov, initStateParamMean_def,
    initStateParamCov_def, initStateParamCrossCov_def, exampleDyn, exampleProblem]
  simp only [coe_castSuccWord, coe_snocWord, coe_nilWordUpTo, List.cons_append, List.nil_append,
    List.append_nil, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    paramRawMoment_exampleEns_nil, paramRawMoment_exampleEns_one, paramRawMoment_exampleEns_two,
    paramRawMoment_exampleEns_three, paramRawMoment_exampleEns_four,
    paramCrossCov_exampleEns_nil_left, paramCrossCov_exampleEns_nil_right,
    paramCrossCov_exampleEns_one_one, paramCrossCov_exampleEns_one_two,
    paramCrossCov_exampleEns_two_one, paramCrossCov_exampleEns_two_two]
  refine ⟨?m0, ?m1, ?c00, ?c01, ?c10, ?c11, ?p00, ?p01, ?p10, ?p11⟩
  case m0 =>
    ext i; fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Fin.sum_univ_one, Matrix.add_apply, Matrix.zero_apply, Matrix.mul_apply,
        Matrix.of_apply, ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_ne_zero] <;> ring
  case p00 => ext i; fin_cases i <;> simp
  case p10 => ext i; fin_cases i <;> simp
  case m1 =>
    ext i; fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Fin.sum_univ_one, Matrix.add_apply, Matrix.zero_apply, Matrix.mul_apply,
        Matrix.of_apply, ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_ne_zero,
        zero_ne_one, and_self, and_false, false_and] <;> ring
  case p01 =>
    ext i; fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Fin.sum_univ_one, Matrix.add_apply, Matrix.zero_apply, Matrix.mul_apply,
        Matrix.of_apply, ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_ne_zero,
        zero_ne_one, and_self, and_false, false_and] <;> ring
  case p11 =>
    ext i; fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Fin.sum_univ_one, Matrix.add_apply, Matrix.zero_apply, Matrix.mul_apply,
        Matrix.of_apply, ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_ne_zero,
        zero_ne_one, and_self, and_false, false_and] <;> ring
  all_goals
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mul_apply, Matrix.add_apply,
        Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply,
        Matrix.vecMulVec_apply, secondMomentMatrix_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Fin.sum_univ_one, Matrix.of_apply, Matrix.transpose_apply,
        Matrix.diagonal_apply, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Pi.smul_apply, one_ne_zero, zero_ne_one, and_self, and_false,
        false_and] <;> ring

private lemma example_pyrStar_stageMeanCov :
    let pyr := propagateMoments exampleProblem exampleEns examplePolicy
    pyr.stageMean 0 = ![1, 0] ∧
    pyr.stageCov 0 = Matrix.diagonal ![1, 0] ∧
    pyr.stageMean 1 = ![0, 0] ∧
    pyr.stageCov 1 = Matrix.diagonal ![1, 3] := by
  set pyr := propagateMoments exampleProblem exampleEns examplePolicy
  have hs0_eq : pyr.stage 0 = initStageMoments exampleEns exampleProblem.mu0
      exampleProblem.sigma0 := propagateMoments_stage_zero _ _ _
  have hs1 := example_stage1_eq examplePolicy (pyr.stage 0) hs0_eq
  have hs1_eq : pyr.stage 1 = stepStageMoments exampleDyn exampleEns
      (examplePolicy.gain 0) (examplePolicy.feedforward 0) 0 (pyr.stage 0) :=
    propagateMoments_stage_succ exampleProblem exampleEns examplePolicy 0
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [MomentPyramid.stageMean_def, ← MomentPyramid.stage_mean]
    change (pyr.stage 0).mean (nilWordUpTo 1 2) = ![1, 0]
    rw [hs0_eq, initStageMoments_mean, initStateParamMean_def, coe_nilWordUpTo,
      paramRawMoment_exampleEns_nil, one_smul]; rfl
  · rw [MomentPyramid.stageCov_def, ← MomentPyramid.stage_stateCov]
    change (pyr.stage 0).stateCov (nilWordUpTo 1 2) (nilWordUpTo 1 2) = Matrix.diagonal ![1, 0]
    rw [hs0_eq, initStageMoments_stateCov, initStateParamCov_def, coe_nilWordUpTo, List.nil_append,
      paramRawMoment_exampleEns_nil, one_smul]
    ext i j; fin_cases i <;> fin_cases j <;> simp [secondMomentMatrix_apply, exampleProblem]
  · rw [MomentPyramid.stageMean_def, ← MomentPyramid.stage_mean]
    change (pyr.stage 1).mean (nilWordUpTo 1 1) = ![0, 0]
    rw [hs1_eq, hs1.1]; ext i; fin_cases i <;> simp [examplePolicy]
  · rw [MomentPyramid.stageCov_def, ← MomentPyramid.stage_stateCov]
    change (pyr.stage 1).stateCov (nilWordUpTo 1 1) (nilWordUpTo 1 1) = Matrix.diagonal ![1, 3]
    rw [hs1_eq, hs1.2.2.1]; ext i j; fin_cases i <;> fin_cases j <;> simp [examplePolicy]

private lemma example_propagateMoments_feasible :
    IsDeterministicFeasible exampleProblem exampleEns examplePolicy ∧
      (∀ ix k, 0 < stateChanceRefVar exampleProblem.chance
        (propagateMoments exampleProblem exampleEns examplePolicy) ix k) ∧
      (∀ iu k, 0 < inputChanceRefVar exampleProblem.chance examplePolicy
        (propagateMoments exampleProblem exampleEns examplePolicy) iu k) := by
  set pyr := propagateMoments exampleProblem exampleEns examplePolicy
  rcases example_pyrStar_stageMeanCov with ⟨hm0, hc0, hm1, hc1⟩
  have hs1 := example_stage1_eq examplePolicy (pyr.stage 0) (propagateMoments_stage_zero _ _ _)
  have hs1_eq : pyr.stage 1 = stepStageMoments exampleDyn exampleEns
      (examplePolicy.gain 0) (examplePolicy.feedforward 0) 0 (pyr.stage 0) :=
    propagateMoments_stage_succ exampleProblem exampleEns examplePolicy 0
  have hs2_eq : pyr.stage 2 = stepStageMoments exampleDyn exampleEns
      (examplePolicy.gain 1) (examplePolicy.feedforward 1) 1 (pyr.stage 1) :=
    propagateMoments_stage_succ exampleProblem exampleEns examplePolicy 1
  have hm2 : pyr.terminalMean = exampleProblem.muF := by
    rw [MomentPyramid.terminalMean_def, ← MomentPyramid.stage_mean]
    change (pyr.stage 2).mean (nilWordUpTo 1 0) = exampleProblem.muF
    rw [hs2_eq, stepStageMoments_mean, meanStep_def]
    simp only [coe_nilWordUpTo, List.nil_append, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, paramRawMoment_exampleEns_nil, paramRawMoment_exampleEns_one,
      castSuccWord_one_nil, snocWord_one_nil]
    have hmean10 : (pyr.stage 1).mean (nilWordUpTo 1 1) = ![0, 0] := by
      rw [MomentPyramid.stage_mean]; have h := hm1; rw [MomentPyramid.stageMean_def] at h; exact h
    have hmean11 : (pyr.stage 1).mean ⟨[0], by decide⟩ = ![0, 1] := hs1_eq ▸ hs1.2.1
    rw [hmean10, hmean11]
    ext i; fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, exampleDyn, examplePolicy, exampleProblem,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_one, Matrix.add_apply,
        Matrix.zero_apply, Matrix.mul_apply, Matrix.of_apply, ↓reduceIte, Pi.add_apply,
        Pi.smul_apply, Pi.zero_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, one_ne_zero, zero_ne_one, and_self, and_false, false_and] <;> ring
  have hc2 : pyr.terminalCov = exampleProblem.sigmaF := by
    rw [MomentPyramid.terminalCov_def, ← MomentPyramid.stage_stateCov]
    change (pyr.stage 2).stateCov (nilWordUpTo 1 0) (nilWordUpTo 1 0) = exampleProblem.sigmaF
    rw [hs2_eq, stepStageMoments_stateCov, stateCovStep_def]
    have hsc00 : (pyr.stage 1).stateCov (nilWordUpTo 1 1) (nilWordUpTo 1 1) =
        Matrix.diagonal ![1, 3] := by
      rw [MomentPyramid.stage_stateCov]
      have h := hc1; rw [MomentPyramid.stageCov_def] at h; exact h
    have hsc01 : (pyr.stage 1).stateCov (nilWordUpTo 1 1) ⟨[0], by decide⟩ =
        (Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then 1 else 0) := by
      have h := hs1_eq ▸ hs1.2.2.2.1
      simp only [examplePolicy, ↓reduceIte, Matrix.of_apply, Fin.isValue,
        Matrix.cons_val_zero] at h
      norm_num at h; rw [MomentPyramid.stage_stateCov]; exact h
    have hsc10 : (pyr.stage 1).stateCov ⟨[0], by decide⟩ (nilWordUpTo 1 1) =
        (Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then 1 else 0) := by
      have h := hs1_eq ▸ hs1.2.2.2.2.1
      simp only [examplePolicy, ↓reduceIte, Matrix.of_apply, Fin.isValue,
        Matrix.cons_val_zero] at h
      norm_num at h; rw [MomentPyramid.stage_stateCov]; exact h
    have hsc11 : (pyr.stage 1).stateCov ⟨[0], by decide⟩ ⟨[0], by decide⟩ =
        Matrix.diagonal ![1, 2] := by
      have h := hs1_eq ▸ hs1.2.2.2.2.2.1
      simp only [examplePolicy, ↓reduceIte, Matrix.of_apply, Fin.isValue,
        Matrix.cons_val_zero] at h
      norm_num at h; rw [MomentPyramid.stage_stateCov]; exact h
    have hpc00 : (pyr.stage 1).paramCov (nilWordUpTo 1 1) (nilWordUpTo 1 1) = 0 :=
      hs1_eq ▸ hs1.2.2.2.2.2.2.1
    have hpc01 : (pyr.stage 1).paramCov (nilWordUpTo 1 1) ⟨[0], by decide⟩ = ![0, 1] :=
      hs1_eq ▸ hs1.2.2.2.2.2.2.2.1
    have hpc10 : (pyr.stage 1).paramCov ⟨[0], by decide⟩ (nilWordUpTo 1 1) = 0 :=
      hs1_eq ▸ hs1.2.2.2.2.2.2.2.2.1
    have hpc11 : (pyr.stage 1).paramCov ⟨[0], by decide⟩ ⟨[0], by decide⟩ = ![0, 0] := by
      have h := hs1_eq ▸ hs1.2.2.2.2.2.2.2.2.2
      simp only [examplePolicy, ↓reduceIte, Matrix.of_apply, Fin.isValue,
        Matrix.cons_val_zero] at h
      norm_num at h; rw [MomentPyramid.stage_paramCov]; exact h
    simp only [coe_nilWordUpTo, List.nil_append, List.append_nil, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, paramRawMoment_exampleEns_nil,
      paramRawMoment_exampleEns_one, paramCrossCov_exampleEns_nil_left,
      paramCrossCov_exampleEns_nil_right, paramCrossCov_exampleEns_one_one,
      castSuccWord_one_nil, snocWord_one_nil, hsc00, hsc01, hsc10, hsc11,
      hpc00, hpc01, hpc10, hpc11]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, exampleDyn, examplePolicy, exampleProblem,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply, Matrix.mul_apply,
        Matrix.transpose_apply, Matrix.of_apply, Matrix.diagonal_apply, Matrix.vecMulVec_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_one, ↓reduceIte,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.zero_apply,
        one_ne_zero, zero_ne_one, and_self, and_false, false_and] <;> norm_num
  rw [isDeterministicFeasible_def]
  refine ⟨⟨fun ix k ↦ ?_, fun iu k ↦ ?_, hm2, hc2⟩, fun ix k ↦ ?_, fun iu k ↦ ?_⟩
  · rw [stateChanceCon_def]
    have hκ : ChanceConstrained.cantelliReliabilityIndex (exampleProblem.chance.deltaX ix) = 1 :=
      ChanceConstrained.cantelliReliabilityIndex_one_half
    rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨j, rfl⟩
    · rw [hm0, hc0, hκ]
      simp only [exampleProblem, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
        Matrix.diagonal_apply, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, one_ne_zero, zero_ne_one]; norm_num
    · rw [Fin.eq_zero j, show (0 : Fin 1).succ = 1 from rfl, hm1, hc1, hκ]
      simp only [exampleProblem, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
        Matrix.diagonal_apply, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, one_ne_zero, zero_ne_one]
      norm_num; nlinarith [Real.sqrt_nonneg 4, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 4)]
  · rw [inputChanceCon_def]
    have hκ : ChanceConstrained.cantelliReliabilityIndex (exampleProblem.chance.deltaU iu) = 1 :=
      ChanceConstrained.cantelliReliabilityIndex_one_half
    rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨j, rfl⟩
    · rw [hm0, hc0, hκ]
      simp only [exampleProblem, examplePolicy, Matrix.mul_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Fin.sum_univ_one, Fin.isValue, Matrix.of_apply, Matrix.transpose_apply,
        Matrix.diagonal_apply, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Pi.add_apply, one_ne_zero, zero_ne_one]; norm_num
    · rw [Fin.eq_zero j, show (0 : Fin 1).succ = 1 from rfl, hm1, hc1, hκ]
      simp only [exampleProblem, examplePolicy, Matrix.mul_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Fin.sum_univ_one, Fin.isValue, Matrix.of_apply, Matrix.transpose_apply,
        Matrix.diagonal_apply, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Pi.add_apply, one_ne_zero, zero_ne_one]
      norm_num; nlinarith [Real.sqrt_nonneg 4, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 4)]
  · rw [stateChanceRefVar_def]
    rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨j, rfl⟩
    · rw [hc0]; simp [exampleProblem, Matrix.mulVec, dotProduct]
    · rw [Fin.eq_zero j, show (0 : Fin 1).succ = 1 from rfl, hc1]
      simp only [exampleProblem, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
        Matrix.diagonal_apply, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, one_ne_zero, zero_ne_one]; norm_num
  · rw [inputChanceRefVar_def]
    rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨j, rfl⟩
    · rw [hc0]; simp [exampleProblem, examplePolicy, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    · rw [Fin.eq_zero j, show (0 : Fin 1).succ = 1 from rfl, hc1]
      simp only [exampleProblem, examplePolicy, Matrix.mul_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Fin.sum_univ_one, Fin.isValue, Matrix.of_apply, Matrix.transpose_apply,
        Matrix.diagonal_apply, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, one_ne_zero, zero_ne_one]; norm_num

private lemma example_initStageMoments_eq :
    let s0 := initStageMoments exampleEns exampleProblem.mu0 exampleProblem.sigma0
    s0.mean (nilWordUpTo 1 2) = ![1, 0] ∧
    s0.mean ⟨[0], by decide⟩ = 0 ∧
    s0.stateCov (nilWordUpTo 1 2) (nilWordUpTo 1 2) = Matrix.diagonal ![1, 0] ∧
    s0.stateCov ⟨[0], by decide⟩ ⟨[0], by decide⟩ = Matrix.diagonal ![2, 0] ∧
    s0.stateCov (nilWordUpTo 1 2) ⟨[0], by decide⟩ = 0 ∧
    s0.stateCov ⟨[0], by decide⟩ (nilWordUpTo 1 2) = 0 ∧
    s0.stateCov ⟨[0], by decide⟩ ⟨[0, 0], by decide⟩ = 0 ∧
    s0.stateCov ⟨[0, 0], by decide⟩ ⟨[0], by decide⟩ = 0 ∧
    s0.paramCov ⟨[0], by decide⟩ ⟨[0], by decide⟩ = ![1, 0] ∧
    s0.paramCov (nilWordUpTo 1 2) (nilWordUpTo 1 2) = 0 ∧
    s0.paramCov (nilWordUpTo 1 2) ⟨[0], by decide⟩ = 0 ∧
    s0.paramCov ⟨[0], by decide⟩ (nilWordUpTo 1 2) = 0 ∧
    s0.paramCov ⟨[0], by decide⟩ ⟨[0, 0], by decide⟩ = 0 ∧
    s0.paramCov ⟨[0, 0], by decide⟩ ⟨[0], by decide⟩ = 0 := by
  dsimp only
  simp only [initStageMoments_mean, initStageMoments_stateCov, initStageMoments_paramCov,
    initStateParamMean_def, initStateParamCov_def, initStateParamCrossCov_def, coe_nilWordUpTo,
    List.cons_append, List.nil_append, List.append_nil, paramRawMoment_exampleEns_nil,
    paramRawMoment_exampleEns_one, paramRawMoment_exampleEns_two, paramRawMoment_exampleEns_three,
    one_smul, zero_smul, mul_one, mul_zero, sub_zero, sub_self, and_self, true_and, and_true]
  refine ⟨rfl, ?_, ?_, rfl⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [secondMomentMatrix_apply, exampleProblem]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, secondMomentMatrix_apply,
        exampleProblem, Matrix.diagonal_apply, ↓reduceIte, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, one_ne_zero, zero_ne_one] <;> norm_num

private lemma example_subproblem_stage1_eq {z : DecisionVec 2 2 1 1}
    (hz : z ∈ (convexSubproblem exampleProblem exampleEns 1 examplePolicy
      (propagateMoments exampleProblem exampleEns examplePolicy)).feasibleSet) :
    let pol := unpackPolicy z
    let pyr := unpackPyramid z
    pyr.stageMean 0 = ![1, 0] ∧
    pyr.stageCov 0 = Matrix.diagonal ![1, 0] ∧
    pyr.stageMean 1 = ![pol.gain 0 0 0 + pol.feedforward 0 0, 0] ∧
    pyr.stageCov 1 = Matrix.diagonal ![2 * pol.gain 0 0 0 - 1, 3] ∧
    ((pyr.stage 1).stateCov ⟨[0], by decide⟩ ⟨[0], by decide⟩) 0 0 =
      2 * pol.gain 0 0 0 - 1 ∧
    (pyr.stage 1).paramCov (nilWordUpTo 1 1) (nilWordUpTo 1 1) = 0 := by
  dsimp only
  rw [Optimization.NonlinearProgram.mem_feasibleSet_iff, isFeasible_convexSubproblem_iff] at hz
  rcases hz with ⟨h0, hs, _, _, _, _⟩
  set pol := unpackPolicy z
  set pyr := unpackPyramid z
  have hst0Star : (propagateMoments exampleProblem exampleEns examplePolicy).stage 0 =
      initStageMoments exampleEns exampleProblem.mu0 exampleProblem.sigma0 :=
    propagateMoments_stage_zero _ _ _
  have hst1 : pyr.stage 1 = stepStageMomentsLin exampleDyn exampleEns (examplePolicy.gain 0)
      (examplePolicy.feedforward 0) 0
      (initStageMoments exampleEns exampleProblem.mu0 exampleProblem.sigma0) (pyr.stage 0)
      (pol.gain 0) (pol.feedforward 0) := by
    have hs0 : pyr.stage 1 = stepStageMomentsLin exampleProblem.dyn exampleEns
        (examplePolicy.gain 0) (examplePolicy.feedforward 0) 0
        ((propagateMoments exampleProblem exampleEns examplePolicy).stage 0) (pyr.stage 0)
        (pol.gain 0) (pol.feedforward 0) := hs 0
    rw [exampleProblem_dyn, hst0Star] at hs0
    exact hs0
  rcases example_initStageMoments_eq with
    ⟨h0_m0, h0_m1, h0_sc00, h0_sc11, h0_sc01, h0_sc10, h0_sc12, h0_sc21,
      h0_pc11, h0_pc00, h0_pc01, h0_pc10, h0_pc12, h0_pc21⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [MomentPyramid.stageMean_def, ← MomentPyramid.stage_mean]
    change (pyr.stage 0).mean (nilWordUpTo 1 2) = ![1, 0]
    rw [h0]; exact h0_m0
  · rw [MomentPyramid.stageCov_def, ← MomentPyramid.stage_stateCov]
    change (pyr.stage 0).stateCov (nilWordUpTo 1 2) (nilWordUpTo 1 2) = Matrix.diagonal ![1, 0]
    rw [h0]; exact h0_sc00
  · rw [MomentPyramid.stageMean_def, ← MomentPyramid.stage_mean]
    change (pyr.stage 1).mean (nilWordUpTo 1 1) = ![pol.gain 0 0 0 + pol.feedforward 0 0, 0]
    rw [hst1, stepStageMomentsLin_mean, meanStepLin_def]
    simp only [coe_nilWordUpTo, List.nil_append, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, paramRawMoment_exampleEns_nil, paramRawMoment_exampleEns_one,
      linBilinear_def, h0]
    rw [show castSuccWord (0 : Fin 2) (nilWordUpTo 1 1) = nilWordUpTo 1 2 from by ext1; simp,
      show snocWord (0 : Fin 2) (nilWordUpTo 1 1) 0 = ⟨[0], by decide⟩ from by ext1; simp,
      h0_m0, h0_m1]
    ext i; fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, exampleDyn, examplePolicy, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two, Fin.sum_univ_one, Matrix.sub_apply, Matrix.zero_apply,
        Matrix.of_apply, ↓reduceIte, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply,
        smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        one_ne_zero, zero_ne_one, and_self, and_false, false_and] <;> ring
  · rw [MomentPyramid.stageCov_def, ← MomentPyramid.stage_stateCov]
    change (pyr.stage 1).stateCov (nilWordUpTo 1 1) (nilWordUpTo 1 1) =
      Matrix.diagonal ![2 * pol.gain 0 0 0 - 1, 3]
    rw [hst1, stepStageMomentsLin_stateCov, stateCovStepLin_def]
    simp only [coe_nilWordUpTo, List.nil_append, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, paramRawMoment_exampleEns_nil, paramRawMoment_exampleEns_one,
      paramCrossCov_exampleEns_nil_left, paramCrossCov_exampleEns_nil_right,
      paramCrossCov_exampleEns_one_one, h0]
    rw [show castSuccWord (0 : Fin 2) (nilWordUpTo 1 1) = nilWordUpTo 1 2 from by ext1; simp,
      show snocWord (0 : Fin 2) (nilWordUpTo 1 1) 0 = ⟨[0], by decide⟩ from by ext1; simp,
      h0_sc00, h0_sc11, h0_sc01, h0_sc10, h0_pc00, h0_pc01, h0_pc10, h0_pc11]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, quadCovBlockLin_def, linBilinear_def,
        linTrilinear_def, exampleDyn, examplePolicy, Matrix.add_apply, Matrix.sub_apply,
        Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply, Matrix.mul_apply,
        Matrix.transpose_apply, Matrix.of_apply, Matrix.diagonal_apply, Matrix.vecMulVec_apply,
        Pi.sub_apply, Pi.zero_apply, Fin.sum_univ_two, Fin.sum_univ_one, ↓reduceIte,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_ne_zero,
        zero_ne_one, and_self, and_false, false_and] <;> ring
  · rw [hst1]
    change (stepStageMomentsLin exampleDyn exampleEns (examplePolicy.gain 0)
        (examplePolicy.feedforward 0) 0
        (initStageMoments exampleEns exampleProblem.mu0 exampleProblem.sigma0) (pyr.stage 0)
        (pol.gain 0) (pol.feedforward 0)).stateCov ⟨[0], by decide⟩ ⟨[0], by decide⟩ 0 0 =
      2 * pol.gain 0 0 0 - 1
    rw [stepStageMomentsLin_stateCov, stateCovStepLin_def]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      List.singleton_append, paramRawMoment_exampleEns_two, paramRawMoment_exampleEns_three,
      paramCrossCov_exampleEns_one_one, paramCrossCov_exampleEns_one_two,
      paramCrossCov_exampleEns_two_one, paramCrossCov_exampleEns_two_two, h0]
    rw [show castSuccWord (0 : Fin 2) (⟨[0], by decide⟩ : WordUpTo 1 1) = ⟨[0], by decide⟩ from by
        ext1; simp,
      show snocWord (0 : Fin 2) (⟨[0], by decide⟩ : WordUpTo 1 1) 0 = ⟨[0, 0], by decide⟩ from by
        ext1; simp,
      h0_sc11, h0_sc12, h0_sc21, h0_pc11, h0_pc12, h0_pc21]
    simp only [Fin.isValue, quadCovBlockLin_def, linBilinear_def, linTrilinear_def, exampleDyn,
      examplePolicy, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.zero_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.diagonal_apply, Matrix.vecMulVec_apply, Pi.sub_apply, Pi.zero_apply, Fin.sum_univ_two,
      Fin.sum_univ_one, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, one_ne_zero, zero_ne_one, false_and]
    ring
  · rw [hst1, stepStageMomentsLin_paramCov, paramCovStepLin_def]
    simp only [coe_nilWordUpTo, List.nil_append, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, paramCrossCov_exampleEns_nil_left, linBilinear_def, h0]
    rw [show castSuccWord (0 : Fin 2) (nilWordUpTo 1 1) = nilWordUpTo 1 2 from by ext1; simp,
      show snocWord (0 : Fin 2) (nilWordUpTo 1 1) 0 = ⟨[0], by decide⟩ from by ext1; simp,
      h0_pc00, h0_pc10]
    simp [exampleDyn]

private lemma example_subproblem_terminal_relations {z : DecisionVec 2 2 1 1}
    (hz : z ∈ (convexSubproblem exampleProblem exampleEns 1 examplePolicy
      (propagateMoments exampleProblem exampleEns examplePolicy)).feasibleSet) :
    let pol := unpackPolicy z
    let pyr := unpackPyramid z
    let pyrStar := propagateMoments exampleProblem exampleEns examplePolicy
    pol.gain 0 0 0 = 1 ∧
    pol.feedforward 0 0 + pol.feedforward 1 0 = -1 ∧
    (linTrilinear (fun X Y Z ↦ X * Y * Z)
      (examplePolicy.gain 1) (pyrStar.stageCov 1) (examplePolicy.gain 1)ᵀ
      (pol.gain 1) (pyr.stageCov 1) (pol.gain 1)ᵀ) 0 0 = 4 := by
  dsimp only
  rcases example_subproblem_stage1_eq hz with ⟨_, _, hm1_val, _, hc1_11_val, hpc1_00⟩
  rw [Optimization.NonlinearProgram.mem_feasibleSet_iff, isFeasible_convexSubproblem_iff] at hz
  rcases hz with ⟨_, hs, _, _, htm, htc⟩
  set pyrStar := propagateMoments exampleProblem exampleEns examplePolicy
  set pol := unpackPolicy z
  set pyr := unpackPyramid z
  have hs1 := example_stage1_eq examplePolicy (pyrStar.stage 0) (propagateMoments_stage_zero _ _ _)
  have hs1_eq : pyrStar.stage 1 = stepStageMoments exampleDyn exampleEns
      (examplePolicy.gain 0) (examplePolicy.feedforward 0) 0 (pyrStar.stage 0) :=
    propagateMoments_stage_succ exampleProblem exampleEns examplePolicy 0
  have hst2 : pyr.stage 2 = stepStageMomentsLin exampleDyn exampleEns (examplePolicy.gain 1)
      (examplePolicy.feedforward 1) 1 (pyrStar.stage 1) (pyr.stage 1)
      (pol.gain 1) (pol.feedforward 1) := by
    have hs1' : pyr.stage 2 = stepStageMomentsLin exampleProblem.dyn exampleEns
        (examplePolicy.gain 1) (examplePolicy.feedforward 1) 1 (pyrStar.stage 1) (pyr.stage 1)
        (pol.gain 1) (pol.feedforward 1) := hs 1
    rwa [exampleProblem_dyn] at hs1'
  have hL00 : pol.gain 0 0 0 = 1 := by
    have heq2 : (pyr.stage 2).stateCov (nilWordUpTo 1 0) (nilWordUpTo 1 0) 1 1 =
        exampleProblem.sigmaF 1 1 := by
      have h := congr_fun (congr_fun htc 1) 1
      rw [MomentPyramid.terminalCov_def, ← MomentPyramid.stage_stateCov] at h
      exact h
    rw [hst2, stepStageMomentsLin_stateCov, stateCovStepLin_def] at heq2
    simp only [coe_nilWordUpTo, List.nil_append, List.append_nil, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, paramRawMoment_exampleEns_nil,
      paramRawMoment_exampleEns_one, paramCrossCov_exampleEns_nil_left,
      paramCrossCov_exampleEns_nil_right, paramCrossCov_exampleEns_one_one,
      castSuccWord_one_nil, snocWord_one_nil, exampleProblem] at heq2
    simp only [quadCovBlockLin_def, linBilinear_def, linTrilinear_def, exampleDyn, examplePolicy,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.vecMulVec_apply,
      Matrix.transpose_apply, Matrix.of_apply, Matrix.zero_apply, Fin.sum_univ_two,
      Fin.sum_univ_one, ↓reduceIte, one_ne_zero, and_self, and_false, zero_mul, mul_zero,
      zero_add, add_zero, one_mul, mul_one, zero_smul, one_smul, Fin.isValue] at heq2
    rw [hc1_11_val] at heq2
    linarith
  refine ⟨hL00, ?_, ?_⟩
  · have heq2 : (pyr.stage 2).mean (nilWordUpTo 1 0) 0 = exampleProblem.muF 0 := by
      have h := congr_fun htm 0
      rw [MomentPyramid.terminalMean_def, ← MomentPyramid.stage_mean] at h
      exact h
    rw [hst2, stepStageMomentsLin_mean, meanStepLin_def] at heq2
    simp only [coe_nilWordUpTo, List.nil_append, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, paramRawMoment_exampleEns_nil, paramRawMoment_exampleEns_one,
      linBilinear_def, castSuccWord_one_nil, snocWord_one_nil, exampleProblem] at heq2
    have h1 : (pyr.stage 1).mean (nilWordUpTo 1 1) =
        ![pol.gain 0 0 0 + pol.feedforward 0 0, 0] := by
      rw [MomentPyramid.stage_mean]
      have h := hm1_val; rw [MomentPyramid.stageMean_def] at h; exact h
    have h1Star : (pyrStar.stage 1).mean (nilWordUpTo 1 1) = ![0, 0] := by
      rw [MomentPyramid.stage_mean]
      have h := example_pyrStar_stageMeanCov.2.2.1
      rw [MomentPyramid.stageMean_def] at h; exact h
    have h2Star : (pyrStar.stage 1).mean ⟨[0], by decide⟩ = ![0, 1] := hs1_eq ▸ hs1.2.1
    rw [h1, h1Star, h2Star] at heq2
    simp only [exampleDyn, examplePolicy, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Fin.sum_univ_one, Fin.isValue, Matrix.sub_apply, Matrix.zero_apply, Matrix.of_apply,
      ↓reduceIte, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_ne_zero,
      zero_ne_one, false_and] at heq2
    linarith
  · have heq2 : (pyr.stage 2).stateCov (nilWordUpTo 1 0) (nilWordUpTo 1 0) 0 0 =
        exampleProblem.sigmaF 0 0 := by
      have h := congr_fun (congr_fun htc 0) 0
      rw [MomentPyramid.terminalCov_def, ← MomentPyramid.stage_stateCov] at h
      exact h
    rw [hst2, stepStageMomentsLin_stateCov, stateCovStepLin_def] at heq2
    simp only [coe_nilWordUpTo, List.nil_append, List.append_nil, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, paramRawMoment_exampleEns_nil,
      paramRawMoment_exampleEns_one, paramCrossCov_exampleEns_nil_left,
      paramCrossCov_exampleEns_nil_right, paramCrossCov_exampleEns_one_one,
      castSuccWord_one_nil, snocWord_one_nil, exampleProblem] at heq2
    have hpc1_00Star : (pyrStar.stage 1).paramCov (nilWordUpTo 1 1) (nilWordUpTo 1 1) = 0 :=
      hs1_eq ▸ hs1.2.2.2.2.2.2.1
    simp only [quadCovBlockLin_def, exampleDyn, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.zero_apply,
      Fin.sum_univ_two, Fin.sum_univ_one, ↓reduceIte, zero_ne_one, false_and, zero_mul, mul_zero,
      Finset.sum_const_zero, zero_add, add_zero, hpc1_00, hpc1_00Star, linBilinear_def,
      Matrix.sub_apply, Pi.sub_apply, Matrix.vecMulVec_apply, Pi.zero_apply, sub_zero, one_mul,
      mul_one, Fin.isValue] at heq2
    rw [linTrilinear_def, MomentPyramid.stageCov_def, MomentPyramid.stageCov_def,
      ← MomentPyramid.stage_stateCov, ← MomentPyramid.stage_stateCov]
    simp only [linTrilinear_def, sub_self, Matrix.zero_vecMulVec, Matrix.mul_zero,
      Matrix.add_apply, Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.zero_apply, mul_zero,
      zero_mul, Finset.sum_const_zero, add_zero, Matrix.zero_apply] at heq2
    exact heq2

private lemma example_isMinOn_convexSubproblem :
    let pyrStar := propagateMoments exampleProblem exampleEns examplePolicy
    IsMinOn (convexSubproblem exampleProblem exampleEns 1 examplePolicy pyrStar).obj
      (convexSubproblem exampleProblem exampleEns 1 examplePolicy pyrStar).feasibleSet
      (packDecision examplePolicy pyrStar) := by
  dsimp only
  intro z hz
  change (convexSubproblem exampleProblem exampleEns 1 examplePolicy
      (propagateMoments exampleProblem exampleEns examplePolicy)).obj
      (packDecision examplePolicy (propagateMoments exampleProblem exampleEns examplePolicy)) ≤
    (convexSubproblem exampleProblem exampleEns 1 examplePolicy
      (propagateMoments exampleProblem exampleEns examplePolicy)).obj z
  simp only [convexSubproblem_obj, unpackPolicy_packDecision, unpackPyramid_packDecision]
  rcases example_subproblem_stage1_eq hz with ⟨hm0_val, hc0_val, hm1_val, hc1_val, _, _⟩
  rcases example_subproblem_terminal_relations hz with ⟨hL00, hv01, hsigU1⟩
  rcases example_pyrStar_stageMeanCov with ⟨hm0Star, hc0Star, hm1Star, hc1Star⟩
  set pyrStar := propagateMoments exampleProblem exampleEns examplePolicy
  set pol := unpackPolicy z
  set pyr := unpackPyramid z
  have hL0 : linTrilinear (fun X Y Z ↦ X * Y * Z)
      (examplePolicy.gain 0) (pyrStar.stageCov 0) (examplePolicy.gain 0)ᵀ
      (pol.gain 0) (pyr.stageCov 0) (pol.gain 0)ᵀ 0 0 = 1 := by
    rw [hc0Star, hc0_val]
    simp only [linTrilinear_def, examplePolicy, Matrix.add_apply, Matrix.sub_apply,
      Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
      Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [hL00]; norm_num
  have hL0Star : ((examplePolicy.gain 0 * pyrStar.stageCov 0 * (examplePolicy.gain 0)ᵀ)) 0 0 = 1 :=
    by rw [hc0Star]; simp [examplePolicy, Matrix.mul_apply]
  have hL1Star : ((examplePolicy.gain 1 * pyrStar.stageCov 1 * (examplePolicy.gain 1)ᵀ)) 0 0 = 4 :=
    by
      rw [hc1Star]
      simp only [examplePolicy, Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply,
        Matrix.diagonal_apply, Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      norm_num
  rw [convexCost_self, deterministicCost_def, convexCost_def, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [exampleProblem, stageProxPenaltySq_def, Matrix.mul_one, Fin.isValue]
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_one, Fin.isValue, hL0Star, hL1Star, hL0,
    hsigU1]
  simp only [hm0_val, hc0_val, hm0Star, hc0Star, hm1_val, hc1_val, hm1Star, hc1Star,
    dotProduct, Matrix.mulVec, Matrix.diagonal_apply, Matrix.of_apply, Matrix.one_apply,
    Fin.sum_univ_two, Fin.sum_univ_one, linBilinear_def, Matrix.sub_apply, Pi.sub_apply,
    Pi.add_apply, examplePolicy, Fin.isValue, ↓reduceIte, one_ne_zero, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have h2 : pol.feedforward 1 0 = -1 - pol.feedforward 0 0 := by linarith
  rw [hL00, h2]
  nlinarith [sq_nonneg (pol.feedforward 0 0 + 1), sq_nonneg (pol.gain 0 0 1),
    sq_nonneg (pol.gain 1 0 0 - 1), sq_nonneg (pol.gain 1 0 1 - 1)]

private lemma example_closedLoop_state_param_correlated :
    ∫ ω, closedLoopState exampleProblem.dyn exampleEns examplePolicy 1 ω 1 *
      exampleEns.p 0 ω ∂exampleEns.prob ≠
      (∫ ω, closedLoopState exampleProblem.dyn exampleEns examplePolicy 1 ω 1 ∂exampleEns.prob) *
        (∫ ω, exampleEns.p 0 ω ∂exampleEns.prob) := by
  have heq : (fun ω ↦ closedLoopState exampleProblem.dyn exampleEns examplePolicy 1 ω 1 *
      exampleEns.p 0 ω) = fun ω ↦ (1 + signBool (ω (Sum.inl ()))) *
        (signBool (ω (Sum.inr (Sum.inr 0))) * signBool (ω (Sum.inr (Sum.inr 0)))) +
      signBool (ω (Sum.inr (Sum.inl 0))) * signBool (ω (Sum.inr (Sum.inr 0))) := by
    ext ω
    rw [exampleProblem_dyn]
    rw [show closedLoopState exampleDyn exampleEns examplePolicy 1 ω =
        ![signBool (ω (Sum.inl ())),
          signBool (ω (Sum.inr (Sum.inr 0))) * (1 + signBool (ω (Sum.inl ()))) +
            signBool (ω (Sum.inr (Sum.inl 0)))] from
      (by
        rw [show (1 : Fin 3) = (0 : Fin 2).succ from rfl, closedLoopState_succ,
          Fin.castSucc_zero, closedLoopState_zero]
        simp only [LinearParametricDynamics.openLoopStep_def,
          LinearParametricDynamics.realizedA_def, LinearParametricDynamics.realizedB_def,
          LinearParametricDynamics.realizedD_def, AffineFeedbackPolicy.eval_def, exampleDyn,
          examplePolicy, exampleEns]
        ext i; fin_cases i <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mulVec, dotProduct,
            Fin.sum_univ_two, Matrix.add_apply, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul,
            Matrix.of_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
            ↓reduceIte, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one, one_ne_zero, zero_ne_one, and_self, and_false,
            false_and] <;> ring)]
    simp only [exampleEns, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have hp0 : (∫ ω, exampleEns.p 0 ω ∂exampleEns.prob) = 0 :=
    exampleEns_isWellPosed.integral_p 0
  have hpi : iIndepFun (fun idx (ω : ExampleSample) ↦ ω idx) exampleProb :=
    iIndepFun_pi (μ := fun _ : Unit ⊕ Fin 2 ⊕ Fin 1 ↦ coinMeasure) (X := fun _ b ↦ b)
      (fun _ ↦ measurable_id.aemeasurable)
  have hind1 : (fun ω : ExampleSample ↦ 1 + signBool (ω (Sum.inl ()))) ⟂ᵢ[exampleProb]
      (fun ω : ExampleSample ↦ signBool (ω (Sum.inr (Sum.inr 0))) *
        signBool (ω (Sum.inr (Sum.inr 0)))) :=
    (hpi.indepFun (by decide : (Sum.inl () : Unit ⊕ Fin 2 ⊕ Fin 1) ≠ Sum.inr (Sum.inr 0))).comp
      (measurable_of_countable fun b ↦ 1 + signBool b)
      (measurable_of_countable fun b ↦ signBool b * signBool b)
  have hind2 : (fun ω : ExampleSample ↦ signBool (ω (Sum.inr (Sum.inl 0)))) ⟂ᵢ[exampleProb]
      (fun ω : ExampleSample ↦ signBool (ω (Sum.inr (Sum.inr 0)))) :=
    (hpi.indepFun
        (by decide : (Sum.inr (Sum.inl 0) : Unit ⊕ Fin 2 ⊕ Fin 1) ≠ Sum.inr (Sum.inr 0))).comp
      (measurable_of_countable signBool) (measurable_of_countable signBool)
  have hm_a : AEStronglyMeasurable
      (fun ω : ExampleSample ↦ 1 + signBool (ω (Sum.inl ()))) exampleProb :=
    ((measurable_of_countable fun b ↦ 1 + signBool b).comp
      (measurable_pi_apply _)).aestronglyMeasurable
  have hm_b : AEStronglyMeasurable (fun ω : ExampleSample ↦
      signBool (ω (Sum.inr (Sum.inr 0))) * signBool (ω (Sum.inr (Sum.inr 0)))) exampleProb :=
    ((measurable_of_countable fun b ↦ signBool b * signBool b).comp
      (measurable_pi_apply _)).aestronglyMeasurable
  have hm_w : AEStronglyMeasurable
      (fun ω : ExampleSample ↦ signBool (ω (Sum.inr (Sum.inl 0)))) exampleProb :=
    ((measurable_of_countable signBool).comp (measurable_pi_apply _)).aestronglyMeasurable
  have hm_p : AEStronglyMeasurable
      (fun ω : ExampleSample ↦ signBool (ω (Sum.inr (Sum.inr 0)))) exampleProb :=
    ((measurable_of_countable signBool).comp (measurable_pi_apply _)).aestronglyMeasurable
  have hint : ∫ ω, closedLoopState exampleProblem.dyn exampleEns examplePolicy 1 ω 1 *
      exampleEns.p 0 ω ∂exampleEns.prob = 1 := by
    rw [heq]
    change ∫ ω, (1 + signBool (ω (Sum.inl ()))) * (signBool (ω (Sum.inr (Sum.inr 0))) *
        signBool (ω (Sum.inr (Sum.inr 0)))) +
      signBool (ω (Sum.inr (Sum.inl 0))) * signBool (ω (Sum.inr (Sum.inr 0))) ∂exampleProb = 1
    rw [integral_add Integrable.of_finite Integrable.of_finite,
      hind1.integral_fun_mul_eq_mul_integral hm_a hm_b,
      hind2.integral_fun_mul_eq_mul_integral hm_w hm_p,
      integral_example_eval_comp (Sum.inl ()) (fun b ↦ 1 + signBool b),
      integral_example_eval_comp (Sum.inr (Sum.inr 0)) (fun b ↦ signBool b * signBool b),
      integral_example_eval_comp (Sum.inr (Sum.inl 0)) signBool,
      integral_example_eval_comp (Sum.inr (Sum.inr 0)) signBool]
    dsimp only [signBool]; norm_num
  rw [hint, hp0, mul_zero]; exact one_ne_zero

/-- Existence of a regular two-stage parametric covariance steering problem ($N = 2, n_x = 2,
n_u = 1, n_w = 1, n_p = 1$) and well-posed stochastic ensemble with active multiplicative and
additive uncertainty, nonzero closed-loop state-parameter correlation
$\mathbb{E}[x_{1,1} p_0] \neq \mathbb{E}[x_{1,1}] \mathbb{E}[p_0]$, strictly positive
chance-constraint reference variances, and an affine feedback policy whose propagated moment
pyramid forms a global minimizer and KKT fixed point of `convexSubproblem`, a KKT stationary
point of `deterministicNLP`, and a stochastically feasible controller (`IsStochasticFeasible`). -/
theorem exists_stationary_fixedPoint_and_stochasticFeasible :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (prob : CovarianceSteeringProblem 2 2 1 1 1 1 1)
      (ens : StochasticSteeringEnsemble Ω 2 2 1 1) (polStar : AffineFeedbackPolicy 2 2 1)
      (pyrStar : MomentPyramid 2 2 1) (ΔR : ℝ)
      (μ : DeterministicEqIdx 2 2 1 → ℝ) (lam : DeterministicIneqIdx 2 1 1 → ℝ),
      prob.IsRegular ∧ IsWellPosedEnsemble ens prob.mu0 prob.sigma0 ∧ 0 < ΔR ∧
      pyrStar = propagateMoments prob ens polStar ∧
      (∫ ω, closedLoopState prob.dyn ens polStar 1 ω 1 * ens.p 0 ω ∂ens.prob ≠
        (∫ ω, closedLoopState prob.dyn ens polStar 1 ω 1 ∂ens.prob) *
          (∫ ω, ens.p 0 ω ∂ens.prob)) ∧
      (∀ ix k, 0 < stateChanceRefVar prob.chance pyrStar ix k) ∧
      (∀ iu k, 0 < inputChanceRefVar prob.chance polStar pyrStar iu k) ∧
      IsMinOn (convexSubproblem prob ens ΔR polStar pyrStar).obj
        (convexSubproblem prob ens ΔR polStar pyrStar).feasibleSet
        (packDecision polStar pyrStar) ∧
      (convexSubproblem prob ens ΔR polStar pyrStar).IsKKTPoint
        (packDecision polStar pyrStar) μ lam ∧
      (deterministicNLP prob ens).IsKKTPoint (packDecision polStar pyrStar) μ lam ∧
      scpStep prob ens ΔR (polStar, pyrStar) = some (polStar, pyrStar) ∧
      (∀ ε : ℝ, 0 < ε → ∀ n : ℕ,
        scpIterate prob ens ΔR ε polStar n = some (polStar, pyrStar)) ∧
      IsStochasticFeasible prob ens (closedLoopControl prob.dyn ens polStar) := by
  let pyrStar := propagateMoments exampleProblem exampleEns examplePolicy
  rcases example_propagateMoments_feasible with ⟨hdet, hxRef, huRef⟩
  rw [isDeterministicFeasible_def] at hdet
  have hfeas : (convexSubproblem exampleProblem exampleEns 1 examplePolicy pyrStar).IsFeasible
      (packDecision examplePolicy pyrStar) := by
    rw [isFeasible_convexSubproblem_iff]
    simp only [unpackPolicy_packDecision, unpackPyramid_packDecision]
    refine ⟨propagateMoments_stage_zero _ _ _, fun k ↦ ?_, fun ix k ↦ ?_, fun iu k ↦ ?_,
      hdet.2.2.1, hdet.2.2.2⟩
    · rw [stepStageMomentsLin_self]; exact propagateMoments_stage_succ _ _ _ k
    · rw [stateChanceConLin_self _ _ _ _ (hxRef ix k)]; exact hdet.1 ix k
    · rw [inputChanceConLin_self _ _ _ _ _ (huRef iu k)]; exact hdet.2.1 iu k
  have hmin := example_isMinOn_convexSubproblem
  obtain ⟨μ, lam, hkkt⟩ := exists_isKKTPoint_of_isLocalMinOn exampleProblem exampleEns 1
    examplePolicy pyrStar hfeas hmin.isLocalMinOn
  have hstep := scpStep_fixedPoint_of_isMinOn exampleProblem exampleProblem_isRegular exampleEns
    one_pos examplePolicy hfeas hmin
  have hiter : ∀ ε : ℝ, 0 < ε → ∀ n : ℕ,
      scpIterate exampleProblem exampleEns 1 ε examplePolicy n = some (examplePolicy, pyrStar) :=
    fun ε hε n ↦ scpIterate_const_of_isMinOn exampleProblem exampleProblem_isRegular exampleEns
      one_pos hε examplePolicy hfeas hmin n
  have hthm := scp_fixedPoint_stationary_and_stochasticFeasible exampleProblem
    exampleProblem_isRegular exampleEns_isWellPosed 1 examplePolicy pyrStar hxRef huRef hkkt
  exact ⟨ExampleSample, inferInstance, exampleProblem, exampleEns, examplePolicy, pyrStar, 1,
    μ, lam, exampleProblem_isRegular, exampleEns_isWellPosed, one_pos, rfl,
    example_closedLoop_state_param_correlated, hxRef, huRef, hmin, hkkt, hthm.1,
    hstep, hiter, hthm.2.2.2⟩

end StationaryFixedPointExample

end Papers.arxiv_2303_10293
