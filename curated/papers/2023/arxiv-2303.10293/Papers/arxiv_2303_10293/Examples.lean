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
# Application Models: Holonomic Spacecraft and Kinematic Bicycle

Formalizes the planar holonomic spacecraft and kinematic bicycle vehicle dynamics and covariance
steering problem instances from Sections 4.1–4.2 of
`single_column.tex` (`arXiv:2303.10293v1`), including a concrete
closed-loop relaxed stochastic feasibility witness on spacecraft scenario 0 and exact homogeneous
state augmentation for the kinematic bicycle's constant reference-heading drift. (See
`StationarityWitness.lean` for the concrete two-stage KKT fixed-point and correlation witness.)

## Main declarations

- `Papers.arxiv_2303_10293.spacecraftDynamics`,
  `Papers.arxiv_2303_10293.spacecraftProblem`,
  `Papers.arxiv_2303_10293.spacecraftNoiseScenarios`,
  `Papers.arxiv_2303_10293.isRegular_spacecraftProblem`,
  `Papers.arxiv_2303_10293.spacecraft_scenario0_relaxed_feasible`: planar holonomic spacecraft
  model ($n_x = 4, n_u = 2, n_w = 2, n_p = 1, N = 10$), its three uncertainty scenarios, and a
  closed-loop relaxed stochastic feasibility witness.
- `Papers.arxiv_2303_10293.bicycleDynamics`,
  `Papers.arxiv_2303_10293.bicycleDynamics_augmented_openLoopStep`,
  `Papers.arxiv_2303_10293.bicycleProblem`,
  `Papers.arxiv_2303_10293.bicycleTerminalCov`,
  `Papers.arxiv_2303_10293.bicycleTerminalCov_posDef`,
  `Papers.arxiv_2303_10293.bicycleProblem_closedLoopState_last`,
  `Papers.arxiv_2303_10293.bicycleProblem_stochasticFeasible_of_deterministicFeasible`:
  affine path-following kinematic bicycle model ($n_x = 3, n_u = 1, n_w = 0, n_p = 1$) and its
  homogeneous state-augmented linear steering problem ($n_x = 4$).

## Source correspondence

Formalizes Section 4.1–4.2 of `single_column.tex`
(`arXiv:2303.10293v1`):
- Section 4.1 (Eqs. 22–23, lines 478–574): `spacecraftDynamics`, `spacecraftProblem`,
  `spacecraftNoiseScenarios`, `isRegular_spacecraftProblem`,
  `spacecraft_scenario0_relaxed_feasible`.
- Section 4.2 (Eqs. 24–26, lines 617–660): `bicycleDynamics`,
  `bicycleDynamics_augmented_openLoopStep`, `bicycleProblem`, `bicycleTerminalCov_posDef`,
  `bicycleProblem_closedLoopState_last`,
  `bicycleProblem_stochasticFeasible_of_deterministicFeasible`.
-/

public section

open MeasureTheory ProbabilityTheory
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

/-! ### 1. Section 4.1: Holonomic Spacecraft Control Model (Eqs. 22–23) -/

/-- Discrete-time linear parametric dynamics for a planar holonomic spacecraft under the small
heading-angle approximation $\Psi \approx 0$, with positive mass $m > 0$, time-step $\Delta t > 0$,
nonnegative noise intensities $\theta_x, \theta_w \ge 0$, state
$[\nu_x, \nu_y, X, Y]^\top \in \mathbb{R}^4$, control $[\bar{\tau}_x, \bar{\tau}_y]^\top \in
\mathbb{R}^2$, additive actuation noise $[\tilde{\tau}_x, \tilde{\tau}_y]^\top \in \mathbb{R}^2$,
and uncertain heading parameter $p_1 = \Psi$. -/
noncomputable def spacecraftDynamics (m Δt θx θw : ℝ) (_hm : 0 < m) (_hΔt : 0 < Δt)
    (_hθx : 0 ≤ θx) (_hθw : 0 ≤ θw) :
    LinearParametricDynamics 4 2 2 1 where
  aBar := Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 1
    | 1, 1 => 1
    | 2, 0 => Δt | 2, 2 => 1
    | 3, 1 => Δt | 3, 3 => 1
    | _, _ => 0
  bBar := Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => Δt / m
    | 1, 1 => Δt / m
    | _, _ => 0
  dBar := Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => θw * Δt / m
    | 1, 1 => θw * Δt / m
    | _, _ => 0
  aTilde _ := Matrix.of fun i j ↦
    match i.val, j.val with
    | 2, 1 => -(θx * Δt)
    | 3, 0 => θx * Δt
    | _, _ => 0
  bTilde _ := 0
  dTilde _ := 0

/-- Planar holonomic spacecraft covariance steering problem over horizon $N = 10$ with positive
mass $m > 0$, time-step $\Delta t = 0.2$, nonnegative noise intensities $\theta_x, \theta_w \ge 0$,
initial moments $\mu_0 = [1, -1, 1.5, 1.5]^\top$ and $\Sigma_0 = 0.001 I_4$, and terminal target
$\mu_F = 0$ and $\Sigma_F = \mathrm{diag}(1.2, 1.0, 0.12, 0.12)$ (paired with
`IsDeterministicFeasibleRelaxed` when enforcing the relaxed terminal covariance bound
$\Sigma[x_N, x_N] \preceq \Sigma_F$). -/
noncomputable def spacecraftProblem (m θx θw : ℝ) (hm : 0 < m) (hθx : 0 ≤ θx) (hθw : 0 ≤ θw)
    (cost : QuadraticStageCost 4 2) :
    CovarianceSteeringProblem 10 4 2 2 1 0 0 where
  dyn := spacecraftDynamics m (1 / 5) θx θw hm (by norm_num) hθx hθw
  mu0 := ![1, -1, 3 / 2, 3 / 2]
  sigma0 := (1 / 1000 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ)
  muF := 0
  sigmaF := Matrix.diagonal ![6 / 5, 1, 3 / 25, 3 / 25]
  cost := cost
  chance :=
    { alphaX := Fin.elim0
      betaX := Fin.elim0
      deltaX := Fin.elim0
      alphaU := Fin.elim0
      betaU := Fin.elim0
      deltaU := Fin.elim0 }

/-- Noise intensity pairs $(\theta_x, \theta_w)$ for the three planar spacecraft uncertainty
regimes: purely additive `(0, 1.2)`, purely multiplicative `(0.3, 0)`, and combined
`(0.5, 0.2)`. -/
noncomputable def spacecraftNoiseScenarios : Fin 3 → ℝ × ℝ
  | ⟨0, _⟩ => (0, 6 / 5)
  | ⟨1, _⟩ => (3 / 10, 0)
  | ⟨2, _⟩ => (1 / 2, 1 / 5)

/-- The planar spacecraft covariance steering problem with identity cost weights satisfies
`CovarianceSteeringProblem.IsRegular`. -/
theorem isRegular_spacecraftProblem (m θx θw : ℝ) (hm : 0 < m) (hθx : 0 ≤ θx) (hθw : 0 ≤ θw) :
    (spacecraftProblem m θx θw hm hθx hθw ⟨1, 1⟩).IsRegular := by
  rw [CovarianceSteeringProblem.isRegular_iff]
  refine ⟨?_, ?_, Matrix.PosSemidef.one, Matrix.PosDef.one, ?_, ?_, ?_, ?_⟩
  · exact (Matrix.PosSemidef.one (n := Fin 4) (R := ℝ)).smul (by norm_num)
  · refine Matrix.PosDef.diagonal fun i ↦ ?_
    fin_cases i <;> norm_num
  · intro ix; exact Fin.elim0 ix
  · intro iu; exact Fin.elim0 iu
  · intro ix; exact Fin.elim0 ix
  · intro iu; exact Fin.elim0 iu

section SpacecraftRelaxedWitness

private abbrev SpacecraftSample : Type := (Unit ⊕ Fin 10 ⊕ Fin 1) → (Fin 4 → Bool)

private noncomputable def spacecraftBaseMeasure : Measure (Fin 4 → Bool) :=
  Measure.pi fun _ ↦ coinMeasure

private local instance instIsProbSpacecraftBase : IsProbabilityMeasure spacecraftBaseMeasure :=
  Measure.pi.instIsProbabilityMeasure _

private noncomputable def spacecraftProb : Measure SpacecraftSample :=
  Measure.pi fun _ ↦ spacecraftBaseMeasure

private local instance instIsProbSpacecraft :
    IsProbabilityMeasure spacecraftProb :=
  Measure.pi.instIsProbabilityMeasure _

private noncomputable def spacecraftEns :
    StochasticSteeringEnsemble SpacecraftSample 10 4 2 1 where
  prob := spacecraftProb
  x0 ω i :=
    (spacecraftProblem 1 (spacecraftNoiseScenarios 0).1 (spacecraftNoiseScenarios 0).2
      (by norm_num) (by norm_num [spacecraftNoiseScenarios])
      (by norm_num [spacecraftNoiseScenarios]) ⟨1, 1⟩).mu0 i +
      √(1 / 1000 : ℝ) * signBool (ω (Sum.inl ()) i)
  w k ω i := signBool (ω (Sum.inr (Sum.inl k)) (Fin.castLE (by omega) i))
  p j ω := signBool (ω (Sum.inr (Sum.inr j)) 0)

private local instance instIsProbSpacecraftEns : IsProbabilityMeasure spacecraftEns.prob :=
  instIsProbSpacecraft

private noncomputable def spacecraftAtom (idx : Unit ⊕ Fin 10 ⊕ Fin 1) (v : Fin 4 → Bool) :
    EnsembleComponentType 4 2 idx :=
  match idx with
  | Sum.inl () => fun i ↦
    (spacecraftProblem 1 (spacecraftNoiseScenarios 0).1 (spacecraftNoiseScenarios 0).2
      (by norm_num) (by norm_num [spacecraftNoiseScenarios])
      (by norm_num [spacecraftNoiseScenarios]) ⟨1, 1⟩).mu0 i + √(1 / 1000 : ℝ) * signBool (v i)
  | Sum.inr (Sum.inl _) => fun i ↦ signBool (v (Fin.castLE (by omega) i))
  | Sum.inr (Sum.inr _) => signBool (v 0)

private lemma integral_pi_coinMeasure_eval {n : ℕ} (i : Fin n) (f : Bool → ℝ) :
    ∫ v : Fin n → Bool, f (v i) ∂(Measure.pi fun _ : Fin n ↦ coinMeasure) =
      (f true + f false) / 2 := by
  have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ coinMeasure) i
  have hmap : ∫ x, f x ∂((Measure.pi fun _ : Fin n ↦ coinMeasure).map (Function.eval i)) =
      ∫ v : Fin n → Bool, f (v i) ∂(Measure.pi fun _ : Fin n ↦ coinMeasure) :=
    integral_map (measurable_pi_apply i).aemeasurable
      (measurable_of_countable f).aestronglyMeasurable
  rw [← hmap, hmp.map_eq, integral_coinMeasure]

private lemma cov_pi_coinMeasure_eval_signBool {n : ℕ} (i j : Fin n) :
    covariance (fun v : Fin n → Bool ↦ signBool (v i))
      (fun v : Fin n → Bool ↦ signBool (v j))
      (Measure.pi fun _ : Fin n ↦ coinMeasure) = if i = j then 1 else 0 := by
  let μ : Measure (Fin n → Bool) := Measure.pi fun _ : Fin n ↦ coinMeasure
  have : IsProbabilityMeasure μ := Measure.pi.instIsProbabilityMeasure _
  rw [covariance_eq_sub MemLp.of_discrete MemLp.of_discrete]
  have hm : ∀ k : Fin n, ∫ v : Fin n → Bool, signBool (v k) ∂μ = 0 := fun k ↦ by
    rw [integral_pi_coinMeasure_eval k signBool]
    dsimp only [signBool]; norm_num
  rw [hm i, hm j, mul_zero, sub_zero]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    change ∫ v : Fin n → Bool, signBool (v i) * signBool (v i) ∂μ = 1
    rw [integral_pi_coinMeasure_eval i (fun b ↦ signBool b * signBool b)]
    dsimp only [signBool]; norm_num
  · simp only [hij, ↓reduceIte]
    have hpi : iIndepFun (fun k (v : Fin n → Bool) ↦ v k) μ :=
      iIndepFun_pi (μ := fun _ : Fin n ↦ coinMeasure) (X := fun _ b ↦ b)
        (fun _ ↦ measurable_id.aemeasurable)
    have hind : (fun v : Fin n → Bool ↦ signBool (v i)) ⟂ᵢ[μ]
        (fun v : Fin n → Bool ↦ signBool (v j)) :=
      (hpi.indepFun hij).comp (measurable_of_countable signBool) (measurable_of_countable signBool)
    have hmi : AEStronglyMeasurable (fun v : Fin n → Bool ↦ signBool (v i)) μ :=
      ((measurable_of_countable signBool).comp (measurable_pi_apply i)).aestronglyMeasurable
    have hmj : AEStronglyMeasurable (fun v : Fin n → Bool ↦ signBool (v j)) μ :=
      ((measurable_of_countable signBool).comp (measurable_pi_apply j)).aestronglyMeasurable
    rw [show (fun v : Fin n → Bool ↦ signBool (v i)) * (fun v : Fin n → Bool ↦ signBool (v j)) =
        fun v ↦ signBool (v i) * signBool (v j) from rfl,
      hind.integral_fun_mul_eq_mul_integral hmi hmj, hm i, hm j, mul_zero]

private lemma spacecraftEns_isWellPosed :
    let prob := spacecraftProblem 1 (spacecraftNoiseScenarios 0).1 (spacecraftNoiseScenarios 0).2
      (by norm_num) (by norm_num [spacecraftNoiseScenarios])
      (by norm_num [spacecraftNoiseScenarios]) ⟨1, 1⟩
    IsWellPosedEnsemble spacecraftEns prob.mu0 prob.sigma0 := by
  dsimp only
  set prob := spacecraftProblem 1 (spacecraftNoiseScenarios 0).1 (spacecraftNoiseScenarios 0).2
    (by norm_num) (by norm_num [spacecraftNoiseScenarios])
    (by norm_num [spacecraftNoiseScenarios]) ⟨1, 1⟩
  rw [isWellPosedEnsemble_def]
  have hsign : Measurable signBool := measurable_of_countable signBool
  have hx0_meas : Measurable spacecraftEns.x0 :=
    measurable_pi_iff.mpr fun i ↦ measurable_const.add
      (measurable_const.mul (hsign.comp ((measurable_pi_apply i).comp (measurable_pi_apply _))))
  have hw_meas : ∀ k : Fin 10, Measurable (spacecraftEns.w k) := fun k ↦
    measurable_pi_iff.mpr fun i ↦
      hsign.comp ((measurable_pi_apply _).comp (measurable_pi_apply (Sum.inr (Sum.inl k))))
  have hp_meas : ∀ j : Fin 1, Measurable (spacecraftEns.p j) := fun j ↦
    hsign.comp ((measurable_pi_apply (0 : Fin 4)).comp (measurable_pi_apply (Sum.inr (Sum.inr j))))
  have hmp : ∀ idx : Unit ⊕ Fin 10 ⊕ Fin 1,
      MeasureTheory.MeasurePreserving (Function.eval idx) spacecraftProb spacecraftBaseMeasure :=
    fun idx ↦ MeasureTheory.measurePreserving_eval
      (fun _ : Unit ⊕ Fin 10 ⊕ Fin 1 ↦ spacecraftBaseMeasure) idx
  refine ⟨instIsProbSpacecraft, hx0_meas, hw_meas, hp_meas,
    fun _ ↦ MemLp.of_discrete, fun _ _ ↦ MemLp.of_discrete, fun _ _ ↦ MemLp.of_discrete,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i
    rw [vecMean_apply]
    change ∫ ω : SpacecraftSample,
        (prob.mu0 i + √(1 / 1000 : ℝ) * signBool ((ω (Sum.inl ())) i)) ∂spacecraftProb =
      prob.mu0 i
    have hmap : ∫ v : Fin 4 → Bool, (prob.mu0 i + √(1 / 1000 : ℝ) * signBool (v i))
        ∂(spacecraftProb.map (Function.eval (Sum.inl ()))) =
      ∫ ω : SpacecraftSample,
        (prob.mu0 i + √(1 / 1000 : ℝ) * signBool ((ω (Sum.inl ())) i)) ∂spacecraftProb :=
      integral_map (measurable_pi_apply (Sum.inl ())).aemeasurable
        (measurable_of_countable _).aestronglyMeasurable
    rw [← hmap, (hmp (Sum.inl ())).map_eq, spacecraftBaseMeasure,
      integral_pi_coinMeasure_eval i (fun b ↦ prob.mu0 i + √(1 / 1000 : ℝ) * signBool b)]
    dsimp only [signBool]; simp only [↓reduceIte, Bool.false_eq_true]; ring
  · ext i j
    rw [vecCov_apply]
    have hcov_map : covariance (fun ω : SpacecraftSample ↦
          prob.mu0 i + √(1 / 1000 : ℝ) * signBool ((ω (Sum.inl ())) i))
        (fun ω : SpacecraftSample ↦
          prob.mu0 j + √(1 / 1000 : ℝ) * signBool ((ω (Sum.inl ())) j)) spacecraftProb =
      covariance (fun v : Fin 4 → Bool ↦ prob.mu0 i + √(1 / 1000 : ℝ) * signBool (v i))
        (fun v : Fin 4 → Bool ↦ prob.mu0 j + √(1 / 1000 : ℝ) * signBool (v j))
        (spacecraftProb.map (Function.eval (Sum.inl ()))) :=
      (covariance_map (μ := spacecraftProb)
        (X := fun v : Fin 4 → Bool ↦ prob.mu0 i + √(1 / 1000 : ℝ) * signBool (v i))
        (Y := fun v : Fin 4 → Bool ↦ prob.mu0 j + √(1 / 1000 : ℝ) * signBool (v j))
        (Z := Function.eval (Sum.inl ()))
        (measurable_of_countable _).aestronglyMeasurable
        (measurable_of_countable _).aestronglyMeasurable
        (measurable_pi_apply (Sum.inl ())).aemeasurable).symm
    change covariance (fun ω : SpacecraftSample ↦
          prob.mu0 i + √(1 / 1000 : ℝ) * signBool ((ω (Sum.inl ())) i))
        (fun ω : SpacecraftSample ↦
          prob.mu0 j + √(1 / 1000 : ℝ) * signBool ((ω (Sum.inl ())) j)) spacecraftProb =
      prob.sigma0 i j
    rw [hcov_map, (hmp (Sum.inl ())).map_eq, spacecraftBaseMeasure]
    have hadd_cov :
        covariance (fun v : Fin 4 → Bool ↦ prob.mu0 i + √(1 / 1000 : ℝ) * signBool (v i))
          (fun v : Fin 4 → Bool ↦ prob.mu0 j + √(1 / 1000 : ℝ) * signBool (v j))
          (Measure.pi fun _ : Fin 4 ↦ coinMeasure) =
        (1 / 1000 : ℝ) * covariance (fun v : Fin 4 → Bool ↦ signBool (v i))
          (fun v : Fin 4 → Bool ↦ signBool (v j)) (Measure.pi fun _ : Fin 4 ↦ coinMeasure) := by
      rw [covariance_const_add_left Integrable.of_finite,
        covariance_const_add_right Integrable.of_finite,
        covariance_const_mul_left, covariance_const_mul_right, ← mul_assoc,
        Real.mul_self_sqrt (by norm_num)]
    rw [hadd_cov, cov_pi_coinMeasure_eval_signBool]
    by_cases hij : i = j
    · subst hij; simp [prob, spacecraftProblem]
    · simp [prob, spacecraftProblem, hij]
  · intro k; ext i
    rw [vecMean_apply]
    change ∫ ω : SpacecraftSample,
        signBool ((ω (Sum.inr (Sum.inl k))) (Fin.castLE (by omega) i)) ∂spacecraftProb = 0
    have hmap : ∫ v : Fin 4 → Bool, signBool (v (Fin.castLE (by omega) i))
        ∂(spacecraftProb.map (Function.eval (Sum.inr (Sum.inl k)))) =
      ∫ ω : SpacecraftSample,
        signBool ((ω (Sum.inr (Sum.inl k))) (Fin.castLE (by omega) i)) ∂spacecraftProb :=
      integral_map (measurable_pi_apply _).aemeasurable
        (measurable_of_countable _).aestronglyMeasurable
    rw [← hmap, (hmp (Sum.inr (Sum.inl k))).map_eq, spacecraftBaseMeasure,
      integral_pi_coinMeasure_eval]
    dsimp only [signBool]; norm_num
  · intro k; ext i j
    rw [vecCov_apply]
    have hcov_map : covariance (fun ω : SpacecraftSample ↦
          signBool ((ω (Sum.inr (Sum.inl k))) (Fin.castLE (by omega) i)))
        (fun ω : SpacecraftSample ↦
          signBool ((ω (Sum.inr (Sum.inl k))) (Fin.castLE (by omega) j))) spacecraftProb =
      covariance (fun v : Fin 4 → Bool ↦ signBool (v (Fin.castLE (by omega) i)))
        (fun v : Fin 4 → Bool ↦ signBool (v (Fin.castLE (by omega) j)))
        (spacecraftProb.map (Function.eval (Sum.inr (Sum.inl k)))) :=
      (covariance_map (μ := spacecraftProb)
        (X := fun v : Fin 4 → Bool ↦ signBool (v (Fin.castLE (by omega) i)))
        (Y := fun v : Fin 4 → Bool ↦ signBool (v (Fin.castLE (by omega) j)))
        (Z := Function.eval (Sum.inr (Sum.inl k)))
        (measurable_of_countable _).aestronglyMeasurable
        (measurable_of_countable _).aestronglyMeasurable
        (measurable_pi_apply _).aemeasurable).symm
    change covariance (fun ω : SpacecraftSample ↦
          signBool ((ω (Sum.inr (Sum.inl k))) (Fin.castLE (by omega) i)))
        (fun ω : SpacecraftSample ↦
          signBool ((ω (Sum.inr (Sum.inl k))) (Fin.castLE (by omega) j))) spacecraftProb =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) i j
    rw [hcov_map, (hmp (Sum.inr (Sum.inl k))).map_eq, spacecraftBaseMeasure,
      cov_pi_coinMeasure_eval_signBool]
    simp [Matrix.one_apply, Fin.ext_iff]
  · intro j
    change ∫ ω : SpacecraftSample, signBool (ω (Sum.inr (Sum.inr j)) 0) ∂spacecraftProb = 0
    have hmap : ∫ v : Fin 4 → Bool, signBool (v 0)
        ∂(spacecraftProb.map (Function.eval (Sum.inr (Sum.inr j)))) =
      ∫ ω : SpacecraftSample, signBool (ω (Sum.inr (Sum.inr j)) 0) ∂spacecraftProb :=
      integral_map (measurable_pi_apply _).aemeasurable
        (measurable_of_countable _).aestronglyMeasurable
    rw [← hmap, (hmp (Sum.inr (Sum.inr j))).map_eq, spacecraftBaseMeasure,
      integral_pi_coinMeasure_eval]
    dsimp only [signBool]; norm_num
  · dsimp only [spacecraftEns]
    have hcomp : iIndepFun (fun idx (ω : SpacecraftSample) ↦ spacecraftAtom idx (ω idx))
        spacecraftProb :=
      iIndepFun_pi (μ := fun _ : Unit ⊕ Fin 10 ⊕ Fin 1 ↦ spacecraftBaseMeasure)
        (X := spacecraftAtom)
        (fun idx ↦ (measurable_of_countable (spacecraftAtom idx)).aemeasurable)
    convert hcomp using 1
    funext idx ω
    rw [ensembleRandomFamily_def]
    rcases idx with ⟨⟩ | k | j <;> rfl

private lemma propagateMoments_stageMean_succ_of_tilde_zero {Ω : Type*} [MeasurableSpace Ω]
    {N nx nu nw np : ℕ} (spec : CovarianceSteeringProblem N nx nu nw np 0 0)
    (ens : StochasticSteeringEnsemble Ω N nx nw np)
    (htA : ∀ j, spec.dyn.aTilde j = 0) (htB : ∀ j, spec.dyn.bTilde j = 0)
    (pol : AffineFeedbackPolicy N nx nu) (hv : ∀ k, pol.feedforward k = 0) (k : Fin N) :
    (propagateMoments spec ens pol).mean k.succ (nilWordUpTo np (N - k.succ.val)) =
      (spec.dyn.aBar + spec.dyn.bBar * pol.gain k) *ᵥ
        (propagateMoments spec ens pol).mean k.castSucc (nilWordUpTo np (N - k.castSucc.val)) := by
  have hr : (propagateMoments spec ens pol).stage k.succ =
      stepStageMoments spec.dyn ens (pol.gain k) (pol.feedforward k) k
        ((propagateMoments spec ens pol).stage k.castSucc) :=
    propagateMoments_stage_succ spec ens pol k
  have hnil : castSuccWord k (nilWordUpTo np (N - k.succ.val)) =
      nilWordUpTo np (N - k.castSucc.val) := by ext1; simp
  rw [← MomentPyramid.stage_mean, hr, stepStageMoments_mean, meanStep_def, hv k]
  simp only [htA, htB, Matrix.zero_mul, add_zero, Matrix.zero_mulVec, Matrix.mulVec_zero,
    smul_zero, Finset.sum_const_zero, hnil, MomentPyramid.stage_mean]

private lemma propagateMoments_stageCov_succ_of_tilde_zero {Ω : Type*} [MeasurableSpace Ω]
    {N nx nu nw np : ℕ} (spec : CovarianceSteeringProblem N nx nu nw np 0 0)
    (ens : StochasticSteeringEnsemble Ω N nx nw np) [IsProbabilityMeasure ens.prob]
    (htA : ∀ j, spec.dyn.aTilde j = 0) (htB : ∀ j, spec.dyn.bTilde j = 0)
    (htD : ∀ j, spec.dyn.dTilde j = 0)
    (pol : AffineFeedbackPolicy N nx nu) (hv : ∀ k, pol.feedforward k = 0) (k : Fin N) :
    (propagateMoments spec ens pol).stateCov k.succ (nilWordUpTo np (N - k.succ.val))
        (nilWordUpTo np (N - k.succ.val)) =
      (spec.dyn.aBar + spec.dyn.bBar * pol.gain k) *
          (propagateMoments spec ens pol).stateCov k.castSucc
            (nilWordUpTo np (N - k.castSucc.val)) (nilWordUpTo np (N - k.castSucc.val)) *
          (spec.dyn.aBar + spec.dyn.bBar * pol.gain k)ᵀ +
        spec.dyn.dBar * spec.dyn.dBarᵀ := by
  have hr : (propagateMoments spec ens pol).stage k.succ =
      stepStageMoments spec.dyn ens (pol.gain k) (pol.feedforward k) k
        ((propagateMoments spec ens pol).stage k.castSucc) :=
    propagateMoments_stage_succ spec ens pol k
  have hnil : castSuccWord k (nilWordUpTo np (N - k.succ.val)) =
      nilWordUpTo np (N - k.castSucc.val) := by ext1; simp
  have hp0 : paramRawMoment ens [] = 1 := by
    simp [paramRawMoment_def, paramWordProd_nil]
  rw [← MomentPyramid.stage_stateCov, hr, stepStageMoments_stateCov, stateCovStep_def, hv k]
  simp only [htA, htB, htD, coe_nilWordUpTo, List.nil_append, hp0, one_smul,
    Matrix.zero_mul, Matrix.mul_zero, Matrix.transpose_zero, Matrix.zero_vecMulVec,
    Matrix.vecMulVec_zero, Matrix.mulVec_zero, Finset.sum_const_zero, add_zero, smul_zero, hnil,
    MomentPyramid.stage_stateCov]

private noncomputable def spacecraftScenario0Prob :
    CovarianceSteeringProblem 10 4 2 2 1 0 0 :=
  spacecraftProblem 1 (spacecraftNoiseScenarios 0).1 (spacecraftNoiseScenarios 0).2
    (by norm_num) (by norm_num [spacecraftNoiseScenarios])
    (by norm_num [spacecraftNoiseScenarios]) ⟨1, 1⟩

private noncomputable def spacecraftDeadbeatL : Matrix (Fin 2) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => -10 | 0, 2 => -25
    | 1, 1 => -10 | 1, 3 => -25
    | _, _ => 0

private noncomputable def spacecraftDeadbeatM : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => -1 | 0, 2 => -5
    | 1, 1 => -1 | 1, 3 => -5
    | 2, 0 => 1 / 5 | 2, 2 => 1
    | 3, 1 => 1 / 5 | 3, 3 => 1
    | _, _ => 0

private lemma spacecraftScenario0_M_eq :
    spacecraftScenario0Prob.dyn.aBar +
        spacecraftScenario0Prob.dyn.bBar * spacecraftDeadbeatL =
      spacecraftDeadbeatM := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [spacecraftScenario0Prob, spacecraftProblem, spacecraftDynamics, spacecraftDeadbeatL,
      spacecraftDeadbeatM, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

private lemma spacecraftDeadbeatM_sq : spacecraftDeadbeatM * spacecraftDeadbeatM = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [spacecraftDeadbeatM, Matrix.mul_apply, Fin.sum_univ_four]

private lemma spacecraftScenario0_aTilde_zero :
    ∀ j, spacecraftScenario0Prob.dyn.aTilde j = 0 := fun _ ↦ by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [spacecraftScenario0Prob, spacecraftProblem, spacecraftDynamics, spacecraftNoiseScenarios]

private lemma spacecraftScenario0_dBar_eq :
    spacecraftScenario0Prob.dyn.dBar = Matrix.of fun i j ↦
      match i.val, j.val with
      | 0, 0 => 6 / 25
      | 1, 1 => 6 / 25
      | _, _ => 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [spacecraftScenario0Prob, spacecraftProblem, spacecraftDynamics,
      spacecraftNoiseScenarios] <;> norm_num

private noncomputable def spacecraftScenario0MD : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => -(6 / 25)
    | 1, 1 => -(6 / 25)
    | 2, 0 => 6 / 125
    | 3, 1 => 6 / 125
    | _, _ => 0

private lemma spacecraftScenario0_MD_eq :
    spacecraftDeadbeatM * spacecraftScenario0Prob.dyn.dBar = spacecraftScenario0MD := by
  rw [spacecraftScenario0_dBar_eq]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [spacecraftDeadbeatM, spacecraftScenario0MD, Matrix.mul_apply, Fin.sum_univ_four] <;>
    norm_num

private noncomputable def spacecraftScenario0CovTarget : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 72 / 625
    | 1, 1 => 72 / 625
    | 0, 2 => -(36 / 3125) | 2, 0 => -(36 / 3125)
    | 1, 3 => -(36 / 3125) | 3, 1 => -(36 / 3125)
    | 2, 2 => 36 / 15625
    | 3, 3 => 36 / 15625
    | _, _ => 0

private lemma spacecraftScenario0_covTarget_eq :
    spacecraftDeadbeatM *
        (spacecraftScenario0Prob.dyn.dBar * spacecraftScenario0Prob.dyn.dBarᵀ) *
        spacecraftDeadbeatMᵀ +
      spacecraftScenario0Prob.dyn.dBar * spacecraftScenario0Prob.dyn.dBarᵀ =
    spacecraftScenario0CovTarget := by
  rw [show spacecraftDeadbeatM *
        (spacecraftScenario0Prob.dyn.dBar * spacecraftScenario0Prob.dyn.dBarᵀ) *
        spacecraftDeadbeatMᵀ =
      (spacecraftDeadbeatM * spacecraftScenario0Prob.dyn.dBar) *
        (spacecraftDeadbeatM * spacecraftScenario0Prob.dyn.dBar)ᵀ by
    simp only [Matrix.mul_assoc, Matrix.transpose_mul]]
  rw [spacecraftScenario0_MD_eq, spacecraftScenario0_dBar_eq]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [spacecraftScenario0MD, spacecraftScenario0CovTarget, Matrix.mul_apply,
      Function.swap, Fin.sum_univ_two] <;> norm_num

private lemma spacecraftScenario0_sigmaF_sub_posSemidef :
    (spacecraftScenario0Prob.sigmaF - spacecraftScenario0CovTarget).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [spacecraftScenario0Prob, spacecraftProblem, spacecraftScenario0CovTarget,
        Matrix.conjTranspose_apply, star_trivial]
  · simp [spacecraftScenario0Prob, spacecraftProblem, spacecraftScenario0CovTarget,
      Matrix.mulVec, dotProduct, Fin.sum_univ_four, star_trivial]
    norm_num
    nlinarith [sq_nonneg (x 0 + x 2), sq_nonneg (x 1 + x 3),
      sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]

private lemma spacecraft_mean_last_of_rec (P : MomentPyramid 10 4 1)
    (hstep : ∀ k : Fin 10,
      P.mean k.succ (nilWordUpTo 1 (10 - k.succ.val)) =
        spacecraftDeadbeatM *ᵥ P.mean k.castSucc (nilWordUpTo 1 (10 - k.castSucc.val))) :
    P.terminalMean = 0 := by
  have hstep_nat : ∀ (t : ℕ) (ht : t + 1 < 11),
      P.mean ⟨t + 1, ht⟩ (nilWordUpTo 1 (10 - (t + 1))) =
        spacecraftDeadbeatM *ᵥ P.mean ⟨t, by omega⟩ (nilWordUpTo 1 (10 - t)) :=
    fun t ht ↦ hstep ⟨t, by omega⟩
  have hge2 : ∀ t : ℕ, 2 ≤ t → ∀ (ht : t < 11),
      P.mean ⟨t, ht⟩ (nilWordUpTo 1 (10 - t)) = 0 := by
    intro t ht
    induction t with
    | zero => omega
    | succ k ih =>
      intro hk11
      by_cases hk2 : 2 ≤ k
      · rw [hstep_nat k hk11, ih hk2 (by omega), Matrix.mulVec_zero]
      · have hk1 : k = 1 := by omega
        subst hk1
        rw [hstep_nat 1 hk11]
        change spacecraftDeadbeatM *ᵥ
            P.mean ⟨0 + 1, by omega⟩ (nilWordUpTo 1 (10 - (0 + 1))) = 0
        rw [hstep_nat 0 (by omega), Matrix.mulVec_mulVec, spacecraftDeadbeatM_sq,
          Matrix.zero_mulVec]
  rw [MomentPyramid.terminalMean_def]
  exact hge2 10 (by omega) (by omega)

private lemma spacecraft_cov_last_of_rec (P : MomentPyramid 10 4 1)
    (hstep : ∀ k : Fin 10,
      P.stateCov k.succ (nilWordUpTo 1 (10 - k.succ.val)) (nilWordUpTo 1 (10 - k.succ.val)) =
        spacecraftDeadbeatM *
            P.stateCov k.castSucc (nilWordUpTo 1 (10 - k.castSucc.val))
              (nilWordUpTo 1 (10 - k.castSucc.val)) *
            spacecraftDeadbeatMᵀ +
          spacecraftScenario0Prob.dyn.dBar * spacecraftScenario0Prob.dyn.dBarᵀ) :
    P.terminalCov = spacecraftScenario0CovTarget := by
  have hstep_nat : ∀ (t : ℕ) (ht : t + 1 < 11),
      P.stateCov ⟨t + 1, ht⟩ (nilWordUpTo 1 (10 - (t + 1))) (nilWordUpTo 1 (10 - (t + 1))) =
        spacecraftDeadbeatM *
            P.stateCov ⟨t, by omega⟩ (nilWordUpTo 1 (10 - t)) (nilWordUpTo 1 (10 - t)) *
            spacecraftDeadbeatMᵀ +
          spacecraftScenario0Prob.dyn.dBar * spacecraftScenario0Prob.dyn.dBarᵀ :=
    fun t ht ↦ hstep ⟨t, by omega⟩
  let covTarget : Matrix (Fin 4) (Fin 4) ℝ :=
    spacecraftDeadbeatM *
        (spacecraftScenario0Prob.dyn.dBar * spacecraftScenario0Prob.dyn.dBarᵀ) *
        spacecraftDeadbeatMᵀ +
      spacecraftScenario0Prob.dyn.dBar * spacecraftScenario0Prob.dyn.dBarᵀ
  have hge2 : ∀ t : ℕ, 2 ≤ t → ∀ (ht : t < 11),
      P.stateCov ⟨t, ht⟩ (nilWordUpTo 1 (10 - t)) (nilWordUpTo 1 (10 - t)) = covTarget := by
    intro t ht
    induction t with
    | zero => omega
    | succ k ih =>
      intro hk11
      by_cases hk2 : 2 ≤ k
      · rw [hstep_nat k hk11, ih hk2 (by omega)]
        have hMT : spacecraftDeadbeatMᵀ * spacecraftDeadbeatMᵀ = 0 := by
          rw [← Matrix.transpose_mul, spacecraftDeadbeatM_sq, Matrix.transpose_zero]
        dsimp only [covTarget]
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
        rw [hMT, Matrix.mul_zero, Matrix.mul_zero, Matrix.mul_zero, Matrix.mul_zero, zero_add]
      · have hk1 : k = 1 := by omega
        subst hk1
        rw [hstep_nat 1 hk11]
        change spacecraftDeadbeatM *
              P.stateCov ⟨0 + 1, by omega⟩ (nilWordUpTo 1 (10 - (0 + 1)))
                (nilWordUpTo 1 (10 - (0 + 1))) *
              spacecraftDeadbeatMᵀ +
            spacecraftScenario0Prob.dyn.dBar * spacecraftScenario0Prob.dyn.dBarᵀ = covTarget
        rw [hstep_nat 0 (by omega)]
        simp only [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc]
        rw [spacecraftDeadbeatM_sq]
        simp only [Matrix.zero_mul, zero_add, Matrix.mul_assoc]
        dsimp only [covTarget]; simp only [Matrix.mul_assoc]
  rw [MomentPyramid.terminalCov_def]
  exact (hge2 10 (by omega) (by omega)).trans spacecraftScenario0_covTarget_eq

/-- Concrete closed-loop relaxed stochastic feasibility witness on scenario 0 of the planar
holonomic spacecraft problem (`spacecraftNoiseScenarios 0 = (0, 1.2)`, mass $m = 1$): exhibits an
explicit well-posed probability ensemble and stabilizing affine deadbeat controller achieving
$\mathbb{E}[x_N] = \mu_F$ and $\mathrm{Cov}(x_N) \preceq \Sigma_F$. -/
theorem spacecraft_scenario0_relaxed_feasible :
    let prob := spacecraftProblem 1 (spacecraftNoiseScenarios 0).1 (spacecraftNoiseScenarios 0).2
      (by norm_num) (by norm_num [spacecraftNoiseScenarios])
      (by norm_num [spacecraftNoiseScenarios]) ⟨1, 1⟩
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (ens : StochasticSteeringEnsemble Ω 10 4 2 1)
      (pol : AffineFeedbackPolicy 10 4 2),
      IsWellPosedEnsemble ens prob.mu0 prob.sigma0 ∧
      IsDeterministicFeasibleRelaxed prob ens pol ∧
      ProbabilityTheory.vecMean ens.prob
        (openLoopState prob.dyn ens (closedLoopControl prob.dyn ens pol) (Fin.last 10)) =
        prob.muF ∧
      ProbabilityTheory.vecCov ens.prob
        (openLoopState prob.dyn ens (closedLoopControl prob.dyn ens pol) (Fin.last 10)) ≤
        prob.sigmaF := by
  dsimp only
  change ∃ (Ω : Type) (_ : MeasurableSpace Ω) (ens : StochasticSteeringEnsemble Ω 10 4 2 1)
      (pol : AffineFeedbackPolicy 10 4 2),
      IsWellPosedEnsemble ens spacecraftScenario0Prob.mu0 spacecraftScenario0Prob.sigma0 ∧
      IsDeterministicFeasibleRelaxed spacecraftScenario0Prob ens pol ∧
      ProbabilityTheory.vecMean ens.prob
        (openLoopState spacecraftScenario0Prob.dyn ens
          (closedLoopControl spacecraftScenario0Prob.dyn ens pol) (Fin.last 10)) =
        spacecraftScenario0Prob.muF ∧
      ProbabilityTheory.vecCov ens.prob
        (openLoopState spacecraftScenario0Prob.dyn ens
          (closedLoopControl spacecraftScenario0Prob.dyn ens pol) (Fin.last 10)) ≤
        spacecraftScenario0Prob.sigmaF
  let pol : AffineFeedbackPolicy 10 4 2 := ⟨fun _ ↦ spacecraftDeadbeatL, fun _ ↦ 0⟩
  have htB : ∀ j, spacecraftScenario0Prob.dyn.bTilde j = 0 := fun _ ↦ rfl
  have htD : ∀ j, spacecraftScenario0Prob.dyn.dTilde j = 0 := fun _ ↦ rfl
  have hmuF : spacecraftScenario0Prob.muF = 0 := rfl
  have htm : (propagateMoments spacecraftScenario0Prob spacecraftEns pol).terminalMean =
      spacecraftScenario0Prob.muF := by
    rw [hmuF]
    refine spacecraft_mean_last_of_rec _ fun k ↦ ?_
    have h0 := propagateMoments_stageMean_succ_of_tilde_zero spacecraftScenario0Prob spacecraftEns
      spacecraftScenario0_aTilde_zero htB pol (fun _ ↦ rfl) k
    have hpol : pol.gain k = spacecraftDeadbeatL := rfl
    rw [hpol, spacecraftScenario0_M_eq] at h0
    exact h0
  have htc : (propagateMoments spacecraftScenario0Prob spacecraftEns pol).terminalCov ≤
      spacecraftScenario0Prob.sigmaF := by
    rw [Matrix.le_iff]
    have hcov_eq : (propagateMoments spacecraftScenario0Prob spacecraftEns pol).terminalCov =
        spacecraftScenario0CovTarget := by
      refine spacecraft_cov_last_of_rec _ fun k ↦ ?_
      have h0 := propagateMoments_stageCov_succ_of_tilde_zero spacecraftScenario0Prob spacecraftEns
        spacecraftScenario0_aTilde_zero htB htD pol (fun _ ↦ rfl) k
      have hpol : pol.gain k = spacecraftDeadbeatL := rfl
      rw [hpol, spacecraftScenario0_M_eq] at h0
      exact h0
    rw [hcov_eq]
    exact spacecraftScenario0_sigmaF_sub_posSemidef
  have hdet : IsDeterministicFeasibleRelaxed spacecraftScenario0Prob spacecraftEns pol := by
    rw [isDeterministicFeasibleRelaxed_def]
    exact ⟨fun ix ↦ Fin.elim0 ix, fun iu ↦ Fin.elim0 iu, htm, htc⟩
  have hreg := isRegular_spacecraftProblem 1 (spacecraftNoiseScenarios 0).1
    (spacecraftNoiseScenarios 0).2 (by norm_num) (by norm_num [spacecraftNoiseScenarios])
    (by norm_num [spacecraftNoiseScenarios])
  have hrel := stochasticFeasibleRelaxed_of_deterministicFeasibleRelaxed spacecraftScenario0Prob
    hreg spacecraftEns_isWellPosed hdet
  exact ⟨SpacecraftSample, inferInstance, spacecraftEns, pol, spacecraftEns_isWellPosed,
    hdet, hrel.2.2.1, hrel.2.2.2⟩

end SpacecraftRelaxedWitness

/-! ### 2. Section 4.2: Kinematic Bicycle Vehicle Control Model (Eqs. 24–26) -/

/-- Discrete-time affine parametric dynamics for a linearized path-following kinematic bicycle
vehicle model with positive axle distances $d_f, d_r > 0$, state
$[\varphi, e_\psi, e_y]^\top \in \mathbb{R}^3$, steering-rate control
$\dot{\varphi}_k \in \mathbb{R}^1$, uncertain longitudinal speed perturbation
$p_1 = \tilde{\nu}_x$, and constant reference-heading drift
$[0, -\bar{\dot{\psi}}_{\mathrm{ref}} \Delta t, 0]^\top$. -/
noncomputable def bicycleDynamics (νxBar df dr Δt θx ψRefDot : ℝ)
    (_hdf : 0 < df) (_hdr : 0 < dr) :
    AffineParametricDynamics 3 1 0 1 where
  aBar := Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 1
    | 1, 0 => (νxBar / (df + dr)) * Δt | 1, 1 => 1
    | 2, 0 => (dr / (df + dr)) * νxBar * Δt | 2, 1 => νxBar * Δt | 2, 2 => 1
    | _, _ => 0
  bBar := Matrix.of fun i _ ↦
    match i.val with
    | 0 => Δt
    | 1 => (dr / (df + dr)) * Δt
    | _ => 0
  dBar := 0
  aTilde _ := Matrix.of fun i j ↦
    match i.val, j.val with
    | 1, 0 => θx * (Δt / (df + dr))
    | 2, 0 => θx * ((dr / (df + dr)) * Δt)
    | 2, 1 => θx * Δt
    | _, _ => 0
  bTilde _ := 0
  dTilde _ := 0
  dConst := ![0, -(ψRefDot * Δt), 0]

/-- Homogeneous state augmentation `[x, 1]` embeds `bicycleDynamics` step-for-step into
`LinearParametricDynamics 4 1 0 1`. -/
theorem bicycleDynamics_augmented_openLoopStep
    (νxBar df dr Δt θx ψRefDot : ℝ) (hdf : 0 < df) (hdr : 0 < dr)
    (p : Fin 1 → ℝ) (x : Fin 3 → ℝ) (u : Fin 1 → ℝ) (w : Fin 0 → ℝ) :
    (bicycleDynamics νxBar df dr Δt θx ψRefDot hdf hdr).toAugmentedLinear.openLoopStep
        p (Fin.snoc x (1 : ℝ)) u w =
      Fin.snoc ((bicycleDynamics νxBar df dr Δt θx ψRefDot hdf hdr).openLoopStep p x u w)
        (1 : ℝ) :=
  AffineParametricDynamics.toAugmentedLinear_openLoopStep _ p x u w

/-- Physical 3D target terminal covariance $\Sigma_F = \mathrm{diag}(1.0, 0.002, 0.01) \succ 0$
for the Section 4.2 kinematic bicycle steering problem. -/
noncomputable def bicycleTerminalCov : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![1, 1 / 500, 1 / 100]

/-- The physical 3D terminal covariance `bicycleTerminalCov` is strictly positive definite. -/
theorem bicycleTerminalCov_posDef : bicycleTerminalCov.PosDef := by
  refine Matrix.PosDef.diagonal fun i ↦ ?_
  fin_cases i <;> norm_num

/-- Homogeneous state-augmented linear kinematic bicycle covariance steering problem over
$\mathbb{R}^4$ (embedding the constant reference-heading drift
$\bar{d} = [0, -\bar{\dot{\psi}}_{\mathrm{ref}} \Delta t, 0]^\top$ of `bicycleDynamics` via
`AffineParametricDynamics.toAugmentedLinear`) with $\bar{\nu}_x = 15$, $d_f = d_r = 1.5$,
$\Delta t = 0.1$, $\theta_x = 1.5$, $\bar{\dot{\psi}}_{\mathrm{ref}} = 1$, augmented initial moments
$\mu_0 = [0, 0, 1, 1]^\top$ and $\Sigma_0 = \mathrm{diag}(0.001, 0.001, 0.1, 0)$, and augmented
terminal target $\mu_F = [0.3, 0, 0, 1]^\top$ and
$\Sigma_F = \mathrm{diag}(1.0, 0.002, 0.01, 0)$. -/
noncomputable def bicycleProblem (N : ℕ) (cost : QuadraticStageCost 4 1) :
    CovarianceSteeringProblem N 4 1 0 1 0 0 where
  dyn := (bicycleDynamics 15 (3 / 2) (3 / 2) (1 / 10) (3 / 2) 1
    (by norm_num) (by norm_num)).toAugmentedLinear
  mu0 := Fin.snoc ![0, 0, 1] 1
  sigma0 := Matrix.diagonal ![1 / 1000, 1 / 1000, 1 / 10, 0]
  muF := Fin.snoc ![3 / 10, 0, 0] 1
  sigmaF := Matrix.diagonal ![1, 1 / 500, 1 / 100, 0]
  cost := cost
  chance :=
    { alphaX := Fin.elim0
      betaX := Fin.elim0
      deltaX := Fin.elim0
      alphaU := Fin.elim0
      betaU := Fin.elim0
      deltaU := Fin.elim0 }

/-- The augmented initial covariance of `bicycleProblem` is positive semidefinite. -/
theorem bicycleProblem_sigma0_posSemidef (N : ℕ) (cost : QuadraticStageCost 4 1) :
    (bicycleProblem N cost).sigma0.PosSemidef := by
  rw [show (bicycleProblem N cost).sigma0 =
      Matrix.diagonal ![1 / 1000, 1 / 1000, 1 / 10, 0] from rfl]
  refine Matrix.PosSemidef.diagonal fun i ↦ ?_
  fin_cases i <;> norm_num

/-- The augmented terminal covariance of `bicycleProblem` is positive semidefinite and restricts on
the physical 3D coordinates to `bicycleTerminalCov ≻ 0`. -/
theorem bicycleProblem_sigmaF_posSemidef (N : ℕ) (cost : QuadraticStageCost 4 1) :
    (bicycleProblem N cost).sigmaF.PosSemidef := by
  rw [show (bicycleProblem N cost).sigmaF = Matrix.diagonal ![1, 1 / 500, 1 / 100, 0] from rfl]
  refine Matrix.PosSemidef.diagonal fun i ↦ ?_
  fin_cases i <;> norm_num

/-- On the physical 3D state coordinates (`Fin 3`), `(bicycleProblem N cost).sigmaF` equals
`bicycleTerminalCov`. -/
theorem bicycleProblem_sigmaF_castSucc (N : ℕ) (cost : QuadraticStageCost 4 1) (i j : Fin 3) :
    (bicycleProblem N cost).sigmaF i.castSucc j.castSucc = bicycleTerminalCov i j := by
  rw [show (bicycleProblem N cost).sigmaF = Matrix.diagonal ![1, 1 / 500, 1 / 100, 0] from rfl]
  fin_cases i <;> fin_cases j <;> simp [bicycleTerminalCov]

/-- Identity cost weights on `bicycleProblem N ⟨1, 1⟩` satisfy $Q \succeq 0$ and $R \succ 0$. -/
theorem bicycleProblem_cost_regular (N : ℕ) :
    (bicycleProblem N ⟨1, 1⟩).cost.stateWeight.PosSemidef ∧
      (bicycleProblem N ⟨1, 1⟩).cost.controlWeight.PosDef :=
  ⟨Matrix.PosSemidef.one, Matrix.PosDef.one⟩

/-- When the homogeneous fourth coordinate starts identically at `1`, `closedLoopState` of
`bicycleProblem` preserves the homogeneous coordinate `1` at every stage while matching the 3D
affine kinematic bicycle step including its nonzero drift `dConst`. -/
theorem bicycleProblem_closedLoopState_last {Ω : Type*} [MeasurableSpace Ω] (N : ℕ)
    (cost : QuadraticStageCost 4 1) (ens : StochasticSteeringEnsemble Ω N 4 0 1)
    (hx0 : ∀ ω, ens.x0 ω (Fin.last 3) = 1) (pol : AffineFeedbackPolicy N 4 1)
    (t : Fin (N + 1)) (ω : Ω) :
    closedLoopState (bicycleProblem N cost).dyn ens pol t ω (Fin.last 3) = 1 := by
  refine Fin.induction (by rw [closedLoopState_zero]; exact hx0 ω) (fun k ih ↦ ?_) t
  rw [closedLoopState_succ]
  have hsnoc : closedLoopState (bicycleProblem N cost).dyn ens pol k.castSucc ω =
      Fin.snoc (Fin.init (closedLoopState (bicycleProblem N cost).dyn ens pol k.castSucc ω))
        (1 : ℝ) := by
    rw [← ih]; exact (Fin.snoc_init_self _).symm
  rw [hsnoc]
  dsimp only [bicycleProblem]
  rw [bicycleDynamics_augmented_openLoopStep, Fin.snoc_last]

/-- For any deterministic-feasible policy of the 4D augmented `bicycleProblem` on a well-posed
ensemble, the closed-loop controller satisfies `IsStochasticFeasible`. -/
theorem bicycleProblem_stochasticFeasible_of_deterministicFeasible {Ω : Type*} [MeasurableSpace Ω]
    (N : ℕ) (cost : QuadraticStageCost 4 1) {ens : StochasticSteeringEnsemble Ω N 4 0 1}
    (hens : IsWellPosedEnsemble ens (bicycleProblem N cost).mu0 (bicycleProblem N cost).sigma0)
    {pol : AffineFeedbackPolicy N 4 1}
    (hdet : IsDeterministicFeasible (bicycleProblem N cost) ens pol) :
    IsStochasticFeasible (bicycleProblem N cost) ens
      (closedLoopControl (bicycleProblem N cost).dyn ens pol) := by
  rw [isDeterministicFeasible_def] at hdet
  rw [isStochasticFeasible_def, openLoopState_closedLoopControl]
  refine ⟨fun ix ↦ Fin.elim0 ix, fun iu ↦ Fin.elim0 iu, ?_, ?_⟩
  · rw [← terminalMean_eq_vecMean _ hens pol, hdet.2.2.1]
  · rw [← terminalCov_eq_vecCov _ hens pol, hdet.2.2.2]

end Papers.arxiv_2303_10293
