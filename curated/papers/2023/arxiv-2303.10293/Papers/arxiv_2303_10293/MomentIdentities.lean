module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Knaup, Panagiotis Tsiotras,
   "Covariance Steering for Systems Subject to Unknown Parameters", arXiv:2303.10293 (v1),
   https://arxiv.org/abs/2303.10293. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2303_10293.Filtration

import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Initial and Single-Step State-Parameter Moment Recurrences

Proves the exact initial state-parameter moment identities (Equations 4c–4e) and the single-step
closed-loop mean, state-parameter cross-covariance, and state-product covariance recurrences
(Equations 13–15 and Appendices A–B).

## Main declarations

- `Papers.arxiv_2303_10293.vecMean_closedLoopState_zero_mul_paramWordProd`,
  `Papers.arxiv_2303_10293.cov_closedLoopState_zero_mul_paramWordProd`,
  `Papers.arxiv_2303_10293.cov_closedLoopState_zero_paramWordProd`: initial state-parameter
  moment identities at $t = 0$.
- `Papers.arxiv_2303_10293.vecMean_closedLoopState_succ_mul_paramWordProd`,
  `Papers.arxiv_2303_10293.cov_closedLoopState_succ_paramWordProd`,
  `Papers.arxiv_2303_10293.cov_closedLoopState_succ_mul_paramWordProd`: exact single-step
  recurrences matching `meanStep`, `paramCovStep`, and `stateCovStep`.

## Source correspondence

Formalizes `single_column.tex` (`arXiv:2303.10293v1`):
- Equations (4c)–(4e): initial state-parameter moment identities at $t = 0$.
- Equations (13)–(15) and
  Appendices A–B: single-step moment recurrences.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix ProbabilityTheory

namespace Papers.arxiv_2303_10293

/-! ### 1. Initial State-Parameter Moment Identities (Equations 4c–4e) -/

private lemma integral_x0_mul_paramWordProd {Ω : Type*} [MeasurableSpace Ω] {N nx nw np : ℕ}
    {ens : StochasticSteeringEnsemble Ω N nx nw np} {mu0 : Fin nx → ℝ}
    {sigma0 : Matrix (Fin nx) (Fin nx) ℝ}
    (hens : IsWellPosedEnsemble ens mu0 sigma0) (α : List (Fin np)) (i : Fin nx) :
    ∫ ω, ens.x0 ω i * paramWordProd ens.p α ω ∂ens.prob = mu0 i * paramRawMoment ens α := by
  have hprob : IsProbabilityMeasure ens.prob := hens.isProbabilityMeasure
  have hind : (fun ω ↦ ens.x0 ω i) ⟂ᵢ[ens.prob] paramWordProd ens.p α :=
    (indepFun_x0_paramWordProd hens α).comp (measurable_pi_apply i) measurable_id
  have hx_meas : AEStronglyMeasurable (fun ω ↦ ens.x0 ω i) ens.prob :=
    ((measurable_pi_apply i).comp hens.measurable_x0).aestronglyMeasurable
  rw [hind.integral_fun_mul_eq_mul_integral hx_meas
      (memLp_paramWordProd hens α 2).aestronglyMeasurable, paramRawMoment_def]
  congr 1; simpa [vecMean_apply] using congr_fun hens.vecMean_x0 i

/-- Initial state-parameter cross-moment identity:
$\mathbb{E}[P_\alpha x_0] = \mu_0 \mathbb{E}[P_\alpha]$. -/
theorem vecMean_closedLoopState_zero_mul_paramWordProd {Ω : Type*} [MeasurableSpace Ω]
    {N nx nu nw np : ℕ} (dyn : LinearParametricDynamics nx nu nw np)
    {ens : StochasticSteeringEnsemble Ω N nx nw np} {mu0 : Fin nx → ℝ}
    {sigma0 : Matrix (Fin nx) (Fin nx) ℝ} (hens : IsWellPosedEnsemble ens mu0 sigma0)
    (pol : AffineFeedbackPolicy N nx nu) (α : List (Fin np)) :
    vecMean ens.prob (fun ω ↦ paramWordProd ens.p α ω • closedLoopState dyn ens pol 0 ω) =
      initStateParamMean ens mu0 α := by
  ext i; rw [vecMean_apply, closedLoopState_zero dyn ens pol, initStateParamMean_def]
  simp only [Pi.smul_apply, smul_eq_mul]; simp_rw [mul_comm (paramWordProd ens.p α _) (ens.x0 _ i)]
  rw [integral_x0_mul_paramWordProd hens α i, mul_comm]

/-- Initial state-parameter product covariance identity:
$\mathrm{Cov}(x_0 P_\alpha, x_0 P_\beta) = (\Sigma_0 + \mu_0 \mu_0^\top)\mathbb{E}[P_\alpha P_\beta]
- \mu_0 \mu_0^\top \mathbb{E}[P_\alpha]\mathbb{E}[P_\beta]$. -/
theorem cov_closedLoopState_zero_mul_paramWordProd {Ω : Type*} [MeasurableSpace Ω]
    {N nx nu nw np : ℕ} (dyn : LinearParametricDynamics nx nu nw np)
    {ens : StochasticSteeringEnsemble Ω N nx nw np} {mu0 : Fin nx → ℝ}
    {sigma0 : Matrix (Fin nx) (Fin nx) ℝ} (hens : IsWellPosedEnsemble ens mu0 sigma0)
    (pol : AffineFeedbackPolicy N nx nu) (α β : List (Fin np)) (i j : Fin nx) :
    cov[fun ω ↦ closedLoopState dyn ens pol 0 ω i * paramWordProd ens.p α ω,
        fun ω ↦ closedLoopState dyn ens pol 0 ω j * paramWordProd ens.p β ω; ens.prob] =
      initStateParamCov ens mu0 sigma0 α β i j := by
  have hprob : IsProbabilityMeasure ens.prob := hens.isProbabilityMeasure
  rw [covariance_eq_sub (closedLoopState_memLp dyn hens pol 0 α i)
    (closedLoopState_memLp dyn hens pol 0 β j)]
  simp only [closedLoopState_zero, Pi.mul_apply]
  have hprod_eq : (fun ω ↦ (ens.x0 ω i * paramWordProd ens.p α ω) *
      (ens.x0 ω j * paramWordProd ens.p β ω)) =
      fun ω ↦ (ens.x0 ω i * ens.x0 ω j) * paramWordProd ens.p (α ++ β) ω := by
    ext ω; rw [paramWordProd_append]; ring
  have hind : (fun ω ↦ ens.x0 ω i * ens.x0 ω j) ⟂ᵢ[ens.prob] paramWordProd ens.p (α ++ β) :=
    (indepFun_x0_paramWordProd hens (α ++ β)).comp
      ((measurable_pi_apply i).mul (measurable_pi_apply j)) measurable_id
  have hxij_meas : AEStronglyMeasurable (fun ω ↦ ens.x0 ω i * ens.x0 ω j) ens.prob :=
    (((measurable_pi_apply i).comp hens.measurable_x0).mul
      ((measurable_pi_apply j).comp hens.measurable_x0)).aestronglyMeasurable
  have hx0_cov : ∫ ω, ens.x0 ω i * ens.x0 ω j ∂ens.prob = sigma0 i j + mu0 i * mu0 j := by
    have hcov := congr_fun (congr_fun hens.vecCov_x0 i) j
    rw [vecCov_apply, covariance_eq_sub (hens.memLp_x0 i) (hens.memLp_x0 j)] at hcov
    simp only [Pi.mul_apply] at hcov
    have hi : ∫ ω, ens.x0 ω i ∂ens.prob = mu0 i := by
      simpa [vecMean_apply] using congr_fun hens.vecMean_x0 i
    have hj : ∫ ω, ens.x0 ω j ∂ens.prob = mu0 j := by
      simpa [vecMean_apply] using congr_fun hens.vecMean_x0 j
    rw [hi, hj] at hcov; linarith
  rw [hprod_eq, hind.integral_fun_mul_eq_mul_integral hxij_meas
      (memLp_paramWordProd hens (α ++ β) 2).aestronglyMeasurable,
    hx0_cov, ← paramRawMoment_def, integral_x0_mul_paramWordProd hens α i,
    integral_x0_mul_paramWordProd hens β j, initStateParamCov_def, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.smul_apply, secondMomentMatrix_apply, Matrix.vecMulVec_apply,
    smul_eq_mul, smul_eq_mul]
  ring

/-- Initial state-parameter cross-covariance identity:
$\mathrm{Cov}(x_0 P_\alpha, P_\beta) =
\mu_0 \left(\mathbb{E}[P_\alpha P_\beta] - \mathbb{E}[P_\alpha]\mathbb{E}[P_\beta]\right)$. -/
theorem cov_closedLoopState_zero_paramWordProd {Ω : Type*} [MeasurableSpace Ω]
    {N nx nu nw np : ℕ} (dyn : LinearParametricDynamics nx nu nw np)
    {ens : StochasticSteeringEnsemble Ω N nx nw np} {mu0 : Fin nx → ℝ}
    {sigma0 : Matrix (Fin nx) (Fin nx) ℝ} (hens : IsWellPosedEnsemble ens mu0 sigma0)
    (pol : AffineFeedbackPolicy N nx nu) (α β : List (Fin np)) (i : Fin nx) :
    cov[fun ω ↦ closedLoopState dyn ens pol 0 ω i * paramWordProd ens.p α ω,
        paramWordProd ens.p β; ens.prob] = initStateParamCrossCov ens mu0 α β i := by
  have hprob : IsProbabilityMeasure ens.prob := hens.isProbabilityMeasure
  rw [covariance_eq_sub (closedLoopState_memLp dyn hens pol 0 α i) (memLp_paramWordProd hens β 2)]
  simp only [closedLoopState_zero, Pi.mul_apply]
  have hprod_eq : (fun ω ↦ (ens.x0 ω i * paramWordProd ens.p α ω) * paramWordProd ens.p β ω) =
      fun ω ↦ ens.x0 ω i * paramWordProd ens.p (α ++ β) ω := by
    ext ω; rw [paramWordProd_append, mul_assoc]
  rw [hprod_eq, integral_x0_mul_paramWordProd hens (α ++ β) i,
    integral_x0_mul_paramWordProd hens α i, ← paramRawMoment_def,
    initStateParamCrossCov_def, Pi.smul_apply, smul_eq_mul]
  ring

/-! ### 2. Exact Single-Step Moment Recurrences (Equations 13–15, Appendices A–B) -/

section StepRecurrenceHelpers
variable {Ω : Type*} [MeasurableSpace Ω] {N nx nu nw np : ℕ}
  (dyn : LinearParametricDynamics nx nu nw np)
  {ens : StochasticSteeringEnsemble Ω N nx nw np} {mu0 : Fin nx → ℝ}
  {sigma0 : Matrix (Fin nx) (Fin nx) ℝ}

private lemma memLp_add' {P : Measure Ω} {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    MemLp (fun ω ↦ f ω + g ω) 2 P := hf.add hg
private lemma cov_add_left' {P : Measure Ω} [IsFiniteMeasure P] {f g h : Ω → ℝ}
    (hf : MemLp f 2 P) (hg : MemLp g 2 P) (hh : MemLp h 2 P) :
    cov[fun ω ↦ f ω + g ω, h; P] = cov[f, h; P] + cov[g, h; P] := covariance_add_left hf hg hh
private lemma cov_add_right' {P : Measure Ω} [IsFiniteMeasure P] {f g h : Ω → ℝ}
    (hf : MemLp f 2 P) (hg : MemLp g 2 P) (hh : MemLp h 2 P) :
    cov[f, fun ω ↦ g ω + h ω; P] = cov[f, g; P] + cov[f, h; P] := covariance_add_right hf hg hh

private def sigStateTerm (ens : StochasticSteeringEnsemble Ω N nx nw np)
    (pol : AffineFeedbackPolicy N nx nu) (k : Fin N) (α : List (Fin np)) (ω : Ω) : Fin nx → ℝ :=
  (dyn.aBar + dyn.bBar * pol.gain k) *ᵥ
      (paramWordProd ens.p α ω • closedLoopState dyn ens pol k.castSucc ω) +
    ∑ i' : Fin np, (dyn.aTilde i' + dyn.bTilde i' * pol.gain k) *ᵥ
      (paramWordProd ens.p (α ++ [i']) ω • closedLoopState dyn ens pol k.castSucc ω)

private def sigCtrlTerm (ens : StochasticSteeringEnsemble Ω N nx nw np)
    (pol : AffineFeedbackPolicy N nx nu) (k : Fin N) (α : List (Fin np)) (ω : Ω) : Fin nx → ℝ :=
  paramWordProd ens.p α ω • (dyn.bBar *ᵥ pol.feedforward k) +
    ∑ i' : Fin np, paramWordProd ens.p (α ++ [i']) ω • (dyn.bTilde i' *ᵥ pol.feedforward k)

private def closedLoopNoiseTerm (ens : StochasticSteeringEnsemble Ω N nx nw np)
    (k : Fin N) (α : List (Fin np)) (ω : Ω) : Fin nx → ℝ :=
  paramWordProd ens.p α ω • (dyn.dBar *ᵥ ens.w k ω) +
    ∑ i' : Fin np, paramWordProd ens.p (α ++ [i']) ω • (dyn.dTilde i' *ᵥ ens.w k ω)

private lemma closedLoopState_succ_mul_eq (ens : StochasticSteeringEnsemble Ω N nx nw np)
    (pol : AffineFeedbackPolicy N nx nu) (k : Fin N) (α : List (Fin np)) (ω : Ω) :
    paramWordProd ens.p α ω • closedLoopState dyn ens pol k.succ ω =
      sigStateTerm dyn ens pol k α ω + sigCtrlTerm dyn ens pol k α ω +
        closedLoopNoiseTerm dyn ens k α ω := by
  ext i; rw [Pi.add_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, closedLoopState_succ_eq]
  simp only [sigStateTerm, sigCtrlTerm, closedLoopNoiseTerm, Pi.add_apply, Pi.smul_apply,
    Finset.sum_apply, smul_eq_mul, Matrix.mulVec_smul, paramWordProd_concat]
  rw [mul_add, mul_add, mul_add, Finset.mul_sum]
  have hsum : (∑ x : Fin np, paramWordProd ens.p α ω * (ens.p x ω *
      (((dyn.aTilde x + dyn.bTilde x * pol.gain k) *ᵥ
          closedLoopState dyn ens pol k.castSucc ω) i + (dyn.bTilde x *ᵥ pol.feedforward k) i +
        (dyn.dTilde x *ᵥ ens.w k ω) i))) =
      ∑ x : Fin np, ((paramWordProd ens.p α ω * ens.p x ω) *
            ((dyn.aTilde x + dyn.bTilde x * pol.gain k) *ᵥ
              closedLoopState dyn ens pol k.castSucc ω) i +
          (paramWordProd ens.p α ω * ens.p x ω) * (dyn.bTilde x *ᵥ pol.feedforward k) i +
          (paramWordProd ens.p α ω * ens.p x ω) * (dyn.dTilde x *ᵥ ens.w k ω) i) :=
    Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum, Finset.sum_add_distrib, Finset.sum_add_distrib]; ring

private lemma measurable_sigState_add_sigCtrl (ens : StochasticSteeringEnsemble Ω N nx nw np)
    (pol : AffineFeedbackPolicy N nx nu) (k : Fin N) (α : List (Fin np)) (i : Fin nx) :
    Measurable[stageSigma ens k.val]
      (fun ω ↦ sigStateTerm dyn ens pol k α ω i + sigCtrlTerm dyn ens pol k α ω i) := by
  have hx : Measurable[stageSigma ens k.val] (closedLoopState dyn ens pol k.castSucc) := by
    simpa [Fin.val_castSucc] using measurable_closedLoopState_stageSigma dyn ens pol k.castSucc
  have hp := measurable_paramWordProd_stageSigma ens k.val
  have hscaled : ∀ γ, Measurable[stageSigma ens k.val]
      (fun ω ↦ paramWordProd ens.p γ ω • closedLoopState dyn ens pol k.castSucc ω) := by
    intro γ; rw [@measurable_pi_iff Ω (Fin nx) (fun _ ↦ ℝ) (stageSigma ens k.val) _]
    exact fun r ↦ (hp γ).mul ((measurable_pi_apply r).comp hx)
  have hmv : ∀ (A : Matrix (Fin nx) (Fin nx) ℝ) γ, Measurable[stageSigma ens k.val]
      (fun ω ↦ (A *ᵥ (paramWordProd ens.p γ ω •
        closedLoopState dyn ens pol k.castSucc ω)) i) := fun A γ ↦ by
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum Finset.univ fun r _ ↦
      measurable_const.mul ((measurable_pi_apply r).comp (hscaled γ))
  simp only [sigStateTerm, sigCtrlTerm, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  exact ((hmv _ α).add (Finset.measurable_sum Finset.univ fun j _ ↦ hmv _ (α ++ [j]))).add
    (((hp α).mul measurable_const).add
      (Finset.measurable_sum Finset.univ fun j _ ↦ (hp (α ++ [j])).mul measurable_const))

private lemma memLp_sigStateTerm (hens : IsWellPosedEnsemble ens mu0 sigma0)
    (pol : AffineFeedbackPolicy N nx nu) (k : Fin N) (α : List (Fin np)) (i : Fin nx) :
    MemLp (fun ω ↦ sigStateTerm dyn ens pol k α ω i) 2 ens.prob := by
  have hmv : ∀ (A : Matrix (Fin nx) (Fin nx) ℝ) γ, MemLp (fun ω ↦ (A *ᵥ
      (paramWordProd ens.p γ ω • closedLoopState dyn ens pol k.castSucc ω)) i) 2 ens.prob :=
    fun A γ ↦ by
      have hpt : (fun ω ↦ (A *ᵥ (paramWordProd ens.p γ ω •
          closedLoopState dyn ens pol k.castSucc ω)) i) =
          fun ω ↦ ∑ r : Fin nx, A i r * (closedLoopState dyn ens pol k.castSucc ω r *
            paramWordProd ens.p γ ω) := by
        ext ω; simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun r _ ↦ by ring
      rw [hpt]; exact memLp_finsetSum Finset.univ fun r _ ↦
        (closedLoopState_memLp dyn hens pol k.castSucc γ r).const_mul (A i r)
  simp only [sigStateTerm, Pi.add_apply, Finset.sum_apply]
  exact (hmv _ α).add (memLp_finsetSum Finset.univ fun j _ ↦ hmv _ (α ++ [j]))

private lemma memLp_sigCtrlTerm (hens : IsWellPosedEnsemble ens mu0 sigma0)
    (pol : AffineFeedbackPolicy N nx nu) (k : Fin N) (α : List (Fin np)) (i : Fin nx) :
    MemLp (fun ω ↦ sigCtrlTerm dyn ens pol k α ω i) 2 ens.prob := by
  simp only [sigCtrlTerm, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  exact ((memLp_paramWordProd hens α 2).mul_const _).add
    (memLp_finsetSum Finset.univ fun j _ ↦ (memLp_paramWordProd hens (α ++ [j]) 2).mul_const _)

private lemma memLp_closedLoopNoiseTerm (hens : IsWellPosedEnsemble ens mu0 sigma0)
    (k : Fin N) (α : List (Fin np)) (i : Fin nx) :
    MemLp (fun ω ↦ closedLoopNoiseTerm dyn ens k α ω i) 2 ens.prob := by
  simp only [closedLoopNoiseTerm, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  have hterm : ∀ (D : Matrix (Fin nx) (Fin nw) ℝ) γ,
      MemLp (fun ω ↦ paramWordProd ens.p γ ω * (D *ᵥ ens.w k ω) i) 2 ens.prob := fun D γ ↦ by
    simpa [mul_comm] using memLp_w_mulVec_mul_paramWordProd hens k D γ i
  exact (hterm dyn.dBar α).add (memLp_finsetSum Finset.univ fun j _ ↦ hterm (dyn.dTilde j) _)

private lemma integral_paramWordProd_mul_w_mulVec (hens : IsWellPosedEnsemble ens mu0 sigma0)
    (k : Fin N) (D : Matrix (Fin nx) (Fin nw) ℝ) {Z : Ω → ℝ}
    (hZ : Measurable[stageSigma ens k.val] Z) (hZ_int : Integrable Z ens.prob) (i : Fin nx) :
    ∫ ω, Z ω * (D *ᵥ ens.w k ω) i ∂ens.prob = 0 := by
  have hprob : IsProbabilityMeasure ens.prob := hens.isProbabilityMeasure
  have hint : ∀ s : Fin nw, Integrable (fun ω ↦ D i s * (ens.w k ω s * Z ω)) ens.prob := fun s ↦
    ((indepFun_w_coord_of_measurable_stageSigma hens k s hZ).integrable_mul
      ((hens.memLp_w k s).integrable one_le_two) hZ_int).const_mul (D i s)
  have hpt : (fun ω ↦ Z ω * (D *ᵥ ens.w k ω) i) =
      fun ω ↦ ∑ s : Fin nw, D i s * (ens.w k ω s * Z ω) := by
    ext ω; simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ ↦ by ring
  rw [hpt, integral_finsetSum Finset.univ fun s _ ↦ hint s]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  rw [integral_const_mul, integral_w_coord_mul_of_measurable_stageSigma hens k s hZ hZ_int,
    mul_zero]

private lemma integral_closedLoopNoiseTerm (hens : IsWellPosedEnsemble ens mu0 sigma0)
    (k : Fin N) (α : List (Fin np)) (i : Fin nx) :
    ∫ ω, closedLoopNoiseTerm dyn ens k α ω i ∂ens.prob = 0 := by
  have hprob : IsProbabilityMeasure ens.prob := hens.isProbabilityMeasure
  have hterm : ∀ (D : Matrix (Fin nx) (Fin nw) ℝ) γ,
      Integrable (fun ω ↦ paramWordProd ens.p γ ω * (D *ᵥ ens.w k ω) i) ens.prob := fun D γ ↦ by
    simpa [mul_comm] using (memLp_w_mulVec_mul_paramWordProd hens k D γ i).integrable one_le_two
  simp only [closedLoopNoiseTerm, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  rw [integral_add (hterm dyn.dBar α) (integrable_finsetSum Finset.univ fun j _ ↦
      hterm (dyn.dTilde j) (α ++ [j])),
    integral_finsetSum Finset.univ fun j _ ↦ hterm (dyn.dTilde j) (α ++ [j]),
    integral_paramWordProd_mul_w_mulVec hens k dyn.dBar
      (measurable_paramWordProd_stageSigma ens k.val α) (integrable_paramWordProd hens α) i,
    zero_add]
  exact Finset.sum_eq_zero fun j _ ↦ integral_paramWordProd_mul_w_mulVec hens k (dyn.dTilde j)
    (measurable_paramWordProd_stageSigma ens k.val (α ++ [j]))
    (integrable_paramWordProd hens (α ++ [j])) i

end StepRecurrenceHelpers

/-- Single-step closed-loop state-parameter mean propagation identity matching `meanStep`. -/
theorem vecMean_closedLoopState_succ_mul_paramWordProd {Ω : Type*} [MeasurableSpace Ω]
    {N nx nu nw np : ℕ} (dyn : LinearParametricDynamics nx nu nw np)
    {ens : StochasticSteeringEnsemble Ω N nx nw np} {mu0 : Fin nx → ℝ}
    {sigma0 : Matrix (Fin nx) (Fin nx) ℝ} (hens : IsWellPosedEnsemble ens mu0 sigma0)
    (pol : AffineFeedbackPolicy N nx nu) (k : Fin N) (α : List (Fin np)) : vecMean ens.prob
        (fun ω ↦ paramWordProd ens.p α ω • closedLoopState dyn ens pol k.succ ω) =
      meanStep dyn (pol.gain k) (pol.feedforward k) (vecMean ens.prob
          (fun ω ↦ paramWordProd ens.p α ω • closedLoopState dyn ens pol k.castSucc ω))
        (fun j' ↦ vecMean ens.prob (fun ω ↦ paramWordProd ens.p (α ++ [j']) ω •
            closedLoopState dyn ens pol k.castSucc ω))
        (paramRawMoment ens α) (fun j' ↦ paramRawMoment ens (α ++ [j'])) := by
  have hprob : IsProbabilityMeasure ens.prob := hens.isProbabilityMeasure
  ext i; rw [vecMean_apply]; simp_rw [closedLoopState_succ_mul_eq, Pi.add_apply]
  have hS := (memLp_sigStateTerm dyn hens pol k α i).integrable one_le_two
  have hC := (memLp_sigCtrlTerm dyn hens pol k α i).integrable one_le_two
  have hN := (memLp_closedLoopNoiseTerm dyn hens k α i).integrable one_le_two
  have hSC : Integrable (fun ω ↦
      sigStateTerm dyn ens pol k α ω i + sigCtrlTerm dyn ens pol k α ω i) ens.prob := hS.add hC
  rw [integral_add hSC hN, integral_add hS hC, integral_closedLoopNoiseTerm dyn hens k α i,
    add_zero]
  have hscaled_int : ∀ γ r, Integrable
      (fun ω ↦ (paramWordProd ens.p γ ω • closedLoopState dyn ens pol k.castSucc ω) r)
      ens.prob := fun γ r ↦ by
    simpa [mul_comm] using
      (closedLoopState_memLp dyn hens pol k.castSucc γ r).integrable one_le_two
  have hmv_int : ∀ (A : Matrix (Fin nx) (Fin nx) ℝ) γ, Integrable
      (fun ω ↦ (A *ᵥ (paramWordProd ens.p γ ω •
        closedLoopState dyn ens pol k.castSucc ω)) i) ens.prob := fun A γ ↦ by
    simp only [Matrix.mulVec, dotProduct]
    exact integrable_finsetSum Finset.univ fun r _ ↦ (hscaled_int γ r).const_mul (A i r)
  have hmv_eq : ∀ (A : Matrix (Fin nx) (Fin nx) ℝ) γ, ∫ ω, (A *ᵥ (paramWordProd ens.p γ ω •
        closedLoopState dyn ens pol k.castSucc ω)) i ∂ens.prob =
      (A *ᵥ vecMean ens.prob (fun ω ↦ paramWordProd ens.p γ ω •
        closedLoopState dyn ens pol k.castSucc ω)) i := fun A γ ↦
    congr_fun (vecMean_mulVec A (hscaled_int γ)) i
  have hp_int : ∀ γ (c : ℝ), Integrable (fun ω ↦ paramWordProd ens.p γ ω * c) ens.prob :=
    fun γ c ↦ (integrable_paramWordProd hens γ).mul_const c
  simp only [sigStateTerm, sigCtrlTerm, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  rw [integral_add (hmv_int _ α) (integrable_finsetSum Finset.univ fun j _ ↦ hmv_int _ _),
    integral_finsetSum Finset.univ fun j _ ↦ hmv_int _ (α ++ [j]),
    integral_add (hp_int α _) (integrable_finsetSum Finset.univ fun j _ ↦ hp_int _ _),
    integral_finsetSum Finset.univ fun j _ ↦ hp_int (α ++ [j]) _,
    hmv_eq _ α, integral_mul_const, ← paramRawMoment_def]
  simp_rw [hmv_eq _ (α ++ [_]), integral_mul_const, ← paramRawMoment_def]; rw [meanStep_def]
  simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.sum_add_distrib]
  abel

section CovHelpers
variable {Ω : Type*} [MeasurableSpace Ω] {N nx nu nw np : ℕ}
  {ens : StochasticSteeringEnsemble Ω N nx nw np} {mu0 : Fin nx → ℝ}
  {sigma0 : Matrix (Fin nx) (Fin nx) ℝ}

private lemma cov_stageSigma_mul_w_eq_zero (hens : IsWellPosedEnsemble ens mu0 sigma0)
    (k : Fin N) {M : Ω → ℝ} (hM : Measurable[stageSigma ens k.val] M)
    (hM_Lp : MemLp M 2 ens.prob) (D : Matrix (Fin nx) (Fin nw) ℝ) (γ : List (Fin np))
    (j : Fin nx) : cov[M, fun ω ↦ paramWordProd ens.p γ ω * (D *ᵥ ens.w k ω) j; ens.prob] = 0 := by
  have hprob : IsProbabilityMeasure ens.prob := hens.isProbabilityMeasure
  have hN_Lp : MemLp (fun ω ↦ paramWordProd ens.p γ ω * (D *ᵥ ens.w k ω) j) 2 ens.prob := by
    simpa [mul_comm] using memLp_w_mulVec_mul_paramWordProd hens k D γ j
  rw [covariance_eq_sub hM_Lp hN_Lp]; simp only [Pi.mul_apply]
  have h1 : ∫ ω, M ω * (paramWordProd ens.p γ ω * (D *ᵥ ens.w k ω) j) ∂ens.prob = 0 := by
    have hrew : (fun ω ↦ M ω * (paramWordProd ens.p γ ω * (D *ᵥ ens.w k ω) j)) =
        fun ω ↦ (M ω * paramWordProd ens.p γ ω) * (D *ᵥ ens.w k ω) j := by ext ω; ring
    rw [hrew]; exact integral_paramWordProd_mul_w_mulVec hens k D
      (hM.mul (measurable_paramWordProd_stageSigma ens k.val γ))
      (hM_Lp.integrable_mul (by simpa using memLp_paramWordProd hens γ 2)) j
  have h2 : ∫ ω, paramWordProd ens.p γ ω * (D *ᵥ ens.w k ω) j ∂ens.prob = 0 :=
    integral_paramWordProd_mul_w_mulVec hens k D
      (measurable_paramWordProd_stageSigma ens k.val γ) (integrable_paramWordProd hens γ) j
  rw [h1, h2, mul_zero, sub_zero]

private lemma cov_stageSigma_closedLoopNoiseTerm (dyn : LinearParametricDynamics nx nu nw np)
    (hens : IsWellPosedEnsemble ens mu0 sigma0) (k : Fin N) {M : Ω → ℝ}
    (hM : Measurable[stageSigma ens k.val] M) (hM_Lp : MemLp M 2 ens.prob)
    (β : List (Fin np)) (j : Fin nx) :
    cov[M, fun ω ↦ closedLoopNoiseTerm dyn ens k β ω j; ens.prob] = 0 := by
  have hprob : IsProbabilityMeasure ens.prob := hens.isProbabilityMeasure
  have hterm_Lp : ∀ (D : Matrix (Fin nx) (Fin nw) ℝ) γ,
      MemLp (fun ω ↦ paramWordProd ens.p γ ω * (D *ᵥ ens.w k ω) j) 2 ens.prob := fun D γ ↦ by
    simpa [mul_comm] using memLp_w_mulVec_mul_paramWordProd hens k D γ j
  simp only [closedLoopNoiseTerm, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  rw [cov_add_right' hM_Lp (hterm_Lp dyn.dBar β)
      (memLp_finsetSum Finset.univ fun j' _ ↦ hterm_Lp (dyn.dTilde j') (β ++ [j'])),
    covariance_fun_sum_right (fun j' ↦ hterm_Lp (dyn.dTilde j') (β ++ [j'])) hM_Lp,
    cov_stageSigma_mul_w_eq_zero hens k hM hM_Lp dyn.dBar β j, zero_add]
  exact Finset.sum_eq_zero fun j' _ ↦
    cov_stageSigma_mul_w_eq_zero hens k hM hM_Lp (dyn.dTilde j') (β ++ [j']) j

private lemma cov_add_sum_add_sum {P : Measure Ω} [IsFiniteMeasure P] {f₀ g₀ : Ω → ℝ}
    {f g : Fin np → Ω → ℝ} (hf₀ : MemLp f₀ 2 P) (hf : ∀ i', MemLp (f i') 2 P)
    (hg₀ : MemLp g₀ 2 P) (hg : ∀ j', MemLp (g j') 2 P) :
    cov[fun ω ↦ f₀ ω + ∑ i', f i' ω, fun ω ↦ g₀ ω + ∑ j', g j' ω; P] =
      cov[f₀, g₀; P] + (∑ j', cov[f₀, g j'; P]) +
        ∑ i', (cov[f i', g₀; P] + ∑ j', cov[f i', g j'; P]) := by
  have hrow : ∀ (h : Ω → ℝ) (hh : MemLp h 2 P),
      cov[h, fun ω ↦ g₀ ω + ∑ j', g j' ω; P] = cov[h, g₀; P] + ∑ j', cov[h, g j'; P] :=
    fun h hh ↦ by
      rw [cov_add_right' hh hg₀ (memLp_finsetSum Finset.univ fun j' _ ↦ hg j'),
        covariance_fun_sum_right hg hh]
  rw [cov_add_left' hf₀ (memLp_finsetSum Finset.univ fun i' _ ↦ hf i')
      (memLp_add' hg₀ (memLp_finsetSum Finset.univ fun j' _ ↦ hg j')),
    covariance_fun_sum_left hf (memLp_add' hg₀ (memLp_finsetSum Finset.univ fun j' _ ↦ hg j')),
    hrow f₀ hf₀]
  simp_rw [hrow _ (hf _)]

private lemma cov_mulVec_mulVec {P : Measure Ω} [IsFiniteMeasure P] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) ℝ) {X Y : Ω → Fin n → ℝ}
    (hX : ∀ r, MemLp (fun ω ↦ X ω r) 2 P) (hY : ∀ s, MemLp (fun ω ↦ Y ω s) 2 P) (i j : Fin n) :
    cov[fun ω ↦ (A *ᵥ X ω) i, fun ω ↦ (B *ᵥ Y ω) j; P] =
      (A * (Matrix.of fun r s ↦ cov[fun ω ↦ X ω r, fun ω ↦ Y ω s; P]) * Bᵀ) i j := by
  simp only [Matrix.mulVec, dotProduct]
  rw [covariance_fun_sum_fun_sum (fun r ↦ (hX r).const_mul (A i r))
    (fun s ↦ (hY s).const_mul (B j s))]
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
  rw [covariance_const_mul_left, covariance_const_mul_right]; ring

private lemma cov_mulVec_mul_const {P : Measure Ω} [IsFiniteMeasure P] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ) {X : Ω → Fin n → ℝ} {Z : Ω → ℝ}
    (hX : ∀ r, MemLp (fun ω ↦ X ω r) 2 P) (hZ : MemLp Z 2 P) (i j : Fin n) :
    cov[fun ω ↦ (A *ᵥ X ω) i, fun ω ↦ Z ω * u j; P] =
      (A * Matrix.vecMulVec (fun r ↦ cov[fun ω ↦ X ω r, Z; P]) u) i j := by
  simp only [Matrix.mulVec, dotProduct]
  rw [covariance_fun_sum_left (fun r ↦ (hX r).const_mul (A i r)) (hZ.mul_const (u j))]
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [covariance_const_mul_left, covariance_mul_const_right]

private lemma cov_mul_const_mulVec {P : Measure Ω} [IsFiniteMeasure P] {n : ℕ}
    (u : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ) {Z : Ω → ℝ} {Y : Ω → Fin n → ℝ}
    (hZ : MemLp Z 2 P) (hY : ∀ s, MemLp (fun ω ↦ Y ω s) 2 P) (i j : Fin n) :
    cov[fun ω ↦ Z ω * u i, fun ω ↦ (B *ᵥ Y ω) j; P] =
      (Matrix.vecMulVec u (fun s ↦ cov[fun ω ↦ Y ω s, Z; P]) * Bᵀ) i j := by
  rw [covariance_comm, cov_mulVec_mul_const B u hY hZ j i]
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.transpose_apply]
  exact Finset.sum_congr rfl fun s _ ↦ by ring

private lemma cov_mul_const_mul_const {P : Measure Ω} {n : ℕ} (u v : Fin n → ℝ)
    {Z₁ Z₂ : Ω → ℝ} (i j : Fin n) : cov[fun ω ↦ Z₁ ω * u i, fun ω ↦ Z₂ ω * v j; P] =
      (cov[Z₁, Z₂; P] • Matrix.vecMulVec u v) i j := by
  rw [covariance_mul_const_left, covariance_mul_const_right, Matrix.smul_apply,
    Matrix.vecMulVec_apply, smul_eq_mul]; ring

end CovHelpers

/-- Single-step closed-loop state-parameter cross-covariance propagation identity matching
`paramCovStep`. -/
theorem cov_closedLoopState_succ_paramWordProd {Ω : Type*} [MeasurableSpace Ω]
    {N nx nu nw np : ℕ} (dyn : LinearParametricDynamics nx nu nw np)
    {ens : StochasticSteeringEnsemble Ω N nx nw np} {mu0 : Fin nx → ℝ}
    {sigma0 : Matrix (Fin nx) (Fin nx) ℝ} (hens : IsWellPosedEnsemble ens mu0 sigma0)
    (pol : AffineFeedbackPolicy N nx nu) (k : Fin N) (α β : List (Fin np)) :
    (fun i ↦ cov[fun ω ↦ closedLoopState dyn ens pol k.succ ω i * paramWordProd ens.p α ω,
        paramWordProd ens.p β; ens.prob]) = paramCovStep dyn (pol.gain k) (pol.feedforward k)
        (fun r ↦ cov[fun ω ↦ closedLoopState dyn ens pol k.castSucc ω r * paramWordProd ens.p α ω,
          paramWordProd ens.p β; ens.prob]) (fun i' r ↦ cov[
          fun ω ↦ closedLoopState dyn ens pol k.castSucc ω r * paramWordProd ens.p (α ++ [i']) ω,
          paramWordProd ens.p β; ens.prob])
        (paramCrossCov ens α β) (fun i' ↦ paramCrossCov ens (α ++ [i']) β) := by
  have hprob : IsProbabilityMeasure ens.prob := hens.isProbabilityMeasure
  ext i
  have hpt : (fun ω ↦ closedLoopState dyn ens pol k.succ ω i * paramWordProd ens.p α ω) =
      fun ω ↦ (sigStateTerm dyn ens pol k α ω i + sigCtrlTerm dyn ens pol k α ω i) +
        closedLoopNoiseTerm dyn ens k α ω i := by
    ext ω; rw [← Pi.add_apply, ← Pi.add_apply, ← closedLoopState_succ_mul_eq, Pi.smul_apply,
      smul_eq_mul, mul_comm]
  have hβ_Lp := memLp_paramWordProd hens β 2
  have hS_Lp := memLp_sigStateTerm dyn hens pol k α i
  have hC_Lp := memLp_sigCtrlTerm dyn hens pol k α i
  have hN_Lp := memLp_closedLoopNoiseTerm dyn hens k α i
  have hnoise_cov :
      cov[fun ω ↦ closedLoopNoiseTerm dyn ens k α ω i, paramWordProd ens.p β; ens.prob] = 0 := by
    rw [covariance_comm]; exact cov_stageSigma_closedLoopNoiseTerm dyn hens k
      (measurable_paramWordProd_stageSigma ens k.val β) hβ_Lp α i
  rw [hpt, cov_add_left' (memLp_add' hS_Lp hC_Lp) hN_Lp hβ_Lp,
    cov_add_left' hS_Lp hC_Lp hβ_Lp, hnoise_cov, add_zero]
  have hscaled_Lp : ∀ γ r, MemLp
      (fun ω ↦ (paramWordProd ens.p γ ω • closedLoopState dyn ens pol k.castSucc ω) r)
      2 ens.prob := fun γ r ↦ by
    simpa [mul_comm] using closedLoopState_memLp dyn hens pol k.castSucc γ r
  have hmv_Lp : ∀ (A : Matrix (Fin nx) (Fin nx) ℝ) γ, MemLp
      (fun ω ↦ (A *ᵥ (paramWordProd ens.p γ ω •
        closedLoopState dyn ens pol k.castSucc ω)) i) 2 ens.prob := fun A γ ↦ by
    simp only [Matrix.mulVec, dotProduct]
    exact memLp_finsetSum Finset.univ fun r _ ↦ (hscaled_Lp γ r).const_mul (A i r)
  have hmv_cov : ∀ (A : Matrix (Fin nx) (Fin nx) ℝ) γ, cov[fun ω ↦ (A *ᵥ (paramWordProd ens.p γ ω •
        closedLoopState dyn ens pol k.castSucc ω)) i, paramWordProd ens.p β; ens.prob] =
      (A *ᵥ (fun r ↦ cov[fun ω ↦ closedLoopState dyn ens pol k.castSucc ω r *
        paramWordProd ens.p γ ω, paramWordProd ens.p β; ens.prob])) i := fun A γ ↦ by
    simp only [Matrix.mulVec, dotProduct]
    rw [covariance_fun_sum_left (fun r ↦ (hscaled_Lp γ r).const_mul (A i r)) hβ_Lp]
    refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [covariance_const_mul_left]
    simp_rw [Pi.smul_apply, smul_eq_mul, mul_comm (paramWordProd ens.p γ _)
      (closedLoopState dyn ens pol k.castSucc _ r)]
  have hp_Lp : ∀ γ (c : ℝ), MemLp (fun ω ↦ paramWordProd ens.p γ ω * c) 2 ens.prob :=
    fun γ c ↦ (memLp_paramWordProd hens γ 2).mul_const c
  have hp_cov : ∀ γ (c : ℝ),
      cov[fun ω ↦ paramWordProd ens.p γ ω * c, paramWordProd ens.p β; ens.prob] =
      paramCrossCov ens γ β * c := fun γ c ↦ by
    rw [covariance_mul_const_left, paramCrossCov_def, mul_comm]
  simp only [sigStateTerm, sigCtrlTerm, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  rw [cov_add_left' (hmv_Lp _ α)
      (memLp_finsetSum Finset.univ fun i' _ ↦ hmv_Lp _ (α ++ [i'])) hβ_Lp,
    covariance_fun_sum_left (fun i' ↦ hmv_Lp _ (α ++ [i'])) hβ_Lp, cov_add_left' (hp_Lp α _)
      (memLp_finsetSum Finset.univ fun i' _ ↦ hp_Lp (α ++ [i']) _) hβ_Lp,
    covariance_fun_sum_left (fun i' ↦ hp_Lp (α ++ [i']) _) hβ_Lp, hmv_cov _ α, hp_cov α _]
  simp_rw [hmv_cov _ (α ++ [_]), hp_cov (α ++ [_]) _]; rw [paramCovStep_def]
  simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.sum_add_distrib]
  abel

section StateCovPairHelpers
variable {Ω : Type*} [MeasurableSpace Ω] {N nx nu nw np : ℕ}
  (dyn : LinearParametricDynamics nx nu nw np)
  {ens : StochasticSteeringEnsemble Ω N nx nw np} {mu0 : Fin nx → ℝ}
  {sigma0 : Matrix (Fin nx) (Fin nx) ℝ}

private lemma cov_noiseTerm_pair (hens : IsWellPosedEnsemble ens mu0 sigma0) (k : Fin N)
    (D₁ D₂ : Matrix (Fin nx) (Fin nw) ℝ) (γ δ : List (Fin np)) (i j : Fin nx) :
    cov[fun ω ↦ paramWordProd ens.p γ ω * (D₁ *ᵥ ens.w k ω) i,
        fun ω ↦ paramWordProd ens.p δ ω * (D₂ *ᵥ ens.w k ω) j; ens.prob] =
      paramRawMoment ens (γ ++ δ) * (D₁ * D₂ᵀ) i j := by
  have hprob : IsProbabilityMeasure ens.prob := hens.isProbabilityMeasure
  have hL1 : MemLp (fun ω ↦ paramWordProd ens.p γ ω * (D₁ *ᵥ ens.w k ω) i) 2 ens.prob := by
    simpa [mul_comm] using memLp_w_mulVec_mul_paramWordProd hens k D₁ γ i
  have hL2 : MemLp (fun ω ↦ paramWordProd ens.p δ ω * (D₂ *ᵥ ens.w k ω) j) 2 ens.prob := by
    simpa [mul_comm] using memLp_w_mulVec_mul_paramWordProd hens k D₂ δ j
  rw [covariance_eq_sub hL1 hL2, integral_paramWordProd_mul_w_mulVec hens k D₁
      (measurable_paramWordProd_stageSigma ens k.val γ) (integrable_paramWordProd hens γ) i,
    integral_paramWordProd_mul_w_mulVec hens k D₂
      (measurable_paramWordProd_stageSigma ens k.val δ) (integrable_paramWordProd hens δ) j,
    mul_zero, sub_zero]
  have hint : ∀ s t : Fin nw, Integrable (fun ω ↦ (D₁ i s * D₂ j t) *
        (paramWordProd ens.p (γ ++ δ) ω * (ens.w k ω s * ens.w k ω t))) ens.prob := fun s t ↦ by
    have hw_prod_meas : Measurable[MeasurableSpace.comap (ens.w k) inferInstance]
        (fun ω ↦ ens.w k ω s * ens.w k ω t) :=
      ((measurable_pi_apply s).comp (comap_measurable (ens.w k))).mul
        ((measurable_pi_apply t).comp (comap_measurable (ens.w k)))
    have hind := indepFun_of_indep_measurable (indep_w_stageSigma hens k).symm
      (measurable_paramWordProd_stageSigma ens k.val (γ ++ δ)) hw_prod_meas
    exact (hind.integrable_mul (integrable_paramWordProd hens (γ ++ δ))
      ((hens.memLp_w k s).integrable_mul (hens.memLp_w k t))).const_mul _
  have hpt : (fun ω ↦ (paramWordProd ens.p γ ω * (D₁ *ᵥ ens.w k ω) i) *
      (paramWordProd ens.p δ ω * (D₂ *ᵥ ens.w k ω) j)) =
      fun ω ↦ ∑ s : Fin nw, ∑ t : Fin nw, (D₁ i s * D₂ j t) *
        (paramWordProd ens.p (γ ++ δ) ω * (ens.w k ω s * ens.w k ω t)) := by
    ext ω; simp only [Matrix.mulVec, dotProduct, paramWordProd_append]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ by ring
  change (∫ ω, (paramWordProd ens.p γ ω * (D₁ *ᵥ ens.w k ω) i) *
    (paramWordProd ens.p δ ω * (D₂ *ᵥ ens.w k ω) j) ∂ens.prob) = _
  rw [hpt, integral_finsetSum Finset.univ fun s _ ↦
    integrable_finsetSum Finset.univ fun t _ ↦ hint s t]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun t _ ↦ hint s t]
  have hinner : (∑ t : Fin nw, ∫ ω, (D₁ i s * D₂ j t) *
      (paramWordProd ens.p (γ ++ δ) ω * (ens.w k ω s * ens.w k ω t)) ∂ens.prob) =
      ∑ t : Fin nw, if s = t then paramRawMoment ens (γ ++ δ) * (D₁ i s * D₂ j t) else 0 := by
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [integral_const_mul, integral_mul_w_coord_mul_w_coord hens k s t
      (measurable_paramWordProd_stageSigma ens k.val (γ ++ δ))
      (integrable_paramWordProd hens (γ ++ δ)), ← paramRawMoment_def]
    split_ifs <;> ring
  rw [hinner]; simp

private lemma cov_closedLoopNoiseTerm_pair (hens : IsWellPosedEnsemble ens mu0 sigma0)
    (k : Fin N) (α β : List (Fin np)) (i j : Fin nx) :
    cov[fun ω ↦ closedLoopNoiseTerm dyn ens k α ω i,
        fun ω ↦ closedLoopNoiseTerm dyn ens k β ω j; ens.prob] =
      paramRawMoment ens (α ++ β) * (dyn.dBar * dyn.dBarᵀ) i j + (∑ j' : Fin np,
          paramRawMoment ens (α ++ (β ++ [j'])) * (dyn.dBar * (dyn.dTilde j')ᵀ) i j) +
        ∑ i' : Fin np, (paramRawMoment ens ((α ++ [i']) ++ β) * (dyn.dTilde i' * dyn.dBarᵀ) i j +
          ∑ j' : Fin np, paramRawMoment ens ((α ++ [i']) ++ (β ++ [j'])) *
            (dyn.dTilde i' * (dyn.dTilde j')ᵀ) i j) := by
  have hprob : IsProbabilityMeasure ens.prob := hens.isProbabilityMeasure
  have hterm : ∀ (D : Matrix (Fin nx) (Fin nw) ℝ) γ r,
      MemLp (fun ω ↦ paramWordProd ens.p γ ω * (D *ᵥ ens.w k ω) r) 2 ens.prob := fun D γ r ↦ by
    simpa [mul_comm] using memLp_w_mulVec_mul_paramWordProd hens k D γ r
  simp only [closedLoopNoiseTerm, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  rw [cov_add_sum_add_sum (hterm dyn.dBar α i) (fun i' ↦ hterm (dyn.dTilde i') (α ++ [i']) i)
    (hterm dyn.dBar β j) (fun j' ↦ hterm (dyn.dTilde j') (β ++ [j']) j)]
  simp_rw [cov_noiseTerm_pair hens k]

end StateCovPairHelpers

/-- Single-step closed-loop state-product covariance propagation identity matching
`stateCovStep`. -/
theorem cov_closedLoopState_succ_mul_paramWordProd {Ω : Type*} [MeasurableSpace Ω]
    {N nx nu nw np : ℕ} (dyn : LinearParametricDynamics nx nu nw np)
    {ens : StochasticSteeringEnsemble Ω N nx nw np} {mu0 : Fin nx → ℝ}
    {sigma0 : Matrix (Fin nx) (Fin nx) ℝ} (hens : IsWellPosedEnsemble ens mu0 sigma0)
    (pol : AffineFeedbackPolicy N nx nu) (k : Fin N) (α β : List (Fin np)) :
    Matrix.of (fun i j ↦ cov[
        fun ω ↦ closedLoopState dyn ens pol k.succ ω i * paramWordProd ens.p α ω,
        fun ω ↦ closedLoopState dyn ens pol k.succ ω j * paramWordProd ens.p β ω; ens.prob]) =
      stateCovStep dyn (pol.gain k) (pol.feedforward k) (Matrix.of fun r s ↦ cov[
          fun ω ↦ closedLoopState dyn ens pol k.castSucc ω r * paramWordProd ens.p α ω,
          fun ω ↦ closedLoopState dyn ens pol k.castSucc ω s * paramWordProd ens.p β ω; ens.prob])
        (fun j' ↦ Matrix.of fun r s ↦ cov[
          fun ω ↦ closedLoopState dyn ens pol k.castSucc ω r * paramWordProd ens.p α ω,
          fun ω ↦ closedLoopState dyn ens pol k.castSucc ω s *
            paramWordProd ens.p (β ++ [j']) ω; ens.prob]) (fun i' ↦ Matrix.of fun r s ↦ cov[
          fun ω ↦ closedLoopState dyn ens pol k.castSucc ω r * paramWordProd ens.p (α ++ [i']) ω,
          fun ω ↦ closedLoopState dyn ens pol k.castSucc ω s * paramWordProd ens.p β ω; ens.prob])
        (fun i' j' ↦ Matrix.of fun r s ↦ cov[ fun ω ↦ closedLoopState dyn ens pol k.castSucc ω r *
            paramWordProd ens.p (α ++ [i']) ω, fun ω ↦ closedLoopState dyn ens pol k.castSucc ω s *
            paramWordProd ens.p (β ++ [j']) ω; ens.prob])
        (fun r ↦ cov[fun ω ↦ closedLoopState dyn ens pol k.castSucc ω r * paramWordProd ens.p α ω,
          paramWordProd ens.p β; ens.prob]) (fun j' r ↦ cov[
          fun ω ↦ closedLoopState dyn ens pol k.castSucc ω r * paramWordProd ens.p α ω,
          paramWordProd ens.p (β ++ [j']); ens.prob]) (fun i' r ↦ cov[
          fun ω ↦ closedLoopState dyn ens pol k.castSucc ω r *
            paramWordProd ens.p (α ++ [i']) ω, paramWordProd ens.p β; ens.prob])
        (fun i' j' r ↦ cov[ fun ω ↦ closedLoopState dyn ens pol k.castSucc ω r *
            paramWordProd ens.p (α ++ [i']) ω, paramWordProd ens.p (β ++ [j']); ens.prob])
        (fun r ↦ cov[fun ω ↦ closedLoopState dyn ens pol k.castSucc ω r * paramWordProd ens.p β ω,
          paramWordProd ens.p α; ens.prob]) (fun j' r ↦ cov[
          fun ω ↦ closedLoopState dyn ens pol k.castSucc ω r *
            paramWordProd ens.p (β ++ [j']) ω, paramWordProd ens.p α; ens.prob]) (fun i' r ↦ cov[
          fun ω ↦ closedLoopState dyn ens pol k.castSucc ω r * paramWordProd ens.p β ω,
          paramWordProd ens.p (α ++ [i']); ens.prob]) (fun i' j' r ↦ cov[
          fun ω ↦ closedLoopState dyn ens pol k.castSucc ω r *
            paramWordProd ens.p (β ++ [j']) ω, paramWordProd ens.p (α ++ [i']); ens.prob])
        (paramCrossCov ens α β) (fun j' ↦ paramCrossCov ens α (β ++ [j']))
        (fun i' ↦ paramCrossCov ens (α ++ [i']) β)
        (fun i' j' ↦ paramCrossCov ens (α ++ [i']) (β ++ [j']))
        (paramRawMoment ens (α ++ β)) (fun j' ↦ paramRawMoment ens (α ++ (β ++ [j'])))
        (fun i' ↦ paramRawMoment ens ((α ++ [i']) ++ β))
        (fun i' j' ↦ paramRawMoment ens ((α ++ [i']) ++ (β ++ [j']))) := by
  have hprob : IsProbabilityMeasure ens.prob := hens.isProbabilityMeasure
  ext i j; rw [Matrix.of_apply]
  have hpt : ∀ γ r, (fun ω ↦ closedLoopState dyn ens pol k.succ ω r * paramWordProd ens.p γ ω) =
      fun ω ↦ (sigStateTerm dyn ens pol k γ ω r + sigCtrlTerm dyn ens pol k γ ω r) +
        closedLoopNoiseTerm dyn ens k γ ω r := fun γ r ↦ by
    ext ω; rw [← Pi.add_apply, ← Pi.add_apply, ← closedLoopState_succ_mul_eq, Pi.smul_apply,
      smul_eq_mul, mul_comm]
  have hSα := memLp_sigStateTerm dyn hens pol k α i
  have hCα := memLp_sigCtrlTerm dyn hens pol k α i
  have hNα := memLp_closedLoopNoiseTerm dyn hens k α i
  have hSβ := memLp_sigStateTerm dyn hens pol k β j
  have hCβ := memLp_sigCtrlTerm dyn hens pol k β j
  have hNβ := memLp_closedLoopNoiseTerm dyn hens k β j
  have hSN : cov[fun ω ↦ sigStateTerm dyn ens pol k α ω i + sigCtrlTerm dyn ens pol k α ω i,
      fun ω ↦ closedLoopNoiseTerm dyn ens k β ω j; ens.prob] = 0 :=
    cov_stageSigma_closedLoopNoiseTerm dyn hens k
      (measurable_sigState_add_sigCtrl dyn ens pol k α i) (memLp_add' hSα hCα) β j
  have hNS : cov[fun ω ↦ closedLoopNoiseTerm dyn ens k α ω i,
      fun ω ↦ sigStateTerm dyn ens pol k β ω j +
        sigCtrlTerm dyn ens pol k β ω j; ens.prob] = 0 := by
    rw [covariance_comm]; exact cov_stageSigma_closedLoopNoiseTerm dyn hens k
      (measurable_sigState_add_sigCtrl dyn ens pol k β j) (memLp_add' hSβ hCβ) α i
  rw [hpt α i, hpt β j,
    cov_add_left' (memLp_add' hSα hCα) hNα (memLp_add' (memLp_add' hSβ hCβ) hNβ),
    cov_add_right' (memLp_add' hSα hCα) (memLp_add' hSβ hCβ) hNβ,
    cov_add_right' hNα (memLp_add' hSβ hCβ) hNβ, hSN, hNS, add_zero, zero_add,
    cov_add_left' hSα hCα (memLp_add' hSβ hCβ),
    cov_add_right' hSα hSβ hCβ, cov_add_right' hCα hSβ hCβ]
  let X : List (Fin np) → Ω → Fin nx → ℝ := fun γ ω r ↦
    closedLoopState dyn ens pol k.castSucc ω r * paramWordProd ens.p γ ω
  have hX_Lp : ∀ γ r, MemLp (fun ω ↦ X γ ω r) 2 ens.prob :=
    fun γ r ↦ closedLoopState_memLp dyn hens pol k.castSucc γ r
  have hp_Lp : ∀ γ, MemLp (paramWordProd ens.p γ) 2 ens.prob :=
    fun γ ↦ memLp_paramWordProd hens γ 2
  have hS_eq : ∀ γ r, (fun ω ↦ sigStateTerm dyn ens pol k γ ω r) = fun ω ↦
      ((dyn.aBar + dyn.bBar * pol.gain k) *ᵥ X γ ω) r +
        ∑ i' : Fin np, ((dyn.aTilde i' + dyn.bTilde i' * pol.gain k) *ᵥ X (γ ++ [i']) ω) r :=
    fun γ r ↦ by
      ext ω; simp only [sigStateTerm, X, Pi.add_apply, Pi.smul_apply, Finset.sum_apply,
        Matrix.mulVec, dotProduct, smul_eq_mul]; congr 1
      · exact Finset.sum_congr rfl fun s _ ↦ by ring
      · exact Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
  have hC_eq : ∀ γ r, (fun ω ↦ sigCtrlTerm dyn ens pol k γ ω r) = fun ω ↦
      paramWordProd ens.p γ ω * (dyn.bBar *ᵥ pol.feedforward k) r + ∑ i' : Fin np,
          paramWordProd ens.p (γ ++ [i']) ω * (dyn.bTilde i' *ᵥ pol.feedforward k) r :=
    fun γ r ↦ by
      ext ω; simp only [sigCtrlTerm, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
        mul_comm (paramWordProd ens.p _ ω)]
  have hSS := cov_add_sum_add_sum (memLp_mulVec (dyn.aBar + dyn.bBar * pol.gain k) (hX_Lp α) i)
    (fun i' ↦ memLp_mulVec (dyn.aTilde i' + dyn.bTilde i' * pol.gain k) (hX_Lp (α ++ [i'])) i)
    (memLp_mulVec (dyn.aBar + dyn.bBar * pol.gain k) (hX_Lp β) j)
    (fun j' ↦ memLp_mulVec (dyn.aTilde j' + dyn.bTilde j' * pol.gain k) (hX_Lp (β ++ [j'])) j)
  rw [← hS_eq α i, ← hS_eq β j] at hSS; simp_rw [cov_mulVec_mulVec _ _ (hX_Lp _) (hX_Lp _)] at hSS
  have hSC := cov_add_sum_add_sum (memLp_mulVec (dyn.aBar + dyn.bBar * pol.gain k) (hX_Lp α) i)
    (fun i' ↦ memLp_mulVec (dyn.aTilde i' + dyn.bTilde i' * pol.gain k) (hX_Lp (α ++ [i'])) i)
    ((hp_Lp β).mul_const ((dyn.bBar *ᵥ pol.feedforward k) j))
    (fun j' ↦ (hp_Lp (β ++ [j'])).mul_const ((dyn.bTilde j' *ᵥ pol.feedforward k) j))
  rw [← hS_eq α i, ← hC_eq β j] at hSC
  simp_rw [cov_mulVec_mul_const _ _ (hX_Lp _) (hp_Lp _)] at hSC
  have hCS := cov_add_sum_add_sum ((hp_Lp α).mul_const ((dyn.bBar *ᵥ pol.feedforward k) i))
    (fun i' ↦ (hp_Lp (α ++ [i'])).mul_const ((dyn.bTilde i' *ᵥ pol.feedforward k) i))
    (memLp_mulVec (dyn.aBar + dyn.bBar * pol.gain k) (hX_Lp β) j)
    (fun j' ↦ memLp_mulVec (dyn.aTilde j' + dyn.bTilde j' * pol.gain k) (hX_Lp (β ++ [j'])) j)
  rw [← hC_eq α i, ← hS_eq β j] at hCS
  simp_rw [cov_mul_const_mulVec _ _ (hp_Lp _) (hX_Lp _)] at hCS
  have hCC := cov_add_sum_add_sum ((hp_Lp α).mul_const ((dyn.bBar *ᵥ pol.feedforward k) i))
    (fun i' ↦ (hp_Lp (α ++ [i'])).mul_const ((dyn.bTilde i' *ᵥ pol.feedforward k) i))
    ((hp_Lp β).mul_const ((dyn.bBar *ᵥ pol.feedforward k) j))
    (fun j' ↦ (hp_Lp (β ++ [j'])).mul_const ((dyn.bTilde j' *ᵥ pol.feedforward k) j))
  rw [← hC_eq α i, ← hC_eq β j] at hCC
  simp_rw [cov_mul_const_mul_const, ← paramCrossCov_def] at hCC
  rw [hSS, hSC, hCS, hCC, cov_closedLoopNoiseTerm_pair dyn hens k α β i j, stateCovStep_def]
  dsimp only [X]
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.sum_add_distrib]
  abel

end Papers.arxiv_2303_10293
