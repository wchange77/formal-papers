module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Knaup, Panagiotis Tsiotras,
   "Covariance Steering for Systems Subject to Unknown Parameters", arXiv:2303.10293 (v1),
   https://arxiv.org/abs/2303.10293. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2303_10293.MomentIdentities

/-!
# Exact Moment-Pyramid Equivalence, Cost Equality, and Cantelli Sufficiency

Proves the inductive equivalence between `propagateMoments` and closed-loop stochastic moments
across all stages $t = 0, \dots, N$, exact equality between `stochasticCost` and
`deterministicCost`, and Cantelli chance-constraint sufficiency linking Problem (16) to
Problem (10).

## Main declarations

- `Papers.arxiv_2303_10293.propagateMoments_eq_stochasticMoments`,
  `Papers.arxiv_2303_10293.stageMean_eq_vecMean`,
  `Papers.arxiv_2303_10293.stageCov_eq_vecCov`,
  `Papers.arxiv_2303_10293.terminalMean_eq_vecMean`,
  `Papers.arxiv_2303_10293.terminalCov_eq_vecCov`: exact pyramid equivalence.
- `Papers.arxiv_2303_10293.stochasticCost_closedLoop_eq_deterministicCost`: exact quadratic cost
  equality between stochastic and deterministic formulations.
- `Papers.arxiv_2303_10293.stateChance_le_of_stateChanceCon`,
  `Papers.arxiv_2303_10293.inputChance_le_of_inputChanceCon`,
  `Papers.arxiv_2303_10293.stochasticFeasible_of_deterministicFeasible`,
  `Papers.arxiv_2303_10293.stochasticFeasible_of_fullDeterministicFeasible`,
  `Papers.arxiv_2303_10293.stochasticFeasibleRelaxed_of_deterministicFeasibleRelaxed`: Cantelli
  chance-constraint sufficiency and feasibility transfer.

## Source correspondence

Formalizes `single_column.tex` (`arXiv:2303.10293v1`):
- Problem (16) to Problem (10):
  `propagateMoments_eq_stochasticMoments`, `stochasticCost_closedLoop_eq_deterministicCost`,
  `stateChance_le_of_stateChanceCon`, `inputChance_le_of_inputChanceCon`,
  `stochasticFeasible_of_deterministicFeasible`, `stochasticFeasible_of_fullDeterministicFeasible`.

## Formalization Notes

None in this module.
-/

public section

open MeasureTheory PaperLib ProbabilityTheory
open scoped BigOperators ENNReal Matrix MatrixOrder ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2303_10293

/-! ### 1. Inductive Moment-Pyramid Equivalence -/

/-- Inductive equivalence between the deterministic moment pyramid `propagateMoments spec ens pol`
and the closed-loop stochastic moments across every stage $t \in \mathrm{Fin}\,(N + 1)$. -/
theorem propagateMoments_eq_stochasticMoments {Ω : Type*} [MeasurableSpace Ω]
    {N nx nu nw np Nx Nu : ℕ} (spec : CovarianceSteeringProblem N nx nu nw np Nx Nu)
    {ens : StochasticSteeringEnsemble Ω N nx nw np}
    (hens : IsWellPosedEnsemble ens spec.mu0 spec.sigma0)
    (pol : AffineFeedbackPolicy N nx nu) (t : Fin (N + 1)) : (∀ (α : WordUpTo np (N - t.val)),
      (propagateMoments spec ens pol).mean t α =
        vecMean ens.prob (fun ω ↦ paramWordProd ens.p α.1 ω •
          closedLoopState spec.dyn ens pol t ω)) ∧
    (∀ (α β : WordUpTo np (N - t.val)) (i j : Fin nx),
      (propagateMoments spec ens pol).stateCov t α β i j =
        cov[fun ω ↦ closedLoopState spec.dyn ens pol t ω i * paramWordProd ens.p α.1 ω,
            fun ω ↦ closedLoopState spec.dyn ens pol t ω j * paramWordProd ens.p β.1 ω;
            ens.prob]) ∧ (∀ (α β : WordUpTo np (N - t.val)) (i : Fin nx),
      (propagateMoments spec ens pol).paramCov t α β i =
        cov[fun ω ↦ closedLoopState spec.dyn ens pol t ω i * paramWordProd ens.p α.1 ω,
            paramWordProd ens.p β.1; ens.prob]) := by
  induction t using Fin.induction with
  | zero =>
    refine ⟨fun α ↦ ?_, fun α β i j ↦ ?_, fun α β i ↦ ?_⟩
    · rw [propagateMoments_mean, propagateStages_zero, initStageMoments_mean]
      exact (vecMean_closedLoopState_zero_mul_paramWordProd spec.dyn hens pol α.1).symm
    · rw [propagateMoments_stateCov, propagateStages_zero, initStageMoments_stateCov]
      exact (cov_closedLoopState_zero_mul_paramWordProd spec.dyn hens pol α.1 β.1 i j).symm
    · rw [propagateMoments_paramCov, propagateStages_zero, initStageMoments_paramCov]
      exact (cov_closedLoopState_zero_paramWordProd spec.dyn hens pol α.1 β.1 i).symm
  | succ k ih =>
    rcases ih with ⟨ihMean, ihState, ihParam⟩
    have hxp : ∀ (γ δ : WordUpTo np (N - k.castSucc.val)),
        (propagateMoments spec ens pol).paramCov k.castSucc γ δ = fun r ↦
          cov[fun ω ↦ closedLoopState spec.dyn ens pol k.castSucc ω r * paramWordProd ens.p γ.1 ω,
            paramWordProd ens.p δ.1; ens.prob] :=
      fun γ δ ↦ funext (ihParam γ δ)
    refine ⟨fun α ↦ ?_, fun α β i j ↦ ?_, fun α β i ↦ ?_⟩
    · rw [propagateMoments_mean, propagateStages_succ, stepStageMoments_mean,
        ← propagateMoments_mean, ihMean (castSuccWord k α), coe_castSuccWord]
      simp_rw [← propagateMoments_mean, ihMean (snocWord k α _), coe_snocWord]
      exact (vecMean_closedLoopState_succ_mul_paramWordProd spec.dyn hens pol k α.1).symm
    · rw [propagateMoments_stateCov, propagateStages_succ, stepStageMoments_stateCov]
      have hxx : ∀ (γ δ : WordUpTo np (N - k.castSucc.val)),
          (propagateMoments spec ens pol).stateCov k.castSucc γ δ = Matrix.of fun r s ↦
            cov[fun ω ↦ closedLoopState spec.dyn ens pol k.castSucc ω r *
                paramWordProd ens.p γ.1 ω,
              fun ω ↦ closedLoopState spec.dyn ens pol k.castSucc ω s *
                paramWordProd ens.p δ.1 ω; ens.prob] :=
        fun γ δ ↦ Matrix.ext fun r s ↦ by rw [Matrix.of_apply]; exact ihState γ δ r s
      simp only [← propagateMoments_stateCov, ← propagateMoments_paramCov,
        hxx, hxp, coe_castSuccWord, coe_snocWord]
      have hstep := congr_fun (congr_fun
        (cov_closedLoopState_succ_mul_paramWordProd spec.dyn hens pol k α.1 β.1) i) j
      rw [Matrix.of_apply] at hstep; exact hstep.symm
    · rw [propagateMoments_paramCov, propagateStages_succ, stepStageMoments_paramCov]
      simp only [← propagateMoments_paramCov, hxp, coe_castSuccWord, coe_snocWord]
      exact (congr_fun (cov_closedLoopState_succ_paramWordProd spec.dyn hens pol k α.1 β.1) i).symm

/-- At every stage $k \in \mathrm{Fin}\, N$, `stageMean` coincides with the expectation of the
closed-loop state $x_k$. -/
theorem stageMean_eq_vecMean {Ω : Type*} [MeasurableSpace Ω]
    {N nx nu nw np Nx Nu : ℕ} (spec : CovarianceSteeringProblem N nx nu nw np Nx Nu)
    {ens : StochasticSteeringEnsemble Ω N nx nw np}
    (hens : IsWellPosedEnsemble ens spec.mu0 spec.sigma0)
    (pol : AffineFeedbackPolicy N nx nu) (k : Fin N) :
    (propagateMoments spec ens pol).stageMean k =
      vecMean ens.prob (closedLoopState spec.dyn ens pol k.castSucc) := by
  rw [MomentPyramid.stageMean_def,
    (propagateMoments_eq_stochasticMoments spec hens pol k.castSucc).1
      (nilWordUpTo np (N - k.val)), coe_nilWordUpTo]
  simp only [paramWordProd_nil, one_smul]

/-- At every stage $k \in \mathrm{Fin}\, N$, `stageCov` coincides with the covariance matrix of
the closed-loop state $x_k$. -/
theorem stageCov_eq_vecCov {Ω : Type*} [MeasurableSpace Ω]
    {N nx nu nw np Nx Nu : ℕ} (spec : CovarianceSteeringProblem N nx nu nw np Nx Nu)
    {ens : StochasticSteeringEnsemble Ω N nx nw np}
    (hens : IsWellPosedEnsemble ens spec.mu0 spec.sigma0)
    (pol : AffineFeedbackPolicy N nx nu) (k : Fin N) :
    (propagateMoments spec ens pol).stageCov k =
      vecCov ens.prob (closedLoopState spec.dyn ens pol k.castSucc) := by
  ext i j
  rw [MomentPyramid.stageCov_def,
    (propagateMoments_eq_stochasticMoments spec hens pol k.castSucc).2.1
      (nilWordUpTo np (N - k.val)) (nilWordUpTo np (N - k.val)) i j, coe_nilWordUpTo, vecCov_apply]
  simp only [paramWordProd_nil, mul_one]

/-- The terminal pyramid mean `terminalMean` coincides with $\mathbb{E}[x_N]$. -/
theorem terminalMean_eq_vecMean {Ω : Type*} [MeasurableSpace Ω]
    {N nx nu nw np Nx Nu : ℕ} (spec : CovarianceSteeringProblem N nx nu nw np Nx Nu)
    {ens : StochasticSteeringEnsemble Ω N nx nw np}
    (hens : IsWellPosedEnsemble ens spec.mu0 spec.sigma0) (pol : AffineFeedbackPolicy N nx nu) :
    (propagateMoments spec ens pol).terminalMean =
      vecMean ens.prob (closedLoopState spec.dyn ens pol (Fin.last N)) := by
  rw [MomentPyramid.terminalMean_def,
    (propagateMoments_eq_stochasticMoments spec hens pol (Fin.last N)).1
      (nilWordUpTo np (N - N)), coe_nilWordUpTo]
  simp only [paramWordProd_nil, one_smul]

/-- The terminal pyramid covariance `terminalCov` coincides with $\mathrm{Cov}(x_N)$. -/
theorem terminalCov_eq_vecCov {Ω : Type*} [MeasurableSpace Ω]
    {N nx nu nw np Nx Nu : ℕ} (spec : CovarianceSteeringProblem N nx nu nw np Nx Nu)
    {ens : StochasticSteeringEnsemble Ω N nx nw np}
    (hens : IsWellPosedEnsemble ens spec.mu0 spec.sigma0) (pol : AffineFeedbackPolicy N nx nu) :
    (propagateMoments spec ens pol).terminalCov =
      vecCov ens.prob (closedLoopState spec.dyn ens pol (Fin.last N)) := by
  ext i j
  rw [MomentPyramid.terminalCov_def,
    (propagateMoments_eq_stochasticMoments spec hens pol (Fin.last N)).2.1
      (nilWordUpTo np (N - N)) (nilWordUpTo np (N - N)) i j, coe_nilWordUpTo, vecCov_apply]
  simp only [paramWordProd_nil, mul_one]

/-! ### 2. Quadratic Cost Identity and Cantelli Chance-Constraint Sufficiency -/

private lemma integrable_quadForm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) {X : Ω → Fin d → ℝ}
    (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P) : Integrable (fun ω ↦ X ω ⬝ᵥ (Q *ᵥ X ω)) P := by
  have hpt : (fun ω ↦ X ω ⬝ᵥ (Q *ᵥ X ω)) =
      fun ω ↦ ∑ i : Fin d, ∑ j : Fin d, Q i j * (X ω j * X ω i) := by
    ext ω; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hpt]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ ((hX j).integrable_mul (hX i)).const_mul (Q i j)

private lemma vecMean_closedLoopControl {Ω : Type*} [MeasurableSpace Ω]
    {N nx nu nw np Nx Nu : ℕ} (spec : CovarianceSteeringProblem N nx nu nw np Nx Nu)
    {ens : StochasticSteeringEnsemble Ω N nx nw np}
    (hens : IsWellPosedEnsemble ens spec.mu0 spec.sigma0)
    (pol : AffineFeedbackPolicy N nx nu) (k : Fin N) :
    vecMean ens.prob (closedLoopControl spec.dyn ens pol k) =
      pol.feedforward k + pol.gain k *ᵥ (propagateMoments spec ens pol).stageMean k := by
  have hprob : IsProbabilityMeasure ens.prob := hens.isProbabilityMeasure
  have hx_int : ∀ i, Integrable
      (fun ω ↦ closedLoopState spec.dyn ens pol k.castSucc ω i) ens.prob :=
    fun i ↦ (closedLoopState_memLp_two spec.dyn hens pol k.castSucc i).integrable one_le_two
  ext i; rw [vecMean_apply, Pi.add_apply, stageMean_eq_vecMean spec hens pol k]
  simp only [closedLoopControl_def, pol.eval_apply, Matrix.mulVec, dotProduct, vecMean_apply]
  rw [integral_add (integrable_finsetSum Finset.univ fun j _ ↦ (hx_int j).const_mul _)
      (integrable_const _),
    integral_finsetSum Finset.univ fun j _ ↦ (hx_int j).const_mul _, integral_const,
    probReal_univ, one_smul]
  simp_rw [integral_const_mul]; ring

private lemma vecCov_closedLoopControl {Ω : Type*} [MeasurableSpace Ω]
    {N nx nu nw np Nx Nu : ℕ} (spec : CovarianceSteeringProblem N nx nu nw np Nx Nu)
    {ens : StochasticSteeringEnsemble Ω N nx nw np}
    (hens : IsWellPosedEnsemble ens spec.mu0 spec.sigma0)
    (pol : AffineFeedbackPolicy N nx nu) (k : Fin N) :
    vecCov ens.prob (closedLoopControl spec.dyn ens pol k) =
      pol.gain k * (propagateMoments spec ens pol).stageCov k * (pol.gain k)ᵀ := by
  have hprob : IsProbabilityMeasure ens.prob := hens.isProbabilityMeasure
  have hx_Lp := closedLoopState_memLp_two spec.dyn hens pol k.castSucc
  have hmv_int : ∀ i, Integrable
      (fun ω ↦ (pol.gain k *ᵥ closedLoopState spec.dyn ens pol k.castSucc ω) i) ens.prob :=
    fun i ↦ (memLp_mulVec (pol.gain k) hx_Lp i).integrable one_le_two
  have hrew : closedLoopControl spec.dyn ens pol k = fun ω ↦
      (pol.gain k *ᵥ closedLoopState spec.dyn ens pol k.castSucc ω) + pol.feedforward k := by
    ext ω i; rw [closedLoopControl_def, pol.eval_apply, Pi.add_apply]
  rw [hrew, vecCov_add_const hmv_int (pol.feedforward k), vecCov_mulVec (pol.gain k) hx_Lp,
    stageCov_eq_vecCov spec hens pol k]

/-- Exact equality between the expected finite-horizon quadratic cost under an affine feedback
policy `pol` and `deterministicCost spec.cost pol (propagateMoments spec ens pol)`. -/
theorem stochasticCost_closedLoop_eq_deterministicCost {Ω : Type*} [MeasurableSpace Ω]
    {N nx nu nw np Nx Nu : ℕ} (spec : CovarianceSteeringProblem N nx nu nw np Nx Nu)
    {ens : StochasticSteeringEnsemble Ω N nx nw np}
    (hens : IsWellPosedEnsemble ens spec.mu0 spec.sigma0) (pol : AffineFeedbackPolicy N nx nu) :
    stochasticCost ens spec.cost (closedLoopState spec.dyn ens pol)
        (closedLoopControl spec.dyn ens pol) =
      deterministicCost spec.cost pol (propagateMoments spec ens pol) := by
  have hprob : IsProbabilityMeasure ens.prob := hens.isProbabilityMeasure
  rw [stochasticCost_def, deterministicCost_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hx_Lp := closedLoopState_memLp_two spec.dyn hens pol k.castSucc
  have hu_Lp := closedLoopControl_memLp spec.dyn hens pol k
  rw [integral_add (integrable_quadForm spec.cost.stateWeight hx_Lp)
      (integrable_quadForm spec.cost.controlWeight hu_Lp),
    integral_dotProduct_mulVec_eq_trace_add spec.cost.stateWeight hx_Lp,
    integral_dotProduct_mulVec_eq_trace_add spec.cost.controlWeight hu_Lp,
    Matrix.trace_mul_comm spec.cost.stateWeight _, Matrix.trace_mul_comm spec.cost.controlWeight _,
    ← stageMean_eq_vecMean spec hens pol k, ← stageCov_eq_vecCov spec hens pol k,
    vecMean_closedLoopControl spec hens pol k, vecCov_closedLoopControl spec hens pol k]
  ring

private lemma probReal_dotProduct_le_of_cantelli {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} {X : Ω → Fin d → ℝ}
    (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P) (a : Fin d → ℝ) (β δ : ℝ) (hδ : δ ∈ Set.Ioc 0 1)
    (hcon : a ⬝ᵥ vecMean P X +
      √(a ⬝ᵥ (vecCov P X *ᵥ a)) * ChanceConstrained.cantelliReliabilityIndex δ - β ≤ 0) :
    1 - δ ≤ P.real {ω | a ⬝ᵥ X ω ≤ β} := by
  rcases eq_or_lt_of_le hδ.2 with rfl | hδ_lt
  · simp [measureReal_nonneg]
  have hδ_ioo : δ ∈ Set.Ioo 0 1 := ⟨hδ.1, hδ_lt⟩
  let Y : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ WithLp.toLp 2 (X ω)
  have hX_aemeas : AEMeasurable X P := aemeasurable_pi_iff.mpr fun i ↦ (hX i).aemeasurable
  have htoLp : Continuous (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) :=
    PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)
  have hY_meas : AEStronglyMeasurable Y P :=
    (htoLp.measurable.comp_aemeasurable hX_aemeas).aestronglyMeasurable
  have hY_aemeas : AEMeasurable Y P := hY_meas.aemeasurable
  have hY_Lp : MemLp Y 2 P := by
    refine (memLp_two_iff_integrable_sq_norm hY_meas).mpr ?_
    have hnorm : (fun ω ↦ ‖Y ω‖ ^ 2) = fun ω ↦ ∑ i : Fin d, (X ω i) ^ 2 := by
      ext ω; rw [PiLp.norm_sq_eq_of_L2]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [Y, Real.norm_eq_abs, sq_abs]
    rw [hnorm]; exact integrable_finsetSum Finset.univ fun i _ ↦ (hX i).integrable_sq
  let m : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (vecMean P X)
  let S : Matrix (Fin d) (Fin d) ℝ := vecCov P X
  have hmem : P.map Y ∈ ChanceConstrained.meanCovAmbiguitySet m S := by
    rw [ChanceConstrained.mem_meanCovAmbiguitySet_iff]
    refine ⟨(Measure.isProbabilityMeasure_map_iff hY_aemeas).mpr inferInstance,
      (memLp_map_measure_iff aestronglyMeasurable_id hY_aemeas).mpr hY_Lp, ?_, ?_⟩
    · have hid : (∫ ζ : EuclideanSpace ℝ (Fin d), ζ ∂(P.map Y)) = ∫ ω, Y ω ∂P := by
        simpa using integral_map hY_aemeas aestronglyMeasurable_id
      rw [hid]; ext i
      have hproj := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm
        (hY_Lp.integrable one_le_two)
      simpa [m, Y, vecMean_apply] using hproj.symm
    · ext i j; rw [TauCeti.covMatrix_apply]
      have hcov := covariance_map (μ := P) (X := fun z : EuclideanSpace ℝ (Fin d) ↦ z i)
        (Y := fun z : EuclideanSpace ℝ (Fin d) ↦ z j)
        (Z := Y) (by fun_prop) (by fun_prop) hY_aemeas
      simpa [Function.comp_def, S, Y, vecCov_apply] using hcov
  let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 a
  have hS_psd : S.PosSemidef := posSemidef_vecCov hX
  have hvm : ⟪v, m⟫ = a ⬝ᵥ vecMean P X := by
    simp only [v, m, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hv_norm : ‖(CFC.sqrt S).toEuclideanLin v‖ = √(a ⬝ᵥ (S *ᵥ a)) := by
    rw [ChanceConstrained.norm_sqrt_toEuclideanLin_eq_sqrt_inner hS_psd v]; congr 1
    simp only [v, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hsoc : -β + ⟪v, m⟫ +
      ChanceConstrained.cantelliReliabilityIndex δ * ‖(CFC.sqrt S).toEuclideanLin v‖ ≤ 0 := by
    rw [hvm, hv_norm]; linarith
  have hge := (ChanceConstrained.forall_mem_meanCovAmbiguitySet_halfspace_ge_iff
    m v (-β) hS_psd hδ_ioo).mpr hsoc (P.map Y) hmem
  let E : Set (EuclideanSpace ℝ (Fin d)) := {ζ | -β + ⟪v, ζ⟫ ≤ 0}
  have hE_meas : MeasurableSet E := measurableSet_le (by fun_prop) measurable_const
  have hpre : Y ⁻¹' E = {ω | a ⬝ᵥ X ω ≤ β} := by
    ext ω
    simp only [Set.mem_preimage, E, Set.mem_ofPred_eq, v, Y, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial, dotProduct]
    have hcomm : ∑ i : Fin d, X ω i * a i = ∑ i : Fin d, a i * X ω i :=
      Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hcomm]; constructor <;> intro h <;> linarith
  rw [measureReal_def, Measure.map_apply_of_aemeasurable hY_aemeas hE_meas,
    ← measureReal_def, hpre] at hge
  exact hge

/-- Cantelli chance-constraint sufficiency for state halfspace constraints:
if `stateChanceCon spec.chance (propagateMoments spec ens pol) ix k ≤ 0` and
$\delta_{x, i_x} \in (0, 1]$, then the closed-loop state satisfies
$\Pr(\alpha_{x, i_x}^\top x_k \le \beta_{x, i_x}) \ge 1 - \delta_{x, i_x}$. -/
theorem stateChance_le_of_stateChanceCon {Ω : Type*} [MeasurableSpace Ω]
    {N nx nu nw np Nx Nu : ℕ} (spec : CovarianceSteeringProblem N nx nu nw np Nx Nu)
    {ens : StochasticSteeringEnsemble Ω N nx nw np}
    (hens : IsWellPosedEnsemble ens spec.mu0 spec.sigma0)
    (pol : AffineFeedbackPolicy N nx nu) (ix : Fin Nx) (k : Fin N)
    (hδ : spec.chance.deltaX ix ∈ Set.Ioc 0 1)
    (hcon : stateChanceCon spec.chance (propagateMoments spec ens pol) ix k ≤ 0) :
    1 - spec.chance.deltaX ix ≤ ens.prob.real {ω | spec.chance.alphaX ix ⬝ᵥ
        closedLoopState spec.dyn ens pol k.castSucc ω ≤ spec.chance.betaX ix} := by
  have hprob : IsProbabilityMeasure ens.prob := hens.isProbabilityMeasure
  rw [stateChanceCon_def, stageMean_eq_vecMean spec hens pol k,
    stageCov_eq_vecCov spec hens pol k] at hcon
  exact probReal_dotProduct_le_of_cantelli (closedLoopState_memLp_two spec.dyn hens pol k.castSucc)
    (spec.chance.alphaX ix) (spec.chance.betaX ix) (spec.chance.deltaX ix) hδ hcon

/-- Cantelli chance-constraint sufficiency for control input halfspace constraints:
if `inputChanceCon spec.chance pol (propagateMoments spec ens pol) iu k ≤ 0` and
$\delta_{u, i_u} \in (0, 1]$, then the closed-loop control satisfies
$\Pr(\alpha_{u, i_u}^\top u_k \le \beta_{u, i_u}) \ge 1 - \delta_{u, i_u}$. -/
theorem inputChance_le_of_inputChanceCon {Ω : Type*} [MeasurableSpace Ω]
    {N nx nu nw np Nx Nu : ℕ} (spec : CovarianceSteeringProblem N nx nu nw np Nx Nu)
    {ens : StochasticSteeringEnsemble Ω N nx nw np}
    (hens : IsWellPosedEnsemble ens spec.mu0 spec.sigma0)
    (pol : AffineFeedbackPolicy N nx nu) (iu : Fin Nu) (k : Fin N)
    (hδ : spec.chance.deltaU iu ∈ Set.Ioc 0 1)
    (hcon : inputChanceCon spec.chance pol (propagateMoments spec ens pol) iu k ≤ 0) :
    1 - spec.chance.deltaU iu ≤ ens.prob.real {ω | spec.chance.alphaU iu ⬝ᵥ
        closedLoopControl spec.dyn ens pol k ω ≤ spec.chance.betaU iu} := by
  have hprob : IsProbabilityMeasure ens.prob := hens.isProbabilityMeasure
  rw [inputChanceCon_def] at hcon; dsimp only at hcon
  rw [← vecMean_closedLoopControl spec hens pol k,
    ← vecCov_closedLoopControl spec hens pol k] at hcon
  exact probReal_dotProduct_le_of_cantelli (closedLoopControl_memLp spec.dyn hens pol k)
    (spec.chance.alphaU iu) (spec.chance.betaU iu) (spec.chance.deltaU iu) hδ hcon

/-- Feasibility of a reduced-space deterministic policy `pol` guarantees feasibility of its
induced closed-loop control process `closedLoopControl spec.dyn ens pol` for the original
stochastic covariance steering problem. -/
theorem stochasticFeasible_of_deterministicFeasible {Ω : Type*} [MeasurableSpace Ω]
    {N nx nu nw np Nx Nu : ℕ} (spec : CovarianceSteeringProblem N nx nu nw np Nx Nu)
    (hreg : spec.IsRegular) {ens : StochasticSteeringEnsemble Ω N nx nw np}
    (hens : IsWellPosedEnsemble ens spec.mu0 spec.sigma0) {pol : AffineFeedbackPolicy N nx nu}
    (hdet : IsDeterministicFeasible spec ens pol) :
    IsStochasticFeasible spec ens (closedLoopControl spec.dyn ens pol) := by
  rw [isDeterministicFeasible_def] at hdet
  rw [isStochasticFeasible_def, openLoopState_closedLoopControl]
  rcases hdet with ⟨hcx, hcu, htm, htc⟩
  refine ⟨fun ix k ↦ stateChance_le_of_stateChanceCon spec hens pol ix k
      ((spec.isRegular_iff.mp hreg).2.2.2.2.2.2.1 ix) (hcx ix k),
    fun iu k ↦ inputChance_le_of_inputChanceCon spec hens pol iu k
      ((spec.isRegular_iff.mp hreg).2.2.2.2.2.2.2 iu) (hcu iu k),
    ?_, ?_⟩
  · rw [← terminalMean_eq_vecMean spec hens pol, htm]
  · rw [← terminalCov_eq_vecCov spec hens pol, htc]

/-- Feasibility of a full-space deterministic pair `(pol, pyr)` guarantees feasibility of
`closedLoopControl spec.dyn ens pol` for the original stochastic covariance steering problem. -/
theorem stochasticFeasible_of_fullDeterministicFeasible {Ω : Type*} [MeasurableSpace Ω]
    {N nx nu nw np Nx Nu : ℕ} (spec : CovarianceSteeringProblem N nx nu nw np Nx Nu)
    (hreg : spec.IsRegular) {ens : StochasticSteeringEnsemble Ω N nx nw np}
    (hens : IsWellPosedEnsemble ens spec.mu0 spec.sigma0)
    {pol : AffineFeedbackPolicy N nx nu} {pyr : MomentPyramid N nx np}
    (hfull : IsFullDeterministicFeasible spec ens pol pyr) :
    IsStochasticFeasible spec ens (closedLoopControl spec.dyn ens pol) :=
  stochasticFeasible_of_deterministicFeasible spec hreg hens
    ((isFullDeterministicFeasible_iff spec ens pol pyr).mp hfull).2

/-- Relaxed deterministic feasibility (`Σ[x_N, x_N] ≤ Σ_F`) implies all stochastic chance
constraints, terminal mean equality, and the relaxed stochastic terminal covariance inequality
`vecCov ens.prob x_N ≤ spec.sigmaF`. -/
theorem stochasticFeasibleRelaxed_of_deterministicFeasibleRelaxed {Ω : Type*} [MeasurableSpace Ω]
    {N nx nu nw np Nx Nu : ℕ} (spec : CovarianceSteeringProblem N nx nu nw np Nx Nu)
    (hreg : spec.IsRegular) {ens : StochasticSteeringEnsemble Ω N nx nw np}
    (hens : IsWellPosedEnsemble ens spec.mu0 spec.sigma0) {pol : AffineFeedbackPolicy N nx nu}
    (hdet : IsDeterministicFeasibleRelaxed spec ens pol) :
    let x := openLoopState spec.dyn ens (closedLoopControl spec.dyn ens pol)
    (∀ (ix : Fin Nx) (k : Fin N),
      1 - spec.chance.deltaX ix ≤
        ens.prob.real {ω | spec.chance.alphaX ix ⬝ᵥ x k.castSucc ω ≤ spec.chance.betaX ix}) ∧
    (∀ (iu : Fin Nu) (k : Fin N),
      1 - spec.chance.deltaU iu ≤
        ens.prob.real {ω | spec.chance.alphaU iu ⬝ᵥ
          closedLoopControl spec.dyn ens pol k ω ≤ spec.chance.betaU iu}) ∧
    ProbabilityTheory.vecMean ens.prob (x (Fin.last N)) = spec.muF ∧
    ProbabilityTheory.vecCov ens.prob (x (Fin.last N)) ≤ spec.sigmaF := by
  rw [isDeterministicFeasibleRelaxed_def] at hdet
  rw [openLoopState_closedLoopControl]
  rcases hdet with ⟨hcx, hcu, htm, htc⟩
  refine ⟨fun ix k ↦ stateChance_le_of_stateChanceCon spec hens pol ix k
      ((spec.isRegular_iff.mp hreg).2.2.2.2.2.2.1 ix) (hcx ix k),
    fun iu k ↦ inputChance_le_of_inputChanceCon spec hens pol iu k
      ((spec.isRegular_iff.mp hreg).2.2.2.2.2.2.2 iu) (hcu iu k),
    ?_, ?_⟩
  · rw [← terminalMean_eq_vecMean spec hens pol, htm]
  · rw [← terminalCov_eq_vecCov spec hens pol]; exact htc

end Papers.arxiv_2303_10293
