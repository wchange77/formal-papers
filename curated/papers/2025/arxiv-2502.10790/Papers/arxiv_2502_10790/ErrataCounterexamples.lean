module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yann Ollivier, "Which Features are Best for
   Successor Features?", arXiv:2502.10790 (v1), https://arxiv.org/abs/2502.10790. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_10790.SuccessorFeatures

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Counterexamples for Source Statement Discrepancies

Explicit genuine-carrier counterexamples on two-state, two-action ergodic MDPs showing the necessity
of the repairs documented in `README.md#formalization-notes` for Yann Ollivier, *Which
Features are Best for Successor Features?* (`arXiv:2502.10790v1`), proved under standard Lean
axioms:

1. **Bellman equation in `def:rsf`** (`whylowfreq.tex:595`): on a lazy two-state MDP with uniform
   reference policy $\pi_0$, $\gamma = 1/2$, and $L^2(\rho)$-orthonormal state feature
   $\phi(s, a) = \pm 1$, the successor feature map satisfies
   $\psi \neq \phi + \gamma P_{\pi_0} \phi$ (in contrast to the true fixed-point identity
   $\psi = \phi + \gamma P_{\pi_0} \psi$).
2. **Omitted factor $1/2$ in `thm:featurereturn`** (`whylowfreq.tex:906-907, 914-919`): on a
   uniform two-state, two-action ergodic MDP with $\gamma = 1/2$ and action feature
   $\phi(s, a) = \pm 1$, the $1/(T(1-\gamma))$ leading coefficient without the factor $1/2$ fails
   to approximate the expected regularized return gain up to $O(1/T^2)$ for the Gaussian,
   goal-reaching, and scattered reward models.
3. **Sharpness of third-moment integrability in `thm:featurereturn`** (`whylowfreq.tex:910-920`):
   even with the repaired $1/(2T(1-\gamma))$ coefficient, a compound Poisson scattered reward model
   whose scalar weight law has finite mean and finite variance (but infinite absolute third moment)
   need not satisfy the $O(1/T^2)$ asymptotic remainder bound.

## Main declarations

- `Papers.arxiv_2502_10790.lazyP`, `Papers.arxiv_2502_10790.unifPi`,
  `Papers.arxiv_2502_10790.unifRho`, `Papers.arxiv_2502_10790.stateFeature`,
  `Papers.arxiv_2502_10790.successorFeatureMap_lazyP_ne_nonrecursive_bellman`: counterexample to
  $\psi = \phi + \gamma P_{\pi_0} \phi$.
- `Papers.arxiv_2502_10790.unifP`, `Papers.arxiv_2502_10790.actionFeature`,
  `Papers.arxiv_2502_10790.regularizedReturn_rsfPolicy_sub_ref_unifP`,
  `Papers.arxiv_2502_10790.not_isBigO_gaussianReward_omittedHalfFactor`,
  `Papers.arxiv_2502_10790.not_isBigO_goalReward_omittedHalfFactor`,
  `Papers.arxiv_2502_10790.not_isBigO_scatteredReward_dirac_omittedHalfFactor`: counterexamples
  to the $1/(T(1-\gamma))$ coefficient without $1/2$ across all three reward models.
- `Papers.arxiv_2502_10790.heavyWeightMeasure`,
  `Papers.arxiv_2502_10790.isProbabilityMeasure_heavyWeightMeasure`,
  `Papers.arxiv_2502_10790.integrable_sq_heavyWeightMeasure`,
  `Papers.arxiv_2502_10790.not_isBigO_scatteredReward_heavyWeight`: finite-variance
  scattered-reward counterexample showing necessity of third-moment integrability.
-/

public section

open Asymptotics Filter Finset Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2502_10790

section GenuineMDPInstances

/-- Uniform reference policy on two states and two actions. -/
noncomputable def unifPi : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun _ _ ↦ (1 / 2 : ℝ)

/-- Definitional formula for `unifPi`. -/
lemma unifPi_def : unifPi = Matrix.of fun _ _ ↦ (1 / 2 : ℝ) := (rfl)

/-- Entrywise evaluation of `unifPi`. -/
@[simp, grind =]
lemma unifPi_apply (s a : Fin 2) : unifPi s a = (1 / 2 : ℝ) := (rfl)

/-- `unifPi` is row-stochastic. -/
theorem isStochasticMatrix_unifPi : IsStochasticMatrix unifPi := by
  rw [isStochasticMatrix_iff]
  refine ⟨fun _ _ ↦ by norm_num, fun s ↦ ?_⟩
  rw [Fin.sum_univ_two]
  simp only [unifPi_apply]
  norm_num

/-- Uniform state-action probability distribution on `Fin 2 × Fin 2`. -/
noncomputable def unifRho : Fin 2 × Fin 2 → ℝ :=
  fun _ ↦ (1 / 4 : ℝ)

/-- Definitional formula for `unifRho`. -/
lemma unifRho_def : unifRho = fun _ : Fin 2 × Fin 2 ↦ (1 / 4 : ℝ) := (rfl)

/-- Entrywise evaluation of `unifRho`. -/
@[simp, grind =]
lemma unifRho_apply (sa : Fin 2 × Fin 2) : unifRho sa = (1 / 4 : ℝ) := (rfl)

/-- `unifRho` is a probability distribution on `Fin 2 × Fin 2`. -/
theorem isProbDist_unifRho : IsProbDist unifRho := by
  rw [isProbDist_iff]
  refine ⟨fun _ ↦ by norm_num, ?_⟩
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, unifRho_apply]
  norm_num

/-- `unifRho` is strictly positive everywhere. -/
theorem unifRho_pos (sa : Fin 2 × Fin 2) : 0 < unifRho sa := by
  rw [unifRho_apply]
  norm_num

/-- The state marginal of `unifRho` equals `1 / 2` on each state. -/
theorem stationaryStateMarginal_unifRho (s : Fin 2) :
    stationaryStateMarginal unifRho s = (1 / 2 : ℝ) := by
  rw [stationaryStateMarginal_def, Fin.sum_univ_two]
  simp only [unifRho_apply]
  norm_num

private lemma isIrreducible_of_pos_entries {ι : Type*} [Finite ι]
    {M : Matrix ι ι ℝ} (hpos : ∀ i j, 0 < M i j) : M.IsIrreducible := by
  classical
  cases nonempty_fintype ι
  rw [Matrix.isIrreducible_iff_exists_pow_pos fun i j ↦ (hpos i j).le]
  exact fun i j ↦ ⟨1, Nat.one_pos, by simpa using hpos i j⟩

private lemma not_isBigO_inv_sq_of_inv_le {f : ℝ → ℝ}
    (hf : ∃ T₀ > 0, ∀ T ≥ T₀, 1 / T ≤ |f T|) :
    ¬ (f =O[atTop] (fun T : ℝ ↦ 1 / T ^ 2)) := by
  intro hbig
  rw [isBigO_iff] at hbig
  obtain ⟨C, hC⟩ := hbig
  obtain ⟨T₀, _, hlow⟩ := hf
  rw [eventually_atTop] at hC
  obtain ⟨T₁, hT₁⟩ := hC
  let T : ℝ := max T₀ (max T₁ (max 1 (C + 1)))
  have hT_ge0 : T₀ ≤ T := le_max_left _ _
  have hT_ge1 : T₁ ≤ T := le_max_of_le_right (le_max_left _ _)
  have hT_ge_one : 1 ≤ T := le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have hT_pos : 0 < T := by linarith
  have hT_gtC : C < T := by
    have : C + 1 ≤ T := le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
    linarith
  have h1 := hlow T hT_ge0
  have h2 := hT₁ T hT_ge1
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (one_div_nonneg.mpr (sq_nonneg T))] at h2
  have hle : 1 / T ≤ C * (1 / T ^ 2) := h1.trans h2
  have hT2 : 0 < T ^ 2 := sq_pos_of_pos hT_pos
  have hmul := mul_le_mul_of_nonneg_right hle hT2.le
  field_simp [hT_pos.ne'] at hmul
  linarith

end GenuineMDPInstances

section BellmanEquationCounterexample

/-- Lazy two-state MDP transition kernel staying in place with probability `3/4` and switching
with probability `1/4`. -/
noncomputable def lazyP : Fin 2 → Fin 2 → Fin 2 → ℝ :=
  fun s _ s' ↦ if s' = s then (3 / 4 : ℝ) else 1 / 4

/-- Definitional formula for `lazyP`. -/
lemma lazyP_def : lazyP = fun s _ s' : Fin 2 ↦ if s' = s then (3 / 4 : ℝ) else 1 / 4 := (rfl)

/-- Entrywise evaluation of `lazyP`. -/
@[simp, grind =]
lemma lazyP_apply (s a s' : Fin 2) :
    lazyP s a s' = if s' = s then (3 / 4 : ℝ) else 1 / 4 := (rfl)

/-- `lazyP` is a valid MDP transition kernel. -/
theorem isMDPTransitionKernel_lazyP : IsMDPTransitionKernel lazyP := by
  rw [isMDPTransitionKernel_iff]
  refine fun _ ↦ ⟨fun s s' ↦ by rw [lazyP_apply]; split_ifs <;> norm_num, fun s ↦ ?_⟩
  rw [Fin.sum_univ_two]
  fin_cases s <;> simp <;> norm_num

/-- The state-action Markov chain of `(lazyP, unifPi)` is irreducible. -/
theorem isIrreducible_stateActionTransition_lazyP :
    (stateActionTransition lazyP unifPi).IsIrreducible := by
  refine isIrreducible_of_pos_entries fun sa sa' ↦ ?_
  rw [stateActionTransition_apply, lazyP_apply, unifPi_apply]
  split_ifs <;> norm_num

/-- `unifRho` is the unique stationary distribution of `(lazyP, unifPi)`. -/
theorem stationaryDist_lazyP :
    stationaryDist isMDPTransitionKernel_lazyP isStochasticMatrix_unifPi
      isIrreducible_stateActionTransition_lazyP = unifRho := by
  have hstat : IsStationaryMeasure (stateActionTransition lazyP unifPi) unifRho := by
    ext sa
    simp only [Matrix.vecMul, dotProduct, stateActionTransition_apply, unifRho_apply,
      lazyP_apply, unifPi_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
    fin_cases sa <;> simp <;> norm_num
  rw [stationaryDist_def]
  exact ((isIrreducible_stateActionTransition_lazyP.isUnichain
    (isStochasticMatrix_stateActionTransition isMDPTransitionKernel_lazyP
      isStochasticMatrix_unifPi)).eq_stationary isProbDist_unifRho hstat).symm

/-- One-dimensional state-indicator feature `Φ((s, a), 0) = 1` if `s = 0` and `-1` if `s = 1`. -/
def stateFeature : Matrix (Fin 2 × Fin 2) (Fin 1) ℝ :=
  Matrix.of (fun (sa : Fin 2 × Fin 2) (_ : Fin 1) ↦ if sa.1 = 0 then 1 else -1)

/-- Definitional formula for `stateFeature`. -/
lemma stateFeature_def :
    stateFeature = Matrix.of (fun (sa : Fin 2 × Fin 2) (_ : Fin 1) ↦ if sa.1 = 0 then 1 else -1) :=
  (rfl)

/-- Entrywise evaluation of `stateFeature`. -/
@[simp, grind =]
lemma stateFeature_apply (sa : Fin 2 × Fin 2) (j : Fin 1) :
    stateFeature sa j = if sa.1 = 0 then 1 else -1 := (rfl)

/-- `stateFeature` is `L²(unifRho)`-orthonormal. -/
theorem isL2RhoOrthonormal_stateFeature : IsL2RhoOrthonormal unifRho stateFeature := by
  rw [isL2RhoOrthonormal_iff_l2RhoInner]
  intro i j
  fin_cases i
  fin_cases j
  simp [l2RhoInner_def, Fintype.sum_prod_type, Fin.sum_univ_two]
  norm_num

/-- Counterexample to the non-recursive Bellman equation print `ψ = φ + γ P_{π₀} φ`: for the lazy
ergodic MDP `(lazyP, unifPi)` at `γ = 1/2` and `L²(ρ)`-orthonormal feature `stateFeature`,
`successorFeatureMap` is strictly distinct from `stateFeature + (1/2) • (P_{π₀} * stateFeature)`. -/
theorem successorFeatureMap_lazyP_ne_nonrecursive_bellman :
    successorFeatureMap lazyP (1 / 2 : ℝ) unifPi stateFeature ≠
      stateFeature + (1 / 2 : ℝ) • (stateActionTransition lazyP unifPi * stateFeature) := by
  intro heq
  have hlap := congrFun (congrFun
    (laplacian_mul_successorFeatureMap isMDPTransitionKernel_lazyP
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      isStochasticMatrix_unifPi stateFeature) (0, 0)) 0
  rw [heq] at hlap
  simp only [Matrix.mul_apply, laplacian_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    stateActionTransition_apply, lazyP_apply, unifPi_apply, stateFeature_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two] at hlap
  norm_num at hlap

end BellmanEquationCounterexample

section UniformMDPReturnAnalysis

/-- Uniform two-state MDP transition kernel `P(s' | s, a) = 1/2` for all `s, a, s'`. -/
noncomputable def unifP : Fin 2 → Fin 2 → Fin 2 → ℝ :=
  fun _ _ _ ↦ (1 / 2 : ℝ)

/-- Definitional formula for `unifP`. -/
lemma unifP_def : unifP = fun _ _ _ : Fin 2 ↦ (1 / 2 : ℝ) := (rfl)

/-- Entrywise evaluation of `unifP`. -/
@[simp, grind =]
lemma unifP_apply (s a s' : Fin 2) : unifP s a s' = (1 / 2 : ℝ) := (rfl)

/-- `unifP` is a valid MDP transition kernel. -/
theorem isMDPTransitionKernel_unifP : IsMDPTransitionKernel unifP := by
  rw [isMDPTransitionKernel_iff]
  refine fun _ ↦ ⟨fun _ _ ↦ by norm_num, fun _ ↦ ?_⟩
  rw [Fin.sum_univ_two]
  simp only [unifP_apply]
  norm_num

/-- The state-action Markov chain of `(unifP, unifPi)` is irreducible. -/
theorem isIrreducible_stateActionTransition_unifP :
    (stateActionTransition unifP unifPi).IsIrreducible := by
  refine isIrreducible_of_pos_entries fun _ _ ↦ ?_
  rw [stateActionTransition_apply, unifP_apply, unifPi_apply]
  norm_num

/-- `unifRho` is the unique stationary distribution of `(unifP, unifPi)`. -/
theorem stationaryDist_unifP :
    stationaryDist isMDPTransitionKernel_unifP isStochasticMatrix_unifPi
      isIrreducible_stateActionTransition_unifP = unifRho := by
  have hstat : IsStationaryMeasure (stateActionTransition unifP unifPi) unifRho := by
    ext sa
    simp only [Matrix.vecMul, dotProduct, stateActionTransition_apply, unifRho_apply,
      unifP_apply, unifPi_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
    norm_num
  rw [stationaryDist_def]
  exact ((isIrreducible_stateActionTransition_unifP.isUnichain
    (isStochasticMatrix_stateActionTransition isMDPTransitionKernel_unifP
      isStochasticMatrix_unifPi)).eq_stationary isProbDist_unifRho hstat).symm

/-- One-dimensional action-indicator feature `Φ((s, a), 0) = 1` if `a = 0` and `-1` if `a = 1`. -/
def actionFeature : Matrix (Fin 2 × Fin 2) (Fin 1) ℝ :=
  Matrix.of (fun (sa : Fin 2 × Fin 2) (_ : Fin 1) ↦ if sa.2 = 0 then 1 else -1)

/-- Definitional formula for `actionFeature`. -/
lemma actionFeature_def :
    actionFeature = Matrix.of (fun (sa : Fin 2 × Fin 2) (_ : Fin 1) ↦ if sa.2 = 0 then 1 else -1) :=
  (rfl)

/-- Entrywise evaluation of `actionFeature`. -/
@[simp, grind =]
lemma actionFeature_apply (sa : Fin 2 × Fin 2) (j : Fin 1) :
    actionFeature sa j = if sa.2 = 0 then 1 else -1 := (rfl)

/-- `actionFeature` is `L²(unifRho)`-orthonormal. -/
theorem isL2RhoOrthonormal_actionFeature : IsL2RhoOrthonormal unifRho actionFeature := by
  rw [isL2RhoOrthonormal_iff_l2RhoInner]
  intro i j
  fin_cases i
  fin_cases j
  simp [l2RhoInner_def, Fintype.sum_prod_type, Fin.sum_univ_two]
  norm_num

/-- On `(unifP, unifPi, unifRho)`, the `L²(unifRho)`-projection of the constant reward `1` onto
`actionFeature` is identically zero. -/
theorem constFeatureProj_actionFeature : constFeatureProj unifRho actionFeature = 0 := by
  rw [constFeatureProj_def, l2RhoProjector_of_orthonormal isL2RhoOrthonormal_actionFeature]
  ext sa
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, diagRho_apply,
    unifRho_apply, actionFeature_apply, Pi.one_apply, Pi.zero_apply, Fin.sum_univ_one,
    Fintype.sum_prod_type, Fin.sum_univ_two, ite_mul, mul_ite, mul_zero]
  fin_cases sa <;> simp

private lemma qValue_actionFeature_eq (sa : Fin 2 × Fin 2) :
    qValue unifP (fun s a ↦ actionFeature (s, a) 0) (1 / 2 : ℝ) unifPi sa =
      actionFeature sa 0 := by
  have hval : valueFunction unifP (fun s a ↦ actionFeature (s, a) 0) (1 / 2 : ℝ) unifPi = 0 := by
    rw [valueFunction_def]
    symm
    refine eq_mdpPolicyValue_of_fixedPt isMDPTransitionKernel_unifP _ (by norm_num) (by norm_num)
      isStochasticMatrix_unifPi ?_
    ext s
    simp [mdpPolicyBellmanOp_apply, mdpPolicyCost_apply, Fin.sum_univ_two]
  rw [qValue_apply, hval]
  simp

/-- On `(unifP, unifPi, unifRho)` at `γ = 1/2`, the advantage trace
`Tr(Φᵀ A_{π₀} Φ)` of `actionFeature` equals `1`. -/
theorem trace_actionFeature_advantageKernel :
    (actionFeatureᵀ * advantageKernel unifP unifRho (1 / 2 : ℝ) unifPi * actionFeature).trace =
      1 := by
  have hquad : (actionFeatureᵀ * advantageKernel unifP unifRho (1 / 2 : ℝ) unifPi *
        actionFeature).trace =
      (fun sa ↦ actionFeature sa 0) ⬝ᵥ
        (advantageKernel unifP unifRho (1 / 2 : ℝ) unifPi *ᵥ fun sa ↦ actionFeature sa 0) := by
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_one, Matrix.mul_apply,
      Matrix.transpose_apply, dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hquad]
  have hcur : (fun sa : Fin 2 × Fin 2 ↦ actionFeature sa 0) =
      Function.uncurry (fun s a ↦ actionFeature (s, a) 0) := rfl
  rw [hcur, advantageKernel_quadratic_eq_l2RhoNormSq isMDPTransitionKernel_unifP unifRho
    (by norm_num) (by norm_num) isStochasticMatrix_unifPi]
  have hadv : advantageFunction unifP (fun s a ↦ actionFeature (s, a) 0) (1 / 2 : ℝ) unifPi =
      fun sa ↦ actionFeature sa 0 := by
    ext ⟨s, a⟩
    rw [advantageFunction_apply, qValue_actionFeature_eq,
      valueFunction_eq_sum_policy_mul_qValue isMDPTransitionKernel_unifP _
        (by norm_num) (by norm_num) isStochasticMatrix_unifPi s]
    simp_rw [qValue_actionFeature_eq]
    simp [Fin.sum_univ_two]
  rw [hadv, l2RhoNormSq_def, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, unifRho_apply, actionFeature_apply]
  norm_num

private noncomputable def actionWeight (r : Fin 2 × Fin 2 → ℝ) : ℝ :=
  (1 / 4 : ℝ) * (r (0, 0) - r (0, 1) + r (1, 0) - r (1, 1))

private lemma rsfWeight_actionFeature (r : Fin 2 × Fin 2 → ℝ) :
    rsfWeight unifRho actionFeature (Function.curry r) 0 = actionWeight r := by
  rw [rsfWeight_of_orthonormal isL2RhoOrthonormal_actionFeature, l2RhoInner_def]
  simp only [Function.uncurry_curry, unifRho_apply, actionFeature_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two]
  simp [actionWeight]
  ring

private lemma rsfQHat_actionFeature (r : Fin 2 × Fin 2 → ℝ) (sa : Fin 2 × Fin 2) :
    rsfQHat unifP unifRho (1 / 2 : ℝ) unifPi actionFeature (Function.curry r) sa =
      actionWeight r * actionFeature sa 0 := by
  rw [rsfQHat_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
    successorFeatureMap_apply, qValue_actionFeature_eq, rsfWeight_actionFeature, mul_comm]

private lemma sum_marginal_valueFunction_unifP {r' : Fin 2 → Fin 2 → ℝ}
    {π : Matrix (Fin 2) (Fin 2) ℝ} (hπ : IsStochasticMatrix π) :
    ∑ s : Fin 2, stationaryStateMarginal unifRho s * valueFunction unifP r' (1 / 2 : ℝ) π s =
      2 * ∑ s : Fin 2, stationaryStateMarginal unifRho s * mdpPolicyCost r' π s := by
  have hbell := fun s : Fin 2 ↦
    congr_fun (mdpPolicyBellmanOp_mdpPolicyValue isMDPTransitionKernel_unifP r'
      (γ := (1 / 2 : ℝ)) (by norm_num) (by norm_num) hπ) s
  have htrans : ∀ s s' : Fin 2, mdpPolicyTransitionMatrix unifP π s s' = (1 / 2 : ℝ) :=
      fun s s' ↦ by
    rw [mdpPolicyTransitionMatrix_apply]
    simp only [unifP_apply, ← Finset.mul_sum, hπ.row_sum s, mul_one]
  have h0 := hbell 0
  have h1 := hbell 1
  simp only [mdpPolicyBellmanOp_apply, htrans, Fin.sum_univ_two, ← valueFunction_def] at h0 h1
  simp only [Fin.sum_univ_two, stationaryStateMarginal_unifRho]
  linarith

private lemma regularizedReturn_unifP_ref (T : ℝ) (r : Fin 2 × Fin 2 → ℝ) :
    regularizedReturn unifP unifRho unifPi (1 / 2 : ℝ) T (Function.curry r) unifPi =
      (1 / 2 : ℝ) * (r (0, 0) + r (0, 1) + r (1, 0) + r (1, 1)) := by
  rw [regularizedReturn_ref, sum_marginal_valueFunction_unifP isStochasticMatrix_unifPi]
  simp only [Fin.sum_univ_two, stationaryStateMarginal_unifRho, mdpPolicyCost_apply,
    Function.curry_apply, unifPi_apply]
  ring

/-- Exact closed-form regularized return gain of `rsfPolicy` over `unifPi` on the uniform MDP for
every temperature `T > 0` and every reward vector `r`. -/
theorem regularizedReturn_rsfPolicy_sub_ref_unifP {T : ℝ} (hT : 0 < T) (r : Fin 2 × Fin 2 → ℝ) :
    regularizedReturn unifP unifRho unifPi (1 / 2 : ℝ) T (Function.curry r)
        (rsfPolicy unifP unifRho (1 / 2 : ℝ) T unifPi actionFeature (Function.curry r)) -
      regularizedReturn unifP unifRho unifPi (1 / 2 : ℝ) T (Function.curry r) unifPi =
      2 * T * Real.log ((Real.exp (rsfWeight unifRho actionFeature (Function.curry r) 0 / T) +
        Real.exp (-rsfWeight unifRho actionFeature (Function.curry r) 0 / T)) / 2) := by
  let qHat := rsfQHat unifP unifRho (1 / 2 : ℝ) unifPi actionFeature (Function.curry r)
  let π := boltzmannPolicy unifPi T qHat
  have hpi_eq : rsfPolicy unifP unifRho (1 / 2 : ℝ) T unifPi actionFeature (Function.curry r) = π :=
    rsfPolicy_def unifP unifRho (1 / 2 : ℝ) T unifPi actionFeature (Function.curry r)
  rw [hpi_eq]
  have hπ : IsStochasticMatrix π :=
    isStochasticMatrix_boltzmannPolicy isStochasticMatrix_unifPi T qHat
  have hπ_s : ∀ s a : Fin 2, π s a = π 0 a := fun s a ↦ by
    simp only [π, boltzmannPolicy_apply, boltzmannPartition_apply, unifPi_apply,
      qHat, rsfQHat_actionFeature, actionFeature_apply]
  have hπ_row : π 0 0 + π 0 1 = 1 := by
    simpa [Fin.sum_univ_two] using hπ.row_sum 0
  have hG_rsf : regularizedReturn unifP unifRho unifPi (1 / 2 : ℝ) T (Function.curry r) π =
      2 * ∑ s : Fin 2, stationaryStateMarginal unifRho s *
        mdpPolicyCost (regularizedReward unifPi T (Function.curry r) π) π s := by
    rw [regularizedReturn_def, sum_marginal_valueFunction_unifP hπ]
  have hG_ref : regularizedReturn unifP unifRho unifPi (1 / 2 : ℝ) T (Function.curry r) unifPi =
      2 * ∑ s : Fin 2, stationaryStateMarginal unifRho s *
        mdpPolicyCost (Function.curry r) unifPi s := by
    rw [regularizedReturn_ref, sum_marginal_valueFunction_unifP isStochasticMatrix_unifPi]
  have hdiff_cost : regularizedReturn unifP unifRho unifPi (1 / 2 : ℝ) T (Function.curry r) π -
      regularizedReturn unifP unifRho unifPi (1 / 2 : ℝ) T (Function.curry r) unifPi =
      (∑ s : Fin 2, ∑ a : Fin 2, (π s a - unifPi s a) * r (s, a)) -
        ∑ s : Fin 2, klPenalty unifPi T π s := by
    rw [hG_rsf, hG_ref]
    simp only [Fin.sum_univ_two, stationaryStateMarginal_unifRho, mdpPolicyCost_apply,
      regularizedReward_apply, Function.curry_apply, sub_mul, Finset.sum_sub_distrib,
      hπ_s 1 0, hπ_s 1 1, unifPi_apply]
    have hk0 : klPenalty unifPi T π 0 * π 0 0 + klPenalty unifPi T π 0 * π 0 1 =
        klPenalty unifPi T π 0 := by
      linear_combination klPenalty unifPi T π 0 * hπ_row
    have hk1 : klPenalty unifPi T π 1 * π 0 0 + klPenalty unifPi T π 1 * π 0 1 =
        klPenalty unifPi T π 1 := by
      linear_combination klPenalty unifPi T π 1 * hπ_row
    linarith
  have hr_eq : (∑ s : Fin 2, ∑ a : Fin 2, (π s a - unifPi s a) * r (s, a)) =
      ∑ s : Fin 2, ∑ a : Fin 2, π s a * qHat (s, a) := by
    simp only [Fin.sum_univ_two, hπ_s 1 0, hπ_s 1 1, unifPi_apply, qHat, rsfQHat_actionFeature,
      actionFeature_apply, actionWeight]
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero, mul_one, mul_neg]
    have h0 : π 0 0 - 1 / 2 = (π 0 0 - π 0 1) / 2 := by linarith
    have h1 : π 0 1 - 1 / 2 = -(π 0 0 - π 0 1) / 2 := by linarith
    rw [h0, h1]
    ring
  have hgibbs := fun s : Fin 2 ↦
    gibbs_variational_boltzmannPolicy isStochasticMatrix_unifPi hT qHat s
  have hZ : ∀ s : Fin 2, boltzmannPartition unifPi T qHat s =
      (Real.exp (actionWeight r / T) + Real.exp (-actionWeight r / T)) / 2 := fun s ↦ by
    simp only [boltzmannPartition_apply, Fin.sum_univ_two, unifPi_apply, qHat,
      rsfQHat_actionFeature, actionFeature_apply]
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero, mul_one, mul_neg, neg_div]
    ring
  rw [hdiff_cost, hr_eq, ← Finset.sum_sub_distrib]
  have hsum_eq : ∑ s : Fin 2, ((∑ a : Fin 2, π s a * qHat (s, a)) - klPenalty unifPi T π s) =
      ∑ s : Fin 2, T * Real.log (boltzmannPartition unifPi T qHat s) := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    exact hgibbs s
  rw [hsum_eq, Fin.sum_univ_two, hZ 0, hZ 1, rsfWeight_actionFeature]
  ring

private noncomputable def gainFn (T z : ℝ) : ℝ :=
  2 * T * Real.log ((Real.exp (z / T) + Real.exp (-z / T)) / 2)

private noncomputable def remFn (T z : ℝ) : ℝ :=
  z ^ 2 / T - gainFn T z

private lemma nonneg_of_deriv_nonneg {g g' : ℝ → ℝ} {u : ℝ} (hu : 0 ≤ u) (hg0 : g 0 = 0)
    (hderiv : ∀ t, HasDerivAt g (g' t) t) (hnonneg : ∀ t ∈ Set.Icc 0 u, 0 ≤ g' t) :
    0 ≤ g u := by
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 u)
    (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hderiv t).hasDerivWithinAt) fun t ht ↦ hnonneg t (interior_subset ht)
  linarith [hmono (Set.left_mem_Icc.mpr hu) (Set.right_mem_Icc.mpr hu) hu]

private lemma log_half_exp_add_neg_nonneg (u : ℝ) :
    0 ≤ Real.log ((Real.exp u + Real.exp (-u)) / 2) := by
  refine Real.log_nonneg ?_
  have hsq : 0 ≤ (Real.exp (u / 2) - Real.exp (-(u / 2))) ^ 2 := sq_nonneg _
  have hexp : Real.exp u + Real.exp (-u) - 2 = (Real.exp (u / 2) - Real.exp (-(u / 2))) ^ 2 := by
    rw [sub_sq, sq, sq, mul_assoc 2, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    have h1 : u / 2 + u / 2 = u := by ring
    have h2 : u / 2 + -(u / 2) = 0 := by ring
    have h3 : -(u / 2) + -(u / 2) = -u := by ring
    rw [h1, h2, h3, Real.exp_zero]
    ring
  linarith

private lemma log_half_exp_add_neg_le_sq_div_two (u : ℝ) :
    Real.log ((Real.exp u + Real.exp (-u)) / 2) ≤ u ^ 2 / 2 := by
  have hnonneg : ∀ v : ℝ, 0 ≤ v →
      Real.log ((Real.exp v + Real.exp (-v)) / 2) ≤ v ^ 2 / 2 := fun v hv ↦ by
    let g : ℝ → ℝ := fun t ↦ (Real.exp t + Real.exp (-t)) * t - (Real.exp t - Real.exp (-t))
    have hg_deriv : ∀ t, HasDerivAt g (t * (Real.exp t - Real.exp (-t))) t := fun t ↦ by
      have hexp1 : HasDerivAt (fun x : ℝ ↦ Real.exp x) (Real.exp t) t := Real.hasDerivAt_exp t
      have hexp2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-t)) t :=
        ((hasDerivAt_neg t).exp).congr_deriv (by ring)
      exact (((hexp1.add hexp2).mul (hasDerivAt_id' t)).sub (hexp1.sub hexp2)).congr_deriv (by
        dsimp; ring)
    have hg_nonneg : ∀ t, 0 ≤ t → 0 ≤ g t := fun t ht ↦
      nonneg_of_deriv_nonneg ht (by simp [g]) hg_deriv fun s hs ↦
        mul_nonneg hs.1 (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith [hs.1])))
    let f : ℝ → ℝ := fun t ↦ t ^ 2 / 2 - Real.log ((Real.exp t + Real.exp (-t)) / 2)
    have hf_deriv : ∀ t, HasDerivAt f
        (t - (Real.exp t - Real.exp (-t)) / (Real.exp t + Real.exp (-t))) t := fun t ↦ by
      have hpos : 0 < (Real.exp t + Real.exp (-t)) / 2 := by positivity
      have hexp1 : HasDerivAt (fun x : ℝ ↦ Real.exp x) (Real.exp t) t := Real.hasDerivAt_exp t
      have hexp2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-t)) t :=
        ((hasDerivAt_neg t).exp).congr_deriv (by ring)
      have hhalf : HasDerivAt (fun x ↦ (Real.exp x + Real.exp (-x)) / 2)
          ((Real.exp t - Real.exp (-t)) / 2) t :=
        ((hexp1.add hexp2).div_const 2).congr_deriv (by ring)
      have hlog := hhalf.log hpos.ne'
      have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) t t := by
        simpa using ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring)
      refine (hsq.sub hlog).congr_deriv ?_
      have hne : Real.exp t + Real.exp (-t) ≠ 0 := by positivity
      field_simp [hne]
    have hf_nonneg : 0 ≤ f v := nonneg_of_deriv_nonneg hv (by simp [f]) hf_deriv fun t ht ↦ by
      have hpos : 0 < Real.exp t + Real.exp (-t) := by positivity
      rw [sub_nonneg, div_le_iff₀ hpos]
      have hgt := hg_nonneg t ht.1
      dsimp only [g] at hgt
      linarith
    dsimp only [f] at hf_nonneg
    linarith
  rcases le_total 0 u with hu | hu
  · exact hnonneg u hu
  · have h := hnonneg (-u) (neg_nonneg.mpr hu)
    simpa [add_comm, neg_sq] using h

private lemma gainFn_nonneg {T : ℝ} (hT : 0 < T) (z : ℝ) : 0 ≤ gainFn T z := by
  dsimp only [gainFn]
  rw [neg_div]
  exact mul_nonneg (by positivity) (log_half_exp_add_neg_nonneg (z / T))

private lemma gainFn_le {T : ℝ} (hT : 0 < T) (z : ℝ) : gainFn T z ≤ z ^ 2 / T := by
  dsimp only [gainFn]
  rw [neg_div]
  calc 2 * T * Real.log ((Real.exp (z / T) + Real.exp (-(z / T))) / 2)
      ≤ 2 * T * ((z / T) ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left (log_half_exp_add_neg_le_sq_div_two (z / T)) (by positivity)
    _ = z ^ 2 / T := by field_simp [hT.ne']

private lemma remFn_nonneg {T : ℝ} (hT : 0 < T) (z : ℝ) : 0 ≤ remFn T z :=
  sub_nonneg.mpr (gainFn_le hT z)

private lemma continuous_gainFn (T : ℝ) : Continuous (gainFn T) := by
  refine Continuous.mul continuous_const (Continuous.log ?_ fun z ↦ by positivity)
  exact ((Real.continuous_exp.comp (continuous_id.div_const T)).add
    (Real.continuous_exp.comp (continuous_id.neg.div_const T))).div_const 2

private lemma continuous_remFn (T : ℝ) : Continuous (remFn T) :=
  ((continuous_pow 2).div_const T).sub (continuous_gainFn T)

private lemma integrable_eval_of_integrable_norm_sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (eval : Ω → Fin 2 × Fin 2 → ℝ)
    (hmeas : ∀ sa, AEStronglyMeasurable (fun ω ↦ eval ω sa) μ)
    (hnorm2 : Integrable (fun ω ↦ ‖eval ω‖ ^ 2) μ) (sa : Fin 2 × Fin 2) :
    Integrable (fun ω ↦ eval ω sa) μ := by
  refine ((integrable_const (1 : ℝ)).add hnorm2).mono' (hmeas sa)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hle : ‖eval ω sa‖ ≤ ‖eval ω‖ := norm_le_pi_norm (eval ω) sa
  dsimp only [Pi.add_apply]
  nlinarith [sq_nonneg (‖eval ω‖ - 1), norm_nonneg (eval ω sa)]

private lemma integral_actionWeight_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (eval : Ω → Fin 2 × Fin 2 → ℝ) (c d : ℝ)
    (hint : ∀ i j : Fin 2 × Fin 2, Integrable (fun ω ↦ eval ω i * eval ω j) μ)
    (hmom : ∀ i j : Fin 2 × Fin 2, ∫ ω, eval ω i * eval ω j ∂μ = c * diagRhoInv unifRho i j + d) :
    ∫ ω, actionWeight (eval ω) ^ 2 ∂μ = c := by
  let g : Fin 2 × Fin 2 → ℝ := fun sa ↦ if sa.2 = 0 then 1 else -1
  have hcongr : (fun ω ↦ actionWeight (eval ω) ^ 2) = fun ω ↦
      (1 / 16 : ℝ) * ∑ i : Fin 2 × Fin 2, ∑ j : Fin 2 × Fin 2,
        (g i * g j) * (eval ω i * eval ω j) := by
    ext ω
    simp only [actionWeight, g, Fintype.sum_prod_type, Fin.sum_univ_two]
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero]
    ring
  have hint_inner : ∀ i : Fin 2 × Fin 2, Integrable
      (fun ω ↦ ∑ j : Fin 2 × Fin 2, (g i * g j) * (eval ω i * eval ω j)) μ := fun i ↦
    integrable_finsetSum Finset.univ fun j _ ↦ (hint i j).const_mul _
  rw [hcongr, integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hint_inner i]
  have hsum_eval : ∑ i : Fin 2 × Fin 2, ∫ ω,
        (∑ j : Fin 2 × Fin 2, (g i * g j) * (eval ω i * eval ω j)) ∂μ =
      ∑ i : Fin 2 × Fin 2, ∑ j : Fin 2 × Fin 2,
        (g i * g j) * (c * diagRhoInv unifRho i j + d) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun j _ ↦ (hint i j).const_mul _]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul, hmom i j]
  rw [hsum_eval]
  simp only [g, diagRhoInv_apply, unifRho_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [Fin.isValue, Prod.mk.injEq, one_ne_zero, zero_ne_one, and_self, and_false,
    false_and, ↓reduceIte]
  ring

private lemma integral_rsfPolicy_sub_ref_eq_integral_gainFn {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (eval : Ω → Fin 2 × Fin 2 → ℝ)
    (hint_eval : ∀ sa, Integrable (fun ω ↦ eval ω sa) μ)
    (hint_zsq : Integrable (fun ω ↦ actionWeight (eval ω) ^ 2) μ)
    {T : ℝ} (hT : 0 < T) :
    Integrable (fun ω ↦ gainFn T (actionWeight (eval ω))) μ ∧
      (∫ ω, regularizedReturn unifP unifRho unifPi (1 / 2 : ℝ) T (Function.curry (eval ω))
          (rsfPolicy unifP unifRho (1 / 2 : ℝ) T unifPi actionFeature
            (Function.curry (eval ω))) ∂μ) -
        (∫ ω, regularizedReturn unifP unifRho unifPi (1 / 2 : ℝ) T (Function.curry (eval ω))
          unifPi ∂μ) = ∫ ω, gainFn T (actionWeight (eval ω)) ∂μ := by
  have hint_ref : Integrable (fun ω ↦
      regularizedReturn unifP unifRho unifPi (1 / 2 : ℝ) T (Function.curry (eval ω)) unifPi) μ := by
    have hcongr : (fun ω ↦
        regularizedReturn unifP unifRho unifPi (1 / 2 : ℝ) T (Function.curry (eval ω)) unifPi) =
        fun ω ↦ (1 / 2 : ℝ) *
          (eval ω (0, 0) + eval ω (0, 1) + eval ω (1, 0) + eval ω (1, 1)) := by
      ext ω; exact regularizedReturn_unifP_ref T (eval ω)
    rw [hcongr]
    exact (((((hint_eval (0, 0)).add (hint_eval (0, 1))).add (hint_eval (1, 0))).add
      (hint_eval (1, 1))).const_mul (1 / 2 : ℝ))
  have hmeas_z : AEStronglyMeasurable (fun ω ↦ actionWeight (eval ω)) μ := by
    have hsum : (fun ω ↦ actionWeight (eval ω)) = fun ω ↦
        (1 / 4 : ℝ) * (eval ω (0, 0) - eval ω (0, 1) + eval ω (1, 0) - eval ω (1, 1)) := rfl
    rw [hsum]
    exact ((((hint_eval (0, 0)).aestronglyMeasurable.sub
      (hint_eval (0, 1)).aestronglyMeasurable).add
      (hint_eval (1, 0)).aestronglyMeasurable).sub
      (hint_eval (1, 1)).aestronglyMeasurable).const_mul (1 / 4 : ℝ)
  have hint_gain : Integrable (fun ω ↦ gainFn T (actionWeight (eval ω))) μ := by
    refine (hint_zsq.div_const T).mono' ((continuous_gainFn T).comp_aestronglyMeasurable hmeas_z)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (gainFn_nonneg hT _)]
    exact gainFn_le hT _
  have hcongr_rsf : (fun ω ↦ regularizedReturn unifP unifRho unifPi (1 / 2 : ℝ) T
        (Function.curry (eval ω))
        (rsfPolicy unifP unifRho (1 / 2 : ℝ) T unifPi actionFeature
          (Function.curry (eval ω)))) =
      fun ω ↦ regularizedReturn unifP unifRho unifPi (1 / 2 : ℝ) T
          (Function.curry (eval ω)) unifPi +
        gainFn T (actionWeight (eval ω)) := by
    ext ω
    have h := regularizedReturn_rsfPolicy_sub_ref_unifP hT (eval ω)
    rw [rsfWeight_actionFeature] at h
    exact eq_add_of_sub_eq' h
  have hint_rsf : Integrable (fun ω ↦ regularizedReturn unifP unifRho unifPi (1 / 2 : ℝ) T
      (Function.curry (eval ω))
      (rsfPolicy unifP unifRho (1 / 2 : ℝ) T unifPi actionFeature
        (Function.curry (eval ω)))) μ := by
    rw [hcongr_rsf]
    exact hint_ref.add hint_gain
  refine ⟨hint_gain, ?_⟩
  rw [← integral_sub hint_rsf hint_ref]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
    have h := congrFun hcongr_rsf ω
    linarith)

end UniformMDPReturnAnalysis

section OmittedHalfFactorCounterexamples

private lemma integrable_actionWeight_sq_of_norm_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (eval : Ω → Fin 2 × Fin 2 → ℝ) (hmeas : ∀ sa, AEStronglyMeasurable (fun ω ↦ eval ω sa) μ)
    (hnorm2 : Integrable (fun ω ↦ ‖eval ω‖ ^ 2) μ) :
    Integrable (fun ω ↦ actionWeight (eval ω) ^ 2) μ := by
  have hmeas_z : AEStronglyMeasurable (fun ω ↦ actionWeight (eval ω)) μ := by
    have hsum : (fun ω ↦ actionWeight (eval ω)) = fun ω ↦
        (1 / 4 : ℝ) * (eval ω (0, 0) - eval ω (0, 1) + eval ω (1, 0) - eval ω (1, 1)) := rfl
    rw [hsum]
    exact ((((hmeas (0, 0)).sub (hmeas (0, 1))).add (hmeas (1, 0))).sub
      (hmeas (1, 1))).const_mul (1 / 4 : ℝ)
  refine hnorm2.mono' (hmeas_z.pow 2) (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have h1 : |eval ω (0, 0)| ≤ ‖eval ω‖ := by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (eval ω) (0, 0)
  have h2 : |eval ω (0, 1)| ≤ ‖eval ω‖ := by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (eval ω) (0, 1)
  have h3 : |eval ω (1, 0)| ≤ ‖eval ω‖ := by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (eval ω) (1, 0)
  have h4 : |eval ω (1, 1)| ≤ ‖eval ω‖ := by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (eval ω) (1, 1)
  have hz_abs : |actionWeight (eval ω)| ≤ ‖eval ω‖ := by
    have htri : |eval ω (0, 0) - eval ω (0, 1) + eval ω (1, 0) - eval ω (1, 1)| ≤
        |eval ω (0, 0)| + |eval ω (0, 1)| + |eval ω (1, 0)| + |eval ω (1, 1)| := by
      calc |eval ω (0, 0) - eval ω (0, 1) + eval ω (1, 0) - eval ω (1, 1)|
          ≤ |eval ω (0, 0) - eval ω (0, 1) + eval ω (1, 0)| + |eval ω (1, 1)| := abs_sub _ _
        _ ≤ (|eval ω (0, 0) - eval ω (0, 1)| + |eval ω (1, 0)|) + |eval ω (1, 1)| :=
            add_le_add (abs_add_le _ _) le_rfl
        _ ≤ (|eval ω (0, 0)| + |eval ω (0, 1)| + |eval ω (1, 0)|) + |eval ω (1, 1)| := by
            gcongr; exact abs_sub _ _
    rw [actionWeight, abs_mul, abs_of_nonneg (by norm_num)]
    linarith
  simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hz_abs 2

private lemma not_isBigO_omittedHalfFactor_of_moments {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (eval : Ω → Fin 2 × Fin 2 → ℝ)
    (hint_eval : ∀ sa, Integrable (fun ω ↦ eval ω sa) μ)
    (hint_zsq : Integrable (fun ω ↦ actionWeight (eval ω) ^ 2) μ)
    (hzsq : ∫ ω, actionWeight (eval ω) ^ 2 ∂μ = 1) (errTerm : ℝ → ℝ)
    (herr : ∀ T > 0, errTerm T = 2 / T) :
    ¬ ((fun T : ℝ ↦
        (∫ ω, regularizedReturn unifP unifRho unifPi (1 / 2 : ℝ) T (Function.curry (eval ω))
          (rsfPolicy unifP unifRho (1 / 2 : ℝ) T unifPi actionFeature
            (Function.curry (eval ω))) ∂μ) -
        ((∫ ω, regularizedReturn unifP unifRho unifPi (1 / 2 : ℝ) T (Function.curry (eval ω))
          unifPi ∂μ) + errTerm T)) =O[atTop] (fun T : ℝ ↦ 1 / T ^ 2)) := by
  refine not_isBigO_inv_sq_of_inv_le ⟨1, zero_lt_one, fun T hT1 ↦ ?_⟩
  have hT : 0 < T := by linarith
  obtain ⟨hint_gain, hdiff_int⟩ :=
    integral_rsfPolicy_sub_ref_eq_integral_gainFn eval hint_eval hint_zsq hT
  have hgain_int_le : ∫ ω, gainFn T (actionWeight (eval ω)) ∂μ ≤ 1 / T := by
    calc ∫ ω, gainFn T (actionWeight (eval ω)) ∂μ ≤ ∫ ω, actionWeight (eval ω) ^ 2 / T ∂μ :=
          integral_mono hint_gain (hint_zsq.div_const T) fun ω ↦ gainFn_le hT _
      _ = (∫ ω, actionWeight (eval ω) ^ 2 ∂μ) / T := integral_div T _
      _ = 1 / T := by rw [hzsq]
  rw [herr T hT]
  have hsub_le : (∫ ω, regularizedReturn unifP unifRho unifPi (1 / 2 : ℝ) T
        (Function.curry (eval ω))
        (rsfPolicy unifP unifRho (1 / 2 : ℝ) T unifPi actionFeature (Function.curry (eval ω))) ∂μ) -
      ((∫ ω, regularizedReturn unifP unifRho unifPi (1 / 2 : ℝ) T (Function.curry (eval ω))
        unifPi ∂μ) + 2 / T) ≤ -(1 / T) := by
    have htwo : 2 / T = 2 * (1 / T) := by ring
    linarith [hdiff_int, hgain_int_le, htwo]
  exact le_abs.mpr (Or.inr (by linarith))

/-- Counterexample to the omitted `1/2` factor in `thm:featurereturn` for the Gaussian reward
model on `(unifP, unifPi, unifRho)` at `γ = 1/2`. -/
theorem not_isBigO_gaussianReward_omittedHalfFactor :
    ¬ ((fun T : ℝ ↦
        (∫ r : EuclideanSpace ℝ (Fin 2 × Fin 2),
          regularizedReturn unifP unifRho unifPi (1 / 2 : ℝ) T
            (Function.curry (r : Fin 2 × Fin 2 → ℝ))
            (rsfPolicy unifP unifRho (1 / 2 : ℝ) T unifPi actionFeature
              (Function.curry (r : Fin 2 × Fin 2 → ℝ)))
          ∂(gaussianRewardMeasure unifRho)) -
        ((∫ r : EuclideanSpace ℝ (Fin 2 × Fin 2),
          regularizedReturn unifP unifRho unifPi (1 / 2 : ℝ) T
            (Function.curry (r : Fin 2 × Fin 2 → ℝ)) unifPi
          ∂(gaussianRewardMeasure unifRho)) +
          (1 / (T * (1 - (1 / 2 : ℝ)))) *
            (actionFeatureᵀ * advantageKernel unifP unifRho (1 / 2 : ℝ) unifPi *
              actionFeature).trace))
      =O[atTop] (fun T : ℝ ↦ 1 / T ^ 2)) := by
  have herr : ∀ T > 0, (1 / (T * (1 - (1 / 2 : ℝ)))) *
      (actionFeatureᵀ * advantageKernel unifP unifRho (1 / 2 : ℝ) unifPi * actionFeature).trace =
      2 / T := fun T _ ↦ by
    rw [trace_actionFeature_advantageKernel]
    ring
  refine not_isBigO_omittedHalfFactor_of_moments
    (μ := gaussianRewardMeasure unifRho)
    (fun r : EuclideanSpace ℝ (Fin 2 × Fin 2) ↦ (r : Fin 2 × Fin 2 → ℝ))
    (fun sa ↦ integrable_eval_gaussianRewardMeasure unifRho sa)
    (integrable_actionWeight_sq_of_norm_sq _
      (fun sa ↦ (integrable_eval_gaussianRewardMeasure unifRho sa).aestronglyMeasurable)
      (integrable_norm_sq_gaussianRewardMeasure unifRho))
    (integral_actionWeight_sq _ 1 0
      (fun i j ↦ integrable_mul_eval_gaussianRewardMeasure unifRho i j)
      (fun i j ↦ by
        rw [one_mul, add_zero]
        exact gaussianReward_secondMoment_apply unifRho_pos i j))
    _ herr

/-- Counterexample to the omitted `1/2` factor in `thm:featurereturn` for the goal-reaching reward
model on `(unifP, unifPi, unifRho)` at `γ = 1/2`. -/
theorem not_isBigO_goalReward_omittedHalfFactor :
    ¬ ((fun T : ℝ ↦
        (∫ r : Fin 2 × Fin 2 → ℝ,
          regularizedReturn unifP unifRho unifPi (1 / 2 : ℝ) T (Function.curry r)
            (rsfPolicy unifP unifRho (1 / 2 : ℝ) T unifPi actionFeature (Function.curry r))
          ∂(goalRewardMeasure unifRho)) -
        ((∫ r : Fin 2 × Fin 2 → ℝ,
          regularizedReturn unifP unifRho unifPi (1 / 2 : ℝ) T (Function.curry r) unifPi
          ∂(goalRewardMeasure unifRho)) +
          (1 / (T * (1 - (1 / 2 : ℝ)))) *
            (actionFeatureᵀ * advantageKernel unifP unifRho (1 / 2 : ℝ) unifPi *
              actionFeature).trace))
      =O[atTop] (fun T : ℝ ↦ 1 / T ^ 2)) := by
  have herr : ∀ T > 0, (1 / (T * (1 - (1 / 2 : ℝ)))) *
      (actionFeatureᵀ * advantageKernel unifP unifRho (1 / 2 : ℝ) unifPi * actionFeature).trace =
      2 / T := fun T _ ↦ by
    rw [trace_actionFeature_advantageKernel]
    ring
  refine not_isBigO_omittedHalfFactor_of_moments
    (μ := goalRewardMeasure unifRho)
    (fun r : Fin 2 × Fin 2 → ℝ ↦ r)
    (fun sa ↦ integrable_goalRewardMeasure unifRho _)
    (integrable_goalRewardMeasure unifRho _)
    (integral_actionWeight_sq _ 1 0
      (fun i j ↦ integrable_goalRewardMeasure unifRho _)
      (fun i j ↦ by
        rw [one_mul, add_zero]
        exact goalReward_secondMoment_apply unifRho_pos i j))
    _ herr

/-- Counterexample to the omitted `1/2` factor in `thm:featurereturn` for the scattered reward
model with intensity `κ = 1` and unit Dirac weight `Measure.dirac 1` on
`(unifP, unifPi, unifRho)` at `γ = 1/2`. -/
theorem not_isBigO_scatteredReward_dirac_omittedHalfFactor :
    ¬ ((fun T : ℝ ↦
        (∫ r : Fin 2 × Fin 2 → ℝ,
          regularizedReturn unifP unifRho unifPi (1 / 2 : ℝ) T (Function.curry r)
            (rsfPolicy unifP unifRho (1 / 2 : ℝ) T unifPi actionFeature (Function.curry r))
          ∂(scatteredRewardMeasure unifRho 1 (Measure.dirac (1 : ℝ)))) -
        ((∫ r : Fin 2 × Fin 2 → ℝ,
          regularizedReturn unifP unifRho unifPi (1 / 2 : ℝ) T (Function.curry r) unifPi
          ∂(scatteredRewardMeasure unifRho 1 (Measure.dirac (1 : ℝ)))) +
          (1 / (T * (1 - (1 / 2 : ℝ)))) *
            ((1 : ℝ) * (weightMean (Measure.dirac (1 : ℝ)) ^ 2 +
                weightVar (Measure.dirac (1 : ℝ))) *
              (actionFeatureᵀ * advantageKernel unifP unifRho (1 / 2 : ℝ) unifPi *
                actionFeature).trace -
              ((1 : ℝ) * weightMean (Measure.dirac (1 : ℝ))) ^ 2 *
                (constFeatureProj unifRho actionFeature ⬝ᵥ
                  (advantageKernel unifP unifRho (1 / 2 : ℝ) unifPi *ᵥ
                    constFeatureProj unifRho actionFeature)))))
      =O[atTop] (fun T : ℝ ↦ 1 / T ^ 2)) := by
  let μ := scatteredRewardMeasure unifRho 1 (Measure.dirac (1 : ℝ))
  have : IsProbabilityMeasure μ :=
    isProbabilityMeasure_scatteredRewardMeasure isProbDist_unifRho 1 (Measure.dirac (1 : ℝ))
  have hpw2 : Integrable (fun w : ℝ ↦ w ^ 2) (Measure.dirac (1 : ℝ)) :=
    integrable_dirac (by simp)
  have hmean : weightMean (Measure.dirac (1 : ℝ)) = 1 := by
    rw [weightMean_def, integral_dirac]
  have hvar : weightVar (Measure.dirac (1 : ℝ)) = 0 := by
    rw [weightVar_def, hmean, integral_dirac]; norm_num
  have herr : ∀ T > 0, (1 / (T * (1 - (1 / 2 : ℝ)))) *
      ((1 : ℝ) * (weightMean (Measure.dirac (1 : ℝ)) ^ 2 +
          weightVar (Measure.dirac (1 : ℝ))) *
        (actionFeatureᵀ * advantageKernel unifP unifRho (1 / 2 : ℝ) unifPi *
          actionFeature).trace -
        ((1 : ℝ) * weightMean (Measure.dirac (1 : ℝ))) ^ 2 *
          (constFeatureProj unifRho actionFeature ⬝ᵥ
            (advantageKernel unifP unifRho (1 / 2 : ℝ) unifPi *ᵥ
              constFeatureProj unifRho actionFeature))) = 2 / T := fun T _ ↦ by
    rw [hmean, hvar, trace_actionFeature_advantageKernel, constFeatureProj_actionFeature,
      Matrix.mulVec_zero, zero_dotProduct, mul_zero, sub_zero]
    ring
  have hnorm2 : Integrable (fun r : Fin 2 × Fin 2 → ℝ ↦ ‖r‖ ^ 2) μ :=
    integrable_norm_sq_scatteredRewardMeasure isProbDist_unifRho 1 hpw2
  have hmeas : ∀ sa : Fin 2 × Fin 2, AEStronglyMeasurable (fun r : Fin 2 × Fin 2 → ℝ ↦ r sa) μ :=
    fun sa ↦ (continuous_apply sa).aestronglyMeasurable
  refine not_isBigO_omittedHalfFactor_of_moments (μ := μ)
    (fun r : Fin 2 × Fin 2 → ℝ ↦ r)
    (fun sa ↦ integrable_eval_of_integrable_norm_sq _ hmeas hnorm2 sa)
    (integrable_actionWeight_sq_of_norm_sq _ hmeas hnorm2)
    (integral_actionWeight_sq _ 1 1
      (fun i j ↦ integrable_mul_eval_scatteredRewardMeasure isProbDist_unifRho 1 hpw2 i j)
      (fun i j ↦ by
        have hm := scatteredReward_secondMoment_apply isProbDist_unifRho unifRho_pos 1 hpw2 i j
        simpa [hmean, hvar] using hm))
    _ herr

end OmittedHalfFactorCounterexamples

section ScatteredThirdMomentSharpness

/-- Discrete heavy-tailed probability measure on `ℝ` supported on `{3^m : m ∈ ℕ}` with weights
`(15 / 16) * (1 / 16)^m`: it has finite mean and finite variance, yet infinite third moment. -/
noncomputable def heavyWeightMeasure : Measure ℝ :=
  Measure.sum fun m : ℕ ↦
    ENNReal.ofReal ((15 / 16 : ℝ) * (1 / 16 : ℝ) ^ m) • Measure.dirac ((3 : ℝ) ^ m)

/-- Definitional formula for `heavyWeightMeasure`. -/
lemma heavyWeightMeasure_def :
    heavyWeightMeasure =
      Measure.sum fun m : ℕ ↦
        ENNReal.ofReal ((15 / 16 : ℝ) * (1 / 16 : ℝ) ^ m) • Measure.dirac ((3 : ℝ) ^ m) := (rfl)

/-- `heavyWeightMeasure` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_heavyWeightMeasure : IsProbabilityMeasure heavyWeightMeasure := by
  refine ⟨?_⟩
  rw [heavyWeightMeasure_def, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
    Pi.one_apply, smul_eq_mul, mul_one]
  have hgeom : HasSum (fun m : ℕ ↦ (1 / 16 : ℝ) ^ m) (1 - (1 / 16 : ℝ))⁻¹ :=
    hasSum_geometric_of_lt_one (by norm_num) (by norm_num)
  have hsum : HasSum (fun m : ℕ ↦ (15 / 16 : ℝ) * (1 / 16 : ℝ) ^ m) 1 := by
    have hm := hgeom.mul_left (15 / 16 : ℝ)
    norm_num at hm
    exact hm
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ by positivity) hsum.summable, hsum.tsum_eq,
    ENNReal.ofReal_one]

/-- `heavyWeightMeasure` has finite second moment (`E[w²] < ∞`), hence finite mean and variance. -/
theorem integrable_sq_heavyWeightMeasure :
    Integrable (fun w : ℝ ↦ w ^ 2) heavyWeightMeasure := by
  rw [heavyWeightMeasure_def]
  refine integrable_sum_measure
    (fun m ↦ (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top) ?_
  have hcongr : (fun m : ℕ ↦ ∫ w, ‖w ^ 2‖ ∂(ENNReal.ofReal ((15 / 16 : ℝ) * (1 / 16 : ℝ) ^ m) •
        Measure.dirac ((3 : ℝ) ^ m))) =
      fun m : ℕ ↦ (15 / 16 : ℝ) * (9 / 16 : ℝ) ^ m := by
    ext m
    rw [integral_smul_measure, integral_dirac, smul_eq_mul,
      ENNReal.toReal_ofReal (by positivity), Real.norm_of_nonneg (sq_nonneg _)]
    have hpow : ((3 : ℝ) ^ m) ^ 2 = (9 : ℝ) ^ m := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [hpow, div_pow, div_pow, one_pow]
    ring
  rw [hcongr]
  exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _

/-- `heavyWeightMeasure` does not have a finite absolute third moment (`E[|w|³] = ∞`). -/
theorem not_integrable_abs_cube_heavyWeightMeasure :
    ¬ Integrable (fun w : ℝ ↦ |w| ^ 3) heavyWeightMeasure := by
  rw [heavyWeightMeasure_def, integrable_sum_measure_iff]
  rintro ⟨_, hsum⟩
  have hcongr : (fun m : ℕ ↦ ∫ w, ‖|w| ^ 3‖ ∂(ENNReal.ofReal ((15 / 16 : ℝ) * (1 / 16 : ℝ) ^ m) •
        Measure.dirac ((3 : ℝ) ^ m))) =
      fun m : ℕ ↦ (15 / 16 : ℝ) * (27 / 16 : ℝ) ^ m := by
    ext m
    rw [integral_smul_measure, integral_dirac, smul_eq_mul,
      ENNReal.toReal_ofReal (by positivity),
      Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) 3),
      abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) m)]
    have hpow : ((3 : ℝ) ^ m) ^ 3 = (27 : ℝ) ^ m := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [hpow, div_pow, div_pow, one_pow]
    ring
  rw [hcongr] at hsum
  have hgeo : Summable (fun m : ℕ ↦ (27 / 16 : ℝ) ^ m) := by
    simpa [← mul_assoc] using hsum.mul_left (16 / 15 : ℝ)
  have hlim := hgeo.tendsto_atTop_zero
  have hinf : Tendsto (fun m : ℕ ↦ (27 / 16 : ℝ) ^ m) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  exact not_tendsto_atTop_of_tendsto_nhds hlim hinf

private lemma log_half_exp_add_neg_nine_le :
    Real.log ((Real.exp 9 + Real.exp (-9)) / 2) ≤ 9 := by
  have hle : (Real.exp 9 + Real.exp (-9)) / 2 ≤ Real.exp 9 := by
    have : Real.exp (-9) ≤ Real.exp 9 := Real.exp_le_exp.mpr (by norm_num)
    linarith
  have hpos : 0 < (Real.exp 9 + Real.exp (-9)) / 2 := by positivity
  exact (Real.log_le_log hpos hle).trans_eq (Real.log_exp 9)

/-- Counterexample showing the sharpness of third-moment integrability for scattered rewards in
`thm:featurereturn`: even with the repaired `1 / (2 * T * (1 - γ))` coefficient, using the
finite-variance heavy-tailed weight distribution `heavyWeightMeasure` violates the `O(1 / T²)`
remainder bound. -/
theorem not_isBigO_scatteredReward_heavyWeight :
    ¬ ((fun T : ℝ ↦
        (∫ r : Fin 2 × Fin 2 → ℝ,
          regularizedReturn unifP unifRho unifPi (1 / 2 : ℝ) T (Function.curry r)
            (rsfPolicy unifP unifRho (1 / 2 : ℝ) T unifPi actionFeature (Function.curry r))
          ∂(scatteredRewardMeasure unifRho 1 heavyWeightMeasure)) -
        ((∫ r : Fin 2 × Fin 2 → ℝ,
          regularizedReturn unifP unifRho unifPi (1 / 2 : ℝ) T (Function.curry r) unifPi
          ∂(scatteredRewardMeasure unifRho 1 heavyWeightMeasure)) +
          (1 / (2 * T * (1 - (1 / 2 : ℝ)))) *
            ((1 : ℝ) * (weightMean heavyWeightMeasure ^ 2 + weightVar heavyWeightMeasure) *
              (actionFeatureᵀ * advantageKernel unifP unifRho (1 / 2 : ℝ) unifPi *
                actionFeature).trace -
              ((1 : ℝ) * weightMean heavyWeightMeasure) ^ 2 *
                (constFeatureProj unifRho actionFeature ⬝ᵥ
                  (advantageKernel unifP unifRho (1 / 2 : ℝ) unifPi *ᵥ
                    constFeatureProj unifRho actionFeature)))))
      =O[atTop] (fun T : ℝ ↦ 1 / T ^ 2)) := by
  have : IsProbabilityMeasure heavyWeightMeasure := isProbabilityMeasure_heavyWeightMeasure
  have : IsProbabilityMeasure (rhoMeasure unifRho) :=
    isProbabilityMeasure_rhoMeasure isProbDist_unifRho
  let μ := scatteredRewardMeasure unifRho 1 heavyWeightMeasure
  have : IsProbabilityMeasure μ :=
    isProbabilityMeasure_scatteredRewardMeasure isProbDist_unifRho 1 heavyWeightMeasure
  have hpw2 : Integrable (fun w : ℝ ↦ w ^ 2) heavyWeightMeasure := integrable_sq_heavyWeightMeasure
  have hnorm2 : Integrable (fun r : Fin 2 × Fin 2 → ℝ ↦ ‖r‖ ^ 2) μ :=
    integrable_norm_sq_scatteredRewardMeasure isProbDist_unifRho 1 hpw2
  have hmeas : ∀ sa : Fin 2 × Fin 2, AEStronglyMeasurable (fun r : Fin 2 × Fin 2 → ℝ ↦ r sa) μ :=
    fun sa ↦ (continuous_apply sa).aestronglyMeasurable
  have hint_eval : ∀ sa, Integrable (fun r : Fin 2 × Fin 2 → ℝ ↦ r sa) μ :=
    fun sa ↦ integrable_eval_of_integrable_norm_sq _ hmeas hnorm2 sa
  have hint_zsq : Integrable (fun r : Fin 2 × Fin 2 → ℝ ↦ actionWeight r ^ 2) μ :=
    integrable_actionWeight_sq_of_norm_sq _ hmeas hnorm2
  have hzsq : ∫ r : Fin 2 × Fin 2 → ℝ, actionWeight r ^ 2 ∂μ =
      weightMean heavyWeightMeasure ^ 2 + weightVar heavyWeightMeasure :=
    integral_actionWeight_sq _ (weightMean heavyWeightMeasure ^ 2 + weightVar heavyWeightMeasure)
      (weightMean heavyWeightMeasure ^ 2)
      (fun i j ↦ integrable_mul_eval_scatteredRewardMeasure isProbDist_unifRho 1 hpw2 i j)
      (fun i j ↦ by
        have hm := scatteredReward_secondMoment_apply isProbDist_unifRho unifRho_pos 1 hpw2 i j
        simpa using hm)
  intro hbig
  rw [isBigO_iff] at hbig
  obtain ⟨C, hC⟩ := hbig
  rw [eventually_atTop] at hC
  obtain ⟨T₀, hT₀⟩ := hC
  let c₀ : ℝ := (ProbabilityTheory.poissonMeasure (1 : ℝ≥0)).real {1} *
    ((15 / 16 : ℝ) * (1 / 256 : ℝ) * 63)
  have hp_pos : 0 < (ProbabilityTheory.poissonMeasure (1 : ℝ≥0)).real {1} :=
    ProbabilityTheory.poissonMeasure_real_singleton_pos 1 zero_lt_one
  have hc₀_pos : 0 < c₀ := by positivity
  have hbound : ∀ k : ℕ, (3 : ℝ) ^ k ≥ T₀ → c₀ * (3 / 16 : ℝ) ^ k ≤ C / ((3 : ℝ) ^ k) ^ 2 := by
    intro k hkT
    let T : ℝ := (3 : ℝ) ^ k
    have hT : 0 < T := by positivity
    obtain ⟨hint_gain, hdiff_int⟩ :=
      integral_rsfPolicy_sub_ref_eq_integral_gainFn (fun r : Fin 2 × Fin 2 → ℝ ↦ r)
        hint_eval hint_zsq hT
    let rem : (Fin 2 × Fin 2 → ℝ) → ℝ := fun r ↦ remFn T (actionWeight r)
    have hrem_nonneg : ∀ r, 0 ≤ rem r := fun r ↦ remFn_nonneg hT _
    have hint_rem : Integrable rem μ := (hint_zsq.div_const T).sub hint_gain
    have herr_eq : (∫ r : Fin 2 × Fin 2 → ℝ,
          regularizedReturn unifP unifRho unifPi (1 / 2 : ℝ) T (Function.curry r)
            (rsfPolicy unifP unifRho (1 / 2 : ℝ) T unifPi actionFeature (Function.curry r)) ∂μ) -
        ((∫ r : Fin 2 × Fin 2 → ℝ,
          regularizedReturn unifP unifRho unifPi (1 / 2 : ℝ) T (Function.curry r) unifPi ∂μ) +
          (1 / (2 * T * (1 - (1 / 2 : ℝ)))) *
            ((1 : ℝ) * (weightMean heavyWeightMeasure ^ 2 + weightVar heavyWeightMeasure) *
              (actionFeatureᵀ * advantageKernel unifP unifRho (1 / 2 : ℝ) unifPi *
                actionFeature).trace -
              ((1 : ℝ) * weightMean heavyWeightMeasure) ^ 2 *
                (constFeatureProj unifRho actionFeature ⬝ᵥ
                  (advantageKernel unifP unifRho (1 / 2 : ℝ) unifPi *ᵥ
                    constFeatureProj unifRho actionFeature)))) =
        -(∫ r, rem r ∂μ) := by
      have hcoeff : (1 / (2 * T * (1 - (1 / 2 : ℝ)))) *
          ((1 : ℝ) * (weightMean heavyWeightMeasure ^ 2 + weightVar heavyWeightMeasure) *
            (actionFeatureᵀ * advantageKernel unifP unifRho (1 / 2 : ℝ) unifPi *
              actionFeature).trace -
            ((1 : ℝ) * weightMean heavyWeightMeasure) ^ 2 *
              (constFeatureProj unifRho actionFeature ⬝ᵥ
                (advantageKernel unifP unifRho (1 / 2 : ℝ) unifPi *ᵥ
                  constFeatureProj unifRho actionFeature))) =
          ∫ r, actionWeight r ^ 2 / T ∂μ := by
        rw [trace_actionFeature_advantageKernel, constFeatureProj_actionFeature, Matrix.mulVec_zero,
          zero_dotProduct, mul_zero, sub_zero, integral_div, hzsq]
        ring
      have hrem_int : ∫ r, rem r ∂μ =
          (∫ r, actionWeight r ^ 2 / T ∂μ) - ∫ r, gainFn T (actionWeight r) ∂μ :=
        integral_sub (hint_zsq.div_const T) hint_gain
      linarith
    have hnorm_err : ∫ r, rem r ∂μ ≤ C / T ^ 2 := by
      have hle := hT₀ T hkT
      rw [herr_eq, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg (integral_nonneg hrem_nonneg), Real.norm_eq_abs,
        abs_of_nonneg (one_div_nonneg.mpr (sq_nonneg T)), ← div_eq_mul_one_div] at hle
      exact hle
    have hle_n1 : (ProbabilityTheory.poissonMeasure (1 : ℝ≥0)).real {1} *
        ∫ r, rem r ∂(scatteredCondMeasure unifRho heavyWeightMeasure 1) ≤ ∫ r, rem r ∂μ := by
      have hmeas_le : (ProbabilityTheory.poissonMeasure (1 : ℝ≥0) {1}) •
          scatteredCondMeasure unifRho heavyWeightMeasure 1 ≤ μ := by
        dsimp only [μ]
        rw [scatteredRewardMeasure_def]
        exact Measure.le_sum (fun n ↦ (ProbabilityTheory.poissonMeasure (1 : ℝ≥0) {n}) •
          scatteredCondMeasure unifRho heavyWeightMeasure n) 1
      have hm := integral_mono_measure hmeas_le (Filter.Eventually.of_forall hrem_nonneg) hint_rem
      rwa [integral_smul_measure, smul_eq_mul, ← measureReal_def] at hm
    have hcond_eq : ∫ r, rem r ∂(scatteredCondMeasure unifRho heavyWeightMeasure 1) =
        ∫ w, remFn T w ∂heavyWeightMeasure := by
      have hmeas_tup : Measurable
          (fun p : (Fin 1 → Fin 2 × Fin 2) × (Fin 1 → ℝ) ↦
            scatteredTupleReward unifRho p.1 p.2) := by
        rw [measurable_pi_iff]
        intro sa
        simp_rw [scatteredTupleReward_apply]
        refine Finset.measurable_sum Finset.univ fun k _ ↦ ?_
        have hpt : Measurable fun p : (Fin 1 → Fin 2 × Fin 2) × (Fin 1 → ℝ) ↦ p.1 k :=
          (measurable_pi_apply k).comp measurable_fst
        have hw : Measurable fun p : (Fin 1 → Fin 2 × Fin 2) × (Fin 1 → ℝ) ↦ p.2 k :=
          (measurable_pi_apply k).comp measurable_snd
        have hrho : Measurable fun p : (Fin 1 → Fin 2 × Fin 2) × (Fin 1 → ℝ) ↦
            unifRho (p.1 k) :=
          (Measurable.of_discrete (f := unifRho)).comp hpt
        have hset : MeasurableSet
            {p : (Fin 1 → Fin 2 × Fin 2) × (Fin 1 → ℝ) | sa = p.1 k} := by
          simpa [Set.preimage, eq_comm] using hpt (measurableSet_singleton sa)
        exact Measurable.ite hset (hw.div hrho) measurable_const
      have hcont_rem : Continuous rem := by
        have hcont_z : Continuous (fun r : Fin 2 × Fin 2 → ℝ ↦ actionWeight r) := by
          have hsum : (fun r : Fin 2 × Fin 2 → ℝ ↦ actionWeight r) = fun r ↦
              (1 / 4 : ℝ) * (r (0, 0) - r (0, 1) + r (1, 0) - r (1, 1)) := rfl
          rw [hsum]
          exact (((((continuous_apply (0, 0)).sub (continuous_apply (0, 1))).add
            (continuous_apply (1, 0))).sub (continuous_apply (1, 1))).const_smul (1 / 4 : ℝ))
        exact (continuous_remFn T).comp hcont_z
      have hcongr_w : (fun p : (Fin 1 → Fin 2 × Fin 2) × (Fin 1 → ℝ) ↦
            rem (scatteredTupleReward unifRho p.1 p.2)) =
          fun p ↦ remFn T (p.2 0) := by
        ext p
        have hz_tup : actionWeight (scatteredTupleReward unifRho p.1 p.2) =
            p.2 0 * actionFeature (p.1 0) 0 := by
          have hl2 := l2RhoInner_scatteredTupleReward
            (fun sa ↦ (unifRho_pos sa).ne') p.1 p.2 (fun sa ↦ actionFeature sa 0)
          rw [Fin.sum_univ_one, l2RhoInner_def, Fintype.sum_prod_type] at hl2
          simp only [Fin.sum_univ_two, unifRho_apply, actionFeature_apply,
            Fin.isValue, ↓reduceIte, one_ne_zero, mul_one, mul_neg] at hl2
          rw [actionWeight, actionFeature_apply]
          linarith [hl2]
        have hpm : actionFeature (p.1 0) 0 = 1 ∨ actionFeature (p.1 0) 0 = -1 := by
          rw [actionFeature_apply]; split_ifs <;> simp
        dsimp only [rem, remFn, gainFn]
        rw [hz_tup]
        rcases hpm with h1 | h1
        · rw [h1, mul_one]
        · rw [h1, mul_neg, mul_one, neg_sq, neg_neg, add_comm]
      rw [scatteredCondMeasure_def,
        integral_map hmeas_tup.aemeasurable hcont_rem.aestronglyMeasurable, hcongr_w,
        integral_fun_snd (fun ws : Fin 1 → ℝ ↦ remFn T (ws 0)), probReal_univ, one_smul]
      exact MeasureTheory.integral_comp_eval (μ := fun _ : Fin 1 ↦ heavyWeightMeasure)
        (i := 0) (continuous_remFn T).aestronglyMeasurable
    have hint_remW : Integrable (remFn T) heavyWeightMeasure := by
      refine (hpw2.div_const T).mono' (continuous_remFn T).aestronglyMeasurable
        (Filter.Eventually.of_forall fun w ↦ ?_)
      rw [Real.norm_of_nonneg (remFn_nonneg hT w)]
      have h0 : 0 ≤ gainFn T w := gainFn_nonneg hT w
      dsimp only [remFn]
      linarith
    have hlow_W : (15 / 16 : ℝ) * (1 / 16 : ℝ) ^ (k + 2) * (63 * T) ≤
        ∫ w, remFn T w ∂heavyWeightMeasure := by
      have hmeas_le : ENNReal.ofReal ((15 / 16 : ℝ) * (1 / 16 : ℝ) ^ (k + 2)) •
          Measure.dirac ((3 : ℝ) ^ (k + 2)) ≤ heavyWeightMeasure := by
        rw [heavyWeightMeasure_def]
        exact Measure.le_sum (fun m ↦ ENNReal.ofReal ((15 / 16 : ℝ) * (1 / 16 : ℝ) ^ m) •
          Measure.dirac ((3 : ℝ) ^ m)) (k + 2)
      have hm := integral_mono_measure hmeas_le
        (Filter.Eventually.of_forall fun w ↦ remFn_nonneg hT w) hint_remW
      rw [integral_smul_measure, integral_dirac, smul_eq_mul,
        ENNReal.toReal_ofReal (by positivity)] at hm
      have hval : 63 * T ≤ remFn T ((3 : ℝ) ^ (k + 2)) := by
        have hratio : (3 : ℝ) ^ (k + 2) / T = 9 := by
          dsimp only [T]
          rw [pow_add]
          field_simp [hT.ne']
          norm_num
        have hsq_val : ((3 : ℝ) ^ (k + 2)) ^ 2 / T = 81 * T := by
          dsimp only [T]
          rw [pow_add]
          field_simp [hT.ne']
          norm_num
        have hneg_ratio : -((3 : ℝ) ^ (k + 2)) / T = -9 := by
          rw [neg_div, hratio]
        have hlog9 : 2 * T * Real.log ((Real.exp 9 + Real.exp (-9)) / 2) ≤ 18 * T := by
          have := mul_le_mul_of_nonneg_left log_half_exp_add_neg_nine_le (by positivity : 0 ≤ 2 * T)
          linarith
        dsimp only [remFn, gainFn]
        rw [hsq_val, hratio, hneg_ratio]
        linarith
      exact (mul_le_mul_of_nonneg_left hval (by positivity)).trans hm
    have hpow_alg : (15 / 16 : ℝ) * (1 / 16 : ℝ) ^ (k + 2) * (63 * T) =
        ((15 / 16 : ℝ) * (1 / 256 : ℝ) * 63) * (3 / 16 : ℝ) ^ k := by
      dsimp only [T]
      rw [pow_add, show (3 / 16 : ℝ) ^ k = (1 / 16 : ℝ) ^ k * (3 : ℝ) ^ k by
        rw [← mul_pow]; norm_num]
      ring
    have h1 := mul_le_mul_of_nonneg_left (hpow_alg ▸ hlow_W) hp_pos.le
    rw [← hcond_eq] at h1
    calc c₀ * (3 / 16 : ℝ) ^ k
        = (ProbabilityTheory.poissonMeasure (1 : ℝ≥0)).real {1} *
            (((15 / 16 : ℝ) * (1 / 256 : ℝ) * 63) * (3 / 16 : ℝ) ^ k) := by
          dsimp only [c₀]; ring
      _ ≤ (ProbabilityTheory.poissonMeasure (1 : ℝ≥0)).real {1} *
            ∫ r, rem r ∂(scatteredCondMeasure unifRho heavyWeightMeasure 1) := h1
      _ ≤ ∫ r, rem r ∂μ := hle_n1
      _ ≤ C / T ^ 2 := hnorm_err
  have hev_pow : ∀ᶠ k : ℕ in atTop, T₀ ≤ (3 : ℝ) ^ k :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 3)).eventually_ge_atTop T₀
  have hev_bd : ∀ᶠ k : ℕ in atTop, c₀ * (27 / 16 : ℝ) ^ k ≤ C := hev_pow.mono fun k hk ↦ by
    have hb := hbound k hk
    have h9 : (0 : ℝ) < (9 : ℝ) ^ k := by positivity
    have hmul := mul_le_mul_of_nonneg_right hb h9.le
    have hsq : ((3 : ℝ) ^ k) ^ 2 = (9 : ℝ) ^ k := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [hsq, div_mul_cancel₀ _ h9.ne'] at hmul
    calc c₀ * (27 / 16 : ℝ) ^ k = c₀ * (3 / 16 : ℝ) ^ k * (9 : ℝ) ^ k := by
          rw [show (27 / 16 : ℝ) = (3 / 16) * 9 by norm_num, mul_pow]
          ring
      _ ≤ C := hmul
  have hev_big : ∀ᶠ k : ℕ in atTop, C < c₀ * (27 / 16 : ℝ) ^ k := by
    have hlim : Tendsto (fun k : ℕ ↦ c₀ * (27 / 16 : ℝ) ^ k) atTop atTop :=
      Tendsto.const_mul_atTop hc₀_pos (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
    exact hlim.eventually_gt_atTop C
  obtain ⟨k, hle, hgt⟩ := (hev_bd.and hev_big).exists
  linarith

end ScatteredThirdMomentSharpness

end Papers.arxiv_2502_10790
