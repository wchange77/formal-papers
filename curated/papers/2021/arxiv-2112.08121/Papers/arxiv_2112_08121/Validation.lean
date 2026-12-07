module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Byoung-Ju Jeon, Shaoming He,
   "Information-Weighted Consensus Filter with Partial Information Exchange", arXiv:2112.08121
   (v1), https://arxiv.org/abs/2112.08121. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Count
public import Papers.arxiv_2112_08121.Convergence
public import Papers.arxiv_2112_08121.Stability

import Mathlib.Algebra.Order.Star.Real
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Topology.Instances.Matrix

/-!
# Validation, Covariance Coupling, Nonlinear Prediction Convergence, and Witnesses

This module validates the Information-Weighted Consensus Filter (ICF) with partial information
exchange across five components:

1. **Full-Information ICF Reduction**: when every entry selection matrix is the identity matrix
   $T_{t,l}^j = I_n$, the partial-information consensus updates reduce to the original ICF updates.
2. **Covariance-Coupled Stochastic Stability**: coupling positive-definite noise covariances $Q$
   and $R^i$ to $W = Q^{-1}$ and $V^i = (R^i)^{-1}$ yields uniform and asymptotic mean-square
   boundedness directly from the noise covariance matrices.
3. **Nonlinear EKF Prediction Convergence**: under continuity of the Fréchet derivative of
   $\bm{f}_t$ at $\hat{\bm{x}}_{t|t}$, the nonlinear EKF Jacobian and predicted information matrix
   and vector converge to those of the centralized EKF.
4. **Unconditional Non-Degenerate Joint-Hypothesis Witnesses**: explicit finite-probability-space
   and target-tracking instantiations witnessing all hypotheses and conclusions of both main
   theorems.
5. **Sharpened Centralized-Limit Counterexample**: a collectively observable, positive-definite
   asymmetric row-stochastic network whose ICF posterior information matrix fails to converge to
   the centralized information filter posterior information matrix.
-/

public section

namespace Papers.arxiv_2112_08121

open Filter Finset Matrix MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal Matrix Topology

/-! ### Full-Information ICF Reduction -/

section OriginalICFReduction

variable {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]

/-- When every entry selection matrix is the identity $T_{t,l}^j = I_n$ and row $i$ of $\Pi$ sums
to $1$, the matrix consensus step reduces to $\sum_j \Pi_{i,j} B^j$. -/
theorem icfConsensusMatrixStep_one {P_c : Matrix ι ι ℝ} {i : ι}
    (hrow : ∑ j : ι, P_c i j = 1) (B : ι → Matrix n n ℝ) :
    icfConsensusMatrixStep P_c (fun _ ↦ (1 : Matrix n n ℝ)) B i = ∑ j : ι, P_c i j • B j := by
  rw [icfConsensusMatrixStep_def]
  simp only [Matrix.one_mul, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hrow, one_smul]
  abel

/-- When every entry selection matrix is the identity $T_{t,l}^j = I_n$ and row $i$ of $\Pi$ sums
to $1$, the vector consensus step reduces to $\sum_j \Pi_{i,j} \bm{b}^j$. -/
theorem icfConsensusVecStep_one {P_c : Matrix ι ι ℝ} {i : ι}
    (hrow : ∑ j : ι, P_c i j = 1) (b : ι → n → ℝ) :
    icfConsensusVecStep P_c (fun _ ↦ (1 : Matrix n n ℝ)) b i = ∑ j : ι, P_c i j • b j := by
  rw [icfConsensusVecStep_def]
  simp only [Matrix.one_mulVec, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hrow, one_smul]
  abel

/-- For the neighbor-sum matrix consensus update over `sensorNeighbors G` with gain `ε`, identity
selection matrices reduce the update to the `graphConsensusMatrix G ε`-weighted average. -/
theorem icfConsensusMatrixStepEps_one [DecidableEq ι] (G : SimpleGraph ι) [DecidableRel G.Adj]
    (ε : ℝ) (B : ι → Matrix n n ℝ) (i : ι) :
    icfConsensusMatrixStepEps (sensorNeighbors G) ε (fun _ ↦ (1 : Matrix n n ℝ)) B i =
      ∑ j : ι, graphConsensusMatrix G ε i j • B j := by
  rw [icfConsensusMatrixStepEps_eq_icfConsensusMatrixStep]
  exact icfConsensusMatrixStep_one (sum_graphConsensusMatrix_row G ε i) B

/-- For the neighbor-sum vector consensus update over `sensorNeighbors G` with gain `ε`, identity
selection matrices reduce the update to the `graphConsensusMatrix G ε`-weighted average. -/
theorem icfConsensusVecStepEps_one [DecidableEq ι] (G : SimpleGraph ι) [DecidableRel G.Adj]
    (ε : ℝ) (b : ι → n → ℝ) (i : ι) :
    icfConsensusVecStepEps (sensorNeighbors G) ε (fun _ ↦ (1 : Matrix n n ℝ)) b i =
      ∑ j : ι, graphConsensusMatrix G ε i j • b j := by
  rw [icfConsensusVecStepEps_eq_icfConsensusVecStep]
  exact icfConsensusVecStep_one (sum_graphConsensusMatrix_row G ε i) b

end OriginalICFReduction

/-! ### Covariance-Coupled Mean-Square Stability -/

section CovarianceCoupledStability

private theorem trace_nonneg_of_posDef {k : Type*} [Fintype k]
    {M : Matrix k k ℝ} (hM : M.PosDef) : 0 ≤ M.trace := by
  classical
  rw [Matrix.trace]
  exact Finset.sum_nonneg fun r _ ↦ by simpa using hM.posSemidef.diag_nonneg (i := r)

/-- For a square-integrable random vector $X$ with second-moment matrix
$\mathbb{E}[X_r X_s] = M_{r,s}$, the expected squared Euclidean norm equals $\mathrm{tr}(M)$. -/
theorem integral_dotProduct_self_eq_trace_of_cov
    {Ω_prob k : Type*} [MeasurableSpace Ω_prob] [Fintype k]
    (μ : Measure Ω_prob) (M : Matrix k k ℝ) (X : Ω_prob → k → ℝ)
    (hX : ∀ r : k, MemLp (fun ω ↦ X ω r) 2 μ)
    (hcov : ∀ r s : k, ∫ ω, X ω r * X ω s ∂μ = M r s) :
    ∫ ω, (X ω ⬝ᵥ X ω) ∂μ = M.trace := by
  classical
  have hint : ∀ r : k, Integrable (fun ω ↦ X ω r * X ω r) μ :=
    fun r ↦ (hX r).integrable_mul (hX r)
  have hsum : ∀ s : Finset k,
      ∫ ω, (∑ r ∈ s, X ω r * X ω r) ∂μ = ∑ r ∈ s, ∫ ω, X ω r * X ω r ∂μ := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      have hs : Integrable (fun ω ↦ ∑ r ∈ s, X ω r * X ω r) μ := by
        clear ih ha
        induction s using Finset.induction with
        | empty => simp
        | insert b t hb iht =>
          simp_rw [Finset.sum_insert hb]
          exact (hint b).add iht
      simp_rw [Finset.sum_insert ha]
      rw [integral_add (hint a) hs, ih]
  simp only [dotProduct]
  rw [hsum Finset.univ]
  simp only [hcov, Matrix.trace, Matrix.diag]

/-- **Covariance-Coupled Uniform Mean-Square Boundedness**: coupling positive-definite process
noise covariance $Q$ and measurement noise covariances $R^i$ to $W = Q^{-1}$ and
$V^i = (R^i)^{-1}$ yields a uniform finite mean-square bound $\mathbb{E}[\|\bm{e}_t^i\|^2] \le B$
across all time steps and sensor nodes. -/
theorem exists_meanSquare_bound_icfPriorError_of_cov
    {Ω_prob ι n : Type*} [MeasurableSpace Ω_prob] (μ : Measure Ω_prob)
    [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype n] [DecidableEq n]
    {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    {A Q : Matrix n n ℝ} {P_c : Matrix ι ι ℝ} {θ : ℕ} (hθ : 0 < θ)
    {J : Fin θ → Finset n} (hJ : IsCoordPartition J) {c : ℕ} (hc : 1 ≤ c)
    {C : ∀ i : ι, Matrix (m i) n ℝ} {R : ∀ i : ι, Matrix (m i) (m i) ℝ}
    (hAssump : StabilityAssumptions A C P_c)
    (hQ : Q.PosDef) (hR : ∀ i, (R i).PosDef)
    {Ω₀ : ι → Matrix n n ℝ} (hΩ₀ : ∀ i, (Ω₀ i).PosDef)
    {x₀ : Ω_prob → n → ℝ} {xHat₀ : Ω_prob → ι → n → ℝ}
    {w : ℕ → Ω_prob → n → ℝ} {v : ℕ → ∀ i : ι, Ω_prob → m i → ℝ}
    (hx₀ : ∀ r, MemLp (fun ω ↦ x₀ ω r) 2 μ) (hxHat₀ : ∀ i r, MemLp (fun ω ↦ xHat₀ ω i r) 2 μ)
    (hw : ∀ t r, MemLp (fun ω ↦ w t ω r) 2 μ) (hv : ∀ t j s, MemLp (fun ω ↦ v t j ω s) 2 μ)
    (hw_cov : ∀ t r s, ∫ ω, w t ω r * w t ω s ∂μ = Q r s)
    (hv_cov : ∀ t j r s, ∫ ω, v t j ω r * v t j ω s ∂μ = R j r s) :
    ∃ B_ms : ℝ, 0 ≤ B_ms ∧ ∀ t : ℕ, ∀ i : ι,
      ∫ ω,
        (icfPriorError A (processInfoMatrix Q) P_c hθ J c C (fun j ↦ measInfoMatrix (R j)) Ω₀
          (x₀ ω) (xHat₀ ω) (fun s ↦ w s ω) (fun s j ↦ v s j ω) t i ⬝ᵥ
        icfPriorError A (processInfoMatrix Q) P_c hθ J c C (fun j ↦ measInfoMatrix (R j)) Ω₀
          (x₀ ω) (xHat₀ ω) (fun s ↦ w s ω) (fun s j ↦ v s j ω) t i) ∂μ ≤ B_ms := by
  have hQ_tr : 0 ≤ Q.trace := trace_nonneg_of_posDef hQ
  have hR_tr : ∀ j : ι, 0 ≤ (R j).trace := fun j ↦ trace_nonneg_of_posDef (hR j)
  have hR_sum : 0 ≤ ∑ j : ι, (R j).trace := Finset.sum_nonneg fun j _ ↦ hR_tr j
  refine exists_meanSquare_bound_icfPriorError μ hθ hJ hc hAssump
    (posDef_processInfoMatrix hQ) (fun i ↦ posDef_measInfoMatrix (hR i)) hΩ₀
    hx₀ hxHat₀ hw hv hQ_tr hR_sum
    (fun t ↦ le_of_eq (integral_dotProduct_self_eq_trace_of_cov μ Q (w t) (hw t) (hw_cov t)))
    (fun t j ↦ ?_)
  rw [integral_dotProduct_self_eq_trace_of_cov μ (R j) (v t j) (hv t j) (hv_cov t j)]
  exact Finset.single_le_sum (fun k _ ↦ hR_tr k) (Finset.mem_univ j)

/-- **Covariance-Coupled Asymptotic Mean-Square Boundedness**: under positive-definite noise
covariance matrices $Q$ and $R^i$ coupled via $W = Q^{-1}$ and $V^i = (R^i)^{-1}$, every node has
finite asymptotic mean-square error $\limsup_{t \to \infty} \mathbb{E}[\|\bm{e}_t^i\|^2] < \top$. -/
theorem limsup_meanSquare_icfPriorError_lt_top_of_cov
    {Ω_prob ι n : Type*} [MeasurableSpace Ω_prob] (μ : Measure Ω_prob)
    [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype n] [DecidableEq n]
    {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    {A Q : Matrix n n ℝ} {P_c : Matrix ι ι ℝ} {θ : ℕ} (hθ : 0 < θ)
    {J : Fin θ → Finset n} (hJ : IsCoordPartition J) {c : ℕ} (hc : 1 ≤ c)
    {C : ∀ i : ι, Matrix (m i) n ℝ} {R : ∀ i : ι, Matrix (m i) (m i) ℝ}
    (hAssump : StabilityAssumptions A C P_c)
    (hQ : Q.PosDef) (hR : ∀ i, (R i).PosDef)
    {Ω₀ : ι → Matrix n n ℝ} (hΩ₀ : ∀ i, (Ω₀ i).PosDef)
    {x₀ : Ω_prob → n → ℝ} {xHat₀ : Ω_prob → ι → n → ℝ}
    {w : ℕ → Ω_prob → n → ℝ} {v : ℕ → ∀ i : ι, Ω_prob → m i → ℝ}
    (hx₀ : ∀ r, MemLp (fun ω ↦ x₀ ω r) 2 μ) (hxHat₀ : ∀ i r, MemLp (fun ω ↦ xHat₀ ω i r) 2 μ)
    (hw : ∀ t r, MemLp (fun ω ↦ w t ω r) 2 μ) (hv : ∀ t j s, MemLp (fun ω ↦ v t j ω s) 2 μ)
    (hw_cov : ∀ t r s, ∫ ω, w t ω r * w t ω s ∂μ = Q r s)
    (hv_cov : ∀ t j r s, ∫ ω, v t j ω r * v t j ω s ∂μ = R j r s) (i : ι) :
    Filter.limsup
      (fun t : ℕ ↦ ENNReal.ofReal
        (∫ ω,
          (icfPriorError A (processInfoMatrix Q) P_c hθ J c C (fun j ↦ measInfoMatrix (R j)) Ω₀
            (x₀ ω) (xHat₀ ω) (fun s ↦ w s ω) (fun s j ↦ v s j ω) t i ⬝ᵥ
          icfPriorError A (processInfoMatrix Q) P_c hθ J c C (fun j ↦ measInfoMatrix (R j)) Ω₀
            (x₀ ω) (xHat₀ ω) (fun s ↦ w s ω) (fun s j ↦ v s j ω) t i) ∂μ))
      Filter.atTop < ⊤ := by
  obtain ⟨B_ms, _, hbound⟩ :=
    exists_meanSquare_bound_icfPriorError_of_cov μ hθ hJ hc hAssump hQ hR hΩ₀
      hx₀ hxHat₀ hw hv hw_cov hv_cov
  exact lt_of_le_of_lt
    (Filter.limsup_le_of_le
      (h := Filter.Eventually.of_forall fun t ↦ ENNReal.ofReal_le_ofReal (hbound t i)))
    ENNReal.ofReal_lt_top

end CovarianceCoupledStability

/-! ### Nonlinear EKF Prediction Convergence -/

section NonlinearPredictionConvergence

variable {ι n : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype n] [DecidableEq n] {m : ι → Type*} [∀ i, Fintype (m i)]

private theorem continuousAt_matrix_inv_of_isUnit_val {M : Matrix n n ℝ} (hM : IsUnit M) :
    ContinuousAt Inv.inv M := by
  refine continuousAt_matrix_inv M ?_
  rw [Ring.inverse_eq_inv']
  exact continuousAt_inv₀ ((Matrix.isUnit_iff_isUnit_det M).mp hM).ne_zero

/-- If the Fréchet derivative `fderiv ℝ f` is continuous at `x₀` and `u l → x₀`, then the
coordinate Jacobian matrices `coordJacobian f (u l)` converge to `coordJacobian f x₀`. -/
theorem tendsto_coordJacobian_of_continuousAt_fderiv {k : Type*} [Finite k]
    {f : (n → ℝ) → (k → ℝ)} {x₀ : n → ℝ} {u : ℕ → n → ℝ}
    (hf' : ContinuousAt (fderiv ℝ f) x₀) (hu : Tendsto u atTop (𝓝 x₀)) :
    Tendsto (fun l ↦ coordJacobian f (u l)) atTop (𝓝 (coordJacobian f x₀)) := by
  have _ : Fintype k := Fintype.ofFinite k
  have htoMat :
      Continuous fun L : (n → ℝ) →L[ℝ] (k → ℝ) ↦
        LinearMap.toMatrix' (L : (n → ℝ) →ₗ[ℝ] (k → ℝ)) := by
    refine continuous_pi fun r ↦ continuous_pi fun s ↦ ?_
    have hfun :
        (fun L : (n → ℝ) →L[ℝ] (k → ℝ) ↦
          LinearMap.toMatrix' (L : (n → ℝ) →ₗ[ℝ] (k → ℝ)) r s) =
        fun L ↦ L (Pi.single s 1) r := by
      ext L; simp [LinearMap.toMatrix'_apply]
    rw [hfun]
    exact (continuous_apply r).comp
      (ContinuousLinearMap.apply ℝ (k → ℝ) (Pi.single s 1)).continuous
  exact (htoMat.tendsto (fderiv ℝ f x₀)).comp (hf'.tendsto.comp hu)

/-- For a nonlinear state transition map $\bm{f}_t$ whose Fréchet derivative is continuous at the
centralized posterior state estimate $\hat{\bm{x}}_{t|t}$, the nonlinear EKF predicted information
matrix formed with the local Jacobian
$\frac{\partial \bm{f}_t}{\partial \bm{x}}(\hat{\bm{x}}_{t|t}^i(l))$ converges as $l \to \infty$ to
the centralized EKF predicted information matrix. -/
theorem tendsto_icfPredictionInfoMatrix_cekf_nonlinear
    {θ : ℕ} (hθ : 0 < θ) {J : Fin θ → Finset n} (hJ : IsCoordPartition J)
    {P_c : Matrix ι ι ℝ} (hds : P_c ∈ doublyStochastic ℝ ι) (hprim : P_c.IsPrimitive)
    (f_t : (n → ℝ) → (n → ℝ)) (W_t Ω_cekf_prior : Matrix n n ℝ) (q_cekf_prior : n → ℝ)
    (C_t : ∀ i : ι, Matrix (m i) n ℝ) (V_t : ∀ i : ι, Matrix (m i) (m i) ℝ)
    (yBar_t : ∀ i : ι, m i → ℝ)
    (hW : W_t.PosDef) (hΩ_posDef : (cekfCorrectionInfoMatrix Ω_cekf_prior C_t V_t).PosDef)
    (hf' : ContinuousAt (fderiv ℝ f_t)
      (cekfPosteriorState (cekfCorrectionInfoMatrix Ω_cekf_prior C_t V_t)
        (cekfCorrectionInfoVec q_cekf_prior C_t V_t yBar_t)))
    (i : ι) :
    Tendsto
      (fun l : ℕ ↦
        cekfPredictionInfoMatrix
          (coordJacobian f_t
            (icfCorrectionState
              (icfConsensusMatrixIter P_c (fun m _ ↦ entrySelectionMatrix hθ J m)
                (fun j ↦ icfInitMatrix (Fintype.card ι) Ω_cekf_prior
                  (icfLocalDeltaOmega (C_t j) (V_t j))) l i)
              (icfConsensusVecIter P_c (fun m _ ↦ entrySelectionMatrix hθ J m)
                (fun j ↦ icfInitVec (Fintype.card ι) q_cekf_prior
                  (icfLocalDeltaQ (C_t j) (V_t j) (yBar_t j))) l i)))
          W_t
          (icfCorrectionInfoMatrix (Fintype.card ι)
            (icfConsensusMatrixIter P_c (fun m _ ↦ entrySelectionMatrix hθ J m)
              (fun j ↦ icfInitMatrix (Fintype.card ι) Ω_cekf_prior
                (icfLocalDeltaOmega (C_t j) (V_t j))) l i)))
      atTop
      (𝓝 (cekfPredictionInfoMatrix
        (coordJacobian f_t
          (cekfPosteriorState (cekfCorrectionInfoMatrix Ω_cekf_prior C_t V_t)
            (cekfCorrectionInfoVec q_cekf_prior C_t V_t yBar_t)))
        W_t (cekfCorrectionInfoMatrix Ω_cekf_prior C_t V_t))) := by
  set Ω_post := cekfCorrectionInfoMatrix Ω_cekf_prior C_t V_t
  set x_post := cekfPosteriorState Ω_post (cekfCorrectionInfoVec q_cekf_prior C_t V_t yBar_t)
  have hΩ_lim := tendsto_icfCorrectionInfoMatrix_cekf hθ hJ hds hprim Ω_cekf_prior C_t V_t i
  have hx_lim := tendsto_icfCorrectionState_cekf hθ hJ hds hprim Ω_cekf_prior q_cekf_prior
    C_t V_t yBar_t hΩ_posDef i
  have hA_lim := tendsto_coordJacobian_of_continuousAt_fderiv hf' hx_lim
  have hinv_lim := (continuousAt_matrix_inv_of_isUnit_val hΩ_posDef.isUnit).tendsto.comp hΩ_lim
  have hinner_cont : Continuous fun p : Matrix n n ℝ × Matrix n n ℝ ↦ p.1 * p.2 * p.1ᵀ + W_t⁻¹ :=
    ((continuous_fst.matrix_mul continuous_snd).matrix_mul
      continuous_fst.matrix_transpose).add continuous_const
  have hinner_lim := (hinner_cont.tendsto (coordJacobian f_t x_post, Ω_post⁻¹)).comp
    (hA_lim.prodMk_nhds hinv_lim)
  have hinner_posDef :
      (coordJacobian f_t x_post * Ω_post⁻¹ * (coordJacobian f_t x_post)ᵀ + W_t⁻¹).PosDef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial (coordJacobian f_t x_post)]
    exact Matrix.PosDef.posSemidef_add
      (hΩ_posDef.posSemidef.inv.mul_mul_conjTranspose_same (coordJacobian f_t x_post)) hW.inv
  exact (continuousAt_matrix_inv_of_isUnit_val hinner_posDef.isUnit).tendsto.comp hinner_lim

/-- For a nonlinear state transition map $\bm{f}_t$ that is continuous and has continuous Fréchet
derivative at $\hat{\bm{x}}_{t|t}$, the nonlinear EKF predicted information vector converges as
$l \to \infty$ to the centralized EKF predicted information vector. -/
theorem tendsto_icfPredictionInfoVec_cekf_nonlinear
    {θ : ℕ} (hθ : 0 < θ) {J : Fin θ → Finset n} (hJ : IsCoordPartition J)
    {P_c : Matrix ι ι ℝ} (hds : P_c ∈ doublyStochastic ℝ ι) (hprim : P_c.IsPrimitive)
    (f_t : (n → ℝ) → (n → ℝ)) (W_t Ω_cekf_prior : Matrix n n ℝ) (q_cekf_prior : n → ℝ)
    (C_t : ∀ i : ι, Matrix (m i) n ℝ) (V_t : ∀ i : ι, Matrix (m i) (m i) ℝ)
    (yBar_t : ∀ i : ι, m i → ℝ)
    (hW : W_t.PosDef) (hΩ_posDef : (cekfCorrectionInfoMatrix Ω_cekf_prior C_t V_t).PosDef)
    (hf : ContinuousAt f_t
      (cekfPosteriorState (cekfCorrectionInfoMatrix Ω_cekf_prior C_t V_t)
        (cekfCorrectionInfoVec q_cekf_prior C_t V_t yBar_t)))
    (hf' : ContinuousAt (fderiv ℝ f_t)
      (cekfPosteriorState (cekfCorrectionInfoMatrix Ω_cekf_prior C_t V_t)
        (cekfCorrectionInfoVec q_cekf_prior C_t V_t yBar_t)))
    (i : ι) :
    Tendsto
      (fun l : ℕ ↦
        cekfPredictionInfoVec
          (cekfPredictionInfoMatrix
            (coordJacobian f_t
              (icfCorrectionState
                (icfConsensusMatrixIter P_c (fun m _ ↦ entrySelectionMatrix hθ J m)
                  (fun j ↦ icfInitMatrix (Fintype.card ι) Ω_cekf_prior
                    (icfLocalDeltaOmega (C_t j) (V_t j))) l i)
                (icfConsensusVecIter P_c (fun m _ ↦ entrySelectionMatrix hθ J m)
                  (fun j ↦ icfInitVec (Fintype.card ι) q_cekf_prior
                    (icfLocalDeltaQ (C_t j) (V_t j) (yBar_t j))) l i)))
            W_t
            (icfCorrectionInfoMatrix (Fintype.card ι)
              (icfConsensusMatrixIter P_c (fun m _ ↦ entrySelectionMatrix hθ J m)
                (fun j ↦ icfInitMatrix (Fintype.card ι) Ω_cekf_prior
                  (icfLocalDeltaOmega (C_t j) (V_t j))) l i)))
          (cekfPredictionState f_t
            (icfCorrectionState
              (icfConsensusMatrixIter P_c (fun m _ ↦ entrySelectionMatrix hθ J m)
                (fun j ↦ icfInitMatrix (Fintype.card ι) Ω_cekf_prior
                  (icfLocalDeltaOmega (C_t j) (V_t j))) l i)
              (icfConsensusVecIter P_c (fun m _ ↦ entrySelectionMatrix hθ J m)
                (fun j ↦ icfInitVec (Fintype.card ι) q_cekf_prior
                  (icfLocalDeltaQ (C_t j) (V_t j) (yBar_t j))) l i))))
      atTop
      (𝓝 (cekfPredictionInfoVec
        (cekfPredictionInfoMatrix
          (coordJacobian f_t
            (cekfPosteriorState (cekfCorrectionInfoMatrix Ω_cekf_prior C_t V_t)
              (cekfCorrectionInfoVec q_cekf_prior C_t V_t yBar_t)))
          W_t (cekfCorrectionInfoMatrix Ω_cekf_prior C_t V_t))
        (cekfPredictionState f_t
          (cekfPosteriorState (cekfCorrectionInfoMatrix Ω_cekf_prior C_t V_t)
            (cekfCorrectionInfoVec q_cekf_prior C_t V_t yBar_t))))) := by
  have hΩ_next := tendsto_icfPredictionInfoMatrix_cekf_nonlinear hθ hJ hds hprim f_t W_t
    Ω_cekf_prior q_cekf_prior C_t V_t yBar_t hW hΩ_posDef hf' i
  have hx_next := tendsto_icfPredictionState_cekf hθ hJ hds hprim f_t Ω_cekf_prior q_cekf_prior
    C_t V_t yBar_t hΩ_posDef hf i
  have hmulVec_cont : Continuous fun p : Matrix n n ℝ × (n → ℝ) ↦ p.1 *ᵥ p.2 :=
    continuous_fst.matrix_mulVec continuous_snd
  exact (hmulVec_cont.tendsto _).comp (hΩ_next.prodMk_nhds hx_next)

end NonlinearPredictionConvergence

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Witnesses -/

section JointHypothesisWitnesses

private def flipBit (r : Fin 4) : (Fin 4 → Bool) ≃ (Fin 4 → Bool) where
  toFun ω := Function.update ω r (!ω r)
  invFun ω := Function.update ω r (!ω r)
  left_inv ω := by ext k; exact if hk : k = r then by subst hk; simp else by simp [hk]
  right_inv ω := by ext k; exact if hk : k = r then by subst hk; simp else by simp [hk]

private def rademacher (r : Fin 4) (ω : Fin 4 → Bool) : ℝ :=
  if ω r then 1 else -1

private theorem rademacher_flipBit_self (r : Fin 4) (ω : Fin 4 → Bool) :
    rademacher r (flipBit r ω) = -rademacher r ω := by
  simp only [rademacher, flipBit, Equiv.coe_fn_mk, Function.update_self]
  cases ω r <;> norm_num

private theorem rademacher_flipBit_ne {r s : Fin 4} (h : s ≠ r) (ω : Fin 4 → Bool) :
    rademacher s (flipBit r ω) = rademacher s ω := by
  simp only [rademacher, flipBit, Equiv.coe_fn_mk, Function.update_of_ne h]

private theorem sum_rademacher_eq_zero (r : Fin 4) :
    ∑ ω : Fin 4 → Bool, rademacher r ω = 0 := by
  have h := Equiv.sum_comp (flipBit r) (rademacher r)
  simp only [rademacher_flipBit_self, Finset.sum_neg_distrib] at h
  linarith

private theorem sum_rademacher_mul (r s : Fin 4) :
    ∑ ω : Fin 4 → Bool, rademacher r ω * rademacher s ω = if r = s then 16 else 0 := by
  split_ifs with h
  · subst h
    have hsq : ∀ ω : Fin 4 → Bool, rademacher r ω * rademacher r ω = 1 := fun ω ↦ by
      simp only [rademacher]; cases ω r <;> norm_num
    simp [hsq]
  · have hcomp := Equiv.sum_comp (flipBit r) (fun ω ↦ rademacher r ω * rademacher s ω)
    have hneg : ∀ ω : Fin 4 → Bool,
        rademacher r (flipBit r ω) * rademacher s (flipBit r ω) =
          -(rademacher r ω * rademacher s ω) := fun ω ↦ by
      rw [rademacher_flipBit_self, rademacher_flipBit_ne (Ne.symm h), neg_mul]
    simp only [hneg, Finset.sum_neg_distrib] at hcomp
    linarith

private theorem integral_uniformBool (f : (Fin 4 → Bool) → ℝ) :
    let _ : MeasurableSpace (Fin 4 → Bool) := ⊤
    ∫ ω, f ω ∂(((16 : ENNReal)⁻¹) • Measure.count) = (1 / 16 : ℝ) * ∑ ω : Fin 4 → Bool, f ω := by
  intro _
  have _ : MeasurableSingletonClass (Fin 4 → Bool) := ⟨fun _ ↦ trivial⟩
  rw [integral_smul_measure, integral_count]
  norm_num [ENNReal.toReal_inv]

private theorem memLp_uniformBool (f : (Fin 4 → Bool) → ℝ) :
    let _ : MeasurableSpace (Fin 4 → Bool) := ⊤
    MemLp f 2 (((16 : ENNReal)⁻¹) • Measure.count) := by
  intro _
  have _ : DiscreteMeasurableSpace (Fin 4 → Bool) := ⟨fun _ ↦ trivial⟩
  have _ : IsFiniteMeasure (((16 : ENNReal)⁻¹) • (Measure.count : Measure (Fin 4 → Bool))) := by
    refine ⟨?_⟩
    rw [smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card]
    have h16 : ((Fintype.card (Fin 4 → Bool) : ENat) : ENNReal) = 16 := by
      simp
    rw [h16, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
    exact ENNReal.one_lt_top
  refine MemLp.of_bound (Measurable.aestronglyMeasurable (measurable_of_countable f))
    (∑ ω : Fin 4 → Bool, ‖f ω‖) (Filter.Eventually.of_forall fun ω ↦ ?_)
  exact Finset.single_le_sum (fun x _ ↦ norm_nonneg (f x)) (Finset.mem_univ ω)

/-- Unconditional non-degenerate joint-hypothesis witness for the covariance-coupled stochastic
mean-square stability theorem on the 4-dimensional target-tracking multi-sensor system with
uniform discrete probability measure on `Fin 4 → Bool`, non-constant zero-mean Rademacher process
and measurement noises matching `targetProcessCov` and `targetMeasCov`, and asymmetric primitive
consensus weights `Matrix.finTwoStochasticAsymm`. -/
theorem theorem1_targetSystem_witness :
    let _ : MeasurableSpace (Fin 4 → Bool) := ⊤
    let μ : Measure (Fin 4 → Bool) := ((16 : ENNReal)⁻¹) • Measure.count
    let Ω₀ : Fin 2 → Matrix (Fin 4) (Fin 4) ℝ := fun _ ↦ 1
    let w : ℕ → (Fin 4 → Bool) → Fin 4 → ℝ :=
      fun _ ω r ↦ (if ω r then (1 : ℝ) else -1) * Real.sqrt (targetProcessCov r r)
    let v : ℕ → Fin 2 → (Fin 4 → Bool) → Fin 2 → ℝ :=
      fun _ _ ω r ↦
        (if ω ⟨r.val, by omega⟩ then (1 : ℝ) else -1) * Real.sqrt (targetMeasCov r r)
    let x₀ : (Fin 4 → Bool) → Fin 4 → ℝ :=
      fun ω ↦ ![400, 0, if ω 0 then 10 else 15, if ω 1 then 10 else 15]
    let xHat₀ : (Fin 4 → Bool) → Fin 2 → Fin 4 → ℝ := fun _ _ ↦ 0
    IsProbabilityMeasure μ ∧
    StabilityAssumptions targetSystemMatrix (fun _ : Fin 2 ↦ targetMeasMatrix)
      Matrix.finTwoStochasticAsymm ∧
    IsEntrySelectionPartition 2 table3Case1Partition ∧
    targetProcessCov.PosDef ∧
    (∀ _i : Fin 2, targetMeasCov.PosDef) ∧
    (∀ i : Fin 2, (Ω₀ i).PosDef) ∧
    (∃ ω₁ ω₂ : Fin 4 → Bool, w 0 ω₁ ≠ w 0 ω₂) ∧
    (∃ ω₁ ω₂ : Fin 4 → Bool, v 0 0 ω₁ ≠ v 0 0 ω₂) ∧
    (∀ t r, ∫ ω, w t ω r ∂μ = 0) ∧
    (∀ t j r, ∫ ω, v t j ω r ∂μ = 0) ∧
    (∀ t r s, ∫ ω, w t ω r * w t ω s ∂μ = targetProcessCov r s) ∧
    (∀ t j r s, ∫ ω, v t j ω r * v t j ω s ∂μ = targetMeasCov r s) ∧
    (∀ r, MemLp (fun ω ↦ x₀ ω r) 2 μ) ∧
    (∀ i r, MemLp (fun ω ↦ xHat₀ ω i r) 2 μ) ∧
    (∀ t r, MemLp (fun ω ↦ w t ω r) 2 μ) ∧
    (∀ t j r, MemLp (fun ω ↦ v t j ω r) 2 μ) ∧
    (∀ i : Fin 2,
      Filter.limsup
        (fun t : ℕ ↦ ENNReal.ofReal
          (∫ ω,
            (icfPriorError targetSystemMatrix (processInfoMatrix targetProcessCov)
              Matrix.finTwoStochasticAsymm (by decide : 0 < 2) table3Case1Partition 1
              (fun _ : Fin 2 ↦ targetMeasMatrix) (fun _ : Fin 2 ↦ measInfoMatrix targetMeasCov) Ω₀
              (x₀ ω) (xHat₀ ω) (fun s ↦ w s ω) (fun s j ↦ v s j ω) t i ⬝ᵥ
            icfPriorError targetSystemMatrix (processInfoMatrix targetProcessCov)
              Matrix.finTwoStochasticAsymm (by decide : 0 < 2) table3Case1Partition 1
              (fun _ : Fin 2 ↦ targetMeasMatrix) (fun _ : Fin 2 ↦ measInfoMatrix targetMeasCov) Ω₀
              (x₀ ω) (xHat₀ ω) (fun s ↦ w s ω) (fun s j ↦ v s j ω) t i) ∂μ))
        Filter.atTop < ⊤) := by
  intro _ μ Ω₀ w v x₀ xHat₀
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    change (((16 : ENNReal)⁻¹) • (Measure.count : Measure (Fin 4 → Bool))) Set.univ = 1
    rw [smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card]
    have h16 : ((Fintype.card (Fin 4 → Bool) : ENat) : ENNReal) = 16 := by simp
    rw [h16]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  have hstab := stabilityAssumptions_targetSystem_witness.1
  have hw_nonconst : ∃ ω₁ ω₂ : Fin 4 → Bool, w 0 ω₁ ≠ w 0 ω₂ := by
    refine ⟨fun _ ↦ true, fun _ ↦ false, fun h ↦ ?_⟩
    have h0 := congrFun h 0
    simp only [w, ↓reduceIte, Bool.false_eq_true, targetProcessCov_apply, Matrix.diagonal_apply_eq,
      Matrix.cons_val_zero] at h0
    linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 10)]
  have hv_nonconst : ∃ ω₁ ω₂ : Fin 4 → Bool, v 0 0 ω₁ ≠ v 0 0 ω₂ := by
    refine ⟨fun _ ↦ true, fun _ ↦ false, fun h ↦ ?_⟩
    have h0 := congrFun h 0
    simp only [v, ↓reduceIte, Bool.false_eq_true, targetMeasCov_apply, Matrix.diagonal_apply_eq,
      Matrix.cons_val_zero] at h0
    linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 25)]
  have hw_mean : ∀ t r, ∫ ω, w t ω r ∂μ = 0 := fun t r ↦ by
    change ∫ ω, rademacher r ω * Real.sqrt (targetProcessCov r r) ∂μ = 0
    rw [integral_uniformBool, ← Finset.sum_mul, sum_rademacher_eq_zero, zero_mul, mul_zero]
  have hv_mean : ∀ t j r, ∫ ω, v t j ω r ∂μ = 0 := fun t j r ↦ by
    let r' : Fin 4 := ⟨r.val, by omega⟩
    change ∫ ω, rademacher r' ω * Real.sqrt (targetMeasCov r r) ∂μ = 0
    rw [integral_uniformBool, ← Finset.sum_mul, sum_rademacher_eq_zero, zero_mul, mul_zero]
  have hw_cov : ∀ t r s, ∫ ω, w t ω r * w t ω s ∂μ = targetProcessCov r s := fun t r s ↦ by
    have hrew : (fun ω : Fin 4 → Bool ↦ w t ω r * w t ω s) = fun ω ↦
        (rademacher r ω * rademacher s ω) *
          (Real.sqrt (targetProcessCov r r) * Real.sqrt (targetProcessCov s s)) := by
      ext ω; simp only [w, rademacher]; ring
    rw [hrew, integral_uniformBool, ← Finset.sum_mul, sum_rademacher_mul]
    split_ifs with hrs
    · subst hrs
      have hdiag : 0 ≤ targetProcessCov r r := by
        fin_cases r <;> norm_num [targetProcessCov_apply]
      rw [Real.mul_self_sqrt hdiag]; ring
    · simp [targetProcessCov_apply, Matrix.diagonal_apply_ne _ hrs]
  have hv_cov : ∀ t j r s, ∫ ω, v t j ω r * v t j ω s ∂μ = targetMeasCov r s := fun t j r s ↦ by
    let r' : Fin 4 := ⟨r.val, by omega⟩
    let s' : Fin 4 := ⟨s.val, by omega⟩
    have hrew : (fun ω : Fin 4 → Bool ↦ v t j ω r * v t j ω s) = fun ω ↦
        (rademacher r' ω * rademacher s' ω) *
          (Real.sqrt (targetMeasCov r r) * Real.sqrt (targetMeasCov s s)) := by
      ext ω; simp only [v, rademacher, r', s']; ring
    rw [hrew, integral_uniformBool, ← Finset.sum_mul, sum_rademacher_mul]
    have hiff : r' = s' ↔ r = s :=
      ⟨fun h ↦ Fin.ext (congrArg (fun x : Fin 4 ↦ x.val) h), fun h ↦ by subst h; rfl⟩
    split_ifs with hrs
    · have hrs' : r = s := hiff.mp hrs
      subst hrs'
      have hdiag : 0 ≤ targetMeasCov r r := by fin_cases r <;> norm_num [targetMeasCov_apply]
      rw [Real.mul_self_sqrt hdiag]; ring
    · simp [targetMeasCov_apply, Matrix.diagonal_apply_ne _ (fun h ↦ hrs (hiff.mpr h))]
  have hx₀_lp : ∀ r, MemLp (fun ω ↦ x₀ ω r) 2 μ := fun _ ↦ memLp_uniformBool _
  have hxHat₀_lp : ∀ i r, MemLp (fun ω ↦ xHat₀ ω i r) 2 μ := fun _ _ ↦ memLp_uniformBool _
  have hw_lp : ∀ t r, MemLp (fun ω ↦ w t ω r) 2 μ := fun _ _ ↦ memLp_uniformBool _
  have hv_lp : ∀ t j r, MemLp (fun ω ↦ v t j ω r) 2 μ := fun _ _ _ ↦ memLp_uniformBool _
  have hlimsup := limsup_meanSquare_icfPriorError_lt_top_of_cov μ (by decide : 0 < 2)
    isCoordPartition_table3Case1 le_rfl hstab posDef_targetProcessCov
    (fun _ ↦ posDef_targetMeasCov) (fun _ ↦ Matrix.PosDef.one)
    hx₀_lp hxHat₀_lp hw_lp hv_lp hw_cov hv_cov
  exact ⟨hprob, hstab, isEntrySelectionPartition_table3Case1, posDef_targetProcessCov,
    fun _ ↦ posDef_targetMeasCov, fun _ ↦ Matrix.PosDef.one,
    hw_nonconst, hv_nonconst, hw_mean, hv_mean, hw_cov, hv_cov,
    hx₀_lp, hxHat₀_lp, hw_lp, hv_lp, hlimsup⟩

/-- Unconditional non-degenerate joint-hypothesis witness for `theorem2_icf_converges_to_cekf` on
the 4-dimensional target-tracking system with connected 2-node network `⊤`, gain `ε = 1 / 2`,
entry selection schedule `table3Case1Partition`, and distinct positive-definite local priors
averaging to the centralized prior. -/
theorem theorem2_targetSystem_witness :
    let P_c : Matrix (Fin 2) (Fin 2) ℝ := graphConsensusMatrix (⊤ : SimpleGraph (Fin 2)) (1 / 2)
    let C_t : Fin 2 → Matrix (Fin 2) (Fin 4) ℝ := fun _ ↦ targetMeasMatrix
    let T_sched : ℕ → Fin 2 → Matrix (Fin 4) (Fin 4) ℝ :=
      fun l _ ↦ entrySelectionMatrix (by decide : 0 < 2) table3Case1Partition l
    let Ω_prior : Fin 2 → Matrix (Fin 4) (Fin 4) ℝ :=
      fun i ↦ if i = 0 then (1 / 2 : ℝ) • 1 else (3 / 2 : ℝ) • 1
    let Ω_cekf_prior : Matrix (Fin 4) (Fin 4) ℝ := 1
    let q_prior : Fin 2 → Fin 4 → ℝ :=
      fun i ↦ if i = 0 then ![1, 0, 0, 0] else ![3, 0, 0, 0]
    let q_cekf_prior : Fin 4 → ℝ := ![2, 0, 0, 0]
    let V_t : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ measInfoMatrix targetMeasCov
    let yBar_t : Fin 2 → Fin 2 → ℝ := fun i ↦ if i = 0 then ![400, 0] else ![401, 1]
    let B₀ : Fin 2 → Matrix (Fin 4) (Fin 4) ℝ :=
      fun j ↦ icfInitMatrix (Fintype.card (Fin 2)) (Ω_prior j)
        (icfLocalDeltaOmega (C_t j) (V_t j))
    let b₀ : Fin 2 → Fin 4 → ℝ :=
      fun j ↦ icfInitVec (Fintype.card (Fin 2)) (q_prior j)
        (icfLocalDeltaQ (C_t j) (V_t j) (yBar_t j))
    DoublyStochasticConvergenceAssumptions (fun _ ↦ targetSystemMatrix) (fun _ ↦ C_t) P_c
      (fun _ ↦ T_sched) ∧
    IsEntrySelectionPartition 2 table3Case1Partition ∧
    (∀ i : Fin 2, (Ω_prior i).PosDef) ∧
    Ω_prior 0 ≠ Ω_prior 1 ∧
    ((Fintype.card (Fin 2) : ℝ)⁻¹ • ∑ j : Fin 2, Ω_prior j = Ω_cekf_prior) ∧
    q_prior 0 ≠ q_prior 1 ∧
    ((Fintype.card (Fin 2) : ℝ)⁻¹ • ∑ j : Fin 2, q_prior j = q_cekf_prior) ∧
    IsUnit (cekfCorrectionInfoMatrix Ω_cekf_prior C_t V_t) ∧
    (∀ t : ℕ, ∀ i : Fin 2,
      Tendsto (fun l ↦ icfCorrectionInfoMatrix (Fintype.card (Fin 2))
          (icfConsensusMatrixIter P_c T_sched B₀ l i))
        atTop (𝓝 (cekfCorrectionInfoMatrix Ω_cekf_prior C_t V_t)) ∧
      Tendsto (fun l ↦ (Fintype.card (Fin 2) : ℝ) • icfConsensusVecIter P_c T_sched b₀ l i)
        atTop (𝓝 (cekfCorrectionInfoVec q_cekf_prior C_t V_t yBar_t)) ∧
      Tendsto (fun l ↦ icfCorrectionState (icfConsensusMatrixIter P_c T_sched B₀ l i)
          (icfConsensusVecIter P_c T_sched b₀ l i))
        atTop (𝓝 (cekfPosteriorState (cekfCorrectionInfoMatrix Ω_cekf_prior C_t V_t)
          (cekfCorrectionInfoVec q_cekf_prior C_t V_t yBar_t)))) := by
  intro P_c C_t T_sched Ω_prior Ω_cekf_prior q_prior q_cekf_prior V_t yBar_t B₀ b₀
  have hΩ_pd : ∀ i : Fin 2, (Ω_prior i).PosDef := fun i ↦ by
    fin_cases i
    · simpa [Ω_prior] using Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 1 / 2)
    · simpa [Ω_prior] using Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 3 / 2)
  have hΩ_ne : Ω_prior 0 ≠ Ω_prior 1 := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0; norm_num [Ω_prior] at h00
  have hΩ_avg : (Fintype.card (Fin 2) : ℝ)⁻¹ • ∑ j : Fin 2, Ω_prior j = Ω_cekf_prior := by
    ext r s
    fin_cases r <;> fin_cases s <;>
      norm_num [Ω_prior, Ω_cekf_prior, Fin.sum_univ_two, Matrix.one_apply]
  have hq_ne : q_prior 0 ≠ q_prior 1 := fun h ↦ by
    have h0 := congrFun h 0; norm_num [q_prior] at h0
  have hq_avg : (Fintype.card (Fin 2) : ℝ)⁻¹ • ∑ j : Fin 2, q_prior j = q_cekf_prior := by
    ext r; fin_cases r <;> norm_num [q_prior, q_cekf_prior, Fin.sum_univ_two]
  have hΩ_unit : IsUnit (cekfCorrectionInfoMatrix Ω_cekf_prior C_t V_t) :=
    (posDef_cekfCorrectionInfoMatrix Matrix.PosDef.one
      fun _ ↦ (posDef_measInfoMatrix posDef_targetMeasCov).posSemidef).isUnit
  have hconv : ∀ t : ℕ, ∀ i : Fin 2, _ := fun t i ↦
    theorem2_icf_converges_to_cekf (by decide : 0 < 2) isCoordPartition_table3Case1
      targetTracking_doublyStochasticConvergenceAssumptions_case1 t
      Ω_prior Ω_cekf_prior hΩ_avg q_prior q_cekf_prior hq_avg V_t yBar_t hΩ_unit i
  exact ⟨targetTracking_doublyStochasticConvergenceAssumptions_case1,
    isEntrySelectionPartition_table3Case1, hΩ_pd, hΩ_ne, hΩ_avg, hq_ne, hq_avg, hΩ_unit, hconv⟩

end JointHypothesisWitnesses

/-! ### Sharpened Centralized-Limit Counterexample -/

section SharpenedCounterexample

/-- On a collectively observable 2-node network with positive-definite prior
$\Omega_{\mathrm{prior}} = I_2$ and positive-definite measurement information matrices $V^i = I_2$,
the primitive row-stochastic asymmetric consensus matrix `asymmetricRowStochasticFin2` satisfies
all hypotheses of `ConvergenceAssumptions`, yet the ICF posterior information matrix $N B_t^0(l)$
converges to $(7 / 3) I_2 \ne 2 I_2 = \Omega_{t|t}^{\mathrm{CEKF}}$ and therefore fails to converge
to the centralized information filter posterior information matrix. -/
theorem errata_thm2_cekf_limit_counterexample :
    let A : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let C : ℕ → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ i ↦ if i = 0 then 0 else 1
    let V : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let Ω_prior : Matrix (Fin 2) (Fin 2) ℝ := 1
    let P_c : Matrix (Fin 2) (Fin 2) ℝ := asymmetricRowStochasticFin2
    let T_l : ℕ → Matrix (Fin 2) (Fin 2) ℝ :=
      entrySelectionMatrix (by decide : 0 < 2) fin2SingletonPartition
    let B₀ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
      fun j ↦ icfInitMatrix (Fintype.card (Fin 2)) Ω_prior (icfLocalDeltaOmega (C 0 j) (V j))
    ConvergenceAssumptions A C P_c (fun _ m _ ↦ T_l m) ∧
    IsEntrySelectionPartition 1 fin2SingletonPartition ∧
    Ω_prior.PosDef ∧
    (∀ i : Fin 2, (V i).PosDef) ∧
    cekfCorrectionInfoMatrix Ω_prior (C 0) V = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
    Tendsto
      (fun l : ℕ ↦ icfCorrectionInfoMatrix 2 (icfConsensusMatrixIter P_c (fun m _ ↦ T_l m) B₀ l 0))
      atTop (𝓝 ((7 / 3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) ∧
    ((7 / 3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ≠ cekfCorrectionInfoMatrix Ω_prior (C 0) V ∧
    ¬ Tendsto
      (fun l : ℕ ↦ icfCorrectionInfoMatrix 2 (icfConsensusMatrixIter P_c (fun m _ ↦ T_l m) B₀ l 0))
      atTop (𝓝 (cekfCorrectionInfoMatrix Ω_prior (C 0) V)) := by
  intro A C V Ω_prior P_c T_l B₀
  have hassump : ConvergenceAssumptions A C P_c (fun _ m _ ↦ T_l m) :=
    { isUnit_sys := fun _ ↦ isUnit_one
      collectivelyObservable := fun _ x hx ↦ by simpa [A, C] using hx 0 (by decide) 1
      mem_rowStochastic := asymmetricRowStochasticFin2_mem_rowStochastic
      isPrimitive := isPrimitive_asymmetricRowStochasticFin2
      sharedSelection := fun _ _ _ _ ↦ rfl }
  have hcekf :
      cekfCorrectionInfoMatrix Ω_prior (C 0) V = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext r s
    fin_cases r <;> fin_cases s <;>
      norm_num [cekfCorrectionInfoMatrix_def, Ω_prior, C, V, Fin.sum_univ_two, Matrix.one_apply]
  let p : Fin 2 → ℝ := fun j ↦ if j = 0 then (1 : ℝ) / 3 else 2 / 3
  have hp_pos : ∀ j : Fin 2, 0 < p j := fun j ↦ by fin_cases j <;> norm_num [p]
  have hp_sum : ∑ j : Fin 2, p j = 1 := by norm_num [p, Fin.sum_univ_two]
  have hp_stat : p ᵥ* P_c = p := by
    ext j
    fin_cases j <;>
      norm_num [p, P_c, asymmetricRowStochasticFin2_apply, vecMul, dotProduct, Fin.sum_univ_two]
  have hstat_lim :=
    tendsto_icfConsensusMatrixIter_stationary (by decide : 0 < 2) isCoordPartition_fin2Singleton
      asymmetricRowStochasticFin2_mem_rowStochastic isPrimitive_asymmetricRowStochasticFin2
      hp_pos hp_sum hp_stat B₀ 0
  have hsum_p : ∑ j : Fin 2, p j • B₀ j = (7 / 6 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext r s
    fin_cases r <;> fin_cases s <;>
      norm_num [p, B₀, Ω_prior, C, V, icfInitMatrix_def, icfLocalDeltaOmega_def,
        Fin.sum_univ_two, Matrix.one_apply]
  rw [hsum_p] at hstat_lim
  have hlim :
      Tendsto
        (fun l : ℕ ↦
          icfCorrectionInfoMatrix 2 (icfConsensusMatrixIter P_c (fun m _ ↦ T_l m) B₀ l 0))
        atTop (𝓝 ((7 / 3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) := by
    have hsmul := hstat_lim.const_smul (2 : ℝ)
    have hval : (2 : ℝ) • ((7 / 6 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
        (7 / 3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by rw [smul_smul]; norm_num
    rw [hval] at hsmul
    simpa [icfCorrectionInfoMatrix_def] using hsmul
  have hne :
      ((7 / 3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ≠
        cekfCorrectionInfoMatrix Ω_prior (C 0) V := by
    rw [hcekf]; intro h; have h00 := congrFun (congrFun h 0) 0; norm_num at h00
  have hnot_lim :
      ¬ Tendsto
        (fun l : ℕ ↦
          icfCorrectionInfoMatrix 2 (icfConsensusMatrixIter P_c (fun m _ ↦ T_l m) B₀ l 0))
        atTop (𝓝 (cekfCorrectionInfoMatrix Ω_prior (C 0) V)) :=
    fun h ↦ hne (tendsto_nhds_unique hlim h)
  exact ⟨hassump, isEntrySelectionPartition_fin2Singleton, Matrix.PosDef.one,
    fun _ ↦ Matrix.PosDef.one, hcekf, hlim, hne, hnot_lim⟩

end SharpenedCounterexample

end Papers.arxiv_2112_08121
