module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiang Li, Chung-Yiu Yau, Hoi-To Wai,
   "Multi-agent Performative Prediction with Greedy Deployment and Consensus Seeking Agents",
   arXiv:2209.03811 (v1), https://arxiv.org/abs/2209.03811. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Probability.Independence.Conditional
public import Mathlib.Probability.Kernel.Condexp
public import Papers.arxiv_2209_03811.Defs
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.Integration

/-!
# DSGD-GD Recursion, Kronecker Contraction, and Conditional Identities (`arXiv:2209.03811v1`)

Kronecker operator-norm contraction bounds, the filtered `DSGD-GD` stochastic trajectory predicate
(`IsDsgdGdTrajectory`), average and consensus-error recursions, conditional-expectation
measurability bridges, and conditional independence variance identities from Qiang Li,
Chung-Yiu Yau, and Hoi-To Wai, *Multi-agent Performative Prediction with Greedy Deployment and
Consensus Seeking Agents* (`arXiv:2209.03811v1`, 2022-09-08).

## Main declarations

* Kronecker contraction bounds: `Papers.arxiv_2209_03811.norm_kronIdMap_le_opNorm`,
  `Papers.arxiv_2209_03811.l2_opNorm_sub_completeConsensus_le_one`,
  `Papers.arxiv_2209_03811.consensusError_eq_kronIdMap`,
  `Papers.arxiv_2209_03811.norm_kronIdMap_consensusProjMatrix_le`.
* Trajectory & recursions: `Papers.arxiv_2209_03811.IsDsgdGdTrajectory`,
  `Papers.arxiv_2209_03811.avgIterate_dsgdGd`,
  `Papers.arxiv_2209_03811.consensusError_dsgdGd`.
* Conditional expectations & independence:
  `Papers.arxiv_2209_03811.integral_inner_eq_zero_of_indepFun`,
  `Papers.arxiv_2209_03811.ae_condExpKernel_eq_of_stronglyMeasurable`,
  `Papers.arxiv_2209_03811.ae_indepFun_condExpKernel_of_iCondIndepFun`,
  `Papers.arxiv_2209_03811.memLp_grad_dsgdGd`,
  `Papers.arxiv_2209_03811.condExp_grad_ae_eq`,
  `Papers.arxiv_2209_03811.condExp_sum_noise_norm_sq_ae_le`.

## Source correspondence

* Section 2 (Eq. (5) at `main.tex:333`), Section 3.1 (Eq. (21) at `main.tex:525`), Appendix B
  (Eq. (34) at `main.tex:899`), and Appendix C (`main.tex:1004-1008`).

## Formalization notes

* None.
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace Matrix.Norms.L2Operator MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2209_03811

/-! ### 1. Kronecker Operator Bounds & Matrix Contraction -/

section KroneckerBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Operator-norm bound `‖Matrix.kronIdMap A x‖ ≤ ‖A‖ * ‖x‖` for an arbitrary (not necessarily
symmetric) real matrix `A : Matrix ι' ι ℝ` with the `ℓ²` operator norm `‖A‖`. -/
theorem norm_kronIdMap_le_opNorm {ι ι' : Type*} [Fintype ι] [Fintype ι']
    [DecidableEq ι] (A : Matrix ι' ι ℝ) (x : PiLp 2 fun _ : ι ↦ E) :
    ‖Matrix.kronIdMap A x‖ ≤ ‖A‖ * ‖x‖ := by
  classical
  refine Matrix.norm_kronIdMap_le_of_mul_transpose (norm_nonneg A) ?_ x
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_smul,
      Matrix.transpose_one, Matrix.transpose_mul, Matrix.transpose_transpose]
  · rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec, dotProduct_mulVec,
      ← Matrix.mulVec_transpose, Matrix.transpose_transpose, sub_nonneg]
    let ve : EuclideanSpace ℝ ι := (EuclideanSpace.equiv ι ℝ).symm v
    let we : EuclideanSpace ℝ ι' := (EuclideanSpace.equiv ι' ℝ).symm (A *ᵥ ve.ofLp)
    have hmul : ‖we‖ ≤ ‖A‖ * ‖ve‖ := A.l2_opNorm_mulVec ve
    have hv : v ⬝ᵥ v = ‖ve‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp [ve, dotProduct, sq]
    have hw : (A *ᵥ v) ⬝ᵥ (A *ᵥ v) = ‖we‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp [we, ve, dotProduct, sq]
    rw [hv, hw]
    have hsq := pow_le_pow_left₀ (norm_nonneg we) hmul 2
    rwa [mul_pow] at hsq

/-- For any doubly stochastic matrix `W` (symmetric or not), `‖W - completeConsensus ι‖ ≤ 1` in
the `ℓ²` operator norm. -/
theorem l2_opNorm_sub_completeConsensus_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : Matrix ι ι ℝ} (hW : W ∈ doublyStochastic ℝ ι) :
    ‖W - Matrix.completeConsensus ι‖ ≤ 1 := by
  let A : Matrix ι ι ℝ := W - Matrix.completeConsensus ι
  have h1 : ∀ x : EuclideanSpace ℝ ι,
      ‖(WithLp.toLp 2 (A *ᵥ x.ofLp) : EuclideanSpace ℝ ι)‖ ≤ ‖x‖ := by
    intro x
    have hsq : ‖(WithLp.toLp 2 (A *ᵥ x.ofLp) : EuclideanSpace ℝ ι)‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      have hmean : ∑ i, ((W *ᵥ x.ofLp) i - (Fintype.card ι : ℝ)⁻¹ * ∑ j, x.ofLp j) ^ 2 ≤
          ∑ i, (x.ofLp i - (Fintype.card ι : ℝ)⁻¹ * ∑ j, x.ofLp j) ^ 2 := by
        simpa only [sum_mulVec_of_mem_doublyStochastic hW] using
          Matrix.sum_sub_mean_sq_mulVec_le hW x.ofLp
      have hproj : ∑ i, (x.ofLp i - (Fintype.card ι : ℝ)⁻¹ * ∑ j, x.ofLp j) ^ 2 ≤
          x.ofLp ⬝ᵥ x.ofLp := Matrix.sum_sub_mean_sq_le_dotProduct x.ofLp
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      have hlhs : ∑ i, ‖(WithLp.toLp 2 (A *ᵥ x.ofLp) : EuclideanSpace ℝ ι) i‖ ^ 2 =
          ∑ i, ((W *ᵥ x.ofLp) i - (Fintype.card ι : ℝ)⁻¹ * ∑ j, x.ofLp j) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [A, Matrix.sub_mulVec, Matrix.completeConsensus_mulVec_apply, Real.norm_eq_abs]
      have hrhs : ∑ i, ‖x i‖ ^ 2 = x.ofLp ⬝ᵥ x.ofLp := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [Real.norm_eq_abs, sq]
      rw [hlhs, hrhs]
      exact hmean.trans hproj
    exact le_of_sq_le_sq hsq (norm_nonneg x)
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  have hmap : ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) A) x =
      (WithLp.toLp 2 (A *ᵥ x.ofLp) : EuclideanSpace ℝ ι) := by
    ext i
    simp
  rw [one_mul, hmap]
  exact h1 x

/-- `consensusError θ` equals `kronIdMap (consensusProjMatrix (Fin n)) (WithLp.toLp 2 θ)`. -/
theorem consensusError_eq_kronIdMap {d n : ℕ} (θ : Fin n → EuclideanSpace ℝ (Fin d)) :
    consensusError θ =
      Matrix.kronIdMap (Matrix.consensusProjMatrix (Fin n)) (WithLp.toLp 2 θ) := by
  ext i k
  simp only [consensusError_apply, Matrix.kronIdMap_apply, Matrix.consensusProjMatrix_apply,
    sub_smul, ite_smul, one_smul, zero_smul, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, ← Finset.smul_sum, avgIterate_def, Fintype.card_fin]

/-- Contraction of consensus projection under `kronIdMap`:
`‖kronIdMap (consensusProjMatrix _) y‖ ≤ ‖y‖`. -/
theorem norm_kronIdMap_consensusProjMatrix_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (y : PiLp 2 fun _ : ι ↦ E) :
    ‖Matrix.kronIdMap (Matrix.consensusProjMatrix ι) y‖ ≤ ‖y‖ := by
  have hle : ‖Matrix.consensusProjMatrix ι‖ ≤ 1 := by
    have hcons : Matrix.consensusProjMatrix ι = 1 - Matrix.completeConsensus ι := by
      ext i j
      simp [Matrix.consensusProjMatrix_apply, Matrix.one_apply, Matrix.completeConsensus_apply]
    rw [hcons]
    have h1 : (1 : Matrix ι ι ℝ) ∈ doublyStochastic ℝ ι := OneMemClass.one_mem _
    exact l2_opNorm_sub_completeConsensus_le_one h1
  calc ‖Matrix.kronIdMap (Matrix.consensusProjMatrix ι) y‖
      ≤ ‖Matrix.consensusProjMatrix ι‖ * ‖y‖ := norm_kronIdMap_le_opNorm _ y
    _ ≤ 1 * ‖y‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg y)
    _ = ‖y‖ := one_mul _

end KroneckerBounds

/-! ### 2. DSGD-GD Stochastic Recursion & Conditional Identities -/

section StochasticTrajectory

variable {Ω Z : Type*} {d n : ℕ} [mΩ : MeasurableSpace Ω]

/-- Predicate specifying a valid `DSGD-GD` trajectory (Eq. (5) at `main.tex:333`) on a
probability space `(Ω, ℱ, P)` for time-varying mixing matrices `W : ℕ → Matrix (Fin n) (Fin n) ℝ`
and step sizes `γ : ℕ → ℝ` (where iteration `t → t + 1` uses `W t` and `γ (t + 1)`). -/
@[expose, nolint defsWithUnderscore]
def IsDsgdGdTrajectory [StandardBorelSpace Ω] [MeasurableSpace Z]
    (P : Measure Ω) [IsFiniteMeasure P] (ℱ : Filtration ℕ mΩ)
    (W : ℕ → Matrix (Fin n) (Fin n) ℝ) (γ : ℕ → ℝ)
    (D : Fin n → EuclideanSpace ℝ (Fin d) → Measure Z)
    (g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d))
    (θ : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d))
    (Zrv : ℕ → Fin n → Ω → Z) : Prop :=
  (∀ t i, StronglyMeasurable[ℱ t] (θ t i)) ∧
  (∀ t i, MemLp (θ t i) 2 P) ∧
  (∀ t i, Measurable[ℱ (t + 1)] (Zrv (t + 1) i)) ∧
  (∀ t i, ∀ᵐ ω ∂P, Measure.map (Zrv (t + 1) i) (condExpKernel P (ℱ t) ω) = D i (θ t i ω)) ∧
  (∀ t, iCondIndepFun (ℱ t) (ℱ.le t) (fun i ω ↦ Zrv (t + 1) i ω) P) ∧
  (∀ t i ω, θ (t + 1) i ω =
    ∑ j : Fin n, W t i j • θ t j ω - γ (t + 1) • g (θ t i ω) (Zrv (t + 1) i ω))

@[simp, grind =] theorem isDsgdGdTrajectory_iff [StandardBorelSpace Ω] [MeasurableSpace Z]
    {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℕ mΩ}
    {W : ℕ → Matrix (Fin n) (Fin n) ℝ} {γ : ℕ → ℝ}
    {D : Fin n → EuclideanSpace ℝ (Fin d) → Measure Z}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
    {θ : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d)}
    {Zrv : ℕ → Fin n → Ω → Z} :
    IsDsgdGdTrajectory P ℱ W γ D g θ Zrv ↔
      (∀ t i, StronglyMeasurable[ℱ t] (θ t i)) ∧
      (∀ t i, MemLp (θ t i) 2 P) ∧
      (∀ t i, Measurable[ℱ (t + 1)] (Zrv (t + 1) i)) ∧
      (∀ t i, ∀ᵐ ω ∂P, Measure.map (Zrv (t + 1) i) (condExpKernel P (ℱ t) ω) = D i (θ t i ω)) ∧
      (∀ t, iCondIndepFun (ℱ t) (ℱ.le t) (fun i ω ↦ Zrv (t + 1) i ω) P) ∧
      (∀ t i ω, θ (t + 1) i ω =
        ∑ j : Fin n, W t i j • θ t j ω - γ (t + 1) • g (θ t i ω) (Zrv (t + 1) i ω)) := Iff.rfl

/-- Average iterate recursion Eq. (21) (`main.tex:525`) for doubly stochastic `W t`:
`avgIterate (θ (t + 1) · ω)` equals
`avgIterate (θ t · ω) - (γ (t + 1) / n) • ∑ i, g (θ t i ω) (Zrv (t + 1) i ω)`. -/
theorem avgIterate_dsgdGd [StandardBorelSpace Ω] [MeasurableSpace Z]
    {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℕ mΩ}
    {W : ℕ → Matrix (Fin n) (Fin n) ℝ} {γ : ℕ → ℝ}
    {D : Fin n → EuclideanSpace ℝ (Fin d) → Measure Z}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
    {θ : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d)}
    {Zrv : ℕ → Fin n → Ω → Z}
    (htraj : IsDsgdGdTrajectory P ℱ W γ D g θ Zrv)
    {t : ℕ} (hW : W t ∈ doublyStochastic ℝ (Fin n)) (ω : Ω) :
    avgIterate (fun i ↦ θ (t + 1) i ω) =
      avgIterate (fun i ↦ θ t i ω) -
        (γ (t + 1) / (n : ℝ)) • ∑ i : Fin n, g (θ t i ω) (Zrv (t + 1) i ω) := by
  have hstep : ∀ i, θ (t + 1) i ω =
      ∑ j : Fin n, W t i j • θ t j ω - γ (t + 1) • g (θ t i ω) (Zrv (t + 1) i ω) :=
    fun i ↦ htraj.2.2.2.2.2 t i ω
  rw [avgIterate_def]
  simp_rw [hstep, Finset.sum_sub_distrib, ← Finset.smul_sum]
  have hmix : ∑ i : Fin n, ∑ j : Fin n, W t i j • θ t j ω = ∑ j : Fin n, θ t j ω := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [← Finset.sum_smul, sum_col_of_mem_doublyStochastic hW j, one_smul]
  rw [hmix, smul_sub, smul_smul, div_eq_inv_mul, mul_comm (n : ℝ)⁻¹ (γ (t + 1)), ← avgIterate_def]

/-- Matrix recursion for the consensus error (`L1005-1007`) under doubly stochastic `W t`. -/
theorem consensusError_dsgdGd [NeZero n] [StandardBorelSpace Ω] [MeasurableSpace Z]
    {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℕ mΩ}
    {W : ℕ → Matrix (Fin n) (Fin n) ℝ} {γ : ℕ → ℝ}
    {D : Fin n → EuclideanSpace ℝ (Fin d) → Measure Z}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
    {θ : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d)}
    {Zrv : ℕ → Fin n → Ω → Z}
    (htraj : IsDsgdGdTrajectory P ℱ W γ D g θ Zrv)
    {t : ℕ} (hW : W t ∈ doublyStochastic ℝ (Fin n)) (ω : Ω) :
    consensusError (fun i ↦ θ (t + 1) i ω) =
      Matrix.kronIdMap (W t - Matrix.completeConsensus (Fin n))
          (consensusError (fun i ↦ θ t i ω)) -
        γ (t + 1) • Matrix.kronIdMap (Matrix.consensusProjMatrix (Fin n))
          (WithLp.toLp 2 fun i ↦ g (θ t i ω) (Zrv (t + 1) i ω)) := by
  have havg := avgIterate_dsgdGd htraj hW ω
  have hW_row : ∀ i, ∑ j : Fin n, W t i j = 1 := sum_row_of_mem_doublyStochastic hW
  have hstep : ∀ i, θ (t + 1) i ω =
      ∑ j : Fin n, W t i j • θ t j ω - γ (t + 1) • g (θ t i ω) (Zrv (t + 1) i ω) :=
    fun i ↦ htraj.2.2.2.2.2 t i ω
  ext i k
  have h1 : ∑ j : Fin n, W t i j • (θ t j ω - avgIterate (fun a ↦ θ t a ω)) =
      (∑ j : Fin n, W t i j • θ t j ω) - avgIterate (fun a ↦ θ t a ω) := by
    simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hW_row i, one_smul]
  have h2 : ∑ j : Fin n, (n : ℝ)⁻¹ • (θ t j ω - avgIterate (fun a ↦ θ t a ω)) = 0 := by
    rw [← Finset.smul_sum, sum_sub_avgIterate, smul_zero]
  have hvec :
      consensusError (fun i ↦ θ (t + 1) i ω) i =
        Matrix.kronIdMap (W t - Matrix.completeConsensus (Fin n))
            (consensusError (fun a ↦ θ t a ω)) i -
          γ (t + 1) •
            Matrix.kronIdMap (Matrix.consensusProjMatrix (Fin n))
              (WithLp.toLp 2 fun a ↦ g (θ t a ω) (Zrv (t + 1) a ω)) i := by
    have hdiff :
        Matrix.kronIdMap (W t - Matrix.completeConsensus (Fin n))
            (consensusError (fun a ↦ θ t a ω)) i =
          (∑ j : Fin n, W t i j • θ t j ω) - avgIterate (fun a ↦ θ t a ω) := by
      rw [Matrix.kronIdMap_sub, LinearMap.sub_apply, PiLp.sub_apply, Matrix.kronIdMap_apply,
        Matrix.kronIdMap_apply]
      simp only [consensusError_apply, Matrix.completeConsensus_apply, Fintype.card_fin, h1, h2,
        sub_zero]
    have hproj :
        Matrix.kronIdMap (Matrix.consensusProjMatrix (Fin n))
            (WithLp.toLp 2 fun a ↦ g (θ t a ω) (Zrv (t + 1) a ω)) i =
          g (θ t i ω) (Zrv (t + 1) i ω) -
            (n : ℝ)⁻¹ • ∑ a : Fin n, g (θ t a ω) (Zrv (t + 1) a ω) := by
      rw [Matrix.kronIdMap_apply]
      simp only [Matrix.consensusProjMatrix_apply, Fintype.card_fin, sub_smul, ite_smul, one_smul,
        zero_smul, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        ← Finset.smul_sum]
    rw [consensusError_apply, havg, hstep i, hdiff, hproj, div_eq_mul_inv, smul_sub, smul_smul]
    abel
  have hsub := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v k) hvec
  simpa only [PiLp.sub_apply, PiLp.smul_apply] using hsub

/-- Independence orthogonality in `EuclideanSpace ℝ (Fin d)`: if `X, Y ∈ L^2(ν)` are independent
under probability measure `ν` and `∫ ω, X ω ∂ν = 0`, then `∫ ω, ⟪X ω, Y ω⟫_ℝ ∂ν = 0`. -/
theorem integral_inner_eq_zero_of_indepFun {ν : Measure Ω} [IsProbabilityMeasure ν]
    {X Y : Ω → EuclideanSpace ℝ (Fin d)} (hXY : X ⟂ᵢ[ν] Y)
    (hX : MemLp X 2 ν) (hY : MemLp Y 2 ν) (hX0 : ∫ ω, X ω ∂ν = 0) :
    ∫ ω, ⟪X ω, Y ω⟫_ℝ ∂ν = 0 := by
  let p : Fin d → (EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ := EuclideanSpace.proj
  have hXk : ∀ k, MemLp (fun ω ↦ p k (X ω)) 2 ν := fun k ↦ (p k).comp_memLp' hX
  have hYk : ∀ k, MemLp (fun ω ↦ p k (Y ω)) 2 ν := fun k ↦ (p k).comp_memLp' hY
  have hint : ∀ k, Integrable (fun ω ↦ p k (X ω) * p k (Y ω)) ν := fun k ↦
    (hXk k).integrable_mul (hYk k)
  have hinner_eq : (fun ω ↦ ⟪X ω, Y ω⟫_ℝ) = fun ω ↦ ∑ k : Fin d, p k (X ω) * p k (Y ω) := by
    ext ω
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [p, EuclideanSpace.proj, mul_comm]
  rw [hinner_eq, integral_finsetSum Finset.univ fun k _ ↦ hint k]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hXYk : (fun ω ↦ p k (X ω)) ⟂ᵢ[ν] (fun ω ↦ p k (Y ω)) :=
    hXY.comp (p k).continuous.measurable (p k).continuous.measurable
  rw [hXYk.integral_fun_mul_eq_mul_integral (hXk k).aestronglyMeasurable
    (hYk k).aestronglyMeasurable]
  have hXk0 : ∫ ω, p k (X ω) ∂ν = 0 := by
    rw [(p k).integral_comp_comm (hX.integrable one_le_two), hX0, map_zero]
  rw [hXk0, zero_mul]

/-- Fiberwise constancy under `condExpKernel P m`: any strongly `m`-measurable function `φ`
equals its value at `ω` `condExpKernel P m ω`-almost everywhere, for `P`-almost all `ω`. -/
theorem ae_condExpKernel_eq_of_stronglyMeasurable {Ω' F : Type*} {m : MeasurableSpace Ω'}
    [m0 : MeasurableSpace Ω'] [StandardBorelSpace Ω']
    {P : Measure Ω'} [IsFiniteMeasure P] (hm : m ≤ m0)
    [NormedAddCommGroup F] [SecondCountableTopology F]
    [MeasurableSpace F] [BorelSpace F]
    {φ : Ω' → F} (hφ : StronglyMeasurable[m] φ) :
    ∀ᵐ ω ∂P, ∀ᵐ y ∂(condExpKernel P m ω), φ y = φ ω := by
  have hφ_m : Measurable[m] φ := hφ.measurable
  have hdiff : @Measurable (Ω' × Ω') F (m.prod m0) _ (fun p ↦ φ p.2 - φ p.1) :=
    ((hφ_m.mono hm le_rfl).comp (@measurable_snd Ω' Ω' m m0)).sub
      (hφ_m.comp (@measurable_fst Ω' Ω' m m0))
  have hS_meas : MeasurableSet[m.prod m0] {p : Ω' × Ω' | φ p.2 = φ p.1} := by
    rw [show {p : Ω' × Ω' | φ p.2 = φ p.1} = (fun p : Ω' × Ω' ↦ φ p.2 - φ p.1) ⁻¹' {0} by
      ext p; simp [sub_eq_zero]]
    exact hdiff (measurableSet_singleton 0)
  have hdiag : @Measurable Ω' (Ω' × Ω') m0 (m.prod m0) Function.diag :=
    (measurable_id'' hm).prodMk measurable_id
  have hzero : ((P.trim hm) ⊗ₘ condExpKernel P m) {p : Ω' × Ω' | φ p.2 = φ p.1}ᶜ = 0 := by
    rw [compProd_trim_condExpKernel hm, Measure.map_apply hdiag hS_meas.compl,
      show Function.diag ⁻¹' {p : Ω' × Ω' | φ p.2 = φ p.1}ᶜ = (∅ : Set Ω') by ext ω; simp,
      measure_empty]
  have hae : ∀ᵐ p ∂((P.trim hm) ⊗ₘ condExpKernel P m), φ p.2 = φ p.1 := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hzero] with p hp; simpa using hp
  exact ae_of_ae_trim hm ((Measure.ae_compProd_iff hS_meas).mp hae)

/-- Pairwise conditional independence under `condExpKernel` extracted from `iCondIndepFun`. -/
theorem ae_indepFun_condExpKernel_of_iCondIndepFun {Ω' Z' : Type*} {m' : MeasurableSpace Ω'}
    [m0 : MeasurableSpace Ω'] [StandardBorelSpace Ω'] [MeasurableSpace Z']
    [MeasurableSpace.CountableOrCountablyGenerated Ω' (Z' × Z')]
    {P : Measure Ω'} [IsProbabilityMeasure P]
    (hm' : m' ≤ m0) {f : Fin n → Ω' → Z'}
    (hmeas : ∀ i, Measurable (f i)) (hind : iCondIndepFun m' hm' f P)
    {i j : Fin n} (hij : i ≠ j) :
    ∀ᵐ ω ∂P, (f i) ⟂ᵢ[(condExpKernel P m' ω)] (f j) := by
  have hpair := (condIndepFun_iff_map_prod_eq_prod_map_map (hmeas i) (hmeas j)).mp
    (hind.condIndepFun hij)
  have hae : ∀ᵐ ω ∂P,
      (condExpKernel P m' ω).map (fun x ↦ (f i x, f j x)) =
        ((condExpKernel P m' ω).map (f i)).prod ((condExpKernel P m' ω).map (f j)) := by
    filter_upwards [ae_of_ae_trim hm' hpair] with ω hω
    simpa [Kernel.prod_apply, Kernel.map_apply, hmeas i, hmeas j, (hmeas i).prodMk (hmeas j)]
      using hω
  filter_upwards [hae] with ω hω
  exact (indepFun_iff_map_prod_eq_prod_map_map (hmeas i).aemeasurable
    (hmeas j).aemeasurable).mpr hω

private lemma continuous_g_eval [PseudoMetricSpace Z] {L : ℝ}
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
    (hsmooth : IsJointlySmoothLoss L ℓ g) :
    Continuous (fun p : EuclideanSpace ℝ (Fin d) × Z ↦ g p.1 p.2) := by
  rw [Metric.continuous_iff]
  intro p ε hε
  refine ⟨ε / (2 * L + 1), div_pos hε (by linarith [hsmooth.1]), fun q hq ↦ ?_⟩
  have hdist : ‖p.1 - q.1‖ + dist p.2 q.2 ≤ 2 * dist q p := by
    have h1 : dist q.1 p.1 ≤ dist q p := le_max_left _ _
    have h2 : dist q.2 p.2 ≤ dist q p := le_max_right _ _
    rw [dist_comm p.2 q.2, norm_sub_rev, ← dist_eq_norm]
    linarith
  have hlip := hsmooth.2.2 p.1 q.1 p.2 q.2
  rw [dist_eq_norm, norm_sub_rev]
  calc ‖g p.1 p.2 - g q.1 q.2‖ ≤ L * (‖p.1 - q.1‖ + dist p.2 q.2) := hlip
    _ ≤ L * (2 * dist q p) := mul_le_mul_of_nonneg_left hdist hsmooth.1.le
    _ < L * (2 * (ε / (2 * L + 1))) := by
        gcongr
        exact hsmooth.1
    _ ≤ ε := by
        have hden : 0 < 2 * L + 1 := by linarith [hsmooth.1]
        rw [← mul_assoc, mul_comm L 2, mul_div_assoc', div_le_iff₀ hden]
        nlinarith

private lemma measurable_g_eval {α : Type*} [MeasurableSpace α] [MeasurableSpace Z]
    [PseudoMetricSpace Z] [SecondCountableTopology Z] [OpensMeasurableSpace Z] {L : ℝ}
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
    (hsmooth : IsJointlySmoothLoss L ℓ g)
    {u : α → EuclideanSpace ℝ (Fin d)} (hu : Measurable u)
    {v : α → Z} (hv : Measurable v) :
    Measurable (fun a ↦ g (u a) (v a)) :=
  (continuous_g_eval hsmooth).measurable.comp (hu.prodMk hv)

private lemma continuous_expectedGrad_diag [MeasurableSpace Z] [PseudoMetricSpace Z]
    [SecondCountableTopology Z] [OpensMeasurableSpace Z]
    {D : Fin n → EuclideanSpace ℝ (Fin d) → Measure Z}
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
    {L : ℝ} {ε : Fin n → ℝ}
    (hgrad : HasExpectedGradient D ℓ g)
    (hsmooth : IsJointlySmoothLoss L ℓ g)
    (hsens : IsAgentSensitive D ε) (i : Fin n) :
    Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ expectedGrad D g i x x) := by
  rw [Metric.continuous_iff]
  intro x r hr
  have hden : 0 < L * (1 + ε i) + 1 := by
    have hεi := (hsens i).1
    have hL := hsmooth.1
    positivity
  refine ⟨r / (L * (1 + ε i) + 1), div_pos hr hden, fun y hy ↦ ?_⟩
  have hPx : IsProbabilityMeasure (D i x) := hgrad.1 i x
  have hPy : IsProbabilityMeasure (D i y) := hgrad.1 i y
  have h1 : ‖expectedGrad D g i y x - expectedGrad D g i x x‖ ≤ L * ‖y - x‖ := by
    rw [expectedGrad_def, expectedGrad_def]
    exact Performative.norm_integral_sub_integral_le_of_pointwise
      (fun z ↦ by simpa only [dist_self, add_zero] using hsmooth.2.2 y x z z)
      (hgrad.2.2.1 i y x) (hgrad.2.2.1 i x x)
  have h2 : ‖expectedGrad D g i y y - expectedGrad D g i y x‖ ≤ L * ε i * ‖y - x‖ := by
    rw [expectedGrad_def, expectedGrad_def]
    have hlip_z : ∀ z₁ z₂ : Z, ‖g y z₁ - g y z₂‖ ≤ L * dist z₁ z₂ := fun z₁ z₂ ↦ by
      simpa only [sub_self, norm_zero, zero_add] using hsmooth.2.2 y y z₁ z₂
    have hd := Performative.norm_integral_grad_sub_le_of_isEpsilonSensitive (g := g) (x := y)
      (hsens i).2 hsmooth.1.le hlip_z measurable_edist (hgrad.2.2.1 i y y) (hgrad.2.2.1 i y x)
    rwa [dist_eq_norm] at hd
  have htri : ‖expectedGrad D g i y y - expectedGrad D g i x x‖ ≤
      L * (1 + ε i) * ‖y - x‖ := by
    calc ‖expectedGrad D g i y y - expectedGrad D g i x x‖
        = ‖(expectedGrad D g i y y - expectedGrad D g i y x) +
            (expectedGrad D g i y x - expectedGrad D g i x x)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖expectedGrad D g i y y - expectedGrad D g i y x‖ +
            ‖expectedGrad D g i y x - expectedGrad D g i x x‖ := norm_add_le _ _
      _ ≤ L * ε i * ‖y - x‖ + L * ‖y - x‖ := add_le_add h2 h1
      _ = L * (1 + ε i) * ‖y - x‖ := by ring
  rw [dist_eq_norm] at hy ⊢
  calc ‖expectedGrad D g i y y - expectedGrad D g i x x‖ ≤ L * (1 + ε i) * ‖y - x‖ := htri
    _ ≤ (L * (1 + ε i) + 1) * ‖y - x‖ := by nlinarith [norm_nonneg (y - x)]
    _ < (L * (1 + ε i) + 1) * (r / (L * (1 + ε i) + 1)) :=
        mul_lt_mul_of_pos_left hy hden
    _ = r := mul_div_cancel₀ _ hden.ne'

/-- Jointly-strong measurability and `L²(P)` integrability of
`ω ↦ expectedGrad D g i (θ t i ω) (θ t i ω)` for a `DSGD-GD` trajectory under
`HasExpectedGradient`, `A2`, and `A3`. -/
theorem memLp_expectedGrad_self [StandardBorelSpace Ω] [MeasurableSpace Z]
    [PseudoMetricSpace Z] [SecondCountableTopology Z] [OpensMeasurableSpace Z]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {W : ℕ → Matrix (Fin n) (Fin n) ℝ} {γ : ℕ → ℝ}
    {D : Fin n → EuclideanSpace ℝ (Fin d) → Measure Z}
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
    {θ : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d)}
    {Zrv : ℕ → Fin n → Ω → Z}
    {L : ℝ} {ε : Fin n → ℝ}
    (hgrad : HasExpectedGradient D ℓ g)
    (hsmooth : IsJointlySmoothLoss L ℓ g)
    (hsens : IsAgentSensitive D ε)
    (htraj : IsDsgdGdTrajectory P ℱ W γ D g θ Zrv)
    (t : ℕ) (i : Fin n) :
    StronglyMeasurable[ℱ t] (fun ω ↦ expectedGrad D g i (θ t i ω) (θ t i ω)) ∧
      MemLp (fun ω ↦ expectedGrad D g i (θ t i ω) (θ t i ω)) 2 P := by
  have hmeas_ft : StronglyMeasurable[ℱ t] (fun ω ↦ expectedGrad D g i (θ t i ω) (θ t i ω)) :=
    (continuous_expectedGrad_diag hgrad hsmooth hsens i).stronglyMeasurable.comp_measurable
      (htraj.1 t i).measurable
  refine ⟨hmeas_ft, ?_⟩
  have hmeas_u : StronglyMeasurable (fun ω ↦ expectedGrad D g i (θ t i ω) (θ t i ω)) :=
    hmeas_ft.mono (ℱ.le t)
  have hle : ∀ ω, ‖expectedGrad D g i (θ t i ω) (θ t i ω)‖ ≤
      L * (1 + ε i) * ‖θ t i ω‖ + ‖expectedGrad D g i 0 0‖ := fun ω ↦ by
    have hPω : IsProbabilityMeasure (D i (θ t i ω)) := hgrad.1 i (θ t i ω)
    have hP0 : IsProbabilityMeasure (D i 0) := hgrad.1 i 0
    have h1 : ‖expectedGrad D g i (θ t i ω) 0 - expectedGrad D g i 0 0‖ ≤ L * ‖θ t i ω‖ := by
      rw [expectedGrad_def, expectedGrad_def]
      simpa only [sub_zero] using Performative.norm_integral_sub_integral_le_of_pointwise
        (fun z ↦ by simpa only [dist_self, add_zero] using hsmooth.2.2 (θ t i ω) 0 z z)
        (hgrad.2.2.1 i (θ t i ω) 0) (hgrad.2.2.1 i 0 0)
    have h2 : ‖expectedGrad D g i (θ t i ω) (θ t i ω) - expectedGrad D g i (θ t i ω) 0‖ ≤
        L * ε i * ‖θ t i ω‖ := by
      rw [expectedGrad_def, expectedGrad_def]
      have hlip_z : ∀ z₁ z₂ : Z, ‖g (θ t i ω) z₁ - g (θ t i ω) z₂‖ ≤ L * dist z₁ z₂ :=
        fun z₁ z₂ ↦ by
          simpa only [sub_self, norm_zero, zero_add] using
            hsmooth.2.2 (θ t i ω) (θ t i ω) z₁ z₂
      have hd := Performative.norm_integral_grad_sub_le_of_isEpsilonSensitive
        (g := g) (x := θ t i ω) (hsens i).2 hsmooth.1.le hlip_z measurable_edist
        (hgrad.2.2.1 i (θ t i ω) (θ t i ω)) (hgrad.2.2.1 i (θ t i ω) 0)
      rwa [dist_eq_norm, sub_zero] at hd
    have htri1 := norm_add_le (expectedGrad D g i (θ t i ω) (θ t i ω) - expectedGrad D g i 0 0)
      (expectedGrad D g i 0 0)
    rw [sub_add_cancel] at htri1
    have htri2 := norm_add_le
      (expectedGrad D g i (θ t i ω) (θ t i ω) - expectedGrad D g i (θ t i ω) 0)
      (expectedGrad D g i (θ t i ω) 0 - expectedGrad D g i 0 0)
    rw [sub_add_sub_cancel] at htri2
    linarith
  have hmem_rhs : MemLp (fun ω ↦ L * (1 + ε i) * ‖θ t i ω‖ + ‖expectedGrad D g i 0 0‖) 2 P :=
    ((htraj.2.1 t i).norm.const_mul (L * (1 + ε i))).add (memLp_const _)
  exact hmem_rhs.mono hmeas_u.aestronglyMeasurable
    (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (by
        have hL := hsmooth.1
        have hεi := (hsens i).1
        positivity)]
      exact hle ω)

/-- Square-integrability of `g (θ t i ·) (Zrv (t + 1) i ·)` under `P`
when `A2`, `A3`, `A5`, and `IsDsgdGdTrajectory` hold. -/
theorem memLp_grad_dsgdGd [StandardBorelSpace Ω] [MeasurableSpace Z] [PseudoMetricSpace Z]
    [SecondCountableTopology Z] [OpensMeasurableSpace Z]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {W : ℕ → Matrix (Fin n) (Fin n) ℝ} {γ : ℕ → ℝ}
    {D : Fin n → EuclideanSpace ℝ (Fin d) → Measure Z}
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
    {θ : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d)}
    {Zrv : ℕ → Fin n → Ω → Z}
    {L σ : ℝ} {ε : Fin n → ℝ} {θps : EuclideanSpace ℝ (Fin d)}
    (hgrad : HasExpectedGradient D ℓ g)
    (hsmooth : IsJointlySmoothLoss L ℓ g)
    (hsens : IsAgentSensitive D ε)
    (hmom : HasLinearGrowthSecondMoment D g θps σ)
    (htraj : IsDsgdGdTrajectory P ℱ W γ D g θ Zrv)
    (t : ℕ) (i : Fin n) :
    MemLp (fun ω ↦ g (θ t i ω) (Zrv (t + 1) i ω)) 2 P := by
  have hZ_meas : Measurable (Zrv (t + 1) i) := (htraj.2.2.1 t i).mono (ℱ.le (t + 1)) le_rfl
  have hθ_meas : Measurable (θ t i) := (htraj.1 t i).measurable.mono (ℱ.le t) le_rfl
  have hmeas_g : Measurable (fun ω ↦ g (θ t i ω) (Zrv (t + 1) i ω)) :=
    measurable_g_eval hsmooth hθ_meas hZ_meas
  obtain ⟨hmeas_exp_ft, hmem_exp⟩ := memLp_expectedGrad_self hgrad hsmooth hsens htraj t i
  have hmeas_exp : Measurable (fun ω ↦ expectedGrad D g i (θ t i ω) (θ t i ω)) :=
    hmeas_exp_ft.measurable.mono (ℱ.le t) le_rfl
  let noise : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
    g (θ t i ω) (Zrv (t + 1) i ω) - expectedGrad D g i (θ t i ω) (θ t i ω)
  have hmeas_n : Measurable noise := hmeas_g.sub hmeas_exp
  have hmeas_sq_e : Measurable (fun ω ↦ ENNReal.ofReal (‖noise ω‖ ^ 2)) :=
    ENNReal.measurable_ofReal.comp (hmeas_n.norm.pow_const 2)
  have hnoise_memLp : MemLp noise 2 P := by
    refine (memLp_two_iff_integrable_sq_norm hmeas_n.stronglyMeasurable.aestronglyMeasurable).mpr ?_
    refine ⟨(hmeas_n.norm.pow_const 2).stronglyMeasurable.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    simp_rw [Real.eNorm_eq_ofReal (sq_nonneg _)]
    have hdisint : ∫⁻ ω, ENNReal.ofReal (‖noise ω‖ ^ 2) ∂P =
        ∫⁻ ω, ∫⁻ y, ENNReal.ofReal (‖noise y‖ ^ 2) ∂(condExpKernel P (ℱ t) ω)
          ∂(P.trim (ℱ.le t)) := by
      conv_lhs => rw [← condExpKernel_comp_trim (μ := P) (ℱ.le t)]
      exact Measure.lintegral_bind (Kernel.aemeasurable _) hmeas_sq_e.aemeasurable
    have hconst := ae_condExpKernel_eq_of_stronglyMeasurable (ℱ.le t) (htraj.1 t i) (P := P)
    have hlaw := htraj.2.2.2.1 t i
    have hfiber : ∀ᵐ ω ∂P,
        ∫⁻ y, ENNReal.ofReal (‖noise y‖ ^ 2) ∂(condExpKernel P (ℱ t) ω) ≤
          ENNReal.ofReal (σ ^ 2 * (1 + ‖θ t i ω - θps‖ ^ 2)) := by
      filter_upwards [hconst, hlaw] with ω hω_const hω_law
      have hcongr : ∫⁻ y, ENNReal.ofReal (‖noise y‖ ^ 2) ∂(condExpKernel P (ℱ t) ω) =
          ∫⁻ y, ENNReal.ofReal
            (‖g (θ t i ω) (Zrv (t + 1) i y) - expectedGrad D g i (θ t i ω) (θ t i ω)‖ ^ 2)
            ∂(condExpKernel P (ℱ t) ω) := by
        refine lintegral_congr_ae ?_
        filter_upwards [hω_const] with y hy
        simp only [noise, hy]
      have hmeas_z : Measurable (fun z : Z ↦
          ENNReal.ofReal (‖g (θ t i ω) z - expectedGrad D g i (θ t i ω) (θ t i ω)‖ ^ 2)) :=
        ENNReal.measurable_ofReal.comp
          (((measurable_g_eval hsmooth measurable_const measurable_id).sub
            measurable_const).norm.pow_const 2)
      rw [hcongr, ← lintegral_map hmeas_z hZ_meas, hω_law,
        ← ofReal_integral_eq_lintegral_ofReal (hmom.2 i (θ t i ω)).1
          (ae_of_all _ fun _ ↦ sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hmom.2 i (θ t i ω)).2
    have htrim_ae : ∀ᵐ ω ∂(P.trim (ℱ.le t)),
        ∫⁻ y, ENNReal.ofReal (‖noise y‖ ^ 2) ∂(condExpKernel P (ℱ t) ω) ≤
          ENNReal.ofReal (σ ^ 2 * (1 + ‖θ t i ω - θps‖ ^ 2)) := by
      have hmeas_lhs : Measurable[ℱ t]
          (fun ω ↦ ∫⁻ y, ENNReal.ofReal (‖noise y‖ ^ 2) ∂(condExpKernel P (ℱ t) ω)) :=
        hmeas_sq_e.lintegral_kernel
      have hmeas_rhs : Measurable[ℱ t]
          (fun ω ↦ ENNReal.ofReal (σ ^ 2 * (1 + ‖θ t i ω - θps‖ ^ 2))) :=
        ENNReal.measurable_ofReal.comp
          (measurable_const.mul (measurable_const.add
            (((htraj.1 t i).sub stronglyMeasurable_const).norm.pow 2).measurable))
      have hs : MeasurableSet[ℱ t] {ω |
          ¬ ∫⁻ y, ENNReal.ofReal (‖noise y‖ ^ 2) ∂(condExpKernel P (ℱ t) ω) ≤
              ENNReal.ofReal (σ ^ 2 * (1 + ‖θ t i ω - θps‖ ^ 2))} :=
        (measurableSet_le hmeas_lhs hmeas_rhs).compl
      rw [ae_iff, trim_measurableSet_eq (ℱ.le t) hs]
      exact ae_iff.mp hfiber
    have hbound_int : Integrable (fun ω ↦ σ ^ 2 * (1 + ‖θ t i ω - θps‖ ^ 2)) P := by
      have hsub_mem : MemLp (fun ω ↦ θ t i ω - θps) 2 P := (htraj.2.1 t i).sub (memLp_const θps)
      exact ((integrable_const (1 : ℝ)).add (hsub_mem.integrable_norm_pow (by norm_num))).const_mul
        (σ ^ 2)
    have hrhs_meas_ft : Measurable[ℱ t]
        (fun ω ↦ ENNReal.ofReal (σ ^ 2 * (1 + ‖θ t i ω - θps‖ ^ 2))) :=
      ENNReal.measurable_ofReal.comp
        (measurable_const.mul (measurable_const.add
          (((htraj.1 t i).sub stronglyMeasurable_const).norm.pow 2).measurable))
    calc ∫⁻ ω, ENNReal.ofReal (‖noise ω‖ ^ 2) ∂P
        = ∫⁻ ω, ∫⁻ y, ENNReal.ofReal (‖noise y‖ ^ 2) ∂(condExpKernel P (ℱ t) ω)
            ∂(P.trim (ℱ.le t)) := hdisint
      _ ≤ ∫⁻ ω, ENNReal.ofReal (σ ^ 2 * (1 + ‖θ t i ω - θps‖ ^ 2)) ∂(P.trim (ℱ.le t)) :=
          lintegral_mono_ae htrim_ae
      _ = ∫⁻ ω, ENNReal.ofReal (σ ^ 2 * (1 + ‖θ t i ω - θps‖ ^ 2)) ∂P :=
          lintegral_trim (ℱ.le t) hrhs_meas_ft
      _ = ENNReal.ofReal (∫ ω, σ ^ 2 * (1 + ‖θ t i ω - θps‖ ^ 2) ∂P) :=
          (ofReal_integral_eq_lintegral_ofReal hbound_int
            (ae_of_all _ fun _ ↦ by positivity)).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hsum := hnoise_memLp.add hmem_exp
  refine hsum.congr_norm (hmeas_g.stronglyMeasurable.aestronglyMeasurable)
    (ae_of_all _ fun ω ↦ ?_)
  simp [noise]

/-- Conditional expectation of the local stochastic gradient at step `t` equals the local expected
gradient almost surely (Eq. (7) at `main.tex:361` + Eq. (5) at `main.tex:333`). -/
theorem condExp_grad_ae_eq [StandardBorelSpace Ω] [MeasurableSpace Z] [PseudoMetricSpace Z]
    [SecondCountableTopology Z] [OpensMeasurableSpace Z]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {W : ℕ → Matrix (Fin n) (Fin n) ℝ} {γ : ℕ → ℝ}
    {D : Fin n → EuclideanSpace ℝ (Fin d) → Measure Z}
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
    {θ : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d)}
    {Zrv : ℕ → Fin n → Ω → Z}
    {L σ : ℝ} {ε : Fin n → ℝ} {θps : EuclideanSpace ℝ (Fin d)}
    (hgrad : HasExpectedGradient D ℓ g)
    (hsmooth : IsJointlySmoothLoss L ℓ g)
    (hsens : IsAgentSensitive D ε)
    (hmom : HasLinearGrowthSecondMoment D g θps σ)
    (htraj : IsDsgdGdTrajectory P ℱ W γ D g θ Zrv)
    (t : ℕ) (i : Fin n) :
    P[fun ω ↦ g (θ t i ω) (Zrv (t + 1) i ω) | ℱ t] =ᵐ[P]
      fun ω ↦ expectedGrad D g i (θ t i ω) (θ t i ω) := by
  have hZ_meas : Measurable (Zrv (t + 1) i) := (htraj.2.2.1 t i).mono (ℱ.le (t + 1)) le_rfl
  have hint : Integrable (fun ω ↦ g (θ t i ω) (Zrv (t + 1) i ω)) P :=
    (memLp_grad_dsgdGd hgrad hsmooth hsens hmom htraj t i).integrable one_le_two
  have hker := condExp_ae_eq_integral_condExpKernel (ℱ.le t) hint
  have hconst := ae_condExpKernel_eq_of_stronglyMeasurable (ℱ.le t) (htraj.1 t i) (P := P)
  have hlaw := htraj.2.2.2.1 t i
  filter_upwards [hker, hconst, hlaw] with ω hω_ker hω_const hω_law
  rw [hω_ker]
  have hmeas_y : Measurable (fun z : Z ↦ g (θ t i ω) z) :=
    measurable_g_eval hsmooth measurable_const measurable_id
  have hcongr : ∫ y, g (θ t i y) (Zrv (t + 1) i y) ∂(condExpKernel P (ℱ t) ω) =
      ∫ y, g (θ t i ω) (Zrv (t + 1) i y) ∂(condExpKernel P (ℱ t) ω) := by
    refine integral_congr_ae ?_
    filter_upwards [hω_const] with y hy
    rw [hy]
  rw [hcongr, ← integral_map hZ_meas.aemeasurable hmeas_y.aestronglyMeasurable, hω_law,
    expectedGrad_def]

/-- Conditional second-moment bound for the sum of local stochastic gradient noises across
conditionally independent agents (Eq. (34) at `main.tex:899`). -/
theorem condExp_sum_noise_norm_sq_ae_le [StandardBorelSpace Ω] [MeasurableSpace Z]
    [PseudoMetricSpace Z] [SecondCountableTopology Z] [BorelSpace Z]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {W : ℕ → Matrix (Fin n) (Fin n) ℝ} {γ : ℕ → ℝ}
    {D : Fin n → EuclideanSpace ℝ (Fin d) → Measure Z}
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
    {θ : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d)}
    {Zrv : ℕ → Fin n → Ω → Z}
    {L σ : ℝ} {ε : Fin n → ℝ} {θps : EuclideanSpace ℝ (Fin d)}
    (hgrad : HasExpectedGradient D ℓ g)
    (hsmooth : IsJointlySmoothLoss L ℓ g)
    (hsens : IsAgentSensitive D ε)
    (hmom : HasLinearGrowthSecondMoment D g θps σ)
    (htraj : IsDsgdGdTrajectory P ℱ W γ D g θ Zrv)
    (t : ℕ) :
    (∀ i : Fin n,
      P[fun ω ↦
        ‖g (θ t i ω) (Zrv (t + 1) i ω) - expectedGrad D g i (θ t i ω) (θ t i ω)‖ ^ 2 | ℱ t]
        ≤ᵐ[P] fun ω ↦ σ ^ 2 * (1 + ‖θ t i ω - θps‖ ^ 2)) ∧
    (P[fun ω ↦ ‖∑ i : Fin n,
        (g (θ t i ω) (Zrv (t + 1) i ω) - expectedGrad D g i (θ t i ω) (θ t i ω))‖ ^ 2 | ℱ t]
      ≤ᵐ[P] fun ω ↦ ∑ i : Fin n, σ ^ 2 * (1 + ‖θ t i ω - θps‖ ^ 2)) := by
  let ξ : Fin n → Ω → EuclideanSpace ℝ (Fin d) := fun i ω ↦
    g (θ t i ω) (Zrv (t + 1) i ω) - expectedGrad D g i (θ t i ω) (θ t i ω)
  have hZ_meas : ∀ i, Measurable (Zrv (t + 1) i) := fun i ↦
    (htraj.2.2.1 t i).mono (ℱ.le (t + 1)) le_rfl
  have hξ_memLp : ∀ i, MemLp (ξ i) 2 P := fun i ↦
    (memLp_grad_dsgdGd hgrad hsmooth hsens hmom htraj t i).sub
      (memLp_expectedGrad_self hgrad hsmooth hsens htraj t i).2
  have hdiag : ∀ i : Fin n,
      P[fun ω ↦ ‖ξ i ω‖ ^ 2 | ℱ t] ≤ᵐ[P] fun ω ↦ σ ^ 2 * (1 + ‖θ t i ω - θps‖ ^ 2) := by
    intro i
    have hint_sq : Integrable (fun ω ↦ ‖ξ i ω‖ ^ 2) P :=
      (hξ_memLp i).integrable_norm_pow (by norm_num)
    have hker := condExp_ae_eq_integral_condExpKernel (ℱ.le t) hint_sq
    have hconst := ae_condExpKernel_eq_of_stronglyMeasurable (ℱ.le t) (htraj.1 t i) (P := P)
    have hlaw := htraj.2.2.2.1 t i
    filter_upwards [hker, hconst, hlaw] with ω hω_ker hω_const hω_law
    rw [hω_ker]
    have hcongr : ∫ y, ‖ξ i y‖ ^ 2 ∂(condExpKernel P (ℱ t) ω) =
        ∫ y, ‖g (θ t i ω) (Zrv (t + 1) i y) - expectedGrad D g i (θ t i ω) (θ t i ω)‖ ^ 2
          ∂(condExpKernel P (ℱ t) ω) := by
      refine integral_congr_ae ?_
      filter_upwards [hω_const] with y hy
      simp only [ξ, hy]
    have hmeas_z : Measurable (fun z : Z ↦
        ‖g (θ t i ω) z - expectedGrad D g i (θ t i ω) (θ t i ω)‖ ^ 2) :=
      (((measurable_g_eval hsmooth measurable_const measurable_id).sub
        measurable_const).norm.pow_const 2)
    rw [hcongr, ← integral_map (hZ_meas i).aemeasurable hmeas_z.aestronglyMeasurable, hω_law]
    exact (hmom.2 i (θ t i ω)).2
  refine ⟨hdiag, ?_⟩
  have hsum_memLp : MemLp (fun ω ↦ ∑ i : Fin n, ξ i ω) 2 P :=
    memLp_finsetSum Finset.univ fun i _ ↦ hξ_memLp i
  have hint_sum_sq : Integrable (fun ω ↦ ‖∑ i : Fin n, ξ i ω‖ ^ 2) P :=
    hsum_memLp.integrable_norm_pow (by norm_num)
  have hker_sum := condExp_ae_eq_integral_condExpKernel (ℱ.le t) hint_sum_sq
  have hconst_all : ∀ᵐ ω ∂P, ∀ i : Fin n, ∀ᵐ y ∂(condExpKernel P (ℱ t) ω),
      θ t i y = θ t i ω :=
    ae_all_iff.mpr fun i ↦ ae_condExpKernel_eq_of_stronglyMeasurable (ℱ.le t) (htraj.1 t i)
  have hlaw_all : ∀ᵐ ω ∂P, ∀ i : Fin n,
      Measure.map (Zrv (t + 1) i) (condExpKernel P (ℱ t) ω) = D i (θ t i ω) :=
    ae_all_iff.mpr fun i ↦ htraj.2.2.2.1 t i
  have hind_all : ∀ᵐ ω ∂P, ∀ i j : Fin n, i ≠ j →
      (Zrv (t + 1) i) ⟂ᵢ[(condExpKernel P (ℱ t) ω)] (Zrv (t + 1) j) :=
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ by
      by_cases hij : i = j
      · exact Filter.Eventually.of_forall fun _ hne ↦ (hne hij).elim
      · filter_upwards [ae_indepFun_condExpKernel_of_iCondIndepFun (ℱ.le t) hZ_meas
          (htraj.2.2.2.2.1 t) hij] with ω hω _ using hω
  filter_upwards [hker_sum, hconst_all, hlaw_all, hind_all] with ω hω_ker hω_const hω_law hω_ind
  rw [hω_ker]
  let ν : Measure Ω := condExpKernel P (ℱ t) ω
  let η : Fin n → Ω → EuclideanSpace ℝ (Fin d) := fun i y ↦
    g (θ t i ω) (Zrv (t + 1) i y) - expectedGrad D g i (θ t i ω) (θ t i ω)
  have hcongr_sum : ∫ y, ‖∑ i : Fin n, ξ i y‖ ^ 2 ∂ν = ∫ y, ‖∑ i : Fin n, η i y‖ ^ 2 ∂ν := by
    refine integral_congr_ae ?_
    filter_upwards [ae_all_iff.mpr hω_const] with y hy
    simp only [ξ, η, hy]
  rw [hcongr_sum]
  have hη_memLp : ∀ i : Fin n, MemLp (η i) 2 ν := fun i ↦ by
    have hmeas_z : Measurable (fun z : Z ↦
        g (θ t i ω) z - expectedGrad D g i (θ t i ω) (θ t i ω)) :=
      (measurable_g_eval hsmooth measurable_const measurable_id).sub measurable_const
    have hmeas_η : Measurable (η i) := hmeas_z.comp (hZ_meas i)
    refine (memLp_two_iff_integrable_sq_norm hmeas_η.stronglyMeasurable.aestronglyMeasurable).mpr ?_
    have hint_D : Integrable (fun z ↦
        ‖g (θ t i ω) z - expectedGrad D g i (θ t i ω) (θ t i ω)‖ ^ 2) (D i (θ t i ω)) :=
      (hmom.2 i (θ t i ω)).1
    rw [← hω_law i] at hint_D
    exact (integrable_map_measure (hmeas_z.norm.pow_const 2).aestronglyMeasurable
      (hZ_meas i).aemeasurable).mp hint_D
  have hη_zero : ∀ i : Fin n, ∫ y, η i y ∂ν = 0 := fun i ↦ by
    have hmeas_g_z : Measurable (fun z : Z ↦ g (θ t i ω) z) :=
      measurable_g_eval hsmooth measurable_const measurable_id
    have hint_g_ν : Integrable (fun y ↦ g (θ t i ω) (Zrv (t + 1) i y)) ν := by
      have hint_g_D : Integrable (g (θ t i ω)) (D i (θ t i ω)) := hgrad.2.2.1 i (θ t i ω) (θ t i ω)
      rw [← hω_law i] at hint_g_D
      exact (integrable_map_measure hmeas_g_z.aestronglyMeasurable
        (hZ_meas i).aemeasurable).mp hint_g_D
    have hPν : IsProbabilityMeasure ν := inferInstance
    simp only [η]
    rw [integral_sub hint_g_ν (integrable_const _),
      ← integral_map (hZ_meas i).aemeasurable hmeas_g_z.aestronglyMeasurable, hω_law i,
      integral_const, probReal_univ, one_smul, ← expectedGrad_def, sub_self]
  have hexpand : ∀ y, ‖∑ i : Fin n, η i y‖ ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n, ⟪η i y, η j y⟫_ℝ := fun y ↦ by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    exact Finset.sum_congr rfl fun i _ ↦ inner_sum _ _ _
  simp_rw [hexpand]
  have hint_ij : ∀ i j : Fin n, Integrable (fun y ↦ ⟪η i y, η j y⟫_ℝ) ν := fun i j ↦
    memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 (hη_memLp i) (hη_memLp j))
  rw [integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hint_ij i j]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun j _ ↦ hint_ij i j]
  have hcross : ∀ j : Fin n, j ≠ i → ∫ y, ⟪η i y, η j y⟫_ℝ ∂ν = 0 := fun j hji ↦ by
    have hmeas_gi : Measurable (fun z : Z ↦
        g (θ t i ω) z - expectedGrad D g i (θ t i ω) (θ t i ω)) :=
      (measurable_g_eval hsmooth measurable_const measurable_id).sub measurable_const
    have hmeas_gj : Measurable (fun z : Z ↦
        g (θ t j ω) z - expectedGrad D g j (θ t j ω) (θ t j ω)) :=
      (measurable_g_eval hsmooth measurable_const measurable_id).sub measurable_const
    have hind_η : (η i) ⟂ᵢ[ν] (η j) :=
      (hω_ind i j hji.symm).comp hmeas_gi hmeas_gj
    exact integral_inner_eq_zero_of_indepFun hind_η (hη_memLp i) (hη_memLp j) (hη_zero i)
  rw [Finset.sum_eq_single i (fun j _ hji ↦ hcross j hji)
    (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
  simp_rw [real_inner_self_eq_norm_sq]
  have hmeas_sq_z : Measurable (fun z : Z ↦
      ‖g (θ t i ω) z - expectedGrad D g i (θ t i ω) (θ t i ω)‖ ^ 2) :=
    ((measurable_g_eval hsmooth measurable_const measurable_id).sub
      measurable_const).norm.pow_const 2
  change ∫ y, ‖g (θ t i ω) (Zrv (t + 1) i y) - expectedGrad D g i (θ t i ω) (θ t i ω)‖ ^ 2 ∂ν ≤
    σ ^ 2 * (1 + ‖θ t i ω - θps‖ ^ 2)
  rw [← integral_map (hZ_meas i).aemeasurable hmeas_sq_z.aestronglyMeasurable, hω_law i]
  exact (hmom.2 i (θ t i ω)).2

end StochasticTrajectory

end Papers.arxiv_2209_03811
