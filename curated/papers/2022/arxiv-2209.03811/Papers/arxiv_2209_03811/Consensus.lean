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

public import Papers.arxiv_2209_03811.Trajectory

import Papers.arxiv_2209_03811.Descent
import Papers.arxiv_2209_03811.Existence
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Consensus Error Bounds (`arXiv:2209.03811v1`, Lemma 4 & Appendix C)

Conditional and unconditional one-step consensus-error contraction bounds (`Lemma 4`,
`main.tex:540-549`) under `A2`--`A6`, the tightened variants `consensus_lemma_tight_expectation`
and `consensus_lemma_tight_expectation_exact` (with constants `9 / 2` and `6` yielding Eq. (17)
at `main.tex:480` in `Convergence.lean`), and the projected-gradient second-moment bound
(`main.tex:1044`) reused in time-varying graph and no-`A6` analyses, from Qiang Li, Chung-Yiu Yau,
and Hoi-To Wai, *Multi-agent Performative Prediction with Greedy Deployment and Consensus Seeking
Agents* (`arXiv:2209.03811v1`, 2022-09-08).

## Main declarations

* `Papers.arxiv_2209_03811.condExp_proj_grad_norm_sq_tight_ae_le`,
  `Papers.arxiv_2209_03811.condExp_proj_grad_norm_sq_ae_le`: conditional bounds on the
  consensus-projected stochastic gradient norm squared (`main.tex:1044` and its tight `(9/2, 6)`
  two-term Young refinement).
* `Papers.arxiv_2209_03811.consensus_lemma`,
  `Papers.arxiv_2209_03811.consensus_lemma_expectation`: `Lemma 4` (`main.tex:540-549`).
* `Papers.arxiv_2209_03811.consensus_lemma_tight_expectation`,
  `Papers.arxiv_2209_03811.consensus_lemma_tight_expectation_exact`: refined expectation forms
  yielding Eq. (17) (`main.tex:480`) verbatim.

## Source correspondence

* Section 3.1 (`main.tex:540-549`) and Appendix C (`main.tex:988-1088`).
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace Matrix.Norms.L2Operator MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2209_03811

section ConsensusHelpers

/-- Centered squared norm sum bounded by uncentered squared norm sum. -/
theorem sum_norm_sub_avg_sq_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} [NeZero n] (x : Fin n → E) :
    ∑ i : Fin n, ‖x i - (n : ℝ)⁻¹ • ∑ j : Fin n, x j‖ ^ 2 ≤ ∑ i : Fin n, ‖x i‖ ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  let μ : E := (n : ℝ)⁻¹ • ∑ j : Fin n, x j
  have hsum_inner : ∑ i : Fin n, ⟪x i, μ⟫_ℝ = (n : ℝ) * ‖μ‖ ^ 2 := by
    rw [← sum_inner]
    have hx : ∑ i : Fin n, x i = (n : ℝ) • μ := by
      dsimp [μ]
      rw [smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul]
    rw [hx, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hsq_id : ∑ i : Fin n, ‖x i - μ‖ ^ 2 = ∑ i : Fin n, ‖x i‖ ^ 2 - (n : ℝ) * ‖μ‖ ^ 2 := by
    have hpt : ∀ i : Fin n, ‖x i - μ‖ ^ 2 = ‖x i‖ ^ 2 - 2 * ⟪x i, μ⟫_ℝ + ‖μ‖ ^ 2 := fun i ↦
      norm_sub_sq_real (x i) μ
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_inner,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hnn : 0 ≤ (n : ℝ) * ‖μ‖ ^ 2 := mul_nonneg hn_pos.le (sq_nonneg _)
  change ∑ i : Fin n, ‖x i - μ‖ ^ 2 ≤ ∑ i : Fin n, ‖x i‖ ^ 2
  linarith only [hsq_id, hnn]

/-- Squared `ℓ²` norm of `kronIdMap (consensusProjMatrix (Fin n)) (WithLp.toLp 2 v)` expressed as
the sum of squared deviations from the agent mean. -/
theorem norm_kronIdMap_consensusProjMatrix_sq_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} (v : Fin n → E) :
    ‖Matrix.kronIdMap (Matrix.consensusProjMatrix (Fin n)) (WithLp.toLp 2 v)‖ ^ 2 =
      ∑ i : Fin n, ‖v i - (n : ℝ)⁻¹ • ∑ j : Fin n, v j‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.kronIdMap_apply]
  have hrow :
      ∑ j : Fin n, Matrix.consensusProjMatrix (Fin n) i j • (WithLp.toLp 2 v) j =
        v i - (n : ℝ)⁻¹ • ∑ j : Fin n, v j := by
    simp only [Matrix.consensusProjMatrix_apply, Fintype.card_fin, sub_smul, ite_smul, one_smul,
      zero_smul, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      ← Finset.smul_sum]
  rw [hrow]

/-- Young inequality for Kronecker contraction `‖kronIdMap (W - J) c - γ • p‖^2`, covering both
`ρ < 1` (`α = ρ / (1 - ρ)`) and the exact-consensus edge case `ρ = 1`. -/
theorem norm_kronIdMap_sub_young_sq_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ} (γ : ℝ)
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hWρ : ‖W - Matrix.completeConsensus (Fin n)‖ ≤ 1 - ρ)
    (c p : PiLp 2 fun _ : Fin n ↦ E) :
    ‖Matrix.kronIdMap (W - Matrix.completeConsensus (Fin n)) c - γ • p‖ ^ 2 ≤
      (1 - ρ) * ‖c‖ ^ 2 + (γ ^ 2 / ρ) * ‖p‖ ^ 2 := by
  let u := Matrix.kronIdMap (W - Matrix.completeConsensus (Fin n)) c
  let v := γ • p
  have hu : ‖u‖ ≤ (1 - ρ) * ‖c‖ :=
    (norm_kronIdMap_le_opNorm _ c).trans (mul_le_mul_of_nonneg_right hWρ (norm_nonneg c))
  have hv : ‖v‖ ^ 2 = γ ^ 2 * ‖p‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have htri : ‖u - v‖ ^ 2 ≤ (‖u‖ + ‖v‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2
  rcases hρ1.eq_or_lt with rfl | hρ_lt
  · simp only [sub_self, zero_mul, div_one] at hu ⊢
    have hu0 : ‖u‖ = 0 := le_antisymm hu (norm_nonneg _)
    rw [hu0, zero_add] at htri
    linarith only [htri, hv]
  · have h1ρ_pos : 0 < 1 - ρ := sub_pos.mpr hρ_lt
    let α : ℝ := ρ / (1 - ρ)
    have hα_pos : 0 < α := div_pos hρ0 h1ρ_pos
    have hyoung : (‖u‖ + ‖v‖) ^ 2 ≤ (1 + α) * ‖u‖ ^ 2 + (1 + α⁻¹) * ‖v‖ ^ 2 := by
      have hsq : 0 ≤ α⁻¹ * (α * ‖u‖ - ‖v‖) ^ 2 :=
        mul_nonneg (inv_nonneg.mpr hα_pos.le) (sq_nonneg _)
      have hid : α⁻¹ * (α * ‖u‖ - ‖v‖) ^ 2 =
          ((1 + α) * ‖u‖ ^ 2 + (1 + α⁻¹) * ‖v‖ ^ 2) - (‖u‖ + ‖v‖) ^ 2 := by
        field_simp [hα_pos.ne']
        ring
      linarith only [hsq, hid]
    have hcoef1 : (1 + α) * (1 - ρ) ^ 2 = 1 - ρ := by
      dsimp [α]
      field_simp [h1ρ_pos.ne']
      ring
    have hcoef2 : 1 + α⁻¹ = ρ⁻¹ := by
      dsimp [α]
      field_simp [hρ0.ne', h1ρ_pos.ne']
      ring
    have hu_sq : ‖u‖ ^ 2 ≤ (1 - ρ) ^ 2 * ‖c‖ ^ 2 := by
      have h := pow_le_pow_left₀ (norm_nonneg u) hu 2
      simpa only [mul_pow] using h
    have h1 : (1 + α) * ‖u‖ ^ 2 ≤ (1 - ρ) * ‖c‖ ^ 2 := by
      calc (1 + α) * ‖u‖ ^ 2
          ≤ (1 + α) * ((1 - ρ) ^ 2 * ‖c‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hu_sq (by linarith only [hα_pos])
        _ = ((1 + α) * (1 - ρ) ^ 2) * ‖c‖ ^ 2 := by ring
        _ = (1 - ρ) * ‖c‖ ^ 2 := by rw [hcoef1]
    have h2 : (1 + α⁻¹) * ‖v‖ ^ 2 = (γ ^ 2 / ρ) * ‖p‖ ^ 2 := by
      rw [hcoef2, hv, div_eq_mul_inv]
      ring
    linarith only [htri, hyoung, h1, h2]

end ConsensusHelpers

section ConsensusBounds

variable {Ω Z : Type*} {d n : ℕ} [mΩ : MeasurableSpace Ω]

/-- `L¹(P)` integrability of the consensus-projected stochastic gradient squared norm along a
`DSGD-GD` trajectory. -/
theorem memLp_proj_grad [StandardBorelSpace Ω] [MeasurableSpace Z] [PseudoMetricSpace Z]
    [SecondCountableTopology Z] [OpensMeasurableSpace Z]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {W : ℕ → Matrix (Fin n) (Fin n) ℝ} {γ : ℕ → ℝ}
    {D : Fin n → EuclideanSpace ℝ (Fin d) → Measure Z}
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
    {θ : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d)} {Zrv : ℕ → Fin n → Ω → Z}
    {L σ : ℝ} {ε : Fin n → ℝ} {θps : EuclideanSpace ℝ (Fin d)}
    (hgrad : HasExpectedGradient D ℓ g)
    (hsmooth : IsJointlySmoothLoss L ℓ g)
    (hsens : IsAgentSensitive D ε)
    (hmom : HasLinearGrowthSecondMoment D g θps σ)
    (htraj : IsDsgdGdTrajectory P ℱ W γ D g θ Zrv)
    (t : ℕ) :
    Integrable (fun ω ↦ ‖Matrix.kronIdMap (Matrix.consensusProjMatrix (Fin n))
      (WithLp.toLp 2 fun i ↦ g (θ t i ω) (Zrv (t + 1) i ω))‖ ^ 2) P := by
  have hg_mem : ∀ i : Fin n, MemLp (fun ω ↦ g (θ t i ω) (Zrv (t + 1) i ω)) 2 P := fun i ↦
    memLp_grad_dsgdGd hgrad hsmooth hsens hmom htraj t i
  have hg_sum : MemLp (fun ω ↦ ∑ j : Fin n, g (θ t j ω) (Zrv (t + 1) j ω)) 2 P :=
    memLp_finsetSum Finset.univ fun j _ ↦ hg_mem j
  have hg_avg : MemLp (fun ω ↦ (n : ℝ)⁻¹ • ∑ j : Fin n, g (θ t j ω) (Zrv (t + 1) j ω)) 2 P :=
    hg_sum.const_smul (n : ℝ)⁻¹
  have heq : (fun ω ↦ ‖Matrix.kronIdMap (Matrix.consensusProjMatrix (Fin n))
        (WithLp.toLp 2 fun i ↦ g (θ t i ω) (Zrv (t + 1) i ω))‖ ^ 2) =
      fun ω ↦ ∑ i : Fin n, ‖g (θ t i ω) (Zrv (t + 1) i ω) -
        (n : ℝ)⁻¹ • ∑ j : Fin n, g (θ t j ω) (Zrv (t + 1) j ω)‖ ^ 2 :=
    funext fun ω ↦ norm_kronIdMap_consensusProjMatrix_sq_eq _
  rw [heq]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    ((hg_mem i).sub hg_avg).integrable_norm_pow (by norm_num)

private lemma stronglyMeasurable_consensusError_sq [StandardBorelSpace Ω] [MeasurableSpace Z]
    {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℕ mΩ}
    {W : ℕ → Matrix (Fin n) (Fin n) ℝ} {γ : ℕ → ℝ}
    {D : Fin n → EuclideanSpace ℝ (Fin d) → Measure Z}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
    {θ : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d)} {Zrv : ℕ → Fin n → Ω → Z}
    (htraj : IsDsgdGdTrajectory P ℱ W γ D g θ Zrv) (t : ℕ) :
    StronglyMeasurable[ℱ t]
      (fun ω ↦ (n : ℝ)⁻¹ * ‖consensusError (fun i ↦ θ t i ω)‖ ^ 2) := by
  have hsum_ft : StronglyMeasurable[ℱ t] (fun ω ↦ ∑ j : Fin n, θ t j ω) :=
    Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ ↦ htraj.1 t j
  have havg_ft : StronglyMeasurable[ℱ t] (fun ω ↦ avgIterate (fun j ↦ θ t j ω)) := by
    simp_rw [avgIterate_def]
    exact hsum_ft.const_smul (n : ℝ)⁻¹
  have hsq_ft : StronglyMeasurable[ℱ t] (fun ω ↦ ‖consensusError (fun i ↦ θ t i ω)‖ ^ 2) := by
    simp_rw [norm_consensusError_sq]
    exact Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦
      ((htraj.1 t i).sub havg_ft).norm.pow 2
  exact hsq_ft.const_mul _

private lemma detTerm_proj_bound [NeZero n] [MeasurableSpace Z] [PseudoMetricSpace Z]
    {D : Fin n → EuclideanSpace ℝ (Fin d) → Measure Z}
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
    {L ς : ℝ} {ε : Fin n → ℝ} {θps : EuclideanSpace ℝ (Fin d)}
    (hgrad : HasExpectedGradient D ℓ g)
    (hsmooth : IsJointlySmoothLoss L ℓ g)
    (hsens : IsAgentSensitive D ε)
    (hhet : HasLinearGrowthHeterogeneity D g θps ς)
    (hd : Measurable fun p : Z × Z ↦ edist p.1 p.2)
    (θ : Fin n → EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin n, ‖expectedGrad D g i (θ i) (θ i) -
        (n : ℝ)⁻¹ • ∑ j : Fin n, expectedGrad D g j (θ j) (θ j)‖ ^ 2 ≤
      2 * L ^ 2 * (1 + maxSensitivity ε) ^ 2 * ‖consensusError θ‖ ^ 2 +
        2 * (n : ℝ) * ς ^ 2 * (1 + ‖avgIterate θ - θps‖ ^ 2) := by
  let θbar := avgIterate θ
  let εMax := maxSensitivity ε
  let d_i : Fin n → EuclideanSpace ℝ (Fin d) := fun i ↦
    expectedGrad D g i (θ i) (θ i) - expectedGrad D g i θbar θbar
  let h_i : Fin n → EuclideanSpace ℝ (Fin d) := fun i ↦
    expectedGrad D g i θbar θbar - avgExpectedGrad D g θbar θbar
  have hfg_split : ∀ i : Fin n,
      expectedGrad D g i (θ i) (θ i) -
          (n : ℝ)⁻¹ • ∑ j : Fin n, expectedGrad D g j (θ j) (θ j) =
        (d_i i - (n : ℝ)⁻¹ • ∑ j : Fin n, d_i j) + h_i i := fun i ↦ by
    dsimp [d_i, h_i]
    rw [avgExpectedGrad_def, Finset.sum_sub_distrib, smul_sub]
    abel
  have hdet_pw : ∀ i : Fin n,
      ‖expectedGrad D g i (θ i) (θ i) -
          (n : ℝ)⁻¹ • ∑ j : Fin n, expectedGrad D g j (θ j) (θ j)‖ ^ 2 ≤
        2 * ‖d_i i - (n : ℝ)⁻¹ • ∑ j : Fin n, d_i j‖ ^ 2 + 2 * ‖h_i i‖ ^ 2 := fun i ↦ by
    rw [hfg_split i]
    have htri := pow_le_pow_left₀ (norm_nonneg _)
      (norm_add_le (d_i i - (n : ℝ)⁻¹ • ∑ j : Fin n, d_i j) (h_i i)) 2
    linarith only [htri, sq_nonneg (‖d_i i - (n : ℝ)⁻¹ • ∑ j : Fin n, d_i j‖ - ‖h_i i‖)]
  have hdi_ub : ∀ i : Fin n, ‖d_i i‖ ^ 2 ≤ L ^ 2 * (1 + εMax) ^ 2 * ‖θ i - θbar‖ ^ 2 := by
    intro i
    have hlip := norm_expectedGrad_sub_le hgrad hsmooth hsens hd i (θ i) θbar (θ i) θbar
    have hε_le : ε i ≤ εMax := le_maxSensitivity ε i
    have hL : 0 < L := hsmooth.1
    have h1 : ‖d_i i‖ ≤ L * (1 + εMax) * ‖θ i - θbar‖ := by
      dsimp [d_i]
      calc ‖expectedGrad D g i (θ i) (θ i) - expectedGrad D g i θbar θbar‖
          ≤ L * ‖θ i - θbar‖ + L * ε i * ‖θ i - θbar‖ := hlip
        _ = L * (1 + ε i) * ‖θ i - θbar‖ := by ring
        _ ≤ L * (1 + εMax) * ‖θ i - θbar‖ := by gcongr
    have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
    simpa only [mul_pow] using hsq
  have hhi_ub : ∀ i : Fin n, ‖h_i i‖ ^ 2 ≤ ς ^ 2 * (1 + ‖θbar - θps‖ ^ 2) := fun i ↦ by
    simpa only [h_i, norm_sub_rev] using hhet.2 i θbar
  have hd_avg := sum_norm_sub_avg_sq_le d_i
  have hd_sum : ∑ i : Fin n, ‖d_i i‖ ^ 2 ≤
      L ^ 2 * (1 + εMax) ^ 2 * ‖consensusError θ‖ ^ 2 := by
    calc ∑ i : Fin n, ‖d_i i‖ ^ 2
        ≤ ∑ i : Fin n, (L ^ 2 * (1 + εMax) ^ 2 * ‖θ i - θbar‖ ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ hdi_ub i
      _ = L ^ 2 * (1 + εMax) ^ 2 * ‖consensusError θ‖ ^ 2 := by
          rw [← Finset.mul_sum, norm_consensusError_sq]
  have hh_sum : ∑ i : Fin n, ‖h_i i‖ ^ 2 ≤ (n : ℝ) * ς ^ 2 * (1 + ‖θbar - θps‖ ^ 2) := by
    calc ∑ i : Fin n, ‖h_i i‖ ^ 2
        ≤ ∑ _i : Fin n, (ς ^ 2 * (1 + ‖θbar - θps‖ ^ 2)) :=
          Finset.sum_le_sum fun i _ ↦ hhi_ub i
      _ = (n : ℝ) * ς ^ 2 * (1 + ‖θbar - θps‖ ^ 2) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hsum_le :
      ∑ i : Fin n, ‖expectedGrad D g i (θ i) (θ i) -
          (n : ℝ)⁻¹ • ∑ j : Fin n, expectedGrad D g j (θ j) (θ j)‖ ^ 2 ≤
        2 * ∑ i : Fin n, ‖d_i i - (n : ℝ)⁻¹ • ∑ j : Fin n, d_i j‖ ^ 2 +
          2 * ∑ i : Fin n, ‖h_i i‖ ^ 2 := by
    have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) fun i _ ↦ hdet_pw i
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hs
    exact hs
  linarith only [hsum_le, hd_avg, hd_sum, hh_sum]

/-- Tight conditional second-moment bound on the consensus-projected stochastic gradient
with coefficients `(9 / 2)` and `6` (using two-term Young splitting), yielding both
`condExp_proj_grad_norm_sq_ae_le` (`main.tex:1044`) and Eq. (17) (`main.tex:480`) in `Theorem 1`. -/
theorem condExp_proj_grad_norm_sq_tight_ae_le [NeZero n] [StandardBorelSpace Ω] [MeasurableSpace Z]
    [PseudoMetricSpace Z] [SecondCountableTopology Z] [BorelSpace Z]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {W : ℕ → Matrix (Fin n) (Fin n) ℝ} {γ : ℕ → ℝ}
    {D : Fin n → EuclideanSpace ℝ (Fin d) → Measure Z}
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
    {θ : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d)} {Zrv : ℕ → Fin n → Ω → Z}
    {L σ ς : ℝ} {ε : Fin n → ℝ} {θps : EuclideanSpace ℝ (Fin d)}
    (hgrad : HasExpectedGradient D ℓ g)
    (hsmooth : IsJointlySmoothLoss L ℓ g)
    (hsens : IsAgentSensitive D ε)
    (hmom : HasLinearGrowthSecondMoment D g θps σ)
    (hhet : HasLinearGrowthHeterogeneity D g θps ς)
    (htraj : IsDsgdGdTrajectory P ℱ W γ D g θ Zrv)
    (t : ℕ) :
    P[fun ω ↦ ‖Matrix.kronIdMap (Matrix.consensusProjMatrix (Fin n))
        (WithLp.toLp 2 fun i ↦ g (θ t i ω) (Zrv (t + 1) i ω))‖ ^ 2 | ℱ t] ≤ᵐ[P]
      fun ω ↦ (9 / 2) * (n : ℝ) * (σ ^ 2 + ς ^ 2) +
        6 * (n : ℝ) * (σ ^ 2 + ς ^ 2) * ‖avgIterate (fun i ↦ θ t i ω) - θps‖ ^ 2 +
        lyapC3 L σ (maxSensitivity ε) * ‖consensusError (fun i ↦ θ t i ω)‖ ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  let ξ : Fin n → Ω → EuclideanSpace ℝ (Fin d) := fun i ω ↦
    g (θ t i ω) (Zrv (t + 1) i ω) - expectedGrad D g i (θ t i ω) (θ t i ω)
  let fg : Fin n → Ω → EuclideanSpace ℝ (Fin d) := fun i ω ↦
    expectedGrad D g i (θ t i ω) (θ t i ω)
  let detTerm : Ω → ℝ := fun ω ↦
    ∑ i : Fin n, ‖fg i ω - (n : ℝ)⁻¹ • ∑ j : Fin n, fg j ω‖ ^ 2
  have hpw : ∀ ω, ‖Matrix.kronIdMap (Matrix.consensusProjMatrix (Fin n))
        (WithLp.toLp 2 fun i ↦ g (θ t i ω) (Zrv (t + 1) i ω))‖ ^ 2 ≤
      2 * (∑ i : Fin n, ‖ξ i ω‖ ^ 2) + 2 * detTerm ω := fun ω ↦ by
    rw [norm_kronIdMap_consensusProjMatrix_sq_eq]
    have h1 : ∀ i : Fin n,
        ‖g (θ t i ω) (Zrv (t + 1) i ω) -
            (n : ℝ)⁻¹ • ∑ j : Fin n, g (θ t j ω) (Zrv (t + 1) j ω)‖ ^ 2 ≤
          2 * ‖ξ i ω - (n : ℝ)⁻¹ • ∑ j : Fin n, ξ j ω‖ ^ 2 +
            2 * ‖fg i ω - (n : ℝ)⁻¹ • ∑ j : Fin n, fg j ω‖ ^ 2 := fun i ↦ by
      have heq :
          g (θ t i ω) (Zrv (t + 1) i ω) -
              (n : ℝ)⁻¹ • ∑ j : Fin n, g (θ t j ω) (Zrv (t + 1) j ω) =
            (ξ i ω - (n : ℝ)⁻¹ • ∑ j : Fin n, ξ j ω) +
              (fg i ω - (n : ℝ)⁻¹ • ∑ j : Fin n, fg j ω) := by
        dsimp [ξ, fg]
        simp_rw [Finset.sum_sub_distrib, smul_sub]
        abel
      rw [heq]
      have htri := pow_le_pow_left₀ (norm_nonneg _)
        (norm_add_le (ξ i ω - (n : ℝ)⁻¹ • ∑ j : Fin n, ξ j ω)
          (fg i ω - (n : ℝ)⁻¹ • ∑ j : Fin n, fg j ω)) 2
      linarith only [htri, sq_nonneg (‖ξ i ω - (n : ℝ)⁻¹ • ∑ j : Fin n, ξ j ω‖ -
        ‖fg i ω - (n : ℝ)⁻¹ • ∑ j : Fin n, fg j ω‖)]
    have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) fun i _ ↦ h1 i
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hs
    have havg := sum_norm_sub_avg_sq_le fun i ↦ ξ i ω
    linarith only [hs, havg]
  have hproj_int := memLp_proj_grad hgrad hsmooth hsens hmom htraj t
  have hexp_mem : ∀ i : Fin n, StronglyMeasurable[ℱ t] (fg i) ∧ MemLp (fg i) 2 P := fun i ↦
    memLp_expectedGrad_self hgrad hsmooth hsens htraj t i
  have hξ_mem : ∀ i : Fin n, MemLp (ξ i) 2 P := fun i ↦
    (memLp_grad_dsgdGd hgrad hsmooth hsens hmom htraj t i).sub (hexp_mem i).2
  have hξ_sq_int : ∀ i : Fin n, Integrable (fun ω ↦ ‖ξ i ω‖ ^ 2) P := fun i ↦
    (hξ_mem i).integrable_norm_pow (by norm_num)
  have hsum_ξ_int : Integrable (fun ω ↦ ∑ i : Fin n, ‖ξ i ω‖ ^ 2) P :=
    integrable_finsetSum Finset.univ fun i _ ↦ hξ_sq_int i
  have hfg_sum_mem : MemLp (fun ω ↦ ∑ j : Fin n, fg j ω) 2 P :=
    memLp_finsetSum Finset.univ fun j _ ↦ (hexp_mem j).2
  have hfg_avg_mem : MemLp (fun ω ↦ (n : ℝ)⁻¹ • ∑ j : Fin n, fg j ω) 2 P :=
    hfg_sum_mem.const_smul (n : ℝ)⁻¹
  have hdet_int : Integrable detTerm P :=
    integrable_finsetSum Finset.univ fun i _ ↦
      ((hexp_mem i).2.sub hfg_avg_mem).integrable_norm_pow (by norm_num)
  have hdet_ft : StronglyMeasurable[ℱ t] detTerm := by
    have hsum_ft : StronglyMeasurable[ℱ t] (fun ω ↦ ∑ j : Fin n, fg j ω) :=
      Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ ↦ (hexp_mem j).1
    have havg_ft : StronglyMeasurable[ℱ t] (fun ω ↦ (n : ℝ)⁻¹ • ∑ j : Fin n, fg j ω) :=
      hsum_ft.const_smul (n : ℝ)⁻¹
    exact Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦
      (((hexp_mem i).1.sub havg_ft).norm.pow 2)
  have hmono : P[fun ω ↦ ‖Matrix.kronIdMap (Matrix.consensusProjMatrix (Fin n))
        (WithLp.toLp 2 fun i ↦ g (θ t i ω) (Zrv (t + 1) i ω))‖ ^ 2 | ℱ t] ≤ᵐ[P]
      P[fun ω ↦ 2 * (∑ i : Fin n, ‖ξ i ω‖ ^ 2) + 2 * detTerm ω | ℱ t] :=
    condExp_mono hproj_int ((hsum_ξ_int.const_mul 2).add (hdet_int.const_mul 2))
      (ae_of_all P hpw)
  have hadd : P[fun ω ↦ 2 * (∑ i : Fin n, ‖ξ i ω‖ ^ 2) + 2 * detTerm ω | ℱ t] =ᵐ[P]
      fun ω ↦ P[fun ω ↦ 2 * (∑ i : Fin n, ‖ξ i ω‖ ^ 2) | ℱ t] ω +
        P[fun ω ↦ 2 * detTerm ω | ℱ t] ω :=
    condExp_add (hsum_ξ_int.const_mul 2) (hdet_int.const_mul 2) (ℱ t)
  have hsm1 : P[fun ω ↦ 2 * (∑ i : Fin n, ‖ξ i ω‖ ^ 2) | ℱ t] =ᵐ[P]
      fun ω ↦ 2 * P[fun ω ↦ ∑ i : Fin n, ‖ξ i ω‖ ^ 2 | ℱ t] ω :=
    condExp_smul (2 : ℝ) (fun ω ↦ ∑ i : Fin n, ‖ξ i ω‖ ^ 2) (ℱ t)
  have hsum_ce : P[fun ω ↦ ∑ i : Fin n, ‖ξ i ω‖ ^ 2 | ℱ t] =ᵐ[P]
      ∑ i : Fin n, P[fun ω ↦ ‖ξ i ω‖ ^ 2 | ℱ t] := by
    have heq : (fun ω ↦ ∑ i : Fin n, ‖ξ i ω‖ ^ 2) = ∑ i : Fin n, fun ω ↦ ‖ξ i ω‖ ^ 2 := by
      ext ω; simp
    rw [heq]
    exact condExp_finsetSum (fun i _ ↦ hξ_sq_int i) (ℱ t)
  have hsm2 : P[fun ω ↦ 2 * detTerm ω | ℱ t] =ᵐ[P] fun ω ↦ 2 * detTerm ω :=
    EventuallyEq.of_eq (condExp_of_stronglyMeasurable (ℱ.le t) (hdet_ft.const_mul 2)
      (hdet_int.const_mul 2))
  have hdiag : ∀ᵐ ω ∂P, ∀ i : Fin n,
      P[fun ω ↦ ‖ξ i ω‖ ^ 2 | ℱ t] ω ≤ σ ^ 2 * (1 + ‖θ t i ω - θps‖ ^ 2) :=
    ae_all_iff.mpr (condExp_sum_noise_norm_sq_ae_le hgrad hsmooth hsens hmom htraj t).1
  filter_upwards [hmono, hadd, hsm1, hsum_ce, hsm2, hdiag] with ω hω_m hω_a hω_s1 hω_sum hω_s2
    hω_d
  have hcond_le :
      P[fun y ↦ ‖Matrix.kronIdMap (Matrix.consensusProjMatrix (Fin n))
          (WithLp.toLp 2 fun i ↦ g (θ t i y) (Zrv (t + 1) i y))‖ ^ 2 | ℱ t] ω ≤
        2 * (∑ i : Fin n, σ ^ 2 * (1 + ‖θ t i ω - θps‖ ^ 2)) + 2 * detTerm ω := by
    rw [hω_a, hω_s1, hω_sum, Finset.sum_apply, hω_s2] at hω_m
    have hsum_le : ∑ i : Fin n, P[fun y ↦ ‖ξ i y‖ ^ 2 | ℱ t] ω ≤
        ∑ i : Fin n, σ ^ 2 * (1 + ‖θ t i ω - θps‖ ^ 2) :=
      Finset.sum_le_sum fun i _ ↦ hω_d i
    linarith only [hω_m, hsum_le]
  have hdet_ub := detTerm_proj_bound hgrad hsmooth hsens hhet measurable_edist (fun i ↦ θ t i ω)
  have hsum_θ := sum_norm_sub_eq_norm_consensusError_sq (fun i ↦ θ t i ω) θps
  have hnoise_ub : 2 * (∑ i : Fin n, σ ^ 2 * (1 + ‖θ t i ω - θps‖ ^ 2)) =
      2 * (n : ℝ) * σ ^ 2 +
        2 * (n : ℝ) * σ ^ 2 * ‖avgIterate (fun i ↦ θ t i ω) - θps‖ ^ 2 +
        2 * σ ^ 2 * ‖consensusError (fun i ↦ θ t i ω)‖ ^ 2 := by
    have hs1 : ∑ i : Fin n, σ ^ 2 * (1 + ‖θ t i ω - θps‖ ^ 2) =
        (n : ℝ) * σ ^ 2 + σ ^ 2 * ∑ i : Fin n, ‖θ t i ω - θps‖ ^ 2 := by
      simp_rw [mul_add, mul_one, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    rw [hs1, hsum_θ]
    ring
  have hc1 : 2 * (n : ℝ) * σ ^ 2 + 2 * (2 * (n : ℝ) * ς ^ 2) ≤
      (9 / 2) * (n : ℝ) * (σ ^ 2 + ς ^ 2) := by
    nlinarith only [sq_nonneg σ, sq_nonneg ς, hn_pos]
  have hc2 : (2 * (n : ℝ) * σ ^ 2 + 4 * (n : ℝ) * ς ^ 2) *
        ‖avgIterate (fun i ↦ θ t i ω) - θps‖ ^ 2 ≤
      6 * (n : ℝ) * (σ ^ 2 + ς ^ 2) * ‖avgIterate (fun i ↦ θ t i ω) - θps‖ ^ 2 := by
    have hcoef : 2 * (n : ℝ) * σ ^ 2 + 4 * (n : ℝ) * ς ^ 2 ≤
        6 * (n : ℝ) * (σ ^ 2 + ς ^ 2) := by
      nlinarith only [sq_nonneg σ, sq_nonneg ς, hn_pos]
    exact mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
  have hc3 : (2 * σ ^ 2 + 4 * L ^ 2 * (1 + maxSensitivity ε) ^ 2) *
        ‖consensusError (fun i ↦ θ t i ω)‖ ^ 2 ≤
      lyapC3 L σ (maxSensitivity ε) * ‖consensusError (fun i ↦ θ t i ω)‖ ^ 2 := by
    rw [lyapC3_def]
    have hsq : 0 ≤ L ^ 2 * (1 + maxSensitivity ε) ^ 2 := by positivity
    have hcoef : 2 * σ ^ 2 + 4 * L ^ 2 * (1 + maxSensitivity ε) ^ 2 ≤
        12 * σ ^ 2 + 18 * L ^ 2 * (1 + maxSensitivity ε) ^ 2 := by
      linarith only [hsq, sq_nonneg σ]
    exact mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
  have hdet_ub' : 2 * detTerm ω ≤
      4 * L ^ 2 * (1 + maxSensitivity ε) ^ 2 * ‖consensusError (fun i ↦ θ t i ω)‖ ^ 2 +
        4 * (n : ℝ) * ς ^ 2 +
        4 * (n : ℝ) * ς ^ 2 * ‖avgIterate (fun i ↦ θ t i ω) - θps‖ ^ 2 := by
    linarith only [hdet_ub]
  linarith only [hcond_le, hnoise_ub, hdet_ub', hc1, hc2, hc3]

/-- Conditional second-moment bound (`main.tex:1044`, Appendix C) on the consensus-projected
stochastic gradient `kronIdMap (consensusProjMatrix _) G_t` under `A2`, `A3`, `A5`, and `A6`. -/
theorem condExp_proj_grad_norm_sq_ae_le [NeZero n] [StandardBorelSpace Ω] [MeasurableSpace Z]
    [PseudoMetricSpace Z] [SecondCountableTopology Z] [BorelSpace Z]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {W : ℕ → Matrix (Fin n) (Fin n) ℝ} {γ : ℕ → ℝ}
    {D : Fin n → EuclideanSpace ℝ (Fin d) → Measure Z}
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
    {θ : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d)} {Zrv : ℕ → Fin n → Ω → Z}
    {L σ ς : ℝ} {ε : Fin n → ℝ} {θps : EuclideanSpace ℝ (Fin d)}
    (hgrad : HasExpectedGradient D ℓ g)
    (hsmooth : IsJointlySmoothLoss L ℓ g)
    (hsens : IsAgentSensitive D ε)
    (hmom : HasLinearGrowthSecondMoment D g θps σ)
    (hhet : HasLinearGrowthHeterogeneity D g θps ς)
    (htraj : IsDsgdGdTrajectory P ℱ W γ D g θ Zrv)
    (t : ℕ) :
    P[fun ω ↦ ‖Matrix.kronIdMap (Matrix.consensusProjMatrix (Fin n))
        (WithLp.toLp 2 fun i ↦ g (θ t i ω) (Zrv (t + 1) i ω))‖ ^ 2 | ℱ t] ≤ᵐ[P]
      fun ω ↦ 9 * (n : ℝ) * (σ ^ 2 + ς ^ 2) +
        12 * (n : ℝ) * (σ ^ 2 + ς ^ 2) * ‖avgIterate (fun i ↦ θ t i ω) - θps‖ ^ 2 +
        lyapC3 L σ (maxSensitivity ε) * ‖consensusError (fun i ↦ θ t i ω)‖ ^ 2 := by
  have hn_pos : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have htight := condExp_proj_grad_norm_sq_tight_ae_le hgrad hsmooth hsens hmom hhet htraj t
  filter_upwards [htight] with ω hω
  have hns : 0 ≤ (n : ℝ) * (σ ^ 2 + ς ^ 2) := mul_nonneg hn_pos (add_nonneg (sq_nonneg σ)
    (sq_nonneg ς))
  have h1 : (9 / 2) * (n : ℝ) * (σ ^ 2 + ς ^ 2) ≤ 9 * (n : ℝ) * (σ ^ 2 + ς ^ 2) := by
    nlinarith only [hns]
  have h2 : 6 * (n : ℝ) * (σ ^ 2 + ς ^ 2) * ‖avgIterate (fun i ↦ θ t i ω) - θps‖ ^ 2 ≤
      12 * (n : ℝ) * (σ ^ 2 + ς ^ 2) * ‖avgIterate (fun i ↦ θ t i ω) - θps‖ ^ 2 := by
    have hsq : 0 ≤ ‖avgIterate (fun i ↦ θ t i ω) - θps‖ ^ 2 := sq_nonneg _
    nlinarith only [hns, hsq]
  linarith only [hω, h1, h2]

/-- Exact one-step conditional consensus contraction derived from any projected-gradient
conditional second-moment bound `hGp_ce`, retaining the unrelaxed contraction factor
`(1 - ρ) + γ (t + 1) ^ 2 * lyapC3 L σ (maxSensitivity ε) / ρ`. -/
theorem consensus_condExp_of_proj_bound_exact [NeZero n] [StandardBorelSpace Ω] [MeasurableSpace Z]
    [PseudoMetricSpace Z] [SecondCountableTopology Z] [BorelSpace Z]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {W : ℕ → Matrix (Fin n) (Fin n) ℝ} {γ : ℕ → ℝ}
    {D : Fin n → EuclideanSpace ℝ (Fin d) → Measure Z}
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
    {θ : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d)} {Zrv : ℕ → Fin n → Ω → Z}
    {L ρ σ : ℝ} {ε : Fin n → ℝ} (θps : EuclideanSpace ℝ (Fin d))
    (hgrad : HasExpectedGradient D ℓ g)
    (hsmooth : IsJointlySmoothLoss L ℓ g)
    (hsens : IsAgentSensitive D ε)
    (hmom : HasLinearGrowthSecondMoment D g θps σ)
    (htraj : IsDsgdGdTrajectory P ℱ W γ D g θ Zrv)
    {t : ℕ} (hW : IsMixingMatrix (W t) ρ)
    (c₀ cΔ : ℝ)
    (hGp_ce :
      P[fun ω ↦ ‖Matrix.kronIdMap (Matrix.consensusProjMatrix (Fin n))
          (WithLp.toLp 2 fun i ↦ g (θ t i ω) (Zrv (t + 1) i ω))‖ ^ 2 | ℱ t] ≤ᵐ[P]
        fun ω ↦ c₀ * (n : ℝ) + cΔ * (n : ℝ) * ‖avgIterate (fun i ↦ θ t i ω) - θps‖ ^ 2 +
          lyapC3 L σ (maxSensitivity ε) * ‖consensusError (fun i ↦ θ t i ω)‖ ^ 2) :
    P[fun ω ↦ (n : ℝ)⁻¹ * ‖consensusError (fun i ↦ θ (t + 1) i ω)‖ ^ 2 | ℱ t] ≤ᵐ[P]
      fun ω ↦ ((1 - ρ) + γ (t + 1) ^ 2 * lyapC3 L σ (maxSensitivity ε) / ρ) *
          ((n : ℝ)⁻¹ * ‖consensusError (fun i ↦ θ t i ω)‖ ^ 2) +
        cΔ * (γ (t + 1) ^ 2 / ρ) * ‖avgIterate (fun i ↦ θ t i ω) - θps‖ ^ 2 +
        c₀ * (γ (t + 1) ^ 2 / ρ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hρ0 : 0 < ρ := hW.2.1
  have hρ1 : ρ ≤ 1 := hW.2.2.1
  let Gp : Ω → PiLp 2 fun _ : Fin n ↦ EuclideanSpace ℝ (Fin d) := fun ω ↦
    Matrix.kronIdMap (Matrix.consensusProjMatrix (Fin n))
      (WithLp.toLp 2 fun i ↦ g (θ t i ω) (Zrv (t + 1) i ω))
  have hpw : ∀ ω, (n : ℝ)⁻¹ * ‖consensusError (fun i ↦ θ (t + 1) i ω)‖ ^ 2 ≤
      (1 - ρ) * ((n : ℝ)⁻¹ * ‖consensusError (fun i ↦ θ t i ω)‖ ^ 2) +
        (γ (t + 1) ^ 2 / ρ) * ((n : ℝ)⁻¹ * ‖Gp ω‖ ^ 2) := fun ω ↦ by
    rw [consensusError_dsgdGd htraj hW.1 ω]
    have hy := norm_kronIdMap_sub_young_sq_le (γ := γ (t + 1)) hρ0 hρ1 hW.2.2.2
      (consensusError (fun i ↦ θ t i ω)) (Gp ω)
    have hmul := mul_le_mul_of_nonneg_left hy (inv_nonneg.mpr hn_pos.le)
    linarith only [hmul]
  have hcs_t1_int := (integrable_norm_consensusError_sq htraj (t + 1)).const_mul (n : ℝ)⁻¹
  have hcs_t_int := (integrable_norm_consensusError_sq htraj t).const_mul (n : ℝ)⁻¹
  have hGp_int := (memLp_proj_grad hgrad hsmooth hsens hmom htraj t).const_mul (n : ℝ)⁻¹
  have hcs_t_ft := stronglyMeasurable_consensusError_sq htraj t
  have hmono : P[fun ω ↦ (n : ℝ)⁻¹ * ‖consensusError (fun i ↦ θ (t + 1) i ω)‖ ^ 2 | ℱ t] ≤ᵐ[P]
      P[fun ω ↦ (1 - ρ) * ((n : ℝ)⁻¹ * ‖consensusError (fun i ↦ θ t i ω)‖ ^ 2) +
        (γ (t + 1) ^ 2 / ρ) * ((n : ℝ)⁻¹ * ‖Gp ω‖ ^ 2) | ℱ t] :=
    condExp_mono hcs_t1_int
      ((hcs_t_int.const_mul (1 - ρ)).add (hGp_int.const_mul (γ (t + 1) ^ 2 / ρ)))
      (ae_of_all P hpw)
  have hadd :
      P[fun ω ↦ (1 - ρ) * ((n : ℝ)⁻¹ * ‖consensusError (fun i ↦ θ t i ω)‖ ^ 2) +
          (γ (t + 1) ^ 2 / ρ) * ((n : ℝ)⁻¹ * ‖Gp ω‖ ^ 2) | ℱ t] =ᵐ[P]
        fun ω ↦ P[fun ω ↦ (1 - ρ) * ((n : ℝ)⁻¹ * ‖consensusError (fun i ↦ θ t i ω)‖ ^ 2) | ℱ t] ω +
          P[fun ω ↦ (γ (t + 1) ^ 2 / ρ) * ((n : ℝ)⁻¹ * ‖Gp ω‖ ^ 2) | ℱ t] ω :=
    condExp_add (hcs_t_int.const_mul (1 - ρ))
      (hGp_int.const_mul (γ (t + 1) ^ 2 / ρ)) (ℱ t)
  have hsm1 : P[fun ω ↦ (1 - ρ) * ((n : ℝ)⁻¹ * ‖consensusError (fun i ↦ θ t i ω)‖ ^ 2) | ℱ t] =ᵐ[P]
      fun ω ↦ (1 - ρ) * ((n : ℝ)⁻¹ * ‖consensusError (fun i ↦ θ t i ω)‖ ^ 2) :=
    EventuallyEq.of_eq (condExp_of_stronglyMeasurable (ℱ.le t) (hcs_t_ft.const_mul (1 - ρ))
      (hcs_t_int.const_mul (1 - ρ)))
  have hsm2 : P[fun ω ↦ (γ (t + 1) ^ 2 / ρ) * ((n : ℝ)⁻¹ * ‖Gp ω‖ ^ 2) | ℱ t] =ᵐ[P]
      fun ω ↦ (γ (t + 1) ^ 2 / ρ) * P[fun ω ↦ (n : ℝ)⁻¹ * ‖Gp ω‖ ^ 2 | ℱ t] ω :=
    condExp_smul (γ (t + 1) ^ 2 / ρ) (fun ω ↦ (n : ℝ)⁻¹ * ‖Gp ω‖ ^ 2) (ℱ t)
  have hsm_n : P[fun ω ↦ (n : ℝ)⁻¹ * ‖Gp ω‖ ^ 2 | ℱ t] =ᵐ[P]
      fun ω ↦ (n : ℝ)⁻¹ * P[fun ω ↦ ‖Gp ω‖ ^ 2 | ℱ t] ω :=
    condExp_smul (n : ℝ)⁻¹ (fun ω ↦ ‖Gp ω‖ ^ 2) (ℱ t)
  filter_upwards [hmono, hadd, hsm1, hsm2, hsm_n, hGp_ce] with ω hω_m hω_a hω_s1 hω_s2 hω_sn hω_gp
  have h1 :
      P[fun y ↦ (n : ℝ)⁻¹ * ‖consensusError (fun i ↦ θ (t + 1) i y)‖ ^ 2 | ℱ t] ω ≤
        (1 - ρ) * ((n : ℝ)⁻¹ * ‖consensusError (fun i ↦ θ t i ω)‖ ^ 2) +
          (γ (t + 1) ^ 2 / ρ) * ((n : ℝ)⁻¹ * P[fun y ↦ ‖Gp y‖ ^ 2 | ℱ t] ω) := by
    rw [hω_a, hω_s1, hω_s2, hω_sn] at hω_m
    exact hω_m
  have h2 :
      (n : ℝ)⁻¹ * P[fun y ↦ ‖Gp y‖ ^ 2 | ℱ t] ω ≤
        c₀ + cΔ * ‖avgIterate (fun i ↦ θ t i ω) - θps‖ ^ 2 +
          lyapC3 L σ (maxSensitivity ε) *
            ((n : ℝ)⁻¹ * ‖consensusError (fun i ↦ θ t i ω)‖ ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left hω_gp (inv_nonneg.mpr hn_pos.le)
    have hrew : (n : ℝ)⁻¹ * (c₀ * (n : ℝ) +
          cΔ * (n : ℝ) * ‖avgIterate (fun i ↦ θ t i ω) - θps‖ ^ 2 +
          lyapC3 L σ (maxSensitivity ε) * ‖consensusError (fun i ↦ θ t i ω)‖ ^ 2) =
        c₀ + cΔ * ‖avgIterate (fun i ↦ θ t i ω) - θps‖ ^ 2 +
          lyapC3 L σ (maxSensitivity ε) *
            ((n : ℝ)⁻¹ * ‖consensusError (fun i ↦ θ t i ω)‖ ^ 2) := by
      field_simp [hn_pos.ne']
    exact hmul.trans_eq hrew
  have hcoeff_nn : 0 ≤ γ (t + 1) ^ 2 / ρ := div_nonneg (sq_nonneg _) hρ0.le
  have h3 := mul_le_mul_of_nonneg_left h2 hcoeff_nn
  have halg : (1 - ρ) * ((n : ℝ)⁻¹ * ‖consensusError (fun i ↦ θ t i ω)‖ ^ 2) +
      (γ (t + 1) ^ 2 / ρ) * (c₀ + cΔ * ‖avgIterate (fun i ↦ θ t i ω) - θps‖ ^ 2 +
        lyapC3 L σ (maxSensitivity ε) *
          ((n : ℝ)⁻¹ * ‖consensusError (fun i ↦ θ t i ω)‖ ^ 2)) =
      ((1 - ρ) + γ (t + 1) ^ 2 * lyapC3 L σ (maxSensitivity ε) / ρ) *
          ((n : ℝ)⁻¹ * ‖consensusError (fun i ↦ θ t i ω)‖ ^ 2) +
        cΔ * (γ (t + 1) ^ 2 / ρ) * ‖avgIterate (fun i ↦ θ t i ω) - θps‖ ^ 2 +
        c₀ * (γ (t + 1) ^ 2 / ρ) := by
    ring
  linarith only [h1, h3, halg]

/-- General one-step conditional consensus contraction derived from any projected-gradient
conditional second-moment bound `hGp_ce`. -/
theorem consensus_condExp_of_proj_bound [NeZero n] [StandardBorelSpace Ω] [MeasurableSpace Z]
    [PseudoMetricSpace Z] [SecondCountableTopology Z] [BorelSpace Z]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {W : ℕ → Matrix (Fin n) (Fin n) ℝ} {γ : ℕ → ℝ}
    {D : Fin n → EuclideanSpace ℝ (Fin d) → Measure Z}
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
    {θ : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d)} {Zrv : ℕ → Fin n → Ω → Z}
    {L ρ σ : ℝ} {ε : Fin n → ℝ} (θps : EuclideanSpace ℝ (Fin d))
    (hgrad : HasExpectedGradient D ℓ g)
    (hsmooth : IsJointlySmoothLoss L ℓ g)
    (hsens : IsAgentSensitive D ε)
    (hmom : HasLinearGrowthSecondMoment D g θps σ)
    (htraj : IsDsgdGdTrajectory P ℱ W γ D g θ Zrv)
    {t : ℕ} (hW : IsMixingMatrix (W t) ρ)
    (hγ_nn : 0 ≤ γ (t + 1))
    (hγ_le : γ (t + 1) ≤ ρ / Real.sqrt (2 * lyapC3 L σ (maxSensitivity ε)))
    (c₀ cΔ : ℝ)
    (hGp_ce :
      P[fun ω ↦ ‖Matrix.kronIdMap (Matrix.consensusProjMatrix (Fin n))
          (WithLp.toLp 2 fun i ↦ g (θ t i ω) (Zrv (t + 1) i ω))‖ ^ 2 | ℱ t] ≤ᵐ[P]
        fun ω ↦ c₀ * (n : ℝ) + cΔ * (n : ℝ) * ‖avgIterate (fun i ↦ θ t i ω) - θps‖ ^ 2 +
          lyapC3 L σ (maxSensitivity ε) * ‖consensusError (fun i ↦ θ t i ω)‖ ^ 2) :
    P[fun ω ↦ (n : ℝ)⁻¹ * ‖consensusError (fun i ↦ θ (t + 1) i ω)‖ ^ 2 | ℱ t] ≤ᵐ[P]
      fun ω ↦ (1 - ρ / 2) * ((n : ℝ)⁻¹ * ‖consensusError (fun i ↦ θ t i ω)‖ ^ 2) +
        cΔ * (γ (t + 1) ^ 2 / ρ) * ‖avgIterate (fun i ↦ θ t i ω) - θps‖ ^ 2 +
        c₀ * (γ (t + 1) ^ 2 / ρ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hρ0 : 0 < ρ := hW.2.1
  have hεMax_nn : 0 ≤ maxSensitivity ε := (maxSensitivity_pos fun i ↦ (hsens i).1).le
  have hc3_pos : 0 < lyapC3 L σ (maxSensitivity ε) := lyapC3_pos hsmooth.1 hεMax_nn
  have hγ_c3 : γ (t + 1) ^ 2 * lyapC3 L σ (maxSensitivity ε) / ρ ≤ ρ / 2 := by
    have hsq := pow_le_pow_left₀ hγ_nn hγ_le 2
    rw [div_pow, Real.sq_sqrt (by positivity)] at hsq
    have hmul := mul_le_mul_of_nonneg_right hsq hc3_pos.le
    have hle1 : γ (t + 1) ^ 2 * lyapC3 L σ (maxSensitivity ε) ≤ ρ ^ 2 / 2 := by
      calc γ (t + 1) ^ 2 * lyapC3 L σ (maxSensitivity ε)
          ≤ ρ ^ 2 / (2 * lyapC3 L σ (maxSensitivity ε)) * lyapC3 L σ (maxSensitivity ε) := hmul
        _ = ρ ^ 2 / 2 := by field_simp [hc3_pos.ne']
    rw [div_le_div_iff₀ hρ0 zero_lt_two]
    nlinarith only [hle1, hρ0]
  have hex := consensus_condExp_of_proj_bound_exact θps hgrad hsmooth hsens hmom htraj hW c₀ cΔ
    hGp_ce
  filter_upwards [hex] with ω hω
  have hterm_nn : 0 ≤ (n : ℝ)⁻¹ * ‖consensusError (fun i ↦ θ t i ω)‖ ^ 2 :=
    mul_nonneg (inv_nonneg.mpr hn_pos.le) (sq_nonneg _)
  have h4 := mul_le_mul_of_nonneg_right (by linarith only [hγ_c3] :
    (1 - ρ) + γ (t + 1) ^ 2 * lyapC3 L σ (maxSensitivity ε) / ρ ≤ 1 - ρ / 2) hterm_nn
  linarith only [hω, h4]

/-- Unconditional expectation bridge for one-step consensus-error inequalities. -/
theorem consensus_expectation_of_condExp_le [StandardBorelSpace Ω] [MeasurableSpace Z]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {W : ℕ → Matrix (Fin n) (Fin n) ℝ} {γ : ℕ → ℝ}
    {D : Fin n → EuclideanSpace ℝ (Fin d) → Measure Z}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
    {θ : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d)} {Zrv : ℕ → Fin n → Ω → Z}
    (htraj : IsDsgdGdTrajectory P ℱ W γ D g θ Zrv) (θps : EuclideanSpace ℝ (Fin d))
    (t : ℕ) (a b c : ℝ)
    (hce : P[fun ω ↦ (n : ℝ)⁻¹ * ‖consensusError (fun i ↦ θ (t + 1) i ω)‖ ^ 2 | ℱ t] ≤ᵐ[P]
      fun ω ↦ a * ((n : ℝ)⁻¹ * ‖consensusError (fun i ↦ θ t i ω)‖ ^ 2) +
        b * ‖avgIterate (fun i ↦ θ t i ω) - θps‖ ^ 2 + c) :
    (n : ℝ)⁻¹ * ∫ ω, ‖consensusError (fun i ↦ θ (t + 1) i ω)‖ ^ 2 ∂P ≤
      a * ((n : ℝ)⁻¹ * ∫ ω, ‖consensusError (fun i ↦ θ t i ω)‖ ^ 2 ∂P) +
        b * ∫ ω, ‖avgIterate (fun i ↦ θ t i ω) - θps‖ ^ 2 ∂P + c := by
  have hint_t := integrable_norm_consensusError_sq htraj t
  have hint_avg := integrable_norm_avgIterate_sub_sq htraj θps t
  have hint_a : Integrable (fun ω ↦
      a * ((n : ℝ)⁻¹ * ‖consensusError (fun i ↦ θ t i ω)‖ ^ 2)) P :=
    (hint_t.const_mul _).const_mul _
  have hint_b : Integrable (fun ω ↦ b * ‖avgIterate (fun i ↦ θ t i ω) - θps‖ ^ 2) P :=
    hint_avg.const_mul _
  have hint_ab : Integrable (fun ω ↦
      a * ((n : ℝ)⁻¹ * ‖consensusError (fun i ↦ θ t i ω)‖ ^ 2) +
        b * ‖avgIterate (fun i ↦ θ t i ω) - θps‖ ^ 2) P :=
    hint_a.add hint_b
  have hrhs_int : Integrable (fun ω ↦
      a * ((n : ℝ)⁻¹ * ‖consensusError (fun i ↦ θ t i ω)‖ ^ 2) +
        b * ‖avgIterate (fun i ↦ θ t i ω) - θps‖ ^ 2 + c) P :=
    hint_ab.add (integrable_const _)
  have hint_mono := integral_mono_ae integrable_condExp hrhs_int hce
  rw [integral_condExp (ℱ.le t), integral_const_mul] at hint_mono
  have hrhs_eq :
      ∫ ω, (a * ((n : ℝ)⁻¹ * ‖consensusError (fun i ↦ θ t i ω)‖ ^ 2) +
          b * ‖avgIterate (fun i ↦ θ t i ω) - θps‖ ^ 2 + c) ∂P =
        a * ((n : ℝ)⁻¹ * ∫ ω, ‖consensusError (fun i ↦ θ t i ω)‖ ^ 2 ∂P) +
          b * ∫ ω, ‖avgIterate (fun i ↦ θ t i ω) - θps‖ ^ 2 ∂P + c := by
    rw [integral_add hint_ab (integrable_const _), integral_add hint_a hint_b,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const,
      probReal_univ, one_smul]
  exact hint_mono.trans_eq hrhs_eq

/-- **Lemma 4 (`main.tex:540-549`, conditional expectation form)**:
under `A2`--`A6`, `IsDsgdGdTrajectory`, `IsMixingMatrix (W t) ρ` (`0 < ρ ≤ 1`), and
`0 ≤ γ (t + 1) ≤ ρ / Real.sqrt (2 * c₃)`, the conditional expected squared consensus error
satisfies Eq. (23) (`main.tex:543`). -/
theorem consensus_lemma [NeZero n] [StandardBorelSpace Ω] [MeasurableSpace Z]
    [PseudoMetricSpace Z] [SecondCountableTopology Z] [BorelSpace Z]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {W : ℕ → Matrix (Fin n) (Fin n) ℝ} {γ : ℕ → ℝ}
    {D : Fin n → EuclideanSpace ℝ (Fin d) → Measure Z}
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
    {θ : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d)} {Zrv : ℕ → Fin n → Ω → Z}
    {L ρ σ ς : ℝ} {ε : Fin n → ℝ} {θps : EuclideanSpace ℝ (Fin d)}
    (hgrad : HasExpectedGradient D ℓ g)
    (hsmooth : IsJointlySmoothLoss L ℓ g)
    (hsens : IsAgentSensitive D ε)
    (hmom : HasLinearGrowthSecondMoment D g θps σ)
    (hhet : HasLinearGrowthHeterogeneity D g θps ς)
    (htraj : IsDsgdGdTrajectory P ℱ W γ D g θ Zrv)
    {t : ℕ} (hW : IsMixingMatrix (W t) ρ)
    (hγ_nn : 0 ≤ γ (t + 1))
    (hγ_le : γ (t + 1) ≤ ρ / Real.sqrt (2 * lyapC3 L σ (maxSensitivity ε))) :
    P[fun ω ↦ (n : ℝ)⁻¹ * ‖consensusError (fun i ↦ θ (t + 1) i ω)‖ ^ 2 | ℱ t] ≤ᵐ[P]
      fun ω ↦ (1 - ρ / 2) * ((n : ℝ)⁻¹ * ‖consensusError (fun i ↦ θ t i ω)‖ ^ 2) +
        12 * (σ ^ 2 + ς ^ 2) * (γ (t + 1) ^ 2 / ρ) * ‖avgIterate (fun i ↦ θ t i ω) - θps‖ ^ 2 +
        9 * (σ ^ 2 + ς ^ 2) * (γ (t + 1) ^ 2 / ρ) := by
  have hGp := condExp_proj_grad_norm_sq_ae_le hgrad hsmooth hsens hmom hhet htraj t
  have hGp' : P[fun ω ↦ ‖Matrix.kronIdMap (Matrix.consensusProjMatrix (Fin n))
        (WithLp.toLp 2 fun i ↦ g (θ t i ω) (Zrv (t + 1) i ω))‖ ^ 2 | ℱ t] ≤ᵐ[P]
      fun ω ↦ 9 * (σ ^ 2 + ς ^ 2) * (n : ℝ) +
        12 * (σ ^ 2 + ς ^ 2) * (n : ℝ) * ‖avgIterate (fun i ↦ θ t i ω) - θps‖ ^ 2 +
        lyapC3 L σ (maxSensitivity ε) * ‖consensusError (fun i ↦ θ t i ω)‖ ^ 2 := by
    filter_upwards [hGp] with ω hω
    linarith only [hω]
  exact consensus_condExp_of_proj_bound θps hgrad hsmooth hsens hmom htraj hW hγ_nn hγ_le
    (9 * (σ ^ 2 + ς ^ 2)) (12 * (σ ^ 2 + ς ^ 2)) hGp'

/-- Unconditional expectation version of `consensus_lemma` (`Lemma 4`, `main.tex:540-549`). -/
theorem consensus_lemma_expectation [NeZero n] [StandardBorelSpace Ω] [MeasurableSpace Z]
    [PseudoMetricSpace Z] [SecondCountableTopology Z] [BorelSpace Z]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {W : ℕ → Matrix (Fin n) (Fin n) ℝ} {γ : ℕ → ℝ}
    {D : Fin n → EuclideanSpace ℝ (Fin d) → Measure Z}
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
    {θ : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d)} {Zrv : ℕ → Fin n → Ω → Z}
    {L ρ σ ς : ℝ} {ε : Fin n → ℝ} {θps : EuclideanSpace ℝ (Fin d)}
    (hgrad : HasExpectedGradient D ℓ g)
    (hsmooth : IsJointlySmoothLoss L ℓ g)
    (hsens : IsAgentSensitive D ε)
    (hmom : HasLinearGrowthSecondMoment D g θps σ)
    (hhet : HasLinearGrowthHeterogeneity D g θps ς)
    (htraj : IsDsgdGdTrajectory P ℱ W γ D g θ Zrv)
    {t : ℕ} (hW : IsMixingMatrix (W t) ρ)
    (hγ_nn : 0 ≤ γ (t + 1))
    (hγ_le : γ (t + 1) ≤ ρ / Real.sqrt (2 * lyapC3 L σ (maxSensitivity ε))) :
    (n : ℝ)⁻¹ * ∫ ω, ‖consensusError (fun i ↦ θ (t + 1) i ω)‖ ^ 2 ∂P ≤
      (1 - ρ / 2) * ((n : ℝ)⁻¹ * ∫ ω, ‖consensusError (fun i ↦ θ t i ω)‖ ^ 2 ∂P) +
        12 * (σ ^ 2 + ς ^ 2) * (γ (t + 1) ^ 2 / ρ) *
          ∫ ω, ‖avgIterate (fun i ↦ θ t i ω) - θps‖ ^ 2 ∂P +
        9 * (σ ^ 2 + ς ^ 2) * (γ (t + 1) ^ 2 / ρ) :=
  consensus_expectation_of_condExp_le htraj θps t _ _ _
    (consensus_lemma hgrad hsmooth hsens hmom hhet htraj hW hγ_nn hγ_le)

/-- Exact-contraction tighter unconditional expectation version of `Lemma 4` (`main.tex:540-549`)
with constants `(9 / 2)` and `6`, retaining `(1 - ρ) + γ (t + 1) ^ 2 * c₃ / ρ` for two-phase
unrolling in `Theorem 1` (`main.tex:467, 480`). -/
theorem consensus_lemma_tight_expectation_exact [NeZero n] [StandardBorelSpace Ω]
    [MeasurableSpace Z] [PseudoMetricSpace Z] [SecondCountableTopology Z] [BorelSpace Z]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {W : ℕ → Matrix (Fin n) (Fin n) ℝ} {γ : ℕ → ℝ}
    {D : Fin n → EuclideanSpace ℝ (Fin d) → Measure Z}
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
    {θ : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d)} {Zrv : ℕ → Fin n → Ω → Z}
    {L ρ σ ς : ℝ} {ε : Fin n → ℝ} {θps : EuclideanSpace ℝ (Fin d)}
    (hgrad : HasExpectedGradient D ℓ g)
    (hsmooth : IsJointlySmoothLoss L ℓ g)
    (hsens : IsAgentSensitive D ε)
    (hmom : HasLinearGrowthSecondMoment D g θps σ)
    (hhet : HasLinearGrowthHeterogeneity D g θps ς)
    (htraj : IsDsgdGdTrajectory P ℱ W γ D g θ Zrv)
    {t : ℕ} (hW : IsMixingMatrix (W t) ρ) :
    (n : ℝ)⁻¹ * ∫ ω, ‖consensusError (fun i ↦ θ (t + 1) i ω)‖ ^ 2 ∂P ≤
      ((1 - ρ) + γ (t + 1) ^ 2 * lyapC3 L σ (maxSensitivity ε) / ρ) *
          ((n : ℝ)⁻¹ * ∫ ω, ‖consensusError (fun i ↦ θ t i ω)‖ ^ 2 ∂P) +
        6 * (σ ^ 2 + ς ^ 2) * (γ (t + 1) ^ 2 / ρ) *
          ∫ ω, ‖avgIterate (fun i ↦ θ t i ω) - θps‖ ^ 2 ∂P +
        (9 / 2) * (σ ^ 2 + ς ^ 2) * (γ (t + 1) ^ 2 / ρ) := by
  have hGp := condExp_proj_grad_norm_sq_tight_ae_le hgrad hsmooth hsens hmom hhet htraj t
  have hGp' : P[fun ω ↦ ‖Matrix.kronIdMap (Matrix.consensusProjMatrix (Fin n))
        (WithLp.toLp 2 fun i ↦ g (θ t i ω) (Zrv (t + 1) i ω))‖ ^ 2 | ℱ t] ≤ᵐ[P]
      fun ω ↦ (9 / 2) * (σ ^ 2 + ς ^ 2) * (n : ℝ) +
        6 * (σ ^ 2 + ς ^ 2) * (n : ℝ) * ‖avgIterate (fun i ↦ θ t i ω) - θps‖ ^ 2 +
        lyapC3 L σ (maxSensitivity ε) * ‖consensusError (fun i ↦ θ t i ω)‖ ^ 2 := by
    filter_upwards [hGp] with ω hω
    linarith only [hω]
  exact consensus_expectation_of_condExp_le htraj θps t _ _ _
    (consensus_condExp_of_proj_bound_exact θps hgrad hsmooth hsens hmom htraj hW
      ((9 / 2) * (σ ^ 2 + ς ^ 2)) (6 * (σ ^ 2 + ς ^ 2)) hGp')

/-- Tighter unconditional expectation version of `Lemma 4` (`main.tex:540-549`) with constants
`(9 / 2)` and `6` (instead of `9` and `12`), yielding Eq. (17) (`main.tex:480`) in `Theorem 1`. -/
theorem consensus_lemma_tight_expectation [NeZero n] [StandardBorelSpace Ω] [MeasurableSpace Z]
    [PseudoMetricSpace Z] [SecondCountableTopology Z] [BorelSpace Z]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {W : ℕ → Matrix (Fin n) (Fin n) ℝ} {γ : ℕ → ℝ}
    {D : Fin n → EuclideanSpace ℝ (Fin d) → Measure Z}
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
    {θ : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d)} {Zrv : ℕ → Fin n → Ω → Z}
    {L ρ σ ς : ℝ} {ε : Fin n → ℝ} {θps : EuclideanSpace ℝ (Fin d)}
    (hgrad : HasExpectedGradient D ℓ g)
    (hsmooth : IsJointlySmoothLoss L ℓ g)
    (hsens : IsAgentSensitive D ε)
    (hmom : HasLinearGrowthSecondMoment D g θps σ)
    (hhet : HasLinearGrowthHeterogeneity D g θps ς)
    (htraj : IsDsgdGdTrajectory P ℱ W γ D g θ Zrv)
    {t : ℕ} (hW : IsMixingMatrix (W t) ρ)
    (hγ_nn : 0 ≤ γ (t + 1))
    (hγ_le : γ (t + 1) ≤ ρ / Real.sqrt (2 * lyapC3 L σ (maxSensitivity ε))) :
    (n : ℝ)⁻¹ * ∫ ω, ‖consensusError (fun i ↦ θ (t + 1) i ω)‖ ^ 2 ∂P ≤
      (1 - ρ / 2) * ((n : ℝ)⁻¹ * ∫ ω, ‖consensusError (fun i ↦ θ t i ω)‖ ^ 2 ∂P) +
        6 * (σ ^ 2 + ς ^ 2) * (γ (t + 1) ^ 2 / ρ) *
          ∫ ω, ‖avgIterate (fun i ↦ θ t i ω) - θps‖ ^ 2 ∂P +
        (9 / 2) * (σ ^ 2 + ς ^ 2) * (γ (t + 1) ^ 2 / ρ) := by
  have hGp := condExp_proj_grad_norm_sq_tight_ae_le hgrad hsmooth hsens hmom hhet htraj t
  have hGp' : P[fun ω ↦ ‖Matrix.kronIdMap (Matrix.consensusProjMatrix (Fin n))
        (WithLp.toLp 2 fun i ↦ g (θ t i ω) (Zrv (t + 1) i ω))‖ ^ 2 | ℱ t] ≤ᵐ[P]
      fun ω ↦ (9 / 2) * (σ ^ 2 + ς ^ 2) * (n : ℝ) +
        6 * (σ ^ 2 + ς ^ 2) * (n : ℝ) * ‖avgIterate (fun i ↦ θ t i ω) - θps‖ ^ 2 +
        lyapC3 L σ (maxSensitivity ε) * ‖consensusError (fun i ↦ θ t i ω)‖ ^ 2 := by
    filter_upwards [hGp] with ω hω
    linarith only [hω]
  exact consensus_expectation_of_condExp_le htraj θps t _ _ _
    (consensus_condExp_of_proj_bound θps hgrad hsmooth hsens hmom htraj hW hγ_nn hγ_le
      ((9 / 2) * (σ ^ 2 + ς ^ 2)) (6 * (σ ^ 2 + ς ^ 2)) hGp')

end ConsensusBounds

end Papers.arxiv_2209_03811
