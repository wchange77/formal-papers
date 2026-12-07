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

public import Papers.arxiv_2209_03811.Lyapunov

import Papers.arxiv_2209_03811.Auxiliary
import Papers.arxiv_2209_03811.Consensus
import Papers.arxiv_2209_03811.Descent
import Papers.arxiv_2209_03811.Existence

/-!
# Consensus and Convergence Without Assumption A6 (`arXiv:2209.03811v1`, Appendix C)

Alternative one-step consensus error bound (`main.tex:1124`) and finite-time convergence
theorem (`main.tex:1130`) obtained without `HasLinearGrowthHeterogeneity` (`A6`), assuming only the
pointwise heterogeneity bound `∀ i, ‖∇ f_i(θps; θps)‖^2 ≤ ς^2` at the Multi-PS fixed point
`θps`, from Qiang Li, Chung-Yiu Yau, and Hoi-To Wai, *Multi-agent Performative Prediction with
Greedy Deployment and Consensus Seeking Agents* (`arXiv:2209.03811v1`, 2022-09-08).

## Main declarations

* `Papers.arxiv_2209_03811.norm_expectedGrad_fixedPt_sq_le_of_het`: implication `A6` →
  pointwise fixed-point gradient bound (`main.tex:445`).
* `Papers.arxiv_2209_03811.consensus_lemma_noA6`,
  `Papers.arxiv_2209_03811.consensus_lemma_noA6_exact`: conditional consensus bounds
  (`main.tex:1124`) without `A6`.
* `Papers.arxiv_2209_03811.consensus_lemma_noA6_expectation`,
  `Papers.arxiv_2209_03811.consensus_lemma_noA6_expectation_exact`: unconditional expectation
  forms (`main.tex:1124`).
* `Papers.arxiv_2209_03811.dsgdGd_convergence_noA6`: `Theorem 1` counterpart without `A6`
  (`main.tex:1130`).

## Source correspondence

* Section 3 (`main.tex:445`) and Appendix C (`main.tex:1089-1130`): no-`A6` consensus bound
  (`main.tex:1124`) and convergence remark (`main.tex:1130`).
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace Matrix.Norms.L2Operator MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2209_03811

section NoA6Analysis

variable {Ω Z : Type*} {d n : ℕ} [mΩ : MeasurableSpace Ω]

private lemma norm_three_sum_sq_le (a b c : ℝ) :
    (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  linarith only [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]

/-- Assumption `A6` (`HasLinearGrowthHeterogeneity`) implies the pointwise fixed-point gradient
bound `‖expectedGrad D g i θps θps‖ ^ 2 ≤ ς ^ 2` (`L445`) whenever
`avgExpectedGrad D g θps θps = 0`. -/
theorem norm_expectedGrad_fixedPt_sq_le_of_het [MeasurableSpace Z]
    {D : Fin n → EuclideanSpace ℝ (Fin d) → Measure Z}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
    {θps : EuclideanSpace ℝ (Fin d)} {ς : ℝ}
    (hhet : HasLinearGrowthHeterogeneity D g θps ς)
    (hθps : avgExpectedGrad D g θps θps = 0) (i : Fin n) :
    ‖expectedGrad D g i θps θps‖ ^ 2 ≤ ς ^ 2 := by
  have h := hhet.2 i θps
  rw [hθps, zero_sub, norm_neg, sub_self, norm_zero, zero_pow two_ne_zero, add_zero, mul_one] at h
  exact h

/-- **Exact-contraction alternative consensus bound without `A6`** (`main.tex:1124`,
conditional expectation form): replacing `HasLinearGrowthHeterogeneity` (`A6`) by the
point-gradient bound `∀ i, ‖expectedGrad D g i θps θps‖ ^ 2 ≤ ς ^ 2` (with `avgExpectedGrad D g
θps θps = 0`), retaining `(1 - ρ) + γ (t + 1) ^ 2 * c₃ / ρ`. -/
theorem consensus_lemma_noA6_exact [NeZero n] [StandardBorelSpace Ω] [MeasurableSpace Z]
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
    (hθps : avgExpectedGrad D g θps θps = 0)
    (hς : ∀ i : Fin n, ‖expectedGrad D g i θps θps‖ ^ 2 ≤ ς ^ 2)
    (htraj : IsDsgdGdTrajectory P ℱ W γ D g θ Zrv)
    {t : ℕ} (hW : IsMixingMatrix (W t) ρ) :
    P[fun ω ↦ (n : ℝ)⁻¹ * ‖consensusError (fun i ↦ θ (t + 1) i ω)‖ ^ 2 | ℱ t] ≤ᵐ[P]
      fun ω ↦ ((1 - ρ) + γ (t + 1) ^ 2 * lyapC3 L σ (maxSensitivity ε) / ρ) *
          ((n : ℝ)⁻¹ * ‖consensusError (fun i ↦ θ t i ω)‖ ^ 2) +
        12 * (σ ^ 2 + 2 * L ^ 2 * (1 + maxSensitivity ε) ^ 2) * (γ (t + 1) ^ 2 / ρ) *
          ‖avgIterate (fun i ↦ θ t i ω) - θps‖ ^ 2 +
        6 * (σ ^ 2 + ς ^ 2) * (γ (t + 1) ^ 2 / ρ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  let Gp : Ω → PiLp 2 fun _ : Fin n ↦ EuclideanSpace ℝ (Fin d) := fun ω ↦
    Matrix.kronIdMap (Matrix.consensusProjMatrix (Fin n))
      (WithLp.toLp 2 fun i ↦ g (θ t i ω) (Zrv (t + 1) i ω))
  let ξ : Fin n → Ω → EuclideanSpace ℝ (Fin d) := fun i ω ↦
    g (θ t i ω) (Zrv (t + 1) i ω) - expectedGrad D g i (θ t i ω) (θ t i ω)
  let δg : Fin n → Ω → EuclideanSpace ℝ (Fin d) := fun i ω ↦
    expectedGrad D g i (θ t i ω) (θ t i ω) - expectedGrad D g i θps θps
  let detNoA6 : Ω → ℝ := fun ω ↦ 3 * (∑ i : Fin n, ‖δg i ω‖ ^ 2) + 3 * (n : ℝ) * ς ^ 2
  have hsum_θps : ∑ j : Fin n, expectedGrad D g j θps θps = 0 := by
    have h := hθps
    rw [avgExpectedGrad_def, smul_eq_zero] at h
    exact h.resolve_left (inv_ne_zero hn_pos.ne')
  have hGp_pw : ∀ ω, ‖Gp ω‖ ^ 2 ≤ 3 * (∑ i : Fin n, ‖ξ i ω‖ ^ 2) + detNoA6 ω := fun ω ↦ by
    dsimp [Gp]
    rw [norm_kronIdMap_consensusProjMatrix_sq_eq]
    have hsplit : ∀ i : Fin n,
        g (θ t i ω) (Zrv (t + 1) i ω) -
            (n : ℝ)⁻¹ • ∑ j : Fin n, g (θ t j ω) (Zrv (t + 1) j ω) =
          (ξ i ω - (n : ℝ)⁻¹ • ∑ j : Fin n, ξ j ω) +
            (δg i ω - (n : ℝ)⁻¹ • ∑ j : Fin n, δg j ω) +
            expectedGrad D g i θps θps := fun i ↦ by
      dsimp [ξ, δg]
      simp_rw [Finset.sum_sub_distrib, hsum_θps, sub_zero, smul_sub]
      abel
    have hterm : ∀ i : Fin n,
        ‖g (θ t i ω) (Zrv (t + 1) i ω) -
            (n : ℝ)⁻¹ • ∑ j : Fin n, g (θ t j ω) (Zrv (t + 1) j ω)‖ ^ 2 ≤
          3 * (‖ξ i ω - (n : ℝ)⁻¹ • ∑ j : Fin n, ξ j ω‖ ^ 2 +
            ‖δg i ω - (n : ℝ)⁻¹ • ∑ j : Fin n, δg j ω‖ ^ 2 +
            ‖expectedGrad D g i θps θps‖ ^ 2) := fun i ↦ by
      rw [hsplit i]
      have h1 : ‖(ξ i ω - (n : ℝ)⁻¹ • ∑ j : Fin n, ξ j ω) +
            (δg i ω - (n : ℝ)⁻¹ • ∑ j : Fin n, δg j ω) +
            expectedGrad D g i θps θps‖ ≤
          ‖ξ i ω - (n : ℝ)⁻¹ • ∑ j : Fin n, ξ j ω‖ +
            ‖δg i ω - (n : ℝ)⁻¹ • ∑ j : Fin n, δg j ω‖ +
            ‖expectedGrad D g i θps θps‖ :=
        calc ‖(ξ i ω - (n : ℝ)⁻¹ • ∑ j : Fin n, ξ j ω) +
              (δg i ω - (n : ℝ)⁻¹ • ∑ j : Fin n, δg j ω) +
              expectedGrad D g i θps θps‖
            ≤ ‖(ξ i ω - (n : ℝ)⁻¹ • ∑ j : Fin n, ξ j ω) +
                (δg i ω - (n : ℝ)⁻¹ • ∑ j : Fin n, δg j ω)‖ +
                ‖expectedGrad D g i θps θps‖ := norm_add_le _ _
          _ ≤ ‖ξ i ω - (n : ℝ)⁻¹ • ∑ j : Fin n, ξ j ω‖ +
                ‖δg i ω - (n : ℝ)⁻¹ • ∑ j : Fin n, δg j ω‖ +
                ‖expectedGrad D g i θps θps‖ :=
              add_le_add (norm_add_le _ _) le_rfl
      have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
      exact hsq.trans (norm_three_sum_sq_le _ _ _)
    have hsum_terms := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) fun i _ ↦ hterm i
    simp_rw [← Finset.mul_sum, Finset.sum_add_distrib] at hsum_terms
    have hξ_avg := sum_norm_sub_avg_sq_le fun i ↦ ξ i ω
    have hδg_avg := sum_norm_sub_avg_sq_le fun i ↦ δg i ω
    have hθps_le : ∑ i : Fin n, ‖expectedGrad D g i θps θps‖ ^ 2 ≤ (n : ℝ) * ς ^ 2 := by
      calc ∑ i : Fin n, ‖expectedGrad D g i θps θps‖ ^ 2
          ≤ ∑ _i : Fin n, ς ^ 2 := Finset.sum_le_sum fun i _ ↦ hς i
        _ = (n : ℝ) * ς ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hdet_eq : detNoA6 ω = 3 * ∑ i : Fin n, ‖δg i ω‖ ^ 2 + 3 * (n : ℝ) * ς ^ 2 := rfl
    linarith only [hsum_terms, hξ_avg, hδg_avg, hθps_le, hdet_eq]
  have hexp_mem : ∀ i : Fin n,
      StronglyMeasurable[ℱ t] (fun ω ↦ expectedGrad D g i (θ t i ω) (θ t i ω)) ∧
      MemLp (fun ω ↦ expectedGrad D g i (θ t i ω) (θ t i ω)) 2 P := fun i ↦
    memLp_expectedGrad_self hgrad hsmooth hsens htraj t i
  have hξ_mem : ∀ i : Fin n, MemLp (ξ i) 2 P := fun i ↦
    (memLp_grad_dsgdGd hgrad hsmooth hsens hmom htraj t i).sub (hexp_mem i).2
  have hξ_sq_int : ∀ i : Fin n, Integrable (fun ω ↦ ‖ξ i ω‖ ^ 2) P := fun i ↦
    (hξ_mem i).integrable_norm_pow (by norm_num)
  have hsum_ξ_int : Integrable (fun ω ↦ ∑ i : Fin n, ‖ξ i ω‖ ^ 2) P :=
    integrable_finsetSum Finset.univ fun i _ ↦ hξ_sq_int i
  have hδg_int : ∀ i : Fin n, Integrable (fun ω ↦ ‖δg i ω‖ ^ 2) P := fun i ↦
    ((hexp_mem i).2.sub (memLp_const _)).integrable_norm_pow (by norm_num)
  have hdet_int : Integrable detNoA6 P :=
    ((integrable_finsetSum Finset.univ fun i _ ↦ hδg_int i).const_mul 3).add (integrable_const _)
  have hdet_ft : StronglyMeasurable[ℱ t] detNoA6 := by
    have hsum_δ_ft : StronglyMeasurable[ℱ t] (fun ω ↦ ∑ i : Fin n, ‖δg i ω‖ ^ 2) :=
      Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦
        (((hexp_mem i).1.sub stronglyMeasurable_const).norm.pow 2)
    exact (hsum_δ_ft.const_mul 3).add stronglyMeasurable_const
  have hGp_unscaled : Integrable (fun ω ↦ ‖Gp ω‖ ^ 2) P :=
    memLp_proj_grad hgrad hsmooth hsens hmom htraj t
  have hmono2 : P[fun ω ↦ ‖Gp ω‖ ^ 2 | ℱ t] ≤ᵐ[P]
      P[fun ω ↦ 3 * (∑ i : Fin n, ‖ξ i ω‖ ^ 2) + detNoA6 ω | ℱ t] :=
    condExp_mono hGp_unscaled ((hsum_ξ_int.const_mul 3).add hdet_int) (ae_of_all P hGp_pw)
  have hadd2 : P[fun ω ↦ 3 * (∑ i : Fin n, ‖ξ i ω‖ ^ 2) + detNoA6 ω | ℱ t] =ᵐ[P]
      fun ω ↦ P[fun ω ↦ 3 * (∑ i : Fin n, ‖ξ i ω‖ ^ 2) | ℱ t] ω + P[detNoA6 | ℱ t] ω :=
    condExp_add (hsum_ξ_int.const_mul 3) hdet_int (ℱ t)
  have hsm3 : P[fun ω ↦ 3 * (∑ i : Fin n, ‖ξ i ω‖ ^ 2) | ℱ t] =ᵐ[P]
      fun ω ↦ 3 * P[fun ω ↦ ∑ i : Fin n, ‖ξ i ω‖ ^ 2 | ℱ t] ω :=
    condExp_smul (3 : ℝ) (fun ω ↦ ∑ i : Fin n, ‖ξ i ω‖ ^ 2) (ℱ t)
  have hsum_ce : P[fun ω ↦ ∑ i : Fin n, ‖ξ i ω‖ ^ 2 | ℱ t] =ᵐ[P]
      ∑ i : Fin n, P[fun ω ↦ ‖ξ i ω‖ ^ 2 | ℱ t] := by
    have heq : (fun ω ↦ ∑ i : Fin n, ‖ξ i ω‖ ^ 2) = ∑ i : Fin n, fun ω ↦ ‖ξ i ω‖ ^ 2 := by
      ext ω; simp
    rw [heq]
    exact condExp_finsetSum (fun i _ ↦ hξ_sq_int i) (ℱ t)
  have hdet_ce : P[detNoA6 | ℱ t] =ᵐ[P] detNoA6 :=
    EventuallyEq.of_eq (condExp_of_stronglyMeasurable (ℱ.le t) hdet_ft hdet_int)
  have hdiag : ∀ᵐ ω ∂P, ∀ i : Fin n,
      P[fun ω ↦ ‖ξ i ω‖ ^ 2 | ℱ t] ω ≤ σ ^ 2 * (1 + ‖θ t i ω - θps‖ ^ 2) :=
    ae_all_iff.mpr (condExp_sum_noise_norm_sq_ae_le hgrad hsmooth hsens hmom htraj t).1
  have hGp_ce : P[fun ω ↦ ‖Gp ω‖ ^ 2 | ℱ t] ≤ᵐ[P]
      fun ω ↦ 6 * (σ ^ 2 + ς ^ 2) * (n : ℝ) +
        12 * (σ ^ 2 + 2 * L ^ 2 * (1 + maxSensitivity ε) ^ 2) * (n : ℝ) *
          ‖avgIterate (fun i ↦ θ t i ω) - θps‖ ^ 2 +
        lyapC3 L σ (maxSensitivity ε) * ‖consensusError (fun i ↦ θ t i ω)‖ ^ 2 := by
    filter_upwards [hmono2, hadd2, hsm3, hsum_ce, hdet_ce, hdiag]
      with ω hω_m hω_a hω_s3 hω_sum hω_det hω_d
    have hGp_le : P[fun y ↦ ‖Gp y‖ ^ 2 | ℱ t] ω ≤
        3 * (∑ i : Fin n, σ ^ 2 * (1 + ‖θ t i ω - θps‖ ^ 2)) + detNoA6 ω := by
      rw [hω_a, hω_s3, hω_sum, Finset.sum_apply, hω_det] at hω_m
      have hs : ∑ i : Fin n, P[fun y ↦ ‖ξ i y‖ ^ 2 | ℱ t] ω ≤
          ∑ i : Fin n, σ ^ 2 * (1 + ‖θ t i ω - θps‖ ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ hω_d i
      linarith only [hω_m, hs]
    have hδg_ub : ∑ i : Fin n, ‖δg i ω‖ ^ 2 ≤
        L ^ 2 * (1 + maxSensitivity ε) ^ 2 * ∑ i : Fin n, ‖θ t i ω - θps‖ ^ 2 := by
      have hterm : ∀ i : Fin n,
          ‖δg i ω‖ ^ 2 ≤ L ^ 2 * (1 + maxSensitivity ε) ^ 2 * ‖θ t i ω - θps‖ ^ 2 := fun i ↦ by
        have hlip := norm_expectedGrad_sub_le hgrad hsmooth hsens measurable_edist i
          (θ t i ω) θps (θ t i ω) θps
        have hε_le : ε i ≤ maxSensitivity ε := le_maxSensitivity ε i
        have hL : 0 < L := hsmooth.1
        have h1 : ‖δg i ω‖ ≤ L * (1 + maxSensitivity ε) * ‖θ t i ω - θps‖ := by
          dsimp [δg]
          calc ‖expectedGrad D g i (θ t i ω) (θ t i ω) - expectedGrad D g i θps θps‖
              ≤ L * ‖θ t i ω - θps‖ + L * ε i * ‖θ t i ω - θps‖ := hlip
            _ = L * (1 + ε i) * ‖θ t i ω - θps‖ := by ring
            _ ≤ L * (1 + maxSensitivity ε) * ‖θ t i ω - θps‖ := by gcongr
        have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
        simpa only [mul_pow] using hsq
      calc ∑ i : Fin n, ‖δg i ω‖ ^ 2
          ≤ ∑ i : Fin n, (L ^ 2 * (1 + maxSensitivity ε) ^ 2 * ‖θ t i ω - θps‖ ^ 2) :=
            Finset.sum_le_sum fun i _ ↦ hterm i
        _ = L ^ 2 * (1 + maxSensitivity ε) ^ 2 * ∑ i : Fin n, ‖θ t i ω - θps‖ ^ 2 := by
            rw [← Finset.mul_sum]
    have hsum_θ := sum_norm_sub_eq_norm_consensusError_sq (fun i ↦ θ t i ω) θps
    have hnoise_sum : ∑ i : Fin n, σ ^ 2 * (1 + ‖θ t i ω - θps‖ ^ 2) =
        (n : ℝ) * σ ^ 2 + σ ^ 2 * ∑ i : Fin n, ‖θ t i ω - θps‖ ^ 2 := by
      simp_rw [mul_add, mul_one, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    have ha1 : 3 * (n : ℝ) * (σ ^ 2 + ς ^ 2) ≤ 6 * (σ ^ 2 + ς ^ 2) * (n : ℝ) := by
      nlinarith only [sq_nonneg σ, sq_nonneg ς, hn_pos]
    have ha2 : (3 * σ ^ 2 + 3 * L ^ 2 * (1 + maxSensitivity ε) ^ 2) * (n : ℝ) *
          ‖avgIterate (fun i ↦ θ t i ω) - θps‖ ^ 2 ≤
        12 * (σ ^ 2 + 2 * L ^ 2 * (1 + maxSensitivity ε) ^ 2) * (n : ℝ) *
          ‖avgIterate (fun i ↦ θ t i ω) - θps‖ ^ 2 := by
      have hsq : 0 ≤ L ^ 2 * (1 + maxSensitivity ε) ^ 2 := by positivity
      have hcoef : 3 * σ ^ 2 + 3 * L ^ 2 * (1 + maxSensitivity ε) ^ 2 ≤
          12 * (σ ^ 2 + 2 * L ^ 2 * (1 + maxSensitivity ε) ^ 2) := by
        linarith only [hsq, sq_nonneg σ]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef hn_pos.le) (sq_nonneg _)
    have ha3 : (3 * σ ^ 2 + 3 * L ^ 2 * (1 + maxSensitivity ε) ^ 2) *
          ‖consensusError (fun i ↦ θ t i ω)‖ ^ 2 ≤
        lyapC3 L σ (maxSensitivity ε) * ‖consensusError (fun i ↦ θ t i ω)‖ ^ 2 := by
      rw [lyapC3_def]
      have hsq : 0 ≤ L ^ 2 * (1 + maxSensitivity ε) ^ 2 := by positivity
      have hcoef : 3 * σ ^ 2 + 3 * L ^ 2 * (1 + maxSensitivity ε) ^ 2 ≤
          12 * σ ^ 2 + 18 * L ^ 2 * (1 + maxSensitivity ε) ^ 2 := by
        linarith only [hsq, sq_nonneg σ]
      exact mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
    have hcomb :
        3 * ((n : ℝ) * σ ^ 2 + σ ^ 2 * ((n : ℝ) * ‖avgIterate (fun i ↦ θ t i ω) - θps‖ ^ 2 +
            ‖consensusError (fun i ↦ θ t i ω)‖ ^ 2)) +
          (3 * (L ^ 2 * (1 + maxSensitivity ε) ^ 2 *
            ((n : ℝ) * ‖avgIterate (fun i ↦ θ t i ω) - θps‖ ^ 2 +
              ‖consensusError (fun i ↦ θ t i ω)‖ ^ 2)) + 3 * (n : ℝ) * ς ^ 2) =
        3 * (n : ℝ) * (σ ^ 2 + ς ^ 2) +
          (3 * σ ^ 2 + 3 * L ^ 2 * (1 + maxSensitivity ε) ^ 2) * (n : ℝ) *
            ‖avgIterate (fun i ↦ θ t i ω) - θps‖ ^ 2 +
          (3 * σ ^ 2 + 3 * L ^ 2 * (1 + maxSensitivity ε) ^ 2) *
            ‖consensusError (fun i ↦ θ t i ω)‖ ^ 2 := by
      ring
    have hdet_eq : detNoA6 ω = 3 * ∑ i : Fin n, ‖δg i ω‖ ^ 2 + 3 * (n : ℝ) * ς ^ 2 := rfl
    rw [hsum_θ] at hδg_ub
    rw [hdet_eq, hnoise_sum, hsum_θ] at hGp_le
    linarith only [hGp_le, hδg_ub, hcomb, ha1, ha2, ha3]
  exact consensus_condExp_of_proj_bound_exact θps hgrad hsmooth hsens hmom htraj hW
    (6 * (σ ^ 2 + ς ^ 2)) (12 * (σ ^ 2 + 2 * L ^ 2 * (1 + maxSensitivity ε) ^ 2)) hGp_ce

/-- **Alternative consensus bound without `A6`** (`main.tex:1124`, conditional
expectation form): replacing `HasLinearGrowthHeterogeneity` (`A6`) by the point-gradient bound
`∀ i, ‖expectedGrad D g i θps θps‖ ^ 2 ≤ ς ^ 2` (with `avgExpectedGrad D g θps θps = 0`), the
conditional squared consensus error satisfies the no-`A6` consensus bound (`main.tex:1124`). -/
theorem consensus_lemma_noA6 [NeZero n] [StandardBorelSpace Ω] [MeasurableSpace Z]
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
    (hθps : avgExpectedGrad D g θps θps = 0)
    (hς : ∀ i : Fin n, ‖expectedGrad D g i θps θps‖ ^ 2 ≤ ς ^ 2)
    (htraj : IsDsgdGdTrajectory P ℱ W γ D g θ Zrv)
    {t : ℕ} (hW : IsMixingMatrix (W t) ρ)
    (hγ_nn : 0 ≤ γ (t + 1))
    (hγ_le : γ (t + 1) ≤ ρ / Real.sqrt (2 * lyapC3 L σ (maxSensitivity ε))) :
    P[fun ω ↦ (n : ℝ)⁻¹ * ‖consensusError (fun i ↦ θ (t + 1) i ω)‖ ^ 2 | ℱ t] ≤ᵐ[P]
      fun ω ↦ (1 - ρ / 2) * ((n : ℝ)⁻¹ * ‖consensusError (fun i ↦ θ t i ω)‖ ^ 2) +
        12 * (σ ^ 2 + 2 * L ^ 2 * (1 + maxSensitivity ε) ^ 2) * (γ (t + 1) ^ 2 / ρ) *
          ‖avgIterate (fun i ↦ θ t i ω) - θps‖ ^ 2 +
        6 * (σ ^ 2 + ς ^ 2) * (γ (t + 1) ^ 2 / ρ) := by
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
  have hex := consensus_lemma_noA6_exact hgrad hsmooth hsens hmom hθps hς htraj hW
  filter_upwards [hex] with ω hω
  have hterm_nn : 0 ≤ (n : ℝ)⁻¹ * ‖consensusError (fun i ↦ θ t i ω)‖ ^ 2 :=
    mul_nonneg (inv_nonneg.mpr hn_pos.le) (sq_nonneg _)
  have h4 := mul_le_mul_of_nonneg_right (by linarith only [hγ_c3] :
    (1 - ρ) + γ (t + 1) ^ 2 * lyapC3 L σ (maxSensitivity ε) / ρ ≤ 1 - ρ / 2) hterm_nn
  linarith only [hω, h4]

/-- Exact-contraction unconditional expectation version of `consensus_lemma_noA6_exact`
(`main.tex:1124`). -/
theorem consensus_lemma_noA6_expectation_exact [NeZero n] [StandardBorelSpace Ω]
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
    (hθps : avgExpectedGrad D g θps θps = 0)
    (hς : ∀ i : Fin n, ‖expectedGrad D g i θps θps‖ ^ 2 ≤ ς ^ 2)
    (htraj : IsDsgdGdTrajectory P ℱ W γ D g θ Zrv)
    {t : ℕ} (hW : IsMixingMatrix (W t) ρ) :
    (n : ℝ)⁻¹ * ∫ ω, ‖consensusError (fun i ↦ θ (t + 1) i ω)‖ ^ 2 ∂P ≤
      ((1 - ρ) + γ (t + 1) ^ 2 * lyapC3 L σ (maxSensitivity ε) / ρ) *
          ((n : ℝ)⁻¹ * ∫ ω, ‖consensusError (fun i ↦ θ t i ω)‖ ^ 2 ∂P) +
        12 * (σ ^ 2 + 2 * L ^ 2 * (1 + maxSensitivity ε) ^ 2) * (γ (t + 1) ^ 2 / ρ) *
          ∫ ω, ‖avgIterate (fun i ↦ θ t i ω) - θps‖ ^ 2 ∂P +
        6 * (σ ^ 2 + ς ^ 2) * (γ (t + 1) ^ 2 / ρ) :=
  consensus_expectation_of_condExp_le htraj θps t _ _ _
    (consensus_lemma_noA6_exact hgrad hsmooth hsens hmom hθps hς htraj hW)

/-- Unconditional expectation version of `consensus_lemma_noA6` (`main.tex:1124`). -/
theorem consensus_lemma_noA6_expectation [NeZero n] [StandardBorelSpace Ω] [MeasurableSpace Z]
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
    (hθps : avgExpectedGrad D g θps θps = 0)
    (hς : ∀ i : Fin n, ‖expectedGrad D g i θps θps‖ ^ 2 ≤ ς ^ 2)
    (htraj : IsDsgdGdTrajectory P ℱ W γ D g θ Zrv)
    {t : ℕ} (hW : IsMixingMatrix (W t) ρ)
    (hγ_nn : 0 ≤ γ (t + 1))
    (hγ_le : γ (t + 1) ≤ ρ / Real.sqrt (2 * lyapC3 L σ (maxSensitivity ε))) :
    (n : ℝ)⁻¹ * ∫ ω, ‖consensusError (fun i ↦ θ (t + 1) i ω)‖ ^ 2 ∂P ≤
      (1 - ρ / 2) * ((n : ℝ)⁻¹ * ∫ ω, ‖consensusError (fun i ↦ θ t i ω)‖ ^ 2 ∂P) +
        12 * (σ ^ 2 + 2 * L ^ 2 * (1 + maxSensitivity ε) ^ 2) * (γ (t + 1) ^ 2 / ρ) *
          ∫ ω, ‖avgIterate (fun i ↦ θ t i ω) - θps‖ ^ 2 ∂P +
        6 * (σ ^ 2 + ς ^ 2) * (γ (t + 1) ^ 2 / ρ) :=
  consensus_expectation_of_condExp_le htraj θps t _ _ _
    (consensus_lemma_noA6 hgrad hsmooth hsens hmom hθps hς htraj hW hγ_nn hγ_le)

/-- **Alternative convergence theorem without `A6` (`main.tex:1130`)**: replacing
`HasLinearGrowthHeterogeneity` (`A6`) by `∀ i, ‖expectedGrad D g i θps θps‖ ^ 2 ≤ ς ^ 2` via
`consensus_lemma_noA6_expectation` / `consensus_lemma_noA6_expectation_exact`. -/
theorem dsgdGd_convergence_noA6 [NeZero n] [StandardBorelSpace Ω] [MeasurableSpace Z]
    [PseudoMetricSpace Z] [SecondCountableTopology Z] [BorelSpace Z]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {W : ℕ → Matrix (Fin n) (Fin n) ℝ} {γ : ℕ → ℝ}
    {D : Fin n → EuclideanSpace ℝ (Fin d) → Measure Z}
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
    {θ : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d)} {Zrv : ℕ → Fin n → Ω → Z}
    {μ L ρ σ ς δ : ℝ} {ε : Fin n → ℝ} {θps : EuclideanSpace ℝ (Fin d)}
    (hgrad : HasExpectedGradient D ℓ g)
    (hsc : IsExpectedStronglyConvex D ℓ μ)
    (hsmooth : IsJointlySmoothLoss L ℓ g)
    (hsens : IsAgentSensitive D ε)
    (hmom : HasLinearGrowthSecondMoment D g θps σ)
    (hθps : avgExpectedGrad D g θps θps = 0)
    (hς : ∀ i : Fin n, ‖expectedGrad D g i θps θps‖ ^ 2 ≤ ς ^ 2)
    (htraj : IsDsgdGdTrajectory P ℱ W γ D g θ Zrv)
    (hδ : 0 < δ)
    (hε_lt : avgSensitivity ε < μ / ((1 + δ) * L))
    (hW : ∀ s : ℕ, IsMixingMatrix (W s) ρ)
    (hγ_nn : ∀ j ≥ 1, 0 ≤ γ j)
    (hγ_anti : ∀ j ≥ 1, γ (j + 1) ≤ γ j)
    (hγ1_c2 : γ 1 ≤
      effStrongConvexity μ L δ (avgSensitivity ε) / lyapC2 L σ n (maxSensitivity ε))
    (hγ1_c3 : γ 1 ≤ ρ / Real.sqrt (2 * lyapC3 L σ (maxSensitivity ε)))
    (hγ1_quad : 16 * repairedC1 L δ (avgSensitivity ε) (maxSensitivity ε) *
        (12 * (σ ^ 2 + 2 * L ^ 2 * (1 + maxSensitivity ε) ^ 2)) * γ 1 ^ 2 ≤
      ρ ^ 2 * effStrongConvexity μ L δ (avgSensitivity ε))
    (hγ1_mix : γ 1 ≤
      ρ * repairedC1 L δ (avgSensitivity ε) (maxSensitivity ε) /
        (4 * effStrongConvexity μ L δ (avgSensitivity ε) *
          repairedC1 L δ (avgSensitivity ε) (maxSensitivity ε) +
          ρ * lyapC2 L σ n (maxSensitivity ε)))
    (hratio_lya : ∀ j ≥ 1,
      γ j ^ 2 ≤ (1 + effStrongConvexity μ L δ (avgSensitivity ε) / 4 * γ (j + 1)) * γ (j + 1) ^ 2)
    (hratio_cs : ∀ j ≥ 1, γ j ≤ (1 + ρ / (4 - 2 * ρ)) * γ (j + 1))
    (t : ℕ) :
    let μtilde := effStrongConvexity μ L δ (avgSensitivity ε)
    let c₁ := repairedC1 L δ (avgSensitivity ε) (maxSensitivity ε)
    let c₂ := lyapC2 L σ n (maxSensitivity ε)
    let cA := 12 * (σ ^ 2 + 2 * L ^ 2 * (1 + maxSensitivity ε) ^ 2)
    let D₀ := lyapSeq P γ θ θps L δ ε ρ 0
    let Δbar := D₀ + 12 * (σ ^ 2 + ς ^ 2) / cA + 8 * σ ^ 2 / (c₂ * (n : ℝ))
    (∫ ω, ‖avgIterate (fun i ↦ θ (t + 1) i ω) - θps‖ ^ 2 ∂P ≤
      (∏ i ∈ Finset.Icc 1 (t + 1), (1 - μtilde * γ i / 2)) * D₀ +
        192 * c₁ * (σ ^ 2 + ς ^ 2) / (ρ ^ 2 * μtilde) * γ (t + 1) ^ 2 +
        8 * σ ^ 2 / (μtilde * (n : ℝ)) * γ (t + 1)) ∧
    ((n : ℝ)⁻¹ * ∫ ω, ‖consensusError (fun i ↦ θ (t + 1) i ω)‖ ^ 2 ∂P ≤
      (1 - ρ / 2) ^ (t + 1) * ((n : ℝ)⁻¹ * ∫ ω, ‖consensusError (fun i ↦ θ 0 i ω)‖ ^ 2 ∂P) +
        4 * (6 * (σ ^ 2 + ς ^ 2) + cA * Δbar) / ρ ^ 2 * γ (t + 1) ^ 2) := by
  let μtilde := effStrongConvexity μ L δ (avgSensitivity ε)
  let c₁ := repairedC1 L δ (avgSensitivity ε) (maxSensitivity ε)
  let c₂ := lyapC2 L σ n (maxSensitivity ε)
  let cA := 12 * (σ ^ 2 + 2 * L ^ 2 * (1 + maxSensitivity ε) ^ 2)
  let D₀ := lyapSeq P γ θ θps L δ ε ρ 0
  let Δbar := D₀ + 12 * (σ ^ 2 + ς ^ 2) / cA + 8 * σ ^ 2 / (c₂ * (n : ℝ))
  have hμt_pos : 0 < μtilde := by
    dsimp [μtilde]
    rw [effStrongConvexity_def]
    have hden : 0 < (1 + δ) * L := mul_pos (by linarith) hsmooth.1
    linarith only [(lt_div_iff₀ hden).mp hε_lt]
  have hc₁_pos : 0 < c₁ := repairedC1_pos hsmooth.1 hδ (avgSensitivity_pos fun i ↦ (hsens i).1)
    (maxSensitivity_pos fun i ↦ (hsens i).1).le
  have hc₂_pos : 0 < c₂ := lyapC2_pos hsmooth.1 (maxSensitivity_pos fun i ↦ (hsens i).1).le
  have hcA_pos : 0 < cA := by
    dsimp [cA]
    have hε_nn : 0 ≤ maxSensitivity ε := (maxSensitivity_pos fun i ↦ (hsens i).1).le
    have hL : 0 < L := hsmooth.1
    have h2 : 0 < 2 * L ^ 2 * (1 + maxSensitivity ε) ^ 2 := by positivity
    linarith only [h2, sq_nonneg σ]
  have hρ0 : 0 < ρ := (hW 0).2.1
  have hρ1 : ρ ≤ 1 := (hW 0).2.2.1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hγ_le_first : ∀ k ≥ 1, γ k ≤ γ 1 := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    induction m with
    | zero => exact le_rfl
    | succ m ih => exact (hγ_anti (m + 1) (by omega)).trans (ih (by omega))
  have hmix1 := le_stepMix_props hρ0 hρ1 hμt_pos hc₁_pos hc₂_pos (hγ_nn 1 le_rfl) hγ1_mix
  have hstep : ∀ k, lyapSeq P γ θ θps L δ ε ρ (k + 1) ≤
      (1 - (μtilde / 2) * γ (k + 1)) * lyapSeq P γ θ θps L δ ε ρ k +
        (48 * c₁ * (σ ^ 2 + ς ^ 2) / ρ ^ 2 * γ (k + 1) ^ 3 +
          2 * σ ^ 2 / (n : ℝ) * γ (k + 1) ^ 2) := by
    intro k
    have hk_le1 : γ (k + 1) ≤ γ 1 := hγ_le_first (k + 1) (by omega)
    have hk_nn := hγ_nn (k + 1) (by omega)
    have hdes := descent_lemma_expectation hgrad hsc hsmooth hsens hmom htraj hθps hδ hε_lt.le
      (hW k).1 hk_nn (hk_le1.trans hγ1_c2)
    have hcons := consensus_lemma_noA6_expectation hgrad hsmooth hsens hmom hθps hς htraj
      (hW k) hk_nn (hk_le1.trans hγ1_c3)
    have hscale_cons := mul_le_mul_of_nonneg_left hcons
      (by positivity : 0 ≤ γ (k + 1) * (8 * c₁ / ρ))
    have hsum := add_le_add hdes hscale_cons
    let EΔ := ∫ ω, ‖avgIterate (fun i ↦ θ k i ω) - θps‖ ^ 2 ∂P
    let EΘ := (n : ℝ)⁻¹ * ∫ ω, ‖consensusError (fun i ↦ θ k i ω)‖ ^ 2 ∂P
    have hrew : (1 - μtilde * γ (k + 1)) * EΔ +
          (c₁ * γ (k + 1) + c₂ * γ (k + 1) ^ 2) * EΘ + 2 * σ ^ 2 / (n : ℝ) * γ (k + 1) ^ 2 +
          γ (k + 1) * (8 * c₁ / ρ) * ((1 - ρ / 2) * EΘ +
            cA * (γ (k + 1) ^ 2 / ρ) * EΔ + 6 * (σ ^ 2 + ς ^ 2) * (γ (k + 1) ^ 2 / ρ)) =
        (1 - μtilde * γ (k + 1) + 8 * c₁ * cA / ρ ^ 2 * γ (k + 1) ^ 3) * EΔ +
          2 * σ ^ 2 / (n : ℝ) * γ (k + 1) ^ 2 +
          48 * c₁ * (σ ^ 2 + ς ^ 2) / ρ ^ 2 * γ (k + 1) ^ 3 +
          ((c₁ * γ (k + 1) + c₂ * γ (k + 1) ^ 2) +
            γ (k + 1) * (8 * c₁ / ρ) * (1 - ρ / 2)) * EΘ := by
      field_simp [hρ0.ne']
      ring
    have hk_quad : 16 * c₁ * cA * γ (k + 1) ^ 2 ≤ ρ ^ 2 * μtilde := by
      have hsq : γ (k + 1) ^ 2 ≤ γ 1 ^ 2 := pow_le_pow_left₀ hk_nn hk_le1 2
      exact (mul_le_mul_of_nonneg_left hsq (by positivity)).trans hγ1_quad
    have hΔ_coef : 1 - μtilde * γ (k + 1) + 8 * c₁ * cA / ρ ^ 2 * γ (k + 1) ^ 3 ≤
        1 - μtilde * γ (k + 1) / 2 := by
      have h1 : (8 * c₁ * cA * γ (k + 1) ^ 2) * γ (k + 1) ≤ (ρ ^ 2 * μtilde / 2) * γ (k + 1) :=
        mul_le_mul_of_nonneg_right (by linarith only [hk_quad]) hk_nn
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (sq_nonneg ρ))
      have heq1 : (ρ ^ 2)⁻¹ * ((8 * c₁ * cA * γ (k + 1) ^ 2) * γ (k + 1)) =
          8 * c₁ * cA / ρ ^ 2 * γ (k + 1) ^ 3 := by
        field_simp [hρ0.ne']
      have heq2 : (ρ ^ 2)⁻¹ * ((ρ ^ 2 * μtilde / 2) * γ (k + 1)) = μtilde * γ (k + 1) / 2 := by
        field_simp [hρ0.ne']
      rw [heq1, heq2] at h2
      linarith only [h2]
    have hmix_k := le_stepMix_props hρ0 hρ1 hμt_pos hc₁_pos hc₂_pos hk_nn
      (hk_le1.trans hγ1_mix)
    have hγ_le_prev : γ (k + 1) ≤ γ (max k 1) := by
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · simp
      · rw [Nat.max_eq_left hk_pos]
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk_pos
        exact hγ_anti (m + 1) (by omega)
    have hΘ_coef : (c₁ * γ (k + 1) + c₂ * γ (k + 1) ^ 2) +
          γ (k + 1) * (8 * c₁ / ρ) * (1 - ρ / 2) ≤
        (1 - μtilde * γ (k + 1) / 2) * (γ (max k 1) * (8 * c₁ / ρ)) := by
      have hinner : (1 - ρ / 2) + ρ / 8 + c₂ * ρ / (8 * c₁) * γ (k + 1) ≤
          1 - μtilde * γ (k + 1) / 2 := by
        linarith only [hmix_k.2.2, hρ0]
      have hmul_scale := mul_le_mul_of_nonneg_left hinner
        (by positivity : 0 ≤ γ (k + 1) * (8 * c₁ / ρ))
      have hleft : γ (k + 1) * (8 * c₁ / ρ) *
            ((1 - ρ / 2) + ρ / 8 + c₂ * ρ / (8 * c₁) * γ (k + 1)) =
          (c₁ * γ (k + 1) + c₂ * γ (k + 1) ^ 2) + γ (k + 1) * (8 * c₁ / ρ) * (1 - ρ / 2) := by
        field_simp [hρ0.ne', hc₁_pos.ne']; ring
      have hright : γ (k + 1) * (8 * c₁ / ρ) * (1 - μtilde * γ (k + 1) / 2) =
          (1 - μtilde * γ (k + 1) / 2) * (γ (k + 1) * (8 * c₁ / ρ)) := by
        ring
      have hright_fac : 0 ≤ 1 - μtilde * γ (k + 1) / 2 := by
        have := mul_le_mul_of_nonneg_left hmix_k.2.1 hμt_pos.le
        rw [mul_div_cancel₀ _ hμt_pos.ne'] at this
        linarith only [this]
      have hle_prev : (1 - μtilde * γ (k + 1) / 2) * (γ (k + 1) * (8 * c₁ / ρ)) ≤
          (1 - μtilde * γ (k + 1) / 2) * (γ (max k 1) * (8 * c₁ / ρ)) := by gcongr
      rw [hleft, hright] at hmul_scale
      exact hmul_scale.trans hle_prev
    have h1 : (1 - μtilde * γ (k + 1) + 8 * c₁ * cA / ρ ^ 2 * γ (k + 1) ^ 3) * EΔ ≤
        (1 - μtilde * γ (k + 1) / 2) * EΔ :=
      mul_le_mul_of_nonneg_right hΔ_coef (integral_nonneg fun _ ↦ sq_nonneg _)
    have h2 : (c₁ * γ (k + 1) + c₂ * γ (k + 1) ^ 2 + γ (k + 1) * (8 * c₁ / ρ) * (1 - ρ / 2)) *
          EΘ ≤ ((1 - μtilde * γ (k + 1) / 2) * (γ (max k 1) * (8 * c₁ / ρ))) * EΘ :=
      mul_le_mul_of_nonneg_right hΘ_coef
        (mul_nonneg (inv_nonneg.mpr hn_pos.le) (integral_nonneg fun _ ↦ sq_nonneg _))
    rw [lyapSeq_succ]
    change _ ≤ _
    rw [show lyapSeq P γ θ θps L δ ε ρ k = EΔ + γ (max k 1) * (8 * c₁ / ρ) * EΘ by
      rw [lyapSeq_def]]
    linarith only [hsum, hrew, h1, h2]
  have hfac : ∀ k ≥ 1, 0 ≤ 1 - (μtilde / 2) * γ k := fun k hk ↦ by
    have hk_le : γ k ≤ 2 / μtilde := (hγ_le_first k hk).trans hmix1.2.1
    have hmul := mul_le_mul_of_nonneg_left hk_le hμt_pos.le
    rw [mul_div_cancel₀ _ hμt_pos.ne'] at hmul
    linarith only [hmul]
  have hunr_k : ∀ k : ℕ,
      ∫ ω, ‖avgIterate (fun i ↦ θ (k + 1) i ω) - θps‖ ^ 2 ∂P ≤
        (∏ i ∈ Finset.Icc 1 (k + 1), (1 - μtilde * γ i / 2)) * D₀ +
          192 * c₁ * (σ ^ 2 + ς ^ 2) / (ρ ^ 2 * μtilde) * γ (k + 1) ^ 2 +
          8 * σ ^ 2 / (μtilde * (n : ℝ)) * γ (k + 1) := by
    intro k
    have hunroll := scalar_lya_unroll (a := μtilde / 2) (d := γ)
      (s₁ := lyapSeq P γ θ θps L δ ε ρ)
      (s₂ := fun j ↦ 48 * c₁ * (σ ^ 2 + ς ^ 2) / ρ ^ 2 * γ j ^ 3 +
        2 * σ ^ 2 / (n : ℝ) * γ j ^ 2)
      D₀ rfl hstep hfac k
    have ha_pos : 0 < μtilde / 2 := half_pos hμt_pos
    have hratio_p1 : ∀ j ≥ 1, γ j ≤ (1 + (μtilde / 2) / 2 * γ (j + 1)) * γ (j + 1) := fun j hj ↦
      (linearRatio_p1_of_sq (c := μtilde / 4) (by positivity) hγ_nn hγ_anti
        (fun m hm ↦ hratio_lya m hm) j hj).trans_eq (by ring)
    have hmix1_4 : γ 1 ≤ 2 / (μtilde / 2) := hmix1.1.trans_eq (by ring)
    have hmix1_2 : γ 1 ≤ 1 / (μtilde / 2) := hmix1.2.1.trans_eq (by ring)
    have hp1 := (stepSizeProdSum_le_p1 ha_pos hγ_nn hγ_anti hmix1_4 hratio_p1 (Nat.succ_pos k)).2
    have hp2 := stepSizeProdSum_le_linearRatio ha_pos (p := 2) (by norm_num) hγ_nn hγ_anti
      hmix1_2 (fun m hm ↦ (hratio_lya m hm).trans_eq (by ring)) (Nat.succ_pos k)
    have hsum_split :
        ∑ s ∈ Finset.Icc 1 (k + 1),
            (48 * c₁ * (σ ^ 2 + ς ^ 2) / ρ ^ 2 * γ s ^ 3 + 2 * σ ^ 2 / (n : ℝ) * γ s ^ 2) *
              ∏ i ∈ Finset.Icc (s + 1) (k + 1), (1 - (μtilde / 2) * γ i) =
          (48 * c₁ * (σ ^ 2 + ς ^ 2) / ρ ^ 2) *
              (∑ s ∈ Finset.Icc 1 (k + 1),
                γ s ^ (2 + 1) * ∏ i ∈ Finset.Icc (s + 1) (k + 1), (1 - γ i * (μtilde / 2))) +
            (2 * σ ^ 2 / (n : ℝ)) *
              (∑ s ∈ Finset.Icc 1 (k + 1),
                γ s ^ 2 * ∏ i ∈ Finset.Icc (s + 1) (k + 1), (1 - γ i * (μtilde / 2))) := by
      simp_rw [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun s _ ↦ ?_ <;>
        · have hp : ∏ i ∈ Finset.Icc (s + 1) (k + 1), (1 - (μtilde / 2) * γ i) =
              ∏ i ∈ Finset.Icc (s + 1) (k + 1), (1 - γ i * (μtilde / 2)) :=
            Finset.prod_congr rfl fun i _ ↦ by ring
          rw [hp]; ring
    have hterm1 : (48 * c₁ * (σ ^ 2 + ς ^ 2) / ρ ^ 2) *
          (∑ s ∈ Finset.Icc 1 (k + 1),
            γ s ^ (2 + 1) * ∏ i ∈ Finset.Icc (s + 1) (k + 1), (1 - γ i * (μtilde / 2))) ≤
        192 * c₁ * (σ ^ 2 + ς ^ 2) / (ρ ^ 2 * μtilde) * γ (k + 1) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hp2
        (by positivity : 0 ≤ 48 * c₁ * (σ ^ 2 + ς ^ 2) / ρ ^ 2)
      have hid : 48 * c₁ * (σ ^ 2 + ς ^ 2) / ρ ^ 2 * (2 / (μtilde / 2) * γ (k + 1) ^ 2) =
          192 * c₁ * (σ ^ 2 + ς ^ 2) / (ρ ^ 2 * μtilde) * γ (k + 1) ^ 2 := by
        field_simp [hρ0.ne', hμt_pos.ne']; ring
      exact hmul.trans_eq hid
    have hterm2 : (2 * σ ^ 2 / (n : ℝ)) *
          (∑ s ∈ Finset.Icc 1 (k + 1),
            γ s ^ 2 * ∏ i ∈ Finset.Icc (s + 1) (k + 1), (1 - γ i * (μtilde / 2))) ≤
        8 * σ ^ 2 / (μtilde * (n : ℝ)) * γ (k + 1) := by
      have hmul := mul_le_mul_of_nonneg_left hp1 (by positivity : 0 ≤ 2 * σ ^ 2 / (n : ℝ))
      have hid : 2 * σ ^ 2 / (n : ℝ) * (2 / (μtilde / 2) * γ (k + 1)) =
          8 * σ ^ 2 / (μtilde * (n : ℝ)) * γ (k + 1) := by
        field_simp [hμt_pos.ne', hn_pos.ne']; ring
      exact hmul.trans_eq hid
    have hprod_id : ∏ i ∈ Finset.Icc 1 (k + 1), (1 - (μtilde / 2) * γ i) =
        ∏ i ∈ Finset.Icc 1 (k + 1), (1 - μtilde * γ i / 2) :=
      Finset.prod_congr rfl fun i _ ↦ by ring
    rw [hprod_id, hsum_split] at hunroll
    have havg := integral_avgIterate_sub_sq_le_lyapSeq P θ θps hsmooth.1 hδ (fun i ↦ (hsens i).1)
      hρ0 hγ_nn (k + 1)
    linarith only [havg, hunroll, hterm1, hterm2]
  refine ⟨hunr_k t, ?_⟩
  have hΔ_all : ∀ k : ℕ, ∫ ω, ‖avgIterate (fun i ↦ θ k i ω) - θps‖ ^ 2 ∂P ≤ Δbar := by
    intro k
    rcases k with _ | k
    · have h0 := integral_avgIterate_sub_sq_le_lyapSeq P θ θps hsmooth.1 hδ (fun i ↦ (hsens i).1)
        hρ0 hγ_nn 0
      have hpos : 0 ≤ 12 * (σ ^ 2 + ς ^ 2) / cA + 8 * σ ^ 2 / (c₂ * (n : ℝ)) := by positivity
      dsimp [Δbar, D₀]
      linarith only [h0, hpos]
    · have hk := hunr_k k
      have hprod_le : ∏ i ∈ Finset.Icc 1 (k + 1), (1 - μtilde * γ i / 2) ≤ 1 :=
        Finset.prod_le_one₀ (fun i hi ↦ by
          have hi1 := (Finset.mem_Icc.mp hi).1
          have hmul := mul_le_mul_of_nonneg_left ((hγ_le_first i hi1).trans hmix1.2.1) hμt_pos.le
          rw [mul_div_cancel₀ _ hμt_pos.ne'] at hmul
          linarith only [hmul]) (fun i hi ↦ by
          have := mul_nonneg hμt_pos.le (hγ_nn i (Finset.mem_Icc.mp hi).1)
          linarith only [this])
      have hD₀_nn : 0 ≤ D₀ :=
        (integral_nonneg fun _ ↦ sq_nonneg _).trans
          (integral_avgIterate_sub_sq_le_lyapSeq P θ θps hsmooth.1 hδ (fun i ↦ (hsens i).1) hρ0
            hγ_nn 0)
      have hprod_mul : (∏ i ∈ Finset.Icc 1 (k + 1), (1 - μtilde * γ i / 2)) * D₀ ≤ D₀ :=
        mul_le_of_le_one_left hD₀_nn hprod_le
      have hk_le1 : γ (k + 1) ≤ γ 1 := hγ_le_first (k + 1) (by omega)
      have hsq_le : γ (k + 1) ^ 2 ≤ γ 1 ^ 2 :=
        pow_le_pow_left₀ (hγ_nn (k + 1) (by omega)) hk_le1 2
      have hb1 : 192 * c₁ * (σ ^ 2 + ς ^ 2) / (ρ ^ 2 * μtilde) * γ (k + 1) ^ 2 ≤
          12 * (σ ^ 2 + ς ^ 2) / cA := by
        have h1 : 16 * c₁ * cA * γ 1 ^ 2 ≤ ρ ^ 2 * μtilde := hγ1_quad
        have h2 := mul_le_mul_of_nonneg_left h1
          (by positivity : 0 ≤ 12 * (σ ^ 2 + ς ^ 2) / (ρ ^ 2 * μtilde * cA))
        have heq1 : 12 * (σ ^ 2 + ς ^ 2) / (ρ ^ 2 * μtilde * cA) * (16 * c₁ * cA * γ 1 ^ 2) =
            192 * c₁ * (σ ^ 2 + ς ^ 2) / (ρ ^ 2 * μtilde) * γ 1 ^ 2 := by
          field_simp [hρ0.ne', hμt_pos.ne', hcA_pos.ne']; ring
        have heq2 : 12 * (σ ^ 2 + ς ^ 2) / (ρ ^ 2 * μtilde * cA) * (ρ ^ 2 * μtilde) =
            12 * (σ ^ 2 + ς ^ 2) / cA := by
          field_simp [hρ0.ne', hμt_pos.ne', hcA_pos.ne']
        rw [heq1, heq2] at h2
        have hc : 0 ≤ 192 * c₁ * (σ ^ 2 + ς ^ 2) / (ρ ^ 2 * μtilde) := by positivity
        exact (mul_le_mul_of_nonneg_left hsq_le hc).trans h2
      have hb2 : 8 * σ ^ 2 / (μtilde * (n : ℝ)) * γ (k + 1) ≤ 8 * σ ^ 2 / (c₂ * (n : ℝ)) := by
        have hmul := mul_le_mul_of_nonneg_left (hk_le1.trans hγ1_c2)
          (by positivity : 0 ≤ 8 * σ ^ 2 / (μtilde * (n : ℝ)))
        have hid : 8 * σ ^ 2 / (μtilde * (n : ℝ)) * (μtilde / c₂) =
            8 * σ ^ 2 / (c₂ * (n : ℝ)) := by
          field_simp [hμt_pos.ne', hc₂_pos.ne', hn_pos.ne']
        exact hmul.trans_eq hid
      dsimp [Δbar]
      linarith only [hk, hprod_mul, hb1, hb2]
  let c₃ := lyapC3 L σ (maxSensitivity ε)
  have hc₃_pos : 0 < c₃ := lyapC3_pos hsmooth.1 (maxSensitivity_pos fun i ↦ (hsens i).1).le
  have hγ1_c3_sq : c₃ * γ 1 ^ 2 / ρ ≤ ρ / 2 := by
    have hsq := pow_le_pow_left₀ (hγ_nn 1 le_rfl) hγ1_c3 2
    rw [div_pow, Real.sq_sqrt (by positivity)] at hsq
    have hmul := mul_le_mul_of_nonneg_right hsq hc₃_pos.le
    have hle1 : γ 1 ^ 2 * c₃ ≤ ρ ^ 2 / 2 := by
      calc γ 1 ^ 2 * c₃
          ≤ ρ ^ 2 / (2 * c₃) * c₃ := hmul
        _ = ρ ^ 2 / 2 := by field_simp [hc₃_pos.ne']
    rw [div_le_div_iff₀ hρ0 zero_lt_two]
    nlinarith only [hle1, hρ0]
  have hΔbar_nn : 0 ≤ Δbar := (integral_nonneg fun _ ↦ sq_nonneg _).trans (hΔ_all 0)
  have hcons_step : ∀ k : ℕ,
      (n : ℝ)⁻¹ * ∫ ω, ‖consensusError (fun i ↦ θ (k + 1) i ω)‖ ^ 2 ∂P ≤
        (1 - ρ + γ (k + 1) ^ 2 * c₃ / ρ) *
            ((n : ℝ)⁻¹ * ∫ ω, ‖consensusError (fun i ↦ θ k i ω)‖ ^ 2 ∂P) +
          (6 * (σ ^ 2 + ς ^ 2) + cA * Δbar) / ρ * γ (k + 1) ^ 2 := by
    intro k
    have hct := consensus_lemma_noA6_expectation_exact hgrad hsmooth hsens hmom hθps hς htraj
      (hW k)
    have hΔk := mul_le_mul_of_nonneg_left (hΔ_all k)
      (by positivity : 0 ≤ cA * (γ (k + 1) ^ 2 / ρ))
    have halg : (1 - ρ + γ (k + 1) ^ 2 * c₃ / ρ) *
            ((n : ℝ)⁻¹ * ∫ ω, ‖consensusError (fun i ↦ θ k i ω)‖ ^ 2 ∂P) +
          cA * (γ (k + 1) ^ 2 / ρ) * Δbar + 6 * (σ ^ 2 + ς ^ 2) * (γ (k + 1) ^ 2 / ρ) =
        (1 - ρ + γ (k + 1) ^ 2 * c₃ / ρ) *
            ((n : ℝ)⁻¹ * ∫ ω, ‖consensusError (fun i ↦ θ k i ω)‖ ^ 2 ∂P) +
          (6 * (σ ^ 2 + ς ^ 2) + cA * Δbar) / ρ * γ (k + 1) ^ 2 := by
      ring
    linarith only [hct, hΔk, halg]
  have hu0_nn : 0 ≤ (n : ℝ)⁻¹ * ∫ ω, ‖consensusError (fun i ↦ θ 0 i ω)‖ ^ 2 ∂P :=
    mul_nonneg (inv_nonneg.mpr hn_pos.le) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hgeom := stepSizeGeomSum_exact_le
    (u := fun k ↦ (n : ℝ)⁻¹ * ∫ ω, ‖consensusError (fun i ↦ θ k i ω)‖ ^ 2 ∂P) hρ0 hρ1
    hc₃_pos.le (by positivity : 0 ≤ (6 * (σ ^ 2 + ς ^ 2) + cA * Δbar) / ρ) hγ_nn hγ_anti
    hγ1_c3_sq hratio_cs hu0_nn hcons_step t
  have halg : (4 / ρ) * ((6 * (σ ^ 2 + ς ^ 2) + cA * Δbar) / ρ) * γ (t + 1) ^ 2 =
      4 * (6 * (σ ^ 2 + ς ^ 2) + cA * Δbar) / ρ ^ 2 * γ (t + 1) ^ 2 := by
    field_simp [hρ0.ne']
  linarith only [hgeom, halg]

end NoA6Analysis

end Papers.arxiv_2209_03811
