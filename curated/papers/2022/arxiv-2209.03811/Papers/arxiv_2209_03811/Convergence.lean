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

/-!
# Finite-Time Convergence of DSGD-GD (`arXiv:2209.03811v1`, Theorem 1 & Harmonic Rate)

Finite-time iterate and consensus convergence (`Theorem 1`, `main.tex:460-483`, Eq. (16) and
Eq. (17)), the unit-step-size `(2, 3)` root corollary `dsgdGd_convergence_unit_ratio`, and the
`O(1 / t)` / `O(1 / t^2)` harmonic step-size rate corollary `dsgdGd_convergence_harmonic` for
`γ_t = a_0 / (a_1 + t)` (`main.tex:489`) from Qiang Li, Chung-Yiu Yau, and Hoi-To Wai, *Multi-agent
Performative Prediction with Greedy Deployment and Consensus Seeking Agents* (`arXiv:2209.03811v1`,
2022-09-08).

## Main declarations

* `Papers.arxiv_2209_03811.dsgdGd_convergence`: `Theorem 1` (`main.tex:460-483`).
* `Papers.arxiv_2209_03811.dsgdGd_convergence_unit_ratio`: `Theorem 1` under the literal
  `(2, 3)` root step-size ratios (`main.tex:467`) with `γ 1 ≤ 1`.
* `Papers.arxiv_2209_03811.dsgdGd_convergence_harmonic`: `O(1 / t)` / `O(1 / t^2)` corollary
  for `γ_t = a_0 / (a_1 + t)` (`main.tex:489`).

## Source correspondence

* Section 3.1 (`main.tex:460-489`): `Theorem 1`, Eq. (16) (`main.tex:477`), Eq. (17)
  (`main.tex:480`), and the harmonic rate (`main.tex:489`).
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace Matrix.Norms.L2Operator MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2209_03811

section ConvergenceTheorems

variable {Ω Z : Type*} {d n : ℕ} [mΩ : MeasurableSpace Ω]

/-- **Theorem 1 (`main.tex:460-483`, Eq. (16) & Eq. (17))**:
under `HasExpectedGradient`, `A1`--`A6`, `avgSensitivity ε < μ / ((1 + δ) * L)`,
uniformly mixing matrices `W s`, and non-increasing step sizes satisfying the step-size caps and
growth ratio bounds (including the literal third ratio branch `γ j / γ (j + 1) ≤
1 + ρ / (4 - 2 * ρ)` at `main.tex:467`), both the expected squared iterate distance (`main.tex:477`)
and the expected squared consensus error (`main.tex:480`) hold for every `t : ℕ`. -/
theorem dsgdGd_convergence [NeZero n] [StandardBorelSpace Ω] [MeasurableSpace Z]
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
    (hhet : HasLinearGrowthHeterogeneity D g θps ς)
    (htraj : IsDsgdGdTrajectory P ℱ W γ D g θ Zrv)
    (hθps : avgExpectedGrad D g θps θps = 0)
    (hδ : 0 < δ)
    (hε_lt : avgSensitivity ε < μ / ((1 + δ) * L))
    (hW : ∀ s : ℕ, IsMixingMatrix (W s) ρ)
    (hγ_nn : ∀ j ≥ 1, 0 ≤ γ j)
    (hγ_anti : ∀ j ≥ 1, γ (j + 1) ≤ γ j)
    (hγ1_c2 : γ 1 ≤
      effStrongConvexity μ L δ (avgSensitivity ε) / lyapC2 L σ n (maxSensitivity ε))
    (hγ1_c3 : γ 1 ≤ ρ / Real.sqrt (2 * lyapC3 L σ (maxSensitivity ε)))
    (hγ1_quad : 192 * repairedC1 L δ (avgSensitivity ε) (maxSensitivity ε) * (σ ^ 2 + ς ^ 2) *
      γ 1 ^ 2 ≤ ρ ^ 2 * effStrongConvexity μ L δ (avgSensitivity ε))
    (hγ1_mix : γ 1 ≤
      ρ * repairedC1 L δ (avgSensitivity ε) (maxSensitivity ε) /
        (4 * effStrongConvexity μ L δ (avgSensitivity ε) *
          repairedC1 L δ (avgSensitivity ε) (maxSensitivity ε) +
          ρ * lyapC2 L σ n (maxSensitivity ε)))
    (hratio_lya : ∀ j ≥ 1,
      γ j ^ 2 ≤ (1 + effStrongConvexity μ L δ (avgSensitivity ε) / 4 * γ (j + 1)) * γ (j + 1) ^ 2)
    (hratio_cs : ∀ j ≥ 1, γ j ≤ (1 + ρ / (4 - 2 * ρ)) * γ (j + 1))
    (t : ℕ) :
    let D₀ := lyapSeq P γ θ θps L δ ε ρ 0
    let Δbar := D₀ + 3 / 2 + 8 * σ ^ 2 / (lyapC2 L σ n (maxSensitivity ε) * (n : ℝ))
    (∫ ω, ‖avgIterate (fun i ↦ θ (t + 1) i ω) - θps‖ ^ 2 ∂P ≤
      (∏ i ∈ Finset.Icc 1 (t + 1),
          (1 - effStrongConvexity μ L δ (avgSensitivity ε) * γ i / 2)) * D₀ +
        288 * repairedC1 L δ (avgSensitivity ε) (maxSensitivity ε) * (σ ^ 2 + ς ^ 2) /
          (ρ ^ 2 * effStrongConvexity μ L δ (avgSensitivity ε)) * γ (t + 1) ^ 2 +
        8 * σ ^ 2 / (effStrongConvexity μ L δ (avgSensitivity ε) * (n : ℝ)) * γ (t + 1)) ∧
    ((n : ℝ)⁻¹ * ∫ ω, ‖consensusError (fun i ↦ θ (t + 1) i ω)‖ ^ 2 ∂P ≤
      (1 - ρ / 2) ^ (t + 1) * ((n : ℝ)⁻¹ * ∫ ω, ‖consensusError (fun i ↦ θ 0 i ω)‖ ^ 2 ∂P) +
        2 * (9 + 12 * Δbar) * (σ ^ 2 + ς ^ 2) / ρ ^ 2 * γ (t + 1) ^ 2) := by
  let μtilde := effStrongConvexity μ L δ (avgSensitivity ε)
  let c₁ := repairedC1 L δ (avgSensitivity ε) (maxSensitivity ε)
  let c₂ := lyapC2 L σ n (maxSensitivity ε)
  let D₀ := lyapSeq P γ θ θps L δ ε ρ 0
  let Δbar := D₀ + 3 / 2 + 8 * σ ^ 2 / (c₂ * (n : ℝ))
  have hμt_pos : 0 < μtilde := by
    dsimp [μtilde]
    rw [effStrongConvexity_def]
    have hden : 0 < (1 + δ) * L := mul_pos (by linarith) hsmooth.1
    linarith only [(lt_div_iff₀ hden).mp hε_lt]
  have hc₁_pos : 0 < c₁ := repairedC1_pos hsmooth.1 hδ (avgSensitivity_pos fun i ↦ (hsens i).1)
    (maxSensitivity_pos fun i ↦ (hsens i).1).le
  have hc₂_pos : 0 < c₂ := lyapC2_pos hsmooth.1 (maxSensitivity_pos fun i ↦ (hsens i).1).le
  have hρ0 : 0 < ρ := (hW 0).2.1
  have hρ1 : ρ ≤ 1 := (hW 0).2.2.1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hγ_le_first : ∀ k ≥ 1, γ k ≤ γ 1 := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    induction m with
    | zero => exact le_rfl
    | succ m ih => exact (hγ_anti (m + 1) (by omega)).trans (ih (by omega))
  have hlyap : ∀ k : ℕ,
      ∫ ω, ‖avgIterate (fun i ↦ θ (k + 1) i ω) - θps‖ ^ 2 ∂P ≤
        (∏ i ∈ Finset.Icc 1 (k + 1), (1 - μtilde * γ i / 2)) * D₀ +
          288 * c₁ * (σ ^ 2 + ς ^ 2) / (ρ ^ 2 * μtilde) * γ (k + 1) ^ 2 +
          8 * σ ^ 2 / (μtilde * (n : ℝ)) * γ (k + 1) := fun k ↦
    (integral_avgIterate_sub_sq_le_lyapSeq P θ θps hsmooth.1 hδ (fun i ↦ (hsens i).1) hρ0 hγ_nn
      (k + 1)).trans (lyapSeq_unroll hgrad hsc hsmooth hsens hmom hhet htraj hθps hδ hε_lt hW
        hγ_nn hγ_anti hγ1_c2 hγ1_c3 hγ1_quad hγ1_mix hratio_lya k)
  refine ⟨hlyap t, ?_⟩
  have hmix1 := le_stepMix_props hρ0 hρ1 hμt_pos hc₁_pos hc₂_pos (hγ_nn 1 le_rfl) hγ1_mix
  have hΔ_all : ∀ k : ℕ, ∫ ω, ‖avgIterate (fun i ↦ θ k i ω) - θps‖ ^ 2 ∂P ≤ Δbar := by
    intro k
    rcases k with _ | k
    · have h0 := integral_avgIterate_sub_sq_le_lyapSeq P θ θps hsmooth.1 hδ (fun i ↦ (hsens i).1)
        hρ0 hγ_nn 0
      have hpos : 0 ≤ 3 / 2 + 8 * σ ^ 2 / (c₂ * (n : ℝ)) := by positivity
      dsimp [Δbar, D₀]
      linarith only [h0, hpos]
    · have hk := hlyap k
      have hprod_le : ∏ i ∈ Finset.Icc 1 (k + 1), (1 - μtilde * γ i / 2) ≤ 1 := by
        refine Finset.prod_le_one₀ (fun i hi ↦ ?_) (fun i hi ↦ ?_)
        · have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
          have hle : γ i ≤ 2 / μtilde := (hγ_le_first i hi1).trans hmix1.2.1
          have hmul := mul_le_mul_of_nonneg_left hle hμt_pos.le
          rw [mul_div_cancel₀ _ hμt_pos.ne'] at hmul
          linarith only [hmul]
        · have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
          have := mul_nonneg hμt_pos.le (hγ_nn i hi1)
          linarith only [this]
      have hD₀_nn : 0 ≤ D₀ := by
        have h0 := integral_avgIterate_sub_sq_le_lyapSeq P θ θps hsmooth.1 hδ
          (fun i ↦ (hsens i).1) hρ0 hγ_nn 0
        have hint0 : 0 ≤ ∫ ω, ‖avgIterate (fun i ↦ θ 0 i ω) - θps‖ ^ 2 ∂P :=
          integral_nonneg fun _ ↦ sq_nonneg _
        exact hint0.trans h0
      have hprod_mul : (∏ i ∈ Finset.Icc 1 (k + 1), (1 - μtilde * γ i / 2)) * D₀ ≤ D₀ :=
        mul_le_of_le_one_left hD₀_nn hprod_le
      have hk_le1 : γ (k + 1) ≤ γ 1 := hγ_le_first (k + 1) (by omega)
      have hsq_le : γ (k + 1) ^ 2 ≤ γ 1 ^ 2 :=
        pow_le_pow_left₀ (hγ_nn (k + 1) (by omega)) hk_le1 2
      have hb1 : 288 * c₁ * (σ ^ 2 + ς ^ 2) / (ρ ^ 2 * μtilde) * γ (k + 1) ^ 2 ≤ 3 / 2 := by
        have h1 : 288 * c₁ * (σ ^ 2 + ς ^ 2) * γ 1 ^ 2 ≤ (3 / 2) * (ρ ^ 2 * μtilde) := by
          linarith only [hγ1_quad]
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (ρ ^ 2 * μtilde)⁻¹)
        have hden : ρ ^ 2 * μtilde ≠ 0 := (by positivity : 0 < ρ ^ 2 * μtilde).ne'
        have hid : (ρ ^ 2 * μtilde)⁻¹ * (288 * c₁ * (σ ^ 2 + ς ^ 2) * γ 1 ^ 2) =
            288 * c₁ * (σ ^ 2 + ς ^ 2) / (ρ ^ 2 * μtilde) * γ 1 ^ 2 := by
          field_simp [hden]
        have hid2 : (ρ ^ 2 * μtilde)⁻¹ * ((3 / 2) * (ρ ^ 2 * μtilde)) = 3 / 2 := by
          field_simp [hden]
        rw [hid, hid2] at h2
        have hc : 0 ≤ 288 * c₁ * (σ ^ 2 + ς ^ 2) / (ρ ^ 2 * μtilde) := by positivity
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
  have hΔbar_nn : 0 ≤ Δbar := by
    have hint0 : 0 ≤ ∫ ω, ‖avgIterate (fun i ↦ θ 0 i ω) - θps‖ ^ 2 ∂P :=
      integral_nonneg fun _ ↦ sq_nonneg _
    exact hint0.trans (hΔ_all 0)
  have hcons_step : ∀ k : ℕ,
      (n : ℝ)⁻¹ * ∫ ω, ‖consensusError (fun i ↦ θ (k + 1) i ω)‖ ^ 2 ∂P ≤
        (1 - ρ + γ (k + 1) ^ 2 * c₃ / ρ) *
            ((n : ℝ)⁻¹ * ∫ ω, ‖consensusError (fun i ↦ θ k i ω)‖ ^ 2 ∂P) +
          (9 / 2 + 6 * Δbar) * (σ ^ 2 + ς ^ 2) / ρ * γ (k + 1) ^ 2 := by
    intro k
    have hct := consensus_lemma_tight_expectation_exact hgrad hsmooth hsens hmom hhet htraj (hW k)
    have hcoeff_nn : 0 ≤ 6 * (σ ^ 2 + ς ^ 2) * (γ (k + 1) ^ 2 / ρ) := by positivity
    have hΔk := mul_le_mul_of_nonneg_left (hΔ_all k) hcoeff_nn
    have halg : (1 - ρ + γ (k + 1) ^ 2 * c₃ / ρ) *
            ((n : ℝ)⁻¹ * ∫ ω, ‖consensusError (fun i ↦ θ k i ω)‖ ^ 2 ∂P) +
          6 * (σ ^ 2 + ς ^ 2) * (γ (k + 1) ^ 2 / ρ) * Δbar +
          (9 / 2) * (σ ^ 2 + ς ^ 2) * (γ (k + 1) ^ 2 / ρ) =
        (1 - ρ + γ (k + 1) ^ 2 * c₃ / ρ) *
            ((n : ℝ)⁻¹ * ∫ ω, ‖consensusError (fun i ↦ θ k i ω)‖ ^ 2 ∂P) +
          (9 / 2 + 6 * Δbar) * (σ ^ 2 + ς ^ 2) / ρ * γ (k + 1) ^ 2 := by
      ring
    linarith only [hct, hΔk, halg]
  have hu0_nn : 0 ≤ (n : ℝ)⁻¹ * ∫ ω, ‖consensusError (fun i ↦ θ 0 i ω)‖ ^ 2 ∂P :=
    mul_nonneg (inv_nonneg.mpr hn_pos.le) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hgeom := stepSizeGeomSum_exact_le
    (u := fun k ↦ (n : ℝ)⁻¹ * ∫ ω, ‖consensusError (fun i ↦ θ k i ω)‖ ^ 2 ∂P) hρ0 hρ1
    hc₃_pos.le (by positivity : 0 ≤ (9 / 2 + 6 * Δbar) * (σ ^ 2 + ς ^ 2) / ρ) hγ_nn hγ_anti
    hγ1_c3_sq hratio_cs hu0_nn hcons_step t
  have halg : (4 / ρ) * ((9 / 2 + 6 * Δbar) * (σ ^ 2 + ς ^ 2) / ρ) * γ (t + 1) ^ 2 =
      2 * (9 + 12 * Δbar) * (σ ^ 2 + ς ^ 2) / ρ ^ 2 * γ (t + 1) ^ 2 := by
    field_simp [hρ0.ne']
    ring
  linarith only [hgeom, halg]

/-- **Theorem 1 under literal `(2, 3)` root ratios (`main.tex:463-467`) with `γ 1 ≤ 1` and
`0 < σ ^ 2 + ς ^ 2`**: when `γ 1 ≤ 1` and `0 < σ ^ 2 + ς ^ 2`, the paper's `main.tex:464, 467`
step-size conditions imply `dsgdGd_convergence`. -/
theorem dsgdGd_convergence_unit_ratio [NeZero n] [StandardBorelSpace Ω] [MeasurableSpace Z]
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
    (hhet : HasLinearGrowthHeterogeneity D g θps ς)
    (htraj : IsDsgdGdTrajectory P ℱ W γ D g θ Zrv)
    (hθps : avgExpectedGrad D g θps θps = 0)
    (hδ : 0 < δ)
    (hε_lt : avgSensitivity ε < μ / ((1 + δ) * L))
    (hW : ∀ s : ℕ, IsMixingMatrix (W s) ρ)
    (hγ_nn : ∀ j ≥ 1, 0 ≤ γ j)
    (hγ_anti : ∀ j ≥ 1, γ (j + 1) ≤ γ j)
    (hγ1_one : γ 1 ≤ 1)
    (hγ1_c2 : γ 1 ≤
      effStrongConvexity μ L δ (avgSensitivity ε) / lyapC2 L σ n (maxSensitivity ε))
    (hγ1_c3 : γ 1 ≤ ρ / Real.sqrt (2 * lyapC3 L σ (maxSensitivity ε)))
    (hspos : 0 < σ ^ 2 + ς ^ 2)
    (hγ1_sqrt : γ 1 ≤
      Real.sqrt (ρ ^ 2 * effStrongConvexity μ L δ (avgSensitivity ε) /
        (192 * repairedC1 L δ (avgSensitivity ε) (maxSensitivity ε) * (σ ^ 2 + ς ^ 2))))
    (hγ1_mix : γ 1 ≤
      ρ * repairedC1 L δ (avgSensitivity ε) (maxSensitivity ε) /
        (4 * effStrongConvexity μ L δ (avgSensitivity ε) *
          repairedC1 L δ (avgSensitivity ε) (maxSensitivity ε) +
          ρ * lyapC2 L σ n (maxSensitivity ε)))
    (hcbrt : ∀ j ≥ 1,
      γ j ^ 3 ≤ (1 + effStrongConvexity μ L δ (avgSensitivity ε) / 4 * γ (j + 1) ^ 3) *
        γ (j + 1) ^ 3)
    (hcs_ratio : ∀ j ≥ 1, γ j ≤ (1 + ρ / (4 - 2 * ρ)) * γ (j + 1))
    (t : ℕ) :
    let D₀ := lyapSeq P γ θ θps L δ ε ρ 0
    let Δbar := D₀ + 3 / 2 + 8 * σ ^ 2 / (lyapC2 L σ n (maxSensitivity ε) * (n : ℝ))
    (∫ ω, ‖avgIterate (fun i ↦ θ (t + 1) i ω) - θps‖ ^ 2 ∂P ≤
      (∏ i ∈ Finset.Icc 1 (t + 1),
          (1 - effStrongConvexity μ L δ (avgSensitivity ε) * γ i / 2)) * D₀ +
        288 * repairedC1 L δ (avgSensitivity ε) (maxSensitivity ε) * (σ ^ 2 + ς ^ 2) /
          (ρ ^ 2 * effStrongConvexity μ L δ (avgSensitivity ε)) * γ (t + 1) ^ 2 +
        8 * σ ^ 2 / (effStrongConvexity μ L δ (avgSensitivity ε) * (n : ℝ)) * γ (t + 1)) ∧
    ((n : ℝ)⁻¹ * ∫ ω, ‖consensusError (fun i ↦ θ (t + 1) i ω)‖ ^ 2 ∂P ≤
      (1 - ρ / 2) ^ (t + 1) * ((n : ℝ)⁻¹ * ∫ ω, ‖consensusError (fun i ↦ θ 0 i ω)‖ ^ 2 ∂P) +
        2 * (9 + 12 * Δbar) * (σ ^ 2 + ς ^ 2) / ρ ^ 2 * γ (t + 1) ^ 2) := by
  have hc₁_pos : 0 < repairedC1 L δ (avgSensitivity ε) (maxSensitivity ε) :=
    repairedC1_pos hsmooth.1 hδ (avgSensitivity_pos fun i ↦ (hsens i).1)
      (maxSensitivity_pos fun i ↦ (hsens i).1).le
  have hμt_nn : 0 ≤ effStrongConvexity μ L δ (avgSensitivity ε) := by
    rw [effStrongConvexity_def]
    have hden : 0 < (1 + δ) * L := mul_pos (by linarith) hsmooth.1
    linarith only [(lt_div_iff₀ hden).mp hε_lt]
  have hquad : 192 * repairedC1 L δ (avgSensitivity ε) (maxSensitivity ε) * (σ ^ 2 + ς ^ 2) *
      γ 1 ^ 2 ≤ ρ ^ 2 * effStrongConvexity μ L δ (avgSensitivity ε) := by
    have hden :
        0 < 192 * repairedC1 L δ (avgSensitivity ε) (maxSensitivity ε) * (σ ^ 2 + ς ^ 2) := by
      positivity
    have hsq : γ 1 ^ 2 ≤ ρ ^ 2 * effStrongConvexity μ L δ (avgSensitivity ε) /
        (192 * repairedC1 L δ (avgSensitivity ε) (maxSensitivity ε) * (σ ^ 2 + ς ^ 2)) := by
      have h1 := pow_le_pow_left₀ (hγ_nn 1 le_rfl) hγ1_sqrt 2
      rwa [Real.sq_sqrt (by positivity)] at h1
    linarith only [(le_div_iff₀ hden).mp hsq]
  have hratio := stepSizeRatioSq_of_unit_cbrt (div_nonneg hμt_nn (by norm_num)) hγ_nn hγ_anti
    hγ1_one hcbrt
  exact dsgdGd_convergence hgrad hsc hsmooth hsens hmom hhet htraj hθps hδ hε_lt hW hγ_nn
    hγ_anti hγ1_c2 hγ1_c3 hquad hγ1_mix hratio hcs_ratio t

/-- **Harmonic step-size `O(1/t)` and `O(1/t^2)` rate corollary (`L489`)**:
when `γ t = a₀ / (a₁ + t)` with `12 / μ̃ ≤ a₀` and `a₁` sufficiently large that all `Theorem 1`
conditions hold (`4 ≤ a₁` and the geometric/Lyapunov ratio caps hold), the expected iterate error
is `O(1 / (t + 1))` and the expected squared consensus error is `O(1 / (t + 1) ^ 2)` globally for
all `t : ℕ`. -/
theorem dsgdGd_convergence_harmonic [NeZero n] [StandardBorelSpace Ω] [MeasurableSpace Z]
    [PseudoMetricSpace Z] [SecondCountableTopology Z] [BorelSpace Z]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {W : ℕ → Matrix (Fin n) (Fin n) ℝ}
    {D : Fin n → EuclideanSpace ℝ (Fin d) → Measure Z}
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
    {θ : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d)} {Zrv : ℕ → Fin n → Ω → Z}
    {μ L ρ σ ς δ a₀ a₁ : ℝ} {ε : Fin n → ℝ} {θps : EuclideanSpace ℝ (Fin d)}
    (hgrad : HasExpectedGradient D ℓ g)
    (hsc : IsExpectedStronglyConvex D ℓ μ)
    (hsmooth : IsJointlySmoothLoss L ℓ g)
    (hsens : IsAgentSensitive D ε)
    (hmom : HasLinearGrowthSecondMoment D g θps σ)
    (hhet : HasLinearGrowthHeterogeneity D g θps ς)
    (htraj : IsDsgdGdTrajectory P ℱ W (fun t ↦ a₀ / (a₁ + (t : ℝ))) D g θ Zrv)
    (hθps : avgExpectedGrad D g θps θps = 0)
    (hδ : 0 < δ)
    (hε_lt : avgSensitivity ε < μ / ((1 + δ) * L))
    (hW : ∀ s : ℕ, IsMixingMatrix (W s) ρ)
    (ha₀ : 12 / effStrongConvexity μ L δ (avgSensitivity ε) ≤ a₀)
    (ha₁ : 4 ≤ a₁)
    (ha₁_cs : 8 * (4 - 2 * ρ) ≤ ρ * a₁)
    (hγ1_c2 : a₀ / (a₁ + 1) ≤
      effStrongConvexity μ L δ (avgSensitivity ε) / lyapC2 L σ n (maxSensitivity ε))
    (hγ1_c3 : a₀ / (a₁ + 1) ≤ ρ / Real.sqrt (2 * lyapC3 L σ (maxSensitivity ε)))
    (hγ1_quad : 192 * repairedC1 L δ (avgSensitivity ε) (maxSensitivity ε) * (σ ^ 2 + ς ^ 2) *
      (a₀ / (a₁ + 1)) ^ 2 ≤ ρ ^ 2 * effStrongConvexity μ L δ (avgSensitivity ε))
    (hγ1_mix : a₀ / (a₁ + 1) ≤
      ρ * repairedC1 L δ (avgSensitivity ε) (maxSensitivity ε) /
        (4 * effStrongConvexity μ L δ (avgSensitivity ε) *
          repairedC1 L δ (avgSensitivity ε) (maxSensitivity ε) +
          ρ * lyapC2 L σ n (maxSensitivity ε))) :
    ∃ C₁ C₂ : ℝ, ∀ t : ℕ,
      (t + 1 : ℝ) * ∫ ω, ‖avgIterate (fun i ↦ θ (t + 1) i ω) - θps‖ ^ 2 ∂P ≤ C₁ ∧
      (t + 1 : ℝ) ^ 2 * ((n : ℝ)⁻¹ * ∫ ω, ‖consensusError (fun i ↦ θ (t + 1) i ω)‖ ^ 2 ∂P) ≤
        C₂ := by
  let γ : ℕ → ℝ := fun t ↦ a₀ / (a₁ + (t : ℝ))
  let μtilde := effStrongConvexity μ L δ (avgSensitivity ε)
  let c₁ := repairedC1 L δ (avgSensitivity ε) (maxSensitivity ε)
  let c₂ := lyapC2 L σ n (maxSensitivity ε)
  have hμt_pos : 0 < μtilde := by
    dsimp [μtilde]; rw [effStrongConvexity_def]
    have hden : 0 < (1 + δ) * L := mul_pos (by linarith) hsmooth.1
    linarith only [(lt_div_iff₀ hden).mp hε_lt]
  have hc₁_pos : 0 < c₁ := repairedC1_pos hsmooth.1 hδ (avgSensitivity_pos fun i ↦ (hsens i).1)
    (maxSensitivity_pos fun i ↦ (hsens i).1).le
  have hc₂_pos : 0 < c₂ := lyapC2_pos hsmooth.1 (maxSensitivity_pos fun i ↦ (hsens i).1).le
  have ha₀_pos : 0 < a₀ := lt_of_lt_of_le (div_pos (by norm_num) hμt_pos) ha₀
  have hρ0 : 0 < ρ := (hW 0).2.1
  have hρ1 : ρ ≤ 1 := (hW 0).2.2.1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hγ_nn : ∀ j ≥ 1, 0 ≤ γ j := fun j hj ↦ div_nonneg ha₀_pos.le (by positivity)
  have hγ_anti : ∀ j ≥ 1, γ (j + 1) ≤ γ j := fun j hj ↦
    div_le_div_of_nonneg_left ha₀_pos.le (by positivity) (by push_cast; linarith)
  have hratio_lya : ∀ j ≥ 1, γ j ^ 2 ≤ (1 + μtilde / 4 * γ (j + 1)) * γ (j + 1) ^ 2 := by
    intro j hj
    have h3 : 3 ≤ μtilde / 4 * a₀ := by
      have h1 := (div_le_iff₀ hμt_pos).mp ha₀
      linarith only [h1]
    let k : ℝ := a₁ + (j : ℝ)
    have hk4 : 4 ≤ k := by
      dsimp [k]
      have : (1 : ℝ) ≤ j := by exact_mod_cast hj
      linarith
    have hk_pos : 0 < k := by linarith only [hk4]
    have hk1_pos : 0 < k + 1 := by linarith only [hk4]
    have hrew1 : γ j = a₀ / k := by simp [γ, k]
    have hrew2 : γ (j + 1) = a₀ / (k + 1) := by simp [γ, k, Nat.cast_succ, add_assoc]
    rw [hrew1, hrew2]
    have hineq : (a₀ / k) ^ 2 ≤ (1 + 3 / (k + 1)) * (a₀ / (k + 1)) ^ 2 := by
      rw [div_pow, div_pow, one_add_div hk1_pos.ne', div_mul_div_comm,
        div_le_div_iff₀ (sq_pos_of_pos hk_pos) (by positivity)]
      have : (k + 1) ^ 2 * (k + 1) ≤ k ^ 2 * (k + 1 + 3) := by
        have hdiff : k ^ 2 * (k + 1 + 3) - (k + 1) ^ 3 = k * (k - 3) - 1 := by ring
        nlinarith only [hk4, hdiff]
      have hfin : a₀ ^ 2 * (k + 1) ^ 3 ≤ (k + 1 + 3) * a₀ ^ 2 * k ^ 2 := by
        nlinarith only [this, sq_nonneg a₀]
      linarith only [hfin]
    have hcoef : 1 + 3 / (k + 1) ≤ 1 + μtilde / 4 * (a₀ / (k + 1)) := by
      rw [mul_div_assoc', add_le_add_iff_left]
      exact div_le_div_of_nonneg_right h3 hk1_pos.le
    exact hineq.trans (mul_le_mul_of_nonneg_right hcoef (by positivity))
  have hratio_cs : ∀ j ≥ 1, γ j ≤ (1 + ρ / (4 - 2 * ρ)) * γ (j + 1) := by
    intro j hj
    let k : ℝ := a₁ + (j : ℝ)
    have hk4 : 4 ≤ k := by
      dsimp [k]
      have : (1 : ℝ) ≤ j := by exact_mod_cast hj
      linarith
    have hk_pos : 0 < k := by linarith only [hk4]
    have hk1_pos : 0 < k + 1 := by linarith only [hk4]
    have h42_pos : 0 < 4 - 2 * ρ := by linarith only [hρ1]
    have hrew1 : γ j = a₀ / k := by simp [γ, k]
    have hrew2 : γ (j + 1) = a₀ / (k + 1) := by simp [γ, k, Nat.cast_succ, add_assoc]
    rw [hrew1, hrew2, one_add_div h42_pos.ne', div_mul_div_comm,
      div_le_div_iff₀ hk_pos (by positivity)]
    have hk_a₁ : a₁ ≤ k := by dsimp [k]; linarith only [Nat.cast_nonneg (α := ℝ) j]
    have h1 : 4 - 2 * ρ ≤ ρ * k := by nlinarith only [ha₁_cs, hk_a₁, h42_pos, hρ0]
    have h2 : (k + 1) * (4 - 2 * ρ) ≤ (4 - 2 * ρ + ρ) * k := by nlinarith only [h1]
    nlinarith only [h2, ha₀_pos]
  let D₀ := lyapSeq P γ θ θps L δ ε ρ 0
  let Δbar := D₀ + 3 / 2 + 8 * σ ^ 2 / (c₂ * (n : ℝ))
  have hD₀_nn : 0 ≤ D₀ :=
    (integral_nonneg fun _ ↦ sq_nonneg _).trans
      (integral_avgIterate_sub_sq_le_lyapSeq P θ θps hsmooth.1 hδ (fun i ↦ (hsens i).1) hρ0
        hγ_nn 0)
  have hΔbar_nn : 0 ≤ Δbar := by dsimp [Δbar]; positivity
  have hcA : 0 ≤ 288 * c₁ * (σ ^ 2 + ς ^ 2) / (ρ ^ 2 * μtilde) := by positivity
  have hcB : 0 ≤ 8 * σ ^ 2 / (μtilde * (n : ℝ)) := by positivity
  let C₁ : ℝ := a₁ * D₀ + 288 * c₁ * (σ ^ 2 + ς ^ 2) / (ρ ^ 2 * μtilde) * a₀ ^ 2 / (a₁ + 1) +
    8 * σ ^ 2 / (μtilde * (n : ℝ)) * a₀
  have hEΘ0_nn : 0 ≤ (n : ℝ)⁻¹ * ∫ ω, ‖consensusError (fun i ↦ θ 0 i ω)‖ ^ 2 ∂P :=
    mul_nonneg (inv_nonneg.mpr hn_pos.le) (integral_nonneg fun _ ↦ sq_nonneg _)
  let q : ℝ := 1 - ρ / 2
  have hq0 : 0 ≤ q := by dsimp [q]; linarith only [hρ1]
  have hq1 : q < 1 := by dsimp [q]; linarith only [hρ0]
  have hpoly_exp : ∀ k : ℕ, (k : ℝ) ^ 2 * q ^ k ≤ 16 / ρ ^ 2 := by
    intro k
    have hbin : 1 + (k : ℝ) * (ρ / 2) ≤ (1 + ρ / 2) ^ k :=
      one_add_mul_le_pow (by linarith only [hρ0]) k
    have hq_inv : (1 - ρ / 2) * (1 + ρ / 2) ≤ 1 := by nlinarith only [sq_nonneg ρ]
    have hq_le : q ≤ (1 + ρ / 2)⁻¹ := by
      rw [← one_div, le_div_iff₀ (by positivity)]
      exact hq_inv
    have hpow_le : q ^ k ≤ ((1 + ρ / 2) ^ k)⁻¹ := by
      rw [← inv_pow]
      exact pow_le_pow_left₀ hq0 hq_le k
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simp only [CharP.cast_eq_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        pow_zero, mul_one]
      positivity
    · rcases le_or_gt k 1 with hk1 | hk2
      · interval_cases k; simp only [Nat.cast_one, one_pow, pow_one, one_mul]
        have : q ≤ 16 / ρ ^ 2 := by
          have : 1 ≤ 16 / ρ ^ 2 :=
            (one_le_div (sq_pos_of_pos hρ0)).mpr (by nlinarith only [hρ0, hρ1])
          linarith only [hq1, this]
        exact this
      · have hk2' : 2 ≤ k := hk2
        have hbin2 : (k : ℝ) * ((k : ℝ) - 1) / 2 * (ρ / 2) ^ 2 ≤ (1 + ρ / 2) ^ k := by
          have hadd := add_pow (ρ / 2) 1 k
          rw [add_comm (ρ / 2) 1] at hadd
          have hchoose : (k : ℝ) * ((k : ℝ) - 1) / 2 * (ρ / 2) ^ 2 ≤
              (ρ / 2) ^ 2 * 1 ^ (k - 2) * ((k.choose 2 : ℕ) : ℝ) := by
            rw [Nat.choose_two_right]
            have hdiv2 : (k * (k - 1) / 2 : ℕ) * 2 = k * (k - 1) :=
              Nat.div_mul_cancel (Nat.even_mul_pred_self k).two_dvd
            have hcast : ((k * (k - 1) / 2 : ℕ) : ℝ) * 2 = (k : ℝ) * ((k : ℝ) - 1) := by
              have h1 : ((k * (k - 1) : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
                rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
              rw [← h1]
              exact_mod_cast hdiv2
            have hhalf : ((k * (k - 1) / 2 : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
              linarith only [hcast]
            rw [hhalf, one_pow, mul_one]
            ring_nf
            rfl
          have hmem : 2 ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
          have hsum_term := Finset.single_le_sum (f := fun m ↦
              (ρ / 2) ^ m * 1 ^ (k - m) * (k.choose m : ℝ))
            (fun m _ ↦ by positivity) hmem
          rw [← hadd] at hsum_term
          exact hchoose.trans hsum_term
        have hk_quad : (k : ℝ) ^ 2 / 4 ≤ (k : ℝ) * ((k : ℝ) - 1) / 2 := by
          have : (2 : ℝ) ≤ k := by exact_mod_cast hk2'
          nlinarith only [this]
        have hlow : (k : ℝ) ^ 2 * ρ ^ 2 / 16 ≤ (1 + ρ / 2) ^ k := by
          nlinarith only [hbin2, hk_quad, sq_nonneg ρ]
        have hinv : ((1 + ρ / 2) ^ k)⁻¹ ≤ 16 / ((k : ℝ) ^ 2 * ρ ^ 2) := by
          exact inv_le_of_inv_le₀ (by positivity) (by simpa [one_div] using hlow)
        calc (k : ℝ) ^ 2 * q ^ k ≤ (k : ℝ) ^ 2 * ((1 + ρ / 2) ^ k)⁻¹ :=
              mul_le_mul_of_nonneg_left hpow_le (sq_nonneg _)
          _ ≤ (k : ℝ) ^ 2 * (16 / ((k : ℝ) ^ 2 * ρ ^ 2)) :=
              mul_le_mul_of_nonneg_left hinv (sq_nonneg _)
          _ = 16 / ρ ^ 2 := by
              have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
              field_simp [hk_ne, hρ0.ne']
  let C₂ : ℝ := (16 / ρ ^ 2) * ((n : ℝ)⁻¹ * ∫ ω, ‖consensusError (fun i ↦ θ 0 i ω)‖ ^ 2 ∂P) +
    2 * (9 + 12 * Δbar) * (σ ^ 2 + ς ^ 2) / ρ ^ 2 * a₀ ^ 2
  refine ⟨C₁, C₂, fun t ↦ ?_⟩
  obtain ⟨ht1, ht2⟩ := dsgdGd_convergence hgrad hsc hsmooth hsens hmom hhet htraj hθps hδ hε_lt
    hW hγ_nn hγ_anti (by simpa using hγ1_c2) (by simpa using hγ1_c3) (by simpa using hγ1_quad)
    (by simpa using hγ1_mix) hratio_lya hratio_cs t
  have ha₁_pos : 0 < a₁ := by linarith only [ha₁]
  have ht1_pos : (0 : ℝ) < (t + 1 : ℝ) := by positivity
  have hprod_tel :
      ∏ i ∈ Finset.Icc 1 (t + 1), (1 - μtilde * γ i / 2) ≤ a₁ / (a₁ + (t + 1 : ℝ)) := by
    have hfac_le : ∀ i ∈ Finset.Icc 1 (t + 1),
        (1 - μtilde * γ i / 2) ≤ (a₁ + (i : ℝ) - 1) / (a₁ + (i : ℝ)) := fun i hi ↦ by
      have hden : 0 < a₁ + (i : ℝ) := by positivity
      have h6 : 1 ≤ μtilde * a₀ / 2 := by
        have := (div_le_iff₀ hμt_pos).mp ha₀
        linarith only [this]
      have hsub : 1 - μtilde * γ i / 2 = 1 - (μtilde * a₀ / 2) / (a₁ + (i : ℝ)) := by
        dsimp [γ]; ring
      rw [hsub, show (a₁ + (i : ℝ) - 1) / (a₁ + (i : ℝ)) = 1 - 1 / (a₁ + (i : ℝ)) by
        field_simp [hden.ne']]
      gcongr
    have hprod_mono : ∏ i ∈ Finset.Icc 1 (t + 1), (1 - μtilde * γ i / 2) ≤
        ∏ i ∈ Finset.Icc 1 (t + 1), ((a₁ + (i : ℝ) - 1) / (a₁ + (i : ℝ))) :=
      Finset.prod_le_prod₀ (fun i hi ↦ by
        have hi1 := (Finset.mem_Icc.mp hi).1
        have hmix := le_stepMix_props hρ0 hρ1 hμt_pos hc₁_pos hc₂_pos (hγ_nn 1 le_rfl)
          (by simpa [γ] using hγ1_mix)
        have hi1_real : (1 : ℝ) ≤ i := by exact_mod_cast hi1
        have hle1 : γ i ≤ γ 1 := div_le_div_of_nonneg_left ha₀_pos.le
          (by positivity) (by push_cast; linarith only [hi1_real])
        have hle' : γ i ≤ 2 / μtilde := hle1.trans (by simpa [γ] using hmix.2.1)
        have hmul := mul_le_mul_of_nonneg_left hle' hμt_pos.le
        rw [mul_div_cancel₀ _ hμt_pos.ne'] at hmul
        linarith only [hmul]) hfac_le
    have htel : ∀ k : ℕ, ∏ i ∈ Finset.Icc 1 (k + 1), ((a₁ + (i : ℝ) - 1) / (a₁ + (i : ℝ))) =
        a₁ / (a₁ + (k + 1 : ℝ)) := by
      intro k
      induction k with
      | zero =>
        simp only [zero_add, Finset.Icc_self, Finset.prod_singleton, Nat.cast_one,
          add_sub_cancel_right, Nat.cast_zero]
      | succ k ih =>
        have hsp : Finset.Icc 1 (k + 2) = insert (k + 2) (Finset.Icc 1 (k + 1)) := by
          ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsp, Finset.prod_insert (by simp), ih]
        have hd1 : a₁ + (k + 1 : ℝ) ≠ 0 := by positivity
        have hd2 : a₁ + (k + 2 : ℝ) ≠ 0 := by positivity
        push_cast
        field_simp [hd1, hd2]
        ring
    exact hprod_mono.trans_eq (htel t)
  have hb1 : (t + 1 : ℝ) * (∏ i ∈ Finset.Icc 1 (t + 1), (1 - μtilde * γ i / 2)) * D₀ ≤ a₁ * D₀ := by
    have h1 : (t + 1 : ℝ) * (a₁ / (a₁ + (t + 1 : ℝ))) ≤ a₁ := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith only [ha₁_pos, ht1_pos]
    have h2 : (t + 1 : ℝ) * ∏ i ∈ Finset.Icc 1 (t + 1), (1 - μtilde * γ i / 2) ≤ a₁ :=
      (mul_le_mul_of_nonneg_left hprod_tel ht1_pos.le).trans h1
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_right h2 hD₀_nn).trans' (by ring_nf; rfl)
  have hγt_le : (t + 1 : ℝ) * γ (t + 1) ≤ a₀ := by
    dsimp [γ]
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    push_cast
    nlinarith only [ha₁_pos, ha₀_pos, Nat.cast_nonneg (α := ℝ) t]
  have hγt_sq_le : (t + 1 : ℝ) * γ (t + 1) ^ 2 ≤ a₀ ^ 2 / (a₁ + 1) := by
    have h1 : (t + 1 : ℝ) * γ (t + 1) ≤ a₀ := hγt_le
    have h2 : γ (t + 1) ≤ a₀ / (a₁ + 1) := by
      dsimp [γ]
      have ht_nn : (0 : ℝ) ≤ t := Nat.cast_nonneg t
      exact div_le_div_of_nonneg_left ha₀_pos.le (by positivity) (by push_cast; linarith)
    calc (t + 1 : ℝ) * γ (t + 1) ^ 2 = ((t + 1 : ℝ) * γ (t + 1)) * γ (t + 1) := by ring
      _ ≤ a₀ * (a₀ / (a₁ + 1)) :=
          mul_le_mul h1 h2 (div_nonneg ha₀_pos.le (by positivity)) ha₀_pos.le
      _ = a₀ ^ 2 / (a₁ + 1) := by ring
  have hrate1 : (t + 1 : ℝ) * ∫ ω, ‖avgIterate (fun i ↦ θ (t + 1) i ω) - θps‖ ^ 2 ∂P ≤ C₁ := by
    have hm := mul_le_mul_of_nonneg_left ht1 ht1_pos.le
    have h2 := mul_le_mul_of_nonneg_left hγt_sq_le hcA
    have h3 := mul_le_mul_of_nonneg_left hγt_le hcB
    have hdist :
        (t + 1 : ℝ) *
            ((∏ i ∈ Finset.Icc 1 (t + 1), (1 - μtilde * γ i / 2)) * D₀ +
              288 * c₁ * (σ ^ 2 + ς ^ 2) / (ρ ^ 2 * μtilde) * γ (t + 1) ^ 2 +
              8 * σ ^ 2 / (μtilde * (n : ℝ)) * γ (t + 1)) =
          (t + 1 : ℝ) * (∏ i ∈ Finset.Icc 1 (t + 1), (1 - μtilde * γ i / 2)) * D₀ +
            288 * c₁ * (σ ^ 2 + ς ^ 2) / (ρ ^ 2 * μtilde) * ((t + 1 : ℝ) * γ (t + 1) ^ 2) +
            8 * σ ^ 2 / (μtilde * (n : ℝ)) * ((t + 1 : ℝ) * γ (t + 1)) := by
      ring
    have hC₁_eq : C₁ = a₁ * D₀ +
        288 * c₁ * (σ ^ 2 + ς ^ 2) / (ρ ^ 2 * μtilde) * (a₀ ^ 2 / (a₁ + 1)) +
        8 * σ ^ 2 / (μtilde * (n : ℝ)) * a₀ := by
      dsimp [C₁]
      ring
    dsimp [D₀, γ, μtilde, c₁] at hm hb1 h2 h3 hdist ⊢
    rw [hC₁_eq]
    linarith only [hm, hb1, h2, h3, hdist]
  have hγt_sq_2 : (t + 1 : ℝ) ^ 2 * γ (t + 1) ^ 2 ≤ a₀ ^ 2 := by
    have heq : (t + 1 : ℝ) ^ 2 * γ (t + 1) ^ 2 = ((t + 1 : ℝ) * γ (t + 1)) ^ 2 := by ring
    rw [heq]
    exact pow_le_pow_left₀ (mul_nonneg ht1_pos.le (div_nonneg ha₀_pos.le (by positivity))) hγt_le 2
  have hrate2 : (t + 1 : ℝ) ^ 2 * ((n : ℝ)⁻¹ *
      ∫ ω, ‖consensusError (fun i ↦ θ (t + 1) i ω)‖ ^ 2 ∂P) ≤ C₂ := by
    have hm := mul_le_mul_of_nonneg_left ht2 (sq_nonneg (t + 1 : ℝ))
    have hp := hpoly_exp (t + 1)
    push_cast at hp
    have h1 := mul_le_mul_of_nonneg_right hp hEΘ0_nn
    have h2 := mul_le_mul_of_nonneg_left hγt_sq_2
      (by positivity : 0 ≤ 2 * (9 + 12 * Δbar) * (σ ^ 2 + ς ^ 2) / ρ ^ 2)
    have hdist :
        (t + 1 : ℝ) ^ 2 *
            (q ^ (t + 1) * ((n : ℝ)⁻¹ * ∫ ω, ‖consensusError (fun i ↦ θ 0 i ω)‖ ^ 2 ∂P) +
              2 * (9 + 12 * Δbar) * (σ ^ 2 + ς ^ 2) / ρ ^ 2 * γ (t + 1) ^ 2) =
          (t + 1 : ℝ) ^ 2 * q ^ (t + 1) *
              ((n : ℝ)⁻¹ * ∫ ω, ‖consensusError (fun i ↦ θ 0 i ω)‖ ^ 2 ∂P) +
            2 * (9 + 12 * Δbar) * (σ ^ 2 + ς ^ 2) / ρ ^ 2 *
              ((t + 1 : ℝ) ^ 2 * γ (t + 1) ^ 2) := by
      ring
    dsimp [C₂, q, Δbar, D₀, γ, μtilde, c₁, c₂] at hm h1 h2 hdist ⊢
    linarith only [hm, h1, h2, hdist]
  exact ⟨hrate1, hrate2⟩

end ConvergenceTheorems

end Papers.arxiv_2209_03811
