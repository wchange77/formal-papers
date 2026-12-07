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

import Papers.arxiv_2209_03811.Existence

import PaperLib.Optimization.FirstOrder.StrongSmooth
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.Holder

/-!
# One-Step Descent Lemma (`arXiv:2209.03811v1`, Lemma 3 & Appendix B)

Conditional and unconditional one-step Lyapunov descent inequalities (`Lemma 3`,
`main.tex:528-535`, Eq. (22)) for the `DSGD-GD` scheme of Qiang Li, Chung-Yiu Yau, and Hoi-To Wai,
*Multi-agent Performative Prediction with Greedy Deployment and Consensus Seeking Agents*
(`arXiv:2209.03811v1`, 2022-09-08), stated using the repaired coupling constant
`repairedC1 = L * (1 + ε_max) ^ 2 / (2 * δ * ε_avg)`.

## Main declarations

* `Papers.arxiv_2209_03811.integrable_norm_avgIterate_sub_sq`,
  `Papers.arxiv_2209_03811.integrable_norm_consensusError_sq`: `L¹` integrability of the
  squared iterate error and consensus error along a `DSGD-GD` trajectory.
* `Papers.arxiv_2209_03811.descent_lemma`: conditional expectation one-step descent bound
  (`Lemma 3`, Eq. (22) at `main.tex:531`) with `repairedC1`.
* `Papers.arxiv_2209_03811.descent_lemma_expectation`: unconditional expectation corollary of
  `descent_lemma` obtained by taking total expectation.

## Source correspondence

* Section 3.1 (`Lemma 3`, `main.tex:528-535`, Eq. (22)) and Appendix B (`main.tex:888-984`).
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace Matrix.Norms.L2Operator MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2209_03811

section Descent

variable {Ω Z : Type*} {d n : ℕ} [mΩ : MeasurableSpace Ω]

/-- `L¹(P)` integrability of `‖avgIterate (fun i ↦ θ t i ·) - θps‖ ^ 2` along a `DSGD-GD`
trajectory. -/
theorem integrable_norm_avgIterate_sub_sq [StandardBorelSpace Ω] [MeasurableSpace Z]
    {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℕ mΩ}
    {W : ℕ → Matrix (Fin n) (Fin n) ℝ} {γ : ℕ → ℝ}
    {D : Fin n → EuclideanSpace ℝ (Fin d) → Measure Z}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
    {θ : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d)} {Zrv : ℕ → Fin n → Ω → Z}
    (htraj : IsDsgdGdTrajectory P ℱ W γ D g θ Zrv)
    (θps : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    Integrable (fun ω ↦ ‖avgIterate (fun i ↦ θ t i ω) - θps‖ ^ 2) P := by
  have hsum : MemLp (fun ω ↦ ∑ i : Fin n, θ t i ω) 2 P :=
    memLp_finsetSum Finset.univ fun i _ ↦ htraj.2.1 t i
  have havg : MemLp (fun ω ↦ avgIterate (fun i ↦ θ t i ω)) 2 P := by
    simp_rw [avgIterate_def]
    exact hsum.const_smul (n : ℝ)⁻¹
  exact (havg.sub (memLp_const θps)).integrable_norm_pow (by norm_num)

/-- `L¹(P)` integrability of `‖consensusError (fun i ↦ θ t i ·)‖ ^ 2` along a `DSGD-GD`
trajectory. -/
theorem integrable_norm_consensusError_sq [StandardBorelSpace Ω] [MeasurableSpace Z]
    {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℕ mΩ}
    {W : ℕ → Matrix (Fin n) (Fin n) ℝ} {γ : ℕ → ℝ}
    {D : Fin n → EuclideanSpace ℝ (Fin d) → Measure Z}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
    {θ : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d)} {Zrv : ℕ → Fin n → Ω → Z}
    (htraj : IsDsgdGdTrajectory P ℱ W γ D g θ Zrv) (t : ℕ) :
    Integrable (fun ω ↦ ‖consensusError (fun i ↦ θ t i ω)‖ ^ 2) P := by
  have hterm : ∀ i : Fin n,
      Integrable (fun ω ↦ ‖θ t i ω - avgIterate (fun j ↦ θ t j ω)‖ ^ 2) P := fun i ↦ by
    have hsum : MemLp (fun ω ↦ ∑ j : Fin n, θ t j ω) 2 P :=
      memLp_finsetSum Finset.univ fun j _ ↦ htraj.2.1 t j
    have havg : MemLp (fun ω ↦ avgIterate (fun j ↦ θ t j ω)) 2 P := by
      simp_rw [avgIterate_def]
      exact hsum.const_smul (n : ℝ)⁻¹
    exact ((htraj.2.1 t i).sub havg).integrable_norm_pow (by norm_num)
  have heq : (fun ω ↦ ‖consensusError (fun i ↦ θ t i ω)‖ ^ 2) =
      fun ω ↦ ∑ i : Fin n, ‖θ t i ω - avgIterate (fun j ↦ θ t j ω)‖ ^ 2 :=
    funext fun ω ↦ norm_consensusError_sq _
  rw [heq]
  exact integrable_finsetSum Finset.univ fun i _ ↦ hterm i

private lemma strongConvexOn_mul_norm_sq_le_avgExpectedGrad [MeasurableSpace Z]
    {D : Fin n → EuclideanSpace ℝ (Fin d) → Measure Z}
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)} {μ : ℝ}
    (hgrad : HasExpectedGradient D ℓ g)
    (hsc : IsExpectedStronglyConvex D ℓ μ)
    (θbar θps : EuclideanSpace ℝ (Fin d)) :
    μ * ‖θbar - θps‖ ^ 2 ≤
      ⟪avgExpectedGrad D g θbar θps - avgExpectedGrad D g θps θps, θbar - θps⟫_ℝ :=
  TauCeti.mul_norm_sq_le_inner_grad_sub_of_strongConvexOn (hsc.2 θps)
    (fun z ↦ hgrad.hasFDerivAt_avg z θps) θbar θps

private lemma inner_avgIterate_sub_expectedGrad_ge [NeZero n] [MeasurableSpace Z]
    [PseudoMetricSpace Z]
    {D : Fin n → EuclideanSpace ℝ (Fin d) → Measure Z}
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
    {μ L δ : ℝ} {ε : Fin n → ℝ} {θps : EuclideanSpace ℝ (Fin d)}
    (hgrad : HasExpectedGradient D ℓ g)
    (hsc : IsExpectedStronglyConvex D ℓ μ)
    (hsmooth : IsJointlySmoothLoss L ℓ g)
    (hsens : IsAgentSensitive D ε)
    (hd : Measurable fun p : Z × Z ↦ edist p.1 p.2)
    (hθps : avgExpectedGrad D g θps θps = 0)
    (hδ : 0 < δ)
    (θ : Fin n → EuclideanSpace ℝ (Fin d)) :
    effStrongConvexity μ L δ (avgSensitivity ε) * ‖avgIterate θ - θps‖ ^ 2 -
        (repairedC1 L δ (avgSensitivity ε) (maxSensitivity ε) / 2) *
          ((n : ℝ)⁻¹ * ‖consensusError θ‖ ^ 2) ≤
      (n : ℝ)⁻¹ * ⟪avgIterate θ - θps, ∑ i : Fin n, expectedGrad D g i (θ i) (θ i)⟫_ℝ := by
  let θbar := avgIterate θ
  let Δ := θbar - θps
  let εAvg := avgSensitivity ε
  let εMax := maxSensitivity ε
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hεAvg_pos : 0 < εAvg := avgSensitivity_pos fun i ↦ (hsens i).1
  have hεMax_pos : 0 < εMax := maxSensitivity_pos fun i ↦ (hsens i).1
  have hL : 0 < L := hsmooth.1
  have hsc_mono := strongConvexOn_mul_norm_sq_le_avgExpectedGrad hgrad hsc θbar θps
  have hsc_sum : (n : ℝ) * μ * ‖Δ‖ ^ 2 ≤
      ∑ i : Fin n, ⟪Δ, expectedGrad D g i θbar θps - expectedGrad D g i θps θps⟫_ℝ := by
    rw [avgExpectedGrad_def, avgExpectedGrad_def, ← smul_sub, ← Finset.sum_sub_distrib,
      real_inner_smul_left, real_inner_comm] at hsc_mono
    have hmul := mul_le_mul_of_nonneg_left hsc_mono hn_pos.le
    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul, inner_sum] at hmul
    exact hmul
  have hdev_i : ∀ i : Fin n,
      -(L * (1 + εMax) * ‖Δ‖ * ‖θ i - θbar‖ + L * ε i * ‖Δ‖ ^ 2) ≤
        ⟪Δ, expectedGrad D g i (θ i) (θ i) - expectedGrad D g i θbar θps⟫_ℝ := by
    intro i
    have hlip := norm_expectedGrad_sub_le hgrad hsmooth hsens hd i (θ i) θbar (θ i) θps
    have htri : ‖θ i - θps‖ ≤ ‖θ i - θbar‖ + ‖Δ‖ := by
      have heq : θ i - θps = (θ i - θbar) + Δ := by dsimp [Δ]; abel
      rw [heq]
      exact norm_add_le _ _
    have hεi_nn : 0 ≤ ε i := (hsens i).1.le
    have hle_max : ε i ≤ εMax := le_maxSensitivity ε i
    have hgrad_le : ‖expectedGrad D g i (θ i) (θ i) - expectedGrad D g i θbar θps‖ ≤
        L * (1 + εMax) * ‖θ i - θbar‖ + L * ε i * ‖Δ‖ := by
      calc ‖expectedGrad D g i (θ i) (θ i) - expectedGrad D g i θbar θps‖
          ≤ L * ‖θ i - θbar‖ + L * ε i * ‖θ i - θps‖ := hlip
        _ ≤ L * ‖θ i - θbar‖ + L * ε i * (‖θ i - θbar‖ + ‖Δ‖) := by
            gcongr
        _ = L * (1 + ε i) * ‖θ i - θbar‖ + L * ε i * ‖Δ‖ := by ring
        _ ≤ L * (1 + εMax) * ‖θ i - θbar‖ + L * ε i * ‖Δ‖ := by
            gcongr
    have hcs : -⟪Δ, expectedGrad D g i (θ i) (θ i) - expectedGrad D g i θbar θps⟫_ℝ ≤
        ‖Δ‖ * ‖expectedGrad D g i (θ i) (θ i) - expectedGrad D g i θbar θps‖ := by
      rw [← inner_neg_right]
      exact (real_inner_le_norm _ _).trans_eq (by rw [norm_neg])
    have hmul := mul_le_mul_of_nonneg_left hgrad_le (norm_nonneg Δ)
    have halg : ‖Δ‖ * (L * (1 + εMax) * ‖θ i - θbar‖ + L * ε i * ‖Δ‖) =
        L * (1 + εMax) * ‖Δ‖ * ‖θ i - θbar‖ + L * ε i * ‖Δ‖ ^ 2 := by ring
    linarith only [hcs, hmul, halg]
  have hsum_split :
      ∑ i : Fin n, ⟪Δ, expectedGrad D g i (θ i) (θ i)⟫_ℝ =
        ∑ i : Fin n, ⟪Δ, expectedGrad D g i (θ i) (θ i) - expectedGrad D g i θbar θps⟫_ℝ +
          ∑ i : Fin n, ⟪Δ, expectedGrad D g i θbar θps - expectedGrad D g i θps θps⟫_ℝ := by
    have h0 : ∑ i : Fin n, expectedGrad D g i θps θps = 0 := by
      have h := hθps
      rw [avgExpectedGrad_def, smul_eq_zero] at h
      exact h.resolve_left (inv_ne_zero hn_pos.ne')
    rw [← Finset.sum_add_distrib]
    have hsum0 : ∑ i : Fin n, ⟪Δ, expectedGrad D g i θps θps⟫_ℝ = 0 := by
      rw [← inner_sum, h0, inner_zero_right]
    have hsub_eq : ∑ i : Fin n, ⟪Δ, expectedGrad D g i (θ i) (θ i)⟫_ℝ -
          ∑ i : Fin n, ⟪Δ, expectedGrad D g i θps θps⟫_ℝ =
        ∑ i : Fin n, (⟪Δ, expectedGrad D g i (θ i) (θ i)⟫_ℝ -
          ⟪Δ, expectedGrad D g i θps θps⟫_ℝ) := by
      rw [Finset.sum_sub_distrib]
    calc ∑ i : Fin n, ⟪Δ, expectedGrad D g i (θ i) (θ i)⟫_ℝ
        = ∑ i : Fin n, ⟪Δ, expectedGrad D g i (θ i) (θ i)⟫_ℝ -
            ∑ i : Fin n, ⟪Δ, expectedGrad D g i θps θps⟫_ℝ := by rw [hsum0, sub_zero]
      _ = ∑ i : Fin n, (⟪Δ, expectedGrad D g i (θ i) (θ i)⟫_ℝ -
            ⟪Δ, expectedGrad D g i θps θps⟫_ℝ) := hsub_eq
      _ = ∑ i : Fin n, (⟪Δ, expectedGrad D g i (θ i) (θ i) - expectedGrad D g i θbar θps⟫_ℝ +
            ⟪Δ, expectedGrad D g i θbar θps - expectedGrad D g i θps θps⟫_ℝ) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [inner_sub_right, inner_sub_right]
            ring
  let α : ℝ := 2 * δ * εAvg / (1 + εMax)
  have hα_pos : 0 < α := by
    have h1 : 0 < 1 + εMax := by linarith
    positivity
  have hyoung : ∀ i : Fin n,
      L * (1 + εMax) * ‖Δ‖ * ‖θ i - θbar‖ ≤
        δ * εAvg * L * ‖Δ‖ ^ 2 + (repairedC1 L δ εAvg εMax / 2) * ‖θ i - θbar‖ ^ 2 := by
    intro i
    have hsq : 0 ≤ (Real.sqrt α * ‖Δ‖ - (Real.sqrt α)⁻¹ * ‖θ i - θbar‖) ^ 2 := sq_nonneg _
    have hsα_ne : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr hα_pos).ne'
    have hy : ‖Δ‖ * ‖θ i - θbar‖ ≤ (α / 2) * ‖Δ‖ ^ 2 + (1 / (2 * α)) * ‖θ i - θbar‖ ^ 2 := by
      have hexp : (Real.sqrt α * ‖Δ‖ - (Real.sqrt α)⁻¹ * ‖θ i - θbar‖) ^ 2 =
          α * ‖Δ‖ ^ 2 - 2 * (‖Δ‖ * ‖θ i - θbar‖) + α⁻¹ * ‖θ i - θbar‖ ^ 2 := by
        rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt hα_pos.le, inv_pow,
          Real.sq_sqrt hα_pos.le]
        have hcross : 2 * (Real.sqrt α * ‖Δ‖) * ((Real.sqrt α)⁻¹ * ‖θ i - θbar‖) =
            2 * (‖Δ‖ * ‖θ i - θbar‖) := by
          field_simp [hsα_ne]
        rw [hcross]
      rw [hexp] at hsq
      have hid : (α / 2) * ‖Δ‖ ^ 2 + (1 / (2 * α)) * ‖θ i - θbar‖ ^ 2 - ‖Δ‖ * ‖θ i - θbar‖ =
          (1 / 2) * (α * ‖Δ‖ ^ 2 - 2 * (‖Δ‖ * ‖θ i - θbar‖) + α⁻¹ * ‖θ i - θbar‖ ^ 2) := by
        field_simp [hα_pos.ne']
        ring
      have hpos : 0 ≤ (1 / 2 : ℝ) *
          (α * ‖Δ‖ ^ 2 - 2 * (‖Δ‖ * ‖θ i - θbar‖) + α⁻¹ * ‖θ i - θbar‖ ^ 2) :=
        mul_nonneg (by norm_num) hsq
      linarith only [hid, hpos]
    have hcoef1 : L * (1 + εMax) * (α / 2) = δ * εAvg * L := by
      dsimp [α]
      have h1_ne : 1 + εMax ≠ 0 := by linarith
      field_simp [h1_ne]
    have hcoef2 : L * (1 + εMax) * (1 / (2 * α)) = repairedC1 L δ εAvg εMax / 2 := by
      dsimp [α]
      rw [repairedC1_def]
      have h1_ne : 1 + εMax ≠ 0 := by linarith
      field_simp [h1_ne, hδ.ne', hεAvg_pos.ne']
    have hmul := mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ L * (1 + εMax))
    calc L * (1 + εMax) * ‖Δ‖ * ‖θ i - θbar‖
        = L * (1 + εMax) * (‖Δ‖ * ‖θ i - θbar‖) := by ring
      _ ≤ L * (1 + εMax) * ((α / 2) * ‖Δ‖ ^ 2 + (1 / (2 * α)) * ‖θ i - θbar‖ ^ 2) := hmul
      _ = δ * εAvg * L * ‖Δ‖ ^ 2 + (repairedC1 L δ εAvg εMax / 2) * ‖θ i - θbar‖ ^ 2 := by
          rw [mul_add, ← mul_assoc, hcoef1, ← mul_assoc, hcoef2]
  have hdev_sum :
      ∑ i : Fin n, ⟪Δ, expectedGrad D g i (θ i) (θ i) - expectedGrad D g i θbar θps⟫_ℝ ≥
        -((n : ℝ) * (1 + δ) * εAvg * L * ‖Δ‖ ^ 2 +
          (repairedC1 L δ εAvg εMax / 2) * ‖consensusError θ‖ ^ 2) := by
    have h1 :
        ∑ i : Fin n, -(L * (1 + εMax) * ‖Δ‖ * ‖θ i - θbar‖ + L * ε i * ‖Δ‖ ^ 2) ≤
          ∑ i : Fin n, ⟪Δ, expectedGrad D g i (θ i) (θ i) - expectedGrad D g i θbar θps⟫_ℝ :=
      Finset.sum_le_sum fun i _ ↦ hdev_i i
    have h2 :
        ∑ i : Fin n, (L * (1 + εMax) * ‖Δ‖ * ‖θ i - θbar‖ + L * ε i * ‖Δ‖ ^ 2) ≤
          (n : ℝ) * (1 + δ) * εAvg * L * ‖Δ‖ ^ 2 +
            (repairedC1 L δ εAvg εMax / 2) * ‖consensusError θ‖ ^ 2 := by
      have hterm : ∀ i : Fin n,
          L * (1 + εMax) * ‖Δ‖ * ‖θ i - θbar‖ + L * ε i * ‖Δ‖ ^ 2 ≤
            (δ * εAvg * L + L * ε i) * ‖Δ‖ ^ 2 +
              (repairedC1 L δ εAvg εMax / 2) * ‖θ i - θbar‖ ^ 2 := fun i ↦ by
        linarith [hyoung i]
      calc ∑ i : Fin n, (L * (1 + εMax) * ‖Δ‖ * ‖θ i - θbar‖ + L * ε i * ‖Δ‖ ^ 2)
          ≤ ∑ i : Fin n, ((δ * εAvg * L + L * ε i) * ‖Δ‖ ^ 2 +
              (repairedC1 L δ εAvg εMax / 2) * ‖θ i - θbar‖ ^ 2) :=
            Finset.sum_le_sum fun i _ ↦ hterm i
        _ = (∑ i : Fin n, (δ * εAvg * L + L * ε i)) * ‖Δ‖ ^ 2 +
              (repairedC1 L δ εAvg εMax / 2) * ∑ i : Fin n, ‖θ i - θbar‖ ^ 2 := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
        _ = (n : ℝ) * (1 + δ) * εAvg * L * ‖Δ‖ ^ 2 +
              (repairedC1 L δ εAvg εMax / 2) * ‖consensusError θ‖ ^ 2 := by
            rw [norm_consensusError_sq]
            have hsum_ε : ∑ i : Fin n, (δ * εAvg * L + L * ε i) =
                (n : ℝ) * (1 + δ) * εAvg * L := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul, ← Finset.mul_sum]
              have hε_eq : ∑ i : Fin n, ε i = (n : ℝ) * εAvg := by
                dsimp [εAvg]
                rw [avgSensitivity_def]
                field_simp [hn_pos.ne']
              rw [hε_eq]
              ring
            rw [hsum_ε]
    rw [Finset.sum_neg_distrib] at h1
    linarith
  have hcomb :
      (n : ℝ) * effStrongConvexity μ L δ εAvg * ‖Δ‖ ^ 2 -
          (repairedC1 L δ εAvg εMax / 2) * ‖consensusError θ‖ ^ 2 ≤
        ∑ i : Fin n, ⟪Δ, expectedGrad D g i (θ i) (θ i)⟫_ℝ := by
    rw [effStrongConvexity_def, hsum_split]
    linarith
  have hmul := mul_le_mul_of_nonneg_left hcomb (inv_nonneg.mpr hn_pos.le)
  calc effStrongConvexity μ L δ εAvg * ‖Δ‖ ^ 2 -
        (repairedC1 L δ εAvg εMax / 2) * ((n : ℝ)⁻¹ * ‖consensusError θ‖ ^ 2)
      = (n : ℝ)⁻¹ * ((n : ℝ) * effStrongConvexity μ L δ εAvg * ‖Δ‖ ^ 2 -
          (repairedC1 L δ εAvg εMax / 2) * ‖consensusError θ‖ ^ 2) := by
        field_simp [hn_pos.ne']
    _ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪Δ, expectedGrad D g i (θ i) (θ i)⟫_ℝ := hmul
    _ = (n : ℝ)⁻¹ * ⟪avgIterate θ - θps, ∑ i : Fin n, expectedGrad D g i (θ i) (θ i)⟫_ℝ := by
        rw [← inner_sum]

private lemma sum_expectedGrad_diff_norm_sq_le [NeZero n] [MeasurableSpace Z]
    [PseudoMetricSpace Z]
    {D : Fin n → EuclideanSpace ℝ (Fin d) → Measure Z}
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
    {L : ℝ} {ε : Fin n → ℝ} {θps : EuclideanSpace ℝ (Fin d)}
    (hgrad : HasExpectedGradient D ℓ g)
    (hsmooth : IsJointlySmoothLoss L ℓ g)
    (hsens : IsAgentSensitive D ε)
    (hd : Measurable fun p : Z × Z ↦ edist p.1 p.2)
    (θ : Fin n → EuclideanSpace ℝ (Fin d)) :
    ‖∑ i : Fin n, (expectedGrad D g i (θ i) (θ i) - expectedGrad D g i θps θps)‖ ^ 2 ≤
      (n : ℝ) * (L ^ 2 * (1 + maxSensitivity ε) ^ 2 *
        ((n : ℝ) * ‖avgIterate θ - θps‖ ^ 2 + ‖consensusError θ‖ ^ 2)) := by
  let εMax := maxSensitivity ε
  have hcs : (∑ i : Fin n,
      ‖expectedGrad D g i (θ i) (θ i) - expectedGrad D g i θps θps‖) ^ 2 ≤
      (n : ℝ) * ∑ i : Fin n,
        ‖expectedGrad D g i (θ i) (θ i) - expectedGrad D g i θps θps‖ ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n ↦ (1 : ℝ))
      (fun i : Fin n ↦ ‖expectedGrad D g i (θ i) (θ i) - expectedGrad D g i θps θps‖)
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_pow,
      mul_one, one_mul] using h
  have hnorm :
      ‖∑ i : Fin n, (expectedGrad D g i (θ i) (θ i) - expectedGrad D g i θps θps)‖ ^ 2 ≤
      (∑ i : Fin n,
        ‖expectedGrad D g i (θ i) (θ i) - expectedGrad D g i θps θps‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
  have hterm : ∀ i : Fin n,
      ‖expectedGrad D g i (θ i) (θ i) - expectedGrad D g i θps θps‖ ^ 2 ≤
        L ^ 2 * (1 + εMax) ^ 2 * ‖θ i - θps‖ ^ 2 := fun i ↦ by
    have hlip := norm_expectedGrad_sub_le hgrad hsmooth hsens hd i (θ i) θps (θ i) θps
    have hε_le : ε i ≤ εMax := le_maxSensitivity ε i
    have hL : 0 < L := hsmooth.1
    have h1 : ‖expectedGrad D g i (θ i) (θ i) - expectedGrad D g i θps θps‖ ≤
        L * (1 + εMax) * ‖θ i - θps‖ := by
      calc ‖expectedGrad D g i (θ i) (θ i) - expectedGrad D g i θps θps‖
          ≤ L * ‖θ i - θps‖ + L * ε i * ‖θ i - θps‖ := hlip
        _ = L * (1 + ε i) * ‖θ i - θps‖ := by ring
        _ ≤ L * (1 + εMax) * ‖θ i - θps‖ := by gcongr
    have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
    simpa only [mul_pow] using hsq
  calc ‖∑ i : Fin n, (expectedGrad D g i (θ i) (θ i) - expectedGrad D g i θps θps)‖ ^ 2
      ≤ (n : ℝ) * ∑ i : Fin n,
          ‖expectedGrad D g i (θ i) (θ i) - expectedGrad D g i θps θps‖ ^ 2 :=
        hnorm.trans hcs
    _ ≤ (n : ℝ) * ∑ i : Fin n, (L ^ 2 * (1 + εMax) ^ 2 * ‖θ i - θps‖ ^ 2) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i)
          (Nat.cast_nonneg n)
    _ = (n : ℝ) * (L ^ 2 * (1 + εMax) ^ 2 *
          ((n : ℝ) * ‖avgIterate θ - θps‖ ^ 2 + ‖consensusError θ‖ ^ 2)) := by
        rw [← Finset.mul_sum, sum_norm_sub_eq_norm_consensusError_sq]

private lemma condExp_sum_grad_norm_sq_ae_le [NeZero n] [StandardBorelSpace Ω] [MeasurableSpace Z]
    [PseudoMetricSpace Z] [SecondCountableTopology Z] [BorelSpace Z]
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
    (hθps : avgExpectedGrad D g θps θps = 0)
    (t : ℕ) :
    P[fun ω ↦ ((n : ℝ) ^ 2)⁻¹ * ‖∑ i : Fin n, g (θ t i ω) (Zrv (t + 1) i ω)‖ ^ 2 | ℱ t] ≤ᵐ[P]
      fun ω ↦ 2 * σ ^ 2 / (n : ℝ) +
        lyapC2 L σ n (maxSensitivity ε) * ‖avgIterate (fun i ↦ θ t i ω) - θps‖ ^ 2 +
        lyapC2 L σ n (maxSensitivity ε) *
          ((n : ℝ)⁻¹ * ‖consensusError (fun i ↦ θ t i ω)‖ ^ 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  let ξ : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
    ∑ i : Fin n, (g (θ t i ω) (Zrv (t + 1) i ω) - expectedGrad D g i (θ t i ω) (θ t i ω))
  let δg : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
    ∑ i : Fin n, (expectedGrad D g i (θ t i ω) (θ t i ω) - expectedGrad D g i θps θps)
  have hsum_θps : ∑ i : Fin n, expectedGrad D g i θps θps = 0 := by
    have h := hθps
    rw [avgExpectedGrad_def, smul_eq_zero] at h
    exact h.resolve_left (inv_ne_zero hn_pos.ne')
  have hsplit : ∀ ω, ∑ i : Fin n, g (θ t i ω) (Zrv (t + 1) i ω) = ξ ω + δg ω := fun ω ↦ by
    dsimp [ξ, δg]
    rw [← Finset.sum_add_distrib]
    have hsub_eq : ∑ i : Fin n, g (θ t i ω) (Zrv (t + 1) i ω) -
          ∑ i : Fin n, expectedGrad D g i θps θps =
        ∑ i : Fin n, (g (θ t i ω) (Zrv (t + 1) i ω) - expectedGrad D g i θps θps) := by
      rw [Finset.sum_sub_distrib]
    calc ∑ i : Fin n, g (θ t i ω) (Zrv (t + 1) i ω)
        = ∑ i : Fin n, g (θ t i ω) (Zrv (t + 1) i ω) -
            ∑ i : Fin n, expectedGrad D g i θps θps := by rw [hsum_θps, sub_zero]
      _ = ∑ i : Fin n, (g (θ t i ω) (Zrv (t + 1) i ω) - expectedGrad D g i θps θps) := hsub_eq
      _ = ∑ i : Fin n, ((g (θ t i ω) (Zrv (t + 1) i ω) -
            expectedGrad D g i (θ t i ω) (θ t i ω)) +
            (expectedGrad D g i (θ t i ω) (θ t i ω) - expectedGrad D g i θps θps)) :=
            Finset.sum_congr rfl fun i _ ↦ by abel
  have hpw : ∀ ω, ‖∑ i : Fin n, g (θ t i ω) (Zrv (t + 1) i ω)‖ ^ 2 ≤
      2 * ‖ξ ω‖ ^ 2 + 2 * ‖δg ω‖ ^ 2 := fun ω ↦ by
    rw [hsplit ω]
    have hadd : ‖ξ ω + δg ω‖ ^ 2 ≤ (‖ξ ω‖ + ‖δg ω‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
    linarith only [hadd, sq_nonneg (‖ξ ω‖ - ‖δg ω‖)]
  have hg_mem : ∀ i : Fin n, MemLp (fun ω ↦ g (θ t i ω) (Zrv (t + 1) i ω)) 2 P := fun i ↦
    memLp_grad_dsgdGd hgrad hsmooth hsens hmom htraj t i
  have hsum_g_mem : MemLp (fun ω ↦ ∑ i : Fin n, g (θ t i ω) (Zrv (t + 1) i ω)) 2 P :=
    memLp_finsetSum Finset.univ fun i _ ↦ hg_mem i
  have hnorm_g_int : Integrable (fun ω ↦ ‖∑ i : Fin n, g (θ t i ω) (Zrv (t + 1) i ω)‖ ^ 2) P :=
    hsum_g_mem.integrable_norm_pow (by norm_num)
  have hexp_mem : ∀ i : Fin n,
      StronglyMeasurable[ℱ t] (fun ω ↦ expectedGrad D g i (θ t i ω) (θ t i ω)) ∧
      MemLp (fun ω ↦ expectedGrad D g i (θ t i ω) (θ t i ω)) 2 P := fun i ↦
    memLp_expectedGrad_self hgrad hsmooth hsens htraj t i
  have hξ_mem : MemLp ξ 2 P :=
    memLp_finsetSum Finset.univ fun i _ ↦ (hg_mem i).sub (hexp_mem i).2
  have hξ_int : Integrable (fun ω ↦ ‖ξ ω‖ ^ 2) P := hξ_mem.integrable_norm_pow (by norm_num)
  have hδ_ft : StronglyMeasurable[ℱ t] (fun ω ↦ ‖δg ω‖ ^ 2) :=
    ((Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦
      (hexp_mem i).1.sub stronglyMeasurable_const).norm.pow 2)
  have hδ_mem : MemLp δg 2 P :=
    memLp_finsetSum Finset.univ fun i _ ↦ (hexp_mem i).2.sub (memLp_const _)
  have hδ_int : Integrable (fun ω ↦ ‖δg ω‖ ^ 2) P := hδ_mem.integrable_norm_pow (by norm_num)
  have hmono : P[fun ω ↦ ‖∑ i : Fin n, g (θ t i ω) (Zrv (t + 1) i ω)‖ ^ 2 | ℱ t] ≤ᵐ[P]
      P[fun ω ↦ 2 * ‖ξ ω‖ ^ 2 + 2 * ‖δg ω‖ ^ 2 | ℱ t] :=
    condExp_mono hnorm_g_int ((hξ_int.const_mul 2).add (hδ_int.const_mul 2)) (ae_of_all P hpw)
  have hadd : P[fun ω ↦ 2 * ‖ξ ω‖ ^ 2 + 2 * ‖δg ω‖ ^ 2 | ℱ t] =ᵐ[P]
      fun ω ↦ P[fun ω ↦ 2 * ‖ξ ω‖ ^ 2 | ℱ t] ω + P[fun ω ↦ 2 * ‖δg ω‖ ^ 2 | ℱ t] ω :=
    condExp_add (hξ_int.const_mul 2) (hδ_int.const_mul 2) (ℱ t)
  have hsmul1 : P[fun ω ↦ 2 * ‖ξ ω‖ ^ 2 | ℱ t] =ᵐ[P] fun ω ↦ 2 * P[fun ω ↦ ‖ξ ω‖ ^ 2 | ℱ t] ω :=
    condExp_smul (2 : ℝ) (fun ω ↦ ‖ξ ω‖ ^ 2) (ℱ t)
  have hsmul2 : P[fun ω ↦ 2 * ‖δg ω‖ ^ 2 | ℱ t] =ᵐ[P] fun ω ↦ 2 * ‖δg ω‖ ^ 2 := by
    have hsm : StronglyMeasurable[ℱ t] (fun ω ↦ 2 * ‖δg ω‖ ^ 2) := hδ_ft.const_mul 2
    exact EventuallyEq.of_eq (condExp_of_stronglyMeasurable (ℱ.le t) hsm (hδ_int.const_mul 2))
  have hnoise := (condExp_sum_noise_norm_sq_ae_le hgrad hsmooth hsens hmom htraj t).2
  have hscale :
      P[fun ω ↦ ((n : ℝ) ^ 2)⁻¹ * ‖∑ i : Fin n, g (θ t i ω) (Zrv (t + 1) i ω)‖ ^ 2 | ℱ t] =ᵐ[P]
        fun ω ↦ ((n : ℝ) ^ 2)⁻¹ * P[fun ω ↦ ‖∑ i : Fin n, g (θ t i ω) (Zrv (t + 1) i ω)‖ ^ 2 |
          ℱ t] ω :=
    condExp_smul ((n : ℝ) ^ 2)⁻¹ (fun ω ↦ ‖∑ i : Fin n, g (θ t i ω) (Zrv (t + 1) i ω)‖ ^ 2) (ℱ t)
  filter_upwards [hscale, hmono, hadd, hsmul1, hsmul2, hnoise] with ω hω_sc hω_m hω_a hω_s1
    hω_s2 hω_n
  rw [hω_sc]
  have hcond_le : P[fun ω ↦ ‖∑ i : Fin n, g (θ t i ω) (Zrv (t + 1) i ω)‖ ^ 2 | ℱ t] ω ≤
      2 * (∑ i : Fin n, σ ^ 2 * (1 + ‖θ t i ω - θps‖ ^ 2)) + 2 * ‖δg ω‖ ^ 2 := by
    rw [hω_a, hω_s1, hω_s2] at hω_m
    linarith only [hω_m, hω_n]
  have hδg_le := sum_expectedGrad_diff_norm_sq_le (θps := θps) hgrad hsmooth hsens measurable_edist
    (fun i ↦ θ t i ω)
  have hsum_θ := sum_norm_sub_eq_norm_consensusError_sq (fun i ↦ θ t i ω) θps
  have hnoise_sum : ∑ i : Fin n, σ ^ 2 * (1 + ‖θ t i ω - θps‖ ^ 2) =
      σ ^ 2 * (n : ℝ) + σ ^ 2 * ((n : ℝ) * ‖avgIterate (fun i ↦ θ t i ω) - θps‖ ^ 2 +
        ‖consensusError (fun i ↦ θ t i ω)‖ ^ 2) := by
    simp_rw [mul_add, mul_one, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, hsum_θ]
    ring
  have hcomb :
      2 * (∑ i : Fin n, σ ^ 2 * (1 + ‖θ t i ω - θps‖ ^ 2)) + 2 * ‖δg ω‖ ^ 2 ≤
        2 * σ ^ 2 * (n : ℝ) +
          2 * (σ ^ 2 + (n : ℝ) * L ^ 2 * (1 + maxSensitivity ε) ^ 2) *
            ((n : ℝ) * ‖avgIterate (fun i ↦ θ t i ω) - θps‖ ^ 2 +
              ‖consensusError (fun i ↦ θ t i ω)‖ ^ 2) := by
    rw [hnoise_sum]
    have hδ_eq : ‖δg ω‖ ^ 2 ≤ (n : ℝ) * (L ^ 2 * (1 + maxSensitivity ε) ^ 2 *
        ((n : ℝ) * ‖avgIterate (fun i ↦ θ t i ω) - θps‖ ^ 2 +
          ‖consensusError (fun i ↦ θ t i ω)‖ ^ 2)) := hδg_le
    linarith only [hδ_eq]
  have htot := hcond_le.trans hcomb
  have hmul := mul_le_mul_of_nonneg_left htot (inv_nonneg.mpr (sq_nonneg (n : ℝ)))
  have hrew : ((n : ℝ) ^ 2)⁻¹ * (2 * σ ^ 2 * (n : ℝ) +
        2 * (σ ^ 2 + (n : ℝ) * L ^ 2 * (1 + maxSensitivity ε) ^ 2) *
          ((n : ℝ) * ‖avgIterate (fun i ↦ θ t i ω) - θps‖ ^ 2 +
            ‖consensusError (fun i ↦ θ t i ω)‖ ^ 2)) =
      2 * σ ^ 2 / (n : ℝ) +
        (2 * (σ ^ 2 / (n : ℝ) + L ^ 2 * (1 + maxSensitivity ε) ^ 2)) *
          ‖avgIterate (fun i ↦ θ t i ω) - θps‖ ^ 2 +
        (2 * (σ ^ 2 / (n : ℝ) + L ^ 2 * (1 + maxSensitivity ε) ^ 2)) *
          ((n : ℝ)⁻¹ * ‖consensusError (fun i ↦ θ t i ω)‖ ^ 2) := by
    field_simp [hn_pos.ne']
    ring
  have hle_c2 : 2 * (σ ^ 2 / (n : ℝ) + L ^ 2 * (1 + maxSensitivity ε) ^ 2) ≤
      lyapC2 L σ n (maxSensitivity ε) := by
    rw [lyapC2_def]
    have hε_nn : 0 ≤ maxSensitivity ε := (maxSensitivity_pos fun i ↦ (hsens i).1).le
    have hL := hsmooth.1.le
    have hnn : 0 ≤ σ ^ 2 / (n : ℝ) + L ^ 2 * (1 + maxSensitivity ε) ^ 2 := by positivity
    linarith only [hnn]
  have h1 : 2 * (σ ^ 2 / (n : ℝ) + L ^ 2 * (1 + maxSensitivity ε) ^ 2) *
        ‖avgIterate (fun i ↦ θ t i ω) - θps‖ ^ 2 ≤
      lyapC2 L σ n (maxSensitivity ε) * ‖avgIterate (fun i ↦ θ t i ω) - θps‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hle_c2 (sq_nonneg _)
  have h2 : 2 * (σ ^ 2 / (n : ℝ) + L ^ 2 * (1 + maxSensitivity ε) ^ 2) *
        ((n : ℝ)⁻¹ * ‖consensusError (fun i ↦ θ t i ω)‖ ^ 2) ≤
      lyapC2 L σ n (maxSensitivity ε) * ((n : ℝ)⁻¹ * ‖consensusError (fun i ↦ θ t i ω)‖ ^ 2) :=
    mul_le_mul_of_nonneg_right hle_c2 (mul_nonneg (inv_nonneg.mpr hn_pos.le) (sq_nonneg _))
  have hmul' := hmul.trans_eq hrew
  linarith only [hmul', h1, h2]

/-- **Lemma 3 (`main.tex:528-535`, Eq. (22), conditional expectation form)**:
under `HasExpectedGradient`, `A1`, `A2`, `A3`, `A5`, `IsDsgdGdTrajectory`, the fixed-point
equation `avgExpectedGrad D g θps θps = 0`, sensitivity bound `ε_avg ≤ μ / ((1 + δ) L)`,
doubly stochastic mixing `W t`, and step-size bound `0 ≤ γ (t + 1) ≤ μ̃ / c₂`, the conditional
squared distance satisfies Eq. (22) (`main.tex:531`) with `repairedC1`:
`P[‖θ̄_{t+1} - θps‖^2 | ℱ t] ≤ᵐ[P] (1 - μ̃ γ_{t+1}) ‖θ̄_t - θps‖^2 +`
`(repairedC1 * γ_{t+1} + c₂ * γ_{t+1}^2) * (n⁻¹ ‖Θ_o^t‖^2) + (2 σ^2 / n) * γ_{t+1}^2`. -/
theorem descent_lemma [NeZero n] [StandardBorelSpace Ω] [MeasurableSpace Z]
    [PseudoMetricSpace Z] [SecondCountableTopology Z] [BorelSpace Z]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {W : ℕ → Matrix (Fin n) (Fin n) ℝ} {γ : ℕ → ℝ}
    {D : Fin n → EuclideanSpace ℝ (Fin d) → Measure Z}
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
    {θ : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d)}
    {Zrv : ℕ → Fin n → Ω → Z}
    {μ L σ δ : ℝ} {ε : Fin n → ℝ} {θps : EuclideanSpace ℝ (Fin d)}
    (hgrad : HasExpectedGradient D ℓ g)
    (hsc : IsExpectedStronglyConvex D ℓ μ)
    (hsmooth : IsJointlySmoothLoss L ℓ g)
    (hsens : IsAgentSensitive D ε)
    (hmom : HasLinearGrowthSecondMoment D g θps σ)
    (htraj : IsDsgdGdTrajectory P ℱ W γ D g θ Zrv)
    (hθps : avgExpectedGrad D g θps θps = 0)
    (hδ : 0 < δ)
    (hε_le : avgSensitivity ε ≤ μ / ((1 + δ) * L))
    {t : ℕ} (hW : W t ∈ doublyStochastic ℝ (Fin n))
    (hγ_nn : 0 ≤ γ (t + 1))
    (hγ_le : γ (t + 1) ≤
      effStrongConvexity μ L δ (avgSensitivity ε) / lyapC2 L σ n (maxSensitivity ε)) :
    P[fun ω ↦ ‖avgIterate (fun i ↦ θ (t + 1) i ω) - θps‖ ^ 2 | ℱ t] ≤ᵐ[P]
      fun ω ↦ (1 - effStrongConvexity μ L δ (avgSensitivity ε) * γ (t + 1)) *
          ‖avgIterate (fun i ↦ θ t i ω) - θps‖ ^ 2 +
        (repairedC1 L δ (avgSensitivity ε) (maxSensitivity ε) * γ (t + 1) +
          lyapC2 L σ n (maxSensitivity ε) * γ (t + 1) ^ 2) *
          ((n : ℝ)⁻¹ * ‖consensusError (fun i ↦ θ t i ω)‖ ^ 2) +
        (2 * σ ^ 2 / (n : ℝ)) * γ (t + 1) ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  let Δt : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ avgIterate (fun i ↦ θ t i ω) - θps
  let G : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ ∑ i : Fin n, g (θ t i ω) (Zrv (t + 1) i ω)
  have hΔt_ft : StronglyMeasurable[ℱ t] Δt := by
    dsimp only [Δt]
    simp_rw [avgIterate_def]
    have hsum : StronglyMeasurable[ℱ t] (fun ω ↦ ∑ i : Fin n, θ t i ω) :=
      Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦ htraj.1 t i
    exact (hsum.const_smul (n : ℝ)⁻¹).sub stronglyMeasurable_const
  have hΔt_mem : MemLp Δt 2 P := by
    dsimp only [Δt]
    simp_rw [avgIterate_def]
    have hsum : MemLp (fun ω ↦ ∑ i : Fin n, θ t i ω) 2 P :=
      memLp_finsetSum Finset.univ fun i _ ↦ htraj.2.1 t i
    exact (hsum.const_smul (n : ℝ)⁻¹).sub (memLp_const θps)
  have hg_mem : ∀ i : Fin n, MemLp (fun ω ↦ g (θ t i ω) (Zrv (t + 1) i ω)) 2 P := fun i ↦
    memLp_grad_dsgdGd hgrad hsmooth hsens hmom htraj t i
  have hG_mem : MemLp G 2 P :=
    memLp_finsetSum Finset.univ fun i _ ↦ hg_mem i
  have hΔt_sq_ft : StronglyMeasurable[ℱ t] (fun ω ↦ ‖Δt ω‖ ^ 2) := hΔt_ft.norm.pow 2
  have hΔt_sq_int : Integrable (fun ω ↦ ‖Δt ω‖ ^ 2) P := hΔt_mem.integrable_norm_pow (by norm_num)
  have hG_sq_int : Integrable (fun ω ↦ ((n : ℝ) ^ 2)⁻¹ * ‖G ω‖ ^ 2) P :=
    (hG_mem.integrable_norm_pow (by norm_num)).const_mul _
  have hinner_int : Integrable (fun ω ↦ (n : ℝ)⁻¹ * ⟪Δt ω, G ω⟫_ℝ) P :=
    (memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hΔt_mem hG_mem)).const_mul _
  have hexpand : ∀ ω, ‖avgIterate (fun i ↦ θ (t + 1) i ω) - θps‖ ^ 2 =
      ‖Δt ω‖ ^ 2 - (2 * γ (t + 1)) * ((n : ℝ)⁻¹ * ⟪Δt ω, G ω⟫_ℝ) +
        γ (t + 1) ^ 2 * (((n : ℝ) ^ 2)⁻¹ * ‖G ω‖ ^ 2) := fun ω ↦ by
    have hrec := avgIterate_dsgdGd htraj hW ω
    have hsub : avgIterate (fun i ↦ θ (t + 1) i ω) - θps =
        Δt ω - (γ (t + 1) / (n : ℝ)) • G ω := by
      dsimp [Δt, G]
      rw [hrec]
      abel
    rw [hsub, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (div_nonneg hγ_nn hn_pos.le),
      real_inner_smul_right, mul_pow, div_pow, div_eq_mul_inv]
    ring
  have hlin : P[fun ω ↦ ‖avgIterate (fun i ↦ θ (t + 1) i ω) - θps‖ ^ 2 | ℱ t] =ᵐ[P]
      fun ω ↦ ‖Δt ω‖ ^ 2 -
        (2 * γ (t + 1)) * P[fun ω ↦ (n : ℝ)⁻¹ * ⟪Δt ω, G ω⟫_ℝ | ℱ t] ω +
        γ (t + 1) ^ 2 * P[fun ω ↦ ((n : ℝ) ^ 2)⁻¹ * ‖G ω‖ ^ 2 | ℱ t] ω := by
    simp_rw [hexpand]
    have h1 :
        P[fun ω ↦ ‖Δt ω‖ ^ 2 - 2 * γ (t + 1) * ((n : ℝ)⁻¹ * ⟪Δt ω, G ω⟫_ℝ) +
            γ (t + 1) ^ 2 * (((n : ℝ) ^ 2)⁻¹ * ‖G ω‖ ^ 2) | ℱ t] =ᵐ[P]
          fun ω ↦ P[fun ω ↦ ‖Δt ω‖ ^ 2 - 2 * γ (t + 1) * ((n : ℝ)⁻¹ * ⟪Δt ω, G ω⟫_ℝ) | ℱ t] ω +
            P[fun ω ↦ γ (t + 1) ^ 2 * (((n : ℝ) ^ 2)⁻¹ * ‖G ω‖ ^ 2) | ℱ t] ω :=
      condExp_add (hΔt_sq_int.sub (hinner_int.const_mul (2 * γ (t + 1))))
        (hG_sq_int.const_mul (γ (t + 1) ^ 2)) (ℱ t)
    have h2 :
        P[fun ω ↦ ‖Δt ω‖ ^ 2 - 2 * γ (t + 1) * ((n : ℝ)⁻¹ * ⟪Δt ω, G ω⟫_ℝ) | ℱ t] =ᵐ[P]
          fun ω ↦ P[fun ω ↦ ‖Δt ω‖ ^ 2 | ℱ t] ω -
            P[fun ω ↦ 2 * γ (t + 1) * ((n : ℝ)⁻¹ * ⟪Δt ω, G ω⟫_ℝ) | ℱ t] ω :=
      condExp_sub hΔt_sq_int (hinner_int.const_mul (2 * γ (t + 1))) (ℱ t)
    have h3 : P[fun ω ↦ ‖Δt ω‖ ^ 2 | ℱ t] =ᵐ[P] fun ω ↦ ‖Δt ω‖ ^ 2 :=
      EventuallyEq.of_eq (condExp_of_stronglyMeasurable (ℱ.le t) hΔt_sq_ft hΔt_sq_int)
    have h4 : P[fun ω ↦ 2 * γ (t + 1) * ((n : ℝ)⁻¹ * ⟪Δt ω, G ω⟫_ℝ) | ℱ t] =ᵐ[P]
        fun ω ↦ 2 * γ (t + 1) * P[fun ω ↦ (n : ℝ)⁻¹ * ⟪Δt ω, G ω⟫_ℝ | ℱ t] ω :=
      condExp_smul (2 * γ (t + 1)) (fun ω ↦ (n : ℝ)⁻¹ * ⟪Δt ω, G ω⟫_ℝ) (ℱ t)
    have h5 : P[fun ω ↦ γ (t + 1) ^ 2 * (((n : ℝ) ^ 2)⁻¹ * ‖G ω‖ ^ 2) | ℱ t] =ᵐ[P]
        fun ω ↦ γ (t + 1) ^ 2 * P[fun ω ↦ ((n : ℝ) ^ 2)⁻¹ * ‖G ω‖ ^ 2 | ℱ t] ω :=
      condExp_smul (γ (t + 1) ^ 2) (fun ω ↦ ((n : ℝ) ^ 2)⁻¹ * ‖G ω‖ ^ 2) (ℱ t)
    filter_upwards [h1, h2, h3, h4, h5] with ω h1ω h2ω h3ω h4ω h5ω
    rw [h1ω, h2ω, h3ω, h4ω, h5ω]
  have hcond_inner : P[fun ω ↦ (n : ℝ)⁻¹ * ⟪Δt ω, G ω⟫_ℝ | ℱ t] =ᵐ[P]
      fun ω ↦ (n : ℝ)⁻¹ * ⟪Δt ω, ∑ i : Fin n, expectedGrad D g i (θ t i ω) (θ t i ω)⟫_ℝ := by
    have hsc_in : P[fun ω ↦ (n : ℝ)⁻¹ * ⟪Δt ω, G ω⟫_ℝ | ℱ t] =ᵐ[P]
        fun ω ↦ (n : ℝ)⁻¹ * P[fun ω ↦ ⟪Δt ω, G ω⟫_ℝ | ℱ t] ω :=
      condExp_smul (n : ℝ)⁻¹ (fun ω ↦ ⟪Δt ω, G ω⟫_ℝ) (ℱ t)
    have hbilin : P[fun ω ↦ ⟪Δt ω, G ω⟫_ℝ | ℱ t] =ᵐ[P] fun ω ↦ ⟪Δt ω, P[G | ℱ t] ω⟫_ℝ :=
      condExp_bilin_of_aestronglyMeasurable_left (innerSL ℝ)
        hΔt_ft.aestronglyMeasurable
        (memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hΔt_mem hG_mem))
        (hG_mem.integrable one_le_two)
    have hsum_ce : P[G | ℱ t] =ᵐ[P]
        ∑ i : Fin n, P[fun ω ↦ g (θ t i ω) (Zrv (t + 1) i ω) | ℱ t] := by
      have hG_eq : G = ∑ i : Fin n, fun ω ↦ g (θ t i ω) (Zrv (t + 1) i ω) := by
        ext ω k; simp [G]
      rw [hG_eq]
      exact condExp_finsetSum (fun i _ ↦ (hg_mem i).integrable one_le_two) (ℱ t)
    have heach : ∀ i : Fin n,
        P[fun ω ↦ g (θ t i ω) (Zrv (t + 1) i ω) | ℱ t] =ᵐ[P]
          fun ω ↦ expectedGrad D g i (θ t i ω) (θ t i ω) := fun i ↦
      condExp_grad_ae_eq hgrad hsmooth hsens hmom htraj t i
    have hall : ∀ᵐ ω ∂P, ∀ i : Fin n,
        P[fun ω ↦ g (θ t i ω) (Zrv (t + 1) i ω) | ℱ t] ω =
          expectedGrad D g i (θ t i ω) (θ t i ω) := ae_all_iff.mpr heach
    filter_upwards [hsc_in, hbilin, hsum_ce, hall] with ω hscω hbiω hsumω hallω
    rw [hscω, hbiω, hsumω, Finset.sum_apply]
    congr 2
    exact Finset.sum_congr rfl fun i _ ↦ hallω i
  have hcond_sq := condExp_sum_grad_norm_sq_ae_le hgrad hsmooth hsens hmom htraj hθps t
  have h2γ_nn : 0 ≤ 2 * γ (t + 1) := by linarith
  have hγsq_nn : 0 ≤ γ (t + 1) ^ 2 := sq_nonneg _
  have hquad_le :
      1 - 2 * effStrongConvexity μ L δ (avgSensitivity ε) * γ (t + 1) +
          lyapC2 L σ n (maxSensitivity ε) * γ (t + 1) ^ 2 ≤
        1 - effStrongConvexity μ L δ (avgSensitivity ε) * γ (t + 1) := by
    have hc2_pos : 0 < lyapC2 L σ n (maxSensitivity ε) :=
      lyapC2_pos hsmooth.1 (maxSensitivity_pos fun i ↦ (hsens i).1).le
    have hmul := (le_div_iff₀ hc2_pos).mp hγ_le
    nlinarith
  filter_upwards [hlin, hcond_inner, hcond_sq] with ω hω_lin hω_in hω_sq
  rw [hω_lin, hω_in]
  have hin_lb := inner_avgIterate_sub_expectedGrad_ge hgrad hsc hsmooth hsens measurable_edist
    hθps hδ (fun i ↦ θ t i ω)
  have h1 :
      ‖Δt ω‖ ^ 2 - (2 * γ (t + 1)) *
          ((n : ℝ)⁻¹ * ⟪Δt ω, ∑ i : Fin n, expectedGrad D g i (θ t i ω) (θ t i ω)⟫_ℝ) ≤
        ‖Δt ω‖ ^ 2 - (2 * γ (t + 1)) *
          (effStrongConvexity μ L δ (avgSensitivity ε) * ‖Δt ω‖ ^ 2 -
            (repairedC1 L δ (avgSensitivity ε) (maxSensitivity ε) / 2) *
              ((n : ℝ)⁻¹ * ‖consensusError (fun i ↦ θ t i ω)‖ ^ 2)) := by
    gcongr
  have h2 :
      γ (t + 1) ^ 2 * P[fun ω ↦ ((n : ℝ) ^ 2)⁻¹ * ‖G ω‖ ^ 2 | ℱ t] ω ≤
        γ (t + 1) ^ 2 * (2 * σ ^ 2 / (n : ℝ) +
          lyapC2 L σ n (maxSensitivity ε) * ‖Δt ω‖ ^ 2 +
          lyapC2 L σ n (maxSensitivity ε) *
            ((n : ℝ)⁻¹ * ‖consensusError (fun i ↦ θ t i ω)‖ ^ 2)) := by
    gcongr
  have hcomb :
      ‖Δt ω‖ ^ 2 - (2 * γ (t + 1)) *
          (effStrongConvexity μ L δ (avgSensitivity ε) * ‖Δt ω‖ ^ 2 -
            (repairedC1 L δ (avgSensitivity ε) (maxSensitivity ε) / 2) *
              ((n : ℝ)⁻¹ * ‖consensusError (fun i ↦ θ t i ω)‖ ^ 2)) +
        γ (t + 1) ^ 2 * (2 * σ ^ 2 / (n : ℝ) +
          lyapC2 L σ n (maxSensitivity ε) * ‖Δt ω‖ ^ 2 +
          lyapC2 L σ n (maxSensitivity ε) *
            ((n : ℝ)⁻¹ * ‖consensusError (fun i ↦ θ t i ω)‖ ^ 2)) =
        (1 - 2 * effStrongConvexity μ L δ (avgSensitivity ε) * γ (t + 1) +
            lyapC2 L σ n (maxSensitivity ε) * γ (t + 1) ^ 2) * ‖Δt ω‖ ^ 2 +
          (repairedC1 L δ (avgSensitivity ε) (maxSensitivity ε) * γ (t + 1) +
            lyapC2 L σ n (maxSensitivity ε) * γ (t + 1) ^ 2) *
            ((n : ℝ)⁻¹ * ‖consensusError (fun i ↦ θ t i ω)‖ ^ 2) +
          (2 * σ ^ 2 / (n : ℝ)) * γ (t + 1) ^ 2 := by
    ring
  have hfinal :
      (1 - 2 * effStrongConvexity μ L δ (avgSensitivity ε) * γ (t + 1) +
          lyapC2 L σ n (maxSensitivity ε) * γ (t + 1) ^ 2) * ‖Δt ω‖ ^ 2 ≤
        (1 - effStrongConvexity μ L δ (avgSensitivity ε) * γ (t + 1)) * ‖Δt ω‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hquad_le (sq_nonneg _)
  have hε_nn : 0 ≤ effStrongConvexity μ L δ (avgSensitivity ε) := by
    rw [effStrongConvexity_def]
    have hden : 0 < (1 + δ) * L := mul_pos (by linarith) hsmooth.1
    have := (le_div_iff₀ hden).mp hε_le
    linarith
  linarith

/-- Unconditional expectation version of `descent_lemma` (`Lemma 3`, `main.tex:528`). -/
theorem descent_lemma_expectation [NeZero n] [StandardBorelSpace Ω] [MeasurableSpace Z]
    [PseudoMetricSpace Z] [SecondCountableTopology Z] [BorelSpace Z]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {W : ℕ → Matrix (Fin n) (Fin n) ℝ} {γ : ℕ → ℝ}
    {D : Fin n → EuclideanSpace ℝ (Fin d) → Measure Z}
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
    {θ : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d)}
    {Zrv : ℕ → Fin n → Ω → Z}
    {μ L σ δ : ℝ} {ε : Fin n → ℝ} {θps : EuclideanSpace ℝ (Fin d)}
    (hgrad : HasExpectedGradient D ℓ g)
    (hsc : IsExpectedStronglyConvex D ℓ μ)
    (hsmooth : IsJointlySmoothLoss L ℓ g)
    (hsens : IsAgentSensitive D ε)
    (hmom : HasLinearGrowthSecondMoment D g θps σ)
    (htraj : IsDsgdGdTrajectory P ℱ W γ D g θ Zrv)
    (hθps : avgExpectedGrad D g θps θps = 0)
    (hδ : 0 < δ)
    (hε_le : avgSensitivity ε ≤ μ / ((1 + δ) * L))
    {t : ℕ} (hW : W t ∈ doublyStochastic ℝ (Fin n))
    (hγ_nn : 0 ≤ γ (t + 1))
    (hγ_le : γ (t + 1) ≤
      effStrongConvexity μ L δ (avgSensitivity ε) / lyapC2 L σ n (maxSensitivity ε)) :
    ∫ ω, ‖avgIterate (fun i ↦ θ (t + 1) i ω) - θps‖ ^ 2 ∂P ≤
      (1 - effStrongConvexity μ L δ (avgSensitivity ε) * γ (t + 1)) *
          ∫ ω, ‖avgIterate (fun i ↦ θ t i ω) - θps‖ ^ 2 ∂P +
        (repairedC1 L δ (avgSensitivity ε) (maxSensitivity ε) * γ (t + 1) +
          lyapC2 L σ n (maxSensitivity ε) * γ (t + 1) ^ 2) *
          ((n : ℝ)⁻¹ * ∫ ω, ‖consensusError (fun i ↦ θ t i ω)‖ ^ 2 ∂P) +
        (2 * σ ^ 2 / (n : ℝ)) * γ (t + 1) ^ 2 := by
  have hint_t1 := integrable_norm_avgIterate_sub_sq htraj θps (t + 1)
  have hint_t := integrable_norm_avgIterate_sub_sq htraj θps t
  have hint_cs := integrable_norm_consensusError_sq htraj t
  have hce := descent_lemma hgrad hsc hsmooth hsens hmom htraj hθps hδ hε_le hW hγ_nn hγ_le
  have hint_a : Integrable (fun ω ↦
      (1 - effStrongConvexity μ L δ (avgSensitivity ε) * γ (t + 1)) *
        ‖avgIterate (fun i ↦ θ t i ω) - θps‖ ^ 2) P := hint_t.const_mul _
  have hint_b : Integrable (fun ω ↦
      (repairedC1 L δ (avgSensitivity ε) (maxSensitivity ε) * γ (t + 1) +
        lyapC2 L σ n (maxSensitivity ε) * γ (t + 1) ^ 2) *
        ((n : ℝ)⁻¹ * ‖consensusError (fun i ↦ θ t i ω)‖ ^ 2)) P :=
    (hint_cs.const_mul _).const_mul _
  have hint_ab : Integrable (fun ω ↦
      (1 - effStrongConvexity μ L δ (avgSensitivity ε) * γ (t + 1)) *
          ‖avgIterate (fun i ↦ θ t i ω) - θps‖ ^ 2 +
        (repairedC1 L δ (avgSensitivity ε) (maxSensitivity ε) * γ (t + 1) +
          lyapC2 L σ n (maxSensitivity ε) * γ (t + 1) ^ 2) *
          ((n : ℝ)⁻¹ * ‖consensusError (fun i ↦ θ t i ω)‖ ^ 2)) P :=
    hint_a.add hint_b
  have hrhs_int : Integrable (fun ω ↦
      (1 - effStrongConvexity μ L δ (avgSensitivity ε) * γ (t + 1)) *
          ‖avgIterate (fun i ↦ θ t i ω) - θps‖ ^ 2 +
        (repairedC1 L δ (avgSensitivity ε) (maxSensitivity ε) * γ (t + 1) +
          lyapC2 L σ n (maxSensitivity ε) * γ (t + 1) ^ 2) *
          ((n : ℝ)⁻¹ * ‖consensusError (fun i ↦ θ t i ω)‖ ^ 2) +
        (2 * σ ^ 2 / (n : ℝ)) * γ (t + 1) ^ 2) P :=
    hint_ab.add (integrable_const _)
  have hint_mono := integral_mono_ae integrable_condExp hrhs_int hce
  rw [integral_condExp (ℱ.le t)] at hint_mono
  have hrhs_eq :
      ∫ ω, ((1 - effStrongConvexity μ L δ (avgSensitivity ε) * γ (t + 1)) *
            ‖avgIterate (fun i ↦ θ t i ω) - θps‖ ^ 2 +
          (repairedC1 L δ (avgSensitivity ε) (maxSensitivity ε) * γ (t + 1) +
            lyapC2 L σ n (maxSensitivity ε) * γ (t + 1) ^ 2) *
            ((n : ℝ)⁻¹ * ‖consensusError (fun i ↦ θ t i ω)‖ ^ 2) +
          (2 * σ ^ 2 / (n : ℝ)) * γ (t + 1) ^ 2) ∂P =
        (1 - effStrongConvexity μ L δ (avgSensitivity ε) * γ (t + 1)) *
            ∫ ω, ‖avgIterate (fun i ↦ θ t i ω) - θps‖ ^ 2 ∂P +
          (repairedC1 L δ (avgSensitivity ε) (maxSensitivity ε) * γ (t + 1) +
            lyapC2 L σ n (maxSensitivity ε) * γ (t + 1) ^ 2) *
            ((n : ℝ)⁻¹ * ∫ ω, ‖consensusError (fun i ↦ θ t i ω)‖ ^ 2 ∂P) +
          (2 * σ ^ 2 / (n : ℝ)) * γ (t + 1) ^ 2 := by
    rw [integral_add hint_ab (integrable_const _), integral_add hint_a hint_b,
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const, probReal_univ, one_smul]
  exact hint_mono.trans_eq hrhs_eq

end Descent

end Papers.arxiv_2209_03811
