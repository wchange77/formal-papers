module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Congliang Chen, Li Shen, Haozhi Huang, Wei
   Liu, "Quantized Adam with Error Feedback", arXiv:2004.14180 (v2),
   https://arxiv.org/abs/2004.14180. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2004_14180.MultiWorkerBase

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Field.Basic

/-!
# Multi-Worker Parameter-Server Convergence (Theorem 3.3 and Corollary 3.3.1)

Nonconvex stationarity rate and sample complexity of distributed Quantized Adam with additive
weight quantization, contractive gradient quantization, and error feedback in the `N`-worker
parameter-server model ("Quantized Adam with Error Feedback", `arXiv:2004.14180v2`,
Algorithms 2–3).

## Main declarations

- `Papers.arxiv_2004_14180.multiWorker_convergence`: **Theorem 3.3**
  (`sample-acmsmall.tex:485-497, 1234-1265`), proved with the compiled main-text `constC10`
  factor `4`.
- `Papers.arxiv_2004_14180.multiWorker_constLR_convergence` and
  `multiWorker_sample_complexity`: **Corollary 3.3.1**
  (`sample-acmsmall.tex:501-517, 1268-1286`).

## Source correspondence

- `sample-acmsmall.tex` (arXiv:2004.14180v2) Section 3.2 (`L434-523`), Theorem 3.3 (`L485-497`),
  Corollary 3.3.1 (`L501-517`), and Section 4.3 (`L1234-1286`).

## Formalization notes

- Theorem 3.3 (`sample-acmsmall.tex:496`) states `C_{10}` with numerator factor `4`, whereas its
  proof (`L1261`) derives a looser `8`; `multiWorker_convergence` proves the sharper compiled
  main-text bound `constC10` with factor `4` (`constC10Prime` in Corollary 3.3.1 at `L516, L1283`
  also has factor `4`).
- Theorem 3.3 (`sample-acmsmall.tex:488`) mentions an iterate bound `‖x_t‖ ≤ D` and Section 3.2
  (`L479`) mentions workers operating independently; under additive weight quantization neither
  hypothesis appears in the constants (`C_8`, `C_9`, `C_{10}`, `C_8'`, `C_{10}'`) or the proof
  (`L1136-1286`), so `multiWorker_convergence`, `multiWorker_constLR_convergence`, and
  `multiWorker_sample_complexity` omit both unused hypotheses.
-/

public section

noncomputable section

namespace Papers.arxiv_2004_14180

open MeasureTheory InnerProductSpace

/-! ### Schedule Reduction and Server-Centered Sharp Bound for Theorem 3.3 -/

private theorem multiWorker_grad_sq_le_of_sum_M_le {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m0) {d N : ℕ} [NeZero d]
    (hN : 0 < N) {cfg : AdamSchedule} (s : StepSchedule cfg)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {L fStar : ℝ}
    (hf : TauCeti.HasLipschitzGrad L f (gradient f)) (hf_low : ∀ x, fStar ≤ f x)
    {Q_x : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {δx : ℝ}
    (hQx : IsAdditiveQuantizer Q_x δx) (hQx_m : Measurable Q_x)
    {Q_g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {δg : ℝ}
    (hQg : IsContractiveQuantizer Q_g δg) (hQg_m : Measurable Q_g)
    {G B_M : ℝ} (hG : 0 ≤ G) (xInit : EuclideanSpace ℝ (Fin d))
    (g : Fin N → ℕ → Ω → EuclideanSpace ℝ (Fin d))
    {T : ℕ} (hT : 1 ≤ T) (hαT : cfg.α / Real.sqrt T ≤ s.alphaSeq T)
    (hg_meas : ∀ i, ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ t] (g i t))
    (hg_bdd : ∀ i, ∀ t ∈ Finset.Icc 1 T, ∀ᵐ ω ∂μ, ‖g i t ω‖ ≤ G)
    (hM_bd : ∑ t ∈ Finset.Icc 1 T, multiWorkerM μ s f L Q_x δx Q_g δg xInit g t ≤
      B_M - ((1 - cfg.β) / (2 * N)) *
        ∑ i : Fin N, ∑ t ∈ Finset.Icc 1 T,
          ∫ ω, weightedSqNorm (condEtaHat μ ℱ s (g i) t ω)
            (gradient f (multiBroadcastWeight s Q_x Q_g xInit (g · · ω) t)) ∂μ) :
    ∫ p, ‖gradient f (multiBroadcastWeight s Q_x Q_g xInit (g · · p.1) p.2)‖ ^ 2
        ∂(μ.prod (uniformIccMeasure T)) ≤
      2 * Real.sqrt (G ^ 2 + cfg.ε * d) / ((1 - cfg.β) * cfg.α * Real.sqrt T) *
        (f xInit - fStar + B_M) := by
  obtain ⟨hint_v, hv_le⟩ := mwExpectedMultiVirtualIterateLe ℱ s xInit g hN hf hQx hQx_m
    hQg hQg_m hG hg_meas hg_bdd
  have hf_low_int : fStar ≤ ∫ ω, f (multiVirtualIterate s Q_g xInit (g · · ω) (T + 1)) ∂μ := by
    calc fStar = ∫ _ω, fStar ∂μ := by simp
      _ ≤ _ := integral_mono (integrable_const fStar) hint_v fun _ ↦ hf_low _
  have hft := multiWorker_avg_expected_norm_sq_le ℱ s xInit g hN hf hQx hQx_m hQg hQg_m hT hαT
    hg_meas hg_bdd
  set Sη := ∑ i : Fin N, ∑ t ∈ Finset.Icc 1 T,
    ∫ ω, weightedSqNorm (condEtaHat μ ℱ s (g i) t ω)
      (gradient f (multiBroadcastWeight s Q_x Q_g xInit (g · · ω) t)) ∂μ
  have hSη_le : ((1 - cfg.β) / (2 * N)) * Sη ≤ f xInit - fStar + B_M := by
    linarith [hf_low_int, hv_le, hM_bd]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsqT_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hT)
  have h1mβ_pos : 0 < 1 - cfg.β := sub_pos.mpr cfg.β_lt_one
  have hscale_nn : 0 ≤ 2 * Real.sqrt (G ^ 2 + cfg.ε * d) / ((1 - cfg.β) * cfg.α * Real.sqrt T) :=
    div_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _))
      (mul_pos (mul_pos h1mβ_pos cfg.α_pos) hsqT_pos).le
  have hrew : Real.sqrt (G ^ 2 + cfg.ε * d) / (cfg.α * Real.sqrt T * N) * Sη =
      (2 * Real.sqrt (G ^ 2 + cfg.ε * d) / ((1 - cfg.β) * cfg.α * Real.sqrt T)) *
        (((1 - cfg.β) / (2 * N)) * Sη) := by
    field_simp [cfg.α_pos.ne', hsqT_pos.ne', hNpos.ne', h1mβ_pos.ne']
  exact hft.trans (hrew ▸ mul_le_mul_of_nonneg_left hSη_le hscale_nn)

/-- Server-centered auxiliary sequence `M̃_t` for the sharper factor-`4` proof of Theorem 3.3
(`sample-acmsmall.tex:496`). -/
private def multiServerM {Ω : Type*} {m0 : MeasurableSpace Ω} (μ : Measure Ω)
    {d N : ℕ} {cfg : AdamSchedule} (s : StepSchedule cfg)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ)
    (Q_g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (δg : ℝ)
    (xInit : EuclideanSpace ℝ (Fin d))
    (g : Fin N → ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) : ℝ :=
  if t = 0 then 0
  else
    ∫ ω, ((N : ℝ)⁻¹ *
        (∑ i : Fin N,
          ⟪gradient f (multiServerIterate s Q_g xInit (g · · ω) t),
            adamDelta s (g i · ω) t⟫_ℝ) +
      ((N : ℝ) ^ 2)⁻¹ * L * (2 - δg) *
        (∑ i : Fin N, ∑ j : Fin N,
          ‖adamDelta s (g i · ω) t‖ * ‖adamDelta s (g j · ω) t‖) +
      ((N : ℝ) ^ 2)⁻¹ * L * (2 - δg) *
        (∑ i : Fin N, ∑ j : Fin N,
          ‖adamDelta s (g i · ω) t‖ * ‖singleAdamError s Q_g (g j · ω) t‖)) ∂μ

private theorem multiWorker_convergence_sharp_step {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m0) {d N : ℕ} [NeZero d]
    (hN : 0 < N) {cfg : AdamSchedule} (s : StepSchedule cfg)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {L fStar : ℝ}
    (hf : TauCeti.HasLipschitzGrad L f (gradient f)) (hf_low : ∀ x, fStar ≤ f x)
    {Q_x : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {δx : ℝ}
    (hQx : IsAdditiveQuantizer Q_x δx) (hQx_m : Measurable Q_x)
    {Q_g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {δg : ℝ}
    (hQg : IsContractiveQuantizer Q_g δg) (hQg_m : Measurable Q_g)
    {G : ℝ} (hG : 0 ≤ G)
    (xInit : EuclideanSpace ℝ (Fin d)) (g : Fin N → ℕ → Ω → EuclideanSpace ℝ (Fin d))
    {T : ℕ} (hT : 1 ≤ T) (hαT : cfg.α / Real.sqrt T ≤ s.alphaSeq T)
    (hg_meas : ∀ i, ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ t] (g i t))
    (hg_bdd : ∀ i, ∀ t ∈ Finset.Icc 1 T, ∀ᵐ ω ∂μ, ‖g i t ω‖ ≤ G)
    (hg_unbiased : ∀ i, ∀ t ∈ Finset.Icc 1 T,
      μ[g i t | ℱ (t - 1)] =ᵐ[μ] fun ω ↦
        gradient f (multiBroadcastWeight s Q_x Q_g xInit (g · · ω) t)) :
    ∫ p, ‖gradient f (multiBroadcastWeight s Q_x Q_g xInit (g · · p.1) p.2)‖ ^ 2
        ∂(μ.prod (uniformIccMeasure T)) ≤
      2 * Real.sqrt (G ^ 2 + cfg.ε * d) / ((1 - cfg.β) * cfg.α * Real.sqrt T) *
        (f xInit - fStar +
          1 / (Real.sqrt cfg.constC1 * (1 - Real.sqrt cfg.gamma)) *
            ((L * (2 - δg) * G ^ 2 / (cfg.ε * δg)) * (∑ t ∈ Finset.Icc 1 T, (s.alphaSeq t) ^ 2) +
              constC2 cfg d G * (∑ t ∈ Finset.Icc 1 T, (1 - s.thetaSeq t)) +
              ((δx * L) ^ 2 / (2 * Real.sqrt cfg.ε)) *
                ∑ t ∈ Finset.Icc 1 T, s.alphaSeq t)) := by
  have hδg1 : δg ≤ 1 := mwContractiveLeOne hQg
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let E : ℝ := δx * L
  have hE0 : 0 ≤ E := mul_nonneg hQx.nonneg hf.nonneg
  have hsm_srv : ∀ {t : ℕ}, t ≤ T + 1 → StronglyMeasurable[ℱ (t - 1)]
      (fun ω ↦ gradient f (multiServerIterate s Q_g xInit (g · · ω) t)) :=
    fun ht ↦ hf.continuous_grad.comp_stronglyMeasurable
      (stronglyMeasurable_multiServerIterate ℱ s hQg_m xInit g hg_meas ht)
  have hbd_srv : ∀ {t : ℕ}, t ≤ T + 1 → ∃ B : ℝ, 0 ≤ B ∧ ∀ᵐ ω ∂μ,
      ‖gradient f (multiServerIterate s Q_g xInit (g · · ω) t)‖ ≤ B := by
    intro t ht
    obtain ⟨Bx, hBx0, hxB⟩ := ae_bdd_multiServerIterate s hQg xInit g hG hg_bdd t ht
    have hL0 : 0 ≤ L := hf.nonneg
    refine ⟨‖gradient f 0‖ + L * Bx, by positivity, ?_⟩
    filter_upwards [hxB] with ω hω
    exact (norm_gradient_le hf _).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hω hL0))
  have hparts : ∀ {t : ℕ} (ht : t ∈ Finset.Icc 1 T),
      Integrable (fun ω ↦ (N : ℝ)⁻¹ * ∑ i : Fin N,
          ⟪gradient f (multiServerIterate s Q_g xInit (g · · ω) t),
            adamDelta s (g i · ω) t⟫_ℝ) μ ∧
        Integrable (fun ω ↦ ((N : ℝ) ^ 2)⁻¹ * L * (2 - δg) *
          ∑ i : Fin N, ∑ j : Fin N, ‖adamDelta s (g i · ω) t‖ * ‖adamDelta s (g j · ω) t‖) μ ∧
        Integrable (fun ω ↦ ((N : ℝ) ^ 2)⁻¹ * L * (2 - δg) *
          ∑ i : Fin N, ∑ j : Fin N,
            ‖adamDelta s (g i · ω) t‖ * ‖singleAdamError s Q_g (g j · ω) t‖) μ := by
    intro t ht
    have htT : t ≤ T := (Finset.mem_Icc.mp ht).2
    have hu_sm := (hsm_srv (by omega : t ≤ T + 1)).mono (ℱ.le (t - 1))
    obtain ⟨_, _, hu_bd⟩ := hbd_srv (t := t) (by omega)
    have hΔ_sm : ∀ i : Fin N, StronglyMeasurable (fun ω ↦ adamDelta s (g i · ω) t) :=
      fun i ↦ (stronglyMeasurable_adamDelta ℱ s (g i) (hg_meas i) htT).mono (ℱ.le t)
    refine ⟨(integrable_finsetSum Finset.univ fun i _ ↦
        mwIntegrableInnerOfBdd hu_sm (hΔ_sm i) hu_bd
          (mwAeBddDelta s g hG hg_bdd i ht)).const_mul _,
      (integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
        mwIntegrableNormMulOfBdd (hΔ_sm i) (hΔ_sm j)
          (mwAeBddDelta s g hG hg_bdd i ht) (mwAeBddDelta s g hG hg_bdd j ht)).const_mul _,
      (integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ by
        simpa only [mul_comm] using mwIntegrableErrMulDelta ℱ s g hQg hQg_m hG hg_meas hg_bdd
          j i ht).const_mul _⟩
  let Q1 : ℕ → ℝ := fun t ↦ ∫ ω, ((N : ℝ) ^ 2)⁻¹ * L * (2 - δg) *
    ∑ i : Fin N, ∑ j : Fin N, ‖adamDelta s (g i · ω) t‖ * ‖adamDelta s (g j · ω) t‖ ∂μ
  let Q2 : ℕ → ℝ := fun t ↦ ∫ ω, ((N : ℝ) ^ 2)⁻¹ * L * (2 - δg) *
    ∑ i : Fin N, ∑ j : Fin N,
      ‖adamDelta s (g i · ω) t‖ * ‖singleAdamError s Q_g (g j · ω) t‖ ∂μ
  let N_seq : ℕ → ℝ := fun t ↦
    Q1 t + Q2 t + constC2 cfg d G * (1 - s.thetaSeq t) +
      (E ^ 2 / (2 * Real.sqrt cfg.ε)) * s.alphaSeq t
  let R_seq : ℕ → ℝ := fun t ↦ ((1 - cfg.β) / (2 * N)) * ∑ i : Fin N,
    ∫ ω, weightedSqNorm (condEtaHat μ ℱ s (g i) t ω)
      (gradient f (multiBroadcastWeight s Q_x Q_g xInit (g · · ω) t)) ∂μ
  have hM0 : multiServerM μ s f L Q_g δg xInit g 0 = 0 := by simp [multiServerM]
  have hM_ge : ∀ {t : ℕ}, 1 ≤ t → multiServerM μ s f L Q_g δg xInit g t =
      ∫ ω, ((N : ℝ)⁻¹ * (∑ i : Fin N,
          ⟪gradient f (multiServerIterate s Q_g xInit (g · · ω) t),
            adamDelta s (g i · ω) t⟫_ℝ) +
        ((N : ℝ) ^ 2)⁻¹ * L * (2 - δg) *
          (∑ i : Fin N, ∑ j : Fin N, ‖adamDelta s (g i · ω) t‖ * ‖adamDelta s (g j · ω) t‖) +
        ((N : ℝ) ^ 2)⁻¹ * L * (2 - δg) *
          (∑ i : Fin N, ∑ j : Fin N,
            ‖adamDelta s (g i · ω) t‖ * ‖singleAdamError s Q_g (g j · ω) t‖)) ∂μ := by
    intro t ht
    have hne : t ≠ 0 := by omega
    simp only [multiServerM, hne, ↓reduceIte]
  have hrec : ∀ t ∈ Finset.Icc 1 T,
      multiServerM μ s f L Q_g δg xInit g t ≤
        stepRatio s t * multiServerM μ s f L Q_g δg xInit g (t - 1) + N_seq t - R_seq t := by
    intro t ht
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have htT : t ≤ T := (Finset.mem_Icc.mp ht).2
    let u : Ω → EuclideanSpace ℝ (Fin d) :=
      fun ω ↦ gradient f (multiServerIterate s Q_g xInit (g · · ω) t)
    let z0 : Ω → EuclideanSpace ℝ (Fin d) :=
      fun ω ↦ gradient f (multiBroadcastWeight s Q_x Q_g xInit (g · · ω) t)
    have hu_sm := hsm_srv (by omega : t ≤ T + 1)
    have hz0_sm := mwSmGradBw ℱ s xInit g hf hQx_m hQg_m hg_meas ht
    have hz0_bd : ∀ᵐ ω ∂μ, ‖z0 ω‖ ≤ G := by
      have hce : ∀ᵐ ω ∂μ, ‖(μ[g ⟨0, hN⟩ t | ℱ (t - 1)]) ω‖ ≤ G :=
        ae_bdd_norm_condExp_of_ae_bdd_norm (m := ℱ (t - 1)) (hg_bdd ⟨0, hN⟩ t ht)
      filter_upwards [hg_unbiased ⟨0, hN⟩ t ht, hce] with ω h1 h2
      exact (congrArg norm h1.symm).trans_le h2
    have hudiff_bd : ∀ᵐ ω ∂μ, ‖u ω - z0 ω‖ ≤ E := by
      refine Filter.Eventually.of_forall fun ω ↦ ?_
      dsimp only [u, z0, E]
      rw [multiBroadcastWeight_of_ge_one s Q_x Q_g xInit (g · · ω) ht1]
      calc ‖gradient f (multiServerIterate s Q_g xInit (g · · ω) t) -
              gradient f (Q_x (multiServerIterate s Q_g xInit (g · · ω) t))‖
          ≤ L * ‖multiServerIterate s Q_g xInit (g · · ω) t -
              Q_x (multiServerIterate s Q_g xInit (g · · ω) t)‖ := hf.lipschitz _ _
        _ ≤ L * δx := mul_le_mul_of_nonneg_left (hQx.norm_sub_le _) hf.nonneg
        _ = δx * L := mul_comm _ _
    have hu_bd : ∀ᵐ ω ∂μ, ‖u ω‖ ≤ G + E := by
      filter_upwards [hudiff_bd, hz0_bd] with ω hdiff hz
      calc ‖u ω‖ = ‖(u ω - z0 ω) + z0 ω‖ := by simp
        _ ≤ ‖u ω - z0 ω‖ + ‖z0 ω‖ := norm_add_le _ _
        _ ≤ E + G := add_le_add hdiff hz
        _ = G + E := add_comm _ _
    obtain ⟨hM1, hM2, hM3⟩ := hparts ht
    have hM_split : multiServerM μ s f L Q_g δg xInit g t =
        (∫ ω, (N : ℝ)⁻¹ * ∑ i : Fin N, ⟪u ω, adamDelta s (g i · ω) t⟫_ℝ ∂μ) + Q1 t + Q2 t := by
      rw [hM_ge ht1]
      have h12 : Integrable (fun ω ↦ ((N : ℝ)⁻¹ * ∑ i : Fin N, ⟪u ω, adamDelta s (g i · ω) t⟫_ℝ) +
          ((N : ℝ) ^ 2)⁻¹ * L * (2 - δg) *
            ∑ i : Fin N, ∑ j : Fin N, ‖adamDelta s (g i · ω) t‖ * ‖adamDelta s (g j · ω) t‖)
          μ := hM1.add hM2
      rw [integral_add h12 hM3, integral_add hM1 hM2]
    have hint_I : ∀ i : Fin N, Integrable (fun ω ↦ ⟪u ω, adamDelta s (g i · ω) t⟫_ℝ) μ :=
      fun i ↦ mwIntegrableInnerOfBdd (hu_sm.mono (ℱ.le (t - 1)))
        ((stronglyMeasurable_adamDelta ℱ s (g i) (hg_meas i) htT).mono (ℱ.le t)) hu_bd
        (mwAeBddDelta s g hG hg_bdd i ht)
    have hint_P : ∀ i : Fin N, Integrable (fun ω ↦ ⟪u ω, adamDelta s (g i · ω) (t - 1)⟫_ℝ) μ := by
      intro i; rcases eq_or_lt_of_le ht1 with rfl | hgt
      · simp
      · exact mwIntegrableInnerOfBdd (hu_sm.mono (ℱ.le (t - 1)))
          ((stronglyMeasurable_adamDelta ℱ s (g i) (hg_meas i) (t := t - 1) (by omega)).mono
            (ℱ.le (t - 1)))
          hu_bd (mwAeBddDelta s g hG hg_bdd i (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
    have hI_dec : ∫ ω, (N : ℝ)⁻¹ * ∑ i : Fin N, ⟪u ω, adamDelta s (g i · ω) t⟫_ℝ ∂μ =
        stepRatio s t * ((N : ℝ)⁻¹ * ∑ i : Fin N,
            ∫ ω, ⟪u ω, adamDelta s (g i · ω) (t - 1)⟫_ℝ ∂μ) +
          (N : ℝ)⁻¹ * ∑ i : Fin N, ∫ ω, ⟪u ω, adamDelta s (g i · ω) t -
            stepRatio s t • adamDelta s (g i · ω) (t - 1)⟫_ℝ ∂μ := by
      rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hint_I i]
      have hterm : ∀ i : Fin N, ∫ ω, ⟪u ω, adamDelta s (g i · ω) t⟫_ℝ ∂μ =
          stepRatio s t * (∫ ω, ⟪u ω, adamDelta s (g i · ω) (t - 1)⟫_ℝ ∂μ) +
            ∫ ω, ⟪u ω, adamDelta s (g i · ω) t -
              stepRatio s t • adamDelta s (g i · ω) (t - 1)⟫_ℝ ∂μ := by
        intro i
        have hd : Integrable (fun ω ↦ ⟪u ω, adamDelta s (g i · ω) t -
            stepRatio s t • adamDelta s (g i · ω) (t - 1)⟫_ℝ) μ := by
          have heq : (fun ω ↦ ⟪u ω, adamDelta s (g i · ω) t -
              stepRatio s t • adamDelta s (g i · ω) (t - 1)⟫_ℝ) =
              fun ω ↦ ⟪u ω, adamDelta s (g i · ω) t⟫_ℝ -
                stepRatio s t * ⟪u ω, adamDelta s (g i · ω) (t - 1)⟫_ℝ := by
            ext ω; rw [inner_sub_right, real_inner_smul_right]
          exact heq ▸ (hint_I i).sub ((hint_P i).const_mul _)
        have hsp : (fun ω ↦ ⟪u ω, adamDelta s (g i · ω) t⟫_ℝ) = fun ω ↦
            stepRatio s t * ⟪u ω, adamDelta s (g i · ω) (t - 1)⟫_ℝ +
              ⟪u ω, adamDelta s (g i · ω) t -
                stepRatio s t • adamDelta s (g i · ω) (t - 1)⟫_ℝ := by
          ext ω; rw [inner_sub_right, real_inner_smul_right]; ring
        rw [hsp, integral_add ((hint_P i).const_mul _) hd, integral_const_mul]
      simp_rw [hterm]; rw [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
    have hdiff_i : ∀ i : Fin N, ∫ ω, ⟪u ω, adamDelta s (g i · ω) t -
          stepRatio s t • adamDelta s (g i · ω) (t - 1)⟫_ℝ ∂μ ≤
        constC2 cfg d G * (1 - s.thetaSeq t) + (E ^ 2 / (2 * Real.sqrt cfg.ε)) * s.alphaSeq t -
          ((1 - cfg.β) / 2) * ∫ ω, weightedSqNorm (condEtaHat μ ℱ s (g i) t ω) (z0 ω) ∂μ := by
      intro i
      have hpert := expected_inner_adamDelta_diff_of_bdd_le ℱ s (g i) (hg_meas i) hG (hg_bdd i)
        ht hu_sm (add_nonneg hG hE0) hu_bd (hg_unbiased i t ht)
      have hη_sm : ∀ k : Fin d, StronglyMeasurable (fun ω ↦ condEtaHat μ ℱ s (g i) t ω k) :=
        fun k ↦ (stronglyMeasurable_condEtaHat μ ℱ s (g i) (hg_meas i) htT k).mono (ℱ.le (t - 1))
      have hz0_sm0 : StronglyMeasurable z0 := hz0_sm.mono (ℱ.le (t - 1))
      have hu_sm0 : StronglyMeasurable u := hu_sm.mono (ℱ.le (t - 1))
      have hw_z0 : Integrable (fun ω ↦ weightedSqNorm (condEtaHat μ ℱ s (g i) t ω) (z0 ω)) μ :=
        integrable_weightedSqNorm_condEtaHat ℱ s (g i) (hg_meas i) ht hz0_sm hz0_bd
      have hw_u : Integrable (fun ω ↦ weightedSqNorm (condEtaHat μ ℱ s (g i) t ω) (u ω)) μ :=
        integrable_weightedSqNorm_condEtaHat ℱ s (g i) (hg_meas i) ht hu_sm hu_bd
      have hcross_k : ∀ k : Fin d,
          Integrable (fun ω ↦ condEtaHat μ ℱ s (g i) t ω k * u ω k * z0 ω k) μ := by
        intro k
        have hproj : Continuous (EuclideanSpace.proj (𝕜 := ℝ) k) :=
          (EuclideanSpace.proj (𝕜 := ℝ) k).continuous
        have hsm := ((hη_sm k).mul (hproj.comp_stronglyMeasurable hu_sm0)).mul
          (hproj.comp_stronglyMeasurable hz0_sm0)
        refine Integrable.of_bound hsm.aestronglyMeasurable
          ((s.alphaSeq t / Real.sqrt cfg.ε) * (G + E) * G) ?_
        filter_upwards [hu_bd, hz0_bd] with ω huω hzω
        rw [Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_nonneg (condEtaHat_nonneg μ ℱ s (g i) ht1 ω k)]
        have h1 : |u ω k| ≤ G + E := by
          have : |u ω k| ≤ ‖u ω‖ := by
            simpa [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt
              ((Finset.single_le_sum (f := fun j ↦ (u ω j) ^ 2) (fun _ _ ↦ sq_nonneg _)
                (Finset.mem_univ k)).trans (EuclideanSpace.real_norm_sq_eq (u ω)).symm.le)
          exact this.trans huω
        have h2 : |z0 ω k| ≤ G := by
          have : |z0 ω k| ≤ ‖z0 ω‖ := by
            simpa [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt
              ((Finset.single_le_sum (f := fun j ↦ (z0 ω j) ^ 2) (fun _ _ ↦ sq_nonneg _)
                (Finset.mem_univ k)).trans (EuclideanSpace.real_norm_sq_eq (z0 ω)).symm.le)
          exact this.trans hzω
        have hα0 : 0 ≤ s.alphaSeq t / Real.sqrt cfg.ε :=
          div_nonneg (s.alphaSeq_pos t ht1).le (Real.sqrt_nonneg _)
        exact mul_le_mul (mul_le_mul (condEtaHat_le μ ℱ s (g i) ht1 ω k) h1 (abs_nonneg _) hα0)
          h2 (abs_nonneg _) (mul_nonneg hα0 (add_nonneg hG hE0))
      have hcomb_int : Integrable (fun ω ↦
          -(1 - s.betaSeq t) * ∑ k : Fin d, condEtaHat μ ℱ s (g i) t ω k * u ω k * z0 ω k +
            ((1 - s.betaSeq t) / 2) * weightedSqNorm (condEtaHat μ ℱ s (g i) t ω) (u ω)) μ :=
        ((integrable_finsetSum Finset.univ fun k _ ↦ hcross_k k).const_mul _).add
          (hw_u.const_mul _)
      have hcomb_eq : -(1 - s.betaSeq t) *
            (∑ k : Fin d, ∫ ω, condEtaHat μ ℱ s (g i) t ω k * u ω k * z0 ω k ∂μ) +
          ((1 - s.betaSeq t) / 2) * ∫ ω, weightedSqNorm (condEtaHat μ ℱ s (g i) t ω) (u ω) ∂μ =
          ∫ ω, (-(1 - s.betaSeq t) * ∑ k : Fin d, condEtaHat μ ℱ s (g i) t ω k * u ω k * z0 ω k +
            ((1 - s.betaSeq t) / 2) * weightedSqNorm (condEtaHat μ ℱ s (g i) t ω) (u ω)) ∂μ := by
        rw [integral_add ((integrable_finsetSum Finset.univ fun k _ ↦ hcross_k k).const_mul _)
          (hw_u.const_mul _), integral_const_mul, integral_const_mul,
          integral_finsetSum Finset.univ fun k _ ↦ hcross_k k]
      have hpt_alg : (fun ω ↦ -(1 - s.betaSeq t) *
            ∑ k : Fin d, condEtaHat μ ℱ s (g i) t ω k * u ω k * z0 ω k +
          ((1 - s.betaSeq t) / 2) * weightedSqNorm (condEtaHat μ ℱ s (g i) t ω) (u ω)) ≤ᵐ[μ]
          fun ω ↦ (E ^ 2 / (2 * Real.sqrt cfg.ε)) * s.alphaSeq t -
            ((1 - cfg.β) / 2) * weightedSqNorm (condEtaHat μ ℱ s (g i) t ω) (z0 ω) := by
        filter_upwards [hudiff_bd] with ω hdiff
        have h1mb_nn : 0 ≤ 1 - s.betaSeq t := (s.one_sub_betaSeq_pos ht1).le
        have h1mb_ge : 1 - cfg.β ≤ 1 - s.betaSeq t := s.one_sub_betaSeq_ge ht1
        have h1mb_le1 : 1 - s.betaSeq t ≤ 1 := sub_le_self 1 (s.betaSeq_nonneg t ht1)
        have hterm_k : ∀ k : Fin d,
            -(1 - s.betaSeq t) * (condEtaHat μ ℱ s (g i) t ω k * u ω k * z0 ω k) +
              ((1 - s.betaSeq t) / 2) * (condEtaHat μ ℱ s (g i) t ω k * (u ω k) ^ 2) ≤
            (s.alphaSeq t / (2 * Real.sqrt cfg.ε)) * (u ω k - z0 ω k) ^ 2 -
              ((1 - cfg.β) / 2) * (condEtaHat μ ℱ s (g i) t ω k * (z0 ω k) ^ 2) := by
          intro k
          set ηk := condEtaHat μ ℱ s (g i) t ω k
          have hη0 : 0 ≤ ηk := condEtaHat_nonneg μ ℱ s (g i) ht1 ω k
          have hη_le : ηk ≤ s.alphaSeq t / Real.sqrt cfg.ε :=
            condEtaHat_le μ ℱ s (g i) ht1 ω k
          have hid : -(1 - s.betaSeq t) * (ηk * u ω k * z0 ω k) +
              ((1 - s.betaSeq t) / 2) * (ηk * (u ω k) ^ 2) =
              ((1 - s.betaSeq t) / 2) * ηk * (u ω k - z0 ω k) ^ 2 -
                ((1 - s.betaSeq t) / 2) * ηk * (z0 ω k) ^ 2 := by ring
          rw [hid]
          have h1 : ((1 - s.betaSeq t) / 2) * ηk * (u ω k - z0 ω k) ^ 2 ≤
              (s.alphaSeq t / (2 * Real.sqrt cfg.ε)) * (u ω k - z0 ω k) ^ 2 := by
            have hc : ((1 - s.betaSeq t) / 2) * ηk ≤ s.alphaSeq t / (2 * Real.sqrt cfg.ε) := by
              calc ((1 - s.betaSeq t) / 2) * ηk ≤ (1 / 2) * (s.alphaSeq t / Real.sqrt cfg.ε) :=
                    mul_le_mul (by linarith) hη_le hη0 (by norm_num)
                _ = s.alphaSeq t / (2 * Real.sqrt cfg.ε) := by ring
            exact mul_le_mul_of_nonneg_right hc (sq_nonneg _)
          have h2 : ((1 - cfg.β) / 2) * (ηk * (z0 ω k) ^ 2) ≤
              ((1 - s.betaSeq t) / 2) * ηk * (z0 ω k) ^ 2 := by
            have hhalf : (1 - cfg.β) / 2 ≤ (1 - s.betaSeq t) / 2 := by linarith
            have := mul_le_mul_of_nonneg_right hhalf (mul_nonneg hη0 (sq_nonneg (z0 ω k)))
            linarith
          linarith
        have hsum_k : -(1 - s.betaSeq t) *
              ∑ k : Fin d, condEtaHat μ ℱ s (g i) t ω k * u ω k * z0 ω k +
            ((1 - s.betaSeq t) / 2) * weightedSqNorm (condEtaHat μ ℱ s (g i) t ω) (u ω) ≤
            (s.alphaSeq t / (2 * Real.sqrt cfg.ε)) * ‖u ω - z0 ω‖ ^ 2 -
              ((1 - cfg.β) / 2) * weightedSqNorm (condEtaHat μ ℱ s (g i) t ω) (z0 ω) := by
          calc -(1 - s.betaSeq t) *
                  ∑ k : Fin d, condEtaHat μ ℱ s (g i) t ω k * u ω k * z0 ω k +
                ((1 - s.betaSeq t) / 2) * weightedSqNorm (condEtaHat μ ℱ s (g i) t ω) (u ω)
              = ∑ k : Fin d, (-(1 - s.betaSeq t) * (condEtaHat μ ℱ s (g i) t ω k * u ω k * z0 ω k) +
                  ((1 - s.betaSeq t) / 2) * (condEtaHat μ ℱ s (g i) t ω k * (u ω k) ^ 2)) := by
                rw [weightedSqNorm_def, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            _ ≤ ∑ k : Fin d, ((s.alphaSeq t / (2 * Real.sqrt cfg.ε)) * (u ω k - z0 ω k) ^ 2 -
                  ((1 - cfg.β) / 2) * (condEtaHat μ ℱ s (g i) t ω k * (z0 ω k) ^ 2)) :=
                Finset.sum_le_sum fun k _ ↦ hterm_k k
            _ = (s.alphaSeq t / (2 * Real.sqrt cfg.ε)) * ‖u ω - z0 ω‖ ^ 2 -
                  ((1 - cfg.β) / 2) * weightedSqNorm (condEtaHat μ ℱ s (g i) t ω) (z0 ω) := by
                rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
                  EuclideanSpace.real_norm_sq_eq, weightedSqNorm_def]
                simp only [PiLp.sub_apply]
        have hsq_E : ‖u ω - z0 ω‖ ^ 2 ≤ E ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hdiff 2
        have hαε_nn : 0 ≤ s.alphaSeq t / (2 * Real.sqrt cfg.ε) :=
          div_nonneg (s.alphaSeq_pos t ht1).le (mul_nonneg zero_le_two (Real.sqrt_nonneg _))
        linarith [mul_le_mul_of_nonneg_left hsq_E hαε_nn,
          show (s.alphaSeq t / (2 * Real.sqrt cfg.ε)) * E ^ 2 =
            (E ^ 2 / (2 * Real.sqrt cfg.ε)) * s.alphaSeq t by ring]
      have hint_rhs := (integrable_const ((E ^ 2 / (2 * Real.sqrt cfg.ε)) * s.alphaSeq t)).sub
        (hw_z0.const_mul ((1 - cfg.β) / 2))
      have hint_le := integral_mono_ae hcomb_int hint_rhs hpt_alg
      dsimp only [Pi.sub_apply] at hint_le
      rw [integral_sub (integrable_const _) (hw_z0.const_mul _), integral_const,
        probReal_univ, one_smul, integral_const_mul] at hint_le
      linarith [hpert, hcomb_eq, hint_le]
    have hdiff_bd : (N : ℝ)⁻¹ * (∑ i : Fin N, ∫ ω, ⟪u ω, adamDelta s (g i · ω) t -
          stepRatio s t • adamDelta s (g i · ω) (t - 1)⟫_ℝ ∂μ) ≤
        constC2 cfg d G * (1 - s.thetaSeq t) + (E ^ 2 / (2 * Real.sqrt cfg.ε)) * s.alphaSeq t -
          R_seq t := by
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hdiff_i i)
        (inv_nonneg.mpr hNpos.le)).trans (le_of_eq ?_)
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum]
      dsimp only [R_seq, z0]; field_simp [hNpos.ne']
    have hprev_bd : stepRatio s t * ((N : ℝ)⁻¹ * ∑ i : Fin N,
          ∫ ω, ⟪u ω, adamDelta s (g i · ω) (t - 1)⟫_ℝ ∂μ) ≤
        stepRatio s t * multiServerM μ s f L Q_g δg xInit g (t - 1) := by
      rcases eq_or_lt_of_le ht1 with rfl | hgt
      · simp [stepRatio_def]
      · obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
        simp only [Nat.add_sub_cancel]
        have hm1 : 1 ≤ m := by omega
        have hm_mem : m ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨hm1, by omega⟩
        have hm1_mem : m + 1 ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨by omega, htT⟩
        have hint_l : ∀ i : Fin N, Integrable (fun ω ↦ ⟪u ω, adamDelta s (g i · ω) m⟫_ℝ) μ :=
          fun i ↦ mwIntegrableInnerOfBdd (hu_sm.mono (ℱ.le m))
            ((stronglyMeasurable_adamDelta ℱ s (g i) (hg_meas i) (by omega)).mono (ℱ.le m))
            hu_bd (mwAeBddDelta s g hG hg_bdd i hm_mem)
        obtain ⟨hPm1, hPm2, hPm3⟩ := hparts hm_mem
        have hstep_m : (N : ℝ)⁻¹ * (∑ i : Fin N, ∫ ω, ⟪u ω, adamDelta s (g i · ω) m⟫_ℝ ∂μ) ≤
            multiServerM μ s f L Q_g δg xInit g m := by
          rw [← integral_finsetSum Finset.univ fun i _ ↦ hint_l i, ← integral_const_mul,
            hM_ge hm1]
          refine integral_mono ((integrable_finsetSum Finset.univ fun i _ ↦ hint_l i).const_mul _)
            ((hPm1.add hPm2).add hPm3) fun ω ↦ ?_
          set xm := multiServerIterate s Q_g xInit (g · · ω) m
          set xm1 := multiServerIterate s Q_g xInit (g · · ω) (m + 1)
          have hstep_norm : ‖xm1 - xm‖ ≤ (N : ℝ)⁻¹ * (2 - δg) *
              ∑ j : Fin N, (‖adamDelta s (g j · ω) m‖ + ‖singleAdamError s Q_g (g j · ω) m‖) := by
            have hdiff : xm1 - xm = -multiServerGathered s Q_g (g · · ω) m := by
              rw [show xm1 = xm - multiServerGathered s Q_g (g · · ω) m from
                multiServerIterate_succ_of_ge_one s Q_g xInit (g · · ω) hm1]; abel
            rw [hdiff, norm_neg, multiServerGathered_def, norm_smul,
              Real.norm_of_nonneg (inv_nonneg.mpr hNpos.le)]
            calc (N : ℝ)⁻¹ * ‖∑ j : Fin N, multiWorkerSent s Q_g (g · · ω) j m‖
                ≤ (N : ℝ)⁻¹ * ∑ j : Fin N, ‖multiWorkerSent s Q_g (g · · ω) j m‖ :=
                  mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hNpos.le)
              _ ≤ (N : ℝ)⁻¹ * ∑ j : Fin N, (2 - δg) *
                    (‖adamDelta s (g j · ω) m‖ + ‖singleAdamError s Q_g (g j · ω) m‖) := by
                  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_)
                    (inv_nonneg.mpr hNpos.le)
                  rw [multiWorkerSent_def]
                  exact (hQg.norm_apply_le _).trans (by
                    rw [← norm_adamPosStep s (g j · ω) m]
                    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by linarith))
              _ = _ := by rw [← Finset.mul_sum]; ring
          have hgrad_diff : ‖gradient f xm1 - gradient f xm‖ ≤ L * ((N : ℝ)⁻¹ * (2 - δg) *
              ∑ j : Fin N, (‖adamDelta s (g j · ω) m‖ + ‖singleAdamError s Q_g (g j · ω) m‖)) :=
            (hf.lipschitz _ _).trans (mul_le_mul_of_nonneg_left hstep_norm hf.nonneg)
          have hpt_i : ∀ i : Fin N, ⟪gradient f xm1, adamDelta s (g i · ω) m⟫_ℝ ≤
              ⟪gradient f xm, adamDelta s (g i · ω) m⟫_ℝ + L * ((N : ℝ)⁻¹ * (2 - δg) *
                ∑ j : Fin N, (‖adamDelta s (g j · ω) m‖ +
                  ‖singleAdamError s Q_g (g j · ω) m‖)) * ‖adamDelta s (g i · ω) m‖ := fun i ↦ by
            rw [show ⟪gradient f xm1, adamDelta s (g i · ω) m⟫_ℝ =
                ⟪gradient f xm, adamDelta s (g i · ω) m⟫_ℝ +
                  ⟪gradient f xm1 - gradient f xm, adamDelta s (g i · ω) m⟫_ℝ by
              rw [← inner_add_left, add_sub_cancel]]
            exact add_le_add le_rfl ((real_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_right hgrad_diff (norm_nonneg _)))
          refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hpt_i i)
            (inv_nonneg.mpr hNpos.le)).trans (le_of_eq ?_)
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          have hprod : (∑ j : Fin N,
                (‖adamDelta s (g j · ω) m‖ + ‖singleAdamError s Q_g (g j · ω) m‖)) *
              (∑ i : Fin N, ‖adamDelta s (g i · ω) m‖) =
              (∑ i : Fin N, ∑ j : Fin N, ‖adamDelta s (g i · ω) m‖ * ‖adamDelta s (g j · ω) m‖) +
                ∑ i : Fin N, ∑ j : Fin N,
                  ‖adamDelta s (g i · ω) m‖ * ‖singleAdamError s Q_g (g j · ω) m‖ := by
            rw [mul_comm, Finset.sum_mul_sum]; simp only [mul_add, Finset.sum_add_distrib]
          have hsum_d := ∑ i : Fin N, ‖adamDelta s (g i · ω) m‖
          calc (N : ℝ)⁻¹ * ((∑ i : Fin N, ⟪gradient f xm, adamDelta s (g i · ω) m⟫_ℝ) +
                  L * ((N : ℝ)⁻¹ * (2 - δg) * (∑ j : Fin N,
                    (‖adamDelta s (g j · ω) m‖ + ‖singleAdamError s Q_g (g j · ω) m‖))) *
                    ∑ i : Fin N, ‖adamDelta s (g i · ω) m‖)
              = (N : ℝ)⁻¹ * (∑ i : Fin N, ⟪gradient f xm, adamDelta s (g i · ω) m⟫_ℝ) +
                  ((N : ℝ) ^ 2)⁻¹ * L * (2 - δg) * ((∑ j : Fin N, (‖adamDelta s (g j · ω) m‖ +
                    ‖singleAdamError s Q_g (g j · ω) m‖)) *
                      ∑ i : Fin N, ‖adamDelta s (g i · ω) m‖) := by ring
            _ = _ := by rw [hprod]; ring
        exact mul_le_mul_of_nonneg_left hstep_m (stepRatio_nonneg s (m + 1))
    rw [hM_split, hI_dec]; dsimp only [N_seq]; linarith
  have hN_nn : ∀ t ∈ Finset.Icc 1 T, 0 ≤ N_seq t := fun t ht ↦ by
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have hL0 := hf.nonneg; have : 0 ≤ 2 - δg := by linarith
    have : 0 ≤ cfg.ε := cfg.ε_pos.le
    have : 0 ≤ s.alphaSeq t := (s.alphaSeq_pos t ht1).le
    have : 0 ≤ constC2 cfg d G * (1 - s.thetaSeq t) :=
      mul_nonneg (constC2_nonneg cfg d hG) (s.one_sub_thetaSeq_pos ht1).le
    exact add_nonneg (add_nonneg (add_nonneg
      (integral_nonneg fun _ ↦ mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity))
      (integral_nonneg fun _ ↦ mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)))
      this) (by positivity)
  have hR_nn : ∀ t ∈ Finset.Icc 1 T, 0 ≤ R_seq t := fun t ht ↦
    mul_nonneg (div_nonneg (sub_pos.mpr cfg.β_lt_one).le (by positivity))
      (Finset.sum_nonneg fun i _ ↦ integral_nonneg fun ω ↦
        weightedSqNorm_nonneg (condEtaHat_nonneg μ ℱ s (g i) (Finset.mem_Icc.mp ht).1 ω) _)
  have hunroll := mwSumMIccLeOfRec s (multiServerM μ s f L Q_g δg xInit g)
    N_seq R_seq hM0 T hN_nn hR_nn hrec
  have hQ12_le : ∑ t ∈ Finset.Icc 1 T, Q1 t + ∑ t ∈ Finset.Icc 1 T, Q2 t ≤
      (L * (2 - δg) * G ^ 2 / (cfg.ε * δg)) * ∑ t ∈ Finset.Icc 1 T, (s.alphaSeq t) ^ 2 := by
    have hQ1_le : ∑ t ∈ Finset.Icc 1 T, Q1 t ≤ L * (2 - δg) * (N : ℝ)⁻¹ *
        ∑ i : Fin N, ∫ ω, ∑ t ∈ Finset.Icc 1 T, ‖adamDelta s (g i · ω) t‖ ^ 2 ∂μ := by
      have hpt : ∀ t ∈ Finset.Icc 1 T, Q1 t ≤ L * (2 - δg) * (N : ℝ)⁻¹ *
          ∑ i : Fin N, ∫ ω, ‖adamDelta s (g i · ω) t‖ ^ 2 ∂μ := by
        intro t ht
        obtain ⟨_, hM2, _⟩ := hparts ht
        have hintR := (integrable_finsetSum Finset.univ fun i _ ↦
          mwIntegrableDeltaSq ℱ s g hG hg_meas hg_bdd i ht).const_mul (L * (2 - δg) * (N : ℝ)⁻¹)
        refine (integral_mono hM2 hintR fun ω ↦ ?_).trans ?_
        · have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin N)))
            (f := fun i ↦ ‖adamDelta s (g i · ω) t‖)
          rw [Finset.card_univ, Fintype.card_fin, sq, Finset.sum_mul_sum] at hcs
          have hc : 0 ≤ ((N : ℝ) ^ 2)⁻¹ * L * (2 - δg) :=
            mul_nonneg (mul_nonneg (by positivity) hf.nonneg) (by linarith)
          exact (mul_le_mul_of_nonneg_left hcs hc).trans_eq (by field_simp [hNpos.ne'])
        · rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦
            mwIntegrableDeltaSq ℱ s g hG hg_meas hg_bdd i ht]
      calc ∑ t ∈ Finset.Icc 1 T, Q1 t
          ≤ ∑ t ∈ Finset.Icc 1 T, L * (2 - δg) * (N : ℝ)⁻¹ *
              ∑ i : Fin N, ∫ ω, ‖adamDelta s (g i · ω) t‖ ^ 2 ∂μ := Finset.sum_le_sum hpt
        _ = _ := by
            rw [← Finset.mul_sum, Finset.sum_comm]
            congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [integral_finsetSum (Finset.Icc 1 T) fun t ht ↦
              mwIntegrableDeltaSq ℱ s g hG hg_meas hg_bdd i ht]
    have hQ2_le : ∑ t ∈ Finset.Icc 1 T, Q2 t ≤ L * (2 - δg) * ((1 - δg) / (δg * N)) *
        ∑ i : Fin N, ∫ ω, ∑ t ∈ Finset.Icc 1 T, ‖adamDelta s (g i · ω) t‖ ^ 2 ∂μ := by
      have hcr := expected_multi_singleAdamError_cross_le ℱ hN s hQg hQg_m g hG T hg_meas hg_bdd
      have hint_t : ∀ t ∈ Finset.Icc 1 T, Integrable (fun ω ↦ ∑ i : Fin N, ∑ j : Fin N,
          ‖singleAdamError s Q_g (g i · ω) t‖ * ‖adamDelta s (g j · ω) t‖) μ :=
        fun t ht ↦ integrable_finsetSum Finset.univ fun i _ ↦
          integrable_finsetSum Finset.univ fun j _ ↦
            mwIntegrableErrMulDelta ℱ s g hQg hQg_m hG hg_meas hg_bdd i j ht
      have hQ2_eq : ∑ t ∈ Finset.Icc 1 T, Q2 t = L * (2 - δg) *
          ∫ ω, ((N : ℝ) ^ 2)⁻¹ * ∑ t ∈ Finset.Icc 1 T, ∑ i : Fin N, ∑ j : Fin N,
            ‖singleAdamError s Q_g (g i · ω) t‖ * ‖adamDelta s (g j · ω) t‖ ∂μ := by
        have hsw : ∀ t : ℕ, Q2 t = L * (2 - δg) * ((N : ℝ) ^ 2)⁻¹ *
            ∫ ω, ∑ i : Fin N, ∑ j : Fin N,
              ‖singleAdamError s Q_g (g i · ω) t‖ * ‖adamDelta s (g j · ω) t‖ ∂μ := fun t ↦ by
          dsimp only [Q2]
          have hc : ∀ ω : Ω, (∑ i : Fin N, ∑ j : Fin N,
              ‖adamDelta s (g i · ω) t‖ * ‖singleAdamError s Q_g (g j · ω) t‖) =
              ∑ i : Fin N, ∑ j : Fin N,
                ‖singleAdamError s Q_g (g i · ω) t‖ * ‖adamDelta s (g j · ω) t‖ := fun ω ↦ by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
          simp_rw [hc]; rw [integral_const_mul]; ring
        simp_rw [hsw]; rw [← Finset.mul_sum, integral_const_mul,
          integral_finsetSum (Finset.Icc 1 T) hint_t]; ring
      rw [hQ2_eq]
      exact (mul_le_mul_of_nonneg_left hcr (mul_nonneg hf.nonneg (by linarith))).trans_eq (by ring)
    have hw : ∀ i : Fin N, ∫ ω, ∑ t ∈ Finset.Icc 1 T, ‖adamDelta s (g i · ω) t‖ ^ 2 ∂μ ≤
        (G ^ 2 / cfg.ε) * ∑ t ∈ Finset.Icc 1 T, (s.alphaSeq t) ^ 2 := fun i ↦ by
      have hae : (fun ω ↦ ∑ t ∈ Finset.Icc 1 T, ‖adamDelta s (g i · ω) t‖ ^ 2) ≤ᵐ[μ]
          fun _ ↦ (G ^ 2 / cfg.ε) * ∑ t ∈ Finset.Icc 1 T, (s.alphaSeq t) ^ 2 := by
        filter_upwards [(ae_ball_iff (Finset.countable_toSet _)).mpr (hg_bdd i)] with ω hω
        exact (Finset.sum_le_sum fun t ht ↦ norm_adamDelta_sq_le s (g i · ω) hG hω ht).trans_eq
          (by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring)
      exact (integral_mono_ae (integrable_finsetSum (Finset.Icc 1 T) fun t ht ↦
        mwIntegrableDeltaSq ℱ s g hG hg_meas hg_bdd i ht) (integrable_const _) hae).trans_eq
        (by simp)
    have hcomb : L * (2 - δg) * (N : ℝ)⁻¹ + L * (2 - δg) * ((1 - δg) / (δg * N)) =
        L * (2 - δg) / (δg * N) := by field_simp [hQg.pos.ne', hNpos.ne']; ring
    have hc_nn : 0 ≤ L * (2 - δg) / (δg * N) :=
      div_nonneg (mul_nonneg hf.nonneg (by linarith)) (mul_pos hQg.pos hNpos).le
    calc ∑ t ∈ Finset.Icc 1 T, Q1 t + ∑ t ∈ Finset.Icc 1 T, Q2 t
        ≤ (L * (2 - δg) / (δg * N)) *
            ∑ i : Fin N, ∫ ω, ∑ t ∈ Finset.Icc 1 T, ‖adamDelta s (g i · ω) t‖ ^ 2 ∂μ := by
          rw [← hcomb]; linarith [hQ1_le, hQ2_le]
      _ ≤ (L * (2 - δg) / (δg * N)) *
            ∑ _i : Fin N, (G ^ 2 / cfg.ε) * ∑ t ∈ Finset.Icc 1 T, (s.alphaSeq t) ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hw i) hc_nn
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [cfg.ε_pos.ne', hQg.pos.ne', hNpos.ne']
  have hsum_N : ∑ t ∈ Finset.Icc 1 T, N_seq t ≤
      (L * (2 - δg) * G ^ 2 / (cfg.ε * δg)) * (∑ t ∈ Finset.Icc 1 T, (s.alphaSeq t) ^ 2) +
        constC2 cfg d G * (∑ t ∈ Finset.Icc 1 T, (1 - s.thetaSeq t)) +
        (E ^ 2 / (2 * Real.sqrt cfg.ε)) * ∑ t ∈ Finset.Icc 1 T, s.alphaSeq t := by
    have hsp : ∑ t ∈ Finset.Icc 1 T, N_seq t =
        (∑ t ∈ Finset.Icc 1 T, Q1 t + ∑ t ∈ Finset.Icc 1 T, Q2 t) +
          constC2 cfg d G * (∑ t ∈ Finset.Icc 1 T, (1 - s.thetaSeq t)) +
          (E ^ 2 / (2 * Real.sqrt cfg.ε)) * ∑ t ∈ Finset.Icc 1 T, s.alphaSeq t := by
      simp only [N_seq, Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith [hQ12_le, hsp]
  have hsum_R : ∑ t ∈ Finset.Icc 1 T, R_seq t = ((1 - cfg.β) / (2 * N)) *
      ∑ i : Fin N, ∑ t ∈ Finset.Icc 1 T, ∫ ω, weightedSqNorm (condEtaHat μ ℱ s (g i) t ω)
        (gradient f (multiBroadcastWeight s Q_x Q_g xInit (g · · ω) t)) ∂μ := by
    dsimp only [R_seq]; rw [← Finset.mul_sum, Finset.sum_comm]
  have hfac_nn : 0 ≤ 1 / (Real.sqrt cfg.constC1 * (1 - Real.sqrt cfg.gamma)) :=
    div_nonneg zero_le_one
      (mul_pos (Real.sqrt_pos.mpr cfg.constC1_pos) cfg.one_sub_sqrt_gamma_pos).le
  have hsum_M_tilde : ∑ t ∈ Finset.Icc 1 T, multiServerM μ s f L Q_g δg xInit g t ≤
      1 / (Real.sqrt cfg.constC1 * (1 - Real.sqrt cfg.gamma)) *
        ((L * (2 - δg) * G ^ 2 / (cfg.ε * δg)) * (∑ t ∈ Finset.Icc 1 T, (s.alphaSeq t) ^ 2) +
          constC2 cfg d G * (∑ t ∈ Finset.Icc 1 T, (1 - s.thetaSeq t)) +
          (E ^ 2 / (2 * Real.sqrt cfg.ε)) * ∑ t ∈ Finset.Icc 1 T, s.alphaSeq t) -
      ((1 - cfg.β) / (2 * N)) * ∑ i : Fin N, ∑ t ∈ Finset.Icc 1 T,
        ∫ ω, weightedSqNorm (condEtaHat μ ℱ s (g i) t ω)
          (gradient f (multiBroadcastWeight s Q_x Q_g xInit (g · · ω) t)) ∂μ :=
    hunroll.trans (by
      rw [hsum_R]; exact sub_le_sub_right (mul_le_mul_of_nonneg_left hsum_N hfac_nn) _)
  have hint_fv : ∀ t ≤ T + 1,
      Integrable (fun ω ↦ f (multiVirtualIterate s Q_g xInit (g · · ω) t)) μ :=
    fun _ ht ↦ mwIntegrableApplyVirtualIterate ℱ s xInit g hN hf hQg hQg_m hG hg_meas hg_bdd ht
  have hstep_srv : ∀ t ∈ Finset.Icc 1 T,
      ∫ ω, f (multiVirtualIterate s Q_g xInit (g · · ω) (t + 1)) ∂μ ≤
        ∫ ω, f (multiVirtualIterate s Q_g xInit (g · · ω) t) ∂μ +
          multiServerM μ s f L Q_g δg xInit g t := by
    intro t ht
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have htT : t ≤ T := (Finset.mem_Icc.mp ht).2
    obtain ⟨hM1, hM2, hM3⟩ := hparts ht
    let mFun : Ω → ℝ := fun ω ↦ (N : ℝ)⁻¹ * (∑ i : Fin N,
        ⟪gradient f (multiServerIterate s Q_g xInit (g · · ω) t), adamDelta s (g i · ω) t⟫_ℝ) +
      ((N : ℝ) ^ 2)⁻¹ * L * (2 - δg) * (∑ i : Fin N, ∑ j : Fin N,
        ‖adamDelta s (g i · ω) t‖ * ‖adamDelta s (g j · ω) t‖) +
      ((N : ℝ) ^ 2)⁻¹ * L * (2 - δg) * (∑ i : Fin N, ∑ j : Fin N,
        ‖adamDelta s (g i · ω) t‖ * ‖singleAdamError s Q_g (g j · ω) t‖)
    have hint_M : Integrable mFun μ := (hM1.add hM2).add hM3
    have hfv_t := hint_fv t (by omega)
    have hfv_t1 := hint_fv (t + 1) (by omega)
    rw [hM_ge ht1, show (∫ ω, f (multiVirtualIterate s Q_g xInit (g · · ω) t) ∂μ + ∫ ω, mFun ω ∂μ) =
        ∫ ω, (f (multiVirtualIterate s Q_g xInit (g · · ω) t) + mFun ω) ∂μ from
      (integral_add hfv_t hint_M).symm]
    refine integral_mono hfv_t1 (hfv_t.add hint_M) fun ω ↦ ?_
    set xt := multiServerIterate s Q_g xInit (g · · ω) t
    set xvt := multiVirtualIterate s Q_g xInit (g · · ω) t
    set dhat := multiAvgDelta s (g · · ω) t
    rw [multiVirtualIterate_succ_of_ge_one s Q_g xInit (g · · ω) ht1]
    have hdhat_norm : ‖dhat‖ ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, ‖adamDelta s (g i · ω) t‖ := by
      dsimp only [dhat]
      rw [multiAvgDelta_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hNpos.le)]
      exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hNpos.le)
    have ht1_eq : ⟪gradient f xt, dhat⟫_ℝ =
        (N : ℝ)⁻¹ * ∑ i : Fin N, ⟪gradient f xt, adamDelta s (g i · ω) t⟫_ℝ := by
      dsimp only [dhat]; rw [multiAvgDelta_def, real_inner_smul_right, inner_sum]
    have ht2_le : L / 2 * ‖dhat‖ ^ 2 ≤ ((N : ℝ) ^ 2)⁻¹ * L * (2 - δg) *
        ∑ i : Fin N, ∑ j : Fin N, ‖adamDelta s (g i · ω) t‖ * ‖adamDelta s (g j · ω) t‖ := by
      have hsq : ‖dhat‖ ^ 2 ≤ ((N : ℝ) ^ 2)⁻¹ *
          ∑ i : Fin N, ∑ j : Fin N, ‖adamDelta s (g i · ω) t‖ * ‖adamDelta s (g j · ω) t‖ :=
        (pow_le_pow_left₀ (norm_nonneg _) hdhat_norm 2).trans_eq (by
          rw [mul_pow, inv_pow, sq (∑ i : Fin N, ‖adamDelta s (g i · ω) t‖), Finset.sum_mul_sum])
      have hL_le : L / 2 ≤ L * (2 - δg) := by nlinarith [hf.nonneg, hδg1]
      exact (mul_le_mul_of_nonneg_right hL_le (sq_nonneg _)).trans
        ((mul_le_mul_of_nonneg_left hsq (mul_nonneg hf.nonneg (by linarith))).trans_eq (by ring))
    have ht4_le : ⟪gradient f xvt - gradient f xt, dhat⟫_ℝ ≤ ((N : ℝ) ^ 2)⁻¹ * L * (2 - δg) *
        ∑ i : Fin N, ∑ j : Fin N,
          ‖adamDelta s (g i · ω) t‖ * ‖singleAdamError s Q_g (g j · ω) t‖ := by
      have hv_norm : ‖xvt - xt‖ ≤ (N : ℝ)⁻¹ * ∑ j : Fin N, ‖singleAdamError s Q_g (g j · ω) t‖ := by
        rw [show xvt - xt = -((N : ℝ)⁻¹ • ∑ j : Fin N, singleAdamError s Q_g (g j · ω) t) by
          dsimp [xvt, xt]; rw [multiVirtualIterate_def]; abel,
          norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hNpos.le)]
        exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hNpos.le)
      have hlip := (hf.lipschitz xvt xt).trans (mul_le_mul_of_nonneg_left hv_norm hf.nonneg)
      have hprod_nn : 0 ≤ ((N : ℝ) ^ 2)⁻¹ * L * ∑ i : Fin N, ∑ j : Fin N,
          ‖adamDelta s (g i · ω) t‖ * ‖singleAdamError s Q_g (g j · ω) t‖ :=
        mul_nonneg (mul_nonneg (by positivity) hf.nonneg)
          (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
      calc ⟪gradient f xvt - gradient f xt, dhat⟫_ℝ
          ≤ (L * ((N : ℝ)⁻¹ * ∑ j : Fin N, ‖singleAdamError s Q_g (g j · ω) t‖)) *
              ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖adamDelta s (g i · ω) t‖) :=
            (real_inner_le_norm _ _).trans (mul_le_mul hlip hdhat_norm (norm_nonneg _)
              (mul_nonneg hf.nonneg (mul_nonneg (inv_nonneg.mpr hNpos.le)
                (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))))
        _ = 1 * (((N : ℝ) ^ 2)⁻¹ * L * ∑ i : Fin N, ∑ j : Fin N,
              ‖adamDelta s (g i · ω) t‖ * ‖singleAdamError s Q_g (g j · ω) t‖) := by
            rw [one_mul, ← Finset.sum_mul_sum]; ring
        _ ≤ _ := (mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ 2 - δg) hprod_nn).trans_eq
            (by ring)
    have hsp : ⟪gradient f xvt, dhat⟫_ℝ = ⟪gradient f xt, dhat⟫_ℝ +
        ⟪gradient f xvt - gradient f xt, dhat⟫_ℝ := by
      rw [← inner_add_left, add_sub_cancel]
    linarith [smooth_add_le hf xvt dhat, hsp, ht1_eq, ht2_le, ht4_le]
  have htele : ∀ n ≤ T,
      ∫ ω, f (multiVirtualIterate s Q_g xInit (g · · ω) (n + 1)) ∂μ ≤
        f xInit + ∑ t ∈ Finset.Icc 1 n, multiServerM μ s f L Q_g δg xInit g t := by
    intro n hn; induction n with
    | zero => simp
    | succ k ih =>
      rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
        ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp)]
      linarith [ih (by omega), hstep_srv (k + 1) (Finset.mem_Icc.mpr ⟨by omega, hn⟩)]
  have hf_low_int : fStar ≤ ∫ ω, f (multiVirtualIterate s Q_g xInit (g · · ω) (T + 1)) ∂μ := by
    calc fStar = ∫ _ω, fStar ∂μ := by simp
      _ ≤ _ := integral_mono (integrable_const fStar) (hint_fv (T + 1) le_rfl) fun _ ↦ hf_low _
  have hSη_le : ((1 - cfg.β) / (2 * N)) *
      ∑ i : Fin N, ∑ t ∈ Finset.Icc 1 T, ∫ ω, weightedSqNorm (condEtaHat μ ℱ s (g i) t ω)
        (gradient f (multiBroadcastWeight s Q_x Q_g xInit (g · · ω) t)) ∂μ ≤
      f xInit - fStar + 1 / (Real.sqrt cfg.constC1 * (1 - Real.sqrt cfg.gamma)) *
        ((L * (2 - δg) * G ^ 2 / (cfg.ε * δg)) * (∑ t ∈ Finset.Icc 1 T, (s.alphaSeq t) ^ 2) +
          constC2 cfg d G * (∑ t ∈ Finset.Icc 1 T, (1 - s.thetaSeq t)) +
          (E ^ 2 / (2 * Real.sqrt cfg.ε)) * ∑ t ∈ Finset.Icc 1 T, s.alphaSeq t) := by
    linarith [hf_low_int, htele T le_rfl, hsum_M_tilde]
  have hft := multiWorker_avg_expected_norm_sq_le ℱ s xInit g hN hf hQx hQx_m hQg hQg_m hT hαT
    hg_meas hg_bdd
  have hsqT_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hT)
  have h1mβ_pos : 0 < 1 - cfg.β := sub_pos.mpr cfg.β_lt_one
  have hscale_nn : 0 ≤ 2 * Real.sqrt (G ^ 2 + cfg.ε * d) / ((1 - cfg.β) * cfg.α * Real.sqrt T) :=
    div_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _))
      (mul_pos (mul_pos h1mβ_pos cfg.α_pos) hsqT_pos).le
  set Sη := ∑ i : Fin N, ∑ t ∈ Finset.Icc 1 T,
    ∫ ω, weightedSqNorm (condEtaHat μ ℱ s (g i) t ω)
      (gradient f (multiBroadcastWeight s Q_x Q_g xInit (g · · ω) t)) ∂μ
  have hrew : Real.sqrt (G ^ 2 + cfg.ε * d) / (cfg.α * Real.sqrt T * N) * Sη =
      (2 * Real.sqrt (G ^ 2 + cfg.ε * d) / ((1 - cfg.β) * cfg.α * Real.sqrt T)) *
        (((1 - cfg.β) / (2 * N)) * Sη) := by
    field_simp [cfg.α_pos.ne', hsqT_pos.ne', hNpos.ne', h1mβ_pos.ne']
  exact hft.trans (hrew ▸ mul_le_mul_of_nonneg_left hSη_le hscale_nn)

/-! ### Theorem 3.3 and Corollary 3.3.1 -/

/-- **Theorem 3.3** (`sample-acmsmall.tex:485-497, 1234-1265`): nonconvex stationarity rate of
multi-worker Quantized Adam with Error Feedback (Algorithms 2–3) under additive weight
quantization `‖x - Q_x x‖ ≤ δ_x`, contractive gradient quantization `Q_g`, and decaying step
sizes `α_t = α / √t`, `θ_t = 1 - θ / t`, proved with the compiled main-text `constC10` factor
`4`. -/
theorem multiWorker_convergence {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m0) {d N : ℕ} [NeZero d] (hN : 0 < N)
    (cfg : AdamSchedule) (β_seq : ℕ → ℝ)
    (hβ0 : ∀ t ≥ 1, 0 ≤ β_seq t) (hβ1 : ∀ t ≥ 1, β_seq t ≤ cfg.β)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {L fStar : ℝ}
    (hf : TauCeti.HasLipschitzGrad L f (gradient f)) (hf_low : ∀ x, fStar ≤ f x)
    {Q_x : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {δx : ℝ}
    (hQx : IsAdditiveQuantizer Q_x δx) (hQx_m : Measurable Q_x)
    {Q_g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {δg : ℝ}
    (hQg : IsContractiveQuantizer Q_g δg) (hQg_m : Measurable Q_g)
    {G : ℝ} (hG : 0 ≤ G)
    (xInit : EuclideanSpace ℝ (Fin d))
    (g : Fin N → ℕ → Ω → EuclideanSpace ℝ (Fin d))
    {T : ℕ} (hT : 1 ≤ T)
    (hg_meas : ∀ i, ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ t] (g i t))
    (hg_bdd : ∀ i, ∀ t ∈ Finset.Icc 1 T, ∀ᵐ ω ∂μ, ‖g i t ω‖ ≤ G)
    (hg_unbiased : ∀ i, ∀ t ∈ Finset.Icc 1 T,
      μ[g i t | ℱ (t - 1)] =ᵐ[μ] fun ω ↦
        gradient f (multiBroadcastWeight (cfg.decaySchedule β_seq hβ0 hβ1)
          Q_x Q_g xInit (g · · ω) t)) :
    let s := cfg.decaySchedule β_seq hβ0 hβ1
    ∫ p, ‖gradient f (multiBroadcastWeight s Q_x Q_g xInit (g · · p.1) p.2)‖ ^ 2
        ∂(μ.prod (uniformIccMeasure T)) ≤
      (constC8 cfg d G (f xInit) fStar +
          constC9 cfg d L G δg * ∑ t ∈ Finset.Icc 1 T, (1 : ℝ) / t) /
        Real.sqrt T +
      constC10 cfg d L G δx := by
  let s := cfg.decaySchedule β_seq hβ0 hβ1
  have hδx0 : 0 ≤ δx := hQx.nonneg
  have hδg1 : δg ≤ 1 := mwContractiveLeOne hQg
  let E : ℝ := δx * L
  have hE0 : 0 ≤ E := mul_nonneg hδx0 hf.nonneg
  have hsqT : Real.sqrt T ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hT)).ne'
  have h1mβ : 1 - cfg.β ≠ 0 := (sub_pos.mpr cfg.β_lt_one).ne'
  have hsC1 : Real.sqrt cfg.constC1 ≠ 0 := (Real.sqrt_pos.mpr cfg.constC1_pos).ne'
  have h1mγ : 1 - Real.sqrt cfg.gamma ≠ 0 := cfg.one_sub_sqrt_gamma_pos.ne'
  have hsε : Real.sqrt cfg.ε ≠ 0 := (Real.sqrt_pos.mpr cfg.ε_pos).ne'
  rcases le_or_gt (G / 4) E with hE_ge | hE_lt
  · have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
    have hint_grad : ∀ t ∈ Finset.Icc 1 T,
        Integrable (fun ω ↦ ‖gradient f (multiBroadcastWeight s Q_x Q_g xInit (g · · ω) t)‖ ^ 2)
          μ := by
      intro t ht
      have hsm := (mwSmGradBw ℱ s xInit g hf hQx_m hQg_m hg_meas ht).mono (ℱ.le (t - 1))
      obtain ⟨_, _, hy_bd⟩ := mwAeBddGradBw s xInit g hf hQx hQg hG hg_bdd ht
      exact mwIntegrableNormSqOfBdd hsm hy_bd
    have hlhs_le_G2 : ∫ p, ‖gradient f (multiBroadcastWeight s Q_x Q_g xInit (g · · p.1) p.2)‖ ^ 2
        ∂(μ.prod (uniformIccMeasure T)) ≤ G ^ 2 := by
      rw [integral_prod_uniformIccMeasure hT
        (F := fun p ↦ ‖gradient f (multiBroadcastWeight s Q_x Q_g xInit (g · · p.1) p.2)‖ ^ 2)
        hint_grad]
      have hterm : ∀ t ∈ Finset.Icc 1 T, ∫ ω,
          ‖gradient f (multiBroadcastWeight s Q_x Q_g xInit (g · · ω) t)‖ ^ 2 ∂μ ≤ G ^ 2 := by
        intro t ht
        have hae : (fun ω ↦
            ‖gradient f (multiBroadcastWeight s Q_x Q_g xInit (g · · ω) t)‖ ^ 2) ≤ᵐ[μ]
            fun _ ↦ G ^ 2 := by
          have hce : ∀ᵐ ω ∂μ, ‖(μ[g ⟨0, hN⟩ t | ℱ (t - 1)]) ω‖ ≤ G :=
            ae_bdd_norm_condExp_of_ae_bdd_norm (m := ℱ (t - 1)) (hg_bdd ⟨0, hN⟩ t ht)
          filter_upwards [hg_unbiased ⟨0, hN⟩ t ht, hce] with ω h1 h2
          have hnorm : ‖gradient f (multiBroadcastWeight s Q_x Q_g xInit (g · · ω) t)‖ ≤ G :=
            (congrArg norm h1.symm).trans_le h2
          exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
        exact (integral_mono_ae (hint_grad t ht) (integrable_const _) hae).trans_eq (by simp)
      calc (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T,
              ∫ ω, ‖gradient f (multiBroadcastWeight s Q_x Q_g xInit (g · · ω) t)‖ ^ 2 ∂μ
          ≤ (T : ℝ)⁻¹ * ∑ _t ∈ Finset.Icc 1 T, G ^ 2 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (inv_nonneg.mpr hTpos.le)
        _ = G ^ 2 := by
            rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
            field_simp [hTpos.ne']
    have h4EG_le : G ^ 2 ≤ constC10 cfg d L G δx := by
      have hG2_le : G ^ 2 ≤ 4 * E * G := by nlinarith
      have hratio_ge : 1 ≤ Real.sqrt (G ^ 2 + cfg.ε * d) / Real.sqrt cfg.ε := by
        have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast NeZero.pos d
        have hε_le : cfg.ε ≤ G ^ 2 + cfg.ε * d := by nlinarith [sq_nonneg G, cfg.ε_pos]
        exact (one_le_div (Real.sqrt_pos.mpr cfg.ε_pos)).mpr (Real.sqrt_le_sqrt hε_le)
      have hden_pos : 0 < Real.sqrt cfg.constC1 * (1 - Real.sqrt cfg.gamma) * (1 - cfg.β) :=
        mul_pos (mul_pos (Real.sqrt_pos.mpr cfg.constC1_pos) cfg.one_sub_sqrt_gamma_pos)
          (sub_pos.mpr cfg.β_lt_one)
      have hden_le : Real.sqrt cfg.constC1 * (1 - Real.sqrt cfg.gamma) * (1 - cfg.β) ≤ 1 := by
        have h1 : Real.sqrt cfg.constC1 ≤ 1 := (Real.sqrt_le_one).mpr cfg.constC1_le_one
        have h2 : 1 - Real.sqrt cfg.gamma ≤ 1 := sub_le_self 1 (Real.sqrt_nonneg _)
        have h3 : 1 - cfg.β ≤ 1 := sub_le_self 1 cfg.β_nonneg
        have h12 : Real.sqrt cfg.constC1 * (1 - Real.sqrt cfg.gamma) ≤ 1 :=
          (mul_le_mul h1 h2 cfg.one_sub_sqrt_gamma_pos.le zero_le_one).trans_eq (one_mul 1)
        exact (mul_le_mul h12 h3 (sub_pos.mpr cfg.β_lt_one).le zero_le_one).trans_eq (one_mul 1)
      have hC10_eq : constC10 cfg d L G δx =
          (4 * E * G) * (Real.sqrt (G ^ 2 + cfg.ε * d) / Real.sqrt cfg.ε) /
            (Real.sqrt cfg.constC1 * (1 - Real.sqrt cfg.gamma) * (1 - cfg.β)) := by
        rw [constC10_def]; dsimp only [E]; field_simp [hsε, hsC1, h1mγ, h1mβ]
      rw [hC10_eq]
      have hnum_ge : 4 * E * G ≤ (4 * E * G) * (Real.sqrt (G ^ 2 + cfg.ε * d) / Real.sqrt cfg.ε) :=
        le_mul_of_one_le_right (by positivity) hratio_ge
      have hdiv_ge : (4 * E * G) * (Real.sqrt (G ^ 2 + cfg.ε * d) / Real.sqrt cfg.ε) ≤
          (4 * E * G) * (Real.sqrt (G ^ 2 + cfg.ε * d) / Real.sqrt cfg.ε) /
            (Real.sqrt cfg.constC1 * (1 - Real.sqrt cfg.gamma) * (1 - cfg.β)) := by
        rw [le_div_iff₀ hden_pos]
        exact mul_le_of_le_one_right (mul_nonneg (by positivity) (by positivity)) hden_le
      linarith
    have hC8_nn : 0 ≤ constC8 cfg d G (f xInit) fStar := by
      rw [constC8_def]
      have := hf_low xInit; have := cfg.α_pos; have := sub_pos.mpr cfg.β_lt_one; positivity
    have hC9_nn : 0 ≤ constC9 cfg d L G δg := by
      rw [constC9_def, constC3_def]
      have := hf.nonneg; have : 0 ≤ 2 - δg := by linarith
      have := cfg.α_pos; have := cfg.ε_pos; have := cfg.θ_pos
      have := sub_pos.mpr cfg.β_lt_one; have := cfg.constC1_pos
      have := cfg.one_sub_sqrt_gamma_pos; have := hQg.pos
      have := constC2_nonneg cfg d hG
      positivity
    have hfirst_nn : 0 ≤ (constC8 cfg d G (f xInit) fStar +
        constC9 cfg d L G δg * ∑ t ∈ Finset.Icc 1 T, (1 : ℝ) / t) / Real.sqrt T :=
      div_nonneg (add_nonneg hC8_nn (mul_nonneg hC9_nn
        (Finset.sum_nonneg fun _ _ ↦ by positivity))) (Real.sqrt_nonneg _)
    linarith
  · have hconv := multiWorker_convergence_sharp_step ℱ hN s hf hf_low hQx hQx_m hQg hQg_m
      hG xInit g hT le_rfl hg_meas hg_bdd hg_unbiased
    have hα_sq : ∑ t ∈ Finset.Icc 1 T, (s.alphaSeq t) ^ 2 =
        cfg.α ^ 2 * ∑ t ∈ Finset.Icc 1 T, (1 : ℝ) / t := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
      change (cfg.alphaAt t) ^ 2 = cfg.α ^ 2 * ((1 : ℝ) / t)
      rw [AdamSchedule.alphaAt_def, div_pow, Real.sq_sqrt (Nat.cast_nonneg t)]; ring
    have hθ_sum : ∑ t ∈ Finset.Icc 1 T, (1 - s.thetaSeq t) =
        cfg.θ * ∑ t ∈ Finset.Icc 1 T, (1 : ℝ) / t := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
      change 1 - cfg.thetaAt t = cfg.θ * ((1 : ℝ) / t)
      rw [cfg.one_sub_thetaAt t]; ring
    have hα_sum : ∑ t ∈ Finset.Icc 1 T, s.alphaSeq t ≤ 2 * cfg.α * Real.sqrt T := by
      have heq : ∑ t ∈ Finset.Icc 1 T, s.alphaSeq t =
          cfg.α * ∑ t ∈ Finset.Icc 1 T, (1 : ℝ) / Real.sqrt t := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
        change cfg.alphaAt t = cfg.α * ((1 : ℝ) / Real.sqrt t); rw [AdamSchedule.alphaAt_def]; ring
      have hbound := mul_le_mul_of_nonneg_left (sum_Icc_inv_sqrt_le T) cfg.α_pos.le
      exact heq ▸ hbound.trans_eq (by ring)
    have hE2_le : E ^ 2 ≤ (E * G) / 4 := by nlinarith
    have htail_le : (E ^ 2 / (2 * Real.sqrt cfg.ε)) * ∑ t ∈ Finset.Icc 1 T, s.alphaSeq t ≤
        E * G * cfg.α * Real.sqrt T / (4 * Real.sqrt cfg.ε) := by
      have h1 : (E ^ 2 / (2 * Real.sqrt cfg.ε)) * ∑ t ∈ Finset.Icc 1 T, s.alphaSeq t ≤
          (E ^ 2 / (2 * Real.sqrt cfg.ε)) * (2 * cfg.α * Real.sqrt T) :=
        mul_le_mul_of_nonneg_left hα_sum (by positivity)
      have h2 : (E ^ 2 / (2 * Real.sqrt cfg.ε)) * (2 * cfg.α * Real.sqrt T) =
          E ^ 2 * cfg.α * Real.sqrt T / Real.sqrt cfg.ε := by field_simp [hsε]
      have h3 : E ^ 2 * cfg.α * Real.sqrt T / Real.sqrt cfg.ε ≤
          (E * G / 4) * cfg.α * Real.sqrt T / Real.sqrt cfg.ε := by
        refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hE2_le cfg.α_pos.le)
          (Real.sqrt_nonneg _)
      have h4 : (E * G / 4) * cfg.α * Real.sqrt T / Real.sqrt cfg.ε =
          E * G * cfg.α * Real.sqrt T / (4 * Real.sqrt cfg.ε) := by ring
      linarith
    have hfac_nn : 0 ≤ 1 / (Real.sqrt cfg.constC1 * (1 - Real.sqrt cfg.gamma)) :=
      div_nonneg zero_le_one
        (mul_pos (Real.sqrt_pos.mpr cfg.constC1_pos) cfg.one_sub_sqrt_gamma_pos).le
    have hscale_nn : 0 ≤ 2 * Real.sqrt (G ^ 2 + cfg.ε * d) / ((1 - cfg.β) * cfg.α * Real.sqrt T) :=
      div_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _))
        (mul_pos (mul_pos (sub_pos.mpr cfg.β_lt_one) cfg.α_pos)
          (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hT))).le
    have hstep1 : 2 * Real.sqrt (G ^ 2 + cfg.ε * d) / ((1 - cfg.β) * cfg.α * Real.sqrt T) *
          (f xInit - fStar + 1 / (Real.sqrt cfg.constC1 * (1 - Real.sqrt cfg.gamma)) *
            ((L * (2 - δg) * G ^ 2 / (cfg.ε * δg)) * (∑ t ∈ Finset.Icc 1 T, (s.alphaSeq t) ^ 2) +
              constC2 cfg d G * (∑ t ∈ Finset.Icc 1 T, (1 - s.thetaSeq t)) +
              (E ^ 2 / (2 * Real.sqrt cfg.ε)) * ∑ t ∈ Finset.Icc 1 T, s.alphaSeq t)) ≤
        2 * Real.sqrt (G ^ 2 + cfg.ε * d) / ((1 - cfg.β) * cfg.α * Real.sqrt T) *
          (f xInit - fStar + 1 / (Real.sqrt cfg.constC1 * (1 - Real.sqrt cfg.gamma)) *
            ((L * (2 - δg) * G ^ 2 * cfg.α ^ 2 / (cfg.ε * δg) + constC2 cfg d G * cfg.θ) *
                (∑ t ∈ Finset.Icc 1 T, (1 : ℝ) / t) +
              E * G * cfg.α * Real.sqrt T / (4 * Real.sqrt cfg.ε))) := by
      refine mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hfac_nn))
        hscale_nn
      rw [hα_sq, hθ_sum]
      linarith [show (L * (2 - δg) * G ^ 2 / (cfg.ε * δg)) *
            (cfg.α ^ 2 * ∑ t ∈ Finset.Icc 1 T, (1 : ℝ) / t) +
          constC2 cfg d G * (cfg.θ * ∑ t ∈ Finset.Icc 1 T, (1 : ℝ) / t) =
        (L * (2 - δg) * G ^ 2 * cfg.α ^ 2 / (cfg.ε * δg) + constC2 cfg d G * cfg.θ) *
          ∑ t ∈ Finset.Icc 1 T, (1 : ℝ) / t by ring]
    have hstep2 : 2 * Real.sqrt (G ^ 2 + cfg.ε * d) / ((1 - cfg.β) * cfg.α * Real.sqrt T) *
          (f xInit - fStar + 1 / (Real.sqrt cfg.constC1 * (1 - Real.sqrt cfg.gamma)) *
            ((L * (2 - δg) * G ^ 2 * cfg.α ^ 2 / (cfg.ε * δg) + constC2 cfg d G * cfg.θ) *
                (∑ t ∈ Finset.Icc 1 T, (1 : ℝ) / t) +
              E * G * cfg.α * Real.sqrt T / (4 * Real.sqrt cfg.ε))) =
        (constC8 cfg d G (f xInit) fStar +
            constC9 cfg d L G δg * ∑ t ∈ Finset.Icc 1 T, (1 : ℝ) / t) / Real.sqrt T +
          constC10 cfg d L G δx / 8 := by
      rw [constC8_def, constC9_def, constC3_def, constC10_def]
      dsimp only [E]
      field_simp [cfg.α_pos.ne', hsqT, h1mβ, hsC1, h1mγ, hsε]
      ring
    have hC10_nn : 0 ≤ constC10 cfg d L G δx := by
      rw [constC10_def]
      have := hf.nonneg
      have := cfg.constC1_pos; have := cfg.one_sub_sqrt_gamma_pos
      have := cfg.ε_pos; have := sub_pos.mpr cfg.β_lt_one; positivity
    linarith [hconv, hstep1, hstep2]

/-- **Corollary 3.3.1 (Constant-Learning-Rate Rate)** (`sample-acmsmall.tex:501-517, 1268-1286`):
under constant horizon parameters `α_t = α / √T` and `θ_t = 1 - θ / T` (`T ≥ 1`,
`θ' ≤ 1 - θ / T`) with additive weight quantization `‖x - Q_x x‖ ≤ δ_x`,
`𝔼[‖∇f(x̂_τ^T)‖^2] ≤ C_8' / √T + C_{10}'`. -/
theorem multiWorker_constLR_convergence {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m0) {d N : ℕ} [NeZero d] (hN : 0 < N)
    (cfg : AdamSchedule) (β_seq : ℕ → ℝ)
    (hβ0 : ∀ t ≥ 1, 0 ≤ β_seq t) (hβ1 : ∀ t ≥ 1, β_seq t ≤ cfg.β)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {L fStar : ℝ}
    (hf : TauCeti.HasLipschitzGrad L f (gradient f)) (hf_low : ∀ x, fStar ≤ f x)
    {Q_x : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {δx : ℝ}
    (hQx : IsAdditiveQuantizer Q_x δx) (hQx_m : Measurable Q_x)
    {Q_g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {δg : ℝ}
    (hQg : IsContractiveQuantizer Q_g δg) (hQg_m : Measurable Q_g)
    {G : ℝ} (hG : 0 ≤ G)
    (xInit : EuclideanSpace ℝ (Fin d))
    (g : Fin N → ℕ → Ω → EuclideanSpace ℝ (Fin d))
    {T : ℕ} (hT1 : 1 ≤ T) (hTθ : cfg.θ' ≤ 1 - cfg.θ / T)
    (hg_meas : ∀ i, ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ t] (g i t))
    (hg_bdd : ∀ i, ∀ t ∈ Finset.Icc 1 T, ∀ᵐ ω ∂μ, ‖g i t ω‖ ≤ G)
    (hg_unbiased : ∀ i, ∀ t ∈ Finset.Icc 1 T,
      μ[g i t | ℱ (t - 1)] =ᵐ[μ] fun ω ↦
        gradient f (multiBroadcastWeight (cfg.constSchedule T hT1 hTθ β_seq hβ0 hβ1)
          Q_x Q_g xInit (g · · ω) t)) :
    let s := cfg.constSchedule T hT1 hTθ β_seq hβ0 hβ1
    ∫ p, ‖gradient f (multiBroadcastWeight s Q_x Q_g xInit (g · · p.1) p.2)‖ ^ 2
        ∂(μ.prod (uniformIccMeasure T)) ≤
      constC8Prime cfg d L G δg (f xInit) fStar / Real.sqrt T +
        constC10Prime cfg d L G δx := by
  let s := cfg.constSchedule T hT1 hTθ β_seq hβ0 hβ1
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT1
  have hsqT : Real.sqrt T ≠ 0 := (Real.sqrt_pos.mpr hTpos).ne'
  have hgen := mwSumMultiWorkerMScheduleLe ℱ s xInit g hN hf hQx hQx_m hQg hQg_m hG
    hg_meas hg_bdd hg_unbiased
  have hα_sq : ∑ t ∈ Finset.Icc 1 T, (s.alphaSeq t) ^ 2 = cfg.α ^ 2 := by
    change ∑ _t ∈ Finset.Icc 1 T, (cfg.α / Real.sqrt T) ^ 2 = cfg.α ^ 2
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, div_pow,
      Real.sq_sqrt hTpos.le]
    field_simp [hTpos.ne']
  have hθ_sum : ∑ t ∈ Finset.Icc 1 T, (1 - s.thetaSeq t) = cfg.θ := by
    change ∑ _t ∈ Finset.Icc 1 T, (1 - (1 - cfg.θ / T)) = cfg.θ
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, sub_sub_cancel]
    field_simp [hTpos.ne']
  have hα_sum : ∑ t ∈ Finset.Icc 1 T, s.alphaSeq t = cfg.α * Real.sqrt T := by
    change ∑ _t ∈ Finset.Icc 1 T, (cfg.α / Real.sqrt T) = cfg.α * Real.sqrt T
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    have hmul : (T : ℝ) / Real.sqrt T = Real.sqrt T := by
      rw [div_eq_iff hsqT, Real.mul_self_sqrt hTpos.le]
    calc (T : ℝ) * (cfg.α / Real.sqrt T) = cfg.α * ((T : ℝ) / Real.sqrt T) := by ring
      _ = cfg.α * Real.sqrt T := by rw [hmul]
  rw [hα_sq, hθ_sum, hα_sum] at hgen
  have hmain := multiWorker_grad_sq_le_of_sum_M_le ℱ hN s hf hf_low hQx hQx_m hQg hQg_m hG
    xInit g hT1 le_rfl hg_meas hg_bdd hgen
  refine hmain.trans (le_of_eq ?_)
  rw [constC8Prime_def, constC3_def, constC10Prime_def]
  have h1mβ : 1 - cfg.β ≠ 0 := (sub_pos.mpr cfg.β_lt_one).ne'
  have hsC1 : Real.sqrt cfg.constC1 ≠ 0 := (Real.sqrt_pos.mpr cfg.constC1_pos).ne'
  have h1mγ : 1 - Real.sqrt cfg.gamma ≠ 0 := cfg.one_sub_sqrt_gamma_pos.ne'
  have hsε : Real.sqrt cfg.ε ≠ 0 := (Real.sqrt_pos.mpr cfg.ε_pos).ne'
  field_simp [cfg.α_pos.ne', hsqT, h1mβ, hsC1, h1mγ, hsε]
  ring

/-- **Corollary 3.3.1 (Sample Complexity)** (`sample-acmsmall.tex:501-517, 1268-1286`): for any
precision `ξ > 0` and iteration budget `T = O(1 / ξ^2)` above the explicit threshold, the
constant-learning-rate parameter-server Quantized Adam algorithm under additive weight
quantization achieves `𝔼[‖∇f(x̂_τ^T)‖^2] ≤ C_{10}' + ξ`. -/
theorem multiWorker_sample_complexity {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m0) {d N : ℕ} [NeZero d] (hN : 0 < N)
    (cfg : AdamSchedule) (β_seq : ℕ → ℝ)
    (hβ0 : ∀ t ≥ 1, 0 ≤ β_seq t) (hβ1 : ∀ t ≥ 1, β_seq t ≤ cfg.β)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {L fStar : ℝ}
    (hf : TauCeti.HasLipschitzGrad L f (gradient f)) (hf_low : ∀ x, fStar ≤ f x)
    {Q_x : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {δx : ℝ}
    (hQx : IsAdditiveQuantizer Q_x δx) (hQx_m : Measurable Q_x)
    {Q_g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {δg : ℝ}
    (hQg : IsContractiveQuantizer Q_g δg) (hQg_m : Measurable Q_g)
    {G : ℝ} (hG : 0 ≤ G)
    (xInit : EuclideanSpace ℝ (Fin d))
    (g : Fin N → ℕ → Ω → EuclideanSpace ℝ (Fin d))
    {ξ : ℝ} (hξ : 0 < ξ) {T : ℕ}
    (hT : max 1 (max ⌈cfg.θ / (1 - cfg.θ')⌉₊
      ⌈(constC8Prime cfg d L G δg (f xInit) fStar / ξ) ^ 2⌉₊) ≤ T)
    (hg_meas : ∀ i, ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ t] (g i t))
    (hg_bdd : ∀ i, ∀ t ∈ Finset.Icc 1 T, ∀ᵐ ω ∂μ, ‖g i t ω‖ ≤ G) :
    ∃ (hT1 : 1 ≤ T) (hTθ : cfg.θ' ≤ 1 - cfg.θ / T),
      let s := cfg.constSchedule T hT1 hTθ β_seq hβ0 hβ1
      (∀ i, ∀ t ∈ Finset.Icc 1 T,
        μ[g i t | ℱ (t - 1)] =ᵐ[μ] fun ω ↦
          gradient f (multiBroadcastWeight s Q_x Q_g xInit (g · · ω) t)) →
      ∫ p, ‖gradient f (multiBroadcastWeight s Q_x Q_g xInit (g · · p.1) p.2)‖ ^ 2
          ∂(μ.prod (uniformIccMeasure T)) ≤
        constC10Prime cfg d L G δx + ξ := by
  have hT1 : 1 ≤ T := (le_max_left _ _).trans hT
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT1
  have hmax2 : max ⌈cfg.θ / (1 - cfg.θ')⌉₊
      ⌈(constC8Prime cfg d L G δg (f xInit) fStar / ξ) ^ 2⌉₊ ≤ T := (le_max_right _ _).trans hT
  have hTθ : cfg.θ' ≤ 1 - cfg.θ / T := by
    have h1mθ' : 0 < 1 - cfg.θ' := sub_pos.mpr cfg.θ'_lt_one
    have hceil : cfg.θ / (1 - cfg.θ') ≤ (T : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_left _ _).trans hmax2)
    rw [div_le_iff₀ h1mθ'] at hceil
    rw [le_sub_comm, div_le_iff₀ hTpos]
    linarith
  refine ⟨hT1, hTθ, fun hg_unbiased ↦ ?_⟩
  have hconv := multiWorker_constLR_convergence ℱ hN cfg β_seq hβ0 hβ1 hf hf_low hQx hQx_m
    hQg hQg_m hG xInit g hT1 hTθ hg_meas hg_bdd hg_unbiased
  have hsqT_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hTpos
  have hC8_le : constC8Prime cfg d L G δg (f xInit) fStar / Real.sqrt T ≤ ξ := by
    set C8' := constC8Prime cfg d L G δg (f xInit) fStar
    rcases le_or_gt C8' 0 with hle | hgt
    · exact (div_nonpos_of_nonpos_of_nonneg hle hsqT_pos.le).trans hξ.le
    · have hceil : (C8' / ξ) ^ 2 ≤ (T : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hmax2)
      have hsq := Real.sqrt_le_sqrt hceil
      rw [Real.sqrt_sq (div_pos hgt hξ).le, div_le_iff₀ hξ] at hsq
      rw [div_le_iff₀ hsqT_pos]
      linarith
  linarith

end Papers.arxiv_2004_14180
