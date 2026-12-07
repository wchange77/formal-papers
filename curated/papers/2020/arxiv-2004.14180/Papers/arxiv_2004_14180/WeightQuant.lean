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

public import Papers.arxiv_2004_14180.StochasticDescent

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-!
# Convergence of Weight-Quantized Adam (Lemma 4.8, Theorem 3.2, Corollary 3.2.1)

Single-machine weight-quantized Adam convergence analysis (`Q_g = id`, additive weight quantizer
`Q_x` with parameter `δ_x ≥ 0` satisfying `‖x - Q_x x‖ ≤ δ_x`) for "Quantized Adam with Error
Feedback" (`arXiv:2004.14180v2`):

- `Papers.arxiv_2004_14180.weightQuantM`: auxiliary sequence `M_t` from Notation 2
  (`sample-acmsmall.tex:965, 1018, 1049`).
- `Papers.arxiv_2004_14180.sum_weightQuantM_le`: potential-sum bound Lemma 4.8
  (`sample-acmsmall.tex:985-1038`).
- `Papers.arxiv_2004_14180.weightQuant_convergence`: nonconvex convergence rate Theorem 3.2
  (`sample-acmsmall.tex:398-409, 1040-1073`).
- `Papers.arxiv_2004_14180.weightQuant_constLR_convergence` and
  `Papers.arxiv_2004_14180.weightQuant_sample_complexity`: constant-learning-rate convergence
  bound and `O(1 / ξ^2)` iteration complexity up to quantization neighborhood `C_7'`
  (Corollary 3.2.1, `sample-acmsmall.tex:413-428, 1077-1096`).

## Source correspondence

- `sample-acmsmall.tex` (arXiv:2004.14180v2) Section 3.1.2 (`L394-432`), Theorem 3.2 (`L398-409`),
  Corollary 3.2.1 (`L413-428`), Section 4.2 (`L960-1096`): Notation 2 (`L963-966`), Lemma 4.8
  (`L985-1038`), Proof of Theorem 3.2 (`L1040-1073`), Proof of Corollary 3.2.1 (`L1077-1096`).

## Formalization notes

- Notation 2 (`sample-acmsmall.tex:965`) omits the factor `δ_x` in `2 L ‖Δ_t‖`, whereas the
  derivation of Lemma 4.8 (`L1018`) and the proof of Theorem 3.2 (`L1049`) use `2 L δ_x ‖Δ_t‖`;
  `weightQuantM` uses `2 * L * δx * ‖Δ_t‖`.
-/

public section

noncomputable section

namespace Papers.arxiv_2004_14180

open MeasureTheory InnerProductSpace

/-! ### Auxiliary Potential `M_t` (Notation 2) -/

/-- Auxiliary potential sequence `M_t` for weight-quantized Adam (Notation 2,
`sample-acmsmall.tex:965, 1018, 1049`): `0` at `t = 0`, and
`𝔼[⟪∇f(Q_x(x_t)), Δ_t⟫ + L ‖Δ_t‖^2 + 2 L δ_x ‖Δ_t‖]` for `t ≥ 1`. -/
def weightQuantM {Ω : Type*} {m0 : MeasurableSpace Ω} (μ : Measure Ω)
    {d : ℕ} {cfg : AdamSchedule} (s : StepSchedule cfg)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ)
    (Q_x : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (δx : ℝ)
    (xInit : EuclideanSpace ℝ (Fin d)) (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) : ℕ → ℝ
  | 0 => 0
  | t + 1 =>
      ∫ ω, (⟪gradient f (Q_x (singleAdamIterate s id xInit (g · ω) (t + 1))),
          adamDelta s (g · ω) (t + 1)⟫_ℝ +
        L * ‖adamDelta s (g · ω) (t + 1)‖ ^ 2 +
        2 * L * δx * ‖adamDelta s (g · ω) (t + 1)‖) ∂μ

@[simp]
theorem weightQuantM_zero {Ω : Type*} {m0 : MeasurableSpace Ω} (μ : Measure Ω)
    {d : ℕ} {cfg : AdamSchedule} (s : StepSchedule cfg)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ)
    (Q_x : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (δx : ℝ)
    (xInit : EuclideanSpace ℝ (Fin d)) (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) :
    weightQuantM μ s f L Q_x δx xInit g 0 = 0 := by rfl

theorem weightQuantM_of_ge_one {Ω : Type*} {m0 : MeasurableSpace Ω} (μ : Measure Ω)
    {d : ℕ} {cfg : AdamSchedule} (s : StepSchedule cfg)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ)
    (Q_x : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (δx : ℝ)
    (xInit : EuclideanSpace ℝ (Fin d)) (g : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    {t : ℕ} (ht : 1 ≤ t) :
    weightQuantM μ s f L Q_x δx xInit g t =
      ∫ ω, (⟪gradient f (Q_x (singleAdamIterate s id xInit (g · ω) t)),
          adamDelta s (g · ω) t⟫_ℝ +
        L * ‖adamDelta s (g · ω) t‖ ^ 2 +
        2 * L * δx * ‖adamDelta s (g · ω) t‖) ∂μ := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rfl

/-! ### Measurability, Integrability, and Pointwise Smoothness Helpers -/

private theorem continuous_gradient_of_hasLipschitzGrad {d : ℕ} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : TauCeti.HasLipschitzGrad L f (gradient f)) :
    Continuous (gradient f) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε / (|L| + 1), div_pos hε (by positivity), fun y hy ↦ ?_⟩
  rw [dist_eq_norm] at hy ⊢
  have hlip := (hf.lipschitz y x).trans
    (mul_le_mul_of_nonneg_right (le_abs_self L) (norm_nonneg _))
  have hlt : (|L| + 1) * ‖y - x‖ < ε := by
    rwa [lt_div_iff₀ (by positivity : (0 : ℝ) < |L| + 1), mul_comm] at hy
  linarith [norm_nonneg (y - x)]

private theorem stronglyMeasurable_gradQx {Ω : Type*} {m0 : MeasurableSpace Ω}
    (ℱ : Filtration ℕ m0) {d : ℕ} {cfg : AdamSchedule} (s : StepSchedule cfg)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ} (hf : TauCeti.HasLipschitzGrad L f (gradient f))
    {Q_x : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hQx_m : Measurable Q_x)
    (xInit : EuclideanSpace ℝ (Fin d)) (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) {T : ℕ}
    (hg_meas : ∀ i ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ i] (g i))
    {t : ℕ} (ht : t ≤ T + 1) :
    StronglyMeasurable[ℱ (t - 1)]
      (fun ω ↦ gradient f (Q_x (singleAdamIterate s id xInit (g · ω) t))) := by
  have hx := stronglyMeasurable_singleAdamIterate ℱ s measurable_id xInit g hg_meas ht
  have hq : StronglyMeasurable[ℱ (t - 1)]
      (fun ω ↦ Q_x (singleAdamIterate s id xInit (g · ω) t)) :=
    (hQx_m.comp hx.measurable).stronglyMeasurable
  exact (continuous_gradient_of_hasLipschitzGrad hf).comp_stronglyMeasurable hq

private theorem ae_bdd_gradQx {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    (ℱ : Filtration ℕ m0)
    {d : ℕ} {cfg : AdamSchedule} (s : StepSchedule cfg)
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (Q_x : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (xInit : EuclideanSpace ℝ (Fin d)) (g : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    {T : ℕ} {G : ℝ}
    (hg_bdd : ∀ i ∈ Finset.Icc 1 T, ∀ᵐ ω ∂μ, ‖g i ω‖ ≤ G)
    (hg_unbiased : ∀ i ∈ Finset.Icc 1 T,
      μ[g i | ℱ (i - 1)] =ᵐ[μ]
        fun ω ↦ gradient f (Q_x (singleAdamIterate s id xInit (g · ω) i)))
    {t : ℕ} (ht : t ∈ Finset.Icc 1 T) :
    ∀ᵐ ω ∂μ, ‖gradient f (Q_x (singleAdamIterate s id xInit (g · ω) t))‖ ≤ G := by
  have hce : ∀ᵐ ω ∂μ, ‖(μ[g t | ℱ (t - 1)]) ω‖ ≤ G :=
    ae_bdd_norm_condExp_of_ae_bdd_norm (hg_bdd t ht)
  filter_upwards [hg_unbiased t ht, hce] with ω h1 h2
  rwa [← h1]

private theorem integrable_inner_of_bdd {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d : ℕ} {u v : Ω → EuclideanSpace ℝ (Fin d)}
    (hu : StronglyMeasurable u) (hv : StronglyMeasurable v)
    {Bu Bv : ℝ} (hBu : 0 ≤ Bu)
    (hu_bdd : ∀ᵐ ω ∂μ, ‖u ω‖ ≤ Bu) (hv_bdd : ∀ᵐ ω ∂μ, ‖v ω‖ ≤ Bv) :
    Integrable (fun ω ↦ ⟪u ω, v ω⟫_ℝ) μ := by
  refine Integrable.of_bound (hu.inner hv).aestronglyMeasurable (Bu * Bv) ?_
  filter_upwards [hu_bdd, hv_bdd] with ω huω hvω
  rw [Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul huω hvω (norm_nonneg _) hBu)

private theorem integrable_norm_adamDelta {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m0)
    {d : ℕ} {cfg : AdamSchedule} (s : StepSchedule cfg)
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) {T : ℕ}
    (hg_meas : ∀ i ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ i] (g i))
    {G : ℝ} (hG : 0 ≤ G) (hg_bdd : ∀ i ∈ Finset.Icc 1 T, ∀ᵐ ω ∂μ, ‖g i ω‖ ≤ G)
    {t : ℕ} (ht : t ∈ Finset.Icc 1 T) :
    Integrable (fun ω ↦ ‖adamDelta s (g · ω) t‖) μ ∧
      Integrable (fun ω ↦ ‖adamDelta s (g · ω) t‖ ^ 2) μ := by
  have htT : t ≤ T := (Finset.mem_Icc.mp ht).2
  have hsm : StronglyMeasurable (fun ω ↦ ‖adamDelta s (g · ω) t‖) :=
    ((stronglyMeasurable_adamDelta ℱ s g hg_meas htT).mono (ℱ.le t)).norm
  have hall : ∀ᵐ ω ∂μ, ∀ i ∈ Finset.Icc 1 T, ‖g i ω‖ ≤ G :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr hg_bdd
  constructor
  · refine Integrable.of_bound hsm.aestronglyMeasurable
      (G * s.alphaSeq t / Real.sqrt cfg.ε) ?_
    filter_upwards [hall] with ω hω
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact norm_adamDelta_le s (g · ω) hG hω ht
  · refine Integrable.of_bound (hsm.pow 2).aestronglyMeasurable
      (G ^ 2 * (s.alphaSeq t) ^ 2 / cfg.ε) ?_
    filter_upwards [hall] with ω hω
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact norm_adamDelta_sq_le s (g · ω) hG hω ht

private theorem integrable_f_singleAdamIterate {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m0)
    {d : ℕ} {cfg : AdamSchedule} (s : StepSchedule cfg)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ} (hf : TauCeti.HasLipschitzGrad L f (gradient f))
    (xInit : EuclideanSpace ℝ (Fin d)) (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) {T : ℕ}
    (hg_meas : ∀ i ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ i] (g i))
    {G : ℝ} (hG : 0 ≤ G) (hg_bdd : ∀ i ∈ Finset.Icc 1 T, ∀ᵐ ω ∂μ, ‖g i ω‖ ≤ G)
    {t : ℕ} (ht : t ≤ T + 1) :
    Integrable (fun ω ↦ f (singleAdamIterate s id xInit (g · ω) t)) μ := by
  have hf_cont : Continuous f := (hasLipschitzGrad_gradient_iff.mp hf).2.1.continuous
  have hx_sm := (stronglyMeasurable_singleAdamIterate ℱ s measurable_id xInit g hg_meas ht).mono
    (ℱ.le (t - 1))
  obtain ⟨B, hB0, _, hxB⟩ := ae_bdd_singleAdam s isContractiveQuantizer_id xInit g hG hg_bdd t ht
  have hL0 : 0 ≤ L := (hasLipschitzGrad_gradient_iff.mp hf).1
  refine Integrable.of_bound (hf_cont.comp_stronglyMeasurable hx_sm).aestronglyMeasurable
    (|f 0| + ‖gradient f 0‖ * B + L / 2 * B ^ 2) ?_
  filter_upwards [hxB] with ω hω
  rw [Real.norm_eq_abs]
  have hq := abs_apply_le_of_hasLipschitzGrad hf (singleAdamIterate s id xInit (g · ω) t)
  have h1 : ‖gradient f 0‖ * ‖singleAdamIterate s id xInit (g · ω) t‖ ≤ ‖gradient f 0‖ * B :=
    mul_le_mul_of_nonneg_left hω (norm_nonneg _)
  have h2 : L / 2 * ‖singleAdamIterate s id xInit (g · ω) t‖ ^ 2 ≤ L / 2 * B ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hω 2) (by positivity)
  linarith [hB0]

/-! ### Potential Sum Bound (Lemma 4.8) -/

/-- Schedule-generic bound on `∑_{t=1}^T M_t` shared by Lemma 4.8 and Corollary 3.2.1. -/
private theorem sum_weightQuantM_schedule_le {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m0)
    {d : ℕ} {cfg : AdamSchedule} (s : StepSchedule cfg)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ} (hf : TauCeti.HasLipschitzGrad L f (gradient f))
    {Q_x : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {δx : ℝ}
    (hQx : IsAdditiveQuantizer Q_x δx) (hQx_m : Measurable Q_x)
    (xInit : EuclideanSpace ℝ (Fin d)) (g : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (T : ℕ) {G : ℝ} (hG : 0 ≤ G)
    (hg_meas : ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ t] (g t))
    (hg_bdd : ∀ t ∈ Finset.Icc 1 T, ∀ᵐ ω ∂μ, ‖g t ω‖ ≤ G)
    (hg_unbiased : ∀ t ∈ Finset.Icc 1 T,
      μ[g t | ℱ (t - 1)] =ᵐ[μ]
        fun ω ↦ gradient f (Q_x (singleAdamIterate s id xInit (g · ω) t))) :
    ∑ t ∈ Finset.Icc 1 T, weightQuantM μ s f L Q_x δx xInit g t ≤
      1 / (Real.sqrt cfg.constC1 * (1 - Real.sqrt cfg.gamma)) *
        (L * (∫ ω, ∑ t ∈ Finset.Icc 1 T, ‖adamDelta s (g · ω) t‖ ^ 2 ∂μ) +
          2 * L * δx * (∫ ω, ∑ t ∈ Finset.Icc 1 T, ‖adamDelta s (g · ω) t‖ ∂μ) +
          constC2 cfg d G * ∑ t ∈ Finset.Icc 1 T, (1 - s.thetaSeq t)) -
      ((1 - cfg.β) / 2) *
        ∑ t ∈ Finset.Icc 1 T, ∫ ω, weightedSqNorm (condEtaHat μ ℱ s g t ω)
          (gradient f (Q_x (singleAdamIterate s id xInit (g · ω) t))) ∂μ := by
  rcases Nat.eq_zero_or_pos T with rfl | hTpos
  · simp
  have hL0 : 0 ≤ L := (hasLipschitzGrad_gradient_iff.mp hf).1
  have hδx0 : 0 ≤ δx := hQx.nonneg
  have hall : ∀ᵐ ω ∂μ, ∀ i ∈ Finset.Icc 1 T, ‖g i ω‖ ≤ G :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr hg_bdd
  let z : ℕ → Ω → EuclideanSpace ℝ (Fin d) :=
    fun t ω ↦ gradient f (Q_x (singleAdamIterate s id xInit (g · ω) t))
  let Nseq : ℕ → ℝ := fun t ↦
    L * (∫ ω, ‖adamDelta s (g · ω) t‖ ^ 2 ∂μ) +
      2 * L * δx * (∫ ω, ‖adamDelta s (g · ω) t‖ ∂μ) +
      constC2 cfg d G * (1 - s.thetaSeq t)
  let Rseq : ℕ → ℝ := fun t ↦
    ((1 - cfg.β) / 2) * ∫ ω, weightedSqNorm (condEtaHat μ ℱ s g t ω) (z t ω) ∂μ
  have hstep : ∀ t ∈ Finset.Icc 1 T,
      weightQuantM μ s f L Q_x δx xInit g t ≤
        stepRatio s t * weightQuantM μ s f L Q_x δx xInit g (t - 1) + Nseq t - Rseq t := by
    intro t ht
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have htT : t ≤ T := (Finset.mem_Icc.mp ht).2
    have hz_sm : StronglyMeasurable[ℱ (t - 1)] (z t) :=
      stronglyMeasurable_gradQx ℱ s hf hQx_m xInit g hg_meas (by omega)
    have hz_sm0 : StronglyMeasurable (z t) := hz_sm.mono (ℱ.le (t - 1))
    have hz_bdd : ∀ᵐ ω ∂μ, ‖z t ω‖ ≤ G :=
      ae_bdd_gradQx ℱ s f Q_x xInit g hg_bdd hg_unbiased ht
    have hΔt_sm : StronglyMeasurable (fun ω ↦ adamDelta s (g · ω) t) :=
      (stronglyMeasurable_adamDelta ℱ s g hg_meas htT).mono (ℱ.le t)
    have hΔt_bdd : ∀ᵐ ω ∂μ, ‖adamDelta s (g · ω) t‖ ≤ G * s.alphaSeq t / Real.sqrt cfg.ε := by
      filter_upwards [hall] with ω hω
      exact norm_adamDelta_le s (g · ω) hG hω ht
    have hint_cur : Integrable (fun ω ↦ ⟪z t ω, adamDelta s (g · ω) t⟫_ℝ) μ :=
      integrable_inner_of_bdd hz_sm0 hΔt_sm hG hz_bdd hΔt_bdd
    have ⟨hint_n1, hint_n2⟩ := integrable_norm_adamDelta ℱ s g hg_meas hG hg_bdd ht
    have hdesc := expected_inner_adamDelta_diff_le ℱ s g hg_meas hG hg_bdd ht hz_sm
      (hg_unbiased t ht)
    have hinner_bound : ∫ ω, ⟪z t ω, adamDelta s (g · ω) t⟫_ℝ ∂μ ≤
        stepRatio s t * weightQuantM μ s f L Q_x δx xInit g (t - 1) +
          (-((1 - cfg.β) / 2) * ∫ ω, weightedSqNorm (condEtaHat μ ℱ s g t ω) (z t ω) ∂μ +
            constC2 cfg d G * (1 - s.thetaSeq t)) := by
      rcases le_or_gt t 1 with htle1 | htgt1
      · have ht_eq : t = 1 := le_antisymm htle1 ht1
        subst ht_eq
        have hr1 : stepRatio s 1 = 0 := by simp [stepRatio_def]
        simpa [hr1, z] using hdesc
      · have htm1_1 : 1 ≤ t - 1 := by omega
        have htm1 : t - 1 ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨htm1_1, by omega⟩
        have hΔprev_sm : StronglyMeasurable (fun ω ↦ adamDelta s (g · ω) (t - 1)) :=
          (stronglyMeasurable_adamDelta ℱ s g hg_meas (t := t - 1) (by omega)).mono
            (ℱ.le (t - 1))
        have hΔm1_bdd : ∀ᵐ ω ∂μ,
            ‖adamDelta s (g · ω) (t - 1)‖ ≤ G * s.alphaSeq (t - 1) / Real.sqrt cfg.ε := by
          filter_upwards [hall] with ω hω
          exact norm_adamDelta_le s (g · ω) hG hω htm1
        have hint_prev : Integrable
            (fun ω ↦ stepRatio s t * ⟪z t ω, adamDelta s (g · ω) (t - 1)⟫_ℝ) μ :=
          (integrable_inner_of_bdd hz_sm0 hΔprev_sm hG hz_bdd hΔm1_bdd).const_mul _
        have hint_diff : Integrable
            (fun ω ↦ ⟪z t ω,
              adamDelta s (g · ω) t - stepRatio s t • adamDelta s (g · ω) (t - 1)⟫_ℝ) μ := by
          have heq : (fun ω ↦ ⟪z t ω,
              adamDelta s (g · ω) t - stepRatio s t • adamDelta s (g · ω) (t - 1)⟫_ℝ) =
              fun ω ↦ ⟪z t ω, adamDelta s (g · ω) t⟫_ℝ -
                stepRatio s t * ⟪z t ω, adamDelta s (g · ω) (t - 1)⟫_ℝ := by
            ext ω
            rw [inner_sub_right, inner_smul_right]
          rw [heq]
          exact hint_cur.sub hint_prev
        have hsplit_int : ∫ ω, ⟪z t ω, adamDelta s (g · ω) t⟫_ℝ ∂μ =
            stepRatio s t * (∫ ω, ⟪z t ω, adamDelta s (g · ω) (t - 1)⟫_ℝ ∂μ) +
              ∫ ω, ⟪z t ω,
                adamDelta s (g · ω) t - stepRatio s t • adamDelta s (g · ω) (t - 1)⟫_ℝ ∂μ := by
          have hfn : (fun ω ↦ ⟪z t ω, adamDelta s (g · ω) t⟫_ℝ) =
              fun ω ↦ stepRatio s t * ⟪z t ω, adamDelta s (g · ω) (t - 1)⟫_ℝ +
                ⟪z t ω, adamDelta s (g · ω) t -
                  stepRatio s t • adamDelta s (g · ω) (t - 1)⟫_ℝ := by
            ext ω
            rw [inner_sub_right, inner_smul_right]
            ring
          rw [hfn, integral_add hint_prev hint_diff, integral_const_mul]
        have hzprev_sm0 : StronglyMeasurable (z (t - 1)) :=
          (stronglyMeasurable_gradQx ℱ s hf hQx_m xInit g hg_meas (t := t - 1) (by omega)).mono
            (ℱ.le (t - 1 - 1))
        have hzprev_bdd : ∀ᵐ ω ∂μ, ‖z (t - 1) ω‖ ≤ G :=
          ae_bdd_gradQx ℱ s f Q_x xInit g hg_bdd hg_unbiased htm1
        have hint_zprev : Integrable (fun ω ↦ ⟪z (t - 1) ω, adamDelta s (g · ω) (t - 1)⟫_ℝ) μ :=
          integrable_inner_of_bdd hzprev_sm0 hΔprev_sm hG hzprev_bdd hΔm1_bdd
        have ⟨hint_m1_1, hint_m1_2⟩ := integrable_norm_adamDelta ℱ s g hg_meas hG hg_bdd htm1
        have hint_Mprev : Integrable (fun ω ↦
            ⟪z (t - 1) ω, adamDelta s (g · ω) (t - 1)⟫_ℝ +
              L * ‖adamDelta s (g · ω) (t - 1)‖ ^ 2 +
              2 * L * δx * ‖adamDelta s (g · ω) (t - 1)‖) μ :=
          (hint_zprev.add (hint_m1_2.const_mul L)).add (hint_m1_1.const_mul _)
        have hprev_le : ∫ ω, ⟪z t ω, adamDelta s (g · ω) (t - 1)⟫_ℝ ∂μ ≤
            weightQuantM μ s f L Q_x δx xInit g (t - 1) := by
          rw [weightQuantM_of_ge_one μ s f L Q_x δx xInit g htm1_1]
          refine integral_mono
            (integrable_inner_of_bdd hz_sm0 hΔprev_sm hG hz_bdd hΔm1_bdd) hint_Mprev fun ω ↦ ?_
          set xt := singleAdamIterate s id xInit (g · ω) t
          set xm1 := singleAdamIterate s id xInit (g · ω) (t - 1)
          set Δm1 := adamDelta s (g · ω) (t - 1)
          have hstep_x : xt = xm1 + Δm1 := by
            have h1 := singleAdamIterate_id_succ_of_ge_one s xInit (g · ω) htm1_1
            rwa [Nat.sub_add_cancel ht1] at h1
          have hqx_diff : ‖Q_x xt - Q_x xm1‖ ≤ ‖Δm1‖ + 2 * δx := by
            have htri : ‖Q_x xt - Q_x xm1‖ ≤
                ‖xt - Q_x xt‖ + (‖xt - xm1‖ + ‖xm1 - Q_x xm1‖) := by
              calc ‖Q_x xt - Q_x xm1‖
                  = ‖-(xt - Q_x xt) + ((xt - xm1) + (xm1 - Q_x xm1))‖ := by abel_nf
                _ ≤ ‖-(xt - Q_x xt)‖ + ‖(xt - xm1) + (xm1 - Q_x xm1)‖ := norm_add_le _ _
                _ ≤ ‖xt - Q_x xt‖ + (‖xt - xm1‖ + ‖xm1 - Q_x xm1‖) := by
                    rw [norm_neg]; exact add_le_add le_rfl (norm_add_le _ _)
            have hc1 : ‖xt - Q_x xt‖ ≤ δx := hQx.norm_sub_le xt
            have hc2 : ‖xm1 - Q_x xm1‖ ≤ δx := hQx.norm_sub_le xm1
            have hdx : xt - xm1 = Δm1 := by rw [hstep_x]; abel
            rw [hdx] at htri
            linarith
          have hcs : ⟪z t ω - z (t - 1) ω, Δm1⟫_ℝ ≤
              L * ‖Δm1‖ ^ 2 + 2 * L * δx * ‖Δm1‖ := by
            calc ⟪z t ω - z (t - 1) ω, Δm1⟫_ℝ
                ≤ ‖z t ω - z (t - 1) ω‖ * ‖Δm1‖ := real_inner_le_norm _ _
              _ ≤ (L * ‖Q_x xt - Q_x xm1‖) * ‖Δm1‖ :=
                  mul_le_mul_of_nonneg_right (hf.lipschitz (Q_x xt) (Q_x xm1)) (norm_nonneg _)
              _ ≤ (L * (‖Δm1‖ + 2 * δx)) * ‖Δm1‖ :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hqx_diff hL0) (norm_nonneg _)
              _ = L * ‖Δm1‖ ^ 2 + 2 * L * δx * ‖Δm1‖ := by ring
          have hdecomp : ⟪z t ω, Δm1⟫_ℝ = ⟪z (t - 1) ω, Δm1⟫_ℝ + ⟪z t ω - z (t - 1) ω, Δm1⟫_ℝ := by
            rw [inner_sub_left]; ring
          linarith
        rw [hsplit_int]
        exact add_le_add (mul_le_mul_of_nonneg_left hprev_le (stepRatio_nonneg s t)) hdesc
    have hMt_eq : weightQuantM μ s f L Q_x δx xInit g t =
        (∫ ω, ⟪z t ω, adamDelta s (g · ω) t⟫_ℝ ∂μ) +
          L * (∫ ω, ‖adamDelta s (g · ω) t‖ ^ 2 ∂μ) +
          2 * L * δx * (∫ ω, ‖adamDelta s (g · ω) t‖ ∂μ) := by
      rw [weightQuantM_of_ge_one μ s f L Q_x δx xInit g ht1]
      have hi12 : Integrable
          (fun ω ↦ ⟪z t ω, adamDelta s (g · ω) t⟫_ℝ + L * ‖adamDelta s (g · ω) t‖ ^ 2) μ :=
        hint_cur.add (hint_n2.const_mul L)
      have hi3 : Integrable
          (fun ω ↦ 2 * L * δx * ‖adamDelta s (g · ω) t‖) μ :=
        hint_n1.const_mul _
      rw [integral_add hi12 hi3, integral_add hint_cur (hint_n2.const_mul L),
        integral_const_mul, integral_const_mul]
    rw [hMt_eq]
    simp only [Nseq, Rseq]
    linarith
  let M' : ℕ → ℝ := fun t ↦
    if t ∈ Finset.Icc 1 T then weightQuantM μ s f L Q_x δx xInit g t else 0
  let N' : ℕ → ℝ := fun t ↦
    if t ∈ Finset.Icc 1 T then Nseq t else stepRatio s t * |M' (t - 1)|
  let R' : ℕ → ℝ := fun t ↦ if t ∈ Finset.Icc 1 T then Rseq t else 0
  have hM'0 : M' 0 = 0 := by simp [M']
  have hN'_nn : ∀ t ≥ 1, 0 ≤ N' t := by
    intro t ht1
    dsimp only [N']
    split_ifs with hmem
    · simp only [Nseq]
      have h1 : 0 ≤ ∫ ω, ‖adamDelta s (g · ω) t‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
      have h2 : 0 ≤ ∫ ω, ‖adamDelta s (g · ω) t‖ ∂μ := integral_nonneg fun _ ↦ norm_nonneg _
      have h3 : 0 ≤ constC2 cfg d G * (1 - s.thetaSeq t) :=
        mul_nonneg (constC2_nonneg cfg d hG) (s.one_sub_thetaSeq_pos ht1).le
      positivity
    · exact mul_nonneg (stepRatio_nonneg s t) (abs_nonneg _)
  have hR'_nn : ∀ t ≥ 1, 0 ≤ R' t := by
    intro t ht1
    dsimp only [R']
    split_ifs with hmem
    · simp only [Rseq]
      have h1mb : 0 ≤ (1 - cfg.β) / 2 := div_nonneg (sub_pos.mpr cfg.β_lt_one).le (by norm_num)
      refine mul_nonneg h1mb (integral_nonneg fun ω ↦ ?_)
      exact weightedSqNorm_nonneg (condEtaHat_nonneg μ ℱ s g ht1 ω) _
    · exact le_rfl
  have hrec' : ∀ t ≥ 1, M' t ≤ stepRatio s t * M' (t - 1) + N' t - R' t := by
    intro t ht1
    by_cases hmem : t ∈ Finset.Icc 1 T
    · have hMt : M' t = weightQuantM μ s f L Q_x δx xInit g t :=
        ite_eq_left_iff.mpr fun h ↦ (h hmem).elim
      have hNt : N' t = Nseq t := ite_eq_left_iff.mpr fun h ↦ (h hmem).elim
      have hRt : R' t = Rseq t := ite_eq_left_iff.mpr fun h ↦ (h hmem).elim
      rw [hMt, hNt, hRt]
      rcases le_or_gt t 1 with htle1 | htgt1
      · have ht_eq : t = 1 := le_antisymm htle1 ht1
        subst ht_eq
        simpa [stepRatio_def] using hstep 1 hmem
      · have htm1 : t - 1 ∈ Finset.Icc 1 T :=
          Finset.mem_Icc.mpr ⟨by omega, by have := (Finset.mem_Icc.mp hmem).2; omega⟩
        have hMm1 : M' (t - 1) = weightQuantM μ s f L Q_x δx xInit g (t - 1) :=
          ite_eq_left_iff.mpr fun h ↦ (h htm1).elim
        rw [hMm1]
        exact hstep t hmem
    · have hMt : M' t = 0 := ite_eq_right_iff.mpr fun h ↦ (hmem h).elim
      have hNt : N' t = stepRatio s t * |M' (t - 1)| :=
        ite_eq_right_iff.mpr fun h ↦ (hmem h).elim
      have hRt : R' t = 0 := ite_eq_right_iff.mpr fun h ↦ (hmem h).elim
      rw [hMt, hNt, hRt]
      have hsum_nn : 0 ≤ M' (t - 1) + |M' (t - 1)| := by linarith [neg_le_abs (M' (t - 1))]
      have hr_nn : 0 ≤ stepRatio s t := stepRatio_nonneg s t
      nlinarith
  have hunroll := sum_M_le_of_rec s M' N' R' hM'0 hN'_nn hR'_nn hrec' T
  have hsumM : ∑ t ∈ Finset.Icc 1 T, M' t =
      ∑ t ∈ Finset.Icc 1 T, weightQuantM μ s f L Q_x δx xInit g t :=
    Finset.sum_congr rfl fun t ht ↦ by dsimp only [M']; split_ifs; rfl
  have hsumN : ∑ t ∈ Finset.Icc 1 T, N' t = ∑ t ∈ Finset.Icc 1 T, Nseq t :=
    Finset.sum_congr rfl fun t ht ↦ by dsimp only [N']; split_ifs; rfl
  have hsumR : ∑ t ∈ Finset.Icc 1 T, R' t = ∑ t ∈ Finset.Icc 1 T, Rseq t :=
    Finset.sum_congr rfl fun t ht ↦ by dsimp only [R']; split_ifs; rfl
  rw [hsumM, hsumN, hsumR] at hunroll
  have hN_expand : ∑ t ∈ Finset.Icc 1 T, Nseq t =
      L * (∫ ω, ∑ t ∈ Finset.Icc 1 T, ‖adamDelta s (g · ω) t‖ ^ 2 ∂μ) +
        2 * L * δx * (∫ ω, ∑ t ∈ Finset.Icc 1 T, ‖adamDelta s (g · ω) t‖ ∂μ) +
        constC2 cfg d G * ∑ t ∈ Finset.Icc 1 T, (1 - s.thetaSeq t) := by
    simp only [Nseq, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [integral_finsetSum (Finset.Icc 1 T)
      (fun t ht ↦ (integrable_norm_adamDelta ℱ s g hg_meas hG hg_bdd ht).2),
      integral_finsetSum (Finset.Icc 1 T)
      (fun t ht ↦ (integrable_norm_adamDelta ℱ s g hg_meas hG hg_bdd ht).1)]
  have hR_expand : ∑ t ∈ Finset.Icc 1 T, Rseq t =
      ((1 - cfg.β) / 2) * ∑ t ∈ Finset.Icc 1 T,
        ∫ ω, weightedSqNorm (condEtaHat μ ℱ s g t ω) (z t ω) ∂μ := by
    simp only [Rseq, ← Finset.mul_sum]
  rw [hN_expand, hR_expand] at hunroll
  exact hunroll

/-- **Lemma 4.8** (`sample-acmsmall.tex:985-1038`): upper bound on `∑_{t=1}^T M_t` for
weight-quantized Adam under the decaying parameter schedule `α_t = α / √t`, `θ_t = 1 - θ / t`
and additive weight quantization `‖x - Q_x x‖ ≤ δ_x`. -/
theorem sum_weightQuantM_le {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m0)
    {d : ℕ} (cfg : AdamSchedule)
    (β_seq : ℕ → ℝ) (hβ0 : ∀ t ≥ 1, 0 ≤ β_seq t) (hβ1 : ∀ t ≥ 1, β_seq t ≤ cfg.β)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ} (hf : TauCeti.HasLipschitzGrad L f (gradient f))
    {Q_x : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {δx : ℝ}
    (hQx : IsAdditiveQuantizer Q_x δx) (hQx_m : Measurable Q_x)
    (xInit : EuclideanSpace ℝ (Fin d)) (g : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (T : ℕ) {G : ℝ} (hG : 0 ≤ G)
    (hg_meas : ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ t] (g t))
    (hg_bdd : ∀ t ∈ Finset.Icc 1 T, ∀ᵐ ω ∂μ, ‖g t ω‖ ≤ G)
    (hg_unbiased : ∀ t ∈ Finset.Icc 1 T,
      μ[g t | ℱ (t - 1)] =ᵐ[μ] fun ω ↦
        gradient f (Q_x (singleAdamIterate (cfg.decaySchedule β_seq hβ0 hβ1) id xInit
          (g · ω) t))) :
    ∑ t ∈ Finset.Icc 1 T,
        weightQuantM μ (cfg.decaySchedule β_seq hβ0 hβ1) f L Q_x δx xInit g t ≤
      1 / (Real.sqrt cfg.constC1 * (1 - Real.sqrt cfg.gamma)) *
          (L * G ^ 2 * cfg.α ^ 2 / cfg.ε + constC2 cfg d G * cfg.θ) *
          (∑ t ∈ Finset.Icc 1 T, (1 : ℝ) / t) +
        4 * L * δx * G * cfg.α * Real.sqrt T /
          (Real.sqrt (cfg.ε * cfg.constC1) * (1 - Real.sqrt cfg.gamma)) -
        ((1 - cfg.β) / 2) * ∑ t ∈ Finset.Icc 1 T, ∫ ω,
          weightedSqNorm (condEtaHat μ ℱ (cfg.decaySchedule β_seq hβ0 hβ1) g t ω)
            (gradient f (Q_x (singleAdamIterate (cfg.decaySchedule β_seq hβ0 hβ1) id xInit
              (g · ω) t))) ∂μ := by
  rcases Nat.eq_zero_or_pos T with rfl | hTpos
  · simp
  let s := cfg.decaySchedule β_seq hβ0 hβ1
  have hsched := sum_weightQuantM_schedule_le ℱ s hf hQx hQx_m xInit g T hG
    hg_meas hg_bdd hg_unbiased
  have hL0 : 0 ≤ L := (hasLipschitzGrad_gradient_iff.mp hf).1
  have hδx0 : 0 ≤ δx := hQx.nonneg
  have hall : ∀ᵐ ω ∂μ, ∀ i ∈ Finset.Icc 1 T, ‖g i ω‖ ≤ G :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr hg_bdd
  have hint_sq : Integrable (fun ω ↦ ∑ t ∈ Finset.Icc 1 T, ‖adamDelta s (g · ω) t‖ ^ 2) μ :=
    integrable_finsetSum (Finset.Icc 1 T)
      fun t ht ↦ (integrable_norm_adamDelta ℱ s g hg_meas hG hg_bdd ht).2
  have hint_n1 : Integrable (fun ω ↦ ∑ t ∈ Finset.Icc 1 T, ‖adamDelta s (g · ω) t‖) μ :=
    integrable_finsetSum (Finset.Icc 1 T)
      fun t ht ↦ (integrable_norm_adamDelta ℱ s g hg_meas hG hg_bdd ht).1
  have hsum_sq_le : ∫ ω, (∑ t ∈ Finset.Icc 1 T, ‖adamDelta s (g · ω) t‖ ^ 2) ∂μ ≤
      (G ^ 2 * cfg.α ^ 2 / cfg.ε) * ∑ t ∈ Finset.Icc 1 T, (1 : ℝ) / t := by
    have hae : (fun ω ↦ ∑ t ∈ Finset.Icc 1 T, ‖adamDelta s (g · ω) t‖ ^ 2) ≤ᵐ[μ]
        fun _ ↦ (G ^ 2 * cfg.α ^ 2 / cfg.ε) * ∑ t ∈ Finset.Icc 1 T, (1 : ℝ) / t := by
      filter_upwards [hall] with ω hω
      have h1 := sum_norm_delta_sq_le (adamFirstMom s (g · ω))
        (adamDelta s (g · ω)) (adamSecondMom s (g · ω)) T
        (fun t ht ↦ norm_adamFirstMom_le s (g · ω) hG hω (Finset.mem_Icc.mp ht).2)
        (fun t _ k ↦ adamSecondMom_nonneg s (g · ω) t k)
        (fun t ht k ↦ abs_adamDelta_apply s (g · ω) (Finset.mem_Icc.mp ht).1 k)
      have heq : (G ^ 2 / cfg.ε) * ∑ t ∈ Finset.Icc 1 T, cfg.α ^ 2 / (t : ℝ) =
          (G ^ 2 * cfg.α ^ 2 / cfg.ε) * ∑ t ∈ Finset.Icc 1 T, (1 : ℝ) / t := by
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun t _ ↦ by ring
      exact h1.trans_eq heq
    simpa using integral_mono_ae hint_sq (integrable_const _) hae
  have hsum_n1_le : ∫ ω, (∑ t ∈ Finset.Icc 1 T, ‖adamDelta s (g · ω) t‖) ∂μ ≤
      2 * G * cfg.α * Real.sqrt T / Real.sqrt cfg.ε := by
    have hae : (fun ω ↦ ∑ t ∈ Finset.Icc 1 T, ‖adamDelta s (g · ω) t‖) ≤ᵐ[μ]
        fun _ ↦ 2 * G * cfg.α * Real.sqrt T / Real.sqrt cfg.ε := by
      filter_upwards [hall] with ω hω
      exact sum_norm_delta_le (adamFirstMom s (g · ω))
        (adamDelta s (g · ω)) (adamSecondMom s (g · ω)) hG T
        (fun t ht ↦ norm_adamFirstMom_le s (g · ω) hG hω (Finset.mem_Icc.mp ht).2)
        (fun t _ k ↦ adamSecondMom_nonneg s (g · ω) t k)
        (fun t ht k ↦ abs_adamDelta_apply s (g · ω) (Finset.mem_Icc.mp ht).1 k)
    simpa using integral_mono_ae hint_n1 (integrable_const _) hae
  have htheta_eq : ∑ t ∈ Finset.Icc 1 T, (1 - s.thetaSeq t) =
      cfg.θ * ∑ t ∈ Finset.Icc 1 T, (1 : ℝ) / t := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    change 1 - cfg.thetaAt t = cfg.θ * ((1 : ℝ) / t)
    rw [cfg.one_sub_thetaAt t]
    ring
  have hN_le : L * (∫ ω, ∑ t ∈ Finset.Icc 1 T, ‖adamDelta s (g · ω) t‖ ^ 2 ∂μ) +
        2 * L * δx * (∫ ω, ∑ t ∈ Finset.Icc 1 T, ‖adamDelta s (g · ω) t‖ ∂μ) +
        constC2 cfg d G * ∑ t ∈ Finset.Icc 1 T, (1 - s.thetaSeq t) ≤
      (L * G ^ 2 * cfg.α ^ 2 / cfg.ε + constC2 cfg d G * cfg.θ) *
          (∑ t ∈ Finset.Icc 1 T, (1 : ℝ) / t) +
        4 * L * δx * G * cfg.α * Real.sqrt T / Real.sqrt cfg.ε := by
    rw [htheta_eq]
    calc L * (∫ ω, ∑ t ∈ Finset.Icc 1 T, ‖adamDelta s (g · ω) t‖ ^ 2 ∂μ) +
          2 * L * δx * (∫ ω, ∑ t ∈ Finset.Icc 1 T, ‖adamDelta s (g · ω) t‖ ∂μ) +
          constC2 cfg d G * (cfg.θ * ∑ t ∈ Finset.Icc 1 T, (1 : ℝ) / t)
        ≤ L * ((G ^ 2 * cfg.α ^ 2 / cfg.ε) * ∑ t ∈ Finset.Icc 1 T, (1 : ℝ) / t) +
            2 * L * δx * (2 * G * cfg.α * Real.sqrt T / Real.sqrt cfg.ε) +
            constC2 cfg d G * (cfg.θ * ∑ t ∈ Finset.Icc 1 T, (1 : ℝ) / t) :=
          add_le_add (add_le_add (mul_le_mul_of_nonneg_left hsum_sq_le hL0)
            (mul_le_mul_of_nonneg_left hsum_n1_le (by positivity))) le_rfl
      _ = (L * G ^ 2 * cfg.α ^ 2 / cfg.ε + constC2 cfg d G * cfg.θ) *
            (∑ t ∈ Finset.Icc 1 T, (1 : ℝ) / t) +
          4 * L * δx * G * cfg.α * Real.sqrt T / Real.sqrt cfg.ε := by ring
  have hpref_pos : 0 < 1 / (Real.sqrt cfg.constC1 * (1 - Real.sqrt cfg.gamma)) :=
    div_pos one_pos (mul_pos (Real.sqrt_pos.mpr cfg.constC1_pos) cfg.one_sub_sqrt_gamma_pos)
  have hmul := mul_le_mul_of_nonneg_left hN_le hpref_pos.le
  have halg : 1 / (Real.sqrt cfg.constC1 * (1 - Real.sqrt cfg.gamma)) *
        ((L * G ^ 2 * cfg.α ^ 2 / cfg.ε + constC2 cfg d G * cfg.θ) *
          (∑ t ∈ Finset.Icc 1 T, (1 : ℝ) / t) +
          4 * L * δx * G * cfg.α * Real.sqrt T / Real.sqrt cfg.ε) =
      1 / (Real.sqrt cfg.constC1 * (1 - Real.sqrt cfg.gamma)) *
          (L * G ^ 2 * cfg.α ^ 2 / cfg.ε + constC2 cfg d G * cfg.θ) *
          (∑ t ∈ Finset.Icc 1 T, (1 : ℝ) / t) +
        4 * L * δx * G * cfg.α * Real.sqrt T /
          (Real.sqrt (cfg.ε * cfg.constC1) * (1 - Real.sqrt cfg.gamma)) := by
    rw [Real.sqrt_mul cfg.ε_pos.le]
    have hsε : Real.sqrt cfg.ε ≠ 0 := (Real.sqrt_pos.mpr cfg.ε_pos).ne'
    have hsC1 : Real.sqrt cfg.constC1 ≠ 0 := (Real.sqrt_pos.mpr cfg.constC1_pos).ne'
    have h1mg : 1 - Real.sqrt cfg.gamma ≠ 0 := cfg.one_sub_sqrt_gamma_pos.ne'
    field_simp [hsε, hsC1, h1mg]
  linarith [hsched, hmul, halg]

/-! ### Nonconvex Convergence & Constant-LR Complexity (Theorem 3.2, Corollary 3.2.1) -/

/-- Schedule-generic smoothness telescoping and weighted-norm reduction shared by Theorem 3.2
and Corollary 3.2.1. -/
private theorem weightQuant_schedule_convergence_le {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m0)
    {d : ℕ} {cfg : AdamSchedule} (s : StepSchedule cfg)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {L fStar : ℝ}
    (hf : TauCeti.HasLipschitzGrad L f (gradient f)) (hf_low : ∀ x, fStar ≤ f x)
    {Q_x : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {δx : ℝ}
    (hQx : IsAdditiveQuantizer Q_x δx) (hQx_m : Measurable Q_x)
    (xInit : EuclideanSpace ℝ (Fin d)) (g : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    {T : ℕ} (hT : 1 ≤ T) (hαT : cfg.α / Real.sqrt T ≤ s.alphaSeq T)
    {G : ℝ} (hG : 0 ≤ G)
    (hg_meas : ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ t] (g t))
    (hg_bdd : ∀ t ∈ Finset.Icc 1 T, ∀ᵐ ω ∂μ, ‖g t ω‖ ≤ G)
    (hg_unbiased : ∀ t ∈ Finset.Icc 1 T,
      μ[g t | ℱ (t - 1)] =ᵐ[μ]
        fun ω ↦ gradient f (Q_x (singleAdamIterate s id xInit (g · ω) t)))
    {BM : ℝ}
    (hBM : ∑ t ∈ Finset.Icc 1 T, weightQuantM μ s f L Q_x δx xInit g t ≤
      BM - ((1 - cfg.β) / 2) * ∑ t ∈ Finset.Icc 1 T, ∫ ω,
        weightedSqNorm (condEtaHat μ ℱ s g t ω)
          (gradient f (Q_x (singleAdamIterate s id xInit (g · ω) t))) ∂μ) :
    ∫ p, ‖gradient f (Q_x (singleAdamIterate s id xInit (g · p.1) p.2))‖ ^ 2
        ∂(μ.prod (uniformIccMeasure T)) ≤
      2 * Real.sqrt (G ^ 2 + cfg.ε * d) / ((1 - cfg.β) * cfg.α * Real.sqrt T) *
        (f xInit - fStar + BM) := by
  have hL0 : 0 ≤ L := (hasLipschitzGrad_gradient_iff.mp hf).1
  have hδx0 : 0 ≤ δx := hQx.nonneg
  have hall : ∀ᵐ ω ∂μ, ∀ i ∈ Finset.Icc 1 T, ‖g i ω‖ ≤ G :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr hg_bdd
  let z : ℕ → Ω → EuclideanSpace ℝ (Fin d) :=
    fun t ω ↦ gradient f (Q_x (singleAdamIterate s id xInit (g · ω) t))
  have hz_sm : ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ (t - 1)] (z t) :=
    fun t ht ↦ stronglyMeasurable_gradQx ℱ s hf hQx_m xInit g hg_meas
      (by have := (Finset.mem_Icc.mp ht).2; omega)
  have hz_bdd : ∀ t ∈ Finset.Icc 1 T, ∀ᵐ ω ∂μ, ‖z t ω‖ ≤ G :=
    fun t ht ↦ ae_bdd_gradQx ℱ s f Q_x xInit g hg_bdd hg_unbiased ht
  have hf_int : ∀ t ≤ T + 1,
      Integrable (fun ω ↦ f (singleAdamIterate s id xInit (g · ω) t)) μ :=
    fun t ht ↦ integrable_f_singleAdamIterate ℱ s hf xInit g hg_meas hG hg_bdd ht
  have hstep_f : ∀ t ∈ Finset.Icc 1 T,
      (∫ ω, f (singleAdamIterate s id xInit (g · ω) (t + 1)) ∂μ) -
        (∫ ω, f (singleAdamIterate s id xInit (g · ω) t) ∂μ) ≤
        weightQuantM μ s f L Q_x δx xInit g t := by
    intro t ht
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have htT : t ≤ T := (Finset.mem_Icc.mp ht).2
    rw [← integral_sub (hf_int (t + 1) (by omega)) (hf_int t (by omega)),
      weightQuantM_of_ge_one μ s f L Q_x δx xInit g ht1]
    have hΔt_sm : StronglyMeasurable (fun ω ↦ adamDelta s (g · ω) t) :=
      (stronglyMeasurable_adamDelta ℱ s g hg_meas htT).mono (ℱ.le t)
    have hΔt_bdd : ∀ᵐ ω ∂μ, ‖adamDelta s (g · ω) t‖ ≤ G * s.alphaSeq t / Real.sqrt cfg.ε := by
      filter_upwards [hall] with ω hω
      exact norm_adamDelta_le s (g · ω) hG hω ht
    have hint_in := integrable_inner_of_bdd ((hz_sm t ht).mono (ℱ.le (t - 1)))
      hΔt_sm hG (hz_bdd t ht) hΔt_bdd
    have ⟨hint_n1, hint_n2⟩ := integrable_norm_adamDelta ℱ s g hg_meas hG hg_bdd ht
    have hint_rhs : Integrable (fun ω ↦
        ⟪z t ω, adamDelta s (g · ω) t⟫_ℝ + L * ‖adamDelta s (g · ω) t‖ ^ 2 +
          2 * L * δx * ‖adamDelta s (g · ω) t‖) μ :=
      (hint_in.add (hint_n2.const_mul L)).add (hint_n1.const_mul _)
    refine integral_mono
      ((hf_int (t + 1) (by omega)).sub (hf_int t (by omega))) hint_rhs fun ω ↦ ?_
    set xt := singleAdamIterate s id xInit (g · ω) t
    set Δt := adamDelta s (g · ω) t
    have hsucc := singleAdamIterate_id_succ_of_ge_one s xInit (g · ω) ht1
    have hsm := smooth_add_le hf xt Δt
    have hsplit_in : ⟪gradient f xt, Δt⟫_ℝ =
        ⟪gradient f (Q_x xt), Δt⟫_ℝ + ⟪gradient f xt - gradient f (Q_x xt), Δt⟫_ℝ := by
      rw [inner_sub_left]; ring
    have herr_in : ⟪gradient f xt - gradient f (Q_x xt), Δt⟫_ℝ ≤
        L * δx * ‖Δt‖ := by
      calc ⟪gradient f xt - gradient f (Q_x xt), Δt⟫_ℝ
          ≤ ‖gradient f xt - gradient f (Q_x xt)‖ * ‖Δt‖ := real_inner_le_norm _ _
        _ ≤ (L * ‖xt - Q_x xt‖) * ‖Δt‖ :=
            mul_le_mul_of_nonneg_right (hf.lipschitz xt (Q_x xt)) (norm_nonneg _)
        _ ≤ (L * δx) * ‖Δt‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hQx.norm_sub_le xt) hL0) (norm_nonneg _)
        _ = L * δx * ‖Δt‖ := by ring
    have hhalf_sq : 0 ≤ L / 2 * ‖Δt‖ ^ 2 := by positivity
    have hextra_n1 : 0 ≤ L * δx * ‖Δt‖ := by positivity
    rw [hsucc]
    change f (xt + Δt) - f xt ≤
      ⟪gradient f (Q_x xt), Δt⟫_ℝ + L * ‖Δt‖ ^ 2 + 2 * L * δx * ‖Δt‖
    linarith
  have htele : (∫ ω, f (singleAdamIterate s id xInit (g · ω) (T + 1)) ∂μ) - f xInit ≤
      ∑ t ∈ Finset.Icc 1 T, weightQuantM μ s f L Q_x δx xInit g t := by
    let E : ℕ → ℝ := fun t ↦ ∫ ω, f (singleAdamIterate s id xInit (g · ω) t) ∂μ
    have htel_eq : ∀ n ≥ 1, ∑ t ∈ Finset.Icc 1 n, (E (t + 1) - E t) = E (n + 1) - E 1 := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => simp
      | succ n _ ih =>
        have hsplit : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
          ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnmem : n + 1 ∉ Finset.Icc 1 n := by simp
        rw [hsplit, Finset.sum_insert hnmem, ih]
        ring
    have hE1 : E 1 = f xInit := by simp [E]
    calc E (T + 1) - f xInit = E (T + 1) - E 1 := by rw [hE1]
      _ = ∑ t ∈ Finset.Icc 1 T, (E (t + 1) - E t) := (htel_eq T hT).symm
      _ ≤ ∑ t ∈ Finset.Icc 1 T, weightQuantM μ s f L Q_x δx xInit g t :=
          Finset.sum_le_sum hstep_f
  have hf_low_int : fStar ≤ ∫ ω, f (singleAdamIterate s id xInit (g · ω) (T + 1)) ∂μ := by
    have h1 := integral_mono (integrable_const fStar) (hf_int (T + 1) le_rfl)
      (fun ω ↦ hf_low (singleAdamIterate s id xInit (g · ω) (T + 1)))
    simpa using h1
  have h1mb_pos : 0 < 1 - cfg.β := sub_pos.mpr cfg.β_lt_one
  have hweighted_le : ∑ t ∈ Finset.Icc 1 T,
        ∫ ω, weightedSqNorm (condEtaHat μ ℱ s g t ω) (z t ω) ∂μ ≤
      2 / (1 - cfg.β) * (f xInit - fStar + BM) := by
    have hcomb : ((1 - cfg.β) / 2) * ∑ t ∈ Finset.Icc 1 T,
        ∫ ω, weightedSqNorm (condEtaHat μ ℱ s g t ω) (z t ω) ∂μ ≤ f xInit - fStar + BM := by
      linarith [htele, hf_low_int, hBM]
    calc ∑ t ∈ Finset.Icc 1 T, ∫ ω, weightedSqNorm (condEtaHat μ ℱ s g t ω) (z t ω) ∂μ
        = 2 / (1 - cfg.β) * (((1 - cfg.β) / 2) *
            ∑ t ∈ Finset.Icc 1 T, ∫ ω, weightedSqNorm (condEtaHat μ ℱ s g t ω) (z t ω) ∂μ) := by
          field_simp [h1mb_pos.ne']
      _ ≤ 2 / (1 - cfg.β) * (f xInit - fStar + BM) :=
          mul_le_mul_of_nonneg_left hcomb (div_nonneg zero_le_two h1mb_pos.le)
  have hint_zsq : ∀ t ∈ Finset.Icc 1 T, Integrable (fun ω ↦ ‖z t ω‖ ^ 2) μ := by
    intro t ht
    have hsm0 := ((hz_sm t ht).mono (ℱ.le (t - 1))).norm.pow 2
    refine Integrable.of_bound hsm0.aestronglyMeasurable (G ^ 2) ?_
    filter_upwards [hz_bdd t ht] with ω hω
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) hω 2
  have hint_w : ∀ t ∈ Finset.Icc 1 T,
      Integrable (fun ω ↦ weightedSqNorm (condEtaHat μ ℱ s g t ω) (z t ω)) μ :=
    fun t ht ↦ integrable_weightedSqNorm_condEtaHat ℱ s g hg_meas ht (hz_sm t ht) (hz_bdd t ht)
  have hprod_eq := integral_prod_uniformIccMeasure hT (F := fun p ↦ ‖z p.2 p.1‖ ^ 2) hint_zsq
  have havg := avg_expected_norm_sq_le s T hT hαT (condVh μ ℱ s g) (condEtaHat μ ℱ s g) z G
    (fun t ht ↦ Filter.Eventually.of_forall fun ω k ↦
      condVh_nonneg μ ℱ s g (Finset.mem_Icc.mp ht).1 ω k)
    (fun t ht ↦ sum_condVh_ae_le ℱ s g hg_meas hg_bdd ht)
    (fun t _ ω k ↦ condEtaHat_def μ ℱ s g t ω k)
    hint_zsq hint_w
  have hcoeff_nn : 0 ≤ Real.sqrt (G ^ 2 + cfg.ε * d) / (cfg.α * Real.sqrt T) :=
    div_nonneg (Real.sqrt_nonneg _) (mul_nonneg cfg.α_pos.le (Real.sqrt_nonneg _))
  calc ∫ p, ‖z p.2 p.1‖ ^ 2 ∂(μ.prod (uniformIccMeasure T))
      = (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, ∫ ω, ‖z t ω‖ ^ 2 ∂μ := hprod_eq
    _ ≤ Real.sqrt (G ^ 2 + cfg.ε * d) / (cfg.α * Real.sqrt T) *
          ∑ t ∈ Finset.Icc 1 T, ∫ ω, weightedSqNorm (condEtaHat μ ℱ s g t ω) (z t ω) ∂μ := havg
    _ ≤ Real.sqrt (G ^ 2 + cfg.ε * d) / (cfg.α * Real.sqrt T) *
          (2 / (1 - cfg.β) * (f xInit - fStar + BM)) :=
        mul_le_mul_of_nonneg_left hweighted_le hcoeff_nn
    _ = 2 * Real.sqrt (G ^ 2 + cfg.ε * d) / ((1 - cfg.β) * cfg.α * Real.sqrt T) *
          (f xInit - fStar + BM) := by
        simp only [div_eq_mul_inv, mul_inv]
        ring

/-- **Theorem 3.2** (`sample-acmsmall.tex:398-409, 1040-1073`): convergence rate of single-machine
weight-quantized Adam (`Q_g = id`) under `L`-smoothness, additive weight quantization
`‖x - Q_x x‖ ≤ δ_x`, and bounded unbiased stochastic gradients at `Q_x(x_t)`. -/
theorem weightQuant_convergence {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m0)
    {d : ℕ} (cfg : AdamSchedule)
    (β_seq : ℕ → ℝ) (hβ0 : ∀ t ≥ 1, 0 ≤ β_seq t) (hβ1 : ∀ t ≥ 1, β_seq t ≤ cfg.β)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {L fStar : ℝ}
    (hf : TauCeti.HasLipschitzGrad L f (gradient f)) (hf_low : ∀ x, fStar ≤ f x)
    {Q_x : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {δx : ℝ}
    (hQx : IsAdditiveQuantizer Q_x δx) (hQx_m : Measurable Q_x)
    (xInit : EuclideanSpace ℝ (Fin d)) (g : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    {T : ℕ} (hT : 1 ≤ T) {G : ℝ} (hG : 0 ≤ G)
    (hg_meas : ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ t] (g t))
    (hg_bdd : ∀ t ∈ Finset.Icc 1 T, ∀ᵐ ω ∂μ, ‖g t ω‖ ≤ G)
    (hg_unbiased : ∀ t ∈ Finset.Icc 1 T,
      μ[g t | ℱ (t - 1)] =ᵐ[μ] fun ω ↦
        gradient f (Q_x (singleAdamIterate (cfg.decaySchedule β_seq hβ0 hβ1) id xInit
          (g · ω) t))) :
    ∫ p, ‖gradient f (Q_x (singleAdamIterate (cfg.decaySchedule β_seq hβ0 hβ1) id xInit
        (g · p.1) p.2))‖ ^ 2 ∂(μ.prod (uniformIccMeasure T)) ≤
      (constC5 cfg d G (f xInit) fStar +
        constC6 cfg d L G * ∑ t ∈ Finset.Icc 1 T, (1 : ℝ) / t) / Real.sqrt T +
      constC7 cfg d L G δx := by
  let s := cfg.decaySchedule β_seq hβ0 hβ1
  have hBM := sum_weightQuantM_le ℱ cfg β_seq hβ0 hβ1 hf hQx hQx_m xInit g T hG
    hg_meas hg_bdd hg_unbiased
  have hconv := weightQuant_schedule_convergence_le ℱ s hf hf_low hQx hQx_m xInit g
    hT le_rfl hG hg_meas hg_bdd hg_unbiased hBM
  have hrhs : 2 * Real.sqrt (G ^ 2 + cfg.ε * d) / ((1 - cfg.β) * cfg.α * Real.sqrt T) *
        (f xInit - fStar +
          (1 / (Real.sqrt cfg.constC1 * (1 - Real.sqrt cfg.gamma)) *
              (L * G ^ 2 * cfg.α ^ 2 / cfg.ε + constC2 cfg d G * cfg.θ) *
              (∑ t ∈ Finset.Icc 1 T, (1 : ℝ) / t) +
            4 * L * δx * G * cfg.α * Real.sqrt T /
              (Real.sqrt (cfg.ε * cfg.constC1) * (1 - Real.sqrt cfg.gamma)))) =
      (constC5 cfg d G (f xInit) fStar +
        constC6 cfg d L G * ∑ t ∈ Finset.Icc 1 T, (1 : ℝ) / t) / Real.sqrt T +
      constC7 cfg d L G δx := by
    rw [constC5_def, constC6_def, constC7_def]
    have h1mb : 1 - cfg.β ≠ 0 := (sub_pos.mpr cfg.β_lt_one).ne'
    have hα : cfg.α ≠ 0 := cfg.α_pos.ne'
    have hsqT : Real.sqrt T ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hT)).ne'
    have hsC1 : Real.sqrt cfg.constC1 ≠ 0 := (Real.sqrt_pos.mpr cfg.constC1_pos).ne'
    have hsεC1 : Real.sqrt (cfg.ε * cfg.constC1) ≠ 0 :=
      (Real.sqrt_pos.mpr (mul_pos cfg.ε_pos cfg.constC1_pos)).ne'
    have h1mg : 1 - Real.sqrt cfg.gamma ≠ 0 := cfg.one_sub_sqrt_gamma_pos.ne'
    field_simp [h1mb, hα, hsqT, hsC1, hsεC1, h1mg]
    ring
  exact hconv.trans_eq hrhs

/-- **Corollary 3.2.1 (constant learning rate)** (`sample-acmsmall.tex:413-428, 1077-1096`):
under constant-horizon step parameters `α_t = α / √T` and `θ_t = 1 - θ / T` (`T ≥ 1`,
`θ' ≤ 1 - θ / T`), weight-quantized Adam satisfies `𝔼[‖∇f(Q_x(x_τ^T))‖^2] ≤ C_5' / √T + C_7'`. -/
theorem weightQuant_constLR_convergence {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m0)
    {d : ℕ} (cfg : AdamSchedule)
    {T : ℕ} (hT1 : 1 ≤ T) (hTθ : cfg.θ' ≤ 1 - cfg.θ / T)
    (β_seq : ℕ → ℝ) (hβ0 : ∀ t ≥ 1, 0 ≤ β_seq t) (hβ1 : ∀ t ≥ 1, β_seq t ≤ cfg.β)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {L fStar : ℝ}
    (hf : TauCeti.HasLipschitzGrad L f (gradient f)) (hf_low : ∀ x, fStar ≤ f x)
    {Q_x : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {δx : ℝ}
    (hQx : IsAdditiveQuantizer Q_x δx) (hQx_m : Measurable Q_x)
    (xInit : EuclideanSpace ℝ (Fin d)) (g : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    {G : ℝ} (hG : 0 ≤ G)
    (hg_meas : ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ t] (g t))
    (hg_bdd : ∀ t ∈ Finset.Icc 1 T, ∀ᵐ ω ∂μ, ‖g t ω‖ ≤ G)
    (hg_unbiased : ∀ t ∈ Finset.Icc 1 T,
      μ[g t | ℱ (t - 1)] =ᵐ[μ] fun ω ↦
        gradient f (Q_x (singleAdamIterate (cfg.constSchedule T hT1 hTθ β_seq hβ0 hβ1) id xInit
          (g · ω) t))) :
    ∫ p, ‖gradient f (Q_x (singleAdamIterate (cfg.constSchedule T hT1 hTθ β_seq hβ0 hβ1) id xInit
        (g · p.1) p.2))‖ ^ 2 ∂(μ.prod (uniformIccMeasure T)) ≤
      constC5Prime cfg d L G (f xInit) fStar / Real.sqrt T +
      constC7Prime cfg d L G δx := by
  let s := cfg.constSchedule T hT1 hTθ β_seq hβ0 hβ1
  have hsched := sum_weightQuantM_schedule_le ℱ s hf hQx hQx_m xInit g T hG
    hg_meas hg_bdd hg_unbiased
  have hL0 : 0 ≤ L := (hasLipschitzGrad_gradient_iff.mp hf).1
  have hδx0 : 0 ≤ δx := hQx.nonneg
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT1
  have hall : ∀ᵐ ω ∂μ, ∀ i ∈ Finset.Icc 1 T, ‖g i ω‖ ≤ G :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr hg_bdd
  have hint_sq : Integrable (fun ω ↦ ∑ t ∈ Finset.Icc 1 T, ‖adamDelta s (g · ω) t‖ ^ 2) μ :=
    integrable_finsetSum (Finset.Icc 1 T)
      fun t ht ↦ (integrable_norm_adamDelta ℱ s g hg_meas hG hg_bdd ht).2
  have hint_n1 : Integrable (fun ω ↦ ∑ t ∈ Finset.Icc 1 T, ‖adamDelta s (g · ω) t‖) μ :=
    integrable_finsetSum (Finset.Icc 1 T)
      fun t ht ↦ (integrable_norm_adamDelta ℱ s g hg_meas hG hg_bdd ht).1
  have hsum_sq_le : ∫ ω, (∑ t ∈ Finset.Icc 1 T, ‖adamDelta s (g · ω) t‖ ^ 2) ∂μ ≤
      G ^ 2 * cfg.α ^ 2 / cfg.ε := by
    have hae : (fun ω ↦ ∑ t ∈ Finset.Icc 1 T, ‖adamDelta s (g · ω) t‖ ^ 2) ≤ᵐ[μ]
        fun _ ↦ G ^ 2 * cfg.α ^ 2 / cfg.ε := by
      filter_upwards [hall] with ω hω
      calc ∑ t ∈ Finset.Icc 1 T, ‖adamDelta s (g · ω) t‖ ^ 2
          ≤ ∑ _t ∈ Finset.Icc 1 T, G ^ 2 * (cfg.α / Real.sqrt T) ^ 2 / cfg.ε :=
            Finset.sum_le_sum fun t ht ↦ norm_adamDelta_sq_le s (g · ω) hG hω ht
        _ = (T : ℝ) * (G ^ 2 * (cfg.α / Real.sqrt T) ^ 2 / cfg.ε) := by
            simp [Finset.sum_const, Nat.card_Icc]
        _ = G ^ 2 * cfg.α ^ 2 / cfg.ε := by
            rw [div_pow, Real.sq_sqrt hTpos.le]
            field_simp [hTpos.ne', cfg.ε_pos.ne']
    simpa using integral_mono_ae hint_sq (integrable_const _) hae
  have hsum_n1_le : ∫ ω, (∑ t ∈ Finset.Icc 1 T, ‖adamDelta s (g · ω) t‖) ∂μ ≤
      G * cfg.α * Real.sqrt T / Real.sqrt cfg.ε := by
    have hae : (fun ω ↦ ∑ t ∈ Finset.Icc 1 T, ‖adamDelta s (g · ω) t‖) ≤ᵐ[μ]
        fun _ ↦ G * cfg.α * Real.sqrt T / Real.sqrt cfg.ε := by
      filter_upwards [hall] with ω hω
      exact sum_norm_delta_const_le T hT1 (adamFirstMom s (g · ω))
        (adamDelta s (g · ω)) (adamSecondMom s (g · ω)) hG
        (fun t ht ↦ norm_adamFirstMom_le s (g · ω) hG hω (Finset.mem_Icc.mp ht).2)
        (fun t _ k ↦ adamSecondMom_nonneg s (g · ω) t k)
        (fun t ht k ↦ abs_adamDelta_apply s (g · ω) (Finset.mem_Icc.mp ht).1 k)
    simpa using integral_mono_ae hint_n1 (integrable_const _) hae
  have htheta_eq : ∑ t ∈ Finset.Icc 1 T, (1 - s.thetaSeq t) = cfg.θ := by
    have hterm : ∀ t ∈ Finset.Icc 1 T, 1 - s.thetaSeq t = cfg.θ / T := fun _ _ ↦ by
      change 1 - (1 - cfg.θ / T) = cfg.θ / T
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
      nsmul_eq_mul, mul_div_cancel₀ _ hTpos.ne']
  have hpref_pos : 0 < 1 / (Real.sqrt cfg.constC1 * (1 - Real.sqrt cfg.gamma)) :=
    div_pos one_pos (mul_pos (Real.sqrt_pos.mpr cfg.constC1_pos) cfg.one_sub_sqrt_gamma_pos)
  have hBM : ∑ t ∈ Finset.Icc 1 T, weightQuantM μ s f L Q_x δx xInit g t ≤
      (L * G ^ 2 * cfg.α ^ 2 / (Real.sqrt cfg.constC1 * (1 - Real.sqrt cfg.gamma) * cfg.ε) +
        constC2 cfg d G * cfg.θ / (Real.sqrt cfg.constC1 * (1 - Real.sqrt cfg.gamma)) +
        2 * L * δx * G * cfg.α * Real.sqrt T /
          (Real.sqrt (cfg.ε * cfg.constC1) * (1 - Real.sqrt cfg.gamma))) -
      ((1 - cfg.β) / 2) * ∑ t ∈ Finset.Icc 1 T, ∫ ω,
        weightedSqNorm (condEtaHat μ ℱ s g t ω)
          (gradient f (Q_x (singleAdamIterate s id xInit (g · ω) t))) ∂μ := by
    have hN_le : L * (∫ ω, ∑ t ∈ Finset.Icc 1 T, ‖adamDelta s (g · ω) t‖ ^ 2 ∂μ) +
          2 * L * δx * (∫ ω, ∑ t ∈ Finset.Icc 1 T, ‖adamDelta s (g · ω) t‖ ∂μ) +
          constC2 cfg d G * ∑ t ∈ Finset.Icc 1 T, (1 - s.thetaSeq t) ≤
        L * (G ^ 2 * cfg.α ^ 2 / cfg.ε) +
          2 * L * δx * (G * cfg.α * Real.sqrt T / Real.sqrt cfg.ε) +
          constC2 cfg d G * cfg.θ := by
      rw [htheta_eq]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hsum_sq_le hL0)
        (mul_le_mul_of_nonneg_left hsum_n1_le (by positivity))) le_rfl
    have hmul := mul_le_mul_of_nonneg_left hN_le hpref_pos.le
    have halg : 1 / (Real.sqrt cfg.constC1 * (1 - Real.sqrt cfg.gamma)) *
          (L * (G ^ 2 * cfg.α ^ 2 / cfg.ε) +
            2 * L * δx * (G * cfg.α * Real.sqrt T / Real.sqrt cfg.ε) +
            constC2 cfg d G * cfg.θ) =
        L * G ^ 2 * cfg.α ^ 2 / (Real.sqrt cfg.constC1 * (1 - Real.sqrt cfg.gamma) * cfg.ε) +
          constC2 cfg d G * cfg.θ / (Real.sqrt cfg.constC1 * (1 - Real.sqrt cfg.gamma)) +
          2 * L * δx * G * cfg.α * Real.sqrt T /
            (Real.sqrt (cfg.ε * cfg.constC1) * (1 - Real.sqrt cfg.gamma)) := by
      rw [Real.sqrt_mul cfg.ε_pos.le]
      have hsε : Real.sqrt cfg.ε ≠ 0 := (Real.sqrt_pos.mpr cfg.ε_pos).ne'
      have hsC1 : Real.sqrt cfg.constC1 ≠ 0 := (Real.sqrt_pos.mpr cfg.constC1_pos).ne'
      have h1mg : 1 - Real.sqrt cfg.gamma ≠ 0 := cfg.one_sub_sqrt_gamma_pos.ne'
      have hε : cfg.ε ≠ 0 := cfg.ε_pos.ne'
      field_simp [hsε, hsC1, h1mg, hε]
      ring
    linarith [hsched, hmul, halg]
  have hconv := weightQuant_schedule_convergence_le ℱ s hf hf_low hQx hQx_m xInit g
    hT1 le_rfl hG hg_meas hg_bdd hg_unbiased hBM
  have hrhs : 2 * Real.sqrt (G ^ 2 + cfg.ε * d) / ((1 - cfg.β) * cfg.α * Real.sqrt T) *
        (f xInit - fStar +
          (L * G ^ 2 * cfg.α ^ 2 / (Real.sqrt cfg.constC1 * (1 - Real.sqrt cfg.gamma) * cfg.ε) +
            constC2 cfg d G * cfg.θ / (Real.sqrt cfg.constC1 * (1 - Real.sqrt cfg.gamma)) +
            2 * L * δx * G * cfg.α * Real.sqrt T /
              (Real.sqrt (cfg.ε * cfg.constC1) * (1 - Real.sqrt cfg.gamma)))) =
      constC5Prime cfg d L G (f xInit) fStar / Real.sqrt T +
        constC7Prime cfg d L G δx := by
    rw [constC5Prime_def, constC7Prime_def]
    have h1mb : 1 - cfg.β ≠ 0 := (sub_pos.mpr cfg.β_lt_one).ne'
    have hα : cfg.α ≠ 0 := cfg.α_pos.ne'
    have hsqT : Real.sqrt T ≠ 0 := (Real.sqrt_pos.mpr hTpos).ne'
    have hsC1 : Real.sqrt cfg.constC1 ≠ 0 := (Real.sqrt_pos.mpr cfg.constC1_pos).ne'
    have hsεC1 : Real.sqrt (cfg.ε * cfg.constC1) ≠ 0 :=
      (Real.sqrt_pos.mpr (mul_pos cfg.ε_pos cfg.constC1_pos)).ne'
    have h1mg : 1 - Real.sqrt cfg.gamma ≠ 0 := cfg.one_sub_sqrt_gamma_pos.ne'
    have hε : cfg.ε ≠ 0 := cfg.ε_pos.ne'
    field_simp [h1mb, hα, hsqT, hsC1, hsεC1, h1mg, hε]
    ring
  exact hconv.trans_eq hrhs

/-- **Corollary 3.2.1 (`O(1 / ξ^2)` iteration complexity)** (`sample-acmsmall.tex:427, 1095`):
for any target precision `ξ > 0` and horizon `T ≥ max(1, ⌈θ / (1 - θ')⌉, ⌈(C_5' / ξ)^2⌉)`, the
constant-learning-rate schedule achieves `𝔼[‖∇f(Q_x(x_τ^T))‖^2] ≤ C_7' + ξ`. -/
theorem weightQuant_sample_complexity {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m0)
    {d : ℕ} (cfg : AdamSchedule)
    (β_seq : ℕ → ℝ) (hβ0 : ∀ t ≥ 1, 0 ≤ β_seq t) (hβ1 : ∀ t ≥ 1, β_seq t ≤ cfg.β)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {L fStar : ℝ}
    (hf : TauCeti.HasLipschitzGrad L f (gradient f)) (hf_low : ∀ x, fStar ≤ f x)
    {Q_x : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {δx : ℝ}
    (hQx : IsAdditiveQuantizer Q_x δx) (hQx_m : Measurable Q_x)
    (xInit : EuclideanSpace ℝ (Fin d)) (g : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    {G : ℝ} (hG : 0 ≤ G) {ξ : ℝ} (hξ : 0 < ξ) {T : ℕ}
    (hT : max 1 (max ⌈cfg.θ / (1 - cfg.θ')⌉₊
      ⌈(constC5Prime cfg d L G (f xInit) fStar / ξ) ^ 2⌉₊) ≤ T)
    (hg_meas : ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ t] (g t))
    (hg_bdd : ∀ t ∈ Finset.Icc 1 T, ∀ᵐ ω ∂μ, ‖g t ω‖ ≤ G) :
    ∃ (hT1 : 1 ≤ T) (hTθ : cfg.θ' ≤ 1 - cfg.θ / T),
      let s := cfg.constSchedule T hT1 hTθ β_seq hβ0 hβ1
      (∀ t ∈ Finset.Icc 1 T,
        μ[g t | ℱ (t - 1)] =ᵐ[μ]
          fun ω ↦ gradient f (Q_x (singleAdamIterate s id xInit (g · ω) t))) →
      ∫ p, ‖gradient f (Q_x (singleAdamIterate s id xInit (g · p.1) p.2))‖ ^ 2
          ∂(μ.prod (uniformIccMeasure T)) ≤
        constC7Prime cfg d L G δx + ξ := by
  have hT1 : 1 ≤ T := (le_max_left 1 _).trans hT
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT1
  have hmax2 : max ⌈cfg.θ / (1 - cfg.θ')⌉₊
      ⌈(constC5Prime cfg d L G (f xInit) fStar / ξ) ^ 2⌉₊ ≤ T :=
    (le_max_right 1 _).trans hT
  have hTθ : cfg.θ' ≤ 1 - cfg.θ / T := by
    have hceil_θ : ⌈cfg.θ / (1 - cfg.θ')⌉₊ ≤ T := (le_max_left _ _).trans hmax2
    have hle_T : cfg.θ / (1 - cfg.θ') ≤ (T : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hceil_θ)
    have h1mθ' : 0 < 1 - cfg.θ' := sub_pos.mpr cfg.θ'_lt_one
    have hmul : cfg.θ ≤ (T : ℝ) * (1 - cfg.θ') := (div_le_iff₀ h1mθ').mp hle_T
    have hdiv : cfg.θ / (T : ℝ) ≤ 1 - cfg.θ' := by
      rw [div_le_iff₀ hTpos]
      linarith
    linarith
  refine ⟨hT1, hTθ, fun hg_unbiased ↦ ?_⟩
  have hconv := weightQuant_constLR_convergence ℱ cfg hT1 hTθ β_seq hβ0 hβ1
    hf hf_low hQx hQx_m xInit g hG hg_meas hg_bdd hg_unbiased
  set C5' := constC5Prime cfg d L G (f xInit) fStar
  have hC5_le : C5' / Real.sqrt T ≤ ξ := by
    have hsqT_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hTpos
    rcases le_or_gt C5' 0 with hle0 | hgt0
    · exact (div_nonpos_of_nonpos_of_nonneg hle0 hsqT_pos.le).trans hξ.le
    · have hceil_xi : ⌈(C5' / ξ) ^ 2⌉₊ ≤ T := (le_max_right _ _).trans hmax2
      have hsq_le : (C5' / ξ) ^ 2 ≤ (T : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast hceil_xi)
      have hsqrt_le : C5' / ξ ≤ Real.sqrt T := by
        have h1 := Real.sqrt_le_sqrt hsq_le
        rwa [Real.sqrt_sq (div_nonneg hgt0.le hξ.le)] at h1
      rw [div_le_iff₀ hsqT_pos]
      have hmul := (div_le_iff₀ hξ).mp hsqrt_le
      linarith
  linarith [hconv, hC5_le]

end Papers.arxiv_2004_14180
