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
# Single-Machine Gradient-Quantized Adam (Lemma 4.6, Theorem 3.1, Corollary 3.1.1)

Convergence rate and sample complexity of single-machine Quantized Generic Adam with gradient
quantization and error feedback (`Q_x = id`, Algorithm 1) for "Quantized Adam with Error
Feedback" (`arXiv:2004.14180v2`, `sample-acmsmall.tex`):

- `Papers.arxiv_2004_14180.singleAdam_avg_expected_norm_sq_le`: **Lemma 4.3**
  (`sample-acmsmall.tex:592-618`) for `singleAdamIterate` and `condEtaHat`.
- `Papers.arxiv_2004_14180.gradQuantM`: auxiliary sequence `M_t` from Notation 1
  (`sample-acmsmall.tex:538, 861`).
- `Papers.arxiv_2004_14180.sum_gradQuantM_le`: **Lemma 4.6** (`sample-acmsmall.tex:660-883`),
  bounding `∑_{t=1}^T M_t` under the decaying step-size schedule.
- `Papers.arxiv_2004_14180.gradQuant_convergence`: **Theorem 3.1**
  (`sample-acmsmall.tex:363-375, 901-930`).
- `Papers.arxiv_2004_14180.gradQuant_constLR_convergence` and
  `Papers.arxiv_2004_14180.gradQuant_sample_complexity`: **Corollary 3.1.1**
  (`sample-acmsmall.tex:377-395, 935-957`) for constant horizon-dependent step sizes and
  `O(1 / ξ^2)` iteration complexity.

## Source correspondence

- `sample-acmsmall.tex` (arXiv:2004.14180v2) Section 3.1 (`L359-395`): Theorem 3.1 (`L363-375`),
  Corollary 3.1.1 (`L377-395`); Section 4.1 (`L529-957`): Notation 1 (`L533-541`), Lemma 4.3
  (`L592-618`), Lemma 4.6 (`L660-883`), Proof of Theorem 3.1 (`L901-930`), Proof of Corollary
  3.1.1 (`L935-957`).
-/

public section

noncomputable section

open MeasureTheory InnerProductSpace

namespace Papers.arxiv_2004_14180

/-! ### Auxiliary Potential Sequence `M_t` (Notation 1) -/

/-- Auxiliary sequence `M_t` from Notation 1 (`sample-acmsmall.tex:538`), set to `0` at `t = 0`
(`sample-acmsmall.tex:861`) and for `t ≥ 1` equal to
`𝔼[⟪∇f(x_t), Δ_t⟫ + L(2 - δ_g)‖Δ_t‖^2 + L(2 - δ_g)‖e_t‖‖Δ_t‖]`. -/
def gradQuantM {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {d : ℕ} {cfg : AdamSchedule} (s : StepSchedule cfg)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ)
    (Q_g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (δg : ℝ)
    (xInit : EuclideanSpace ℝ (Fin d)) (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) : ℕ → ℝ
  | 0 => 0
  | t + 1 =>
      ∫ ω, (⟪gradient f (singleAdamIterate s Q_g xInit (g · ω) (t + 1)),
          adamDelta s (g · ω) (t + 1)⟫_ℝ +
        L * (2 - δg) * ‖adamDelta s (g · ω) (t + 1)‖ ^ 2 +
        L * (2 - δg) * ‖singleAdamError s Q_g (g · ω) (t + 1)‖ *
          ‖adamDelta s (g · ω) (t + 1)‖) ∂μ

@[simp]
theorem gradQuantM_zero {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {d : ℕ} {cfg : AdamSchedule} (s : StepSchedule cfg)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ)
    (Q_g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (δg : ℝ)
    (xInit : EuclideanSpace ℝ (Fin d)) (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) :
    gradQuantM μ s f L Q_g δg xInit g 0 = 0 := by rfl

theorem gradQuantM_of_ge_one {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {d : ℕ} {cfg : AdamSchedule} (s : StepSchedule cfg)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ)
    (Q_g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (δg : ℝ)
    (xInit : EuclideanSpace ℝ (Fin d)) (g : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    {t : ℕ} (ht : 1 ≤ t) :
    gradQuantM μ s f L Q_g δg xInit g t =
      ∫ ω, (⟪gradient f (singleAdamIterate s Q_g xInit (g · ω) t),
          adamDelta s (g · ω) t⟫_ℝ +
        L * (2 - δg) * ‖adamDelta s (g · ω) t‖ ^ 2 +
        L * (2 - δg) * ‖singleAdamError s Q_g (g · ω) t‖ *
          ‖adamDelta s (g · ω) t‖) ∂μ := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rfl

/-! ### Private Continuity, Integrability, and One-Step Helpers -/

private theorem delta_le_one_of_neZero {d : ℕ} [NeZero d]
    {Q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {δ : ℝ}
    (hQ : IsContractiveQuantizer Q δ) : δ ≤ 1 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
    refine ⟨0, WithLp.toLp 2 (fun _ ↦ (1 : ℝ)), fun h ↦ ?_⟩
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, NeZero.pos d⟩) h
    norm_num at h0
  exact hQ.le_one

private theorem continuous_of_hasLipschitzGrad {d : ℕ} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : TauCeti.HasLipschitzGrad L f (gradient f)) : Continuous f :=
  (hasLipschitzGrad_gradient_iff.mp hf).2.1.continuous

private theorem continuous_gradient_of_hasLipschitzGrad {d : ℕ} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : TauCeti.HasLipschitzGrad L f (gradient f)) : Continuous (gradient f) := by
  obtain ⟨hL, _, hlip⟩ := hasLipschitzGrad_gradient_iff.mp hf
  refine Metric.continuous_iff.mpr fun x ε hε ↦ ⟨ε / (L + 1), div_pos hε (by linarith), ?_⟩
  intro y hy
  rw [dist_eq_norm] at hy ⊢
  calc ‖gradient f y - gradient f x‖ ≤ L * ‖y - x‖ := hlip y x
    _ ≤ (L + 1) * ‖y - x‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hy (by linarith)
    _ = ε := mul_div_cancel₀ ε (by linarith)

private theorem integrable_inner_of_bdd {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d : ℕ} {u v : Ω → EuclideanSpace ℝ (Fin d)}
    (hu : StronglyMeasurable u) (hv : StronglyMeasurable v) {Bu Bv : ℝ} (hBu0 : 0 ≤ Bu)
    (hu_bdd : ∀ᵐ ω ∂μ, ‖u ω‖ ≤ Bu) (hv_bdd : ∀ᵐ ω ∂μ, ‖v ω‖ ≤ Bv) :
    Integrable (fun ω ↦ ⟪u ω, v ω⟫_ℝ) μ := by
  refine Integrable.of_bound (hu.inner hv).aestronglyMeasurable (Bu * Bv) ?_
  filter_upwards [hu_bdd, hv_bdd] with ω huω hvω
  rw [Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul huω hvω (norm_nonneg _) hBu0)

private theorem integrable_norm_mul_of_bdd {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d : ℕ} {u v : Ω → EuclideanSpace ℝ (Fin d)}
    (hu : StronglyMeasurable u) (hv : StronglyMeasurable v) {Bu Bv : ℝ} (hBu0 : 0 ≤ Bu)
    (hu_bdd : ∀ᵐ ω ∂μ, ‖u ω‖ ≤ Bu) (hv_bdd : ∀ᵐ ω ∂μ, ‖v ω‖ ≤ Bv) :
    Integrable (fun ω ↦ ‖u ω‖ * ‖v ω‖) μ := by
  refine Integrable.of_bound (hu.norm.mul hv.norm).aestronglyMeasurable (Bu * Bv) ?_
  filter_upwards [hu_bdd, hv_bdd] with ω huω hvω
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact mul_le_mul huω hvω (norm_nonneg _) hBu0

private theorem integrable_norm_sq_of_bdd {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d : ℕ} {u : Ω → EuclideanSpace ℝ (Fin d)}
    (hu : StronglyMeasurable u) {Bu : ℝ} (hu_bdd : ∀ᵐ ω ∂μ, ‖u ω‖ ≤ Bu) :
    Integrable (fun ω ↦ ‖u ω‖ ^ 2) μ := by
  refine Integrable.of_bound (hu.norm.pow 2).aestronglyMeasurable (Bu ^ 2) ?_
  filter_upwards [hu_bdd] with ω huω
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) huω 2

private theorem integrable_apply_of_bdd {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d : ℕ} {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : TauCeti.HasLipschitzGrad L f (gradient f))
    {y : Ω → EuclideanSpace ℝ (Fin d)} (hy : StronglyMeasurable y)
    {B : ℝ} (hy_bdd : ∀ᵐ ω ∂μ, ‖y ω‖ ≤ B) :
    Integrable (fun ω ↦ f (y ω)) μ := by
  have hL : 0 ≤ L := (hasLipschitzGrad_gradient_iff.mp hf).1
  have hsm := (continuous_of_hasLipschitzGrad hf).comp_stronglyMeasurable hy
  refine Integrable.of_bound hsm.aestronglyMeasurable
    (|f 0| + ‖gradient f 0‖ * B + L / 2 * B ^ 2) ?_
  filter_upwards [hy_bdd] with ω hω
  rw [Real.norm_eq_abs]
  have hsq : ‖y ω‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hω 2
  have h1 := mul_le_mul_of_nonneg_left hω (norm_nonneg (gradient f 0))
  have h2 := mul_le_mul_of_nonneg_left hsq (div_nonneg hL zero_le_two)
  linarith [abs_apply_le_of_hasLipschitzGrad hf (y ω)]

private theorem ae_bdd_adamDelta {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {d : ℕ} {cfg : AdamSchedule} (s : StepSchedule cfg)
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) {G : ℝ} (hG : 0 ≤ G) {T : ℕ}
    (hg_bdd : ∀ t ∈ Finset.Icc 1 T, ∀ᵐ ω ∂μ, ‖g t ω‖ ≤ G) {t : ℕ} (ht : t ≤ T) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᵐ ω ∂μ, ‖adamDelta s (g · ω) t‖ ≤ B := by
  cases t with
  | zero => exact ⟨0, le_rfl, Filter.Eventually.of_forall fun _ ↦ by simp⟩
  | succ n =>
    have hm : n + 1 ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨by omega, ht⟩
    have hα : 0 < s.alphaSeq (n + 1) := s.alphaSeq_pos (n + 1) (by omega)
    have hall : ∀ᵐ ω ∂μ, ∀ i ∈ Finset.Icc 1 T, ‖g i ω‖ ≤ G :=
      (ae_ball_iff (Finset.countable_toSet _)).mpr hg_bdd
    refine ⟨G * s.alphaSeq (n + 1) / Real.sqrt cfg.ε, by positivity, ?_⟩
    filter_upwards [hall] with ω hω using norm_adamDelta_le s (g · ω) hG hω hm

private theorem singleAdam_grad_meas_bdd
    {Ω : Type*} [m0 : MeasurableSpace Ω] {μ : Measure Ω} (ℱ : Filtration ℕ m0)
    {d : ℕ} {cfg : AdamSchedule} (s : StepSchedule cfg)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ} (hf : TauCeti.HasLipschitzGrad L f (gradient f))
    {Q_g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {δg : ℝ}
    (hQg : IsContractiveQuantizer Q_g δg) (hQg_m : Measurable Q_g)
    (xInit : EuclideanSpace ℝ (Fin d)) (g : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    {G : ℝ} (hG : 0 ≤ G) {T : ℕ}
    (hg_meas : ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ t] (g t))
    (hg_bdd : ∀ t ∈ Finset.Icc 1 T, ∀ᵐ ω ∂μ, ‖g t ω‖ ≤ G) {t : ℕ} (ht : t ≤ T + 1) :
    StronglyMeasurable[ℱ (t - 1)]
        (fun ω ↦ gradient f (singleAdamIterate s Q_g xInit (g · ω) t)) ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ᵐ ω ∂μ,
        ‖gradient f (singleAdamIterate s Q_g xInit (g · ω) t)‖ ≤ B := by
  have hL : 0 ≤ L := (hasLipschitzGrad_gradient_iff.mp hf).1
  have hsm := (continuous_gradient_of_hasLipschitzGrad hf).comp_stronglyMeasurable
    (stronglyMeasurable_singleAdamIterate ℱ s hQg_m xInit g hg_meas ht)
  obtain ⟨Bx, hBx0, _, hx_bdd⟩ := ae_bdd_singleAdam s hQg xInit g hG hg_bdd t ht
  refine ⟨hsm, ‖gradient f 0‖ + L * Bx, by positivity, ?_⟩
  filter_upwards [hx_bdd] with ω hω
  exact (norm_gradient_le hf _).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hω hL))

private theorem integrable_gradQuant_pieces
    {Ω : Type*} [m0 : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ m0) {d : ℕ} {cfg : AdamSchedule} (s : StepSchedule cfg)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ} (hf : TauCeti.HasLipschitzGrad L f (gradient f))
    {Q_g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {δg : ℝ}
    (hQg : IsContractiveQuantizer Q_g δg) (hQg_m : Measurable Q_g)
    (xInit : EuclideanSpace ℝ (Fin d)) (g : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    {G : ℝ} (hG : 0 ≤ G) {T : ℕ}
    (hg_meas : ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ t] (g t))
    (hg_bdd : ∀ t ∈ Finset.Icc 1 T, ∀ᵐ ω ∂μ, ‖g t ω‖ ≤ G) {t : ℕ} (ht : t ∈ Finset.Icc 1 T) :
    Integrable (fun ω ↦ ⟪gradient f (singleAdamIterate s Q_g xInit (g · ω) t),
        adamDelta s (g · ω) t⟫_ℝ) μ ∧
      Integrable (fun ω ↦ ‖adamDelta s (g · ω) t‖ ^ 2) μ ∧
      Integrable (fun ω ↦ ‖singleAdamError s Q_g (g · ω) t‖ * ‖adamDelta s (g · ω) t‖) μ ∧
      Integrable (fun ω ↦ ⟪gradient f (singleAdamIterate s Q_g xInit (g · ω) t),
          adamDelta s (g · ω) t⟫_ℝ + L * (2 - δg) * ‖adamDelta s (g · ω) t‖ ^ 2 +
        L * (2 - δg) * ‖singleAdamError s Q_g (g · ω) t‖ * ‖adamDelta s (g · ω) t‖) μ ∧
      gradQuantM μ s f L Q_g δg xInit g t =
        (∫ ω, ⟪gradient f (singleAdamIterate s Q_g xInit (g · ω) t),
            adamDelta s (g · ω) t⟫_ℝ ∂μ) +
          L * (2 - δg) * (∫ ω, ‖adamDelta s (g · ω) t‖ ^ 2 ∂μ) +
          L * (2 - δg) *
            ∫ ω, ‖singleAdamError s Q_g (g · ω) t‖ * ‖adamDelta s (g · ω) t‖ ∂μ := by
  have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
  have htT : t ≤ T := (Finset.mem_Icc.mp ht).2
  obtain ⟨hg_sm, Bg, hBg0, hg_bdd'⟩ :=
    singleAdam_grad_meas_bdd ℱ s hf hQg hQg_m xInit g hG hg_meas hg_bdd (t := t) (by omega)
  have he_sm := (stronglyMeasurable_singleAdamError ℱ s hQg_m g hg_meas
    (by omega : t ≤ T + 1)).mono (ℱ.le (t - 1))
  have hd_sm := (stronglyMeasurable_adamDelta ℱ s g hg_meas htT).mono (ℱ.le t)
  obtain ⟨Bx, hBx0, he_bdd, _⟩ := ae_bdd_singleAdam s hQg xInit g hG hg_bdd t (by omega)
  obtain ⟨Bd, _, hd_bdd⟩ := ae_bdd_adamDelta s g hG hg_bdd htT
  have hint_in := integrable_inner_of_bdd (hg_sm.mono (ℱ.le (t - 1))) hd_sm hBg0 hg_bdd' hd_bdd
  have hint_sq := integrable_norm_sq_of_bdd hd_sm hd_bdd
  have hint_err := integrable_norm_mul_of_bdd he_sm hd_sm hBx0 he_bdd hd_bdd
  let f1 : Ω → ℝ := fun ω ↦
    ⟪gradient f (singleAdamIterate s Q_g xInit (g · ω) t), adamDelta s (g · ω) t⟫_ℝ
  let f2 : Ω → ℝ := fun ω ↦ L * (2 - δg) * ‖adamDelta s (g · ω) t‖ ^ 2
  let f3 : Ω → ℝ := fun ω ↦
    L * (2 - δg) * ‖singleAdamError s Q_g (g · ω) t‖ * ‖adamDelta s (g · ω) t‖
  have hf2 : Integrable f2 μ := hint_sq.const_mul (L * (2 - δg))
  have hf3 : Integrable f3 μ := by
    simpa only [f3, mul_assoc] using hint_err.const_mul (L * (2 - δg))
  have hf12 : Integrable (fun ω ↦ f1 ω + f2 ω) μ := hint_in.add hf2
  have hfull : Integrable (fun ω ↦ f1 ω + f2 ω + f3 ω) μ := hf12.add hf3
  refine ⟨hint_in, hint_sq, hint_err, hfull, ?_⟩
  rw [gradQuantM_of_ge_one μ s f L Q_g δg xInit g ht1]
  change (∫ ω, (f1 ω + f2 ω) + f3 ω ∂μ) = _
  rw [integral_add hf12 hf3, integral_add hint_in hf2]
  have hf2_eq : (∫ ω, f2 ω ∂μ) = L * (2 - δg) * ∫ ω, ‖adamDelta s (g · ω) t‖ ^ 2 ∂μ :=
    integral_const_mul _ _
  have hf3_eq : (∫ ω, f3 ω ∂μ) = L * (2 - δg) *
      ∫ ω, ‖singleAdamError s Q_g (g · ω) t‖ * ‖adamDelta s (g · ω) t‖ ∂μ := by
    have hfn : f3 = fun ω ↦ (L * (2 - δg)) *
        (‖singleAdamError s Q_g (g · ω) t‖ * ‖adamDelta s (g · ω) t‖) := by
      ext ω; simp only [f3, mul_assoc]
    rw [hfn, integral_const_mul]
  rw [hf2_eq, hf3_eq]

private theorem inner_prev_adamDelta_le {d : ℕ} [NeZero d] {cfg : AdamSchedule}
    (s : StepSchedule cfg) {f : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ}
    (hf : TauCeti.HasLipschitzGrad L f (gradient f))
    {Q_g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {δg : ℝ}
    (hQg : IsContractiveQuantizer Q_g δg)
    (xInit : EuclideanSpace ℝ (Fin d)) (gSeq : ℕ → EuclideanSpace ℝ (Fin d)) {m : ℕ} (hm : 1 ≤ m) :
    ⟪gradient f (singleAdamIterate s Q_g xInit gSeq (m + 1)), adamDelta s gSeq m⟫_ℝ ≤
      ⟪gradient f (singleAdamIterate s Q_g xInit gSeq m), adamDelta s gSeq m⟫_ℝ +
        L * (2 - δg) * ‖adamDelta s gSeq m‖ ^ 2 +
        L * (2 - δg) * ‖singleAdamError s Q_g gSeq m‖ * ‖adamDelta s gSeq m‖ := by
  have hδ1 : δg ≤ 1 := delta_le_one_of_neZero hQg
  obtain ⟨hL, _, hlip⟩ := hasLipschitzGrad_gradient_iff.mp hf
  set xm := singleAdamIterate s Q_g xInit gSeq m
  set xm1 := singleAdamIterate s Q_g xInit gSeq (m + 1)
  set em := singleAdamError s Q_g gSeq m
  set pm := adamPosStep s gSeq m
  set dm := adamDelta s gSeq m
  have hsplit : ⟪gradient f xm1, dm⟫_ℝ =
      ⟪gradient f xm, dm⟫_ℝ + ⟪gradient f xm1 - gradient f xm, dm⟫_ℝ := by
    rw [← inner_add_left, add_sub_cancel]
  have hstep : xm1 - xm = -Q_g (pm + em) := by
    rw [show xm1 = singleAdamIterate s Q_g xInit gSeq m -
      Q_g (adamPosStep s gSeq m + singleAdamError s Q_g gSeq m) from
      singleAdamIterate_succ_of_ge_one s Q_g xInit gSeq hm]
    dsimp only [xm, pm, em]; abel
  have hq_le : ‖Q_g (pm + em)‖ ≤ (2 - δg) * (‖dm‖ + ‖em‖) := by
    calc ‖Q_g (pm + em)‖ ≤ (2 - δg) * ‖pm + em‖ := hQg.norm_apply_le _
      _ ≤ (2 - δg) * (‖pm‖ + ‖em‖) := mul_le_mul_of_nonneg_left (norm_add_le _ _) (by linarith)
      _ = (2 - δg) * (‖dm‖ + ‖em‖) := by rw [norm_adamPosStep]
  have hdiff_le : ⟪gradient f xm1 - gradient f xm, dm⟫_ℝ ≤
      L * (2 - δg) * ‖dm‖ ^ 2 + L * (2 - δg) * ‖em‖ * ‖dm‖ := by
    calc ⟪gradient f xm1 - gradient f xm, dm⟫_ℝ
        ≤ ‖gradient f xm1 - gradient f xm‖ * ‖dm‖ := real_inner_le_norm _ _
      _ ≤ (L * ‖xm1 - xm‖) * ‖dm‖ := mul_le_mul_of_nonneg_right (hlip xm1 xm) (norm_nonneg _)
      _ = (L * ‖Q_g (pm + em)‖) * ‖dm‖ := by rw [hstep, norm_neg]
      _ ≤ (L * ((2 - δg) * (‖dm‖ + ‖em‖))) * ‖dm‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq_le hL) (norm_nonneg _)
      _ = L * (2 - δg) * ‖dm‖ ^ 2 + L * (2 - δg) * ‖em‖ * ‖dm‖ := by ring
  linarith

private theorem virtualIterate_smooth_step {d : ℕ} [NeZero d] {cfg : AdamSchedule}
    (s : StepSchedule cfg) {f : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ}
    (hf : TauCeti.HasLipschitzGrad L f (gradient f))
    {Q_g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {δg : ℝ}
    (hQg : IsContractiveQuantizer Q_g δg)
    (xInit : EuclideanSpace ℝ (Fin d)) (gSeq : ℕ → EuclideanSpace ℝ (Fin d)) {t : ℕ} (ht : 1 ≤ t) :
    f (singleAdamVirtualIterate s Q_g xInit gSeq (t + 1)) -
        f (singleAdamVirtualIterate s Q_g xInit gSeq t) ≤
      ⟪gradient f (singleAdamIterate s Q_g xInit gSeq t), adamDelta s gSeq t⟫_ℝ +
        L * (2 - δg) * ‖adamDelta s gSeq t‖ ^ 2 +
        L * (2 - δg) * ‖singleAdamError s Q_g gSeq t‖ * ‖adamDelta s gSeq t‖ := by
  have hδ1 : δg ≤ 1 := delta_le_one_of_neZero hQg
  obtain ⟨hL, _, hlip⟩ := hasLipschitzGrad_gradient_iff.mp hf
  rw [singleAdamVirtualIterate_succ_of_ge_one s Q_g xInit gSeq ht]
  set xt := singleAdamIterate s Q_g xInit gSeq t
  set xvt := singleAdamVirtualIterate s Q_g xInit gSeq t
  set et := singleAdamError s Q_g gSeq t
  set dt := adamDelta s gSeq t
  have hsm := smooth_add_le hf xvt dt
  have hsplit : ⟪gradient f xvt, dt⟫_ℝ =
      ⟪gradient f xt, dt⟫_ℝ + ⟪gradient f xvt - gradient f xt, dt⟫_ℝ := by
    rw [← inner_add_left, add_sub_cancel]
  have hdiff_eq : xvt - xt = -et := by simp [xvt, xt, et, singleAdamVirtualIterate_def]
  have herr : ⟪gradient f xvt - gradient f xt, dt⟫_ℝ ≤ L * ‖et‖ * ‖dt‖ := by
    calc ⟪gradient f xvt - gradient f xt, dt⟫_ℝ
        ≤ ‖gradient f xvt - gradient f xt‖ * ‖dt‖ := real_inner_le_norm _ _
      _ ≤ (L * ‖xvt - xt‖) * ‖dt‖ := mul_le_mul_of_nonneg_right (hlip xvt xt) (norm_nonneg _)
      _ = L * ‖et‖ * ‖dt‖ := by rw [hdiff_eq, norm_neg]
  have hsq : L / 2 * ‖dt‖ ^ 2 ≤ L * (2 - δg) * ‖dt‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  have hprod : L * ‖et‖ * ‖dt‖ ≤ L * (2 - δg) * ‖et‖ * ‖dt‖ := by
    have h1 : L * 1 ≤ L * (2 - δg) := mul_le_mul_of_nonneg_left (by linarith) hL
    calc L * ‖et‖ * ‖dt‖ = (L * 1) * (‖et‖ * ‖dt‖) := by ring
      _ ≤ (L * (2 - δg)) * (‖et‖ * ‖dt‖) :=
          mul_le_mul_of_nonneg_right h1 (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = L * (2 - δg) * ‖et‖ * ‖dt‖ := by ring
  linarith

private def extendM {cfg : AdamSchedule} (s : StepSchedule cfg) (M : ℕ → ℝ) (T : ℕ) : ℕ → ℝ
  | 0 => 0
  | t + 1 => if t + 1 ≤ T then M (t + 1) else stepRatio s (t + 1) * extendM s M T t

private theorem sum_M_le_of_rec_Icc {cfg : AdamSchedule} (s : StepSchedule cfg)
    (M N R : ℕ → ℝ) (hM0 : M 0 = 0) (T : ℕ)
    (hN_nn : ∀ t ∈ Finset.Icc 1 T, 0 ≤ N t) (hR_nn : ∀ t ∈ Finset.Icc 1 T, 0 ≤ R t)
    (hrec : ∀ t ∈ Finset.Icc 1 T, M t ≤ stepRatio s t * M (t - 1) + N t - R t) :
    ∑ t ∈ Finset.Icc 1 T, M t ≤
      1 / (Real.sqrt cfg.constC1 * (1 - Real.sqrt cfg.gamma)) * ∑ t ∈ Finset.Icc 1 T, N t -
        ∑ t ∈ Finset.Icc 1 T, R t := by
  let N' : ℕ → ℝ := fun t ↦ if t ∈ Finset.Icc 1 T then N t else 0
  let R' : ℕ → ℝ := fun t ↦ if t ∈ Finset.Icc 1 T then R t else 0
  have hM'_eq : ∀ t ≤ T, extendM s M T t = M t := fun t ht ↦ by
    cases t with
    | zero => exact hM0.symm
    | succ n => exact ite_eq_left ht
  have hN'_nn : ∀ t ≥ 1, 0 ≤ N' t := fun t _ ↦ by
    dsimp only [N']; split_ifs with ht; exacts [hN_nn t ht, le_rfl]
  have hR'_nn : ∀ t ≥ 1, 0 ≤ R' t := fun t _ ↦ by
    dsimp only [R']; split_ifs with ht; exacts [hR_nn t ht, le_rfl]
  have hrec' : ∀ t ≥ 1,
      extendM s M T t ≤ stepRatio s t * extendM s M T (t - 1) + N' t - R' t := by
    intro t ht1
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' ht1
    by_cases hnT : n + 1 ≤ T
    · have hmem : n + 1 ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨by omega, hnT⟩
      rw [hM'_eq (n + 1) hnT, Nat.add_sub_cancel, hM'_eq n (by omega)]
      dsimp only [N', R']
      split_ifs
      exact hrec (n + 1) hmem
    · have hnmem : n + 1 ∉ Finset.Icc 1 T := fun h ↦ hnT (Finset.mem_Icc.mp h).2
      change (if n + 1 ≤ T then M (n + 1) else stepRatio s (n + 1) * extendM s M T n) ≤
        stepRatio s (n + 1) * extendM s M T n + N' (n + 1) - R' (n + 1)
      dsimp only [N', R']
      split_ifs
      linarith
  have hmain := sum_M_le_of_rec s (extendM s M T) N' R' rfl hN'_nn hR'_nn hrec' T
  have hsumM : ∑ t ∈ Finset.Icc 1 T, extendM s M T t = ∑ t ∈ Finset.Icc 1 T, M t :=
    Finset.sum_congr rfl fun t ht ↦ hM'_eq t (Finset.mem_Icc.mp ht).2
  have hsumN : ∑ t ∈ Finset.Icc 1 T, N' t = ∑ t ∈ Finset.Icc 1 T, N t :=
    Finset.sum_congr rfl fun t ht ↦ by dsimp only [N']; split_ifs; rfl
  have hsumR : ∑ t ∈ Finset.Icc 1 T, R' t = ∑ t ∈ Finset.Icc 1 T, R t :=
    Finset.sum_congr rfl fun t ht ↦ by dsimp only [R']; split_ifs; rfl
  rwa [hsumM, hsumN, hsumR] at hmain

/-! ### General-Schedule Potential Bound and Lemma 4.6 -/

/-- Unified Lemma 4.6 potential bound for an arbitrary `StepSchedule cfg`, instantiated
below for both decaying step sizes (Lemma 4.6, Theorem 3.1) and constant horizon-dependent
step sizes (Corollary 3.1.1). -/
private theorem sum_gradQuantM_schedule_le
    {Ω : Type*} [m0 : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ m0) {d : ℕ} [NeZero d] {cfg : AdamSchedule} (s : StepSchedule cfg)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ} (hf : TauCeti.HasLipschitzGrad L f (gradient f))
    {Q_g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {δg : ℝ}
    (hQg : IsContractiveQuantizer Q_g δg) (hQg_m : Measurable Q_g)
    (xInit : EuclideanSpace ℝ (Fin d)) (g : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    {G : ℝ} (hG : 0 ≤ G) (T : ℕ)
    (hg_meas : ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ t] (g t))
    (hg_bdd : ∀ t ∈ Finset.Icc 1 T, ∀ᵐ ω ∂μ, ‖g t ω‖ ≤ G)
    (hg_unbiased : ∀ t ∈ Finset.Icc 1 T,
      μ[g t | ℱ (t - 1)] =ᵐ[μ]
        fun ω ↦ gradient f (singleAdamIterate s Q_g xInit (g · ω) t)) :
    ∑ t ∈ Finset.Icc 1 T, gradQuantM μ s f L Q_g δg xInit g t ≤
      1 / (Real.sqrt cfg.constC1 * (1 - Real.sqrt cfg.gamma)) *
        (L * (2 - δg) * G ^ 2 / (cfg.ε * δg) * (∑ t ∈ Finset.Icc 1 T, (s.alphaSeq t) ^ 2) +
          constC2 cfg d G * ∑ t ∈ Finset.Icc 1 T, (1 - s.thetaSeq t)) -
      ((1 - cfg.β) / 2) * ∑ t ∈ Finset.Icc 1 T,
        ∫ ω, weightedSqNorm (condEtaHat μ ℱ s g t ω)
          (gradient f (singleAdamIterate s Q_g xInit (g · ω) t)) ∂μ := by
  have hδ1 : δg ≤ 1 := delta_le_one_of_neZero hQg
  have hL : 0 ≤ L := (hasLipschitzGrad_gradient_iff.mp hf).1
  have hLδ : 0 ≤ L * (2 - δg) := mul_nonneg hL (by linarith)
  let M : ℕ → ℝ := gradQuantM μ s f L Q_g δg xInit g
  let N : ℕ → ℝ := fun t ↦
    L * (2 - δg) * (∫ ω, ‖adamDelta s (g · ω) t‖ ^ 2 ∂μ) +
      L * (2 - δg) * (∫ ω, ‖singleAdamError s Q_g (g · ω) t‖ * ‖adamDelta s (g · ω) t‖ ∂μ) +
      constC2 cfg d G * (1 - s.thetaSeq t)
  let R : ℕ → ℝ := fun t ↦ ((1 - cfg.β) / 2) * ∫ ω, weightedSqNorm (condEtaHat μ ℱ s g t ω)
    (gradient f (singleAdamIterate s Q_g xInit (g · ω) t)) ∂μ
  have hN_nn : ∀ t ∈ Finset.Icc 1 T, 0 ≤ N t := fun t ht ↦ by
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have h1 : 0 ≤ ∫ ω, ‖adamDelta s (g · ω) t‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have h2 : 0 ≤ ∫ ω, ‖singleAdamError s Q_g (g · ω) t‖ * ‖adamDelta s (g · ω) t‖ ∂μ :=
      integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have h3 : 0 ≤ constC2 cfg d G * (1 - s.thetaSeq t) :=
      mul_nonneg (constC2_nonneg cfg d hG) (s.one_sub_thetaSeq_pos ht1).le
    dsimp only [N]; positivity
  have hR_nn : ∀ t ∈ Finset.Icc 1 T, 0 ≤ R t := fun t ht ↦ by
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have h1mb : 0 ≤ (1 - cfg.β) / 2 := div_nonneg (sub_pos.mpr cfg.β_lt_one).le zero_le_two
    exact mul_nonneg h1mb (integral_nonneg fun ω ↦
      weightedSqNorm_nonneg (condEtaHat_nonneg μ ℱ s g ht1 ω) _)
  have hrec : ∀ t ∈ Finset.Icc 1 T, M t ≤ stepRatio s t * M (t - 1) + N t - R t := by
    intro t ht
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have htT : t ≤ T := (Finset.mem_Icc.mp ht).2
    obtain ⟨hint_in, _, _, _, hM_eq⟩ :=
      integrable_gradQuant_pieces ℱ s hf hQg hQg_m xInit g hG hg_meas hg_bdd ht
    obtain ⟨hz_meas, Bz, hBz0, hz_bdd⟩ :=
      singleAdam_grad_meas_bdd ℱ s hf hQg hQg_m xInit g hG hg_meas hg_bdd (t := t) (by omega)
    set z : Ω → EuclideanSpace ℝ (Fin d) :=
      fun ω ↦ gradient f (singleAdamIterate s Q_g xInit (g · ω) t)
    have hdiff_bound :=
      expected_inner_adamDelta_diff_le ℱ s g hg_meas hG hg_bdd ht hz_meas (hg_unbiased t ht)
    have hprev_int : Integrable
        (fun ω ↦ ⟪z ω, stepRatio s t • adamDelta s (g · ω) (t - 1)⟫_ℝ) μ := by
      have hdprev_sm : StronglyMeasurable
          (fun ω ↦ stepRatio s t • adamDelta s (g · ω) (t - 1)) :=
        ((stronglyMeasurable_adamDelta ℱ s g hg_meas (t := t - 1) (by omega)).mono
          (ℱ.le (t - 1))).const_smul (stepRatio s t)
      obtain ⟨Bdp, _, hdp_bdd⟩ := ae_bdd_adamDelta s g hG hg_bdd (t := t - 1) (by omega)
      have hsmul_bdd : ∀ᵐ ω ∂μ,
          ‖stepRatio s t • adamDelta s (g · ω) (t - 1)‖ ≤ stepRatio s t * Bdp := by
        filter_upwards [hdp_bdd] with ω hω
        rw [norm_smul, Real.norm_of_nonneg (stepRatio_nonneg s t)]
        exact mul_le_mul_of_nonneg_left hω (stepRatio_nonneg s t)
      exact integrable_inner_of_bdd (hz_meas.mono (ℱ.le (t - 1))) hdprev_sm hBz0 hz_bdd hsmul_bdd
    have hdiff_int : Integrable
        (fun ω ↦ ⟪z ω, adamDelta s (g · ω) t -
          stepRatio s t • adamDelta s (g · ω) (t - 1)⟫_ℝ) μ := by
      have heq : (fun ω ↦ ⟪z ω, adamDelta s (g · ω) t -
            stepRatio s t • adamDelta s (g · ω) (t - 1)⟫_ℝ) =
          fun ω ↦ ⟪z ω, adamDelta s (g · ω) t⟫_ℝ -
            ⟪z ω, stepRatio s t • adamDelta s (g · ω) (t - 1)⟫_ℝ :=
        funext fun _ ↦ inner_sub_right _ _ _
      rw [heq]; exact hint_in.sub hprev_int
    have hsplit_in : ∫ ω, ⟪z ω, adamDelta s (g · ω) t⟫_ℝ ∂μ =
        (∫ ω, ⟪z ω, stepRatio s t • adamDelta s (g · ω) (t - 1)⟫_ℝ ∂μ) +
          ∫ ω, ⟪z ω, adamDelta s (g · ω) t -
            stepRatio s t • adamDelta s (g · ω) (t - 1)⟫_ℝ ∂μ := by
      rw [← integral_add hprev_int hdiff_int]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      dsimp only; rw [← inner_add_right, add_sub_cancel]
    have hprev_le : ∫ ω, ⟪z ω, stepRatio s t • adamDelta s (g · ω) (t - 1)⟫_ℝ ∂μ ≤
        stepRatio s t * M (t - 1) := by
      rcases eq_or_lt_of_le ht1 with rfl | hgt
      · simp [M, stepRatio_def]
      · obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
        have hm1 : 1 ≤ m := by omega
        have hm_mem : m ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨hm1, by omega⟩
        obtain ⟨_, _, _, hm_rhs_int, _⟩ :=
          integrable_gradQuant_pieces ℱ s hf hQg hQg_m xInit g hG hg_meas hg_bdd hm_mem
        have hdm_sm := (stronglyMeasurable_adamDelta ℱ s g hg_meas (t := m) (by omega)).mono
          (ℱ.le m)
        obtain ⟨_, _, hdm_bdd⟩ := ae_bdd_adamDelta s g hG hg_bdd (t := m) (by omega)
        have hm_lhs_int :=
          integrable_inner_of_bdd (hz_meas.mono (ℱ.le _)) hdm_sm hBz0 hz_bdd hdm_bdd
        have hstep_m : ∫ ω, ⟪z ω, adamDelta s (g · ω) m⟫_ℝ ∂μ ≤ M m := by
          rw [show M m = _ from gradQuantM_of_ge_one μ s f L Q_g δg xInit g hm1]
          exact integral_mono hm_lhs_int hm_rhs_int fun ω ↦
            inner_prev_adamDelta_le s hf hQg xInit (g · ω) hm1
        have hsmul_eq : (∫ ω, ⟪z ω, stepRatio s (m + 1) • adamDelta s (g · ω) m⟫_ℝ ∂μ) =
            stepRatio s (m + 1) * ∫ ω, ⟪z ω, adamDelta s (g · ω) m⟫_ℝ ∂μ := by
          have hfn : (fun ω ↦ ⟪z ω, stepRatio s (m + 1) • adamDelta s (g · ω) m⟫_ℝ) =
              fun ω ↦ stepRatio s (m + 1) * ⟪z ω, adamDelta s (g · ω) m⟫_ℝ :=
            funext fun _ ↦ real_inner_smul_right _ _ _
          rw [hfn, integral_const_mul]
        rw [Nat.add_sub_cancel, hsmul_eq]
        exact mul_le_mul_of_nonneg_left hstep_m (stepRatio_nonneg s (m + 1))
    dsimp only [M, N, R]
    linarith
  have hunroll := sum_M_le_of_rec_Icc s M N R (gradQuantM_zero μ s f L Q_g δg xInit g)
    T hN_nn hR_nn hrec
  have herr_sum_le : ∑ t ∈ Finset.Icc 1 T,
      (∫ ω, ‖singleAdamError s Q_g (g · ω) t‖ * ‖adamDelta s (g · ω) t‖ ∂μ) ≤
        ((1 - δg) / δg) * ∑ t ∈ Finset.Icc 1 T, ∫ ω, ‖adamDelta s (g · ω) t‖ ^ 2 ∂μ := by
    have hint_e : ∀ t ∈ Finset.Icc 1 T, Integrable
        (fun ω ↦ ‖singleAdamError s Q_g (g · ω) t‖ * ‖adamDelta s (g · ω) t‖) μ :=
      fun t ht ↦ (integrable_gradQuant_pieces ℱ s hf hQg hQg_m xInit g hG hg_meas hg_bdd ht).2.2.1
    have hint_d : ∀ t ∈ Finset.Icc 1 T, Integrable
        (fun ω ↦ ‖adamDelta s (g · ω) t‖ ^ 2) μ :=
      fun t ht ↦ (integrable_gradQuant_pieces ℱ s hf hQg hQg_m xInit g hG hg_meas hg_bdd ht).2.1
    rw [← integral_finsetSum _ hint_e, ← integral_finsetSum _ hint_d, ← integral_const_mul]
    refine integral_mono (integrable_finsetSum _ hint_e)
      ((integrable_finsetSum _ hint_d).const_mul _) fun ω ↦ ?_
    simpa only [norm_adamPosStep] using sum_norm_err_mul_norm_delta_le hQg hδ1
      (singleAdamError s Q_g (g · ω)) (adamPosStep s (g · ω))
      (singleAdamError_one s Q_g (g · ω))
      (fun t ht ↦ singleAdamError_succ_of_ge_one s Q_g (g · ω) ht) T
  have hall : ∀ᵐ ω ∂μ, ∀ i ∈ Finset.Icc 1 T, ‖g i ω‖ ≤ G :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr hg_bdd
  have hdelta_sum_le : ∑ t ∈ Finset.Icc 1 T, (∫ ω, ‖adamDelta s (g · ω) t‖ ^ 2 ∂μ) ≤
      (G ^ 2 / cfg.ε) * ∑ t ∈ Finset.Icc 1 T, (s.alphaSeq t) ^ 2 := by
    calc ∑ t ∈ Finset.Icc 1 T, (∫ ω, ‖adamDelta s (g · ω) t‖ ^ 2 ∂μ)
        ≤ ∑ t ∈ Finset.Icc 1 T, G ^ 2 * (s.alphaSeq t) ^ 2 / cfg.ε := by
          refine Finset.sum_le_sum fun t ht ↦ ?_
          have hint_d :=
            (integrable_gradQuant_pieces ℱ s hf hQg hQg_m xInit g hG hg_meas hg_bdd ht).2.1
          have hae : (fun ω ↦ ‖adamDelta s (g · ω) t‖ ^ 2) ≤ᵐ[μ]
              fun _ ↦ G ^ 2 * (s.alphaSeq t) ^ 2 / cfg.ε := by
            filter_upwards [hall] with ω hω using norm_adamDelta_sq_le s (g · ω) hG hω ht
          simpa [probReal_univ] using integral_mono_ae hint_d (integrable_const _) hae
      _ = (G ^ 2 / cfg.ε) * ∑ t ∈ Finset.Icc 1 T, (s.alphaSeq t) ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsumN_le : ∑ t ∈ Finset.Icc 1 T, N t ≤
      L * (2 - δg) * G ^ 2 / (cfg.ε * δg) * (∑ t ∈ Finset.Icc 1 T, (s.alphaSeq t) ^ 2) +
        constC2 cfg d G * ∑ t ∈ Finset.Icc 1 T, (1 - s.thetaSeq t) := by
    have hsplitN : ∑ t ∈ Finset.Icc 1 T, N t =
        L * (2 - δg) * (∑ t ∈ Finset.Icc 1 T, ∫ ω, ‖adamDelta s (g · ω) t‖ ^ 2 ∂μ) +
          L * (2 - δg) * (∑ t ∈ Finset.Icc 1 T,
            ∫ ω, ‖singleAdamError s Q_g (g · ω) t‖ * ‖adamDelta s (g · ω) t‖ ∂μ) +
          constC2 cfg d G * ∑ t ∈ Finset.Icc 1 T, (1 - s.thetaSeq t) := by
      simp only [N, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hcomb : L * (2 - δg) + L * (2 - δg) * ((1 - δg) / δg) = L * (2 - δg) / δg := by
      field_simp [hQg.pos.ne']; ring
    have h12 : L * (2 - δg) * (∑ t ∈ Finset.Icc 1 T, ∫ ω, ‖adamDelta s (g · ω) t‖ ^ 2 ∂μ) +
          L * (2 - δg) * (∑ t ∈ Finset.Icc 1 T,
            ∫ ω, ‖singleAdamError s Q_g (g · ω) t‖ * ‖adamDelta s (g · ω) t‖ ∂μ) ≤
        (L * (2 - δg) / δg) * ∑ t ∈ Finset.Icc 1 T, ∫ ω, ‖adamDelta s (g · ω) t‖ ^ 2 ∂μ := by
      have hmul := mul_le_mul_of_nonneg_left herr_sum_le hLδ
      linarith [hmul,
        show L * (2 - δg) * (∑ t ∈ Finset.Icc 1 T, ∫ ω, ‖adamDelta s (g · ω) t‖ ^ 2 ∂μ) +
          L * (2 - δg) * (((1 - δg) / δg) *
            ∑ t ∈ Finset.Icc 1 T, ∫ ω, ‖adamDelta s (g · ω) t‖ ^ 2 ∂μ) =
          (L * (2 - δg) + L * (2 - δg) * ((1 - δg) / δg)) *
            ∑ t ∈ Finset.Icc 1 T, ∫ ω, ‖adamDelta s (g · ω) t‖ ^ 2 ∂μ by ring,
        congrArg (· * ∑ t ∈ Finset.Icc 1 T, ∫ ω, ‖adamDelta s (g · ω) t‖ ^ 2 ∂μ) hcomb]
    have h13 : (L * (2 - δg) / δg) *
          (∑ t ∈ Finset.Icc 1 T, ∫ ω, ‖adamDelta s (g · ω) t‖ ^ 2 ∂μ) ≤
        L * (2 - δg) * G ^ 2 / (cfg.ε * δg) * ∑ t ∈ Finset.Icc 1 T, (s.alphaSeq t) ^ 2 := by
      calc (L * (2 - δg) / δg) * (∑ t ∈ Finset.Icc 1 T, ∫ ω, ‖adamDelta s (g · ω) t‖ ^ 2 ∂μ)
          ≤ (L * (2 - δg) / δg) * ((G ^ 2 / cfg.ε) * ∑ t ∈ Finset.Icc 1 T, (s.alphaSeq t) ^ 2) :=
            mul_le_mul_of_nonneg_left hdelta_sum_le (div_nonneg hLδ hQg.pos.le)
        _ = L * (2 - δg) * G ^ 2 / (cfg.ε * δg) * ∑ t ∈ Finset.Icc 1 T, (s.alphaSeq t) ^ 2 := by
            ring
    linarith
  have hsumR_eq : ∑ t ∈ Finset.Icc 1 T, R t =
      ((1 - cfg.β) / 2) * ∑ t ∈ Finset.Icc 1 T,
        ∫ ω, weightedSqNorm (condEtaHat μ ℱ s g t ω)
          (gradient f (singleAdamIterate s Q_g xInit (g · ω) t)) ∂μ := by
    simp only [R, ← Finset.mul_sum]
  have hcoeff_nn : 0 ≤ 1 / (Real.sqrt cfg.constC1 * (1 - Real.sqrt cfg.gamma)) :=
    div_nonneg zero_le_one
      (mul_pos (Real.sqrt_pos.mpr cfg.constC1_pos) cfg.one_sub_sqrt_gamma_pos).le
  linarith [mul_le_mul_of_nonneg_left hsumN_le hcoeff_nn]

/-- **Lemma 4.6** (`sample-acmsmall.tex:660-883`): upper bound on `∑_{t=1}^T M_t` along the
decaying step-size schedule `α_t = α / √t`, `θ_t = 1 - θ / t`. -/
theorem sum_gradQuantM_le
    {Ω : Type*} [m0 : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ m0) {d : ℕ} [NeZero d] (cfg : AdamSchedule)
    (β_seq : ℕ → ℝ) (hβ0 : ∀ t ≥ 1, 0 ≤ β_seq t) (hβ1 : ∀ t ≥ 1, β_seq t ≤ cfg.β)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ} (hf : TauCeti.HasLipschitzGrad L f (gradient f))
    {Q_g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {δg : ℝ}
    (hQg : IsContractiveQuantizer Q_g δg) (hQg_m : Measurable Q_g)
    (xInit : EuclideanSpace ℝ (Fin d)) (g : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    {G : ℝ} (hG : 0 ≤ G) (T : ℕ)
    (hg_meas : ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ t] (g t))
    (hg_bdd : ∀ t ∈ Finset.Icc 1 T, ∀ᵐ ω ∂μ, ‖g t ω‖ ≤ G)
    (hg_unbiased : ∀ t ∈ Finset.Icc 1 T,
      μ[g t | ℱ (t - 1)] =ᵐ[μ]
        fun ω ↦ gradient f
          (singleAdamIterate (cfg.decaySchedule β_seq hβ0 hβ1) Q_g xInit (g · ω) t)) :
    ∑ t ∈ Finset.Icc 1 T,
        gradQuantM μ (cfg.decaySchedule β_seq hβ0 hβ1) f L Q_g δg xInit g t ≤
      1 / (Real.sqrt cfg.constC1 * (1 - Real.sqrt cfg.gamma)) *
        (L * (2 - δg) * G ^ 2 * cfg.α ^ 2 / (cfg.ε * δg) + constC2 cfg d G * cfg.θ) *
        (∑ t ∈ Finset.Icc 1 T, (1 : ℝ) / t) -
      ((1 - cfg.β) / 2) * ∑ t ∈ Finset.Icc 1 T,
        ∫ ω, weightedSqNorm (condEtaHat μ ℱ (cfg.decaySchedule β_seq hβ0 hβ1) g t ω)
          (gradient f
            (singleAdamIterate (cfg.decaySchedule β_seq hβ0 hβ1) Q_g xInit (g · ω) t)) ∂μ := by
  let s := cfg.decaySchedule β_seq hβ0 hβ1
  have hmain := sum_gradQuantM_schedule_le ℱ s hf hQg hQg_m xInit g hG T hg_meas hg_bdd hg_unbiased
  have hα_sum : ∑ t ∈ Finset.Icc 1 T, (s.alphaSeq t) ^ 2 =
      cfg.α ^ 2 * ∑ t ∈ Finset.Icc 1 T, (1 : ℝ) / t := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
    change (cfg.alphaAt t) ^ 2 = cfg.α ^ 2 * ((1 : ℝ) / t)
    rw [AdamSchedule.alphaAt_def, div_pow, Real.sq_sqrt (Nat.cast_nonneg t)]; ring
  have hθ_sum : ∑ t ∈ Finset.Icc 1 T, (1 - s.thetaSeq t) =
      cfg.θ * ∑ t ∈ Finset.Icc 1 T, (1 : ℝ) / t := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
    change 1 - cfg.thetaAt t = cfg.θ * ((1 : ℝ) / t)
    rw [AdamSchedule.one_sub_thetaAt]; ring
  rw [hα_sum, hθ_sum] at hmain
  have hfactor : 1 / (Real.sqrt cfg.constC1 * (1 - Real.sqrt cfg.gamma)) *
      (L * (2 - δg) * G ^ 2 / (cfg.ε * δg) * (cfg.α ^ 2 * ∑ t ∈ Finset.Icc 1 T, (1 : ℝ) / t) +
        constC2 cfg d G * (cfg.θ * ∑ t ∈ Finset.Icc 1 T, (1 : ℝ) / t)) =
      1 / (Real.sqrt cfg.constC1 * (1 - Real.sqrt cfg.gamma)) *
        (L * (2 - δg) * G ^ 2 * cfg.α ^ 2 / (cfg.ε * δg) + constC2 cfg d G * cfg.θ) *
        (∑ t ∈ Finset.Icc 1 T, (1 : ℝ) / t) := by ring
  rwa [hfactor] at hmain

/-! ### Virtual-Iterate Telescoping, Theorem 3.1, and Corollary 3.1.1 -/

private theorem sum_Icc_sub (A : ℕ → ℝ) {T : ℕ} (hT : 1 ≤ T) :
    ∑ t ∈ Finset.Icc 1 T, (A (t + 1) - A t) = A (T + 1) - A 1 := by
  induction T, hT using Nat.le_induction with
  | base => simp
  | succ n _ ih =>
    have hsplit : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), ih]; ring

/-- **Lemma 4.3** (`sample-acmsmall.tex:592-618`): concrete uniform-stopping bound directly
on `singleAdamIterate`, `condEtaHat`, and `μ.prod (uniformIccMeasure T)`, discharging the
moment-sum bound and slice integrability internally from `‖g t ω‖ ≤ G`. -/
theorem singleAdam_avg_expected_norm_sq_le
    {Ω : Type*} [m0 : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ m0) {d : ℕ} {cfg : AdamSchedule} (s : StepSchedule cfg)
    {T : ℕ} (hT : 1 ≤ T) (hαT : cfg.α / Real.sqrt T ≤ s.alphaSeq T)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ}
    (hf : TauCeti.HasLipschitzGrad L f (gradient f))
    {Q_g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {δg : ℝ}
    (hQg : IsContractiveQuantizer Q_g δg) (hQg_m : Measurable Q_g)
    (xInit : EuclideanSpace ℝ (Fin d)) (g : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    {G : ℝ} (hG : 0 ≤ G)
    (hg_meas : ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ t] (g t))
    (hg_bdd : ∀ t ∈ Finset.Icc 1 T, ∀ᵐ ω ∂μ, ‖g t ω‖ ≤ G) :
    ∫ p, ‖gradient f (singleAdamIterate s Q_g xInit (g · p.1) p.2)‖ ^ 2
        ∂(μ.prod (uniformIccMeasure T)) ≤
      Real.sqrt (G ^ 2 + cfg.ε * d) / (cfg.α * Real.sqrt T) *
        ∑ t ∈ Finset.Icc 1 T, ∫ ω, weightedSqNorm (condEtaHat μ ℱ s g t ω)
          (gradient f (singleAdamIterate s Q_g xInit (g · ω) t)) ∂μ := by
  have hint_grad_sq : ∀ t ∈ Finset.Icc 1 T,
      Integrable (fun ω ↦ ‖gradient f (singleAdamIterate s Q_g xInit (g · ω) t)‖ ^ 2) μ := by
    intro t ht
    obtain ⟨hg_sm, _, _, hg_bdd'⟩ := singleAdam_grad_meas_bdd ℱ s hf hQg hQg_m xInit g hG
      hg_meas hg_bdd (t := t) (by have := (Finset.mem_Icc.mp ht).2; omega)
    exact integrable_norm_sq_of_bdd (hg_sm.mono (ℱ.le (t - 1))) hg_bdd'
  have hint_eta : ∀ t ∈ Finset.Icc 1 T, Integrable
      (fun ω ↦ weightedSqNorm (condEtaHat μ ℱ s g t ω)
        (gradient f (singleAdamIterate s Q_g xInit (g · ω) t))) μ := by
    intro t ht
    obtain ⟨hz_meas, _, _, hz_bdd⟩ := singleAdam_grad_meas_bdd ℱ s hf hQg hQg_m xInit g hG
      hg_meas hg_bdd (t := t) (by have := (Finset.mem_Icc.mp ht).2; omega)
    exact integrable_weightedSqNorm_condEtaHat ℱ s g hg_meas ht hz_meas hz_bdd
  have hprod_eq := integral_prod_uniformIccMeasure hT
    (F := fun p ↦ ‖gradient f (singleAdamIterate s Q_g xInit (g · p.1) p.2)‖ ^ 2) hint_grad_sq
  rw [hprod_eq]
  exact avg_expected_norm_sq_le s T hT hαT (condVh μ ℱ s g) (condEtaHat μ ℱ s g)
    (fun t ω ↦ gradient f (singleAdamIterate s Q_g xInit (g · ω) t)) G
    (fun t ht ↦ Filter.Eventually.of_forall fun ω k ↦
      condVh_nonneg μ ℱ s g (Finset.mem_Icc.mp ht).1 ω k)
    (fun t ht ↦ sum_condVh_ae_le ℱ s g hg_meas hg_bdd ht)
    (fun t _ ω k ↦ condEtaHat_def μ ℱ s g t ω k) hint_grad_sq hint_eta

/-- Shared virtual-iterate telescoping and uniform-stopping reduction for any `StepSchedule cfg`
with `α / √T ≤ s.alphaSeq T`, used by both Theorem 3.1 (`gradQuant_convergence`) and
Corollary 3.1.1 (`gradQuant_constLR_convergence`). -/
private theorem gradQuant_schedule_convergence_of_sum_bound
    {Ω : Type*} [m0 : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ m0) {d : ℕ} [NeZero d] {cfg : AdamSchedule} (s : StepSchedule cfg)
    {T : ℕ} (hT : 1 ≤ T) (hαT : cfg.α / Real.sqrt T ≤ s.alphaSeq T)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {L fStar : ℝ}
    (hf : TauCeti.HasLipschitzGrad L f (gradient f)) (hf_low : ∀ x, fStar ≤ f x)
    {Q_g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {δg : ℝ}
    (hQg : IsContractiveQuantizer Q_g δg) (hQg_m : Measurable Q_g)
    (xInit : EuclideanSpace ℝ (Fin d)) (g : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    {G : ℝ} (hG : 0 ≤ G)
    (hg_meas : ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ t] (g t))
    (hg_bdd : ∀ t ∈ Finset.Icc 1 T, ∀ᵐ ω ∂μ, ‖g t ω‖ ≤ G) {Bsum : ℝ}
    (hM_bound : ∑ t ∈ Finset.Icc 1 T, gradQuantM μ s f L Q_g δg xInit g t ≤
      Bsum - ((1 - cfg.β) / 2) * ∑ t ∈ Finset.Icc 1 T,
        ∫ ω, weightedSqNorm (condEtaHat μ ℱ s g t ω)
          (gradient f (singleAdamIterate s Q_g xInit (g · ω) t)) ∂μ) :
    ∫ p, ‖gradient f (singleAdamIterate s Q_g xInit (g · p.1) p.2)‖ ^ 2
        ∂(μ.prod (uniformIccMeasure T)) ≤
      2 * Real.sqrt (G ^ 2 + cfg.ε * d) / ((1 - cfg.β) * cfg.α * Real.sqrt T) *
        (f xInit - fStar + Bsum) := by
  have hvirt_int : ∀ t ≤ T + 1,
      Integrable (fun ω ↦ f (singleAdamVirtualIterate s Q_g xInit (g · ω) t)) μ := by
    intro t ht
    have hx_sm := (stronglyMeasurable_singleAdamIterate ℱ s hQg_m xInit g hg_meas ht).mono
      (ℱ.le (t - 1))
    have he_sm := (stronglyMeasurable_singleAdamError ℱ s hQg_m g hg_meas ht).mono
      (ℱ.le (t - 1))
    have hv_sm : StronglyMeasurable
        (fun ω ↦ singleAdamVirtualIterate s Q_g xInit (g · ω) t) := by
      have heq : (fun ω ↦ singleAdamVirtualIterate s Q_g xInit (g · ω) t) =
          fun ω ↦ singleAdamIterate s Q_g xInit (g · ω) t - singleAdamError s Q_g (g · ω) t :=
        funext fun ω ↦ singleAdamVirtualIterate_def s Q_g xInit (g · ω) t
      rw [heq]; exact hx_sm.sub he_sm
    obtain ⟨Bx, _, he_bdd, hx_bdd⟩ := ae_bdd_singleAdam s hQg xInit g hG hg_bdd t ht
    have hv_bdd : ∀ᵐ ω ∂μ, ‖singleAdamVirtualIterate s Q_g xInit (g · ω) t‖ ≤ Bx + Bx := by
      filter_upwards [hx_bdd, he_bdd] with ω hxω heω
      rw [singleAdamVirtualIterate_def]
      exact (norm_sub_le _ _).trans (add_le_add hxω heω)
    exact integrable_apply_of_bdd hf hv_sm hv_bdd
  have hstep_int_le : ∀ t ∈ Finset.Icc 1 T,
      (∫ ω, f (singleAdamVirtualIterate s Q_g xInit (g · ω) (t + 1)) ∂μ) -
        (∫ ω, f (singleAdamVirtualIterate s Q_g xInit (g · ω) t) ∂μ) ≤
      gradQuantM μ s f L Q_g δg xInit g t := by
    intro t ht
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have htT : t ≤ T := (Finset.mem_Icc.mp ht).2
    have hi1 := hvirt_int (t + 1) (by omega)
    have hi0 := hvirt_int t (by omega)
    obtain ⟨_, _, _, hrhs_int, _⟩ :=
      integrable_gradQuant_pieces ℱ s hf hQg hQg_m xInit g hG hg_meas hg_bdd ht
    rw [← integral_sub hi1 hi0, gradQuantM_of_ge_one μ s f L Q_g δg xInit g ht1]
    exact integral_mono (hi1.sub hi0) hrhs_int fun ω ↦
      virtualIterate_smooth_step s hf hQg xInit (g · ω) ht1
  have htele : fStar - f xInit ≤
      ∑ t ∈ Finset.Icc 1 T, gradQuantM μ s f L Q_g δg xInit g t := by
    have hsum := Finset.sum_le_sum hstep_int_le
    rw [sum_Icc_sub (fun t ↦ ∫ ω, f (singleAdamVirtualIterate s Q_g xInit (g · ω) t) ∂μ) hT]
      at hsum
    have h1 : (∫ ω, f (singleAdamVirtualIterate s Q_g xInit (g · ω) 1) ∂μ) = f xInit := by
      simp [probReal_univ]
    have hlow : fStar ≤ ∫ ω, f (singleAdamVirtualIterate s Q_g xInit (g · ω) (T + 1)) ∂μ := by
      simpa [probReal_univ] using
        integral_mono (integrable_const fStar) (hvirt_int (T + 1) le_rfl) fun _ ↦ hf_low _
    linarith
  set S_eta := ∑ t ∈ Finset.Icc 1 T, ∫ ω, weightedSqNorm (condEtaHat μ ℱ s g t ω)
    (gradient f (singleAdamIterate s Q_g xInit (g · ω) t)) ∂μ
  have h1mb_pos : 0 < 1 - cfg.β := sub_pos.mpr cfg.β_lt_one
  have hS_eta_le : S_eta ≤ (2 / (1 - cfg.β)) * (f xInit - fStar + Bsum) := by
    have hlin : ((1 - cfg.β) / 2) * S_eta ≤ f xInit - fStar + Bsum := by linarith [htele, hM_bound]
    calc S_eta = (2 / (1 - cfg.β)) * (((1 - cfg.β) / 2) * S_eta) := by field_simp [h1mb_pos.ne']
      _ ≤ (2 / (1 - cfg.β)) * (f xInit - fStar + Bsum) :=
          mul_le_mul_of_nonneg_left hlin (by positivity)
  have hft := singleAdam_avg_expected_norm_sq_le ℱ s hT hαT hf hQg hQg_m xInit g hG
    hg_meas hg_bdd
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hsqT_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hTpos
  have hcoeff_nn : 0 ≤ Real.sqrt (G ^ 2 + cfg.ε * d) / (cfg.α * Real.sqrt T) :=
    div_nonneg (Real.sqrt_nonneg _) (mul_pos cfg.α_pos hsqT_pos).le
  calc ∫ p, ‖gradient f (singleAdamIterate s Q_g xInit (g · p.1) p.2)‖ ^ 2
          ∂(μ.prod (uniformIccMeasure T))
      ≤ Real.sqrt (G ^ 2 + cfg.ε * d) / (cfg.α * Real.sqrt T) * S_eta := hft
    _ ≤ Real.sqrt (G ^ 2 + cfg.ε * d) / (cfg.α * Real.sqrt T) *
          ((2 / (1 - cfg.β)) * (f xInit - fStar + Bsum)) :=
        mul_le_mul_of_nonneg_left hS_eta_le hcoeff_nn
    _ = 2 * Real.sqrt (G ^ 2 + cfg.ε * d) / ((1 - cfg.β) * cfg.α * Real.sqrt T) *
          (f xInit - fStar + Bsum) := by
        field_simp [cfg.α_pos.ne', hsqT_pos.ne', h1mb_pos.ne']

/-- **Theorem 3.1** (`sample-acmsmall.tex:363-375, 901-930`): convergence rate of single-machine
Quantized Generic Adam with gradient quantization and error feedback (`Q_x = id`) under decaying
step sizes `α_t = α / √t` and `θ_t = 1 - θ / t`. -/
theorem gradQuant_convergence
    {Ω : Type*} [m0 : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ m0) {d : ℕ} [NeZero d] (cfg : AdamSchedule)
    (β_seq : ℕ → ℝ) (hβ0 : ∀ t ≥ 1, 0 ≤ β_seq t) (hβ1 : ∀ t ≥ 1, β_seq t ≤ cfg.β)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {L fStar : ℝ}
    (hf : TauCeti.HasLipschitzGrad L f (gradient f)) (hf_low : ∀ x, fStar ≤ f x)
    {Q_g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {δg : ℝ}
    (hQg : IsContractiveQuantizer Q_g δg) (hQg_m : Measurable Q_g)
    (xInit : EuclideanSpace ℝ (Fin d))
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) {T : ℕ} (hT : 1 ≤ T) {G : ℝ} (hG : 0 ≤ G)
    (hg_meas : ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ t] (g t))
    (hg_bdd : ∀ t ∈ Finset.Icc 1 T, ∀ᵐ ω ∂μ, ‖g t ω‖ ≤ G)
    (hg_unbiased : ∀ t ∈ Finset.Icc 1 T,
      μ[g t | ℱ (t - 1)] =ᵐ[μ]
        fun ω ↦ gradient f
          (singleAdamIterate (cfg.decaySchedule β_seq hβ0 hβ1) Q_g xInit (g · ω) t)) :
    ∫ p, ‖gradient f
        (singleAdamIterate (cfg.decaySchedule β_seq hβ0 hβ1) Q_g xInit (g · p.1) p.2)‖ ^ 2
        ∂(μ.prod (uniformIccMeasure T)) ≤
      (constC cfg d G (f xInit) fStar +
        constCPrime cfg d L G δg * ∑ t ∈ Finset.Icc 1 T, (1 : ℝ) / t) / Real.sqrt T := by
  let s := cfg.decaySchedule β_seq hβ0 hβ1
  have hMt := sum_gradQuantM_le ℱ cfg β_seq hβ0 hβ1 hf hQg hQg_m xInit g hG T
    hg_meas hg_bdd hg_unbiased
  rw [← constC3_def cfg d L G δg] at hMt
  have hconv := gradQuant_schedule_convergence_of_sum_bound ℱ s hT le_rfl hf hf_low
    hQg hQg_m xInit g hG hg_meas hg_bdd hMt
  have h1mb : 1 - cfg.β ≠ 0 := (sub_pos.mpr cfg.β_lt_one).ne'
  have hsqT : Real.sqrt T ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hT)).ne'
  have heq : 2 * Real.sqrt (G ^ 2 + cfg.ε * d) / ((1 - cfg.β) * cfg.α * Real.sqrt T) *
        (f xInit - fStar + constC3 cfg d L G δg * ∑ t ∈ Finset.Icc 1 T, (1 : ℝ) / t) =
      (constC cfg d G (f xInit) fStar +
        constCPrime cfg d L G δg * ∑ t ∈ Finset.Icc 1 T, (1 : ℝ) / t) / Real.sqrt T := by
    rw [constC_def, constCPrime_def]; field_simp [h1mb, cfg.α_pos.ne', hsqT]
  rwa [heq] at hconv

/-- **Corollary 3.1.1 (Constant-LR Rate)** (`sample-acmsmall.tex:377-395, 935-957`): convergence
bound for single-machine gradient-quantized Adam with constant horizon-dependent parameters
`α_t = α / √T` and `θ_t = 1 - θ / T` (`θ' ≤ 1 - θ / T`). -/
theorem gradQuant_constLR_convergence
    {Ω : Type*} [m0 : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ m0) {d : ℕ} [NeZero d] (cfg : AdamSchedule)
    {T : ℕ} (hT1 : 1 ≤ T) (hTθ : cfg.θ' ≤ 1 - cfg.θ / T)
    (β_seq : ℕ → ℝ) (hβ0 : ∀ t ≥ 1, 0 ≤ β_seq t) (hβ1 : ∀ t ≥ 1, β_seq t ≤ cfg.β)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {L fStar : ℝ}
    (hf : TauCeti.HasLipschitzGrad L f (gradient f)) (hf_low : ∀ x, fStar ≤ f x)
    {Q_g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {δg : ℝ}
    (hQg : IsContractiveQuantizer Q_g δg) (hQg_m : Measurable Q_g)
    (xInit : EuclideanSpace ℝ (Fin d)) (g : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    {G : ℝ} (hG : 0 ≤ G)
    (hg_meas : ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ t] (g t))
    (hg_bdd : ∀ t ∈ Finset.Icc 1 T, ∀ᵐ ω ∂μ, ‖g t ω‖ ≤ G)
    (hg_unbiased : ∀ t ∈ Finset.Icc 1 T,
      μ[g t | ℱ (t - 1)] =ᵐ[μ]
        fun ω ↦ gradient f
          (singleAdamIterate (cfg.constSchedule T hT1 hTθ β_seq hβ0 hβ1)
            Q_g xInit (g · ω) t)) :
    ∫ p, ‖gradient f
        (singleAdamIterate (cfg.constSchedule T hT1 hTθ β_seq hβ0 hβ1)
          Q_g xInit (g · p.1) p.2)‖ ^ 2
        ∂(μ.prod (uniformIccMeasure T)) ≤
      (constC cfg d G (f xInit) fStar + constCPrime cfg d L G δg) / Real.sqrt T := by
  let s := cfg.constSchedule T hT1 hTθ β_seq hβ0 hβ1
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT1
  have hMt := sum_gradQuantM_schedule_le ℱ s hf hQg hQg_m xInit g hG T
    hg_meas hg_bdd hg_unbiased
  have hα_sum : ∑ t ∈ Finset.Icc 1 T, (s.alphaSeq t) ^ 2 = cfg.α ^ 2 := by
    change ∑ _t ∈ Finset.Icc 1 T, (cfg.α / Real.sqrt T) ^ 2 = cfg.α ^ 2
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, div_pow,
      Real.sq_sqrt hTpos.le, mul_div_cancel₀ _ hTpos.ne']
  have hθ_sum : ∑ t ∈ Finset.Icc 1 T, (1 - s.thetaSeq t) = cfg.θ := by
    change ∑ _t ∈ Finset.Icc 1 T, (1 - (1 - cfg.θ / T)) = cfg.θ
    simp only [sub_sub_cancel, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    exact mul_div_cancel₀ _ hTpos.ne'
  rw [hα_sum, hθ_sum, show L * (2 - δg) * G ^ 2 / (cfg.ε * δg) * cfg.α ^ 2 =
    L * (2 - δg) * G ^ 2 * cfg.α ^ 2 / (cfg.ε * δg) by ring, ← constC3_def cfg d L G δg] at hMt
  have hconv := gradQuant_schedule_convergence_of_sum_bound ℱ s hT1 le_rfl hf hf_low
    hQg hQg_m xInit g hG hg_meas hg_bdd hMt
  have h1mb : 1 - cfg.β ≠ 0 := (sub_pos.mpr cfg.β_lt_one).ne'
  have hsqT : Real.sqrt T ≠ 0 := (Real.sqrt_pos.mpr hTpos).ne'
  have heq : 2 * Real.sqrt (G ^ 2 + cfg.ε * d) / ((1 - cfg.β) * cfg.α * Real.sqrt T) *
        (f xInit - fStar + constC3 cfg d L G δg) =
      (constC cfg d G (f xInit) fStar + constCPrime cfg d L G δg) / Real.sqrt T := by
    rw [constC_def, constCPrime_def]; field_simp [h1mb, cfg.α_pos.ne', hsqT]
  rwa [heq] at hconv

/-- **Corollary 3.1.1 (`O(1 / ξ^2)` Sample Complexity)** (`sample-acmsmall.tex:377-395, 935-957`):
for any target precision `ξ > 0` and horizon `T` above the explicit `O(1 / ξ^2)` threshold, the
constant horizon-dependent schedule achieves `𝔼[‖∇f(x_τ^T)‖^2] ≤ ξ`. -/
theorem gradQuant_sample_complexity
    {Ω : Type*} [m0 : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ m0) {d : ℕ} [NeZero d] (cfg : AdamSchedule)
    (β_seq : ℕ → ℝ) (hβ0 : ∀ t ≥ 1, 0 ≤ β_seq t) (hβ1 : ∀ t ≥ 1, β_seq t ≤ cfg.β)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {L fStar : ℝ}
    (hf : TauCeti.HasLipschitzGrad L f (gradient f)) (hf_low : ∀ x, fStar ≤ f x)
    {Q_g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {δg : ℝ}
    (hQg : IsContractiveQuantizer Q_g δg) (hQg_m : Measurable Q_g)
    (xInit : EuclideanSpace ℝ (Fin d)) {G : ℝ} (hG : 0 ≤ G) {ξ : ℝ} (hξ : 0 < ξ) {T : ℕ}
    (hT : max 1 (max ⌈cfg.θ / (1 - cfg.θ')⌉₊
      ⌈((constC cfg d G (f xInit) fStar + constCPrime cfg d L G δg) / ξ) ^ 2⌉₊) ≤ T) :
    ∃ (hT1 : 1 ≤ T) (hTθ : cfg.θ' ≤ 1 - cfg.θ / T),
      ∀ (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)),
        (∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ t] (g t)) →
        (∀ t ∈ Finset.Icc 1 T, ∀ᵐ ω ∂μ, ‖g t ω‖ ≤ G) →
        (∀ t ∈ Finset.Icc 1 T,
          μ[g t | ℱ (t - 1)] =ᵐ[μ]
            fun ω ↦ gradient f
              (singleAdamIterate (cfg.constSchedule T hT1 hTθ β_seq hβ0 hβ1)
                Q_g xInit (g · ω) t)) →
        ∫ p, ‖gradient f
            (singleAdamIterate (cfg.constSchedule T hT1 hTθ β_seq hβ0 hβ1)
              Q_g xInit (g · p.1) p.2)‖ ^ 2
            ∂(μ.prod (uniformIccMeasure T)) ≤ ξ := by
  have hT1 : 1 ≤ T := (le_max_left 1 _).trans hT
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT1
  have hTθ : cfg.θ' ≤ 1 - cfg.θ / T := by
    have hc : ⌈cfg.θ / (1 - cfg.θ')⌉₊ ≤ T :=
      (le_max_left _ _).trans ((le_max_right 1 _).trans hT)
    have hge : cfg.θ / (1 - cfg.θ') ≤ (T : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hc)
    rw [le_sub_comm, div_le_iff₀ hTpos]
    rwa [div_le_iff₀ (sub_pos.mpr cfg.θ'_lt_one), mul_comm] at hge
  refine ⟨hT1, hTθ, fun g hg_meas hg_bdd hg_unbiased ↦ ?_⟩
  have hrate := gradQuant_constLR_convergence ℱ cfg hT1 hTθ β_seq hβ0 hβ1 hf hf_low
    hQg hQg_m xInit g hG hg_meas hg_bdd hg_unbiased
  set K := constC cfg d G (f xInit) fStar + constCPrime cfg d L G δg
  refine hrate.trans ?_
  rcases le_or_gt K 0 with hK | hK
  · exact (div_nonpos_of_nonpos_of_nonneg hK (Real.sqrt_nonneg _)).trans hξ.le
  · have hc : ⌈(K / ξ) ^ 2⌉₊ ≤ T := (le_max_right _ _).trans ((le_max_right 1 _).trans hT)
    have hsq_le : (K / ξ) ^ 2 ≤ (T : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hc)
    have hsqrt_le : K / ξ ≤ Real.sqrt T := by
      simpa [Real.sqrt_sq (div_nonneg hK.le hξ.le)] using Real.sqrt_le_sqrt hsq_le
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hTpos)]
    linarith [(div_le_iff₀ hξ).mp hsqrt_le]

end Papers.arxiv_2004_14180
