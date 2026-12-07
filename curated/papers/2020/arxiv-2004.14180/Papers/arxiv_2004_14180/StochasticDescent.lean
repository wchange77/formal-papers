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

public import Papers.arxiv_2004_14180.Algorithms
public import Papers.arxiv_2004_14180.DescentAlgebra

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Papers.arxiv_2004_14180.DescentTerms

/-!
# Conditional Second-Moment Proxy and One-Step Stochastic Adam Descent

Shared stochastic expectation analysis for "Quantized Adam with Error Feedback"
(`arXiv:2004.14180v2`, `sample-acmsmall.tex`):

- `Papers.arxiv_2004_14180.condSigmaSq`, `condSigma`, `condVh`, `condEtaHat`:
  filtration-conditioned second-moment proxy `σ_t^2 = 𝔼[g_t^2 | ℱ_{t-1}]`,
  `v̂_t = θ_t v_{t-1} + (1 - θ_t) σ_t^2`, and `η̂_t = α_t / √(v̂_t + ε)` (Notations 1–3).
- `Papers.arxiv_2004_14180.expected_inner_adamDelta_diff_le`: unified one-step conditional
  descent bound
  `𝔼⟪z_t, Δ_t - r_t Δ_{t-1}⟫ ≤ -((1 - β) / 2) 𝔼[‖z_t‖_{η̂_t}^2] + C_2 (1 - θ_t)`
  shared across Theorems 3.1–3.3 and Corollaries 3.1.1, 3.2.1, and 3.3.1.

## Source correspondence

- `sample-acmsmall.tex` (arXiv:2004.14180v2): Notations 1–3 (`L533-541`, `L963-966`,
  `L1100-1113`), Eq. (3) (`L714-847`), Eq. (4) (`L1000-1028`), Eq. (5) (`L1187-1215`),
  and Lemma 4.10 (`L1129-1154`).
-/

public section

noncomputable section

open MeasureTheory InnerProductSpace Filter
open scoped Topology

namespace Papers.arxiv_2004_14180

/-! ### Conditional Variance and Effective Step-Size Proxy (`Notations 1–3`) -/

/-- Coordinate conditional second moment `σ_{t,k}^2 = max(0, 𝔼[g_{t,k}^2 | ℱ_{t-1}])`. -/
def condSigmaSq {Ω : Type*} {m0 : MeasurableSpace Ω} (μ : Measure Ω) (ℱ : Filtration ℕ m0)
    {d : ℕ} (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) (k : Fin d) : ℝ :=
  max 0 ((μ[fun ω' ↦ (g t ω' k) ^ 2 | ℱ (t - 1)]) ω)

theorem condSigmaSq_def {Ω : Type*} {m0 : MeasurableSpace Ω} (μ : Measure Ω)
    (ℱ : Filtration ℕ m0) {d : ℕ} (g : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ω : Ω) (k : Fin d) :
    condSigmaSq μ ℱ g t ω k = max 0 ((μ[fun ω' ↦ (g t ω' k) ^ 2 | ℱ (t - 1)]) ω) := by rfl

/-- Coordinate conditional root-second-moment `σ_{t,k} = √(σ_{t,k}^2)`. -/
def condSigma {Ω : Type*} {m0 : MeasurableSpace Ω} (μ : Measure Ω) (ℱ : Filtration ℕ m0)
    {d : ℕ} (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) (k : Fin d) : ℝ :=
  Real.sqrt (condSigmaSq μ ℱ g t ω k)

theorem condSigma_def {Ω : Type*} {m0 : MeasurableSpace Ω} (μ : Measure Ω)
    (ℱ : Filtration ℕ m0) {d : ℕ} (g : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ω : Ω) (k : Fin d) :
    condSigma μ ℱ g t ω k = Real.sqrt (condSigmaSq μ ℱ g t ω k) := by rfl

/-- Predictable second-moment proxy `v̂_t = θ_t v_{t-1} + (1 - θ_t) σ_t^2`. -/
def condVh {Ω : Type*} {m0 : MeasurableSpace Ω} (μ : Measure Ω) (ℱ : Filtration ℕ m0)
    {d : ℕ} {cfg : AdamSchedule} (s : StepSchedule cfg)
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) (k : Fin d) : ℝ :=
  s.thetaSeq t * adamSecondMom s (g · ω) (t - 1) k +
    (1 - s.thetaSeq t) * (condSigma μ ℱ g t ω k) ^ 2

theorem condVh_def {Ω : Type*} {m0 : MeasurableSpace Ω} (μ : Measure Ω)
    (ℱ : Filtration ℕ m0) {d : ℕ} {cfg : AdamSchedule} (s : StepSchedule cfg)
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) (k : Fin d) :
    condVh μ ℱ s g t ω k =
      s.thetaSeq t * adamSecondMom s (g · ω) (t - 1) k +
        (1 - s.thetaSeq t) * (condSigma μ ℱ g t ω k) ^ 2 := by rfl

/-- Predictable coordinate step size `η̂_t = α_t / √(v̂_t + ε)`
(`sample-acmsmall.tex:537, 965, 1105`). -/
def condEtaHat {Ω : Type*} {m0 : MeasurableSpace Ω} (μ : Measure Ω) (ℱ : Filtration ℕ m0)
    {d : ℕ} {cfg : AdamSchedule} (s : StepSchedule cfg)
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) (k : Fin d) : ℝ :=
  s.alphaSeq t / Real.sqrt (condVh μ ℱ s g t ω k + cfg.ε)

theorem condEtaHat_def {Ω : Type*} {m0 : MeasurableSpace Ω} (μ : Measure Ω)
    (ℱ : Filtration ℕ m0) {d : ℕ} {cfg : AdamSchedule} (s : StepSchedule cfg)
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) (k : Fin d) :
    condEtaHat μ ℱ s g t ω k =
      s.alphaSeq t / Real.sqrt (condVh μ ℱ s g t ω k + cfg.ε) := by rfl

/-! ### Adaptedness, Nonnegativity, and Moment Bounds -/

private theorem sm_ext {Ω E : Type*} {m : MeasurableSpace Ω} [TopologicalSpace E]
    {f1 f2 : Ω → E} (hf : StronglyMeasurable[m] f1) (heq : ∀ ω, f1 ω = f2 ω) :
    StronglyMeasurable[m] f2 :=
  funext heq ▸ hf

private theorem abs_coord_le_norm {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    |v k| ≤ ‖v‖ := by
  have hsq : (v k) ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.single_le_sum (f := fun j ↦ (v j) ^ 2) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ k)
  simpa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hsq

theorem condSigmaSq_nonneg {Ω : Type*} {m0 : MeasurableSpace Ω} (μ : Measure Ω)
    (ℱ : Filtration ℕ m0) {d : ℕ} (g : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ω : Ω) (k : Fin d) : 0 ≤ condSigmaSq μ ℱ g t ω k :=
  le_max_left 0 _

theorem condSigma_nonneg {Ω : Type*} {m0 : MeasurableSpace Ω} (μ : Measure Ω)
    (ℱ : Filtration ℕ m0) {d : ℕ} (g : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ω : Ω) (k : Fin d) : 0 ≤ condSigma μ ℱ g t ω k :=
  Real.sqrt_nonneg _

@[simp]
theorem sq_condSigma {Ω : Type*} {m0 : MeasurableSpace Ω} (μ : Measure Ω)
    (ℱ : Filtration ℕ m0) {d : ℕ} (g : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ω : Ω) (k : Fin d) :
    (condSigma μ ℱ g t ω k) ^ 2 = condSigmaSq μ ℱ g t ω k :=
  Real.sq_sqrt (condSigmaSq_nonneg μ ℱ g t ω k)

theorem condSigmaSq_ae_eq {Ω : Type*} {m0 : MeasurableSpace Ω} (μ : Measure Ω)
    (ℱ : Filtration ℕ m0) {d : ℕ} (g : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (k : Fin d) :
    (fun ω ↦ condSigmaSq μ ℱ g t ω k) =ᵐ[μ] μ[fun ω' ↦ (g t ω' k) ^ 2 | ℱ (t - 1)] := by
  have hnn : 0 ≤ᵐ[μ] μ[fun ω' ↦ (g t ω' k) ^ 2 | ℱ (t - 1)] :=
    condExp_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
  filter_upwards [hnn] with ω hω
  exact max_eq_right hω

theorem stronglyMeasurable_condSigmaSq {Ω : Type*} {m0 : MeasurableSpace Ω} (μ : Measure Ω)
    (ℱ : Filtration ℕ m0) {d : ℕ} (g : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (k : Fin d) :
    StronglyMeasurable[ℱ (t - 1)] (fun ω ↦ condSigmaSq μ ℱ g t ω k) := by
  have hc : StronglyMeasurable[ℱ (t - 1)] (μ[fun ω' ↦ (g t ω' k) ^ 2 | ℱ (t - 1)]) :=
    stronglyMeasurable_condExp
  refine sm_ext ((hc.add hc.norm).const_mul (1 / 2 : ℝ)) fun ω ↦ ?_
  dsimp only
  rw [Pi.add_apply, Real.norm_eq_abs, condSigmaSq_def]
  rcases le_total 0 ((μ[fun ω' ↦ (g t ω' k) ^ 2 | ℱ (t - 1)]) ω) with h | h
  · rw [abs_of_nonneg h, max_eq_right h]; ring
  · rw [abs_of_nonpos h, max_eq_left h]; ring

theorem stronglyMeasurable_condSigma {Ω : Type*} {m0 : MeasurableSpace Ω} (μ : Measure Ω)
    (ℱ : Filtration ℕ m0) {d : ℕ} (g : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (k : Fin d) :
    StronglyMeasurable[ℱ (t - 1)] (fun ω ↦ condSigma μ ℱ g t ω k) :=
  Real.continuous_sqrt.comp_stronglyMeasurable (stronglyMeasurable_condSigmaSq μ ℱ g t k)

theorem condVh_nonneg {Ω : Type*} {m0 : MeasurableSpace Ω} (μ : Measure Ω)
    (ℱ : Filtration ℕ m0) {d : ℕ} {cfg : AdamSchedule} (s : StepSchedule cfg)
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) {t : ℕ} (ht : 1 ≤ t) (ω : Ω) (k : Fin d) :
    0 ≤ condVh μ ℱ s g t ω k := by
  rw [condVh_def]
  exact add_nonneg
    (mul_nonneg (s.thetaSeq_pos ht).le (adamSecondMom_nonneg s (g · ω) (t - 1) k))
    (mul_nonneg (s.one_sub_thetaSeq_pos ht).le (sq_nonneg _))

theorem condEtaHat_nonneg {Ω : Type*} {m0 : MeasurableSpace Ω} (μ : Measure Ω)
    (ℱ : Filtration ℕ m0) {d : ℕ} {cfg : AdamSchedule} (s : StepSchedule cfg)
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) {t : ℕ} (ht : 1 ≤ t) (ω : Ω) (k : Fin d) :
    0 ≤ condEtaHat μ ℱ s g t ω k :=
  div_nonneg (s.alphaSeq_pos t ht).le (Real.sqrt_nonneg _)

theorem condEtaHat_le {Ω : Type*} {m0 : MeasurableSpace Ω} (μ : Measure Ω)
    (ℱ : Filtration ℕ m0) {d : ℕ} {cfg : AdamSchedule} (s : StepSchedule cfg)
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) {t : ℕ} (ht : 1 ≤ t) (ω : Ω) (k : Fin d) :
    condEtaHat μ ℱ s g t ω k ≤ s.alphaSeq t / Real.sqrt cfg.ε := by
  rw [condEtaHat_def]
  refine div_le_div_of_nonneg_left (s.alphaSeq_pos t ht).le (Real.sqrt_pos.mpr cfg.ε_pos) ?_
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (condVh_nonneg μ ℱ s g ht ω k))

theorem stronglyMeasurable_condVh {Ω : Type*} {m0 : MeasurableSpace Ω} (μ : Measure Ω)
    (ℱ : Filtration ℕ m0) {d : ℕ} {cfg : AdamSchedule} (s : StepSchedule cfg)
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) {T : ℕ}
    (hg : ∀ i ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ i] (g i))
    {t : ℕ} (ht : t ≤ T) (k : Fin d) :
    StronglyMeasurable[ℱ (t - 1)] (fun ω ↦ condVh μ ℱ s g t ω k) := by
  have hv := stronglyMeasurable_adamSecondMom ℱ s g hg (t := t - 1) (by omega) k
  have hσ := (stronglyMeasurable_condSigma μ ℱ g t k).pow 2
  exact sm_ext ((hv.const_mul (s.thetaSeq t)).add (hσ.const_mul (1 - s.thetaSeq t)))
    (fun _ ↦ rfl)

theorem stronglyMeasurable_condEtaHat {Ω : Type*} {m0 : MeasurableSpace Ω} (μ : Measure Ω)
    (ℱ : Filtration ℕ m0) {d : ℕ} {cfg : AdamSchedule} (s : StepSchedule cfg)
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) {T : ℕ}
    (hg : ∀ i ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ i] (g i))
    {t : ℕ} (ht : t ≤ T) (k : Fin d) :
    StronglyMeasurable[ℱ (t - 1)] (fun ω ↦ condEtaHat μ ℱ s g t ω k) := by
  have hvh := stronglyMeasurable_condVh μ ℱ s g hg ht k
  have hcε : StronglyMeasurable[ℱ (t - 1)] (fun _ : Ω ↦ cfg.ε) := stronglyMeasurable_const
  have hcα : StronglyMeasurable[ℱ (t - 1)] (fun _ : Ω ↦ s.alphaSeq t) := stronglyMeasurable_const
  have hden := Real.continuous_sqrt.comp_stronglyMeasurable (hvh.add hcε)
  exact sm_ext (hcα.div hden) (fun _ ↦ rfl)

private theorem integrable_coord_sq {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d : ℕ} (ℱ : Filtration ℕ m0)
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) {t : ℕ}
    (hg_meas : StronglyMeasurable[ℱ t] (g t)) {G : ℝ}
    (hg_bdd : ∀ᵐ ω ∂μ, ‖g t ω‖ ≤ G) (k : Fin d) :
    Integrable (fun ω ↦ (g t ω k) ^ 2) μ := by
  have hsm : StronglyMeasurable (fun ω ↦ (g t ω k) ^ 2) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_stronglyMeasurable
      (hg_meas.mono (ℱ.le t))).pow 2
  refine Integrable.of_bound hsm.aestronglyMeasurable (G ^ 2) ?_
  filter_upwards [hg_bdd] with ω hω
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) ((abs_coord_le_norm (g t ω) k).trans hω) 2

theorem sum_condSigmaSq_ae_le {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m0) {d : ℕ}
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) {t : ℕ}
    (hg_meas : StronglyMeasurable[ℱ t] (g t)) {G : ℝ}
    (hg_bdd : ∀ᵐ ω ∂μ, ‖g t ω‖ ≤ G) :
    ∀ᵐ ω ∂μ, ∑ k : Fin d, condSigmaSq μ ℱ g t ω k ≤ G ^ 2 := by
  have hint : ∀ k ∈ (Finset.univ : Finset (Fin d)), Integrable (fun ω ↦ (g t ω k) ^ 2) μ :=
    fun k _ ↦ integrable_coord_sq ℱ g hg_meas hg_bdd k
  have hsum_ce := condExp_finsetSum hint (ℱ (t - 1))
  have hae_k : ∀ᵐ ω ∂μ, ∀ k : Fin d,
      condSigmaSq μ ℱ g t ω k = (μ[fun ω' ↦ (g t ω' k) ^ 2 | ℱ (t - 1)]) ω :=
    ae_all_iff.mpr fun k ↦ condSigmaSq_ae_eq μ ℱ g t k
  have hnorm_le : ∀ᵐ ω ∂μ, (∑ k : Fin d, (g t ω k) ^ 2) ≤ G ^ 2 := by
    filter_upwards [hg_bdd] with ω hω
    rw [← EuclideanSpace.real_norm_sq_eq]
    exact pow_le_pow_left₀ (norm_nonneg _) hω 2
  have hce_le : ∀ᵐ ω ∂μ,
      (μ[fun ω' ↦ ∑ k : Fin d, (g t ω' k) ^ 2 | ℱ (t - 1)]) ω ≤ G ^ 2 :=
    condExp_le_nonneg_const (sq_nonneg G) hnorm_le
  have hfn : (∑ k ∈ (Finset.univ : Finset (Fin d)), fun ω' ↦ (g t ω' k) ^ 2) =
      fun ω' ↦ ∑ k : Fin d, (g t ω' k) ^ 2 := by
    ext ω'; simp
  rw [hfn] at hsum_ce
  filter_upwards [hae_k, hsum_ce, hce_le] with ω h1 h2 h3
  have hsum_eq : ∑ k : Fin d, condSigmaSq μ ℱ g t ω k =
      (∑ k : Fin d, μ[fun ω' ↦ (g t ω' k) ^ 2 | ℱ (t - 1)]) ω := by
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun k _ ↦ h1 k
  linarith

theorem sum_condVh_ae_le {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m0) {d : ℕ} {cfg : AdamSchedule}
    (s : StepSchedule cfg) (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) {T : ℕ}
    (hg_meas : ∀ i ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ i] (g i))
    {G : ℝ}
    (hg_bdd : ∀ i ∈ Finset.Icc 1 T, ∀ᵐ ω ∂μ, ‖g i ω‖ ≤ G)
    {t : ℕ} (ht : t ∈ Finset.Icc 1 T) :
    ∀ᵐ ω ∂μ, ∑ k : Fin d, condVh μ ℱ s g t ω k ≤ G ^ 2 := by
  have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
  have hall : ∀ᵐ ω ∂μ, ∀ i ∈ Finset.Icc 1 T, ‖g i ω‖ ≤ G :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr hg_bdd
  have hsig := sum_condSigmaSq_ae_le ℱ g (hg_meas t ht) (hg_bdd t ht)
  filter_upwards [hall, hsig] with ω hω hσ
  have hv_le : ∑ k : Fin d, adamSecondMom s (g · ω) (t - 1) k ≤ G ^ 2 :=
    sum_adamSecondMom_le s (g · ω) hω (by have := (Finset.mem_Icc.mp ht).2; omega)
  have hθ0 : 0 ≤ s.thetaSeq t := (s.thetaSeq_pos ht1).le
  have h1mθ0 : 0 ≤ 1 - s.thetaSeq t := (s.one_sub_thetaSeq_pos ht1).le
  have hsplit : ∑ k : Fin d, condVh μ ℱ s g t ω k =
      s.thetaSeq t * (∑ k : Fin d, adamSecondMom s (g · ω) (t - 1) k) +
        (1 - s.thetaSeq t) * ∑ k : Fin d, condSigmaSq μ ℱ g t ω k := by
    simp only [condVh_def, sq_condSigma, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsplit]
  calc s.thetaSeq t * (∑ k : Fin d, adamSecondMom s (g · ω) (t - 1) k) +
          (1 - s.thetaSeq t) * ∑ k : Fin d, condSigmaSq μ ℱ g t ω k
      ≤ s.thetaSeq t * G ^ 2 + (1 - s.thetaSeq t) * G ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_left hv_le hθ0) (mul_le_mul_of_nonneg_left hσ h1mθ0)
    _ = G ^ 2 := by ring

theorem integrable_weightedSqNorm_condEtaHat {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m0)
    {d : ℕ} {cfg : AdamSchedule} (s : StepSchedule cfg)
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) {T : ℕ}
    (hg_meas : ∀ i ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ i] (g i))
    {t : ℕ} (ht : t ∈ Finset.Icc 1 T)
    {z : Ω → EuclideanSpace ℝ (Fin d)} (hz_meas : StronglyMeasurable[ℱ (t - 1)] z)
    {B : ℝ} (hz_bdd : ∀ᵐ ω ∂μ, ‖z ω‖ ≤ B) :
    Integrable (fun ω ↦ weightedSqNorm (condEtaHat μ ℱ s g t ω) (z ω)) μ := by
  have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
  have hsm_term : ∀ k : Fin d, StronglyMeasurable
      (fun ω ↦ condEtaHat μ ℱ s g t ω k * (z ω k) ^ 2) := by
    intro k
    have hη := (stronglyMeasurable_condEtaHat μ ℱ s g hg_meas (Finset.mem_Icc.mp ht).2 k).mono
      (ℱ.le (t - 1))
    have hzk := ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_stronglyMeasurable
      (hz_meas.mono (ℱ.le (t - 1)))).pow 2
    exact sm_ext (hη.mul hzk) (fun _ ↦ rfl)
  have hsm : StronglyMeasurable (fun ω ↦ weightedSqNorm (condEtaHat μ ℱ s g t ω) (z ω)) :=
    sm_ext (Finset.univ.stronglyMeasurable_sum fun k _ ↦ hsm_term k)
      (fun ω ↦ Finset.sum_apply ω Finset.univ _)
  refine Integrable.of_bound hsm.aestronglyMeasurable
    ((s.alphaSeq t / Real.sqrt cfg.ε) * B ^ 2) ?_
  filter_upwards [hz_bdd] with ω hω
  have hnn : 0 ≤ weightedSqNorm (condEtaHat μ ℱ s g t ω) (z ω) :=
    weightedSqNorm_nonneg (condEtaHat_nonneg μ ℱ s g ht1 ω) (z ω)
  rw [Real.norm_of_nonneg hnn, weightedSqNorm_def]
  calc ∑ k : Fin d, condEtaHat μ ℱ s g t ω k * (z ω k) ^ 2
      ≤ ∑ k : Fin d, (s.alphaSeq t / Real.sqrt cfg.ε) * (z ω k) ^ 2 :=
        Finset.sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_right (condEtaHat_le μ ℱ s g ht1 ω k) (sq_nonneg _)
    _ = (s.alphaSeq t / Real.sqrt cfg.ε) * ‖z ω‖ ^ 2 := by
        rw [← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq]
    _ ≤ (s.alphaSeq t / Real.sqrt cfg.ε) * B ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hω 2)
          (div_nonneg (s.alphaSeq_pos t ht1).le (Real.sqrt_nonneg _))

/-! ### Coordinate Decomposition and Conditional Bounds (`sample-acmsmall.tex:706-847`) -/

private theorem prev_moment_sq_le_at_t {d : ℕ} {cfg : AdamSchedule} (s : StepSchedule cfg)
    (gSeq : ℕ → EuclideanSpace ℝ (Fin d)) {t : ℕ} (ht : 1 ≤ t) (k : Fin d) :
    (adamFirstMom s gSeq (t - 1) k) ^ 2 ≤
      adamSecondMom s gSeq (t - 1) k / (cfg.constC1 * (1 - cfg.gamma) * (1 - s.thetaSeq t)) := by
  rcases eq_or_lt_of_le ht with rfl | hgt
  · simp
  · have htm1 : 1 ≤ t - 1 := by omega
    have hprev := sq_adamFirstMom_le s gSeq htm1 k
    have hmono : s.thetaSeq (t - 1) ≤ s.thetaSeq t := s.thetaSeq_mono (t - 1) t htm1 (by omega)
    have hden_pos : 0 < cfg.constC1 * (1 - cfg.gamma) * (1 - s.thetaSeq t) :=
      mul_pos (mul_pos cfg.constC1_pos cfg.one_sub_gamma_pos) (s.one_sub_thetaSeq_pos ht)
    have hden_le : cfg.constC1 * (1 - cfg.gamma) * (1 - s.thetaSeq t) ≤
        cfg.constC1 * (1 - cfg.gamma) * (1 - s.thetaSeq (t - 1)) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_left hmono 1)
        (mul_pos cfg.constC1_pos cfg.one_sub_gamma_pos).le
    exact hprev.trans (div_le_div_of_nonneg_left (adamSecondMom_nonneg s gSeq (t - 1) k)
      hden_pos hden_le)

private theorem adamDelta_diff_coord_eq {d : ℕ} {cfg : AdamSchedule} (s : StepSchedule cfg)
    (gSeq : ℕ → EuclideanSpace ℝ (Fin d)) {t : ℕ} (ht : 1 ≤ t) (σ : ℝ) (k : Fin d) :
    (adamDelta s gSeq t - stepRatio s t • adamDelta s gSeq (t - 1)) k =
      -(1 - s.betaSeq t) *
          (s.alphaSeq t /
            Real.sqrt (s.thetaSeq t * adamSecondMom s gSeq (t - 1) k +
              (1 - s.thetaSeq t) * σ ^ 2 + cfg.ε)) * gSeq t k +
        coordTermA1 s t (gSeq t k) σ (adamFirstMom s gSeq (t - 1) k)
          (adamSecondMom s gSeq (t - 1) k) +
        coordTermA2 s t (gSeq t k) σ (adamSecondMom s gSeq (t - 1) k) +
        coordTermA3 s t (gSeq t k) (adamFirstMom s gSeq (t - 1) k)
          (adamSecondMom s gSeq (t - 1) k) σ +
        coordTermA4 s t (gSeq t k) σ (adamFirstMom s gSeq (t - 1) k)
          (adamSecondMom s gSeq (t - 1) k) +
        coordTermA5 s t (gSeq t k) σ (adamFirstMom s gSeq (t - 1) k)
          (adamSecondMom s gSeq (t - 1) k) := by
  have hvPrev : 0 ≤ adamSecondMom s gSeq (t - 1) k := adamSecondMom_nonneg s gSeq (t - 1) k
  have hsplit := adamCoord_split s ht hvPrev (g := gSeq t k) (σ := σ)
    (mPrev := adamFirstMom s gSeq (t - 1) k)
  rw [ ← hsplit]
  rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, adamDelta_apply_of_ge_one s gSeq ht k,
    adamFirstMom_of_ge_one s gSeq ht, adamSecondMom_of_ge_one s gSeq ht k]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rcases eq_or_lt_of_le ht with rfl | hgt
  · simp [stepRatio_def]
  · have htm1 : 1 ≤ t - 1 := by omega
    have hnle : ¬ (t ≤ 1) := by omega
    rw [stepRatio_def, ite_eq_right_iff.mpr (fun h ↦ (hnle h).elim),
      adamDelta_apply_of_ge_one s gSeq htm1 k]
    have hα_ne : s.alphaSeq (t - 1) ≠ 0 := (s.alphaSeq_pos (t - 1) htm1).ne'
    have hθ_nn : 0 ≤ s.thetaSeq t := (s.thetaSeq_pos ht).le
    have hsq_mul : Real.sqrt (s.thetaSeq t) * Real.sqrt (adamSecondMom s gSeq (t - 1) k + cfg.ε) =
        Real.sqrt (s.thetaSeq t * adamSecondMom s gSeq (t - 1) k + s.thetaSeq t * cfg.ε) := by
      rw [← Real.sqrt_mul hθ_nn, mul_add]
    rw [mul_neg, sub_neg_eq_add]
    congr 1
    calc s.betaSeq t * s.alphaSeq t /
            (Real.sqrt (s.thetaSeq t) * s.alphaSeq (t - 1)) *
            (s.alphaSeq (t - 1) * (adamFirstMom s gSeq (t - 1)) k /
              Real.sqrt (adamSecondMom s gSeq (t - 1) k + cfg.ε))
        = s.betaSeq t * s.alphaSeq t * (adamFirstMom s gSeq (t - 1)) k /
            (Real.sqrt (s.thetaSeq t) * Real.sqrt (adamSecondMom s gSeq (t - 1) k + cfg.ε)) := by
          field_simp [hα_ne]
      _ = s.betaSeq t * s.alphaSeq t * (adamFirstMom s gSeq (t - 1)) k /
            Real.sqrt (s.thetaSeq t * adamSecondMom s gSeq (t - 1) k + s.thetaSeq t * cfg.ε) := by
          rw [hsq_mul]

private theorem integrable_mul_coordTermA1 {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m0) {d : ℕ} {cfg : AdamSchedule}
    (s : StepSchedule cfg) (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) {T : ℕ}
    (hg_meas : ∀ i ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ i] (g i))
    {G : ℝ} (hG : 0 ≤ G) (hg_bdd : ∀ i ∈ Finset.Icc 1 T, ∀ᵐ ω ∂μ, ‖g i ω‖ ≤ G)
    {t : ℕ} (ht : t ∈ Finset.Icc 1 T)
    {z : Ω → EuclideanSpace ℝ (Fin d)} (hz_meas : StronglyMeasurable[ℱ (t - 1)] z)
    {Bu : ℝ} (hBu : 0 ≤ Bu) (hz_bdd : ∀ᵐ ω ∂μ, ‖z ω‖ ≤ Bu) (k : Fin d) :
    Integrable (fun ω ↦ z ω k * coordTermA1 s t (g t ω k) (condSigma μ ℱ g t ω k)
      (adamFirstMom s (g · ω) (t - 1) k) (adamSecondMom s (g · ω) (t - 1) k)) μ := by
  have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
  have htT : t ≤ T := (Finset.mem_Icc.mp ht).2
  set σ : Ω → ℝ := fun ω ↦ condSigma μ ℱ g t ω k
  set η : Ω → ℝ := fun ω ↦ condEtaHat μ ℱ s g t ω k
  set mP : Ω → ℝ := fun ω ↦ adamFirstMom s (g · ω) (t - 1) k
  set vP : Ω → ℝ := fun ω ↦ adamSecondMom s (g · ω) (t - 1) k
  set fA1 : Ω → ℝ := fun ω ↦ z ω k * coordTermA1 s t (g t ω k) (σ ω) (mP ω) (vP ω)
  have hzk : StronglyMeasurable (fun ω ↦ z ω k) :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_stronglyMeasurable
      (hz_meas.mono (ℱ.le (t - 1)))
  have hgk : StronglyMeasurable (fun ω ↦ g t ω k) :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_stronglyMeasurable
      ((hg_meas t ht).mono (ℱ.le t))
  have hσm : StronglyMeasurable σ :=
    (stronglyMeasurable_condSigma μ ℱ g t k).mono (ℱ.le (t - 1))
  have hmPm : StronglyMeasurable mP :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_stronglyMeasurable
      ((stronglyMeasurable_adamFirstMom ℱ s g hg_meas (t := t - 1) (by omega)).mono
        (ℱ.le (t - 1)))
  have hvPm : StronglyMeasurable vP :=
    (stronglyMeasurable_adamSecondMom ℱ s g hg_meas (t := t - 1) (by omega) k).mono
      (ℱ.le (t - 1))
  have hcε : StronglyMeasurable (fun _ : Ω ↦ cfg.ε) := stronglyMeasurable_const
  have hcθε : StronglyMeasurable (fun _ : Ω ↦ s.thetaSeq t * cfg.ε) := stronglyMeasurable_const
  have hcα : StronglyMeasurable (fun _ : Ω ↦ s.alphaSeq t) := stronglyMeasurable_const
  have hsv_m : StronglyMeasurable (fun ω ↦ Real.sqrt
      (s.thetaSeq t * vP ω + (1 - s.thetaSeq t) * (g t ω k) ^ 2 + cfg.ε)) :=
    Real.continuous_sqrt.comp_stronglyMeasurable
      (((hvPm.const_mul _).add ((hgk.pow 2).const_mul _)).add hcε)
  have hsvh_m : StronglyMeasurable (fun ω ↦ Real.sqrt
      (s.thetaSeq t * vP ω + (1 - s.thetaSeq t) * (σ ω) ^ 2 + cfg.ε)) :=
    Real.continuous_sqrt.comp_stronglyMeasurable
      (((hvPm.const_mul _).add ((hσm.pow 2).const_mul _)).add hcε)
  have hsv0_m : StronglyMeasurable (fun ω ↦ Real.sqrt
      (s.thetaSeq t * vP ω + s.thetaSeq t * cfg.ε)) :=
    Real.continuous_sqrt.comp_stronglyMeasurable ((hvPm.const_mul _).add hcθε)
  have hη_m : StronglyMeasurable η := sm_ext (hcα.div hsvh_m) (fun _ ↦ rfl)
  have hA1_m : StronglyMeasurable (fun ω ↦ coordTermA1 s t (g t ω k) (σ ω) (mP ω) (vP ω)) :=
    (((hη_m.mul hgk).mul (((hgk.const_mul _)).div hsv_m)).mul
      (((hmPm.const_mul _).div (hsv_m.add hsv0_m)).add
        ((hgk.const_mul _).div (hsv_m.add hsvh_m))))
  have hf_sm : StronglyMeasurable fA1 := sm_ext (hzk.mul hA1_m) (fun _ ↦ rfl)
  have hall : ∀ᵐ ω ∂μ, ∀ i ∈ Finset.Icc 1 T, ‖g i ω‖ ≤ G :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr hg_bdd
  let B1 := Bu * ((s.alphaSeq t / Real.sqrt cfg.ε) * G * (G / Real.sqrt cfg.ε) *
    (G / Real.sqrt (s.thetaSeq t * cfg.ε) + G / Real.sqrt cfg.ε))
  refine Integrable.of_bound hf_sm.aestronglyMeasurable B1 ?_
  filter_upwards [hall, hz_bdd] with ω hω hzω
  have hgk_le : |g t ω k| ≤ G := (abs_coord_le_norm (g t ω) k).trans (hω t ht)
  have hzk_le : |z ω k| ≤ Bu := (abs_coord_le_norm (z ω) k).trans hzω
  have hmP_le : |mP ω| ≤ G :=
    (abs_coord_le_norm (adamFirstMom s (g · ω) (t - 1)) k).trans
      (norm_adamFirstMom_le s (g · ω) hG hω (t := t - 1) (by omega))
  have hvP_nn : 0 ≤ vP ω := adamSecondMom_nonneg s (g · ω) (t - 1) k
  have hθ_pos : 0 < s.thetaSeq t := s.thetaSeq_pos ht1
  have h1mθ_pos : 0 < 1 - s.thetaSeq t := s.one_sub_thetaSeq_pos ht1
  have h1mθ_le1 : 1 - s.thetaSeq t ≤ 1 := sub_le_self 1 hθ_pos.le
  have hβ_nn : 0 ≤ s.betaSeq t := s.betaSeq_nonneg t ht1
  have hβ_le1 : s.betaSeq t ≤ 1 := (s.betaSeq_le t ht1).trans cfg.β_lt_one.le
  have h1mβ_nn : 0 ≤ 1 - s.betaSeq t := (s.one_sub_betaSeq_pos ht1).le
  have h1mβ_le1 : 1 - s.betaSeq t ≤ 1 := sub_le_self 1 hβ_nn
  set sv := Real.sqrt (s.thetaSeq t * vP ω + (1 - s.thetaSeq t) * (g t ω k) ^ 2 + cfg.ε)
  set svh := Real.sqrt (s.thetaSeq t * vP ω + (1 - s.thetaSeq t) * (σ ω) ^ 2 + cfg.ε)
  set sv0 := Real.sqrt (s.thetaSeq t * vP ω + s.thetaSeq t * cfg.ε)
  have hsv_ge : Real.sqrt cfg.ε ≤ sv := Real.sqrt_le_sqrt
    (le_add_of_nonneg_left (add_nonneg (mul_nonneg hθ_pos.le hvP_nn)
      (mul_nonneg h1mθ_pos.le (sq_nonneg _))))
  have hsvh_ge : Real.sqrt cfg.ε ≤ svh := Real.sqrt_le_sqrt
    (le_add_of_nonneg_left (add_nonneg (mul_nonneg hθ_pos.le hvP_nn)
      (mul_nonneg h1mθ_pos.le (sq_nonneg _))))
  have hsv0_ge : Real.sqrt (s.thetaSeq t * cfg.ε) ≤ sv0 :=
    Real.sqrt_le_sqrt (le_add_of_nonneg_left (mul_nonneg hθ_pos.le hvP_nn))
  have hsε_pos : 0 < Real.sqrt cfg.ε := Real.sqrt_pos.mpr cfg.ε_pos
  have hsv0_pos : 0 < Real.sqrt (s.thetaSeq t * cfg.ε) :=
    Real.sqrt_pos.mpr (mul_pos hθ_pos cfg.ε_pos)
  have hα_nn : 0 ≤ s.alphaSeq t := (s.alphaSeq_pos t ht1).le
  have hη_le : η ω ≤ s.alphaSeq t / Real.sqrt cfg.ε := condEtaHat_le μ ℱ s g ht1 ω k
  have hη_nn : 0 ≤ η ω := condEtaHat_nonneg μ ℱ s g ht1 ω k
  rw [Real.norm_eq_abs]
  change |z ω k * (η ω * g t ω k * ((1 - s.thetaSeq t) * g t ω k / sv) *
    (s.betaSeq t * mP ω / (sv + sv0) + (1 - s.betaSeq t) * g t ω k / (sv + svh)))| ≤ B1
  rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hη_nn]
  have ht_mid : |(1 - s.thetaSeq t) * g t ω k / sv| ≤ G / Real.sqrt cfg.ε := by
    rw [abs_div, abs_mul, abs_of_pos h1mθ_pos, abs_of_pos (hsε_pos.trans_le hsv_ge)]
    exact div_le_div₀ hG (by nlinarith [h1mθ_le1, hgk_le, abs_nonneg (g t ω k)]) hsε_pos hsv_ge
  have ht_br : |s.betaSeq t * mP ω / (sv + sv0) + (1 - s.betaSeq t) * g t ω k / (sv + svh)| ≤
      G / Real.sqrt (s.thetaSeq t * cfg.ε) + G / Real.sqrt cfg.ε := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_div, abs_mul, abs_of_nonneg hβ_nn,
        abs_of_pos (add_pos (hsε_pos.trans_le hsv_ge) (hsv0_pos.trans_le hsv0_ge))]
      exact div_le_div₀ hG (by nlinarith [hβ_le1, hmP_le, abs_nonneg (mP ω)]) hsv0_pos (by linarith)
    · rw [abs_div, abs_mul, abs_of_nonneg h1mβ_nn,
        abs_of_pos (add_pos (hsε_pos.trans_le hsv_ge) (hsε_pos.trans_le hsvh_ge))]
      exact div_le_div₀ hG (by nlinarith [h1mβ_le1, hgk_le, abs_nonneg (g t ω k)])
        hsε_pos (by linarith)
  have hB_c1 : 0 ≤ (s.alphaSeq t / Real.sqrt cfg.ε) * G :=
    mul_nonneg (div_nonneg hα_nn hsε_pos.le) hG
  have hB_c2 : 0 ≤ (s.alphaSeq t / Real.sqrt cfg.ε) * G * (G / Real.sqrt cfg.ε) :=
    mul_nonneg hB_c1 (div_nonneg hG hsε_pos.le)
  have hprod1 : η ω * |g t ω k| ≤ (s.alphaSeq t / Real.sqrt cfg.ε) * G :=
    mul_le_mul hη_le hgk_le (abs_nonneg _) (div_nonneg hα_nn hsε_pos.le)
  have hprod2 := mul_le_mul hprod1 ht_mid (abs_nonneg _) hB_c1
  have hprod3 := mul_le_mul hprod2 ht_br (abs_nonneg _) hB_c2
  exact mul_le_mul hzk_le hprod3
    (mul_nonneg (mul_nonneg (mul_nonneg hη_nn (abs_nonneg _)) (abs_nonneg _)) (abs_nonneg _)) hBu

/-- Expectation bound for the `A_t^1` coordinate inner product (`sample-acmsmall.tex:749-758`),
proved via `setIntegral_condExp` on `{σ = 0}` and monotone truncation on `{1/(n+1) < σ}` so no
artificial lower bound on `σ_{t,k}` is needed. -/
private theorem integral_mul_coordTermA1_le {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m0) {d : ℕ} {cfg : AdamSchedule}
    (s : StepSchedule cfg) (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) {T : ℕ}
    (hg_meas : ∀ i ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ i] (g i))
    {G : ℝ} (hG : 0 ≤ G) (hg_bdd : ∀ i ∈ Finset.Icc 1 T, ∀ᵐ ω ∂μ, ‖g i ω‖ ≤ G)
    {t : ℕ} (ht : t ∈ Finset.Icc 1 T)
    {z : Ω → EuclideanSpace ℝ (Fin d)} (hz_meas : StronglyMeasurable[ℱ (t - 1)] z)
    {Bu : ℝ} (hBu : 0 ≤ Bu) (hz_bdd : ∀ᵐ ω ∂μ, ‖z ω‖ ≤ Bu) (k : Fin d) :
    ∫ ω, z ω k * coordTermA1 s t (g t ω k) (condSigma μ ℱ g t ω k)
        (adamFirstMom s (g · ω) (t - 1) k) (adamSecondMom s (g · ω) (t - 1) k) ∂μ ≤
      ((1 - s.betaSeq t) / 10) * ∫ ω, condEtaHat μ ℱ s g t ω k * (z ω k) ^ 2 ∂μ +
        ((5 * cfg.α * G * (1 - cfg.β)) / (2 * cfg.ε * Real.sqrt cfg.θ) *
          (cfg.β / ((1 - cfg.β) * Real.sqrt (cfg.thetaOne * cfg.constC1 * (1 - cfg.gamma))) +
            1) ^ 2) * (1 - s.thetaSeq t) * ∫ ω, (g t ω k) ^ 2 ∂μ := by
  have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
  have htT : t ≤ T := (Finset.mem_Icc.mp ht).2
  set σ : Ω → ℝ := fun ω ↦ condSigma μ ℱ g t ω k
  set η : Ω → ℝ := fun ω ↦ condEtaHat μ ℱ s g t ω k
  set mP : Ω → ℝ := fun ω ↦ adamFirstMom s (g · ω) (t - 1) k
  set vP : Ω → ℝ := fun ω ↦ adamSecondMom s (g · ω) (t - 1) k
  set fA1 : Ω → ℝ := fun ω ↦ z ω k * coordTermA1 s t (g t ω k) (σ ω) (mP ω) (vP ω)
  set C1A := (5 * cfg.α * G * (1 - cfg.β)) / (2 * cfg.ε * Real.sqrt cfg.θ) *
    (cfg.β / ((1 - cfg.β) * Real.sqrt (cfg.thetaOne * cfg.constC1 * (1 - cfg.gamma))) + 1) ^ 2
  have hg_sq_int : Integrable (fun ω ↦ (g t ω k) ^ 2) μ :=
    integrable_coord_sq ℱ g (hg_meas t ht) (hg_bdd t ht) k
  have hηz_int : Integrable (fun ω ↦ η ω * (z ω k) ^ 2) μ := by
    have hsm : StronglyMeasurable (fun ω ↦ η ω * (z ω k) ^ 2) := by
      have h1 := (stronglyMeasurable_condEtaHat μ ℱ s g hg_meas htT k).mono (ℱ.le (t - 1))
      have h2 := ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_stronglyMeasurable
        (hz_meas.mono (ℱ.le (t - 1)))).pow 2
      exact sm_ext (h1.mul h2) (fun _ ↦ rfl)
    refine Integrable.of_bound hsm.aestronglyMeasurable
      ((s.alphaSeq t / Real.sqrt cfg.ε) * Bu ^ 2) ?_
    filter_upwards [hz_bdd] with ω hω
    rw [Real.norm_of_nonneg (mul_nonneg (condEtaHat_nonneg μ ℱ s g ht1 ω k) (sq_nonneg _))]
    have hzk : (z ω k) ^ 2 ≤ Bu ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) ((abs_coord_le_norm (z ω) k).trans hω) 2
    exact mul_le_mul (condEtaHat_le μ ℱ s g ht1 ω k) hzk (sq_nonneg _)
      (div_nonneg (s.alphaSeq_pos t ht1).le (Real.sqrt_nonneg _))
  have hfA1_int : Integrable fA1 μ :=
    integrable_mul_coordTermA1 ℱ s g hg_meas hG hg_bdd ht hz_meas hBu hz_bdd k
  let Spos : Set Ω := {ω | 0 < σ ω}
  have hSpos_m : MeasurableSet[ℱ (t - 1)] Spos :=
    measurableSet_lt measurable_const (stronglyMeasurable_condSigma μ ℱ g t k).measurable
  have hSpos_m0 : MeasurableSet Spos := ℱ.le (t - 1) _ hSpos_m
  have hzero_compl : fA1 =ᵐ[μ] Spos.indicator fA1 := by
    have hint_compl : ∫ ω in Sposᶜ, (g t ω k) ^ 2 ∂μ = 0 := by
      have hce_eq := setIntegral_condExp (ℱ.le (t - 1)) hg_sq_int hSpos_m.compl
      have hnonpos : ∀ᵐ ω ∂(μ.restrict Sposᶜ),
          (μ[fun ω' ↦ (g t ω' k) ^ 2 | ℱ (t - 1)]) ω ≤ 0 := by
        refine (ae_restrict_iff' hSpos_m0.compl).mpr (Eventually.of_forall fun ω hω ↦ ?_)
        have hle0 : σ ω ≤ 0 := not_lt.mp hω
        have hsq0 : condSigmaSq μ ℱ g t ω k = 0 := by
          have := sq_nonneg (σ ω)
          have h0 := le_antisymm (by nlinarith [condSigma_nonneg μ ℱ g t ω k])
            (condSigma_nonneg μ ℱ g t ω k)
          rw [← sq_condSigma, h0, zero_pow (by norm_num)]
        have hm := le_max_right 0 ((μ[fun ω' ↦ (g t ω' k) ^ 2 | ℱ (t - 1)]) ω)
        rwa [← condSigmaSq_def, hsq0] at hm
      have hle : ∫ ω in Sposᶜ, (μ[fun ω' ↦ (g t ω' k) ^ 2 | ℱ (t - 1)]) ω ∂μ ≤ 0 :=
        integral_nonpos_of_ae hnonpos
      have hge : 0 ≤ ∫ ω in Sposᶜ, (g t ω k) ^ 2 ∂μ :=
        integral_nonneg fun _ ↦ sq_nonneg _
      linarith
    have hae_zero_r : (fun ω ↦ (g t ω k) ^ 2) =ᵐ[μ.restrict Sposᶜ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hg_sq_int.integrableOn).mp hint_compl
    have hae_imp : ∀ᵐ ω ∂μ, ω ∈ Sposᶜ → (g t ω k) ^ 2 = 0 :=
      (ae_restrict_iff' hSpos_m0.compl).mp hae_zero_r
    filter_upwards [hae_imp] with ω hω
    by_cases hmem : ω ∈ Spos
    · simp [hmem]
    · have hg0 : g t ω k = 0 := sq_eq_zero_iff.mp (hω hmem)
      simp [hmem, fA1, hg0]
  let Sn : ℕ → Set Ω := fun n ↦ {ω | 1 / ((n : ℝ) + 1) < σ ω}
  have hSn_m : ∀ n, MeasurableSet[ℱ (t - 1)] (Sn n) := fun n ↦
    measurableSet_lt measurable_const (stronglyMeasurable_condSigma μ ℱ g t k).measurable
  have hSn_m0 : ∀ n, MeasurableSet (Sn n) := fun n ↦ ℱ.le (t - 1) _ (hSn_m n)
  have hσ_le : ∀ᵐ ω ∂μ, σ ω ≤ G := by
    filter_upwards [sum_condSigmaSq_ae_le ℱ g (hg_meas t ht) (hg_bdd t ht)] with ω hω
    have hk_le : condSigmaSq μ ℱ g t ω k ≤ G ^ 2 :=
      (Finset.single_le_sum (fun j _ ↦ condSigmaSq_nonneg μ ℱ g t ω j) (Finset.mem_univ k)).trans hω
    simpa [σ, condSigma_def, Real.sqrt_sq hG] using Real.sqrt_le_sqrt hk_le
  have hSn_bound : ∀ n : ℕ, ∫ ω, (Sn n).indicator fA1 ω ∂μ ≤
      ((1 - s.betaSeq t) / 10) * ∫ ω, η ω * (z ω k) ^ 2 ∂μ +
        C1A * (1 - s.thetaSeq t) * ∫ ω, (g t ω k) ^ 2 ∂μ := by
    intro n
    let ψ : Ω → ℝ := (Sn n).indicator fun ω ↦ η ω * (z ω k) ^ 2 / (σ ω) ^ 2
    have hψ_sm : StronglyMeasurable[ℱ (t - 1)] ψ := by
      have hη_sm := stronglyMeasurable_condEtaHat μ ℱ s g hg_meas htT k
      have hzk_sm :=
        ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_stronglyMeasurable hz_meas).pow 2
      have hσ_sm := (stronglyMeasurable_condSigma μ ℱ g t k).pow 2
      exact (sm_ext ((hη_sm.mul hzk_sm).div hσ_sm) (fun _ ↦ rfl)).indicator (hSn_m n)
    have hψ_bdd : ∀ᵐ ω ∂μ, ‖ψ ω‖ ≤
        (s.alphaSeq t / Real.sqrt cfg.ε) * Bu ^ 2 * ((n : ℝ) + 1) ^ 2 := by
      filter_upwards [hz_bdd] with ω hzω
      by_cases hmem : ω ∈ Sn n
      · simp only [ψ, Set.indicator_of_mem hmem]
        have hpos_n : 0 < 1 / ((n : ℝ) + 1) := by positivity
        have hσ_gt : 1 / ((n : ℝ) + 1) < σ ω := hmem
        have hσ_pos : 0 < σ ω := hpos_n.trans hσ_gt
        have hinv_le : 1 / (σ ω) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 := by
          have h1 : 1 / σ ω ≤ (n : ℝ) + 1 := by
            rw [div_le_iff₀ hσ_pos]
            have h2 := (div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mp hσ_gt
            linarith
          calc 1 / (σ ω) ^ 2 = (1 / σ ω) ^ 2 := by ring
            _ ≤ ((n : ℝ) + 1) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
        have hzk_sq : (z ω k) ^ 2 ≤ Bu ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) ((abs_coord_le_norm (z ω) k).trans hzω) 2
        have hnn : 0 ≤ η ω * (z ω k) ^ 2 / (σ ω) ^ 2 :=
          div_nonneg (mul_nonneg (condEtaHat_nonneg μ ℱ s g ht1 ω k) (sq_nonneg _)) (sq_nonneg _)
        have hα_nn : 0 ≤ s.alphaSeq t / Real.sqrt cfg.ε :=
          div_nonneg (s.alphaSeq_pos t ht1).le (Real.sqrt_nonneg _)
        rw [Real.norm_of_nonneg hnn, div_eq_mul_one_div]
        exact mul_le_mul
          (mul_le_mul (condEtaHat_le μ ℱ s g ht1 ω k) hzk_sq (sq_nonneg _) hα_nn)
          hinv_le (div_nonneg zero_le_one (sq_nonneg _)) (mul_nonneg hα_nn (sq_nonneg Bu))
      · simp only [ψ, Set.indicator_of_notMem hmem, norm_zero]
        have := s.alphaSeq_pos t ht1
        positivity
    have hpull := condExp_stronglyMeasurable_mul_of_bound (ℱ.le (t - 1)) hψ_sm hg_sq_int
      ((s.alphaSeq t / Real.sqrt cfg.ε) * Bu ^ 2 * ((n : ℝ) + 1) ^ 2) hψ_bdd
    have hψg_int : Integrable (fun ω ↦ ψ ω * (g t ω k) ^ 2) μ := by
      have hψ_m0 : StronglyMeasurable ψ := hψ_sm.mono (ℱ.le (t - 1))
      exact hg_sq_int.bdd_mul hψ_m0.aestronglyMeasurable hψ_bdd
    have hψ_cancel : (fun ω ↦ ψ ω * (μ[fun ω' ↦ (g t ω' k) ^ 2 | ℱ (t - 1)]) ω) =ᵐ[μ]
        (Sn n).indicator (fun ω ↦ η ω * (z ω k) ^ 2) := by
      filter_upwards [condSigmaSq_ae_eq μ ℱ g t k] with ω hce
      by_cases hmem : ω ∈ Sn n
      · simp only [ψ, Set.indicator_of_mem hmem]
        have hσ_pos : 0 < σ ω := (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)).trans hmem
        have hce_eq : (μ[fun ω' ↦ (g t ω' k) ^ 2 | ℱ (t - 1)]) ω = (σ ω) ^ 2 := by
          rw [← hce, sq_condSigma]
        rw [hce_eq, div_mul_cancel₀ _ (pow_ne_zero 2 hσ_pos.ne')]
      · simp [ψ, hmem]
    have hint_ψg : ∫ ω, ψ ω * (g t ω k) ^ 2 ∂μ ≤ ∫ ω, η ω * (z ω k) ^ 2 ∂μ := by
      have h1 : ∫ ω, ψ ω * (g t ω k) ^ 2 ∂μ =
          ∫ ω, (μ[fun ω' ↦ ψ ω' * (g t ω' k) ^ 2 | ℱ (t - 1)]) ω ∂μ :=
        (integral_condExp (ℱ.le (t - 1))).symm
      have h2 : ∫ ω, (μ[fun ω' ↦ ψ ω' * (g t ω' k) ^ 2 | ℱ (t - 1)]) ω ∂μ =
          ∫ ω, (Sn n).indicator (fun ω ↦ η ω * (z ω k) ^ 2) ω ∂μ :=
        integral_congr_ae (hpull.trans hψ_cancel)
      rw [h1, h2]
      refine integral_mono (hηz_int.indicator (hSn_m0 n)) hηz_int fun ω ↦ ?_
      by_cases hmem : ω ∈ Sn n
      · simp [hmem]
      · simp only [Set.indicator_of_notMem hmem]
        exact mul_nonneg (condEtaHat_nonneg μ ℱ s g ht1 ω k) (sq_nonneg _)
    have hpt : (Sn n).indicator fA1 ≤ᵐ[μ] fun ω ↦
        ((1 - s.betaSeq t) / 10) * (ψ ω * (g t ω k) ^ 2) +
          C1A * (1 - s.thetaSeq t) * (g t ω k) ^ 2 := by
      filter_upwards [hσ_le] with ω hσω
      by_cases hmem : ω ∈ Sn n
      · simp only [Set.indicator_of_mem hmem, ψ]
        have hσ_pos : 0 < σ ω := (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)).trans hmem
        have hm_sq := prev_moment_sq_le_at_t s (g · ω) ht1 k
        have hA1 := coordTermA1_mul_le_of_pos s ht1 (adamSecondMom_nonneg s (g · ω) (t - 1) k)
          hσ_pos hσω hm_sq (z ω k) (g := g t ω k)
        have hrew : η ω * (z ω k) ^ 2 / (σ ω) ^ 2 * (g t ω k) ^ 2 =
            η ω * (z ω k) ^ 2 * ((g t ω k) ^ 2 / (σ ω) ^ 2) := by ring
        rw [hrew]
        exact hA1
      · simp only [Set.indicator_of_notMem hmem, ψ, zero_mul, mul_zero, zero_add]
        have hC1A_nn : 0 ≤ C1A := by
          simp only [C1A]
          have := cfg.α_pos; have := cfg.ε_pos; have := cfg.θ_pos
          have := sub_pos.mpr cfg.β_lt_one; positivity
        exact mul_nonneg (mul_nonneg hC1A_nn (s.one_sub_thetaSeq_pos ht1).le) (sq_nonneg _)
    have ht1_int : Integrable
        (fun ω ↦ ((1 - s.betaSeq t) / 10) * (ψ ω * (g t ω k) ^ 2)) μ :=
      hψg_int.const_mul _
    have ht2_int : Integrable (fun ω ↦ C1A * (1 - s.thetaSeq t) * (g t ω k) ^ 2) μ :=
      hg_sq_int.const_mul _
    have hrhs_int : Integrable (fun ω ↦
        ((1 - s.betaSeq t) / 10) * (ψ ω * (g t ω k) ^ 2) +
          C1A * (1 - s.thetaSeq t) * (g t ω k) ^ 2) μ :=
      ht1_int.add ht2_int
    calc ∫ ω, (Sn n).indicator fA1 ω ∂μ
        ≤ ∫ ω, (((1 - s.betaSeq t) / 10) * (ψ ω * (g t ω k) ^ 2) +
            C1A * (1 - s.thetaSeq t) * (g t ω k) ^ 2) ∂μ :=
          integral_mono_ae (hfA1_int.indicator (hSn_m0 n)) hrhs_int hpt
      _ = ((1 - s.betaSeq t) / 10) * (∫ ω, ψ ω * (g t ω k) ^ 2 ∂μ) +
            C1A * (1 - s.thetaSeq t) * ∫ ω, (g t ω k) ^ 2 ∂μ := by
          rw [integral_add ht1_int ht2_int, integral_const_mul, integral_const_mul]
      _ ≤ ((1 - s.betaSeq t) / 10) * (∫ ω, η ω * (z ω k) ^ 2 ∂μ) +
            C1A * (1 - s.thetaSeq t) * ∫ ω, (g t ω k) ^ 2 ∂μ :=
          add_le_add (mul_le_mul_of_nonneg_left hint_ψg
            (div_nonneg (s.one_sub_betaSeq_pos ht1).le (by norm_num : (0 : ℝ) ≤ 10))) le_rfl
  have htend : Tendsto (fun n ↦ ∫ ω, (Sn n).indicator fA1 ω ∂μ) atTop
      (𝓝 (∫ ω, Spos.indicator fA1 ω ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun ω ↦ ‖fA1 ω‖)
      (fun n ↦ (hfA1_int.indicator (hSn_m0 n)).aestronglyMeasurable) hfA1_int.norm
      (fun n ↦ Eventually.of_forall fun ω ↦ norm_indicator_le_norm_self fA1 ω) ?_
    refine Eventually.of_forall fun ω ↦ ?_
    by_cases hmem : ω ∈ Spos
    · have hσ_pos : 0 < σ ω := hmem
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / σ ω)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      have hn_gt : 1 / ((n : ℝ) + 1) < σ ω := by
        have h1 : 1 / σ ω < (n : ℝ) + 1 := hN.trans_le (by exact_mod_cast Nat.le_succ_of_le hn)
        rw [div_lt_iff₀ (by positivity)]
        have h2 := (div_lt_iff₀ hσ_pos).mp h1
        linarith
      have hmem_n : ω ∈ Sn n := hn_gt
      simp [hmem, hmem_n]
    · have hnot_n : ∀ n, ω ∉ Sn n := fun n hn ↦
        hmem ((by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)).trans hn)
      simp [hmem, hnot_n]
  rw [integral_congr_ae hzero_compl]
  exact le_of_tendsto' htend hSn_bound

/-- **Perturbed One-Step Stochastic Adam Descent Inequality**: for an adapted gradient stream `g`
bounded a.e. by `G` with `μ[g t | ℱ (t - 1)] =ᵐ[μ] z0` and any `ℱ (t - 1)`-measurable vector
`u` bounded a.e. by `Bu` (`0 ≤ Bu`), we have
`∫ ⟪u, Δ_t - r_t Δ_{t-1}⟫ ≤`
`  -(1 - β_t) ∫ ⟨η̂_t u, z0⟩ + ((1 - β_t)/2) ∫ ‖u‖_{η̂_t}^2 + C_2(1 - θ_t)`.
When `u = z0` (`Bu = G`), this simplifies directly to `expected_inner_adamDelta_diff_le`. -/
theorem expected_inner_adamDelta_diff_of_bdd_le {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m0) {d : ℕ}
    {cfg : AdamSchedule} (s : StepSchedule cfg)
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) {T : ℕ}
    (hg_meas : ∀ i ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ i] (g i))
    {G : ℝ} (hG : 0 ≤ G) (hg_bdd : ∀ i ∈ Finset.Icc 1 T, ∀ᵐ ω ∂μ, ‖g i ω‖ ≤ G)
    {t : ℕ} (ht : t ∈ Finset.Icc 1 T)
    {z0 u : Ω → EuclideanSpace ℝ (Fin d)}
    (hu_meas : StronglyMeasurable[ℱ (t - 1)] u)
    {Bu : ℝ} (hBu : 0 ≤ Bu) (hu_bdd : ∀ᵐ ω ∂μ, ‖u ω‖ ≤ Bu)
    (hunbiased : μ[g t | ℱ (t - 1)] =ᵐ[μ] z0) :
    ∫ ω, ⟪u ω, adamDelta s (g · ω) t - stepRatio s t • adamDelta s (g · ω) (t - 1)⟫_ℝ ∂μ ≤
      -(1 - s.betaSeq t) *
          (∑ k : Fin d, ∫ ω, condEtaHat μ ℱ s g t ω k * u ω k * z0 ω k ∂μ) +
        ((1 - s.betaSeq t) / 2) *
          ∫ ω, weightedSqNorm (condEtaHat μ ℱ s g t ω) (u ω) ∂μ +
        constC2 cfg d G * (1 - s.thetaSeq t) := by
  have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
  have htT : t ≤ T := (Finset.mem_Icc.mp ht).2
  set σ := fun ω (k : Fin d) ↦ condSigma μ ℱ g t ω k
  set η := fun ω (k : Fin d) ↦ condEtaHat μ ℱ s g t ω k
  set mP := fun ω (k : Fin d) ↦ adamFirstMom s (g · ω) (t - 1) k
  set vP := fun ω (k : Fin d) ↦ adamSecondMom s (g · ω) (t - 1) k
  set diff := fun ω ↦ adamDelta s (g · ω) t - stepRatio s t • adamDelta s (g · ω) (t - 1)
  have hdiff_sm : StronglyMeasurable diff := by
    have h1 := (stronglyMeasurable_adamDelta ℱ s g hg_meas htT).mono (ℱ.le t)
    have h2 := (stronglyMeasurable_adamDelta ℱ s g hg_meas (t := t - 1) (by omega)).mono
      (ℱ.le (t - 1))
    exact sm_ext (h1.sub (h2.const_smul (stepRatio s t))) (fun _ ↦ rfl)
  have hu_sm0 : StronglyMeasurable u := hu_meas.mono (ℱ.le (t - 1))
  have hall : ∀ᵐ ω ∂μ, ∀ i ∈ Finset.Icc 1 T, ‖g i ω‖ ≤ G :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr hg_bdd
  have hcoord_int : ∀ k : Fin d, Integrable (fun ω ↦ u ω k * diff ω k) μ := by
    intro k
    have hsm : StronglyMeasurable (fun ω ↦ u ω k * diff ω k) :=
      sm_ext (((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_stronglyMeasurable hu_sm0).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_stronglyMeasurable hdiff_sm))
        (fun _ ↦ rfl)
    let Bd := G * s.alphaSeq t / Real.sqrt cfg.ε +
      stepRatio s t * (G * s.alphaSeq (t - 1) / Real.sqrt cfg.ε)
    refine Integrable.of_bound hsm.aestronglyMeasurable (Bu * Bd) ?_
    filter_upwards [hall, hu_bdd] with ω hω huω
    have huk : |u ω k| ≤ Bu := (abs_coord_le_norm (u ω) k).trans huω
    have hdk : |diff ω k| ≤ Bd := by
      have habs : |diff ω k| ≤ ‖diff ω‖ := abs_coord_le_norm (diff ω) k
      have htri : ‖diff ω‖ ≤ ‖adamDelta s (g · ω) t‖ +
          stepRatio s t * ‖adamDelta s (g · ω) (t - 1)‖ := by
        calc ‖adamDelta s (g · ω) t - stepRatio s t • adamDelta s (g · ω) (t - 1)‖
            ≤ ‖adamDelta s (g · ω) t‖ + ‖stepRatio s t • adamDelta s (g · ω) (t - 1)‖ :=
              norm_sub_le _ _
          _ = ‖adamDelta s (g · ω) t‖ + stepRatio s t * ‖adamDelta s (g · ω) (t - 1)‖ := by
              rw [norm_smul, Real.norm_of_nonneg (stepRatio_nonneg s t)]
      have hd1 := norm_adamDelta_le s (g · ω) hG hω ht
      have hd2 : stepRatio s t * ‖adamDelta s (g · ω) (t - 1)‖ ≤
          stepRatio s t * (G * s.alphaSeq (t - 1) / Real.sqrt cfg.ε) := by
        rcases eq_or_lt_of_le ht1 with rfl | hgt
        · simp [stepRatio_def]
        · exact mul_le_mul_of_nonneg_left
            (norm_adamDelta_le s (g · ω) hG hω (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
            (stepRatio_nonneg s t)
      exact habs.trans (htri.trans (add_le_add hd1 hd2))
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul huk hdk (abs_nonneg _) hBu
  have hinner_eq : ∫ ω, ⟪u ω, diff ω⟫_ℝ ∂μ = ∑ k : Fin d, ∫ ω, u ω k * diff ω k ∂μ := by
    have hpt : (fun ω ↦ ⟪u ω, diff ω⟫_ℝ) = fun ω ↦ ∑ k : Fin d, u ω k * diff ω k := by
      ext ω
      rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    rw [hpt, integral_finsetSum Finset.univ (fun k _ ↦ hcoord_int k)]
  have hg_int : Integrable (g t) μ :=
    Integrable.of_bound ((hg_meas t ht).mono (ℱ.le t)).aestronglyMeasurable G (hg_bdd t ht)
  have hσ_le_all : ∀ k : Fin d, ∀ᵐ ω ∂μ, σ ω k ≤ G ∧ (σ ω k) ^ 2 ≤ G ^ 2 := by
    intro k
    filter_upwards [sum_condSigmaSq_ae_le ℱ g (hg_meas t ht) (hg_bdd t ht)] with ω hω
    have hsq_le : condSigmaSq μ ℱ g t ω k ≤ G ^ 2 :=
      (Finset.single_le_sum (fun j _ ↦ condSigmaSq_nonneg μ ℱ g t ω j) (Finset.mem_univ k)).trans hω
    exact ⟨by simpa [σ, condSigma_def, Real.sqrt_sq hG] using Real.sqrt_le_sqrt hsq_le,
      by simpa [σ, sq_condSigma] using hsq_le⟩
  have hηu_int : ∀ k : Fin d, Integrable (fun ω ↦ η ω k * (u ω k) ^ 2) μ := by
    intro k
    have hsm : StronglyMeasurable (fun ω ↦ η ω k * (u ω k) ^ 2) :=
      sm_ext (((stronglyMeasurable_condEtaHat μ ℱ s g hg_meas htT k).mono (ℱ.le (t - 1))).mul
        (((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_stronglyMeasurable hu_sm0).pow 2))
        (fun _ ↦ rfl)
    refine Integrable.of_bound hsm.aestronglyMeasurable
      ((s.alphaSeq t / Real.sqrt cfg.ε) * Bu ^ 2) ?_
    filter_upwards [hu_bdd] with ω huω
    rw [Real.norm_of_nonneg (mul_nonneg (condEtaHat_nonneg μ ℱ s g ht1 ω k) (sq_nonneg _))]
    have huk : (u ω k) ^ 2 ≤ Bu ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) ((abs_coord_le_norm (u ω) k).trans huω) 2
    exact mul_le_mul (condEtaHat_le μ ℱ s g ht1 ω k) huk (sq_nonneg _)
      (div_nonneg (s.alphaSeq_pos t ht1).le (Real.sqrt_nonneg _))
  let c1 := (5 * cfg.α * G * (1 - cfg.β)) / (2 * cfg.ε * Real.sqrt cfg.θ) *
    (cfg.β / ((1 - cfg.β) * Real.sqrt (cfg.thetaOne * cfg.constC1 * (1 - cfg.gamma))) + 1) ^ 2
  let c2 := 5 * cfg.α * G / (2 * cfg.ε * Real.sqrt cfg.θ)
  let c3 := (5 * cfg.β ^ 2 * cfg.α * Real.sqrt cfg.ε) /
    (2 * Real.sqrt cfg.θ * (1 - cfg.β) * cfg.thetaOne * cfg.constC1 * (1 - cfg.gamma))
  let c4 := (5 * cfg.α * Real.sqrt (G ^ 2 + cfg.ε) * cfg.β ^ 2) /
    (2 * (1 - cfg.β) * Real.sqrt cfg.θ * cfg.thetaOne * cfg.constC1 * (1 - cfg.gamma) * cfg.ε)
  let c5 := (5 * cfg.α * Real.sqrt (G ^ 2 + cfg.ε) * cfg.β ^ 2) /
    (2 * (1 - cfg.β) * Real.sqrt cfg.θ * cfg.thetaOne * cfg.constC1 * (1 - cfg.gamma))
  have hcoord_le : ∀ k : Fin d, ∫ ω, u ω k * diff ω k ∂μ ≤
      -(1 - s.betaSeq t) * (∫ ω, η ω k * u ω k * z0 ω k ∂μ) +
        ((1 - s.betaSeq t) / 2) * (∫ ω, η ω k * (u ω k) ^ 2 ∂μ) +
        (c1 + c2 + c4) * (1 - s.thetaSeq t) * (∫ ω, (g t ω k) ^ 2 ∂μ) +
        (c3 + c5) * (1 - s.thetaSeq t) := by
    intro k
    have hg_sq_int : Integrable (fun ω ↦ (g t ω k) ^ 2) μ :=
      integrable_coord_sq ℱ g (hg_meas t ht) (hg_bdd t ht) k
    have hgk_int : Integrable (fun ω ↦ g t ω k) μ :=
      (EuclideanSpace.proj (𝕜 := ℝ) k).integrable_comp hg_int
    have hce_coord : μ[fun ω' ↦ g t ω' k | ℱ (t - 1)] =ᵐ[μ] fun ω ↦ z0 ω k := by
      have hcomm := ContinuousLinearMap.comp_condExp_comm hg_int
        (EuclideanSpace.proj (𝕜 := ℝ) k) (m := ℱ (t - 1))
      have hproj : (EuclideanSpace.proj (𝕜 := ℝ) k) ∘ g t = fun ω' ↦ g t ω' k := rfl
      rw [hproj] at hcomm
      filter_upwards [hcomm.symm, hunbiased] with ω h1 h2
      rw [h1]
      exact congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v k) h2
    let φ : Ω → ℝ := fun ω ↦ -(1 - s.betaSeq t) * η ω k * u ω k
    have hφ_sm : StronglyMeasurable[ℱ (t - 1)] φ :=
      sm_ext (((stronglyMeasurable_condEtaHat μ ℱ s g hg_meas htT k).const_mul
        (-(1 - s.betaSeq t))).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_stronglyMeasurable hu_meas))
        (fun _ ↦ rfl)
    have hφ_bdd : ∀ᵐ ω ∂μ, ‖φ ω‖ ≤ (s.alphaSeq t / Real.sqrt cfg.ε) * Bu := by
      filter_upwards [hu_bdd] with ω huω
      have huk : |u ω k| ≤ Bu := (abs_coord_le_norm (u ω) k).trans huω
      have h1mb_le1 : 1 - s.betaSeq t ≤ 1 := sub_le_self 1 (s.betaSeq_nonneg t ht1)
      rw [Real.norm_eq_abs]
      change |-(1 - s.betaSeq t) * η ω k * u ω k| ≤ _
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos (s.one_sub_betaSeq_pos ht1),
        abs_of_nonneg (condEtaHat_nonneg μ ℱ s g ht1 ω k)]
      have h1 : (1 - s.betaSeq t) * η ω k ≤ 1 * (s.alphaSeq t / Real.sqrt cfg.ε) :=
        mul_le_mul h1mb_le1 (condEtaHat_le μ ℱ s g ht1 ω k)
          (condEtaHat_nonneg μ ℱ s g ht1 ω k) zero_le_one
      rw [one_mul] at h1
      exact mul_le_mul h1 huk (abs_nonneg _)
        (div_nonneg (s.alphaSeq_pos t ht1).le (Real.sqrt_nonneg _))
    have hφg_int : Integrable (fun ω ↦ φ ω * g t ω k) μ :=
      hgk_int.bdd_mul (hφ_sm.mono (ℱ.le (t - 1))).aestronglyMeasurable hφ_bdd
    have hdrift : ∫ ω, u ω k * (-(1 - s.betaSeq t) * η ω k * g t ω k) ∂μ =
        -(1 - s.betaSeq t) * ∫ ω, η ω k * u ω k * z0 ω k ∂μ := by
      have heq_fn : (fun ω ↦ u ω k * (-(1 - s.betaSeq t) * η ω k * g t ω k)) =
          fun ω ↦ φ ω * g t ω k := by ext ω; simp only [φ]; ring
      rw [heq_fn, ← integral_condExp (ℱ.le (t - 1))]
      have hpull := condExp_stronglyMeasurable_mul_of_bound (ℱ.le (t - 1)) hφ_sm hgk_int
        ((s.alphaSeq t / Real.sqrt cfg.ε) * Bu) hφ_bdd
      have hprod_ae : (fun ω ↦ (μ[fun ω' ↦ φ ω' * g t ω' k | ℱ (t - 1)]) ω) =ᵐ[μ]
          fun ω ↦ -(1 - s.betaSeq t) * (η ω k * u ω k * z0 ω k) := by
        filter_upwards [hpull, hce_coord] with ω hp hc
        change (μ[(φ * fun ω' ↦ g t ω' k) | ℱ (t - 1)]) ω = _
        rw [hp, Pi.mul_apply, hc]
        simp only [φ]
        ring
      rw [integral_congr_ae hprod_ae, integral_const_mul]
    let rem25 : Ω → ℝ := fun ω ↦ u ω k *
      (coordTermA2 s t (g t ω k) (σ ω k) (vP ω k) +
        coordTermA3 s t (g t ω k) (mP ω k) (vP ω k) (σ ω k) +
        coordTermA4 s t (g t ω k) (σ ω k) (mP ω k) (vP ω k) +
        coordTermA5 s t (g t ω k) (σ ω k) (mP ω k) (vP ω k))
    have hrem25_le_ae : rem25 ≤ᵐ[μ] fun ω ↦
        (4 * ((1 - s.betaSeq t) / 10)) * (η ω k * (u ω k) ^ 2) +
          (c2 + c4) * (1 - s.thetaSeq t) * (g t ω k) ^ 2 +
          (c3 + c5) * (1 - s.thetaSeq t) := by
      filter_upwards [hσ_le_all k] with ω ⟨hσG, hσsqG⟩
      have hvP_nn : 0 ≤ vP ω k := adamSecondMom_nonneg s (g · ω) (t - 1) k
      have hm_sq : (mP ω k) ^ 2 ≤
          vP ω k / (cfg.constC1 * (1 - cfg.gamma) * (1 - s.thetaSeq t)) :=
        prev_moment_sq_le_at_t s (g · ω) ht1 k
      have hσ_nn : 0 ≤ σ ω k := condSigma_nonneg μ ℱ g t ω k
      have hη_eq : s.alphaSeq t / Real.sqrt (s.thetaSeq t * vP ω k +
          (1 - s.thetaSeq t) * (σ ω k) ^ 2 + cfg.ε) = η ω k := by
        simp only [η, condEtaHat_def, condVh_def, σ, vP]
      have hA2 := coordTermA2_mul_le s ht1 hvP_nn hσ_nn hσG (u ω k) (g := g t ω k)
      have hA3 := coordTermA3_mul_le s ht1 hvP_nn (σ ω k) hm_sq (u ω k) (g := g t ω k)
      have hA4 := coordTermA4_mul_le s ht1 hvP_nn hσsqG hm_sq (u ω k) (g := g t ω k)
      have hA5 := coordTermA5_mul_le s ht1 hvP_nn hσsqG hm_sq (u ω k) (g := g t ω k)
      dsimp only at hA2 hA3 hA4 hA5
      rw [hη_eq] at hA2 hA3 hA4 hA5
      calc rem25 ω
          = u ω k * coordTermA2 s t (g t ω k) (σ ω k) (vP ω k) +
              u ω k * coordTermA3 s t (g t ω k) (mP ω k) (vP ω k) (σ ω k) +
              u ω k * coordTermA4 s t (g t ω k) (σ ω k) (mP ω k) (vP ω k) +
              u ω k * coordTermA5 s t (g t ω k) (σ ω k) (mP ω k) (vP ω k) := by
            simp only [rem25]; ring
        _ ≤ _ := add_le_add (add_le_add (add_le_add hA2 hA3) hA4) hA5
        _ = (4 * ((1 - s.betaSeq t) / 10)) * (η ω k * (u ω k) ^ 2) +
              (c2 + c4) * (1 - s.thetaSeq t) * (g t ω k) ^ 2 +
              (c3 + c5) * (1 - s.thetaSeq t) := by
            dsimp only [c2, c3, c4, c5]; ring
    have hsplit_pt : ∀ ω, u ω k * diff ω k =
        u ω k * (-(1 - s.betaSeq t) * η ω k * g t ω k) +
          u ω k * coordTermA1 s t (g t ω k) (σ ω k) (mP ω k) (vP ω k) + rem25 ω := by
      intro ω
      have h1 := adamDelta_diff_coord_eq s (g · ω) ht1 (σ ω k) k
      change u ω k * (adamDelta s (g · ω) t - stepRatio s t • adamDelta s (g · ω) (t - 1)) k = _
      rw [h1]
      simp only [rem25, η, condEtaHat_def, condVh_def, σ, mP, vP]
      ring
    have hdrift_int : Integrable (fun ω ↦ u ω k * (-(1 - s.betaSeq t) * η ω k * g t ω k)) μ := by
      have heq_fn : (fun ω ↦ u ω k * (-(1 - s.betaSeq t) * η ω k * g t ω k)) =
          fun ω ↦ φ ω * g t ω k := by ext ω; simp only [φ]; ring
      rwa [heq_fn]
    have hA1_int : Integrable
        (fun ω ↦ u ω k * coordTermA1 s t (g t ω k) (σ ω k) (mP ω k) (vP ω k)) μ :=
      integrable_mul_coordTermA1 ℱ s g hg_meas hG hg_bdd ht hu_meas hBu hu_bdd k
    have hrem25_int : Integrable rem25 μ := by
      have heq : rem25 = fun ω ↦ u ω k * diff ω k -
          (u ω k * (-(1 - s.betaSeq t) * η ω k * g t ω k) +
            u ω k * coordTermA1 s t (g t ω k) (σ ω k) (mP ω k) (vP ω k)) := by
        ext ω; linarith [hsplit_pt ω]
      rw [heq]
      exact (hcoord_int k).sub (hdrift_int.add hA1_int)
    have hrhs_t1 : Integrable
        (fun ω ↦ (4 * ((1 - s.betaSeq t) / 10)) * (η ω k * (u ω k) ^ 2)) μ :=
      (hηu_int k).const_mul _
    have hrhs_t2 : Integrable
        (fun ω ↦ (c2 + c4) * (1 - s.thetaSeq t) * (g t ω k) ^ 2) μ :=
      hg_sq_int.const_mul _
    have hrhs_t12 : Integrable (fun ω ↦
        (4 * ((1 - s.betaSeq t) / 10)) * (η ω k * (u ω k) ^ 2) +
          (c2 + c4) * (1 - s.thetaSeq t) * (g t ω k) ^ 2) μ :=
      hrhs_t1.add hrhs_t2
    have hrhs_t3 : Integrable (fun _ : Ω ↦ (c3 + c5) * (1 - s.thetaSeq t)) μ :=
      integrable_const _
    have hrhs25_int : Integrable (fun ω ↦
        (4 * ((1 - s.betaSeq t) / 10)) * (η ω k * (u ω k) ^ 2) +
          (c2 + c4) * (1 - s.thetaSeq t) * (g t ω k) ^ 2 +
          (c3 + c5) * (1 - s.thetaSeq t)) μ :=
      hrhs_t12.add hrhs_t3
    have hrem25_int_le : ∫ ω, rem25 ω ∂μ ≤
        (4 * ((1 - s.betaSeq t) / 10)) * (∫ ω, η ω k * (u ω k) ^ 2 ∂μ) +
          (c2 + c4) * (1 - s.thetaSeq t) * (∫ ω, (g t ω k) ^ 2 ∂μ) +
          (c3 + c5) * (1 - s.thetaSeq t) := by
      have h1 := integral_mono_ae hrem25_int hrhs25_int hrem25_le_ae
      rw [integral_add hrhs_t12 hrhs_t3, integral_add hrhs_t1 hrhs_t2,
        integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul] at h1
      exact h1
    have hA1_int_le : ∫ ω, u ω k * coordTermA1 s t (g t ω k) (σ ω k) (mP ω k) (vP ω k) ∂μ ≤
        ((1 - s.betaSeq t) / 10) * (∫ ω, η ω k * (u ω k) ^ 2 ∂μ) +
          c1 * (1 - s.thetaSeq t) * ∫ ω, (g t ω k) ^ 2 ∂μ :=
      integral_mul_coordTermA1_le ℱ s g hg_meas hG hg_bdd ht hu_meas hBu hu_bdd k
    have hsplit_int : ∫ ω, u ω k * diff ω k ∂μ =
        ∫ ω, u ω k * (-(1 - s.betaSeq t) * η ω k * g t ω k) ∂μ +
          ∫ ω, u ω k * coordTermA1 s t (g t ω k) (σ ω k) (mP ω k) (vP ω k) ∂μ +
          ∫ ω, rem25 ω ∂μ := by
      have hdA1 : Integrable (fun ω ↦
          u ω k * (-(1 - s.betaSeq t) * η ω k * g t ω k) +
            u ω k * coordTermA1 s t (g t ω k) (σ ω k) (mP ω k) (vP ω k)) μ :=
        hdrift_int.add hA1_int
      have hfn : (fun ω ↦ u ω k * diff ω k) = fun ω ↦
          (u ω k * (-(1 - s.betaSeq t) * η ω k * g t ω k) +
            u ω k * coordTermA1 s t (g t ω k) (σ ω k) (mP ω k) (vP ω k)) + rem25 ω :=
        funext hsplit_pt
      rw [hfn, integral_add hdA1 hrem25_int, integral_add hdrift_int hA1_int]
    calc ∫ ω, u ω k * diff ω k ∂μ
        = -(1 - s.betaSeq t) * (∫ ω, η ω k * u ω k * z0 ω k ∂μ) +
            ∫ ω, u ω k * coordTermA1 s t (g t ω k) (σ ω k) (mP ω k) (vP ω k) ∂μ +
            ∫ ω, rem25 ω ∂μ := by rw [hsplit_int, hdrift]
      _ ≤ -(1 - s.betaSeq t) * (∫ ω, η ω k * u ω k * z0 ω k ∂μ) +
            (((1 - s.betaSeq t) / 10) * (∫ ω, η ω k * (u ω k) ^ 2 ∂μ) +
              c1 * (1 - s.thetaSeq t) * ∫ ω, (g t ω k) ^ 2 ∂μ) +
            ((4 * ((1 - s.betaSeq t) / 10)) * (∫ ω, η ω k * (u ω k) ^ 2 ∂μ) +
              (c2 + c4) * (1 - s.thetaSeq t) * (∫ ω, (g t ω k) ^ 2 ∂μ) +
              (c3 + c5) * (1 - s.thetaSeq t)) :=
          add_le_add (add_le_add le_rfl hA1_int_le) hrem25_int_le
      _ = -(1 - s.betaSeq t) * (∫ ω, η ω k * u ω k * z0 ω k ∂μ) +
            ((1 - s.betaSeq t) / 2) * (∫ ω, η ω k * (u ω k) ^ 2 ∂μ) +
            (c1 + c2 + c4) * (1 - s.thetaSeq t) * (∫ ω, (g t ω k) ^ 2 ∂μ) +
            (c3 + c5) * (1 - s.thetaSeq t) := by ring
  have hsum_int : ∑ k : Fin d, ∫ ω, u ω k * diff ω k ∂μ ≤
      -(1 - s.betaSeq t) * (∑ k : Fin d, ∫ ω, η ω k * u ω k * z0 ω k ∂μ) +
        ((1 - s.betaSeq t) / 2) * (∑ k : Fin d, ∫ ω, η ω k * (u ω k) ^ 2 ∂μ) +
        (c1 + c2 + c4) * (1 - s.thetaSeq t) * (∑ k : Fin d, ∫ ω, (g t ω k) ^ 2 ∂μ) +
        (c3 + c5) * (d : ℝ) * (1 - s.thetaSeq t) := by
    calc ∑ k : Fin d, ∫ ω, u ω k * diff ω k ∂μ
        ≤ ∑ k : Fin d, (-(1 - s.betaSeq t) * (∫ ω, η ω k * u ω k * z0 ω k ∂μ) +
            ((1 - s.betaSeq t) / 2) * (∫ ω, η ω k * (u ω k) ^ 2 ∂μ) +
            (c1 + c2 + c4) * (1 - s.thetaSeq t) * (∫ ω, (g t ω k) ^ 2 ∂μ) +
            (c3 + c5) * (1 - s.thetaSeq t)) := Finset.sum_le_sum fun k _ ↦ hcoord_le k
      _ = -(1 - s.betaSeq t) * (∑ k : Fin d, ∫ ω, η ω k * u ω k * z0 ω k ∂μ) +
            ((1 - s.betaSeq t) / 2) * (∑ k : Fin d, ∫ ω, η ω k * (u ω k) ^ 2 ∂μ) +
            (c1 + c2 + c4) * (1 - s.thetaSeq t) * (∑ k : Fin d, ∫ ω, (g t ω k) ^ 2 ∂μ) +
            (c3 + c5) * (d : ℝ) * (1 - s.thetaSeq t) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          ring
  have hw_eq : ∑ k : Fin d, ∫ ω, η ω k * (u ω k) ^ 2 ∂μ =
      ∫ ω, weightedSqNorm (η ω) (u ω) ∂μ := by
    rw [← integral_finsetSum Finset.univ (fun k _ ↦ hηu_int k)]
    rfl
  have hg_sum_le : ∑ k : Fin d, ∫ ω, (g t ω k) ^ 2 ∂μ ≤ G ^ 2 := by
    rw [← integral_finsetSum Finset.univ
      (fun k _ ↦ integrable_coord_sq ℱ g (hg_meas t ht) (hg_bdd t ht) k)]
    have h1 : (fun ω ↦ ∑ k : Fin d, (g t ω k) ^ 2) ≤ᵐ[μ] fun _ ↦ G ^ 2 := by
      filter_upwards [hg_bdd t ht] with ω hω
      rw [← EuclideanSpace.real_norm_sq_eq]
      exact pow_le_pow_left₀ (norm_nonneg _) hω 2
    have h2 := integral_mono_ae
      (integrable_finsetSum Finset.univ
        fun k _ ↦ integrable_coord_sq ℱ g (hg_meas t ht) (hg_bdd t ht) k)
      (integrable_const (G ^ 2)) h1
    simpa [probReal_univ] using h2
  have hc124_nn : 0 ≤ (c1 + c2 + c4) * (1 - s.thetaSeq t) := by
    have := cfg.α_pos; have := cfg.ε_pos; have := cfg.θ_pos
    have := sub_pos.mpr cfg.β_lt_one; have := cfg.thetaOne_pos
    have := cfg.constC1_pos; have := cfg.one_sub_gamma_pos
    have := s.one_sub_thetaSeq_pos ht1
    simp only [c1, c2, c4]
    positivity
  have hC2_eq : (c1 + c2 + c4) * (1 - s.thetaSeq t) * G ^ 2 +
      (c3 + c5) * (d : ℝ) * (1 - s.thetaSeq t) = constC2 cfg d G * (1 - s.thetaSeq t) := by
    rw [constC2_def]
    simp only [c1, c2, c3, c4, c5]
    ring
  rw [hinner_eq]
  rw [hw_eq] at hsum_int
  have hg_term := mul_le_mul_of_nonneg_left hg_sum_le hc124_nn
  linarith [hsum_int, hg_term, hC2_eq]

/-- **Shared One-Step Stochastic Adam Descent Inequality** (`sample-acmsmall.tex:714-847,
1000-1028, 1187-1215`): for any adapted gradient stream `g` bounded a.e. by `G` with conditional
mean `μ[g t | ℱ (t - 1)] =ᵐ[μ] z`,
`∫ ⟪z, Δ_t - r_t Δ_{t-1}⟫ ≤ -((1 - β)/2) ∫ ‖z‖_{η̂_t}^2 + C_2 (1 - θ_t)`. -/
theorem expected_inner_adamDelta_diff_le {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m0) {d : ℕ} {cfg : AdamSchedule}
    (s : StepSchedule cfg) (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) {T : ℕ}
    (hg_meas : ∀ i ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ i] (g i))
    {G : ℝ} (hG : 0 ≤ G) (hg_bdd : ∀ i ∈ Finset.Icc 1 T, ∀ᵐ ω ∂μ, ‖g i ω‖ ≤ G)
    {t : ℕ} (ht : t ∈ Finset.Icc 1 T)
    {z : Ω → EuclideanSpace ℝ (Fin d)} (hz_meas : StronglyMeasurable[ℱ (t - 1)] z)
    (hunbiased : μ[g t | ℱ (t - 1)] =ᵐ[μ] z) :
    ∫ ω, ⟪z ω, adamDelta s (g · ω) t - stepRatio s t • adamDelta s (g · ω) (t - 1)⟫_ℝ ∂μ ≤
      -((1 - cfg.β) / 2) * ∫ ω, weightedSqNorm (condEtaHat μ ℱ s g t ω) (z ω) ∂μ +
        constC2 cfg d G * (1 - s.thetaSeq t) := by
  have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
  have htT : t ≤ T := (Finset.mem_Icc.mp ht).2
  have hz_bdd : ∀ᵐ ω ∂μ, ‖z ω‖ ≤ G := by
    have hce_bdd : ∀ᵐ ω ∂μ, ‖(μ[g t | ℱ (t - 1)]) ω‖ ≤ G :=
      ae_bdd_norm_condExp_of_ae_bdd_norm (hg_bdd t ht)
    filter_upwards [hunbiased, hce_bdd] with ω h1 h2
    rwa [← h1]
  have hmain := expected_inner_adamDelta_diff_of_bdd_le ℱ s g hg_meas hG hg_bdd ht hz_meas hG
    hz_bdd hunbiased
  have hz_sm0 : StronglyMeasurable z := hz_meas.mono (ℱ.le (t - 1))
  have hηz_int : ∀ k : Fin d,
      Integrable (fun ω ↦ condEtaHat μ ℱ s g t ω k * (z ω k) ^ 2) μ := by
    intro k
    have hsm : StronglyMeasurable (fun ω ↦ condEtaHat μ ℱ s g t ω k * (z ω k) ^ 2) :=
      sm_ext (((stronglyMeasurable_condEtaHat μ ℱ s g hg_meas htT k).mono (ℱ.le (t - 1))).mul
        (((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_stronglyMeasurable hz_sm0).pow 2))
        (fun _ ↦ rfl)
    refine Integrable.of_bound hsm.aestronglyMeasurable
      ((s.alphaSeq t / Real.sqrt cfg.ε) * G ^ 2) ?_
    filter_upwards [hz_bdd] with ω hzω
    rw [Real.norm_of_nonneg (mul_nonneg (condEtaHat_nonneg μ ℱ s g ht1 ω k) (sq_nonneg _))]
    have hzk : (z ω k) ^ 2 ≤ G ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) ((abs_coord_le_norm (z ω) k).trans hzω) 2
    exact mul_le_mul (condEtaHat_le μ ℱ s g ht1 ω k) hzk (sq_nonneg _)
      (div_nonneg (s.alphaSeq_pos t ht1).le (Real.sqrt_nonneg _))
  have hcross_eq :
      (∑ k : Fin d, ∫ ω, condEtaHat μ ℱ s g t ω k * z ω k * z ω k ∂μ) =
        ∫ ω, weightedSqNorm (condEtaHat μ ℱ s g t ω) (z ω) ∂μ := by
    have hmul : ∀ k : Fin d,
        (fun ω ↦ condEtaHat μ ℱ s g t ω k * z ω k * z ω k) =
          fun ω ↦ condEtaHat μ ℱ s g t ω k * (z ω k) ^ 2 := fun k ↦ by ext ω; ring
    simp_rw [hmul]
    rw [← integral_finsetSum Finset.univ (fun k _ ↦ hηz_int k)]
    rfl
  rw [hcross_eq] at hmain
  have hw_nn : 0 ≤ ∫ ω, weightedSqNorm (condEtaHat μ ℱ s g t ω) (z ω) ∂μ :=
    integral_nonneg fun ω ↦ weightedSqNorm_nonneg (condEtaHat_nonneg μ ℱ s g ht1 ω) (z ω)
  have hβ_cmp : -((1 - s.betaSeq t) / 2) *
        ∫ ω, weightedSqNorm (condEtaHat μ ℱ s g t ω) (z ω) ∂μ ≤
      -((1 - cfg.β) / 2) * ∫ ω, weightedSqNorm (condEtaHat μ ℱ s g t ω) (z ω) ∂μ :=
    mul_le_mul_of_nonneg_right (by linarith [s.one_sub_betaSeq_ge ht1]) hw_nn
  linarith [hmain, hβ_cmp]

/-- **Lemma 4.10** (`sample-acmsmall.tex:1129-1154`): concrete expectation form of the
multi-worker error-feedback cross bound directly on `singleAdamError` and `adamDelta`, proving
`δg ≤ 1` (`[NeZero d]`) and integrability internally without cross-worker independence. -/
theorem expected_multi_singleAdamError_cross_le {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m0) {d N : ℕ} [NeZero d]
    (hN : 0 < N) {cfg : AdamSchedule} (s : StepSchedule cfg)
    {Q_g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {δg : ℝ}
    (hQg : IsContractiveQuantizer Q_g δg) (hQg_m : Measurable Q_g)
    (g : Fin N → ℕ → Ω → EuclideanSpace ℝ (Fin d)) {G : ℝ} (hG : 0 ≤ G) (T : ℕ)
    (hg_meas : ∀ i, ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ t] (g i t))
    (hg_bdd : ∀ i, ∀ t ∈ Finset.Icc 1 T, ∀ᵐ ω ∂μ, ‖g i t ω‖ ≤ G) :
    ∫ ω, ((N : ℝ) ^ 2)⁻¹ * ∑ t ∈ Finset.Icc 1 T, ∑ i : Fin N, ∑ j : Fin N,
        ‖singleAdamError s Q_g (g i · ω) t‖ * ‖adamDelta s (g j · ω) t‖ ∂μ ≤
      ((1 - δg) / (δg * N)) * ∑ i : Fin N,
        ∫ ω, ∑ t ∈ Finset.Icc 1 T, ‖adamDelta s (g i · ω) t‖ ^ 2 ∂μ := by
  have hδg1 : δg ≤ 1 := by
    let i0 : Fin d := ⟨0, NeZero.pos d⟩
    have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
      ⟨0, WithLp.toLp 2 (fun _ ↦ 1), fun h ↦ by
        have hi := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i0) h; simp at hi⟩
    exact hQg.le_one
  have hint_delta : ∀ i : Fin N, ∀ t ∈ Finset.Icc 1 T,
      Integrable (fun ω ↦ ‖adamDelta s (g i · ω) t‖ ^ 2) μ ∧
        (∃ Bd : ℝ, 0 ≤ Bd ∧ ∀ᵐ ω ∂μ, ‖adamDelta s (g i · ω) t‖ ≤ Bd) := by
    intro i t ht
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have htT : t ≤ T := (Finset.mem_Icc.mp ht).2
    have hsm := (stronglyMeasurable_adamDelta ℱ s (g i) (hg_meas i) htT).mono (ℱ.le t)
    have hall : ∀ᵐ ω ∂μ, ∀ m ∈ Finset.Icc 1 T, ‖g i m ω‖ ≤ G :=
      (ae_ball_iff (Finset.countable_toSet _)).mpr (hg_bdd i)
    let Bd := G * s.alphaSeq t / Real.sqrt cfg.ε
    have hα0 : 0 < s.alphaSeq t := s.alphaSeq_pos t ht1
    have hbd : ∀ᵐ ω ∂μ, ‖adamDelta s (g i · ω) t‖ ≤ Bd := by
      filter_upwards [hall] with ω hω using norm_adamDelta_le s (g i · ω) hG hω ht
    refine ⟨Integrable.of_bound (hsm.norm.pow 2).aestronglyMeasurable (Bd ^ 2) ?_, Bd,
      by positivity, hbd⟩
    filter_upwards [hbd] with ω hω
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) hω 2
  have hintR : ∀ i : Fin N,
      Integrable (fun ω ↦ ∑ t ∈ Finset.Icc 1 T, ‖adamPosStep s (g i · ω) t‖ ^ 2) μ :=
    fun i ↦ by
      simpa only [norm_adamPosStep] using
        integrable_finsetSum (Finset.Icc 1 T) fun t ht ↦ (hint_delta i t ht).1
  have hint_cross : ∀ t ∈ Finset.Icc 1 T, ∀ i j : Fin N,
      Integrable (fun ω ↦
        ‖singleAdamError s Q_g (g i · ω) t‖ * ‖adamPosStep s (g j · ω) t‖) μ := by
    intro t ht i j
    have htT : t ≤ T + 1 := by have := (Finset.mem_Icc.mp ht).2; omega
    have he_sm := (stronglyMeasurable_singleAdamError ℱ s hQg_m (g i) (hg_meas i) htT).mono
      (ℱ.le (t - 1))
    have hΔ_sm := (stronglyMeasurable_adamDelta ℱ s (g j) (hg_meas j)
      (Finset.mem_Icc.mp ht).2).mono (ℱ.le t)
    obtain ⟨Be, hBe0, he_bd, _⟩ := ae_bdd_singleAdam s hQg 0 (g i) hG (hg_bdd i) t htT
    obtain ⟨_, Bd, hBd0, hΔ_bd⟩ := hint_delta j t ht
    have hsm : StronglyMeasurable
        (fun ω ↦ ‖singleAdamError s Q_g (g i · ω) t‖ * ‖adamDelta s (g j · ω) t‖) :=
      he_sm.norm.mul hΔ_sm.norm
    have hint : Integrable
        (fun ω ↦ ‖singleAdamError s Q_g (g i · ω) t‖ * ‖adamDelta s (g j · ω) t‖) μ := by
      refine Integrable.of_bound hsm.aestronglyMeasurable (Be * Bd) ?_
      filter_upwards [he_bd, hΔ_bd] with ω heω hΔω
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact mul_le_mul heω hΔω (norm_nonneg _) hBe0
    simpa only [norm_adamPosStep] using hint
  have hintL : Integrable (fun ω ↦ ((N : ℝ) ^ 2)⁻¹ * ∑ t ∈ Finset.Icc 1 T, ∑ i : Fin N,
      ∑ j : Fin N, ‖singleAdamError s Q_g (g i · ω) t‖ * ‖adamPosStep s (g j · ω) t‖) μ :=
    (integrable_finsetSum (Finset.Icc 1 T) fun t ht ↦
      integrable_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ hint_cross t ht i j).const_mul _
  simpa only [norm_adamPosStep] using expected_multi_err_cross_le hQg hδg1 hN
    (fun i t ω ↦ singleAdamError s Q_g (g i · ω) t) (fun i t ω ↦ adamPosStep s (g i · ω) t)
    (fun _ _ ↦ singleAdamError_one _ _ _)
    (fun i _ ht ω ↦ singleAdamError_succ_of_ge_one s Q_g (g i · ω) ht) T hintL hintR

end Papers.arxiv_2004_14180
