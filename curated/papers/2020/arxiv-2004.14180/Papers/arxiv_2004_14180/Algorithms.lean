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

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Process.Filtration
public import Papers.arxiv_2004_14180.ErrorFeedback

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Quantized Adam Algorithms, Uniform Stopping Law, and Filtration Adaptedness

Formalizes the iterate recursions of Algorithm 1 (single-machine Quantized Generic Adam) and
Algorithms 2–3 (parameter-server and multi-worker Quantized Adam with Error Feedback) for
"Quantized Adam with Error Feedback" (`arXiv:2004.14180v2`, `sample-acmsmall.tex`), together with
the canonical `TauCeti.HasLipschitzGrad` + `gradient` smoothness bridge, the uniform stopping
distribution `τ ~ Unif{1, ..., T}` (`uniformIccMeasure`), filtration adaptedness, and essential
boundedness under bounded noisy gradients.

## Main declarations

- `Papers.arxiv_2004_14180.hasLipschitzGrad_gradient_iff`, `smooth_add_le`, `norm_gradient_le`,
  `abs_apply_le_of_hasLipschitzGrad`: canonical `TauCeti.HasLipschitzGrad L f (gradient f)` bridges.
- `Papers.arxiv_2004_14180.uniformIccMeasure`: uniform probability measure on `{1, ..., T}`,
  with `isProbabilityMeasure_uniformIccMeasure` and `integral_prod_uniformIccMeasure`.
- `Papers.arxiv_2004_14180.adamFirstMom`, `adamSecondMom`, `adamPosStep`, `adamDelta`:
  Adam moment and step sequences.
- `Papers.arxiv_2004_14180.singleAdamError`, `singleAdamIterate`, `singleAdamVirtualIterate`:
  Algorithm 1 iterates and virtual error-compensated sequence `x̃_t = x_t - e_t`.
- `Papers.arxiv_2004_14180.multiWorkerSent`, `multiServerGathered`, `multiServerIterate`,
  `multiBroadcastWeight`, `multiAvgDelta`, `multiVirtualIterate`, `multiServerAscentIterate`:
  Algorithms 2–3 parameter-server and worker sequences.

## Source correspondence

- `sample-acmsmall.tex` (arXiv:2004.14180v2) Assumption 1 (`L274-276`), Algorithm 1 (`L309-324`),
  Algorithm 2 (`L440-452`), Algorithm 3 (`L459-475`), and Notations 1–3 (`L533-541`, `L963-966`,
  `L1100-1113`).

## Formalization notes

- Algorithm 2 Line 4 (`sample-acmsmall.tex:448`) prints `x_{t+1} = x_t + δ̂_t` (gradient ascent),
  whereas Algorithm 1 Line 5 (`L320`) and Notation 3 (`L1110`) use the descent step
  `x_{t+1} = x_t - δ̂_t`. `multiServerIterate` formalizes the descent update `x_{t+1} = x_t - δ̂_t`;
  the printed `x_t + δ̂_t` recursion is also recorded as `multiServerAscentIterate` for the
  counterexample in `Witnesses.lean`.
-/

public section

noncomputable section

open MeasureTheory InnerProductSpace
open scoped ENNReal

namespace Papers.arxiv_2004_14180

/-! ### Canonical `HasLipschitzGrad` and `gradient` Bridge (`Assumption 1`) -/

private theorem toDual_eq_innerSL {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (v : E) : InnerProductSpace.toDual ℝ E v = innerSL ℝ v := by
  ext y
  rfl

/-- Equivalence between `TauCeti.HasLipschitzGrad L f (gradient f)` and global differentiability
with `L`-Lipschitz `gradient f` (`Assumption 1`). -/
theorem hasLipschitzGrad_gradient_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {L : ℝ} {f : E → ℝ} :
    TauCeti.HasLipschitzGrad L f (gradient f) ↔
      0 ≤ L ∧ Differentiable ℝ f ∧ ∀ x y : E, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖ := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine and_congr_right fun _ ↦ ⟨fun ⟨hfd, hlip⟩ ↦ ⟨fun x ↦ ?_, hlip⟩,
    fun ⟨hd, hlip⟩ ↦ ⟨fun x ↦ ?_, hlip⟩⟩
  · exact (hfd x).differentiableAt
  · have hg := (hd x).hasGradientAt
    rwa [hasGradientAt_iff_hasFDerivAt, toDual_eq_innerSL] at hg

/-- Smoothness upper bound in additive step form:
`f (x + v) ≤ f x + ⟪gradient f x, v⟫_ℝ + L / 2 * ‖v‖ ^ 2`. -/
theorem smooth_add_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {L : ℝ} {f : E → ℝ} (hf : TauCeti.HasLipschitzGrad L f (gradient f)) (x v : E) :
    f (x + v) ≤ f x + ⟪gradient f x, v⟫_ℝ + L / 2 * ‖v‖ ^ 2 := by
  simpa [add_sub_cancel_left] using hf.apply_le_add_inner_add_div_norm_sq x (x + v)

/-- Linear growth bound `‖gradient f x‖ ≤ ‖gradient f 0‖ + L * ‖x‖` for an `L`-smooth function. -/
theorem norm_gradient_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {L : ℝ} {f : E → ℝ} (hf : TauCeti.HasLipschitzGrad L f (gradient f))
    (x : E) : ‖gradient f x‖ ≤ ‖gradient f 0‖ + L * ‖x‖ := by
  have htri : ‖gradient f x‖ ≤ ‖gradient f 0‖ + ‖gradient f x - gradient f 0‖ := by
    calc ‖gradient f x‖ = ‖gradient f 0 + (gradient f x - gradient f 0)‖ := by abel_nf
      _ ≤ ‖gradient f 0‖ + ‖gradient f x - gradient f 0‖ := norm_add_le _ _
  have hlip := hf.lipschitz x 0
  simp only [sub_zero] at hlip
  linarith

/-- Quadratic growth bound `|f x| ≤ |f 0| + ‖gradient f 0‖ * ‖x‖ + L / 2 * ‖x‖ ^ 2`. -/
theorem abs_apply_le_of_hasLipschitzGrad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {L : ℝ} {f : E → ℝ} (hf : TauCeti.HasLipschitzGrad L f (gradient f))
    (x : E) : |f x| ≤ |f 0| + ‖gradient f 0‖ * ‖x‖ + L / 2 * ‖x‖ ^ 2 := by
  have h1 := hf.abs_sub_sub_inner_le 0 x
  simp only [sub_zero] at h1
  have h2 : |f x| ≤ |f 0| + |⟪gradient f 0, x⟫_ℝ| + |f x - f 0 - ⟪gradient f 0, x⟫_ℝ| := by
    have heq : f x = f 0 + ⟪gradient f 0, x⟫_ℝ + (f x - f 0 - ⟪gradient f 0, x⟫_ℝ) := by ring
    conv_lhs => rw [heq]
    exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  have hcs : |⟪gradient f 0, x⟫_ℝ| ≤ ‖gradient f 0‖ * ‖x‖ := abs_real_inner_le_norm _ _
  linarith

/-! ### Uniform Stopping Law `τ ~ Unif{1, ..., T}` -/

private theorem finset_sum_measure_apply {X : Type*} [MeasurableSpace X] (S : Finset ℕ)
    (ν : ℕ → Measure X) (u : Set X) : (∑ t ∈ S, ν t) u = ∑ t ∈ S, ν t u := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | @insert a S ha ih => simp [Finset.sum_insert ha, ih]

private theorem integrable_finset_sum_meas {X : Type*} [MeasurableSpace X] (S : Finset ℕ)
    (ν : ℕ → Measure X) {F : X → ℝ} (hF : ∀ t ∈ S, Integrable F (ν t)) :
    Integrable F (∑ t ∈ S, ν t) := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a S)).add_measure
      (ih fun t ht ↦ hF t (Finset.mem_insert_of_mem ht))

private theorem integral_finset_sum_meas {X : Type*} [MeasurableSpace X] (S : Finset ℕ)
    (ν : ℕ → Measure X) {F : X → ℝ} (hF : ∀ t ∈ S, Integrable F (ν t)) :
    ∫ x, F x ∂(∑ t ∈ S, ν t) = ∑ t ∈ S, ∫ x, F x ∂(ν t) := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha_int := hF a (Finset.mem_insert_self a S)
    have hs_int := integrable_finset_sum_meas S ν fun t ht ↦ hF t (Finset.mem_insert_of_mem ht)
    rw [integral_add_measure ha_int hs_int, ih fun t ht ↦ hF t (Finset.mem_insert_of_mem ht)]

/-- Uniform discrete measure on `Finset.Icc 1 T`, modeling `τ ~ Unif{1, ..., T}` in Theorems
3.1–3.3. -/
def uniformIccMeasure (T : ℕ) : Measure ℕ :=
  (T : ℝ≥0∞)⁻¹ • ∑ t ∈ Finset.Icc 1 T, Measure.dirac t

theorem uniformIccMeasure_def (T : ℕ) :
    uniformIccMeasure T = (T : ℝ≥0∞)⁻¹ • ∑ t ∈ Finset.Icc 1 T, Measure.dirac t := by rfl

/-- When `1 ≤ T`, `uniformIccMeasure T` is a probability measure on `ℕ`. -/
theorem isProbabilityMeasure_uniformIccMeasure {T : ℕ} (hT : 1 ≤ T) :
    IsProbabilityMeasure (uniformIccMeasure T) := by
  refine ⟨?_⟩
  rw [uniformIccMeasure_def, FunLike.coe_smul, Pi.smul_apply, finset_sum_measure_apply]
  have hdir : ∀ t ∈ Finset.Icc 1 T, (Measure.dirac t) Set.univ = 1 := fun _ _ ↦ by simp
  rw [Finset.sum_congr rfl hdir, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_one,
    smul_eq_mul]
  have h0 : (T : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact ENNReal.inv_mul_cancel h0 (ENNReal.natCast_ne_top T)

private theorem prod_uniformIccMeasure_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {T : ℕ} (hT : 1 ≤ T) :
    μ.prod (uniformIccMeasure T) =
      (T : ℝ≥0∞)⁻¹ • ∑ t ∈ Finset.Icc 1 T, Measure.map (fun ω ↦ (ω, t)) μ := by
  have : IsProbabilityMeasure (uniformIccMeasure T) := isProbabilityMeasure_uniformIccMeasure hT
  refine Measure.prod_eq fun s u hs hu ↦ ?_
  rw [uniformIccMeasure_def, FunLike.coe_smul, Pi.smul_apply, finset_sum_measure_apply,
    FunLike.coe_smul, Pi.smul_apply, finset_sum_measure_apply]
  simp only [smul_eq_mul]
  rw [mul_left_comm (μ s), Finset.mul_sum (Finset.Icc 1 T) _ (μ s)]
  refine congrArg ((T : ℝ≥0∞)⁻¹ * ·) (Finset.sum_congr rfl fun t _ ↦ ?_)
  have hm : Measurable (fun ω : Ω ↦ (ω, t)) := measurable_id.prodMk measurable_const
  rw [Measure.map_apply hm (hs.prod hu), Measure.dirac_apply' _ hu]
  by_cases htu : t ∈ u
  · have hpre : (fun ω : Ω ↦ (ω, t)) ⁻¹' (s ×ˢ u) = s := by ext ω; simp [htu]
    simp [htu, hpre]
  · have hpre : (fun ω : Ω ↦ (ω, t)) ⁻¹' (s ×ˢ u) = ∅ := by ext ω; simp [htu]
    simp [htu, hpre]

private theorem integrable_map_slice {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F : Ω × ℕ → ℝ} {t : ℕ} (ht : Integrable (fun ω ↦ F (ω, t)) μ) :
    Integrable F (Measure.map (fun ω ↦ (ω, t)) μ) := by
  have hm : Measurable (fun ω : Ω ↦ (ω, t)) := measurable_id.prodMk measurable_const
  have hmap : Measure.map Prod.fst (Measure.map (fun ω ↦ (ω, t)) μ) = μ := by
    rw [Measure.map_map measurable_fst hm]
    exact Measure.map_id
  have hae : AEStronglyMeasurable F (Measure.map (fun ω ↦ (ω, t)) μ) := by
    let G : Ω × ℕ → ℝ := (fun ω ↦ F (ω, t)) ∘ Prod.fst
    have hG : AEStronglyMeasurable G (Measure.map (fun ω ↦ (ω, t)) μ) :=
      (hmap.symm ▸ ht.aestronglyMeasurable).comp_measurable measurable_fst
    refine hG.congr ?_
    have hcompl : (Measure.map (fun ω ↦ (ω, t)) μ) {p : Ω × ℕ | p.2 ≠ t} = 0 := by
      have hms : MeasurableSet {p : Ω × ℕ | p.2 ≠ t} :=
        (measurableSet_singleton t).compl.preimage measurable_snd
      rw [Measure.map_apply hm hms]
      have hpre : (fun ω : Ω ↦ (ω, t)) ⁻¹' {p : Ω × ℕ | p.2 ≠ t} = ∅ := by ext ω; simp
      simp [hpre]
    filter_upwards [compl_mem_ae_iff.mpr hcompl] with ⟨ω, n⟩ hp
    have hp' : n = t := by simpa using hp
    subst hp'
    rfl
  exact (integrable_map_measure hae hm.aemeasurable).mpr ht

/-- Integrability on `Ω × ℕ` against `μ.prod (uniformIccMeasure T)` from slice integrability on
`t ∈ Finset.Icc 1 T`. -/
theorem integrable_prod_uniformIccMeasure {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {T : ℕ} (hT : 1 ≤ T) {F : Ω × ℕ → ℝ}
    (hF : ∀ t ∈ Finset.Icc 1 T, Integrable (fun ω ↦ F (ω, t)) μ) :
    Integrable F (μ.prod (uniformIccMeasure T)) := by
  rw [prod_uniformIccMeasure_eq μ hT]
  have hinv_ne_top : ((T : ℝ≥0∞)⁻¹) ≠ ∞ := by
    rw [ENNReal.inv_ne_top]
    exact Nat.cast_ne_zero.mpr (by omega)
  exact (integrable_finset_sum_meas (Finset.Icc 1 T) _ fun t ht ↦
    integrable_map_slice (hF t ht)).smul_measure hinv_ne_top

/-- Expectation identity for `τ ~ Unif{1, ..., T}`:
`∫ p, F p ∂(μ.prod (uniformIccMeasure T)) = (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, ∫ ω, F (ω, t) ∂μ`. -/
theorem integral_prod_uniformIccMeasure {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {T : ℕ} (hT : 1 ≤ T) {F : Ω × ℕ → ℝ}
    (hF : ∀ t ∈ Finset.Icc 1 T, Integrable (fun ω ↦ F (ω, t)) μ) :
    ∫ p, F p ∂(μ.prod (uniformIccMeasure T)) =
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, ∫ ω, F (ω, t) ∂μ := by
  rw [prod_uniformIccMeasure_eq μ hT, integral_smul_measure]
  have hint_map : ∀ t ∈ Finset.Icc 1 T, Integrable F (Measure.map (fun ω ↦ (ω, t)) μ) :=
    fun t ht ↦ integrable_map_slice (hF t ht)
  rw [integral_finset_sum_meas (Finset.Icc 1 T) _ hint_map]
  have htoReal : ((T : ℝ≥0∞)⁻¹).toReal = (T : ℝ)⁻¹ := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_natCast]
  rw [htoReal, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have hm : AEMeasurable (fun ω : Ω ↦ (ω, t)) μ :=
    (measurable_id.prodMk measurable_const).aemeasurable
  exact integral_map hm (hint_map t ht).aestronglyMeasurable

/-! ### Adam Moment and Step Recursions (`Algorithms 1–3`, `Notations 1–3`) -/

/-- First-moment sequence `m_t` (`m_0 = 0`, `m_t = β_t m_{t-1} + (1 - β_t) g_t`). -/
def adamFirstMom {d : ℕ} {cfg : AdamSchedule} (s : StepSchedule cfg)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => 0
  | t + 1 => s.betaSeq (t + 1) • adamFirstMom s g t + (1 - s.betaSeq (t + 1)) • g (t + 1)

@[simp]
theorem adamFirstMom_zero {d : ℕ} {cfg : AdamSchedule} (s : StepSchedule cfg)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) : adamFirstMom s g 0 = 0 := by rfl

@[simp]
theorem adamFirstMom_succ {d : ℕ} {cfg : AdamSchedule} (s : StepSchedule cfg)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    adamFirstMom s g (t + 1) =
      s.betaSeq (t + 1) • adamFirstMom s g t + (1 - s.betaSeq (t + 1)) • g (t + 1) := by rfl

theorem adamFirstMom_of_ge_one {d : ℕ} {cfg : AdamSchedule} (s : StepSchedule cfg)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) {t : ℕ} (ht : 1 ≤ t) :
    adamFirstMom s g t = s.betaSeq t • adamFirstMom s g (t - 1) + (1 - s.betaSeq t) • g t := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rfl

/-- Second-moment sequence `v_t` (`v_0 = 0`, `v_t k = θ_t v_{t-1} k + (1 - θ_t) (g_t k)^2`). -/
def adamSecondMom {d : ℕ} {cfg : AdamSchedule} (s : StepSchedule cfg)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) : ℕ → Fin d → ℝ
  | 0 => fun _ ↦ 0
  | t + 1 => fun k ↦
      s.thetaSeq (t + 1) * adamSecondMom s g t k + (1 - s.thetaSeq (t + 1)) * (g (t + 1) k) ^ 2

@[simp]
theorem adamSecondMom_zero {d : ℕ} {cfg : AdamSchedule} (s : StepSchedule cfg)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (k : Fin d) : adamSecondMom s g 0 k = 0 := by rfl

@[simp]
theorem adamSecondMom_succ {d : ℕ} {cfg : AdamSchedule} (s : StepSchedule cfg)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) (k : Fin d) :
    adamSecondMom s g (t + 1) k =
      s.thetaSeq (t + 1) * adamSecondMom s g t k +
        (1 - s.thetaSeq (t + 1)) * (g (t + 1) k) ^ 2 := by rfl

theorem adamSecondMom_of_ge_one {d : ℕ} {cfg : AdamSchedule} (s : StepSchedule cfg)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) {t : ℕ} (ht : 1 ≤ t) (k : Fin d) :
    adamSecondMom s g t k =
      s.thetaSeq t * adamSecondMom s g (t - 1) k + (1 - s.thetaSeq t) * (g t k) ^ 2 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rfl

/-- Unsigned Adam step `α_t m_t / √(v_t + ε)` (`0` at `t = 0`), fed into `Q_g(· + e_t)` in
Algorithms 1 and 3. -/
def adamPosStep {d : ℕ} {cfg : AdamSchedule} (s : StepSchedule cfg)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => 0
  | t + 1 => WithLp.toLp 2 fun k ↦
      s.alphaSeq (t + 1) * adamFirstMom s g (t + 1) k /
        Real.sqrt (adamSecondMom s g (t + 1) k + cfg.ε)

@[simp]
theorem adamPosStep_zero {d : ℕ} {cfg : AdamSchedule} (s : StepSchedule cfg)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) : adamPosStep s g 0 = 0 := by rfl

theorem adamPosStep_apply_of_ge_one {d : ℕ} {cfg : AdamSchedule} (s : StepSchedule cfg)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) {t : ℕ} (ht : 1 ≤ t) (k : Fin d) :
    adamPosStep s g t k =
      s.alphaSeq t * adamFirstMom s g t k / Real.sqrt (adamSecondMom s g t k + cfg.ε) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rfl

/-- Signed Adam increment `Δ_t = -α_t m_t / √(v_t + ε)` (`0` at `t = 0`) matching Notations 1–3
(`sample-acmsmall.tex:537, 965, 1106`). -/
def adamDelta {d : ℕ} {cfg : AdamSchedule} (s : StepSchedule cfg)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  -adamPosStep s g t

theorem adamDelta_def {d : ℕ} {cfg : AdamSchedule} (s : StepSchedule cfg)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    adamDelta s g t = -adamPosStep s g t := by rfl

@[simp]
theorem adamDelta_zero {d : ℕ} {cfg : AdamSchedule} (s : StepSchedule cfg)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) : adamDelta s g 0 = 0 := by
  simp [adamDelta]

theorem adamDelta_apply_of_ge_one {d : ℕ} {cfg : AdamSchedule} (s : StepSchedule cfg)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) {t : ℕ} (ht : 1 ≤ t) (k : Fin d) :
    adamDelta s g t k =
      -(s.alphaSeq t * adamFirstMom s g t k / Real.sqrt (adamSecondMom s g t k + cfg.ε)) := by
  simp [adamDelta, adamPosStep_apply_of_ge_one s g ht k]

@[simp]
theorem norm_adamPosStep {d : ℕ} {cfg : AdamSchedule} (s : StepSchedule cfg)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    ‖adamPosStep s g t‖ = ‖adamDelta s g t‖ := by
  simp [adamDelta]

/-! ### Single-Machine Quantized Generic Adam (Algorithm 1) -/

/-- Error-feedback sequence `e_t` in Algorithm 1 (`e_1 = 0`,
`e_{t+1} = α_t m_t / √(v_t + ε) + e_t - Q_g(α_t m_t / √(v_t + ε) + e_t)` for `t ≥ 1`). -/
def singleAdamError {d : ℕ} {cfg : AdamSchedule} (s : StepSchedule cfg)
    (Q_g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → EuclideanSpace ℝ (Fin d)) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => 0
  | 1 => 0
  | t + 2 =>
      adamPosStep s g (t + 1) + singleAdamError s Q_g g (t + 1) -
        Q_g (adamPosStep s g (t + 1) + singleAdamError s Q_g g (t + 1))

@[simp]
theorem singleAdamError_zero {d : ℕ} {cfg : AdamSchedule} (s : StepSchedule cfg)
    (Q_g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → EuclideanSpace ℝ (Fin d)) : singleAdamError s Q_g g 0 = 0 := by rfl

@[simp]
theorem singleAdamError_one {d : ℕ} {cfg : AdamSchedule} (s : StepSchedule cfg)
    (Q_g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → EuclideanSpace ℝ (Fin d)) : singleAdamError s Q_g g 1 = 0 := by rfl

theorem singleAdamError_succ_of_ge_one {d : ℕ} {cfg : AdamSchedule} (s : StepSchedule cfg)
    (Q_g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → EuclideanSpace ℝ (Fin d)) {t : ℕ} (ht : 1 ≤ t) :
    singleAdamError s Q_g g (t + 1) =
      adamPosStep s g t + singleAdamError s Q_g g t -
        Q_g (adamPosStep s g t + singleAdamError s Q_g g t) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rfl

@[simp]
theorem singleAdamError_id {d : ℕ} {cfg : AdamSchedule} (s : StepSchedule cfg)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    singleAdamError s id g t = 0 := by
  induction t with
  | zero => rfl
  | succ t _ =>
    cases t with
    | zero => rfl
    | succ n =>
      rw [singleAdamError_succ_of_ge_one s id g (by omega)]
      simp

/-- Iterate sequence `x_t` in Algorithm 1 (`x_1 = xInit`,
`x_{t+1} = x_t - Q_g(α_t m_t / √(v_t + ε) + e_t)` for `t ≥ 1`). -/
def singleAdamIterate {d : ℕ} {cfg : AdamSchedule} (s : StepSchedule cfg)
    (Q_g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (xInit : EuclideanSpace ℝ (Fin d)) (g : ℕ → EuclideanSpace ℝ (Fin d)) :
    ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => xInit
  | 1 => xInit
  | t + 2 =>
      singleAdamIterate s Q_g xInit g (t + 1) -
        Q_g (adamPosStep s g (t + 1) + singleAdamError s Q_g g (t + 1))

@[simp]
theorem singleAdamIterate_zero {d : ℕ} {cfg : AdamSchedule} (s : StepSchedule cfg)
    (Q_g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (xInit : EuclideanSpace ℝ (Fin d)) (g : ℕ → EuclideanSpace ℝ (Fin d)) :
    singleAdamIterate s Q_g xInit g 0 = xInit := by rfl

@[simp]
theorem singleAdamIterate_one {d : ℕ} {cfg : AdamSchedule} (s : StepSchedule cfg)
    (Q_g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (xInit : EuclideanSpace ℝ (Fin d)) (g : ℕ → EuclideanSpace ℝ (Fin d)) :
    singleAdamIterate s Q_g xInit g 1 = xInit := by rfl

theorem singleAdamIterate_succ_of_ge_one {d : ℕ} {cfg : AdamSchedule} (s : StepSchedule cfg)
    (Q_g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (xInit : EuclideanSpace ℝ (Fin d)) (g : ℕ → EuclideanSpace ℝ (Fin d)) {t : ℕ} (ht : 1 ≤ t) :
    singleAdamIterate s Q_g xInit g (t + 1) =
      singleAdamIterate s Q_g xInit g t -
        Q_g (adamPosStep s g t + singleAdamError s Q_g g t) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rfl

theorem singleAdamIterate_id_succ_of_ge_one {d : ℕ} {cfg : AdamSchedule} (s : StepSchedule cfg)
    (xInit : EuclideanSpace ℝ (Fin d)) (g : ℕ → EuclideanSpace ℝ (Fin d)) {t : ℕ} (ht : 1 ≤ t) :
    singleAdamIterate s id xInit g (t + 1) =
      singleAdamIterate s id xInit g t + adamDelta s g t := by
  rw [singleAdamIterate_succ_of_ge_one s id xInit g ht, singleAdamError_id, add_zero, id_eq,
    adamDelta_def, sub_eq_add_neg]

/-- Error-compensated virtual sequence `x̃_t = x_t - e_t`
(Notation 1, `sample-acmsmall.tex:539`). -/
def singleAdamVirtualIterate {d : ℕ} {cfg : AdamSchedule} (s : StepSchedule cfg)
    (Q_g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (xInit : EuclideanSpace ℝ (Fin d)) (g : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    EuclideanSpace ℝ (Fin d) :=
  singleAdamIterate s Q_g xInit g t - singleAdamError s Q_g g t

theorem singleAdamVirtualIterate_def {d : ℕ} {cfg : AdamSchedule} (s : StepSchedule cfg)
    (Q_g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (xInit : EuclideanSpace ℝ (Fin d)) (g : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    singleAdamVirtualIterate s Q_g xInit g t =
      singleAdamIterate s Q_g xInit g t - singleAdamError s Q_g g t := by rfl

@[simp]
theorem singleAdamVirtualIterate_one {d : ℕ} {cfg : AdamSchedule} (s : StepSchedule cfg)
    (Q_g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (xInit : EuclideanSpace ℝ (Fin d)) (g : ℕ → EuclideanSpace ℝ (Fin d)) :
    singleAdamVirtualIterate s Q_g xInit g 1 = xInit := by
  simp [singleAdamVirtualIterate]

theorem singleAdamVirtualIterate_succ_of_ge_one {d : ℕ} {cfg : AdamSchedule} (s : StepSchedule cfg)
    (Q_g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (xInit : EuclideanSpace ℝ (Fin d)) (g : ℕ → EuclideanSpace ℝ (Fin d)) {t : ℕ} (ht : 1 ≤ t) :
    singleAdamVirtualIterate s Q_g xInit g (t + 1) =
      singleAdamVirtualIterate s Q_g xInit g t + adamDelta s g t := by
  rw [singleAdamVirtualIterate_def, singleAdamVirtualIterate_def,
    singleAdamIterate_succ_of_ge_one s Q_g xInit g ht,
    singleAdamError_succ_of_ge_one s Q_g g ht, adamDelta_def]
  abel

/-! ### Multi-Worker Parameter-Server Quantized Adam (Algorithms 2–3) -/

/-- Quantized message `δ_t^{(i)} = Q_g(α_t m_t^{(i)} / √(v_t^{(i)} + ε) + e_t^{(i)})` sent by
worker `i` in Algorithm 3 Line 6 (`sample-acmsmall.tex:471`). -/
def multiWorkerSent {d N : ℕ} {cfg : AdamSchedule} (s : StepSchedule cfg)
    (Q_g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : Fin N → ℕ → EuclideanSpace ℝ (Fin d)) (i : Fin N) (t : ℕ) :
    EuclideanSpace ℝ (Fin d) :=
  Q_g (adamPosStep s (g i) t + singleAdamError s Q_g (g i) t)

theorem multiWorkerSent_def {d N : ℕ} {cfg : AdamSchedule} (s : StepSchedule cfg)
    (Q_g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : Fin N → ℕ → EuclideanSpace ℝ (Fin d)) (i : Fin N) (t : ℕ) :
    multiWorkerSent s Q_g g i t =
      Q_g (adamPosStep s (g i) t + singleAdamError s Q_g (g i) t) := by rfl

/-- Aggregated server update `δ̂_t = (1 / N) ∑_{i=1}^N δ_t^{(i)}` in Algorithm 2 Line 3
(`sample-acmsmall.tex:447`). -/
def multiServerGathered {d N : ℕ} {cfg : AdamSchedule} (s : StepSchedule cfg)
    (Q_g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : Fin N → ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (N : ℝ)⁻¹ • ∑ i : Fin N, multiWorkerSent s Q_g g i t

theorem multiServerGathered_def {d N : ℕ} {cfg : AdamSchedule} (s : StepSchedule cfg)
    (Q_g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : Fin N → ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    multiServerGathered s Q_g g t = (N : ℝ)⁻¹ • ∑ i : Fin N, multiWorkerSent s Q_g g i t := by rfl

/-- Parameter-server iterate `x_t` with descent update `x_{t+1} = x_t - δ̂_t`
(Notation 3, `sample-acmsmall.tex:1110`). -/
def multiServerIterate {d N : ℕ} {cfg : AdamSchedule} (s : StepSchedule cfg)
    (Q_g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (xInit : EuclideanSpace ℝ (Fin d)) (g : Fin N → ℕ → EuclideanSpace ℝ (Fin d)) :
    ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => xInit
  | 1 => xInit
  | t + 2 => multiServerIterate s Q_g xInit g (t + 1) - multiServerGathered s Q_g g (t + 1)

@[simp]
theorem multiServerIterate_zero {d N : ℕ} {cfg : AdamSchedule} (s : StepSchedule cfg)
    (Q_g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (xInit : EuclideanSpace ℝ (Fin d)) (g : Fin N → ℕ → EuclideanSpace ℝ (Fin d)) :
    multiServerIterate s Q_g xInit g 0 = xInit := by rfl

@[simp]
theorem multiServerIterate_one {d N : ℕ} {cfg : AdamSchedule} (s : StepSchedule cfg)
    (Q_g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (xInit : EuclideanSpace ℝ (Fin d)) (g : Fin N → ℕ → EuclideanSpace ℝ (Fin d)) :
    multiServerIterate s Q_g xInit g 1 = xInit := by rfl

theorem multiServerIterate_succ_of_ge_one {d N : ℕ} {cfg : AdamSchedule} (s : StepSchedule cfg)
    (Q_g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (xInit : EuclideanSpace ℝ (Fin d)) (g : Fin N → ℕ → EuclideanSpace ℝ (Fin d))
    {t : ℕ} (ht : 1 ≤ t) :
    multiServerIterate s Q_g xInit g (t + 1) =
      multiServerIterate s Q_g xInit g t - multiServerGathered s Q_g g t := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rfl

/-- Quantized weight `x̂_t = Q_x(x_t)` broadcast by the server (`x̂_0 = 0`, `Algorithms 2–3`). -/
def multiBroadcastWeight {d N : ℕ} {cfg : AdamSchedule} (s : StepSchedule cfg)
    (Q_x Q_g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (xInit : EuclideanSpace ℝ (Fin d)) (g : Fin N → ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    EuclideanSpace ℝ (Fin d) :=
  if t = 0 then 0 else Q_x (multiServerIterate s Q_g xInit g t)

@[simp]
theorem multiBroadcastWeight_zero {d N : ℕ} {cfg : AdamSchedule} (s : StepSchedule cfg)
    (Q_x Q_g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (xInit : EuclideanSpace ℝ (Fin d)) (g : Fin N → ℕ → EuclideanSpace ℝ (Fin d)) :
    multiBroadcastWeight s Q_x Q_g xInit g 0 = 0 := by rfl

theorem multiBroadcastWeight_of_ge_one {d N : ℕ} {cfg : AdamSchedule} (s : StepSchedule cfg)
    (Q_x Q_g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (xInit : EuclideanSpace ℝ (Fin d)) (g : Fin N → ℕ → EuclideanSpace ℝ (Fin d))
    {t : ℕ} (ht : 1 ≤ t) :
    multiBroadcastWeight s Q_x Q_g xInit g t = Q_x (multiServerIterate s Q_g xInit g t) := by
  have hne : t ≠ 0 := by omega
  simp [multiBroadcastWeight, hne]

/-- Averaged signed Adam step `Δ̂_t = (1 / N) ∑_{i=1}^N Δ_t^{(i)}` (Notation 3,
`sample-acmsmall.tex:1106`). -/
def multiAvgDelta {d N : ℕ} {cfg : AdamSchedule} (s : StepSchedule cfg)
    (g : Fin N → ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (N : ℝ)⁻¹ • ∑ i : Fin N, adamDelta s (g i) t

theorem multiAvgDelta_def {d N : ℕ} {cfg : AdamSchedule} (s : StepSchedule cfg)
    (g : Fin N → ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    multiAvgDelta s g t = (N : ℝ)⁻¹ • ∑ i : Fin N, adamDelta s (g i) t := by rfl

/-- Multi-worker virtual iterate `x̃_t = x_t - (1 / N) ∑_{i=1}^N e_t^{(i)}` (Notation 3,
`sample-acmsmall.tex:1109-1112`). -/
def multiVirtualIterate {d N : ℕ} {cfg : AdamSchedule} (s : StepSchedule cfg)
    (Q_g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (xInit : EuclideanSpace ℝ (Fin d)) (g : Fin N → ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    EuclideanSpace ℝ (Fin d) :=
  multiServerIterate s Q_g xInit g t -
    (N : ℝ)⁻¹ • ∑ i : Fin N, singleAdamError s Q_g (g i) t

theorem multiVirtualIterate_def {d N : ℕ} {cfg : AdamSchedule} (s : StepSchedule cfg)
    (Q_g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (xInit : EuclideanSpace ℝ (Fin d)) (g : Fin N → ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    multiVirtualIterate s Q_g xInit g t =
      multiServerIterate s Q_g xInit g t -
        (N : ℝ)⁻¹ • ∑ i : Fin N, singleAdamError s Q_g (g i) t := by rfl

@[simp]
theorem multiVirtualIterate_one {d N : ℕ} {cfg : AdamSchedule} (s : StepSchedule cfg)
    (Q_g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (xInit : EuclideanSpace ℝ (Fin d)) (g : Fin N → ℕ → EuclideanSpace ℝ (Fin d)) :
    multiVirtualIterate s Q_g xInit g 1 = xInit := by
  simp [multiVirtualIterate]

theorem multiVirtualIterate_succ_of_ge_one {d N : ℕ} {cfg : AdamSchedule} (s : StepSchedule cfg)
    (Q_g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (xInit : EuclideanSpace ℝ (Fin d)) (g : Fin N → ℕ → EuclideanSpace ℝ (Fin d))
    {t : ℕ} (ht : 1 ≤ t) :
    multiVirtualIterate s Q_g xInit g (t + 1) =
      multiVirtualIterate s Q_g xInit g t + multiAvgDelta s g t := by
  rw [multiVirtualIterate_def, multiVirtualIterate_def,
    multiServerIterate_succ_of_ge_one s Q_g xInit g ht, multiServerGathered_def, multiAvgDelta_def]
  have herr : ∑ i : Fin N, singleAdamError s Q_g (g i) (t + 1) =
      ∑ i : Fin N, (adamPosStep s (g i) t + singleAdamError s Q_g (g i) t -
        multiWorkerSent s Q_g g i t) :=
    Finset.sum_congr rfl fun i _ ↦ singleAdamError_succ_of_ge_one s Q_g (g i) ht
  have hdelta : ∑ i : Fin N, adamDelta s (g i) t = -∑ i : Fin N, adamPosStep s (g i) t := by
    rw [← Finset.sum_neg_distrib]
    rfl
  rw [herr, hdelta, Finset.sum_sub_distrib, Finset.sum_add_distrib, smul_sub, smul_add, smul_neg]
  abel

/-- Printed server recursion `x_{t+1} = x_t + δ̂_t` from Algorithm 2 Line 4
(`sample-acmsmall.tex:448`), used solely in `Witnesses.lean` to exhibit the sign-typo
counterexample. -/
def multiServerAscentIterate {d N : ℕ} {cfg : AdamSchedule} (s : StepSchedule cfg)
    (Q_g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (xInit : EuclideanSpace ℝ (Fin d)) (g : Fin N → ℕ → EuclideanSpace ℝ (Fin d)) :
    ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => xInit
  | 1 => xInit
  | t + 2 => multiServerAscentIterate s Q_g xInit g (t + 1) + multiServerGathered s Q_g g (t + 1)

@[simp]
theorem multiServerAscentIterate_one {d N : ℕ} {cfg : AdamSchedule} (s : StepSchedule cfg)
    (Q_g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (xInit : EuclideanSpace ℝ (Fin d)) (g : Fin N → ℕ → EuclideanSpace ℝ (Fin d)) :
    multiServerAscentIterate s Q_g xInit g 1 = xInit := by rfl

theorem multiServerAscentIterate_succ_of_ge_one {d N : ℕ} {cfg : AdamSchedule}
    (s : StepSchedule cfg) (Q_g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (xInit : EuclideanSpace ℝ (Fin d)) (g : Fin N → ℕ → EuclideanSpace ℝ (Fin d))
    {t : ℕ} (ht : 1 ≤ t) :
    multiServerAscentIterate s Q_g xInit g (t + 1) =
      multiServerAscentIterate s Q_g xInit g t + multiServerGathered s Q_g g t := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rfl

/-! ### Pathwise Bounds Instantiated on `adamFirstMom`, `adamSecondMom`, `adamDelta` -/

theorem adamSecondMom_nonneg {d : ℕ} {cfg : AdamSchedule} (s : StepSchedule cfg)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) (k : Fin d) :
    0 ≤ adamSecondMom s g t k :=
  secondMoment_nonneg s (fun n ↦ g n k) (fun n ↦ adamSecondMom s g n k) rfl
    (fun _ hn ↦ adamSecondMom_of_ge_one s g hn k) t

theorem sq_adamFirstMom_le {d : ℕ} {cfg : AdamSchedule} (s : StepSchedule cfg)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) {t : ℕ} (ht : 1 ≤ t) (k : Fin d) :
    (adamFirstMom s g t k) ^ 2 ≤
      adamSecondMom s g t k / (cfg.constC1 * (1 - cfg.gamma) * (1 - s.thetaSeq t)) :=
  sq_firstMoment_le_secondMoment_div s (fun n ↦ g n k) (fun n ↦ adamFirstMom s g n k)
    (fun n ↦ adamSecondMom s g n k) rfl rfl
    (fun _ hn ↦ by simp [adamFirstMom_of_ge_one s g hn])
    (fun _ hn ↦ adamSecondMom_of_ge_one s g hn k) ht

theorem abs_adamDelta_apply {d : ℕ} {cfg : AdamSchedule} (s : StepSchedule cfg)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) {t : ℕ} (ht : 1 ≤ t) (k : Fin d) :
    |adamDelta s g t k| =
      s.alphaSeq t * |adamFirstMom s g t k| / Real.sqrt (adamSecondMom s g t k + cfg.ε) := by
  rw [adamDelta_apply_of_ge_one s g ht k, abs_neg, abs_div, abs_mul,
    abs_of_pos (s.alphaSeq_pos t ht), abs_of_nonneg (Real.sqrt_nonneg _)]

theorem norm_adamFirstMom_le {d : ℕ} {cfg : AdamSchedule} (s : StepSchedule cfg)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) {G : ℝ} (hG : 0 ≤ G) {T : ℕ}
    (hg : ∀ t ∈ Finset.Icc 1 T, ‖g t‖ ≤ G) {t : ℕ} (ht : t ≤ T) :
    ‖adamFirstMom s g t‖ ≤ G :=
  norm_firstMoment_le s g (adamFirstMom s g) hG (adamFirstMom_zero s g)
    (fun _ hn ↦ adamFirstMom_of_ge_one s g hn) hg ht

theorem sum_adamSecondMom_le {d : ℕ} {cfg : AdamSchedule} (s : StepSchedule cfg)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) {G : ℝ} {T : ℕ}
    (hg : ∀ t ∈ Finset.Icc 1 T, ‖g t‖ ≤ G) {t : ℕ} (ht : t ≤ T) :
    ∑ k : Fin d, adamSecondMom s g t k ≤ G ^ 2 :=
  sum_secondMoment_le s g (adamSecondMom s g) (adamSecondMom_zero s g)
    (fun _ hn k ↦ adamSecondMom_of_ge_one s g hn k) hg ht

theorem norm_adamDelta_sq_le {d : ℕ} {cfg : AdamSchedule} (s : StepSchedule cfg)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) {G : ℝ} (hG : 0 ≤ G) {T : ℕ}
    (hg : ∀ t ∈ Finset.Icc 1 T, ‖g t‖ ≤ G) {t : ℕ} (ht : t ∈ Finset.Icc 1 T) :
    ‖adamDelta s g t‖ ^ 2 ≤ G ^ 2 * (s.alphaSeq t) ^ 2 / cfg.ε :=
  norm_delta_sq_le s (adamFirstMom s g) (adamDelta s g) (adamSecondMom s g)
    (fun _ hn ↦ norm_adamFirstMom_le s g hG hg (Finset.mem_Icc.mp hn).2)
    (fun n _ k ↦ adamSecondMom_nonneg s g n k)
    (fun _ hn k ↦ abs_adamDelta_apply s g (Finset.mem_Icc.mp hn).1 k) ht

theorem norm_adamDelta_le {d : ℕ} {cfg : AdamSchedule} (s : StepSchedule cfg)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) {G : ℝ} (hG : 0 ≤ G) {T : ℕ}
    (hg : ∀ t ∈ Finset.Icc 1 T, ‖g t‖ ≤ G) {t : ℕ} (ht : t ∈ Finset.Icc 1 T) :
    ‖adamDelta s g t‖ ≤ G * s.alphaSeq t / Real.sqrt cfg.ε :=
  norm_delta_le s (adamFirstMom s g) (adamDelta s g) (adamSecondMom s g) hG
    (fun _ hn ↦ norm_adamFirstMom_le s g hG hg (Finset.mem_Icc.mp hn).2)
    (fun n _ k ↦ adamSecondMom_nonneg s g n k)
    (fun _ hn k ↦ abs_adamDelta_apply s g (Finset.mem_Icc.mp hn).1 k) ht

private theorem le_one_of_contractive_neZero {d : ℕ} [NeZero d]
    {Q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {δ : ℝ}
    (hQ : IsContractiveQuantizer Q δ) : δ ≤ 1 := by
  let i0 : Fin d := ⟨0, NeZero.pos d⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    ⟨0, WithLp.toLp 2 (fun _ ↦ 1), fun h ↦ by
      have hi := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i0) h; simp at hi⟩
  exact hQ.le_one

/-- **Lemma 4.5** (`sample-acmsmall.tex:634-658`): concrete Algorithm 1 error-feedback cross-sum
bound on `singleAdamError` and `adamDelta` without an extra `δg ≤ 1` or recursion callback. -/
theorem sum_singleAdamError_mul_norm_adamDelta_le {d : ℕ} [NeZero d] {cfg : AdamSchedule}
    (s : StepSchedule cfg) {Q_g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {δg : ℝ}
    (hQg : IsContractiveQuantizer Q_g δg) (g : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, ‖singleAdamError s Q_g g t‖ * ‖adamDelta s g t‖ ≤
      ((1 - δg) / δg) * ∑ t ∈ Finset.Icc 1 T, ‖adamDelta s g t‖ ^ 2 := by
  simpa only [norm_adamPosStep] using sum_norm_err_mul_norm_delta_le hQg
    (le_one_of_contractive_neZero hQg) (singleAdamError s Q_g g) (adamPosStep s g)
    (singleAdamError_one s Q_g g) (fun _ ht ↦ singleAdamError_succ_of_ge_one s Q_g g ht) T

/-- **Lemma 4.4** (`sample-acmsmall.tex:620-632`): concrete cumulative squared step bound on
`adamDelta` for the decaying step-size schedule `α_t = α / √t`. -/
theorem sum_norm_adamDelta_sq_le {d : ℕ} {cfg : AdamSchedule} (β_seq : ℕ → ℝ)
    (hβ0 : ∀ t ≥ 1, 0 ≤ β_seq t) (hβ1 : ∀ t ≥ 1, β_seq t ≤ cfg.β)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) {G : ℝ} (hG : 0 ≤ G) (T : ℕ)
    (hg : ∀ t ∈ Finset.Icc 1 T, ‖g t‖ ≤ G) :
    ∑ t ∈ Finset.Icc 1 T, ‖adamDelta (cfg.decaySchedule β_seq hβ0 hβ1) g t‖ ^ 2 ≤
      (G ^ 2 / cfg.ε) * ∑ t ∈ Finset.Icc 1 T, cfg.α ^ 2 / (t : ℝ) := by
  let s := cfg.decaySchedule β_seq hβ0 hβ1
  exact sum_norm_delta_sq_le (adamFirstMom s g) (adamDelta s g) (adamSecondMom s g) T
    (fun _ ht ↦ norm_adamFirstMom_le s g hG hg (Finset.mem_Icc.mp ht).2)
    (fun n _ k ↦ adamSecondMom_nonneg s g n k)
    (fun _ ht k ↦ abs_adamDelta_apply s g (Finset.mem_Icc.mp ht).1 k)

/-- **Lemma 4.7** (`sample-acmsmall.tex:969-983`): concrete cumulative step norm bound on
`adamDelta` for the decaying step-size schedule `α_t = α / √t`. -/
theorem sum_norm_adamDelta_le {d : ℕ} {cfg : AdamSchedule} (β_seq : ℕ → ℝ)
    (hβ0 : ∀ t ≥ 1, 0 ≤ β_seq t) (hβ1 : ∀ t ≥ 1, β_seq t ≤ cfg.β)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) {G : ℝ} (hG : 0 ≤ G) (T : ℕ)
    (hg : ∀ t ∈ Finset.Icc 1 T, ‖g t‖ ≤ G) :
    ∑ t ∈ Finset.Icc 1 T, ‖adamDelta (cfg.decaySchedule β_seq hβ0 hβ1) g t‖ ≤
      2 * G * cfg.α * Real.sqrt T / Real.sqrt cfg.ε := by
  let s := cfg.decaySchedule β_seq hβ0 hβ1
  exact sum_norm_delta_le (adamFirstMom s g) (adamDelta s g) (adamSecondMom s g) hG T
    (fun _ ht ↦ norm_adamFirstMom_le s g hG hg (Finset.mem_Icc.mp ht).2)
    (fun n _ k ↦ adamSecondMom_nonneg s g n k)
    (fun _ ht k ↦ abs_adamDelta_apply s g (Finset.mem_Icc.mp ht).1 k)

/-- Constant-stepsize version of Lemma 4.7 (used in Corollary 3.2.1, `sample-acmsmall.tex:1081`)
directly on `adamDelta (cfg.constSchedule ...)`. -/
theorem sum_norm_adamDelta_const_le {d : ℕ} {cfg : AdamSchedule} {T : ℕ} (hT1 : 1 ≤ T)
    (hTθ : cfg.θ' ≤ 1 - cfg.θ / T) (β_seq : ℕ → ℝ)
    (hβ0 : ∀ t ≥ 1, 0 ≤ β_seq t) (hβ1 : ∀ t ≥ 1, β_seq t ≤ cfg.β)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) {G : ℝ} (hG : 0 ≤ G)
    (hg : ∀ t ∈ Finset.Icc 1 T, ‖g t‖ ≤ G) :
    ∑ t ∈ Finset.Icc 1 T, ‖adamDelta (cfg.constSchedule T hT1 hTθ β_seq hβ0 hβ1) g t‖ ≤
      G * cfg.α * Real.sqrt T / Real.sqrt cfg.ε := by
  let s := cfg.constSchedule T hT1 hTθ β_seq hβ0 hβ1
  exact sum_norm_delta_const_le T hT1 (adamFirstMom s g) (adamDelta s g) (adamSecondMom s g) hG
    (fun _ ht ↦ norm_adamFirstMom_le s g hG hg (Finset.mem_Icc.mp ht).2)
    (fun n _ k ↦ adamSecondMom_nonneg s g n k)
    (fun _ ht k ↦ abs_adamDelta_apply s g (Finset.mem_Icc.mp ht).1 k)

/-- **Lemma 4.9** (`sample-acmsmall.tex:1115-1127`): concrete cumulative squared average-step
bound on `multiAvgDelta` under `‖g_t^{(i)}‖ ≤ G`. -/
theorem sum_norm_multiAvgDelta_sq_le {d N : ℕ} (hN : 0 < N) {cfg : AdamSchedule}
    (β_seq : ℕ → ℝ) (hβ0 : ∀ t ≥ 1, 0 ≤ β_seq t) (hβ1 : ∀ t ≥ 1, β_seq t ≤ cfg.β)
    (g : Fin N → ℕ → EuclideanSpace ℝ (Fin d)) {G : ℝ} (hG : 0 ≤ G) (T : ℕ)
    (hg : ∀ i, ∀ t ∈ Finset.Icc 1 T, ‖g i t‖ ≤ G) :
    ∑ t ∈ Finset.Icc 1 T, ‖multiAvgDelta (cfg.decaySchedule β_seq hβ0 hβ1) g t‖ ^ 2 ≤
      (G ^ 2 / cfg.ε) * ∑ t ∈ Finset.Icc 1 T, cfg.α ^ 2 / (t : ℝ) := by
  let s := cfg.decaySchedule β_seq hβ0 hβ1
  exact sum_norm_multiDeltaHat_sq_le hN (fun i ↦ adamFirstMom s (g i)) (fun i ↦ adamDelta s (g i))
    (fun i ↦ adamSecondMom s (g i)) T
    (fun i _ ht ↦ norm_adamFirstMom_le s (g i) hG (hg i) (Finset.mem_Icc.mp ht).2)
    (fun i n _ k ↦ adamSecondMom_nonneg s (g i) n k)
    (fun i _ ht k ↦ abs_adamDelta_apply s (g i) (Finset.mem_Icc.mp ht).1 k)

/-! ### Filtration Adaptedness and Boundedness of Iterates -/

private theorem sm_congr {Ω E : Type*} {m : MeasurableSpace Ω} [TopologicalSpace E]
    {f g : Ω → E} (hf : StronglyMeasurable[m] f) (heq : ∀ ω, f ω = g ω) :
    StronglyMeasurable[m] g :=
  funext heq ▸ hf

theorem stronglyMeasurable_adamFirstMom {Ω : Type*} {m0 : MeasurableSpace Ω}
    (ℱ : Filtration ℕ m0) {d : ℕ} {cfg : AdamSchedule} (s : StepSchedule cfg)
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) {T : ℕ}
    (hg : ∀ i ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ i] (g i))
    {t : ℕ} (ht : t ≤ T) :
    StronglyMeasurable[ℱ t] (fun ω ↦ adamFirstMom s (g · ω) t) := by
  induction t with
  | zero => exact stronglyMeasurable_const
  | succ t ih =>
    have ih' := (ih (by omega)).mono (ℱ.mono (Nat.le_succ t))
    have hg' := hg (t + 1) (Finset.mem_Icc.mpr ⟨by omega, ht⟩)
    exact sm_congr ((ih'.const_smul (s.betaSeq (t + 1))).add
      (hg'.const_smul (1 - s.betaSeq (t + 1)))) (fun _ ↦ rfl)

theorem stronglyMeasurable_adamSecondMom {Ω : Type*} {m0 : MeasurableSpace Ω}
    (ℱ : Filtration ℕ m0) {d : ℕ} {cfg : AdamSchedule} (s : StepSchedule cfg)
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) {T : ℕ}
    (hg : ∀ i ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ i] (g i))
    {t : ℕ} (ht : t ≤ T) (k : Fin d) :
    StronglyMeasurable[ℱ t] (fun ω ↦ adamSecondMom s (g · ω) t k) := by
  induction t with
  | zero => exact stronglyMeasurable_const
  | succ t ih =>
    have ih' := (ih (by omega)).mono (ℱ.mono (Nat.le_succ t))
    have hg_coord : StronglyMeasurable[ℱ (t + 1)] (fun ω ↦ g (t + 1) ω k) :=
      (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_stronglyMeasurable
        (hg (t + 1) (Finset.mem_Icc.mpr ⟨by omega, ht⟩))
    exact sm_congr ((ih'.const_mul (s.thetaSeq (t + 1))).add
      ((hg_coord.pow 2).const_mul (1 - s.thetaSeq (t + 1)))) (fun _ ↦ rfl)

theorem stronglyMeasurable_adamPosStep {Ω : Type*} {m0 : MeasurableSpace Ω}
    (ℱ : Filtration ℕ m0) {d : ℕ} {cfg : AdamSchedule} (s : StepSchedule cfg)
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) {T : ℕ}
    (hg : ∀ i ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ i] (g i))
    {t : ℕ} (ht : t ≤ T) :
    StronglyMeasurable[ℱ t] (fun ω ↦ adamPosStep s (g · ω) t) := by
  cases t with
  | zero => exact stronglyMeasurable_const
  | succ t =>
    have hm := stronglyMeasurable_adamFirstMom ℱ s g hg ht
    have hcoord : ∀ k : Fin d, @Measurable Ω ℝ (ℱ (t + 1)) _
        (fun ω ↦ s.alphaSeq (t + 1) * adamFirstMom s (g · ω) (t + 1) k /
          Real.sqrt (adamSecondMom s (g · ω) (t + 1) k + cfg.ε)) := by
      intro k
      have hmk : StronglyMeasurable[ℱ (t + 1)] (fun ω ↦ adamFirstMom s (g · ω) (t + 1) k) :=
        (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_stronglyMeasurable hm
      have hvk := stronglyMeasurable_adamSecondMom ℱ s g hg ht k
      have hden : StronglyMeasurable[ℱ (t + 1)]
          (fun ω ↦ Real.sqrt (adamSecondMom s (g · ω) (t + 1) k + cfg.ε)) :=
        Real.continuous_sqrt.comp_stronglyMeasurable (hvk.add stronglyMeasurable_const)
      exact ((hmk.const_mul (s.alphaSeq (t + 1))).div hden).measurable
    have hpi : @Measurable Ω (Fin d → ℝ) (ℱ (t + 1)) _
        (fun ω (k : Fin d) ↦ s.alphaSeq (t + 1) * adamFirstMom s (g · ω) (t + 1) k /
          Real.sqrt (adamSecondMom s (g · ω) (t + 1) k + cfg.ε)) :=
      @measurable_pi_iff Ω (Fin d) (fun _ ↦ ℝ) (ℱ (t + 1)) _ |>.mpr hcoord
    exact ((WithLp.measurable_toLp 2 (∀ _ : Fin d, ℝ)).comp hpi).stronglyMeasurable

theorem stronglyMeasurable_adamDelta {Ω : Type*} {m0 : MeasurableSpace Ω}
    (ℱ : Filtration ℕ m0) {d : ℕ} {cfg : AdamSchedule} (s : StepSchedule cfg)
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) {T : ℕ}
    (hg : ∀ i ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ i] (g i))
    {t : ℕ} (ht : t ≤ T) :
    StronglyMeasurable[ℱ t] (fun ω ↦ adamDelta s (g · ω) t) :=
  (stronglyMeasurable_adamPosStep ℱ s g hg ht).neg

theorem stronglyMeasurable_singleAdamError {Ω : Type*} {m0 : MeasurableSpace Ω}
    (ℱ : Filtration ℕ m0) {d : ℕ} {cfg : AdamSchedule} (s : StepSchedule cfg)
    {Q_g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hQg : Measurable Q_g)
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) {T : ℕ}
    (hg : ∀ i ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ i] (g i))
    {t : ℕ} (ht : t ≤ T + 1) :
    StronglyMeasurable[ℱ (t - 1)] (fun ω ↦ singleAdamError s Q_g (g · ω) t) := by
  induction t with
  | zero => exact stronglyMeasurable_const
  | succ t ih =>
    cases t with
    | zero => exact stronglyMeasurable_const
    | succ n =>
      have hnT : n + 1 ≤ T := by omega
      have he_prev : StronglyMeasurable[ℱ (n + 1)]
          (fun ω ↦ singleAdamError s Q_g (g · ω) (n + 1)) :=
        (ih (by omega)).mono (ℱ.mono (Nat.le_succ n))
      have hp := stronglyMeasurable_adamPosStep ℱ s g hg hnT
      have hsum : StronglyMeasurable[ℱ (n + 1)]
          (fun ω ↦ adamPosStep s (g · ω) (n + 1) +
            singleAdamError s Q_g (g · ω) (n + 1)) :=
        sm_congr (hp.add he_prev) (fun _ ↦ rfl)
      have hq : StronglyMeasurable[ℱ (n + 1)]
          (fun ω ↦ Q_g (adamPosStep s (g · ω) (n + 1) +
            singleAdamError s Q_g (g · ω) (n + 1))) :=
        (hQg.comp hsum.measurable).stronglyMeasurable
      exact sm_congr (hsum.sub hq) (fun _ ↦ rfl)

theorem stronglyMeasurable_singleAdamIterate {Ω : Type*} {m0 : MeasurableSpace Ω}
    (ℱ : Filtration ℕ m0) {d : ℕ} {cfg : AdamSchedule} (s : StepSchedule cfg)
    {Q_g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hQg : Measurable Q_g)
    (xInit : EuclideanSpace ℝ (Fin d)) (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) {T : ℕ}
    (hg : ∀ i ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ i] (g i))
    {t : ℕ} (ht : t ≤ T + 1) :
    StronglyMeasurable[ℱ (t - 1)] (fun ω ↦ singleAdamIterate s Q_g xInit (g · ω) t) := by
  induction t with
  | zero => exact stronglyMeasurable_const
  | succ t ih =>
    cases t with
    | zero => exact stronglyMeasurable_const
    | succ n =>
      have hnT : n + 1 ≤ T := by omega
      have hx_prev : StronglyMeasurable[ℱ (n + 1)]
          (fun ω ↦ singleAdamIterate s Q_g xInit (g · ω) (n + 1)) :=
        (ih (by omega)).mono (ℱ.mono (Nat.le_succ n))
      have he : StronglyMeasurable[ℱ (n + 1)]
          (fun ω ↦ singleAdamError s Q_g (g · ω) (n + 1)) :=
        (stronglyMeasurable_singleAdamError ℱ s hQg g hg (t := n + 1) (by omega)).mono
          (ℱ.mono (Nat.le_succ n))
      have hp := stronglyMeasurable_adamPosStep ℱ s g hg hnT
      have hsum : StronglyMeasurable[ℱ (n + 1)]
          (fun ω ↦ adamPosStep s (g · ω) (n + 1) +
            singleAdamError s Q_g (g · ω) (n + 1)) :=
        sm_congr (hp.add he) (fun _ ↦ rfl)
      have hq : StronglyMeasurable[ℱ (n + 1)]
          (fun ω ↦ Q_g (adamPosStep s (g · ω) (n + 1) +
            singleAdamError s Q_g (g · ω) (n + 1))) :=
        (hQg.comp hsum.measurable).stronglyMeasurable
      exact sm_congr (hx_prev.sub hq) (fun _ ↦ rfl)

theorem stronglyMeasurable_multiServerIterate {Ω : Type*} {m0 : MeasurableSpace Ω}
    (ℱ : Filtration ℕ m0) {d N : ℕ} {cfg : AdamSchedule} (s : StepSchedule cfg)
    {Q_g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hQg : Measurable Q_g)
    (xInit : EuclideanSpace ℝ (Fin d)) (g : Fin N → ℕ → Ω → EuclideanSpace ℝ (Fin d)) {T : ℕ}
    (hg : ∀ i, ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ t] (g i t))
    {t : ℕ} (ht : t ≤ T + 1) :
    StronglyMeasurable[ℱ (t - 1)] (fun ω ↦ multiServerIterate s Q_g xInit (g · · ω) t) := by
  induction t with
  | zero => exact stronglyMeasurable_const
  | succ t ih =>
    cases t with
    | zero => exact stronglyMeasurable_const
    | succ n =>
      have hnT : n + 1 ≤ T := by omega
      have hx_prev : StronglyMeasurable[ℱ (n + 1)]
          (fun ω ↦ multiServerIterate s Q_g xInit (g · · ω) (n + 1)) :=
        (ih (by omega)).mono (ℱ.mono (Nat.le_succ n))
      have hsent : ∀ i : Fin N, StronglyMeasurable[ℱ (n + 1)]
          (fun ω ↦ multiWorkerSent s Q_g (g · · ω) i (n + 1)) := by
        intro i
        have hp := stronglyMeasurable_adamPosStep ℱ s (g i) (hg i) hnT
        have he := (stronglyMeasurable_singleAdamError ℱ s hQg (g i) (hg i)
          (t := n + 1) (by omega)).mono (ℱ.mono (Nat.le_succ n))
        have hsum : StronglyMeasurable[ℱ (n + 1)]
            (fun ω ↦ adamPosStep s (g i · ω) (n + 1) +
              singleAdamError s Q_g (g i · ω) (n + 1)) :=
          sm_congr (hp.add he) (fun _ ↦ rfl)
        exact (hQg.comp hsum.measurable).stronglyMeasurable
      have hsum_w : StronglyMeasurable[ℱ (n + 1)]
          (fun ω ↦ ∑ i : Fin N, multiWorkerSent s Q_g (g · · ω) i (n + 1)) :=
        sm_congr (Finset.univ.stronglyMeasurable_sum fun i _ ↦ hsent i)
          (fun ω ↦ Finset.sum_apply ω Finset.univ _)
      exact sm_congr (hx_prev.sub (hsum_w.const_smul (N : ℝ)⁻¹)) (fun _ ↦ rfl)

/-- Essential boundedness of `singleAdamError` and `singleAdamIterate` at each finite step `t`. -/
theorem ae_bdd_singleAdam {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    {d : ℕ} {cfg : AdamSchedule} (s : StepSchedule cfg)
    {Q_g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {δg : ℝ}
    (hQg : IsContractiveQuantizer Q_g δg)
    (xInit : EuclideanSpace ℝ (Fin d)) (g : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    {G : ℝ} (hG : 0 ≤ G) {T : ℕ}
    (hg_bdd : ∀ i ∈ Finset.Icc 1 T, ∀ᵐ ω ∂μ, ‖g i ω‖ ≤ G) :
    ∀ t ≤ T + 1, ∃ B : ℝ, 0 ≤ B ∧
      (∀ᵐ ω ∂μ, ‖singleAdamError s Q_g (g · ω) t‖ ≤ B) ∧
      (∀ᵐ ω ∂μ, ‖singleAdamIterate s Q_g xInit (g · ω) t‖ ≤ B) := by
  have hall : ∀ᵐ ω ∂μ, ∀ i ∈ Finset.Icc 1 T, ‖g i ω‖ ≤ G :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr hg_bdd
  intro t ht
  induction t with
  | zero =>
    exact ⟨‖xInit‖, norm_nonneg _,
      Filter.Eventually.of_forall fun _ ↦ by simp,
      Filter.Eventually.of_forall fun _ ↦ by simp⟩
  | succ t ih =>
    cases t with
    | zero =>
      exact ⟨‖xInit‖, norm_nonneg _,
        Filter.Eventually.of_forall fun _ ↦ by simp,
        Filter.Eventually.of_forall fun _ ↦ by simp⟩
    | succ n =>
      obtain ⟨B, hB0, heB, hxB⟩ := ih (by omega)
      have hn1 : 1 ≤ n + 1 := by omega
      have hn_mem : n + 1 ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨hn1, by omega⟩
      have hα_pos : 0 < s.alphaSeq (n + 1) := s.alphaSeq_pos (n + 1) hn1
      let Mstep := G * s.alphaSeq (n + 1) / Real.sqrt cfg.ε
      have hM0 : 0 ≤ Mstep + B := by positivity
      let K := |1 - δg| + |2 - δg| + 1
      refine ⟨B + K * (Mstep + B), by positivity, ?_, ?_⟩
      · filter_upwards [hall, heB] with ω hω heω
        rw [singleAdamError_succ_of_ge_one s Q_g _ hn1]
        have hp : ‖adamPosStep s (g · ω) (n + 1)‖ ≤ Mstep := by
          rw [norm_adamPosStep]
          exact norm_adamDelta_le s (g · ω) hG hω hn_mem
        have hcontr := hQg.apply
          (adamPosStep s (g · ω) (n + 1) + singleAdamError s Q_g (g · ω) (n + 1))
        have hle_abs : 1 - δg ≤ |1 - δg| := le_abs_self _
        have htri : ‖adamPosStep s (g · ω) (n + 1) + singleAdamError s Q_g (g · ω) (n + 1)‖ ≤
            Mstep + B := (norm_add_le _ _).trans (add_le_add hp heω)
        calc ‖adamPosStep s (g · ω) (n + 1) + singleAdamError s Q_g (g · ω) (n + 1) -
                Q_g (adamPosStep s (g · ω) (n + 1) + singleAdamError s Q_g (g · ω) (n + 1))‖
            ≤ (1 - δg) * ‖adamPosStep s (g · ω) (n + 1) + singleAdamError s Q_g (g · ω) (n + 1)‖ :=
              hcontr
          _ ≤ |1 - δg| * (Mstep + B) :=
              (mul_le_mul_of_nonneg_right hle_abs (norm_nonneg _)).trans
                (mul_le_mul_of_nonneg_left htri (abs_nonneg _))
          _ ≤ B + K * (Mstep + B) := by
              have hK : |1 - δg| ≤ K := by simp only [K]; linarith [abs_nonneg (2 - δg)]
              nlinarith
      · filter_upwards [hall, heB, hxB] with ω hω heω hxω
        rw [singleAdamIterate_succ_of_ge_one s Q_g xInit _ hn1]
        have hp : ‖adamPosStep s (g · ω) (n + 1)‖ ≤ Mstep := by
          rw [norm_adamPosStep]
          exact norm_adamDelta_le s (g · ω) hG hω hn_mem
        have hq := hQg.norm_apply_le
          (adamPosStep s (g · ω) (n + 1) + singleAdamError s Q_g (g · ω) (n + 1))
        have htri : ‖adamPosStep s (g · ω) (n + 1) + singleAdamError s Q_g (g · ω) (n + 1)‖ ≤
            Mstep + B := (norm_add_le _ _).trans (add_le_add hp heω)
        have hle_abs : 2 - δg ≤ |2 - δg| := le_abs_self _
        calc ‖singleAdamIterate s Q_g xInit (g · ω) (n + 1) -
                Q_g (adamPosStep s (g · ω) (n + 1) + singleAdamError s Q_g (g · ω) (n + 1))‖
            ≤ ‖singleAdamIterate s Q_g xInit (g · ω) (n + 1)‖ +
                ‖Q_g (adamPosStep s (g · ω) (n + 1) + singleAdamError s Q_g (g · ω) (n + 1))‖ :=
              norm_sub_le _ _
          _ ≤ B + |2 - δg| * (Mstep + B) := add_le_add hxω
              ((hq.trans (mul_le_mul_of_nonneg_right hle_abs (norm_nonneg _))).trans
                (mul_le_mul_of_nonneg_left htri (abs_nonneg _)))
          _ ≤ B + K * (Mstep + B) := by
              have hK : |2 - δg| ≤ K := by simp only [K]; linarith [abs_nonneg (1 - δg)]
              nlinarith

/-- Essential boundedness of `multiServerIterate` at each finite step `t`. -/
theorem ae_bdd_multiServerIterate {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    {d N : ℕ} {cfg : AdamSchedule} (s : StepSchedule cfg)
    {Q_g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {δg : ℝ}
    (hQg : IsContractiveQuantizer Q_g δg)
    (xInit : EuclideanSpace ℝ (Fin d)) (g : Fin N → ℕ → Ω → EuclideanSpace ℝ (Fin d))
    {G : ℝ} (hG : 0 ≤ G) {T : ℕ}
    (hg_bdd : ∀ i, ∀ t ∈ Finset.Icc 1 T, ∀ᵐ ω ∂μ, ‖g i t ω‖ ≤ G) :
    ∀ t ≤ T + 1, ∃ B : ℝ, 0 ≤ B ∧
      ∀ᵐ ω ∂μ, ‖multiServerIterate s Q_g xInit (g · · ω) t‖ ≤ B := by
  intro t ht
  induction t with
  | zero => exact ⟨‖xInit‖, norm_nonneg _, Filter.Eventually.of_forall fun _ ↦ by simp⟩
  | succ t ih =>
    cases t with
    | zero => exact ⟨‖xInit‖, norm_nonneg _, Filter.Eventually.of_forall fun _ ↦ by simp⟩
    | succ n =>
      obtain ⟨Bx, hBx0, hxB⟩ := ih (by omega)
      have hn1 : 1 ≤ n + 1 := by omega
      have hn_mem : n + 1 ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨hn1, by omega⟩
      have hα_pos : 0 < s.alphaSeq (n + 1) := s.alphaSeq_pos (n + 1) hn1
      have hworker : ∀ i : Fin N, ∃ Bi : ℝ, 0 ≤ Bi ∧
          ∀ᵐ ω ∂μ, ‖multiWorkerSent s Q_g (g · · ω) i (n + 1)‖ ≤ Bi := by
        intro i
        obtain ⟨Be, hBe0, heB, _⟩ := ae_bdd_singleAdam s hQg xInit (g i) hG (hg_bdd i) (n + 1)
          (by omega)
        have hall_i : ∀ᵐ ω ∂μ, ∀ m ∈ Finset.Icc 1 T, ‖g i m ω‖ ≤ G :=
          (ae_ball_iff (Finset.countable_toSet _)).mpr (hg_bdd i)
        let Mstep := G * s.alphaSeq (n + 1) / Real.sqrt cfg.ε
        refine ⟨|2 - δg| * (Mstep + Be), by positivity, ?_⟩
        filter_upwards [hall_i, heB] with ω hω heω
        rw [multiWorkerSent_def]
        have hp : ‖adamPosStep s (g i · ω) (n + 1)‖ ≤ Mstep := by
          rw [norm_adamPosStep]
          exact norm_adamDelta_le s (g i · ω) hG hω hn_mem
        have hq := hQg.norm_apply_le
          (adamPosStep s (g i · ω) (n + 1) + singleAdamError s Q_g (g i · ω) (n + 1))
        have htri : ‖adamPosStep s (g i · ω) (n + 1) + singleAdamError s Q_g (g i · ω) (n + 1)‖ ≤
            Mstep + Be := (norm_add_le _ _).trans (add_le_add hp heω)
        exact (hq.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))).trans
          (mul_le_mul_of_nonneg_left htri (abs_nonneg _))
      choose Bw hBw0 hBw using hworker
      have hall_w : ∀ᵐ ω ∂μ, ∀ i : Fin N, ‖multiWorkerSent s Q_g (g · · ω) i (n + 1)‖ ≤ Bw i :=
        ae_all_iff.mpr hBw
      refine ⟨Bx + (N : ℝ)⁻¹ * ∑ i : Fin N, Bw i,
        add_nonneg hBx0 (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ hBw0 i)), ?_⟩
      filter_upwards [hxB, hall_w] with ω hxω hwω
      rw [multiServerIterate_succ_of_ge_one s Q_g xInit _ hn1, multiServerGathered_def]
      calc ‖multiServerIterate s Q_g xInit (g · · ω) (n + 1) -
              (N : ℝ)⁻¹ • ∑ i : Fin N, multiWorkerSent s Q_g (g · · ω) i (n + 1)‖
          ≤ ‖multiServerIterate s Q_g xInit (g · · ω) (n + 1)‖ +
              ‖(N : ℝ)⁻¹ • ∑ i : Fin N, multiWorkerSent s Q_g (g · · ω) i (n + 1)‖ :=
            norm_sub_le _ _
        _ ≤ Bx + (N : ℝ)⁻¹ * ∑ i : Fin N, Bw i := by
            refine add_le_add hxω ?_
            rw [norm_smul, Real.norm_of_nonneg (by positivity)]
            exact mul_le_mul_of_nonneg_left
              ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ hwω i)) (by positivity)

end Papers.arxiv_2004_14180
