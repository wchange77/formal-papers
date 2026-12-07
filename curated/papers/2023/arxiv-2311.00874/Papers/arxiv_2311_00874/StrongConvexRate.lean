module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angelia Nedich, Tatiana Tatarenko, "Huber
   Loss-Based Penalty Approach to Problems with Linear Constraints", arXiv:2311.00874 (v1),
   https://arxiv.org/abs/2311.00874. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2311_00874.IterateBounds

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Convergence Rate in the Strongly Convex Case

This module formalizes inverse-stepsize ergodic iterate averages, preliminary expected suboptimality
and feasibility-distance bounds, and the $O((\ln t)^{2g} / t)$ objective convergence rate in the
strongly convex ($\mu > 0$) regime on `EuclideanSpace ℝ (Fin n)` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2311_00874.truncInvWeightedAvg`,
  `Papers.arxiv_2311_00874.invWeightedAvg_eq_convex_comb`: truncated $s^{-1}$-weighted iterate
  averages and convex-combination decomposition of `invWeightedAvg`.
- `Papers.arxiv_2311_00874.strongStepSeq`,
  `Papers.arxiv_2311_00874.inv_sq_strongStepSeq_mul_one_sub_le`,
  `Papers.arxiv_2311_00874.invWeightSum_strongStepSeq`,
  `Papers.arxiv_2311_00874.strongRateNoise`: strongly convex stepsize schedule, telescoping
  inequality, closed form $\bar{S}_t = (\mu / 4) t (t + 1)$, and noise sequence $c_k$.
- `Papers.arxiv_2311_00874.lem_prel_est_strong_fvalues`,
  `Papers.arxiv_2311_00874.lem_prel_est_strong_infDist`: preliminary expected objective and
  distance estimates for $\bar{x}_t^{\mathrm{av}}$ (paired with the constant-penalty counterexample
  in `Papers.arxiv_2311_00874.JointWitness`).
- `Papers.arxiv_2311_00874.prop_converg_rate_strong`,
  `Papers.arxiv_2311_00874.prop_converg_rate_strong_near_inv`: expected objective residual
  rates $|\mathbb{E}[f(\bar{x}_t^{\mathrm{av}})] - f^*| = O((\ln t)^{2g} / t)$ and
  $O((\ln t)^\varepsilon / t)$ under strong convexity and linear subgradient growth.

## Source correspondence

Corresponds to `final_revised2.tex` (`arXiv:2311.00874v1`):
- Truncated $s^{-1}$-weighted averages (Section 4.3.2, lines 1464–1490): `truncInvWeightedAvg`,
  `invWeightedAvg_eq_convex_comb`.
- Strongly convex preliminary bounds (Lemma 13, lines 1494–1632):
  `strongStepSeq`, `inv_sq_strongStepSeq_mul_one_sub_le`, `strongRateNoise`,
  `lem_prel_est_strong_fvalues`, `lem_prel_est_strong_infDist`.
- Strongly convex convergence rate (Proposition 5, lines 1637–1689):
  `invWeightSum_strongStepSeq`, `prop_converg_rate_strong`.

## Formalization notes

1. In Lemma 13 (lines 1494–1514 of `arXiv:2311.00874v1`), the objective-value
   estimate holds under $\gamma_k > 0$, $\delta_k > 0$ (`lem_prel_est_strong_fvalues`), whereas the
   proof of the distance estimate additionally uses $\gamma_k \to +\infty$ (line 1585) and
   $\gamma_k \le \gamma_{k+1}$ (line 1593) (`lem_prel_est_strong_infDist`). Under $\gamma_k = 1$,
   all stated conditions hold while the distance estimate fails as $t \to \infty$
   (`lem_prel_est_strong_verbatim_counterexample`).
2. In the truncated $s^{-1}$-weighted average displays (Section 4.3.2, lines 1482–1489), indexing
   the tail sum over $\tau + 1 \le k \le t$ for $1 \le \tau < t$ avoids double-counting $k = \tau$
   and division by zero at $t = \tau$ (`invWeightedAvg_eq_convex_comb`), while
   `lem_prel_est_strong_infDist` holds for all $t \ge k_1$.
-/

public section

namespace Papers.arxiv_2311_00874

open Asymptotics Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Topology

/-- Truncated $s^{-1}$-weighted iterate average
$(\bar{S}_t - \bar{S}_\tau)^{-1} \sum_{k=\tau+1}^t s_k^{-1} x_k$ over $\tau + 1 \le k \le t$. -/
noncomputable def truncInvWeightedAvg {n : ℕ} (s : ℕ → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (τ t : ℕ) : EuclideanSpace ℝ (Fin n) :=
  (invWeightSum s t - invWeightSum s τ)⁻¹ • ∑ k ∈ Finset.Icc (τ + 1) t, (s k)⁻¹ • x k

theorem truncInvWeightedAvg_def {n : ℕ} (s : ℕ → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin n)) :
    truncInvWeightedAvg s x = fun τ t ↦
      (invWeightSum s t - invWeightSum s τ)⁻¹ • ∑ k ∈ Finset.Icc (τ + 1) t, (s k)⁻¹ • x k := by
  rfl

@[simp] theorem truncInvWeightedAvg_apply {n : ℕ} (s : ℕ → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin n))
    (τ t : ℕ) : truncInvWeightedAvg s x τ t =
      (∑ k ∈ Finset.Icc 1 t, (s k)⁻¹ - ∑ k ∈ Finset.Icc 1 τ, (s k)⁻¹)⁻¹ •
        ∑ k ∈ Finset.Icc (τ + 1) t, (s k)⁻¹ • x k := by
  dsimp only [truncInvWeightedAvg]; rw [invWeightSum_apply, invWeightSum_apply]

/-- Convex-combination identity expressing `invWeightedAvg s x t` via the prefix average at $\tau$
and the tail average `truncInvWeightedAvg s x τ t` for $1 \le \tau < t$. -/
theorem invWeightedAvg_eq_convex_comb {n : ℕ} {s : ℕ → ℝ} (hs : ∀ k, 1 ≤ k → 0 < s k)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) {τ t : ℕ} (hτ : 1 ≤ τ) (hτt : τ < t) :
    invWeightedAvg s x t =
      (invWeightSum s τ / invWeightSum s t) • invWeightedAvg s x τ +
        ((invWeightSum s t - invWeightSum s τ) / invWeightSum s t) •
          truncInvWeightedAvg s x τ t := by
  have hSτ : 0 < invWeightSum s τ := invWeightSum_pos hs hτ
  have hsp := weightSum_split (fun k ↦ (s k)⁻¹) hτt.le; simp only [← invWeightSum_def] at hsp
  have hdiff : 0 < invWeightSum s t - invWeightSum s τ := by
    rw [sub_eq_of_eq_add' hsp]
    exact Finset.sum_pos (fun k hk ↦ inv_pos.mpr (hs k (by linarith [(Finset.mem_Icc.mp hk).1])))
      ⟨τ + 1, Finset.mem_Icc.mpr ⟨le_rfl, hτt⟩⟩
  have hsum : ∑ k ∈ Finset.Icc 1 t, (s k)⁻¹ • x k =
      (∑ k ∈ Finset.Icc 1 τ, (s k)⁻¹ • x k) + ∑ k ∈ Finset.Icc (τ + 1) t, (s k)⁻¹ • x k := by
    rw [← Finset.sum_union]
    · congr 1; ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    · rw [Finset.disjoint_left]; intro k hk₁ hk₂; simp only [Finset.mem_Icc] at hk₁ hk₂; omega
  dsimp only [truncInvWeightedAvg]
  rw [invWeightedAvg_eq, invWeightedAvg_eq, hsum, smul_add, div_eq_mul_inv,
    mul_comm (invWeightSum s τ), mul_smul, smul_inv_smul₀ hSτ.ne', div_eq_mul_inv,
    mul_comm (invWeightSum s t - invWeightSum s τ), mul_smul, smul_inv_smul₀ hdiff.ne']

/-- Canonical strongly convex stepsize schedule $s_0 = 2 / \mu$ and $s_k = 2 / (\mu k)$ ($k \ge 1$).
-/
noncomputable def strongStepSeq (μ : ℝ) : ℕ → ℝ
  | 0 => 2 / μ
  | k + 1 => 2 / (μ * ((k : ℝ) + 1))

@[simp] theorem strongStepSeq_zero (μ : ℝ) : strongStepSeq μ 0 = 2 / μ := by rfl
@[simp] theorem strongStepSeq_succ (μ : ℝ) (k : ℕ) :
    strongStepSeq μ (k + 1) = 2 / (μ * ((k : ℝ) + 1)) := by rfl

/-- Explicit formula $s_k = 2 / (\mu k)$ of `strongStepSeq` for $k \ge 1$. -/
theorem strongStepSeq_of_one_le (μ : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    strongStepSeq μ k = 2 / (μ * (k : ℝ)) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk); simp

/-- Positivity of `strongStepSeq μ k` for $\mu > 0$ and all $k \in \mathbb{N}$. -/
theorem strongStepSeq_pos {μ : ℝ} (hμ : 0 < μ) (k : ℕ) : 0 < strongStepSeq μ k := by
  cases k <;> simp only [strongStepSeq_zero, strongStepSeq_succ] <;> positivity

/-- Telescoping stepsize inequality $s_k^{-2} (1 - \mu s_k) \le s_{k-1}^{-2}$ for `strongStepSeq μ`
across all $k \ge 1$ when $\mu > 0$. -/
theorem inv_sq_strongStepSeq_mul_one_sub_le {μ : ℝ} (hμ : 0 < μ) {k : ℕ} (hk : 1 ≤ k) :
    (strongStepSeq μ k)⁻¹ ^ 2 * (1 - μ * strongStepSeq μ k) ≤ (strongStepSeq μ (k - 1))⁻¹ ^ 2 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk)
  cases j with
  | zero =>
    simp only [Nat.sub_self, strongStepSeq_zero, Nat.cast_zero, zero_add, strongStepSeq_succ,
      mul_one, inv_div]; rw [mul_div_cancel₀ 2 hμ.ne']; nlinarith [sq_nonneg (μ / 2)]
  | succ m =>
    change (strongStepSeq μ (m + 2))⁻¹ ^ 2 * (1 - μ * strongStepSeq μ (m + 2)) ≤
      (strongStepSeq μ (m + 1))⁻¹ ^ 2
    rw [strongStepSeq_of_one_le μ (by omega), strongStepSeq_of_one_le μ (by omega),
      inv_div, inv_div]
    have hk_pos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
    rw [show (μ * ((m + 2 : ℕ) : ℝ) / 2) ^ 2 * (1 - μ * (2 / (μ * ((m + 2 : ℕ) : ℝ)))) =
        (μ ^ 2 / 4) * (((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 2)) by
          field_simp [hμ.ne', hk_pos.ne']; ring,
      show (μ * ((m + 1 : ℕ) : ℝ) / 2) ^ 2 = (μ ^ 2 / 4) * ((m + 1 : ℕ) : ℝ) ^ 2 by ring]
    exact mul_le_mul_of_nonneg_left (by push_cast; nlinarith) (by positivity)

/-- Closed form $\bar{S}_t = (\mu / 4) t (t + 1)$ for `invWeightSum (strongStepSeq μ) t`. -/
theorem invWeightSum_strongStepSeq (μ : ℝ) (t : ℕ) :
    invWeightSum (strongStepSeq μ) t = (μ / 4) * (t : ℝ) * ((t : ℝ) + 1) := by
  rw [invWeightSum_apply]; induction t with
  | zero => simp
  | succ t ih =>
    have hsp : Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
      ext; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsp, Finset.sum_insert (by simp), ih, strongStepSeq_succ, inv_div]; push_cast; ring

/-- Per-step rescaled smoothing and subgradient-penalty noise sequence
$c_k = \gamma_k \delta_k s_k^{-1} / (2 \alpha_{\min}) + 2 (M^2 + \gamma_k^2)$. -/
noncomputable def strongRateNoise {n m : ℕ} [NeZero m]
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (M : ℝ) (γ δ s : ℕ → ℝ) (k : ℕ) : ℝ :=
  (γ k * δ k * (s k)⁻¹) / (2 * minConstraintNorm a) + 2 * (M ^ 2 + (γ k) ^ 2)

theorem strongRateNoise_def {n m : ℕ} [NeZero m]
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (M : ℝ) (γ δ s : ℕ → ℝ) :
    strongRateNoise a M γ δ s =
      fun k ↦ (γ k * δ k * (s k)⁻¹) / (2 * minConstraintNorm a) + 2 * (M ^ 2 + (γ k) ^ 2) := by rfl

@[simp] theorem strongRateNoise_apply {n m : ℕ} [NeZero m]
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (M : ℝ) (γ δ s : ℕ → ℝ) (k : ℕ) :
    strongRateNoise a M γ δ s k =
      (γ k * δ k * (s k)⁻¹) / (2 * minConstraintNorm a) + 2 * (M ^ 2 + (γ k) ^ 2) := by rfl

private lemma sum_Icc_sub (u : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Icc a b, (u k - u (k + 1)) = u a - u (b + 1) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k _ ih =>
    have hsp : Finset.Icc a (k + 1) = insert (k + 1) (Finset.Icc a k) := by
      ext; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsp, Finset.sum_insert (by simp), ih]; ring

private lemma integral_finsetSum_real {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    (S : Finset ι) {F : ι → Ω → ℝ} {P : Measure Ω} (hF : ∀ i ∈ S, Integrable (F i) P) :
    ∫ ω, (∑ i ∈ S, F i ω) ∂P = ∑ i ∈ S, ∫ ω, F i ω ∂P := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert j s hjs ih =>
    have hs_int : ∀ i ∈ s, Integrable (F i) P := fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert hjs]
    rw [integral_add (hF j (Finset.mem_insert_self j s)) (integrable_finsetSum s hs_int), ih hs_int]

private lemma integrable_infDist {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} (hne : X.Nonempty)
    {z : Ω → EuclideanSpace ℝ (Fin n)} {P : Measure Ω} [IsProbabilityMeasure P]
    (hz : Integrable z P) : Integrable (fun ω ↦ Metric.infDist (z ω) X) P := by
  obtain ⟨x₀, hx₀⟩ := hne
  refine (hz.norm.add (integrable_const ‖x₀‖)).mono'
    ((Metric.continuous_infDist_pt X).comp_aestronglyMeasurable hz.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg Metric.infDist_nonneg]
      exact (Metric.infDist_le_dist_of_mem hx₀).trans (dist_le_norm_add_norm (z ω) x₀))

private lemma integrable_sq_infDist {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} (hne : X.Nonempty)
    {z : Ω → EuclideanSpace ℝ (Fin n)} {P : Measure Ω} [IsProbabilityMeasure P]
    (hz : MemLp z 2 P) : Integrable (fun ω ↦ (Metric.infDist (z ω) X) ^ 2) P := by
  obtain ⟨x₀, hx₀⟩ := hne
  refine ((hz.sub (memLp_const x₀)).norm.integrable_sq).mono'
    (((Metric.continuous_infDist_pt X).pow 2).comp_aestronglyMeasurable hz.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ Metric.infDist_nonneg
        (by simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem hx₀) 2)

private lemma memLp_two_euclideanProj {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin n))) {z : Ω → EuclideanSpace ℝ (Fin n)} {P : Measure Ω}
    [IsProbabilityMeasure P] (hz : MemLp z 2 P) : MemLp (fun ω ↦ euclideanProj X (z ω)) 2 P :=
  MemLp.of_le_mul (hz.norm.add (memLp_const ‖euclideanProj X 0‖))
    ((continuous_euclideanProj X).comp_aestronglyMeasurable hz.aestronglyMeasurable) (c := 1)
    (Filter.Eventually.of_forall fun ω ↦ by
      simp only [one_mul, Pi.add_apply]; rw [Real.norm_of_nonneg (by positivity)]
      have h1 := norm_euclideanProj_sub_le X (z ω) 0
      have h2 := norm_add_le (euclideanProj X (z ω) - euclideanProj X 0) (euclideanProj X 0)
      rw [sub_zero] at h1; rw [sub_add_cancel] at h2; linarith)

private lemma integrable_obj_of_subgrad_bound {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hg_sub : ∀ z, g z ∈ subdiff f z)
    {z : Ω → EuclideanSpace ℝ (Fin n)} {P : Measure Ω} [IsProbabilityMeasure P] (hz : MemLp z 2 P)
    {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hb : ∀ᵐ ω ∂P, ‖g (z ω)‖ ≤ M₁ * ‖z ω‖ + M₂) :
    Integrable (fun ω ↦ f (z ω)) P := by
  obtain ⟨g₀, hg₀⟩ := subdiff_nonempty hf 0
  have hz_int : Integrable z P := hz.integrable one_le_two
  refine (((hz.norm.integrable_sq.const_mul M₁).add
      (hz_int.norm.const_mul (M₂ + ‖g₀‖))).add (integrable_const |f 0|)).mono'
    ((continuous_of_convexOn_univ hf).comp_aestronglyMeasurable hz.aestronglyMeasurable) ?_
  filter_upwards [hb] with ω hω
  have hlow := mem_subdiff_iff.mp hg₀ (z ω); rw [sub_zero] at hlow
  have hup := mem_subdiff_iff.mp (hg_sub (z ω)) 0; rw [zero_sub, inner_neg_right] at hup
  have hcs₁ := neg_le_of_abs_le (abs_real_inner_le_norm g₀ (z ω))
  have hcs₂ : ⟪g (z ω), z ω⟫_ℝ ≤ M₁ * ‖z ω‖ ^ 2 + M₂ * ‖z ω‖ :=
    (real_inner_le_norm _ _).trans (by nlinarith [norm_nonneg (z ω)])
  simp only [Pi.add_apply, Real.norm_eq_abs, abs_le, add_mul]
  have : 0 ≤ M₁ * ‖z ω‖ ^ 2 := mul_nonneg hM₁ (sq_nonneg _)
  have : 0 ≤ M₂ * ‖z ω‖ := mul_nonneg hM₂ (norm_nonneg _)
  have : 0 ≤ ‖g₀‖ * ‖z ω‖ := by positivity
  refine ⟨?_, ?_⟩ <;> linarith [le_abs_self (f 0), neg_le_abs (f 0)]

private lemma integrable_invWeightedAvg {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    (s : ℕ → ℝ) {x : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {P : Measure Ω}
    (hx_int : ∀ k, 1 ≤ k → Integrable (x k) P) (t : ℕ) :
    Integrable (fun ω ↦ invWeightedAvg s (fun k ↦ x k ω) t) P := by
  have heq : (fun ω ↦ invWeightedAvg s (fun k ↦ x k ω) t) =
      (invWeightSum s t)⁻¹ • ∑ k ∈ Finset.Icc 1 t, (s k)⁻¹ • x k := by
    ext ω; rw [invWeightedAvg_eq]; simp [Finset.sum_apply]
  rw [heq]; exact (integrable_finsetSum' (Finset.Icc 1 t) fun k hk ↦
    (hx_int k (Finset.mem_Icc.mp hk).1).smul (s k)⁻¹).smul (invWeightSum s t)⁻¹

private lemma integrable_obj_invWeightedAvg {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {s : ℕ → ℝ} (hs : ∀ k, 1 ≤ k → 0 < s k)
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {P : Measure Ω} [IsProbabilityMeasure P]
    (hx_int : ∀ k, 1 ≤ k → Integrable (x k) P)
    (hfx_int : ∀ k, 1 ≤ k → Integrable (fun ω ↦ f (x k ω)) P) {t : ℕ} (ht : 1 ≤ t) :
    Integrable (fun ω ↦ f (invWeightedAvg s (fun k ↦ x k ω) t)) P := by
  let xAv : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ invWeightedAvg s (fun k ↦ x k ω) t
  have hxAv_int : Integrable xAv P := integrable_invWeightedAvg s hx_int t
  obtain ⟨g₀, hg₀⟩ := subdiff_nonempty hf 0
  let low : Ω → ℝ := fun ω ↦ f 0 - ‖g₀‖ * ‖xAv ω‖
  let up : Ω → ℝ := fun ω ↦ (invWeightSum s t)⁻¹ * ∑ k ∈ Finset.Icc 1 t, (s k)⁻¹ * f (x k ω)
  refine (((integrable_const (f 0)).sub (hxAv_int.norm.const_mul ‖g₀‖)).norm.add
    ((integrable_finsetSum (Finset.Icc 1 t) fun k hk ↦
      (hfx_int k (Finset.mem_Icc.mp hk).1).const_mul (s k)⁻¹).const_mul
        (invWeightSum s t)⁻¹).norm).mono'
    ((continuous_of_convexOn_univ hf).comp_aestronglyMeasurable hxAv_int.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hsub := mem_subdiff_iff.mp hg₀ (xAv ω); rw [sub_zero] at hsub
  have h1 : low ω ≤ f (xAv ω) := by
    dsimp [low]; linarith [neg_le_of_abs_le (abs_real_inner_le_norm g₀ (xAv ω))]
  have h2 : f (xAv ω) ≤ up ω := convexOn_invWeightedAvg_le hf hs ht (fun k ↦ x k ω)
  have hlow_eq : low ω = f 0 - ‖g₀‖ * ‖xAv ω‖ := rfl
  have hup_eq : up ω = (invWeightSum s t)⁻¹ * ∑ i ∈ Finset.Icc 1 t, (s i)⁻¹ * f (x i ω) := rfl
  rw [Real.norm_eq_abs, abs_le]; simp only [Pi.add_apply, Pi.sub_apply, Real.norm_eq_abs]
  rw [← hlow_eq, ← hup_eq]
  refine ⟨?_, ?_⟩ <;> linarith [le_abs_self (low ω), neg_le_abs (low ω),
    le_abs_self (up ω), neg_le_abs (up ω)]

private lemma hoffman_feasibleSet {n m : ℕ} {a : Fin m → EuclideanSpace ℝ (Fin n)} {b : Fin m → ℝ}
    (hne : (feasibleSet a b).Nonempty) (z : EuclideanSpace ℝ (Fin n)) :
    Metric.infDist z (feasibleSet a b) ≤
      Optimization.hoffmanConst a * ∑ i : Fin m, Metric.infDist z (constraintSet a b i) := by
  have hne' : (Optimization.halfspaceInter a b).Nonempty := by rwa [← feasibleSet_eq_halfspaceInter]
  rw [feasibleSet_eq_halfspaceInter]; simpa only [constraintSet_eq_halfspace] using
    Optimization.infDist_halfspaceInter_le_hoffmanConst_mul_sum a hne' z

private lemma expected_basic_iter_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m : ℕ} [NeZero m]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {μ β : ℝ} (hf : StrongConvexOn Set.univ μ f) (hμ : 0 ≤ μ)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hg_meas : Measurable g)
    (hg_sub : ∀ z, g z ∈ subdiff f z) {γ δ s : ℕ → ℝ} (hγ : ∀ k, 1 ≤ k → 0 ≤ γ k)
    (hδ : ∀ k, 1 ≤ k → 0 < δ k) (hs : ∀ k, 1 ≤ k → 0 ≤ s k)
    {a : Fin m → EuclideanSpace ℝ (Fin n)} (ha : ∀ j, a j ≠ 0) {b : Fin m → ℝ}
    (hne : (feasibleSet a b).Nonempty) (hβ_pos : 0 < β)
    (hβ : ∀ z, Metric.infDist z (feasibleSet a b) ≤
      β * ∑ i : Fin m, Metric.infDist z (constraintSet a b i))
    {ℱ : Filtration ℕ mΩ} {x₁ : Ω → EuclideanSpace ℝ (Fin n)} {idx : ℕ → Ω → Fin m}
    {P : Measure Ω} [IsProbabilityMeasure P] (hsamp : IsUniformConstraintSampling ℱ x₁ idx P)
    {k : ℕ} (hk : 1 ≤ k) (hxk_L2 : MemLp (randIncrementalIter g γ δ s a b x₁ idx k) 2 P)
    (hxnext_L2 : MemLp (randIncrementalIter g γ δ s a b x₁ idx (k + 1)) 2 P)
    (hfk_int : Integrable (fun ω ↦ f (randIncrementalIter g γ δ s a b x₁ idx k ω)) P)
    (hgnorm_int : Integrable
      (fun ω ↦ (‖g (randIncrementalIter g γ δ s a b x₁ idx k ω)‖ + γ k) ^ 2) P)
    {y : Ω → EuclideanSpace ℝ (Fin n)} (hy_feas : ∀ ω, y ω ∈ feasibleSet a b)
    (hy_L2 : MemLp y 2 P) (hfy_int : Integrable (fun ω ↦ f (y ω)) P) :
    ∫ ω, ‖randIncrementalIter g γ δ s a b x₁ idx (k + 1) ω - y ω‖ ^ 2 ∂P ≤
      (1 - μ * s k) * ∫ ω, ‖randIncrementalIter g γ δ s a b x₁ idx k ω - y ω‖ ^ 2 ∂P +
        2 * s k * ∫ ω, (f (y ω) - f (randIncrementalIter g γ δ s a b x₁ idx k ω)) ∂P +
        (s k * γ k * δ k) / (2 * minConstraintNorm a) -
        (2 * s k * γ k / ((m : ℝ) * β)) *
          ∫ ω, Metric.infDist (randIncrementalIter g γ δ s a b x₁ idx k ω) (feasibleSet a b) ∂P +
        (s k) ^ 2 * ∫ ω, (‖g (randIncrementalIter g γ δ s a b x₁ idx k ω)‖ + γ k) ^ 2 ∂P := by
  let x := randIncrementalIter g γ δ s a b x₁ idx
  have hadp := stronglyAdapted_randIncrementalIter hg_meas γ δ s a b hsamp
  have hxk_int : Integrable (x k) P := hxk_L2.integrable one_le_two
  have hidx_mΩ : Measurable (idx k) :=
    ((isUniformConstraintSampling_iff.mp hsamp).2.1 k hk).mono (ℱ.le (k + 1)) le_rfl
  let z0 : Fin m → EuclideanSpace ℝ (Fin n) :=
    fun i ↦ (Optimization.nonempty_halfspace (ha i) (b i)).some
  have hrand_int : Integrable (fun ω ↦ Metric.infDist (x k ω) (constraintSet a b (idx k ω))) P :=
    (hxk_int.norm.add (integrable_const (∑ i : Fin m, ‖z0 i‖))).mono' (by
      have heq : (fun ω ↦ Metric.infDist (x k ω) (constraintSet a b (idx k ω))) =
          ∑ i : Fin m, (idx k ⁻¹' {i}).indicator
            (fun ω' ↦ Metric.infDist (x k ω') (constraintSet a b i)) := by
        ext ω; simp only [Finset.sum_apply]; rw [Finset.sum_eq_single (idx k ω)]
        · simp [Set.indicator_of_mem]
        · intro i _ hi
          have hnot : ω ∉ idx k ⁻¹' {i} := fun h ↦ hi h.symm
          simp [Set.indicator_of_notMem hnot]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [heq]; exact Finset.aestronglyMeasurable_sum Finset.univ fun i _ ↦
        (((Metric.continuous_infDist_pt (constraintSet a b i)).comp_stronglyMeasurable
          ((hadp k).mono (ℱ.le k))).indicator
          (hidx_mΩ (measurableSet_singleton i))).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg Metric.infDist_nonneg]
        have hz_i : z0 (idx k ω) ∈ constraintSet a b (idx k ω) := by
          rw [constraintSet_eq_halfspace]
          exact (Optimization.nonempty_halfspace (ha (idx k ω)) (b (idx k ω))).some_mem
        exact (Metric.infDist_le_dist_of_mem hz_i).trans ((dist_le_norm_add_norm _ _).trans
          (add_le_add le_rfl (Finset.single_le_sum (f := fun i ↦ ‖z0 i‖)
            (fun i _ ↦ norm_nonneg _) (Finset.mem_univ _)))))
  have hr1 : Integrable (fun ω ↦ (1 - μ * s k) * ‖x k ω - y ω‖ ^ 2) P :=
    ((hxk_L2.sub hy_L2).norm.integrable_sq).const_mul _
  have hr2 : Integrable (fun ω ↦ 2 * s k * (f (y ω) - f (x k ω))) P :=
    (hfy_int.sub hfk_int).const_mul _
  have hr3 : Integrable (fun _ : Ω ↦ (s k * γ k * δ k) / (2 * minConstraintNorm a)) P :=
    integrable_const _
  have hr5 : Integrable (fun ω ↦ (s k) ^ 2 * (‖g (x k ω)‖ + γ k) ^ 2) P := hgnorm_int.const_mul _
  let mainP : Ω → ℝ := fun ω ↦ (1 - μ * s k) * ‖x k ω - y ω‖ ^ 2 + 2 * s k * (f (y ω) - f (x k ω)) +
    (s k * γ k * δ k) / (2 * minConstraintNorm a) + (s k) ^ 2 * (‖g (x k ω)‖ + γ k) ^ 2
  have hmain_int : Integrable mainP P := ((hr1.add hr2).add hr3).add hr5
  have hint_pt := integral_mono_ae ((hxnext_L2.sub hy_L2).norm.integrable_sq)
    (hmain_int.sub (hrand_int.const_mul (2 * s k * γ k))) (Filter.Eventually.of_forall fun ω ↦ by
      have hiter := lem_basic_iter hf hμ hg_sub hγ hδ hs ha (x₁ ω) (fun j ↦ idx j ω) (hy_feas ω) hk
      simp only [Pi.sub_apply]; dsimp [mainP, x] at hiter ⊢
      simp only [randIncrementalIter_apply]; linarith)
  dsimp only [Pi.sub_apply] at hint_pt
  rw [integral_sub hmain_int (hrand_int.const_mul _), integral_const_mul] at hint_pt
  have hmain_eq : ∫ ω, mainP ω ∂P =
      (1 - μ * s k) * ∫ ω, ‖x k ω - y ω‖ ^ 2 ∂P + 2 * s k * ∫ ω, (f (y ω) - f (x k ω)) ∂P +
      (s k * γ k * δ k) / (2 * minConstraintNorm a) +
      (s k) ^ 2 * ∫ ω, (‖g (x k ω)‖ + γ k) ^ 2 ∂P := by
    have h123 : ∫ ω, ((1 - μ * s k) * ‖x k ω - y ω‖ ^ 2 + 2 * s k * (f (y ω) - f (x k ω)) +
        (s k * γ k * δ k) / (2 * minConstraintNorm a)) ∂P =
        (1 - μ * s k) * ∫ ω, ‖x k ω - y ω‖ ^ 2 ∂P + 2 * s k * ∫ ω, (f (y ω) - f (x k ω)) ∂P +
          (s k * γ k * δ k) / (2 * minConstraintNorm a) := by
      have h12 : ∫ ω, ((1 - μ * s k) * ‖x k ω - y ω‖ ^ 2 +
          2 * s k * (f (y ω) - f (x k ω))) ∂P =
          (1 - μ * s k) * ∫ ω, ‖x k ω - y ω‖ ^ 2 ∂P + 2 * s k * ∫ ω, (f (y ω) - f (x k ω)) ∂P := by
        rw [integral_add hr1 hr2, integral_const_mul, integral_const_mul]
      rw [integral_add (f := fun ω ↦ (1 - μ * s k) * ‖x k ω - y ω‖ ^ 2 +
            2 * s k * (f (y ω) - f (x k ω))) (hr1.add hr2) hr3, h12]
      simp [integral_const, probReal_univ]
    have hmain_add : ∫ ω, mainP ω ∂P = ∫ ω, ((1 - μ * s k) * ‖x k ω - y ω‖ ^ 2 +
        2 * s k * (f (y ω) - f (x k ω)) + (s k * γ k * δ k) / (2 * minConstraintNorm a)) ∂P +
        ∫ ω, (s k) ^ 2 * (‖g (x k ω)‖ + γ k) ^ 2 ∂P := integral_add ((hr1.add hr2).add hr3) hr5
    rw [hmain_add, h123, integral_const_mul]
  rw [hmain_eq] at hint_pt
  have hint_hoff := integral_mono_ae
    ((integrable_infDist hne hxk_int).div_const ((m : ℝ) * β)) integrable_condExp
    (condExp_infDist_constraintSet_ge_hoffman hg_meas γ δ s ha b hβ_pos hβ hsamp hk hxk_int)
  rw [integral_condExp (ℱ.le k), integral_div] at hint_hoff
  have hmul := mul_le_mul_of_nonneg_left hint_hoff
    (by have := hs k hk; have := hγ k hk; positivity : 0 ≤ 2 * s k * γ k)
  rw [show 2 * s k * γ k * ((∫ ω, Metric.infDist (x k ω) (feasibleSet a b) ∂P) / ((m : ℝ) * β)) =
    (2 * s k * γ k / ((m : ℝ) * β)) * ∫ ω, Metric.infDist (x k ω) (feasibleSet a b) ∂P by ring]
    at hmul
  dsimp [x] at hint_pt hmul; linarith

private lemma fvalues_invWeightedAvg_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m : ℕ} [NeZero m]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {μ : ℝ} (hμ : 0 < μ) (hf : StrongConvexOn Set.univ μ f)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hg_meas : Measurable g)
    (hg_sub : ∀ z, g z ∈ subdiff f z) {a : Fin m → EuclideanSpace ℝ (Fin n)} (ha : ∀ i, a i ≠ 0)
    {b : Fin m → ℝ} {ℱ : Filtration ℕ mΩ} {x₁ : Ω → EuclideanSpace ℝ (Fin n)}
    {idx : ℕ → Ω → Fin m} {P : Measure Ω} [IsProbabilityMeasure P]
    (hsamp : IsUniformConstraintSampling ℱ x₁ idx P) {γ δ s extraG : ℕ → ℝ}
    (hγ_nn : ∀ k, 1 ≤ k → 0 ≤ γ k) (hδ : ∀ k, 1 ≤ k → 0 < δ k)
    (hs : ∀ k, 1 ≤ k → s k = 2 / (μ * (k : ℝ)))
    (hxk_L2 : ∀ k, MemLp (randIncrementalIter g γ δ s a b x₁ idx k) 2 P)
    (hfk_int : ∀ k, 1 ≤ k → Integrable (fun ω ↦ f (randIncrementalIter g γ δ s a b x₁ idx k ω)) P)
    (hgn : ∀ k, 1 ≤ k →
      Integrable (fun ω ↦ (‖g (randIncrementalIter g γ δ s a b x₁ idx k ω)‖ + γ k) ^ 2) P ∧
        ∫ ω, (‖g (randIncrementalIter g γ δ s a b x₁ idx k ω)‖ + γ k) ^ 2 ∂P ≤ extraG k)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : xStar ∈ optimalSet f (feasibleSet a b))
    {t : ℕ} (ht : 1 ≤ t) :
    let x := randIncrementalIter g γ δ s a b x₁ idx
    ∫ ω, f (invWeightedAvg s (fun k ↦ x k ω) t) ∂P - optimalValue f (feasibleSet a b) ≤
      ((strongStepSeq μ 0)⁻¹ ^ 2 * ∫ ω, ‖x₁ ω - xStar‖ ^ 2 ∂P +
        ∑ k ∈ Finset.Icc 1 t, (((s k)⁻¹ * γ k * δ k) / (2 * minConstraintNorm a) + extraG k)) /
        (2 * invWeightSum s t) := by
  intro x
  have hconv : ConvexOn ℝ Set.univ f := strongConvexOn_convexOn_univ hf hμ.le
  have hs_strong : ∀ k, 1 ≤ k → s k = strongStepSeq μ k := fun k hk ↦ by
    rw [hs k hk, strongStepSeq_of_one_le μ hk]
  have hs_pos : ∀ k, 1 ≤ k → 0 < s k := fun k hk ↦ hs_strong k hk ▸ strongStepSeq_pos hμ k
  have hxk_int : ∀ k, Integrable (x k) P := fun k ↦ (hxk_L2 k).integrable one_le_two
  have hxStar_mem : xStar ∈ feasibleSet a b := (mem_optimalSet_iff.mp hxStar).1
  have hne : (feasibleSet a b).Nonempty := ⟨xStar, hxStar_mem⟩
  let u : ℕ → ℝ := fun k ↦ (strongStepSeq μ (k - 1))⁻¹ ^ 2 * ∫ ω, ‖x k ω - xStar‖ ^ 2 ∂P
  let noise : ℕ → ℝ := fun k ↦ ((s k)⁻¹ * γ k * δ k) / (2 * minConstraintNorm a) + extraG k
  have hstep : ∀ k, 1 ≤ k → 2 * (s k)⁻¹ * (∫ ω, f (x k ω) ∂P - f xStar) ≤
      (u k - u (k + 1)) + noise k := fun k hk ↦ by
    have hexp := expected_basic_iter_le hf hμ.le hg_meas hg_sub hγ_nn hδ
      (fun j hj ↦ (hs_pos j hj).le) ha hne (Optimization.hoffmanConst_pos a)
      (hoffman_feasibleSet hne) hsamp hk (hxk_L2 k) (hxk_L2 (k + 1)) (hfk_int k hk)
      (hgn k hk).1 (y := fun _ ↦ xStar) (fun _ ↦ hxStar_mem) (memLp_const xStar)
      (integrable_const (f xStar))
    rw [integral_sub (integrable_const (f xStar)) (hfk_int k hk)] at hexp
    simp only [integral_const, probReal_univ, one_smul] at hexp
    have hdist_nn : 0 ≤ (2 * s k * γ k / ((m : ℝ) * Optimization.hoffmanConst a)) *
        ∫ ω, Metric.infDist (x k ω) (feasibleSet a b) ∂P :=
      mul_nonneg (by
        have := hs_pos k hk; have := hγ_nn k hk; have := Optimization.hoffmanConst_pos a
        positivity) (integral_nonneg fun _ ↦ Metric.infDist_nonneg)
    have hsk_pos : 0 < s k := hs_pos k hk
    have hmul := mul_le_mul_of_nonneg_left hexp (by positivity : 0 ≤ (s k)⁻¹ ^ 2)
    change (s k)⁻¹ ^ 2 * ∫ ω, ‖x (k + 1) ω - xStar‖ ^ 2 ∂P ≤
      (s k)⁻¹ ^ 2 * ((1 - μ * s k) * ∫ ω, ‖x k ω - xStar‖ ^ 2 ∂P +
        2 * s k * (f xStar - ∫ ω, f (x k ω) ∂P) +
        (s k * γ k * δ k) / (2 * minConstraintNorm a) -
        (2 * s k * γ k / ((m : ℝ) * Optimization.hoffmanConst a)) *
          ∫ ω, Metric.infDist (x k ω) (feasibleSet a b) ∂P +
        (s k) ^ 2 * ∫ ω, (‖g (x k ω)‖ + γ k) ^ 2 ∂P) at hmul
    have htel : (s k)⁻¹ ^ 2 * ((1 - μ * s k) * ∫ ω, ‖x k ω - xStar‖ ^ 2 ∂P) ≤ u k := by
      dsimp [u]; rw [← mul_assoc, hs_strong k hk]
      exact mul_le_mul_of_nonneg_right (inv_sq_strongStepSeq_mul_one_sub_le hμ hk)
        (integral_nonneg fun _ ↦ sq_nonneg _)
    have hgn_s : (s k)⁻¹ ^ 2 * ((s k) ^ 2 * ∫ ω, (‖g (x k ω)‖ + γ k) ^ 2 ∂P) ≤ extraG k := by
      rw [← mul_assoc, show (s k)⁻¹ ^ 2 * (s k) ^ 2 = 1 by field_simp [hsk_pos.ne'], one_mul]
      exact (hgn k hk).2
    have hdist_s : 0 ≤ (s k)⁻¹ ^ 2 * ((2 * s k * γ k / ((m : ℝ) * Optimization.hoffmanConst a)) *
        ∫ ω, Metric.infDist (x k ω) (feasibleSet a b) ∂P) :=
      mul_nonneg (sq_nonneg _) hdist_nn
    have halg2 : (s k)⁻¹ ^ 2 * (2 * s k * (f xStar - ∫ ω, f (x k ω) ∂P)) =
        -2 * (s k)⁻¹ * (∫ ω, f (x k ω) ∂P - f xStar) := by field_simp [hsk_pos.ne']; ring
    have halg3 : (s k)⁻¹ ^ 2 * ((s k * γ k * δ k) / (2 * minConstraintNorm a)) =
        ((s k)⁻¹ * γ k * δ k) / (2 * minConstraintNorm a) := by field_simp [hsk_pos.ne']
    have hu_next : u (k + 1) = (s k)⁻¹ ^ 2 * ∫ ω, ‖x (k + 1) ω - xStar‖ ^ 2 ∂P := by
      change (strongStepSeq μ (k + 1 - 1))⁻¹ ^ 2 * ∫ ω, ‖x (k + 1) ω - xStar‖ ^ 2 ∂P = _
      rw [Nat.add_sub_cancel, hs_strong k hk]
    rw [mul_add, mul_sub, mul_add, mul_add, halg2, halg3] at hmul
    dsimp [noise]; linarith
  have hsum := Finset.sum_le_sum (s := Finset.Icc 1 t) fun k hk ↦ hstep k (Finset.mem_Icc.mp hk).1
  rw [Finset.sum_add_distrib, sum_Icc_sub u ht] at hsum
  have hj := integral_mono (integrable_obj_invWeightedAvg hconv hs_pos (fun k _ ↦ hxk_int k)
      hfk_int ht)
    ((integrable_finsetSum (Finset.Icc 1 t) fun k hk ↦
      (hfk_int k (Finset.mem_Icc.mp hk).1).const_mul (s k)⁻¹).const_mul (invWeightSum s t)⁻¹)
    fun ω ↦ convexOn_invWeightedAvg_le hconv hs_pos ht (fun k ↦ x k ω)
  rw [integral_const_mul, integral_finsetSum_real _ fun k hk ↦
    (hfk_int k (Finset.mem_Icc.mp hk).1).const_mul (s k)⁻¹] at hj
  have hSt_pos : 0 < invWeightSum s t := invWeightSum_pos hs_pos ht
  have hsum_f : ∑ k ∈ Finset.Icc 1 t, ∫ ω, (s k)⁻¹ * f (x k ω) ∂P =
      ∑ k ∈ Finset.Icc 1 t, (s k)⁻¹ * ∫ ω, f (x k ω) ∂P :=
    Finset.sum_congr rfl fun k _ ↦ integral_const_mul (s k)⁻¹ (fun ω ↦ f (x k ω))
  have hj' : ∫ ω, f (invWeightedAvg s (fun k ↦ x k ω) t) ∂P ≤
      (invWeightSum s t)⁻¹ * ∑ k ∈ Finset.Icc 1 t, (s k)⁻¹ * ∫ ω, f (x k ω) ∂P := by
    simpa only [x, hsum_f] using hj
  have hmul_j := mul_le_mul_of_nonneg_left hj' (by positivity : 0 ≤ 2 * invWeightSum s t)
  have hmul_eq : 2 * invWeightSum s t * ((invWeightSum s t)⁻¹ *
      ∑ k ∈ Finset.Icc 1 t, (s k)⁻¹ * ∫ ω, f (x k ω) ∂P) =
      (∑ k ∈ Finset.Icc 1 t, 2 * (s k)⁻¹ * (∫ ω, f (x k ω) ∂P - f xStar)) +
        2 * invWeightSum s t * f xStar := by
    calc 2 * invWeightSum s t * ((invWeightSum s t)⁻¹ *
          ∑ k ∈ Finset.Icc 1 t, (s k)⁻¹ * ∫ ω, f (x k ω) ∂P)
      _ = 2 * (invWeightSum s t * (invWeightSum s t)⁻¹) *
            ∑ k ∈ Finset.Icc 1 t, (s k)⁻¹ * ∫ ω, f (x k ω) ∂P := by ring
      _ = ∑ k ∈ Finset.Icc 1 t, 2 * ((s k)⁻¹ * ∫ ω, f (x k ω) ∂P) := by
          rw [mul_inv_cancel₀ hSt_pos.ne', mul_one, Finset.mul_sum]
      _ = _ := by
          simp_rw [show ∀ k, 2 * ((s k)⁻¹ * ∫ ω, f (x k ω) ∂P) =
              2 * (s k)⁻¹ * (∫ ω, f (x k ω) ∂P - f xStar) + 2 * f xStar * (s k)⁻¹
            from fun _ ↦ by ring,
            Finset.sum_add_distrib, ← Finset.mul_sum, ← invWeightSum_apply]
          ring
  rw [hmul_eq] at hmul_j
  have hut : 0 ≤ u (t + 1) := mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hu1 : u 1 = (strongStepSeq μ 0)⁻¹ ^ 2 * ∫ ω, ‖x₁ ω - xStar‖ ^ 2 ∂P := by
    dsimp [u, x]; simp only [randIncrementalIter_one]
  rw [optimalValue_eq_of_mem_optimalSet hxStar,
    le_div_iff₀ (by positivity : 0 < 2 * invWeightSum s t)]
  dsimp [noise] at hsum; linarith

private lemma infDist_invWeightedAvg_le_of_proj_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {n m : ℕ} [NeZero m] {f : EuclideanSpace ℝ (Fin n) → ℝ} {μ β Mlin : ℝ}
    (hμ : 0 < μ) (hf : StrongConvexOn Set.univ μ f) (hβ_pos : 0 < β)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hg_meas : Measurable g)
    (hg_sub : ∀ z, g z ∈ subdiff f z) {a : Fin m → EuclideanSpace ℝ (Fin n)} (ha : ∀ i, a i ≠ 0)
    {b : Fin m → ℝ} (hne : (feasibleSet a b).Nonempty)
    (hβ : ∀ z, Metric.infDist z (feasibleSet a b) ≤
      β * ∑ i : Fin m, Metric.infDist z (constraintSet a b i))
    {ℱ : Filtration ℕ mΩ} {x₁ : Ω → EuclideanSpace ℝ (Fin n)} {idx : ℕ → Ω → Fin m}
    {P : Measure Ω} [IsProbabilityMeasure P] (hsamp : IsUniformConstraintSampling ℱ x₁ idx P)
    {γ δ s extraF extraG : ℕ → ℝ} (hγ_nn : ∀ k, 1 ≤ k → 0 ≤ γ k) (hδ : ∀ k, 1 ≤ k → 0 < δ k)
    (hs : ∀ k, 1 ≤ k → s k = 2 / (μ * (k : ℝ)))
    (hxk_L2 : ∀ k, MemLp (randIncrementalIter g γ δ s a b x₁ idx k) 2 P)
    (hfk_int : ∀ k, 1 ≤ k → Integrable (fun ω ↦ f (randIncrementalIter g γ δ s a b x₁ idx k ω)) P)
    (hfy_int : ∀ k, 1 ≤ k → Integrable
      (fun ω ↦ f (euclideanProj (feasibleSet a b) (randIncrementalIter g γ δ s a b x₁ idx k ω))) P)
    {k₁ t : ℕ} (hk₁ : 1 ≤ k₁) (ht : k₁ ≤ t) (hγ_pos : ∀ k, k₁ ≤ k → 0 < γ k)
    (hγ_mono : ∀ k, k₁ ≤ k → γ k ≤ γ (k + 1))
    (hγ_ge : ∀ k, k₁ ≤ k → 2 * (m : ℝ) * β * Mlin ≤ γ k)
    (hf_proj : ∀ k, k₁ ≤ k →
      ∫ ω, (f (euclideanProj (feasibleSet a b) (randIncrementalIter g γ δ s a b x₁ idx k ω)) -
        f (randIncrementalIter g γ δ s a b x₁ idx k ω)) ∂P ≤
        Mlin * ∫ ω, Metric.infDist (randIncrementalIter g γ δ s a b x₁ idx k ω)
          (feasibleSet a b) ∂P + extraF k)
    (hgn : ∀ k, k₁ ≤ k →
      Integrable (fun ω ↦ (‖g (randIncrementalIter g γ δ s a b x₁ idx k ω)‖ + γ k) ^ 2) P ∧
        ∫ ω, (‖g (randIncrementalIter g γ δ s a b x₁ idx k ω)‖ + γ k) ^ 2 ∂P ≤ extraG k) :
    let x := randIncrementalIter g γ δ s a b x₁ idx
    let X := feasibleSet a b
    let noise := fun k ↦ 2 * (s k)⁻¹ * extraF k +
      ((s k)⁻¹ * γ k * δ k) / (2 * minConstraintNorm a) + extraG k
    ∫ ω, Metric.infDist (invWeightedAvg s (fun k ↦ x k ω) t) X ∂P ≤
      (invWeightSum s k₁ / invWeightSum s t) *
        ∫ ω, Metric.infDist (invWeightedAvg s (fun k ↦ x k ω) k₁) X ∂P +
      ((m : ℝ) * β * (γ k₁)⁻¹ * (strongStepSeq μ (k₁ - 1))⁻¹ ^ 2 / invWeightSum s t) *
        ∫ ω, (Metric.infDist (x k₁ ω) X) ^ 2 ∂P +
      ((m : ℝ) * β * ∑ k ∈ Finset.Icc k₁ t, (γ k)⁻¹ * noise k) / invWeightSum s t := by
  intro x X noise
  have hcl : IsClosed X := isClosed_feasibleSet a b
  have hXconv : Convex ℝ X := convex_feasibleSet a b
  have hmβ_pos : 0 < (m : ℝ) * β := mul_pos (Nat.cast_pos.mpr (NeZero.pos m)) hβ_pos
  have hs_strong : ∀ k, 1 ≤ k → s k = strongStepSeq μ k := fun k hk ↦ by
    rw [hs k hk, strongStepSeq_of_one_le μ hk]
  have hs_pos : ∀ k, 1 ≤ k → 0 < s k := fun k hk ↦ hs_strong k hk ▸ strongStepSeq_pos hμ k
  have hxk_int : ∀ k, Integrable (x k) P := fun k ↦ (hxk_L2 k).integrable one_le_two
  set d1 : ℕ → ℝ := fun k ↦ ∫ ω, Metric.infDist (x k ω) X ∂P
  set d2 : ℕ → ℝ := fun k ↦ ∫ ω, (Metric.infDist (x k ω) X) ^ 2 ∂P
  let v : ℕ → ℝ := fun k ↦ (γ k)⁻¹ * (strongStepSeq μ (k - 1))⁻¹ ^ 2 * d2 k
  have hstep_div : ∀ k, k₁ ≤ k →
      ((s k)⁻¹ * d1 k) / ((m : ℝ) * β) ≤ (v k - v (k + 1)) + (γ k)⁻¹ * noise k := by
    intro k hk
    have hk1 : 1 ≤ k := hk₁.trans hk
    let y : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ euclideanProj X (x k ω)
    have hy_L2 : MemLp y 2 P := memLp_two_euclideanProj X (hxk_L2 k)
    have hexp := expected_basic_iter_le hf hμ.le hg_meas hg_sub hγ_nn hδ
      (fun j hj ↦ (hs_pos j hj).le) ha hne hβ_pos hβ hsamp hk1 (hxk_L2 k) (hxk_L2 (k + 1))
      (hfk_int k hk1) (hgn k hk).1 (fun ω ↦ euclideanProj_mem hne hcl hXconv (x k ω))
      hy_L2 (hfy_int k hk1)
    have hd_next : d2 (k + 1) ≤ ∫ ω, ‖x (k + 1) ω - y ω‖ ^ 2 ∂P :=
      integral_mono (integrable_sq_infDist hne (hxk_L2 (k + 1)))
        (((hxk_L2 (k + 1)).sub hy_L2).norm.integrable_sq) fun ω ↦ pow_le_pow_left₀
          Metric.infDist_nonneg (by simpa [dist_eq_norm] using
            Metric.infDist_le_dist_of_mem (euclideanProj_mem hne hcl hXconv (x k ω))) 2
    have hd_cur : ∫ ω, ‖x k ω - y ω‖ ^ 2 ∂P = d2 k :=
      integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
        dsimp [y]; rw [norm_sub_euclideanProj_eq_infDist hne hcl hXconv (x k ω)])
    have hsk_pos : 0 < s k := hs_pos k hk1
    change ∫ ω, ‖x (k + 1) ω - y ω‖ ^ 2 ∂P ≤ _ at hexp; rw [hd_cur] at hexp
    have hcomb : d2 (k + 1) ≤ (1 - μ * s k) * d2 k + 2 * s k * (Mlin * d1 k + extraF k) +
        (s k * γ k * δ k) / (2 * minConstraintNorm a) -
        (2 * s k * γ k / ((m : ℝ) * β)) * d1 k + (s k) ^ 2 * extraG k := by
      linarith [mul_le_mul_of_nonneg_left (hf_proj k hk) (by positivity : 0 ≤ 2 * s k),
        mul_le_mul_of_nonneg_left (hgn k hk).2 (sq_nonneg (s k))]
    have hmul := mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ (s k)⁻¹ ^ 2)
    have htel : (s k)⁻¹ ^ 2 * ((1 - μ * s k) * d2 k) ≤ (strongStepSeq μ (k - 1))⁻¹ ^ 2 * d2 k := by
      rw [← mul_assoc, hs_strong k hk1]
      exact mul_le_mul_of_nonneg_right (inv_sq_strongStepSeq_mul_one_sub_le hμ hk1)
        (integral_nonneg fun _ ↦ sq_nonneg _)
    have halg : (s k)⁻¹ ^ 2 * (2 * s k * (Mlin * d1 k + extraF k) +
        (s k * γ k * δ k) / (2 * minConstraintNorm a) -
        (2 * s k * γ k / ((m : ℝ) * β)) * d1 k + (s k) ^ 2 * extraG k) =
        -2 * (s k)⁻¹ * (γ k / ((m : ℝ) * β) - Mlin) * d1 k + noise k := by
      dsimp [noise]; field_simp [hsk_pos.ne']; ring
    have hγk_pos : 0 < γ k := hγ_pos k hk
    have hcoef : γ k / (2 * ((m : ℝ) * β)) ≤ γ k / ((m : ℝ) * β) - Mlin := by
      have hm_le : Mlin ≤ γ k / (2 * ((m : ℝ) * β)) :=
        (le_div_iff₀ (by positivity)).mpr (by linarith [hγ_ge k hk])
      linarith [show γ k / ((m : ℝ) * β) = 2 * (γ k / (2 * ((m : ℝ) * β))) by ring]
    have h2 : ((s k)⁻¹ * γ k / ((m : ℝ) * β)) * d1 k ≤
        2 * (s k)⁻¹ * (γ k / ((m : ℝ) * β) - Mlin) * d1 k := by
      simpa [show 2 * (s k)⁻¹ * (γ k / (2 * ((m : ℝ) * β))) = (s k)⁻¹ * γ k / ((m : ℝ) * β) by
        ring] using mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hcoef (by positivity : 0 ≤ 2 * (s k)⁻¹))
          (integral_nonneg fun _ ↦ Metric.infDist_nonneg)
    have h3 : (strongStepSeq μ k)⁻¹ ^ 2 * d2 (k + 1) ≤
        (strongStepSeq μ (k - 1))⁻¹ ^ 2 * d2 k -
          ((s k)⁻¹ * γ k / ((m : ℝ) * β)) * d1 k + noise k := by
      rw [← hs_strong k hk1]; linarith
    have hmul_inv := mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr hγk_pos.le)
    have hdrop : (γ (k + 1))⁻¹ * ((strongStepSeq μ k)⁻¹ ^ 2 * d2 (k + 1)) ≤
        (γ k)⁻¹ * ((strongStepSeq μ k)⁻¹ ^ 2 * d2 (k + 1)) :=
      mul_le_mul_of_nonneg_right (inv_anti₀ hγk_pos (hγ_mono k hk))
        (mul_nonneg (sq_nonneg (strongStepSeq μ k)⁻¹) (integral_nonneg fun _ ↦ sq_nonneg _))
    have hid : (γ k)⁻¹ * (((s k)⁻¹ * γ k / ((m : ℝ) * β)) * d1 k) =
        ((s k)⁻¹ * d1 k) / ((m : ℝ) * β) := by field_simp [hγk_pos.ne', hmβ_pos.ne']
    have hv_next : v (k + 1) = (γ (k + 1))⁻¹ * (strongStepSeq μ k)⁻¹ ^ 2 * d2 (k + 1) := by
      change (γ (k + 1))⁻¹ * (strongStepSeq μ (k + 1 - 1))⁻¹ ^ 2 * d2 (k + 1) = _
      rw [Nat.add_sub_cancel]
    have hv_k : v k = (γ k)⁻¹ * (strongStepSeq μ (k - 1))⁻¹ ^ 2 * d2 k := rfl
    rw [mul_add, mul_sub] at hmul_inv
    rw [hid] at hmul_inv
    have hmul_assoc : (γ (k + 1))⁻¹ * (strongStepSeq μ k)⁻¹ ^ 2 * d2 (k + 1) =
        (γ (k + 1))⁻¹ * ((strongStepSeq μ k)⁻¹ ^ 2 * d2 (k + 1)) := by ring
    have hmul_assoc_k : (γ k)⁻¹ * (strongStepSeq μ (k - 1))⁻¹ ^ 2 * d2 k =
        (γ k)⁻¹ * ((strongStepSeq μ (k - 1))⁻¹ ^ 2 * d2 k) := by ring
    linarith
  have h1 := Finset.sum_le_sum (s := Finset.Icc k₁ t) fun k hk ↦
    hstep_div k (Finset.mem_Icc.mp hk).1
  rw [← Finset.sum_div, Finset.sum_add_distrib, sum_Icc_sub v ht, div_le_iff₀ hmβ_pos] at h1
  have hvt_nn : 0 ≤ v (t + 1) := mul_nonneg
    (mul_nonneg (inv_nonneg.mpr (hγ_pos (t + 1) (by omega)).le) (sq_nonneg _))
    (integral_nonneg fun _ ↦ sq_nonneg _)
  have hsub_eq : ∑ k ∈ Finset.Icc (k₁ + 1) t, (s k)⁻¹ * d1 k ≤
      ∑ k ∈ Finset.Icc k₁ t, (s k)⁻¹ * d1 k :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun k hk ↦ Finset.mem_Icc.mpr ⟨by linarith [(Finset.mem_Icc.mp hk).1],
        (Finset.mem_Icc.mp hk).2⟩) fun k hk _ ↦
          mul_nonneg (inv_nonneg.mpr (hs_pos k (hk₁.trans (Finset.mem_Icc.mp hk).1)).le)
            (integral_nonneg fun _ ↦ Metric.infDist_nonneg)
  have hsub_sum : ∑ k ∈ Finset.Icc (k₁ + 1) t, (s k)⁻¹ * d1 k ≤
      (m : ℝ) * β * v k₁ + (m : ℝ) * β * ∑ k ∈ Finset.Icc k₁ t, (γ k)⁻¹ * noise k := by
    have h1' : ∑ k ∈ Finset.Icc k₁ t, (s k)⁻¹ * d1 k ≤
        (m : ℝ) * β * v k₁ + (m : ℝ) * β * ∑ k ∈ Finset.Icc k₁ t, (γ k)⁻¹ * noise k := by
      have hm_nn : 0 ≤ (m : ℝ) * β * v (t + 1) := mul_nonneg hmβ_pos.le hvt_nn
      linarith
    exact hsub_eq.trans h1'
  have hxAv (r : ℕ) := integrable_infDist hne (integrable_invWeightedAvg s (fun k _ ↦ hxk_int k) r)
  have htail := integrable_finsetSum (Finset.Icc (k₁ + 1) t) fun k _ ↦
    (integrable_infDist hne (hxk_int k)).const_mul (s k)⁻¹
  have hint := integral_mono ((hxAv t).const_mul (invWeightSum s t))
    (((hxAv k₁).const_mul (invWeightSum s k₁)).add htail)
    fun ω ↦ invWeightSum_mul_convexOn_invWeightedAvg_le_split (convexOn_infDist hXconv)
      hs_pos hk₁ ht (fun k ↦ x k ω)
  dsimp only [Pi.add_apply] at hint
  rw [integral_const_mul, integral_add ((hxAv k₁).const_mul _) htail, integral_const_mul,
    integral_finsetSum_real _ fun k _ ↦ (integrable_infDist hne (hxk_int k)).const_mul _] at hint
  have htail_eq : ∑ k ∈ Finset.Icc (k₁ + 1) t,
        ∫ ω, (s k)⁻¹ * Metric.infDist (x k ω) X ∂P =
      ∑ k ∈ Finset.Icc (k₁ + 1) t, (s k)⁻¹ * d1 k :=
    Finset.sum_congr rfl fun k _ ↦ integral_const_mul (s k)⁻¹ (fun ω ↦ Metric.infDist (x k ω) X)
  have hsp : invWeightSum s t * ∫ ω, Metric.infDist (invWeightedAvg s (fun k ↦ x k ω) t) X ∂P ≤
      invWeightSum s k₁ * ∫ ω, Metric.infDist (invWeightedAvg s (fun k ↦ x k ω) k₁) X ∂P +
        ((m : ℝ) * β * v k₁ + (m : ℝ) * β * ∑ k ∈ Finset.Icc k₁ t, (γ k)⁻¹ * noise k) :=
    (hint.trans_eq (by rw [htail_eq])).trans (add_le_add le_rfl hsub_sum)
  have hSt_pos : 0 < invWeightSum s t := invWeightSum_pos hs_pos (hk₁.trans ht)
  have hmul := mul_le_mul_of_nonneg_left hsp (inv_nonneg.mpr hSt_pos.le)
  rw [inv_mul_cancel_left₀ hSt_pos.ne'] at hmul
  dsimp [v, d2] at hmul; exact hmul.trans_eq (by ring)

theorem strongConvexOn_one_half_norm_sub_sq {n : ℕ} (z₀ : EuclideanSpace ℝ (Fin n)) :
    StrongConvexOn Set.univ 1 (fun z ↦ (1 / 2 : ℝ) * ‖z - z₀‖ ^ 2) ∧
      ∀ z, subdiff (fun y ↦ (1 / 2 : ℝ) * ‖y - z₀‖ ^ 2) z = {z - z₀} := by
  have hident : ∀ u v : EuclideanSpace ℝ (Fin n),
      (1 / 2 : ℝ) * ‖v - z₀‖ ^ 2 + ⟪v - z₀, u - v⟫_ℝ + (1 / 2 : ℝ) * ‖u - v‖ ^ 2 =
        (1 / 2 : ℝ) * ‖u - z₀‖ ^ 2 := fun u v ↦ by
    rw [show u - z₀ = (v - z₀) + (u - v) by abel, norm_add_sq_real]; ring
  refine ⟨⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩, fun z ↦ ?_⟩
  · have hcomb : (a • x + b • y) - z₀ = a • (x - z₀) + b • (y - z₀) := by
      calc (a • x + b • y) - z₀ = (a • x + b • y) - (a + b) • z₀ := by rw [hab, one_smul]
        _ = a • (x - z₀) + b • (y - z₀) := by rw [add_smul, smul_sub, smul_sub]; abel
    have h1 : ‖a • (x - z₀) + b • (y - z₀)‖ ^ 2 =
        a ^ 2 * ‖x - z₀‖ ^ 2 + 2 * a * b * ⟪x - z₀, y - z₀⟫_ℝ + b ^ 2 * ‖y - z₀‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
        real_inner_smul_left, real_inner_smul_right]; ring
    have h2 : ‖x - y‖ ^ 2 = ‖x - z₀‖ ^ 2 - 2 * ⟪x - z₀, y - z₀⟫_ℝ + ‖y - z₀‖ ^ 2 := by
      rw [show x - y = (x - z₀) - (y - z₀) by abel, norm_sub_sq_real]
    simp only [smul_eq_mul]; rw [hcomb, h1, h2]
    have ha2 : a ^ 2 = a - a * b := by linear_combination a * hab
    have hb2 : b ^ 2 = b - a * b := by linear_combination b * hab
    rw [ha2, hb2]; ring_nf; linarith
  · ext g; rw [Set.mem_singleton_iff, mem_subdiff_iff]
    refine ⟨fun hg ↦ ?_, fun hgz y ↦ by rw [hgz]; linarith [hident y z, sq_nonneg ‖y - z‖]⟩
    let w := g - (z - z₀)
    have h1 := hg (z + w); have h2 := hident (z + w) z; rw [add_sub_cancel_left] at h1 h2
    have h3 : ⟪w, w⟫_ℝ ≤ (1 / 2 : ℝ) * ‖w‖ ^ 2 := by dsimp [w]; rw [inner_sub_left]; linarith
    rw [real_inner_self_eq_norm_sq] at h3
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm (by linarith) (sq_nonneg ‖w‖))))

/-- Preliminary expected objective-value bound for the $s^{-1}$-weighted iterate averages
$\bar{x}_t^{\mathrm{av}}$ of a $\mu$-strongly convex function ($\mu > 0$) under verbatim stepsize
$s_k = 2 / (\mu k)$ ($s_0 = 2 / \mu$), $\gamma_k > 0$, $\delta_k > 0$, and `BoundedIterSubgrad`. -/
theorem lem_prel_est_strong_fvalues {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m : ℕ} [NeZero m]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {μ : ℝ} (hμ : 0 < μ) (hf : StrongConvexOn Set.univ μ f)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_meas : Measurable g) (hg_sub : ∀ z, g z ∈ subdiff f z)
    {a : Fin m → EuclideanSpace ℝ (Fin n)} (ha : ∀ i, a i ≠ 0) {b : Fin m → ℝ}
    {ℱ : Filtration ℕ mΩ} {x₁ : Ω → EuclideanSpace ℝ (Fin n)} {idx : ℕ → Ω → Fin m}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hsamp : IsUniformConstraintSampling ℱ x₁ idx P) (hx₁_L2 : MemLp x₁ 2 P)
    {γ δ s : ℕ → ℝ} (hs0 : s 0 = 2 / μ) (hs : ∀ k, 1 ≤ k → s k = 2 / (μ * (k : ℝ)))
    (hγ : ∀ k, 1 ≤ k → 0 < γ k) (hδ : ∀ k, 1 ≤ k → 0 < δ k)
    {M : ℝ} (hbdd : BoundedIterSubgrad g (feasibleSet a b)
      (randIncrementalIter g γ δ s a b x₁ idx) M P) {t : ℕ} (ht : 1 ≤ t)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : xStar ∈ optimalSet f (feasibleSet a b)) :
    let x := randIncrementalIter g γ δ s a b x₁ idx
    ∫ ω, f (invWeightedAvg s (fun k ↦ x k ω) t) ∂P - optimalValue f (feasibleSet a b) ≤
      ((s 0)⁻¹ ^ 2 * ∫ ω, ‖x₁ ω - xStar‖ ^ 2 ∂P) / (2 * invWeightSum s t) +
        (∑ k ∈ Finset.Icc 1 t, strongRateNoise a M γ δ s k) / (2 * invWeightSum s t) := by
  intro x
  have hconv : ConvexOn ℝ Set.univ f := strongConvexOn_convexOn_univ hf hμ.le
  rcases boundedIterSubgrad_iff.mp hbdd with ⟨hM_pos, hbdd_k⟩
  have hxk_L2 : ∀ k, MemLp (x k) 2 P :=
    memLp_two_randIncrementalIter_of_ae_norm_le hg_meas hM_pos.le (fun j hj ↦ (hγ j hj).le)
      (fun j hj ↦ (hδ j hj).le) a b hsamp hx₁_L2 (fun j hj ↦ (hbdd_k j hj).mono fun _ h ↦ h.1)
  have hfk_int : ∀ k, 1 ≤ k → Integrable (fun ω ↦ f (x k ω)) P := fun k hk ↦
    integrable_obj_of_subgrad_bound hconv hg_sub (hxk_L2 k) le_rfl hM_pos.le
      ((hbdd_k k hk).mono fun _ h ↦ by linarith [h.1])
  have hadp := stronglyAdapted_randIncrementalIter hg_meas γ δ s a b hsamp
  refine (fvalues_invWeightedAvg_le hμ hf hg_meas hg_sub ha hsamp (fun k hk ↦ (hγ k hk).le)
    hδ hs hxk_L2 hfk_int (extraG := fun k ↦ 2 * (M ^ 2 + (γ k) ^ 2)) (fun k hk ↦ by
      have hbnd : ∀ᵐ ω ∂P, (‖g (x k ω)‖ + γ k) ^ 2 ≤ 2 * (M ^ 2 + (γ k) ^ 2) := by
        filter_upwards [hbdd_k k hk] with ω hω
        have h1 := pow_le_pow_left₀ (by linarith [norm_nonneg (g (x k ω)), hγ k hk])
          (by linarith [hω.1] : ‖g (x k ω)‖ + γ k ≤ M + γ k) 2
        nlinarith [sq_nonneg (M - γ k)]
      have hg_ae : AEStronglyMeasurable (fun ω ↦ (‖g (x k ω)‖ + γ k) ^ 2) P :=
        ((((hg_meas.comp ((hadp k).mono (ℱ.le k)).measurable).stronglyMeasurable).norm.add_const
          (γ k)).pow 2).aestronglyMeasurable
      have hint : Integrable (fun ω ↦ (‖g (x k ω)‖ + γ k) ^ 2) P :=
        (integrable_const _).mono' hg_ae
          (hbnd.mono fun _ h ↦ by rwa [Real.norm_of_nonneg (sq_nonneg _)])
      have hm := integral_mono_ae hint (integrable_const (2 * (M ^ 2 + (γ k) ^ 2))) hbnd
      simp only [integral_const, probReal_univ, one_smul] at hm
      exact ⟨hint, hm⟩) hxStar ht).trans_eq ?_
  rw [← add_div, strongStepSeq_zero, ← hs0]
  congr 2; exact Finset.sum_congr rfl fun k _ ↦ by rw [strongRateNoise_apply]; ring

/-- Preliminary expected feasibility-distance bound for the $s^{-1}$-weighted iterate averages
$\bar{x}_t^{\mathrm{av}}$ of a $\mu$-strongly convex function ($\mu > 0$) under stepsize
$s_k = 2 / (\mu k)$ ($s_0 = 2 / \mu$), `BoundedIterSubgrad`, and monotone diverging penalty
sequence $\gamma_k \uparrow \infty$. -/
theorem lem_prel_est_strong_infDist {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m : ℕ} [NeZero m]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {μ : ℝ} (hμ : 0 < μ) (hf : StrongConvexOn Set.univ μ f)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_meas : Measurable g) (hg_sub : ∀ z, g z ∈ subdiff f z)
    {a : Fin m → EuclideanSpace ℝ (Fin n)} (ha : ∀ i, a i ≠ 0) {b : Fin m → ℝ}
    (hne : (feasibleSet a b).Nonempty) {β : ℝ} (hβ_pos : 0 < β)
    (hβ : ∀ z, Metric.infDist z (feasibleSet a b) ≤
      β * ∑ i : Fin m, Metric.infDist z (constraintSet a b i))
    {ℱ : Filtration ℕ mΩ} {x₁ : Ω → EuclideanSpace ℝ (Fin n)} {idx : ℕ → Ω → Fin m}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hsamp : IsUniformConstraintSampling ℱ x₁ idx P) (hx₁_L2 : MemLp x₁ 2 P)
    {γ δ s : ℕ → ℝ} (hs0 : s 0 = 2 / μ) (hs : ∀ k, 1 ≤ k → s k = 2 / (μ * (k : ℝ)))
    (hγ : ∀ k, 1 ≤ k → 0 < γ k) (hδ : ∀ k, 1 ≤ k → 0 < δ k)
    (hγ_mono : ∀ k, 1 ≤ k → γ k ≤ γ (k + 1)) (hγ_top : Tendsto γ atTop atTop)
    {M : ℝ} (hbdd : BoundedIterSubgrad g (feasibleSet a b)
      (randIncrementalIter g γ δ s a b x₁ idx) M P) :
    let x := randIncrementalIter g γ δ s a b x₁ idx
    let X := feasibleSet a b
    ∃ k₁ : ℕ, 1 ≤ k₁ ∧ ∀ t : ℕ, k₁ ≤ t →
      ∫ ω, Metric.infDist (invWeightedAvg s (fun k ↦ x k ω) t) X ∂P ≤
        (invWeightSum s k₁ / invWeightSum s t) *
          ∫ ω, Metric.infDist (invWeightedAvg s (fun k ↦ x k ω) k₁) X ∂P +
        ((m : ℝ) * β * (γ k₁)⁻¹ * (s (k₁ - 1))⁻¹ ^ 2 / invWeightSum s t) *
          ∫ ω, (Metric.infDist (x k₁ ω) X) ^ 2 ∂P +
        ((m : ℝ) * β * ∑ k ∈ Finset.Icc k₁ t, (γ k)⁻¹ * strongRateNoise a M γ δ s k) /
          invWeightSum s t := by
  intro x X
  have hs_eq : s = strongStepSeq μ := by
    ext k; cases k with | zero => exact hs0 | succ j => simpa using hs (j + 1) (Nat.le_add_left 1 j)
  have hconv : ConvexOn ℝ Set.univ f := strongConvexOn_convexOn_univ hf hμ.le
  rcases boundedIterSubgrad_iff.mp hbdd with ⟨hM_pos, hbdd_k⟩
  have hxk_L2 : ∀ k, MemLp (x k) 2 P :=
    memLp_two_randIncrementalIter_of_ae_norm_le hg_meas hM_pos.le (fun j hj ↦ (hγ j hj).le)
      (fun j hj ↦ (hδ j hj).le) a b hsamp hx₁_L2 (fun j hj ↦ (hbdd_k j hj).mono fun _ h ↦ h.1)
  have hfk_int : ∀ k, 1 ≤ k → Integrable (fun ω ↦ f (x k ω)) P := fun k hk ↦
    integrable_obj_of_subgrad_bound hconv hg_sub (hxk_L2 k) le_rfl hM_pos.le
      ((hbdd_k k hk).mono fun _ h ↦ by linarith [h.1])
  have hfy_int : ∀ k, 1 ≤ k → Integrable (fun ω ↦ f (euclideanProj X (x k ω))) P := fun k hk ↦
    integrable_obj_of_subgrad_bound hconv hg_sub (memLp_two_euclideanProj X (hxk_L2 k))
      le_rfl hM_pos.le ((hbdd_k k hk).mono fun _ h ↦ by linarith [h.2])
  have hadp := stronglyAdapted_randIncrementalIter hg_meas γ δ s a b hsamp
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hγ_top.eventually (Ici_mem_atTop (2 * (m : ℝ) * β * M)))
  refine ⟨max K 1, le_max_right K 1, fun t ht ↦ ?_⟩
  refine (infDist_invWeightedAvg_le_of_proj_bound hμ hf hβ_pos hg_meas hg_sub ha hne hβ hsamp
    (fun k hk ↦ (hγ k hk).le) hδ hs hxk_L2 hfk_int hfy_int (le_max_right K 1) ht
    (fun k hk ↦ hγ k ((le_max_right K 1).trans hk))
    (fun k hk ↦ hγ_mono k ((le_max_right K 1).trans hk))
    (fun k hk ↦ hK k ((le_max_left K 1).trans hk))
    (extraF := fun _ ↦ 0) (extraG := fun k ↦ 2 * (M ^ 2 + (γ k) ^ 2))
    (fun k hk ↦ by
      have hk1 : 1 ≤ k := (le_max_right K 1).trans hk
      have hint := integral_mono_ae ((hfy_int k hk1).sub (hfk_int k hk1))
        ((integrable_infDist hne ((hxk_L2 k).integrable one_le_two)).const_mul M)
        (by filter_upwards [hbdd_k k hk1] with ω hω
            have hb := (sub_proj_fvalues_bounds hf hμ.le hne (isClosed_feasibleSet a b)
              (convex_feasibleSet a b) hg_sub hω.1 hω.2).1
            simp only [Pi.sub_apply]; dsimp [x, X] at hb ⊢
            linarith [show 0 ≤ (μ / 2) * (Metric.infDist (x k ω) X) ^ 2 by positivity])
      dsimp only [Pi.sub_apply] at hint; rw [integral_const_mul] at hint
      dsimp [x, X] at hint ⊢; linarith)
    (fun k hk ↦ by
      have hk1 : 1 ≤ k := (le_max_right K 1).trans hk
      have hbnd : ∀ᵐ ω ∂P, (‖g (x k ω)‖ + γ k) ^ 2 ≤ 2 * (M ^ 2 + (γ k) ^ 2) := by
        filter_upwards [hbdd_k k hk1] with ω hω
        have h1 := pow_le_pow_left₀ (by linarith [norm_nonneg (g (x k ω)), hγ k hk1])
          (by linarith [hω.1] : ‖g (x k ω)‖ + γ k ≤ M + γ k) 2
        nlinarith [sq_nonneg (M - γ k)]
      have hg_ae : AEStronglyMeasurable (fun ω ↦ (‖g (x k ω)‖ + γ k) ^ 2) P :=
        ((((hg_meas.comp ((hadp k).mono (ℱ.le k)).measurable).stronglyMeasurable).norm.add_const
          (γ k)).pow 2).aestronglyMeasurable
      have hint : Integrable (fun ω ↦ (‖g (x k ω)‖ + γ k) ^ 2) P :=
        (integrable_const _).mono' hg_ae
          (hbnd.mono fun _ h ↦ by rwa [Real.norm_of_nonneg (sq_nonneg _)])
      have hm := integral_mono_ae hint (integrable_const (2 * (M ^ 2 + (γ k) ^ 2))) hbnd
      simp only [integral_const, probReal_univ, one_smul] at hm
      exact ⟨hint, hm⟩)).trans_eq ?_
  rw [← hs_eq]; congr 3
  exact Finset.sum_congr rfl fun k _ ↦ by rw [strongRateNoise_apply]; ring

private lemma sub_proj_le_of_linearGrowth {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {μ M₁ M₂ : ℝ} (hμ : 0 < μ) (hf : StrongConvexOn Set.univ μ f)
    {gMap : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_sub : ∀ z, gMap z ∈ subdiff f z)
    (hM₁ : 0 < M₁) (hlin : ∀ x g, g ∈ subdiff f x → ‖g‖ ≤ M₁ * ‖x‖ + M₂)
    {X : Set (EuclideanSpace ℝ (Fin n))} (hne : X.Nonempty) (hcl : IsClosed X) (hXconv : Convex ℝ X)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : xStar ∈ X) (z : EuclideanSpace ℝ (Fin n)) :
    f (euclideanProj X z) - f z ≤
      (M₁ * ‖xStar‖ + M₂) * Metric.infDist z X + (M₁ ^ 2 / (2 * μ)) * ‖z - xStar‖ ^ 2 := by
  let pz := euclideanProj X z
  have hsc := strongConvexOn_subgrad_le hf hμ.le (u := z) (hg_sub pz)
  have hnonexp : ‖pz - xStar‖ ≤ ‖z - xStar‖ := by
    simpa [pz, euclideanProj_eq_self hxStar] using norm_euclideanProj_sub_le X z xStar
  have hp_norm : ‖gMap pz‖ ≤ M₁ * ‖z - xStar‖ + (M₁ * ‖xStar‖ + M₂) := by
    have hpz : ‖pz‖ ≤ ‖pz - xStar‖ + ‖xStar‖ := by
      simpa only [sub_add_cancel] using norm_add_le (pz - xStar) xStar
    linarith [hlin pz (gMap pz) (hg_sub pz),
      mul_le_mul_of_nonneg_left (hpz.trans (add_le_add hnonexp le_rfl)) hM₁.le]
  have hcs : ⟪gMap pz, pz - z⟫_ℝ ≤ M₁ * ‖z - xStar‖ * Metric.infDist z X +
      (M₁ * ‖xStar‖ + M₂) * Metric.infDist z X :=
    (real_inner_le_norm (gMap pz) (pz - z)).trans (by
      rw [norm_euclideanProj_sub_eq_infDist hne hcl hXconv z, ← add_mul]
      exact mul_le_mul_of_nonneg_right hp_norm Metric.infDist_nonneg)
  rw [show ⟪gMap pz, z - pz⟫_ℝ = -⟪gMap pz, pz - z⟫_ℝ by rw [← inner_neg_right, neg_sub],
    norm_sub_euclideanProj_eq_infDist hne hcl hXconv z] at hsc
  have hquad : M₁ * ‖z - xStar‖ * Metric.infDist z X - (μ / 2) * (Metric.infDist z X) ^ 2 ≤
      (M₁ ^ 2 / (2 * μ)) * ‖z - xStar‖ ^ 2 := by
    suffices 2 * μ * (M₁ * ‖z - xStar‖ * Metric.infDist z X - (μ / 2) * (Metric.infDist z X) ^ 2) ≤
        2 * μ * ((M₁ ^ 2 / (2 * μ)) * ‖z - xStar‖ ^ 2) from
      le_of_mul_le_mul_left this (by positivity)
    have h1 : 2 * μ * ((M₁ ^ 2 / (2 * μ)) * ‖z - xStar‖ ^ 2) = M₁ ^ 2 * ‖z - xStar‖ ^ 2 := by
      field_simp [hμ.ne']
    nlinarith [sq_nonneg (μ * Metric.infDist z X - M₁ * ‖z - xStar‖)]
  linarith

private lemma iter_sq_rate_of_strongConvex {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {n m : ℕ} [NeZero m] {f : EuclideanSpace ℝ (Fin n) → ℝ} {μ M₁ M₀ : ℝ}
    (hμ : 0 < μ) (hf : StrongConvexOn Set.univ μ f) (hM₀ : 0 < M₀)
    {gMap : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hg_meas : Measurable gMap)
    (hg_sub : ∀ z, gMap z ∈ subdiff f z) {a : Fin m → EuclideanSpace ℝ (Fin n)} (ha : ∀ i, a i ≠ 0)
    {b : Fin m → ℝ} (hne : (feasibleSet a b).Nonempty)
    {ℱ : Filtration ℕ mΩ} {x₁ : Ω → EuclideanSpace ℝ (Fin n)} {idx : ℕ → Ω → Fin m}
    {P : Measure Ω} [IsProbabilityMeasure P] (hsamp : IsUniformConstraintSampling ℱ x₁ idx P)
    {g : ℝ} (hg : 0 < g) {γ δ s : ℕ → ℝ} (hs : ∀ k, 1 ≤ k → s k = 2 / (μ * (k : ℝ)))
    (hδ_pos : ∀ k, 1 ≤ k → 0 < δ k) (hγ : ∀ k, 1 ≤ k → γ k = (Real.log (k : ℝ)) ^ g)
    (hγ_nn : ∀ k, 1 ≤ k → 0 ≤ γ k) (hγ_le : ∀ {j t : ℕ}, 1 ≤ j → j ≤ t → γ j ≤ γ t)
    (hprod_le : ∀ k, 1 ≤ k → (s k)⁻¹ * γ k * δ k ≤ (μ / 2) * γ k)
    {xStar gStar : EuclideanSpace ℝ (Fin n)} (hxStar_mem : xStar ∈ feasibleSet a b)
    (hgStar : gStar ∈ subdiff f xStar) (hvi : ∀ z ∈ feasibleSet a b, 0 ≤ ⟪gStar, z - xStar⟫_ℝ)
    (hxk_L2 : ∀ k, MemLp (randIncrementalIter gMap γ δ s a b x₁ idx k) 2 P)
    (hfk_int : ∀ k, Integrable (fun ω ↦ f (randIncrementalIter gMap γ δ s a b x₁ idx k ω)) P)
    (hgnorm_int : ∀ k, 1 ≤ k →
      Integrable (fun ω ↦ (‖gMap (randIncrementalIter gMap γ δ s a b x₁ idx k ω)‖ + γ k) ^ 2) P ∧
        ∫ ω, (‖gMap (randIncrementalIter gMap γ δ s a b x₁ idx k ω)‖ + γ k) ^ 2 ∂P ≤
          2 * M₁ ^ 2 * (∫ ω, ‖randIncrementalIter gMap γ δ s a b x₁ idx k ω - xStar‖ ^ 2 ∂P) +
            4 * M₀ ^ 2 + 4 * (γ k) ^ 2) :
    let x := randIncrementalIter gMap γ δ s a b x₁ idx
    let β := Optimization.hoffmanConst a
    ∃ K₁ : ℕ, 3 ≤ K₁ ∧
      (∀ k, K₁ ≤ k → 1 ≤ Real.log (k : ℝ) ∧ 1 ≤ γ k ∧ 2 * (m : ℝ) * β * M₀ ≤ γ k) ∧
      ∃ Ce : ℝ, 0 ≤ Ce ∧ ∀ k, K₁ ≤ k →
        (k : ℝ) * (∫ ω, ‖x k ω - xStar‖ ^ 2 ∂P) ≤ Ce * (γ k) ^ 2 := by
  intro x β
  let X := feasibleSet a b
  have hcl : IsClosed X := isClosed_feasibleSet a b
  have hXconv : Convex ℝ X := convex_feasibleSet a b
  have hmβ_pos : 0 < (m : ℝ) * β :=
    mul_pos (Nat.cast_pos.mpr (NeZero.pos m)) (Optimization.hoffmanConst_pos a)
  have hα_pos : 0 < minConstraintNorm a := minConstraintNorm_pos ha
  have hs_pos : ∀ k, 1 ≤ k → 0 < s k := fun k hk ↦ by
    rw [hs k hk]; have : (0 : ℝ) < k := Nat.cast_pos.mpr hk; positivity
  have hlog_top : Tendsto (fun k : ℕ ↦ Real.log (k : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hγ_top : Tendsto γ atTop atTop := ((tendsto_rpow_atTop hg).comp hlog_top).congr'
    (by filter_upwards [eventually_ge_atTop 1] with k hk; exact (hγ k hk).symm)
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp
    ((eventually_ge_atTop (max 3 (Nat.ceil (8 * M₁ ^ 2 / μ ^ 2) + 1))).and
      ((hlog_top.eventually (Ici_mem_atTop 1)).and
        (hγ_top.eventually (Ici_mem_atTop (max ((m : ℝ) * β * ‖gStar‖) (2 * (m : ℝ) * β * M₀))))))
  set e : ℕ → ℝ := fun k ↦ ∫ ω, ‖x k ω - xStar‖ ^ 2 ∂P
  have he_nn : ∀ k, 0 ≤ e k := fun k ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hsq_int : ∀ k, Integrable (fun ω ↦ ‖x k ω - xStar‖ ^ 2) P := fun k ↦
    ((hxk_L2 k).sub (memLp_const xStar)).norm.integrable_sq
  let CA : ℝ := 4 / (μ * minConstraintNorm a) + (64 / μ ^ 2) * (M₀ ^ 2 + 1)
  have hCA_pos : 0 < CA := by dsimp [CA]; positivity
  have hstep : ∀ k, K₁ ≤ k →
      ((k : ℝ) + 1) ^ 2 * e (k + 1) - (k : ℝ) ^ 2 * e k ≤ CA * (γ k) ^ 2 := by
    intro k hk
    rcases hK₁ k hk with ⟨hk_ceil, hlog1, hγ_big⟩
    have hk1 : 1 ≤ k := by have := (le_max_left 3 _).trans hk_ceil; omega
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
    have hγ_ge1 : 1 ≤ γ k := by rw [hγ k hk1]; exact Real.one_le_rpow hlog1 hg.le
    have hexp := expected_basic_iter_le hf hμ.le hg_meas hg_sub hγ_nn hδ_pos
      (fun j hj ↦ (hs_pos j hj).le) ha hne (Optimization.hoffmanConst_pos a)
      (hoffman_feasibleSet hne) hsamp hk1 (hxk_L2 k) (hxk_L2 (k + 1)) (hfk_int k)
      (hgnorm_int k hk1).1 (y := fun _ ↦ xStar) (fun _ ↦ hxStar_mem) (memLp_const xStar)
      (integrable_const (f xStar))
    have hd_int := integrable_infDist hne ((hxk_L2 k).integrable one_le_two)
    have hint_f : ∫ ω, (f xStar - f (x k ω)) ∂P ≤
        ‖gStar‖ * ∫ ω, Metric.infDist (x k ω) X ∂P - (μ / 2) * e k := by
      have h := integral_mono ((integrable_const (f xStar)).sub (hfk_int k))
        ((hd_int.const_mul ‖gStar‖).sub ((hsq_int k).const_mul (μ / 2))) fun ω ↦ by
          let pz := euclideanProj X (x k ω)
          have hsc := strongConvexOn_subgrad_le hf hμ.le (u := x k ω) hgStar
          have hvi_pz := hvi pz (euclideanProj_mem hne hcl hXconv (x k ω))
          have hsp : ⟪gStar, x k ω - xStar⟫_ℝ = ⟪gStar, x k ω - pz⟫_ℝ + ⟪gStar, pz - xStar⟫_ℝ := by
            rw [← inner_add_right]; congr 1; abel
          have hcs : -(‖gStar‖ * Metric.infDist (x k ω) X) ≤ ⟪gStar, x k ω - pz⟫_ℝ := by
            rw [← norm_sub_euclideanProj_eq_infDist hne hcl hXconv (x k ω)]
            exact neg_le_of_abs_le (abs_real_inner_le_norm gStar _)
          simp only [Pi.sub_apply]; dsimp [x, X] at hcs hsc ⊢; linarith
      dsimp only [Pi.sub_apply] at h
      rw [integral_sub (hd_int.const_mul _) ((hsq_int k).const_mul _),
        integral_const_mul, integral_const_mul] at h
      exact h
    have hsk_pos : 0 < s k := hs_pos k hk1
    have hdist_neg : 2 * s k * ‖gStar‖ * ∫ ω, Metric.infDist (x k ω) X ∂P -
        (2 * s k * γ k / ((m : ℝ) * β)) * ∫ ω, Metric.infDist (x k ω) X ∂P ≤ 0 := by
      have hle : ‖gStar‖ ≤ γ k / ((m : ℝ) * β) :=
        (le_div_iff₀ hmβ_pos).mpr (by linarith [(le_max_left _ _).trans hγ_big])
      simpa [show 2 * s k * (γ k / ((m : ℝ) * β)) = 2 * s k * γ k / ((m : ℝ) * β) by ring,
        ← sub_nonpos] using mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 2 * s k))
          (integral_nonneg fun _ ↦ Metric.infDist_nonneg (s := X))
    have hcoef_le : 1 - 2 * μ * s k + 2 * M₁ ^ 2 * (s k) ^ 2 ≤ 1 - 3 / (k : ℝ) := by
      rw [hs k hk1, show 2 * μ * (2 / (μ * (k : ℝ))) = 4 / (k : ℝ) by
        field_simp [hμ.ne', hk_pos.ne']; ring,
        show 2 * M₁ ^ 2 * (2 / (μ * (k : ℝ))) ^ 2 = (8 * M₁ ^ 2 / μ ^ 2) / (k : ℝ) ^ 2 by
          field_simp [hμ.ne', hk_pos.ne']; ring]
      have hk_ge_M : 8 * M₁ ^ 2 / μ ^ 2 ≤ (k : ℝ) := by
        have : (Nat.ceil (8 * M₁ ^ 2 / μ ^ 2) : ℝ) + 1 ≤ k := by
          exact_mod_cast (le_max_right 3 _).trans hk_ceil
        linarith [Nat.le_ceil (8 * M₁ ^ 2 / μ ^ 2)]
      have h3 : (8 * M₁ ^ 2 / μ ^ 2) / (k : ℝ) ^ 2 ≤ 1 / (k : ℝ) := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hk_pos) hk_pos]; nlinarith
      linarith [show 1 - 4 / (k : ℝ) + 1 / (k : ℝ) = 1 - 3 / (k : ℝ) by ring]
    have he_step : e (k + 1) ≤ ((1 - 3 / (k : ℝ)) * e k +
        (s k * γ k * δ k) / (2 * minConstraintNorm a)) + 4 * (s k) ^ 2 * (M₀ ^ 2 + (γ k) ^ 2) := by
      change e (k + 1) ≤ _ at hexp
      linarith [mul_le_mul_of_nonneg_left hint_f (by positivity : 0 ≤ 2 * s k),
        mul_le_mul_of_nonneg_left (hgnorm_int k hk1).2 (sq_nonneg (s k)),
        mul_le_mul_of_nonneg_right hcoef_le (he_nn k)]
    have hmul_k := mul_le_mul_of_nonneg_left he_step (by positivity : 0 ≤ ((k : ℝ) + 1) ^ 2)
    rw [mul_add, mul_add] at hmul_k
    have hk_contract : ((k : ℝ) + 1) ^ 2 * ((1 - 3 / (k : ℝ)) * e k) ≤ (k : ℝ) ^ 2 * e k := by
      rw [← mul_assoc]; refine mul_le_mul_of_nonneg_right ?_ (he_nn k)
      have hdiff : ((k : ℝ) + 1) ^ 2 * (1 - 3 / (k : ℝ)) - (k : ℝ) ^ 2 =
          -((k : ℝ) + 5 + 3 / (k : ℝ)) := by field_simp [hk_pos.ne']; ring
      linarith [show 0 ≤ (k : ℝ) + 5 + 3 / (k : ℝ) by positivity]
    have hks_sq : ((k : ℝ) + 1) ^ 2 * (s k) ^ 2 ≤ 16 / μ ^ 2 := by
      have hk_ratio : ((k : ℝ) + 1) ^ 2 ≤ 4 * (k : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk1; nlinarith
      rw [hs k hk1, show ((k : ℝ) + 1) ^ 2 * (2 / (μ * (k : ℝ))) ^ 2 =
        (((k : ℝ) + 1) ^ 2 / (k : ℝ) ^ 2) * (4 / μ ^ 2) by ring]
      exact (mul_le_mul_of_nonneg_right
        ((div_le_iff₀ (sq_pos_of_pos hk_pos)).mpr hk_ratio) (by positivity)).trans_eq (by ring)
    have hterm1 : ((k : ℝ) + 1) ^ 2 * ((s k * γ k * δ k) / (2 * minConstraintNorm a)) ≤
        (4 / (μ * minConstraintNorm a)) * (γ k) ^ 2 := by
      have hid : ((k : ℝ) + 1) ^ 2 * ((s k * γ k * δ k) / (2 * minConstraintNorm a)) =
          (((k : ℝ) + 1) ^ 2 * (s k) ^ 2) * (((s k)⁻¹ * γ k * δ k) / (2 * minConstraintNorm a)) :=
        by field_simp [hsk_pos.ne']
      rw [hid]
      refine (mul_le_mul hks_sq (div_le_div_of_nonneg_right (hprod_le k hk1) (by positivity))
        (by have := hγ_nn k hk1; have := hδ_pos k hk1; positivity) (by positivity)).trans ?_
      rw [show (16 / μ ^ 2) * ((μ / 2 * γ k) / (2 * minConstraintNorm a)) =
        (4 / (μ * minConstraintNorm a)) * γ k by field_simp [hμ.ne', hα_pos.ne']; ring]
      exact mul_le_mul_of_nonneg_left (le_self_pow₀ hγ_ge1 (by omega)) (by positivity)
    have hterm2 : ((k : ℝ) + 1) ^ 2 * (4 * (s k) ^ 2 * (M₀ ^ 2 + (γ k) ^ 2)) ≤
        (64 / μ ^ 2) * (M₀ ^ 2 + 1) * (γ k) ^ 2 := by
      have h2 : M₀ ^ 2 + (γ k) ^ 2 ≤ (M₀ ^ 2 + 1) * (γ k) ^ 2 := by
        have := one_le_pow₀ hγ_ge1 (n := 2); linear_combination M₀ ^ 2 * this
      calc ((k : ℝ) + 1) ^ 2 * (4 * (s k) ^ 2 * (M₀ ^ 2 + (γ k) ^ 2))
        _ = 4 * (((k : ℝ) + 1) ^ 2 * (s k) ^ 2) * (M₀ ^ 2 + (γ k) ^ 2) := by ring
        _ ≤ 4 * (16 / μ ^ 2) * ((M₀ ^ 2 + 1) * (γ k) ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hks_sq (by norm_num)) h2
              (by positivity) (by positivity)
        _ = (64 / μ ^ 2) * (M₀ ^ 2 + 1) * (γ k) ^ 2 := by ring
    linarith [show CA * (γ k) ^ 2 = (4 / (μ * minConstraintNorm a)) * (γ k) ^ 2 +
      (64 / μ ^ 2) * (M₀ ^ 2 + 1) * (γ k) ^ 2 by dsimp [CA]; ring]
  have hK₁_ge3 : 3 ≤ K₁ := (le_max_left 3 _).trans (hK₁ K₁ le_rfl).1
  let Ce : ℝ := (K₁ : ℝ) ^ 2 * e K₁ + CA
  refine ⟨K₁, hK₁_ge3, fun k hk ↦ ⟨(hK₁ k hk).2.1,
      by rw [hγ k (by omega)]; exact Real.one_le_rpow (hK₁ k hk).2.1 hg.le,
      (le_max_right _ _).trans (hK₁ k hk).2.2⟩,
    Ce, add_nonneg (mul_nonneg (sq_nonneg _) (he_nn K₁)) hCA_pos.le, fun k hk ↦ ?_⟩
  have hγk_ge1 : 1 ≤ (γ k) ^ 2 := one_le_pow₀
    (by rw [hγ k (by omega)]; exact Real.one_le_rpow (hK₁ k hk).2.1 hg.le)
  rcases eq_or_lt_of_le hk with rfl | hlt
  · calc (K₁ : ℝ) * e K₁ ≤ (K₁ : ℝ) ^ 2 * e K₁ :=
          mul_le_mul_of_nonneg_right (le_self_pow₀ (by exact_mod_cast (by omega : 1 ≤ K₁))
            (by omega)) (he_nn K₁)
      _ ≤ Ce := le_add_of_nonneg_right hCA_pos.le
      _ ≤ Ce * (γ K₁) ^ 2 := le_mul_of_one_le_right
          (add_nonneg (mul_nonneg (sq_nonneg _) (he_nn K₁)) hCA_pos.le) hγk_ge1
  · have hsum := Finset.sum_le_sum (s := Finset.Icc K₁ (k - 1)) fun j hj ↦
      hstep j (Finset.mem_Icc.mp hj).1
    let w : ℕ → ℝ := fun j ↦ (j : ℝ) ^ 2 * e j
    have hw_eq : ∀ j ∈ Finset.Icc K₁ (k - 1),
        ((j : ℝ) + 1) ^ 2 * e (j + 1) - (j : ℝ) ^ 2 * e j = -(w j - w (j + 1)) :=
      fun j _ ↦ by dsimp [w]; push_cast; ring
    rw [Finset.sum_congr rfl hw_eq, Finset.sum_neg_distrib, sum_Icc_sub w (by omega)] at hsum
    have hwk : w (k - 1 + 1) = (k : ℝ) ^ 2 * e k := by
      dsimp [w]; rw [Nat.sub_add_cancel (by omega : 1 ≤ k)]
    have hcard : ((Finset.Icc K₁ (k - 1)).card : ℝ) ≤ k := by
      have hsub : (Finset.Icc K₁ (k - 1)).card ≤ (Finset.Icc 1 k).card := Finset.card_le_card
        fun j hj ↦ Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hj).1; omega,
          by have := (Finset.mem_Icc.mp hj).2; omega⟩
      simpa using (Nat.cast_le (α := ℝ)).mpr hsub
    have hsum_rhs : ∑ j ∈ Finset.Icc K₁ (k - 1), CA * (γ j) ^ 2 ≤ CA * (k : ℝ) * (γ k) ^ 2 := by
      have hterm : ∀ j ∈ Finset.Icc K₁ (k - 1), CA * (γ j) ^ 2 ≤ CA * (γ k) ^ 2 := fun j hj ↦
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀
          (hγ_nn j (by have := (Finset.mem_Icc.mp hj).1; omega))
          (hγ_le (by have := (Finset.mem_Icc.mp hj).1; omega)
            (by have := (Finset.mem_Icc.mp hj).2; omega)) 2) hCA_pos.le
      calc ∑ j ∈ Finset.Icc K₁ (k - 1), CA * (γ j) ^ 2
        _ ≤ ∑ _j ∈ Finset.Icc K₁ (k - 1), CA * (γ k) ^ 2 := Finset.sum_le_sum hterm
        _ = (CA * (γ k) ^ 2) * ((Finset.Icc K₁ (k - 1)).card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ (CA * (γ k) ^ 2) * (k : ℝ) := mul_le_mul_of_nonneg_left hcard (by positivity)
        _ = CA * (k : ℝ) * (γ k) ^ 2 := by ring
    have hwK_le : (K₁ : ℝ) ^ 2 * e K₁ ≤ ((K₁ : ℝ) ^ 2 * e K₁) * ((k : ℝ) * (γ k) ^ 2) :=
      le_mul_of_one_le_right (mul_nonneg (sq_nonneg _) (he_nn K₁))
        (one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr (by omega)) hγk_ge1)
    have hk_sq : (k : ℝ) ^ 2 * e k ≤ Ce * (k : ℝ) * (γ k) ^ 2 := by
      dsimp [w] at hsum; rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at hsum
      linarith [show Ce * (k : ℝ) * (γ k) ^ 2 =
        ((K₁ : ℝ) ^ 2 * e K₁) * ((k : ℝ) * (γ k) ^ 2) + CA * (k : ℝ) * (γ k) ^ 2 by
          dsimp [Ce]; ring]
    exact le_of_mul_le_mul_left
      (by linarith : (k : ℝ) * ((k : ℝ) * e k) ≤ (k : ℝ) * (Ce * (γ k) ^ 2))
      (Nat.cast_pos.mpr (by omega))

/-- Expected objective-value convergence rate
$|\mathbb{E}[f(\bar{x}_t^{\mathrm{av}})] - f^*| = O((\ln t)^{2g} / t)$ of the random incremental
penalty method for a $\mu$-strongly convex objective ($\mu > 0$) satisfying
`LinearSubgradGrowth f M₁ M₂` under $s_k = 2 / (\mu k)$, $\delta_k = 1 / k^d$ ($d > 1$), and
$\gamma_k = (\ln k)^g$ ($g > 0$). -/
theorem prop_converg_rate_strong {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m : ℕ} [NeZero m]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {μ : ℝ} (hμ : 0 < μ) (hf : StrongConvexOn Set.univ μ f)
    {M₁ M₂ : ℝ} (hgrowth : LinearSubgradGrowth f M₁ M₂)
    {gMap : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_meas : Measurable gMap) (hg_sub : ∀ z, gMap z ∈ subdiff f z)
    {a : Fin m → EuclideanSpace ℝ (Fin n)} (ha : ∀ i, a i ≠ 0) {b : Fin m → ℝ}
    (hne : (feasibleSet a b).Nonempty)
    {ℱ : Filtration ℕ mΩ} {x₁ : Ω → EuclideanSpace ℝ (Fin n)} {idx : ℕ → Ω → Fin m}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hsamp : IsUniformConstraintSampling ℱ x₁ idx P) (hx₁_L2 : MemLp x₁ 2 P)
    {d g : ℝ} (hd : 1 < d) (hg : 0 < g) {γ δ s : ℕ → ℝ}
    (hs : ∀ k, 1 ≤ k → s k = 2 / (μ * (k : ℝ))) (hδ : ∀ k, 1 ≤ k → δ k = 1 / (k : ℝ) ^ d)
    (hγ : ∀ k, 1 ≤ k → γ k = (Real.log (k : ℝ)) ^ g) :
    let x := randIncrementalIter gMap γ δ s a b x₁ idx
    (fun t : ℕ ↦ |∫ ω, f (invWeightedAvg s (fun k ↦ x k ω) t) ∂P -
        optimalValue f (feasibleSet a b)|) =O[atTop]
      (fun t : ℕ ↦ (Real.log (t : ℝ)) ^ (2 * g) / (t : ℝ)) := by
  intro x
  let X := feasibleSet a b
  have hcl : IsClosed X := isClosed_feasibleSet a b
  have hXconv : Convex ℝ X := convex_feasibleSet a b
  have hconv : ConvexOn ℝ Set.univ f := strongConvexOn_convexOn_univ hf hμ.le
  rcases linearSubgradGrowth_iff.mp hgrowth with ⟨hM₁, hM₂, hlin⟩
  have hα_pos : 0 < minConstraintNorm a := minConstraintNorm_pos ha
  have hs_pos : ∀ k, 1 ≤ k → 0 < s k := fun k hk ↦ by
    rw [hs k hk]; have : (0 : ℝ) < k := Nat.cast_pos.mpr hk; positivity
  have hδ_pos : ∀ k, 1 ≤ k → 0 < δ k := fun k hk ↦ by
    rw [hδ k hk]; have : (0 : ℝ) < k := Nat.cast_pos.mpr hk; positivity
  have hγ_nn : ∀ k, 1 ≤ k → 0 ≤ γ k := fun k hk ↦ by
    rw [hγ k hk]; exact Real.rpow_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hk)) g
  have hγ_mono : ∀ k, 1 ≤ k → γ k ≤ γ (k + 1) := fun k hk ↦ by
    rw [hγ k hk, hγ (k + 1) (by omega)]
    exact Real.rpow_le_rpow (Real.log_nonneg (Nat.one_le_cast.mpr hk))
      (Real.log_le_log (Nat.cast_pos.mpr hk) (by push_cast; linarith)) hg.le
  have hγ_le_range : ∀ {j t : ℕ}, 1 ≤ j → j ≤ t → γ j ≤ γ t := fun {j t} hj hjt ↦ by
    induction t, hjt using Nat.le_induction with
    | base => exact le_rfl | succ k hk ih => exact ih.trans (hγ_mono k (hj.trans hk))
  have hs_strong : ∀ k, 1 ≤ k → s k = strongStepSeq μ k := fun k hk ↦ by
    rw [hs k hk, strongStepSeq_of_one_le μ hk]
  have hS_eq : ∀ t : ℕ, invWeightSum s t = (μ / 4) * (t : ℝ) * ((t : ℝ) + 1) := fun t ↦ by
    rw [invWeightSum_apply, ← invWeightSum_strongStepSeq μ t, invWeightSum_apply]
    exact Finset.sum_congr rfl fun k hk ↦ by rw [hs_strong k (Finset.mem_Icc.mp hk).1]
  have hxk_L2 : ∀ k, MemLp (x k) 2 P :=
    memLp_two_randIncrementalIter_of_linearGrowth hg_meas hg_sub hgrowth hγ_nn
      (fun k hk ↦ (hδ_pos k hk).le) a b hsamp hx₁_L2
  have hxk_int : ∀ k, Integrable (x k) P := fun k ↦ (hxk_L2 k).integrable one_le_two
  have hfk_int : ∀ k, Integrable (fun ω ↦ f (x k ω)) P := fun k ↦
    integrable_obj_of_subgrad_bound hconv hg_sub (hxk_L2 k) hM₁.le hM₂.le
      (Filter.Eventually.of_forall fun ω ↦ hlin (x k ω) (gMap (x k ω)) (hg_sub (x k ω)))
  have hadp := stronglyAdapted_randIncrementalIter hg_meas γ δ s a b hsamp
  obtain ⟨xStar, hxStar, _⟩ := existsUnique_mem_optimalSet_of_strongConvexOn hf hμ hne hcl hXconv
  have hxStar_mem : xStar ∈ X := (mem_optimalSet_iff.mp hxStar).1
  obtain ⟨gStar, hgStar, hvi, hlow_pt⟩ :=
    exists_mem_subdiff_sub_optimalValue_ge hconv hne hcl hXconv hxStar
  let β := Optimization.hoffmanConst a
  have hβ_pos : 0 < β := Optimization.hoffmanConst_pos a
  let M₀ : ℝ := M₁ * ‖xStar‖ + M₂
  have hM₀_pos : 0 < M₀ := by dsimp [M₀]; positivity
  set e : ℕ → ℝ := fun k ↦ ∫ ω, ‖x k ω - xStar‖ ^ 2 ∂P
  have he_nn : ∀ k, 0 ≤ e k := fun k ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hsq_int : ∀ k, Integrable (fun ω ↦ ‖x k ω - xStar‖ ^ 2) P := fun k ↦
    ((hxk_L2 k).sub (memLp_const xStar)).norm.integrable_sq
  have hgnorm_int : ∀ k : ℕ, 1 ≤ k → Integrable (fun ω ↦ (‖gMap (x k ω)‖ + γ k) ^ 2) P ∧
      ∫ ω, (‖gMap (x k ω)‖ + γ k) ^ 2 ∂P ≤ 2 * M₁ ^ 2 * e k + 4 * M₀ ^ 2 + 4 * (γ k) ^ 2 := by
    intro k hk
    have hpt : ∀ z, (‖gMap z‖ + γ k) ^ 2 ≤
        2 * M₁ ^ 2 * ‖z - xStar‖ ^ 2 + 4 * M₀ ^ 2 + 4 * (γ k) ^ 2 := fun z ↦ by
      have hz1 : ‖z‖ ≤ ‖z - xStar‖ + ‖xStar‖ := by
        simpa only [sub_add_cancel] using norm_add_le (z - xStar) xStar
      have h1 : ‖gMap z‖ + γ k ≤ M₁ * ‖z - xStar‖ + M₀ + γ k := by
        dsimp [M₀]; linarith [hlin z (gMap z) (hg_sub z), mul_le_mul_of_nonneg_left hz1 hM₁.le]
      have hsq := pow_le_pow_left₀ (by linarith [norm_nonneg (gMap z), hγ_nn k hk]) h1 2
      nlinarith [sq_nonneg (M₁ * ‖z - xStar‖ - (M₀ + γ k)), sq_nonneg (M₀ - γ k)]
    let dom₁ : Ω → ℝ := fun ω ↦ 2 * M₁ ^ 2 * ‖x k ω - xStar‖ ^ 2
    let dom₂ : Ω → ℝ := fun _ ↦ 4 * M₀ ^ 2
    let dom₃ : Ω → ℝ := fun _ ↦ 4 * (γ k) ^ 2
    have hdom₁ : Integrable dom₁ P := (hsq_int k).const_mul (2 * M₁ ^ 2)
    have hdom₂ : Integrable dom₂ P := integrable_const _
    have hdom₃ : Integrable dom₃ P := integrable_const _
    have hg_ae : AEStronglyMeasurable (fun ω ↦ (‖gMap (x k ω)‖ + γ k) ^ 2) P :=
      ((((hg_meas.comp ((hadp k).mono (ℱ.le k)).measurable).stronglyMeasurable).norm.add_const
        (γ k)).pow 2).aestronglyMeasurable
    have hint : Integrable (fun ω ↦ (‖gMap (x k ω)‖ + γ k) ^ 2) P :=
      ((hdom₁.add hdom₂).add hdom₃).mono' hg_ae
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt (x k ω))
    refine ⟨hint, ?_⟩
    have hm := integral_mono hint ((hdom₁.add hdom₂).add hdom₃) fun ω ↦ hpt (x k ω)
    have h12 : ∫ ω, (dom₁ ω + dom₂ ω) ∂P = 2 * M₁ ^ 2 * e k + 4 * M₀ ^ 2 := by
      rw [integral_add hdom₁ hdom₂, integral_const_mul]
      simp [e, dom₂, integral_const, probReal_univ]
    have hdom_eq : ∫ ω, ((dom₁ + dom₂) + dom₃) ω ∂P =
        2 * M₁ ^ 2 * e k + 4 * M₀ ^ 2 + 4 * (γ k) ^ 2 := by
      have ha12 : Integrable (fun ω ↦ dom₁ ω + dom₂ ω) P := hdom₁.add hdom₂
      calc ∫ ω, ((dom₁ + dom₂) + dom₃) ω ∂P
        _ = ∫ ω, ((dom₁ ω + dom₂ ω) + dom₃ ω) ∂P := rfl
        _ = ∫ ω, (dom₁ ω + dom₂ ω) ∂P + ∫ ω, dom₃ ω ∂P := integral_add ha12 hdom₃
        _ = 2 * M₁ ^ 2 * e k + 4 * M₀ ^ 2 + 4 * (γ k) ^ 2 := by
            rw [h12]; simp [dom₃, integral_const, probReal_univ]
    exact hm.trans_eq hdom_eq
  have hγ_sq_eq : ∀ k : ℕ, 1 ≤ k → (γ k) ^ 2 = (Real.log (k : ℝ)) ^ (2 * g) := fun k hk ↦ by
    rw [hγ k hk, ← Real.rpow_natCast ((Real.log (k : ℝ)) ^ g) 2,
      ← Real.rpow_mul (Real.log_nonneg (Nat.one_le_cast.mpr hk))]; congr 1; ring
  have hprod_le : ∀ k : ℕ, 1 ≤ k → (s k)⁻¹ * γ k * δ k ≤ (μ / 2) * γ k := fun k hk ↦ by
    have hkd : (k : ℝ) ≤ (k : ℝ) ^ d := by
      simpa using Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hk) hd.le
    rw [hs k hk, hδ k hk, inv_div, show μ * (k : ℝ) / 2 * γ k * (1 / (k : ℝ) ^ d) =
      (μ / 2) * γ k * ((k : ℝ) / (k : ℝ) ^ d) by ring]
    exact (mul_le_mul_of_nonneg_left (div_le_one_of_le₀ hkd (by positivity))
      (mul_nonneg (by positivity : 0 ≤ μ / 2) (hγ_nn k hk))).trans_eq (mul_one _)
  obtain ⟨K₁, hK₁_ge3, hK₁, Ce, hCe_nn, he_bound⟩ := iter_sq_rate_of_strongConvex hμ hf hM₀_pos
    hg_meas hg_sub ha hne hsamp hg hs hδ_pos hγ hγ_nn hγ_le_range hprod_le hxStar_mem hgStar hvi
    hxk_L2 hfk_int hgnorm_int
  have hk₁_ge1 : 1 ≤ K₁ := by omega
  let noiseB : ℕ → ℝ := fun k ↦ ((s k)⁻¹ * γ k * δ k) / (2 * minConstraintNorm a) +
    (2 * M₁ ^ 2 * e k + 4 * M₀ ^ 2 + 4 * (γ k) ^ 2)
  let CB_lin : ℝ := μ / (4 * minConstraintNorm a) + 2 * M₁ ^ 2 * Ce + 4 * M₀ ^ 2 + 4
  have hnoiseB_le : ∀ k, K₁ ≤ k → noiseB k ≤ CB_lin * (γ k) ^ 2 := fun k hk ↦ by
    have hk1 : 1 ≤ k := hk₁_ge1.trans hk
    have hγ1 : 1 ≤ γ k := (hK₁ k hk).2.1
    have hp1 : ((s k)⁻¹ * γ k * δ k) / (2 * minConstraintNorm a) ≤
        (μ / (4 * minConstraintNorm a)) * (γ k) ^ 2 :=
      ((div_le_div_of_nonneg_right (hprod_le k hk1) (by positivity)).trans_eq
        (by ring : (μ / 2 * γ k) / (2 * minConstraintNorm a) =
          (μ / (4 * minConstraintNorm a)) * γ k)).trans
        (mul_le_mul_of_nonneg_left (le_self_pow₀ hγ1 (by omega)) (by positivity))
    have he_k : e k ≤ Ce * (γ k) ^ 2 :=
      (le_mul_of_one_le_left (he_nn k) (Nat.one_le_cast.mpr hk1)).trans (he_bound k hk)
    have hM : 4 * M₀ ^ 2 ≤ 4 * M₀ ^ 2 * (γ k) ^ 2 :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ hγ1)
    dsimp [noiseB]; linarith [mul_le_mul_of_nonneg_left he_k (by positivity : 0 ≤ 2 * M₁ ^ 2),
      show CB_lin * (γ k) ^ 2 = (μ / (4 * minConstraintNorm a)) * (γ k) ^ 2 +
        2 * M₁ ^ 2 * (Ce * (γ k) ^ 2) + 4 * M₀ ^ 2 * (γ k) ^ 2 + 4 * (γ k) ^ 2 by
          dsimp [CB_lin]; ring]
  let CB_const : ℝ := (strongStepSeq μ 0)⁻¹ ^ 2 * e 1 + ∑ k ∈ Finset.Icc 1 (K₁ - 1), |noiseB k|
  have hCB_nn : 0 ≤ CB_const := add_nonneg (mul_nonneg (sq_nonneg _) (he_nn 1))
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  let D₁ : ℝ := (2 / μ) * (CB_const + CB_lin)
  let CC_lin : ℝ := μ * (M₁ ^ 2 / (2 * μ)) * Ce + CB_lin
  let CC_const : ℝ := invWeightSum s K₁ *
      ∫ ω, Metric.infDist (invWeightedAvg s (fun k ↦ x k ω) K₁) X ∂P +
    (m : ℝ) * β * (γ K₁)⁻¹ * (strongStepSeq μ (K₁ - 1))⁻¹ ^ 2 *
      ∫ ω, (Metric.infDist (x K₁ ω) X) ^ 2 ∂P
  let D₂ : ℝ := ‖gStar‖ * ((4 / μ) * (CC_const + (m : ℝ) * β * CC_lin))
  refine IsBigO.of_bound (max D₁ D₂) ?_
  filter_upwards [eventually_ge_atTop K₁] with t ht
  have ht1 : 1 ≤ t := hk₁_ge1.trans ht
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht1
  have hγt_ge1 : 1 ≤ γ t := (hK₁ t ht).2.1
  have hrate_nn : 0 ≤ (Real.log (t : ℝ)) ^ (2 * g) / (t : ℝ) :=
    div_nonneg (Real.rpow_nonneg (by linarith [(hK₁ t ht).1]) _) ht_pos.le
  rw [Real.norm_eq_abs, abs_abs, Real.norm_of_nonneg hrate_nn]
  have hSt_ge : (μ / 4) * (t : ℝ) ^ 2 ≤ invWeightSum s t := by
    rw [hS_eq t]; nlinarith [Nat.cast_nonneg (α := ℝ) t, hμ.le]
  have hSt_pos : 0 < invWeightSum s t := invWeightSum_pos hs_pos ht1
  have hcard_Kt : ((Finset.Icc K₁ t).card : ℝ) ≤ t := by
    have hsub : (Finset.Icc K₁ t).card ≤ (Finset.Icc 1 t).card := Finset.card_le_card
      fun k hk ↦ Finset.mem_Icc.mpr ⟨hk₁_ge1.trans (Finset.mem_Icc.mp hk).1,
        (Finset.mem_Icc.mp hk).2⟩
    simpa using (Nat.cast_le (α := ℝ)).mpr hsub
  have hupper : ∫ ω, f (invWeightedAvg s (fun k ↦ x k ω) t) ∂P - optimalValue f X ≤
      max D₁ D₂ * ((Real.log (t : ℝ)) ^ (2 * g) / (t : ℝ)) := by
    have hinv_le := fvalues_invWeightedAvg_le hμ hf hg_meas hg_sub ha hsamp hγ_nn hδ_pos hs
      hxk_L2 (fun k _ ↦ hfk_int k) hgnorm_int hxStar ht1
    have h1_eq : ∫ ω, ‖x₁ ω - xStar‖ ^ 2 ∂P = e 1 := by
      dsimp [e, x]; simp only [randIncrementalIter_one]
    have hsp := weightSum_split noiseB (by omega : K₁ - 1 ≤ t)
    simp only [weightSum_apply, show K₁ - 1 + 1 = K₁ by omega] at hsp
    have hpre : (strongStepSeq μ 0)⁻¹ ^ 2 * e 1 + ∑ k ∈ Finset.Icc 1 (K₁ - 1), noiseB k ≤
        CB_const * ((t : ℝ) * (γ t) ^ 2) :=
      (add_le_add le_rfl (Finset.sum_le_sum fun k _ ↦ le_abs_self (noiseB k))).trans
        (le_mul_of_one_le_right hCB_nn
          (one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr ht1) (one_le_pow₀ hγt_ge1)))
    have hCB_lin_nn : 0 ≤ CB_lin := by dsimp [CB_lin]; positivity
    have htail : ∑ k ∈ Finset.Icc K₁ t, noiseB k ≤ CB_lin * (t : ℝ) * (γ t) ^ 2 := by
      have hterm : ∀ k ∈ Finset.Icc K₁ t, noiseB k ≤ CB_lin * (γ t) ^ 2 := fun k hk ↦
        (hnoiseB_le k (Finset.mem_Icc.mp hk).1).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (hγ_nn k (hk₁_ge1.trans (Finset.mem_Icc.mp hk).1))
            (hγ_le_range (hk₁_ge1.trans (Finset.mem_Icc.mp hk).1) (Finset.mem_Icc.mp hk).2) 2)
          hCB_lin_nn)
      calc ∑ k ∈ Finset.Icc K₁ t, noiseB k
        _ ≤ ∑ _k ∈ Finset.Icc K₁ t, CB_lin * (γ t) ^ 2 := Finset.sum_le_sum hterm
        _ = (CB_lin * (γ t) ^ 2) * ((Finset.Icc K₁ t).card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ (CB_lin * (γ t) ^ 2) * (t : ℝ) := mul_le_mul_of_nonneg_left hcard_Kt (by positivity)
        _ = CB_lin * (t : ℝ) * (γ t) ^ 2 := by ring
    have hnum : (strongStepSeq μ 0)⁻¹ ^ 2 * ∫ ω, ‖x₁ ω - xStar‖ ^ 2 ∂P +
        ∑ k ∈ Finset.Icc 1 t, noiseB k ≤ (CB_const + CB_lin) * (t : ℝ) * (γ t) ^ 2 := by
      rw [h1_eq, hsp]; linarith [show (CB_const + CB_lin) * (t : ℝ) * (γ t) ^ 2 =
        CB_const * ((t : ℝ) * (γ t) ^ 2) + CB_lin * (t : ℝ) * (γ t) ^ 2 by ring]
    have h2S_ge : (μ / 2) * (t : ℝ) ^ 2 ≤ 2 * invWeightSum s t := by linarith
    have hstep1 := (hinv_le.trans (div_le_div_of_nonneg_right hnum (by positivity))).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) h2S_ge)
    have hstep2 : ((CB_const + CB_lin) * (t : ℝ) * (γ t) ^ 2) / ((μ / 2) * (t : ℝ) ^ 2) =
        D₁ * ((Real.log (t : ℝ)) ^ (2 * g) / (t : ℝ)) := by
      rw [hγ_sq_eq t ht1]; dsimp [D₁]; field_simp [hμ.ne', ht_pos.ne']
    exact (hstep1.trans_eq hstep2).trans (mul_le_mul_of_nonneg_right (le_max_left D₁ D₂) hrate_nn)
  have hfy_int : ∀ k, 1 ≤ k → Integrable (fun ω ↦ f (euclideanProj X (x k ω))) P := fun k _ ↦
    integrable_obj_of_subgrad_bound hconv hg_sub (memLp_two_euclideanProj X (hxk_L2 k))
      hM₁.le hM₂.le (Filter.Eventually.of_forall fun ω ↦ hlin _ _ (hg_sub _))
  have hdist_est := infDist_invWeightedAvg_le_of_proj_bound hμ hf hβ_pos hg_meas hg_sub ha hne
    (hoffman_feasibleSet hne) hsamp hγ_nn hδ_pos hs hxk_L2 (fun k _ ↦ hfk_int k) hfy_int hk₁_ge1 ht
    (fun k hk ↦ by linarith [(hK₁ k hk).2.1]) (fun k hk ↦ hγ_mono k (hk₁_ge1.trans hk))
    (fun k hk ↦ (hK₁ k hk).2.2) (extraF := fun k ↦ (M₁ ^ 2 / (2 * μ)) * e k)
    (extraG := fun k ↦ 2 * M₁ ^ 2 * e k + 4 * M₀ ^ 2 + 4 * (γ k) ^ 2)
    (fun k hk ↦ by
      have hk1 : 1 ≤ k := hk₁_ge1.trans hk
      have hd_int := integrable_infDist hne (hxk_int k)
      have h := integral_mono (f := fun ω ↦ f (euclideanProj X (x k ω)) - f (x k ω))
        (g := fun ω ↦ M₀ * Metric.infDist (x k ω) X + (M₁ ^ 2 / (2 * μ)) * ‖x k ω - xStar‖ ^ 2)
        ((hfy_int k hk1).sub (hfk_int k))
        ((hd_int.const_mul M₀).add ((hsq_int k).const_mul (M₁ ^ 2 / (2 * μ))))
        fun ω ↦ sub_proj_le_of_linearGrowth hμ hf hg_sub hM₁ hlin hne hcl hXconv hxStar_mem (x k ω)
      rwa [integral_add (hd_int.const_mul _) ((hsq_int k).const_mul _),
        integral_const_mul, integral_const_mul] at h)
    (fun k hk ↦ hgnorm_int k (hk₁_ge1.trans hk))
  let noiseC : ℕ → ℝ := fun k ↦ 2 * (s k)⁻¹ * ((M₁ ^ 2 / (2 * μ)) * e k) + noiseB k
  have hCC_lin_nn : 0 ≤ CC_lin := by dsimp [CC_lin, CB_lin]; positivity
  have hsum_C : ∑ k ∈ Finset.Icc K₁ t, (γ k)⁻¹ * noiseC k ≤ CC_lin * (t : ℝ) * (γ t) ^ 2 := by
    refine (Finset.sum_le_sum fun k hk ↦ ?_).trans (by
      rw [Finset.sum_const, nsmul_eq_mul, show ((Finset.Icc K₁ t).card : ℝ) *
        (CC_lin * (γ t) ^ 2) = (CC_lin * (γ t) ^ 2) * ((Finset.Icc K₁ t).card : ℝ) by ring,
        show CC_lin * (t : ℝ) * (γ t) ^ 2 = (CC_lin * (γ t) ^ 2) * (t : ℝ) by ring]
      exact mul_le_mul_of_nonneg_left hcard_Kt (by positivity))
    rcases Finset.mem_Icc.mp hk with ⟨hkK, hkt⟩
    have hk1 : 1 ≤ k := hk₁_ge1.trans hkK
    have hγk_pos : 0 < γ k := by linarith [(hK₁ k hkK).2.1]
    have hextra : 2 * (s k)⁻¹ * ((M₁ ^ 2 / (2 * μ)) * e k) ≤
        (μ * (M₁ ^ 2 / (2 * μ)) * Ce) * (γ k) ^ 2 := by
      have he_k : (k : ℝ) * e k ≤ Ce * (γ k) ^ 2 := he_bound k hkK
      rw [hs k hk1, inv_div, show 2 * (μ * (k : ℝ) / 2) * ((M₁ ^ 2 / (2 * μ)) * e k) =
        (μ * (M₁ ^ 2 / (2 * μ))) * ((k : ℝ) * e k) by ring]
      exact (mul_le_mul_of_nonneg_left he_k (by positivity : 0 ≤ μ * (M₁ ^ 2 / (2 * μ)))).trans_eq
        (by ring)
    have hnc : noiseC k ≤ CC_lin * (γ k) ^ 2 := by
      dsimp [noiseC]; linarith [hnoiseB_le k hkK,
        show CC_lin * (γ k) ^ 2 = (μ * (M₁ ^ 2 / (2 * μ)) * Ce) * (γ k) ^ 2 + CB_lin * (γ k) ^ 2 by
          dsimp [CC_lin]; ring]
    calc (γ k)⁻¹ * noiseC k ≤ (γ k)⁻¹ * (CC_lin * (γ k) ^ 2) :=
          mul_le_mul_of_nonneg_left hnc (inv_nonneg.mpr hγk_pos.le)
      _ = CC_lin * γ k := by field_simp [hγk_pos.ne']
      _ ≤ CC_lin * γ t := mul_le_mul_of_nonneg_left (hγ_le_range hk1 hkt) hCC_lin_nn
      _ ≤ CC_lin * (γ t) ^ 2 :=
          mul_le_mul_of_nonneg_left (le_self_pow₀ hγt_ge1 (by omega)) hCC_lin_nn
  have hCC_nn : 0 ≤ CC_const := add_nonneg
    (mul_nonneg (invWeightSum_pos hs_pos hk₁_ge1).le
      (integral_nonneg fun _ ↦ Metric.infDist_nonneg))
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg m) hβ_pos.le)
      (inv_nonneg.mpr (hγ_nn K₁ hk₁_ge1))) (sq_nonneg _)) (integral_nonneg fun _ ↦ sq_nonneg _))
  have hdist_rate : ∫ ω, Metric.infDist (invWeightedAvg s (fun k ↦ x k ω) t) X ∂P ≤
      ((4 / μ) * (CC_const + (m : ℝ) * β * CC_lin)) * ((Real.log (t : ℝ)) ^ (2 * g) / (t : ℝ)) := by
    have hsum_noise_eq : ∑ k ∈ Finset.Icc K₁ t, (γ k)⁻¹ *
          (2 * (s k)⁻¹ * ((M₁ ^ 2 / (2 * μ)) * e k) +
            ((s k)⁻¹ * γ k * δ k) / (2 * minConstraintNorm a) +
              (2 * M₁ ^ 2 * e k + 4 * M₀ ^ 2 + 4 * (γ k) ^ 2)) =
        ∑ k ∈ Finset.Icc K₁ t, (γ k)⁻¹ * noiseC k :=
      Finset.sum_congr rfl fun k _ ↦ by dsimp [noiseC, noiseB]; ring
    have h1 : ∫ ω, Metric.infDist (invWeightedAvg s (fun k ↦ x k ω) t) X ∂P ≤
        (CC_const + (m : ℝ) * β * ∑ k ∈ Finset.Icc K₁ t, (γ k)⁻¹ * noiseC k) /
          invWeightSum s t := by
      refine hdist_est.trans_eq ?_
      rw [← hsum_noise_eq]; dsimp only [CC_const, x, X]
      have h_alg : ∀ A B C D E S : ℝ, A / S * B + C / S * D + E / S = (A * B + C * D + E) / S :=
        fun _ _ _ _ _ _ ↦ by ring
      exact h_alg _ _ _ _ _ _
    have hnum : CC_const + (m : ℝ) * β * ∑ k ∈ Finset.Icc K₁ t, (γ k)⁻¹ * noiseC k ≤
        (CC_const + (m : ℝ) * β * CC_lin) * (t : ℝ) * (γ t) ^ 2 := by
      have hm_nn : 0 ≤ (m : ℝ) * β := mul_nonneg (Nat.cast_nonneg m) hβ_pos.le
      linarith [mul_le_mul_of_nonneg_left hsum_C hm_nn,
        le_mul_of_one_le_right hCC_nn
          (one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr ht1) (one_le_pow₀ hγt_ge1 (n := 2))),
        show (CC_const + (m : ℝ) * β * CC_lin) * (t : ℝ) * (γ t) ^ 2 =
          CC_const * ((t : ℝ) * (γ t) ^ 2) + (m : ℝ) * β * (CC_lin * (t : ℝ) * (γ t) ^ 2) by ring]
    have hnum_nn : 0 ≤ (CC_const + (m : ℝ) * β * CC_lin) * (t : ℝ) * (γ t) ^ 2 :=
      mul_nonneg (mul_nonneg (add_nonneg hCC_nn
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg m) hβ_pos.le) hCC_lin_nn)) ht_pos.le) (sq_nonneg _)
    have hstep1 := (h1.trans (div_le_div_of_nonneg_right hnum hSt_pos.le)).trans
      (div_le_div_of_nonneg_left hnum_nn (by positivity) hSt_ge)
    have hstep2 : ((CC_const + (m : ℝ) * β * CC_lin) * (t : ℝ) * (γ t) ^ 2) /
        ((μ / 4) * (t : ℝ) ^ 2) =
        ((4 / μ) * (CC_const + (m : ℝ) * β * CC_lin)) *
          ((Real.log (t : ℝ)) ^ (2 * g) / (t : ℝ)) := by
      rw [hγ_sq_eq t ht1]; field_simp [hμ.ne', ht_pos.ne']
    exact hstep1.trans_eq hstep2
  have hfAv_int := integrable_obj_invWeightedAvg hconv hs_pos (fun k _ ↦ hxk_int k)
    (fun k _ ↦ hfk_int k) ht1
  have hdAv_int := integrable_infDist hne (integrable_invWeightedAvg s (fun k _ ↦ hxk_int k) t)
  have hint_low := integral_mono (hdAv_int.const_mul (-‖gStar‖))
    (hfAv_int.sub (integrable_const (optimalValue f X)))
    fun ω ↦ hlow_pt (invWeightedAvg s (fun k ↦ x k ω) t)
  dsimp only [Pi.sub_apply] at hint_low
  rw [integral_const_mul, integral_sub hfAv_int (integrable_const _)] at hint_low
  simp only [integral_const, probReal_univ, one_smul] at hint_low
  have hmul_g := mul_le_mul_of_nonneg_left hdist_rate (norm_nonneg gStar)
  have hmax_r := mul_le_mul_of_nonneg_right (le_max_right D₁ D₂) hrate_nn
  refine abs_le.mpr ⟨?_, hupper⟩; dsimp [D₂, X] at hmax_r hint_low ⊢; linarith

/-- Near-$O(1 / t)$ convergence rate specialization in the strongly convex case
(`final_revised2.tex`, line 1688): for any $\varepsilon > 0$ and $d > 1$, choosing
$g = \varepsilon / 2$ in `prop_converg_rate_strong` yields
$|\mathbb{E}[f(\bar{x}_t^{\mathrm{av}})] - f^*| = O((\ln t)^\varepsilon / t)$. -/
theorem prop_converg_rate_strong_near_inv {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m : ℕ} [NeZero m]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {μ : ℝ} (hμ : 0 < μ) (hf : StrongConvexOn Set.univ μ f)
    {M₁ M₂ : ℝ} (hgrowth : LinearSubgradGrowth f M₁ M₂)
    {gMap : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_meas : Measurable gMap) (hg_sub : ∀ z, gMap z ∈ subdiff f z)
    {a : Fin m → EuclideanSpace ℝ (Fin n)} (ha : ∀ i, a i ≠ 0) {b : Fin m → ℝ}
    (hne : (feasibleSet a b).Nonempty)
    {ℱ : Filtration ℕ mΩ} {x₁ : Ω → EuclideanSpace ℝ (Fin n)} {idx : ℕ → Ω → Fin m}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hsamp : IsUniformConstraintSampling ℱ x₁ idx P) (hx₁_L2 : MemLp x₁ 2 P)
    {d ε : ℝ} (hd : 1 < d) (hε : 0 < ε) {γ δ s : ℕ → ℝ}
    (hs : ∀ k, 1 ≤ k → s k = 2 / (μ * (k : ℝ))) (hδ : ∀ k, 1 ≤ k → δ k = 1 / (k : ℝ) ^ d)
    (hγ : ∀ k, 1 ≤ k → γ k = (Real.log (k : ℝ)) ^ (ε / 2)) :
    let x := randIncrementalIter gMap γ δ s a b x₁ idx
    (fun t : ℕ ↦ |∫ ω, f (invWeightedAvg s (fun k ↦ x k ω) t) ∂P -
        optimalValue f (feasibleSet a b)|) =O[atTop]
      (fun t : ℕ ↦ (Real.log (t : ℝ)) ^ ε / (t : ℝ)) := by
  refine (prop_converg_rate_strong hμ hf hgrowth hg_meas hg_sub ha hne hsamp hx₁_L2 hd
    (g := ε / 2) (by positivity) hs hδ hγ).congr_right fun t ↦ ?_
  rw [show 2 * (ε / 2) = ε by ring]

end Papers.arxiv_2311_00874
