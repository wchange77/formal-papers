/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Cacciola, Antonio Frangioni, Masoud
   Asgharian, Alireza Ghaffari, Vahid Partovi Nia, "On the Convergence of Stochastic Gradient
   Descent in Low-precision Number Formats", arXiv:2301.01651 (v1),
   https://arxiv.org/abs/2301.01651. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_01651.Defs
public import PaperLib.Optimization.FirstOrder.ConvexProjection
public import PaperLib.Probability.StochasticApproximation.RobbinsSiegmund
public import TauCeti.Probability.Independence.CondExp
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Data.EReal.Basic

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stochastic Convergence Analysis and Optimal Step Size (`arXiv:2301.01651v1`)

Stochastic convergence results from Section 4.2 and Supplementary Materials Section 1 Lemmas 2–3 of
Matteo Cacciola, Antonio Frangioni, Masoud Asgharian, Alireza Ghaffari, and Vahid Partovi Nia,
*On the Convergence of Stochastic Gradient Descent in Low-precision Number Formats*
(`arXiv:2301.01651v1`).

## Main declarations

* `Papers.arxiv_2301_01651.unitNoisyQuasiSubgrad_iff`
* `Papers.arxiv_2301_01651.hu_lemma24_ae`, `hu_lemma24_condExp`,
  `robbins_siegmund_zero_beta`
* `Papers.arxiv_2301_01651.theorem3_of_condExp`, `theorem3_of_indep`, `theorem3`,
  `theorem3_indep`
* `Papers.arxiv_2301_01651.stochErrorBound_stochOptStepSize`, `stochOptStepSize_min`,
  `stochOptStepSize_min_eq_iff`, `stochObjBound_stochOptStepSize_le`, `corollary2`,
  `stochOptStepSize_tendsto_div` (Corollary 2, `main.tex:486-491`)

## Formalization Notes

* `main.tex:1217-1222`: the stated inner product `⟨ĝ(w), w* - w⟩` has the
  opposite sign of Hu–Yu–Li Lemma 2.4 (`⟨ĝ(w), w - w*⟩`), and omits the required measurability
  and integrability hypotheses; formalized via `hu_lemma24_ae` and `hu_lemma24_condExp`.
* `main.tex:1193-1201`: the auxiliary restarted sequence `\tilde{w}_{k+1}` assumes existence of
  `y_δ` with `f(y_δ) = f^* + L δ^p` and uses an inconsistent restart update; replaced by the
  direct stopped process on `E_m = {ω | ∀ j ≤ m, A ≤ f (w (K + j) ω)}` (`theorem3_of_condExp`).
-/

public section

open Filter MeasureTheory PaperLib ProbabilityTheory Set
open scoped InnerProductSpace RealInnerProductSpace Topology ENNReal

namespace Papers.arxiv_2301_01651

/-! ### Definition 4.1, repaired Lemma 7.3, and Lemma 7.4 -/

section PreliminaryLemmas

/-- Characterization of Definition 4.1 (`main.tex:457-464`): `g` is a unit
noisy quasi-subgradient of `f` at `w` under `P` if and only if almost surely `‖g ω‖ = 1` and
`g ω ∈ Optimization.quasiSubdiff f (w ω)`. -/
theorem unitNoisyQuasiSubgrad_iff {Ω₀ H : Type*} {mΩ₀ : MeasurableSpace Ω₀}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {P : Measure Ω₀} {f : H → ℝ}
    {w g : Ω₀ → H} :
    Optimization.IsUnitNoisyQuasiSubgrad P f w g ↔
      ∀ᵐ ω ∂P, ‖g ω‖ = 1 ∧ g ω ∈ Optimization.quasiSubdiff f (w ω) :=
  Optimization.isUnitNoisyQuasiSubgrad_iff_ae_mem_quasiSubdiff

/-- Repaired Lemma 7.3 (`main.tex:1217-1222`, Hu et al. 2016 Lemma 2.4), almost
sure form. -/
theorem hu_lemma24_ae {Ω₀ H : Type*} {mΩ₀ : MeasurableSpace Ω₀}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {P : Measure Ω₀} {f : H → ℝ} {Ω : Set H}
    {p L : ℝ} (hf : Optimization.HasHolderGrowth f Ω p L) {wStar : H}
    (hwStar : wStar ∈ Optimization.argminOn Ω f) {w g : Ω₀ → H}
    (hg : Optimization.IsUnitNoisyQuasiSubgrad P f w g)
    (hfw : ∀ᵐ ω ∂P, sInf (f '' Ω) < f (w ω)) :
    ∀ᵐ ω ∂P, ((f (w ω) - sInf (f '' Ω)) / L) ^ (1 / p) ≤ ⟪g ω, w ω - wStar⟫_ℝ :=
  Optimization.ae_inner_sub_ge_of_hasHolderGrowth hf hwStar hg hfw

/-- Repaired Lemma 7.3 (`main.tex:1217-1222`, Hu et al. 2016 Lemma 2.4),
conditional expectation form. -/
theorem hu_lemma24_condExp {Ω₀ H : Type*} {m mΩ₀ : MeasurableSpace Ω₀}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {P : Measure Ω₀} [IsFiniteMeasure P]
    (hm : m ≤ mΩ₀) {f : H → ℝ} {Ω : Set H} {p L : ℝ}
    (hf : Optimization.HasHolderGrowth f Ω p L) {wStar : H}
    (hwStar : wStar ∈ Optimization.argminOn Ω f) {w g : Ω₀ → H}
    (hg : Optimization.IsUnitNoisyQuasiSubgrad P f w g)
    (hfw : ∀ᵐ ω ∂P, sInf (f '' Ω) < f (w ω))
    (hlhs_sm : StronglyMeasurable[m] (fun ω ↦ ((f (w ω) - sInf (f '' Ω)) / L) ^ (1 / p)))
    (hint : Integrable (fun ω ↦ ⟪g ω, w ω - wStar⟫_ℝ) P) :
    (fun ω ↦ ((f (w ω) - sInf (f '' Ω)) / L) ^ (1 / p)) ≤ᵐ[P]
      P[fun ω ↦ ⟪g ω, w ω - wStar⟫_ℝ | m] :=
  Optimization.le_condExp_inner_sub_of_hasHolderGrowth hm hf hwStar hg hfw hlhs_sm hint

/-- Lemma 7.4 (`main.tex:1225-1233`, Hu et al. 2016 Lemma 2.5): Robbins–Siegmund
convergence theorem with `β = 0`. -/
theorem robbins_siegmund_zero_beta {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀} {P : Measure Ω₀}
    [IsFiniteMeasure P] {ℱ : Filtration ℕ mΩ₀} {Y Z W : ℕ → Ω₀ → ℝ}
    (hY_adp : StronglyAdapted ℱ Y) (hZ_adp : StronglyAdapted ℱ Z)
    (hW_adp : StronglyAdapted ℱ W) (hY_int : ∀ k, Integrable (Y k) P)
    (hY_nn : ∀ k, 0 ≤ᵐ[P] Y k) (hZ_nn : ∀ k, 0 ≤ᵐ[P] Z k) (hW_nn : ∀ k, 0 ≤ᵐ[P] W k)
    (h_ineq : ∀ k, P[Y (k + 1) | ℱ k] ≤ᵐ[P] fun ω ↦ Y k ω - Z k ω + W k ω)
    (hW_sum : ∀ᵐ ω ∂P, Summable (fun k ↦ W k ω)) :
    (∀ᵐ ω ∂P, Summable (fun k ↦ Z k ω)) ∧
      ∀ᵐ ω ∂P, ∃ y ≥ 0, Filter.Tendsto (fun k ↦ Y k ω) Filter.atTop (𝓝 y) := by
  have h_as : MeasureTheory.IsAlmostSupermartingale Y 0 Z W ℱ P := by
    rw [MeasureTheory.isAlmostSupermartingale_iff]
    refine ⟨hY_adp, stronglyAdapted_zero ℝ ℱ, hZ_adp, hW_adp, hY_int, hY_nn,
      fun _ ↦ EventuallyLE.rfl, hZ_nn, hW_nn, fun k ↦ ?_⟩
    filter_upwards [h_ineq k] with ω hω
    simpa only [Pi.zero_apply, add_zero, one_mul] using hω
  exact h_as.ae_summable_and_exists_tendsto (ae_of_all _ fun _ ↦ summable_zero) hW_sum

end PreliminaryLemmas

/-! ### Stochastic convergence theorem (Theorem 3) -/

section Theorem3Helpers

private lemma integrable_of_sq_norm {Ω₀ H : Type*} {mΩ₀ : MeasurableSpace Ω₀}
    {P : Measure Ω₀} [IsFiniteMeasure P] [NormedAddCommGroup H]
    {u : Ω₀ → H} (hu_sm : AEStronglyMeasurable u P)
    (hu2 : Integrable (fun ω ↦ ‖u ω‖ ^ 2) P) : Integrable u P := by
  refine ((integrable_const (1 : ℝ)).add hu2).mono' hu_sm (ae_of_all _ fun ω ↦ ?_)
  dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (‖u ω‖ - 1 / 2)]

private lemma integrable_inner_of_sq_norm {Ω₀ H : Type*} {mΩ₀ : MeasurableSpace Ω₀}
    {P : Measure Ω₀} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {u v : Ω₀ → H} (hu_sm : AEStronglyMeasurable u P) (hv_sm : AEStronglyMeasurable v P)
    (hu2 : Integrable (fun ω ↦ ‖u ω‖ ^ 2) P) (hv2 : Integrable (fun ω ↦ ‖v ω‖ ^ 2) P) :
    Integrable (fun ω ↦ ⟪u ω, v ω⟫_ℝ) P := by
  refine ((hu2.add hv2).div_const 2).mono' (hu_sm.inner hv_sm) (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  calc |⟪u ω, v ω⟫_ℝ| ≤ ‖u ω‖ * ‖v ω‖ := abs_real_inner_le_norm _ _
    _ ≤ (‖u ω‖ ^ 2 + ‖v ω‖ ^ 2) / 2 := by linarith [sq_nonneg (‖u ω‖ - ‖v ω‖)]

private lemma integrable_sq_norm_of_unit {Ω₀ H : Type*} {mΩ₀ : MeasurableSpace Ω₀}
    {P : Measure Ω₀} [IsFiniteMeasure P] [NormedAddCommGroup H]
    {g : Ω₀ → H} (hg_sm : AEStronglyMeasurable g P) (hg1 : ∀ᵐ ω ∂P, ‖g ω‖ = 1) :
    Integrable (fun ω ↦ ‖g ω‖ ^ 2) P := by
  exact (integrable_const (1 : ℝ)).mono' (hg_sm.norm.pow 2)
    (hg1.mono fun _ hω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _), hω, one_pow])

private lemma integrable_norm_sub_sq_iterate {Ω₀ H : Type*} {mΩ₀ : MeasurableSpace Ω₀}
    {P : Measure Ω₀} [IsFiniteMeasure P] {ℱ : Filtration ℕ mΩ₀}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Ω : Set H} (hΩne : Ω.Nonempty) (hΩcl : IsClosed Ω) (hΩcvx : Convex ℝ Ω)
    {wStar : H} (hwStar : wStar ∈ Ω) {η : ℝ} {w g r s : ℕ → Ω₀ → H}
    (hw_adp : StronglyAdapted ℱ w)
    (hw_step : ∀ k ω,
      w (k + 1) ω = Optimization.convexProj Ω (w k ω - η • (g k ω + r k ω) + s k ω))
    (hw0_L2 : Integrable (fun ω ↦ ‖w 0 ω‖ ^ 2) P)
    (hg_sm : ∀ k, AEStronglyMeasurable (g k) P) (hg1 : ∀ k, ∀ᵐ ω ∂P, ‖g k ω‖ = 1)
    (hr_L2 : ∀ k, Integrable (fun ω ↦ ‖r k ω‖ ^ 2) P)
    (hs_L2 : ∀ k, Integrable (fun ω ↦ ‖s k ω‖ ^ 2) P) :
    ∀ k, Integrable (fun ω ↦ ‖w k ω - wStar‖ ^ 2) P := by
  intro k
  induction k with
  | zero =>
    have hsm : AEStronglyMeasurable (fun ω ↦ ‖w 0 ω - wStar‖ ^ 2) P :=
      (((hw_adp 0).mono (ℱ.le 0)).sub stronglyMeasurable_const).aestronglyMeasurable.norm.pow 2
    refine ((hw0_L2.const_mul 2).add (integrable_const (2 * ‖wStar‖ ^ 2))).mono' hsm
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]; dsimp only [Pi.add_apply]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (w 0 ω) wStar) 2
    nlinarith [sq_nonneg (‖w 0 ω‖ - ‖wStar‖)]
  | succ k ih =>
    have hsm : AEStronglyMeasurable (fun ω ↦ ‖w (k + 1) ω - wStar‖ ^ 2) P :=
      (((hw_adp (k + 1)).mono (ℱ.le (k + 1))).sub
        stronglyMeasurable_const).aestronglyMeasurable.norm.pow 2
    have hdom := (((ih.add ((integrable_sq_norm_of_unit (hg_sm k) (hg1 k)).const_mul
      (η ^ 2))).add ((hr_L2 k).const_mul (η ^ 2))).add (hs_L2 k)).const_mul 4
    refine hdom.mono' hsm (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), hw_step k ω]
    have hproj := Optimization.norm_convexProj_sub_sq_add_norm_sq_le hΩne hΩcl hΩcvx
      (w k ω - η • (g k ω + r k ω) + s k ω) hwStar
    set a := w k ω - wStar; set b := -(η • g k ω); set c := -(η • r k ω); set d := s k ω
    have htri : ‖a + b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by
      linarith [norm_add_le (a + b + c) d, norm_add_le (a + b) c, norm_add_le a b]
    have h4 := (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans (by
      nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖a‖ - ‖c‖), sq_nonneg (‖a‖ - ‖d‖),
        sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖b‖ - ‖d‖), sq_nonneg (‖c‖ - ‖d‖)] :
      (‖a‖ + ‖b‖ + ‖c‖ + ‖d‖) ^ 2 ≤ 4 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2))
    simp only [a, b, c, d, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h4
    rw [show a + b + c + d = w k ω - η • (g k ω + r k ω) + s k ω - wStar by
      dsimp [a, b, c, d]; rw [smul_add]; abel] at h4
    dsimp only [Pi.add_apply, d] at hproj ⊢
    linarith [hproj, h4, sq_nonneg ‖Optimization.convexProj Ω
      (w k ω - η • (g k ω + r k ω) + s k ω) - (w k ω - η • (g k ω + r k ω) + s k ω)‖]

private lemma norm_step_expansion {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (η : ℝ) (u g r s : H) :
    ‖u - η • (g + r) + s‖ ^ 2 =
      ‖u‖ ^ 2 - 2 * η * ⟪g, u⟫_ℝ - 2 * η * ⟪u, r⟫_ℝ + 2 * ⟪u, s⟫_ℝ +
        η ^ 2 * ‖g‖ ^ 2 + η ^ 2 * ‖r‖ ^ 2 + ‖s‖ ^ 2 +
        2 * η ^ 2 * ⟪g, r⟫_ℝ - 2 * η * ⟪g, s⟫_ℝ - 2 * η * ⟪r, s⟫_ℝ := by
  rw [show u - η • (g + r) + s = u + (s - η • (g + r)) by abel, norm_add_sq_real]
  have h2 : ‖s - η • (g + r)‖ ^ 2 =
      ‖s‖ ^ 2 - 2 * η * (⟪g, s⟫_ℝ + ⟪r, s⟫_ℝ) + η ^ 2 * (‖g‖ ^ 2 + 2 * ⟪g, r⟫_ℝ + ‖r‖ ^ 2) := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_add_sq_real,
      real_inner_smul_right, inner_add_right, real_inner_comm s g, real_inner_comm s r]
    ring
  have h3 : ⟪u, s - η • (g + r)⟫_ℝ = ⟪u, s⟫_ℝ - η * (⟪g, u⟫_ℝ + ⟪u, r⟫_ℝ) := by
    rw [inner_sub_right, real_inner_smul_right, inner_add_right, real_inner_comm u g]
  rw [h2, h3]; ring

private lemma condExp_mul_eq_zero {Ω₀ : Type*} {m mΩ₀ : MeasurableSpace Ω₀}
    {P : Measure Ω₀} (c : ℝ) {φ : Ω₀ → ℝ} (h : P[φ | m] =ᵐ[P] 0) :
    P[fun ω ↦ c * φ ω | m] =ᵐ[P] 0 := by
  filter_upwards [condExp_smul (μ := P) c φ m, h] with ω hc hz
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hc hz ⊢
  change P[c • φ | m] ω = 0
  rw [hc, hz, mul_zero]

private lemma condExp_inner_left_eq_zero {Ω₀ H : Type*} {m mΩ₀ : MeasurableSpace Ω₀}
    {P : Measure Ω₀} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {u v : Ω₀ → H} (hu_sm : StronglyMeasurable[m] u)
    (huv_int : Integrable (fun ω ↦ ⟪u ω, v ω⟫_ℝ) P) (hv_int : Integrable v P)
    (hv_ce : P[v | m] =ᵐ[P] 0) :
    P[fun ω ↦ ⟪u ω, v ω⟫_ℝ | m] =ᵐ[P] 0 := by
  have hpull : P[fun ω ↦ ⟪u ω, v ω⟫_ℝ | m] =ᵐ[P] fun ω ↦ ⟪u ω, P[v | m] ω⟫_ℝ :=
    condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hu_sm huv_int hv_int
  filter_upwards [hpull, hv_ce] with ω h1 h2
  simp only [Pi.zero_apply] at h2 ⊢
  rw [h1, h2, inner_zero_right]

private lemma one_step_condExp_le {Ω₀ H : Type*} {mΩ₀ : MeasurableSpace Ω₀}
    {P : Measure Ω₀} [IsFiniteMeasure P] {ℱ : Filtration ℕ mΩ₀}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Ω : Set H} (hΩne : Ω.Nonempty) (hΩcl : IsClosed Ω) (hΩcvx : Convex ℝ Ω)
    {wStar : H} (hwStar : wStar ∈ Ω) {η V W : ℝ} {w g r s : ℕ → Ω₀ → H}
    (hw_adp : StronglyAdapted ℱ w)
    (hw_step : ∀ k ω,
      w (k + 1) ω = Optimization.convexProj Ω (w k ω - η • (g k ω + r k ω) + s k ω))
    (hw_L2 : ∀ k, Integrable (fun ω ↦ ‖w k ω - wStar‖ ^ 2) P)
    (hg_sm : ∀ k, AEStronglyMeasurable (g k) P) (hg1 : ∀ k, ∀ᵐ ω ∂P, ‖g k ω‖ = 1)
    (hr_sm : ∀ k, AEStronglyMeasurable (r k) P) (hs_sm : ∀ k, AEStronglyMeasurable (s k) P)
    (hr_L2 : ∀ k, Integrable (fun ω ↦ ‖r k ω‖ ^ 2) P)
    (hs_L2 : ∀ k, Integrable (fun ω ↦ ‖s k ω‖ ^ 2) P)
    (hr_ce : ∀ k, P[r k | ℱ k] =ᵐ[P] 0) (hs_ce : ∀ k, P[s k | ℱ k] =ᵐ[P] 0)
    (hr_sq_ce : ∀ k, P[fun ω ↦ ‖r k ω‖ ^ 2 | ℱ k] ≤ᵐ[P] fun _ ↦ V)
    (hs_sq_ce : ∀ k, P[fun ω ↦ ‖s k ω‖ ^ 2 | ℱ k] ≤ᵐ[P] fun _ ↦ W)
    (hgr_ce : ∀ k, P[fun ω ↦ ⟪g k ω, r k ω⟫_ℝ | ℱ k] =ᵐ[P] 0)
    (hgs_ce : ∀ k, P[fun ω ↦ ⟪g k ω, s k ω⟫_ℝ | ℱ k] =ᵐ[P] 0)
    (hrs_ce : ∀ k, P[fun ω ↦ ⟪r k ω, s k ω⟫_ℝ | ℱ k] =ᵐ[P] 0) (k : ℕ) :
    P[fun ω ↦ ‖w (k + 1) ω - wStar‖ ^ 2 | ℱ k] ≤ᵐ[P]
      fun ω ↦ ‖w k ω - wStar‖ ^ 2 -
        2 * η * P[fun ω' ↦ ⟪g k ω', w k ω' - wStar⟫_ℝ | ℱ k] ω + η ^ 2 * (1 + V) + W := by
  have hu_sm : StronglyMeasurable[ℱ k] (fun ω ↦ w k ω - wStar) :=
    (hw_adp k).sub stronglyMeasurable_const
  have hu_ae : AEStronglyMeasurable (fun ω ↦ w k ω - wStar) P :=
    (hu_sm.mono (ℱ.le k)).aestronglyMeasurable
  have hg_sq := integrable_sq_norm_of_unit (hg_sm k) (hg1 k)
  have hint_r := integrable_of_sq_norm (hr_sm k) (hr_L2 k)
  have hint_s := integrable_of_sq_norm (hs_sm k) (hs_L2 k)
  have hint_gu := integrable_inner_of_sq_norm (hg_sm k) hu_ae hg_sq (hw_L2 k)
  have hint_ur := integrable_inner_of_sq_norm hu_ae (hr_sm k) (hw_L2 k) (hr_L2 k)
  have hint_us := integrable_inner_of_sq_norm hu_ae (hs_sm k) (hw_L2 k) (hs_L2 k)
  have hint_gr := integrable_inner_of_sq_norm (hg_sm k) (hr_sm k) hg_sq (hr_L2 k)
  have hint_gs := integrable_inner_of_sq_norm (hg_sm k) (hs_sm k) hg_sq (hs_L2 k)
  have hint_rs := integrable_inner_of_sq_norm (hr_sm k) (hs_sm k) (hr_L2 k) (hs_L2 k)
  let t1 : Ω₀ → ℝ := (fun ω ↦ ‖w k ω - wStar‖ ^ 2) +
    (fun ω ↦ (-2 * η) * ⟪g k ω, w k ω - wStar⟫_ℝ) + fun _ ↦ η ^ 2
  let t2 : Ω₀ → ℝ := (fun ω ↦ (-2 * η) * ⟪w k ω - wStar, r k ω⟫_ℝ) +
    fun ω ↦ 2 * ⟪w k ω - wStar, s k ω⟫_ℝ
  let t3 : Ω₀ → ℝ := (fun ω ↦ η ^ 2 * ‖r k ω‖ ^ 2) + fun ω ↦ ‖s k ω‖ ^ 2
  let t4 : Ω₀ → ℝ := (fun ω ↦ (2 * η ^ 2) * ⟪g k ω, r k ω⟫_ℝ) +
    (fun ω ↦ (-2 * η) * ⟪g k ω, s k ω⟫_ℝ) + fun ω ↦ (-2 * η) * ⟪r k ω, s k ω⟫_ℝ
  have h1_int : Integrable t1 P :=
    ((hw_L2 k).add (hint_gu.const_mul (-2 * η))).add (integrable_const _)
  have h2_int : Integrable t2 P := (hint_ur.const_mul (-2 * η)).add (hint_us.const_mul 2)
  have h3_int : Integrable t3 P := ((hr_L2 k).const_mul (η ^ 2)).add (hs_L2 k)
  have h4_int : Integrable t4 P :=
    ((hint_gr.const_mul (2 * η ^ 2)).add (hint_gs.const_mul (-2 * η))).add
      (hint_rs.const_mul (-2 * η))
  have hpt : (fun ω ↦ ‖w (k + 1) ω - wStar‖ ^ 2) ≤ᵐ[P] t1 + t2 + t3 + t4 := by
    filter_upwards [hg1 k] with ω hgω
    rw [hw_step k ω]
    have hproj := Optimization.norm_convexProj_sub_sq_add_norm_sq_le hΩne hΩcl hΩcvx
      (w k ω - η • (g k ω + r k ω) + s k ω) hwStar
    have hexp := norm_step_expansion η (w k ω - wStar) (g k ω) (r k ω) (s k ω)
    rw [hgω, one_pow, mul_one] at hexp
    have heq_rhs : (t1 + t2 + t3 + t4) ω =
        ‖(w k ω - wStar) - η • (g k ω + r k ω) + s k ω‖ ^ 2 := by
      simp only [Pi.add_apply, t1, t2, t3, t4, hexp]; ring
    rw [show w k ω - η • (g k ω + r k ω) + s k ω - wStar =
        (w k ω - wStar) - η • (g k ω + r k ω) + s k ω by abel] at hproj
    linarith [hproj, heq_rhs, sq_nonneg ‖Optimization.convexProj Ω
      (w k ω - η • (g k ω + r k ω) + s k ω) - (w k ω - η • (g k ω + r k ω) + s k ω)‖]
  have hmono := condExp_mono (m := ℱ k) (hw_L2 (k + 1))
    (((h1_int.add h2_int).add h3_int).add h4_int) hpt
  have hc1 : P[t1 | ℱ k] =ᵐ[P]
      fun ω ↦ ‖w k ω - wStar‖ ^ 2 - 2 * η * P[fun ω' ↦ ⟪g k ω', w k ω' - wStar⟫_ℝ | ℱ k] ω +
        η ^ 2 := by
    have c1 : P[fun ω ↦ ‖w k ω - wStar‖ ^ 2 | ℱ k] = fun ω ↦ ‖w k ω - wStar‖ ^ 2 :=
      condExp_of_stronglyMeasurable (ℱ.le k) (hu_sm.norm.pow 2) (hw_L2 k)
    have c2 : P[fun ω ↦ (-2 * η) * ⟪g k ω, w k ω - wStar⟫_ℝ | ℱ k] =ᵐ[P]
        (-2 * η) • P[fun ω ↦ ⟪g k ω, w k ω - wStar⟫_ℝ | ℱ k] := condExp_smul (-2 * η) _ (ℱ k)
    filter_upwards [condExp_add ((hw_L2 k).add (hint_gu.const_mul (-2 * η))) (integrable_const _)
        (ℱ k), condExp_add (hw_L2 k) (hint_gu.const_mul (-2 * η)) (ℱ k), c2] with ω ha hb hgu
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ha hb hgu
    rw [ha, hb, c1, hgu, condExp_const (ℱ.le k) (η ^ 2)]; ring
  have hc2 : P[t2 | ℱ k] =ᵐ[P] 0 := by
    filter_upwards [condExp_add (hint_ur.const_mul (-2 * η)) (hint_us.const_mul 2) (ℱ k),
      condExp_mul_eq_zero (-2 * η) (condExp_inner_left_eq_zero hu_sm hint_ur hint_r (hr_ce k)),
      condExp_mul_eq_zero 2 (condExp_inner_left_eq_zero hu_sm hint_us hint_s (hs_ce k))]
      with ω hs ha hb
    simp only [Pi.add_apply, Pi.zero_apply] at hs ha hb ⊢; rw [hs, ha, hb, add_zero]
  have hc3 : P[t3 | ℱ k] ≤ᵐ[P] fun _ ↦ η ^ 2 * V + W := by
    have c1 : P[fun ω ↦ η ^ 2 * ‖r k ω‖ ^ 2 | ℱ k] =ᵐ[P]
        (η ^ 2) • P[fun ω ↦ ‖r k ω‖ ^ 2 | ℱ k] := condExp_smul (η ^ 2) _ (ℱ k)
    filter_upwards [condExp_add ((hr_L2 k).const_mul (η ^ 2)) (hs_L2 k) (ℱ k), c1,
      hr_sq_ce k, hs_sq_ce k] with ω hs ha hr hs_le
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hs ha
    rw [hs, ha]; exact add_le_add (mul_le_mul_of_nonneg_left hr (sq_nonneg η)) hs_le
  have hc4 : P[t4 | ℱ k] =ᵐ[P] 0 := by
    filter_upwards [condExp_add ((hint_gr.const_mul (2 * η ^ 2)).add
        (hint_gs.const_mul (-2 * η))) (hint_rs.const_mul (-2 * η)) (ℱ k),
      condExp_add (hint_gr.const_mul (2 * η ^ 2)) (hint_gs.const_mul (-2 * η)) (ℱ k),
      condExp_mul_eq_zero (2 * η ^ 2) (hgr_ce k), condExp_mul_eq_zero (-2 * η) (hgs_ce k),
      condExp_mul_eq_zero (-2 * η) (hrs_ce k)] with ω ha hb h1 h2 h3
    simp only [Pi.add_apply, Pi.zero_apply] at ha hb h1 h2 h3 ⊢
    rw [ha, hb, h1, h2, h3, add_zero, add_zero]
  filter_upwards [hmono, condExp_add ((h1_int.add h2_int).add h3_int) h4_int (ℱ k),
    condExp_add (h1_int.add h2_int) h3_int (ℱ k), condExp_add h1_int h2_int (ℱ k),
    hc1, hc2, hc3, hc4] with ω hm sa sb sc h1 h2 h3 h4
  simp only [Pi.add_apply, Pi.zero_apply] at sa sb sc h2 h4
  rw [sa, sb, sc, h1, h2, h4] at hm; linarith

private lemma ereal_le_coe_of_forall_pos_add {a : EReal} {r : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → a ≤ ((r + ε : ℝ) : EReal)) : a ≤ (r : EReal) := by
  by_contra hlt; push Not at hlt
  cases a using EReal.rec with
  | bot => exact absurd hlt (not_lt_of_ge bot_le)
  | top => exact EReal.coe_ne_top _ (top_le_iff.mp (h 1 zero_lt_one))
  | coe x =>
    rw [EReal.coe_lt_coe_iff] at hlt
    linarith [EReal.coe_le_coe_iff.mp (h ((x - r) / 2) (by linarith))]

end Theorem3Helpers

section Theorem3

/-- **Theorem 4.3 (`main.tex:468-472`) under conditional expectation
assumptions** on a complete real inner product space `H`. -/
theorem theorem3_of_condExp {Ω₀ H : Type*} {mΩ₀ : MeasurableSpace Ω₀} {P : Measure Ω₀}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ₀}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H]
    {f : H → ℝ} {Ω : Set H} {p L η V W : ℝ}
    (hf_meas : Measurable f) (hΩcl : IsClosed Ω) (hΩcvx : Convex ℝ Ω)
    (hf_hg : Optimization.HasHolderGrowth f Ω p L) (hη : 0 < η)
    {w g r s : ℕ → Ω₀ → H} (hw_adp : StronglyAdapted ℱ w)
    (hw_step : ∀ k ω,
      w (k + 1) ω = Optimization.convexProj Ω (w k ω - η • (g k ω + r k ω) + s k ω))
    (hw0_L2 : Integrable (fun ω ↦ ‖w 0 ω‖ ^ 2) P) (hg_sm : ∀ k, AEStronglyMeasurable (g k) P)
    (hg_qsg : ∀ k, Optimization.IsUnitNoisyQuasiSubgrad P f (w k) (g k))
    (hr_sm : ∀ k, AEStronglyMeasurable (r k) P) (hs_sm : ∀ k, AEStronglyMeasurable (s k) P)
    (hr_L2 : ∀ k, Integrable (fun ω ↦ ‖r k ω‖ ^ 2) P)
    (hs_L2 : ∀ k, Integrable (fun ω ↦ ‖s k ω‖ ^ 2) P)
    (hr_ce : ∀ k, P[r k | ℱ k] =ᵐ[P] 0) (hs_ce : ∀ k, P[s k | ℱ k] =ᵐ[P] 0)
    (hr_sq_ce : ∀ k, P[fun ω ↦ ‖r k ω‖ ^ 2 | ℱ k] ≤ᵐ[P] fun _ ↦ V)
    (hs_sq_ce : ∀ k, P[fun ω ↦ ‖s k ω‖ ^ 2 | ℱ k] ≤ᵐ[P] fun _ ↦ W)
    (hgr_ce : ∀ k, P[fun ω ↦ ⟪g k ω, r k ω⟫_ℝ | ℱ k] =ᵐ[P] 0)
    (hgs_ce : ∀ k, P[fun ω ↦ ⟪g k ω, s k ω⟫_ℝ | ℱ k] =ᵐ[P] 0)
    (hrs_ce : ∀ k, P[fun ω ↦ ⟪r k ω, s k ω⟫_ℝ | ℱ k] =ᵐ[P] 0) :
    (∀ᵐ ω ∂P, ∀ ε > 0, ∃ᶠ k in Filter.atTop,
      f (w k ω) < sInf (f '' Ω) + L * (stochErrorBound V W η) ^ p + ε) ∧
    (∀ᵐ ω ∂P, Filter.liminf (fun k ↦ (f (w k ω) : EReal)) Filter.atTop ≤
      ((sInf (f '' Ω) + L * (stochErrorBound V W η) ^ p : ℝ) : EReal)) ∧
    (∀ᵐ ω ∂P, Filter.liminf (fun k ↦ f (w k ω)) Filter.atTop ≤
      sInf (f '' Ω) + L * (stochErrorBound V W η) ^ p) := by
  let wStar : H := hf_hg.nonempty_argminOn.some
  have hwStar_min : wStar ∈ Optimization.argminOn Ω f := hf_hg.nonempty_argminOn.some_mem
  have hwStar_mem : wStar ∈ Ω := Optimization.argminOn_subset Ω f hwStar_min
  have hΩne : Ω.Nonempty := ⟨wStar, hwStar_mem⟩
  have hg1 : ∀ k, ∀ᵐ ω ∂P, ‖g k ω‖ = 1 := fun k ↦
    (unitNoisyQuasiSubgrad_iff.mp (hg_qsg k)).mono fun _ h ↦ h.1
  have hV : 0 ≤ V := ((condExp_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)).trans
    (hr_sq_ce 0)).exists.choose_spec
  have hW : 0 ≤ W := ((condExp_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)).trans
    (hs_sq_ce 0)).exists.choose_spec
  have hw_L2 := integrable_norm_sub_sq_iterate hΩne hΩcl hΩcvx hwStar_mem hw_adp hw_step hw0_L2
    hg_sm hg1 hr_L2 hs_L2
  let fStar : ℝ := sInf (f '' Ω); let B : ℝ := stochErrorBound V W η; have hp_pos := hf_hg.pos_exp
  have hB_pos : 0 < B := by
    change 0 < stochErrorBound V W η; rw [stochErrorBound_def]
    linarith [mul_pos (half_pos hη) (by linarith : 0 < 1 + V),
      div_nonneg hW (by positivity : 0 ≤ 2 * η)]
  have hae_lt : ∀ (K : ℕ) (δ : ℝ), 0 < δ → ∀ᵐ ω ∂P,
      ∃ k ≥ K, f (w k ω) < fStar + L * (B + δ) ^ p := by
    intro K δ hδ
    let A : ℝ := fStar + L * (B + δ) ^ p
    have hfStar_lt_A : fStar < A := by
      change fStar < fStar + L * (B + δ) ^ p
      linarith [mul_pos hf_hg.pos_const (Real.rpow_pos_of_pos (add_pos hB_pos hδ) p)]
    let 𝒢 : Filtration ℕ mΩ₀ :=
      ⟨fun m ↦ ℱ (K + m), fun _ _ hmn ↦ ℱ.mono (Nat.add_le_add_left hmn K),
        fun m ↦ ℱ.le (K + m)⟩
    let E : ℕ → Set Ω₀ := fun m ↦ {ω : Ω₀ | ∀ j ≤ m, A ≤ f (w (K + j) ω)}
    have hE_anti : ∀ m, E (m + 1) ⊆ E m := fun m ω hω j hj ↦ hω j (hj.trans m.le_succ)
    have hE_meas : ∀ m, MeasurableSet[𝒢 m] (E m) := fun m ↦ by
      have heq : E m = ⋂ j ∈ Finset.range (m + 1), {ω : Ω₀ | A ≤ f (w (K + j) ω)} := by
        ext ω; simp only [E, Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_range, Nat.lt_succ_iff]
      rw [heq]
      refine MeasurableSet.biInter (Finset.range (m + 1)).countable_toSet fun j hj ↦ ?_
      exact measurableSet_le measurable_const (hf_meas.comp ((hw_adp (K + j)).measurable.mono
        (ℱ.mono (Nat.add_le_add_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) K)) le_rfl))
    let Y : ℕ → Ω₀ → ℝ := fun m ↦ (E m).indicator (fun ω ↦ ‖w (K + m) ω - wStar‖ ^ 2)
    let Z : ℕ → Ω₀ → ℝ := fun m ↦ (E m).indicator (fun _ ↦ 2 * η * δ)
    have hY_adp : StronglyAdapted 𝒢 Y := fun m ↦
      (((hw_adp (K + m)).sub stronglyMeasurable_const).norm.pow 2).indicator (hE_meas m)
    have hZ_adp : StronglyAdapted 𝒢 Z := fun m ↦ stronglyMeasurable_const.indicator (hE_meas m)
    have hY_int : ∀ m, Integrable (Y m) P := fun m ↦
      (hw_L2 (K + m)).indicator (𝒢.le m _ (hE_meas m))
    have h_ineq : ∀ m, P[Y (m + 1) | 𝒢 m] ≤ᵐ[P] fun ω ↦ Y m ω - Z m ω + (0 : ℕ → Ω₀ → ℝ) m ω := by
      intro m
      let k : ℕ := K + m
      have hY_le : Y (m + 1) ≤ᵐ[P] (E m).indicator (fun ω ↦ ‖w (k + 1) ω - wStar‖ ^ 2) :=
        ae_of_all _ fun ω ↦ by
          change (E (m + 1)).indicator (fun ω' ↦ ‖w (K + (m + 1)) ω' - wStar‖ ^ 2) ω ≤ _
          rw [show K + (m + 1) = k + 1 from (Nat.add_assoc K m 1).symm]
          by_cases hω1 : ω ∈ E (m + 1)
          · rw [Set.indicator_of_mem hω1, Set.indicator_of_mem (hE_anti m hω1)]
          · rw [Set.indicator_of_notMem hω1]; exact Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) ω
      have hcond_le1 := condExp_mono (m := 𝒢 m) (hY_int (m + 1))
        ((hw_L2 (k + 1)).indicator (𝒢.le m _ (hE_meas m))) hY_le
      have hcond_ind : P[(E m).indicator (fun ω ↦ ‖w (k + 1) ω - wStar‖ ^ 2) | 𝒢 m] =ᵐ[P]
          (E m).indicator (P[fun ω ↦ ‖w (k + 1) ω - wStar‖ ^ 2 | ℱ k]) :=
        condExp_indicator (hw_L2 (k + 1)) (hE_meas m)
      have hstep := one_step_condExp_le hΩne hΩcl hΩcvx hwStar_mem hw_adp hw_step hw_L2
        hg_sm hg1 hr_sm hs_sm hr_L2 hs_L2 hr_ce hs_ce hr_sq_ce hs_sq_ce hgr_ce hgs_ce hrs_ce k
      have hhu_ind : (E m).indicator (fun ω ↦ ((f (w k ω) - fStar) / L) ^ (1 / p)) ≤ᵐ[P]
          (E m).indicator (P[fun ω' ↦ ⟪g k ω', w k ω' - wStar⟫_ℝ | ℱ k]) := by
        let φ : Ω₀ → ℝ := (E m).indicator (fun ω ↦ ((f (w k ω) - fStar) / L) ^ (1 / p))
        let ψ : Ω₀ → ℝ := (E m).indicator (fun ω ↦ ⟪g k ω, w k ω - wStar⟫_ℝ)
        have hφ_sm : StronglyMeasurable[ℱ k] φ := ((((hf_meas.comp
          (hw_adp k).measurable).sub_const fStar).div_const L).pow_const
          (1 / p)).stronglyMeasurable.indicator (hE_meas m)
        have hu_ae : AEStronglyMeasurable (fun ω ↦ w k ω - wStar) P :=
          (((hw_adp k).sub stronglyMeasurable_const).mono (ℱ.le k)).aestronglyMeasurable
        have hinner_int := integrable_inner_of_sq_norm (hg_sm k) hu_ae
          (integrable_sq_norm_of_unit (hg_sm k) (hg1 k)) (hw_L2 k)
        have hψ_int : Integrable ψ P := hinner_int.indicator (𝒢.le m _ (hE_meas m))
        have hφ_le_ψ : φ ≤ᵐ[P] ψ := by
          filter_upwards [unitNoisyQuasiSubgrad_iff.mp (hg_qsg k)] with ω ⟨hgn, hgq⟩
          by_cases hω : ω ∈ E m
          · simp only [φ, ψ, Set.indicator_of_mem hω]
            exact Optimization.inner_sub_ge_of_mem_quasiSubdiff_of_hasHolderGrowth hf_hg
              hwStar_min (lt_of_lt_of_le hfStar_lt_A (hω m le_rfl)) hgq hgn
          · simp only [φ, ψ, Set.indicator_of_notMem hω, le_refl]
        have hφ_int : Integrable φ P := by
          refine hψ_int.mono' ((hφ_sm.mono (ℱ.le k)).aestronglyMeasurable) ?_
          filter_upwards [hφ_le_ψ] with ω hle
          have hnn : 0 ≤ φ ω := Set.indicator_nonneg (fun ω' hω' ↦
            Real.rpow_nonneg (div_nonneg (by linarith [hω' m le_rfl]) hf_hg.pos_const.le) _) ω
          rw [Real.norm_of_nonneg hnn]; exact hle
        have hcond_φ : P[φ | ℱ k] = φ := condExp_of_stronglyMeasurable (ℱ.le k) hφ_sm hφ_int
        filter_upwards [condExp_mono hφ_int hψ_int hφ_le_ψ,
          condExp_indicator hinner_int (hE_meas m)] with ω h1 h2
        rw [hcond_φ] at h1; exact h1.trans_eq h2
      filter_upwards [hcond_le1, hcond_ind, hstep, hhu_ind] with ω h1 h2 h3 h4
      simp only [Pi.zero_apply, add_zero]
      have h12 := h1.trans_eq h2
      by_cases hω : ω ∈ E m
      · simp only [Y, Z, Set.indicator_of_mem hω] at h12 h4 ⊢
        have hdiv : (B + δ) ^ p ≤ (f (w k ω) - fStar) / L := by
          rw [le_div_iff₀ hf_hg.pos_const]
          have hA : fStar + L * (B + δ) ^ p ≤ f (w k ω) := hω m le_rfl; linarith
        have hpow : B + δ ≤ ((f (w k ω) - fStar) / L) ^ (1 / p) := by
          have hBδ : 0 ≤ B + δ := (add_pos hB_pos hδ).le
          have hle := Real.rpow_le_rpow (Real.rpow_nonneg hBδ p) hdiv
            (div_nonneg zero_le_one hp_pos.le)
          rw [one_div, Real.rpow_rpow_inv hBδ hp_pos.ne'] at hle; rwa [one_div]
        have h2η := mul_le_mul_of_nonneg_left (hpow.trans h4) (by positivity : 0 ≤ 2 * η)
        have hB_eq : 2 * η * B = η ^ 2 * (1 + V) + W := by
          dsimp [B]; rw [stochErrorBound_def]; field_simp [hη.ne']
        linarith
      · simp only [Y, Z, Set.indicator_of_notMem hω, sub_zero] at h12 ⊢; exact h12
    have hRS := robbins_siegmund_zero_beta hY_adp hZ_adp (stronglyAdapted_zero ℝ 𝒢) hY_int
      (fun _ ↦ ae_of_all _ fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _)
      (fun _ ↦ ae_of_all _ fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) _)
      (fun _ ↦ EventuallyLE.rfl) h_ineq (ae_of_all _ fun _ ↦ summable_zero)
    filter_upwards [hRS.1] with ω hZ_sum
    by_contra hnone; push Not at hnone
    have hconst : (fun m ↦ Z m ω) = fun _ ↦ 2 * η * δ := by
      ext m; exact Set.indicator_of_mem (fun j _ ↦ hnone (K + j) (Nat.le_add_right K j)) _
    rw [hconst] at hZ_sum
    have h0 := tendsto_nhds_unique tendsto_const_nhds hZ_sum.tendsto_atTop_zero
    linarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hη) hδ]
  have hfreq : ∀ᵐ ω ∂P, ∀ ε > 0, ∃ᶠ k in Filter.atTop, f (w k ω) < fStar + L * B ^ p + ε := by
    have hae_grid : ∀ n : ℕ, ∀ᵐ ω ∂P, ∀ q : ℕ,
        ∃ k ≥ n + 1, f (w k ω) < fStar + L * (B + 1 / (q + 1 : ℝ)) ^ p :=
      fun n ↦ ae_all_iff.mpr fun q ↦ hae_lt (n + 1) (1 / (q + 1 : ℝ)) (by positivity)
    filter_upwards [ae_all_iff.mpr hae_grid] with ω hω ε hε
    have htend : Filter.Tendsto (fun q : ℕ ↦ B + 1 / (q + 1 : ℝ)) Filter.atTop (𝓝 B) := by
      simpa only [add_zero] using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds))
    have hcont : ContinuousAt (fun x : ℝ ↦ L * x ^ p) B :=
      continuousAt_const.mul (Real.continuousAt_rpow_const B p (Or.inl hB_pos.ne'))
    obtain ⟨q, hq⟩ := ((hcont.tendsto.comp htend).eventually
      (Iio_mem_nhds (lt_add_of_pos_right (L * B ^ p) hε))).exists
    dsimp only [Function.comp_apply] at hq
    rw [Filter.frequently_atTop]; intro N; obtain ⟨k, hkN, hk⟩ := hω N q
    exact ⟨k, le_trans (Nat.le_succ N) hkN, lt_trans hk (by linarith)⟩
  have hereal : ∀ᵐ ω ∂P, Filter.liminf (fun k ↦ (f (w k ω) : EReal)) Filter.atTop ≤
      ((fStar + L * B ^ p : ℝ) : EReal) := by
    filter_upwards [hfreq] with ω hω
    exact ereal_le_coe_of_forall_pos_add fun ε hε ↦ Filter.liminf_le_of_frequently_le'
      ((hω ε hε).mono fun k hk ↦ EReal.coe_le_coe_iff.mpr hk.le)
  have hreal : ∀ᵐ ω ∂P, Filter.liminf (fun k ↦ f (w k ω)) Filter.atTop ≤ fStar + L * B ^ p := by
    filter_upwards [hfreq] with ω hω
    have hbdd : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop (fun k ↦ f (w k ω)) := by
      refine Filter.isBoundedUnder_of_eventually_ge (a := fStar)
        (Filter.eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
      obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk; rw [hw_step k' ω]
      exact Optimization.sInf_image_le_of_mem hf_hg.nonempty_argminOn
        (Optimization.convexProj_mem hΩne hΩcl hΩcvx _)
    have hcobdd : Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop (fun k ↦ f (w k ω)) :=
      Filter.IsCoboundedUnder.of_frequently_le (a := fStar + L * B ^ p + 1)
        ((hω 1 zero_lt_one).mono fun k hk ↦ hk.le)
    rw [Filter.liminf_le_iff hcobdd hbdd]
    exact fun y hy ↦ (hω (y - (fStar + L * B ^ p)) (sub_pos.mpr hy)).mono fun k hk ↦ by linarith
  exact ⟨hfreq, hereal, hreal⟩

private lemma condExp_inner_proj_eq_zero_of_indep {Ω₀ H : Type*} {mF mΩ₀ : MeasurableSpace Ω₀}
    {P : Measure Ω₀} [IsProbabilityMeasure P]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    (hmF : mF ≤ mΩ₀) {g r s : Ω₀ → H}
    (hg_meas : Measurable g) (hg_L2 : Integrable (fun ω ↦ ‖g ω‖ ^ 2) P)
    (hr_meas : Measurable r) (hs_meas : Measurable s)
    (pick : H × H →L[ℝ] H) (hp_L2 : Integrable (fun ω ↦ ‖pick (r ω, s ω)‖ ^ 2) P)
    (hindep : ProbabilityTheory.Indep
      (MeasurableSpace.comap (fun ω ↦ (r ω, s ω)) inferInstance)
      (mF ⊔ MeasurableSpace.comap g inferInstance) P)
    (hp_mean : ∫ ω, pick (r ω, s ω) ∂P = 0) :
    P[fun ω ↦ ⟪g ω, pick (r ω, s ω)⟫_ℝ | mF] =ᵐ[P] 0 := by
  let Y : Ω₀ → H × H := fun ω ↦ (r ω, s ω)
  have hF_sm : StronglyMeasurable (fun p : H × (H × H) ↦ ⟪p.1, pick p.2⟫_ℝ) :=
    (continuous_fst.inner (pick.continuous.comp continuous_snd)).measurable.stronglyMeasurable
  have hm2 : mF ⊔ MeasurableSpace.comap g inferInstance ≤ mΩ₀ := sup_le hmF hg_meas.comap_le
  have hY_meas : Measurable Y := hr_meas.prodMk hs_meas
  have hp_sm : AEStronglyMeasurable (fun ω ↦ pick (Y ω)) P :=
    (pick.continuous.measurable.comp hY_meas).stronglyMeasurable.aestronglyMeasurable
  have hce_m2 := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    hm2 (measurable_iff_comap_le.mpr le_sup_right) hY_meas hindep hF_sm
    (integrable_inner_of_sq_norm hg_meas.stronglyMeasurable.aestronglyMeasurable hp_sm
      hg_L2 hp_L2)
  have hmap_int : Integrable (fun y : H × H ↦ pick y) (P.map Y) :=
    (integrable_map_measure pick.continuous.measurable.stronglyMeasurable.aestronglyMeasurable
      hY_meas.aemeasurable).mpr (integrable_of_sq_norm hp_sm hp_L2)
  have hint_map : ∫ y : H × H, pick y ∂(P.map Y) = 0 :=
    (integral_map hY_meas.aemeasurable
      pick.continuous.measurable.stronglyMeasurable.aestronglyMeasurable).trans hp_mean
  have hce_zero : P[fun ω ↦ ⟪g ω, pick (Y ω)⟫_ℝ | mF ⊔ MeasurableSpace.comap g inferInstance]
      =ᵐ[P] 0 := by
    filter_upwards [hce_m2] with ω hω
    simp only [Pi.zero_apply]; rw [hω]
    change ∫ y : H × H, (innerSL ℝ (g ω)) (pick y) ∂(P.map Y) = 0
    rw [(innerSL ℝ (g ω)).integral_comp_comm hmap_int, hint_map, map_zero]
  have htower := condExp_condExp_of_le (μ := P) (le_sup_left : mF ≤ _) hm2
    (f := fun ω ↦ ⟪g ω, pick (Y ω)⟫_ℝ)
  have hcongr := condExp_congr_ae (m := mF) hce_zero
  rw [condExp_zero] at hcongr; exact htower.symm.trans hcongr

/-- **Theorem 4.3 (`main.tex:468-472`) under independence and moment
assumptions** on a separable complete real inner product space `H`. -/
theorem theorem3_of_indep {Ω₀ H : Type*} {mΩ₀ : MeasurableSpace Ω₀} {P : Measure Ω₀}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ₀}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {f : H → ℝ} {Ω : Set H} {p L η V W : ℝ}
    (hf_meas : Measurable f) (hΩcl : IsClosed Ω) (hΩcvx : Convex ℝ Ω)
    (hf_hg : Optimization.HasHolderGrowth f Ω p L) (hη : 0 < η)
    {w g r s : ℕ → Ω₀ → H} (hw_adp : StronglyAdapted ℱ w)
    (hw_step : ∀ k ω,
      w (k + 1) ω = Optimization.convexProj Ω (w k ω - η • (g k ω + r k ω) + s k ω))
    (hw0_L2 : Integrable (fun ω ↦ ‖w 0 ω‖ ^ 2) P) (hg_meas : ∀ k, Measurable (g k))
    (hg_qsg : ∀ k, Optimization.IsUnitNoisyQuasiSubgrad P f (w k) (g k))
    (hr_meas : ∀ k, Measurable (r k)) (hs_meas : ∀ k, Measurable (s k))
    (hr_L2 : ∀ k, Integrable (fun ω ↦ ‖r k ω‖ ^ 2) P)
    (hs_L2 : ∀ k, Integrable (fun ω ↦ ‖s k ω‖ ^ 2) P)
    (hindep : ∀ k, ProbabilityTheory.Indep
      (MeasurableSpace.comap (fun ω ↦ (r k ω, s k ω)) inferInstance)
      (ℱ k ⊔ MeasurableSpace.comap (g k) inferInstance) P)
    (hr_mean : ∀ k, ∫ ω, r k ω ∂P = 0) (hs_mean : ∀ k, ∫ ω, s k ω ∂P = 0)
    (hr_var : ∀ k, ∫ ω, ‖r k ω‖ ^ 2 ∂P ≤ V) (hs_var : ∀ k, ∫ ω, ‖s k ω‖ ^ 2 ∂P ≤ W)
    (hrs_uncorr : ∀ k, ∫ ω, ⟪r k ω, s k ω⟫_ℝ ∂P = 0) :
    (∀ᵐ ω ∂P, ∀ ε > 0, ∃ᶠ k in Filter.atTop,
      f (w k ω) < sInf (f '' Ω) + L * (stochErrorBound V W η) ^ p + ε) ∧
    (∀ᵐ ω ∂P, Filter.liminf (fun k ↦ (f (w k ω) : EReal)) Filter.atTop ≤
      ((sInf (f '' Ω) + L * (stochErrorBound V W η) ^ p : ℝ) : EReal)) ∧
    (∀ᵐ ω ∂P, Filter.liminf (fun k ↦ f (w k ω)) Filter.atTop ≤
      sInf (f '' Ω) + L * (stochErrorBound V W η) ^ p) := by
  have hg_sm : ∀ k, AEStronglyMeasurable (g k) P :=
    fun k ↦ (hg_meas k).stronglyMeasurable.aestronglyMeasurable
  have hg1 : ∀ k, ∀ᵐ ω ∂P, ‖g k ω‖ = 1 := fun k ↦
    (unitNoisyQuasiSubgrad_iff.mp (hg_qsg k)).mono fun _ h ↦ h.1
  have hm1 (k) : MeasurableSpace.comap (fun ω ↦ (r k ω, s k ω)) inferInstance ≤ mΩ₀ :=
    ((hr_meas k).prodMk (hs_meas k)).comap_le
  have hindep_Fk (k) := ProbabilityTheory.indep_of_indep_of_le_right (hindep k) le_sup_left
  have hrs_m1 (k) : Measurable[MeasurableSpace.comap (fun ω ↦ (r k ω, s k ω)) inferInstance]
      (fun ω ↦ (r k ω, s k ω)) := comap_measurable _
  have hr_ce : ∀ k, P[r k | ℱ k] =ᵐ[P] 0 := fun k ↦
    (condExp_indep_eq (hm1 k) (ℱ.le k) (measurable_fst.comp (hrs_m1 k)).stronglyMeasurable
      (hindep_Fk k)).mono fun ω hω ↦ by
      change P[r k | ℱ k] ω = ∫ x, r k x ∂P at hω; simpa only [Pi.zero_apply, hr_mean k] using hω
  have hs_ce : ∀ k, P[s k | ℱ k] =ᵐ[P] 0 := fun k ↦
    (condExp_indep_eq (hm1 k) (ℱ.le k) (measurable_snd.comp (hrs_m1 k)).stronglyMeasurable
      (hindep_Fk k)).mono fun ω hω ↦ by
      change P[s k | ℱ k] ω = ∫ x, s k x ∂P at hω; simpa only [Pi.zero_apply, hs_mean k] using hω
  have hr_sq_ce : ∀ k, P[fun ω ↦ ‖r k ω‖ ^ 2 | ℱ k] ≤ᵐ[P] fun _ ↦ V := fun k ↦
    (condExp_indep_eq (hm1 k) (ℱ.le k) ((continuous_norm.pow 2).measurable.comp
      (measurable_fst.comp (hrs_m1 k))).stronglyMeasurable (hindep_Fk k)).mono fun _ hω ↦
      hω.le.trans (hr_var k)
  have hs_sq_ce : ∀ k, P[fun ω ↦ ‖s k ω‖ ^ 2 | ℱ k] ≤ᵐ[P] fun _ ↦ W := fun k ↦
    (condExp_indep_eq (hm1 k) (ℱ.le k) ((continuous_norm.pow 2).measurable.comp
      (measurable_snd.comp (hrs_m1 k))).stronglyMeasurable (hindep_Fk k)).mono fun _ hω ↦
      hω.le.trans (hs_var k)
  have hrs_ce : ∀ k, P[fun ω ↦ ⟪r k ω, s k ω⟫_ℝ | ℱ k] =ᵐ[P] 0 := fun k ↦
    (condExp_indep_eq (hm1 k) (ℱ.le k) ((continuous_fst.inner continuous_snd).measurable.comp
      (hrs_m1 k)).stronglyMeasurable (hindep_Fk k)).mono fun ω hω ↦ by
      change P[fun ω ↦ ⟪r k ω, s k ω⟫_ℝ | ℱ k] ω = ∫ x, ⟪r k x, s k x⟫_ℝ ∂P at hω
      simpa only [Pi.zero_apply, hrs_uncorr k] using hω
  have hg_sq (k) := integrable_sq_norm_of_unit (hg_sm k) (hg1 k)
  exact theorem3_of_condExp hf_meas hΩcl hΩcvx hf_hg hη hw_adp hw_step hw0_L2 hg_sm hg_qsg
    (fun k ↦ (hr_meas k).stronglyMeasurable.aestronglyMeasurable)
    (fun k ↦ (hs_meas k).stronglyMeasurable.aestronglyMeasurable)
    hr_L2 hs_L2 hr_ce hs_ce hr_sq_ce hs_sq_ce
    (fun k ↦ condExp_inner_proj_eq_zero_of_indep (ℱ.le k) (hg_meas k) (hg_sq k) (hr_meas k)
      (hs_meas k) (ContinuousLinearMap.fst ℝ H H) (hr_L2 k) (hindep k) (hr_mean k))
    (fun k ↦ condExp_inner_proj_eq_zero_of_indep (ℱ.le k) (hg_meas k) (hg_sq k) (hr_meas k)
      (hs_meas k) (ContinuousLinearMap.snd ℝ H H) (hs_L2 k) (hindep k) (hs_mean k)) hrs_ce

/-- **Theorem 4.3 (`main.tex:468-472`) on `EuclideanSpace ℝ (Fin d)`** under
conditional expectation assumptions with `V = d * σr ^ 2` and `W = d * σs ^ 2`. -/
theorem theorem3 {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀} {P : Measure Ω₀}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ₀} {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {p L η σr σs : ℝ}
    (hf_meas : Measurable f) (hΩcl : IsClosed Ω) (hΩcvx : Convex ℝ Ω)
    (hf_hg : Optimization.HasHolderGrowth f Ω p L) (hη : 0 < η)
    {w g r s : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d)} (hw_adp : StronglyAdapted ℱ w)
    (hw_step : ∀ k ω,
      w (k + 1) ω = Optimization.convexProj Ω (w k ω - η • (g k ω + r k ω) + s k ω))
    (hw0_L2 : Integrable (fun ω ↦ ‖w 0 ω‖ ^ 2) P) (hg_sm : ∀ k, AEStronglyMeasurable (g k) P)
    (hg_qsg : ∀ k, Optimization.IsUnitNoisyQuasiSubgrad P f (w k) (g k))
    (hr_sm : ∀ k, AEStronglyMeasurable (r k) P) (hs_sm : ∀ k, AEStronglyMeasurable (s k) P)
    (hr_L2 : ∀ k, Integrable (fun ω ↦ ‖r k ω‖ ^ 2) P)
    (hs_L2 : ∀ k, Integrable (fun ω ↦ ‖s k ω‖ ^ 2) P)
    (hr_ce : ∀ k, P[r k | ℱ k] =ᵐ[P] 0) (hs_ce : ∀ k, P[s k | ℱ k] =ᵐ[P] 0)
    (hr_sq_ce : ∀ k, P[fun ω ↦ ‖r k ω‖ ^ 2 | ℱ k] ≤ᵐ[P] fun _ ↦ (d : ℝ) * σr ^ 2)
    (hs_sq_ce : ∀ k, P[fun ω ↦ ‖s k ω‖ ^ 2 | ℱ k] ≤ᵐ[P] fun _ ↦ (d : ℝ) * σs ^ 2)
    (hgr_ce : ∀ k, P[fun ω ↦ ⟪g k ω, r k ω⟫_ℝ | ℱ k] =ᵐ[P] 0)
    (hgs_ce : ∀ k, P[fun ω ↦ ⟪g k ω, s k ω⟫_ℝ | ℱ k] =ᵐ[P] 0)
    (hrs_ce : ∀ k, P[fun ω ↦ ⟪r k ω, s k ω⟫_ℝ | ℱ k] =ᵐ[P] 0) :
    ∀ᵐ ω ∂P, Filter.liminf (fun k ↦ f (w k ω)) Filter.atTop ≤
      sInf (f '' Ω) + L * (stochErrorBound ((d : ℝ) * σr ^ 2) ((d : ℝ) * σs ^ 2) η) ^ p :=
  (theorem3_of_condExp hf_meas hΩcl hΩcvx hf_hg hη hw_adp hw_step hw0_L2 hg_sm hg_qsg
    hr_sm hs_sm hr_L2 hs_L2 hr_ce hs_ce hr_sq_ce hs_sq_ce hgr_ce hgs_ce hrs_ce).2.2

/-- **Theorem 4.3 (`main.tex:468-472`) on `EuclideanSpace ℝ (Fin d)`** under
independence and moment assumptions with `V = d * σr ^ 2` and `W = d * σs ^ 2`. -/
theorem theorem3_indep {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀} {P : Measure Ω₀}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ₀} {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {p L η σr σs : ℝ}
    (hf_meas : Measurable f) (hΩcl : IsClosed Ω) (hΩcvx : Convex ℝ Ω)
    (hf_hg : Optimization.HasHolderGrowth f Ω p L) (hη : 0 < η)
    {w g r s : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d)} (hw_adp : StronglyAdapted ℱ w)
    (hw_step : ∀ k ω,
      w (k + 1) ω = Optimization.convexProj Ω (w k ω - η • (g k ω + r k ω) + s k ω))
    (hw0_L2 : Integrable (fun ω ↦ ‖w 0 ω‖ ^ 2) P) (hg_meas : ∀ k, Measurable (g k))
    (hg_qsg : ∀ k, Optimization.IsUnitNoisyQuasiSubgrad P f (w k) (g k))
    (hr_meas : ∀ k, Measurable (r k)) (hs_meas : ∀ k, Measurable (s k))
    (hr_L2 : ∀ k, Integrable (fun ω ↦ ‖r k ω‖ ^ 2) P)
    (hs_L2 : ∀ k, Integrable (fun ω ↦ ‖s k ω‖ ^ 2) P)
    (hindep : ∀ k, ProbabilityTheory.Indep
      (MeasurableSpace.comap (fun ω ↦ (r k ω, s k ω)) inferInstance)
      (ℱ k ⊔ MeasurableSpace.comap (g k) inferInstance) P)
    (hr_mean : ∀ k, ∫ ω, r k ω ∂P = 0) (hs_mean : ∀ k, ∫ ω, s k ω ∂P = 0)
    (hr_var : ∀ k, ∫ ω, ‖r k ω‖ ^ 2 ∂P ≤ (d : ℝ) * σr ^ 2)
    (hs_var : ∀ k, ∫ ω, ‖s k ω‖ ^ 2 ∂P ≤ (d : ℝ) * σs ^ 2)
    (hrs_uncorr : ∀ k, ∫ ω, ⟪r k ω, s k ω⟫_ℝ ∂P = 0) :
    ∀ᵐ ω ∂P, Filter.liminf (fun k ↦ f (w k ω)) Filter.atTop ≤
      sInf (f '' Ω) + L * (stochErrorBound ((d : ℝ) * σr ^ 2) ((d : ℝ) * σs ^ 2) η) ^ p :=
  (theorem3_of_indep hf_meas hΩcl hΩcvx hf_hg hη hw_adp hw_step hw0_L2 hg_meas hg_qsg
    hr_meas hs_meas hr_L2 hs_L2 hindep hr_mean hs_mean hr_var hs_var hrs_uncorr).2.2

end Theorem3

/-! ### Optimal stochastic step size (Corollary 2 and large-dimension remark) -/

section Corollary2

private lemma stochErrorBound_sub_sqrt_eq {V W η : ℝ} (hV : 0 ≤ V) (hW : 0 ≤ W) (hη : 0 < η) :
    stochErrorBound V W η - Real.sqrt (W * (V + 1)) =
      (Real.sqrt (1 + V) * η - Real.sqrt W) ^ 2 / (2 * η) := by
  have h1V : 0 ≤ 1 + V := by linarith
  have hmul : Real.sqrt (1 + V) * Real.sqrt W = Real.sqrt (W * (V + 1)) := by
    rw [← Real.sqrt_mul h1V, show (1 + V) * W = W * (V + 1) by ring]
  rw [stochErrorBound_def]; field_simp [hη.ne']
  rw [sub_sq, mul_pow, Real.sq_sqrt h1V, Real.sq_sqrt hW, ← hmul]; ring

/-- Exact value `√(W (V + 1))` of the stochastic error bound at `η^* = stochOptStepSize V W`. -/
theorem stochErrorBound_stochOptStepSize {V W : ℝ} (hV : 0 ≤ V) (hW : 0 < W) :
    stochErrorBound V W (stochOptStepSize V W) = Real.sqrt (W * (V + 1)) := by
  have hsub := stochErrorBound_sub_sqrt_eq hV hW.le (stochOptStepSize_pos hV hW)
  have hzero : Real.sqrt (1 + V) * stochOptStepSize V W - Real.sqrt W = 0 := by
    rw [stochOptStepSize_def, Real.sqrt_div hW.le, show V + 1 = 1 + V by ring,
      mul_div_cancel₀ _ (Real.sqrt_pos.mpr (by linarith)).ne', sub_self]
  rw [hzero, zero_pow two_ne_zero, zero_div] at hsub; linarith

/-- Corollary 2 (`main.tex:486-491`), general form: for `0 ≤ V` and
`0 < W`, `η^* = stochOptStepSize V W` minimizes `stochErrorBound V W η` over all `η > 0`. -/
theorem stochOptStepSize_min {V W η : ℝ} (hV : 0 ≤ V) (hW : 0 < W) (hη : 0 < η) :
    stochErrorBound V W (stochOptStepSize V W) ≤ stochErrorBound V W η := by
  rw [stochErrorBound_stochOptStepSize hV hW, ← sub_nonneg,
    stochErrorBound_sub_sqrt_eq hV hW.le hη]
  positivity

/-- Uniqueness of the optimal stochastic step size `stochOptStepSize V W` over `η > 0`. -/
theorem stochOptStepSize_min_eq_iff {V W η : ℝ} (hV : 0 ≤ V) (hW : 0 < W) (hη : 0 < η) :
    stochErrorBound V W η = stochErrorBound V W (stochOptStepSize V W) ↔
      η = stochOptStepSize V W := by
  rw [stochErrorBound_stochOptStepSize hV hW, ← sub_eq_zero,
    stochErrorBound_sub_sqrt_eq hV hW.le hη, div_eq_zero_iff]
  have hsq1V : Real.sqrt (1 + V) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  simp only [(by positivity : (2 * η) ≠ 0), or_false, sq_eq_zero_iff, sub_eq_zero]
  rw [stochOptStepSize_def, Real.sqrt_div hW.le, show V + 1 = 1 + V by ring]
  exact ⟨fun h ↦ eq_div_of_mul_eq hsq1V (by linarith), fun h ↦ by rw [h, mul_div_cancel₀ _ hsq1V]⟩

/-- Lifting `stochOptStepSize_min` to the Theorem 4.3 objective bound
`fStar + L * (stochErrorBound V W η) ^ p`. -/
theorem stochObjBound_stochOptStepSize_le (fStar : ℝ) {p L V W η : ℝ}
    (hp : 0 ≤ p) (hL : 0 ≤ L) (hV : 0 ≤ V) (hW : 0 < W) (hη : 0 < η) :
    fStar + L * (stochErrorBound V W (stochOptStepSize V W)) ^ p ≤
      fStar + L * (stochErrorBound V W η) ^ p := by
  have hnn : 0 ≤ stochErrorBound V W (stochOptStepSize V W) :=
    (stochErrorBound_stochOptStepSize hV hW).symm ▸ Real.sqrt_nonneg _
  have hpow := Real.rpow_le_rpow hnn (stochOptStepSize_min hV hW hη) hp; gcongr

/-- Corollary 2 (`main.tex:486-491`) specialized to `V = d * σr ^ 2` and
`W = d * σs ^ 2` (`0 < d`, `0 < σs`). -/
theorem corollary2 {d : ℕ} (hd : 0 < d) {σr σs η : ℝ} (hσs : 0 < σs) (hη : 0 < η) :
    stochErrorBound ((d : ℝ) * σr ^ 2) ((d : ℝ) * σs ^ 2)
        (stochOptStepSize ((d : ℝ) * σr ^ 2) ((d : ℝ) * σs ^ 2)) ≤
      stochErrorBound ((d : ℝ) * σr ^ 2) ((d : ℝ) * σs ^ 2) η ∧
    (stochErrorBound ((d : ℝ) * σr ^ 2) ((d : ℝ) * σs ^ 2) η =
      stochErrorBound ((d : ℝ) * σr ^ 2) ((d : ℝ) * σs ^ 2)
        (stochOptStepSize ((d : ℝ) * σr ^ 2) ((d : ℝ) * σs ^ 2)) ↔
      η = stochOptStepSize ((d : ℝ) * σr ^ 2) ((d : ℝ) * σs ^ 2)) :=
  let hV : 0 ≤ (d : ℝ) * σr ^ 2 := by positivity
  let hW : 0 < (d : ℝ) * σs ^ 2 := mul_pos (Nat.cast_pos.mpr hd) (sq_pos_of_pos hσs)
  ⟨stochOptStepSize_min hV hW hη, stochOptStepSize_min_eq_iff hV hW hη⟩

/-- Remark following Corollary 2 (`main.tex:491`): as `d → ∞`, the optimal stochastic step size
`stochOptStepSize (d * σr ^ 2) (d * σs ^ 2)` converges to `σs / σr` whenever `0 < σr` and
`0 ≤ σs`. -/
theorem stochOptStepSize_tendsto_div {σr σs : ℝ} (hσr : 0 < σr) (hσs : 0 ≤ σs) :
    Filter.Tendsto (fun d : ℕ ↦ stochOptStepSize ((d : ℝ) * σr ^ 2) ((d : ℝ) * σs ^ 2))
      Filter.atTop (𝓝 (σs / σr)) := by
  have hev : ∀ᶠ d : ℕ in Filter.atTop,
      stochOptStepSize ((d : ℝ) * σr ^ 2) ((d : ℝ) * σs ^ 2) =
        Real.sqrt (σs ^ 2 / (σr ^ 2 + 1 / (d : ℝ))) := by
    refine Filter.eventually_atTop.mpr ⟨1, fun d hd ↦ ?_⟩
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hden1 : (d : ℝ) * σr ^ 2 + 1 ≠ 0 := by positivity
    have hden2 : σr ^ 2 + 1 / (d : ℝ) ≠ 0 := by positivity
    rw [stochOptStepSize_def]; congr 1; field_simp [hd_pos.ne', hden1, hden2]
  have hden : Filter.Tendsto (fun d : ℕ ↦ σr ^ 2 + 1 / (d : ℝ)) Filter.atTop (𝓝 (σr ^ 2)) := by
    simpa only [add_zero] using tendsto_const_nhds.add
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hsqrt : Filter.Tendsto (fun d : ℕ ↦ Real.sqrt (σs ^ 2 / (σr ^ 2 + 1 / (d : ℝ))))
      Filter.atTop (𝓝 (σs / σr)) := by
    rw [← Real.sqrt_sq (div_nonneg hσs hσr.le), div_pow]
    exact Real.continuous_sqrt.continuousAt.tendsto.comp
      (tendsto_const_nhds.div hden (pow_ne_zero 2 hσr.ne'))
  exact hsqrt.congr' (hev.mono fun _ h ↦ h.symm)

end Corollary2

end Papers.arxiv_2301_01651
