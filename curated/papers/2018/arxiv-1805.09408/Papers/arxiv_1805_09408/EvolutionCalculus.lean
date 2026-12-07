module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iván Ramírez, Gonzalo Galiano, Emanuele
   Schiavi, "Non-convex non-local flows for saliency detection", arXiv:1805.09408 (v1),
   https://arxiv.org/abs/1805.09408. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Function.LpOrder
public import Papers.arxiv_1805_09408.YosidaObstacle
public import TauCeti.Analysis.Sobolev.EvolutionSpace.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Obstacle `L²`-Part Calculus and `EvolutionSpace` Chain Rule

This module develops the $C^1$ Fréchet calculus for the $L^2(\mu)$ norm and obstacle-excess
functionals $\frac{1}{2}\|v\|_{L^2}^2$, $\frac{1}{2}\|v^-\|_{L^2}^2$, and
$\frac{1}{2}\|(v - 1)^+\|_{L^2}^2$, together with the Bochner $H^1(0, T; L^2(\mu))$ chain rule
and integral Grönwall energy lemma on
`TauCeti.EvolutionSpace (ContinuousLinearMap.id ℝ (Lp ℝ 2 μ)) 0 T`.

## Main declarations

* `Papers.arxiv_1805_09408.negPartLp`, `Papers.arxiv_1805_09408.posOnePartLp`: canonical
  1-Lipschitz operators $v \mapsto v^-$ and $v \mapsto (v - 1)^+$ on `Lp ℝ 2 μ`.
* `Papers.arxiv_1805_09408.halfNormSq`, `Papers.arxiv_1805_09408.halfNormSqNegPart`,
  `Papers.arxiv_1805_09408.halfNormSqPosOnePart`: $C^1$ functionals with exact Fréchet
  derivatives (`hasFDerivAt_*`, `contDiff_*`) without finite-dimensionality or finite-measure
  hypotheses.
* `Papers.arxiv_1805_09408.evolutionSpace_integral_fderiv_eq_sub`: $C^1$ chain rule on
  `TauCeti.EvolutionSpace`.
* `Papers.arxiv_1805_09408.evolutionSpace_gronwall_energy`: unified integral Grönwall energy
  estimate along `TauCeti.EvolutionSpace`.

## Source correspondence (`arXiv:1805.09408v1`, `arxiv.tex`)

* Section 3.1 (`arxiv.tex:553–601`, Eqs. (11), (13), (14)): obstacle-part
  operators `negPartLp`, `posOnePartLp`, $C^1$ half-norm-squared functionals `halfNormSq`,
  `halfNormSqNegPart`, `halfNormSqPosOnePart`, Bochner chain rule
  `evolutionSpace_integral_fderiv_eq_sub`, and integral Grönwall estimate
  `evolutionSpace_gronwall_energy`.

## Formalization notes

* In Section 3.1 (`arxiv.tex:559, 579, 586`), Eqs. (11) and (13) omit the factor $1/2$ on
  $\frac{d}{dt}\int_\Omega |u^-|^2$; `hasFDerivAt_halfNormSqNegPart` and
  `evolutionSpace_gronwall_energy` keep the exact $1/2$ prefactor and resulting doubling of the
  exponential Grönwall rate.
-/

public section

noncomputable section

namespace Papers.arxiv_1805_09408

open MeasureTheory Set Filter
open scoped ENNReal Topology InnerProductSpace

/-! ### 1. Pointwise and `L²(μ)` Calculus for `v`, `v⁻`, and `(v - 1)⁺` -/

section ObstacleLpCalculus

/-- Exact quadratic remainder bounds for `t ↦ (1/2) (max t 0)²`:
for all `t, δ : ℝ`, `0 ≤ (1/2)(max (t + δ) 0)² - (1/2)(max t 0)² - max t 0 * δ ≤ (1/2) δ²`. -/
theorem posPart_add_sq_bounds (t δ : ℝ) :
    0 ≤ (1 / 2 : ℝ) * (max (t + δ) 0) ^ 2 - (1 / 2 : ℝ) * (max t 0) ^ 2 - max t 0 * δ ∧
      (1 / 2 : ℝ) * (max (t + δ) 0) ^ 2 - (1 / 2 : ℝ) * (max t 0) ^ 2 - max t 0 * δ ≤
        (1 / 2 : ℝ) * δ ^ 2 := by
  rcases le_or_gt t 0 with ht | ht <;> rcases le_or_gt (t + δ) 0 with htd | htd
  · rw [max_eq_right ht, max_eq_right htd]
    constructor <;> nlinarith [sq_nonneg δ]
  · rw [max_eq_right ht, max_eq_left htd.le]
    have h1 : t + δ ≤ δ := by linarith
    constructor <;> nlinarith [sq_nonneg (t + δ), sq_nonneg δ]
  · rw [max_eq_left ht.le, max_eq_right htd]
    constructor <;> nlinarith [sq_nonneg (t + δ), sq_nonneg t]
  · rw [max_eq_left ht.le, max_eq_left htd.le]
    constructor <;> nlinarith [sq_nonneg δ]

/-- Pointwise 1-Lipschitz inequality for `t ↦ max t 0`. -/
theorem abs_posPart_sub_posPart_le (a b : ℝ) :
    |max a 0 - max b 0| ≤ |a - b| := by
  rcases le_or_gt a 0 with ha | ha <;> rcases le_or_gt b 0 with hb | hb
  · rw [max_eq_right ha, max_eq_right hb, sub_self, abs_zero]
    exact abs_nonneg _
  · rw [max_eq_right ha, max_eq_left hb.le, zero_sub, abs_neg, abs_of_nonneg hb.le,
      abs_of_nonpos (by linarith)]
    linarith
  · rw [max_eq_left ha.le, max_eq_right hb, sub_zero, abs_of_nonneg ha.le,
      abs_of_nonneg (by linarith)]
    linarith
  · rw [max_eq_left ha.le, max_eq_left hb.le]

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Canonical negative-part operator `v ↦ (-v) ⊔ 0` on `Lp ℝ 2 μ`. -/
def negPartLp (v : Lp ℝ 2 μ) : Lp ℝ 2 μ :=
  (-v) ⊔ 0

/-- Definitional formula for `negPartLp`. -/
theorem negPartLp_def (v : Lp ℝ 2 μ) : negPartLp v = (-v) ⊔ 0 := (rfl)

/-- Pointwise a.e. formula for `negPartLp v`. -/
theorem negPartLp_ae_eq (v : Lp ℝ 2 μ) :
    (negPartLp v : X → ℝ) =ᵐ[μ] fun x ↦ max (-v x) 0 := by
  rw [negPartLp_def]
  filter_upwards [Lp.coeFn_sup (-v) 0, Lp.coeFn_neg v, Lp.coeFn_zero ℝ 2 μ] with x hsup hneg
    hzero
  rw [hsup, Pi.sup_apply, hneg, Pi.neg_apply, hzero, Pi.zero_apply]

/-- Norm bound `‖negPartLp v‖ ≤ ‖v‖`. -/
theorem norm_negPartLp_le (v : Lp ℝ 2 μ) : ‖negPartLp v‖ ≤ ‖v‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq]
  have hv_int : Integrable (fun x ↦ ‖v x‖ ^ 2) μ :=
    ((Lp.memLp v).integrable_sq).congr (Filter.Eventually.of_forall fun x ↦ by
      dsimp only; rw [Real.norm_eq_abs, sq_abs])
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hv_int ?_
  filter_upwards [negPartLp_ae_eq v] with x hx
  rw [hx, Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs]
  rcases le_or_gt (v x) 0 with hv | hv
  · rw [max_eq_left (neg_nonneg.mpr hv)]
    nlinarith
  · rw [max_eq_right (neg_nonpos.mpr hv.le)]
    nlinarith [sq_nonneg (v x)]

/-- `negPartLp` is 1-Lipschitz on `Lp ℝ 2 μ`. -/
theorem norm_negPartLp_sub_le (v₁ v₂ : Lp ℝ 2 μ) :
    ‖negPartLp v₁ - negPartLp v₂‖ ≤ ‖v₁ - v₂‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq]
  have hdiff_int : Integrable (fun x ↦ ‖(v₁ - v₂) x‖ ^ 2) μ :=
    ((Lp.memLp (v₁ - v₂)).integrable_sq).congr (Filter.Eventually.of_forall fun x ↦ by
      dsimp only; rw [Real.norm_eq_abs, sq_abs])
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hdiff_int ?_
  filter_upwards [Lp.coeFn_sub (negPartLp v₁) (negPartLp v₂), negPartLp_ae_eq v₁,
    negPartLp_ae_eq v₂, Lp.coeFn_sub v₁ v₂] with x hsub1 h1 h2 hsub2
  rw [hsub1, Pi.sub_apply, h1, h2, hsub2, Pi.sub_apply, Real.norm_eq_abs, Real.norm_eq_abs]
  have hlip : |max (-v₁ x) 0 - max (-v₂ x) 0| ≤ |v₁ x - v₂ x| := by
    calc |max (-v₁ x) 0 - max (-v₂ x) 0|
        ≤ |-v₁ x - -v₂ x| := abs_posPart_sub_posPart_le _ _
      _ = |-(v₁ x - v₂ x)| := by ring_nf
      _ = |v₁ x - v₂ x| := abs_neg _
  exact sq_le_sq' (by linarith [abs_nonneg (max (-v₁ x) 0 - max (-v₂ x) 0)]) hlip

/-- `negPartLp` is continuous on `Lp ℝ 2 μ`. -/
theorem continuous_negPartLp : Continuous (negPartLp (μ := μ)) :=
  (LipschitzWith.of_dist_le_mul (K := 1) (f := negPartLp) fun v₁ v₂ ↦ by
    simpa [dist_eq_norm] using norm_negPartLp_sub_le v₁ v₂).continuous

/-- Canonical positive-excess operator `v ↦ (v - 1)⁺` on `Lp ℝ 2 μ` (valid on arbitrary
measures without `[IsFiniteMeasure μ]`). -/
def posOnePartLp (v : Lp ℝ 2 μ) : Lp ℝ 2 μ :=
  (memLp_sub_one_posPart (Lp.memLp v)).toLp (fun x ↦ max (v x - 1) 0)

/-- Pointwise a.e. formula for `posOnePartLp v`. -/
theorem posOnePartLp_ae_eq (v : Lp ℝ 2 μ) :
    (posOnePartLp v : X → ℝ) =ᵐ[μ] fun x ↦ max (v x - 1) 0 :=
  (memLp_sub_one_posPart (Lp.memLp v)).coeFn_toLp

/-- Norm bound `‖posOnePartLp v‖ ≤ ‖v‖`. -/
theorem norm_posOnePartLp_le (v : Lp ℝ 2 μ) : ‖posOnePartLp v‖ ≤ ‖v‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq]
  have hv_int : Integrable (fun x ↦ ‖v x‖ ^ 2) μ :=
    ((Lp.memLp v).integrable_sq).congr (Filter.Eventually.of_forall fun x ↦ by
      dsimp only; rw [Real.norm_eq_abs, sq_abs])
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hv_int ?_
  filter_upwards [posOnePartLp_ae_eq v] with x hx
  rw [hx, Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs]
  rcases le_or_gt (v x) 1 with hv | hv
  · rw [max_eq_right (sub_nonpos.mpr hv)]
    nlinarith [sq_nonneg (v x)]
  · rw [max_eq_left (sub_nonneg.mpr hv.le)]
    have h0 : 0 ≤ v x - 1 := by linarith
    have h1 : v x - 1 ≤ v x := by linarith
    nlinarith

/-- `posOnePartLp` is 1-Lipschitz on `Lp ℝ 2 μ`. -/
theorem norm_posOnePartLp_sub_le (v₁ v₂ : Lp ℝ 2 μ) :
    ‖posOnePartLp v₁ - posOnePartLp v₂‖ ≤ ‖v₁ - v₂‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq]
  have hdiff_int : Integrable (fun x ↦ ‖(v₁ - v₂) x‖ ^ 2) μ :=
    ((Lp.memLp (v₁ - v₂)).integrable_sq).congr (Filter.Eventually.of_forall fun x ↦ by
      dsimp only; rw [Real.norm_eq_abs, sq_abs])
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hdiff_int ?_
  filter_upwards [Lp.coeFn_sub (posOnePartLp v₁) (posOnePartLp v₂), posOnePartLp_ae_eq v₁,
    posOnePartLp_ae_eq v₂, Lp.coeFn_sub v₁ v₂] with x hsub1 h1 h2 hsub2
  rw [hsub1, Pi.sub_apply, h1, h2, hsub2, Pi.sub_apply, Real.norm_eq_abs, Real.norm_eq_abs]
  have hlip : |max (v₁ x - 1) 0 - max (v₂ x - 1) 0| ≤ |v₁ x - v₂ x| := by
    calc |max (v₁ x - 1) 0 - max (v₂ x - 1) 0|
        ≤ |(v₁ x - 1) - (v₂ x - 1)| := abs_posPart_sub_posPart_le _ _
      _ = |v₁ x - v₂ x| := by ring_nf
  exact sq_le_sq' (by linarith [abs_nonneg (max (v₁ x - 1) 0 - max (v₂ x - 1) 0)]) hlip

/-- `posOnePartLp` is continuous on `Lp ℝ 2 μ`. -/
theorem continuous_posOnePartLp : Continuous (posOnePartLp (μ := μ)) :=
  (LipschitzWith.of_dist_le_mul (K := 1) (f := posOnePartLp) fun v₁ v₂ ↦ by
    simpa [dist_eq_norm] using norm_posOnePartLp_sub_le v₁ v₂).continuous

/-- Squared $L^2$-norm of `negPartLp v` matches the integral `∫ x, (max (-v x) 0)^2 dμ`. -/
theorem norm_negPartLp_sq_eq_integral (v : Lp ℝ 2 μ) :
    ‖negPartLp v‖ ^ 2 = ∫ x, (max (-v x) 0) ^ 2 ∂μ := by
  rw [← Lp.integral_norm_sq_eq_norm_sq]
  refine integral_congr_ae ?_
  filter_upwards [negPartLp_ae_eq v] with x hx
  rw [hx, Real.norm_eq_abs, sq_abs]

/-- Squared $L^2$-norm of `posOnePartLp v` matches `∫ x, (max (v x - 1) 0)^2 dμ`. -/
theorem norm_posOnePartLp_sq_eq_integral (v : Lp ℝ 2 μ) :
    ‖posOnePartLp v‖ ^ 2 = ∫ x, (max (v x - 1) 0) ^ 2 ∂μ := by
  rw [← Lp.integral_norm_sq_eq_norm_sq]
  refine integral_congr_ae ?_
  filter_upwards [posOnePartLp_ae_eq v] with x hx
  rw [hx, Real.norm_eq_abs, sq_abs]

private theorem hasFDerivAt_of_quadratic_rem {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {G : H → ℝ} {D : H → (H →L[ℝ] ℝ)}
    (hrem : ∀ v δ : H, ‖G (v + δ) - G v - D v δ‖ ≤ (1 / 2 : ℝ) * ‖δ‖ ^ 2) (v : H) :
    HasFDerivAt G (D v) v := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds (0 : H) (by positivity : 0 < 2 * c)] with δ hδ
  rw [mem_ball_zero_iff] at hδ
  have h1 := hrem v δ
  have h2 : (1 / 2 : ℝ) * ‖δ‖ ^ 2 ≤ c * ‖δ‖ := by
    calc (1 / 2 : ℝ) * ‖δ‖ ^ 2 = (1 / 2 : ℝ) * ‖δ‖ * ‖δ‖ := by ring
      _ ≤ (1 / 2 : ℝ) * (2 * c) * ‖δ‖ := by gcongr
      _ = c * ‖δ‖ := by ring
  exact h1.trans h2

/-- Functional `v ↦ (1 / 2) * ‖v‖^2` on `Lp ℝ 2 μ`. -/
def halfNormSq (v : Lp ℝ 2 μ) : ℝ :=
  (1 / 2 : ℝ) * ‖v‖ ^ 2

/-- Definitional formula for `halfNormSq`. -/
theorem halfNormSq_def (v : Lp ℝ 2 μ) :
    halfNormSq v = (1 / 2 : ℝ) * ‖v‖ ^ 2 := (rfl)

/-- Exact Fréchet derivative of `halfNormSq`: `innerSL ℝ v`. -/
theorem hasFDerivAt_halfNormSq (v : Lp ℝ 2 μ) :
    HasFDerivAt (halfNormSq (μ := μ)) (innerSL ℝ v) v := by
  refine hasFDerivAt_of_quadratic_rem (G := halfNormSq (μ := μ))
    (D := fun z ↦ innerSL ℝ z) (fun w δ ↦ ?_) v
  have hsq : ‖w + δ‖ ^ 2 = ‖w‖ ^ 2 + 2 * ⟪w, δ⟫_ℝ + ‖δ‖ ^ 2 := norm_add_sq_real w δ
  have heq : halfNormSq (w + δ) - halfNormSq w - innerSL ℝ w δ = (1 / 2 : ℝ) * ‖δ‖ ^ 2 := by
    dsimp only [halfNormSq]
    rw [innerSL_apply_apply, hsq]
    ring
  rw [heq, Real.norm_eq_abs, abs_of_nonneg (by positivity)]

/-- `halfNormSq` is `C¹` on `Lp ℝ 2 μ`. -/
theorem contDiff_halfNormSq :
    ContDiff ℝ 1 (halfNormSq (μ := μ)) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun v ↦ (hasFDerivAt_halfNormSq v).differentiableAt, ?_⟩
  have hfd : (fderiv ℝ (halfNormSq (μ := μ))) = fun v ↦ innerSL ℝ v := by
    ext v δ
    rw [(hasFDerivAt_halfNormSq v).fderiv]
  rw [hfd]
  exact (innerSL ℝ : Lp ℝ 2 μ →L[ℝ] _).continuous

/-- Functional `v ↦ (1 / 2) * ‖negPartLp v‖^2` on `Lp ℝ 2 μ`. -/
def halfNormSqNegPart (v : Lp ℝ 2 μ) : ℝ :=
  (1 / 2 : ℝ) * ‖negPartLp v‖ ^ 2

/-- Definitional formula for `halfNormSqNegPart`. -/
theorem halfNormSqNegPart_def (v : Lp ℝ 2 μ) :
    halfNormSqNegPart v = (1 / 2 : ℝ) * ‖negPartLp v‖ ^ 2 := (rfl)

/-- Exact Fréchet derivative of `halfNormSqNegPart`: `innerSL ℝ (-negPartLp v)`. -/
theorem hasFDerivAt_halfNormSqNegPart (v : Lp ℝ 2 μ) :
    HasFDerivAt (halfNormSqNegPart (μ := μ)) (innerSL ℝ (-negPartLp v)) v := by
  refine hasFDerivAt_of_quadratic_rem (G := halfNormSqNegPart (μ := μ))
    (D := fun z ↦ innerSL ℝ (-negPartLp z)) (fun w δ ↦ ?_) v
  have hi1 : Integrable (fun x ↦ (1 / 2 : ℝ) * (max (-w x + -δ x) 0) ^ 2) μ := by
    refine (((Lp.memLp (negPartLp (w + δ))).integrable_sq).const_mul (1 / 2 : ℝ)).congr ?_
    filter_upwards [negPartLp_ae_eq (w + δ), Lp.coeFn_add w δ] with x hx hadd
    rw [hx, hadd, Pi.add_apply]
    ring_nf
  have hi2 : Integrable (fun x ↦ (1 / 2 : ℝ) * (max (-w x) 0) ^ 2) μ := by
    refine (((Lp.memLp (negPartLp w)).integrable_sq).const_mul (1 / 2 : ℝ)).congr ?_
    filter_upwards [negPartLp_ae_eq w] with x hx
    rw [hx]
  have hi3 : Integrable (fun x ↦ max (-w x) 0 * (-δ x)) μ :=
    ((Lp.memLp (negPartLp w)).integrable_mul (Lp.memLp (-δ))).congr (by
      filter_upwards [negPartLp_ae_eq w, Lp.coeFn_neg δ] with x h1 h2
      rw [Pi.mul_apply, h1, h2, Pi.neg_apply])
  have hi12 : Integrable (fun x ↦
      (1 / 2 : ℝ) * (max (-w x + -δ x) 0) ^ 2 - (1 / 2 : ℝ) * (max (-w x) 0) ^ 2) μ :=
    hi1.sub hi2
  have hrem_int : Integrable (fun x ↦
      (1 / 2 : ℝ) * (max (-w x + -δ x) 0) ^ 2 - (1 / 2 : ℝ) * (max (-w x) 0) ^ 2 -
        max (-w x) 0 * (-δ x)) μ :=
    hi12.sub hi3
  have hrem_eq : halfNormSqNegPart (w + δ) - halfNormSqNegPart w - innerSL ℝ (-negPartLp w) δ =
      ∫ x, ((1 / 2 : ℝ) * (max (-w x + -δ x) 0) ^ 2 - (1 / 2 : ℝ) * (max (-w x) 0) ^ 2 -
        max (-w x) 0 * (-δ x)) ∂μ := by
    have hL1 : halfNormSqNegPart (w + δ) = ∫ x, (1 / 2 : ℝ) * (max (-w x + -δ x) 0) ^ 2 ∂μ := by
      rw [halfNormSqNegPart_def, norm_negPartLp_sq_eq_integral, ← MeasureTheory.integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_add w δ] with x hadd
      rw [hadd, Pi.add_apply]
      ring_nf
    have hL2 : halfNormSqNegPart w = ∫ x, (1 / 2 : ℝ) * (max (-w x) 0) ^ 2 ∂μ := by
      rw [halfNormSqNegPart_def, norm_negPartLp_sq_eq_integral, ← MeasureTheory.integral_const_mul]
    have hL3 : innerSL ℝ (-negPartLp w) δ = ∫ x, max (-w x) 0 * (-δ x) ∂μ := by
      rw [innerSL_apply_apply, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_neg (negPartLp w), negPartLp_ae_eq w] with x hneg hnp
      rw [hneg, Pi.neg_apply, hnp, Real.inner_apply]
      ring
    rw [hL1, hL2, hL3, ← MeasureTheory.integral_sub hi1 hi2,
      ← MeasureTheory.integral_sub hi12 hi3]
  have hnonneg : 0 ≤ halfNormSqNegPart (w + δ) - halfNormSqNegPart w -
      innerSL ℝ (-negPartLp w) δ := by
    rw [hrem_eq]
    exact integral_nonneg fun x ↦ (posPart_add_sq_bounds (-w x) (-δ x)).1
  have hupper : halfNormSqNegPart (w + δ) - halfNormSqNegPart w - innerSL ℝ (-negPartLp w) δ ≤
      (1 / 2 : ℝ) * ‖δ‖ ^ 2 := by
    rw [hrem_eq]
    have hdom_int : Integrable (fun x ↦ (1 / 2 : ℝ) * (-δ x) ^ 2) μ :=
      (((Lp.memLp δ).integrable_sq).const_mul (1 / 2 : ℝ)).congr
        (Filter.Eventually.of_forall fun x ↦ by dsimp only; ring)
    have hdom : (1 / 2 : ℝ) * ‖δ‖ ^ 2 = ∫ x, (1 / 2 : ℝ) * (-δ x) ^ 2 ∂μ := by
      rw [← Lp.integral_norm_sq_eq_norm_sq, ← MeasureTheory.integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [Real.norm_eq_abs, sq_abs]
      ring
    rw [hdom]
    exact integral_mono hrem_int hdom_int fun x ↦ (posPart_add_sq_bounds (-w x) (-δ x)).2
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
  exact hupper

/-- `halfNormSqNegPart` is `C¹` on `Lp ℝ 2 μ`. -/
theorem contDiff_halfNormSqNegPart :
    ContDiff ℝ 1 (halfNormSqNegPart (μ := μ)) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun v ↦ (hasFDerivAt_halfNormSqNegPart v).differentiableAt, ?_⟩
  have hfd : (fderiv ℝ (halfNormSqNegPart (μ := μ))) = fun v ↦ innerSL ℝ (-negPartLp v) := by
    ext v δ
    rw [(hasFDerivAt_halfNormSqNegPart v).fderiv]
  rw [hfd]
  exact ((innerSL ℝ : Lp ℝ 2 μ →L[ℝ] _).continuous).comp continuous_negPartLp.neg

/-- Functional `v ↦ (1 / 2) * ‖posOnePartLp v‖^2` on `Lp ℝ 2 μ`. -/
def halfNormSqPosOnePart (v : Lp ℝ 2 μ) : ℝ :=
  (1 / 2 : ℝ) * ‖posOnePartLp v‖ ^ 2

/-- Definitional formula for `halfNormSqPosOnePart`. -/
theorem halfNormSqPosOnePart_def (v : Lp ℝ 2 μ) :
    halfNormSqPosOnePart v = (1 / 2 : ℝ) * ‖posOnePartLp v‖ ^ 2 := (rfl)

/-- Exact Fréchet derivative of `halfNormSqPosOnePart`: `innerSL ℝ (posOnePartLp v)`. -/
theorem hasFDerivAt_halfNormSqPosOnePart (v : Lp ℝ 2 μ) :
    HasFDerivAt (halfNormSqPosOnePart (μ := μ)) (innerSL ℝ (posOnePartLp v)) v := by
  refine hasFDerivAt_of_quadratic_rem (G := halfNormSqPosOnePart (μ := μ))
    (D := fun z ↦ innerSL ℝ (posOnePartLp z)) (fun w δ ↦ ?_) v
  have hi1 : Integrable (fun x ↦ (1 / 2 : ℝ) * (max ((w x - 1) + δ x) 0) ^ 2) μ := by
    refine (((Lp.memLp (posOnePartLp (w + δ))).integrable_sq).const_mul (1 / 2 : ℝ)).congr ?_
    filter_upwards [posOnePartLp_ae_eq (w + δ), Lp.coeFn_add w δ] with x hx hadd
    rw [hx, hadd, Pi.add_apply]
    ring_nf
  have hi2 : Integrable (fun x ↦ (1 / 2 : ℝ) * (max (w x - 1) 0) ^ 2) μ := by
    refine (((Lp.memLp (posOnePartLp w)).integrable_sq).const_mul (1 / 2 : ℝ)).congr ?_
    filter_upwards [posOnePartLp_ae_eq w] with x hx
    rw [hx]
  have hi3 : Integrable (fun x ↦ max (w x - 1) 0 * δ x) μ :=
    ((Lp.memLp (posOnePartLp w)).integrable_mul (Lp.memLp δ)).congr (by
      filter_upwards [posOnePartLp_ae_eq w] with x h1
      rw [Pi.mul_apply, h1])
  have hi12 : Integrable (fun x ↦
      (1 / 2 : ℝ) * (max ((w x - 1) + δ x) 0) ^ 2 - (1 / 2 : ℝ) * (max (w x - 1) 0) ^ 2) μ :=
    hi1.sub hi2
  have hrem_int : Integrable (fun x ↦
      (1 / 2 : ℝ) * (max ((w x - 1) + δ x) 0) ^ 2 - (1 / 2 : ℝ) * (max (w x - 1) 0) ^ 2 -
        max (w x - 1) 0 * δ x) μ :=
    hi12.sub hi3
  have hrem_eq : halfNormSqPosOnePart (w + δ) - halfNormSqPosOnePart w -
      innerSL ℝ (posOnePartLp w) δ =
      ∫ x, ((1 / 2 : ℝ) * (max ((w x - 1) + δ x) 0) ^ 2 - (1 / 2 : ℝ) * (max (w x - 1) 0) ^ 2 -
        max (w x - 1) 0 * δ x) ∂μ := by
    have hL1 : halfNormSqPosOnePart (w + δ) =
        ∫ x, (1 / 2 : ℝ) * (max ((w x - 1) + δ x) 0) ^ 2 ∂μ := by
      rw [halfNormSqPosOnePart_def, norm_posOnePartLp_sq_eq_integral,
        ← MeasureTheory.integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_add w δ] with x hadd
      rw [hadd, Pi.add_apply]
      ring_nf
    have hL2 : halfNormSqPosOnePart w = ∫ x, (1 / 2 : ℝ) * (max (w x - 1) 0) ^ 2 ∂μ := by
      rw [halfNormSqPosOnePart_def, norm_posOnePartLp_sq_eq_integral,
        ← MeasureTheory.integral_const_mul]
    have hL3 : innerSL ℝ (posOnePartLp w) δ = ∫ x, max (w x - 1) 0 * δ x ∂μ := by
      rw [innerSL_apply_apply, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [posOnePartLp_ae_eq w] with x hnp
      rw [hnp, Real.inner_apply]
    rw [hL1, hL2, hL3, ← MeasureTheory.integral_sub hi1 hi2,
      ← MeasureTheory.integral_sub hi12 hi3]
  have hnonneg : 0 ≤ halfNormSqPosOnePart (w + δ) - halfNormSqPosOnePart w -
      innerSL ℝ (posOnePartLp w) δ := by
    rw [hrem_eq]
    exact integral_nonneg fun x ↦ (posPart_add_sq_bounds (w x - 1) (δ x)).1
  have hupper : halfNormSqPosOnePart (w + δ) - halfNormSqPosOnePart w -
      innerSL ℝ (posOnePartLp w) δ ≤ (1 / 2 : ℝ) * ‖δ‖ ^ 2 := by
    rw [hrem_eq]
    have hdom_int : Integrable (fun x ↦ (1 / 2 : ℝ) * (δ x) ^ 2) μ :=
      ((Lp.memLp δ).integrable_sq).const_mul (1 / 2 : ℝ)
    have hdom : (1 / 2 : ℝ) * ‖δ‖ ^ 2 = ∫ x, (1 / 2 : ℝ) * (δ x) ^ 2 ∂μ := by
      rw [← Lp.integral_norm_sq_eq_norm_sq, ← MeasureTheory.integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [Real.norm_eq_abs, sq_abs]
    rw [hdom]
    exact integral_mono hrem_int hdom_int fun x ↦ (posPart_add_sq_bounds (w x - 1) (δ x)).2
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
  exact hupper

/-- `halfNormSqPosOnePart` is `C¹` on `Lp ℝ 2 μ`. -/
theorem contDiff_halfNormSqPosOnePart :
    ContDiff ℝ 1 (halfNormSqPosOnePart (μ := μ)) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun v ↦ (hasFDerivAt_halfNormSqPosOnePart v).differentiableAt, ?_⟩
  have hfd : (fderiv ℝ (halfNormSqPosOnePart (μ := μ))) = fun v ↦ innerSL ℝ (posOnePartLp v) := by
    ext v δ
    rw [(hasFDerivAt_halfNormSqPosOnePart v).fderiv]
  rw [hfd]
  exact ((innerSL ℝ : Lp ℝ 2 μ →L[ℝ] _).continuous).comp continuous_posOnePartLp

end ObstacleLpCalculus

/-! ### 2. `EvolutionSpace` $C^1$ Chain Rule and Grönwall Energy Lemma -/

section EvolutionChainRule

private theorem ae_uIoc_of_ae_restrict_Ioo {α : Type*} {a b : ℝ} (hab : a ≤ b) {f g : ℝ → α}
    (h : f =ᵐ[volume.restrict (Set.Ioo a b)] g) :
    ∀ᵐ t, t ∈ Set.uIoc a b → f t = g t := by
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 h, volume.ae_ne b] with t ht htb hmem
  rw [Set.uIoc_of_le hab] at hmem
  exact ht ⟨hmem.1, lt_of_le_of_ne hmem.2 htb⟩

private theorem uIoc_subset_uIoc_of_mem_Icc {a b s t : ℝ} (hs : s ∈ Set.Icc a b)
    (ht : t ∈ Set.Icc a b) : Set.uIoc s t ⊆ Set.uIoc a b := by
  have hab : a ≤ b := hs.1.trans hs.2
  rw [Set.uIoc_of_le hab]
  intro r hr
  rcases le_total s t with hst | hts
  · rw [Set.uIoc_of_le hst] at hr
    exact ⟨hs.1.trans_lt hr.1, hr.2.trans ht.2⟩
  · rw [Set.uIoc_comm, Set.uIoc_of_le hts] at hr
    exact ⟨ht.1.trans_lt hr.1, hr.2.trans hs.2⟩

private def toDualSymmCLM (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] : StrongDual ℝ H →L[ℝ] H where
  toFun := (InnerProductSpace.toDual ℝ H).symm
  map_add' := map_add _
  map_smul' c x := by
    simp only [RingHom.id_apply]
    exact (InnerProductSpace.toDual ℝ H).symm.map_smulₛₗ c x
  cont := (InnerProductSpace.toDual ℝ H).symm.continuous

private theorem toDualSymmCLM_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (x : StrongDual ℝ H) :
    toDualSymmCLM H x = (InnerProductSpace.toDual ℝ H).symm x := (rfl)

private theorem toDualSymmCLM_gelfandDual {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (x : H) :
    toDualSymmCLM H ((ContinuousLinearMap.id ℝ H).gelfandDual x) = x := by
  refine ext_inner_right ℝ fun y ↦ ?_
  rw [toDualSymmCLM_apply, InnerProductSpace.toDual_symm_apply,
    ContinuousLinearMap.gelfandDual_apply, ContinuousLinearMap.id_apply]

private theorem evolutionSpace_integral_fderiv_eq_sub_aux {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {a b : ℝ} (hab : a < b)
    (u : TauCeti.EvolutionSpace (ContinuousLinearMap.id ℝ H) a b)
    (w : C(Set.Icc a b, H))
    (hw_ae : (fun t ↦ TauCeti.EvolutionSpace.value u t) =ᵐ[volume.restrict (Set.Ioo a b)]
      fun t ↦ w (Set.projIcc a b hab.le t))
    {φ : H → ℝ} {φ' : H → H}
    (hφ_diff : ∀ v, HasFDerivAt φ (innerSL ℝ (φ' v)) v)
    (hφ_c1 : ContDiff ℝ 1 φ) :
    IntervalIntegrable
      (fun r ↦ TauCeti.EvolutionSpace.timeDeriv u r (φ' (TauCeti.EvolutionSpace.value u r)))
      volume a b ∧
      ∀ s t : Set.Icc a b,
        ∫ r in (s : ℝ)..(t : ℝ),
          TauCeti.EvolutionSpace.timeDeriv u r (φ' (TauCeti.EvolutionSpace.value u r)) =
          φ (w t) - φ (w s) := by
  let γ : ℝ → StrongDual ℝ H :=
    fun t ↦ (ContinuousLinearMap.id ℝ H).gelfandDual (w (Set.projIcc a b hab.le t))
  have hweak : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo a b, isOpen_Ioo⟩
      (fun t ↦ (ContinuousLinearMap.id ℝ H).gelfandDual
        ((ContinuousLinearMap.id ℝ H) (TauCeti.EvolutionSpace.value u t)))
      (TauCeti.EvolutionSpace.timeDeriv u) 1 :=
    TauCeti.EvolutionSpace.hasWeakLineDerivOn u
  have hu' : IntegrableOn (TauCeti.EvolutionSpace.timeDeriv u) (Set.Ioo a b) :=
    (Lp.memLp (TauCeti.EvolutionSpace.timeDeriv u)).integrable one_le_two
  have hγ_cont : ContinuousOn γ (Set.Icc a b) :=
    (((ContinuousLinearMap.id ℝ H).gelfandDual).continuous.comp
      (w.continuous.comp continuous_projIcc)).continuousOn
  have hγ_ae : (fun t ↦ (ContinuousLinearMap.id ℝ H).gelfandDual
      ((ContinuousLinearMap.id ℝ H) (TauCeti.EvolutionSpace.value u t))) =ᵐ[
      volume.restrict (Set.Ioo a b)] γ :=
    hw_ae.fun_comp (ContinuousLinearMap.id ℝ H).gelfandDual
  have hγ_ac : AbsolutelyContinuousOnInterval γ a b :=
    TauCeti.HasWeakLineDerivOn.absolutelyContinuousOnInterval hweak hu' hγ_cont hγ_ae hab.le
  have hγ_deriv : ∀ᵐ t, t ∈ Set.uIoc a b →
      HasDerivAt γ (TauCeti.EvolutionSpace.timeDeriv u t) t :=
    TauCeti.HasWeakLineDerivOn.ae_hasDerivAt hweak (hγ_cont.mono Set.Ioo_subset_Icc_self) hγ_ae
      hab.le
  let Tdual : StrongDual ℝ H →L[ℝ] H := toDualSymmCLM H
  let ψ : StrongDual ℝ H → ℝ := fun x ↦ φ (Tdual x)
  have hψ_c1 : ContDiff ℝ 1 ψ := hφ_c1.comp Tdual.contDiff
  have hψ_diff : ∀ x : StrongDual ℝ H,
      HasFDerivAt ψ ((innerSL ℝ (φ' (Tdual x))).comp Tdual) x := fun x ↦
    (hφ_diff (Tdual x)).comp x Tdual.hasFDerivAt
  have hcomp_ac : AbsolutelyContinuousOnInterval (ψ ∘ γ) a b :=
    hγ_ac.comp_of_contDiffAt fun _ _ ↦ hψ_c1.contDiffAt
  have hae_val : ∀ᵐ r, r ∈ Set.uIoc a b →
      TauCeti.EvolutionSpace.value u r = w (Set.projIcc a b hab.le r) :=
    ae_uIoc_of_ae_restrict_Ioo hab.le hw_ae
  have hderiv_match : ∀ᵐ r, r ∈ Set.uIoc a b →
      deriv (ψ ∘ γ) r =
        TauCeti.EvolutionSpace.timeDeriv u r (φ' (TauCeti.EvolutionSpace.value u r)) := by
    filter_upwards [hγ_deriv, hae_val] with r hdr hrval hmem
    have hcomp : HasDerivAt (ψ ∘ γ)
        (((innerSL ℝ (φ' (Tdual (γ r)))).comp Tdual) (TauCeti.EvolutionSpace.timeDeriv u r)) r :=
      (hψ_diff (γ r)).comp_hasDerivAt r (hdr hmem)
    rw [hcomp.deriv]
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    have hTγ : Tdual (γ r) = w (Set.projIcc a b hab.le r) :=
      toDualSymmCLM_gelfandDual (w (Set.projIcc a b hab.le r))
    rw [hTγ, ← hrval hmem, toDualSymmCLM_apply, real_inner_comm,
      InnerProductSpace.toDual_symm_apply]
  refine ⟨hcomp_ac.intervalIntegrable_deriv.congr_ae
    ((ae_restrict_iff' measurableSet_uIoc).2 hderiv_match), ?_⟩
  intro s t
  have hγ_ac_st : AbsolutelyContinuousOnInterval γ s t :=
    hγ_ac.mono (Set.uIcc_subset_uIcc (Set.Icc_subset_uIcc s.property)
      (Set.Icc_subset_uIcc t.property))
  have hγ_deriv_st : ∀ᵐ r, r ∈ Set.uIoc (s : ℝ) (t : ℝ) →
      HasDerivAt γ (TauCeti.EvolutionSpace.timeDeriv u r) r := by
    filter_upwards [hγ_deriv] with r hr hmem
    exact hr (uIoc_subset_uIoc_of_mem_Icc s.property t.property hmem)
  have hftc := hγ_ac_st.integral_fderiv_apply_eq_sub hγ_deriv_st hψ_c1
  have hleft : ∫ r in (s : ℝ)..(t : ℝ),
      fderiv ℝ ψ (γ r) (TauCeti.EvolutionSpace.timeDeriv u r) =
      ∫ r in (s : ℝ)..(t : ℝ),
        TauCeti.EvolutionSpace.timeDeriv u r (φ' (TauCeti.EvolutionSpace.value u r)) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hae_val] with r hrval hmem
    have hmem' := uIoc_subset_uIoc_of_mem_Icc s.property t.property hmem
    rw [(hψ_diff (γ r)).fderiv]
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    have hTγ : Tdual (γ r) = w (Set.projIcc a b hab.le r) :=
      toDualSymmCLM_gelfandDual (w (Set.projIcc a b hab.le r))
    rw [hTγ, ← hrval hmem', toDualSymmCLM_apply, real_inner_comm,
      InnerProductSpace.toDual_symm_apply]
  rw [← hleft, hftc]
  dsimp only [ψ, γ]
  rw [toDualSymmCLM_gelfandDual, toDualSymmCLM_gelfandDual,
    Set.projIcc_of_mem hab.le s.property, Set.projIcc_of_mem hab.le t.property]

/-- General $C^1$ chain rule on `TauCeti.EvolutionSpace (ContinuousLinearMap.id ℝ H) a b`:
if `φ : H → ℝ` is `C¹` with Fréchet derivative `innerSL ℝ (φ' v)`, then
`r ↦ timeDeriv u r (φ' (value u r))` is `IntervalIntegrable` on `a..b` and for all
`s, t ∈ [a, b]`, `∫ r in s..t, timeDeriv u r (φ' (value u r)) = φ (w t) - φ (w s)`. -/
theorem evolutionSpace_integral_fderiv_eq_sub {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {a b : ℝ} (hab : a < b)
    (u : TauCeti.EvolutionSpace (ContinuousLinearMap.id ℝ H) a b)
    {φ : H → ℝ} {φ' : H → H}
    (hφ_diff : ∀ v, HasFDerivAt φ (innerSL ℝ (φ' v)) v)
    (hφ_c1 : ContDiff ℝ 1 φ) :
    IntervalIntegrable
      (fun r ↦ TauCeti.EvolutionSpace.timeDeriv u r (φ' (TauCeti.EvolutionSpace.value u r)))
      volume a b ∧
      ∀ s t : Set.Icc a b,
        ∫ r in (s : ℝ)..(t : ℝ),
          TauCeti.EvolutionSpace.timeDeriv u r (φ' (TauCeti.EvolutionSpace.value u r)) =
          φ (TauCeti.EvolutionSpace.toContinuousMap hab u t) -
            φ (TauCeti.EvolutionSpace.toContinuousMap hab u s) :=
  evolutionSpace_integral_fderiv_eq_sub_aux hab u (TauCeti.EvolutionSpace.toContinuousMap hab u)
    (by simpa only [ContinuousLinearMap.id_apply] using
      TauCeti.EvolutionSpace.value_ae_eq_toContinuousMap hab u) hφ_diff hφ_c1

private theorem intervalIntegral_comp_value_eq_toContinuousMap_aux {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {T : ℝ} (hT : 0 < T)
    (u : TauCeti.EvolutionSpace (ContinuousLinearMap.id ℝ H) 0 T)
    (w : C(Set.Icc 0 T, H))
    (hw_ae : (fun t ↦ TauCeti.EvolutionSpace.value u t) =ᵐ[volume.restrict (Set.Ioo 0 T)]
      fun t ↦ w (Set.projIcc 0 T hT.le t))
    {f : H → ℝ} (hf : Continuous f) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    IntervalIntegrable (fun τ ↦ f (TauCeti.EvolutionSpace.value u τ)) volume 0 t ∧
      ∫ τ in (0 : ℝ)..t, f (TauCeti.EvolutionSpace.value u τ) =
        ∫ τ in (0 : ℝ)..t, f (w (Set.projIcc 0 T hT.le τ)) := by
  have hcont : Continuous (fun τ ↦ f (w (Set.projIcc 0 T hT.le τ))) :=
    hf.comp (w.continuous.comp continuous_projIcc)
  have hint : IntervalIntegrable (fun τ ↦ f (w (Set.projIcc 0 T hT.le τ))) volume 0 t :=
    hcont.intervalIntegrable 0 t
  have hae : ∀ᵐ τ, τ ∈ Set.uIoc 0 t →
      f (TauCeti.EvolutionSpace.value u τ) = f (w (Set.projIcc 0 T hT.le τ)) := by
    filter_upwards [ae_uIoc_of_ae_restrict_Ioo hT.le hw_ae] with τ hτ hmem
    have hmemT : τ ∈ Set.uIoc 0 T :=
      uIoc_subset_uIoc_of_mem_Icc (Set.left_mem_Icc.mpr hT.le) ht hmem
    exact congrArg f (hτ hmemT)
  refine ⟨hint.congr_ae ((ae_restrict_iff' measurableSet_uIoc).2 ?_), ?_⟩
  · filter_upwards [hae] with τ hτ hmem
    exact (hτ hmem).symm
  · exact intervalIntegral.integral_congr_ae hae

/-- Interval integrability and equality of `∫₀ᵗ f (value u τ) dτ` with the continuous
representative `∫₀ᵗ f (toContinuousMap hT u (projIcc τ)) dτ` for continuous `f : H → ℝ`. -/
theorem intervalIntegral_comp_value_eq_toContinuousMap {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {T : ℝ} (hT : 0 < T)
    (u : TauCeti.EvolutionSpace (ContinuousLinearMap.id ℝ H) 0 T)
    {f : H → ℝ} (hf : Continuous f) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    IntervalIntegrable (fun τ ↦ f (TauCeti.EvolutionSpace.value u τ)) volume 0 t ∧
      ∫ τ in (0 : ℝ)..t, f (TauCeti.EvolutionSpace.value u τ) =
        ∫ τ in (0 : ℝ)..t,
          f (TauCeti.EvolutionSpace.toContinuousMap hT u (Set.projIcc 0 T hT.le τ)) :=
  intervalIntegral_comp_value_eq_toContinuousMap_aux hT u
    (TauCeti.EvolutionSpace.toContinuousMap hT u)
    (by simpa only [ContinuousLinearMap.id_apply] using
      TauCeti.EvolutionSpace.value_ae_eq_toContinuousMap hT u) hf ht

private theorem gronwall_integrated_energy {T K c₁ c₂ : ℝ} (hT : 0 < T) (hK : 0 ≤ K)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) {φ : ℝ → ℝ} (hφ_cont : ContinuousOn φ (Set.Icc 0 T))
    (hφ_nonneg : ∀ t, 0 ≤ φ t)
    (hineq : ∀ t ∈ Set.Icc 0 T,
      φ t - φ 0 + c₁ * ∫ s in (0 : ℝ)..t, φ s ≤ (K * ∫ s in (0 : ℝ)..t, φ s) + c₂ * t) :
    (∀ t ∈ Set.Icc 0 T, φ t ≤ (φ 0 + c₂ * t) * Real.exp (K * t)) ∧
      c₁ * ∫ s in (0 : ℝ)..T, φ s ≤
        (φ 0 + c₂ * T) * (1 + K * T * Real.exp (K * T)) := by
  have hpt : ∀ t ∈ Set.Icc 0 T, φ t ≤ (φ 0 + c₂ * t) * Real.exp (K * t) := by
    intro t ht
    have hbound : ∀ s ∈ Set.Icc 0 t, φ s ≤ (φ 0 + c₂ * t) + K * ∫ τ in (0 : ℝ)..s, φ τ := by
      intro s hs
      have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
      have h0s : 0 ≤ ∫ τ in (0 : ℝ)..s, φ τ :=
        intervalIntegral.integral_nonneg hs.1 fun _ _ ↦ hφ_nonneg _
      have hdrop : 0 ≤ c₁ * ∫ τ in (0 : ℝ)..s, φ τ := mul_nonneg hc₁ h0s
      have hcs : c₂ * s ≤ c₂ * t := mul_le_mul_of_nonneg_left hs.2 hc₂
      have h1 := hineq s hsT
      calc φ s ≤ φ s + c₁ * ∫ τ in (0 : ℝ)..s, φ τ := le_add_of_nonneg_right hdrop
        _ ≤ (φ 0 + K * ∫ τ in (0 : ℝ)..s, φ τ) + c₂ * s := by linarith
        _ ≤ (φ 0 + K * ∫ τ in (0 : ℝ)..s, φ τ) + c₂ * t := add_le_add_right hcs _
        _ = (φ 0 + c₂ * t) + K * ∫ τ in (0 : ℝ)..s, φ τ := by ring
    have hg := TauCeti.le_mul_exp_of_le_add_mul_integral
      (hφ_cont.mono (Set.Icc_subset_Icc_right ht.2)) hK hbound t (Set.right_mem_Icc.mpr ht.1)
    simpa only [sub_zero] using hg
  refine ⟨hpt, ?_⟩
  have hT_ineq := hineq T (Set.right_mem_Icc.mpr hT.le)
  have hint_le : ∫ s in (0 : ℝ)..T, φ s ≤
      ∫ _ in (0 : ℝ)..T, (φ 0 + c₂ * T) * Real.exp (K * T) := by
    refine intervalIntegral.integral_mono_on hT.le
      ((hφ_cont.mono (by rw [Set.uIcc_of_le hT.le])).intervalIntegrable)
      intervalIntegrable_const fun s hs ↦ ?_
    have hexp : Real.exp (K * s) ≤ Real.exp (K * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hK)
    calc φ s ≤ (φ 0 + c₂ * s) * Real.exp (K * s) := hpt s hs
      _ ≤ (φ 0 + c₂ * T) * Real.exp (K * s) := by gcongr; exact hs.2
      _ ≤ (φ 0 + c₂ * T) * Real.exp (K * T) :=
        mul_le_mul_of_nonneg_left hexp (add_nonneg (hφ_nonneg 0) (mul_nonneg hc₂ hT.le))
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hint_le
  have hφT : 0 ≤ φ T := hφ_nonneg T
  have hKI : K * ∫ s in (0 : ℝ)..T, φ s ≤ K * (T * ((φ 0 + c₂ * T) * Real.exp (K * T))) :=
    mul_le_mul_of_nonneg_left hint_le hK
  calc c₁ * ∫ s in (0 : ℝ)..T, φ s
      ≤ (K * ∫ s in (0 : ℝ)..T, φ s) + (φ 0 + c₂ * T) := by linarith
    _ ≤ K * (T * ((φ 0 + c₂ * T) * Real.exp (K * T))) + (φ 0 + c₂ * T) :=
        add_le_add_left hKI _
    _ = (φ 0 + c₂ * T) * (1 + K * T * Real.exp (K * T)) := by ring

private theorem evolutionSpace_gronwall_energy_aux {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {K c₁ c₂ d₀ T : ℝ}
    (hT : 0 < T) (hK : 0 ≤ K) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (u : TauCeti.EvolutionSpace (ContinuousLinearMap.id ℝ H) 0 T)
    (w : C(Set.Icc 0 T, H))
    (hw_ae : (fun t ↦ TauCeti.EvolutionSpace.value u t) =ᵐ[volume.restrict (Set.Ioo 0 T)]
      fun t ↦ w (Set.projIcc 0 T hT.le t))
    {G : H → H} (hG_cont : Continuous G)
    {φ : H → ℝ} (hφ_eq : ∀ v, φ v = (1 / 2 : ℝ) * ‖G v‖ ^ 2)
    (hφ_diff : ∀ v, HasFDerivAt φ (innerSL ℝ (G v)) v)
    (hφ_c1 : ContDiff ℝ 1 φ)
    {rhs : ℝ → ℝ} (hrhs_int : IntervalIntegrable rhs volume 0 T)
    (hrhs_int_le : ∀ t ∈ Set.Icc 0 T, ∫ s in (0 : ℝ)..t, rhs s ≤ c₂ * t)
    (hinit : ‖G (w ⟨0, Set.left_mem_Icc.mpr hT.le⟩)‖ ^ 2 = d₀)
    (hpt_deriv : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      2 * TauCeti.EvolutionSpace.timeDeriv u t (G (TauCeti.EvolutionSpace.value u t)) +
        c₁ * ‖G (TauCeti.EvolutionSpace.value u t)‖ ^ 2 ≤
        K * ‖G (TauCeti.EvolutionSpace.value u t)‖ ^ 2 + rhs t) :
    (∀ t : Set.Icc 0 T, ‖G (w t)‖ ^ 2 ≤ (d₀ + c₂ * (t : ℝ)) * Real.exp (K * t)) ∧
      c₁ * ∫ t in (0 : ℝ)..T, ‖G (TauCeti.EvolutionSpace.value u t)‖ ^ 2 ≤
        (d₀ + c₂ * T) * (1 + K * T * Real.exp (K * T)) := by
  have hchain := evolutionSpace_integral_fderiv_eq_sub_aux hT u w hw_ae hφ_diff hφ_c1
  let ψ : ℝ → ℝ := fun τ ↦ ‖G (w (Set.projIcc 0 T hT.le τ))‖ ^ 2
  have hψ_cont : Continuous ψ :=
    (continuous_norm.comp (hG_cont.comp (w.continuous.comp continuous_projIcc))).pow 2
  have hψ_eval : ∀ t (ht : t ∈ Set.Icc 0 T), ψ t = ‖G (w ⟨t, ht⟩)‖ ^ 2 := fun t ht ↦ by
    dsimp only [ψ]
    rw [Set.projIcc_of_mem hT.le ht]
  have hψ0 : ψ 0 = d₀ := by
    rw [hψ_eval 0 (Set.left_mem_Icc.mpr hT.le)]
    exact hinit
  have hineq : ∀ t ∈ Set.Icc 0 T,
      ψ t - ψ 0 + c₁ * ∫ s in (0 : ℝ)..t, ψ s ≤
        (K * ∫ s in (0 : ℝ)..t, ψ s) + c₂ * t := by
    intro t ht
    have hsub := hchain.2 ⟨0, Set.left_mem_Icc.mpr hT.le⟩ ⟨t, ht⟩
    have hψ_eq : ψ t - ψ 0 =
        2 * ∫ s in (0 : ℝ)..t,
          TauCeti.EvolutionSpace.timeDeriv u s (G (TauCeti.EvolutionSpace.value u s)) := by
      rw [hψ_eval t ht, hψ_eval 0 (Set.left_mem_Icc.mpr hT.le), hsub,
        hφ_eq (w ⟨t, ht⟩), hφ_eq (w ⟨0, Set.left_mem_Icc.mpr hT.le⟩)]
      ring
    have hval := intervalIntegral_comp_value_eq_toContinuousMap_aux hT u w hw_ae
      (f := fun z ↦ ‖G z‖ ^ 2) ((continuous_norm.comp hG_cont).pow 2) ht
    have hchain_t : IntervalIntegrable (fun s ↦
        TauCeti.EvolutionSpace.timeDeriv u s (G (TauCeti.EvolutionSpace.value u s))) volume 0 t :=
      hchain.1.mono_set (Set.uIcc_subset_uIcc_left (Set.Icc_subset_uIcc ht))
    have h_lhs_int : IntervalIntegrable (fun s ↦
        2 * TauCeti.EvolutionSpace.timeDeriv u s (G (TauCeti.EvolutionSpace.value u s)) +
          c₁ * ‖G (TauCeti.EvolutionSpace.value u s)‖ ^ 2) volume 0 t :=
      (hchain_t.const_mul 2).add (hval.1.const_mul c₁)
    have hrhs_t : IntervalIntegrable rhs volume 0 t :=
      hrhs_int.mono_set (Set.uIcc_subset_uIcc_left (Set.Icc_subset_uIcc ht))
    have h_rhs_int : IntervalIntegrable (fun s ↦
        K * ‖G (TauCeti.EvolutionSpace.value u s)‖ ^ 2 + rhs s) volume 0 t :=
      (hval.1.const_mul K).add hrhs_t
    have hae_t : (fun s ↦
        2 * TauCeti.EvolutionSpace.timeDeriv u s (G (TauCeti.EvolutionSpace.value u s)) +
          c₁ * ‖G (TauCeti.EvolutionSpace.value u s)‖ ^ 2) ≤ᵐ[volume.restrict (Set.Icc 0 t)]
        fun s ↦ K * ‖G (TauCeti.EvolutionSpace.value u s)‖ ^ 2 + rhs s := by
      rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 hpt_deriv,
        volume.ae_ne 0, volume.ae_ne t] with s hs hs0 hst hmem
      exact hs ⟨lt_of_le_of_ne hmem.1 hs0.symm, (lt_of_le_of_ne hmem.2 hst).trans_le ht.2⟩
    have him := intervalIntegral.integral_mono_ae_restrict ht.1 h_lhs_int h_rhs_int hae_t
    rw [intervalIntegral.integral_add (hchain_t.const_mul 2) (hval.1.const_mul c₁),
      intervalIntegral.integral_add (hval.1.const_mul K) hrhs_t,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at him
    have hrhs_le := hrhs_int_le t ht
    have hval' : ∫ τ in (0 : ℝ)..t, ‖G (TauCeti.EvolutionSpace.value u τ)‖ ^ 2 =
        ∫ τ in (0 : ℝ)..t, ψ τ := hval.2
    rw [hψ_eq, ← hval']
    linarith
  have hgron := gronwall_integrated_energy hT hK hc₁ hc₂ hψ_cont.continuousOn
    (fun _ ↦ sq_nonneg _) hineq
  refine ⟨fun t ↦ ?_, ?_⟩
  · have ht := hgron.1 t.1 t.property
    rw [hψ_eval t.1 t.property, hψ0] at ht
    exact ht
  · have hT_val := intervalIntegral_comp_value_eq_toContinuousMap_aux hT u w hw_ae
      (f := fun z ↦ ‖G z‖ ^ 2) ((continuous_norm.comp hG_cont).pow 2)
      (Set.right_mem_Icc.mpr hT.le)
    have hgr2 := hgron.2
    have hT_val' : ∫ τ in (0 : ℝ)..T, ‖G (TauCeti.EvolutionSpace.value u τ)‖ ^ 2 =
        ∫ τ in (0 : ℝ)..T, ψ τ := hT_val.2
    rw [← hT_val', hψ0] at hgr2
    exact hgr2

/-- Unified integral Grönwall energy lemma along
`TauCeti.EvolutionSpace (ContinuousLinearMap.id ℝ H) 0 T`:
given `G : H → H` continuous whose half-squared norm `φ v = (1/2) ‖G v‖²` is `C¹`
with derivative `innerSL ℝ (G v)`, a differential inequality
`2 * u'(t)(G(u(t))) + c₁ * ‖G(u(t))‖² ≤ K * ‖G(u(t))‖² + rhs(t)` yields both a pointwise bound on
`[0, T]` and an integrated bound `c₁ * ∫₀ᵀ ‖G(u(t))‖² dt ≤ (d₀ + c₂ T)(1 + K T exp(K T))`. -/
theorem evolutionSpace_gronwall_energy {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {K c₁ c₂ d₀ T : ℝ}
    (hT : 0 < T) (hK : 0 ≤ K) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (u : TauCeti.EvolutionSpace (ContinuousLinearMap.id ℝ H) 0 T)
    {G : H → H} (hG_cont : Continuous G)
    {φ : H → ℝ} (hφ_eq : ∀ v, φ v = (1 / 2 : ℝ) * ‖G v‖ ^ 2)
    (hφ_diff : ∀ v, HasFDerivAt φ (innerSL ℝ (G v)) v)
    (hφ_c1 : ContDiff ℝ 1 φ)
    {rhs : ℝ → ℝ} (hrhs_int : IntervalIntegrable rhs volume 0 T)
    (hrhs_int_le : ∀ t ∈ Set.Icc 0 T, ∫ s in (0 : ℝ)..t, rhs s ≤ c₂ * t)
    (hinit : ‖G (TauCeti.EvolutionSpace.toContinuousMap hT u
      ⟨0, Set.left_mem_Icc.mpr hT.le⟩)‖ ^ 2 = d₀)
    (hpt_deriv : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      2 * TauCeti.EvolutionSpace.timeDeriv u t (G (TauCeti.EvolutionSpace.value u t)) +
        c₁ * ‖G (TauCeti.EvolutionSpace.value u t)‖ ^ 2 ≤
        K * ‖G (TauCeti.EvolutionSpace.value u t)‖ ^ 2 + rhs t) :
    (∀ t : Set.Icc 0 T,
      ‖G (TauCeti.EvolutionSpace.toContinuousMap hT u t)‖ ^ 2 ≤
        (d₀ + c₂ * (t : ℝ)) * Real.exp (K * t)) ∧
      c₁ * ∫ t in (0 : ℝ)..T, ‖G (TauCeti.EvolutionSpace.value u t)‖ ^ 2 ≤
        (d₀ + c₂ * T) * (1 + K * T * Real.exp (K * T)) :=
  evolutionSpace_gronwall_energy_aux hT hK hc₁ hc₂ u
    (TauCeti.EvolutionSpace.toContinuousMap hT u)
    (by simpa only [ContinuousLinearMap.id_apply] using
      TauCeti.EvolutionSpace.value_ae_eq_toContinuousMap hT u)
    hG_cont hφ_eq hφ_diff hφ_c1 hrhs_int hrhs_int_le hinit hpt_deriv

end EvolutionChainRule

end Papers.arxiv_1805_09408

end
