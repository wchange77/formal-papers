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

public import Papers.arxiv_1805_09408.YosidaObstacle

import Mathlib.Analysis.ODE.DiscreteGronwall
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Semi-Implicit Time Discretization and Discrete Stability (`Remark 1`)

This module formalizes the semi-implicit time discretization $P_{\varepsilon,r}(u^n)$
(Eq. (15)) and inner linearizing scheme $P_j(u^n)$ (Eq. (17)), together with
**Remark 1** (`arxiv.tex:814–816`), from Section 4.1 of Ramírez, Galiano, and Schiavi
(`arXiv:1805.09408v1`).

## Main declarations

* `Papers.arxiv_1805_09408.timeStepSize`, `Papers.arxiv_1805_09408.rSeq`: uniform time step
  `τ = T / N` and geometric penalty sequence `r_j = 2^(-j) r₀`.
* `Papers.arxiv_1805_09408.IsTimeDiscreteYosidaStep`,
  `Papers.arxiv_1805_09408.IsIteratedYosidaStep`: semi-implicit time-step problem
  $P_{\varepsilon,r}(u^n)$ (Eq. (15)) and inner linearizing problem $P_j(u^n)$
  (Eq. (17)).
* `Papers.arxiv_1805_09408.linfDiffBound`: $L^\infty$-norm stopping criterion (Eq. (18)).
* `Papers.arxiv_1805_09408.discrete_step_negPart_ineq`,
  `Papers.arxiv_1805_09408.discrete_step_posOnePart_ineq`: one-step obstacle-excess energy
  inequalities for $P_{\varepsilon,r}(u^n)$.
* `Papers.arxiv_1805_09408.discrete_stability_remark1`,
  `Papers.arxiv_1805_09408.discrete_stability_uniform_of_half`: **Remark 1** discrete
  $O(r)$-stability bounds for $0 < \tau < (2a + 1)^{-1}$ and uniformly in $N$ when
  $\tau(2a + 1) \le 1/2$.

## Source correspondence (`arXiv:1805.09408v1`, `arxiv.tex`)

* Section 4.1 (`arxiv.tex:746–811`, Eqs. (15), (17), (18)): `timeStepSize`, `rSeq`,
  `IsTimeDiscreteYosidaStep`, `isTimeDiscreteYosidaStep_iff_yosidaPenalty`,
  `IsIteratedYosidaStep`, `linfDiffBound`.
* Section 4.1, **Remark 1** (`arxiv.tex:814–816`): `discrete_step_negPart_ineq`,
  `discrete_step_posOnePart_ineq`, `discrete_stability_remark1`,
  `discrete_stability_uniform_of_half`.

## Formalization notes

* In Section 4.1 (`arxiv.tex:815`), **Remark 1** refers to `$P_j(u^n)$ (15)`,
  conflating Eq. (15) ($P_{\varepsilon,r}(u^n)$) with the notation $P_j(u^n)$
  (Eq. (17)). Discrete $O(r)$-stability applies directly to $P_{\varepsilon,r}(u^n)$.
-/

public section

noncomputable section

namespace Papers.arxiv_1805_09408

open MeasureTheory Set Finset Real
open scoped ENNReal BigOperators

section TimeDiscretization

variable {X : Type*} [MeasurableSpace X]

/-- Uniform time step size `τ = T / N`. -/
def timeStepSize (T : ℝ) (N : ℕ) : ℝ :=
  T / (N : ℝ)

/-- Definitional formula for `timeStepSize`. -/
theorem timeStepSize_def (T : ℝ) (N : ℕ) : timeStepSize T N = T / (N : ℝ) := (rfl)

/-- Decreasing Yosida parameter sequence `r_j = 2^(-j) * r₀`. -/
def rSeq (r₀ : ℝ) (j : ℕ) : ℝ :=
  (2 : ℝ) ^ (-(j : ℤ)) * r₀

/-- Definitional formula for `rSeq`. -/
theorem rSeq_def (r₀ : ℝ) (j : ℕ) : rSeq r₀ j = (2 : ℝ) ^ (-(j : ℤ)) * r₀ := (rfl)

/-- Positivity of `rSeq r₀ j` whenever `0 < r₀`. -/
theorem rSeq_pos {r₀ : ℝ} (hr₀ : 0 < r₀) (j : ℕ) : 0 < rSeq r₀ j := by
  rw [rSeq_def]
  positivity

/-- One step of the semi-implicit Yosida problem $P_{\varepsilon,r}(u^n)$. -/
def IsTimeDiscreteYosidaStep (μ : Measure X) (w : X → X → ℝ)
    (α ε p r a τ : ℝ) (b uPrev v : X → ℝ) : Prop :=
  ∀ᵐ x ∂μ,
    (1 - τ * a) * v x - τ * α * semiImplicitNonlocalFlux μ w ε p uPrev v x +
      (τ / r) * (v x * chiZero v x + (v x - 1) * chiOne v x) =
      uPrev x - τ * b x

/-- Equivalent formulation of `IsTimeDiscreteYosidaStep` via `yosidaPenalty`. -/
theorem isTimeDiscreteYosidaStep_iff_yosidaPenalty (μ : Measure X) (w : X → X → ℝ)
    (α ε p r a τ : ℝ) (b uPrev v : X → ℝ) :
    IsTimeDiscreteYosidaStep μ w α ε p r a τ b uPrev v ↔
      ∀ᵐ x ∂μ,
        (1 - τ * a) * v x - τ * α * semiImplicitNonlocalFlux μ w ε p uPrev v x +
          τ * yosidaPenalty r (v x) =
          uPrev x - τ * b x := by
  refine Filter.eventually_congr (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [yosidaPenalty_eq_chi]
  ring_nf

/-- One inner linearizing step $P_j(u^n)$, where the
obstacle multipliers `χ₀, χ₁` are frozen at `vPrev = u_j^(n+1)`. -/
def IsIteratedYosidaStep (μ : Measure X) (w : X → X → ℝ)
    (α ε p rj a τ : ℝ) (b uPrev vPrev vNext : X → ℝ) : Prop :=
  ∀ᵐ x ∂μ,
    (1 - τ * a) * vNext x - τ * α * semiImplicitNonlocalFlux μ w ε p uPrev vNext x +
      (τ / rj) * (vNext x * chiZero vPrev x + (vNext x - 1) * chiOne vPrev x) =
      uPrev x - τ * b x

/-- Definitional formula for `IsIteratedYosidaStep`. -/
theorem isIteratedYosidaStep_def (μ : Measure X) (w : X → X → ℝ)
    (α ε p rj a τ : ℝ) (b uPrev vPrev vNext : X → ℝ) :
    IsIteratedYosidaStep μ w α ε p rj a τ b uPrev vPrev vNext =
      ∀ᵐ x ∂μ,
        (1 - τ * a) * vNext x - τ * α * semiImplicitNonlocalFlux μ w ε p uPrev vNext x +
          (τ / rj) * (vNext x * chiZero vPrev x + (vNext x - 1) * chiOne vPrev x) =
          uPrev x - τ * b x := (rfl)

/-- $L^\infty(\mu)$ stopping criterion `‖vNext - vPrev‖_{L^∞(μ)} < tol`. -/
def linfDiffBound (μ : Measure X) (vNext vPrev : X → ℝ) (tol : ℝ) : Prop :=
  eLpNorm (fun x ↦ vNext x - vPrev x) ⊤ μ < ENNReal.ofReal tol

/-- Definitional formula for `linfDiffBound`. -/
theorem linfDiffBound_def (μ : Measure X) (vNext vPrev : X → ℝ) (tol : ℝ) :
    linfDiffBound μ vNext vPrev tol =
      (eLpNorm (fun x ↦ vNext x - vPrev x) ⊤ μ < ENNReal.ofReal tol) := (rfl)

private theorem pointwise_half_sq_prod (b c : ℝ) :
    b * c ≤ (1 / 2 : ℝ) * b ^ 2 + (1 / 2 : ℝ) * c ^ 2 := by
  nlinarith [sq_nonneg (b - c)]

private theorem pointwise_neg_mul_negPart_le (s t : ℝ) :
    s * (-max (-t) 0) ≤ max (-s) 0 * max (-t) 0 := by
  have h1 : -s ≤ max (-s) 0 := le_max_left _ _
  have h2 : 0 ≤ max (-t) 0 := le_max_right _ _
  calc s * (-max (-t) 0) = (-s) * max (-t) 0 := by ring
    _ ≤ max (-s) 0 * max (-t) 0 := mul_le_mul_of_nonneg_right h1 h2

private theorem pointwise_sub_one_posPart_step (a τ b s t : ℝ) :
    (1 - τ * a) * t * max (t - 1) 0 - (s - τ * b) * max (t - 1) 0 ≥
      (1 - τ * a) * (max (t - 1) 0) ^ 2 - max (s - 1) 0 * max (t - 1) 0 -
        τ * (a - b) * max (t - 1) 0 := by
  have h1 : (s - 1) * max (t - 1) 0 ≤ max (s - 1) 0 * max (t - 1) 0 :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (le_max_right _ _)
  rcases le_or_gt t 1 with ht | ht
  · rw [max_eq_right (sub_nonpos.mpr ht)]
    simp
  · rw [max_eq_left (sub_nonneg.mpr ht.le)] at h1 ⊢
    have hdiff : (1 - τ * a) * t * (t - 1) - (s - τ * b) * (t - 1) -
        ((1 - τ * a) * (t - 1) ^ 2 - max (s - 1) 0 * (t - 1) - τ * (a - b) * (t - 1)) =
        max (s - 1) 0 * (t - 1) - (s - 1) * (t - 1) := by ring
    linarith

private theorem integrable_semiImplicit_flux_mul_of_le_two {μ : Measure X} [IsFiniteMeasure μ]
    {w : X → X → ℝ} {Mw : ℝ} (hw_symm : ∀ x y, w x y = w y x)
    (hw_meas : AEStronglyMeasurable (Function.uncurry w) (μ.prod μ))
    (hw_bdd : ∀ x y, |w x y| ≤ Mw) {ε p : ℝ} (hε : 0 < ε) (hp2 : p ≤ 2)
    {uPrev v g : X → ℝ} (huPrev : MemLp uPrev 2 μ) (hv : MemLp v 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x ↦ semiImplicitNonlocalFlux μ w ε p uPrev v x * g x) μ :=
  (integral_semiImplicitNonlocalFlux_mul_eq hw_symm ε p
    (integrable_prod_semiImplicitKernel_mul hw_meas hw_bdd hε hp2
      huPrev.aestronglyMeasurable hv hg)).1

/-- One-step `u⁻` energy inequality for `IsTimeDiscreteYosidaStep`:
`(1 - τ (2a + 1)) ‖v⁻‖² + (2 τ / r) ‖v⁻‖² ≤ ‖(uPrev)⁻‖² + τ ‖b‖²`. -/
theorem discrete_step_negPart_ineq {μ : Measure X} [IsFiniteMeasure μ]
    {w : X → X → ℝ} {Mw : ℝ} (hw_symm : ∀ x y, w x y = w y x)
    (hw_nonneg : ∀ x y, 0 ≤ w x y)
    (hw_meas : AEStronglyMeasurable (Function.uncurry w) (μ.prod μ))
    (hw_bdd : ∀ x y, |w x y| ≤ Mw)
    {α ε p r a τ : ℝ} (hα : 0 ≤ α) (hε : 0 < ε) (hp2 : p ≤ 2) (hτ : 0 ≤ τ)
    {b uPrev v : X → ℝ} (huPrev : MemLp uPrev 2 μ) (hv : MemLp v 2 μ) (hb : MemLp b 2 μ)
    (hstep : IsTimeDiscreteYosidaStep μ w α ε p r a τ b uPrev v) :
    (1 - τ * (2 * a + 1)) * ∫ x, (max (-v x) 0) ^ 2 ∂μ +
        (2 * τ / r) * ∫ x, (max (-v x) 0) ^ 2 ∂μ ≤
      ∫ x, (max (-uPrev x) 0) ^ 2 ∂μ + τ * ∫ x, b x ^ 2 ∂μ := by
  have hvp_mem : MemLp (fun x ↦ max (-v x) 0) 2 μ := memLp_negPart hv
  have hup_mem : MemLp (fun x ↦ max (-uPrev x) 0) 2 μ := memLp_negPart huPrev
  have hvp_neg_mem : MemLp (fun x ↦ -max (-v x) 0) 2 μ := hvp_mem.neg
  have hflux_int : Integrable
      (fun x ↦ semiImplicitNonlocalFlux μ w ε p uPrev v x * max (-v x) 0) μ :=
    integrable_semiImplicit_flux_mul_of_le_two hw_symm hw_meas hw_bdd hε hp2 huPrev hv hvp_mem
  have hflux_nn : 0 ≤ ∫ x, semiImplicitNonlocalFlux μ w ε p uPrev v x * max (-v x) 0 ∂μ :=
    integral_semiImplicitNonlocalFlux_mul_negPart_nonneg hw_symm hw_nonneg hw_meas hw_bdd
      hε hp2 huPrev.aestronglyMeasurable hv
  have hpt : (fun x ↦ (1 - τ * a) * (max (-v x) 0) ^ 2 +
      (τ / r) * (max (-v x) 0) ^ 2 +
      τ * α * (semiImplicitNonlocalFlux μ w ε p uPrev v x * max (-v x) 0)) =ᵐ[μ]
      fun x ↦ uPrev x * (-max (-v x) 0) + τ * (b x * max (-v x) 0) := by
    rw [isTimeDiscreteYosidaStep_iff_yosidaPenalty] at hstep
    filter_upwards [hstep] with x hx
    have hmul := congrArg (· * (-max (-v x) 0)) hx
    have hyos := yosidaPenalty_mul_neg_negPart r (v x)
    have hself : v x * (-max (-v x) 0) = (max (-v x) 0) ^ 2 := by
      rcases le_or_gt (v x) 0 with h | h
      · rw [max_eq_left (neg_nonneg.mpr h)]; ring
      · rw [max_eq_right (neg_nonpos.mpr h.le)]; ring
    calc (1 - τ * a) * (max (-v x) 0) ^ 2 + (τ / r) * (max (-v x) 0) ^ 2 +
          τ * α * (semiImplicitNonlocalFlux μ w ε p uPrev v x * max (-v x) 0)
        = (1 - τ * a) * (v x * (-max (-v x) 0)) -
            τ * α * semiImplicitNonlocalFlux μ w ε p uPrev v x * (-max (-v x) 0) +
            τ * (yosidaPenalty r (v x) * (-max (-v x) 0)) := by
          rw [hself, hyos]; ring
      _ = ((1 - τ * a) * v x - τ * α * semiImplicitNonlocalFlux μ w ε p uPrev v x +
            τ * yosidaPenalty r (v x)) * (-max (-v x) 0) := by ring
      _ = (uPrev x - τ * b x) * (-max (-v x) 0) := by rw [hmul]
      _ = uPrev x * (-max (-v x) 0) + τ * (b x * max (-v x) 0) := by ring
  have hi1 : Integrable (fun x ↦ (1 - τ * a) * (max (-v x) 0) ^ 2) μ :=
    (hvp_mem.integrable_sq).const_mul _
  have hi2 : Integrable (fun x ↦ (τ / r) * (max (-v x) 0) ^ 2) μ :=
    (hvp_mem.integrable_sq).const_mul _
  have hi12 : Integrable (fun x ↦
      (1 - τ * a) * (max (-v x) 0) ^ 2 + (τ / r) * (max (-v x) 0) ^ 2) μ := hi1.add hi2
  have hi3 : Integrable
      (fun x ↦ τ * α * (semiImplicitNonlocalFlux μ w ε p uPrev v x * max (-v x) 0)) μ :=
    hflux_int.const_mul _
  have hi4 : Integrable (fun x ↦ uPrev x * (-max (-v x) 0)) μ :=
    huPrev.integrable_mul hvp_neg_mem
  have hi5 : Integrable (fun x ↦ τ * (b x * max (-v x) 0)) μ :=
    (hb.integrable_mul hvp_mem).const_mul _
  have hint := integral_congr_ae hpt
  rw [integral_add hi12 hi3, integral_add hi1 hi2, integral_add hi4 hi5,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul] at hint
  have hbound_rhs : ∫ x, uPrev x * (-max (-v x) 0) ∂μ + τ * ∫ x, b x * max (-v x) 0 ∂μ ≤
      (1 / 2 : ℝ) * ∫ x, (max (-uPrev x) 0) ^ 2 ∂μ + (1 / 2 : ℝ) * ∫ x, (max (-v x) 0) ^ 2 ∂μ +
        τ * ((1 / 2 : ℝ) * ∫ x, b x ^ 2 ∂μ + (1 / 2 : ℝ) * ∫ x, (max (-v x) 0) ^ 2 ∂μ) := by
    have hR1 : ∫ x, uPrev x * (-max (-v x) 0) ∂μ ≤
        (1 / 2 : ℝ) * ∫ x, (max (-uPrev x) 0) ^ 2 ∂μ +
          (1 / 2 : ℝ) * ∫ x, (max (-v x) 0) ^ 2 ∂μ := by
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add (hup_mem.integrable_sq.const_mul _) (hvp_mem.integrable_sq.const_mul _)]
      refine integral_mono hi4 ((hup_mem.integrable_sq.const_mul _).add
        (hvp_mem.integrable_sq.const_mul _)) fun x ↦
          (pointwise_neg_mul_negPart_le (uPrev x) (v x)).trans
            (pointwise_half_sq_prod (max (-uPrev x) 0) (max (-v x) 0))
    have hR2 : ∫ x, b x * max (-v x) 0 ∂μ ≤
        (1 / 2 : ℝ) * ∫ x, b x ^ 2 ∂μ + (1 / 2 : ℝ) * ∫ x, (max (-v x) 0) ^ 2 ∂μ := by
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add (hb.integrable_sq.const_mul _) (hvp_mem.integrable_sq.const_mul _)]
      refine integral_mono (hb.integrable_mul hvp_mem) ((hb.integrable_sq.const_mul _).add
        (hvp_mem.integrable_sq.const_mul _)) fun x ↦
          pointwise_half_sq_prod (b x) (max (-v x) 0)
    have hR2' := mul_le_mul_of_nonneg_left hR2 hτ
    linarith
  have hflux_term : 0 ≤ τ * α * ∫ x, semiImplicitNonlocalFlux μ w ε p uPrev v x *
      max (-v x) 0 ∂μ :=
    mul_nonneg (mul_nonneg hτ hα) hflux_nn
  have h1_eq : τ * ((1 / 2 : ℝ) * ∫ x, b x ^ 2 ∂μ + (1 / 2 : ℝ) * ∫ x, (max (-v x) 0) ^ 2 ∂μ) =
      (1 / 2 : ℝ) * (τ * ∫ x, b x ^ 2 ∂μ) +
        (1 / 2 : ℝ) * (τ * ∫ x, (max (-v x) 0) ^ 2 ∂μ) := by ring
  have h2_eq : (1 - τ * (2 * a + 1)) * ∫ x, (max (-v x) 0) ^ 2 ∂μ +
      (2 * τ / r) * ∫ x, (max (-v x) 0) ^ 2 ∂μ =
      2 * ((1 - τ * a) * ∫ x, (max (-v x) 0) ^ 2 ∂μ +
        (τ / r) * ∫ x, (max (-v x) 0) ^ 2 ∂μ) -
        ∫ x, (max (-v x) 0) ^ 2 ∂μ - τ * ∫ x, (max (-v x) 0) ^ 2 ∂μ := by ring
  linarith

/-- One-step `(v - 1)⁺` energy inequality for `IsTimeDiscreteYosidaStep`:
`(1 - τ (2a + 1)) ‖(v - 1)⁺‖² + (2 τ / r) ‖(v - 1)⁺‖² ≤ ‖(uPrev - 1)⁺‖² + τ ‖a - b‖²`. -/
theorem discrete_step_posOnePart_ineq {μ : Measure X} [IsFiniteMeasure μ]
    {w : X → X → ℝ} {Mw : ℝ} (hw_symm : ∀ x y, w x y = w y x)
    (hw_nonneg : ∀ x y, 0 ≤ w x y)
    (hw_meas : AEStronglyMeasurable (Function.uncurry w) (μ.prod μ))
    (hw_bdd : ∀ x y, |w x y| ≤ Mw)
    {α ε p r a τ : ℝ} (hα : 0 ≤ α) (hε : 0 < ε) (hp2 : p ≤ 2) (hτ : 0 ≤ τ)
    {b uPrev v : X → ℝ} (huPrev : MemLp uPrev 2 μ) (hv : MemLp v 2 μ) (hb : MemLp b 2 μ)
    (hstep : IsTimeDiscreteYosidaStep μ w α ε p r a τ b uPrev v) :
    (1 - τ * (2 * a + 1)) * ∫ x, (max (v x - 1) 0) ^ 2 ∂μ +
        (2 * τ / r) * ∫ x, (max (v x - 1) 0) ^ 2 ∂μ ≤
      ∫ x, (max (uPrev x - 1) 0) ^ 2 ∂μ + τ * ∫ x, (a - b x) ^ 2 ∂μ := by
  have hvp_mem : MemLp (fun x ↦ max (v x - 1) 0) 2 μ := memLp_sub_one_posPart hv
  have hup_mem : MemLp (fun x ↦ max (uPrev x - 1) 0) 2 μ := memLp_sub_one_posPart huPrev
  have hab_mem : MemLp (fun x ↦ a - b x) 2 μ := (memLp_const a).sub hb
  have hflux_int : Integrable
      (fun x ↦ semiImplicitNonlocalFlux μ w ε p uPrev v x * max (v x - 1) 0) μ :=
    integrable_semiImplicit_flux_mul_of_le_two hw_symm hw_meas hw_bdd hε hp2 huPrev hv hvp_mem
  have hflux_np : ∫ x, semiImplicitNonlocalFlux μ w ε p uPrev v x * max (v x - 1) 0 ∂μ ≤ 0 :=
    integral_semiImplicitNonlocalFlux_mul_sub_one_posPart_nonpos hw_symm hw_nonneg hw_meas hw_bdd
      hε hp2 huPrev.aestronglyMeasurable hv
  have hyos_int : Integrable (fun x ↦ yosidaPenalty r (v x) * max (v x - 1) 0) μ := by
    have h1 : (fun x ↦ yosidaPenalty r (v x) * max (v x - 1) 0) =
        fun x ↦ (1 / r) * (max (v x - 1) 0) ^ 2 := by
      ext x
      exact yosidaPenalty_mul_sub_one_posPart r (v x)
    rw [h1]
    exact hvp_mem.integrable_sq.const_mul _
  have hpt : (fun x ↦ (1 - τ * a) * v x * max (v x - 1) 0 -
      (uPrev x - τ * b x) * max (v x - 1) 0 +
      τ * (yosidaPenalty r (v x) * max (v x - 1) 0)) =ᵐ[μ]
      fun x ↦ τ * α * (semiImplicitNonlocalFlux μ w ε p uPrev v x * max (v x - 1) 0) := by
    rw [isTimeDiscreteYosidaStep_iff_yosidaPenalty] at hstep
    filter_upwards [hstep] with x hx
    have hmul := congrArg (· * max (v x - 1) 0) hx
    linear_combination hmul
  have hi_v : Integrable (fun x ↦ (1 - τ * a) * v x * max (v x - 1) 0) μ :=
    ((hv.integrable_mul hvp_mem).const_mul (1 - τ * a)).congr
      (Filter.Eventually.of_forall fun _ ↦ by simp only [Pi.mul_apply]; ring)
  have hi_u : Integrable (fun x ↦ (uPrev x - τ * b x) * max (v x - 1) 0) μ :=
    (huPrev.sub (hb.const_mul τ)).integrable_mul hvp_mem
  have hi_vu : Integrable (fun x ↦
      (1 - τ * a) * v x * max (v x - 1) 0 - (uPrev x - τ * b x) * max (v x - 1) 0) μ :=
    hi_v.sub hi_u
  have hint := integral_congr_ae hpt
  rw [integral_add hi_vu (hyos_int.const_mul τ),
    integral_sub hi_v hi_u, integral_const_mul, integral_const_mul] at hint
  have hyos_eq : ∫ x, yosidaPenalty r (v x) * max (v x - 1) 0 ∂μ =
      (1 / r) * ∫ x, (max (v x - 1) 0) ^ 2 ∂μ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    exact yosidaPenalty_mul_sub_one_posPart r (v x)
  have h_lower : (1 - τ * a) * ∫ x, (max (v x - 1) 0) ^ 2 ∂μ -
      ∫ x, max (uPrev x - 1) 0 * max (v x - 1) 0 ∂μ -
      τ * ∫ x, (a - b x) * max (v x - 1) 0 ∂μ ≤
      ∫ x, (1 - τ * a) * v x * max (v x - 1) 0 ∂μ -
        ∫ x, (uPrev x - τ * b x) * max (v x - 1) 0 ∂μ := by
    have hi_p1 : Integrable (fun x ↦ (1 - τ * a) * (max (v x - 1) 0) ^ 2) μ :=
      hvp_mem.integrable_sq.const_mul _
    have hi_p2 : Integrable (fun x ↦ max (uPrev x - 1) 0 * max (v x - 1) 0) μ :=
      (hup_mem.integrable_mul hvp_mem).congr (Filter.Eventually.of_forall fun _ ↦ rfl)
    have hi_p12 : Integrable (fun x ↦
        (1 - τ * a) * (max (v x - 1) 0) ^ 2 - max (uPrev x - 1) 0 * max (v x - 1) 0) μ :=
      hi_p1.sub hi_p2
    have hi_p3 : Integrable (fun x ↦ τ * ((a - b x) * max (v x - 1) 0)) μ :=
      (hab_mem.integrable_mul hvp_mem).const_mul τ
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub hi_p1 hi_p2,
      ← integral_sub hi_p12 hi_p3, ← integral_sub hi_v hi_u]
    refine integral_mono (hi_p12.sub hi_p3) (hi_v.sub hi_u) fun x ↦ ?_
    linarith [pointwise_sub_one_posPart_step a τ (b x) (uPrev x) (v x)]
  have hR1 : ∫ x, max (uPrev x - 1) 0 * max (v x - 1) 0 ∂μ ≤
      (1 / 2 : ℝ) * ∫ x, (max (uPrev x - 1) 0) ^ 2 ∂μ +
        (1 / 2 : ℝ) * ∫ x, (max (v x - 1) 0) ^ 2 ∂μ := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hup_mem.integrable_sq.const_mul _) (hvp_mem.integrable_sq.const_mul _)]
    refine integral_mono (hup_mem.integrable_mul hvp_mem) ((hup_mem.integrable_sq.const_mul _).add
      (hvp_mem.integrable_sq.const_mul _)) fun x ↦
        pointwise_half_sq_prod (max (uPrev x - 1) 0) (max (v x - 1) 0)
  have hR2 : ∫ x, (a - b x) * max (v x - 1) 0 ∂μ ≤
      (1 / 2 : ℝ) * ∫ x, (a - b x) ^ 2 ∂μ + (1 / 2 : ℝ) * ∫ x, (max (v x - 1) 0) ^ 2 ∂μ := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hab_mem.integrable_sq.const_mul _) (hvp_mem.integrable_sq.const_mul _)]
    refine integral_mono (hab_mem.integrable_mul hvp_mem) ((hab_mem.integrable_sq.const_mul _).add
      (hvp_mem.integrable_sq.const_mul _)) fun x ↦
        pointwise_half_sq_prod (a - b x) (max (v x - 1) 0)
  have hR2' := mul_le_mul_of_nonneg_left hR2 hτ
  have hflux_term : τ * α * ∫ x, semiImplicitNonlocalFlux μ w ε p uPrev v x *
      max (v x - 1) 0 ∂μ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hτ hα) hflux_np
  rw [hyos_eq] at hint
  have h1_eq : τ * ((1 / 2 : ℝ) * ∫ x, (a - b x) ^ 2 ∂μ +
      (1 / 2 : ℝ) * ∫ x, (max (v x - 1) 0) ^ 2 ∂μ) =
      (1 / 2 : ℝ) * (τ * ∫ x, (a - b x) ^ 2 ∂μ) +
        (1 / 2 : ℝ) * (τ * ∫ x, (max (v x - 1) 0) ^ 2 ∂μ) := by ring
  have h2_eq : (1 - τ * (2 * a + 1)) * ∫ x, (max (v x - 1) 0) ^ 2 ∂μ +
      (2 * τ / r) * ∫ x, (max (v x - 1) 0) ^ 2 ∂μ =
      2 * ((1 - τ * a) * ∫ x, (max (v x - 1) 0) ^ 2 ∂μ +
        τ * ((1 / r) * ∫ x, (max (v x - 1) 0) ^ 2 ∂μ)) -
        ∫ x, (max (v x - 1) 0) ^ 2 ∂μ - τ * ∫ x, (max (v x - 1) 0) ^ 2 ∂μ := by ring
  linarith

private theorem discrete_seq_sum_of_pointwise {N : ℕ} {τ r a d₀ B M : ℝ}
    (hr : 0 < r) (ha : 0 ≤ a) {e : ℕ → ℝ} (he0 : e 0 = d₀)
    (he_nn : ∀ n, 0 ≤ e n) (he_pt : ∀ n ≤ N, e n ≤ M)
    (hstep : ∀ n < N,
      (1 - τ * (2 * a + 1)) * e (n + 1) + (2 * τ / r) * e (n + 1) ≤ e n + τ * B)
    (hτ : 0 ≤ τ) :
    τ * ∑ n ∈ Finset.range N, e (n + 1) ≤
      ((1 / 2 : ℝ) * (d₀ + (N : ℝ) * τ * (B + (2 * a + 1) * M))) * r := by
  have h_sum_step : ∀ n ∈ Finset.range N,
      e (n + 1) - e n + (2 * τ / r) * e (n + 1) ≤ τ * (2 * a + 1) * M + τ * B := by
    intro n hn
    have hn' : n < N := Finset.mem_range.mp hn
    have hs1 := hstep n hn'
    have hM1 : e (n + 1) ≤ M := he_pt (n + 1) hn'
    have hM2 : τ * (2 * a + 1) * e (n + 1) ≤ τ * (2 * a + 1) * M :=
      mul_le_mul_of_nonneg_left hM1 (by positivity)
    linarith
  have hsum := Finset.sum_le_sum h_sum_step
  rw [Finset.sum_add_distrib, Finset.sum_range_sub, he0, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul] at hsum
  have heN : 0 ≤ e N := he_nn N
  have hLHS : 2 * τ / r * ∑ n ∈ Finset.range N, e (n + 1) =
      (2 / r) * (τ * ∑ n ∈ Finset.range N, e (n + 1)) := by ring
  have hRHS : (N : ℝ) * (τ * (2 * a + 1) * M + τ * B) =
      (N : ℝ) * τ * (B + (2 * a + 1) * M) := by ring
  have h2r : (2 / r) * (τ * ∑ n ∈ Finset.range N, e (n + 1)) ≤
      d₀ + (N : ℝ) * τ * (B + (2 * a + 1) * M) := by
    linarith
  calc τ * ∑ n ∈ Finset.range N, e (n + 1)
      = (r / 2) * ((2 / r) * (τ * ∑ n ∈ Finset.range N, e (n + 1))) := by field_simp [hr.ne']
    _ ≤ (r / 2) * (d₀ + (N : ℝ) * τ * (B + (2 * a + 1) * M)) := by gcongr
    _ = ((1 / 2 : ℝ) * (d₀ + (N : ℝ) * τ * (B + (2 * a + 1) * M))) * r := by ring

private theorem discrete_seq_sum_bound {N : ℕ} {τ r a d₀ B : ℝ}
    (hτ : 0 < τ) (hr : 0 < r) (ha : 0 ≤ a) (hθ : 0 < 1 - τ * (2 * a + 1))
    (hd₀ : 0 ≤ d₀) (hB : 0 ≤ B) {e : ℕ → ℝ} (he0 : e 0 = d₀) (he_nn : ∀ n, 0 ≤ e n)
    (hstep : ∀ n < N,
      (1 - τ * (2 * a + 1)) * e (n + 1) + (2 * τ / r) * e (n + 1) ≤ e n + τ * B) :
    let θ := 1 - τ * (2 * a + 1)
    let M := d₀ * θ⁻¹ ^ N + (τ * θ⁻¹ * B) * ∑ k ∈ Finset.range N, θ⁻¹ ^ k
    τ * ∑ n ∈ Finset.range N, e (n + 1) ≤
      ((1 / 2 : ℝ) * (d₀ + (N : ℝ) * τ * (B + (2 * a + 1) * M))) * r := by
  let θ : ℝ := 1 - τ * (2 * a + 1)
  let M : ℝ := d₀ * θ⁻¹ ^ N + (τ * θ⁻¹ * B) * ∑ k ∈ Finset.range N, θ⁻¹ ^ k
  have hθ1 : θ ≤ 1 := by dsimp only [θ]; nlinarith
  have hθ_inv : 1 ≤ θ⁻¹ := one_le_inv₀ hθ |>.mpr hθ1
  have h_rec : ∀ n < N, e (n + 1) ≤ θ⁻¹ * e n + τ * θ⁻¹ * B := by
    intro n hn
    have h1 := hstep n hn
    have hdrop : 0 ≤ (2 * τ / r) * e (n + 1) := mul_nonneg (by positivity) (he_nn (n + 1))
    have h2 : θ * e (n + 1) ≤ e n + τ * B := by dsimp only [θ]; linarith
    calc e (n + 1) = θ⁻¹ * (θ * e (n + 1)) := by
          rw [← mul_assoc, inv_mul_cancel₀ (show θ ≠ 0 from hθ.ne'), one_mul]
      _ ≤ θ⁻¹ * (e n + τ * B) := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hθ.le)
      _ = θ⁻¹ * e n + τ * θ⁻¹ * B := by ring
  have h_exact : ∀ m ≤ N,
      e m ≤ d₀ * θ⁻¹ ^ m + (τ * θ⁻¹ * B) * ∑ i ∈ Finset.range m, θ⁻¹ ^ i := by
    intro m hm
    induction m with
    | zero => simp [he0]
    | succ j ihj =>
      have hj : j < N := hm
      have hsum_shift : θ⁻¹ * ∑ i ∈ Finset.range j, θ⁻¹ ^ i =
          ∑ i ∈ Finset.range j, θ⁻¹ ^ (i + 1) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ (pow_succ' _ _).symm
      calc e (j + 1) ≤ θ⁻¹ * e j + τ * θ⁻¹ * B := h_rec j hj
        _ ≤ θ⁻¹ * (d₀ * θ⁻¹ ^ j + (τ * θ⁻¹ * B) * ∑ i ∈ Finset.range j, θ⁻¹ ^ i) +
              τ * θ⁻¹ * B := by gcongr; exact ihj hj.le
        _ = d₀ * (θ⁻¹ ^ j * θ⁻¹) +
              (τ * θ⁻¹ * B) * (1 + θ⁻¹ * ∑ i ∈ Finset.range j, θ⁻¹ ^ i) := by ring
        _ = d₀ * θ⁻¹ ^ (j + 1) +
              (τ * θ⁻¹ * B) * ∑ i ∈ Finset.range (j + 1), θ⁻¹ ^ i := by
            rw [← pow_succ, hsum_shift, Finset.sum_range_succ', pow_zero]
            ring
  have h_pt : ∀ n ≤ N, e n ≤ M := by
    intro n hn
    have h1 := h_exact n hn
    have hpow : θ⁻¹ ^ n ≤ θ⁻¹ ^ N := pow_le_pow_right₀ hθ_inv hn
    have hsum : ∑ i ∈ Finset.range n, θ⁻¹ ^ i ≤ ∑ i ∈ Finset.range N, θ⁻¹ ^ i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn)
        fun _ _ _ ↦ pow_nonneg (by positivity) _
    exact h1.trans (add_le_add (mul_le_mul_of_nonneg_left hpow hd₀)
      (mul_le_mul_of_nonneg_left hsum (by positivity)))
  exact discrete_seq_sum_of_pointwise hr ha he0 he_nn h_pt hstep hτ.le

/-- Discrete $O(r)$ $L^2$-stability estimate for the semi-implicit scheme
$P_{\varepsilon,r}(u^n)$ when `0 < τ < (2a + 1)⁻¹`, with a constant
independent of `r`. -/
theorem discrete_stability_remark1 {μ : Measure X} [IsFiniteMeasure μ]
    {w : X → X → ℝ} {Mw : ℝ} (hw_symm : ∀ x y, w x y = w y x)
    (hw_nonneg : ∀ x y, 0 ≤ w x y)
    (hw_meas : AEStronglyMeasurable (Function.uncurry w) (μ.prod μ))
    (hw_bdd : ∀ x y, |w x y| ≤ Mw)
    {α ε p a T : ℝ} (hα : 0 < α) (hε : 0 < ε) (hp2 : p ≤ 2) (ha : 0 < a)
    (hT : 0 < T) {N : ℕ} (hN : 0 < N)
    (hτ_lt : timeStepSize T N * (2 * a + 1) < 1)
    {b f : X → ℝ} (hb : MemLp b 2 μ) :
    let τ := timeStepSize T N
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {r : ℝ}, 0 < r →
        ∀ u : ℕ → X → ℝ,
          u 0 = f →
          (∀ n ≤ N, MemLp (u n) 2 μ) →
          (∀ n < N, IsTimeDiscreteYosidaStep μ w α ε p r a τ b (u n) (u (n + 1))) →
          τ * ∑ n ∈ Finset.range N,
            (∫ x, (max (-u (n + 1) x) 0) ^ 2 ∂μ +
              ∫ x, (max (u (n + 1) x - 1) 0) ^ 2 ∂μ) ≤ C * r := by
  let τ : ℝ := timeStepSize T N
  have hτ : 0 < τ := div_pos hT (Nat.cast_pos.mpr hN)
  have hθ : 0 < 1 - τ * (2 * a + 1) := sub_pos.mpr hτ_lt
  let θ : ℝ := 1 - τ * (2 * a + 1)
  let d_neg : ℝ := ∫ x, (max (-f x) 0) ^ 2 ∂μ
  let d_pos : ℝ := ∫ x, (max (f x - 1) 0) ^ 2 ∂μ
  let B_neg : ℝ := ∫ x, b x ^ 2 ∂μ
  let B_pos : ℝ := ∫ x, (a - b x) ^ 2 ∂μ
  let M_neg : ℝ := d_neg * θ⁻¹ ^ N + (τ * θ⁻¹ * B_neg) * ∑ k ∈ Finset.range N, θ⁻¹ ^ k
  let M_pos : ℝ := d_pos * θ⁻¹ ^ N + (τ * θ⁻¹ * B_pos) * ∑ k ∈ Finset.range N, θ⁻¹ ^ k
  let C_neg : ℝ := (1 / 2 : ℝ) * (d_neg + (N : ℝ) * τ * (B_neg + (2 * a + 1) * M_neg))
  let C_pos : ℝ := (1 / 2 : ℝ) * (d_pos + (N : ℝ) * τ * (B_pos + (2 * a + 1) * M_pos))
  have hd_neg : 0 ≤ d_neg := integral_nonneg fun _ ↦ sq_nonneg _
  have hd_pos : 0 ≤ d_pos := integral_nonneg fun _ ↦ sq_nonneg _
  have hB_neg : 0 ≤ B_neg := integral_nonneg fun _ ↦ sq_nonneg _
  have hB_pos : 0 ≤ B_pos := integral_nonneg fun _ ↦ sq_nonneg _
  have hM_neg : 0 ≤ M_neg := by
    dsimp only [M_neg]
    exact add_nonneg (mul_nonneg hd_neg (pow_nonneg (inv_nonneg.mpr hθ.le) _))
      (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (inv_nonneg.mpr hθ.le) _))
  have hM_pos : 0 ≤ M_pos := by
    dsimp only [M_pos]
    exact add_nonneg (mul_nonneg hd_pos (pow_nonneg (inv_nonneg.mpr hθ.le) _))
      (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (inv_nonneg.mpr hθ.le) _))
  have hC_neg : 0 ≤ C_neg := by dsimp only [C_neg]; positivity
  have hC_pos : 0 ≤ C_pos := by dsimp only [C_pos]; positivity
  refine ⟨C_neg + C_pos, add_nonneg hC_neg hC_pos, fun {r} hr u hu0 hu_mem hu_step ↦ ?_⟩
  let e_neg : ℕ → ℝ := fun n ↦ ∫ x, (max (-u n x) 0) ^ 2 ∂μ
  let e_pos : ℕ → ℝ := fun n ↦ ∫ x, (max (u n x - 1) 0) ^ 2 ∂μ
  have he_neg0 : e_neg 0 = d_neg := by dsimp only [e_neg]; rw [hu0]
  have he_pos0 : e_pos 0 = d_pos := by dsimp only [e_pos]; rw [hu0]
  have hb_neg := discrete_seq_sum_bound hτ hr ha.le hθ hd_neg hB_neg he_neg0
    (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (fun n hn ↦ discrete_step_negPart_ineq hw_symm hw_nonneg hw_meas hw_bdd hα.le hε hp2 hτ.le
      (hu_mem n hn.le) (hu_mem (n + 1) hn) hb (hu_step n hn))
  have hb_pos := discrete_seq_sum_bound hτ hr ha.le hθ hd_pos hB_pos he_pos0
    (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (fun n hn ↦ discrete_step_posOnePart_ineq hw_symm hw_nonneg hw_meas hw_bdd hα.le hε hp2 hτ.le
      (hu_mem n hn.le) (hu_mem (n + 1) hn) hb (hu_step n hn))
  rw [Finset.sum_add_distrib, mul_add]
  calc τ * ∑ n ∈ Finset.range N, e_neg (n + 1) + τ * ∑ n ∈ Finset.range N, e_pos (n + 1)
      ≤ C_neg * r + C_pos * r := add_le_add hb_neg hb_pos
    _ = (C_neg + C_pos) * r := by ring

/-- When the time step satisfies `τ * (2 * a + 1) ≤ 1 / 2`, the discrete growth factor is
bounded uniformly in BOTH `r` AND the step count `N` by `(d₀ + 2 T B) exp(2 (2a + 1) T)`. -/
theorem discrete_stability_uniform_of_half {μ : Measure X} [IsFiniteMeasure μ]
    {w : X → X → ℝ} {Mw : ℝ} (hw_symm : ∀ x y, w x y = w y x)
    (hw_nonneg : ∀ x y, 0 ≤ w x y)
    (hw_meas : AEStronglyMeasurable (Function.uncurry w) (μ.prod μ))
    (hw_bdd : ∀ x y, |w x y| ≤ Mw)
    {α ε p a T r : ℝ} (hα : 0 ≤ α) (hε : 0 < ε) (hp2 : p ≤ 2) (ha : 0 ≤ a)
    (hT : 0 < T) (hr : 0 < r) {N : ℕ} (hN : 0 < N)
    (hτ_half : timeStepSize T N * (2 * a + 1) ≤ 1 / 2)
    {b : X → ℝ} (hb : MemLp b 2 μ) (u : ℕ → X → ℝ)
    (hu_mem : ∀ n ≤ N, MemLp (u n) 2 μ)
    (hu_step : ∀ n < N,
      IsTimeDiscreteYosidaStep μ w α ε p r a (timeStepSize T N) b (u n) (u (n + 1))) :
    let τ := timeStepSize T N
    let M_neg := (∫ x, (max (-u 0 x) 0) ^ 2 ∂μ + 2 * T * ∫ x, b x ^ 2 ∂μ) *
      Real.exp (2 * (2 * a + 1) * T)
    let M_pos := (∫ x, (max (u 0 x - 1) 0) ^ 2 ∂μ + 2 * T * ∫ x, (a - b x) ^ 2 ∂μ) *
      Real.exp (2 * (2 * a + 1) * T)
    τ * ∑ n ∈ Finset.range N,
      (∫ x, (max (-u (n + 1) x) 0) ^ 2 ∂μ + ∫ x, (max (u (n + 1) x - 1) 0) ^ 2 ∂μ) ≤
      ((1 / 2 : ℝ) * (∫ x, (max (-u 0 x) 0) ^ 2 ∂μ + ∫ x, (max (u 0 x - 1) 0) ^ 2 ∂μ +
        T * (∫ x, b x ^ 2 ∂μ + ∫ x, (a - b x) ^ 2 ∂μ + (2 * a + 1) * (M_neg + M_pos)))) * r := by
  let τ : ℝ := timeStepSize T N
  have hτ : 0 < τ := div_pos hT (Nat.cast_pos.mpr hN)
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hNT : (N : ℝ) * τ = T := by
    dsimp only [τ, timeStepSize]
    field_simp [hN_ne]
  have hθ_pos : 0 < 1 - τ * (2 * a + 1) := by linarith
  have hinv_le : (1 - τ * (2 * a + 1))⁻¹ ≤ 1 + 2 * (τ * (2 * a + 1)) := by
    rw [inv_le_iff_one_le_mul₀ hθ_pos]
    have hx : τ * (2 * a + 1) ≤ 1 / 2 := hτ_half
    have hnn : 0 ≤ τ * (2 * a + 1) := by positivity
    nlinarith
  have h_gron : ∀ (e : ℕ → ℝ) (B : ℝ),
      0 ≤ B → (∀ n, 0 ≤ e n) →
      (∀ n < N, (1 - τ * (2 * a + 1)) * e (n + 1) + (2 * τ / r) * e (n + 1) ≤ e n + τ * B) →
      ∀ n ≤ N, e n ≤ (e 0 + 2 * T * B) * Real.exp (2 * (2 * a + 1) * T) := by
    intro e B hB he_nn hst n hn
    let e' : ℕ → ℝ := fun k ↦ if k ≤ N then e k else 0
    let c : ℕ → ℝ := fun _ ↦ 2 * τ * (2 * a + 1)
    let g : ℕ → ℝ := fun _ ↦ 2 * τ * B
    have hrec : ∀ k ≥ 0, e' (k + 1) ≤ (1 + c k) * e' k + g k := by
      intro k _
      by_cases hk : k + 1 ≤ N
      · have hlt : k < N := hk
        have h1 := hst k hlt
        have hdrop : 0 ≤ (2 * τ / r) * e (k + 1) := mul_nonneg (by positivity) (he_nn (k + 1))
        have h2 : (1 - τ * (2 * a + 1)) * e (k + 1) ≤ e k + τ * B := by linarith
        have h3 : e (k + 1) ≤ (1 - τ * (2 * a + 1))⁻¹ * (e k + τ * B) := by
          calc e (k + 1) = (1 - τ * (2 * a + 1))⁻¹ * ((1 - τ * (2 * a + 1)) * e (k + 1)) := by
                field_simp [hθ_pos.ne']
            _ ≤ (1 - τ * (2 * a + 1))⁻¹ * (e k + τ * B) :=
                mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hθ_pos.le)
        have hinv2 : (1 - τ * (2 * a + 1))⁻¹ ≤ 2 := by
          rw [inv_le_comm₀ hθ_pos (by positivity)]
          linarith
        have h4 : (1 - τ * (2 * a + 1))⁻¹ * e k ≤ (1 + 2 * (τ * (2 * a + 1))) * e k :=
          mul_le_mul_of_nonneg_right hinv_le (he_nn k)
        have h5 : (1 - τ * (2 * a + 1))⁻¹ * (τ * B) ≤ 2 * (τ * B) :=
          mul_le_mul_of_nonneg_right hinv2 (by positivity)
        simp only [e', c, g, hk, hlt.le, ↓reduceIte]
        linarith
      · simp only [e', c, g, hk, ↓reduceIte]
        exact add_nonneg (mul_nonneg (by positivity) (by split_ifs <;> simp [he_nn k]))
          (by positivity)
    have hdg := discrete_gronwall (n₀ := 0) (by simp [e', he_nn 0]) hrec
      (fun _ _ ↦ by dsimp [c]; positivity)
      (fun _ _ ↦ by dsimp [g]; positivity) (Nat.zero_le n)
    simp only [e', c, g, hn, Nat.zero_le N, ↓reduceIte, Finset.sum_const, Nat.card_Ico,
      tsub_zero, nsmul_eq_mul] at hdg
    have hnT : (n : ℝ) * τ ≤ T := by
      rw [← hNT]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hτ.le
    calc e n ≤ (e 0 + (n : ℝ) * (2 * τ * B)) * Real.exp ((n : ℝ) * (2 * τ * (2 * a + 1))) := hdg
      _ = (e 0 + 2 * ((n : ℝ) * τ) * B) * Real.exp (2 * (2 * a + 1) * ((n : ℝ) * τ)) := by
          ring_nf
      _ ≤ (e 0 + 2 * T * B) * Real.exp (2 * (2 * a + 1) * T) := by
          gcongr
          exact add_nonneg (he_nn 0) (by positivity)
  let e_neg : ℕ → ℝ := fun n ↦ ∫ x, (max (-u n x) 0) ^ 2 ∂μ
  let e_pos : ℕ → ℝ := fun n ↦ ∫ x, (max (u n x - 1) 0) ^ 2 ∂μ
  have he_neg_pt : ∀ n ≤ N,
      e_neg n ≤ (e_neg 0 + 2 * T * ∫ x, b x ^ 2 ∂μ) * Real.exp (2 * (2 * a + 1) * T) :=
    h_gron e_neg (∫ x, b x ^ 2 ∂μ) (integral_nonneg fun _ ↦ sq_nonneg _)
      (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (fun n hn ↦ discrete_step_negPart_ineq hw_symm hw_nonneg hw_meas hw_bdd hα hε hp2 hτ.le
        (hu_mem n hn.le) (hu_mem (n + 1) hn) hb (hu_step n hn))
  have he_pos_pt : ∀ n ≤ N,
      e_pos n ≤ (e_pos 0 + 2 * T * ∫ x, (a - b x) ^ 2 ∂μ) * Real.exp (2 * (2 * a + 1) * T) :=
    h_gron e_pos (∫ x, (a - b x) ^ 2 ∂μ) (integral_nonneg fun _ ↦ sq_nonneg _)
      (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (fun n hn ↦ discrete_step_posOnePart_ineq hw_symm hw_nonneg hw_meas hw_bdd hα hε hp2 hτ.le
        (hu_mem n hn.le) (hu_mem (n + 1) hn) hb (hu_step n hn))
  let M_neg := (e_neg 0 + 2 * T * ∫ x, b x ^ 2 ∂μ) * Real.exp (2 * (2 * a + 1) * T)
  let M_pos := (e_pos 0 + 2 * T * ∫ x, (a - b x) ^ 2 ∂μ) * Real.exp (2 * (2 * a + 1) * T)
  have h1 := discrete_seq_sum_of_pointwise hr ha rfl
    (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) he_neg_pt
    (fun n hn ↦ discrete_step_negPart_ineq hw_symm hw_nonneg hw_meas hw_bdd hα hε hp2 hτ.le
      (hu_mem n hn.le) (hu_mem (n + 1) hn) hb (hu_step n hn)) hτ.le
  have h2 := discrete_seq_sum_of_pointwise hr ha rfl
    (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) he_pos_pt
    (fun n hn ↦ discrete_step_posOnePart_ineq hw_symm hw_nonneg hw_meas hw_bdd hα hε hp2 hτ.le
      (hu_mem n hn.le) (hu_mem (n + 1) hn) hb (hu_step n hn)) hτ.le
  rw [hNT] at h1 h2
  dsimp only
  rw [Finset.sum_add_distrib, mul_add τ]
  calc τ * ∑ n ∈ Finset.range N, e_neg (n + 1) + τ * ∑ n ∈ Finset.range N, e_pos (n + 1)
      ≤ ((1 / 2 : ℝ) * (e_neg 0 + T * (∫ x, b x ^ 2 ∂μ + (2 * a + 1) * M_neg))) * r +
          ((1 / 2 : ℝ) * (e_pos 0 + T * (∫ x, (a - b x) ^ 2 ∂μ + (2 * a + 1) * M_pos))) * r :=
        add_le_add h1 h2
    _ = ((1 / 2 : ℝ) * (e_neg 0 + e_pos 0 +
          T * (∫ x, b x ^ 2 ∂μ + ∫ x, (a - b x) ^ 2 ∂μ + (2 * a + 1) * (M_neg + M_pos)))) * r := by
        ring

end TimeDiscretization

end Papers.arxiv_1805_09408

end
