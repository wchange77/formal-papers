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

public import Papers.arxiv_1805_09408.EvolutionCalculus

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.MetricSpace.ProperSpace
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Multivalued Obstacle Problem, Yosida Approximations, and Continuous Stability (`Theorem 1`)

This module formalizes the multivalued obstacle evolution problem $P_\varepsilon(u)$
(Eq. (6), `arxiv.tex:436–441`), the single-valued Yosida approximating evolution problem
$P_{\varepsilon,r}(u)$ (Eq. (10), `arxiv.tex:525–531`), and **Theorem 1**
(`arxiv.tex:547–603`) from Section 3 of Ramírez, Galiano, and Schiavi
(`arXiv:1805.09408v1`).

## Main declarations

* `Papers.arxiv_1805_09408.IsMultivaluedObstacleSolution`,
  `Papers.arxiv_1805_09408.ae_mem_Icc_of_isMultivaluedObstacleSolution`: $H^1(0, T; L^2(\mu))$
  solution predicate for $P_\varepsilon(u)$ and immediate a.e. compliance with $[0, 1]$.
* `Papers.arxiv_1805_09408.IsYosidaApproxSolution`: weak/a.e. $H^1(0, T; L^2(\mu))$
  solution predicate for $P_{\varepsilon,r}(u)$ (Eq. (10)).
* `Papers.arxiv_1805_09408.negPart_pointwise_le_of_isYosidaApproxSolution`,
  `Papers.arxiv_1805_09408.norm_sq_le_of_isYosidaApproxSolution`: pointwise-in-time $u^-$ and
  $r$-independent total $L^2$-energy bounds.
* `Papers.arxiv_1805_09408.stability_of_integrable`,
  `Papers.arxiv_1805_09408.stability_finiteMeasure_of_le_two`,
  `Papers.arxiv_1805_09408.stability_finiteMeasure_unit_init`,
  `Papers.arxiv_1805_09408.stability_euclidean_domain`: **Theorem 1** with
  explicit $r$-independent constant $C(T)$.

## Source correspondence (`arXiv:1805.09408v1`, `arxiv.tex`)

* Section 3 (`arxiv.tex:436–441`, Eq. (6)): `IsMultivaluedObstacleSolution`,
  `ae_mem_Icc_of_isMultivaluedObstacleSolution`.
* Section 3.1 (`arxiv.tex:525–531`, Eq. (10)): `IsYosidaApproxSolution`.
* Section 3.1, **Theorem 1** (`arxiv.tex:547–603`, Eqs. (11), (13), (14)):
  `negPart_pointwise_le_of_isYosidaApproxSolution`,
  `norm_sq_le_of_isYosidaApproxSolution`, `stability_of_integrable`,
  `stability_finiteMeasure_of_le_two`, `stability_finiteMeasure_unit_init`,
  `stability_euclidean_domain`.

## Formalization notes

* In Section 3.1 (`arxiv.tex:559, 579, 586`), Eqs. (11) and (13) omit the factor $1/2$
  on $\frac{d}{dt}\int_\Omega |u^-|^2$, producing $C_1(t) = t \exp((a + 1/2)t)$. The exact
  energy identity carries $\frac{1}{2}\frac{d}{dt}\int_\Omega |u^-|^2$, yielding the corrected
  Grönwall growth factor $\exp((2a + 1)t)$ (`negPart_pointwise_le_of_isYosidaApproxSolution`).
* In Theorem 1 (`arxiv.tex:548, 600`), the upper-obstacle bound requires controlling the constant
  reaction contribution $a \int_\Omega (u - 1)^+$ on unbounded/infinite-measure domains or when
  $f \not\le 1$; we both prove the general-measure bound via the $r$-independent $L^2$-energy
  estimate (`norm_sq_le_of_isYosidaApproxSolution`, `stability_of_integrable`) and give the
  direct $(a - b)$ finite-measure bound (`stability_finiteMeasure_of_le_two`).
-/

public section

noncomputable section

namespace Papers.arxiv_1805_09408

open MeasureTheory Set Filter
open scoped ENNReal Topology InnerProductSpace

section ContinuousStability

variable {X : Type*} [MeasurableSpace X]

/-- Solution predicate for the multivalued obstacle evolution problem $P_\varepsilon(u)$
in $H^1(0, T; L^2(\mu))$:
$\partial_t u - \alpha K_{\varepsilon,p}(u) + \partial\mathcal{I}_{[0,1]}(u) \ni a u - b$
a.e. in $(0, T) \times X$, with trace $u(0, \cdot) = f$ in $L^2(\mu)$. -/
structure IsMultivaluedObstacleSolution (μ : Measure X) (w : X → X → ℝ) (α ε p a T : ℝ)
    (hT : 0 < T) (b f : X → ℝ)
    (u : TauCeti.EvolutionSpace (ContinuousLinearMap.id ℝ (Lp ℝ 2 μ)) 0 T) : Prop where
  pde_ae : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)), ∀ᵐ x ∂μ,
    (a * TauCeti.EvolutionSpace.value u t x - b x) -
      (((InnerProductSpace.toDual ℝ (Lp ℝ 2 μ)).symm
        (TauCeti.EvolutionSpace.timeDeriv u t)) x -
        α * nonlocalFlux μ w ε p (TauCeti.EvolutionSpace.value u t) x) ∈
      TauCeti.subdifferential (innerₗ ℝ)
        (MonotoneOperator.indicatorEReal (Set.Icc (0 : ℝ) 1))
        (TauCeti.EvolutionSpace.value u t x)
  init_ae :
    (TauCeti.EvolutionSpace.toContinuousMap hT u ⟨0, Set.left_mem_Icc.mpr hT.le⟩ : X → ℝ) =ᵐ[μ] f

/-- Every solution of the multivalued obstacle problem $P_\varepsilon(u)$ lies in `[0, 1]`
a.e. in `(0, T) × X`. -/
theorem ae_mem_Icc_of_isMultivaluedObstacleSolution {μ : Measure X} {w : X → X → ℝ}
    {α ε p a T : ℝ} {hT : 0 < T} {b f : X → ℝ}
    {u : TauCeti.EvolutionSpace (ContinuousLinearMap.id ℝ (Lp ℝ 2 μ)) 0 T}
    (hu : IsMultivaluedObstacleSolution μ w α ε p a T hT b f u) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)), ∀ᵐ x ∂μ,
      TauCeti.EvolutionSpace.value u t x ∈ Set.Icc (0 : ℝ) 1 := by
  filter_upwards [hu.pde_ae] with t ht
  filter_upwards [ht] with x hx
  by_contra hnot
  rw [subdifferential_indicator_unit_notMem hnot] at hx
  exact hx

/-- Solution predicate for the single-valued Yosida approximating problem $P_{\varepsilon,r}(u)$
in $H^1(0, T; L^2(\mu))$:
$\partial_t u - \alpha K_{\varepsilon,p}(u) + \frac{1}{r}(u \chi_0 + (u - 1) \chi_1) = a u - b$
a.e. in $(0, T) \times X$, with trace $u(0, \cdot) = f$ in $L^2(\mu)$. -/
structure IsYosidaApproxSolution (μ : Measure X) (w : X → X → ℝ) (α ε p r a T : ℝ)
    (hT : 0 < T) (b f : X → ℝ)
    (u : TauCeti.EvolutionSpace (ContinuousLinearMap.id ℝ (Lp ℝ 2 μ)) 0 T) : Prop where
  pde_ae : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)), ∀ᵐ x ∂μ,
    ((InnerProductSpace.toDual ℝ (Lp ℝ 2 μ)).symm
      (TauCeti.EvolutionSpace.timeDeriv u t)) x -
      α * nonlocalFlux μ w ε p (TauCeti.EvolutionSpace.value u t) x +
      yosidaPenalty r (TauCeti.EvolutionSpace.value u t x) =
      a * TauCeti.EvolutionSpace.value u t x - b x
  init_ae :
    (TauCeti.EvolutionSpace.toContinuousMap hT u ⟨0, Set.left_mem_Icc.mpr hT.le⟩ : X → ℝ) =ᵐ[μ] f

private theorem ae_le_add_half_sq (b c : ℝ) :
    b * c ≤ (1 / 2 : ℝ) * b ^ 2 + (1 / 2 : ℝ) * c ^ 2 := by
  nlinarith [sq_nonneg (b - c)]

private theorem yosidaPenalty_memLp {μ : Measure X} (r : ℝ) (v : Lp ℝ 2 μ) :
    MemLp (fun x ↦ yosidaPenalty r (v x)) 2 μ := by
  have hmeas : AEStronglyMeasurable (fun x ↦ yosidaPenalty r (v x)) μ := by
    simp_rw [yosidaPenalty_apply]
    exact ((continuous_const.mul ((continuous_neg.max continuous_const).neg.add
      ((continuous_id.sub continuous_const).max continuous_const))).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable v))
  refine (Lp.memLp v).norm.const_mul |1 / r| |>.mono' hmeas (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, yosidaPenalty_apply, abs_mul, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rcases le_or_gt (v x) 0 with h0 | h0
  · rw [max_eq_left (neg_nonneg.mpr h0), max_eq_right (by linarith : v x - 1 ≤ 0), add_zero,
      neg_neg]
  · rcases le_or_gt (v x) 1 with h1 | h1
    · rw [max_eq_right (neg_nonpos.mpr h0.le), max_eq_right (sub_nonpos.mpr h1), neg_zero,
        add_zero, abs_zero]
      exact abs_nonneg _
    · rw [max_eq_right (neg_nonpos.mpr h0.le), max_eq_left (by linarith : 0 ≤ v x - 1), neg_zero,
        zero_add, abs_of_pos (by linarith)]
      exact (by linarith : v x - 1 ≤ v x).trans (le_abs_self _)

private theorem mul_neg_negPart_eq (s : ℝ) : s * (-max (-s) 0) = (max (-s) 0) ^ 2 := by
  rcases le_or_gt s 0 with h | h
  · rw [max_eq_left (neg_nonneg.mpr h)]
    ring
  · rw [max_eq_right (neg_nonpos.mpr h.le)]
    ring

private theorem posOnePart_reaction_bound {a : ℝ} (ha : 0 ≤ a) (s b : ℝ) :
    (a * s - b) * max (s - 1) 0 ≤
      a * s ^ 2 + (1 / 2 : ℝ) * b ^ 2 + (1 / 2 : ℝ) * (max (s - 1) 0) ^ 2 := by
  rcases le_or_gt s 1 with h | h
  · rw [max_eq_right (sub_nonpos.mpr h), mul_zero]
    positivity
  · rw [max_eq_left (sub_nonneg.mpr h.le)]
    have h1 : a * s * (s - 1) ≤ a * s ^ 2 := by
      have : 0 ≤ a * s := mul_nonneg ha (by linarith)
      nlinarith
    have h2 : -(b * (s - 1)) ≤ (1 / 2 : ℝ) * b ^ 2 + (1 / 2 : ℝ) * (s - 1) ^ 2 := by
      nlinarith [sq_nonneg (b + (s - 1))]
    linarith

private theorem reaction_posOnePart_eq (a b s : ℝ) :
    (a * s - b) * max (s - 1) 0 = a * (max (s - 1) 0) ^ 2 + (a - b) * max (s - 1) 0 := by
  rcases le_or_gt s 1 with h | h
  · rw [max_eq_right (sub_nonpos.mpr h)]
    ring
  · rw [max_eq_left (sub_nonneg.mpr h.le)]
    ring

private theorem timeDeriv_apply_eq_of_isYosidaApproxSolution
    {μ : Measure X} {w : X → X → ℝ} {α ε p r a T : ℝ} {hT : 0 < T} {b f : X → ℝ}
    (hb : MemLp b 2 μ)
    {u : TauCeti.EvolutionSpace (ContinuousLinearMap.id ℝ (Lp ℝ 2 μ)) 0 T}
    (hu : IsYosidaApproxSolution μ w α ε p r a T hT b f u)
    (G : Lp ℝ 2 μ → Lp ℝ 2 μ)
    (hG_int : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      Integrable (fun x ↦ nonlocalFlux μ w ε p (TauCeti.EvolutionSpace.value u t) x *
        G (TauCeti.EvolutionSpace.value u t) x) μ) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      TauCeti.EvolutionSpace.timeDeriv u t (G (TauCeti.EvolutionSpace.value u t)) -
        α * ∫ x, nonlocalFlux μ w ε p (TauCeti.EvolutionSpace.value u t) x *
          G (TauCeti.EvolutionSpace.value u t) x ∂μ +
        ∫ x, yosidaPenalty r (TauCeti.EvolutionSpace.value u t x) *
          G (TauCeti.EvolutionSpace.value u t) x ∂μ =
        a * ∫ x, TauCeti.EvolutionSpace.value u t x *
          G (TauCeti.EvolutionSpace.value u t) x ∂μ -
        ∫ x, b x * G (TauCeti.EvolutionSpace.value u t) x ∂μ := by
  filter_upwards [hu.pde_ae, hG_int] with t ht hflux
  let ut := TauCeti.EvolutionSpace.value u t
  let gt := G ut
  let vt := (InnerProductSpace.toDual ℝ (Lp ℝ 2 μ)).symm (TauCeti.EvolutionSpace.timeDeriv u t)
  have h1 : Integrable (fun x ↦ vt x * gt x) μ := (Lp.memLp vt).integrable_mul (Lp.memLp gt)
  have h2 : Integrable (fun x ↦ α * (nonlocalFlux μ w ε p ut x * gt x)) μ := hflux.const_mul α
  have h12 : Integrable (fun x ↦ vt x * gt x - α * (nonlocalFlux μ w ε p ut x * gt x)) μ :=
    h1.sub h2
  have h3 : Integrable (fun x ↦ yosidaPenalty r (ut x) * gt x) μ :=
    (yosidaPenalty_memLp r ut).integrable_mul (Lp.memLp gt)
  have h4 : Integrable (fun x ↦ a * (ut x * gt x)) μ :=
    ((Lp.memLp ut).integrable_mul (Lp.memLp gt)).const_mul a
  have h5 : Integrable (fun x ↦ b x * gt x) μ := hb.integrable_mul (Lp.memLp gt)
  have hpt : (fun x ↦ vt x * gt x - α * (nonlocalFlux μ w ε p ut x * gt x) +
      yosidaPenalty r (ut x) * gt x) =ᵐ[μ] fun x ↦ a * (ut x * gt x) - b x * gt x := by
    filter_upwards [ht] with x hx
    have hmul := congrArg (· * gt x) hx
    linear_combination hmul
  have hint := integral_congr_ae hpt
  rw [integral_add h12 h3, integral_sub h1 h2, integral_sub h4 h5,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hint
  have hpair : ∫ x, vt x * gt x ∂μ = TauCeti.EvolutionSpace.timeDeriv u t gt := by
    rw [← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := Lp ℝ 2 μ), L2.inner_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    change vt x * gt x = ⟪vt x, gt x⟫_ℝ
    rw [Real.inner_apply, mul_comm]
  simpa only [hpair] using hint

private theorem init_negPart_sq_eq {μ : Measure X} {T : ℝ} (hT : 0 < T) {f : X → ℝ}
    {u : TauCeti.EvolutionSpace (ContinuousLinearMap.id ℝ (Lp ℝ 2 μ)) 0 T}
    (hinit : (TauCeti.EvolutionSpace.toContinuousMap hT u
      ⟨0, Set.left_mem_Icc.mpr hT.le⟩ : X → ℝ) =ᵐ[μ] f) :
    ‖negPartLp (TauCeti.EvolutionSpace.toContinuousMap hT u
      ⟨0, Set.left_mem_Icc.mpr hT.le⟩)‖ ^ 2 = ∫ x, (max (-f x) 0) ^ 2 ∂μ := by
  rw [norm_negPartLp_sq_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [hinit] with x hx
  rw [hx]

private theorem init_posOnePart_sq_eq {μ : Measure X} {T : ℝ} (hT : 0 < T) {f : X → ℝ}
    {u : TauCeti.EvolutionSpace (ContinuousLinearMap.id ℝ (Lp ℝ 2 μ)) 0 T}
    (hinit : (TauCeti.EvolutionSpace.toContinuousMap hT u
      ⟨0, Set.left_mem_Icc.mpr hT.le⟩ : X → ℝ) =ᵐ[μ] f) :
    ‖posOnePartLp (TauCeti.EvolutionSpace.toContinuousMap hT u
      ⟨0, Set.left_mem_Icc.mpr hT.le⟩)‖ ^ 2 = ∫ x, (max (f x - 1) 0) ^ 2 ∂μ := by
  rw [norm_posOnePartLp_sq_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [hinit] with x hx
  rw [hx]

private theorem init_norm_sq_eq {μ : Measure X} {T : ℝ} (hT : 0 < T) {f : X → ℝ}
    {u : TauCeti.EvolutionSpace (ContinuousLinearMap.id ℝ (Lp ℝ 2 μ)) 0 T}
    (hinit : (TauCeti.EvolutionSpace.toContinuousMap hT u
      ⟨0, Set.left_mem_Icc.mpr hT.le⟩ : X → ℝ) =ᵐ[μ] f) :
    ‖TauCeti.EvolutionSpace.toContinuousMap hT u ⟨0, Set.left_mem_Icc.mpr hT.le⟩‖ ^ 2 =
      ∫ x, f x ^ 2 ∂μ := by
  rw [← Lp.integral_norm_sq_eq_norm_sq]
  refine integral_congr_ae ?_
  filter_upwards [hinit] with x hx
  rw [hx, Real.norm_eq_abs, sq_abs]

private theorem negPart_energy_bounds {μ : Measure X} {w : X → X → ℝ} {α ε p r a T : ℝ}
    (hα : 0 ≤ α) (hr : 0 < r) (hT : 0 < T) {b f : X → ℝ} (hb : MemLp b 2 μ)
    {u : TauCeti.EvolutionSpace (ContinuousLinearMap.id ℝ (Lp ℝ 2 μ)) 0 T}
    (hu : IsYosidaApproxSolution μ w α ε p r a T hT b f u)
    (hflux : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      Integrable (fun x ↦ nonlocalFlux μ w ε p (TauCeti.EvolutionSpace.value u t) x *
        max (-TauCeti.EvolutionSpace.value u t x) 0) μ ∧
      0 ≤ ∫ x, nonlocalFlux μ w ε p (TauCeti.EvolutionSpace.value u t) x *
        max (-TauCeti.EvolutionSpace.value u t x) 0 ∂μ) :
    (∀ t : Set.Icc 0 T,
      ‖negPartLp (TauCeti.EvolutionSpace.toContinuousMap hT u t)‖ ^ 2 ≤
        (∫ x, (max (-f x) 0) ^ 2 ∂μ + (t : ℝ) * ∫ x, b x ^ 2 ∂μ) *
          Real.exp (max (2 * a + 1) 0 * t)) ∧
      ∫ t in (0 : ℝ)..T, ∫ x, (max (-TauCeti.EvolutionSpace.value u t x) 0) ^ 2 ∂μ ≤
        ((1 / 2 : ℝ) * (∫ x, (max (-f x) 0) ^ 2 ∂μ + T * ∫ x, b x ^ 2 ∂μ) *
          (1 + max (2 * a + 1) 0 * T * Real.exp (max (2 * a + 1) 0 * T))) * r := by
  let K : ℝ := max (2 * a + 1) 0
  have hK : 0 ≤ K := le_max_right _ _
  have hb_sq : 0 ≤ ∫ x, b x ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hG_int : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      Integrable (fun x ↦ nonlocalFlux μ w ε p (TauCeti.EvolutionSpace.value u t) x *
        (-negPartLp (TauCeti.EvolutionSpace.value u t)) x) μ := by
    filter_upwards [hflux] with t ht
    refine (ht.1.neg).congr ?_
    filter_upwards [Lp.coeFn_neg (negPartLp (TauCeti.EvolutionSpace.value u t)),
      negPartLp_ae_eq (TauCeti.EvolutionSpace.value u t)] with x hneg hnp
    change -(nonlocalFlux μ w ε p (TauCeti.EvolutionSpace.value u t) x *
        max (-TauCeti.EvolutionSpace.value u t x) 0) =
      nonlocalFlux μ w ε p (TauCeti.EvolutionSpace.value u t) x *
        (-negPartLp (TauCeti.EvolutionSpace.value u t)) x
    rw [hneg, Pi.neg_apply, hnp]
    ring
  have hpde := timeDeriv_apply_eq_of_isYosidaApproxSolution hb hu (fun v ↦ -negPartLp v) hG_int
  have hpt_deriv : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      2 * TauCeti.EvolutionSpace.timeDeriv u t (-negPartLp (TauCeti.EvolutionSpace.value u t)) +
        (2 / r) * ‖-negPartLp (TauCeti.EvolutionSpace.value u t)‖ ^ 2 ≤
        K * ‖-negPartLp (TauCeti.EvolutionSpace.value u t)‖ ^ 2 + ∫ x, b x ^ 2 ∂μ := by
    filter_upwards [hpde, hflux] with t hpeq hfl
    let ut := TauCeti.EvolutionSpace.value u t
    let nt := negPartLp ut
    have hfl_eq : ∫ x, nonlocalFlux μ w ε p ut x * (-nt) x ∂μ =
        -(∫ x, nonlocalFlux μ w ε p ut x * max (-ut x) 0 ∂μ) := by
      rw [← integral_neg]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_neg nt, negPartLp_ae_eq ut] with x hneg hnp
      change nonlocalFlux μ w ε p ut x * (-nt) x = -(nonlocalFlux μ w ε p ut x * max (-ut x) 0)
      rw [hneg, Pi.neg_apply, hnp]
      ring
    have hyos_eq : ∫ x, yosidaPenalty r (ut x) * (-nt) x ∂μ = (1 / r) * ‖nt‖ ^ 2 := by
      rw [norm_negPartLp_sq_eq_integral, ← MeasureTheory.integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_neg nt, negPartLp_ae_eq ut] with x hneg hnp
      rw [hneg, Pi.neg_apply, hnp, yosidaPenalty_mul_neg_negPart]
    have ha_eq : ∫ x, ut x * (-nt) x ∂μ = ‖nt‖ ^ 2 := by
      rw [norm_negPartLp_sq_eq_integral]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_neg nt, negPartLp_ae_eq ut] with x hneg hnp
      rw [hneg, Pi.neg_apply, hnp, mul_neg_negPart_eq]
    have hb_le : -(∫ x, b x * (-nt) x ∂μ) ≤
        (1 / 2 : ℝ) * ∫ x, b x ^ 2 ∂μ + (1 / 2 : ℝ) * ‖nt‖ ^ 2 := by
      have hnt_int : Integrable (fun x ↦ (1 / 2 : ℝ) * (max (-ut x) 0) ^ 2) μ :=
        (((Lp.memLp nt).integrable_sq).congr (by
          filter_upwards [negPartLp_ae_eq ut] with x hx
          dsimp only [nt]; rw [hx])).const_mul _
      rw [norm_negPartLp_sq_eq_integral, ← integral_neg, ← MeasureTheory.integral_const_mul,
        ← MeasureTheory.integral_const_mul, ← integral_add (hb.integrable_sq.const_mul _) hnt_int]
      refine integral_mono_ae (hb.integrable_mul (Lp.memLp (-nt))).neg
        ((hb.integrable_sq.const_mul _).add hnt_int) ?_
      filter_upwards [Lp.coeFn_neg nt, negPartLp_ae_eq ut] with x hneg hnp
      change -(b x * (-nt) x) ≤ (1 / 2 : ℝ) * b x ^ 2 + (1 / 2 : ℝ) * (max (-ut x) 0) ^ 2
      rw [hneg, Pi.neg_apply, hnp]
      have heq1 : -(b x * (-max (-ut x) 0)) = b x * max (-ut x) 0 := by ring
      rw [heq1]
      exact ae_le_add_half_sq (b x) (max (-ut x) 0)
    dsimp only [ut, nt] at hfl_eq hyos_eq ha_eq hb_le
    rw [hfl_eq, mul_neg, hyos_eq, ha_eq] at hpeq
    have hK_le : 2 * a + 1 ≤ K := le_max_left _ _
    have hKn : (2 * a + 1) * ‖negPartLp (TauCeti.EvolutionSpace.value u t)‖ ^ 2 ≤
        K * ‖negPartLp (TauCeti.EvolutionSpace.value u t)‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hK_le (sq_nonneg _)
    have hdiff_nn : 0 ≤ α * ∫ x, nonlocalFlux μ w ε p (TauCeti.EvolutionSpace.value u t) x *
        max (-TauCeti.EvolutionSpace.value u t x) 0 ∂μ :=
      mul_nonneg hα hfl.2
    rw [norm_neg]
    linear_combination 2 * hpeq + 2 * hb_le + hKn + 2 * (neg_nonpos.mpr hdiff_nn)
  have hinit : ‖-negPartLp (TauCeti.EvolutionSpace.toContinuousMap hT u
      ⟨0, Set.left_mem_Icc.mpr hT.le⟩)‖ ^ 2 = ∫ x, (max (-f x) 0) ^ 2 ∂μ := by
    rw [norm_neg]
    exact init_negPart_sq_eq hT hu.init_ae
  have hgron := evolutionSpace_gronwall_energy (G := fun v ↦ -negPartLp v)
    hT hK (by positivity : 0 ≤ 2 / r) hb_sq u
    continuous_negPartLp.neg (fun v ↦ by rw [halfNormSqNegPart_def, norm_neg])
    hasFDerivAt_halfNormSqNegPart contDiff_halfNormSqNegPart
    (rhs := fun _ ↦ ∫ x, b x ^ 2 ∂μ) intervalIntegrable_const
    (fun t _ ↦ by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm])
    hinit hpt_deriv
  refine ⟨fun t ↦ ?_, ?_⟩
  · simpa only [norm_neg, mul_comm (t : ℝ) (∫ x, b x ^ 2 ∂μ)] using hgron.1 t
  · have hsp : ∫ t in (0 : ℝ)..T, ∫ x, (max (-TauCeti.EvolutionSpace.value u t x) 0) ^ 2 ∂μ =
        ∫ t in (0 : ℝ)..T, ‖-negPartLp (TauCeti.EvolutionSpace.value u t)‖ ^ 2 := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [norm_neg, norm_negPartLp_sq_eq_integral]
    rw [hsp]
    have hgr2 := hgron.2
    calc ∫ t in (0 : ℝ)..T, ‖-negPartLp (TauCeti.EvolutionSpace.value u t)‖ ^ 2
        = (r / 2) * ((2 / r) * ∫ t in (0 : ℝ)..T,
            ‖-negPartLp (TauCeti.EvolutionSpace.value u t)‖ ^ 2) := by field_simp [hr.ne']
      _ ≤ (r / 2) * ((∫ x, (max (-f x) 0) ^ 2 ∂μ + (∫ x, b x ^ 2 ∂μ) * T) *
            (1 + K * T * Real.exp (K * T))) :=
          mul_le_mul_of_nonneg_left hgr2 (by positivity)
      _ = ((1 / 2 : ℝ) * (∫ x, (max (-f x) 0) ^ 2 ∂μ + T * ∫ x, b x ^ 2 ∂μ) *
            (1 + K * T * Real.exp (K * T))) * r := by ring

/-- Pointwise-in-time Grönwall stability estimate for `u⁻` with growth factor
`exp ((2 * a + 1) * t)`: for `0 ≤ α`, `0 < r`, `0 ≤ a`, `0 < T` (under product
integrability), `‖(u t)⁻‖_{L^2}² ≤ (‖f⁻‖_{L^2}² + t ‖b‖_{L^2}²) exp((2a + 1)t)`. -/
theorem negPart_pointwise_le_of_isYosidaApproxSolution {μ : Measure X} {w : X → X → ℝ}
    {α ε p r a T : ℝ} (hα : 0 ≤ α) (hr : 0 < r) (ha : 0 ≤ a) (hT : 0 < T) {b f : X → ℝ}
    (hb : MemLp b 2 μ)
    {u : TauCeti.EvolutionSpace (ContinuousLinearMap.id ℝ (Lp ℝ 2 μ)) 0 T}
    (hu : IsYosidaApproxSolution μ w α ε p r a T hT b f u)
    (hflux : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      Integrable (fun x ↦ nonlocalFlux μ w ε p (TauCeti.EvolutionSpace.value u t) x *
        max (-TauCeti.EvolutionSpace.value u t x) 0) μ ∧
      0 ≤ ∫ x, nonlocalFlux μ w ε p (TauCeti.EvolutionSpace.value u t) x *
        max (-TauCeti.EvolutionSpace.value u t x) 0 ∂μ)
    (t : Set.Icc 0 T) :
    ‖negPartLp (TauCeti.EvolutionSpace.toContinuousMap hT u t)‖ ^ 2 ≤
      (∫ x, (max (-f x) 0) ^ 2 ∂μ + (t : ℝ) * ∫ x, b x ^ 2 ∂μ) *
        Real.exp ((2 * a + 1) * t) := by
  have hmax : max (2 * a + 1) 0 = 2 * a + 1 := max_eq_left (by linarith)
  simpa [hmax] using (negPart_energy_bounds hα hr hT hb hu hflux).1 t

/-- Uniform $L^2(\mu)$-energy a priori bound independent of `r` and valid on general measure
spaces without `[IsFiniteMeasure μ]`, obtained by testing $P_{\varepsilon,r}(u)$ with `u`. -/
theorem norm_sq_le_of_isYosidaApproxSolution {μ : Measure X} {w : X → X → ℝ}
    {α ε p r a T : ℝ} (hα : 0 ≤ α) (hr : 0 ≤ r) (ha : 0 ≤ a) (hT : 0 < T) {b f : X → ℝ}
    (hb : MemLp b 2 μ)
    {u : TauCeti.EvolutionSpace (ContinuousLinearMap.id ℝ (Lp ℝ 2 μ)) 0 T}
    (hu : IsYosidaApproxSolution μ w α ε p r a T hT b f u)
    (hflux : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      Integrable (fun x ↦ nonlocalFlux μ w ε p (TauCeti.EvolutionSpace.value u t) x *
        TauCeti.EvolutionSpace.value u t x) μ ∧
      ∫ x, nonlocalFlux μ w ε p (TauCeti.EvolutionSpace.value u t) x *
        TauCeti.EvolutionSpace.value u t x ∂μ ≤ 0)
    (t : Set.Icc 0 T) :
    ‖TauCeti.EvolutionSpace.toContinuousMap hT u t‖ ^ 2 ≤
      (∫ x, f x ^ 2 ∂μ + (t : ℝ) * ∫ x, b x ^ 2 ∂μ) * Real.exp ((2 * a + 1) * t) := by
  let K : ℝ := 2 * a + 1
  have hK : 0 ≤ K := by dsimp only [K]; linarith
  have hb_sq : 0 ≤ ∫ x, b x ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hG_int : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      Integrable (fun x ↦ nonlocalFlux μ w ε p (TauCeti.EvolutionSpace.value u t) x *
        (id (TauCeti.EvolutionSpace.value u t)) x) μ :=
    hflux.mono fun _ ht ↦ ht.1
  have hpde := timeDeriv_apply_eq_of_isYosidaApproxSolution hb hu id hG_int
  have hpt_deriv : ∀ᵐ τ ∂(volume.restrict (Set.Ioo 0 T)),
      2 * TauCeti.EvolutionSpace.timeDeriv u τ (id (TauCeti.EvolutionSpace.value u τ)) +
        (0 : ℝ) * ‖id (TauCeti.EvolutionSpace.value u τ)‖ ^ 2 ≤
        K * ‖id (TauCeti.EvolutionSpace.value u τ)‖ ^ 2 + ∫ x, b x ^ 2 ∂μ := by
    filter_upwards [hpde, hflux] with τ hpeq hfl
    let ut := TauCeti.EvolutionSpace.value u τ
    have ha_eq : ∫ x, ut x * ut x ∂μ = ‖ut‖ ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [Real.norm_eq_abs, sq_abs]
      ring
    have hyos_nn : 0 ≤ ∫ x, yosidaPenalty r (ut x) * ut x ∂μ :=
      integral_nonneg fun x ↦ yosidaPenalty_mul_self_nonneg hr (ut x)
    have hb_le : -(∫ x, b x * ut x ∂μ) ≤
        (1 / 2 : ℝ) * ∫ x, b x ^ 2 ∂μ + (1 / 2 : ℝ) * ‖ut‖ ^ 2 := by
      have hut_int : Integrable (fun x ↦ (1 / 2 : ℝ) * ‖ut x‖ ^ 2) μ :=
        (((Lp.memLp ut).integrable_sq).congr (Filter.Eventually.of_forall fun x ↦ by
          dsimp only; rw [Real.norm_eq_abs, sq_abs])).const_mul _
      rw [← Lp.integral_norm_sq_eq_norm_sq, ← integral_neg, ← MeasureTheory.integral_const_mul,
        ← MeasureTheory.integral_const_mul, ← integral_add (hb.integrable_sq.const_mul _) hut_int]
      refine integral_mono (hb.integrable_mul (Lp.memLp ut)).neg
        ((hb.integrable_sq.const_mul _).add hut_int) fun x ↦ ?_
      change -(b x * ut x) ≤ (1 / 2 : ℝ) * b x ^ 2 + (1 / 2 : ℝ) * ‖ut x‖ ^ 2
      have heq1 : -(b x * ut x) = (-b x) * ut x := by ring
      rw [heq1]
      calc (-b x) * ut x ≤ (1 / 2 : ℝ) * (-b x) ^ 2 + (1 / 2 : ℝ) * ut x ^ 2 :=
            ae_le_add_half_sq (-b x) (ut x)
        _ = (1 / 2 : ℝ) * b x ^ 2 + (1 / 2 : ℝ) * ‖ut x‖ ^ 2 := by
            rw [Real.norm_eq_abs, sq_abs]; ring
    dsimp only [id_eq, ut] at hpeq ha_eq hyos_nn hb_le ⊢
    rw [ha_eq] at hpeq
    have hfl_nonpos : α * ∫ x, nonlocalFlux μ w ε p (TauCeti.EvolutionSpace.value u τ) x *
        TauCeti.EvolutionSpace.value u τ x ∂μ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hα hfl.2
    dsimp only [K]
    linear_combination 2 * hpeq + 2 * hb_le + 2 * hfl_nonpos + 2 * (neg_nonpos.mpr hyos_nn)
  have hgron := evolutionSpace_gronwall_energy (G := id) hT hK le_rfl hb_sq u continuous_id
    halfNormSq_def hasFDerivAt_halfNormSq contDiff_halfNormSq
    (rhs := fun _ ↦ ∫ x, b x ^ 2 ∂μ) intervalIntegrable_const
    (fun s _ ↦ by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm])
    (init_norm_sq_eq hT hu.init_ae) hpt_deriv
  simpa only [id_eq, mul_comm (t : ℝ) (∫ x, b x ^ 2 ∂μ)] using hgron.1 t

private theorem integral_norm_sq_projIcc_le {H : Type*} [SeminormedAddCommGroup H]
    {T Mu t : ℝ} (hT : 0 < T) (ht : t ∈ Set.Icc 0 T)
    (w : C(Set.Icc 0 T, H)) (hw : ∀ s, ‖w s‖ ^ 2 ≤ Mu) :
    ∫ s in (0 : ℝ)..t, ‖w (Set.projIcc 0 T hT.le s)‖ ^ 2 ≤ Mu * t := by
  have hconst : Mu * t = ∫ _ in (0 : ℝ)..t, Mu := by
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]
  rw [hconst]
  refine intervalIntegral.integral_mono_on ht.1
    (((continuous_norm.comp (w.continuous.comp continuous_projIcc)).pow 2).intervalIntegrable 0 t)
    intervalIntegrable_const fun s hs ↦ ?_
  have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
  rw [Set.projIcc_of_mem hT.le hsT]
  exact hw ⟨s, hsT⟩

private theorem posOnePart_integral_le_of_integrable {μ : Measure X} {w : X → X → ℝ}
    {α ε p r a T : ℝ} (hα : 0 ≤ α) (hr : 0 < r) (ha : 0 ≤ a) (hT : 0 < T)
    {b f : X → ℝ} (hb : MemLp b 2 μ)
    {u : TauCeti.EvolutionSpace (ContinuousLinearMap.id ℝ (Lp ℝ 2 μ)) 0 T}
    (hu : IsYosidaApproxSolution μ w α ε p r a T hT b f u)
    (hflux_pos : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      Integrable (fun x ↦ nonlocalFlux μ w ε p (TauCeti.EvolutionSpace.value u t) x *
        max (TauCeti.EvolutionSpace.value u t x - 1) 0) μ ∧
      ∫ x, nonlocalFlux μ w ε p (TauCeti.EvolutionSpace.value u t) x *
        max (TauCeti.EvolutionSpace.value u t x - 1) 0 ∂μ ≤ 0)
    (hflux_self : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      Integrable (fun x ↦ nonlocalFlux μ w ε p (TauCeti.EvolutionSpace.value u t) x *
        TauCeti.EvolutionSpace.value u t x) μ ∧
      ∫ x, nonlocalFlux μ w ε p (TauCeti.EvolutionSpace.value u t) x *
        TauCeti.EvolutionSpace.value u t x ∂μ ≤ 0) :
    let Mu : ℝ := (∫ x, f x ^ 2 ∂μ + T * ∫ x, b x ^ 2 ∂μ) * Real.exp ((2 * a + 1) * T)
    ∫ t in (0 : ℝ)..T, ∫ x, (max (TauCeti.EvolutionSpace.value u t x - 1) 0) ^ 2 ∂μ ≤
      ((1 / 2 : ℝ) * (∫ x, (max (f x - 1) 0) ^ 2 ∂μ +
        T * (2 * a * Mu + ∫ x, b x ^ 2 ∂μ)) * (1 + T * Real.exp T)) * r := by
  let Mu : ℝ := (∫ x, f x ^ 2 ∂μ + T * ∫ x, b x ^ 2 ∂μ) * Real.exp ((2 * a + 1) * T)
  have hMu_nn : 0 ≤ Mu := by
    have hf_nn : 0 ≤ ∫ x, f x ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have hb_nn : 0 ≤ ∫ x, b x ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    exact mul_nonneg (add_nonneg hf_nn (mul_nonneg hT.le hb_nn)) (Real.exp_pos _).le
  have hnorm_bound : ∀ t : Set.Icc 0 T,
      ‖TauCeti.EvolutionSpace.toContinuousMap hT u t‖ ^ 2 ≤ Mu := fun t ↦ by
    have hpt := norm_sq_le_of_isYosidaApproxSolution hα hr.le ha hT hb hu hflux_self t
    have h1 : (t : ℝ) ≤ T := t.property.2
    have h2 : (2 * a + 1) * (t : ℝ) ≤ (2 * a + 1) * T :=
      mul_le_mul_of_nonneg_left h1 (by linarith)
    have hf_nn : 0 ≤ ∫ x, f x ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have hb_nn : 0 ≤ ∫ x, b x ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have hsum_le : ∫ x, f x ^ 2 ∂μ + (t : ℝ) * ∫ x, b x ^ 2 ∂μ ≤
        ∫ x, f x ^ 2 ∂μ + T * ∫ x, b x ^ 2 ∂μ :=
      add_le_add_right (mul_le_mul_of_nonneg_right h1 hb_nn) _
    exact hpt.trans (mul_le_mul hsum_le (Real.exp_le_exp.mpr h2) (Real.exp_pos _).le
      (add_nonneg hf_nn (mul_nonneg hT.le hb_nn)))
  let c₂ : ℝ := 2 * a * Mu + ∫ x, b x ^ 2 ∂μ
  have hc₂ : 0 ≤ c₂ :=
    add_nonneg (mul_nonneg (by positivity) hMu_nn) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hG_int : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      Integrable (fun x ↦ nonlocalFlux μ w ε p (TauCeti.EvolutionSpace.value u t) x *
        (posOnePartLp (TauCeti.EvolutionSpace.value u t)) x) μ := by
    filter_upwards [hflux_pos] with t ht
    refine ht.1.congr ?_
    filter_upwards [posOnePartLp_ae_eq (TauCeti.EvolutionSpace.value u t)] with x hnp
    rw [hnp]
  have hpde := timeDeriv_apply_eq_of_isYosidaApproxSolution hb hu posOnePartLp hG_int
  have hpt_deriv : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      2 * TauCeti.EvolutionSpace.timeDeriv u t (posOnePartLp (TauCeti.EvolutionSpace.value u t)) +
        (2 / r) * ‖posOnePartLp (TauCeti.EvolutionSpace.value u t)‖ ^ 2 ≤
        1 * ‖posOnePartLp (TauCeti.EvolutionSpace.value u t)‖ ^ 2 +
          (2 * a * ‖TauCeti.EvolutionSpace.value u t‖ ^ 2 + ∫ x, b x ^ 2 ∂μ) := by
    filter_upwards [hpde, hflux_pos] with t hpeq hfl
    let ut := TauCeti.EvolutionSpace.value u t
    let pt := posOnePartLp ut
    have hfl_eq : ∫ x, nonlocalFlux μ w ε p ut x * pt x ∂μ =
        ∫ x, nonlocalFlux μ w ε p ut x * max (ut x - 1) 0 ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [posOnePartLp_ae_eq ut] with x hx
      rw [hx]
    have hyos_eq : ∫ x, yosidaPenalty r (ut x) * pt x ∂μ = (1 / r) * ‖pt‖ ^ 2 := by
      rw [norm_posOnePartLp_sq_eq_integral, ← MeasureTheory.integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [posOnePartLp_ae_eq ut] with x hx
      rw [hx, yosidaPenalty_mul_sub_one_posPart]
    have hrhs_le : a * ∫ x, ut x * pt x ∂μ - ∫ x, b x * pt x ∂μ ≤
        a * ‖ut‖ ^ 2 + (1 / 2 : ℝ) * ∫ x, b x ^ 2 ∂μ + (1 / 2 : ℝ) * ‖pt‖ ^ 2 := by
      have hut_int : Integrable (fun x ↦ a * ‖ut x‖ ^ 2) μ :=
        (((Lp.memLp ut).integrable_sq).congr (Filter.Eventually.of_forall fun x ↦ by
          dsimp only; rw [Real.norm_eq_abs, sq_abs])).const_mul a
      have hb_int : Integrable (fun x ↦ (1 / 2 : ℝ) * b x ^ 2) μ := hb.integrable_sq.const_mul _
      have hpt_int : Integrable (fun x ↦ (1 / 2 : ℝ) * (max (ut x - 1) 0) ^ 2) μ :=
        (((Lp.memLp pt).integrable_sq).congr (by
          filter_upwards [posOnePartLp_ae_eq ut] with x hx
          dsimp only [pt]; rw [hx])).const_mul _
      have hi_up : Integrable (fun x ↦ a * (ut x * pt x)) μ :=
        (((Lp.memLp ut).integrable_mul (Lp.memLp pt)).const_mul a)
      have hi_bp : Integrable (fun x ↦ b x * pt x) μ := hb.integrable_mul (Lp.memLp pt)
      have hi_comb : Integrable (fun x ↦ a * (ut x * pt x) - b x * pt x) μ := hi_up.sub hi_bp
      have hi_12 : Integrable (fun x ↦ a * ‖ut x‖ ^ 2 + (1 / 2 : ℝ) * b x ^ 2) μ :=
        hut_int.add hb_int
      rw [← MeasureTheory.integral_const_mul, ← integral_sub hi_up hi_bp]
      rw [← Lp.integral_norm_sq_eq_norm_sq, norm_posOnePartLp_sq_eq_integral,
        ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul,
        ← MeasureTheory.integral_const_mul, ← integral_add hut_int hb_int,
        ← integral_add hi_12 hpt_int]
      refine integral_mono_ae hi_comb (hi_12.add hpt_int) ?_
      filter_upwards [posOnePartLp_ae_eq ut] with x hnp
      rw [hnp, Real.norm_eq_abs, sq_abs]
      have heq1 : a * (ut x * max (ut x - 1) 0) - b x * max (ut x - 1) 0 =
          (a * ut x - b x) * max (ut x - 1) 0 := by ring
      rw [heq1]
      exact posOnePart_reaction_bound ha (ut x) (b x)
    dsimp only [pt, ut] at hfl_eq hyos_eq hrhs_le
    rw [hfl_eq, hyos_eq] at hpeq
    have hfl_nonpos : α * ∫ x, nonlocalFlux μ w ε p (TauCeti.EvolutionSpace.value u t) x *
        max (TauCeti.EvolutionSpace.value u t x - 1) 0 ∂μ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hα hfl.2
    linear_combination 2 * hpeq + 2 * hrhs_le + 2 * hfl_nonpos
  have hval_u_T := intervalIntegral_comp_value_eq_toContinuousMap hT u
    (f := fun z ↦ ‖z‖ ^ 2) (continuous_norm.pow 2) (Set.right_mem_Icc.mpr hT.le)
  have hrhs_int : IntervalIntegrable
      (fun s ↦ 2 * a * ‖TauCeti.EvolutionSpace.value u s‖ ^ 2 + ∫ x, b x ^ 2 ∂μ) volume 0 T :=
    (hval_u_T.1.const_mul (2 * a)).add intervalIntegrable_const
  have hrhs_le : ∀ t ∈ Set.Icc 0 T,
      ∫ s in (0 : ℝ)..t, (2 * a * ‖TauCeti.EvolutionSpace.value u s‖ ^ 2 + ∫ x, b x ^ 2 ∂μ) ≤
        c₂ * t := by
    intro t ht
    have hval_u := intervalIntegral_comp_value_eq_toContinuousMap hT u
      (f := fun z ↦ ‖z‖ ^ 2) (continuous_norm.pow 2) ht
    have hu_le_Mu : ∫ s in (0 : ℝ)..t, ‖TauCeti.EvolutionSpace.value u s‖ ^ 2 ≤ Mu * t := by
      rw [hval_u.2]
      exact integral_norm_sq_projIcc_le hT ht (TauCeti.EvolutionSpace.toContinuousMap hT u)
        hnorm_bound
    rw [intervalIntegral.integral_add (hval_u.1.const_mul (2 * a)) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    have h2a_le : 2 * a * ∫ s in (0 : ℝ)..t, ‖TauCeti.EvolutionSpace.value u s‖ ^ 2 ≤
        2 * a * (Mu * t) := mul_le_mul_of_nonneg_left hu_le_Mu (by linarith)
    dsimp only [c₂]
    linarith
  have hgron := evolutionSpace_gronwall_energy (G := posOnePartLp) hT zero_le_one
    (by positivity : 0 ≤ 2 / r) hc₂ u
    continuous_posOnePartLp halfNormSqPosOnePart_def
    hasFDerivAt_halfNormSqPosOnePart contDiff_halfNormSqPosOnePart
    hrhs_int hrhs_le (init_posOnePart_sq_eq hT hu.init_ae) hpt_deriv
  have hsp : ∫ t in (0 : ℝ)..T, ∫ x, (max (TauCeti.EvolutionSpace.value u t x - 1) 0) ^ 2 ∂μ =
      ∫ t in (0 : ℝ)..T, ‖posOnePartLp (TauCeti.EvolutionSpace.value u t)‖ ^ 2 :=
    intervalIntegral.integral_congr fun t _ ↦ (norm_posOnePartLp_sq_eq_integral _).symm
  rw [hsp]
  have hgr2 := hgron.2
  calc ∫ t in (0 : ℝ)..T, ‖posOnePartLp (TauCeti.EvolutionSpace.value u t)‖ ^ 2
      = (r / 2) * ((2 / r) * ∫ t in (0 : ℝ)..T,
          ‖posOnePartLp (TauCeti.EvolutionSpace.value u t)‖ ^ 2) := by field_simp [hr.ne']
    _ ≤ (r / 2) * ((∫ x, (max (f x - 1) 0) ^ 2 ∂μ + c₂ * T) *
          (1 + 1 * T * Real.exp (1 * T))) :=
        mul_le_mul_of_nonneg_left hgr2 (by positivity)
    _ = ((1 / 2 : ℝ) * (∫ x, (max (f x - 1) 0) ^ 2 ∂μ +
          T * (2 * a * Mu + ∫ x, b x ^ 2 ∂μ)) * (1 + T * Real.exp T)) * r := by
        dsimp only [c₂]; ring_nf

private theorem posOnePart_integral_le_finiteMeasure {μ : Measure X} [IsFiniteMeasure μ]
    {w : X → X → ℝ} {α ε p r a T : ℝ} (hα : 0 ≤ α) (hr : 0 < r) (hT : 0 < T)
    {b f : X → ℝ} (hb : MemLp b 2 μ)
    {u : TauCeti.EvolutionSpace (ContinuousLinearMap.id ℝ (Lp ℝ 2 μ)) 0 T}
    (hu : IsYosidaApproxSolution μ w α ε p r a T hT b f u)
    (hflux_pos : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      Integrable (fun x ↦ nonlocalFlux μ w ε p (TauCeti.EvolutionSpace.value u t) x *
        max (TauCeti.EvolutionSpace.value u t x - 1) 0) μ ∧
      ∫ x, nonlocalFlux μ w ε p (TauCeti.EvolutionSpace.value u t) x *
        max (TauCeti.EvolutionSpace.value u t x - 1) 0 ∂μ ≤ 0) :
    ∫ t in (0 : ℝ)..T, ∫ x, (max (TauCeti.EvolutionSpace.value u t x - 1) 0) ^ 2 ∂μ ≤
      ((1 / 2 : ℝ) * (∫ x, (max (f x - 1) 0) ^ 2 ∂μ + T * ∫ x, (a - b x) ^ 2 ∂μ) *
        (1 + max (2 * a + 1) 0 * T * Real.exp (max (2 * a + 1) 0 * T))) * r := by
  let K : ℝ := max (2 * a + 1) 0
  have hK : 0 ≤ K := le_max_right _ _
  have hab_mem : MemLp (fun x ↦ a - b x) 2 μ := (memLp_const a).sub hb
  have hab_sq : 0 ≤ ∫ x, (a - b x) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hG_int : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      Integrable (fun x ↦ nonlocalFlux μ w ε p (TauCeti.EvolutionSpace.value u t) x *
        (posOnePartLp (TauCeti.EvolutionSpace.value u t)) x) μ := by
    filter_upwards [hflux_pos] with t ht
    refine ht.1.congr ?_
    filter_upwards [posOnePartLp_ae_eq (TauCeti.EvolutionSpace.value u t)] with x hx
    rw [hx]
  have hpde := timeDeriv_apply_eq_of_isYosidaApproxSolution hb hu posOnePartLp hG_int
  have hpt_deriv : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      2 * TauCeti.EvolutionSpace.timeDeriv u t (posOnePartLp (TauCeti.EvolutionSpace.value u t)) +
        (2 / r) * ‖posOnePartLp (TauCeti.EvolutionSpace.value u t)‖ ^ 2 ≤
        K * ‖posOnePartLp (TauCeti.EvolutionSpace.value u t)‖ ^ 2 + ∫ x, (a - b x) ^ 2 ∂μ := by
    filter_upwards [hpde, hflux_pos] with t hpeq hfl
    let ut := TauCeti.EvolutionSpace.value u t
    let pt := posOnePartLp ut
    have hfl_eq : ∫ x, nonlocalFlux μ w ε p ut x * pt x ∂μ =
        ∫ x, nonlocalFlux μ w ε p ut x * max (ut x - 1) 0 ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [posOnePartLp_ae_eq ut] with x hx
      rw [hx]
    have hyos_eq : ∫ x, yosidaPenalty r (ut x) * pt x ∂μ = (1 / r) * ‖pt‖ ^ 2 := by
      rw [norm_posOnePartLp_sq_eq_integral, ← MeasureTheory.integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [posOnePartLp_ae_eq ut] with x hx
      rw [hx, yosidaPenalty_mul_sub_one_posPart]
    have hrhs_le : a * ∫ x, ut x * pt x ∂μ - ∫ x, b x * pt x ∂μ ≤
        a * ‖pt‖ ^ 2 + (1 / 2 : ℝ) * ∫ x, (a - b x) ^ 2 ∂μ + (1 / 2 : ℝ) * ‖pt‖ ^ 2 := by
      have hi_up : Integrable (fun x ↦ a * (ut x * pt x)) μ :=
        ((Lp.memLp ut).integrable_mul (Lp.memLp pt)).const_mul a
      have hi_bp : Integrable (fun x ↦ b x * pt x) μ := hb.integrable_mul (Lp.memLp pt)
      have hcomb_int : Integrable (fun x ↦ a * (ut x * pt x) - b x * pt x) μ := hi_up.sub hi_bp
      have hab_int : Integrable (fun x ↦ (1 / 2 : ℝ) * (a - b x) ^ 2) μ :=
        hab_mem.integrable_sq.const_mul _
      have hp_sq_int : Integrable (fun x ↦ (max (ut x - 1) 0) ^ 2) μ :=
        ((Lp.memLp pt).integrable_sq).congr (by
          filter_upwards [posOnePartLp_ae_eq ut] with x hx
          dsimp only [pt]; rw [hx])
      have hp_a : Integrable (fun x ↦ a * (max (ut x - 1) 0) ^ 2) μ := hp_sq_int.const_mul a
      have hp_half : Integrable (fun x ↦ (1 / 2 : ℝ) * (max (ut x - 1) 0) ^ 2) μ :=
        hp_sq_int.const_mul _
      have hi_12 : Integrable (fun x ↦
          a * (max (ut x - 1) 0) ^ 2 + (1 / 2 : ℝ) * (a - b x) ^ 2) μ := hp_a.add hab_int
      rw [← MeasureTheory.integral_const_mul, ← integral_sub hi_up hi_bp]
      rw [norm_posOnePartLp_sq_eq_integral, ← MeasureTheory.integral_const_mul,
        ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul,
        ← integral_add hp_a hab_int, ← integral_add hi_12 hp_half]
      refine integral_mono_ae hcomb_int (hi_12.add hp_half) ?_
      filter_upwards [posOnePartLp_ae_eq ut] with x hnp
      change a * (ut x * pt x) - b x * pt x ≤
        (a * (max (ut x - 1) 0) ^ 2 + (1 / 2 : ℝ) * (a - b x) ^ 2) +
          (1 / 2 : ℝ) * (max (ut x - 1) 0) ^ 2
      dsimp only [pt]
      rw [hnp]
      have heq1 : a * (ut x * max (ut x - 1) 0) - b x * max (ut x - 1) 0 =
          (a * ut x - b x) * max (ut x - 1) 0 := by ring
      rw [heq1, reaction_posOnePart_eq]
      linarith [ae_le_add_half_sq (a - b x) (max (ut x - 1) 0)]
    dsimp only [pt, ut] at hfl_eq hyos_eq hrhs_le
    rw [hfl_eq, hyos_eq] at hpeq
    have hK_le : 2 * a + 1 ≤ K := le_max_left _ _
    have hKp : (2 * a + 1) * ‖posOnePartLp (TauCeti.EvolutionSpace.value u t)‖ ^ 2 ≤
        K * ‖posOnePartLp (TauCeti.EvolutionSpace.value u t)‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hK_le (sq_nonneg _)
    have hfl_nonpos : α * ∫ x, nonlocalFlux μ w ε p (TauCeti.EvolutionSpace.value u t) x *
        max (TauCeti.EvolutionSpace.value u t x - 1) 0 ∂μ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hα hfl.2
    linear_combination 2 * hpeq + 2 * hrhs_le + hKp + 2 * hfl_nonpos
  have hgron := evolutionSpace_gronwall_energy (G := posOnePartLp) hT hK
    (by positivity : 0 ≤ 2 / r) hab_sq u
    continuous_posOnePartLp halfNormSqPosOnePart_def
    hasFDerivAt_halfNormSqPosOnePart contDiff_halfNormSqPosOnePart
    (rhs := fun _ ↦ ∫ x, (a - b x) ^ 2 ∂μ) intervalIntegrable_const
    (fun s _ ↦ by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm])
    (init_posOnePart_sq_eq hT hu.init_ae) hpt_deriv
  have hsp : ∫ t in (0 : ℝ)..T, ∫ x, (max (TauCeti.EvolutionSpace.value u t x - 1) 0) ^ 2 ∂μ =
      ∫ t in (0 : ℝ)..T, ‖posOnePartLp (TauCeti.EvolutionSpace.value u t)‖ ^ 2 :=
    intervalIntegral.integral_congr fun t _ ↦ (norm_posOnePartLp_sq_eq_integral _).symm
  rw [hsp]
  have hgr2 := hgron.2
  calc ∫ t in (0 : ℝ)..T, ‖posOnePartLp (TauCeti.EvolutionSpace.value u t)‖ ^ 2
      = (r / 2) * ((2 / r) * ∫ t in (0 : ℝ)..T,
          ‖posOnePartLp (TauCeti.EvolutionSpace.value u t)‖ ^ 2) := by field_simp [hr.ne']
    _ ≤ (r / 2) * ((∫ x, (max (f x - 1) 0) ^ 2 ∂μ + (∫ x, (a - b x) ^ 2 ∂μ) * T) *
          (1 + K * T * Real.exp (K * T))) :=
        mul_le_mul_of_nonneg_left hgr2 (by positivity)
    _ = ((1 / 2 : ℝ) * (∫ x, (max (f x - 1) 0) ^ 2 ∂μ + T * ∫ x, (a - b x) ^ 2 ∂μ) *
          (1 + K * T * Real.exp (K * T))) * r := by ring

private theorem hflux_neg_of_finiteMeasure {μ : Measure X} [IsFiniteMeasure μ]
    {w : X → X → ℝ} {Mw : ℝ} (hw_symm : ∀ x y, w x y = w y x)
    (hw_nonneg : ∀ x y, 0 ≤ w x y)
    (hw_meas : AEStronglyMeasurable (Function.uncurry w) (μ.prod μ))
    (hw_bdd : ∀ x y, |w x y| ≤ Mw) {ε p T : ℝ} (hε : 0 < ε) (hp2 : p ≤ 2)
    (u : TauCeti.EvolutionSpace (ContinuousLinearMap.id ℝ (Lp ℝ 2 μ)) 0 T) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      Integrable (fun x ↦ nonlocalFlux μ w ε p (TauCeti.EvolutionSpace.value u t) x *
        max (-TauCeti.EvolutionSpace.value u t x) 0) μ ∧
      0 ≤ ∫ x, nonlocalFlux μ w ε p (TauCeti.EvolutionSpace.value u t) x *
        max (-TauCeti.EvolutionSpace.value u t x) 0 ∂μ :=
  Filter.Eventually.of_forall fun t ↦ by
    have hut : MemLp (TauCeti.EvolutionSpace.value u t) 2 μ := Lp.memLp _
    have hint := integrable_prod_diffKernel_mul hw_meas hw_bdd hε hp2 hut (memLp_negPart hut)
    exact ⟨(integral_nonlocalFlux_mul_eq hw_symm ε p hint).1,
      integral_nonlocalFlux_mul_negPart_nonneg hw_symm hw_nonneg hw_meas hw_bdd hε hp2 hut⟩

private theorem hflux_pos_of_finiteMeasure {μ : Measure X} [IsFiniteMeasure μ]
    {w : X → X → ℝ} {Mw : ℝ} (hw_symm : ∀ x y, w x y = w y x)
    (hw_nonneg : ∀ x y, 0 ≤ w x y)
    (hw_meas : AEStronglyMeasurable (Function.uncurry w) (μ.prod μ))
    (hw_bdd : ∀ x y, |w x y| ≤ Mw) {ε p T : ℝ} (hε : 0 < ε) (hp2 : p ≤ 2)
    (u : TauCeti.EvolutionSpace (ContinuousLinearMap.id ℝ (Lp ℝ 2 μ)) 0 T) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      Integrable (fun x ↦ nonlocalFlux μ w ε p (TauCeti.EvolutionSpace.value u t) x *
        max (TauCeti.EvolutionSpace.value u t x - 1) 0) μ ∧
      ∫ x, nonlocalFlux μ w ε p (TauCeti.EvolutionSpace.value u t) x *
        max (TauCeti.EvolutionSpace.value u t x - 1) 0 ∂μ ≤ 0 :=
  Filter.Eventually.of_forall fun t ↦ by
    have hut : MemLp (TauCeti.EvolutionSpace.value u t) 2 μ := Lp.memLp _
    have hint := integrable_prod_diffKernel_mul hw_meas hw_bdd hε hp2 hut
      (memLp_sub_one_posPart hut)
    exact ⟨(integral_nonlocalFlux_mul_eq hw_symm ε p hint).1,
      integral_nonlocalFlux_mul_sub_one_posPart_nonpos hw_symm hw_nonneg hw_meas hw_bdd hε hp2 hut⟩

private theorem integral_negPart_add_posOnePart_eq {μ : Measure X} {T : ℝ} (hT : 0 < T)
    (u : TauCeti.EvolutionSpace (ContinuousLinearMap.id ℝ (Lp ℝ 2 μ)) 0 T) :
    ∫ t in (0 : ℝ)..T,
        (∫ x, (max (-TauCeti.EvolutionSpace.value u t x) 0) ^ 2 ∂μ +
          ∫ x, (max (TauCeti.EvolutionSpace.value u t x - 1) 0) ^ 2 ∂μ) =
      (∫ t in (0 : ℝ)..T, ∫ x, (max (-TauCeti.EvolutionSpace.value u t x) 0) ^ 2 ∂μ) +
        ∫ t in (0 : ℝ)..T, ∫ x, (max (TauCeti.EvolutionSpace.value u t x - 1) 0) ^ 2 ∂μ := by
  have hi1 := (intervalIntegral_comp_value_eq_toContinuousMap hT u
    (f := fun z ↦ ‖negPartLp z‖ ^ 2) (continuous_norm.comp continuous_negPartLp |>.pow 2)
    (Set.right_mem_Icc.mpr hT.le)).1.congr (fun t _ ↦ norm_negPartLp_sq_eq_integral _)
  have hi2 := (intervalIntegral_comp_value_eq_toContinuousMap hT u
    (f := fun z ↦ ‖posOnePartLp z‖ ^ 2) (continuous_norm.comp continuous_posOnePartLp |>.pow 2)
    (Set.right_mem_Icc.mpr hT.le)).1.congr (fun t _ ↦ norm_posOnePartLp_sq_eq_integral _)
  exact intervalIntegral.integral_add hi1 hi2

/-- Continuous $L^2$-stability bound for $P_{\varepsilon,r}(u)$ on `[SigmaFinite μ]` and arbitrary
`ε, p : ℝ` under `(μ ⊗ μ)`-product integrability of the nonlocal flux pairings: there exists a
constant `C ≥ 0` independent of `r` such that every `H¹(0, T; L²(μ))` solution `u` of
$P_{\varepsilon,r}(u)$ satisfies $\int_0^T \int_X (|u^-|^2 + |(u - 1)^+|^2)\,d\mu\,dt \le C r$. -/
theorem stability_of_integrable {μ : Measure X} [SigmaFinite μ] {w : X → X → ℝ}
    (hw_symm : ∀ x y, w x y = w y x) (hw_nonneg : ∀ x y, 0 ≤ w x y)
    {α ε p a T : ℝ} (hα : 0 < α) (ha : 0 < a) (hT : 0 < T) {b f : X → ℝ} (hb : MemLp b 2 μ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {r : ℝ}, 0 < r →
        ∀ u : TauCeti.EvolutionSpace (ContinuousLinearMap.id ℝ (Lp ℝ 2 μ)) 0 T,
          IsYosidaApproxSolution μ w α ε p r a T hT b f u →
            (∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
              Integrable (fun z : X × X ↦ w z.1 z.2 *
                diffKernel ε p (TauCeti.EvolutionSpace.value u t z.2 -
                  TauCeti.EvolutionSpace.value u t z.1) *
                max (-TauCeti.EvolutionSpace.value u t z.1) 0) (μ.prod μ)) →
            (∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
              Integrable (fun z : X × X ↦ w z.1 z.2 *
                diffKernel ε p (TauCeti.EvolutionSpace.value u t z.2 -
                  TauCeti.EvolutionSpace.value u t z.1) *
                max (TauCeti.EvolutionSpace.value u t z.1 - 1) 0) (μ.prod μ)) →
            (∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
              Integrable (fun z : X × X ↦ w z.1 z.2 *
                diffKernel ε p (TauCeti.EvolutionSpace.value u t z.2 -
                  TauCeti.EvolutionSpace.value u t z.1) *
                TauCeti.EvolutionSpace.value u t z.1) (μ.prod μ)) →
            ∫ t in (0 : ℝ)..T,
              (∫ x, (max (-TauCeti.EvolutionSpace.value u t x) 0) ^ 2 ∂μ +
                ∫ x, (max (TauCeti.EvolutionSpace.value u t x - 1) 0) ^ 2 ∂μ) ≤ C * r := by
  let Mu : ℝ := (∫ x, f x ^ 2 ∂μ + T * ∫ x, b x ^ 2 ∂μ) * Real.exp ((2 * a + 1) * T)
  let C1 : ℝ := (1 / 2 : ℝ) * (∫ x, (max (-f x) 0) ^ 2 ∂μ + T * ∫ x, b x ^ 2 ∂μ) *
    (1 + (2 * a + 1) * T * Real.exp ((2 * a + 1) * T))
  let C2 : ℝ := (1 / 2 : ℝ) * (∫ x, (max (f x - 1) 0) ^ 2 ∂μ +
    T * (2 * a * Mu + ∫ x, b x ^ 2 ∂μ)) * (1 + T * Real.exp T)
  have hf1_nn : 0 ≤ ∫ x, (max (-f x) 0) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hf2_nn : 0 ≤ ∫ x, (max (f x - 1) 0) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hf_nn : 0 ≤ ∫ x, f x ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hb_nn : 0 ≤ ∫ x, b x ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hMu : 0 ≤ Mu := mul_nonneg (add_nonneg hf_nn (mul_nonneg hT.le hb_nn)) (Real.exp_pos _).le
  have hC1 : 0 ≤ C1 := by dsimp only [C1]; positivity
  have hC2 : 0 ≤ C2 := by dsimp only [C2]; positivity
  refine ⟨C1 + C2, add_nonneg hC1 hC2, fun {r} hr u hu hIneg hIpos hIself ↦ ?_⟩
  have hflux_neg : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      Integrable (fun x ↦ nonlocalFlux μ w ε p (TauCeti.EvolutionSpace.value u t) x *
        max (-TauCeti.EvolutionSpace.value u t x) 0) μ ∧
      0 ≤ ∫ x, nonlocalFlux μ w ε p (TauCeti.EvolutionSpace.value u t) x *
        max (-TauCeti.EvolutionSpace.value u t x) 0 ∂μ := by
    filter_upwards [hIneg] with t ht
    exact ⟨(integral_nonlocalFlux_mul_eq hw_symm ε p ht).1,
      integral_nonlocalFlux_mul_negPart_nonneg_of_integrable hw_symm hw_nonneg ε p ht⟩
  have hflux_pos : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      Integrable (fun x ↦ nonlocalFlux μ w ε p (TauCeti.EvolutionSpace.value u t) x *
        max (TauCeti.EvolutionSpace.value u t x - 1) 0) μ ∧
      ∫ x, nonlocalFlux μ w ε p (TauCeti.EvolutionSpace.value u t) x *
        max (TauCeti.EvolutionSpace.value u t x - 1) 0 ∂μ ≤ 0 := by
    filter_upwards [hIpos] with t ht
    exact ⟨(integral_nonlocalFlux_mul_eq hw_symm ε p ht).1,
      integral_nonlocalFlux_mul_sub_one_posPart_nonpos_of_integrable hw_symm hw_nonneg ε p ht⟩
  have hflux_self : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      Integrable (fun x ↦ nonlocalFlux μ w ε p (TauCeti.EvolutionSpace.value u t) x *
        TauCeti.EvolutionSpace.value u t x) μ ∧
      ∫ x, nonlocalFlux μ w ε p (TauCeti.EvolutionSpace.value u t) x *
        TauCeti.EvolutionSpace.value u t x ∂μ ≤ 0 := by
    filter_upwards [hIself] with t ht
    exact ⟨(integral_nonlocalFlux_mul_eq hw_symm ε p ht).1,
      integral_nonlocalFlux_mul_self_nonpos_of_integrable hw_symm hw_nonneg ε p ht⟩
  have hmax : max (2 * a + 1) 0 = 2 * a + 1 := max_eq_left (by linarith)
  have hb_neg := (negPart_energy_bounds hα.le hr hT hb hu hflux_neg).2
  rw [hmax] at hb_neg
  have hb_pos := posOnePart_integral_le_of_integrable hα.le hr ha.le hT hb hu hflux_pos
    hflux_self
  rw [integral_negPart_add_posOnePart_eq hT u]
  calc (∫ t in (0 : ℝ)..T, ∫ x, (max (-TauCeti.EvolutionSpace.value u t x) 0) ^ 2 ∂μ) +
        ∫ t in (0 : ℝ)..T, ∫ x, (max (TauCeti.EvolutionSpace.value u t x - 1) 0) ^ 2 ∂μ
      ≤ C1 * r + C2 * r := add_le_add hb_neg hb_pos
    _ = (C1 + C2) * r := by ring

/-- Continuous $L^2$-stability bound for $P_{\varepsilon,r}(u)$ on finite measure spaces for `p ≤ 2`
(covering both `0 < p < 1` and `p = 1`): all `(μ ⊗ μ)`-product integrability conditions follow
automatically from
boundedness and measurability of `w` and `u ∈ H¹(0, T; L²(μ))`. -/
theorem stability_finiteMeasure_of_le_two {μ : Measure X} [IsFiniteMeasure μ]
    {w : X → X → ℝ} {Mw : ℝ} (hw_symm : ∀ x y, w x y = w y x)
    (hw_nonneg : ∀ x y, 0 ≤ w x y)
    (hw_meas : AEStronglyMeasurable (Function.uncurry w) (μ.prod μ))
    (hw_bdd : ∀ x y, |w x y| ≤ Mw)
    {α ε p a T : ℝ} (hα : 0 < α) (hε : 0 < ε) (hp2 : p ≤ 2) (ha : 0 < a)
    (hT : 0 < T) {b f : X → ℝ} (hb : MemLp b 2 μ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {r : ℝ}, 0 < r →
        ∀ u : TauCeti.EvolutionSpace (ContinuousLinearMap.id ℝ (Lp ℝ 2 μ)) 0 T,
          IsYosidaApproxSolution μ w α ε p r a T hT b f u →
            ∫ t in (0 : ℝ)..T,
              (∫ x, (max (-TauCeti.EvolutionSpace.value u t x) 0) ^ 2 ∂μ +
                ∫ x, (max (TauCeti.EvolutionSpace.value u t x - 1) 0) ^ 2 ∂μ) ≤ C * r := by
  let C1 : ℝ := (1 / 2 : ℝ) * (∫ x, (max (-f x) 0) ^ 2 ∂μ + T * ∫ x, b x ^ 2 ∂μ) *
    (1 + (2 * a + 1) * T * Real.exp ((2 * a + 1) * T))
  let C2 : ℝ := (1 / 2 : ℝ) * (∫ x, (max (f x - 1) 0) ^ 2 ∂μ + T * ∫ x, (a - b x) ^ 2 ∂μ) *
    (1 + (2 * a + 1) * T * Real.exp ((2 * a + 1) * T))
  have hf1_nn : 0 ≤ ∫ x, (max (-f x) 0) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hf2_nn : 0 ≤ ∫ x, (max (f x - 1) 0) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hb_nn : 0 ≤ ∫ x, b x ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hab_nn : 0 ≤ ∫ x, (a - b x) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hC1 : 0 ≤ C1 := by dsimp only [C1]; positivity
  have hC2 : 0 ≤ C2 := by dsimp only [C2]; positivity
  refine ⟨C1 + C2, add_nonneg hC1 hC2, fun {r} hr u hu ↦ ?_⟩
  have hmax : max (2 * a + 1) 0 = 2 * a + 1 := max_eq_left (by linarith)
  have hb_neg := (negPart_energy_bounds hα.le hr hT hb hu
    (hflux_neg_of_finiteMeasure hw_symm hw_nonneg hw_meas hw_bdd hε hp2 u)).2
  rw [hmax] at hb_neg
  have hb_pos := posOnePart_integral_le_finiteMeasure hα.le hr hT hb hu
    (hflux_pos_of_finiteMeasure hw_symm hw_nonneg hw_meas hw_bdd hε hp2 u)
  rw [hmax] at hb_pos
  rw [integral_negPart_add_posOnePart_eq hT u]
  calc (∫ t in (0 : ℝ)..T, ∫ x, (max (-TauCeti.EvolutionSpace.value u t x) 0) ^ 2 ∂μ) +
        ∫ t in (0 : ℝ)..T, ∫ x, (max (TauCeti.EvolutionSpace.value u t x - 1) 0) ^ 2 ∂μ
      ≤ C1 * r + C2 * r := add_le_add hb_neg hb_pos
    _ = (C1 + C2) * r := by ring

/-- Continuous $L^2$-stability bound when the initial datum lies in `[0, 1]` a.e.,
giving an explicit `r`-independent constant determined solely by
`a, T, b, μ`. -/
theorem stability_finiteMeasure_unit_init {μ : Measure X} [IsFiniteMeasure μ]
    {w : X → X → ℝ} {Mw : ℝ} (hw_symm : ∀ x y, w x y = w y x)
    (hw_nonneg : ∀ x y, 0 ≤ w x y)
    (hw_meas : AEStronglyMeasurable (Function.uncurry w) (μ.prod μ))
    (hw_bdd : ∀ x y, |w x y| ≤ Mw)
    {α ε p a T : ℝ} (hα : 0 < α) (hε : 0 < ε) (hp2 : p ≤ 2) (ha : 0 < a)
    (hT : 0 < T) {b f : X → ℝ} (hb : MemLp b 2 μ)
    (hf0 : ∀ᵐ x ∂μ, 0 ≤ f x) (hf1 : ∀ᵐ x ∂μ, f x ≤ 1)
    {r : ℝ} (hr : 0 < r)
    (u : TauCeti.EvolutionSpace (ContinuousLinearMap.id ℝ (Lp ℝ 2 μ)) 0 T)
    (hu : IsYosidaApproxSolution μ w α ε p r a T hT b f u) :
    let K : ℝ := (1 / 2 : ℝ) * T * (∫ x, b x ^ 2 ∂μ + ∫ x, (a - b x) ^ 2 ∂μ) *
      (1 + (2 * a + 1) * T * Real.exp ((2 * a + 1) * T))
    ∫ t in (0 : ℝ)..T,
      (∫ x, (max (-TauCeti.EvolutionSpace.value u t x) 0) ^ 2 ∂μ +
        ∫ x, (max (TauCeti.EvolutionSpace.value u t x - 1) 0) ^ 2 ∂μ) ≤ K * r := by
  intro K
  have hf_neg0 : ∫ x, (max (-f x) 0) ^ 2 ∂μ = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hf0] with x hx
    change (max (-f x) 0) ^ 2 = 0
    rw [max_eq_right (neg_nonpos.mpr hx), sq_eq_zero_iff]
  have hf_pos0 : ∫ x, (max (f x - 1) 0) ^ 2 ∂μ = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hf1] with x hx
    change (max (f x - 1) 0) ^ 2 = 0
    rw [max_eq_right (sub_nonpos.mpr hx), sq_eq_zero_iff]
  have hmax : max (2 * a + 1) 0 = 2 * a + 1 := max_eq_left (by linarith)
  have hb_neg := (negPart_energy_bounds hα.le hr hT hb hu
    (hflux_neg_of_finiteMeasure hw_symm hw_nonneg hw_meas hw_bdd hε hp2 u)).2
  have hb_pos := posOnePart_integral_le_finiteMeasure hα.le hr hT hb hu
    (hflux_pos_of_finiteMeasure hw_symm hw_nonneg hw_meas hw_bdd hε hp2 u)
  rw [hmax, hf_neg0, zero_add] at hb_neg
  rw [hmax, hf_pos0, zero_add] at hb_pos
  rw [integral_negPart_add_posOnePart_eq hT u]
  calc (∫ t in (0 : ℝ)..T, ∫ x, (max (-TauCeti.EvolutionSpace.value u t x) 0) ^ 2 ∂μ) +
        ∫ t in (0 : ℝ)..T, ∫ x, (max (TauCeti.EvolutionSpace.value u t x - 1) 0) ^ 2 ∂μ
      ≤ ((1 / 2 : ℝ) * (T * ∫ x, b x ^ 2 ∂μ) *
          (1 + (2 * a + 1) * T * Real.exp ((2 * a + 1) * T))) * r +
        ((1 / 2 : ℝ) * (T * ∫ x, (a - b x) ^ 2 ∂μ) *
          (1 + (2 * a + 1) * T * Real.exp ((2 * a + 1) * T))) * r := add_le_add hb_neg hb_pos
    _ = K * r := by dsimp only [K]; ring

/-- Euclidean domain continuous $L^2$-stability bound on a bounded domain `Ω ⊂ E`
with Gaussian spatial weight `radialTranslateKernel (gaussianSpatialKernel C0 ρ)` and
`μ = μ₀.restrict Ω`. -/
theorem stability_euclidean_domain {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {μ₀ : Measure E} [IsLocallyFiniteMeasure μ₀]
    {Ω : Set E} (hΩ_bdd : Bornology.IsBounded Ω) {C0 ρ : ℝ} (hC0 : 0 < C0)
    {α ε p a T : ℝ} (hα : 0 < α) (hε : 0 < ε) (hp2 : p ≤ 2) (ha : 0 < a)
    (hT : 0 < T) {b f : E → ℝ} (hb : MemLp b 2 (μ₀.restrict Ω)) :
    let μ := μ₀.restrict Ω
    let w := radialTranslateKernel (gaussianSpatialKernel (E := E) C0 ρ)
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {r : ℝ}, 0 < r →
        ∀ u : TauCeti.EvolutionSpace (ContinuousLinearMap.id ℝ (Lp ℝ 2 μ)) 0 T,
          IsYosidaApproxSolution μ w α ε p r a T hT b f u →
            ∫ t in (0 : ℝ)..T,
              (∫ x, (max (-TauCeti.EvolutionSpace.value u t x) 0) ^ 2 ∂μ +
                ∫ x, (max (TauCeti.EvolutionSpace.value u t x - 1) 0) ^ 2 ∂μ) ≤ C * r := by
  have : IsFiniteMeasure (μ₀.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
        exact hΩ_bdd.measure_lt_top⟩
  let w := radialTranslateKernel (gaussianSpatialKernel (E := E) C0 ρ)
  have hw_symm : ∀ x y, w x y = w y x := fun x y ↦ by
    dsimp only [w]
    rw [radialTranslateKernel_apply, radialTranslateKernel_apply, ← neg_sub y x,
      gaussianSpatialKernel_neg]
  have hw_nonneg : ∀ x y, 0 ≤ w x y := fun x y ↦ by
    dsimp only [w]
    rw [radialTranslateKernel_apply]
    exact gaussianSpatialKernel_nonneg hC0.le ρ (x - y)
  have hw_cont : Continuous (Function.uncurry w) := by
    have hfun : Function.uncurry w =
        fun z : E × E ↦ gaussianSpatialKernel C0 ρ (z.1 - z.2) := by
      ext ⟨x, y⟩
      simp [w]
    rw [hfun]
    exact (continuous_gaussianSpatialKernel C0 ρ).comp (continuous_fst.sub continuous_snd)
  have hw_meas : AEStronglyMeasurable (Function.uncurry w)
      ((μ₀.restrict Ω).prod (μ₀.restrict Ω)) := hw_cont.aestronglyMeasurable
  have hw_bdd : ∀ x y, |w x y| ≤ C0⁻¹ := fun x y ↦ by
    rw [abs_of_nonneg (hw_nonneg x y)]
    dsimp only [w]
    rw [radialTranslateKernel_apply]
    exact gaussianSpatialKernel_le hC0.le ρ (x - y)
  exact stability_finiteMeasure_of_le_two hw_symm hw_nonneg hw_meas hw_bdd hα hε hp2 ha hT hb

end ContinuousStability

end Papers.arxiv_1805_09408

end
