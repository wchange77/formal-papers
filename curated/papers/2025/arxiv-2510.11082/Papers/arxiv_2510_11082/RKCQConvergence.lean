module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khaled Hariz, Sina Ober-Blöbaum, Fernando
   Jimenez, "On Runge-Kutta convolution quadrature based fractional variational integrators",
   arXiv:2510.11082 (v1), https://arxiv.org/abs/2510.11082. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.RKCQSharpness
public import Papers.arxiv_2510_11082.RKCQ

import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# Convergence and Sharpness of Runge–Kutta Convolution Quadrature

Formalization of Theorem 3.1 (`\label{thm:RKCQ_convergence}`, eq. `(32)`, lines 431–447) of
Belgacem, Ober-Blöbaum, and Jiménez (`arXiv:2510.11082v1`), connecting the discrete RKCQ operators
`rkcqRetarded` and weights `rkcqFracWeightReal` of `Papers.«arxiv-2510.11082».RKCQ` to the
Banjai–Lubich–Melenk (2011) Theorem 5 convergence machinery in
`PaperLib.NumericalAnalysis.TimeIntegration.RKCQConvergence`:

* **Bridges**: `rkcqDiscreteConv_fracLaplace_eq_rkcqRetarded` identifies
  `NumericalAnalysis.rkcqDiscreteConv` for `fracLaplace α` on `rightHalfPlaneOpen` with
  `rkcqRetarded (rkcqFracWeightReal T α R h)` evaluated on grid points `m * h + T.nodes j * h`;
  `rkcqStepEndpoint_fracLaplace_eq_rkcqRetarded_of_stifflyAccurate` collapses the
  Banjai–Lubich–Melenk step-endpoint approximation `NumericalAnalysis.rkcqStepEndpoint` to
  `rkcqRetarded` at any stiffly accurate stage `T.matrix i = T.weights`.
* **Theorem 3.1 wrappers** (invoking `NumericalAnalysis.banjaiLubichMelenk_rkcq_convergence` via
  `NumericalAnalysis.rkcq_riemannLiouvilleIntegral_convergence` and
  `NumericalAnalysis.rkcq_riemannLiouvilleDeriv_convergence` at step endpoints
  `t_{k+1} = (k + 1) h` under `1 ≤ q ≤ p`):
  - `rkcq_leftFracIntegral_convergence` and `rkcq_leftFracIntegral_convergence_of_stifflyAccurate`:
    order `min(p, q + 1 + α)` for left Riemann–Liouville integrals `J^α_- f` (`α > 0`).
  - `rkcq_leftFracDeriv_convergence` and `rkcq_leftFracDeriv_convergence_of_stifflyAccurate`:
    order `min(p, q + 1 - α)` for left Riemann–Liouville derivatives `D^α_- f` (`n - 1 ≤ α < n`).
  - Specializations to 2-, 3-, and 4-stage Lobatto IIIC at their stiffly accurate right-endpoint
    stage `c_s = 1`
    (`lobattoIIIC2_leftFracIntegral_convergence`, `lobattoIIIC2_leftFracDeriv_convergence`,
    `lobattoIIIC3_leftFracIntegral_convergence`, `lobattoIIIC3_leftFracDeriv_convergence`,
    `lobattoIIIC4_leftFracIntegral_convergence`, `lobattoIIIC4_leftFracDeriv_convergence`).
* **Unmarked base case and sharpness theorems (standard Lean axioms)**:
  - `lobattoIIIC2_rkcq_inv_convergence`: unconditional `O(h^2)` convergence for `α = 1`
    (`K(s) = s⁻¹`) with 2-stage Lobatto IIIC without initial vanishing or the external megatheorem.
  - `lobattoIIIC3_internal_stage_zero_fails_order_four`: counterexample showing that the printed
    all-internal-stages bound of eq. `(32)` (`main_RKCQ.tex:439`) fails at stage `i = 0` (`c_0 = 0`)
    of 3-stage Lobatto IIIC (`p = 4, q = 2`) for `α = 1` and `f(t) = t^5`, confirming that
    Banjai–Lubich–Melenk (2011) Theorem 5 holds at step endpoints `t_{k+1} = (k + 1) h` rather than
    arbitrary internal stages.
  - `rkcq_convergence_requires_initial_vanishing` and
    `rkcq_convergence_requires_strict_infinity_stability`: counterexamples showing initial
    derivative vanishing and `‖R(∞)‖ < 1` cannot be omitted from Theorem 3.1.
  - `implicitMidpoint_satisfiesRKCQAssumption_but_fails_strict_stability`: shows that Assumption 3.1
    as printed in Section 3.2 is satisfied by `implicitMidpointTableau`, which fails both
    `‖R(∞)‖ < 1` (`R(∞) = -1`) and strict `‖R(iy)‖ < 1` (`‖R(iy)‖ = 1` for all `y : ℝ`).
-/

open MeasureTheory Set Filter

namespace Papers.arxiv_2510_11082

public section

/-! ### 1. Bridges Between `rkcqDiscreteConv`, `rkcqStepEndpoint`, and `rkcqRetarded` -/

private lemma rkcqDiscreteConv_congr_fun {s : ℕ} (T : ButcherTableau s)
    {K₁ K₂ : ℂ → ℂ} (hK : K₁ = K₂)
    {U : TopologicalSpace.Opens ℂ}
    (hU₁ : DifferentiableOn ℂ K₁ (U : Set ℂ))
    (hU₂ : DifferentiableOn ℂ K₂ (U : Set ℂ))
    (R h : ℝ) (f : ℝ → ℝ) (k : ℕ) (i : Fin s) :
    NumericalAnalysis.rkcqDiscreteConv T K₁ U hU₁ R h f k i =
      NumericalAnalysis.rkcqDiscreteConv T K₂ U hU₂ R h f k i := by
  subst hK
  rfl

private lemma rkcqStepEndpoint_congr_fun {s : ℕ} (T : ButcherTableau s)
    {K₁ K₂ : ℂ → ℂ} (hK : K₁ = K₂)
    {U : TopologicalSpace.Opens ℂ}
    (hU₁ : DifferentiableOn ℂ K₁ (U : Set ℂ))
    (hU₂ : DifferentiableOn ℂ K₂ (U : Set ℂ))
    (R h : ℝ) (f : ℝ → ℝ) (k : ℕ) :
    NumericalAnalysis.rkcqStepEndpoint T K₁ U hU₁ R h f k =
      NumericalAnalysis.rkcqStepEndpoint T K₂ U hU₂ R h f k := by
  subst hK
  rfl

private lemma rkcqWeightReal_congr_fun {s : ℕ} (T : ButcherTableau s)
    {K₁ K₂ : ℂ → ℂ} (hK : K₁ = K₂)
    {U : TopologicalSpace.Opens ℂ}
    (hU₁ : DifferentiableOn ℂ K₁ (U : Set ℂ))
    (hU₂ : DifferentiableOn ℂ K₂ (U : Set ℂ))
    (R h : ℝ) (n : ℕ) :
    NumericalAnalysis.rkcqWeightReal T K₁ U hU₁ R h n =
      NumericalAnalysis.rkcqWeightReal T K₂ U hU₂ R h n := by
  subst hK
  rfl

private lemma fracLaplace_neg_eq (α : ℝ) :
    fracLaplace (-α) = fun w : ℂ ↦ w ^ (α : ℂ) := by
  ext w
  simp [fracLaplace_def]

private lemma fracLaplace_one_eq_inv :
    fracLaplace 1 = fun w : ℂ ↦ w⁻¹ := by
  ext w
  simp [fracLaplace_def, Complex.cpow_neg_one]

/-- Identification of `NumericalAnalysis.rkcqDiscreteConv` for `K^{(α)}(s) = s^{-α}` on the open
right half-plane with the paper's retarded RKCQ convolution operator
`rkcqRetarded (rkcqFracWeightReal T α R h)` evaluated at grid times `t_m^j = m * h + c_j * h`. -/
theorem rkcqDiscreteConv_fracLaplace_eq_rkcqRetarded {s : ℕ} (T : ButcherTableau s)
    (α R h : ℝ) (f : ℝ → ℝ) (k : ℕ) (i : Fin s) :
    NumericalAnalysis.rkcqDiscreteConv T (fracLaplace α) rightHalfPlaneOpen
        (differentiableOn_fracLaplace_rightHalfPlane α) R h f k i =
      rkcqRetarded (rkcqFracWeightReal T α R h)
        (fun m j ↦ f ((m : ℝ) * h + T.nodes j * h)) k i := by
  rw [NumericalAnalysis.rkcqDiscreteConv_def, rkcqRetarded_def]
  simp only [rkcqFracWeightReal_def, smul_eq_mul]

/-- For any stiffly accurate stage (`T.matrix i = T.weights`) of an invertible Butcher tableau,
the step-endpoint RKCQ approximation `NumericalAnalysis.rkcqStepEndpoint` for `K^{(α)}(s) = s^{-α}`
equals the `i`-th stage of `rkcqRetarded (rkcqFracWeightReal T α R h)`. -/
theorem rkcqStepEndpoint_fracLaplace_eq_rkcqRetarded_of_stifflyAccurate {s : ℕ}
    {T : ButcherTableau s} (hA : IsUnit T.matrix.det) {i : Fin s} (hsa : T.matrix i = T.weights)
    (α R h : ℝ) (f : ℝ → ℝ) (k : ℕ) :
    NumericalAnalysis.rkcqStepEndpoint T (fracLaplace α) rightHalfPlaneOpen
        (differentiableOn_fracLaplace_rightHalfPlane α) R h f k =
      rkcqRetarded (rkcqFracWeightReal T α R h)
        (fun m j ↦ f ((m : ℝ) * h + T.nodes j * h)) k i := by
  rw [NumericalAnalysis.rkcqStepEndpoint_eq_rkcqDiscreteConv_of_stifflyAccurate hA hsa,
    rkcqDiscreteConv_fracLaplace_eq_rkcqRetarded]

/-! ### 2. Theorem 3.1: RKCQ Convergence for Fractional Integrals and Derivatives -/

/-- **Theorem 3.1 (`\label{thm:RKCQ_convergence}`, step-endpoint fractional integral case
`μ = -α < 0`)**: under `T.IsOrder p`, `T.HasStageOrder q` (`1 ≤ q ≤ p`), Assumption 3.1
(`SatisfiesRKCQAssumption T`), `A`-stability, strict stability at infinity `‖R(∞)‖ < 1`, strict
stability `‖R(i y)‖ < 1` on `y ≠ 0`, and node bounds `c_j ∈ [0, 1]`, for `α > 0` and
`r > max(p - α + 1, p, q + 1)`, the step-endpoint RKCQ approximation of `J^α_- f` at
`t_{k+1} = (k + 1) h` converges with order `min(p, q + 1 + α)` on `C^{r+1}([0, T_end])` functions
with vanishing initial derivatives `f^{(j)}(0) = 0` (`j < r`). -/
theorem rkcq_leftFracIntegral_convergence {s p q r : ℕ}
    (T : ButcherTableau s) (hp : 1 ≤ p) (hq : 1 ≤ q) (hqp : q ≤ p)
    (hord : T.IsOrder p) (hstage : T.HasStageOrder q)
    (hass : SatisfiesRKCQAssumption T) (hast : T.IsAStable)
    (hinf : ‖T.stabilityAtInfinity‖ < 1)
    (himag : ∀ y : ℝ, y ≠ 0 → ‖T.stabilityFunction (Complex.I * y)‖ < 1)
    (hnodes : ∀ j : Fin s, T.nodes j ∈ Set.Icc (0 : ℝ) 1)
    {α R T_end : ℝ} (hα : 0 < α) (hR0 : 0 < R) (hR1 : R < 1) (hT_end : 0 < T_end)
    (hr : max ((p : ℝ) - α + 1) (max (p : ℝ) ((q : ℝ) + 1)) < (r : ℝ)) :
    ∃ hbar : ℝ, 0 < hbar ∧ ∃ C : ℝ, 0 < C ∧
      ∀ {f : ℝ → ℝ}, ContDiffOn ℝ (r + 1) f (Set.Icc 0 T_end) →
        (∀ j < r, iteratedDerivWithin j f (Set.Icc 0 T_end) 0 = 0) →
        ∀ h ∈ Set.Ioc 0 hbar, ∀ k : ℕ, ((k : ℝ) + 1) * h < T_end →
          |leftFracIntegral α f (((k : ℝ) + 1) * h) -
              NumericalAnalysis.rkcqStepEndpoint T (fracLaplace α) rightHalfPlaneOpen
                (differentiableOn_fracLaplace_rightHalfPlane α) R h f k| ≤
            C * h ^ min (p : ℝ) ((q : ℝ) + 1 + α) *
              (|iteratedDerivWithin r f (Set.Icc 0 T_end) 0| +
                ∫ τ in (0 : ℝ)..(((k : ℝ) + 1) * h),
                  |iteratedDerivWithin (r + 1) f (Set.Icc 0 T_end) τ|) := by
  have hU : DifferentiableOn ℂ (fun w : ℂ ↦ w ^ (-α : ℂ)) (rightHalfPlaneOpen : Set ℂ) :=
    differentiableOn_fracLaplace_rightHalfPlane α
  obtain ⟨hbar, hbar_pos, C, hC_pos, hconv⟩ :=
    NumericalAnalysis.rkcq_riemannLiouvilleIntegral_convergence T hp hq hqp hord hstage hass.1
      hast hinf himag hnodes hα hR0 hR1 hT_end hU Set.Subset.rfl hr
  refine ⟨hbar, hbar_pos, C, hC_pos, fun {f} hf hf0 h hh k hlt ↦ ?_⟩
  have hbound := hconv hf hf0 h hh k hlt
  rw [← leftFracIntegral_of_ne_zero hα.ne'] at hbound
  exact hbound

/-- **Theorem 3.1 (stiffly accurate fractional integral case `μ = -α < 0`)**: when `T` is stiffly
accurate at stage `i` (`T.matrix i = T.weights`), `rkcqStepEndpoint` collapses to
`rkcqRetarded (rkcqFracWeightReal T α R h) ... k i` at step endpoint `t_{k+1} = (k + 1) h`. -/
theorem rkcq_leftFracIntegral_convergence_of_stifflyAccurate {s p q r : ℕ}
    (T : ButcherTableau s) (hp : 1 ≤ p) (hq : 1 ≤ q) (hqp : q ≤ p)
    (hord : T.IsOrder p) (hstage : T.HasStageOrder q)
    (hass : SatisfiesRKCQAssumption T) (hast : T.IsAStable)
    {i : Fin s} (hsa : T.matrix i = T.weights)
    (himag : ∀ y : ℝ, y ≠ 0 → ‖T.stabilityFunction (Complex.I * y)‖ < 1)
    (hnodes : ∀ j : Fin s, T.nodes j ∈ Set.Icc (0 : ℝ) 1)
    {α R T_end : ℝ} (hα : 0 < α) (hR0 : 0 < R) (hR1 : R < 1) (hT_end : 0 < T_end)
    (hr : max ((p : ℝ) - α + 1) (max (p : ℝ) ((q : ℝ) + 1)) < (r : ℝ)) :
    ∃ hbar : ℝ, 0 < hbar ∧ ∃ C : ℝ, 0 < C ∧
      ∀ {f : ℝ → ℝ}, ContDiffOn ℝ (r + 1) f (Set.Icc 0 T_end) →
        (∀ j < r, iteratedDerivWithin j f (Set.Icc 0 T_end) 0 = 0) →
        ∀ h ∈ Set.Ioc 0 hbar, ∀ k : ℕ, ((k : ℝ) + 1) * h < T_end →
          |leftFracIntegral α f (((k : ℝ) + 1) * h) -
              rkcqRetarded (rkcqFracWeightReal T α R h)
                (fun m j ↦ f ((m : ℝ) * h + T.nodes j * h)) k i| ≤
            C * h ^ min (p : ℝ) ((q : ℝ) + 1 + α) *
              (|iteratedDerivWithin r f (Set.Icc 0 T_end) 0| +
                ∫ τ in (0 : ℝ)..(((k : ℝ) + 1) * h),
                  |iteratedDerivWithin (r + 1) f (Set.Icc 0 T_end) τ|) := by
  have hinf : ‖T.stabilityAtInfinity‖ < 1 := by
    rw [ButcherTableau.stabilityAtInfinity_eq_zero T hass.1 ⟨i, hsa⟩]; simp
  obtain ⟨hbar, hbar_pos, C, hC_pos, hconv⟩ :=
    rkcq_leftFracIntegral_convergence T hp hq hqp hord hstage hass hast hinf himag hnodes
      hα hR0 hR1 hT_end hr
  refine ⟨hbar, hbar_pos, C, hC_pos, fun {f} hf hf0 h hh k hlt ↦ ?_⟩
  have hbound := hconv hf hf0 h hh k hlt
  rwa [rkcqStepEndpoint_fracLaplace_eq_rkcqRetarded_of_stifflyAccurate hass.1 hsa] at hbound

/-- **Theorem 3.1 (`\label{thm:RKCQ_convergence}`, step-endpoint fractional derivative case
`μ = α > 0`)**: under `T.IsOrder p`, `T.HasStageOrder q` (`1 ≤ q ≤ p`), Assumption 3.1
(`SatisfiesRKCQAssumption T`), `A`-stability, strict stability at infinity `‖R(∞)‖ < 1`, strict
stability `‖R(i y)‖ < 1` on `y ≠ 0`, and node bounds `c_j ∈ [0, 1]`, for `n - 1 ≤ α < n` and
`r > max(p + α + 1, p, q + 1)`, the step-endpoint RKCQ approximation for `K^{(-α)}(s) = s^α`
converges to `leftFracDeriv n α f` at `t_{k+1} = (k + 1) h` with order `min(p, q + 1 - α)` on
`C^{r+1}([0, T_end])` functions with vanishing initial derivatives `f^{(j)}(0) = 0` (`j < r`). -/
theorem rkcq_leftFracDeriv_convergence {s p q r n : ℕ}
    (T : ButcherTableau s) (hp : 1 ≤ p) (hq : 1 ≤ q) (hqp : q ≤ p)
    (hord : T.IsOrder p) (hstage : T.HasStageOrder q)
    (hass : SatisfiesRKCQAssumption T) (hast : T.IsAStable)
    (hinf : ‖T.stabilityAtInfinity‖ < 1)
    (himag : ∀ y : ℝ, y ≠ 0 → ‖T.stabilityFunction (Complex.I * y)‖ < 1)
    (hnodes : ∀ j : Fin s, T.nodes j ∈ Set.Icc (0 : ℝ) 1)
    {α R T_end : ℝ} (hα_lo : (n : ℝ) - 1 ≤ α) (hα_hi : α < (n : ℝ))
    (hR0 : 0 < R) (hR1 : R < 1) (hT_end : 0 < T_end)
    (hr : max ((p : ℝ) + α + 1) (max (p : ℝ) ((q : ℝ) + 1)) < (r : ℝ)) :
    ∃ hbar : ℝ, 0 < hbar ∧ ∃ C : ℝ, 0 < C ∧
      ∀ {f : ℝ → ℝ}, ContDiffOn ℝ (r + 1) f (Set.Icc 0 T_end) →
        (∀ j < r, iteratedDerivWithin j f (Set.Icc 0 T_end) 0 = 0) →
        ∀ h ∈ Set.Ioc 0 hbar, ∀ k : ℕ, ((k : ℝ) + 1) * h < T_end →
          |leftFracDeriv n α f (((k : ℝ) + 1) * h) -
              NumericalAnalysis.rkcqStepEndpoint T (fracLaplace (-α)) rightHalfPlaneOpen
                (differentiableOn_fracLaplace_rightHalfPlane (-α)) R h f k| ≤
            C * h ^ min (p : ℝ) ((q : ℝ) + 1 - α) *
              (|iteratedDerivWithin r f (Set.Icc 0 T_end) 0| +
                ∫ τ in (0 : ℝ)..(((k : ℝ) + 1) * h),
                  |iteratedDerivWithin (r + 1) f (Set.Icc 0 T_end) τ|) := by
  have hK : fracLaplace (-α) = fun w : ℂ ↦ w ^ (α : ℂ) := fracLaplace_neg_eq α
  have hU : DifferentiableOn ℂ (fun w : ℂ ↦ w ^ (α : ℂ)) (rightHalfPlaneOpen : Set ℂ) :=
    hK ▸ differentiableOn_fracLaplace_rightHalfPlane (-α)
  obtain ⟨hbar, hbar_pos, C, hC_pos, hconv⟩ :=
    NumericalAnalysis.rkcq_riemannLiouvilleDeriv_convergence T hp hq hqp hord hstage hass.1
      hast hinf himag hnodes hα_lo hα_hi hR0 hR1 hT_end hU Set.Subset.rfl hr
  refine ⟨hbar, hbar_pos, C, hC_pos, fun {f} hf hf0 h hh k hlt ↦ ?_⟩
  have hbound := hconv hf hf0 h hh k hlt
  rw [← leftFracDeriv_def n α f,
    rkcqStepEndpoint_congr_fun T hK.symm hU (differentiableOn_fracLaplace_rightHalfPlane (-α))]
    at hbound
  exact hbound

/-- **Theorem 3.1 (stiffly accurate fractional derivative case `μ = α > 0`)**: when `T` is stiffly
accurate at stage `i` (`T.matrix i = T.weights`), `rkcqStepEndpoint` collapses to
`rkcqRetarded (rkcqFracWeightReal T (-α) R h) ... k i` at step endpoint `t_{k+1} = (k + 1) h`. -/
theorem rkcq_leftFracDeriv_convergence_of_stifflyAccurate {s p q r n : ℕ}
    (T : ButcherTableau s) (hp : 1 ≤ p) (hq : 1 ≤ q) (hqp : q ≤ p)
    (hord : T.IsOrder p) (hstage : T.HasStageOrder q)
    (hass : SatisfiesRKCQAssumption T) (hast : T.IsAStable)
    {i : Fin s} (hsa : T.matrix i = T.weights)
    (himag : ∀ y : ℝ, y ≠ 0 → ‖T.stabilityFunction (Complex.I * y)‖ < 1)
    (hnodes : ∀ j : Fin s, T.nodes j ∈ Set.Icc (0 : ℝ) 1)
    {α R T_end : ℝ} (hα_lo : (n : ℝ) - 1 ≤ α) (hα_hi : α < (n : ℝ))
    (hR0 : 0 < R) (hR1 : R < 1) (hT_end : 0 < T_end)
    (hr : max ((p : ℝ) + α + 1) (max (p : ℝ) ((q : ℝ) + 1)) < (r : ℝ)) :
    ∃ hbar : ℝ, 0 < hbar ∧ ∃ C : ℝ, 0 < C ∧
      ∀ {f : ℝ → ℝ}, ContDiffOn ℝ (r + 1) f (Set.Icc 0 T_end) →
        (∀ j < r, iteratedDerivWithin j f (Set.Icc 0 T_end) 0 = 0) →
        ∀ h ∈ Set.Ioc 0 hbar, ∀ k : ℕ, ((k : ℝ) + 1) * h < T_end →
          |leftFracDeriv n α f (((k : ℝ) + 1) * h) -
              rkcqRetarded (rkcqFracWeightReal T (-α) R h)
                (fun m j ↦ f ((m : ℝ) * h + T.nodes j * h)) k i| ≤
            C * h ^ min (p : ℝ) ((q : ℝ) + 1 - α) *
              (|iteratedDerivWithin r f (Set.Icc 0 T_end) 0| +
                ∫ τ in (0 : ℝ)..(((k : ℝ) + 1) * h),
                  |iteratedDerivWithin (r + 1) f (Set.Icc 0 T_end) τ|) := by
  have hinf : ‖T.stabilityAtInfinity‖ < 1 := by
    rw [ButcherTableau.stabilityAtInfinity_eq_zero T hass.1 ⟨i, hsa⟩]; simp
  obtain ⟨hbar, hbar_pos, C, hC_pos, hconv⟩ :=
    rkcq_leftFracDeriv_convergence T hp hq hqp hord hstage hass hast hinf himag hnodes
      hα_lo hα_hi hR0 hR1 hT_end hr
  refine ⟨hbar, hbar_pos, C, hC_pos, fun {f} hf hf0 h hh k hlt ↦ ?_⟩
  have hbound := hconv hf hf0 h hh k hlt
  rwa [rkcqStepEndpoint_fracLaplace_eq_rkcqRetarded_of_stifflyAccurate hass.1 hsa] at hbound

/-! ### 3. Lobatto IIIC Specializations (`r = 2, 3, 4`) -/

/-- **Theorem 3.1 specialized to 2-stage Lobatto IIIC (`p = 2, q = 1`) for fractional integrals**:
yields convergence order `2` at the right-endpoint stage (`i = 1`, `c_1 = 1`) for every `α > 0`. -/
theorem lobattoIIIC2_leftFracIntegral_convergence {r : ℕ}
    {α R T_end : ℝ} (hα : 0 < α) (hR0 : 0 < R) (hR1 : R < 1) (hT_end : 0 < T_end)
    (hr : max ((2 : ℝ) - α + 1) (2 : ℝ) < (r : ℝ)) :
    ∃ hbar : ℝ, 0 < hbar ∧ ∃ C : ℝ, 0 < C ∧
      ∀ {f : ℝ → ℝ}, ContDiffOn ℝ (r + 1) f (Set.Icc 0 T_end) →
        (∀ j < r, iteratedDerivWithin j f (Set.Icc 0 T_end) 0 = 0) →
        ∀ h ∈ Set.Ioc 0 hbar, ∀ k : ℕ, ((k : ℝ) + 1) * h < T_end →
          |leftFracIntegral α f (((k : ℝ) + 1) * h) -
              rkcqRetarded (rkcqFracWeightReal lobattoIIIC2Tableau α R h)
                (fun m j ↦ f ((m : ℝ) * h + lobattoIIIC2Tableau.nodes j * h)) k 1| ≤
            C * h ^ (2 : ℝ) *
              (|iteratedDerivWithin r f (Set.Icc 0 T_end) 0| +
                ∫ τ in (0 : ℝ)..(((k : ℝ) + 1) * h),
                  |iteratedDerivWithin (r + 1) f (Set.Icc 0 T_end) τ|) := by
  have hsa : lobattoIIIC2Tableau.matrix 1 = lobattoIIIC2Tableau.weights := by
    rw [lobattoIIIC2Tableau_def, ButcherTableau.lobattoIIIC2Tableau_def]
    ext j; fin_cases j <;> rfl
  have hr' : max ((2 : ℝ) - α + 1) (max (2 : ℝ) (((1 : ℕ) : ℝ) + 1)) < (r : ℝ) := by
    rw [show max (2 : ℝ) (((1 : ℕ) : ℝ) + 1) = 2 by norm_num]
    exact hr
  have hmin : min ((2 : ℕ) : ℝ) (((1 : ℕ) : ℝ) + 1 + α) = 2 := by
    norm_num
    linarith
  simpa only [hmin] using rkcq_leftFracIntegral_convergence_of_stifflyAccurate lobattoIIIC2Tableau
    (by omega) (by omega) (by omega) lobattoIIIC2Tableau_isOrder_two
    lobattoIIIC2Tableau_hasStageOrder_one lobattoIIIC2Tableau_satisfiesRKCQAssumption
    lobattoIIIC2Tableau_isAStable hsa
    (fun _ hy ↦ lobattoIIIC2Tableau_norm_stabilityFunction_imag_lt hy)
    lobattoIIIC2Tableau_nodes_mem_Icc hα hR0 hR1 hT_end hr'

/-- **Theorem 3.1 specialized to 2-stage Lobatto IIIC (`p = 2, q = 1`) for fractional derivatives**:
yields convergence order `min(2, 2 - α)` at the right-endpoint stage (`i = 1`, `c_1 = 1`) for
`n - 1 ≤ α < n`. -/
theorem lobattoIIIC2_leftFracDeriv_convergence {r n : ℕ}
    {α R T_end : ℝ} (hα_lo : (n : ℝ) - 1 ≤ α) (hα_hi : α < (n : ℝ))
    (hR0 : 0 < R) (hR1 : R < 1) (hT_end : 0 < T_end)
    (hr : max ((2 : ℝ) + α + 1) (2 : ℝ) < (r : ℝ)) :
    ∃ hbar : ℝ, 0 < hbar ∧ ∃ C : ℝ, 0 < C ∧
      ∀ {f : ℝ → ℝ}, ContDiffOn ℝ (r + 1) f (Set.Icc 0 T_end) →
        (∀ j < r, iteratedDerivWithin j f (Set.Icc 0 T_end) 0 = 0) →
        ∀ h ∈ Set.Ioc 0 hbar, ∀ k : ℕ, ((k : ℝ) + 1) * h < T_end →
          |leftFracDeriv n α f (((k : ℝ) + 1) * h) -
              rkcqRetarded (rkcqFracWeightReal lobattoIIIC2Tableau (-α) R h)
                (fun m j ↦ f ((m : ℝ) * h + lobattoIIIC2Tableau.nodes j * h)) k 1| ≤
            C * h ^ min (2 : ℝ) (2 - α) *
              (|iteratedDerivWithin r f (Set.Icc 0 T_end) 0| +
                ∫ τ in (0 : ℝ)..(((k : ℝ) + 1) * h),
                  |iteratedDerivWithin (r + 1) f (Set.Icc 0 T_end) τ|) := by
  have hsa : lobattoIIIC2Tableau.matrix 1 = lobattoIIIC2Tableau.weights := by
    rw [lobattoIIIC2Tableau_def, ButcherTableau.lobattoIIIC2Tableau_def]
    ext j; fin_cases j <;> rfl
  have hr' : max ((2 : ℝ) + α + 1) (max (2 : ℝ) (((1 : ℕ) : ℝ) + 1)) < (r : ℝ) := by
    rw [show max (2 : ℝ) (((1 : ℕ) : ℝ) + 1) = 2 by norm_num]
    exact hr
  have hmin : min ((2 : ℕ) : ℝ) (((1 : ℕ) : ℝ) + 1 - α) = min (2 : ℝ) (2 - α) := by norm_num
  simpa only [hmin] using rkcq_leftFracDeriv_convergence_of_stifflyAccurate lobattoIIIC2Tableau
    (by omega) (by omega) (by omega) lobattoIIIC2Tableau_isOrder_two
    lobattoIIIC2Tableau_hasStageOrder_one lobattoIIIC2Tableau_satisfiesRKCQAssumption
    lobattoIIIC2Tableau_isAStable hsa
    (fun _ hy ↦ lobattoIIIC2Tableau_norm_stabilityFunction_imag_lt hy)
    lobattoIIIC2Tableau_nodes_mem_Icc hα_lo hα_hi hR0 hR1 hT_end hr'

/-- **Theorem 3.1 specialized to 3-stage Lobatto IIIC (`p = 4, q = 2`) for fractional integrals**:
yields convergence order `min(4, 3 + α)` at the right-endpoint stage (`i = 2`, `c_2 = 1`) for
`α > 0`. -/
theorem lobattoIIIC3_leftFracIntegral_convergence {r : ℕ}
    {α R T_end : ℝ} (hα : 0 < α) (hR0 : 0 < R) (hR1 : R < 1) (hT_end : 0 < T_end)
    (hr : max ((4 : ℝ) - α + 1) (4 : ℝ) < (r : ℝ)) :
    ∃ hbar : ℝ, 0 < hbar ∧ ∃ C : ℝ, 0 < C ∧
      ∀ {f : ℝ → ℝ}, ContDiffOn ℝ (r + 1) f (Set.Icc 0 T_end) →
        (∀ j < r, iteratedDerivWithin j f (Set.Icc 0 T_end) 0 = 0) →
        ∀ h ∈ Set.Ioc 0 hbar, ∀ k : ℕ, ((k : ℝ) + 1) * h < T_end →
          |leftFracIntegral α f (((k : ℝ) + 1) * h) -
              rkcqRetarded (rkcqFracWeightReal lobattoIIIC3Tableau α R h)
                (fun m j ↦ f ((m : ℝ) * h + lobattoIIIC3Tableau.nodes j * h)) k 2| ≤
            C * h ^ min (4 : ℝ) (3 + α) *
              (|iteratedDerivWithin r f (Set.Icc 0 T_end) 0| +
                ∫ τ in (0 : ℝ)..(((k : ℝ) + 1) * h),
                  |iteratedDerivWithin (r + 1) f (Set.Icc 0 T_end) τ|) := by
  have hr' : max ((4 : ℝ) - α + 1) (max (4 : ℝ) (((2 : ℕ) : ℝ) + 1)) < (r : ℝ) := by
    rw [show max (4 : ℝ) (((2 : ℕ) : ℝ) + 1) = 4 by norm_num]
    exact hr
  have hmin : min ((4 : ℕ) : ℝ) (((2 : ℕ) : ℝ) + 1 + α) = min (4 : ℝ) (3 + α) := by norm_num
  simpa only [hmin] using rkcq_leftFracIntegral_convergence_of_stifflyAccurate lobattoIIIC3Tableau
    (by omega) (by omega) (by omega) lobattoIIIC3Tableau_isOrder_four
    lobattoIIIC3Tableau_hasStageOrder_two lobattoIIIC3Tableau_satisfiesRKCQAssumption
    lobattoIIIC3Tableau_isAStable lobattoIIIC3Tableau_stifflyAccurate_row
    (fun _ hy ↦ lobattoIIIC3Tableau_norm_stabilityFunction_imag_lt hy)
    lobattoIIIC3Tableau_nodes_mem_Icc hα hR0 hR1 hT_end hr'

/-- **Theorem 3.1 specialized to 3-stage Lobatto IIIC (`p = 4, q = 2`) for fractional derivatives**:
yields convergence order `min(4, 3 - α)` at the right-endpoint stage (`i = 2`, `c_2 = 1`) for
`n - 1 ≤ α < n`. -/
theorem lobattoIIIC3_leftFracDeriv_convergence {r n : ℕ}
    {α R T_end : ℝ} (hα_lo : (n : ℝ) - 1 ≤ α) (hα_hi : α < (n : ℝ))
    (hR0 : 0 < R) (hR1 : R < 1) (hT_end : 0 < T_end)
    (hr : max ((4 : ℝ) + α + 1) (4 : ℝ) < (r : ℝ)) :
    ∃ hbar : ℝ, 0 < hbar ∧ ∃ C : ℝ, 0 < C ∧
      ∀ {f : ℝ → ℝ}, ContDiffOn ℝ (r + 1) f (Set.Icc 0 T_end) →
        (∀ j < r, iteratedDerivWithin j f (Set.Icc 0 T_end) 0 = 0) →
        ∀ h ∈ Set.Ioc 0 hbar, ∀ k : ℕ, ((k : ℝ) + 1) * h < T_end →
          |leftFracDeriv n α f (((k : ℝ) + 1) * h) -
              rkcqRetarded (rkcqFracWeightReal lobattoIIIC3Tableau (-α) R h)
                (fun m j ↦ f ((m : ℝ) * h + lobattoIIIC3Tableau.nodes j * h)) k 2| ≤
            C * h ^ min (4 : ℝ) (3 - α) *
              (|iteratedDerivWithin r f (Set.Icc 0 T_end) 0| +
                ∫ τ in (0 : ℝ)..(((k : ℝ) + 1) * h),
                  |iteratedDerivWithin (r + 1) f (Set.Icc 0 T_end) τ|) := by
  have hr' : max ((4 : ℝ) + α + 1) (max (4 : ℝ) (((2 : ℕ) : ℝ) + 1)) < (r : ℝ) := by
    rw [show max (4 : ℝ) (((2 : ℕ) : ℝ) + 1) = 4 by norm_num]
    exact hr
  have hmin : min ((4 : ℕ) : ℝ) (((2 : ℕ) : ℝ) + 1 - α) = min (4 : ℝ) (3 - α) := by norm_num
  simpa only [hmin] using rkcq_leftFracDeriv_convergence_of_stifflyAccurate lobattoIIIC3Tableau
    (by omega) (by omega) (by omega) lobattoIIIC3Tableau_isOrder_four
    lobattoIIIC3Tableau_hasStageOrder_two lobattoIIIC3Tableau_satisfiesRKCQAssumption
    lobattoIIIC3Tableau_isAStable lobattoIIIC3Tableau_stifflyAccurate_row
    (fun _ hy ↦ lobattoIIIC3Tableau_norm_stabilityFunction_imag_lt hy)
    lobattoIIIC3Tableau_nodes_mem_Icc hα_lo hα_hi hR0 hR1 hT_end hr'

/-- **Theorem 3.1 specialized to 4-stage Lobatto IIIC (`p = 6, q = 3`) for fractional integrals**:
yields convergence order `min(6, 4 + α)` at the right-endpoint stage (`i = 3`, `c_3 = 1`) for
`α > 0`. -/
theorem lobattoIIIC4_leftFracIntegral_convergence {r : ℕ}
    {α R T_end : ℝ} (hα : 0 < α) (hR0 : 0 < R) (hR1 : R < 1) (hT_end : 0 < T_end)
    (hr : max ((6 : ℝ) - α + 1) (6 : ℝ) < (r : ℝ)) :
    ∃ hbar : ℝ, 0 < hbar ∧ ∃ C : ℝ, 0 < C ∧
      ∀ {f : ℝ → ℝ}, ContDiffOn ℝ (r + 1) f (Set.Icc 0 T_end) →
        (∀ j < r, iteratedDerivWithin j f (Set.Icc 0 T_end) 0 = 0) →
        ∀ h ∈ Set.Ioc 0 hbar, ∀ k : ℕ, ((k : ℝ) + 1) * h < T_end →
          |leftFracIntegral α f (((k : ℝ) + 1) * h) -
              rkcqRetarded (rkcqFracWeightReal lobattoIIIC4Tableau α R h)
                (fun m j ↦ f ((m : ℝ) * h + lobattoIIIC4Tableau.nodes j * h)) k 3| ≤
            C * h ^ min (6 : ℝ) (4 + α) *
              (|iteratedDerivWithin r f (Set.Icc 0 T_end) 0| +
                ∫ τ in (0 : ℝ)..(((k : ℝ) + 1) * h),
                  |iteratedDerivWithin (r + 1) f (Set.Icc 0 T_end) τ|) := by
  have hr' : max ((6 : ℝ) - α + 1) (max (6 : ℝ) (((3 : ℕ) : ℝ) + 1)) < (r : ℝ) := by
    rw [show max (6 : ℝ) (((3 : ℕ) : ℝ) + 1) = 6 by norm_num]
    exact hr
  have hmin : min ((6 : ℕ) : ℝ) (((3 : ℕ) : ℝ) + 1 + α) = min (6 : ℝ) (4 + α) := by norm_num
  simpa only [hmin] using rkcq_leftFracIntegral_convergence_of_stifflyAccurate lobattoIIIC4Tableau
    (by omega) (by omega) (by omega) lobattoIIIC4Tableau_isOrder_six
    lobattoIIIC4Tableau_hasStageOrder_three lobattoIIIC4Tableau_satisfiesRKCQAssumption
    lobattoIIIC4Tableau_isAStable lobattoIIIC4Tableau_stifflyAccurate_row
    (fun _ hy ↦ lobattoIIIC4Tableau_norm_stabilityFunction_imag_lt hy)
    lobattoIIIC4Tableau_nodes_mem_Icc hα hR0 hR1 hT_end hr'

/-- **Theorem 3.1 specialized to 4-stage Lobatto IIIC (`p = 6, q = 3`) for fractional derivatives**:
yields convergence order `min(6, 4 - α)` at the right-endpoint stage (`i = 3`, `c_3 = 1`) for
`n - 1 ≤ α < n`. -/
theorem lobattoIIIC4_leftFracDeriv_convergence {r n : ℕ}
    {α R T_end : ℝ} (hα_lo : (n : ℝ) - 1 ≤ α) (hα_hi : α < (n : ℝ))
    (hR0 : 0 < R) (hR1 : R < 1) (hT_end : 0 < T_end)
    (hr : max ((6 : ℝ) + α + 1) (6 : ℝ) < (r : ℝ)) :
    ∃ hbar : ℝ, 0 < hbar ∧ ∃ C : ℝ, 0 < C ∧
      ∀ {f : ℝ → ℝ}, ContDiffOn ℝ (r + 1) f (Set.Icc 0 T_end) →
        (∀ j < r, iteratedDerivWithin j f (Set.Icc 0 T_end) 0 = 0) →
        ∀ h ∈ Set.Ioc 0 hbar, ∀ k : ℕ, ((k : ℝ) + 1) * h < T_end →
          |leftFracDeriv n α f (((k : ℝ) + 1) * h) -
              rkcqRetarded (rkcqFracWeightReal lobattoIIIC4Tableau (-α) R h)
                (fun m j ↦ f ((m : ℝ) * h + lobattoIIIC4Tableau.nodes j * h)) k 3| ≤
            C * h ^ min (6 : ℝ) (4 - α) *
              (|iteratedDerivWithin r f (Set.Icc 0 T_end) 0| +
                ∫ τ in (0 : ℝ)..(((k : ℝ) + 1) * h),
                  |iteratedDerivWithin (r + 1) f (Set.Icc 0 T_end) τ|) := by
  have hr' : max ((6 : ℝ) + α + 1) (max (6 : ℝ) (((3 : ℕ) : ℝ) + 1)) < (r : ℝ) := by
    rw [show max (6 : ℝ) (((3 : ℕ) : ℝ) + 1) = 6 by norm_num]
    exact hr
  have hmin : min ((6 : ℕ) : ℝ) (((3 : ℕ) : ℝ) + 1 - α) = min (6 : ℝ) (4 - α) := by norm_num
  simpa only [hmin] using rkcq_leftFracDeriv_convergence_of_stifflyAccurate lobattoIIIC4Tableau
    (by omega) (by omega) (by omega) lobattoIIIC4Tableau_isOrder_six
    lobattoIIIC4Tableau_hasStageOrder_three lobattoIIIC4Tableau_satisfiesRKCQAssumption
    lobattoIIIC4Tableau_isAStable lobattoIIIC4Tableau_stifflyAccurate_row
    (fun _ hy ↦ lobattoIIIC4Tableau_norm_stabilityFunction_imag_lt hy)
    lobattoIIIC4Tableau_nodes_mem_Icc hα_lo hα_hi hR0 hR1 hT_end hr'

/-! ### 4. Standard-Lean-Axioms Base Case and Sharpness Counterexamples -/

/-- **Unmarked Base Case (standard Lean axioms)**:
for `α = 1` (`K^{(1)}(s) = s⁻¹`), 2-stage Lobatto IIIC RKCQ converges at order `O(h^2)` on all
`C^2([0, T_end])` functions without vanishing initial derivatives or invoking
`banjaiLubichMelenk_rkcq_convergence`. -/
theorem lobattoIIIC2_rkcq_inv_convergence {R T_end : ℝ} (hR0 : 0 < R) (hR1 : R < 1)
    (hT_end : 0 < T_end) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : ℝ → ℝ} {M₁ M₂ : ℝ}, 0 ≤ M₁ → 0 ≤ M₂ →
      ContDiffOn ℝ 2 f (Set.Icc 0 T_end) →
      (∀ τ ∈ Set.Icc 0 T_end, |derivWithin f (Set.Icc 0 T_end) τ| ≤ M₁) →
      (∀ τ ∈ Set.Icc 0 T_end, |iteratedDerivWithin 2 f (Set.Icc 0 T_end) τ| ≤ M₂) →
      ∀ {h : ℝ}, 0 < h → ∀ (k : ℕ) (i : Fin 2),
        ((k : ℝ) + 1) * h ≤ T_end →
        |leftFracIntegral 1 f ((k : ℝ) * h + lobattoIIIC2Tableau.nodes i * h) -
            rkcqRetarded (rkcqFracWeightReal lobattoIIIC2Tableau 1 R h)
              (fun m j ↦ f ((m : ℝ) * h + lobattoIIIC2Tableau.nodes j * h)) k i| ≤
          C * h ^ 2 * (M₁ + M₂) := by
  have hK : fracLaplace 1 = fun w : ℂ ↦ w⁻¹ := fracLaplace_one_eq_inv
  have hU_inv : DifferentiableOn ℂ (fun w : ℂ ↦ w⁻¹) (rightHalfPlaneOpen : Set ℂ) :=
    hK ▸ differentiableOn_fracLaplace_rightHalfPlane 1
  obtain ⟨C, hC_pos, hconv⟩ :=
    NumericalAnalysis.rkcq_inv_convergence_lobattoIIIC2 hR0 hR1 hT_end hU_inv Set.Subset.rfl
  refine ⟨C, hC_pos, fun {f M₁ M₂} hM₁ hM₂ hf hd1 hd2 {h} hh k i hkh ↦ ?_⟩
  have hbound := hconv hM₁ hM₂ hf hd1 hd2 hh k i hkh
  have hdisc :
      NumericalAnalysis.rkcqDiscreteConv lobattoIIIC2Tableau
          (fun w : ℂ ↦ w⁻¹) rightHalfPlaneOpen hU_inv R h f k i =
        rkcqRetarded (rkcqFracWeightReal lobattoIIIC2Tableau 1 R h)
          (fun m j ↦ f ((m : ℝ) * h + lobattoIIIC2Tableau.nodes j * h)) k i := by
    rw [rkcqDiscreteConv_congr_fun lobattoIIIC2Tableau hK.symm hU_inv
        (differentiableOn_fracLaplace_rightHalfPlane 1) R h f k i,
      rkcqDiscreteConv_fracLaplace_eq_rkcqRetarded lobattoIIIC2Tableau 1 R h f k i]
  rw [← leftFracIntegral_of_ne_zero one_ne_zero,
    show ButcherTableau.lobattoIIIC2Tableau = lobattoIIIC2Tableau from rfl] at hbound
  rwa [hdisc] at hbound

/-- **Counterexample to All-Internal-Stages Convergence in Eq. `(32)` (`main_RKCQ.tex:439`,
standard Lean axioms)**: for 3-stage Lobatto IIIC (`p = 4, q = 2`), which satisfies every
hypothesis of Theorem 3.1, and `α = 1` (`μ = -1`, `min(p, q + 1 + α) = 4`), `R = 1 / 2`,
`T_end = 1`, `r = 5`, the internal-stage `i = 0` (`c_0 = 0`) RKCQ error on `f(t) = t^5` at
`t_k^0 = k h = 1 / 2` satisfies `|J^1_- f(t_k^0) - (𝒥^1_- f)_k^0| ≥ (5 / 48) h^3`, refuting the
printed `O(h^4)` bound across arbitrary internal stages `i : Fin 3`. -/
theorem lobattoIIIC3_internal_stage_zero_fails_order_four :
    ¬ (∃ hbar : ℝ, 0 < hbar ∧ ∃ C : ℝ, 0 < C ∧
      ∀ {f : ℝ → ℝ}, ContDiffOn ℝ (5 + 1) f (Set.Icc 0 1) →
        (∀ j < 5, iteratedDerivWithin j f (Set.Icc 0 1) 0 = 0) →
        ∀ h ∈ Set.Ioc 0 hbar, ∀ (k : ℕ) (i : Fin 3),
          0 < (k : ℝ) * h + lobattoIIIC3Tableau.nodes i * h → ((k : ℝ) + 1) * h < 1 →
          |leftFracIntegral 1 f ((k : ℝ) * h + lobattoIIIC3Tableau.nodes i * h) -
              rkcqRetarded (rkcqFracWeightReal lobattoIIIC3Tableau 1 (1 / 2) h)
                (fun m j ↦ f ((m : ℝ) * h + lobattoIIIC3Tableau.nodes j * h)) k i| ≤
            C * h ^ min (4 : ℝ) ((2 : ℝ) + 1 + 1) *
              (|iteratedDerivWithin 5 f (Set.Icc 0 1) 0| +
                ∫ τ in (0 : ℝ)..((k : ℝ) * h + lobattoIIIC3Tableau.nodes i * h),
                  |iteratedDerivWithin (5 + 1) f (Set.Icc 0 1) τ|)) := by
  rintro ⟨hbar, hbar_pos, C, hC_pos, hconv⟩
  let f : ℝ → ℝ := fun t ↦ t ^ 5
  have hf_cd : ContDiffOn ℝ (5 + 1) f (Set.Icc 0 1) :=
    (contDiffOn_id.pow 5 : ContDiffOn ℝ (5 + 1) f (Set.Icc 0 1))
  have hf_smooth : ContDiff ℝ ⊤ f := contDiff_id.pow 5
  have hu01 : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hid_eq : ∀ j : ℕ, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      iteratedDerivWithin j f (Set.Icc 0 1) x = iteratedDeriv j f x := fun j x hx ↦
    iteratedDerivWithin_eq_iteratedDeriv hu01 (hf_smooth.contDiffAt.of_le le_top) hx
  have hf0 : ∀ j < 5, iteratedDerivWithin j f (Set.Icc 0 1) 0 = 0 := by
    intro j hj
    rw [hid_eq j 0 ⟨le_rfl, zero_le_one⟩, iteratedDeriv_pow]
    simp [Nat.sub_ne_zero_of_lt hj]
  have hid5 : iteratedDerivWithin 5 f (Set.Icc 0 1) 0 = 120 := by
    rw [hid_eq 5 0 ⟨le_rfl, zero_le_one⟩, iteratedDeriv_pow]; norm_num
  have hid6 : ∀ τ ∈ Set.Icc (0 : ℝ) 1, iteratedDerivWithin (5 + 1) f (Set.Icc 0 1) τ = 0 := by
    intro τ hτ
    rw [hid_eq 6 τ hτ, iteratedDeriv_pow]; simp
  obtain ⟨k, hk⟩ := exists_nat_gt (max 2 (max (1 / (2 * hbar)) (600 * C)))
  have hk2 : (2 : ℝ) < (k : ℝ) := lt_of_le_of_lt (le_max_left _ _) hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  let h : ℝ := 1 / (2 * (k : ℝ))
  have hh_pos : 0 < h := by positivity
  have hh_hbar : h ≤ hbar := by
    have hk_h : 1 / (2 * hbar) < (k : ℝ) :=
      lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hk
    dsimp only [h]
    rw [div_le_iff₀ (by positivity)]
    have h1 := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * hbar)).mp hk_h
    linarith
  have hkh : (k : ℝ) * h = 1 / 2 := by
    dsimp only [h]; field_simp [hk_pos.ne']
  have hnodes3 : lobattoIIIC3Tableau.nodes 0 = 0 ∧ lobattoIIIC3Tableau.nodes 1 = 1 / 2 ∧
      lobattoIIIC3Tableau.nodes 2 = 1 := ⟨rfl, rfl, rfl⟩
  have hpos_t : 0 < (k : ℝ) * h + lobattoIIIC3Tableau.nodes 0 * h := by
    rw [hnodes3.1, zero_mul, add_zero, hkh]; norm_num
  have hlt_t : ((k : ℝ) + 1) * h < 1 := by
    rw [add_mul, one_mul, hkh]
    have hh_lt : h < 1 / 4 := by
      dsimp only [h]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hb := hconv hf_cd hf0 h ⟨hh_pos, hh_hbar⟩ k 0 hpos_t hlt_t
  rw [hnodes3.1, zero_mul, add_zero, hkh, hid5] at hb
  have hint6 : ∫ τ in (0 : ℝ)..(1 / 2 : ℝ),
      |iteratedDerivWithin (5 + 1) f (Set.Icc 0 1) τ| = 0 := by
    have hcongr : Set.EqOn (fun τ ↦ |iteratedDerivWithin (5 + 1) f (Set.Icc 0 1) τ|)
        (fun _ ↦ (0 : ℝ)) (uIcc (0 : ℝ) (1 / 2)) := fun τ hτ ↦ by
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hτ
      dsimp only
      rw [hid6 τ ⟨hτ.1, by linarith [hτ.2]⟩, abs_zero]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
  rw [hint6, add_zero, abs_of_pos (by norm_num : (0 : ℝ) < 120),
    show min (4 : ℝ) ((2 : ℝ) + 1 + 1) = (4 : ℝ) by norm_num,
    show h ^ (4 : ℝ) = h ^ (4 : ℕ) by exact_mod_cast Real.rpow_natCast h 4] at hb
  have hK : fracLaplace 1 = fun w : ℂ ↦ w⁻¹ := fracLaplace_one_eq_inv
  have hU_inv : DifferentiableOn ℂ (fun w : ℂ ↦ w⁻¹) (rightHalfPlaneOpen : Set ℂ) :=
    hK ▸ differentiableOn_fracLaplace_rightHalfPlane 1
  have hinf3 : ‖lobattoIIIC3Tableau.stabilityAtInfinity‖ < 1 := by
    rw [lobattoIIIC3Tableau_stabilityAtInfinity]; simp
  have hw_eq : ∀ n : ℕ, rkcqFracWeightReal lobattoIIIC3Tableau 1 (1 / 2) h n =
      if n = 0 then h • lobattoIIIC3Tableau.matrix
      else h • Matrix.vecMulVec (fun _ ↦ 1) lobattoIIIC3Tableau.weights := fun n ↦ by
    have hw := NumericalAnalysis.rkcqWeightReal_inv_eq lobattoIIIC3Tableau_stifflyAccurate.1
      lobattoIIIC3Tableau_isAStable hinf3 hU_inv Set.Subset.rfl
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hh_pos n
    rw [rkcqFracWeightReal_def,
      rkcqWeightReal_congr_fun lobattoIIIC3Tableau hK
        (differentiableOn_fracLaplace_rightHalfPlane 1) hU_inv (1 / 2) h n, hw]
  have hret : rkcqRetarded (rkcqFracWeightReal lobattoIIIC3Tableau 1 (1 / 2) h)
      (fun m j ↦ f ((m : ℝ) * h + lobattoIIIC3Tableau.nodes j * h)) k 0 =
      ((h / 6) * (f ((k : ℝ) * h) - 2 * f ((k : ℝ) * h + h / 2) + f ((k : ℝ) * h + h))) +
      ∑ m ∈ Finset.range k,
        (h / 6) * (f ((m : ℝ) * h) + 4 * f ((m : ℝ) * h + h / 2) + f (((m + 1 : ℕ) : ℝ) * h)) := by
    rw [rkcqRetarded_def, Finset.sum_range_succ']
    simp only [smul_eq_mul]
    have h0 : ∑ j : Fin 3, rkcqFracWeightReal lobattoIIIC3Tableau 1 (1 / 2) h 0 0 j *
        f (((k - 0 : ℕ) : ℝ) * h + lobattoIIIC3Tableau.nodes j * h) =
        (h / 6) * (f ((k : ℝ) * h) - 2 * f ((k : ℝ) * h + h / 2) + f ((k : ℝ) * h + h)) := by
      rw [hw_eq 0, Fin.sum_univ_three]
      simp [lobattoIIIC3Tableau_def]
      ring
    have htail : (∑ m ∈ Finset.range k, ∑ j : Fin 3,
          rkcqFracWeightReal lobattoIIIC3Tableau 1 (1 / 2) h (m + 1) 0 j *
            f (((k - (m + 1) : ℕ) : ℝ) * h + lobattoIIIC3Tableau.nodes j * h)) =
        ∑ m ∈ Finset.range k,
          (h / 6) * (f ((m : ℝ) * h) + 4 * f ((m : ℝ) * h + h / 2) +
            f (((m + 1 : ℕ) : ℝ) * h)) := by
      rw [← Finset.sum_range_reflect (fun m ↦ ∑ j : Fin 3,
        rkcqFracWeightReal lobattoIIIC3Tableau 1 (1 / 2) h (m + 1) 0 j *
          f (((k - (m + 1) : ℕ) : ℝ) * h + lobattoIIIC3Tableau.nodes j * h)) k]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmk : m < k := Finset.mem_range.mp hm
      have hidx : k - (k - 1 - m + 1) = m := by omega
      rw [hidx, hw_eq (k - 1 - m + 1), Fin.sum_univ_three]
      have hnext : (m : ℝ) * h + h = ((m + 1 : ℕ) : ℝ) * h := by push_cast; ring
      simp [lobattoIIIC3Tableau_def, hnext]
      ring
    rw [h0, htail, add_comm]
  have hsimp_ge : ((k : ℝ) * h) ^ 6 / 6 ≤
      ∑ m ∈ Finset.range k,
        (h / 6) * (f ((m : ℝ) * h) + 4 * f ((m : ℝ) * h + h / 2) + f (((m + 1 : ℕ) : ℝ) * h)) := by
    have htele : ((k : ℝ) * h) ^ 6 / 6 =
        ∑ m ∈ Finset.range k, ((((m + 1 : ℕ) : ℝ) * h) ^ 6 / 6 - ((m : ℝ) * h) ^ 6 / 6) := by
      rw [Finset.sum_range_sub (fun m ↦ ((m : ℝ) * h) ^ 6 / 6) k]; simp
    rw [htele]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    have hm_nn : 0 ≤ (m : ℝ) * h := by positivity
    have hnext : ((m + 1 : ℕ) : ℝ) * h = (m : ℝ) * h + h := by push_cast; ring
    rw [hnext]
    have hdiff : (h / 6) * (f ((m : ℝ) * h) + 4 * f ((m : ℝ) * h + h / 2) + f ((m : ℝ) * h + h)) -
        (((m : ℝ) * h + h) ^ 6 / 6 - ((m : ℝ) * h) ^ 6 / 6) =
        (1 / 48) * (2 * ((m : ℝ) * h) + h) * h ^ 5 := by
      dsimp only [f]; ring
    have hnn : 0 ≤ (1 / 48 : ℝ) * (2 * ((m : ℝ) * h) + h) * h ^ 5 := by positivity
    linarith
  have hterm0_ge : (5 / 48 : ℝ) * h ^ 3 ≤
      (h / 6) * (f ((k : ℝ) * h) - 2 * f ((k : ℝ) * h + h / 2) + f ((k : ℝ) * h + h)) := by
    rw [hkh]
    have hident : (h / 6) * (f (1 / 2) - 2 * f (1 / 2 + h / 2) + f (1 / 2 + h)) =
        (5 / 48) * h ^ 3 + (5 / 16) * h ^ 4 + (35 / 96) * h ^ 5 + (5 / 32) * h ^ 6 := by
      dsimp only [f]; ring
    rw [hident]
    have hextra : 0 ≤ (5 / 16) * h ^ 4 + (35 / 96) * h ^ 5 + (5 / 32) * h ^ 6 := by positivity
    linarith
  have hint_exact : leftFracIntegral 1 f (1 / 2) = (1 / 2 : ℝ) ^ 6 / 6 := by
    rw [leftFracIntegral_of_ne_zero one_ne_zero, riemannLiouvilleIntegral_def, Real.Gamma_one]
    simp only [sub_self, Real.rpow_zero, div_one, one_smul, f]
    rw [MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hd : ∀ τ ∈ uIcc (0 : ℝ) (1 / 2), HasDerivAt (fun x : ℝ ↦ x ^ 6 / 6) (τ ^ 5) τ :=
      fun τ _ ↦ ((hasDerivAt_pow 6 τ).div_const 6).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_id.pow 5).intervalIntegrable 0 _)]
    norm_num
  have hdiff_ge : (5 / 48 : ℝ) * h ^ 3 ≤
      rkcqRetarded (rkcqFracWeightReal lobattoIIIC3Tableau 1 (1 / 2) h)
        (fun m j ↦ f ((m : ℝ) * h + lobattoIIIC3Tableau.nodes j * h)) k 0 -
      leftFracIntegral 1 f (1 / 2) := by
    rw [hret, hint_exact, ← hkh]
    linarith
  have habs_ge : (5 / 48 : ℝ) * h ^ 3 ≤
      |leftFracIntegral 1 f (1 / 2) -
        rkcqRetarded (rkcqFracWeightReal lobattoIIIC3Tableau 1 (1 / 2) h)
          (fun m j ↦ f ((m : ℝ) * h + lobattoIIIC3Tableau.nodes j * h)) k 0| := by
    rw [abs_sub_comm, abs_of_nonneg (le_trans (by positivity) hdiff_ge)]
    exact hdiff_ge
  have hle : (5 / 48 : ℝ) * h ^ 3 ≤ C * h ^ 4 * 120 := le_trans habs_ge hb
  have hcancel : (5 / 48 : ℝ) ≤ 120 * C * h := by
    have h3 : 0 < h ^ 3 := pow_pos hh_pos 3
    nlinarith [show h ^ 4 = h ^ 3 * h by ring]
  have hk_C : 600 * C < (k : ℝ) :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hk
  have hch : 120 * C * h < 5 / 48 := by
    dsimp only [h]
    rw [show 120 * C * (1 / (2 * (k : ℝ))) = 60 * C / (k : ℝ) by ring,
      div_lt_iff₀ hk_pos]
    linarith
  linarith

/-- **Sharpness of Initial-Value Vanishing (standard Lean axioms)**:
omitting `f^{(j)}(0) = 0` (`j < r`) invalidates Theorem 3.1 even for Backward Euler (`p = 1`,
`q = 1`, `R(∞) = 0`), `K(s) = s` (`μ = 1`), and constant `f ≡ 1`. -/
theorem rkcq_convergence_requires_initial_vanishing :
    let T := backwardEulerTableau
    let U : TopologicalSpace.Opens ℂ :=
      ⟨{w : ℂ | (1 : ℝ) < w.re}, isOpen_lt continuous_const Complex.continuous_re⟩
    1 ≤ (1 : ℕ) ∧ 1 ≤ (1 : ℕ) ∧ (1 : ℕ) ≤ 1 ∧ T.IsOrder 1 ∧ T.HasStageOrder 1 ∧
      IsUnit T.matrix.det ∧ T.IsAStable ∧ ‖T.stabilityAtInfinity‖ < 1 ∧
      (∀ y : ℝ, y ≠ 0 → ‖T.stabilityFunction (Complex.I * y)‖ < 1) ∧
      (∀ j : Fin 1, T.nodes j ∈ Set.Icc (0 : ℝ) 1) ∧
      (0 : ℝ) < 1 ∧ (1 : ℝ) < 2 ∧ (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧
      DifferentiableOn ℂ (id : ℂ → ℂ) (U : Set ℂ) ∧
      (∀ w : ℂ, (1 : ℝ) < w.re → (id (star w) : ℂ) = star (id w)) ∧
      (0 : ℝ) ≤ 1 ∧ (∀ w : ℂ, (1 : ℝ) < w.re → ‖(id w : ℂ)‖ ≤ 1 * ‖w‖ ^ (1 : ℝ)) ∧
      max ((1 : ℝ) + 1 + 1) (max (1 : ℝ) ((1 : ℝ) + 1)) < (4 : ℝ) ∧
      (1 : ℝ) + 2 ≤ (3 : ℝ) ∧ 3 ≤ 4 ∧
      ¬ (∃ hbar : ℝ, 0 < hbar ∧ ∃ C : ℝ, 0 < C ∧
        ∀ {f : ℝ → ℝ}, ContDiffOn ℝ (4 + 1) f (Set.Icc 0 1) →
          ∀ h ∈ Set.Ioc 0 hbar, ∀ k : ℕ, ((k : ℝ) + 1) * h < 1 →
            |NumericalAnalysis.continuousOpConv id 2 3 f (((k : ℝ) + 1) * h) -
                NumericalAnalysis.rkcqStepEndpoint T id U differentiableOn_id (1 / 2) h f k| ≤
              C * h ^ min (1 : ℝ) ((1 : ℝ) + 1 - 1) *
                (|iteratedDerivWithin 4 f (Set.Icc 0 1) 0| +
                  ∫ τ in (0 : ℝ)..(((k : ℝ) + 1) * h),
                    |iteratedDerivWithin (4 + 1) f (Set.Icc 0 1) τ|)) :=
  NumericalAnalysis.not_rkcq_convergence_without_initial_vanishing

/-- **Sharpness of Strict Stability at Infinity (standard Lean axioms)**:
omitting `‖R(∞)‖ < 1` invalidates Theorem 3.1 even for an `A`-stable, order-`1`, stage-order-`1`
method with `‖R(i y)‖ < 1` for all `y ≠ 0` and `R(∞) = 1`. -/
theorem rkcq_convergence_requires_strict_infinity_stability :
    let T : ButcherTableau 2 :=
      { matrix := !![1 / 2, -1 / 2; 1 / 2, 1 / 2], weights := ![0, 1], nodes := ![0, 1] }
    let U : TopologicalSpace.Opens ℂ :=
      ⟨{w : ℂ | (1 : ℝ) < w.re}, isOpen_lt continuous_const Complex.continuous_re⟩
    let K : ℂ → ℂ := fun w ↦ w ^ 2
    have hK : DifferentiableOn ℂ K (U : Set ℂ) := differentiableOn_pow 2
    1 ≤ (1 : ℕ) ∧ 1 ≤ (1 : ℕ) ∧ (1 : ℕ) ≤ 1 ∧ T.IsOrder 1 ∧ T.HasStageOrder 1 ∧
      IsUnit T.matrix.det ∧ T.IsAStable ∧
      (∀ y : ℝ, y ≠ 0 → ‖T.stabilityFunction (Complex.I * y)‖ < 1) ∧
      (∀ j : Fin 2, T.nodes j ∈ Set.Icc (0 : ℝ) 1) ∧
      (0 : ℝ) < 1 ∧ (1 : ℝ) < 2 ∧ (0 : ℝ) < 1 / 4 ∧ (1 / 4 : ℝ) < 1 ∧ (0 : ℝ) < 2 ∧
      (∀ w : ℂ, (1 : ℝ) < w.re → K (star w) = star (K w)) ∧
      (0 : ℝ) ≤ 1 ∧ (∀ w : ℂ, (1 : ℝ) < w.re → ‖K w‖ ≤ 1 * ‖w‖ ^ (2 : ℝ)) ∧
      max ((1 : ℝ) + 2 + 1) (max (1 : ℝ) ((1 : ℝ) + 1)) < (5 : ℝ) ∧
      (2 : ℝ) + 2 ≤ (4 : ℝ) ∧ 4 ≤ 5 ∧
      ¬ (∃ hbar : ℝ, 0 < hbar ∧ ∃ C : ℝ, 0 < C ∧
        ∀ {f : ℝ → ℝ}, ContDiffOn ℝ (5 + 1) f (Set.Icc 0 2) →
          (∀ j < 5, iteratedDerivWithin j f (Set.Icc 0 2) 0 = 0) →
          ∀ h ∈ Set.Ioc 0 hbar, ∀ k : ℕ, ((k : ℝ) + 1) * h < 2 →
            |NumericalAnalysis.continuousOpConv K 2 4 f (((k : ℝ) + 1) * h) -
                NumericalAnalysis.rkcqStepEndpoint T K U hK (1 / 4) h f k| ≤
              C * h ^ min (1 : ℝ) ((1 : ℝ) + 1 - 2) *
                (|iteratedDerivWithin 5 f (Set.Icc 0 2) 0| +
                  ∫ τ in (0 : ℝ)..(((k : ℝ) + 1) * h),
                    |iteratedDerivWithin (5 + 1) f (Set.Icc 0 2) τ|)) :=
  NumericalAnalysis.not_rkcq_convergence_without_strict_infinity_stability

/-- **Assumption 3.1 Separation for Implicit Midpoint (standard Lean axioms)**:
the 1-stage implicit midpoint rule satisfies Assumption 3.1 (`\label{assumption}`), yet has
`R(∞) = -1` (so `¬ ‖R(∞)‖ < 1`) and `‖R(i y)‖ = 1` for all `y : ℝ` (so `¬ ∀ y ≠ 0, ‖R(i y)‖ < 1`),
confirming that Assumption 3.1 alone does not imply the strict stability hypotheses of Theorem 3.1.
-/
theorem implicitMidpoint_satisfiesRKCQAssumption_but_fails_strict_stability :
    SatisfiesRKCQAssumption implicitMidpointTableau ∧
      implicitMidpointTableau.stabilityAtInfinity = -1 ∧
      ¬ (‖implicitMidpointTableau.stabilityAtInfinity‖ < 1) ∧
      ¬ (∀ y : ℝ, y ≠ 0 → ‖implicitMidpointTableau.stabilityFunction (Complex.I * y)‖ < 1) := by
  have hAinv : implicitMidpointTableau.matrix⁻¹ = !![(2 : ℝ)] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i; fin_cases j
    simp [Matrix.mul_apply, implicitMidpointTableau_matrix_apply]
  have hinf : implicitMidpointTableau.stabilityAtInfinity = -1 := by
    rw [ButcherTableau.stabilityAtInfinity_def, hAinv]
    simp [dotProduct, Matrix.mulVec, implicitMidpointTableau_weights_apply]
    norm_num
  refine ⟨implicitMidpointTableau_satisfiesRKCQAssumption, hinf, ?_, ?_⟩
  · rw [hinf]
    norm_num
  · intro himag
    have h1 := himag 1 one_ne_zero
    rw [norm_implicitMidpointTableau_stabilityFunction_imag 1] at h1
    exact lt_irrefl 1 h1

end

end Papers.arxiv_2510_11082
