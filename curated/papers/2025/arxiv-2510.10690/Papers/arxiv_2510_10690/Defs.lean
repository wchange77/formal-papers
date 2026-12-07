module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdurakhmon Sadiev, Peter Richtárik, Ilyas
   Fatkhullin, "Second-order Optimization under Heavy-Tailed Noise: Hessian Clipping and Sample
   Complexity Limits", arXiv:2510.10690v1, https://arxiv.org/abs/2510.10690v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.FisherInformation.Multivariate.LinearTilt
public import PaperLib.Optimization.HighOrder.Taylor
public import PaperLib.Optimization.SecondOrder.SecondOrderStationarity
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Notation
public import TauCeti.Analysis.Calculus.Morse.Linearization
public import TauCeti.Probability.Distributions.Uniform.Basic

import TauCeti.Analysis.Calculus.Gradient

/-!
# Definitions, Standing Assumptions, and Algorithms for `arXiv:2510.10690`

Canonical-carrier definitions of the standing optimization assumptions, oracle and zero-respecting
algorithm classes, radial clipping wrapper, vector normalization, and the two second-order
stochastic optimization algorithms (`NSGDHess` and `Clip NSGDHess`) from:

* Abdurakhmon Sadiev, Peter Richtárik, and Ilyas Fatkhullin,
  *Second-order Optimization under Heavy-Tailed Noise: Hessian Clipping and Sample Complexity
  Limits*, `arXiv:2510.10690`.

## Main declarations

- **Standing assumptions** (`main.tex:372-392`):
  `IsLowerBoundedBy`, `HasLipschitzGradObj`, `HasGradBoundedCentralMoment`,
  `HasHessBoundedCentralMoment`.
- **Function and oracle classes** (`main.tex:406-445`):
  `InSmoothClass`, `StochasticHighOrderOracle`, `InOracleClass`, `HasZeroRespectingIterates`.
- **Clipping and normalization** (`main.tex:505, 511, 558`):
  `clipVec` (delegating to `InformationTheory.ballClip`), `normalizeVec`.
- **Algorithms** (`main.tex:500-515, 562-577`):
  `nsgdHessStep`, `nsgdHessIterates`, `nsgdHessMomentum`,
  `clipNsgdHessStep`, `clipNsgdHessIterates`, `clipNsgdHessMomentum`.

## Source correspondence

- Assumption `\label{assum:lower_bounded}` (`main.tex:372-374`): `IsLowerBoundedBy`.
- Assumption `\label{assum:l_smooth}` (`main.tex:376-378`): `HasLipschitzGradObj`.
- Assumption `\label{ass:p_BCM}` (`main.tex:380-385`): `HasGradBoundedCentralMoment`.
- Assumption `\label{ass:p_BCM_hess}` (`main.tex:387-392`): `HasHessBoundedCentralMoment`.
- Section `\label{sec:lower_bounds}` (`main.tex:406-445`):
  `InSmoothClass`, `StochasticHighOrderOracle`, `InOracleClass`, `HasZeroRespectingIterates`.
- Algorithm `\label{alg:NSGD_SOM}` (`main.tex:500-515`):
  `normalizeVec`, `nsgdHessIterates`, `nsgdHessMomentum`.
- Equation `\label{eq:clipping_def}` (`main.tex:558`): `clipVec`.
- Algorithm `\label{alg:NSGD_SOM_clipped}` (`main.tex:562-577`):
  `clipNsgdHessIterates`, `clipNsgdHessMomentum`.

## Implementation notes

- For `v = 0`, normalized updates `g_t / ‖g_t‖` are interpreted via `normalizeVec v := (‖v‖⁻¹) • v`,
  so a zero momentum vector induces zero displacement (`‖normalizeVec v‖ ≤ 1`).
- For `v = 0`, Equation `\label{eq:clipping_def}` is extended continuously by `clipVec R 0 = 0`,
  matching `InformationTheory.ballClip`.

-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

namespace Papers.arxiv_2510_10690

/-! ### Standing Assumptions -/

section LowerBounded

variable {E : Type*}

/-- Standing lower boundedness: `F` is bounded below by `F_star`
everywhere on `E`. -/
def IsLowerBoundedBy (F : E → ℝ) (F_star : ℝ) : Prop :=
  ∀ x : E, F_star ≤ F x

lemma isLowerBoundedBy_def (F : E → ℝ) (F_star : ℝ) :
    IsLowerBoundedBy F F_star = ∀ x : E, F_star ≤ F x := rfl

@[simp, grind =]
theorem isLowerBoundedBy_iff {F : E → ℝ} {F_star : ℝ} :
    IsLowerBoundedBy F F_star ↔ ∀ x : E, F_star ≤ F x := Iff.rfl

end LowerBounded

section StandingAssumptions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Standing `L`-smoothness: `F` is differentiable on `E` and has
`L`-Lipschitz gradient `∇ F`, delegated to canonical `TauCeti.HasLipschitzGrad`. -/
def HasLipschitzGradObj (L : ℝ) (F : E → ℝ) : Prop :=
  TauCeti.HasLipschitzGrad L F (gradient F)

lemma hasLipschitzGradObj_def (L : ℝ) (F : E → ℝ) :
    HasLipschitzGradObj L F = TauCeti.HasLipschitzGrad L F (gradient F) := rfl

@[simp, grind =]
theorem hasLipschitzGradObj_iff {L : ℝ} {F : E → ℝ} :
    HasLipschitzGradObj L F ↔ TauCeti.HasLipschitzGrad L F (gradient F) := Iff.rfl

/-- Standing `L`-smoothness implies nonnegativity of `L`. -/
theorem HasLipschitzGradObj.nonneg {L : ℝ} {F : E → ℝ} (hF : HasLipschitzGradObj L F) : 0 ≤ L :=
  TauCeti.HasLipschitzGrad.nonneg hF

/-- Standing `L`-smoothness implies global differentiability of `F`. -/
theorem HasLipschitzGradObj.differentiable {L : ℝ} {F : E → ℝ} (hF : HasLipschitzGradObj L F) :
    Differentiable ℝ F :=
  PaperLib.Optimization.HasLipschitzGrad.differentiable hF

/-- Standing `L`-smoothness implies `‖∇ F x - ∇ F y‖ ≤ L * ‖x - y‖`. -/
theorem HasLipschitzGradObj.lipschitz {L : ℝ} {F : E → ℝ} (hF : HasLipschitzGradObj L F)
    (x y : E) : ‖gradient F x - gradient F y‖ ≤ L * ‖x - y‖ :=
  TauCeti.HasLipschitzGrad.lipschitz hF x y

/-- Smooth descent quadratic upper bound for `HasLipschitzGradObj`. -/
theorem HasLipschitzGradObj.apply_le {L : ℝ} {F : E → ℝ} (hF : HasLipschitzGradObj L F)
    (x y : E) : F y ≤ F x + ⟪gradient F x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2 :=
  TauCeti.HasLipschitzGrad.apply_le_add_inner_add_div_norm_sq hF x y

/-- Self-bounding gradient inequality `‖∇ F x‖ ^ 2 ≤ 2 * L * (F x - F_star)` for a lower-bounded
`L`-smooth objective. -/
theorem HasLipschitzGradObj.norm_grad_sq_le {L F_star : ℝ} {F : E → ℝ}
    (hF : HasLipschitzGradObj L F) (hlow : IsLowerBoundedBy F F_star) (x : E) :
    ‖gradient F x‖ ^ 2 ≤ 2 * L * (F x - F_star) :=
  PaperLib.Optimization.HasLipschitzGrad.norm_grad_sq_le_two_mul_sub hF hlow x

/-- Operator-norm bound on `TauCeti.hessianOperator F x` under `L`-smoothness. -/
theorem HasLipschitzGradObj.norm_hessianOperator_le {L : ℝ} {F : E → ℝ}
    (hF : HasLipschitzGradObj L F) (x : E) : ‖TauCeti.hessianOperator F x‖ ≤ L :=
  PaperLib.Optimization.HasLipschitzGrad.norm_hessianOperator_le hF x

end StandingAssumptions

section StochasticMoments

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

/-- Stochastic gradient `p`-th bounded central moment condition:
for a probability distribution `μ` over oracle randomness `ξ`, `gradF x ξ` is integrable,
unbiased (`𝔼[gradF x ξ] = ∇ F x`), and satisfies `𝔼[‖gradF x ξ - ∇ F x‖ ^ p] ≤ σ ^ p`. -/
def HasGradBoundedCentralMoment (F : E → ℝ) (gradF : E → Ω → E) (μ : Measure Ω)
    (p σ : ℝ) : Prop :=
  1 < p ∧ p ≤ 2 ∧ 0 < σ ∧ IsProbabilityMeasure μ ∧
    ∀ x : E,
      Integrable (gradF x) μ ∧
      (∫ ξ, gradF x ξ ∂μ = gradient F x) ∧
      Integrable (fun ξ ↦ ‖gradF x ξ - gradient F x‖ ^ p) μ ∧
      ∫ ξ, ‖gradF x ξ - gradient F x‖ ^ p ∂μ ≤ σ ^ p

lemma hasGradBoundedCentralMoment_def (F : E → ℝ) (gradF : E → Ω → E) (μ : Measure Ω)
    (p σ : ℝ) :
    HasGradBoundedCentralMoment F gradF μ p σ =
      (1 < p ∧ p ≤ 2 ∧ 0 < σ ∧ IsProbabilityMeasure μ ∧
        ∀ x : E,
          Integrable (gradF x) μ ∧
          (∫ ξ, gradF x ξ ∂μ = gradient F x) ∧
          Integrable (fun ξ ↦ ‖gradF x ξ - gradient F x‖ ^ p) μ ∧
          ∫ ξ, ‖gradF x ξ - gradient F x‖ ^ p ∂μ ≤ σ ^ p) := rfl

@[simp, grind =]
theorem hasGradBoundedCentralMoment_iff {F : E → ℝ} {gradF : E → Ω → E} {μ : Measure Ω}
    {p σ : ℝ} :
    HasGradBoundedCentralMoment F gradF μ p σ ↔
      1 < p ∧ p ≤ 2 ∧ 0 < σ ∧ IsProbabilityMeasure μ ∧
        ∀ x : E,
          Integrable (gradF x) μ ∧
          (∫ ξ, gradF x ξ ∂μ = gradient F x) ∧
          Integrable (fun ξ ↦ ‖gradF x ξ - gradient F x‖ ^ p) μ ∧
          ∫ ξ, ‖gradF x ξ - gradient F x‖ ^ p ∂μ ≤ σ ^ p := Iff.rfl

/-- Stochastic Hessian `p`-th bounded central moment condition:
`F` is twice differentiable, the stochastic Hessian operator `hessF x ξ : E →L[ℝ] E` is
unbiased (`𝔼[hessF x ξ] = TauCeti.hessianOperator F x`), and satisfies
`𝔼[‖hessF x ξ - TauCeti.hessianOperator F x‖ ^ p] ≤ σ_h ^ p`. -/
def HasHessBoundedCentralMoment (F : E → ℝ) (hessF : E → Ω → E →L[ℝ] E) (μ : Measure Ω)
    (p σ_h : ℝ) : Prop :=
  1 < p ∧ p ≤ 2 ∧ 0 < σ_h ∧ IsProbabilityMeasure μ ∧
    Differentiable ℝ F ∧ Differentiable ℝ (gradient F) ∧
    ∀ x : E,
      Integrable (hessF x) μ ∧
      (∫ ξ, hessF x ξ ∂μ = TauCeti.hessianOperator F x) ∧
      Integrable (fun ξ ↦ ‖hessF x ξ - TauCeti.hessianOperator F x‖ ^ p) μ ∧
      ∫ ξ, ‖hessF x ξ - TauCeti.hessianOperator F x‖ ^ p ∂μ ≤ σ_h ^ p

lemma hasHessBoundedCentralMoment_def (F : E → ℝ) (hessF : E → Ω → E →L[ℝ] E) (μ : Measure Ω)
    (p σ_h : ℝ) :
    HasHessBoundedCentralMoment F hessF μ p σ_h =
      (1 < p ∧ p ≤ 2 ∧ 0 < σ_h ∧ IsProbabilityMeasure μ ∧
        Differentiable ℝ F ∧ Differentiable ℝ (gradient F) ∧
        ∀ x : E,
          Integrable (hessF x) μ ∧
          (∫ ξ, hessF x ξ ∂μ = TauCeti.hessianOperator F x) ∧
          Integrable (fun ξ ↦ ‖hessF x ξ - TauCeti.hessianOperator F x‖ ^ p) μ ∧
          ∫ ξ, ‖hessF x ξ - TauCeti.hessianOperator F x‖ ^ p ∂μ ≤ σ_h ^ p) := rfl

@[simp, grind =]
theorem hasHessBoundedCentralMoment_iff {F : E → ℝ} {hessF : E → Ω → E →L[ℝ] E} {μ : Measure Ω}
    {p σ_h : ℝ} :
    HasHessBoundedCentralMoment F hessF μ p σ_h ↔
      1 < p ∧ p ≤ 2 ∧ 0 < σ_h ∧ IsProbabilityMeasure μ ∧
        Differentiable ℝ F ∧ Differentiable ℝ (gradient F) ∧
        ∀ x : E,
          Integrable (hessF x) μ ∧
          (∫ ξ, hessF x ξ ∂μ = TauCeti.hessianOperator F x) ∧
          Integrable (fun ξ ↦ ‖hessF x ξ - TauCeti.hessianOperator F x‖ ^ p) μ ∧
          ∫ ξ, ‖hessF x ξ - TauCeti.hessianOperator F x‖ ^ p ∂μ ≤ σ_h ^ p := Iff.rfl

end StochasticMoments

/-! ### Function, Oracle, and Algorithm Classes for Lower Bounds -/

section LowerBoundClasses

/-- Function class `ℱ(Δ, L_{1:q})` (`main.tex:406-410`): `q`-times continuously differentiable
functions `F : EuclideanSpace ℝ (Fin d) → ℝ` with `F 0 - F_star ≤ Δ` (and `∀ x, F_star ≤ F x`)
and `L_r`-Lipschitz `r`-th iterated Fréchet derivative for every `r ∈ {1, ..., q}`. -/
def InSmoothClass {d : ℕ} (q : ℕ) (Δ : ℝ) (L_seq : Fin q → ℝ) (F_star : ℝ)
    (F : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ContDiff ℝ q F ∧
    IsLowerBoundedBy F F_star ∧
    F 0 - F_star ≤ Δ ∧
    ∀ r : Fin q, Optimization.HasLipschitzIteratedFDeriv F (r.val + 1) (L_seq r)

lemma inSmoothClass_def {d : ℕ} (q : ℕ) (Δ : ℝ) (L_seq : Fin q → ℝ) (F_star : ℝ)
    (F : EuclideanSpace ℝ (Fin d) → ℝ) :
    InSmoothClass q Δ L_seq F_star F =
      (ContDiff ℝ q F ∧
        IsLowerBoundedBy F F_star ∧
        F 0 - F_star ≤ Δ ∧
        ∀ r : Fin q, Optimization.HasLipschitzIteratedFDeriv F (r.val + 1) (L_seq r)) := rfl

@[simp, grind =]
theorem inSmoothClass_iff {d : ℕ} {q : ℕ} {Δ : ℝ} {L_seq : Fin q → ℝ} {F_star : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} :
    InSmoothClass q Δ L_seq F_star F ↔
      ContDiff ℝ q F ∧
        IsLowerBoundedBy F F_star ∧
        F 0 - F_star ≤ Δ ∧
        ∀ r : Fin q, Optimization.HasLipschitzIteratedFDeriv F (r.val + 1) (L_seq r) := Iff.rfl

/-- Stochastic `q`-th order oracle (`main.tex:427-436`) returning zeroth-order value estimates and
`r`-th order symmetric multilinear derivative estimators for `r ∈ {1, ..., q}`. -/
structure StochasticHighOrderOracle (d q : ℕ) (Ξ : Type*) where
  /-- Stochastic function value estimator `f(x, ξ)`. -/
  val : EuclideanSpace ℝ (Fin d) → Ξ → ℝ
  /-- Stochastic `(r.val + 1)`-th derivative estimator `∇^{r+1} f(x, ξ)`. -/
  deriv : (r : Fin q) → EuclideanSpace ℝ (Fin d) → Ξ →
    ContinuousMultilinearMap ℝ (fun _ : Fin (r.val + 1) ↦ EuclideanSpace ℝ (Fin d)) ℝ

/-- Oracle class `𝒪_q(F, σ_{1:q})` (`main.tex:432-436`): unbiased zeroth and higher-order
estimators satisfying the `p`-th central moment bound `𝔼[‖∇^r f(x, ξ) - D^r F(x)‖ ^ p] ≤ σ_r ^ p`
for every `r ∈ {1, ..., q}` and every `x`. -/
def InOracleClass {d q : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] (μ : Measure Ξ)
    (F : EuclideanSpace ℝ (Fin d) → ℝ) (p : ℝ) (σ_seq : Fin q → ℝ)
    (O : StochasticHighOrderOracle d q Ξ) : Prop :=
  1 < p ∧ p ≤ 2 ∧ IsProbabilityMeasure μ ∧
    (∀ x, Integrable (O.val x) μ ∧ ∫ ξ, O.val x ξ ∂μ = F x) ∧
    ∀ (r : Fin q) (x : EuclideanSpace ℝ (Fin d)),
      Integrable (O.deriv r x) μ ∧
      (∫ ξ, O.deriv r x ξ ∂μ = iteratedFDeriv ℝ (r.val + 1) F x) ∧
      Integrable (fun ξ ↦ ‖O.deriv r x ξ - iteratedFDeriv ℝ (r.val + 1) F x‖ ^ p) μ ∧
      ∫ ξ, ‖O.deriv r x ξ - iteratedFDeriv ℝ (r.val + 1) F x‖ ^ p ∂μ ≤ (σ_seq r) ^ p

lemma inOracleClass_def {d q : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] (μ : Measure Ξ)
    (F : EuclideanSpace ℝ (Fin d) → ℝ) (p : ℝ) (σ_seq : Fin q → ℝ)
    (O : StochasticHighOrderOracle d q Ξ) :
    InOracleClass μ F p σ_seq O =
      (1 < p ∧ p ≤ 2 ∧ IsProbabilityMeasure μ ∧
        (∀ x, Integrable (O.val x) μ ∧ ∫ ξ, O.val x ξ ∂μ = F x) ∧
        ∀ (r : Fin q) (x : EuclideanSpace ℝ (Fin d)),
          Integrable (O.deriv r x) μ ∧
          (∫ ξ, O.deriv r x ξ ∂μ = iteratedFDeriv ℝ (r.val + 1) F x) ∧
          Integrable (fun ξ ↦ ‖O.deriv r x ξ - iteratedFDeriv ℝ (r.val + 1) F x‖ ^ p) μ ∧
          ∫ ξ, ‖O.deriv r x ξ - iteratedFDeriv ℝ (r.val + 1) F x‖ ^ p ∂μ ≤ (σ_seq r) ^ p) :=
  rfl

@[simp, grind =]
theorem inOracleClass_iff {d q : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] {μ : Measure Ξ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {p : ℝ} {σ_seq : Fin q → ℝ}
    {O : StochasticHighOrderOracle d q Ξ} :
    InOracleClass μ F p σ_seq O ↔
      1 < p ∧ p ≤ 2 ∧ IsProbabilityMeasure μ ∧
        (∀ x, Integrable (O.val x) μ ∧ ∫ ξ, O.val x ξ ∂μ = F x) ∧
        ∀ (r : Fin q) (x : EuclideanSpace ℝ (Fin d)),
          Integrable (O.deriv r x) μ ∧
          (∫ ξ, O.deriv r x ξ ∂μ = iteratedFDeriv ℝ (r.val + 1) F x) ∧
          Integrable (fun ξ ↦ ‖O.deriv r x ξ - iteratedFDeriv ℝ (r.val + 1) F x‖ ^ p) μ ∧
          ∫ ξ, ‖O.deriv r x ξ - iteratedFDeriv ℝ (r.val + 1) F x‖ ^ p ∂μ ≤ (σ_seq r) ^ p :=
  Iff.rfl

/-- Coordinate support of a multilinear tensor `T` in `EuclideanSpace ℝ (Fin d)` (`main.tex:369`):
coordinate `i` belongs to the support iff some slice along coordinate `i` is nonzero. -/
def tensorSliceNonzero {d k : ℕ}
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin d)) ℝ)
    (i : Fin d) : Prop :=
  ∃ m : Fin k → EuclideanSpace ℝ (Fin d), ∃ s : Fin k,
    m s = EuclideanSpace.single i (1 : ℝ) ∧ T m ≠ 0

lemma tensorSliceNonzero_def {d k : ℕ}
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin d)) ℝ)
    (i : Fin d) :
    tensorSliceNonzero T i =
      (∃ m : Fin k → EuclideanSpace ℝ (Fin d), ∃ s : Fin k,
        m s = EuclideanSpace.single i (1 : ℝ) ∧ T m ≠ 0) := rfl

/-- Zero-respecting property (`main.tex:441-445`): with probability `1`, the nonzero coordinates of
every iterate `x t ω` are contained in the union of the coordinate supports of the previously
observed oracle derivatives `O.deriv r (x j ω) (ξ j ω)` (`j < t`). -/
def HasZeroRespectingIterates {Ω Ξ : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {d q : ℕ} (O : StochasticHighOrderOracle d q Ξ)
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (ξ : ℕ → Ω → Ξ) : Prop :=
  ∀ᵐ ω ∂μ, ∀ t : ℕ, ∀ i : Fin d, x t ω i ≠ 0 →
    ∃ j < t, ∃ r : Fin q, tensorSliceNonzero (O.deriv r (x j ω) (ξ j ω)) i

lemma hasZeroRespectingIterates_def {Ω Ξ : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {d q : ℕ} (O : StochasticHighOrderOracle d q Ξ)
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (ξ : ℕ → Ω → Ξ) :
    HasZeroRespectingIterates μ O x ξ =
      (∀ᵐ ω ∂μ, ∀ t : ℕ, ∀ i : Fin d, x t ω i ≠ 0 →
        ∃ j < t, ∃ r : Fin q, tensorSliceNonzero (O.deriv r (x j ω) (ξ j ω)) i) := rfl

end LowerBoundClasses

/-! ### Clipping, Normalization, and Algorithms -/

section Algorithms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Vector clipping operator: delegates directly to
`InformationTheory.ballClip R v`. -/
def clipVec (R : ℝ) (v : E) : E := InformationTheory.ballClip R v

lemma clipVec_def (R : ℝ) (v : E) : clipVec R v = InformationTheory.ballClip R v := rfl

@[simp, grind =]
theorem clipVec_apply (R : ℝ) (v : E) : clipVec R v = InformationTheory.ballClip R v := rfl

/-- Zero-safe vector normalization `v / ‖v‖` (`normalizeVec 0 = 0`). -/
def normalizeVec (v : E) : E := (‖v‖⁻¹) • v

lemma normalizeVec_def (v : E) : normalizeVec v = (‖v‖⁻¹) • v := rfl

@[simp, grind =]
theorem normalizeVec_zero : normalizeVec (0 : E) = 0 := by simp [normalizeVec_def]

/-- Norm of `normalizeVec v` is at most `1` (and equals `1` whenever `v ≠ 0`). -/
theorem norm_normalizeVec_le_one (v : E) : ‖normalizeVec v‖ ≤ 1 := by
  rw [normalizeVec_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v))]
  by_cases hv : ‖v‖ = 0
  · simp [hv]
  · rw [inv_mul_cancel₀ hv]

/-- Exact unit norm `‖normalizeVec v‖ = 1` when `v ≠ 0`. -/
theorem norm_normalizeVec_of_ne_zero {v : E} (hv : v ≠ 0) : ‖normalizeVec v‖ = 1 := by
  rw [normalizeVec_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

/-- Inner product `⟪v, normalizeVec v⟫_ℝ = ‖v‖` in any real inner product space. -/
theorem inner_normalizeVec_right {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (v : F) : ⟪v, normalizeVec v⟫_ℝ = ‖v‖ := by
  by_cases hv : v = 0
  · simp [hv]
  · rw [normalizeVec_def, real_inner_smul_right, real_inner_self_eq_norm_sq, sq,
      ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv), one_mul]

/-- Rescaling property of clipping (`main.tex:594`): for `0 < γ`,
`γ • clipVec lamBar (γ⁻¹ • v) = clipVec (γ * lamBar) v`. -/
theorem smul_clipVec_inv_smul {γ lamBar : ℝ} (hγ : 0 < γ) (v : E) :
    γ • clipVec lamBar (γ⁻¹ • v) = clipVec (γ * lamBar) v := by
  by_cases hv0 : v = 0
  · simp [hv0, clipVec_apply, InformationTheory.ballClip_def]
  · have hnorm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv0
    simp only [clipVec_apply, InformationTheory.ballClip_def, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hγ.le)]
    by_cases hv : ‖v‖ ≤ γ * lamBar
    · have h1 : γ⁻¹ * ‖v‖ ≤ lamBar := by
        rw [inv_mul_eq_div, div_le_iff₀ hγ]
        linarith
      simp only [h1, ↓reduceIte, hv, smul_smul, mul_inv_cancel₀ hγ.ne', one_smul]
    · have h1 : ¬ γ⁻¹ * ‖v‖ ≤ lamBar := by
        rw [inv_mul_eq_div, div_le_iff₀ hγ]
        linarith
      simp only [h1, ↓reduceIte, hv, smul_smul]
      congr 1
      field_simp [hγ.ne', hnorm]

/-- Single recursive momentum step for `NSGDHess` (`\label{alg:NSGD_SOM}` line 7). -/
def nsgdHessMomentumStep {Ξ : Type*} (gradF : E → Ξ → E) (hessF : E → Ξ → E →L[ℝ] E)
    (α : ℝ) (g_prev x_curr x_prev : E) (q : ℝ) (ξ ξ_hat : Ξ) : E :=
  (1 - α) • (g_prev + hessF (q • x_curr + (1 - q) • x_prev) ξ_hat (x_curr - x_prev)) +
    α • gradF x_curr ξ

lemma nsgdHessMomentumStep_def {Ξ : Type*} (gradF : E → Ξ → E) (hessF : E → Ξ → E →L[ℝ] E)
    (α : ℝ) (g_prev x_curr x_prev : E) (q : ℝ) (ξ ξ_hat : Ξ) :
    nsgdHessMomentumStep gradF hessF α g_prev x_curr x_prev q ξ ξ_hat =
      (1 - α) • (g_prev + hessF (q • x_curr + (1 - q) • x_prev) ξ_hat (x_curr - x_prev)) +
        α • gradF x_curr ξ := rfl

/-- Joint iterate and momentum trajectory `(x_t, g_t)` of `NSGDHess`. -/
def nsgdHessTrajectory {Ξ : Type*} (gradF : E → Ξ → E) (hessF : E → Ξ → E →L[ℝ] E)
    (x₀ g₀ : E) (γ α : ℝ) (q : ℕ → ℝ) (ξ ξ_hat : ℕ → Ξ) : ℕ → E × E
  | 0 => (x₀, g₀)
  | 1 => (x₀ - γ • normalizeVec g₀,
      nsgdHessMomentumStep gradF hessF α g₀ (x₀ - γ • normalizeVec g₀) x₀ (q 1) (ξ 1) (ξ_hat 1))
  | t + 2 =>
      let prev := nsgdHessTrajectory gradF hessF x₀ g₀ γ α q ξ ξ_hat (t + 1)
      let x_next := prev.1 - γ • normalizeVec prev.2
      let g_next := nsgdHessMomentumStep gradF hessF α prev.2 x_next prev.1
        (q (t + 2)) (ξ (t + 2)) (ξ_hat (t + 2))
      (x_next, g_next)

/-- Iterate sequence `x_t` of `NSGDHess`. -/
def nsgdHessIterates {Ξ : Type*} (gradF : E → Ξ → E) (hessF : E → Ξ → E →L[ℝ] E)
    (x₀ g₀ : E) (γ α : ℝ) (q : ℕ → ℝ) (ξ ξ_hat : ℕ → Ξ) (t : ℕ) : E :=
  (nsgdHessTrajectory gradF hessF x₀ g₀ γ α q ξ ξ_hat t).1

/-- Momentum sequence `g_t` of `NSGDHess`. -/
def nsgdHessMomentum {Ξ : Type*} (gradF : E → Ξ → E) (hessF : E → Ξ → E →L[ℝ] E)
    (x₀ g₀ : E) (γ α : ℝ) (q : ℕ → ℝ) (ξ ξ_hat : ℕ → Ξ) (t : ℕ) : E :=
  (nsgdHessTrajectory gradF hessF x₀ g₀ γ α q ξ ξ_hat t).2

@[simp, grind =]
theorem nsgdHessIterates_zero {Ξ : Type*} (gradF : E → Ξ → E) (hessF : E → Ξ → E →L[ℝ] E)
    (x₀ g₀ : E) (γ α : ℝ) (q : ℕ → ℝ) (ξ ξ_hat : ℕ → Ξ) :
    nsgdHessIterates gradF hessF x₀ g₀ γ α q ξ ξ_hat 0 = x₀ := rfl

@[simp, grind =]
theorem nsgdHessMomentum_zero {Ξ : Type*} (gradF : E → Ξ → E) (hessF : E → Ξ → E →L[ℝ] E)
    (x₀ g₀ : E) (γ α : ℝ) (q : ℕ → ℝ) (ξ ξ_hat : ℕ → Ξ) :
    nsgdHessMomentum gradF hessF x₀ g₀ γ α q ξ ξ_hat 0 = g₀ := rfl

@[simp, grind =]
theorem nsgdHessIterates_succ {Ξ : Type*} (gradF : E → Ξ → E) (hessF : E → Ξ → E →L[ℝ] E)
    (x₀ g₀ : E) (γ α : ℝ) (q : ℕ → ℝ) (ξ ξ_hat : ℕ → Ξ) (t : ℕ) :
    nsgdHessIterates gradF hessF x₀ g₀ γ α q ξ ξ_hat (t + 1) =
      nsgdHessIterates gradF hessF x₀ g₀ γ α q ξ ξ_hat t -
        γ • normalizeVec (nsgdHessMomentum gradF hessF x₀ g₀ γ α q ξ ξ_hat t) := by
  cases t <;> rfl

@[simp, grind =]
theorem nsgdHessMomentum_succ {Ξ : Type*} (gradF : E → Ξ → E) (hessF : E → Ξ → E →L[ℝ] E)
    (x₀ g₀ : E) (γ α : ℝ) (q : ℕ → ℝ) (ξ ξ_hat : ℕ → Ξ) (t : ℕ) :
    nsgdHessMomentum gradF hessF x₀ g₀ γ α q ξ ξ_hat (t + 1) =
      nsgdHessMomentumStep gradF hessF α
        (nsgdHessMomentum gradF hessF x₀ g₀ γ α q ξ ξ_hat t)
        (nsgdHessIterates gradF hessF x₀ g₀ γ α q ξ ξ_hat (t + 1))
        (nsgdHessIterates gradF hessF x₀ g₀ γ α q ξ ξ_hat t)
        (q (t + 1)) (ξ (t + 1)) (ξ_hat (t + 1)) := by
  cases t <;> rfl

/-- Displacement bound `‖x_{t+1} - x_t‖ ≤ γ` for `NSGDHess`. -/
theorem norm_nsgdHessIterates_sub_le {Ξ : Type*} (gradF : E → Ξ → E) (hessF : E → Ξ → E →L[ℝ] E)
    (x₀ g₀ : E) {γ : ℝ} (hγ : 0 ≤ γ) (α : ℝ) (q : ℕ → ℝ) (ξ ξ_hat : ℕ → Ξ) (t : ℕ) :
    ‖nsgdHessIterates gradF hessF x₀ g₀ γ α q ξ ξ_hat (t + 1) -
        nsgdHessIterates gradF hessF x₀ g₀ γ α q ξ ξ_hat t‖ ≤ γ := by
  rw [nsgdHessIterates_succ, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hγ]
  exact mul_le_of_le_one_right hγ (norm_normalizeVec_le_one _)

/-- Single recursive clipped momentum step for `Clip NSGDHess`
(`\label{alg:NSGD_SOM_clipped}` line 7), using `γ • clipVec lamBarH (γ⁻¹ • HVP)` and
`clipVec lamG grad`. -/
def clipNsgdHessMomentumStep {Ξ : Type*} (gradF : E → Ξ → E) (hessF : E → Ξ → E →L[ℝ] E)
    (γ α lamG lamBarH : ℝ) (g_prev x_curr x_prev : E) (q : ℝ) (ξ ξ_hat : Ξ) : E :=
  (1 - α) •
      (g_prev +
        γ • clipVec lamBarH (γ⁻¹ • hessF (q • x_curr + (1 - q) • x_prev) ξ_hat (x_curr - x_prev))) +
    α • clipVec lamG (gradF x_curr ξ)

lemma clipNsgdHessMomentumStep_def {Ξ : Type*} (gradF : E → Ξ → E) (hessF : E → Ξ → E →L[ℝ] E)
    (γ α lamG lamBarH : ℝ) (g_prev x_curr x_prev : E) (q : ℝ) (ξ ξ_hat : Ξ) :
    clipNsgdHessMomentumStep gradF hessF γ α lamG lamBarH g_prev x_curr x_prev q ξ ξ_hat =
      (1 - α) •
          (g_prev +
            γ • clipVec lamBarH
              (γ⁻¹ • hessF (q • x_curr + (1 - q) • x_prev) ξ_hat (x_curr - x_prev))) +
        α • clipVec lamG (gradF x_curr ξ) := rfl

/-- Equivalently rewriting the Hessian clipping step via `λ_h = γ * lamBarH` (`main.tex:594`). -/
theorem clipNsgdHessMomentumStep_eq {Ξ : Type*} (gradF : E → Ξ → E) (hessF : E → Ξ → E →L[ℝ] E)
    {γ : ℝ} (hγ : 0 < γ) (α lamG lamBarH : ℝ) (g_prev x_curr x_prev : E) (q : ℝ)
    (ξ ξ_hat : Ξ) :
    clipNsgdHessMomentumStep gradF hessF γ α lamG lamBarH g_prev x_curr x_prev q ξ ξ_hat =
      (1 - α) •
          (g_prev +
            clipVec (γ * lamBarH)
              (hessF (q • x_curr + (1 - q) • x_prev) ξ_hat (x_curr - x_prev))) +
        α • clipVec lamG (gradF x_curr ξ) := by
  rw [clipNsgdHessMomentumStep_def, smul_clipVec_inv_smul hγ]

/-- Joint iterate and momentum trajectory `(x_t, g_t)` of `Clip NSGDHess`: `x₀ = x₁`, `g₀ = 0`,
and for `t ≥ 1` updates `g_t` first via
clipped momentum and then `x_{t+1} = x_t - γ normalizeVec g_t`. -/
def clipNsgdHessTrajectory {Ξ : Type*} (gradF : E → Ξ → E) (hessF : E → Ξ → E →L[ℝ] E)
    (x₀ : E) (γ α lamG lamBarH : ℝ) (q : ℕ → ℝ) (ξ ξ_hat : ℕ → Ξ) : ℕ → E × E
  | 0 => (x₀, 0)
  | 1 =>
      let g₁ := clipNsgdHessMomentumStep gradF hessF γ α lamG lamBarH 0 x₀ x₀
        (q 1) (ξ 1) (ξ_hat 1)
      (x₀, g₁)
  | t + 2 =>
      let prev := clipNsgdHessTrajectory gradF hessF x₀ γ α lamG lamBarH q ξ ξ_hat (t + 1)
      let x_next := prev.1 - γ • normalizeVec prev.2
      let g_next := clipNsgdHessMomentumStep gradF hessF γ α lamG lamBarH prev.2 x_next prev.1
        (q (t + 2)) (ξ (t + 2)) (ξ_hat (t + 2))
      (x_next, g_next)

/-- Iterate sequence `x_t` of `Clip NSGDHess`. -/
def clipNsgdHessIterates {Ξ : Type*} (gradF : E → Ξ → E) (hessF : E → Ξ → E →L[ℝ] E)
    (x₀ : E) (γ α lamG lamBarH : ℝ) (q : ℕ → ℝ) (ξ ξ_hat : ℕ → Ξ) (t : ℕ) : E :=
  (clipNsgdHessTrajectory gradF hessF x₀ γ α lamG lamBarH q ξ ξ_hat t).1

/-- Momentum sequence `g_t` of `Clip NSGDHess`. -/
def clipNsgdHessMomentum {Ξ : Type*} (gradF : E → Ξ → E) (hessF : E → Ξ → E →L[ℝ] E)
    (x₀ : E) (γ α lamG lamBarH : ℝ) (q : ℕ → ℝ) (ξ ξ_hat : ℕ → Ξ) (t : ℕ) : E :=
  (clipNsgdHessTrajectory gradF hessF x₀ γ α lamG lamBarH q ξ ξ_hat t).2

@[simp, grind =]
theorem clipNsgdHessIterates_zero {Ξ : Type*} (gradF : E → Ξ → E) (hessF : E → Ξ → E →L[ℝ] E)
    (x₀ : E) (γ α lamG lamBarH : ℝ) (q : ℕ → ℝ) (ξ ξ_hat : ℕ → Ξ) :
    clipNsgdHessIterates gradF hessF x₀ γ α lamG lamBarH q ξ ξ_hat 0 = x₀ := rfl

@[simp, grind =]
theorem clipNsgdHessIterates_one {Ξ : Type*} (gradF : E → Ξ → E) (hessF : E → Ξ → E →L[ℝ] E)
    (x₀ : E) (γ α lamG lamBarH : ℝ) (q : ℕ → ℝ) (ξ ξ_hat : ℕ → Ξ) :
    clipNsgdHessIterates gradF hessF x₀ γ α lamG lamBarH q ξ ξ_hat 1 = x₀ := rfl

@[simp, grind =]
theorem clipNsgdHessMomentum_zero {Ξ : Type*} (gradF : E → Ξ → E) (hessF : E → Ξ → E →L[ℝ] E)
    (x₀ : E) (γ α lamG lamBarH : ℝ) (q : ℕ → ℝ) (ξ ξ_hat : ℕ → Ξ) :
    clipNsgdHessMomentum gradF hessF x₀ γ α lamG lamBarH q ξ ξ_hat 0 = 0 := rfl

@[simp, grind =]
theorem clipNsgdHessIterates_succ_succ {Ξ : Type*} (gradF : E → Ξ → E)
    (hessF : E → Ξ → E →L[ℝ] E) (x₀ : E) (γ α lamG lamBarH : ℝ) (q : ℕ → ℝ) (ξ ξ_hat : ℕ → Ξ)
    (t : ℕ) :
    clipNsgdHessIterates gradF hessF x₀ γ α lamG lamBarH q ξ ξ_hat (t + 2) =
      clipNsgdHessIterates gradF hessF x₀ γ α lamG lamBarH q ξ ξ_hat (t + 1) -
        γ • normalizeVec
          (clipNsgdHessMomentum gradF hessF x₀ γ α lamG lamBarH q ξ ξ_hat (t + 1)) :=
  rfl

@[simp, grind =]
theorem clipNsgdHessMomentum_succ {Ξ : Type*} (gradF : E → Ξ → E) (hessF : E → Ξ → E →L[ℝ] E)
    (x₀ : E) (γ α lamG lamBarH : ℝ) (q : ℕ → ℝ) (ξ ξ_hat : ℕ → Ξ) (t : ℕ) :
    clipNsgdHessMomentum gradF hessF x₀ γ α lamG lamBarH q ξ ξ_hat (t + 1) =
      clipNsgdHessMomentumStep gradF hessF γ α lamG lamBarH
        (clipNsgdHessMomentum gradF hessF x₀ γ α lamG lamBarH q ξ ξ_hat t)
        (clipNsgdHessIterates gradF hessF x₀ γ α lamG lamBarH q ξ ξ_hat (t + 1))
        (clipNsgdHessIterates gradF hessF x₀ γ α lamG lamBarH q ξ ξ_hat t)
        (q (t + 1)) (ξ (t + 1)) (ξ_hat (t + 1)) := by
  cases t <;> rfl

/-- Uniform step displacement bound `‖x_{t+1} - x_t‖ ≤ γ` for `Clip NSGDHess` for all `t : ℕ`. -/
theorem norm_clipNsgdHessIterates_sub_le {Ξ : Type*} (gradF : E → Ξ → E)
    (hessF : E → Ξ → E →L[ℝ] E) (x₀ : E) {γ : ℝ} (hγ : 0 ≤ γ) (α lamG lamBarH : ℝ) (q : ℕ → ℝ)
    (ξ ξ_hat : ℕ → Ξ) (t : ℕ) :
    ‖clipNsgdHessIterates gradF hessF x₀ γ α lamG lamBarH q ξ ξ_hat (t + 1) -
        clipNsgdHessIterates gradF hessF x₀ γ α lamG lamBarH q ξ ξ_hat t‖ ≤ γ := by
  cases t with
  | zero =>
    rw [clipNsgdHessIterates_one, clipNsgdHessIterates_zero, sub_self, norm_zero]
    exact hγ
  | succ t =>
    rw [clipNsgdHessIterates_succ_succ, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg hγ]
    exact mul_le_of_le_one_right hγ (norm_normalizeVec_le_one _)

end Algorithms

end Papers.arxiv_2510_10690

end
