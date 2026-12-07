module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Achraf Zinihi, Matthias Ehrhardt, Moulay
   Rchid Sidi Ammi, "Structure-Preserving Neural ODEs via Nonstandard Finite Difference
   Discretization", arXiv:2607.10858, https://arxiv.org/abs/2607.10858. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.DissipativeExponential
public import PaperLib.NumericalAnalysis.TimeIntegration.NonstandardFiniteDifference
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Gain-Loss Neural ODE Parameterization

This module formalizes Section 2 (`\label{S2}`) of Zinihi, Ehrhardt, and Sidi Ammi
(`arXiv:2607.10858`, July 2026): gain-loss ordinary differential equation systems on the
nonnegative cone $\mathbb{R}_+^d$, the canonical gain-loss decomposition of subtangential vector
fields on $\mathbb{R}_+^d$, and the unconstrained softplus parameterization of gain and loss
neural networks.

## Main declarations

- `Papers.arxiv_2607_10858.IsNonnegState`, `Papers.arxiv_2607_10858.isNonnegState_iff`:
  componentwise nonnegativity predicate defining the positive orthant $\mathbb{R}_+^\iota$.
- `Papers.arxiv_2607_10858.IsGainLossSolution`,
  `Papers.arxiv_2607_10858.isGainLossSolution_iff`:
  continuous-time gain-loss ODE system $\dot{x}_i(t) = G_i(x(t), t) - L_i(x(t), t) x_i(t)$.
- `Papers.arxiv_2607_10858.subtangentialGain`, `Papers.arxiv_2607_10858.subtangentialLossRate`,
  `Papers.arxiv_2607_10858.subtangentialGain_nonneg`,
  `Papers.arxiv_2607_10858.subtangentialLossRate_nonneg`,
  `Papers.arxiv_2607_10858.subtangentialGain_sub_subtangentialLossRate_mul`:
  canonical decomposition of any subtangential vector field on $\mathbb{R}_+^\iota$ into
  nonnegative gain and per-capita loss rates.
- `Papers.arxiv_2607_10858.softplusGain`, `Papers.arxiv_2607_10858.softplusLoss`,
  `Papers.arxiv_2607_10858.softplusGain_pos`, `Papers.arxiv_2607_10858.softplusLoss_pos`,
  `Papers.arxiv_2607_10858.differentiable_softplusGain_param`,
  `Papers.arxiv_2607_10858.differentiable_softplusLoss_param`,
  `Papers.arxiv_2607_10858.differentiable_softplusGain_prod`,
  `Papers.arxiv_2607_10858.differentiable_softplusLoss_prod`:
  softplus-activated gain and loss networks $G_{\theta, i} = \mathrm{softplus}(g_{\theta, i})$,
  $L_{\theta, i} = \mathrm{softplus}(\ell_{\theta, i})$, their unconditional strict positivity for
  unconstrained parameters $\theta$, and their differentiability properties.

## Source correspondence

- `\label{S2}` (`paper.tex`, lines 182–200): Section 2 overview.
- `\label{E1}` (`paper.tex`, lines 184–186): `IsGainLossSolution`.
- Subtangential decomposition (`paper.tex`, lines 188–189): `subtangentialGain`,
  `subtangentialLossRate`, `subtangentialGain_sub_subtangentialLossRate_mul`.
- Softplus gain-loss networks (`paper.tex`, lines 193–199): `softplusGain`, `softplusLoss`,
  `softplusGain_pos`, `softplusLoss_pos`, `differentiable_softplusGain_param`,
  `differentiable_softplusLoss_param`, `differentiable_softplusGain_prod`,
  `differentiable_softplusLoss_prod`.
-/

@[expose] public section

namespace Papers.arxiv_2607_10858

/-! ### Nonnegative State Space and Gain-Loss ODE System -/

/-- Componentwise nonnegativity predicate defining the nonnegative orthant $\mathbb{R}_+^\iota$. -/
def IsNonnegState {ι : Type*} (x : ι → ℝ) : Prop :=
  ∀ i : ι, 0 ≤ x i

/-- Definitional unfolding of `IsNonnegState`. -/
theorem isNonnegState_def {ι : Type*} (x : ι → ℝ) :
    IsNonnegState x = (∀ i : ι, 0 ≤ x i) :=
  rfl

/-- Characterization of `IsNonnegState` as componentwise nonnegativity. -/
@[simp, grind =]
theorem isNonnegState_iff {ι : Type*} {x : ι → ℝ} :
    IsNonnegState x ↔ ∀ i : ι, 0 ≤ x i :=
  Iff.rfl

/-- A trajectory $x : \mathbb{R} \to \mathbb{R}^\iota$ solves the gain-loss differential equation
$\dot{x}_i(t) = G_i(x(t), t) - L_i(x(t), t) x_i(t)$ on a time set $s \subseteq \mathbb{R}$. -/
def IsGainLossSolution {ι : Type*} (G L : (ι → ℝ) → ℝ → ι → ℝ)
    (x : ℝ → ι → ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, ∀ i : ι, HasDerivAt (fun τ : ℝ ↦ x τ i) (G (x t) t i - L (x t) t i * x t i) t

/-- Definitional unfolding of `IsGainLossSolution`. -/
theorem isGainLossSolution_def {ι : Type*} (G L : (ι → ℝ) → ℝ → ι → ℝ)
    (x : ℝ → ι → ℝ) (s : Set ℝ) :
    IsGainLossSolution G L x s =
      (∀ t ∈ s, ∀ i : ι, HasDerivAt (fun τ : ℝ ↦ x τ i) (G (x t) t i - L (x t) t i * x t i) t) :=
  rfl

/-- Characterization of `IsGainLossSolution`. -/
@[simp, grind =]
theorem isGainLossSolution_iff {ι : Type*} {G L : (ι → ℝ) → ℝ → ι → ℝ}
    {x : ℝ → ι → ℝ} {s : Set ℝ} :
    IsGainLossSolution G L x s ↔
      ∀ t ∈ s, ∀ i : ι, HasDerivAt (fun τ : ℝ ↦ x τ i) (G (x t) t i - L (x t) t i * x t i) t :=
  Iff.rfl

/-- Concrete witness showing `IsGainLossSolution` is inhabited by linear growth
$\dot{x}_i(t) = 1 - 0 \cdot x_i(t)$ with $x_i(t) = t$. -/
theorem isGainLossSolution_linear_witness (ι : Type*) :
    IsGainLossSolution (fun (_ : ι → ℝ) _ _ ↦ 1) (fun (_ : ι → ℝ) _ _ ↦ 0)
      (fun t _ ↦ t) Set.univ := by
  intro t _ _
  dsimp only
  rw [zero_mul, sub_zero]
  exact hasDerivAt_id t

/-! ### Subtangential Vector Field Decomposition -/

/-- Canonical nonnegative gain rate $G_i(x, t) = \max(f_i(x, t), 0)$ associated with a
subtangential vector field $f$. -/
def subtangentialGain {ι : Type*} (f : (ι → ℝ) → ℝ → ι → ℝ)
    (x : ι → ℝ) (t : ℝ) (i : ι) : ℝ :=
  max (f x t i) 0

/-- Unfolding of `subtangentialGain`. -/
theorem subtangentialGain_def {ι : Type*} (f : (ι → ℝ) → ℝ → ι → ℝ)
    (x : ι → ℝ) (t : ℝ) (i : ι) :
    subtangentialGain f x t i = max (f x t i) 0 :=
  rfl

/-- Canonical nonnegative per-capita loss rate $L_i(x, t) = \max(-f_i(x, t), 0) / x_i$
associated with a subtangential vector field $f$ on $\mathbb{R}_+^\iota$. -/
noncomputable def subtangentialLossRate {ι : Type*} (f : (ι → ℝ) → ℝ → ι → ℝ)
    (x : ι → ℝ) (t : ℝ) (i : ι) : ℝ :=
  max (-f x t i) 0 / x i

/-- Unfolding of `subtangentialLossRate`. -/
theorem subtangentialLossRate_def {ι : Type*} (f : (ι → ℝ) → ℝ → ι → ℝ)
    (x : ι → ℝ) (t : ℝ) (i : ι) :
    subtangentialLossRate f x t i = max (-f x t i) 0 / x i :=
  rfl

/-- `subtangentialGain` is unconditionally nonnegative. -/
theorem subtangentialGain_nonneg {ι : Type*} (f : (ι → ℝ) → ℝ → ι → ℝ)
    (x : ι → ℝ) (t : ℝ) (i : ι) :
    0 ≤ subtangentialGain f x t i :=
  le_max_right _ _

/-- `subtangentialLossRate` is nonnegative at every state $x \in \mathbb{R}_+^\iota$. -/
theorem subtangentialLossRate_nonneg {ι : Type*} (f : (ι → ℝ) → ℝ → ι → ℝ)
    {x : ι → ℝ} (hx : IsNonnegState x) (t : ℝ) (i : ι) :
    0 ≤ subtangentialLossRate f x t i :=
  div_nonneg (le_max_right _ _) (hx i)

/-- Every vector field $f$ satisfying the subtangential boundary condition
$f_i(x, t) \ge 0$ whenever $x_i = 0$ decomposes identically as
$f_i(x, t) = G_i(x, t) - L_i(x, t) x_i$ with $G_i, L_i \ge 0$ on $\mathbb{R}_+^\iota$. -/
theorem subtangentialGain_sub_subtangentialLossRate_mul {ι : Type*}
    (f : (ι → ℝ) → ℝ → ι → ℝ) (x : ι → ℝ) (t : ℝ) (i : ι)
    (hsub : x i = 0 → 0 ≤ f x t i) :
    subtangentialGain f x t i - subtangentialLossRate f x t i * x i = f x t i := by
  rw [subtangentialGain_def, subtangentialLossRate_def]
  by_cases hxi : x i = 0
  · have hf : 0 ≤ f x t i := hsub hxi
    rw [hxi, mul_zero, sub_zero, max_eq_left hf]
  · rw [div_mul_cancel₀ _ hxi]
    rcases le_total 0 (f x t i) with hf | hf
    · rw [max_eq_left hf, max_eq_right (by linarith), sub_zero]
    · rw [max_eq_right hf, max_eq_left (by linarith), zero_sub, neg_neg]

/-! ### Softplus-Parameterized Gain-Loss Neural Networks -/

/-- Softplus-activated neural network gain rate
$G_{\theta, i}(x, t) = \mathrm{softplus}(g_{\theta, i}(x, t))$. -/
noncomputable def softplusGain {Θ ι : Type*} (g : Θ → (ι → ℝ) → ℝ → ι → ℝ)
    (θ : Θ) (x : ι → ℝ) (t : ℝ) (i : ι) : ℝ :=
  Real.softplus (g θ x t i)

/-- Function-level unfolding of `softplusGain`. -/
theorem softplusGain_def {Θ ι : Type*} (g : Θ → (ι → ℝ) → ℝ → ι → ℝ)
    (θ : Θ) (x : ι → ℝ) (t : ℝ) (i : ι) :
    softplusGain g θ x t i = Real.softplus (g θ x t i) :=
  rfl

/-- Pointwise evaluation of `softplusGain`. -/
@[simp, grind =]
theorem softplusGain_apply {Θ ι : Type*} (g : Θ → (ι → ℝ) → ℝ → ι → ℝ)
    (θ : Θ) (x : ι → ℝ) (t : ℝ) (i : ι) :
    softplusGain g θ x t i = Real.softplus (g θ x t i) :=
  rfl

/-- Softplus-activated neural network per-capita loss rate
$L_{\theta, i}(x, t) = \mathrm{softplus}(\ell_{\theta, i}(x, t))$. -/
noncomputable def softplusLoss {Θ ι : Type*} (l : Θ → (ι → ℝ) → ℝ → ι → ℝ)
    (θ : Θ) (x : ι → ℝ) (t : ℝ) (i : ι) : ℝ :=
  Real.softplus (l θ x t i)

/-- Function-level unfolding of `softplusLoss`. -/
theorem softplusLoss_def {Θ ι : Type*} (l : Θ → (ι → ℝ) → ℝ → ι → ℝ)
    (θ : Θ) (x : ι → ℝ) (t : ℝ) (i : ι) :
    softplusLoss l θ x t i = Real.softplus (l θ x t i) :=
  rfl

/-- Pointwise evaluation of `softplusLoss`. -/
@[simp, grind =]
theorem softplusLoss_apply {Θ ι : Type*} (l : Θ → (ι → ℝ) → ℝ → ι → ℝ)
    (θ : Θ) (x : ι → ℝ) (t : ℝ) (i : ι) :
    softplusLoss l θ x t i = Real.softplus (l θ x t i) :=
  rfl

/-- `softplusGain` is strictly positive for all unconstrained parameters $\theta \in \Theta$,
states $x$, times $t$, and indices $i$. -/
theorem softplusGain_pos {Θ ι : Type*} (g : Θ → (ι → ℝ) → ℝ → ι → ℝ)
    (θ : Θ) (x : ι → ℝ) (t : ℝ) (i : ι) :
    0 < softplusGain g θ x t i :=
  Real.softplus_pos _

/-- `softplusGain` is nonnegative for all unconstrained parameters $\theta \in \Theta$. -/
theorem softplusGain_nonneg {Θ ι : Type*} (g : Θ → (ι → ℝ) → ℝ → ι → ℝ)
    (θ : Θ) (x : ι → ℝ) (t : ℝ) (i : ι) :
    0 ≤ softplusGain g θ x t i :=
  Real.softplus_nonneg _

/-- `softplusLoss` is strictly positive for all unconstrained parameters $\theta \in \Theta$,
states $x$, times $t$, and indices $i$. -/
theorem softplusLoss_pos {Θ ι : Type*} (l : Θ → (ι → ℝ) → ℝ → ι → ℝ)
    (θ : Θ) (x : ι → ℝ) (t : ℝ) (i : ι) :
    0 < softplusLoss l θ x t i :=
  Real.softplus_pos _

/-- `softplusLoss` is nonnegative for all unconstrained parameters $\theta \in \Theta$. -/
theorem softplusLoss_nonneg {Θ ι : Type*} (l : Θ → (ι → ℝ) → ℝ → ι → ℝ)
    (θ : Θ) (x : ι → ℝ) (t : ℝ) (i : ι) :
    0 ≤ softplusLoss l θ x t i :=
  Real.softplus_nonneg _

/-- Differentiability of `softplusGain` with respect to $\theta$ for fixed $(x, t, i)$
whenever $\theta \mapsto g_\theta(x, t)_i$ is differentiable. -/
theorem differentiable_softplusGain_param {Θ ι : Type*}
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    {g : Θ → (ι → ℝ) → ℝ → ι → ℝ} {x : ι → ℝ} {t : ℝ} {i : ι}
    (hg : Differentiable ℝ (fun θ : Θ ↦ g θ x t i)) :
    Differentiable ℝ (fun θ : Θ ↦ softplusGain g θ x t i) :=
  Real.differentiable_softplus.comp hg

/-- Differentiability of `softplusLoss` with respect to $\theta$ for fixed $(x, t, i)$
whenever $\theta \mapsto \ell_\theta(x, t)_i$ is differentiable. -/
theorem differentiable_softplusLoss_param {Θ ι : Type*}
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    {l : Θ → (ι → ℝ) → ℝ → ι → ℝ} {x : ι → ℝ} {t : ℝ} {i : ι}
    (hl : Differentiable ℝ (fun θ : Θ ↦ l θ x t i)) :
    Differentiable ℝ (fun θ : Θ ↦ softplusLoss l θ x t i) :=
  Real.differentiable_softplus.comp hl

/-- Joint differentiability of `softplusGain` with respect to $(\theta, x)$ for fixed $(t, i)$
whenever $(\theta, x) \mapsto g_\theta(x, t)_i$ is jointly differentiable. -/
theorem differentiable_softplusGain_prod {Θ ι : Type*} [Finite ι]
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    {g : Θ → (ι → ℝ) → ℝ → ι → ℝ} {t : ℝ} {i : ι}
    (hg : Differentiable ℝ (fun p : Θ × (ι → ℝ) ↦ g p.1 p.2 t i)) :
    Differentiable ℝ (fun p : Θ × (ι → ℝ) ↦ softplusGain g p.1 p.2 t i) := by
  let _ := Fintype.ofFinite ι
  exact Real.differentiable_softplus.comp hg

/-- Joint differentiability of `softplusLoss` with respect to $(\theta, x)$ for fixed $(t, i)$
whenever $(\theta, x) \mapsto \ell_\theta(x, t)_i$ is jointly differentiable. -/
theorem differentiable_softplusLoss_prod {Θ ι : Type*} [Finite ι]
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    {l : Θ → (ι → ℝ) → ℝ → ι → ℝ} {t : ℝ} {i : ι}
    (hl : Differentiable ℝ (fun p : Θ × (ι → ℝ) ↦ l p.1 p.2 t i)) :
    Differentiable ℝ (fun p : Θ × (ι → ℝ) ↦ softplusLoss l p.1 p.2 t i) := by
  let _ := Fintype.ofFinite ι
  exact Real.differentiable_softplus.comp hl

end Papers.arxiv_2607_10858
