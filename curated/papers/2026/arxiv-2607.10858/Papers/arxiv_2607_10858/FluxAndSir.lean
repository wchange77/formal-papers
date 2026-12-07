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

public import PaperLib.NumericalAnalysis.TimeIntegration.NonstandardFiniteDifference
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2607_10858.GainLossNode
public import Papers.arxiv_2607_10858.NsfdScheme

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Fintype.BigOperators

/-!
# Conservative Pairwise Flux Parameterization and Classical SIR Epidemic Model

This module formalizes Sections 4 and 5 (`\label{S4}`, `\label{S5}`, and Remark 2 `\label{R1}`)
of Zinihi, Ehrhardt, and Sidi Ammi (`arXiv:2607.10858`, July 2026):
- the pairwise flux parameterization $\Phi_{\theta, ij}(x, t) \ge 0$ ($i \neq j$) and exact
  continuous-time total-population conservation $\sum_i \dot{x}_i = 0$ (Section 4);
- the classical three-compartment SIR epidemic ODE system $\dot{S} = -\beta S I$,
  $\dot{I} = \beta S I - \gamma I$, $\dot{R} = \gamma I$, its canonical gain-loss decomposition,
  its full 3D NSFD-NODE update, and Remark 2's reduced $(S, I)$ NSFD-NODE with algebraic recovery
  $R^n := N_0 - S^n - I^n$ (exact conservation $S^n + I^n + R^n = N_0$ for all $n \ge 0$ and all
  $\Delta t > 0$, together with an explicit witness showing $R^n < 0$ can occur when
  $S^n + I^n > N_0$);
- a concrete counterexample (`errata_prop2_pointwise_only_counterexample`) showing that
  Proposition 3 at $n \ge 1$ requires state-space regularity in addition to pointwise
  differentiability in $\theta$.

## Main declarations

- `Papers.arxiv_2607_10858.softplusFlux`, `Papers.arxiv_2607_10858.softplusFlux_nonneg`,
  `Papers.arxiv_2607_10858.section4_flux_total_deriv_eq_zero`,
  `Papers.arxiv_2607_10858.section4_flux_total_mass_conserved`:
  pairwise softplus flux parameterization and exact continuous conservation (Section 4).
- `Papers.arxiv_2607_10858.sirGain`, `Papers.arxiv_2607_10858.sirLoss`,
  `Papers.arxiv_2607_10858.sirRhs`, `Papers.arxiv_2607_10858.sirGain_nonneg`,
  `Papers.arxiv_2607_10858.sirLoss_nonneg`,
  `Papers.arxiv_2607_10858.sirGain_sub_sirLoss_mul_eq_sirRhs`,
  `Papers.arxiv_2607_10858.sir_continuous_conservation`:
  classical SIR model in gain-loss form and continuous population conservation (Section 5).
- `Papers.arxiv_2607_10858.sirNsfdStep`, `Papers.arxiv_2607_10858.sirNsfdIter_nonneg`,
  `Papers.arxiv_2607_10858.sirNsfdIter_susceptible_antitone`:
  full three-compartment SIR NSFD-NODE update, unconditional positivity, and monotonicity of $S^n$.
- `Papers.arxiv_2607_10858.reducedSirStep`, `Papers.arxiv_2607_10858.reducedSirIter`,
  `Papers.arxiv_2607_10858.recoveredR`,
  `Papers.arxiv_2607_10858.remark1_reduced_sir_nonneg`,
  `Papers.arxiv_2607_10858.remark1_reduced_sir_conservation`,
  `Papers.arxiv_2607_10858.remark1_recovered_R_can_be_negative`:
  Remark 2 (`\label{R1}`), reduced $(S, I)$ NSFD-NODE with algebraic recovery
  $R^n = N_0 - S^n - I^n$, exact population conservation, and non-invariance of $S + I \le N_0$.
- `Papers.arxiv_2607_10858.errata_prop2_pointwise_only_counterexample`:
  discontinuity counterexample at $n = 2$ for Proposition 3 without state-space regularity.

## Source correspondence

- `\label{S4}` (`paper.tex`, lines 318–336): `softplusFlux`,
  `section4_flux_total_deriv_eq_zero`, `section4_flux_total_mass_conserved`.
- `\label{S5}` (`paper.tex`, lines 340–364): `sirGain`, `sirLoss`, `sirRhs`,
  `sirGain_sub_sirLoss_mul_eq_sirRhs`, `sir_continuous_conservation`, `sirNsfdStep`,
  `sirNsfdIter_nonneg`, `sirNsfdIter_susceptible_antitone`.
- `\label{R1}` (`paper.tex`, lines 365–373): `reducedSirStep`, `reducedSirIter`, `recoveredR`,
  `remark1_reduced_sir_nonneg`, `remark1_reduced_sir_conservation`,
  `remark1_recovered_R_can_be_negative`.
-/

@[expose] public section

namespace Papers.arxiv_2607_10858

open NumericalAnalysis

/-! ### Section 4: Conservative Pairwise Flux Parameterization (`\label{S4}`) -/

/-- Pairwise nonnegative flux network
$\Phi_{\theta, ij}(x, t) = \mathrm{softplus}(\psi_{\theta, ij}(x, t))$ for $i \neq j$ and $0$ on
the diagonal $i = j$. -/
noncomputable def softplusFlux {Θ ι : Type*} [DecidableEq ι]
    (ψ : Θ → (ι → ℝ) → ℝ → ι → ι → ℝ) (θ : Θ) (x : ι → ℝ) (t : ℝ) (i j : ι) : ℝ :=
  if i = j then 0 else Real.softplus (ψ θ x t i j)

/-- Unfolding of `softplusFlux`. -/
theorem softplusFlux_def {Θ ι : Type*} [DecidableEq ι]
    (ψ : Θ → (ι → ℝ) → ℝ → ι → ι → ℝ) (θ : Θ) (x : ι → ℝ) (t : ℝ) (i j : ι) :
    softplusFlux ψ θ x t i j = if i = j then 0 else Real.softplus (ψ θ x t i j) :=
  rfl

/-- `softplusFlux` is nonnegative for all unconstrained $\theta \in \Theta$. -/
theorem softplusFlux_nonneg {Θ ι : Type*} [DecidableEq ι]
    (ψ : Θ → (ι → ℝ) → ℝ → ι → ι → ℝ) (θ : Θ) (x : ι → ℝ) (t : ℝ) (i j : ι) :
    0 ≤ softplusFlux ψ θ x t i j := by
  rw [softplusFlux_def]
  split_ifs
  · exact le_rfl
  · exact Real.softplus_nonneg _

/-- **Section 4 (`\label{S4}`, Continuous conservation rate)**:
For any pairwise flux parameterization $\Phi_{\theta, ij}$ whose outgoing fluxes vanish on empty
compartments, any trajectory $x(t)$ solving the flux gain-loss ODE system satisfies
$\frac{d}{dt} \sum_i x_i(t) = 0$. -/
theorem section4_flux_total_deriv_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Φ : (ι → ℝ) → ℝ → ι → ι → ℝ) (x : ℝ → ι → ℝ) (t : ℝ)
    (hzero : ∀ i : ι, x t i = 0 → ∑ j ∈ Finset.univ.erase i, Φ (x t) t i j = 0)
    (hsol : IsGainLossSolution (fluxGain Φ) (fluxLossRate Φ) x {t}) :
    HasDerivAt (fun s : ℝ ↦ ∑ i : ι, x s i) 0 t :=
  hasDerivAt_sum_of_flux Φ x t hzero (hsol t (Set.mem_singleton t))

/-- **Section 4 (`\label{S4}`, Exact continuous total-population conservation)**:
If a trajectory $x : \mathbb{R} \to \mathbb{R}^\iota$ solves the pairwise flux gain-loss ODE
system on $[0, T]$ with strictly positive components $x_i(t) > 0$, then the total population
$\sum_i x_i(t) = \sum_i x_i(0)$ is conserved identically on $[0, T]$. -/
theorem section4_flux_total_mass_conserved {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Φ : (ι → ℝ) → ℝ → ι → ι → ℝ) (x : ℝ → ι → ℝ) {T : ℝ}
    (hpos : ∀ t ∈ Set.Icc 0 T, ∀ i : ι, 0 < x t i)
    (hsol : IsGainLossSolution (fluxGain Φ) (fluxLossRate Φ) x (Set.Icc 0 T))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ∑ i : ι, x t i = ∑ i : ι, x 0 i := by
  have h0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have hderiv : ∀ s ∈ Set.Icc 0 T, HasDerivAt (fun τ : ℝ ↦ ∑ i : ι, x τ i) 0 s := by
    intro s hs
    exact hasDerivAt_sum_of_flux Φ x s
      (fun i hxi ↦ absurd hxi (hpos s hs i).ne')
      (hsol s hs)
  have hzero_bound : ∀ s ∈ Set.Icc 0 T, ‖(0 : ℝ)‖ ≤ (0 : ℝ) := fun _ _ ↦ by simp
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun τ : ℝ ↦ ∑ i : ι, x τ i) (f' := fun _ : ℝ ↦ (0 : ℝ))
    (fun s hs ↦ (hderiv s hs).hasDerivWithinAt) hzero_bound (convex_Icc 0 T) h0 ht
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hmvt
  exact hmvt

/-! ### Section 5: Classical SIR Epidemic Model (`\label{S5}`) -/

/-- Gain vector $(G_S, G_I, G_R) = (0, \beta S I, \gamma I)$ of the classical SIR epidemic model
(`paper.tex`, line 350). -/
def sirGain (β γ : ℝ) (x : Fin 3 → ℝ) (_t : ℝ) : Fin 3 → ℝ :=
  ![0, β * x 0 * x 1, γ * x 1]

/-- Per-capita loss vector $(L_S, L_I, L_R) = (\beta I, \gamma, 0)$ of the classical SIR
epidemic model (`paper.tex`, line 350). -/
def sirLoss (β γ : ℝ) (x : Fin 3 → ℝ) (_t : ℝ) : Fin 3 → ℝ :=
  ![β * x 1, γ, 0]

/-- Right-hand side $(-\beta S I, \beta S I - \gamma I, \gamma I)$ of the classical SIR ODE
system (`paper.tex`, lines 343–345). -/
def sirRhs (β γ : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![-(β * x 0 * x 1), β * x 0 * x 1 - γ * x 1, γ * x 1]

/-- Nonnegativity of `sirGain` on $\mathbb{R}_+^3$ for $\beta, \gamma \ge 0$. -/
theorem sirGain_nonneg {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    {x : Fin 3 → ℝ} (hx : IsNonnegState x) (t : ℝ) :
    IsNonnegState (sirGain β γ x t) := by
  intro k
  fin_cases k
  · simp [sirGain]
  · simp only [sirGain, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact mul_nonneg (mul_nonneg hβ (hx 0)) (hx 1)
  · simp only [sirGain, Fin.reduceFinMk, Matrix.cons_val]
    exact mul_nonneg hγ (hx 1)

/-- Nonnegativity of `sirLoss` on $\mathbb{R}_+^3$ for $\beta, \gamma \ge 0$. -/
theorem sirLoss_nonneg {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    {x : Fin 3 → ℝ} (hx : IsNonnegState x) (t : ℝ) :
    IsNonnegState (sirLoss β γ x t) := by
  intro k
  fin_cases k
  · simp only [sirLoss, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    exact mul_nonneg hβ (hx 1)
  · simp only [sirLoss, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact hγ
  · simp [sirLoss]

/-- Exact algebraic equivalence between the gain-loss form $G_k(x) - L_k(x) x_k$ and the
classical SIR vector field $(-\beta S I, \beta S I - \gamma I, \gamma I)$. -/
theorem sirGain_sub_sirLoss_mul_eq_sirRhs (β γ : ℝ) (x : Fin 3 → ℝ) (t : ℝ) (k : Fin 3) :
    sirGain β γ x t k - sirLoss β γ x t k * x k = sirRhs β γ x k := by
  fin_cases k
  · simp only [sirGain, sirLoss, sirRhs, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    ring
  · simp [sirGain, sirLoss, sirRhs]
  · simp only [sirGain, sirLoss, sirRhs, Fin.reduceFinMk, Matrix.cons_val]
    ring

/-- Exact continuous-time conservation of total population $N(t) = S(t) + I(t) + R(t)$ for any
differentiable trajectory solving the classical SIR system on $[0, T]$. -/
theorem sir_continuous_conservation {β γ T : ℝ} {x : ℝ → Fin 3 → ℝ}
    (hsol : IsGainLossSolution (sirGain β γ) (sirLoss β γ) x (Set.Icc 0 T))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    x t 0 + x t 1 + x t 2 = x 0 0 + x 0 1 + x 0 2 := by
  have h0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have hderiv : ∀ s ∈ Set.Icc 0 T,
      HasDerivAt (fun τ : ℝ ↦ x τ 0 + x τ 1 + x τ 2) 0 s := by
    intro s hs
    have hS := hsol s hs 0
    have hI := hsol s hs 1
    have hR := hsol s hs 2
    rw [sirGain_sub_sirLoss_mul_eq_sirRhs] at hS hI hR
    simp only [sirRhs, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at hS hI hR
    have hsum := (hS.fun_add hI).fun_add hR
    convert hsum using 1
    ring
  have hzero_bound : ∀ s ∈ Set.Icc 0 T, ‖(0 : ℝ)‖ ≤ (0 : ℝ) := fun _ _ ↦ by simp
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun τ : ℝ ↦ x τ 0 + x τ 1 + x τ 2) (f' := fun _ : ℝ ↦ (0 : ℝ))
    (fun s hs ↦ (hderiv s hs).hasDerivWithinAt) hzero_bound (convex_Icc 0 T) h0 ht
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hmvt
  exact hmvt

/-- Full three-compartment SIR NSFD-NODE update (`paper.tex`, lines 355–361):
$$S^{n+1} = \frac{S^n}{1 + \phi(\Delta t) L_{\theta, S}}, \quad
  I^{n+1} = \frac{I^n + \phi(\Delta t) G_{\theta, I}}{1 + \phi(\Delta t) L_{\theta, I}}, \quad
  R^{n+1} = R^n + \phi(\Delta t) G_{\theta, R}.$$ -/
noncomputable def sirNsfdStep (lS gI lI gR : (Fin 3 → ℝ) → ℝ → ℝ)
    (φ : ℝ → ℝ) (dt t : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  nsfdGainLossStep (fun y s ↦ ![0, gI y s, gR y s]) (fun y s ↦ ![lS y s, lI y s, 0]) φ dt t x

/-- Componentwise formulas of `sirNsfdStep` matching `paper.tex` lines 355–361. -/
theorem sirNsfdStep_components (lS gI lI gR : (Fin 3 → ℝ) → ℝ → ℝ)
    (φ : ℝ → ℝ) (dt t : ℝ) (x : Fin 3 → ℝ) :
    sirNsfdStep lS gI lI gR φ dt t x 0 = x 0 / (1 + φ dt * lS x t) ∧
      sirNsfdStep lS gI lI gR φ dt t x 1 =
        (x 1 + φ dt * gI x t) / (1 + φ dt * lI x t) ∧
      sirNsfdStep lS gI lI gR φ dt t x 2 = x 2 + φ dt * gR x t := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [sirNsfdStep, nsfdGainLossStep_apply]

/-- Iterated three-compartment SIR NSFD trajectory. -/
noncomputable def sirNsfdIter (lS gI lI gR : (Fin 3 → ℝ) → ℝ → ℝ)
    (φ : ℝ → ℝ) (dt : ℝ) (x₀ : Fin 3 → ℝ) : ℕ → Fin 3 → ℝ :=
  nsfdGainLossIter (fun y s ↦ ![0, gI y s, gR y s]) (fun y s ↦ ![lS y s, lI y s, 0]) φ dt x₀

/-- Unconditional nonnegativity of the three-compartment SIR NSFD trajectory for arbitrary
step size $\Delta t > 0$. -/
theorem sirNsfdIter_nonneg {lS gI lI gR : (Fin 3 → ℝ) → ℝ → ℝ}
    (hlS : ∀ x, IsNonnegState x → ∀ t, 0 ≤ lS x t)
    (hgI : ∀ x, IsNonnegState x → ∀ t, 0 ≤ gI x t)
    (hlI : ∀ x, IsNonnegState x → ∀ t, 0 ≤ lI x t)
    (hgR : ∀ x, IsNonnegState x → ∀ t, 0 ≤ gR x t)
    {φ : ℝ → ℝ} (hφ : IsNsfdDenominator φ) {dt : ℝ} (hdt : 0 < dt)
    {x₀ : Fin 3 → ℝ} (hx₀ : IsNonnegState x₀) (n : ℕ) :
    IsNonnegState (sirNsfdIter lS gI lI gR φ dt x₀ n) := by
  refine theorem1_unconditional_positivity hφ ?_ hdt hx₀ n
  intro x hx t k
  fin_cases k
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    exact ⟨le_rfl, hlS x hx t⟩
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact ⟨hgI x hx t, hlI x hx t⟩
  · simp only [Fin.reduceFinMk, Matrix.cons_val]
    exact ⟨hgR x hx t, le_rfl⟩

/-- Monotonic decrease of the susceptible compartment $S^{n+1} \le S^n$ along the SIR NSFD
trajectory whenever $S^0 \ge 0$ and $\Delta t > 0$. -/
theorem sirNsfdIter_susceptible_antitone {lS gI lI gR : (Fin 3 → ℝ) → ℝ → ℝ}
    (hlS : ∀ x, IsNonnegState x → ∀ t, 0 ≤ lS x t)
    (hgI : ∀ x, IsNonnegState x → ∀ t, 0 ≤ gI x t)
    (hlI : ∀ x, IsNonnegState x → ∀ t, 0 ≤ lI x t)
    (hgR : ∀ x, IsNonnegState x → ∀ t, 0 ≤ gR x t)
    {φ : ℝ → ℝ} (hφ : IsNsfdDenominator φ) {dt : ℝ} (hdt : 0 < dt)
    {x₀ : Fin 3 → ℝ} (hx₀ : IsNonnegState x₀) (n : ℕ) :
    sirNsfdIter lS gI lI gR φ dt x₀ (n + 1) 0 ≤ sirNsfdIter lS gI lI gR φ dt x₀ n 0 := by
  have hpos := sirNsfdIter_nonneg hlS hgI hlI hgR hφ hdt hx₀ n
  have hstep := (sirNsfdStep_components lS gI lI gR φ dt ((n : ℝ) * dt)
    (sirNsfdIter lS gI lI gR φ dt x₀ n)).1
  change sirNsfdStep lS gI lI gR φ dt ((n : ℝ) * dt) (sirNsfdIter lS gI lI gR φ dt x₀ n) 0 ≤ _
  rw [hstep]
  apply div_le_self (hpos 0)
  linarith [mul_nonneg (hφ.nonneg hdt) (hlS _ hpos ((n : ℝ) * dt))]

/-! ### Remark 2: Reduced $(S, I)$ NSFD-NODE with Algebraic Recovery (`\label{R1}`) -/

/-- Reduced two-compartment $(S, I)$ NSFD-NODE update (`paper.tex`, Remark 2 `\label{R1}`,
lines 368–370). -/
noncomputable def reducedSirStep (lS gI lI : (Fin 2 → ℝ) → ℝ → ℝ)
    (φ : ℝ → ℝ) (dt t : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  nsfdGainLossStep (fun y s ↦ ![0, gI y s]) (fun y s ↦ ![lS y s, lI y s]) φ dt t x

/-- Iterated reduced $(S, I)$ NSFD-NODE trajectory. -/
noncomputable def reducedSirIter (lS gI lI : (Fin 2 → ℝ) → ℝ → ℝ)
    (φ : ℝ → ℝ) (dt : ℝ) (x₀ : Fin 2 → ℝ) : ℕ → Fin 2 → ℝ :=
  nsfdGainLossIter (fun y s ↦ ![0, gI y s]) (fun y s ↦ ![lS y s, lI y s]) φ dt x₀

/-- Algebraic recovery $R^n := N_0 - S^n - I^n$ of the removed compartment (`paper.tex`,
line 369). -/
def recoveredR (N₀ : ℝ) (x : Fin 2 → ℝ) : ℝ :=
  N₀ - x 0 - x 1

/-- **Remark 2 (`\label{R1}`, Unconditional nonnegativity of modeled $(S, I)$ states)**:
For any $(S^0, I^0) \in \mathbb{R}_+^2$ and arbitrary step size $\Delta t > 0$, the reduced
NSFD-NODE iterates satisfy $S^n \ge 0$ and $I^n \ge 0$ for all $n \ge 0$. -/
theorem remark1_reduced_sir_nonneg {lS gI lI : (Fin 2 → ℝ) → ℝ → ℝ}
    (hlS : ∀ x, IsNonnegState x → ∀ t, 0 ≤ lS x t)
    (hgI : ∀ x, IsNonnegState x → ∀ t, 0 ≤ gI x t)
    (hlI : ∀ x, IsNonnegState x → ∀ t, 0 ≤ lI x t)
    {φ : ℝ → ℝ} (hφ : IsNsfdDenominator φ) {dt : ℝ} (hdt : 0 < dt)
    {x₀ : Fin 2 → ℝ} (hx₀ : IsNonnegState x₀) (n : ℕ) :
    IsNonnegState (reducedSirIter lS gI lI φ dt x₀ n) := by
  refine theorem1_unconditional_positivity hφ ?_ hdt hx₀ n
  intro x hx t k
  fin_cases k
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    exact ⟨le_rfl, hlS x hx t⟩
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact ⟨hgI x hx t, hlI x hx t⟩

/-- **Remark 2 (`\label{R1}`, Exact total-population conservation)**:
With $R^n := N_0 - S^n - I^n$, the closed-population invariant $S^n + I^n + R^n = N_0$ holds
identically for every step $n \ge 0$ and every step size $\Delta t$. -/
theorem remark1_reduced_sir_conservation (lS gI lI : (Fin 2 → ℝ) → ℝ → ℝ)
    (φ : ℝ → ℝ) (dt N₀ : ℝ) (x₀ : Fin 2 → ℝ) (n : ℕ) :
    reducedSirIter lS gI lI φ dt x₀ n 0 +
      reducedSirIter lS gI lI φ dt x₀ n 1 +
      recoveredR N₀ (reducedSirIter lS gI lI φ dt x₀ n) = N₀ := by
  dsimp [recoveredR]
  ring

/-- **Remark 2 (`\label{R1}`, Caveat on recovered $R^n$, `paper.tex` line 372)**:
Because $L_{\theta, S}, G_{\theta, I}, L_{\theta, I}$ are uncoupled, $S^n + I^n \le N_0$ is not
guaranteed in general, so the algebraically recovered $R^n = N_0 - S^n - I^n$ can become
negative even when $(S^0, I^0, R^0) = (0.99, 0.01, 0)$ satisfies $S^0 + I^0 \le N_0 = 1$. -/
theorem remark1_recovered_R_can_be_negative :
    let x₀ : Fin 2 → ℝ := ![0.99, 0.01]
    let x₁ := reducedSirIter (fun _ _ ↦ 0) (fun _ _ ↦ 1) (fun _ _ ↦ 0) id 1 x₀ 1
    IsNonnegState x₀ ∧ x₀ 0 + x₀ 1 ≤ 1 ∧ IsNonnegState x₁ ∧ recoveredR 1 x₁ < 0 := by
  intro x₀ x₁
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    fin_cases k <;> simp [x₀] <;> norm_num
  · simp [x₀]; norm_num
  · intro k
    fin_cases k <;>
      simp [x₁, x₀, reducedSirIter, nsfdGainLossIter_succ, nsfdGainLossStep_apply] <;>
      norm_num
  · simp [recoveredR, x₁, x₀, reducedSirIter, nsfdGainLossIter_succ, nsfdGainLossStep_apply]
    norm_num

/-! ### Formalization Note: Counterexample for Proposition 3 at $n \ge 1$ -/

/-- Counterexample demonstrating that for $n = 2$ (two unrolled steps), differentiability of
$\theta \mapsto g_{\theta, i}(x, t)$ and $\theta \mapsto \ell_{\theta, i}(x, t)$ for each fixed
$(x, t)$ does not by itself imply differentiability (or even continuity) of
$\theta \mapsto x_i^2(\theta)$ when $g, \ell$ are discontinuous in $x$. -/
theorem errata_prop2_pointwise_only_counterexample :
    let c : ℝ := Real.log 2 / (1 + Real.log 2)
    let g : ℝ → (Fin 1 → ℝ) → ℝ → Fin 1 → ℝ :=
      fun _ x _ _ ↦ if c < x 0 then 1 else 0
    let l : ℝ → (Fin 1 → ℝ) → ℝ → Fin 1 → ℝ :=
      fun θ x _ _ ↦ if c < x 0 then 0 else -θ
    (∀ x t i, Differentiable ℝ (fun θ : ℝ ↦ g θ x t i)) ∧
      (∀ x t i, Differentiable ℝ (fun θ : ℝ ↦ l θ x t i)) ∧
      ¬ DifferentiableAt ℝ (fun θ : ℝ ↦ softplusNsfdIter g l id 1 θ (fun _ ↦ 0) 2 0) 0 := by
  intro c g l
  refine ⟨?_, ?_, ?_⟩
  · intro x t i
    dsimp [g]
    split_ifs <;> exact differentiable_const _
  · intro x t i
    dsimp [l]
    split_ifs
    · exact differentiable_const _
    · exact differentiable_id.neg
  · intro hdiff
    have hcont : ContinuousAt
        (fun θ : ℝ ↦ softplusNsfdIter g l id 1 θ (fun _ ↦ 0) 2 0) 0 :=
      hdiff.continuousAt
    have hc_pos : 0 < c := by
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      dsimp [c]
      positivity
    have hx1 : ∀ θ : ℝ, softplusNsfdIter g l id 1 θ (fun _ ↦ 0) 1 0 =
        Real.log 2 / (1 + Real.softplus (-θ)) := by
      intro θ
      have hnot : ¬ c < (0 : ℝ) := not_lt.mpr hc_pos.le
      rw [softplusNsfdIter_succ, softplusNsfdIter_zero, softplusNsfdStep_apply,
        softplusGain_apply, softplusLoss_apply]
      dsimp [g, l]
      simp [hnot, Real.softplus_zero]
    have hx1_le : ∀ θ : ℝ, θ ≤ 0 → softplusNsfdIter g l id 1 θ (fun _ ↦ 0) 1 0 ≤ c := by
      intro θ hθ
      rw [hx1]
      dsimp [c]
      have hsp : Real.log 2 ≤ Real.softplus (-θ) := by
        rw [← Real.softplus_zero]
        exact Real.strictMono_softplus.monotone (by linarith)
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      exact div_le_div_of_nonneg_left hlog2.le (by positivity) (by linarith)
    have hx1_gt : ∀ θ : ℝ, 0 < θ → c < softplusNsfdIter g l id 1 θ (fun _ ↦ 0) 1 0 := by
      intro θ hθ
      rw [hx1]
      dsimp [c]
      have hsp : Real.softplus (-θ) < Real.log 2 := by
        rw [← Real.softplus_zero]
        exact Real.strictMono_softplus (by linarith)
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hden : 0 < 1 + Real.softplus (-θ) := by linarith [Real.softplus_nonneg (-θ)]
      exact div_lt_div_of_pos_left hlog2 hden (by linarith)
    have hval_zero : softplusNsfdIter g l id 1 0 (fun _ ↦ 0) 2 0 =
        (c + Real.log 2) / (1 + Real.log 2) := by
      have hle0 := hx1_le 0 le_rfl
      have hx1_0 : softplusNsfdIter g l id 1 0 (fun _ ↦ 0) 1 0 = c := by
        rw [hx1 0]
        simp [c, Real.softplus_zero]
      change softplusNsfdStep g l id 1 ((1 : ℕ) * 1) 0
        (softplusNsfdIter g l id 1 0 (fun _ ↦ 0) 1) 0 = _
      generalize hx1_var : softplusNsfdIter g l id 1 0 (fun _ ↦ 0) 1 = x1
      rw [hx1_var] at hx1_0
      rw [softplusNsfdStep_apply, softplusGain_apply, softplusLoss_apply]
      dsimp [g, l]
      simp [hx1_0, Real.softplus_zero]
    have hval_pos : ∀ θ : ℝ, 0 < θ →
        softplusNsfdIter g l id 1 θ (fun _ ↦ 0) 2 0 =
          (softplusNsfdIter g l id 1 θ (fun _ ↦ 0) 1 0 + Real.softplus 1) / (1 + Real.log 2) := by
      intro θ hθ
      have hgt := hx1_gt θ hθ
      change softplusNsfdStep g l id 1 ((1 : ℕ) * 1) θ
        (softplusNsfdIter g l id 1 θ (fun _ ↦ 0) 1) 0 = _
      generalize hx1_var : softplusNsfdIter g l id 1 θ (fun _ ↦ 0) 1 = x1
      rw [hx1_var] at hgt
      rw [softplusNsfdStep_apply, softplusGain_apply, softplusLoss_apply]
      dsimp [g, l]
      simp [hgt, Real.softplus_zero]
    have hx1_cont : ContinuousAt
        (fun θ : ℝ ↦ softplusNsfdIter g l id 1 θ (fun _ ↦ 0) 1 0) 0 := by
      have hfun : (fun θ : ℝ ↦ softplusNsfdIter g l id 1 θ (fun _ ↦ 0) 1 0) =
          fun θ : ℝ ↦ Real.log 2 / (1 + Real.softplus (-θ)) := funext hx1
      rw [hfun]
      refine ContinuousAt.div continuousAt_const ?_ ?_
      · exact continuousAt_const.add
          (Real.continuous_softplus.continuousAt.comp continuous_neg.continuousAt)
      · linarith [Real.softplus_nonneg (-(0 : ℝ))]
    have hx1_0 : softplusNsfdIter g l id 1 0 (fun _ ↦ 0) 1 0 = c := by
      rw [hx1 0]; simp [c, Real.softplus_zero]
    have hlim_rhs : Filter.Tendsto
        (fun θ : ℝ ↦ (softplusNsfdIter g l id 1 θ (fun _ ↦ 0) 1 0 + Real.softplus 1) /
          (1 + Real.log 2))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds ((c + Real.softplus 1) / (1 + Real.log 2))) := by
      rw [← hx1_0]
      exact ((hx1_cont.continuousWithinAt.add continuousWithinAt_const).div_const _)
    have hlim_lhs : Filter.Tendsto
        (fun θ : ℝ ↦ softplusNsfdIter g l id 1 θ (fun _ ↦ 0) 2 0)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds ((c + Real.softplus 1) / (1 + Real.log 2))) := by
      refine hlim_rhs.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with θ (hθ : 0 < θ)
      exact (hval_pos θ hθ).symm
    have hlim_cont : Filter.Tendsto
        (fun θ : ℝ ↦ softplusNsfdIter g l id 1 θ (fun _ ↦ 0) 2 0)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds ((c + Real.log 2) / (1 + Real.log 2))) := by
      rw [← hval_zero]
      exact hcont.continuousWithinAt
    have heq := tendsto_nhds_unique hlim_lhs hlim_cont
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hsp_lt : Real.log 2 < Real.softplus 1 := by
      rw [← Real.softplus_zero]
      exact Real.strictMono_softplus zero_lt_one
    have hlt : (c + Real.log 2) / (1 + Real.log 2) < (c + Real.softplus 1) / (1 + Real.log 2) :=
      div_lt_div_of_pos_right (by linarith) (by positivity)
    linarith

end Papers.arxiv_2607_10858
