module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Luthfi Shahab, Gabriella Alfa
   Indahsari, Imam Mukhlash, Hadi Susanto, "Hybrid Joint-Selective Optimization: Reduced-Space
   Levenberg-Marquardt Refinement of Low-Dimensional Parameters of Interest", arXiv:2609.37308,
   https://arxiv.org/abs/2609.37308. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2609_37308.Defs
public import Papers.arxiv_2609_37308.Descent

/-!
# High-Dimensional Nonlinear Black-Scholes Equation via DeepBSDE and HJSO

This module formalizes the high-dimensional nonlinear Black-Scholes default-risk pricing problem
discretized by the Deep Backward Stochastic Differential Equation (DeepBSDE) Euler-Maruyama
scheme and solved via Hybrid Joint-Selective Optimization (HJSO), where the neural-network
policy parameters form the remaining block and the scalar initial claim value `u₀ = u(0, X₀)`
is the single parameter of interest (POI).

## Main declarations

- `defaultIntensity`: piecewise-linear default intensity `Q(u)` interpolating between `γ^h`
  below `v^h` and `γ^l` above `v^l`, with boundary values, continuity, antitonicity, and range.
- `bsBenchmarkDefaultIntensity`: concrete benchmark default intensity (`v^h = 50`, `v^l = 70`,
  `γ^h = 0.2`, `γ^l = 0.02`), its continuity, antitonicity, and `[0.02, 0.2]` range.
- `gbmDrift`, `gbmVolatility`, `bsDefaultGenerator`, `bsTerminalPayoff`, `bsInitialState`:
  geometric Brownian motion coefficients, nonlinear default-risk generator, minimum-asset
  European terminal payoff, and benchmark initial asset state.
- `bsdeControlProcess`, `deepbsdeForwardStep`, `deepbsdeBackwardStep`, `deepbsdeForwardRollout`,
  `deepbsdeTerminalState`: BSDE volatility-gradient process, discrete Euler-Maruyama forward and
  backward propagation, and continuity in the initial value `u₀`.
- `deepbsdeResidualVec`, `deepbsdeJointLoss`, `deepbsdeReducedObj`: sample-trajectory terminal
  residual vector, mean-squared joint loss, and reduced selective least-squares objective.
- `deepbsde_selective_compatible`, `deepbsde_hjsoCycle_descent`: selective objective
  compatibility (`c = 2 / m > 0`, `C = 0`) and cycle-wise HJSO descent on the default-risk
  DeepBSDE formulation.

## Source correspondence

- `main.tex` (`arXiv:2609.37308`, Section 3.3, lines 1540-1905):
  - Equation `eq:blackscholes_forward_sde` (lines 1556-1565): `gbmDrift`, `gbmVolatility`.
  - Equation `eq:blackscholes_default` (lines 1567-1583): `bsDefaultGenerator`,
    `bsDefaultGenerator_continuous`.
  - Equation `eq:default_intensity` (lines 1586-1605): `defaultIntensity`,
    `defaultIntensity_of_lt_vh`, `defaultIntensity_at_vh`, `defaultIntensity_at_vl`,
    `defaultIntensity_of_ge_vl`, `defaultIntensity_continuous`, `defaultIntensity_antitone`,
    `defaultIntensity_mem_Icc`.
  - Equations `eq:blackscholes_parameters1`–`eq:blackscholes_parameters2` (lines 1609-1631):
    `bsBenchmarkDefaultIntensity`, `bsBenchmarkDefaultIntensity_continuous`,
    `bsBenchmarkDefaultIntensity_mem_Icc`.
  - Equations `eq:blackscholes_terminal_payoff`–`eq:blackscholes_initial_state` (lines 1633-1648):
    `bsTerminalPayoff`, `bsInitialState`.
  - Equations `eq:YZ_definition`–`eq:deepbsde_backward_discrete` (lines 1658-1714):
    `bsdeControlProcess`, `deepbsdeForwardStep`, `deepbsdeBackwardStep`,
    `deepbsdeForwardRollout`, `deepbsdeTerminalState`, `deepbsdeTerminalState_continuous`.
  - Equations `eq:deepbsde_loss`–`eq:deepbsde_special_jacobian` (lines 1731-1838):
    `deepbsdeResidualVec`, `deepbsdeJointLoss`, `deepbsdeReducedObj`,
    `deepbsde_selective_compatible`, `deepbsde_lmNormalMatrix_zero_zero`,
    `deepbsde_hjsoCycle_descent`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_37308

open scoped Matrix

/-! ### Piecewise-linear default intensity -/

/-- Piecewise-linear default intensity `Q(u)` taking constant value `gh` for `u < vh`,
interpolating linearly from `gh` to `gl` on `[vh, vl)`, and taking constant value `gl`
for `u ≥ vl`. -/
noncomputable def defaultIntensity (vh vl gh gl u : ℝ) : ℝ :=
  if u < vh then gh
  else if u < vl then gh + ((gl - gh) / (vl - vh)) * (u - vh)
  else gl

theorem defaultIntensity_def (vh vl gh gl : ℝ) :
    defaultIntensity vh vl gh gl = fun u ↦
      if u < vh then gh else if u < vl then gh + ((gl - gh) / (vl - vh)) * (u - vh) else gl := by
  unfold defaultIntensity; rfl

theorem defaultIntensity_apply (vh vl gh gl u : ℝ) :
    defaultIntensity vh vl gh gl u =
      if u < vh then gh else if u < vl then gh + ((gl - gh) / (vl - vh)) * (u - vh) else gl := by
  unfold defaultIntensity; rfl

/-- Below the lower claim threshold `vh`, the default intensity equals `gh`. -/
theorem defaultIntensity_of_lt_vh {vh vl gh gl u : ℝ} (hu : u < vh) :
    defaultIntensity vh vl gh gl u = gh := by
  rw [defaultIntensity_apply, ite_eq_left_iff.mpr fun h ↦ absurd hu h]

/-- On the transition interval `[vh, vl)`, the default intensity is the linear interpolant. -/
theorem defaultIntensity_of_vh_le_lt_vl {vh vl gh gl u : ℝ} (hvh : vh ≤ u) (hvl : u < vl) :
    defaultIntensity vh vl gh gl u = gh + ((gl - gh) / (vl - vh)) * (u - vh) := by
  rw [defaultIntensity_apply]
  split_ifs with h1
  · linarith
  · rfl

/-- At the lower threshold `vh` (when `vh < vl`), the default intensity evaluates to `gh`. -/
theorem defaultIntensity_at_vh {vh vl gh gl : ℝ} (hvl : vh < vl) :
    defaultIntensity vh vl gh gl vh = gh := by
  rw [defaultIntensity_of_vh_le_lt_vl le_rfl hvl]; ring

/-- Above or at the upper threshold `vl` (when `vh < vl`), the default intensity equals `gl`. -/
theorem defaultIntensity_of_ge_vl {vh vl gh gl u : ℝ} (hvl : vh < vl) (hu : vl ≤ u) :
    defaultIntensity vh vl gh gl u = gl := by
  rw [defaultIntensity_apply]
  split_ifs with h1 h2 <;> linarith

/-- At the upper threshold `vl` (when `vh < vl`), the default intensity evaluates to `gl`. -/
theorem defaultIntensity_at_vl {vh vl gh gl : ℝ} (hvl : vh < vl) :
    defaultIntensity vh vl gh gl vl = gl :=
  defaultIntensity_of_ge_vl hvl le_rfl

private theorem defaultIntensity_eq_clamp {vh vl gh gl : ℝ} (hvl : vh < vl) :
    defaultIntensity vh vl gh gl =
      fun u ↦ gh + ((gl - gh) / (vl - vh)) * (min (max u vh) vl - vh) := by
  ext u
  rw [defaultIntensity_apply]
  split_ifs with h1 h2
  · rw [max_eq_right h1.le, min_eq_left hvl.le]; ring
  · rw [max_eq_left (not_lt.mp h1), min_eq_left h2.le]
  · rw [max_eq_left (not_lt.mp h1), min_eq_right (not_lt.mp h2),
      div_mul_cancel₀ (gl - gh) (sub_ne_zero.mpr hvl.ne')]
    ring

/-- When `vh < vl`, `defaultIntensity vh vl gh gl` is continuous on `ℝ`. -/
theorem defaultIntensity_continuous {vh vl gh gl : ℝ} (hvl : vh < vl) :
    Continuous (defaultIntensity vh vl gh gl) := by
  rw [defaultIntensity_eq_clamp hvl]
  exact continuous_const.add (continuous_const.mul
    (((continuous_id.max continuous_const).min continuous_const).sub continuous_const))

/-- When `vh < vl` and `gl ≤ gh`, `defaultIntensity vh vl gh gl` is antitone on `ℝ`. -/
theorem defaultIntensity_antitone {vh vl gh gl : ℝ} (hvl : vh < vl) (hgl : gl ≤ gh) :
    Antitone (defaultIntensity vh vl gh gl) := by
  rw [defaultIntensity_eq_clamp hvl]
  intro u₁ u₂ hu
  have hclamp : min (max u₁ vh) vl - vh ≤ min (max u₂ vh) vl - vh :=
    sub_le_sub_right (min_le_min_right vl (max_le_max_right vh hu)) vh
  have hslope : (gl - gh) / (vl - vh) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hgl) (sub_nonneg.mpr hvl.le)
  linarith [mul_le_mul_of_nonpos_left hclamp hslope]

/-- When `vh < vl` and `gl ≤ gh`, `defaultIntensity vh vl gh gl u` lies in `[gl, gh]`. -/
theorem defaultIntensity_mem_Icc {vh vl gh gl : ℝ} (hvl : vh < vl) (hgl : gl ≤ gh) (u : ℝ) :
    defaultIntensity vh vl gh gl u ∈ Set.Icc gl gh := by
  have hant := defaultIntensity_antitone hvl hgl
  refine ⟨?_, ?_⟩
  · rcases le_total u vl with huvl | hvlu
    · simpa [defaultIntensity_at_vl hvl] using hant huvl
    · rw [defaultIntensity_of_ge_vl hvl hvlu]
  · rcases lt_or_ge u vh with huvh | hvhu
    · rw [defaultIntensity_of_lt_vh huvh]
    · simpa [defaultIntensity_at_vh hvl] using hant hvhu

/-- Concrete benchmark default intensity (`v^h = 50`, `v^l = 70`, `γ^h = 0.2`, `γ^l = 0.02`). -/
noncomputable def bsBenchmarkDefaultIntensity (u : ℝ) : ℝ :=
  defaultIntensity 50 70 0.2 0.02 u

theorem bsBenchmarkDefaultIntensity_def :
    bsBenchmarkDefaultIntensity = defaultIntensity 50 70 0.2 0.02 := by
  unfold bsBenchmarkDefaultIntensity; rfl

@[simp]
theorem bsBenchmarkDefaultIntensity_apply (u : ℝ) :
    bsBenchmarkDefaultIntensity u = defaultIntensity 50 70 0.2 0.02 u := by
  unfold bsBenchmarkDefaultIntensity; rfl

theorem bsBenchmarkDefaultIntensity_continuous : Continuous bsBenchmarkDefaultIntensity := by
  rw [bsBenchmarkDefaultIntensity_def]; exact defaultIntensity_continuous (by norm_num)

theorem bsBenchmarkDefaultIntensity_antitone : Antitone bsBenchmarkDefaultIntensity := by
  rw [bsBenchmarkDefaultIntensity_def]
  exact defaultIntensity_antitone (by norm_num) (by norm_num)

theorem bsBenchmarkDefaultIntensity_mem_Icc (u : ℝ) :
    bsBenchmarkDefaultIntensity u ∈ Set.Icc (0.02 : ℝ) (0.2 : ℝ) := by
  rw [bsBenchmarkDefaultIntensity_apply]
  exact defaultIntensity_mem_Icc (by norm_num) (by norm_num) u

/-! ### Nonlinear Black-Scholes generator, terminal payoff, and Euler-Maruyama DeepBSDE -/

/-- Geometric Brownian motion drift `μ(t, x) = μ̄ x` for `d` underlying assets. -/
noncomputable def gbmDrift {d : ℕ} (μBar : ℝ) (_t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  μBar • x

@[simp]
theorem gbmDrift_apply {d : ℕ} (μBar t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    gbmDrift μBar t x = μBar • x := by
  unfold gbmDrift; rfl

/-- Geometric Brownian motion diagonal volatility matrix `σ(t, x) = diag(σ̄ x₁, …, σ̄ x_d)`. -/
noncomputable def gbmVolatility {d : ℕ} (σBar : ℝ) (_t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.diagonal (fun i ↦ σBar * x.ofLp i)

@[simp]
theorem gbmVolatility_apply {d : ℕ} (σBar t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    gbmVolatility σBar t x = Matrix.diagonal (fun i ↦ σBar * x.ofLp i) := by
  unfold gbmVolatility; rfl

/-- Nonlinear Black-Scholes default-risk BSDE generator `f(u) = -(1 - δ) Q(u) u - R u`. -/
noncomputable def bsDefaultGenerator (delta R vh vl gh gl u : ℝ) : ℝ :=
  -(1 - delta) * defaultIntensity vh vl gh gl u * u - R * u

theorem bsDefaultGenerator_def (delta R vh vl gh gl : ℝ) :
    bsDefaultGenerator delta R vh vl gh gl =
      fun u ↦ -(1 - delta) * defaultIntensity vh vl gh gl u * u - R * u := by
  unfold bsDefaultGenerator; rfl

@[simp]
theorem bsDefaultGenerator_apply (delta R vh vl gh gl u : ℝ) :
    bsDefaultGenerator delta R vh vl gh gl u =
      -(1 - delta) * defaultIntensity vh vl gh gl u * u - R * u := by
  unfold bsDefaultGenerator; rfl

/-- When `vh < vl`, the nonlinear Black-Scholes default generator is continuous in `u`. -/
theorem bsDefaultGenerator_continuous {delta R vh vl gh gl : ℝ} (hvl : vh < vl) :
    Continuous (bsDefaultGenerator delta R vh vl gh gl) := by
  rw [bsDefaultGenerator_def]
  exact ((continuous_const.mul (defaultIntensity_continuous hvl)).mul continuous_id).sub
    (continuous_const.mul continuous_id)

/-- Minimum-asset European claim terminal payoff `g(x) = min_{1 ≤ i ≤ d} x_i` (`d ≥ 1`). -/
def bsTerminalPayoff {d : ℕ} [NeZero d] (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Finset.inf' Finset.univ Finset.univ_nonempty (fun i ↦ x.ofLp i)

theorem bsTerminalPayoff_def {d : ℕ} [NeZero d] :
    (bsTerminalPayoff : EuclideanSpace ℝ (Fin d) → ℝ) =
      fun x ↦ Finset.inf' Finset.univ Finset.univ_nonempty (fun i ↦ x.ofLp i) := by
  unfold bsTerminalPayoff; rfl

@[simp]
theorem bsTerminalPayoff_apply {d : ℕ} [NeZero d] (x : EuclideanSpace ℝ (Fin d)) :
    bsTerminalPayoff x = Finset.inf' Finset.univ Finset.univ_nonempty (fun i ↦ x.ofLp i) := by
  unfold bsTerminalPayoff; rfl

theorem bsTerminalPayoff_le {d : ℕ} [NeZero d] (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    bsTerminalPayoff x ≤ x.ofLp i :=
  Finset.inf'_le _ (Finset.mem_univ i)

theorem le_bsTerminalPayoff_iff {d : ℕ} [NeZero d] {c : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    c ≤ bsTerminalPayoff x ↔ ∀ i : Fin d, c ≤ x.ofLp i := by
  simp [bsTerminalPayoff_apply]

/-- Benchmark initial underlying asset vector `X₀ = (100, …, 100)ᵀ ∈ ℝ^d`. -/
noncomputable def bsInitialState (d : ℕ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun _ ↦ (100 : ℝ))

@[simp]
theorem bsInitialState_apply (d : ℕ) :
    bsInitialState d = WithLp.toLp 2 (fun _ ↦ (100 : ℝ)) := by
  unfold bsInitialState; rfl

theorem bsTerminalPayoff_bsInitialState (d : ℕ) [NeZero d] :
    bsTerminalPayoff (bsInitialState d) = 100 := by
  simp

/-- BSDE volatility-scaled spatial gradient process `Z_t = σ(t, X_t)ᵀ ∇_x u(t, X_t)`. -/
noncomputable def bsdeControlProcess {d : ℕ}
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (gradU : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 ((σ t x)ᵀ *ᵥ (gradU t x).ofLp)

@[simp]
theorem bsdeControlProcess_apply {d : ℕ}
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (gradU : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    bsdeControlProcess σ gradU t x = WithLp.toLp 2 ((σ t x)ᵀ *ᵥ (gradU t x).ofLp) := by
  unfold bsdeControlProcess; rfl

/-- One forward Euler-Maruyama discretization step
`X_{n+1} = X_n + μ(t_n, X_n) Δt_n + σ(t_n, X_n) ΔW_n`. -/
noncomputable def deepbsdeForwardStep {d : ℕ}
    (μ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (t Δt : ℝ) (x ΔW : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  x + Δt • μ t x + WithLp.toLp 2 (σ t x *ᵥ ΔW.ofLp)

@[simp]
theorem deepbsdeForwardStep_apply {d : ℕ}
    (μ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (t Δt : ℝ) (x ΔW : EuclideanSpace ℝ (Fin d)) :
    deepbsdeForwardStep μ σ t Δt x ΔW = x + Δt • μ t x + WithLp.toLp 2 (σ t x *ᵥ ΔW.ofLp) := by
  unfold deepbsdeForwardStep; rfl

theorem deepbsdeForwardStep_gbm_ofLp {d : ℕ} (μBar σBar t Δt : ℝ)
    (x ΔW : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (deepbsdeForwardStep (gbmDrift μBar) (gbmVolatility σBar) t Δt x ΔW).ofLp i =
      x.ofLp i + μBar * x.ofLp i * Δt + σBar * x.ofLp i * ΔW.ofLp i := by
  simp [Matrix.mulVec_diagonal]; ring

/-- Multi-step forward Euler-Maruyama state trajectory starting from `x₀`. -/
noncomputable def deepbsdeForwardRollout {d : ℕ}
    (μ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (t Δt : ℕ → ℝ) (ΔW : ℕ → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d)) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => x₀
  | n + 1 =>
      deepbsdeForwardStep μ σ (t n) (Δt n) (deepbsdeForwardRollout μ σ t Δt ΔW x₀ n) (ΔW n)

@[simp]
theorem deepbsdeForwardRollout_zero {d : ℕ}
    (μ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (t Δt : ℕ → ℝ) (ΔW : ℕ → EuclideanSpace ℝ (Fin d)) (x₀ : EuclideanSpace ℝ (Fin d)) :
    deepbsdeForwardRollout μ σ t Δt ΔW x₀ 0 = x₀ := by
  simp only [deepbsdeForwardRollout]

theorem deepbsdeForwardRollout_succ {d : ℕ}
    (μ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (t Δt : ℕ → ℝ) (ΔW : ℕ → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    deepbsdeForwardRollout μ σ t Δt ΔW x₀ (n + 1) =
      deepbsdeForwardStep μ σ (t n) (Δt n) (deepbsdeForwardRollout μ σ t Δt ΔW x₀ n) (ΔW n) := by
  simp only [deepbsdeForwardRollout]

/-- One backward Euler-Maruyama discretization step
`u_{n+1} = u_n - f(t_n, X_n, u_n, Z_n) Δt_n + Z_nᵀ ΔW_n`. -/
noncomputable def deepbsdeBackwardStep {d : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t Δt : ℝ) (x : EuclideanSpace ℝ (Fin d)) (u : ℝ) (z ΔW : EuclideanSpace ℝ (Fin d)) : ℝ :=
  u - f t x u z * Δt + z.ofLp ⬝ᵥ ΔW.ofLp

@[simp]
theorem deepbsdeBackwardStep_apply {d : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t Δt : ℝ) (x : EuclideanSpace ℝ (Fin d)) (u : ℝ) (z ΔW : EuclideanSpace ℝ (Fin d)) :
    deepbsdeBackwardStep f t Δt x u z ΔW = u - f t x u z * Δt + z.ofLp ⬝ᵥ ΔW.ofLp := by
  unfold deepbsdeBackwardStep; rfl

theorem deepbsdeBackwardStep_continuous {d : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {t Δt : ℝ} {x z ΔW : EuclideanSpace ℝ (Fin d)} (hf : Continuous (fun u ↦ f t x u z)) :
    Continuous (fun u ↦ deepbsdeBackwardStep f t Δt x u z ΔW) := by
  have h : (fun u ↦ deepbsdeBackwardStep f t Δt x u z ΔW) =
      fun u ↦ u - f t x u z * Δt + z.ofLp ⬝ᵥ ΔW.ofLp :=
    funext fun u ↦ deepbsdeBackwardStep_apply f t Δt x u z ΔW
  rw [h]
  exact (continuous_id.sub (hf.mul continuous_const)).add continuous_const

/-- Multi-step DeepBSDE backward rollout over `N` steps from initial value `u₀`. -/
noncomputable def deepbsdeTerminalState {d : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t Δt : ℕ → ℝ) (X Z ΔW : ℕ → EuclideanSpace ℝ (Fin d)) : ℕ → ℝ → ℝ
  | 0, u₀ => u₀
  | n + 1, u₀ =>
      deepbsdeBackwardStep f (t n) (Δt n) (X n)
        (deepbsdeTerminalState f t Δt X Z ΔW n u₀) (Z n) (ΔW n)

@[simp]
theorem deepbsdeTerminalState_zero {d : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t Δt : ℕ → ℝ) (X Z ΔW : ℕ → EuclideanSpace ℝ (Fin d)) (u₀ : ℝ) :
    deepbsdeTerminalState f t Δt X Z ΔW 0 u₀ = u₀ := by
  simp only [deepbsdeTerminalState]

theorem deepbsdeTerminalState_succ {d : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t Δt : ℕ → ℝ) (X Z ΔW : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) (u₀ : ℝ) :
    deepbsdeTerminalState f t Δt X Z ΔW (n + 1) u₀ =
      deepbsdeBackwardStep f (t n) (Δt n) (X n)
        (deepbsdeTerminalState f t Δt X Z ΔW n u₀) (Z n) (ΔW n) := by
  simp only [deepbsdeTerminalState]

/-- If every generator slice `u ↦ f (t n) (X n) u (Z n)` (`n < N`) is continuous, then the
`N`-step DeepBSDE terminal state `u₀ ↦ deepbsdeTerminalState f t Δt X Z ΔW N u₀` is continuous. -/
theorem deepbsdeTerminalState_continuous {d : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {t Δt : ℕ → ℝ} {X Z ΔW : ℕ → EuclideanSpace ℝ (Fin d)} {N : ℕ}
    (hf : ∀ n < N, Continuous (fun u ↦ f (t n) (X n) u (Z n))) :
    Continuous (deepbsdeTerminalState f t Δt X Z ΔW N) := by
  induction N with
  | zero => exact continuous_id
  | succ n ih =>
      exact (deepbsdeBackwardStep_continuous (hf n (Nat.lt_succ_self n))).comp
        (ih fun k hk ↦ hf k (Nat.lt_succ_of_lt hk))

/-- For `bsDefaultGenerator` with `vh < vl`, `deepbsdeTerminalState` is continuous in `u₀`. -/
theorem deepbsdeTerminalState_bsDefaultGenerator_continuous {d : ℕ}
    {delta R vh vl gh gl : ℝ} (hvl : vh < vl)
    (t Δt : ℕ → ℝ) (X Z ΔW : ℕ → EuclideanSpace ℝ (Fin d)) (N : ℕ) :
    Continuous (deepbsdeTerminalState
      (fun _ _ u _ ↦ bsDefaultGenerator delta R vh vl gh gl u) t Δt X Z ΔW N) :=
  deepbsdeTerminalState_continuous fun _ _ ↦ bsDefaultGenerator_continuous hvl

/-! ### DeepBSDE joint loss, selective reduced objective, and cycle-wise HJSO descent -/

/-- Sample-trajectory terminal residual vector `r(θ_nn, θ_poi) ∈ ℝ^m` with entries
`r_k = u_N^{(k)}(θ_nn, θ_poi) - g(X_N^{(k)})`. -/
noncomputable def deepbsdeResidualVec {p m : ℕ}
    (terminalPred : EuclideanSpace ℝ (Fin p) → Fin m → EuclideanSpace ℝ (Fin 1) → ℝ)
    (payoffSample : Fin m → ℝ) (θnn : EuclideanSpace ℝ (Fin p))
    (θpoi : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun k ↦ terminalPred θnn k θpoi - payoffSample k)

@[simp]
theorem deepbsdeResidualVec_apply {p m : ℕ}
    (terminalPred : EuclideanSpace ℝ (Fin p) → Fin m → EuclideanSpace ℝ (Fin 1) → ℝ)
    (payoffSample : Fin m → ℝ) (θnn : EuclideanSpace ℝ (Fin p))
    (θpoi : EuclideanSpace ℝ (Fin 1)) :
    deepbsdeResidualVec terminalPred payoffSample θnn θpoi =
      WithLp.toLp 2 (fun k ↦ terminalPred θnn k θpoi - payoffSample k) := by
  unfold deepbsdeResidualVec; rfl

/-- DeepBSDE mean-squared joint loss `L(θ_nn, u₀) = (1 / m) ‖r(θ_nn, u₀)‖₂²`. -/
noncomputable def deepbsdeJointLoss {p m : ℕ}
    (terminalPred : EuclideanSpace ℝ (Fin p) → Fin m → EuclideanSpace ℝ (Fin 1) → ℝ)
    (payoffSample : Fin m → ℝ) (θ : ParamVec p 1) : ℝ :=
  (1 / (m : ℝ)) *
    ‖deepbsdeResidualVec terminalPred payoffSample (remBlock θ) (poiBlock θ)‖ ^ 2

@[simp]
theorem deepbsdeJointLoss_apply {p m : ℕ}
    (terminalPred : EuclideanSpace ℝ (Fin p) → Fin m → EuclideanSpace ℝ (Fin 1) → ℝ)
    (payoffSample : Fin m → ℝ) (θ : ParamVec p 1) :
    deepbsdeJointLoss terminalPred payoffSample θ =
      (1 / (m : ℝ)) *
        ‖deepbsdeResidualVec terminalPred payoffSample (remBlock θ) (poiBlock θ)‖ ^ 2 := by
  unfold deepbsdeJointLoss; rfl

/-- Equivalence between `(1 / m) ‖r‖₂²` and `(1 / m) ∑_{k=1}^m (u_N^{(k)} - g(X_N^{(k)}))²`. -/
theorem deepbsdeJointLoss_eq_sum_sq {p m : ℕ}
    (terminalPred : EuclideanSpace ℝ (Fin p) → Fin m → EuclideanSpace ℝ (Fin 1) → ℝ)
    (payoffSample : Fin m → ℝ) (θ : ParamVec p 1) :
    deepbsdeJointLoss terminalPred payoffSample θ =
      (1 / (m : ℝ)) *
        ∑ k : Fin m, (terminalPred (remBlock θ) k (poiBlock θ) - payoffSample k) ^ 2 := by
  rw [deepbsdeJointLoss_apply, EuclideanSpace.norm_sq_eq]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [Real.norm_eq_abs, sq_abs]

/-- Reduced selective least-squares objective `Φ(u₀) = (1 / 2) ‖r(θ̄_nn, u₀)‖₂²`. -/
noncomputable def deepbsdeReducedObj {p m : ℕ}
    (terminalPred : EuclideanSpace ℝ (Fin p) → Fin m → EuclideanSpace ℝ (Fin 1) → ℝ)
    (payoffSample : Fin m → ℝ) (θnn : EuclideanSpace ℝ (Fin p))
    (θpoi : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  reducedLeastSquaresObj (deepbsdeResidualVec terminalPred payoffSample θnn θpoi)

@[simp]
theorem deepbsdeReducedObj_apply {p m : ℕ}
    (terminalPred : EuclideanSpace ℝ (Fin p) → Fin m → EuclideanSpace ℝ (Fin 1) → ℝ)
    (payoffSample : Fin m → ℝ) (θnn : EuclideanSpace ℝ (Fin p))
    (θpoi : EuclideanSpace ℝ (Fin 1)) :
    deepbsdeReducedObj terminalPred payoffSample θnn θpoi =
      reducedLeastSquaresObj (deepbsdeResidualVec terminalPred payoffSample θnn θpoi) := by
  unfold deepbsdeReducedObj; rfl

theorem deepbsdeJointLoss_recombineBlock {p m : ℕ}
    (terminalPred : EuclideanSpace ℝ (Fin p) → Fin m → EuclideanSpace ℝ (Fin 1) → ℝ)
    (payoffSample : Fin m → ℝ) (θnn : EuclideanSpace ℝ (Fin p))
    (θpoi : EuclideanSpace ℝ (Fin 1)) :
    deepbsdeJointLoss terminalPred payoffSample (recombineBlock θnn θpoi) =
      (2 / (m : ℝ)) * deepbsdeReducedObj terminalPred payoffSample θnn θpoi := by
  rw [deepbsdeJointLoss_apply, remBlock_recombineBlock, poiBlock_recombineBlock,
    deepbsdeReducedObj_apply, reducedLeastSquaresObj_apply]
  ring

/-- For `0 < m`, `deepbsdeJointLoss` and `deepbsdeResidualVec` satisfy `IsSelectiveCompatible`
with scaling constant `c = 2 / m > 0` and offset `C = 0`. -/
theorem deepbsde_selective_compatible {p m : ℕ} (hm : 0 < m)
    (terminalPred : EuclideanSpace ℝ (Fin p) → Fin m → EuclideanSpace ℝ (Fin 1) → ℝ)
    (payoffSample : Fin m → ℝ) (θnn : EuclideanSpace ℝ (Fin p)) :
    IsSelectiveCompatible
      (deepbsdeJointLoss terminalPred payoffSample)
      (deepbsdeResidualVec terminalPred payoffSample) θnn := by
  rw [isSelectiveCompatible_def]
  refine ⟨2 / (m : ℝ), 0, div_pos zero_lt_two (Nat.cast_pos.mpr hm), fun θpoi ↦ ?_⟩
  rw [add_zero, ← deepbsdeReducedObj_apply, deepbsdeJointLoss_recombineBlock]

/-- Because `θ_poi = u₀ ∈ ℝ¹` is scalar, the selective LM normal matrix is `1 × 1` with entry
`(∑_k (J_poi k 0)²) + μ`. -/
theorem deepbsde_lmNormalMatrix_zero_zero {m : ℕ} (Jpoi : Matrix (Fin m) (Fin 1) ℝ) (μ : ℝ) :
    lmNormalMatrix Jpoi μ 0 0 = (∑ k : Fin m, Jpoi k 0 ^ 2) + μ := by
  rw [lmNormalMatrix_apply]
  simp [Matrix.mul_apply, sq]

/-- Multi-step default-risk Black-Scholes DeepBSDE terminal prediction across `m` simulated
trajectories with neural-network control policy `net` and scalar POI `θpoi 0 = u₀`. -/
noncomputable def bsDeepbsdeTerminalPred {p d m : ℕ} (delta R vh vl gh gl : ℝ)
    (t Δt : Fin m → ℕ → ℝ) (X ΔW : Fin m → ℕ → EuclideanSpace ℝ (Fin d))
    (net : EuclideanSpace ℝ (Fin p) → ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (N : ℕ) (θnn : EuclideanSpace ℝ (Fin p)) (k : Fin m)
    (θpoi : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  deepbsdeTerminalState (fun _ _ u _ ↦ bsDefaultGenerator delta R vh vl gh gl u)
    (t k) (Δt k) (X k) (fun n ↦ net θnn n (X k n)) (ΔW k) N (θpoi.ofLp 0)

@[simp]
theorem bsDeepbsdeTerminalPred_apply {p d m : ℕ} (delta R vh vl gh gl : ℝ)
    (t Δt : Fin m → ℕ → ℝ) (X ΔW : Fin m → ℕ → EuclideanSpace ℝ (Fin d))
    (net : EuclideanSpace ℝ (Fin p) → ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (N : ℕ) (θnn : EuclideanSpace ℝ (Fin p)) (k : Fin m)
    (θpoi : EuclideanSpace ℝ (Fin 1)) :
    bsDeepbsdeTerminalPred delta R vh vl gh gl t Δt X ΔW net N θnn k θpoi =
      deepbsdeTerminalState (fun _ _ u _ ↦ bsDefaultGenerator delta R vh vl gh gl u)
        (t k) (Δt k) (X k) (fun n ↦ net θnn n (X k n)) (ΔW k) N (θpoi.ofLp 0) := by
  unfold bsDeepbsdeTerminalPred; rfl

/-- When `vh < vl`, the reduced selective objective for the default-risk Black-Scholes DeepBSDE
formulation is continuous in the scalar POI block `θpoi`. -/
theorem bsDeepbsdeReducedObj_continuous {p d m : ℕ} {delta R vh vl gh gl : ℝ} (hvl : vh < vl)
    (t Δt : Fin m → ℕ → ℝ) (X ΔW : Fin m → ℕ → EuclideanSpace ℝ (Fin d))
    (net : EuclideanSpace ℝ (Fin p) → ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (N : ℕ) (payoffSample : Fin m → ℝ) (θnn : EuclideanSpace ℝ (Fin p)) :
    Continuous (deepbsdeReducedObj
      (bsDeepbsdeTerminalPred delta R vh vl gh gl t Δt X ΔW net N) payoffSample θnn) := by
  have hcoord : Continuous (fun θpoi : EuclideanSpace ℝ (Fin 1) ↦ θpoi.ofLp 0) :=
    (continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)
  have hres : Continuous (deepbsdeResidualVec
      (bsDeepbsdeTerminalPred delta R vh vl gh gl t Δt X ΔW net N) payoffSample θnn) := by
    have hfun : deepbsdeResidualVec
        (bsDeepbsdeTerminalPred delta R vh vl gh gl t Δt X ΔW net N) payoffSample θnn =
        fun θpoi ↦ WithLp.toLp 2 (fun k ↦
          bsDeepbsdeTerminalPred delta R vh vl gh gl t Δt X ΔW net N θnn k θpoi -
            payoffSample k) :=
      funext fun θpoi ↦ deepbsdeResidualVec_apply _ _ _ _
    rw [hfun]
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k ↦ ?_)
    exact ((deepbsdeTerminalState_bsDefaultGenerator_continuous hvl
      (t k) (Δt k) (X k) (fun n ↦ net θnn n (X k n)) (ΔW k) N).comp hcoord).sub continuous_const
  have h : deepbsdeReducedObj
      (bsDeepbsdeTerminalPred delta R vh vl gh gl t Δt X ΔW net N) payoffSample θnn =
      fun θpoi ↦ (1 / 2 : ℝ) *
        ‖deepbsdeResidualVec (bsDeepbsdeTerminalPred delta R vh vl gh gl t Δt X ΔW net N)
          payoffSample θnn θpoi‖ ^ 2 := by
    ext θpoi; rw [deepbsdeReducedObj_apply, reducedLeastSquaresObj_apply]
  rw [h]
  exact continuous_const.mul ((continuous_norm.comp hres).pow 2)

/-- Concrete cycle-wise descent and reduced-objective continuity for one outer HJSO cycle on
the default-risk Black-Scholes DeepBSDE formulation (`m ≥ 1`, `vh < vl`). -/
theorem deepbsde_hjsoCycle_descent {p d m : ℕ} [NeZero d]
    {delta R vh vl gh gl : ℝ} (hm : 1 ≤ m) (hvl : vh < vl)
    {t Δt : Fin m → ℕ → ℝ} {X ΔW : Fin m → ℕ → EuclideanSpace ℝ (Fin d)}
    {net : EuclideanSpace ℝ (Fin p) → ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {N : ℕ}
    {foUpdate : ParamVec p 1 → ParamVec p 1} {stopFO : ParamVec p 1 → Bool}
    {lmUpdate : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    {stopLM : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin 1) → Bool}
    {tFO tLM : ℕ} {θ : ParamVec p 1}
    (hJoint :
      deepbsdeJointLoss
        (bsDeepbsdeTerminalPred delta R vh vl gh gl t Δt X ΔW net N)
        (fun k ↦ bsTerminalPayoff (X k N)) (foPhase foUpdate stopFO tFO θ) ≤
      deepbsdeJointLoss
        (bsDeepbsdeTerminalPred delta R vh vl gh gl t Δt X ΔW net N)
        (fun k ↦ bsTerminalPayoff (X k N)) θ)
    (hSel :
      deepbsdeReducedObj
        (bsDeepbsdeTerminalPred delta R vh vl gh gl t Δt X ΔW net N)
        (fun k ↦ bsTerminalPayoff (X k N)) (remBlock (foPhase foUpdate stopFO tFO θ))
        (lmPhase lmUpdate stopLM (remBlock (foPhase foUpdate stopFO tFO θ)) tLM
          (poiBlock (foPhase foUpdate stopFO tFO θ))) ≤
      deepbsdeReducedObj
        (bsDeepbsdeTerminalPred delta R vh vl gh gl t Δt X ΔW net N)
        (fun k ↦ bsTerminalPayoff (X k N)) (remBlock (foPhase foUpdate stopFO tFO θ))
        (poiBlock (foPhase foUpdate stopFO tFO θ))) :
    Continuous (deepbsdeReducedObj
      (bsDeepbsdeTerminalPred delta R vh vl gh gl t Δt X ΔW net N)
      (fun k ↦ bsTerminalPayoff (X k N)) (remBlock (foPhase foUpdate stopFO tFO θ))) ∧
    deepbsdeJointLoss
      (bsDeepbsdeTerminalPred delta R vh vl gh gl t Δt X ΔW net N)
      (fun k ↦ bsTerminalPayoff (X k N)) (hjsoCycle foUpdate stopFO lmUpdate stopLM tFO tLM θ) ≤
    deepbsdeJointLoss
      (bsDeepbsdeTerminalPred delta R vh vl gh gl t Δt X ΔW net N)
      (fun k ↦ bsTerminalPayoff (X k N)) θ := by
  refine ⟨bsDeepbsdeReducedObj_continuous hvl t Δt X ΔW net N _ _, ?_⟩
  rw [deepbsdeReducedObj_apply, deepbsdeReducedObj_apply] at hSel
  exact conditional_cyclewise_descent hJoint
    (deepbsde_selective_compatible (Nat.pos_of_ne_zero (by omega)) _ _ _) hSel

end Papers.arxiv_2609_37308
