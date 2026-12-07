module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anand Srinivasan, Jose E. Castillo, "High
   Order Mimetic Symplectic Methods For Hamiltonian Systems", arXiv:2310.04998 (v1),
   https://arxiv.org/abs/2310.04998. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_04998.MimeticAccuracy4
public import Papers.arxiv_2310_04998.MimeticBoundary4
public import Papers.arxiv_2310_04998.RelaxationRungeKutta
public import Papers.arxiv_2310_04998.SymplecticIntegrators
public import Papers.arxiv_2310_04998.WaveHamiltonian

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Numerical Examples: 1D Wave Equation Joint Non-Vacuity and Nonlinear Shallow Water Equations

This module formalizes the mathematical content of Section 4 ("Numerical Examples", lines 301–357,
Eqs. 37–38) of Srinivasan and Castillo, *High Order Mimetic Symplectic Methods For Hamiltonian
Systems* (`arXiv:2310.04998v1`), under standard Lean axioms:

1. **Section 4.1 (Example 1 — 1D Wave Equation, lines 302–332)**:
   - Gaussian initial displacement $u_0(x) = \exp(-100(x - 0.5)^2)$ and zero initial velocity
     $v_0(x) = 0$, with strict positivity of the continuum wave Hamiltonian
     $\mathcal{H}(u_0, v_0) > 0$ (`continuumWaveEnergy_waveExample1_pos`).
   - Joint non-vacuity witness (`wave_mimetic_symplectic_joint_witness`) instantiating the
     fourth-order Corbino–Castillo mimetic spatial operators (`N = 12`), positive quadrature
     weights, non-empty interior duality range (`6 ≤ k ≤ N - 5`), discrete wave energy,
     Relaxation Runge–Kutta conservation, and fourth-order symplectic integrators
     (`forestRuthStep`, `pefrlParamStep`, `comp4Step`) simultaneously on non-degenerate initial
     data.
2. **Section 4.2 (Example 2 — 1D Nonlinear Shallow Water Equations, lines 333–357, Eqs. 37–38)**:
   - Continuum shallow-water mass $\int_a^b \eta\,\mathrm{d}x$ and Hamiltonian
     $\mathcal{H}_{SW}(\eta, u) = \frac{1}{2}\int_a^b [g \eta^2 + (D + \eta) u^2]\,\mathrm{d}x$,
     together with exact time-invariance (`hasDerivAt_shallowWaterMass_eq_zero`,
     `hasDerivAt_shallowWaterEnergy_eq_zero`) under $\eta_t + ((D + \eta)u)_x = 0$,
     $u_t + g \eta_x + u u_x = 0$, and Dirichlet boundary conditions $u(a, t) = u(b, t) = 0$.
   - Explicit counterexample (`exists_shallowWaterEnergy_literalEq37_not_conserved`) showing that
     the literal printed momentum equation $u_t + g(\nabla \cdot u) + (u \cdot \nabla)u = 0$ in
     Eq. (37) fails to conserve $\mathcal{H}_{SW}$.
   - Coupled semi-discrete mimetic shallow-water system (Eq. 38) on
     $\hat{\mathcal{C}} \times \mathcal{N} = \mathbb{R}^{N+2} \times \mathbb{R}^{N+1}$
     (`shallowWaterDiscreteEtaRhs`, `shallowWaterDiscreteURhs`, `shallowWaterDiscreteRhs`),
     lake-at-rest equilibrium (`shallowWaterDiscreteRhs_const_zero`), and exact discrete mass
     conservation $\frac{\mathrm{d}}{\mathrm{d}t}\langle \mathbf{1}, \mathbf{e}\rangle_{Q_4} = 0$
     (`hasDerivAt_discreteShallowWaterMass_corbino4_eq_zero`).
   - Strict depth positivity and positive Hamiltonian for Example 2's Gaussian initial condition
     $\eta_0(x) = 1 + 0.1\exp(-x^2)$, $u_0(x) = 0$, $D = g = 1$ on $[-30, 30]$
     (`shallowWaterExample2_depth_pos`, `shallowWaterEnergy_shallowWaterExample2_pos`).

## Main declarations

- `Papers.«arxiv-2310.04998».waveExample1U0`, `Papers.«arxiv-2310.04998».waveExample1V0`,
  `Papers.«arxiv-2310.04998».continuumWaveEnergy_waveExample1_pos`,
  `Papers.«arxiv-2310.04998».wave_mimetic_symplectic_joint_witness`
- `Papers.«arxiv-2310.04998».shallowWaterMass`, `Papers.«arxiv-2310.04998».shallowWaterEnergy`,
  `Papers.«arxiv-2310.04998».shallowWaterEnergy_nonneg`,
  `Papers.«arxiv-2310.04998».hasDerivAt_shallowWaterMass_eq_zero`,
  `Papers.«arxiv-2310.04998».hasDerivAt_shallowWaterEnergy_eq_zero`,
  `Papers.«arxiv-2310.04998».exists_shallowWaterEnergy_literalEq37_not_conserved`
- `Papers.«arxiv-2310.04998».shallowWaterDiscreteEtaRhs`,
  `Papers.«arxiv-2310.04998».shallowWaterDiscreteURhs`,
  `Papers.«arxiv-2310.04998».shallowWaterDiscreteRhs`,
  `Papers.«arxiv-2310.04998».shallowWaterDiscreteRhs_const_zero`,
  `Papers.«arxiv-2310.04998».hasDerivAt_discreteShallowWaterMass_corbino4_eq_zero`,
  `Papers.«arxiv-2310.04998».shallowWaterExample2Eta0`,
  `Papers.«arxiv-2310.04998».shallowWaterExample2U0`,
  `Papers.«arxiv-2310.04998».shallowWaterEnergy_shallowWaterExample2_pos`

## Source correspondence

- `SymplecticMethods_Report.tex`, Section 4.1 ("Example 1 - Wave equation", lines 302–332) and
  Section 4.2 ("Example 2 - Nonlinear Shallow Water Equations", lines 333–357, Eqs. 37–38).
  See `README.md` (`## Formalization Notes`) for notes on the Example 1 spatial domain and the
  shallow-water momentum pressure-gradient term.
-/

public section

namespace Papers.arxiv_2310_04998

open MeasureTheory Set Filter Matrix
open scoped Topology Interval

/-! ### Part 1: Example 1 — 1D Wave Equation Gaussian Pulse and Joint Non-Vacuity (Section 4.1) -/

/-- Gaussian initial displacement $u_0(x) = \exp(-100(x - 0.5)^2)$ from Section 4.1 (line 304). -/
noncomputable def waveExample1U0 (x : ℝ) : ℝ :=
  Real.exp (-100 * (x - 1 / 2) ^ 2)

theorem waveExample1U0_def (x : ℝ) :
    waveExample1U0 x = Real.exp (-100 * (x - 1 / 2) ^ 2) := by rfl

/-- Zero initial velocity $v_0(x) = 0$ from Section 4.1 (line 304). -/
def waveExample1V0 (_x : ℝ) : ℝ := 0

theorem waveExample1V0_def (x : ℝ) : waveExample1V0 x = 0 := by rfl

@[simp, grind =]
theorem waveExample1V0_apply (x : ℝ) : waveExample1V0 x = 0 := by rfl

/-- Spatial derivative $u_{0,x}(x) = -200(x - 0.5)\exp(-100(x - 0.5)^2)$ of `waveExample1U0`. -/
noncomputable def waveExample1Ux0 (x : ℝ) : ℝ :=
  -200 * (x - 1 / 2) * Real.exp (-100 * (x - 1 / 2) ^ 2)

theorem waveExample1Ux0_def (x : ℝ) :
    waveExample1Ux0 x = -200 * (x - 1 / 2) * Real.exp (-100 * (x - 1 / 2) ^ 2) := by rfl

/-- Strict positivity of the Gaussian initial displacement $u_0(x) > 0$. -/
theorem waveExample1U0_pos (x : ℝ) : 0 < waveExample1U0 x :=
  Real.exp_pos _

/-- Reflection symmetry $u_0(1 - x) = u_0(x)$ about the midpoint $x = 1/2$. -/
theorem waveExample1U0_symm (x : ℝ) : waveExample1U0 (1 - x) = waveExample1U0 x := by
  rw [waveExample1U0_def, waveExample1U0_def]
  congr 1
  ring

/-- Spatial derivative identity `HasDerivAt waveExample1U0 (waveExample1Ux0 x) x`. -/
theorem hasDerivAt_waveExample1U0 (x : ℝ) :
    HasDerivAt waveExample1U0 (waveExample1Ux0 x) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ y - 1 / 2) 1 x :=
    (hasDerivAt_id x).sub_const (1 / 2 : ℝ)
  have h2 : HasDerivAt (fun y : ℝ ↦ -100 * (y - 1 / 2) ^ 2) (-200 * (x - 1 / 2)) x := by
    have hp := h1.pow 2
    convert hp.const_mul (-100 : ℝ) using 1
    norm_num
    ring
  convert h2.exp using 1 <;> [rfl; (dsimp [waveExample1Ux0]; ring)]

/-- Strict positivity of the continuum wave Hamiltonian $\mathcal{H}(u_0, v_0) > 0$ for the
Gaussian initial pulse of Section 4.1 on $[0, 1]$. -/
theorem continuumWaveEnergy_waveExample1_pos :
    0 < continuumWaveEnergy waveExample1V0 waveExample1Ux0 := by
  rw [continuumWaveEnergy_def]
  refine mul_pos (by norm_num) ?_
  have hcont : Continuous (fun x ↦ waveExample1V0 x ^ 2 + waveExample1Ux0 x ^ 2) := by
    dsimp [waveExample1V0, waveExample1Ux0]
    fun_prop
  have hnonneg : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ waveExample1V0 x ^ 2 + waveExample1Ux0 x ^ 2 :=
    fun x _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hpos0 : 0 < waveExample1V0 0 ^ 2 + waveExample1Ux0 0 ^ 2 := by
    dsimp [waveExample1V0, waveExample1Ux0]
    have hexp : 0 < Real.exp (-100 * ((0 : ℝ) - 1 / 2) ^ 2) := Real.exp_pos _
    nlinarith [sq_pos_of_pos hexp]
  exact intervalIntegral.integral_pos zero_lt_one hcont.continuousOn
    (fun x hx ↦ hnonneg x (Ioc_subset_Icc_self hx)) ⟨0, by simp, hpos0⟩

/-- Joint non-vacuity witness on a genuine fourth-order Corbino–Castillo grid (`N = 12`, so that the
interior layer `6 ≤ k ≤ N - 5 = 7` is non-empty) with Gaussian-sampled initial displacement and
non-trivial velocity: all standing hypotheses of the mimetic operators, discrete wave Hamiltonian,
RRK step, and fourth-order symplectic splitting integrators hold simultaneously. -/
theorem wave_mimetic_symplectic_joint_witness :
    let N : ℕ := 12
    let u₀ : Fin (N + 2) → ℝ := fun k ↦ waveExample1U0 (extCellNode N k)
    let v₀ : Fin (N + 2) → ℝ := fun k ↦ waveExample1Ux0 (extCellNode N k)
    (∀ k, 0 < corbinoQuadQ4 N k) ∧
    (∀ j, 0 < corbinoQuadP4 N j) ∧
    0 < discreteWaveEnergy (corbinoQuadQ4 N) (corbinoQuadP4 N) (corbinoGrad4 N) u₀ v₀ ∧
    HasInteriorDuality (staggeredQuadQ2 N) (staggeredQuadP2 N)
      (staggeredDiv2 N) (staggeredGrad2 N) ∧
    (∃ k : Fin (N + 2), 6 ≤ k.1 ∧ k.1 ≤ N - 5) ∧
    (∀ (k : Fin (N + 2)), 6 ≤ k.1 → k.1 ≤ N - 5 → ∀ (j : Fin (N + 1)),
      mimeticBoundaryOp (corbinoQuadQ4 N) (corbinoQuadP4 N)
        (corbinoDiv4 N) (corbinoGrad4 N) k j = 0) ∧
    (∃ fHat : Fin (N + 2) → ℝ, fHat ≠ 0 ∧
      (∀ k : Fin (N + 2), k.1 < 6 → fHat k = 0) ∧
      (∀ k : Fin (N + 2), N - 5 < k.1 → fHat k = 0)) ∧
    (∀ (v : Fin (N + 1) → ℝ) (fHat : Fin (N + 2) → ℝ),
      (∀ k : Fin (N + 2), k.1 < 6 → fHat k = 0) →
      (∀ k : Fin (N + 2), N - 5 < k.1 → fHat k = 0) →
      quadInner (corbinoQuadQ4 N) (augmentDiv (corbinoDiv4 N) *ᵥ v) fHat =
        -quadInner (corbinoQuadP4 N) v (corbinoGrad4 N *ᵥ fHat)) ∧
    ¬ IsSymplecticTableau rk4Tableau ∧
    (∀ dt : ℝ,
      forestRuthStep (id : (Fin (N + 2) → ℝ) → (Fin (N + 2) → ℝ))
        (fun u ↦ mimeticLaplacian (corbinoDiv4 N) (corbinoGrad4 N) *ᵥ u) (-dt)
        (forestRuthStep id (fun u ↦ mimeticLaplacian (corbinoDiv4 N) (corbinoGrad4 N) *ᵥ u) dt
          (u₀, v₀)) = (u₀, v₀)) ∧
    (∀ dt : ℝ,
      comp4Step (id : (Fin (N + 2) → ℝ) → (Fin (N + 2) → ℝ))
        (fun u ↦ mimeticLaplacian (corbinoDiv4 N) (corbinoGrad4 N) *ᵥ u) (-dt)
        (comp4Step id (fun u ↦ mimeticLaplacian (corbinoDiv4 N) (corbinoGrad4 N) *ᵥ u) dt
          (u₀, v₀)) = (u₀, v₀)) := by
  intro N u₀ v₀
  refine ⟨corbinoQuadQ4_pos (by decide), corbinoQuadP4_pos (by decide), ?_,
    hasInteriorDuality_staggered2 (by decide),
    ⟨⟨6, by omega⟩, by decide, by decide⟩,
    fun k hkL hkR j ↦ mimeticBoundaryOp_corbino4_interior (by decide) k hkL hkR j,
    ⟨fun k ↦ if k.1 = 6 then 1 else 0,
      fun h ↦ (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa using congrFun h (⟨6, by omega⟩ : Fin (N + 2))),
      fun k hk ↦ by simp [show k.1 ≠ 6 by omega],
      fun k hk ↦ by simp [show k.1 ≠ 6 by omega]⟩,
    fun v fHat hfL hfR ↦ quadInner_corbinoDiv4_eq_neg_of_interior_support (by decide) v hfL hfR,
    not_isSymplecticTableau_of_isExplicit rk4Tableau_isExplicit ⟨0, by simp⟩,
    fun dt ↦ forestRuthStep_neg_self _ _ dt _,
    fun dt ↦ comp4Step_neg_self _ _ dt _⟩
  rw [discreteWaveEnergy_def]
  refine mul_pos (by norm_num) ?_
  have hq_nonneg : 0 ≤ quadInner (corbinoQuadQ4 N) v₀ v₀ :=
    quadInner_self_nonneg (fun k ↦ le_of_lt (corbinoQuadQ4_pos (by omega) k)) v₀
  have hp_nonneg : 0 ≤ quadInner (corbinoQuadP4 N) (corbinoGrad4 N *ᵥ u₀) (corbinoGrad4 N *ᵥ u₀) :=
    quadInner_self_nonneg (fun j ↦ le_of_lt (corbinoQuadP4_pos (by omega) j)) _
  have hv0_pos : 0 < quadInner (corbinoQuadQ4 N) v₀ v₀ := by
    rw [quadInner_apply]
    refine Finset.sum_pos' (fun k _ ↦ ?_) ⟨0, Finset.mem_univ _, ?_⟩
    · have hq : 0 ≤ corbinoQuadQ4 N k := le_of_lt (corbinoQuadQ4_pos (by omega) k)
      calc 0 ≤ (v₀ k * v₀ k) * corbinoQuadQ4 N k := mul_nonneg (mul_self_nonneg (v₀ k)) hq
        _ = v₀ k * corbinoQuadQ4 N k * v₀ k := by ring
    · have hv00 : v₀ 0 ≠ 0 := by
        dsimp [v₀, waveExample1Ux0, N]
        rw [extCellNode_zero]
        have hexp : Real.exp (-100 * ((0 : ℝ) - 1 / 2) ^ 2) ≠ 0 := Real.exp_ne_zero _
        positivity
      have hq0 : 0 < corbinoQuadQ4 N 0 := corbinoQuadQ4_pos (by omega) 0
      nlinarith [sq_pos_of_ne_zero hv00]
  linarith

/-! ### Part 2: Example 2 — 1D Nonlinear Shallow Water Equations (Section 4.2, Eqs. 37–39) -/

/-- Total surface elevation mass $\int_a^b \eta(x)\,\mathrm{d}x$ on $[a, b]$. -/
noncomputable def shallowWaterMass (a b : ℝ) (η : ℝ → ℝ) : ℝ :=
  ∫ x in a..b, η x

theorem shallowWaterMass_def (a b : ℝ) (η : ℝ → ℝ) :
    shallowWaterMass a b η = ∫ x in a..b, η x := by rfl

/-- Continuum 1D shallow-water Hamiltonian $\mathcal{H}_{SW}(\eta, u) = \frac{1}{2} \int_a^b
\left(g \eta(x)^2 + (D + \eta(x)) u(x)^2\right) \mathrm{d}x$ (Section 4.2, line 338). -/
noncomputable def shallowWaterEnergy (a b D g : ℝ) (η u : ℝ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ x in a..b, (g * η x ^ 2 + (D + η x) * u x ^ 2)

theorem shallowWaterEnergy_def (a b D g : ℝ) (η u : ℝ → ℝ) :
    shallowWaterEnergy a b D g η u =
      (1 / 2 : ℝ) * ∫ x in a..b, (g * η x ^ 2 + (D + η x) * u x ^ 2) := by rfl

/-- Nonnegativity of `shallowWaterEnergy` when $a \le b$, $g \ge 0$, and total water depth
$D + \eta(x) \ge 0$ on $[a, b]$. -/
theorem shallowWaterEnergy_nonneg {a b D g : ℝ} (hab : a ≤ b) (hg : 0 ≤ g)
    {η u : ℝ → ℝ} (hdepth : ∀ x ∈ Icc a b, 0 ≤ D + η x) :
    0 ≤ shallowWaterEnergy a b D g η u := by
  rw [shallowWaterEnergy_def]
  refine mul_nonneg (by norm_num) ?_
  refine intervalIntegral.integral_nonneg hab fun x hx ↦ ?_
  exact add_nonneg (mul_nonneg hg (sq_nonneg _)) (mul_nonneg (hdepth x hx) (sq_nonneg _))

private lemma shallowWater_slice_cont {f : ℝ → ℝ → ℝ} {t a b : ℝ}
    (hf : ContinuousOn (Function.uncurry f) (Icc (t - 1) (t + 1) ×ˢ Icc a b))
    {s : ℝ} (hs : s ∈ Icc (t - 1) (t + 1)) :
    ContinuousOn (f s) (Icc a b) :=
  hf.comp (continuousOn_const.prodMk continuousOn_id) fun _ hx ↦ ⟨hs, hx⟩

private lemma hasDerivAt_shallowWater_param_integral {F dF : ℝ → ℝ → ℝ} {a b t : ℝ} (hab : a ≤ b)
    (hF_t : ∀ s ∈ Icc (t - 1) (t + 1), ∀ x ∈ Icc a b,
      HasDerivAt (fun τ ↦ F τ x) (dF s x) s)
    (hF_cont : ContinuousOn (Function.uncurry F) (Icc (t - 1) (t + 1) ×ˢ Icc a b))
    (hdF_cont : ContinuousOn (Function.uncurry dF) (Icc (t - 1) (t + 1) ×ˢ Icc a b)) :
    HasDerivAt (fun s ↦ ∫ x in a..b, F s x) (∫ x in a..b, dF t x) t := by
  let K : Set ℝ := Icc (t - 1) (t + 1)
  let S : Set ℝ := Ioo (t - 1) (t + 1)
  have hS_nhds : S ∈ 𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
  have hSK : S ⊆ K := Ioo_subset_Icc_self
  have htK : t ∈ K := ⟨by linarith, by linarith⟩
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hdF_cont
  have huIoc : Ι a b = Ioc a b := uIoc_of_le hab
  have hF_meas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (F s) (volume.restrict (Ι a b)) := by
    refine Filter.eventually_of_mem hS_nhds fun s hs ↦ ?_
    rw [huIoc]
    exact ((shallowWater_slice_cont hF_cont (hSK hs)).mono Ioc_subset_Icc_self).aestronglyMeasurable
      measurableSet_Ioc
  have hF_int : IntervalIntegrable (F t) volume a b :=
    (shallowWater_slice_cont hF_cont htK).intervalIntegrable_of_Icc hab
  have hF'_meas : AEStronglyMeasurable (dF t) (volume.restrict (Ι a b)) := by
    rw [huIoc]
    exact ((shallowWater_slice_cont hdF_cont htK).mono Ioc_subset_Icc_self).aestronglyMeasurable
      measurableSet_Ioc
  have h_bound : ∀ᵐ x ∂volume, x ∈ Ι a b → ∀ s ∈ S, ‖dF s x‖ ≤ C :=
    Filter.Eventually.of_forall fun x hx s hs ↦
      hC (s, x) ⟨hSK hs, Ioc_subset_Icc_self (huIoc ▸ hx)⟩
  have h_diff : ∀ᵐ x ∂volume, x ∈ Ι a b →
      ∀ s ∈ S, HasDerivAt (fun τ ↦ F τ x) (dF s x) s :=
    Filter.Eventually.of_forall fun x hx s hs ↦
      hF_t s (hSK hs) x (Ioc_subset_Icc_self (huIoc ▸ hx))
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hS_nhds hF_meas hF_int hF'_meas h_bound intervalIntegrable_const h_diff).2

private lemma hasDerivAt_shallowWaterEnergy_param {η ηt u ut : ℝ → ℝ → ℝ}
    {a b D g t : ℝ} (hab : a ≤ b)
    (hη_t : ∀ s ∈ Icc (t - 1) (t + 1), ∀ x ∈ Icc a b,
      HasDerivAt (fun τ ↦ η τ x) (ηt s x) s)
    (hu_t : ∀ s ∈ Icc (t - 1) (t + 1), ∀ x ∈ Icc a b,
      HasDerivAt (fun τ ↦ u τ x) (ut s x) s)
    (hη_cont : ContinuousOn (Function.uncurry η) (Icc (t - 1) (t + 1) ×ˢ Icc a b))
    (hηt_cont : ContinuousOn (Function.uncurry ηt) (Icc (t - 1) (t + 1) ×ˢ Icc a b))
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc (t - 1) (t + 1) ×ˢ Icc a b))
    (hut_cont : ContinuousOn (Function.uncurry ut) (Icc (t - 1) (t + 1) ×ˢ Icc a b)) :
    HasDerivAt (fun s ↦ shallowWaterEnergy a b D g (η s) (u s))
      ((1 / 2 : ℝ) * ∫ x in a..b,
        (2 * g * η t x * ηt t x + ηt t x * u t x ^ 2 + 2 * (D + η t x) * u t x * ut t x)) t := by
  let K : Set ℝ := Icc (t - 1) (t + 1)
  let I : Set ℝ := Icc a b
  let integrand : ℝ → ℝ → ℝ := fun s x ↦ g * η s x ^ 2 + (D + η s x) * u s x ^ 2
  let dIntegrand : ℝ → ℝ → ℝ := fun s x ↦
    2 * g * η s x * ηt s x + ηt s x * u s x ^ 2 + 2 * (D + η s x) * u s x * ut s x
  have hF_cont : ContinuousOn (Function.uncurry integrand) (K ×ˢ I) :=
    (continuousOn_const.mul (hη_cont.pow 2)).add
      ((continuousOn_const.add hη_cont).mul (hu_cont.pow 2))
  have hd_cont : ContinuousOn (Function.uncurry dIntegrand) (K ×ˢ I) :=
    (((continuousOn_const.mul hη_cont).mul hηt_cont).add (hηt_cont.mul (hu_cont.pow 2))).add
      (((continuousOn_const.mul (continuousOn_const.add hη_cont)).mul hu_cont).mul hut_cont)
  have hparam := hasDerivAt_shallowWater_param_integral hab (F := integrand) (dF := dIntegrand)
    (fun s hs x hx ↦ by
      have hd1 := ((hη_t s hs x hx).pow 2).const_mul g
      have hd2 := ((hη_t s hs x hx).const_add D).mul ((hu_t s hs x hx).pow 2)
      convert hd1.add hd2 using 1
      dsimp [dIntegrand]
      norm_num
      ring)
    hF_cont hd_cont
  exact hparam.const_mul (1 / 2 : ℝ)

/-- Continuum mass conservation for the 1D nonlinear shallow-water continuity equation
$\eta_t = -\frac{\partial}{\partial x}[(D + \eta)u]$ with Dirichlet velocity boundary conditions
$u(t, a) = u(t, b) = 0$: $\frac{\mathrm{d}}{\mathrm{d}t}\int_a^b \eta(t, x)\,\mathrm{d}x = 0$. -/
theorem hasDerivAt_shallowWaterMass_eq_zero {η ηt u : ℝ → ℝ → ℝ} {a b D t : ℝ} (hab : a ≤ b)
    (hubc : u t a = 0 ∧ u t b = 0)
    (hflux : ∀ x ∈ Icc a b, HasDerivAt (fun y ↦ (D + η t y) * u t y) (-ηt t x) x)
    (hη_t : ∀ s ∈ Icc (t - 1) (t + 1), ∀ x ∈ Icc a b,
      HasDerivAt (fun τ ↦ η τ x) (ηt s x) s)
    (hη_cont : ContinuousOn (Function.uncurry η) (Icc (t - 1) (t + 1) ×ˢ Icc a b))
    (hηt_cont : ContinuousOn (Function.uncurry ηt) (Icc (t - 1) (t + 1) ×ˢ Icc a b)) :
    HasDerivAt (fun s ↦ shallowWaterMass a b (η s)) 0 t := by
  have htK : t ∈ Icc (t - 1) (t + 1) := ⟨by linarith, by linarith⟩
  have hparam := hasDerivAt_shallowWater_param_integral hab hη_t hη_cont hηt_cont
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx ↦ hflux x (by rwa [uIcc_of_le hab] at hx))
    ((shallowWater_slice_cont hηt_cont htK).neg.intervalIntegrable_of_Icc hab)
  rw [hubc.1, hubc.2, mul_zero, mul_zero, sub_self, intervalIntegral.integral_neg,
    neg_eq_zero] at hftc
  rwa [hftc] at hparam

/-- Continuum Hamiltonian conservation for the 1D nonlinear shallow-water system (Eqs. 37–38):
for smooth $(\eta, u)$ solving $\eta_t = -((D + \eta)u)_x$ and $u_t = -g \eta_x - u u_x$ on
$[a, b]$ with Dirichlet velocity boundary conditions $u(t, a) = u(t, b) = 0$, the shallow-water
Hamiltonian $\mathcal{H}_{SW}(\eta, u) =
\frac{1}{2}\int_a^b [g \eta^2 + (D + \eta)u^2]\,\mathrm{d}x$ has zero time derivative. -/
theorem hasDerivAt_shallowWaterEnergy_eq_zero {η ηt ηx u ut ux : ℝ → ℝ → ℝ}
    {a b D g t : ℝ} (hab : a ≤ b)
    (hubc : u t a = 0 ∧ u t b = 0)
    (hη_x : ∀ x ∈ Icc a b, HasDerivAt (η t) (ηx t x) x)
    (hu_x : ∀ x ∈ Icc a b, HasDerivAt (u t) (ux t x) x)
    (hη_pde : ∀ x ∈ Icc a b, ηt t x = -((D + η t x) * ux t x + ηx t x * u t x))
    (hu_pde : ∀ x ∈ Icc a b, ut t x = -(g * ηx t x + u t x * ux t x))
    (hη_t : ∀ s ∈ Icc (t - 1) (t + 1), ∀ x ∈ Icc a b,
      HasDerivAt (fun τ ↦ η τ x) (ηt s x) s)
    (hu_t : ∀ s ∈ Icc (t - 1) (t + 1), ∀ x ∈ Icc a b,
      HasDerivAt (fun τ ↦ u τ x) (ut s x) s)
    (hη_cont : ContinuousOn (Function.uncurry η) (Icc (t - 1) (t + 1) ×ˢ Icc a b))
    (hηt_cont : ContinuousOn (Function.uncurry ηt) (Icc (t - 1) (t + 1) ×ˢ Icc a b))
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc (t - 1) (t + 1) ×ˢ Icc a b))
    (hut_cont : ContinuousOn (Function.uncurry ut) (Icc (t - 1) (t + 1) ×ˢ Icc a b)) :
    HasDerivAt (fun s ↦ shallowWaterEnergy a b D g (η s) (u s)) 0 t := by
  let K : Set ℝ := Icc (t - 1) (t + 1)
  let I : Set ℝ := Icc a b
  have htK : t ∈ K := ⟨by linarith, by linarith⟩
  let dIntegrand : ℝ → ℝ → ℝ := fun s x ↦
    2 * g * η s x * ηt s x + ηt s x * u s x ^ 2 + 2 * (D + η s x) * u s x * ut s x
  have hd_cont : ContinuousOn (Function.uncurry dIntegrand) (K ×ˢ I) :=
    (((continuousOn_const.mul hη_cont).mul hηt_cont).add (hηt_cont.mul (hu_cont.pow 2))).add
      (((continuousOn_const.mul (continuousOn_const.add hη_cont)).mul hu_cont).mul hut_cont)
  have hhalf := hasDerivAt_shallowWaterEnergy_param (D := D) (g := g) hab
    hη_t hu_t hη_cont hηt_cont hu_cont hut_cont
  let flux : ℝ → ℝ := fun x ↦ (g * η t x + (1 / 2 : ℝ) * u t x ^ 2) * ((D + η t x) * u t x)
  have hflux_deriv : ∀ x ∈ Icc a b, HasDerivAt flux (-(1 / 2 : ℝ) * dIntegrand t x) x := by
    intro x hx
    have hdA : HasDerivAt (fun y ↦ g * η t y + (1 / 2 : ℝ) * u t y ^ 2)
        (g * ηx t x + u t x * ux t x) x := by
      have ha := (hη_x x hx).const_mul g
      have hb := ((hu_x x hx).pow 2).const_mul (1 / 2 : ℝ)
      convert ha.add hb using 1
      norm_num
      ring
    have hdB : HasDerivAt (fun y ↦ (D + η t y) * u t y)
        (ηx t x * u t x + (D + η t x) * ux t x) x :=
      ((hη_x x hx).const_add D).mul (hu_x x hx)
    have hprod := hdA.mul hdB
    convert hprod using 1
    dsimp [dIntegrand]
    rw [hη_pde x hx, hu_pde x hx]
    ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx ↦ hflux_deriv x (by rwa [uIcc_of_le hab] at hx))
    (((shallowWater_slice_cont hd_cont htK).const_mul (-(1 / 2 : ℝ))).intervalIntegrable_of_Icc
      hab)
  have hflux_zero : flux b - flux a = 0 := by
    dsimp [flux]
    rw [hubc.1, hubc.2]
    ring
  rw [hflux_zero, intervalIntegral.integral_const_mul] at hftc
  have hzero : (1 / 2 : ℝ) * ∫ x in a..b, dIntegrand t x = 0 := by linarith
  rwa [hzero] at hhalf

/-- Time-derivative identity for the literal Eq. (37) momentum PDE $u_t + g u_x + u u_x = 0$
(differentiating velocity $u$ instead of elevation $\eta$): under $u(t, a) = u(t, b) = 0$,
$\frac{\mathrm{d}}{\mathrm{d}t}\mathcal{H}_{SW} = \int_a^b g(D + \eta)u(\eta_x - u_x)\,\mathrm{d}x$.
-/
theorem hasDerivAt_shallowWaterEnergy_literalEq37 {η ηt ηx u ut ux : ℝ → ℝ → ℝ}
    {a b D g t : ℝ} (hab : a ≤ b)
    (hubc : u t a = 0 ∧ u t b = 0)
    (hη_x : ∀ x ∈ Icc a b, HasDerivAt (η t) (ηx t x) x)
    (hu_x : ∀ x ∈ Icc a b, HasDerivAt (u t) (ux t x) x)
    (hη_pde : ∀ x ∈ Icc a b, ηt t x = -((D + η t x) * ux t x + ηx t x * u t x))
    (hu_lit : ∀ x ∈ Icc a b, ut t x = -(g * ux t x + u t x * ux t x))
    (hη_t : ∀ s ∈ Icc (t - 1) (t + 1), ∀ x ∈ Icc a b,
      HasDerivAt (fun τ ↦ η τ x) (ηt s x) s)
    (hu_t : ∀ s ∈ Icc (t - 1) (t + 1), ∀ x ∈ Icc a b,
      HasDerivAt (fun τ ↦ u τ x) (ut s x) s)
    (hη_cont : ContinuousOn (Function.uncurry η) (Icc (t - 1) (t + 1) ×ˢ Icc a b))
    (hηt_cont : ContinuousOn (Function.uncurry ηt) (Icc (t - 1) (t + 1) ×ˢ Icc a b))
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc (t - 1) (t + 1) ×ˢ Icc a b))
    (hut_cont : ContinuousOn (Function.uncurry ut) (Icc (t - 1) (t + 1) ×ˢ Icc a b))
    (hηx_cont : ContinuousOn (ηx t) (Icc a b))
    (hux_cont : ContinuousOn (ux t) (Icc a b)) :
    HasDerivAt (fun s ↦ shallowWaterEnergy a b D g (η s) (u s))
      (∫ x in a..b, g * (D + η t x) * u t x * (ηx t x - ux t x)) t := by
  let K : Set ℝ := Icc (t - 1) (t + 1)
  let I : Set ℝ := Icc a b
  have htK : t ∈ K := ⟨by linarith, by linarith⟩
  let dIntegrand : ℝ → ℝ → ℝ := fun s x ↦
    2 * g * η s x * ηt s x + ηt s x * u s x ^ 2 + 2 * (D + η s x) * u s x * ut s x
  have hd_cont : ContinuousOn (Function.uncurry dIntegrand) (K ×ˢ I) :=
    (((continuousOn_const.mul hη_cont).mul hηt_cont).add (hηt_cont.mul (hu_cont.pow 2))).add
      (((continuousOn_const.mul (continuousOn_const.add hη_cont)).mul hu_cont).mul hut_cont)
  have hhalf := hasDerivAt_shallowWaterEnergy_param (D := D) (g := g) hab
    hη_t hu_t hη_cont hηt_cont hu_cont hut_cont
  let flux : ℝ → ℝ := fun x ↦ (g * η t x + (1 / 2 : ℝ) * u t x ^ 2) * ((D + η t x) * u t x)
  let err : ℝ → ℝ := fun x ↦ g * (D + η t x) * u t x * (ηx t x - ux t x)
  have hflux_deriv : ∀ x ∈ Icc a b,
      HasDerivAt flux (err x - (1 / 2 : ℝ) * dIntegrand t x) x := by
    intro x hx
    have hdA : HasDerivAt (fun y ↦ g * η t y + (1 / 2 : ℝ) * u t y ^ 2)
        (g * ηx t x + u t x * ux t x) x := by
      have ha := (hη_x x hx).const_mul g
      have hb := ((hu_x x hx).pow 2).const_mul (1 / 2 : ℝ)
      convert ha.add hb using 1
      norm_num
      ring
    have hdB : HasDerivAt (fun y ↦ (D + η t y) * u t y)
        (ηx t x * u t x + (D + η t x) * ux t x) x :=
      ((hη_x x hx).const_add D).mul (hu_x x hx)
    have hprod := hdA.mul hdB
    convert hprod using 1
    dsimp [err, dIntegrand]
    rw [hη_pde x hx, hu_lit x hx]
    ring
  have hηt0 := shallowWater_slice_cont hη_cont htK
  have hut0 := shallowWater_slice_cont hu_cont htK
  have herr_cont : ContinuousOn err I :=
    (((continuousOn_const.mul (continuousOn_const.add hηt0)).mul hut0).mul
      (hηx_cont.sub hux_cont))
  have herr_int : IntervalIntegrable err volume a b := herr_cont.intervalIntegrable_of_Icc hab
  have hd_int : IntervalIntegrable (fun x ↦ (1 / 2 : ℝ) * dIntegrand t x) volume a b :=
    ((shallowWater_slice_cont hd_cont htK).const_mul (1 / 2 : ℝ)).intervalIntegrable_of_Icc hab
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx ↦ hflux_deriv x (by rwa [uIcc_of_le hab] at hx))
    (herr_int.sub hd_int)
  have hflux_zero : flux b - flux a = 0 := by
    dsimp [flux]
    rw [hubc.1, hubc.2]
    ring
  rw [hflux_zero, intervalIntegral.integral_sub herr_int hd_int,
    intervalIntegral.integral_const_mul] at hftc
  have hderiv_eq : (1 / 2 : ℝ) * ∫ x in a..b, dIntegrand t x = ∫ x in a..b, err x := by linarith
  rwa [hderiv_eq] at hhalf

/-- Compiling counterexample showing that the literal Eq. (37) momentum PDE
$u_t + g(\nabla \cdot u) + (u \cdot \nabla)u = 0$ fails to conserve $\mathcal{H}_{SW}$ on
$[0, 1]$ with $D = g = 1$ and Dirichlet velocity boundary conditions $u(t, 0) = u(t, 1) = 0$. -/
theorem exists_shallowWaterEnergy_literalEq37_not_conserved :
    ∃ (η ηt ηx u ut ux : ℝ → ℝ → ℝ),
      (∀ x ∈ Icc (0 : ℝ) 1, 0 < 1 + η 0 x) ∧
      (u 0 0 = 0 ∧ u 0 1 = 0) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt (η 0) (ηx 0 x) x) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt (u 0) (ux 0 x) x) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, ηt 0 x = -((1 + η 0 x) * ux 0 x + ηx 0 x * u 0 x)) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, ut 0 x = -(1 * ux 0 x + u 0 x * ux 0 x)) ∧
      (∀ s ∈ Icc (-1 : ℝ) 1, ∀ x ∈ Icc (0 : ℝ) 1,
        HasDerivAt (fun τ ↦ η τ x) (ηt s x) s ∧
        HasDerivAt (fun τ ↦ u τ x) (ut s x) s) ∧
      ContinuousOn (Function.uncurry η) (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∧
      ContinuousOn (Function.uncurry ηt) (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∧
      ContinuousOn (Function.uncurry u) (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∧
      ContinuousOn (Function.uncurry ut) (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∧
      ContinuousOn (ηx 0) (Icc (0 : ℝ) 1) ∧
      ContinuousOn (ux 0) (Icc (0 : ℝ) 1) ∧
      ¬ HasDerivAt (fun s ↦ shallowWaterEnergy 0 1 1 1 (η s) (u s)) 0 0 := by
  let η : ℝ → ℝ → ℝ := fun s x ↦ x + s * (-((1 + x) * (1 - 2 * x) + x * (1 - x)))
  let ηt : ℝ → ℝ → ℝ := fun _ x ↦ -((1 + x) * (1 - 2 * x) + x * (1 - x))
  let ηx : ℝ → ℝ → ℝ := fun _ _ ↦ 1
  let u : ℝ → ℝ → ℝ := fun s x ↦
    x * (1 - x) + s * (-((1 - 2 * x) + x * (1 - x) * (1 - 2 * x)))
  let ut : ℝ → ℝ → ℝ := fun _ x ↦ -((1 - 2 * x) + x * (1 - x) * (1 - 2 * x))
  let ux : ℝ → ℝ → ℝ := fun _ x ↦ 1 - 2 * x
  have hη0_deriv : ∀ x : ℝ, HasDerivAt (η 0) (ηx 0 x) x := by
    intro x
    convert hasDerivAt_id x using 1
    ext y
    dsimp [η]
    ring
  have hu0_deriv : ∀ x : ℝ, HasDerivAt (u 0) (ux 0 x) x := by
    intro x
    convert (hasDerivAt_id x).mul ((hasDerivAt_id x).const_sub (1 : ℝ)) using 1
    · ext y
      dsimp [u]
      ring
    · dsimp [ux]
      ring
  have hη_t : ∀ s ∈ Icc (-1 : ℝ) 1, ∀ x ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun τ ↦ η τ x) (ηt s x) s := fun s _ x _ ↦ by
    simpa [η, ηt] using
      ((hasDerivAt_id s).mul_const (-((1 + x) * (1 - 2 * x) + x * (1 - x)))).const_add x
  have hu_t : ∀ s ∈ Icc (-1 : ℝ) 1, ∀ x ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun τ ↦ u τ x) (ut s x) s := fun s _ x _ ↦ by
    simpa [u, ut] using
      ((hasDerivAt_id s).mul_const (-((1 - 2 * x) + x * (1 - x) * (1 - 2 * x)))).const_add
        (x * (1 - x))
  have hη_cont : ContinuousOn (Function.uncurry η) (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
    dsimp [η, Function.uncurry]; fun_prop
  have hηt_cont : ContinuousOn (Function.uncurry ηt) (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
    dsimp [ηt, Function.uncurry]; fun_prop
  have hu_cont : ContinuousOn (Function.uncurry u) (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
    dsimp [u, Function.uncurry]; fun_prop
  have hut_cont : ContinuousOn (Function.uncurry ut) (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
    dsimp [ut, Function.uncurry]; fun_prop
  have hηx_cont : ContinuousOn (ηx 0) (Icc (0 : ℝ) 1) := by dsimp [ηx]; fun_prop
  have hux_cont : ContinuousOn (ux 0) (Icc (0 : ℝ) 1) := by dsimp [ux]; fun_prop
  refine ⟨η, ηt, ηx, u, ut, ux, ?_, ?_, fun x _ ↦ hη0_deriv x, fun x _ ↦ hu0_deriv x,
    ?_, ?_, fun s hs x hx ↦ ⟨hη_t s hs x hx, hu_t s hs x hx⟩,
    hη_cont, hηt_cont, hu_cont, hut_cont, hηx_cont, hux_cont, ?_⟩
  · intro x hx
    dsimp [η]
    linarith [hx.1]
  · dsimp [u]
    constructor <;> ring
  · intro x _
    dsimp [η, ηt, ηx, u, ux]
    ring
  · intro x _
    dsimp [u, ut, ux]
    ring
  · intro h0
    have hlit := hasDerivAt_shallowWaterEnergy_literalEq37 (η := η) (ηt := ηt) (ηx := ηx)
      (u := u) (ut := ut) (ux := ux) (a := 0) (b := 1) (D := 1) (g := 1) (t := 0)
      zero_le_one ⟨by dsimp [u]; ring, by dsimp [u]; ring⟩
      (fun x _ ↦ hη0_deriv x)
      (fun x _ ↦ hu0_deriv x)
      (fun x _ ↦ by dsimp [η, ηt, ηx, u, ux]; ring)
      (fun x _ ↦ by dsimp [u, ut, ux]; ring)
      (fun s hs x hx ↦ hη_t s (by simpa using hs) x hx)
      (fun s hs x hx ↦ hu_t s (by simpa using hs) x hx)
      (by simpa using hη_cont)
      (by simpa using hηt_cont)
      (by simpa using hu_cont)
      (by simpa using hut_cont)
      hηx_cont
      hux_cont
    have huniq := hlit.unique h0
    have hpos : 0 < ∫ x in (0 : ℝ)..1,
        1 * (1 + η 0 x) * u 0 x * (ηx 0 x - ux 0 x) := by
      have hcont : Continuous (fun x : ℝ ↦
          1 * (1 + η 0 x) * u 0 x * (ηx 0 x - ux 0 x)) := by
        dsimp [η, u, ηx, ux]; fun_prop
      have hnn : ∀ x ∈ Icc (0 : ℝ) 1,
          0 ≤ 1 * (1 + η 0 x) * u 0 x * (ηx 0 x - ux 0 x) := by
        intro x hx
        dsimp [η, u, ηx, ux]
        have h1 : 0 ≤ 1 + (x + 0 * (-((1 + x) * (1 - 2 * x) + x * (1 - x)))) := by linarith [hx.1]
        have h2 : 0 ≤ x * (1 - x) + 0 * (-((1 - 2 * x) + x * (1 - x) * (1 - 2 * x))) := by
          nlinarith [hx.1, hx.2]
        have h3 : 0 ≤ (1 : ℝ) - (1 - 2 * x) := by linarith [hx.1]
        exact mul_nonneg (mul_nonneg (mul_nonneg zero_le_one h1) h2) h3
      have hmid : 0 < 1 * (1 + η 0 (1 / 2)) * u 0 (1 / 2) * (ηx 0 (1 / 2) - ux 0 (1 / 2)) := by
        dsimp [η, u, ηx, ux]; norm_num
      exact intervalIntegral.integral_pos zero_lt_one hcont.continuousOn
        (fun x hx ↦ hnn x (Ioc_subset_Icc_self hx)) ⟨1 / 2, by norm_num, hmid⟩
    linarith

/-! ### Part 3: Semi-Discrete Mimetic Shallow-Water System and Example 2 Initial Data -/

/-- Semi-discrete mimetic shallow-water elevation RHS
$-\hat{\mathbf{D}}[(D + \mathbf{e})\mathbf{u}]$ (Eq. 38, line 340). -/
noncomputable def shallowWaterDiscreteEtaRhs {N : ℕ}
    (D_mat : Matrix (Fin N) (Fin (N + 1)) ℝ) (D_depth : ℝ)
    (e : Fin (N + 2) → ℝ) (u : Fin (N + 1) → ℝ) : Fin (N + 2) → ℝ :=
  -(augmentDiv D_mat *ᵥ fun j : Fin (N + 1) ↦ (D_depth + (staggeredInterpG2 N *ᵥ e) j) * u j)

theorem shallowWaterDiscreteEtaRhs_def {N : ℕ}
    (D_mat : Matrix (Fin N) (Fin (N + 1)) ℝ) (D_depth : ℝ)
    (e : Fin (N + 2) → ℝ) (u : Fin (N + 1) → ℝ) :
    shallowWaterDiscreteEtaRhs D_mat D_depth e u =
      -(augmentDiv D_mat *ᵥ
        fun j : Fin (N + 1) ↦ (D_depth + (staggeredInterpG2 N *ᵥ e) j) * u j) := by rfl

@[simp, grind =]
theorem shallowWaterDiscreteEtaRhs_apply {N : ℕ}
    (D_mat : Matrix (Fin N) (Fin (N + 1)) ℝ) (D_depth : ℝ)
    (e : Fin (N + 2) → ℝ) (u : Fin (N + 1) → ℝ) :
    shallowWaterDiscreteEtaRhs D_mat D_depth e u =
      -(augmentDiv D_mat *ᵥ
        fun j : Fin (N + 1) ↦ (D_depth + (staggeredInterpG2 N *ᵥ e) j) * u j) := by rfl

/-- Repaired semi-discrete mimetic shallow-water velocity RHS
$-g \mathbf{G} \mathbf{e} - \mathbf{u} \odot (\mathbf{G} I_D \mathbf{u})$ on nodal velocity
$\mathbf{u} \in \mathbb{R}^{N+1}$ and extended cell elevation $\mathbf{e} \in \mathbb{R}^{N+2}$
(Section 4.2, Eq. 38). -/
noncomputable def shallowWaterDiscreteURhs {N : ℕ} (g : ℝ)
    (G_mat : Matrix (Fin (N + 1)) (Fin (N + 2)) ℝ)
    (e : Fin (N + 2) → ℝ) (u : Fin (N + 1) → ℝ) : Fin (N + 1) → ℝ :=
  -(g • (G_mat *ᵥ e)) - fun j ↦ u j * (G_mat *ᵥ (staggeredInterpD2 N *ᵥ u)) j

theorem shallowWaterDiscreteURhs_def {N : ℕ} (g : ℝ)
    (G_mat : Matrix (Fin (N + 1)) (Fin (N + 2)) ℝ)
    (e : Fin (N + 2) → ℝ) (u : Fin (N + 1) → ℝ) :
    shallowWaterDiscreteURhs g G_mat e u =
      -(g • (G_mat *ᵥ e)) - fun j ↦ u j * (G_mat *ᵥ (staggeredInterpD2 N *ᵥ u)) j := by rfl

@[simp, grind =]
theorem shallowWaterDiscreteURhs_apply {N : ℕ} (g : ℝ)
    (G_mat : Matrix (Fin (N + 1)) (Fin (N + 2)) ℝ)
    (e : Fin (N + 2) → ℝ) (u : Fin (N + 1) → ℝ) :
    shallowWaterDiscreteURhs g G_mat e u =
      -(g • (G_mat *ᵥ e)) - fun j ↦ u j * (G_mat *ᵥ (staggeredInterpD2 N *ᵥ u)) j := by rfl

/-- Coupled semi-discrete mimetic shallow-water ODE right-hand side on
$\hat{\mathcal{C}} \times \mathcal{N} = \mathbb{R}^{N+2} \times \mathbb{R}^{N+1}$
(Section 4.2, Eq. 38). -/
noncomputable def shallowWaterDiscreteRhs {N : ℕ} (D_depth g : ℝ)
    (D_mat : Matrix (Fin N) (Fin (N + 1)) ℝ)
    (G_mat : Matrix (Fin (N + 1)) (Fin (N + 2)) ℝ)
    (z : (Fin (N + 2) → ℝ) × (Fin (N + 1) → ℝ)) :
    (Fin (N + 2) → ℝ) × (Fin (N + 1) → ℝ) :=
  (shallowWaterDiscreteEtaRhs D_mat D_depth z.1 z.2,
   shallowWaterDiscreteURhs g G_mat z.1 z.2)

theorem shallowWaterDiscreteRhs_def {N : ℕ} (D_depth g : ℝ)
    (D_mat : Matrix (Fin N) (Fin (N + 1)) ℝ)
    (G_mat : Matrix (Fin (N + 1)) (Fin (N + 2)) ℝ)
    (z : (Fin (N + 2) → ℝ) × (Fin (N + 1) → ℝ)) :
    shallowWaterDiscreteRhs D_depth g D_mat G_mat z =
      (shallowWaterDiscreteEtaRhs D_mat D_depth z.1 z.2,
       shallowWaterDiscreteURhs g G_mat z.1 z.2) := by rfl

@[simp, grind =]
theorem shallowWaterDiscreteRhs_apply {N : ℕ} (D_depth g : ℝ)
    (D_mat : Matrix (Fin N) (Fin (N + 1)) ℝ)
    (G_mat : Matrix (Fin (N + 1)) (Fin (N + 2)) ℝ)
    (z : (Fin (N + 2) → ℝ) × (Fin (N + 1) → ℝ)) :
    shallowWaterDiscreteRhs D_depth g D_mat G_mat z =
      (shallowWaterDiscreteEtaRhs D_mat D_depth z.1 z.2,
       shallowWaterDiscreteURhs g G_mat z.1 z.2) := by rfl

/-- Lake-at-rest steady-state equilibrium for the fourth-order Corbino–Castillo coupled
semi-discrete shallow-water system: any constant surface elevation $\mathbf{e} \equiv c$ with zero
nodal velocity $\mathbf{u} = \mathbf{0}$ is an exact equilibrium for all $N \ge 8$. -/
theorem shallowWaterDiscreteRhs_const_zero {N : ℕ} (hN : 8 ≤ N) (D_depth g c : ℝ) :
    shallowWaterDiscreteRhs D_depth g (corbinoDiv4 N) (corbinoGrad4 N) (fun _ ↦ c, 0) =
      (0, 0) := by
  refine Prod.ext ?_ (funext fun j ↦ ?_)
  · simp [shallowWaterDiscreteRhs, shallowWaterDiscreteEtaRhs,
      show (fun _ : Fin (N + 1) ↦ (0 : ℝ)) = 0 from rfl]
  · have hgrad : (corbinoGrad4 N *ᵥ fun _ ↦ c) j = 0 := by
      simpa [Polynomial.eval_C] using
        corbinoGrad4_mulVec_poly4 hN (Polynomial.C c) (by simp) j
    simp [shallowWaterDiscreteRhs, shallowWaterDiscreteURhs, hgrad]

/-- Exact discrete mass conservation $\frac{\mathrm{d}}{\mathrm{d}t}\langle \mathbf{1},
\mathbf{e}(t)\rangle_{Q_4} = 0$ for the fourth-order Corbino–Castillo semi-discrete shallow-water
continuity equation $\mathbf{e}_t = -\hat{\mathbf{D}}_4[(D + \mathbf{e})\mathbf{u}]$ for all
$N \ge 8$ whenever the boundary flux vanishes at $j = 0$ and $j = N$. -/
theorem hasDerivAt_discreteShallowWaterMass_corbino4_eq_zero {N : ℕ} (hN : 8 ≤ N)
    {D_depth t : ℝ} {e et : ℝ → Fin (N + 2) → ℝ} {u : Fin (N + 1) → ℝ}
    (he_deriv : ∀ k : Fin (N + 2), HasDerivAt (fun s ↦ e s k) (et t k) t)
    (he_ode : et t = shallowWaterDiscreteEtaRhs (corbinoDiv4 N) D_depth (e t) u)
    (hu_bc : u 0 = 0 ∧ u (Fin.last N) = 0) :
    HasDerivAt (fun s ↦ quadInner (corbinoQuadQ4 N) 1 (e s)) 0 t := by
  have hd := hasDerivAt_quadInner (corbinoQuadQ4 N) (u := fun _ ↦ 1) (v := e)
    (u' := fun _ ↦ 0) (v' := et) (fun _ ↦ hasDerivAt_const t _) he_deriv
  rw [quadInner_zero_left, zero_add] at hd
  have hcons : quadInner (corbinoQuadQ4 N) 1 (et t) = 0 := by
    rw [he_ode, shallowWaterDiscreteEtaRhs, quadInner_neg_right, quadInner_comm,
      quadInner_corbinoDiv4_one hN]
    simp [hu_bc.1, hu_bc.2]
  rwa [hcons] at hd

/-- Example 2 initial surface elevation $\eta_0(x) = 1 + 0.1\exp(-x^2)$ (line 342). -/
noncomputable def shallowWaterExample2Eta0 (x : ℝ) : ℝ :=
  1 + (1 / 10 : ℝ) * Real.exp (-(x ^ 2))

theorem shallowWaterExample2Eta0_def (x : ℝ) :
    shallowWaterExample2Eta0 x = 1 + (1 / 10 : ℝ) * Real.exp (-(x ^ 2)) := by rfl

/-- Example 2 initial velocity $u_0(x) = 0$ (line 342). -/
def shallowWaterExample2U0 (_x : ℝ) : ℝ := 0

theorem shallowWaterExample2U0_def (x : ℝ) : shallowWaterExample2U0 x = 0 := by rfl

@[simp, grind =]
theorem shallowWaterExample2U0_apply (x : ℝ) : shallowWaterExample2U0 x = 0 := by rfl

/-- Strict depth positivity $1 + \eta_0(x) > 2 > 0$ for Example 2 ($D = 1$). -/
theorem shallowWaterExample2_depth_pos (x : ℝ) :
    2 < 1 + shallowWaterExample2Eta0 x := by
  dsimp [shallowWaterExample2Eta0]
  have hexp : 0 < Real.exp (-(x ^ 2)) := Real.exp_pos _
  linarith

/-- Strict positivity of the continuum shallow-water Hamiltonian
$\mathcal{H}_{SW}(-30, 30, 1, 1, \eta_0, u_0) > 0$ for Example 2 on $[-30, 30]$. -/
theorem shallowWaterEnergy_shallowWaterExample2_pos :
    0 < shallowWaterEnergy (-30) 30 1 1 shallowWaterExample2Eta0 shallowWaterExample2U0 := by
  rw [shallowWaterEnergy_def]
  refine mul_pos (by norm_num) ?_
  have hcont : Continuous (fun x ↦
      1 * shallowWaterExample2Eta0 x ^ 2 +
        (1 + shallowWaterExample2Eta0 x) * shallowWaterExample2U0 x ^ 2) := by
    dsimp [shallowWaterExample2Eta0, shallowWaterExample2U0]
    fun_prop
  have hnn : ∀ x ∈ Icc (-30 : ℝ) 30,
      0 ≤ 1 * shallowWaterExample2Eta0 x ^ 2 +
        (1 + shallowWaterExample2Eta0 x) * shallowWaterExample2U0 x ^ 2 := by
    intro x _
    dsimp [shallowWaterExample2Eta0, shallowWaterExample2U0]
    positivity
  have h0 : 0 < 1 * shallowWaterExample2Eta0 0 ^ 2 +
      (1 + shallowWaterExample2Eta0 0) * shallowWaterExample2U0 0 ^ 2 := by
    dsimp [shallowWaterExample2Eta0, shallowWaterExample2U0]
    positivity
  exact intervalIntegral.integral_pos (by norm_num) hcont.continuousOn
    (fun x hx ↦ hnn x (Ioc_subset_Icc_self hx)) ⟨0, by norm_num, h0⟩

attribute [nolint defsWithUnderscore] waveExample1U0 waveExample1V0 waveExample1Ux0
  shallowWaterMass shallowWaterEnergy shallowWaterDiscreteEtaRhs shallowWaterDiscreteURhs
  shallowWaterDiscreteRhs shallowWaterExample2Eta0 shallowWaterExample2U0

end Papers.arxiv_2310_04998
