module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiahe Huang, Sihan Xu, Sharvaree Vadgama,
   Rose Yu, "Recursive Flow Matching", arXiv:2605.26535, https://arxiv.org/abs/2605.26535.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_26535.Convergence
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Group.Prod

/-!
# Consistent Few-Step Sampling (Corollary B.3) and Curved Intended-Domain Non-Vacuity

This module formalizes Appendix B Corollary B.3 (`cor:few_step`) of *Recursive Flow
Matching* (`arXiv:2605.26535v1`), together with machine-checked counterexamples for the two
unqualified claims in Corollary B.3, their sharp zero-acceleration repairs, and a non-degenerate
curved intended-domain non-vacuity verification on `EuclideanSpace ℝ (Fin d)`.

## Main Results

* **Corollary B.3 (Unconditional Identities & Sharp Repairs)**:
  * `cor_few_step_euler_step_eq_secondary_step`: $x_0 + \alpha v_{\theta^*}(x_0, 0, 1)
    = x_0 + v_{\theta^*}(x_0, 0, \alpha)$ under `IsCrossScaleConsistent`.
  * `cor_few_step_secondary_ode_endpoint`:
    $x_0 + \int_0^1 v_{\theta^*}(x(\tau), \tau, \alpha) \, d\tau = x(1)$.
  * `cor_few_step_repaired_of_zero_acceleration` and
    `cor_few_step_repaired_law_of_zero_acceleration`: under zero trajectory acceleration
    $\mathbf{a}(\psi(t), t) = 0$ on $[0, 1]$, the single Euler step coincides with the secondary ODE
    endpoint $\psi(\alpha) = x(1)$ and hence has distribution $p_\alpha$.
  * `cor_few_step_exact_all_horizons_iff_zero_acceleration`: one-step Euler generation from $t = 0$
    is exact for all horizons $\alpha \in [0, 1]$ iff $\mathbf{a}(\psi(t), t) = 0$ on $[0, 1]$.
* **Counterexamples to Unqualified Corollary B.3 (logged in `README.md#formalization-notes`)**:
  * `cor_few_step_part1_counterexample`: smooth, uniformly $1$-Lipschitz independent standard
    Gaussian system $X_0, X_1 \sim \mathcal{N}(0, 1)$ satisfying every hypothesis of Proposition B.1
    and Theorem B.2, where the exact secondary ODE endpoint has law $p_\alpha$, yet for every
    $\alpha \in (0, 1]$ the single Euler step $X_0 + \alpha v_{\theta^*}(X_0, 0, 1) = (1 - \alpha)
    X_0$ has law $\mathcal{N}(0, (1 - \alpha)^2) \neq \mathcal{N}(0, (1 - \alpha)^2 + \alpha^2)
    = p_\alpha$.
  * `cor_few_step_part2_single_horizon_counterexample`: cubic polynomial velocity field with
    exact one-step Euler generation at the single horizon $\Delta t = 1$ despite non-zero
    trajectory acceleration $\mathbf{a}(\psi(1), 1) = 4 \neq 0$.
* **Curved Intended-Domain Non-Vacuity**:
  * `recfm_intended_domain_nonvacuity`: on `EuclideanSpace ℝ (Fin d)` ($d \ge 1$), the curved
    Gaussian velocity field and trajectory $\psi(t) = \sqrt{2t^2 - 2t + 1} \cdot e_0$ jointly
    satisfy `IsCrossScaleConsistent`, `IsSelfConsistentFlowMap`, nontrivial
    `crossScale_coherence_pde`, non-zero Jacobian, non-zero temporal derivative, non-zero
    acceleration, strictly positive one-step Euler error, and Theorem 3.1's
    `euler_truncation_error_bound`.
-/

open Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

public section

namespace Papers.arxiv_2605_26535

/-! ### Appendix B: Corollary B.3 (Consistent Few-Step Sampling) -/

section FewStepSampling

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Corollary B.3(i) — Unconditional Initial-Velocity Scale Identity** (`\label{cor:few_step}`,
`appendix/02Additional_Proof.tex:87-95`):
For any cross-scale consistent velocity field $v_{\theta^*}$ and any $\alpha \in (0, 1]$, a single
Euler step of size $\alpha$ along the primary trajectory at $t = 0$ equals a unit Euler step along
the secondary trajectory at $\tau = 0$:
$$x_0 + \alpha v_{\theta^*}(x_0, 0, 1) = x_0 + v_{\theta^*}(x_0, 0, \alpha).$$ -/
theorem cor_few_step_euler_step_eq_secondary_step (vOpt : VelocityField E) (x₀ : E) {α : ℝ}
    (hα : α ∈ Set.Ioc (0 : ℝ) 1) (hv_cons : IsCrossScaleConsistent vOpt) :
    x₀ + α • vOpt x₀ 0 1 = x₀ + vOpt x₀ 0 α := by
  have hcons := (isCrossScaleConsistent_iff vOpt).mp hv_cons x₀ α hα 0 ⟨le_rfl, hα.1.le⟩
  rw [zero_div] at hcons
  rw [hcons]

/-- **Corollary B.3(i) — Exact Secondary ODE Integral Endpoint** (`\label{cor:few_step}`,
`appendix/02Additional_Proof.tex:89-93`):
If $x : \mathbb{R} \to E$ satisfies the secondary trajectory ODE
$\dot{x}(\tau) = v_{\theta^*}(x(\tau), \tau, \alpha)$ on $[0, 1]$ with $x(0) = x_0$ and continuous
derivative, then
$$x_0 + \int_0^1 v_{\theta^*}(x(\tau), \tau, \alpha) \, d\tau = x(1).$$ -/
theorem cor_few_step_secondary_ode_endpoint [CompleteSpace E] (vOpt : VelocityField E)
    (x : ℝ → E) (x₀ : E) (α : ℝ)
    (hx0 : x 0 = x₀)
    (hderiv : ∀ τ ∈ Set.Icc (0 : ℝ) 1, HasDerivAt x (vOpt (x τ) τ α) τ)
    (hcont : ContinuousOn (fun τ ↦ vOpt (x τ) τ α) (Set.Icc (0 : ℝ) 1)) :
    x₀ + ∫ τ in (0 : ℝ)..1, vOpt (x τ) τ α = x 1 := by
  have hint : IntervalIntegrable (fun τ ↦ vOpt (x τ) τ α) volume (0 : ℝ) 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hcont
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun τ hτ ↦ hderiv τ (by simpa [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hτ)) hint
  rw [hftc, hx0]
  abel

/-- **Corollary B.3(i) — Sharp Pointwise Repair under Zero Trajectory Acceleration**
(`\label{cor:few_step}`, `appendix/02Additional_Proof.tex:87-95`, see
`README.md#formalization-notes`):
If $\psi$ solves the primary ODE with zero trajectory acceleration
$\mathbf{a}(\psi(t), t) = 0$ on $[0, 1]$ and $x(\tau) = \psi(\alpha \tau)$ is the rescaled
secondary trajectory for $\alpha \in (0, 1]$, then the single Euler step of size $\alpha$ along
the primary trajectory at $t = 0$ equals the exact secondary ODE integral endpoint:
$$x_0 + \alpha v_{\theta^*}(x_0, 0, 1) = x_0 + \int_0^1 v_{\theta^*}(x(\tau), \tau, \alpha) \, d\tau
= x(1) = \psi(\alpha).$$ -/
theorem cor_few_step_repaired_of_zero_acceleration [CompleteSpace E] (vOpt : VelocityField E)
    (ψ : ℝ → E) {α : ℝ}
    (hα : α ∈ Set.Ioc (0 : ℝ) 1) (hv_cons : IsCrossScaleConsistent vOpt)
    (hψ : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt ψ (vOpt (ψ t) t 1) t)
    (ha : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun r : ℝ ↦ vOpt (ψ r) r 1) (trajectoryAcceleration vOpt (ψ t) t) t)
    (hzero : ∀ t ∈ Set.Icc (0 : ℝ) 1, trajectoryAcceleration vOpt (ψ t) t = 0) :
    let x : ℝ → E := fun τ ↦ ψ (α * τ)
    ψ 0 + α • vOpt (ψ 0) 0 1 = ψ 0 + ∫ τ in (0 : ℝ)..1, vOpt (x τ) τ α ∧
      ψ 0 + ∫ τ in (0 : ℝ)..1, vOpt (x τ) τ α = x 1 ∧
      x 1 = ψ α := by
  intro x
  have hlocal := norm_euler_local_truncation_le vOpt ψ (s := 0) (h := α) (A := 0) hα.1.le
    (fun u hu ↦ hψ u ⟨by linarith [hu.1], by linarith [hu.2, hα.2]⟩)
    (fun u hu ↦ ha u ⟨by linarith [hu.1], by linarith [hu.2, hα.2]⟩)
    (fun u hu ↦ by
      rw [hzero u ⟨by linarith [hu.1], by linarith [hu.2, hα.2]⟩, norm_zero])
  simp only [zero_add, mul_zero] at hlocal
  have heuler : ψ α = ψ 0 + α • vOpt (ψ 0) 0 1 :=
    sub_eq_zero.mp (norm_le_zero_iff.mp hlocal)
  have hx_deriv : ∀ τ ∈ Set.Icc (0 : ℝ) 1, HasDerivAt x (vOpt (x τ) τ α) τ := by
    intro τ hτ
    have hατ : α * τ ∈ Set.Icc (0 : ℝ) α :=
      ⟨mul_nonneg hα.1.le hτ.1, mul_le_of_le_one_right hα.1.le hτ.2⟩
    have hψ_at := hψ (α * τ) ⟨hατ.1, hατ.2.trans hα.2⟩
    have hmul : HasDerivAt (fun r : ℝ ↦ α * r) α τ := by
      simpa using (hasDerivAt_id τ).const_mul α
    have hcomp : HasDerivAt x (α • vOpt (ψ (α * τ)) (α * τ) 1) τ := by
      have h := HasDerivAt.scomp τ hψ_at hmul
      simpa [x, Function.comp_def] using h
    have hcons := (isCrossScaleConsistent_iff vOpt).mp hv_cons (ψ (α * τ)) α hα (α * τ) hατ
    rw [mul_div_cancel_left₀ τ hα.1.ne'] at hcons
    simpa [x, hcons] using hcomp
  have hx_cont : ContinuousOn (fun τ ↦ vOpt (x τ) τ α) (Set.Icc (0 : ℝ) 1) := by
    intro τ hτ
    have hv_cont : ContinuousOn (fun r ↦ vOpt (ψ r) r 1) (Set.Icc (0 : ℝ) 1) :=
      fun r hr ↦ (ha r hr).continuousAt.continuousWithinAt
    have hlin : ContinuousOn (fun r : ℝ ↦ α * r) (Set.Icc (0 : ℝ) 1) :=
      (continuous_const.mul continuous_id).continuousOn
    have hmaps : Set.MapsTo (fun r : ℝ ↦ α * r) (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1) :=
      fun r hr ↦ ⟨mul_nonneg hα.1.le hr.1, (mul_le_of_le_one_right hα.1.le hr.2).trans hα.2⟩
    have hcomp := (hv_cont.comp hlin hmaps).const_smul α
    have heq : Set.EqOn (fun r ↦ vOpt (x r) r α)
        (fun r ↦ α • vOpt (ψ (α * r)) (α * r) 1) (Set.Icc (0 : ℝ) 1) := by
      intro r hr
      have hαr : α * r ∈ Set.Icc (0 : ℝ) α :=
        ⟨mul_nonneg hα.1.le hr.1, mul_le_of_le_one_right hα.1.le hr.2⟩
      have hcons := (isCrossScaleConsistent_iff vOpt).mp hv_cons (ψ (α * r)) α hα (α * r) hαr
      rw [mul_div_cancel_left₀ r hα.1.ne'] at hcons
      exact hcons
    exact (hcomp.congr heq) τ hτ
  have hend := cor_few_step_secondary_ode_endpoint vOpt x (ψ 0) α (by simp [x]) hx_deriv hx_cont
  have hx1 : x 1 = ψ α := by simp [x]
  refine ⟨?_, hend, hx1⟩
  rw [hend, hx1, heuler]

/-- **Corollary B.3(i) — Sharp Distributional Repair under Zero Trajectory Acceleration**
(`\label{cor:few_step}`, `appendix/02Additional_Proof.tex:87-95`, see
`README.md#formalization-notes`):
Under the hypotheses of Proposition B.1 (`primary_marginal_generation`) and zero trajectory
acceleration along every primary flow trajectory $\Phi(0, t, x_0)$, the single Euler step
$X_0 + \alpha v_{\theta^*}(X_0, 0, 1)$ has exact marginal distribution $p_\alpha$ for every
$\alpha \in (0, 1]$. -/
theorem cor_few_step_repaired_law_of_zero_acceleration {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {X₀ X₁ : Ω → E} (hX₀ : Measurable X₀) (hX₁ : Measurable X₁)
    (hint : ∫⁻ ω, ‖targetVelocity (X₀ ω) (X₁ ω)‖ₑ ∂μ < ∞)
    {vOpt : VelocityField E} {K : ℝ≥0} {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1)
    (hv_cont : Continuous (fun p : ℝ × E ↦ vOpt p.2 p.1 1))
    (hv_lip : ∀ t : ℝ, LipschitzWith K (fun x : E ↦ vOpt x t 1))
    (hvfm : ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
      (fun ω ↦ vOpt (linearInterpolant (X₀ ω) (X₁ ω) t) t 1) =ᵐ[μ]
        μ[fun ω ↦ targetVelocity (X₀ ω) (X₁ ω) |
          MeasurableSpace.comap (fun ω ↦ linearInterpolant (X₀ ω) (X₁ ω) t) inferInstance])
    {Φ : ℝ → ℝ → E → E} (hΦ_id : ∀ s x, Φ s s x = x)
    (hΦ_deriv : ∀ s x t, HasDerivAt (fun r ↦ Φ s r x) (vOpt (Φ s t x) t 1) t)
    (ha : ∀ x, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun r : ℝ ↦ vOpt (Φ 0 r x) r 1) (trajectoryAcceleration vOpt (Φ 0 t x) t) t)
    (hzero : ∀ x, ∀ t ∈ Set.Icc (0 : ℝ) 1, trajectoryAcceleration vOpt (Φ 0 t x) t = 0) :
    Measure.map (fun ω ↦ X₀ ω + α • vOpt (X₀ ω) 0 1) μ = interpolantMarginal X₀ X₁ μ α := by
  have hgen := primary_marginal_generation hX₀ hX₁ hint hv_cont hv_lip hvfm hΦ_id hΦ_deriv α
    ⟨hα.1.le, hα.2⟩
  have hpoint : Φ 0 α = fun x : E ↦ x + α • vOpt x 0 1 := by
    ext x
    have hlocal := norm_euler_local_truncation_le vOpt (fun r ↦ Φ 0 r x)
      (s := 0) (h := α) (A := 0) hα.1.le
      (fun u _ ↦ hΦ_deriv 0 x u)
      (fun u hu ↦ ha x u ⟨by linarith [hu.1], by linarith [hu.2, hα.2]⟩)
      (fun u hu ↦ by
        rw [hzero x u ⟨by linarith [hu.1], by linarith [hu.2, hα.2]⟩, norm_zero])
    simp only [zero_add, mul_zero, hΦ_id] at hlocal
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hlocal)
  have heuler_meas : Measurable (fun x : E ↦ x + α • vOpt x 0 1) := by
    have hv0 : Continuous (fun x : E ↦ vOpt x 0 1) :=
      hv_cont.comp (continuous_const.prodMk continuous_id)
    exact (continuous_id.add (continuous_const.smul hv0)).measurable
  rw [hpoint, Measure.map_map heuler_meas hX₀] at hgen
  exact hgen

/-- **Corollary B.3(ii) — Sharp All-Horizons Equivalence with Zero Acceleration**
(`\label{cor:few_step}`, `appendix/02Additional_Proof.tex:96-97`, see
`README.md#formalization-notes`):
For a $C^2$ trajectory $\psi$ solving $\dot{\psi}(t) = v(\psi(t), t, 1)$ on $[0, 1]$ with
$\ddot{\psi}(t) = \mathbf{a}(\psi(t), t)$, one-step Euler generation from $t = 0$ is exact across
all step horizons $\alpha \in [0, 1]$ ($\psi(\alpha) = \psi(0) + \alpha v(\psi(0), 0, 1)$) if and
only if the trajectory acceleration vanishes identically on $[0, 1]$. -/
theorem cor_few_step_exact_all_horizons_iff_zero_acceleration (v : VelocityField E) (ψ : ℝ → E)
    (hψ : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt ψ (v (ψ t) t 1) t)
    (ha : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun r : ℝ ↦ v (ψ r) r 1) (trajectoryAcceleration v (ψ t) t) t) :
    (∀ α ∈ Set.Icc (0 : ℝ) 1, ψ α = ψ 0 + α • v (ψ 0) 0 1) ↔
      (∀ t ∈ Set.Icc (0 : ℝ) 1, trajectoryAcceleration v (ψ t) t = 0) := by
  constructor
  · intro hexact t ht
    have hvel_const : ∀ u ∈ Set.Icc (0 : ℝ) 1, v (ψ u) u 1 = v (ψ 0) 0 1 := by
      intro u hu
      have hline : HasDerivWithinAt (fun r : ℝ ↦ ψ 0 + r • v (ψ 0) 0 1) (v (ψ 0) 0 1)
          (Set.Icc (0 : ℝ) 1) u := by
        have h1 : HasDerivAt (fun r : ℝ ↦ ψ 0 + r • v (ψ 0) 0 1) (0 + (1 : ℝ) • v (ψ 0) 0 1) u :=
          (hasDerivAt_const u (ψ 0)).add ((hasDerivAt_id u).smul_const (v (ψ 0) 0 1))
        simpa using h1.hasDerivWithinAt
      have hψ_w : HasDerivWithinAt ψ (v (ψ u) u 1) (Set.Icc (0 : ℝ) 1) u :=
        (hψ u hu).hasDerivWithinAt
      have hψ_eq : HasDerivWithinAt ψ (v (ψ 0) 0 1) (Set.Icc (0 : ℝ) 1) u :=
        hline.congr (fun r hr ↦ hexact r hr) (hexact u hu)
      have hud : UniqueDiffWithinAt ℝ (Set.Icc (0 : ℝ) 1) u :=
        uniqueDiffOn_Icc (zero_lt_one : (0 : ℝ) < 1) u hu
      rw [← hψ_w.derivWithin hud, hψ_eq.derivWithin hud]
    have ha_w : HasDerivWithinAt (fun r : ℝ ↦ v (ψ r) r 1)
        (trajectoryAcceleration v (ψ t) t) (Set.Icc (0 : ℝ) 1) t :=
      (ha t ht).hasDerivWithinAt
    have hconst_w : HasDerivWithinAt (fun r : ℝ ↦ v (ψ r) r 1) (0 : E) (Set.Icc (0 : ℝ) 1) t :=
      (hasDerivWithinAt_const t (Set.Icc (0 : ℝ) 1) (v (ψ 0) 0 1)).congr hvel_const
        (hvel_const t ht)
    have hud : UniqueDiffWithinAt ℝ (Set.Icc (0 : ℝ) 1) t :=
      uniqueDiffOn_Icc (zero_lt_one : (0 : ℝ) < 1) t ht
    rw [← ha_w.derivWithin hud, hconst_w.derivWithin hud]
  · intro hzero α hα
    have hlocal := norm_euler_local_truncation_le v ψ (s := 0) (h := α) (A := 0) hα.1
      (fun u hu ↦ hψ u ⟨by linarith [hu.1], by linarith [hu.2, hα.2]⟩)
      (fun u hu ↦ ha u ⟨by linarith [hu.1], by linarith [hu.2, hα.2]⟩)
      (fun u hu ↦ by
        rw [hzero u ⟨by linarith [hu.1], by linarith [hu.2, hα.2]⟩, norm_zero])
    simp only [zero_add, mul_zero] at hlocal
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hlocal)

/-- **Counterexample to Single-Horizon Necessity in Corollary B.3(ii)** (`\label{cor:few_step}`,
`appendix/02Additional_Proof.tex:96-97`, logged in `README.md#formalization-notes`):
For a single fixed horizon $\Delta t = 1$, exact one-step Euler generation
$\psi(1) = \psi(0) + 1 \cdot v(\psi(0), 0, 1)$ does **not** imply $\mathbf{a} \equiv 0$, even
under every standing regularity hypothesis of Theorem 3.1.
Specifically, $v(x, \tau, \alpha) = \alpha (3 (\alpha \tau)^2 - 2 (\alpha \tau))$ is smooth,
satisfies `IsCrossScaleConsistent`, is uniformly $0$-Lipschitz in $x$, and $\psi(t) = t^3 - t^2$
solves $\dot{\psi}(t) = v(\psi(t), t, 1)$ and $\ddot{\psi}(t) = \mathbf{a}(\psi(t), t)$ on
$[0, 1]$ with $\psi(1) = 0 = \psi(0) + v(\psi(0), 0, 1)$, yet
$\mathbf{a}(\psi(1), 1) = 4 \neq 0$. -/
theorem cor_few_step_part2_single_horizon_counterexample :
    ∃ (v : VelocityField ℝ) (ψ : ℝ → ℝ),
      IsCrossScaleConsistent v ∧
      (∀ t : ℝ, HasDerivAt ψ (v (ψ t) t 1) t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ v p.1 p.2 1) (ψ t, t)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x : ℝ,
        DifferentiableAt ℝ (fun y : ℝ ↦ v y t 1) x) ∧
      (∃ K : ℝ≥0, ∀ t : ℝ, LipschitzWith K (fun x : ℝ ↦ v x t 1)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt (fun r : ℝ ↦ v (ψ r) r 1) (trajectoryAcceleration v (ψ t) t) t) ∧
      ψ 1 = ψ 0 + (1 : ℝ) • v (ψ 0) 0 1 ∧
      trajectoryAcceleration v (ψ 1) 1 ≠ 0 := by
  let v : VelocityField ℝ := fun _ τ α ↦ α * (3 * (α * τ) ^ 2 - 2 * (α * τ))
  let ψ : ℝ → ℝ := fun t ↦ t ^ 3 - t ^ 2
  have hpoly_deriv : ∀ t : ℝ, HasDerivAt (fun r : ℝ ↦ 3 * r ^ 2 - 2 * r) (6 * t - 2) t := by
    intro t
    have h1 : HasDerivAt (fun r : ℝ ↦ 3 * r ^ 2) (3 * (2 * t)) t := by
      simpa using (hasDerivAt_pow 2 t).const_mul 3
    have h2 : HasDerivAt (fun r : ℝ ↦ 2 * r) (2 * 1) t := by
      simpa using (hasDerivAt_id t).const_mul 2
    convert h1.sub h2 using 1
    ring
  have hacc_eq : ∀ x t : ℝ, trajectoryAcceleration v x t = 6 * t - 2 := by
    intro x t
    have htemp : temporalVelocityDeriv v x t = 6 * t - 2 := by
      rw [temporalVelocityDeriv_def]
      have hfun : (fun r : ℝ ↦ v x r 1) = fun r : ℝ ↦ 3 * r ^ 2 - 2 * r := by
        ext r; dsimp [v]; ring
      rw [hfun]
      exact (hpoly_deriv t).deriv
    have hjac : spatialVelocityJacobian v x t = 0 := by
      rw [spatialVelocityJacobian_def]
      exact fderiv_const_apply (v x t 1)
    rw [trajectoryAcceleration_def, advectiveAcceleration_def, htemp, hjac]
    simp
  refine ⟨v, ψ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isCrossScaleConsistent_iff]
    intro x α hα t _
    dsimp [v]
    have hα0 : α ≠ 0 := hα.1.ne'
    field_simp [hα0]
  · intro t
    have h1 : HasDerivAt (fun r : ℝ ↦ r ^ 3) (3 * t ^ 2) t := by
      simpa using hasDerivAt_pow 3 t
    have h2 : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    have hsub := h1.sub h2
    have hv_eq : v (ψ t) t 1 = 3 * t ^ 2 - 2 * t := by
      dsimp [v]; ring
    rw [hv_eq]
    exact hsub
  · intro t _
    have hfun : (fun p : ℝ × ℝ ↦ v p.1 p.2 1) = (fun r : ℝ ↦ 3 * r ^ 2 - 2 * r) ∘ Prod.snd := by
      ext p; dsimp [v]; ring
    rw [hfun]
    exact (hpoly_deriv t).differentiableAt.comp (ψ t, t) differentiableAt_snd
  · intro t _ x
    exact differentiableAt_const (v x t 1)
  · refine ⟨0, fun t ↦ LipschitzWith.const _⟩
  · intro t _
    have hfun : (fun r : ℝ ↦ v (ψ r) r 1) = fun r : ℝ ↦ 3 * r ^ 2 - 2 * r := by
      ext r; dsimp [v]; ring
    rw [hfun, hacc_eq]
    exact hpoly_deriv t
  · dsimp [v, ψ]
    norm_num
  · rw [hacc_eq]
    norm_num

end FewStepSampling

/-! ### Independent Standard Gaussian Counterexample to Corollary B.3(i) -/

section GaussianCounterexample

noncomputable section

private def gaussSigmaSq (t : ℝ) : ℝ := 2 * t ^ 2 - 2 * t + 1

private lemma gaussSigmaSq_pos (t : ℝ) : 0 < gaussSigmaSq t := by
  dsimp [gaussSigmaSq]
  nlinarith [sq_nonneg (t - 1 / 2)]

private lemma gaussSigmaSq_ge_half (t : ℝ) : (1 / 2 : ℝ) ≤ gaussSigmaSq t := by
  dsimp [gaussSigmaSq]
  nlinarith [sq_nonneg (t - 1 / 2)]

private def gaussCoeff (t : ℝ) : ℝ := (2 * t - 1) / gaussSigmaSq t

private lemma abs_gaussCoeff_le_one (t : ℝ) : |gaussCoeff t| ≤ 1 := by
  dsimp [gaussCoeff]
  rw [abs_div, abs_of_pos (gaussSigmaSq_pos t), div_le_one (gaussSigmaSq_pos t), abs_le]
  dsimp [gaussSigmaSq]
  constructor <;> nlinarith [sq_nonneg t, sq_nonneg (t - 1)]

private lemma continuous_gaussCoeff : Continuous gaussCoeff := by
  unfold gaussCoeff gaussSigmaSq
  exact ((continuous_const.mul continuous_id).sub continuous_const).div
    (((continuous_const.mul (continuous_id.pow 2)).sub
      (continuous_const.mul continuous_id)).add continuous_const)
    fun t ↦ (gaussSigmaSq_pos t).ne'

private def gaussVelocity : VelocityField ℝ :=
  fun x τ α ↦ α * gaussCoeff (α * τ) * x

private def gaussPrimaryFlow (s t x : ℝ) : ℝ :=
  Real.sqrt (gaussSigmaSq t / gaussSigmaSq s) * x

private def gaussSecondaryFlow (α s τ x : ℝ) : ℝ :=
  gaussPrimaryFlow (α * s) (α * τ) x

private lemma hasDerivAt_sqrt_gaussSigmaSq (t : ℝ) :
    HasDerivAt (fun r ↦ Real.sqrt (gaussSigmaSq r))
      (gaussCoeff t * Real.sqrt (gaussSigmaSq t)) t := by
  have hsig : HasDerivAt gaussSigmaSq (4 * t - 2) t := by
    unfold gaussSigmaSq
    have h1 : HasDerivAt (fun r : ℝ ↦ 2 * r ^ 2) (2 * (2 * t)) t := by
      simpa using (hasDerivAt_pow 2 t).const_mul 2
    have h2 : HasDerivAt (fun r : ℝ ↦ 2 * r) (2 * 1) t := by
      simpa using (hasDerivAt_id t).const_mul 2
    have h3 := (h1.sub h2).add (hasDerivAt_const t (1 : ℝ))
    convert h3 using 1
    ring
  have hpos := gaussSigmaSq_pos t
  have hrpow := hsig.rpow_const (p := (1 / 2 : ℝ)) (Or.inl hpos.ne')
  have hfun : (fun r ↦ Real.sqrt (gaussSigmaSq r)) = fun r ↦ gaussSigmaSq r ^ (1 / 2 : ℝ) := by
    ext r; exact Real.sqrt_eq_rpow _
  rw [hfun]
  convert hrpow using 1
  have hpow : gaussSigmaSq t ^ ((1 / 2 : ℝ) - 1) = (Real.sqrt (gaussSigmaSq t))⁻¹ := by
    have h1 : (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) := by norm_num
    rw [h1, Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow]
  rw [hpow]
  unfold gaussCoeff
  have hsq : Real.sqrt (gaussSigmaSq t) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hmul : Real.sqrt (gaussSigmaSq t) * Real.sqrt (gaussSigmaSq t) = gaussSigmaSq t :=
    Real.mul_self_sqrt hpos.le
  field_simp [hpos.ne', hsq]
  rw [Real.sq_sqrt hpos.le]
  ring

private lemma hasDerivAt_gaussPrimaryFlow (s x t : ℝ) :
    HasDerivAt (fun r ↦ gaussPrimaryFlow s r x)
      (gaussVelocity (gaussPrimaryFlow s t x) t 1) t := by
  have hfun : (fun r ↦ gaussPrimaryFlow s r x) =
      fun r ↦ Real.sqrt (gaussSigmaSq r) * ((Real.sqrt (gaussSigmaSq s))⁻¹ * x) := by
    ext r
    unfold gaussPrimaryFlow
    rw [Real.sqrt_div (gaussSigmaSq_pos r).le, div_eq_mul_inv]
    ring
  rw [hfun]
  have hderiv := (hasDerivAt_sqrt_gaussSigmaSq t).mul_const ((Real.sqrt (gaussSigmaSq s))⁻¹ * x)
  convert hderiv using 1
  unfold gaussVelocity gaussPrimaryFlow
  rw [Real.sqrt_div (gaussSigmaSq_pos t).le, div_eq_mul_inv]
  ring

private lemma hasDerivAt_gaussSecondaryFlow (α s x τ : ℝ) :
    HasDerivAt (fun r ↦ gaussSecondaryFlow α s r x)
      (gaussVelocity (gaussSecondaryFlow α s τ x) τ α) τ := by
  have hmul : HasDerivAt (fun r : ℝ ↦ α * r) α τ := by
    simpa using (hasDerivAt_id τ).const_mul α
  have hcomp := (hasDerivAt_gaussPrimaryFlow (α * s) x (α * τ)).comp τ hmul
  have hfun : (fun r ↦ gaussSecondaryFlow α s r x) =
      (fun r ↦ gaussPrimaryFlow (α * s) r x) ∘ fun r ↦ α * r := rfl
  rw [hfun]
  convert hcomp using 1
  unfold gaussVelocity gaussSecondaryFlow
  ring

private def gaussReflLin (t : ℝ) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun p :=
    let a := 1 - t
    let b := t
    let s := gaussSigmaSq t
    (((a ^ 2 - b ^ 2) * p.1 + 2 * a * b * p.2) / s,
      (2 * a * b * p.1 + (b ^ 2 - a ^ 2) * p.2) / s)
  map_add' p q := by
    ext <;> dsimp <;> ring
  map_smul' c p := by
    ext <;> dsimp <;> ring

private lemma gaussReflLin_involutive (t : ℝ) (p : ℝ × ℝ) :
    gaussReflLin t (gaussReflLin t p) = p := by
  have hs : gaussSigmaSq t ≠ 0 := (gaussSigmaSq_pos t).ne'
  ext <;> simp only [gaussReflLin, LinearMap.coe_mk, AddHom.coe_mk] <;>
    field_simp [hs] <;> dsimp [gaussSigmaSq] <;> ring

private def gaussReflEquiv (t : ℝ) : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) :=
  LinearEquiv.ofLinearMap (gaussReflLin t) (gaussReflLin t)
    (LinearMap.ext fun p ↦ gaussReflLin_involutive t p)
    (LinearMap.ext fun p ↦ gaussReflLin_involutive t p)

private lemma gaussReflEquiv_symm (t : ℝ) : (gaussReflEquiv t).symm = gaussReflEquiv t := rfl

private lemma gaussReflEquiv_abs_det (t : ℝ) : |LinearMap.det (gaussReflLin t)| = 1 := by
  have hcomp : (gaussReflLin t).comp (gaussReflLin t) = LinearMap.id :=
    LinearMap.ext fun p ↦ gaussReflLin_involutive t p
  have hsq : (LinearMap.det (gaussReflLin t)) ^ 2 = 1 := by
    rw [sq, ← LinearMap.det_comp, hcomp, LinearMap.det_id]
  nlinarith [sq_abs (LinearMap.det (gaussReflLin t)), abs_nonneg (LinearMap.det (gaussReflLin t))]

private lemma gaussReflEquiv_sq_norm (t : ℝ) (p : ℝ × ℝ) :
    (gaussReflEquiv t p).1 ^ 2 + (gaussReflEquiv t p).2 ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
  have hs : gaussSigmaSq t ≠ 0 := (gaussSigmaSq_pos t).ne'
  change (gaussReflLin t p).1 ^ 2 + (gaussReflLin t p).2 ^ 2 = p.1 ^ 2 + p.2 ^ 2
  simp only [gaussReflLin, LinearMap.coe_mk, AddHom.coe_mk]
  field_simp [hs]
  dsimp [gaussSigmaSq]
  ring

private lemma gaussReflEquiv_interpolant (t : ℝ) (p : ℝ × ℝ) :
    linearInterpolant (gaussReflEquiv t p).1 (gaussReflEquiv t p).2 t =
      linearInterpolant p.1 p.2 t := by
  have hs : gaussSigmaSq t ≠ 0 := (gaussSigmaSq_pos t).ne'
  change linearInterpolant (gaussReflLin t p).1 (gaussReflLin t p).2 t =
    linearInterpolant p.1 p.2 t
  simp only [linearInterpolant_def, smul_eq_mul, gaussReflLin, LinearMap.coe_mk, AddHom.coe_mk]
  field_simp [hs]
  dsimp [gaussSigmaSq]
  ring

private lemma gaussReflEquiv_residual_neg (t : ℝ) (p : ℝ × ℝ) :
    (targetVelocity (gaussReflEquiv t p).1 (gaussReflEquiv t p).2 -
      gaussCoeff t * linearInterpolant (gaussReflEquiv t p).1 (gaussReflEquiv t p).2 t) =
      -(targetVelocity p.1 p.2 - gaussCoeff t * linearInterpolant p.1 p.2 t) := by
  have hs : gaussSigmaSq t ≠ 0 := (gaussSigmaSq_pos t).ne'
  change (targetVelocity (gaussReflLin t p).1 (gaussReflLin t p).2 -
    gaussCoeff t * linearInterpolant (gaussReflLin t p).1 (gaussReflLin t p).2 t) =
    -(targetVelocity p.1 p.2 - gaussCoeff t * linearInterpolant p.1 p.2 t)
  simp only [targetVelocity_def, linearInterpolant_def, smul_eq_mul, gaussReflLin,
    LinearMap.coe_mk, AddHom.coe_mk, gaussCoeff]
  field_simp [hs]
  dsimp [gaussSigmaSq]
  ring

private lemma gaussianStd2D_eq_withDensity :
    (gaussianReal 0 1).prod (gaussianReal 0 1) =
      (volume : Measure (ℝ × ℝ)).withDensity
        (fun p ↦ gaussianPDF 0 1 p.1 * gaussianPDF 0 1 p.2) := by
  have h1 : (1 : ℝ≥0) ≠ 0 := one_ne_zero
  have hmeas_ρ : Measurable (fun p : ℝ × ℝ ↦ gaussianPDF 0 1 p.1 * gaussianPDF 0 1 p.2) :=
    ((measurable_gaussianPDF 0 1).comp measurable_fst).mul
      ((measurable_gaussianPDF 0 1).comp measurable_snd)
  ext s hs
  rw [Measure.prod_apply hs, withDensity_apply _ hs]
  have hvol : (volume : Measure (ℝ × ℝ)) = (volume : Measure ℝ).prod (volume : Measure ℝ) := rfl
  rw [hvol, ← lintegral_indicator hs, lintegral_prod]
  swap
  · exact (hmeas_ρ.indicator hs).aemeasurable
  have hmeas_sec : Measurable (fun x : ℝ ↦ (gaussianReal 0 1) (Prod.mk x ⁻¹' s)) := by
    have heq : (fun x : ℝ ↦ (gaussianReal 0 1) (Prod.mk x ⁻¹' s)) =
        fun x : ℝ ↦ ∫⁻ y : ℝ, s.indicator (1 : ℝ × ℝ → ℝ≥0∞) (x, y) ∂gaussianReal 0 1 := by
      ext x
      rw [← lintegral_indicator_one (measurable_prodMk_left hs)]
      refine lintegral_congr fun y ↦ ?_
      by_cases hxy : (x, y) ∈ s
      · have hy : y ∈ Prod.mk x ⁻¹' s := hxy
        simp [Set.indicator_of_mem hxy, Set.indicator_of_mem hy]
      · have hy : y ∉ Prod.mk x ⁻¹' s := hxy
        simp [Set.indicator_of_notMem hxy, Set.indicator_of_notMem hy]
    rw [heq]
    exact (measurable_const.indicator hs).lintegral_prod_right'
  rw [gaussianReal_of_var_ne_zero 0 h1]
  rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1)]
  swap
  · simpa [gaussianReal_of_var_ne_zero 0 h1] using hmeas_sec
  refine lintegral_congr fun x ↦ ?_
  dsimp only [Pi.mul_apply]
  rw [withDensity_apply _ (measurable_prodMk_left hs),
    ← lintegral_indicator (measurable_prodMk_left hs),
    ← lintegral_const_mul _ ((measurable_gaussianPDF 0 1).indicator (measurable_prodMk_left hs))]
  refine lintegral_congr fun y ↦ ?_
  by_cases hxy : (x, y) ∈ s
  · have hy : y ∈ Prod.mk x ⁻¹' s := hxy
    simp [Set.indicator_of_mem hxy, Set.indicator_of_mem hy]
  · have hy : y ∉ Prod.mk x ⁻¹' s := hxy
    simp [Set.indicator_of_notMem hxy, Set.indicator_of_notMem hy]

private lemma measurePreserving_gaussReflEquiv (t : ℝ) :
    MeasurePreserving (gaussReflEquiv t)
      ((gaussianReal 0 1).prod (gaussianReal 0 1))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  let f : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) := gaussReflEquiv t
  let ρ : ℝ × ℝ → ℝ≥0∞ := fun p ↦ gaussianPDF 0 1 p.1 * gaussianPDF 0 1 p.2
  have hf_cont : Continuous f := f.toContinuousLinearEquiv.continuous
  have hf_meas : Measurable f := hf_cont.measurable
  have hvol_map : Measure.map f (volume : Measure (ℝ × ℝ)) = volume := by
    have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
      Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
    ext s hs
    rw [Measure.map_apply hf_meas hs, Measure.addHaar_preimage_linearEquiv volume f s]
    have hdet : |LinearMap.det (↑f.symm : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))| = 1 := by
      change |LinearMap.det (gaussReflLin t)| = 1
      exact gaussReflEquiv_abs_det t
    rw [hdet, ENNReal.ofReal_one, one_mul]
  have hρ_meas : Measurable ρ :=
    ((measurable_gaussianPDF 0 1).comp measurable_fst).mul
      ((measurable_gaussianPDF 0 1).comp measurable_snd)
  have hρ_inv : ∀ p : ℝ × ℝ, ρ (f p) = ρ p := by
    intro p
    dsimp [ρ]
    simp only [gaussianPDF_def, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 _)]
    congr 1
    simp only [gaussianPDFReal_def, sub_zero, NNReal.coe_one, mul_one]
    have hsq := gaussReflEquiv_sq_norm t p
    calc
      (√(2 * π))⁻¹ * Real.exp (-(f p).1 ^ 2 / 2) *
          ((√(2 * π))⁻¹ * Real.exp (-(f p).2 ^ 2 / 2))
        = (√(2 * π))⁻¹ * (√(2 * π))⁻¹ *
            (Real.exp (-(f p).1 ^ 2 / 2) * Real.exp (-(f p).2 ^ 2 / 2)) := by ring
      _ = (√(2 * π))⁻¹ * (√(2 * π))⁻¹ *
            Real.exp (-((f p).1 ^ 2 + (f p).2 ^ 2) / 2) := by
          rw [← Real.exp_add]; congr 2; ring
      _ = (√(2 * π))⁻¹ * (√(2 * π))⁻¹ * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2) := by
          rw [hsq]
      _ = (√(2 * π))⁻¹ * (√(2 * π))⁻¹ *
            (Real.exp (-p.1 ^ 2 / 2) * Real.exp (-p.2 ^ 2 / 2)) := by
          rw [← Real.exp_add]; congr 2; ring
      _ = (√(2 * π))⁻¹ * Real.exp (-p.1 ^ 2 / 2) *
            ((√(2 * π))⁻¹ * Real.exp (-p.2 ^ 2 / 2)) := by ring
  refine ⟨hf_meas, ?_⟩
  ext s hs
  rw [Measure.map_apply hf_meas hs, gaussianStd2D_eq_withDensity]
  rw [withDensity_apply _ (hf_meas hs), withDensity_apply _ hs]
  have hrew : ∫⁻ p in f ⁻¹' s, ρ p ∂volume = ∫⁻ p in f ⁻¹' s, ρ (f p) ∂volume :=
    setLIntegral_congr_fun (hf_meas hs) fun p _ ↦ (hρ_inv p).symm
  rw [hrew, ← setLIntegral_map hs hρ_meas hf_meas, hvol_map]

/-- **Counterexample to Unqualified Corollary B.3(i)** (`\label{cor:few_step}`,
`appendix/02Additional_Proof.tex:87-95`, logged in `README.md#formalization-notes`):
On $\Omega = \mathbb{R} \times \mathbb{R}$ with independent standard Gaussian marginals
$\mu = \mathcal{N}(0, 1) \otimes \mathcal{N}(0, 1)$, $X_0(\omega) = \omega_1$, $X_1(\omega) =
\omega_2$, the smooth, globally $1$-Lipschitz optimal velocity field
$$v_{\theta^*}(x, \tau, \alpha) = \alpha \frac{2(\alpha \tau) - 1}{2(\alpha \tau)^2 -
2(\alpha \tau) + 1} x$$
satisfies every hypothesis of Proposition B.1 (`\label{prop:convergence}`) and Theorem B.2
(`\label{thm:marginal}`):
1. `IsCrossScaleConsistent vOpt`;
2. $(\tau, x) \mapsto v_{\theta^*}(x, \tau, \alpha)$ is continuous and uniformly $1$-Lipschitz in
   $x$ for all $\alpha \in (0, 1]$ and $\tau \in \mathbb{R}$;
3. $v_{\theta^*}(X_t, t, 1) =^{\mathrm{a.e.}} \mathbb{E}[X_1 - X_0 \mid X_t]$ for every
   $t \in \mathbb{R}$;
4. the exact secondary ODE endpoint $X_0 + \int_0^1 v_{\theta^*}(\Phi_{\mathrm{sec}}^{(\alpha)}
   (0, \tau, X_0), \tau, \alpha) \, d\tau$ has distribution $p_\alpha = \mathcal{N}(0,
   (1 - \alpha)^2 + \alpha^2)$ for every $\alpha \in (0, 1]$;
5. yet for **every** $\alpha \in (0, 1]$, the single Euler step along the primary trajectory at
   $t = 0$, $X_0 + \alpha v_{\theta^*}(X_0, 0, 1) = (1 - \alpha) X_0$, has distribution
   $\mathcal{N}(0, (1 - \alpha)^2) \neq \mathcal{N}(0, (1 - \alpha)^2 + \alpha^2) = p_\alpha$. -/
theorem cor_few_step_part1_counterexample :
    ∃ (μ : Measure (ℝ × ℝ)) (_ : IsProbabilityMeasure μ)
      (X₀ X₁ : ℝ × ℝ → ℝ) (vOpt : VelocityField ℝ) (Φsec : ℝ → ℝ → ℝ → ℝ → ℝ),
      Measurable X₀ ∧ Measurable X₁ ∧
      IndepFun X₀ X₁ μ ∧
      MemLp X₀ 2 μ ∧ MemLp X₁ 2 μ ∧
      IsCrossScaleConsistent vOpt ∧
      (∀ α ∈ Set.Ioc (0 : ℝ) 1,
        Continuous (fun p : ℝ × ℝ ↦ vOpt p.2 p.1 α) ∧
        ∀ τ : ℝ, LipschitzWith 1 (fun x : ℝ ↦ vOpt x τ α)) ∧
      (∀ t : ℝ,
        (fun ω ↦ vOpt (linearInterpolant (X₀ ω) (X₁ ω) t) t 1) =ᵐ[μ]
          μ[fun ω ↦ targetVelocity (X₀ ω) (X₁ ω) |
            MeasurableSpace.comap (fun ω ↦ linearInterpolant (X₀ ω) (X₁ ω) t) inferInstance]) ∧
      (∀ α ∈ Set.Ioc (0 : ℝ) 1, ∀ s x, Φsec α s s x = x) ∧
      (∀ α ∈ Set.Ioc (0 : ℝ) 1, ∀ s x τ,
        HasDerivAt (fun r ↦ Φsec α s r x) (vOpt (Φsec α s τ x) τ α) τ) ∧
      (∀ α ∈ Set.Ioc (0 : ℝ) 1,
        Measure.map (fun ω ↦ X₀ ω + ∫ τ in (0 : ℝ)..1, vOpt (Φsec α 0 τ (X₀ ω)) τ α) μ =
          interpolantMarginal X₀ X₁ μ α) ∧
      (∀ α ∈ Set.Ioc (0 : ℝ) 1,
        Measure.map (fun ω ↦ X₀ ω + α • vOpt (X₀ ω) 0 1) μ ≠
          interpolantMarginal X₀ X₁ μ α) := by
  let μ : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)
  have hprob : IsProbabilityMeasure μ := inferInstance
  let X₀ : ℝ × ℝ → ℝ := Prod.fst
  let X₁ : ℝ × ℝ → ℝ := Prod.snd
  have hmap_X₀ : Measure.map X₀ μ = gaussianReal 0 1 := by
    simp [μ, X₀]
  have hmap_X₁ : Measure.map X₁ μ = gaussianReal 0 1 := by
    simp [μ, X₁]
  have hindep : IndepFun X₀ X₁ μ := by
    rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable, hmap_X₀, hmap_X₁]
    simp [μ]
  have hmp_X₀ : MeasurePreserving X₀ μ (gaussianReal 0 1) := ⟨measurable_fst, hmap_X₀⟩
  have hmp_X₁ : MeasurePreserving X₁ μ (gaussianReal 0 1) := ⟨measurable_snd, hmap_X₁⟩
  have hX₀_L2 : MemLp X₀ 2 μ := by
    simpa [Function.comp_def] using
      (memLp_id_gaussianReal (μ := 0) (v := 1) 2).comp_measurePreserving hmp_X₀
  have hX₁_L2 : MemLp X₁ 2 μ := by
    simpa [Function.comp_def] using
      (memLp_id_gaussianReal (μ := 0) (v := 1) 2).comp_measurePreserving hmp_X₁
  have hX₀_int : Integrable X₀ μ := hX₀_L2.integrable one_le_two
  have hX₁_int : Integrable X₁ μ := hX₁_L2.integrable one_le_two
  have hV_int : Integrable (fun ω ↦ targetVelocity (X₀ ω) (X₁ ω)) μ := by
    simp_rw [targetVelocity_def]
    exact hX₁_int.sub hX₀_int
  have hint : ∫⁻ ω, ‖targetVelocity (X₀ ω) (X₁ ω)‖ₑ ∂μ < ∞ := hV_int.2
  have hv_cons : IsCrossScaleConsistent gaussVelocity := by
    rw [isCrossScaleConsistent_iff]
    intro x α hα t _
    dsimp [gaussVelocity]
    have hα0 : α ≠ 0 := hα.1.ne'
    simp only [one_mul, mul_div_cancel₀ _ hα0]
    ring
  have hv_reg : ∀ α ∈ Set.Ioc (0 : ℝ) 1,
      Continuous (fun p : ℝ × ℝ ↦ gaussVelocity p.2 p.1 α) ∧
      ∀ τ : ℝ, LipschitzWith 1 (fun x : ℝ ↦ gaussVelocity x τ α) := by
    intro α hα
    refine ⟨?_, ?_⟩
    · unfold gaussVelocity
      exact (continuous_const.mul
        (continuous_gaussCoeff.comp (continuous_const.mul continuous_fst))).mul continuous_snd
    · intro τ
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      simp only [NNReal.coe_one, one_mul, Real.dist_eq, gaussVelocity]
      have hsub : α * gaussCoeff (α * τ) * x - α * gaussCoeff (α * τ) * y =
          (α * gaussCoeff (α * τ)) * (x - y) := by ring
      rw [hsub, abs_mul, abs_mul, abs_of_pos hα.1]
      have hle : α * |gaussCoeff (α * τ)| ≤ 1 := by
        calc α * |gaussCoeff (α * τ)| ≤ 1 * 1 :=
              mul_le_mul hα.2 (abs_gaussCoeff_le_one (α * τ)) (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      calc α * |gaussCoeff (α * τ)| * |x - y| ≤ 1 * |x - y| :=
            mul_le_mul_of_nonneg_right hle (abs_nonneg _)
        _ = |x - y| := one_mul _
  have hvfm : ∀ t : ℝ,
      (fun ω ↦ gaussVelocity (linearInterpolant (X₀ ω) (X₁ ω) t) t 1) =ᵐ[μ]
        μ[fun ω ↦ targetVelocity (X₀ ω) (X₁ ω) |
          MeasurableSpace.comap (fun ω ↦ linearInterpolant (X₀ ω) (X₁ ω) t) inferInstance] := by
    intro t
    let Xt : ℝ × ℝ → ℝ := fun ω ↦ linearInterpolant (X₀ ω) (X₁ ω) t
    have hXt_meas : Measurable Xt := by
      simp only [Xt, linearInterpolant_def, smul_eq_mul, X₀, X₁]
      exact (measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd)
    have hXt_int : Integrable Xt μ := by
      simp only [Xt, linearInterpolant_def, smul_eq_mul]
      exact (hX₀_int.const_mul (1 - t)).add (hX₁_int.const_mul t)
    have h_lhs_eq : (fun ω ↦ gaussVelocity (Xt ω) t 1) = fun ω ↦ gaussCoeff t * Xt ω := by
      ext ω; simp [gaussVelocity]
    rw [h_lhs_eq]
    have h_lhs_int : Integrable (fun ω ↦ gaussCoeff t * Xt ω) μ := hXt_int.const_mul (gaussCoeff t)
    have hmt_le : MeasurableSpace.comap Xt inferInstance ≤ Prod.instMeasurableSpace :=
      hXt_meas.comap_le
    have h_lhs_sm : StronglyMeasurable[MeasurableSpace.comap Xt inferInstance]
        (fun ω ↦ gaussCoeff t * Xt ω) := by
      have hXt_mt : Measurable[MeasurableSpace.comap Xt inferInstance] Xt := comap_measurable Xt
      exact ((continuous_const.mul continuous_id).measurable.comp hXt_mt).stronglyMeasurable
    refine ae_eq_condExp_of_forall_setIntegral_eq hmt_le hV_int
      (fun s _ _ ↦ h_lhs_int.integrableOn) ?_ h_lhs_sm.aestronglyMeasurable
    intro s hs _
    rcases hs with ⟨B, hB, rfl⟩
    let R := gaussReflEquiv t
    have hmpR : MeasurePreserving R μ μ := measurePreserving_gaussReflEquiv t
    have hR_emb : MeasurableEmbedding R :=
      R.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
    have hpre : R ⁻¹' (Xt ⁻¹' B) = Xt ⁻¹' B := by
      ext ω
      simp only [Set.mem_preimage, Xt, X₀, X₁, R]
      rw [gaussReflEquiv_interpolant]
    let Y : ℝ × ℝ → ℝ := fun ω ↦ targetVelocity (X₀ ω) (X₁ ω) - gaussCoeff t * Xt ω
    have hY_odd : ∀ ω, Y (R ω) = -Y ω := fun ω ↦ gaussReflEquiv_residual_neg t ω
    have hset : ∫ ω in Xt ⁻¹' B, Y ω ∂μ = ∫ ω in Xt ⁻¹' B, (-Y ω) ∂μ := by
      have h1 := hmpR.setIntegral_preimage_emb hR_emb Y (Xt ⁻¹' B)
      rw [hpre] at h1
      calc ∫ ω in Xt ⁻¹' B, Y ω ∂μ
          = ∫ ω in Xt ⁻¹' B, Y (R ω) ∂μ := h1.symm
        _ = ∫ ω in Xt ⁻¹' B, (-Y ω) ∂μ := by simp_rw [hY_odd]
    rw [integral_neg] at hset
    have hY_zero : ∫ ω in Xt ⁻¹' B, Y ω ∂μ = 0 := by linarith
    have hsub := integral_sub (μ := μ.restrict (Xt ⁻¹' B))
      hV_int.integrableOn h_lhs_int.integrableOn
    change ∫ ω in Xt ⁻¹' B, Y ω ∂μ =
      (∫ ω in Xt ⁻¹' B, targetVelocity (X₀ ω) (X₁ ω) ∂μ) -
        ∫ ω in Xt ⁻¹' B, gaussCoeff t * Xt ω ∂μ at hsub
    linarith
  refine ⟨μ, hprob, X₀, X₁, gaussVelocity, gaussSecondaryFlow,
    measurable_fst, measurable_snd, hindep, hX₀_L2, hX₁_L2, hv_cons, hv_reg, hvfm,
    ?_, ?_, ?_, ?_⟩
  · intro α _ s x
    simp [gaussSecondaryFlow, gaussPrimaryFlow, div_self (gaussSigmaSq_pos (α * s)).ne']
  · intro α _ s x τ
    exact hasDerivAt_gaussSecondaryFlow α s x τ
  · intro α hα
    have hsec_end :
        Measure.map (gaussSecondaryFlow α 0 1) (Measure.map X₀ μ) =
          interpolantMarginal X₀ X₁ μ α := by
      have hend := secondary_marginal_endpoints (μ := μ) measurable_fst measurable_snd hint hα
        hv_cons (hv_reg α hα).1 (hv_reg α hα).2 (Eventually.of_forall fun t ↦ hvfm t)
        (fun s x ↦ by
          simp [gaussSecondaryFlow, gaussPrimaryFlow, div_self (gaussSigmaSq_pos (α * s)).ne'])
        (fun s x τ ↦ hasDerivAt_gaussSecondaryFlow α s x τ)
      exact hend.2
    have hcont_sec : Continuous (gaussSecondaryFlow α 0 1) := by
      unfold gaussSecondaryFlow gaussPrimaryFlow
      exact continuous_const.mul continuous_id
    rw [Measure.map_map hcont_sec.measurable measurable_fst] at hsec_end
    have hftc : (fun ω : ℝ × ℝ ↦ X₀ ω +
        ∫ τ in (0 : ℝ)..1, gaussVelocity (gaussSecondaryFlow α 0 τ (X₀ ω)) τ α) =
        fun ω : ℝ × ℝ ↦ gaussSecondaryFlow α 0 1 (X₀ ω) := by
      ext ω
      have hx0 : gaussSecondaryFlow α 0 0 (X₀ ω) = X₀ ω := by
        simp [gaussSecondaryFlow, gaussPrimaryFlow, gaussSigmaSq]
      have hcont_v : ContinuousOn
          (fun τ ↦ gaussVelocity (gaussSecondaryFlow α 0 τ (X₀ ω)) τ α) (Set.Icc (0 : ℝ) 1) := by
        have hflow_cont : Continuous (fun τ ↦ gaussSecondaryFlow α 0 τ (X₀ ω)) := by
          unfold gaussSecondaryFlow gaussPrimaryFlow gaussSigmaSq
          refine (Real.continuous_sqrt.comp ?_).mul continuous_const
          refine Continuous.div_const ?_ _
          exact ((continuous_const.mul ((continuous_const.mul continuous_id).pow 2)).sub
            (continuous_const.mul (continuous_const.mul continuous_id))).add continuous_const
        exact ((hv_reg α hα).1.comp (continuous_id.prodMk hflow_cont)).continuousOn
      exact cor_few_step_secondary_ode_endpoint gaussVelocity
        (fun τ ↦ gaussSecondaryFlow α 0 τ (X₀ ω)) (X₀ ω) α hx0
        (fun τ _ ↦ hasDerivAt_gaussSecondaryFlow α 0 (X₀ ω) τ) hcont_v
    rw [hftc]
    exact hsec_end
  · intro α hα
    have hsec_end :
        Measure.map (gaussSecondaryFlow α 0 1) (Measure.map X₀ μ) =
          interpolantMarginal X₀ X₁ μ α := by
      have hend := secondary_marginal_endpoints (μ := μ) measurable_fst measurable_snd hint hα
        hv_cons (hv_reg α hα).1 (hv_reg α hα).2 (Eventually.of_forall fun t ↦ hvfm t)
        (fun s x ↦ by
          simp [gaussSecondaryFlow, gaussPrimaryFlow, div_self (gaussSigmaSq_pos (α * s)).ne'])
        (fun s x τ ↦ hasDerivAt_gaussSecondaryFlow α s x τ)
      exact hend.2
    have hsec_fun : gaussSecondaryFlow α 0 1 = fun x ↦ Real.sqrt (gaussSigmaSq α) * x := by
      ext x
      simp [gaussSecondaryFlow, gaussPrimaryFlow, gaussSigmaSq]
    rw [hmap_X₀, hsec_fun, gaussianReal_map_const_mul] at hsec_end
    have heuler_fun : (fun ω : ℝ × ℝ ↦ X₀ ω + α • gaussVelocity (X₀ ω) 0 1) =
        (fun x : ℝ ↦ (1 - α) * x) ∘ X₀ := by
      ext ω
      simp only [Function.comp_apply, gaussVelocity, gaussCoeff, gaussSigmaSq, smul_eq_mul]
      ring
    have hm_euler : Measurable (fun x : ℝ ↦ (1 - α) * x) := measurable_const.mul measurable_id
    let vEuler : ℝ≥0 := NNReal.mk ((1 - α) ^ 2) (sq_nonneg _) * 1
    have heuler_law : Measure.map (fun ω : ℝ × ℝ ↦ X₀ ω + α • gaussVelocity (X₀ ω) 0 1) μ =
        gaussianReal ((1 - α) * 0) vEuler := by
      rw [heuler_fun, ← Measure.map_map hm_euler measurable_fst, hmap_X₀]
      exact gaussianReal_map_const_mul (1 - α)
    rw [heuler_law, ← hsec_end]
    intro hEq
    have hpair := (gaussianReal_ext_iff).mp hEq
    have hvar : (vEuler : ℝ) =
        ((NNReal.mk (Real.sqrt (gaussSigmaSq α) ^ 2) (sq_nonneg _) * 1 : ℝ≥0) : ℝ) :=
      congrArg NNReal.toReal hpair.2
    simp only [vEuler, mul_one, NNReal.coe_mk, Real.sq_sqrt (gaussSigmaSq_pos α).le] at hvar
    dsimp [gaussSigmaSq] at hvar
    nlinarith [hα.1]

end

end GaussianCounterexample

/-! ### Non-Degenerate Curved Intended-Domain Non-Vacuity on `EuclideanSpace ℝ (Fin d)` -/

section CurvedNonVacuity

noncomputable section

private def gaussVecVelocity {d : ℕ} : VelocityField (EuclideanSpace ℝ (Fin d)) :=
  fun x τ α ↦ (α * gaussCoeff (α * τ)) • x

private def gaussVecFlow {d : ℕ} (s t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  Real.sqrt (gaussSigmaSq t / gaussSigmaSq s) • x

private lemma hasDerivAt_gaussCoeff (t : ℝ) :
    HasDerivAt gaussCoeff (4 * t * (1 - t) / (gaussSigmaSq t) ^ 2) t := by
  unfold gaussCoeff
  have hnum : HasDerivAt (fun r : ℝ ↦ 2 * r - 1) 2 t := by
    have h1 : HasDerivAt (fun r : ℝ ↦ 2 * r) (2 * 1) t := by
      simpa using (hasDerivAt_id t).const_mul 2
    convert h1.sub (hasDerivAt_const t (1 : ℝ)) using 1
    ring
  have hden : HasDerivAt gaussSigmaSq (4 * t - 2) t := by
    unfold gaussSigmaSq
    have h1 : HasDerivAt (fun r : ℝ ↦ 2 * r ^ 2) (2 * (2 * t)) t := by
      simpa using (hasDerivAt_pow 2 t).const_mul 2
    have h2 : HasDerivAt (fun r : ℝ ↦ 2 * r) (2 * 1) t := by
      simpa using (hasDerivAt_id t).const_mul 2
    convert (h1.sub h2).add (hasDerivAt_const t (1 : ℝ)) using 1
    ring
  have hq := hnum.div hden (gaussSigmaSq_pos t).ne'
  convert hq using 1
  unfold gaussSigmaSq
  ring

private lemma hasDerivAt_gaussVecTraj {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    HasDerivAt (fun r ↦ Real.sqrt (gaussSigmaSq r) • x₀)
      (gaussVecVelocity (Real.sqrt (gaussSigmaSq t) • x₀) t 1) t := by
  have h := (hasDerivAt_sqrt_gaussSigmaSq t).smul_const x₀
  convert h using 1
  simp [gaussVecVelocity, smul_smul]

private lemma spatialVelocityJacobian_gaussVecVelocity {d : ℕ}
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    spatialVelocityJacobian gaussVecVelocity x t =
      gaussCoeff t • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
  rw [spatialVelocityJacobian_def]
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    gaussCoeff t • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))
  have hlin : (fun y : EuclideanSpace ℝ (Fin d) ↦ gaussVecVelocity y t 1) = ⇑L := by
    ext y; simp [gaussVecVelocity, L]
  rw [hlin]
  exact L.fderiv

private lemma trajectoryAcceleration_gaussVecVelocity {d : ℕ}
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    trajectoryAcceleration gaussVecVelocity x t =
      (1 / (gaussSigmaSq t) ^ 2) • x := by
  have htemp : temporalVelocityDeriv gaussVecVelocity x t =
      (4 * t * (1 - t) / (gaussSigmaSq t) ^ 2) • x := by
    rw [temporalVelocityDeriv_def]
    have hfun : (fun r : ℝ ↦ gaussVecVelocity x r 1) = fun r : ℝ ↦ gaussCoeff r • x := by
      ext r; simp [gaussVecVelocity]
    rw [hfun]
    exact ((hasDerivAt_gaussCoeff t).smul_const x).deriv
  have hjac := spatialVelocityJacobian_gaussVecVelocity x t
  have hcoeff : 4 * t * (1 - t) / (gaussSigmaSq t) ^ 2 + gaussCoeff t * gaussCoeff t =
      1 / (gaussSigmaSq t) ^ 2 := by
    have hs : gaussSigmaSq t ≠ 0 := (gaussSigmaSq_pos t).ne'
    dsimp [gaussCoeff, gaussSigmaSq] at hs ⊢
    field_simp [hs]
    ring
  rw [trajectoryAcceleration_def, advectiveAcceleration_def, htemp, hjac]
  simp only [smul_apply, ContinuousLinearMap.id_apply, gaussVecVelocity, one_mul]
  rw [smul_smul, ← add_smul, hcoeff]

/-- **Curved Intended-Domain Non-Vacuity on `EuclideanSpace ℝ (Fin d)` ($d \ge 1$)**:
The curved Gaussian velocity field $v(x, \tau, \alpha) = \alpha \frac{2(\alpha \tau) - 1}
{2(\alpha \tau)^2 - 2(\alpha \tau) + 1} x$, its exact primary flow
$\Phi(s, t, x) = \sqrt{(2t^2 - 2t + 1) / (2s^2 - 2s + 1)} \cdot x$, and its exact trajectory
$\psi(t) = \Phi(0, t, e_0) = \sqrt{2t^2 - 2t + 1} \cdot e_0$ on `EuclideanSpace ℝ (Fin d)`
($d \ge 1$) jointly satisfy:
1. `IsCrossScaleConsistent v`, `IsSelfConsistentFlowMap Φ`, $\Phi(s, s, x) = x$,
   $\partial_t \Phi(s, t, x) = v(\Phi(s, t, x), t, 1)$, and $\Phi(0, t, e_0) = \psi(t)$;
2. non-zero spatial Jacobian $\nabla_x v(e_0, 0, 1) \neq 0$, non-zero temporal derivative
   $\partial_t v(e_0, 1/2, 1) \neq 0$, and non-zero trajectory acceleration
   $\mathbf{a}(\psi(t), t) \neq 0$ for all $t \in [0, 1]$;
3. the nontrivial cross-scale coherence PDE (`crossScale_coherence_pde`) on $[0, 1)$;
4. strictly positive one-step Euler error $\|\psi(1) - (\psi(0) + v(\psi(0), 0, 1))\| = 1 > 0$;
5. Theorem 3.1's global $K$-step Euler truncation error bound (`euler_truncation_error_bound`) with
   $L = 1$ and $A = 2 \sqrt{2}$ for every $K \ge 1$. -/
theorem recfm_intended_domain_nonvacuity (d : ℕ) (hd : 1 ≤ d) :
    ∃ (v : VelocityField (EuclideanSpace ℝ (Fin d)))
      (Φ : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (ψ : ℝ → EuclideanSpace ℝ (Fin d))
      (e₀ : EuclideanSpace ℝ (Fin d)),
      ‖e₀‖ = 1 ∧
      IsCrossScaleConsistent v ∧
      IsSelfConsistentFlowMap Φ ∧
      (∀ s x, Φ s s x = x) ∧
      (∀ s x t, HasDerivAt (fun r ↦ Φ s r x) (v (Φ s t x) t 1) t) ∧
      (∀ t : ℝ, Φ 0 t e₀ = ψ t) ∧
      (∀ t : ℝ, HasDerivAt ψ (v (ψ t) t 1) t) ∧
      spatialVelocityJacobian v e₀ 0 ≠ 0 ∧
      temporalVelocityDeriv v e₀ (1 / 2) ≠ 0 ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, trajectoryAcceleration v (ψ t) t ≠ 0) ∧
      (∀ t ∈ Set.Ico (0 : ℝ) 1,
        t • temporalVelocityDeriv v e₀ t + v e₀ t 1 = scaleVelocityDeriv v e₀ t) ∧
      ‖ψ 1 - (ψ 0 + (1 : ℝ) • v (ψ 0) 0 1)‖ = 1 ∧
      (∀ K : ℕ, 1 ≤ K →
        ‖ψ 1 - forwardEulerTrajectory v (ψ 0) (1 / (K : ℝ)) K‖ ≤
          (1 / (K : ℝ)) / 2 * ((Real.exp 1 - 1) / 1) * (2 * Real.sqrt 2)) := by
  let i0 : Fin d := ⟨0, hd⟩
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i0 (1 : ℝ)
  let ψ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ Real.sqrt (gaussSigmaSq t) • e₀
  have he₀_norm : ‖e₀‖ = 1 := by
    change ‖PiLp.single (p := 2) (β := fun _ : Fin d ↦ ℝ) i0 (1 : ℝ)‖ = 1
    rw [PiLp.norm_single]
    norm_num
  have he₀_ne : e₀ ≠ 0 := by
    intro h
    rw [h, norm_zero] at he₀_norm
    norm_num at he₀_norm
  have hv_cons : IsCrossScaleConsistent (gaussVecVelocity (d := d)) := by
    rw [isCrossScaleConsistent_iff]
    intro x α hα t _
    dsimp [gaussVecVelocity]
    rw [one_mul, mul_div_cancel₀ _ hα.1.ne', smul_smul, one_mul]
  have hΦ_self : IsSelfConsistentFlowMap (gaussVecFlow (d := d)) := by
    rw [isSelfConsistentFlowMap_iff]
    intro s u t x _ _ _ _
    dsimp [gaussVecFlow]
    rw [smul_smul, ← Real.sqrt_mul (div_nonneg (gaussSigmaSq_pos t).le (gaussSigmaSq_pos u).le)]
    have hdiv : gaussSigmaSq t / gaussSigmaSq u * (gaussSigmaSq u / gaussSigmaSq s) =
        gaussSigmaSq t / gaussSigmaSq s := by
      field_simp [(gaussSigmaSq_pos u).ne', (gaussSigmaSq_pos s).ne']
    rw [hdiv]
  have hΦ_id : ∀ s x, gaussVecFlow (d := d) s s x = x := by
    intro s x
    simp [gaussVecFlow, div_self (gaussSigmaSq_pos s).ne']
  have hΦ_deriv : ∀ s x t, HasDerivAt (fun r ↦ gaussVecFlow (d := d) s r x)
      (gaussVecVelocity (gaussVecFlow (d := d) s t x) t 1) t := by
    intro s x t
    have hfun : (fun r ↦ gaussVecFlow (d := d) s r x) =
        fun r ↦ Real.sqrt (gaussSigmaSq r) • ((Real.sqrt (gaussSigmaSq s))⁻¹ • x) := by
      funext r
      dsimp [gaussVecFlow]
      rw [Real.sqrt_div (gaussSigmaSq_pos r).le, div_eq_mul_inv, smul_smul]
    rw [hfun]
    have h := (hasDerivAt_sqrt_gaussSigmaSq t).smul_const ((Real.sqrt (gaussSigmaSq s))⁻¹ • x)
    convert h using 1
    dsimp [gaussVecVelocity, gaussVecFlow]
    rw [Real.sqrt_div (gaussSigmaSq_pos t).le, div_eq_mul_inv, smul_smul, smul_smul]
    congr 1
    simp only [one_mul]
    ring
  have hΦ_ψ : ∀ t : ℝ, gaussVecFlow (d := d) 0 t e₀ = ψ t := by
    intro t
    simp [gaussVecFlow, ψ, gaussSigmaSq]
  have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ (gaussVecVelocity (ψ t) t 1) t :=
    hasDerivAt_gaussVecTraj e₀
  have hjac_ne : spatialVelocityJacobian (gaussVecVelocity (d := d)) e₀ 0 ≠ 0 := by
    rw [spatialVelocityJacobian_gaussVecVelocity]
    intro hzero
    have hval := congrArg (fun L ↦ L e₀) hzero
    simp only [smul_apply, ContinuousLinearMap.id_apply, zero_apply,
      gaussCoeff, gaussSigmaSq] at hval
    have hneg : (-1 : ℝ) • e₀ = 0 := by
      convert hval using 1; norm_num
    rw [neg_smul, one_smul, neg_eq_zero] at hneg
    exact he₀_ne hneg
  have htemp_ne : temporalVelocityDeriv (gaussVecVelocity (d := d)) e₀ (1 / 2) ≠ 0 := by
    have htemp : temporalVelocityDeriv (gaussVecVelocity (d := d)) e₀ (1 / 2) =
        (4 * (1 / 2 : ℝ) * (1 - 1 / 2) / (gaussSigmaSq (1 / 2)) ^ 2) • e₀ := by
      rw [temporalVelocityDeriv_def]
      have hfun : (fun r : ℝ ↦ gaussVecVelocity e₀ r 1) = fun r : ℝ ↦ gaussCoeff r • e₀ := by
        ext r; simp [gaussVecVelocity]
      rw [hfun]
      exact ((hasDerivAt_gaussCoeff (1 / 2)).smul_const e₀).deriv
    rw [htemp]
    have hc : (4 * (1 / 2 : ℝ) * (1 - 1 / 2) / (gaussSigmaSq (1 / 2)) ^ 2) ≠ 0 := by
      dsimp [gaussSigmaSq]; norm_num
    exact smul_ne_zero hc he₀_ne
  have hacc_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      trajectoryAcceleration (gaussVecVelocity (d := d)) (ψ t) t ≠ 0 := by
    intro t _
    rw [trajectoryAcceleration_gaussVecVelocity]
    dsimp [ψ]
    rw [smul_smul]
    have hc : 1 / (gaussSigmaSq t) ^ 2 * Real.sqrt (gaussSigmaSq t) ≠ 0 :=
      mul_ne_zero (one_div_ne_zero (pow_ne_zero 2 (gaussSigmaSq_pos t).ne'))
        (Real.sqrt_pos.mpr (gaussSigmaSq_pos t)).ne'
    exact smul_ne_zero hc he₀_ne
  have hpde : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      t • temporalVelocityDeriv (gaussVecVelocity (d := d)) e₀ t +
        gaussVecVelocity e₀ t 1 = scaleVelocityDeriv (gaussVecVelocity (d := d)) e₀ t := by
    intro t ht
    refine crossScale_coherence_pde hv_cons e₀ ht ?_
    have hprod : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ p.2 * gaussCoeff (p.2 * p.1)) (t, 1) := by
      have hmul : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ p.2 * p.1) (t, 1) :=
        differentiableAt_snd.mul differentiableAt_fst
      have hgc : DifferentiableAt ℝ gaussCoeff (1 * t) :=
        (hasDerivAt_gaussCoeff (1 * t)).differentiableAt
      have hcomp : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ gaussCoeff (p.2 * p.1)) (t, 1) := by
        simpa [Function.comp_def] using hgc.comp (t, 1) hmul
      exact differentiableAt_snd.mul hcomp
    simpa [gaussVecVelocity] using hprod.smul_const e₀
  have heuler_err : ‖ψ 1 - (ψ 0 + (1 : ℝ) • gaussVecVelocity (ψ 0) 0 1)‖ = 1 := by
    have hψ1 : ψ 1 = e₀ := by simp [ψ, gaussSigmaSq]
    have hψ0 : ψ 0 = e₀ := by simp [ψ, gaussSigmaSq]
    have hv0 : gaussVecVelocity e₀ 0 1 = -e₀ := by
      simp [gaussVecVelocity, gaussCoeff, gaussSigmaSq]
    rw [hψ1, hψ0, hv0, one_smul, add_neg_cancel, sub_zero, he₀_norm]
  have htrunc : ∀ K : ℕ, 1 ≤ K →
      ‖ψ 1 - forwardEulerTrajectory (gaussVecVelocity (d := d)) (ψ 0) (1 / (K : ℝ)) K‖ ≤
        (1 / (K : ℝ)) / 2 * ((Real.exp 1 - 1) / 1) * (2 * Real.sqrt 2) := by
    intro K hK
    have hv_diff : ∀ u ∈ Set.Icc (0 : ℝ) 1,
        DifferentiableAt ℝ (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ gaussVecVelocity p.1 p.2 1)
          (ψ u, u) := by
      intro u _
      have hgc : DifferentiableAt ℝ gaussCoeff u := (hasDerivAt_gaussCoeff u).differentiableAt
      have hc : DifferentiableAt ℝ (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ gaussCoeff p.2)
          (ψ u, u) := by
        simpa [Function.comp_def] using hgc.comp (ψ u, u) differentiableAt_snd
      have hfun : (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ gaussVecVelocity p.1 p.2 1) =
          fun p ↦ gaussCoeff p.2 • p.1 := by
        ext p; simp [gaussVecVelocity]
      rw [hfun]
      exact hc.smul differentiableAt_fst
    have hx_diff : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ x : EuclideanSpace ℝ (Fin d),
        DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ gaussVecVelocity y u 1) x := by
      intro u _ x
      let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
        gaussCoeff u • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))
      have hlin : (fun y : EuclideanSpace ℝ (Fin d) ↦ gaussVecVelocity y u 1) = ⇑L := by
        ext y; simp [gaussVecVelocity, L]
      rw [hlin]
      exact L.differentiableAt
    have hL : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ x : EuclideanSpace ℝ (Fin d),
        ‖spatialVelocityJacobian (gaussVecVelocity (d := d)) x u‖ ≤ 1 := by
      intro u _ x
      rw [spatialVelocityJacobian_gaussVecVelocity, norm_smul, Real.norm_eq_abs]
      have hid : ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))‖ ≤ 1 :=
        ContinuousLinearMap.norm_id_le
      calc |gaussCoeff u| * ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))‖
          ≤ 1 * 1 := mul_le_mul (abs_gaussCoeff_le_one u) hid (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hA : ∀ u ∈ Set.Icc (0 : ℝ) 1,
        ‖trajectoryAcceleration (gaussVecVelocity (d := d)) (ψ u) u‖ ≤ 2 * Real.sqrt 2 := by
      intro u _
      rw [trajectoryAcceleration_gaussVecVelocity]
      dsimp [ψ]
      rw [smul_smul, norm_smul, he₀_norm, mul_one, Real.norm_of_nonneg]
      swap
      · exact mul_nonneg (one_div_nonneg.mpr (sq_nonneg _)) (Real.sqrt_nonneg _)
      have hhalf : (1 / 2 : ℝ) ≤ gaussSigmaSq u := gaussSigmaSq_ge_half u
      have hpos : 0 < gaussSigmaSq u := gaussSigmaSq_pos u
      have hsqrt_le : Real.sqrt (gaussSigmaSq u) ≤ gaussSigmaSq u * Real.sqrt 2 := by
        have h1 : Real.sqrt (gaussSigmaSq u) * Real.sqrt 2 = Real.sqrt (2 * gaussSigmaSq u) := by
          rw [← Real.sqrt_mul hpos.le, mul_comm]
        have h2 : 1 ≤ 2 * gaussSigmaSq u := by linarith
        have h3 : Real.sqrt (2 * gaussSigmaSq u) ≤ 2 * gaussSigmaSq u := by
          nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 * gaussSigmaSq u by linarith),
            Real.sqrt_nonneg (2 * gaussSigmaSq u)]
        have h4 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        have h5 : 2 * Real.sqrt (gaussSigmaSq u) =
            Real.sqrt (2 * gaussSigmaSq u) * Real.sqrt 2 := by
          rw [← h1, mul_assoc, h4, mul_comm]
        have h6 : Real.sqrt (2 * gaussSigmaSq u) * Real.sqrt 2 ≤
            (2 * gaussSigmaSq u) * Real.sqrt 2 :=
          mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg 2)
        linarith
      calc 1 / (gaussSigmaSq u) ^ 2 * Real.sqrt (gaussSigmaSq u)
          ≤ 1 / (gaussSigmaSq u) ^ 2 * (gaussSigmaSq u * Real.sqrt 2) :=
            mul_le_mul_of_nonneg_left hsqrt_le (one_div_nonneg.mpr (sq_nonneg _))
        _ = Real.sqrt 2 / gaussSigmaSq u := by field_simp [hpos.ne']
        _ ≤ Real.sqrt 2 / (1 / 2 : ℝ) := by
            exact div_le_div_of_nonneg_left (Real.sqrt_nonneg 2) (by norm_num) hhalf
        _ = 2 * Real.sqrt 2 := by ring
    exact euler_truncation_error_bound gaussVecVelocity ψ hK zero_lt_one (by positivity)
      (fun u _ ↦ hψ_deriv u) hv_diff hx_diff hL hA
  exact ⟨gaussVecVelocity, gaussVecFlow, ψ, e₀, he₀_norm, hv_cons, hΦ_self, hΦ_id, hΦ_deriv,
    hΦ_ψ, hψ_deriv, hjac_ne, htemp_ne, hacc_ne, hpde, heuler_err, htrunc⟩

end

end CurvedNonVacuity

end Papers.arxiv_2605_26535

end
