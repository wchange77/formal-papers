module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Birgit Hillebrecht, Benjamin Unger,
   "Certified machine learning: A posteriori error estimation for physics-informed neural
   networks", arXiv:2203.17055 (v1), https://arxiv.org/abs/2203.17055, DOI:
   https://doi.org/10.1109/IJCNN55064.2022.9892569. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Core Definitions for PINN A Posteriori Error Estimation

Foundational definitions for the initial value problem setting, Lipschitz right-hand sides,
machine learning prediction errors, ordinary differential equation residuals, error integrals,
composite trapezoidal approximations, smooth residual upper bounds, and physics-informed neural
network loss functionals.

## Main declarations

- `Papers.arxiv_2203_17055.timeInterval`: Time horizon $\mathbb{T} = [0, t_{\mathrm{f}})$ for
  $t_{\mathrm{f}} \in \mathbb{R}_+ \cup \{\infty\}$.
- `Papers.arxiv_2203_17055.IsODESolution`: Classical continuously differentiable solution on
  $\mathbb{T}$ to $\dot{x}(t) = f(t, x(t))$, $x(0) = x_0$.
- `Papers.arxiv_2203_17055.IsLipschitzRHS`: Joint continuity and uniform spatial Lipschitz
  continuity of $f$ with constant $L > 0$.
- `Papers.arxiv_2203_17055.IsTimeDepLipschitzRHS`: Time-dependent spatial Lipschitz condition
  with continuous bound $\ell(t) \ge 0$.
- `Papers.arxiv_2203_17055.predictionError`: Prediction error $e(t) = x(t) - \hat{x}(t)$.
- `Papers.arxiv_2203_17055.odeResidual`: ODE residual
  $\mathcal{R}_{\hat{\varphi}}(t) = \dot{\hat{x}}(t) - f(t, \hat{x}(t))$.
- `Papers.arxiv_2203_17055.errorIntegral`: Exponentially weighted residual integral
  $I(t, \delta)$.
- `Papers.arxiv_2203_17055.trapezoidalErrorApprox`: Composite trapezoidal approximation
  $\hat{I}_n(t, \delta)$.
- `Papers.arxiv_2203_17055.trapezoidalIntegrationError`: Quadrature error bound
  $E_{\mathrm{Int}}$.
- `Papers.arxiv_2203_17055.smoothResidualBound`: Smooth upper bound
  $\delta(t) = \sqrt{\|\mathcal{R}(t)\|^2 + \mu^2}$.
- `Papers.arxiv_2203_17055.pinnDataLoss`, `Papers.arxiv_2203_17055.pinnPhysicsLoss`,
  `Papers.arxiv_2203_17055.pinnTotalLoss`: PINN data, physics collocation, and combined loss
  functionals.
- `Papers.arxiv_2203_17055.expectedMLError`, `Papers.arxiv_2203_17055.requiredSubintervals`:
  A priori expected ML error and trapezoidal subinterval count $N_{\mathrm{SI}}$.

## Source correspondence

- `arXiv:2203.17055v1` (`HilU22.tex`), Section II (`eq::ode_base`, `ass::Lipschitz`,
  `eq::flow_map`, `eq::ml_error`), Section III (`eq::residual`, `eq::ode_perturbed`,
  `thm::core_result`, `lemma::trpz_rule`, `eq::delta_construction`), Section IV (`eq::Ldata`,
  `eq::Lphys`, `eq::contr_E_I`, `eq::N_SI`), and Section V (`E_\mathrm{init}`, `E_\mathrm{PI}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_17055

open Set Finset

/-! ### Time horizon and initial value problem setup -/

/-- The time interval $\mathbb{T} = [0, t_{\mathrm{f}})$ for a final time
$t_{\mathrm{f}} \in \mathbb{R}_+ \cup \{\infty\}$, represented via `WithTop ℝ`. -/
def timeInterval (tf : WithTop ℝ) : Set ℝ :=
  {t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < tf}

theorem timeInterval_def (tf : WithTop ℝ) :
    timeInterval tf = {t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < tf} := by
  simp [timeInterval]

@[simp]
theorem mem_timeInterval_iff {tf : WithTop ℝ} {t : ℝ} :
    t ∈ timeInterval tf ↔ 0 ≤ t ∧ (t : WithTop ℝ) < tf := by
  simp [timeInterval]

@[simp]
theorem timeInterval_top : timeInterval ⊤ = Ici (0 : ℝ) := by
  ext t
  simp

@[simp]
theorem timeInterval_coe (T : ℝ) : timeInterval (T : WithTop ℝ) = Ico (0 : ℝ) T := by
  ext t
  simp

/-- Zero belongs to $\mathbb{T} = [0, t_{\mathrm{f}})$ whenever $t_{\mathrm{f}} > 0$. -/
theorem zero_mem_timeInterval {tf : WithTop ℝ} (htf : (0 : WithTop ℝ) < tf) :
    (0 : ℝ) ∈ timeInterval tf :=
  mem_timeInterval_iff.mpr ⟨le_rfl, htf⟩

/-- Any closed interval $[0, t]$ with $t \in \mathbb{T}$ is contained in $\mathbb{T}$. -/
theorem Icc_zero_subset_timeInterval {tf : WithTop ℝ} {t : ℝ} (ht : t ∈ timeInterval tf) :
    Icc (0 : ℝ) t ⊆ timeInterval tf := by
  intro s hs
  rw [mem_timeInterval_iff] at ht ⊢
  exact ⟨hs.1, lt_of_le_of_lt (WithTop.coe_le_coe.mpr hs.2) ht.2⟩

/-- A trajectory $x : \mathbb{R} \to E$ is a classical continuously differentiable solution of the
initial value problem $\dot{x}(t) = f(t, x(t))$ on $\mathbb{T} = [0, t_{\mathrm{f}})$ with
initial condition $x(0) = x_0$. -/
def IsODESolution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (tf : WithTop ℝ) (f : ℝ → E → E) (x₀ : E) (x : ℝ → E) : Prop :=
  x 0 = x₀ ∧
  (∀ t ∈ timeInterval tf, DifferentiableAt ℝ x t) ∧
  ContinuousOn (deriv x) (timeInterval tf) ∧
  ∀ t ∈ timeInterval tf, deriv x t = f t (x t)

theorem isODESolution_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (tf : WithTop ℝ) (f : ℝ → E → E) (x₀ : E) (x : ℝ → E) :
    IsODESolution tf f x₀ x ↔
      x 0 = x₀ ∧
      (∀ t ∈ timeInterval tf, DifferentiableAt ℝ x t) ∧
      ContinuousOn (deriv x) (timeInterval tf) ∧
      ∀ t ∈ timeInterval tf, deriv x t = f t (x t) := by
  simp [IsODESolution]

/-- A candidate trajectory $\hat{x} : \mathbb{R} \to E$ is continuously differentiable on
$\mathbb{T} = [0, t_{\mathrm{f}})$. -/
def IsSmoothCandidate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (tf : WithTop ℝ) (xhat : ℝ → E) : Prop :=
  (∀ t ∈ timeInterval tf, DifferentiableAt ℝ xhat t) ∧
  ContinuousOn (deriv xhat) (timeInterval tf)

theorem isSmoothCandidate_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (tf : WithTop ℝ) (xhat : ℝ → E) :
    IsSmoothCandidate tf xhat ↔
      (∀ t ∈ timeInterval tf, DifferentiableAt ℝ xhat t) ∧
      ContinuousOn (deriv xhat) (timeInterval tf) := by
  simp [IsSmoothCandidate]

/-- Standing Lipschitz hypothesis on the ODE right-hand side $f$: $f$ is jointly continuous on
$\mathbb{T} \times E$ and globally Lipschitz in its second argument with constant $L > 0$. -/
def IsLipschitzRHS {E : Type*} [NormedAddCommGroup E]
    (tf : WithTop ℝ) (f : ℝ → E → E) (L : ℝ) : Prop :=
  0 < L ∧
  ContinuousOn (Function.uncurry f) (timeInterval tf ×ˢ univ) ∧
  ∀ t ∈ timeInterval tf, ∀ x y : E, ‖f t x - f t y‖ ≤ L * ‖x - y‖

theorem isLipschitzRHS_def {E : Type*} [NormedAddCommGroup E]
    (tf : WithTop ℝ) (f : ℝ → E → E) (L : ℝ) :
    IsLipschitzRHS tf f L ↔
      0 < L ∧
      ContinuousOn (Function.uncurry f) (timeInterval tf ×ˢ univ) ∧
      ∀ t ∈ timeInterval tf, ∀ x y : E, ‖f t x - f t y‖ ≤ L * ‖x - y‖ := by
  simp [IsLipschitzRHS]

/-- Time-dependent spatial Lipschitz condition $\|f(t, x) - f(t, y)\| \le \ell(t) \|x - y\|$
with continuous non-negative bound $\ell : \mathbb{T} \to \mathbb{R}_{\ge 0}$. -/
def IsTimeDepLipschitzRHS {E : Type*} [NormedAddCommGroup E]
    (tf : WithTop ℝ) (f : ℝ → E → E) (ℓ : ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry f) (timeInterval tf ×ˢ univ) ∧
  ContinuousOn ℓ (timeInterval tf) ∧
  (∀ t ∈ timeInterval tf, 0 ≤ ℓ t) ∧
  ∀ t ∈ timeInterval tf, ∀ x y : E, ‖f t x - f t y‖ ≤ ℓ t * ‖x - y‖

theorem isTimeDepLipschitzRHS_def {E : Type*} [NormedAddCommGroup E]
    (tf : WithTop ℝ) (f : ℝ → E → E) (ℓ : ℝ → ℝ) :
    IsTimeDepLipschitzRHS tf f ℓ ↔
      ContinuousOn (Function.uncurry f) (timeInterval tf ×ˢ univ) ∧
      ContinuousOn ℓ (timeInterval tf) ∧
      (∀ t ∈ timeInterval tf, 0 ≤ ℓ t) ∧
      ∀ t ∈ timeInterval tf, ∀ x y : E, ‖f t x - f t y‖ ≤ ℓ t * ‖x - y‖ := by
  simp [IsTimeDepLipschitzRHS]

/-- Every constant-Lipschitz right-hand side satisfies the time-dependent Lipschitz condition
with $\ell(t) \equiv L$. -/
theorem IsLipschitzRHS.toTimeDep {E : Type*} [NormedAddCommGroup E]
    {tf : WithTop ℝ} {f : ℝ → E → E} {L : ℝ} (hf : IsLipschitzRHS tf f L) :
    IsTimeDepLipschitzRHS tf f (fun _ => L) := by
  rw [isLipschitzRHS_def] at hf
  rw [isTimeDepLipschitzRHS_def]
  exact ⟨hf.2.1, continuousOn_const, fun _ _ => hf.1.le, hf.2.2⟩

/-! ### Prediction error and ODE residual -/

/-- The machine learning prediction error $e(t) = x(t) - \hat{x}(t)$. -/
def predictionError {E : Type*} [Sub E] (x xhat : ℝ → E) (t : ℝ) : E :=
  x t - xhat t

theorem predictionError_def {E : Type*} [Sub E] (x xhat : ℝ → E) (t : ℝ) :
    predictionError x xhat t = x t - xhat t := by
  simp [predictionError]

@[simp]
theorem predictionError_apply {E : Type*} [Sub E] (x xhat : ℝ → E) (t : ℝ) :
    predictionError x xhat t = x t - xhat t := by
  simp [predictionError]

/-- The ODE residual $\mathcal{R}_{\hat{\varphi}}(t) = \dot{\hat{x}}(t) - f(t, \hat{x}(t))$. -/
noncomputable def odeResidual {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E → E) (xhat : ℝ → E) (t : ℝ) : E :=
  deriv xhat t - f t (xhat t)

theorem odeResidual_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E → E) (xhat : ℝ → E) (t : ℝ) :
    odeResidual f xhat t = deriv xhat t - f t (xhat t) := by
  simp [odeResidual]

@[simp]
theorem odeResidual_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E → E) (xhat : ℝ → E) (t : ℝ) :
    odeResidual f xhat t = deriv xhat t - f t (xhat t) := by
  simp [odeResidual]

/-- Any smooth candidate $\hat{x}$ solves the perturbed initial value problem
$\dot{\hat{x}}(t) = f(t, \hat{x}(t)) + \mathcal{R}_{\hat{\varphi}}(t)$,
$\hat{x}(0) = \hat{x}(0)$. -/
theorem isODESolution_perturbed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {tf : WithTop ℝ} {f : ℝ → E → E} {xhat : ℝ → E}
    (hxhat : IsSmoothCandidate tf xhat) :
    IsODESolution tf (fun t y => f t y + odeResidual f xhat t) (xhat 0) xhat := by
  rw [isSmoothCandidate_def] at hxhat
  rw [isODESolution_def]
  refine ⟨rfl, hxhat.1, hxhat.2, fun t _ => ?_⟩
  simp [odeResidual]

/-! ### Error bounds, trapezoidal quadrature, and smooth residual envelope -/

/-- The exponentially weighted residual integral
$I(t, \delta) = \int_0^t \mathrm{e}^{L(t-s)} \delta(s) \, \mathrm{d}s$. -/
noncomputable def errorIntegral (L : ℝ) (δ : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, Real.exp (L * (t - s)) * δ s

theorem errorIntegral_def (L : ℝ) (δ : ℝ → ℝ) (t : ℝ) :
    errorIntegral L δ t = ∫ s in (0 : ℝ)..t, Real.exp (L * (t - s)) * δ s := by
  simp [errorIntegral]

@[simp]
theorem errorIntegral_zero (L : ℝ) (δ : ℝ → ℝ) :
    errorIntegral L δ 0 = 0 := by
  simp [errorIntegral]

/-- Composite trapezoidal rule approximation $\hat{I}_n(t, \delta)$ to $I(t, \delta)$
using $n$ uniform subintervals of $[0, t]$. -/
noncomputable def trapezoidalErrorApprox (L : ℝ) (δ : ℝ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  (t / (2 * (n : ℝ))) * Real.exp (L * t) *
    ∑ i ∈ range n,
      (Real.exp (-L * (((i + 1 : ℕ) : ℝ) / (n : ℝ)) * t) *
          δ (((i + 1 : ℕ) : ℝ) / (n : ℝ) * t) +
        Real.exp (-L * ((i : ℝ) / (n : ℝ)) * t) *
          δ ((i : ℝ) / (n : ℝ) * t))

theorem trapezoidalErrorApprox_def (L : ℝ) (δ : ℝ → ℝ) (n : ℕ) (t : ℝ) :
    trapezoidalErrorApprox L δ n t =
      (t / (2 * (n : ℝ))) * Real.exp (L * t) *
        ∑ i ∈ range n,
          (Real.exp (-L * (((i + 1 : ℕ) : ℝ) / (n : ℝ)) * t) *
              δ (((i + 1 : ℕ) : ℝ) / (n : ℝ) * t) +
            Real.exp (-L * ((i : ℝ) / (n : ℝ)) * t) *
              δ ((i : ℝ) / (n : ℝ) * t)) := by
  simp [trapezoidalErrorApprox]

@[simp]
theorem trapezoidalErrorApprox_zero_time (L : ℝ) (δ : ℝ → ℝ) (n : ℕ) :
    trapezoidalErrorApprox L δ n 0 = 0 := by
  simp [trapezoidalErrorApprox]

/-- Numerical integration error bound $E_{\mathrm{Int}} = \mathrm{e}^{Lt} \frac{K t^3}{12 n^2}$
for composite trapezoidal quadrature on $[0, t]$ with $n$ subintervals. -/
noncomputable def trapezoidalIntegrationError (L K : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  Real.exp (L * t) * (K * t ^ 3 / (12 * (n : ℝ) ^ 2))

theorem trapezoidalIntegrationError_def (L K : ℝ) (n : ℕ) (t : ℝ) :
    trapezoidalIntegrationError L K n t =
      Real.exp (L * t) * (K * t ^ 3 / (12 * (n : ℝ) ^ 2)) := by
  simp [trapezoidalIntegrationError]

@[simp]
theorem trapezoidalIntegrationError_zero_time (L K : ℝ) (n : ℕ) :
    trapezoidalIntegrationError L K n 0 = 0 := by
  simp [trapezoidalIntegrationError]

/-- Smooth residual upper bound $\delta(t) = \sqrt{\|\mathcal{R}(t)\|^2 + \mu^2}$. -/
noncomputable def smoothResidualBound {E : Type*} [Norm E] (R : ℝ → E) (μ t : ℝ) : ℝ :=
  Real.sqrt (‖R t‖ ^ 2 + μ ^ 2)

theorem smoothResidualBound_def {E : Type*} [Norm E] (R : ℝ → E) (μ t : ℝ) :
    smoothResidualBound R μ t = Real.sqrt (‖R t‖ ^ 2 + μ ^ 2) := by
  simp [smoothResidualBound]

/-- Empirical average of the residual norm over a finite set of collocation points. -/
noncomputable def meanCollocationResidual {E : Type*} [Norm E] {ι : Type*}
    (R : ℝ → E) (Y : Finset ι) (tOf : ι → ℝ) : ℝ :=
  (1 / (Y.card : ℝ)) * ∑ y ∈ Y, ‖R (tOf y)‖

theorem meanCollocationResidual_def {E : Type*} [Norm E] {ι : Type*}
    (R : ℝ → E) (Y : Finset ι) (tOf : ι → ℝ) :
    meanCollocationResidual R Y tOf = (1 / (Y.card : ℝ)) * ∑ y ∈ Y, ‖R (tOf y)‖ := by
  simp [meanCollocationResidual]

/-! ### PINN loss functionals and a priori error indicators -/

/-- Supervised data loss $\mathcal{L}_{\mathrm{data}}(\omega)$ over a finite training set
$Z_{\mathrm{data}}$. -/
noncomputable def pinnDataLoss {E : Type*} [NormedAddCommGroup E] {W ι : Type*}
    (phiHat : ℝ → E → W → E) (Z : Finset ι) (tOf : ι → ℝ)
    (x0Of xOf : ι → E) (ω : W) : ℝ :=
  (1 / (Z.card : ℝ)) * ∑ z ∈ Z, ‖phiHat (tOf z) (x0Of z) ω - xOf z‖ ^ 2

theorem pinnDataLoss_def {E : Type*} [NormedAddCommGroup E] {W ι : Type*}
    (phiHat : ℝ → E → W → E) (Z : Finset ι) (tOf : ι → ℝ)
    (x0Of xOf : ι → E) (ω : W) :
    pinnDataLoss phiHat Z tOf x0Of xOf ω =
      (1 / (Z.card : ℝ)) * ∑ z ∈ Z, ‖phiHat (tOf z) (x0Of z) ω - xOf z‖ ^ 2 := by
  simp [pinnDataLoss]

/-- Time-weighted physics-informed collocation loss $\mathcal{L}_{\mathrm{phys}}(\omega)$
over a finite collocation set $Y_{\mathrm{coll}}$ with weight function $\eta(t)$. -/
noncomputable def pinnPhysicsLoss {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W ι : Type*} (f : ℝ → E → E) (phiHat : ℝ → E → W → E)
    (η : ℝ → ℝ) (Y : Finset ι) (tOf : ι → ℝ) (x0Of : ι → E) (ω : W) : ℝ :=
  (1 / (Y.card : ℝ)) *
    ∑ y ∈ Y, η (tOf y) * ‖odeResidual f (fun t => phiHat t (x0Of y) ω) (tOf y)‖ ^ 2

theorem pinnPhysicsLoss_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W ι : Type*} (f : ℝ → E → E) (phiHat : ℝ → E → W → E)
    (η : ℝ → ℝ) (Y : Finset ι) (tOf : ι → ℝ) (x0Of : ι → E) (ω : W) :
    pinnPhysicsLoss f phiHat η Y tOf x0Of ω =
      (1 / (Y.card : ℝ)) *
        ∑ y ∈ Y, η (tOf y) * ‖odeResidual f (fun t => phiHat t (x0Of y) ω) (tOf y)‖ ^ 2 := by
  simp [pinnPhysicsLoss]

/-- Total PINN training loss
$\mathcal{L}(\omega) = \gamma_{\mathrm{data}} \mathcal{L}_{\mathrm{data}}(\omega) +
\gamma_{\mathrm{phys}} \mathcal{L}_{\mathrm{phys}}(\omega)$. -/
def pinnTotalLoss (γData γPhys lData lPhys : ℝ) : ℝ :=
  γData * lData + γPhys * lPhys

theorem pinnTotalLoss_def (γData γPhys lData lPhys : ℝ) :
    pinnTotalLoss γData γPhys lData lPhys = γData * lData + γPhys * lPhys := by
  simp [pinnTotalLoss]

/-- A priori expected machine learning error
$E_{\mathrm{ML}}^{\mathrm{exp}}(t, x_0) = \mathrm{e}^{Lt}\|x_0 - \hat{x}(0)\| +
(\mathrm{e}^{Lt} - 1)\frac{\overline{\|\mathcal{R}_{\hat{\varphi}}\|}}{L}$. -/
noncomputable def expectedMLError {E : Type*} [NormedAddCommGroup E]
    (L : ℝ) (x₀ xhat₀ : E) (meanRes t : ℝ) : ℝ :=
  Real.exp (L * t) * ‖x₀ - xhat₀‖ + (Real.exp (L * t) - 1) * (meanRes / L)

theorem expectedMLError_def {E : Type*} [NormedAddCommGroup E]
    (L : ℝ) (x₀ xhat₀ : E) (meanRes t : ℝ) :
    expectedMLError L x₀ xhat₀ meanRes t =
      Real.exp (L * t) * ‖x₀ - xhat₀‖ + (Real.exp (L * t) - 1) * (meanRes / L) := by
  simp [expectedMLError]

/-- A priori estimated number of quadrature subintervals
$N_{\mathrm{SI}}(t, x_0) = \left\lceil \sqrt{\frac{\mathrm{e}^{Lt} K t^3}{
12 E_{\mathrm{ML}}^{\mathrm{exp}}(t, x_0) \varepsilon}} \right\rceil$. -/
noncomputable def requiredSubintervals (L K expErr ε t : ℝ) : ℤ :=
  ⌈Real.sqrt (Real.exp (L * t) * K * t ^ 3 / (12 * expErr * ε))⌉

theorem requiredSubintervals_def (L K expErr ε t : ℝ) :
    requiredSubintervals L K expErr ε t =
      ⌈Real.sqrt (Real.exp (L * t) * K * t ^ 3 / (12 * expErr * ε))⌉ := by
  simp [requiredSubintervals]

/-- Initial-condition error contribution
$E_{\mathrm{init}}(t) = \mathrm{e}^{Lt}\|\hat{x}_0 - x_0\|$. -/
noncomputable def initialErrorContribution {E : Type*} [NormedAddCommGroup E]
    (L : ℝ) (x₀ xhat₀ : E) (t : ℝ) : ℝ :=
  Real.exp (L * t) * ‖xhat₀ - x₀‖

theorem initialErrorContribution_def {E : Type*} [NormedAddCommGroup E]
    (L : ℝ) (x₀ xhat₀ : E) (t : ℝ) :
    initialErrorContribution L x₀ xhat₀ t = Real.exp (L * t) * ‖xhat₀ - x₀‖ := by
  simp [initialErrorContribution]

/-- Physics-informed ODE residual error contribution
$E_{\mathrm{PI}}(t) = \int_0^t \mathrm{e}^{L(t-s)} \delta(s) \, \mathrm{d}s$. -/
noncomputable def physicsErrorContribution (L : ℝ) (δ : ℝ → ℝ) (t : ℝ) : ℝ :=
  errorIntegral L δ t

theorem physicsErrorContribution_def (L : ℝ) (δ : ℝ → ℝ) (t : ℝ) :
    physicsErrorContribution L δ t = errorIntegral L δ t := by
  simp [physicsErrorContribution]

end Papers.arxiv_2203_17055
