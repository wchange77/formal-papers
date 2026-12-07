module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Negin Musavi, Ziyao Guo, Geir E. Dullerud,
   Yingying Li, "Finite Sample Identification of Analytic Nonlinear Systems", arXiv:2608.29908
   (v1), https://arxiv.org/abs/2608.29908. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Statistics.TimeSeries.SetMembership
public import PaperLib.Statistics.TimeSeries.SetMembershipRates
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2608_29908.AnalyticBMSB
public import Papers.arxiv_2608_29908.ProblemFormulation
public import Papers.arxiv_2608_29908.SystemExamples

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.Independence.InfinitePi

/-!
# Convergence Rates of Set-Membership Estimation for Analytic Nonlinear Systems

This module formalizes the set-membership estimation (SME) uncertainty set, the tight
boundary-visiting disturbance assumption, the general linear-regression SME diameter tail bound,
the non-asymptotic SME diameter concentration and $\tilde{O}(1/T)$ convergence rates in open loop
and under stabilizing real-analytic feedback policies, the linear boundary-visiting constants $c_w$
for uniform and truncated-Gaussian disturbances, and concrete pendulum convergence instantiations
from Negin Musavi, Ziyao Guo, Geir E. Dullerud, and Yingying Li, *Finite Sample Identification of
Analytic Nonlinear Systems* (`arXiv:2608.29908v1`), verified under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2608.29908».lpnSMEUncertaintySet`: SME parameter uncertainty set
  $\mathcal{U}_\Theta^T$, ground-truth inclusion $\Theta_* \in \mathcal{U}_\Theta^T$,
  closed-loop equivalence, and point-estimator spectral/Frobenius error bounds via
  $\mathrm{diam}(\mathcal{U}_\Theta^T)$.
* `Papers.«arxiv-2608.29908».SatisfiesBoundaryVisiting`: coordinatewise tight boundary-visiting
  condition on $[-w_{\max}, w_{\max}]^{n_x}$ with equivalence to existential rate selection.
* `Papers.«arxiv-2608.29908».sme_general_linear_regression_tail_bound`: SME Frobenius diameter
  tail bound for general linear regression under $(1, s_x^2 I_{n_x}, p_x)$-BMSB excitation.
* `Papers.«arxiv-2608.29908».smeTailUpperBound`,
  `Papers.«arxiv-2608.29908».lpn_openLoop_sme_tail_bound_of_bmsb`,
  `Papers.«arxiv-2608.29908».lpn_openLoop_sme_tail_bound`: open-loop SME diameter tail bound for
  analytic LPN systems.
* `Papers.«arxiv-2608.29908».smeBlockLengthBound`,
  `Papers.«arxiv-2608.29908».smeExactRadius`,
  `Papers.«arxiv-2608.29908».lpn_openLoop_sme_rate_exact_of_lt`,
  `Papers.«arxiv-2608.29908».lpn_openLoop_sme_rate_exact`,
  `Papers.«arxiv-2608.29908».lpn_openLoop_sme_rate`,
  `Papers.«arxiv-2608.29908».lpn_openLoop_sme_pointEstimator_rate`: open-loop $\tilde{O}(1/T)$ SME
  convergence rates under linear boundary-visiting rates $q_w(\ell) = c_w \ell$.
* `Papers.«arxiv-2608.29908».lpn_closedLoop_sme_tail_bound`,
  `Papers.«arxiv-2608.29908».lpn_closedLoop_sme_rate_exact`,
  `Papers.«arxiv-2608.29908».lpn_closedLoop_sme_rate`,
  `Papers.«arxiv-2608.29908».lpn_closedLoop_sme_pointEstimator_rate`: closed-loop SME diameter
  tail bound and $\tilde{O}(1/T)$ convergence rates under stabilizing real-analytic policies.
* `Papers.«arxiv-2608.29908».satisfiesBoundaryVisiting_uniform_pi`,
  `Papers.«arxiv-2608.29908».satisfiesBoundaryVisiting_truncatedGaussian_pi`,
  `Papers.«arxiv-2608.29908».truncGaussianIntervalMeasure`,
  `Papers.«arxiv-2608.29908».pendulum_uniform_openLoop_sme_rate`,
  `Papers.«arxiv-2608.29908».pendulum_uniform_closedLoop_sme_rate`: explicit $c_w$ formulas for
  uniform and truncated-Gaussian disturbances, truncated-Gaussian marginal properties, and
  pendulum SME convergence rates.

## Source correspondence

* Section 5 (`SME.tex:4-78`): `\label{eq:SM-eq}`, Assumption 5 (`\label{ass:w-tight}`),
  Theorem 3 (`\label{th:sme-con-o-l}`), point-estimator bound (`SME.tex:45`),
  Corollary 2 (`\label{cor:sme-rate}`), and Corollary 3 (`\label{cor:sme-con-c-l}`).
* Appendix C (`appendix_2.tex:13-104`): Proposition 5 (`\label{prop: SME general}`), explicit
  constants in Theorem 3, uniform and truncated-Gaussian $c_w$ formulas (`appendix_2.tex:40-43`),
  and proofs of Theorem 3 and Corollaries 2 and 3.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal InnerProductSpace Matrix MatrixOrder Matrix.Norms.Frobenius

namespace Papers.arxiv_2608_29908

/-! ### 1. LPN Set-Membership Uncertainty Set and Point-Estimator Error Bounds -/

section UncertaintySet

variable {nx nu nφ : ℕ}

/-- The set-membership estimation (SME) uncertainty set
$\mathcal{U}_\Theta^T = \bigcap_{t=0}^{T-1} \{\hat{\Theta} : \|x_{t+1} -
\hat{\Theta}\phi(x_t, u_t)\|_\infty \le w_{\max}\}$ over horizon $T$. -/
def lpnSMEUncertaintySet
    (φ : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nφ))
    (x : ℕ → EuclideanSpace ℝ (Fin nx)) (u : ℕ → EuclideanSpace ℝ (Fin nu))
    (w_max : ℝ) (T : ℕ) : Set (Matrix (Fin nx) (Fin nφ) ℝ) :=
  ProbabilityTheory.smeUncertaintySet (fun t ↦ φ (x t, u t)) (fun t ↦ x (t + 1)) w_max T

/-- Definitional unfolding of `lpnSMEUncertaintySet`. -/
theorem lpnSMEUncertaintySet_def
    (φ : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nφ))
    (x : ℕ → EuclideanSpace ℝ (Fin nx)) (u : ℕ → EuclideanSpace ℝ (Fin nu))
    (w_max : ℝ) (T : ℕ) :
    lpnSMEUncertaintySet φ x u w_max T =
      ProbabilityTheory.smeUncertaintySet
        (fun t ↦ φ (x t, u t)) (fun t ↦ x (t + 1)) w_max T := by rfl

/-- Membership in `lpnSMEUncertaintySet` holds iff every one-step residual over $0 \le t < T$
has $\ell_\infty$ norm at most $w_{\max}$. -/
@[simp, grind =]
theorem mem_lpnSMEUncertaintySet_iff
    {φ : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nφ)}
    {x : ℕ → EuclideanSpace ℝ (Fin nx)} {u : ℕ → EuclideanSpace ℝ (Fin nu)}
    {w_max : ℝ} {T : ℕ} {Θ_hat : Matrix (Fin nx) (Fin nφ) ℝ} :
    Θ_hat ∈ lpnSMEUncertaintySet φ x u w_max T ↔
      ∀ t < T, ‖(x (t + 1) - Θ_hat.toEuclideanLin (φ (x t, u t))).ofLp‖ ≤ w_max :=
  ProbabilityTheory.mem_smeUncertaintySet_iff

/-- **Ground-truth inclusion**: whenever $x_{t+1} = \Theta_* \phi(x_t, u_t) + w_t$ and
$\|w_t\|_\infty \le w_{\max}$ for all $0 \le t < T$, we have $\Theta_* \in \mathcal{U}_\Theta^T$. -/
theorem Θ_star_mem_lpnSMEUncertaintySet
    {φ : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nφ)}
    {x w : ℕ → EuclideanSpace ℝ (Fin nx)} {u : ℕ → EuclideanSpace ℝ (Fin nu)}
    {Θ_star : Matrix (Fin nx) (Fin nφ) ℝ} {w_max : ℝ} {T : ℕ}
    (hobs : ∀ t < T, x (t + 1) = Θ_star.toEuclideanLin (φ (x t, u t)) + w t)
    (hw : ∀ t < T, ‖(w t).ofLp‖ ≤ w_max) :
    Θ_star ∈ lpnSMEUncertaintySet φ x u w_max T :=
  ProbabilityTheory.mem_smeUncertaintySet_of_noise_le hobs hw

/-- Ground-truth inclusion along any `LPNSystem` trajectory driven by inputs $u$ and bounded
process disturbances $w$. -/
theorem Θ_star_mem_lpnSMEUncertaintySet_of_trajectory (sys : LPNSystem nx nu nφ)
    {x w : ℕ → EuclideanSpace ℝ (Fin nx)} {u : ℕ → EuclideanSpace ℝ (Fin nu)}
    {w_max : ℝ} {T : ℕ}
    (hstep : ∀ t < T, x (t + 1) = sys.step (x t) (u t) (w t))
    (hw : ∀ t < T, ‖(w t).ofLp‖ ≤ w_max) :
    sys.Θ_star ∈ lpnSMEUncertaintySet sys.φ x u w_max T :=
  Θ_star_mem_lpnSMEUncertaintySet
    (fun t ht ↦ by simpa only [LPNSystem.step_apply] using hstep t ht) hw

/-- Closed-loop SME uncertainty sets coincide sample-by-sample with the open-loop SME uncertainty
sets of `sys.toClosedLoop π hπ`. -/
theorem lpnSMEUncertaintySet_closedLoop_eq_toClosedLoop (sys : LPNSystem nx nu nφ)
    (π : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu)) {η_max w_max : ℝ}
    (hπ : IsStabilizingAnalyticPolicy sys π η_max w_max)
    (w : ℕ → EuclideanSpace ℝ (Fin nx)) (η : ℕ → EuclideanSpace ℝ (Fin nu)) (T : ℕ) :
    lpnSMEUncertaintySet sys.φ (sys.closedLoopTrajectory π w η) (sys.closedLoopInput π w η)
        w_max T =
      lpnSMEUncertaintySet (sys.toClosedLoop π hπ).φ
        ((sys.toClosedLoop π hπ).openLoopTrajectory w η) η w_max T := by
  have hx : sys.closedLoopTrajectory π w η = (sys.toClosedLoop π hπ).openLoopTrajectory w η :=
    sys.closedLoopTrajectory_eq_openLoopTrajectory_toClosedLoop π hπ w η
  have hφ : (fun t ↦ sys.φ (sys.closedLoopTrajectory π w η t, sys.closedLoopInput π w η t)) =
      fun t ↦ (sys.toClosedLoop π hπ).φ
        ((sys.toClosedLoop π hπ).openLoopTrajectory w η t, η t) := by
    funext t
    have h1 := sys.φ_closedLoopStateAction_eq_toClosedLoop π hπ w η t
    simpa only [LPNSystem.closedLoopStateAction_apply, LPNSystem.openLoopStateAction_apply,
      LPNSystem.closedLoopInput_apply] using h1
  rw [lpnSMEUncertaintySet_def, lpnSMEUncertaintySet_def, hφ, hx]

/-- **Point-estimator error bound in $\mathbb{R}_{\ge 0}^\infty$**: for any $\hat{\Theta}$ in the
SME uncertainty set containing $\Theta_*$,
$\|\hat{\Theta} - \Theta_*\|_2 \le \|\hat{\Theta} - \Theta_*\|_F \le \mathrm{diam}(\mathcal{U})$. -/
theorem ofReal_spectralNorm_sub_le_smeDiameter_of_mem {U : Set (Matrix (Fin nx) (Fin nφ) ℝ)}
    {Θ_star Θ_hat : Matrix (Fin nx) (Fin nφ) ℝ} (hstar : Θ_star ∈ U) (hhat : Θ_hat ∈ U) :
    ENNReal.ofReal (Matrix.spectralNorm (Θ_hat - Θ_star)) ≤ ENNReal.ofReal ‖Θ_hat - Θ_star‖ ∧
      ENNReal.ofReal ‖Θ_hat - Θ_star‖ ≤ ProbabilityTheory.smeDiameter U :=
  ⟨ENNReal.ofReal_le_ofReal (Matrix.spectralNorm_le_frobenius_norm _),
    ProbabilityTheory.ofReal_norm_sub_le_smeDiameter hhat hstar⟩

/-- **Point-estimator error bound under a diameter threshold**: if $\Theta_*, \hat{\Theta} \in U$
and $\mathrm{diam}(U) \le \varrho$ ($\varrho \ge 0$), then
$\|\hat{\Theta} - \Theta_*\|_2 \le \|\hat{\Theta} - \Theta_*\|_F \le \varrho$. -/
theorem spectralNorm_sub_le_of_smeDiameter_le {U : Set (Matrix (Fin nx) (Fin nφ) ℝ)}
    {Θ_star Θ_hat : Matrix (Fin nx) (Fin nφ) ℝ} {ϱ : ℝ} (hϱ : 0 ≤ ϱ)
    (hstar : Θ_star ∈ U) (hhat : Θ_hat ∈ U)
    (hdiam : ProbabilityTheory.smeDiameter U ≤ ENNReal.ofReal ϱ) :
    Matrix.spectralNorm (Θ_hat - Θ_star) ≤ ‖Θ_hat - Θ_star‖ ∧ ‖Θ_hat - Θ_star‖ ≤ ϱ :=
  ProbabilityTheory.spectralNorm_sub_le_of_smeDiameter_le hϱ hstar hhat hdiam

/-- **Point-estimator error bound via finite diameter**: whenever $\Theta_*, \hat{\Theta} \in U$ and
$\mathrm{diam}(U) < \infty$, $\|\hat{\Theta} - \Theta_*\|_2 \le \|\hat{\Theta} - \Theta_*\|_F \le
(\mathrm{diam}(U)).\mathrm{toReal}$. -/
theorem spectralNorm_sub_le_smeDiameter_toReal_of_ne_top {U : Set (Matrix (Fin nx) (Fin nφ) ℝ)}
    {Θ_star Θ_hat : Matrix (Fin nx) (Fin nφ) ℝ} (hstar : Θ_star ∈ U) (hhat : Θ_hat ∈ U)
    (htop : ProbabilityTheory.smeDiameter U ≠ ⊤) :
    Matrix.spectralNorm (Θ_hat - Θ_star) ≤ ‖Θ_hat - Θ_star‖ ∧
      ‖Θ_hat - Θ_star‖ ≤ (ProbabilityTheory.smeDiameter U).toReal :=
  ⟨Matrix.spectralNorm_le_frobenius_norm _,
    (ENNReal.ofReal_le_iff_le_toReal htop).mp
      (ProbabilityTheory.ofReal_norm_sub_le_smeDiameter hhat hstar)⟩

end UncertaintySet

/-! ### 2. Assumption 5: Tight Boundary-Visiting Condition -/

section BoundaryVisiting

/-- **Assumption 5 (Boundary Visiting Condition)**: for every $\ell > 0$, $q_w(\ell) > 0$ and for
every time $t \ge 0$ and coordinate $1 \le j \le n_x$,
$\mathbb{P}(w_t^j + w_{\max} \le \ell) \ge q_w(\ell)$ and
$\mathbb{P}(w_{\max} - w_t^j \le \ell) \ge q_w(\ell)$. -/
def SatisfiesBoundaryVisiting {Ω : Type*} [MeasurableSpace Ω] {nx : ℕ}
    (μ : Measure Ω) (w : ℕ → Ω → EuclideanSpace ℝ (Fin nx)) (w_max : ℝ)
    (q_w : ℝ → ℝ) : Prop :=
  ProbabilityTheory.HasBoundaryVisiting w μ w_max q_w

/-- Definitional unfolding of `SatisfiesBoundaryVisiting`. -/
theorem satisfiesBoundaryVisiting_def {Ω : Type*} [MeasurableSpace Ω] {nx : ℕ}
    (μ : Measure Ω) (w : ℕ → Ω → EuclideanSpace ℝ (Fin nx)) (w_max : ℝ) (q_w : ℝ → ℝ) :
    SatisfiesBoundaryVisiting μ w w_max q_w =
      ProbabilityTheory.HasBoundaryVisiting w μ w_max q_w := by rfl

/-- Simplification characterization of `SatisfiesBoundaryVisiting`. -/
@[simp, grind =]
theorem satisfiesBoundaryVisiting_iff {Ω : Type*} [MeasurableSpace Ω] {nx : ℕ}
    {μ : Measure Ω} {w : ℕ → Ω → EuclideanSpace ℝ (Fin nx)} {w_max : ℝ} {q_w : ℝ → ℝ} :
    SatisfiesBoundaryVisiting μ w w_max q_w ↔
      ∀ ℓ : ℝ, 0 < ℓ → 0 < q_w ℓ ∧ ∀ (t : ℕ) (j : Fin nx),
        q_w ℓ ≤ μ.real {ω | (w t ω).ofLp j + w_max ≤ ℓ} ∧
          q_w ℓ ≤ μ.real {ω | w_max - (w t ω).ofLp j ≤ ℓ} :=
  ProbabilityTheory.hasBoundaryVisiting_iff

/-- Direct equivalence between `SatisfiesBoundaryVisiting` and
`ProbabilityTheory.HasBoundaryVisiting`. -/
theorem satisfiesBoundaryVisiting_iff_hasBoundaryVisiting {Ω : Type*} [MeasurableSpace Ω]
    {nx : ℕ} {μ : Measure Ω} {w : ℕ → Ω → EuclideanSpace ℝ (Fin nx)} {w_max : ℝ} {q_w : ℝ → ℝ} :
    SatisfiesBoundaryVisiting μ w w_max q_w ↔
      ProbabilityTheory.HasBoundaryVisiting w μ w_max q_w := by rfl

/-- Equivalence between rate-function `SatisfiesBoundaryVisiting` and the pointwise existential
statement "for every $\ell > 0$, there exists $q > 0$ such that ...". -/
theorem exists_satisfiesBoundaryVisiting_iff_forall_exists {Ω : Type*} [MeasurableSpace Ω]
    {nx : ℕ} {μ : Measure Ω} {w : ℕ → Ω → EuclideanSpace ℝ (Fin nx)} {w_max : ℝ} :
    (∃ q_w : ℝ → ℝ, SatisfiesBoundaryVisiting μ w w_max q_w) ↔
      ∀ ℓ : ℝ, 0 < ℓ → ∃ q : ℝ, 0 < q ∧ ∀ (t : ℕ) (j : Fin nx),
        q ≤ μ.real {ω | (w t ω).ofLp j + w_max ≤ ℓ} ∧
          q ≤ μ.real {ω | w_max - (w t ω).ofLp j ≤ ℓ} := by
  classical
  constructor
  · rintro ⟨q_w, hq⟩ ℓ hℓ; exact ⟨q_w ℓ, (satisfiesBoundaryVisiting_iff.mp hq) ℓ hℓ⟩
  · intro h
    refine ⟨fun ℓ ↦ if hℓ : 0 < ℓ then (h ℓ hℓ).choose else 1,
      satisfiesBoundaryVisiting_iff.mpr fun ℓ hℓ ↦ ?_⟩
    split_ifs
    exact (h ℓ hℓ).choose_spec

namespace SatisfiesBoundaryVisiting

variable {Ω : Type*} [MeasurableSpace Ω] {nx : ℕ}
  {μ : Measure Ω} {w : ℕ → Ω → EuclideanSpace ℝ (Fin nx)} {w_max : ℝ} {q_w : ℝ → ℝ}

/-- Strict positivity $q_w(\ell) > 0$ for $\ell > 0$. -/
theorem pos (h : SatisfiesBoundaryVisiting μ w w_max q_w) {ℓ : ℝ} (hℓ : 0 < ℓ) : 0 < q_w ℓ :=
  ProbabilityTheory.HasBoundaryVisiting.pos h hℓ

/-- On a probability space with $n_x > 0$, $q_w(\ell) \le 1$ for $\ell > 0$. -/
theorem q_le_one [IsProbabilityMeasure μ] (h : SatisfiesBoundaryVisiting μ w w_max q_w)
    (hnx : 0 < nx) {ℓ : ℝ} (hℓ : 0 < ℓ) : q_w ℓ ≤ 1 :=
  ProbabilityTheory.HasBoundaryVisiting.q_le_one h hnx hℓ

/-- On a probability space with $n_x > 0$, $0 \le 1 - q_w(\ell)$ for $\ell > 0$. -/
theorem one_sub_nonneg [IsProbabilityMeasure μ] (h : SatisfiesBoundaryVisiting μ w w_max q_w)
    (hnx : 0 < nx) {ℓ : ℝ} (hℓ : 0 < ℓ) : 0 ≤ 1 - q_w ℓ :=
  ProbabilityTheory.HasBoundaryVisiting.one_sub_nonneg h hnx hℓ

end SatisfiesBoundaryVisiting

end BoundaryVisiting

/-! ### 3. Proposition 5: General Linear-Regression SME Diameter Tail Bound -/

section GeneralLinearRegression

/-- **Proposition 5 (SME for General Linear Regression, Li et al., ICML 2024)**: for a linear
regression model $y_t = \Theta_* x_t + w_t$ ($y_t \in \mathbb{R}^{n_y}$, $x_t \in \mathbb{R}^{n_x}$
adapted to $\mathcal{F}_t$, $n_x, n_y > 0$) where $\{x_t\}$ satisfies the
$(1, s_x^2 I_{n_x}, p_x)$-BMSB condition ($s_x > 0$) and $\|x_t\|_2 \le x_{\max}$ almost surely,
and $w_t$ is $\mathcal{F}_{t+1}$-measurable, independent of $\mathcal{F}_t$, bounded by
$\|w_t\|_\infty \le w_{\max}$ almost surely, and satisfies `SatisfiesBoundaryVisiting`, for every
$m \ge 1$, $T > m$, and $\varrho > 0$,
\[
  \mathbb{P}\bigl(\mathrm{diam}(\mathcal{U}_\Theta^T) > \varrho\bigr)
  \le 544\,\frac{T}{m}\,n_x^{2.5}\log(a_2 n_x)\,a_2^{n_x}\exp(-a_3 m)
    + 544\,n_x^{2.5} n_y^{2.5}\log(a_4 n_x n_y)\,a_4^{n_x n_y}
      \Bigl(1 - q_w\Bigl(\frac{a_1 \varrho}{4\sqrt{n_y}}\Bigr)\Bigr)^{\lceil T / m\rceil}.
\] -/
theorem sme_general_linear_regression_tail_bound {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {nx ny : ℕ} (hnx : 0 < nx) (hny : 0 < ny)
    {ℱ : Filtration ℕ m₀} {x : ℕ → Ω → EuclideanSpace ℝ (Fin nx)}
    {w y : ℕ → Ω → EuclideanSpace ℝ (Fin ny)} {Θ_star : Matrix (Fin ny) (Fin nx) ℝ}
    {s_x p_x x_max w_max : ℝ} {q_w : ℝ → ℝ}
    (hbmsb : ProbabilityTheory.IsBlockMartingaleSmallBall
      x ℱ μ 1 ((s_x ^ 2) • (1 : Matrix (Fin nx) (Fin nx) ℝ)) p_x)
    (hs_x : 0 < s_x) (hw_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (w t))
    (hw_indep : ∀ t, ProbabilityTheory.Indep (MeasurableSpace.comap (w t) inferInstance) (ℱ t) μ)
    (hx_bound : ∀ t, ∀ᵐ ω ∂μ, ‖x t ω‖ ≤ x_max) (hw_bound : ∀ t, ∀ᵐ ω ∂μ, ‖(w t ω).ofLp‖ ≤ w_max)
    (hbv : SatisfiesBoundaryVisiting μ w w_max q_w)
    (hy_obs : ∀ t, y t = fun ω ↦ Θ_star.toEuclideanLin (x t ω) + w t ω)
    {m T : ℕ} (hm : 1 ≤ m) (hT : m < T) {ϱ : ℝ} (hϱ : 0 < ϱ) :
    let a₁ := s_x * p_x / 4
    let a₂ := 64 * x_max ^ 2 / (s_x ^ 2 * p_x ^ 2)
    let a₃ := p_x ^ 2 / 8
    let a₄ := max (4 * x_max * Real.sqrt (ny : ℝ) / a₁) 1
    μ.real {ω | ENNReal.ofReal ϱ <
      ProbabilityTheory.smeDiameter
        (ProbabilityTheory.smeUncertaintySet (fun t ↦ x t ω) (fun t ↦ y t ω) w_max T)} ≤
      544 * ((T : ℝ) / (m : ℝ)) * (nx : ℝ) ^ (2.5 : ℝ) * Real.log (a₂ * (nx : ℝ)) *
          a₂ ^ nx * Real.exp (-a₃ * (m : ℝ)) +
        544 * (nx : ℝ) ^ (2.5 : ℝ) * (ny : ℝ) ^ (2.5 : ℝ) *
          Real.log (a₄ * (nx : ℝ) * (ny : ℝ)) * a₄ ^ (nx * ny) *
          (1 - q_w (a₁ * ϱ / (4 * Real.sqrt (ny : ℝ)))) ^ Nat.ceil ((T : ℝ) / (m : ℝ)) :=
  ProbabilityTheory.measureReal_smeDiameter_gt_le hnx hny hbmsb hs_x hw_meas hw_indep
    hx_bound hw_bound hbv hy_obs hm hT hϱ

end GeneralLinearRegression

/-! ### 4. Theorem 3: Open-Loop SME Diameter Concentration Bound -/

section OpenLoopSMETailBound

private lemma sqrt_quad_smul_one {d : ℕ} {v : EuclideanSpace ℝ (Fin d)} {s : ℝ}
    (hv : ‖v‖ = 1) (hs : 0 ≤ s) :
    Real.sqrt ⟪v, ((s ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin v⟫_ℝ = s := by
  rw [show ⟪v, ((s ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin v⟫_ℝ = s ^ 2 by
    simp [Matrix.toEuclideanLin, real_inner_smul_right, hv], Real.sqrt_sq hs]

private lemma bmsb_scale_le_norm_bound {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d : ℕ} (hd : 0 < d) {ℱ : Filtration ℕ m₀}
    {z : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {s p z_max : ℝ}
    (hbmsb : ProbabilityTheory.IsBlockMartingaleSmallBall
      z ℱ μ 1 ((s ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) p)
    (hs : 0 < s) (hz_bound : ∀ᵐ ω ∂μ, ∀ t : ℕ, ‖z t ω‖ ≤ z_max) : s ≤ z_max := by
  let v₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have hv₀ : ‖v₀‖ = 1 := by simp [v₀]
  have hquad := sqrt_quad_smul_one hv₀ hs.le
  have hchern := hbmsb.measureReal_blockSum_le_quarter_le_exp 0 hv₀ 1
  set bad0 : Set Ω := {ω | ∑ j ∈ Finset.range 1, (1 / ((1 : ℕ) : ℝ)) *
      (∑ i ∈ Finset.Icc 1 1, Set.indicator
        {ω' | Real.sqrt ⟪v₀, ((s ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin v₀⟫_ℝ ≤
          |⟪v₀, z (0 + j * 1 + i) ω'⟫_ℝ|} (fun _ ↦ (1 : ℝ)) ω) ≤
      (1 / 4 : ℝ) * ((1 : ℕ) : ℝ) * p}
  have hexp_lt : Real.exp (-((3 - Real.log 4) / 4) * ((1 : ℕ) : ℝ) * p) < 1 := by
    rw [Real.exp_lt_one_iff]
    have hlog4 : Real.log 4 < 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat]
      linarith [Real.log_two_lt_d9]
    simp only [Nat.cast_one]; nlinarith [hbmsb.p_pos]
  have hnull_real : μ.real {ω | ¬ ‖z 1 ω‖ ≤ z_max} = 0 := by
    rw [measureReal_def, ae_iff.mp (hz_bound.mono fun _ hω ↦ hω 1), ENNReal.toReal_zero]
  by_contra! hlt
  have hcov : (Set.univ : Set Ω) ⊆ {ω | ¬ ‖z 1 ω‖ ≤ z_max} ∪ bad0 := fun ω _ ↦ by
    by_cases hzω : ‖z 1 ω‖ ≤ z_max
    · right
      have hnot : ω ∉ {ω' | Real.sqrt
          ⟪v₀, ((s ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin v₀⟫_ℝ ≤
            |⟪v₀, z 1 ω'⟫_ℝ|} := by
        simp only [Set.mem_ofPred_eq, hquad, not_le]
        exact (abs_real_inner_le_norm v₀ (z 1 ω)).trans_lt (by rw [hv₀, one_mul]; linarith)
      simp only [bad0, Set.mem_ofPred_eq, Finset.sum_range_one,
        show (Finset.Icc 1 1 : Finset ℕ) = {1} from rfl, Finset.sum_singleton,
        Nat.cast_one, div_one, one_mul, zero_add, Set.indicator_of_notMem hnot]
      linarith [hbmsb.p_pos]
    · exact Or.inl hzω
  have h1 : (1 : ℝ) ≤ μ.real ({ω | ¬ ‖z 1 ω‖ ≤ z_max} ∪ bad0) := by
    rw [← probReal_univ (μ := μ)]; exact measureReal_mono hcov (measure_ne_top μ _)
  linarith [h1.trans (measureReal_union_le _ _)]

/-- Two-term non-asymptotic SME diameter concentration upper bound of Theorem 3 and Appendix C
(`SME.tex:32-36`, `appendix_2.tex:29-32`). -/
def smeTailUpperBound (nx nφ : ℕ) (s_φ p_φ φ_max : ℝ) (q_w : ℝ → ℝ) (m T : ℕ) (ϱ : ℝ) : ℝ :=
  let a₁ := s_φ * p_φ / 4
  let a₂ := 64 * φ_max ^ 2 / (s_φ ^ 2 * p_φ ^ 2)
  let a₃ := p_φ ^ 2 / 8
  let a₄ := max (16 * φ_max * Real.sqrt (nx : ℝ) / (s_φ * p_φ)) 1
  544 * ((T : ℝ) / (m : ℝ)) * (nφ : ℝ) ^ (2.5 : ℝ) * Real.log (a₂ * (nφ : ℝ)) *
      a₂ ^ nφ * Real.exp (-a₃ * (m : ℝ)) +
    544 * (nx : ℝ) ^ (2.5 : ℝ) * (nφ : ℝ) ^ (2.5 : ℝ) *
      Real.log (a₄ * (nx : ℝ) * (nφ : ℝ)) * a₄ ^ (nx * nφ) *
      (1 - q_w (a₁ * ϱ / (4 * Real.sqrt (nx : ℝ)))) ^ Nat.ceil ((T : ℝ) / (m : ℝ))

/-- Definitional unfolding of `smeTailUpperBound`. -/
theorem smeTailUpperBound_def (nx nφ : ℕ) (s_φ p_φ φ_max : ℝ) (q_w : ℝ → ℝ) (m T : ℕ) (ϱ : ℝ) :
    smeTailUpperBound nx nφ s_φ p_φ φ_max q_w m T ϱ =
      let a₁ := s_φ * p_φ / 4
      let a₂ := 64 * φ_max ^ 2 / (s_φ ^ 2 * p_φ ^ 2)
      let a₃ := p_φ ^ 2 / 8
      let a₄ := max (16 * φ_max * Real.sqrt (nx : ℝ) / (s_φ * p_φ)) 1
      544 * ((T : ℝ) / (m : ℝ)) * (nφ : ℝ) ^ (2.5 : ℝ) * Real.log (a₂ * (nφ : ℝ)) *
          a₂ ^ nφ * Real.exp (-a₃ * (m : ℝ)) +
        544 * (nx : ℝ) ^ (2.5 : ℝ) * (nφ : ℝ) ^ (2.5 : ℝ) *
          Real.log (a₄ * (nx : ℝ) * (nφ : ℝ)) * a₄ ^ (nx * nφ) *
          (1 - q_w (a₁ * ϱ / (4 * Real.sqrt (nx : ℝ)))) ^ Nat.ceil ((T : ℝ) / (m : ℝ)) := by rfl

/-- **Theorem 3 (Explicit-Parameter Form)**: given $(1, s_\phi^2 I_{n_\phi}, p_\phi)$-BMSB
excitation and almost-sure feature norm bound $\phi_{\max}$ along the open-loop trajectory of an
LPN system ($n_x, n_\phi > 0$), for every $m \ge 1$, $T > m$, and $\varrho > 0$,
$\mathbb{P}(\mathrm{diam}(\mathcal{U}_\Theta^T) > \varrho)$ is bounded by `smeTailUpperBound`. -/
theorem lpn_openLoop_sme_tail_bound_of_bmsb {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {nx nu nφ : ℕ} (hnx : 0 < nx) (hnφ : 0 < nφ) (sys : LPNSystem nx nu nφ)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin nx)} {η : ℕ → Ω → EuclideanSpace ℝ (Fin nu)}
    {σ_w σ_η κ_w κ_η w_max η_max s_φ p_φ φ_max : ℝ} {q_w : ℝ → ℝ}
    (hφ : HasRealAnalyticFeatures sys.φ)
    (hnoise : SatisfiesNoiseAssumptions μ w η σ_w σ_η κ_w κ_η w_max η_max)
    (hbv : SatisfiesBoundaryVisiting μ w w_max q_w)
    (hs_φ : 0 < s_φ)
    (hbmsb :
      let x : ℕ → Ω → EuclideanSpace ℝ (Fin nx) :=
        fun t ω ↦ sys.openLoopTrajectory (fun s ↦ w s ω) (fun s ↦ η s ω) t
      ProbabilityTheory.IsBlockMartingaleSmallBall
        (fun t ω ↦ sys.φ (x t ω, η t ω)) (sysFiltration x w η) μ 1
        ((s_φ ^ 2) • (1 : Matrix (Fin nφ) (Fin nφ) ℝ)) p_φ)
    (hφ_bound : ∀ᵐ ω ∂μ, ∀ t : ℕ,
      ‖sys.φ (sys.openLoopTrajectory (fun s ↦ w s ω) (fun s ↦ η s ω) t, η t ω)‖ ≤ φ_max)
    {m T : ℕ} (hm : 1 ≤ m) (hT : m < T) {ϱ : ℝ} (hϱ : 0 < ϱ) :
    let x : ℕ → Ω → EuclideanSpace ℝ (Fin nx) :=
      fun t ω ↦ sys.openLoopTrajectory (fun s ↦ w s ω) (fun s ↦ η s ω) t
    μ.real {ω | ENNReal.ofReal ϱ <
      ProbabilityTheory.smeDiameter
        (lpnSMEUncertaintySet sys.φ (fun t ↦ x t ω) (fun t ↦ η t ω) w_max T)} ≤
      smeTailUpperBound nx nφ s_φ p_φ φ_max q_w m T ϱ := by
  have : IsProbabilityMeasure μ := hnoise.isProbabilityMeasure
  dsimp only at hbmsb ⊢
  let x : ℕ → Ω → EuclideanSpace ℝ (Fin nx) :=
    fun t ω ↦ sys.openLoopTrajectory (fun s ↦ w s ω) (fun s ↦ η s ω) t
  have hraw := sme_general_linear_regression_tail_bound hnφ hnx (ℱ := sysFiltration x w η)
    (x := fun t ω ↦ sys.φ (x t ω, η t ω)) (w := w) (y := fun t ω ↦ x (t + 1) ω)
    (Θ_star := sys.Θ_star) hbmsb hs_φ (stronglyMeasurable_w_succ x hnoise)
    (indep_w_sysFiltration sys hφ.measurable hnoise)
    (fun t ↦ hφ_bound.mono fun _ hω ↦ hω t) hnoise.ae_norm_w_le hbv
    (fun t ↦ by funext ω; simp [x]) hm hT hϱ
  dsimp only at hraw
  have ha₄ : max (4 * φ_max * Real.sqrt (nx : ℝ) / (s_φ * p_φ / 4)) 1 =
      max (16 * φ_max * Real.sqrt (nx : ℝ) / (s_φ * p_φ)) 1 := by
    rw [div_div_eq_mul_div]; ring_nf
  have hset : {ω | ENNReal.ofReal ϱ < ProbabilityTheory.smeDiameter
      (lpnSMEUncertaintySet sys.φ (fun t ↦ x t ω) (fun t ↦ η t ω) w_max T)} =
      {ω | ENNReal.ofReal ϱ < ProbabilityTheory.smeDiameter
        (ProbabilityTheory.smeUncertaintySet
          (fun t ↦ sys.φ (x t ω, η t ω)) (fun t ↦ x (t + 1) ω) w_max T)} := rfl
  rw [hset, smeTailUpperBound_def]
  refine hraw.trans_eq ?_
  rw [ha₄, mul_right_comm (544 : ℝ) ((nφ : ℝ) ^ (2.5 : ℝ)) ((nx : ℝ) ^ (2.5 : ℝ)),
    mul_right_comm (max (16 * φ_max * Real.sqrt (nx : ℝ) / (s_φ * p_φ)) 1) (nφ : ℝ) (nx : ℝ),
    Nat.mul_comm nφ nx]

/-- **Theorem 3 (Convergence Rate of SME in Open Loop)**: under Assumptions 1, 2, 3, and 5
(`HasRealAnalyticFeatures`, `SatisfiesNoiseAssumptions`, `SatisfiesOpenLoopLISS`, and
`SatisfiesBoundaryVisiting`) for an LPN system with $n_x, n_\phi > 0$, there exist
horizon-independent constants $s_\phi > 0$, $p_\phi \in (0, 1)$, and $\phi_{\max} > 0$ such that
for every $m \ge 1$, $T > m$, and $\varrho > 0$,
$\mathbb{P}(\mathrm{diam}(\mathcal{U}_\Theta^T) > \varrho)$ is bounded by `smeTailUpperBound`. -/
theorem lpn_openLoop_sme_tail_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {nx nu nφ : ℕ} (hnx : 0 < nx) (hnφ : 0 < nφ) (sys : LPNSystem nx nu nφ)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin nx)} {η : ℕ → Ω → EuclideanSpace ℝ (Fin nu)}
    {σ_w σ_η κ_w κ_η w_max η_max : ℝ} {q_w : ℝ → ℝ}
    (hφ : HasRealAnalyticFeatures sys.φ)
    (hnoise : SatisfiesNoiseAssumptions μ w η σ_w σ_η κ_w κ_η w_max η_max)
    (hliss : SatisfiesOpenLoopLISS sys η_max w_max)
    (hbv : SatisfiesBoundaryVisiting μ w w_max q_w) :
    let x : ℕ → Ω → EuclideanSpace ℝ (Fin nx) :=
      fun t ω ↦ sys.openLoopTrajectory (fun s ↦ w s ω) (fun s ↦ η s ω) t
    ∃ (s_φ p_φ φ_max : ℝ), 0 < s_φ ∧ 0 < p_φ ∧ p_φ < 1 ∧ 0 < φ_max ∧
      (∀ᵐ ω ∂μ, ∀ t : ℕ, ‖sys.φ (x t ω, η t ω)‖ ≤ φ_max) ∧
      ProbabilityTheory.IsBlockMartingaleSmallBall
        (fun t ω ↦ sys.φ (x t ω, η t ω)) (sysFiltration x w η) μ 1
        ((s_φ ^ 2) • (1 : Matrix (Fin nφ) (Fin nφ) ℝ)) p_φ ∧
      ∀ (m T : ℕ), 1 ≤ m → m < T → ∀ (ϱ : ℝ), 0 < ϱ →
        μ.real {ω | ENNReal.ofReal ϱ <
          ProbabilityTheory.smeDiameter
            (lpnSMEUncertaintySet sys.φ (fun t ↦ x t ω) (fun t ↦ η t ω) w_max T)} ≤
          smeTailUpperBound nx nφ s_φ p_φ φ_max q_w m T ϱ := by
  have : IsProbabilityMeasure μ := hnoise.isProbabilityMeasure
  dsimp only
  obtain ⟨s_φ, p_φ, hs_φ, hp0, hp1, hbmsb⟩ := lpn_openLoop_bmsb sys hφ hnoise hliss
  dsimp only at hbmsb
  obtain ⟨φ_max, _, hφ_bound⟩ := exists_ae_openLoop_feature_norm_bound sys hφ hnoise hliss
  have hs_le : s_φ ≤ φ_max := bmsb_scale_le_norm_bound hnφ hbmsb hs_φ hφ_bound
  exact ⟨s_φ, p_φ, φ_max, hs_φ, hp0, hp1, lt_of_lt_of_le hs_φ hs_le, hφ_bound, hbmsb,
    fun _ _ hm hT _ hϱ ↦ lpn_openLoop_sme_tail_bound_of_bmsb hnx hnφ sys hφ hnoise hbv hs_φ
      hbmsb hφ_bound hm hT hϱ⟩

end OpenLoopSMETailBound

/-! ### 5. Corollary 2: Open-Loop $\tilde{O}(1/T)$ SME Convergence Rates -/

section OpenLoopSMERate

private lemma measureReal_mono_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {A B : Set Ω} (h : ∀ᵐ ω ∂μ, ω ∈ A → ω ∈ B) :
    μ.real A ≤ μ.real B := by
  have hsub : A ⊆ B ∪ {ω | ¬ (ω ∈ A → ω ∈ B)} := fun ω hω ↦ by
    by_cases hB : ω ∈ B
    · exact Or.inl hB
    · exact Or.inr fun himp ↦ hB (himp hω)
  have hnull : μ.real {ω | ¬ (ω ∈ A → ω ∈ B)} = 0 := by
    rw [measureReal_def, ae_iff.mp h, ENNReal.toReal_zero]
  exact ((measureReal_mono hsub (measure_ne_top μ _)).trans (measureReal_union_le _ _)).trans_eq
    (by rw [hnull, add_zero])

/-- Logarithmic block-size lower bound $m_{\min}$ of Appendix C (`appendix_2.tex:58-61`) ensuring
that the first SME concentration term does not exceed $\delta$. -/
def smeBlockLengthBound (nφ : ℕ) (s_φ p_φ φ_max : ℝ) (T : ℕ) (δ : ℝ) : ℝ :=
  let a₂ := 64 * φ_max ^ 2 / (s_φ ^ 2 * p_φ ^ 2)
  let a₃ := p_φ ^ 2 / 8
  (1 / a₃) * (Real.log ((T : ℝ) / δ) + (nφ : ℝ) * Real.log a₂ + 2.5 * Real.log (nφ : ℝ) +
    Real.log (Real.log (a₂ * (nφ : ℝ))) + Real.log 544)

/-- Definitional unfolding of `smeBlockLengthBound`. -/
theorem smeBlockLengthBound_def (nφ : ℕ) (s_φ p_φ φ_max : ℝ) (T : ℕ) (δ : ℝ) :
    smeBlockLengthBound nφ s_φ p_φ φ_max T δ =
      (1 / (p_φ ^ 2 / 8)) *
        (Real.log ((T : ℝ) / δ) +
          (nφ : ℝ) * Real.log (64 * φ_max ^ 2 / (s_φ ^ 2 * p_φ ^ 2)) +
          2.5 * Real.log (nφ : ℝ) +
          Real.log (Real.log ((64 * φ_max ^ 2 / (s_φ ^ 2 * p_φ ^ 2)) * (nφ : ℝ))) +
          Real.log 544) := by rfl

/-- Explicit $\tilde{O}(m/T)$ SME diameter upper bound $\varrho$ of Appendix C
(`appendix_2.tex:67-69`) ensuring that the second SME concentration term does not exceed
$\delta$. -/
def smeExactRadius (nx nφ : ℕ) (s_φ p_φ φ_max c_w : ℝ) (m T : ℕ) (δ : ℝ) : ℝ :=
  let a₁ := s_φ * p_φ / 4
  let a₄ := max (16 * φ_max * Real.sqrt (nx : ℝ) / (s_φ * p_φ)) 1
  (4 * Real.sqrt (nx : ℝ) * (m : ℝ)) / (c_w * a₁ * (T : ℝ)) *
    (Real.log (1 / δ) + ((nx * nφ : ℕ) : ℝ) * Real.log a₄ +
      2.5 * Real.log ((nx * nφ : ℕ) : ℝ) +
      Real.log (Real.log (a₄ * (nx : ℝ) * (nφ : ℝ))) + Real.log 544)

/-- Definitional unfolding of `smeExactRadius`. -/
theorem smeExactRadius_def (nx nφ : ℕ) (s_φ p_φ φ_max c_w : ℝ) (m T : ℕ) (δ : ℝ) :
    smeExactRadius nx nφ s_φ p_φ φ_max c_w m T δ =
      let a₁ := s_φ * p_φ / 4
      let a₄ := max (16 * φ_max * Real.sqrt (nx : ℝ) / (s_φ * p_φ)) 1
      (4 * Real.sqrt (nx : ℝ) * (m : ℝ)) / (c_w * a₁ * (T : ℝ)) *
        (Real.log (1 / δ) + ((nx * nφ : ℕ) : ℝ) * Real.log a₄ +
          2.5 * Real.log ((nx * nφ : ℕ) : ℝ) +
          Real.log (Real.log (a₄ * (nx : ℝ) * (nφ : ℝ))) + Real.log 544) := by rfl

private lemma smeExactRadius_eq_horizon (nx nφ : ℕ) (s_φ p_φ φ_max c_w : ℝ) (m T : ℕ) (δ : ℝ) :
    smeExactRadius nx nφ s_φ p_φ φ_max c_w m T δ =
      let a₁ := s_φ * p_φ / 4
      let a₄ := max (4 * φ_max * Real.sqrt (nx : ℝ) / a₁) 1
      (4 * Real.sqrt (nx : ℝ) * (m : ℝ)) / (c_w * a₁ * (T : ℝ)) *
        (Real.log (1 / δ) + ((nφ * nx : ℕ) : ℝ) * Real.log a₄ +
          2.5 * Real.log ((nφ * nx : ℕ) : ℝ) +
          Real.log (Real.log (a₄ * (nφ : ℝ) * (nx : ℝ))) + Real.log 544) := by
  dsimp only [smeExactRadius]
  have ha₄ : max (16 * φ_max * Real.sqrt (nx : ℝ) / (s_φ * p_φ)) 1 =
      max (4 * φ_max * Real.sqrt (nx : ℝ) / (s_φ * p_φ / 4)) 1 := by
    rw [div_div_eq_mul_div]; ring_nf
  rw [ha₄, Nat.mul_comm nx nφ,
    mul_right_comm (max (4 * φ_max * Real.sqrt (nx : ℝ) / (s_φ * p_φ / 4)) 1) (nx : ℝ) (nφ : ℝ)]

/-- **Corollary 2 (Exact Small-Radius Regime)**: when $q_w(\ell) = c_w \ell$ on $(0, \ell_{\max})$,
for any $\delta > 0$, any block size $m \ge 1$ satisfying `smeBlockLengthBound`, and any horizon
$T > m$ with $(s_\phi p_\phi / 4)\,\varrho / (4\sqrt{n_x}) < \ell_{\max}$,
$\mathrm{diam}(\mathcal{U}_\Theta^T) \le \varrho$ holds with probability at least $1 - 2\delta$. -/
theorem lpn_openLoop_sme_rate_exact_of_lt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {nx nu nφ : ℕ} (hnx : 0 < nx) (hnφ : 0 < nφ) (sys : LPNSystem nx nu nφ)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin nx)} {η : ℕ → Ω → EuclideanSpace ℝ (Fin nu)}
    {σ_w σ_η κ_w κ_η w_max η_max s_φ p_φ φ_max c_w ℓ_max δ : ℝ} {q_w : ℝ → ℝ}
    (hφ : HasRealAnalyticFeatures sys.φ)
    (hnoise : SatisfiesNoiseAssumptions μ w η σ_w σ_η κ_w κ_η w_max η_max)
    (hbv : SatisfiesBoundaryVisiting μ w w_max q_w)
    (hs_φ : 0 < s_φ)
    (hbmsb :
      let x : ℕ → Ω → EuclideanSpace ℝ (Fin nx) :=
        fun t ω ↦ sys.openLoopTrajectory (fun s ↦ w s ω) (fun s ↦ η s ω) t
      ProbabilityTheory.IsBlockMartingaleSmallBall
        (fun t ω ↦ sys.φ (x t ω, η t ω)) (sysFiltration x w η) μ 1
        ((s_φ ^ 2) • (1 : Matrix (Fin nφ) (Fin nφ) ℝ)) p_φ)
    (hφ_bound : ∀ᵐ ω ∂μ, ∀ t : ℕ,
      ‖sys.φ (sys.openLoopTrajectory (fun s ↦ w s ω) (fun s ↦ η s ω) t, η t ω)‖ ≤ φ_max)
    (hc_w : 0 < c_w) (hq_lin : ∀ ℓ ∈ Set.Ioo 0 ℓ_max, q_w ℓ = c_w * ℓ)
    (hδ : 0 < δ) {m T : ℕ} (hm : 1 ≤ m) (hT : m < T)
    (hm_lb : smeBlockLengthBound nφ s_φ p_φ φ_max T δ ≤ (m : ℝ))
    (hℓ₀_lt : (s_φ * p_φ / 4) *
      smeExactRadius nx nφ s_φ p_φ φ_max c_w m T δ / (4 * Real.sqrt (nx : ℝ)) < ℓ_max) :
    let x : ℕ → Ω → EuclideanSpace ℝ (Fin nx) :=
      fun t ω ↦ sys.openLoopTrajectory (fun s ↦ w s ω) (fun s ↦ η s ω) t
    1 - 2 * δ ≤ μ.real {ω |
      ProbabilityTheory.smeDiameter
        (lpnSMEUncertaintySet sys.φ (fun t ↦ x t ω) (fun t ↦ η t ω) w_max T) ≤
        ENNReal.ofReal (smeExactRadius nx nφ s_φ p_φ φ_max c_w m T δ)} := by
  have : IsProbabilityMeasure μ := hnoise.isProbabilityMeasure
  dsimp only at hbmsb ⊢
  rw [smeBlockLengthBound_def] at hm_lb
  rw [smeExactRadius_eq_horizon] at hℓ₀_lt ⊢
  let x : ℕ → Ω → EuclideanSpace ℝ (Fin nx) :=
    fun t ω ↦ sys.openLoopTrajectory (fun s ↦ w s ω) (fun s ↦ η s ω) t
  exact ProbabilityTheory.measureReal_smeDiameter_le_of_linear_boundary hnφ hnx
    (ℱ := sysFiltration x w η) (x := fun t ω ↦ sys.φ (x t ω, η t ω)) (w := w)
    (y := fun t ω ↦ x (t + 1) ω) (Θ_star := sys.Θ_star) hbmsb hs_φ
    (stronglyMeasurable_w_succ x hnoise) (indep_w_sysFiltration sys hφ.measurable hnoise)
    (fun t ↦ hφ_bound.mono fun _ hω ↦ hω t) hnoise.ae_norm_w_le hbv
    (fun t ↦ by funext ω; simp [x]) hc_w hq_lin hδ hm hT hm_lb hℓ₀_lt

/-- **Corollary 2 (Explicit-Parameter Unconditional-Horizon Form)**: when $q_w(\ell) = c_w \ell$
on $(0, \ell_{\max})$ ($c_w, \ell_{\max} > 0$), for any $\delta > 0$, any $m \ge 1$ satisfying
`smeBlockLengthBound`, and all $T > m$, $\mathrm{diam}(\mathcal{U}_\Theta^T) \le
\max(1, w_{\max} / (2 \ell_{\max}))\,\varrho$ holds with probability at least $1 - 2\delta$. -/
theorem lpn_openLoop_sme_rate_exact_of_bmsb {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {nx nu nφ : ℕ} (hnx : 0 < nx) (hnφ : 0 < nφ) (sys : LPNSystem nx nu nφ)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin nx)} {η : ℕ → Ω → EuclideanSpace ℝ (Fin nu)}
    {σ_w σ_η κ_w κ_η w_max η_max s_φ p_φ φ_max c_w ℓ_max δ : ℝ} {q_w : ℝ → ℝ}
    (hφ : HasRealAnalyticFeatures sys.φ)
    (hnoise : SatisfiesNoiseAssumptions μ w η σ_w σ_η κ_w κ_η w_max η_max)
    (hbv : SatisfiesBoundaryVisiting μ w w_max q_w)
    (hs_φ : 0 < s_φ)
    (hbmsb :
      let x : ℕ → Ω → EuclideanSpace ℝ (Fin nx) :=
        fun t ω ↦ sys.openLoopTrajectory (fun s ↦ w s ω) (fun s ↦ η s ω) t
      ProbabilityTheory.IsBlockMartingaleSmallBall
        (fun t ω ↦ sys.φ (x t ω, η t ω)) (sysFiltration x w η) μ 1
        ((s_φ ^ 2) • (1 : Matrix (Fin nφ) (Fin nφ) ℝ)) p_φ)
    (hφ_bound : ∀ᵐ ω ∂μ, ∀ t : ℕ,
      ‖sys.φ (sys.openLoopTrajectory (fun s ↦ w s ω) (fun s ↦ η s ω) t, η t ω)‖ ≤ φ_max)
    (hc_w : 0 < c_w) (hℓ_max : 0 < ℓ_max) (hq_lin : ∀ ℓ ∈ Set.Ioo 0 ℓ_max, q_w ℓ = c_w * ℓ)
    (hδ : 0 < δ) {m T : ℕ} (hm : 1 ≤ m) (hT : m < T)
    (hm_lb : smeBlockLengthBound nφ s_φ p_φ φ_max T δ ≤ (m : ℝ)) :
    let x : ℕ → Ω → EuclideanSpace ℝ (Fin nx) :=
      fun t ω ↦ sys.openLoopTrajectory (fun s ↦ w s ω) (fun s ↦ η s ω) t
    1 - 2 * δ ≤ μ.real {ω |
      ProbabilityTheory.smeDiameter
        (lpnSMEUncertaintySet sys.φ (fun t ↦ x t ω) (fun t ↦ η t ω) w_max T) ≤
        ENNReal.ofReal
          (max 1 (w_max / (2 * ℓ_max)) * smeExactRadius nx nφ s_φ p_φ φ_max c_w m T δ)} := by
  have : IsProbabilityMeasure μ := hnoise.isProbabilityMeasure
  dsimp only at hbmsb ⊢
  rw [smeBlockLengthBound_def] at hm_lb
  rw [smeExactRadius_eq_horizon]
  let x : ℕ → Ω → EuclideanSpace ℝ (Fin nx) :=
    fun t ω ↦ sys.openLoopTrajectory (fun s ↦ w s ω) (fun s ↦ η s ω) t
  exact ProbabilityTheory.measureReal_smeDiameter_le_max_of_linear_boundary hnφ hnx
    (ℱ := sysFiltration x w η) (x := fun t ω ↦ sys.φ (x t ω, η t ω)) (w := w)
    (y := fun t ω ↦ x (t + 1) ω) (Θ_star := sys.Θ_star) hbmsb hs_φ
    (stronglyMeasurable_w_succ x hnoise) (indep_w_sysFiltration sys hφ.measurable hnoise)
    (fun t ↦ hφ_bound.mono fun _ hω ↦ hω t) hnoise.ae_norm_w_le hbv
    (fun t ↦ by funext ω; simp [x]) hc_w hℓ_max hq_lin hδ hm hT hm_lb

/-- **Corollary 2 (Exact-Coefficient Finite-Sample Rate)**: under Assumptions 1, 2, 3, and 5
with $q_w(\ell) = c_w \ell$ on $(0, \ell_{\max})$ ($c_w, \ell_{\max} > 0$), there exist
horizon-independent $s_\phi, p_\phi, \phi_{\max} > 0$ such that for every $\delta > 0$, every
$m \ge 1$ satisfying `smeBlockLengthBound`, and every $T > m$,
$\mathrm{diam}(\mathcal{U}_\Theta^T) \le \max(1, w_{\max} / (2 \ell_{\max}))\,\varrho$ holds with
probability at least $1 - 2\delta$. -/
theorem lpn_openLoop_sme_rate_exact {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {nx nu nφ : ℕ} (hnx : 0 < nx) (hnφ : 0 < nφ) (sys : LPNSystem nx nu nφ)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin nx)} {η : ℕ → Ω → EuclideanSpace ℝ (Fin nu)}
    {σ_w σ_η κ_w κ_η w_max η_max c_w ℓ_max : ℝ} {q_w : ℝ → ℝ}
    (hφ : HasRealAnalyticFeatures sys.φ)
    (hnoise : SatisfiesNoiseAssumptions μ w η σ_w σ_η κ_w κ_η w_max η_max)
    (hliss : SatisfiesOpenLoopLISS sys η_max w_max)
    (hbv : SatisfiesBoundaryVisiting μ w w_max q_w)
    (hc_w : 0 < c_w) (hℓ_max : 0 < ℓ_max) (hq_lin : ∀ ℓ ∈ Set.Ioo 0 ℓ_max, q_w ℓ = c_w * ℓ) :
    let x : ℕ → Ω → EuclideanSpace ℝ (Fin nx) :=
      fun t ω ↦ sys.openLoopTrajectory (fun s ↦ w s ω) (fun s ↦ η s ω) t
    ∃ (s_φ p_φ φ_max : ℝ), 0 < s_φ ∧ 0 < p_φ ∧ p_φ < 1 ∧ 0 < φ_max ∧
      ∀ (δ : ℝ), 0 < δ → ∀ (m T : ℕ), 1 ≤ m → m < T →
        smeBlockLengthBound nφ s_φ p_φ φ_max T δ ≤ (m : ℝ) →
        1 - 2 * δ ≤ μ.real {ω |
          ProbabilityTheory.smeDiameter
            (lpnSMEUncertaintySet sys.φ (fun t ↦ x t ω) (fun t ↦ η t ω) w_max T) ≤
            ENNReal.ofReal
              (max 1 (w_max / (2 * ℓ_max)) * smeExactRadius nx nφ s_φ p_φ φ_max c_w m T δ)} := by
  have : IsProbabilityMeasure μ := hnoise.isProbabilityMeasure
  dsimp only
  obtain ⟨s_φ, p_φ, hs_φ, hp0, hp1, hbmsb⟩ := lpn_openLoop_bmsb sys hφ hnoise hliss
  dsimp only at hbmsb
  obtain ⟨φ_max, _, hφ_bound⟩ := exists_ae_openLoop_feature_norm_bound sys hφ hnoise hliss
  have hs_le : s_φ ≤ φ_max := bmsb_scale_le_norm_bound hnφ hbmsb hs_φ hφ_bound
  exact ⟨s_φ, p_φ, φ_max, hs_φ, hp0, hp1, lt_of_lt_of_le hs_φ hs_le,
    fun _ hδ _ _ hm hT hm_lb ↦ lpn_openLoop_sme_rate_exact_of_bmsb hnx hnφ sys hφ hnoise hbv hs_φ
      hbmsb hφ_bound hc_w hℓ_max hq_lin hδ hm hT hm_lb⟩

/-- **Corollary 2 (Horizon-Uniform $\tilde{O}(1/T)$ SME Convergence Rate)**: under Assumptions 1, 2,
3, and 5 with $q_w(\ell) = c_w \ell$ on $(0, \ell_{\max})$ ($c_w, \ell_{\max} > 0$), for any
$\delta > 0$, there exist horizon-independent constants $C_m, C_\varrho > 0$ such that for all
$T \ge 2$ with $\lceil C_m \log T \rceil < T$, $\mathrm{diam}(\mathcal{U}_\Theta^T) \le
C_\varrho (\log T) / T$ holds with probability at least $1 - 2\delta$. -/
theorem lpn_openLoop_sme_rate {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {nx nu nφ : ℕ} (hnx : 0 < nx) (hnφ : 0 < nφ) (sys : LPNSystem nx nu nφ)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin nx)} {η : ℕ → Ω → EuclideanSpace ℝ (Fin nu)}
    {σ_w σ_η κ_w κ_η w_max η_max c_w ℓ_max δ : ℝ} {q_w : ℝ → ℝ}
    (hφ : HasRealAnalyticFeatures sys.φ)
    (hnoise : SatisfiesNoiseAssumptions μ w η σ_w σ_η κ_w κ_η w_max η_max)
    (hliss : SatisfiesOpenLoopLISS sys η_max w_max)
    (hbv : SatisfiesBoundaryVisiting μ w w_max q_w)
    (hc_w : 0 < c_w) (hℓ_max : 0 < ℓ_max) (hq_lin : ∀ ℓ ∈ Set.Ioo 0 ℓ_max, q_w ℓ = c_w * ℓ)
    (hδ : 0 < δ) :
    let x : ℕ → Ω → EuclideanSpace ℝ (Fin nx) :=
      fun t ω ↦ sys.openLoopTrajectory (fun s ↦ w s ω) (fun s ↦ η s ω) t
    ∃ (C_m C_ϱ : ℝ), 0 < C_m ∧ 0 < C_ϱ ∧
      ∀ T : ℕ, 2 ≤ T → Nat.ceil (C_m * Real.log (T : ℝ)) < T →
        1 - 2 * δ ≤ μ.real {ω |
          ProbabilityTheory.smeDiameter
            (lpnSMEUncertaintySet sys.φ (fun t ↦ x t ω) (fun t ↦ η t ω) w_max T) ≤
            ENNReal.ofReal (C_ϱ * Real.log (T : ℝ) / (T : ℝ))} := by
  have : IsProbabilityMeasure μ := hnoise.isProbabilityMeasure
  dsimp only
  by_cases hδ_half : (1 / 2 : ℝ) ≤ δ
  · exact ⟨1, 1, zero_lt_one, zero_lt_one, fun _ _ _ ↦ le_trans (by linarith) measureReal_nonneg⟩
  push Not at hδ_half
  obtain ⟨s_φ, p_φ, hs_φ, _, _, hbmsb⟩ := lpn_openLoop_bmsb sys hφ hnoise hliss
  dsimp only at hbmsb
  obtain ⟨φ_max, _, hφ_bound⟩ := exists_ae_openLoop_feature_norm_bound sys hφ hnoise hliss
  let x : ℕ → Ω → EuclideanSpace ℝ (Fin nx) :=
    fun t ω ↦ sys.openLoopTrajectory (fun s ↦ w s ω) (fun s ↦ η s ω) t
  exact ProbabilityTheory.exists_smeDiameter_rate_of_linear_boundary hnφ hnx
    (ℱ := sysFiltration x w η) (x := fun t ω ↦ sys.φ (x t ω, η t ω)) (w := w)
    (y := fun t ω ↦ x (t + 1) ω) (Θ_star := sys.Θ_star) hbmsb hs_φ
    (stronglyMeasurable_w_succ x hnoise) (indep_w_sysFiltration sys hφ.measurable hnoise)
    (fun t ↦ hφ_bound.mono fun _ hω ↦ hω t) hnoise.ae_norm_w_le hbv
    (fun t ↦ by funext ω; simp [x]) hc_w hℓ_max hq_lin hδ hδ_half

/-- **Open-Loop Point-Estimator $\tilde{O}(1/T)$ Convergence Rate**: any SME point estimator
$\hat{\Theta}_T \in \mathcal{U}_\Theta^T$ satisfies
$\|\hat{\Theta}_T - \Theta_*\|_2 \le \|\hat{\Theta}_T - \Theta_*\|_F \le C_\varrho (\log T) / T$
with probability at least $1 - 2\delta$ for all sufficiently large $T$. -/
theorem lpn_openLoop_sme_pointEstimator_rate {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {nx nu nφ : ℕ} (hnx : 0 < nx) (hnφ : 0 < nφ) (sys : LPNSystem nx nu nφ)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin nx)} {η : ℕ → Ω → EuclideanSpace ℝ (Fin nu)}
    {σ_w σ_η κ_w κ_η w_max η_max c_w ℓ_max δ : ℝ} {q_w : ℝ → ℝ}
    (hφ : HasRealAnalyticFeatures sys.φ)
    (hnoise : SatisfiesNoiseAssumptions μ w η σ_w σ_η κ_w κ_η w_max η_max)
    (hliss : SatisfiesOpenLoopLISS sys η_max w_max)
    (hbv : SatisfiesBoundaryVisiting μ w w_max q_w)
    (hc_w : 0 < c_w) (hℓ_max : 0 < ℓ_max) (hq_lin : ∀ ℓ ∈ Set.Ioo 0 ℓ_max, q_w ℓ = c_w * ℓ)
    (hδ : 0 < δ) :
    let x : ℕ → Ω → EuclideanSpace ℝ (Fin nx) :=
      fun t ω ↦ sys.openLoopTrajectory (fun s ↦ w s ω) (fun s ↦ η s ω) t
    ∃ (C_m C_ϱ : ℝ), 0 < C_m ∧ 0 < C_ϱ ∧
      ∀ (T : ℕ) (Θ_hat : Ω → Matrix (Fin nx) (Fin nφ) ℝ),
        2 ≤ T → Nat.ceil (C_m * Real.log (T : ℝ)) < T →
        (∀ᵐ ω ∂μ, Θ_hat ω ∈
          lpnSMEUncertaintySet sys.φ (fun t ↦ x t ω) (fun t ↦ η t ω) w_max T) →
        1 - 2 * δ ≤ μ.real {ω |
          Matrix.spectralNorm (Θ_hat ω - sys.Θ_star) ≤ ‖Θ_hat ω - sys.Θ_star‖ ∧
            ‖Θ_hat ω - sys.Θ_star‖ ≤ C_ϱ * Real.log (T : ℝ) / (T : ℝ)} := by
  have : IsProbabilityMeasure μ := hnoise.isProbabilityMeasure
  dsimp only
  obtain ⟨C_m, C_ϱ, hCm, hCϱ, hrate⟩ :=
    lpn_openLoop_sme_rate hnx hnφ sys hφ hnoise hliss hbv hc_w hℓ_max hq_lin hδ
  refine ⟨C_m, C_ϱ, hCm, hCϱ, fun T Θ_hat hT2 hT_gt hhat ↦ ?_⟩
  have hlog_nn : 0 ≤ Real.log (T : ℝ) := Real.log_nonneg (by exact_mod_cast le_trans one_le_two hT2)
  have hr_nn : 0 ≤ C_ϱ * Real.log (T : ℝ) / (T : ℝ) := by positivity
  refine (hrate T hT2 hT_gt).trans (measureReal_mono_ae ?_)
  filter_upwards [hnoise.ae_forall_norm_le, hhat] with ω hw_ω hhat_ω hdiam
  have hstar_ω : sys.Θ_star ∈ lpnSMEUncertaintySet sys.φ
      (fun t ↦ sys.openLoopTrajectory (fun s ↦ w s ω) (fun s ↦ η s ω) t)
      (fun t ↦ η t ω) w_max T :=
    Θ_star_mem_lpnSMEUncertaintySet_of_trajectory sys (fun _ _ ↦ by simp) (fun t _ ↦ (hw_ω t).1)
  exact spectralNorm_sub_le_of_smeDiameter_le hr_nn hstar_ω hhat_ω hdiam

end OpenLoopSMERate

/-! ### 6. Corollary 3: Closed-Loop SME Diameter Bound and $\tilde{O}(1/T)$ Convergence Rate -/

section ClosedLoopSMERate

private lemma lpnSMEUncertaintySet_closedLoop_forall {Ω : Type*} {nx nu nφ : ℕ}
    (sys : LPNSystem nx nu nφ) (π : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu))
    {η_max w_max : ℝ} (hπ : IsStabilizingAnalyticPolicy sys π η_max w_max)
    (w : ℕ → Ω → EuclideanSpace ℝ (Fin nx)) (η : ℕ → Ω → EuclideanSpace ℝ (Fin nu)) (T : ℕ) :
    ∀ ω, lpnSMEUncertaintySet sys.φ
        (fun t ↦ sys.closedLoopTrajectory π (fun s ↦ w s ω) (fun s ↦ η s ω) t)
        (fun t ↦ sys.closedLoopInput π (fun s ↦ w s ω) (fun s ↦ η s ω) t) w_max T =
      lpnSMEUncertaintySet (sys.toClosedLoop π hπ).φ
        (fun t ↦ (sys.toClosedLoop π hπ).openLoopTrajectory (fun s ↦ w s ω) (fun s ↦ η s ω) t)
        (fun t ↦ η t ω) w_max T := fun ω ↦
  lpnSMEUncertaintySet_closedLoop_eq_toClosedLoop sys π hπ
    (fun s ↦ w s ω) (fun s ↦ η s ω) T

/-- **Corollary 3 (Closed-Loop SME Diameter Concentration Bound)**: under Assumptions 1, 2, 4,
and 5 (`HasRealAnalyticFeatures`, `SatisfiesNoiseAssumptions`, `IsStabilizingAnalyticPolicy`,
and `SatisfiesBoundaryVisiting`) for an LPN system with $n_x, n_\phi > 0$, there exist
horizon-independent closed-loop parameters $\tilde{s}_\phi > 0$, $\tilde{p}_\phi \in (0, 1)$, and
$\tilde{\phi}_{\max} > 0$ such that the closed-loop SME uncertainty set diameter is bounded by
`smeTailUpperBound`. -/
theorem lpn_closedLoop_sme_tail_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {nx nu nφ : ℕ} (hnx : 0 < nx) (hnφ : 0 < nφ) (sys : LPNSystem nx nu nφ)
    (π : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu))
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin nx)} {η : ℕ → Ω → EuclideanSpace ℝ (Fin nu)}
    {σ_w σ_η κ_w κ_η w_max η_max : ℝ} {q_w : ℝ → ℝ}
    (hφ : HasRealAnalyticFeatures sys.φ)
    (hnoise : SatisfiesNoiseAssumptions μ w η σ_w σ_η κ_w κ_η w_max η_max)
    (hπ : IsStabilizingAnalyticPolicy sys π η_max w_max)
    (hbv : SatisfiesBoundaryVisiting μ w w_max q_w) :
    let x : ℕ → Ω → EuclideanSpace ℝ (Fin nx) :=
      fun t ω ↦ sys.closedLoopTrajectory π (fun s ↦ w s ω) (fun s ↦ η s ω) t
    let u : ℕ → Ω → EuclideanSpace ℝ (Fin nu) :=
      fun t ω ↦ sys.closedLoopInput π (fun s ↦ w s ω) (fun s ↦ η s ω) t
    ∃ (s_φ p_φ φ_max : ℝ), 0 < s_φ ∧ 0 < p_φ ∧ p_φ < 1 ∧ 0 < φ_max ∧
      (∀ᵐ ω ∂μ, ∀ t : ℕ, ‖sys.φ (x t ω, u t ω)‖ ≤ φ_max) ∧
      ProbabilityTheory.IsBlockMartingaleSmallBall
        (fun t ω ↦ sys.φ (x t ω, u t ω)) (sysFiltration x w η) μ 1
        ((s_φ ^ 2) • (1 : Matrix (Fin nφ) (Fin nφ) ℝ)) p_φ ∧
      ∀ (m T : ℕ), 1 ≤ m → m < T → ∀ (ϱ : ℝ), 0 < ϱ →
        μ.real {ω | ENNReal.ofReal ϱ <
          ProbabilityTheory.smeDiameter
            (lpnSMEUncertaintySet sys.φ (fun t ↦ x t ω) (fun t ↦ u t ω) w_max T)} ≤
          smeTailUpperBound nx nφ s_φ p_φ φ_max q_w m T ϱ := by
  dsimp only
  let sys_cl := sys.toClosedLoop π hπ
  have hx_pt : ∀ t ω,
      sys.closedLoopTrajectory π (fun s ↦ w s ω) (fun s ↦ η s ω) t =
        sys_cl.openLoopTrajectory (fun s ↦ w s ω) (fun s ↦ η s ω) t := fun t ω ↦
    congrFun
      (sys.closedLoopTrajectory_eq_openLoopTrajectory_toClosedLoop π hπ (fun s ↦ w s ω)
        (fun s ↦ η s ω)) t
  have hφ_pt : ∀ t ω,
      sys.φ (sys.closedLoopTrajectory π (fun s ↦ w s ω) (fun s ↦ η s ω) t,
        sys.closedLoopInput π (fun s ↦ w s ω) (fun s ↦ η s ω) t) =
        sys_cl.φ (sys_cl.openLoopTrajectory (fun s ↦ w s ω) (fun s ↦ η s ω) t, η t ω) :=
    fun t ω ↦ by
      have h1 := sys.φ_closedLoopStateAction_eq_toClosedLoop π hπ
        (fun s ↦ w s ω) (fun s ↦ η s ω) t
      simpa only [LPNSystem.closedLoopStateAction_apply, LPNSystem.openLoopStateAction_apply,
        LPNSystem.closedLoopInput_apply] using h1
  have hx_eq : (fun t ω ↦ sys.closedLoopTrajectory π (fun s ↦ w s ω) (fun s ↦ η s ω) t) =
      fun t ω ↦ sys_cl.openLoopTrajectory (fun s ↦ w s ω) (fun s ↦ η s ω) t :=
    funext fun t ↦ funext fun ω ↦ hx_pt t ω
  have hφ_eq : (fun t ω ↦ sys.φ (sys.closedLoopTrajectory π (fun s ↦ w s ω) (fun s ↦ η s ω) t,
        sys.closedLoopInput π (fun s ↦ w s ω) (fun s ↦ η s ω) t)) =
      fun t ω ↦ sys_cl.φ (sys_cl.openLoopTrajectory (fun s ↦ w s ω) (fun s ↦ η s ω) t, η t ω) :=
    funext fun t ↦ funext fun ω ↦ hφ_pt t ω
  obtain ⟨s_φ, p_φ, φ_max, hs_φ, hp0, hp1, hφ_pos, hφ_bound, hbmsb, htail⟩ :=
    lpn_openLoop_sme_tail_bound hnx hnφ sys_cl
      (sys.hasRealAnalyticFeatures_toClosedLoop π hφ hπ) hnoise
      (sys.satisfiesOpenLoopLISS_toClosedLoop π hπ) hbv
  refine ⟨s_φ, p_φ, φ_max, hs_φ, hp0, hp1, hφ_pos, ?_, ?_, fun m T hm hT ϱ hϱ ↦ ?_⟩
  · simpa only [hφ_pt] using hφ_bound
  · rw [hx_eq, hφ_eq]; exact hbmsb
  · simpa only [lpnSMEUncertaintySet_closedLoop_forall sys π hπ w η T] using htail m T hm hT ϱ hϱ

/-- **Corollary 3 (Closed-Loop Exact Rate)**: under Assumptions 1, 2, 4, and 5 with
$q_w(\ell) = c_w \ell$ on $(0, \ell_{\max})$, the exact-coefficient finite-sample SME diameter
bound of Corollary 2 holds in closed loop under
$\tilde{s}_\phi, \tilde{p}_\phi, \tilde{\phi}_{\max}$. -/
theorem lpn_closedLoop_sme_rate_exact {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {nx nu nφ : ℕ} (hnx : 0 < nx) (hnφ : 0 < nφ) (sys : LPNSystem nx nu nφ)
    (π : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu))
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin nx)} {η : ℕ → Ω → EuclideanSpace ℝ (Fin nu)}
    {σ_w σ_η κ_w κ_η w_max η_max c_w ℓ_max : ℝ} {q_w : ℝ → ℝ}
    (hφ : HasRealAnalyticFeatures sys.φ)
    (hnoise : SatisfiesNoiseAssumptions μ w η σ_w σ_η κ_w κ_η w_max η_max)
    (hπ : IsStabilizingAnalyticPolicy sys π η_max w_max)
    (hbv : SatisfiesBoundaryVisiting μ w w_max q_w)
    (hc_w : 0 < c_w) (hℓ_max : 0 < ℓ_max) (hq_lin : ∀ ℓ ∈ Set.Ioo 0 ℓ_max, q_w ℓ = c_w * ℓ) :
    let x : ℕ → Ω → EuclideanSpace ℝ (Fin nx) :=
      fun t ω ↦ sys.closedLoopTrajectory π (fun s ↦ w s ω) (fun s ↦ η s ω) t
    let u : ℕ → Ω → EuclideanSpace ℝ (Fin nu) :=
      fun t ω ↦ sys.closedLoopInput π (fun s ↦ w s ω) (fun s ↦ η s ω) t
    ∃ (s_φ p_φ φ_max : ℝ), 0 < s_φ ∧ 0 < p_φ ∧ p_φ < 1 ∧ 0 < φ_max ∧
      ∀ (δ : ℝ), 0 < δ → ∀ (m T : ℕ), 1 ≤ m → m < T →
        smeBlockLengthBound nφ s_φ p_φ φ_max T δ ≤ (m : ℝ) →
        1 - 2 * δ ≤ μ.real {ω |
          ProbabilityTheory.smeDiameter
            (lpnSMEUncertaintySet sys.φ (fun t ↦ x t ω) (fun t ↦ u t ω) w_max T) ≤
            ENNReal.ofReal
              (max 1 (w_max / (2 * ℓ_max)) * smeExactRadius nx nφ s_φ p_φ φ_max c_w m T δ)} := by
  dsimp only
  let sys_cl := sys.toClosedLoop π hπ
  obtain ⟨s_φ, p_φ, φ_max, hs_φ, hp0, hp1, hφ_pos, hrate⟩ :=
    lpn_openLoop_sme_rate_exact hnx hnφ sys_cl
      (sys.hasRealAnalyticFeatures_toClosedLoop π hφ hπ) hnoise
      (sys.satisfiesOpenLoopLISS_toClosedLoop π hπ) hbv hc_w hℓ_max hq_lin
  refine ⟨s_φ, p_φ, φ_max, hs_φ, hp0, hp1, hφ_pos, fun δ hδ m T hm hT hm_lb ↦ ?_⟩
  simpa only [lpnSMEUncertaintySet_closedLoop_forall sys π hπ w η T] using
    hrate δ hδ m T hm hT hm_lb

/-- **Corollary 3 (Closed-Loop $\tilde{O}(1/T)$ Convergence Rate)**: under Assumptions 1, 2, 4,
and 5 with $q_w(\ell) = c_w \ell$ on $(0, \ell_{\max})$, for any $\delta > 0$, there exist
horizon-independent constants $C_m, C_\varrho > 0$ such that for all $T \ge 2$ with
$\lceil C_m \log T \rceil < T$, $\mathrm{diam}(\mathcal{U}_\Theta^T) \le C_\varrho (\log T) / T$
holds with probability at least $1 - 2\delta$. -/
theorem lpn_closedLoop_sme_rate {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {nx nu nφ : ℕ} (hnx : 0 < nx) (hnφ : 0 < nφ) (sys : LPNSystem nx nu nφ)
    (π : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu))
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin nx)} {η : ℕ → Ω → EuclideanSpace ℝ (Fin nu)}
    {σ_w σ_η κ_w κ_η w_max η_max c_w ℓ_max δ : ℝ} {q_w : ℝ → ℝ}
    (hφ : HasRealAnalyticFeatures sys.φ)
    (hnoise : SatisfiesNoiseAssumptions μ w η σ_w σ_η κ_w κ_η w_max η_max)
    (hπ : IsStabilizingAnalyticPolicy sys π η_max w_max)
    (hbv : SatisfiesBoundaryVisiting μ w w_max q_w)
    (hc_w : 0 < c_w) (hℓ_max : 0 < ℓ_max) (hq_lin : ∀ ℓ ∈ Set.Ioo 0 ℓ_max, q_w ℓ = c_w * ℓ)
    (hδ : 0 < δ) :
    let x : ℕ → Ω → EuclideanSpace ℝ (Fin nx) :=
      fun t ω ↦ sys.closedLoopTrajectory π (fun s ↦ w s ω) (fun s ↦ η s ω) t
    let u : ℕ → Ω → EuclideanSpace ℝ (Fin nu) :=
      fun t ω ↦ sys.closedLoopInput π (fun s ↦ w s ω) (fun s ↦ η s ω) t
    ∃ (C_m C_ϱ : ℝ), 0 < C_m ∧ 0 < C_ϱ ∧
      ∀ T : ℕ, 2 ≤ T → Nat.ceil (C_m * Real.log (T : ℝ)) < T →
        1 - 2 * δ ≤ μ.real {ω |
          ProbabilityTheory.smeDiameter
            (lpnSMEUncertaintySet sys.φ (fun t ↦ x t ω) (fun t ↦ u t ω) w_max T) ≤
            ENNReal.ofReal (C_ϱ * Real.log (T : ℝ) / (T : ℝ))} := by
  dsimp only
  let sys_cl := sys.toClosedLoop π hπ
  obtain ⟨C_m, C_ϱ, hCm, hCϱ, hrate⟩ :=
    lpn_openLoop_sme_rate hnx hnφ sys_cl
      (sys.hasRealAnalyticFeatures_toClosedLoop π hφ hπ) hnoise
      (sys.satisfiesOpenLoopLISS_toClosedLoop π hπ) hbv hc_w hℓ_max hq_lin hδ
  refine ⟨C_m, C_ϱ, hCm, hCϱ, fun T hT2 hT_gt ↦ ?_⟩
  simpa only [lpnSMEUncertaintySet_closedLoop_forall sys π hπ w η T] using hrate T hT2 hT_gt

/-- **Closed-Loop Point-Estimator $\tilde{O}(1/T)$ Convergence Rate**: any closed-loop SME point
estimator $\hat{\Theta}_T \in \mathcal{U}_\Theta^T$ achieves
$\|\hat{\Theta}_T - \Theta_*\|_2 \le \|\hat{\Theta}_T - \Theta_*\|_F \le C_\varrho (\log T) / T$
with probability at least $1 - 2\delta$ for all sufficiently large $T$. -/
theorem lpn_closedLoop_sme_pointEstimator_rate {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {nx nu nφ : ℕ} (hnx : 0 < nx) (hnφ : 0 < nφ) (sys : LPNSystem nx nu nφ)
    (π : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu))
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin nx)} {η : ℕ → Ω → EuclideanSpace ℝ (Fin nu)}
    {σ_w σ_η κ_w κ_η w_max η_max c_w ℓ_max δ : ℝ} {q_w : ℝ → ℝ}
    (hφ : HasRealAnalyticFeatures sys.φ)
    (hnoise : SatisfiesNoiseAssumptions μ w η σ_w σ_η κ_w κ_η w_max η_max)
    (hπ : IsStabilizingAnalyticPolicy sys π η_max w_max)
    (hbv : SatisfiesBoundaryVisiting μ w w_max q_w)
    (hc_w : 0 < c_w) (hℓ_max : 0 < ℓ_max) (hq_lin : ∀ ℓ ∈ Set.Ioo 0 ℓ_max, q_w ℓ = c_w * ℓ)
    (hδ : 0 < δ) :
    let x : ℕ → Ω → EuclideanSpace ℝ (Fin nx) :=
      fun t ω ↦ sys.closedLoopTrajectory π (fun s ↦ w s ω) (fun s ↦ η s ω) t
    let u : ℕ → Ω → EuclideanSpace ℝ (Fin nu) :=
      fun t ω ↦ sys.closedLoopInput π (fun s ↦ w s ω) (fun s ↦ η s ω) t
    ∃ (C_m C_ϱ : ℝ), 0 < C_m ∧ 0 < C_ϱ ∧
      ∀ (T : ℕ) (Θ_hat : Ω → Matrix (Fin nx) (Fin nφ) ℝ),
        2 ≤ T → Nat.ceil (C_m * Real.log (T : ℝ)) < T →
        (∀ᵐ ω ∂μ, Θ_hat ω ∈
          lpnSMEUncertaintySet sys.φ (fun t ↦ x t ω) (fun t ↦ u t ω) w_max T) →
        1 - 2 * δ ≤ μ.real {ω |
          Matrix.spectralNorm (Θ_hat ω - sys.Θ_star) ≤ ‖Θ_hat ω - sys.Θ_star‖ ∧
            ‖Θ_hat ω - sys.Θ_star‖ ≤ C_ϱ * Real.log (T : ℝ) / (T : ℝ)} := by
  have : IsProbabilityMeasure μ := hnoise.isProbabilityMeasure
  dsimp only
  obtain ⟨C_m, C_ϱ, hCm, hCϱ, hrate⟩ :=
    lpn_closedLoop_sme_rate hnx hnφ sys π hφ hnoise hπ hbv hc_w hℓ_max hq_lin hδ
  refine ⟨C_m, C_ϱ, hCm, hCϱ, fun T Θ_hat hT2 hT_gt hhat ↦ ?_⟩
  have hlog_nn : 0 ≤ Real.log (T : ℝ) := Real.log_nonneg (by exact_mod_cast le_trans one_le_two hT2)
  have hr_nn : 0 ≤ C_ϱ * Real.log (T : ℝ) / (T : ℝ) := by positivity
  refine (hrate T hT2 hT_gt).trans (measureReal_mono_ae ?_)
  filter_upwards [hnoise.ae_forall_norm_le, hhat] with ω hw_ω hhat_ω hdiam
  have hstar_ω : sys.Θ_star ∈ lpnSMEUncertaintySet sys.φ
      (fun t ↦ sys.closedLoopTrajectory π (fun s ↦ w s ω) (fun s ↦ η s ω) t)
      (fun t ↦ sys.closedLoopInput π (fun s ↦ w s ω) (fun s ↦ η s ω) t) w_max T :=
    Θ_star_mem_lpnSMEUncertaintySet_of_trajectory sys
      (fun _ _ ↦ by simp [LPNSystem.closedLoopInput_apply]) (fun t _ ↦ (hw_ω t).1)
  exact spectralNorm_sub_le_of_smeDiameter_le hr_nn hstar_ω hhat_ω hdiam

end ClosedLoopSMERate

/-! ### 7. Uniform and Truncated-Gaussian Examples and Pendulum SME Instantiations -/

section ExamplesAndNonVacuity

/-- **Uniform boundary-visiting rate (coordinatewise)**: if each coordinate $w_t^j$ has marginal
law $\mathrm{Uniform}([-w_{\max}, w_{\max}])$ ($w_{\max} > 0$), then $w$ satisfies
`SatisfiesBoundaryVisiting` with $q_w(\ell) = \min(\ell / (2 w_{\max}), 1) = c_w \ell$ on
$(0, 2 w_{\max})$ where $c_w = 1 / (2 w_{\max})$. -/
theorem satisfiesBoundaryVisiting_uniform_coord {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {nx : ℕ} {w : ℕ → Ω → EuclideanSpace ℝ (Fin nx)} {w_max : ℝ} (hw : 0 < w_max)
    (hw_meas : ∀ (t : ℕ) (j : Fin nx), Measurable (fun ω ↦ (w t ω).ofLp j))
    (hmap : ∀ (t : ℕ) (j : Fin nx),
      μ.map (fun ω ↦ (w t ω).ofLp j) = (volume : Measure ℝ)[|Set.Icc (-w_max) w_max]) :
    SatisfiesBoundaryVisiting μ w w_max (fun ℓ ↦ min (ℓ / (2 * w_max)) 1) ∧
      ∀ ℓ ∈ Set.Ioo 0 (2 * w_max), min (ℓ / (2 * w_max)) 1 = (1 / (2 * w_max)) * ℓ :=
  ProbabilityTheory.hasBoundaryVisiting_of_coord_map_uniform hw hw_meas hmap

/-- **Uniform boundary-visiting rate (product box)**: if $w_t$ has marginal law
$\mathrm{Uniform}([-w_{\max}, w_{\max}]^{n_x})$ ($w_{\max} > 0$), then $w$ satisfies
`SatisfiesBoundaryVisiting` with $c_w = 1 / (2 w_{\max})$ on $(0, 2 w_{\max})$. -/
theorem satisfiesBoundaryVisiting_uniform_pi {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {nx : ℕ} {w : ℕ → Ω → EuclideanSpace ℝ (Fin nx)} {w_max : ℝ} (hw : 0 < w_max)
    (hw_meas : ∀ t : ℕ, Measurable (w t))
    (hmap : ∀ t : ℕ, μ.map (fun ω ↦ (w t ω).ofLp) =
      Measure.pi (fun _ : Fin nx ↦ (volume : Measure ℝ)[|Set.Icc (-w_max) w_max])) :
    SatisfiesBoundaryVisiting μ w w_max (fun ℓ ↦ min (ℓ / (2 * w_max)) 1) ∧
      ∀ ℓ ∈ Set.Ioo 0 (2 * w_max), min (ℓ / (2 * w_max)) 1 = (1 / (2 * w_max)) * ℓ :=
  ProbabilityTheory.hasBoundaryVisiting_of_map_pi_uniform hw hw_meas hmap

/-- **Truncated-Gaussian boundary-visiting rate (coordinatewise)**: if each coordinate $w_t^j$
has marginal law $\mathcal{N}(0, \sigma_w^2)$ conditioned on $[-w_{\max}, w_{\max}]$
($w_{\max}, \sigma_w > 0$), then $w$ satisfies `SatisfiesBoundaryVisiting` with
$c_w = \frac{1}{\min(\sqrt{2\pi}\,\sigma_w, 2 w_{\max})}\exp(-w_{\max}^2 / (2\sigma_w^2))$
on $(0, 2 w_{\max})$. -/
theorem satisfiesBoundaryVisiting_truncatedGaussian_coord {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {nx : ℕ} {w : ℕ → Ω → EuclideanSpace ℝ (Fin nx)} {w_max σ_w : ℝ}
    (hw : 0 < w_max) (hσ : 0 < σ_w)
    (hw_meas : ∀ (t : ℕ) (j : Fin nx), Measurable (fun ω ↦ (w t ω).ofLp j))
    (hmap : ∀ (t : ℕ) (j : Fin nx),
      μ.map (fun ω ↦ (w t ω).ofLp j) =
        (gaussianReal 0 ⟨σ_w ^ 2, sq_nonneg σ_w⟩)[|Set.Icc (-w_max) w_max]) :
    let c_w := (1 / min (Real.sqrt (2 * Real.pi) * σ_w) (2 * w_max)) *
      Real.exp (-w_max ^ 2 / (2 * σ_w ^ 2))
    0 < c_w ∧ SatisfiesBoundaryVisiting μ w w_max (fun ℓ ↦ c_w * min ℓ (2 * w_max)) ∧
      ∀ ℓ ∈ Set.Ioo 0 (2 * w_max), c_w * min ℓ (2 * w_max) = c_w * ℓ := by
  dsimp only
  have hmin : 0 < min (Real.sqrt (2 * Real.pi) * σ_w) (2 * w_max) :=
    lt_min (by positivity) (by positivity)
  have hres := ProbabilityTheory.hasBoundaryVisiting_of_coord_map_truncatedGaussian
    hw hσ hw_meas hmap
  dsimp only at hres
  exact ⟨by positivity, hres.1, hres.2⟩

/-- **Truncated-Gaussian boundary-visiting rate (product box)**: if $w_t$ has product
truncated-Gaussian law on $[-w_{\max}, w_{\max}]^{n_x}$ ($w_{\max}, \sigma_w > 0$), then $w$
satisfies `SatisfiesBoundaryVisiting` with
$c_w = \frac{1}{\min(\sqrt{2\pi}\,\sigma_w, 2 w_{\max})}\exp(-w_{\max}^2 / (2\sigma_w^2))$
on $(0, 2 w_{\max})$. -/
theorem satisfiesBoundaryVisiting_truncatedGaussian_pi {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {nx : ℕ} {w : ℕ → Ω → EuclideanSpace ℝ (Fin nx)} {w_max σ_w : ℝ}
    (hw : 0 < w_max) (hσ : 0 < σ_w)
    (hw_meas : ∀ t : ℕ, Measurable (w t))
    (hmap : ∀ t : ℕ, μ.map (fun ω ↦ (w t ω).ofLp) = Measure.pi (fun _ : Fin nx ↦
      (gaussianReal 0 ⟨σ_w ^ 2, sq_nonneg σ_w⟩)[|Set.Icc (-w_max) w_max])) :
    let c_w := (1 / min (Real.sqrt (2 * Real.pi) * σ_w) (2 * w_max)) *
      Real.exp (-w_max ^ 2 / (2 * σ_w ^ 2))
    0 < c_w ∧ SatisfiesBoundaryVisiting μ w w_max (fun ℓ ↦ c_w * min ℓ (2 * w_max)) ∧
      ∀ ℓ ∈ Set.Ioo 0 (2 * w_max), c_w * min ℓ (2 * w_max) = c_w * ℓ := by
  dsimp only
  have hmin : 0 < min (Real.sqrt (2 * Real.pi) * σ_w) (2 * w_max) :=
    lt_min (by positivity) (by positivity)
  have hres := ProbabilityTheory.hasBoundaryVisiting_of_map_pi_truncatedGaussian
    hw hσ hw_meas hmap
  dsimp only at hres
  exact ⟨by positivity, hres.1, hres.2⟩

/-- The canonical infinite-horizon i.i.d. $\mathrm{Uniform}([-1, 1])$ process noise
`uniformProcessNoise nx nu` satisfies `SatisfiesBoundaryVisiting` with $w_{\max} = 1$ and
$c_w = 1 / 2$ on $(0, 2)$. -/
theorem satisfiesBoundaryVisiting_uniformNoise (nx nu : ℕ) :
    SatisfiesBoundaryVisiting (uniformNoiseMeasure nx nu) (uniformProcessNoise nx nu) 1
        (fun ℓ ↦ min (ℓ / 2) 1) ∧
      ∀ ℓ ∈ Set.Ioo 0 2, min (ℓ / 2) 1 = (1 / 2 : ℝ) * ℓ := by
  have hw_meas : ∀ t : ℕ, Measurable (uniformProcessNoise nx nu t) := fun t ↦ by
    rw [uniformProcessNoise_def]; exact (measurable_pi_apply t).comp measurable_fst
  have hmp_fst : MeasurePreserving Prod.fst (uniformNoiseMeasure nx nu)
      (Measure.infinitePi fun _ : ℕ ↦ uniformBoxMeasure nx) := by
    rw [uniformNoiseMeasure_def]; exact measurePreserving_fst
  have hmap : ∀ t : ℕ,
      (uniformNoiseMeasure nx nu).map (fun ω ↦ (uniformProcessNoise nx nu t ω).ofLp) =
        Measure.pi (fun _ : Fin nx ↦ (volume : Measure ℝ)[|Set.Icc (-1 : ℝ) 1]) := fun t ↦ by
    have hcomp1 : (fun ω ↦ (uniformProcessNoise nx nu t ω).ofLp) =
        (MeasurableEquiv.toLp 2 (Fin nx → ℝ)).symm ∘ (uniformProcessNoise nx nu t) := rfl
    have hcomp2 : uniformProcessNoise nx nu t =
        (fun f : ℕ → EuclideanSpace ℝ (Fin nx) ↦ f t) ∘ Prod.fst := by
      rw [uniformProcessNoise_def]; rfl
    rw [hcomp1, ← Measure.map_map (MeasurableEquiv.toLp 2 (Fin nx → ℝ)).symm.measurable (hw_meas t),
      hcomp2, ← Measure.map_map (measurable_pi_apply t) measurable_fst, hmp_fst.map_eq,
      Measure.infinitePi_map_eval, uniformBoxMeasure_def,
      Measure.map_map (MeasurableEquiv.toLp 2 (Fin nx → ℝ)).symm.measurable
        (MeasurableEquiv.toLp 2 (Fin nx → ℝ)).measurable]
    have hid : ((MeasurableEquiv.toLp 2 (Fin nx → ℝ)).symm ∘
        (MeasurableEquiv.toLp 2 (Fin nx → ℝ))) = id := by ext x i; rfl
    rw [hid, Measure.map_id]; simp only [uniformIntervalMeasure_def]
  simpa using satisfiesBoundaryVisiting_uniform_pi zero_lt_one hw_meas hmap

/-- Symmetric truncated-Gaussian probability distribution on $[-w_{\max}, w_{\max}]$, obtained by
conditioning $\mathcal{N}(0, \sigma_w^2)$ on $[-w_{\max}, w_{\max}]$. -/
def truncGaussianIntervalMeasure (w_max σ_w : ℝ) : Measure ℝ :=
  (gaussianReal 0 ⟨σ_w ^ 2, sq_nonneg σ_w⟩)[|Set.Icc (-w_max) w_max]

/-- Definitional unfolding of `truncGaussianIntervalMeasure`. -/
theorem truncGaussianIntervalMeasure_def (w_max σ_w : ℝ) :
    truncGaussianIntervalMeasure w_max σ_w =
      (gaussianReal 0 ⟨σ_w ^ 2, sq_nonneg σ_w⟩)[|Set.Icc (-w_max) w_max] := by rfl

/-- `truncGaussianIntervalMeasure w_max σ_w` is a probability measure whenever
$w_{\max}, \sigma_w > 0$. -/
theorem isProbabilityMeasure_truncGaussianIntervalMeasure {w_max σ_w : ℝ}
    (hw : 0 < w_max) (hσ : 0 < σ_w) :
    IsProbabilityMeasure (truncGaussianIntervalMeasure w_max σ_w) :=
  ProbabilityTheory.isProbabilityMeasure_cond_Icc_gaussianReal hw hσ

/-- Almost-sure support containment in $[-w_{\max}, w_{\max}]$, zero mean, sub-Gaussian MGF, and
Lebesgue semi-continuity of the symmetric truncated-Gaussian marginal
`truncGaussianIntervalMeasure`. -/
theorem truncGaussianIntervalMeasure_properties {w_max σ_w : ℝ} (hw : 0 < w_max) (hσ : 0 < σ_w) :
    let μ₁ := truncGaussianIntervalMeasure w_max σ_w
    (∀ᵐ x ∂μ₁, x ∈ Set.Icc (-w_max) w_max) ∧
      (∫ x, x ∂μ₁ = 0) ∧
      ProbabilityTheory.HasSubgaussianMGF id ⟨w_max ^ 2, sq_nonneg w_max⟩ μ₁ ∧
      μ₁.IsSemiContinuous (volume : Measure ℝ) := by
  dsimp only
  let v : ℝ≥0 := ⟨σ_w ^ 2, sq_nonneg σ_w⟩
  let γ := gaussianReal 0 v
  let μ₁ := truncGaussianIntervalMeasure w_max σ_w
  have hμ₁_eq : μ₁ = γ[|Set.Icc (-w_max) w_max] := rfl
  have : IsProbabilityMeasure μ₁ := isProbabilityMeasure_truncGaussianIntervalMeasure hw hσ
  have hae : ∀ᵐ x ∂μ₁, x ∈ Set.Icc (-w_max) w_max := by
    rw [ae_iff, hμ₁_eq, ProbabilityTheory.cond_apply measurableSet_Icc,
      ← Set.compl_def, Set.inter_compl_self, measure_empty, mul_zero]
  have hneg : μ₁.map Neg.neg = μ₁ := by
    ext s hs
    rw [Measure.map_apply measurable_neg hs, hμ₁_eq,
      ProbabilityTheory.cond_apply measurableSet_Icc,
      ProbabilityTheory.cond_apply measurableSet_Icc]
    have hpre : Set.Icc (-w_max) w_max ∩ Neg.neg ⁻¹' s =
        Neg.neg ⁻¹' (Set.Icc (-w_max) w_max ∩ s) := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_preimage]; constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨by linarith, by linarith⟩, h3⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨by linarith, by linarith⟩, h3⟩
    have hγ_neg : γ.map Neg.neg = γ := by
      simpa only [neg_zero] using gaussianReal_map_neg (μ := 0) (v := v)
    rw [hpre, ← Measure.map_apply measurable_neg (measurableSet_Icc.inter hs), hγ_neg]
  have hmean : ∫ x, x ∂μ₁ = 0 := by
    have hint : Integrable (fun x : ℝ ↦ x) μ₁ :=
      Integrable.of_bound continuous_id.aestronglyMeasurable w_max
        (hae.mono fun x hx ↦ by rw [Real.norm_eq_abs, abs_le]; exact hx)
    have h1 : ∫ x, x ∂μ₁ = ∫ x, (-x) ∂μ₁ := by
      conv_lhs => rw [← hneg]
      exact integral_map measurable_neg.aemeasurable continuous_id.aestronglyMeasurable
    rw [integral_neg] at h1
    linarith
  have hsubg : ProbabilityTheory.HasSubgaussianMGF id ⟨w_max ^ 2, sq_nonneg w_max⟩ μ₁ := by
    have hsub := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
      (μ := μ₁) aemeasurable_id hae hmean
    have hparam : ((‖w_max - -w_max‖₊ / 2) ^ 2 : ℝ≥0) = ⟨w_max ^ 2, sq_nonneg w_max⟩ := by
      refine Subtype.ext ?_
      change (((‖w_max - -w_max‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) = w_max ^ 2
      simp only [NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, coe_nnNorm, sub_neg_eq_add,
        Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ w_max + w_max)]
      ring
    rwa [hparam] at hsub
  have hsc : μ₁.IsSemiContinuous (volume : Measure ℝ) := by
    have hv_ne : v ≠ 0 := fun h0 ↦ (sq_pos_of_pos hσ).ne' (congrArg NNReal.toReal h0)
    rw [hμ₁_eq]
    exact MeasureTheory.Measure.IsSemiContinuous.of_absolutelyContinuous
      (by rw [← hμ₁_eq]; exact IsProbabilityMeasure.ne_zero μ₁)
      (ProbabilityTheory.cond_absolutelyContinuous.trans
        (gaussianReal_absolutelyContinuous 0 hv_ne))
  exact ⟨hae, hmean, hsubg, hsc⟩

/-- **Pendulum Open-Loop Equivalent $\tilde{O}(1/T)$ SME Convergence Rate**: instantiation of
`lpn_openLoop_sme_rate` on the closed-loop-equivalent pendulum system
`sys_cl = (pendulumLPNSystem (1 / 2) (1 / 20) 1 1).toClosedLoop pendulumPDPolicy hπ` under i.i.d.
$\mathrm{Uniform}([-1, 1])$ disturbances (`uniformNoiseMeasure 2 1`). -/
theorem pendulum_uniform_openLoop_sme_rate {δ : ℝ} (hδ : 0 < δ) :
    let sys := pendulumLPNSystem (1 / 2) (1 / 20) 1 1
    let hπ := isStabilizingAnalyticPolicy_pendulumPDPolicy 1 1
    let sys_cl := sys.toClosedLoop pendulumPDPolicy hπ
    let μ := uniformNoiseMeasure 2 1
    let w := uniformProcessNoise 2 1
    let η := uniformExplorationNoise 2 1
    let x : ℕ → UniformNoiseSampleSpace 2 1 → EuclideanSpace ℝ (Fin 2) :=
      fun t ω ↦ sys_cl.openLoopTrajectory (fun s ↦ w s ω) (fun s ↦ η s ω) t
    ∃ (C_m C_ϱ : ℝ), 0 < C_m ∧ 0 < C_ϱ ∧
      ∀ T : ℕ, 2 ≤ T → Nat.ceil (C_m * Real.log (T : ℝ)) < T →
        1 - 2 * δ ≤ μ.real {ω |
          ProbabilityTheory.smeDiameter
            (lpnSMEUncertaintySet sys_cl.φ (fun t ↦ x t ω) (fun t ↦ η t ω) 1 T) ≤
            ENNReal.ofReal (C_ϱ * Real.log (T : ℝ) / (T : ℝ))} := by
  let sys := pendulumLPNSystem (1 / 2) (1 / 20) 1 1
  have hφ : HasRealAnalyticFeatures sys.φ := by
    rw [pendulumLPNSystem_φ]; exact hasRealAnalyticFeatures_pendulumFeatures
  have hπ := isStabilizingAnalyticPolicy_pendulumPDPolicy 1 1
  exact lpn_openLoop_sme_rate (by decide) (by decide) (sys.toClosedLoop pendulumPDPolicy hπ)
    (sys.hasRealAnalyticFeatures_toClosedLoop pendulumPDPolicy hφ hπ)
    (satisfiesNoiseAssumptions_uniformNoise 2 1)
    (sys.satisfiesOpenLoopLISS_toClosedLoop pendulumPDPolicy hπ)
    (satisfiesBoundaryVisiting_uniformNoise 2 1).1
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 2)
    (satisfiesBoundaryVisiting_uniformNoise 2 1).2 hδ

/-- **Pendulum Closed-Loop SME $\tilde{O}(1/T)$ Convergence Rate**: on the discrete-time pendulum
LPN system (`nx = 2, nu = 1, nφ = 4`) stabilized by `pendulumPDPolicy` under i.i.d.
$\mathrm{Uniform}([-1, 1])$ process and exploration noises, all standing assumptions and
Assumption 5 hold jointly, and for every $\delta > 0$, the closed-loop SME uncertainty set
diameter shrinks at rate $O((\log T) / T)$ with probability at least $1 - 2\delta$. -/
theorem pendulum_uniform_closedLoop_sme_rate {δ : ℝ} (hδ : 0 < δ) :
    let sys := pendulumLPNSystem (1 / 2) (1 / 20) 1 1
    let μ := uniformNoiseMeasure 2 1
    let w := uniformProcessNoise 2 1
    let η := uniformExplorationNoise 2 1
    let x : ℕ → UniformNoiseSampleSpace 2 1 → EuclideanSpace ℝ (Fin 2) :=
      fun t ω ↦ sys.closedLoopTrajectory pendulumPDPolicy (fun s ↦ w s ω) (fun s ↦ η s ω) t
    let u : ℕ → UniformNoiseSampleSpace 2 1 → EuclideanSpace ℝ (Fin 1) :=
      fun t ω ↦ sys.closedLoopInput pendulumPDPolicy (fun s ↦ w s ω) (fun s ↦ η s ω) t
    ∃ (C_m C_ϱ : ℝ), 0 < C_m ∧ 0 < C_ϱ ∧
      ∀ T : ℕ, 2 ≤ T → Nat.ceil (C_m * Real.log (T : ℝ)) < T →
        1 - 2 * δ ≤ μ.real {ω |
          ProbabilityTheory.smeDiameter
            (lpnSMEUncertaintySet sys.φ (fun t ↦ x t ω) (fun t ↦ u t ω) 1 T) ≤
            ENNReal.ofReal (C_ϱ * Real.log (T : ℝ) / (T : ℝ))} := by
  let sys := pendulumLPNSystem (1 / 2) (1 / 20) 1 1
  have hφ : HasRealAnalyticFeatures sys.φ := by
    rw [pendulumLPNSystem_φ]; exact hasRealAnalyticFeatures_pendulumFeatures
  exact lpn_closedLoop_sme_rate (by decide) (by decide) sys pendulumPDPolicy hφ
    (satisfiesNoiseAssumptions_uniformNoise 2 1)
    (isStabilizingAnalyticPolicy_pendulumPDPolicy 1 1)
    (satisfiesBoundaryVisiting_uniformNoise 2 1).1
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 2)
    (satisfiesBoundaryVisiting_uniformNoise 2 1).2 hδ

end ExamplesAndNonVacuity

end Papers.arxiv_2608_29908
