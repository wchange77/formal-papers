module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. A. Belabbas, A. Olshevsky,
   "Interpretable Gradient Descent for Kalman Gain", arXiv:2507.14354,
   https://arxiv.org/abs/2507.14354. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Optimization.Control.Controllability.Basic
public import PaperLib.Optimization.Control.Controllability.Gramian
public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import PaperLib.Probability.Filtering.KalmanRecursion
public import TauCeti.Analysis.Matrix.Frobenius

import PaperLib.Optimization.Control.Riccati.Basic

/-!
# Core Definitions and Steady-State Covariance API for Innovations Loss

Foundational definitions and algebraic, Lyapunov, positive-definiteness, and discrete Lyapunov
iteration convergence results for linear filtering and the steady-state innovations loss
$J_{\mathrm{innov}}(L) = \mathrm{Tr}(\Sigma_\delta(L))$.

## Main declarations

* Closed-loop matrices and stabilizing gain sets: `closedLoopF`, `predClosedLoopF`,
  `stabilizingGains`, `predStabilizingGains`.
* Steady-state covariances, Gramians, and loss functions: `effectiveNoiseCov`,
  `steadyStateErrorCov`, `predSteadyStateErrorCov`, `aPrioriErrorCov`, `innovCov`,
  `innovLoss`, `predLoss`, `crossCov`, `obsGramian`, `predObsGramian`.
* Sublevel set and convergence rate constants: `sublevelSet`, `minObsGramianEig`,
  `lossCrossCovRatio`.
* Positivity and cross-covariance identities: `posDef_effectiveNoiseCov`,
  `posDef_steadyStateErrorCov`, `posDef_obsGramian_of_isObservable_mul`, `crossCov_eq`.
* Predictor equivalence bridge: `mem_stabilizingGains_iff_mul_mem_predStabilizingGains`,
  `aPrioriErrorCov_eq_predSteadyStateErrorCov`, `innovLoss_eq_predLoss`.
* Filter error/innovation recursions and steady-state Lyapunov convergence:
  `filterEstError_succ`, `filterInnovation_eq`, `tendsto_matrix_lyap_iter_of_isSchurStable`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2507.14354`): Section 2
(`\label{sec:setting}`, `\eqref{eq:state_dyn}`--`\eqref{eq:update_state}`), Section 3.1
(`\eqref{eq:eff_noise_def}`--`\eqref{eq:jinnov_def}`), Section 4 (`\mathcal{L}_0`, `\kappa`,
`c`), and Section 5
(`\eqref{eq:jpred_def}` and the bridge $P^-(L) = \tilde{P}(AL)$,
$J_{\mathrm{innov}}(L) = J_{\mathrm{pred}}(AL)$).

## Formalization Notes

None in this module; see `README.md#formalization-notes` for `\label{lemma:ratio_quadratic}`.
-/

public section

noncomputable section

open Filter Topology
open scoped Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2507_14354

section BasicPredDefinitions

variable {n p : Type*}

/-- One-step-ahead predictor transition matrix $\tilde{F}(L) = A - L C$. -/
def predClosedLoopF [Fintype p] (A : Matrix n n ℝ) (C : Matrix p n ℝ) (L : Matrix n p ℝ) :
    Matrix n n ℝ :=
  A - L * C

/-- Definitional unfolding of `predClosedLoopF`. -/
lemma predClosedLoopF_def [Fintype p] (A : Matrix n n ℝ) (C : Matrix p n ℝ) (L : Matrix n p ℝ) :
    predClosedLoopF A C L = A - L * C := by
  unfold predClosedLoopF; rfl

/-- Entrywise evaluation of `predClosedLoopF`. -/
@[simp, grind =]
lemma predClosedLoopF_apply [Fintype p] (A : Matrix n n ℝ) (C : Matrix p n ℝ) (L : Matrix n p ℝ)
    (i j : n) :
    predClosedLoopF A C L i j = (A - L * C) i j := by
  unfold predClosedLoopF; rfl

/-- Set $\tilde{\mathcal{S}} = \{ L \in \mathbb{R}^{n \times p} \mid \rho(A - L C) < 1 \}$ of
stabilizing predictor gains. -/
def predStabilizingGains [Fintype n] [Fintype p] (A : Matrix n n ℝ) (C : Matrix p n ℝ) :
    Set (Matrix n p ℝ) :=
  {L : Matrix n p ℝ | spectralRadius ℂ ((predClosedLoopF A C L).map Complex.ofRealHom) < 1}

/-- Membership characterization for `predStabilizingGains`. -/
@[simp, grind =]
lemma mem_predStabilizingGains_iff [Fintype n] [Fintype p] {A : Matrix n n ℝ} {C : Matrix p n ℝ}
    {L : Matrix n p ℝ} :
    L ∈ predStabilizingGains A C ↔
      spectralRadius ℂ ((predClosedLoopF A C L).map Complex.ofRealHom) < 1 := by
  unfold predStabilizingGains; rfl

end BasicPredDefinitions

section CoreDefinitions

variable {n p : Type*} [Fintype n] [Fintype p] [DecidableEq n]

/-- Closed-loop error transition matrix $F(L) = (I - L C) A$. -/
def closedLoopF (A : Matrix n n ℝ) (C : Matrix p n ℝ) (L : Matrix n p ℝ) : Matrix n n ℝ :=
  (1 - L * C) * A

/-- Definitional unfolding of `closedLoopF`. -/
lemma closedLoopF_def (A : Matrix n n ℝ) (C : Matrix p n ℝ) (L : Matrix n p ℝ) :
    closedLoopF A C L = (1 - L * C) * A := by
  unfold closedLoopF; rfl

/-- Entrywise evaluation of `closedLoopF`. -/
@[simp, grind =]
lemma closedLoopF_apply (A : Matrix n n ℝ) (C : Matrix p n ℝ) (L : Matrix n p ℝ) (i j : n) :
    closedLoopF A C L i j = (((1 : Matrix n n ℝ) - L * C) * A) i j := by
  unfold closedLoopF; rfl

/-- Set $\mathcal{S} = \{ L \in \mathbb{R}^{n \times p} \mid \rho(F(L)) < 1 \}$ of stabilizing
filter gains. -/
def stabilizingGains (A : Matrix n n ℝ) (C : Matrix p n ℝ) : Set (Matrix n p ℝ) :=
  {L : Matrix n p ℝ | spectralRadius ℂ ((closedLoopF A C L).map Complex.ofRealHom) < 1}

/-- Membership characterization for `stabilizingGains`. -/
@[simp, grind =]
lemma mem_stabilizingGains_iff {A : Matrix n n ℝ} {C : Matrix p n ℝ} {L : Matrix n p ℝ} :
    L ∈ stabilizingGains A C ↔
      spectralRadius ℂ ((closedLoopF A C L).map Complex.ofRealHom) < 1 := by
  unfold stabilizingGains; rfl

/-- Effective noise covariance $Q_\eta(L) = (I - L C) Q_w (I - L C)^\top + L R_v L^\top$. -/
def effectiveNoiseCov (C : Matrix p n ℝ) (Qw : Matrix n n ℝ) (Rv : Matrix p p ℝ)
    (L : Matrix n p ℝ) : Matrix n n ℝ :=
  (1 - L * C) * Qw * (1 - L * C)ᵀ + L * Rv * Lᵀ

/-- Definitional unfolding of `effectiveNoiseCov`. -/
lemma effectiveNoiseCov_def (C : Matrix p n ℝ) (Qw : Matrix n n ℝ) (Rv : Matrix p p ℝ)
    (L : Matrix n p ℝ) :
    effectiveNoiseCov C Qw Rv L = (1 - L * C) * Qw * (1 - L * C)ᵀ + L * Rv * Lᵀ := by
  unfold effectiveNoiseCov; rfl

/-- Steady-state a posteriori estimation error covariance $P(L)$ solving
$P(L) = F(L) P(L) F(L)^\top + Q_\eta(L)$ for $L \in \mathcal{S}$, defined via the Stein series
$\sum_{k=0}^\infty F(L)^k Q_\eta(L) (F(L)^\top)^k$. -/
def steadyStateErrorCov (A : Matrix n n ℝ) (C : Matrix p n ℝ) (Qw : Matrix n n ℝ)
    (Rv : Matrix p p ℝ) (L : Matrix n p ℝ) : Matrix n n ℝ :=
  Matrix.steinSeries (closedLoopF A C L)ᵀ (effectiveNoiseCov C Qw Rv L)

/-- Definitional unfolding of `steadyStateErrorCov`. -/
lemma steadyStateErrorCov_def (A : Matrix n n ℝ) (C : Matrix p n ℝ) (Qw : Matrix n n ℝ)
    (Rv : Matrix p p ℝ) (L : Matrix n p ℝ) :
    steadyStateErrorCov A C Qw Rv L =
      Matrix.steinSeries (closedLoopF A C L)ᵀ (effectiveNoiseCov C Qw Rv L) := by
  unfold steadyStateErrorCov; rfl

/-- Steady-state one-step-ahead predictor error covariance $\tilde{P}(L)$ solving
$\tilde{P}(L) = \tilde{F}(L) \tilde{P}(L) \tilde{F}(L)^\top + Q_w + L R_v L^\top$. -/
def predSteadyStateErrorCov (A : Matrix n n ℝ) (C : Matrix p n ℝ) (Qw : Matrix n n ℝ)
    (Rv : Matrix p p ℝ) (L : Matrix n p ℝ) : Matrix n n ℝ :=
  Matrix.steinSeries (predClosedLoopF A C L)ᵀ (Qw + L * Rv * Lᵀ)

/-- Definitional unfolding of `predSteadyStateErrorCov`. -/
lemma predSteadyStateErrorCov_def (A : Matrix n n ℝ) (C : Matrix p n ℝ) (Qw : Matrix n n ℝ)
    (Rv : Matrix p p ℝ) (L : Matrix n p ℝ) :
    predSteadyStateErrorCov A C Qw Rv L =
      Matrix.steinSeries (predClosedLoopF A C L)ᵀ (Qw + L * Rv * Lᵀ) := by
  unfold predSteadyStateErrorCov; rfl

/-- Steady-state a priori error covariance $P^-(L) = A P(L) A^\top + Q_w$. -/
def aPrioriErrorCov (A : Matrix n n ℝ) (C : Matrix p n ℝ) (Qw : Matrix n n ℝ)
    (Rv : Matrix p p ℝ) (L : Matrix n p ℝ) : Matrix n n ℝ :=
  A * steadyStateErrorCov A C Qw Rv L * Aᵀ + Qw

/-- Definitional unfolding of `aPrioriErrorCov`. -/
lemma aPrioriErrorCov_def (A : Matrix n n ℝ) (C : Matrix p n ℝ) (Qw : Matrix n n ℝ)
    (Rv : Matrix p p ℝ) (L : Matrix n p ℝ) :
    aPrioriErrorCov A C Qw Rv L = A * steadyStateErrorCov A C Qw Rv L * Aᵀ + Qw := by
  unfold aPrioriErrorCov; rfl

/-- Steady-state innovation covariance $\Sigma_\delta(L) = C P^-(L) C^\top + R_v$. -/
def innovCov (A : Matrix n n ℝ) (C : Matrix p n ℝ) (Qw : Matrix n n ℝ)
    (Rv : Matrix p p ℝ) (L : Matrix n p ℝ) : Matrix p p ℝ :=
  C * aPrioriErrorCov A C Qw Rv L * Cᵀ + Rv

/-- Definitional unfolding of `innovCov`. -/
lemma innovCov_def (A : Matrix n n ℝ) (C : Matrix p n ℝ) (Qw : Matrix n n ℝ)
    (Rv : Matrix p p ℝ) (L : Matrix n p ℝ) :
    innovCov A C Qw Rv L = C * aPrioriErrorCov A C Qw Rv L * Cᵀ + Rv := by
  unfold innovCov; rfl

/-- Steady-state innovations loss $J_{\mathrm{innov}}(L) = \mathrm{Tr}(\Sigma_\delta(L))$. -/
def innovLoss (A : Matrix n n ℝ) (C : Matrix p n ℝ) (Qw : Matrix n n ℝ)
    (Rv : Matrix p p ℝ) (L : Matrix n p ℝ) : ℝ :=
  (innovCov A C Qw Rv L).trace

/-- Definitional unfolding of `innovLoss`. -/
lemma innovLoss_def (A : Matrix n n ℝ) (C : Matrix p n ℝ) (Qw : Matrix n n ℝ)
    (Rv : Matrix p p ℝ) (L : Matrix n p ℝ) :
    innovLoss A C Qw Rv L = (innovCov A C Qw Rv L).trace := by
  unfold innovLoss; rfl

/-- Steady-state prediction loss
$J_{\mathrm{pred}}(L) = \mathrm{Tr}(C \tilde{P}(L) C^\top + R_v)$. -/
def predLoss (A : Matrix n n ℝ) (C : Matrix p n ℝ) (Qw : Matrix n n ℝ)
    (Rv : Matrix p p ℝ) (L : Matrix n p ℝ) : ℝ :=
  (C * predSteadyStateErrorCov A C Qw Rv L * Cᵀ + Rv).trace

/-- Definitional unfolding of `predLoss`. -/
lemma predLoss_def (A : Matrix n n ℝ) (C : Matrix p n ℝ) (Qw : Matrix n n ℝ)
    (Rv : Matrix p p ℝ) (L : Matrix n p ℝ) :
    predLoss A C Qw Rv L = (C * predSteadyStateErrorCov A C Qw Rv L * Cᵀ + Rv).trace := by
  unfold predLoss; rfl

/-- Steady-state cross-covariance $K(L) = F(L) P(L) A^\top C^\top + (I - L C) Q_w C^\top - L R_v$
between the estimation error and the innovation. -/
def crossCov (A : Matrix n n ℝ) (C : Matrix p n ℝ) (Qw : Matrix n n ℝ)
    (Rv : Matrix p p ℝ) (L : Matrix n p ℝ) : Matrix n p ℝ :=
  closedLoopF A C L * steadyStateErrorCov A C Qw Rv L * Aᵀ * Cᵀ +
    (1 - L * C) * Qw * Cᵀ - L * Rv

/-- Definitional unfolding of `crossCov`. -/
lemma crossCov_def (A : Matrix n n ℝ) (C : Matrix p n ℝ) (Qw : Matrix n n ℝ)
    (Rv : Matrix p p ℝ) (L : Matrix n p ℝ) :
    crossCov A C Qw Rv L =
      closedLoopF A C L * steadyStateErrorCov A C Qw Rv L * Aᵀ * Cᵀ +
        (1 - L * C) * Qw * Cᵀ - L * Rv := by
  unfold crossCov; rfl

/-- Observability Gramian $W_o(L)$ of the pair $(F(L), C A)$, solving
$W_o(L) = F(L)^\top W_o(L) F(L) + A^\top C^\top C A$ for $L \in \mathcal{S}$. -/
def obsGramian (A : Matrix n n ℝ) (C : Matrix p n ℝ) (L : Matrix n p ℝ) : Matrix n n ℝ :=
  Matrix.steinSeries (closedLoopF A C L) ((C * A)ᵀ * (C * A))

/-- Definitional unfolding of `obsGramian`. -/
lemma obsGramian_def (A : Matrix n n ℝ) (C : Matrix p n ℝ) (L : Matrix n p ℝ) :
    obsGramian A C L = Matrix.steinSeries (closedLoopF A C L) ((C * A)ᵀ * (C * A)) := by
  unfold obsGramian; rfl

/-- Observability Gramian $X_o(L)$ of the predictor pair $(A - L C, C)$, solving
$X_o(L) = (A - L C)^\top X_o(L) (A - L C) + C^\top C$. -/
def predObsGramian (A : Matrix n n ℝ) (C : Matrix p n ℝ) (L : Matrix n p ℝ) : Matrix n n ℝ :=
  Matrix.steinSeries (predClosedLoopF A C L) (Cᵀ * C)

/-- Definitional unfolding of `predObsGramian`. -/
lemma predObsGramian_def (A : Matrix n n ℝ) (C : Matrix p n ℝ) (L : Matrix n p ℝ) :
    predObsGramian A C L = Matrix.steinSeries (predClosedLoopF A C L) (Cᵀ * C) := by
  unfold predObsGramian; rfl

/-- Sublevel set
$\mathcal{L}_0 = \{ L \in \mathcal{S} \mid J_{\mathrm{innov}}(L) \le J_{\mathrm{innov}}(L_0) \}$. -/
def sublevelSet (A : Matrix n n ℝ) (C : Matrix p n ℝ) (Qw : Matrix n n ℝ)
    (Rv : Matrix p p ℝ) (L₀ : Matrix n p ℝ) : Set (Matrix n p ℝ) :=
  {L ∈ stabilizingGains A C | innovLoss A C Qw Rv L ≤ innovLoss A C Qw Rv L₀}

/-- Membership characterization for `sublevelSet`. -/
@[simp, grind =]
lemma mem_sublevelSet_iff {A : Matrix n n ℝ} {C : Matrix p n ℝ} {Qw : Matrix n n ℝ}
    {Rv : Matrix p p ℝ} {L₀ L : Matrix n p ℝ} :
    L ∈ sublevelSet A C Qw Rv L₀ ↔
      L ∈ stabilizingGains A C ∧ innovLoss A C Qw Rv L ≤ innovLoss A C Qw Rv L₀ := by
  unfold sublevelSet; rfl

/-- Symmetrized observability Gramian $\frac{1}{2}(W_o(L) + W_o(L)^\top)$, equal to $W_o(L)$
for $L \in \mathcal{S}$ and symmetric for every $L \in \mathbb{R}^{n \times p}$. -/
def symmObsGramian (A : Matrix n n ℝ) (C : Matrix p n ℝ) (L : Matrix n p ℝ) : Matrix n n ℝ :=
  (1 / 2 : ℝ) • (obsGramian A C L + (obsGramian A C L)ᵀ)

/-- Definitional unfolding of `symmObsGramian`. -/
lemma symmObsGramian_def (A : Matrix n n ℝ) (C : Matrix p n ℝ) (L : Matrix n p ℝ) :
    symmObsGramian A C L = (1 / 2 : ℝ) • (obsGramian A C L + (obsGramian A C L)ᵀ) := by
  unfold symmObsGramian; rfl

/-- Symmetry of `symmObsGramian A C L` for all $L \in \mathbb{R}^{n \times p}$. -/
theorem isSymm_symmObsGramian (A : Matrix n n ℝ) (C : Matrix p n ℝ) (L : Matrix n p ℝ) :
    (symmObsGramian A C L).IsSymm := by
  unfold symmObsGramian
  ext i j
  simp only [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose,
    Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  ring

/-- Minimum-eigenvalue observability constant
$\kappa = \inf_{L \in \mathcal{L}_0} \lambda_{\min}(W_o(L))$. -/
def minObsGramianEig [Nonempty n] (A : Matrix n n ℝ) (C : Matrix p n ℝ) (Qw : Matrix n n ℝ)
    (Rv : Matrix p p ℝ) (L₀ : Matrix n p ℝ) : ℝ :=
  sInf ((fun L ↦
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_symmObsGramian A C L)).minEigenvalue) ''
      sublevelSet A C Qw Rv L₀)

/-- Definitional unfolding of `minObsGramianEig`. -/
lemma minObsGramianEig_def [Nonempty n] (A : Matrix n n ℝ) (C : Matrix p n ℝ) (Qw : Matrix n n ℝ)
    (Rv : Matrix p p ℝ) (L₀ : Matrix n p ℝ) :
    minObsGramianEig A C Qw Rv L₀ =
      sInf ((fun L ↦
        (Matrix.isHermitian_iff_isSymm.mpr (isSymm_symmObsGramian A C L)).minEigenvalue) ''
          sublevelSet A C Qw Rv L₀) := by
  unfold minObsGramianEig; rfl

/-- Local Polyak--Łojasiewicz / quadratic-growth ratio constant
$c = \sup_{L \in \mathcal{L}_0 \setminus \{L_{\mathrm{KF}}\}}
\frac{J_{\mathrm{innov}}(L) - J_{\mathrm{innov}}(L_{\mathrm{KF}})}{\|K(L)\|_F^2}$. -/
def lossCrossCovRatio (A : Matrix n n ℝ) (C : Matrix p n ℝ) (Qw : Matrix n n ℝ)
    (Rv : Matrix p p ℝ) (L₀ Lkf : Matrix n p ℝ) : ℝ :=
  sSup ((fun L ↦ (innovLoss A C Qw Rv L - innovLoss A C Qw Rv Lkf) /
    ‖crossCov A C Qw Rv L‖ ^ 2) '' (sublevelSet A C Qw Rv L₀ \ {Lkf}))

/-- Definitional unfolding of `lossCrossCovRatio`. -/
lemma lossCrossCovRatio_def (A : Matrix n n ℝ) (C : Matrix p n ℝ) (Qw : Matrix n n ℝ)
    (Rv : Matrix p p ℝ) (L₀ Lkf : Matrix n p ℝ) :
    lossCrossCovRatio A C Qw Rv L₀ Lkf =
      sSup ((fun L ↦ (innovLoss A C Qw Rv L - innovLoss A C Qw Rv Lkf) /
        ‖crossCov A C Qw Rv L‖ ^ 2) '' (sublevelSet A C Qw Rv L₀ \ {Lkf})) := by
  unfold lossCrossCovRatio; rfl

end CoreDefinitions

section StabilityAndPositivity

variable {n p : Type*} [Fintype n] [Fintype p] [DecidableEq n]

/-- On nonempty index types, $L \in \mathcal{S}$ iff $F(L)$ is Schur stable. -/
theorem mem_stabilizingGains_iff_isSchurStable [Nonempty n] {A : Matrix n n ℝ}
    {C : Matrix p n ℝ} {L : Matrix n p ℝ} :
    L ∈ stabilizingGains A C ↔ (closedLoopF A C L).IsSchurStable :=
  Matrix.isSchurStable_iff_spectralRadius_lt_one.symm

/-- On nonempty index types, $L \in \tilde{\mathcal{S}}$ iff $\tilde{F}(L)$ is Schur stable. -/
theorem mem_predStabilizingGains_iff_isSchurStable [Nonempty n] {A : Matrix n n ℝ}
    {C : Matrix p n ℝ} {L : Matrix n p ℝ} :
    L ∈ predStabilizingGains A C ↔ (predClosedLoopF A C L).IsSchurStable :=
  Matrix.isSchurStable_iff_spectralRadius_lt_one.symm

/-- `effectiveNoiseCov C Qw Rv L` is symmetric whenever `Qw` and `Rv` are symmetric. -/
theorem isSymm_effectiveNoiseCov (C : Matrix p n ℝ) {Qw : Matrix n n ℝ} {Rv : Matrix p p ℝ}
    (hQw : Qw.IsSymm) (hRv : Rv.IsSymm) (L : Matrix n p ℝ) :
    (effectiveNoiseCov C Qw Rv L).IsSymm := by
  rw [Matrix.IsSymm, effectiveNoiseCov_def, Matrix.transpose_add, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, hQw.eq, hRv.eq, Matrix.mul_assoc,
    Matrix.mul_assoc]

/-- **Positive definiteness of effective noise covariance**:
for any gain matrix $L \in \mathbb{R}^{n \times p}$, $Q_\eta(L) \succ 0$ whenever $Q_w \succ 0$
and $R_v \succ 0$. -/
theorem posDef_effectiveNoiseCov (C : Matrix p n ℝ) {Qw : Matrix n n ℝ} {Rv : Matrix p p ℝ}
    (hQw : Qw.PosDef) (hRv : Rv.PosDef) (L : Matrix n p ℝ) :
    (effectiveNoiseCov C Qw Rv L).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨isSymm_effectiveNoiseCov C hQw.1 hRv.1 L, fun z hz ↦ ?_⟩
  have hquad : star z ⬝ᵥ effectiveNoiseCov C Qw Rv L *ᵥ z =
      star ((1 - L * C)ᵀ *ᵥ z) ⬝ᵥ Qw *ᵥ ((1 - L * C)ᵀ *ᵥ z) +
        star (Lᵀ *ᵥ z) ⬝ᵥ Rv *ᵥ (Lᵀ *ᵥ z) := by
    rw [effectiveNoiseCov_def, Matrix.add_mulVec, dotProduct_add]
    congr 1
    · rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec]
      simp only [star_trivial, ← Matrix.mulVec_transpose]
    · rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec]
      simp only [star_trivial, ← Matrix.mulVec_transpose]
  rw [hquad]
  have h1 : 0 ≤ star ((1 - L * C)ᵀ *ᵥ z) ⬝ᵥ Qw *ᵥ ((1 - L * C)ᵀ *ᵥ z) :=
    hQw.posSemidef.dotProduct_mulVec_nonneg _
  have h2 : 0 ≤ star (Lᵀ *ᵥ z) ⬝ᵥ Rv *ᵥ (Lᵀ *ᵥ z) :=
    hRv.posSemidef.dotProduct_mulVec_nonneg _
  by_cases hLz : Lᵀ *ᵥ z = 0
  · have hILCz : (1 - L * C)ᵀ *ᵥ z ≠ 0 := by
      intro h0
      apply hz
      have hsub : z - Cᵀ *ᵥ (Lᵀ *ᵥ z) = 0 := by
        simpa [Matrix.sub_mulVec, Matrix.transpose_sub, Matrix.transpose_mul,
          Matrix.mulVec_mulVec] using h0
      rw [hLz, Matrix.mulVec_zero, sub_zero] at hsub
      exact hsub
    exact add_pos_of_pos_of_nonneg (hQw.dotProduct_mulVec_pos hILCz) h2
  · exact add_pos_of_nonneg_of_pos h1 (hRv.dotProduct_mulVec_pos hLz)

/-- Discrete algebraic Lyapunov equation for $P(L)$ when $L \in \mathcal{S}$. -/
theorem steadyStateErrorCov_eq [Nonempty n] {A : Matrix n n ℝ} {C : Matrix p n ℝ}
    (Qw : Matrix n n ℝ) (Rv : Matrix p p ℝ) {L : Matrix n p ℝ}
    (hL : L ∈ stabilizingGains A C) :
    steadyStateErrorCov A C Qw Rv L =
      closedLoopF A C L * steadyStateErrorCov A C Qw Rv L * (closedLoopF A C L)ᵀ +
        effectiveNoiseCov C Qw Rv L := by
  have hF : (closedLoopF A C L).IsSchurStable := mem_stabilizingGains_iff_isSchurStable.mp hL
  have hstein := hF.transpose.steinLinearMap_steinSeries (effectiveNoiseCov C Qw Rv L)
  rw [Matrix.steinLinearMap_apply, Matrix.transpose_transpose] at hstein
  exact sub_eq_iff_eq_add'.mp hstein

/-- Uniqueness of the solution to the discrete Lyapunov equation for $P(L)$ when
$L \in \mathcal{S}$. -/
theorem eq_steadyStateErrorCov_of_lyap [Nonempty n] {A : Matrix n n ℝ} {C : Matrix p n ℝ}
    {Qw : Matrix n n ℝ} {Rv : Matrix p p ℝ} {L : Matrix n p ℝ}
    (hL : L ∈ stabilizingGains A C) {P : Matrix n n ℝ}
    (hP : P = closedLoopF A C L * P * (closedLoopF A C L)ᵀ + effectiveNoiseCov C Qw Rv L) :
    P = steadyStateErrorCov A C Qw Rv L := by
  have hF : (closedLoopF A C L).IsSchurStable := mem_stabilizingGains_iff_isSchurStable.mp hL
  apply hF.transpose.eq_steinSeries_of_steinLinearMap_eq
  rw [Matrix.steinLinearMap_apply, Matrix.transpose_transpose]
  exact sub_eq_iff_eq_add'.mpr hP

/-- Symmetry of $P(L)$ for $L \in \mathcal{S}$. -/
theorem isSymm_steadyStateErrorCov [Nonempty n] {A : Matrix n n ℝ} {C : Matrix p n ℝ}
    {Qw : Matrix n n ℝ} {Rv : Matrix p p ℝ} (hQw : Qw.IsSymm) (hRv : Rv.IsSymm)
    {L : Matrix n p ℝ} (hL : L ∈ stabilizingGains A C) :
    (steadyStateErrorCov A C Qw Rv L).IsSymm :=
  (mem_stabilizingGains_iff_isSchurStable.mp hL).transpose.isSymm_steinSeries
    (isSymm_effectiveNoiseCov C hQw hRv L)

/-- Positive definiteness of $P(L)$ for $L \in \mathcal{S}$ when $Q_w \succ 0$ and $R_v \succ 0$. -/
theorem posDef_steadyStateErrorCov [Nonempty n] {A : Matrix n n ℝ} {C : Matrix p n ℝ}
    {Qw : Matrix n n ℝ} {Rv : Matrix p p ℝ} (hQw : Qw.PosDef) (hRv : Rv.PosDef)
    {L : Matrix n p ℝ} (hL : L ∈ stabilizingGains A C) :
    (steadyStateErrorCov A C Qw Rv L).PosDef :=
  (mem_stabilizingGains_iff_isSchurStable.mp hL).transpose.posDef_steinSeries
    (posDef_effectiveNoiseCov C hQw hRv L)

/-- Positive definiteness of $P^-(L)$ for $L \in \mathcal{S}$ when $Q_w \succ 0$. -/
theorem posDef_aPrioriErrorCov [Nonempty n] {A : Matrix n n ℝ} {C : Matrix p n ℝ}
    {Qw : Matrix n n ℝ} {Rv : Matrix p p ℝ} (hQw : Qw.PosDef) (hRv : Rv.PosDef)
    {L : Matrix n p ℝ} (hL : L ∈ stabilizingGains A C) :
    (aPrioriErrorCov A C Qw Rv L).PosDef := by
  rw [aPrioriErrorCov_def]
  exact hQw.posSemidef_add
    ((posDef_steadyStateErrorCov hQw hRv hL).posSemidef.mul_mul_conjTranspose_same A)

/-- Positive definiteness of $\Sigma_\delta(L)$ for $L \in \mathcal{S}$ when $Q_w \succ 0$ and
$R_v \succ 0$. -/
theorem posDef_innovCov [Nonempty n] {A : Matrix n n ℝ} {C : Matrix p n ℝ}
    {Qw : Matrix n n ℝ} {Rv : Matrix p p ℝ} (hQw : Qw.PosDef) (hRv : Rv.PosDef)
    {L : Matrix n p ℝ} (hL : L ∈ stabilizingGains A C) :
    (innovCov A C Qw Rv L).PosDef := by
  rw [innovCov_def]
  exact hRv.posSemidef_add
    ((posDef_aPrioriErrorCov hQw hRv hL).posSemidef.mul_mul_conjTranspose_same C)

/-- Expanded trace formula (`\eqref{eq:jinnov_def}`) for $J_{\mathrm{innov}}(L)$:
$J_{\mathrm{innov}}(L) = \mathrm{Tr}(C A P(L) A^\top C^\top) +
\mathrm{Tr}(C Q_w C^\top) + \mathrm{Tr}(R_v)$. -/
theorem innovLoss_eq_trace_add (A : Matrix n n ℝ) (C : Matrix p n ℝ) (Qw : Matrix n n ℝ)
    (Rv : Matrix p p ℝ) (L : Matrix n p ℝ) :
    innovLoss A C Qw Rv L =
      (C * A * steadyStateErrorCov A C Qw Rv L * Aᵀ * Cᵀ).trace +
        (C * Qw * Cᵀ).trace + Rv.trace := by
  simp only [innovLoss_def, innovCov_def, aPrioriErrorCov_def, Matrix.mul_add, Matrix.add_mul,
    Matrix.trace_add, Matrix.mul_assoc]

/-- Cross-covariance formula in terms of $P^-(L)$ (`\eqref{eq:pminus}`):
$K(L) = (I - L C) P^-(L) C^\top - L R_v$. -/
theorem crossCov_eq_aPriori (A : Matrix n n ℝ) (C : Matrix p n ℝ) (Qw : Matrix n n ℝ)
    (Rv : Matrix p p ℝ) (L : Matrix n p ℝ) :
    crossCov A C Qw Rv L = (1 - L * C) * aPrioriErrorCov A C Qw Rv L * Cᵀ - L * Rv := by
  simp only [crossCov_def, aPrioriErrorCov_def, closedLoopF_def, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_assoc]

/-- **Steady-state cross-covariance lemma**:
$K(L) = F(L) P(L) A^\top C^\top + (I - L C) Q_w C^\top - L R_v$. -/
theorem crossCov_eq (A : Matrix n n ℝ) (C : Matrix p n ℝ) (Qw : Matrix n n ℝ)
    (Rv : Matrix p p ℝ) (L : Matrix n p ℝ) :
    crossCov A C Qw Rv L =
      closedLoopF A C L * steadyStateErrorCov A C Qw Rv L * Aᵀ * Cᵀ +
        (1 - L * C) * Qw * Cᵀ - L * Rv := by
  unfold crossCov; rfl

/-- Discrete algebraic Lyapunov equation (`\eqref{eq:Wo_lyap_def}`) for the observability Gramian
$W_o(L)$ when $L \in \mathcal{S}$. -/
theorem obsGramian_eq [Nonempty n] {A : Matrix n n ℝ} {C : Matrix p n ℝ} {L : Matrix n p ℝ}
    (hL : L ∈ stabilizingGains A C) :
    obsGramian A C L =
      (closedLoopF A C L)ᵀ * obsGramian A C L * closedLoopF A C L + (C * A)ᵀ * (C * A) := by
  have hF : (closedLoopF A C L).IsSchurStable := mem_stabilizingGains_iff_isSchurStable.mp hL
  have hstein := hF.steinLinearMap_steinSeries ((C * A)ᵀ * (C * A))
  rw [Matrix.steinLinearMap_apply] at hstein
  exact sub_eq_iff_eq_add'.mp hstein

/-- Uniqueness of the solution to the Lyapunov equation for $W_o(L)$ when $L \in \mathcal{S}$. -/
theorem eq_obsGramian_of_lyap [Nonempty n] {A : Matrix n n ℝ} {C : Matrix p n ℝ}
    {L : Matrix n p ℝ} (hL : L ∈ stabilizingGains A C) {W : Matrix n n ℝ}
    (hW : W = (closedLoopF A C L)ᵀ * W * closedLoopF A C L + (C * A)ᵀ * (C * A)) :
    W = obsGramian A C L := by
  have hF : (closedLoopF A C L).IsSchurStable := mem_stabilizingGains_iff_isSchurStable.mp hL
  apply hF.eq_steinSeries_of_steinLinearMap_eq
  rw [Matrix.steinLinearMap_apply]
  exact sub_eq_iff_eq_add'.mpr hW

/-- Symmetry of $W_o(L)$ for $L \in \mathcal{S}$. -/
theorem isSymm_obsGramian [Nonempty n] {A : Matrix n n ℝ} {C : Matrix p n ℝ} {L : Matrix n p ℝ}
    (hL : L ∈ stabilizingGains A C) : (obsGramian A C L).IsSymm :=
  (mem_stabilizingGains_iff_isSchurStable.mp hL).isSymm_steinSeries
    (Matrix.posSemidef_conjTranspose_mul_self (C * A)).1

/-- For $L \in \mathcal{S}$, `symmObsGramian A C L = obsGramian A C L`. -/
theorem symmObsGramian_eq [Nonempty n] {A : Matrix n n ℝ} {C : Matrix p n ℝ} {L : Matrix n p ℝ}
    (hL : L ∈ stabilizingGains A C) : symmObsGramian A C L = obsGramian A C L := by
  unfold symmObsGramian
  rw [(isSymm_obsGramian hL).eq, ← two_smul ℝ, smul_smul]
  norm_num

/-- Positive semidefiniteness of $W_o(L)$ for $L \in \mathcal{S}$. -/
theorem posSemidef_obsGramian [Nonempty n] {A : Matrix n n ℝ} {C : Matrix p n ℝ}
    {L : Matrix n p ℝ} (hL : L ∈ stabilizingGains A C) : (obsGramian A C L).PosSemidef :=
  (mem_stabilizingGains_iff_isSchurStable.mp hL).posSemidef_steinSeries
    (Matrix.posSemidef_conjTranspose_mul_self (C * A))

private lemma closedLoopF_pow_mulVec
    (A : Matrix n n ℝ) (C : Matrix p n ℝ) (L : Matrix n p ℝ) (x : n → ℝ) (m : ℕ) :
    (closedLoopF A C L) ^ (m + 1) *ᵥ x =
      A ^ (m + 1) *ᵥ x -
        ∑ j ∈ Finset.range (m + 1),
          ((closedLoopF A C L) ^ (m - j) * L) *ᵥ (((C * A) * A ^ j) *ᵥ x) := by
  induction m with
  | zero =>
    simp [closedLoopF_def, Matrix.sub_mul, Matrix.sub_mulVec, Matrix.mul_assoc]
  | succ r ihr =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ihr, Matrix.mulVec_sub]
    have hstep : closedLoopF A C L *ᵥ (A ^ (r + 1) *ᵥ x) =
        A ^ (r + 2) *ᵥ x - L *ᵥ (((C * A) * A ^ (r + 1)) *ᵥ x) := by
      simp only [closedLoopF_def, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mulVec,
        ← pow_succ', Matrix.mul_assoc, Matrix.mulVec_mulVec]
    rw [hstep, sub_sub]
    congr 1
    have hmulsum : closedLoopF A C L *ᵥ
        ∑ j ∈ Finset.range (r + 1),
          ((closedLoopF A C L) ^ (r - j) * L) *ᵥ (((C * A) * A ^ j) *ᵥ x) =
        ∑ j ∈ Finset.range (r + 1),
          ((closedLoopF A C L) ^ (r + 1 - j) * L) *ᵥ (((C * A) * A ^ j) *ᵥ x) := by
      change (closedLoopF A C L).mulVecLin
          (∑ j ∈ Finset.range (r + 1),
            ((closedLoopF A C L) ^ (r - j) * L) *ᵥ (((C * A) * A ^ j) *ᵥ x)) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjle : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hsub : r + 1 - j = r - j + 1 := by omega
      rw [Matrix.mulVecLin_apply, hsub, pow_succ', Matrix.mulVec_mulVec, ← Matrix.mul_assoc]
    rw [Finset.sum_range_succ (n := r + 1), add_comm, hmulsum]
    simp

/-- Observability of $(A, C A)$ is invariant under output injection $A \mapsto (I - L C) A$:
every unobservable mode of $((I - L C) A, C A)$ is an unobservable mode of $(A, C A)$. -/
theorem isObservable_closedLoopF_of_isObservable_mul {A : Matrix n n ℝ} {C : Matrix p n ℝ}
    (hobs : Matrix.IsObservable A (C * A)) (L : Matrix n p ℝ) :
    Matrix.IsObservable (closedLoopF A C L) (C * A) := by
  rw [Matrix.isObservable_iff] at hobs ⊢
  rw [eq_bot_iff]
  intro x hx
  rw [Matrix.mem_unobservableSubmodule_iff] at hx
  rw [← hobs, Matrix.mem_unobservableSubmodule_iff]
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => simpa using hx 0
    | succ m =>
      have hxm : ((C * A) * (closedLoopF A C L) ^ (m + 1)) *ᵥ x = 0 := hx (m + 1)
      have hsum0 : ∑ j ∈ Finset.range (m + 1),
          ((closedLoopF A C L) ^ (m - j) * L) *ᵥ (((C * A) * A ^ j) *ᵥ x) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          rw [ih j (Finset.mem_range.mp hj), Matrix.mulVec_zero]
      rw [← Matrix.mulVec_mulVec, closedLoopF_pow_mulVec, hsum0, sub_zero,
        Matrix.mulVec_mulVec] at hxm
      exact hxm

/-- Positive definiteness of $W_o(L)$ for all $L \in \mathcal{S}$ when $(A, C A)$ is observable. -/
theorem posDef_obsGramian_of_isObservable_mul [Nonempty n] {A : Matrix n n ℝ} {C : Matrix p n ℝ}
    (hobs : Matrix.IsObservable A (C * A)) {L : Matrix n p ℝ}
    (hL : L ∈ stabilizingGains A C) :
    (obsGramian A C L).PosDef := by
  have hF : (closedLoopF A C L).IsSchurStable := mem_stabilizingGains_iff_isSchurStable.mp hL
  have hstein : Matrix.steinLinearMap (closedLoopF A C L) (obsGramian A C L) -
      (C * A)ᵀ * (C * A) = 0 := by
    rw [Matrix.steinLinearMap_apply]
    nth_rw 1 [obsGramian_eq hL]
    abel
  exact Matrix.posDef_of_isSchurStable_of_posSemidef_steinLinearMap_sub_of_isObservable
    hF (posSemidef_obsGramian hL) (hstein ▸ Matrix.PosSemidef.zero)
    (isObservable_closedLoopF_of_isObservable_mul hobs L)

/-- Observability Gramian $W_o(L)$ dominates the finite-horizon observability Gramian of
$(F(L), C A)$ over `N` steps. -/
theorem posSemidef_obsGramian_sub_finite [Nonempty n] {A : Matrix n n ℝ} {C : Matrix p n ℝ}
    {L : Matrix n p ℝ} (hL : L ∈ stabilizingGains A C) (N : ℕ) :
    (obsGramian A C L - Matrix.observabilityGramian (closedLoopF A C L) (C * A) N).PosSemidef := by
  have hF : (closedLoopF A C L).IsSchurStable := mem_stabilizingGains_iff_isSchurStable.mp hL
  have hsum := hF.hasSum_steinSeries ((C * A)ᵀ * (C * A))
  have htend : Tendsto
      (fun M : ℕ ↦ Matrix.observabilityGramian (closedLoopF A C L) (C * A) M -
        Matrix.observabilityGramian (closedLoopF A C L) (C * A) N)
      atTop (𝓝 (obsGramian A C L - Matrix.observabilityGramian (closedLoopF A C L) (C * A) N)) := by
    have h1 : Tendsto (fun M : ℕ ↦ Matrix.observabilityGramian (closedLoopF A C L) (C * A) M)
        atTop (𝓝 (obsGramian A C L)) := by
      have heq : (fun M : ℕ ↦ Matrix.observabilityGramian (closedLoopF A C L) (C * A) M) =
          fun M : ℕ ↦ ∑ k ∈ Finset.range M,
            ((closedLoopF A C L)ᵀ ^ k) * ((C * A)ᵀ * (C * A)) * (closedLoopF A C L) ^ k := by
        ext M
        rw [Matrix.observabilityGramian_eq_sum_transpose_pow_mul]
        simp only [Matrix.mul_assoc]
      rw [heq, obsGramian_def]
      exact hsum.tendsto_sum_nat
    exact h1.sub tendsto_const_nhds
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x ↦ ?_⟩
  · ext i j
    have hij := (continuous_apply j).continuousAt.tendsto.comp
      ((continuous_apply i).continuousAt.tendsto.comp htend)
    have hji := (continuous_apply i).continuousAt.tendsto.comp
      ((continuous_apply j).continuousAt.tendsto.comp htend)
    have hev : ∀ᶠ M : ℕ in atTop,
        (Matrix.observabilityGramian (closedLoopF A C L) (C * A) M -
          Matrix.observabilityGramian (closedLoopF A C L) (C * A) N) j i =
        (Matrix.observabilityGramian (closedLoopF A C L) (C * A) M -
          Matrix.observabilityGramian (closedLoopF A C L) (C * A) N) i j := by
      filter_upwards [eventually_ge_atTop N] with M hM
      have hsym : (Matrix.observabilityGramian (closedLoopF A C L) (C * A) M -
          Matrix.observabilityGramian (closedLoopF A C L) (C * A) N).IsSymm :=
        (Matrix.posSemidef_sub_observabilityGramian_of_le (closedLoopF A C L)
          (C * A) hM).isHermitian.isSymm
      exact hsym.apply i j
    exact tendsto_nhds_unique (hji.congr' hev) hij
  · let f : Matrix n n ℝ → ℝ := fun X ↦ star x ⬝ᵥ X *ᵥ x
    have hf : Continuous f := by fun_prop
    have hlim := hf.continuousAt.tendsto.comp htend
    refine ge_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop N] with M hM
    exact (Matrix.posSemidef_sub_observabilityGramian_of_le (closedLoopF A C L) (C * A)
      hM).dotProduct_mulVec_nonneg x

omit [Fintype p] in
/-- Observability of $(A, C A)$ implies invertibility (`IsUnit`) of $A$. -/
theorem isUnit_of_isObservable_mul {A : Matrix n n ℝ} {C : Matrix p n ℝ}
    (hobs : Matrix.IsObservable A (C * A)) : IsUnit A := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨x, hx0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  rw [Matrix.isObservable_iff, eq_bot_iff] at hobs
  apply hx0
  apply hobs
  rw [Matrix.mem_unobservableSubmodule_iff]
  intro k
  calc ((C * A) * A ^ k) *ᵥ x = (C * A ^ (k + 1)) *ᵥ x := by
        rw [Matrix.mul_assoc, ← pow_succ']
    _ = (C * A ^ k) *ᵥ (A *ᵥ x) := by
        rw [pow_succ, ← Matrix.mul_assoc, Matrix.mulVec_mulVec]
    _ = 0 := by rw [hx, Matrix.mulVec_zero]

omit [Fintype p] in
/-- Observability of $(A, C A)$ implies observability of $(A, C)$. -/
theorem isObservable_of_isObservable_mul {A : Matrix n n ℝ} {C : Matrix p n ℝ}
    (hobs : Matrix.IsObservable A (C * A)) : Matrix.IsObservable A C := by
  rw [Matrix.isObservable_iff, eq_bot_iff] at hobs ⊢
  intro x hx
  apply hobs
  rw [Matrix.mem_unobservableSubmodule_iff] at hx ⊢
  intro k
  calc ((C * A) * A ^ k) *ᵥ x = (C * A ^ (k + 1)) *ᵥ x := by
        rw [Matrix.mul_assoc, ← pow_succ']
    _ = 0 := hx (k + 1)

end StabilityAndPositivity

section PredictorBridge

variable {n p : Type*} [Fintype n] [Fintype p] [DecidableEq n]

private lemma isSchurStable_mul_of_mul {a b : Type*} [Fintype a] [Fintype b]
    [DecidableEq a] [DecidableEq b] (X : Matrix a b ℝ) (Y : Matrix b a ℝ)
    (hXY : (X * Y).IsSchurStable) : (Y * X).IsSchurStable := by
  rw [Matrix.isSchurStable_iff] at hXY ⊢
  have hshift : Tendsto (fun k : ℕ ↦ (Y * X) ^ (k + 1)) atTop (𝓝 0) := by
    have hpow : ∀ k : ℕ, (Y * X) ^ (k + 1) = Y * ((X * Y) ^ k * X) := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        calc (Y * X) ^ (k + 2) = (Y * X) ^ (k + 1) * (Y * X) := pow_succ _ _
          _ = Y * ((X * Y) ^ k * X) * (Y * X) := by rw [ih]
          _ = Y * (((X * Y) ^ k * (X * Y)) * X) := by simp only [Matrix.mul_assoc]
          _ = Y * ((X * Y) ^ (k + 1) * X) := by rw [← pow_succ]
    simp_rw [hpow]
    have hcont : Continuous fun Z : Matrix a a ℝ ↦ Y * (Z * X) := by fun_prop
    have hcomp := hcont.continuousAt.tendsto.comp hXY
    simpa [Function.comp_def] using hcomp
  exact (tendsto_add_atTop_iff_nat 1).mp hshift

/-- Matrix products $B C$ and $C B$ share Schur stability:
`IsSchurStable (B * C) ↔ IsSchurStable (C * B)`. -/
theorem isSchurStable_mul_comm {m : Type*} [Fintype m] [DecidableEq m]
    (B : Matrix n m ℝ) (C : Matrix m n ℝ) :
    (B * C).IsSchurStable ↔ (C * B).IsSchurStable :=
  ⟨isSchurStable_mul_of_mul B C, isSchurStable_mul_of_mul C B⟩

/-- Equivalence between filter stability $L \in \mathcal{S}$ and predictor stability
$A L \in \tilde{\mathcal{S}}$ (since $F(L) = (I - L C) A$ and $\tilde{F}(A L) = A (I - L C)$). -/
theorem mem_stabilizingGains_iff_mul_mem_predStabilizingGains [Nonempty n]
    {A : Matrix n n ℝ} {C : Matrix p n ℝ} {L : Matrix n p ℝ} :
    L ∈ stabilizingGains A C ↔ A * L ∈ predStabilizingGains A C := by
  rw [mem_stabilizingGains_iff_isSchurStable, mem_predStabilizingGains_iff_isSchurStable]
  have h1 : closedLoopF A C L = (1 - L * C) * A := rfl
  have h2 : predClosedLoopF A C (A * L) = A * (1 - L * C) := by
    simp [predClosedLoopF_def, Matrix.mul_sub, Matrix.mul_assoc]
  rw [h1, h2]
  exact isSchurStable_mul_comm (1 - L * C) A

/-- Discrete algebraic Lyapunov equation for $\tilde{P}(L)$ when $L \in \tilde{\mathcal{S}}$. -/
theorem predSteadyStateErrorCov_eq [Nonempty n] {A : Matrix n n ℝ} {C : Matrix p n ℝ}
    (Qw : Matrix n n ℝ) (Rv : Matrix p p ℝ) {L : Matrix n p ℝ}
    (hL : L ∈ predStabilizingGains A C) :
    predSteadyStateErrorCov A C Qw Rv L =
      predClosedLoopF A C L * predSteadyStateErrorCov A C Qw Rv L * (predClosedLoopF A C L)ᵀ +
        (Qw + L * Rv * Lᵀ) := by
  have hF : (predClosedLoopF A C L).IsSchurStable :=
    mem_predStabilizingGains_iff_isSchurStable.mp hL
  have hstein := hF.transpose.steinLinearMap_steinSeries (Qw + L * Rv * Lᵀ)
  rw [Matrix.steinLinearMap_apply, Matrix.transpose_transpose] at hstein
  exact sub_eq_iff_eq_add'.mp hstein

/-- Uniqueness of the solution to the Lyapunov equation for $\tilde{P}(L)$ when
$L \in \tilde{\mathcal{S}}$. -/
theorem eq_predSteadyStateErrorCov_of_lyap [Nonempty n] {A : Matrix n n ℝ} {C : Matrix p n ℝ}
    {Qw : Matrix n n ℝ} {Rv : Matrix p p ℝ} {L : Matrix n p ℝ}
    (hL : L ∈ predStabilizingGains A C) {Ptilde : Matrix n n ℝ}
    (hP : Ptilde =
      predClosedLoopF A C L * Ptilde * (predClosedLoopF A C L)ᵀ + (Qw + L * Rv * Lᵀ)) :
    Ptilde = predSteadyStateErrorCov A C Qw Rv L := by
  have hF : (predClosedLoopF A C L).IsSchurStable :=
    mem_predStabilizingGains_iff_isSchurStable.mp hL
  apply hF.transpose.eq_steinSeries_of_steinLinearMap_eq
  rw [Matrix.steinLinearMap_apply, Matrix.transpose_transpose]
  exact sub_eq_iff_eq_add'.mpr hP

/-- Bridge identity $P^-(L) = \tilde{P}(A L)$ for all $L \in \mathcal{S}$
(`sec:coercivity_issue`). -/
theorem aPrioriErrorCov_eq_predSteadyStateErrorCov [Nonempty n] {A : Matrix n n ℝ}
    {C : Matrix p n ℝ} (Qw : Matrix n n ℝ) (Rv : Matrix p p ℝ) {L : Matrix n p ℝ}
    (hL : L ∈ stabilizingGains A C) :
    aPrioriErrorCov A C Qw Rv L = predSteadyStateErrorCov A C Qw Rv (A * L) := by
  apply eq_predSteadyStateErrorCov_of_lyap
    (mem_stabilizingGains_iff_mul_mem_predStabilizingGains.mp hL)
  have hP := steadyStateErrorCov_eq Qw Rv hL
  have hF : predClosedLoopF A C (A * L) = A * (1 - L * C) := by
    simp [predClosedLoopF_def, Matrix.mul_sub, Matrix.mul_assoc]
  rw [hF]
  calc aPrioriErrorCov A C Qw Rv L
      = A * steadyStateErrorCov A C Qw Rv L * Aᵀ + Qw := rfl
    _ = A * (closedLoopF A C L * steadyStateErrorCov A C Qw Rv L * (closedLoopF A C L)ᵀ +
          effectiveNoiseCov C Qw Rv L) * Aᵀ + Qw := by nth_rw 1 [hP]
    _ = A * (1 - L * C) * (A * steadyStateErrorCov A C Qw Rv L * Aᵀ + Qw) *
          (A * (1 - L * C))ᵀ + (Qw + A * L * Rv * (A * L)ᵀ) := by
        simp only [closedLoopF_def, effectiveNoiseCov_def, Matrix.transpose_mul,
          Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
        abel
    _ = A * (1 - L * C) * aPrioriErrorCov A C Qw Rv L * (A * (1 - L * C))ᵀ +
          (Qw + A * L * Rv * (A * L)ᵀ) := rfl

/-- Bridge identity $J_{\mathrm{innov}}(L) = J_{\mathrm{pred}}(A L)$ for all $L \in \mathcal{S}$. -/
theorem innovLoss_eq_predLoss [Nonempty n] {A : Matrix n n ℝ} {C : Matrix p n ℝ}
    (Qw : Matrix n n ℝ) (Rv : Matrix p p ℝ) {L : Matrix n p ℝ}
    (hL : L ∈ stabilizingGains A C) :
    innovLoss A C Qw Rv L = predLoss A C Qw Rv (A * L) := by
  rw [innovLoss_def, innovCov_def, aPrioriErrorCov_eq_predSteadyStateErrorCov Qw Rv hL,
    predLoss_def]

end PredictorBridge

section StochasticTrajectoryConvergence

variable {n p Ω : Type*} [Fintype n] [Fintype p]

/-- Recursive filter state estimate $\hat{x}_t$ governed by
`\eqref{eq:pred_state}`--`\eqref{eq:update_state}`:
$\hat{x}_0 = \hat{x}_{\mathrm{init}}$, $\hat{x}_{t+1}^- = A \hat{x}_t$,
$\delta_{t+1} = y_{t+1} - C \hat{x}_{t+1}^-$, $\hat{x}_{t+1} = \hat{x}_{t+1}^- + L \delta_{t+1}$. -/
def filterStateEst (A : Matrix n n ℝ) (C : Matrix p n ℝ) (L : Matrix n p ℝ)
    (xhat₀ : Ω → n → ℝ) (y : ℕ → Ω → p → ℝ) : ℕ → Ω → n → ℝ
  | 0 => xhat₀
  | t + 1 => fun ω ↦
      let xpred := A *ᵥ filterStateEst A C L xhat₀ y t ω
      let innov := y (t + 1) ω - C *ᵥ xpred
      xpred + L *ᵥ innov

/-- Estimation error $e_t = x_t - \hat{x}_t$ of the linear filter. -/
def filterEstError (A : Matrix n n ℝ) (C : Matrix p n ℝ) (L : Matrix n p ℝ)
    (x : ℕ → Ω → n → ℝ) (xhat₀ : Ω → n → ℝ) (y : ℕ → Ω → p → ℝ) (t : ℕ) (ω : Ω) : n → ℝ :=
  x t ω - filterStateEst A C L xhat₀ y t ω

/-- Initial estimation error $e_0 = x_0 - \hat{x}_0$. -/
@[simp]
lemma filterEstError_zero (A : Matrix n n ℝ) (C : Matrix p n ℝ) (L : Matrix n p ℝ)
    (x : ℕ → Ω → n → ℝ) (xhat₀ : Ω → n → ℝ) (y : ℕ → Ω → p → ℝ) (ω : Ω) :
    filterEstError A C L x xhat₀ y 0 ω = x 0 ω - xhat₀ ω := by
  unfold filterEstError filterStateEst; rfl

/-- Filter innovation $\delta_{t+1} = y_{t+1} - C A \hat{x}_t$. -/
def filterInnovation (A : Matrix n n ℝ) (C : Matrix p n ℝ) (L : Matrix n p ℝ)
    (xhat₀ : Ω → n → ℝ) (y : ℕ → Ω → p → ℝ) (t : ℕ) (ω : Ω) : p → ℝ :=
  y (t + 1) ω - C *ᵥ (A *ᵥ filterStateEst A C L xhat₀ y t ω)

/-- One-step error recursion (`\eqref{eq:eff_noise_def}`):
$e_{t+1} = F(L) e_t + (I - L C) w_t - L v_{t+1}$. -/
theorem filterEstError_succ [DecidableEq n] (A : Matrix n n ℝ) (C : Matrix p n ℝ)
    (L : Matrix n p ℝ) (x : ℕ → Ω → n → ℝ) (xhat₀ : Ω → n → ℝ) (y : ℕ → Ω → p → ℝ)
    (w : ℕ → Ω → n → ℝ) (v : ℕ → Ω → p → ℝ)
    (hx : ∀ t ω, x (t + 1) ω = A *ᵥ x t ω + w t ω)
    (hy : ∀ t ω, y (t + 1) ω = C *ᵥ x (t + 1) ω + v (t + 1) ω)
    (t : ℕ) (ω : Ω) :
    filterEstError A C L x xhat₀ y (t + 1) ω =
      closedLoopF A C L *ᵥ filterEstError A C L x xhat₀ y t ω +
        (1 - L * C) *ᵥ w t ω - L *ᵥ v (t + 1) ω := by
  simp only [filterEstError, filterStateEst, closedLoopF_def, hx t ω, hy t ω,
    Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mulVec, Matrix.mulVec_add, Matrix.mulVec_sub,
    Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.one_mulVec]
  ext i
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

/-- Innovation identity (`\eqref{eq:delta}`):
$\delta_{t+1} = C A e_t + C w_t + v_{t+1}$. -/
theorem filterInnovation_eq (A : Matrix n n ℝ) (C : Matrix p n ℝ) (L : Matrix n p ℝ)
    (x : ℕ → Ω → n → ℝ) (xhat₀ : Ω → n → ℝ) (y : ℕ → Ω → p → ℝ)
    (w : ℕ → Ω → n → ℝ) (v : ℕ → Ω → p → ℝ)
    (hx : ∀ t ω, x (t + 1) ω = A *ᵥ x t ω + w t ω)
    (hy : ∀ t ω, y (t + 1) ω = C *ᵥ x (t + 1) ω + v (t + 1) ω)
    (t : ℕ) (ω : Ω) :
    filterInnovation A C L xhat₀ y t ω =
      (C * A) *ᵥ filterEstError A C L x xhat₀ y t ω + C *ᵥ w t ω + v (t + 1) ω := by
  simp only [filterInnovation, filterEstError, hx t ω, hy t ω, Matrix.mulVec_add,
    Matrix.mulVec_sub, Matrix.mulVec_mulVec]
  ext i
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

/-- Closed-form unrolling of any matrix Lyapunov recursion $P_{t+1} = F P_t F^\top + Q$:
$P_t = F^t P_0 (F^\top)^t + \sum_{k=0}^{t-1} F^k Q (F^\top)^k$. -/
theorem matrix_lyap_iter_eq [DecidableEq n] (F Q : Matrix n n ℝ) (P : ℕ → Matrix n n ℝ)
    (hP : ∀ t, P (t + 1) = F * P t * Fᵀ + Q) (t : ℕ) :
    P t = F ^ t * P 0 * (Fᵀ ^ t) + ∑ k ∈ Finset.range t, (F ^ k) * Q * (Fᵀ ^ k) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [hP t, ih, Finset.sum_range_succ']
    simp only [pow_zero, Matrix.one_mul, Matrix.mul_one, Matrix.mul_add, Matrix.add_mul,
      Finset.mul_sum, Finset.sum_mul]
    have hpow0 : F * (F ^ t * P 0 * Fᵀ ^ t) * Fᵀ = F ^ (t + 1) * P 0 * Fᵀ ^ (t + 1) := by
      rw [pow_succ' F t, pow_succ Fᵀ t]
      simp only [Matrix.mul_assoc]
    have hsum : ∑ x ∈ Finset.range t, F * (F ^ x * Q * Fᵀ ^ x) * Fᵀ =
        ∑ x ∈ Finset.range t, F ^ (x + 1) * Q * Fᵀ ^ (x + 1) :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [pow_succ' F k, pow_succ Fᵀ k]
        simp only [Matrix.mul_assoc]
    rw [hpow0, hsum]
    abel

/-- Steady-state convergence of any discrete Lyapunov recursion $P_{t+1} = F P_t F^\top + Q$ to
`steinSeries Fᵀ Q` whenever $F$ is Schur stable. -/
theorem tendsto_matrix_lyap_iter_of_isSchurStable [DecidableEq n] {F : Matrix n n ℝ}
    (hF : F.IsSchurStable) (Q : Matrix n n ℝ) (P : ℕ → Matrix n n ℝ)
    (hP : ∀ t, P (t + 1) = F * P t * Fᵀ + Q) :
    Tendsto P atTop (𝓝 (Matrix.steinSeries Fᵀ Q)) := by
  have h1 : Tendsto (fun t : ℕ ↦ F ^ t * P 0 * (Fᵀ ^ t)) atTop (𝓝 0) := by
    have ha : Tendsto (fun t : ℕ ↦ F ^ t) atTop (𝓝 0) :=
      Matrix.isSchurStable_iff.mp hF
    have hb : Tendsto (fun t : ℕ ↦ Fᵀ ^ t) atTop (𝓝 0) :=
      Matrix.isSchurStable_iff.mp hF.transpose
    simpa using (ha.mul tendsto_const_nhds).mul hb
  have h2 : Tendsto (fun t : ℕ ↦ ∑ k ∈ Finset.range t, (F ^ k) * Q * (Fᵀ ^ k)) atTop
      (𝓝 (Matrix.steinSeries Fᵀ Q)) := by
    have hs := hF.transpose.hasSum_steinSeries Q
    simp only [Matrix.transpose_transpose] at hs
    exact hs.tendsto_sum_nat
  have heq : P = fun t : ℕ ↦ F ^ t * P 0 * (Fᵀ ^ t) +
      ∑ k ∈ Finset.range t, (F ^ k) * Q * (Fᵀ ^ k) :=
    funext (matrix_lyap_iter_eq F Q P hP)
  rw [heq]
  simpa using h1.add h2

end StochasticTrajectoryConvergence

end Papers.arxiv_2507_14354
