module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasios Tsiamis, Aren Karapetyan,
   Yueshan Li, Efe C. Balta, John Lygeros, "Predictive Linear Online Tracking for Unknown
   Targets", arXiv:2402.10036 (v1), https://arxiv.org/abs/2402.10036. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.FractionalPower
public import PaperLib.Optimization.Control.Controllability.Basic
public import PaperLib.Optimization.Control.DiscreteLyapunov.Basic
public import PaperLib.Optimization.Control.Riccati.Basic
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.Analysis.Matrix.Frobenius

import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Problem Formulation & LQT Foundations (`arXiv:2402.10036v1`, Sections 1–2 & Appendices B–C)

Foundational mathematical objects, standing assumptions, and optimal control laws for online linear
quadratic tracking (LQT) of unknown time-varying autoregressive (AR) targets, stated on canonical
`Mathlib`, `TauCeti`, and `PaperLib` carriers:

1. **Norms, quadratic forms, and extremal eigenvalues**: Euclidean vector norm `euclidNorm`,
   weighted quadratic form `quadForm`, Frobenius norm `frobNorm`, positive-definite weighted
   Frobenius norm `weightedFrobNorm`, extremal Hermitian eigenvalues `minEigenvalue` /
   `maxEigenvalue`, and weighted Frobenius metric projection `weightedFrobProj`.
2. **Autoregressive (AR / ARX) exosystem & multi-step dynamics**: stacked regressor `arRegressor`,
   extended companion matrices `arStateMatrix` and `arOutputMatrix`, transition matrix
   `arTransition`, $k$-step ahead matrix `multiStepMatrix`, ARX augmentation `arxRegressor` /
   `arxMatrix`, bounded-signal predicate `HasBoundedTarget`, and multi-step stability predicate
   `HasBoundedMultiStep`.
3. **Finite-horizon LQT, causal policies, and dynamic regret**: tracking cost `lqtCost`, well-posed
   LQT predicates `IsWellPosedLQT` and `IsRelaxedWellPosedLQT`, optimal feedforward gains
   `lqtFeedforwardGain`, optimal feedforward `optimalFeedforward`, optimal LQT control law
   `optimalLQTAction`, causal online policies `CausalPolicy`, closed-loop state/input rollout, and
   dynamic regret `dynamicRegret`.

## Main declarations

- `Papers.arxiv_2402_10036.euclidNorm`, `Papers.arxiv_2402_10036.quadForm`,
  `Papers.arxiv_2402_10036.frobNorm`, `Papers.arxiv_2402_10036.weightedFrobNorm`,
  `Papers.arxiv_2402_10036.minEigenvalue`, `Papers.arxiv_2402_10036.maxEigenvalue`,
  `Papers.arxiv_2402_10036.weightedFrobProj`.
- `Papers.arxiv_2402_10036.arRegressor`, `Papers.arxiv_2402_10036.IsARTrajectory`,
  `Papers.arxiv_2402_10036.IsFullARTrajectory`, `Papers.arxiv_2402_10036.arStateMatrix`,
  `Papers.arxiv_2402_10036.arOutputMatrix`, `Papers.arxiv_2402_10036.arTransition`,
  `Papers.arxiv_2402_10036.multiStepMatrix`, `Papers.arxiv_2402_10036.HasBoundedTarget`,
  `Papers.arxiv_2402_10036.boundedOpBall`, `Papers.arxiv_2402_10036.HasBoundedMultiStep`.
- `Papers.arxiv_2402_10036.lqtCost`, `Papers.arxiv_2402_10036.IsWellPosedLQT`,
  `Papers.arxiv_2402_10036.IsRelaxedWellPosedLQT`, `Papers.arxiv_2402_10036.lqtFeedforwardGain`,
  `Papers.arxiv_2402_10036.optimalFeedforward`, `Papers.arxiv_2402_10036.optimalLQTAction`,
  `Papers.arxiv_2402_10036.CausalPolicy`, `Papers.arxiv_2402_10036.dynamicRegret`.

## Source correspondence

- `arXiv:2402.10036v1`, Sections 1–2 and Appendices B–C (`sections/introduction.tex`,
  `sections/formulation.tex`, `sections/appendices/extra_information.tex`,
  `sections/appendices/proofs.tex`): `\eqref{eq:system}`, `\eqref{eq:LQT}`,
  `\eqref{eq:exosystem}`, `\eqref{eq:exosystem_multi_step}`,
  `\eqref{eq:P*}`, `\eqref{eq:optimal action}`, `\eqref{eq:K*}`, `\eqref{eq:Kd}`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for downstream constant and sign
notes).
-/

public section

noncomputable section

namespace Papers.arxiv_2402_10036

open Matrix

/-! ### 1. Vector/Matrix Norms, Quadratic Forms, and Extremal Eigenvalues -/

section NormsAndQuadraticForms

/-- Euclidean $\ell_2$ norm $\|x\| = \|x\|_2$ of a finite vector `x : ι → ℝ`. -/
def euclidNorm {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ :=
  ‖WithLp.toLp 2 x‖

/-- Definitional unfolding of `euclidNorm`. -/
theorem euclidNorm_def {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    euclidNorm x = ‖WithLp.toLp 2 x‖ := by rfl

@[simp]
lemma euclidNorm_zero {ι : Type*} [Fintype ι] : euclidNorm (0 : ι → ℝ) = 0 := by
  simp [euclidNorm_def]

lemma euclidNorm_nonneg {ι : Type*} [Fintype ι] (x : ι → ℝ) : 0 ≤ euclidNorm x :=
  norm_nonneg _

lemma euclidNorm_sq {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    euclidNorm x ^ 2 = x ⬝ᵥ x := by
  rw [euclidNorm_def, EuclideanSpace.norm_sq_eq, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, sq]

/-- Quadratic form $\|x\|_P^2 = x^\top P x$ associated with `P : Matrix ι ι ℝ`. -/
def quadForm {ι : Type*} [Fintype ι] (P : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ :=
  x ⬝ᵥ (P *ᵥ x)

/-- Definitional unfolding of `quadForm`. -/
theorem quadForm_def {ι : Type*} [Fintype ι] (P : Matrix ι ι ℝ) (x : ι → ℝ) :
    quadForm P x = x ⬝ᵥ (P *ᵥ x) := by rfl

@[simp]
lemma quadForm_apply {ι : Type*} [Fintype ι] (P : Matrix ι ι ℝ) (x : ι → ℝ) :
    quadForm P x = x ⬝ᵥ (P *ᵥ x) := by rfl

/-- Weighted vector seminorm $\|x\|_P = \sqrt{x^\top P x}$. -/
def weightedVecNorm {ι : Type*} [Fintype ι] (P : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ :=
  Real.sqrt (quadForm P x)

/-- Definitional unfolding of `weightedVecNorm`. -/
theorem weightedVecNorm_def {ι : Type*} [Fintype ι] (P : Matrix ι ι ℝ) (x : ι → ℝ) :
    weightedVecNorm P x = Real.sqrt (x ⬝ᵥ (P *ᵥ x)) := by rfl

/-- Frobenius norm $\|M\|_F$ of a real matrix `M : Matrix α β ℝ`. -/
def frobNorm {α β : Type*} [Fintype α] [Fintype β] (M : Matrix α β ℝ) : ℝ :=
  @Norm.norm (Matrix α β ℝ) Matrix.frobeniusSeminormedAddCommGroup.toNorm M

/-- Definitional unfolding of `frobNorm`. -/
theorem frobNorm_def {α β : Type*} [Fintype α] [Fintype β] (M : Matrix α β ℝ) :
    frobNorm M =
      @Norm.norm (Matrix α β ℝ) Matrix.frobeniusSeminormedAddCommGroup.toNorm M := by rfl

lemma frobNorm_nonneg {α β : Type*} [Fintype α] [Fintype β] (M : Matrix α β ℝ) :
    0 ≤ frobNorm M := by
  let := Matrix.frobeniusSeminormedAddCommGroup (m := α) (n := β) (α := ℝ)
  exact norm_nonneg M

@[simp]
lemma frobNorm_zero {α β : Type*} [Fintype α] [Fintype β] :
    frobNorm (0 : Matrix α β ℝ) = 0 := by
  let := Matrix.frobeniusSeminormedAddCommGroup (m := α) (n := β) (α := ℝ)
  exact norm_zero

lemma frobNorm_sq {α β : Type*} [Fintype α] [Fintype β] (M : Matrix α β ℝ) :
    frobNorm M ^ 2 = (M * Mᵀ).trace := by
  let := Matrix.frobeniusSeminormedAddCommGroup (m := α) (n := β) (α := ℝ)
  let := Matrix.frobeniusInnerProductSpace (𝕜 := ℝ) (E := ℝ) (m := α) (n := β)
  have h1 : ‖M‖ ^ 2 = @inner ℝ (Matrix α β ℝ) _ M M := (real_inner_self_eq_norm_sq M).symm
  rw [frobNorm_def, h1, Matrix.frobenius_real_inner_eq_sum_mul, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]

/-- Squared $P$-weighted Frobenius norm $\|M\|_{F, P}^2 = \mathrm{tr}(M P M^\top)$. -/
def weightedFrobNormSq {α β : Type*} [Fintype α] [Fintype β]
    (P : Matrix β β ℝ) (M : Matrix α β ℝ) : ℝ :=
  (M * P * Mᵀ).trace

/-- Definitional unfolding of `weightedFrobNormSq`. -/
theorem weightedFrobNormSq_def {α β : Type*} [Fintype α] [Fintype β]
    (P : Matrix β β ℝ) (M : Matrix α β ℝ) :
    weightedFrobNormSq P M = (M * P * Mᵀ).trace := by rfl

@[simp]
lemma weightedFrobNormSq_apply {α β : Type*} [Fintype α] [Fintype β]
    (P : Matrix β β ℝ) (M : Matrix α β ℝ) :
    weightedFrobNormSq P M = (M * P * Mᵀ).trace := by rfl

/-- $P$-weighted Frobenius norm $\|M\|_{F, P} = \sqrt{\mathrm{tr}(M P M^\top)}$. -/
def weightedFrobNorm {α β : Type*} [Fintype α] [Fintype β]
    (P : Matrix β β ℝ) (M : Matrix α β ℝ) : ℝ :=
  Real.sqrt (weightedFrobNormSq P M)

/-- Definitional unfolding of `weightedFrobNorm`. -/
theorem weightedFrobNorm_def {α β : Type*} [Fintype α] [Fintype β]
    (P : Matrix β β ℝ) (M : Matrix α β ℝ) :
    weightedFrobNorm P M = Real.sqrt (M * P * Mᵀ).trace := by rfl

/-- Minimum eigenvalue $\lambda_{\min}(A)$ of a real symmetric matrix on a nonempty finite index
type, defined via `Matrix.IsHermitian.eigenvalues₀`. -/
def minEigenvalue {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) : ℝ :=
  hA.eigenvalues₀ ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩

/-- Definitional unfolding of `minEigenvalue`. -/
theorem minEigenvalue_def {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    minEigenvalue hA =
      hA.eigenvalues₀ ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by rfl

/-- Maximum eigenvalue $\lambda_{\max}(A)$ of a real symmetric matrix on a nonempty finite index
type, defined via `Matrix.IsHermitian.eigenvalues₀`. -/
def maxEigenvalue {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) : ℝ :=
  hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩

/-- Definitional unfolding of `maxEigenvalue`. -/
theorem maxEigenvalue_def {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    maxEigenvalue hA = hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by rfl

end NormsAndQuadraticForms

/-! ### 2. Weighted Frobenius Metric Projection -/

section WeightedProjection

open scoped Matrix.Norms.Frobenius

/-- Metric projection $\Pi_{\mathcal{S}}^P(Y) = \arg\min_{S \in \mathcal{S}} \|S - Y\|_{F, P}$ onto
a subset `𝒮 : Set (Matrix α β ℝ)` in the $P$-weighted Frobenius norm for symmetric positive
definite $P$, defined via the isometric pullback of `Optimization.metricProj` under right
multiplication by $P^{1/2}$. -/
def weightedFrobProj {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (P : Matrix β β ℝ) (𝒮 : Set (Matrix α β ℝ)) (Y : Matrix α β ℝ) : Matrix α β ℝ :=
  let Psqrt := Matrix.posSemidefRpow (1 / 2 : ℝ) P
  let PinvSqrt := Matrix.posSemidefRpow (-(1 / 2 : ℝ)) P
  Optimization.metricProj ((fun S : Matrix α β ℝ ↦ S * Psqrt) '' 𝒮) (Y * Psqrt) * PinvSqrt

/-- Definitional unfolding of `weightedFrobProj`. -/
theorem weightedFrobProj_def {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (P : Matrix β β ℝ) (𝒮 : Set (Matrix α β ℝ)) (Y : Matrix α β ℝ) :
    weightedFrobProj P 𝒮 Y =
      Optimization.metricProj
        ((fun S : Matrix α β ℝ ↦ S * Matrix.posSemidefRpow (1 / 2 : ℝ) P) '' 𝒮)
        (Y * Matrix.posSemidefRpow (1 / 2 : ℝ) P) *
      Matrix.posSemidefRpow (-(1 / 2 : ℝ)) P := by rfl

end WeightedProjection

/-! ### 3. Autoregressive (AR / ARX) Target Dynamics and Boundedness Assumptions -/

section AutoregressiveDefs

open scoped Matrix.Norms.L2Operator

/-- Stacked past-horizon regressor vector
$z_t = [r_t^\top, r_{t-1}^\top, \dots, r_{t-p+1}^\top]^\top \in \mathbb{R}^{p \times n}$. -/
def arRegressor {n : Type*} (p : ℕ) (r : ℤ → n → ℝ) (t : ℤ) : Fin p × n → ℝ :=
  fun ji ↦ r (t - (ji.1 : ℤ)) ji.2

/-- Definitional unfolding of `arRegressor`. -/
theorem arRegressor_def {n : Type*} (p : ℕ) (r : ℤ → n → ℝ) (t : ℤ) :
    arRegressor p r t = fun ji ↦ r (t - (ji.1 : ℤ)) ji.2 := by rfl

@[simp]
lemma arRegressor_apply {n : Type*} (p : ℕ) (r : ℤ → n → ℝ) (t : ℤ) (j : Fin p) (i : n) :
    arRegressor p r t (j, i) = r (t - (j : ℤ)) i := by rfl

/-- Time-varying order-$p$ autoregressive target realization $r_{t+1} = S_{t+1} z_t$ over
`0 ≤ t < T`. -/
def IsARTrajectory {n : Type*} [Fintype n] (p : ℕ) (T : ℕ)
    (S : ℕ → Matrix n (Fin p × n) ℝ) (r : ℤ → n → ℝ) : Prop :=
  ∀ t : ℕ, t < T → r ((t : ℤ) + 1) = S (t + 1) *ᵥ arRegressor p r (t : ℤ)

/-- Definitional unfolding of `IsARTrajectory`. -/
theorem isARTrajectory_def {n : Type*} [Fintype n] (p : ℕ) (T : ℕ)
    (S : ℕ → Matrix n (Fin p × n) ℝ) (r : ℤ → n → ℝ) :
    IsARTrajectory p T S r =
      (∀ t : ℕ, t < T → r ((t : ℤ) + 1) = S (t + 1) *ᵥ arRegressor p r (t : ℤ)) := by rfl

@[simp]
lemma isARTrajectory_iff {n : Type*} [Fintype n] {p T : ℕ}
    {S : ℕ → Matrix n (Fin p × n) ℝ} {r : ℤ → n → ℝ} :
    IsARTrajectory p T S r ↔
      ∀ t : ℕ, t < T → r ((t : ℤ) + 1) = S (t + 1) *ᵥ arRegressor p r (t : ℤ) := Iff.rfl

/-- Full-horizon AR realization $r_{t+1} = S_{t+1} z_t$ including $r_0 = S_0 z_{-1}$ up to
$r_T = S_T z_{T-1}$, matching Algorithm 1 at $t = k - 1$ (`regret_analysis.tex:52`). -/
def IsFullARTrajectory {n : Type*} [Fintype n] (p : ℕ) (T : ℕ)
    (S : ℕ → Matrix n (Fin p × n) ℝ) (r : ℤ → n → ℝ) : Prop :=
  ∀ t : ℕ, t ≤ T → r (t : ℤ) = S t *ᵥ arRegressor p r ((t : ℤ) - 1)

/-- Definitional unfolding of `IsFullARTrajectory`. -/
theorem isFullARTrajectory_def {n : Type*} [Fintype n] (p : ℕ) (T : ℕ)
    (S : ℕ → Matrix n (Fin p × n) ℝ) (r : ℤ → n → ℝ) :
    IsFullARTrajectory p T S r =
      (∀ t : ℕ, t ≤ T → r (t : ℤ) = S t *ᵥ arRegressor p r ((t : ℤ) - 1)) := by rfl

@[simp]
lemma isFullARTrajectory_iff {n : Type*} [Fintype n] {p T : ℕ}
    {S : ℕ → Matrix n (Fin p × n) ℝ} {r : ℤ → n → ℝ} :
    IsFullARTrajectory p T S r ↔
      ∀ t : ℕ, t ≤ T → r (t : ℤ) = S t *ᵥ arRegressor p r ((t : ℤ) - 1) := Iff.rfl

/-- Extended companion state matrix
$\mathcal{A}(S) \in \mathbb{R}^{(p \times n) \times (p \times n)}$
of an order-$p$ autoregressive system (`\eqref{eq:exosystem_state_matrix}`). -/
def arStateMatrix {n : Type*} [DecidableEq n] {p : ℕ}
    (S : Matrix n (Fin p × n) ℝ) : Matrix (Fin p × n) (Fin p × n) ℝ :=
  Matrix.of fun ji ki' ↦
    if (ji.1 : ℕ) = 0 then S ji.2 ki'
    else if (ki'.1 : ℕ) + 1 = (ji.1 : ℕ) ∧ ji.2 = ki'.2 then 1 else 0

/-- Definitional unfolding of `arStateMatrix`. -/
theorem arStateMatrix_def {n : Type*} [DecidableEq n] {p : ℕ}
    (S : Matrix n (Fin p × n) ℝ) :
    arStateMatrix S = Matrix.of fun ji ki' ↦
      if (ji.1 : ℕ) = 0 then S ji.2 ki'
      else if (ki'.1 : ℕ) + 1 = (ji.1 : ℕ) ∧ ji.2 = ki'.2 then 1 else 0 := by rfl

@[simp]
lemma arStateMatrix_apply {n : Type*} [DecidableEq n] {p : ℕ}
    (S : Matrix n (Fin p × n) ℝ) (ji ki' : Fin p × n) :
    arStateMatrix S ji ki' =
      if (ji.1 : ℕ) = 0 then S ji.2 ki'
      else if (ki'.1 : ℕ) + 1 = (ji.1 : ℕ) ∧ ji.2 = ki'.2 then 1 else 0 := by rfl

/-- Output selection matrix $\mathcal{B} = [I_n, 0, \dots, 0]^\top \in
\mathbb{R}^{(p \times n) \times n}$ (`\eqref{eq:exosystem_state_matrix}`). -/
def arOutputMatrix (p : ℕ) (n : Type*) [DecidableEq n] : Matrix (Fin p × n) n ℝ :=
  Matrix.of fun ji i' ↦ if (ji.1 : ℕ) = 0 ∧ ji.2 = i' then 1 else 0

/-- Definitional unfolding of `arOutputMatrix`. -/
theorem arOutputMatrix_def (p : ℕ) (n : Type*) [DecidableEq n] :
    arOutputMatrix p n = Matrix.of fun ji i' ↦ if (ji.1 : ℕ) = 0 ∧ ji.2 = i' then 1 else 0 := by rfl

@[simp]
lemma arOutputMatrix_apply (p : ℕ) {n : Type*} [DecidableEq n] (ji : Fin p × n) (i' : n) :
    arOutputMatrix p n ji i' = if (ji.1 : ℕ) = 0 ∧ ji.2 = i' then 1 else 0 := by rfl

/-- Multi-step state transition matrix $\Phi_{t+k|t} = \mathcal{A}_{t+k} \cdots \mathcal{A}_{t+1}$
with $\Phi_{t|t} = I_{np}$, indexed by base integer step `t : ℤ` and horizon `k : ℕ`. -/
def arTransition {n : Type*} [Fintype n] [DecidableEq n] (p : ℕ)
    (S : ℕ → Matrix n (Fin p × n) ℝ) (t : ℤ) : ℕ → Matrix (Fin p × n) (Fin p × n) ℝ
  | 0 => 1
  | k + 1 => arStateMatrix (S (t + (k : ℤ) + 1).toNat) * arTransition p S t k

@[simp]
lemma arTransition_zero {n : Type*} [Fintype n] [DecidableEq n] (p : ℕ)
    (S : ℕ → Matrix n (Fin p × n) ℝ) (t : ℤ) :
    arTransition p S t 0 = 1 := by rfl

@[simp]
lemma arTransition_succ {n : Type*} [Fintype n] [DecidableEq n] (p : ℕ)
    (S : ℕ → Matrix n (Fin p × n) ℝ) (t : ℤ) (k : ℕ) :
    arTransition p S t (k + 1) =
      arStateMatrix (S (t + (k : ℤ) + 1).toNat) * arTransition p S t k := by rfl

/-- $k$-step ahead dynamics matrix $S_{t+k|t} = \mathcal{B}^\top \Phi_{t+k|t}$
(`\eqref{eq:exosystem_multi_step}`, `proofs.tex:104`). -/
def multiStepMatrix {n : Type*} [Fintype n] [DecidableEq n] (p : ℕ)
    (S : ℕ → Matrix n (Fin p × n) ℝ) (t : ℤ) (k : ℕ) : Matrix n (Fin p × n) ℝ :=
  (arOutputMatrix p n)ᵀ * arTransition p S t k

/-- Definitional unfolding of `multiStepMatrix`. -/
theorem multiStepMatrix_def {n : Type*} [Fintype n] [DecidableEq n] (p : ℕ)
    (S : ℕ → Matrix n (Fin p × n) ℝ) (t : ℤ) (k : ℕ) :
    multiStepMatrix p S t k = (arOutputMatrix p n)ᵀ * arTransition p S t k := by rfl

/-- Augmented regressor $\tilde{z}_t = [z_t^\top, 1]^\top$ for ARX target models
$r_{t+1} = S_{t+1} z_t + v_{t+1}$ (`formulation.tex:9`, `proofs.tex:24`). -/
def arxRegressor {α : Type*} (z : α → ℝ) : α ⊕ Unit → ℝ :=
  Sum.elim z (fun _ ↦ 1)

/-- Definitional unfolding of `arxRegressor`. -/
theorem arxRegressor_def {α : Type*} (z : α → ℝ) :
    arxRegressor z = Sum.elim z (fun _ ↦ 1) := by rfl

@[simp]
lemma arxRegressor_inl {α : Type*} (z : α → ℝ) (a : α) :
    arxRegressor z (Sum.inl a) = z a := by rfl

@[simp]
lemma arxRegressor_inr {α : Type*} (z : α → ℝ) (u : Unit) :
    arxRegressor z (Sum.inr u) = 1 := by rfl

/-- Augmented dynamics matrix $\tilde{S}_t = [S_t \;\; v_t]$ for ARX target models
(`formulation.tex:9`, `proofs.tex:28`). -/
def arxMatrix {n α : Type*} (S : Matrix n α ℝ) (v : n → ℝ) : Matrix n (α ⊕ Unit) ℝ :=
  Matrix.of fun i s ↦ Sum.elim (S i) (fun _ ↦ v i) s

/-- Definitional unfolding of `arxMatrix`. -/
theorem arxMatrix_def {n α : Type*} (S : Matrix n α ℝ) (v : n → ℝ) :
    arxMatrix S v = Matrix.of fun i s ↦ Sum.elim (S i) (fun _ ↦ v i) s := by rfl

@[simp]
lemma arxMatrix_inl {n α : Type*} (S : Matrix n α ℝ) (v : n → ℝ) (i : n) (a : α) :
    arxMatrix S v i (Sum.inl a) = S i a := by rfl

@[simp]
lemma arxMatrix_inr {n α : Type*} (S : Matrix n α ℝ) (v : n → ℝ) (i : n) (u : Unit) :
    arxMatrix S v i (Sum.inr u) = v i := by rfl

/-- Closed operator-norm ball $\mathcal{S} = \{S \in \mathbb{R}^{n \times pn} : \|S\| \le M\}$. -/
def boundedOpBall {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] (M : ℝ) :
    Set (Matrix α β ℝ) :=
  {S : Matrix α β ℝ | ‖S‖ ≤ M}

/-- Definitional unfolding of `boundedOpBall`. -/
theorem boundedOpBall_def {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] (M : ℝ) :
    boundedOpBall M = {S : Matrix α β ℝ | ‖S‖ ≤ M} := by rfl

@[simp]
lemma mem_boundedOpBall_iff {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    {M : ℝ} {S : Matrix α β ℝ} :
    S ∈ boundedOpBall M ↔ ‖S‖ ≤ M := Iff.rfl

/-- Bounded target assumption (`\label{assumption:boundedness}` extended to the observed initial
memory window `-p ≤ t ≤ T` used by $z_{-1}, \dots, z_T$): $0 \le D_r$ and $\|r_t\| \le D_r$ for
all `-p ≤ t ≤ T`. -/
def HasBoundedTarget {n : Type*} [Fintype n] (D_r : ℝ) (p T : ℕ) (r : ℤ → n → ℝ) : Prop :=
  0 ≤ D_r ∧ ∀ t : ℤ, -(p : ℤ) ≤ t → t ≤ (T : ℤ) → euclidNorm (r t) ≤ D_r

/-- Definitional unfolding of `HasBoundedTarget`. -/
theorem hasBoundedTarget_def {n : Type*} [Fintype n] (D_r : ℝ) (p T : ℕ) (r : ℤ → n → ℝ) :
    HasBoundedTarget D_r p T r =
      (0 ≤ D_r ∧ ∀ t : ℤ, -(p : ℤ) ≤ t → t ≤ (T : ℤ) → euclidNorm (r t) ≤ D_r) := by rfl

@[simp]
lemma hasBoundedTarget_iff {n : Type*} [Fintype n] {D_r : ℝ} {p T : ℕ} {r : ℤ → n → ℝ} :
    HasBoundedTarget D_r p T r ↔
      0 ≤ D_r ∧ ∀ t : ℤ, -(p : ℤ) ≤ t → t ≤ (T : ℤ) → euclidNorm (r t) ≤ D_r := Iff.rfl

/-- Multi-step ahead uniform stability assumption, covering both
$S_{t+k|t} \in \mathcal{S}$ for $0 \le t \le T$, $1 \le k \le T - t$ and $S_{t|-1}$ ($t = -1$,
$1 \le k \le T + 1$) used at step $t = k - 1$ of Algorithm 1. -/
def HasBoundedMultiStep {n : Type*} [Fintype n] [DecidableEq n] (p : ℕ) (M : ℝ) (T : ℕ)
    (S : ℕ → Matrix n (Fin p × n) ℝ) : Prop :=
  0 ≤ M ∧ ∀ t : ℤ, -1 ≤ t → t ≤ (T : ℤ) → ∀ k : ℕ, 1 ≤ k → t + (k : ℤ) ≤ (T : ℤ) →
    multiStepMatrix p S t k ∈ boundedOpBall M

/-- Definitional unfolding of `HasBoundedMultiStep`. -/
theorem hasBoundedMultiStep_def {n : Type*} [Fintype n] [DecidableEq n] (p : ℕ) (M : ℝ) (T : ℕ)
    (S : ℕ → Matrix n (Fin p × n) ℝ) :
    HasBoundedMultiStep p M T S =
      (0 ≤ M ∧ ∀ t : ℤ, -1 ≤ t → t ≤ (T : ℤ) → ∀ k : ℕ, 1 ≤ k → t + (k : ℤ) ≤ (T : ℤ) →
        multiStepMatrix p S t k ∈ boundedOpBall M) := by rfl

@[simp]
lemma hasBoundedMultiStep_iff {n : Type*} [Fintype n] [DecidableEq n] {p : ℕ} {M : ℝ} {T : ℕ}
    {S : ℕ → Matrix n (Fin p × n) ℝ} :
    HasBoundedMultiStep p M T S ↔
      0 ≤ M ∧ ∀ t : ℤ, -1 ≤ t → t ≤ (T : ℤ) → ∀ k : ℕ, 1 ≤ k → t + (k : ℤ) ≤ (T : ℤ) →
        multiStepMatrix p S t k ∈ boundedOpBall M := Iff.rfl

end AutoregressiveDefs

/-! ### 4. Finite-Horizon LQT, Optimal Controller, Causal Policies, and Dynamic Regret -/

section LQTAndPolicies

/-- Finite-horizon Linear Quadratic Tracking (LQT) cumulative cost (`\eqref{eq:LQT}`):
$J_T(u_{0:T-1}; \mathbf{r}) = \sum_{t=0}^{T-1} (\|x_t - r_t\|_Q^2 + \|u_t\|_R^2) +
\|x_T - r_T\|_{Q_T}^2$ along $x_{t+1} = A x_t + B u_t$. -/
def lqtCost {n m : Type*} [Fintype n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (Q_T : Matrix n n ℝ) (T : ℕ) (x₀ : n → ℝ) (r : ℤ → n → ℝ) (u : ℕ → m → ℝ) : ℝ :=
  let x := Matrix.controlTrajectory A B x₀ u
  (∑ t ∈ Finset.range T,
      (quadForm Q (x t - r (t : ℤ)) + quadForm R (u t))) +
    quadForm Q_T (x T - r (T : ℤ))

/-- Definitional unfolding of `lqtCost`. -/
theorem lqtCost_def {n m : Type*} [Fintype n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (Q_T : Matrix n n ℝ) (T : ℕ) (x₀ : n → ℝ) (r : ℤ → n → ℝ) (u : ℕ → m → ℝ) :
    lqtCost A B Q R Q_T T x₀ r u =
      (∑ t ∈ Finset.range T,
        (quadForm Q (Matrix.controlTrajectory A B x₀ u t - r (t : ℤ)) + quadForm R (u t))) +
      quadForm Q_T (Matrix.controlTrajectory A B x₀ u T - r (T : ℤ)) := by rfl

/-- Well-posed LQT standing assumption: $(A, B)$ is stabilizable and
$Q$, $R$ are symmetric positive definite. -/
def IsWellPosedLQT {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ) : Prop :=
  Matrix.IsStabilizable A B ∧ Q.PosDef ∧ R.PosDef

/-- Definitional unfolding of `IsWellPosedLQT`. -/
theorem isWellPosedLQT_def {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ) :
    IsWellPosedLQT A B Q R = (Matrix.IsStabilizable A B ∧ Q.PosDef ∧ R.PosDef) := by rfl

@[simp]
lemma isWellPosedLQT_iff {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ} :
    IsWellPosedLQT A B Q R ↔ Matrix.IsStabilizable A B ∧ Q.PosDef ∧ R.PosDef := Iff.rfl

/-- Relaxed well-posed LQT assumption (`extra_information.tex:85-89`): $(A, B)$ is stabilizable,
$(Q, A)$ is detectable (`Matrix.IsDetectable A Q`), $Q$ is positive semidefinite, and $R$ is
symmetric positive definite. -/
def IsRelaxedWellPosedLQT {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ) : Prop :=
  Matrix.IsStabilizable A B ∧ Matrix.IsDetectable A Q ∧ Q.PosSemidef ∧ R.PosDef

/-- Definitional unfolding of `IsRelaxedWellPosedLQT`. -/
theorem isRelaxedWellPosedLQT_def {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ) :
    IsRelaxedWellPosedLQT A B Q R =
      (Matrix.IsStabilizable A B ∧ Matrix.IsDetectable A Q ∧ Q.PosSemidef ∧ R.PosDef) := by rfl

@[simp]
lemma isRelaxedWellPosedLQT_iff {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ} :
    IsRelaxedWellPosedLQT A B Q R ↔
      Matrix.IsStabilizable A B ∧ Matrix.IsDetectable A Q ∧ Q.PosSemidef ∧ R.PosDef := Iff.rfl

/-- Feedforward gain matrix $K_t = (R + B^\top X B)^{-1} B^\top ((A - B K)^\top)^t X$
(`\eqref{eq:Kd}`), where $K = (R + B^\top X B)^{-1} B^\top X A$ (`Matrix.lqrGain A B R X`). -/
def lqtFeedforwardGain {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R : Matrix m m ℝ) (X : Matrix n n ℝ)
    (t : ℕ) : Matrix m n ℝ :=
  let K := Matrix.lqrGain A B R X
  (Matrix.lqrControlHessian B R X)⁻¹ * Bᵀ * ((A - B * K)ᵀ ^ t) * X

/-- Definitional unfolding of `lqtFeedforwardGain`. -/
theorem lqtFeedforwardGain_def {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R : Matrix m m ℝ) (X : Matrix n n ℝ) (t : ℕ) :
    lqtFeedforwardGain A B R X t =
      (Matrix.lqrControlHessian B R X)⁻¹ * Bᵀ *
        ((A - B * Matrix.lqrGain A B R X)ᵀ ^ t) * X := by rfl

/-- Optimal non-causal feedforward term
$q_t(r_{t:T}) = \sum_{i=t}^{T-1} K_{i-t} (A r_i - r_{i+1})$ (`\eqref{eq:optimal action}`). -/
def optimalFeedforward {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R : Matrix m m ℝ) (X : Matrix n n ℝ)
    (T : ℕ) (r : ℤ → n → ℝ) (t : ℕ) : m → ℝ :=
  ∑ i ∈ Finset.Ico t T,
    lqtFeedforwardGain A B R X (i - t) *ᵥ (A *ᵥ r (i : ℤ) - r ((i : ℤ) + 1))

/-- Definitional unfolding of `optimalFeedforward`. -/
theorem optimalFeedforward_def {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R : Matrix m m ℝ) (X : Matrix n n ℝ)
    (T : ℕ) (r : ℤ → n → ℝ) (t : ℕ) :
    optimalFeedforward A B R X T r t =
      ∑ i ∈ Finset.Ico t T,
        lqtFeedforwardGain A B R X (i - t) *ᵥ (A *ᵥ r (i : ℤ) - r ((i : ℤ) + 1)) := by rfl

/-- Optimal non-causal state-feedback + feedforward control law
$u_t^*(x_t) = -K (x_t - r_t) - q_t(r_{t:T})$ (`\eqref{eq:optimal action}`). -/
def optimalLQTAction {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R : Matrix m m ℝ) (X : Matrix n n ℝ)
    (T : ℕ) (r : ℤ → n → ℝ) (t : ℕ) (x_t : n → ℝ) : m → ℝ :=
  -(Matrix.lqrGain A B R X *ᵥ (x_t - r (t : ℤ))) - optimalFeedforward A B R X T r t

/-- Definitional unfolding of `optimalLQTAction`. -/
theorem optimalLQTAction_def {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R : Matrix m m ℝ) (X : Matrix n n ℝ)
    (T : ℕ) (r : ℤ → n → ℝ) (t : ℕ) (x_t : n → ℝ) :
    optimalLQTAction A B R X T r t x_t =
      -(Matrix.lqrGain A B R X *ᵥ (x_t - r (t : ℤ))) - optimalFeedforward A B R X T r t := by rfl

/-- Closed-loop state rollout $x_t$ generated by feedback law `act : ℕ → (n → ℝ) → (m → ℝ)`. -/
def closedLoopState {n m : Type*} [Fintype n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x₀ : n → ℝ)
    (act : ℕ → (n → ℝ) → (m → ℝ)) : ℕ → n → ℝ
  | 0 => x₀
  | t + 1 =>
    let xt := closedLoopState A B x₀ act t
    A *ᵥ xt + B *ᵥ act t xt

@[simp]
lemma closedLoopState_zero {n m : Type*} [Fintype n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x₀ : n → ℝ) (act : ℕ → (n → ℝ) → (m → ℝ)) :
    closedLoopState A B x₀ act 0 = x₀ := by rfl

@[simp]
lemma closedLoopState_succ {n m : Type*} [Fintype n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x₀ : n → ℝ) (act : ℕ → (n → ℝ) → (m → ℝ)) (t : ℕ) :
    closedLoopState A B x₀ act (t + 1) =
      A *ᵥ closedLoopState A B x₀ act t + B *ᵥ act t (closedLoopState A B x₀ act t) := by rfl

/-- Open-loop control sequence $u_t = \mathrm{act}_t(x_t)$ induced by state-feedback law `act`. -/
def closedLoopControl {n m : Type*} [Fintype n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x₀ : n → ℝ)
    (act : ℕ → (n → ℝ) → (m → ℝ)) (t : ℕ) : m → ℝ :=
  act t (closedLoopState A B x₀ act t)

/-- Definitional unfolding of `closedLoopControl`. -/
theorem closedLoopControl_def {n m : Type*} [Fintype n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x₀ : n → ℝ)
    (act : ℕ → (n → ℝ) → (m → ℝ)) (t : ℕ) :
    closedLoopControl A B x₀ act t = act t (closedLoopState A B x₀ act t) := by rfl

@[simp]
lemma closedLoopControl_apply {n m : Type*} [Fintype n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x₀ : n → ℝ)
    (act : ℕ → (n → ℝ) → (m → ℝ)) (t : ℕ) :
    closedLoopControl A B x₀ act t = act t (closedLoopState A B x₀ act t) := by rfl

/-- A **causal online tracking policy** (`formulation.tex:48-51`): at each step $t \in \mathbb{N}$,
maps the current state $x_t$ and the target trajectory $r$ to an action $u_t^\pi$, subject to
causality (dependence only on $r_s$ for $s \le t$). -/
@[ext]
structure CausalPolicy (n m : Type*) where
  /-- Action map $(r, t, x_t) \mapsto u_t^\pi$. -/
  act : (ℤ → n → ℝ) → ℕ → (n → ℝ) → (m → ℝ)
  /-- Causality: at time $t$, `act` depends on `r` only through $\{s \in \mathbb{Z} : s \le t\}$. -/
  causal : ∀ ⦃r₁ r₂ : ℤ → n → ℝ⦄ ⦃t : ℕ⦄,
    (∀ s : ℤ, s ≤ (t : ℤ) → r₁ s = r₂ s) → ∀ x : n → ℝ, act r₁ t x = act r₂ t x

/-- Optimal closed-loop control sequence $u^*_{0:T-1}$ generated by `optimalLQTAction`. -/
def optimalControlSeq {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R : Matrix m m ℝ) (X : Matrix n n ℝ)
    (T : ℕ) (x₀ : n → ℝ) (r : ℤ → n → ℝ) : ℕ → m → ℝ :=
  closedLoopControl A B x₀ (optimalLQTAction A B R X T r)

/-- Definitional unfolding of `optimalControlSeq`. -/
theorem optimalControlSeq_def {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R : Matrix m m ℝ) (X : Matrix n n ℝ)
    (T : ℕ) (x₀ : n → ℝ) (r : ℤ → n → ℝ) :
    optimalControlSeq A B R X T x₀ r =
      closedLoopControl A B x₀ (optimalLQTAction A B R X T r) := by rfl

/-- Closed-loop control sequence $u^\pi_{0:T-1}$ generated by a causal policy `π`. -/
def policyControlSeq {n m : Type*} [Fintype n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x₀ : n → ℝ) (r : ℤ → n → ℝ)
    (π : CausalPolicy n m) : ℕ → m → ℝ :=
  closedLoopControl A B x₀ (π.act r)

/-- Definitional unfolding of `policyControlSeq`. -/
theorem policyControlSeq_def {n m : Type*} [Fintype n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x₀ : n → ℝ) (r : ℤ → n → ℝ)
    (π : CausalPolicy n m) :
    policyControlSeq A B x₀ r π = closedLoopControl A B x₀ (π.act r) := by rfl

/-- Dynamic regret $\mathcal{R}(\pi) = J_T(u^\pi; \mathbf{r}) - J_T(u^*; \mathbf{r})$ comparing a
causal policy $\pi$ against the hindsight-optimal non-causal LQT controller (`formulation.tex:55`,
with terminal cost $Q_T = X$). -/
def dynamicRegret {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (X : Matrix n n ℝ) (T : ℕ) (x₀ : n → ℝ) (r : ℤ → n → ℝ) (π : CausalPolicy n m) : ℝ :=
  lqtCost A B Q R X T x₀ r (policyControlSeq A B x₀ r π) -
    lqtCost A B Q R X T x₀ r (optimalControlSeq A B R X T x₀ r)

/-- Definitional unfolding of `dynamicRegret`. -/
theorem dynamicRegret_def {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (X : Matrix n n ℝ) (T : ℕ) (x₀ : n → ℝ) (r : ℤ → n → ℝ) (π : CausalPolicy n m) :
    dynamicRegret A B Q R X T x₀ r π =
      lqtCost A B Q R X T x₀ r (policyControlSeq A B x₀ r π) -
        lqtCost A B Q R X T x₀ r (optimalControlSeq A B R X T x₀ r) := by rfl

end LQTAndPolicies

end Papers.arxiv_2402_10036

end
