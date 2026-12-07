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

public import Papers.arxiv_2402_10036.Defs

/-!
# RLS & PLOT Algorithms, Path Lengths, and Regret Constants (`arXiv:2402.10036v1`, Sections 3–4)

Formalization of the learning and receding-horizon control algorithms and explicit dynamic-regret
constants of `arXiv:2402.10036v1`:

1. **One-step Recursive Least Squares (Algorithm 3)**: design/information matrix `rlsOneStepCov`,
   projected estimator `rlsOneStepEst`, and comparator-relative dynamic regret `rlsOneStepRegret`.
2. **Delayed-feedback $k$-step ahead RLS (Algorithm 1)**: $k$ non-overlapping interleaved learners
   (`learnerTarget`, `learnerRegressor`, `rlsLearnerCov`, `rlsLearnerEst`), multi-step dispatch
   (`rlsMultiCov`, `rlsMultiEst`), and multi-step prediction error/regret (`rlsMultiPredError`,
   `rlsMultiComparatorRegret`).
3. **Predictive Linear Online Tracking (PLOT, Algorithm 2)**: certainty-equivalent target
   predictions `plotPredictedTarget`, truncated receding-horizon feedforward `truncatedFeedforward`
   / `plotFeedforward`, truncation residual `truncationResidual`, and the strictly causal online
   policy `plotPolicy`.
4. **Total-variation path lengths and explicit system constants**: `dynamicsPathLength` ($V_T$),
   `targetPathLength` ($L_T$), `multiStepPathLengthOp` ($V_T^k$), `multiStepPathLengthFrob`
   ($V_{T,F}^k$), `propRho`, `propC0`, `effectiveHorizon` ($\tilde{W}$), `rlsBeta1`–`rlsBeta4`
   (`rlsBeta4Repaired`), and `plotAlpha1`–`plotAlpha5` (`plotAlpha2Repaired`, `plotAlpha5Repaired`).

## Main declarations

- `Papers.arxiv_2402_10036.rlsOneStepCov`, `Papers.arxiv_2402_10036.rlsOneStepEst`,
  `Papers.arxiv_2402_10036.rlsOneStepRegret`.
- `Papers.arxiv_2402_10036.rlsLearnerCov`, `Papers.arxiv_2402_10036.rlsLearnerEst`,
  `Papers.arxiv_2402_10036.rlsMultiCov`, `Papers.arxiv_2402_10036.rlsMultiEst`,
  `Papers.arxiv_2402_10036.rlsMultiPredError`,
  `Papers.arxiv_2402_10036.rlsMultiComparatorRegret`.
- `Papers.arxiv_2402_10036.plotPredictedTarget`, `Papers.arxiv_2402_10036.truncatedFeedforward`,
  `Papers.arxiv_2402_10036.plotFeedforward`, `Papers.arxiv_2402_10036.truncationResidual`,
  `Papers.arxiv_2402_10036.plotPolicy`.
- `Papers.arxiv_2402_10036.dynamicsPathLength`, `Papers.arxiv_2402_10036.targetPathLength`,
  `Papers.arxiv_2402_10036.multiStepPathLengthOp`,
  `Papers.arxiv_2402_10036.multiStepPathLengthFrob`, `Papers.arxiv_2402_10036.propRho`,
  `Papers.arxiv_2402_10036.propC0`, `Papers.arxiv_2402_10036.effectiveHorizon`,
  `Papers.arxiv_2402_10036.rlsBeta1`, `Papers.arxiv_2402_10036.plotAlpha1`.

## Source correspondence

- `arXiv:2402.10036v1`, Sections 3–4 and Appendices D–E (`sections/algorithm.tex`,
  `sections/regret_analysis.tex`, `sections/appendices/proofs.tex`): `\label{alg:RLS}`,
  `\eqref{eq:mpc formulation}`, `\eqref{eq:mpc action}`,
  `\eqref{eq:path_length_dynamics}`, `\eqref{app_eq:betas}`,
  `\eqref{eq:alpha_coeffs}`.

## Formalization Notes

See `README.md#formalization-notes` for full details on both the paper's literal constants
(`rlsBeta4`, `plotAlpha2`, `plotAlpha5`) and their repaired counterparts (`rlsBeta4Repaired`,
`plotAlpha2Repaired`, `plotAlpha5Repaired`), as well as the corner-step summation bound
`min W (T - t)` in `truncatedFeedforward` (`proofs.tex:396, 403`).
-/

public section

noncomputable section

namespace Papers.arxiv_2402_10036

open Matrix

/-! ### 1. Recursive Least Squares (Algorithms 1 & 3) and PLOT Controller (Algorithm 2) -/

section RLSAndPLOT

open scoped Matrix.Norms.L2Operator

private def rlsOneStepCovAux {n : Type*} [Fintype n] [DecidableEq n]
    (γ ε : ℝ) (p : ℕ) (r : ℤ → n → ℝ) : ℕ → Matrix (Fin p × n) (Fin p × n) ℝ
  | 0 => ε • 1
  | t + 1 =>
    let z := arRegressor p r ((t : ℤ) - 1)
    γ • rlsOneStepCovAux γ ε p r t + Matrix.vecMulVec z z

/-- One-step RLS design / information matrix $P_t = \gamma P_{t-1} + z_{t-1} z_{t-1}^\top$ with
$P_{-1} = \varepsilon I_{np}$ (Algorithm 3 `\label{alg:Matrix_RLS}`). -/
def rlsOneStepCov {n : Type*} [Fintype n] [DecidableEq n]
    (γ ε : ℝ) (p : ℕ) (r : ℤ → n → ℝ) (t : ℕ) : Matrix (Fin p × n) (Fin p × n) ℝ :=
  rlsOneStepCovAux γ ε p r (t + 1)

/-- Initial step $P_0 = \gamma \varepsilon I_{np} + z_{-1} z_{-1}^\top$ of `rlsOneStepCov`. -/
@[simp]
theorem rlsOneStepCov_zero {n : Type*} [Fintype n] [DecidableEq n]
    (γ ε : ℝ) (p : ℕ) (r : ℤ → n → ℝ) :
    rlsOneStepCov γ ε p r 0 =
      γ • (ε • (1 : Matrix (Fin p × n) (Fin p × n) ℝ)) +
        Matrix.vecMulVec (arRegressor p r (-1)) (arRegressor p r (-1)) := by rfl

/-- Recursive update $P_{t+1} = \gamma P_t + z_t z_t^\top$ of `rlsOneStepCov`. -/
@[simp]
theorem rlsOneStepCov_succ {n : Type*} [Fintype n] [DecidableEq n]
    (γ ε : ℝ) (p : ℕ) (r : ℤ → n → ℝ) (t : ℕ) :
    rlsOneStepCov γ ε p r (t + 1) =
      γ • rlsOneStepCov γ ε p r t +
        Matrix.vecMulVec (arRegressor p r (t : ℤ)) (arRegressor p r (t : ℤ)) := by
  simp [rlsOneStepCov, rlsOneStepCovAux]

/-- One-step RLS estimator sequence $\hat{S}_t$ (Algorithm 3 `\label{alg:Matrix_RLS}`):
$\hat{S}_0 = S_{\mathrm{init}}$ and $\hat{S}_{t+1} =
\Pi_{\mathcal{S}}^{P_t}(\hat{S}_t + (r_t - \hat{S}_t z_{t-1}) z_{t-1}^\top P_t^{-1})$. -/
def rlsOneStepEst {n : Type*} [Fintype n] [DecidableEq n]
    (γ ε M : ℝ) (p : ℕ) (S_init : Matrix n (Fin p × n) ℝ) (r : ℤ → n → ℝ) :
    ℕ → Matrix n (Fin p × n) ℝ
  | 0 => S_init
  | t + 1 =>
    let S_hat := rlsOneStepEst γ ε M p S_init r t
    let z := arRegressor p r ((t : ℤ) - 1)
    let P := rlsOneStepCov γ ε p r t
    let S_star := S_hat + Matrix.vecMulVec (r (t : ℤ) - S_hat *ᵥ z) z * P⁻¹
    weightedFrobProj P (boundedOpBall M) S_star

@[simp]
lemma rlsOneStepEst_zero {n : Type*} [Fintype n] [DecidableEq n]
    (γ ε M : ℝ) (p : ℕ) (S_init : Matrix n (Fin p × n) ℝ) (r : ℤ → n → ℝ) :
    rlsOneStepEst γ ε M p S_init r 0 = S_init := by rfl

@[simp]
lemma rlsOneStepEst_succ {n : Type*} [Fintype n] [DecidableEq n]
    (γ ε M : ℝ) (p : ℕ) (S_init : Matrix n (Fin p × n) ℝ) (r : ℤ → n → ℝ) (t : ℕ) :
    rlsOneStepEst γ ε M p S_init r (t + 1) =
      let S_hat := rlsOneStepEst γ ε M p S_init r t
      let z := arRegressor p r ((t : ℤ) - 1)
      let P := rlsOneStepCov γ ε p r t
      weightedFrobProj P (boundedOpBall M)
        (S_hat + Matrix.vecMulVec (r (t : ℤ) - S_hat *ᵥ z) z * P⁻¹) := by rfl

/-- One-step prediction dynamic regret (`\eqref{app_eq:prediction_regret_k_1}`):
$\mathcal{R}_{\mathrm{pred}}^{(1)}(S_{0:T}) = \frac{1}{2} \sum_{t=0}^T \|\hat{S}_t z_{t-1} - r_t\|^2
- \frac{1}{2} \sum_{t=0}^T \|S_t z_{t-1} - r_t\|^2$. -/
def rlsOneStepRegret {n : Type*} [Fintype n] [DecidableEq n]
    (γ ε M : ℝ) (p T : ℕ) (S_init : Matrix n (Fin p × n) ℝ)
    (r : ℤ → n → ℝ) (S : ℕ → Matrix n (Fin p × n) ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ t ∈ Finset.range (T + 1),
      euclidNorm
        (rlsOneStepEst γ ε M p S_init r t *ᵥ arRegressor p r ((t : ℤ) - 1) - r (t : ℤ)) ^ 2 -
    (1 / 2 : ℝ) * ∑ t ∈ Finset.range (T + 1),
      euclidNorm (S t *ᵥ arRegressor p r ((t : ℤ) - 1) - r (t : ℤ)) ^ 2

/-- Definitional unfolding of `rlsOneStepRegret`. -/
theorem rlsOneStepRegret_def {n : Type*} [Fintype n] [DecidableEq n]
    (γ ε M : ℝ) (p T : ℕ) (S_init : Matrix n (Fin p × n) ℝ)
    (r : ℤ → n → ℝ) (S : ℕ → Matrix n (Fin p × n) ℝ) :
    rlsOneStepRegret γ ε M p T S_init r S =
      (1 / 2 : ℝ) * ∑ t ∈ Finset.range (T + 1),
          euclidNorm
            (rlsOneStepEst γ ε M p S_init r t *ᵥ arRegressor p r ((t : ℤ) - 1) - r (t : ℤ)) ^ 2 -
        (1 / 2 : ℝ) * ∑ t ∈ Finset.range (T + 1),
          euclidNorm (S t *ᵥ arRegressor p r ((t : ℤ) - 1) - r (t : ℤ)) ^ 2 := by rfl

/-- Subsampled target sequence $r^{(k,i)}_\tau = r_{(\tau+1)k + i - 1}$ seen by learner
`i ∈ Fin k` of the $k$-step ahead predictor (`proofs.tex:332`). -/
def learnerTarget {n : Type*} {k : ℕ} (i : Fin k) (r : ℤ → n → ℝ) (τ : ℕ) : n → ℝ :=
  r (((τ + 1) * k + (i : ℕ) : ℕ) - 1 : ℤ)

/-- Definitional unfolding of `learnerTarget`. -/
theorem learnerTarget_def {n : Type*} {k : ℕ} (i : Fin k) (r : ℤ → n → ℝ) (τ : ℕ) :
    learnerTarget i r τ = r (((τ + 1) * k + (i : ℕ) : ℕ) - 1 : ℤ) := by rfl

/-- Subsampled regressor $z^{(k,i)}_{\tau - 1} = z_{\tau k + i - 1}$ seen by learner `i ∈ Fin k`
at local step $\tau$ (`proofs.tex:332`). -/
def learnerRegressor {n : Type*} (p : ℕ) {k : ℕ} (i : Fin k)
    (r : ℤ → n → ℝ) (τ : ℕ) : Fin p × n → ℝ :=
  arRegressor p r (((τ * k + (i : ℕ) : ℕ) : ℤ) - 1)

/-- Definitional unfolding of `learnerRegressor`. -/
theorem learnerRegressor_def {n : Type*} (p : ℕ) {k : ℕ} (i : Fin k)
    (r : ℤ → n → ℝ) (τ : ℕ) :
    learnerRegressor p i r τ = arRegressor p r (((τ * k + (i : ℕ) : ℕ) : ℤ) - 1) := by rfl

private def rlsLearnerCovAux {n : Type*} [Fintype n] [DecidableEq n]
    (γ ε : ℝ) (p : ℕ) {k : ℕ} (i : Fin k) (r : ℤ → n → ℝ) :
    ℕ → Matrix (Fin p × n) (Fin p × n) ℝ
  | 0 => ε • 1
  | τ + 1 =>
    let z := learnerRegressor p i r τ
    γ • rlsLearnerCovAux γ ε p i r τ + Matrix.vecMulVec z z

/-- Design matrix $P^{(k,i)}_\tau$ of learner `i ∈ Fin k` at local step $\tau$ (Algorithm 1
`\label{code:RLSupdateP}`). -/
def rlsLearnerCov {n : Type*} [Fintype n] [DecidableEq n]
    (γ ε : ℝ) (p : ℕ) {k : ℕ} (i : Fin k) (r : ℤ → n → ℝ) (τ : ℕ) :
    Matrix (Fin p × n) (Fin p × n) ℝ :=
  rlsLearnerCovAux γ ε p i r (τ + 1)

@[simp]
lemma rlsLearnerCov_zero {n : Type*} [Fintype n] [DecidableEq n]
    (γ ε : ℝ) (p : ℕ) {k : ℕ} (i : Fin k) (r : ℤ → n → ℝ) :
    rlsLearnerCov γ ε p i r 0 =
      γ • (ε • (1 : Matrix (Fin p × n) (Fin p × n) ℝ)) +
        Matrix.vecMulVec (learnerRegressor p i r 0) (learnerRegressor p i r 0) := by rfl

@[simp]
lemma rlsLearnerCov_succ {n : Type*} [Fintype n] [DecidableEq n]
    (γ ε : ℝ) (p : ℕ) {k : ℕ} (i : Fin k) (r : ℤ → n → ℝ) (τ : ℕ) :
    rlsLearnerCov γ ε p i r (τ + 1) =
      γ • rlsLearnerCov γ ε p i r τ +
        Matrix.vecMulVec (learnerRegressor p i r (τ + 1)) (learnerRegressor p i r (τ + 1)) := by rfl

/-- Estimator $\hat{S}^{(k,i)}_\tau$ of learner `i ∈ Fin k` at local step $\tau$ (Algorithm 1
`\label{code:RLSupdate}`). -/
def rlsLearnerEst {n : Type*} [Fintype n] [DecidableEq n]
    (γ ε M : ℝ) (p : ℕ) {k : ℕ} (i : Fin k)
    (S_init : Fin k → Matrix n (Fin p × n) ℝ) (r : ℤ → n → ℝ) :
    ℕ → Matrix n (Fin p × n) ℝ
  | 0 => S_init i
  | τ + 1 =>
    let S_hat := rlsLearnerEst γ ε M p i S_init r τ
    let z := learnerRegressor p i r τ
    let P := rlsLearnerCov γ ε p i r τ
    let S_star := S_hat + Matrix.vecMulVec (learnerTarget i r τ - S_hat *ᵥ z) z * P⁻¹
    weightedFrobProj P (boundedOpBall M) S_star

@[simp]
lemma rlsLearnerEst_zero {n : Type*} [Fintype n] [DecidableEq n]
    (γ ε M : ℝ) (p : ℕ) {k : ℕ} (i : Fin k)
    (S_init : Fin k → Matrix n (Fin p × n) ℝ) (r : ℤ → n → ℝ) :
    rlsLearnerEst γ ε M p i S_init r 0 = S_init i := by rfl

@[simp]
lemma rlsLearnerEst_succ {n : Type*} [Fintype n] [DecidableEq n]
    (γ ε M : ℝ) (p : ℕ) {k : ℕ} (i : Fin k)
    (S_init : Fin k → Matrix n (Fin p × n) ℝ) (r : ℤ → n → ℝ) (τ : ℕ) :
    rlsLearnerEst γ ε M p i S_init r (τ + 1) =
      let S_hat := rlsLearnerEst γ ε M p i S_init r τ
      let z := learnerRegressor p i r τ
      let P := rlsLearnerCov γ ε p i r τ
      weightedFrobProj P (boundedOpBall M)
        (S_hat + Matrix.vecMulVec (learnerTarget i r τ - S_hat *ᵥ z) z * P⁻¹) := by rfl

/-- Design matrix $P_{t | t - k}$ at target step $t = k - 1 + s$ ($s \in \mathbb{N}$) in
Algorithm 1, dispatching to active learner $i = s \bmod k$ at local step $\tau = s / k$. -/
def rlsMultiCov {n : Type*} [Fintype n] [DecidableEq n]
    (γ ε : ℝ) (p k : ℕ) (hk : 0 < k) (r : ℤ → n → ℝ) (s : ℕ) :
    Matrix (Fin p × n) (Fin p × n) ℝ :=
  rlsLearnerCov γ ε p ⟨s % k, Nat.mod_lt s hk⟩ r (s / k)

/-- Definitional unfolding of `rlsMultiCov`. -/
theorem rlsMultiCov_def {n : Type*} [Fintype n] [DecidableEq n]
    (γ ε : ℝ) (p k : ℕ) (hk : 0 < k) (r : ℤ → n → ℝ) (s : ℕ) :
    rlsMultiCov γ ε p k hk r s =
      rlsLearnerCov γ ε p ⟨s % k, Nat.mod_lt s hk⟩ r (s / k) := by rfl

/-- Multi-step RLS estimator $\hat{S}_{t | t - k}$ at target step $t = k - 1 + s$
($s \in \mathbb{N}$, so $\hat{S}_{t+k|t}$ at control step $t \ge 0$ corresponds to $s = t + 1$) in
Algorithm 1. -/
def rlsMultiEst {n : Type*} [Fintype n] [DecidableEq n]
    (γ ε M : ℝ) (p k : ℕ) (hk : 0 < k)
    (S_init : Fin k → Matrix n (Fin p × n) ℝ) (r : ℤ → n → ℝ) (s : ℕ) :
    Matrix n (Fin p × n) ℝ :=
  rlsLearnerEst γ ε M p ⟨s % k, Nat.mod_lt s hk⟩ S_init r (s / k)

/-- Definitional unfolding of `rlsMultiEst`. -/
theorem rlsMultiEst_def {n : Type*} [Fintype n] [DecidableEq n]
    (γ ε M : ℝ) (p k : ℕ) (hk : 0 < k)
    (S_init : Fin k → Matrix n (Fin p × n) ℝ) (r : ℤ → n → ℝ) (s : ℕ) :
    rlsMultiEst γ ε M p k hk S_init r s =
      rlsLearnerEst γ ε M p ⟨s % k, Nat.mod_lt s hk⟩ S_init r (s / k) := by rfl

/-- Squared prediction error cumulative loss
$\mathcal{R}_{\mathrm{pred}}^{(k)} = \sum_{t=k-1}^T \|\hat{S}_{t|t-k} z_{t-k} - r_t\|^2$
for $k$-step ahead AR prediction (`regret_analysis.tex:50`). -/
def rlsMultiPredError {n : Type*} [Fintype n] [DecidableEq n]
    (γ ε M : ℝ) (p k : ℕ) (hk : 0 < k) (T : ℕ)
    (S_init : Fin k → Matrix n (Fin p × n) ℝ) (r : ℤ → n → ℝ) : ℝ :=
  ∑ s ∈ Finset.range (T + 2 - k),
    let t : ℤ := ((k - 1 + s : ℕ) : ℤ)
    euclidNorm (rlsMultiEst γ ε M p k hk S_init r s *ᵥ arRegressor p r (t - (k : ℤ)) - r t) ^ 2

/-- Definitional unfolding of `rlsMultiPredError`. -/
theorem rlsMultiPredError_def {n : Type*} [Fintype n] [DecidableEq n]
    (γ ε M : ℝ) (p k : ℕ) (hk : 0 < k) (T : ℕ)
    (S_init : Fin k → Matrix n (Fin p × n) ℝ) (r : ℤ → n → ℝ) :
    rlsMultiPredError γ ε M p k hk T S_init r =
      ∑ s ∈ Finset.range (T + 2 - k),
        let t : ℤ := ((k - 1 + s : ℕ) : ℤ)
        euclidNorm
          (rlsMultiEst γ ε M p k hk S_init r s *ᵥ arRegressor p r (t - (k : ℤ)) - r t) ^ 2 := by rfl

/-- Comparator-relative $\frac{1}{2}$-scaled $k$-step prediction dynamic regret
(`proofs.tex:343, 350`):
$\frac{1}{2} \sum_{t=k-1}^T (\|\hat{S}_{t|t-k} z_{t-k} - r_t\|^2 -
\|S_{t|t-k} z_{t-k} - r_t\|^2)$. -/
def rlsMultiComparatorRegret {n : Type*} [Fintype n] [DecidableEq n]
    (γ ε M : ℝ) (p k : ℕ) (hk : 0 < k) (T : ℕ)
    (S_init : Fin k → Matrix n (Fin p × n) ℝ) (r : ℤ → n → ℝ)
    (S_comp : ℕ → Matrix n (Fin p × n) ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ s ∈ Finset.range (T + 2 - k),
    let t : ℤ := ((k - 1 + s : ℕ) : ℤ)
    (euclidNorm
        (rlsMultiEst γ ε M p k hk S_init r s *ᵥ arRegressor p r (t - (k : ℤ)) - r t) ^ 2 -
      euclidNorm (S_comp s *ᵥ arRegressor p r (t - (k : ℤ)) - r t) ^ 2)

/-- Definitional unfolding of `rlsMultiComparatorRegret`. -/
theorem rlsMultiComparatorRegret_def {n : Type*} [Fintype n] [DecidableEq n]
    (γ ε M : ℝ) (p k : ℕ) (hk : 0 < k) (T : ℕ)
    (S_init : Fin k → Matrix n (Fin p × n) ℝ) (r : ℤ → n → ℝ)
    (S_comp : ℕ → Matrix n (Fin p × n) ℝ) :
    rlsMultiComparatorRegret γ ε M p k hk T S_init r S_comp =
      (1 / 2 : ℝ) * ∑ s ∈ Finset.range (T + 2 - k),
        let t : ℤ := ((k - 1 + s : ℕ) : ℤ)
        (euclidNorm
            (rlsMultiEst γ ε M p k hk S_init r s *ᵥ arRegressor p r (t - (k : ℤ)) - r t) ^ 2 -
          euclidNorm (S_comp s *ᵥ arRegressor p r (t - (k : ℤ)) - r t) ^ 2) := by rfl

/-- Multi-step target state prediction $r_{t+k|t}$ at control step $t \in \mathbb{N}$ for offset
$k \in \mathbb{N}$: equals $r_t$ at $k = 0$, $\hat{S}_{t+k|t} z_t$ for $1 \le k \le W$ with
$t + k \le T$, and $0$ otherwise (Algorithm 2 `\label{alg:mpc}`). -/
def plotPredictedTarget {n : Type*} [Fintype n] [DecidableEq n]
    (γ ε M : ℝ) (p W T : ℕ)
    (S_init : ∀ k : Fin W, Fin (k.1 + 1) → Matrix n (Fin p × n) ℝ)
    (r : ℤ → n → ℝ) (t k : ℕ) : n → ℝ :=
  if hk0 : k = 0 then r (t : ℤ)
  else if hkW : k ≤ W ∧ t + k ≤ T then
    let kFin : Fin W := ⟨k - 1, by omega⟩
    rlsMultiEst γ ε M p (kFin.1 + 1) (Nat.succ_pos _) (S_init kFin) r (t + 1) *ᵥ
      arRegressor p r (t : ℤ)
  else 0

/-- Definitional unfolding of `plotPredictedTarget`. -/
theorem plotPredictedTarget_def {n : Type*} [Fintype n] [DecidableEq n]
    (γ ε M : ℝ) (p W T : ℕ)
    (S_init : ∀ k : Fin W, Fin (k.1 + 1) → Matrix n (Fin p × n) ℝ)
    (r : ℤ → n → ℝ) (t k : ℕ) :
    plotPredictedTarget γ ε M p W T S_init r t k =
      if hk0 : k = 0 then r (t : ℤ)
      else if hkW : k ≤ W ∧ t + k ≤ T then
        let kFin : Fin W := ⟨k - 1, by omega⟩
        rlsMultiEst γ ε M p (kFin.1 + 1) (Nat.succ_pos _) (S_init kFin) r (t + 1) *ᵥ
          arRegressor p r (t : ℤ)
      else 0 := by rfl

/-- Truncated feedforward operator $\hat{q}_t(\tilde{r}) =
\sum_{i=t}^{\min(t+W, T) - 1} K_{i-t} (A \tilde{r}_i - \tilde{r}_{i+1})$ on any local trajectory
`r_loc : ℕ → n → ℝ` (`r_loc j` representing $\tilde{r}_{t+j}$, `proofs.tex:377, 396`). -/
def truncatedFeedforward {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R : Matrix m m ℝ) (X : Matrix n n ℝ)
    (W T t : ℕ) (r_loc : ℕ → n → ℝ) : m → ℝ :=
  ∑ j ∈ Finset.range (min W (T - t)),
    lqtFeedforwardGain A B R X j *ᵥ (A *ᵥ r_loc j - r_loc (j + 1))

/-- Definitional unfolding of `truncatedFeedforward`. -/
theorem truncatedFeedforward_def {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R : Matrix m m ℝ) (X : Matrix n n ℝ)
    (W T t : ℕ) (r_loc : ℕ → n → ℝ) :
    truncatedFeedforward A B R X W T t r_loc =
      ∑ j ∈ Finset.range (min W (T - t)),
        lqtFeedforwardGain A B R X j *ᵥ (A *ᵥ r_loc j - r_loc (j + 1)) := by rfl

/-- PLOT certainty-equivalent feedforward term $\hat{q}_t(r_{t:t+W|t})$ (`proofs.tex:377`). -/
def plotFeedforward {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R : Matrix m m ℝ) (X : Matrix n n ℝ)
    (γ ε M : ℝ) (p W T : ℕ)
    (S_init : ∀ k : Fin W, Fin (k.1 + 1) → Matrix n (Fin p × n) ℝ)
    (r : ℤ → n → ℝ) (t : ℕ) : m → ℝ :=
  truncatedFeedforward A B R X W T t (plotPredictedTarget γ ε M p W T S_init r t)

/-- Definitional unfolding of `plotFeedforward`. -/
theorem plotFeedforward_def {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R : Matrix m m ℝ) (X : Matrix n n ℝ)
    (γ ε M : ℝ) (p W T : ℕ)
    (S_init : ∀ k : Fin W, Fin (k.1 + 1) → Matrix n (Fin p × n) ℝ)
    (r : ℤ → n → ℝ) (t : ℕ) :
    plotFeedforward A B R X γ ε M p W T S_init r t =
      truncatedFeedforward A B R X W T t (plotPredictedTarget γ ε M p W T S_init r t) := by rfl

/-- Residual truncation feedforward term
$\delta_t(r_{t+W:T}) = \sum_{i=t+W}^{T-1} K_{i-t} (A r_i - r_{i+1})$ (`proofs.tex:380, 396`). -/
def truncationResidual {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R : Matrix m m ℝ) (X : Matrix n n ℝ)
    (W T : ℕ) (r : ℤ → n → ℝ) (t : ℕ) : m → ℝ :=
  ∑ i ∈ Finset.Ico (t + W) T,
    lqtFeedforwardGain A B R X (i - t) *ᵥ (A *ᵥ r (i : ℤ) - r ((i : ℤ) + 1))

/-- Definitional unfolding of `truncationResidual`. -/
theorem truncationResidual_def {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R : Matrix m m ℝ) (X : Matrix n n ℝ)
    (W T : ℕ) (r : ℤ → n → ℝ) (t : ℕ) :
    truncationResidual A B R X W T r t =
      ∑ i ∈ Finset.Ico (t + W) T,
        lqtFeedforwardGain A B R X (i - t) *ᵥ (A *ᵥ r (i : ℤ) - r ((i : ℤ) + 1)) := by rfl

private lemma learnerTarget_congr {n : Type*} {k : ℕ} (i : Fin k)
    {r₁ r₂ : ℤ → n → ℝ} {N : ℕ} (hr : ∀ s : ℤ, s ≤ (N : ℤ) → r₁ s = r₂ s)
    {τ : ℕ} (hτ : (τ + 1) * k + (i : ℕ) ≤ N + 1) :
    learnerTarget i r₁ τ = learnerTarget i r₂ τ := by
  apply hr
  omega

private lemma learnerRegressor_congr {n : Type*} (p : ℕ) {k : ℕ} (i : Fin k)
    {r₁ r₂ : ℤ → n → ℝ} {N : ℕ} (hr : ∀ s : ℤ, s ≤ (N : ℤ) → r₁ s = r₂ s)
    {τ : ℕ} (hτ : τ * k + (i : ℕ) ≤ N + 1) :
    learnerRegressor p i r₁ τ = learnerRegressor p i r₂ τ := by
  ext ⟨j, m⟩
  simp only [learnerRegressor_def, arRegressor_apply]
  exact congrFun (hr _ (by omega)) m

private lemma rlsLearnerCovAux_congr {n : Type*} [Fintype n] [DecidableEq n]
    (γ ε : ℝ) (p : ℕ) {k : ℕ} (i : Fin k)
    {r₁ r₂ : ℤ → n → ℝ} {N : ℕ} (hr : ∀ s : ℤ, s ≤ (N : ℤ) → r₁ s = r₂ s) :
    ∀ m : ℕ, (m = 0 ∨ (m - 1) * k + (i : ℕ) ≤ N + 1) →
      rlsLearnerCovAux γ ε p i r₁ m = rlsLearnerCovAux γ ε p i r₂ m
  | 0, _ => rfl
  | τ + 1, hm => by
    have hτ : τ * k + (i : ℕ) ≤ N + 1 := by
      rcases hm with h0 | hle
      · exact absurd h0 (Nat.succ_ne_zero τ)
      · simpa using hle
    have hprev : τ = 0 ∨ (τ - 1) * k + (i : ℕ) ≤ N + 1 := by
      rcases eq_or_ne τ 0 with rfl | hne
      · exact Or.inl rfl
      · right
        have hle : (τ - 1) * k ≤ τ * k := Nat.mul_le_mul_right k (Nat.sub_le τ 1)
        omega
    simp only [rlsLearnerCovAux, learnerRegressor_congr p i hr hτ,
      rlsLearnerCovAux_congr γ ε p i hr τ hprev]

private lemma rlsLearnerEst_congr {n : Type*} [Fintype n] [DecidableEq n]
    (γ ε M : ℝ) (p : ℕ) {k : ℕ} (i : Fin k)
    (S_init : Fin k → Matrix n (Fin p × n) ℝ)
    {r₁ r₂ : ℤ → n → ℝ} {N : ℕ} (hr : ∀ s : ℤ, s ≤ (N : ℤ) → r₁ s = r₂ s) :
    ∀ m : ℕ, m * k + (i : ℕ) ≤ N + 1 →
      rlsLearnerEst γ ε M p i S_init r₁ m = rlsLearnerEst γ ε M p i S_init r₂ m
  | 0, _ => rfl
  | τ + 1, hm => by
    have hprev : τ * k + (i : ℕ) ≤ N + 1 := by
      have hle : τ * k ≤ (τ + 1) * k := Nat.mul_le_mul_right k (Nat.le_succ τ)
      omega
    have hcov : rlsLearnerCov γ ε p i r₁ τ = rlsLearnerCov γ ε p i r₂ τ :=
      rlsLearnerCovAux_congr γ ε p i hr (τ + 1) (Or.inr hprev)
    simp only [rlsLearnerEst, rlsLearnerEst_congr γ ε M p i S_init hr τ hprev,
      learnerRegressor_congr p i hr hprev, learnerTarget_congr i hr hm, hcov]

/-- Causality of `plotPredictedTarget`: at step `t`, all predictions $r_{t+k|t}$ depend on $r$ only
through $\{s \in \mathbb{Z} : s \le t\}$. -/
theorem plotPredictedTarget_congr {n : Type*} [Fintype n] [DecidableEq n]
    (γ ε M : ℝ) (p W T : ℕ)
    (S_init : ∀ k : Fin W, Fin (k.1 + 1) → Matrix n (Fin p × n) ℝ)
    {r₁ r₂ : ℤ → n → ℝ} {t : ℕ}
    (hr : ∀ s : ℤ, s ≤ (t : ℤ) → r₁ s = r₂ s) (k : ℕ) :
    plotPredictedTarget γ ε M p W T S_init r₁ t k =
      plotPredictedTarget γ ε M p W T S_init r₂ t k := by
  unfold plotPredictedTarget
  split_ifs with hk0 hkW
  · exact hr (t : ℤ) le_rfl
  · set kFin : Fin W := ⟨k - 1, by omega⟩
    set kk := kFin.1 + 1
    have hdiv : ((t + 1) / kk) * kk + (t + 1) % kk ≤ t + 1 := by
      rw [Nat.mul_comm, Nat.div_add_mod]
    have hest : rlsMultiEst γ ε M p kk (Nat.succ_pos _) (S_init kFin) r₁ (t + 1) =
        rlsMultiEst γ ε M p kk (Nat.succ_pos _) (S_init kFin) r₂ (t + 1) :=
      rlsLearnerEst_congr γ ε M p ⟨(t + 1) % kk, Nat.mod_lt _ (Nat.succ_pos _)⟩
        (S_init kFin) hr ((t + 1) / kk) hdiv
    have hreg : arRegressor p r₁ (t : ℤ) = arRegressor p r₂ (t : ℤ) := by
      ext ⟨j, m⟩
      simp only [arRegressor_apply]
      exact congrFun (hr _ (by omega)) m
    dsimp only
    rw [hest, hreg]
  · rfl

/-- The **Predictive Linear Online Tracking (PLOT)** causal policy (Algorithm 2 `\label{alg:mpc}`,
`\eqref{eq:mpc action}`): $u_t^\pi(x_t) = -K(x_t - r_t) - \hat{q}_t(r_{t:t+W|t})$. -/
def plotPolicy {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R : Matrix m m ℝ) (X : Matrix n n ℝ)
    (γ ε M : ℝ) (p W T : ℕ)
    (S_init : ∀ k : Fin W, Fin (k.1 + 1) → Matrix n (Fin p × n) ℝ) :
    CausalPolicy n m where
  act r t x_t :=
    -(Matrix.lqrGain A B R X *ᵥ (x_t - r (t : ℤ))) -
      plotFeedforward A B R X γ ε M p W T S_init r t
  causal r₁ r₂ t hr x_t := by
    have hrt : r₁ (t : ℤ) = r₂ (t : ℤ) := hr (t : ℤ) le_rfl
    have hff : plotFeedforward A B R X γ ε M p W T S_init r₁ t =
        plotFeedforward A B R X γ ε M p W T S_init r₂ t := by
      simp only [plotFeedforward_def, truncatedFeedforward_def,
        funext (plotPredictedTarget_congr γ ε M p W T S_init hr)]
    rw [hrt, hff]

@[simp]
lemma plotPolicy_act {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R : Matrix m m ℝ) (X : Matrix n n ℝ)
    (γ ε M : ℝ) (p W T : ℕ)
    (S_init : ∀ k : Fin W, Fin (k.1 + 1) → Matrix n (Fin p × n) ℝ)
    (r : ℤ → n → ℝ) (t : ℕ) (x_t : n → ℝ) :
    (plotPolicy A B R X γ ε M p W T S_init).act r t x_t =
      -(Matrix.lqrGain A B R X *ᵥ (x_t - r (t : ℤ))) -
        plotFeedforward A B R X γ ε M p W T S_init r t := by rfl

end RLSAndPLOT

/-! ### 2. Total Variation Path Lengths and Explicit Regret Constants -/

section ConstantsAndPathLengths

open scoped Matrix.Norms.L2Operator

/-- One-step target dynamics path length (total variation)
$V_T = \sum_{t=0}^{T-1} \|S_{t+1} - S_t\|_F = \sum_{t=1}^T \|S_t - S_{t-1}\|_F$
(`\eqref{eq:path_length_dynamics}`, `proofs.tex:86, 193`). -/
def dynamicsPathLength {α β : Type*} [Fintype α] [Fintype β]
    (T : ℕ) (S : ℕ → Matrix α β ℝ) : ℝ :=
  ∑ t ∈ Finset.range T, frobNorm (S (t + 1) - S t)

/-- Definitional unfolding of `dynamicsPathLength`. -/
theorem dynamicsPathLength_def {α β : Type*} [Fintype α] [Fintype β]
    (T : ℕ) (S : ℕ → Matrix α β ℝ) :
    dynamicsPathLength T S = ∑ t ∈ Finset.range T, frobNorm (S (t + 1) - S t) := by rfl

/-- Target state path length $L_T = \sum_{t=0}^{T-1} \|r_{t+1} - r_t\|$ (`proofs.tex:82`). -/
def targetPathLength {n : Type*} [Fintype n] (T : ℕ) (r : ℤ → n → ℝ) : ℝ :=
  ∑ t ∈ Finset.range T, euclidNorm (r ((t : ℤ) + 1) - r (t : ℤ))

/-- Definitional unfolding of `targetPathLength`. -/
theorem targetPathLength_def {n : Type*} [Fintype n] (T : ℕ) (r : ℤ → n → ℝ) :
    targetPathLength T r = ∑ t ∈ Finset.range T, euclidNorm (r ((t : ℤ) + 1) - r (t : ℤ)) := by rfl

/-- $k$-step ahead dynamics operator-norm path length
$V_T^k = \sum_{t=k}^{T-k} \|S_{t+k|t} - S_{t|t-k}\|$ as defined in `regret_analysis.tex:55` and
`proofs.tex:109`. -/
def multiStepPathLengthOp {n : Type*} [Fintype n] [DecidableEq n] (p k T : ℕ)
    (S : ℕ → Matrix n (Fin p × n) ℝ) : ℝ :=
  if k = 0 ∨ T < 2 * k then 0
  else ∑ t ∈ Finset.Icc k (T - k),
    ‖multiStepMatrix p S (t : ℤ) k - multiStepMatrix p S ((t : ℤ) - (k : ℤ)) k‖

/-- Definitional unfolding of `multiStepPathLengthOp`. -/
theorem multiStepPathLengthOp_def {n : Type*} [Fintype n] [DecidableEq n] (p k T : ℕ)
    (S : ℕ → Matrix n (Fin p × n) ℝ) :
    multiStepPathLengthOp p k T S =
      if k = 0 ∨ T < 2 * k then 0
      else ∑ t ∈ Finset.Icc k (T - k),
        ‖multiStepMatrix p S (t : ℤ) k - multiStepMatrix p S ((t : ℤ) - (k : ℤ)) k‖ := by rfl

/-- Complete $k$-step ahead dynamics Frobenius path length
$V_{T, F}^k = \sum_{t=k-1}^{T-k} \|S_{t+k|t} - S_{t|t-k}\|_F$ summing the Frobenius path lengths of
all $k$ interleaved learners (`proofs.tex:352-356`). -/
def multiStepPathLengthFrob {n : Type*} [Fintype n] [DecidableEq n] (p k T : ℕ)
    (S : ℕ → Matrix n (Fin p × n) ℝ) : ℝ :=
  if k = 0 ∨ T + 1 < 2 * k then 0
  else ∑ s ∈ Finset.range (T + 2 - 2 * k),
    let t : ℤ := ((k - 1 + s : ℕ) : ℤ)
    frobNorm (multiStepMatrix p S t k - multiStepMatrix p S (t - (k : ℤ)) k)

/-- Definitional unfolding of `multiStepPathLengthFrob`. -/
theorem multiStepPathLengthFrob_def {n : Type*} [Fintype n] [DecidableEq n] (p k T : ℕ)
    (S : ℕ → Matrix n (Fin p × n) ℝ) :
    multiStepPathLengthFrob p k T S =
      if k = 0 ∨ T + 1 < 2 * k then 0
      else ∑ s ∈ Finset.range (T + 2 - 2 * k),
        let t : ℤ := ((k - 1 + s : ℕ) : ℤ)
        frobNorm (multiStepMatrix p S t k - multiStepMatrix p S (t - (k : ℤ)) k) := by rfl

/-- Explicit closed-loop decay rate $\rho = \sqrt{1 - \lambda_{\min}(Q) / \lambda_{\max}(X)}$ from
Proposition B.1. -/
def propRho {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {Q X : Matrix n n ℝ} (hQ : Q.IsHermitian) (hX : X.IsHermitian) : ℝ :=
  Real.sqrt (1 - minEigenvalue hQ / maxEigenvalue hX)

/-- Definitional unfolding of `propRho`. -/
theorem propRho_def {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {Q X : Matrix n n ℝ} (hQ : Q.IsHermitian) (hX : X.IsHermitian) :
    propRho hQ hX = Real.sqrt (1 - minEigenvalue hQ / maxEigenvalue hX) := by rfl

/-- Explicit feedforward gain envelope
$c_0 = \frac{\|B\| \lambda_{\max}(X)}{\lambda_{\min}(R)}
\sqrt{\frac{\lambda_{\max}(X)}{\lambda_{\min}(X)}}$ from Proposition B.1. -/
def propC0 {n m : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    [Fintype m] [DecidableEq m] [Nonempty m]
    (B : Matrix n m ℝ) {R : Matrix m m ℝ} {X : Matrix n n ℝ}
    (hR : R.IsHermitian) (hX : X.IsHermitian) : ℝ :=
  (‖B‖ * maxEigenvalue hX / minEigenvalue hR) *
    Real.sqrt (maxEigenvalue hX / minEigenvalue hX)

/-- Definitional unfolding of `propC0`. -/
theorem propC0_def {n m : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    [Fintype m] [DecidableEq m] [Nonempty m]
    (B : Matrix n m ℝ) {R : Matrix m m ℝ} {X : Matrix n n ℝ}
    (hR : R.IsHermitian) (hX : X.IsHermitian) :
    propC0 B hR hX =
      (‖B‖ * maxEigenvalue hX / minEigenvalue hR) *
        Real.sqrt (maxEigenvalue hX / minEigenvalue hX) := by rfl

/-- Effective prediction horizon $\tilde{W} = \min\{(1 - \rho)^{-1}, W\}$
(`regret_analysis.tex:11`). -/
def effectiveHorizon (ρ : ℝ) (W : ℕ) : ℝ :=
  min ((1 - ρ)⁻¹) (W : ℝ)

/-- Definitional unfolding of `effectiveHorizon`. -/
theorem effectiveHorizon_def (ρ : ℝ) (W : ℕ) :
    effectiveHorizon ρ W = min ((1 - ρ)⁻¹) (W : ℝ) := by rfl

/-- $\gamma$-independent RLS numerator constant
$\bar{\beta}_1 = 2 \sqrt{n} M (\varepsilon + p D_r^2)$ (`proofs.tex:217, 517`). -/
def rlsBeta1Const (n p : ℕ) (M ε D_r : ℝ) : ℝ :=
  2 * Real.sqrt (n : ℝ) * M * (ε + (p : ℝ) * D_r ^ 2)

/-- Definitional unfolding of `rlsBeta1Const`. -/
theorem rlsBeta1Const_def (n p : ℕ) (M ε D_r : ℝ) :
    rlsBeta1Const n p M ε D_r = 2 * Real.sqrt (n : ℝ) * M * (ε + (p : ℝ) * D_r ^ 2) := by rfl

/-- RLS constant $\beta_1 = 2 \sqrt{n} M \frac{\varepsilon + p D_r^2}{1 - \gamma}$
(`\eqref{app_eq:betas}`). -/
def rlsBeta1 (n p : ℕ) (M ε D_r γ : ℝ) : ℝ :=
  2 * Real.sqrt (n : ℝ) * M * ((ε + (p : ℝ) * D_r ^ 2) / (1 - γ))

/-- Definitional unfolding of `rlsBeta1`. -/
theorem rlsBeta1_def (n p : ℕ) (M ε D_r γ : ℝ) :
    rlsBeta1 n p M ε D_r γ =
      2 * Real.sqrt (n : ℝ) * M * ((ε + (p : ℝ) * D_r ^ 2) / (1 - γ)) := by rfl

/-- RLS constant $\beta_2 = n p (1 + \sqrt{p} M)^2 D_r^2$ (`\eqref{app_eq:betas}`). -/
def rlsBeta2 (n p : ℕ) (M D_r : ℝ) : ℝ :=
  (n : ℝ) * (p : ℝ) * (1 + Real.sqrt (p : ℝ) * M) ^ 2 * D_r ^ 2

/-- Definitional unfolding of `rlsBeta2`. -/
theorem rlsBeta2_def (n p : ℕ) (M D_r : ℝ) :
    rlsBeta2 n p M D_r = (n : ℝ) * (p : ℝ) * (1 + Real.sqrt (p : ℝ) * M) ^ 2 * D_r ^ 2 := by rfl

/-- RLS constant $\beta_3 = \beta_2$ (`\eqref{app_eq:betas}`). -/
def rlsBeta3 (n p : ℕ) (M D_r : ℝ) : ℝ :=
  rlsBeta2 n p M D_r

/-- Definitional unfolding of `rlsBeta3`. -/
theorem rlsBeta3_def (n p : ℕ) (M D_r : ℝ) :
    rlsBeta3 n p M D_r = rlsBeta2 n p M D_r := by rfl

/-- Literal RLS constant $\beta_4 = 2 \gamma \varepsilon n M^2 +
\beta_2 \log\frac{\varepsilon + p D_r^2}{\varepsilon}$ for the $\frac{1}{2}$-normalized regret
(`\eqref{app_eq:betas}`). -/
def rlsBeta4 (n p : ℕ) (M ε D_r γ : ℝ) : ℝ :=
  2 * γ * ε * (n : ℝ) * M ^ 2 +
    rlsBeta2 n p M D_r * Real.log ((ε + (p : ℝ) * D_r ^ 2) / ε)

/-- Definitional unfolding of `rlsBeta4`. -/
theorem rlsBeta4_def (n p : ℕ) (M ε D_r γ : ℝ) :
    rlsBeta4 n p M ε D_r γ =
      2 * γ * ε * (n : ℝ) * M ^ 2 +
        rlsBeta2 n p M D_r * Real.log ((ε + (p : ℝ) * D_r ^ 2) / ε) := by rfl

/-- Repaired RLS constant $\tilde{\beta}_4 = 4 \gamma \varepsilon n M^2 +
\beta_2 \log\frac{\varepsilon + p D_r^2}{\varepsilon}$ for unnormalized squared prediction error
(`README.md#formalization-notes`). -/
def rlsBeta4Repaired (n p : ℕ) (M ε D_r γ : ℝ) : ℝ :=
  4 * γ * ε * (n : ℝ) * M ^ 2 +
    rlsBeta2 n p M D_r * Real.log ((ε + (p : ℝ) * D_r ^ 2) / ε)

/-- Definitional unfolding of `rlsBeta4Repaired`. -/
theorem rlsBeta4Repaired_def (n p : ℕ) (M ε D_r γ : ℝ) :
    rlsBeta4Repaired n p M ε D_r γ =
      4 * γ * ε * (n : ℝ) * M ^ 2 +
        rlsBeta2 n p M D_r * Real.log ((ε + (p : ℝ) * D_r ^ 2) / ε) := by rfl

/-- PLOT truncation constant $\alpha_1 = 2 c_0^2 (\|A\| + 1)^2 D_r^2 \|\Sigma\|$
(`\eqref{eq:alpha_1}`, `\eqref{eq:alpha_coeffs}`). -/
def plotAlpha1 {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R : Matrix m m ℝ) (X : Matrix n n ℝ)
    (c₀ D_r : ℝ) : ℝ :=
  2 * c₀ ^ 2 * (‖A‖ + 1) ^ 2 * D_r ^ 2 * ‖Matrix.lqrControlHessian B R X‖

/-- Definitional unfolding of `plotAlpha1`. -/
theorem plotAlpha1_def {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R : Matrix m m ℝ) (X : Matrix n n ℝ)
    (c₀ D_r : ℝ) :
    plotAlpha1 A B R X c₀ D_r =
      2 * c₀ ^ 2 * (‖A‖ + 1) ^ 2 * D_r ^ 2 * ‖Matrix.lqrControlHessian B R X‖ := by rfl

/-- Literal PLOT variation constant $\alpha_2 = 4 c_0^2 \|\Sigma\| \beta_1 \sqrt{p} M^2$
(`\eqref{eq:alpha_coeffs}`). -/
def plotAlpha2 {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (B : Matrix n m ℝ) (R : Matrix m m ℝ) (X : Matrix n n ℝ)
    (p : ℕ) (M ε D_r γ c₀ : ℝ) : ℝ :=
  4 * c₀ ^ 2 * ‖Matrix.lqrControlHessian B R X‖ *
    rlsBeta1 (Fintype.card n) p M ε D_r γ * Real.sqrt (p : ℝ) * M ^ 2

/-- Definitional unfolding of `plotAlpha2`. -/
theorem plotAlpha2_def {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (B : Matrix n m ℝ) (R : Matrix m m ℝ) (X : Matrix n n ℝ)
    (p : ℕ) (M ε D_r γ c₀ : ℝ) :
    plotAlpha2 B R X p M ε D_r γ c₀ =
      4 * c₀ ^ 2 * ‖Matrix.lqrControlHessian B R X‖ *
        rlsBeta1 (Fintype.card n) p M ε D_r γ * Real.sqrt (p : ℝ) * M ^ 2 := by rfl

/-- $\gamma$-independent repaired PLOT variation constant
$\bar{\alpha}_2 = 8 c_0^2 \|\Sigma\| \bar{\beta}_1 \sqrt{p} \max(M, 1)^2$ (`regret_analysis.tex:17`,
`proofs.tex:517`). -/
def plotAlpha2Const {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (B : Matrix n m ℝ) (R : Matrix m m ℝ) (X : Matrix n n ℝ)
    (p : ℕ) (M ε D_r c₀ : ℝ) : ℝ :=
  8 * c₀ ^ 2 * ‖Matrix.lqrControlHessian B R X‖ *
    rlsBeta1Const (Fintype.card n) p M ε D_r * Real.sqrt (p : ℝ) * max M 1 ^ 2

/-- Definitional unfolding of `plotAlpha2Const`. -/
theorem plotAlpha2Const_def {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (B : Matrix n m ℝ) (R : Matrix m m ℝ) (X : Matrix n n ℝ)
    (p : ℕ) (M ε D_r c₀ : ℝ) :
    plotAlpha2Const B R X p M ε D_r c₀ =
      8 * c₀ ^ 2 * ‖Matrix.lqrControlHessian B R X‖ *
        rlsBeta1Const (Fintype.card n) p M ε D_r * Real.sqrt (p : ℝ) * max M 1 ^ 2 := by rfl

/-- Repaired PLOT variation constant $\tilde{\alpha}_2 = 8 c_0^2 \|\Sigma\| \beta_1 \sqrt{p}
\max(M, 1)^2$ preserving $\tilde{M} = \max(M, 1)$ from Lemma C.3 and the unnormalized factor of $2$
(`README.md#formalization-notes`). -/
def plotAlpha2Repaired {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (B : Matrix n m ℝ) (R : Matrix m m ℝ) (X : Matrix n n ℝ)
    (p : ℕ) (M ε D_r γ c₀ : ℝ) : ℝ :=
  8 * c₀ ^ 2 * ‖Matrix.lqrControlHessian B R X‖ *
    rlsBeta1 (Fintype.card n) p M ε D_r γ * Real.sqrt (p : ℝ) * max M 1 ^ 2

/-- Definitional unfolding of `plotAlpha2Repaired`. -/
theorem plotAlpha2Repaired_def {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (B : Matrix n m ℝ) (R : Matrix m m ℝ) (X : Matrix n n ℝ)
    (p : ℕ) (M ε D_r γ c₀ : ℝ) :
    plotAlpha2Repaired B R X p M ε D_r γ c₀ =
      8 * c₀ ^ 2 * ‖Matrix.lqrControlHessian B R X‖ *
        rlsBeta1 (Fintype.card n) p M ε D_r γ * Real.sqrt (p : ℝ) * max M 1 ^ 2 := by rfl

/-- PLOT forgetting-horizon constant $\alpha_3 = 2 c_0^2 \|\Sigma\| \beta_2$
(`\eqref{eq:alpha_coeffs}`). -/
def plotAlpha3 {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (B : Matrix n m ℝ) (R : Matrix m m ℝ) (X : Matrix n n ℝ)
    (p : ℕ) (M D_r c₀ : ℝ) : ℝ :=
  2 * c₀ ^ 2 * ‖Matrix.lqrControlHessian B R X‖ * rlsBeta2 (Fintype.card n) p M D_r

/-- Definitional unfolding of `plotAlpha3`. -/
theorem plotAlpha3_def {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (B : Matrix n m ℝ) (R : Matrix m m ℝ) (X : Matrix n n ℝ)
    (p : ℕ) (M D_r c₀ : ℝ) :
    plotAlpha3 B R X p M D_r c₀ =
      2 * c₀ ^ 2 * ‖Matrix.lqrControlHessian B R X‖ *
        rlsBeta2 (Fintype.card n) p M D_r := by rfl

/-- PLOT logarithmic forgetting constant $\alpha_4 = 2 c_0^2 \|\Sigma\| \beta_3$
(`\eqref{eq:alpha_coeffs}`). -/
def plotAlpha4 {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (B : Matrix n m ℝ) (R : Matrix m m ℝ) (X : Matrix n n ℝ)
    (p : ℕ) (M D_r c₀ : ℝ) : ℝ :=
  2 * c₀ ^ 2 * ‖Matrix.lqrControlHessian B R X‖ * rlsBeta3 (Fintype.card n) p M D_r

/-- Definitional unfolding of `plotAlpha4`. -/
theorem plotAlpha4_def {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (B : Matrix n m ℝ) (R : Matrix m m ℝ) (X : Matrix n n ℝ)
    (p : ℕ) (M D_r c₀ : ℝ) :
    plotAlpha4 B R X p M D_r c₀ =
      2 * c₀ ^ 2 * ‖Matrix.lqrControlHessian B R X‖ *
        rlsBeta3 (Fintype.card n) p M D_r := by rfl

/-- Literal PLOT constant $\alpha_5 = 2 c_0^2 \|\Sigma\| \beta_4$ (`\eqref{eq:alpha_coeffs}`). -/
def plotAlpha5 {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (B : Matrix n m ℝ) (R : Matrix m m ℝ) (X : Matrix n n ℝ)
    (p : ℕ) (M ε D_r γ c₀ : ℝ) : ℝ :=
  2 * c₀ ^ 2 * ‖Matrix.lqrControlHessian B R X‖ * rlsBeta4 (Fintype.card n) p M ε D_r γ

/-- Definitional unfolding of `plotAlpha5`. -/
theorem plotAlpha5_def {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (B : Matrix n m ℝ) (R : Matrix m m ℝ) (X : Matrix n n ℝ)
    (p : ℕ) (M ε D_r γ c₀ : ℝ) :
    plotAlpha5 B R X p M ε D_r γ c₀ =
      2 * c₀ ^ 2 * ‖Matrix.lqrControlHessian B R X‖ *
        rlsBeta4 (Fintype.card n) p M ε D_r γ := by rfl

/-- Repaired PLOT constant $\tilde{\alpha}_5 = 2 c_0^2 \|\Sigma\| \tilde{\beta}_4$
(`README.md#formalization-notes`). -/
def plotAlpha5Repaired {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (B : Matrix n m ℝ) (R : Matrix m m ℝ) (X : Matrix n n ℝ)
    (p : ℕ) (M ε D_r γ c₀ : ℝ) : ℝ :=
  2 * c₀ ^ 2 * ‖Matrix.lqrControlHessian B R X‖ * rlsBeta4Repaired (Fintype.card n) p M ε D_r γ

/-- Definitional unfolding of `plotAlpha5Repaired`. -/
theorem plotAlpha5Repaired_def {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (B : Matrix n m ℝ) (R : Matrix m m ℝ) (X : Matrix n n ℝ)
    (p : ℕ) (M ε D_r γ c₀ : ℝ) :
    plotAlpha5Repaired B R X p M ε D_r γ c₀ =
      2 * c₀ ^ 2 * ‖Matrix.lqrControlHessian B R X‖ *
        rlsBeta4Repaired (Fintype.card n) p M ε D_r γ := by rfl

end ConstantsAndPathLengths

end Papers.arxiv_2402_10036

end
