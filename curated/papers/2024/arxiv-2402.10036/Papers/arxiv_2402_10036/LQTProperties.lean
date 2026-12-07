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

public import PaperLib.Optimization.Control.Riccati.FiniteHorizon
public import PaperLib.Optimization.Control.Riccati.InfiniteHorizon
public import Papers.arxiv_2402_10036.Algorithms

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import PaperLib.Analysis.Matrix.RayleighBound
import PaperLib.Optimization.Control.DiscreteLyapunov.Detectable
import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# LQT Stability, Stabilizing DARE, Disturbed LQR Equivalence, and Performance Difference Lemma

Control-theoretic properties of finite-horizon Linear Quadratic Tracking (LQT) and receding-horizon
certainty-equivalent tracking (`arXiv:2402.10036v1`, Sections 2–4, Appendix B, and Appendix E).

## Main declarations
- `Papers.arxiv_2402_10036.opNorm_lqrControlHessian_inv_le`,
  `Papers.arxiv_2402_10036.existsUnique_stabilizing_dare_of_relaxedWellPosed`,
  `Papers.arxiv_2402_10036.closedLoop_pow_opNorm_le`,
  `Papers.arxiv_2402_10036.lqtFeedforwardGain_opNorm_le`,
  `Papers.arxiv_2402_10036.lqtShiftedGain_eq`, `Papers.arxiv_2402_10036.disturbedLQRCost`,
  `Papers.arxiv_2402_10036.lqtCost_sub_optimal_eq_sum`,
  `Papers.arxiv_2402_10036.performance_difference_lemma`.

## Source correspondence
- `arXiv:2402.10036v1`, Sections 2–4 and Appendices B, E: `\label{ass:LQT_stability}`,
  `\eqref{eq:P*}`, `\eqref{eq:optimal action}`,
  `\eqref{eq:mpc formulation}`, `\eqref{eq:mpc action}`,
  `\eqref{eq:LQR obj}`, `\label{lemma:mpc regret}`.

## Formalization Notes
See `README.md#formalization-notes`: $\rho \in [0, 1)$ is sharp in `\label{prop:exp-stable}`
(`propRho_mem_Ico`, as $A = 0, B = 1, Q = 1, R = 1$ gives $\rho = 0$); `\label{lemma:mpc regret}`
uses $u_t^\pi = -K(x_t - r_t) - \hat{q}_t$ and $q_t(r_{t:T})$ (`proofs.tex:373, 384`); and
realizing $w_t = A r_t - r_{t+1}$ in `extra_information.tex:102` uses $r_{t+1} = A r_t - w_t$. -/

public section
noncomputable section
namespace Papers.arxiv_2402_10036
open Matrix

/-! ### 1. Rayleigh Quotient and Operator-Norm Helpers -/

section RayleighAndNorms
open scoped InnerProductSpace Matrix.Norms.L2Operator
private lemma inner_toEuclideanLin_eq_quadForm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℝ) (v : ι → ℝ) :
    ⟪WithLp.toLp 2 v, B.toEuclideanLin (WithLp.toLp 2 v)⟫_ℝ = quadForm B v := by
  rw [← Matrix.toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM, quadForm_def]
section ExtremalEigenvalues
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
/-- Lower Rayleigh quotient bound $\lambda_{\min}(B) \|v\|^2 \le v^\top B v$. -/
theorem minEigenvalue_mul_euclidNorm_sq_le_quadForm {B : Matrix ι ι ℝ} (hB : B.IsHermitian)
    (v : ι → ℝ) : minEigenvalue hB * euclidNorm v ^ 2 ≤ quadForm B v := by
  rw [minEigenvalue_def, euclidNorm_def, ← inner_toEuclideanLin_eq_quadForm]
  exact IsHermitian.eigenvalues₀_last_mul_norm_sq_le_inner_toEuclideanLin hB (WithLp.toLp 2 v)
/-- Upper Rayleigh quotient bound $v^\top B v \le \lambda_{\max}(B) \|v\|^2$. -/
theorem quadForm_le_maxEigenvalue_mul_euclidNorm_sq {B : Matrix ι ι ℝ} (hB : B.IsHermitian)
    (v : ι → ℝ) : quadForm B v ≤ maxEigenvalue hB * euclidNorm v ^ 2 := by
  rw [maxEigenvalue_def, euclidNorm_def, ← inner_toEuclideanLin_eq_quadForm]
  exact IsHermitian.inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq hB (WithLp.toLp 2 v)
/-- Extremal eigenvalue ordering $\lambda_{\min}(B) \le \lambda_{\max}(B)$. -/
theorem minEigenvalue_le_maxEigenvalue {B : Matrix ι ι ℝ} (hB : B.IsHermitian) :
    minEigenvalue hB ≤ maxEigenvalue hB := by
  rw [minEigenvalue_def, maxEigenvalue_def]
  exact IsHermitian.eigenvalues₀_antitone hB (Fin.zero_le _)
/-- Strict positivity $\lambda_{\min}(B) > 0$ for symmetric positive definite $B$. -/
theorem minEigenvalue_pos_of_posDef {B : Matrix ι ι ℝ} (hB : B.PosDef) :
    0 < minEigenvalue hB.isHermitian := by
  rw [minEigenvalue_def, ← IsHermitian.eigenvalues_apply_equivOfCardEq hB.isHermitian]
  exact hB.eigenvalues_pos _
/-- Strict positivity $\lambda_{\max}(B) > 0$ for symmetric positive definite $B$. -/
theorem maxEigenvalue_pos_of_posDef {B : Matrix ι ι ℝ} (hB : B.PosDef) :
    0 < maxEigenvalue hB.isHermitian :=
  (minEigenvalue_pos_of_posDef hB).trans_le (minEigenvalue_le_maxEigenvalue hB.isHermitian)
/-- Nonnegativity $\lambda_{\min}(B) \ge 0$ for positive semidefinite $B$. -/
theorem minEigenvalue_nonneg_of_posSemidef {B : Matrix ι ι ℝ} (hB : B.PosSemidef) :
    0 ≤ minEigenvalue hB.isHermitian := by
  rw [minEigenvalue_def]; exact PosSemidef.eigenvalues₀_nonneg hB _
/-- Spectral operator-norm bound $\|B\| \le \lambda_{\max}(B)$ for positive semidefinite $B$. -/
theorem opNorm_le_maxEigenvalue_of_posSemidef {B : Matrix ι ι ℝ} (hB : B.PosSemidef) :
    ‖B‖ ≤ maxEigenvalue hB.isHermitian := by
  rw [Matrix.cstar_norm_def, maxEigenvalue_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (PosSemidef.eigenvalues₀_nonneg hB _) fun x ↦ ?_
  rw [Matrix.toEuclideanCLM_apply]
  exact PosSemidef.norm_toEuclideanLin_le_eigenvalues₀_zero_mul_norm hB x
/-- Loewner monotonicity $\lambda_{\max}(Q) \le \lambda_{\max}(X)$ when $X - Q \succeq 0$. -/
theorem maxEigenvalue_le_of_posSemidef_sub {Q X : Matrix ι ι ℝ} (hQ : Q.IsHermitian)
    (hX : X.IsHermitian) (hXQ : (X - Q).PosSemidef) : maxEigenvalue hQ ≤ maxEigenvalue hX := by
  generalize hD : X - Q = D at hXQ; have hXD : X = Q + D := by rw [← hD, add_sub_cancel]
  clear hD; subst hXD
  have hle := IsHermitian.le_eigenvalues₀_add hQ hXQ.isHermitian (i := ⟨0, Fintype.card_pos⟩)
    (j := ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)
    (k := ⟨0, Fintype.card_pos⟩) (by dsimp; have := Fintype.card_pos (α := ι); omega)
  rw [maxEigenvalue_def, maxEigenvalue_def]; linarith [PosSemidef.eigenvalues₀_nonneg hXQ
    ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩]
end ExtremalEigenvalues

/-- Nonnegativity $0 \le v^\top B v$ of `quadForm B v` for positive semidefinite $B$. -/
theorem quadForm_nonneg_of_posSemidef {ι : Type*} [Fintype ι] {B : Matrix ι ι ℝ}
    (hB : B.PosSemidef) (v : ι → ℝ) : 0 ≤ quadForm B v := by
  simpa only [quadForm_def, star_trivial] using hB.dotProduct_mulVec_nonneg v
private lemma lqt_euclidNorm_mulVec_le {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (M : Matrix α β ℝ) (v : β → ℝ) : euclidNorm (M *ᵥ v) ≤ ‖M‖ * euclidNorm v := by
  rw [euclidNorm_def, euclidNorm_def]; exact Matrix.l2_opNorm_mulVec M (WithLp.toLp 2 v)
/-- Cauchy–Schwarz upper bound $v^\top P v \le \|P\| \|v\|^2$ for any square matrix $P$. -/
theorem quadForm_le_opNorm_mul_euclidNorm_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℝ) (v : ι → ℝ) : quadForm P v ≤ ‖P‖ * euclidNorm v ^ 2 := by
  have h1 : quadForm P v ≤ euclidNorm v * euclidNorm (P *ᵥ v) := by
    rw [quadForm_def, ← Matrix.inner_toEuclideanCLM, Matrix.toEuclideanCLM_toLp, euclidNorm_def,
      euclidNorm_def]; exact real_inner_le_norm _ _
  exact h1.trans ((mul_le_mul_of_nonneg_left (lqt_euclidNorm_mulVec_le P v)
    (euclidNorm_nonneg v)).trans_eq (by ring))
/-- Inverse control-Hessian norm bound $\|(R + B^\top X B)^{-1}\| \le \lambda_{\min}(R)^{-1}$. -/
theorem opNorm_lqrControlHessian_inv_le {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    [Nonempty m] (B : Matrix n m ℝ) {R : Matrix m m ℝ} {X : Matrix n n ℝ} (hR : R.PosDef)
    (hX : X.PosSemidef) :
    ‖(Matrix.lqrControlHessian B R X)⁻¹‖ ≤ (minEigenvalue hR.isHermitian)⁻¹ := by
  set S := Matrix.lqrControlHessian B R X; have hlam := minEigenvalue_pos_of_posDef hR
  have hunit := (isUnit_iff_isUnit_det S).mp (Matrix.isUnit_lqrControlHessian B hR hX)
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hlam.le) fun y ↦ ?_
  set v : m → ℝ := S⁻¹ *ᵥ y.ofLp; have hSv : S *ᵥ v = y.ofLp := by
    dsimp only [v]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv S hunit, Matrix.one_mulVec]
  have hBXB : 0 ≤ quadForm (Bᵀ * X * B) v := quadForm_nonneg_of_posSemidef
    (by rw [← conjTranspose_eq_transpose_of_trivial]; exact hX.conjTranspose_mul_mul_same B) v
  have hvy : v ⬝ᵥ y.ofLp = ⟪WithLp.toLp 2 v, y⟫_ℝ := by
    simpa only [map_one, one_apply_eq_self, Matrix.one_mulVec] using
      (Matrix.inner_toEuclideanCLM (1 : Matrix m m ℝ) (WithLp.toLp 2 v) y).symm
  have hquad : minEigenvalue hR.isHermitian * euclidNorm v ^ 2 ≤ euclidNorm v * ‖y‖ := by
    calc minEigenvalue hR.isHermitian * euclidNorm v ^ 2
        ≤ quadForm R v + quadForm (Bᵀ * X * B) v :=
          (minEigenvalue_mul_euclidNorm_sq_le_quadForm hR.isHermitian v).trans
            (le_add_of_nonneg_right hBXB)
      _ = v ⬝ᵥ (S *ᵥ v) := by
          simp only [S, Matrix.lqrControlHessian_def, quadForm_def, Matrix.add_mulVec,
            dotProduct_add]
      _ ≤ euclidNorm v * ‖y‖ := by rw [hSv, hvy, euclidNorm_def]; exact real_inner_le_norm _ _
  rw [show ‖Matrix.toEuclideanCLM (n := m) (𝕜 := ℝ) S⁻¹ y‖ = euclidNorm v by
    rw [euclidNorm_def, show y = WithLp.toLp 2 y.ofLp from rfl, Matrix.toEuclideanCLM_toLp]]
  rcases eq_or_lt_of_le (euclidNorm_nonneg v) with hv0 | hv_pos
  · rw [← hv0]; exact mul_nonneg (inv_nonneg.mpr hlam.le) (norm_nonneg y)
  · rw [inv_mul_eq_div, le_div_iff₀' hlam]; nlinarith
end RayleighAndNorms

/-! ### 2. Stabilizing DARE Existence and Uniqueness -/

section StabilizingDARE
section WellPosedProjections
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
  {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
/-- State-cost positive definiteness `Q.PosDef` extracted from `IsWellPosedLQT`. -/
theorem IsWellPosedLQT.posDef_Q (hwp : IsWellPosedLQT A B Q R) : Q.PosDef :=
  (isWellPosedLQT_iff.mp hwp).2.1
/-- Input-cost positive definiteness `R.PosDef` extracted from `IsWellPosedLQT`. -/
theorem IsWellPosedLQT.posDef_R (hwp : IsWellPosedLQT A B Q R) : R.PosDef :=
  (isWellPosedLQT_iff.mp hwp).2.2
/-- Well-posed LQT implies relaxed well-posed LQT since $Q \succ 0$ implies $(Q, A)$ detectable. -/
theorem IsWellPosedLQT.isRelaxedWellPosedLQT (hwp : IsWellPosedLQT A B Q R) :
    IsRelaxedWellPosedLQT A B Q R := by
  rcases isWellPosedLQT_iff.mp hwp with ⟨hstab, hQ, hR⟩; rw [isRelaxedWellPosedLQT_iff]
  refine ⟨hstab, ⟨A * Q⁻¹, ?_⟩, hQ.posSemidef, hR⟩
  rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul Q ((isUnit_iff_isUnit_det Q).mp hQ.isUnit),
    Matrix.mul_one, sub_self]; exact Matrix.isSchurStable_zero
end WellPosedProjections
/-- Transpose duality: $(Q, A)$ is detectable iff $(A^\top, Q^\top)$ is stabilizable. -/
theorem isDetectable_iff_transpose_isStabilizable {n p : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] (A : Matrix n n ℝ) (Q : Matrix p n ℝ) :
    Matrix.IsDetectable A Q ↔ Matrix.IsStabilizable Aᵀ Qᵀ :=
  Matrix.isDetectable_iff_isStabilizable_transpose
section DARESolutions
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {X : Matrix n n ℝ}
/-- Under `IsRelaxedWellPosedLQT A B Q R`, the DARE admits a unique stabilizing solution $X$. -/
theorem existsUnique_stabilizing_dare_of_relaxedWellPosed (hrwp : IsRelaxedWellPosedLQT A B Q R) :
    ∃! X : Matrix n n ℝ, Matrix.IsStabilizingDARE A B Q R X := by
  rcases isRelaxedWellPosedLQT_iff.mp hrwp with ⟨hstab, ⟨L, hL⟩, hQ, hR⟩
  set Qsqrt := Matrix.posSemidefRpow (1 / 2 : ℝ) Q; have hQeq : Qsqrtᵀ * Qsqrt = Q := by
    rw [(Matrix.isSymm_posSemidefRpow (1 / 2 : ℝ) Q).eq,
      Matrix.posSemidefRpow_mul_posSemidefRpow hQ (1 / 2 : ℝ) (1 / 2 : ℝ),
      show (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1 by norm_num, Matrix.posSemidefRpow_one hQ.isHermitian]
  have hdet_sqrt : Matrix.IsDetectable A Qsqrt := ⟨L * Qsqrtᵀ, by rwa [Matrix.mul_assoc, hQeq]⟩
  simpa only [hQeq] using Matrix.existsUnique_isStabilizingDARE hR hstab hdet_sqrt
/-- Under `IsWellPosedLQT A B Q R`, there exists a unique stabilizing DARE solution $X$. -/
theorem existsUnique_stabilizing_dare_of_wellPosed (hwp : IsWellPosedLQT A B Q R) :
    ∃! X : Matrix n n ℝ, Matrix.IsStabilizingDARE A B Q R X :=
  existsUnique_stabilizing_dare_of_relaxedWellPosed hwp.isRelaxedWellPosedLQT
/-- Stabilizing DARE solutions under `IsWellPosedLQT` satisfy $X \succ 0$ and $X - Q \succeq 0$. -/
theorem posDef_and_sub_posSemidef_of_isStabilizingDARE (hwp : IsWellPosedLQT A B Q R)
    (hX : Matrix.IsStabilizingDARE A B Q R X) : X.PosDef ∧ (X - Q).PosSemidef := by
  set K := Matrix.lqrGain A B R X; set Acl := A - B * K; have hXeq := hX.2.1.symm.trans
    (Matrix.riccatiStep_eq_joseph A B hwp.posDef_Q.posSemidef hwp.posDef_R hX.1)
  have hsub : (X - Q).PosSemidef := by
    rw [(congrArg (· - Q) hXeq).trans (by abel : Q + Kᵀ * R * K + Aclᵀ * X * Acl - Q =
      Kᵀ * R * K + Aclᵀ * X * Acl)]
    exact (by rw [← conjTranspose_eq_transpose_of_trivial]
              exact hwp.posDef_R.posSemidef.conjTranspose_mul_mul_same K :
        (Kᵀ * R * K).PosSemidef).add
      (by rw [← conjTranspose_eq_transpose_of_trivial]; exact hX.1.conjTranspose_mul_mul_same Acl)
  exact ⟨Matrix.posDef_of_posDef_of_posSemidef_sub hwp.posDef_Q hsub, hsub⟩
end DARESolutions
end StabilizingDARE

/-! ### 3. Exponential Stability of Closed-Loop, Feedforward, and Shifted Gains -/

section ExponentialStability
open scoped Matrix.Norms.L2Operator
private lemma transpose_opNorm_eq {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (M : Matrix α β ℝ) : ‖Mᵀ‖ = ‖M‖ := by
  rw [← conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]
private lemma opNorm_mul4_le {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (M₁ : Matrix m m ℝ) (M₂ : Matrix m n ℝ) (M₃ M₄ : Matrix n n ℝ) :
    ‖M₁ * M₂ * M₃ * M₄‖ ≤ ‖M₁‖ * ‖M₂‖ * ‖M₃‖ * ‖M₄‖ :=
  (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right
    ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right
      (Matrix.l2_opNorm_mul _ _) (norm_nonneg M₃))) (norm_nonneg M₄))
section GeneralGains
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {X : Matrix n n ℝ}
/-- Algebraic shifted-gain identity $K_{i+1} A - K_i = -\Sigma^{-1} B^\top ((A - B K)^\top)^i Q$. -/
theorem lqtShiftedGain_eq (hR : R.PosDef) (hX : X.PosSemidef)
    (hdare : Matrix.riccatiStep A B Q R X = X) (i : ℕ) :
    lqtFeedforwardGain A B R X (i + 1) * A - lqtFeedforwardGain A B R X i =
      -(Matrix.lqrControlHessian B R X)⁻¹ * Bᵀ * ((A - B * Matrix.lqrGain A B R X)ᵀ ^ i) * Q := by
  set S := Matrix.lqrControlHessian B R X; set K := Matrix.lqrGain A B R X; set Acl := A - B * K
  have hXsymm := hX.isHermitian.isSymm
  have hSinv := (Matrix.isSymm_lqrControlHessian B hR.isHermitian.isSymm hXsymm).inv
  have htr : Kᵀ = Aᵀ * X * B * S⁻¹ := by
    dsimp only [K]; rw [Matrix.lqrGain_def, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, hXsymm.eq, hSinv.eq]
    simp only [Matrix.mul_assoc, S]
  have hdare' : Q + Aᵀ * X * A - Aᵀ * X * B * S⁻¹ * (Bᵀ * X * A) = X := by
    simpa only [Matrix.riccatiStep_def] using hdare
  have hAclX : Aclᵀ * X * A - X = -Q := (congrArg (· - X) (show Aclᵀ * X * A =
      Aᵀ * X * A - Aᵀ * X * B * S⁻¹ * (Bᵀ * X * A) by dsimp only [Acl]; rw [Matrix.transpose_sub,
        Matrix.transpose_mul, Matrix.sub_mul, Matrix.sub_mul, htr]; simp only [Matrix.mul_assoc])
    ).trans ((congrArg (_ - ·) hdare'.symm).trans (by abel))
  calc lqtFeedforwardGain A B R X (i + 1) * A - lqtFeedforwardGain A B R X i
      = S⁻¹ * Bᵀ * (Aclᵀ ^ i) * (Aclᵀ * X * A - X) := by
        rw [lqtFeedforwardGain_def, lqtFeedforwardGain_def, pow_succ, Matrix.mul_sub]
        simp only [Matrix.mul_assoc, Acl, K, S]
    _ = -S⁻¹ * Bᵀ * (Aclᵀ ^ i) * Q := by rw [hAclX]; simp
/-- Qualitative Schur stability and exponential decay of `lqtFeedforwardGain` and shifted gains. -/
theorem lqtGain_exp_decay_of_isStabilizingDARE (hR : R.PosDef)
    (hX : Matrix.IsStabilizingDARE A B Q R X) : (A - B * Matrix.lqrGain A B R X).IsSchurStable ∧
      ∃ c₀ > 0, ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∀ t : ℕ, ‖lqtFeedforwardGain A B R X t‖ ≤ c₀ * ρ ^ t ∧
        ‖lqtFeedforwardGain A B R X (t + 1) * A - lqtFeedforwardGain A B R X t‖ ≤ c₀ * ρ ^ t := by
  refine ⟨hX.2.2, ?_⟩
  rcases Matrix.isSchurStable_iff_exists_mulVec_norm_bound.mp hX.2.2 with ⟨M, hM, ρ, hρ, hpow⟩
  set S := Matrix.lqrControlHessian B R X; set Acl := A - B * Matrix.lqrGain A B R X
  have hAcl_op : ∀ t : ℕ, ‖Aclᵀ ^ t‖ ≤ M * ρ ^ t := fun t ↦ by
    rw [← Matrix.transpose_pow, transpose_opNorm_eq, Matrix.cstar_norm_def]
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg hM.le (pow_nonneg hρ.1.le t)) fun x ↦ ?_
    rw [show x = WithLp.toLp 2 x.ofLp from rfl, Matrix.toEuclideanCLM_toLp]; exact hpow t x.ofLp
  set c₀ : ℝ := max 1 (‖S⁻¹ * Bᵀ‖ * M * max ‖X‖ ‖Q‖)
  have hbd : ∀ (t : ℕ) (W : Matrix n n ℝ), ‖W‖ ≤ max ‖X‖ ‖Q‖ →
      ‖S⁻¹ * Bᵀ * (Aclᵀ ^ t) * W‖ ≤ c₀ * ρ ^ t := fun t W hW ↦ ((Matrix.l2_opNorm_mul _ _).trans
    (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg W))).trans
    ((mul_le_mul (mul_le_mul_of_nonneg_left (hAcl_op t) (norm_nonneg _)) hW (norm_nonneg W)
      (mul_nonneg (norm_nonneg _) (mul_nonneg hM.le (pow_nonneg hρ.1.le t)))).trans
      ((by ring : (‖S⁻¹ * Bᵀ‖ * (M * ρ ^ t)) * max ‖X‖ ‖Q‖ =
        (‖S⁻¹ * Bᵀ‖ * M * max ‖X‖ ‖Q‖) * ρ ^ t).trans_le
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hρ.1.le t))))
  refine ⟨c₀, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ρ, hρ, fun t ↦ ⟨?_, ?_⟩⟩
  · rw [lqtFeedforwardGain_def]; exact hbd t X (le_max_left _ _)
  · rw [lqtShiftedGain_eq hR hX.1 hX.2.1 t, show -(S⁻¹) * Bᵀ * (Aclᵀ ^ t) * Q =
      -(S⁻¹ * Bᵀ * (Aclᵀ ^ t) * Q) by simp, norm_neg]; exact hbd t Q (le_max_right _ _)
/-- Under `IsRelaxedWellPosedLQT`, the unique stabilizing DARE solution $X$ yields Schur decay. -/
theorem exists_lqtGain_exp_decay_of_relaxedWellPosed (hrwp : IsRelaxedWellPosedLQT A B Q R) :
    ∃ X : Matrix n n ℝ, Matrix.IsStabilizingDARE A B Q R X ∧
      (∀ Y : Matrix n n ℝ, Matrix.IsStabilizingDARE A B Q R Y → Y = X) ∧
      (A - B * Matrix.lqrGain A B R X).IsSchurStable ∧
      ∃ c₀ > 0, ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∀ t : ℕ, ‖lqtFeedforwardGain A B R X t‖ ≤ c₀ * ρ ^ t ∧
        ‖lqtFeedforwardGain A B R X (t + 1) * A - lqtFeedforwardGain A B R X t‖ ≤ c₀ * ρ ^ t := by
  rcases existsUnique_stabilizing_dare_of_relaxedWellPosed hrwp with ⟨X, hX, huniq⟩
  exact ⟨X, hX, huniq, lqtGain_exp_decay_of_isStabilizingDARE
    (isRelaxedWellPosedLQT_iff.mp hrwp).2.2.2 hX⟩
end GeneralGains

section WellPosedGains
variable {n m : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype m] [DecidableEq m]
  {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {X : Matrix n n ℝ}
private lemma propRho_sq (hwp : IsWellPosedLQT A B Q R) (hX : Matrix.IsStabilizingDARE A B Q R X) :
    propRho hwp.posDef_Q.isHermitian hX.1.isHermitian ^ 2 =
      1 - minEigenvalue hwp.posDef_Q.isHermitian / maxEigenvalue hX.1.isHermitian := by
  rcases posDef_and_sub_posSemidef_of_isStabilizingDARE hwp hX with ⟨hX_pd, hXQ⟩
  have hle := (minEigenvalue_le_maxEigenvalue hwp.posDef_Q.isHermitian).trans
    (maxEigenvalue_le_of_posSemidef_sub hwp.posDef_Q.isHermitian hX.1.isHermitian hXQ)
  rw [propRho_def, Real.sq_sqrt (sub_nonneg.mpr
    ((div_le_one (maxEigenvalue_pos_of_posDef hX_pd)).mpr hle))]
/-- Sharp contraction interval $\rho \in [0, 1)$ for `propRho` under `IsWellPosedLQT` (note
$A = 0, B = 1, Q = 1, R = 1$ yields $X = 1$ and $\rho = 0$, so $[0, 1)$ is sharp). -/
theorem propRho_mem_Ico (hwp : IsWellPosedLQT A B Q R) (hX : Matrix.IsStabilizingDARE A B Q R X) :
    propRho hwp.posDef_Q.isHermitian hX.1.isHermitian ∈ Set.Ico (0 : ℝ) 1 := by
  have hX_pd := (posDef_and_sub_posSemidef_of_isStabilizingDARE hwp hX).1
  refine ⟨by rw [propRho_def]; exact Real.sqrt_nonneg _, ?_⟩
  rw [propRho_def, Real.sqrt_lt' zero_lt_one]
  linarith [div_pos (minEigenvalue_pos_of_posDef hwp.posDef_Q) (maxEigenvalue_pos_of_posDef hX_pd)]
/-- Strict positivity characterization $\rho > 0 \iff \lambda_{\min}(Q) < \lambda_{\max}(X)$. -/
theorem propRho_pos_iff (hwp : IsWellPosedLQT A B Q R) (hX : Matrix.IsStabilizingDARE A B Q R X) :
    0 < propRho hwp.posDef_Q.isHermitian hX.1.isHermitian ↔
      minEigenvalue hwp.posDef_Q.isHermitian < maxEigenvalue hX.1.isHermitian := by
  have hX_pd := (posDef_and_sub_posSemidef_of_isStabilizingDARE hwp hX).1
  rw [propRho_def, Real.sqrt_pos, sub_pos, div_lt_one (maxEigenvalue_pos_of_posDef hX_pd)]
/-- Nonnegativity $c_0 \ge 0$ of the feedforward gain envelope `propC0` under `IsWellPosedLQT`. -/
theorem propC0_nonneg [Nonempty m] (hwp : IsWellPosedLQT A B Q R)
    (hX : Matrix.IsStabilizingDARE A B Q R X) :
    0 ≤ propC0 B hwp.posDef_R.isHermitian hX.1.isHermitian := by
  have hRmin := minEigenvalue_pos_of_posDef hwp.posDef_R; have hXmax :=
    maxEigenvalue_pos_of_posDef (posDef_and_sub_posSemidef_of_isStabilizingDARE hwp hX).1
  rw [propC0_def]; positivity
/-- Explicit closed-loop contraction
$\|(A - B K)^t\| \le \sqrt{\lambda_{\max}(X) / \lambda_{\min}(X)} \rho^t$ under `IsWellPosedLQT`. -/
theorem closedLoop_pow_opNorm_le (hwp : IsWellPosedLQT A B Q R)
    (hX : Matrix.IsStabilizingDARE A B Q R X) (t : ℕ) : ‖(A - B * Matrix.lqrGain A B R X) ^ t‖ ≤
      Real.sqrt (maxEigenvalue hX.1.isHermitian / minEigenvalue hX.1.isHermitian) *
        propRho hwp.posDef_Q.isHermitian hX.1.isHermitian ^ t := by
  have hX_pd := (posDef_and_sub_posSemidef_of_isStabilizingDARE hwp hX).1
  have hQmin := minEigenvalue_pos_of_posDef hwp.posDef_Q
  have hXmin := minEigenvalue_pos_of_posDef hX_pd; have hXmax := maxEigenvalue_pos_of_posDef hX_pd
  have hρ0 := (propRho_mem_Ico hwp hX).1; have hρ_sq := propRho_sq hwp hX
  have hdare_jos := hX.2.1.symm.trans
    (Matrix.riccatiStep_eq_joseph A B hwp.posDef_Q.posSemidef hwp.posDef_R hX.1)
  have hX_herm : X.IsHermitian := hX.1.isHermitian; set K := Matrix.lqrGain A B R X
  set Acl := A - B * K; set ρ := propRho hwp.posDef_Q.isHermitian hX_herm
  have hstep : ∀ v : n → ℝ, quadForm X (Acl *ᵥ v) ≤ ρ ^ 2 * quadForm X v := fun v ↦ by
    have hKpsd : 0 ≤ quadForm (Kᵀ * R * K) v := quadForm_nonneg_of_posSemidef
      (by rw [← conjTranspose_eq_transpose_of_trivial]
          exact hwp.posDef_R.posSemidef.conjTranspose_mul_mul_same K) v
    have hXv : quadForm X v = quadForm Q v + quadForm (Kᵀ * R * K) v + quadForm X (Acl *ᵥ v) := by
      calc quadForm X v = v ⬝ᵥ ((Q + Kᵀ * R * K + Aclᵀ * X * Acl) *ᵥ v) := by
            rw [quadForm_def]; exact congrArg (fun M : Matrix n n ℝ ↦ v ⬝ᵥ (M *ᵥ v)) hdare_jos
        _ = quadForm Q v + quadForm (Kᵀ * R * K) v + quadForm X (Acl *ᵥ v) := by
            simp only [quadForm_def, Matrix.add_mulVec, dotProduct_add, Matrix.mul_assoc,
              ← Matrix.mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    have hQX : (minEigenvalue hwp.posDef_Q.isHermitian / maxEigenvalue hX_herm) * quadForm X v ≤
        quadForm Q v :=
      ((mul_le_mul_of_nonneg_left (quadForm_le_maxEigenvalue_mul_euclidNorm_sq hX_herm v)
        (div_nonneg hQmin.le hXmax.le)).trans_eq (by rw [← mul_assoc, div_mul_cancel₀ _ hXmax.ne']))
        |>.trans (minEigenvalue_mul_euclidNorm_sq_le_quadForm hwp.posDef_Q.isHermitian v)
    rw [hρ_sq]; linarith
  have hpow : ∀ k : ℕ, ∀ v : n → ℝ, quadForm X ((Acl ^ k) *ᵥ v) ≤ (ρ ^ 2) ^ k * quadForm X v := by
    intro k; induction k with
    | zero => intro v; simp
    | succ k ih =>
      intro v; rw [pow_succ', ← Matrix.mulVec_mulVec, pow_succ', mul_assoc]
      exact (hstep ((Acl ^ k) *ᵥ v)).trans (mul_le_mul_of_nonneg_left (ih v) (sq_nonneg ρ))
  set C := Real.sqrt (maxEigenvalue hX_herm / minEigenvalue hX_herm) * ρ ^ t
  have hC : 0 ≤ C := mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hρ0 t)
  rw [Matrix.cstar_norm_def]; refine ContinuousLinearMap.opNorm_le_bound _ hC fun x ↦ ?_
  rw [show ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) (Acl ^ t) x‖ = euclidNorm ((Acl ^ t) *ᵥ x.ofLp)
    by rw [euclidNorm_def, show x = WithLp.toLp 2 x.ofLp from rfl, Matrix.toEuclideanCLM_toLp]]
  refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hC (norm_nonneg x)) ?_
  have hcomb : minEigenvalue hX_herm * euclidNorm ((Acl ^ t) *ᵥ x.ofLp) ^ 2 ≤
      (ρ ^ 2) ^ t * (maxEigenvalue hX_herm * ‖x‖ ^ 2) := by
    simpa only [euclidNorm_def] using
      (minEigenvalue_mul_euclidNorm_sq_le_quadForm hX_herm ((Acl ^ t) *ᵥ x.ofLp)).trans
        ((hpow t x.ofLp).trans (mul_le_mul_of_nonneg_left
          (quadForm_le_maxEigenvalue_mul_euclidNorm_sq hX_herm x.ofLp)
          (pow_nonneg (sq_nonneg ρ) t)))
  rw [← le_div_iff₀' hXmin] at hcomb; refine hcomb.trans_eq ?_; dsimp only [C]
  rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hXmax.le hXmin.le), ← pow_mul, ← pow_mul,
    Nat.mul_comm 2 t]; ring
private lemma gain_product_opNorm_le [Nonempty m] (hwp : IsWellPosedLQT A B Q R)
    (hX : Matrix.IsStabilizingDARE A B Q R X) {W : Matrix n n ℝ}
    (hW : ‖W‖ ≤ maxEigenvalue hX.1.isHermitian) (t : ℕ) :
    ‖(Matrix.lqrControlHessian B R X)⁻¹ * Bᵀ * ((A - B * Matrix.lqrGain A B R X)ᵀ ^ t) * W‖ ≤
      propC0 B hwp.posDef_R.isHermitian hX.1.isHermitian *
        propRho hwp.posDef_Q.isHermitian hX.1.isHermitian ^ t := by
  have h1 := opNorm_lqrControlHessian_inv_le B hwp.posDef_R hX.1
  have h3 : ‖(A - B * Matrix.lqrGain A B R X)ᵀ ^ t‖ ≤
      Real.sqrt (maxEigenvalue hX.1.isHermitian / minEigenvalue hX.1.isHermitian) *
        propRho hwp.posDef_Q.isHermitian hX.1.isHermitian ^ t := by
    rw [← Matrix.transpose_pow, transpose_opNorm_eq]; exact closedLoop_pow_opNorm_le hwp hX t
  have hRmin := minEigenvalue_pos_of_posDef hwp.posDef_R; have hρ0 := (propRho_mem_Ico hwp hX).1
  calc ‖(Matrix.lqrControlHessian B R X)⁻¹ * Bᵀ * ((A - B * Matrix.lqrGain A B R X)ᵀ ^ t) * W‖
      ≤ ‖(Matrix.lqrControlHessian B R X)⁻¹‖ * ‖Bᵀ‖ *
          ‖(A - B * Matrix.lqrGain A B R X)ᵀ ^ t‖ * ‖W‖ := opNorm_mul4_le _ _ _ _
    _ ≤ ((minEigenvalue hwp.posDef_R.isHermitian)⁻¹ * ‖B‖) *
          (Real.sqrt (maxEigenvalue hX.1.isHermitian / minEigenvalue hX.1.isHermitian) *
            propRho hwp.posDef_Q.isHermitian hX.1.isHermitian ^ t) *
          maxEigenvalue hX.1.isHermitian := by rw [transpose_opNorm_eq]; gcongr
    _ = _ := by rw [propC0_def]; ring
/-- Exponential decay $\|K_t\| \le c_0 \rho^t$ of `lqtFeedforwardGain` under `IsWellPosedLQT`. -/
theorem lqtFeedforwardGain_opNorm_le [Nonempty m] (hwp : IsWellPosedLQT A B Q R)
    (hX : Matrix.IsStabilizingDARE A B Q R X) (t : ℕ) : ‖lqtFeedforwardGain A B R X t‖ ≤
      propC0 B hwp.posDef_R.isHermitian hX.1.isHermitian *
        propRho hwp.posDef_Q.isHermitian hX.1.isHermitian ^ t := by
  rw [lqtFeedforwardGain_def]; exact gain_product_opNorm_le hwp hX
    (opNorm_le_maxEigenvalue_of_posSemidef hX.1) t
/-- Shifted-gain decay $\|K_{i+1} A - K_i\| \le c_0 \rho^i$ under `IsWellPosedLQT`. -/
theorem lqtShiftedGain_opNorm_le [Nonempty m] (hwp : IsWellPosedLQT A B Q R)
    (hX : Matrix.IsStabilizingDARE A B Q R X) (i : ℕ) :
    ‖lqtFeedforwardGain A B R X (i + 1) * A - lqtFeedforwardGain A B R X i‖ ≤
      propC0 B hwp.posDef_R.isHermitian hX.1.isHermitian *
        propRho hwp.posDef_Q.isHermitian hX.1.isHermitian ^ i := by
  rw [lqtShiftedGain_eq hwp.posDef_R hX.1 hX.2.1 i,
    show -(Matrix.lqrControlHessian B R X)⁻¹ * Bᵀ * ((A - B * Matrix.lqrGain A B R X)ᵀ ^ i) * Q =
      -((Matrix.lqrControlHessian B R X)⁻¹ * Bᵀ * ((A - B * Matrix.lqrGain A B R X)ᵀ ^ i) * Q)
      by simp, norm_neg]; exact gain_product_opNorm_le hwp hX
    ((opNorm_le_maxEigenvalue_of_posSemidef hwp.posDef_Q.posSemidef).trans
      (maxEigenvalue_le_of_posSemidef_sub hwp.posDef_Q.isHermitian hX.1.isHermitian
        (posDef_and_sub_posSemidef_of_isStabilizingDARE hwp hX).2)) i
end WellPosedGains
end ExponentialStability

/-! ### 4. Equivalence of LQT and LQR with Disturbances -/

section DisturbedLQR
section TrajectoryAndCost
variable {n m : Type*} [Fintype n] [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
/-- Disturbed linear state trajectory $e_{t+1} = A e_t + B u_t + w_t$ with $e_0 = e_0$. -/
def disturbedTrajectory (e₀ : n → ℝ) (w : ℕ → n → ℝ) (u : ℕ → m → ℝ) : ℕ → n → ℝ
  | 0 => e₀ | t + 1 => A *ᵥ disturbedTrajectory e₀ w u t + B *ᵥ u t + w t
@[simp] lemma disturbedTrajectory_zero (e₀ : n → ℝ) (w : ℕ → n → ℝ) (u : ℕ → m → ℝ) :
    disturbedTrajectory A B e₀ w u 0 = e₀ := by rfl
@[simp] lemma disturbedTrajectory_succ (e₀ : n → ℝ) (w : ℕ → n → ℝ) (u : ℕ → m → ℝ) (t : ℕ) :
    disturbedTrajectory A B e₀ w u (t + 1) =
      A *ᵥ disturbedTrajectory A B e₀ w u t + B *ᵥ u t + w t := by rfl
/-- Finite-horizon LQR cumulative cost under additive disturbances $w_t$. -/
def disturbedLQRCost (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (Q_T : Matrix n n ℝ) (T : ℕ)
    (e₀ : n → ℝ) (w : ℕ → n → ℝ) (u : ℕ → m → ℝ) : ℝ :=
  (∑ t ∈ Finset.range T, (quadForm Q (disturbedTrajectory A B e₀ w u t) + quadForm R (u t))) +
    quadForm Q_T (disturbedTrajectory A B e₀ w u T)
/-- Definitional unfolding of `disturbedLQRCost`. -/
theorem disturbedLQRCost_def (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (Q_T : Matrix n n ℝ) (T : ℕ)
    (e₀ : n → ℝ) (w : ℕ → n → ℝ) (u : ℕ → m → ℝ) : disturbedLQRCost A B Q R Q_T T e₀ w u =
      (∑ t ∈ Finset.range T, (quadForm Q (disturbedTrajectory A B e₀ w u t) + quadForm R (u t))) +
        quadForm Q_T (disturbedTrajectory A B e₀ w u T) := by rfl
/-- Tracking error $e_t = x_t - r_t$ equals `disturbedTrajectory` with $w_k = A r_k - r_{k+1}$. -/
theorem trackingError_eq_disturbedTrajectory (x₀ : n → ℝ) (r : ℤ → n → ℝ) (u : ℕ → m → ℝ) (t : ℕ) :
    Matrix.controlTrajectory A B x₀ u t - r (t : ℤ) =
      disturbedTrajectory A B (x₀ - r 0) (fun k ↦ A *ᵥ r (k : ℤ) - r ((k : ℤ) + 1)) u t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Matrix.controlTrajectory_succ, disturbedTrajectory_succ, ← ih, Matrix.mulVec_sub]
    push_cast; abel
/-- Forward LQT-to-disturbed-LQR cost equivalence via $w_k = A r_k - r_{k+1}$. -/
theorem lqtCost_eq_disturbedLQRCost (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (Q_T : Matrix n n ℝ)
    (T : ℕ) (x₀ : n → ℝ) (r : ℤ → n → ℝ) (u : ℕ → m → ℝ) : lqtCost A B Q R Q_T T x₀ r u =
      disturbedLQRCost A B Q R Q_T T (x₀ - r 0) (fun k ↦ A *ᵥ r (k : ℤ) - r ((k : ℤ) + 1)) u := by
  simp only [lqtCost_def, disturbedLQRCost_def, trackingError_eq_disturbedTrajectory]
end TrajectoryAndCost

private def targetOfDisturbanceNat {n : Type*} [Fintype n] (A : Matrix n n ℝ) (w : ℕ → n → ℝ) :
    ℕ → n → ℝ | 0 => 0 | t + 1 => A *ᵥ targetOfDisturbanceNat A w t - w t
/-- Synthetic target trajectory $r_0 = 0$, $r_{t+1} = A r_t - w_t$ realizing disturbance $w_t$. -/
def targetOfDisturbance {n : Type*} [Fintype n] (A : Matrix n n ℝ) (w : ℕ → n → ℝ) : ℤ → n → ℝ
  | Int.ofNat t => targetOfDisturbanceNat A w t | Int.negSucc _ => 0
@[simp] lemma targetOfDisturbance_zero {n : Type*} [Fintype n] (A : Matrix n n ℝ)
    (w : ℕ → n → ℝ) : targetOfDisturbance A w 0 = 0 := by rfl
@[simp] lemma targetOfDisturbance_nat_succ {n : Type*} [Fintype n] (A : Matrix n n ℝ)
    (w : ℕ → n → ℝ) (t : ℕ) :
    targetOfDisturbance A w ((t : ℤ) + 1) = A *ᵥ targetOfDisturbance A w (t : ℤ) - w t := by
  change targetOfDisturbanceNat A w (t + 1) = A *ᵥ targetOfDisturbanceNat A w t - w t; rfl
/-- Converse disturbed-LQR-to-LQT cost equivalence via `targetOfDisturbance A w`. -/
theorem disturbedLQRCost_eq_lqtCost {n m : Type*} [Fintype n] [Fintype m] (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (Q_T : Matrix n n ℝ) (T : ℕ)
    (e₀ : n → ℝ) (w : ℕ → n → ℝ) (u : ℕ → m → ℝ) : disturbedLQRCost A B Q R Q_T T e₀ w u =
      lqtCost A B Q R Q_T T e₀ (targetOfDisturbance A w) u := by
  rw [lqtCost_eq_disturbedLQRCost, targetOfDisturbance_zero, sub_zero, show (fun k : ℕ ↦
    A *ᵥ targetOfDisturbance A w (k : ℤ) - targetOfDisturbance A w ((k : ℤ) + 1)) = w from
    funext fun k ↦ by rw [targetOfDisturbance_nat_succ, sub_sub_cancel]]
end DisturbedLQR

/-! ### 5. Bellman Completion of Squares, Optimal LQT & RHC Laws, and Performance Difference -/

section BellmanAndPerformanceDifference
/-- State trajectory under `closedLoopControl A B x₀ act` coincides with `closedLoopState`. -/
theorem controlTrajectory_closedLoopControl {n m : Type*} [Fintype n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x₀ : n → ℝ) (act : ℕ → (n → ℝ) → (m → ℝ)) (t : ℕ) :
    Matrix.controlTrajectory A B x₀ (closedLoopControl A B x₀ act) t =
      closedLoopState A B x₀ act t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Matrix.controlTrajectory_succ, closedLoopState_succ, ih, closedLoopControl_apply]
private lemma mulVec_dotProduct_eq_transpose {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α β ℝ) (u : β → ℝ) (v : α → ℝ) : (M *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (Mᵀ *ᵥ v) := by
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
private lemma quadForm_add_symm {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ} (hM : M.IsSymm)
    (a b : ι → ℝ) : quadForm M (a + b) = quadForm M a + 2 * (a ⬝ᵥ (M *ᵥ b)) + quadForm M b := by
  have hcomm : b ⬝ᵥ (M *ᵥ a) = a ⬝ᵥ (M *ᵥ b) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hM.eq, dotProduct_comm]
  simp only [quadForm_def, Matrix.mulVec_add, add_dotProduct, dotProduct_add, hcomm]; ring
private lemma mulVec_finset_sum {α β γ : Type*} [Fintype β] (M : Matrix α β ℝ)
    (s : Finset γ) (f : γ → β → ℝ) : M *ᵥ ∑ i ∈ s, f i = ∑ i ∈ s, M *ᵥ f i := by
  simpa only [Matrix.mulVecLin_apply] using map_sum M.mulVecLin f s

section FixedSystem
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {X : Matrix n n ℝ}
private lemma lqtCost_bellman_decomposition (hR : R.PosDef) (hX : X.PosSemidef)
    (hdare : Matrix.riccatiStep A B Q R X = X) (T : ℕ) (x₀ : n → ℝ) (r : ℤ → n → ℝ) :
    ∃ C : ℝ, ∀ u : ℕ → m → ℝ, lqtCost A B Q R X T x₀ r u = C + ∑ t ∈ Finset.range T,
      quadForm (Matrix.lqrControlHessian B R X)
        (u t - optimalLQTAction A B R X T r t (Matrix.controlTrajectory A B x₀ u t)) := by
  set S := Matrix.lqrControlHessian B R X; set K := Matrix.lqrGain A B R X; set Acl := A - B * K
  set w : ℕ → n → ℝ := fun i ↦ A *ᵥ r (i : ℤ) - r ((i : ℤ) + 1)
  set g : ℕ → n → ℝ := fun t ↦ ∑ i ∈ Finset.Ico t T, (Aclᵀ ^ (i - t)) *ᵥ (X *ᵥ w i)
  set b : ℕ → n → ℝ := fun t ↦ Aclᵀ *ᵥ g t; set α : ℕ → ℝ := fun t ↦
    quadForm X (w t) + 2 * (w t ⬝ᵥ b (t + 1)) - quadForm S (optimalFeedforward A B R X T r t)
  have hXsymm := hX.isHermitian.isSymm; have hbT : b T = 0 := by simp [b, g]
  have hSsymm := Matrix.isSymm_lqrControlHessian B hR.isHermitian.isSymm hXsymm
  have hSunit := (isUnit_iff_isUnit_det S).mp (Matrix.isUnit_lqrControlHessian B hR hX)
  have hg_step : ∀ {t : ℕ}, t < T → g t = X *ᵥ w t + b (t + 1) := fun {t} ht ↦ by
    dsimp only [g, b]
    rw [Finset.sum_eq_sum_Ico_succ_bot ht (fun i ↦ (Aclᵀ ^ (i - t)) *ᵥ (X *ᵥ w i)),
      Nat.sub_self, pow_zero, Matrix.one_mulVec, mulVec_finset_sum]
    refine congrArg (X *ᵥ w t + ·) (Finset.sum_congr rfl fun i hi ↦ ?_)
    have hti := (Finset.mem_Ico.mp hi).1
    rw [show i - t = i - (t + 1) + 1 by omega, pow_succ', ← Matrix.mulVec_mulVec]
  have hq_eq : ∀ t : ℕ, S⁻¹ *ᵥ (Bᵀ *ᵥ g t) = optimalFeedforward A B R X T r t := fun t ↦ by
    dsimp only [g]; rw [Matrix.mulVec_mulVec, mulVec_finset_sum, optimalFeedforward_def]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [lqtFeedforwardGain_def, Matrix.mulVec_mulVec, Matrix.mul_assoc, S, Acl, K, w]
  refine ⟨quadForm X (x₀ - r 0) + 2 * ((x₀ - r 0) ⬝ᵥ b 0) + ∑ t ∈ Finset.range T, α t, fun u ↦ ?_⟩
  set x := Matrix.controlTrajectory A B x₀ u; set e : ℕ → n → ℝ := fun t ↦ x t - r (t : ℤ)
  have he_step : ∀ t : ℕ, e (t + 1) = A *ᵥ e t + B *ᵥ u t + w t := fun t ↦ by
    dsimp only [e, x, w]; rw [Matrix.controlTrajectory_succ, Matrix.mulVec_sub]; push_cast; abel
  have hsingle : ∀ t ∈ Finset.range T, (quadForm Q (e t) + quadForm R (u t)) +
      ((quadForm X (e (t + 1)) + 2 * (e (t + 1) ⬝ᵥ b (t + 1))) -
        (quadForm X (e t) + 2 * (e t ⬝ᵥ b t))) =
      α t + quadForm S (u t - optimalLQTAction A B R X T r t (x t)) := by
    intro t ht; have htT : t < T := Finset.mem_range.mp ht
    set y := A *ᵥ e t + B *ᵥ u t; set v := u t + K *ᵥ e t; set q := optimalFeedforward A B R X T r t
    have h1 : quadForm X (e (t + 1)) = quadForm X y + 2 * (y ⬝ᵥ (X *ᵥ w t)) + quadForm X (w t) := by
      rw [he_step t, quadForm_add_symm hXsymm]
    have h2 : y ⬝ᵥ (X *ᵥ w t) + y ⬝ᵥ b (t + 1) = e t ⬝ᵥ (Aᵀ *ᵥ g t) + u t ⬝ᵥ (Bᵀ *ᵥ g t) := by
      rw [← dotProduct_add, ← hg_step htT, add_dotProduct, mulVec_dotProduct_eq_transpose,
        mulVec_dotProduct_eq_transpose]
    have h3 : quadForm Q (e t) + quadForm R (u t) + quadForm X y =
        quadForm X (e t) + quadForm S v := by
      have hcomp := Matrix.lqr_step_completion_of_squares A B Q hR hX (e t) (u t)
      rw [hdare] at hcomp; simpa only [quadForm_def, y, v, S, K] using hcomp
    have h4 : e t ⬝ᵥ (Aᵀ *ᵥ g t) + u t ⬝ᵥ (Bᵀ *ᵥ g t) = e t ⬝ᵥ b t + v ⬝ᵥ (Bᵀ *ᵥ g t) := by
      have hAcl_g : b t = Aᵀ *ᵥ g t - Kᵀ *ᵥ (Bᵀ *ᵥ g t) := by dsimp only [b, Acl]; rw [
        Matrix.transpose_sub, Matrix.transpose_mul, Matrix.sub_mulVec, Matrix.mulVec_mulVec]
      rw [eq_sub_of_add_eq (rfl : u t + K *ᵥ e t = v), sub_dotProduct v (K *ᵥ e t),
        mulVec_dotProduct_eq_transpose K, hAcl_g, dotProduct_sub]; ring
    have h5 : quadForm S v + 2 * (v ⬝ᵥ (Bᵀ *ᵥ g t)) =
        quadForm S (u t - optimalLQTAction A B R X T r t (x t)) - quadForm S q := by
      have hSq : S *ᵥ q = Bᵀ *ᵥ g t := by dsimp only [q]; rw [← hq_eq t, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv S hSunit, Matrix.one_mulVec]
      have hvq : v + q = u t - optimalLQTAction A B R X T r t (x t) := by
        dsimp only [v, q, e]; rw [optimalLQTAction_def]; abel
      have hsq := quadForm_add_symm hSsymm v q; rw [hvq, hSq] at hsq; linarith
    have he_lin : e (t + 1) ⬝ᵥ b (t + 1) = y ⬝ᵥ b (t + 1) + w t ⬝ᵥ b (t + 1) := by
      rw [he_step t, add_dotProduct]
    dsimp only [α, q]; linarith
  have hsum : (∑ t ∈ Finset.range T, (quadForm Q (e t) + quadForm R (u t))) +
      ∑ t ∈ Finset.range T, ((quadForm X (e (t + 1)) + 2 * (e (t + 1) ⬝ᵥ b (t + 1))) -
        (quadForm X (e t) + 2 * (e t ⬝ᵥ b t))) = (∑ t ∈ Finset.range T, α t) +
      ∑ t ∈ Finset.range T, quadForm S (u t - optimalLQTAction A B R X T r t (x t)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl hsingle
  rw [Finset.sum_range_sub (fun t ↦ quadForm X (e t) + 2 * (e t ⬝ᵥ b t)), hbT, dotProduct_zero,
    mul_zero, add_zero, show e 0 = x₀ - r 0 by simp [e, x]] at hsum; rw [lqtCost_def]
  change (∑ t ∈ Finset.range T, (quadForm Q (e t) + quadForm R (u t))) + quadForm X (e T) = _
  linarith
/-- Finite-horizon LQT Bellman completion of squares above `optimalControlSeq`. -/
theorem lqtCost_sub_optimal_eq_sum (hR : R.PosDef) (hX : X.PosSemidef)
    (hdare : Matrix.riccatiStep A B Q R X = X) (T : ℕ) (x₀ : n → ℝ) (r : ℤ → n → ℝ)
    (u : ℕ → m → ℝ) : lqtCost A B Q R X T x₀ r u -
      lqtCost A B Q R X T x₀ r (optimalControlSeq A B R X T x₀ r) = ∑ t ∈ Finset.range T,
        quadForm (Matrix.lqrControlHessian B R X)
          (u t - optimalLQTAction A B R X T r t (Matrix.controlTrajectory A B x₀ u t)) := by
  rcases lqtCost_bellman_decomposition hR hX hdare T x₀ r with ⟨C, hC⟩
  have hopt : lqtCost A B Q R X T x₀ r (optimalControlSeq A B R X T x₀ r) = C := by
    rw [hC (optimalControlSeq A B R X T x₀ r), Finset.sum_eq_zero (fun t _ ↦ by
      rw [optimalControlSeq_def, controlTrajectory_closedLoopControl, closedLoopControl_apply,
        sub_self, quadForm_def, Matrix.mulVec_zero, dotProduct_zero]), add_zero]
  rw [hC u, hopt, add_sub_cancel_left]
/-- Global optimality of `optimalControlSeq` for finite-horizon LQT with terminal cost $Q_T = X$. -/
theorem optimalControlSeq_le_lqtCost (hR : R.PosDef) (hX : X.PosSemidef)
    (hdare : Matrix.riccatiStep A B Q R X = X) (T : ℕ) (x₀ : n → ℝ) (r : ℤ → n → ℝ)
    (u : ℕ → m → ℝ) :
    lqtCost A B Q R X T x₀ r (optimalControlSeq A B R X T x₀ r) ≤ lqtCost A B Q R X T x₀ r u := by
  rw [← sub_nonneg, lqtCost_sub_optimal_eq_sum hR hX hdare T x₀ r u]; exact Finset.sum_nonneg
    fun t _ ↦ quadForm_nonneg_of_posSemidef (Matrix.posDef_lqrControlHessian B hR hX).posSemidef _
/-- Uniqueness of the finite-horizon LQT optimal control sequence on $0 \le t < T$. -/
theorem lqtCost_eq_optimal_iff (hR : R.PosDef) (hX : X.PosSemidef)
    (hdare : Matrix.riccatiStep A B Q R X = X) (T : ℕ) (x₀ : n → ℝ) (r : ℤ → n → ℝ)
    (u : ℕ → m → ℝ) : lqtCost A B Q R X T x₀ r u =
      lqtCost A B Q R X T x₀ r (optimalControlSeq A B R X T x₀ r) ↔
      ∀ t < T, u t = optimalControlSeq A B R X T x₀ r t := by
  set S := Matrix.lqrControlHessian B R X; set u_opt := optimalControlSeq A B R X T x₀ r
  have hu_opt_eq : ∀ t, u_opt t =
      optimalLQTAction A B R X T r t (Matrix.controlTrajectory A B x₀ u_opt t) := fun t ↦ by
    dsimp only [u_opt]
    rw [optimalControlSeq_def, controlTrajectory_closedLoopControl, closedLoopControl_apply]
  have hS : S.PosDef := Matrix.posDef_lqrControlHessian B hR hX
  rw [← sub_eq_zero, lqtCost_sub_optimal_eq_sum hR hX hdare T x₀ r u,
    Finset.sum_eq_zero_iff_of_nonneg (fun t _ ↦ quadForm_nonneg_of_posSemidef hS.posSemidef _)]
  have hquad_zero : ∀ v : m → ℝ, quadForm S v = 0 ↔ v = 0 := fun v ↦ ⟨fun h ↦ hS.mulVec_injective
    (by simpa using hS.posSemidef.dotProduct_mulVec_zero_iff.mp (by simpa [quadForm_def] using h)),
    fun h ↦ by simp [h]⟩; refine ⟨fun hall ↦ ?_, fun hu_eq t ht ↦ ?_⟩
  · have hfb : ∀ t < T, u t = optimalLQTAction A B R X T r t
        (Matrix.controlTrajectory A B x₀ u t) := fun t ht ↦
      sub_eq_zero.mp ((hquad_zero _).mp (hall t (Finset.mem_range.mpr ht)))
    have htraj : ∀ t ≤ T, Matrix.controlTrajectory A B x₀ u t =
        Matrix.controlTrajectory A B x₀ u_opt t := fun t ↦ by
      induction t with
      | zero => intro _; rfl
      | succ t ih => intro ht; have ht_lt : t < T := Nat.lt_of_succ_le ht; rw [
          Matrix.controlTrajectory_succ, Matrix.controlTrajectory_succ, hfb t ht_lt,
          ih (Nat.le_of_lt ht_lt), ← hu_opt_eq t]
    exact fun t ht ↦ (hfb t ht).trans (by rw [htraj t (Nat.le_of_lt ht), ← hu_opt_eq t])
  · have ht_lt : t < T := Finset.mem_range.mp ht
    rw [hquad_zero, sub_eq_zero, hu_eq t ht_lt, Matrix.controlTrajectory_congr (A := A) (B := B)
      (x₀ := x₀) (fun k hk ↦ hu_eq k (hk.trans ht_lt)), ← hu_opt_eq t]
/-- RHC optimality of `plotPolicy` for the $W$-step tracking objective when `t + W ≤ T`. -/
theorem rhc_action_isOptimal (hR : R.PosDef) (hX : X.PosSemidef)
    (hdare : Matrix.riccatiStep A B Q R X = X) (γ ε M : ℝ) (p W T : ℕ)
    (S_init : ∀ k : Fin W, Fin (k.1 + 1) → Matrix n (Fin p × n) ℝ) (r r_pred : ℤ → n → ℝ) {t : ℕ}
    (htW : t + W ≤ T) (x_t : n → ℝ)
    (hr_pred : ∀ k ≤ W, r_pred (k : ℤ) = plotPredictedTarget γ ε M p W T S_init r t k) :
    optimalControlSeq A B R X W x_t r_pred 0 =
        (plotPolicy A B R X γ ε M p W T S_init).act r t x_t ∧
      ∀ u : ℕ → m → ℝ, lqtCost A B Q R X W x_t r_pred (optimalControlSeq A B R X W x_t r_pred) ≤
        lqtCost A B Q R X W x_t r_pred u := by
  refine ⟨?_, optimalControlSeq_le_lqtCost hR hX hdare W x_t r_pred⟩
  rw [optimalControlSeq_def, closedLoopControl_apply, closedLoopState_zero, optimalLQTAction_def,
    plotPolicy_act, plotFeedforward_def, truncatedFeedforward_def, show r_pred ((0 : ℕ) : ℤ) =
      r (t : ℤ) by rw [hr_pred 0 (Nat.zero_le W), plotPredictedTarget_def]; simp,
    Nat.min_eq_left (by omega : W ≤ T - t), optimalFeedforward_def, Nat.Ico_zero_eq_range]
  congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_; have hjW : j < W := Finset.mem_range.mp hj
  rw [Nat.sub_zero, hr_pred j (Nat.le_of_lt hjW), show r_pred ((j : ℤ) + 1) =
    plotPredictedTarget γ ε M p W T S_init r t (j + 1) by
      simpa only [Nat.cast_add, Nat.cast_one] using hr_pred (j + 1) hjW]
/-- **Lemma 4.4** (Performance Difference Lemma): dynamic regret
under $u_t^\pi(x) = -K(x - r_t) - \hat{q}_t$. -/
theorem performance_difference_lemma (hR : R.PosDef) (hX : X.PosSemidef)
    (hdare : Matrix.riccatiStep A B Q R X = X) (T : ℕ) (x₀ : n → ℝ) (r : ℤ → n → ℝ)
    (π : CausalPolicy n m) (q_hat : (ℤ → n → ℝ) → ℕ → m → ℝ) (hπ : ∀ t < T, ∀ x : n → ℝ,
      π.act r t x = -(Matrix.lqrGain A B R X *ᵥ (x - r (t : ℤ))) - q_hat r t) :
    dynamicRegret A B Q R X T x₀ r π = ∑ t ∈ Finset.range T,
      quadForm (Matrix.lqrControlHessian B R X) (q_hat r t - optimalFeedforward A B R X T r t) := by
  rw [dynamicRegret_def,
    lqtCost_sub_optimal_eq_sum hR hX hdare T x₀ r (policyControlSeq A B x₀ r π)]
  refine Finset.sum_congr rfl fun t ht ↦ ?_; set xt := closedLoopState A B x₀ (π.act r) t
  have htraj : Matrix.controlTrajectory A B x₀ (policyControlSeq A B x₀ r π) t = xt := by
    rw [policyControlSeq_def]; exact controlTrajectory_closedLoopControl A B x₀ (π.act r) t
  have hu : policyControlSeq A B x₀ r π t =
      -(Matrix.lqrGain A B R X *ᵥ (xt - r (t : ℤ))) - q_hat r t := by
    rw [policyControlSeq_def, closedLoopControl_apply]; exact hπ t (Finset.mem_range.mp ht) xt
  rw [htraj, show policyControlSeq A B x₀ r π t - optimalLQTAction A B R X T r t xt =
    -(q_hat r t - optimalFeedforward A B R X T r t) by rw [hu, optimalLQTAction_def]; abel,
    quadForm_def, quadForm_def, Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]
/-- Dynamic regret of `plotPolicy` as $(R + B^\top X B)$-weighted feedforward error. -/
theorem plotPolicy_dynamicRegret_eq (hR : R.PosDef) (hX : X.PosSemidef)
    (hdare : Matrix.riccatiStep A B Q R X = X) (γ ε M : ℝ) (p W T : ℕ)
    (S_init : ∀ k : Fin W, Fin (k.1 + 1) → Matrix n (Fin p × n) ℝ) (x₀ : n → ℝ) (r : ℤ → n → ℝ) :
    dynamicRegret A B Q R X T x₀ r (plotPolicy A B R X γ ε M p W T S_init) =
      ∑ t ∈ Finset.range T, quadForm (Matrix.lqrControlHessian B R X)
        (plotFeedforward A B R X γ ε M p W T S_init r t - optimalFeedforward A B R X T r t) :=
  performance_difference_lemma hR hX hdare T x₀ r (plotPolicy A B R X γ ε M p W T S_init)
    (plotFeedforward A B R X γ ε M p W T S_init)
    (fun t _ x ↦ plotPolicy_act A B R X γ ε M p W T S_init r t x)
end FixedSystem
end BellmanAndPerformanceDifference
end Papers.arxiv_2402_10036
end
