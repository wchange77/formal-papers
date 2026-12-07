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

public import Papers.arxiv_2507_14354.Defs
public import PaperLib.Analysis.Matrix.KroneckerGradient

/-!
# Counterexample to Convergence Without Observability of $(A, C A)$

Formalization of the spurious-stationary-point counterexample from
`arXiv:2507.14354`, demonstrating that observability of $(A, C)$ alone is insufficient for
gradient descent on the steady-state innovations loss $J_{\mathrm{innov}}(L)$ to recover the
Kalman gain $L_{\mathrm{KF}}$, and that sublevel sets need not be compact when $(A, C A)$ fails to
be observable.

## Main declarations

* System matrices and gain parametrization: `spuriousA`, `spuriousC`, `spuriousQw`, `spuriousRv`,
  `spuriousGain`.
* Observability split: `isObservable_spuriousA_spuriousC`,
  `not_isObservable_spuriousA_spuriousCA`.
* Closed-loop transition and stabilizing set: `closedLoopF_spuriousGain`,
  `mem_stabilizingGains_spurious_iff`.
* Explicit steady-state covariance, loss, cross-covariance, and gradient:
  `steadyStateErrorCov_spuriousGain_eq`, `steadyStateErrorCov_spuriousGain`,
  `innovLoss_spuriousGain`, `crossCov_spuriousGain_zero`, `hasGradientAt_innovLoss_spuriousGain`.
* Spurious stationary points and non-compactness: `hasGradientAt_innovLoss_spuriousGain_zero`,
  `spurious_stationary_point_not_converge`, `not_isCompact_sublevelSet_spurious`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2507.14354`), Section 4,
`\label{ex:spurious}`. Verified under standard Lean axioms.
-/

public section

noncomputable section

open Filter Topology
open scoped Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2507_14354

section SystemMatrices

/-- State transition matrix $A = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$ of
`\label{ex:spurious}`. -/
def spuriousA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun
    | 0, 1 => 1
    | _, _ => 0

/-- Observation matrix $C = \begin{pmatrix} 1 & 0 \end{pmatrix}$ of `\label{ex:spurious}`. -/
def spuriousC : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun
    | 0, 0 => 1
    | _, _ => 0

/-- Process noise covariance $Q_w = I_2$ of `\label{ex:spurious}`. -/
def spuriousQw : Matrix (Fin 2) (Fin 2) ℝ := 1

/-- Measurement noise covariance $R_v = 1$ of `\label{ex:spurious}`. -/
def spuriousRv : Matrix (Fin 1) (Fin 1) ℝ := 1

/-- Filter gain matrix $L(l_1, l_2) = \begin{pmatrix} l_1 \\ l_2 \end{pmatrix}$ in
`\label{ex:spurious}`. -/
def spuriousGain (l₁ l₂ : ℝ) : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun
    | 0, 0 => l₁
    | 1, 0 => l₂

@[simp, grind =]
lemma spuriousA_zero_zero : spuriousA 0 0 = 0 := by
  unfold spuriousA; rfl

@[simp, grind =]
lemma spuriousA_zero_one : spuriousA 0 1 = 1 := by
  unfold spuriousA; rfl

@[simp, grind =]
lemma spuriousA_one_zero : spuriousA 1 0 = 0 := by
  unfold spuriousA; rfl

@[simp, grind =]
lemma spuriousA_one_one : spuriousA 1 1 = 0 := by
  unfold spuriousA; rfl

@[simp, grind =]
lemma spuriousC_zero_zero : spuriousC 0 0 = 1 := by
  unfold spuriousC; rfl

@[simp, grind =]
lemma spuriousC_zero_one : spuriousC 0 1 = 0 := by
  unfold spuriousC; rfl

@[simp, grind =]
lemma spuriousGain_zero_zero_entry (l₁ l₂ : ℝ) : spuriousGain l₁ l₂ 0 0 = l₁ := by
  unfold spuriousGain; rfl

@[simp, grind =]
lemma spuriousGain_one_zero_entry (l₁ l₂ : ℝ) : spuriousGain l₁ l₂ 1 0 = l₂ := by
  unfold spuriousGain; rfl

/-- Every $2 \times 1$ real matrix is of the form `spuriousGain (L 0 0) (L 1 0)`. -/
lemma spuriousGain_eta (L : Matrix (Fin 2) (Fin 1) ℝ) :
    spuriousGain (L 0 0) (L 1 0) = L := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Zero gain corresponds to $(l_1, l_2) = (0, 0)$. -/
@[simp]
lemma spuriousGain_zero : spuriousGain 0 0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Injectivity of `spuriousGain`. -/
lemma spuriousGain_inj {l₁ l₂ l₁' l₂' : ℝ}
    (h : spuriousGain l₁ l₂ = spuriousGain l₁' l₂') : l₁ = l₁' ∧ l₂ = l₂' :=
  ⟨congr_arg (fun M : Matrix (Fin 2) (Fin 1) ℝ ↦ M 0 0) h,
   congr_arg (fun M : Matrix (Fin 2) (Fin 1) ℝ ↦ M 1 0) h⟩

end SystemMatrices

section ObservabilitySplit

private lemma spuriousC_mul_spuriousA_zero_zero : (spuriousC * spuriousA) 0 0 = 0 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma spuriousC_mul_spuriousA_zero_one : (spuriousC * spuriousA) 0 1 = 1 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma spuriousA_sq : spuriousA ^ 2 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply, Fin.sum_univ_two]

/-- In `\label{ex:spurious}`, the pair $(A, C)$ is observable since $C = (1, 0)$ and
$C A = (0, 1)$. -/
theorem isObservable_spuriousA_spuriousC : Matrix.IsObservable spuriousA spuriousC := by
  rw [Matrix.isObservable_iff_forall_eq_zero]
  intro x hx
  have h0 : ((spuriousC * spuriousA ^ 0) *ᵥ x) 0 = 0 := congr_fun (hx 0) 0
  have h1 : ((spuriousC * spuriousA ^ 1) *ᵥ x) 0 = 0 := congr_fun (hx 1) 0
  simp only [pow_zero, Matrix.mul_one, pow_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    spuriousC_zero_zero, spuriousC_zero_one, spuriousC_mul_spuriousA_zero_zero,
    spuriousC_mul_spuriousA_zero_one, one_mul, zero_mul, add_zero, zero_add] at h0 h1
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- In `\label{ex:spurious}`, $(A, C A)$ is not observable because $e_1 = (1, 0)^\top$ lies in
$\ker(C A (A)^k)$ for all $k \ge 0$. -/
theorem not_isObservable_spuriousA_spuriousCA :
    ¬ Matrix.IsObservable spuriousA (spuriousC * spuriousA) := by
  rw [Matrix.isObservable_iff_forall_eq_zero]
  push Not
  refine ⟨fun | 0 => 1 | 1 => 0, fun k ↦ ?_, fun h0 ↦ ?_⟩
  · cases k with
    | zero =>
      ext i
      fin_cases i
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, spuriousC_mul_spuriousA_zero_zero,
        spuriousC_mul_spuriousA_zero_one]
    | succ m =>
      have hpow : spuriousA ^ (m + 2) = 0 := by
        rw [show m + 2 = 2 + m by omega, pow_add, spuriousA_sq, zero_mul]
      have hassoc : (spuriousC * spuriousA) * spuriousA ^ (m + 1) =
          spuriousC * spuriousA ^ (m + 2) := by
        rw [Matrix.mul_assoc, ← pow_succ']
      rw [hassoc, hpow, Matrix.mul_zero, Matrix.zero_mulVec]
  · have h00 : (fun | (0 : Fin 2) => (1 : ℝ) | 1 => 0) 0 = (0 : Fin 2 → ℝ) 0 :=
      congr_fun h0 0
    norm_num at h00

end ObservabilitySplit

section ClosedLoopAndStability

/-- Explicit closed-loop transition matrix
$F(L) = (I - L C) A = \begin{pmatrix} 0 & 1 - l_1 \\ 0 & -l_2 \end{pmatrix}$. -/
theorem closedLoopF_spuriousGain (l₁ l₂ : ℝ) :
    closedLoopF spuriousA spuriousC (spuriousGain l₁ l₂) =
      Matrix.of fun
        | 0, 0 => 0
        | 0, 1 => 1 - l₁
        | 1, 0 => 0
        | 1, 1 => -l₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two]

private lemma closedLoopF_spuriousGain_pow_succ (l₁ l₂ : ℝ) (k : ℕ) :
    (closedLoopF spuriousA spuriousC (spuriousGain l₁ l₂)) ^ (k + 1) =
      Matrix.of fun
        | 0, 0 => 0
        | 0, 1 => (1 - l₁) * (-l₂) ^ k
        | 1, 0 => 0
        | 1, 1 => (-l₂) ^ (k + 1) := by
  induction k with
  | zero =>
    rw [zero_add, pow_one, closedLoopF_spuriousGain]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  | succ k ih =>
    rw [pow_succ, ih, closedLoopF_spuriousGain]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, pow_succ]
    ring

/-- In `\label{ex:spurious}`, $L = (l_1, l_2)^\top$ stabilizes $F(L)$ if and only if
$|l_2| < 1$. -/
theorem mem_stabilizingGains_spurious_iff (l₁ l₂ : ℝ) :
    spuriousGain l₁ l₂ ∈ stabilizingGains spuriousA spuriousC ↔ |l₂| < 1 := by
  rw [mem_stabilizingGains_iff_isSchurStable, Matrix.isSchurStable_iff]
  constructor
  · intro htend
    have htend1 : Tendsto
        (fun k : ℕ ↦ ((closedLoopF spuriousA spuriousC (spuriousGain l₁ l₂)) ^ (k + 1)) 1 1)
        atTop (𝓝 0) := by
      have hshift := (tendsto_add_atTop_iff_nat 1).mpr htend
      exact ((continuous_apply (1 : Fin 2)).continuousAt.tendsto.comp
        ((continuous_apply (1 : Fin 2)).continuousAt.tendsto.comp hshift))
    simp_rw [closedLoopF_spuriousGain_pow_succ] at htend1
    have hpow : Tendsto (fun k : ℕ ↦ (-l₂) ^ k) atTop (𝓝 0) :=
      (tendsto_add_atTop_iff_nat 1).mp htend1
    have habs : |-l₂| < 1 := tendsto_pow_atTop_nhds_zero_iff.mp hpow
    rwa [abs_neg] at habs
  · intro hl₂
    have habs : |-l₂| < 1 := by rwa [abs_neg]
    have hpow : Tendsto (fun k : ℕ ↦ (-l₂) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_iff.mpr habs
    have hpow1 : Tendsto (fun k : ℕ ↦ (-l₂) ^ (k + 1)) atTop (𝓝 0) :=
      (tendsto_add_atTop_iff_nat 1).mpr hpow
    have hshift : Tendsto
        (fun k : ℕ ↦ (closedLoopF spuriousA spuriousC (spuriousGain l₁ l₂)) ^ (k + 1))
        atTop (𝓝 0) := by
      refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
      simp_rw [closedLoopF_spuriousGain_pow_succ]
      fin_cases i <;> fin_cases j
      · exact tendsto_const_nhds
      · simpa using tendsto_const_nhds.mul hpow
      · exact tendsto_const_nhds
      · exact hpow1
    exact (tendsto_add_atTop_iff_nat 1).mp hshift

end ClosedLoopAndStability

section CovarianceLossAndCrossCov

private def spuriousSteadyStateCov (l₁ l₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let c := (1 + 2 * l₂ ^ 2) / (1 - l₂ ^ 2)
  Matrix.of fun
    | 0, 0 => (1 - l₁) ^ 2 * c + (1 - l₁) ^ 2 + l₁ ^ 2
    | 0, 1 => -(1 - l₁) * l₂ * c + (2 * l₁ - 1) * l₂
    | 1, 0 => -(1 - l₁) * l₂ * c + (2 * l₁ - 1) * l₂
    | 1, 1 => c

private lemma spurious_one_sub_sq_ne_zero {l₂ : ℝ} (hl₂ : |l₂| < 1) : 1 - l₂ ^ 2 ≠ 0 := by
  have hsq : l₂ ^ 2 < 1 := by
    nlinarith [abs_lt.mp hl₂]
  linarith

private lemma spuriousSteadyStateCov_lyap {l₁ l₂ : ℝ} (hl₂ : |l₂| < 1) :
    spuriousSteadyStateCov l₁ l₂ =
      closedLoopF spuriousA spuriousC (spuriousGain l₁ l₂) *
        spuriousSteadyStateCov l₁ l₂ *
        (closedLoopF spuriousA spuriousC (spuriousGain l₁ l₂))ᵀ +
      effectiveNoiseCov spuriousC spuriousQw spuriousRv (spuriousGain l₁ l₂) := by
  have hden : 1 - l₂ ^ 2 ≠ 0 := spurious_one_sub_sq_ne_zero hl₂
  ext i j
  fin_cases i <;> fin_cases j <;>
    · simp only [spuriousSteadyStateCov, closedLoopF_spuriousGain, effectiveNoiseCov_def,
        spuriousQw, spuriousRv, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply, Fin.sum_univ_two, Fin.isValue]
      norm_num
      field_simp [hden]
      ring

/-- Explicit $2 \times 2$ steady-state estimation error covariance $P(L)$ in
`\label{ex:spurious}` for $|l_2| < 1$. -/
theorem steadyStateErrorCov_spuriousGain_eq {l₁ l₂ : ℝ} (hl₂ : |l₂| < 1) :
    steadyStateErrorCov spuriousA spuriousC spuriousQw spuriousRv (spuriousGain l₁ l₂) =
      let c := (1 + 2 * l₂ ^ 2) / (1 - l₂ ^ 2)
      Matrix.of fun
        | 0, 0 => (1 - l₁) ^ 2 * c + (1 - l₁) ^ 2 + l₁ ^ 2
        | 0, 1 => -(1 - l₁) * l₂ * c + (2 * l₁ - 1) * l₂
        | 1, 0 => -(1 - l₁) * l₂ * c + (2 * l₁ - 1) * l₂
        | 1, 1 => c :=
  (eq_steadyStateErrorCov_of_lyap
    ((mem_stabilizingGains_spurious_iff l₁ l₂).mpr hl₂)
    (spuriousSteadyStateCov_lyap hl₂)).symm

/-- The $(1, 1)$ entry (the paper's $(2, 2)$ entry) of the steady-state estimation error
covariance $P(L)$ in `\label{ex:spurious}` is $(1 + 2 l_2^2) / (1 - l_2^2)$ for $|l_2| < 1$. -/
theorem steadyStateErrorCov_spuriousGain {l₁ l₂ : ℝ} (hl₂ : |l₂| < 1) :
    steadyStateErrorCov spuriousA spuriousC spuriousQw spuriousRv (spuriousGain l₁ l₂) 1 1 =
      (1 + 2 * l₂ ^ 2) / (1 - l₂ ^ 2) := by
  rw [steadyStateErrorCov_spuriousGain_eq hl₂]
  rfl

/-- Explicit innovations loss $J_{\mathrm{innov}}(L) = \frac{1 + 2 l_2^2}{1 - l_2^2} + 2$
in `\label{ex:spurious}` for $|l_2| < 1$, independent of $l_1$. -/
theorem innovLoss_spuriousGain {l₁ l₂ : ℝ} (hl₂ : |l₂| < 1) :
    innovLoss spuriousA spuriousC spuriousQw spuriousRv (spuriousGain l₁ l₂) =
      (1 + 2 * l₂ ^ 2) / (1 - l₂ ^ 2) + 2 := by
  rw [innovLoss_def, innovCov_def, aPrioriErrorCov_def, steadyStateErrorCov_spuriousGain_eq hl₂]
  simp only [spuriousQw, spuriousRv, Matrix.trace, Matrix.diag, Fin.sum_univ_one,
    Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
    Matrix.of_apply, Fin.sum_univ_two, Fin.isValue, spuriousC_zero_zero, spuriousC_zero_one,
    spuriousA_zero_zero, spuriousA_zero_one, spuriousA_one_zero, spuriousA_one_one]
  norm_num
  ring

/-- At $l_2 = 0$, the cross-covariance is $K((l_1, 0)^\top) = (2 - 3 l_1, 0)^\top$. -/
theorem crossCov_spuriousGain_zero (l₁ : ℝ) :
    crossCov spuriousA spuriousC spuriousQw spuriousRv (spuriousGain l₁ 0) =
      spuriousGain (2 - 3 * l₁) 0 := by
  have h0 : |(0 : ℝ)| < 1 := by norm_num
  rw [crossCov_eq_aPriori, aPrioriErrorCov_def, steadyStateErrorCov_spuriousGain_eq h0]
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [spuriousQw, spuriousRv, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.one_apply, Matrix.of_apply, Fin.sum_univ_two,
      Fin.sum_univ_one, Fin.isValue, spuriousC_zero_zero, spuriousC_zero_one,
      spuriousA_zero_zero, spuriousA_zero_one, spuriousA_one_zero, spuriousA_one_one]
    norm_num
    ring
  · simp only [spuriousQw, spuriousRv, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.one_apply, Matrix.of_apply, Fin.sum_univ_two,
      Fin.sum_univ_one, Fin.isValue, spuriousC_zero_zero, spuriousC_zero_one,
      spuriousA_zero_zero, spuriousA_zero_one, spuriousA_one_zero, spuriousA_one_one]
    norm_num

/-- At $L_{\mathrm{KF}} = (2/3, 0)^\top$, the steady-state cross-covariance vanishes. -/
theorem crossCov_spuriousGain_kalman :
    crossCov spuriousA spuriousC spuriousQw spuriousRv (spuriousGain (2 / 3) 0) = 0 := by
  rw [crossCov_spuriousGain_zero]
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  norm_num

end CovarianceLossAndCrossCov

section GradientAndSpuriousStationaryPoints

private def spuriousCoord10CLM : Matrix (Fin 2) (Fin 1) ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun Δ ↦ Δ 1 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    (fun Δ ↦ by
      rw [one_mul]
      exact Matrix.norm_apply_le_frobenius_norm Δ 1 0)

@[simp]
private lemma spuriousCoord10CLM_apply (Δ : Matrix (Fin 2) (Fin 1) ℝ) :
    spuriousCoord10CLM Δ = Δ 1 0 :=
  rfl

private lemma hasDerivAt_spuriousLoss1D {l₂ : ℝ} (hl₂ : |l₂| < 1) :
    HasDerivAt (fun y : ℝ ↦ (1 + 2 * y ^ 2) / (1 - y ^ 2) + 2)
      (6 * l₂ / (1 - l₂ ^ 2) ^ 2) l₂ := by
  have hden : 1 - l₂ ^ 2 ≠ 0 := spurious_one_sub_sq_ne_zero hl₂
  have hpow : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * l₂) l₂ := by
    simpa using (hasDerivAt_pow 2 l₂)
  have hnum : HasDerivAt (fun y : ℝ ↦ 1 + 2 * y ^ 2) (4 * l₂) l₂ := by
    convert (hasDerivAt_const l₂ (1 : ℝ)).add (hpow.const_mul (2 : ℝ)) using 1
    ring
  have hdenDeriv : HasDerivAt (fun y : ℝ ↦ 1 - y ^ 2) (-2 * l₂) l₂ := by
    convert (hasDerivAt_const l₂ (1 : ℝ)).sub hpow using 1
    ring
  have hdiv : HasDerivAt (fun y : ℝ ↦ (1 + 2 * y ^ 2) / (1 - y ^ 2))
      (6 * l₂ / (1 - l₂ ^ 2) ^ 2) l₂ := by
    convert hnum.div hdenDeriv hden using 1
    field_simp [hden]
    ring
  simpa using hdiv.add_const (2 : ℝ)

/-- Explicit gradient
$\nabla J_{\mathrm{innov}}(L) = \begin{pmatrix} 0 \\ \frac{6 l_2}{(1 - l_2^2)^2} \end{pmatrix}$
in `\label{ex:spurious}` for $|l_2| < 1$. -/
theorem hasGradientAt_innovLoss_spuriousGain {l₁ l₂ : ℝ} (hl₂ : |l₂| < 1) :
    HasGradientAt (innovLoss spuriousA spuriousC spuriousQw spuriousRv)
      (spuriousGain 0 (6 * l₂ / (1 - l₂ ^ 2) ^ 2)) (spuriousGain l₁ l₂) := by
  have hev : innovLoss spuriousA spuriousC spuriousQw spuriousRv =ᶠ[𝓝 (spuriousGain l₁ l₂)]
      fun L : Matrix (Fin 2) (Fin 1) ℝ ↦ (1 + 2 * (L 1 0) ^ 2) / (1 - (L 1 0) ^ 2) + 2 := by
    have hcont : Continuous fun L : Matrix (Fin 2) (Fin 1) ℝ ↦ |L 1 0| :=
      continuous_abs.comp ((continuous_apply (0 : Fin 1)).comp (continuous_apply (1 : Fin 2)))
    have hopen : IsOpen {L : Matrix (Fin 2) (Fin 1) ℝ | |L 1 0| < 1} :=
      isOpen_lt hcont continuous_const
    have hmem : {L : Matrix (Fin 2) (Fin 1) ℝ | |L 1 0| < 1} ∈ 𝓝 (spuriousGain l₁ l₂) :=
      hopen.mem_nhds (by simpa using hl₂)
    filter_upwards [hmem] with L hL
    have hL' : |L 1 0| < 1 := hL
    conv_lhs => rw [← spuriousGain_eta L]
    exact innovLoss_spuriousGain hL'
  rw [Matrix.hasGradientAt_iff_hasFDerivAt_frobeniusInnerCLM]
  refine HasFDerivAt.congr_of_eventuallyEq ?_ hev
  have hd : HasDerivAt (fun y : ℝ ↦ (1 + 2 * y ^ 2) / (1 - y ^ 2) + 2)
      (6 * l₂ / (1 - l₂ ^ 2) ^ 2) (spuriousCoord10CLM (spuriousGain l₁ l₂)) := by
    simpa using hasDerivAt_spuriousLoss1D hl₂
  have hf : HasFDerivAt
      ((fun y : ℝ ↦ (1 + 2 * y ^ 2) / (1 - y ^ 2) + 2) ∘ spuriousCoord10CLM)
      ((6 * l₂ / (1 - l₂ ^ 2) ^ 2) • spuriousCoord10CLM) (spuriousGain l₁ l₂) :=
    HasDerivAt.comp_hasFDerivAt (spuriousGain l₁ l₂) hd spuriousCoord10CLM.hasFDerivAt
  refine hf.congr_fderiv ?_
  ext Δ
  simp [Matrix.frobeniusInnerCLM_apply, Matrix.frobenius_inner_def,
    Fin.sum_univ_two, mul_comm]

/-- Every point $(l_1, 0)^\top$ ($l_1 \in \mathbb{R}$) is a stabilizing stationary point of
$J_{\mathrm{innov}}$ in `\label{ex:spurious}`. -/
theorem hasGradientAt_innovLoss_spuriousGain_zero (l₁ : ℝ) :
    spuriousGain l₁ 0 ∈ stabilizingGains spuriousA spuriousC ∧
      HasGradientAt (innovLoss spuriousA spuriousC spuriousQw spuriousRv) 0
        (spuriousGain l₁ 0) := by
  have h0 : |(0 : ℝ)| < 1 := by norm_num
  refine ⟨(mem_stabilizingGains_spurious_iff l₁ 0).mpr h0, ?_⟩
  have hg := hasGradientAt_innovLoss_spuriousGain (l₁ := l₁) h0
  have hzero : spuriousGain 0 (6 * (0 : ℝ) / (1 - (0 : ℝ) ^ 2) ^ 2) = 0 := by
    norm_num
  rwa [hzero] at hg

/-- For every $l_1 \neq 2 / 3$, the constant trajectory $L(t) = (l_1, 0)^\top$ solves the
gradient flow $\dot{L}(t) = -\nabla J_{\mathrm{innov}}(L(t)) = 0$, has non-vanishing
cross-covariance $K(L(t)) = (2 - 3 l_1, 0)^\top \neq 0$, and never converges to the Kalman gain
$L_{\mathrm{KF}} = (2/3, 0)^\top$. -/
theorem spurious_stationary_point_not_converge {l₁ : ℝ} (hl₁ : l₁ ≠ 2 / 3) :
    let L : ℝ → Matrix (Fin 2) (Fin 1) ℝ := fun _ ↦ spuriousGain l₁ 0
    (∀ t : ℝ, HasGradientAt (innovLoss spuriousA spuriousC spuriousQw spuriousRv) 0 (L t) ∧
      HasDerivAt L (-(0 : Matrix (Fin 2) (Fin 1) ℝ)) t) ∧
    crossCov spuriousA spuriousC spuriousQw spuriousRv (spuriousGain l₁ 0) =
      spuriousGain (2 - 3 * l₁) 0 ∧
    crossCov spuriousA spuriousC spuriousQw spuriousRv (spuriousGain l₁ 0) ≠ 0 ∧
    ¬ Tendsto L atTop (𝓝 (spuriousGain (2 / 3) 0)) := by
  intro L
  refine ⟨fun t ↦ ⟨(hasGradientAt_innovLoss_spuriousGain_zero l₁).2, ?_⟩,
    crossCov_spuriousGain_zero l₁, ?_, ?_⟩
  · simpa [L] using (hasFDerivAt_const (spuriousGain l₁ 0) t).hasDerivAt
  · intro h0
    rw [crossCov_spuriousGain_zero] at h0
    have h00 : (spuriousGain (2 - 3 * l₁) 0) 0 0 = (0 : Matrix (Fin 2) (Fin 1) ℝ) 0 0 :=
      congr_fun (congr_fun h0 0) 0
    simp only [spuriousGain_zero_zero_entry, Matrix.zero_apply] at h00
    exact hl₁ (by linarith)
  · intro htend
    have heq : spuriousGain l₁ 0 = spuriousGain (2 / 3) 0 :=
      tendsto_nhds_unique tendsto_const_nhds htend
    exact hl₁ (spuriousGain_inj heq).1

/-- The sublevel set $\mathcal{L}_0$ initialized at $L_0 = 0$ in `\label{ex:spurious}` contains
the unbounded line $\{ (l_1, 0)^\top \mid l_1 \in \mathbb{R} \}$ and is therefore not compact. -/
theorem not_isCompact_sublevelSet_spurious :
    ¬ IsCompact (sublevelSet spuriousA spuriousC spuriousQw spuriousRv (spuriousGain 0 0)) := by
  intro hcomp
  have h0 : |(0 : ℝ)| < 1 := by norm_num
  have hsub : ∀ l₁ : ℝ,
      spuriousGain l₁ 0 ∈ sublevelSet spuriousA spuriousC spuriousQw spuriousRv
        (spuriousGain 0 0) := by
    intro l₁
    rw [mem_sublevelSet_iff]
    refine ⟨(mem_stabilizingGains_spurious_iff l₁ 0).mpr h0, ?_⟩
    rw [innovLoss_spuriousGain h0, innovLoss_spuriousGain h0]
  have hcont : Continuous fun M : Matrix (Fin 2) (Fin 1) ℝ ↦ M 0 0 :=
    (continuous_apply (0 : Fin 1)).comp (continuous_apply (0 : Fin 2))
  obtain ⟨B, hB⟩ := (hcomp.image hcont).bddAbove
  have hmem : B + 1 ∈ (fun M : Matrix (Fin 2) (Fin 1) ℝ ↦ M 0 0) ''
      sublevelSet spuriousA spuriousC spuriousQw spuriousRv (spuriousGain 0 0) :=
    ⟨spuriousGain (B + 1) 0, hsub (B + 1), rfl⟩
  have hle := hB hmem
  linarith

end GradientAndSpuriousStationaryPoints

end Papers.arxiv_2507_14354
