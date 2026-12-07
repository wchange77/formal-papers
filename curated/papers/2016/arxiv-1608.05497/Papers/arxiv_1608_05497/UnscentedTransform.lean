module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanat Biswas, Li Qiao, Andrew Dempster, "A
   Novel a priori State Computation Strategy for the Unscented Kalman Filter to Improve
   Computational Efficiency", arXiv:1608.05497 (v1), https://arxiv.org/abs/1608.05497, DOI:
   https://doi.org/10.1109/TAC.2016.2599291. Original paper copyright (c) 2016 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Cholesky
public import PaperLib.Analysis.Calculus.PeanoTaylor.Basic
public import PaperLib.NumericalAnalysis.Quadrature.GaussianCubature.Basic
public import PaperLib.Probability.Filtering.KalmanRecursion
public import Mathlib.Analysis.Normed.Algebra.Exponential

/-!
# Unscented Transformation, Runge–Kutta Propagation, and SPUKF / ESPUKF Operators

Core definitions and foundational properties of the Unscented Transformation (UT), the
fourth-order Runge–Kutta (RK4) propagation operator, the Single Propagation Unscented Kalman
Filter (SPUKF) first-order sigma-point approximation, and the multi-dimensional Richardson
extrapolation operators underlying the Extrapolated Single Propagation Unscented Kalman Filter
(ESPUKF).

## Main declarations

* `Papers.arxiv_1608_05497.ukfWeight`, `Papers.arxiv_1608_05497.sum_ukfWeight`:
  Julier–Uhlmann sigma-point weights on `Quadrature.SigmaPointIdx n` and unit-sum identity.
* `Papers.arxiv_1608_05497.ukfDeviation`, `Papers.arxiv_1608_05497.ukfSigmaPoint`,
  `Papers.arxiv_1608_05497.ukf_weightedMean_eq`,
  `Papers.arxiv_1608_05497.ukf_weightedCov_eq`:
  symmetric Cholesky sigma-point deviations and exact mean and covariance reconstruction.
* `Papers.arxiv_1608_05497.weightedMean`, `Papers.arxiv_1608_05497.weightedCov`,
  `Papers.arxiv_1608_05497.weightedCrossCov`, `Papers.arxiv_1608_05497.utInnovCov`,
  `Papers.arxiv_1608_05497.utKalmanGain`, `Papers.arxiv_1608_05497.utPostCov`,
  `Papers.arxiv_1608_05497.utPostMean`:
  unscented prediction and measurement-update operators, plus linear-observation compatibility
  with `ProbabilityTheory.kalmanInnovCov` and `ProbabilityTheory.kalmanFilterGain`.
* `Papers.arxiv_1608_05497.rk4Step`, `Papers.arxiv_1608_05497.rk4MultiStep`:
  classical fourth-order Runge–Kutta single-step and multi-step numerical integration operators.
* `Papers.arxiv_1608_05497.spukfApproxPoint`, `Papers.arxiv_1608_05497.spukfSigmaPoints`,
  `Papers.arxiv_1608_05497.fderiv_exp_smul_mulVec`:
  SPUKF first-order Fréchet sigma-point approximation and matrix-exponential variational Jacobian.
* `Papers.arxiv_1608_05497.richardsonN1`, `Papers.arxiv_1608_05497.richardsonN2`,
  `Papers.arxiv_1608_05497.richardsonExtrap`, `Papers.arxiv_1608_05497.espukfSigmaPoints`:
  two-stage multi-dimensional Richardson extrapolation operators for the ESPUKF.

## Source correspondence

* Section II (`problem_statement.tex`, `arXiv:1608.05497v1`): eqs. (4)–(11), Kalman measurement
  update equations, and eq. (16).
* Section III-A (`Proposed_Strategy.tex`): eqs. (21)–(22).
* Section III-B (`richardson.tex`): eqs. (40), (42), and (43).
-/

@[expose] public section

namespace Papers.arxiv_1608_05497

noncomputable section

open Matrix PaperLib.Quadrature

/-! ### 1. Sigma-point weights and Cholesky sigma-point generation -/

section SigmaPoints

/-- Julier–Uhlmann sigma-point weights $W_0 = \frac{\kappa}{n+\kappa}$ and
$W_i = \frac{1}{2(n+\kappa)}$ ($i = 1, \dots, 2n$) indexed by `Quadrature.SigmaPointIdx n`. -/
def ukfWeight (n : ℕ) (κ : ℝ) : SigmaPointIdx n → ℝ
  | none => sigmaPointWeight0 n κ
  | some _ => sigmaPointWeight1 n κ

/-- Definitional unfolding of `ukfWeight`. -/
lemma ukfWeight_def (n : ℕ) (κ : ℝ) :
    ukfWeight n κ = fun i ↦ match i with
      | none => sigmaPointWeight0 n κ
      | some _ => sigmaPointWeight1 n κ := by
  ext i; cases i <;> rfl

/-- Value of `ukfWeight` at the central sigma point `none`. -/
@[simp]
lemma ukfWeight_none (n : ℕ) (κ : ℝ) :
    ukfWeight n κ none = κ / ((n : ℝ) + κ) :=
  sigmaPointWeight0_def n κ

/-- Value of `ukfWeight` at an off-center sigma point `some p`. -/
@[simp]
lemma ukfWeight_some (n : ℕ) (κ : ℝ) (p : Fin n × Bool) :
    ukfWeight n κ (some p) = 1 / (2 * ((n : ℝ) + κ)) :=
  sigmaPointWeight1_def n κ

/-- The Julier–Uhlmann sigma-point weights sum to `1` whenever `(n : ℝ) + κ ≠ 0`. -/
theorem sum_ukfWeight (n : ℕ) (κ : ℝ) (h : (n : ℝ) + κ ≠ 0) :
    ∑ i : SigmaPointIdx n, ukfWeight n κ i = 1 := by
  rw [Fintype.sum_option, ukfWeight_none]
  simp only [ukfWeight_some, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
  field_simp [h]
  ring

/-- The off-center sigma-point weights sum to `n / (n + κ)`. -/
theorem sum_ukfWeight_some (n : ℕ) (κ : ℝ) (h : (n : ℝ) + κ ≠ 0) :
    ∑ p : Fin n × Bool, ukfWeight n κ (some p) = (n : ℝ) / ((n : ℝ) + κ) := by
  simp only [ukfWeight_some, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
  field_simp [h]

/-- Scaling a real positive semidefinite matrix by a nonnegative scalar preserves positive
semidefiniteness. -/
lemma smul_posSemidef {n : ℕ} {c : ℝ} (hc : 0 ≤ c)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosSemidef) :
    (c • P).PosSemidef := by
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, star_trivial]
    congr 1
    simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hP.1 i) j
  · have hquad : 0 ≤ c * x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * P i j * xj :=
      mul_nonneg hc (hP.2 x)
    convert hquad using 1
    simp [Finsupp.mul_sum, mul_assoc, mul_left_comm]

/-- Symmetric sigma-point deviation vectors $\Delta \bm{Y}_i$ extracted from the columns of the
square-root factor $L^\top$ of $(n + \kappa) P^+_{YY} = L^\top L$. -/
def ukfDeviation {n : ℕ} (κ : ℝ) {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) (hκ : 0 ≤ (n : ℝ) + κ) : SigmaPointIdx n → (Fin n → ℝ)
  | none => 0
  | some (j, true) => fun r ↦ (smul_posSemidef hκ hP).choleskyLower j r
  | some (j, false) => fun r ↦ -((smul_posSemidef hκ hP).choleskyLower j r)

/-- Central sigma-point deviation vanishes identically. -/
@[simp]
lemma ukfDeviation_none {n : ℕ} (κ : ℝ) {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) (hκ : 0 ≤ (n : ℝ) + κ) :
    ukfDeviation κ hP hκ none = 0 := rfl

/-- Opposite-sign symmetry $\Delta \bm{Y}_{n+j} = -\Delta \bm{Y}_j$ of the sigma-point
deviations. -/
lemma ukfDeviation_some_false {n : ℕ} (κ : ℝ) {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) (hκ : 0 ≤ (n : ℝ) + κ) (j : Fin n) :
    ukfDeviation κ hP hκ (some (j, false)) = -ukfDeviation κ hP hκ (some (j, true)) := by
  ext r; rfl

/-- The sigma-point deviations sum to zero by pairwise cancellation. -/
theorem sum_ukfDeviation_eq_zero {n : ℕ} (κ : ℝ) {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) (hκ : 0 ≤ (n : ℝ) + κ) :
    ∑ i : SigmaPointIdx n, ukfDeviation κ hP hκ i = 0 := by
  rw [Fintype.sum_option, ukfDeviation_none, zero_add, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  simp [ukfDeviation_some_false]

/-- The $2n + 1$ Julier–Uhlmann sigma points $\bm{Y}_i = \widehat{\bm{Y}}^+ + \Delta \bm{Y}_i$. -/
def ukfSigmaPoint {n : ℕ} (κ : ℝ) (yHat : Fin n → ℝ) {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) (hκ : 0 ≤ (n : ℝ) + κ) (i : SigmaPointIdx n) : Fin n → ℝ :=
  yHat + ukfDeviation κ hP hκ i

/-- Definitional unfolding of `ukfSigmaPoint`. -/
lemma ukfSigmaPoint_def {n : ℕ} (κ : ℝ) (yHat : Fin n → ℝ) {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) (hκ : 0 ≤ (n : ℝ) + κ) :
    ukfSigmaPoint κ yHat hP hκ = fun i ↦ yHat + ukfDeviation κ hP hκ i := rfl

/-- Central sigma point equals $\widehat{\bm{Y}}^+$. -/
@[simp]
lemma ukfSigmaPoint_none {n : ℕ} (κ : ℝ) (yHat : Fin n → ℝ) {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) (hκ : 0 ≤ (n : ℝ) + κ) :
    ukfSigmaPoint κ yHat hP hκ none = yHat := by
  simp [ukfSigmaPoint]

/-- The weighted mean of the Julier–Uhlmann sigma points recovers $\widehat{\bm{Y}}^+$. -/
theorem ukf_weightedMean_eq {n : ℕ} (κ : ℝ) (yHat : Fin n → ℝ) {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) (hκ : 0 < (n : ℝ) + κ) :
    ∑ i : SigmaPointIdx n, ukfWeight n κ i • ukfSigmaPoint κ yHat hP hκ.le i = yHat := by
  have hne : (n : ℝ) + κ ≠ 0 := hκ.ne'
  simp only [ukfSigmaPoint, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul,
    sum_ukfWeight n κ hne, one_smul]
  rw [Fintype.sum_option, ukfDeviation_none, smul_zero, zero_add, Fintype.sum_prod_type]
  have htail : ∑ j : Fin n, ∑ b : Bool,
      ukfWeight n κ (some (j, b)) • ukfDeviation κ hP hκ.le (some (j, b)) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [ukfDeviation_some_false]
  rw [htail, add_zero]

/-- The weighted sample covariance of the Julier–Uhlmann sigma points recovers $P^+_{YY}$. -/
theorem ukf_weightedCov_eq {n : ℕ} (κ : ℝ) (yHat : Fin n → ℝ) {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) (hκ : 0 < (n : ℝ) + κ) :
    ∑ i : SigmaPointIdx n, ukfWeight n κ i •
      vecMulVec (ukfSigmaPoint κ yHat hP hκ.le i - yHat)
        (ukfSigmaPoint κ yHat hP hκ.le i - yHat) = P := by
  have hne : (n : ℝ) + κ ≠ 0 := hκ.ne'
  simp only [ukfSigmaPoint, add_sub_cancel_left]
  rw [Fintype.sum_option, ukfDeviation_none, vecMulVec_zero, smul_zero, zero_add,
    Fintype.sum_prod_type]
  set L := (smul_posSemidef hκ.le hP).choleskyLower
  have hLL : Lᵀ * L = ((n : ℝ) + κ) • P :=
    (smul_posSemidef hκ.le hP).transpose_choleskyLower_mul_self
  have hpair : ∀ j : Fin n,
      ∑ b : Bool, ukfWeight n κ (some (j, b)) •
        vecMulVec (ukfDeviation κ hP hκ.le (some (j, b)))
          (ukfDeviation κ hP hκ.le (some (j, b))) =
      ((n : ℝ) + κ)⁻¹ • vecMulVec (fun r ↦ L j r) (fun r ↦ L j r) := by
    intro j
    rw [Fintype.sum_bool, ukfDeviation_some_false, vecMulVec_neg, neg_vecMulVec, neg_neg]
    simp only [ukfWeight_some, ← add_smul, ukfDeviation]
    congr 1
    field_simp [hne]
    ring
  simp_rw [hpair, ← Finset.smul_sum]
  have hsum : ∑ j : Fin n, vecMulVec (fun r ↦ L j r) (fun r ↦ L j r) = Lᵀ * L := by
    ext r c
    simp only [Matrix.sum_apply, vecMulVec_apply, Matrix.mul_apply, Matrix.transpose_apply]
  rw [hsum, hLL, smul_smul, inv_mul_cancel₀ hne, one_smul]

end SigmaPoints

/-! ### 2. General weighted UT prediction and Kalman measurement-update operators -/

section UnscentedOperators

variable {ι : Type*} [Fintype ι] {n m : ℕ}

/-- Weighted mean $\widehat{\bm{Y}}^- = \sum_i W_i \bm{Y}_i$. -/
def weightedMean (w : ι → ℝ) (Y : ι → (Fin n → ℝ)) : Fin n → ℝ :=
  ∑ i, w i • Y i

/-- Definitional unfolding of `weightedMean`. -/
lemma weightedMean_def (w : ι → ℝ) (Y : ι → (Fin n → ℝ)) :
    weightedMean w Y = ∑ i, w i • Y i := rfl

/-- Weighted sample covariance $\bm{P}_{YY}^- = \sum_i W_i (\bm{Y}_i - \widehat{\bm{Y}}^-)
(\bm{Y}_i - \widehat{\bm{Y}}^-)^\top$. -/
def weightedCov (w : ι → ℝ) (Y : ι → (Fin n → ℝ)) : Matrix (Fin n) (Fin n) ℝ :=
  let μ := weightedMean w Y
  ∑ i, w i • vecMulVec (Y i - μ) (Y i - μ)

/-- Definitional unfolding of `weightedCov`. -/
lemma weightedCov_def (w : ι → ℝ) (Y : ι → (Fin n → ℝ)) :
    weightedCov w Y =
      ∑ i, w i • vecMulVec (Y i - weightedMean w Y) (Y i - weightedMean w Y) := rfl

/-- Weighted cross-covariance $\bm{P}_{YZ} = \sum_i W_i (\bm{Y}_i - \widehat{\bm{Y}}^-)
(\bm{Z}_i - \widehat{\bm{Z}}^-)^\top$. -/
def weightedCrossCov (w : ι → ℝ) (Y : ι → (Fin n → ℝ)) (Z : ι → (Fin m → ℝ)) :
    Matrix (Fin n) (Fin m) ℝ :=
  let μY := weightedMean w Y
  let μZ := weightedMean w Z
  ∑ i, w i • vecMulVec (Y i - μY) (Z i - μZ)

/-- Definitional unfolding of `weightedCrossCov`. -/
lemma weightedCrossCov_def (w : ι → ℝ) (Y : ι → (Fin n → ℝ)) (Z : ι → (Fin m → ℝ)) :
    weightedCrossCov w Y Z =
      ∑ i, w i • vecMulVec (Y i - weightedMean w Y) (Z i - weightedMean w Z) := rfl

/-- Unscented innovation covariance $\bm{S} = \sum_i W_i (\bm{Z}_i - \widehat{\bm{Z}}^-)
(\bm{Z}_i - \widehat{\bm{Z}}^-)^\top + \bm{R}$. -/
def utInnovCov (w : ι → ℝ) (Z : ι → (Fin m → ℝ)) (R : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  weightedCov w Z + R

/-- Definitional unfolding of `utInnovCov`. -/
lemma utInnovCov_def (w : ι → ℝ) (Z : ι → (Fin m → ℝ)) (R : Matrix (Fin m) (Fin m) ℝ) :
    utInnovCov w Z R = weightedCov w Z + R := rfl

/-- Unscented Kalman gain $\bm{K} = \bm{P}_{YZ} \bm{S}^{-1}$. -/
def utKalmanGain (P_YZ : Matrix (Fin n) (Fin m) ℝ) (S : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin n) (Fin m) ℝ :=
  P_YZ * S⁻¹

/-- Definitional unfolding of `utKalmanGain`. -/
lemma utKalmanGain_def (P_YZ : Matrix (Fin n) (Fin m) ℝ) (S : Matrix (Fin m) (Fin m) ℝ) :
    utKalmanGain P_YZ S = P_YZ * S⁻¹ := rfl

/-- Unscented posterior covariance $\bm{P}_{YY}^+ = \bm{P}_{YY}^- - \bm{K}\bm{S}\bm{K}^\top$. -/
def utPostCov (P_YY : Matrix (Fin n) (Fin n) ℝ) (K : Matrix (Fin n) (Fin m) ℝ)
    (S : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  P_YY - K * S * Kᵀ

/-- Definitional unfolding of `utPostCov`. -/
lemma utPostCov_def (P_YY : Matrix (Fin n) (Fin n) ℝ) (K : Matrix (Fin n) (Fin m) ℝ)
    (S : Matrix (Fin m) (Fin m) ℝ) :
    utPostCov P_YY K S = P_YY - K * S * Kᵀ := rfl

/-- Unscented posterior state estimate $\widehat{\bm{Y}}^+ = \widehat{\bm{Y}}^- +
\bm{K}(\bm{Z} - \widehat{\bm{Z}}^-)$. -/
def utPostMean (yMean : Fin n → ℝ) (K : Matrix (Fin n) (Fin m) ℝ)
    (zMeas zMean : Fin m → ℝ) : Fin n → ℝ :=
  yMean + K *ᵥ (zMeas - zMean)

/-- Definitional unfolding of `utPostMean`. -/
lemma utPostMean_def (yMean : Fin n → ℝ) (K : Matrix (Fin n) (Fin m) ℝ)
    (zMeas zMean : Fin m → ℝ) :
    utPostMean yMean K zMeas zMean = yMean + K *ᵥ (zMeas - zMean) := rfl

/-- For linear measurements $\bm{Z}_i = H \bm{Y}_i$, the unscented innovation covariance
matches `ProbabilityTheory.kalmanInnovCov`. -/
theorem utInnovCov_linear (w : ι → ℝ) (Y : ι → (Fin n → ℝ))
    (H : Matrix (Fin m) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) :
    utInnovCov w (fun i ↦ H *ᵥ Y i) R = ProbabilityTheory.kalmanInnovCov H R (weightedCov w Y) := by
  rw [utInnovCov_def, weightedCov_def, ProbabilityTheory.kalmanInnovCov_def, weightedCov_def]
  have hmean : weightedMean w (fun i ↦ H *ᵥ Y i) = H *ᵥ weightedMean w Y := by
    simp only [weightedMean_def, mulVec_sum, mulVec_smul]
  rw [hmean, Matrix.mul_sum, Matrix.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  ext r c
  simp only [← mulVec_sub, vecMulVec_apply, Matrix.mul_apply, Matrix.transpose_apply,
    mulVec, dotProduct]
  simp only [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  ring

/-- For linear measurements $\bm{Z}_i = H \bm{Y}_i$, the unscented Kalman gain matches
`ProbabilityTheory.kalmanFilterGain`. -/
theorem utKalmanGain_linear (w : ι → ℝ) (Y : ι → (Fin n → ℝ))
    (H : Matrix (Fin m) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) :
    utKalmanGain (weightedCrossCov w Y (fun i ↦ H *ᵥ Y i))
      (utInnovCov w (fun i ↦ H *ᵥ Y i) R) =
    ProbabilityTheory.kalmanFilterGain H R (weightedCov w Y) := by
  rw [utKalmanGain_def, utInnovCov_linear,
    ProbabilityTheory.kalmanFilterGain_eq_mul_inv_kalmanInnovCov]
  congr 1
  rw [weightedCrossCov_def, weightedCov_def]
  have hmean : weightedMean w (fun i ↦ H *ᵥ Y i) = H *ᵥ weightedMean w Y := by
    simp only [weightedMean_def, mulVec_sum, mulVec_smul]
  rw [hmean, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.smul_mul]
  congr 1
  ext r c
  simp only [← mulVec_sub, vecMulVec_apply, Matrix.mul_apply, Matrix.transpose_apply,
    mulVec, dotProduct]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  ring

end UnscentedOperators

/-! ### 3. Fourth-order Runge–Kutta step and SPUKF / ESPUKF sigma-point operators -/

section PropagationOperators

/-- Single step of the classical fourth-order Runge–Kutta (RK4) method from `t` to `t + δt`. -/
def rk4Step {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E → U → E) (ν : ℝ → U) (t δt : ℝ) (y : E) : E :=
  let k1 := f t y (ν t)
  let k2 := f (t + δt / 2) (y + (δt / 2) • k1) (ν (t + δt / 2))
  let k3 := f (t + δt / 2) (y + (δt / 2) • k2) (ν (t + δt / 2))
  let k4 := f (t + δt) (y + δt • k3) (ν (t + δt))
  y + (δt / 6) • (k1 + (2 : ℝ) • k2 + (2 : ℝ) • k3 + k4)

/-- Definitional unfolding of `rk4Step`. -/
lemma rk4Step_def {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E → U → E) (ν : ℝ → U) (t δt : ℝ) (y : E) :
    rk4Step f ν t δt y =
      let k1 := f t y (ν t)
      let k2 := f (t + δt / 2) (y + (δt / 2) • k1) (ν (t + δt / 2))
      let k3 := f (t + δt / 2) (y + (δt / 2) • k2) (ν (t + δt / 2))
      let k4 := f (t + δt) (y + δt • k3) (ν (t + δt))
      y + (δt / 6) • (k1 + (2 : ℝ) • k2 + (2 : ℝ) • k3 + k4) := rfl

/-- Multi-step RK4 integration using `h` uniform substeps of size `δt / h`. -/
def rk4MultiStep {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E → U → E) (ν : ℝ → U) (t δt : ℝ) (h : ℕ) (y₀ : E) : E :=
  Nat.rec y₀ (fun m ym ↦ rk4Step f ν (t + (m : ℝ) * (δt / (h : ℝ))) (δt / (h : ℝ)) ym) h

/-- Definitional unfolding of `rk4MultiStep`. -/
lemma rk4MultiStep_def {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E → U → E) (ν : ℝ → U) (t δt : ℝ) (h : ℕ) (y₀ : E) :
    rk4MultiStep f ν t δt h y₀ =
      Nat.rec y₀ (fun m ym ↦ rk4Step f ν (t + (m : ℝ) * (δt / (h : ℝ))) (δt / (h : ℝ)) ym) h := rfl

/-- SPUKF first-order Taylor approximation $G(\bm{y}_0) + D_{\Delta \bm{y}} G(\bm{y}_0)$. -/
def spukfApproxPoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : E → E) (y₀ Δy : E) : E :=
  G y₀ + fderiv ℝ G y₀ Δy

/-- Definitional unfolding of `spukfApproxPoint`. -/
lemma spukfApproxPoint_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : E → E) (y₀ Δy : E) :
    spukfApproxPoint G y₀ Δy = G y₀ + fderiv ℝ G y₀ Δy := rfl

/-- Complete family of $2n + 1$ SPUKF propagated sigma points: the central point is propagated
nonlinearly via `G y₀` while the $2n$ off-center points use `spukfApproxPoint`. -/
def spukfSigmaPoints {n : ℕ} (G : (Fin n → ℝ) → (Fin n → ℝ)) (y₀ : Fin n → ℝ)
    (ΔY : SigmaPointIdx n → (Fin n → ℝ)) : SigmaPointIdx n → (Fin n → ℝ)
  | none => G y₀
  | some p => spukfApproxPoint G y₀ (ΔY (some p))

/-- Central SPUKF sigma point equals `G y₀`. -/
@[simp]
lemma spukfSigmaPoints_none {n : ℕ} (G : (Fin n → ℝ) → (Fin n → ℝ)) (y₀ : Fin n → ℝ)
    (ΔY : SigmaPointIdx n → (Fin n → ℝ)) :
    spukfSigmaPoints G y₀ ΔY none = G y₀ := rfl

/-- Off-center SPUKF sigma point equals `spukfApproxPoint G y₀ (ΔY (some p))`. -/
@[simp]
lemma spukfSigmaPoints_some {n : ℕ} (G : (Fin n → ℝ) → (Fin n → ℝ)) (y₀ : Fin n → ℝ)
    (ΔY : SigmaPointIdx n → (Fin n → ℝ)) (p : Fin n × Bool) :
    spukfSigmaPoints G y₀ ΔY (some p) = spukfApproxPoint G y₀ (ΔY (some p)) := rfl

/-- For the linear autonomous propagator $G(\bm{y}) = \exp(\delta t\,\mathcal{J})\bm{y}$,
the Fréchet derivative at any $\bm{y}_0$ acts by $\exp(\delta t\,\mathcal{J})$. -/
theorem fderiv_exp_smul_mulVec {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) (δt : ℝ)
    (y₀ v : Fin n → ℝ) :
    fderiv ℝ (fun y : Fin n → ℝ ↦ NormedSpace.exp (δt • J) *ᵥ y) y₀ v =
      NormedSpace.exp (δt • J) *ᵥ v := by
  let L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
    (NormedSpace.exp (δt • J)).mulVecLin.toContinuousLinearMap
  have hL : (fun y : Fin n → ℝ ↦ NormedSpace.exp (δt • J) *ᵥ y) = L := rfl
  rw [hL, L.fderiv]
  rfl

/-- First-stage Richardson operator $N_1(\bm{v}) = G(\bm{y}_0) + DG(\bm{y}_0)(\bm{v})$. -/
def richardsonN1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : E → E) (y₀ v : E) : E :=
  G y₀ + fderiv ℝ G y₀ v

/-- Definitional unfolding of `richardsonN1`. -/
lemma richardsonN1_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : E → E) (y₀ v : E) :
    richardsonN1 G y₀ v = G y₀ + fderiv ℝ G y₀ v := rfl

/-- Two-step midpoint Richardson operator
$N_2(\bm{v}) = G(\bm{y}_0) + DG(\bm{y}_0)(\bm{v}/2) + DG(\bm{y}_0 + \bm{v}/2)(\bm{v}/2)$. -/
def richardsonN2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : E → E) (y₀ v : E) : E :=
  G y₀ + fderiv ℝ G y₀ ((2 : ℝ)⁻¹ • v) + fderiv ℝ G (y₀ + (2 : ℝ)⁻¹ • v) ((2 : ℝ)⁻¹ • v)

/-- Definitional unfolding of `richardsonN2`. -/
lemma richardsonN2_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : E → E) (y₀ v : E) :
    richardsonN2 G y₀ v =
      G y₀ + fderiv ℝ G y₀ ((2 : ℝ)⁻¹ • v) + fderiv ℝ G (y₀ + (2 : ℝ)⁻¹ • v) ((2 : ℝ)⁻¹ • v) := rfl

/-- Multi-dimensional Richardson extrapolation $2 N_2(\bm{v}) - N_1(\bm{v})$. -/
def richardsonExtrap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : E → E) (y₀ v : E) : E :=
  (2 : ℝ) • richardsonN2 G y₀ v - richardsonN1 G y₀ v

/-- Definitional unfolding of `richardsonExtrap`. -/
lemma richardsonExtrap_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : E → E) (y₀ v : E) :
    richardsonExtrap G y₀ v = (2 : ℝ) • richardsonN2 G y₀ v - richardsonN1 G y₀ v := rfl

/-- Complete family of $2n + 1$ ESPUKF propagated sigma points using `richardsonExtrap` on
off-center deviations. -/
def espukfSigmaPoints {n : ℕ} (G : (Fin n → ℝ) → (Fin n → ℝ)) (y₀ : Fin n → ℝ)
    (ΔY : SigmaPointIdx n → (Fin n → ℝ)) : SigmaPointIdx n → (Fin n → ℝ)
  | none => G y₀
  | some p => richardsonExtrap G y₀ (ΔY (some p))

/-- Central ESPUKF sigma point equals `G y₀`. -/
@[simp]
lemma espukfSigmaPoints_none {n : ℕ} (G : (Fin n → ℝ) → (Fin n → ℝ)) (y₀ : Fin n → ℝ)
    (ΔY : SigmaPointIdx n → (Fin n → ℝ)) :
    espukfSigmaPoints G y₀ ΔY none = G y₀ := rfl

/-- Off-center ESPUKF sigma point equals `richardsonExtrap G y₀ (ΔY (some p))`. -/
@[simp]
lemma espukfSigmaPoints_some {n : ℕ} (G : (Fin n → ℝ) → (Fin n → ℝ)) (y₀ : Fin n → ℝ)
    (ΔY : SigmaPointIdx n → (Fin n → ℝ)) (p : Fin n × Bool) :
    espukfSigmaPoints G y₀ ΔY (some p) = richardsonExtrap G y₀ (ΔY (some p)) := rfl

end PropagationOperators

end

end Papers.arxiv_1608_05497
