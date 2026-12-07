module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haiqi Liu, Xiaojing Shen, Zhiguo Wang,
   Fanqin Meng, Junfeng Wang, Pramod, Varshney, "Randomized Multiple Model Multiple Hypothesis
   Tracking", arXiv:2105.01379 (v1), https://arxiv.org/abs/2105.01379. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse

/-!
# Random Coefficient Matrices Kalman Filter — Algebraic Core

This module formalizes the deterministic algebraic core of the Random Coefficient Matrices Kalman
Filter (RCMKF) from Section 2.2 of *Randomized Multiple Model Multiple Hypothesis Tracking*
(`arXiv:2105.01379v1`) under standard Lean axioms: `Matrix.vecMulVec` outer-product identities,
discrete mixture mean/deviation matrices, effective process and measurement noise covariance
operators, state second-moment propagation, the recursive one-step filter update `rcmkfStep`,
and the `Matrix.pinv` Joseph-form completion-of-squares, Loewner, and trace optimality identities.

The full probability-space stochastic system (Eqs. 2.9–2.16 under Conditions 1–3), Appendix B
effective noise uncorrelatedness and second-moment derivations, and Proposition 1 global linear
minimum-variance recursive state estimation theorems for `rcmkfStep` are formalized in
`Papers.arxiv_2105_01379.StochasticRCMKF` and `Papers.arxiv_2105_01379.Proposition1LMMSE`.

## Main declarations

- `Papers.arxiv_2105_01379.rcmkfNextState`, `Papers.arxiv_2105_01379.rcmkfMeasurement`,
  `Papers.arxiv_2105_01379.meanStateMatrix`, `Papers.arxiv_2105_01379.meanMeasMatrix`,
  `Papers.arxiv_2105_01379.effectiveProcessNoise`, `Papers.arxiv_2105_01379.effectiveMeasNoise`,
  `Papers.arxiv_2105_01379.effectiveProcessCov`, `Papers.arxiv_2105_01379.effectiveMeasCov`,
  `Papers.arxiv_2105_01379.nextStateSecondMoment`,
  `Papers.arxiv_2105_01379.vecMulVec_effectiveProcessNoise_self`,
  `Papers.arxiv_2105_01379.vecMulVec_nextState_decomp`,
  `Papers.arxiv_2105_01379.initialStateSecondMoment`:
  random-coefficient algebraic operators and `Matrix.vecMulVec` second-moment formulas.
- `Papers.arxiv_2105_01379.RCMKFState`, `Papers.arxiv_2105_01379.rcmkfInitState`,
  `Papers.arxiv_2105_01379.rcmkfStep`, `Papers.arxiv_2105_01379.rcmkfPredState`,
  `Papers.arxiv_2105_01379.rcmkfPredCov`, `Papers.arxiv_2105_01379.rcmkfInnovCov`,
  `Papers.arxiv_2105_01379.rcmkfGain`, `Papers.arxiv_2105_01379.rcmkfUpdateState`,
  `Papers.arxiv_2105_01379.rcmkfUpdateCov`, `Papers.arxiv_2105_01379.josephPosteriorCov`,
  `Papers.arxiv_2105_01379.vecMulVec_rcmkfPredError`,
  `Papers.arxiv_2105_01379.vecMulVec_posteriorError_linearGain`,
  `Papers.arxiv_2105_01379.josephPosteriorCov_eq_updateCov_add_sq`,
  `Papers.arxiv_2105_01379.posSemidef_josephPosteriorCov_sub_updateCov`,
  `Papers.arxiv_2105_01379.trace_rcmkfUpdateCov_le_josephPosteriorCov`: recursive RCMKF step
  via `Matrix.pinv` and completion-of-squares, Loewner, and trace optimality.

## Source correspondence

- Section 2.2 (``), Proposition 1 (``,
  ``–``), and Appendix B (algebraic core).
-/

@[expose] public section

namespace Papers.arxiv_2105_01379

open Matrix BigOperators

/-! ### Section 2.2 & Appendix B: Random Coefficient Matrices Kalman Filter -/

section RandomCoeffSystem

variable {n m S M : Type*}

/-- Right matrix-vector action under `vecMulVec`: `u (B v)' = (u v') B'`. -/
private lemma vecMulVec_mulVec_right {α β γ : Type*} [Fintype β]
    (u : α → ℝ) (B : Matrix γ β ℝ) (v : β → ℝ) :
    vecMulVec u (B *ᵥ v) = vecMulVec u v * Bᵀ := by
  rw [← vecMul_transpose, ← vecMulVec_mul]

/-- State transition equation `x_{k+1} = F_k x_k + v_k`. -/
def rcmkfNextState [Fintype n] (F : Matrix n n ℝ) (x v : n → ℝ) : n → ℝ := F *ᵥ x + v
/-- Definitional expansion of `rcmkfNextState`. -/
@[simp, grind =] theorem rcmkfNextState_def [Fintype n] (F : Matrix n n ℝ) (x v : n → ℝ) :
    rcmkfNextState F x v = F *ᵥ x + v := rfl

/-- Measurement equation `z_{k+1} = H_{k+1} x_{k+1} + w_{k+1}`. -/
def rcmkfMeasurement [Fintype n] (H : Matrix m n ℝ) (x : n → ℝ) (w : m → ℝ) : m → ℝ := H *ᵥ x + w
/-- Definitional expansion of `rcmkfMeasurement`. -/
@[simp, grind =] theorem rcmkfMeasurement_def [Fintype n]
    (H : Matrix m n ℝ) (x : n → ℝ) (w : m → ℝ) : rcmkfMeasurement H x w = H *ᵥ x + w := rfl

/-- Mean state transition matrix `\overline{F} = E(F_k) = ∑_s P_s^f F_k^{(s)}`. -/
def meanStateMatrix [Fintype S] (Pf : S → ℝ) (Fk : S → Matrix n n ℝ) : Matrix n n ℝ :=
  ∑ s : S, Pf s • Fk s
/-- Definitional expansion of `meanStateMatrix`. -/
@[simp, grind =] theorem meanStateMatrix_def [Fintype S] (Pf : S → ℝ) (Fk : S → Matrix n n ℝ) :
    meanStateMatrix Pf Fk = ∑ s : S, Pf s • Fk s := rfl

/-- Mean measurement matrix `\overline{H} = E(H_{k+1}) = ∑_r P_r^h H_{k+1}^{(r)}`. -/
def meanMeasMatrix [Fintype M] (Ph : M → ℝ) (Hk : M → Matrix m n ℝ) : Matrix m n ℝ :=
  ∑ r : M, Ph r • Hk r
/-- Definitional expansion of `meanMeasMatrix`. -/
@[simp, grind =] theorem meanMeasMatrix_def [Fintype M] (Ph : M → ℝ) (Hk : M → Matrix m n ℝ) :
    meanMeasMatrix Ph Hk = ∑ r : M, Ph r • Hk r := rfl

/-- Centered random state transition matrix deviation `\widetilde{F}_k^{(s)}`. -/
def tildeStateMatrix [Fintype S] (Pf : S → ℝ) (Fk : S → Matrix n n ℝ) (s : S) : Matrix n n ℝ :=
  Fk s - meanStateMatrix Pf Fk
/-- Definitional expansion of `tildeStateMatrix`. -/
@[simp, grind =] theorem tildeStateMatrix_def [Fintype S]
    (Pf : S → ℝ) (Fk : S → Matrix n n ℝ) (s : S) :
    tildeStateMatrix Pf Fk s = Fk s - meanStateMatrix Pf Fk := rfl

/-- Centered random measurement matrix deviation `\widetilde{H}_{k+1}^{(r)}`. -/
def tildeMeasMatrix [Fintype M] (Ph : M → ℝ) (Hk : M → Matrix m n ℝ) (r : M) : Matrix m n ℝ :=
  Hk r - meanMeasMatrix Ph Hk
/-- Definitional expansion of `tildeMeasMatrix`. -/
@[simp, grind =] theorem tildeMeasMatrix_def [Fintype M]
    (Ph : M → ℝ) (Hk : M → Matrix m n ℝ) (r : M) :
    tildeMeasMatrix Ph Hk r = Hk r - meanMeasMatrix Ph Hk := rfl

/-- Effective process noise `\tilde{v}_k^{(s)} = v_k^{(s)} + \widetilde{F}_k^{(s)} x_k`. -/
def effectiveProcessNoise [Fintype n] [Fintype S]
    (Pf : S → ℝ) (Fk : S → Matrix n n ℝ) (s : S) (x v : n → ℝ) : n → ℝ :=
  v + tildeStateMatrix Pf Fk s *ᵥ x
/-- Definitional expansion of `effectiveProcessNoise`. -/
@[simp, grind =] theorem effectiveProcessNoise_def [Fintype n] [Fintype S]
    (Pf : S → ℝ) (Fk : S → Matrix n n ℝ) (s : S) (x v : n → ℝ) :
    effectiveProcessNoise Pf Fk s x v = v + tildeStateMatrix Pf Fk s *ᵥ x := rfl

/-- Effective measurement noise `\tilde{w}_{k+1}^{(r)}`. -/
def effectiveMeasNoise [Fintype n] [Fintype M]
    (Ph : M → ℝ) (Hk : M → Matrix m n ℝ) (r : M) (x : n → ℝ) (w : m → ℝ) : m → ℝ :=
  w + tildeMeasMatrix Ph Hk r *ᵥ x
/-- Definitional expansion of `effectiveMeasNoise`. -/
@[simp, grind =] theorem effectiveMeasNoise_def [Fintype n] [Fintype M]
    (Ph : M → ℝ) (Hk : M → Matrix m n ℝ) (r : M) (x : n → ℝ) (w : m → ℝ) :
    effectiveMeasNoise Ph Hk r x w = w + tildeMeasMatrix Ph Hk r *ᵥ x := rfl

/-- Decomposition of the random-coefficient state equation into mean transition plus effective
process noise. -/
theorem rcmkfNextState_eq_mean_add_effectiveProcessNoise [Fintype n] [Fintype S]
    (Pf : S → ℝ) (Fk : S → Matrix n n ℝ) (s : S) (x v : n → ℝ) :
    rcmkfNextState (Fk s) x v =
      meanStateMatrix Pf Fk *ᵥ x + effectiveProcessNoise Pf Fk s x v := by
  ext i; simp [rcmkfNextState, effectiveProcessNoise, tildeStateMatrix, sub_mulVec]; ring

/-- Decomposition of the random-coefficient measurement equation into mean measurement matrix plus
effective measurement noise. -/
theorem rcmkfMeasurement_eq_mean_add_effectiveMeasNoise [Fintype n] [Fintype M]
    (Ph : M → ℝ) (Hk : M → Matrix m n ℝ) (r : M) (x : n → ℝ) (w : m → ℝ) :
    rcmkfMeasurement (Hk r) x w =
      meanMeasMatrix Ph Hk *ᵥ x + effectiveMeasNoise Ph Hk r x w := by
  ext i; simp [rcmkfMeasurement, effectiveMeasNoise, tildeMeasMatrix, sub_mulVec]; ring

/-- The centered state transition matrix deviation has zero expectation when `∑_s P_s^f = 1`. -/
theorem sum_smul_tildeStateMatrix_eq_zero [Fintype S] (Pf : S → ℝ) (Fk : S → Matrix n n ℝ)
    (hPf : ∑ s : S, Pf s = 1) : ∑ s : S, Pf s • tildeStateMatrix Pf Fk s = 0 := by
  simp only [tildeStateMatrix_def, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hPf,
    one_smul, meanStateMatrix_def, sub_self]

/-- The centered measurement matrix deviation has zero expectation when `∑_r P_r^h = 1`. -/
theorem sum_smul_tildeMeasMatrix_eq_zero [Fintype M] (Ph : M → ℝ) (Hk : M → Matrix m n ℝ)
    (hPh : ∑ r : M, Ph r = 1) : ∑ r : M, Ph r • tildeMeasMatrix Ph Hk r = 0 := by
  simp only [tildeMeasMatrix_def, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hPh,
    one_smul, meanMeasMatrix_def, sub_self]

/-- Mean raw process noise covariance `\mathbf{Q}_k = ∑_s P_s^f \mathbf{Q}_k^{(s)}`. -/
def meanProcessCov [Fintype S] (Pf : S → ℝ) (Qk : S → Matrix n n ℝ) : Matrix n n ℝ :=
  ∑ s : S, Pf s • Qk s
/-- Definitional expansion of `meanProcessCov`. -/
@[simp, grind =] theorem meanProcessCov_def [Fintype S] (Pf : S → ℝ) (Qk : S → Matrix n n ℝ) :
    meanProcessCov Pf Qk = ∑ s : S, Pf s • Qk s := rfl

/-- Mean raw measurement noise covariance `\mathbf{R}_{k+1} = ∑_r P_r^h \mathbf{R}_{k+1}^{(r)}`. -/
def meanMeasCov [Fintype M] (Ph : M → ℝ) (Rk : M → Matrix m m ℝ) : Matrix m m ℝ :=
  ∑ r : M, Ph r • Rk r
/-- Definitional expansion of `meanMeasCov`. -/
@[simp, grind =] theorem meanMeasCov_def [Fintype M] (Ph : M → ℝ) (Rk : M → Matrix m m ℝ) :
    meanMeasCov Ph Rk = ∑ r : M, Ph r • Rk r := rfl

/-- Effective process noise covariance `\widetilde{\mathbf{Q}}_k`. -/
def effectiveProcessCov [Fintype n] [Fintype S] (Pf : S → ℝ) (Fk : S → Matrix n n ℝ)
    (Qk : S → Matrix n n ℝ) (Exx : Matrix n n ℝ) : Matrix n n ℝ :=
  ∑ s : S, Pf s • (Qk s + tildeStateMatrix Pf Fk s * Exx * (tildeStateMatrix Pf Fk s)ᵀ)
/-- Definitional expansion of `effectiveProcessCov`. -/
@[simp, grind =] theorem effectiveProcessCov_def [Fintype n] [Fintype S]
    (Pf : S → ℝ) (Fk : S → Matrix n n ℝ) (Qk : S → Matrix n n ℝ) (Exx : Matrix n n ℝ) :
    effectiveProcessCov Pf Fk Qk Exx =
      ∑ s : S, Pf s • (Qk s + tildeStateMatrix Pf Fk s * Exx * (tildeStateMatrix Pf Fk s)ᵀ) := rfl

/-- Effective measurement noise covariance `\widetilde{\mathbf{R}}_{k+1}`. -/
def effectiveMeasCov [Fintype n] [Fintype M] (Ph : M → ℝ) (Hk : M → Matrix m n ℝ)
    (Rk : M → Matrix m m ℝ) (ExxNext : Matrix n n ℝ) : Matrix m m ℝ :=
  ∑ r : M, Ph r • (Rk r + tildeMeasMatrix Ph Hk r * ExxNext * (tildeMeasMatrix Ph Hk r)ᵀ)
/-- Definitional expansion of `effectiveMeasCov`. -/
@[simp, grind =] theorem effectiveMeasCov_def [Fintype n] [Fintype M]
    (Ph : M → ℝ) (Hk : M → Matrix m n ℝ) (Rk : M → Matrix m m ℝ) (ExxNext : Matrix n n ℝ) :
    effectiveMeasCov Ph Hk Rk ExxNext =
      ∑ r : M, Ph r •
        (Rk r + tildeMeasMatrix Ph Hk r * ExxNext * (tildeMeasMatrix Ph Hk r)ᵀ) := rfl

/-- Decomposition of `effectiveProcessCov` into mean process noise covariance plus spread. -/
theorem effectiveProcessCov_eq_mean_add_spread [Fintype n] [Fintype S]
    (Pf : S → ℝ) (Fk : S → Matrix n n ℝ) (Qk : S → Matrix n n ℝ) (Exx : Matrix n n ℝ) :
    effectiveProcessCov Pf Fk Qk Exx =
      meanProcessCov Pf Qk +
        ∑ s : S, Pf s • (tildeStateMatrix Pf Fk s * Exx * (tildeStateMatrix Pf Fk s)ᵀ) := by
  simp only [effectiveProcessCov_def, meanProcessCov_def, smul_add, Finset.sum_add_distrib]

/-- Decomposition of `effectiveMeasCov` into mean measurement noise covariance plus spread. -/
theorem effectiveMeasCov_eq_mean_add_spread [Fintype n] [Fintype M]
    (Ph : M → ℝ) (Hk : M → Matrix m n ℝ) (Rk : M → Matrix m m ℝ) (ExxNext : Matrix n n ℝ) :
    effectiveMeasCov Ph Hk Rk ExxNext =
      meanMeasCov Ph Rk +
        ∑ r : M, Ph r • (tildeMeasMatrix Ph Hk r * ExxNext * (tildeMeasMatrix Ph Hk r)ᵀ) := by
  simp only [effectiveMeasCov_def, meanMeasCov_def, smul_add, Finset.sum_add_distrib]

/-- Pointwise outer-product expansion of `\tilde{v}_k (\tilde{v}_k)'`. -/
theorem vecMulVec_effectiveProcessNoise_self [Fintype n] [Fintype S]
    (Pf : S → ℝ) (Fk : S → Matrix n n ℝ) (s : S) (x v : n → ℝ) :
    vecMulVec (effectiveProcessNoise Pf Fk s x v) (effectiveProcessNoise Pf Fk s x v) =
      vecMulVec v v + vecMulVec v x * (tildeStateMatrix Pf Fk s)ᵀ +
        tildeStateMatrix Pf Fk s * vecMulVec x v +
        tildeStateMatrix Pf Fk s * vecMulVec x x * (tildeStateMatrix Pf Fk s)ᵀ := by
  simp only [effectiveProcessNoise_def, add_vecMulVec, vecMulVec_add, ← mul_vecMulVec,
    vecMulVec_mulVec_right, Matrix.mul_assoc]
  abel

/-- Symmetry of `effectiveProcessCov` when `Qk s` and `Exx` are symmetric. -/
theorem isSymm_effectiveProcessCov [Fintype n] [Fintype S] (Pf : S → ℝ) (Fk : S → Matrix n n ℝ)
    (Qk : S → Matrix n n ℝ) (Exx : Matrix n n ℝ)
    (hQ : ∀ s, (Qk s).IsSymm) (hExx : Exx.IsSymm) :
    (effectiveProcessCov Pf Fk Qk Exx).IsSymm := by
  rw [IsSymm, effectiveProcessCov_def, transpose_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [transpose_smul, transpose_add, (hQ s).eq, transpose_mul, transpose_mul, transpose_transpose,
    hExx.eq, Matrix.mul_assoc]

/-- Symmetry of `effectiveMeasCov` when `Rk r` and `ExxNext` are symmetric. -/
theorem isSymm_effectiveMeasCov [Fintype n] [Fintype M] (Ph : M → ℝ) (Hk : M → Matrix m n ℝ)
    (Rk : M → Matrix m m ℝ) (ExxNext : Matrix n n ℝ)
    (hR : ∀ r, (Rk r).IsSymm) (hExx : ExxNext.IsSymm) :
    (effectiveMeasCov Ph Hk Rk ExxNext).IsSymm := by
  rw [IsSymm, effectiveMeasCov_def, transpose_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [transpose_smul, transpose_add, (hR r).eq, transpose_mul, transpose_mul, transpose_transpose,
    hExx.eq, Matrix.mul_assoc]

/-- Positive semidefiniteness of `effectiveProcessCov`. -/
theorem posSemidef_effectiveProcessCov [Fintype n] [Fintype S] (Pf : S → ℝ) (Fk : S → Matrix n n ℝ)
    (Qk : S → Matrix n n ℝ) (Exx : Matrix n n ℝ)
    (hPf : ∀ s, 0 ≤ Pf s) (hQ : ∀ s, (Qk s).PosSemidef) (hExx : Exx.PosSemidef) :
    (effectiveProcessCov Pf Fk Qk Exx).PosSemidef := by
  rw [effectiveProcessCov_def]
  refine posSemidef_sum Finset.univ fun s _ ↦ ?_
  exact ((hQ s).add (hExx.mul_mul_conjTranspose_same (tildeStateMatrix Pf Fk s))).smul (hPf s)

/-- Positive semidefiniteness of `effectiveMeasCov`. -/
theorem posSemidef_effectiveMeasCov [Fintype n] [Fintype M]
    (Ph : M → ℝ) (Hk : M → Matrix m n ℝ) (Rk : M → Matrix m m ℝ) (ExxNext : Matrix n n ℝ)
    (hPh : ∀ r, 0 ≤ Ph r) (hR : ∀ r, (Rk r).PosSemidef) (hExx : ExxNext.PosSemidef) :
    (effectiveMeasCov Ph Hk Rk ExxNext).PosSemidef := by
  rw [effectiveMeasCov_def]
  refine posSemidef_sum Finset.univ fun r _ ↦ ?_
  exact ((hR r).add (hExx.mul_mul_conjTranspose_same (tildeMeasMatrix Ph Hk r))).smul (hPh r)

/-- Recursive state second-moment propagation
`E(x_{k+1} x_{k+1}') = \overline{F} E(x_k x_k') \overline{F}' + \widetilde{\mathbf{Q}}_k`. -/
def nextStateSecondMoment [Fintype n] [Fintype S] (Pf : S → ℝ) (Fk : S → Matrix n n ℝ)
    (Qk : S → Matrix n n ℝ) (Exx : Matrix n n ℝ) : Matrix n n ℝ :=
  meanStateMatrix Pf Fk * Exx * (meanStateMatrix Pf Fk)ᵀ + effectiveProcessCov Pf Fk Qk Exx
/-- Definitional expansion of `nextStateSecondMoment`. -/
@[simp, grind =] theorem nextStateSecondMoment_def [Fintype n] [Fintype S]
    (Pf : S → ℝ) (Fk : S → Matrix n n ℝ) (Qk : S → Matrix n n ℝ) (Exx : Matrix n n ℝ) :
    nextStateSecondMoment Pf Fk Qk Exx =
      meanStateMatrix Pf Fk * Exx * (meanStateMatrix Pf Fk)ᵀ +
        effectiveProcessCov Pf Fk Qk Exx := rfl

/-- Pointwise outer-product expansion of `x_{k+1} x_{k+1}'`. -/
theorem vecMulVec_nextState_decomp [Fintype n] (Fbar : Matrix n n ℝ) (x vTilde : n → ℝ) :
    vecMulVec (Fbar *ᵥ x + vTilde) (Fbar *ᵥ x + vTilde) =
      Fbar * vecMulVec x x * Fbarᵀ + Fbar * vecMulVec x vTilde +
        vecMulVec vTilde x * Fbarᵀ + vecMulVec vTilde vTilde := by
  simp only [add_vecMulVec, vecMulVec_add, ← mul_vecMulVec, vecMulVec_mulVec_right,
    Matrix.mul_assoc]
  abel

/-- Bias-variance matrix decomposition for random coefficient matrices when `∑_s P_s^f = 1`. -/
theorem mean_add_sum_tildeStateMatrix_quad_eq_sum_raw [Fintype n] [Fintype S]
    (Pf : S → ℝ) (Fk : S → Matrix n n ℝ) (Exx : Matrix n n ℝ) (hPf : ∑ s : S, Pf s = 1) :
    meanStateMatrix Pf Fk * Exx * (meanStateMatrix Pf Fk)ᵀ +
      ∑ s : S, Pf s • (tildeStateMatrix Pf Fk s * Exx * (tildeStateMatrix Pf Fk s)ᵀ) =
      ∑ s : S, Pf s • (Fk s * Exx * (Fk s)ᵀ) := by
  set Fbar := meanStateMatrix Pf Fk
  have hsumF : ∑ s : S, Pf s • Fk s = Fbar := rfl
  have hsumFT : ∑ s : S, Pf s • (Fk s)ᵀ = Fbarᵀ := by
    simp only [← transpose_smul, ← transpose_sum]; rfl
  have hexpand : ∀ s : S,
      Pf s • (tildeStateMatrix Pf Fk s * Exx * (tildeStateMatrix Pf Fk s)ᵀ) =
        Pf s • (Fk s * Exx * (Fk s)ᵀ) - (Pf s • Fk s) * Exx * Fbarᵀ -
          Fbar * Exx * (Pf s • (Fk s)ᵀ) + Pf s • (Fbar * Exx * Fbarᵀ) := by
    intro s; ext i j
    change (Pf s • ((Fk s - Fbar) * Exx * (Fk s - Fbar)ᵀ)) i j =
      (Pf s • (Fk s * Exx * (Fk s)ᵀ) - (Pf s • Fk s) * Exx * Fbarᵀ -
        Fbar * Exx * (Pf s • (Fk s)ᵀ) + Pf s • (Fbar * Exx * Fbarᵀ)) i j
    simp only [transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply]
    ring
  simp_rw [hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_smul, hPf,
    one_smul, ← Finset.sum_mul, ← Finset.mul_sum, hsumF, hsumFT]
  abel

/-- Equivalent raw-realization formula for the state second-moment recursion. -/
theorem nextStateSecondMoment_eq_sum_raw [Fintype n] [Fintype S]
    (Pf : S → ℝ) (Fk : S → Matrix n n ℝ) (Qk : S → Matrix n n ℝ) (Exx : Matrix n n ℝ)
    (hPf : ∑ s : S, Pf s = 1) :
    nextStateSecondMoment Pf Fk Qk Exx = ∑ s : S, Pf s • (Fk s * Exx * (Fk s)ᵀ + Qk s) := by
  rw [nextStateSecondMoment_def, effectiveProcessCov_eq_mean_add_spread, meanProcessCov_def]
  have hquad := mean_add_sum_tildeStateMatrix_quad_eq_sum_raw Pf Fk Exx hPf
  calc meanStateMatrix Pf Fk * Exx * (meanStateMatrix Pf Fk)ᵀ +
        (∑ s : S, Pf s • Qk s +
          ∑ s : S, Pf s • (tildeStateMatrix Pf Fk s * Exx * (tildeStateMatrix Pf Fk s)ᵀ))
      = (meanStateMatrix Pf Fk * Exx * (meanStateMatrix Pf Fk)ᵀ +
          ∑ s : S, Pf s • (tildeStateMatrix Pf Fk s * Exx * (tildeStateMatrix Pf Fk s)ᵀ)) +
        ∑ s : S, Pf s • Qk s := by abel
    _ = ∑ s : S, Pf s • (Fk s * Exx * (Fk s)ᵀ) + ∑ s : S, Pf s • Qk s := by rw [hquad]
    _ = ∑ s : S, Pf s • (Fk s * Exx * (Fk s)ᵀ + Qk s) := by
        simp only [smul_add, Finset.sum_add_distrib]

/-- Initial state second-moment formula `E(x_0 x_0') = E(x_0) E(x_0)' + \mathbf{P}_{0|0}`. -/
def initialStateSecondMoment (mu0 : n → ℝ) (P0 : Matrix n n ℝ) : Matrix n n ℝ :=
  vecMulVec mu0 mu0 + P0
/-- Definitional expansion of `initialStateSecondMoment`. -/
@[simp, grind =] theorem initialStateSecondMoment_def (mu0 : n → ℝ) (P0 : Matrix n n ℝ) :
    initialStateSecondMoment mu0 P0 = vecMulVec mu0 mu0 + P0 := rfl

/-- Algebraic derivation of `E(x_0 x_0') = \mu_0 \mu_0' + \mathbf{P}_{0|0}`. -/
theorem initialStateSecondMoment_from_centered_cov (x0 mu0 : n → ℝ) :
    vecMulVec mu0 mu0 + vecMulVec (x0 - mu0) (x0 - mu0) =
      vecMulVec x0 x0 - vecMulVec (x0 - mu0) mu0 - vecMulVec mu0 (x0 - mu0) := by
  ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, vecMulVec_apply, Pi.sub_apply]; ring

end RandomCoeffSystem

/-! ### Recursive RCMKF Equations and LMMSE Optimality via `Matrix.pinv` -/

section RCMKFFilter

variable {n m S M : Type*}

/-- One-step predicted state estimate `x_{k+1|k} = \overline{F} x_{k|k}`. -/
def rcmkfPredState [Fintype n] (Fbar : Matrix n n ℝ) (xEst : n → ℝ) : n → ℝ := Fbar *ᵥ xEst
/-- Definitional expansion of `rcmkfPredState`. -/
@[simp, grind =] theorem rcmkfPredState_def [Fintype n] (Fbar : Matrix n n ℝ) (xEst : n → ℝ) :
    rcmkfPredState Fbar xEst = Fbar *ᵥ xEst := rfl

/-- One-step predicted error covariance
`\mathbf{P}_{k+1|k} = \overline{F} \mathbf{P}_{k|k} \overline{F}' + \widetilde{\mathbf{Q}}_k`. -/
def rcmkfPredCov [Fintype n] (Fbar : Matrix n n ℝ) (P : Matrix n n ℝ) (Qtilde : Matrix n n ℝ) :
    Matrix n n ℝ := Fbar * P * Fbarᵀ + Qtilde
/-- Definitional expansion of `rcmkfPredCov`. -/
@[simp, grind =] theorem rcmkfPredCov_def [Fintype n]
    (Fbar : Matrix n n ℝ) (P : Matrix n n ℝ) (Qtilde : Matrix n n ℝ) :
    rcmkfPredCov Fbar P Qtilde = Fbar * P * Fbarᵀ + Qtilde := rfl

/-- Prior estimation error recursion. -/
theorem rcmkfPredError_eq [Fintype n] (Fbar : Matrix n n ℝ) (x xEst vTilde : n → ℝ) :
    (Fbar *ᵥ x + vTilde) - rcmkfPredState Fbar xEst = Fbar *ᵥ (x - xEst) + vTilde := by
  ext i; simp only [rcmkfPredState_def, Pi.sub_apply, Pi.add_apply, mulVec_sub]; ring

/-- Pointwise outer-product expansion of the prior estimation error. -/
theorem vecMulVec_rcmkfPredError [Fintype n] (Fbar : Matrix n n ℝ) (e vTilde : n → ℝ) :
    vecMulVec (Fbar *ᵥ e + vTilde) (Fbar *ᵥ e + vTilde) =
      rcmkfPredCov Fbar (vecMulVec e e) (vecMulVec vTilde vTilde) +
        Fbar * vecMulVec e vTilde + vecMulVec vTilde e * Fbarᵀ := by
  simp only [rcmkfPredCov_def, add_vecMulVec, vecMulVec_add, ← mul_vecMulVec,
    vecMulVec_mulVec_right, Matrix.mul_assoc]
  abel

/-- Symmetry of `rcmkfPredCov` when `P` and `Qtilde` are symmetric. -/
theorem isSymm_rcmkfPredCov [Fintype n] (Fbar : Matrix n n ℝ) (P Qtilde : Matrix n n ℝ)
    (hP : P.IsSymm) (hQ : Qtilde.IsSymm) : (rcmkfPredCov Fbar P Qtilde).IsSymm := by
  rw [IsSymm, rcmkfPredCov_def, transpose_add, transpose_mul, transpose_mul, transpose_transpose,
    hP.eq, hQ.eq, Matrix.mul_assoc]

/-- Positive semidefiniteness of `rcmkfPredCov` when `P` and `Qtilde` are positive semidefinite. -/
theorem posSemidef_rcmkfPredCov [Fintype n] (Fbar : Matrix n n ℝ) (P Qtilde : Matrix n n ℝ)
    (hP : P.PosSemidef) (hQ : Qtilde.PosSemidef) : (rcmkfPredCov Fbar P Qtilde).PosSemidef :=
  (hP.mul_mul_conjTranspose_same Fbar).add hQ

/-- Innovation covariance matrix
`\mathbf{S}_{k+1} = \overline{H} \mathbf{P}_{k+1|k} \overline{H}' + \widetilde{\mathbf{R}}_{k+1}`.
-/
def rcmkfInnovCov [Fintype n]
    (Hbar : Matrix m n ℝ) (Ppred : Matrix n n ℝ) (Rtilde : Matrix m m ℝ) : Matrix m m ℝ :=
  Hbar * Ppred * Hbarᵀ + Rtilde
/-- Definitional expansion of `rcmkfInnovCov`. -/
@[simp, grind =] theorem rcmkfInnovCov_def [Fintype n]
    (Hbar : Matrix m n ℝ) (Ppred : Matrix n n ℝ) (Rtilde : Matrix m m ℝ) :
    rcmkfInnovCov Hbar Ppred Rtilde = Hbar * Ppred * Hbarᵀ + Rtilde := rfl

/-- Symmetry of the innovation covariance matrix `rcmkfInnovCov`. -/
theorem isSymm_rcmkfInnovCov [Fintype n]
    (Hbar : Matrix m n ℝ) (Ppred : Matrix n n ℝ) (Rtilde : Matrix m m ℝ)
    (hP : Ppred.IsSymm) (hR : Rtilde.IsSymm) : (rcmkfInnovCov Hbar Ppred Rtilde).IsSymm := by
  rw [IsSymm, rcmkfInnovCov_def, transpose_add, transpose_mul, transpose_mul, transpose_transpose,
    hP.eq, hR.eq, Matrix.mul_assoc]

/-- Positive semidefiniteness of `rcmkfInnovCov`. -/
theorem posSemidef_rcmkfInnovCov [Fintype n]
    (Hbar : Matrix m n ℝ) (Ppred : Matrix n n ℝ) (Rtilde : Matrix m m ℝ)
    (hP : Ppred.PosSemidef) (hR : Rtilde.PosSemidef) :
    (rcmkfInnovCov Hbar Ppred Rtilde).PosSemidef :=
  (hP.mul_mul_conjTranspose_same Hbar).add hR

/-- Positive definiteness of `rcmkfInnovCov` when `Rtilde` is positive definite. -/
theorem posDef_rcmkfInnovCov [Fintype n]
    (Hbar : Matrix m n ℝ) (Ppred : Matrix n n ℝ) (Rtilde : Matrix m m ℝ)
    (hP : Ppred.PosSemidef) (hR : Rtilde.PosDef) : (rcmkfInnovCov Hbar Ppred Rtilde).PosDef :=
  PosDef.posSemidef_add (hP.mul_mul_conjTranspose_same Hbar) hR

/-- RCMKF Kalman gain matrix `\mathbf{K}_{k+1}` using `Matrix.pinv`. -/
noncomputable def rcmkfGain [Fintype n] [Fintype m]
    (Hbar : Matrix m n ℝ) (Ppred : Matrix n n ℝ) (Rtilde : Matrix m m ℝ) : Matrix n m ℝ :=
  Ppred * Hbarᵀ * (rcmkfInnovCov Hbar Ppred Rtilde).pinv
/-- Definitional expansion of `rcmkfGain`. -/
@[simp, grind =] theorem rcmkfGain_def [Fintype n] [Fintype m]
    (Hbar : Matrix m n ℝ) (Ppred : Matrix n n ℝ) (Rtilde : Matrix m m ℝ) :
    rcmkfGain Hbar Ppred Rtilde = Ppred * Hbarᵀ * (rcmkfInnovCov Hbar Ppred Rtilde).pinv := rfl

/-- When the innovation covariance is invertible, `rcmkfGain` uses the standard inverse. -/
theorem rcmkfGain_eq_mul_inv [Fintype n] [Fintype m] [DecidableEq m]
    (Hbar : Matrix m n ℝ) (Ppred : Matrix n n ℝ) (Rtilde : Matrix m m ℝ)
    (hUnit : IsUnit (rcmkfInnovCov Hbar Ppred Rtilde)) :
    rcmkfGain Hbar Ppred Rtilde = Ppred * Hbarᵀ * (rcmkfInnovCov Hbar Ppred Rtilde)⁻¹ := by
  rw [rcmkfGain_def, hUnit.pinv_eq_inv]

/-- Updated posterior state estimate
`x_{k+1|k+1} = x_{k+1|k} + \mathbf{K}_{k+1} (z_{k+1} - \overline{H} x_{k+1|k})`. -/
noncomputable def rcmkfUpdateState [Fintype n] [Fintype m]
    (Hbar : Matrix m n ℝ) (Ppred : Matrix n n ℝ) (Rtilde : Matrix m m ℝ)
    (xPred : n → ℝ) (z : m → ℝ) : n → ℝ :=
  xPred + rcmkfGain Hbar Ppred Rtilde *ᵥ (z - Hbar *ᵥ xPred)
/-- Definitional expansion of `rcmkfUpdateState`. -/
@[simp, grind =] theorem rcmkfUpdateState_def [Fintype n] [Fintype m]
    (Hbar : Matrix m n ℝ) (Ppred : Matrix n n ℝ) (Rtilde : Matrix m m ℝ)
    (xPred : n → ℝ) (z : m → ℝ) :
    rcmkfUpdateState Hbar Ppred Rtilde xPred z =
      xPred + rcmkfGain Hbar Ppred Rtilde *ᵥ (z - Hbar *ᵥ xPred) := rfl

/-- Updated posterior error covariance
`\mathbf{P}_{k+1|k+1} = (\mathbf{I} - \mathbf{K}_{k+1} \overline{H}) \mathbf{P}_{k+1|k}`. -/
noncomputable def rcmkfUpdateCov [Fintype n] [DecidableEq n] [Fintype m]
    (Hbar : Matrix m n ℝ) (Ppred : Matrix n n ℝ) (Rtilde : Matrix m m ℝ) : Matrix n n ℝ :=
  (1 - rcmkfGain Hbar Ppred Rtilde * Hbar) * Ppred
/-- Definitional expansion of `rcmkfUpdateCov`. -/
@[simp, grind =] theorem rcmkfUpdateCov_def [Fintype n] [DecidableEq n] [Fintype m]
    (Hbar : Matrix m n ℝ) (Ppred : Matrix n n ℝ) (Rtilde : Matrix m m ℝ) :
    rcmkfUpdateCov Hbar Ppred Rtilde = (1 - rcmkfGain Hbar Ppred Rtilde * Hbar) * Ppred := rfl

/-- Bundled recursive state of the Random Coefficient Matrices Kalman Filter at time step `k`. -/
@[ext]
structure RCMKFState (n : Type*) where
  /-- Posterior state estimate `\mathbf{x}_{k|k}`. -/
  xEst : n → ℝ
  /-- Posterior estimation error covariance `\mathbf{P}_{k|k}`. -/
  errCov : Matrix n n ℝ
  /-- State second-moment matrix `E(\mathbf{x}_k \mathbf{x}_k')`. -/
  secondMoment : Matrix n n ℝ

/-- Initial `RCMKFState` at `k = 0` from `E(\mathbf{x}_0) = \mu_0` and `\mathbf{P}_{0|0}`. -/
def rcmkfInitState (mu0 : n → ℝ) (P0 : Matrix n n ℝ) : RCMKFState n :=
  ⟨mu0, P0, initialStateSecondMoment mu0 P0⟩
/-- Initial state estimate of `rcmkfInitState`. -/
@[simp] theorem rcmkfInitState_xEst (mu0 : n → ℝ) (P0 : Matrix n n ℝ) :
    (rcmkfInitState mu0 P0).xEst = mu0 := rfl
/-- Initial error covariance of `rcmkfInitState`. -/
@[simp] theorem rcmkfInitState_errCov (mu0 : n → ℝ) (P0 : Matrix n n ℝ) :
    (rcmkfInitState mu0 P0).errCov = P0 := rfl
/-- Initial second moment of `rcmkfInitState`. -/
@[simp] theorem rcmkfInitState_secondMoment (mu0 : n → ℝ) (P0 : Matrix n n ℝ) :
    (rcmkfInitState mu0 P0).secondMoment = initialStateSecondMoment mu0 P0 := rfl

/-- Full one-step recursive update of the Random Coefficient Matrices Kalman Filter. -/
noncomputable def rcmkfStep [Fintype n] [DecidableEq n] [Fintype m] [Fintype S] [Fintype M]
    (Pf : S → ℝ) (Fk : S → Matrix n n ℝ) (Qk : S → Matrix n n ℝ)
    (Ph : M → ℝ) (Hk : M → Matrix m n ℝ) (Rk : M → Matrix m m ℝ)
    (st : RCMKFState n) (z : m → ℝ) : RCMKFState n :=
  let Fbar := meanStateMatrix Pf Fk
  let Hbar := meanMeasMatrix Ph Hk
  let Qtilde := effectiveProcessCov Pf Fk Qk st.secondMoment
  let ExxNext := nextStateSecondMoment Pf Fk Qk st.secondMoment
  let Rtilde := effectiveMeasCov Ph Hk Rk ExxNext
  let xPred := rcmkfPredState Fbar st.xEst
  let Ppred := rcmkfPredCov Fbar st.errCov Qtilde
  ⟨rcmkfUpdateState Hbar Ppred Rtilde xPred z, rcmkfUpdateCov Hbar Ppred Rtilde, ExxNext⟩

/-- Posterior estimation error for an arbitrary linear gain matrix `G`. -/
theorem posteriorError_linearGain_eq [Fintype n] [DecidableEq n] [Fintype m]
    (Hbar : Matrix m n ℝ) (G : Matrix n m ℝ) (xNext xPred : n → ℝ) (wTilde : m → ℝ) :
    xNext - (xPred + G *ᵥ ((Hbar *ᵥ xNext + wTilde) - Hbar *ᵥ xPred)) =
      (1 - G * Hbar) *ᵥ (xNext - xPred) - G *ᵥ wTilde := by
  ext i
  simp only [Pi.sub_apply, Pi.add_apply, sub_mulVec, one_mulVec, mulVec_mulVec, ← mulVec_sub,
    add_sub_right_comm, mulVec_add]
  ring

/-- Joseph posterior error covariance matrix for an arbitrary candidate gain matrix `G`. -/
def josephPosteriorCov [Fintype n] [DecidableEq n] [Fintype m]
    (Hbar : Matrix m n ℝ) (Ppred : Matrix n n ℝ) (Rtilde : Matrix m m ℝ) (G : Matrix n m ℝ) :
    Matrix n n ℝ := (1 - G * Hbar) * Ppred * (1 - G * Hbar)ᵀ + G * Rtilde * Gᵀ
/-- Definitional expansion of `josephPosteriorCov`. -/
@[simp, grind =] theorem josephPosteriorCov_def [Fintype n] [DecidableEq n] [Fintype m]
    (Hbar : Matrix m n ℝ) (Ppred : Matrix n n ℝ) (Rtilde : Matrix m m ℝ) (G : Matrix n m ℝ) :
    josephPosteriorCov Hbar Ppred Rtilde G =
      (1 - G * Hbar) * Ppred * (1 - G * Hbar)ᵀ + G * Rtilde * Gᵀ := rfl

/-- Pointwise outer-product expansion of the posterior error for gain `G`. -/
theorem vecMulVec_posteriorError_linearGain [Fintype n] [DecidableEq n] [Fintype m]
    (Hbar : Matrix m n ℝ) (G : Matrix n m ℝ) (ePred : n → ℝ) (wTilde : m → ℝ) :
    vecMulVec ((1 - G * Hbar) *ᵥ ePred - G *ᵥ wTilde)
        ((1 - G * Hbar) *ᵥ ePred - G *ᵥ wTilde) =
      josephPosteriorCov Hbar (vecMulVec ePred ePred) (vecMulVec wTilde wTilde) G -
        (1 - G * Hbar) * vecMulVec ePred wTilde * Gᵀ -
        G * vecMulVec wTilde ePred * (1 - G * Hbar)ᵀ := by
  simp only [josephPosteriorCov_def, sub_vecMulVec, vecMulVec_sub, ← mul_vecMulVec,
    vecMulVec_mulVec_right, Matrix.mul_assoc]
  abel

/-- Quadratic expansion of `josephPosteriorCov` in the gain matrix `G`. -/
theorem josephPosteriorCov_expand [Fintype n] [DecidableEq n] [Fintype m]
    (Hbar : Matrix m n ℝ) (Ppred : Matrix n n ℝ) (Rtilde : Matrix m m ℝ) (G : Matrix n m ℝ) :
    josephPosteriorCov Hbar Ppred Rtilde G =
      Ppred - G * Hbar * Ppred - Ppred * Hbarᵀ * Gᵀ +
        G * rcmkfInnovCov Hbar Ppred Rtilde * Gᵀ := by
  simp only [josephPosteriorCov_def, rcmkfInnovCov_def, transpose_sub, transpose_one,
    transpose_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  abel

/-- Over `ℝ`, the Moore–Penrose pseudoinverse of a symmetric matrix is symmetric. -/
theorem isSymm_pinv {k : Type*} [Fintype k] (A : Matrix k k ℝ) (hA : A.IsSymm) :
    A.pinv.IsSymm := by
  change (A.pinv)ᴴ = A.pinv; rw [← pinv_conjTranspose]; exact congrArg Matrix.pinv hA.eq

/-- When `Ppred` and `Rtilde` are positive semidefinite, `S * S.pinv` fixes `Hbar * Ppred`. -/
theorem rcmkfInnovCov_mul_pinv_mul_eq_of_posSemidef [Fintype n] [Fintype m]
    (Hbar : Matrix m n ℝ) (Ppred : Matrix n n ℝ) (Rtilde : Matrix m m ℝ)
    (hP : Ppred.PosSemidef) (hR : Rtilde.PosSemidef) :
    rcmkfInnovCov Hbar Ppred Rtilde * (rcmkfInnovCov Hbar Ppred Rtilde).pinv *
      (Hbar * Ppred) = Hbar * Ppred := by
  classical
  set S := rcmkfInnovCov Hbar Ppred Rtilde
  have hHP : (Hbar * Ppred * Hbarᵀ).PosSemidef := hP.mul_mul_conjTranspose_same Hbar
  have hker : ∀ u : m → ℝ, S *ᵥ u = 0 → Ppred *ᵥ (Hbarᵀ *ᵥ u) = 0 := by
    intro u hu
    have hsum : u ⬝ᵥ ((Hbar * Ppred * Hbarᵀ) *ᵥ u) + u ⬝ᵥ (Rtilde *ᵥ u) = 0 := by
      calc u ⬝ᵥ ((Hbar * Ppred * Hbarᵀ) *ᵥ u) + u ⬝ᵥ (Rtilde *ᵥ u)
          = u ⬝ᵥ (S *ᵥ u) := by simp only [S, rcmkfInnovCov_def, add_mulVec, dotProduct_add]
        _ = 0 := by rw [hu, dotProduct_zero]
    have h1 : 0 ≤ u ⬝ᵥ ((Hbar * Ppred * Hbarᵀ) *ᵥ u) := hHP.dotProduct_mulVec_nonneg u
    have h2 : 0 ≤ u ⬝ᵥ (Rtilde *ᵥ u) := hR.dotProduct_mulVec_nonneg u
    have hHP0 : u ⬝ᵥ ((Hbar * Ppred * Hbarᵀ) *ᵥ u) = 0 := by linarith
    have hquad : star (Hbarᵀ *ᵥ u) ⬝ᵥ (Ppred *ᵥ (Hbarᵀ *ᵥ u)) = 0 := by
      calc star (Hbarᵀ *ᵥ u) ⬝ᵥ (Ppred *ᵥ (Hbarᵀ *ᵥ u))
          = (u ᵥ* Hbar) ⬝ᵥ (Ppred *ᵥ (Hbarᵀ *ᵥ u)) := by rw [star_trivial, mulVec_transpose]
        _ = u ⬝ᵥ ((Hbar * Ppred * Hbarᵀ) *ᵥ u) := by
              rw [← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
        _ = 0 := hHP0
    exact (hP.dotProduct_mulVec_zero_iff).mp hquad
  have hSSSymm : (S * S.pinv)ᵀ = S * S.pinv := isHermitian_mul_pinv S
  have hSSymm : S.IsSymm := isSymm_rcmkfInnovCov Hbar Ppred Rtilde hP.isHermitian hR.isHermitian
  have hSPinvSymm : S.pinv.IsSymm := isSymm_pinv S hSSymm
  have hSSS : S * (S * S.pinv) = S := by
    calc S * (S * S.pinv) = S * (S * S.pinv)ᵀ := by rw [hSSSymm]
      _ = S * S.pinv * S := by rw [transpose_mul, hSPinvSymm.eq, hSSymm.eq, ← Matrix.mul_assoc]
      _ = S := Matrix.mul_pinv_mul_self S
  have hAnn : (Ppred * Hbarᵀ) * (1 - S * S.pinv) = 0 := by
    refine Matrix.toLin'.injective (LinearMap.ext fun v ↦ ?_)
    simp only [Matrix.toLin'_apply, zero_mulVec, ← mulVec_mulVec]
    apply hker
    rw [mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one, hSSS, sub_self, zero_mulVec]
  have hAnnT := congrArg transpose hAnn
  have hPSymm : Ppredᵀ = Ppred := hP.isHermitian
  rw [transpose_zero, transpose_mul, transpose_sub, transpose_one, hSSSymm, transpose_mul,
    transpose_transpose, hPSymm, Matrix.sub_mul, Matrix.one_mul] at hAnnT
  exact (sub_eq_zero.mp hAnnT).symm

/-- When the innovation covariance `S` is invertible, `S * S.pinv * (Hbar * Ppred) = Hbar * Ppred`.
-/
theorem rcmkfInnovCov_mul_pinv_mul_eq_of_isUnit [Fintype n] [Fintype m] [DecidableEq m]
    (Hbar : Matrix m n ℝ) (Ppred : Matrix n n ℝ) (Rtilde : Matrix m m ℝ)
    (hUnit : IsUnit (rcmkfInnovCov Hbar Ppred Rtilde)) :
    rcmkfInnovCov Hbar Ppred Rtilde * (rcmkfInnovCov Hbar Ppred Rtilde).pinv *
      (Hbar * Ppred) = Hbar * Ppred := by
  set S := rcmkfInnovCov Hbar Ppred Rtilde
  have hdet : IsUnit S.det := (isUnit_iff_isUnit_det S).mp hUnit
  rw [hUnit.pinv_eq_inv, S.mul_nonsing_inv hdet, Matrix.one_mul]

/-- Normal-equation identity `K_{k+1} S_{k+1} = P_{k+1|k} \overline{H}'` for the RCMKF gain. -/
theorem rcmkfGain_mul_innovCov [Fintype n] [Fintype m]
    (Hbar : Matrix m n ℝ) (Ppred : Matrix n n ℝ) (Rtilde : Matrix m m ℝ)
    (hP : Ppred.IsSymm) (hR : Rtilde.IsSymm)
    (hRange : rcmkfInnovCov Hbar Ppred Rtilde *
      (rcmkfInnovCov Hbar Ppred Rtilde).pinv * (Hbar * Ppred) = Hbar * Ppred) :
    rcmkfGain Hbar Ppred Rtilde * rcmkfInnovCov Hbar Ppred Rtilde = Ppred * Hbarᵀ := by
  set S := rcmkfInnovCov Hbar Ppred Rtilde
  have hSSymm : S.IsSymm := isSymm_rcmkfInnovCov Hbar Ppred Rtilde hP hR
  have hSPinvSymm : S.pinv.IsSymm := isSymm_pinv S hSSymm
  have hT := congrArg transpose hRange
  rw [transpose_mul, transpose_mul, transpose_mul, hP.eq, hSPinvSymm.eq, hSSymm.eq] at hT
  simpa only [rcmkfGain_def, S, Matrix.mul_assoc] using hT

/-- Symmetric quadratic gain identity `K_{k+1} S_{k+1} K_{k+1}' = K_{k+1} \overline{H} P_{k+1|k}`.
-/
theorem rcmkfGain_mul_innovCov_mul_transpose [Fintype n] [Fintype m]
    (Hbar : Matrix m n ℝ) (Ppred : Matrix n n ℝ) (Rtilde : Matrix m m ℝ)
    (hP : Ppred.IsSymm) (hR : Rtilde.IsSymm) :
    rcmkfGain Hbar Ppred Rtilde * rcmkfInnovCov Hbar Ppred Rtilde *
        (rcmkfGain Hbar Ppred Rtilde)ᵀ =
      rcmkfGain Hbar Ppred Rtilde * Hbar * Ppred := by
  set S := rcmkfInnovCov Hbar Ppred Rtilde
  have hSSymm : S.IsSymm := isSymm_rcmkfInnovCov Hbar Ppred Rtilde hP hR
  have hSPinvSymm : S.pinv.IsSymm := isSymm_pinv S hSSymm
  calc rcmkfGain Hbar Ppred Rtilde * S * (rcmkfGain Hbar Ppred Rtilde)ᵀ
      = Ppred * Hbarᵀ * S.pinv * S * (S.pinvᵀ * Hbar * Ppredᵀ) := by
          simp only [rcmkfGain_def, S, transpose_mul, transpose_transpose, Matrix.mul_assoc]
    _ = Ppred * Hbarᵀ * (S.pinv * S * S.pinv) * Hbar * Ppred := by
          rw [hSPinvSymm.eq, hP.eq]; simp only [Matrix.mul_assoc]
    _ = rcmkfGain Hbar Ppred Rtilde * Hbar * Ppred := by
          rw [Matrix.pinv_mul_self_mul_pinv]; simp only [rcmkfGain_def, S, Matrix.mul_assoc]

/-- Equivalent symmetric form of the RCMKF updated error covariance. -/
theorem rcmkfUpdateCov_eq_sub_quad [Fintype n] [DecidableEq n] [Fintype m]
    (Hbar : Matrix m n ℝ) (Ppred : Matrix n n ℝ) (Rtilde : Matrix m m ℝ)
    (hP : Ppred.IsSymm) (hR : Rtilde.IsSymm) :
    rcmkfUpdateCov Hbar Ppred Rtilde =
      Ppred - rcmkfGain Hbar Ppred Rtilde * rcmkfInnovCov Hbar Ppred Rtilde *
        (rcmkfGain Hbar Ppred Rtilde)ᵀ := by
  rw [rcmkfUpdateCov_def, Matrix.sub_mul, Matrix.one_mul,
    rcmkfGain_mul_innovCov_mul_transpose Hbar Ppred Rtilde hP hR]

/-- Evaluating the Joseph posterior error covariance at `G = K_{k+1}` recovers `rcmkfUpdateCov`. -/
theorem josephPosteriorCov_rcmkfGain [Fintype n] [DecidableEq n] [Fintype m]
    (Hbar : Matrix m n ℝ) (Ppred : Matrix n n ℝ) (Rtilde : Matrix m m ℝ)
    (hP : Ppred.IsSymm) (hR : Rtilde.IsSymm)
    (hRange : rcmkfInnovCov Hbar Ppred Rtilde *
      (rcmkfInnovCov Hbar Ppred Rtilde).pinv * (Hbar * Ppred) = Hbar * Ppred) :
    josephPosteriorCov Hbar Ppred Rtilde (rcmkfGain Hbar Ppred Rtilde) =
      rcmkfUpdateCov Hbar Ppred Rtilde := by
  set K := rcmkfGain Hbar Ppred Rtilde
  set S := rcmkfInnovCov Hbar Ppred Rtilde
  have hKS : K * S = Ppred * Hbarᵀ := rcmkfGain_mul_innovCov Hbar Ppred Rtilde hP hR hRange
  have hKSK : K * S * Kᵀ = K * Hbar * Ppred :=
    rcmkfGain_mul_innovCov_mul_transpose Hbar Ppred Rtilde hP hR
  have hPHK : Ppred * Hbarᵀ * Kᵀ = K * Hbar * Ppred := by rw [← hKS, hKSK]
  rw [josephPosteriorCov_expand, rcmkfUpdateCov_def, Matrix.sub_mul, Matrix.one_mul]
  change Ppred - K * Hbar * Ppred - Ppred * Hbarᵀ * Kᵀ + K * S * Kᵀ = Ppred - K * Hbar * Ppred
  rw [hPHK, hKSK]; abel

/-- **Completion-of-Squares Theorem for the RCMKF Posterior Error Covariance.** -/
theorem josephPosteriorCov_eq_updateCov_add_sq [Fintype n] [DecidableEq n] [Fintype m]
    (Hbar : Matrix m n ℝ) (Ppred : Matrix n n ℝ) (Rtilde : Matrix m m ℝ) (G : Matrix n m ℝ)
    (hP : Ppred.IsSymm) (hR : Rtilde.IsSymm)
    (hRange : rcmkfInnovCov Hbar Ppred Rtilde *
      (rcmkfInnovCov Hbar Ppred Rtilde).pinv * (Hbar * Ppred) = Hbar * Ppred) :
    josephPosteriorCov Hbar Ppred Rtilde G =
      rcmkfUpdateCov Hbar Ppred Rtilde +
        (G - rcmkfGain Hbar Ppred Rtilde) * rcmkfInnovCov Hbar Ppred Rtilde *
          (G - rcmkfGain Hbar Ppred Rtilde)ᵀ := by
  set K := rcmkfGain Hbar Ppred Rtilde
  set S := rcmkfInnovCov Hbar Ppred Rtilde
  have hSSymm : S.IsSymm := isSymm_rcmkfInnovCov Hbar Ppred Rtilde hP hR
  have hKS : K * S = Ppred * Hbarᵀ := rcmkfGain_mul_innovCov Hbar Ppred Rtilde hP hR hRange
  have hSKT : S * Kᵀ = Hbar * Ppred := by
    have hT := congrArg transpose hKS
    rwa [transpose_mul, hSSymm.eq, transpose_mul, transpose_transpose, hP.eq] at hT
  have hUpd : rcmkfUpdateCov Hbar Ppred Rtilde = Ppred - K * S * Kᵀ :=
    rcmkfUpdateCov_eq_sub_quad Hbar Ppred Rtilde hP hR
  rw [josephPosteriorCov_expand, hUpd, transpose_sub]
  change Ppred - G * Hbar * Ppred - Ppred * Hbarᵀ * Gᵀ + G * S * Gᵀ =
    (Ppred - K * S * Kᵀ) + (G - K) * S * (Gᵀ - Kᵀ)
  have hGSKT : G * (Hbar * Ppred) = G * S * Kᵀ := by rw [← hSKT, Matrix.mul_assoc]
  have hKSGT : (Ppred * Hbarᵀ) * Gᵀ = K * S * Gᵀ := by rw [← hKS]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc] at hGSKT hKSGT ⊢
  rw [hGSKT, hKSGT]; abel

/-- Unconditional completion-of-squares identity when `Ppred` and `Rtilde` are positive
semidefinite. -/
theorem josephPosteriorCov_eq_updateCov_add_sq_of_posSemidef
    [Fintype n] [DecidableEq n] [Fintype m]
    (Hbar : Matrix m n ℝ) (Ppred : Matrix n n ℝ) (Rtilde : Matrix m m ℝ) (G : Matrix n m ℝ)
    (hP : Ppred.PosSemidef) (hR : Rtilde.PosSemidef) :
    josephPosteriorCov Hbar Ppred Rtilde G =
      rcmkfUpdateCov Hbar Ppred Rtilde +
        (G - rcmkfGain Hbar Ppred Rtilde) * rcmkfInnovCov Hbar Ppred Rtilde *
          (G - rcmkfGain Hbar Ppred Rtilde)ᵀ :=
  josephPosteriorCov_eq_updateCov_add_sq Hbar Ppred Rtilde G hP.isHermitian hR.isHermitian
    (rcmkfInnovCov_mul_pinv_mul_eq_of_posSemidef Hbar Ppred Rtilde hP hR)

/-- Positive semidefiniteness of the updated error covariance `rcmkfUpdateCov`. -/
theorem posSemidef_rcmkfUpdateCov [Fintype n] [DecidableEq n] [Fintype m]
    (Hbar : Matrix m n ℝ) (Ppred : Matrix n n ℝ) (Rtilde : Matrix m m ℝ)
    (hP : Ppred.PosSemidef) (hR : Rtilde.PosSemidef) :
    (rcmkfUpdateCov Hbar Ppred Rtilde).PosSemidef := by
  rw [← josephPosteriorCov_rcmkfGain Hbar Ppred Rtilde hP.isHermitian hR.isHermitian
    (rcmkfInnovCov_mul_pinv_mul_eq_of_posSemidef Hbar Ppred Rtilde hP hR)]
  exact (hP.mul_mul_conjTranspose_same _).add (hR.mul_mul_conjTranspose_same _)

/-- **Loewner Positive-Semidefinite Optimality of the RCMKF Gain.** -/
theorem posSemidef_josephPosteriorCov_sub_updateCov [Fintype n] [DecidableEq n] [Fintype m]
    (Hbar : Matrix m n ℝ) (Ppred : Matrix n n ℝ) (Rtilde : Matrix m m ℝ) (G : Matrix n m ℝ)
    (hP : Ppred.PosSemidef) (hR : Rtilde.PosSemidef) :
    (josephPosteriorCov Hbar Ppred Rtilde G - rcmkfUpdateCov Hbar Ppred Rtilde).PosSemidef := by
  rw [josephPosteriorCov_eq_updateCov_add_sq_of_posSemidef Hbar Ppred Rtilde G hP hR,
    add_sub_cancel_left]
  exact (posSemidef_rcmkfInnovCov Hbar Ppred Rtilde hP hR).mul_mul_conjTranspose_same
    (G - rcmkfGain Hbar Ppred Rtilde)

/-- **Minimum Mean-Squared Error Trace Optimality of the RCMKF Gain.** -/
theorem trace_rcmkfUpdateCov_le_josephPosteriorCov [Fintype n] [DecidableEq n] [Fintype m]
    (Hbar : Matrix m n ℝ) (Ppred : Matrix n n ℝ) (Rtilde : Matrix m m ℝ) (G : Matrix n m ℝ)
    (hP : Ppred.PosSemidef) (hR : Rtilde.PosSemidef) :
    (rcmkfUpdateCov Hbar Ppred Rtilde).trace ≤
      (josephPosteriorCov Hbar Ppred Rtilde G).trace := by
  have htr : 0 ≤ (josephPosteriorCov Hbar Ppred Rtilde G -
      rcmkfUpdateCov Hbar Ppred Rtilde).trace :=
    (posSemidef_josephPosteriorCov_sub_updateCov Hbar Ppred Rtilde G hP hR).trace_nonneg
  rw [trace_sub] at htr; linarith

end RCMKFFilter

end Papers.arxiv_2105_01379
