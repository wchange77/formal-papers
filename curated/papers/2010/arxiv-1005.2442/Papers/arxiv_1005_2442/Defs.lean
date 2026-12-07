module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yilin Mo and Bruno Sinopoli, "Towards Finding the Critical Value for Kalman Filtering with
Intermittent Observations", arXiv:1005.2442 (v1), https://arxiv.org/abs/1005.2442v1. Original paper
copyright (c) 2010 the authors, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.Matrix.SimilarityNorm
public import PaperLib.Optimization.Control.DiscreteLyapunov.Basic
public import PaperLib.Probability.Filtering.KalmanRecursion
public import PaperLib.Probability.Independence.IIDSample
public import Mathlib.NumberTheory.Real.Irrational

import PaperLib.LinearAlgebra.Matrix.Woodbury
import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Foundations for Critical Arrival Probability of the Intermittent Kalman Filter

Foundational definitions and properties for Yilin Mo and Bruno Sinopoli, *Towards Finding the
Critical Value for Kalman Filtering with Intermittent Observations* (`arXiv:1005.2442v1`).

## Main declarations (`namespace Papers.arxiv_1005_2442`)

- **Loewner order**: `posSemidef_inv_sub_inv_of_posDef`, `inv_le_inv_of_posDef`,
  `posSemidef_le_re_trace_smul_one`, `posSemidef_map_ofReal`, `posDef_map_ofReal`.
- **Intermittent Riccati**: `intermittentKalmanStep`, `intermittentRiccati`,
  `intermittentKalmanStep_true_eq_kalmanCovarianceStep`, `intermittentRiccati_mono`,
  `intermittentRiccati_smul`, `intermittentRiccati_conj`.
- **Bernoulli expectation & critical thresholds**: `bernoulliBoolMeasure`, `bernoulliPrefixProb`,
  `expectedIntermittentRiccati`, `integral_intermittentRiccati_eq_expected`,
  `IsExpectedRiccatiBounded`, `criticalArrivalProb`, `uniformCriticalArrivalProb`,
  `normalizedCriticalProb`, `criticalArrivalProb_map_ofReal`,
  `uniformCriticalArrivalProb_map_ofReal`.
- **Blocks, non-degeneracy & detectability**: `blockMatrix`, `blockObs`, `IsEquiblock`,
  `maxEquiblockDim`, `IsOneStepObservable`, `IsDegenerateEquiblock`, `IsNonDegenerateSystem`,
  `IsUnstableCritNonDegenerateSystem`, `IsComplexDetectable`, `isDetectable_isComplexDetectable`.
- **Modified Dirichlet**: `modifiedDirichlet`, `modifiedDirichlet_eq_zero_of_irrational`,
  `modifiedDirichlet_rat`, `modifiedDirichlet_int_div`.

## Source correspondence (`journal2009kalman.tex`)

Sections II–III (`\label{sec:formulation}`, `\eqref{eq:recursive}`).

## Formalization Notes: None.
-/

@[expose] public section

namespace Papers.arxiv_1005_2442

open Filter MeasureTheory Matrix ProbabilityTheory
open scoped BigOperators ComplexOrder MatrixOrder Topology

/-! ### 1. Matrix Loewner Order, Complexification, and Trace Bounds -/

private lemma ofReal_nonneg_rclike {𝕜 : Type*} [RCLike 𝕜] {r : ℝ} (hr : 0 ≤ r) :
    (0 : 𝕜) ≤ (r : 𝕜) := by
  rw [RCLike.nonneg_iff]; exact ⟨by simpa [RCLike.ofReal_re] using hr, by simp⟩
private lemma ofReal_pos_rclike {𝕜 : Type*} [RCLike 𝕜] {r : ℝ} (hr : 0 < r) :
    (0 : 𝕜) < (r : 𝕜) := by
  rw [RCLike.pos_iff]; exact ⟨by simpa [RCLike.ofReal_re] using hr, by simp⟩

/-- **Loewner antitone inversion** over `[RCLike 𝕜]`: `A.PosDef` and `(B - A).PosSemidef` imply
`(A⁻¹ - B⁻¹).PosSemidef`. -/
theorem posSemidef_inv_sub_inv_of_posDef {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]
    {A B : Matrix n n 𝕜} (hA : A.PosDef) (hBA : (B - A).PosSemidef) : (A⁻¹ - B⁻¹).PosSemidef := by
  have hB : B.PosDef := add_sub_cancel A B ▸ hA.add_posSemidef hBA
  cases hA.inv.isUnit.nonempty_invertible; cases hB.isUnit.nonempty_invertible
  have hblk : (fromBlocks B (1 : Matrix n n 𝕜) (1 : Matrix n n 𝕜)ᴴ A⁻¹).PosSemidef := by
    refine (PosDef.fromBlocks₂₂ B 1 hA.inv).mpr ?_
    simpa only [conjTranspose_one, Matrix.one_mul, Matrix.mul_one,
      nonsing_inv_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hA.isUnit)] using hBA
  simpa only [conjTranspose_one, Matrix.one_mul, Matrix.mul_one] using
    (PosDef.fromBlocks₁₁ 1 A⁻¹ hB).mp hblk

theorem inv_le_inv_of_posDef {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]
    {A B : Matrix n n 𝕜} (hA : A.PosDef) (hAB : A ≤ B) : B⁻¹ ≤ A⁻¹ :=
  posSemidef_inv_sub_inv_of_posDef hA hAB

/-- Every `A.PosSemidef` over `[RCLike 𝕜]` satisfies
`((RCLike.re A.trace : 𝕜) • 1 - A).PosSemidef`. -/
theorem posSemidef_re_trace_smul_one_sub {n 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [RCLike 𝕜] {A : Matrix n n 𝕜} (hA : A.PosSemidef) :
    ((RCLike.re A.trace : 𝕜) • (1 : Matrix n n 𝕜) - A).PosSemidef := by
  let U : Matrix n n 𝕜 := (hA.isHermitian.eigenvectorUnitary : Matrix n n 𝕜)
  have hUU : U * Uᴴ = 1 := by
    simpa [U, star_eq_conjTranspose] using Unitary.coe_mul_star_self hA.1.eigenvectorUnitary
  have hspec : A = U * diagonal (RCLike.ofReal ∘ hA.1.eigenvalues) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using hA.1.spectral_theorem
  have htr : RCLike.re A.trace = ∑ j : n, hA.1.eigenvalues j := by
    rw [hA.1.trace_eq_sum_eigenvalues, map_sum]; simp
  have hdiff : (RCLike.re A.trace : 𝕜) • (1 : Matrix n n 𝕜) - A = U * diagonal
      (fun i ↦ ((RCLike.re A.trace - hA.1.eigenvalues i : ℝ) : 𝕜)) * Uᴴ := by
    rw [show (RCLike.re A.trace : 𝕜) • (1 : Matrix n n 𝕜) =
      U * diagonal (fun _ ↦ (RCLike.re A.trace : 𝕜)) * Uᴴ by
      rw [← smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hUU]]
    nth_rw 2 [hspec]; rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2; ext i j; by_cases hij : i = j <;> simp [hij, RCLike.ofReal_sub]
  rw [hdiff]; refine PosSemidef.mul_mul_conjTranspose_same ?_ U
  rw [posSemidef_diagonal_iff]; refine fun i ↦ ofReal_nonneg_rclike (sub_nonneg.mpr ?_)
  rw [htr]; exact Finset.single_le_sum (fun j _ ↦ hA.eigenvalues_nonneg j) (Finset.mem_univ i)

theorem posSemidef_le_re_trace_smul_one {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) : A ≤ (RCLike.re A.trace : 𝕜) • (1 : Matrix n n 𝕜) :=
  posSemidef_re_trace_smul_one_sub hA

/-- Complexification `Matrix.map Complex.ofRealHom` preserves `PosSemidef`. -/
theorem posSemidef_map_ofReal {n : Type*} [Finite n] {M : Matrix n n ℝ} (hM : M.PosSemidef) :
    (M.map Complex.ofRealHom).PosSemidef := by
  classical
  have := Fintype.ofFinite n
  let U : Matrix n n ℝ := (hM.1.eigenvectorUnitary : Matrix n n ℝ)
  have hspec : M = U * diagonal hM.1.eigenvalues * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using hM.1.spectral_theorem
  have hU : (U.map Complex.ofRealHom)ᴴ = Uᴴ.map Complex.ofRealHom := by ext i j; simp
  have hd : diagonal (fun i ↦ (hM.1.eigenvalues i : ℂ)) =
      (diagonal hM.1.eigenvalues).map Complex.ofRealHom := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [show M.map Complex.ofRealHom = (U.map Complex.ofRealHom) *
      diagonal (fun i ↦ (hM.1.eigenvalues i : ℂ)) * (U.map Complex.ofRealHom)ᴴ by
    rw [hU, hd, ← Matrix.map_mul (f := Complex.ofRealHom),
      ← Matrix.map_mul (f := Complex.ofRealHom), ← hspec]]
  refine PosSemidef.mul_mul_conjTranspose_same ?_ (U.map Complex.ofRealHom)
  rw [posSemidef_diagonal_iff]; exact fun i ↦ ofReal_nonneg_rclike (hM.eigenvalues_nonneg i)

/-- Complexification `Matrix.map Complex.ofRealHom` preserves `PosDef`. -/
theorem posDef_map_ofReal {n : Type*} [Finite n] {M : Matrix n n ℝ} (hM : M.PosDef) :
    (M.map Complex.ofRealHom).PosDef := by
  classical
  have := Fintype.ofFinite n
  refine (posSemidef_map_ofReal hM.posSemidef).posDef_iff_det_ne_zero.mpr ?_
  have hdet : (M.map Complex.ofRealHom).det = Complex.ofRealHom M.det :=
    (RingHom.map_det Complex.ofRealHom M).symm
  rw [hdet]; simpa using hM.det_pos.ne'

/-! ### 2. Intermittent Kalman–Riccati Recursion over `[RCLike 𝕜]` -/

section StepAndRiccatiAlgebra
variable {n m 𝕜 : Type*} [Fintype n] [Fintype m] [DecidableEq m] [CommRing 𝕜] [StarRing 𝕜]
variable (A : Matrix n n 𝕜) (C : Matrix m n 𝕜) (Q : Matrix n n 𝕜)

/-- Single-step intermittent Kalman–Riccati operator: Kalman update when `γ = true`, and
open-loop Lyapunov propagation `A * P * Aᴴ + Q` when `γ = false`. -/
noncomputable def intermittentKalmanStep (R : Matrix m m 𝕜) (P : Matrix n n 𝕜) (γ : Bool) :
    Matrix n n 𝕜 :=
  if γ then A * P * Aᴴ + Q - A * P * Cᴴ * (C * P * Cᴴ + R)⁻¹ * C * P * Aᴴ else A * P * Aᴴ + Q

lemma intermittentKalmanStep_def (R : Matrix m m 𝕜) (P : Matrix n n 𝕜) (γ : Bool) :
    intermittentKalmanStep A C Q R P γ = if γ then
      A * P * Aᴴ + Q - A * P * Cᴴ * (C * P * Cᴴ + R)⁻¹ * C * P * Aᴴ else A * P * Aᴴ + Q := rfl
@[simp, grind =] lemma intermittentKalmanStep_apply (R : Matrix m m 𝕜) (P : Matrix n n 𝕜)
    (γ : Bool) (i j : n) : intermittentKalmanStep A C Q R P γ i j = (if γ then
      A * P * Aᴴ + Q - A * P * Cᴴ * (C * P * Cᴴ + R)⁻¹ * C * P * Aᴴ else A * P * Aᴴ + Q) i j :=
  rfl
@[simp, grind =] lemma intermittentKalmanStep_false (R : Matrix m m 𝕜) (P : Matrix n n 𝕜) :
    intermittentKalmanStep A C Q R P false = A * P * Aᴴ + Q := rfl
@[simp, grind =] lemma intermittentKalmanStep_true (R : Matrix m m 𝕜) (P : Matrix n n 𝕜) :
    intermittentKalmanStep A C Q R P true =
      A * P * Aᴴ + Q - A * P * Cᴴ * (C * P * Cᴴ + R)⁻¹ * C * P * Aᴴ := rfl
@[simp, grind =] lemma intermittentKalmanStep_zero_prior (R : Matrix m m 𝕜) (γ : Bool) :
    intermittentKalmanStep A C Q R 0 γ = Q := by cases γ <;> simp

theorem intermittentKalmanStep_true_eq_kalmanCovarianceStep (A : Matrix n n ℝ) (C : Matrix m n ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (P : Matrix n n ℝ) :
    intermittentKalmanStep A C Q R P true = kalmanCovarianceStep A C Q R P := by
  rw [intermittentKalmanStep_true, kalmanCovarianceStep_def]
  simp only [conjTranspose_eq_transpose_of_trivial]

theorem isHermitian_intermittentKalmanStep {Q P : Matrix n n 𝕜} {R : Matrix m m 𝕜}
    (hP : P.IsHermitian) (hQ : Q.IsHermitian) (hR : R.IsHermitian) (γ : Bool) :
    (intermittentKalmanStep A C Q R P γ).IsHermitian := by
  have hAPA : (A * P * Aᴴ + Q).IsHermitian := (isHermitian_mul_mul_conjTranspose A hP).add hQ
  cases γ
  · simpa using hAPA
  · rw [intermittentKalmanStep_true]; refine hAPA.sub ?_
    have hS : (C * P * Cᴴ + R).IsHermitian := (isHermitian_mul_mul_conjTranspose C hP).add hR
    have hSinv : (C * (P * Cᴴ) + R)⁻¹ᴴ = (C * (P * Cᴴ) + R)⁻¹ := by
      rw [conjTranspose_nonsing_inv]; simp only [← Matrix.mul_assoc, hS.eq]
    rw [IsHermitian]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, hP.eq, Matrix.mul_assoc, hSinv]

/-- Trajectory-level intermittent Kalman–Riccati recursion initialized at `P₀`. -/
noncomputable def intermittentRiccati (P₀ : Matrix n n 𝕜) (R : Matrix m m 𝕜) (γ : ℕ → Bool) :
    ℕ → Matrix n n 𝕜
  | 0 => P₀
  | k + 1 => intermittentKalmanStep A C Q R (intermittentRiccati P₀ R γ k) (γ k)

lemma intermittentRiccati_def (P₀ : Matrix n n 𝕜) (R : Matrix m m 𝕜) (γ : ℕ → Bool) :
    intermittentRiccati A C Q P₀ R γ =
      Nat.rec P₀ fun k Pk ↦ intermittentKalmanStep A C Q R Pk (γ k) := by
  funext k; induction k with | zero => rfl | succ k ih => simp [intermittentRiccati, ih]
@[simp, grind =] lemma intermittentRiccati_zero (P₀ : Matrix n n 𝕜) (R : Matrix m m 𝕜)
    (γ : ℕ → Bool) : intermittentRiccati A C Q P₀ R γ 0 = P₀ := rfl
@[simp, grind =] lemma intermittentRiccati_succ (P₀ : Matrix n n 𝕜) (R : Matrix m m 𝕜)
    (γ : ℕ → Bool) (k : ℕ) : intermittentRiccati A C Q P₀ R γ (k + 1) =
      intermittentKalmanStep A C Q R (intermittentRiccati A C Q P₀ R γ k) (γ k) := rfl

theorem intermittentRiccati_congr (P₀ : Matrix n n 𝕜) (R : Matrix m m 𝕜)
    {γ₁ γ₂ : ℕ → Bool} {k : ℕ} (hγ : ∀ i < k, γ₁ i = γ₂ i) :
    intermittentRiccati A C Q P₀ R γ₁ k = intermittentRiccati A C Q P₀ R γ₂ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [intermittentRiccati_succ, intermittentRiccati_succ,
      ih fun i hi ↦ hγ i (Nat.lt_succ_of_lt hi), hγ k (Nat.lt_succ_self k)]

theorem intermittentRiccati_add (P₀ : Matrix n n 𝕜) (R : Matrix m m 𝕜) (γ : ℕ → Bool) (k l : ℕ) :
    intermittentRiccati A C Q P₀ R γ (k + l) = intermittentRiccati A C Q
      (intermittentRiccati A C Q P₀ R γ k) R (fun i ↦ γ (k + i)) l := by
  induction l with
  | zero => simp
  | succ l ih => rw [← Nat.add_assoc, intermittentRiccati_succ, intermittentRiccati_succ, ih]

theorem isHermitian_intermittentRiccati {Q P₀ : Matrix n n 𝕜} {R : Matrix m m 𝕜}
    (hP₀ : P₀.IsHermitian) (hQ : Q.IsHermitian) (hR : R.IsHermitian) (γ : ℕ → Bool) (k : ℕ) :
    (intermittentRiccati A C Q P₀ R γ k).IsHermitian := by
  induction k with
  | zero => exact hP₀
  | succ k ih => exact isHermitian_intermittentKalmanStep A C ih hQ hR (γ k)

theorem intermittentKalmanStep_conj [DecidableEq n] (R : Matrix m m 𝕜) (P : Matrix n n 𝕜)
    {T : Matrix n n 𝕜} (hT : IsUnit T) (γ : Bool) :
    intermittentKalmanStep (T⁻¹ * A * T) (C * T) (T⁻¹ * Q * (T⁻¹)ᴴ) R (T⁻¹ * P * (T⁻¹)ᴴ) γ =
      T⁻¹ * intermittentKalmanStep A C Q R P γ * (T⁻¹)ᴴ := by
  have hTdet := (Matrix.isUnit_iff_isUnit_det T).mp hT; have hTS := mul_nonsing_inv T hTdet
  have hTS_h : (T⁻¹)ᴴ * Tᴴ = 1 := by
    simpa only [conjTranspose_mul, conjTranspose_one] using congrArg conjTranspose hTS
  have hAPA : (T⁻¹ * A * T) * (T⁻¹ * P * (T⁻¹)ᴴ) * (T⁻¹ * A * T)ᴴ + T⁻¹ * Q * (T⁻¹)ᴴ =
      T⁻¹ * (A * P * Aᴴ + Q) * (T⁻¹)ᴴ := by
    rw [Matrix.mul_add, Matrix.add_mul]; simp only [conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc T T⁻¹, hTS, Matrix.one_mul, ← Matrix.mul_assoc (T⁻¹)ᴴ Tᴴ, hTS_h,
      Matrix.one_mul]
  cases γ
  · simpa only [intermittentKalmanStep_false] using hAPA
  · rw [intermittentKalmanStep_true, intermittentKalmanStep_true, hAPA]
    have hCPC : C * T * (T⁻¹ * P * (T⁻¹)ᴴ) * (C * T)ᴴ = C * P * Cᴴ := by
      simp only [conjTranspose_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc T T⁻¹, hTS, Matrix.one_mul, ← Matrix.mul_assoc (T⁻¹)ᴴ Tᴴ, hTS_h,
        Matrix.one_mul]
    rw [hCPC, Matrix.mul_sub, Matrix.sub_mul]; congr 1
    simp only [conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc T T⁻¹, hTS, Matrix.one_mul, ← Matrix.mul_assoc (T⁻¹)ᴴ Tᴴ, hTS_h,
      Matrix.one_mul, ← Matrix.mul_assoc T T⁻¹, hTS, Matrix.one_mul,
      ← Matrix.mul_assoc (T⁻¹)ᴴ Tᴴ, hTS_h, Matrix.one_mul]
theorem intermittentRiccati_conj [DecidableEq n] (P₀ : Matrix n n 𝕜) (R : Matrix m m 𝕜)
    {T : Matrix n n 𝕜} (hT : IsUnit T) (γ : ℕ → Bool) (k : ℕ) :
    intermittentRiccati (T⁻¹ * A * T) (C * T) (T⁻¹ * Q * (T⁻¹)ᴴ) (T⁻¹ * P₀ * (T⁻¹)ᴴ) R γ k =
      T⁻¹ * intermittentRiccati A C Q P₀ R γ k * (T⁻¹)ᴴ := by
  induction k with | zero => rfl | succ k ih =>
    rw [intermittentRiccati_succ, intermittentRiccati_succ, ih,
      intermittentKalmanStep_conj A C Q R _ hT]

end StepAndRiccatiAlgebra

section MapOfRealAndScaling
variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]

private lemma map_nonsing_inv_ofReal {d : Type*} [Fintype d] [DecidableEq d]
    (M : Matrix d d ℝ) : (M.map Complex.ofRealHom)⁻¹ = M⁻¹.map Complex.ofRealHom := by
  have hdet : (M.map Complex.ofRealHom).det = Complex.ofRealHom M.det :=
    (RingHom.map_det Complex.ofRealHom M).symm
  have hadj : (M.map Complex.ofRealHom).adjugate = M.adjugate.map Complex.ofRealHom :=
    (RingHom.map_adjugate Complex.ofRealHom M).symm
  rw [Matrix.inv_def, Matrix.inv_def, hdet, hadj]; ext i j; simp [Ring.inverse_eq_inv']

private lemma conjTranspose_map_ofReal {a b : Type*} (M : Matrix a b ℝ) :
    (M.map Complex.ofRealHom)ᴴ = Mᴴ.map Complex.ofRealHom := by ext i j; simp

theorem intermittentKalmanStep_map_ofReal (A : Matrix n n ℝ) (C : Matrix m n ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (P : Matrix n n ℝ) (γ : Bool) :
    intermittentKalmanStep (A.map Complex.ofRealHom) (C.map Complex.ofRealHom)
        (Q.map Complex.ofRealHom) (R.map Complex.ofRealHom) (P.map Complex.ofRealHom) γ =
      (intermittentKalmanStep A C Q R P γ).map Complex.ofRealHom := by
  cases γ
  · rw [intermittentKalmanStep_false, intermittentKalmanStep_false, conjTranspose_map_ofReal]
    simp only [← Matrix.map_mul (f := Complex.ofRealHom),
      ← Matrix.map_add Complex.ofRealHom (map_add _)]
  · rw [intermittentKalmanStep_true, intermittentKalmanStep_true, conjTranspose_map_ofReal,
      conjTranspose_map_ofReal]
    simp only [← Matrix.map_mul (f := Complex.ofRealHom),
      ← Matrix.map_add Complex.ofRealHom (map_add _), map_nonsing_inv_ofReal,
      ← Matrix.map_sub Complex.ofRealHom (map_sub _)]

theorem intermittentRiccati_map_ofReal (A : Matrix n n ℝ) (C : Matrix m n ℝ)
    (Q P₀ : Matrix n n ℝ) (R : Matrix m m ℝ) (γ : ℕ → Bool) (k : ℕ) :
    intermittentRiccati (A.map Complex.ofRealHom) (C.map Complex.ofRealHom)
        (Q.map Complex.ofRealHom) (P₀.map Complex.ofRealHom) (R.map Complex.ofRealHom) γ k =
      (intermittentRiccati A C Q P₀ R γ k).map Complex.ofRealHom := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [intermittentRiccati_succ, intermittentRiccati_succ, ih, intermittentKalmanStep_map_ofReal]

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma inv_smul_of_ne_zero_rclike {d : Type*} [Fintype d] [DecidableEq d]
    {c : 𝕜} (hc : c ≠ 0) (M : Matrix d d 𝕜) : (c • M)⁻¹ = c⁻¹ • M⁻¹ := by
  by_cases hM : IsUnit M.det
  · refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
      mul_nonsing_inv M hM]
  · have hcM : ¬ IsUnit (c • M).det := by
      rw [Matrix.det_smul, isUnit_iff_ne_zero]
      exact fun h0 ↦ hM (isUnit_iff_ne_zero.mpr fun hdet ↦ h0 (by simp [hdet]))
    rw [nonsing_inv_apply_not_isUnit (c • M) hcM, nonsing_inv_apply_not_isUnit M hM, smul_zero]
theorem intermittentKalmanStep_smul (A : Matrix n n 𝕜) (C : Matrix m n 𝕜) (Q : Matrix n n 𝕜)
    (R : Matrix m m 𝕜) (P : Matrix n n 𝕜) {α : ℝ} (hα : 0 < α) (γ : Bool) :
    intermittentKalmanStep A C ((α : 𝕜) • Q) ((α : 𝕜) • R) ((α : 𝕜) • P) γ =
      (α : 𝕜) • intermittentKalmanStep A C Q R P γ := by
  have hαK : (α : 𝕜) ≠ 0 := by simpa [map_eq_zero] using hα.ne'
  cases γ
  · simp [intermittentKalmanStep_false, Matrix.mul_smul, Matrix.smul_mul, smul_add]
  · rw [intermittentKalmanStep_true, intermittentKalmanStep_true]
    rw [show C * ((α : 𝕜) • P) * Cᴴ + (α : 𝕜) • R = (α : 𝕜) • (C * P * Cᴴ + R) by
      simp [Matrix.mul_smul, Matrix.smul_mul, smul_add], inv_smul_of_ne_zero_rclike hαK]
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, smul_add, smul_sub]
    congr 1; rw [show (α : 𝕜) * ((α : 𝕜)⁻¹ * (α : 𝕜)) = (α : 𝕜) by
      rw [← mul_assoc, mul_inv_cancel₀ hαK, one_mul]]
theorem intermittentRiccati_smul (A : Matrix n n 𝕜) (C : Matrix m n 𝕜) (Q P₀ : Matrix n n 𝕜)
    (R : Matrix m m 𝕜) {α : ℝ} (hα : 0 < α) (γ : ℕ → Bool) (k : ℕ) :
    intermittentRiccati A C ((α : 𝕜) • Q) ((α : 𝕜) • P₀) ((α : 𝕜) • R) γ k =
      (α : 𝕜) • intermittentRiccati A C Q P₀ R γ k := by
  induction k with | zero => rfl | succ k ih =>
    rw [intermittentRiccati_succ, intermittentRiccati_succ, ih,
      intermittentKalmanStep_smul A C Q R _ hα]
end MapOfRealAndScaling

section PositivityWoodburyAndLoewner
private lemma posDef_innovCov {n m 𝕜 : Type*} [Fintype n] [Finite m] [RCLike 𝕜]
    (C : Matrix m n 𝕜) {P : Matrix n n 𝕜} {R : Matrix m m 𝕜}
    (hP : P.PosSemidef) (hR : R.PosDef) : (C * P * Cᴴ + R).PosDef :=
  hR.posSemidef_add (hP.mul_mul_conjTranspose_same C)

variable {n m 𝕜 : Type*} [Fintype n] [Fintype m] [DecidableEq m] [RCLike 𝕜]
variable (A : Matrix n n 𝕜) (C : Matrix m n 𝕜)

private lemma joseph_completion_of_squares_rclike [DecidableEq n]
    {P : Matrix n n 𝕜} {R : Matrix m m 𝕜} (hP : P.IsHermitian) (hR : R.IsHermitian)
    (hS : IsUnit (C * P * Cᴴ + R)) (L : Matrix n m 𝕜) :
    (1 - L * C) * P * (1 - L * C)ᴴ + L * R * Lᴴ = (P - P * Cᴴ * (C * P * Cᴴ + R)⁻¹ * C * P) +
      (L - P * Cᴴ * (C * P * Cᴴ + R)⁻¹) * (C * P * Cᴴ + R) *
        (L - P * Cᴴ * (C * P * Cᴴ + R)⁻¹)ᴴ := by
  set S : Matrix m m 𝕜 := C * P * Cᴴ + R; set K : Matrix n m 𝕜 := P * Cᴴ * S⁻¹
  have hKS : K * S = P * Cᴴ := by
    rw [show K * S = P * Cᴴ * (S⁻¹ * S) by simp only [K, Matrix.mul_assoc],
      nonsing_inv_mul S ((Matrix.isUnit_iff_isUnit_det S).mp hS), Matrix.mul_one]
  have hSKH : S * Kᴴ = C * P := by
    have hS_herm : S.IsHermitian := (isHermitian_mul_mul_conjTranspose C hP).add hR
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose, hS_herm.eq, hP.eq] using
      congrArg conjTranspose hKS
  have hLHS : (1 - L * C) * P * (1 - L * C)ᴴ + L * R * Lᴴ =
      P - L * (S * Kᴴ) - K * (S * Lᴴ) + L * (S * Lᴴ) := by
    have hLS : L * (S * Lᴴ) = L * (C * (P * (Cᴴ * Lᴴ))) + L * (R * Lᴴ) := by
      dsimp only [S]; rw [Matrix.add_mul, Matrix.mul_add]; simp only [Matrix.mul_assoc]
    have hKSL : K * (S * Lᴴ) = P * (Cᴴ * Lᴴ) := by
      rw [← Matrix.mul_assoc K S Lᴴ, hKS, Matrix.mul_assoc]
    rw [conjTranspose_sub, conjTranspose_one, conjTranspose_mul, hSKH, hKSL, hLS]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
    abel
  have hRHS : (P - P * Cᴴ * S⁻¹ * C * P) + (L - K) * S * (L - K)ᴴ =
      P - L * (S * Kᴴ) - K * (S * Lᴴ) + L * (S * Lᴴ) := by
    rw [show P * Cᴴ * S⁻¹ * C * P = K * C * P by simp only [K, Matrix.mul_assoc],
      show K * C * P = K * S * Kᴴ by rw [Matrix.mul_assoc K C P, ← hSKH, ← Matrix.mul_assoc],
      conjTranspose_sub]; simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel
  exact hLHS.trans hRHS.symm

theorem intermittentKalmanStep_true_eq_joseph [DecidableEq n] (Q : Matrix n n 𝕜)
    {R : Matrix m m 𝕜} {P : Matrix n n 𝕜} (hP : P.PosSemidef) (hR : R.PosDef) :
    let K := P * Cᴴ * (C * P * Cᴴ + R)⁻¹
    intermittentKalmanStep A C Q R P true =
      A * ((1 - K * C) * P * (1 - K * C)ᴴ + K * R * Kᴴ) * Aᴴ + Q := by
  dsimp only; set K := P * Cᴴ * (C * P * Cᴴ + R)⁻¹
  have hJ := joseph_completion_of_squares_rclike C hP.isHermitian hR.isHermitian
    (posDef_innovCov C hP hR).isUnit K
  rw [sub_self, Matrix.zero_mul, Matrix.zero_mul, add_zero] at hJ
  have hfac : A * P * Aᴴ + Q - A * P * Cᴴ * (C * P * Cᴴ + R)⁻¹ * C * P * Aᴴ =
      A * (P - P * Cᴴ * (C * P * Cᴴ + R)⁻¹ * C * P) * Aᴴ + Q := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
  rw [intermittentKalmanStep_true, hfac, ← hJ]
theorem posSemidef_intermittentKalmanStep {Q : Matrix n n 𝕜} {R : Matrix m m 𝕜}
    {P : Matrix n n 𝕜} (hP : P.PosSemidef) (hQ : Q.PosSemidef) (hR : R.PosDef) (γ : Bool) :
    (intermittentKalmanStep A C Q R P γ).PosSemidef := by
  classical
  cases γ
  · rw [intermittentKalmanStep_false]; exact (hP.mul_mul_conjTranspose_same A).add hQ
  · rw [intermittentKalmanStep_true_eq_joseph A C Q hP hR]
    set K := P * Cᴴ * (C * P * Cᴴ + R)⁻¹
    exact (((hP.mul_mul_conjTranspose_same (1 - K * C)).add
      (hR.posSemidef.mul_mul_conjTranspose_same K)).mul_mul_conjTranspose_same A).add hQ
theorem posSemidef_intermittentRiccati {Q P₀ : Matrix n n 𝕜} {R : Matrix m m 𝕜}
    (hP₀ : P₀.PosSemidef) (hQ : Q.PosSemidef) (hR : R.PosDef) (γ : ℕ → Bool) (k : ℕ) :
    (intermittentRiccati A C Q P₀ R γ k).PosSemidef := by
  induction k with | zero => exact hP₀ | succ k ih =>
    exact posSemidef_intermittentKalmanStep A C ih hQ hR (γ k)
/-- **Woodbury precision identity** for `intermittentKalmanStep`. -/
theorem intermittentKalmanStep_true_eq_inv_precision [DecidableEq n] (Q : Matrix n n 𝕜)
    {R : Matrix m m 𝕜} {P : Matrix n n 𝕜} (hP : P.PosDef) (hR : R.PosDef) :
    intermittentKalmanStep A C Q R P true = A * (P⁻¹ + Cᴴ * R⁻¹ * C)⁻¹ * Aᴴ + Q := by
  have hPii : P⁻¹⁻¹ = P := nonsing_inv_nonsing_inv P (P.isUnit_iff_isUnit_det.mp hP.isUnit)
  have hRii : R⁻¹⁻¹ = R := nonsing_inv_nonsing_inv R (R.isUnit_iff_isUnit_det.mp hR.isUnit)
  have hW : (P⁻¹ + Cᴴ * R⁻¹ * C)⁻¹ = P - P * Cᴴ * (C * P * Cᴴ + R)⁻¹ * C * P := by
    rw [hP.inv.woodbury_inv_eq_sub hR.inv C, hPii, hRii, add_comm R (C * P * Cᴴ)]
  rw [intermittentKalmanStep_true, hW]; simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  abel
theorem posDef_intermittentKalmanStep_of_posDef_noise {Q : Matrix n n 𝕜} {R : Matrix m m 𝕜}
    {P : Matrix n n 𝕜} (hP : P.PosSemidef) (hQ : Q.PosDef) (hR : R.PosDef) (γ : Bool) :
    (intermittentKalmanStep A C Q R P γ).PosDef := by
  classical
  cases γ
  · rw [intermittentKalmanStep_false]; exact hQ.posSemidef_add (hP.mul_mul_conjTranspose_same A)
  · rw [intermittentKalmanStep_true_eq_joseph A C Q hP hR]
    set K := P * Cᴴ * (C * P * Cᴴ + R)⁻¹
    exact hQ.posSemidef_add (((hP.mul_mul_conjTranspose_same (1 - K * C)).add
      (hR.posSemidef.mul_mul_conjTranspose_same K)).mul_mul_conjTranspose_same A)

theorem posDef_intermittentKalmanStep_of_isUnit [DecidableEq n] {A : Matrix n n 𝕜}
    (hA : IsUnit A) (C : Matrix m n 𝕜) {Q : Matrix n n 𝕜} {R : Matrix m m 𝕜} {P : Matrix n n 𝕜}
    (hP : P.PosDef) (hQ : Q.PosSemidef) (hR : R.PosDef) (γ : Bool) :
    (intermittentKalmanStep A C Q R P γ).PosDef := by
  have hAinj : Function.Injective Aᴴ.mulVec := by
    rw [mulVec_injective_iff_isUnit]; simpa only [← star_eq_conjTranspose] using hA.star
  cases γ
  · rw [intermittentKalmanStep_false]
    exact (by simpa only [conjTranspose_conjTranspose] using
      hP.conjTranspose_mul_mul_same hAinj : (A * P * Aᴴ).PosDef).add_posSemidef hQ
  · rw [intermittentKalmanStep_true_eq_inv_precision A C Q hP hR]
    have hPrec := (hP.inv.woodbury_posDef hR.inv C).inv
    exact (by simpa only [conjTranspose_conjTranspose] using
      hPrec.conjTranspose_mul_mul_same hAinj :
        (A * (P⁻¹ + Cᴴ * R⁻¹ * C)⁻¹ * Aᴴ).PosDef).add_posSemidef hQ

theorem posDef_intermittentRiccati_of_posDef_noise {Q P₀ : Matrix n n 𝕜} {R : Matrix m m 𝕜}
    (hP₀ : P₀.PosSemidef) (hQ : Q.PosDef) (hR : R.PosDef) (γ : ℕ → Bool) {k : ℕ}
    (hk : 1 ≤ k) : (intermittentRiccati A C Q P₀ R γ k).PosDef := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk)
  rw [intermittentRiccati_succ]
  exact posDef_intermittentKalmanStep_of_posDef_noise A C
    (posSemidef_intermittentRiccati A C hP₀ hQ.posSemidef hR γ k) hQ hR (γ k)

theorem posDef_intermittentRiccati_of_isUnit [DecidableEq n] {A : Matrix n n 𝕜} (hA : IsUnit A)
    (C : Matrix m n 𝕜) {Q P₀ : Matrix n n 𝕜} {R : Matrix m m 𝕜} (hP₀ : P₀.PosDef)
    (hQ : Q.PosSemidef) (hR : R.PosDef) (γ : ℕ → Bool) (k : ℕ) :
    (intermittentRiccati A C Q P₀ R γ k).PosDef := by
  induction k with | zero => exact hP₀ | succ k ih =>
    exact posDef_intermittentKalmanStep_of_isUnit hA C ih hQ hR (γ k)

theorem intermittentKalmanStep_true_le_false (Q : Matrix n n 𝕜) {R : Matrix m m 𝕜}
    {P : Matrix n n 𝕜} (hP : P.PosSemidef) (hR : R.PosDef) :
    intermittentKalmanStep A C Q R P true ≤ intermittentKalmanStep A C Q R P false := by
  rw [le_iff, intermittentKalmanStep_false, intermittentKalmanStep_true]
  rw [show (A * P * Aᴴ + Q) - (A * P * Aᴴ + Q - A * P * Cᴴ * (C * P * Cᴴ + R)⁻¹ * C * P * Aᴴ) =
      (A * P * Cᴴ) * (C * P * Cᴴ + R)⁻¹ * (A * P * Cᴴ)ᴴ by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hP.1.eq]
    simp only [Matrix.mul_assoc]; abel]
  exact (posDef_innovCov C hP hR).inv.posSemidef.mul_mul_conjTranspose_same (A * P * Cᴴ)

theorem intermittentKalmanStep_antitone_bool (Q : Matrix n n 𝕜) {R : Matrix m m 𝕜}
    {P : Matrix n n 𝕜} (hP : P.PosSemidef) (hR : R.PosDef) {γ₁ γ₂ : Bool} (hγ : γ₁ ≤ γ₂) :
    intermittentKalmanStep A C Q R P γ₂ ≤ intermittentKalmanStep A C Q R P γ₁ := by
  cases γ₁ <;> cases γ₂
  · exact le_rfl
  · exact intermittentKalmanStep_true_le_false A C Q hP hR
  · exact absurd hγ (by decide)
  · exact le_rfl

/-- Loewner monotonicity of `intermittentKalmanStep` in `P` for all `P₁.PosSemidef`. -/
theorem intermittentKalmanStep_mono_left (Q : Matrix n n 𝕜) {R : Matrix m m 𝕜}
    {P₁ P₂ : Matrix n n 𝕜} (hP₁ : P₁.PosSemidef) (hP₁₂ : P₁ ≤ P₂) (hR : R.PosDef) (γ : Bool) :
    intermittentKalmanStep A C Q R P₁ γ ≤ intermittentKalmanStep A C Q R P₂ γ := by
  classical
  cases γ
  · rw [le_iff, intermittentKalmanStep_false, intermittentKalmanStep_false,
      show (A * P₂ * Aᴴ + Q) - (A * P₁ * Aᴴ + Q) = A * (P₂ - P₁) * Aᴴ by
        rw [Matrix.mul_sub, Matrix.sub_mul]; abel]
    exact hP₁₂.mul_mul_conjTranspose_same A
  · have hP₂ : P₂.PosSemidef := add_sub_cancel P₁ P₂ ▸ hP₁.add hP₁₂
    have hS₁ := posDef_innovCov C hP₁ hR; have hS₂ := posDef_innovCov C hP₂ hR
    set K₁ := P₁ * Cᴴ * (C * P₁ * Cᴴ + R)⁻¹; set K₂ := P₂ * Cᴴ * (C * P₂ * Cᴴ + R)⁻¹
    have hJ₁ := joseph_completion_of_squares_rclike C hP₁.1 hR.1 hS₁.isUnit K₂
    have hJ₂ := joseph_completion_of_squares_rclike C hP₂.1 hR.1 hS₂.isUnit K₂
    rw [sub_self, Matrix.zero_mul, Matrix.zero_mul, add_zero] at hJ₂
    have hUpos : ((P₂ - P₂ * Cᴴ * (C * P₂ * Cᴴ + R)⁻¹ * C * P₂) -
        (P₁ - P₁ * Cᴴ * (C * P₁ * Cᴴ + R)⁻¹ * C * P₁)).PosSemidef := by
      have hUdiff : (P₂ - P₂ * Cᴴ * (C * P₂ * Cᴴ + R)⁻¹ * C * P₂) -
          (P₁ - P₁ * Cᴴ * (C * P₁ * Cᴴ + R)⁻¹ * C * P₁) =
          (1 - K₂ * C) * (P₂ - P₁) * (1 - K₂ * C)ᴴ +
            (K₂ - K₁) * (C * P₁ * Cᴴ + R) * (K₂ - K₁)ᴴ := by
        calc (P₂ - P₂ * Cᴴ * (C * P₂ * Cᴴ + R)⁻¹ * C * P₂) -
              (P₁ - P₁ * Cᴴ * (C * P₁ * Cᴴ + R)⁻¹ * C * P₁)
            = ((1 - K₂ * C) * P₂ * (1 - K₂ * C)ᴴ + K₂ * R * K₂ᴴ) -
                ((1 - K₂ * C) * P₁ * (1 - K₂ * C)ᴴ + K₂ * R * K₂ᴴ) +
                (K₂ - K₁) * (C * P₁ * Cᴴ + R) * (K₂ - K₁)ᴴ := by rw [← hJ₂, hJ₁]; abel
          _ = _ := by rw [add_sub_add_right_eq_sub, ← Matrix.sub_mul, ← Matrix.mul_sub]
      rw [hUdiff]; exact (hP₁₂.mul_mul_conjTranspose_same (1 - K₂ * C)).add
        (hS₁.posSemidef.mul_mul_conjTranspose_same (K₂ - K₁))
    rw [le_iff, intermittentKalmanStep_true, intermittentKalmanStep_true,
      show (A * P₂ * Aᴴ + Q - A * P₂ * Cᴴ * (C * P₂ * Cᴴ + R)⁻¹ * C * P₂ * Aᴴ) -
          (A * P₁ * Aᴴ + Q - A * P₁ * Cᴴ * (C * P₁ * Cᴴ + R)⁻¹ * C * P₁ * Aᴴ) =
          A * ((P₂ - P₂ * Cᴴ * (C * P₂ * Cᴴ + R)⁻¹ * C * P₂) -
            (P₁ - P₁ * Cᴴ * (C * P₁ * Cᴴ + R)⁻¹ * C * P₁)) * Aᴴ by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel]
    exact hUpos.mul_mul_conjTranspose_same A

theorem noise_le_intermittentKalmanStep (Q : Matrix n n 𝕜) {R : Matrix m m 𝕜}
    {P : Matrix n n 𝕜} (hP : P.PosSemidef) (hR : R.PosDef) (γ : Bool) :
    Q ≤ intermittentKalmanStep A C Q R P γ := by
  simpa only [intermittentKalmanStep_zero_prior] using
    intermittentKalmanStep_mono_left A C Q PosSemidef.zero hP.nonneg hR γ

theorem intermittentKalmanStep_mono_noise {Q₁ Q₂ : Matrix n n 𝕜} (hQ : Q₁ ≤ Q₂)
    (R : Matrix m m 𝕜) (P : Matrix n n 𝕜) (γ : Bool) :
    intermittentKalmanStep A C Q₁ R P γ ≤ intermittentKalmanStep A C Q₂ R P γ := by
  rw [le_iff] at hQ ⊢; cases γ
  · simpa only [intermittentKalmanStep_false, add_sub_add_left_eq_sub] using hQ
  · have hdiff : (A * P * Aᴴ + Q₂ - A * P * Cᴴ * (C * P * Cᴴ + R)⁻¹ * C * P * Aᴴ) -
        (A * P * Aᴴ + Q₁ - A * P * Cᴴ * (C * P * Cᴴ + R)⁻¹ * C * P * Aᴴ) = Q₂ - Q₁ := by abel
    simpa only [intermittentKalmanStep_true, hdiff] using hQ

theorem intermittentKalmanStep_mono_measNoise (Q : Matrix n n 𝕜) {R₁ R₂ : Matrix m m 𝕜}
    {P : Matrix n n 𝕜} (hP : P.PosSemidef) (hR₁ : R₁.PosDef) (hR₁₂ : R₁ ≤ R₂) (γ : Bool) :
    intermittentKalmanStep A C Q R₁ P γ ≤ intermittentKalmanStep A C Q R₂ P γ := by
  cases γ
  · exact le_rfl
  · rw [le_iff, intermittentKalmanStep_true, intermittentKalmanStep_true]; rw [le_iff] at hR₁₂
    have hinv := posSemidef_inv_sub_inv_of_posDef (posDef_innovCov C hP hR₁)
      (by rwa [show (C * P * Cᴴ + R₂) - (C * P * Cᴴ + R₁) = R₂ - R₁ by abel])
    rw [show (A * P * Aᴴ + Q - A * P * Cᴴ * (C * P * Cᴴ + R₂)⁻¹ * C * P * Aᴴ) -
        (A * P * Aᴴ + Q - A * P * Cᴴ * (C * P * Cᴴ + R₁)⁻¹ * C * P * Aᴴ) =
        (A * P * Cᴴ) * ((C * P * Cᴴ + R₁)⁻¹ - (C * P * Cᴴ + R₂)⁻¹) * (A * P * Cᴴ)ᴴ by
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hP.1.eq]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel]
    exact hinv.mul_mul_conjTranspose_same (A * P * Cᴴ)

/-- Combined Loewner monotonicity of `intermittentKalmanStep` in `(P, Q, R)` and antitonicity in
`γ : Bool`. -/
theorem intermittentKalmanStep_mono {Q₁ Q₂ P₁ P₂ : Matrix n n 𝕜} {R₁ R₂ : Matrix m m 𝕜}
    (hP₁ : P₁.PosSemidef) (hP₁₂ : P₁ ≤ P₂) (hQ₁₂ : Q₁ ≤ Q₂)
    (hR₁ : R₁.PosDef) (hR₁₂ : R₁ ≤ R₂) {γ₁ γ₂ : Bool} (hγ : γ₂ ≤ γ₁) :
    intermittentKalmanStep A C Q₁ R₁ P₁ γ₁ ≤ intermittentKalmanStep A C Q₂ R₂ P₂ γ₂ := by
  have hP₂ := add_sub_cancel P₁ P₂ ▸ hP₁.add hP₁₂
  have hR₂ := add_sub_cancel R₁ R₂ ▸ hR₁.add_posSemidef hR₁₂
  calc intermittentKalmanStep A C Q₁ R₁ P₁ γ₁
      ≤ intermittentKalmanStep A C Q₁ R₁ P₂ γ₁ :=
        intermittentKalmanStep_mono_left A C Q₁ hP₁ hP₁₂ hR₁ γ₁
    _ ≤ intermittentKalmanStep A C Q₁ R₂ P₂ γ₁ :=
        intermittentKalmanStep_mono_measNoise A C Q₁ hP₂ hR₁ hR₁₂ γ₁
    _ ≤ intermittentKalmanStep A C Q₂ R₂ P₂ γ₁ :=
        intermittentKalmanStep_mono_noise A C hQ₁₂ R₂ P₂ γ₁
    _ ≤ intermittentKalmanStep A C Q₂ R₂ P₂ γ₂ :=
        intermittentKalmanStep_antitone_bool A C Q₂ hP₂ hR₂ hγ

/-- Combined Loewner monotonicity of `intermittentRiccati` in `(Q, P₀, R)` and antitonicity in
`γ`. -/
theorem intermittentRiccati_mono {Q₁ Q₂ P₀₁ P₀₂ : Matrix n n 𝕜} {R₁ R₂ : Matrix m m 𝕜}
    (hP₀₁ : P₀₁.PosSemidef) (hP₀ : P₀₁ ≤ P₀₂) (hQ₁ : Q₁.PosSemidef) (hQ : Q₁ ≤ Q₂)
    (hR₁ : R₁.PosDef) (hR : R₁ ≤ R₂) {γ₁ γ₂ : ℕ → Bool} (k : ℕ) (hγ : ∀ i < k, γ₂ i ≤ γ₁ i) :
    intermittentRiccati A C Q₁ P₀₁ R₁ γ₁ k ≤ intermittentRiccati A C Q₂ P₀₂ R₂ γ₂ k := by
  induction k with | zero => exact hP₀ | succ k ih =>
    rw [intermittentRiccati_succ, intermittentRiccati_succ]
    exact intermittentKalmanStep_mono A C (posSemidef_intermittentRiccati A C hP₀₁ hQ₁ hR₁ γ₁ k)
      (ih fun i hi ↦ hγ i (Nat.lt_succ_of_lt hi)) hQ hR₁ hR (hγ k (Nat.lt_succ_self k))
theorem intermittentRiccati_mono_params {Q₁ Q₂ P₀₁ P₀₂ : Matrix n n 𝕜} {R₁ R₂ : Matrix m m 𝕜}
    (hP₀₁ : P₀₁.PosSemidef) (hP₀ : P₀₁ ≤ P₀₂) (hQ₁ : Q₁.PosSemidef) (hQ : Q₁ ≤ Q₂)
    (hR₁ : R₁.PosDef) (hR : R₁ ≤ R₂) (γ : ℕ → Bool) (k : ℕ) :
    intermittentRiccati A C Q₁ P₀₁ R₁ γ k ≤ intermittentRiccati A C Q₂ P₀₂ R₂ γ k :=
  intermittentRiccati_mono A C hP₀₁ hP₀ hQ₁ hQ hR₁ hR k fun _ _ ↦ le_rfl
theorem intermittentRiccati_antitone_gamma {Q P₀ : Matrix n n 𝕜} {R : Matrix m m 𝕜}
    (hP₀ : P₀.PosSemidef) (hQ : Q.PosSemidef) (hR : R.PosDef) {γ₁ γ₂ : ℕ → Bool} (k : ℕ)
    (hγ : ∀ i < k, γ₂ i ≤ γ₁ i) :
    intermittentRiccati A C Q P₀ R γ₁ k ≤ intermittentRiccati A C Q P₀ R γ₂ k :=
  intermittentRiccati_mono A C hP₀ le_rfl hQ le_rfl hR le_rfl k hγ

end PositivityWoodburyAndLoewner

/-! ### 3. Bernoulli Arrival Process and Canonical Expectation -/

section BernoulliMeasuresAndPrefixes

/-- Bernoulli probability measure on `Bool` with mass `p` on `true` and `1 - p` on `false`. -/
noncomputable def bernoulliBoolMeasure (p : ℝ) : Measure Bool :=
  ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false

lemma bernoulliBoolMeasure_def (p : ℝ) : bernoulliBoolMeasure p =
    ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false := rfl
@[simp] lemma bernoulliBoolMeasure_singleton_true (p : ℝ) :
    bernoulliBoolMeasure p {true} = ENNReal.ofReal p := by simp [bernoulliBoolMeasure_def]
@[simp] lemma bernoulliBoolMeasure_singleton_false (p : ℝ) :
    bernoulliBoolMeasure p {false} = ENNReal.ofReal (1 - p) := by simp [bernoulliBoolMeasure_def]

theorem isProbabilityMeasure_bernoulliBoolMeasure {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (bernoulliBoolMeasure p) := by
  refine ⟨?_⟩; rw [bernoulliBoolMeasure_def]
  simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add hp.1 (sub_nonneg.mpr hp.2), add_sub_cancel, ENNReal.ofReal_one]

theorem integral_bernoulliBoolMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (f : Bool → E) :
    ∫ b, f b ∂(bernoulliBoolMeasure p) = p • f true + (1 - p) • f false := by
  have h1 : IsFiniteMeasure (ENNReal.ofReal p • Measure.dirac true) :=
    ⟨by simp [ENNReal.ofReal_lt_top]⟩
  have h2 : IsFiniteMeasure (ENNReal.ofReal (1 - p) • Measure.dirac false) :=
    ⟨by simp [ENNReal.ofReal_lt_top]⟩
  rw [bernoulliBoolMeasure_def, integral_add_measure (Integrable.of_finite) (Integrable.of_finite),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal hp.1, ENNReal.toReal_ofReal (sub_nonneg.mpr hp.2)]

/-- Product probability of a length-`k` Boolean prefix `σ : Fin k → Bool` under `Bernoulli(p)`. -/
def bernoulliPrefixProb (p : ℝ) {k : ℕ} (σ : Fin k → Bool) : ℝ :=
  ∏ i : Fin k, if σ i then p else 1 - p

lemma bernoulliPrefixProb_def (p : ℝ) {k : ℕ} (σ : Fin k → Bool) :
    bernoulliPrefixProb p σ = ∏ i : Fin k, if σ i then p else 1 - p := rfl
@[simp, grind =] lemma bernoulliPrefixProb_zero (p : ℝ) (σ : Fin 0 → Bool) :
    bernoulliPrefixProb p σ = 1 := by simp [bernoulliPrefixProb_def]
lemma bernoulliPrefixProb_snoc (p : ℝ) {k : ℕ} (σ : Fin k → Bool) (b : Bool) :
    bernoulliPrefixProb p (Fin.snoc σ b) = bernoulliPrefixProb p σ * (if b then p else 1 - p) := by
  simp [bernoulliPrefixProb_def, Fin.prod_univ_castSucc]

theorem bernoulliPrefixProb_nonneg {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) {k : ℕ}
    (σ : Fin k → Bool) : 0 ≤ bernoulliPrefixProb p σ :=
  Finset.prod_nonneg fun i _ ↦ by cases σ i <;> simp [hp.1, sub_nonneg.mpr hp.2]

theorem sum_bernoulliPrefixProb (p : ℝ) (k : ℕ) :
    ∑ σ : Fin k → Bool, bernoulliPrefixProb p σ = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    let e : Bool × (Fin k → Bool) ≃ (Fin (k + 1) → Bool) := Fin.snocEquiv (fun _ ↦ Bool)
    rw [← Fintype.sum_equiv e (fun x ↦ bernoulliPrefixProb p (e x))
      (fun y ↦ bernoulliPrefixProb p y) (fun _ ↦ rfl)]
    simp only [e, Fin.snocEquiv_apply, bernoulliPrefixProb_snoc]
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true, ← Finset.sum_mul, ih, one_mul]; ring

end BernoulliMeasuresAndPrefixes

section ExpectedRiccati
variable {n m 𝕜 : Type*} [Fintype n] [Fintype m] [DecidableEq m] [RCLike 𝕜]

/-- Canonical finite-sum expectation $\mathbb{E}[P_k]$ over i.i.d. `Bernoulli(p)` arrivals. -/
noncomputable def expectedIntermittentRiccati (A : Matrix n n 𝕜) (C : Matrix m n 𝕜)
    (Q P₀ : Matrix n n 𝕜) (R : Matrix m m 𝕜) (p : ℝ) (k : ℕ) : Matrix n n 𝕜 :=
  ∑ σ : Fin k → Bool, (bernoulliPrefixProb p σ : 𝕜) •
    intermittentRiccati A C Q P₀ R (fun i ↦ if h : i < k then σ ⟨i, h⟩ else false) k

lemma expectedIntermittentRiccati_def (A : Matrix n n 𝕜) (C : Matrix m n 𝕜)
    (Q P₀ : Matrix n n 𝕜) (R : Matrix m m 𝕜) (p : ℝ) (k : ℕ) :
    expectedIntermittentRiccati A C Q P₀ R p k = ∑ σ : Fin k → Bool,
      (bernoulliPrefixProb p σ : 𝕜) •
        intermittentRiccati A C Q P₀ R (fun i ↦ if h : i < k then σ ⟨i, h⟩ else false) k := rfl
@[simp, grind =] lemma expectedIntermittentRiccati_apply (A : Matrix n n 𝕜) (C : Matrix m n 𝕜)
    (Q P₀ : Matrix n n 𝕜) (R : Matrix m m 𝕜) (p : ℝ) (k : ℕ) (i j : n) :
    expectedIntermittentRiccati A C Q P₀ R p k i j =
      ∑ σ : Fin k → Bool, (bernoulliPrefixProb p σ : 𝕜) *
        intermittentRiccati A C Q P₀ R (fun t ↦ if h : t < k then σ ⟨t, h⟩ else false) k i j := by
  simp [expectedIntermittentRiccati_def, Matrix.sum_apply, RCLike.real_smul_eq_coe_mul]
@[simp, grind =] lemma expectedIntermittentRiccati_zero (A : Matrix n n 𝕜) (C : Matrix m n 𝕜)
    (Q P₀ : Matrix n n 𝕜) (R : Matrix m m 𝕜) (p : ℝ) :
    expectedIntermittentRiccati A C Q P₀ R p 0 = P₀ := by simp [expectedIntermittentRiccati_def]

theorem expectedIntermittentRiccati_map_ofReal (A : Matrix n n ℝ) (C : Matrix m n ℝ)
    (Q P₀ : Matrix n n ℝ) (R : Matrix m m ℝ) (p : ℝ) (k : ℕ) :
    expectedIntermittentRiccati (A.map Complex.ofRealHom) (C.map Complex.ofRealHom)
        (Q.map Complex.ofRealHom) (P₀.map Complex.ofRealHom) (R.map Complex.ofRealHom) p k =
      (expectedIntermittentRiccati A C Q P₀ R p k).map Complex.ofRealHom := by
  ext i j; simp [expectedIntermittentRiccati_apply, intermittentRiccati_map_ofReal]

/-- **Bochner integral bridge** for any i.i.d. `Bernoulli(p)` arrival process `γ`. -/
theorem integral_intermittentRiccati_eq_expected {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {γ : ℕ → Ω → Bool} {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hγ : IsIIDSample γ (bernoulliBoolMeasure p) μ)
    (A : Matrix n n 𝕜) (C : Matrix m n 𝕜) (Q P₀ : Matrix n n 𝕜) (R : Matrix m m 𝕜)
    (k : ℕ) (i j : n) : (∫ ω, intermittentRiccati A C Q P₀ R (fun t ↦ γ t ω) k i j ∂μ) =
      expectedIntermittentRiccati A C Q P₀ R p k i j := by
  let f : (Fin k → Bool) → 𝕜 := fun σ ↦
    intermittentRiccati A C Q P₀ R (fun t ↦ if h : t < k then σ ⟨t, h⟩ else false) k i j
  let Φ : Ω → (Fin k → Bool) := fun ω t ↦ γ t.val ω
  let E : (Fin k → Bool) → Set Ω := fun σ ↦ ⋂ t : Fin k, γ t.val ⁻¹' {σ t}
  have hE_meas : ∀ σ, MeasurableSet (E σ) := fun σ ↦
    MeasurableSet.iInter fun t ↦ (hγ.measurable t.val) (measurableSet_singleton (σ t))
  have hγ_fin := hγ.comp_injective (Fin.val_injective (n := k))
  have hE_prob : ∀ σ, μ.real (E σ) = bernoulliPrefixProb p σ := fun σ ↦ by
    have hE_inter : E σ = ⋂ t ∈ Finset.univ, (fun t : Fin k ↦ γ t.val) t ⁻¹' {σ t} := by
      ext ω; simp [E]
    rw [measureReal_def, hE_inter, hγ_fin.measure_biInter_preimage_eq_prod Finset.univ
      (fun t _ ↦ measurableSet_singleton (σ t)), ENNReal.toReal_prod, bernoulliPrefixProb_def]
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    cases hσt : σ t <;> simp [ENNReal.toReal_ofReal, hp.1, sub_nonneg.mpr hp.2]
  have hfun : (fun ω ↦ intermittentRiccati A C Q P₀ R (fun t ↦ γ t ω) k i j) =
      fun ω ↦ ∑ σ : Fin k → Bool, (E σ).indicator (fun _ ↦ f σ) ω := by
    ext ω
    have hcongr : intermittentRiccati A C Q P₀ R (fun t ↦ γ t ω) k =
        intermittentRiccati A C Q P₀ R (fun t ↦ if h : t < k then Φ ω ⟨t, h⟩ else false) k :=
      intermittentRiccati_congr A C Q P₀ R fun t ht ↦ by dsimp only [Φ]; split_ifs; rfl
    rw [hcongr]
    have huniq : ∀ σ : Fin k → Bool, ω ∈ E σ ↔ σ = Φ ω := fun σ ↦
      ⟨fun h ↦ funext fun t ↦ (Set.mem_iInter.mp h t).symm,
        fun h ↦ by subst h; exact Set.mem_iInter.mpr fun t ↦ by simp [Φ]⟩
    rw [Finset.sum_eq_single (Φ ω)
      (fun σ _ hne ↦ Set.indicator_of_notMem ((huniq σ).not.mpr hne) _)
      (fun hmem ↦ absurd (Finset.mem_univ (Φ ω)) hmem),
      Set.indicator_of_mem ((huniq (Φ ω)).mpr rfl)]
  rw [hfun, integral_finsetSum Finset.univ fun σ _ ↦ (integrable_const (f σ)).indicator (hE_meas σ),
    expectedIntermittentRiccati_apply]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [integral_indicator_const (f σ) (hE_meas σ), hE_prob σ, RCLike.real_smul_eq_coe_mul]

variable (A : Matrix n n 𝕜) (C : Matrix m n 𝕜)

theorem isHermitian_expectedIntermittentRiccati {Q P₀ : Matrix n n 𝕜} {R : Matrix m m 𝕜}
    (hP₀ : P₀.IsHermitian) (hQ : Q.IsHermitian) (hR : R.IsHermitian) (p : ℝ) (k : ℕ) :
    (expectedIntermittentRiccati A C Q P₀ R p k).IsHermitian := by
  rw [expectedIntermittentRiccati_def]; refine isSelfAdjoint_sum Finset.univ fun σ _ ↦ ?_
  exact (show IsSelfAdjoint (bernoulliPrefixProb p σ : 𝕜) by
    rw [IsSelfAdjoint, RCLike.star_def, RCLike.conj_ofReal]).smul
      (isHermitian_intermittentRiccati A C hP₀ hQ hR _ k)

theorem posSemidef_expectedIntermittentRiccati {Q P₀ : Matrix n n 𝕜} {R : Matrix m m 𝕜}
    (hP₀ : P₀.PosSemidef) (hQ : Q.PosSemidef) (hR : R.PosDef) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    (expectedIntermittentRiccati A C Q P₀ R p k).PosSemidef := by
  rw [expectedIntermittentRiccati_def]; exact posSemidef_sum Finset.univ fun σ _ ↦
    (posSemidef_intermittentRiccati A C hP₀ hQ hR _ k).smul
      (ofReal_nonneg_rclike (bernoulliPrefixProb_nonneg hp σ))

omit [Fintype n] in
private lemma posDef_bernoulliPrefix_sum {k : ℕ} {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    {P : (Fin k → Bool) → Matrix n n 𝕜} (hP : ∀ σ, (P σ).PosDef) :
    (∑ σ : Fin k → Bool, (bernoulliPrefixProb p σ : 𝕜) • P σ).PosDef := by
  classical
  have hex : ∃ σ₀ : Fin k → Bool, 0 < bernoulliPrefixProb p σ₀ := by
    by_contra hnone; push Not at hnone
    linarith [sum_bernoulliPrefixProb p k, Finset.sum_eq_zero (s := Finset.univ) fun σ _hσ ↦
      le_antisymm (hnone σ) (bernoulliPrefixProb_nonneg hp σ)]
  obtain ⟨σ₀, hσ₀⟩ := hex; rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ σ₀)]
  exact PosDef.add_posSemidef ((hP σ₀).smul (ofReal_pos_rclike hσ₀)) (posSemidef_sum _ fun σ _ ↦
    (hP σ).posSemidef.smul (ofReal_nonneg_rclike (bernoulliPrefixProb_nonneg hp σ)))

theorem posDef_expectedIntermittentRiccati_of_posDef_noise {Q P₀ : Matrix n n 𝕜}
    {R : Matrix m m 𝕜} (hP₀ : P₀.PosSemidef) (hQ : Q.PosDef) (hR : R.PosDef) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) {k : ℕ} (hk : 1 ≤ k) :
    (expectedIntermittentRiccati A C Q P₀ R p k).PosDef :=
  posDef_bernoulliPrefix_sum hp fun _ ↦
    posDef_intermittentRiccati_of_posDef_noise A C hP₀ hQ hR _ hk

theorem posDef_expectedIntermittentRiccati_of_isUnit [DecidableEq n] {A : Matrix n n 𝕜}
    (hA : IsUnit A) (C : Matrix m n 𝕜) {Q P₀ : Matrix n n 𝕜} {R : Matrix m m 𝕜}
    (hP₀ : P₀.PosDef) (hQ : Q.PosSemidef) (hR : R.PosDef) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    (expectedIntermittentRiccati A C Q P₀ R p k).PosDef :=
  posDef_bernoulliPrefix_sum hp fun _ ↦ posDef_intermittentRiccati_of_isUnit hA C hP₀ hQ hR _ k

theorem expectedIntermittentRiccati_smul (Q P₀ : Matrix n n 𝕜) (R : Matrix m m 𝕜) {α : ℝ}
    (hα : 0 < α) (p : ℝ) (k : ℕ) : expectedIntermittentRiccati A C ((α : 𝕜) • Q) ((α : 𝕜) • P₀)
      ((α : 𝕜) • R) p k = (α : 𝕜) • expectedIntermittentRiccati A C Q P₀ R p k := by
  simp only [expectedIntermittentRiccati_def, intermittentRiccati_smul A C Q P₀ R hα,
    Finset.smul_sum, smul_comm (bernoulliPrefixProb p _ : 𝕜) (α : 𝕜)]

theorem expectedIntermittentRiccati_conj [DecidableEq n] (Q P₀ : Matrix n n 𝕜) (R : Matrix m m 𝕜)
    {T : Matrix n n 𝕜} (hT : IsUnit T) (p : ℝ) (k : ℕ) :
    expectedIntermittentRiccati (T⁻¹ * A * T) (C * T) (T⁻¹ * Q * (T⁻¹)ᴴ) (T⁻¹ * P₀ * (T⁻¹)ᴴ) R
        p k = T⁻¹ * expectedIntermittentRiccati A C Q P₀ R p k * (T⁻¹)ᴴ := by
  simp only [expectedIntermittentRiccati_def, intermittentRiccati_conj A C Q P₀ R hT,
    Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]

theorem expectedIntermittentRiccati_mono {Q₁ Q₂ P₀₁ P₀₂ : Matrix n n 𝕜} {R₁ R₂ : Matrix m m 𝕜}
    (hP₀₁ : P₀₁.PosSemidef) (hP₀ : P₀₁ ≤ P₀₂) (hQ₁ : Q₁.PosSemidef) (hQ : Q₁ ≤ Q₂)
    (hR₁ : R₁.PosDef) (hR : R₁ ≤ R₂) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    expectedIntermittentRiccati A C Q₁ P₀₁ R₁ p k ≤
      expectedIntermittentRiccati A C Q₂ P₀₂ R₂ p k := by
  rw [le_iff, expectedIntermittentRiccati_def, expectedIntermittentRiccati_def,
    ← Finset.sum_sub_distrib]
  refine posSemidef_sum Finset.univ fun σ _ ↦ ?_; rw [← smul_sub]
  exact (intermittentRiccati_mono_params A C hP₀₁ hP₀ hQ₁ hQ hR₁ hR _ k).smul
    (ofReal_nonneg_rclike (bernoulliPrefixProb_nonneg hp σ))

omit [Fintype n] in
private lemma sum_couplingWeight_comp (k : ℕ) (f : (Fin k → Bool) → Matrix n n 𝕜)
    (c : Fin 3 → Bool) (w : Fin 3 → ℝ) (p : ℝ)
    (hstep : ∀ G : Bool → Matrix n n 𝕜,
      (∑ t : Fin 3, (w t : 𝕜) • G (c t)) = (p : 𝕜) • G true + ((1 - p : ℝ) : 𝕜) • G false) :
    ∑ τ : Fin k → Fin 3, (∏ i : Fin k, (w (τ i) : 𝕜)) • f (fun i ↦ c (τ i)) =
      ∑ σ : Fin k → Bool, (bernoulliPrefixProb p σ : 𝕜) • f σ := by
  induction k with
  | zero =>
    rw [Fintype.sum_unique, Fintype.sum_unique]
    simp only [Fintype.prod_empty, one_smul, bernoulliPrefixProb_zero, RCLike.ofReal_one]
    exact congrArg f (funext fun i ↦ Fin.elim0 i)
  | succ k ih =>
    let e3 : Fin 3 × (Fin k → Fin 3) ≃ (Fin (k + 1) → Fin 3) := Fin.snocEquiv (fun _ ↦ Fin 3)
    let eb : Bool × (Fin k → Bool) ≃ (Fin (k + 1) → Bool) := Fin.snocEquiv (fun _ ↦ Bool)
    rw [← Fintype.sum_equiv e3 _ (fun τ ↦ (∏ i, (w (τ i) : 𝕜)) • f (fun i ↦ c (τ i)))
      (fun _ ↦ rfl), ← Fintype.sum_equiv eb _ (fun σ ↦ (bernoulliPrefixProb p σ : 𝕜) • f σ)
      (fun _ ↦ rfl)]
    simp only [e3, eb, Fin.snocEquiv_apply]; rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hcomp : ∀ (t : Fin 3) (τ : Fin k → Fin 3),
        (fun i : Fin (k + 1) ↦ c (Fin.snoc (α := fun _ ↦ Fin 3) τ t i)) =
          Fin.snoc (α := fun _ ↦ Bool) (fun i ↦ c (τ i)) (c t) := fun t τ ↦ by
      ext i; cases i using Fin.lastCases with
      | last => rw [Fin.snoc_last, Fin.snoc_last]
      | cast j => rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
    have hcomm : ∀ (t : Fin 3) (τ : Fin k → Fin 3),
        (∏ i : Fin (k + 1), (w (Fin.snoc (α := fun _ ↦ Fin 3) τ t i) : 𝕜)) •
            f (fun i ↦ c (Fin.snoc (α := fun _ ↦ Fin 3) τ t i)) =
          (w t : 𝕜) • ((∏ i : Fin k, (w (τ i) : 𝕜)) •
            f (Fin.snoc (α := fun _ ↦ Bool) (fun i ↦ c (τ i)) (c t))) := fun t τ ↦ by
      have hp : (∏ i : Fin (k + 1), (w (Fin.snoc (α := fun _ ↦ Fin 3) τ t i) : 𝕜)) =
          (w t : 𝕜) * (∏ i : Fin k, (w (τ i) : 𝕜)) := by
        rw [Fin.prod_univ_castSucc, Fin.snoc_last, mul_comm]
        congr 1; exact Finset.prod_congr rfl fun i _ ↦ by rw [Fin.snoc_castSucc]
      rw [hcomp t τ, hp, mul_smul]
    have hinner : ∀ t : Fin 3, (∑ τ : Fin k → Fin 3, (∏ i : Fin k, (w (τ i) : 𝕜)) •
        f (Fin.snoc (α := fun _ ↦ Bool) (fun i ↦ c (τ i)) (c t))) = ∑ σ : Fin k → Bool,
          (bernoulliPrefixProb p σ : 𝕜) • f (Fin.snoc (α := fun _ ↦ Bool) σ (c t)) := fun t ↦
      ih (fun σ ↦ f (Fin.snoc (α := fun _ ↦ Bool) σ (c t)))
    simp_rw [hcomm, ← Finset.smul_sum, hinner, Finset.smul_sum]
    nth_rw 1 [Finset.sum_comm]; nth_rw 2 [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hL : ∀ t : Fin 3, (w t : 𝕜) • ((bernoulliPrefixProb p σ : 𝕜) •
        f (Fin.snoc (α := fun _ ↦ Bool) σ (c t))) = (bernoulliPrefixProb p σ : 𝕜) •
          ((w t : 𝕜) • f (Fin.snoc (α := fun _ ↦ Bool) σ (c t))) := fun t ↦ smul_comm _ _ _
    simp_rw [hL, ← Finset.smul_sum, hstep (fun b ↦ f (Fin.snoc (α := fun _ ↦ Bool) σ b)),
      bernoulliPrefixProb_snoc, RCLike.ofReal_mul, ← smul_smul, ← Finset.smul_sum,
      Fintype.sum_bool, Bool.false_eq_true, ite_true, ite_false]

/-- **Arrival-probability antitonicity** of `expectedIntermittentRiccati`. -/
theorem expectedIntermittentRiccati_antitone_prob {Q P₀ : Matrix n n 𝕜} {R : Matrix m m 𝕜}
    (hP₀ : P₀.PosSemidef) (hQ : Q.PosSemidef) (hR : R.PosDef) {p₁ p₂ : ℝ}
    (hp₁ : p₁ ∈ Set.Icc (0 : ℝ) 1) (hp₂ : p₂ ∈ Set.Icc (0 : ℝ) 1) (hp₁₂ : p₁ ≤ p₂) (k : ℕ) :
    expectedIntermittentRiccati A C Q P₀ R p₂ k ≤
      expectedIntermittentRiccati A C Q P₀ R p₁ k := by
  let c₁ : Fin 3 → Bool := ![false, false, true]; let c₂ : Fin 3 → Bool := ![false, true, true]
  let w : Fin 3 → ℝ := ![1 - p₂, p₂ - p₁, p₁]
  let f : (Fin k → Bool) → Matrix n n 𝕜 := fun σ ↦
    intermittentRiccati A C Q P₀ R (fun i ↦ if h : i < k then σ ⟨i, h⟩ else false) k
  have hw_nonneg : ∀ t : Fin 3, 0 ≤ w t := fun t ↦ by
    fin_cases t
    · exact sub_nonneg.mpr hp₂.2
    · exact sub_nonneg.mpr hp₁₂
    · exact hp₁.1
  have hc_le : ∀ t : Fin 3, c₁ t ≤ c₂ t := fun t ↦ by fin_cases t <;> decide
  have h1 : ∑ τ : Fin k → Fin 3, (∏ i : Fin k, (w (τ i) : 𝕜)) • f (fun i ↦ c₁ (τ i)) =
      expectedIntermittentRiccati A C Q P₀ R p₁ k := by
    refine sum_couplingWeight_comp k f c₁ w p₁ fun G ↦ ?_
    simp only [Fin.sum_univ_three, w, c₁, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    rw [show ((1 - p₁ : ℝ) : 𝕜) = ((1 - p₂ : ℝ) : 𝕜) + ((p₂ - p₁ : ℝ) : 𝕜) by
      rw [← RCLike.ofReal_add]; ring_nf, add_smul]; abel
  have h2 : ∑ τ : Fin k → Fin 3, (∏ i : Fin k, (w (τ i) : 𝕜)) • f (fun i ↦ c₂ (τ i)) =
      expectedIntermittentRiccati A C Q P₀ R p₂ k := by
    refine sum_couplingWeight_comp k f c₂ w p₂ fun G ↦ ?_
    simp only [Fin.sum_univ_three, w, c₂, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    rw [show (p₂ : 𝕜) = ((p₂ - p₁ : ℝ) : 𝕜) + (p₁ : 𝕜) by
      rw [← RCLike.ofReal_add]; ring_nf, add_smul]; abel
  rw [le_iff, ← h1, ← h2, ← Finset.sum_sub_distrib]
  refine posSemidef_sum Finset.univ fun τ _ ↦ ?_; rw [← smul_sub]
  have hprod : (0 : 𝕜) ≤ (∏ i : Fin k, (w (τ i) : 𝕜)) := by
    rw [← map_prod (algebraMap ℝ 𝕜)]
    exact ofReal_nonneg_rclike (Finset.prod_nonneg (s := Finset.univ) fun i _ ↦ hw_nonneg (τ i))
  refine PosSemidef.smul ?_ hprod
  rw [← le_iff]; exact intermittentRiccati_antitone_gamma A C hP₀ hQ hR k fun i hi ↦ by
    split_ifs; exact hc_le (τ ⟨i, hi⟩)

end ExpectedRiccati

section BoundednessAndCriticalValue
variable {n m 𝕜 : Type*} [Fintype n] [Fintype m] [DecidableEq m] [RCLike 𝕜]

/-- Uniform Loewner boundedness of `expectedIntermittentRiccati A C Q P₀ R p k`. -/
def IsExpectedRiccatiBounded (A : Matrix n n 𝕜) (C : Matrix m n 𝕜) (Q P₀ : Matrix n n 𝕜)
    (R : Matrix m m 𝕜) (p : ℝ) : Prop :=
  ∃ M : Matrix n n 𝕜, M.PosSemidef ∧
    ∀ k : ℕ, (M - expectedIntermittentRiccati A C Q P₀ R p k).PosSemidef

lemma isExpectedRiccatiBounded_def (A : Matrix n n 𝕜) (C : Matrix m n 𝕜)
    (Q P₀ : Matrix n n 𝕜) (R : Matrix m m 𝕜) (p : ℝ) : IsExpectedRiccatiBounded A C Q P₀ R p =
      (∃ M : Matrix n n 𝕜, M.PosSemidef ∧
        ∀ k : ℕ, (M - expectedIntermittentRiccati A C Q P₀ R p k).PosSemidef) := rfl
@[simp, grind =] lemma isExpectedRiccatiBounded_iff (A : Matrix n n 𝕜) (C : Matrix m n 𝕜)
    (Q P₀ : Matrix n n 𝕜) (R : Matrix m m 𝕜) (p : ℝ) : IsExpectedRiccatiBounded A C Q P₀ R p ↔
      ∃ M : Matrix n n 𝕜, M.PosSemidef ∧
        ∀ k : ℕ, (M - expectedIntermittentRiccati A C Q P₀ R p k).PosSemidef := Iff.rfl

/-- Equivalence between uniform Loewner boundedness and uniform real-trace boundedness. -/
theorem isExpectedRiccatiBounded_iff_trace_bdd {A : Matrix n n 𝕜} {C : Matrix m n 𝕜}
    {Q P₀ : Matrix n n 𝕜} {R : Matrix m m 𝕜} (hP₀ : P₀.PosSemidef) (hQ : Q.PosSemidef)
    (hR : R.PosDef) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    IsExpectedRiccatiBounded A C Q P₀ R p ↔
      ∃ B : ℝ, ∀ k : ℕ, RCLike.re (expectedIntermittentRiccati A C Q P₀ R p k).trace ≤ B := by
  classical
  constructor
  · rintro ⟨M, _, hM⟩; refine ⟨RCLike.re M.trace, fun k ↦ ?_⟩
    have htr := (hM k).trace_nonneg
    rw [RCLike.nonneg_iff, Matrix.trace_sub, map_sub] at htr; linarith [htr.1]
  · rintro ⟨B, hB⟩
    have hB0 : 0 ≤ B := by
      have h0 := (posSemidef_expectedIntermittentRiccati A C hP₀ hQ hR hp 0).trace_nonneg
      rw [RCLike.nonneg_iff] at h0; exact h0.1.trans (hB 0)
    refine ⟨(B : 𝕜) • (1 : Matrix n n 𝕜), PosSemidef.one.smul (ofReal_nonneg_rclike hB0),
      fun k ↦ ?_⟩
    have h1 := posSemidef_re_trace_smul_one_sub
      (posSemidef_expectedIntermittentRiccati A C hP₀ hQ hR hp k)
    have h2 : ((B : 𝕜) • (1 : Matrix n n 𝕜) -
        (RCLike.re (expectedIntermittentRiccati A C Q P₀ R p k).trace : 𝕜) •
          (1 : Matrix n n 𝕜)).PosSemidef := by
      rw [← sub_smul, ← RCLike.ofReal_sub]
      exact PosSemidef.one.smul (ofReal_nonneg_rclike (sub_nonneg.mpr (hB k)))
    simpa only [sub_add_sub_cancel] using h2.add h1

theorem isExpectedRiccatiBounded_mono_prob (A : Matrix n n 𝕜) (C : Matrix m n 𝕜)
    {Q P₀ : Matrix n n 𝕜} {R : Matrix m m 𝕜} (hP₀ : P₀.PosSemidef) (hQ : Q.PosSemidef)
    (hR : R.PosDef) {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Set.Icc (0 : ℝ) 1) (hp₂ : p₂ ∈ Set.Icc (0 : ℝ) 1)
    (hp₁₂ : p₁ ≤ p₂) (hbdd : IsExpectedRiccatiBounded A C Q P₀ R p₁) :
    IsExpectedRiccatiBounded A C Q P₀ R p₂ := by
  obtain ⟨M, hM_psd, hM⟩ := hbdd; refine ⟨M, hM_psd, fun k ↦ ?_⟩
  have hle := expectedIntermittentRiccati_antitone_prob A C hP₀ hQ hR hp₁ hp₂ hp₁₂ k
  rw [le_iff] at hle; simpa only [sub_add_sub_cancel] using (hM k).add hle

theorem isExpectedRiccatiBounded_mono_params (A : Matrix n n 𝕜) (C : Matrix m n 𝕜)
    {Q₁ Q₂ P₀₁ P₀₂ : Matrix n n 𝕜} {R₁ R₂ : Matrix m m 𝕜}
    (hP₀₁ : P₀₁.PosSemidef) (hP₀ : P₀₁ ≤ P₀₂) (hQ₁ : Q₁.PosSemidef) (hQ : Q₁ ≤ Q₂)
    (hR₁ : R₁.PosDef) (hR : R₁ ≤ R₂) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hbdd : IsExpectedRiccatiBounded A C Q₂ P₀₂ R₂ p) :
    IsExpectedRiccatiBounded A C Q₁ P₀₁ R₁ p := by
  obtain ⟨M, hM_psd, hM⟩ := hbdd; refine ⟨M, hM_psd, fun k ↦ ?_⟩
  have hle := expectedIntermittentRiccati_mono A C hP₀₁ hP₀ hQ₁ hQ hR₁ hR hp k
  rw [le_iff] at hle; simpa only [sub_add_sub_cancel] using (hM k).add hle

theorem isExpectedRiccatiBounded_smul (A : Matrix n n 𝕜) (C : Matrix m n 𝕜)
    (Q P₀ : Matrix n n 𝕜) (R : Matrix m m 𝕜) {α : ℝ} (hα : 0 < α) (p : ℝ) :
    IsExpectedRiccatiBounded A C ((α : 𝕜) • Q) ((α : 𝕜) • P₀) ((α : 𝕜) • R) p ↔
      IsExpectedRiccatiBounded A C Q P₀ R p := by
  constructor
  · rintro ⟨M, hM_psd, hM⟩
    have hnonneg : (0 : 𝕜) ≤ ((α⁻¹ : ℝ) : 𝕜) :=
      ofReal_nonneg_rclike (𝕜 := 𝕜) (inv_pos.mpr hα).le
    refine ⟨((α⁻¹ : ℝ) : 𝕜) • M, hM_psd.smul hnonneg, fun k ↦ ?_⟩
    have hstep := (hM k).smul hnonneg
    have hinv : ((α⁻¹ : ℝ) : 𝕜) * (α : 𝕜) = 1 := by
      rw [← map_mul (algebraMap ℝ 𝕜), inv_mul_cancel₀ hα.ne', map_one]
    rwa [expectedIntermittentRiccati_smul A C Q P₀ R hα, smul_sub, smul_smul, hinv, one_smul]
      at hstep
  · rintro ⟨M, hM_psd, hM⟩
    refine ⟨(α : 𝕜) • M, hM_psd.smul (ofReal_nonneg_rclike hα.le), fun k ↦ ?_⟩
    rw [expectedIntermittentRiccati_smul A C Q P₀ R hα, ← smul_sub]
    exact (hM k).smul (ofReal_nonneg_rclike hα.le)

theorem isExpectedRiccatiBounded_conj [DecidableEq n] (A : Matrix n n 𝕜) (C : Matrix m n 𝕜)
    (Q P₀ : Matrix n n 𝕜) (R : Matrix m m 𝕜) {T : Matrix n n 𝕜} (hT : IsUnit T) (p : ℝ) :
    IsExpectedRiccatiBounded (T⁻¹ * A * T) (C * T) (T⁻¹ * Q * (T⁻¹)ᴴ) (T⁻¹ * P₀ * (T⁻¹)ᴴ) R p ↔
      IsExpectedRiccatiBounded A C Q P₀ R p := by
  have hTdet := (Matrix.isUnit_iff_isUnit_det T).mp hT; constructor
  · rintro ⟨M, hM_psd, hM⟩; refine ⟨T * M * Tᴴ, hM_psd.mul_mul_conjTranspose_same T, fun k ↦ ?_⟩
    have hstep := (hM k).mul_mul_conjTranspose_same T
    rw [expectedIntermittentRiccati_conj A C Q P₀ R hT, Matrix.mul_sub, Matrix.sub_mul] at hstep
    have hTT : (T⁻¹)ᴴ * Tᴴ = 1 := by
      simpa only [conjTranspose_mul, conjTranspose_one] using
        congrArg conjTranspose (mul_nonsing_inv T hTdet)
    have hcancel : T * (T⁻¹ * expectedIntermittentRiccati A C Q P₀ R p k * (T⁻¹)ᴴ) * Tᴴ =
        expectedIntermittentRiccati A C Q P₀ R p k := by
      calc T * (T⁻¹ * expectedIntermittentRiccati A C Q P₀ R p k * (T⁻¹)ᴴ) * Tᴴ
          = (T * T⁻¹) * expectedIntermittentRiccati A C Q P₀ R p k * ((T⁻¹)ᴴ * Tᴴ) := by
            simp only [Matrix.mul_assoc]
        _ = expectedIntermittentRiccati A C Q P₀ R p k := by
            rw [mul_nonsing_inv T hTdet, hTT, Matrix.one_mul, Matrix.mul_one]
    rwa [hcancel] at hstep
  · rintro ⟨M, hM_psd, hM⟩
    refine ⟨T⁻¹ * M * (T⁻¹)ᴴ, hM_psd.mul_mul_conjTranspose_same T⁻¹, fun k ↦ ?_⟩
    rw [expectedIntermittentRiccati_conj A C Q P₀ R hT, ← Matrix.sub_mul, ← Matrix.mul_sub]
    exact (hM k).mul_mul_conjTranspose_same T⁻¹

/-- Critical arrival probability $p_c(A, C, Q, P_0, R)$: infimum of `p ∈ [0, 1]` for which the
expected intermittent Riccati sequence starting from `P₀` is uniformly bounded. -/
noncomputable def criticalArrivalProb (A : Matrix n n 𝕜) (C : Matrix m n 𝕜)
    (Q P₀ : Matrix n n 𝕜) (R : Matrix m m 𝕜) : ℝ :=
  sInf {p : ℝ | p ∈ Set.Icc (0 : ℝ) 1 ∧ IsExpectedRiccatiBounded A C Q P₀ R p}
lemma criticalArrivalProb_def (A : Matrix n n 𝕜) (C : Matrix m n 𝕜) (Q P₀ : Matrix n n 𝕜)
    (R : Matrix m m 𝕜) : criticalArrivalProb A C Q P₀ R =
      sInf {p : ℝ | p ∈ Set.Icc (0 : ℝ) 1 ∧ IsExpectedRiccatiBounded A C Q P₀ R p} := rfl
/-- Initial-condition-uniform critical arrival probability: infimum of `p ∈ [0, 1]` for which the
expected intermittent Riccati sequence is uniformly bounded for every `P₀ ≥ 0`. -/
noncomputable def uniformCriticalArrivalProb (A : Matrix n n 𝕜) (C : Matrix m n 𝕜)
    (Q : Matrix n n 𝕜) (R : Matrix m m 𝕜) : ℝ :=
  sInf {p : ℝ | p ∈ Set.Icc (0 : ℝ) 1 ∧
    ∀ P₀ : Matrix n n 𝕜, P₀.PosSemidef → IsExpectedRiccatiBounded A C Q P₀ R p}
lemma uniformCriticalArrivalProb_def (A : Matrix n n 𝕜) (C : Matrix m n 𝕜) (Q : Matrix n n 𝕜)
    (R : Matrix m m 𝕜) : uniformCriticalArrivalProb A C Q R = sInf {p : ℝ | p ∈ Set.Icc (0 : ℝ) 1 ∧
      ∀ P₀ : Matrix n n 𝕜, P₀.PosSemidef → IsExpectedRiccatiBounded A C Q P₀ R p} := rfl
/-- Normalized critical arrival probability $f_c(A, C) = p_c(A, C, I_n, I_n, I_m)$. -/
noncomputable def normalizedCriticalProb [DecidableEq n] (A : Matrix n n 𝕜) (C : Matrix m n 𝕜) :
    ℝ := criticalArrivalProb A C 1 1 1
lemma normalizedCriticalProb_def [DecidableEq n] (A : Matrix n n 𝕜) (C : Matrix m n 𝕜) :
    normalizedCriticalProb A C = criticalArrivalProb A C (1 : Matrix n n 𝕜) 1 1 := rfl
private lemma bddBelow_fixedBoundedSet (A : Matrix n n 𝕜) (C : Matrix m n 𝕜) (Q P₀ : Matrix n n 𝕜)
    (R : Matrix m m 𝕜) :
    BddBelow {p : ℝ | p ∈ Set.Icc (0 : ℝ) 1 ∧ IsExpectedRiccatiBounded A C Q P₀ R p} :=
  ⟨0, fun _ hq ↦ hq.1.1⟩
private lemma bddBelow_expectedBoundedSet (A : Matrix n n 𝕜) (C : Matrix m n 𝕜) (Q : Matrix n n 𝕜)
    (R : Matrix m m 𝕜) : BddBelow {p : ℝ | p ∈ Set.Icc (0 : ℝ) 1 ∧
      ∀ P₀ : Matrix n n 𝕜, P₀.PosSemidef → IsExpectedRiccatiBounded A C Q P₀ R p} :=
  ⟨0, fun _ hq ↦ hq.1.1⟩
theorem criticalArrivalProb_nonneg (A : Matrix n n 𝕜) (C : Matrix m n 𝕜) (Q P₀ : Matrix n n 𝕜)
    (R : Matrix m m 𝕜) : 0 ≤ criticalArrivalProb A C Q P₀ R := Real.sInf_nonneg fun _ hp ↦ hp.1.1
theorem criticalArrivalProb_le_one (A : Matrix n n 𝕜) (C : Matrix m n 𝕜) (Q P₀ : Matrix n n 𝕜)
    (R : Matrix m m 𝕜) : criticalArrivalProb A C Q P₀ R ≤ 1 := by
  let S : Set ℝ := {p : ℝ | p ∈ Set.Icc (0 : ℝ) 1 ∧ IsExpectedRiccatiBounded A C Q P₀ R p}
  change sInf S ≤ 1; by_cases hne : S.Nonempty
  · obtain ⟨p, hp⟩ := hne; exact (csInf_le (bddBelow_fixedBoundedSet A C Q P₀ R) hp).trans hp.1.2
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]; norm_num
theorem criticalArrivalProb_mem_Icc (A : Matrix n n 𝕜) (C : Matrix m n 𝕜) (Q P₀ : Matrix n n 𝕜)
    (R : Matrix m m 𝕜) : criticalArrivalProb A C Q P₀ R ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨criticalArrivalProb_nonneg A C Q P₀ R, criticalArrivalProb_le_one A C Q P₀ R⟩
theorem uniformCriticalArrivalProb_nonneg (A : Matrix n n 𝕜) (C : Matrix m n 𝕜)
    (Q : Matrix n n 𝕜) (R : Matrix m m 𝕜) : 0 ≤ uniformCriticalArrivalProb A C Q R :=
  Real.sInf_nonneg fun _ hp ↦ hp.1.1
theorem uniformCriticalArrivalProb_le_one (A : Matrix n n 𝕜) (C : Matrix m n 𝕜)
    (Q : Matrix n n 𝕜) (R : Matrix m m 𝕜) : uniformCriticalArrivalProb A C Q R ≤ 1 := by
  let S : Set ℝ := {p : ℝ | p ∈ Set.Icc (0 : ℝ) 1 ∧
    ∀ P₀ : Matrix n n 𝕜, P₀.PosSemidef → IsExpectedRiccatiBounded A C Q P₀ R p}
  change sInf S ≤ 1; by_cases hne : S.Nonempty
  · obtain ⟨p, hp⟩ := hne; exact (csInf_le (bddBelow_expectedBoundedSet A C Q R) hp).trans hp.1.2
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]; norm_num
theorem uniformCriticalArrivalProb_mem_Icc (A : Matrix n n 𝕜) (C : Matrix m n 𝕜)
    (Q : Matrix n n 𝕜) (R : Matrix m m 𝕜) :
    uniformCriticalArrivalProb A C Q R ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨uniformCriticalArrivalProb_nonneg A C Q R, uniformCriticalArrivalProb_le_one A C Q R⟩
theorem isExpectedRiccatiBounded_of_gt_uniformCriticalArrivalProb (A : Matrix n n 𝕜)
    (C : Matrix m n 𝕜) {Q : Matrix n n 𝕜} {R : Matrix m m 𝕜} (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hne : ({p : ℝ | p ∈ Set.Icc (0 : ℝ) 1 ∧
      ∀ P₀ : Matrix n n 𝕜, P₀.PosSemidef → IsExpectedRiccatiBounded A C Q P₀ R p}).Nonempty)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hgt : uniformCriticalArrivalProb A C Q R < p)
    {P₀ : Matrix n n 𝕜} (hP₀ : P₀.PosSemidef) : IsExpectedRiccatiBounded A C Q P₀ R p := by
  obtain ⟨p', hp', hlt⟩ := (csInf_lt_iff (bddBelow_expectedBoundedSet A C Q R) hne).mp hgt
  exact isExpectedRiccatiBounded_mono_prob A C hP₀ hQ hR hp'.1 hp hlt.le (hp'.2 P₀ hP₀)
theorem not_isExpectedRiccatiBounded_of_lt_uniformCriticalArrivalProb (A : Matrix n n 𝕜)
    (C : Matrix m n 𝕜) (Q : Matrix n n 𝕜) (R : Matrix m m 𝕜) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hlt : p < uniformCriticalArrivalProb A C Q R) :
    ∃ P₀ : Matrix n n 𝕜, P₀.PosSemidef ∧ ¬ IsExpectedRiccatiBounded A C Q P₀ R p := by
  by_contra hnot; push Not at hnot
  exact hlt.not_ge (csInf_le (bddBelow_expectedBoundedSet A C Q R) ⟨hp, hnot⟩)
/-- Scalar extension of `criticalArrivalProb` from `ℝ` to `ℂ`. -/
theorem criticalArrivalProb_map_ofReal (A : Matrix n n ℝ) (C : Matrix m n ℝ)
    {Q P₀ : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hQ : Q.PosSemidef) (hP₀ : P₀.PosSemidef) (hR : R.PosDef) :
    criticalArrivalProb (A.map Complex.ofRealHom) (C.map Complex.ofRealHom)
        (Q.map Complex.ofRealHom) (P₀.map Complex.ofRealHom) (R.map Complex.ofRealHom) =
      criticalArrivalProb A C Q P₀ R := by
  classical
  rw [criticalArrivalProb_def, criticalArrivalProb_def]; congr 1; ext p
  refine and_congr_right fun hp ↦ ⟨fun hℂ ↦ ?_, fun hℝ ↦ ?_⟩
  · obtain ⟨B, hB⟩ := (isExpectedRiccatiBounded_iff_trace_bdd (posSemidef_map_ofReal hP₀)
      (posSemidef_map_ofReal hQ) (posDef_map_ofReal hR) hp).mp hℂ
    refine (isExpectedRiccatiBounded_iff_trace_bdd hP₀ hQ hR hp).mpr ⟨B, fun k ↦ ?_⟩
    have hk := hB k; rw [expectedIntermittentRiccati_map_ofReal] at hk
    simpa [Matrix.trace, Matrix.diag_apply] using hk
  · obtain ⟨M, hM_psd, hM⟩ := hℝ
    refine ⟨M.map Complex.ofRealHom, posSemidef_map_ofReal hM_psd, fun k ↦ ?_⟩
    rw [expectedIntermittentRiccati_map_ofReal, ← Matrix.map_sub Complex.ofRealHom (map_sub _)]
    exact posSemidef_map_ofReal (hM k)
/-- Scalar extension of `uniformCriticalArrivalProb` from `ℝ` to `ℂ`. -/
theorem uniformCriticalArrivalProb_map_ofReal (A : Matrix n n ℝ) (C : Matrix m n ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef) :
    uniformCriticalArrivalProb (A.map Complex.ofRealHom) (C.map Complex.ofRealHom)
        (Q.map Complex.ofRealHom) (R.map Complex.ofRealHom) =
      uniformCriticalArrivalProb A C Q R := by
  classical
  rw [uniformCriticalArrivalProb_def, uniformCriticalArrivalProb_def]; congr 1; ext p
  refine and_congr_right fun hp ↦ ⟨fun hℂ P₀ hP₀ ↦ ?_, fun hℝ P₀ℂ hP₀ℂ ↦ ?_⟩
  · obtain ⟨B, hB⟩ := (isExpectedRiccatiBounded_iff_trace_bdd (posSemidef_map_ofReal hP₀)
      (posSemidef_map_ofReal hQ) (posDef_map_ofReal hR) hp).mp (hℂ _ (posSemidef_map_ofReal hP₀))
    refine (isExpectedRiccatiBounded_iff_trace_bdd hP₀ hQ hR hp).mpr ⟨B, fun k ↦ ?_⟩
    have hk := hB k; rw [expectedIntermittentRiccati_map_ofReal] at hk
    simpa [Matrix.trace, Matrix.diag_apply] using hk
  · let t : ℝ := Complex.re P₀ℂ.trace
    have ht0 : 0 ≤ t := (RCLike.nonneg_iff.mp hP₀ℂ.trace_nonneg).1
    let P₀ : Matrix n n ℝ := t • 1
    have hP₀_map : P₀.map Complex.ofRealHom = (t : ℂ) • (1 : Matrix n n ℂ) := by
      ext i j; by_cases hij : i = j <;> simp [P₀, hij]
    obtain ⟨M, hM_psd, hM⟩ := hℝ P₀ (PosSemidef.one.smul ht0)
    refine isExpectedRiccatiBounded_mono_params _ _ hP₀ℂ
      (hP₀_map ▸ posSemidef_le_re_trace_smul_one hP₀ℂ) (posSemidef_map_ofReal hQ) le_rfl
      (posDef_map_ofReal hR) le_rfl hp ⟨M.map Complex.ofRealHom, posSemidef_map_ofReal hM_psd,
        fun k ↦ ?_⟩
    rw [expectedIntermittentRiccati_map_ofReal, ← Matrix.map_sub Complex.ofRealHom (map_sub _)]
    exact posSemidef_map_ofReal (hM k)
end BoundednessAndCriticalValue

/-! ### 4. Subsystem Blocks, Equiblocks, Non-Degeneracy, and Complex Detectability -/

section BlocksAndEquiblocks

/-- Principal submatrix $A_{\mathcal I}$ on an index finset $\mathcal I \subseteq n$. -/
def blockMatrix {n R : Type*} (A : Matrix n n R) (ℐ : Finset n) : Matrix ℐ ℐ R :=
  A.submatrix (↑) (↑)
lemma blockMatrix_def {n R : Type*} (A : Matrix n n R) (ℐ : Finset n) :
    blockMatrix A ℐ = A.submatrix (↑) (↑) := rfl
@[simp, grind =] lemma blockMatrix_apply {n R : Type*} (A : Matrix n n R) (ℐ : Finset n)
    (i j : ℐ) : blockMatrix A ℐ i j = A i.1 j.1 := rfl

/-- Column-restricted observation matrix $C_{\mathcal I}$ on $\mathcal I \subseteq n$. -/
def blockObs {m n R : Type*} (C : Matrix m n R) (ℐ : Finset n) : Matrix m ℐ R :=
  C.submatrix id (↑)
lemma blockObs_def {m n R : Type*} (C : Matrix m n R) (ℐ : Finset n) :
    blockObs C ℐ = C.submatrix id (↑) := rfl
@[simp, grind =] lemma blockObs_apply {m n R : Type*} (C : Matrix m n R) (ℐ : Finset n)
    (i : m) (j : ℐ) : blockObs C ℐ i j = C i j.1 := rfl
@[simp] theorem blockMatrix_diagonal {n R : Type*} [DecidableEq n] [Zero R] (d : n → R)
    (ℐ : Finset n) : blockMatrix (diagonal d) ℐ = diagonal (fun i : ℐ ↦ d i.1) := by
  ext i j; by_cases hij : i = j <;> simp [hij]
theorem isHermitian_blockMatrix {n R : Type*} [Star R] {A : Matrix n n R} (hA : A.IsHermitian)
    (ℐ : Finset n) : (blockMatrix A ℐ).IsHermitian := hA.submatrix ((↑) : ℐ → n)
theorem posSemidef_blockMatrix {n R : Type*} [Ring R] [PartialOrder R] [StarRing R]
    {A : Matrix n n R} (hA : A.PosSemidef) (ℐ : Finset n) : (blockMatrix A ℐ).PosSemidef :=
  hA.submatrix ((↑) : ℐ → n)
theorem posDef_blockMatrix {n R : Type*} [Ring R] [PartialOrder R] [StarRing R]
    {A : Matrix n n R} (hA : A.PosDef) (ℐ : Finset n) : (blockMatrix A ℐ).PosDef :=
  hA.submatrix Subtype.coe_injective

/-- Index finset `ℐ` is an **equiblock** for `lam : n → ℂ` iff all eigenvalues in `ℐ` share
the same modulus. -/
def IsEquiblock {n : Type*} (lam : n → ℂ) (ℐ : Finset n) : Prop :=
  ∀ i ∈ ℐ, ∀ j ∈ ℐ, ‖lam i‖ = ‖lam j‖
lemma isEquiblock_def {n : Type*} (lam : n → ℂ) (ℐ : Finset n) :
    IsEquiblock lam ℐ = ∀ i ∈ ℐ, ∀ j ∈ ℐ, ‖lam i‖ = ‖lam j‖ := rfl
@[simp, grind =] lemma isEquiblock_iff {n : Type*} (lam : n → ℂ) (ℐ : Finset n) :
    IsEquiblock lam ℐ ↔ ∀ i ∈ ℐ, ∀ j ∈ ℐ, ‖lam i‖ = ‖lam j‖ := Iff.rfl
lemma isEquiblock_empty {n : Type*} (lam : n → ℂ) : IsEquiblock lam ∅ := by simp
lemma isEquiblock_singleton {n : Type*} (lam : n → ℂ) (i : n) :
    IsEquiblock lam {i} := by simp
theorem IsEquiblock.mono {n : Type*} {lam : n → ℂ} {ℐ 𝒥 : Finset n} (hsub : 𝒥 ⊆ ℐ)
    (hℐ : IsEquiblock lam ℐ) : IsEquiblock lam 𝒥 :=
  fun i hi j hj ↦ hℐ i (hsub hi) j (hsub hj)

/-- Maximum equiblock dimension $\mathcal{D}$ associated with `lam : n → ℂ`. -/
noncomputable def maxEquiblockDim {n : Type*} (lam : n → ℂ) : ℕ :=
  sSup {k : ℕ | ∃ ℐ : Finset n, IsEquiblock lam ℐ ∧ ℐ.card = k}
lemma maxEquiblockDim_def {n : Type*} (lam : n → ℂ) : maxEquiblockDim lam =
    sSup {k : ℕ | ∃ ℐ : Finset n, IsEquiblock lam ℐ ∧ ℐ.card = k} := rfl

private lemma bddAbove_equiblockCards {n : Type*} [Finite n] (lam : n → ℂ) :
    BddAbove {k : ℕ | ∃ ℐ : Finset n, IsEquiblock lam ℐ ∧ ℐ.card = k} := by
  have _ := Fintype.ofFinite n
  exact ⟨Fintype.card n, by rintro _ ⟨ℐ, _, rfl⟩; exact Finset.card_le_univ ℐ⟩

theorem card_le_maxEquiblockDim {n : Type*} [Finite n] {lam : n → ℂ} {ℐ : Finset n}
    (hℐ : IsEquiblock lam ℐ) : ℐ.card ≤ maxEquiblockDim lam :=
  le_csSup (bddAbove_equiblockCards lam) ⟨ℐ, hℐ, rfl⟩
theorem maxEquiblockDim_le_card {n : Type*} [Fintype n] (lam : n → ℂ) :
    maxEquiblockDim lam ≤ Fintype.card n := by
  have hne : {k : ℕ | ∃ ℐ : Finset n, IsEquiblock lam ℐ ∧ ℐ.card = k}.Nonempty :=
    ⟨0, ∅, isEquiblock_empty lam, Finset.card_empty⟩
  exact csSup_le hne fun _ ⟨ℐ, _, hcard⟩ ↦ hcard ▸ Finset.card_le_univ ℐ
theorem one_le_maxEquiblockDim {n : Type*} [Finite n] [Nonempty n] (lam : n → ℂ) :
    1 ≤ maxEquiblockDim lam := by
  obtain ⟨i₀⟩ := ‹Nonempty n›; simpa using card_le_maxEquiblockDim (isEquiblock_singleton lam i₀)
theorem exists_isEquiblock_card_eq_maxEquiblockDim {n : Type*} [Finite n] (lam : n → ℂ) :
    ∃ ℐ : Finset n, IsEquiblock lam ℐ ∧ ℐ.card = maxEquiblockDim lam := by
  have hne : {k : ℕ | ∃ ℐ : Finset n, IsEquiblock lam ℐ ∧ ℐ.card = k}.Nonempty :=
    ⟨0, ∅, isEquiblock_empty lam, Finset.card_empty⟩
  exact Nat.sSup_mem hne (bddAbove_equiblockCards lam)

end BlocksAndEquiblocks

section OneStepObservabilityAndNonDegeneracy

/-- One-step observability: `C : Matrix m n 𝕜` has injective `mulVec`. -/
def IsOneStepObservable {m n 𝕜 : Type*} [Fintype n] [Semiring 𝕜] (C : Matrix m n 𝕜) : Prop :=
  Function.Injective C.mulVec
lemma isOneStepObservable_def {m n 𝕜 : Type*} [Fintype n] [Semiring 𝕜] (C : Matrix m n 𝕜) :
    IsOneStepObservable C = Function.Injective C.mulVec := rfl
@[simp, grind =] lemma isOneStepObservable_iff {m n 𝕜 : Type*} [Fintype n] [Semiring 𝕜]
    (C : Matrix m n 𝕜) : IsOneStepObservable C ↔ Function.Injective C.mulVec := Iff.rfl
theorem isOneStepObservable_of_isEmpty {m n 𝕜 : Type*} [Fintype n] [Semiring 𝕜] [IsEmpty n]
    (C : Matrix m n 𝕜) : IsOneStepObservable C := fun x y _ ↦ Subsingleton.elim x y

theorem isOneStepObservable_iff_rank_eq_card {m n 𝕜 : Type*} [Fintype n] [Field 𝕜]
    (C : Matrix m n 𝕜) : IsOneStepObservable C ↔ C.rank = Fintype.card n := by
  rw [isOneStepObservable_iff, Matrix.rank]
  have hdim := C.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card] at hdim
  rw [← coe_mulVecLin, ← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]; omega

theorem IsOneStepObservable.card_le {m n 𝕜 : Type*} [Fintype m] [Fintype n] [Field 𝕜]
    {C : Matrix m n 𝕜} (hC : IsOneStepObservable C) : Fintype.card n ≤ Fintype.card m := by
  rw [← (isOneStepObservable_iff_rank_eq_card C).mp hC]; exact rank_le_card_height C

theorem isOneStepObservable_iff_posDef_conjTranspose_mul_self {m n 𝕜 : Type*} [Fintype m]
    [Fintype n] [RCLike 𝕜] (C : Matrix m n 𝕜) : IsOneStepObservable C ↔ (Cᴴ * C).PosDef := by
  rw [isOneStepObservable_iff]
  refine ⟨PosDef.conjTranspose_mul_self C, fun hCC x y hxy ↦ ?_⟩
  have h0 : (Cᴴ * C) *ᵥ (x - y) = 0 := by
    rw [← mulVec_mulVec, mulVec_sub, hxy, sub_self, mulVec_zero]
  exact sub_eq_zero.mp (hCC.mulVec_injective (h0.trans (mulVec_zero _).symm))

theorem isOneStepObservable_mul_unit_iff {m n 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [CommRing 𝕜] (C : Matrix m n 𝕜) {T : Matrix n n 𝕜} (hT : IsUnit T) :
    IsOneStepObservable (C * T) ↔ IsOneStepObservable C := by
  rw [isOneStepObservable_iff, isOneStepObservable_iff]
  have hTinj : Function.Injective T.mulVec := mulVec_injective_of_isUnit hT
  have hTsurj : Function.Surjective T.mulVec := fun y ↦ ⟨T⁻¹ *ᵥ y, by
    rw [mulVec_mulVec, mul_nonsing_inv T ((Matrix.isUnit_iff_isUnit_det T).mp hT), one_mulVec]⟩
  rw [show (C * T).mulVec = C.mulVec ∘ T.mulVec from funext fun x ↦ (mulVec_mulVec x C T).symm]
  exact ⟨fun h x y hxy ↦ by
    obtain ⟨x', rfl⟩ := hTsurj x; obtain ⟨y', rfl⟩ := hTsurj y
    exact congrArg T.mulVec (h hxy), fun h ↦ h.comp hTinj⟩

theorem isOneStepObservable_map_ofReal_iff {m n : Type*} [Fintype n] (C : Matrix m n ℝ) :
    IsOneStepObservable (C.map Complex.ofRealHom) ↔ IsOneStepObservable C := by
  rw [isOneStepObservable_iff, isOneStepObservable_iff]; constructor
  · intro h x y hxy
    have heq : (C.map Complex.ofRealHom) *ᵥ (fun i ↦ (x i : ℂ)) =
        (C.map Complex.ofRealHom) *ᵥ (fun i ↦ (y i : ℂ)) := by
      ext j; simpa [Matrix.mulVec, dotProduct, ← Complex.ofReal_mul, ← Complex.ofReal_sum] using
        congrArg Complex.ofReal (congrFun hxy j)
    ext i; exact Complex.ofReal_injective (congrFun (h heq) i)
  · intro h x y hxy
    have hre : C *ᵥ (fun i ↦ (x i).re) = C *ᵥ (fun i ↦ (y i).re) := by
      ext j; simpa [Matrix.mulVec, dotProduct, Complex.re_sum] using
        congrArg Complex.re (congrFun hxy j)
    have him : C *ᵥ (fun i ↦ (x i).im) = C *ᵥ (fun i ↦ (y i).im) := by
      ext j; simpa [Matrix.mulVec, dotProduct, Complex.im_sum] using
        congrArg Complex.im (congrFun hxy j)
    ext i; exact Complex.ext (congrFun (h hre) i) (congrFun (h him) i)

theorem isOneStepObservable_blockObs_of_subset {m n 𝕜 : Type*} [CommRing 𝕜]
    (C : Matrix m n 𝕜) {ℐ 𝒥 : Finset n} (hsub : 𝒥 ⊆ ℐ)
    (hℐ : IsOneStepObservable (blockObs C ℐ)) : IsOneStepObservable (blockObs C 𝒥) := by
  classical
  rw [isOneStepObservable_iff] at hℐ ⊢; intro x y hxy
  let extVec : (𝒥 → 𝕜) → (ℐ → 𝕜) := fun v i ↦ if hi : i.1 ∈ 𝒥 then v ⟨i.1, hi⟩ else 0
  have hsum : ∀ (v : 𝒥 → 𝕜) (r : m),
      ((blockObs C ℐ) *ᵥ extVec v) r = ((blockObs C 𝒥) *ᵥ v) r := fun v r ↦ by
    let g : n → 𝕜 := fun a ↦ if ha : a ∈ 𝒥 then C r a * v ⟨a, ha⟩ else 0
    have h1 : ((blockObs C ℐ) *ᵥ extVec v) r = ∑ a ∈ ℐ, g a := by
      rw [Matrix.mulVec, dotProduct, ← Finset.sum_coe_sort ℐ]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : i.1 ∈ 𝒥 <;> simp [blockObs_apply, extVec, g, hi]
    have h2 : ((blockObs C 𝒥) *ᵥ v) r = ∑ a ∈ 𝒥, g a := by
      rw [Matrix.mulVec, dotProduct, ← Finset.sum_coe_sort 𝒥]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [blockObs_apply, g, j.2]
    rw [h1, h2]; exact (Finset.sum_subset hsub fun a _ ha ↦ by simp [g, ha]).symm
  have hext : extVec x = extVec y := hℐ (funext fun r ↦ by rw [hsum x r, hsum y r, congrFun hxy r])
  ext j; simpa [extVec, j.2] using congrFun hext ⟨j.1, hsub j.2⟩
/-- Equiblock `ℐ` is **degenerate** for `(lam, C)` if `blockObs C ℐ` is not one-step observable. -/
def IsDegenerateEquiblock {m n 𝕜 : Type*} [Semiring 𝕜] (lam : n → ℂ) (C : Matrix m n 𝕜)
    (ℐ : Finset n) : Prop := IsEquiblock lam ℐ ∧ ¬ IsOneStepObservable (blockObs C ℐ)
lemma isDegenerateEquiblock_def {m n 𝕜 : Type*} [Semiring 𝕜] (lam : n → ℂ) (C : Matrix m n 𝕜)
    (ℐ : Finset n) : IsDegenerateEquiblock lam C ℐ =
      (IsEquiblock lam ℐ ∧ ¬ IsOneStepObservable (blockObs C ℐ)) := rfl
@[simp, grind =] lemma isDegenerateEquiblock_iff {m n 𝕜 : Type*} [Semiring 𝕜] (lam : n → ℂ)
    (C : Matrix m n 𝕜) (ℐ : Finset n) : IsDegenerateEquiblock lam C ℐ ↔
      IsEquiblock lam ℐ ∧ ¬ IsOneStepObservable (blockObs C ℐ) := Iff.rfl
/-- `(lam, C)` is **non-degenerate** if every equiblock `ℐ` is one-step observable. -/
def IsNonDegenerateSystem {m n 𝕜 : Type*} [Semiring 𝕜] (lam : n → ℂ) (C : Matrix m n 𝕜) : Prop :=
  ∀ ℐ : Finset n, IsEquiblock lam ℐ → IsOneStepObservable (blockObs C ℐ)
lemma isNonDegenerateSystem_def {m n 𝕜 : Type*} [Semiring 𝕜] (lam : n → ℂ) (C : Matrix m n 𝕜) :
    IsNonDegenerateSystem lam C =
      (∀ ℐ : Finset n, IsEquiblock lam ℐ → IsOneStepObservable (blockObs C ℐ)) := rfl
@[simp, grind =] lemma isNonDegenerateSystem_iff {m n 𝕜 : Type*} [Semiring 𝕜] (lam : n → ℂ)
    (C : Matrix m n 𝕜) : IsNonDegenerateSystem lam C ↔
      ∀ ℐ : Finset n, IsEquiblock lam ℐ → IsOneStepObservable (blockObs C ℐ) := Iff.rfl
/-- `(lam, C)` is **non-degenerate on unstable and critically stable equiblocks** if every
equiblock `ℐ` with `∀ i ∈ ℐ, 1 ≤ ‖lam i‖` is one-step observable. -/
def IsUnstableCritNonDegenerateSystem {m n 𝕜 : Type*} [Semiring 𝕜] (lam : n → ℂ)
    (C : Matrix m n 𝕜) : Prop :=
  ∀ ℐ : Finset n, IsEquiblock lam ℐ → (∀ i ∈ ℐ, 1 ≤ ‖lam i‖) →
    IsOneStepObservable (blockObs C ℐ)
lemma isUnstableCritNonDegenerateSystem_def {m n 𝕜 : Type*} [Semiring 𝕜] (lam : n → ℂ)
    (C : Matrix m n 𝕜) : IsUnstableCritNonDegenerateSystem lam C =
      (∀ ℐ : Finset n, IsEquiblock lam ℐ → (∀ i ∈ ℐ, 1 ≤ ‖lam i‖) →
        IsOneStepObservable (blockObs C ℐ)) := rfl
@[simp, grind =] lemma isUnstableCritNonDegenerateSystem_iff {m n 𝕜 : Type*} [Semiring 𝕜]
    (lam : n → ℂ) (C : Matrix m n 𝕜) : IsUnstableCritNonDegenerateSystem lam C ↔
      ∀ ℐ : Finset n, IsEquiblock lam ℐ → (∀ i ∈ ℐ, 1 ≤ ‖lam i‖) →
        IsOneStepObservable (blockObs C ℐ) := Iff.rfl
theorem IsNonDegenerateSystem.isUnstableCritNonDegenerateSystem {m n 𝕜 : Type*} [Semiring 𝕜]
    {lam : n → ℂ} {C : Matrix m n 𝕜} (h : IsNonDegenerateSystem lam C) :
    IsUnstableCritNonDegenerateSystem lam C := fun ℐ hℐ _ ↦ h ℐ hℐ
theorem isNonDegenerateSystem_iff_not_exists_isDegenerateEquiblock {m n 𝕜 : Type*} [Semiring 𝕜]
    (lam : n → ℂ) (C : Matrix m n 𝕜) :
    IsNonDegenerateSystem lam C ↔ ¬ ∃ ℐ : Finset n, IsDegenerateEquiblock lam C ℐ := by
  simp [IsNonDegenerateSystem, IsDegenerateEquiblock]
theorem isNonDegenerateSystem_map_ofReal_iff {m n : Type*} (lam : n → ℂ) (C : Matrix m n ℝ) :
    IsNonDegenerateSystem lam (C.map Complex.ofRealHom) ↔ IsNonDegenerateSystem lam C :=
  forall₂_congr fun ℐ _ ↦ isOneStepObservable_map_ofReal_iff (blockObs C ℐ)
theorem isUnstableCritNonDegenerateSystem_map_ofReal_iff {m n : Type*} (lam : n → ℂ)
    (C : Matrix m n ℝ) : IsUnstableCritNonDegenerateSystem lam (C.map Complex.ofRealHom) ↔
      IsUnstableCritNonDegenerateSystem lam C :=
  forall₃_congr fun ℐ _ _ ↦ isOneStepObservable_map_ofReal_iff (blockObs C ℐ)
end OneStepObservabilityAndNonDegeneracy

section ComplexDetectability
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- Complex discrete-time detectability of `(A, C)`: there exists `L : Matrix n m ℂ` such that
`(A - L * C) ^ k → 0` as `k → ∞`. -/
def IsComplexDetectable (A : Matrix n n ℂ) (C : Matrix m n ℂ) : Prop :=
  ∃ L : Matrix n m ℂ, Filter.Tendsto (fun k : ℕ ↦ (A - L * C) ^ k) Filter.atTop (nhds 0)
lemma isComplexDetectable_def (A : Matrix n n ℂ) (C : Matrix m n ℂ) : IsComplexDetectable A C =
    ∃ L : Matrix n m ℂ, Filter.Tendsto (fun k : ℕ ↦ (A - L * C) ^ k) Filter.atTop (nhds 0) := rfl
@[simp, grind =] lemma isComplexDetectable_iff (A : Matrix n n ℂ) (C : Matrix m n ℂ) :
    IsComplexDetectable A C ↔
      ∃ L : Matrix n m ℂ, Filter.Tendsto (fun k : ℕ ↦ (A - L * C) ^ k) Filter.atTop (nhds 0) :=
  Iff.rfl
private lemma tendsto_pow_zero_of_forall_mem_spectrum_nonempty [Nonempty n] {B : Matrix n n ℂ}
    (hspec : ∀ μ ∈ spectrum ℂ B, ‖μ‖ < 1) : Tendsto (fun k : ℕ ↦ B ^ k) atTop (𝓝 0) := by
  open scoped Matrix.Norms.Frobenius in
  have hlt : spectralRadius ℂ B < (1 : NNReal) :=
    spectrum.spectralRadius_lt_of_forall_lt B (r := 1) fun μ hμ ↦ mod_cast hspec μ hμ
  rw [spectrum.spectralRadius_eq_gelfandRadius] at hlt
  have hgr : gelfandRadius B < 1 := ENNReal.ofReal_lt_one.mp (by simpa using hlt)
  have hgr0 : 0 ≤ gelfandRadius B := gelfandRadius_nonneg B
  let γ : ℝ := (gelfandRadius B + 1) / 2
  have hγ_mem : γ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp [γ]; linarith, by dsimp [γ]; linarith⟩
  obtain ⟨C, _, hpow⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt B
    (show gelfandRadius B < (gelfandRadius B + 1) / 2 by linarith)
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) hpow ?_)
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ_mem.1.le hγ_mem.2).const_mul C
/-- Complex Schur stability of `B : Matrix n n ℂ` holds iff every `μ ∈ spectrum ℂ B` satisfies
`‖μ‖ < 1`. -/
theorem tendsto_pow_atTop_nhds_zero_iff_forall_mem_spectrum_norm_lt_one {B : Matrix n n ℂ} :
    Tendsto (fun k : ℕ ↦ B ^ k) atTop (𝓝 0) ↔ ∀ μ ∈ spectrum ℂ B, ‖μ‖ < 1 := by
  constructor
  · intro hB μ hμ; rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul] at hμ
    obtain ⟨v, hv_ne, hBv⟩ := hμ
    have hpow : ∀ k : ℕ, (B ^ k) *ᵥ v = (μ ^ k) • v := fun k ↦ by
      induction k with | zero => simp | succ k ih =>
        rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, hBv, smul_smul, pow_succ', mul_comm]
    obtain ⟨i, hi⟩ : ∃ i : n, v i ≠ 0 := Function.ne_iff.mp hv_ne
    have hv_tendsto : Tendsto (fun k : ℕ ↦ ((B ^ k) *ᵥ v) i) atTop (𝓝 0) := by
      have hlim := ((by fun_prop : Continuous fun M : Matrix n n ℂ ↦ (M *ᵥ v) i).tendsto 0).comp hB
      rwa [zero_mulVec, Pi.zero_apply] at hlim
    have hμ_tendsto : Tendsto (fun k : ℕ ↦ μ ^ k * v i) atTop (𝓝 0) :=
      hv_tendsto.congr fun k ↦ by rw [hpow k, Pi.smul_apply, smul_eq_mul]
    exact tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mp
      (by simpa [hi] using hμ_tendsto.mul_const (v i)⁻¹)
  · intro hspec; by_cases hne : Nonempty n
    · exact tendsto_pow_zero_of_forall_mem_spectrum_nonempty hspec
    · have : IsEmpty n := not_nonempty_iff.mp hne
      exact tendsto_const_nhds.congr fun k ↦ Subsingleton.elim 0 (B ^ k)
/-- Real detectability implies complex detectability of the complexified pair `(A, C)`. -/
theorem isDetectable_isComplexDetectable {A : Matrix n n ℝ} {C : Matrix m n ℝ}
    (h : IsDetectable A C) :
    IsComplexDetectable (A.map Complex.ofRealHom) (C.map Complex.ofRealHom) := by
  obtain ⟨L, hL⟩ := isDetectable_iff.mp h; refine ⟨L.map Complex.ofRealHom, ?_⟩
  have hlim := ((continuous_id.matrix_map Complex.continuous_ofReal).tendsto 0).comp
    (isSchurStable_iff.mp hL)
  have h0 : ((0 : Matrix n n ℝ).map Complex.ofReal) = 0 := by ext; simp
  change Tendsto (fun k ↦ ((A - L * C) ^ k).map Complex.ofReal) atTop
    (𝓝 ((0 : Matrix n n ℝ).map Complex.ofReal)) at hlim
  rw [h0] at hlim; refine hlim.congr fun k ↦ ?_
  have hmap : (A - L * C).map Complex.ofRealHom =
      A.map Complex.ofRealHom - L.map Complex.ofRealHom * C.map Complex.ofRealHom := by
    ext i j; simp [Matrix.mul_apply]
  have hpow : ((A - L * C) ^ k).map Complex.ofReal = ((A - L * C).map Complex.ofRealHom) ^ k := by
    change Complex.ofRealHom.mapMatrix ((A - L * C) ^ k) =
      (Complex.ofRealHom.mapMatrix (A - L * C)) ^ k
    exact map_pow Complex.ofRealHom.mapMatrix (A - L * C) k
  rw [hpow, hmap]
theorem isComplexDetectable_iff_forall_mem_spectrum (A : Matrix n n ℂ) (C : Matrix m n ℂ) :
    IsComplexDetectable A C ↔ ∃ L : Matrix n m ℂ, ∀ μ ∈ spectrum ℂ (A - L * C), ‖μ‖ < 1 := by
  rw [isComplexDetectable_iff]
  simp_rw [tendsto_pow_atTop_nhds_zero_iff_forall_mem_spectrum_norm_lt_one]
/-- **PBH consequence** of complex detectability: no nonzero eigenvector of `A` with eigenvalue
`‖μ‖ ≥ 1` lies in `ker C`. -/
theorem IsComplexDetectable.mulVec_ne_zero_of_eigenvector {A : Matrix n n ℂ} {C : Matrix m n ℂ}
    (hAC : IsComplexDetectable A C) {μ : ℂ} {v : n → ℂ} (hv : v ≠ 0)
    (hAv : A *ᵥ v = μ • v) (hμ : 1 ≤ ‖μ‖) : C *ᵥ v ≠ 0 := by
  obtain ⟨L, hL⟩ := (isComplexDetectable_iff_forall_mem_spectrum A C).mp hAC; intro hCv
  have hclosed : (A - L * C) *ᵥ v = μ • v := by
    rw [sub_mulVec, hAv, ← mulVec_mulVec, hCv, mulVec_zero, sub_zero]
  exact hμ.not_gt (hL μ (Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v, hv, hclosed⟩))
/-- PBH consequence for real detectable pairs `(A, C)` via Stein's spectral theorem. -/
theorem isDetectable_pbh_test {A : Matrix n n ℝ} {C : Matrix m n ℝ} (hAC : IsDetectable A C)
    {μ : ℂ} {v : n → ℂ} (hv : v ≠ 0) (hAv : A.map Complex.ofRealHom *ᵥ v = μ • v)
    (hμ : 1 ≤ ‖μ‖) : C.map Complex.ofRealHom *ᵥ v ≠ 0 := by
  obtain ⟨L, hL⟩ := isDetectable_iff.mp hAC
  have hspec := isSchurStable_iff_forall_mem_spectrum_norm_lt_one.mp hL; intro hCv
  have hmap : (A - L * C).map Complex.ofRealHom *ᵥ v = μ • v := by
    have hsub : (A - L * C).map Complex.ofRealHom =
        A.map Complex.ofRealHom - L.map Complex.ofRealHom * C.map Complex.ofRealHom := by
      ext i j; simp [Matrix.mul_apply]
    rw [hsub, sub_mulVec, hAv, ← mulVec_mulVec, hCv, mulVec_zero, sub_zero]
  exact hμ.not_gt (hspec μ (Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v, hv, hmap⟩))
/-- Similarity invariance of `IsComplexDetectable`. -/
theorem isComplexDetectable_conj_iff (A : Matrix n n ℂ) (C : Matrix m n ℂ)
    {T : Matrix n n ℂ} (hT : IsUnit T) :
    IsComplexDetectable (T⁻¹ * A * T) (C * T) ↔ IsComplexDetectable A C := by
  have hTdet := (Matrix.isUnit_iff_isUnit_det T).mp hT
  have hTS := mul_nonsing_inv T hTdet; have hST := nonsing_inv_mul T hTdet
  have hpow : ∀ (P Q B : Matrix n n ℂ), P * Q = 1 → Q * P = 1 → ∀ k : ℕ,
      (Q * B * P) ^ k = Q * B ^ k * P := fun P Q B hPQ hQP k ↦ by
    induction k with | zero => simp [hQP] | succ k ih =>
      rw [pow_succ, pow_succ, ih]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc P Q, hPQ, Matrix.one_mul]
  constructor
  · rintro ⟨L', hL'⟩; refine ⟨T * L', ?_⟩
    have hEq : A - T * L' * C = T * (T⁻¹ * A * T - L' * (C * T)) * T⁻¹ := by
      rw [Matrix.mul_sub, Matrix.sub_mul]
      calc A - T * L' * C = T * (T⁻¹ * A * (T * T⁻¹)) - T * (L' * (C * (T * T⁻¹))) := by
            rw [hTS, Matrix.mul_one, Matrix.mul_one, ← Matrix.mul_assoc T T⁻¹, hTS, Matrix.one_mul,
              Matrix.mul_assoc]
        _ = T * (T⁻¹ * A * T) * T⁻¹ - T * (L' * (C * T)) * T⁻¹ := by simp only [Matrix.mul_assoc]
    have hlim := ((by fun_prop : Continuous fun M : Matrix n n ℂ ↦ T * M * T⁻¹).tendsto 0).comp hL'
    rw [Matrix.mul_zero, Matrix.zero_mul] at hlim
    exact hlim.congr fun k ↦ by dsimp; rw [hEq, hpow T⁻¹ T _ hST hTS k]
  · rintro ⟨L, hL⟩; refine ⟨T⁻¹ * L, ?_⟩
    have hEq : T⁻¹ * A * T - (T⁻¹ * L) * (C * T) = T⁻¹ * (A - L * C) * T := by
      rw [Matrix.mul_sub, Matrix.sub_mul]; simp only [Matrix.mul_assoc]
    have hlim := ((by fun_prop : Continuous fun M : Matrix n n ℂ ↦ T⁻¹ * M * T).tendsto 0).comp hL
    rw [Matrix.mul_zero, Matrix.zero_mul] at hlim
    exact hlim.congr fun k ↦ by dsimp; rw [hEq, hpow T T⁻¹ _ hTS hST k]
theorem isComplexDiagonalizable_isComplexDetectable_iff {A V : Matrix n n ℂ} {lam : n → ℂ}
    (hV : IsUnit V.det) (hdiag : V⁻¹ * A * V = diagonal lam) (C : Matrix m n ℂ) :
    IsComplexDiagonalizable A ∧
      (IsComplexDetectable A C ↔ IsComplexDetectable (diagonal lam) (C * V)) :=
  ⟨⟨V, lam, hV, hdiag⟩,
    (isComplexDetectable_conj_iff A C ((Matrix.isUnit_iff_isUnit_det V).mpr hV)).symm.trans
      (by rw [hdiag])⟩
end ComplexDetectability

/-! ### 5. Modified Dirichlet Function -/

/-- Modified Dirichlet (Thomae) function $D_M(x)$: `1 / q` when `x = r / q` in lowest terms
(`q > 0`), and `0` when `x` is irrational. -/
noncomputable def modifiedDirichlet (x : ℝ) : ℝ := by
  classical
  exact if h : ∃ q : ℚ, (q : ℝ) = x then (1 : ℝ) / (h.choose.den : ℝ) else 0

theorem modifiedDirichlet_eq_zero_of_irrational {x : ℝ} (hx : Irrational x) :
    modifiedDirichlet x = 0 := by
  classical
  have hnot : ¬ ∃ q : ℚ, (q : ℝ) = x := fun ⟨q, hq⟩ ↦ hx ⟨q, hq⟩
  simp [modifiedDirichlet, hnot]
theorem modifiedDirichlet_rat (q : ℚ) : modifiedDirichlet (q : ℝ) = (1 : ℝ) / (q.den : ℝ) := by
  classical
  rw [modifiedDirichlet]; split_ifs with h
  · rw [Rat.cast_injective h.choose_spec]
  · exact absurd ⟨q, rfl⟩ h
theorem modifiedDirichlet_int_div {r : ℤ} {q : ℕ} (hq : 0 < q) (hcop : Nat.Coprime r.natAbs q) :
    modifiedDirichlet ((r : ℝ) / (q : ℝ)) = (1 : ℝ) / (q : ℝ) := by
  have hcast : ((r / q : ℚ) : ℝ) = (r : ℝ) / (q : ℝ) := by push_cast; rfl
  rw [← hcast, modifiedDirichlet_rat]
  have hden : ((r : ℚ) / (q : ℚ)).den = q := Int.ofNat.inj
    (Rat.den_div_eq_of_coprime (a := r) (b := (q : ℤ)) (Int.natCast_pos.mpr hq)
      (by simpa using hcop))
  rw [hden]
theorem modifiedDirichlet_nonneg (x : ℝ) : 0 ≤ modifiedDirichlet x := by
  by_cases hx : ∃ q : ℚ, (q : ℝ) = x
  · obtain ⟨q, rfl⟩ := hx; rw [modifiedDirichlet_rat]; positivity
  · rw [modifiedDirichlet_eq_zero_of_irrational fun ⟨q, hq⟩ ↦ hx ⟨q, hq⟩]
theorem modifiedDirichlet_le_one (x : ℝ) : modifiedDirichlet x ≤ 1 := by
  by_cases hx : ∃ q : ℚ, (q : ℝ) = x
  · obtain ⟨q, rfl⟩ := hx; rw [modifiedDirichlet_rat]
    exact div_le_one_of_le₀ (by exact_mod_cast q.den_pos) (by positivity)
  · rw [modifiedDirichlet_eq_zero_of_irrational fun ⟨q, hq⟩ ↦ hx ⟨q, hq⟩]; norm_num
@[simp] theorem modifiedDirichlet_zero : modifiedDirichlet 0 = 1 := by
  simpa using modifiedDirichlet_rat 0
theorem modifiedDirichlet_int (k : ℤ) : modifiedDirichlet (k : ℝ) = 1 := by
  simpa using modifiedDirichlet_rat k
theorem modifiedDirichlet_neg (x : ℝ) : modifiedDirichlet (-x) = modifiedDirichlet x := by
  by_cases hx : ∃ q : ℚ, (q : ℝ) = x
  · obtain ⟨q, rfl⟩ := hx
    rw [← Rat.cast_neg, modifiedDirichlet_rat, modifiedDirichlet_rat, Rat.den_neg_eq_den]
  · have hneg : ¬ ∃ q : ℚ, (q : ℝ) = -x := fun ⟨q, hq⟩ ↦ hx ⟨-q, by simp [hq]⟩
    rw [modifiedDirichlet_eq_zero_of_irrational fun ⟨q, hq⟩ ↦ hneg ⟨q, hq⟩,
      modifiedDirichlet_eq_zero_of_irrational fun ⟨q, hq⟩ ↦ hx ⟨q, hq⟩]

end Papers.arxiv_1005_2442
