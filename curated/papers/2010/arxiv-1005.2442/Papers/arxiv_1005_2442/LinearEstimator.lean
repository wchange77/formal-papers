module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yilin Mo and Bruno Sinopoli, "Towards Finding the Critical Value for Kalman Filtering with
Intermittent Observations", arXiv:1005.2442 (v1), https://arxiv.org/abs/1005.2442v1. Original paper
copyright (c) 2010 the authors, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Optimization.Control.Controllability.Basic
public import Papers.arxiv_1005_2442.Defs

import PaperLib.LinearAlgebra.KalmanObservability.Decomposition
import Mathlib.Analysis.Normed.Algebra.GelfandFormula

/-!
# Linear-Estimator Optimality and Detectability Boundedness for Intermittent Kalman Filtering

Helper module establishing the finite-horizon causal linear-estimator error covariance
(`linearEstErrorCov`), exact Kalman optimality (`intermittentRiccati_le_linearEstErrorCov`), and
uniform expected Riccati boundedness at `p = 1` for complex-detectable and complex-observable
systems (`isExpectedRiccatiBounded_one_of_isComplexDetectable`,
`isExpectedRiccatiBounded_one_of_isObservable`), supporting `Papers.arxiv_1005_2442`.

## Main declarations

All declarations live in `namespace Papers.arxiv_1005_2442`:

- `estInitCoeff`, `estProcCoeff`, `linearEstErrorCov`, `posSemidef_linearEstErrorCov`,
  `kalmanOptimalGains`, `linearEstErrorCov_kalmanOptimalGains`,
  `intermittentRiccati_le_linearEstErrorCov`, `isExpectedRiccatiBounded_one_of_isComplexDetectable`,
  `isExpectedRiccatiBounded_one_of_isObservable`.

## Source correspondence

Supports `\label{theorem:criticalfunction}` and `\label{theorem:relaxation}` in
`journal2009kalman.tex`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1005_2442

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ComplexOrder MatrixOrder Topology

section EstCoeffs
variable {n m 𝕜 : Type*} [Fintype n] [DecidableEq n] [Fintype m] [CommRing 𝕜]

/-- Coefficient of the initial state `x₀` in the horizon-`k` causal linear estimation error
`x_k - ∑ j < k, (if γ j then L j * y_j else 0)`. -/
def estInitCoeff (A : Matrix n n 𝕜) (C : Matrix m n 𝕜) (γ : ℕ → Bool) (k : ℕ)
    (L : Fin k → Matrix n m 𝕜) : Matrix n n 𝕜 :=
  A ^ k - ∑ j : Fin k, if γ j.1 then L j * C * A ^ j.1 else 0

lemma estInitCoeff_def (A : Matrix n n 𝕜) (C : Matrix m n 𝕜) (γ : ℕ → Bool) (k : ℕ)
    (L : Fin k → Matrix n m 𝕜) :
    estInitCoeff A C γ k L = A ^ k - ∑ j : Fin k, if γ j.1 then L j * C * A ^ j.1 else 0 := rfl

@[simp, grind =] lemma estInitCoeff_apply (A : Matrix n n 𝕜) (C : Matrix m n 𝕜) (γ : ℕ → Bool)
    (k : ℕ) (L : Fin k → Matrix n m 𝕜) (i j : n) :
    estInitCoeff A C γ k L i j =
      (A ^ k - ∑ t : Fin k, if γ t.1 then L t * C * A ^ t.1 else 0) i j := rfl

@[simp] lemma estInitCoeff_zero (A : Matrix n n 𝕜) (C : Matrix m n 𝕜) (γ : ℕ → Bool)
    (L : Fin 0 → Matrix n m 𝕜) : estInitCoeff A C γ 0 L = 1 := by simp [estInitCoeff_def]

/-- Coefficient of process noise `w_s` (`s < k`) in the horizon-`k` causal linear estimation error
`x_k - ∑ j < k, (if γ j then L j * y_j else 0)`. -/
def estProcCoeff (A : Matrix n n 𝕜) (C : Matrix m n 𝕜) (γ : ℕ → Bool) (k : ℕ)
    (L : Fin k → Matrix n m 𝕜) (s : Fin k) : Matrix n n 𝕜 :=
  A ^ (k - 1 - s.1) - ∑ j : Fin k, if γ j.1 ∧ s.1 < j.1 then L j * C * A ^ (j.1 - 1 - s.1) else 0

lemma estProcCoeff_def (A : Matrix n n 𝕜) (C : Matrix m n 𝕜) (γ : ℕ → Bool) (k : ℕ)
    (L : Fin k → Matrix n m 𝕜) (s : Fin k) :
    estProcCoeff A C γ k L s = A ^ (k - 1 - s.1) -
      ∑ j : Fin k, if γ j.1 ∧ s.1 < j.1 then L j * C * A ^ (j.1 - 1 - s.1) else 0 := rfl

@[simp, grind =] lemma estProcCoeff_apply (A : Matrix n n 𝕜) (C : Matrix m n 𝕜) (γ : ℕ → Bool)
    (k : ℕ) (L : Fin k → Matrix n m 𝕜) (s : Fin k) (i j : n) :
    estProcCoeff A C γ k L s i j = (A ^ (k - 1 - s.1) -
      ∑ t : Fin k, if γ t.1 ∧ s.1 < t.1 then L t * C * A ^ (t.1 - 1 - s.1) else 0) i j := rfl

/-- Exact Gram covariance matrix of the horizon-`k` causal linear estimation error
`x_k - ∑ j < k, (if γ j then L j * y_j else 0)` over independent shocks `(x₀, w₀..w_{k-1},
v₀..v_{k-1})` with covariances `(P₀, Q, R)`. -/
def linearEstErrorCov [StarRing 𝕜] (A : Matrix n n 𝕜) (C : Matrix m n 𝕜) (Q P₀ : Matrix n n 𝕜)
    (R : Matrix m m 𝕜) (γ : ℕ → Bool) (k : ℕ) (L : Fin k → Matrix n m 𝕜) : Matrix n n 𝕜 :=
  let Φ₀ := estInitCoeff A C γ k L
  Φ₀ * P₀ * Φ₀ᴴ + ∑ s : Fin k, estProcCoeff A C γ k L s * Q * (estProcCoeff A C γ k L s)ᴴ +
    ∑ j : Fin k, if γ j.1 then L j * R * (L j)ᴴ else 0

lemma linearEstErrorCov_def [StarRing 𝕜] (A : Matrix n n 𝕜) (C : Matrix m n 𝕜)
    (Q P₀ : Matrix n n 𝕜) (R : Matrix m m 𝕜) (γ : ℕ → Bool) (k : ℕ)
    (L : Fin k → Matrix n m 𝕜) :
    linearEstErrorCov A C Q P₀ R γ k L =
      estInitCoeff A C γ k L * P₀ * (estInitCoeff A C γ k L)ᴴ +
        ∑ s : Fin k, estProcCoeff A C γ k L s * Q * (estProcCoeff A C γ k L s)ᴴ +
        ∑ j : Fin k, if γ j.1 then L j * R * (L j)ᴴ else 0 := rfl

@[simp, grind =] lemma linearEstErrorCov_apply [StarRing 𝕜] (A : Matrix n n 𝕜) (C : Matrix m n 𝕜)
    (Q P₀ : Matrix n n 𝕜) (R : Matrix m m 𝕜) (γ : ℕ → Bool) (k : ℕ)
    (L : Fin k → Matrix n m 𝕜) (i j : n) :
    linearEstErrorCov A C Q P₀ R γ k L i j =
      (estInitCoeff A C γ k L * P₀ * (estInitCoeff A C γ k L)ᴴ +
        ∑ s : Fin k, estProcCoeff A C γ k L s * Q * (estProcCoeff A C γ k L s)ᴴ +
        ∑ t : Fin k, if γ t.1 then L t * R * (L t)ᴴ else 0) i j := rfl

@[simp] lemma linearEstErrorCov_zero [StarRing 𝕜] (A : Matrix n n 𝕜) (C : Matrix m n 𝕜)
    (Q P₀ : Matrix n n 𝕜) (R : Matrix m m 𝕜) (γ : ℕ → Bool) (L : Fin 0 → Matrix n m 𝕜) :
    linearEstErrorCov A C Q P₀ R γ 0 L = P₀ := by simp [linearEstErrorCov_def]

end EstCoeffs

/-- Positive semidefiniteness of `linearEstErrorCov` whenever `P₀, Q, R` are positive
semidefinite. -/
theorem posSemidef_linearEstErrorCov {n m 𝕜 : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    [RCLike 𝕜] (A : Matrix n n 𝕜) (C : Matrix m n 𝕜) {Q P₀ : Matrix n n 𝕜} {R : Matrix m m 𝕜}
    (hP₀ : P₀.PosSemidef) (hQ : Q.PosSemidef) (hR : R.PosSemidef) (γ : ℕ → Bool) (k : ℕ)
    (L : Fin k → Matrix n m 𝕜) : (linearEstErrorCov A C Q P₀ R γ k L).PosSemidef := by
  rw [linearEstErrorCov_def]
  refine ((hP₀.mul_mul_conjTranspose_same _).add (posSemidef_sum Finset.univ fun s _ ↦
    hQ.mul_mul_conjTranspose_same _)).add (posSemidef_sum Finset.univ fun j _ ↦ ?_)
  split_ifs
  · exact hR.mul_mul_conjTranspose_same _
  · exact PosSemidef.zero

private structure LinearShockForm (d n m 𝕜 : Type*) (k : ℕ) where
  c₀ : Matrix d n 𝕜
  cw : Fin k → Matrix d n 𝕜
  cv : Fin k → Matrix d m 𝕜

namespace LinearShockForm

@[ext] private lemma ext_form {d n m 𝕜 : Type*} {k : ℕ} {X Y : LinearShockForm d n m 𝕜 k}
    (h₀ : X.c₀ = Y.c₀) (hw : X.cw = Y.cw) (hv : X.cv = Y.cv) : X = Y := by
  cases X; cases Y; simp_all

section Ops
variable {d d' n m 𝕜 : Type*} {k : ℕ}

private def zero [Zero 𝕜] (k : ℕ) : LinearShockForm d n m 𝕜 k := ⟨0, fun _ ↦ 0, fun _ ↦ 0⟩
private def add [Add 𝕜] (X Y : LinearShockForm d n m 𝕜 k) : LinearShockForm d n m 𝕜 k :=
  ⟨X.c₀ + Y.c₀, fun s ↦ X.cw s + Y.cw s, fun j ↦ X.cv j + Y.cv j⟩
private def sub [Sub 𝕜] (X Y : LinearShockForm d n m 𝕜 k) : LinearShockForm d n m 𝕜 k :=
  ⟨X.c₀ - Y.c₀, fun s ↦ X.cw s - Y.cw s, fun j ↦ X.cv j - Y.cv j⟩
private def mulLeft [Fintype d] [NonUnitalNonAssocSemiring 𝕜]
    (M : Matrix d' d 𝕜) (X : LinearShockForm d n m 𝕜 k) : LinearShockForm d' n m 𝕜 k :=
  ⟨M * X.c₀, fun s ↦ M * X.cw s, fun j ↦ M * X.cv j⟩
private def sum {ι : Type*} [AddCommMonoid 𝕜] (s : Finset ι)
    (f : ι → LinearShockForm d n m 𝕜 k) : LinearShockForm d n m 𝕜 k :=
  ⟨∑ i ∈ s, (f i).c₀, fun t ↦ ∑ i ∈ s, (f i).cw t, fun j ↦ ∑ i ∈ s, (f i).cv j⟩
private def lift [Zero 𝕜] (X : LinearShockForm d n m 𝕜 k) :
    LinearShockForm d n m 𝕜 (k + 1) :=
  ⟨X.c₀, fun s ↦ if h : s.1 < k then X.cw ⟨s.1, h⟩ else 0,
    fun j ↦ if h : j.1 < k then X.cv ⟨j.1, h⟩ else 0⟩

private lemma lift_sub [AddCommGroup 𝕜] (X Y : LinearShockForm d n m 𝕜 k) :
    (X.sub Y).lift = X.lift.sub Y.lift := by
  refine ext_form rfl ?_ ?_ <;> (ext s i j; by_cases hs : s.1 < k <;> simp [lift, sub, hs])
private lemma lift_mulLeft [Fintype d] [NonUnitalNonAssocRing 𝕜] (M : Matrix d' d 𝕜)
    (X : LinearShockForm d n m 𝕜 k) : (X.mulLeft M).lift = X.lift.mulLeft M := by
  refine ext_form rfl ?_ ?_ <;> (ext s i j; by_cases hs : s.1 < k <;> simp [lift, mulLeft, hs])
private lemma lift_sum {ι : Type*} [AddCommMonoid 𝕜] (s : Finset ι)
    (f : ι → LinearShockForm d n m 𝕜 k) : (sum s f).lift = sum s (fun i ↦ (f i).lift) := by
  refine ext_form rfl ?_ ?_ <;> (ext t i j; by_cases ht : t.1 < k <;> simp [lift, sum, ht])
private lemma mulLeft_add [Fintype d] [CommRing 𝕜] (M : Matrix d' d 𝕜)
    (X Y : LinearShockForm d n m 𝕜 k) : (X.add Y).mulLeft M = (X.mulLeft M).add (Y.mulLeft M) := by
  refine ext_form (Matrix.mul_add _ _ _) ?_ ?_ <;> (ext s i j; simp [mulLeft, add, Matrix.mul_add])
private lemma mulLeft_sub [Fintype d] [CommRing 𝕜] (M : Matrix d' d 𝕜)
    (X Y : LinearShockForm d n m 𝕜 k) : (X.sub Y).mulLeft M = (X.mulLeft M).sub (Y.mulLeft M) := by
  refine ext_form (Matrix.mul_sub _ _ _) ?_ ?_ <;> (ext s i j; simp [mulLeft, sub, Matrix.mul_sub])
private lemma mulLeft_mulLeft {d'' : Type*} [Fintype d] [Fintype d'] [CommRing 𝕜]
    (M : Matrix d'' d' 𝕜) (N : Matrix d' d 𝕜) (X : LinearShockForm d n m 𝕜 k) :
    (X.mulLeft N).mulLeft M = X.mulLeft (M * N) := by
  refine ext_form (Matrix.mul_assoc _ _ _).symm ?_ ?_ <;>
    (ext s i j; simp [mulLeft, Matrix.mul_assoc])
private lemma mulLeft_sum {ι : Type*} [Fintype d] [CommRing 𝕜] (M : Matrix d' d 𝕜)
    (s : Finset ι) (f : ι → LinearShockForm d n m 𝕜 k) :
    (sum s f).mulLeft M = sum s (fun i ↦ (f i).mulLeft M) := by
  refine ext_form (Matrix.mul_sum _ _ _) ?_ ?_ <;> (ext t i j; simp [mulLeft, sum, Matrix.mul_sum])
private lemma sum_univ_castSucc_form [AddCommMonoid 𝕜]
    (f : Fin (k + 1) → LinearShockForm d n m 𝕜 (k + 1)) :
    sum Finset.univ f = (sum Finset.univ (f ∘ Fin.castSucc)).add (f (Fin.last k)) := by
  refine ext_form (Fin.sum_univ_castSucc _) ?_ ?_ <;> (funext s; exact Fin.sum_univ_castSucc _)
end Ops

section Cross
variable {d d₁ d₂ d₁' d₂' n m 𝕜 : Type*} [Fintype n] [Fintype m] [CommRing 𝕜] [StarRing 𝕜]
  (Q P₀ : Matrix n n 𝕜) (R : Matrix m m 𝕜) {k : ℕ}

private def shockCross (X : LinearShockForm d₁ n m 𝕜 k) (Y : LinearShockForm d₂ n m 𝕜 k) :
    Matrix d₁ d₂ 𝕜 :=
  X.c₀ * P₀ * Y.c₀ᴴ + ∑ s : Fin k, X.cw s * Q * (Y.cw s)ᴴ + ∑ j : Fin k, X.cv j * R * (Y.cv j)ᴴ
private lemma shockCross_zero_right (X : LinearShockForm d₁ n m 𝕜 k) :
    shockCross Q P₀ R X (zero (d := d₂) k) = 0 := by simp [shockCross, zero]
private lemma shockCross_add_left (X₁ X₂ : LinearShockForm d₁ n m 𝕜 k)
    (Y : LinearShockForm d₂ n m 𝕜 k) :
    shockCross Q P₀ R (X₁.add X₂) Y = shockCross Q P₀ R X₁ Y + shockCross Q P₀ R X₂ Y := by
  simp only [shockCross, add, Matrix.add_mul, Finset.sum_add_distrib]; abel
private lemma shockCross_add_right (X : LinearShockForm d₁ n m 𝕜 k)
    (Y₁ Y₂ : LinearShockForm d₂ n m 𝕜 k) :
    shockCross Q P₀ R X (Y₁.add Y₂) = shockCross Q P₀ R X Y₁ + shockCross Q P₀ R X Y₂ := by
  simp only [shockCross, add, conjTranspose_add, Matrix.mul_add, Finset.sum_add_distrib]; abel
private lemma shockCross_sub_left (X₁ X₂ : LinearShockForm d₁ n m 𝕜 k)
    (Y : LinearShockForm d₂ n m 𝕜 k) :
    shockCross Q P₀ R (X₁.sub X₂) Y = shockCross Q P₀ R X₁ Y - shockCross Q P₀ R X₂ Y := by
  simp only [shockCross, sub, Matrix.sub_mul, Finset.sum_sub_distrib]; abel
private lemma shockCross_sub_right (X : LinearShockForm d₁ n m 𝕜 k)
    (Y₁ Y₂ : LinearShockForm d₂ n m 𝕜 k) :
    shockCross Q P₀ R X (Y₁.sub Y₂) = shockCross Q P₀ R X Y₁ - shockCross Q P₀ R X Y₂ := by
  simp only [shockCross, sub, conjTranspose_sub, Matrix.mul_sub, Finset.sum_sub_distrib]; abel
private lemma shockCross_sum_right {ι : Type*} (X : LinearShockForm d₁ n m 𝕜 k) (s : Finset ι)
    (g : ι → LinearShockForm d₂ n m 𝕜 k) :
    shockCross Q P₀ R X (sum s g) = ∑ i ∈ s, shockCross Q P₀ R X (g i) := by
  simp only [shockCross, sum, conjTranspose_sum, Matrix.mul_sum, Finset.sum_add_distrib]
  congr 1; · congr 1; exact Finset.sum_comm
  · exact Finset.sum_comm
private lemma shockCross_mulLeft_left [Fintype d₁] (M : Matrix d₁' d₁ 𝕜)
    (X : LinearShockForm d₁ n m 𝕜 k) (Y : LinearShockForm d₂ n m 𝕜 k) :
    shockCross Q P₀ R (X.mulLeft M) Y = M * shockCross Q P₀ R X Y := by
  simp only [shockCross, mulLeft, Matrix.mul_add, Matrix.mul_sum, Matrix.mul_assoc]
private lemma shockCross_mulLeft_right [Fintype d₂] (X : LinearShockForm d₁ n m 𝕜 k)
    (M : Matrix d₂' d₂ 𝕜) (Y : LinearShockForm d₂ n m 𝕜 k) :
    shockCross Q P₀ R X (Y.mulLeft M) = shockCross Q P₀ R X Y * Mᴴ := by
  simp only [shockCross, mulLeft, conjTranspose_mul, Matrix.add_mul, Matrix.sum_mul,
    Matrix.mul_assoc]
private lemma shockCross_conjTranspose {Q P₀ : Matrix n n 𝕜} {R : Matrix m m 𝕜}
    (hP₀ : P₀.IsHermitian) (hQ : Q.IsHermitian) (hR : R.IsHermitian)
    (X : LinearShockForm d₁ n m 𝕜 k) (Y : LinearShockForm d₂ n m 𝕜 k) :
    (shockCross Q P₀ R X Y)ᴴ = shockCross Q P₀ R Y X := by
  simp only [shockCross, conjTranspose_add, conjTranspose_sum, conjTranspose_mul,
    conjTranspose_conjTranspose, hP₀.eq, hQ.eq, hR.eq, Matrix.mul_assoc]
private lemma shockCross_add_eq_of_zero {Q P₀ : Matrix n n 𝕜} {R : Matrix m m 𝕜}
    (hP₀ : P₀.IsHermitian) (hQ : Q.IsHermitian) (hR : R.IsHermitian)
    {X Y : LinearShockForm d n m 𝕜 k} (hXY : shockCross Q P₀ R X Y = 0) :
    shockCross Q P₀ R (X.add Y) (X.add Y) = shockCross Q P₀ R X X + shockCross Q P₀ R Y Y := by
  have hYX : shockCross Q P₀ R Y X = 0 := by
    rw [← shockCross_conjTranspose hP₀ hQ hR X Y, hXY, conjTranspose_zero]
  rw [shockCross_add_left, shockCross_add_right, shockCross_add_right, hXY, hYX, add_zero,
    zero_add]
private lemma shockCross_lift_lift (X : LinearShockForm d₁ n m 𝕜 k)
    (Y : LinearShockForm d₂ n m 𝕜 k) : shockCross Q P₀ R X.lift Y.lift = shockCross Q P₀ R X Y := by
  simp only [shockCross, lift, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.is_lt, ↓reduceDIte,
    Fin.val_last, lt_self_iff_false, Matrix.zero_mul, conjTranspose_zero, Matrix.mul_zero, add_zero]
end Cross

private lemma posSemidef_shockCross_self {d n m 𝕜 : Type*} [Finite d] [Fintype n] [Fintype m]
    [RCLike 𝕜] {Q P₀ : Matrix n n 𝕜} {R : Matrix m m 𝕜} (hP₀ : P₀.PosSemidef)
    (hQ : Q.PosSemidef) (hR : R.PosSemidef) {k : ℕ} (X : LinearShockForm d n m 𝕜 k) :
    (shockCross Q P₀ R X X).PosSemidef := by
  rw [shockCross]; exact ((hP₀.mul_mul_conjTranspose_same _).add (posSemidef_sum Finset.univ
    fun s _ ↦ hQ.mul_mul_conjTranspose_same _)).add (posSemidef_sum Finset.univ fun j _ ↦
      hR.mul_mul_conjTranspose_same _)

private def stateShock {n m 𝕜 : Type*} [Fintype n] [DecidableEq n] [CommRing 𝕜]
    (A : Matrix n n 𝕜) (k t : ℕ) : LinearShockForm n n m 𝕜 k :=
  ⟨A ^ t, fun s ↦ if s.1 < t then A ^ (t - 1 - s.1) else 0, fun _ ↦ 0⟩
private def measShock {n m 𝕜 : Type*} [Fintype n] [DecidableEq n] [DecidableEq m] [CommRing 𝕜]
    (A : Matrix n n 𝕜) (C : Matrix m n 𝕜) (k : ℕ) (j : Fin k) : LinearShockForm m n m 𝕜 k :=
  ⟨C * A ^ j.1, fun s ↦ if s.1 < j.1 then C * A ^ (j.1 - 1 - s.1) else 0,
    fun i ↦ if i = j then 1 else 0⟩
private def pureW {n m 𝕜 : Type*} [DecidableEq n] [Zero 𝕜] [One 𝕜] (k : ℕ) :
    LinearShockForm n n m 𝕜 (k + 1) := ⟨0, fun s ↦ if s = Fin.last k then 1 else 0, fun _ ↦ 0⟩
private def pureV {n m 𝕜 : Type*} [DecidableEq m] [Zero 𝕜] [One 𝕜] (k : ℕ) :
    LinearShockForm m n m 𝕜 (k + 1) := ⟨0, fun _ ↦ 0, fun j ↦ if j = Fin.last k then 1 else 0⟩
private def errShock {n m 𝕜 : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    [CommRing 𝕜] (A : Matrix n n 𝕜) (C : Matrix m n 𝕜) (γ : ℕ → Bool) (k : ℕ)
    (L : Fin k → Matrix n m 𝕜) : LinearShockForm n n m 𝕜 k :=
  (stateShock A k k).sub
    (sum Finset.univ fun j ↦ if γ j.1 then (measShock A C k j).mulLeft (L j) else zero k)

section PureAndState
variable {n m 𝕜 : Type*} [Fintype n] [CommRing 𝕜]

private lemma shockCross_lift_pureW {d : Type*} [Fintype m] [DecidableEq n] [StarRing 𝕜]
    (Q P₀ : Matrix n n 𝕜) (R : Matrix m m 𝕜) {k : ℕ} (X : LinearShockForm d n m 𝕜 k) :
    shockCross Q P₀ R X.lift (pureW k) = 0 := by
  simp [shockCross, lift, pureW, Fin.sum_univ_castSucc, Fin.castSucc_ne_last]
private lemma shockCross_pureW_lift {d : Type*} [Fintype m] [DecidableEq n] [StarRing 𝕜]
    (Q P₀ : Matrix n n 𝕜) (R : Matrix m m 𝕜) {k : ℕ} (Y : LinearShockForm d n m 𝕜 k) :
    shockCross Q P₀ R (pureW k) Y.lift = 0 := by
  simp [shockCross, lift, pureW, Fin.sum_univ_castSucc, Fin.castSucc_ne_last]
private lemma shockCross_lift_pureV {d : Type*} [Fintype m] [DecidableEq m] [StarRing 𝕜]
    (Q P₀ : Matrix n n 𝕜) (R : Matrix m m 𝕜) {k : ℕ} (X : LinearShockForm d n m 𝕜 k) :
    shockCross Q P₀ R X.lift (pureV k) = 0 := by
  simp [shockCross, lift, pureV, Fin.sum_univ_castSucc, Fin.castSucc_ne_last]
private lemma shockCross_pureV_lift {d : Type*} [Fintype m] [DecidableEq m] [StarRing 𝕜]
    (Q P₀ : Matrix n n 𝕜) (R : Matrix m m 𝕜) {k : ℕ} (Y : LinearShockForm d n m 𝕜 k) :
    shockCross Q P₀ R (pureV k) Y.lift = 0 := by
  simp [shockCross, lift, pureV, Fin.sum_univ_castSucc, Fin.castSucc_ne_last]
private lemma shockCross_pureW_pureV [Fintype m] [DecidableEq n] [DecidableEq m] [StarRing 𝕜]
    (Q P₀ : Matrix n n 𝕜) (R : Matrix m m 𝕜) (k : ℕ) :
    shockCross Q P₀ R (pureW (n := n) (m := m) k) (pureV k) = 0 := by
  simp [shockCross, pureW, pureV]
private lemma shockCross_pureV_pureW [Fintype m] [DecidableEq n] [DecidableEq m] [StarRing 𝕜]
    (Q P₀ : Matrix n n 𝕜) (R : Matrix m m 𝕜) (k : ℕ) :
    shockCross Q P₀ R (pureV (n := n) (m := m) k) (pureW k) = 0 := by
  simp [shockCross, pureW, pureV]
private lemma shockCross_pureW_self [Fintype m] [DecidableEq n] [StarRing 𝕜]
    (Q P₀ : Matrix n n 𝕜) (R : Matrix m m 𝕜) (k : ℕ) :
    shockCross Q P₀ R (pureW (n := n) (m := m) k) (pureW k) = Q := by simp [shockCross, pureW]
private lemma shockCross_pureV_self [Fintype m] [DecidableEq m] [StarRing 𝕜]
    (Q P₀ : Matrix n n 𝕜) (R : Matrix m m 𝕜) (k : ℕ) :
    shockCross Q P₀ R (pureV (n := n) (m := m) k) (pureV k) = R := by simp [shockCross, pureV]

private lemma stateShock_succ [DecidableEq n] (A : Matrix n n 𝕜) (k : ℕ) :
    stateShock (m := m) A (k + 1) (k + 1) = ((stateShock A k k).lift.mulLeft A).add (pureW k) := by
  refine ext_form (by simp [stateShock, lift, mulLeft, pureW, add, pow_succ']) ?_
    (by simp [stateShock, lift, mulLeft, pureW, add])
  ext s i j; cases s using Fin.lastCases with
  | last => simp [stateShock, lift, mulLeft, pureW, add]
  | cast s' =>
    have hlt : s'.1 < k := s'.2
    simp only [stateShock, lift, mulLeft, pureW, add, Fin.val_castSucc, hlt, ↓reduceIte,
      Nat.lt_succ_of_lt hlt, ↓reduceDIte, Fin.castSucc_ne_last, add_zero, Matrix.add_apply,
      Matrix.zero_apply]
    rw [show k + 1 - 1 - s'.1 = (k - 1 - s'.1) + 1 by omega, pow_succ']

private lemma measShock_castSucc [DecidableEq n] [DecidableEq m] (A : Matrix n n 𝕜)
    (C : Matrix m n 𝕜) (k : ℕ) (j : Fin k) :
    measShock A C (k + 1) (Fin.castSucc j) = (measShock A C k j).lift := by
  refine ext_form rfl ?_ ?_
  · ext s i a; cases s using Fin.lastCases with
    | last => simp [measShock, lift, (show ¬ k < j.1 by omega)]
    | cast s' => simp [measShock, lift, s'.2]
  · ext t i a; cases t using Fin.lastCases with
    | last => simp [measShock, lift, (Fin.castSucc_ne_last j).symm]
    | cast t' => simp [measShock, lift, t'.2]

private lemma measShock_last [DecidableEq n] [DecidableEq m] (A : Matrix n n 𝕜) (C : Matrix m n 𝕜)
    (k : ℕ) :
    measShock A C (k + 1) (Fin.last k) = ((stateShock A k k).lift.mulLeft C).add (pureV k) := by
  refine ext_form (by simp [measShock, stateShock, lift, mulLeft, pureV, add]) ?_ ?_
  · ext s i a; cases s using Fin.lastCases with
    | last => simp [measShock, stateShock, lift, mulLeft, pureV, add]
    | cast s' => simp [measShock, stateShock, lift, mulLeft, pureV, add, s'.2]
  · ext t i a; cases t using Fin.lastCases with
    | last => simp [measShock, stateShock, lift, mulLeft, pureV, add]
    | cast t' => simp [measShock, stateShock, lift, mulLeft, pureV, add, Fin.castSucc_ne_last]

private lemma shockCross_errShock_self [Fintype m] [DecidableEq n] [DecidableEq m] [StarRing 𝕜]
    (Q P₀ : Matrix n n 𝕜) (R : Matrix m m 𝕜) (A : Matrix n n 𝕜) (C : Matrix m n 𝕜)
    (γ : ℕ → Bool) (k : ℕ) (L : Fin k → Matrix n m 𝕜) :
    shockCross Q P₀ R (errShock A C γ k L) (errShock A C γ k L) =
      linearEstErrorCov A C Q P₀ R γ k L := by
  have hc₀ : (errShock A C γ k L).c₀ = estInitCoeff A C γ k L := by
    rw [errShock, estInitCoeff_def]; simp only [sub, sum, mulLeft, zero, stateShock, measShock]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp [Matrix.mul_assoc]
  have hcw : ∀ s : Fin k, (errShock A C γ k L).cw s = estProcCoeff A C γ k L s := fun s ↦ by
    rw [errShock, estProcCoeff_def]
    simp only [sub, sum, mulLeft, zero, stateShock, measShock, s.2, ↓reduceIte]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by
      by_cases hγ : γ j.1 <;> by_cases hsj : s.1 < j.1
      · simp [hγ, show s < j from hsj, Matrix.mul_assoc]
      · simp [hγ, show ¬ s < j from hsj]
      · simp [hγ, hsj]
      · simp [hγ, hsj]
  have hcv : ∀ i : Fin k, (errShock A C γ k L).cv i = -(if γ i.1 then L i else 0) := fun i ↦ by
    have hsum_cv : (sum Finset.univ fun j : Fin k ↦
        if γ j.1 then (measShock A C k j).mulLeft (L j) else zero k).cv i =
        ∑ j : Fin k, if j = i then (if γ i.1 then L i else 0) else 0 := by
      change (∑ j : Fin k, (if γ j.1 then (measShock A C k j).mulLeft (L j) else zero k).cv i) = _
      refine Finset.sum_congr rfl fun j _ ↦ ?_; by_cases hij : j = i
      · subst hij; by_cases hγ : γ j.1 <;> simp [hγ, measShock, mulLeft, zero]
      · by_cases hγ : γ j.1 <;> simp [hγ, measShock, mulLeft, zero, hij, Ne.symm hij]
    rw [errShock]; change (stateShock A k k).cv i - _ = _
    rw [hsum_cv, Finset.sum_ite_eq']; simp [stateShock]
  rw [shockCross, linearEstErrorCov_def, hc₀]; congr 1
  · congr 1; exact Finset.sum_congr rfl fun s _ ↦ by rw [hcw]
  · exact Finset.sum_congr rfl fun j _ ↦ by rw [hcv]; by_cases hγ : γ j.1 <;> simp [hγ]

private lemma errShock_cast_sum [Fintype m] [DecidableEq n] [DecidableEq m] (A : Matrix n n 𝕜)
    (C : Matrix m n 𝕜) (γ : ℕ → Bool) (k : ℕ) (M : Matrix n n 𝕜) (L : Fin k → Matrix n m 𝕜) :
    (sum Finset.univ fun j : Fin k ↦ if γ (Fin.castSucc j).1 then
        (measShock A C (k + 1) (Fin.castSucc j)).mulLeft (M * L j) else zero (k + 1)) =
      ((sum Finset.univ fun j : Fin k ↦
        if γ j.1 then (measShock A C k j).mulLeft (L j) else zero k).lift).mulLeft M := by
  rw [lift_sum, mulLeft_sum]; refine congrArg (sum Finset.univ) (funext fun j ↦ ?_)
  by_cases hgj : γ j.1
  · simp only [Fin.val_castSucc, hgj, ↓reduceIte, measShock_castSucc, lift_mulLeft, mulLeft_mulLeft]
  · simp only [Fin.val_castSucc, hgj, Bool.false_eq_true, ↓reduceIte]
    refine ext_form (by simp [lift, zero, mulLeft]) ?_ ?_ <;>
      (ext s i a; simp [lift, zero, mulLeft])

private lemma errShock_succ_false [Fintype m] [DecidableEq n] [DecidableEq m] (A : Matrix n n 𝕜)
    (C : Matrix m n 𝕜) {γ : ℕ → Bool} {k : ℕ} (hγ : γ k = false) (L : Fin k → Matrix n m 𝕜) :
    errShock A C γ (k + 1) (Fin.snoc (α := fun _ ↦ Matrix n m 𝕜) (fun j ↦ A * L j) 0) =
      ((errShock A C γ k L).lift.mulLeft A).add (pureW k) := by
  have hsum : (sum Finset.univ fun j : Fin (k + 1) ↦
      if γ j.1 then (measShock A C (k + 1) j).mulLeft
        (Fin.snoc (α := fun _ ↦ Matrix n m 𝕜) (fun j' ↦ A * L j') 0 j) else zero (k + 1)) =
      ((sum Finset.univ fun j : Fin k ↦
        if γ j.1 then (measShock A C k j).mulLeft (L j) else zero k).lift).mulLeft A := by
    rw [sum_univ_castSucc_form]; simp only [Function.comp_def, Fin.snoc_castSucc, Fin.val_last, hγ,
      Bool.false_eq_true, ↓reduceIte, errShock_cast_sum]
    refine ext_form (add_zero _) ?_ ?_ <;> (funext s; simp [add, zero])
  rw [errShock, stateShock_succ, hsum, errShock, lift_sub, mulLeft_sub]
  refine ext_form (by simp [add, sub, pureW]) (funext fun s ↦ ?_) (funext fun t ↦ ?_)
  · simp [add, sub, pureW]; abel
  · simp [add, sub, pureW]

private lemma errShock_succ_true [Fintype m] [DecidableEq n] [DecidableEq m] (A : Matrix n n 𝕜)
    (C : Matrix m n 𝕜) {γ : ℕ → Bool} {k : ℕ} (hγ : γ k = true) (K : Matrix n m 𝕜)
    (L : Fin k → Matrix n m 𝕜) :
    errShock A C γ (k + 1)
        (Fin.snoc (α := fun _ ↦ Matrix n m 𝕜) (fun j ↦ A * (1 - K * C) * L j) (A * K)) =
      (((errShock A C γ k L).lift.mulLeft (A * (1 - K * C))).sub
        ((pureV k).mulLeft (A * K))).add (pureW k) := by
  let M : Matrix n n 𝕜 := A * (1 - K * C)
  let xhat : LinearShockForm n n m 𝕜 k :=
    sum Finset.univ fun j ↦ if γ j.1 then (measShock A C k j).mulLeft (L j) else zero k
  have hsum : (sum Finset.univ fun j : Fin (k + 1) ↦
      if γ j.1 then (measShock A C (k + 1) j).mulLeft
        (Fin.snoc (α := fun _ ↦ Matrix n m 𝕜) (fun j' ↦ M * L j') (A * K) j) else zero (k + 1)) =
      (xhat.lift.mulLeft M).add
        ((((stateShock A k k).lift.mulLeft (A * K * C)).add ((pureV k).mulLeft (A * K)))) := by
    rw [sum_univ_castSucc_form]; simp only [Function.comp_def, Fin.snoc_castSucc, Fin.val_last, hγ,
      ↓reduceIte, Fin.snoc_last, measShock_last, mulLeft_add, mulLeft_mulLeft, errShock_cast_sum]
    rfl
  rw [errShock, stateShock_succ, hsum, errShock]
  refine ext_form ?_ (funext fun s ↦ ?_) (funext fun t ↦ ?_)
  · simp [sub, add, mulLeft, lift, pureW, pureV, M, xhat, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_assoc]; abel
  · by_cases hs : s.1 < k
    · simp [sub, add, mulLeft, lift, pureW, pureV, M, xhat, hs, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_assoc]; abel
    · simp [sub, add, mulLeft, lift, pureW, pureV, M, xhat, hs]
  · by_cases ht : t.1 < k
    · simp [sub, add, mulLeft, lift, pureW, pureV, M, xhat, ht, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_assoc]; abel
    · simp [sub, add, mulLeft, lift, pureW, pureV, M, xhat, ht]

end PureAndState

end LinearShockForm

/-- Recursive sequence of optimal causal Kalman linear-estimator gains `L*_{k, j}` at horizon
`k` for `(A, C, Q, P₀, R)` along arrival trajectory `γ`. -/
noncomputable def kalmanOptimalGains {n m 𝕜 : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    [DecidableEq m] [CommRing 𝕜] [StarRing 𝕜] (A : Matrix n n 𝕜) (C : Matrix m n 𝕜)
    (Q P₀ : Matrix n n 𝕜) (R : Matrix m m 𝕜) (γ : ℕ → Bool) : (k : ℕ) → Fin k → Matrix n m 𝕜
  | 0 => Fin.elim0
  | k + 1 =>
    let Pk := intermittentRiccati A C Q P₀ R γ k
    let Kk := Pk * Cᴴ * (C * Pk * Cᴴ + R)⁻¹
    let M : Matrix n n 𝕜 := if γ k then A * (1 - Kk * C) else A
    Fin.snoc (fun j : Fin k ↦ M * kalmanOptimalGains A C Q P₀ R γ k j) (if γ k then A * Kk else 0)

lemma kalmanOptimalGains_zero {n m 𝕜 : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    [DecidableEq m] [CommRing 𝕜] [StarRing 𝕜] (A : Matrix n n 𝕜) (C : Matrix m n 𝕜)
    (Q P₀ : Matrix n n 𝕜) (R : Matrix m m 𝕜) (γ : ℕ → Bool) :
    kalmanOptimalGains A C Q P₀ R γ 0 = Fin.elim0 := rfl

lemma kalmanOptimalGains_succ {n m 𝕜 : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    [DecidableEq m] [CommRing 𝕜] [StarRing 𝕜] (A : Matrix n n 𝕜) (C : Matrix m n 𝕜)
    (Q P₀ : Matrix n n 𝕜) (R : Matrix m m 𝕜) (γ : ℕ → Bool) (k : ℕ) :
    kalmanOptimalGains A C Q P₀ R γ (k + 1) =
      let Pk := intermittentRiccati A C Q P₀ R γ k
      let Kk := Pk * Cᴴ * (C * Pk * Cᴴ + R)⁻¹
      let M : Matrix n n 𝕜 := if γ k then A * (1 - Kk * C) else A
      Fin.snoc (fun j : Fin k ↦ M * kalmanOptimalGains A C Q P₀ R γ k j)
        (if γ k then A * Kk else 0) := rfl

private lemma kalmanOptimalGains_cov_and_orthog {n m 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [RCLike 𝕜] (A : Matrix n n 𝕜) (C : Matrix m n 𝕜)
    {Q P₀ : Matrix n n 𝕜} {R : Matrix m m 𝕜} (hP₀ : P₀.PosSemidef) (hQ : Q.PosSemidef)
    (hR : R.PosDef) (γ : ℕ → Bool) (k : ℕ) :
    LinearShockForm.shockCross Q P₀ R
        (LinearShockForm.errShock A C γ k (kalmanOptimalGains A C Q P₀ R γ k))
        (LinearShockForm.errShock A C γ k (kalmanOptimalGains A C Q P₀ R γ k)) =
      intermittentRiccati A C Q P₀ R γ k ∧
    ∀ j : Fin k, γ j.1 = true →
      LinearShockForm.shockCross Q P₀ R
        (LinearShockForm.errShock A C γ k (kalmanOptimalGains A C Q P₀ R γ k))
        (LinearShockForm.measShock A C k j) = 0 := by
  induction k with
  | zero =>
    refine ⟨?_, fun j ↦ Fin.elim0 j⟩
    rw [LinearShockForm.shockCross_errShock_self, linearEstErrorCov_zero, intermittentRiccati_zero]
  | succ k ih =>
    obtain ⟨ih_cov, ih_orth⟩ := ih
    set Pk := intermittentRiccati A C Q P₀ R γ k
    set Kk := Pk * Cᴴ * (C * Pk * Cᴴ + R)⁻¹
    set ek := LinearShockForm.errShock A C γ k (kalmanOptimalGains A C Q P₀ R γ k)
    have hPk_psd : Pk.PosSemidef := posSemidef_intermittentRiccati A C hP₀ hQ hR γ k
    cases hγ : γ k
    · have herr : LinearShockForm.errShock A C γ (k + 1)
          (kalmanOptimalGains A C Q P₀ R γ (k + 1)) =
          (ek.lift.mulLeft A).add (LinearShockForm.pureW k) := by
        rw [kalmanOptimalGains_succ]; simp only [hγ, Bool.false_eq_true, ↓reduceIte]
        exact LinearShockForm.errShock_succ_false A C hγ (kalmanOptimalGains A C Q P₀ R γ k)
      rw [herr]; refine ⟨?_, fun j hgj ↦ ?_⟩
      · have hzero := LinearShockForm.shockCross_mulLeft_left Q P₀ R A ek.lift
          (LinearShockForm.pureW k)
        rw [LinearShockForm.shockCross_lift_pureW, Matrix.mul_zero] at hzero
        rw [LinearShockForm.shockCross_add_eq_of_zero hP₀.1 hQ.1 hR.1 hzero,
          LinearShockForm.shockCross_mulLeft_left, LinearShockForm.shockCross_mulLeft_right,
          LinearShockForm.shockCross_lift_lift, ih_cov, LinearShockForm.shockCross_pureW_self,
          intermittentRiccati_succ, hγ, intermittentKalmanStep_false, Matrix.mul_assoc]
      · cases j using Fin.lastCases with
        | last => simp [hγ] at hgj
        | cast j' =>
          rw [LinearShockForm.measShock_castSucc, LinearShockForm.shockCross_add_left,
            LinearShockForm.shockCross_mulLeft_left, LinearShockForm.shockCross_lift_lift,
            LinearShockForm.shockCross_pureW_lift, ih_orth j' (by simpa using hgj),
            Matrix.mul_zero, add_zero]
    · have herr : LinearShockForm.errShock A C γ (k + 1)
          (kalmanOptimalGains A C Q P₀ R γ (k + 1)) =
          ((ek.lift.mulLeft (A * (1 - Kk * C))).sub
            ((LinearShockForm.pureV k).mulLeft (A * Kk))).add (LinearShockForm.pureW k) := by
        rw [kalmanOptimalGains_succ]; simp only [hγ, ↓reduceIte]
        exact LinearShockForm.errShock_succ_true A C hγ Kk (kalmanOptimalGains A C Q P₀ R γ k)
      rw [herr]
      have horth_x : LinearShockForm.shockCross Q P₀ R ek (LinearShockForm.stateShock A k k) =
          Pk := by
        have hdecomp : LinearShockForm.stateShock A k k = ek.add (LinearShockForm.sum Finset.univ
            fun j : Fin k ↦ if γ j.1 then (LinearShockForm.measShock A C k j).mulLeft
              (kalmanOptimalGains A C Q P₀ R γ k j) else LinearShockForm.zero k) := by
          refine LinearShockForm.ext_form ?_ (funext fun s ↦ ?_) (funext fun t ↦ ?_) <;>
            simp [ek, LinearShockForm.errShock, LinearShockForm.add, LinearShockForm.sub]
        conv_rhs => rw [← ih_cov]
        rw [hdecomp, LinearShockForm.shockCross_add_right, LinearShockForm.shockCross_sum_right,
          Finset.sum_eq_zero (fun j _ ↦ by
            by_cases hgj : γ j.1
            · simp [hgj, LinearShockForm.shockCross_mulLeft_right, ih_orth j hgj]
            · simp [hgj, LinearShockForm.shockCross_zero_right]), add_zero]
      have horth_v : LinearShockForm.shockCross Q P₀ R
          ((ek.lift.mulLeft (A * (1 - Kk * C))).sub ((LinearShockForm.pureV k).mulLeft (A * Kk)))
          (LinearShockForm.pureW k) = 0 := by
        rw [LinearShockForm.shockCross_sub_left, LinearShockForm.shockCross_mulLeft_left,
          LinearShockForm.shockCross_mulLeft_left, LinearShockForm.shockCross_lift_pureW,
          LinearShockForm.shockCross_pureV_pureW, Matrix.mul_zero, Matrix.mul_zero, sub_self]
      have hcross_ev : LinearShockForm.shockCross Q P₀ R (ek.lift.mulLeft (A * (1 - Kk * C)))
          ((LinearShockForm.pureV k).mulLeft (A * Kk)) = 0 := by
        rw [LinearShockForm.shockCross_mulLeft_left, LinearShockForm.shockCross_mulLeft_right,
          LinearShockForm.shockCross_lift_pureV, Matrix.zero_mul, Matrix.mul_zero]
      have hcov_diff : LinearShockForm.shockCross Q P₀ R
          ((ek.lift.mulLeft (A * (1 - Kk * C))).sub ((LinearShockForm.pureV k).mulLeft (A * Kk)))
          ((ek.lift.mulLeft (A * (1 - Kk * C))).sub ((LinearShockForm.pureV k).mulLeft (A * Kk))) =
          A * ((1 - Kk * C) * Pk * (1 - Kk * C)ᴴ + Kk * R * Kkᴴ) * Aᴴ := by
        have hconj0 : LinearShockForm.shockCross Q P₀ R ((LinearShockForm.pureV k).mulLeft (A * Kk))
            (ek.lift.mulLeft (A * (1 - Kk * C))) = 0 := by
          rw [← LinearShockForm.shockCross_conjTranspose hP₀.1 hQ.1 hR.1, hcross_ev,
            conjTranspose_zero]
        rw [LinearShockForm.shockCross_sub_left, LinearShockForm.shockCross_sub_right,
          LinearShockForm.shockCross_sub_right, hcross_ev, hconj0, sub_zero, zero_sub,
          sub_neg_eq_add, LinearShockForm.shockCross_mulLeft_left,
          LinearShockForm.shockCross_mulLeft_right, LinearShockForm.shockCross_lift_lift, ih_cov,
          LinearShockForm.shockCross_mulLeft_left, LinearShockForm.shockCross_mulLeft_right,
          LinearShockForm.shockCross_pureV_self]
        simp only [conjTranspose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      refine ⟨?_, fun j hgj ↦ ?_⟩
      · rw [LinearShockForm.shockCross_add_eq_of_zero hP₀.1 hQ.1 hR.1 horth_v, hcov_diff,
          LinearShockForm.shockCross_pureW_self, intermittentRiccati_succ, hγ,
          intermittentKalmanStep_true_eq_joseph A C Q hPk_psd hR]
      · cases j using Fin.lastCases with
        | last =>
          rw [LinearShockForm.measShock_last, LinearShockForm.shockCross_add_left,
            LinearShockForm.shockCross_add_right, LinearShockForm.shockCross_add_right]
          simp_rw [LinearShockForm.shockCross_mulLeft_right, LinearShockForm.shockCross_sub_left,
            LinearShockForm.shockCross_mulLeft_left]
          rw [LinearShockForm.shockCross_pureW_lift, Matrix.zero_mul,
            LinearShockForm.shockCross_pureW_pureV, add_zero, add_zero,
            LinearShockForm.shockCross_lift_lift, horth_x,
            LinearShockForm.shockCross_pureV_lift, Matrix.mul_zero, sub_zero,
            LinearShockForm.shockCross_lift_pureV, Matrix.mul_zero,
            LinearShockForm.shockCross_pureV_self, zero_sub]
          have hS_pd : (C * Pk * Cᴴ + R).PosDef :=
            hR.posSemidef_add (hPk_psd.mul_mul_conjTranspose_same C)
          have hKS : Kk * (C * Pk * Cᴴ + R) = Pk * Cᴴ := by
            dsimp [Kk]; rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _
              ((Matrix.isUnit_iff_isUnit_det _).mp hS_pd.isUnit), Matrix.mul_one]
          calc A * (1 - Kk * C) * Pk * Cᴴ + -(A * Kk * R)
              = A * (Pk * Cᴴ - Kk * (C * Pk * Cᴴ + R)) := by
                simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_add,
                  Matrix.mul_assoc]; abel
            _ = 0 := by rw [hKS, sub_self, Matrix.mul_zero]
        | cast j' =>
          rw [LinearShockForm.measShock_castSucc, LinearShockForm.shockCross_add_left,
            LinearShockForm.shockCross_pureW_lift, add_zero, LinearShockForm.shockCross_sub_left,
            LinearShockForm.shockCross_mulLeft_left, LinearShockForm.shockCross_lift_lift,
            ih_orth j' (by simpa using hgj), Matrix.mul_zero,
            LinearShockForm.shockCross_mulLeft_left, LinearShockForm.shockCross_pureV_lift,
            Matrix.mul_zero, sub_self]

/-- **Kalman optimality for `kalmanOptimalGains`**: the optimal linear estimator achieves the
exact intermittent Riccati covariance matrix. -/
theorem linearEstErrorCov_kalmanOptimalGains {n m 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [RCLike 𝕜] (A : Matrix n n 𝕜) (C : Matrix m n 𝕜)
    {Q P₀ : Matrix n n 𝕜} {R : Matrix m m 𝕜} (hP₀ : P₀.PosSemidef) (hQ : Q.PosSemidef)
    (hR : R.PosDef) (γ : ℕ → Bool) (k : ℕ) :
    linearEstErrorCov A C Q P₀ R γ k (kalmanOptimalGains A C Q P₀ R γ k) =
      intermittentRiccati A C Q P₀ R γ k := by
  rw [← LinearShockForm.shockCross_errShock_self]
  exact (kalmanOptimalGains_cov_and_orthog A C hP₀ hQ hR γ k).1

/-- **Kalman optimality inequality**: for every causal linear gain sequence
`L : Fin k → Matrix n m 𝕜`,
`intermittentRiccati A C Q P₀ R γ k ≤ linearEstErrorCov A C Q P₀ R γ k L`. -/
theorem intermittentRiccati_le_linearEstErrorCov {n m 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [RCLike 𝕜] (A : Matrix n n 𝕜) (C : Matrix m n 𝕜)
    {Q P₀ : Matrix n n 𝕜} {R : Matrix m m 𝕜} (hP₀ : P₀.PosSemidef) (hQ : Q.PosSemidef)
    (hR : R.PosDef) (γ : ℕ → Bool) (k : ℕ) (L : Fin k → Matrix n m 𝕜) :
    intermittentRiccati A C Q P₀ R γ k ≤ linearEstErrorCov A C Q P₀ R γ k L := by
  obtain ⟨hcov, horth⟩ := kalmanOptimalGains_cov_and_orthog A C hP₀ hQ hR γ k
  set Lstar := kalmanOptimalGains A C Q P₀ R γ k
  set ek := LinearShockForm.errShock A C γ k Lstar
  set δ := LinearShockForm.sum Finset.univ fun j : Fin k ↦
    if γ j.1 then (LinearShockForm.measShock A C k j).mulLeft (Lstar j - L j)
    else LinearShockForm.zero k
  have herr_eq : LinearShockForm.errShock A C γ k L = ek.add δ := by
    refine LinearShockForm.ext_form ?_ ?_ ?_
    · change _ = ek.c₀ + δ.c₀
      simp only [ek, δ, LinearShockForm.errShock, LinearShockForm.sub, LinearShockForm.sum,
        LinearShockForm.mulLeft, LinearShockForm.zero]
      rw [sub_add, ← Finset.sum_sub_distrib]
      exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ by
        by_cases hgj : γ j.1 <;> simp [hgj, Matrix.sub_mul])
    · funext s; change (LinearShockForm.errShock A C γ k L).cw s = ek.cw s + δ.cw s
      simp only [ek, δ, LinearShockForm.errShock, LinearShockForm.sub, LinearShockForm.sum,
        LinearShockForm.mulLeft, LinearShockForm.zero]
      rw [sub_add, ← Finset.sum_sub_distrib]
      exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ by
        by_cases hgj : γ j.1 <;> simp [hgj, Matrix.sub_mul])
    · funext t; change (LinearShockForm.errShock A C γ k L).cv t = ek.cv t + δ.cv t
      simp only [ek, δ, LinearShockForm.errShock, LinearShockForm.sub, LinearShockForm.sum,
        LinearShockForm.mulLeft, LinearShockForm.zero]
      rw [sub_add, ← Finset.sum_sub_distrib]
      exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ by
        by_cases hgj : γ j.1 <;> simp [hgj, Matrix.sub_mul])
  have hcross : LinearShockForm.shockCross Q P₀ R ek δ = 0 := by
    rw [LinearShockForm.shockCross_sum_right]
    exact Finset.sum_eq_zero fun j _ ↦ by
      by_cases hgj : γ j.1
      · simp [hgj, LinearShockForm.shockCross_mulLeft_right, horth j hgj]
      · simp [hgj, LinearShockForm.shockCross_zero_right]
  rw [le_iff, ← LinearShockForm.shockCross_errShock_self, herr_eq,
    LinearShockForm.shockCross_add_eq_of_zero hP₀.1 hQ.1 hR.1 hcross, hcov, add_sub_cancel_left]
  exact LinearShockForm.posSemidef_shockCross_self hP₀ hQ hR.posSemidef δ

private lemma estInitCoeff_constGain_true {n m 𝕜 : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    [CommRing 𝕜] (A : Matrix n n 𝕜) (C : Matrix m n 𝕜) (L : Matrix n m 𝕜) (k : ℕ) :
    estInitCoeff A C (fun _ ↦ true) k (fun j ↦ (A - L * C) ^ (k - 1 - j.1) * L) =
      (A - L * C) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [estInitCoeff_def]; simp only [↓reduceIte, Fin.sum_univ_castSucc]
    have hlast : (A - L * C) ^ (k + 1 - 1 - (Fin.last k).1) * L * C * A ^ (Fin.last k).1 =
        L * C * A ^ k := by simp
    have hshift : (∑ j : Fin k, ((A - L * C) ^ (k + 1 - 1 - j.1) * L) * C * A ^ j.1) =
        (A - L * C) * ∑ j : Fin k, ((A - L * C) ^ (k - 1 - j.1) * L) * C * A ^ j.1 := by
      rw [Matrix.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show k + 1 - 1 - j.1 = (k - 1 - j.1) + 1 by omega, pow_succ']; simp [Matrix.mul_assoc]
    have hih : ∑ j : Fin k, ((A - L * C) ^ (k - 1 - j.1) * L) * C * A ^ j.1 =
        A ^ k - (A - L * C) ^ k := by
      have h := ih; rw [estInitCoeff_def] at h; simp only [↓reduceIte] at h; rw [← h]; abel
    simp_rw [Fin.val_castSucc]; rw [hlast, hshift, hih, pow_succ' A k, pow_succ' (A - L * C) k]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel

private lemma estProcCoeff_constGain_true {n m 𝕜 : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    [CommRing 𝕜] (A : Matrix n n 𝕜) (C : Matrix m n 𝕜) (L : Matrix n m 𝕜) (k : ℕ) (s : Fin k) :
    estProcCoeff A C (fun _ ↦ true) k (fun j ↦ (A - L * C) ^ (k - 1 - j.1) * L) s =
      (A - L * C) ^ (k - 1 - s.1) := by
  let t : ℕ := k - 1 - s.1; have ht : t = k - 1 - s.1 := rfl
  have hsum : (∑ j : Fin k, if s.1 < j.1 then
      ((A - L * C) ^ (k - 1 - j.1) * L) * C * A ^ (j.1 - 1 - s.1) else 0) =
      ∑ r : Fin t, ((A - L * C) ^ (t - 1 - r.1) * L) * C * A ^ r.1 := by
    have hfilt : (∑ j : Fin k, if s.1 < j.1 then
        ((A - L * C) ^ (k - 1 - j.1) * L) * C * A ^ (j.1 - 1 - s.1) else 0) =
        ∑ j ∈ Finset.Ioi s, ((A - L * C) ^ (k - 1 - j.1) * L) * C * A ^ (j.1 - 1 - s.1) := by
      rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun j _ ↦ rfl
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioi]; exact Iff.rfl
    rw [hfilt]
    refine Finset.sum_bij (fun j hj ↦ ⟨j.1 - 1 - s.1, by
        rw [Finset.mem_Ioi, Fin.lt_def] at hj; have := j.2; omega⟩)
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro j₁ hj₁ j₂ hj₂ heq; rw [Finset.mem_Ioi, Fin.lt_def] at hj₁ hj₂
      have hval := congrArg Fin.val heq; dsimp only at hval; ext; omega
    · intro r _; have hr := r.2; have hs := s.2
      exact ⟨⟨s.1 + 1 + r.1, by omega⟩, by rw [Finset.mem_Ioi, Fin.lt_def]; dsimp only; omega,
        by ext; dsimp only; omega⟩
    · intro j hj; rw [Finset.mem_Ioi, Fin.lt_def] at hj
      rw [show k - 1 - j.1 = t - 1 - (j.1 - 1 - s.1) by omega]
  rw [estProcCoeff_def]; simp only [true_and]; rw [hsum]
  have h := estInitCoeff_constGain_true A C L t; rw [estInitCoeff_def] at h
  simpa only [↓reduceIte] using h

private lemma linearEstErrorCov_constGain_true {n m 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [CommRing 𝕜] [StarRing 𝕜] (A : Matrix n n 𝕜) (C : Matrix m n 𝕜)
    (L : Matrix n m 𝕜) (k : ℕ) :
    linearEstErrorCov A C 1 1 1 (fun _ ↦ true) k (fun j ↦ (A - L * C) ^ (k - 1 - j.1) * L) =
      (A - L * C) ^ k * ((A - L * C) ^ k)ᴴ +
        ∑ t : Fin k, (A - L * C) ^ (k - 1 - t.1) * (1 + L * Lᴴ) *
          ((A - L * C) ^ (k - 1 - t.1))ᴴ := by
  rw [linearEstErrorCov_def, estInitCoeff_constGain_true]
  simp only [Matrix.mul_one, ↓reduceIte, estProcCoeff_constGain_true, add_assoc]
  congr 1; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [conjTranspose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one]
  simp only [Matrix.mul_assoc]

/-- Any complex-detectable pair `(A, C)` has uniformly bounded expected intermittent Riccati
covariance at arrival probability `p = 1`. -/
theorem isExpectedRiccatiBounded_one_of_isComplexDetectable {n m : Type*} [Fintype n]
    [DecidableEq n] [Fintype m] [DecidableEq m] {A : Matrix n n ℂ} {C : Matrix m n ℂ}
    (hAC : IsComplexDetectable A C) : IsExpectedRiccatiBounded A C 1 1 1 1 := by
  classical
  by_cases hn : Nonempty n
  · obtain ⟨L, hL⟩ := (isComplexDetectable_iff A C).mp hAC
    set B : Matrix n n ℂ := A - L * C
    open scoped Matrix.Norms.Frobenius in
    have hlt : spectralRadius ℂ B < (1 : NNReal) :=
      spectrum.spectralRadius_lt_of_forall_lt B (r := 1) fun μ hμ ↦
        mod_cast tendsto_pow_atTop_nhds_zero_iff_forall_mem_spectrum_norm_lt_one.mp hL μ hμ
    open scoped Matrix.Norms.Frobenius in
    have hgr : gelfandRadius B < 1 := by
      rw [spectrum.spectralRadius_eq_gelfandRadius] at hlt
      exact ENNReal.ofReal_lt_one.mp (by simpa using hlt)
    let r : ℝ := (gelfandRadius B + 1) / 2
    have hr0 : 0 ≤ r := by have := gelfandRadius_nonneg B; dsimp [r]; linarith
    have hr1 : r < 1 := by dsimp [r]; linarith
    open scoped Matrix.Norms.Frobenius in
    obtain ⟨C₀, _, hpow⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt B (show gelfandRadius B < r
      by dsimp [r]; linarith)
    let S : Matrix n n ℂ := 1 + L * Lᴴ
    have hS_psd : S.PosSemidef := PosDef.one.posSemidef.add
      (by simpa only [Matrix.mul_one] using PosDef.one.posSemidef.mul_mul_conjTranspose_same L)
    let cS : ℝ := RCLike.re S.trace
    have hcS0 : 0 ≤ cS := by
      have htr := hS_psd.trace_nonneg; rw [RCLike.nonneg_iff] at htr; exact htr.1
    have hfn_tr : ∀ X : Matrix n n ℂ,
        RCLike.re (X * Xᴴ).trace = open scoped Matrix.Norms.Frobenius in ‖X‖ ^ 2 := fun X ↦ by
      open scoped Matrix.Norms.Frobenius in
      have hfn : ‖X‖ ^ 2 = ∑ i : n, ∑ j : n, ‖X i j‖ ^ 2 := by
        rw [frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (Finset.sum_nonneg
          fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]; simp
      rw [hfn, Matrix.trace, map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply, map_sum, RCLike.star_def]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [Complex.mul_conj, RCLike.re_to_complex, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    have hpow_tr : ∀ t : ℕ, RCLike.re (B ^ t * (B ^ t)ᴴ).trace ≤ C₀ ^ 2 * (r ^ 2) ^ t :=
      fun t ↦ by
        rw [hfn_tr]
        simpa [mul_pow, pow_right_comm r t 2] using pow_le_pow_left₀ (norm_nonneg _) (hpow t) 2
    refine (isExpectedRiccatiBounded_iff_trace_bdd PosDef.one.posSemidef PosDef.one.posSemidef
      PosDef.one (by norm_num)).mpr ⟨C₀ ^ 2 + cS * C₀ ^ 2 * (1 - r ^ 2)⁻¹, fun k ↦ ?_⟩
    have hexp_eq : expectedIntermittentRiccati A C 1 1 1 1 k =
        intermittentRiccati A C 1 1 1 (fun _ ↦ true) k := by
      rw [expectedIntermittentRiccati_def, Finset.sum_eq_single (fun _ ↦ true)]
      · have h1 : bernoulliPrefixProb 1 (fun _ : Fin k ↦ true) = 1 := by
          simp [bernoulliPrefixProb_def]
        rw [h1]; simp only [RCLike.ofReal_one, one_smul]
        exact intermittentRiccati_congr A C 1 1 1 fun i hi ↦ by simp [hi]
      · intro σ _ hσ; obtain ⟨i₀, _⟩ := Function.ne_iff.mp hσ
        have hσ0 : σ i₀ = false := by cases h : σ i₀ <;> simp_all
        have hp0 : bernoulliPrefixProb 1 σ = 0 := by
          rw [bernoulliPrefixProb_def]
          exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hσ0])
        simp [hp0]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have hle_opt := intermittentRiccati_le_linearEstErrorCov A C PosDef.one.posSemidef
      PosDef.one.posSemidef PosDef.one (fun _ ↦ true) k (fun j ↦ B ^ (k - 1 - j.1) * L)
    have htr_le : RCLike.re (expectedIntermittentRiccati A C 1 1 1 1 k).trace ≤
        RCLike.re (linearEstErrorCov A C 1 1 1 (fun _ ↦ true) k
          (fun j ↦ B ^ (k - 1 - j.1) * L)).trace := by
      rw [hexp_eq]; rw [le_iff] at hle_opt
      have htr := hle_opt.trace_nonneg; rw [RCLike.nonneg_iff, Matrix.trace_sub, map_sub] at htr
      linarith [htr.1]
    refine htr_le.trans ?_
    change RCLike.re (linearEstErrorCov A C 1 1 1 (fun _ ↦ true) k
      (fun j ↦ (A - L * C) ^ (k - 1 - j.1) * L)).trace ≤ _
    rw [linearEstErrorCov_constGain_true]
    change RCLike.re (B ^ k * (B ^ k)ᴴ +
      ∑ t : Fin k, B ^ (k - 1 - t.1) * S * (B ^ (k - 1 - t.1))ᴴ).trace ≤ _
    rw [Matrix.trace_add, map_add, Matrix.trace_sum, map_sum]
    have hr2_lt : r ^ 2 < 1 := by nlinarith
    have hr2_nn : 0 ≤ r ^ 2 := sq_nonneg r
    refine add_le_add ((hpow_tr k).trans (mul_le_of_le_one_right (sq_nonneg C₀)
      (pow_le_one₀ hr2_nn hr2_lt.le))) ?_
    have hterm_le : ∀ t : Fin k,
        RCLike.re (B ^ (k - 1 - t.1) * S * (B ^ (k - 1 - t.1))ᴴ).trace ≤
          cS * C₀ ^ 2 * (r ^ 2) ^ (k - 1 - t.1) := fun t ↦ by
      have hdiff : ((cS : ℂ) • (B ^ (k - 1 - t.1) * (B ^ (k - 1 - t.1))ᴴ) -
          B ^ (k - 1 - t.1) * S * (B ^ (k - 1 - t.1))ᴴ).PosSemidef := by
        rw [show (cS : ℂ) • (B ^ (k - 1 - t.1) * (B ^ (k - 1 - t.1))ᴴ) -
            B ^ (k - 1 - t.1) * S * (B ^ (k - 1 - t.1))ᴴ =
            B ^ (k - 1 - t.1) * ((cS : ℂ) • 1 - S) * (B ^ (k - 1 - t.1))ᴴ by
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]]
        exact (le_iff.mp (posSemidef_le_re_trace_smul_one hS_psd)).mul_mul_conjTranspose_same _
      have htr := hdiff.trace_nonneg
      rw [RCLike.nonneg_iff, Matrix.trace_sub, Matrix.trace_smul, map_sub, smul_eq_mul,
        RCLike.re_to_complex, Complex.re_ofReal_mul] at htr
      have htr1 : RCLike.re (B ^ (k - 1 - t.1) * S * (B ^ (k - 1 - t.1))ᴴ).trace ≤
          cS * RCLike.re (B ^ (k - 1 - t.1) * (B ^ (k - 1 - t.1))ᴴ).trace := by
        simp only [RCLike.re_to_complex] at htr ⊢; linarith [htr.1]
      exact (htr1.trans (mul_le_mul_of_nonneg_left (hpow_tr _) hcS0)).trans_eq (by ring)
    calc (∑ t : Fin k, RCLike.re (B ^ (k - 1 - t.1) * S * (B ^ (k - 1 - t.1))ᴴ).trace)
        ≤ cS * C₀ ^ 2 * ∑ t : Fin k, (r ^ 2) ^ (k - 1 - t.1) := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun t _ ↦ ?_
          simpa only [mul_assoc] using hterm_le t
      _ = cS * C₀ ^ 2 * ∑ s ∈ Finset.range k, (r ^ 2) ^ s := by
          congr 1; cases k with | zero => simp | succ m =>
            refine Finset.sum_nbij' (fun t : Fin (m + 1) ↦ m - t.1)
              (fun s ↦ ⟨m - s, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩) ?_ ?_ ?_ ?_ ?_
            · intro a _; have := a.2; simp only [Finset.mem_range]; omega
            · intro _ _; exact Finset.mem_univ _
            · intro a _; ext; dsimp only; have := a.2; omega
            · intro s hs; rw [Finset.mem_range] at hs; simp only; omega
            · intro _ _; simp
      _ ≤ cS * C₀ ^ 2 * (1 - r ^ 2)⁻¹ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [geom_sum_eq hr2_lt.ne, ← neg_sub 1 ((r ^ 2) ^ k), ← neg_sub 1 (r ^ 2),
            neg_div_neg_eq, div_le_iff₀ (sub_pos.mpr hr2_lt),
            inv_mul_cancel₀ (sub_pos.mpr hr2_lt).ne']
          linarith [pow_nonneg hr2_nn k]
  · have : IsEmpty n := not_nonempty_iff.mp hn
    refine ⟨0, PosSemidef.zero, fun k ↦ ?_⟩
    rw [Subsingleton.elim (expectedIntermittentRiccati A C 1 1 1 1 k) 0, sub_zero]
    exact PosSemidef.zero

/-- Any complex-observable pair `(A, C)` has uniformly bounded expected intermittent Riccati
covariance at arrival probability `p = 1` via an `N`-step deadbeat Gramian estimator. -/
theorem isExpectedRiccatiBounded_one_of_isObservable {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] {A : Matrix n n ℂ} {C : Matrix m n ℂ}
    (hobs : IsObservable A C) : IsExpectedRiccatiBounded A C 1 1 1 1 := by
  classical
  let N : ℕ := Fintype.card n
  let O : Matrix (Fin N × m) n ℂ := observabilityMatrix A C
  have hOinj : Function.Injective O.mulVec :=
    (observabilityRank_eq_card_iff_mulVec_injective A C).mp
      ((observabilityRank_eq_card_iff_isObservable A C).mpr hobs)
  let W : Matrix n n ℂ := Oᴴ * O
  have hW : W.PosDef := PosDef.conjTranspose_mul_self O hOinj
  have hWunit : IsUnit W.det := (W.isUnit_iff_isUnit_det).mp hW.isUnit
  have hW_eq : W = ∑ t : Fin N, (A ^ t.1)ᴴ * Cᴴ * C * A ^ t.1 := by
    calc W = ∑ t : Fin N, (C * A ^ t.1)ᴴ * (C * A ^ t.1) := by
          ext i j; simp only [W, O, Matrix.mul_apply, conjTranspose_apply,
            observabilityMatrix_apply, Matrix.sum_apply, Fintype.sum_prod_type]
      _ = ∑ t : Fin N, (A ^ t.1)ᴴ * Cᴴ * C * A ^ t.1 := Finset.sum_congr rfl fun t _ ↦ by
          rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
  let L : Fin N → Matrix n m ℂ := fun t ↦ A ^ N * W⁻¹ * (A ^ t.1)ᴴ * Cᴴ
  have hkill : estInitCoeff A C (fun _ ↦ true) N L = 0 := by
    rw [estInitCoeff_def]
    simp only [↓reduceIte]
    have hsum : (∑ t : Fin N, L t * C * A ^ t.1) = A ^ N := by
      calc (∑ t : Fin N, L t * C * A ^ t.1)
          = A ^ N * W⁻¹ * ∑ t : Fin N, (A ^ t.1)ᴴ * Cᴴ * C * A ^ t.1 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
            simp only [L, Matrix.mul_assoc]
        _ = A ^ N * (W⁻¹ * W) := by rw [← hW_eq, Matrix.mul_assoc]
        _ = A ^ N := by rw [nonsing_inv_mul W hWunit, Matrix.mul_one]
    rw [hsum, sub_self]
  let C₀ : Matrix n n ℂ := linearEstErrorCov A C 1 0 1 (fun _ ↦ true) N L
  have hC₀_psd : C₀.PosSemidef :=
    posSemidef_linearEstErrorCov A C PosSemidef.zero PosSemidef.one PosDef.one.posSemidef _ N L
  have hN_le : ∀ P₀ : Matrix n n ℂ, P₀.PosSemidef →
      intermittentRiccati A C 1 P₀ 1 (fun _ ↦ true) N ≤ C₀ := fun P₀ hP₀ ↦ by
    have hopt := intermittentRiccati_le_linearEstErrorCov A C hP₀ PosSemidef.one PosDef.one
      (fun _ ↦ true) N L
    have heq : linearEstErrorCov A C 1 P₀ 1 (fun _ ↦ true) N L = C₀ := by
      simp only [C₀, linearEstErrorCov_def, hkill, Matrix.zero_mul, Matrix.mul_zero, zero_add]
    exact hopt.trans_eq heq
  have hexp_eq : ∀ k : ℕ, expectedIntermittentRiccati A C 1 1 1 1 k =
      intermittentRiccati A C 1 1 1 (fun _ ↦ true) k := fun k ↦ by
    rw [expectedIntermittentRiccati_def, Finset.sum_eq_single (fun _ ↦ true)]
    · have h1 : bernoulliPrefixProb 1 (fun _ : Fin k ↦ true) = 1 := by
        simp [bernoulliPrefixProb_def]
      rw [h1]; simp only [RCLike.ofReal_one, one_smul]
      exact intermittentRiccati_congr A C 1 1 1 fun i hi ↦ by simp [hi]
    · intro σ _ hσ; obtain ⟨i₀, _⟩ := Function.ne_iff.mp hσ
      have hσ0 : σ i₀ = false := by cases h : σ i₀ <;> simp_all
      have hp0 : bernoulliPrefixProb 1 σ = 0 := by
        rw [bernoulliPrefixProb_def]
        exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hσ0])
      simp [hp0]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  let M : Matrix n n ℂ := C₀ + ∑ t : Fin N, intermittentRiccati A C 1 1 1 (fun _ ↦ true) t.1
  have hM_psd : M.PosSemidef := hC₀_psd.add (posSemidef_sum Finset.univ fun t _ ↦
    posSemidef_intermittentRiccati A C PosSemidef.one PosSemidef.one PosDef.one _ t.1)
  refine ⟨M, hM_psd, fun k ↦ ?_⟩
  rw [← le_iff, hexp_eq k]
  by_cases hk : k < N
  · let t : Fin N := ⟨k, hk⟩
    have ht_le : intermittentRiccati A C 1 1 1 (fun _ ↦ true) k ≤
        ∑ s : Fin N, intermittentRiccati A C 1 1 1 (fun _ ↦ true) s.1 := by
      rw [le_iff, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ t), add_sub_cancel_left]
      exact posSemidef_sum _ fun s _ ↦
        posSemidef_intermittentRiccati A C PosSemidef.one PosSemidef.one PosDef.one _ s.1
    rw [le_iff, show M - intermittentRiccati A C 1 1 1 (fun _ ↦ true) k =
        C₀ + (∑ s : Fin N, intermittentRiccati A C 1 1 1 (fun _ ↦ true) s.1 -
          intermittentRiccati A C 1 1 1 (fun _ ↦ true) k) by simp only [M]; abel]
    exact hC₀_psd.add (le_iff.mp ht_le)
  · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_not_lt hk)
    rw [hr, intermittentRiccati_add]
    have hr_psd := posSemidef_intermittentRiccati A C PosSemidef.one PosSemidef.one PosDef.one
      (fun _ ↦ true) r
    have hstep : intermittentRiccati A C 1
        (intermittentRiccati A C 1 1 1 (fun _ ↦ true) r) 1 (fun _ ↦ true) N ≤ C₀ :=
      hN_le _ hr_psd
    have hC₀_le : C₀ ≤ M := by
      rw [le_iff]; simp only [M, add_sub_cancel_left]
      exact posSemidef_sum _ fun s _ ↦
        posSemidef_intermittentRiccati A C PosSemidef.one PosSemidef.one PosDef.one _ s.1
    exact hstep.trans hC₀_le

end Papers.arxiv_1005_2442
