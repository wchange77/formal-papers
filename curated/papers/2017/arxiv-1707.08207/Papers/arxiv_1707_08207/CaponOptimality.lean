module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang Lan, Wei Liu, "A Fully
   Quaternion-Valued Capon Beamformer Based on Crossed-Dipole Arrays", arXiv:1707.08207 (v1),
   https://arxiv.org/abs/1707.08207. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.NoncommMatrix.DivisionRingRank
public import Papers.arxiv_1707_08207.QuaternionGradient

/-!
# Global Quadratic Optimality of the Full Quaternion-Valued Capon Beamformer

Formalizes the constrained quadratic minimization problem (Eqs. (12)–(13)) and global
uniqueness/optimality of `w_opt = R⁻¹ C (Cᴴ R⁻¹ C)⁻¹ fᴴ` (Eq. (16)) in Section III.A of
Xiang Lan and Wei Liu,
*A Fully Quaternion-Valued Capon Beamformer Based on Crossed-Dipole Arrays* (`arXiv:1707.08207v1`).

## Main declarations

* `Papers.arxiv_1707_08207.IsQuatHermitianPosDef`: Predicate characterizing Hermitian positive
  definite quaternion covariance matrices `R ∈ ℍ^{N × N}` (`Rᴴ = R` and `Re(vᴴ R v) > 0` for
  `v ≠ 0`).
* `Papers.arxiv_1707_08207.IsQuatHermitianPosDef.isRcNonsingular`: Nonsingularity of every
  Hermitian positive definite quaternion matrix (Eq. (13) standing assumption).
* `Papers.arxiv_1707_08207.fullQCaponOptWeight_feasible`: Proof that `w_opt` satisfies the
  distortionless constraint `w_optᴴ C = f` (Eq. (10)).
* `Papers.arxiv_1707_08207.fullQCapon_quadForm_decomp`: Orthogonal Pythagoras decomposition
  `Re(wᴴ R w) = Re(w_optᴴ R w_opt) + Re((w - w_opt)ᴴ R (w - w_opt))` for every feasible `w`.
* `Papers.arxiv_1707_08207.fullQCapon_global_min_le`,
  `Papers.arxiv_1707_08207.fullQCapon_global_min_eq_iff`: Global constrained minimization
  theorem (Eq. (12)) showing `w_opt` uniquely minimizes output power `wᴴ R w` subject to
  `wᴴ C = f`.
* `Papers.arxiv_1707_08207.fullQCapon_min_power`: Closed-form minimum output power
  `w_optᴴ R w_opt = f (Cᴴ R⁻¹ C)⁻¹ fᴴ`.

## Source correspondence

* Section III.A, Eqs. (12)–(16) (lines 210–245): `IsQuatHermitianPosDef`,
  `IsQuatHermitianPosDef.isRcNonsingular`, `fullQCaponOptWeight_feasible`,
  `fullQCapon_quadForm_decomp`, `fullQCapon_global_min_le`, `fullQCapon_global_min_eq_iff`,
  `fullQCapon_min_power`.
-/

@[expose] public section

namespace Papers.arxiv_1707_08207

open Quaternion Matrix

private lemma mul_rcInv_of_ns {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℍ} (hA : A.IsRcNonsingular) : A * A.rcInv = 1 :=
  (Matrix.rcMul_eq_mul A A.rcInv).symm.trans hA.rcMul_rcInv

private lemma rcInv_mul_of_ns {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℍ} (hA : A.IsRcNonsingular) : A.rcInv * A = 1 :=
  (Matrix.rcMul_eq_mul A.rcInv A).symm.trans hA.rcInv_rcMul

/-- A square quaternion matrix `R ∈ ℍ^{N × N}` is Hermitian positive definite if `Rᴴ = R` and
`Re(vᴴ R v) > 0` for every non-zero column vector `v ∈ ℍ^{N × 1}`. -/
def IsQuatHermitianPosDef {N : ℕ} (R : Matrix (Fin N) (Fin N) ℍ) : Prop :=
  Rᴴ = R ∧ ∀ v : Matrix (Fin N) (Fin 1) ℍ, v ≠ 0 → 0 < ((vᴴ * R * v) 0 0).re

theorem isQuatHermitianPosDef_iff {N : ℕ} (R : Matrix (Fin N) (Fin N) ℍ) :
    IsQuatHermitianPosDef R ↔
      Rᴴ = R ∧ ∀ v : Matrix (Fin N) (Fin 1) ℍ, v ≠ 0 → 0 < ((vᴴ * R * v) 0 0).re := Iff.rfl

theorem IsQuatHermitianPosDef.hermitian {N : ℕ} {R : Matrix (Fin N) (Fin N) ℍ}
    (hR : IsQuatHermitianPosDef R) : Rᴴ = R := hR.1

theorem IsQuatHermitianPosDef.pos_re {N : ℕ} {R : Matrix (Fin N) (Fin N) ℍ}
    (hR : IsQuatHermitianPosDef R) {v : Matrix (Fin N) (Fin 1) ℍ} (hv : v ≠ 0) :
    0 < ((vᴴ * R * v) 0 0).re := hR.2 v hv

theorem IsQuatHermitianPosDef.nonneg_re {N : ℕ} {R : Matrix (Fin N) (Fin N) ℍ}
    (hR : IsQuatHermitianPosDef R) (v : Matrix (Fin N) (Fin 1) ℍ) :
    0 ≤ ((vᴴ * R * v) 0 0).re := by
  by_cases hv : v = 0
  · subst hv; simp
  · exact le_of_lt (hR.pos_re hv)

/-- For any Hermitian matrix `R = Rᴴ`, the quadratic form `(vᴴ R v)_{0,0}` is self-adjoint, so
its three imaginary components vanish and `(vᴴ R v)_{0,0}` equals its real part. -/
theorem quatQuadraticForm_eq_re {N : ℕ} {R : Matrix (Fin N) (Fin N) ℍ}
    (hR : Rᴴ = R) (v : Matrix (Fin N) (Fin 1) ℍ) :
    (vᴴ * R * v) 0 0 = (((vᴴ * R * v) 0 0).re : ℍ) := by
  have hstar : star ((vᴴ * R * v) 0 0) = (vᴴ * R * v) 0 0 := by
    have hmat : (vᴴ * R * v)ᴴ = vᴴ * R * v := by
      simp [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hR, Matrix.mul_assoc]
    simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hmat 0) 0
  ext
  · simp
  · have h1 := congrArg QuaternionAlgebra.imI hstar
    simp at h1 ⊢
    linarith
  · have h2 := congrArg QuaternionAlgebra.imJ hstar
    simp at h2 ⊢
    linarith
  · have h3 := congrArg QuaternionAlgebra.imK hstar
    simp at h3 ⊢
    linarith

/-- Every Hermitian positive definite quaternion matrix `R ∈ ℍ^{N × N}` is row-by-column
nonsingular (`R.IsRcNonsingular`). -/
theorem IsQuatHermitianPosDef.isRcNonsingular {N : ℕ} {R : Matrix (Fin N) (Fin N) ℍ}
    (hR : IsQuatHermitianPosDef R) : R.IsRcNonsingular := by
  rw [Matrix.isRcNonsingular_iff_isUnit, Matrix.isUnit_iff_injective_rightMulVecLin]
  intro u v huv
  have hdiff : R.rightMulVecLin (u - v) = 0 := by
    rw [map_sub, huv, sub_self]
  by_contra hne
  have hvcol : vecToCol (u - v) ≠ 0 := by
    intro h0
    apply hne
    funext n
    have hn := congr_fun (congr_fun h0 n) 0
    exact sub_eq_zero.mp (by simpa using hn)
  have hpos := hR.pos_re hvcol
  have hRv : R * vecToCol (u - v) = 0 := by
    refine Matrix.ext fun n j ↦ ?_
    fin_cases j
    have hn := congr_fun hdiff n
    simpa [Matrix.rightMulVecLin_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct] using hn
  rw [Matrix.mul_assoc, hRv, Matrix.mul_zero, Matrix.zero_apply, QuaternionAlgebra.re_zero] at hpos
  exact lt_irrefl 0 hpos

/-- The optimal full Q-Capon weight vector `w_opt = R⁻¹ C (Cᴴ R⁻¹ C)⁻¹ fᴴ` satisfies the
distortionless constraint `w_optᴴ C = f` (Eq. (10)). -/
theorem fullQCaponOptWeight_feasible {N : ℕ} {R : Matrix (Fin N) (Fin N) ℍ}
    (hR : Rᴴ = R) (hR_ns : R.IsRcNonsingular)
    (C : Matrix (Fin N) (Fin 2) ℍ) (f : Matrix (Fin 1) (Fin 2) ℍ)
    (hG_ns : (Cᴴ * R.rcInv * C).IsRcNonsingular) :
    (fullQCaponOptWeight R C f)ᴴ * C = f := by
  have hRinv_herm := conjTranspose_rcInv_of_hermitian hR hR_ns
  have hG_herm : (Cᴴ * R.rcInv * C)ᴴ = Cᴴ * R.rcInv * C := by
    simp [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hRinv_herm,
      Matrix.mul_assoc]
  have hGinv_herm := conjTranspose_rcInv_of_hermitian hG_herm hG_ns
  rw [fullQCaponOptWeight_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hRinv_herm, hGinv_herm]
  rw [Matrix.mul_assoc, Matrix.mul_assoc, rcInv_mul_of_ns hG_ns, Matrix.mul_one]

/-- Orthogonality of any feasible perturbation `w - w_opt` (`(w - w_opt)ᴴ C = 0`) to `R w_opt`. -/
theorem feasible_sub_opt_orth_R_opt {N : ℕ} {R : Matrix (Fin N) (Fin N) ℍ}
    (hR : Rᴴ = R) (hR_ns : R.IsRcNonsingular)
    {C : Matrix (Fin N) (Fin 2) ℍ} {f : Matrix (Fin 1) (Fin 2) ℍ}
    (hG_ns : (Cᴴ * R.rcInv * C).IsRcNonsingular)
    {w : Matrix (Fin N) (Fin 1) ℍ} (hw : wᴴ * C = f) :
    (w - fullQCaponOptWeight R C f)ᴴ * R * fullQCaponOptWeight R C f = 0 := by
  have hfeas := fullQCaponOptWeight_feasible hR hR_ns C f hG_ns
  have horthC : (w - fullQCaponOptWeight R C f)ᴴ * C = 0 := by
    rw [Matrix.conjTranspose_sub, Matrix.sub_mul, hw, hfeas, sub_self]
  calc
    (w - fullQCaponOptWeight R C f)ᴴ * R * fullQCaponOptWeight R C f
        = (w - fullQCaponOptWeight R C f)ᴴ *
            (R * R.rcInv * C * (Cᴴ * R.rcInv * C).rcInv * fᴴ) := by
          rw [fullQCaponOptWeight_def]
          simp only [Matrix.mul_assoc]
    _ = ((w - fullQCaponOptWeight R C f)ᴴ * C) * ((Cᴴ * R.rcInv * C).rcInv * fᴴ) := by
          rw [mul_rcInv_of_ns hR_ns, Matrix.one_mul]
          simp only [Matrix.mul_assoc]
    _ = 0 := by rw [horthC, Matrix.zero_mul]

/-- **Pythagoras / Orthogonal Quadratic Decomposition** for the full Q-Capon objective:
for every distortionless weight vector `w` (`wᴴ C = f`),
`Re(wᴴ R w) = Re(w_optᴴ R w_opt) + Re((w - w_opt)ᴴ R (w - w_opt))`. -/
theorem fullQCapon_quadForm_decomp {N : ℕ} {R : Matrix (Fin N) (Fin N) ℍ}
    (hR : Rᴴ = R) (hR_ns : R.IsRcNonsingular)
    {C : Matrix (Fin N) (Fin 2) ℍ} {f : Matrix (Fin 1) (Fin 2) ℍ}
    (hG_ns : (Cᴴ * R.rcInv * C).IsRcNonsingular)
    {w : Matrix (Fin N) (Fin 1) ℍ} (hw : wᴴ * C = f) :
    ((wᴴ * R * w) 0 0).re =
      (((fullQCaponOptWeight R C f)ᴴ * R * fullQCaponOptWeight R C f) 0 0).re +
        (((w - fullQCaponOptWeight R C f)ᴴ * R * (w - fullQCaponOptWeight R C f)) 0 0).re := by
  set w₀ := fullQCaponOptWeight R C f
  set δ := w - w₀
  have hw_eq : w = w₀ + δ := (add_sub_cancel w₀ w).symm
  have hcross1 : δᴴ * R * w₀ = 0 := feasible_sub_opt_orth_R_opt hR hR_ns hG_ns hw
  have hcross2 : w₀ᴴ * R * δ = 0 := by
    have h1 : (δᴴ * R * w₀)ᴴ = 0 := by rw [hcross1, Matrix.conjTranspose_zero]
    simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hR,
      Matrix.mul_assoc] using h1
  have hexp : wᴴ * R * w = w₀ᴴ * R * w₀ + δᴴ * R * δ := by
    calc
      wᴴ * R * w = (w₀ + δ)ᴴ * R * (w₀ + δ) := by rw [hw_eq]
      _ = w₀ᴴ * R * w₀ + w₀ᴴ * R * δ + (δᴴ * R * w₀ + δᴴ * R * δ) := by
            rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.add_mul,
              Matrix.mul_add, Matrix.mul_add]
      _ = w₀ᴴ * R * w₀ + δᴴ * R * δ := by
            rw [hcross1, hcross2, add_zero, zero_add]
  have h00 := congrArg QuaternionAlgebra.re (congr_fun (congr_fun hexp 0) 0)
  simpa [Matrix.add_apply] using h00

/-- **Global Constrained Minimization Inequality (Eq. (12))**:
when `R` is Hermitian positive definite and `Cᴴ R⁻¹ C` is nonsingular, `w_opt` achieves the
global minimum of the output power `Re(wᴴ R w)` over all weight vectors `w` satisfying
`wᴴ C = f`. -/
theorem fullQCapon_global_min_le {N : ℕ} {R : Matrix (Fin N) (Fin N) ℍ}
    (hR : IsQuatHermitianPosDef R)
    {C : Matrix (Fin N) (Fin 2) ℍ} {f : Matrix (Fin 1) (Fin 2) ℍ}
    (hG_ns : (Cᴴ * R.rcInv * C).IsRcNonsingular)
    {w : Matrix (Fin N) (Fin 1) ℍ} (hw : wᴴ * C = f) :
    (((fullQCaponOptWeight R C f)ᴴ * R * fullQCaponOptWeight R C f) 0 0).re ≤
      ((wᴴ * R * w) 0 0).re := by
  rw [fullQCapon_quadForm_decomp hR.hermitian hR.isRcNonsingular hG_ns hw]
  linarith [hR.nonneg_re (w - fullQCaponOptWeight R C f)]

/-- **Uniqueness of the Global Constrained Minimizer (Eq. (12))**:
a feasible weight vector `w` (`wᴴ C = f`) attains the minimum output power if and only if
`w = w_opt`. -/
theorem fullQCapon_global_min_eq_iff {N : ℕ} {R : Matrix (Fin N) (Fin N) ℍ}
    (hR : IsQuatHermitianPosDef R)
    {C : Matrix (Fin N) (Fin 2) ℍ} {f : Matrix (Fin 1) (Fin 2) ℍ}
    (hG_ns : (Cᴴ * R.rcInv * C).IsRcNonsingular)
    {w : Matrix (Fin N) (Fin 1) ℍ} (hw : wᴴ * C = f) :
    ((wᴴ * R * w) 0 0).re =
        (((fullQCaponOptWeight R C f)ᴴ * R * fullQCaponOptWeight R C f) 0 0).re ↔
      w = fullQCaponOptWeight R C f := by
  rw [fullQCapon_quadForm_decomp hR.hermitian hR.isRcNonsingular hG_ns hw]
  constructor
  · intro heq
    have hzero : (((w - fullQCaponOptWeight R C f)ᴴ * R *
        (w - fullQCaponOptWeight R C f)) 0 0).re = 0 := by linarith
    by_contra hne
    have hpos := hR.pos_re (sub_ne_zero.mpr hne)
    linarith
  · rintro rfl
    simp

/-- **Closed-Form Minimum Output Power**:
`w_optᴴ R w_opt = f (Cᴴ R⁻¹ C)⁻¹ fᴴ`. -/
theorem fullQCapon_min_power {N : ℕ} {R : Matrix (Fin N) (Fin N) ℍ}
    (hR : Rᴴ = R) (hR_ns : R.IsRcNonsingular)
    {C : Matrix (Fin N) (Fin 2) ℍ} {f : Matrix (Fin 1) (Fin 2) ℍ}
    (hG_ns : (Cᴴ * R.rcInv * C).IsRcNonsingular) :
    (fullQCaponOptWeight R C f)ᴴ * R * fullQCaponOptWeight R C f =
      f * (Cᴴ * R.rcInv * C).rcInv * fᴴ := by
  have hfeas := fullQCaponOptWeight_feasible hR hR_ns C f hG_ns
  calc
    (fullQCaponOptWeight R C f)ᴴ * R * fullQCaponOptWeight R C f
        = (fullQCaponOptWeight R C f)ᴴ *
            (R * R.rcInv * C * (Cᴴ * R.rcInv * C).rcInv * fᴴ) := by
          rw [fullQCaponOptWeight_def]
          simp only [Matrix.mul_assoc]
    _ = ((fullQCaponOptWeight R C f)ᴴ * C) * (Cᴴ * R.rcInv * C).rcInv * fᴴ := by
          rw [mul_rcInv_of_ns hR_ns, Matrix.one_mul]
          simp only [Matrix.mul_assoc]
    _ = f * (Cᴴ * R.rcInv * C).rcInv * fᴴ := by rw [hfeas]

end Papers.arxiv_1707_08207
