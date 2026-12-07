module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elias Zea, Marco Laudato, Joakim Andén, "A
   boostlet transform for wave-based acoustic signal processing in space-time", arXiv:2403.11362
   (v1), https://arxiv.org/abs/2403.11362, DOI: https://doi.org/10.1016/j.sigpro.2026.110528.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Dilation-Boost Matrices, Radiation Cones, and the Boostlet Group

This module formalizes the geometric and group-theoretic foundations of the 2D space-time
boostlet transform from Sections 2 and 3 of Zea, Laudato, and Andén (`arXiv:2403.11362v1`).

## Main declarations

* `Papers.arxiv_2403_11362.SpaceTime`: canonical 2D space-time and wavenumber-frequency carrier
  `EuclideanSpace ℝ (Fin 2)`.
* `Papers.arxiv_2403_11362.dilationMatrix`, `Papers.arxiv_2403_11362.boostMatrix`,
  `Papers.arxiv_2403_11362.dilationBoostMatrix`: the isotropic dilation matrix $D_a$, Lorentz
  boost matrix $B_\theta$, and combined dilation-boost matrix $M_{a,\theta} = D_a B_\theta$.
* `Papers.arxiv_2403_11362.dilationBoostCLE`: the continuous linear equivalence on `SpaceTime`
  induced by $M_{a,\theta}$ for $a \ne 0$, with self-adjointness and determinant $a^2$.
* `Papers.arxiv_2403_11362.norm_boostMatrix_mulVec_ge`: spectral lower bound
  $e^{-|\theta|}\|v\| \le \|B_\theta v\|$.
* `Papers.arxiv_2403_11362.nearFieldCone`, `Papers.arxiv_2403_11362.farFieldCone`,
  `Papers.arxiv_2403_11362.posNearFieldCone`: open near-field and far-field radiation cones
  and their invariance under $M_{a,\theta}$ for $a > 0$.
* `Papers.arxiv_2403_11362.coneScale`, `Papers.arxiv_2403_11362.coneBoost`,
  `Papers.arxiv_2403_11362.coneInverse`: curvilinear scale-boost diffeomorphism between the
  positive near-field cone $\mathcal{C}_+^{\mathrm{near}}$ and $(0, \infty) \times \mathbb{R}$,
  together with dilation-boost equivariance.
* `Papers.arxiv_2403_11362.BoostletGroup`: the boostlet group $\mathbb{B} = \mathbb{R}^+ \times
  \mathbb{R} \times \mathbb{R}^2$ equipped with its `Group` instance.
* `Papers.arxiv_2403_11362.haarMeasureB`, `Papers.arxiv_2403_11362.haarMeasureB_left_invariant`:
  the left-invariant Haar measure $\mathrm{d}\mu(a,\theta,\tau) = a^{-3}\,\mathrm{d}a\,
  \mathrm{d}\theta\,\mathrm{d}\tau$ on $\mathbb{B}$.

## Source correspondence

* `manuscript.tex` (`arXiv:2403.11362v1`):
  * Definition 3.1 (lines 197–208): `dilationMatrix`, `boostMatrix`, `dilationBoostMatrix`,
    `dilationMatrix_mul_boostMatrix`, `boostMatrix_mul_dilationMatrix`
  * Lemma 3.1 (`\label{lmm:group}`, lines 262–269; Appendix A `\label{prf:group}`, lines 717–742):
    `BoostletGroup`, `BoostletGroup.instGroup`
  * Lemma 3.3 (`\label{lmm:haar}`, lines 289–296; Appendix C `\label{prf:haar}`, lines 768–795):
    `haarMeasureB`, `haarMeasureB_left_invariant`
  * Eq. (27) (`\label{eq:diffeo}`, lines 339–345) and Eqs. (43)–(44) (lines 501–510):
    `coneScale`, `coneBoost`, `coneInverse`, `coneScale_dilationBoost`, `coneBoost_dilationBoost`
  * Appendix F eigenvalue norm bound (line 908): `norm_boostMatrix_mulVec_ge`
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Real
open scoped ENNReal Matrix RealInnerProductSpace

namespace Papers.arxiv_2403_11362

/-- Canonical 2D space-time `(x, t)` and wavenumber-frequency `(k, ω)` carrier `ℝ²`. -/
abbrev SpaceTime := EuclideanSpace ℝ (Fin 2)

/-- Construct a `SpaceTime` vector from space/wavenumber coordinate `x` and time/frequency
coordinate `t`. -/
def mkST (x t : ℝ) : SpaceTime := !₂[x, t]

theorem mkST_def (x t : ℝ) : mkST x t = !₂[x, t] := rfl

@[simp, grind =]
theorem mkST_zero (x t : ℝ) : (mkST x t) 0 = x := rfl

@[simp, grind =]
theorem mkST_one (x t : ℝ) : (mkST x t) 1 = t := rfl

@[ext]
theorem spaceTime_ext {u v : SpaceTime} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i
  fin_cases i <;> assumption

theorem inner_spaceTime_eq (u v : SpaceTime) : ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

theorem norm_sq_spaceTime_eq (u : SpaceTime) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_spaceTime_eq]
  ring

/-! ### Dilation, Lorentz Boost, and Combined Matrices (Definition 3.1) -/

/-- The 2D isotropic dilation matrix $D_a = \mathrm{diag}(a, a)$. -/
def dilationMatrix (a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![a, 0; 0, a]

/-- The 2D Lorentz boost matrix $B_\theta = \begin{pmatrix} \cosh\theta & -\sinh\theta \\
-\sinh\theta & \cosh\theta \end{pmatrix}$. -/
def boostMatrix (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cosh θ, -Real.sinh θ; -Real.sinh θ, Real.cosh θ]

theorem boostMatrix_def (θ : ℝ) :
    boostMatrix θ = !![Real.cosh θ, -Real.sinh θ; -Real.sinh θ, Real.cosh θ] := rfl

/-- The combined dilation-boost matrix $M_{a,\theta} = D_a B_\theta$. -/
def dilationBoostMatrix (a θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![a * Real.cosh θ, -a * Real.sinh θ; -a * Real.sinh θ, a * Real.cosh θ]

theorem dilationBoostMatrix_def (a θ : ℝ) :
    dilationBoostMatrix a θ =
      !![a * Real.cosh θ, -a * Real.sinh θ; -a * Real.sinh θ, a * Real.cosh θ] := rfl

@[simp]
theorem dilationMatrix_one : dilationMatrix 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dilationMatrix]

theorem dilationMatrix_mul (a b : ℝ) :
    dilationMatrix a * dilationMatrix b = dilationMatrix (a * b) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dilationMatrix, Matrix.mul_apply, Fin.sum_univ_two]

@[simp]
theorem boostMatrix_zero : boostMatrix 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [boostMatrix]

theorem boostMatrix_add (θ₁ θ₂ : ℝ) :
    boostMatrix θ₁ * boostMatrix θ₂ = boostMatrix (θ₁ + θ₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [boostMatrix, Matrix.mul_apply, Fin.sum_univ_two, Real.cosh_add, Real.sinh_add] <;>
    ring

theorem dilationMatrix_mul_boostMatrix (a θ : ℝ) :
    dilationMatrix a * boostMatrix θ = dilationBoostMatrix a θ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dilationMatrix, boostMatrix, dilationBoostMatrix, Matrix.mul_apply, Fin.sum_univ_two]

theorem boostMatrix_mul_dilationMatrix (a θ : ℝ) :
    boostMatrix θ * dilationMatrix a = dilationBoostMatrix a θ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dilationMatrix, boostMatrix, dilationBoostMatrix, Matrix.mul_apply, Fin.sum_univ_two,
      mul_comm]

theorem dilationBoostMatrix_mul (a₁ θ₁ a₂ θ₂ : ℝ) :
    dilationBoostMatrix a₁ θ₁ * dilationBoostMatrix a₂ θ₂ =
      dilationBoostMatrix (a₁ * a₂) (θ₁ + θ₂) := by
  calc dilationBoostMatrix a₁ θ₁ * dilationBoostMatrix a₂ θ₂
      = (dilationMatrix a₁ * boostMatrix θ₁) * (dilationMatrix a₂ * boostMatrix θ₂) := by
          rw [← dilationMatrix_mul_boostMatrix, ← dilationMatrix_mul_boostMatrix]
    _ = dilationMatrix a₁ * (boostMatrix θ₁ * dilationMatrix a₂) * boostMatrix θ₂ := by
          simp only [Matrix.mul_assoc]
    _ = dilationMatrix a₁ * (dilationMatrix a₂ * boostMatrix θ₁) * boostMatrix θ₂ := by
          rw [boostMatrix_mul_dilationMatrix, ← dilationMatrix_mul_boostMatrix]
    _ = (dilationMatrix a₁ * dilationMatrix a₂) * (boostMatrix θ₁ * boostMatrix θ₂) := by
          simp only [Matrix.mul_assoc]
    _ = dilationMatrix (a₁ * a₂) * boostMatrix (θ₁ + θ₂) := by
          rw [dilationMatrix_mul, boostMatrix_add]
    _ = dilationBoostMatrix (a₁ * a₂) (θ₁ + θ₂) :=
          dilationMatrix_mul_boostMatrix _ _

@[simp]
theorem dilationBoostMatrix_one_zero : dilationBoostMatrix 1 0 = 1 := by
  rw [← dilationMatrix_mul_boostMatrix, dilationMatrix_one, boostMatrix_zero, mul_one]

theorem dilationBoostMatrix_mul_inv (a θ : ℝ) (ha : a ≠ 0) :
    dilationBoostMatrix a θ * dilationBoostMatrix a⁻¹ (-θ) = 1 := by
  rw [dilationBoostMatrix_mul, mul_inv_cancel₀ ha, add_neg_cancel, dilationBoostMatrix_one_zero]

theorem inv_dilationBoostMatrix_mul (a θ : ℝ) (ha : a ≠ 0) :
    dilationBoostMatrix a⁻¹ (-θ) * dilationBoostMatrix a θ = 1 := by
  rw [dilationBoostMatrix_mul, inv_mul_cancel₀ ha, neg_add_cancel, dilationBoostMatrix_one_zero]

@[simp]
theorem dilationBoostMatrix_transpose (a θ : ℝ) :
    (dilationBoostMatrix a θ)ᵀ = dilationBoostMatrix a θ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dilationBoostMatrix]

@[simp]
theorem det_boostMatrix (θ : ℝ) : (boostMatrix θ).det = 1 := by
  simp only [boostMatrix, Matrix.det_fin_two_of]
  have h := Real.cosh_sq_sub_sinh_sq θ
  linarith

@[simp]
theorem det_dilationBoostMatrix (a θ : ℝ) : (dilationBoostMatrix a θ).det = a ^ 2 := by
  simp only [dilationBoostMatrix, Matrix.det_fin_two_of]
  have h := Real.cosh_sq_sub_sinh_sq θ
  calc a * Real.cosh θ * (a * Real.cosh θ) - -a * Real.sinh θ * (-a * Real.sinh θ)
      = a ^ 2 * (Real.cosh θ ^ 2 - Real.sinh θ ^ 2) := by ring
    _ = a ^ 2 * 1 := by rw [h]
    _ = a ^ 2 := mul_one _

/-- Action of a 2×2 real matrix on `SpaceTime`. -/
def matAction (M : Matrix (Fin 2) (Fin 2) ℝ) (v : SpaceTime) : SpaceTime :=
  mkST (M 0 0 * v 0 + M 0 1 * v 1) (M 1 0 * v 0 + M 1 1 * v 1)

theorem matAction_def (M : Matrix (Fin 2) (Fin 2) ℝ) (v : SpaceTime) :
    matAction M v = mkST (M 0 0 * v 0 + M 0 1 * v 1) (M 1 0 * v 0 + M 1 1 * v 1) := rfl

@[simp]
theorem matAction_zero (M : Matrix (Fin 2) (Fin 2) ℝ) (v : SpaceTime) :
    matAction M v 0 = M 0 0 * v 0 + M 0 1 * v 1 := rfl

@[simp]
theorem matAction_one (M : Matrix (Fin 2) (Fin 2) ℝ) (v : SpaceTime) :
    matAction M v 1 = M 1 0 * v 0 + M 1 1 * v 1 := rfl

theorem matAction_one_mat (v : SpaceTime) : matAction 1 v = v := by
  apply spaceTime_ext <;> simp [matAction]

theorem matAction_mul (M N : Matrix (Fin 2) (Fin 2) ℝ) (v : SpaceTime) :
    matAction (M * N) v = matAction M (matAction N v) := by
  apply spaceTime_ext <;> simp [matAction, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem inner_matAction_transpose (M : Matrix (Fin 2) (Fin 2) ℝ) (u v : SpaceTime) :
    ⟪matAction M u, v⟫ = ⟪u, matAction Mᵀ v⟫ := by
  simp only [inner_spaceTime_eq, matAction_zero, matAction_one, Matrix.transpose_apply]
  ring

/-- Linear map on `SpaceTime` induced by `dilationBoostMatrix a θ`. -/
def dilationBoostLinear (a θ : ℝ) : SpaceTime →ₗ[ℝ] SpaceTime where
  toFun := matAction (dilationBoostMatrix a θ)
  map_add' u v := by apply spaceTime_ext <;> simp [matAction] <;> ring
  map_smul' c u := by apply spaceTime_ext <;> simp [matAction] <;> ring

/-- Continuous linear equivalence on `SpaceTime` induced by $M_{a,\theta}$ for $a \ne 0$. -/
def dilationBoostCLE (a : ℝ) (ha : a ≠ 0) (θ : ℝ) : SpaceTime ≃L[ℝ] SpaceTime where
  toFun := matAction (dilationBoostMatrix a θ)
  map_add' u v := by apply spaceTime_ext <;> simp [matAction] <;> ring
  map_smul' c u := by apply spaceTime_ext <;> simp [matAction] <;> ring
  invFun := matAction (dilationBoostMatrix a⁻¹ (-θ))
  left_inv v := by
    simp only [← matAction_mul, inv_dilationBoostMatrix_mul a θ ha, matAction_one_mat]
  right_inv v := by
    simp only [← matAction_mul, dilationBoostMatrix_mul_inv a θ ha, matAction_one_mat]
  continuous_toFun := (dilationBoostLinear a θ).continuous_of_finiteDimensional
  continuous_invFun := (dilationBoostLinear a⁻¹ (-θ)).continuous_of_finiteDimensional

@[simp]
theorem dilationBoostCLE_apply (a : ℝ) (ha : a ≠ 0) (θ : ℝ) (v : SpaceTime) :
    dilationBoostCLE a ha θ v = matAction (dilationBoostMatrix a θ) v := rfl

@[simp]
theorem dilationBoostCLE_symm (a : ℝ) (ha : a ≠ 0) (θ : ℝ) :
    (dilationBoostCLE a ha θ).symm = dilationBoostCLE a⁻¹ (inv_ne_zero ha) (-θ) := by
  ext v <;> rfl

theorem dilationBoostCLE_trans (a₁ : ℝ) (ha₁ : a₁ ≠ 0) (θ₁ : ℝ)
    (a₂ : ℝ) (ha₂ : a₂ ≠ 0) (θ₂ : ℝ) (v : SpaceTime) :
    dilationBoostCLE a₁ ha₁ θ₁ (dilationBoostCLE a₂ ha₂ θ₂ v) =
      dilationBoostCLE (a₁ * a₂) (mul_ne_zero ha₁ ha₂) (θ₁ + θ₂) v := by
  simp [← matAction_mul, dilationBoostMatrix_mul]

theorem dilationBoostCLE_adjoint_eq (a : ℝ) (ha : a ≠ 0) (θ : ℝ) :
    ContinuousLinearMap.adjoint (dilationBoostCLE a ha θ : SpaceTime →L[ℝ] SpaceTime) =
      (dilationBoostCLE a ha θ : SpaceTime →L[ℝ] SpaceTime) := by
  ext v : 1
  apply ext_inner_right ℝ
  intro u
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp only [ContinuousLinearEquiv.coe_coe, dilationBoostCLE_apply]
  rw [inner_matAction_transpose, dilationBoostMatrix_transpose]

theorem det_dilationBoostCLE (a : ℝ) (ha : a ≠ 0) (θ : ℝ) :
    LinearMap.det ((dilationBoostCLE a ha θ).toLinearEquiv : SpaceTime →ₗ[ℝ] SpaceTime) =
      a ^ 2 := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b]
  have hmat : LinearMap.toMatrix b b
      ((dilationBoostCLE a ha θ).toLinearEquiv : SpaceTime →ₗ[ℝ] SpaceTime) =
      dilationBoostMatrix a θ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [b, dilationBoostCLE, matAction, dilationBoostMatrix,
        LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply]
  rw [hmat, det_dilationBoostMatrix]

/-! ### Spectral Norm Bounds for Lorentz Boosts (Appendix F) -/

/-- Exact action of $B_\theta$ in null coordinates $(v_0 + v_1, v_0 - v_1)$:
$(B_\theta v)_0 + (B_\theta v)_1 = e^{-\theta}(v_0 + v_1)$ and
$(B_\theta v)_0 - (B_\theta v)_1 = e^{\theta}(v_0 - v_1)$. -/
theorem boostMatrix_null_coords (θ : ℝ) (v : SpaceTime) :
    (matAction (boostMatrix θ) v 0 + matAction (boostMatrix θ) v 1 =
      Real.exp (-θ) * (v 0 + v 1)) ∧
    (matAction (boostMatrix θ) v 0 - matAction (boostMatrix θ) v 1 =
      Real.exp θ * (v 0 - v 1)) := by
  dsimp only [matAction_zero, matAction_one, boostMatrix, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hne : Real.exp θ ≠ 0 := Real.exp_ne_zero θ
  simp only [Real.exp_neg, Real.cosh_eq, Real.sinh_eq]
  constructor
  · field_simp [hne]
    ring
  · field_simp [hne]
    ring

/-- Spectral lower norm bound for the Lorentz boost matrix $B_\theta$:
$e^{-|\theta|} \|v\| \le \|B_\theta v\|$. -/
theorem norm_boostMatrix_mulVec_ge (θ : ℝ) (v : SpaceTime) :
    Real.exp (-|θ|) * ‖v‖ ≤ ‖matAction (boostMatrix θ) v‖ := by
  have hsq : Real.exp (-2 * |θ|) * ‖v‖ ^ 2 ≤ ‖matAction (boostMatrix θ) v‖ ^ 2 := by
    have hnull := boostMatrix_null_coords θ v
    have h1 : 2 * ‖matAction (boostMatrix θ) v‖ ^ 2 =
        Real.exp (-2 * θ) * (v 0 + v 1) ^ 2 + Real.exp (2 * θ) * (v 0 - v 1) ^ 2 := by
      have hpar : 2 * ‖matAction (boostMatrix θ) v‖ ^ 2 =
          (matAction (boostMatrix θ) v 0 + matAction (boostMatrix θ) v 1) ^ 2 +
          (matAction (boostMatrix θ) v 0 - matAction (boostMatrix θ) v 1) ^ 2 := by
        rw [norm_sq_spaceTime_eq]
        ring
      rw [hpar, hnull.1, hnull.2]
      have he1 : Real.exp (-θ) ^ 2 = Real.exp (-2 * θ) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      have he2 : Real.exp θ ^ 2 = Real.exp (2 * θ) := by
        rw [← Real.exp_nat_mul]
        simp
      calc (Real.exp (-θ) * (v 0 + v 1)) ^ 2 + (Real.exp θ * (v 0 - v 1)) ^ 2
          = Real.exp (-θ) ^ 2 * (v 0 + v 1) ^ 2 + Real.exp θ ^ 2 * (v 0 - v 1) ^ 2 := by ring
        _ = _ := by rw [he1, he2]
    have h2 : 2 * ‖v‖ ^ 2 = (v 0 + v 1) ^ 2 + (v 0 - v 1) ^ 2 := by
      rw [norm_sq_spaceTime_eq]
      ring
    have hexp1 : Real.exp (-2 * |θ|) ≤ Real.exp (-2 * θ) := by
      apply Real.exp_le_exp.mpr
      have := le_abs_self θ
      linarith
    have hexp2 : Real.exp (-2 * |θ|) ≤ Real.exp (2 * θ) := by
      apply Real.exp_le_exp.mpr
      have := neg_le_abs θ
      linarith
    have hX : 0 ≤ (v 0 + v 1) ^ 2 := sq_nonneg _
    have hY : 0 ≤ (v 0 - v 1) ^ 2 := sq_nonneg _
    have hcomb : 2 * (Real.exp (-2 * |θ|) * ‖v‖ ^ 2) ≤ 2 * ‖matAction (boostMatrix θ) v‖ ^ 2 := by
      calc 2 * (Real.exp (-2 * |θ|) * ‖v‖ ^ 2)
          = Real.exp (-2 * |θ|) * (2 * ‖v‖ ^ 2) := by ring
        _ = Real.exp (-2 * |θ|) * (v 0 + v 1) ^ 2 + Real.exp (-2 * |θ|) * (v 0 - v 1) ^ 2 := by
            rw [h2]; ring
        _ ≤ Real.exp (-2 * θ) * (v 0 + v 1) ^ 2 + Real.exp (2 * θ) * (v 0 - v 1) ^ 2 := by
            gcongr
        _ = 2 * ‖matAction (boostMatrix θ) v‖ ^ 2 := h1.symm
    linarith
  have hnonneg : 0 ≤ Real.exp (-|θ|) * ‖v‖ := by positivity
  have hsq_eq : (Real.exp (-|θ|) * ‖v‖) ^ 2 = Real.exp (-2 * |θ|) * ‖v‖ ^ 2 := by
    rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
  nlinarith [norm_nonneg (matAction (boostMatrix θ) v)]

private lemma int_sq_ge_one {k : ℤ} (hk : k ≠ 0) : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
  have h1 : (1 : ℤ) ≤ k ^ 2 := by
    rcases lt_or_gt_of_ne hk with hlt | hgt <;> nlinarith
  exact_mod_cast h1

/-- Lower bound $\|e^{|n|\delta} B_{n\delta} s\| \ge \|s\| \ge 1$ for nonzero integer lattice
vectors $s \in \mathbb{Z}^2 \setminus \{0\}$ (Appendix F, line 908). -/
theorem norm_scaled_boost_int_ge_one {δ : ℝ} (hδ : 0 ≤ δ) (n : ℤ) (s : Fin 2 → ℤ) (hs : s ≠ 0) :
    1 ≤ ‖(Real.exp (|(n : ℝ)| * δ)) •
      matAction (boostMatrix ((n : ℝ) * δ)) (mkST (s 0) (s 1))‖ := by
  let v := mkST (s 0 : ℝ) (s 1 : ℝ)
  have hge := norm_boostMatrix_mulVec_ge ((n : ℝ) * δ) v
  have hv_ge_one : 1 ≤ ‖v‖ := by
    have hsq : 1 ≤ ‖v‖ ^ 2 := by
      rw [norm_sq_spaceTime_eq]
      simp only [v, mkST_zero, mkST_one]
      have hne : s 0 ≠ 0 ∨ s 1 ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hs
        ext i
        fin_cases i <;> simp [hall]
      rcases hne with h0 | h1
      · have := int_sq_ge_one h0
        nlinarith [sq_nonneg (s 1 : ℝ)]
      · have := int_sq_ge_one h1
        nlinarith [sq_nonneg (s 0 : ℝ)]
    nlinarith [norm_nonneg v]
  have habs_le : -|(n : ℝ)| * δ ≤ -|(n : ℝ) * δ| := by
    rw [abs_mul, abs_of_nonneg hδ]
    linarith [show -|(n : ℝ)| * δ = -(|(n : ℝ)| * δ) by ring]
  have hexp_cancel : Real.exp (|(n : ℝ)| * δ) * Real.exp (-|(n : ℝ)| * δ) = 1 := by
    rw [← Real.exp_add]
    have : |(n : ℝ)| * δ + -|(n : ℝ)| * δ = 0 := by ring
    rw [this, Real.exp_zero]
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
  calc 1 ≤ ‖v‖ := hv_ge_one
    _ = Real.exp (|(n : ℝ)| * δ) * (Real.exp (-|(n : ℝ)| * δ) * ‖v‖) := by
        rw [← mul_assoc, hexp_cancel, one_mul]
    _ ≤ Real.exp (|(n : ℝ)| * δ) * (Real.exp (-|(n : ℝ) * δ|) * ‖v‖) := by
        gcongr
    _ ≤ Real.exp (|(n : ℝ)| * δ) * ‖matAction (boostMatrix ((n : ℝ) * δ)) v‖ := by
        gcongr

/-! ### Radiation Cones and Lorentz Invariance -/

/-- Open near-field radiation cone
$\mathcal{C}^{\mathrm{near}} = \{(k,\omega) : |\omega| < |k|\}$. -/
def nearFieldCone : Set SpaceTime := {ξ | |ξ 1| < |ξ 0|}

theorem nearFieldCone_def : nearFieldCone = {ξ : SpaceTime | |ξ 1| < |ξ 0|} := rfl

/-- Positive near-field cone
$\mathcal{C}_+^{\mathrm{near}} = \{(k,\omega) : 0 < k \land |\omega| < k\}$. -/
def posNearFieldCone : Set SpaceTime := {ξ | 0 < ξ 0 ∧ |ξ 1| < ξ 0}

theorem posNearFieldCone_def : posNearFieldCone = {ξ : SpaceTime | 0 < ξ 0 ∧ |ξ 1| < ξ 0} := rfl

/-- Negative near-field cone
$\mathcal{C}_-^{\mathrm{near}} = \{(k,\omega) : k < 0 \land |\omega| < -k\}$. -/
def negNearFieldCone : Set SpaceTime := {ξ | ξ 0 < 0 ∧ |ξ 1| < -ξ 0}

/-- Open far-field radiation cone $\mathcal{C}^{\mathrm{far}} = \{(k,\omega) : |k| < |\omega|\}$. -/
def farFieldCone : Set SpaceTime := {ξ | |ξ 0| < |ξ 1|}

theorem farFieldCone_def : farFieldCone = {ξ : SpaceTime | |ξ 0| < |ξ 1|} := rfl

/-- Positive far-field cone
$\mathcal{C}_+^{\mathrm{far}} = \{(k,\omega) : 0 < \omega \land |k| < \omega\}$. -/
def posFarFieldCone : Set SpaceTime := {ξ | 0 < ξ 1 ∧ |ξ 0| < ξ 1}

/-- Negative far-field cone
$\mathcal{C}_-^{\mathrm{far}} = \{(k,\omega) : \omega < 0 \land |k| < -\omega\}$. -/
def negFarFieldCone : Set SpaceTime := {ξ | ξ 1 < 0 ∧ |ξ 0| < -ξ 1}

/-- Lorentz Minkowski quadratic form $k^2 - \omega^2$ is scaled by $a^2$ under $M_{a,\theta}$. -/
theorem minkowski_sq_dilationBoost (a θ : ℝ) (ξ : SpaceTime) :
    (matAction (dilationBoostMatrix a θ) ξ 0) ^ 2 -
      (matAction (dilationBoostMatrix a θ) ξ 1) ^ 2 =
      a ^ 2 * (ξ 0 ^ 2 - ξ 1 ^ 2) := by
  dsimp only [matAction_zero, matAction_one, dilationBoostMatrix, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have h := Real.cosh_sq_sub_sinh_sq θ
  calc (a * Real.cosh θ * ξ 0 + -a * Real.sinh θ * ξ 1) ^ 2 -
        (-a * Real.sinh θ * ξ 0 + a * Real.cosh θ * ξ 1) ^ 2
      = a ^ 2 * (Real.cosh θ ^ 2 - Real.sinh θ ^ 2) * (ξ 0 ^ 2 - ξ 1 ^ 2) := by ring
    _ = a ^ 2 * 1 * (ξ 0 ^ 2 - ξ 1 ^ 2) := by rw [h]
    _ = a ^ 2 * (ξ 0 ^ 2 - ξ 1 ^ 2) := by ring

/-- Preservation of `posNearFieldCone` under $M_{a,\theta}$ for $a > 0$. -/
theorem dilationBoost_mem_posNearFieldCone {a : ℝ} (ha : 0 < a) (θ : ℝ) {ξ : SpaceTime}
    (hξ : ξ ∈ posNearFieldCone) :
    matAction (dilationBoostMatrix a θ) ξ ∈ posNearFieldCone := by
  rcases hξ with ⟨hk, hω⟩
  rw [abs_lt] at hω
  have hcosh : |Real.sinh θ| < Real.cosh θ := by
    have h1 := Real.cosh_sq_sub_sinh_sq θ
    have h2 := Real.cosh_pos θ
    rw [abs_lt]
    constructor <;> nlinarith
  rw [abs_lt] at hcosh
  have h0pos : 0 < matAction (dilationBoostMatrix a θ) ξ 0 := by
    dsimp only [matAction_zero, dilationBoostMatrix, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hp1 : 0 < (Real.cosh θ + Real.sinh θ) * (ξ 0 - ξ 1) :=
      mul_pos (by linarith) (by linarith)
    have hp2 : 0 < (Real.cosh θ - Real.sinh θ) * (ξ 0 + ξ 1) :=
      mul_pos (by linarith) (by linarith)
    have hid : a * Real.cosh θ * ξ 0 + -a * Real.sinh θ * ξ 1 =
        a * (((Real.cosh θ + Real.sinh θ) * (ξ 0 - ξ 1) +
          (Real.cosh θ - Real.sinh θ) * (ξ 0 + ξ 1)) / 2) := by ring
    rw [hid]
    exact mul_pos ha (by linarith)
  have hmink : 0 < (matAction (dilationBoostMatrix a θ) ξ 0) ^ 2 -
      (matAction (dilationBoostMatrix a θ) ξ 1) ^ 2 := by
    rw [minkowski_sq_dilationBoost]
    have : 0 < ξ 0 ^ 2 - ξ 1 ^ 2 := by nlinarith
    positivity
  refine ⟨h0pos, ?_⟩
  rw [abs_lt]
  constructor <;> nlinarith

/-- Preservation of `nearFieldCone` under $M_{a,\theta}$ for $a \ne 0$. -/
theorem dilationBoost_mem_nearFieldCone {a : ℝ} (ha : a ≠ 0) (θ : ℝ) {ξ : SpaceTime}
    (hξ : ξ ∈ nearFieldCone) :
    matAction (dilationBoostMatrix a θ) ξ ∈ nearFieldCone := by
  have h1 : ξ 1 ^ 2 < ξ 0 ^ 2 := sq_lt_sq.mpr hξ
  have h2 : (matAction (dilationBoostMatrix a θ) ξ 1) ^ 2 <
      (matAction (dilationBoostMatrix a θ) ξ 0) ^ 2 := by
    have hm := minkowski_sq_dilationBoost a θ ξ
    have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
    nlinarith
  exact sq_lt_sq.mp h2

/-- Preservation of `farFieldCone` under $M_{a,\theta}$ for $a \ne 0$. -/
theorem dilationBoost_mem_farFieldCone {a : ℝ} (ha : a ≠ 0) (θ : ℝ) {ξ : SpaceTime}
    (hξ : ξ ∈ farFieldCone) :
    matAction (dilationBoostMatrix a θ) ξ ∈ farFieldCone := by
  have h1 : ξ 0 ^ 2 < ξ 1 ^ 2 := sq_lt_sq.mpr hξ
  have h2 : (matAction (dilationBoostMatrix a θ) ξ 0) ^ 2 <
      (matAction (dilationBoostMatrix a θ) ξ 1) ^ 2 := by
    have hm := minkowski_sq_dilationBoost a θ ξ
    have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
    nlinarith
  exact sq_lt_sq.mp h2

/-! ### Scale-Boost Curvilinear Coordinates (Eq. 25 and Eq. 33–34) -/

/-- Scale coordinate $a(k,\omega) = \sqrt{k^2 - \omega^2}$ on the near-field cone (Eq. 25). -/
def coneScale (ξ : SpaceTime) : ℝ := Real.sqrt (ξ 0 ^ 2 - ξ 1 ^ 2)

/-- Boost coordinate $\theta(k,\omega) = \mathrm{atanh}(\omega/k)$ on the near-field cone
(Eq. 25). -/
def coneBoost (ξ : SpaceTime) : ℝ := Real.artanh (ξ 1 / ξ 0)

theorem coneBoost_def (ξ : SpaceTime) : coneBoost ξ = Real.artanh (ξ 1 / ξ 0) := rfl

/-- Inverse parametrization $(a,\theta) \mapsto (a \cosh\theta, a \sinh\theta)$ of
$\mathcal{C}_+^{\mathrm{near}}$. -/
def coneInverse (p : ℝ × ℝ) : SpaceTime :=
  mkST (p.1 * Real.cosh p.2) (p.1 * Real.sinh p.2)

theorem coneInverse_def (p : ℝ × ℝ) :
    coneInverse p = mkST (p.1 * Real.cosh p.2) (p.1 * Real.sinh p.2) := rfl

theorem coneInverse_mem_posNearFieldCone {a : ℝ} (ha : 0 < a) (θ : ℝ) :
    coneInverse (a, θ) ∈ posNearFieldCone := by
  have hcosh : |Real.sinh θ| < Real.cosh θ := by
    have h1 := Real.cosh_sq_sub_sinh_sq θ
    have h2 := Real.cosh_pos θ
    rw [abs_lt]
    constructor <;> nlinarith
  refine ⟨mul_pos ha (Real.cosh_pos θ), ?_⟩
  simp only [coneInverse, mkST_zero, mkST_one, abs_mul, abs_of_pos ha]
  exact mul_lt_mul_of_pos_left hcosh ha

theorem coneScale_coneInverse {a : ℝ} (ha : 0 < a) (θ : ℝ) :
    coneScale (coneInverse (a, θ)) = a := by
  simp only [coneScale, coneInverse, mkST_zero, mkST_one]
  have h := Real.cosh_sq_sub_sinh_sq θ
  calc Real.sqrt ((a * Real.cosh θ) ^ 2 - (a * Real.sinh θ) ^ 2)
      = Real.sqrt (a ^ 2 * (Real.cosh θ ^ 2 - Real.sinh θ ^ 2)) := by ring_nf
    _ = Real.sqrt (a ^ 2) := by rw [h, mul_one]
    _ = a := Real.sqrt_sq ha.le

theorem coneBoost_coneInverse {a : ℝ} (ha : 0 < a) (θ : ℝ) :
    coneBoost (coneInverse (a, θ)) = θ := by
  simp only [coneBoost, coneInverse, mkST_zero, mkST_one]
  rw [mul_div_mul_left _ _ ha.ne', ← Real.tanh_eq_sinh_div_cosh]
  exact Real.artanh_tanh θ

theorem coneInverse_coneScale_coneBoost {ξ : SpaceTime} (hξ : ξ ∈ posNearFieldCone) :
    coneInverse (coneScale ξ, coneBoost ξ) = ξ := by
  rcases hξ with ⟨hk, hω⟩
  have hdiv_lt : |ξ 1 / ξ 0| < 1 := by
    rw [abs_div, abs_of_pos hk, div_lt_one hk]
    exact hω
  rw [abs_lt] at hdiv_lt
  have hmem : ξ 1 / ξ 0 ∈ Set.Ioo (-1 : ℝ) 1 := ⟨hdiv_lt.1, hdiv_lt.2⟩
  have hsub : 0 < 1 - (ξ 1 / ξ 0) ^ 2 := by nlinarith
  have hcosh : Real.cosh (Real.artanh (ξ 1 / ξ 0)) =
      (Real.sqrt (1 - (ξ 1 / ξ 0) ^ 2))⁻¹ := by
    rw [Real.cosh_artanh hmem, one_div]
  have hsinh : Real.sinh (Real.artanh (ξ 1 / ξ 0)) =
      (ξ 1 / ξ 0) * (Real.sqrt (1 - (ξ 1 / ξ 0) ^ 2))⁻¹ := by
    rw [Real.sinh_artanh hmem, div_eq_mul_inv]
  have hscale : coneScale ξ = ξ 0 * Real.sqrt (1 - (ξ 1 / ξ 0) ^ 2) := by
    have hinner : ξ 0 ^ 2 - ξ 1 ^ 2 = ξ 0 ^ 2 * (1 - (ξ 1 / ξ 0) ^ 2) := by
      field_simp
    rw [coneScale, hinner, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hk.le]
  apply spaceTime_ext
  · simp only [coneInverse, coneBoost, mkST_zero, hscale, hcosh]
    have hsq_ne : Real.sqrt (1 - (ξ 1 / ξ 0) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hsub).ne'
    calc ξ 0 * Real.sqrt (1 - (ξ 1 / ξ 0) ^ 2) * (Real.sqrt (1 - (ξ 1 / ξ 0) ^ 2))⁻¹
        = ξ 0 * (Real.sqrt (1 - (ξ 1 / ξ 0) ^ 2) * (Real.sqrt (1 - (ξ 1 / ξ 0) ^ 2))⁻¹) := by
          ring
      _ = ξ 0 * 1 := by rw [mul_inv_cancel₀ hsq_ne]
      _ = ξ 0 := mul_one _
  · simp only [coneInverse, coneBoost, mkST_one, hscale, hsinh]
    have hsq_ne : Real.sqrt (1 - (ξ 1 / ξ 0) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hsub).ne'
    calc ξ 0 * Real.sqrt (1 - (ξ 1 / ξ 0) ^ 2) *
          (ξ 1 / ξ 0 * (Real.sqrt (1 - (ξ 1 / ξ 0) ^ 2))⁻¹)
        = (ξ 0 * (ξ 1 / ξ 0)) *
            (Real.sqrt (1 - (ξ 1 / ξ 0) ^ 2) * (Real.sqrt (1 - (ξ 1 / ξ 0) ^ 2))⁻¹) := by ring
      _ = ξ 1 * 1 := by rw [mul_div_cancel₀ _ hk.ne', mul_inv_cancel₀ hsq_ne]
      _ = ξ 1 := mul_one _

/-- Equivariance of `coneScale` under dilation-boosts (Eq. 33, line 503). -/
theorem coneScale_dilationBoost {a' : ℝ} (ha' : 0 < a') (θ' : ℝ) (ξ : SpaceTime) :
    coneScale (matAction (dilationBoostMatrix a' θ') ξ) = a' * coneScale ξ := by
  simp only [coneScale, minkowski_sq_dilationBoost]
  rw [Real.sqrt_mul (sq_nonneg a'), Real.sqrt_sq ha'.le]

/-- Equivariance of `coneBoost` under dilation-boosts (Eq. 33, line 504):
$\theta(D_{a'} B_{\theta'} (k,\omega)^\top) = \theta(k,\omega) - \theta'$. -/
theorem coneBoost_dilationBoost {a' : ℝ} (ha' : 0 < a') (θ' : ℝ) {ξ : SpaceTime}
    (hξ : ξ ∈ posNearFieldCone) :
    coneBoost (matAction (dilationBoostMatrix a' θ') ξ) = coneBoost ξ - θ' := by
  have heq : matAction (dilationBoostMatrix a' θ') ξ =
      coneInverse (a' * coneScale ξ, coneBoost ξ - θ') := by
    nth_rewrite 1 [← coneInverse_coneScale_coneBoost hξ]
    apply spaceTime_ext <;>
      simp only [coneInverse, matAction_zero, matAction_one, dilationBoostMatrix,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        mkST_zero, mkST_one, Real.cosh_sub, Real.sinh_sub] <;>
      ring
  have hpos : 0 < a' * coneScale ξ := by
    rcases hξ with ⟨hk, hω⟩
    rw [abs_lt] at hω
    exact mul_pos ha' (Real.sqrt_pos.mpr (by nlinarith))
  rw [heq]
  exact coneBoost_coneInverse hpos (coneBoost ξ - θ')

/-! ### The Boostlet Group $\mathbb{B}$ (Lemma 3.1) -/

/-- The boostlet group $\mathbb{B} = \mathbb{R}^+ \times \mathbb{R} \times \mathbb{R}^2$
(Definition 3.3 and Lemma 3.1). -/
@[ext]
structure BoostletGroup where
  /-- Isotropic dilation scale $a \in \mathbb{R}^+$. -/
  a : ℝ
  /-- Positivity of the dilation scale $a > 0$. -/
  ha : 0 < a
  /-- Lorentz boost parameter $\theta \in \mathbb{R}$. -/
  θ : ℝ
  /-- Space-time translation vector $\tau = (\tau_x, \tau_t)^\top \in \mathbb{R}^2$. -/
  τ : SpaceTime

namespace BoostletGroup

/-- Group structure on the boostlet group $\mathbb{B}$ (Lemma 3.1, `\label{lmm:group}`):
$(a,\theta,\tau) \cdot (a',\theta',\tau') = (a a', \theta + \theta', \tau + B_\theta D_a \tau')$. -/
instance instGroup : Group BoostletGroup where
  mul g₁ g₂ :=
    { a := g₁.a * g₂.a
      ha := mul_pos g₁.ha g₂.ha
      θ := g₁.θ + g₂.θ
      τ := g₁.τ + dilationBoostCLE g₁.a g₁.ha.ne' g₁.θ g₂.τ }
  one :=
    { a := 1
      ha := zero_lt_one
      θ := 0
      τ := 0 }
  inv g :=
    { a := g.a⁻¹
      ha := inv_pos.mpr g.ha
      θ := -g.θ
      τ := -(dilationBoostCLE g.a⁻¹ (inv_ne_zero g.ha.ne') (-g.θ) g.τ) }
  mul_assoc g₁ g₂ g₃ := by
    refine BoostletGroup.ext (mul_assoc g₁.a g₂.a g₃.a) (add_assoc g₁.θ g₂.θ g₃.θ) ?_
    change g₁.τ + dilationBoostCLE g₁.a g₁.ha.ne' g₁.θ g₂.τ +
        dilationBoostCLE (g₁.a * g₂.a) (mul_ne_zero g₁.ha.ne' g₂.ha.ne') (g₁.θ + g₂.θ) g₃.τ =
      g₁.τ + dilationBoostCLE g₁.a g₁.ha.ne' g₁.θ
        (g₂.τ + dilationBoostCLE g₂.a g₂.ha.ne' g₂.θ g₃.τ)
    rw [map_add, ← add_assoc, ← dilationBoostCLE_trans]
  one_mul g := by
    refine BoostletGroup.ext (one_mul g.a) (zero_add g.θ) ?_
    change 0 + dilationBoostCLE 1 one_ne_zero 0 g.τ = g.τ
    rw [zero_add, dilationBoostCLE_apply, dilationBoostMatrix_one_zero, matAction_one_mat]
  mul_one g := by
    refine BoostletGroup.ext (mul_one g.a) (add_zero g.θ) ?_
    change g.τ + dilationBoostCLE g.a g.ha.ne' g.θ 0 = g.τ
    rw [map_zero, add_zero]
  inv_mul_cancel g := by
    refine BoostletGroup.ext (inv_mul_cancel₀ g.ha.ne') (neg_add_cancel g.θ) ?_
    change -(dilationBoostCLE g.a⁻¹ (inv_ne_zero g.ha.ne') (-g.θ) g.τ) +
        dilationBoostCLE g.a⁻¹ (inv_ne_zero g.ha.ne') (-g.θ) g.τ = 0
    exact neg_add_cancel _

@[simp]
theorem one_a : (1 : BoostletGroup).a = 1 := rfl

@[simp]
theorem one_θ : (1 : BoostletGroup).θ = 0 := rfl

@[simp]
theorem one_τ : (1 : BoostletGroup).τ = 0 := rfl

@[simp]
theorem mul_a (g₁ g₂ : BoostletGroup) : (g₁ * g₂).a = g₁.a * g₂.a := rfl

@[simp]
theorem mul_θ (g₁ g₂ : BoostletGroup) : (g₁ * g₂).θ = g₁.θ + g₂.θ := rfl

@[simp]
theorem mul_τ (g₁ g₂ : BoostletGroup) :
    (g₁ * g₂).τ = g₁.τ + dilationBoostCLE g₁.a g₁.ha.ne' g₁.θ g₂.τ := rfl

@[simp]
theorem inv_a (g : BoostletGroup) : g⁻¹.a = g.a⁻¹ := rfl

@[simp]
theorem inv_θ (g : BoostletGroup) : g⁻¹.θ = -g.θ := rfl

@[simp]
theorem inv_τ (g : BoostletGroup) :
    g⁻¹.τ = -(dilationBoostCLE g.a⁻¹ (inv_ne_zero g.ha.ne') (-g.θ) g.τ) := rfl

end BoostletGroup

/-! ### Left-Invariant Haar Measure on $\mathbb{B}$ (Lemma 3.3) -/

/-- Left-invariant Haar measure
$\mathrm{d}\mu(a,\theta,\tau) = a^{-3}\,\mathrm{d}a\,\mathrm{d}\theta\,\mathrm{d}\tau$
on the parameter manifold $\mathbb{R} \times \mathbb{R} \times \text{SpaceTime}$ restricted to
$a > 0$ (Lemma 3.3, `\label{lmm:haar}`). -/
def haarMeasureB : Measure (ℝ × ℝ × SpaceTime) :=
  ((volume.restrict (Ioi (0 : ℝ))).withDensity (fun a ↦ ENNReal.ofReal (a ^ (-3 : ℝ)))).prod
    (volume.prod volume)

/-- Left translation by $g' = (a', \theta', \tau') \in \mathbb{B}$ on
$\mathbb{R} \times \mathbb{R} \times \text{SpaceTime}$. -/
def leftMulB (g' : BoostletGroup) (p : ℝ × ℝ × SpaceTime) : ℝ × ℝ × SpaceTime :=
  (g'.a * p.1, g'.θ + p.2.1, g'.τ + dilationBoostCLE g'.a g'.ha.ne' g'.θ p.2.2)

/-- **Left-invariance of the Haar measure on $\mathbb{B}$** (Lemma 3.3, `\label{lmm:haar}`):
for every $g' \in \mathbb{B}$ and nonnegative measurable $F$,
$\int F(g' \cdot p)\,\mathrm{d}\mu(p) = \int F(p)\,\mathrm{d}\mu(p)$. -/
theorem haarMeasureB_left_invariant (g' : BoostletGroup)
    {F : ℝ × ℝ × SpaceTime → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p, F (leftMulB g' p) ∂haarMeasureB = ∫⁻ p, F p ∂haarMeasureB := by
  have h1 : ∀ a : ℝ,
      ∫⁻ p2 : ℝ × SpaceTime, F (g'.a * a, g'.θ + p2.1,
        g'.τ + dilationBoostCLE g'.a g'.ha.ne' g'.θ p2.2) ∂(volume.prod volume) =
      ENNReal.ofReal ((g'.a) ^ (-2 : ℝ)) *
        ∫⁻ p2 : ℝ × SpaceTime, F (g'.a * a, p2.1, p2.2) ∂(volume.prod volume) := by
    intro a
    rw [lintegral_prod (fun p2 : ℝ × SpaceTime ↦
          F (g'.a * a, g'.θ + p2.1, g'.τ + dilationBoostCLE g'.a g'.ha.ne' g'.θ p2.2))
        (hF.comp (by fun_prop)).aemeasurable,
      lintegral_prod (fun p2 : ℝ × SpaceTime ↦ F (g'.a * a, p2.1, p2.2))
        (hF.comp (by fun_prop)).aemeasurable]
    have htau : ∀ θ : ℝ,
        ∫⁻ τ : SpaceTime, F (g'.a * a, g'.θ + θ,
          g'.τ + dilationBoostCLE g'.a g'.ha.ne' g'.θ τ) ∂volume =
        ENNReal.ofReal ((g'.a) ^ (-2 : ℝ)) *
          ∫⁻ τ : SpaceTime, F (g'.a * a, g'.θ + θ, τ) ∂volume := by
      intro θ
      let e := dilationBoostCLE g'.a g'.ha.ne' g'.θ
      have hdet : LinearMap.det (e.toLinearEquiv : SpaceTime →ₗ[ℝ] SpaceTime) = g'.a ^ 2 :=
        det_dilationBoostCLE g'.a g'.ha.ne' g'.θ
      have hdet_ne : LinearMap.det (e.toLinearEquiv : SpaceTime →ₗ[ℝ] SpaceTime) ≠ 0 := by
        rw [hdet]
        exact pow_ne_zero 2 g'.ha.ne'
      have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure SpaceTime)
        hdet_ne
      simp only [LinearEquiv.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv] at hmap
      have hemb : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
      calc ∫⁻ τ : SpaceTime, F (g'.a * a, g'.θ + θ, g'.τ + e τ) ∂volume
          = ∫⁻ y : SpaceTime, F (g'.a * a, g'.θ + θ, g'.τ + y) ∂(Measure.map e volume) := by
            rw [hemb.lintegral_map]
        _ = ENNReal.ofReal |(LinearMap.det (e.toLinearEquiv : SpaceTime →ₗ[ℝ] SpaceTime))⁻¹| *
              ∫⁻ y : SpaceTime, F (g'.a * a, g'.θ + θ, g'.τ + y) ∂volume := by
            rw [hmap, lintegral_smul_measure, smul_eq_mul]
        _ = ENNReal.ofReal ((g'.a) ^ (-2 : ℝ)) *
              ∫⁻ y : SpaceTime, F (g'.a * a, g'.θ + θ, y) ∂volume := by
            rw [lintegral_add_left_eq_self (fun y ↦ F (g'.a * a, g'.θ + θ, y)) g'.τ, hdet,
              abs_inv, abs_of_pos (sq_pos_of_pos g'.ha), ← Real.rpow_natCast,
              ← Real.rpow_neg g'.ha.le]
            norm_num
    have htau_meas : Measurable (fun θ : ℝ ↦
        ∫⁻ τ : SpaceTime, F (g'.a * a, g'.θ + θ, τ) ∂volume) :=
      Measurable.lintegral_prod_right (hF.comp (by fun_prop))
    simp_rw [htau, lintegral_const_mul _ htau_meas]
    rw [lintegral_add_left_eq_self
      (fun θ ↦ ∫⁻ τ : SpaceTime, F (g'.a * a, θ, τ) ∂volume) g'.θ]
  have hleft_meas : Measurable (leftMulB g') := by
    unfold leftMulB
    fun_prop
  rw [haarMeasureB, lintegral_prod (fun p ↦ F (leftMulB g' p))
      (hF.comp hleft_meas).aemeasurable,
    lintegral_prod F hF.aemeasurable]
  simp_rw [leftMulB, h1]
  have hm1 : Measurable (fun a : ℝ ↦ ENNReal.ofReal (g'.a ^ (-2 : ℝ)) *
      ∫⁻ p2 : ℝ × SpaceTime, F (g'.a * a, p2.1, p2.2) ∂(volume.prod volume)) :=
    (Measurable.lintegral_prod_right (f := fun a (p2 : ℝ × SpaceTime) ↦
      F (g'.a * a, p2.1, p2.2)) (hF.comp (by fun_prop))).const_mul _
  have hm2 : Measurable (fun x : ℝ ↦ ∫⁻ y : ℝ × SpaceTime, F (x, y) ∂(volume.prod volume)) :=
    Measurable.lintegral_prod_right (f := fun x (y : ℝ × SpaceTime) ↦ F (x, y)) hF
  rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hm1,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hm2]
  dsimp only [Pi.mul_apply]
  let φ : ℝ → ℝ≥0∞ := fun u ↦
    ENNReal.ofReal (u ^ (-3 : ℝ)) *
      ∫⁻ p2 : ℝ × SpaceTime, F (u, p2.1, p2.2) ∂(volume.prod volume)
  have hφ : Measurable φ :=
    (by fun_prop : Measurable fun u : ℝ ↦ ENNReal.ofReal (u ^ (-3 : ℝ))).mul hm2
  have hcomp : ∫⁻ u : ℝ in Ioi (0 : ℝ), φ u =
      ENNReal.ofReal g'.a * ∫⁻ a : ℝ in Ioi (0 : ℝ), φ (g'.a * a) := by
    let hm : ℝ ≃ᵐ ℝ := (Homeomorph.mulLeft₀ g'.a g'.ha.ne').toMeasurableEquiv
    have hpre : hm ⁻¹' (Ioi (0 : ℝ)) = Ioi (0 : ℝ) := by
      ext x
      simp [hm, mul_pos_iff_of_pos_left g'.ha]
    have hmap : Measure.map hm volume = ENNReal.ofReal g'.a⁻¹ • volume := by
      change Measure.map (fun x : ℝ ↦ g'.a * x) volume = _
      rw [Real.map_volume_mul_left g'.ha.ne', abs_of_pos (inv_pos.mpr g'.ha)]
    have hmap_res : Measure.map hm (volume.restrict (Ioi (0 : ℝ))) =
        ENNReal.ofReal g'.a⁻¹ • (volume.restrict (Ioi (0 : ℝ))) := by
      calc Measure.map hm (volume.restrict (Ioi (0 : ℝ)))
          = Measure.map hm (volume.restrict (hm ⁻¹' Ioi (0 : ℝ))) := by rw [hpre]
        _ = (Measure.map hm volume).restrict (Ioi (0 : ℝ)) :=
            (hm.measurableEmbedding.restrict_map volume (Ioi (0 : ℝ))).symm
        _ = ENNReal.ofReal g'.a⁻¹ • (volume.restrict (Ioi (0 : ℝ))) := by
            rw [hmap, Measure.restrict_smul]
    calc ∫⁻ u : ℝ in Ioi (0 : ℝ), φ u
        = ENNReal.ofReal g'.a *
            ∫⁻ u : ℝ in Ioi (0 : ℝ), φ u ∂(ENNReal.ofReal g'.a⁻¹ • volume) := by
          rw [Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
            ← ENNReal.ofReal_mul g'.ha.le, mul_inv_cancel₀ g'.ha.ne', ENNReal.ofReal_one,
            one_mul]
      _ = ENNReal.ofReal g'.a * ∫⁻ a : ℝ in Ioi (0 : ℝ), φ (hm a) ∂volume := by
          rw [Measure.restrict_smul, ← hmap_res, hm.measurableEmbedding.lintegral_map]
      _ = ENNReal.ofReal g'.a * ∫⁻ a : ℝ in Ioi (0 : ℝ), φ (g'.a * a) := rfl
  change ∫⁻ a : ℝ in Ioi (0 : ℝ),
      ENNReal.ofReal (a ^ (-3 : ℝ)) *
        (ENNReal.ofReal (g'.a ^ (-2 : ℝ)) *
          ∫⁻ p2 : ℝ × SpaceTime, F (g'.a * a, p2.1, p2.2) ∂(volume.prod volume)) =
    ∫⁻ u : ℝ in Ioi (0 : ℝ), φ u
  have hφ_mul : Measurable (fun a : ℝ ↦ φ (g'.a * a)) := hφ.comp (measurable_const_mul g'.a)
  rw [hcomp, ← lintegral_const_mul _ hφ_mul]
  refine setLIntegral_congr_fun measurableSet_Ioi (fun a (ha : 0 < a) ↦ ?_)
  simp only [φ]
  have hp1 : (g'.a * a) ^ (-3 : ℝ) = g'.a ^ (-3 : ℝ) * a ^ (-3 : ℝ) :=
    Real.mul_rpow g'.ha.le ha.le
  have hp2 : g'.a * (g'.a ^ (-3 : ℝ) * g'.a ^ (-2 : ℝ)) = g'.a ^ (-4 : ℝ) := by
    calc g'.a * (g'.a ^ (-3 : ℝ) * g'.a ^ (-2 : ℝ))
        = g'.a ^ (1 : ℝ) * (g'.a ^ (-3 : ℝ) * g'.a ^ (-2 : ℝ)) := by rw [Real.rpow_one]
      _ = g'.a ^ (1 + (-3 : ℝ)) * g'.a ^ (-2 : ℝ) := by
          rw [← mul_assoc, ← Real.rpow_add g'.ha]
      _ = g'.a ^ (1 + (-3 : ℝ) + (-2 : ℝ)) := by rw [← Real.rpow_add g'.ha]
      _ = g'.a ^ (-4 : ℝ) := by norm_num
  have hp3 : g'.a * g'.a ^ (-3 : ℝ) = g'.a ^ (-2 : ℝ) := by
    calc g'.a * g'.a ^ (-3 : ℝ)
        = g'.a ^ (1 : ℝ) * g'.a ^ (-3 : ℝ) := by rw [Real.rpow_one]
      _ = g'.a ^ (1 + (-3 : ℝ)) := by rw [← Real.rpow_add g'.ha]
      _ = g'.a ^ (-2 : ℝ) := by norm_num
  rw [hp1, ← mul_assoc, ← mul_assoc,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg ha.le _),
    ← ENNReal.ofReal_mul g'.ha.le]
  congr 2
  calc a ^ (-3 : ℝ) * g'.a ^ (-2 : ℝ)
      = (g'.a * g'.a ^ (-3 : ℝ)) * a ^ (-3 : ℝ) := by rw [hp3, mul_comm]
    _ = g'.a * (g'.a ^ (-3 : ℝ) * a ^ (-3 : ℝ)) := by rw [mul_assoc]

end Papers.arxiv_2403_11362
