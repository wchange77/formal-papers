module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shingyu Leung, Wai Ming Chau, Young Kyu
   Lee, "SLERP-TVDRK (STVDRK) Methods for Ordinary Differential Equations on Spheres",
   arXiv:2410.10420, https://arxiv.org/abs/2410.10420, DOI:
   https://doi.org/10.1007/s10915-024-02702-2. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2410_10420.SphereExpAndSlerp

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Linear, Nonlinear, and A-Stability Analysis for SLERP-TVDRK Methods on `S²`

Formalization of the linear and nonlinear stability theory, real A-stability intervals, benchmark
diagonal matrix analysis, and two source discrepancy disproofs with sharp repairs under standard
Lean
axioms:

1. **Linear Model ODE on `S²`**: characterization of tangential linear fields by skew-symmetry
   `Mᵀ = -M`, explicit rigid-body rotation normal form `skewNormalForm`, orthogonal normal form
   reduction for every `3 × 3` skew-symmetric matrix, and distance preservation showing that no
   equilibrium on `S²` is asymptotically attractive.
2. **Nonlinear Projected Model ODE**: derivation of `q' = M q - ⟪q, M q⟫ q` from `p' = M p` via
   `sphereProj`, tangency and eigenvector equilibria, exact Fréchet derivative
   `Dg(q) = M - (qᵀ M q) I - q qᵀ (M + Mᵀ)`, disproof of the paper's Jacobian formula for
   non-symmetric `M` with exact agreement when `Mᵀ = M`, and diagonal-matrix Jacobian eigenvalues.
3. **A-Stability Intervals and Benchmark Matrix**: exact real stability intervals for `stabPoly1`,
   `stabPoly2`, and `stabPoly3` (including existence, uniqueness, and rational bounds
   `-2.513 < muStar < -2.512` for the cubic lower root), equilibria and tangent eigenvalues of the
   benchmark diagonal matrix `diag(1/2, -1/2, -1/2)`, disproof of the claimed dual multiplicity-2
   eigenvalue statement, and numerical threshold verifications at `h = 1.99, 2.01, 2.51, 2.52`.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2410_10420`:

* `inner_toEuclideanLin_eq_zero_on_sphere_iff_skew`, `skewNormalForm`, `skewNormalFlow`,
  `exists_orthogonal_normalForm_of_skew`, `dist_const_of_skew_ode`,
  `not_attractive_equilibrium_of_skew`: linear skew-symmetric ODEs on `S²`.
* `projLinearField`, `hasDerivAt_sphereProj_of_linear_ode`, `inner_projLinearField_eq_zero`,
  `projLinearField_eq_zero_of_eigenvector`, `projLinearFieldJacobianMat`,
  `hasFDerivAt_projLinearField`, `jacobian_projLinearField_paper_formula_false`,
  `projLinearFieldPaperJacobianMat_eq_of_isSymm`, `projLinearFieldJacobianMat_diagonal_apply`:
  nonlinear projected ODE, exact Jacobian, erratum disproof, and symmetric/diagonal cases.
* `stabPoly1`, `stabPoly2`, `stabPoly3`, `abs_stabPoly1_le_one_iff`, `abs_stabPoly2_le_one_iff`,
  `muStar`, `muStar_bounds`, `abs_stabPoly3_le_one_iff`, `benchMatrix`,
  `benchMatrix_equilibria_and_tangent_eigenvalues`, `benchmark_eigenvalue_multiplicity_erratum`,
  `bench_threshold_fe_rk2_stable`, `bench_threshold_fe_rk2_unstable`,
  `bench_threshold_rk3_stable`, `bench_threshold_rk3_unstable`: A-stability and benchmark analysis.

## Source correspondence

* `leuchalee24_NoFormat.tex`:
  - Section 3.5: linear and nonlinear model ODEs, exact Jacobian,
    A-stability intervals, and benchmark matrix.
  - Section 4.2: benchmark matrix eigenvalue discussion and threshold step
    sizes `h = 1.99, 2.01, 2.51, 2.52`.

## Formalization Notes

1. In Section 3.5 (`leuchalee24_NoFormat.tex:609`), the Jacobian of `g(q) = M q - (qᵀ M q) q` is
   stated as `M - (qᵀ M q) I - 2 q qᵀ M`. The exact Fréchet derivative is
   `M - (qᵀ M q) I - q qᵀ (M + Mᵀ)`, which agrees with the printed formula when `M` is symmetric
   (`projLinearFieldPaperJacobianMat_eq_of_isSymm`) but disagrees for general non-symmetric `M`
   (`jacobian_projLinearField_paper_formula_false`).
2. In Section 4.2 (`leuchalee24_NoFormat.tex:782`), it is stated that for
   `M = diag(1/2, -1/2, -1/2)`, "1/2 and -1/2 each have a multiplicity of 2". In fact `1/2` has
   multiplicity `1` and `-1/2` has multiplicity `2`, and no `3 × 3` matrix can have two distinct
   eigenvalues each of multiplicity `2` (`benchmark_eigenvalue_multiplicity_erratum`).
-/

public section

namespace Papers.arxiv_2410_10420

open scoped RealInnerProductSpace Matrix
open Metric

private lemma e3_single_apply (i j : Fin 3) :
    (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) j = if j = i then 1 else 0 := by
  simp [EuclideanSpace.single]

private lemma norm_sq_e3 (v : EuclideanSpace ℝ (Fin 3)) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
  simp [sq]

private lemma norm_toLp3_eq_one (a b c : ℝ) (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) :
    ‖(WithLp.toLp 2 ![a, b, c] : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
  have hsq : ‖(WithLp.toLp 2 ![a, b, c] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
    rw [norm_sq_e3]; simpa using h
  nlinarith [norm_nonneg (WithLp.toLp 2 ![a, b, c] : EuclideanSpace ℝ (Fin 3))]

private lemma toEuclideanLin_apply_coord (M : Matrix (Fin 3) (Fin 3) ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    Matrix.toEuclideanLin M v i = (M *ᵥ v.ofLp) i := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]

private lemma toEuclideanLin_one_apply (v : EuclideanSpace ℝ (Fin 3)) :
    Matrix.toEuclideanLin (1 : Matrix (Fin 3) (Fin 3) ℝ) v = v := by
  ext i
  rw [toEuclideanLin_apply_coord, Matrix.one_mulVec]

private lemma inner_e3_eq_dot (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [mul_comm]

private lemma inner_toEuclideanLin_transpose (M : Matrix (Fin 3) (Fin 3) ℝ)
    (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, Matrix.toEuclideanLin M v⟫ = ⟪Matrix.toEuclideanLin Mᵀ u, v⟫ := by
  rw [inner_e3_eq_dot, inner_e3_eq_dot]
  simp only [toEuclideanLin_apply_coord, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    Matrix.transpose_apply]
  ring

private lemma inner_e3_single_left (i : Fin 3) (v : EuclideanSpace ℝ (Fin 3)) :
    ⟪EuclideanSpace.single i (1 : ℝ), v⟫ = v i := by
  fin_cases i <;> simp [inner_e3_eq_dot]

private lemma norm_e3_single (i : Fin 3) :
    ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
  have hsq : ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
    rw [norm_sq_e3]; fin_cases i <;> simp
  nlinarith [norm_nonneg (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 3))]

/-! ### 1. Linear Model ODE on `S²` -/

section LinearModelODE

/-- A `3 × 3` real matrix defines a tangential linear vector field on `S²` if and only if it is
skew-symmetric (`Mᵀ = -M`). -/
theorem inner_toEuclideanLin_eq_zero_on_sphere_iff_skew (M : Matrix (Fin 3) (Fin 3) ℝ) :
    (∀ p : EuclideanSpace ℝ (Fin 3), p ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
      ⟪p, Matrix.toEuclideanLin M p⟫ = 0) ↔ Mᵀ = -M := by
  constructor
  · intro htan
    have hdiag : ∀ i : Fin 3, M i i = 0 := fun i ↦ by
      have hi := htan (EuclideanSpace.single i 1)
        (mem_sphere_zero_iff_norm.2 (norm_e3_single i))
      rw [inner_e3_single_left, toEuclideanLin_apply_coord, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three] at hi
      fin_cases i <;> simpa using hi
    ext i j
    rw [Matrix.transpose_apply, Matrix.neg_apply]
    by_cases hij : i = j
    · subst hij; rw [hdiag i, neg_zero]
    · set s := (Real.sqrt 2)⁻¹ •
        ((EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) +
          EuclideanSpace.single j (1 : ℝ))
      have hs_sq : ‖s‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq]
        have horth : ⟪(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 3)),
            EuclideanSpace.single j (1 : ℝ)⟫ = 0 := by
          rw [inner_e3_single_left, e3_single_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hij)]
        have hsum : ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) +
            EuclideanSpace.single j (1 : ℝ)‖ ^ 2 = 2 := by
          rw [norm_add_sq_real, norm_e3_single, norm_e3_single, horth]; norm_num
        rw [real_inner_self_eq_norm_sq, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow,
          hsum, inv_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      have hs : s ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
        mem_sphere_zero_iff_norm.2 (by nlinarith [norm_nonneg s])
      have h0 := htan s hs
      have hlin : Matrix.toEuclideanLin M s = (Real.sqrt 2)⁻¹ •
          (Matrix.toEuclideanLin M (EuclideanSpace.single i 1) +
            Matrix.toEuclideanLin M (EuclideanSpace.single j 1)) := by
        simp [s, map_smul, map_add]
      rw [hlin, real_inner_smul_left, real_inner_smul_right] at h0
      have hpos : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ ≠ 0 := by positivity
      have hinner0 : ⟪(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) +
          EuclideanSpace.single j (1 : ℝ),
          Matrix.toEuclideanLin M (EuclideanSpace.single i 1) +
          Matrix.toEuclideanLin M (EuclideanSpace.single j 1)⟫ = 0 := by
        rcases mul_eq_zero.1 (by rwa [← mul_assoc] at h0) with h1 | h2
        · exact absurd h1 hpos
        · exact h2
      rw [inner_add_left, inner_add_right, inner_add_right] at hinner0
      have hsingle : ∀ a b : Fin 3,
          ⟪(EuclideanSpace.single a (1 : ℝ) : EuclideanSpace ℝ (Fin 3)),
            Matrix.toEuclideanLin M (EuclideanSpace.single b 1)⟫ = M a b := fun a b ↦ by
        rw [inner_e3_single_left, toEuclideanLin_apply_coord, Matrix.mulVec, dotProduct,
          Fin.sum_univ_three]
        fin_cases b <;> simp
      rw [hsingle i i, hsingle i j, hsingle j i, hsingle j j, hdiag i, hdiag j] at hinner0
      linarith
  · intro hskew p _
    have h1 := inner_toEuclideanLin_transpose M p p
    rw [hskew, map_neg, LinearMap.neg_apply, inner_neg_left, real_inner_comm] at h1
    rw [real_inner_comm]
    linarith

/-- Canonical `3 × 3` skew-symmetric rotation matrix around the first coordinate axis with angular
velocity `α`. -/
noncomputable def skewNormalForm (α : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 0, 0; 0, 0, α; 0, -α, 0]

/-- Definitional unfolding of `skewNormalForm`. -/
theorem skewNormalForm_def (α : ℝ) :
    skewNormalForm α = !![0, 0, 0; 0, 0, α; 0, -α, 0] := by rfl

/-- `skewNormalForm α` is skew-symmetric for every `α : ℝ`. -/
theorem skewNormalForm_transpose (α : ℝ) :
    (skewNormalForm α)ᵀ = -skewNormalForm α := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [skewNormalForm_def]

/-- Exact rigid-body rotation flow generated by `skewNormalForm α`. -/
noncomputable def skewNormalFlow (α : ℝ) (p : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![p 0,
    Real.cos (α * t) * p 1 + Real.sin (α * t) * p 2,
    -Real.sin (α * t) * p 1 + Real.cos (α * t) * p 2]

/-- Definitional unfolding of `skewNormalFlow`. -/
theorem skewNormalFlow_def (α : ℝ) (p : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    skewNormalFlow α p t =
      WithLp.toLp 2 ![p 0,
        Real.cos (α * t) * p 1 + Real.sin (α * t) * p 2,
        -Real.sin (α * t) * p 1 + Real.cos (α * t) * p 2] := by rfl

@[simp, grind =] theorem skewNormalFlow_zero (α : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    skewNormalFlow α p 0 = p := by
  ext i
  fin_cases i <;> simp [skewNormalFlow_def]

/-- `skewNormalFlow α p` solves the linear ODE `p'(t) = skewNormalForm α * p(t)`. -/
theorem hasDerivAt_skewNormalFlow (α : ℝ) (p : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    HasDerivAt (skewNormalFlow α p)
      (Matrix.toEuclideanLin (skewNormalForm α) (skewNormalFlow α p t)) t := by
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  let e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
  have hlin : HasDerivAt (fun s : ℝ ↦ α * s) α t := by
    simpa using (hasDerivAt_id t).const_mul α
  have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (α * s)) (-Real.sin (α * t) * α) t := hlin.cos
  have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (α * s)) (Real.cos (α * t) * α) t := hlin.sin
  have h1 := (hcos.mul_const (p 1)).add (hsin.mul_const (p 2))
  have h2 := (hsin.neg.mul_const (p 1)).add (hcos.mul_const (p 2))
  have htot := ((hasDerivAt_const t (p 0 • e₀)).add (h1.smul_const e₁)).add (h2.smul_const e₂)
  have hcongr : skewNormalFlow α p =ᶠ[nhds t]
      ((fun _ : ℝ ↦ p 0 • e₀) + (fun y ↦ ((fun y ↦ Real.cos (α * y) * p 1) +
        fun y ↦ Real.sin (α * y) * p 2) y • e₁) +
      fun y ↦ ((fun y ↦ (-fun s ↦ Real.sin (α * s)) y * p 1) +
        fun y ↦ Real.cos (α * y) * p 2) y • e₂) :=
    Filter.Eventually.of_forall fun s ↦ by
      ext i; fin_cases i <;> simp [skewNormalFlow_def, e₀, e₁, e₂]
  convert htot.congr_of_eventuallyEq hcongr using 1
  ext i; fin_cases i <;>
    simp [skewNormalForm_def, skewNormalFlow_def, e₁, e₂] <;> ring

/-- `skewNormalFlow α p` leaves the unit sphere `S²` invariant for all `t : ℝ`. -/
theorem skewNormalFlow_mem_sphere (α : ℝ) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (t : ℝ) :
    skewNormalFlow α p t ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  have hp1 : ‖p‖ = 1 := mem_sphere_zero_iff_norm.1 hp
  have hsq : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1 := by
    rw [← norm_sq_e3, hp1, one_pow]
  refine mem_sphere_zero_iff_norm.2 (norm_toLp3_eq_one _ _ _ ?_)
  have hcs := Real.cos_sq_add_sin_sq (α * t)
  nlinarith [sq_nonneg (p 1), sq_nonneg (p 2)]

/-- Orthogonal normal form of every `3 × 3` real skew-symmetric matrix: there exist an orthogonal
matrix `Q` (`Qᵀ * Q = 1` and `Q * Qᵀ = 1`) and `α : ℝ` such that
`Qᵀ * M * Q = skewNormalForm α`. -/
theorem exists_orthogonal_normalForm_of_skew {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : Mᵀ = -M) :
    ∃ (Q : Matrix (Fin 3) (Fin 3) ℝ) (α : ℝ),
      Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 ∧ Qᵀ * M * Q = skewNormalForm α := by
  have hM_entry : ∀ i j : Fin 3, M j i = -M i j := fun i j ↦ by
    have h := congrArg (fun A : Matrix (Fin 3) (Fin 3) ℝ ↦ A i j) hM
    simpa [Matrix.transpose_apply] using h
  have hM00 : M 0 0 = 0 := by linarith [hM_entry 0 0]
  have hM11 : M 1 1 = 0 := by linarith [hM_entry 1 1]
  have hM22 : M 2 2 = 0 := by linarith [hM_entry 2 2]
  let ω : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![M 1 2, M 2 0, M 0 1]
  have hM_cross : ∀ v : EuclideanSpace ℝ (Fin 3),
      Matrix.toEuclideanLin M v = -(ω.cross v) := fun v ↦ by
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, toEuclideanLin_apply_coord, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, PiLp.neg_apply, EuclideanSpace.cross_def, cross_apply, ω,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hM00, zero_mul, zero_add]
      rw [hM_entry 2 0]; ring
    · simp only [Fin.mk_one, Fin.isValue, toEuclideanLin_apply_coord, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, PiLp.neg_apply, EuclideanSpace.cross_def, cross_apply, ω,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hM11, zero_mul, add_zero]
      rw [hM_entry 0 1]; ring
    · simp only [Fin.reduceFinMk, Fin.isValue, toEuclideanLin_apply_coord, Matrix.mulVec,
        dotProduct, Fin.sum_univ_three, PiLp.neg_apply, EuclideanSpace.cross_def, cross_apply, ω,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hM22, zero_mul, add_zero]
      rw [hM_entry 1 2]; ring
  by_cases hω : ω = 0
  · refine ⟨1, 0, by simp, by simp, ?_⟩
    ext i j
    have hv : Matrix.toEuclideanLin M (EuclideanSpace.single j 1) = 0 := by
      rw [hM_cross, hω, EuclideanSpace.cross_def]
      ext k; fin_cases k <;> simp
    have hij := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v i) hv
    rw [toEuclideanLin_apply_coord, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at hij
    fin_cases i <;> fin_cases j <;> simpa [skewNormalForm_def] using hij
  · set e₁ : EuclideanSpace ℝ (Fin 3) := sphereProj ω with he₁_def
    have he₁_norm : ‖e₁‖ = 1 := norm_sphereProj hω
    have hω_eq : ω = ‖ω‖ • e₁ := by
      rw [he₁_def, sphereProj_def, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hω), one_smul]
    let a : EuclideanSpace ℝ (Fin 3) :=
      if e₁ 1 = 0 ∧ e₁ 2 = 0 then WithLp.toLp 2 ![0, 1, 0] else WithLp.toLp 2 ![1, 0, 0]
    let u : EuclideanSpace ℝ (Fin 3) := e₁.cross a
    have hu_ne : u ≠ 0 := by
      intro hu0
      by_cases h12 : e₁ 1 = 0 ∧ e₁ 2 = 0
      · have ha : a = WithLp.toLp 2 ![0, 1, 0] := by simp [a, h12]
        have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hu0
        simp only [u, ha, EuclideanSpace.cross_def, cross_apply, PiLp.zero_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_one, mul_zero,
          sub_zero] at h2
        have hsq : ‖e₁‖ ^ 2 = 0 := by rw [norm_sq_e3, h2, h12.1, h12.2]; norm_num
        rw [he₁_norm, one_pow] at hsq; norm_num at hsq
      · have ha : a = WithLp.toLp 2 ![1, 0, 0] := by simp [a, h12]
        have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hu0
        have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hu0
        simp only [u, ha, EuclideanSpace.cross_def, cross_apply, PiLp.zero_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_one, mul_zero,
          sub_zero, zero_sub, neg_eq_zero] at h1 h2
        exact h12 ⟨h2, h1⟩
    set e₂ : EuclideanSpace ℝ (Fin 3) := sphereProj u with he₂_def
    let e₃ : EuclideanSpace ℝ (Fin 3) := e₁.cross e₂
    have he₂_norm : ‖e₂‖ = 1 := norm_sphereProj hu_ne
    have h12 : ⟪e₁, e₂⟫ = 0 := by
      rw [he₂_def, sphereProj_def, real_inner_smul_right, EuclideanSpace.inner_self_cross, mul_zero]
    have he₃_norm : ‖e₃‖ = 1 := by
      have hsq : ‖e₃‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_cross, he₁_norm, he₂_norm, h12]; norm_num
      nlinarith [norm_nonneg e₃]
    have h13 : ⟪e₁, e₃⟫ = 0 := EuclideanSpace.inner_self_cross e₁ e₂
    have h23 : ⟪e₂, e₃⟫ = 0 := EuclideanSpace.inner_cross_self e₁ e₂
    have he₁_cross_e₃ : e₁.cross e₃ = -e₂ := by
      rw [EuclideanSpace.cross_cross_right, h12, zero_smul, zero_sub, real_inner_self_eq_norm_sq,
        he₁_norm, one_pow, one_smul]
    let B : Fin 3 → EuclideanSpace ℝ (Fin 3) := ![e₁, e₂, e₃]
    let Q : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ B j i
    have hB_inner : ∀ j k : Fin 3, ⟪B j, B k⟫ = if j = k then 1 else 0 := fun j k ↦ by
      fin_cases j <;> fin_cases k
      · simp [B, he₁_norm]
      · simp [B, h12]
      · simp [B, h13]
      · simp [B, real_inner_comm, h12]
      · simp [B, he₂_norm]
      · simp [B, h23]
      · simp [B, real_inner_comm, h13]
      · simp [B, real_inner_comm, h23]
      · simp [B, he₃_norm]
    have hQtQ : Qᵀ * Q = 1 := by
      ext j k
      rw [Matrix.mul_apply, Matrix.one_apply]
      have hsum : ∑ i : Fin 3, Qᵀ j i * Q i k = ⟪B j, B k⟫ := by
        rw [inner_e3_eq_dot, Fin.sum_univ_three]
        simp [Q]
      rw [hsum, hB_inner]
    have hQQt : Q * Qᵀ = 1 := mul_eq_one_comm.1 hQtQ
    have hMe : Matrix.toEuclideanLin M e₁ = 0 ∧
        Matrix.toEuclideanLin M e₂ = -‖ω‖ • e₃ ∧
        Matrix.toEuclideanLin M e₃ = ‖ω‖ • e₂ := by
      refine ⟨?_, ?_, ?_⟩
      · rw [hM_cross, hω_eq, EuclideanSpace.cross_smul_left, EuclideanSpace.cross_self, smul_zero,
          neg_zero]
      · rw [hM_cross]
        conv_lhs => rw [hω_eq]
        rw [EuclideanSpace.cross_smul_left, neg_smul]
      · rw [hM_cross]
        conv_lhs => rw [hω_eq]
        rw [EuclideanSpace.cross_smul_left, he₁_cross_e₃, smul_neg, neg_neg]
    refine ⟨Q, ‖ω‖, hQtQ, hQQt, ?_⟩
    ext j k
    have hentry : (Qᵀ * M * Q) j k = ⟪B j, Matrix.toEuclideanLin M (B k)⟫ := by
      rw [Matrix.mul_assoc, Matrix.mul_apply, inner_e3_eq_dot, Fin.sum_univ_three]
      simp only [Matrix.transpose_apply, Matrix.mul_apply, Q, Matrix.of_apply,
        toEuclideanLin_apply_coord, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [hentry]
    fin_cases j <;> fin_cases k <;>
      simp [B, hMe.1, hMe.2.1, hMe.2.2, skewNormalForm_def, real_inner_smul_right,
        he₂_norm, he₃_norm, h12, h13, h23, real_inner_comm]

/-- Any two solutions of a skew-symmetric linear ODE `p' = M p` maintain constant Euclidean
distance for all time. -/
theorem dist_const_of_skew_ode {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : Mᵀ = -M)
    {p q : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hp : ∀ t : ℝ, HasDerivAt p (Matrix.toEuclideanLin M (p t)) t)
    (hq : ∀ t : ℝ, HasDerivAt q (Matrix.toEuclideanLin M (q t)) t) (t : ℝ) :
    ‖p t - q t‖ = ‖p 0 - q 0‖ := by
  have hsub : ∀ s : ℝ, HasDerivAt (p - q) (Matrix.toEuclideanLin M ((p - q) s)) s := fun s ↦ by
    simpa [Pi.sub_apply, map_sub] using (hp s).sub (hq s)
  have horth : ∀ s : ℝ, ⟪Matrix.toEuclideanLin M ((p - q) s), (p - q) s⟫ = 0 := fun s ↦ by
    have h := inner_toEuclideanLin_transpose M ((p - q) s) ((p - q) s)
    rw [hM, map_neg, LinearMap.neg_apply, inner_neg_left, real_inner_comm] at h
    linarith
  exact norm_eq_norm_zero_of_hasDerivAt_inner_zero hsub horth t

/-- No equilibrium of a skew-symmetric linear ODE on `S²` is asymptotically attractive: every
trajectory starting at `p 0 ≠ pEq` remains at constant positive distance `‖p 0 - pEq‖` and cannot
converge to `pEq`. -/
theorem not_attractive_equilibrium_of_skew {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : Mᵀ = -M)
    {pEq : EuclideanSpace ℝ (Fin 3)} (heq : Matrix.toEuclideanLin M pEq = 0)
    {p : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hp : ∀ t : ℝ, HasDerivAt p (Matrix.toEuclideanLin M (p t)) t)
    (hne : p 0 ≠ pEq) :
    (∀ t : ℝ, ‖p t - pEq‖ = ‖p 0 - pEq‖) ∧
      ¬ Filter.Tendsto p Filter.atTop (nhds pEq) := by
  have hconst_ode : ∀ s : ℝ,
      HasDerivAt (fun _ : ℝ ↦ pEq) (Matrix.toEuclideanLin M pEq) s := fun s ↦ by
    rw [heq]
    exact hasDerivAt_const s pEq
  have hconst : ∀ t : ℝ, ‖p t - pEq‖ = ‖p 0 - pEq‖ := fun t ↦
    dist_const_of_skew_ode hM hp hconst_ode t
  refine ⟨hconst, fun htend ↦ ?_⟩
  have hdist : Filter.Tendsto (fun t ↦ ‖p t - pEq‖) Filter.atTop (nhds 0) := by
    simpa [dist_eq_norm] using (tendsto_iff_dist_tendsto_zero.1 htend)
  have hconst_tend : Filter.Tendsto (fun t : ℝ ↦ ‖p t - pEq‖) Filter.atTop (nhds ‖p 0 - pEq‖) :=
    tendsto_const_nhds.congr (fun t ↦ (hconst t).symm)
  have hzero : ‖p 0 - pEq‖ = 0 := tendsto_nhds_unique hconst_tend hdist
  exact hne (sub_eq_zero.1 (norm_eq_zero.1 hzero))

end LinearModelODE

/-! ### 2. Nonlinear Projected Model ODE and Jacobian Erratum -/

section NonlinearProjectedODE

/-- Tangentially projected linear vector field `g(q) = M q - ⟪q, M q⟫ q` on `ℝ³`. -/
noncomputable def projLinearField (M : Matrix (Fin 3) (Fin 3) ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  Matrix.toEuclideanLin M q - ⟪q, Matrix.toEuclideanLin M q⟫ • q

/-- Definitional unfolding of `projLinearField`. -/
theorem projLinearField_def (M : Matrix (Fin 3) (Fin 3) ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    projLinearField M q =
      Matrix.toEuclideanLin M q - ⟪q, Matrix.toEuclideanLin M q⟫ • q := by rfl

@[simp, grind =] theorem projLinearField_zero (M : Matrix (Fin 3) (Fin 3) ℝ) :
    projLinearField M 0 = 0 := by
  simp [projLinearField_def]

/-- Projection ODE derivation: if `p'(t) = M p(t)` and `p(t) ≠ 0`, then `q(t) = sphereProj (p t)`
satisfies `q'(t) = projLinearField M (q t)`. -/
theorem hasDerivAt_sphereProj_of_linear_ode {M : Matrix (Fin 3) (Fin 3) ℝ}
    {p : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hp : HasDerivAt p (Matrix.toEuclideanLin M (p t)) t) (hne : p t ≠ 0) :
    HasDerivAt (fun s ↦ sphereProj (p s)) (projLinearField M (sphereProj (p t))) t := by
  have hnt : 0 < ‖p t‖ := norm_pos_iff.2 hne
  have hsq : HasDerivAt (fun s ↦ ‖p s‖ ^ 2) (2 * ⟪p t, Matrix.toEuclideanLin M (p t)⟫) t := by
    have h := (hp.inner ℝ hp).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ (real_inner_self_eq_norm_sq (p s)).symm)
    convert h using 1
    rw [real_inner_comm (Matrix.toEuclideanLin M (p t)) (p t)]; ring
  have hnorm : HasDerivAt (fun s ↦ ‖p s‖)
      (⟪p t, Matrix.toEuclideanLin M (p t)⟫ / ‖p t‖) t := by
    have hsqrt := hsq.sqrt (pow_pos hnt 2).ne'
    have h : HasDerivAt (fun s ↦ ‖p s‖)
        (2 * ⟪p t, Matrix.toEuclideanLin M (p t)⟫ / (2 * √(‖p t‖ ^ 2))) t :=
      hsqrt.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ (Real.sqrt_sq (norm_nonneg (p s))).symm)
    convert h using 1
    rw [Real.sqrt_sq hnt.le]
    field_simp [hnt.ne']
  have hinv : HasDerivAt (fun s ↦ ‖p s‖⁻¹)
      (-(⟪p t, Matrix.toEuclideanLin M (p t)⟫ / ‖p t‖) / ‖p t‖ ^ 2) t :=
    hnorm.inv hnt.ne'
  have hsmul := hinv.smul hp
  have heq : (fun s ↦ sphereProj (p s)) = (fun s ↦ ‖p s‖⁻¹) • p :=
    funext fun s ↦ sphereProj_def (p s)
  rw [heq]
  convert hsmul using 1
  rw [projLinearField_def, sphereProj_def, map_smul, real_inner_smul_left,
    real_inner_smul_right, smul_smul, sub_eq_add_neg, ← neg_smul]
  congr 1
  congr 1
  field_simp [hnt.ne']

/-- `projLinearField M q` is tangent to `S²` at every unit vector `q`. -/
theorem inner_projLinearField_eq_zero (M : Matrix (Fin 3) (Fin 3) ℝ)
    {q : EuclideanSpace ℝ (Fin 3)} (hq : ‖q‖ = 1) :
    ⟪q, projLinearField M q⟫ = 0 := by
  rw [projLinearField_def, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    hq, one_pow, mul_one, sub_self]

/-- Every unit eigenvector `v` of `M`, together with `-v`, is an equilibrium of
`projLinearField M`. -/
theorem projLinearField_eq_zero_of_eigenvector {M : Matrix (Fin 3) (Fin 3) ℝ}
    {v : EuclideanSpace ℝ (Fin 3)} {μ : ℝ} (hv : ‖v‖ = 1)
    (heig : Matrix.toEuclideanLin M v = μ • v) :
    projLinearField M v = 0 ∧ projLinearField M (-v) = 0 := by
  have h1 : projLinearField M v = 0 := by
    rw [projLinearField_def, heig, real_inner_smul_right, real_inner_self_eq_norm_sq, hv,
      one_pow, mul_one, sub_self]
  have h2 : projLinearField M (-v) = 0 := by
    rw [projLinearField_def, map_neg, heig, inner_neg_left, inner_neg_right, neg_neg,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hv, one_pow, mul_one, smul_neg, sub_self]
  exact ⟨h1, h2⟩

/-- Exact Jacobian matrix `M - (qᵀ M q) I - q qᵀ (M + Mᵀ)` of `projLinearField M` at `q`. -/
noncomputable def projLinearFieldJacobianMat (M : Matrix (Fin 3) (Fin 3) ℝ)
    (q : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  M - ⟪q, Matrix.toEuclideanLin M q⟫ • (1 : Matrix (Fin 3) (Fin 3) ℝ) -
    Matrix.vecMulVec q.ofLp (q.ofLp ᵥ* (M + Mᵀ))

/-- Definitional unfolding of `projLinearFieldJacobianMat`. -/
theorem projLinearFieldJacobianMat_def (M : Matrix (Fin 3) (Fin 3) ℝ)
    (q : EuclideanSpace ℝ (Fin 3)) :
    projLinearFieldJacobianMat M q =
      M - ⟪q, Matrix.toEuclideanLin M q⟫ • (1 : Matrix (Fin 3) (Fin 3) ℝ) -
        Matrix.vecMulVec q.ofLp (q.ofLp ᵥ* (M + Mᵀ)) := by rfl

/-- The formula `M - (qᵀ M q) I - 2 q qᵀ M` stated in the paper for `Dg(q)`, which agrees with the
true Jacobian when `M` is symmetric but fails for general non-symmetric `M`. -/
noncomputable def projLinearFieldPaperJacobianMat (M : Matrix (Fin 3) (Fin 3) ℝ)
    (q : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  M - ⟪q, Matrix.toEuclideanLin M q⟫ • (1 : Matrix (Fin 3) (Fin 3) ℝ) -
    (2 : ℝ) • Matrix.vecMulVec q.ofLp (q.ofLp ᵥ* M)

/-- Definitional unfolding of `projLinearFieldPaperJacobianMat`. -/
theorem projLinearFieldPaperJacobianMat_def (M : Matrix (Fin 3) (Fin 3) ℝ)
    (q : EuclideanSpace ℝ (Fin 3)) :
    projLinearFieldPaperJacobianMat M q =
      M - ⟪q, Matrix.toEuclideanLin M q⟫ • (1 : Matrix (Fin 3) (Fin 3) ℝ) -
        (2 : ℝ) • Matrix.vecMulVec q.ofLp (q.ofLp ᵥ* M) := by rfl

private lemma toEuclideanLin_vecMulVec_vecMul (B : Matrix (Fin 3) (Fin 3) ℝ)
    (q h : EuclideanSpace ℝ (Fin 3)) :
    Matrix.toEuclideanLin (Matrix.vecMulVec q.ofLp (q.ofLp ᵥ* B)) h =
      ⟪q, Matrix.toEuclideanLin B h⟫ • q := by
  ext i
  rw [toEuclideanLin_apply_coord, PiLp.smul_apply, smul_eq_mul, inner_e3_eq_dot]
  simp only [Matrix.mulVec, Matrix.vecMul, Matrix.vecMulVec_apply, dotProduct, Fin.sum_univ_three,
    toEuclideanLin_apply_coord]
  ring

/-- Action of the exact Jacobian matrix `projLinearFieldJacobianMat M q` on a tangent vector `h`. -/
theorem projLinearFieldJacobianMat_apply (M : Matrix (Fin 3) (Fin 3) ℝ)
    (q h : EuclideanSpace ℝ (Fin 3)) :
    Matrix.toEuclideanLin (projLinearFieldJacobianMat M q) h =
      Matrix.toEuclideanLin M h - ⟪q, Matrix.toEuclideanLin M q⟫ • h -
        (⟪h, Matrix.toEuclideanLin M q⟫ + ⟪q, Matrix.toEuclideanLin M h⟫) • q := by
  rw [projLinearFieldJacobianMat_def, map_sub, map_sub, map_smul, LinearMap.sub_apply,
    LinearMap.sub_apply, LinearMap.smul_apply, toEuclideanLin_one_apply,
    toEuclideanLin_vecMulVec_vecMul, map_add, LinearMap.add_apply, inner_add_right,
    inner_toEuclideanLin_transpose Mᵀ q h, Matrix.transpose_transpose,
    real_inner_comm h (Matrix.toEuclideanLin M q), add_comm]

/-- Action of the paper's Jacobian matrix `projLinearFieldPaperJacobianMat M q` on a vector `h`. -/
theorem projLinearFieldPaperJacobianMat_apply (M : Matrix (Fin 3) (Fin 3) ℝ)
    (q h : EuclideanSpace ℝ (Fin 3)) :
    Matrix.toEuclideanLin (projLinearFieldPaperJacobianMat M q) h =
      Matrix.toEuclideanLin M h - ⟪q, Matrix.toEuclideanLin M q⟫ • h -
        (2 * ⟪q, Matrix.toEuclideanLin M h⟫) • q := by
  rw [projLinearFieldPaperJacobianMat_def, map_sub, map_sub, map_smul, map_smul,
    LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    toEuclideanLin_one_apply, toEuclideanLin_vecMulVec_vecMul, smul_smul]

/-- Exact Fréchet derivative of `projLinearField M` at every `q ∈ ℝ³`. -/
theorem hasFDerivAt_projLinearField (M : Matrix (Fin 3) (Fin 3) ℝ)
    (q : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (projLinearField M)
      (Matrix.toEuclideanLin (projLinearFieldJacobianMat M q)).toContinuousLinearMap q := by
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (Matrix.toEuclideanLin M).toContinuousLinearMap
  have hL : HasFDerivAt (fun x ↦ Matrix.toEuclideanLin M x) L q := L.hasFDerivAt
  have hid : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ x)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) q := hasFDerivAt_id q
  have hinner := hid.inner ℝ hL
  have hsmul := hinner.smul hid
  have hsub := hL.sub hsmul
  have heq : ((fun x ↦ Matrix.toEuclideanLin M x) -
      (fun t ↦ ⟪t, Matrix.toEuclideanLin M t⟫) • fun x : EuclideanSpace ℝ (Fin 3) ↦ x) =
      projLinearField M := funext fun x ↦ (projLinearField_def M x).symm
  rw [heq] at hsub
  convert hsub using 1
  refine ContinuousLinearMap.ext fun h ↦ ?_
  simp only [LinearMap.coe_toContinuousLinearMap', projLinearFieldJacobianMat_apply,
    FunLike.coe_sub, FunLike.coe_add, FunLike.coe_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply, L]
  module

/-- Erratum disproof: for the non-symmetric matrix `M = !![0, 1, 0; 0, 0, 0; 0, 0, 0]`, the
paper's Jacobian formula `M - (qᵀ M q) I - 2 q qᵀ M` at `q = e₀ ∈ S²` differs from the true
Fréchet derivative of `projLinearField M` (on `e₁`, the paper formula gives `-e₀` whereas the true
derivative gives `0`). -/
theorem jacobian_projLinearField_paper_formula_false :
    let M : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 0, 0, 0; 0, 0, 0]
    let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
    e₀ ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ∧
      Matrix.toEuclideanLin (projLinearFieldJacobianMat M e₀) e₁ = 0 ∧
      Matrix.toEuclideanLin (projLinearFieldPaperJacobianMat M e₀) e₁ = -e₀ ∧
      ¬ HasFDerivAt (projLinearField M)
        (Matrix.toEuclideanLin
          (projLinearFieldPaperJacobianMat M e₀)).toContinuousLinearMap e₀ := by
  intro M e₀ e₁
  have he₀ : e₀ ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    mem_sphere_zero_iff_norm.2 (norm_e3_single 0)
  have hMe₀ : Matrix.toEuclideanLin M e₀ = 0 := by
    ext i; fin_cases i <;>
      simp [M, e₀, toEuclideanLin_apply_coord, Matrix.mulVec, dotProduct]
  have hMe₁ : Matrix.toEuclideanLin M e₁ = e₀ := by
    ext i; fin_cases i <;>
      simp [M, e₀, e₁, toEuclideanLin_apply_coord, Matrix.mulVec, dotProduct]
  have htrue : Matrix.toEuclideanLin (projLinearFieldJacobianMat M e₀) e₁ = 0 := by
    rw [projLinearFieldJacobianMat_apply, hMe₀, hMe₁, inner_zero_right, inner_zero_right,
      zero_smul, sub_zero, zero_add, real_inner_self_eq_norm_sq, norm_e3_single, one_pow,
      one_smul, sub_self]
  have hpaper : Matrix.toEuclideanLin (projLinearFieldPaperJacobianMat M e₀) e₁ = -e₀ := by
    rw [projLinearFieldPaperJacobianMat_apply, hMe₀, hMe₁, inner_zero_right, zero_smul, sub_zero,
      real_inner_self_eq_norm_sq, norm_e3_single, one_pow, mul_one]
    module
  refine ⟨he₀, htrue, hpaper, fun hderiv ↦ ?_⟩
  have huniq := (hasFDerivAt_projLinearField M e₀).unique hderiv
  have hval := congrArg (fun f : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) ↦ f e₁)
    huniq
  simp only [LinearMap.coe_toContinuousLinearMap'] at hval
  rw [htrue, hpaper] at hval
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hval
  simp [e₀] at h0

/-- For symmetric matrices (`Mᵀ = M`), the paper's Jacobian formula coincides identically with the
exact Jacobian matrix `projLinearFieldJacobianMat M q`. -/
theorem projLinearFieldPaperJacobianMat_eq_of_isSymm {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : Mᵀ = M) (q : EuclideanSpace ℝ (Fin 3)) :
    projLinearFieldPaperJacobianMat M q = projLinearFieldJacobianMat M q := by
  rw [projLinearFieldPaperJacobianMat_def, projLinearFieldJacobianMat_def, hM]
  congr 1
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, Matrix.vecMul,
    dotProduct, Matrix.add_apply, Fin.sum_univ_three]
  ring

/-- For symmetric matrices (`Mᵀ = M`), `projLinearFieldPaperJacobianMat M q` is the exact Fréchet
derivative of `projLinearField M` at `q`. -/
theorem hasFDerivAt_projLinearField_of_isSymm {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : Mᵀ = M) (q : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (projLinearField M)
      (Matrix.toEuclideanLin (projLinearFieldPaperJacobianMat M q)).toContinuousLinearMap q := by
  rw [projLinearFieldPaperJacobianMat_eq_of_isSymm hM q]
  exact hasFDerivAt_projLinearField M q

/-- For a diagonal matrix `M = Matrix.diagonal d`, the exact Jacobian at basis vector `e_i` acts
on `e_j` by `(d j - d i) • e_j` for `i ≠ j` and by `(-2 * d i) • e_i` for `i = j`. -/
theorem projLinearFieldJacobianMat_diagonal_apply (d : Fin 3 → ℝ) (i j : Fin 3) :
    Matrix.toEuclideanLin
        (projLinearFieldJacobianMat (Matrix.diagonal d) (EuclideanSpace.single i 1))
        (EuclideanSpace.single j 1) =
      if i = j then (-2 * d i) • EuclideanSpace.single i 1
      else (d j - d i) • EuclideanSpace.single j 1 := by
  have hdiag : ∀ k : Fin 3,
      Matrix.toEuclideanLin (Matrix.diagonal d) (EuclideanSpace.single k 1) =
        d k • EuclideanSpace.single k 1 := fun k ↦ by
    ext m
    rw [toEuclideanLin_apply_coord, Matrix.mulVec_diagonal, PiLp.smul_apply, smul_eq_mul]
    by_cases hmk : m = k
    · subst hmk; simp
    · simp [hmk]
  rw [projLinearFieldJacobianMat_apply, hdiag i, hdiag j, real_inner_smul_right,
    real_inner_smul_right, real_inner_smul_right, inner_e3_single_left, inner_e3_single_left,
    inner_e3_single_left]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, e3_single_apply, mul_one]
    module
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, hji, ↓reduceIte, e3_single_apply, mul_one, mul_zero, add_zero,
      zero_smul, sub_zero]
    module

end NonlinearProjectedODE

/-! ### 3. A-Stability Intervals and Benchmark Matrix -/

section AStabilityAndBenchmark

/-- Stability polynomial `R₁(z) = 1 + z` for Forward Euler and `SFE`. -/
noncomputable def stabPoly1 (z : ℝ) : ℝ := 1 + z

/-- Definitional unfolding of `stabPoly1`. -/
theorem stabPoly1_def (z : ℝ) : stabPoly1 z = 1 + z := by rfl

/-- Stability polynomial `R₂(z) = 1 + z + z² / 2` for `RK2`, `TVDRK2`, and `STVDRK2`. -/
noncomputable def stabPoly2 (z : ℝ) : ℝ := 1 + z + z ^ 2 / 2

/-- Definitional unfolding of `stabPoly2`. -/
theorem stabPoly2_def (z : ℝ) : stabPoly2 z = 1 + z + z ^ 2 / 2 := by rfl

/-- Stability polynomial `R₃(z) = 1 + z + z² / 2 + z³ / 6` for `RK3`, `TVDRK3`, and `STVDRK3`. -/
noncomputable def stabPoly3 (z : ℝ) : ℝ := 1 + z + z ^ 2 / 2 + z ^ 3 / 6

/-- Definitional unfolding of `stabPoly3`. -/
theorem stabPoly3_def (z : ℝ) : stabPoly3 z = 1 + z + z ^ 2 / 2 + z ^ 3 / 6 := by rfl

/-- Exact real absolute-stability interval `[-2, 0]` for `stabPoly1`. -/
theorem abs_stabPoly1_le_one_iff (z : ℝ) : |stabPoly1 z| ≤ 1 ↔ -2 ≤ z ∧ z ≤ 0 := by
  rw [stabPoly1_def, abs_le]; constructor <;> intro h <;> constructor <;> linarith

/-- Exact real absolute-stability interval `[-2, 0]` for `stabPoly2`. -/
theorem abs_stabPoly2_le_one_iff (z : ℝ) : |stabPoly2 z| ≤ 1 ↔ -2 ≤ z ∧ z ≤ 0 := by
  rw [stabPoly2_def, abs_le]
  constructor
  · rintro ⟨_, hhi⟩
    have hfac : z * (z + 2) ≤ 0 := by linarith
    constructor <;> nlinarith [sq_nonneg z]
  · rintro ⟨hlo, hhi⟩
    constructor <;> nlinarith [sq_nonneg (z + 1)]

/-- Auxiliary cubic `p(μ) = μ³ / 6 + μ² / 2 + μ + 2` defining the lower endpoint `μ*` of the
real stability interval of `stabPoly3`. -/
noncomputable def stabPoly3LowerPoly (μ : ℝ) : ℝ := μ ^ 3 / 6 + μ ^ 2 / 2 + μ + 2

/-- Definitional unfolding of `stabPoly3LowerPoly`. -/
theorem stabPoly3LowerPoly_def (μ : ℝ) :
    stabPoly3LowerPoly μ = μ ^ 3 / 6 + μ ^ 2 / 2 + μ + 2 := by rfl

/-- `stabPoly3LowerPoly` is strictly increasing on `ℝ`. -/
theorem strictMono_stabPoly3LowerPoly : StrictMono stabPoly3LowerPoly := by
  intro a b hab
  rw [stabPoly3LowerPoly_def, stabPoly3LowerPoly_def]
  have hpos : (0 : ℝ) < (a ^ 2 + a * b + b ^ 2) / 6 + (a + b) / 2 + 1 := by
    have hsum : (a ^ 2 + a * b + b ^ 2) / 6 + (a + b) / 2 + 1 =
        ((a + b + 2) ^ 2 + (a + 1) ^ 2 + (b + 1) ^ 2 + 6) / 12 := by ring
    rw [hsum]
    positivity
  have hdiff : b ^ 3 / 6 + b ^ 2 / 2 + b + 2 - (a ^ 3 / 6 + a ^ 2 / 2 + a + 2) =
      (b - a) * ((a ^ 2 + a * b + b ^ 2) / 6 + (a + b) / 2 + 1) := by ring
  nlinarith

/-- Existence and uniqueness of the real root of `μ³ / 6 + μ² / 2 + μ + 2 = 0`. -/
theorem existsUnique_stabPoly3LowerRoot : ∃! μ : ℝ, stabPoly3LowerPoly μ = 0 := by
  have hcont : ContinuousOn stabPoly3LowerPoly (Set.Icc (-2.513 : ℝ) (-2.512 : ℝ)) := by
    have heq : stabPoly3LowerPoly = fun μ : ℝ ↦ μ ^ 3 / 6 + μ ^ 2 / 2 + μ + 2 :=
      funext stabPoly3LowerPoly_def
    rw [heq]
    refine Continuous.continuousOn ?_
    fun_prop
  have hlo : stabPoly3LowerPoly (-2.513 : ℝ) < 0 := by
    rw [stabPoly3LowerPoly_def]; norm_num
  have hhi : (0 : ℝ) < stabPoly3LowerPoly (-2.512 : ℝ) := by
    rw [stabPoly3LowerPoly_def]; norm_num
  have hmem : (0 : ℝ) ∈ Set.Icc (stabPoly3LowerPoly (-2.513 : ℝ))
      (stabPoly3LowerPoly (-2.512 : ℝ)) := ⟨hlo.le, hhi.le⟩
  obtain ⟨μ, _, hμ⟩ := intermediate_value_Icc (by norm_num : (-2.513 : ℝ) ≤ -2.512) hcont hmem
  exact ⟨μ, hμ, fun y hy ↦ strictMono_stabPoly3LowerPoly.injective (hy.trans hμ.symm)⟩

/-- Unique real root `μ*` of `μ³ / 6 + μ² / 2 + μ + 2 = 0`. -/
noncomputable def muStar : ℝ := Classical.choose existsUnique_stabPoly3LowerRoot.exists

/-- `muStar` satisfies `muStar³ / 6 + muStar² / 2 + muStar + 2 = 0`. -/
theorem stabPoly3LowerPoly_muStar : stabPoly3LowerPoly muStar = 0 :=
  Classical.choose_spec existsUnique_stabPoly3LowerRoot.exists

/-- Uniqueness of `muStar` as a real root of `stabPoly3LowerPoly`. -/
theorem muStar_unique {μ : ℝ} (hμ : stabPoly3LowerPoly μ = 0) : μ = muStar :=
  strictMono_stabPoly3LowerPoly.injective (hμ.trans stabPoly3LowerPoly_muStar.symm)

/-- Sharp rational bounds `-2.513 < muStar < -2.512`. -/
theorem muStar_bounds : (-2.513 : ℝ) < muStar ∧ muStar < -2.512 := by
  have hlo : stabPoly3LowerPoly (-2.513 : ℝ) < stabPoly3LowerPoly muStar := by
    rw [stabPoly3LowerPoly_muStar, stabPoly3LowerPoly_def]; norm_num
  have hhi : stabPoly3LowerPoly muStar < stabPoly3LowerPoly (-2.512 : ℝ) := by
    rw [stabPoly3LowerPoly_muStar, stabPoly3LowerPoly_def]; norm_num
  exact ⟨strictMono_stabPoly3LowerPoly.lt_iff_lt.1 hlo,
    strictMono_stabPoly3LowerPoly.lt_iff_lt.1 hhi⟩

/-- Exact real absolute-stability interval `[muStar, 0]` for `stabPoly3`. -/
theorem abs_stabPoly3_le_one_iff (z : ℝ) : |stabPoly3 z| ≤ 1 ↔ muStar ≤ z ∧ z ≤ 0 := by
  rw [stabPoly3_def, abs_le]
  have hquad : (0 : ℝ) < z ^ 2 / 6 + z / 2 + 1 := by
    have hsq : z ^ 2 / 6 + z / 2 + 1 = (z + 3 / 2) ^ 2 / 6 + 5 / 8 := by ring
    rw [hsq]; positivity
  have hlower : (-1 : ℝ) ≤ 1 + z + z ^ 2 / 2 + z ^ 3 / 6 ↔ muStar ≤ z := by
    calc (-1 : ℝ) ≤ 1 + z + z ^ 2 / 2 + z ^ 3 / 6
        ↔ 0 ≤ stabPoly3LowerPoly z := by
          rw [stabPoly3LowerPoly_def]; constructor <;> intro h <;> linarith
      _ ↔ stabPoly3LowerPoly muStar ≤ stabPoly3LowerPoly z := by
          rw [stabPoly3LowerPoly_muStar]
      _ ↔ muStar ≤ z := strictMono_stabPoly3LowerPoly.le_iff_le
  have hupper : 1 + z + z ^ 2 / 2 + z ^ 3 / 6 ≤ 1 ↔ z ≤ 0 := by
    have hfac : z + z ^ 2 / 2 + z ^ 3 / 6 = z * (z ^ 2 / 6 + z / 2 + 1) := by ring
    constructor
    · intro h
      have hmul : z * (z ^ 2 / 6 + z / 2 + 1) ≤ 0 := by linarith
      exact nonpos_of_mul_nonpos_left hmul hquad
    · intro hz
      have hmul : z * (z ^ 2 / 6 + z / 2 + 1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hz hquad.le
      linarith
  exact ⟨fun h ↦ ⟨hlower.1 h.1, hupper.1 h.2⟩, fun h ↦ ⟨hlower.2 h.1, hupper.2 h.2⟩⟩

/-- Benchmark diagonal matrix `diag(1/2, -1/2, -1/2)` used in the stability analysis. -/
noncomputable def benchMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![1 / 2, -1 / 2, -1 / 2]

/-- Definitional unfolding of `benchMatrix`. -/
theorem benchMatrix_def :
    benchMatrix = Matrix.diagonal ![1 / 2, -1 / 2, -1 / 2] := by rfl

/-- Equilibria and tangent Jacobian eigenvalues of `projLinearField benchMatrix`:
`±e₀` are equilibria with tangent eigenvalues both `-1` (attractive, `σ = -1`), while `e₁` and `e₂`
each have a tangent eigenvalue `+1 > 0` (unstable). -/
theorem benchMatrix_equilibria_and_tangent_eigenvalues :
    let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
    let e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
    projLinearField benchMatrix e₀ = 0 ∧
      projLinearField benchMatrix (-e₀) = 0 ∧
      Matrix.toEuclideanLin (projLinearFieldJacobianMat benchMatrix e₀) e₁ = (-1 : ℝ) • e₁ ∧
      Matrix.toEuclideanLin (projLinearFieldJacobianMat benchMatrix e₀) e₂ = (-1 : ℝ) • e₂ ∧
      Matrix.toEuclideanLin (projLinearFieldJacobianMat benchMatrix e₁) e₀ = (1 : ℝ) • e₀ ∧
      Matrix.toEuclideanLin (projLinearFieldJacobianMat benchMatrix e₂) e₀ = (1 : ℝ) • e₀ := by
  intro e₀ e₁ e₂
  have heig0 : Matrix.toEuclideanLin benchMatrix e₀ = (1 / 2 : ℝ) • e₀ := by
    ext i; fin_cases i <;>
      simp [benchMatrix_def, e₀, toEuclideanLin_apply_coord, Matrix.mulVec_diagonal]
  have heq := projLinearField_eq_zero_of_eigenvector (norm_e3_single 0) heig0
  have hj01 := projLinearFieldJacobianMat_diagonal_apply ![1 / 2, -1 / 2, -1 / 2] 0 1
  have hj02 := projLinearFieldJacobianMat_diagonal_apply ![1 / 2, -1 / 2, -1 / 2] 0 2
  have hj10 := projLinearFieldJacobianMat_diagonal_apply ![1 / 2, -1 / 2, -1 / 2] 1 0
  have hj20 := projLinearFieldJacobianMat_diagonal_apply ![1 / 2, -1 / 2, -1 / 2] 2 0
  refine ⟨heq.1, heq.2, ?_, ?_, ?_, ?_⟩
  · simpa [benchMatrix_def, e₀, e₁] using hj01.trans (by norm_num)
  · simpa [benchMatrix_def, e₀, e₂] using hj02.trans (by norm_num)
  · simpa [benchMatrix_def, e₀, e₁] using hj10.trans (by norm_num)
  · simpa [benchMatrix_def, e₀, e₂] using hj20.trans (by norm_num)

/-- Erratum disproof for the benchmark eigenvalue multiplicities:
for `benchMatrix = diag(1/2, -1/2, -1/2)`, the eigenvalue `1/2` has algebraic and geometric
multiplicity `1` (not `2`), while `-1/2` has algebraic and geometric multiplicity `2`. Moreover,
no `3 × 3` matrix over `ℝ` can have two distinct eigenvalues each of algebraic multiplicity `2`. -/
theorem benchmark_eigenvalue_multiplicity_erratum :
    benchMatrix.charpoly =
        (Polynomial.X - Polynomial.C (1 / 2 : ℝ)) *
          (Polynomial.X - Polynomial.C (-1 / 2 : ℝ)) ^ 2 ∧
      Polynomial.rootMultiplicity (1 / 2 : ℝ) benchMatrix.charpoly = 1 ∧
      Polynomial.rootMultiplicity (-1 / 2 : ℝ) benchMatrix.charpoly = 2 ∧
      Module.finrank ℝ
        (Module.End.eigenspace (Matrix.toEuclideanLin benchMatrix) (1 / 2 : ℝ)) = 1 ∧
      Module.finrank ℝ
        (Module.End.eigenspace (Matrix.toEuclideanLin benchMatrix) (-1 / 2 : ℝ)) = 2 ∧
      ∀ (M : Matrix (Fin 3) (Fin 3) ℝ) (μ₁ μ₂ : ℝ), μ₁ ≠ μ₂ →
        ¬ (Polynomial.rootMultiplicity μ₁ M.charpoly = 2 ∧
          Polynomial.rootMultiplicity μ₂ M.charpoly = 2) := by
  have hcp : benchMatrix.charpoly =
      (Polynomial.X - Polynomial.C (1 / 2 : ℝ)) *
        (Polynomial.X - Polynomial.C (-1 / 2 : ℝ)) ^ 2 := by
    rw [benchMatrix_def, Matrix.charpoly_diagonal, Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hlin_ne : ∀ c : ℝ, Polynomial.X - Polynomial.C c ≠ 0 := fun c ↦
    Polynomial.X_sub_C_ne_zero c
  have hmul1 : Polynomial.rootMultiplicity (1 / 2 : ℝ) benchMatrix.charpoly = 1 := by
    rw [hcp, Polynomial.rootMultiplicity_mul (mul_ne_zero (hlin_ne _) (pow_ne_zero 2 (hlin_ne _))),
      sq, Polynomial.rootMultiplicity_mul (mul_ne_zero (hlin_ne _) (hlin_ne _)),
      Polynomial.rootMultiplicity_X_sub_C, Polynomial.rootMultiplicity_X_sub_C]
    simp; norm_num
  have hmul2 : Polynomial.rootMultiplicity (-1 / 2 : ℝ) benchMatrix.charpoly = 2 := by
    rw [hcp, Polynomial.rootMultiplicity_mul (mul_ne_zero (hlin_ne _) (pow_ne_zero 2 (hlin_ne _))),
      sq, Polynomial.rootMultiplicity_mul (mul_ne_zero (hlin_ne _) (hlin_ne _)),
      Polynomial.rootMultiplicity_X_sub_C, Polynomial.rootMultiplicity_X_sub_C]
    simp; norm_num
  have heig1 : Module.End.eigenspace (Matrix.toEuclideanLin benchMatrix) (1 / 2 : ℝ) =
      Submodule.span ℝ {(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 3))} := by
    ext v
    rw [Module.End.mem_eigenspace_iff, Submodule.mem_span_singleton]
    constructor
    · intro hv
      refine ⟨v 0, ?_⟩
      ext i
      have hi := congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w i) hv
      fin_cases i
      · simp
      · have h1 : (-1 / 2 : ℝ) * v 1 = (1 / 2 : ℝ) * v 1 := by
          simpa [benchMatrix_def, toEuclideanLin_apply_coord, Matrix.mulVec_diagonal] using hi
        have hv1 : v 1 = 0 := by linarith
        simp [hv1]
      · have h2 : (-1 / 2 : ℝ) * v 2 = (1 / 2 : ℝ) * v 2 := by
          simpa [benchMatrix_def, toEuclideanLin_apply_coord, Matrix.mulVec_diagonal] using hi
        have hv2 : v 2 = 0 := by linarith
        simp [hv2]
    · rintro ⟨c, rfl⟩
      ext i; fin_cases i <;>
        simp [benchMatrix_def, toEuclideanLin_apply_coord, Matrix.mulVec_diagonal]; ring
  have hfin1 : Module.finrank ℝ
      (Module.End.eigenspace (Matrix.toEuclideanLin benchMatrix) (1 / 2 : ℝ)) = 1 := by
    rw [heig1, finrank_span_singleton]
    intro h0
    have hnorm := congrArg norm h0
    rw [norm_e3_single, norm_zero] at hnorm
    norm_num at hnorm
  have heig2 : Module.End.eigenspace (Matrix.toEuclideanLin benchMatrix) (-1 / 2 : ℝ) =
      Submodule.span ℝ ({EuclideanSpace.single 1 (1 : ℝ),
        EuclideanSpace.single 2 (1 : ℝ)} : Set (EuclideanSpace ℝ (Fin 3))) := by
    ext v
    rw [Module.End.mem_eigenspace_iff, Submodule.mem_span_pair]
    constructor
    · intro hv
      refine ⟨v 1, v 2, ?_⟩
      have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 0) hv
      have h0' : (1 / 2 : ℝ) * v 0 = (-1 / 2 : ℝ) * v 0 := by
        simpa [benchMatrix_def, toEuclideanLin_apply_coord, Matrix.mulVec_diagonal] using h0
      have hv0 : v 0 = 0 := by linarith
      ext i; fin_cases i
      · simp [hv0]
      · simp
      · simp
    · rintro ⟨a, b, rfl⟩
      ext i; fin_cases i <;>
        simp [benchMatrix_def, toEuclideanLin_apply_coord, Matrix.mulVec_diagonal] <;> ring
  have hfin2 : Module.finrank ℝ
      (Module.End.eigenspace (Matrix.toEuclideanLin benchMatrix) (-1 / 2 : ℝ)) = 2 := by
    rw [heig2]
    have hli : LinearIndependent ℝ
        (![EuclideanSpace.single 1 (1 : ℝ),
          EuclideanSpace.single 2 (1 : ℝ)] : Fin 2 → EuclideanSpace ℝ (Fin 3)) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 1) hg
      have h2 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 2) hg
      simp [Fin.sum_univ_two] at h1 h2
      fin_cases i <;> assumption
    have hrange : Set.range
        (![EuclideanSpace.single 1 (1 : ℝ),
          EuclideanSpace.single 2 (1 : ℝ)] : Fin 2 → EuclideanSpace ℝ (Fin 3)) =
        {EuclideanSpace.single 1 (1 : ℝ), EuclideanSpace.single 2 (1 : ℝ)} := by
      ext x
      simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    rw [← hrange, finrank_span_eq_card hli, Fintype.card_fin]
  refine ⟨hcp, hmul1, hmul2, hfin1, hfin2, fun M μ₁ μ₂ hμ ⟨hm1, hm2⟩ ↦ ?_⟩
  have hcp0 : M.charpoly ≠ 0 := M.charpoly_monic.ne_zero
  have hdvd1 : (Polynomial.X - Polynomial.C μ₁) ^ 2 ∣ M.charpoly :=
    hm1 ▸ Polynomial.pow_rootMultiplicity_dvd M.charpoly μ₁
  have hdvd2 : (Polynomial.X - Polynomial.C μ₂) ^ 2 ∣ M.charpoly :=
    hm2 ▸ Polynomial.pow_rootMultiplicity_dvd M.charpoly μ₂
  have hcop : IsCoprime ((Polynomial.X - Polynomial.C μ₁) ^ 2)
      ((Polynomial.X - Polynomial.C μ₂) ^ 2) := by
    refine IsCoprime.pow ?_
    refine ⟨Polynomial.C ((μ₂ - μ₁)⁻¹), -Polynomial.C ((μ₂ - μ₁)⁻¹), ?_⟩
    have hsub : μ₂ - μ₁ ≠ 0 := sub_ne_zero.2 hμ.symm
    calc
      Polynomial.C (μ₂ - μ₁)⁻¹ * (Polynomial.X - Polynomial.C μ₁) +
          -Polynomial.C (μ₂ - μ₁)⁻¹ * (Polynomial.X - Polynomial.C μ₂)
          = Polynomial.C ((μ₂ - μ₁)⁻¹ * (μ₂ - μ₁)) := by
            simp only [map_mul, map_sub]; ring
      _ = 1 := by rw [inv_mul_cancel₀ hsub, map_one]
  have hdvd : (Polynomial.X - Polynomial.C μ₁) ^ 2 *
      (Polynomial.X - Polynomial.C μ₂) ^ 2 ∣ M.charpoly :=
    hcop.mul_dvd hdvd1 hdvd2
  have hdeg_le := Polynomial.natDegree_le_of_dvd hdvd hcp0
  have hdeg_prod : ((Polynomial.X - Polynomial.C μ₁) ^ 2 *
      (Polynomial.X - Polynomial.C μ₂) ^ 2).natDegree = 4 := by
    have hm1' : ((Polynomial.X - Polynomial.C μ₁) ^ 2).Monic :=
      (Polynomial.monic_X_sub_C μ₁).pow 2
    have hm2' : ((Polynomial.X - Polynomial.C μ₂) ^ 2).Monic :=
      (Polynomial.monic_X_sub_C μ₂).pow 2
    rw [hm1'.natDegree_mul hm2', (Polynomial.monic_X_sub_C μ₁).natDegree_pow,
      (Polynomial.monic_X_sub_C μ₂).natDegree_pow, Polynomial.natDegree_X_sub_C,
      Polynomial.natDegree_X_sub_C]
  have hdeg_cp : M.charpoly.natDegree = 3 := by
    simp
  omega

/-- Threshold verification at `h = 1.99`: both `stabPoly1 (-1.99)` and `stabPoly2 (-1.99)` lie
strictly inside the unit disk (`|R(-h)| < 1`). -/
theorem bench_threshold_fe_rk2_stable :
    |stabPoly1 (-1.99)| < 1 ∧ |stabPoly2 (-1.99)| < 1 := by
  rw [stabPoly1_def, stabPoly2_def]; constructor <;> norm_num

/-- Threshold verification at `h = 2.01`: both `stabPoly1 (-2.01)` and `stabPoly2 (-2.01)` lie
strictly outside the unit disk (`1 < |R(-h)|`). -/
theorem bench_threshold_fe_rk2_unstable :
    1 < |stabPoly1 (-2.01)| ∧ 1 < |stabPoly2 (-2.01)| := by
  rw [stabPoly1_def, stabPoly2_def]; constructor <;> norm_num

/-- Threshold verification at `h = 2.51`: `stabPoly3 (-2.51)` lies strictly inside the unit disk. -/
theorem bench_threshold_rk3_stable : |stabPoly3 (-2.51)| < 1 := by
  rw [stabPoly3_def]; norm_num

/-- Threshold verification at `h = 2.52`: `stabPoly3 (-2.52)` lies strictly outside the unit
disk. -/
theorem bench_threshold_rk3_unstable : 1 < |stabPoly3 (-2.52)| := by
  rw [stabPoly3_def]; norm_num

end AStabilityAndBenchmark

end Papers.arxiv_2410_10420
