module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongsheng Chen, Wei Guo, Qi Tang, Xinghui
   Zhong, "Reduced-Order Modeling of Hamiltonian Dynamics Based on Symplectic Neural Networks",
   arXiv:2508.11911, https://arxiv.org/abs/2508.11911, DOI: https://doi.org/10.1137/25m1791238.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Hamiltonian.SymplecticHenon.SymplecticMap

/-!
# Linear Symplectic `G`-Reflectors and Symplectic Stiefel Parameterization

Formalization of Section 3.3 (`\label{sec:linear}`, lines 893–956) of Yongsheng Chen, Wei Guo,
Qi Tang, and Xinghui Zhong, *Reduced-order modeling of Hamiltonian dynamics based on symplectic
neural networks* (`ex_article.tex`), proved under standard Lean
axioms on `PaperLib.Algebra.OptimalFactorizationsSymplectic.TransvectionGeneration`,
`PaperLib.Algebra.OptimalFactorizationsSymplectic.SymplecticStiefel`, and
`PaperLib.Dynamics.Hamiltonian.SymplecticHenon.SymplecticMap`.

## Main declarations

- **Symplectic `G`-reflectors, analytical inverse, operator-norm bound, and `4n` generation**:
  `Papers.arxiv_2508_11911.gReflectorMatrix`,
  `Papers.arxiv_2508_11911.gReflectorMatrix_eq_one_add_vecMulVec_mul`,
  `Papers.arxiv_2508_11911.gReflectorMatrix_eq_symplecticTransvection`,
  `Papers.arxiv_2508_11911.gReflectorMatrix_neg`,
  `Papers.arxiv_2508_11911.gReflectorMatrix_mul_same`,
  `Papers.arxiv_2508_11911.gReflectorMatrix_mul_neg`,
  `Papers.arxiv_2508_11911.gReflectorMatrix_neg_mul`,
  `Papers.arxiv_2508_11911.gReflectorMatrix_inv`,
  `Papers.arxiv_2508_11911.gReflectorMatrix_inv_eq_one_sub`,
  `Papers.arxiv_2508_11911.gReflectorMatrix_mem_symplecticGroup`,
  `Papers.arxiv_2508_11911.gReflectorMatrix_inv_mem_symplecticGroup`,
  `Papers.arxiv_2508_11911.toEuclideanLin_gReflectorMatrix_apply`,
  `Papers.arxiv_2508_11911.gReflectorMatrix_normalize`,
  `Papers.arxiv_2508_11911.norm_toEuclideanLin_vecMulVec_poissonMatrix_le`,
  `Papers.arxiv_2508_11911.norm_toEuclideanLin_gReflectorMatrix_le`,
  `Papers.arxiv_2508_11911.gReflectorProd`,
  `Papers.arxiv_2508_11911.gReflectorProd_mem_symplecticGroup`,
  `Papers.arxiv_2508_11911.gReflectorProd_inv`,
  `Papers.arxiv_2508_11911.isSymplecticMap_toEuclideanLin_gReflectorProd`,
  `Papers.arxiv_2508_11911.exists_gReflectorProd_eq_of_mem_symplecticGroup`,
  `Papers.arxiv_2508_11911.mem_symplecticGroup_iff_exists_gReflectorProd`,
  `Papers.arxiv_2508_11911.exists_unit_gReflectorProd_eq_of_mem_symplecticGroup`,
  `Papers.arxiv_2508_11911.norm_toEuclideanLin_gReflectorProd_le`.
- **Complete symplectic Stiefel reflector parameterization and homogeneous quotient**:
  `Papers.arxiv_2508_11911.symplecticStiefelReflectorParam`,
  `Papers.arxiv_2508_11911.symplecticStiefelReflectorParam_mem`,
  `Papers.arxiv_2508_11911.transpose_symplecticStiefelReflectorParam_mul_poissonMatrix`,
  `Papers.arxiv_2508_11911.isSymplecticMap_toEuclideanLin_symplecticStiefelReflectorParam`,
  `Papers.arxiv_2508_11911.exists_gReflectorProd_mul_inclusion_eq`,
  `Papers.arxiv_2508_11911.exists_symplecticStiefelReflectorParam_eq`,
  `Papers.arxiv_2508_11911.surjective_symplecticGroup_mul_inclusion_real`,
  `Papers.arxiv_2508_11911.mul_symplecticStiefelInclusion_eq_iff_exists_symplecticGroup_sub`.

## Source correspondence

Corresponds to Section 3.3 (`\label{sec:linear}`, lines 893–956) of
`ex_article.tex`:
- Lines 903–911 (`G = I_{2n} + β u uᵀ J_{2n}`, `G⁻¹ = I_{2n} - β u uᵀ J_{2n}`,
  `G, G⁻¹ ∈ Sp(2n, ℝ)`):
  `Papers.arxiv_2508_11911.gReflectorMatrix`,
  `Papers.arxiv_2508_11911.gReflectorMatrix_eq_one_add_vecMulVec_mul`,
  `Papers.arxiv_2508_11911.gReflectorMatrix_eq_symplecticTransvection`,
  `Papers.arxiv_2508_11911.gReflectorMatrix_neg`,
  `Papers.arxiv_2508_11911.gReflectorMatrix_mul_neg`,
  `Papers.arxiv_2508_11911.gReflectorMatrix_neg_mul`,
  `Papers.arxiv_2508_11911.gReflectorMatrix_inv`,
  `Papers.arxiv_2508_11911.gReflectorMatrix_inv_eq_one_sub`,
  `Papers.arxiv_2508_11911.gReflectorMatrix_mem_symplecticGroup`,
  `Papers.arxiv_2508_11911.gReflectorMatrix_inv_mem_symplecticGroup`.
- Line 912 (universal `≤ 4n` `G`-reflector generation of `Sp(2n, ℝ)` and unit-normalization
  parameter reduction of `u`, together with induced Euclidean operator-norm bounds):
  `Papers.arxiv_2508_11911.gReflectorProd`,
  `Papers.arxiv_2508_11911.exists_gReflectorProd_eq_of_mem_symplecticGroup`,
  `Papers.arxiv_2508_11911.mem_symplecticGroup_iff_exists_gReflectorProd`,
  `Papers.arxiv_2508_11911.gReflectorMatrix_smul_left`,
  `Papers.arxiv_2508_11911.gReflectorMatrix_normalize`,
  `Papers.arxiv_2508_11911.exists_unit_gReflectorProd_eq_of_mem_symplecticGroup`,
  `Papers.arxiv_2508_11911.norm_toEuclideanLin_vecMulVec_poissonMatrix_le`,
  `Papers.arxiv_2508_11911.norm_toEuclideanLin_gReflectorMatrix_le`,
  `Papers.arxiv_2508_11911.norm_toEuclideanLin_gReflectorProd_le`.
- Lines 924–946 (`U = S ι`, complete parameterization of `SpSt(2k, 2n)`, surjectivity, and
  homogeneous quotient `SpSt(2k, 2n) ≃ Sp(2n, ℝ) / Sp(2(n - k), ℝ)`):
  `Papers.arxiv_2508_11911.symplecticStiefelReflectorParam`,
  `Papers.arxiv_2508_11911.symplecticStiefelReflectorParam_mem`,
  `Papers.arxiv_2508_11911.exists_gReflectorProd_mul_inclusion_eq`,
  `Papers.arxiv_2508_11911.exists_symplecticStiefelReflectorParam_eq`,
  `Papers.arxiv_2508_11911.surjective_symplecticGroup_mul_inclusion_real`,
  `Papers.arxiv_2508_11911.mul_symplecticStiefelInclusion_eq_iff_exists_symplecticGroup_sub`,
  together with `Matrix.symplecticStiefelQuotientEquiv` and
  `Matrix.symplecticStiefelStabilizerMulEquiv` (`SymplecticStiefel`).

## Formalization Notes

None in Section 3.3.
-/

public section

namespace Papers.arxiv_2508_11911

open Dynamics Function InnerProductSpace Matrix Set
open scoped RealInnerProductSpace

/-! ### 1. Symplectic `G`-Reflectors, Analytical Inverse, and Operator Norm Bound -/

section GReflector

variable {n : ℕ}

/-- The symplectic `G`-reflector matrix `G = I_{2n} + β u uᵀ J_{2n}` on
`EuclideanSpace ℝ (Fin n ⊕ Fin n)` with direction `u` and scalar parameter `β`, where
`J_{2n} = poissonMatrix n = -Matrix.J (Fin n) ℝ`. -/
noncomputable def gReflectorMatrix (u : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (β : ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  1 + β • Matrix.vecMulVec u.ofLp (u.ofLp ᵥ* poissonMatrix n)

theorem gReflectorMatrix_def (u : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (β : ℝ) :
    gReflectorMatrix u β = 1 + β • Matrix.vecMulVec u.ofLp (u.ofLp ᵥ* poissonMatrix n) := by rfl

/-- Outer-product matrix-multiplication representation `I_{2n} + β (u uᵀ) J_{2n}` of
`gReflectorMatrix`. -/
theorem gReflectorMatrix_eq_one_add_vecMulVec_mul (u : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (β : ℝ) :
    gReflectorMatrix u β = 1 + β • (Matrix.vecMulVec u.ofLp u.ofLp * poissonMatrix n) := by
  rw [gReflectorMatrix_def]; congr 2; ext i j
  simp only [Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.vecMul, dotProduct, mul_assoc,
    Finset.mul_sum]

/-- Exact bridge identifying `gReflectorMatrix u β` with `Matrix.symplecticTransvection u.ofLp (-β)`
under `poissonMatrix n = -Matrix.J (Fin n) ℝ`. -/
theorem gReflectorMatrix_eq_symplecticTransvection (u : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (β : ℝ) :
    gReflectorMatrix u β = Matrix.symplecticTransvection u.ofLp (-β) := by
  rw [gReflectorMatrix_def, poissonMatrix_def, Matrix.vecMul_neg, Matrix.vecMulVec_neg, smul_neg,
    ← neg_smul, Matrix.symplecticTransvection_eq_one_add]

@[simp, grind =] theorem gReflectorMatrix_zero_right (u : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    gReflectorMatrix u 0 = 1 := by
  rw [gReflectorMatrix_eq_symplecticTransvection, neg_zero,
    Matrix.symplecticTransvection_zero_right]

@[simp, grind =] theorem gReflectorMatrix_zero_left (β : ℝ) :
    gReflectorMatrix (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n)) β = 1 := by
  rw [gReflectorMatrix_eq_symplecticTransvection]; exact Matrix.symplecticTransvection_zero_left _

/-- Negating the scalar parameter yields the analytical subtraction formula
`I_{2n} - β u uᵀ J_{2n}`. -/
theorem gReflectorMatrix_neg (u : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (β : ℝ) :
    gReflectorMatrix u (-β) = 1 - β • Matrix.vecMulVec u.ofLp (u.ofLp ᵥ* poissonMatrix n) := by
  rw [gReflectorMatrix_def, neg_smul, sub_eq_add_neg]

/-- One-parameter additive composition law along a fixed direction `u`:
`gReflectorMatrix u β₁ * gReflectorMatrix u β₂ = gReflectorMatrix u (β₁ + β₂)`. -/
theorem gReflectorMatrix_mul_same (u : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (β₁ β₂ : ℝ) :
    gReflectorMatrix u β₁ * gReflectorMatrix u β₂ = gReflectorMatrix u (β₁ + β₂) := by
  rw [gReflectorMatrix_eq_symplecticTransvection, gReflectorMatrix_eq_symplecticTransvection,
    gReflectorMatrix_eq_symplecticTransvection, Matrix.symplecticTransvection_mul_same, neg_add_rev,
    add_comm]

/-- Right analytical inverse identity `gReflectorMatrix u β * gReflectorMatrix u (-β) = 1`. -/
theorem gReflectorMatrix_mul_neg (u : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (β : ℝ) :
    gReflectorMatrix u β * gReflectorMatrix u (-β) = 1 := by
  rw [gReflectorMatrix_mul_same, add_neg_cancel, gReflectorMatrix_zero_right]

/-- Left analytical inverse identity `gReflectorMatrix u (-β) * gReflectorMatrix u β = 1`. -/
theorem gReflectorMatrix_neg_mul (u : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (β : ℝ) :
    gReflectorMatrix u (-β) * gReflectorMatrix u β = 1 := by
  rw [gReflectorMatrix_mul_same, neg_add_cancel, gReflectorMatrix_zero_right]

/-- Nonsingular matrix inverse formula `(gReflectorMatrix u β)⁻¹ = gReflectorMatrix u (-β)`. -/
@[simp, grind =] theorem gReflectorMatrix_inv (u : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (β : ℝ) :
    (gReflectorMatrix u β)⁻¹ = gReflectorMatrix u (-β) :=
  Matrix.inv_eq_right_inv (gReflectorMatrix_mul_neg u β)

/-- Explicit rank-one subtraction formula `(gReflectorMatrix u β)⁻¹ = I_{2n} - β u uᵀ J_{2n}`. -/
theorem gReflectorMatrix_inv_eq_one_sub (u : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (β : ℝ) :
    (gReflectorMatrix u β)⁻¹ = 1 - β • Matrix.vecMulVec u.ofLp (u.ofLp ᵥ* poissonMatrix n) := by
  rw [gReflectorMatrix_inv, gReflectorMatrix_neg]

/-- Every `G`-reflector belongs to `Matrix.symplecticGroup (Fin n) ℝ`. -/
theorem gReflectorMatrix_mem_symplecticGroup (u : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (β : ℝ) :
    gReflectorMatrix u β ∈ Matrix.symplecticGroup (Fin n) ℝ := by
  rw [gReflectorMatrix_eq_symplecticTransvection]
  exact Matrix.symplecticTransvection_mem_symplecticGroup u.ofLp (-β)

/-- The analytical inverse `(gReflectorMatrix u β)⁻¹` belongs to `Matrix.symplecticGroup (Fin n) ℝ`.
-/
theorem gReflectorMatrix_inv_mem_symplecticGroup (u : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (β : ℝ) :
    (gReflectorMatrix u β)⁻¹ ∈ Matrix.symplecticGroup (Fin n) ℝ := by
  rw [gReflectorMatrix_inv]; exact gReflectorMatrix_mem_symplecticGroup u (-β)

/-- Every `G`-reflector preserves `poissonMatrix n` under congruence:
`(gReflectorMatrix u β)ᵀ * poissonMatrix n * gReflectorMatrix u β = poissonMatrix n`. -/
theorem transpose_gReflectorMatrix_mul_poissonMatrix (u : EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (β : ℝ) :
    (gReflectorMatrix u β)ᵀ * poissonMatrix n * gReflectorMatrix u β = poissonMatrix n :=
  mem_symplecticGroup_iff_poissonMatrix.mp (gReflectorMatrix_mem_symplecticGroup u β)

@[simp] theorem det_gReflectorMatrix (u : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (β : ℝ) :
    (gReflectorMatrix u β).det = 1 := by
  rw [gReflectorMatrix_eq_symplecticTransvection, Matrix.det_symplecticTransvection]

/-- Scaling the direction `u` by `c : ℝ` rescales the scalar parameter `β` by `c ^ 2`:
`gReflectorMatrix (c • u) β = gReflectorMatrix u (c ^ 2 * β)`. -/
theorem gReflectorMatrix_smul_left (c : ℝ) (u : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (β : ℝ) :
    gReflectorMatrix (c • u) β = gReflectorMatrix u (c ^ 2 * β) := by
  rw [gReflectorMatrix_eq_symplecticTransvection, gReflectorMatrix_eq_symplecticTransvection]
  change Matrix.symplecticTransvection (c • u.ofLp) (-β) = _
  rw [Matrix.symplecticTransvection_smul, mul_neg]

/-- Parameter reduction by Euclidean normalization: any nonzero vector `u ≠ 0` can be normalized to
`û = ‖u‖⁻¹ • u` with `‖û‖ = 1` without changing the `G`-reflector, absorbing `‖u‖ ^ 2` into `β`. -/
theorem gReflectorMatrix_normalize {u : EuclideanSpace ℝ (Fin n ⊕ Fin n)} (hu : u ≠ 0) (β : ℝ) :
    gReflectorMatrix (‖u‖⁻¹ • u) (‖u‖ ^ 2 * β) = gReflectorMatrix u β ∧ ‖‖u‖⁻¹ • u‖ = 1 := by
  have hnorm : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  exact ⟨by rw [gReflectorMatrix_smul_left, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero 2 hnorm)],
    by rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hnorm]⟩

private lemma toEuclideanLin_vecMulVec_poissonMatrix_apply
    (u x : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    Matrix.toEuclideanLin (Matrix.vecMulVec u.ofLp (u.ofLp ᵥ* poissonMatrix n)) x =
      ⟪u, Matrix.toEuclideanLin (poissonMatrix n) x⟫_ℝ • u := by
  have hdot : (u.ofLp ᵥ* poissonMatrix n) ⬝ᵥ x.ofLp =
      ⟪u, Matrix.toEuclideanLin (poissonMatrix n) x⟫_ℝ := by
    rw [← Matrix.dotProduct_mulVec, PiLp.inner_apply]
    simp [dotProduct, Matrix.toLpLin_apply, mul_comm]
  ext i
  rw [Matrix.toLpLin_apply, PiLp.toLp_apply]
  have hmul : (Matrix.vecMulVec u.ofLp (u.ofLp ᵥ* poissonMatrix n) *ᵥ x.ofLp) i =
      u.ofLp i * ((u.ofLp ᵥ* poissonMatrix n) ⬝ᵥ x.ofLp) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, mul_assoc, Finset.mul_sum]
  rw [hmul, hdot, PiLp.smul_apply, smul_eq_mul, mul_comm]

/-- Euclidean phase-space action of a `G`-reflector:
`Matrix.toEuclideanLin (gReflectorMatrix u β) x = x + (β * ⟪u, J_{2n} x⟫_ℝ) • u`. -/
theorem toEuclideanLin_gReflectorMatrix_apply (u : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (β : ℝ)
    (x : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    Matrix.toEuclideanLin (gReflectorMatrix u β) x =
      x + (β * ⟪u, Matrix.toEuclideanLin (poissonMatrix n) x⟫_ℝ) • u := by
  have h1 : Matrix.toEuclideanLin (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) x = x := by simp
  rw [gReflectorMatrix_def, map_add, LinearMap.add_apply, h1, map_smul, LinearMap.smul_apply,
    toEuclideanLin_vecMulVec_poissonMatrix_apply, smul_smul]

/-- Cauchy–Schwarz operator-norm bound `‖u uᵀ J_{2n}‖₂ ≤ 1` on `EuclideanSpace ℝ (Fin n ⊕ Fin n)`
for any unit vector `u` with `‖u‖ = 1`. -/
theorem norm_toEuclideanLin_vecMulVec_poissonMatrix_le {u : EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    (hu : ‖u‖ = 1) :
    ‖(Matrix.toEuclideanLin
        (Matrix.vecMulVec u.ofLp (u.ofLp ᵥ* poissonMatrix n))).toContinuousLinearMap‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  change ‖Matrix.toEuclideanLin (Matrix.vecMulVec u.ofLp (u.ofLp ᵥ* poissonMatrix n)) x‖ ≤ 1 * ‖x‖
  rw [toEuclideanLin_vecMulVec_poissonMatrix_apply, norm_smul, Real.norm_eq_abs, hu, mul_one,
    one_mul]
  calc |⟪u, Matrix.toEuclideanLin (poissonMatrix n) x⟫_ℝ|
      ≤ ‖u‖ * ‖Matrix.toEuclideanLin (poissonMatrix n) x‖ := abs_real_inner_le_norm _ _
    _ = ‖x‖ := by rw [hu, one_mul, norm_toEuclideanLin_poissonMatrix]

/-- **Induced Euclidean operator-norm bound for unit-normalized `G`-reflectors**: whenever
`‖u‖ = 1`, the continuous linear operator induced by `gReflectorMatrix u β` has operator norm at
most `1 + |β|`. -/
theorem norm_toEuclideanLin_gReflectorMatrix_le {u : EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    (hu : ‖u‖ = 1) (β : ℝ) :
    ‖(Matrix.toEuclideanLin (gReflectorMatrix u β)).toContinuousLinearMap‖ ≤ 1 + |β| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  change ‖Matrix.toEuclideanLin (gReflectorMatrix u β) x‖ ≤ (1 + |β|) * ‖x‖
  rw [toEuclideanLin_gReflectorMatrix_apply]
  have hcs : |⟪u, Matrix.toEuclideanLin (poissonMatrix n) x⟫_ℝ| ≤ ‖x‖ := by
    calc |⟪u, Matrix.toEuclideanLin (poissonMatrix n) x⟫_ℝ|
        ≤ ‖u‖ * ‖Matrix.toEuclideanLin (poissonMatrix n) x‖ := abs_real_inner_le_norm _ _
      _ = ‖x‖ := by rw [hu, one_mul, norm_toEuclideanLin_poissonMatrix]
  calc ‖x + (β * ⟪u, Matrix.toEuclideanLin (poissonMatrix n) x⟫_ℝ) • u‖
      ≤ ‖x‖ + ‖(β * ⟪u, Matrix.toEuclideanLin (poissonMatrix n) x⟫_ℝ) • u‖ := norm_add_le _ _
    _ = ‖x‖ + |β| * |⟪u, Matrix.toEuclideanLin (poissonMatrix n) x⟫_ℝ| := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, hu, mul_one]
    _ ≤ ‖x‖ + |β| * ‖x‖ := by gcongr
    _ = (1 + |β|) * ‖x‖ := by ring

end GReflector

/-! ### 2. Finite `G`-Reflector Products and Universal `4n` Generation of `Sp(2n, ℝ)` -/

section GReflectorProd

variable {n : ℕ}

/-- Ordered matrix product `(gs.map fun g ↦ gReflectorMatrix g.2 g.1).prod` of a finite list of
`(β, u)` symplectic `G`-reflector layers. -/
noncomputable def gReflectorProd (gs : List (ℝ × EuclideanSpace ℝ (Fin n ⊕ Fin n))) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  (gs.map fun g ↦ gReflectorMatrix g.2 g.1).prod

theorem gReflectorProd_def (gs : List (ℝ × EuclideanSpace ℝ (Fin n ⊕ Fin n))) :
    gReflectorProd gs = (gs.map fun g ↦ gReflectorMatrix g.2 g.1).prod := by rfl

@[simp, grind =] theorem gReflectorProd_nil :
    gReflectorProd ([] : List (ℝ × EuclideanSpace ℝ (Fin n ⊕ Fin n))) = 1 := by rfl

@[simp, grind =] theorem gReflectorProd_cons (g : ℝ × EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (gs : List (ℝ × EuclideanSpace ℝ (Fin n ⊕ Fin n))) :
    gReflectorProd (g :: gs) = gReflectorMatrix g.2 g.1 * gReflectorProd gs := by
  rw [gReflectorProd_def, List.map_cons, List.prod_cons, gReflectorProd_def]

theorem gReflectorProd_singleton (g : ℝ × EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    gReflectorProd [g] = gReflectorMatrix g.2 g.1 := by simp

@[simp, grind =] theorem gReflectorProd_append
    (gs₁ gs₂ : List (ℝ × EuclideanSpace ℝ (Fin n ⊕ Fin n))) :
    gReflectorProd (gs₁ ++ gs₂) = gReflectorProd gs₁ * gReflectorProd gs₂ := by
  rw [gReflectorProd_def, List.map_append, List.prod_append, gReflectorProd_def, gReflectorProd_def]

/-- Every finite `G`-reflector product belongs to `Matrix.symplecticGroup (Fin n) ℝ`. -/
theorem gReflectorProd_mem_symplecticGroup (gs : List (ℝ × EuclideanSpace ℝ (Fin n ⊕ Fin n))) :
    gReflectorProd gs ∈ Matrix.symplecticGroup (Fin n) ℝ := by
  induction gs with
  | nil => exact (Matrix.symplecticGroup (Fin n) ℝ).one_mem
  | cons g rest ih =>
    rw [gReflectorProd_cons]
    exact (Matrix.symplecticGroup (Fin n) ℝ).mul_mem
      (gReflectorMatrix_mem_symplecticGroup g.2 g.1) ih

private lemma gReflectorProd_mul_reverse_neg (gs : List (ℝ × EuclideanSpace ℝ (Fin n ⊕ Fin n))) :
    gReflectorProd gs * gReflectorProd (gs.reverse.map fun g ↦ (-g.1, g.2)) = 1 := by
  induction gs with
  | nil => simp
  | cons g rest ih =>
    rw [List.reverse_cons, List.map_append, List.map_singleton, gReflectorProd_append,
      gReflectorProd_cons, gReflectorProd_singleton]
    calc (gReflectorMatrix g.2 g.1 * gReflectorProd rest) *
          (gReflectorProd (rest.reverse.map fun p ↦ (-p.1, p.2)) * gReflectorMatrix g.2 (-g.1))
        = gReflectorMatrix g.2 g.1 *
            (gReflectorProd rest * gReflectorProd (rest.reverse.map fun p ↦ (-p.1, p.2))) *
            gReflectorMatrix g.2 (-g.1) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [ih, Matrix.mul_one, gReflectorMatrix_mul_neg]

/-- Exact analytical inverse of a finite `G`-reflector product, obtained by reversing layer order
and negating each scalar parameter `β`. -/
theorem gReflectorProd_inv (gs : List (ℝ × EuclideanSpace ℝ (Fin n ⊕ Fin n))) :
    (gReflectorProd gs)⁻¹ = gReflectorProd (gs.reverse.map fun g ↦ (-g.1, g.2)) :=
  Matrix.inv_eq_right_inv (gReflectorProd_mul_reverse_neg gs)

@[simp, grind =] theorem gReflectorProd_mul_inv (gs : List (ℝ × EuclideanSpace ℝ (Fin n ⊕ Fin n))) :
    gReflectorProd gs * (gReflectorProd gs)⁻¹ = 1 := by
  rw [gReflectorProd_inv]; exact gReflectorProd_mul_reverse_neg gs

@[simp, grind =] theorem inv_mul_gReflectorProd (gs : List (ℝ × EuclideanSpace ℝ (Fin n ⊕ Fin n))) :
    (gReflectorProd gs)⁻¹ * gReflectorProd gs = 1 :=
  Matrix.nonsing_inv_mul (gReflectorProd gs)
    (SymplecticGroup.symplectic_det (gReflectorProd_mem_symplecticGroup gs))

/-- The inverse `(gReflectorProd gs)⁻¹` belongs to `Matrix.symplecticGroup (Fin n) ℝ`. -/
theorem gReflectorProd_inv_mem_symplecticGroup (gs : List (ℝ × EuclideanSpace ℝ (Fin n ⊕ Fin n))) :
    (gReflectorProd gs)⁻¹ ∈ Matrix.symplecticGroup (Fin n) ℝ := by
  rw [gReflectorProd_inv]; exact gReflectorProd_mem_symplecticGroup _

/-- The linear map on `EuclideanSpace ℝ (Fin n ⊕ Fin n)` induced by any `gReflectorProd gs` is
globally symplectic. -/
theorem isSymplecticMap_toEuclideanLin_gReflectorProd
    (gs : List (ℝ × EuclideanSpace ℝ (Fin n ⊕ Fin n))) :
    IsSymplecticMap (fun z ↦ Matrix.toEuclideanLin (gReflectorProd gs) z) := by
  rw [isSymplecticMap_toEuclideanLin_iff, Matrix.symplecticStiefelSet_self_eq_symplecticGroup]
  exact gReflectorProd_mem_symplecticGroup gs

private lemma exists_gReflectorProd_of_transvection_list
    {L : List (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)}
    (hL : ∀ T ∈ L, Matrix.IsSymplecticTransvection T) :
    ∃ gs : List (ℝ × EuclideanSpace ℝ (Fin n ⊕ Fin n)),
      gs.length = L.length ∧ gReflectorProd gs = L.prod := by
  induction L with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons T rest ih =>
    obtain ⟨v, c, rfl⟩ := hL T List.mem_cons_self
    obtain ⟨gs', hlen', hprod'⟩ := ih fun X hX ↦ hL X (List.mem_cons_of_mem _ hX)
    refine ⟨(-c, WithLp.toLp 2 v) :: gs', by simp [hlen'], ?_⟩
    rw [gReflectorProd_cons, List.prod_cons, hprod', gReflectorMatrix_eq_symplecticTransvection,
      neg_neg]

/-- **Universal `4n` `G`-reflector generation of `Sp(2n, ℝ)`**: every symplectic matrix
`S ∈ Matrix.symplecticGroup (Fin n) ℝ` factors as a product `gReflectorProd gs` of at most `4 * n`
symplectic `G`-reflectors. -/
theorem exists_gReflectorProd_eq_of_mem_symplecticGroup
    {S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hS : S ∈ Matrix.symplecticGroup (Fin n) ℝ) :
    ∃ gs : List (ℝ × EuclideanSpace ℝ (Fin n ⊕ Fin n)),
      gs.length ≤ 4 * n ∧ gReflectorProd gs = S := by
  obtain ⟨L, hlen, hT, rfl⟩ := SymplecticGroup.hasSymplecticTransvectionFactorization_four_mul hS
  obtain ⟨gs, hgs_len, hgs_prod⟩ := exists_gReflectorProd_of_transvection_list hT
  exact ⟨gs, hgs_len ▸ hlen, hgs_prod⟩

/-- Characterization of `Matrix.symplecticGroup (Fin n) ℝ` as the set of products of at most
`4 * n` symplectic `G`-reflectors. -/
theorem mem_symplecticGroup_iff_exists_gReflectorProd
    {S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} :
    S ∈ Matrix.symplecticGroup (Fin n) ℝ ↔
      ∃ gs : List (ℝ × EuclideanSpace ℝ (Fin n ⊕ Fin n)),
        gs.length ≤ 4 * n ∧ gReflectorProd gs = S :=
  ⟨exists_gReflectorProd_eq_of_mem_symplecticGroup,
    fun ⟨gs, _, hEq⟩ ↦ hEq ▸ gReflectorProd_mem_symplecticGroup gs⟩

/-- In positive half-dimension `1 ≤ n`, every `S ∈ Matrix.symplecticGroup (Fin n) ℝ` factors as a
product of at most `4 * n` **unit-normalized** `G`-reflectors (`‖g.2‖ = 1` for every layer `g`). -/
theorem exists_unit_gReflectorProd_eq_of_mem_symplecticGroup (hn : 1 ≤ n)
    {S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hS : S ∈ Matrix.symplecticGroup (Fin n) ℝ) :
    ∃ gs : List (ℝ × EuclideanSpace ℝ (Fin n ⊕ Fin n)),
      gs.length ≤ 4 * n ∧ (∀ g ∈ gs, ‖g.2‖ = 1) ∧ gReflectorProd gs = S := by
  obtain ⟨gs₀, hlen₀, rfl⟩ := exists_gReflectorProd_eq_of_mem_symplecticGroup hS
  let e₀ : EuclideanSpace ℝ (Fin n ⊕ Fin n) := EuclideanSpace.single (Sum.inl ⟨0, hn⟩) 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  classical
  let normLayer : ℝ × EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ × EuclideanSpace ℝ (Fin n ⊕ Fin n) :=
    fun g ↦ if g.2 = 0 then (0, e₀) else (‖g.2‖ ^ 2 * g.1, ‖g.2‖⁻¹ • g.2)
  refine ⟨gs₀.map normLayer, by simpa using hlen₀, ?_, ?_⟩
  · intro g hg
    obtain ⟨g₀, -, rfl⟩ := List.mem_map.mp hg
    by_cases h0 : g₀.2 = 0
    · simp [normLayer, h0, he₀]
    · simp only [normLayer, h0, ↓reduceIte]; exact (gReflectorMatrix_normalize h0 g₀.1).2
  · clear hlen₀ hS
    induction gs₀ with
    | nil => simp
    | cons g₀ rest ih =>
      rw [List.map_cons, gReflectorProd_cons, gReflectorProd_cons, ih]; congr 1
      by_cases h0 : g₀.2 = 0
      · simp [normLayer, h0]
      · simp only [normLayer, h0, ↓reduceIte]; exact (gReflectorMatrix_normalize h0 g₀.1).1

/-- Submultiplicative operator-norm bound for a stack of unit-normalized `G`-reflectors: if
`‖g.2‖ = 1` for every `g ∈ gs`, then the induced operator norm of `gReflectorProd gs` is at most
`∏ (1 + |g.1|)`. -/
theorem norm_toEuclideanLin_gReflectorProd_le
    {gs : List (ℝ × EuclideanSpace ℝ (Fin n ⊕ Fin n))} (hunit : ∀ g ∈ gs, ‖g.2‖ = 1) :
    ‖(Matrix.toEuclideanLin (gReflectorProd gs)).toContinuousLinearMap‖ ≤
      (gs.map fun g ↦ 1 + |g.1|).prod := by
  induction gs with
  | nil =>
    simp only [gReflectorProd_nil, List.map_nil, List.prod_nil]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    have hx : Matrix.toEuclideanLin (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) x = x := by simp
    change ‖Matrix.toEuclideanLin (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) x‖ ≤ 1 * ‖x‖
    rw [hx, one_mul]
  | cons g rest ih =>
    rw [gReflectorProd_cons, List.map_cons, List.prod_cons]
    let L₁ := (Matrix.toEuclideanLin (gReflectorMatrix g.2 g.1)).toContinuousLinearMap
    let L₂ := (Matrix.toEuclideanLin (gReflectorProd rest)).toContinuousLinearMap
    have hcomp :
        (Matrix.toEuclideanLin
            (gReflectorMatrix g.2 g.1 * gReflectorProd rest)).toContinuousLinearMap =
          L₁.comp L₂ := by
      ext x i
      change ((gReflectorMatrix g.2 g.1 * gReflectorProd rest) *ᵥ x.ofLp) i =
        (gReflectorMatrix g.2 g.1 *ᵥ (gReflectorProd rest *ᵥ x.ofLp)) i
      rw [Matrix.mulVec_mulVec]
    rw [hcomp]
    have h₁ : ‖L₁‖ ≤ 1 + |g.1| :=
      norm_toEuclideanLin_gReflectorMatrix_le (hunit g List.mem_cons_self) g.1
    have h₂ : ‖L₂‖ ≤ (rest.map fun p ↦ 1 + |p.1|).prod :=
      ih fun p hp ↦ hunit p (List.mem_cons_of_mem _ hp)
    exact (L₁.opNorm_comp_le L₂).trans (mul_le_mul h₁ h₂ (norm_nonneg _) (by positivity))

end GReflectorProd

/-! ### 3. Complete Symplectic Stiefel Reflector Parameterization and Quotient -/

section SymplecticStiefelReflector

variable {k n : ℕ}

/-- Linear symplectic Stiefel parameterization `U = gReflectorProd gs * ι` lifting latent phase
space `ℝ^{2k}` into ambient phase space `ℝ^{2n}` via a stack of `G`-reflectors composed with the
canonical coordinate inclusion `Matrix.symplecticStiefelInclusion hkn`. -/
noncomputable def symplecticStiefelReflectorParam (hkn : k ≤ n)
    (gs : List (ℝ × EuclideanSpace ℝ (Fin n ⊕ Fin n))) :
    Matrix (Fin n ⊕ Fin n) (Fin k ⊕ Fin k) ℝ :=
  gReflectorProd gs * Matrix.symplecticStiefelInclusion hkn

theorem symplecticStiefelReflectorParam_def (hkn : k ≤ n)
    (gs : List (ℝ × EuclideanSpace ℝ (Fin n ⊕ Fin n))) :
    symplecticStiefelReflectorParam hkn gs =
      gReflectorProd gs * Matrix.symplecticStiefelInclusion hkn := by rfl

@[simp, grind =] theorem symplecticStiefelReflectorParam_nil (hkn : k ≤ n) :
    symplecticStiefelReflectorParam hkn [] = Matrix.symplecticStiefelInclusion hkn := by
  rw [symplecticStiefelReflectorParam_def, gReflectorProd_nil, Matrix.one_mul]

/-- Every `symplecticStiefelReflectorParam hkn gs` automatically belongs to the symplectic Stiefel
manifold `Matrix.symplecticStiefelSet (Fin k) (Fin n) ℝ`. -/
theorem symplecticStiefelReflectorParam_mem (hkn : k ≤ n)
    (gs : List (ℝ × EuclideanSpace ℝ (Fin n ⊕ Fin n))) :
    symplecticStiefelReflectorParam hkn gs ∈ Matrix.symplecticStiefelSet (Fin k) (Fin n) ℝ :=
  Matrix.mul_mem_symplecticStiefelSet_of_mem_symplecticGroup (gReflectorProd_mem_symplecticGroup gs)
    (Matrix.symplecticStiefelInclusion_mem hkn)

/-- Explicit symplectic Stiefel constraint `Uᵀ J_{2n} U = J_{2k}` for
`U = symplecticStiefelReflectorParam hkn gs`. -/
theorem transpose_symplecticStiefelReflectorParam_mul_poissonMatrix (hkn : k ≤ n)
    (gs : List (ℝ × EuclideanSpace ℝ (Fin n ⊕ Fin n))) :
    (symplecticStiefelReflectorParam hkn gs)ᵀ * poissonMatrix n *
        symplecticStiefelReflectorParam hkn gs = poissonMatrix k :=
  mem_symplecticStiefelSet_iff_poissonMatrix.mp (symplecticStiefelReflectorParam_mem hkn gs)

/-- Every linear embedding `z ↦ Matrix.toEuclideanLin (symplecticStiefelReflectorParam hkn gs) z`
is globally symplectic. -/
theorem isSymplecticMap_toEuclideanLin_symplecticStiefelReflectorParam (hkn : k ≤ n)
    (gs : List (ℝ × EuclideanSpace ℝ (Fin n ⊕ Fin n))) :
    IsSymplecticMap (fun z ↦ Matrix.toEuclideanLin (symplecticStiefelReflectorParam hkn gs) z) :=
  isSymplecticMap_toEuclideanLin_iff.mpr (symplecticStiefelReflectorParam_mem hkn gs)

/-- **Completeness of the `G`-reflector symplectic Stiefel parameterization**: every symplectic
Stiefel matrix `U ∈ Matrix.symplecticStiefelSet (Fin k) (Fin n) ℝ` has the form
`gReflectorProd gs * Matrix.symplecticStiefelInclusion hkn` for a list `gs` of at most `4 * n`
symplectic `G`-reflectors. -/
theorem exists_gReflectorProd_mul_inclusion_eq (hkn : k ≤ n)
    {U : Matrix (Fin n ⊕ Fin n) (Fin k ⊕ Fin k) ℝ}
    (hU : U ∈ Matrix.symplecticStiefelSet (Fin k) (Fin n) ℝ) :
    ∃ gs : List (ℝ × EuclideanSpace ℝ (Fin n ⊕ Fin n)),
      gs.length ≤ 4 * n ∧ gReflectorProd gs * Matrix.symplecticStiefelInclusion hkn = U := by
  obtain ⟨S, rfl⟩ := Matrix.exists_symplecticGroup_mul_symplecticStiefelInclusion_eq hkn hU
  obtain ⟨gs, hlen, hprod⟩ := exists_gReflectorProd_eq_of_mem_symplecticGroup S.2
  exact ⟨gs, hlen, by rw [hprod]⟩

/-- Completeness of `symplecticStiefelReflectorParam hkn` on
`Matrix.symplecticStiefelSet (Fin k) (Fin n) ℝ` with `≤ 4 * n` reflector layers. -/
theorem exists_symplecticStiefelReflectorParam_eq (hkn : k ≤ n)
    {U : Matrix (Fin n ⊕ Fin n) (Fin k ⊕ Fin k) ℝ}
    (hU : U ∈ Matrix.symplecticStiefelSet (Fin k) (Fin n) ℝ) :
    ∃ gs : List (ℝ × EuclideanSpace ℝ (Fin n ⊕ Fin n)),
      gs.length ≤ 4 * n ∧ symplecticStiefelReflectorParam hkn gs = U := by
  obtain ⟨gs, hlen, hEq⟩ := exists_gReflectorProd_mul_inclusion_eq hkn hU
  exact ⟨gs, hlen, by rwa [symplecticStiefelReflectorParam_def]⟩

/-- Surjectivity of the real orbit map `S ↦ S * ι` from `Matrix.symplecticGroup (Fin n) ℝ` onto
`Matrix.symplecticStiefelSet (Fin k) (Fin n) ℝ`. -/
theorem surjective_symplecticGroup_mul_inclusion_real (hkn : k ≤ n) :
    Function.Surjective (fun S : Matrix.symplecticGroup (Fin n) ℝ ↦
      (⟨S.1 * Matrix.symplecticStiefelInclusion hkn,
        Matrix.mul_mem_symplecticStiefelSet_of_mem_symplecticGroup S.2
          (Matrix.symplecticStiefelInclusion_mem hkn)⟩ :
        Matrix.symplecticStiefelSet (Fin k) (Fin n) ℝ)) := by
  intro U
  obtain ⟨S, hS⟩ := Matrix.exists_symplecticGroup_mul_symplecticStiefelInclusion_eq hkn U.2
  exact ⟨S, Subtype.ext hS⟩

/-- Exact fiber redundancy of `S ↦ S * ι` over `ℝ`: two symplectic matrices
`S₁, S₂ : Matrix.symplecticGroup (Fin n) ℝ` induce the same symplectic Stiefel embedding
`S₁.1 * ι = S₂.1 * ι` if and only if they differ on the right by an element of
`Matrix.symplecticGroup (Fin (n - k)) ℝ` embedded via
`(Matrix.symplecticStiefelStabilizerMulEquiv ℝ hkn).symm` (complementing the quotient bijection
`Matrix.symplecticStiefelQuotientEquiv ℝ hkn`). -/
theorem mul_symplecticStiefelInclusion_eq_iff_exists_symplecticGroup_sub (hkn : k ≤ n)
    (S₁ S₂ : Matrix.symplecticGroup (Fin n) ℝ) :
    S₁.1 * Matrix.symplecticStiefelInclusion (R := ℝ) hkn =
        S₂.1 * Matrix.symplecticStiefelInclusion (R := ℝ) hkn ↔
      ∃ D : Matrix.symplecticGroup (Fin (n - k)) ℝ,
        S₂ = S₁ * ((Matrix.symplecticStiefelStabilizerMulEquiv ℝ hkn).symm D :
          Matrix.symplecticStiefelStabilizer ℝ hkn).1 := by
  constructor
  · intro hEq
    have hstab : S₁⁻¹ * S₂ ∈ Matrix.symplecticStiefelStabilizer ℝ hkn := by
      rw [Matrix.mem_symplecticStiefelStabilizer_iff, Submonoid.coe_mul, Matrix.mul_assoc, ← hEq,
        ← Matrix.mul_assoc, ← Submonoid.coe_mul, inv_mul_cancel, Submonoid.coe_one, Matrix.one_mul]
    refine ⟨Matrix.symplecticStiefelStabilizerMulEquiv ℝ hkn ⟨S₁⁻¹ * S₂, hstab⟩, ?_⟩
    rw [MulEquiv.symm_apply_apply]; exact (mul_inv_cancel_left S₁ S₂).symm
  · rintro ⟨D, rfl⟩
    rw [Submonoid.coe_mul, Matrix.mul_assoc,
      Matrix.coe_symplecticStiefelStabilizerMulEquiv_symm_mul_inclusion]

end SymplecticStiefelReflector

end Papers.arxiv_2508_11911

end
