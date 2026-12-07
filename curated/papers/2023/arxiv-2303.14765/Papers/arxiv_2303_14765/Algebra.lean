module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Kenwright, "A Survey on
   Dual-Quaternions", arXiv:2303.14765, https://arxiv.org/abs/2303.14765v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Quaternion.DualQuaternion
public import PaperLib.Algebra.Quaternion.SpatialRotation

/-!
# Quaternion and Dual-Quaternion Algebra, Rigid Transformations, and Limitations

This module formalizes the algebraic foundations of real quaternions `ℍ[ℝ]` and real dual
quaternions `ℍ[ℝ[ε]]`, unit dual-quaternion rigid-body point transformations, the semidirect-product
parameterization of `SE(3)`, and the non-rigid geometric limitations of unit dual quaternions in
standard Lean axioms.

## Main declarations

* `cross3`, `quatScalarVecEquiv`: Euclidean three-dimensional cross product (including Lagrange's
  identity and the vector triple product) and scalar–vector decomposition of `ℍ[ℝ]`.
* `mkVec_mul_mkVec_cross3`, `ofVec_mul_ofVec_cross3`, `quat_inner_eq_coords`, `quat_norm_mkVec`:
  the eight elementary quaternion operations on `ℍ[ℝ]`.
* `primalPart`, `dualPart`, `dualQuatMk`, `dualQuatEightScalarEquiv`, `dualNorm`: primal/dual
  splitting, eight-scalar coordinate equivalence, Study's quadric unit characterization
  (`mem_unitary_dualQuat_iff`), and the dual magnitude on `ℍ[ℝ[ε]]`.
* `combinedConj`, `pointDualQuat`, `dirDualQuat`, `translationVec`, `rigidDualQuat`,
  `rigidDualQuatEquiv`, `transformPoint`: combined (screw) conjugation, affine point and free-vector
  embeddings, the semidirect rotation–translation bijection, and the sharp rigid point action
  `mul_pointDualQuat_mul_combinedConj`.
* `isometry_transformPoint`, `cross3_transformPoint_sub`, `not_exists_unitDualQuat_scale`,
  `not_exists_unitDualQuat_shear`: isometry, orientation/volume preservation, and impossibility of
  non-isometric scaling or shear under unit dual-quaternion transformations.
* `erratum_dualQuat_add_primal_typo`, `erratum_dualQuat_mul_primal_typo`,
  `erratum_dualQuat_magnitude_missing_sqrt`, `erratum_point_transform_inv_drops_translation`:
  explicit dual-quaternion witnesses for four compiled-source discrepancies together with their
  repaired counterparts.

## Source correspondence

Formalized from `paper.tex` (`arXiv:2303.14765v1`) and
`figdualquatlayout.tex`:

* Figure `\label{fig:dualquatlayout}` (`figdualquatlayout.tex`) and Equation `\label{eq:quatdef}`:
  `quatScalarVecEquiv`, `linearIsometryEquivTuple_mkVec`, `dualQuatEightScalarEquiv`.
* Section 2.1 ("Algebraic Definitions — Quaternion Operations"): `cross3`, `quat_add_mkVec`,
  `quat_zero_eq_mkVec`, `quat_smul_mkVec`, `mkVec_mul_mkVec_cross3`, `ofVec_mul_ofVec_cross3`,
  `quat_one_eq_mkVec`, `quat_inner_eq_coords`, `quat_inner_mkVec`, `quat_norm_mkVec`,
  `quat_norm_eq_sqrt`, `quat_star_mkVec`.
* Section 2.1 ("Algebraic Definitions — Dual-Quaternion Operations"): `primalPart`, `dualPart`,
  `dualQuatMk`, `smul_dualQuatMk`, `dualQuatMk_add`, `dualQuatMk_mul`, `star_dualQuatMk`,
  `dualQuatMk_mul_star`, `normSq_dualQuatMk`, `mem_unitary_dualQuat_iff`, `dualNorm`,
  `dualNorm_sq`, `dualNorm_eq_one_iff`, `erratum_dualQuat_magnitude_missing_sqrt`.
* Section 2.2 ("Algebra in Context — Dual-Quaternion Vector Transformation"):
  `inv_eq_star_of_norm_eq_one`, `val_inv_unitary_dualQuat`, `combinedConj`, `pointDualQuat`,
  `dirDualQuat`, `translationVec`, `rigidDualQuat`, `rigidDualQuatEquiv`, `transformPoint`,
  `mul_pointDualQuat_mul_combinedConj`, `transformPoint_one`, `transformPoint_mul`,
  `transformPoint_inv_cancel`, `transformPoint_neg`, `mul_pointDualQuat_mul_inv`,
  `mul_dirDualQuat_mul_inv`.
* Section 3.2.1 ("Dual-Quaternions Achilles' Heel (Limitations)"): `transformPoint_sub`,
  `norm_transformPoint_sub`, `isometry_transformPoint`, `cross3_transformPoint_sub`,
  `not_exists_unitDualQuat_scale`, `not_exists_unitDualQuat_shear`.

## Formalization Notes

1. **Dual-quaternion addition (`paper.tex`, Section 2.1)**: the compiled text prints the primal
   part of `\zeta_1 + \zeta_2` as `q_{r1} + q_{r1}` rather than `q_{r1} + q_{r2}`. The repaired
   addition law is proved in `dualQuatMk_add`, and `erratum_dualQuat_add_primal_typo` records an
   explicit counterexample of unit dual quaternions violating the printed formula.
2. **Dual-quaternion multiplication (`paper.tex`, Section 2.1)**: the compiled text prints the
   primal part of `\zeta_1 \zeta_2` as `q_{r1} + q_{r2}` rather than `q_{r1} q_{r2}`. The
   repaired multiplication law is proved in `dualQuatMk_mul`, and
   `erratum_dualQuat_mul_primal_typo` records an explicit counterexample of unit dual quaternions
   violating the printed formula.
3. **Dual-quaternion magnitude (`paper.tex`, Section 2.1)**: the compiled text writes
   `||\zeta|| = \zeta \zeta^*`, omitting the square on `||\zeta||^2` (or the square root on
   `\sqrt{\zeta \zeta^*}`) relative to the quaternion magnitude `||q|| = \sqrt{s^2 + ||\vec{v}||^2}`
   defined immediately above. The repaired square-root magnitude is `dualNorm` (with
   `dualNorm_sq`), and `erratum_dualQuat_magnitude_missing_sqrt` records an explicit counterexample
   at `\zeta = 2`.
4. **Rigid point transformation (`paper.tex`, Section 2.2)**: the displayed transformation
   `p' = \hat{\zeta} p \hat{\zeta}^{-1}` omits the dual-conjugate sign flip on the right factor.
   Because `\hat{\zeta}^{-1} = \hat{\zeta}^* = q_r^* + \varepsilon q_d^*` on `unitary ℍ[ℝ[ε]]`,
   `mul_pointDualQuat_mul_inv` shows that `\hat{\zeta} p \hat{\zeta}^{-1}` cancels the
   translational component and acts only by pure rotation, as witnessed concretely by
   `erratum_point_transform_inv_drops_translation`. Rigid point transformation requires the
   combined conjugate `\overline{\hat{\zeta}}^* = q_r^* - \varepsilon q_d^*` (`combinedConj`), as
   established in `mul_pointDualQuat_mul_combinedConj`.
-/

public section

open TrivSqZeroExt DualNumber
open scoped InnerProductSpace Matrix Quaternion

namespace Papers.arxiv_2303_14765

/-! ### 1. Three-Dimensional Cross Product and Quaternion Operations -/

section CrossAndQuaternion

/-- Cross product on `EuclideanSpace ℝ (Fin 3)`, lifted from `Matrix.crossProduct` (`⨯₃`). -/
noncomputable def cross3 (u v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp v)

/-- Explicit definition of `cross3`. -/
theorem cross3_def (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3 u v = WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp v) := by
  rfl

/-- Zeroth coordinate of `cross3 u v`. -/
@[simp, grind =]
theorem cross3_apply_zero (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3 u v 0 = u 1 * v 2 - u 2 * v 1 := by
  simp [cross3_def, cross_apply]

/-- First coordinate of `cross3 u v`. -/
@[simp, grind =]
theorem cross3_apply_one (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3 u v 1 = u 2 * v 0 - u 0 * v 2 := by
  simp [cross3_def, cross_apply]

/-- Second coordinate of `cross3 u v`. -/
@[simp, grind =]
theorem cross3_apply_two (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3 u v 2 = u 0 * v 1 - u 1 * v 0 := by
  simp [cross3_def, cross_apply]

/-- Crossing zero on the left gives zero. -/
@[simp, grind =]
theorem cross3_zero_left (v : EuclideanSpace ℝ (Fin 3)) : cross3 0 v = 0 := by
  ext i
  fin_cases i <;> simp

/-- Crossing zero on the right gives zero. -/
@[simp, grind =]
theorem cross3_zero_right (u : EuclideanSpace ℝ (Fin 3)) : cross3 u 0 = 0 := by
  ext i
  fin_cases i <;> simp

/-- Every vector in `EuclideanSpace ℝ (Fin 3)` has zero cross product with itself. -/
@[simp, grind =]
theorem cross3_self (u : EuclideanSpace ℝ (Fin 3)) : cross3 u u = 0 := by
  ext i
  fin_cases i <;> simp [mul_comm]

/-- Antisymmetry of the three-dimensional cross product: `cross3 u v = -cross3 v u`. -/
theorem cross3_anticomm (u v : EuclideanSpace ℝ (Fin 3)) : cross3 u v = -cross3 v u := by
  ext i
  fin_cases i <;> simp <;> ring

/-- Negating a cross product reverses the operand order: `-cross3 u v = cross3 v u`. -/
theorem neg_cross3 (u v : EuclideanSpace ℝ (Fin 3)) : -cross3 u v = cross3 v u := by
  rw [cross3_anticomm, neg_neg]

/-- Left additivity of `cross3`. -/
theorem cross3_add_left (u₁ u₂ v : EuclideanSpace ℝ (Fin 3)) :
    cross3 (u₁ + u₂) v = cross3 u₁ v + cross3 u₂ v := by
  ext i
  fin_cases i <;> simp <;> ring

/-- Right additivity of `cross3`. -/
theorem cross3_add_right (u v₁ v₂ : EuclideanSpace ℝ (Fin 3)) :
    cross3 u (v₁ + v₂) = cross3 u v₁ + cross3 u v₂ := by
  ext i
  fin_cases i <;> simp <;> ring

/-- Left scalar linearity of `cross3`. -/
theorem cross3_smul_left (c : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3 (c • u) v = c • cross3 u v := by
  ext i
  fin_cases i <;> simp <;> ring

/-- Right scalar linearity of `cross3`. -/
theorem cross3_smul_right (c : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3 u (c • v) = c • cross3 u v := by
  ext i
  fin_cases i <;> simp <;> ring

/-- Left negation of `cross3`. -/
@[simp, grind =]
theorem cross3_neg_left (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3 (-u) v = -cross3 u v := by
  ext i
  fin_cases i <;> simp <;> ring

/-- Right negation of `cross3`. -/
@[simp, grind =]
theorem cross3_neg_right (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3 u (-v) = -cross3 u v := by
  ext i
  fin_cases i <;> simp <;> ring

private lemma inner_fin3_coords (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial]
  ring

private lemma norm_sq_fin3_coords (u : EuclideanSpace ℝ (Fin 3)) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_fin3_coords]
  ring

/-- `cross3 u v` is orthogonal to `u`. -/
@[simp, grind =]
theorem inner_cross3_left (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, cross3 u v⟫_ℝ = 0 := by
  rw [inner_fin3_coords, cross3_apply_zero, cross3_apply_one, cross3_apply_two]
  ring

/-- `cross3 u v` is orthogonal to `v`. -/
@[simp, grind =]
theorem inner_cross3_right (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪v, cross3 u v⟫_ℝ = 0 := by
  rw [inner_fin3_coords, cross3_apply_zero, cross3_apply_one, cross3_apply_two]
  ring

/-- Lagrange's identity relating the norms of the cross product and inner product in `ℝ^3`:
`‖cross3 u v‖ ^ 2 + ⟪u, v⟫_ℝ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2`. -/
theorem norm_cross3_sq_add_inner_sq (u v : EuclideanSpace ℝ (Fin 3)) :
    ‖cross3 u v‖ ^ 2 + ⟪u, v⟫_ℝ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  rw [norm_sq_fin3_coords, norm_sq_fin3_coords, norm_sq_fin3_coords, inner_fin3_coords,
    cross3_apply_zero, cross3_apply_one, cross3_apply_two]
  ring

/-- Vector triple product identity (BAC–CAB rule):
`cross3 u (cross3 v w) = ⟪u, w⟫_ℝ • v - ⟪u, v⟫_ℝ • w`. -/
theorem cross3_cross3 (u v w : EuclideanSpace ℝ (Fin 3)) :
    cross3 u (cross3 v w) = ⟪u, w⟫_ℝ • v - ⟪u, v⟫_ℝ • w := by
  ext i
  fin_cases i <;> simp [inner_fin3_coords] <;> ring

/-- Right-associated vector triple product identity:
`cross3 (cross3 u v) w = ⟪u, w⟫_ℝ • v - ⟪v, w⟫_ℝ • u`. -/
theorem cross3_cross3_left (u v w : EuclideanSpace ℝ (Fin 3)) :
    cross3 (cross3 u v) w = ⟪u, w⟫_ℝ • v - ⟪v, w⟫_ℝ • u := by
  ext i
  fin_cases i <;> simp [inner_fin3_coords] <;> ring

/-- Scalar–vector `ℝ`-linear equivalence `ℍ[ℝ] ≃ₗ[ℝ] ℝ × EuclideanSpace ℝ (Fin 3)`,
identifying `q` with `(q.re, q.vecPart)`. -/
noncomputable def quatScalarVecEquiv : ℍ[ℝ] ≃ₗ[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) where
  toFun q := (q.re, q.vecPart)
  invFun sv := Quaternion.mkVec sv.1 sv.2
  left_inv q := Quaternion.mkVec_re_vecPart q
  right_inv sv := by
    rcases sv with ⟨s, v⟩
    ext <;> simp
  map_add' q₁ q₂ := by
    ext <;> simp
  map_smul' c q := by
    ext <;> simp

/-- Explicit definition of `quatScalarVecEquiv`. -/
theorem quatScalarVecEquiv_def (q : ℍ[ℝ]) :
    quatScalarVecEquiv q = (q.re, q.vecPart) := by
  rfl

/-- Evaluation formula for `quatScalarVecEquiv`. -/
@[simp, grind =]
theorem quatScalarVecEquiv_apply (q : ℍ[ℝ]) :
    quatScalarVecEquiv q = (q.re, q.vecPart) := by
  rfl

/-- Inverse evaluation formula for `quatScalarVecEquiv`. -/
@[simp, grind =]
theorem quatScalarVecEquiv_symm_apply (sv : ℝ × EuclideanSpace ℝ (Fin 3)) :
    quatScalarVecEquiv.symm sv = Quaternion.mkVec sv.1 sv.2 := by
  rfl

/-- Four-scalar coordinate tuple of `Quaternion.mkVec s v` under
`Quaternion.linearIsometryEquivTuple`. -/
@[grind =]
theorem linearIsometryEquivTuple_mkVec (s : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    Quaternion.linearIsometryEquivTuple (Quaternion.mkVec s v) =
      WithLp.toLp 2 ![s, v 0, v 1, v 2] := by
  ext i
  fin_cases i <;> simp [Quaternion.mkVec_def]

/-- Four-scalar coordinate tuple of a real quaternion `q` in terms of its scalar and vector
parts. -/
theorem linearIsometryEquivTuple_eq_coords (q : ℍ[ℝ]) :
    Quaternion.linearIsometryEquivTuple q =
      WithLp.toLp 2 ![q.re, q.vecPart 0, q.vecPart 1, q.vecPart 2] := by
  ext i
  fin_cases i <;> simp [Quaternion.vecPart_def]

/-- Addition of real quaternions in scalar–vector form. -/
theorem quat_add_mkVec (s₁ s₂ : ℝ) (v₁ v₂ : EuclideanSpace ℝ (Fin 3)) :
    Quaternion.mkVec s₁ v₁ + Quaternion.mkVec s₂ v₂ = Quaternion.mkVec (s₁ + s₂) (v₁ + v₂) :=
  Quaternion.mkVec_add s₁ s₂ v₁ v₂

/-- Additive identity of `ℍ[ℝ]` in scalar–vector form. -/
theorem quat_zero_eq_mkVec : (0 : ℍ[ℝ]) = Quaternion.mkVec 0 0 :=
  Quaternion.mkVec_zero.symm

/-- Scalar multiplication on `ℍ[ℝ]` in scalar–vector form. -/
theorem quat_smul_mkVec (k s : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    k • Quaternion.mkVec s v = Quaternion.mkVec (k * s) (k • v) :=
  Quaternion.mkVec_smul k s v

/-- Hamilton/Grassmann product of real quaternions in scalar–vector form using `cross3`. -/
theorem mkVec_mul_mkVec_cross3 (s₁ s₂ : ℝ) (v₁ v₂ : EuclideanSpace ℝ (Fin 3)) :
    Quaternion.mkVec s₁ v₁ * Quaternion.mkVec s₂ v₂ =
      Quaternion.mkVec (s₁ * s₂ - ⟪v₁, v₂⟫_ℝ) (s₁ • v₂ + s₂ • v₁ + cross3 v₁ v₂) := by
  rw [Quaternion.mkVec_mul_mkVec, cross3_def]

/-- Product of two pure real quaternions in scalar–vector form using `cross3`. -/
theorem ofVec_mul_ofVec_cross3 (u v : EuclideanSpace ℝ (Fin 3)) :
    Quaternion.ofVec u * Quaternion.ofVec v = Quaternion.mkVec (-⟪u, v⟫_ℝ) (cross3 u v) := by
  rw [Quaternion.ofVec_mul_ofVec, cross3_def]

/-- Multiplicative identity of `ℍ[ℝ]` in scalar–vector form. -/
theorem quat_one_eq_mkVec : (1 : ℍ[ℝ]) = Quaternion.mkVec 1 0 := by
  ext <;> simp [Quaternion.mkVec_def]

/-- Euclidean dot product on `ℍ[ℝ]` expressed in the four quaternion coordinates. -/
theorem quat_inner_eq_coords (q₁ q₂ : ℍ[ℝ]) :
    ⟪q₁, q₂⟫_ℝ = q₁.imI * q₂.imI + q₁.imJ * q₂.imJ + q₁.imK * q₂.imK + q₁.re * q₂.re := by
  rw [Quaternion.inner_def, QuaternionAlgebra.re_mul, QuaternionAlgebra.re_star,
    QuaternionAlgebra.imI_star, QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star]
  simp only [zero_mul, add_zero]
  ring

/-- Euclidean dot product of real quaternions in scalar–vector form. -/
theorem quat_inner_eq_re_add_vecPart (q₁ q₂ : ℍ[ℝ]) :
    ⟪q₁, q₂⟫_ℝ = q₁.re * q₂.re + ⟪q₁.vecPart, q₂.vecPart⟫_ℝ := by
  rw [quat_inner_eq_coords, inner_fin3_coords]
  simp only [Quaternion.vecPart_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Euclidean dot product on `Quaternion.mkVec` inputs. -/
@[simp, grind =]
theorem quat_inner_mkVec (s₁ s₂ : ℝ) (v₁ v₂ : EuclideanSpace ℝ (Fin 3)) :
    ⟪Quaternion.mkVec s₁ v₁, Quaternion.mkVec s₂ v₂⟫_ℝ = s₁ * s₂ + ⟪v₁, v₂⟫_ℝ := by
  rw [quat_inner_eq_re_add_vecPart, Quaternion.re_mkVec, Quaternion.re_mkVec,
    Quaternion.vecPart_mkVec, Quaternion.vecPart_mkVec]

private lemma quat_normSq_eq_norm_sq (q : ℍ[ℝ]) : Quaternion.normSq q = ‖q‖ ^ 2 := by
  rw [Quaternion.normSq_eq_norm_mul_self, sq]

/-- Euclidean magnitude of `Quaternion.mkVec s v`. -/
theorem quat_norm_mkVec (s : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    ‖Quaternion.mkVec s v‖ = Real.sqrt (s ^ 2 + ‖v‖ ^ 2) := by
  rw [norm_eq_sqrt_real_inner, Quaternion.inner_self, Quaternion.normSq_mkVec]

/-- Euclidean magnitude of a real quaternion `q` in terms of its scalar and vector parts. -/
theorem quat_norm_eq_sqrt (q : ℍ[ℝ]) :
    ‖q‖ = Real.sqrt (q.re ^ 2 + ‖q.vecPart‖ ^ 2) := by
  conv_lhs => rw [← Quaternion.mkVec_re_vecPart q]
  exact quat_norm_mkVec q.re q.vecPart

/-- A real quaternion belongs to `unitary ℍ[ℝ]` if and only if its Euclidean norm equals `1`. -/
theorem mem_unitary_quat_iff (q : ℍ[ℝ]) : q ∈ unitary ℍ[ℝ] ↔ ‖q‖ = 1 := by
  rw [Quaternion.mem_unitary_iff_normSq_eq_one, quat_normSq_eq_norm_sq, sq_eq_one_iff]
  exact ⟨fun h ↦ h.resolve_right (by linarith [norm_nonneg q]), fun h ↦ Or.inl h⟩

/-- Every element of `unitary ℍ[ℝ]` has Euclidean norm `1`. -/
@[grind =]
theorem norm_unitary_quat (q : unitary ℍ[ℝ]) : ‖q.val‖ = 1 :=
  (mem_unitary_quat_iff q.val).mp q.prop

/-- Quaternion conjugate in scalar–vector form. -/
theorem quat_star_mkVec (s : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    star (Quaternion.mkVec s v) = Quaternion.mkVec s (-v) :=
  Quaternion.star_mkVec s v

end CrossAndQuaternion

/-! ### 2. Dual-Quaternion Operations, Study's Quadric, and Errata 1–2 -/

section DualQuaternionOps

/-- Primal (real quaternion) component of a dual quaternion `ζ : ℍ[ℝ[ε]]`. -/
def primalPart (ζ : ℍ[ℝ[ε]]) : ℍ[ℝ] :=
  (Quaternion.dualNumberEquiv ζ).fst

/-- Explicit definition of `primalPart`. -/
theorem primalPart_def (ζ : ℍ[ℝ[ε]]) :
    primalPart ζ = (Quaternion.dualNumberEquiv ζ).fst := by
  rfl

/-- Dual (infinitesimal quaternion) component of a dual quaternion `ζ : ℍ[ℝ[ε]]`. -/
def dualPart (ζ : ℍ[ℝ[ε]]) : ℍ[ℝ] :=
  (Quaternion.dualNumberEquiv ζ).snd

/-- Explicit definition of `dualPart`. -/
theorem dualPart_def (ζ : ℍ[ℝ[ε]]) :
    dualPart ζ = (Quaternion.dualNumberEquiv ζ).snd := by
  rfl

/-- Construct the dual quaternion `qr + ε qd` in `ℍ[ℝ[ε]]` from primal and dual quaternions
`qr, qd : ℍ[ℝ]`. -/
def dualQuatMk (qr qd : ℍ[ℝ]) : ℍ[ℝ[ε]] :=
  Quaternion.dualNumberEquiv.symm (TrivSqZeroExt.inl qr + TrivSqZeroExt.inr qd)

/-- Explicit definition of `dualQuatMk`. -/
theorem dualQuatMk_def (qr qd : ℍ[ℝ]) :
    dualQuatMk qr qd =
      Quaternion.dualNumberEquiv.symm (TrivSqZeroExt.inl qr + TrivSqZeroExt.inr qd) := by
  rfl

/-- Primal part of `dualQuatMk qr qd` is `qr`. -/
@[simp, grind =]
theorem primalPart_dualQuatMk (qr qd : ℍ[ℝ]) :
    primalPart (dualQuatMk qr qd) = qr := by
  rw [primalPart_def, dualQuatMk_def, AlgEquiv.apply_symm_apply]
  simp

/-- Dual part of `dualQuatMk qr qd` is `qd`. -/
@[simp, grind =]
theorem dualPart_dualQuatMk (qr qd : ℍ[ℝ]) :
    dualPart (dualQuatMk qr qd) = qd := by
  rw [dualPart_def, dualQuatMk_def, AlgEquiv.apply_symm_apply]
  simp

/-- Every dual quaternion decomposes uniquely as `dualQuatMk (primalPart ζ) (dualPart ζ)`. -/
@[simp, grind =]
theorem dualQuatMk_primalPart_dualPart (ζ : ℍ[ℝ[ε]]) :
    dualQuatMk (primalPart ζ) (dualPart ζ) = ζ := by
  rw [dualQuatMk_def, primalPart_def, dualPart_def]
  apply Quaternion.dualNumberEquiv.injective
  rw [AlgEquiv.apply_symm_apply]
  ext1 <;> simp

/-- Injectivity of `dualQuatMk` in both quaternion components. -/
theorem dualQuatMk_inj {qr₁ qr₂ qd₁ qd₂ : ℍ[ℝ]} :
    dualQuatMk qr₁ qd₁ = dualQuatMk qr₂ qd₂ ↔ qr₁ = qr₂ ∧ qd₁ = qd₂ := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h₁, h₂⟩ ↦ by rw [h₁, h₂]⟩
  · simpa only [primalPart_dualQuatMk] using congrArg primalPart h
  · simpa only [dualPart_dualQuatMk] using congrArg dualPart h

/-- Extensionality for dual quaternions via `primalPart` and `dualPart`. -/
@[ext]
theorem dualQuatMk_ext {ζ₁ ζ₂ : ℍ[ℝ[ε]]} (h₁ : primalPart ζ₁ = primalPart ζ₂)
    (h₂ : dualPart ζ₁ = dualPart ζ₂) : ζ₁ = ζ₂ := by
  rw [← dualQuatMk_primalPart_dualPart ζ₁, ← dualQuatMk_primalPart_dualPart ζ₂, h₁, h₂]

/-- Zero dual quaternion equals `dualQuatMk 0 0`. -/
@[simp, grind =]
theorem dualQuatMk_zero : dualQuatMk 0 0 = 0 := by
  rw [dualQuatMk_def, inl_zero, inr_zero, add_zero, map_zero]

/-- Multiplicative identity dual quaternion equals `dualQuatMk 1 0`. -/
@[simp, grind =]
theorem dualQuatMk_one : dualQuatMk 1 0 = 1 := by
  rw [dualQuatMk_def, inr_zero, add_zero]
  exact map_one Quaternion.dualNumberEquiv.symm

/-- Primal part of `0 : ℍ[ℝ[ε]]` is `0`. -/
@[simp, grind =]
theorem primalPart_zero : primalPart 0 = 0 := by
  rw [primalPart_def, map_zero, fst_zero]

/-- Dual part of `0 : ℍ[ℝ[ε]]` is `0`. -/
@[simp, grind =]
theorem dualPart_zero : dualPart 0 = 0 := by
  rw [dualPart_def, map_zero, snd_zero]

/-- Primal part of `1 : ℍ[ℝ[ε]]` is `1`. -/
@[simp, grind =]
theorem primalPart_one : primalPart 1 = 1 := by
  rw [primalPart_def, map_one, fst_one]

/-- Dual part of `1 : ℍ[ℝ[ε]]` is `0`. -/
@[simp, grind =]
theorem dualPart_one : dualPart 1 = 0 := by
  rw [dualPart_def, map_one, snd_one]

/-- Primal part of a sum is the sum of the primal parts. -/
@[simp, grind =]
theorem primalPart_add (ζ₁ ζ₂ : ℍ[ℝ[ε]]) :
    primalPart (ζ₁ + ζ₂) = primalPart ζ₁ + primalPart ζ₂ := by
  rw [primalPart_def, map_add, fst_add]; rfl

/-- Dual part of a sum is the sum of the dual parts. -/
@[simp, grind =]
theorem dualPart_add (ζ₁ ζ₂ : ℍ[ℝ[ε]]) :
    dualPart (ζ₁ + ζ₂) = dualPart ζ₁ + dualPart ζ₂ := by
  rw [dualPart_def, map_add, snd_add]; rfl

/-- Primal part of `-ζ` is `-primalPart ζ`. -/
@[simp, grind =]
theorem primalPart_neg (ζ : ℍ[ℝ[ε]]) : primalPart (-ζ) = -primalPart ζ := by
  rw [primalPart_def, map_neg, fst_neg]; rfl

/-- Dual part of `-ζ` is `-dualPart ζ`. -/
@[simp, grind =]
theorem dualPart_neg (ζ : ℍ[ℝ[ε]]) : dualPart (-ζ) = -dualPart ζ := by
  rw [dualPart_def, map_neg, snd_neg]; rfl

/-- Primal part of a difference is the difference of the primal parts. -/
@[simp, grind =]
theorem primalPart_sub (ζ₁ ζ₂ : ℍ[ℝ[ε]]) :
    primalPart (ζ₁ - ζ₂) = primalPart ζ₁ - primalPart ζ₂ := by
  rw [primalPart_def, map_sub, fst_sub]; rfl

/-- Dual part of a difference is the difference of the dual parts. -/
@[simp, grind =]
theorem dualPart_sub (ζ₁ ζ₂ : ℍ[ℝ[ε]]) :
    dualPart (ζ₁ - ζ₂) = dualPart ζ₁ - dualPart ζ₂ := by
  rw [dualPart_def, map_sub, snd_sub]; rfl

/-- Primal part commutes with real scalar multiplication. -/
@[simp, grind =]
theorem primalPart_smul (s : ℝ) (ζ : ℍ[ℝ[ε]]) :
    primalPart (s • ζ) = s • primalPart ζ := by
  rw [primalPart_def, map_smul, fst_smul]; rfl

/-- Dual part commutes with real scalar multiplication. -/
@[simp, grind =]
theorem dualPart_smul (s : ℝ) (ζ : ℍ[ℝ[ε]]) :
    dualPart (s • ζ) = s • dualPart ζ := by
  rw [dualPart_def, map_smul, snd_smul]; rfl

/-- Primal part of a product is the product of the primal parts. -/
@[simp, grind =]
theorem primalPart_mul (ζ₁ ζ₂ : ℍ[ℝ[ε]]) :
    primalPart (ζ₁ * ζ₂) = primalPart ζ₁ * primalPart ζ₂ := by
  rw [primalPart_def, map_mul, fst_mul]; rfl

/-- Dual part of a product satisfies the Leibniz rule
`primalPart ζ₁ * dualPart ζ₂ + dualPart ζ₁ * primalPart ζ₂`. -/
@[simp, grind =]
theorem dualPart_mul (ζ₁ ζ₂ : ℍ[ℝ[ε]]) :
    dualPart (ζ₁ * ζ₂) = primalPart ζ₁ * dualPart ζ₂ + dualPart ζ₁ * primalPart ζ₂ := by
  rw [dualPart_def, map_mul, DualNumber.snd_mul]; rfl

/-- Primal part of `star ζ` is `star (primalPart ζ)`. -/
@[simp, grind =]
theorem primalPart_star (ζ : ℍ[ℝ[ε]]) :
    primalPart (star ζ) = star (primalPart ζ) := by
  ext <;> simp [primalPart_def]

/-- Dual part of `star ζ` is `star (dualPart ζ)`. -/
@[simp, grind =]
theorem dualPart_star (ζ : ℍ[ℝ[ε]]) :
    dualPart (star ζ) = star (dualPart ζ) := by
  ext <;> simp [dualPart_def]

/-- Primal part of a coerced dual number `z : ℝ[ε]` in `ℍ[ℝ[ε]]` is `z.fst : ℍ[ℝ]`. -/
@[simp, grind =]
theorem primalPart_coe_dualNumber (z : ℝ[ε]) :
    primalPart (z : ℍ[ℝ[ε]]) = (z.fst : ℍ[ℝ]) := by
  ext <;> rfl

/-- Dual part of a coerced dual number `z : ℝ[ε]` in `ℍ[ℝ[ε]]` is `z.snd : ℍ[ℝ]`. -/
@[simp, grind =]
theorem dualPart_coe_dualNumber (z : ℝ[ε]) :
    dualPart (z : ℍ[ℝ[ε]]) = (z.snd : ℍ[ℝ]) := by
  ext <;> rfl

/-- `dualQuatMk` of scalar-coerced dual-number coordinates equals the coercion `(z : ℍ[ℝ[ε]])`. -/
@[simp, grind =]
theorem dualQuatMk_coe_dualNumber (z : ℝ[ε]) :
    dualQuatMk (z.fst : ℍ[ℝ]) (z.snd : ℍ[ℝ]) = (z : ℍ[ℝ[ε]]) := by
  apply dualQuatMk_ext <;> simp

/-- Primal part of dual-number scalar multiplication `z • ζ` on `ℍ[ℝ[ε]]`. -/
@[simp, grind =]
theorem primalPart_dualNumber_smul (z : ℝ[ε]) (ζ : ℍ[ℝ[ε]]) :
    primalPart (z • ζ) = z.fst • primalPart ζ := by
  have hz : primalPart (algebraMap ℝ[ε] ℍ[ℝ[ε]] z) = (z.fst : ℍ[ℝ]) := by ext <;> rfl
  rw [Algebra.smul_def, primalPart_mul, hz]
  ext <;> simp

/-- Dual part of dual-number scalar multiplication `z • ζ` on `ℍ[ℝ[ε]]`. -/
@[simp, grind =]
theorem dualPart_dualNumber_smul (z : ℝ[ε]) (ζ : ℍ[ℝ[ε]]) :
    dualPart (z • ζ) = z.fst • dualPart ζ + z.snd • primalPart ζ := by
  have hz1 : primalPart (algebraMap ℝ[ε] ℍ[ℝ[ε]] z) = (z.fst : ℍ[ℝ]) := by ext <;> rfl
  have hz2 : dualPart (algebraMap ℝ[ε] ℍ[ℝ[ε]] z) = (z.snd : ℍ[ℝ]) := by ext <;> rfl
  rw [Algebra.smul_def, dualPart_mul, hz1, hz2]
  ext <;> simp

/-- Eight-scalar `ℝ`-linear equivalence
`ℍ[ℝ[ε]] ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)` decomposing a dual
quaternion into the four primal and four dual scalar coordinates. -/
noncomputable def dualQuatEightScalarEquiv :
    ℍ[ℝ[ε]] ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) where
  toFun ζ :=
    (Quaternion.linearIsometryEquivTuple (primalPart ζ),
      Quaternion.linearIsometryEquivTuple (dualPart ζ))
  invFun p :=
    dualQuatMk (Quaternion.linearIsometryEquivTuple.symm p.1)
      (Quaternion.linearIsometryEquivTuple.symm p.2)
  left_inv ζ := by
    simp only [LinearIsometryEquiv.symm_apply_apply, dualQuatMk_primalPart_dualPart]
  right_inv p := by
    rcases p with ⟨p₁, p₂⟩
    refine Prod.ext ?_ ?_ <;> (ext i; fin_cases i <;> simp)
  map_add' ζ₁ ζ₂ := by
    refine Prod.ext ?_ ?_ <;> (ext i; fin_cases i <;> simp)
  map_smul' s ζ := by
    refine Prod.ext ?_ ?_ <;> (ext i; fin_cases i <;> simp)

/-- Explicit definition of `dualQuatEightScalarEquiv`. -/
theorem dualQuatEightScalarEquiv_def (ζ : ℍ[ℝ[ε]]) :
    dualQuatEightScalarEquiv ζ =
      (Quaternion.linearIsometryEquivTuple (primalPart ζ),
        Quaternion.linearIsometryEquivTuple (dualPart ζ)) := by
  rfl

/-- Evaluation formula for `dualQuatEightScalarEquiv`. -/
@[simp, grind =]
theorem dualQuatEightScalarEquiv_apply (ζ : ℍ[ℝ[ε]]) :
    dualQuatEightScalarEquiv ζ =
      (Quaternion.linearIsometryEquivTuple (primalPart ζ),
        Quaternion.linearIsometryEquivTuple (dualPart ζ)) := by
  rfl

/-- Inverse evaluation formula for `dualQuatEightScalarEquiv`. -/
@[simp, grind =]
theorem dualQuatEightScalarEquiv_symm_apply
    (p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
    dualQuatEightScalarEquiv.symm p =
      dualQuatMk (Quaternion.linearIsometryEquivTuple.symm p.1)
        (Quaternion.linearIsometryEquivTuple.symm p.2) := by
  rfl

/-- Real scalar multiplication in `dualQuatMk` form. -/
@[simp, grind =]
theorem smul_dualQuatMk (s : ℝ) (qr qd : ℍ[ℝ]) :
    s • dualQuatMk qr qd = dualQuatMk (s • qr) (s • qd) := by
  apply dualQuatMk_ext <;> simp

/-- Negation in `dualQuatMk` form. -/
@[simp, grind =]
theorem neg_dualQuatMk (qr qd : ℍ[ℝ]) :
    -dualQuatMk qr qd = dualQuatMk (-qr) (-qd) := by
  apply dualQuatMk_ext <;> simp

/-- Subtraction in `dualQuatMk` form. -/
@[simp, grind =]
theorem sub_dualQuatMk (qr₁ qd₁ qr₂ qd₂ : ℍ[ℝ]) :
    dualQuatMk qr₁ qd₁ - dualQuatMk qr₂ qd₂ = dualQuatMk (qr₁ - qr₂) (qd₁ - qd₂) := by
  apply dualQuatMk_ext <;> simp

/-- Addition of dual quaternions in `dualQuatMk` form. -/
@[simp, grind =]
theorem dualQuatMk_add (qr₁ qd₁ qr₂ qd₂ : ℍ[ℝ]) :
    dualQuatMk qr₁ qd₁ + dualQuatMk qr₂ qd₂ = dualQuatMk (qr₁ + qr₂) (qd₁ + qd₂) := by
  apply dualQuatMk_ext <;> simp

/-- Concrete counterexample of unit dual quaternions refuting the `q_{r1} + q_{r1}` primal-part
addition misprint: `ζ₁ = i` and `ζ₂ = 1` satisfy
`ζ₁ + ζ₂ ≠ (q_{r1} + q_{r1}) + ε (q_{d1} + q_{d2})`. -/
theorem erratum_dualQuat_add_primal_typo :
    let ζ₁ : ℍ[ℝ[ε]] := dualQuatMk ⟨0, 1, 0, 0⟩ 0
    let ζ₂ : ℍ[ℝ[ε]] := 1
    ζ₁ ∈ unitary ℍ[ℝ[ε]] ∧ ζ₂ ∈ unitary ℍ[ℝ[ε]] ∧
      ζ₁ + ζ₂ ≠ dualQuatMk (primalPart ζ₁ + primalPart ζ₁) (dualPart ζ₁ + dualPart ζ₂) := by
  intro ζ₁ ζ₂
  refine ⟨?_, one_mem (unitary ℍ[ℝ[ε]]), ?_⟩
  · rw [Quaternion.mem_unitary_dualNumber_iff]
    simp only [ζ₁, ← primalPart_def, ← dualPart_def, primalPart_dualQuatMk, dualPart_dualQuatMk]
    norm_num [Quaternion.normSq_def']
  · intro h
    have hre := congrArg (fun x ↦ (primalPart x).re) h
    simp only [ζ₁, ζ₂, primalPart_add, primalPart_dualQuatMk, primalPart_one,
      QuaternionAlgebra.re_add, QuaternionAlgebra.re_one] at hre
    norm_num at hre

/-- Multiplication of dual quaternions in `dualQuatMk` form. -/
@[simp, grind =]
theorem dualQuatMk_mul (qr₁ qd₁ qr₂ qd₂ : ℍ[ℝ]) :
    dualQuatMk qr₁ qd₁ * dualQuatMk qr₂ qd₂ =
      dualQuatMk (qr₁ * qr₂) (qr₁ * qd₂ + qd₁ * qr₂) := by
  apply dualQuatMk_ext <;> simp

/-- Concrete counterexample of unit dual quaternions refuting the `q_{r1} + q_{r2}` primal-part
multiplication misprint: `ζ₁ = 1` and `ζ₂ = 1` satisfy
`ζ₁ * ζ₂ ≠ (q_{r1} + q_{r2}) + ε (q_{r1} q_{d2} + q_{d1} q_{r2})`. -/
theorem erratum_dualQuat_mul_primal_typo :
    let ζ₁ : ℍ[ℝ[ε]] := 1
    let ζ₂ : ℍ[ℝ[ε]] := 1
    ζ₁ ∈ unitary ℍ[ℝ[ε]] ∧ ζ₂ ∈ unitary ℍ[ℝ[ε]] ∧
      ζ₁ * ζ₂ ≠
        dualQuatMk (primalPart ζ₁ + primalPart ζ₂)
          (primalPart ζ₁ * dualPart ζ₂ + dualPart ζ₁ * primalPart ζ₂) := by
  intro ζ₁ ζ₂
  refine ⟨one_mem (unitary ℍ[ℝ[ε]]), one_mem (unitary ℍ[ℝ[ε]]), ?_⟩
  intro h
  have hre := congrArg (fun x ↦ (primalPart x).re) h
  simp only [ζ₁, ζ₂, mul_one, primalPart_one, primalPart_dualQuatMk, QuaternionAlgebra.re_add,
    QuaternionAlgebra.re_one] at hre
  norm_num at hre

/-- Quaternion conjugation of dual quaternions in `dualQuatMk` form. -/
@[simp, grind =]
theorem star_dualQuatMk (qr qd : ℍ[ℝ]) :
    star (dualQuatMk qr qd) = dualQuatMk (star qr) (star qd) := by
  apply dualQuatMk_ext <;> simp

/-- Product `ζ * star ζ` in `dualQuatMk` form equals `‖qr‖ ^ 2 + ε (2 * ⟪qr, qd⟫_ℝ)`. -/
theorem dualQuatMk_mul_star (qr qd : ℍ[ℝ]) :
    dualQuatMk qr qd * star (dualQuatMk qr qd) =
      dualQuatMk (‖qr‖ ^ 2 : ℝ) (2 * ⟪qr, qd⟫_ℝ : ℝ) := by
  rw [star_dualQuatMk, dualQuatMk_mul]
  congr 1
  · rw [Quaternion.self_mul_star, quat_normSq_eq_norm_sq]
  · ext <;> simp [Quaternion.inner_def] <;> ring

/-- Reduced norm `Quaternion.normSq` of `dualQuatMk qr qd` equals
`TrivSqZeroExt.inl (‖qr‖ ^ 2) + TrivSqZeroExt.inr (2 * ⟪qr, qd⟫_ℝ)`. -/
theorem normSq_dualQuatMk (qr qd : ℍ[ℝ]) :
    Quaternion.normSq (dualQuatMk qr qd) =
      TrivSqZeroExt.inl (‖qr‖ ^ 2) + TrivSqZeroExt.inr (2 * ⟪qr, qd⟫_ℝ) := by
  have h := (Quaternion.self_mul_star (dualQuatMk qr qd)).symm.trans (dualQuatMk_mul_star qr qd)
  have h1 := congrArg (fun x ↦ (primalPart x).re) h
  have h2 := congrArg (fun x ↦ (dualPart x).re) h
  simp only [primalPart_dualQuatMk, dualPart_dualQuatMk] at h1 h2
  change (Quaternion.normSq (dualQuatMk qr qd)).fst = ‖qr‖ ^ 2 at h1
  change (Quaternion.normSq (dualQuatMk qr qd)).snd = 2 * ⟪qr, qd⟫_ℝ at h2
  exact TrivSqZeroExt.ext (by simpa using h1) (by simpa using h2)

/-- Study's quadric criterion for `ℍ[ℝ[ε]]`: `ζ ∈ unitary ℍ[ℝ[ε]]` if and only if
`‖primalPart ζ‖ = 1` and `⟪primalPart ζ, dualPart ζ⟫_ℝ = 0`. -/
theorem mem_unitary_dualQuat_iff (ζ : ℍ[ℝ[ε]]) :
    ζ ∈ unitary ℍ[ℝ[ε]] ↔ ‖primalPart ζ‖ = 1 ∧ ⟪primalPart ζ, dualPart ζ⟫_ℝ = 0 := by
  rw [Quaternion.mem_unitary_iff_normSq_eq_one]
  conv_lhs => rw [← dualQuatMk_primalPart_dualPart ζ, normSq_dualQuatMk]
  rw [TrivSqZeroExt.ext_iff, fst_add, fst_inl, fst_inr, add_zero, fst_one,
    snd_add, snd_inl, snd_inr, zero_add, snd_one, sq_eq_one_iff, mul_eq_zero]
  constructor
  · rintro ⟨h1 | h1, h2 | h2⟩
    · norm_num at h2
    · exact ⟨h1, h2⟩
    · linarith [norm_nonneg (primalPart ζ)]
    · linarith [norm_nonneg (primalPart ζ)]
  · rintro ⟨h1, h2⟩
    exact ⟨Or.inl h1, Or.inr h2⟩

/-- Study's quadric criterion for `dualQuatMk qr qd`. -/
@[grind =]
theorem mem_unitary_dualQuatMk_iff (qr qd : ℍ[ℝ]) :
    dualQuatMk qr qd ∈ unitary ℍ[ℝ[ε]] ↔ ‖qr‖ = 1 ∧ ⟪qr, qd⟫_ℝ = 0 := by
  rw [mem_unitary_dualQuat_iff, primalPart_dualQuatMk, dualPart_dualQuatMk]

/-- Unit norm on `ℍ[ℝ]` expressed via scalar and vector parts:
`‖q‖ = 1 ↔ q.re ^ 2 + ‖q.vecPart‖ ^ 2 = 1`. -/
theorem norm_quat_eq_one_iff (q : ℍ[ℝ]) :
    ‖q‖ = 1 ↔ q.re ^ 2 + ‖q.vecPart‖ ^ 2 = 1 := by
  rw [quat_norm_eq_sqrt]
  constructor
  · intro h
    have hsq := congrArg (· ^ 2) h
    rw [Real.sq_sqrt (by positivity), one_pow] at hsq
    exact hsq
  · intro h
    rw [h, Real.sqrt_one]

/-- Unit-norm condition on `primalPart ζ` expanded in scalar and vector parts. -/
theorem norm_primalPart_eq_one_iff (ζ : ℍ[ℝ[ε]]) :
    ‖primalPart ζ‖ = 1 ↔ (primalPart ζ).re ^ 2 + ‖(primalPart ζ).vecPart‖ ^ 2 = 1 :=
  norm_quat_eq_one_iff (primalPart ζ)

/-- Study orthogonality condition `⟪primalPart ζ, dualPart ζ⟫_ℝ = 0` expanded in scalar and
vector parts. -/
theorem inner_primalPart_dualPart_eq_zero_iff (ζ : ℍ[ℝ[ε]]) :
    ⟪primalPart ζ, dualPart ζ⟫_ℝ = 0 ↔
      (primalPart ζ).re * (dualPart ζ).re + ⟪(primalPart ζ).vecPart, (dualPart ζ).vecPart⟫_ℝ =
        0 := by
  rw [quat_inner_eq_re_add_vecPart]

/-- Dual-number magnitude `‖primalPart ζ‖ + ε (⟪primalPart ζ, dualPart ζ⟫_ℝ / ‖primalPart ζ‖)` of
a dual quaternion `ζ : ℍ[ℝ[ε]]`. -/
noncomputable def dualNorm (ζ : ℍ[ℝ[ε]]) : ℝ[ε] :=
  TrivSqZeroExt.inl ‖primalPart ζ‖ +
    TrivSqZeroExt.inr (⟪primalPart ζ, dualPart ζ⟫_ℝ / ‖primalPart ζ‖)

/-- Explicit definition of `dualNorm`. -/
theorem dualNorm_def (ζ : ℍ[ℝ[ε]]) :
    dualNorm ζ =
      TrivSqZeroExt.inl ‖primalPart ζ‖ +
        TrivSqZeroExt.inr (⟪primalPart ζ, dualPart ζ⟫_ℝ / ‖primalPart ζ‖) := by
  rfl

/-- Primal part of `dualNorm ζ` is `‖primalPart ζ‖`. -/
@[simp, grind =]
theorem fst_dualNorm (ζ : ℍ[ℝ[ε]]) : (dualNorm ζ).fst = ‖primalPart ζ‖ := by
  simp [dualNorm_def]

/-- Dual part of `dualNorm ζ` is `⟪primalPart ζ, dualPart ζ⟫_ℝ / ‖primalPart ζ‖`. -/
@[simp, grind =]
theorem snd_dualNorm (ζ : ℍ[ℝ[ε]]) :
    (dualNorm ζ).snd = ⟪primalPart ζ, dualPart ζ⟫_ℝ / ‖primalPart ζ‖ := by
  simp [dualNorm_def]

/-- Whenever `primalPart ζ ≠ 0`, the square of `dualNorm ζ` equals the dual-number norm squared
`Quaternion.normSq ζ = ζ * star ζ`. -/
theorem dualNorm_sq {ζ : ℍ[ℝ[ε]]} (hζ : primalPart ζ ≠ 0) :
    dualNorm ζ ^ 2 = Quaternion.normSq ζ := by
  have hn : ‖primalPart ζ‖ ≠ 0 := norm_ne_zero_iff.mpr hζ
  conv_rhs => rw [← dualQuatMk_primalPart_dualPart ζ, normSq_dualQuatMk]
  apply TrivSqZeroExt.ext
  · simp [sq]
  · simp only [sq, DualNumber.snd_mul, fst_dualNorm, snd_dualNorm, snd_add, snd_inl, snd_inr,
      zero_add]
    rw [mul_div_cancel₀ _ hn, div_mul_cancel₀ _ hn, ← two_mul]

/-- A dual quaternion has unit dual norm (`dualNorm ζ = 1`) if and only if it belongs to
`unitary ℍ[ℝ[ε]]`. -/
theorem dualNorm_eq_one_iff (ζ : ℍ[ℝ[ε]]) :
    dualNorm ζ = 1 ↔ ζ ∈ unitary ℍ[ℝ[ε]] := by
  rw [TrivSqZeroExt.ext_iff, fst_dualNorm, snd_dualNorm, fst_one, snd_one,
    mem_unitary_dualQuat_iff]
  constructor
  · rintro ⟨h1, h2⟩
    rw [h1, div_one] at h2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2, zero_div]
    exact ⟨rfl, rfl⟩

/-- Every unit dual quaternion has `dualNorm ζ.val = 1`. -/
@[simp, grind =]
theorem dualNorm_unitary (ζ : unitary ℍ[ℝ[ε]]) : dualNorm ζ.val = 1 :=
  (dualNorm_eq_one_iff ζ.val).mpr ζ.prop

/-- Every unit dual quaternion has unit-norm primal part `‖primalPart ζ.val‖ = 1`. -/
@[simp, grind =]
theorem norm_primalPart_unitary (ζ : unitary ℍ[ℝ[ε]]) : ‖primalPart ζ.val‖ = 1 :=
  ((mem_unitary_dualQuat_iff ζ.val).mp ζ.prop).1

/-- Every unit dual quaternion satisfies `⟪primalPart ζ.val, dualPart ζ.val⟫_ℝ = 0`. -/
@[simp, grind =]
theorem inner_primalPart_dualPart_unitary (ζ : unitary ℍ[ℝ[ε]]) :
    ⟪primalPart ζ.val, dualPart ζ.val⟫_ℝ = 0 :=
  ((mem_unitary_dualQuat_iff ζ.val).mp ζ.prop).2

/-- The primal part of any unit dual quaternion lies in `unitary ℍ[ℝ]`. -/
theorem primalPart_mem_unitary (ζ : unitary ℍ[ℝ[ε]]) : primalPart ζ.val ∈ unitary ℍ[ℝ] :=
  (mem_unitary_quat_iff _).mpr (norm_primalPart_unitary ζ)

/-- Concrete counterexample refuting the un-rooted magnitude formula `‖ζ‖ = ζ ζ^*`: for
`ζ = dualQuatMk 2 0`, the square-root magnitude is `dualNorm ζ = 2` (matching `‖(2 : ℍ[ℝ])‖ = 2`),
whereas `Quaternion.normSq ζ = 4` (`ζ * star ζ = 4`), so `dualNorm ζ ≠ Quaternion.normSq ζ` and
dividing `ζ` by `4` yields `dualQuatMk (1 / 2) 0 ∉ unitary ℍ[ℝ[ε]]`. -/
theorem erratum_dualQuat_magnitude_missing_sqrt :
    let ζ : ℍ[ℝ[ε]] := dualQuatMk (2 : ℍ[ℝ]) 0
    ‖(2 : ℍ[ℝ])‖ = 2 ∧
      dualNorm ζ = (2 : ℝ[ε]) ∧
      Quaternion.normSq ζ = (4 : ℝ[ε]) ∧
      ζ * star ζ = (4 : ℍ[ℝ[ε]]) ∧
      dualNorm ζ ≠ Quaternion.normSq ζ ∧
      (1 / 4 : ℝ) • ζ ∉ unitary ℍ[ℝ[ε]] := by
  intro ζ
  have hnorm2 : ‖(2 : ℍ[ℝ])‖ = 2 := by
    rw [show (2 : ℍ[ℝ]) = ((2 : ℝ) : ℍ[ℝ]) by norm_cast, Quaternion.norm_coe]
    norm_num
  have hd : dualNorm ζ = (2 : ℝ[ε]) := by
    apply TrivSqZeroExt.ext
    · simp [ζ, hnorm2, show (2 : ℝ[ε]) = (1 : ℝ[ε]) + 1 by norm_num]; norm_num
    · simp [ζ, show (2 : ℝ[ε]) = (1 : ℝ[ε]) + 1 by norm_num]
  have hsq : Quaternion.normSq ζ = (4 : ℝ[ε]) := by
    have h4 : (4 : ℝ[ε]) = (1 : ℝ[ε]) + 1 + 1 + 1 := by norm_num
    apply TrivSqZeroExt.ext
    · simp [ζ, normSq_dualQuatMk, hnorm2, h4]; norm_num
    · simp [ζ, normSq_dualQuatMk, h4]
  have hmul : ζ * star ζ = (4 : ℍ[ℝ[ε]]) := by
    rw [Quaternion.self_mul_star, hsq]
    rfl
  refine ⟨hnorm2, hd, hsq, hmul, ?_, ?_⟩
  · rw [hd, hsq]
    intro hEq
    have hf := congrArg TrivSqZeroExt.fst hEq
    rw [show (2 : ℝ[ε]) = (1 : ℝ[ε]) + 1 by norm_num,
      show (4 : ℝ[ε]) = (1 : ℝ[ε]) + 1 + 1 + 1 by norm_num] at hf
    simp only [fst_add, fst_one] at hf
    norm_num at hf
  · rw [mem_unitary_dualQuat_iff, primalPart_smul, primalPart_dualQuatMk, norm_smul,
      Real.norm_eq_abs, hnorm2]
    rintro ⟨h1, _⟩
    norm_num at h1

end DualQuaternionOps

/-! ### 3. Unit Inverses, Combined Conjugation, Rigid Parameterization, and Point Action -/

section RigidTransformations

/-- The multiplicative inverse of a unit real quaternion equals its conjugate. -/
theorem inv_eq_star_of_norm_eq_one {q : ℍ[ℝ]} (hq : ‖q‖ = 1) : q⁻¹ = star q := by
  have hns : Quaternion.normSq q = 1 := by
    rw [quat_normSq_eq_norm_sq, hq, one_pow]
  rw [Quaternion.inv_def, hns, inv_one, one_smul]

/-- The underlying value of `(q⁻¹ : unitary ℍ[ℝ])` is `star q.val`. -/
@[simp, grind =]
theorem val_inv_unitary_quat (q : unitary ℍ[ℝ]) : (q⁻¹ : unitary ℍ[ℝ]).val = star q.val :=
  rfl

/-- The inverse of a unit dual quaternion has underlying dual quaternion `star ζ.val`. -/
@[simp, grind =]
theorem val_inv_unitary_dualQuat (ζ : unitary ℍ[ℝ[ε]]) :
    (ζ⁻¹ : unitary ℍ[ℝ[ε]]).val = star ζ.val :=
  rfl

/-- Combined (screw) conjugation on `ℍ[ℝ[ε]]`, mapping `qr + ε qd` to `star qr - ε star qd`. -/
def combinedConj (ζ : ℍ[ℝ[ε]]) : ℍ[ℝ[ε]] :=
  dualQuatMk (star (primalPart ζ)) (-star (dualPart ζ))

/-- Explicit definition of `combinedConj`. -/
theorem combinedConj_def (ζ : ℍ[ℝ[ε]]) :
    combinedConj ζ = dualQuatMk (star (primalPart ζ)) (-star (dualPart ζ)) := by
  rfl

/-- Combined conjugation on `dualQuatMk qr qd`. -/
@[simp, grind =]
theorem combinedConj_dualQuatMk (qr qd : ℍ[ℝ]) :
    combinedConj (dualQuatMk qr qd) = dualQuatMk (star qr) (-star qd) := by
  rw [combinedConj_def, primalPart_dualQuatMk, dualPart_dualQuatMk]

/-- Primal part of `combinedConj ζ` is `star (primalPart ζ)`. -/
@[simp, grind =]
theorem primalPart_combinedConj (ζ : ℍ[ℝ[ε]]) :
    primalPart (combinedConj ζ) = star (primalPart ζ) := by
  rw [combinedConj_def, primalPart_dualQuatMk]

/-- Dual part of `combinedConj ζ` is `-star (dualPart ζ)`. -/
@[simp, grind =]
theorem dualPart_combinedConj (ζ : ℍ[ℝ[ε]]) :
    dualPart (combinedConj ζ) = -star (dualPart ζ) := by
  rw [combinedConj_def, dualPart_dualQuatMk]

/-- `combinedConj` is an involution on `ℍ[ℝ[ε]]`. -/
@[simp, grind =]
theorem combinedConj_combinedConj (ζ : ℍ[ℝ[ε]]) :
    combinedConj (combinedConj ζ) = ζ := by
  apply dualQuatMk_ext <;> simp

/-- `combinedConj` fixes `0`. -/
@[simp, grind =]
theorem combinedConj_zero : combinedConj 0 = 0 := by
  apply dualQuatMk_ext <;> simp

/-- `combinedConj` fixes `1`. -/
@[simp, grind =]
theorem combinedConj_one : combinedConj 1 = 1 := by
  apply dualQuatMk_ext <;> simp

/-- `combinedConj` commutes with negation. -/
@[simp, grind =]
theorem combinedConj_neg (ζ : ℍ[ℝ[ε]]) : combinedConj (-ζ) = -combinedConj ζ := by
  apply dualQuatMk_ext <;> simp

/-- `combinedConj` distributes over addition. -/
@[simp, grind =]
theorem combinedConj_add (ζ₁ ζ₂ : ℍ[ℝ[ε]]) :
    combinedConj (ζ₁ + ζ₂) = combinedConj ζ₁ + combinedConj ζ₂ := by
  apply dualQuatMk_ext <;> simp [add_comm]

/-- `combinedConj` distributes over subtraction. -/
@[simp, grind =]
theorem combinedConj_sub (ζ₁ ζ₂ : ℍ[ℝ[ε]]) :
    combinedConj (ζ₁ - ζ₂) = combinedConj ζ₁ - combinedConj ζ₂ := by
  apply dualQuatMk_ext <;> simp [sub_eq_add_neg]

/-- `combinedConj` commutes with real scalar multiplication. -/
@[simp, grind =]
theorem combinedConj_smul (s : ℝ) (ζ : ℍ[ℝ[ε]]) :
    combinedConj (s • ζ) = s • combinedConj ζ := by
  apply dualQuatMk_ext <;> simp

/-- `combinedConj` is anti-multiplicative:
`combinedConj (ζ₁ * ζ₂) = combinedConj ζ₂ * combinedConj ζ₁`. -/
@[simp, grind =]
theorem combinedConj_mul (ζ₁ ζ₂ : ℍ[ℝ[ε]]) :
    combinedConj (ζ₁ * ζ₂) = combinedConj ζ₂ * combinedConj ζ₁ := by
  apply dualQuatMk_ext
  · simp
  · simp [add_comm]

/-- `combinedConj` coincides with `QuaternionAlgebra.screwStarTwoParams (-1) (-1)` under the
canonical parameter cast `ℍ[ℝ[ε]] ≃ₐ[ℝ] ℍ[ℝ[ε], inl (-1), 0, inl (-1)]`. -/
theorem combinedConj_eq_screwStarTwoParams (ζ : ℍ[ℝ[ε]]) :
    let castEquiv :
        ℍ[ℝ[ε]] ≃ₐ[ℝ]
          ℍ[ℝ[ε], TrivSqZeroExt.inl (-1 : ℝ), 0, TrivSqZeroExt.inl (-1 : ℝ)] :=
      AlgEquiv.cast (R := ℝ) (A := fun c : ℝ[ε] ↦ ℍ[ℝ[ε], c, 0, c])
        (i := (-1 : ℝ[ε])) (j := TrivSqZeroExt.inl (-1 : ℝ)) (by ext <;> simp)
    castEquiv (combinedConj ζ) =
      QuaternionAlgebra.screwStarTwoParams (-1 : ℝ) (-1 : ℝ) (castEquiv ζ) := by
  intro castEquiv
  apply (QuaternionAlgebra.dualNumberEquivTwoParams (-1 : ℝ) (-1 : ℝ)).injective
  have hcast_eq :
      ∀ x : ℍ[ℝ[ε]],
        QuaternionAlgebra.dualNumberEquivTwoParams (-1 : ℝ) (-1 : ℝ) (castEquiv x) =
          Quaternion.dualNumberEquiv x := fun x ↦ by
    have := congrArg (fun e ↦ e x)
      (QuaternionAlgebra.dualNumberEquiv_neg_one_zero_neg_one (R := ℝ))
    simpa [castEquiv] using this
  ext1
  · rw [hcast_eq, ← primalPart_def, primalPart_combinedConj,
      QuaternionAlgebra.fst_dualNumberEquivTwoParams_screwStarTwoParams, hcast_eq]
    rfl
  · rw [hcast_eq, ← dualPart_def, dualPart_combinedConj,
      QuaternionAlgebra.snd_dualNumberEquivTwoParams_screwStarTwoParams, hcast_eq]
    rfl

/-- Embedding `v ↦ 1 + ε (0, v_x, v_y, v_z)` of a 3D point `v : EuclideanSpace ℝ (Fin 3)` into
`ℍ[ℝ[ε]]`. -/
noncomputable def pointDualQuat (v : EuclideanSpace ℝ (Fin 3)) : ℍ[ℝ[ε]] :=
  dualQuatMk 1 (Quaternion.ofVec v)

/-- Explicit definition of `pointDualQuat`. -/
theorem pointDualQuat_def (v : EuclideanSpace ℝ (Fin 3)) :
    pointDualQuat v = dualQuatMk 1 (Quaternion.ofVec v) := by
  rfl

/-- Primal part of `pointDualQuat v` is `1`. -/
@[simp, grind =]
theorem primalPart_pointDualQuat (v : EuclideanSpace ℝ (Fin 3)) :
    primalPart (pointDualQuat v) = 1 := by
  rw [pointDualQuat_def, primalPart_dualQuatMk]

/-- Dual part of `pointDualQuat v` is `Quaternion.ofVec v`. -/
@[simp, grind =]
theorem dualPart_pointDualQuat (v : EuclideanSpace ℝ (Fin 3)) :
    dualPart (pointDualQuat v) = Quaternion.ofVec v := by
  rw [pointDualQuat_def, dualPart_dualQuatMk]

/-- Injectivity of `pointDualQuat`. -/
theorem pointDualQuat_inj {u v : EuclideanSpace ℝ (Fin 3)} :
    pointDualQuat u = pointDualQuat v ↔ u = v := by
  refine ⟨fun h ↦ Quaternion.ofVec_inj.mp ?_, fun h ↦ by rw [h]⟩
  simpa only [dualPart_pointDualQuat] using congrArg dualPart h

/-- Every embedded 3D point `pointDualQuat v` is a unit dual quaternion. -/
theorem pointDualQuat_mem_unitary (v : EuclideanSpace ℝ (Fin 3)) :
    pointDualQuat v ∈ unitary ℍ[ℝ[ε]] := by
  rw [pointDualQuat_def, mem_unitary_dualQuatMk_iff, norm_one]
  refine ⟨rfl, ?_⟩
  rw [quat_inner_eq_re_add_vecPart, QuaternionAlgebra.re_one, Quaternion.vecPart_one,
    Quaternion.re_ofVec, mul_zero, inner_zero_left, add_zero]

/-- Embedding `v ↦ 0 + ε (0, v_x, v_y, v_z)` of a free 3D direction vector into `ℍ[ℝ[ε]]`. -/
noncomputable def dirDualQuat (v : EuclideanSpace ℝ (Fin 3)) : ℍ[ℝ[ε]] :=
  dualQuatMk 0 (Quaternion.ofVec v)

/-- Explicit definition of `dirDualQuat`. -/
theorem dirDualQuat_def (v : EuclideanSpace ℝ (Fin 3)) :
    dirDualQuat v = dualQuatMk 0 (Quaternion.ofVec v) := by
  rfl

/-- Primal part of `dirDualQuat v` is `0`. -/
@[simp, grind =]
theorem primalPart_dirDualQuat (v : EuclideanSpace ℝ (Fin 3)) :
    primalPart (dirDualQuat v) = 0 := by
  rw [dirDualQuat_def, primalPart_dualQuatMk]

/-- Dual part of `dirDualQuat v` is `Quaternion.ofVec v`. -/
@[simp, grind =]
theorem dualPart_dirDualQuat (v : EuclideanSpace ℝ (Fin 3)) :
    dualPart (dirDualQuat v) = Quaternion.ofVec v := by
  rw [dirDualQuat_def, dualPart_dualQuatMk]

/-- Injectivity of `dirDualQuat`. -/
theorem dirDualQuat_inj {u v : EuclideanSpace ℝ (Fin 3)} :
    dirDualQuat u = dirDualQuat v ↔ u = v := by
  refine ⟨fun h ↦ Quaternion.ofVec_inj.mp ?_, fun h ↦ by rw [h]⟩
  simpa only [dualPart_dirDualQuat] using congrArg dualPart h

/-- Translational 3D vector `(2 : ℝ) • (dualPart ζ * star (primalPart ζ)).vecPart` extracted from
a unit dual quaternion `ζ : unitary ℍ[ℝ[ε]]`. -/
noncomputable def translationVec (ζ : unitary ℍ[ℝ[ε]]) : EuclideanSpace ℝ (Fin 3) :=
  ((2 : ℝ) • (dualPart ζ.val * star (primalPart ζ.val))).vecPart

/-- Explicit definition of `translationVec`. -/
theorem translationVec_def (ζ : unitary ℍ[ℝ[ε]]) :
    translationVec ζ = ((2 : ℝ) • (dualPart ζ.val * star (primalPart ζ.val))).vecPart := by
  rfl

/-- For every `ζ : unitary ℍ[ℝ[ε]]`, the product `dualPart ζ.val * star (primalPart ζ.val)` is a
pure quaternion. -/
theorem re_dualPart_mul_star_primalPart (ζ : unitary ℍ[ℝ[ε]]) :
    (dualPart ζ.val * star (primalPart ζ.val)).re = 0 := by
  have hperp := ((mem_unitary_dualQuat_iff ζ.val).mp ζ.prop).2
  rw [← Quaternion.inner_def, real_inner_comm]
  exact hperp

/-- Pure quaternion form `(2 : ℝ) • (dualPart ζ * star (primalPart ζ))` of `translationVec ζ`. -/
theorem ofVec_translationVec (ζ : unitary ℍ[ℝ[ε]]) :
    Quaternion.ofVec (translationVec ζ) = (2 : ℝ) • (dualPart ζ.val * star (primalPart ζ.val)) := by
  rw [translationVec_def]
  have hre : ((2 : ℝ) • (dualPart ζ.val * star (primalPart ζ.val))).re = 0 := by
    rw [QuaternionAlgebra.re_smul, smul_eq_mul, re_dualPart_mul_star_primalPart, mul_zero]
  ext <;> simp [Quaternion.ofVec_def, Quaternion.vecPart_def, hre]

private lemma normSq_primalPart_eq_one {ζ : unitary ℍ[ℝ[ε]]} :
    Quaternion.normSq (primalPart ζ.val) = 1 := by
  rw [quat_normSq_eq_norm_sq, ((mem_unitary_dualQuat_iff ζ.val).mp ζ.prop).1, one_pow]

/-- Recovery of `dualPart ζ` from `translationVec ζ` and `primalPart ζ`:
`dualPart ζ = (1 / 2 : ℝ) • (ofVec (translationVec ζ) * primalPart ζ)`. -/
theorem dualPart_eq_half_translationVec_mul_primalPart (ζ : unitary ℍ[ℝ[ε]]) :
    dualPart ζ.val =
      (1 / 2 : ℝ) • (Quaternion.ofVec (translationVec ζ) * primalPart ζ.val) := by
  have hp : star (primalPart ζ.val) * primalPart ζ.val = 1 :=
    Unitary.star_mul_self_of_mem (primalPart_mem_unitary ζ)
  rw [ofVec_translationVec, smul_mul_assoc, smul_smul,
    show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul, mul_assoc, hp, mul_one]

/-- Pure translation quaternion `d * p^* - p * d^* = ofVec (translationVec ζ)`. -/
theorem dualPart_mul_star_sub_primalPart_mul_star_dualPart (ζ : unitary ℍ[ℝ[ε]]) :
    dualPart ζ.val * star (primalPart ζ.val) - primalPart ζ.val * star (dualPart ζ.val) =
      Quaternion.ofVec (translationVec ζ) := by
  have hstar :
      primalPart ζ.val * star (dualPart ζ.val) =
        star (dualPart ζ.val * star (primalPart ζ.val)) := by
    simp
  have hpure :
      star (dualPart ζ.val * star (primalPart ζ.val)) =
        -(dualPart ζ.val * star (primalPart ζ.val)) :=
    QuaternionAlgebra.star_eq_neg_of_re_eq_zero (re_dualPart_mul_star_primalPart ζ)
  rw [hstar, hpure, sub_neg_eq_add, ofVec_translationVec, ← two_smul ℝ]

/-- Translational component of `1 : unitary ℍ[ℝ[ε]]` is `0`. -/
@[simp, grind =]
theorem translationVec_one : translationVec 1 = 0 := by
  simp [translationVec_def]

/-- Antipodal negation preserves `translationVec`. -/
@[simp, grind =]
theorem translationVec_neg (ζ : unitary ℍ[ℝ[ε]]) :
    translationVec (-ζ) = translationVec ζ := by
  simp [translationVec_def, Unitary.coe_neg]

/-- Composition law for `translationVec` under unit dual-quaternion multiplication. -/
theorem translationVec_mul (ζ₁ ζ₂ : unitary ℍ[ℝ[ε]]) :
    translationVec (ζ₁ * ζ₂) =
      translationVec ζ₁ + Quaternion.rotateVec (primalPart ζ₁.val) (translationVec ζ₂) := by
  apply Quaternion.ofVec_inj.mp
  rw [Quaternion.ofVec_add, Quaternion.ofVec_rotateVec, ofVec_translationVec,
    ofVec_translationVec, ofVec_translationVec]
  have hm : (ζ₁ * ζ₂).val = ζ₁.val * ζ₂.val := rfl
  have hp2 : primalPart ζ₂.val * star (primalPart ζ₂.val) = 1 :=
    Unitary.mul_star_self_of_mem (primalPart_mem_unitary ζ₂)
  rw [hm, primalPart_mul, dualPart_mul, star_mul, add_mul, smul_add, add_comm]
  congr 1
  · calc (2 : ℝ) • (dualPart ζ₁.val * primalPart ζ₂.val *
            (star (primalPart ζ₂.val) * star (primalPart ζ₁.val)))
        = (2 : ℝ) • (dualPart ζ₁.val * (primalPart ζ₂.val * star (primalPart ζ₂.val)) *
            star (primalPart ζ₁.val)) := by simp only [mul_assoc]
      _ = (2 : ℝ) • (dualPart ζ₁.val * star (primalPart ζ₁.val)) := by rw [hp2, mul_one]
  · simp only [smul_mul_assoc, mul_smul_comm, mul_assoc]

/-- Translational component of `ζ⁻¹` is `-rotateVec (star (primalPart ζ)) (translationVec ζ)`. -/
theorem translationVec_inv (ζ : unitary ℍ[ℝ[ε]]) :
    translationVec ζ⁻¹ = -Quaternion.rotateVec (star (primalPart ζ.val)) (translationVec ζ) := by
  have h1 := translationVec_mul ζ⁻¹ ζ
  rw [inv_mul_cancel, translationVec_one, val_inv_unitary_dualQuat, primalPart_star] at h1
  exact eq_neg_of_add_eq_zero_left h1.symm

/-- Construct a unit dual quaternion from a unit rotation quaternion `q : unitary ℍ[ℝ]` and a
translation vector `t : EuclideanSpace ℝ (Fin 3)` via `q + (1 / 2) ε t q`. -/
noncomputable def rigidDualQuat (q : unitary ℍ[ℝ]) (t : EuclideanSpace ℝ (Fin 3)) :
    unitary ℍ[ℝ[ε]] :=
  ⟨dualQuatMk q.val ((1 / 2 : ℝ) • (Quaternion.ofVec t * q.val)), by
    rw [mem_unitary_dualQuatMk_iff]
    refine ⟨(mem_unitary_quat_iff q.val).mp q.prop, ?_⟩
    rw [Quaternion.inner_def, QuaternionAlgebra.star_smul, star_mul, Quaternion.star_ofVec]
    simp only [Algebra.mul_smul_comm, mul_neg, QuaternionAlgebra.re_smul, smul_eq_mul,
      QuaternionAlgebra.re_neg, ← mul_assoc, Unitary.mul_star_self_of_mem q.prop, one_mul,
      Quaternion.re_ofVec, neg_zero, mul_zero]⟩

/-- Explicit underlying value of `rigidDualQuat q t`. -/
theorem rigidDualQuat_def (q : unitary ℍ[ℝ]) (t : EuclideanSpace ℝ (Fin 3)) :
    (rigidDualQuat q t).val = dualQuatMk q.val ((1 / 2 : ℝ) • (Quaternion.ofVec t * q.val)) := by
  rfl

/-- Primal part of `rigidDualQuat q t` is `q.val`. -/
@[simp, grind =]
theorem primalPart_rigidDualQuat (q : unitary ℍ[ℝ]) (t : EuclideanSpace ℝ (Fin 3)) :
    primalPart (rigidDualQuat q t).val = q.val := by
  rw [rigidDualQuat_def, primalPart_dualQuatMk]

/-- Dual part of `rigidDualQuat q t` is `(1 / 2 : ℝ) • (Quaternion.ofVec t * q.val)`. -/
@[simp, grind =]
theorem dualPart_rigidDualQuat (q : unitary ℍ[ℝ]) (t : EuclideanSpace ℝ (Fin 3)) :
    dualPart (rigidDualQuat q t).val = (1 / 2 : ℝ) • (Quaternion.ofVec t * q.val) := by
  rw [rigidDualQuat_def, dualPart_dualQuatMk]

/-- Translational component of `rigidDualQuat q t` recovers `t`. -/
@[simp, grind =]
theorem translationVec_rigidDualQuat (q : unitary ℍ[ℝ]) (t : EuclideanSpace ℝ (Fin 3)) :
    translationVec (rigidDualQuat q t) = t := by
  apply Quaternion.ofVec_inj.mp
  rw [ofVec_translationVec, primalPart_rigidDualQuat, dualPart_rigidDualQuat, smul_mul_assoc,
    smul_smul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_smul, mul_assoc,
    Unitary.mul_star_self_of_mem q.prop, mul_one]

/-- Identity element under `rigidDualQuat`. -/
@[simp, grind =]
theorem rigidDualQuat_one_zero : rigidDualQuat 1 0 = 1 := by
  apply Subtype.ext
  rw [rigidDualQuat_def]
  simp

/-- Semidirect multiplication law for `rigidDualQuat`:
`rigidDualQuat q₁ t₁ * rigidDualQuat q₂ t₂ = rigidDualQuat (q₁ * q₂) (t₁ + rotateVec q₁ t₂)`. -/
theorem rigidDualQuat_mul (q₁ q₂ : unitary ℍ[ℝ]) (t₁ t₂ : EuclideanSpace ℝ (Fin 3)) :
    rigidDualQuat q₁ t₁ * rigidDualQuat q₂ t₂ =
      rigidDualQuat (q₁ * q₂) (t₁ + Quaternion.rotateVec q₁.val t₂) := by
  apply Subtype.ext
  apply dualQuatMk_ext
  · simp
  · have hmul : (rigidDualQuat q₁ t₁ * rigidDualQuat q₂ t₂).val =
        (rigidDualQuat q₁ t₁).val * (rigidDualQuat q₂ t₂).val := rfl
    have hq_mul : (q₁ * q₂).val = q₁.val * q₂.val := rfl
    have hq1 : star q₁.val * q₁.val = 1 := Unitary.star_mul_self_of_mem q₁.prop
    rw [hmul, dualPart_mul, dualPart_rigidDualQuat, primalPart_rigidDualQuat,
      dualPart_rigidDualQuat, primalPart_rigidDualQuat, dualPart_rigidDualQuat,
      hq_mul, Quaternion.ofVec_add, Quaternion.ofVec_rotateVec,
      add_mul, smul_add, smul_mul_assoc, mul_smul_comm, add_comm]
    congr 1
    · simp only [mul_assoc]
    · congr 1
      calc q₁.val * (Quaternion.ofVec t₂ * q₂.val)
          = q₁.val * Quaternion.ofVec t₂ * (star q₁.val * q₁.val) * q₂.val := by
            rw [hq1, mul_one]; simp only [mul_assoc]
        _ = q₁.val * Quaternion.ofVec t₂ * star q₁.val * (q₁.val * q₂.val) := by
            simp only [mul_assoc]

/-- Semidirect bijection `unitary ℍ[ℝ] × EuclideanSpace ℝ (Fin 3) ≃ unitary ℍ[ℝ[ε]]`
parameterizing unit dual quaternions by unit rotations and translation vectors. -/
noncomputable def rigidDualQuatEquiv :
    unitary ℍ[ℝ] × EuclideanSpace ℝ (Fin 3) ≃ unitary ℍ[ℝ[ε]] where
  toFun qt := rigidDualQuat qt.1 qt.2
  invFun ζ := (⟨primalPart ζ.val, primalPart_mem_unitary ζ⟩, translationVec ζ)
  left_inv qt := by
    rcases qt with ⟨q, t⟩
    refine Prod.ext (Subtype.ext ?_) ?_
    · exact primalPart_rigidDualQuat q t
    · exact translationVec_rigidDualQuat q t
  right_inv ζ := by
    apply Subtype.ext
    apply dualQuatMk_ext
    · dsimp only
      exact primalPart_rigidDualQuat ⟨primalPart ζ.val, primalPart_mem_unitary ζ⟩
        (translationVec ζ)
    · dsimp only
      rw [dualPart_rigidDualQuat]
      exact (dualPart_eq_half_translationVec_mul_primalPart ζ).symm

/-- Explicit definition of `rigidDualQuatEquiv`. -/
theorem rigidDualQuatEquiv_def (qt : unitary ℍ[ℝ] × EuclideanSpace ℝ (Fin 3)) :
    rigidDualQuatEquiv qt = rigidDualQuat qt.1 qt.2 := by
  rfl

/-- Evaluation formula for `rigidDualQuatEquiv`. -/
@[simp, grind =]
theorem rigidDualQuatEquiv_apply (q : unitary ℍ[ℝ]) (t : EuclideanSpace ℝ (Fin 3)) :
    rigidDualQuatEquiv (q, t) = rigidDualQuat q t := by
  rfl

/-- First (rotational) component of `rigidDualQuatEquiv.symm ζ`. -/
@[simp, grind =]
theorem rigidDualQuatEquiv_symm_apply_fst_val (ζ : unitary ℍ[ℝ[ε]]) :
    ((rigidDualQuatEquiv.symm ζ).1 : ℍ[ℝ]) = primalPart ζ.val := by
  rfl

/-- Second (translational) component of `rigidDualQuatEquiv.symm ζ`. -/
@[simp, grind =]
theorem rigidDualQuatEquiv_symm_apply_snd (ζ : unitary ℍ[ℝ[ε]]) :
    (rigidDualQuatEquiv.symm ζ).2 = translationVec ζ := by
  rfl

/-- Rigid transformation of a 3D point `v : EuclideanSpace ℝ (Fin 3)` by a unit dual quaternion
`ζ : unitary ℍ[ℝ[ε]]`: `rotateVec (primalPart ζ) v + translationVec ζ`. -/
noncomputable def transformPoint (ζ : unitary ℍ[ℝ[ε]]) (v : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  Quaternion.rotateVec (primalPart ζ.val) v + translationVec ζ

/-- Explicit definition of `transformPoint`. -/
theorem transformPoint_def (ζ : unitary ℍ[ℝ[ε]]) (v : EuclideanSpace ℝ (Fin 3)) :
    transformPoint ζ v = Quaternion.rotateVec (primalPart ζ.val) v + translationVec ζ := by
  rfl

/-- Repaired dual-quaternion point transformation law: sandwiching `pointDualQuat v` between
`ζ.val` and `combinedConj ζ.val` yields `pointDualQuat (transformPoint ζ v)`. -/
theorem mul_pointDualQuat_mul_combinedConj (ζ : unitary ℍ[ℝ[ε]])
    (v : EuclideanSpace ℝ (Fin 3)) :
    ζ.val * pointDualQuat v * combinedConj ζ.val = pointDualQuat (transformPoint ζ v) := by
  apply dualQuatMk_ext
  · simp only [primalPart_mul, primalPart_pointDualQuat, mul_one, primalPart_combinedConj]
    exact Unitary.mul_star_self_of_mem (primalPart_mem_unitary ζ)
  · simp only [dualPart_mul, primalPart_mul, primalPart_pointDualQuat, dualPart_pointDualQuat,
      primalPart_combinedConj, dualPart_combinedConj, mul_one, mul_neg]
    rw [transformPoint_def, Quaternion.ofVec_add, Quaternion.ofVec_rotateVec,
      ← dualPart_mul_star_sub_primalPart_mul_star_dualPart ζ, add_mul]
    abel

/-- Identity action of `transformPoint`. -/
@[simp, grind =]
theorem transformPoint_one (v : EuclideanSpace ℝ (Fin 3)) :
    transformPoint 1 v = v := by
  rw [transformPoint_def, OneMemClass.coe_one, primalPart_one, Quaternion.rotateVec_one,
    translationVec_one, add_zero]

/-- Multiplicativity (group action law) of `transformPoint`. -/
theorem transformPoint_mul (ζ₁ ζ₂ : unitary ℍ[ℝ[ε]]) (v : EuclideanSpace ℝ (Fin 3)) :
    transformPoint (ζ₁ * ζ₂) v = transformPoint ζ₁ (transformPoint ζ₂ v) := by
  rw [transformPoint_def, transformPoint_def, transformPoint_def]
  have hm : (ζ₁ * ζ₂).val = ζ₁.val * ζ₂.val := rfl
  rw [hm, primalPart_mul, Quaternion.rotateVec_mul, translationVec_mul,
    Quaternion.rotateVec_add]
  abel

/-- Left inverse cancellation for `transformPoint`. -/
@[simp, grind =]
theorem transformPoint_inv_cancel (ζ : unitary ℍ[ℝ[ε]]) (v : EuclideanSpace ℝ (Fin 3)) :
    transformPoint ζ⁻¹ (transformPoint ζ v) = v := by
  rw [← transformPoint_mul, inv_mul_cancel, transformPoint_one]

/-- Right inverse cancellation for `transformPoint`. -/
@[simp, grind =]
theorem transformPoint_cancel_inv (ζ : unitary ℍ[ℝ[ε]]) (v : EuclideanSpace ℝ (Fin 3)) :
    transformPoint ζ (transformPoint ζ⁻¹ v) = v := by
  rw [← transformPoint_mul, mul_inv_cancel, transformPoint_one]

/-- Action of `rigidDualQuat q t` rotates by `q` and translates by `t`. -/
@[simp, grind =]
theorem transformPoint_rigidDualQuat (q : unitary ℍ[ℝ]) (t v : EuclideanSpace ℝ (Fin 3)) :
    transformPoint (rigidDualQuat q t) v = Quaternion.rotateVec q.val v + t := by
  rw [transformPoint_def, primalPart_rigidDualQuat, translationVec_rigidDualQuat]

/-- Antipodal double-cover ambiguity: `ζ` and `-ζ` induce the same 3D rigid transformation. -/
@[simp, grind =]
theorem transformPoint_neg (ζ : unitary ℍ[ℝ[ε]]) (v : EuclideanSpace ℝ (Fin 3)) :
    transformPoint (-ζ) v = transformPoint ζ v := by
  rw [transformPoint_def, Unitary.coe_neg, primalPart_neg, Quaternion.rotateVec_neg,
    translationVec_neg, ← transformPoint_def]

/-- Untwisted conjugation `ζ * pointDualQuat v * ζ⁻¹` cancels the translational part and yields
pure rotation `pointDualQuat (rotateVec (primalPart ζ) v)`. -/
theorem mul_pointDualQuat_mul_inv (ζ : unitary ℍ[ℝ[ε]]) (v : EuclideanSpace ℝ (Fin 3)) :
    ζ.val * pointDualQuat v * (ζ⁻¹ : unitary ℍ[ℝ[ε]]).val =
      pointDualQuat (Quaternion.rotateVec (primalPart ζ.val) v) := by
  apply dualQuatMk_ext
  · simp only [primalPart_mul, primalPart_pointDualQuat, mul_one, val_inv_unitary_dualQuat,
      primalPart_star]
    exact Unitary.mul_star_self_of_mem (primalPart_mem_unitary ζ)
  · simp only [dualPart_mul, primalPart_mul, primalPart_pointDualQuat, dualPart_pointDualQuat,
      val_inv_unitary_dualQuat, primalPart_star, dualPart_star, mul_one]
    have hstar :
        primalPart ζ.val * star (dualPart ζ.val) =
          star (dualPart ζ.val * star (primalPart ζ.val)) := by
      simp
    have hcancel :
        dualPart ζ.val * star (primalPart ζ.val) +
          primalPart ζ.val * star (dualPart ζ.val) = 0 := by
      rw [hstar, QuaternionAlgebra.self_add_star_eq_reducedTrace,
        QuaternionAlgebra.reducedTrace_zero_middle, re_dualPart_mul_star_primalPart, mul_zero,
        QuaternionAlgebra.coe_zero]
    calc primalPart ζ.val * star (dualPart ζ.val) +
          (primalPart ζ.val * Quaternion.ofVec v + dualPart ζ.val) * star (primalPart ζ.val)
        = primalPart ζ.val * Quaternion.ofVec v * star (primalPart ζ.val) +
            (dualPart ζ.val * star (primalPart ζ.val) +
              primalPart ζ.val * star (dualPart ζ.val)) := by
          rw [add_mul]; abel
      _ = Quaternion.ofVec (Quaternion.rotateVec (primalPart ζ.val) v) := by
          rw [hcancel, add_zero, Quaternion.ofVec_rotateVec]

/-- Concrete witness refuting the untwisted point-transformation formula `ζ p ζ⁻¹`: for pure unit
translation along `(1, 0, 0)` acting on the origin `0`, `ζ * pointDualQuat 0 * ζ⁻¹` evaluates to
`pointDualQuat 0`, whereas `ζ * pointDualQuat 0 * combinedConj ζ = pointDualQuat (1, 0, 0)`. -/
theorem erratum_point_transform_inv_drops_translation :
    let ζ : unitary ℍ[ℝ[ε]] := rigidDualQuat 1 (WithLp.toLp 2 ![1, 0, 0])
    let v : EuclideanSpace ℝ (Fin 3) := 0
    ζ.val * pointDualQuat v * (ζ⁻¹ : unitary ℍ[ℝ[ε]]).val = pointDualQuat 0 ∧
      ζ.val * pointDualQuat v * (ζ⁻¹ : unitary ℍ[ℝ[ε]]).val ≠
        pointDualQuat (transformPoint ζ v) ∧
      ζ.val * pointDualQuat v * combinedConj ζ.val =
        pointDualQuat (WithLp.toLp 2 ![1, 0, 0]) := by
  intro ζ v
  have hv : v = 0 := rfl
  have h1 : ζ.val * pointDualQuat v * (ζ⁻¹ : unitary ℍ[ℝ[ε]]).val = pointDualQuat 0 := by
    rw [mul_pointDualQuat_mul_inv, primalPart_rigidDualQuat, OneMemClass.coe_one,
      Quaternion.rotateVec_one, hv]
  have h3 : ζ.val * pointDualQuat v * combinedConj ζ.val =
      pointDualQuat (WithLp.toLp 2 ![1, 0, 0]) := by
    rw [mul_pointDualQuat_mul_combinedConj, transformPoint_rigidDualQuat, OneMemClass.coe_one,
      Quaternion.rotateVec_one, hv, zero_add]
  refine ⟨h1, ?_, h3⟩
  rw [h1, transformPoint_rigidDualQuat, OneMemClass.coe_one, Quaternion.rotateVec_one, hv, zero_add]
  intro hEq
  have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 0) (pointDualQuat_inj.mp hEq)
  norm_num at h0

/-- Conjugation of a free direction vector `dirDualQuat v` by `ζ` and `ζ⁻¹` yields pure
rotation `dirDualQuat (rotateVec (primalPart ζ) v)`. -/
theorem mul_dirDualQuat_mul_inv (ζ : unitary ℍ[ℝ[ε]]) (v : EuclideanSpace ℝ (Fin 3)) :
    ζ.val * dirDualQuat v * (ζ⁻¹ : unitary ℍ[ℝ[ε]]).val =
      dirDualQuat (Quaternion.rotateVec (primalPart ζ.val) v) := by
  apply dualQuatMk_ext
  · simp
  · simp [Quaternion.ofVec_rotateVec]

end RigidTransformations

/-! ### 4. Rigid-Motion Invariants and Non-Rigid Limitations -/

section NonRigidLimitations

/-- Difference of transformed points depends only on the rotational primal component:
`transformPoint ζ u - transformPoint ζ v = rotateVec (primalPart ζ) (u - v)`. -/
theorem transformPoint_sub (ζ : unitary ℍ[ℝ[ε]]) (u v : EuclideanSpace ℝ (Fin 3)) :
    transformPoint ζ u - transformPoint ζ v =
      Quaternion.rotateVec (primalPart ζ.val) (u - v) := by
  rw [transformPoint_def, transformPoint_def, add_sub_add_right_eq_sub]
  exact sub_eq_iff_eq_add.mpr (by rw [← Quaternion.rotateVec_add, sub_add_cancel])

/-- Unit dual-quaternion point transformations preserve Euclidean distances. -/
theorem norm_transformPoint_sub (ζ : unitary ℍ[ℝ[ε]]) (u v : EuclideanSpace ℝ (Fin 3)) :
    ‖transformPoint ζ u - transformPoint ζ v‖ = ‖u - v‖ := by
  rw [transformPoint_sub]
  exact Quaternion.norm_rotateVec normSq_primalPart_eq_one (u - v)

/-- Every unit dual quaternion acts on `EuclideanSpace ℝ (Fin 3)` as an `Isometry`. -/
theorem isometry_transformPoint (ζ : unitary ℍ[ℝ[ε]]) :
    Isometry (transformPoint ζ) := by
  refine Isometry.of_dist_eq fun u v ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, norm_transformPoint_sub]

/-- Unit dual-quaternion transformations preserve cross products of difference vectors
(orientation and signed volume preservation). -/
theorem cross3_transformPoint_sub (ζ : unitary ℍ[ℝ[ε]])
    (u v w : EuclideanSpace ℝ (Fin 3)) :
    cross3 (transformPoint ζ u - transformPoint ζ w)
        (transformPoint ζ v - transformPoint ζ w) =
      Quaternion.rotateVec (primalPart ζ.val) (cross3 (u - w) (v - w)) := by
  rw [transformPoint_sub, transformPoint_sub, cross3_def, cross3_def]
  exact (Quaternion.rotateVec_cross normSq_primalPart_eq_one (u - w) (v - w)).symm

/-- No unit dual quaternion can realize non-isometric uniform scaling `v ↦ c • v` with
`|c| ≠ 1`. -/
theorem not_exists_unitDualQuat_scale {c : ℝ} (hc : |c| ≠ 1) :
    ¬ ∃ ζ : unitary ℍ[ℝ[ε]], ∀ v : EuclideanSpace ℝ (Fin 3), transformPoint ζ v = c • v := by
  rintro ⟨ζ, hζ⟩
  let e0 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  have hnorm : ‖transformPoint ζ e0 - transformPoint ζ 0‖ = ‖e0 - 0‖ :=
    norm_transformPoint_sub ζ e0 0
  rw [hζ e0, hζ 0, smul_zero, sub_zero, sub_zero, norm_smul, Real.norm_eq_abs] at hnorm
  have he0_sq : ‖e0‖ ^ 2 = 1 := by
    rw [norm_sq_fin3_coords]
    norm_num [e0]
  have he0 : ‖e0‖ = 1 := by
    nlinarith [norm_nonneg e0]
  rw [he0, mul_one] at hnorm
  exact hc hnorm

/-- No unit dual quaternion can realize a shear/skew transformation
`(x, y, z) ↦ (x + s * y, y, z)` with `s ≠ 0`. -/
theorem not_exists_unitDualQuat_shear {s : ℝ} (hs : s ≠ 0) :
    ¬ ∃ ζ : unitary ℍ[ℝ[ε]], ∀ v : EuclideanSpace ℝ (Fin 3),
      transformPoint ζ v = WithLp.toLp 2 ![v 0 + s * v 1, v 1, v 2] := by
  rintro ⟨ζ, hζ⟩
  let e1 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 0]
  have hnorm : ‖transformPoint ζ e1 - transformPoint ζ 0‖ = ‖e1 - 0‖ :=
    norm_transformPoint_sub ζ e1 0
  have hsq := congrArg (· ^ 2) hnorm
  rw [hζ e1, hζ 0] at hsq
  have hzero : (WithLp.toLp 2 ![((0 : EuclideanSpace ℝ (Fin 3)) 0 +
      s * (0 : EuclideanSpace ℝ (Fin 3)) 1),
      (0 : EuclideanSpace ℝ (Fin 3)) 1,
      (0 : EuclideanSpace ℝ (Fin 3)) 2] : EuclideanSpace ℝ (Fin 3)) = 0 := by
    ext i
    fin_cases i <;> simp
  rw [hzero, sub_zero, sub_zero, norm_sq_fin3_coords, norm_sq_fin3_coords] at hsq
  have hs2 : s ^ 2 = 0 := by
    simp only [e1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_add,
      mul_one] at hsq
    linarith
  exact hs (sq_eq_zero_iff.mp hs2)

end NonRigidLimitations

end Papers.arxiv_2303_14765
