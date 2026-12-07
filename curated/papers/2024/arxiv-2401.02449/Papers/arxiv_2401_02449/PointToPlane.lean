module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dániel Unyi, "Gradient Calculations for
   Nonrigid Surface Registration", arXiv:2401.02449, https://arxiv.org/abs/2401.02449. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_02449.ArapRegistration

/-!
# Point-to-Plane Error and Augmented ARAP Registration System

Formalization (under standard Lean axioms) of the point-to-plane registration objective
$w_4 \sum_i (\mathbf{n}_i^\top (\Pi_{\mathcal{Y}}(\mathbf{z}_i^t) - \mathbf{z}_i^{t+1}))^2$,
its exact partial gradient $2 w_4 (\mathbf{n}_j \circ \mathbf{n}_j)
(\mathbf{z}_j^{t+1} - \Pi_{\mathcal{Y}}(\mathbf{z}_j^t))$ with respect to
$\mathbf{z}_j^{t+1}$, a counterexample to the misprinted index and stray square in the source,
and the augmented `(6 + 6 * N) × (6 + 6 * N)` ARAP + point-to-plane linear system, symmetry,
positive semidefiniteness, global optimality equivalence, strict positive definiteness under
local non-collinearity, and a 4-vertex tetrahedron witness.

## Main declarations

- **Point-to-plane objective and gradient**: `pointToPlaneTerm`, `pointToPlaneTerm_def`,
  `pointToPlaneObjective`, `pointToPlaneObjective_def`, `hasGradientAt_pointToPlaneTerm_z`,
  `hasGradientAt_pointToPlaneObjective_z`, `pointToPlane_gradient_sq_counterexample`.
- **Augmented ARAP + point-to-plane system**: `arapPointToPlaneObjective`,
  `arapPointToPlaneObjective_def`, `pointToPlaneDiagBlockMatrix`,
  `pointToPlaneDiagBlockMatrix_def`, `pointToPlaneDiagBlockMatrix_apply`,
  `pointToPlaneDiagMatrix`, `pointToPlaneDiagMatrix_def`, `pointToPlaneDiagMatrix_apply`,
  `arapPointToPlaneMatrixRepaired`, `arapPointToPlaneMatrixRepaired_def`,
  `arapPointToPlaneMatrixRepaired_apply`, `arapWeightedPointToPlaneMatrixRepaired`,
  `arapWeightedPointToPlaneMatrixRepaired_def`, `arapWeightedPointToPlaneMatrixRepaired_apply`,
  `arapPointToPlaneRhs`, `arapPointToPlaneRhs_def`, `arapPointToPlaneRhs_apply`,
  `arapPointToPlaneWeightedRhs`, `arapPointToPlaneWeightedRhs_def`,
  `arapPointToPlaneWeightedRhs_apply`.
- **Optimality, definiteness, and non-vacuity**:
  `arapPointToPlaneMatrixRepaired_mulVec_eq_iff`,
  `arapWeightedPointToPlaneMatrixRepaired_mulVec_eq_iff`,
  `isSymm_arapWeightedPointToPlaneMatrixRepaired`,
  `dotProduct_arapWeightedPointToPlaneMatrixRepaired_mulVec`,
  `posSemidef_arapWeightedPointToPlaneMatrixRepaired`,
  `isMinOn_arapPointToPlaneObjective_iff`,
  `posDef_arapWeightedPointToPlaneMatrixRepaired_of_noncollinear`,
  `existsUnique_isMinOn_arapPointToPlaneObjective_of_noncollinear`,
  `arapPointToPlane_tetrahedron_witness`.

## Source correspondence

From Dániel Unyi, *Nonrigid Surface Registration: Gradient Calculations*
(`arXiv:2401.02449v1`), Section 3 (accelerating convergence via point-to-plane error):
- Point-to-plane error term $w_4 (\mathbf{n}_i^\top (\Pi_{\mathcal{Y}}(\mathbf{z}_i^t) -
  \mathbf{z}_i^{t+1}))^2$ and its partial gradient with respect to $\mathbf{z}_j^{t+1}$.
- Integration of the rank-one outer-product blocks $w_4 (\mathbf{n}_j \otimes \mathbf{n}_j)$ into
  the `(6 + 6 * N) × (6 + 6 * N)` ARAP linear system.

## Formalization notes

4. In Section 3 (`main.tex:238-239`), the partial gradient of
   $w_4 (\mathbf{n}_i^\top (\Pi_{\mathcal{Y}}(\mathbf{z}_i^t) - \mathbf{z}_i^{t+1}))^2$ with
   respect to $\mathbf{z}_j^{t+1}$ prints index $i$ instead of $j$ (omitting $\delta_{ij}$ on a
   single summand), uses $\circ$ instead of outer product $\otimes$, and includes a stray square
   on $(\mathbf{z}_i^{t+1} - \Pi_{\mathcal{Y}}(\mathbf{z}_i^t))^2$; the exact gradient of the
   summed objective is $2 w_4 (\mathbf{n}_j \otimes \mathbf{n}_j)
   (\mathbf{z}_j^{t+1} - \Pi_{\mathcal{Y}}(\mathbf{z}_j^t))$, witnessed on a smooth 2D plane with
   unit normal by `pointToPlane_gradient_sq_counterexample`.
-/

public section

namespace Papers.arxiv_2401_02449

open InnerProductGeometry Matrix
open scoped Matrix

/-! ### 1. Point-to-plane objective and exact gradient -/

section PointToPlaneGradients

/-- Point-to-plane registration error term `w₄ * ⟨n, p - z⟩^2` at a single vertex. -/
noncomputable def pointToPlaneTerm (w₄ : ℝ) (n p z : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  w₄ * (inner ℝ n (p - z)) ^ 2

/-- Definitional expansion of `pointToPlaneTerm`. -/
theorem pointToPlaneTerm_def (w₄ : ℝ) (n p z : EuclideanSpace ℝ (Fin 3)) :
    pointToPlaneTerm w₄ n p z = w₄ * (inner ℝ n (p - z)) ^ 2 := by rfl

/-- Total point-to-plane registration objective `∑ i, w₄ * ⟨n i, p i - z i⟩^2`. -/
noncomputable def pointToPlaneObjective {N : ℕ} (w₄ : ℝ)
    (n p z : Fin N → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ i : Fin N, pointToPlaneTerm w₄ (n i) (p i) (z i)

/-- Definitional expansion of `pointToPlaneObjective`. -/
theorem pointToPlaneObjective_def {N : ℕ} (w₄ : ℝ)
    (n p z : Fin N → EuclideanSpace ℝ (Fin 3)) :
    pointToPlaneObjective w₄ n p z = ∑ i : Fin N, pointToPlaneTerm w₄ (n i) (p i) (z i) := by rfl

/-- Partial gradient of a single point-to-plane summand `pointToPlaneTerm w₄ (n i) (p i)` with
respect to deformed vertex position `z j` (`main.tex:237-238`). -/
theorem hasGradientAt_pointToPlaneTerm_z {N : ℕ} (w₄ : ℝ)
    (n p z : Fin N → EuclideanSpace ℝ (Fin 3)) (i j : Fin N) :
    HasGradientAt
      (fun zj ↦ pointToPlaneTerm w₄ (n i) (p i) (Function.update z j zj i))
      (if i = j then
        (2 * w₄) • (Matrix.vecMulVec (n j).ofLp (n j).ofLp).toEuclideanLin (z j - p j)
       else 0)
      (z j) := by
  by_cases hij : i = j
  · subst hij
    simp only [pointToPlaneTerm_def, ↓reduceIte, Function.update_self]
    exact hasGradientAt_congr_grad
      (hasGradientAt_const_mul w₄ (hasGradientAt_sq_inner_sub (n i) (p i) (z i)))
      (by rw [smul_smul, mul_comm w₄ 2])
  · simp only [pointToPlaneTerm_def, hij, ↓reduceIte, Function.update_of_ne hij]
    exact hasGradientAt_const_val _ (z j)

/-- Partial gradient of `pointToPlaneObjective` with respect to deformed vertex position
`z j`: equals `(2 * w₄) • (Matrix.vecMulVec (n j).ofLp (n j).ofLp).toEuclideanLin (z j - p j)`. -/
theorem hasGradientAt_pointToPlaneObjective_z {N : ℕ} (w₄ : ℝ)
    (n p z : Fin N → EuclideanSpace ℝ (Fin 3)) (j : Fin N) :
    HasGradientAt (fun zj ↦ pointToPlaneObjective w₄ n p (Function.update z j zj))
      ((2 * w₄) • (Matrix.vecMulVec (n j).ofLp (n j).ofLp).toEuclideanLin (z j - p j)) (z j) := by
  have h : HasGradientAt
      (fun zj ↦ pointToPlaneObjective w₄ n p (Function.update z j zj))
      (∑ i : Fin N, if i = j then
        (2 * w₄) • (Matrix.vecMulVec (n j).ofLp (n j).ofLp).toEuclideanLin (z j - p j) else 0)
      (z j) :=
    hasGradientAt_finset_sum Finset.univ fun i _ ↦ hasGradientAt_pointToPlaneTerm_z w₄ n p z i j
  refine hasGradientAt_congr_grad h ?_
  rw [Finset.sum_ite_eq']; simp only [Finset.mem_univ, ↓reduceIte]

/-- Genuine-carrier counterexample to the printed point-to-plane gradient (`main.tex:238-239`):
on the smooth closed convex plane `Y = {y ∈ ℝ³ | 3 y₀ + 4 y₁ = 0}` with unit surface normals
`n 0 = n 1 = (3/5, 4/5, 0)` (`‖n i‖ = 1`, orthogonal to `Y`), closest points
`p i = Metric.nearestPointProj Y (z_prev i) = 0`, `z 0 = (6/5, 8/5, 0)`, and
`z 1 = (9/5, 12/5, 0)`, the true gradient of `pointToPlaneObjective 1 n p` with respect to `z 0`
is `g = (12/5, 16/5, 0)` (and the single `i = 1` summand has zero gradient with respect to
`z 0`), whereas the outer-product squared-residual formula, the unindexed `i = 1` formula, and
both linear and squared Hadamard-product readings of `n_i ∘ n_i` all disagree with `g`. -/
theorem pointToPlane_gradient_sq_counterexample :
    ∃ (Y : Set (EuclideanSpace ℝ (Fin 3)))
      (n z_prev p z : Fin 2 → EuclideanSpace ℝ (Fin 3)) (g : EuclideanSpace ℝ (Fin 3)),
      Y.Nonempty ∧ IsClosed Y ∧ Convex ℝ Y ∧
      (∀ i : Fin 2, ‖n i‖ = 1) ∧
      (∀ i : Fin 2, ∀ y ∈ Y, inner ℝ (n i) y = 0) ∧
      (∀ i : Fin 2, p i = Metric.nearestPointProj Y (z_prev i)) ∧
      HasGradientAt (fun zj ↦ pointToPlaneObjective 1 n p (Function.update z 0 zj)) g (z 0) ∧
      HasGradientAt
        (fun zj ↦ pointToPlaneTerm 1 (n 1) (p 1) (Function.update z 0 zj 1)) 0 (z 0) ∧
      g = WithLp.toLp 2 ![12 / 5, 16 / 5, 0] ∧
      g ≠ (2 * (1 : ℝ)) • (Matrix.vecMulVec (n 0).ofLp (n 0).ofLp).toEuclideanLin
            (WithLp.toLp 2 fun a ↦ (z 0 a - p 0 a) ^ 2) ∧
      g ≠ (2 * (1 : ℝ)) • (Matrix.vecMulVec (n 1).ofLp (n 1).ofLp).toEuclideanLin (z 1 - p 1) ∧
      (2 * (1 : ℝ)) • (Matrix.vecMulVec (n 1).ofLp (n 1).ofLp).toEuclideanLin (z 1 - p 1) ≠ 0 ∧
      g ≠ WithLp.toLp 2 (fun a ↦ 2 * (1 : ℝ) * (n 0 a * n 0 a) * (z 0 a - p 0 a)) ∧
      g ≠ WithLp.toLp 2 (fun a ↦ 2 * (1 : ℝ) * (n 0 a * n 0 a) * (z 0 a - p 0 a) ^ 2) := by
  let Y : Set (EuclideanSpace ℝ (Fin 3)) := {y | 3 * y 0 + 4 * y 1 = 0}
  let n₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![3 / 5, 4 / 5, 0]
  let n : Fin 2 → EuclideanSpace ℝ (Fin 3) := ![n₀, n₀]
  let z_prev : Fin 2 → EuclideanSpace ℝ (Fin 3) := fun _ ↦ 0
  let p : Fin 2 → EuclideanSpace ℝ (Fin 3) := fun i ↦ Metric.nearestPointProj Y (z_prev i)
  let z : Fin 2 → EuclideanSpace ℝ (Fin 3) :=
    ![WithLp.toLp 2 ![6 / 5, 8 / 5, 0], WithLp.toLp 2 ![9 / 5, 12 / 5, 0]]
  let g : EuclideanSpace ℝ (Fin 3) :=
    (2 * (1 : ℝ)) • (Matrix.vecMulVec (n 0).ofLp (n 0).ofLp).toEuclideanLin (z 0 - p 0)
  have h0Y : (0 : EuclideanSpace ℝ (Fin 3)) ∈ Y := by
    change 3 * (0 : EuclideanSpace ℝ (Fin 3)) 0 + 4 * (0 : EuclideanSpace ℝ (Fin 3)) 1 = 0
    simp
  have hY_closed : IsClosed Y :=
    isClosed_eq
      ((continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).add
        (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous))
      continuous_const
  have hY_conv : Convex ℝ Y := by
    intro u hu v hv a b _ha _hb _hab
    change 3 * u 0 + 4 * u 1 = 0 at hu
    change 3 * v 0 + 4 * v 1 = 0 at hv
    change 3 * (a • u + b • v) 0 + 4 * (a • u + b • v) 1 = 0
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    calc 3 * (a * u 0 + b * v 0) + 4 * (a * u 1 + b * v 1)
        = a * (3 * u 0 + 4 * u 1) + b * (3 * v 0 + 4 * v 1) := by ring
      _ = 0 := by rw [hu, hv]; ring
  have hn_norm : ∀ i : Fin 2, ‖n i‖ = 1 := by
    intro i
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    fin_cases i <;> simp [n, n₀] <;> norm_num
  have hn_orth : ∀ i : Fin 2, ∀ y ∈ Y, inner ℝ (n i) y = 0 := by
    intro i y hy
    change 3 * y 0 + 4 * y 1 = 0 at hy
    rw [inner_euclidean3_eq_dot, dotProduct, Fin.sum_univ_three]
    fin_cases i <;> simp [n, n₀] <;> linarith
  have hp0 : ∀ i : Fin 2, p i = 0 := fun _ ↦ nearestPointProj_eq_self_of_mem h0Y
  have hg : g = WithLp.toLp 2 ![12 / 5, 16 / 5, 0] := by
    dsimp only [g]
    rw [hp0 0, sub_zero, toEuclideanLin_vecMulVec, inner_euclidean3_eq_dot]
    ext a
    fin_cases a <;> simp [n, n₀, z, dotProduct, Fin.sum_univ_three] <;> norm_num
  have hterm1 : HasGradientAt
      (fun zj ↦ pointToPlaneTerm 1 (n 1) (p 1) (Function.update z 0 zj 1)) 0 (z 0) := by
    simpa using hasGradientAt_pointToPlaneTerm_z 1 n p z 1 0
  refine ⟨Y, n, z_prev, p, z, g, ⟨0, h0Y⟩, hY_closed, hY_conv, hn_norm, hn_orth,
    fun _ ↦ rfl, hasGradientAt_pointToPlaneObjective_z 1 n p z 0, hterm1, hg,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    rw [hg, hp0 0, toEuclideanLin_vecMulVec, inner_euclidean3_eq_dot] at h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
    simp [n, n₀, z, dotProduct, Fin.sum_univ_three] at h0
    norm_num at h0
  · intro h
    rw [hg, hp0 1, sub_zero, toEuclideanLin_vecMulVec, inner_euclidean3_eq_dot] at h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
    simp [n, n₀, z, dotProduct, Fin.sum_univ_three] at h0
    norm_num at h0
  · intro h
    rw [hp0 1, sub_zero, toEuclideanLin_vecMulVec, inner_euclidean3_eq_dot] at h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
    simp [n, n₀, z, dotProduct, Fin.sum_univ_three] at h0
    norm_num at h0
  · intro h
    rw [hg, hp0 0] at h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
    simp [n, n₀, z] at h0
    norm_num at h0
  · intro h
    rw [hg, hp0 0] at h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
    simp [n, n₀, z] at h0
    norm_num at h0

end PointToPlaneGradients

/-! ### 2. Augmented ARAP + point-to-plane linear system and optimality -/

section ArapPointToPlaneSystem

/-- Augmented ARAP + point-to-plane registration objective. -/
noncomputable def arapPointToPlaneObjective {N : ℕ} (w₁ w₂ w₃ w₄ : ℝ)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (n p x : Fin N → EuclideanSpace ℝ (Fin 3))
    (r t : EuclideanSpace ℝ (Fin 3)) (rloc z : Fin N → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  arapLinearizedObjective w₁ w₂ w₃ G p x r t rloc z + pointToPlaneObjective w₄ n p z

/-- Definitional expansion of `arapPointToPlaneObjective`. -/
theorem arapPointToPlaneObjective_def {N : ℕ} (w₁ w₂ w₃ w₄ : ℝ)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (n p x : Fin N → EuclideanSpace ℝ (Fin 3))
    (r t : EuclideanSpace ℝ (Fin 3)) (rloc z : Fin N → EuclideanSpace ℝ (Fin 3)) :
    arapPointToPlaneObjective w₁ w₂ w₃ w₄ G n p x r t rloc z =
      arapLinearizedObjective w₁ w₂ w₃ G p x r t rloc z + pointToPlaneObjective w₄ n p z := by rfl

/-- Sum-indexed block-diagonal point-to-plane matrix `w₄ (n_j ⊗ n_j)`. -/
noncomputable def pointToPlaneDiagBlockMatrix {N : ℕ} (w₄ : ℝ)
    (n : Fin N → EuclideanSpace ℝ (Fin 3)) : Matrix (ArapIdx N) (ArapIdx N) ℝ :=
  Matrix.of fun row col ↦ match row, col with
    | Sum.inr (Sum.inr (Sum.inr (j, a))), Sum.inr (Sum.inr (Sum.inr (i, b))) =>
        if j = i then w₄ * Matrix.vecMulVec (n j).ofLp (n j).ofLp a b else 0
    | _, _ => 0

/-- Definitional expansion of `pointToPlaneDiagBlockMatrix`. -/
theorem pointToPlaneDiagBlockMatrix_def {N : ℕ} (w₄ : ℝ)
    (n : Fin N → EuclideanSpace ℝ (Fin 3)) :
    pointToPlaneDiagBlockMatrix w₄ n = Matrix.of fun row col ↦ match row, col with
      | Sum.inr (Sum.inr (Sum.inr (j, a))), Sum.inr (Sum.inr (Sum.inr (i, b))) =>
          if j = i then w₄ * Matrix.vecMulVec (n j).ofLp (n j).ofLp a b else 0
      | _, _ => 0 := by rfl

/-- Entry `(row, col)` of `pointToPlaneDiagBlockMatrix w₄ n`. -/
@[simp, grind =]
theorem pointToPlaneDiagBlockMatrix_apply {N : ℕ} (w₄ : ℝ)
    (n : Fin N → EuclideanSpace ℝ (Fin 3)) (row col : ArapIdx N) :
    pointToPlaneDiagBlockMatrix w₄ n row col = match row, col with
      | Sum.inr (Sum.inr (Sum.inr (j, a))), Sum.inr (Sum.inr (Sum.inr (i, b))) =>
          if j = i then w₄ * Matrix.vecMulVec (n j).ofLp (n j).ofLp a b else 0
      | _, _ => 0 := by rfl

/-- Reindexed `(6 + 6 * N) × (6 + 6 * N)` block-diagonal point-to-plane matrix. -/
noncomputable def pointToPlaneDiagMatrix {N : ℕ} (w₄ : ℝ)
    (n : Fin N → EuclideanSpace ℝ (Fin 3)) :
    Matrix (Fin (6 + 6 * N)) (Fin (6 + 6 * N)) ℝ :=
  (pointToPlaneDiagBlockMatrix w₄ n).reindex (arapIdxEquiv N) (arapIdxEquiv N)

/-- Definitional expansion of `pointToPlaneDiagMatrix`. -/
theorem pointToPlaneDiagMatrix_def {N : ℕ} (w₄ : ℝ)
    (n : Fin N → EuclideanSpace ℝ (Fin 3)) :
    pointToPlaneDiagMatrix w₄ n =
      (pointToPlaneDiagBlockMatrix w₄ n).reindex (arapIdxEquiv N) (arapIdxEquiv N) := by rfl

/-- Entry `(i, j)` of `pointToPlaneDiagMatrix w₄ n`. -/
@[simp, grind =]
theorem pointToPlaneDiagMatrix_apply {N : ℕ} (w₄ : ℝ)
    (n : Fin N → EuclideanSpace ℝ (Fin 3)) (i j : Fin (6 + 6 * N)) :
    pointToPlaneDiagMatrix w₄ n i j =
      pointToPlaneDiagBlockMatrix w₄ n ((arapIdxEquiv N).symm i) ((arapIdxEquiv N).symm j) := by
  rfl

/-- Repaired `(6 + 6 * N) × (6 + 6 * N)` ARAP + point-to-plane system matrix. -/
noncomputable def arapPointToPlaneMatrixRepaired {N : ℕ} (w₁ w₂ w₃ w₄ : ℝ)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (n x : Fin N → EuclideanSpace ℝ (Fin 3)) :
    Matrix (Fin (6 + 6 * N)) (Fin (6 + 6 * N)) ℝ :=
  arapMatrixRepaired w₁ w₂ w₃ G x + pointToPlaneDiagMatrix w₄ n

/-- Definitional expansion of `arapPointToPlaneMatrixRepaired`. -/
theorem arapPointToPlaneMatrixRepaired_def {N : ℕ} (w₁ w₂ w₃ w₄ : ℝ)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (n x : Fin N → EuclideanSpace ℝ (Fin 3)) :
    arapPointToPlaneMatrixRepaired w₁ w₂ w₃ w₄ G n x =
      arapMatrixRepaired w₁ w₂ w₃ G x + pointToPlaneDiagMatrix w₄ n := by rfl

/-- Entry `(i, j)` of `arapPointToPlaneMatrixRepaired`. -/
@[simp, grind =]
theorem arapPointToPlaneMatrixRepaired_apply {N : ℕ} (w₁ w₂ w₃ w₄ : ℝ)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (n x : Fin N → EuclideanSpace ℝ (Fin 3)) (i j : Fin (6 + 6 * N)) :
    arapPointToPlaneMatrixRepaired w₁ w₂ w₃ w₄ G n x i j =
      arapMatrixRepaired w₁ w₂ w₃ G x i j + pointToPlaneDiagMatrix w₄ n i j := by rfl

/-- Symmetrically weighted repaired `(6 + 6 * N) × (6 + 6 * N)` ARAP + point-to-plane matrix. -/
noncomputable def arapWeightedPointToPlaneMatrixRepaired {N : ℕ} (w₁ w₂ w₃ w₄ : ℝ)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (n x : Fin N → EuclideanSpace ℝ (Fin 3)) :
    Matrix (Fin (6 + 6 * N)) (Fin (6 + 6 * N)) ℝ :=
  arapWeightedMatrixRepaired w₁ w₂ w₃ G x + pointToPlaneDiagMatrix w₄ n

/-- Definitional expansion of `arapWeightedPointToPlaneMatrixRepaired`. -/
theorem arapWeightedPointToPlaneMatrixRepaired_def {N : ℕ} (w₁ w₂ w₃ w₄ : ℝ)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (n x : Fin N → EuclideanSpace ℝ (Fin 3)) :
    arapWeightedPointToPlaneMatrixRepaired w₁ w₂ w₃ w₄ G n x =
      arapWeightedMatrixRepaired w₁ w₂ w₃ G x + pointToPlaneDiagMatrix w₄ n := by rfl

/-- Entry `(i, j)` of `arapWeightedPointToPlaneMatrixRepaired`. -/
@[simp, grind =]
theorem arapWeightedPointToPlaneMatrixRepaired_apply {N : ℕ} (w₁ w₂ w₃ w₄ : ℝ)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (n x : Fin N → EuclideanSpace ℝ (Fin 3)) (i j : Fin (6 + 6 * N)) :
    arapWeightedPointToPlaneMatrixRepaired w₁ w₂ w₃ w₄ G n x i j =
      arapWeightedMatrixRepaired w₁ w₂ w₃ G x i j + pointToPlaneDiagMatrix w₄ n i j := by rfl

/-- Right-hand side vector for the `(6 + 6 * N)` ARAP + point-to-plane linear system. -/
noncomputable def arapPointToPlaneRhs {N : ℕ} (w₁ w₂ w₃ w₄ : ℝ)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (n p x : Fin N → EuclideanSpace ℝ (Fin 3)) : Fin (6 + 6 * N) → ℝ :=
  arapPack 0 (- ∑ i : Fin N, x i) 0
    (fun j ↦ w₁ • p j + w₂ • x j + (2 * w₃) • ∑ k : Fin N, G.lapMatrix ℝ j k • x k +
      w₄ • (Matrix.vecMulVec (n j).ofLp (n j).ofLp).toEuclideanLin (p j))

/-- Definitional expansion of `arapPointToPlaneRhs`. -/
theorem arapPointToPlaneRhs_def {N : ℕ} (w₁ w₂ w₃ w₄ : ℝ)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (n p x : Fin N → EuclideanSpace ℝ (Fin 3)) :
    arapPointToPlaneRhs w₁ w₂ w₃ w₄ G n p x =
      arapPack 0 (- ∑ i : Fin N, x i) 0
        (fun j ↦ w₁ • p j + w₂ • x j + (2 * w₃) • ∑ k : Fin N, G.lapMatrix ℝ j k • x k +
          w₄ • (Matrix.vecMulVec (n j).ofLp (n j).ofLp).toEuclideanLin (p j)) := by rfl

/-- Coordinate `k` of `arapPointToPlaneRhs`. -/
@[simp, grind =]
theorem arapPointToPlaneRhs_apply {N : ℕ} (w₁ w₂ w₃ w₄ : ℝ)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (n p x : Fin N → EuclideanSpace ℝ (Fin 3)) (k : Fin (6 + 6 * N)) :
    arapPointToPlaneRhs w₁ w₂ w₃ w₄ G n p x k =
      arapPack 0 (- ∑ i : Fin N, x i) 0
        (fun j ↦ w₁ • p j + w₂ • x j + (2 * w₃) • ∑ m : Fin N, G.lapMatrix ℝ j m • x m +
          w₄ • (Matrix.vecMulVec (n j).ofLp (n j).ofLp).toEuclideanLin (p j)) k := by rfl

/-- Symmetrically weighted right-hand side vector matching
`arapWeightedPointToPlaneMatrixRepaired`. -/
noncomputable def arapPointToPlaneWeightedRhs {N : ℕ} (w₁ w₂ w₃ w₄ : ℝ)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (n p x : Fin N → EuclideanSpace ℝ (Fin 3)) : Fin (6 + 6 * N) → ℝ :=
  arapPack 0 (w₂ • (- ∑ i : Fin N, x i)) 0
    (fun j ↦ w₁ • p j + w₂ • x j + (2 * w₃) • ∑ k : Fin N, G.lapMatrix ℝ j k • x k +
      w₄ • (Matrix.vecMulVec (n j).ofLp (n j).ofLp).toEuclideanLin (p j))

/-- Definitional expansion of `arapPointToPlaneWeightedRhs`. -/
theorem arapPointToPlaneWeightedRhs_def {N : ℕ} (w₁ w₂ w₃ w₄ : ℝ)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (n p x : Fin N → EuclideanSpace ℝ (Fin 3)) :
    arapPointToPlaneWeightedRhs w₁ w₂ w₃ w₄ G n p x =
      arapPack 0 (w₂ • (- ∑ i : Fin N, x i)) 0
        (fun j ↦ w₁ • p j + w₂ • x j + (2 * w₃) • ∑ k : Fin N, G.lapMatrix ℝ j k • x k +
          w₄ • (Matrix.vecMulVec (n j).ofLp (n j).ofLp).toEuclideanLin (p j)) := by rfl

/-- Coordinate `k` of `arapPointToPlaneWeightedRhs`. -/
@[simp, grind =]
theorem arapPointToPlaneWeightedRhs_apply {N : ℕ} (w₁ w₂ w₃ w₄ : ℝ)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (n p x : Fin N → EuclideanSpace ℝ (Fin 3)) (k : Fin (6 + 6 * N)) :
    arapPointToPlaneWeightedRhs w₁ w₂ w₃ w₄ G n p x k =
      arapPack 0 (w₂ • (- ∑ i : Fin N, x i)) 0
        (fun j ↦ w₁ • p j + w₂ • x j + (2 * w₃) • ∑ m : Fin N, G.lapMatrix ℝ j m • x m +
          w₄ • (Matrix.vecMulVec (n j).ofLp (n j).ofLp).toEuclideanLin (p j)) k := by rfl

private lemma pointToPlaneDiagBlockMatrix_mulVec {N : ℕ} (w₄ : ℝ)
    (n : Fin N → EuclideanSpace ℝ (Fin 3))
    (r t : EuclideanSpace ℝ (Fin 3)) (rloc z : Fin N → EuclideanSpace ℝ (Fin 3)) :
    (∀ a, (pointToPlaneDiagBlockMatrix w₄ n *ᵥ arapPackIdx r t rloc z) (Sum.inl a) = 0) ∧
    (∀ a, (pointToPlaneDiagBlockMatrix w₄ n *ᵥ arapPackIdx r t rloc z)
      (Sum.inr (Sum.inl a)) = 0) ∧
    (∀ j a, (pointToPlaneDiagBlockMatrix w₄ n *ᵥ arapPackIdx r t rloc z)
      (Sum.inr (Sum.inr (Sum.inl (j, a)))) = 0) ∧
    (∀ j a, (pointToPlaneDiagBlockMatrix w₄ n *ᵥ arapPackIdx r t rloc z)
      (Sum.inr (Sum.inr (Sum.inr (j, a)))) =
        w₄ * ((Matrix.vecMulVec (n j).ofLp (n j).ofLp).toEuclideanLin (z j)).ofLp a) := by
  refine ⟨fun a ↦ ?_, fun a ↦ ?_, fun j a ↦ ?_, fun j a ↦ ?_⟩
  · simp [Matrix.mulVec, dotProduct, pointToPlaneDiagBlockMatrix_apply]
  · simp [Matrix.mulVec, dotProduct, pointToPlaneDiagBlockMatrix_apply]
  · simp [Matrix.mulVec, dotProduct, pointToPlaneDiagBlockMatrix_apply]
  · rw [Matrix.mulVec, dotProduct]
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, pointToPlaneDiagBlockMatrix_apply,
      arapPackIdx_inl, arapPackIdx_inr_inl, arapPackIdx_inr_inr_inr,
      zero_mul, Finset.sum_const_zero, zero_add]
    have hite : ∀ i : Fin N, (∑ b : Fin 3,
        (if j = i then w₄ * Matrix.vecMulVec (n j).ofLp (n j).ofLp a b else 0) * z i b) =
        if j = i then
          w₄ * ((Matrix.vecMulVec (n j).ofLp (n j).ofLp).toEuclideanLin (z j)).ofLp a
        else 0 := fun i ↦ by
      split_ifs with h
      · subst h
        simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ ↦ by ring
      · simp
    simp_rw [hite, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- Equivalence between solving the augmented `(6 + 6 * N) × (6 + 6 * N)` ARAP + point-to-plane
linear system and vanishing of all four partial gradients of `arapPointToPlaneObjective` (when
`w₂ ≠ 0`, `w₃ ≠ 0`). -/
theorem arapPointToPlaneMatrixRepaired_mulVec_eq_iff {N : ℕ} {w₂ w₃ : ℝ}
    (hw₂ : w₂ ≠ 0) (hw₃ : w₃ ≠ 0) (w₁ w₄ : ℝ)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (n p x : Fin N → EuclideanSpace ℝ (Fin 3))
    (r t : EuclideanSpace ℝ (Fin 3)) (rloc z : Fin N → EuclideanSpace ℝ (Fin 3)) :
    arapPointToPlaneMatrixRepaired w₁ w₂ w₃ w₄ G n x *ᵥ arapPack r t rloc z =
        arapPointToPlaneRhs w₁ w₂ w₃ w₄ G n p x ↔
      ((2 * w₂) • ∑ i : Fin N, cross3 (x i) (x i + cross3 r (x i) + t - z i) = 0) ∧
      ((2 * w₂) • ∑ i : Fin N, (x i + cross3 r (x i) + t - z i) = 0) ∧
      (∀ j : Fin N, (2 * w₃) • ∑ k ∈ G.neighborFinset j,
        cross3 (x k - x j) ((x k - x j) + cross3 (rloc j) (x k - x j) - (z k - z j)) = 0) ∧
      (∀ j : Fin N, (2 : ℝ) • (w₁ • (z j - p j) + w₂ • (z j - x j - cross3 r (x j) - t) +
        w₃ • ∑ k ∈ G.neighborFinset j,
          ((2 : ℝ) • (x k - x j) + cross3 (rloc k + rloc j) (x k - x j) -
            (2 : ℝ) • (z k - z j))) +
        (2 * w₄) • (Matrix.vecMulVec (n j).ofLp (n j).ofLp).toEuclideanLin (z j - p j) = 0) := by
  have hsum_iff :
      (arapMatrixRepaired w₁ w₂ w₃ G x + pointToPlaneDiagMatrix w₄ n) *ᵥ arapPack r t rloc z =
          arapPointToPlaneRhs w₁ w₂ w₃ w₄ G n p x ↔
        ∀ idx : ArapIdx N,
          ((arapBlockMatrix 1 1 1 w₁ w₂ w₃ G x + pointToPlaneDiagBlockMatrix w₄ n) *ᵥ
            arapPackIdx r t rloc z) idx =
            arapPointToPlaneRhs w₁ w₂ w₃ w₄ G n p x (arapIdxEquiv N idx) := by
    rw [Matrix.add_mulVec, arapMatrixRepaired_def, pointToPlaneDiagMatrix_def]
    refine ⟨fun h idx ↦ ?_, fun h ↦ ?_⟩
    · have hk := congrFun h (arapIdxEquiv N idx)
      rw [Pi.add_apply, reindex_mulVec_arapPack, reindex_mulVec_arapPack,
        ← Pi.add_apply, ← Matrix.add_mulVec] at hk
      exact hk
    · ext k
      rw [← arapIdxEquiv_symm_apply N k, Pi.add_apply, reindex_mulVec_arapPack,
        reindex_mulVec_arapPack, ← Pi.add_apply, ← Matrix.add_mulVec]
      exact h _
  rw [arapPointToPlaneMatrixRepaired_def, hsum_iff]
  have hp := pointToPlaneDiagBlockMatrix_mulVec w₄ n r t rloc z
  have hz_equiv : (∀ j : Fin N, ∀ a : Fin 3,
      ((arapBlockMatrix 1 1 1 w₁ w₂ w₃ G x + pointToPlaneDiagBlockMatrix w₄ n) *ᵥ
        arapPackIdx r t rloc z) (Sum.inr (Sum.inr (Sum.inr (j, a)))) =
      arapPointToPlaneRhs w₁ w₂ w₃ w₄ G n p x
        (arapIdxEquiv N (Sum.inr (Sum.inr (Sum.inr (j, a)))))) ↔
      (∀ j : Fin N,
        (2 : ℝ) • (w₁ • (z j - p j) + w₂ • (z j - x j - cross3 r (x j) - t) +
          w₃ • ∑ k ∈ G.neighborFinset j,
            ((2 : ℝ) • (x k - x j) + cross3 (rloc k + rloc j) (x k - x j) -
              (2 : ℝ) • (z k - z j))) +
          (2 * w₄) • (Matrix.vecMulVec (n j).ofLp (n j).ofLp).toEuclideanLin (z j - p j) = 0) := by
    refine forall_congr' fun j ↦ ?_
    have h2 : (2 : ℝ) • (w₁ • (z j - p j) + w₂ • (z j - x j - cross3 r (x j) - t) +
        w₃ • ∑ k ∈ G.neighborFinset j,
          ((2 : ℝ) • (x k - x j) + cross3 (rloc k + rloc j) (x k - x j) -
            (2 : ℝ) • (z k - z j))) +
        (2 * w₄) • (Matrix.vecMulVec (n j).ofLp (n j).ofLp).toEuclideanLin (z j - p j) =
        (2 : ℝ) • (((w₁ + w₂) • z j - (2 * w₃) • ∑ k ∈ G.neighborFinset j, (z k - z j) +
          w₂ • (hatMatrix (x j)).toEuclideanLin r - w₂ • t -
          w₃ • ∑ k ∈ G.neighborFinset j,
            (hatMatrix (x k) - hatMatrix (x j)).toEuclideanLin (rloc j + rloc k) +
          w₄ • (Matrix.vecMulVec (n j).ofLp (n j).ofLp).toEuclideanLin (z j)) -
        (w₁ • p j + w₂ • x j - (2 * w₃) • ∑ k ∈ G.neighborFinset j, (x k - x j) +
          w₄ • (Matrix.vecMulVec (n j).ofLp (n j).ofLp).toEuclideanLin (p j))) := by
      rw [arap_z_stationarity_eq, map_sub, mul_smul (2 : ℝ) w₄, smul_sub w₄, ← smul_add]
      congr 1; abel
    rw [h2, smul_eq_zero, or_iff_right two_ne_zero, sub_eq_zero,
      ← (WithLp.ofLp_injective 2).eq_iff, funext_iff]
    refine forall_congr' fun a ↦ ?_
    rw [Matrix.add_mulVec, Pi.add_apply, hp.2.2.2 j a, arap_block_z_apply,
      arapPointToPlaneRhs_apply, arapPack_inr_inr_inr, sum_lapMatrix_smul_eq G j (fun k ↦ x k)]
    simp only [WithLp.ofLp_sub, WithLp.ofLp_sum, PiLp.add_apply, PiLp.sub_apply,
      PiLp.smul_apply, PiLp.neg_apply, Pi.sub_apply, Finset.sum_apply, smul_eq_mul]
    constructor <;> intro ha <;> linarith
  rw [arap_r_stationarity_iff hw₂ x r t z, arap_t_stationarity_iff hw₂ x r t z]
  simp_rw [arap_rloc_stationarity_iff hw₃ G x rloc,
    ← arap_block_r_iff w₁ w₂ w₃ G x r t rloc z, ← arap_block_t_iff w₁ w₂ w₃ G x r t rloc z,
    ← arap_block_rloc_iff w₁ w₂ w₃ G x r t rloc z, ← hz_equiv]
  refine ⟨fun h ↦ ⟨fun a ↦ ?_, fun a ↦ ?_, fun j a ↦ ?_, fun j a ↦ h _⟩,
    fun ⟨h1, h2, h3, h4⟩ idx ↦ ?_⟩
  · have ha := h (Sum.inl a)
    rwa [Matrix.add_mulVec, Pi.add_apply, hp.1, add_zero, arapPointToPlaneRhs_apply,
      arapPack_inl] at ha
  · have ha := h (Sum.inr (Sum.inl a))
    rwa [Matrix.add_mulVec, Pi.add_apply, hp.2.1, add_zero, arapPointToPlaneRhs_apply,
      arapPack_inr_inl] at ha
  · have hja := h (Sum.inr (Sum.inr (Sum.inl (j, a))))
    rwa [Matrix.add_mulVec, Pi.add_apply, hp.2.2.1, add_zero, arapPointToPlaneRhs_apply,
      arapPack_inr_inr_inl] at hja
  · rcases idx with a | a | ⟨j, a⟩ | ⟨j, a⟩
    · rw [Matrix.add_mulVec, Pi.add_apply, hp.1, add_zero, arapPointToPlaneRhs_apply, arapPack_inl]
      exact h1 a
    · rw [Matrix.add_mulVec, Pi.add_apply, hp.2.1, add_zero, arapPointToPlaneRhs_apply,
        arapPack_inr_inl]
      exact h2 a
    · rw [Matrix.add_mulVec, Pi.add_apply, hp.2.2.1, add_zero, arapPointToPlaneRhs_apply,
        arapPack_inr_inr_inl]
      exact h3 j a
    · exact h4 j a

/-- Equivalence between solving the symmetrically weighted augmented `(6 + 6 * N)` ARAP +
point-to-plane linear system and vanishing of all four partial gradients of
`arapPointToPlaneObjective` (when `w₂ ≠ 0`, `w₃ ≠ 0`). -/
theorem arapWeightedPointToPlaneMatrixRepaired_mulVec_eq_iff {N : ℕ} {w₂ w₃ : ℝ}
    (hw₂ : w₂ ≠ 0) (hw₃ : w₃ ≠ 0) (w₁ w₄ : ℝ)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (n p x : Fin N → EuclideanSpace ℝ (Fin 3))
    (r t : EuclideanSpace ℝ (Fin 3)) (rloc z : Fin N → EuclideanSpace ℝ (Fin 3)) :
    arapWeightedPointToPlaneMatrixRepaired w₁ w₂ w₃ w₄ G n x *ᵥ arapPack r t rloc z =
        arapPointToPlaneWeightedRhs w₁ w₂ w₃ w₄ G n p x ↔
      ((2 * w₂) • ∑ i : Fin N, cross3 (x i) (x i + cross3 r (x i) + t - z i) = 0) ∧
      ((2 * w₂) • ∑ i : Fin N, (x i + cross3 r (x i) + t - z i) = 0) ∧
      (∀ j : Fin N, (2 * w₃) • ∑ k ∈ G.neighborFinset j,
        cross3 (x k - x j) ((x k - x j) + cross3 (rloc j) (x k - x j) - (z k - z j)) = 0) ∧
      (∀ j : Fin N, (2 : ℝ) • (w₁ • (z j - p j) + w₂ • (z j - x j - cross3 r (x j) - t) +
        w₃ • ∑ k ∈ G.neighborFinset j,
          ((2 : ℝ) • (x k - x j) + cross3 (rloc k + rloc j) (x k - x j) -
            (2 : ℝ) • (z k - z j))) +
        (2 * w₄) • (Matrix.vecMulVec (n j).ofLp (n j).ofLp).toEuclideanLin (z j - p j) = 0) := by
  rw [← arapPointToPlaneMatrixRepaired_mulVec_eq_iff hw₂ hw₃]
  have hrew :
      arapWeightedPointToPlaneMatrixRepaired w₁ w₂ w₃ w₄ G n x *ᵥ arapPack r t rloc z =
          arapPointToPlaneWeightedRhs w₁ w₂ w₃ w₄ G n p x ↔
        ∀ idx : ArapIdx N,
          ((arapBlockMatrix w₂ w₃ 1 w₁ w₂ w₃ G x + pointToPlaneDiagBlockMatrix w₄ n) *ᵥ
            arapPackIdx r t rloc z) idx =
            arapPointToPlaneWeightedRhs w₁ w₂ w₃ w₄ G n p x (arapIdxEquiv N idx) := by
    rw [arapWeightedPointToPlaneMatrixRepaired_def, Matrix.add_mulVec,
      arapWeightedMatrixRepaired_def, pointToPlaneDiagMatrix_def]
    refine ⟨fun h idx ↦ ?_, fun h ↦ ?_⟩
    · have hk := congrFun h (arapIdxEquiv N idx)
      rw [Pi.add_apply, reindex_mulVec_arapPack, reindex_mulVec_arapPack,
        ← Pi.add_apply, ← Matrix.add_mulVec] at hk
      exact hk
    · ext k
      rw [← arapIdxEquiv_symm_apply N k, Pi.add_apply, reindex_mulVec_arapPack,
        reindex_mulVec_arapPack, ← Pi.add_apply, ← Matrix.add_mulVec]
      exact h _
  have hrep :
      arapPointToPlaneMatrixRepaired w₁ w₂ w₃ w₄ G n x *ᵥ arapPack r t rloc z =
          arapPointToPlaneRhs w₁ w₂ w₃ w₄ G n p x ↔
        ∀ idx : ArapIdx N,
          ((arapBlockMatrix 1 1 1 w₁ w₂ w₃ G x + pointToPlaneDiagBlockMatrix w₄ n) *ᵥ
            arapPackIdx r t rloc z) idx =
            arapPointToPlaneRhs w₁ w₂ w₃ w₄ G n p x (arapIdxEquiv N idx) := by
    rw [arapPointToPlaneMatrixRepaired_def, Matrix.add_mulVec, arapMatrixRepaired_def,
      pointToPlaneDiagMatrix_def]
    refine ⟨fun h idx ↦ ?_, fun h ↦ ?_⟩
    · have hk := congrFun h (arapIdxEquiv N idx)
      rw [Pi.add_apply, reindex_mulVec_arapPack, reindex_mulVec_arapPack,
        ← Pi.add_apply, ← Matrix.add_mulVec] at hk
      exact hk
    · ext k
      rw [← arapIdxEquiv_symm_apply N k, Pi.add_apply, reindex_mulVec_arapPack,
        reindex_mulVec_arapPack, ← Pi.add_apply, ← Matrix.add_mulVec]
      exact h _
  rw [hrew, hrep]
  have hp := pointToPlaneDiagBlockMatrix_mulVec w₄ n r t rloc z
  refine forall_congr' fun idx ↦ ?_
  rcases idx with a | a | ⟨j, a⟩ | ⟨j, a⟩
  · simp [Matrix.add_mulVec, arapBlockMatrix_mulVec_inl, hp.1, hw₂]
  · simp [Matrix.add_mulVec, arapBlockMatrix_mulVec_inr_inl, hp.2.1, ← mul_neg, hw₂]
  · simp [Matrix.add_mulVec, arapBlockMatrix_mulVec_inr_inr_inl, hp.2.2.1, hw₃]
  · simp [Matrix.add_mulVec, arapBlockMatrix_mulVec_inr_inr_inr, hp.2.2.2]

/-- Symmetry of `arapWeightedPointToPlaneMatrixRepaired`. -/
theorem isSymm_arapWeightedPointToPlaneMatrixRepaired {N : ℕ} (w₁ w₂ w₃ w₄ : ℝ)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (n x : Fin N → EuclideanSpace ℝ (Fin 3)) :
    (arapWeightedPointToPlaneMatrixRepaired w₁ w₂ w₃ w₄ G n x).IsSymm := by
  rw [arapWeightedPointToPlaneMatrixRepaired_def]
  refine (isSymm_arapWeightedMatrixRepaired w₁ w₂ w₃ G x).add ?_
  ext k l
  rw [Matrix.transpose_apply, pointToPlaneDiagMatrix_apply, pointToPlaneDiagMatrix_apply]
  rcases (arapIdxEquiv N).symm k with a | a | ⟨j, a⟩ | ⟨j, a⟩ <;>
    rcases (arapIdxEquiv N).symm l with b | b | ⟨i, b⟩ | ⟨i, b⟩ <;>
    simp only [pointToPlaneDiagBlockMatrix_apply]
  by_cases hij : j = i
  · subst hij; simp [Matrix.vecMulVec_apply, mul_comm]
  · simp [hij, Ne.symm hij]

/-- Exact quadratic form of `arapWeightedPointToPlaneMatrixRepaired` on `arapPack r t rloc z`. -/
theorem dotProduct_arapWeightedPointToPlaneMatrixRepaired_mulVec {N : ℕ} (w₁ w₂ w₃ w₄ : ℝ)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (n x : Fin N → EuclideanSpace ℝ (Fin 3))
    (r t : EuclideanSpace ℝ (Fin 3)) (rloc z : Fin N → EuclideanSpace ℝ (Fin 3)) :
    arapPack r t rloc z ⬝ᵥ
        (arapWeightedPointToPlaneMatrixRepaired w₁ w₂ w₃ w₄ G n x *ᵥ arapPack r t rloc z) =
      w₁ * ∑ i : Fin N, ‖z i‖ ^ 2 +
        w₂ * ∑ i : Fin N, ‖cross3 r (x i) + t - z i‖ ^ 2 +
        w₃ * ∑ i : Fin N, ∑ k ∈ G.neighborFinset i,
          ‖cross3 (rloc i) (x k - x i) - (z k - z i)‖ ^ 2 +
        w₄ * ∑ i : Fin N, (inner ℝ (n i) (z i)) ^ 2 := by
  rw [arapWeightedPointToPlaneMatrixRepaired_def, Matrix.add_mulVec, dotProduct_add,
    dotProduct_arapWeightedMatrixRepaired_mulVec]
  congr 1
  rw [pointToPlaneDiagMatrix_def, dotProduct_reindex_arapPack, dotProduct]
  have hp := pointToPlaneDiagBlockMatrix_mulVec w₄ n r t rloc z
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2,
    mul_zero, Finset.sum_const_zero, zero_add]
  have hterm : ∀ j : Fin N,
      (∑ a : Fin 3, arapPackIdx r t rloc z (Sum.inr (Sum.inr (Sum.inr (j, a)))) *
        (w₄ * ((Matrix.vecMulVec (n j).ofLp (n j).ofLp).toEuclideanLin (z j)).ofLp a)) =
      w₄ * (inner ℝ (n j) (z j)) ^ 2 := fun j ↦ by
    have hdot : (∑ a : Fin 3, arapPackIdx r t rloc z (Sum.inr (Sum.inr (Sum.inr (j, a)))) *
        (w₄ * ((Matrix.vecMulVec (n j).ofLp (n j).ofLp).toEuclideanLin (z j)).ofLp a)) =
        w₄ * inner ℝ (z j)
          ((Matrix.vecMulVec (n j).ofLp (n j).ofLp).toEuclideanLin (z j)) := by
      simp_rw [arapPackIdx_inr_inr_inr, ← mul_assoc, mul_comm _ w₄, mul_assoc, ← Finset.mul_sum]
      exact congr_arg (w₄ * ·) (inner_euclidean3_eq_dot (z j) _).symm
    rw [hdot, toEuclideanLin_vecMulVec, inner_smul_right, real_inner_comm (z j) (n j), sq]
  simp_rw [hterm, ← Finset.mul_sum]

/-- Positive semidefiniteness of `arapWeightedPointToPlaneMatrixRepaired` when `0 ≤ w₁`,
`0 ≤ w₂`, `0 ≤ w₃`, `0 ≤ w₄`. -/
theorem posSemidef_arapWeightedPointToPlaneMatrixRepaired {N : ℕ} {w₁ w₂ w₃ w₄ : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃) (hw₄ : 0 ≤ w₄)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (n x : Fin N → EuclideanSpace ℝ (Fin 3)) :
    (arapWeightedPointToPlaneMatrixRepaired w₁ w₂ w₃ w₄ G n x).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr
      (isSymm_arapWeightedPointToPlaneMatrixRepaired w₁ w₂ w₃ w₄ G n x)) fun v ↦ ?_
  rw [star_trivial, ← arapPack_arapUnpack v,
    dotProduct_arapWeightedPointToPlaneMatrixRepaired_mulVec]
  positivity

private lemma pointToPlaneObjective_sub_eq {N : ℕ} (w₄ : ℝ)
    (n p z z' : Fin N → EuclideanSpace ℝ (Fin 3)) :
    pointToPlaneObjective w₄ n p z' - pointToPlaneObjective w₄ n p z =
      (∑ j : Fin N, inner ℝ (z' j - z j)
        ((2 * w₄) • (Matrix.vecMulVec (n j).ofLp (n j).ofLp).toEuclideanLin (z j - p j))) +
      w₄ * ∑ i : Fin N, (inner ℝ (n i) (z' i - z i)) ^ 2 := by
  simp only [pointToPlaneObjective_def, pointToPlaneTerm_def, ← Finset.sum_sub_distrib,
    ← mul_sub, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hin : inner ℝ (n j) (p j - z' j) =
      inner ℝ (n j) (p j - z j) - inner ℝ (n j) (z' j - z j) := by
    rw [show p j - z' j = (p j - z j) - (z' j - z j) by abel, inner_sub_right]
  have hgrad : inner ℝ (z' j - z j)
      ((2 * w₄) • (Matrix.vecMulVec (n j).ofLp (n j).ofLp).toEuclideanLin (z j - p j)) =
      -2 * w₄ * inner ℝ (n j) (p j - z j) * inner ℝ (n j) (z' j - z j) := by
    rw [toEuclideanLin_vecMulVec, smul_smul, inner_smul_right, real_inner_comm (z' j - z j) (n j),
      ← neg_sub (p j) (z j), inner_neg_right]; ring
  rw [hin, hgrad]; ring

/-- Global optimality characterization for `arapPointToPlaneObjective` when `0 ≤ w₁`, `0 < w₂`,
`0 < w₃`, `0 ≤ w₄`: `(r, t, rloc, z)` is a global minimizer if and only if it solves the
augmented ARAP + point-to-plane linear system. -/
theorem isMinOn_arapPointToPlaneObjective_iff {N : ℕ} {w₁ w₂ w₃ w₄ : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 < w₂) (hw₃ : 0 < w₃) (hw₄ : 0 ≤ w₄)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (n p x : Fin N → EuclideanSpace ℝ (Fin 3))
    (r t : EuclideanSpace ℝ (Fin 3)) (rloc z : Fin N → EuclideanSpace ℝ (Fin 3)) :
    (∀ r' t' rloc' z',
      arapPointToPlaneObjective w₁ w₂ w₃ w₄ G n p x r t rloc z ≤
        arapPointToPlaneObjective w₁ w₂ w₃ w₄ G n p x r' t' rloc' z') ↔
      arapPointToPlaneMatrixRepaired w₁ w₂ w₃ w₄ G n x *ᵥ arapPack r t rloc z =
        arapPointToPlaneRhs w₁ w₂ w₃ w₄ G n p x := by
  rw [arapPointToPlaneMatrixRepaired_mulVec_eq_iff hw₂.ne' hw₃.ne']
  constructor
  · intro hmin
    have hmin' : ∀ r' t' rloc' z',
        arapLinearizedObjective w₁ w₂ w₃ G p x r t rloc z + pointToPlaneObjective w₄ n p z ≤
          arapLinearizedObjective w₁ w₂ w₃ G p x r' t' rloc' z' +
            pointToPlaneObjective w₄ n p z' := hmin
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact hasGradientAt_eq_zero_of_forall_le
        (hasGradientAt_congr_grad
          (hasGradientAt_add
            (hasGradientAt_arapLinearizedObjective_r w₁ w₂ w₃ G p x r t rloc z)
            (hasGradientAt_const_val (pointToPlaneObjective w₄ n p z) r))
          (add_zero _))
        fun r' ↦ hmin' r' t rloc z
    · exact hasGradientAt_eq_zero_of_forall_le
        (hasGradientAt_congr_grad
          (hasGradientAt_add
            (hasGradientAt_arapLinearizedObjective_t w₁ w₂ w₃ G p x r t rloc z)
            (hasGradientAt_const_val (pointToPlaneObjective w₄ n p z) t))
          (add_zero _))
        fun t' ↦ hmin' r t' rloc z
    · exact fun j ↦ hasGradientAt_eq_zero_of_forall_le
        (hasGradientAt_congr_grad
          (hasGradientAt_add
            (hasGradientAt_arapLinearizedObjective_rloc w₁ w₂ w₃ G p x r t rloc z j)
            (hasGradientAt_const_val (pointToPlaneObjective w₄ n p z) (rloc j)))
          (add_zero _))
        fun rj ↦ by simpa [Function.update_self] using hmin' r t (Function.update rloc j rj) z
    · exact fun j ↦ hasGradientAt_eq_zero_of_forall_le
        (hasGradientAt_add
          (hasGradientAt_arapLinearizedObjective_z w₁ w₂ w₃ G p x r t rloc z j)
          (hasGradientAt_pointToPlaneObjective_z w₄ n p z j))
        fun zj ↦ by simpa [Function.update_self] using hmin' r t rloc (Function.update z j zj)
  · rintro ⟨hr, ht, hrloc, hz⟩ r' t' rloc' z'
    rw [← sub_nonneg]
    have hdiff : arapPointToPlaneObjective w₁ w₂ w₃ w₄ G n p x r' t' rloc' z' -
        arapPointToPlaneObjective w₁ w₂ w₃ w₄ G n p x r t rloc z =
        (arapLinearizedObjective w₁ w₂ w₃ G p x r' t' rloc' z' -
          arapLinearizedObjective w₁ w₂ w₃ G p x r t rloc z) +
        (pointToPlaneObjective w₄ n p z' - pointToPlaneObjective w₄ n p z) := by
      simp only [arapPointToPlaneObjective_def]; ring
    rw [hdiff, arapLinearizedObjective_sub_eq, pointToPlaneObjective_sub_eq, hr, ht]
    simp only [hrloc, inner_zero_right, Finset.sum_const_zero, add_zero, zero_add]
    have hz_sum : (∑ j : Fin N, inner ℝ (z' j - z j)
        ((2 : ℝ) • (w₁ • (z j - p j) + w₂ • (z j - x j - cross3 r (x j) - t) +
          w₃ • ∑ k ∈ G.neighborFinset j,
            ((2 : ℝ) • (x k - x j) + cross3 (rloc k + rloc j) (x k - x j) -
              (2 : ℝ) • (z k - z j))))) +
        (∑ j : Fin N, inner ℝ (z' j - z j)
          ((2 * w₄) • (Matrix.vecMulVec (n j).ofLp (n j).ofLp).toEuclideanLin (z j - p j))) =
        0 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun j _ ↦ by rw [← inner_add_right, hz j, inner_zero_right]
    have hquad : arapPack (r' - r) (t' - t) (fun i ↦ rloc' i - rloc i) (fun i ↦ z' i - z i) ⬝ᵥ
          (arapWeightedMatrixRepaired w₁ w₂ w₃ G x *ᵥ
            arapPack (r' - r) (t' - t) (fun i ↦ rloc' i - rloc i) (fun i ↦ z' i - z i)) +
        w₄ * ∑ i : Fin N, (inner ℝ (n i) (z' i - z i)) ^ 2 =
        arapPack (r' - r) (t' - t) (fun i ↦ rloc' i - rloc i) (fun i ↦ z' i - z i) ⬝ᵥ
          (arapWeightedPointToPlaneMatrixRepaired w₁ w₂ w₃ w₄ G n x *ᵥ
            arapPack (r' - r) (t' - t) (fun i ↦ rloc' i - rloc i) (fun i ↦ z' i - z i)) := by
      rw [dotProduct_arapWeightedPointToPlaneMatrixRepaired_mulVec,
        dotProduct_arapWeightedMatrixRepaired_mulVec]
    have hcomb : (∑ j : Fin N, inner ℝ (z' j - z j)
          ((2 : ℝ) • (w₁ • (z j - p j) + w₂ • (z j - x j - cross3 r (x j) - t) +
            w₃ • ∑ k ∈ G.neighborFinset j,
              ((2 : ℝ) • (x k - x j) + cross3 (rloc k + rloc j) (x k - x j) -
                (2 : ℝ) • (z k - z j))))) +
        arapPack (r' - r) (t' - t) (fun i ↦ rloc' i - rloc i) (fun i ↦ z' i - z i) ⬝ᵥ
          (arapWeightedMatrixRepaired w₁ w₂ w₃ G x *ᵥ
            arapPack (r' - r) (t' - t) (fun i ↦ rloc' i - rloc i) (fun i ↦ z' i - z i)) +
        ((∑ j : Fin N, inner ℝ (z' j - z j)
          ((2 * w₄) • (Matrix.vecMulVec (n j).ofLp (n j).ofLp).toEuclideanLin (z j - p j))) +
        w₄ * ∑ i : Fin N, (inner ℝ (n i) (z' i - z i)) ^ 2) =
        arapPack (r' - r) (t' - t) (fun i ↦ rloc' i - rloc i) (fun i ↦ z' i - z i) ⬝ᵥ
          (arapWeightedPointToPlaneMatrixRepaired w₁ w₂ w₃ w₄ G n x *ᵥ
            arapPack (r' - r) (t' - t) (fun i ↦ rloc' i - rloc i) (fun i ↦ z' i - z i)) := by
      linarith [hz_sum, hquad]
    rw [hcomb]
    have hpsd :=
      posSemidef_arapWeightedPointToPlaneMatrixRepaired hw₁ hw₂.le hw₃.le hw₄ G n x
    simpa only [star_trivial] using hpsd.dotProduct_mulVec_nonneg
      (arapPack (r' - r) (t' - t) (fun i ↦ rloc' i - rloc i) (fun i ↦ z' i - z i))

/-- Strict positive definiteness of `arapWeightedPointToPlaneMatrixRepaired` when `0 < N`,
`0 < w₁`, `0 < w₂`, `0 < w₃`, `0 ≤ w₄`, and every vertex has two adjacent neighbors whose edge
vectors from `x i` are non-collinear. -/
theorem posDef_arapWeightedPointToPlaneMatrixRepaired_of_noncollinear {N : ℕ} {w₁ w₂ w₃ w₄ : ℝ}
    (hN : 0 < N) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw₃ : 0 < w₃) (hw₄ : 0 ≤ w₄)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (n : Fin N → EuclideanSpace ℝ (Fin 3)) {x : Fin N → EuclideanSpace ℝ (Fin 3)}
    (hx : ∀ i : Fin N, ∃ k₁ k₂ : Fin N,
      G.Adj i k₁ ∧ G.Adj i k₂ ∧ cross3 (x k₁ - x i) (x k₂ - x i) ≠ 0) :
    (arapWeightedPointToPlaneMatrixRepaired w₁ w₂ w₃ w₄ G n x).PosDef := by
  have hbase := posDef_arapWeightedMatrixRepaired_of_noncollinear hN hw₁ hw₂ hw₃ G hx
  have hdiag : (pointToPlaneDiagMatrix w₄ n).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr ?_) fun v ↦ ?_
    · have hsub : (arapWeightedPointToPlaneMatrixRepaired w₁ w₂ w₃ w₄ G n x -
          arapWeightedMatrixRepaired w₁ w₂ w₃ G x).IsSymm :=
        (isSymm_arapWeightedPointToPlaneMatrixRepaired w₁ w₂ w₃ w₄ G n x).sub
          (isSymm_arapWeightedMatrixRepaired w₁ w₂ w₃ G x)
      simpa only [arapWeightedPointToPlaneMatrixRepaired_def, add_sub_cancel_left] using hsub
    · have hdiff : v ⬝ᵥ (arapWeightedPointToPlaneMatrixRepaired w₁ w₂ w₃ w₄ G n x *ᵥ v) -
          v ⬝ᵥ (arapWeightedMatrixRepaired w₁ w₂ w₃ G x *ᵥ v) =
          v ⬝ᵥ (pointToPlaneDiagMatrix w₄ n *ᵥ v) := by
        rw [arapWeightedPointToPlaneMatrixRepaired_def, Matrix.add_mulVec, dotProduct_add]
        ring
      rw [star_trivial, ← hdiff, ← arapPack_arapUnpack v,
        dotProduct_arapWeightedPointToPlaneMatrixRepaired_mulVec,
        dotProduct_arapWeightedMatrixRepaired_mulVec, add_sub_cancel_left]
      positivity
  rw [arapWeightedPointToPlaneMatrixRepaired_def]
  exact hbase.add_posSemidef hdiag

/-- Existence and uniqueness of the global minimizer of `arapPointToPlaneObjective` when `0 < N`,
`0 < w₁`, `0 < w₂`, `0 < w₃`, `0 ≤ w₄`, and every vertex has two adjacent neighbors whose edge
vectors from `x i` are non-collinear. -/
theorem existsUnique_isMinOn_arapPointToPlaneObjective_of_noncollinear {N : ℕ} {w₁ w₂ w₃ w₄ : ℝ}
    (hN : 0 < N) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw₃ : 0 < w₃) (hw₄ : 0 ≤ w₄)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (n p x : Fin N → EuclideanSpace ℝ (Fin 3))
    (hx : ∀ i : Fin N, ∃ k₁ k₂ : Fin N,
      G.Adj i k₁ ∧ G.Adj i k₂ ∧ cross3 (x k₁ - x i) (x k₂ - x i) ≠ 0) :
    ∃! sol : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ×
        (Fin N → EuclideanSpace ℝ (Fin 3)) × (Fin N → EuclideanSpace ℝ (Fin 3)),
      ∀ r' t' rloc' z',
        arapPointToPlaneObjective w₁ w₂ w₃ w₄ G n p x sol.1 sol.2.1 sol.2.2.1 sol.2.2.2 ≤
          arapPointToPlaneObjective w₁ w₂ w₃ w₄ G n p x r' t' rloc' z' := by
  have hpd :=
    posDef_arapWeightedPointToPlaneMatrixRepaired_of_noncollinear hN hw₁ hw₂ hw₃ hw₄ G n hx
  obtain ⟨u, hu⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr hpd.isUnit)
    (arapPointToPlaneWeightedRhs w₁ w₂ w₃ w₄ G n p x)
  refine ⟨arapUnpack u, ?_, fun sol hsol ↦ ?_⟩
  · dsimp only
    rw [isMinOn_arapPointToPlaneObjective_iff hw₁.le hw₂ hw₃ hw₄,
      arapPointToPlaneMatrixRepaired_mulVec_eq_iff hw₂.ne' hw₃.ne',
      ← arapWeightedPointToPlaneMatrixRepaired_mulVec_eq_iff hw₂.ne' hw₃.ne' w₁ w₄ G n p x,
      arapPack_arapUnpack]
    exact hu
  · dsimp only at hsol
    rw [isMinOn_arapPointToPlaneObjective_iff hw₁.le hw₂ hw₃ hw₄,
      arapPointToPlaneMatrixRepaired_mulVec_eq_iff hw₂.ne' hw₃.ne',
      ← arapWeightedPointToPlaneMatrixRepaired_mulVec_eq_iff hw₂.ne' hw₃.ne' w₁ w₄ G n p x]
      at hsol
    simpa only [arapUnpack_arapPack] using
      congrArg arapUnpack (hpd.mulVec_injective (hsol.trans hu.symm))

/-- Non-degenerate 4-vertex tetrahedron witness with unit surface normals and
`w₁ = w₂ = w₃ = w₄ = 1`: `arapWeightedPointToPlaneMatrixRepaired` is strictly positive definite
and `arapPointToPlaneObjective` admits a unique global minimizer for every closest-point
assignment. -/
theorem arapPointToPlane_tetrahedron_witness :
    let x : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
      ![0, WithLp.toLp 2 ![1, 0, 0], WithLp.toLp 2 ![0, 1, 0], WithLp.toLp 2 ![0, 0, 1]]
    let n : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
      ![WithLp.toLp 2 ![1, 0, 0], WithLp.toLp 2 ![0, 1, 0],
        WithLp.toLp 2 ![0, 0, 1], WithLp.toLp 2 ![1, 0, 0]]
    (arapWeightedPointToPlaneMatrixRepaired 1 1 1 1 (⊤ : SimpleGraph (Fin 4)) n x).PosDef ∧
      ∀ p : Fin 4 → EuclideanSpace ℝ (Fin 3),
        ∃! sol : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ×
            (Fin 4 → EuclideanSpace ℝ (Fin 3)) × (Fin 4 → EuclideanSpace ℝ (Fin 3)),
          ∀ r' t' rloc' z',
            arapPointToPlaneObjective 1 1 1 1 (⊤ : SimpleGraph (Fin 4)) n p x
                sol.1 sol.2.1 sol.2.2.1 sol.2.2.2 ≤
              arapPointToPlaneObjective 1 1 1 1 (⊤ : SimpleGraph (Fin 4)) n p x r' t' rloc' z' := by
  intro x n
  have hne : ∀ (a : Fin 3) (u v : EuclideanSpace ℝ (Fin 3)),
      cross3 u v a ≠ 0 → cross3 u v ≠ 0 :=
    fun a u v ha h0 ↦ ha (congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w.ofLp a) h0)
  have hx : ∀ i : Fin 4, ∃ k₁ k₂ : Fin 4,
      (⊤ : SimpleGraph (Fin 4)).Adj i k₁ ∧ (⊤ : SimpleGraph (Fin 4)).Adj i k₂ ∧
        cross3 (x k₁ - x i) (x k₂ - x i) ≠ 0 := by
    intro i; fin_cases i
    · exact ⟨1, 2, by decide, by decide, hne 2 _ _ (by simp [x, cross3_apply_two])⟩
    · exact ⟨0, 2, by decide, by decide, hne 2 _ _ (by simp [x, cross3_apply_two])⟩
    · exact ⟨0, 1, by decide, by decide, hne 2 _ _ (by simp [x, cross3_apply_two])⟩
    · exact ⟨0, 1, by decide, by decide, hne 1 _ _ (by simp [x, cross3_apply_one])⟩
  exact ⟨posDef_arapWeightedPointToPlaneMatrixRepaired_of_noncollinear
      (by decide) zero_lt_one zero_lt_one zero_lt_one zero_le_one (⊤ : SimpleGraph (Fin 4)) n hx,
    fun p ↦ existsUnique_isMinOn_arapPointToPlaneObjective_of_noncollinear
      (by decide) zero_lt_one zero_lt_one zero_lt_one zero_le_one
      (⊤ : SimpleGraph (Fin 4)) n p x hx⟩

end ArapPointToPlaneSystem

end Papers.arxiv_2401_02449
