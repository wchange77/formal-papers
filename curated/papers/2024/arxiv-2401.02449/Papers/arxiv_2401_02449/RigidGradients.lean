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

public import Papers.arxiv_2401_02449.Basic

/-!
# Rigid Surface Registration Objectives, Gradients, and System Blocks

Nonlinear and linearized rigid surface registration objectives, exact partial gradients and normal
equations for rotation, translation, and target point positions, and the block index equivalence
and `3 × 3`, `3 × 3N`, `3N × 3`, `3N × 3N` blocks of the `(6 + 3 * N) × (6 + 3 * N)` symmetric
linear system, proven under standard Lean axioms.

## Main declarations

- **Registration objectives**: `rigidIterStep_comp`,
  `rigidIterStep_mem_specialOrthogonalGroup`, `rigidNonlinearObjective`,
  `rigidNonlinearObjective_def`, `rigidNonlinearObjective_nearestPointProj_le`,
  `rigidLinearizedObjective`, `rigidLinearizedObjective_def`,
  `rigidLinearizedObjective_eq_nonlinear`.
- **Partial gradients and stationarity**: `hasGradientAt_rigidLinearizedObjective_r`,
  `sum_cross3_residual_ofLp`, `rigid_r_stationarity_iff`,
  `hasGradientAt_rigidLinearizedObjective_t`, `sum_residual_ofLp`,
  `rigid_t_stationarity_iff`, `hasGradientAt_rigidLinearizedObjective_z`,
  `rigid_z_stationarity_iff`.
- **Block index equivalence and matrix blocks**: `RigidIdx`, `rigidIdxEquiv`, `rigidArr`,
  `rigidAtr`, `rigidAzr`, `rigidArt`, `rigidAtt`, `rigidAzt`, `rigidArz`, `rigidAtz`, `rigidAzz`
  together with their `_def` and `_apply` APIs.

## Source correspondence

From Dániel Unyi, *Nonrigid Surface Registration: Gradient Calculations*
(`arXiv:2401.02449v1`), Section 1 (rigid registration):
- Iterative rigid transformation composition, nonlinear and linearized rigid registration
  objectives, and nearest-point projection optimality.
- Partial gradients and normal equations with respect to the linearized rotation vector
  $\tilde{\mathbf{r}}$, translation $\tilde{\mathbf{t}}$, and target point positions
  $\mathbf{z}_j^{t+1}$.
- Named blocks $A_{rr}, A_{tr}, A_{zr}, A_{rt}, A_{tt}, A_{zt}, A_{rz}, A_{tz}, A_{zz}$ of the
  `(6 + 3 * N) × (6 + 3 * N)` linear system.
-/

public section

namespace Papers.arxiv_2401_02449

open InnerProductGeometry Matrix
open scoped Matrix

/-! ### 1. Rigid registration objectives -/

section Objectives

/-- Iterative rigid transformation composition: applying incremental `(R_inc, t_inc)` to a
previously transformed point `R_prev.toEuclideanLin x₀ + t_prev` yields a single rigid
transformation with rotation `R_inc * R_prev` and translation
`R_inc.toEuclideanLin t_prev + t_inc`. -/
theorem rigidIterStep_comp (R_inc R_prev : Matrix (Fin 3) (Fin 3) ℝ)
    (t_inc t_prev x₀ : EuclideanSpace ℝ (Fin 3)) :
    R_inc.toEuclideanLin (R_prev.toEuclideanLin x₀ + t_prev) + t_inc =
      (R_inc * R_prev).toEuclideanLin x₀ + (R_inc.toEuclideanLin t_prev + t_inc) := by
  rw [map_add, Matrix.toLpLin_mul_same, LinearMap.comp_apply, add_assoc]

/-- Closure of incremental rigid rotation updates in `SO(3)`. -/
theorem rigidIterStep_mem_specialOrthogonalGroup {R_inc R_prev : Matrix (Fin 3) (Fin 3) ℝ}
    (h_inc : R_inc ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (h_prev : R_prev ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    R_inc * R_prev ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  Submonoid.mul_mem _ h_inc h_prev

/-- Nonlinear rigid surface registration objective on target surface `Y ⊆ ℝ³`, combining
closest-point surface proximity `‖Metric.nearestPointProj Y (z i) - z i‖ ^ 2` with rigid
transformation alignment `‖R.toEuclideanLin (x i) + t - z i‖ ^ 2`. -/
noncomputable def rigidNonlinearObjective {N : ℕ} (w₁ w₂ : ℝ)
    (Y : Set (EuclideanSpace ℝ (Fin 3)))
    (x z : Fin N → EuclideanSpace ℝ (Fin 3))
    (R : Matrix (Fin 3) (Fin 3) ℝ) (t : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  w₁ * ∑ i : Fin N, ‖Metric.nearestPointProj Y (z i) - z i‖ ^ 2 +
    w₂ * ∑ i : Fin N, ‖R.toEuclideanLin (x i) + t - z i‖ ^ 2

/-- Definitional expansion of `rigidNonlinearObjective`. -/
theorem rigidNonlinearObjective_def {N : ℕ} (w₁ w₂ : ℝ)
    (Y : Set (EuclideanSpace ℝ (Fin 3)))
    (x z : Fin N → EuclideanSpace ℝ (Fin 3))
    (R : Matrix (Fin 3) (Fin 3) ℝ) (t : EuclideanSpace ℝ (Fin 3)) :
    rigidNonlinearObjective w₁ w₂ Y x z R t =
      w₁ * ∑ i : Fin N, ‖Metric.nearestPointProj Y (z i) - z i‖ ^ 2 +
        w₂ * ∑ i : Fin N, ‖R.toEuclideanLin (x i) + t - z i‖ ^ 2 := by rfl

/-- On any nonempty compact target surface `Y`, `rigidNonlinearObjective` minimizes the
surface-correspondence objective over all target-surface point selections `y i ∈ Y` when
`0 ≤ w₁`. -/
theorem rigidNonlinearObjective_nearestPointProj_le {N : ℕ} {w₁ : ℝ} (w₂ : ℝ)
    {Y : Set (EuclideanSpace ℝ (Fin 3))} (hY_ne : Y.Nonempty) (hY_comp : IsCompact Y)
    (hw₁ : 0 ≤ w₁) (x z : Fin N → EuclideanSpace ℝ (Fin 3))
    (R : Matrix (Fin 3) (Fin 3) ℝ) (t : EuclideanSpace ℝ (Fin 3))
    {y : Fin N → EuclideanSpace ℝ (Fin 3)} (hy : ∀ i, y i ∈ Y) :
    rigidNonlinearObjective w₁ w₂ Y x z R t ≤
      w₁ * ∑ i : Fin N, ‖y i - z i‖ ^ 2 +
        w₂ * ∑ i : Fin N, ‖R.toEuclideanLin (x i) + t - z i‖ ^ 2 := by
  rw [rigidNonlinearObjective_def]
  gcongr with i
  exact dist_nearestPointProj_le_of_isCompact hY_ne hY_comp (z i) (hy i)

/-- Linearized rigid surface registration objective using fixed closest-point estimates `p i`
and small-angle rotation approximation `x i + cross3 r (x i)`. -/
noncomputable def rigidLinearizedObjective {N : ℕ} (w₁ w₂ : ℝ)
    (p x : Fin N → EuclideanSpace ℝ (Fin 3))
    (r t : EuclideanSpace ℝ (Fin 3))
    (z : Fin N → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  w₁ * ∑ i : Fin N, ‖p i - z i‖ ^ 2 +
    w₂ * ∑ i : Fin N, ‖x i + cross3 r (x i) + t - z i‖ ^ 2

/-- Definitional expansion of `rigidLinearizedObjective`. -/
theorem rigidLinearizedObjective_def {N : ℕ} (w₁ w₂ : ℝ)
    (p x : Fin N → EuclideanSpace ℝ (Fin 3))
    (r t : EuclideanSpace ℝ (Fin 3))
    (z : Fin N → EuclideanSpace ℝ (Fin 3)) :
    rigidLinearizedObjective w₁ w₂ p x r t z =
      w₁ * ∑ i : Fin N, ‖p i - z i‖ ^ 2 +
        w₂ * ∑ i : Fin N, ‖x i + cross3 r (x i) + t - z i‖ ^ 2 := by rfl

/-- When `p i = Metric.nearestPointProj Y (z_prev i)`, `rigidLinearizedObjective` coincides
with replacing `R` by `1 + hatMatrix r` and freezing closest-point projections on `Y` at the
previous iterate `z_prev`. -/
theorem rigidLinearizedObjective_eq_nonlinear {N : ℕ} (w₁ w₂ : ℝ)
    (Y : Set (EuclideanSpace ℝ (Fin 3)))
    (p x z_prev z : Fin N → EuclideanSpace ℝ (Fin 3))
    (r t : EuclideanSpace ℝ (Fin 3))
    (hp : ∀ i, p i = Metric.nearestPointProj Y (z_prev i)) :
    rigidLinearizedObjective w₁ w₂ p x r t z =
      w₁ * ∑ i : Fin N, ‖Metric.nearestPointProj Y (z_prev i) - z i‖ ^ 2 +
        w₂ * ∑ i : Fin N, ‖(1 + hatMatrix r).toEuclideanLin (x i) + t - z i‖ ^ 2 := by
  rw [rigidLinearizedObjective_def]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun i _hi ↦ ?_
    rw [hp i]
  · congr 1
    refine Finset.sum_congr rfl fun i _hi ↦ ?_
    rw [map_add, LinearMap.add_apply, Matrix.toLpLin_one, LinearMap.id_apply,
      hatMatrix_toEuclideanLin]

end Objectives

/-! ### 2. Exact partial gradients and optimality equations -/

section Gradients

/-- Exact partial gradient of `rigidLinearizedObjective` with respect to the linearized
rotation vector `r`. -/
theorem hasGradientAt_rigidLinearizedObjective_r {N : ℕ} (w₁ w₂ : ℝ)
    (p x : Fin N → EuclideanSpace ℝ (Fin 3))
    (r t : EuclideanSpace ℝ (Fin 3))
    (z : Fin N → EuclideanSpace ℝ (Fin 3)) :
    HasGradientAt (fun r' ↦ rigidLinearizedObjective w₁ w₂ p x r' t z)
      ((2 * w₂) • ∑ i : Fin N, cross3 (x i) (x i + cross3 r (x i) + t - z i)) r := by
  have hsum : HasGradientAt
      (fun r' ↦ ∑ i : Fin N, ‖x i + cross3 r' (x i) + t - z i‖ ^ 2)
      (∑ i : Fin N, (2 : ℝ) • cross3 (x i) (x i + cross3 r (x i) + t - z i)) r :=
    hasGradientAt_finset_sum Finset.univ fun i _hi ↦
      hasGradientAt_norm_sq_cross_add (x i) t (z i) r
  have hfull := hasGradientAt_const_add (w₁ * ∑ i : Fin N, ‖p i - z i‖ ^ 2)
    (hasGradientAt_const_mul w₂ hsum)
  have hgrad : w₂ • ∑ i : Fin N, (2 : ℝ) • cross3 (x i) (x i + cross3 r (x i) + t - z i) =
      (2 * w₂) • ∑ i : Fin N, cross3 (x i) (x i + cross3 r (x i) + t - z i) := by
    rw [← Finset.smul_sum, smul_smul, mul_comm w₂ 2]
  simpa only [rigidLinearizedObjective_def, hgrad] using hfull

/-- Underlying coordinate expression of the summed cross-product residual
`∑ i, cross3 (x i) (x i + cross3 r (x i) + t - z i)`. -/
theorem sum_cross3_residual_ofLp {N : ℕ}
    (x : Fin N → EuclideanSpace ℝ (Fin 3))
    (r t : EuclideanSpace ℝ (Fin 3))
    (z : Fin N → EuclideanSpace ℝ (Fin 3)) :
    (∑ i : Fin N, cross3 (x i) (x i + cross3 r (x i) + t - z i)).ofLp =
      (- ∑ i : Fin N, hatMatrix (x i) * hatMatrix (x i)) *ᵥ r.ofLp +
        (∑ i : Fin N, hatMatrix (x i)) *ᵥ t.ofLp -
        ∑ i : Fin N, hatMatrix (x i) *ᵥ (z i).ofLp := by
  have hterm : ∀ i : Fin N,
      cross3 (x i) (x i + cross3 r (x i) + t - z i) =
        (-(hatMatrix (x i) * hatMatrix (x i))).toEuclideanLin r +
          (hatMatrix (x i)).toEuclideanLin t - (hatMatrix (x i)).toEuclideanLin (z i) :=
    fun i ↦ by
      have hsub : x i + cross3 r (x i) + t - z i =
          x i + (cross3 r (x i) + (t - z i)) := by abel
      rw [hsub, cross3_add_right, cross3_add_right, cross3_sub_right, cross3_self, zero_add,
        cross3_anticomm r (x i), cross3_neg_right, ← hatMatrix_toEuclideanLin (x i) r,
        ← hatMatrix_toEuclideanLin (x i) ((hatMatrix (x i)).toEuclideanLin r),
        ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, ← LinearMap.neg_apply,
        ← map_neg Matrix.toEuclideanLin, ← hatMatrix_toEuclideanLin (x i) t,
        ← hatMatrix_toEuclideanLin (x i) (z i), ← add_sub_assoc]
  have hsum : ∑ i : Fin N, cross3 (x i) (x i + cross3 r (x i) + t - z i) =
      (- ∑ i : Fin N, hatMatrix (x i) * hatMatrix (x i)).toEuclideanLin r +
        (∑ i : Fin N, hatMatrix (x i)).toEuclideanLin t -
        ∑ i : Fin N, (hatMatrix (x i)).toEuclideanLin (z i) := by
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [← LinearMap.sum_apply, ← map_sum, ← Finset.sum_neg_distrib,
      ← LinearMap.sum_apply, ← map_sum]
  rw [hsum, WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_sum]
  simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp]

/-- Stationarity equivalence for the `r`-gradient when `w₂ ≠ 0`. -/
theorem rigid_r_stationarity_iff {N : ℕ} {w₂ : ℝ} (hw₂ : w₂ ≠ 0)
    (x : Fin N → EuclideanSpace ℝ (Fin 3))
    (r t : EuclideanSpace ℝ (Fin 3))
    (z : Fin N → EuclideanSpace ℝ (Fin 3)) :
    ((2 * w₂) • ∑ i : Fin N, cross3 (x i) (x i + cross3 r (x i) + t - z i) = 0) ↔
      (- ∑ i : Fin N, hatMatrix (x i) * hatMatrix (x i)) *ᵥ r.ofLp +
        (∑ i : Fin N, hatMatrix (x i)) *ᵥ t.ofLp -
        ∑ i : Fin N, hatMatrix (x i) *ᵥ (z i).ofLp = 0 := by
  have h2w : (2 * w₂) ≠ 0 := mul_ne_zero two_ne_zero hw₂
  rw [smul_eq_zero, or_iff_right h2w]
  have hof : (∑ i : Fin N, cross3 (x i) (x i + cross3 r (x i) + t - z i)) = 0 ↔
      (∑ i : Fin N, cross3 (x i) (x i + cross3 r (x i) + t - z i)).ofLp = 0 :=
    ⟨fun h ↦ by rw [h, WithLp.ofLp_zero], fun h ↦ by ext a; exact congrFun h a⟩
  rw [hof, sum_cross3_residual_ofLp]

/-- Exact partial gradient of `rigidLinearizedObjective` with respect to the translation `t`. -/
theorem hasGradientAt_rigidLinearizedObjective_t {N : ℕ} (w₁ w₂ : ℝ)
    (p x : Fin N → EuclideanSpace ℝ (Fin 3))
    (r t : EuclideanSpace ℝ (Fin 3))
    (z : Fin N → EuclideanSpace ℝ (Fin 3)) :
    HasGradientAt (fun t' ↦ rigidLinearizedObjective w₁ w₂ p x r t' z)
      ((2 * w₂) • ∑ i : Fin N, (x i + cross3 r (x i) + t - z i)) t := by
  have hterm : ∀ i : Fin N,
      HasGradientAt (fun t' ↦ ‖x i + cross3 r (x i) + t' - z i‖ ^ 2)
        ((2 : ℝ) • (x i + cross3 r (x i) + t - z i)) t := fun i ↦ by
    have hfun : (fun t' ↦ ‖(x i + cross3 r (x i) - z i) + t'‖ ^ 2) =
        (fun t' ↦ ‖x i + cross3 r (x i) + t' - z i‖ ^ 2) := by
      ext t'
      abel_nf
    have hgrad : (2 : ℝ) • ((x i + cross3 r (x i) - z i) + t) =
        (2 : ℝ) • (x i + cross3 r (x i) + t - z i) := by
      abel_nf
    simpa only [hfun, hgrad] using
      hasGradientAt_norm_sq_add_const (x i + cross3 r (x i) - z i) t
  have hsum := hasGradientAt_finset_sum Finset.univ fun i _hi ↦ hterm i
  have hfull := hasGradientAt_const_add (w₁ * ∑ i : Fin N, ‖p i - z i‖ ^ 2)
    (hasGradientAt_const_mul w₂ hsum)
  have hgrad : w₂ • ∑ i : Fin N, (2 : ℝ) • (x i + cross3 r (x i) + t - z i) =
      (2 * w₂) • ∑ i : Fin N, (x i + cross3 r (x i) + t - z i) := by
    rw [← Finset.smul_sum, smul_smul, mul_comm w₂ 2]
  simpa only [rigidLinearizedObjective_def, hgrad] using hfull

/-- Underlying coordinate expression of the summed translation residual
`∑ i, (x i + cross3 r (x i) + t - z i)`. -/
theorem sum_residual_ofLp {N : ℕ}
    (x : Fin N → EuclideanSpace ℝ (Fin 3))
    (r t : EuclideanSpace ℝ (Fin 3))
    (z : Fin N → EuclideanSpace ℝ (Fin 3)) :
    (∑ i : Fin N, (x i + cross3 r (x i) + t - z i)).ofLp =
      (∑ i : Fin N, (x i).ofLp) - (∑ i : Fin N, hatMatrix (x i)) *ᵥ r.ofLp +
        (N : ℝ) • t.ofLp - ∑ i : Fin N, (z i).ofLp := by
  have hterm : ∀ i : Fin N,
      x i + cross3 r (x i) + t - z i =
        x i + (-(hatMatrix (x i)).toEuclideanLin r) + t - z i := fun i ↦ by
    rw [cross3_eq_neg_hatMatrix]
  have hsum : ∑ i : Fin N, (x i + cross3 r (x i) + t - z i) =
      (∑ i : Fin N, x i) + (-(∑ i : Fin N, hatMatrix (x i)).toEuclideanLin r) +
        (N : ℝ) • t - ∑ i : Fin N, z i := by
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      Finset.sum_const, Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℝ N t]
    congr 3
    rw [← LinearMap.sum_apply, ← map_sum]
  rw [hsum, WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_add, WithLp.ofLp_neg,
    WithLp.ofLp_smul, Matrix.toLpLin_apply, WithLp.ofLp_toLp, ← sub_eq_add_neg,
    WithLp.ofLp_sum, WithLp.ofLp_sum]

/-- Stationarity equivalence for the `t`-gradient when `w₂ ≠ 0`. -/
theorem rigid_t_stationarity_iff {N : ℕ} {w₂ : ℝ} (hw₂ : w₂ ≠ 0)
    (x : Fin N → EuclideanSpace ℝ (Fin 3))
    (r t : EuclideanSpace ℝ (Fin 3))
    (z : Fin N → EuclideanSpace ℝ (Fin 3)) :
    ((2 * w₂) • ∑ i : Fin N, (x i + cross3 r (x i) + t - z i) = 0) ↔
      - (∑ i : Fin N, hatMatrix (x i)) *ᵥ r.ofLp + (N : ℝ) • t.ofLp -
        ∑ i : Fin N, (z i).ofLp = - ∑ i : Fin N, (x i).ofLp := by
  have h2w : (2 * w₂) ≠ 0 := mul_ne_zero two_ne_zero hw₂
  rw [smul_eq_zero, or_iff_right h2w]
  have hof : (∑ i : Fin N, (x i + cross3 r (x i) + t - z i)) = 0 ↔
      (∑ i : Fin N, (x i + cross3 r (x i) + t - z i)).ofLp = 0 :=
    ⟨fun h ↦ by rw [h, WithLp.ofLp_zero], fun h ↦ by ext a; exact congrFun h a⟩
  rw [hof, sum_residual_ofLp]
  constructor <;> intro h <;> ext a <;> have ha := congrFun h a <;>
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply, Finset.sum_apply, Matrix.neg_mulVec] at ha ⊢ <;>
    linarith

/-- Exact partial gradient of `rigidLinearizedObjective` with respect to `z j`. -/
theorem hasGradientAt_rigidLinearizedObjective_z {N : ℕ} (w₁ w₂ : ℝ)
    (p x : Fin N → EuclideanSpace ℝ (Fin 3))
    (r t : EuclideanSpace ℝ (Fin 3))
    (z : Fin N → EuclideanSpace ℝ (Fin 3)) (j : Fin N) :
    HasGradientAt (fun zj ↦ rigidLinearizedObjective w₁ w₂ p x r t (Function.update z j zj))
      ((2 : ℝ) • (w₁ • (z j - p j) + w₂ • (z j - x j - cross3 r (x j) - t))) (z j) := by
  have hterm1 : ∀ i : Fin N,
      HasGradientAt
        (fun zj : EuclideanSpace ℝ (Fin 3) ↦ ‖p i - Function.update z j zj i‖ ^ 2)
        (if i = j then (2 : ℝ) • (z j - p j) else 0) (z j) := fun i ↦ by
    by_cases hij : i = j
    · subst hij
      have hfun : (fun zj : EuclideanSpace ℝ (Fin 3) ↦ ‖p i - Function.update z i zj i‖ ^ 2) =
          (fun zj : EuclideanSpace ℝ (Fin 3) ↦ ‖p i - zj‖ ^ 2) :=
        funext fun zj ↦ by rw [Function.update_self]
      simpa only [hfun, ↓reduceIte] using hasGradientAt_norm_sq_sub_left (p i) (z i)
    · have hfun : (fun zj : EuclideanSpace ℝ (Fin 3) ↦ ‖p i - Function.update z j zj i‖ ^ 2) =
          (fun _ ↦ ‖p i - z i‖ ^ 2) := funext fun zj ↦ by rw [Function.update_of_ne hij]
      simpa only [hfun, hij, ↓reduceIte] using hasGradientAt_const_val (‖p i - z i‖ ^ 2) (z j)
  have hterm2 : ∀ i : Fin N,
      HasGradientAt
        (fun zj : EuclideanSpace ℝ (Fin 3) ↦
          ‖x i + cross3 r (x i) + t - Function.update z j zj i‖ ^ 2)
        (if i = j then (2 : ℝ) • (z j - x j - cross3 r (x j) - t) else 0) (z j) := fun i ↦ by
    by_cases hij : i = j
    · subst hij
      have hfun : (fun zj : EuclideanSpace ℝ (Fin 3) ↦
          ‖x i + cross3 r (x i) + t - Function.update z i zj i‖ ^ 2) =
          (fun zj : EuclideanSpace ℝ (Fin 3) ↦ ‖x i + cross3 r (x i) + t - zj‖ ^ 2) :=
        funext fun zj ↦ by rw [Function.update_self]
      have hsub : z i - (x i + cross3 r (x i) + t) = z i - x i - cross3 r (x i) - t := by abel
      simpa only [hfun, ↓reduceIte, hsub] using
        hasGradientAt_norm_sq_sub_left (x i + cross3 r (x i) + t) (z i)
    · have hfun : (fun zj : EuclideanSpace ℝ (Fin 3) ↦
          ‖x i + cross3 r (x i) + t - Function.update z j zj i‖ ^ 2) =
          (fun _ ↦ ‖x i + cross3 r (x i) + t - z i‖ ^ 2) :=
        funext fun zj ↦ by rw [Function.update_of_ne hij]
      simpa only [hfun, hij, ↓reduceIte] using
        hasGradientAt_const_val (‖x i + cross3 r (x i) + t - z i‖ ^ 2) (z j)
  have hsum1 : HasGradientAt (fun zj ↦ ∑ i : Fin N, ‖p i - Function.update z j zj i‖ ^ 2)
      ((2 : ℝ) • (z j - p j)) (z j) := by
    simpa only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using
      hasGradientAt_finset_sum Finset.univ fun i _hi ↦ hterm1 i
  have hsum2 : HasGradientAt
      (fun zj ↦ ∑ i : Fin N, ‖x i + cross3 r (x i) + t - Function.update z j zj i‖ ^ 2)
      ((2 : ℝ) • (z j - x j - cross3 r (x j) - t)) (z j) := by
    simpa only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using
      hasGradientAt_finset_sum Finset.univ fun i _hi ↦ hterm2 i
  have hfull := hasGradientAt_add (hasGradientAt_const_mul w₁ hsum1)
    (hasGradientAt_const_mul w₂ hsum2)
  have hgrad : w₁ • ((2 : ℝ) • (z j - p j)) +
        w₂ • ((2 : ℝ) • (z j - x j - cross3 r (x j) - t)) =
      (2 : ℝ) • (w₁ • (z j - p j) + w₂ • (z j - x j - cross3 r (x j) - t)) := by
    rw [smul_comm w₁ 2, smul_comm w₂ 2, ← smul_add]
  simpa only [rigidLinearizedObjective_def, hgrad] using hfull

/-- Stationarity equivalence for the `z j`-gradient when `w₂ ≠ 0`. -/
theorem rigid_z_stationarity_iff {N : ℕ} {w₁ w₂ : ℝ} (hw₂ : w₂ ≠ 0)
    (p x : Fin N → EuclideanSpace ℝ (Fin 3))
    (r t : EuclideanSpace ℝ (Fin 3))
    (z : Fin N → EuclideanSpace ℝ (Fin 3)) (j : Fin N) :
    ((2 : ℝ) • (w₁ • (z j - p j) + w₂ • (z j - x j - cross3 r (x j) - t)) = 0) ↔
      hatMatrix (x j) *ᵥ r.ofLp - t.ofLp + (1 + w₁ / w₂) • (z j).ofLp =
        (w₁ / w₂) • (p j).ofLp + (x j).ofLp := by
  rw [smul_eq_zero, or_iff_right two_ne_zero]
  have hscale : w₁ • (z j - p j) + w₂ • (z j - x j - cross3 r (x j) - t) = 0 ↔
      (w₁ / w₂) • (z j - p j) + (z j - x j - cross3 r (x j) - t) = 0 := by
    constructor <;> intro h
    · have h1 := congrArg (fun v ↦ w₂⁻¹ • v) h
      simpa [smul_add, smul_smul, inv_mul_eq_div, inv_mul_cancel₀ hw₂] using h1
    · have h1 := congrArg (fun v ↦ w₂ • v) h
      simpa [smul_add, smul_smul, mul_div_cancel₀ _ hw₂] using h1
  rw [hscale, cross3_eq_neg_hatMatrix]
  set lhs :=
    (w₁ / w₂) • (z j - p j) + (z j - x j - -(hatMatrix (x j)).toEuclideanLin r - t)
  have hof : lhs = 0 ↔ lhs.ofLp = 0 :=
    ⟨fun h ↦ by rw [h, WithLp.ofLp_zero], fun h ↦ by ext a; exact congrFun h a⟩
  rw [hof]
  dsimp only [lhs]
  rw [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sub, WithLp.ofLp_sub, WithLp.ofLp_sub,
    WithLp.ofLp_sub, WithLp.ofLp_neg, Matrix.toLpLin_apply, WithLp.ofLp_toLp]
  constructor <;> intro h <;> ext a <;> have ha := congrFun h a <;>
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply] at ha ⊢ <;>
    linear_combination ha

end Gradients

/-! ### 3. Block index equivalence and named matrix blocks -/

section Blocks

/-- Sum index type `Fin 3 ⊕ Fin 3 ⊕ (Fin N × Fin 3)` indexing the `(6 + 3 * N)` variables
`(r, t, z₁, ..., z_N)` of the linearized rigid registration system. -/
abbrev RigidIdx (N : ℕ) : Type := Fin 3 ⊕ Fin 3 ⊕ (Fin N × Fin 3)

/-- Equivalence between `RigidIdx N` and `Fin (6 + 3 * N)` packing `r` in indices `0..2`,
`t` in indices `3..5`, and `z i` in indices `6 + 3 * i .. 6 + 3 * i + 2`. -/
def rigidIdxEquiv (N : ℕ) : RigidIdx N ≃ Fin (6 + 3 * N) where
  toFun
    | Sum.inl a => ⟨a.1, by omega⟩
    | Sum.inr (Sum.inl a) => ⟨3 + a.1, by omega⟩
    | Sum.inr (Sum.inr (i, a)) => ⟨6 + 3 * i.1 + a.1, by omega⟩
  invFun k :=
    if h1 : k.1 < 3 then Sum.inl ⟨k.1, h1⟩
    else if h2 : k.1 < 6 then Sum.inr (Sum.inl ⟨k.1 - 3, by omega⟩)
    else Sum.inr (Sum.inr (⟨(k.1 - 6) / 3, by omega⟩, ⟨(k.1 - 6) % 3, by omega⟩))
  left_inv q := by
    rcases q with a | a | ⟨i, a⟩
    · simp [a.2]
    · have h1 : ¬ (3 + a.1 < 3) := by omega
      have h2 : 3 + a.1 < 6 := by omega
      simp [h1, h2]
    · have h1 : ¬ (6 + 3 * i.1 + a.1 < 3) := by omega
      have h2 : ¬ (6 + 3 * i.1 + a.1 < 6) := by omega
      have hdiv : (6 + 3 * i.1 + a.1 - 6) / 3 = i.1 := by omega
      have hmod : (6 + 3 * i.1 + a.1 - 6) % 3 = a.1 := by omega
      simp [h1, h2, hdiv, hmod]
  right_inv k := by
    by_cases h1 : k.1 < 3
    · simp [h1]
    · by_cases h2 : k.1 < 6
      · simp only [h1, ↓reduceDIte, h2]
        apply Fin.ext
        dsimp
        omega
      · simp only [h1, ↓reduceDIte, h2]
        apply Fin.ext
        dsimp
        omega

/-- Evaluation of `rigidIdxEquiv N` on the rotation block `Sum.inl a`. -/
@[simp]
theorem rigidIdxEquiv_inl (N : ℕ) (a : Fin 3) :
    rigidIdxEquiv N (Sum.inl a) = ⟨a.1, by omega⟩ := by rfl

/-- Evaluation of `rigidIdxEquiv N` on the translation block `Sum.inr (Sum.inl a)`. -/
@[simp]
theorem rigidIdxEquiv_inr_inl (N : ℕ) (a : Fin 3) :
    rigidIdxEquiv N (Sum.inr (Sum.inl a)) = ⟨3 + a.1, by omega⟩ := by rfl

/-- Evaluation of `rigidIdxEquiv N` on the target-point block `Sum.inr (Sum.inr (i, a))`. -/
@[simp]
theorem rigidIdxEquiv_inr_inr (N : ℕ) (i : Fin N) (a : Fin 3) :
    rigidIdxEquiv N (Sum.inr (Sum.inr (i, a))) = ⟨6 + 3 * i.1 + a.1, by omega⟩ := by rfl

/-- Inverse evaluation of `rigidIdxEquiv N` on indices `< 3`. -/
theorem rigidIdxEquiv_symm_of_lt_three {N : ℕ} (k : Fin (6 + 3 * N)) (hk : k.1 < 3) :
    (rigidIdxEquiv N).symm k = Sum.inl ⟨k.1, hk⟩ := by
  change ((if h1 : k.1 < 3 then Sum.inl ⟨k.1, h1⟩
    else if h2 : k.1 < 6 then Sum.inr (Sum.inl ⟨k.1 - 3, by omega⟩)
    else Sum.inr (Sum.inr (⟨(k.1 - 6) / 3, by omega⟩, ⟨(k.1 - 6) % 3, by omega⟩))) :
      RigidIdx N) = _
  split_ifs
  rfl

/-- Inverse evaluation of `rigidIdxEquiv N` on indices in `3..5`. -/
theorem rigidIdxEquiv_symm_of_lt_six {N : ℕ} (k : Fin (6 + 3 * N))
    (hk3 : ¬ k.1 < 3) (hk6 : k.1 < 6) :
    (rigidIdxEquiv N).symm k = Sum.inr (Sum.inl ⟨k.1 - 3, by omega⟩) := by
  change ((if h1 : k.1 < 3 then Sum.inl ⟨k.1, h1⟩
    else if h2 : k.1 < 6 then Sum.inr (Sum.inl ⟨k.1 - 3, by omega⟩)
    else Sum.inr (Sum.inr (⟨(k.1 - 6) / 3, by omega⟩, ⟨(k.1 - 6) % 3, by omega⟩))) :
      RigidIdx N) = _
  split_ifs
  rfl

/-- Inverse evaluation of `rigidIdxEquiv N` on indices `≥ 6`. -/
theorem rigidIdxEquiv_symm_of_six_le {N : ℕ} (k : Fin (6 + 3 * N)) (hk6 : ¬ k.1 < 6) :
    (rigidIdxEquiv N).symm k =
      Sum.inr (Sum.inr (⟨(k.1 - 6) / 3, by omega⟩, ⟨(k.1 - 6) % 3, by omega⟩)) := by
  change ((if h1 : k.1 < 3 then Sum.inl ⟨k.1, h1⟩
    else if h2 : k.1 < 6 then Sum.inr (Sum.inl ⟨k.1 - 3, by omega⟩)
    else Sum.inr (Sum.inr (⟨(k.1 - 6) / 3, by omega⟩, ⟨(k.1 - 6) % 3, by omega⟩))) :
      RigidIdx N) = _
  split_ifs
  · omega
  · rfl

/-- Inverse evaluation of `rigidIdxEquiv N` on `⟨a.1, _⟩`. -/
@[simp]
theorem rigidIdxEquiv_symm_mk_inl {N : ℕ} (a : Fin 3) (h : a.1 < 6 + 3 * N) :
    (rigidIdxEquiv N).symm ⟨a.1, h⟩ = Sum.inl a :=
  rigidIdxEquiv_symm_of_lt_three ⟨a.1, h⟩ a.2

/-- Inverse evaluation of `rigidIdxEquiv N` on `⟨3 + a.1, _⟩`. -/
@[simp]
theorem rigidIdxEquiv_symm_mk_inr_inl {N : ℕ} (a : Fin 3) (h : 3 + a.1 < 6 + 3 * N) :
    (rigidIdxEquiv N).symm ⟨3 + a.1, h⟩ = Sum.inr (Sum.inl a) := by
  have h1 : ¬ (3 + a.1 < 3) := by omega
  have h2 : 3 + a.1 < 6 := by omega
  simpa [Fin.ext_iff] using rigidIdxEquiv_symm_of_lt_six ⟨3 + a.1, h⟩ h1 h2

/-- Inverse evaluation of `rigidIdxEquiv N` on `⟨6 + 3 * i.1 + a.1, _⟩`. -/
@[simp]
theorem rigidIdxEquiv_symm_mk_inr_inr {N : ℕ} (i : Fin N) (a : Fin 3)
    (h : 6 + 3 * i.1 + a.1 < 6 + 3 * N) :
    (rigidIdxEquiv N).symm ⟨6 + 3 * i.1 + a.1, h⟩ = Sum.inr (Sum.inr (i, a)) := by
  have h1 : ¬ (6 + 3 * i.1 + a.1 < 6) := by omega
  have hdiv : (6 + 3 * i.1 + a.1 - 6) / 3 = i.1 := by omega
  have hmod : (6 + 3 * i.1 + a.1 - 6) % 3 = a.1 := by omega
  simpa [Fin.ext_iff, hdiv, hmod] using
    rigidIdxEquiv_symm_of_six_le ⟨6 + 3 * i.1 + a.1, h⟩ h1

/-- Top-left `3 × 3` rotation-rotation block
`A_{rr} = - ∑ i, hatMatrix (x i) * hatMatrix (x i)`. -/
def rigidArr {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  - ∑ i : Fin N, hatMatrix (x i) * hatMatrix (x i)

/-- Definitional expansion of `rigidArr`. -/
theorem rigidArr_def {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 3)) :
    rigidArr x = - ∑ i : Fin N, hatMatrix (x i) * hatMatrix (x i) := by rfl

/-- Entry `(a, b)` of `rigidArr x`. -/
@[simp, grind =]
theorem rigidArr_apply {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 3)) (a b : Fin 3) :
    rigidArr x a b = (- ∑ i : Fin N, hatMatrix (x i) * hatMatrix (x i)) a b := by rfl

/-- Top-middle `3 × 3` translation-rotation block `A_{tr} = ∑ i, hatMatrix (x i)`. -/
def rigidAtr {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  ∑ i : Fin N, hatMatrix (x i)

/-- Definitional expansion of `rigidAtr`. -/
theorem rigidAtr_def {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 3)) :
    rigidAtr x = ∑ i : Fin N, hatMatrix (x i) := by rfl

/-- Entry `(a, b)` of `rigidAtr x`. -/
@[simp, grind =]
theorem rigidAtr_apply {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 3)) (a b : Fin 3) :
    rigidAtr x a b = (∑ i : Fin N, hatMatrix (x i)) a b := by rfl

/-- Top-right `3 × 3N` target-rotation block `A_{zr}` stacking `-hatMatrix (x j)` horizontally. -/
def rigidAzr {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 3)) :
    Matrix (Fin 3) (Fin N × Fin 3) ℝ :=
  Matrix.of fun a jb ↦ - hatMatrix (x jb.1) a jb.2

/-- Definitional expansion of `rigidAzr`. -/
theorem rigidAzr_def {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 3)) :
    rigidAzr x = Matrix.of fun a jb ↦ - hatMatrix (x jb.1) a jb.2 := by rfl

/-- Entry `(a, jb)` of `rigidAzr x`. -/
@[simp, grind =]
theorem rigidAzr_apply {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 3))
    (a : Fin 3) (jb : Fin N × Fin 3) :
    rigidAzr x a jb = - hatMatrix (x jb.1) a jb.2 := by rfl

/-- Middle-left `3 × 3` rotation-translation block `A_{rt} = - ∑ i, hatMatrix (x i)`. -/
def rigidArt {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  - ∑ i : Fin N, hatMatrix (x i)

/-- Definitional expansion of `rigidArt`. -/
theorem rigidArt_def {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 3)) :
    rigidArt x = - ∑ i : Fin N, hatMatrix (x i) := by rfl

/-- Entry `(a, b)` of `rigidArt x`. -/
@[simp, grind =]
theorem rigidArt_apply {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 3)) (a b : Fin 3) :
    rigidArt x a b = (- ∑ i : Fin N, hatMatrix (x i)) a b := by rfl

/-- Middle-middle `3 × 3` translation-translation block `A_{tt} = N • 1`. -/
def rigidAtt (N : ℕ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (N : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)

/-- Definitional expansion of `rigidAtt`. -/
theorem rigidAtt_def (N : ℕ) :
    rigidAtt N = (N : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by rfl

/-- Entry `(a, b)` of `rigidAtt N`. -/
@[simp, grind =]
theorem rigidAtt_apply (N : ℕ) (a b : Fin 3) :
    rigidAtt N a b = ((N : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) a b := by rfl

/-- Middle-right `3 × 3N` target-translation block `A_{zt} = - [I  I  ...  I]`. -/
def rigidAzt (N : ℕ) : Matrix (Fin 3) (Fin N × Fin 3) ℝ :=
  Matrix.of fun a jb ↦ - (1 : Matrix (Fin 3) (Fin 3) ℝ) a jb.2

/-- Definitional expansion of `rigidAzt`. -/
theorem rigidAzt_def (N : ℕ) :
    rigidAzt N = Matrix.of fun a jb ↦ - (1 : Matrix (Fin 3) (Fin 3) ℝ) a jb.2 := by rfl

/-- Entry `(a, jb)` of `rigidAzt N`. -/
@[simp, grind =]
theorem rigidAzt_apply (N : ℕ) (a : Fin 3) (jb : Fin N × Fin 3) :
    rigidAzt N a jb = - (1 : Matrix (Fin 3) (Fin 3) ℝ) a jb.2 := by rfl

/-- Bottom-left `3N × 3` rotation-target block `A_{rz}` stacking `hatMatrix (x i)`. -/
def rigidArz {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 3)) :
    Matrix (Fin N × Fin 3) (Fin 3) ℝ :=
  Matrix.of fun ia b ↦ hatMatrix (x ia.1) ia.2 b

/-- Definitional expansion of `rigidArz`. -/
theorem rigidArz_def {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 3)) :
    rigidArz x = Matrix.of fun ia b ↦ hatMatrix (x ia.1) ia.2 b := by rfl

/-- Entry `(ia, b)` of `rigidArz x`. -/
@[simp, grind =]
theorem rigidArz_apply {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 3))
    (ia : Fin N × Fin 3) (b : Fin 3) :
    rigidArz x ia b = hatMatrix (x ia.1) ia.2 b := by rfl

/-- Bottom-middle `3N × 3` translation-target block `A_{tz} = - [I; I; ...; I]`. -/
def rigidAtz (N : ℕ) : Matrix (Fin N × Fin 3) (Fin 3) ℝ :=
  Matrix.of fun ia b ↦ - (1 : Matrix (Fin 3) (Fin 3) ℝ) ia.2 b

/-- Definitional expansion of `rigidAtz`. -/
theorem rigidAtz_def (N : ℕ) :
    rigidAtz N = Matrix.of fun ia b ↦ - (1 : Matrix (Fin 3) (Fin 3) ℝ) ia.2 b := by rfl

/-- Entry `(ia, b)` of `rigidAtz N`. -/
@[simp, grind =]
theorem rigidAtz_apply (N : ℕ) (ia : Fin N × Fin 3) (b : Fin 3) :
    rigidAtz N ia b = - (1 : Matrix (Fin 3) (Fin 3) ℝ) ia.2 b := by rfl

/-- Bottom-right `3N × 3N` target-target block `A_{zz} = (1 + w₁ / w₂) I_{3N}`. -/
noncomputable def rigidAzz (N : ℕ) (w₁ w₂ : ℝ) : Matrix (Fin N × Fin 3) (Fin N × Fin 3) ℝ :=
  Matrix.of fun ia jb ↦
    if ia.1 = jb.1 then (1 + w₁ / w₂) * (1 : Matrix (Fin 3) (Fin 3) ℝ) ia.2 jb.2 else 0

/-- Definitional expansion of `rigidAzz`. -/
theorem rigidAzz_def (N : ℕ) (w₁ w₂ : ℝ) :
    rigidAzz N w₁ w₂ = Matrix.of fun ia jb ↦
      if ia.1 = jb.1 then (1 + w₁ / w₂) * (1 : Matrix (Fin 3) (Fin 3) ℝ) ia.2 jb.2 else 0 :=
  by rfl

/-- Entry `(ia, jb)` of `rigidAzz N w₁ w₂`. -/
@[simp, grind =]
theorem rigidAzz_apply (N : ℕ) (w₁ w₂ : ℝ) (ia jb : Fin N × Fin 3) :
    rigidAzz N w₁ w₂ ia jb =
      if ia.1 = jb.1 then (1 + w₁ / w₂) * (1 : Matrix (Fin 3) (Fin 3) ℝ) ia.2 jb.2 else 0 :=
  by rfl

end Blocks

end Papers.arxiv_2401_02449
