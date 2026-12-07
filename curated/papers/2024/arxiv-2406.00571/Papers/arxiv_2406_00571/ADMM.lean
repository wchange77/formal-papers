module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisha Dayag, Kevin Bui, Fredrick Park,
   Jack Xin, "An Image Segmentation Model with Transformed Total Variation", arXiv:2406.00571
   (v1), https://arxiv.org/abs/2406.00571v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_00571.AugmentedLagrangian

/-!
# Helmholtz `V`-Subproblem and ADMM Algorithm for TTV Segmentation

Formalizes the Section 2 `V`-subproblem (equivalence with the periodic Helmholtz system and closed
2D DFT solution), dual multiplier and phase-mean updates, and the iterative Alternating Direction
Method of Multipliers (ADMM) procedure from Elisha Dayag, Kevin Bui,
Fredrick Park, and Jack Xin, *An Image Segmentation Model with Transformed Total Variation*,
`arXiv:2406.00571v1` (`https://arxiv.org/abs/2406.00571v1`).

## Main declarations

* **`V`-subproblem (periodic Helmholtz & 2D DFT solver)**:
  * `vSubproblemObj`, `vSubproblemObj_def`, `vSubproblemRHS`, `vSubproblemRHS_def`, `vUpdate`,
    `vUpdate_def`, `vUpdate_apply`, `ttvAugLagrangianReal_vSubproblem_decomp`,
    `vSubproblemObj_sub_eq_helmholtz`, `isMin_vSubproblemObj_iff_helmholtzOp_eq`,
    `helmholtzOp_vUpdate`, `vSubproblemObj_vUpdate_le`, `eq_vUpdate_of_vSubproblemObj_le`,
    `ttvAugLagrangianReal_vUpdate_le`, `ttvAugLagrangian_vUpdate_le`
* **Dual updates, `c`-update, and Algorithm 1**:
  * `pUpdate`, `pUpdate_def`, `qUpdate`, `qUpdate_def`, `cVecUpdate`, `cVecUpdate_def`,
    `cVecUpdate_apply_of_sum_ne_zero`, `ttvAugLagrangianReal_cVecUpdate_le`,
    `ttvAugLagrangian_cVecUpdate_le`
  * `admmStep`, `admmStep_def`, `admmIterate`, `admmIterate_zero`, `admmIterate_succ`,
    `admmIterate_subproblems_optimal`
  * `admmFrobNorm`, `admmFrobNorm_def`, `admmFrobNorm_pos_of_mem_fuzzySimplex`, `admmRelDiff`,
    `admmRelDiff_def`, `admmStopIter`, `admmStopIter_def`, `admmStopIter_le_maxIter`,
    `admmStopIter_spec`, `admmRun`, `admmRun_def`, `admmRun_mem_fuzzySimplex`,
    `admmRun_stopping_spec`, `exists_nontrivial_ttv_admm_step_witness`

## Source correspondence

`arXiv:2406.00571v1` (`conference_101719.tex`), Section 2:

* ADMM iteration scheme (lines 149–156): `admmStep`, `admmIterate`,
  `admmIterate_subproblems_optimal`.
* `V`-subproblem first-order Helmholtz condition and 2D DFT solution (lines 205–216):
  `vSubproblemObj`, `vSubproblemRHS`, `vUpdate`, `isMin_vSubproblemObj_iff_helmholtzOp_eq`,
  `helmholtzOp_vUpdate`, `ttvAugLagrangian_vUpdate_le`.
* `c_k`-subproblem update (lines 217–220) and Algorithm 1  (lines 222–242):
  `cVecUpdate`, `cVecUpdate_apply_of_sum_ne_zero`, `admmFrobNorm`,
  `admmFrobNorm_pos_of_mem_fuzzySimplex`, `admmRelDiff`, `admmStopIter`, `admmStopIter_spec`,
  `admmRun`, `admmRun_stopping_spec`.

## Formalization Notes

None (see `SimplexProjection.lean` and `SegmentationModel.lean` for display-index notes on lines
133 and 155).
-/

@[expose] public section

namespace Papers.arxiv_2406_00571

open scoped InnerProductSpace

/-! ### 1. `V`-subproblem: Helmholtz optimality equivalence and 2D DFT solver -/

section VSubproblem

variable {m n N : ℕ} [NeZero m] [NeZero n]

/-- Single-phase quadratic `V`-subproblem objective:
`⟪p_k, u_k - v_k⟫ + (β₁ / 2) ‖u_k - v_k‖² + ⟪q_k, ∇ v_k - d_k⟫ + (β₂ / 2) ‖∇ v_k - d_k‖²`. -/
noncomputable def vSubproblemObj (β₁ β₂ : ℝ)
    (u p : ImageSpace m n) (d q : GradSpace m n) (v : ImageSpace m n) : ℝ :=
  ⟪p, u - v⟫_ℝ + β₁ / 2 * ‖u - v‖ ^ 2 +
    ⟪q, discreteGrad v - d⟫_ℝ + β₂ / 2 * ‖discreteGrad v - d‖ ^ 2

/-- Unfolding identity for `vSubproblemObj`. -/
theorem vSubproblemObj_def (β₁ β₂ : ℝ)
    (u p : ImageSpace m n) (d q : GradSpace m n) (v : ImageSpace m n) :
    vSubproblemObj β₁ β₂ u p d q v =
      ⟪p, u - v⟫_ℝ + β₁ / 2 * ‖u - v‖ ^ 2 +
        ⟪q, discreteGrad v - d⟫_ℝ + β₂ / 2 * ‖discreteGrad v - d‖ ^ 2 :=
  rfl

/-- Right-hand side `p_k + β₁ u_k - ∇^⊤(q_k - β₂ d_k)` of the first-order Helmholtz optimality
system `(β₁ I - β₂ Δ) v_k = r_k`. -/
def vSubproblemRHS (β₁ β₂ : ℝ)
    (u p : ImageSpace m n) (d q : GradSpace m n) : ImageSpace m n :=
  p + β₁ • u - discreteGradAdjoint (q - β₂ • d)

/-- Unfolding identity for `vSubproblemRHS`. -/
theorem vSubproblemRHS_def (β₁ β₂ : ℝ)
    (u p : ImageSpace m n) (d q : GradSpace m n) :
    vSubproblemRHS β₁ β₂ u p d q = p + β₁ • u - discreteGradAdjoint (q - β₂ • d) :=
  rfl

/-- Closed-form 2D DFT `V`-update solving `(β₁ I - β₂ Δ) v_k = vSubproblemRHS ...`. -/
noncomputable def vUpdate (β₁ β₂ : ℝ)
    (U : Fin N → ImageSpace m n) (D : Fin N → GradSpace m n)
    (p : Fin N → ImageSpace m n) (q : Fin N → GradSpace m n) : Fin N → ImageSpace m n :=
  fun k ↦ helmholtzFourierSolve β₁ β₂ (vSubproblemRHS β₁ β₂ (U k) (p k) (D k) (q k))

/-- Unfolding identity for `vUpdate`. -/
theorem vUpdate_def (β₁ β₂ : ℝ)
    (U : Fin N → ImageSpace m n) (D : Fin N → GradSpace m n)
    (p : Fin N → ImageSpace m n) (q : Fin N → GradSpace m n) :
    vUpdate β₁ β₂ U D p q =
      fun k ↦ helmholtzFourierSolve β₁ β₂ (vSubproblemRHS β₁ β₂ (U k) (p k) (D k) (q k)) :=
  rfl

/-- Phasewise evaluation of `vUpdate`. -/
@[simp]
theorem vUpdate_apply (β₁ β₂ : ℝ)
    (U : Fin N → ImageSpace m n) (D : Fin N → GradSpace m n)
    (p : Fin N → ImageSpace m n) (q : Fin N → GradSpace m n) (k : Fin N) :
    vUpdate β₁ β₂ U D p q k =
      helmholtzFourierSolve β₁ β₂ (vSubproblemRHS β₁ β₂ (U k) (p k) (D k) (q k)) :=
  rfl

/-- Separability of the `V`-subproblem in `ttvAugLagrangianReal` across phases `k : Fin N`. -/
theorem ttvAugLagrangianReal_vSubproblem_decomp
    (f : ImageSpace m n) (lam a β₁ β₂ : ℝ)
    (U : Fin N → ImageSpace m n) (D : Fin N → GradSpace m n)
    (V₁ V₂ p : Fin N → ImageSpace m n) (q : Fin N → GradSpace m n) (c : Fin N → ℝ) :
    ttvAugLagrangianReal f lam a β₁ β₂ U D V₁ p q c -
        ttvAugLagrangianReal f lam a β₁ β₂ U D V₂ p q c =
      (∑ k : Fin N, vSubproblemObj β₁ β₂ (U k) (p k) (D k) (q k) (V₁ k)) -
        ∑ k : Fin N, vSubproblemObj β₁ β₂ (U k) (p k) (D k) (q k) (V₂ k) := by
  have hsum : ∀ V : Fin N → ImageSpace m n,
      (∑ k : Fin N, (⟪p k, U k - V k⟫_ℝ + β₁ / 2 * ‖U k - V k‖ ^ 2)) +
          (∑ k : Fin N,
            (⟪q k, discreteGrad (V k) - D k⟫_ℝ + β₂ / 2 * ‖discreteGrad (V k) - D k‖ ^ 2)) =
        ∑ k : Fin N, vSubproblemObj β₁ β₂ (U k) (p k) (D k) (q k) (V k) := by
    intro V
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [vSubproblemObj_def]
    ring
  rw [ttvAugLagrangianReal_def, ttvAugLagrangianReal_def]
  have h1 := hsum V₁
  have h2 := hsum V₂
  linarith

/-- Exact quadratic Taylor expansion of `vSubproblemObj` around any `v₀`:
`J(v₀ + h) - J(v₀) = ⟪(β₁ I - β₂ Δ) v₀ - r, h⟫ + (1 / 2) ⟪(β₁ I - β₂ Δ) h, h⟫`. -/
theorem vSubproblemObj_sub_eq_helmholtz (β₁ β₂ : ℝ)
    (u p : ImageSpace m n) (d q : GradSpace m n) (v₀ h : ImageSpace m n) :
    vSubproblemObj β₁ β₂ u p d q (v₀ + h) - vSubproblemObj β₁ β₂ u p d q v₀ =
      ⟪helmholtzOp β₁ β₂ v₀ - vSubproblemRHS β₁ β₂ u p d q, h⟫_ℝ +
        (1 / 2 : ℝ) * ⟪helmholtzOp β₁ β₂ h, h⟫_ℝ := by
  have h1 : u - (v₀ + h) = (u - v₀) - h := by abel
  have h2 : discreteGrad (v₀ + h) - d = (discreteGrad v₀ - d) + discreteGrad h := by
    rw [map_add]
    abel
  have hn1 : ‖(u - v₀) - h‖ ^ 2 = ‖u - v₀‖ ^ 2 - 2 * ⟪u - v₀, h⟫_ℝ + ‖h‖ ^ 2 :=
    norm_sub_sq_real (u - v₀) h
  have hn2 : ‖(discreteGrad v₀ - d) + discreteGrad h‖ ^ 2 =
      ‖discreteGrad v₀ - d‖ ^ 2 + 2 * ⟪discreteGrad v₀ - d, discreteGrad h⟫_ℝ +
        ‖discreteGrad h‖ ^ 2 :=
    norm_add_sq_real (discreteGrad v₀ - d) (discreteGrad h)
  have hip1 : ⟪p, (u - v₀) - h⟫_ℝ = ⟪p, u - v₀⟫_ℝ - ⟪p, h⟫_ℝ := inner_sub_right _ _ _
  have hip2 : ⟪q, (discreteGrad v₀ - d) + discreteGrad h⟫_ℝ =
      ⟪q, discreteGrad v₀ - d⟫_ℝ + ⟪discreteGradAdjoint q, h⟫_ℝ := by
    rw [inner_add_right, inner_discreteGrad_eq_inner_discreteGradAdjoint]
  have hip_grad : ⟪discreteGrad v₀ - d, discreteGrad h⟫_ℝ =
      ⟪-discreteLaplacian v₀, h⟫_ℝ - ⟪discreteGradAdjoint d, h⟫_ℝ := by
    rw [inner_sub_left, inner_discreteGrad_eq_inner_discreteGradAdjoint d h,
      ← inner_neg_discreteLaplacian_eq v₀ h]
  have hquad_h : ⟪helmholtzOp β₁ β₂ h, h⟫_ℝ = β₁ * ‖h‖ ^ 2 + β₂ * ‖discreteGrad h‖ ^ 2 := by
    rw [helmholtzOp_def, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      LinearMap.smul_apply, sub_eq_add_neg, ← smul_neg, inner_add_left, inner_smul_left,
      inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
      inner_neg_discreteLaplacian_eq, real_inner_self_eq_norm_sq]
  have hlin_h : ⟪helmholtzOp β₁ β₂ v₀ - vSubproblemRHS β₁ β₂ u p d q, h⟫_ℝ =
      β₁ * ⟪v₀, h⟫_ℝ + β₂ * ⟪-discreteLaplacian v₀, h⟫_ℝ - ⟪p, h⟫_ℝ - β₁ * ⟪u, h⟫_ℝ +
        ⟪discreteGradAdjoint q, h⟫_ℝ - β₂ * ⟪discreteGradAdjoint d, h⟫_ℝ := by
    rw [helmholtzOp_def, vSubproblemRHS_def, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_apply, LinearMap.smul_apply, map_sub, map_smul]
    simp only [inner_sub_left, inner_add_left, inner_smul_left, inner_neg_left,
      RCLike.conj_to_real]
    ring
  have huv : ⟪u - v₀, h⟫_ℝ = ⟪u, h⟫_ℝ - ⟪v₀, h⟫_ℝ := inner_sub_left _ _ _
  rw [vSubproblemObj_def, vSubproblemObj_def, h1, h2, hn1, hn2, hip1, hip2, hip_grad, huv,
    hlin_h, hquad_h]
  ring

/-- Equivalence between global optimality for the `V`-subproblem objective and the first-order
Helmholtz equation `(β₁ I - β₂ Δ) v₀ = p + β₁ u - ∇^⊤(q - β₂ d)` when `0 < β₁` and `0 ≤ β₂`. -/
theorem isMin_vSubproblemObj_iff_helmholtzOp_eq
    {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 ≤ β₂)
    (u p : ImageSpace m n) (d q : GradSpace m n) (v₀ : ImageSpace m n) :
    (∀ v, vSubproblemObj β₁ β₂ u p d q v₀ ≤ vSubproblemObj β₁ β₂ u p d q v) ↔
      helmholtzOp β₁ β₂ v₀ = vSubproblemRHS β₁ β₂ u p d q := by
  constructor
  · intro hmin
    set g := helmholtzOp β₁ β₂ v₀ - vSubproblemRHS β₁ β₂ u p d q
    by_contra h_eq
    have hg_ne : g ≠ 0 := sub_ne_zero.mpr h_eq
    have hg_pos : 0 < ‖g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg_ne)
    set A := ⟪helmholtzOp β₁ β₂ g, g⟫_ℝ
    have hA_ge : β₁ * ‖g‖ ^ 2 ≤ A := inner_helmholtzOp_self_ge β₁ hβ₂ g
    have hA_pos : 0 < A := lt_of_lt_of_le (mul_pos hβ₁ hg_pos) hA_ge
    let t : ℝ := -(‖g‖ ^ 2 / A)
    have hstep := vSubproblemObj_sub_eq_helmholtz β₁ β₂ u p d q v₀ (t • g)
    have hlin : ⟪g, t • g⟫_ℝ = t * ‖g‖ ^ 2 := by
      rw [inner_smul_right, real_inner_self_eq_norm_sq]
    have hquad : ⟪helmholtzOp β₁ β₂ (t • g), t • g⟫_ℝ = t ^ 2 * A := by
      rw [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      dsimp [A]
      ring
    have hval : t * ‖g‖ ^ 2 + (1 / 2 : ℝ) * (t ^ 2 * A) = -(‖g‖ ^ 4 / (2 * A)) := by
      dsimp [t]
      field_simp [hA_pos.ne']
      ring
    have hneg : vSubproblemObj β₁ β₂ u p d q (v₀ + t • g) -
        vSubproblemObj β₁ β₂ u p d q v₀ < 0 := by
      rw [hstep, hlin, hquad, hval]
      have hpow : 0 < ‖g‖ ^ 4 := pow_pos (norm_pos_iff.mpr hg_ne) 4
      linarith [div_pos hpow (mul_pos zero_lt_two hA_pos)]
    linarith [hmin (v₀ + t • g)]
  · intro heq v
    have hv : v = v₀ + (v - v₀) := by abel
    have hdiff := vSubproblemObj_sub_eq_helmholtz β₁ β₂ u p d q v₀ (v - v₀)
    rw [← hv, heq, sub_self, inner_zero_left, zero_add] at hdiff
    have hcoerc : 0 ≤ (1 / 2 : ℝ) * ⟪helmholtzOp β₁ β₂ (v - v₀), v - v₀⟫_ℝ := by
      have hge := inner_helmholtzOp_self_ge β₁ hβ₂ (v - v₀)
      have hnn : 0 ≤ β₁ * ‖v - v₀‖ ^ 2 := by positivity
      linarith
    linarith

/-- The 2D DFT `V`-update satisfies the exact Helmholtz optimality system
`(β₁ I - β₂ Δ) (vUpdate ...) = vSubproblemRHS ...` for `0 < β₁` and `0 ≤ β₂`. -/
theorem helmholtzOp_vUpdate
    {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 ≤ β₂)
    (U : Fin N → ImageSpace m n) (D : Fin N → GradSpace m n)
    (p : Fin N → ImageSpace m n) (q : Fin N → GradSpace m n) (k : Fin N) :
    helmholtzOp β₁ β₂ (vUpdate β₁ β₂ U D p q k) =
      vSubproblemRHS β₁ β₂ (U k) (p k) (D k) (q k) := by
  rw [vUpdate_apply]
  exact helmholtzOp_helmholtzFourierSolve hβ₁ hβ₂ _

/-- Global optimality of `vUpdate` for each phase `k` of `vSubproblemObj` when `0 < β₁` and
`0 ≤ β₂`. -/
theorem vSubproblemObj_vUpdate_le
    {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 ≤ β₂)
    (U : Fin N → ImageSpace m n) (D : Fin N → GradSpace m n)
    (p : Fin N → ImageSpace m n) (q : Fin N → GradSpace m n)
    (k : Fin N) (v : ImageSpace m n) :
    vSubproblemObj β₁ β₂ (U k) (p k) (D k) (q k) (vUpdate β₁ β₂ U D p q k) ≤
      vSubproblemObj β₁ β₂ (U k) (p k) (D k) (q k) v :=
  (isMin_vSubproblemObj_iff_helmholtzOp_eq hβ₁ hβ₂ (U k) (p k) (D k) (q k) _).mpr
    (helmholtzOp_vUpdate hβ₁ hβ₂ U D p q k) v

/-- Uniqueness of the `V`-subproblem minimizer: any minimizer of `vSubproblemObj` equals `vUpdate`
when `0 < β₁` and `0 ≤ β₂`. -/
theorem eq_vUpdate_of_vSubproblemObj_le
    {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 ≤ β₂)
    (U : Fin N → ImageSpace m n) (D : Fin N → GradSpace m n)
    (p : Fin N → ImageSpace m n) (q : Fin N → GradSpace m n)
    (k : Fin N) {v : ImageSpace m n}
    (hmin : ∀ v', vSubproblemObj β₁ β₂ (U k) (p k) (D k) (q k) v ≤
      vSubproblemObj β₁ β₂ (U k) (p k) (D k) (q k) v') :
    v = vUpdate β₁ β₂ U D p q k := by
  have heq := (isMin_vSubproblemObj_iff_helmholtzOp_eq hβ₁ hβ₂ (U k) (p k) (D k) (q k) v).mp hmin
  apply helmholtzOp_injective hβ₁ hβ₂
  rw [heq, helmholtzOp_vUpdate hβ₁ hβ₂ U D p q k]

/-- Global optimality of `vUpdate` for `ttvAugLagrangianReal` when `0 < β₁` and `0 ≤ β₂`. -/
theorem ttvAugLagrangianReal_vUpdate_le
    (f : ImageSpace m n) (lam a : ℝ) {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 ≤ β₂)
    (U : Fin N → ImageSpace m n) (D : Fin N → GradSpace m n)
    (V p : Fin N → ImageSpace m n) (q : Fin N → GradSpace m n) (c : Fin N → ℝ) :
    ttvAugLagrangianReal f lam a β₁ β₂ U D (vUpdate β₁ β₂ U D p q) p q c ≤
      ttvAugLagrangianReal f lam a β₁ β₂ U D V p q c := by
  have hdiff := ttvAugLagrangianReal_vSubproblem_decomp f lam a β₁ β₂
    U D (vUpdate β₁ β₂ U D p q) V p q c
  have hle : (∑ k : Fin N,
      vSubproblemObj β₁ β₂ (U k) (p k) (D k) (q k) (vUpdate β₁ β₂ U D p q k)) ≤
      ∑ k : Fin N, vSubproblemObj β₁ β₂ (U k) (p k) (D k) (q k) (V k) :=
    Finset.sum_le_sum fun k _ ↦ vSubproblemObj_vUpdate_le hβ₁ hβ₂ U D p q k (V k)
  linarith

/-- Global optimality of `vUpdate` for the full extended-real `ttvAugLagrangian` when `0 < β₁` and
`0 ≤ β₂`. -/
theorem ttvAugLagrangian_vUpdate_le
    (f : ImageSpace m n) (lam a : ℝ) {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 ≤ β₂)
    (U : Fin N → ImageSpace m n) (D : Fin N → GradSpace m n)
    (V p : Fin N → ImageSpace m n) (q : Fin N → GradSpace m n) (c : Fin N → ℝ) :
    ttvAugLagrangian f lam a β₁ β₂ U D (vUpdate β₁ β₂ U D p q) p q c ≤
      ttvAugLagrangian f lam a β₁ β₂ U D V p q c := by
  by_cases hU : U ∈ fuzzySimplex N m n
  · rw [ttvAugLagrangian_of_mem hU, ttvAugLagrangian_of_mem hU, EReal.coe_le_coe_iff]
    exact ttvAugLagrangianReal_vUpdate_le f lam a hβ₁ hβ₂ U D V p q c
  · rw [ttvAugLagrangian_of_notMem hU, ttvAugLagrangian_of_notMem hU]

end VSubproblem

/-! ### 2. Dual multiplier updates, `c`-update, and iterative ADMM procedure -/

section ADMMAlgorithm

variable {m n N : ℕ} [NeZero m] [NeZero n]

/-- Dual multiplier update `p^{t+1} = p^t + β₁ (U^{t+1} - V^{t+1})` for the simplex-splitting
constraint `U = V`. -/
def pUpdate {m n N : ℕ} (β₁ : ℝ)
    (p U V : Fin N → ImageSpace m n) : Fin N → ImageSpace m n :=
  fun k ↦ p k + β₁ • (U k - V k)

/-- Unfolding identity for `pUpdate`. -/
theorem pUpdate_def {m n N : ℕ} (β₁ : ℝ)
    (p U V : Fin N → ImageSpace m n) :
    pUpdate β₁ p U V = fun k ↦ p k + β₁ • (U k - V k) :=
  rfl

/-- Dual multiplier update `q_k^{t+1} = q_k^t + β₂ (∇ v_k^{t+1} - d_k^{t+1})` for the gradient
splitting constraint `D_k = ∇ V_k`. -/
def qUpdate (β₂ : ℝ)
    (q : Fin N → GradSpace m n) (V : Fin N → ImageSpace m n)
    (D : Fin N → GradSpace m n) : Fin N → GradSpace m n :=
  fun k ↦ q k + β₂ • (discreteGrad (V k) - D k)

/-- Unfolding identity for `qUpdate`. -/
theorem qUpdate_def (β₂ : ℝ)
    (q : Fin N → GradSpace m n) (V : Fin N → ImageSpace m n)
    (D : Fin N → GradSpace m n) :
    qUpdate β₂ q V D = fun k ↦ q k + β₂ • (discreteGrad (V k) - D k) :=
  rfl

/-- Phasewise intensity update `c_k^{t+1} = cUpdate f u_k^{t+1} c_k^t` across all `k : Fin N`. -/
noncomputable def cVecUpdate {m n N : ℕ}
    (f : ImageSpace m n) (U : Fin N → ImageSpace m n) (cPrev : Fin N → ℝ) : Fin N → ℝ :=
  fun k ↦ cUpdate f (U k) (cPrev k)

/-- Unfolding identity for `cVecUpdate`. -/
theorem cVecUpdate_def {m n N : ℕ}
    (f : ImageSpace m n) (U : Fin N → ImageSpace m n) (cPrev : Fin N → ℝ) :
    cVecUpdate f U cPrev = fun k ↦ cUpdate f (U k) (cPrev k) :=
  rfl

/-- Closed-form weighted pixel average formula for phase `k` of `cVecUpdate` when
`∑ ij, U k ij ≠ 0`. -/
theorem cVecUpdate_apply_of_sum_ne_zero {m n N : ℕ}
    (f : ImageSpace m n) (U : Fin N → ImageSpace m n) (cPrev : Fin N → ℝ) (k : Fin N)
    (hk : ∑ ij : Fin m × Fin n, U k ij ≠ 0) :
    cVecUpdate f U cPrev k =
      (∑ ij : Fin m × Fin n, f ij * U k ij) / (∑ ij : Fin m × Fin n, U k ij) :=
  cUpdate_of_sum_ne_zero f (U k) (cPrev k) hk

/-- Global optimality of `cVecUpdate` with respect to `c` in `ttvAugLagrangianReal` whenever
`U ∈ fuzzySimplex N m n`. -/
theorem ttvAugLagrangianReal_cVecUpdate_le
    (f : ImageSpace m n) (lam a β₁ β₂ : ℝ)
    {U : Fin N → ImageSpace m n} (hU : U ∈ fuzzySimplex N m n)
    (D : Fin N → GradSpace m n) (V p : Fin N → ImageSpace m n)
    (q : Fin N → GradSpace m n) (cPrev c : Fin N → ℝ) :
    ttvAugLagrangianReal f lam a β₁ β₂ U D V p q (cVecUpdate f U cPrev) ≤
      ttvAugLagrangianReal f lam a β₁ β₂ U D V p q c := by
  rw [ttvAugLagrangianReal_def, ttvAugLagrangianReal_def]
  refine add_le_add (add_le_add ?_ le_rfl) le_rfl
  refine Finset.sum_le_sum fun k _ ↦ add_le_add ?_ le_rfl
  exact fidelityInner_cUpdate_le_of_nonneg f (U k) (cPrev k)
    (fun ⟨i, j⟩ ↦ fuzzySimplex_nonneg hU k i j) (c k)

/-- Global optimality of `cVecUpdate` with respect to `c` in the extended-real
`ttvAugLagrangian`. -/
theorem ttvAugLagrangian_cVecUpdate_le
    (f : ImageSpace m n) (lam a β₁ β₂ : ℝ)
    (U : Fin N → ImageSpace m n) (D : Fin N → GradSpace m n)
    (V p : Fin N → ImageSpace m n) (q : Fin N → GradSpace m n)
    (cPrev c : Fin N → ℝ) :
    ttvAugLagrangian f lam a β₁ β₂ U D V p q (cVecUpdate f U cPrev) ≤
      ttvAugLagrangian f lam a β₁ β₂ U D V p q c := by
  by_cases hU : U ∈ fuzzySimplex N m n
  · rw [ttvAugLagrangian_of_mem hU, ttvAugLagrangian_of_mem hU, EReal.coe_le_coe_iff]
    exact ttvAugLagrangianReal_cVecUpdate_le f lam a β₁ β₂ hU D V p q cPrev c
  · rw [ttvAugLagrangian_of_notMem hU, ttvAugLagrangian_of_notMem hU]

/-- One full iteration `(U^t, D^t, V^t, p^t, q^t, c^t) ↦ (U^{t+1}, D^{t+1}, V^{t+1}, p^{t+1},
q^{t+1}, c^{t+1})` of the TTV segmentation ADMM procedure, where `U^{t+1}` and `D^{t+1}` are
computed in parallel from `(V^t, p^t, q^t, c^t)` and `V^{t+1}` uses `(U^{t+1}, D^{t+1}, p^t, q^t)`
followed by the dual updates and `c^{t+1}`. -/
noncomputable def admmStep
    (f : ImageSpace m n) (lam a β₁ β₂ : ℝ)
    (x : (Fin N → ImageSpace m n) × (Fin N → GradSpace m n) ×
      (Fin N → ImageSpace m n) × (Fin N → ImageSpace m n) ×
      (Fin N → GradSpace m n) × (Fin N → ℝ)) :
    (Fin N → ImageSpace m n) × (Fin N → GradSpace m n) ×
      (Fin N → ImageSpace m n) × (Fin N → ImageSpace m n) ×
      (Fin N → GradSpace m n) × (Fin N → ℝ) :=
  let (_, _, V, p, q, c) := x
  let U' := uUpdate f β₁ V p c
  let D' := dUpdate lam a β₂ V q
  let V' := vUpdate β₁ β₂ U' D' p q
  let p' := pUpdate β₁ p U' V'
  let q' := qUpdate β₂ q V' D'
  let c' := cVecUpdate f U' c
  (U', D', V', p', q', c')

/-- Unfolding identity for `admmStep`. -/
theorem admmStep_def
    (f : ImageSpace m n) (lam a β₁ β₂ : ℝ)
    (U : Fin N → ImageSpace m n) (D : Fin N → GradSpace m n)
    (V p : Fin N → ImageSpace m n) (q : Fin N → GradSpace m n) (c : Fin N → ℝ) :
    admmStep f lam a β₁ β₂ (U, D, V, p, q, c) =
      let U' := uUpdate f β₁ V p c
      let D' := dUpdate lam a β₂ V q
      let V' := vUpdate β₁ β₂ U' D' p q
      let p' := pUpdate β₁ p U' V'
      let q' := qUpdate β₂ q V' D'
      let c' := cVecUpdate f U' c
      (U', D', V', p', q', c') :=
  rfl

/-- Sequence of ADMM iterates `(U^t, D^t, V^t, p^t, q^t, c^t)` generated from initial variables
`(U⁰, D⁰, V⁰, p⁰, q⁰, c⁰)`. -/
noncomputable def admmIterate
    (f : ImageSpace m n) (lam a β₁ β₂ : ℝ)
    (init : (Fin N → ImageSpace m n) × (Fin N → GradSpace m n) ×
      (Fin N → ImageSpace m n) × (Fin N → ImageSpace m n) ×
      (Fin N → GradSpace m n) × (Fin N → ℝ)) :
    ℕ → (Fin N → ImageSpace m n) × (Fin N → GradSpace m n) ×
      (Fin N → ImageSpace m n) × (Fin N → ImageSpace m n) ×
      (Fin N → GradSpace m n) × (Fin N → ℝ)
  | 0 => init
  | t + 1 => admmStep f lam a β₁ β₂ (admmIterate f lam a β₁ β₂ init t)

/-- Initial iterate `t = 0` of `admmIterate`. -/
@[simp]
theorem admmIterate_zero
    (f : ImageSpace m n) (lam a β₁ β₂ : ℝ)
    (init : (Fin N → ImageSpace m n) × (Fin N → GradSpace m n) ×
      (Fin N → ImageSpace m n) × (Fin N → ImageSpace m n) ×
      (Fin N → GradSpace m n) × (Fin N → ℝ)) :
    admmIterate f lam a β₁ β₂ init 0 = init :=
  rfl

/-- Successor step `t + 1` of `admmIterate`. -/
@[simp]
theorem admmIterate_succ
    (f : ImageSpace m n) (lam a β₁ β₂ : ℝ)
    (init : (Fin N → ImageSpace m n) × (Fin N → GradSpace m n) ×
      (Fin N → ImageSpace m n) × (Fin N → ImageSpace m n) ×
      (Fin N → GradSpace m n) × (Fin N → ℝ)) (t : ℕ) :
    admmIterate f lam a β₁ β₂ init (t + 1) =
      admmStep f lam a β₁ β₂ (admmIterate f lam a β₁ β₂ init t) :=
  rfl

/-- Simultaneous subproblem optimality and dual-update law satisfied at every ADMM step `t → t + 1`
when `0 < N`, `0 < a`, `0 ≤ lam`, `0 < β₁`, and `0 < β₂`. -/
theorem admmIterate_subproblems_optimal
    (hN : 0 < N) (f : ImageSpace m n) {lam a β₁ β₂ : ℝ}
    (ha : 0 < a) (hlam : 0 ≤ lam) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (init : (Fin N → ImageSpace m n) × (Fin N → GradSpace m n) ×
      (Fin N → ImageSpace m n) × (Fin N → ImageSpace m n) ×
      (Fin N → GradSpace m n) × (Fin N → ℝ)) (t : ℕ) :
    let (_, D_t, V_t, p_t, q_t, c_t) := admmIterate f lam a β₁ β₂ init t
    let (U_next, D_next, V_next, p_next, q_next, c_next) :=
      admmIterate f lam a β₁ β₂ init (t + 1)
    U_next ∈ fuzzySimplex N m n ∧
      (∀ U', ttvAugLagrangian f lam a β₁ β₂ U_next D_t V_t p_t q_t c_t ≤
        ttvAugLagrangian f lam a β₁ β₂ U' D_t V_t p_t q_t c_t) ∧
      (∀ D', ttvAugLagrangian f lam a β₁ β₂ U_next D_next V_t p_t q_t c_t ≤
        ttvAugLagrangian f lam a β₁ β₂ U_next D' V_t p_t q_t c_t) ∧
      (∀ V', ttvAugLagrangian f lam a β₁ β₂ U_next D_next V_next p_t q_t c_t ≤
        ttvAugLagrangian f lam a β₁ β₂ U_next D_next V' p_t q_t c_t) ∧
      p_next = pUpdate β₁ p_t U_next V_next ∧
      q_next = qUpdate β₂ q_t V_next D_next ∧
      (∀ c', ttvAugLagrangian f lam a β₁ β₂ U_next D_next V_next p_next q_next c_next ≤
        ttvAugLagrangian f lam a β₁ β₂ U_next D_next V_next p_next q_next c') := by
  rcases h : admmIterate f lam a β₁ β₂ init t with ⟨U_t, D_t, V_t, p_t, q_t, c_t⟩
  rw [admmIterate_succ, h, admmStep_def]
  dsimp only
  refine ⟨uUpdate_mem_fuzzySimplex hN f β₁ V_t p_t c_t,
    fun U' ↦ ttvAugLagrangian_uUpdate_le hN f lam a hβ₁ β₂ U' D_t V_t p_t q_t c_t,
    fun D' ↦ ttvAugLagrangian_dUpdate_le f ha hlam β₁ hβ₂ _ D' V_t p_t q_t c_t,
    fun V' ↦ ttvAugLagrangian_vUpdate_le f lam a hβ₁ hβ₂.le _ _ V' p_t q_t c_t,
    rfl, rfl,
    fun c' ↦ ttvAugLagrangian_cVecUpdate_le f lam a β₁ β₂ _ _ _ _ _ c_t c'⟩

/-- Frobenius norm `‖U‖_F = √(∑_k ‖U_k‖²)` of an `N`-phase membership tensor. -/
noncomputable def admmFrobNorm {m n N : ℕ} (U : Fin N → ImageSpace m n) : ℝ :=
  Real.sqrt (∑ k : Fin N, ‖U k‖ ^ 2)

/-- Unfolding identity for `admmFrobNorm`. -/
theorem admmFrobNorm_def {m n N : ℕ} (U : Fin N → ImageSpace m n) :
    admmFrobNorm U = Real.sqrt (∑ k : Fin N, ‖U k‖ ^ 2) :=
  rfl

/-- Strict positivity `0 < admmFrobNorm U` for every `U ∈ fuzzySimplex N m n` on a nonempty
`m × n` grid (`[NeZero m]`, `[NeZero n]`). -/
theorem admmFrobNorm_pos_of_mem_fuzzySimplex
    {U : Fin N → ImageSpace m n} (hU : U ∈ fuzzySimplex N m n) :
    0 < admmFrobNorm U := by
  rw [admmFrobNorm_def, Real.sqrt_pos]
  have h0 : ∃ k : Fin N, U k (0, 0) ≠ 0 := by
    by_contra hall
    push Not at hall
    have hsum := fuzzySimplex_sum_eq_one hU 0 0
    simp [hall] at hsum
  obtain ⟨k₀, hk₀⟩ := h0
  have hk₀_pos : 0 < U k₀ (0, 0) ^ 2 := sq_pos_of_ne_zero hk₀
  have hnorm_pos : 0 < ‖U k₀‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have hge : U k₀ (0, 0) ^ 2 ≤ ∑ ij : Fin m × Fin n, U k₀ ij ^ 2 :=
      Finset.single_le_sum (f := fun ij : Fin m × Fin n ↦ U k₀ ij ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ ((0 : Fin m), (0 : Fin n)))
    exact lt_of_lt_of_le hk₀_pos hge
  exact lt_of_lt_of_le hnorm_pos
    (Finset.single_le_sum (f := fun k : Fin N ↦ ‖U k‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k₀))

/-- Relative Frobenius difference `‖U - UPrev‖_F / ‖U‖_F` between consecutive membership
iterates. -/
noncomputable def admmRelDiff {m n N : ℕ} (U UPrev : Fin N → ImageSpace m n) : ℝ :=
  admmFrobNorm (U - UPrev) / admmFrobNorm U

/-- Unfolding identity for `admmRelDiff`. -/
theorem admmRelDiff_def {m n N : ℕ} (U UPrev : Fin N → ImageSpace m n) :
    admmRelDiff U UPrev = admmFrobNorm (U - UPrev) / admmFrobNorm U :=
  rfl

/-- Stopping iteration index `T ≤ maxIter` for bounded-iteration ADMM execution: the least step
`1 ≤ t ≤ maxIter` satisfying `admmRelDiff U^t U^{t-1} ≤ ε` if such a step exists, and `maxIter`
otherwise. -/
noncomputable def admmStopIter
    (f : ImageSpace m n) (lam a β₁ β₂ ε : ℝ) (maxIter : ℕ)
    (V₀ p₀ : Fin N → ImageSpace m n) (q₀ : Fin N → GradSpace m n) (c₀ : Fin N → ℝ) : ℕ := by
  classical
  let init := (fuzzySimplexProj V₀, (0 : Fin N → GradSpace m n), V₀, p₀, q₀, c₀)
  let seq := admmIterate f lam a β₁ β₂ init
  let stopSet := (Finset.Icc 1 maxIter).filter
    (fun t ↦ admmRelDiff (seq t).1 (seq (t - 1)).1 ≤ ε)
  exact if h : stopSet.Nonempty then stopSet.min' h else maxIter

/-- Unfolding identity for `admmStopIter`. -/
theorem admmStopIter_def
    (f : ImageSpace m n) (lam a β₁ β₂ ε : ℝ) (maxIter : ℕ)
    (V₀ p₀ : Fin N → ImageSpace m n) (q₀ : Fin N → GradSpace m n) (c₀ : Fin N → ℝ) :
    admmStopIter f lam a β₁ β₂ ε maxIter V₀ p₀ q₀ c₀ = (by
      classical
      let init := (fuzzySimplexProj V₀, (0 : Fin N → GradSpace m n), V₀, p₀, q₀, c₀)
      let seq := admmIterate f lam a β₁ β₂ init
      let stopSet := (Finset.Icc 1 maxIter).filter
        (fun t ↦ admmRelDiff (seq t).1 (seq (t - 1)).1 ≤ ε)
      exact if h : stopSet.Nonempty then stopSet.min' h else maxIter) :=
  rfl

/-- The stopping iteration index `admmStopIter` never exceeds `maxIter`. -/
theorem admmStopIter_le_maxIter
    (f : ImageSpace m n) (lam a β₁ β₂ ε : ℝ) (maxIter : ℕ)
    (V₀ p₀ : Fin N → ImageSpace m n) (q₀ : Fin N → GradSpace m n) (c₀ : Fin N → ℝ) :
    admmStopIter f lam a β₁ β₂ ε maxIter V₀ p₀ q₀ c₀ ≤ maxIter := by
  classical
  rw [admmStopIter_def]
  dsimp only
  split_ifs with h
  · have hmem := Finset.min'_mem _ h
    rw [Finset.mem_filter, Finset.mem_Icc] at hmem
    exact hmem.1.2
  · exact le_rfl

/-- Exact termination dichotomy for `admmStopIter`: either early relative-difference convergence
occurs at the first step `1 ≤ T ≤ maxIter` where `admmRelDiff U^T U^{T-1} ≤ ε` (with all earlier
steps `1 ≤ s < T` strictly exceeding `ε`), or `T = maxIter` and every step `1 ≤ t ≤ maxIter`
strictly exceeds `ε`. -/
theorem admmStopIter_spec
    (f : ImageSpace m n) (lam a β₁ β₂ ε : ℝ) (maxIter : ℕ)
    (V₀ p₀ : Fin N → ImageSpace m n) (q₀ : Fin N → GradSpace m n) (c₀ : Fin N → ℝ) :
    let init := (fuzzySimplexProj V₀, (0 : Fin N → GradSpace m n), V₀, p₀, q₀, c₀)
    let seq := admmIterate f lam a β₁ β₂ init
    let T := admmStopIter f lam a β₁ β₂ ε maxIter V₀ p₀ q₀ c₀
    T ≤ maxIter ∧
      ((1 ≤ T ∧ admmRelDiff (seq T).1 (seq (T - 1)).1 ≤ ε ∧
          ∀ s ∈ Finset.Ico 1 T, ε < admmRelDiff (seq s).1 (seq (s - 1)).1) ∨
        (T = maxIter ∧ ∀ t ∈ Finset.Icc 1 maxIter, ε < admmRelDiff (seq t).1 (seq (t - 1)).1)) := by
  classical
  dsimp only
  let init := (fuzzySimplexProj V₀, (0 : Fin N → GradSpace m n), V₀, p₀, q₀, c₀)
  let seq := admmIterate f lam a β₁ β₂ init
  let stopSet := (Finset.Icc 1 maxIter).filter
    (fun t ↦ admmRelDiff (seq t).1 (seq (t - 1)).1 ≤ ε)
  refine ⟨admmStopIter_le_maxIter f lam a β₁ β₂ ε maxIter V₀ p₀ q₀ c₀, ?_⟩
  have hT_eq : admmStopIter f lam a β₁ β₂ ε maxIter V₀ p₀ q₀ c₀ =
      if h : stopSet.Nonempty then stopSet.min' h else maxIter := rfl
  rw [hT_eq]
  split_ifs with h
  · left
    have hmem := Finset.min'_mem stopSet h
    rw [Finset.mem_filter, Finset.mem_Icc] at hmem
    refine ⟨hmem.1.1, hmem.2, fun s hs ↦ ?_⟩
    rw [Finset.mem_Ico] at hs
    by_contra hle
    have hs_stop : s ∈ stopSet := by
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hs.1, le_trans hs.2.le hmem.1.2⟩, not_lt.mp hle⟩
    exact not_le_of_gt hs.2 (Finset.min'_le stopSet s hs_stop)
  · right
    refine ⟨rfl, fun t ht ↦ ?_⟩
    by_contra hle
    exact h ⟨t, Finset.mem_filter.mpr ⟨ht, not_lt.mp hle⟩⟩

/-- Bounded-iteration execution of the TTV segmentation ADMM procedure starting from
`(proj_𝒮(V₀), 0, V₀, p₀, q₀, c₀)` and halting at iteration `T = admmStopIter ...`, returning
`(U^T, c^T)`. -/
noncomputable def admmRun
    (f : ImageSpace m n) (lam a β₁ β₂ ε : ℝ) (maxIter : ℕ)
    (V₀ p₀ : Fin N → ImageSpace m n) (q₀ : Fin N → GradSpace m n) (c₀ : Fin N → ℝ) :
    (Fin N → ImageSpace m n) × (Fin N → ℝ) :=
  let init := (fuzzySimplexProj V₀, (0 : Fin N → GradSpace m n), V₀, p₀, q₀, c₀)
  let seq := admmIterate f lam a β₁ β₂ init
  let T := admmStopIter f lam a β₁ β₂ ε maxIter V₀ p₀ q₀ c₀
  ((seq T).1, (seq T).2.2.2.2.2)

/-- Unfolding identity for `admmRun`. -/
theorem admmRun_def
    (f : ImageSpace m n) (lam a β₁ β₂ ε : ℝ) (maxIter : ℕ)
    (V₀ p₀ : Fin N → ImageSpace m n) (q₀ : Fin N → GradSpace m n) (c₀ : Fin N → ℝ) :
    admmRun f lam a β₁ β₂ ε maxIter V₀ p₀ q₀ c₀ =
      let init := (fuzzySimplexProj V₀, (0 : Fin N → GradSpace m n), V₀, p₀, q₀, c₀)
      let seq := admmIterate f lam a β₁ β₂ init
      let T := admmStopIter f lam a β₁ β₂ ε maxIter V₀ p₀ q₀ c₀
      ((seq T).1, (seq T).2.2.2.2.2) :=
  rfl

/-- Every membership output `U^T` returned by `admmRun` when `0 < N` belongs to
`fuzzySimplex N m n` and has strictly positive Frobenius norm `0 < admmFrobNorm U^T`. -/
theorem admmRun_mem_fuzzySimplex (hN : 0 < N)
    (f : ImageSpace m n) (lam a β₁ β₂ ε : ℝ) (maxIter : ℕ)
    (V₀ p₀ : Fin N → ImageSpace m n) (q₀ : Fin N → GradSpace m n) (c₀ : Fin N → ℝ) :
    (admmRun f lam a β₁ β₂ ε maxIter V₀ p₀ q₀ c₀).1 ∈ fuzzySimplex N m n ∧
      0 < admmFrobNorm (admmRun f lam a β₁ β₂ ε maxIter V₀ p₀ q₀ c₀).1 := by
  let init := (fuzzySimplexProj V₀, (0 : Fin N → GradSpace m n), V₀, p₀, q₀, c₀)
  have hseq : ∀ t : ℕ, (admmIterate f lam a β₁ β₂ init t).1 ∈ fuzzySimplex N m n := by
    intro t
    induction t with
    | zero => exact fuzzySimplexProj_mem hN V₀
    | succ t _ =>
        rcases h : admmIterate f lam a β₁ β₂ init t with ⟨U_t, D_t, V_t, p_t, q_t, c_t⟩
        simp only [admmIterate_succ, h, admmStep_def]
        exact uUpdate_mem_fuzzySimplex hN f β₁ V_t p_t c_t
  have hmem : (admmRun f lam a β₁ β₂ ε maxIter V₀ p₀ q₀ c₀).1 ∈ fuzzySimplex N m n :=
    hseq (admmStopIter f lam a β₁ β₂ ε maxIter V₀ p₀ q₀ c₀)
  exact ⟨hmem, admmFrobNorm_pos_of_mem_fuzzySimplex hmem⟩

/-- Full output and stopping-criterion postcondition of `admmRun`: for `0 < N`, `admmRun` returns
`(U^T, c^T)` from iterate `T = admmStopIter ... ≤ maxIter`, where `U^T ∈ fuzzySimplex N m n` has
`0 < admmFrobNorm U^T`, and either `1 ≤ T` satisfies `admmRelDiff U^T U^{T-1} ≤ ε` at the first
converged step or `T = maxIter` with `ε < admmRelDiff U^t U^{t-1}` for all `1 ≤ t ≤ maxIter`. -/
theorem admmRun_stopping_spec (hN : 0 < N)
    (f : ImageSpace m n) (lam a β₁ β₂ ε : ℝ) (maxIter : ℕ)
    (V₀ p₀ : Fin N → ImageSpace m n) (q₀ : Fin N → GradSpace m n) (c₀ : Fin N → ℝ) :
    let init := (fuzzySimplexProj V₀, (0 : Fin N → GradSpace m n), V₀, p₀, q₀, c₀)
    let seq := admmIterate f lam a β₁ β₂ init
    let T := admmStopIter f lam a β₁ β₂ ε maxIter V₀ p₀ q₀ c₀
    admmRun f lam a β₁ β₂ ε maxIter V₀ p₀ q₀ c₀ = ((seq T).1, (seq T).2.2.2.2.2) ∧
      (seq T).1 ∈ fuzzySimplex N m n ∧
      0 < admmFrobNorm (seq T).1 ∧
      T ≤ maxIter ∧
      ((1 ≤ T ∧ admmRelDiff (seq T).1 (seq (T - 1)).1 ≤ ε ∧
          ∀ s ∈ Finset.Ico 1 T, ε < admmRelDiff (seq s).1 (seq (s - 1)).1) ∨
        (T = maxIter ∧ ∀ t ∈ Finset.Icc 1 maxIter, ε < admmRelDiff (seq t).1 (seq (t - 1)).1)) := by
  obtain ⟨hmem, hpos⟩ := admmRun_mem_fuzzySimplex hN f lam a β₁ β₂ ε maxIter V₀ p₀ q₀ c₀
  obtain ⟨hle, hdich⟩ := admmStopIter_spec f lam a β₁ β₂ ε maxIter V₀ p₀ q₀ c₀
  exact ⟨rfl, hmem, hpos, hle, hdich⟩

/-- Concrete non-degenerate `2 × 2`, `2`-phase witness verifying joint satisfiability of the
TTV segmentation model and ADMM iteration on a spatially non-constant image `f` (`f(0, ·) = 0`,
`f(1, ·) = 1` with distinct phase intensities `c₀ = (0, 1)`), producing a valid simplex partition
with strictly positive gradient norm and simultaneously optimal ADMM subproblem updates. -/
theorem exists_nontrivial_ttv_admm_step_witness :
    ∃ (f : ImageSpace 2 2) (lam a β₁ β₂ : ℝ)
      (init : (Fin 2 → ImageSpace 2 2) × (Fin 2 → GradSpace 2 2) ×
        (Fin 2 → ImageSpace 2 2) × (Fin 2 → ImageSpace 2 2) ×
        (Fin 2 → GradSpace 2 2) × (Fin 2 → ℝ)),
      0 < lam ∧ 0 < a ∧ 0 < β₁ ∧ 0 < β₂ ∧
      f (0, 0) ≠ f (1, 0) ∧
      let (U₁, D₁, V₁, p₁, q₁, c₁) := admmStep f lam a β₁ β₂ init
      U₁ ∈ fuzzySimplex 2 2 2 ∧
      0 < ttvGradNorm a (discreteGrad (U₁ 0)) ∧
      0 < admmFrobNorm U₁ ∧
      (∀ U', ttvAugLagrangian f lam a β₁ β₂ U₁ init.2.1 init.2.2.1 init.2.2.2.1
          init.2.2.2.2.1 init.2.2.2.2.2 ≤
        ttvAugLagrangian f lam a β₁ β₂ U' init.2.1 init.2.2.1 init.2.2.2.1
          init.2.2.2.2.1 init.2.2.2.2.2) ∧
      (∀ D', ttvAugLagrangian f lam a β₁ β₂ U₁ D₁ init.2.2.1 init.2.2.2.1
          init.2.2.2.2.1 init.2.2.2.2.2 ≤
        ttvAugLagrangian f lam a β₁ β₂ U₁ D' init.2.2.1 init.2.2.2.1
          init.2.2.2.2.1 init.2.2.2.2.2) ∧
      (∀ V', ttvAugLagrangian f lam a β₁ β₂ U₁ D₁ V₁ init.2.2.2.1 init.2.2.2.2.1 init.2.2.2.2.2 ≤
        ttvAugLagrangian f lam a β₁ β₂ U₁ D₁ V' init.2.2.2.1 init.2.2.2.2.1 init.2.2.2.2.2) ∧
      (∀ c', ttvAugLagrangian f lam a β₁ β₂ U₁ D₁ V₁ p₁ q₁ c₁ ≤
        ttvAugLagrangian f lam a β₁ β₂ U₁ D₁ V₁ p₁ q₁ c') := by
  let f : ImageSpace 2 2 := mkImage fun i _ ↦ if i.val = 0 then (0 : ℝ) else 1
  let V₀ : Fin 2 → ImageSpace 2 2 := fun _ ↦ mkImage fun _ _ ↦ (1 / 2 : ℝ)
  let D₀ : Fin 2 → GradSpace 2 2 := 0
  let p₀ : Fin 2 → ImageSpace 2 2 := 0
  let q₀ : Fin 2 → GradSpace 2 2 := 0
  let c₀ : Fin 2 → ℝ := fun k ↦ if k.val = 0 then 0 else 1
  let init := (V₀, D₀, V₀, p₀, q₀, c₀)
  refine ⟨f, 1, 1, 1, 1, init, zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one, ?_, ?_⟩
  · simp [f, mkImage_apply]
  · have hopt := admmIterate_subproblems_optimal (by decide : 0 < 2) f
      zero_lt_one zero_le_one zero_lt_one zero_lt_one init 0
    simp only [admmIterate_zero, admmIterate_succ] at hopt
    rcases hstep : admmStep f 1 1 1 1 init with ⟨U₁, D₁, V₁, p₁, q₁, c₁⟩
    rw [hstep] at hopt
    refine ⟨hopt.1, ?_, admmFrobNorm_pos_of_mem_fuzzySimplex hopt.1,
      hopt.2.1, hopt.2.2.1, hopt.2.2.2.1, hopt.2.2.2.2.2.2⟩
    have hU₁_eq : U₁ = uUpdate f 1 V₀ p₀ c₀ :=
      congrArg Prod.fst hstep.symm
    have htarget00 : WithLp.toLp 2 (fun k : Fin 2 ↦ uSubproblemTarget f 1 V₀ p₀ c₀ k (0, 0)) =
        WithLp.toLp 2 ![1 / 2, -1 / 2] := by
      ext k
      fin_cases k
      · simp only [uSubproblemTarget_apply, f, V₀, p₀, c₀, mkImage_apply, Fin.val_zero,
          Pi.zero_apply, PiLp.zero_apply]
        norm_num
      · simp only [uSubproblemTarget_apply, f, V₀, p₀, c₀, mkImage_apply, Fin.val_zero,
          Pi.zero_apply, PiLp.zero_apply]
        norm_num
    have htarget10 : WithLp.toLp 2 (fun k : Fin 2 ↦ uSubproblemTarget f 1 V₀ p₀ c₀ k (1, 0)) =
        WithLp.toLp 2 ![-1 / 2, 1 / 2] := by
      ext k
      fin_cases k
      · simp only [uSubproblemTarget_apply, f, V₀, p₀, c₀, mkImage_apply, Fin.val_one,
          Pi.zero_apply, PiLp.zero_apply]
        norm_num
      · simp only [uSubproblemTarget_apply, f, V₀, p₀, c₀, mkImage_apply, Fin.val_one,
          Pi.zero_apply, PiLp.zero_apply]
        norm_num
    have hproj00 : Optimization.projSimplex (WithLp.toLp 2 (![1 / 2, -1 / 2] : Fin 2 → ℝ)) =
        WithLp.toLp 2 ![1, 0] := by
      symm
      refine Optimization.eq_projSimplex_of_eq_max (lam := -1 / 2) ?_ ?_
      · intro i
        fin_cases i
        · change (1 : ℝ) = max 0 (1 / 2 - -1 / 2); norm_num
        · change (0 : ℝ) = max 0 (-1 / 2 - -1 / 2); norm_num
      · simp [Fin.sum_univ_two]
    have hproj10 : Optimization.projSimplex (WithLp.toLp 2 (![-1 / 2, 1 / 2] : Fin 2 → ℝ)) =
        WithLp.toLp 2 ![0, 1] := by
      symm
      refine Optimization.eq_projSimplex_of_eq_max (lam := -1 / 2) ?_ ?_
      · intro i
        fin_cases i
        · change (0 : ℝ) = max 0 (-1 / 2 - -1 / 2); norm_num
        · change (1 : ℝ) = max 0 (1 / 2 - -1 / 2); norm_num
      · simp [Fin.sum_univ_two]
    have hU00 : U₁ 0 (0, 0) = 1 := by
      rw [hU₁_eq, uUpdate_def, fuzzySimplexProj_apply, htarget00, hproj00]
      rfl
    have hU10 : U₁ 0 (1, 0) = 0 := by
      rw [hU₁_eq, uUpdate_def, fuzzySimplexProj_apply, htarget10, hproj10]
      rfl
    have hdiffX : diffX (U₁ 0) (0, 0) = -1 := by
      rw [diffX_apply]
      have h01 : (0 : Fin 2) + 1 = 1 := rfl
      rw [h01, hU10, hU00]
      norm_num
    rw [ttvGradNorm_def]
    have hfst_pos : 0 < tl1Norm 1 (fun ij : Fin 2 × Fin 2 ↦ (discreteGrad (U₁ 0)).fst ij) := by
      rw [tl1Norm_def]
      have hterm_pos : 0 < tl1Penalty 1 ((discreteGrad (U₁ 0)).fst (0, 0)) := by
        rw [discreteGrad_fst, hdiffX, (tl1Penalty_pos_iff zero_lt_one)]
        norm_num
      exact lt_of_lt_of_le hterm_pos
        (Finset.single_le_sum (fun _ _ ↦ tl1Penalty_nonneg zero_le_one)
          (Finset.mem_univ (0, 0)))
    exact add_pos_of_pos_of_nonneg hfst_pos (tl1Norm_nonneg zero_le_one)

end ADMMAlgorithm

end Papers.arxiv_2406_00571
