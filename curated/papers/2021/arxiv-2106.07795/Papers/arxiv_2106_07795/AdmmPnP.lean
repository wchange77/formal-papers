module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abinash Nayak, "Interpretation of
   Plug-and-Play (PnP) algorithms from a different angle", arXiv:2106.07795,
   https://arxiv.org/abs/2106.07795. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2106_07795.OperatorTikhonov

import TauCeti.Analysis.Convex.Strong

/-!
# ADMM-PnP Dynamics, Resolvent Bounds, and Large/Small-`ρ` Asymptotics

Formalizes Section 4.2 of Abinash Nayak,
*Interpretation of Plug-and-Play (PnP) algorithms from a different angle*
(`arXiv:2106.07795v1`, https://arxiv.org/abs/2106.07795, dedicated to the public domain under
CC0 1.0).

## Main declarations

* **Section 4.2 — Tikhonov resolvent equivalence and data-consistency proximal step**:
  `Papers.arxiv_2106_07795.tikhonovResolvent`,
  `Papers.arxiv_2106_07795.tikhonovResolvent_symm_selfAdjoint`,
  `Papers.arxiv_2106_07795.norm_tikhonovResolvent_symm_apply_le`,
  `Papers.arxiv_2106_07795.div_mul_norm_sq_le_inner_tikhonovResolvent_symm`,
  `Papers.arxiv_2106_07795.inner_tikhonovResolvent_symm_pos`,
  `Papers.arxiv_2106_07795.tikhonovMinimizer_eq_tikhonovResolvent_symm`,
  `Papers.arxiv_2106_07795.proximalOp_affineMisfit_eq_tikhonovMinimizer`.
* **Section 4.2 — ADMM-PnP dynamics, primal displacement, zero-init descent, and `ρ` selection**:
  `Papers.arxiv_2106_07795.admmPnpStep`,
  `Papers.arxiv_2106_07795.admmPnpStep_proximalOp_eq_admmVarStep`,
  `Papers.arxiv_2106_07795.admmPnpIter`, `Papers.arxiv_2106_07795.admmPnpX`,
  `Papers.arxiv_2106_07795.admmPnpZ`, `Papers.arxiv_2106_07795.admmPnpU`,
  `Papers.arxiv_2106_07795.scaledDenoiser`,
  `Papers.arxiv_2106_07795.admmPnpX_succ_succ_sub_eq`,
  `Papers.arxiv_2106_07795.isDescentDir_admmPnpX_succ_sub_iff`,
  `Papers.arxiv_2106_07795.admmPnpX_one_zero_init`,
  `Papers.arxiv_2106_07795.inner_admmPnpX_one_zero_init`,
  `Papers.arxiv_2106_07795.isDescentDir_admmPnp_zero_init`,
  `Papers.arxiv_2106_07795.admmPnpX_one_zero_init_mem_structuredFamilyI5`,
  `Papers.arxiv_2106_07795.admmFirstStep`,
  `Papers.arxiv_2106_07795.antitoneOn_norm_admmFirstStep_sq`,
  `Papers.arxiv_2106_07795.monotoneOn_lsDiscrepancy_admmFirstStep`,
  `Papers.arxiv_2106_07795.continuousOn_admmFirstStep`,
  `Papers.arxiv_2106_07795.tendsto_lsDiscrepancy_admmFirstStep_zero`,
  `Papers.arxiv_2106_07795.tendsto_lsDiscrepancy_admmFirstStep_atTop`,
  `Papers.arxiv_2106_07795.exists_rho_lsDiscrepancy_admmFirstStep_mem_Icc`,
  `Papers.arxiv_2106_07795.tendsto_rho_zero_of_lsDiscrepancy_admmFirstStep_le`.
* **Sections 4.2.1 & 4.2.2 — Constrained Ivanov equivalence and large/small-`ρ` asymptotics**:
  `Papers.arxiv_2106_07795.norm_tikhonovMinimizer_sub_sq_le_div`,
  `Papers.arxiv_2106_07795.norm_tikhonovMinimizer_sub_le_div_rho`,
  `Papers.arxiv_2106_07795.isMinOn_lsDiscrepancy_ball_tikhonovMinimizer`,
  `Papers.arxiv_2106_07795.lsDiscrepancy_tikhonovMinimizer_lt_of_mem_ball_of_ne`,
  `Papers.arxiv_2106_07795.tendsto_tikhonovMinimizer_atTop`,
  `Papers.arxiv_2106_07795.norm_tikhonovMinimizer_sub_lsMinimizer_le`,
  `Papers.arxiv_2106_07795.tendsto_tikhonovMinimizer_lsMinimizer_zero`.

## Source correspondence

* Section 4.2, Eqs. (4.10)–(4.19) (lines 531–591).

## Formalization Notes

First-step strict descent (`Papers.arxiv_2106_07795.isDescentDir_admmPnp_zero_init`,
`Papers.arxiv_2106_07795.admmPnpX_one_zero_init_mem_structuredFamilyI5`) and the necessity of
`ρ(δ) → 0` (`Papers.arxiv_2106_07795.tendsto_rho_zero_of_lsDiscrepancy_admmFirstStep_le`)
explicitly assume the implicit non-degeneracy condition `A.adjoint b_δ ≠ 0` (respectively
`A.adjoint b ≠ 0` in the limit), corresponding to lines 556–558 of `main.tex`.
-/

public section

namespace Papers.arxiv_2106_07795

open Filter Set Topology
open scoped InnerProductSpace NNReal Gradient

/-! ### 1. Tikhonov Resolvent Equivalence and Data-Consistency Proximal Bridge -/

section TikhonovResolventPreHilbert

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

/-- The continuous linear equivalence `A^* A + ρ • I : H₁ ≃L[ℝ] H₁` (`0 < ρ`) obtained via
Lax–Milgram from the `ρ`-coercive bilinear form `A.tikhonovBilin ρ`. -/
@[nolint defsWithUnderscore]
noncomputable def tikhonovResolvent (A : H₁ →L[ℝ] H₂) {ρ : ℝ} (hρ : 0 < ρ) : H₁ ≃L[ℝ] H₁ :=
  (A.isCoercive_tikhonovBilin hρ).continuousLinearEquivOfBilin

theorem tikhonovResolvent_def (A : H₁ →L[ℝ] H₂) {ρ : ℝ} (hρ : 0 < ρ) :
    tikhonovResolvent A hρ = (A.isCoercive_tikhonovBilin hρ).continuousLinearEquivOfBilin := by
  rfl

/-- Variational equation satisfied by `(tikhonovResolvent A hρ).symm y`:
`A.tikhonovBilin ρ ((tikhonovResolvent A hρ).symm y) v = ⟪y, v⟫_ℝ` for every `v : H₁`. -/
theorem tikhonovBilin_tikhonovResolvent_symm (A : H₁ →L[ℝ] H₂) {ρ : ℝ} (hρ : 0 < ρ) (y v : H₁) :
    A.tikhonovBilin ρ ((tikhonovResolvent A hρ).symm y) v = ⟪y, v⟫_ℝ := by
  rw [tikhonovResolvent_def,
    ← (A.isCoercive_tikhonovBilin hρ).continuousLinearEquivOfBilin_apply,
    ContinuousLinearEquiv.apply_symm_apply]

/-- Self-adjointness of the inverse Tikhonov resolvent `(A^* A + ρ I)⁻¹`:
`⟪(tikhonovResolvent A hρ).symm u, v⟫_ℝ = ⟪u, (tikhonovResolvent A hρ).symm v⟫_ℝ`. -/
theorem tikhonovResolvent_symm_selfAdjoint (A : H₁ →L[ℝ] H₂) {ρ : ℝ} (hρ : 0 < ρ) (u v : H₁) :
    ⟪(tikhonovResolvent A hρ).symm u, v⟫_ℝ = ⟪u, (tikhonovResolvent A hρ).symm v⟫_ℝ := by
  have hx := tikhonovBilin_tikhonovResolvent_symm A hρ u ((tikhonovResolvent A hρ).symm v)
  have hy := tikhonovBilin_tikhonovResolvent_symm A hρ v ((tikhonovResolvent A hρ).symm u)
  rw [A.tikhonovBilin_symm] at hx
  rw [real_inner_comm v ((tikhonovResolvent A hρ).symm u), ← hy, hx]

/-- Operator-norm bound `‖(A^* A + ρ I)⁻¹ y‖ ≤ ρ⁻¹ * ‖y‖` for `0 < ρ`. -/
theorem norm_tikhonovResolvent_symm_apply_le (A : H₁ →L[ℝ] H₂) {ρ : ℝ} (hρ : 0 < ρ) (y : H₁) :
    ‖(tikhonovResolvent A hρ).symm y‖ ≤ ρ⁻¹ * ‖y‖ := by
  set x := (tikhonovResolvent A hρ).symm y
  by_cases hx0 : x = 0
  · rw [hx0, norm_zero]; positivity
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hbilin := tikhonovBilin_tikhonovResolvent_symm A hρ y x
    rw [A.tikhonovBilin_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hbilin
    have hle : ρ * ‖x‖ ^ 2 ≤ ‖y‖ * ‖x‖ := by
      have hcs : ⟪y, x⟫_ℝ ≤ ‖y‖ * ‖x‖ := real_inner_le_norm y x
      nlinarith [sq_nonneg ‖A x‖]
    have hmul : ρ * ‖x‖ ≤ ‖y‖ :=
      le_of_mul_le_mul_right (by simpa only [mul_assoc, sq] using hle) hx_pos
    exact (le_inv_mul_iff₀ hρ).mpr hmul

/-- Coercive quadratic lower bound
`ρ / (‖A‖ ^ 2 + ρ) ^ 2 * ‖w‖ ^ 2 ≤ ⟪(tikhonovResolvent A hρ).symm w, w⟫_ℝ` (`0 < ρ`). -/
theorem div_mul_norm_sq_le_inner_tikhonovResolvent_symm (A : H₁ →L[ℝ] H₂) {ρ : ℝ} (hρ : 0 < ρ)
    (w : H₁) :
    ρ / (‖A‖ ^ 2 + ρ) ^ 2 * ‖w‖ ^ 2 ≤ ⟪(tikhonovResolvent A hρ).symm w, w⟫_ℝ := by
  set x := (tikhonovResolvent A hρ).symm w
  have hden_pos : 0 < (‖A‖ ^ 2 + ρ) ^ 2 := by positivity
  have hbilin_x := tikhonovBilin_tikhonovResolvent_symm A hρ w x
  rw [A.tikhonovBilin_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hbilin_x
  have hbilin_w := tikhonovBilin_tikhonovResolvent_symm A hρ w w
  rw [A.tikhonovBilin_apply, real_inner_self_eq_norm_sq] at hbilin_w
  have hw_le : ‖w‖ ^ 2 ≤ (‖A‖ ^ 2 + ρ) * ‖x‖ * ‖w‖ := by
    have h1 : ⟪A x, A w⟫_ℝ ≤ ‖A‖ ^ 2 * ‖x‖ * ‖w‖ := by
      calc ⟪A x, A w⟫_ℝ ≤ ‖A x‖ * ‖A w‖ := real_inner_le_norm _ _
        _ ≤ (‖A‖ * ‖x‖) * (‖A‖ * ‖w‖) :=
            mul_le_mul (A.le_opNorm x) (A.le_opNorm w) (norm_nonneg _) (by positivity)
        _ = ‖A‖ ^ 2 * ‖x‖ * ‖w‖ := by ring
    have h2 : ρ * ⟪x, w⟫_ℝ ≤ ρ * (‖x‖ * ‖w‖) :=
      mul_le_mul_of_nonneg_left (real_inner_le_norm x w) hρ.le
    nlinarith
  have hw_sq : ‖w‖ ^ 2 ≤ (‖A‖ ^ 2 + ρ) ^ 2 * ‖x‖ ^ 2 := by
    by_cases hw0 : w = 0
    · rw [hw0, norm_zero, zero_pow two_ne_zero]; positivity
    · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      have hw_norm : ‖w‖ ≤ (‖A‖ ^ 2 + ρ) * ‖x‖ :=
        le_of_mul_le_mul_right (by simpa only [sq] using hw_le) hw_pos
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg w) hw_norm 2
  rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos, real_inner_comm w x, ← hbilin_x]
  have hmul := mul_le_mul_of_nonneg_left hw_sq hρ.le
  nlinarith [sq_nonneg ‖A ((tikhonovResolvent A hρ).symm w)‖]

/-- Strict positive-definiteness of `(tikhonovResolvent A hρ).symm`: for every `w ≠ 0`,
`0 < ⟪(tikhonovResolvent A hρ).symm w, w⟫_ℝ`. -/
theorem inner_tikhonovResolvent_symm_pos (A : H₁ →L[ℝ] H₂) {ρ : ℝ} (hρ : 0 < ρ) {w : H₁}
    (hw : w ≠ 0) : 0 < ⟪(tikhonovResolvent A hρ).symm w, w⟫_ℝ := by
  have hw_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw)
  have hc_pos : 0 < ρ / (‖A‖ ^ 2 + ρ) ^ 2 := by positivity
  exact (mul_pos hc_pos hw_pos).trans_le
    (div_mul_norm_sq_le_inner_tikhonovResolvent_symm A hρ w)

end TikhonovResolventPreHilbert

section TikhonovResolvent

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

private lemma isProperPotential_coe {E : Type*} [Zero E] (f : E → ℝ) :
    VariationalAnalysis.IsProperPotential (fun w ↦ (f w : EReal)) :=
  ⟨fun w ↦ EReal.coe_ne_bot (f w), 0, EReal.coe_ne_top (f 0)⟩

private lemma convex_epigraph_coe {E : Type*} [AddCommMonoid E] [Module ℝ E] {f : E → ℝ}
    (hf : ConvexOn ℝ Set.univ f) : Convex ℝ {q : E × ℝ | (f q.1 : EReal) ≤ q.2} := by
  convert hf.convex_epigraph using 1; ext ⟨w, r⟩; simp [EReal.coe_le_coe_iff]

private lemma lowerSemicontinuous_coe {E : Type*} [TopologicalSpace E] {f : E → ℝ}
    (hf : Continuous f) : LowerSemicontinuous (fun w ↦ (f w : EReal)) :=
  (continuous_coe_real_ereal.comp hf).lowerSemicontinuous

private lemma hasFDerivAt_innerSL_of_hasGradientAt {f : H₁ → ℝ} {g x : H₁}
    (hf : HasGradientAt f g x) : HasFDerivAt f (innerSL ℝ g) x :=
  (hasGradientAt_iff_hasFDerivAt.mp hf).congr_fderiv
    (by ext v; simp [InnerProductSpace.toDual_apply_apply])

@[simp, grind =] theorem tikhonovResolvent_apply (A : H₁ →L[ℝ] H₂) {ρ : ℝ} (hρ : 0 < ρ) (x : H₁) :
    tikhonovResolvent A hρ x = A.adjoint (A x) + ρ • x := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [tikhonovResolvent_def, IsCoercive.continuousLinearEquivOfBilin_apply, A.tikhonovBilin_apply,
    inner_add_left, A.adjoint_inner_left, real_inner_smul_left]

/-- Forward continuous linear map representation `A.gramOp + ρ • ContinuousLinearMap.id ℝ H₁` of
`tikhonovResolvent A hρ`. -/
theorem toContinuousLinearMap_tikhonovResolvent (A : H₁ →L[ℝ] H₂) {ρ : ℝ} (hρ : 0 < ρ) :
    (tikhonovResolvent A hρ : H₁ →L[ℝ] H₁) = A.gramOp + ρ • ContinuousLinearMap.id ℝ H₁ := by
  ext x; simp [A.gramOp_apply]

/-- Normal-equation identity `A^* (A ((A^* A + ρ I)⁻¹ y)) + ρ • (A^* A + ρ I)⁻¹ y = y`. -/
theorem adjoint_apply_tikhonovResolvent_symm_add_smul (A : H₁ →L[ℝ] H₂) {ρ : ℝ} (hρ : 0 < ρ)
    (y : H₁) :
    A.adjoint (A ((tikhonovResolvent A hρ).symm y)) + ρ • (tikhonovResolvent A hρ).symm y = y := by
  simpa only [tikhonovResolvent_apply] using (tikhonovResolvent A hρ).apply_symm_apply y

/-- **Closed-form Tikhonov resolvent identity:**
`A.tikhonovMinimizer hρ b_δ v = (tikhonovResolvent A hρ).symm (A.adjoint b_δ + ρ • v)`. -/
theorem tikhonovMinimizer_eq_tikhonovResolvent_symm (A : H₁ →L[ℝ] H₂) {ρ : ℝ} (hρ : 0 < ρ)
    (b_δ : H₂) (v : H₁) :
    A.tikhonovMinimizer hρ b_δ v = (tikhonovResolvent A hρ).symm (A.adjoint b_δ + ρ • v) := by
  symm
  exact A.eq_tikhonovMinimizer_of_normal_eq hρ
    (adjoint_apply_tikhonovResolvent_symm_add_smul A hρ (A.adjoint b_δ + ρ • v))

/-- **Proximal-operator bridge for the ADMM data-consistency step:**
for `0 < ρ_nn`, `prox_{ρ_nn⁻¹ (A.affineMisfit 0 b_δ)} v = A.tikhonovMinimizer hρ b_δ v`. -/
theorem proximalOp_affineMisfit_eq_tikhonovMinimizer (A : H₁ →L[ℝ] H₂) (b_δ : H₂) {ρ_nn : ℝ≥0}
    (hρ_nn : 0 < ρ_nn) (v : H₁) :
    VariationalAnalysis.proximalOp (fun w ↦ ((A.affineMisfit 0 b_δ w : ℝ) : EReal)) ρ_nn⁻¹ v =
      A.tikhonovMinimizer (NNReal.coe_pos.mpr hρ_nn) b_δ v := by
  set ρ : ℝ := (ρ_nn : ℝ)
  have hρ : 0 < ρ := NNReal.coe_pos.mpr hρ_nn
  set x_ρ := A.tikhonovMinimizer hρ b_δ v
  have hD_conv : ConvexOn ℝ Set.univ (A.affineMisfit 0 b_δ) := by
    have hfun : A.affineMisfit 0 b_δ = fun w ↦ (1 / 2 : ℝ) * lsDiscrepancy A b_δ w := by
      ext w; rw [lsDiscrepancy_eq_two_mul_affineMisfit]; ring
    rw [hfun]
    exact (convexOn_lsDiscrepancy A b_δ).smul (by norm_num)
  have hD_fderiv : ∀ w, HasFDerivAt (A.affineMisfit 0 b_δ) (innerSL ℝ (lsGrad A b_δ w)) w := by
    intro w
    have hgrad : -(A.adjoint (b_δ - (0 + A w))) = lsGrad A b_δ w := by
      rw [lsGrad_apply, zero_add, ← map_neg, neg_sub]
    exact hasFDerivAt_innerSL_of_hasGradientAt (hgrad ▸ A.hasGradientAt_affineMisfit 0 b_δ w)
  have hD_cont : Continuous (A.affineMisfit 0 b_δ) :=
    continuous_iff_continuousAt.mpr fun w ↦ (hD_fderiv w).continuousAt
  symm
  refine (VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential
    (isProperPotential_coe (A.affineMisfit 0 b_δ)) (convex_epigraph_coe hD_conv)
    (lowerSemicontinuous_coe hD_cont) (inv_pos.mpr hρ_nn)).mpr ?_
  rw [TauCeti.mem_subdifferential_coe_iff]
  intro w
  have hnorm : A.adjoint (A x_ρ) + ρ • x_ρ = A.adjoint b_δ + ρ • v :=
    A.tikhonovMinimizer_normal_eq hρ b_δ v
  have hvec : ((ρ_nn⁻¹ : ℝ≥0) : ℝ)⁻¹ • (v - x_ρ) = lsGrad A b_δ x_ρ := by
    rw [NNReal.coe_inv, inv_inv, lsGrad_apply, map_sub]
    change ρ • (v - x_ρ) = A.adjoint (A x_ρ) - A.adjoint b_δ
    have h1 : A.adjoint (A x_ρ) - A.adjoint b_δ = ρ • (v - x_ρ) := by
      rw [smul_sub, sub_eq_sub_iff_add_eq_add]
      calc A.adjoint (A x_ρ) + ρ • x_ρ = A.adjoint b_δ + ρ • v := hnorm
        _ = ρ • v + A.adjoint b_δ := add_comm _ _
    exact h1.symm
  rw [hvec, innerₗ_apply_apply, real_inner_comm]
  simpa only [innerSL_apply_apply, zero_div, zero_mul, add_zero] using
    (strongConvexOn_zero.2 hD_conv).add_add_le_of_hasFDerivWithinAt
      (mem_univ x_ρ) (mem_univ w) (hD_fderiv x_ρ).hasFDerivWithinAt

end TikhonovResolvent

/-! ### 2. ADMM-PnP Dynamics, Primal Displacement, Zero-Init Descent, and `ρ` Selection -/

section AdmmPnpDefs

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

/-- One step of the ADMM-PnP algorithm mapping state `(x, z, u)` to `(x', z', u + x' - z')`, where
`x' = A.tikhonovMinimizer hρ b_δ (z - u)` and `z' = H (x' + u)`. -/
@[nolint defsWithUnderscore]
noncomputable def admmPnpStep (A : H₁ →L[ℝ] H₂) (b_δ : H₂) {ρ : ℝ} (hρ : 0 < ρ) (H : H₁ → H₁)
    (s : H₁ × H₁ × H₁) : H₁ × H₁ × H₁ :=
  let x' := A.tikhonovMinimizer hρ b_δ (s.2.1 - s.2.2)
  let z' := H (x' + s.2.2)
  (x', z', s.2.2 + x' - z')

theorem admmPnpStep_def (A : H₁ →L[ℝ] H₂) (b_δ : H₂) {ρ : ℝ} (hρ : 0 < ρ) (H : H₁ → H₁)
    (s : H₁ × H₁ × H₁) :
    admmPnpStep A b_δ hρ H s =
      (let x' := A.tikhonovMinimizer hρ b_δ (s.2.1 - s.2.2)
       let z' := H (x' + s.2.2)
       (x', z', s.2.2 + x' - z')) := by rfl

@[simp, grind =] theorem admmPnpStep_apply (A : H₁ →L[ℝ] H₂) (b_δ : H₂) {ρ : ℝ} (hρ : 0 < ρ)
    (H : H₁ → H₁) (x z u : H₁) :
    admmPnpStep A b_δ hρ H (x, z, u) =
      (let x' := A.tikhonovMinimizer hρ b_δ (z - u)
       let z' := H (x' + u)
       (x', z', u + x' - z')) := by rfl

/-- Step-indexed ADMM-PnP iteration starting from `s₀ = (x₀, z₀, u₀)` with denoiser schedule
`H : ℕ → H₁ → H₁`. -/
@[nolint defsWithUnderscore]
noncomputable def admmPnpIter (A : H₁ →L[ℝ] H₂) (b_δ : H₂) {ρ : ℝ} (hρ : 0 < ρ)
    (H : ℕ → H₁ → H₁) (s₀ : H₁ × H₁ × H₁) : ℕ → H₁ × H₁ × H₁
  | 0 => s₀
  | k + 1 => admmPnpStep A b_δ hρ (H k) (admmPnpIter A b_δ hρ H s₀ k)

theorem admmPnpIter_def (A : H₁ →L[ℝ] H₂) (b_δ : H₂) {ρ : ℝ} (hρ : 0 < ρ)
    (H : ℕ → H₁ → H₁) (s₀ : H₁ × H₁ × H₁) (k : ℕ) :
    admmPnpIter A b_δ hρ H s₀ k =
      Nat.casesOn k s₀ (fun m ↦ admmPnpStep A b_δ hρ (H m) (admmPnpIter A b_δ hρ H s₀ m)) := by
  cases k <;> rfl

@[simp, grind =] theorem admmPnpIter_zero (A : H₁ →L[ℝ] H₂) (b_δ : H₂) {ρ : ℝ} (hρ : 0 < ρ)
    (H : ℕ → H₁ → H₁) (s₀ : H₁ × H₁ × H₁) :
    admmPnpIter A b_δ hρ H s₀ 0 = s₀ := by rfl

@[simp, grind =] theorem admmPnpIter_succ (A : H₁ →L[ℝ] H₂) (b_δ : H₂) {ρ : ℝ} (hρ : 0 < ρ)
    (H : ℕ → H₁ → H₁) (s₀ : H₁ × H₁ × H₁) (k : ℕ) :
    admmPnpIter A b_δ hρ H s₀ (k + 1) =
      admmPnpStep A b_δ hρ (H k) (admmPnpIter A b_δ hρ H s₀ k) := by rfl

/-- Primal data-consistency sequence `x_k^δ` extracted from `admmPnpIter`. -/
@[nolint defsWithUnderscore]
noncomputable def admmPnpX (A : H₁ →L[ℝ] H₂) (b_δ : H₂) {ρ : ℝ} (hρ : 0 < ρ)
    (H : ℕ → H₁ → H₁) (s₀ : H₁ × H₁ × H₁) (k : ℕ) : H₁ :=
  (admmPnpIter A b_δ hρ H s₀ k).1

theorem admmPnpX_def (A : H₁ →L[ℝ] H₂) (b_δ : H₂) {ρ : ℝ} (hρ : 0 < ρ)
    (H : ℕ → H₁ → H₁) (s₀ : H₁ × H₁ × H₁) (k : ℕ) :
    admmPnpX A b_δ hρ H s₀ k = (admmPnpIter A b_δ hρ H s₀ k).1 := by rfl

/-- Denoised auxiliary sequence `z_k^δ` extracted from `admmPnpIter`. -/
@[nolint defsWithUnderscore]
noncomputable def admmPnpZ (A : H₁ →L[ℝ] H₂) (b_δ : H₂) {ρ : ℝ} (hρ : 0 < ρ)
    (H : ℕ → H₁ → H₁) (s₀ : H₁ × H₁ × H₁) (k : ℕ) : H₁ :=
  (admmPnpIter A b_δ hρ H s₀ k).2.1

theorem admmPnpZ_def (A : H₁ →L[ℝ] H₂) (b_δ : H₂) {ρ : ℝ} (hρ : 0 < ρ)
    (H : ℕ → H₁ → H₁) (s₀ : H₁ × H₁ × H₁) (k : ℕ) :
    admmPnpZ A b_δ hρ H s₀ k = (admmPnpIter A b_δ hρ H s₀ k).2.1 := by rfl

/-- Scaled dual / noise-update sequence `u_k^δ` extracted from `admmPnpIter`. -/
@[nolint defsWithUnderscore]
noncomputable def admmPnpU (A : H₁ →L[ℝ] H₂) (b_δ : H₂) {ρ : ℝ} (hρ : 0 < ρ)
    (H : ℕ → H₁ → H₁) (s₀ : H₁ × H₁ × H₁) (k : ℕ) : H₁ :=
  (admmPnpIter A b_δ hρ H s₀ k).2.2

theorem admmPnpU_def (A : H₁ →L[ℝ] H₂) (b_δ : H₂) {ρ : ℝ} (hρ : 0 < ρ)
    (H : ℕ → H₁ → H₁) (s₀ : H₁ × H₁ × H₁) (k : ℕ) :
    admmPnpU A b_δ hρ H s₀ k = (admmPnpIter A b_δ hρ H s₀ k).2.2 := by rfl

@[simp, grind =] theorem admmPnpX_zero (A : H₁ →L[ℝ] H₂) (b_δ : H₂) {ρ : ℝ} (hρ : 0 < ρ)
    (H : ℕ → H₁ → H₁) (s₀ : H₁ × H₁ × H₁) :
    admmPnpX A b_δ hρ H s₀ 0 = s₀.1 := by rfl

@[simp, grind =] theorem admmPnpZ_zero (A : H₁ →L[ℝ] H₂) (b_δ : H₂) {ρ : ℝ} (hρ : 0 < ρ)
    (H : ℕ → H₁ → H₁) (s₀ : H₁ × H₁ × H₁) :
    admmPnpZ A b_δ hρ H s₀ 0 = s₀.2.1 := by rfl

@[simp, grind =] theorem admmPnpU_zero (A : H₁ →L[ℝ] H₂) (b_δ : H₂) {ρ : ℝ} (hρ : 0 < ρ)
    (H : ℕ → H₁ → H₁) (s₀ : H₁ × H₁ × H₁) :
    admmPnpU A b_δ hρ H s₀ 0 = s₀.2.2 := by rfl

@[simp, grind =] theorem admmPnpX_succ (A : H₁ →L[ℝ] H₂) (b_δ : H₂) {ρ : ℝ} (hρ : 0 < ρ)
    (H : ℕ → H₁ → H₁) (s₀ : H₁ × H₁ × H₁) (k : ℕ) :
    admmPnpX A b_δ hρ H s₀ (k + 1) =
      A.tikhonovMinimizer hρ b_δ (admmPnpZ A b_δ hρ H s₀ k - admmPnpU A b_δ hρ H s₀ k) := by rfl

@[simp, grind =] theorem admmPnpZ_succ (A : H₁ →L[ℝ] H₂) (b_δ : H₂) {ρ : ℝ} (hρ : 0 < ρ)
    (H : ℕ → H₁ → H₁) (s₀ : H₁ × H₁ × H₁) (k : ℕ) :
    admmPnpZ A b_δ hρ H s₀ (k + 1) =
      H k (admmPnpX A b_δ hρ H s₀ (k + 1) + admmPnpU A b_δ hρ H s₀ k) := by rfl

@[simp, grind =] theorem admmPnpU_succ (A : H₁ →L[ℝ] H₂) (b_δ : H₂) {ρ : ℝ} (hρ : 0 < ρ)
    (H : ℕ → H₁ → H₁) (s₀ : H₁ × H₁ × H₁) (k : ℕ) :
    admmPnpU A b_δ hρ H s₀ (k + 1) =
      admmPnpU A b_δ hρ H s₀ k + admmPnpX A b_δ hρ H s₀ (k + 1) -
        admmPnpZ A b_δ hρ H s₀ (k + 1) := by rfl

/-- The zero-initialized first ADMM-PnP primal iterate `x_1^δ(ρ) = (A^* A + ρ I)⁻¹ (A^* b_δ)` as a
total function of `ρ : ℝ` (returning `0` when `ρ ≤ 0`). -/
@[nolint defsWithUnderscore]
noncomputable def admmFirstStep (A : H₁ →L[ℝ] H₂) (b_δ : H₂) (ρ : ℝ) : H₁ :=
  if hρ : 0 < ρ then A.tikhonovMinimizer hρ b_δ 0 else 0

theorem admmFirstStep_def (A : H₁ →L[ℝ] H₂) (b_δ : H₂) (ρ : ℝ) :
    admmFirstStep A b_δ ρ = if hρ : 0 < ρ then A.tikhonovMinimizer hρ b_δ 0 else 0 := by rfl

@[simp, grind =] theorem admmFirstStep_of_pos (A : H₁ →L[ℝ] H₂) (b_δ : H₂) {ρ : ℝ} (hρ : 0 < ρ) :
    admmFirstStep A b_δ ρ = A.tikhonovMinimizer hρ b_δ 0 := by
  exact dite_eq_left hρ

@[simp, grind =] theorem admmFirstStep_of_nonpos (A : H₁ →L[ℝ] H₂) (b_δ : H₂) {ρ : ℝ}
    (hρ : ρ ≤ 0) : admmFirstStep A b_δ ρ = 0 := by
  exact dite_eq_right (not_lt_of_ge hρ)

/-- Agreement of `admmFirstStep A b_δ ρ` (`0 < ρ`) with `admmPnpX A b_δ hρ H (0, 0, 0) 1`. -/
theorem admmFirstStep_eq_admmPnpX_one (A : H₁ →L[ℝ] H₂) (b_δ : H₂) {ρ : ℝ} (hρ : 0 < ρ)
    (H : ℕ → H₁ → H₁) :
    admmFirstStep A b_δ ρ = admmPnpX A b_δ hρ H (0, 0, 0) 1 := by
  rw [admmFirstStep_of_pos A b_δ hρ, admmPnpX_succ, admmPnpZ_zero, admmPnpU_zero, sub_self]

/-- Antitonicity of `ρ ↦ ‖admmFirstStep A b_δ ρ‖ ^ 2` on `(0, ∞)`. -/
theorem antitoneOn_norm_admmFirstStep_sq (A : H₁ →L[ℝ] H₂) (b_δ : H₂) :
    AntitoneOn (fun ρ ↦ ‖admmFirstStep A b_δ ρ‖ ^ 2) (Set.Ioi 0) := by
  intro ρ₁ hρ₁ ρ₂ hρ₂ hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · rw [mem_Ioi] at hρ₁ hρ₂
    dsimp only
    rw [admmFirstStep_of_pos A b_δ hρ₁, admmFirstStep_of_pos A b_δ hρ₂]
    set x₁ := A.tikhonovMinimizer hρ₁ b_δ 0
    set x₂ := A.tikhonovMinimizer hρ₂ b_δ 0
    have hmin₁ := A.tikhonovFunctional_tikhonovMinimizer_le hρ₁ b_δ 0 x₂
    have hmin₂ := A.tikhonovFunctional_tikhonovMinimizer_le hρ₂ b_δ 0 x₁
    rw [A.tikhonovFunctional_def, A.tikhonovFunctional_def, sub_zero, sub_zero] at hmin₁ hmin₂
    have hcomb : (ρ₂ - ρ₁) * (‖x₂‖ ^ 2 - ‖x₁‖ ^ 2) ≤ 0 := by linarith
    have hsub_pos : 0 < ρ₂ - ρ₁ := sub_pos.mpr hlt
    have hneg : ‖x₂‖ ^ 2 - ‖x₁‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hcomb hsub_pos
    linarith

/-- **Monotonicity of the first-iterate discrepancy**
`ρ ↦ lsDiscrepancy A b_δ (admmFirstStep A b_δ ρ)` on `(0, ∞)`. -/
theorem monotoneOn_lsDiscrepancy_admmFirstStep (A : H₁ →L[ℝ] H₂) (b_δ : H₂) :
    MonotoneOn (fun ρ ↦ lsDiscrepancy A b_δ (admmFirstStep A b_δ ρ)) (Set.Ioi 0) := by
  intro ρ₁ hρ₁ ρ₂ hρ₂ hle
  have hnorm_anti := antitoneOn_norm_admmFirstStep_sq A b_δ hρ₁ hρ₂ hle
  rw [mem_Ioi] at hρ₁ hρ₂
  dsimp only at hnorm_anti ⊢
  rw [admmFirstStep_of_pos A b_δ hρ₁, admmFirstStep_of_pos A b_δ hρ₂] at hnorm_anti ⊢
  set x₁ := A.tikhonovMinimizer hρ₁ b_δ 0
  set x₂ := A.tikhonovMinimizer hρ₂ b_δ 0
  have hmin₁ := A.tikhonovFunctional_tikhonovMinimizer_le hρ₁ b_δ 0 x₂
  rw [A.tikhonovFunctional_def, A.tikhonovFunctional_def, sub_zero, sub_zero,
    ← lsDiscrepancy_apply, ← lsDiscrepancy_apply] at hmin₁
  have hmul := mul_le_mul_of_nonneg_left hnorm_anti hρ₁.le
  linarith

end AdmmPnpDefs

/-- Scaled denoiser `H_{σ / ρ}` obtained from a noise-level-indexed denoiser family `H_fam`. -/
@[nolint defsWithUnderscore]
noncomputable def scaledDenoiser {X : Type*} (H_fam : ℝ → X → X) (σ ρ : ℝ) : X → X := H_fam (σ / ρ)

theorem scaledDenoiser_def {X : Type*} (H_fam : ℝ → X → X) (σ ρ : ℝ) :
    scaledDenoiser H_fam σ ρ = H_fam (σ / ρ) := by rfl

@[simp, grind =] theorem scaledDenoiser_apply {X : Type*} (H_fam : ℝ → X → X) (σ ρ : ℝ) (x : X) :
    scaledDenoiser H_fam σ ρ x = H_fam (σ / ρ) x := by rfl

/-- At `ρ = 1`, the scaled denoiser `scaledDenoiser H_fam σ 1` coincides with the un-updated
denoiser `H_fam σ`. -/
@[simp, grind =] theorem scaledDenoiser_one {X : Type*} (H_fam : ℝ → X → X) (σ : ℝ) :
    scaledDenoiser H_fam σ 1 = H_fam σ := by
  rw [scaledDenoiser_def, div_one]

section LsDiscrepancyRange

variable {H₁ H₂ : Type*} [SeminormedAddCommGroup H₁] [NormedSpace ℝ H₁]
  [SeminormedAddCommGroup H₂] [NormedSpace ℝ H₂]

/-- Nonemptiness of `Set.range (lsDiscrepancy A b_δ)`. -/
theorem range_lsDiscrepancy_nonempty (A : H₁ →L[ℝ] H₂) (b_δ : H₂) :
    (Set.range (lsDiscrepancy A b_δ)).Nonempty := ⟨lsDiscrepancy A b_δ 0, 0, rfl⟩

/-- Lower boundedness of `Set.range (lsDiscrepancy A b_δ)` by `0`. -/
theorem bddBelow_range_lsDiscrepancy (A : H₁ →L[ℝ] H₂) (b_δ : H₂) :
    BddBelow (Set.range (lsDiscrepancy A b_δ)) := by
  refine ⟨0, ?_⟩; rintro _ ⟨x, rfl⟩; exact lsDiscrepancy_nonneg A b_δ x

/-- Characterization of `sInf (Set.range (lsDiscrepancy A b_δ)) = 0` via `closure (Set.range A)`. -/
theorem sInf_range_lsDiscrepancy_eq_zero_iff (A : H₁ →L[ℝ] H₂) (b_δ : H₂) :
    sInf (Set.range (lsDiscrepancy A b_δ)) = 0 ↔ b_δ ∈ closure (Set.range A) := by
  rw [Metric.mem_closure_iff]
  refine ⟨fun h0 ε hε ↦ ?_, fun hcl ↦ le_antisymm ?_ ?_⟩
  · have hlt : sInf (Set.range (lsDiscrepancy A b_δ)) < ε ^ 2 := by rw [h0]; positivity
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := (csInf_lt_iff (bddBelow_range_lsDiscrepancy A b_δ)
      (range_lsDiscrepancy_nonempty A b_δ)).mp hlt
    refine ⟨A x, ⟨x, rfl⟩, ?_⟩
    rw [dist_eq_norm, norm_sub_rev]
    rw [lsDiscrepancy_apply] at hx
    exact lt_of_pow_lt_pow_left₀ 2 hε.le hx
  · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    rw [zero_add]
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := hcl (Real.sqrt ε) (Real.sqrt_pos.mpr hε)
    rw [dist_eq_norm, norm_sub_rev] at hx
    have hsq : lsDiscrepancy A b_δ x < ε := by
      rw [lsDiscrepancy_apply]
      exact (pow_lt_pow_left₀ hx (norm_nonneg _) two_ne_zero).trans_eq (Real.sq_sqrt hε.le)
    exact (csInf_le (bddBelow_range_lsDiscrepancy A b_δ) ⟨x, rfl⟩).trans_lt hsq
  · exact le_csInf (range_lsDiscrepancy_nonempty A b_δ)
      (by rintro _ ⟨x, rfl⟩; exact lsDiscrepancy_nonneg A b_δ x)

end LsDiscrepancyRange

section AdmmPnpDynamics

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- **Variational specialization of `admmPnpStep`:** when the denoiser is the proximal map
`prox_{(lam / ρ_nn) R}`, `admmPnpStep` coincides with `admmVarStep (A.affineMisfit 0 b_δ) R`. -/
theorem admmPnpStep_proximalOp_eq_admmVarStep (A : H₁ →L[ℝ] H₂) (b_δ : H₂) (R : H₁ → ℝ)
    (lam : ℝ≥0) {ρ_nn : ℝ≥0} (hρ_nn : 0 < ρ_nn) (s : H₁ × H₁ × H₁) :
    admmPnpStep A b_δ (NNReal.coe_pos.mpr hρ_nn)
        (VariationalAnalysis.proximalOp (fun w ↦ (R w : EReal)) (lam / ρ_nn)) s =
      admmVarStep (A.affineMisfit 0 b_δ) R lam ρ_nn s := by
  rcases s with ⟨x, z, u⟩
  rw [admmPnpStep_apply, admmVarStep_apply,
    proximalOp_affineMisfit_eq_tikhonovMinimizer A b_δ hρ_nn]

/-- Closed-form resolvent expression for `admmPnpX` at step `k + 1`:
`x_{k+1}^δ = (A^* A + ρ I)⁻¹ (A^* b_δ + ρ • (z_k^δ - u_k^δ))`. -/
theorem admmPnpX_succ_eq_tikhonovResolvent_symm (A : H₁ →L[ℝ] H₂) (b_δ : H₂) {ρ : ℝ} (hρ : 0 < ρ)
    (H : ℕ → H₁ → H₁) (s₀ : H₁ × H₁ × H₁) (k : ℕ) :
    admmPnpX A b_δ hρ H s₀ (k + 1) =
      (tikhonovResolvent A hρ).symm
        (A.adjoint b_δ + ρ • (admmPnpZ A b_δ hρ H s₀ k - admmPnpU A b_δ hρ H s₀ k)) := by
  rw [admmPnpX_succ, tikhonovMinimizer_eq_tikhonovResolvent_symm]

/-- **ADMM-PnP primal displacement formula** (`x_{k+2}^δ - x_{k+1}^δ`):
`d_{k+1}^δ = (A^* A + ρ I)⁻¹ (ρ • ((z_{k+1}^δ - z_k^δ) - (u_{k+1}^δ - u_k^δ)))`. -/
theorem admmPnpX_succ_succ_sub_eq (A : H₁ →L[ℝ] H₂) (b_δ : H₂) {ρ : ℝ} (hρ : 0 < ρ)
    (H : ℕ → H₁ → H₁) (s₀ : H₁ × H₁ × H₁) (k : ℕ) :
    admmPnpX A b_δ hρ H s₀ (k + 2) - admmPnpX A b_δ hρ H s₀ (k + 1) =
      (tikhonovResolvent A hρ).symm
        (ρ • ((admmPnpZ A b_δ hρ H s₀ (k + 1) - admmPnpZ A b_δ hρ H s₀ k) -
          (admmPnpU A b_δ hρ H s₀ (k + 1) - admmPnpU A b_δ hρ H s₀ k))) := by
  rw [admmPnpX_succ_eq_tikhonovResolvent_symm, admmPnpX_succ_eq_tikhonovResolvent_symm,
    ← map_sub]
  congr 1
  module

/-- **Descent-direction criterion for ADMM-PnP primal steps** (`k ≥ 1`): `x_{k+2}^δ - x_{k+1}^δ` is
a strict descent direction for `lsDiscrepancy A b_δ` at `x_{k+1}^δ` applying `(A^* A + ρ I)⁻¹` to
`ρ • ((z_{k+1}^δ - z_k^δ) - (u_{k+1}^δ - u_k^δ))`. -/
theorem isDescentDir_admmPnpX_succ_sub_iff (A : H₁ →L[ℝ] H₂) (b_δ : H₂) {ρ : ℝ} (hρ : 0 < ρ)
    (H : ℕ → H₁ → H₁) (s₀ : H₁ × H₁ × H₁) (k : ℕ) :
    IsDescentDir (lsGrad A b_δ) (admmPnpX A b_δ hρ H s₀ (k + 1))
        (admmPnpX A b_δ hρ H s₀ (k + 2) - admmPnpX A b_δ hρ H s₀ (k + 1)) ↔
      0 < ⟪(tikhonovResolvent A hρ).symm
        (ρ • ((admmPnpZ A b_δ hρ H s₀ (k + 1) - admmPnpZ A b_δ hρ H s₀ k) -
          (admmPnpU A b_δ hρ H s₀ (k + 1) - admmPnpU A b_δ hρ H s₀ k))),
        -A.adjoint (A (admmPnpX A b_δ hρ H s₀ (k + 1)) - b_δ)⟫_ℝ := by
  rw [isDescentDir_iff, admmPnpX_succ_succ_sub_eq, lsGrad_apply]

/-- Zero-initialized first primal iterate of ADMM-PnP:
`admmPnpX A b_δ hρ H (0, 0, 0) 1 = (tikhonovResolvent A hρ).symm (A.adjoint b_δ)` (independent of
the denoiser schedule `H`). -/
theorem admmPnpX_one_zero_init (A : H₁ →L[ℝ] H₂) (b_δ : H₂) {ρ : ℝ} (hρ : 0 < ρ)
    (H : ℕ → H₁ → H₁) :
    admmPnpX A b_δ hρ H (0, 0, 0) 1 = (tikhonovResolvent A hρ).symm (A.adjoint b_δ) := by
  rw [admmPnpX_succ_eq_tikhonovResolvent_symm, admmPnpZ_zero, admmPnpU_zero, sub_self, smul_zero,
    add_zero]

/-- Exact directional inner product at `k = 0` under zero initialization `(0, 0, 0)`:
`⟪x_1^δ - 0, -lsGrad A b_δ 0⟫_ℝ = ⟪(A^* A + ρ I)⁻¹ (A^* b_δ), A^* b_δ⟫_ℝ`. -/
theorem inner_admmPnpX_one_zero_init (A : H₁ →L[ℝ] H₂) (b_δ : H₂) {ρ : ℝ} (hρ : 0 < ρ)
    (H : ℕ → H₁ → H₁) :
    ⟪admmPnpX A b_δ hρ H (0, 0, 0) 1 - 0, -lsGrad A b_δ 0⟫_ℝ =
      ⟪(tikhonovResolvent A hρ).symm (A.adjoint b_δ), A.adjoint b_δ⟫_ℝ := by
  rw [sub_zero, admmPnpX_one_zero_init, lsGrad_apply, map_zero, zero_sub, map_neg, neg_neg]

/-- **Unconditional first-step descent and `ℐ₃` membership under zero initialization:** whenever
`A.adjoint b_δ ≠ 0`, `admmPnpX A b_δ hρ H (0, 0, 0) 1 - 0` is a strict descent direction at `0`
and `admmPnpX A b_δ hρ H (0, 0, 0) 1 ∈ structuredFamilyI3 (lsGrad A b_δ) 0 kMax` (`1 ≤ kMax`). -/
theorem isDescentDir_admmPnp_zero_init (A : H₁ →L[ℝ] H₂) {b_δ : H₂} {ρ : ℝ} (hρ : 0 < ρ)
    (H : ℕ → H₁ → H₁) (hb : A.adjoint b_δ ≠ 0) {kMax : ℕ∞} (hkMax : 1 ≤ kMax) :
    IsDescentDir (lsGrad A b_δ) 0 (admmPnpX A b_δ hρ H (0, 0, 0) 1 - 0) ∧
      admmPnpX A b_δ hρ H (0, 0, 0) 1 ∈ structuredFamilyI3 (lsGrad A b_δ) 0 kMax := by
  have hdesc : IsDescentDir (lsGrad A b_δ) 0 (admmPnpX A b_δ hρ H (0, 0, 0) 1 - 0) := by
    rw [isDescentDir_iff, inner_admmPnpX_one_zero_init]
    exact inner_tikhonovResolvent_symm_pos A hρ hb
  refine ⟨hdesc, mem_structuredFamilyI3_iff.mpr
    ⟨fun _ ↦ admmPnpX A b_δ hρ H (0, 0, 0) 1 - 0, 1, le_rfl, hkMax, fun i hi ↦ ?_, by simp⟩⟩
  interval_cases i
  rwa [iterFromSteps_zero]

/-- **First-step `ℐ₅` membership under zero initialization:** whenever `A.adjoint b_δ ≠ 0`,
`0 ∈ X₀`, and `ε₁ ≤ lsDiscrepancy A b_δ (admmPnpX A b_δ hρ H (0, 0, 0) 1)`, the first primal
iterate belongs to `structuredFamilyI5 (lsDiscrepancy A b_δ) (lsGrad A b_δ) ε₁ ε₂ k_δ X₀`. -/
theorem admmPnpX_one_zero_init_mem_structuredFamilyI5 (A : H₁ →L[ℝ] H₂) {b_δ : H₂} {ρ : ℝ}
    (hρ : 0 < ρ) (H : ℕ → H₁ → H₁) (hb : A.adjoint b_δ ≠ 0) {ε₁ ε₂ : ℝ} {k_δ : ℕ} {X₀ : Set H₁}
    (h0 : (0 : H₁) ∈ X₀) (hε₁ : ε₁ ≤ lsDiscrepancy A b_δ (admmPnpX A b_δ hρ H (0, 0, 0) 1)) :
    admmPnpX A b_δ hρ H (0, 0, 0) 1 ∈
      structuredFamilyI5 (lsDiscrepancy A b_δ) (lsGrad A b_δ) ε₁ ε₂ k_δ X₀ := by
  have hdesc := (isDescentDir_admmPnp_zero_init A hρ H hb (kMax := 1) le_rfl).1
  refine mem_structuredFamilyI5_iff.mpr ⟨0, h0, mem_structuredFamilyI4_iff.mpr
    ⟨fun _ ↦ admmPnpX A b_δ hρ H (0, 0, 0) 1 - 0, 1, le_rfl, fun i hi ↦ ?_, by simp⟩⟩
  interval_cases i
  rw [isGenDescentStep_iff, iterFromSteps_zero, zero_add, sub_zero]
  exact ⟨fun _ ↦ by simpa only [sub_zero] using hdesc, fun _ ↦ hε₁⟩

/-- Resolvent-type perturbation bound for `tikhonovMinimizer` in the regularization weight `ρ`:
`‖x_{ρ₁} - x_{ρ₂}‖ ≤ (|ρ₁ - ρ₂| / ρ₁) * ‖x_{ρ₂} - v‖` (`0 < ρ₁`, `0 < ρ₂`). -/
theorem norm_tikhonovMinimizer_sub_of_rho (A : H₁ →L[ℝ] H₂) (b_δ : H₂) (v : H₁)
    {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) :
    ‖A.tikhonovMinimizer hρ₁ b_δ v - A.tikhonovMinimizer hρ₂ b_δ v‖ ≤
      (|ρ₁ - ρ₂| / ρ₁) * ‖A.tikhonovMinimizer hρ₂ b_δ v - v‖ := by
  set x₁ := A.tikhonovMinimizer hρ₁ b_δ v
  set x₂ := A.tikhonovMinimizer hρ₂ b_δ v
  have hn₁ := A.tikhonovMinimizer_normal_eq hρ₁ b_δ v
  have hn₂ := A.tikhonovMinimizer_normal_eq hρ₂ b_δ v
  have hres : tikhonovResolvent A hρ₁ (x₁ - x₂) = (ρ₂ - ρ₁) • (x₂ - v) := by
    rw [tikhonovResolvent_apply, map_sub, map_sub]
    have hdiff : (A.adjoint (A x₁) + ρ₁ • x₁) - (A.adjoint (A x₂) + ρ₂ • x₂) =
        (A.adjoint b_δ + ρ₁ • v) - (A.adjoint b_δ + ρ₂ • v) := congrArg₂ (· - ·) hn₁ hn₂
    calc A.adjoint (A x₁) - A.adjoint (A x₂) + ρ₁ • (x₁ - x₂)
        = ((A.adjoint (A x₁) + ρ₁ • x₁) - (A.adjoint (A x₂) + ρ₂ • x₂)) +
            (ρ₂ • x₂ - ρ₁ • x₂) := by module
      _ = ((A.adjoint b_δ + ρ₁ • v) - (A.adjoint b_δ + ρ₂ • v)) + (ρ₂ • x₂ - ρ₁ • x₂) := by
          rw [hdiff]
      _ = (ρ₂ - ρ₁) • (x₂ - v) := by module
  have hsymm : x₁ - x₂ = (tikhonovResolvent A hρ₁).symm ((ρ₂ - ρ₁) • (x₂ - v)) :=
    (ContinuousLinearEquiv.eq_symm_apply _).mpr hres
  rw [hsymm]
  calc ‖(tikhonovResolvent A hρ₁).symm ((ρ₂ - ρ₁) • (x₂ - v))‖
      ≤ ρ₁⁻¹ * ‖(ρ₂ - ρ₁) • (x₂ - v)‖ := norm_tikhonovResolvent_symm_apply_le A hρ₁ _
    _ = ρ₁⁻¹ * (|ρ₁ - ρ₂| * ‖x₂ - v‖) := by
        rw [norm_smul, Real.norm_eq_abs, abs_sub_comm]
    _ = (|ρ₁ - ρ₂| / ρ₁) * ‖x₂ - v‖ := by ring

/-- Continuity of `ρ ↦ admmFirstStep A b_δ ρ` on `(0, ∞)`. -/
theorem continuousOn_admmFirstStep (A : H₁ →L[ℝ] H₂) (b_δ : H₂) :
    ContinuousOn (admmFirstStep A b_δ) (Set.Ioi 0) := by
  intro ρ₀ hρ₀
  rw [mem_Ioi] at hρ₀
  refine ContinuousAt.continuousWithinAt ?_
  rw [Metric.continuousAt_iff]
  intro ε hε
  set M := ‖A.tikhonovMinimizer hρ₀ b_δ 0‖ + 1
  have hM_pos : 0 < M := by positivity
  refine ⟨min (ρ₀ / 2) ((ρ₀ / 2) * ε / M),
    lt_min (half_pos hρ₀) (div_pos (mul_pos (half_pos hρ₀) hε) hM_pos), fun ρ hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist
  have hρ_gt : ρ₀ / 2 < ρ := by linarith [abs_lt.mp (lt_of_lt_of_le hdist (min_le_left _ _))]
  have hρ_pos : 0 < ρ := (half_pos hρ₀).trans hρ_gt
  rw [dist_eq_norm, admmFirstStep_of_pos A b_δ hρ_pos, admmFirstStep_of_pos A b_δ hρ₀]
  have hbound := norm_tikhonovMinimizer_sub_of_rho A b_δ 0 hρ_pos hρ₀
  rw [sub_zero] at hbound
  have hdiv : |ρ - ρ₀| / ρ < ε / M := by
    have h1 : |ρ - ρ₀| < (ρ₀ / 2) * ε / M := lt_of_lt_of_le hdist (min_le_right _ _)
    rw [div_lt_iff₀ hρ_pos]
    have h2 : (ρ₀ / 2) * (ε / M) < ρ * (ε / M) :=
      mul_lt_mul_of_pos_right hρ_gt (div_pos hε hM_pos)
    linarith [show (ρ₀ / 2) * ε / M = (ρ₀ / 2) * (ε / M) by ring]
  have hnorm_lt : ‖A.tikhonovMinimizer hρ₀ b_δ 0‖ < M := by dsimp only [M]; linarith
  have hle : ‖A.tikhonovMinimizer hρ_pos b_δ 0 - A.tikhonovMinimizer hρ₀ b_δ 0‖ ≤
      (|ρ - ρ₀| / ρ) * ‖A.tikhonovMinimizer hρ₀ b_δ 0‖ := hbound
  have hlt : (|ρ - ρ₀| / ρ) * ‖A.tikhonovMinimizer hρ₀ b_δ 0‖ < ε := by
    calc (|ρ - ρ₀| / ρ) * ‖A.tikhonovMinimizer hρ₀ b_δ 0‖
        ≤ (ε / M) * ‖A.tikhonovMinimizer hρ₀ b_δ 0‖ :=
          mul_le_mul_of_nonneg_right hdiv.le (norm_nonneg _)
      _ < (ε / M) * M := mul_lt_mul_of_pos_left hnorm_lt (div_pos hε hM_pos)
      _ = ε := div_mul_cancel₀ ε hM_pos.ne'
  exact hle.trans_lt hlt

/-- Continuity of `ρ ↦ lsDiscrepancy A b_δ (admmFirstStep A b_δ ρ)` on `(0, ∞)`. -/
theorem continuousOn_lsDiscrepancy_admmFirstStep (A : H₁ →L[ℝ] H₂) (b_δ : H₂) :
    ContinuousOn (fun ρ ↦ lsDiscrepancy A b_δ (admmFirstStep A b_δ ρ)) (Set.Ioi 0) := by
  have hcont_D : Continuous (lsDiscrepancy A b_δ) := by
    rw [lsDiscrepancy_def]
    exact ((A.continuous.sub continuous_const).norm).pow 2
  exact hcont_D.comp_continuousOn (continuousOn_admmFirstStep A b_δ)

end AdmmPnpDynamics

section AdmmFirstStepLimitsPreHilbert

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

/-- **Small-`ρ` discrepancy limit:** as `ρ → 0⁺`, `lsDiscrepancy A b_δ (admmFirstStep A b_δ ρ)`
converges to `sInf (Set.range (lsDiscrepancy A b_δ))`. -/
theorem tendsto_lsDiscrepancy_admmFirstStep_zero (A : H₁ →L[ℝ] H₂) (b_δ : H₂) :
    Tendsto (fun ρ ↦ lsDiscrepancy A b_δ (admmFirstStep A b_δ ρ))
      (𝓝[>] (0 : ℝ)) (nhds (sInf (Set.range (lsDiscrepancy A b_δ)))) := by
  set m := sInf (Set.range (lsDiscrepancy A b_δ))
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hlt : m < m + ε / 2 := by linarith
  obtain ⟨y, ⟨z, rfl⟩, hz_lt⟩ := (csInf_lt_iff (bddBelow_range_lsDiscrepancy A b_δ)
    (range_lsDiscrepancy_nonempty A b_δ)).mp hlt
  set δ_ρ := (ε / 2) / (‖z‖ ^ 2 + 1)
  have hδ_pos : 0 < δ_ρ := div_pos (half_pos hε) (by positivity)
  filter_upwards [Ioo_mem_nhdsGT hδ_pos] with ρ ⟨hρ_pos, hρ_lt⟩
  rw [Real.dist_eq, admmFirstStep_of_pos A b_δ hρ_pos]
  have hge : m ≤ lsDiscrepancy A b_δ (A.tikhonovMinimizer hρ_pos b_δ 0) :=
    csInf_le (bddBelow_range_lsDiscrepancy A b_δ) ⟨_, rfl⟩
  have hmin := A.tikhonovFunctional_tikhonovMinimizer_le hρ_pos b_δ 0 z
  rw [A.tikhonovFunctional_def, A.tikhonovFunctional_def, sub_zero, sub_zero,
    ← lsDiscrepancy_apply, ← lsDiscrepancy_apply] at hmin
  have hρz : ρ * ‖z‖ ^ 2 < ε / 2 := by
    have h1 : ρ * (‖z‖ ^ 2 + 1) < ε / 2 := (lt_div_iff₀ (by positivity)).mp hρ_lt
    nlinarith [sq_nonneg ‖z‖]
  have hle : lsDiscrepancy A b_δ (A.tikhonovMinimizer hρ_pos b_δ 0) < m + ε := by
    nlinarith [sq_nonneg ‖A.tikhonovMinimizer hρ_pos b_δ 0‖]
  rw [abs_of_nonneg (sub_nonneg.mpr hge)]
  linarith

/-- When `b_δ ∈ closure (Set.range A)`, `lsDiscrepancy A b_δ (admmFirstStep A b_δ ρ) → 0` as
`ρ → 0⁺`. -/
theorem tendsto_lsDiscrepancy_admmFirstStep_zero_of_mem_closure_range (A : H₁ →L[ℝ] H₂)
    {b_δ : H₂} (hb : b_δ ∈ closure (Set.range A)) :
    Tendsto (fun ρ ↦ lsDiscrepancy A b_δ (admmFirstStep A b_δ ρ)) (𝓝[>] (0 : ℝ)) (nhds 0) := by
  simpa only [(sInf_range_lsDiscrepancy_eq_zero_iff A b_δ).mpr hb] using
    tendsto_lsDiscrepancy_admmFirstStep_zero A b_δ

end AdmmFirstStepLimitsPreHilbert

section AdmmFirstStepHilbert

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- **Large-`ρ` discrepancy limit:** as `ρ → ∞`, `lsDiscrepancy A b_δ (admmFirstStep A b_δ ρ)`
converges to `‖b_δ‖ ^ 2` (`= lsDiscrepancy A b_δ 0`). -/
theorem tendsto_lsDiscrepancy_admmFirstStep_atTop (A : H₁ →L[ℝ] H₂) (b_δ : H₂) :
    Tendsto (fun ρ ↦ lsDiscrepancy A b_δ (admmFirstStep A b_δ ρ)) atTop (nhds (‖b_δ‖ ^ 2)) := by
  have hx0 : Tendsto (admmFirstStep A b_δ) atTop (nhds 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      ((eventually_gt_atTop (0 : ℝ)).mono fun ρ hρ ↦ ?_)
      (by simpa only [zero_mul] using tendsto_inv_atTop_zero.mul_const ‖A.adjoint b_δ‖)
    rw [sub_zero, admmFirstStep_of_pos A b_δ hρ, tikhonovMinimizer_eq_tikhonovResolvent_symm,
      smul_zero, add_zero]
    exact norm_tikhonovResolvent_symm_apply_le A hρ (A.adjoint b_δ)
  have hcont_D : Continuous (lsDiscrepancy A b_δ) := by
    rw [lsDiscrepancy_def]
    exact ((A.continuous.sub continuous_const).norm).pow 2
  have hD0 : lsDiscrepancy A b_δ 0 = ‖b_δ‖ ^ 2 := by
    rw [lsDiscrepancy_apply, map_zero, zero_sub, norm_neg]
  simpa only [Function.comp_def, hD0] using (hcont_D.tendsto 0).comp hx0

/-- **Intermediate-value attainment for `admmFirstStep`:** whenever
`sInf (Set.range (lsDiscrepancy A b_δ)) < ε₂`, `ε₁ < ‖b_δ‖ ^ 2`, and `ε₁ ≤ ε₂`, there exists
`ρ > 0` such that `ε₁ ≤ lsDiscrepancy A b_δ (admmFirstStep A b_δ ρ) ≤ ε₂`. -/
theorem exists_rho_lsDiscrepancy_admmFirstStep_mem_Icc (A : H₁ →L[ℝ] H₂) (b_δ : H₂)
    {ε₁ ε₂ : ℝ} (hε₂ : sInf (Set.range (lsDiscrepancy A b_δ)) < ε₂)
    (hε₁ : ε₁ < ‖b_δ‖ ^ 2) (hε : ε₁ ≤ ε₂) :
    ∃ ρ > 0, IsDiscrepancyBand (lsDiscrepancy A b_δ) ε₁ ε₂ (admmFirstStep A b_δ ρ) := by
  set φ : ℝ → ℝ := fun ρ ↦ lsDiscrepancy A b_δ (admmFirstStep A b_δ ρ)
  have h0 := (tendsto_order.mp (tendsto_lsDiscrepancy_admmFirstStep_zero A b_δ)).2 ε₂ hε₂
  obtain ⟨ρ₁, hρ₁_lt, hρ₁_pos⟩ := (h0.and self_mem_nhdsWithin).exists
  have htop := (tendsto_order.mp (tendsto_lsDiscrepancy_admmFirstStep_atTop A b_δ)).1 ε₁ hε₁
  obtain ⟨ρ₂, hρ₂_gt, hρ₂_ge⟩ := (htop.and (eventually_ge_atTop (ρ₁ + 1))).exists
  have hρ₁_gt0 : 0 < ρ₁ := hρ₁_pos
  by_cases hφ₁_ge : ε₁ ≤ φ ρ₁
  · exact ⟨ρ₁, hρ₁_gt0, isDiscrepancyBand_iff.mpr ⟨hφ₁_ge, hρ₁_lt.le⟩⟩
  · push Not at hφ₁_ge
    have hcont : ContinuousOn φ (Set.Icc ρ₁ ρ₂) :=
      (continuousOn_lsDiscrepancy_admmFirstStep A b_δ).mono
        (fun r hr ↦ mem_Ioi.mpr (hρ₁_gt0.trans_le hr.1))
    have hmem : ε₁ ∈ Set.Icc (φ ρ₁) (φ ρ₂) := ⟨hφ₁_ge.le, hρ₂_gt.le⟩
    obtain ⟨ρ, hρ_Icc, hφρ⟩ := intermediate_value_Icc (by linarith : ρ₁ ≤ ρ₂) hcont hmem
    exact ⟨ρ, hρ₁_gt0.trans_le hρ_Icc.1, isDiscrepancyBand_iff.mpr ⟨hφρ.ge, hφρ.le.trans hε⟩⟩

/-- Specialization of `exists_rho_lsDiscrepancy_admmFirstStep_mem_Icc` when `b_δ ∈ Set.range A`,
`0 < ε₂`, `ε₁ < ‖b_δ‖ ^ 2`, and `ε₁ ≤ ε₂`. -/
theorem exists_rho_lsDiscrepancy_admmFirstStep_mem_Icc_of_mem_range (A : H₁ →L[ℝ] H₂) {b_δ : H₂}
    (hb : b_δ ∈ Set.range A) {ε₁ ε₂ : ℝ} (hε₂ : 0 < ε₂) (hε₁ : ε₁ < ‖b_δ‖ ^ 2) (hε : ε₁ ≤ ε₂) :
    ∃ ρ > 0, IsDiscrepancyBand (lsDiscrepancy A b_δ) ε₁ ε₂ (admmFirstStep A b_δ ρ) := by
  have hsInf : sInf (Set.range (lsDiscrepancy A b_δ)) = 0 :=
    (sInf_range_lsDiscrepancy_eq_zero_iff A b_δ).mpr (subset_closure hb)
  exact exists_rho_lsDiscrepancy_admmFirstStep_mem_Icc A b_δ (hsInf.symm ▸ hε₂) hε₁ hε

/-- **Necessity of `ρ(δ) → 0` as `δ → 0`:** if `b_δ δ → b` with `A.adjoint b ≠ 0`, `0 < ρ δ`
eventually, `lsDiscrepancy A (b_δ δ) (admmFirstStep A (b_δ δ) (ρ δ)) ≤ ε₂ δ` eventually, and
`ε₂ δ → 0`, then `ρ δ → 0`. -/
theorem tendsto_rho_zero_of_lsDiscrepancy_admmFirstStep_le {α : Type*} {l : Filter α}
    (A : H₁ →L[ℝ] H₂) {b : H₂} {b_δ : α → H₂} {ρ ε₂ : α → ℝ}
    (hb_tend : Tendsto b_δ l (nhds b)) (hadj : A.adjoint b ≠ 0)
    (hρ_pos : ∀ᶠ δ in l, 0 < ρ δ)
    (hle : ∀ᶠ δ in l, lsDiscrepancy A (b_δ δ) (admmFirstStep A (b_δ δ) (ρ δ)) ≤ ε₂ δ)
    (hε₂ : Tendsto ε₂ l (nhds 0)) :
    Tendsto ρ l (nhds 0) := by
  have hres0 : Tendsto (fun δ ↦ ‖A (admmFirstStep A (b_δ δ) (ρ δ)) - b_δ δ‖) l (nhds 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa only [Real.sqrt_zero] using hε₂.sqrt)
    filter_upwards [hle] with δ hδ
    rw [← Real.sqrt_sq (norm_nonneg _), ← lsDiscrepancy_apply]
    exact Real.sqrt_le_sqrt hδ
  have hAx_tend : Tendsto (fun δ ↦ A (admmFirstStep A (b_δ δ) (ρ δ))) l (nhds b) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hb0 := tendsto_iff_norm_sub_tendsto_zero.mp hb_tend
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall fun δ ↦ ?_) (by simpa only [add_zero] using hres0.add hb0)
    simpa only [sub_add_sub_cancel] using
      norm_add_le (A (admmFirstStep A (b_δ δ) (ρ δ)) - b_δ δ) (b_δ δ - b)
  have hgrad0 : Tendsto (fun δ ↦ A.adjoint (b_δ δ - A (admmFirstStep A (b_δ δ) (ρ δ)))) l
      (nhds 0) := by
    simpa only [Function.comp_def, sub_self, map_zero] using
      (A.adjoint.continuous.tendsto (b - b)).comp (hb_tend.sub hAx_tend)
  have hb_ne : b ≠ 0 := fun hb0 ↦ hadj (by simp [hb0])
  have hA_pos : 0 < ‖A‖ := by
    by_contra! hle0
    have hA0 : A = 0 := norm_le_zero_iff.mp hle0
    exact hadj (by simp [hA0])
  have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb_ne
  have hAx_gt : ∀ᶠ δ in l, ‖b‖ / 2 ≤ ‖A (admmFirstStep A (b_δ δ) (ρ δ))‖ := by
    have hnorm_tend : Tendsto (fun δ ↦ ‖A (admmFirstStep A (b_δ δ) (ρ δ))‖) l (nhds ‖b‖) :=
      hAx_tend.norm
    exact ((tendsto_order.mp hnorm_tend).1 (‖b‖ / 2) (half_lt_self hb_pos)).mono fun _ h ↦ h.le
  have hx_gt : ∀ᶠ δ in l, ‖b‖ / (2 * ‖A‖) ≤ ‖admmFirstStep A (b_δ δ) (ρ δ)‖ := by
    filter_upwards [hAx_gt] with δ hδ
    rw [div_le_iff₀ (by positivity)]
    calc ‖b‖ ≤ 2 * ‖A (admmFirstStep A (b_δ δ) (ρ δ))‖ := by linarith
      _ ≤ 2 * (‖A‖ * ‖admmFirstStep A (b_δ δ) (ρ δ)‖) :=
          mul_le_mul_of_nonneg_left (A.le_opNorm _) zero_le_two
      _ = ‖admmFirstStep A (b_δ δ) (ρ δ)‖ * (2 * ‖A‖) := by ring
  set c := ‖b‖ / (2 * ‖A‖)
  have hc_pos : 0 < c := div_pos hb_pos (by positivity)
  have hdiv0 : Tendsto
      (fun δ ↦ ‖A.adjoint (b_δ δ - A (admmFirstStep A (b_δ δ) (ρ δ)))‖ / c) l (nhds 0) := by
    simpa only [norm_zero, zero_div] using hgrad0.norm.div_const c
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hdiv0
  filter_upwards [hρ_pos, hx_gt] with δ hρδ hxδ
  rw [sub_zero, Real.norm_of_nonneg hρδ.le, le_div_iff₀ hc_pos]
  have hnorm_eq : ρ δ • admmFirstStep A (b_δ δ) (ρ δ) =
      A.adjoint (b_δ δ - A (admmFirstStep A (b_δ δ) (ρ δ))) := by
    rw [admmFirstStep_of_pos A (b_δ δ) hρδ, map_sub]
    have hn := A.tikhonovMinimizer_normal_eq hρδ (b_δ δ) 0
    rw [smul_zero, add_zero] at hn
    exact eq_sub_of_add_eq' hn
  calc ρ δ * c ≤ ρ δ * ‖admmFirstStep A (b_δ δ) (ρ δ)‖ :=
        mul_le_mul_of_nonneg_left hxδ hρδ.le
    _ = ‖ρ δ • admmFirstStep A (b_δ δ) (ρ δ)‖ := by
        rw [norm_smul, Real.norm_of_nonneg hρδ.le]
    _ = ‖A.adjoint (b_δ δ - A (admmFirstStep A (b_δ δ) (ρ δ)))‖ := by rw [hnorm_eq]

end AdmmFirstStepHilbert

/-! ### 3. Constrained Ivanov Equivalence and Large/Small-`ρ` Asymptotics -/

section ConstrainedEquivalencePreHilbert

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

/-- **Energy `O(1 / ρ)` trust-region radius bound:**
`‖A.tikhonovMinimizer hρ b_δ v - v‖ ^ 2 ≤ lsDiscrepancy A b_δ v / ρ`. -/
theorem norm_tikhonovMinimizer_sub_sq_le_div (A : H₁ →L[ℝ] H₂) {ρ : ℝ} (hρ : 0 < ρ)
    (b_δ : H₂) (v : H₁) :
    ‖A.tikhonovMinimizer hρ b_δ v - v‖ ^ 2 ≤ lsDiscrepancy A b_δ v / ρ := by
  have hmin := A.tikhonovFunctional_tikhonovMinimizer_le hρ b_δ v v
  rw [A.tikhonovFunctional_def, A.tikhonovFunctional_self, ← lsDiscrepancy_apply,
    ← lsDiscrepancy_apply] at hmin
  rw [le_div_iff₀ hρ]
  linarith [lsDiscrepancy_nonneg A b_δ (A.tikhonovMinimizer hρ b_δ v)]

/-- **Constrained Ivanov / trust-region optimality:**
`x_ρ := A.tikhonovMinimizer hρ b_δ v` globally minimizes `lsDiscrepancy A b_δ` over the closed ball
`{x : H₁ | ‖x - v‖ ^ 2 ≤ ‖x_ρ - v‖ ^ 2}`. -/
theorem isMinOn_lsDiscrepancy_ball_tikhonovMinimizer (A : H₁ →L[ℝ] H₂) {ρ : ℝ} (hρ : 0 < ρ)
    (b_δ : H₂) (v : H₁) :
    IsMinOn (lsDiscrepancy A b_δ)
      {x : H₁ | ‖x - v‖ ^ 2 ≤ ‖A.tikhonovMinimizer hρ b_δ v - v‖ ^ 2}
      (A.tikhonovMinimizer hρ b_δ v) := by
  intro x hx
  rw [Set.mem_ofPred_eq] at hx
  change lsDiscrepancy A b_δ (A.tikhonovMinimizer hρ b_δ v) ≤ lsDiscrepancy A b_δ x
  have hmin := A.tikhonovFunctional_tikhonovMinimizer_le hρ b_δ v x
  rw [A.tikhonovFunctional_def, A.tikhonovFunctional_def, ← lsDiscrepancy_apply,
    ← lsDiscrepancy_apply] at hmin
  have hmul := mul_le_mul_of_nonneg_left hx hρ.le
  linarith

/-- **Strict constrained uniqueness:** for every `x ≠ x_ρ` in the trust-region ball
`{x : H₁ | ‖x - v‖ ^ 2 ≤ ‖x_ρ - v‖ ^ 2}`, `lsDiscrepancy A b_δ x_ρ < lsDiscrepancy A b_δ x`. -/
theorem lsDiscrepancy_tikhonovMinimizer_lt_of_mem_ball_of_ne (A : H₁ →L[ℝ] H₂) {ρ : ℝ}
    (hρ : 0 < ρ) (b_δ : H₂) (v : H₁) {x : H₁}
    (hx : ‖x - v‖ ^ 2 ≤ ‖A.tikhonovMinimizer hρ b_δ v - v‖ ^ 2)
    (hne : x ≠ A.tikhonovMinimizer hρ b_δ v) :
    lsDiscrepancy A b_δ (A.tikhonovMinimizer hρ b_δ v) < lsDiscrepancy A b_δ x := by
  have hlt := A.tikhonovFunctional_lt_of_ne_tikhonovMinimizer hρ b_δ v hne
  rw [A.tikhonovFunctional_def, A.tikhonovFunctional_def, ← lsDiscrepancy_apply,
    ← lsDiscrepancy_apply] at hlt
  have hmul := mul_le_mul_of_nonneg_left hx hρ.le
  linarith

/-- **Large-`ρ` proximity convergence:** as `ρ → ∞`, the data-consistency minimizer
`A.tikhonovMinimizer hρ b_δ v` converges to the anchor point `v`. -/
theorem tendsto_tikhonovMinimizer_atTop (A : H₁ →L[ℝ] H₂) (b_δ : H₂) (v : H₁) :
    Tendsto (fun ρ : ℝ ↦ if hρ : 0 < ρ then A.tikhonovMinimizer hρ b_δ v else v)
      atTop (nhds v) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hdiv0 : Tendsto (fun ρ : ℝ ↦ Real.sqrt (lsDiscrepancy A b_δ v / ρ)) atTop (nhds 0) := by
    have h1 : Tendsto (fun ρ : ℝ ↦ lsDiscrepancy A b_δ v * ρ⁻¹) atTop (nhds 0) := by
      simpa only [mul_zero] using tendsto_inv_atTop_zero.const_mul (lsDiscrepancy A b_δ v)
    simpa only [div_eq_mul_inv, Real.sqrt_zero] using h1.sqrt
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    ((eventually_gt_atTop (0 : ℝ)).mono fun ρ hρ ↦ ?_) hdiv0
  rw [dite_eq_left hρ, ← Real.sqrt_sq (norm_nonneg _)]
  exact Real.sqrt_le_sqrt (norm_tikhonovMinimizer_sub_sq_le_div A hρ b_δ v)

end ConstrainedEquivalencePreHilbert

section ConstrainedAndSmallRhoHilbert

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- **Sharp `O(1 / ρ)` displacement bound:**
`‖A.tikhonovMinimizer hρ b_δ v - v‖ ≤ ‖A.adjoint (b_δ - A v)‖ / ρ`. -/
theorem norm_tikhonovMinimizer_sub_le_div_rho (A : H₁ →L[ℝ] H₂) {ρ : ℝ} (hρ : 0 < ρ)
    (b_δ : H₂) (v : H₁) :
    ‖A.tikhonovMinimizer hρ b_δ v - v‖ ≤ ‖A.adjoint (b_δ - A v)‖ / ρ := by
  set x_ρ := A.tikhonovMinimizer hρ b_δ v
  have hn := A.tikhonovMinimizer_normal_eq hρ b_δ v
  have hres : tikhonovResolvent A hρ (x_ρ - v) = A.adjoint (b_δ - A v) := by
    rw [tikhonovResolvent_apply, map_sub, map_sub, map_sub]
    calc A.adjoint (A x_ρ) - A.adjoint (A v) + ρ • (x_ρ - v)
        = (A.adjoint (A x_ρ) + ρ • x_ρ) - (A.adjoint (A v) + ρ • v) := by module
      _ = (A.adjoint b_δ + ρ • v) - (A.adjoint (A v) + ρ • v) := by rw [hn]
      _ = A.adjoint b_δ - A.adjoint (A v) := by abel
  have hsymm : x_ρ - v = (tikhonovResolvent A hρ).symm (A.adjoint (b_δ - A v)) :=
    (ContinuousLinearEquiv.eq_symm_apply _).mpr hres
  rw [hsymm, div_eq_inv_mul]
  exact norm_tikhonovResolvent_symm_apply_le A hρ _

/-- **Quantitative small-`ρ` proximity to `x_dag`:** for a bounded-below operator
(`∀ u, c * ‖u‖ ≤ ‖A u‖`, `0 < c`) and any least-squares minimizer `x_dag`
(`IsMinOn (lsDiscrepancy A b_δ) Set.univ x_dag`, even when `b_δ ∉ Set.range A`),
`‖A.tikhonovMinimizer hρ b_δ v - x_dag‖ ≤ (ρ / (c ^ 2 + ρ)) * ‖v - x_dag‖`. -/
theorem norm_tikhonovMinimizer_sub_lsMinimizer_le (A : H₁ →L[ℝ] H₂) {b_δ : H₂} {x_dag : H₁}
    (hmin : IsMinOn (lsDiscrepancy A b_δ) Set.univ x_dag) {c ρ : ℝ} (hc : 0 < c) (hρ : 0 < ρ)
    (hbelow : ∀ u, c * ‖u‖ ≤ ‖A u‖) (v : H₁) :
    ‖A.tikhonovMinimizer hρ b_δ v - x_dag‖ ≤ (ρ / (c ^ 2 + ρ)) * ‖v - x_dag‖ := by
  set x_ρ := A.tikhonovMinimizer hρ b_δ v
  set d := x_ρ - x_dag
  by_cases hd0 : d = 0
  · rw [hd0, norm_zero]; positivity
  · have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd0
    have hnorm_dag := (isMinOn_lsDiscrepancy_univ_iff A b_δ x_dag).mp hmin
    have hnorm_ρ := A.tikhonovMinimizer_normal_eq hρ b_δ v
    have hAd : A.adjoint (A d) + ρ • d = ρ • (v - x_dag) := by
      dsimp only [d]
      rw [map_sub, map_sub, hnorm_dag]
      calc A.adjoint (A x_ρ) - A.adjoint b_δ + ρ • (x_ρ - x_dag)
          = (A.adjoint (A x_ρ) + ρ • x_ρ) - A.adjoint b_δ - ρ • x_dag := by module
        _ = (A.adjoint b_δ + ρ • v) - A.adjoint b_δ - ρ • x_dag := by rw [hnorm_ρ]
        _ = ρ • (v - x_dag) := by module
    have hinner := congrArg (fun w ↦ ⟪w, d⟫_ℝ) hAd
    rw [inner_add_left, A.adjoint_inner_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hinner
    have hc_sq : c ^ 2 * ‖d‖ ^ 2 ≤ ‖A d‖ ^ 2 := by
      simpa only [mul_pow] using pow_le_pow_left₀ (by positivity) (hbelow d) 2
    have hcs : ⟪v - x_dag, d⟫_ℝ ≤ ‖v - x_dag‖ * ‖d‖ := real_inner_le_norm _ _
    have hineq : (c ^ 2 + ρ) * ‖d‖ ^ 2 ≤ ρ * ‖v - x_dag‖ * ‖d‖ := by nlinarith
    have hlin : (c ^ 2 + ρ) * ‖d‖ ≤ ρ * ‖v - x_dag‖ :=
      le_of_mul_le_mul_right (by simpa only [mul_assoc, sq] using hineq) hd_pos
    rwa [div_mul_eq_mul_div, le_div_iff₀' (by positivity)]

/-- **Small-`ρ` convergence to the noisy least-squares solution `x_dag`:**
for a bounded-below operator and least-squares minimizer `x_dag`, `A.tikhonovMinimizer hρ b_δ v`
converges strongly to `x_dag` as `ρ → 0⁺`. -/
theorem tendsto_tikhonovMinimizer_lsMinimizer_zero (A : H₁ →L[ℝ] H₂) {b_δ : H₂} {x_dag : H₁}
    (hmin : IsMinOn (lsDiscrepancy A b_δ) Set.univ x_dag) {c : ℝ} (hc : 0 < c)
    (hbelow : ∀ u, c * ‖u‖ ≤ ‖A u‖) (v : H₁) :
    Tendsto (fun ρ : ℝ ↦ if hρ : 0 < ρ then A.tikhonovMinimizer hρ b_δ v else x_dag)
      (𝓝[>] (0 : ℝ)) (nhds x_dag) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hcont : ContinuousAt (fun ρ : ℝ ↦ (ρ / (c ^ 2 + ρ)) * ‖v - x_dag‖) 0 := by
    refine ContinuousAt.mul ?_ continuousAt_const
    exact continuousAt_id.div (continuousAt_const.add continuousAt_id) (by positivity)
  have hlim : Tendsto (fun ρ : ℝ ↦ (ρ / (c ^ 2 + ρ)) * ‖v - x_dag‖) (𝓝[>] (0 : ℝ)) (nhds 0) := by
    simpa only [zero_div, zero_mul] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (eventually_nhdsWithin_iff.mpr <| Eventually.of_forall fun ρ (hρ : 0 < ρ) ↦ ?_) hlim
  rw [dite_eq_left hρ]
  exact norm_tikhonovMinimizer_sub_lsMinimizer_le A hmin hc hρ hbelow v

end ConstrainedAndSmallRhoHilbert

end Papers.arxiv_2106_07795
