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

public import Papers.arxiv_2106_07795.ExpandedFamilies

/-!
# Operator-Preconditioned Tikhonov Regularization

Formalizes the general-operator quadratic Tikhonov model `‖A x - b_δ‖ ^ 2 + ρ * ‖L x - x_bar‖ ^ 2`
of Section 1.2 and Remark 4.3 of Abinash Nayak,
*Interpretation of Plug-and-Play (PnP) algorithms from a different angle*
(`arXiv:2106.07795v1`, https://arxiv.org/abs/2106.07795, dedicated to the public domain under
CC0 1.0), together with its Lax–Milgram well-posedness, variational/normal-equation
characterizations, initial-point-independent variational gradient-descent convergence, `L = I`
reduction to `tikhonovMinimizer`, and finite-dimensional trivial kernel intersection criterion
`ker A ⊓ ker L = ⊥ ↔ IsJointlyCoercive A L`.

## Main declarations

* `Papers.arxiv_2106_07795.opTikhonovObj`, `Papers.arxiv_2106_07795.opTikhonovObj_def`,
  `Papers.arxiv_2106_07795.opTikhonovObj_apply`,
  `Papers.arxiv_2106_07795.opTikhonovObj_eq_tikhonovVarObj`,
  `Papers.arxiv_2106_07795.opTikhonovObj_id_eq_tikhonovFunctional`.
* `Papers.arxiv_2106_07795.IsJointlyCoercive`,
  `Papers.arxiv_2106_07795.isJointlyCoercive_def`,
  `Papers.arxiv_2106_07795.isJointlyCoercive_iff`,
  `Papers.arxiv_2106_07795.isJointlyCoercive_id`,
  `Papers.arxiv_2106_07795.ker_inf_ker_eq_bot_of_isJointlyCoercive`.
* `Papers.arxiv_2106_07795.opTikhonovBilin`,
  `Papers.arxiv_2106_07795.opTikhonovBilin_def`,
  `Papers.arxiv_2106_07795.opTikhonovBilin_apply`,
  `Papers.arxiv_2106_07795.isCoercive_opTikhonovBilin`.
* `Papers.arxiv_2106_07795.opTikhonovMinimizer`,
  `Papers.arxiv_2106_07795.opTikhonovMinimizer_def`,
  `Papers.arxiv_2106_07795.opTikhonovMinimizer_variational`,
  `Papers.arxiv_2106_07795.eq_opTikhonovMinimizer_of_variational`,
  `Papers.arxiv_2106_07795.opTikhonovObj_sub_opTikhonovMinimizer`,
  `Papers.arxiv_2106_07795.opTikhonovObj_opTikhonovMinimizer_le`,
  `Papers.arxiv_2106_07795.opTikhonovObj_lt_of_ne_opTikhonovMinimizer`,
  `Papers.arxiv_2106_07795.isLeast_opTikhonovObj`,
  `Papers.arxiv_2106_07795.existsUnique_isMinOn_opTikhonovObj`,
  `Papers.arxiv_2106_07795.opTikhonovMinimizer_id_eq_tikhonovMinimizer`,
  `Papers.arxiv_2106_07795.opTikhonovMinimizer_normal_eq`,
  `Papers.arxiv_2106_07795.opTikhonovMinimizer_normal_eq_iff`,
  `Papers.arxiv_2106_07795.norm_tikhonovGradIter_sub_opTikhonovMinimizer_sq_le`,
  `Papers.arxiv_2106_07795.tendsto_tikhonovGradIter_opTikhonovMinimizer`.
* `Papers.arxiv_2106_07795.ker_inf_ker_eq_bot_iff_isJointlyCoercive`.

## Source correspondence

* Section 1.2, Eq. (1.3) (lines 153–164, including item 2 variational gradient
  descent).
* Sections 4.0–4.1 (lines 496 and 512, initial-point independence of iterative/variational
  Tikhonov schemes).
* Section 4.2 & Remark 4.3, Eq. (4.19) (lines 582–591).

## Formalization Notes

In infinite-dimensional real Hilbert spaces, `ker A ⊓ ker L = ⊥` alone does not guarantee
coercivity of `opTikhonovBilin A L ρ`; the infinite-dimensional theorems explicitly assume
`Papers.arxiv_2106_07795.IsJointlyCoercive A L`, which is proved equivalent to
`ker A ⊓ ker L = ⊥` in finite dimensions
(`Papers.arxiv_2106_07795.ker_inf_ker_eq_bot_iff_isJointlyCoercive`).
-/

public section

namespace Papers.arxiv_2106_07795

open Filter Set Topology
open scoped InnerProductSpace

section OperatorTikhonovDefs

variable {H₁ H₂ H₃ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
  [NormedAddCommGroup H₃] [InnerProductSpace ℝ H₃]

/-- General-operator quadratic Tikhonov objective `x ↦ ‖A x - b_δ‖ ^ 2 + ρ * ‖L x - x_bar‖ ^ 2`. -/
@[nolint defsWithUnderscore]
def opTikhonovObj (A : H₁ →L[ℝ] H₂) (L : H₁ →L[ℝ] H₃) (b_δ : H₂) (x_bar : H₃) (ρ : ℝ)
    (x : H₁) : ℝ :=
  ‖A x - b_δ‖ ^ 2 + ρ * ‖L x - x_bar‖ ^ 2

theorem opTikhonovObj_def (A : H₁ →L[ℝ] H₂) (L : H₁ →L[ℝ] H₃) (b_δ : H₂) (x_bar : H₃) (ρ : ℝ) :
    opTikhonovObj A L b_δ x_bar ρ = fun x ↦ ‖A x - b_δ‖ ^ 2 + ρ * ‖L x - x_bar‖ ^ 2 := by rfl

@[simp, grind =] theorem opTikhonovObj_apply (A : H₁ →L[ℝ] H₂) (L : H₁ →L[ℝ] H₃) (b_δ : H₂)
    (x_bar : H₃) (ρ : ℝ) (x : H₁) :
    opTikhonovObj A L b_δ x_bar ρ x = ‖A x - b_δ‖ ^ 2 + ρ * ‖L x - x_bar‖ ^ 2 := by rfl

/-- Bridge to `tikhonovVarObj`: `opTikhonovObj A L b_δ x_bar ρ` is `tikhonovVarObj` with
`D = lsDiscrepancy A b_δ` and `R x = ‖L x - x_bar‖ ^ 2`. -/
theorem opTikhonovObj_eq_tikhonovVarObj (A : H₁ →L[ℝ] H₂) (L : H₁ →L[ℝ] H₃) (b_δ : H₂)
    (x_bar : H₃) (ρ : ℝ) (x : H₁) :
    opTikhonovObj A L b_δ x_bar ρ x =
      tikhonovVarObj (lsDiscrepancy A b_δ) (fun w ↦ ‖L w - x_bar‖ ^ 2) ρ x := by
  rw [opTikhonovObj_apply, tikhonovVarObj_apply, lsDiscrepancy_apply]

omit [NormedAddCommGroup H₃] [InnerProductSpace ℝ H₃] in
/-- When `L = ContinuousLinearMap.id ℝ H₁`, `opTikhonovObj` reduces to `A.tikhonovFunctional`. -/
theorem opTikhonovObj_id_eq_tikhonovFunctional (A : H₁ →L[ℝ] H₂) (b_δ : H₂) (x_bar : H₁)
    (ρ : ℝ) (x : H₁) :
    opTikhonovObj A (ContinuousLinearMap.id ℝ H₁) b_δ x_bar ρ x =
      A.tikhonovFunctional b_δ x_bar ρ x := by rfl

/-- Joint coercivity predicate for an operator pair `(A, L)`: there exists `c > 0` such that
`c * ‖u‖ ^ 2 ≤ ‖A u‖ ^ 2 + ‖L u‖ ^ 2` for every `u : H₁`. -/
@[nolint defsWithUnderscore]
def IsJointlyCoercive (A : H₁ →L[ℝ] H₂) (L : H₁ →L[ℝ] H₃) : Prop :=
  ∃ c > 0, ∀ u : H₁, c * ‖u‖ ^ 2 ≤ ‖A u‖ ^ 2 + ‖L u‖ ^ 2

theorem isJointlyCoercive_def (A : H₁ →L[ℝ] H₂) (L : H₁ →L[ℝ] H₃) :
    IsJointlyCoercive A L = (∃ c > 0, ∀ u : H₁, c * ‖u‖ ^ 2 ≤ ‖A u‖ ^ 2 + ‖L u‖ ^ 2) := by rfl

@[simp, grind =] theorem isJointlyCoercive_iff {A : H₁ →L[ℝ] H₂} {L : H₁ →L[ℝ] H₃} :
    IsJointlyCoercive A L ↔ ∃ c > 0, ∀ u : H₁, c * ‖u‖ ^ 2 ≤ ‖A u‖ ^ 2 + ‖L u‖ ^ 2 := by
  exact Iff.rfl

omit [NormedAddCommGroup H₃] [InnerProductSpace ℝ H₃] in
/-- `(A, id)` is always jointly coercive with constant `c = 1`. -/
theorem isJointlyCoercive_id (A : H₁ →L[ℝ] H₂) :
    IsJointlyCoercive A (ContinuousLinearMap.id ℝ H₁) :=
  ⟨1, zero_lt_one, fun u ↦ by simp⟩

/-- Every jointly coercive pair `(A, L)` has trivial kernel intersection `ker A ⊓ ker L = ⊥`. -/
theorem ker_inf_ker_eq_bot_of_isJointlyCoercive {A : H₁ →L[ℝ] H₂} {L : H₁ →L[ℝ] H₃}
    (h : IsJointlyCoercive A L) :
    (LinearMap.ker (A : H₁ →ₗ[ℝ] H₂)) ⊓ (LinearMap.ker (L : H₁ →ₗ[ℝ] H₃)) = ⊥ := by
  rcases h with ⟨c, hc, hle⟩
  rw [eq_bot_iff]
  intro u ⟨huA, huL⟩
  rw [Submodule.mem_bot]
  have hAu : A u = 0 := huA
  have hLu : L u = 0 := huL
  have h0 := hle u
  rw [hAu, hLu, norm_zero, norm_zero, zero_pow two_ne_zero, add_zero] at h0
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_right h0 hc)
    (sq_nonneg _)))

/-- Continuous symmetric bilinear form `(u, v) ↦ ⟪A u, A v⟫_ℝ + ρ * ⟪L u, L v⟫_ℝ` associated with
`opTikhonovObj`. -/
@[nolint defsWithUnderscore]
noncomputable def opTikhonovBilin (A : H₁ →L[ℝ] H₂) (L : H₁ →L[ℝ] H₃) (ρ : ℝ) :
    H₁ →L[ℝ] H₁ →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun u v : H₁ ↦ ⟪A u, A v⟫_ℝ + ρ * ⟪L u, L v⟫_ℝ)
      (fun u₁ u₂ v ↦ by rw [map_add, map_add, inner_add_left, inner_add_left]; ring)
      (fun c u v ↦ by
        rw [map_smul, map_smul, real_inner_smul_left, real_inner_smul_left]
        simp only [smul_eq_mul]; ring)
      (fun u v₁ v₂ ↦ by rw [map_add, map_add, inner_add_right, inner_add_right]; ring)
      (fun c u v ↦ by
        rw [map_smul, map_smul, real_inner_smul_right, real_inner_smul_right]
        simp only [smul_eq_mul]; ring))
    (‖A‖ ^ 2 + |ρ| * ‖L‖ ^ 2) fun u v ↦ by
      rw [LinearMap.mk₂_apply, Real.norm_eq_abs]
      have h1 : |⟪A u, A v⟫_ℝ| ≤ ‖A‖ ^ 2 * ‖u‖ * ‖v‖ := by
        calc |⟪A u, A v⟫_ℝ| ≤ ‖A u‖ * ‖A v‖ := abs_real_inner_le_norm _ _
          _ ≤ (‖A‖ * ‖u‖) * (‖A‖ * ‖v‖) :=
              mul_le_mul (A.le_opNorm u) (A.le_opNorm v) (norm_nonneg _) (by positivity)
          _ = ‖A‖ ^ 2 * ‖u‖ * ‖v‖ := by ring
      have h2 : |ρ * ⟪L u, L v⟫_ℝ| ≤ |ρ| * ‖L‖ ^ 2 * ‖u‖ * ‖v‖ := by
        rw [abs_mul]
        have hL : |⟪L u, L v⟫_ℝ| ≤ ‖L‖ ^ 2 * ‖u‖ * ‖v‖ := by
          calc |⟪L u, L v⟫_ℝ| ≤ ‖L u‖ * ‖L v‖ := abs_real_inner_le_norm _ _
            _ ≤ (‖L‖ * ‖u‖) * (‖L‖ * ‖v‖) :=
                mul_le_mul (L.le_opNorm u) (L.le_opNorm v) (norm_nonneg _) (by positivity)
            _ = ‖L‖ ^ 2 * ‖u‖ * ‖v‖ := by ring
        calc |ρ| * |⟪L u, L v⟫_ℝ| ≤ |ρ| * (‖L‖ ^ 2 * ‖u‖ * ‖v‖) :=
              mul_le_mul_of_nonneg_left hL (abs_nonneg ρ)
          _ = |ρ| * ‖L‖ ^ 2 * ‖u‖ * ‖v‖ := by ring
      calc |⟪A u, A v⟫_ℝ + ρ * ⟪L u, L v⟫_ℝ|
          ≤ |⟪A u, A v⟫_ℝ| + |ρ * ⟪L u, L v⟫_ℝ| := abs_add_le _ _
        _ ≤ ‖A‖ ^ 2 * ‖u‖ * ‖v‖ + |ρ| * ‖L‖ ^ 2 * ‖u‖ * ‖v‖ := add_le_add h1 h2
        _ = (‖A‖ ^ 2 + |ρ| * ‖L‖ ^ 2) * ‖u‖ * ‖v‖ := by ring

@[simp, grind =] theorem opTikhonovBilin_apply (A : H₁ →L[ℝ] H₂) (L : H₁ →L[ℝ] H₃) (ρ : ℝ)
    (u v : H₁) :
    opTikhonovBilin A L ρ u v = ⟪A u, A v⟫_ℝ + ρ * ⟪L u, L v⟫_ℝ := by rfl

theorem opTikhonovBilin_def (A : H₁ →L[ℝ] H₂) (L : H₁ →L[ℝ] H₃) (ρ : ℝ) :
    opTikhonovBilin A L ρ = A.toSesqForm.comp A + ρ • L.toSesqForm.comp L := by
  ext u v
  simp only [opTikhonovBilin_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSesqForm_apply_coe, innerSL_apply_apply, smul_eq_mul]

/-- Coercivity of `opTikhonovBilin A L ρ` under `IsJointlyCoercive A L` and `0 < ρ`. -/
theorem isCoercive_opTikhonovBilin {A : H₁ →L[ℝ] H₂} {L : H₁ →L[ℝ] H₃}
    (hcoerc : IsJointlyCoercive A L) {ρ : ℝ} (hρ : 0 < ρ) :
    IsCoercive (opTikhonovBilin A L ρ) := by
  rcases hcoerc with ⟨c, hc, hle⟩
  refine ⟨min 1 ρ * c, mul_pos (lt_min zero_lt_one hρ) hc, fun u ↦ ?_⟩
  rw [opTikhonovBilin_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have hm1 : min 1 ρ ≤ 1 := min_le_left 1 ρ
  have hmρ : min 1 ρ ≤ ρ := min_le_right 1 ρ
  have hm_nn : 0 ≤ min 1 ρ := (lt_min zero_lt_one hρ).le
  calc min 1 ρ * c * ‖u‖ * ‖u‖ = min 1 ρ * (c * ‖u‖ ^ 2) := by ring
    _ ≤ min 1 ρ * (‖A u‖ ^ 2 + ‖L u‖ ^ 2) := mul_le_mul_of_nonneg_left (hle u) hm_nn
    _ = min 1 ρ * ‖A u‖ ^ 2 + min 1 ρ * ‖L u‖ ^ 2 := by ring
    _ ≤ 1 * ‖A u‖ ^ 2 + ρ * ‖L u‖ ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_right hm1 (sq_nonneg _))
          (mul_le_mul_of_nonneg_right hmρ (sq_nonneg _))
    _ = ‖A u‖ ^ 2 + ρ * ‖L u‖ ^ 2 := by ring

end OperatorTikhonovDefs

section OperatorTikhonovMinimizer

variable {H₁ H₂ H₃ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
  [NormedAddCommGroup H₃] [InnerProductSpace ℝ H₃]

/-- **Unique global minimizer of `opTikhonovObj A L b_δ x_bar ρ`** under `IsJointlyCoercive A L`
and `0 < ρ`, constructed via Lax–Milgram. -/
@[nolint defsWithUnderscore]
noncomputable def opTikhonovMinimizer (A : H₁ →L[ℝ] H₂) (L : H₁ →L[ℝ] H₃) (b_δ : H₂) (x_bar : H₃)
    (hcoerc : IsJointlyCoercive A L) {ρ : ℝ} (hρ : 0 < ρ) : H₁ :=
  (isCoercive_opTikhonovBilin hcoerc hρ).solutionOfFunctional
    (A.toSesqForm b_δ + ρ • L.toSesqForm x_bar)

theorem opTikhonovMinimizer_def (A : H₁ →L[ℝ] H₂) (L : H₁ →L[ℝ] H₃) (b_δ : H₂) (x_bar : H₃)
    (hcoerc : IsJointlyCoercive A L) {ρ : ℝ} (hρ : 0 < ρ) :
    opTikhonovMinimizer A L b_δ x_bar hcoerc hρ =
      (isCoercive_opTikhonovBilin hcoerc hρ).solutionOfFunctional
        (A.toSesqForm b_δ + ρ • L.toSesqForm x_bar) := by rfl

/-- First-order variational equation for `opTikhonovMinimizer`:
`⟪A x_star - b_δ, A v⟫_ℝ + ρ * ⟪L x_star - x_bar, L v⟫_ℝ = 0` for all `v : H₁`. -/
theorem opTikhonovMinimizer_variational (A : H₁ →L[ℝ] H₂) (L : H₁ →L[ℝ] H₃) (b_δ : H₂)
    (x_bar : H₃) (hcoerc : IsJointlyCoercive A L) {ρ : ℝ} (hρ : 0 < ρ) (v : H₁) :
    ⟪A (opTikhonovMinimizer A L b_δ x_bar hcoerc hρ) - b_δ, A v⟫_ℝ +
      ρ * ⟪L (opTikhonovMinimizer A L b_δ x_bar hcoerc hρ) - x_bar, L v⟫_ℝ = 0 := by
  have h : opTikhonovBilin A L ρ (opTikhonovMinimizer A L b_δ x_bar hcoerc hρ) v =
      (A.toSesqForm b_δ + ρ • L.toSesqForm x_bar) v := by
    rw [opTikhonovMinimizer_def]
    exact (isCoercive_opTikhonovBilin hcoerc hρ).apply_solutionOfFunctional_eq _ v
  rw [opTikhonovBilin_apply] at h
  simp only [add_apply, smul_apply, ContinuousLinearMap.toSesqForm_apply_coe,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul] at h
  rw [inner_sub_left, inner_sub_left]
  linarith

/-- Uniqueness characterization of `opTikhonovMinimizer` via the variational equation. -/
theorem eq_opTikhonovMinimizer_of_variational (A : H₁ →L[ℝ] H₂) (L : H₁ →L[ℝ] H₃) (b_δ : H₂)
    (x_bar : H₃) (hcoerc : IsJointlyCoercive A L) {ρ : ℝ} (hρ : 0 < ρ) {u : H₁}
    (hu : ∀ v : H₁, ⟪A u - b_δ, A v⟫_ℝ + ρ * ⟪L u - x_bar, L v⟫_ℝ = 0) :
    u = opTikhonovMinimizer A L b_δ x_bar hcoerc hρ := by
  rw [opTikhonovMinimizer_def]
  refine (isCoercive_opTikhonovBilin hcoerc hρ).eq_solutionOfFunctional fun v ↦ ?_
  rw [opTikhonovBilin_apply]
  simp only [add_apply, smul_apply, ContinuousLinearMap.toSesqForm_apply_coe,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul]
  have hv := hu v
  rw [inner_sub_left, inner_sub_left] at hv
  linarith

/-- **Exact quadratic excess identity for `opTikhonovObj`:**
`opTikhonovObj u - opTikhonovObj x_star = ‖A (u - x_star)‖ ^ 2 + ρ * ‖L (u - x_star)‖ ^ 2`. -/
theorem opTikhonovObj_sub_opTikhonovMinimizer (A : H₁ →L[ℝ] H₂) (L : H₁ →L[ℝ] H₃) (b_δ : H₂)
    (x_bar : H₃) (hcoerc : IsJointlyCoercive A L) {ρ : ℝ} (hρ : 0 < ρ) (u : H₁) :
    opTikhonovObj A L b_δ x_bar ρ u -
        opTikhonovObj A L b_δ x_bar ρ (opTikhonovMinimizer A L b_δ x_bar hcoerc hρ) =
      ‖A (u - opTikhonovMinimizer A L b_δ x_bar hcoerc hρ)‖ ^ 2 +
        ρ * ‖L (u - opTikhonovMinimizer A L b_δ x_bar hcoerc hρ)‖ ^ 2 := by
  set x_star := opTikhonovMinimizer A L b_δ x_bar hcoerc hρ
  have horth := opTikhonovMinimizer_variational A L b_δ x_bar hcoerc hρ (u - x_star)
  have h1 : ‖A u - b_δ‖ ^ 2 =
      ‖A x_star - b_δ‖ ^ 2 + 2 * ⟪A x_star - b_δ, A (u - x_star)⟫_ℝ + ‖A (u - x_star)‖ ^ 2 := by
    rw [show A u - b_δ = (A x_star - b_δ) + A (u - x_star) by rw [map_sub]; abel, norm_add_sq_real]
  have h2 : ‖L u - x_bar‖ ^ 2 =
      ‖L x_star - x_bar‖ ^ 2 + 2 * ⟪L x_star - x_bar, L (u - x_star)⟫_ℝ +
        ‖L (u - x_star)‖ ^ 2 := by
    rw [show L u - x_bar = (L x_star - x_bar) + L (u - x_star) by rw [map_sub]; abel,
      norm_add_sq_real]
  rw [opTikhonovObj_apply, opTikhonovObj_apply, h1, h2]
  linarith

/-- Global optimality of `opTikhonovMinimizer`. -/
theorem opTikhonovObj_opTikhonovMinimizer_le (A : H₁ →L[ℝ] H₂) (L : H₁ →L[ℝ] H₃) (b_δ : H₂)
    (x_bar : H₃) (hcoerc : IsJointlyCoercive A L) {ρ : ℝ} (hρ : 0 < ρ) (u : H₁) :
    opTikhonovObj A L b_δ x_bar ρ (opTikhonovMinimizer A L b_δ x_bar hcoerc hρ) ≤
      opTikhonovObj A L b_δ x_bar ρ u := by
  have hid := opTikhonovObj_sub_opTikhonovMinimizer A L b_δ x_bar hcoerc hρ u
  have hnn : 0 ≤ ‖A (u - opTikhonovMinimizer A L b_δ x_bar hcoerc hρ)‖ ^ 2 +
      ρ * ‖L (u - opTikhonovMinimizer A L b_δ x_bar hcoerc hρ)‖ ^ 2 := by positivity
  linarith

/-- Strict global optimality of `opTikhonovMinimizer`: every `u ≠ x_star` strictly increases
`opTikhonovObj`. -/
theorem opTikhonovObj_lt_of_ne_opTikhonovMinimizer (A : H₁ →L[ℝ] H₂) (L : H₁ →L[ℝ] H₃)
    (b_δ : H₂) (x_bar : H₃) (hcoerc : IsJointlyCoercive A L) {ρ : ℝ} (hρ : 0 < ρ) {u : H₁}
    (hne : u ≠ opTikhonovMinimizer A L b_δ x_bar hcoerc hρ) :
    opTikhonovObj A L b_δ x_bar ρ (opTikhonovMinimizer A L b_δ x_bar hcoerc hρ) <
      opTikhonovObj A L b_δ x_bar ρ u := by
  set x_star := opTikhonovMinimizer A L b_δ x_bar hcoerc hρ
  have hid := opTikhonovObj_sub_opTikhonovMinimizer A L b_δ x_bar hcoerc hρ u
  rcases hcoerc with ⟨c, hc, hle⟩
  have hpos_d : 0 < ‖u - x_star‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  have hc_pos : 0 < c * ‖u - x_star‖ ^ 2 := mul_pos hc hpos_d
  have hsum_pos : 0 < ‖A (u - x_star)‖ ^ 2 + ‖L (u - x_star)‖ ^ 2 :=
    hc_pos.trans_le (hle (u - x_star))
  have hweighted_pos : 0 < ‖A (u - x_star)‖ ^ 2 + ρ * ‖L (u - x_star)‖ ^ 2 := by
    by_cases hL0 : ‖L (u - x_star)‖ ^ 2 = 0
    · rw [hL0] at hsum_pos ⊢; linarith
    · have hL_pos : 0 < ‖L (u - x_star)‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hL0)
      nlinarith [sq_nonneg ‖A (u - x_star)‖, mul_pos hρ hL_pos]
  linarith

/-- Global `IsLeast` optimality of `opTikhonovMinimizer`. -/
theorem isLeast_opTikhonovObj (A : H₁ →L[ℝ] H₂) (L : H₁ →L[ℝ] H₃) (b_δ : H₂) (x_bar : H₃)
    (hcoerc : IsJointlyCoercive A L) {ρ : ℝ} (hρ : 0 < ρ) :
    IsLeast (Set.range (opTikhonovObj A L b_δ x_bar ρ))
      (opTikhonovObj A L b_δ x_bar ρ (opTikhonovMinimizer A L b_δ x_bar hcoerc hρ)) :=
  ⟨⟨_, rfl⟩, by
    rintro _ ⟨u, rfl⟩; exact opTikhonovObj_opTikhonovMinimizer_le A L b_δ x_bar hcoerc hρ u⟩

/-- Existence and uniqueness of the global minimizer of `opTikhonovObj A L b_δ x_bar ρ`. -/
theorem existsUnique_isMinOn_opTikhonovObj (A : H₁ →L[ℝ] H₂) (L : H₁ →L[ℝ] H₃) (b_δ : H₂)
    (x_bar : H₃) (hcoerc : IsJointlyCoercive A L) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃! x : H₁, IsMinOn (opTikhonovObj A L b_δ x_bar ρ) Set.univ x := by
  refine ⟨opTikhonovMinimizer A L b_δ x_bar hcoerc hρ,
    isMinOn_univ_iff.mpr (opTikhonovObj_opTikhonovMinimizer_le A L b_δ x_bar hcoerc hρ),
    fun u hu ↦ ?_⟩
  by_contra hne
  exact not_lt_of_ge (isMinOn_univ_iff.mp hu _)
    (opTikhonovObj_lt_of_ne_opTikhonovMinimizer A L b_δ x_bar hcoerc hρ hne)

omit [NormedAddCommGroup H₃] [InnerProductSpace ℝ H₃] in
/-- When `L = ContinuousLinearMap.id ℝ H₁`, `opTikhonovMinimizer` coincides with
`A.tikhonovMinimizer hρ b_δ x_bar`. -/
theorem opTikhonovMinimizer_id_eq_tikhonovMinimizer (A : H₁ →L[ℝ] H₂) (b_δ : H₂) (x_bar : H₁)
    (hcoerc : IsJointlyCoercive A (ContinuousLinearMap.id ℝ H₁)) {ρ : ℝ} (hρ : 0 < ρ) :
    opTikhonovMinimizer A (ContinuousLinearMap.id ℝ H₁) b_δ x_bar hcoerc hρ =
      A.tikhonovMinimizer hρ b_δ x_bar := by
  symm
  exact eq_opTikhonovMinimizer_of_variational A (ContinuousLinearMap.id ℝ H₁) b_δ x_bar hcoerc hρ
    fun v ↦ A.tikhonovMinimizer_variational hρ b_δ x_bar v

end OperatorTikhonovMinimizer

section OperatorTikhonovNormalAndFinDim

variable {H₁ H₂ H₃ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
  [NormedAddCommGroup H₃] [InnerProductSpace ℝ H₃] [CompleteSpace H₃]

/-- **Hilbert-space adjoint normal equation for `opTikhonovMinimizer`:**
`A^* (A x_star) + ρ • L^* (L x_star) = A^* b_δ + ρ • L^* x_bar`. -/
theorem opTikhonovMinimizer_normal_eq (A : H₁ →L[ℝ] H₂) (L : H₁ →L[ℝ] H₃) (b_δ : H₂) (x_bar : H₃)
    (hcoerc : IsJointlyCoercive A L) {ρ : ℝ} (hρ : 0 < ρ) :
    A.adjoint (A (opTikhonovMinimizer A L b_δ x_bar hcoerc hρ)) +
        ρ • L.adjoint (L (opTikhonovMinimizer A L b_δ x_bar hcoerc hρ)) =
      A.adjoint b_δ + ρ • L.adjoint x_bar := by
  refine ext_inner_right ℝ fun v ↦ ?_
  have hvar := opTikhonovMinimizer_variational A L b_δ x_bar hcoerc hρ v
  rw [inner_sub_left, inner_sub_left] at hvar
  rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    A.adjoint_inner_left, A.adjoint_inner_left, L.adjoint_inner_left, L.adjoint_inner_left]
  linarith

/-- Equivalence between the adjoint normal equation
`A^* (A u) + ρ • L^* (L u) = A^* b_δ + ρ • L^* x_bar` and
`u = opTikhonovMinimizer A L b_δ x_bar hcoerc hρ`. -/
theorem opTikhonovMinimizer_normal_eq_iff (A : H₁ →L[ℝ] H₂) (L : H₁ →L[ℝ] H₃) (b_δ : H₂)
    (x_bar : H₃) (hcoerc : IsJointlyCoercive A L) {ρ : ℝ} (hρ : 0 < ρ) (u : H₁) :
    A.adjoint (A u) + ρ • L.adjoint (L u) = A.adjoint b_δ + ρ • L.adjoint x_bar ↔
      u = opTikhonovMinimizer A L b_δ x_bar hcoerc hρ := by
  refine ⟨fun hnorm ↦ eq_opTikhonovMinimizer_of_variational A L b_δ x_bar hcoerc hρ fun v ↦ ?_,
    fun h ↦ h ▸ opTikhonovMinimizer_normal_eq A L b_δ x_bar hcoerc hρ⟩
  have hinner := congrArg (fun w : H₁ ↦ ⟪w, v⟫_ℝ) hnorm
  rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    A.adjoint_inner_left, A.adjoint_inner_left, L.adjoint_inner_left,
    L.adjoint_inner_left] at hinner
  rw [inner_sub_left, inner_sub_left, mul_sub]
  linarith

private lemma norm_adjoint_add_smul_sq_le (A : H₁ →L[ℝ] H₂) (L : H₁ →L[ℝ] H₃) {ρ : ℝ}
    (hρ : 0 < ρ) (u : H₁) :
    ‖A.adjoint (A u) + ρ • L.adjoint (L u)‖ ^ 2 ≤
      (‖A‖ ^ 2 + ρ * ‖L‖ ^ 2) * (‖A u‖ ^ 2 + ρ * ‖L u‖ ^ 2) := by
  set T : H₁ := A.adjoint (A u) + ρ • L.adjoint (L u)
  by_cases hT : T = 0
  · rw [hT, norm_zero, zero_pow two_ne_zero]; positivity
  · have hT_pos : 0 < ‖T‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hT)
    have hinner_eq : ‖T‖ ^ 2 = ⟪A u, A T⟫_ℝ + ρ * ⟪L u, L T⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq]
      dsimp only [T]
      rw [inner_add_left, real_inner_smul_left, A.adjoint_inner_left, L.adjoint_inner_left]
    have hcsA : ⟪A u, A T⟫_ℝ ≤ ‖A u‖ * ‖A T‖ :=
      (le_abs_self _).trans (abs_real_inner_le_norm _ _)
    have hcsL : ⟪L u, L T⟫_ℝ ≤ ‖L u‖ * ‖L T‖ :=
      (le_abs_self _).trans (abs_real_inner_le_norm _ _)
    have hnorm_le : ‖T‖ ^ 2 ≤ ‖A u‖ * ‖A T‖ + ρ * (‖L u‖ * ‖L T‖) := by
      rw [hinner_eq]
      exact add_le_add hcsA (mul_le_mul_of_nonneg_left hcsL hρ.le)
    have hsq1 : (‖T‖ ^ 2) ^ 2 ≤ (‖A u‖ * ‖A T‖ + ρ * (‖L u‖ * ‖L T‖)) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) hnorm_le 2
    have hcs2 : (‖A u‖ * ‖A T‖ + ρ * (‖L u‖ * ‖L T‖)) ^ 2 ≤
        (‖A u‖ ^ 2 + ρ * ‖L u‖ ^ 2) * (‖A T‖ ^ 2 + ρ * ‖L T‖ ^ 2) := by
      have hdiff :
          (‖A u‖ ^ 2 + ρ * ‖L u‖ ^ 2) * (‖A T‖ ^ 2 + ρ * ‖L T‖ ^ 2) -
              (‖A u‖ * ‖A T‖ + ρ * (‖L u‖ * ‖L T‖)) ^ 2 =
            ρ * (‖A u‖ * ‖L T‖ - ‖L u‖ * ‖A T‖) ^ 2 := by ring
      have hnn : 0 ≤ ρ * (‖A u‖ * ‖L T‖ - ‖L u‖ * ‖A T‖) ^ 2 := by positivity
      linarith
    have hAT : ‖A T‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖T‖ ^ 2 := by
      calc ‖A T‖ ^ 2 ≤ (‖A‖ * ‖T‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm T) 2
        _ = ‖A‖ ^ 2 * ‖T‖ ^ 2 := by ring
    have hLT : ‖L T‖ ^ 2 ≤ ‖L‖ ^ 2 * ‖T‖ ^ 2 := by
      calc ‖L T‖ ^ 2 ≤ (‖L‖ * ‖T‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm T) 2
        _ = ‖L‖ ^ 2 * ‖T‖ ^ 2 := by ring
    have hopT : ‖A T‖ ^ 2 + ρ * ‖L T‖ ^ 2 ≤ (‖A‖ ^ 2 + ρ * ‖L‖ ^ 2) * ‖T‖ ^ 2 := by
      calc ‖A T‖ ^ 2 + ρ * ‖L T‖ ^ 2
          ≤ ‖A‖ ^ 2 * ‖T‖ ^ 2 + ρ * (‖L‖ ^ 2 * ‖T‖ ^ 2) :=
            add_le_add hAT (mul_le_mul_of_nonneg_left hLT hρ.le)
        _ = (‖A‖ ^ 2 + ρ * ‖L‖ ^ 2) * ‖T‖ ^ 2 := by ring
    have hmul : (‖T‖ ^ 2) ^ 2 ≤
        ((‖A‖ ^ 2 + ρ * ‖L‖ ^ 2) * (‖A u‖ ^ 2 + ρ * ‖L u‖ ^ 2)) * ‖T‖ ^ 2 := by
      calc (‖T‖ ^ 2) ^ 2
          ≤ (‖A u‖ ^ 2 + ρ * ‖L u‖ ^ 2) * (‖A T‖ ^ 2 + ρ * ‖L T‖ ^ 2) := hsq1.trans hcs2
        _ ≤ (‖A u‖ ^ 2 + ρ * ‖L u‖ ^ 2) * ((‖A‖ ^ 2 + ρ * ‖L‖ ^ 2) * ‖T‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hopT (by positivity)
        _ = ((‖A‖ ^ 2 + ρ * ‖L‖ ^ 2) * (‖A u‖ ^ 2 + ρ * ‖L u‖ ^ 2)) * ‖T‖ ^ 2 := by ring
    exact le_of_mul_le_mul_right (by simpa only [sq] using hmul) hT_pos

/-- **Linear squared-error contraction of variational gradient descent for `opTikhonovObj`:**
for any jointly coercive `(A, L)` with coercivity constant `c > 0`, `0 < ρ`, and step size
`0 < τ < 2 / (‖A‖ ^ 2 + ρ * ‖L‖ ^ 2)`, the contraction factor
`q = max (1 - τ * (2 - τ * (‖A‖ ^ 2 + ρ * ‖L‖ ^ 2)) * (min 1 ρ * c)) 0` lies in `[0, 1)` and
`‖x_k - x_star‖ ^ 2 ≤ q ^ k * ‖x₀ - x_star‖ ^ 2` for every `k : ℕ` and initial point `x₀ : H₁`. -/
theorem norm_tikhonovGradIter_sub_opTikhonovMinimizer_sq_le (A : H₁ →L[ℝ] H₂) (L : H₁ →L[ℝ] H₃)
    (b_δ : H₂) (x_bar : H₃) (hcoerc : IsJointlyCoercive A L) {c : ℝ} (hc : 0 < c)
    (hle : ∀ u : H₁, c * ‖u‖ ^ 2 ≤ ‖A u‖ ^ 2 + ‖L u‖ ^ 2) {ρ τ : ℝ} (hρ : 0 < ρ) (hτ : 0 < τ)
    (hτM : τ * (‖A‖ ^ 2 + ρ * ‖L‖ ^ 2) < 2) (x₀ : H₁) :
    let x_star := opTikhonovMinimizer A L b_δ x_bar hcoerc hρ
    let q := max (1 - τ * (2 - τ * (‖A‖ ^ 2 + ρ * ‖L‖ ^ 2)) * (min 1 ρ * c)) 0
    0 ≤ q ∧ q < 1 ∧
      ∀ k : ℕ,
        ‖tikhonovGradIter (lsGrad A b_δ) (lsGrad L x_bar) ρ (fun _ ↦ τ) x₀ k - x_star‖ ^ 2 ≤
          q ^ k * ‖x₀ - x_star‖ ^ 2 := by
  dsimp only
  set x_star := opTikhonovMinimizer A L b_δ x_bar hcoerc hρ
  set M := ‖A‖ ^ 2 + ρ * ‖L‖ ^ 2
  set q := max (1 - τ * (2 - τ * M) * (min 1 ρ * c)) 0
  have hm_pos : 0 < min 1 ρ := lt_min zero_lt_one hρ
  have h2τM_pos : 0 < 2 - τ * M := sub_pos.mpr hτM
  have hdec_pos : 0 < τ * (2 - τ * M) * (min 1 ρ * c) :=
    mul_pos (mul_pos hτ h2τM_pos) (mul_pos hm_pos hc)
  have hq_nn : 0 ≤ q := le_max_right _ 0
  have hq_lt : q < 1 := max_lt (by linarith) zero_lt_one
  refine ⟨hq_nn, hq_lt, fun k ↦ ?_⟩
  have hnorm_eq := opTikhonovMinimizer_normal_eq A L b_δ x_bar hcoerc hρ
  have hstep : ∀ e : H₁,
      ‖e - τ • (A.adjoint (A e) + ρ • L.adjoint (L e))‖ ^ 2 ≤ q * ‖e‖ ^ 2 := by
    intro e
    set T := A.adjoint (A e) + ρ • L.adjoint (L e)
    have hinner_eT : ⟪e, T⟫_ℝ = ‖A e‖ ^ 2 + ρ * ‖L e‖ ^ 2 := by
      dsimp only [T]
      rw [inner_add_right, real_inner_smul_right, A.adjoint_inner_right, L.adjoint_inner_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    have hnorm_sq :
        ‖e - τ • T‖ ^ 2 =
          ‖e‖ ^ 2 - 2 * τ * (‖A e‖ ^ 2 + ρ * ‖L e‖ ^ 2) + τ ^ 2 * ‖T‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_smul_right, hinner_eT, norm_smul,
        Real.norm_of_nonneg hτ.le]
      ring
    have hT_sq : ‖T‖ ^ 2 ≤ M * (‖A e‖ ^ 2 + ρ * ‖L e‖ ^ 2) :=
      norm_adjoint_add_smul_sq_le A L hρ e
    have hquad : ‖A e‖ ^ 2 + ρ * ‖L e‖ ^ 2 ≥ min 1 ρ * c * ‖e‖ ^ 2 := by
      have hm1 : min 1 ρ ≤ 1 := min_le_left 1 ρ
      have hmρ : min 1 ρ ≤ ρ := min_le_right 1 ρ
      calc min 1 ρ * c * ‖e‖ ^ 2 = min 1 ρ * (c * ‖e‖ ^ 2) := by ring
        _ ≤ min 1 ρ * (‖A e‖ ^ 2 + ‖L e‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (hle e) hm_pos.le
        _ = min 1 ρ * ‖A e‖ ^ 2 + min 1 ρ * ‖L e‖ ^ 2 := by ring
        _ ≤ 1 * ‖A e‖ ^ 2 + ρ * ‖L e‖ ^ 2 :=
            add_le_add (mul_le_mul_of_nonneg_right hm1 (sq_nonneg _))
              (mul_le_mul_of_nonneg_right hmρ (sq_nonneg _))
        _ = ‖A e‖ ^ 2 + ρ * ‖L e‖ ^ 2 := by ring
    have h1 :
        ‖e - τ • T‖ ^ 2 ≤ ‖e‖ ^ 2 - τ * (2 - τ * M) * (‖A e‖ ^ 2 + ρ * ‖L e‖ ^ 2) := by
      have hτT : τ ^ 2 * ‖T‖ ^ 2 ≤ τ ^ 2 * (M * (‖A e‖ ^ 2 + ρ * ‖L e‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hT_sq (sq_nonneg τ)
      linarith
    have h2 :
        ‖e‖ ^ 2 - τ * (2 - τ * M) * (‖A e‖ ^ 2 + ρ * ‖L e‖ ^ 2) ≤
          (1 - τ * (2 - τ * M) * (min 1 ρ * c)) * ‖e‖ ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hquad (mul_pos hτ h2τM_pos).le
      linarith
    exact (h1.trans h2).trans (mul_le_mul_of_nonneg_right (le_max_left _ 0) (sq_nonneg _))
  induction k with
  | zero => simp
  | succ k ih =>
    set x_k := tikhonovGradIter (lsGrad A b_δ) (lsGrad L x_bar) ρ (fun _ ↦ τ) x₀ k
    have hgrad_eq :
        lsGrad A b_δ x_k + ρ • lsGrad L x_bar x_k =
          A.adjoint (A (x_k - x_star)) + ρ • L.adjoint (L (x_k - x_star)) := by
      have hL :
          lsGrad A b_δ x_k + ρ • lsGrad L x_bar x_k =
            (A.adjoint (A x_k) + ρ • L.adjoint (L x_k)) -
              (A.adjoint b_δ + ρ • L.adjoint x_bar) := by
        rw [lsGrad_apply, lsGrad_apply, map_sub, map_sub, smul_sub]
        abel
      have hR :
          A.adjoint (A (x_k - x_star)) + ρ • L.adjoint (L (x_k - x_star)) =
            (A.adjoint (A x_k) + ρ • L.adjoint (L x_k)) -
              (A.adjoint (A x_star) + ρ • L.adjoint (L x_star)) := by
        rw [map_sub, map_sub, map_sub, map_sub, smul_sub]
        abel
      have hnorm' :
          A.adjoint (A x_star) + ρ • L.adjoint (L x_star) =
            A.adjoint b_δ + ρ • L.adjoint x_bar := hnorm_eq
      rw [hL, hR, hnorm']
    have herr_succ :
        tikhonovGradIter (lsGrad A b_δ) (lsGrad L x_bar) ρ (fun _ ↦ τ) x₀ (k + 1) - x_star =
          (x_k - x_star) -
            τ • (A.adjoint (A (x_k - x_star)) + ρ • L.adjoint (L (x_k - x_star))) := by
      rw [tikhonovGradIter_succ, tikhonovGradStep_apply, hgrad_eq]
      abel
    rw [herr_succ]
    calc ‖(x_k - x_star) -
            τ • (A.adjoint (A (x_k - x_star)) + ρ • L.adjoint (L (x_k - x_star)))‖ ^ 2
        ≤ q * ‖x_k - x_star‖ ^ 2 := hstep (x_k - x_star)
      _ ≤ q * (q ^ k * ‖x₀ - x_star‖ ^ 2) := mul_le_mul_of_nonneg_left ih hq_nn
      _ = q ^ (k + 1) * ‖x₀ - x_star‖ ^ 2 := by rw [pow_succ']; ring

/-- **Initial-point-independent convergence of variational gradient descent for
`opTikhonovObj`:** for every jointly coercive `(A, L)`, `0 < ρ`, step size
`0 < τ < 2 / (‖A‖ ^ 2 + ρ * ‖L‖ ^ 2)`, and every initial point `x₀ : H₁`, the gradient iterates
`tikhonovGradIter (lsGrad A b_δ) (lsGrad L x_bar) ρ (fun _ ↦ τ) x₀` converge in norm to
`opTikhonovMinimizer A L b_δ x_bar hcoerc hρ`. -/
theorem tendsto_tikhonovGradIter_opTikhonovMinimizer (A : H₁ →L[ℝ] H₂) (L : H₁ →L[ℝ] H₃)
    (b_δ : H₂) (x_bar : H₃) (hcoerc : IsJointlyCoercive A L) {ρ τ : ℝ} (hρ : 0 < ρ) (hτ : 0 < τ)
    (hτM : τ * (‖A‖ ^ 2 + ρ * ‖L‖ ^ 2) < 2) (x₀ : H₁) :
    Tendsto (tikhonovGradIter (lsGrad A b_δ) (lsGrad L x_bar) ρ (fun _ ↦ τ) x₀) atTop
      (nhds (opTikhonovMinimizer A L b_δ x_bar hcoerc hρ)) := by
  rcases hcoerc with ⟨c, hc, hle⟩
  obtain ⟨hq_nn, hq_lt, hsq⟩ :=
    norm_tikhonovGradIter_sub_opTikhonovMinimizer_sq_le A L b_δ x_bar ⟨c, hc, hle⟩ hc hle hρ hτ
      hτM x₀
  set x_star := opTikhonovMinimizer A L b_δ x_bar ⟨c, hc, hle⟩ hρ
  set q := max (1 - τ * (2 - τ * (‖A‖ ^ 2 + ρ * ‖L‖ ^ 2)) * (min 1 ρ * c)) 0
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hpow : Tendsto (fun k : ℕ ↦ q ^ k * ‖x₀ - x_star‖ ^ 2) atTop (nhds 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt).mul_const (‖x₀ - x_star‖ ^ 2)
  have hsq_tendsto :
      Tendsto
        (fun k : ℕ ↦
          ‖tikhonovGradIter (lsGrad A b_δ) (lsGrad L x_bar) ρ (fun _ ↦ τ) x₀ k - x_star‖ ^ 2)
        atTop (nhds 0) :=
    squeeze_zero (fun _ ↦ sq_nonneg _) hsq hpow
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsq_tendsto.sqrt

end OperatorTikhonovNormalAndFinDim

section FiniteDimKernelCriterion

variable {H₁ H₂ H₃ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
  [NormedAddCommGroup H₃] [InnerProductSpace ℝ H₃]

/-- **Finite-dimensional trivial-kernel-intersection criterion:** on a finite-dimensional real inner
product space `H₁`, `ker A ⊓ ker L = ⊥` if and only if `IsJointlyCoercive A L`. -/
theorem ker_inf_ker_eq_bot_iff_isJointlyCoercive (A : H₁ →L[ℝ] H₂) (L : H₁ →L[ℝ] H₃) :
    (LinearMap.ker (A : H₁ →ₗ[ℝ] H₂)) ⊓ (LinearMap.ker (L : H₁ →ₗ[ℝ] H₃)) = ⊥ ↔
      IsJointlyCoercive A L := by
  refine ⟨fun hbot ↦ ?_, ker_inf_ker_eq_bot_of_isJointlyCoercive⟩
  by_cases hnt : Nontrivial H₁
  · set q : H₁ → ℝ := fun w ↦ ‖A w‖ ^ 2 + ‖L w‖ ^ 2
    have hcont : Continuous q :=
      ((A.continuous.norm).pow 2).add ((L.continuous.norm).pow 2)
    have hcomp : IsCompact (Metric.sphere (0 : H₁) 1) := isCompact_sphere (0 : H₁) 1
    have hne : (Metric.sphere (0 : H₁) 1).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
    obtain ⟨w₀, hw₀_mem, hw₀_min⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
    have hw₀_norm : ‖w₀‖ = 1 := by simpa using hw₀_mem
    have hw₀_ne : w₀ ≠ 0 := fun h0 ↦ by simp [h0] at hw₀_norm
    have hq_pos : 0 < q w₀ := by
      by_contra! hle0
      have hq0 : q w₀ = 0 := le_antisymm hle0 (by dsimp only [q]; positivity)
      have hA0 : A w₀ = 0 := by
        refine norm_eq_zero.mp (sq_eq_zero_iff.mp ?_)
        dsimp only [q] at hq0; nlinarith [sq_nonneg ‖A w₀‖, sq_nonneg ‖L w₀‖]
      have hL0 : L w₀ = 0 := by
        refine norm_eq_zero.mp (sq_eq_zero_iff.mp ?_)
        dsimp only [q] at hq0; nlinarith [sq_nonneg ‖A w₀‖, sq_nonneg ‖L w₀‖]
      have hmem : w₀ ∈ (LinearMap.ker (A : H₁ →ₗ[ℝ] H₂)) ⊓ (LinearMap.ker (L : H₁ →ₗ[ℝ] H₃)) :=
        ⟨hA0, hL0⟩
      rw [hbot, Submodule.mem_bot] at hmem
      exact hw₀_ne hmem
    refine ⟨q w₀, hq_pos, fun u ↦ ?_⟩
    by_cases hu0 : u = 0
    · simp [hu0]
    · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      set v := ‖u‖⁻¹ • u
      have hv_mem : v ∈ Metric.sphere (0 : H₁) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le),
          inv_mul_cancel₀ hu_pos.ne']
      have hmin_v : q w₀ ≤ q v := hw₀_min hv_mem
      have hqv : q v = ‖u‖⁻¹ ^ 2 * (‖A u‖ ^ 2 + ‖L u‖ ^ 2) := by
        dsimp only [q, v]
        rw [map_smul, map_smul, norm_smul, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le)]
        ring
      rw [hqv] at hmin_v
      have hmul := mul_le_mul_of_nonneg_right hmin_v (sq_nonneg ‖u‖)
      have hcancel : ‖u‖⁻¹ ^ 2 * (‖A u‖ ^ 2 + ‖L u‖ ^ 2) * ‖u‖ ^ 2 = ‖A u‖ ^ 2 + ‖L u‖ ^ 2 := by
        field_simp [hu_pos.ne']
      linarith
  · rw [not_nontrivial_iff_subsingleton] at hnt
    exact ⟨1, zero_lt_one, fun u ↦ by rw [Subsingleton.elim u 0]; simp⟩

end FiniteDimKernelCriterion

end Papers.arxiv_2106_07795
