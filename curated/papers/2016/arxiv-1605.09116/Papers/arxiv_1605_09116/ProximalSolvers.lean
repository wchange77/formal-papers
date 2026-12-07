module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baoli Shi, Zhi-Feng Pang, and Jing Xu,
   "Image segmentation based on the hybrid total variation model and the K-means clustering
   strategy", arXiv:1605.09116 (v1), https://arxiv.org/abs/1605.09116. Original paper copyright
   (c) 2016 Baoli Shi, Zhi-Feng Pang, and Jing Xu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_1605_09116.FFTSolver
public import TauCeti.Analysis.Convex.Subdifferential
public import TauCeti.Order.Interval.Set.ProjIcc

/-!
# Isotropic Vector Shrinkage, Box Projection, Edge Indicator, and Stopping Rule

Formalization under standard Lean axioms of the closed-form isotropic Hilbert-space vector
shrinkage solver for Split Bregman subproblems `(3.15b)` and `(3.15c)` (Eqs. `(3.22a)`, `(3.22b)`),
the closed-form `[0, ι]` box projection solver for subproblem `(3.15d)` (Eq. `(3.23)`), their exact
convex subdifferential optimality certificates for Eqs. `(3.16b)`–`(3.16d)`, the smoothed-image edge
indicator weight, and the Stage 1 stopping criterion from Baoli Shi, Zhi-Feng Pang, and Jing Xu,
*Image segmentation based on the hybrid total variation model and the K-means clustering strategy*
(`arXiv:1605.09116v1`).

## Main declarations

- `Papers.arxiv_1605_09116.vectorShrinkage`, `Papers.arxiv_1605_09116.isMinOn_vectorShrinkage`,
  `Papers.arxiv_1605_09116.vectorShrinkage_unique`,
  `Papers.arxiv_1605_09116.shrinkageSubgrad`,
  `Papers.arxiv_1605_09116.mem_subdifferential_norm_shrinkageSubgrad`,
  `Papers.arxiv_1605_09116.shrinkageSubprobQ`,
  `Papers.arxiv_1605_09116.isMinOn_shrinkageSubprobQ`,
  `Papers.arxiv_1605_09116.shrinkageSubprobV`,
  `Papers.arxiv_1605_09116.isMinOn_shrinkageSubprobV`:
  isotropic vector shrinkage and subdifferential optimality (Eqs. `(3.22a)`, `(3.22b)`).
- `Papers.arxiv_1605_09116.boxClamp`, `Papers.arxiv_1605_09116.boxProject`,
  `Papers.arxiv_1605_09116.boxClamp_eq_projIcc`, `Papers.arxiv_1605_09116.isMinOn_boxProject`,
  `Papers.arxiv_1605_09116.boxProject_unique`, `Papers.arxiv_1605_09116.boxIndicatorGrid`,
  `Papers.arxiv_1605_09116.boxProjectSubgrad`,
  `Papers.arxiv_1605_09116.mem_subdifferential_boxIndicator_boxProjectSubgrad`: `[0, ι]` box
  projection and normal-cone subdifferential optimality (Eq. `(3.23)`).
- `Papers.arxiv_1605_09116.edgeIndicatorWeight`,
  `Papers.arxiv_1605_09116.algorithmStoppingPred`,
  `Papers.arxiv_1605_09116.exists_algorithmStopping_le_Kmax`,
  `Papers.arxiv_1605_09116.exists_algorithmStopping_of_tendsto_zero`,
  `Papers.arxiv_1605_09116.exists_nontrivial_subproblemSolvers_witness`: edge indicator weight,
  stopping criterion, and concrete solver witness.

## Source correspondence

Anchored to `arXiv:1605.09116v1`: Section 3.2 (Eqs. `(3.16)`, `(3.22a)`, `(3.22b)`, `(3.23)`,
lines 354–356 and 483–506) and Section 4 (Algorithm 4.1, lines 522–535).

## Formalization notes

None in this module (see `PeriodicOperators.lean` and `KMeansThresholding.lean`).
-/

public section

namespace Papers.arxiv_1605_09116

open scoped BigOperators InnerProductSpace Matrix

section VectorShrinkageSubproblems

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Isotropic Hilbert-space vector shrinkage operator `(max (‖w‖ - τ) 0 / ‖w‖) • w`. -/
noncomputable def vectorShrinkage (τ : ℝ) (w : H) : H := (max (‖w‖ - τ) 0 / ‖w‖) • w

lemma vectorShrinkage_def (τ : ℝ) :
    vectorShrinkage (H := H) τ = fun w ↦ (max (‖w‖ - τ) 0 / ‖w‖) • w := by rfl

@[grind =] lemma vectorShrinkage_apply (τ : ℝ) (w : H) :
    vectorShrinkage τ w = (max (‖w‖ - τ) 0 / ‖w‖) • w := by rfl

@[simp] theorem vectorShrinkage_zero (τ : ℝ) : vectorShrinkage τ (0 : H) = 0 := by
  simp [vectorShrinkage_apply]

@[simp] theorem vectorShrinkage_zero_thresh (w : H) : vectorShrinkage 0 w = w := by
  by_cases hw : w = 0
  · simp [hw]
  · have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    rw [vectorShrinkage_apply, sub_zero, max_eq_left hpos.le, div_self hpos.ne', one_smul]

/-- Piecewise form of `vectorShrinkage`: zero inside radius `τ`, radial scaling outside. -/
theorem vectorShrinkage_eq_ite {τ : ℝ} (hτ : 0 ≤ τ) (w : H) :
    vectorShrinkage τ w = if ‖w‖ ≤ τ then 0 else (1 - τ / ‖w‖) • w := by
  rw [vectorShrinkage_apply]; split_ifs with hle
  · rw [max_eq_right (sub_nonpos.mpr hle), zero_div, zero_smul]
  · push Not at hle
    rw [max_eq_left (sub_nonneg.mpr hle.le), sub_div, div_self (lt_of_le_of_lt hτ hle).ne']

/-- Norm of `vectorShrinkage τ w` for `0 ≤ τ`. -/
theorem norm_vectorShrinkage {τ : ℝ} (hτ : 0 ≤ τ) (w : H) :
    ‖vectorShrinkage τ w‖ = max (‖w‖ - τ) 0 := by
  rw [vectorShrinkage_eq_ite hτ]; split_ifs with hle
  · rw [norm_zero, max_eq_right (sub_nonpos.mpr hle)]
  · push Not at hle; have hw_pos : 0 < ‖w‖ := lt_of_le_of_lt hτ hle
    have hpos : 0 ≤ 1 - τ / ‖w‖ := sub_nonneg.mpr ((div_le_one hw_pos).mpr hle.le)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hpos, max_eq_left (sub_nonneg.mpr hle.le)]
    field_simp [hw_pos.ne']

private lemma inner_shrinkage_residual_le {ξ a : ℝ} (hξ : 0 < ξ) (ha : 0 ≤ a) (ϖ ϱ : H) :
    let ϱStar := vectorShrinkage (a / ξ) ϖ
    ⟪ξ • (ϖ - ϱStar), ϱ - ϱStar⟫_ℝ ≤ a * ‖ϱ‖ - a * ‖ϱStar‖ := by
  intro ϱStar
  have hτ : 0 ≤ a / ξ := div_nonneg ha hξ.le
  have hite := vectorShrinkage_eq_ite hτ ϖ; change ϱStar = _ at hite; split_ifs at hite with hle
  · rw [hite, sub_zero, sub_zero, norm_zero, mul_zero, sub_zero]
    have hcs := real_inner_le_norm (ξ • ϖ) ϱ
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hξ] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_right (mul_comm ‖ϖ‖ ξ ▸ (le_div_iff₀ hξ).mp hle)
      (norm_nonneg ϱ))
  · push Not at hle; have hw_pos : 0 < ‖ϖ‖ := lt_of_le_of_lt hτ hle
    have hdiff : ξ • (ϖ - ϱStar) = (a / ‖ϖ‖) • ϖ := by
      rw [hite, show ϖ - (1 - (a / ξ) / ‖ϖ‖) • ϖ = ((a / ξ) / ‖ϖ‖) • ϖ by
        rw [sub_smul, one_smul, sub_sub_cancel], smul_smul]; congr 1; field_simp [hξ.ne']
    have hinner_star : ⟪(a / ‖ϖ‖) • ϖ, ϱStar⟫_ℝ = a * ‖ϱStar‖ := by
      rw [hite, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
        norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr ((div_le_one hw_pos).mpr hle.le))]; field_simp [hw_pos.ne']
    have hcs := real_inner_le_norm ((a / ‖ϖ‖) • ϖ) ϱ
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg ha hw_pos.le),
      div_mul_cancel₀ a hw_pos.ne'] at hcs
    rw [hdiff, inner_sub_right, hinner_star]; linarith

/-- Exact `(ξ / 2)`-strong convexity bound around `vectorShrinkage (a / ξ) ϖ`. -/
theorem vectorShrinkage_strongConvex_bound {ξ a : ℝ} (hξ : 0 < ξ) (ha : 0 ≤ a) (ϖ ϱ : H) :
    let ϱStar := vectorShrinkage (a / ξ) ϖ
    (ξ / 2) * ‖ϱStar - ϖ‖ ^ 2 + a * ‖ϱStar‖ + (ξ / 2) * ‖ϱ - ϱStar‖ ^ 2 ≤
      (ξ / 2) * ‖ϱ - ϖ‖ ^ 2 + a * ‖ϱ‖ := by
  intro ϱStar
  have hexp : (ξ / 2) * ‖ϱ - ϖ‖ ^ 2 =
      (ξ / 2) * ‖ϱ - ϱStar‖ ^ 2 + ξ * ⟪ϱ - ϱStar, ϱStar - ϖ⟫_ℝ + (ξ / 2) * ‖ϱStar - ϖ‖ ^ 2 := by
    rw [show ϱ - ϖ = (ϱ - ϱStar) + (ϱStar - ϖ) by abel, norm_add_sq_real]; ring
  have hsub := inner_shrinkage_residual_le hξ ha ϖ ϱ; dsimp only at hsub
  rw [real_inner_smul_left, real_inner_comm, show ϖ - ϱStar = -(ϱStar - ϖ) by abel,
    inner_neg_right] at hsub
  linarith

/-- Global optimality of `vectorShrinkage (a / ξ) ϖ` for `ϱ ↦ (ξ / 2) * ‖ϱ - ϖ‖ ^ 2 + a * ‖ϱ‖`. -/
theorem isMinOn_vectorShrinkage {ξ a : ℝ} (hξ : 0 < ξ) (ha : 0 ≤ a) (ϖ : H) :
    IsMinOn (fun ϱ : H ↦ (ξ / 2) * ‖ϱ - ϖ‖ ^ 2 + a * ‖ϱ‖) Set.univ (vectorShrinkage (a / ξ) ϖ) :=
  fun ϱ _ ↦ by
  change (ξ / 2) * ‖vectorShrinkage (a / ξ) ϖ - ϖ‖ ^ 2 + a * ‖vectorShrinkage (a / ξ) ϖ‖ ≤
    (ξ / 2) * ‖ϱ - ϖ‖ ^ 2 + a * ‖ϱ‖
  have h := vectorShrinkage_strongConvex_bound hξ ha ϖ ϱ; dsimp only at h
  linarith [show 0 ≤ (ξ / 2) * ‖ϱ - vectorShrinkage (a / ξ) ϖ‖ ^ 2 by positivity]

/-- Strict uniqueness of `vectorShrinkage (a / ξ) ϖ` as the global minimizer. -/
theorem vectorShrinkage_unique {ξ a : ℝ} (hξ : 0 < ξ) (ha : 0 ≤ a) (ϖ ϱ : H) :
    (ξ / 2) * ‖ϱ - ϖ‖ ^ 2 + a * ‖ϱ‖ ≤
      (ξ / 2) * ‖vectorShrinkage (a / ξ) ϖ - ϖ‖ ^ 2 + a * ‖vectorShrinkage (a / ξ) ϖ‖ ↔
      ϱ = vectorShrinkage (a / ξ) ϖ := by
  refine ⟨fun hle ↦ ?_, fun h ↦ h ▸ le_rfl⟩
  have hbound := vectorShrinkage_strongConvex_bound hξ ha ϖ ϱ; dsimp only at hbound
  have hle0 : (ξ / 2) * ‖ϱ - vectorShrinkage (a / ξ) ϖ‖ ^ 2 ≤ 0 := by linarith
  have hsq0 : ‖ϱ - vectorShrinkage (a / ξ) ϖ‖ ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))

/-- Canonical subgradient `r ∈ ∂‖·‖(vectorShrinkage (a / ξ) ϖ)` certifying the first-order
optimality equations `(3.16b)` and `(3.16c)` for all `0 ≤ a` and `0 < ξ`. -/
noncomputable def shrinkageSubgrad (ξ a : ℝ) (ϖ : H) : H :=
  if a = 0 then (if ‖ϖ‖ = 0 then 0 else ‖ϖ‖⁻¹ • ϖ)
  else (ξ / a) • (ϖ - vectorShrinkage (a / ξ) ϖ)

/-- First-order optimality identity `a • r + ξ • (ϱ* - ϖ) = 0` for `shrinkageSubgrad`. -/
theorem smul_shrinkageSubgrad_add_eq_zero {ξ : ℝ} (a : ℝ) (ϖ : H) :
    a • shrinkageSubgrad ξ a ϖ + ξ • (vectorShrinkage (a / ξ) ϖ - ϖ) = 0 := by
  by_cases ha : a = 0
  · subst ha; simp [shrinkageSubgrad]
  · simp only [shrinkageSubgrad, ha, ↓reduceIte, smul_smul, mul_div_cancel₀ _ ha]
    rw [← smul_add, sub_add_sub_cancel', sub_self, smul_zero]

/-- Membership `shrinkageSubgrad ξ a ϖ ∈ ∂‖·‖(vectorShrinkage (a / ξ) ϖ)` in
`TauCeti.subdifferential` for all `0 < ξ` and `0 ≤ a`. -/
theorem mem_subdifferential_norm_shrinkageSubgrad {ξ a : ℝ} (hξ : 0 < ξ) (ha : 0 ≤ a) (ϖ : H) :
    shrinkageSubgrad ξ a ϖ ∈
      TauCeti.subdifferential (innerₗ H) (fun u : H ↦ (‖u‖ : EReal))
        (vectorShrinkage (a / ξ) ϖ) := by
  rw [TauCeti.mem_subdifferential_coe_iff]
  intro u
  change ‖vectorShrinkage (a / ξ) ϖ‖ + ⟪u - vectorShrinkage (a / ξ) ϖ, shrinkageSubgrad ξ a ϖ⟫_ℝ ≤
    ‖u‖
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp only [zero_div, vectorShrinkage_zero_thresh, shrinkageSubgrad, ↓reduceIte]
    split_ifs with hw0
    · rw [norm_eq_zero.mp hw0, norm_zero, inner_zero_right, add_zero]; exact norm_nonneg u
    · have hw_pos : 0 < ‖ϖ‖ := lt_of_le_of_ne (norm_nonneg ϖ) (Ne.symm hw0)
      rw [inner_sub_left, real_inner_smul_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, sq, inv_mul_cancel_left₀ hw0]
      have hcs := real_inner_le_norm u ϖ
      have hle : ‖ϖ‖⁻¹ * ⟪u, ϖ⟫_ℝ ≤ ‖u‖ := by
        rw [inv_mul_eq_div, div_le_iff₀ hw_pos]; exact hcs
      linarith
  · simp only [shrinkageSubgrad, ha_pos.ne', ↓reduceIte]
    have hsub := inner_shrinkage_residual_le hξ ha ϖ u; dsimp only at hsub
    rw [real_inner_comm, real_inner_smul_left]
    rw [real_inner_smul_left] at hsub
    have hdiv : (ξ / a) * ⟪ϖ - vectorShrinkage (a / ξ) ϖ, u - vectorShrinkage (a / ξ) ϖ⟫_ℝ ≤
        ‖u‖ - ‖vectorShrinkage (a / ξ) ϖ‖ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ ha_pos]; linarith
    linarith

private lemma isMinOn_separable_vectorShrinkage {κ : Type*} [Fintype κ] {μ : ℝ} (hμ : 0 < μ)
    {w : κ → ℝ} (hw : ∀ x, 0 ≤ w x) (target : κ → H) :
    let obj := fun u : κ → H ↦ ∑ x : κ, (w x * ‖u x‖ + (μ / 2) * ‖target x - u x‖ ^ 2)
    let uStar := fun x : κ ↦ vectorShrinkage (w x / μ) (target x)
    IsMinOn obj Set.univ uStar ∧ ∀ u, obj u ≤ obj uStar ↔ u = uStar := by
  intro obj uStar; have hpt : ∀ x : κ, ∀ ux : H,
      (w x * ‖uStar x‖ + (μ / 2) * ‖target x - uStar x‖ ^ 2) + (μ / 2) * ‖ux - uStar x‖ ^ 2 ≤
        w x * ‖ux‖ + (μ / 2) * ‖target x - ux‖ ^ 2 := fun x ux ↦ by
    have hb := vectorShrinkage_strongConvex_bound hμ (hw x) (target x) ux; dsimp only at hb
    rw [norm_sub_rev (target x) (uStar x), norm_sub_rev (target x) ux]
    simpa [uStar, add_comm] using hb
  refine ⟨fun u _ ↦ Finset.sum_le_sum fun x _ ↦ ?_, fun u ↦ ⟨fun hle ↦ ?_, fun h ↦ h ▸ le_rfl⟩⟩
  · have := hpt x (u x); have hnn : 0 ≤ (μ / 2) * ‖u x - uStar x‖ ^ 2 := by positivity
    linarith
  · have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) ↦ hpt x (u x)
    rw [Finset.sum_add_distrib] at hsum; have hobj : obj u ≤ obj uStar := hle
    have heq0 : ∑ x : κ, (μ / 2) * ‖u x - uStar x‖ ^ 2 = 0 :=
      le_antisymm (by linarith) (Finset.sum_nonneg fun _ _ ↦ by positivity)
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ by positivity).mp heq0
    funext x; have hx := hall x (Finset.mem_univ x)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith)))

/-- Pixel-wise closed-form solver for the second-order auxiliary subproblem
`(3.15b)` / `(3.22a)`. -/
noncomputable def shrinkageSubprobQ {κ : Type*} (lam μ₁ : ℝ) (ω : κ → ℝ)
    (hBar : κ → EuclideanSpace ℝ (Fin 4)) (x : κ) : EuclideanSpace ℝ (Fin 4) :=
  vectorShrinkage (lam * (1 - ω x) / μ₁) (hBar x)

@[simp, grind =] lemma shrinkageSubprobQ_apply {κ : Type*} (lam μ₁ : ℝ) (ω : κ → ℝ)
    (hBar : κ → EuclideanSpace ℝ (Fin 4)) (x : κ) :
    shrinkageSubprobQ lam μ₁ ω hBar x = vectorShrinkage (lam * (1 - ω x) / μ₁) (hBar x) := by rfl

/-- Exact global optimality and uniqueness of `shrinkageSubprobQ` for subproblem `(3.15b)`. -/
theorem isMinOn_shrinkageSubprobQ {κ : Type*} [Fintype κ] {lam μ₁ : ℝ} (hlam : 0 ≤ lam)
    (hμ₁ : 0 < μ₁) {ω : κ → ℝ} (hω : ∀ x, ω x ≤ 1) (hBar : κ → EuclideanSpace ℝ (Fin 4)) :
    let obj := fun q : κ → EuclideanSpace ℝ (Fin 4) ↦
      ∑ x : κ, (lam * (1 - ω x) * ‖q x‖ + (μ₁ / 2) * ‖hBar x - q x‖ ^ 2)
    let qStar := shrinkageSubprobQ lam μ₁ ω hBar
    IsMinOn obj Set.univ qStar ∧ ∀ q, obj q ≤ obj qStar ↔ q = qStar :=
  isMinOn_separable_vectorShrinkage hμ₁ (fun x ↦ mul_nonneg hlam (sub_nonneg.mpr (hω x))) hBar

/-- Pixel-wise closed-form solver for the first-order auxiliary subproblem `(3.15c)` / `(3.22b)`. -/
noncomputable def shrinkageSubprobV {κ : Type*} (γ μ₂ : ℝ) (ω : κ → ℝ)
    (imField : κ → EuclideanSpace ℝ (Fin 2)) (x : κ) : EuclideanSpace ℝ (Fin 2) :=
  vectorShrinkage (γ * ω x / μ₂) (imField x)

@[simp, grind =] lemma shrinkageSubprobV_apply {κ : Type*} (γ μ₂ : ℝ) (ω : κ → ℝ)
    (imField : κ → EuclideanSpace ℝ (Fin 2)) (x : κ) :
    shrinkageSubprobV γ μ₂ ω imField x = vectorShrinkage (γ * ω x / μ₂) (imField x) := by rfl

/-- Exact global optimality and uniqueness of `shrinkageSubprobV` for subproblem `(3.15c)`. -/
theorem isMinOn_shrinkageSubprobV {κ : Type*} [Fintype κ] {γ μ₂ : ℝ} (hγ : 0 ≤ γ)
    (hμ₂ : 0 < μ₂) {ω : κ → ℝ} (hω : ∀ x, 0 ≤ ω x) (imField : κ → EuclideanSpace ℝ (Fin 2)) :
    let obj := fun v : κ → EuclideanSpace ℝ (Fin 2) ↦
      ∑ x : κ, (γ * ω x * ‖v x‖ + (μ₂ / 2) * ‖imField x - v x‖ ^ 2)
    let vStar := shrinkageSubprobV γ μ₂ ω imField
    IsMinOn obj Set.univ vStar ∧ ∀ v, obj v ≤ obj vStar ↔ v = vStar :=
  isMinOn_separable_vectorShrinkage hμ₂ (fun x ↦ mul_nonneg hγ (hω x)) imField

end VectorShrinkageSubproblems

section BoxProjectionSubproblem

/-- Scalar clamping map `boxClamp ι x = max (min x ι) 0` projecting `ℝ` onto `[0, ι]`. -/
def boxClamp (ι x : ℝ) : ℝ := max (min x ι) 0

lemma boxClamp_def (ι : ℝ) : boxClamp ι = fun x ↦ max (min x ι) 0 := by rfl

@[grind =] lemma boxClamp_apply (ι x : ℝ) : boxClamp ι x = max (min x ι) 0 := by rfl

/-- Pixel-wise box projection `boxProject ι u p = max (min (u p) ι) 0`. -/
def boxProject {κ : Type*} (ι : ℝ) (u : κ → ℝ) (p : κ) : ℝ := boxClamp ι (u p)

lemma boxProject_def {κ : Type*} (ι : ℝ) (u : κ → ℝ) :
    boxProject ι u = fun p ↦ boxClamp ι (u p) := by rfl

@[simp, grind =] lemma boxProject_apply {κ : Type*} (ι : ℝ) (u : κ → ℝ) (p : κ) :
    boxProject ι u p = boxClamp ι (u p) := by rfl

/-- Agreement of `boxClamp ι` with Mathlib/TauCeti's canonical `Set.projIcc 0 ι hι`. -/
theorem boxClamp_eq_projIcc {ι : ℝ} (hι : 0 ≤ ι) (x : ℝ) :
    boxClamp ι x = (Set.projIcc 0 ι hι x : ℝ) := by
  rw [boxClamp_apply, Set.coe_projIcc, max_comm, min_comm]

/-- Range membership `boxClamp ι x ∈ Set.Icc 0 ι` for `0 ≤ ι`. -/
theorem boxClamp_mem_Icc {ι : ℝ} (hι : 0 ≤ ι) (x : ℝ) : boxClamp ι x ∈ Set.Icc 0 ι := by
  rw [boxClamp_eq_projIcc hι]; exact (Set.projIcc 0 ι hι x).2

/-- Pixel-wise range membership `boxProject ι u p ∈ Set.Icc 0 ι` for `0 ≤ ι`. -/
theorem boxProject_mem_Icc {κ : Type*} {ι : ℝ} (hι : 0 ≤ ι) (u : κ → ℝ) (p : κ) :
    boxProject ι u p ∈ Set.Icc 0 ι := boxClamp_mem_Icc hι (u p)

@[simp] theorem boxClamp_of_mem_Icc {ι x : ℝ} (hx : x ∈ Set.Icc 0 ι) : boxClamp ι x = x := by
  have hι : 0 ≤ ι := hx.1.trans hx.2; rw [boxClamp_eq_projIcc hι, Set.projIcc_of_mem hι hx]

private lemma abs_min_sub_min_right (x y c : ℝ) : |min x c - min y c| ≤ |x - y| := by
  rcases le_total x c with hx | hx <;> rcases le_total y c with hy | hy
  · simp [min_eq_left hx, min_eq_left hy]
  · rw [min_eq_left hx, min_eq_right hy, abs_le]
    exact ⟨by linarith [neg_abs_le (x - y)], by linarith [abs_nonneg (x - y)]⟩
  · rw [min_eq_right hx, min_eq_left hy, abs_le]
    exact ⟨by linarith [abs_nonneg (x - y)], by linarith [le_abs_self (x - y)]⟩
  · simp [min_eq_right hx, min_eq_right hy]

/-- Scalar 1-Lipschitz nonexpansiveness of `boxClamp ι`. -/
theorem abs_boxClamp_sub_le (ι x y : ℝ) : |boxClamp ι x - boxClamp ι y| ≤ |x - y| := by
  have hmax : ∀ a b : ℝ, |max a 0 - max b 0| ≤ |a - b| := fun a b ↦ by
    have h := abs_min_sub_min_right (-a) (-b) (-0)
    rwa [min_neg_neg, min_neg_neg, show -max a 0 - -max b 0 = -(max a 0 - max b 0) by
      ring, abs_neg, show -a - -b = -(a - b) by ring, abs_neg] at h
  rw [boxClamp_apply, boxClamp_apply]; exact (hmax _ _).trans (abs_min_sub_min_right x y ι)

/-- Discrete `ℓ²` nonexpansiveness of pixel-wise box projection `boxProject ι`. -/
theorem sum_sq_boxProject_sub_le {κ : Type*} [Fintype κ] (ι : ℝ) (u v : κ → ℝ) :
    ∑ p : κ, (boxProject ι u p - boxProject ι v p) ^ 2 ≤ ∑ p : κ, (u p - v p) ^ 2 :=
  Finset.sum_le_sum fun p _ ↦ by
    rw [← sq_abs (boxProject ι u p - boxProject ι v p), ← sq_abs (u p - v p)]
    exact sq_le_sq.mpr (by simpa [abs_abs] using abs_boxClamp_sub_le ι (u p) (v p))

private lemma boxClamp_normal_cone_nonneg {ι u z : ℝ} (hι : 0 ≤ ι) (hz : z ∈ Set.Icc 0 ι) :
    0 ≤ (u - boxClamp ι u) * (boxClamp ι u - z) := by
  set c := boxClamp ι u
  rcases lt_or_ge u 0 with hu0 | hu0
  · rw [show c = 0 by dsimp [c]; rw [boxClamp_eq_projIcc hι, Set.projIcc_of_le_left hι hu0.le]]
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith [hz.1])
  · rcases le_or_gt u ι with huι | huι
    · rw [show c = u from boxClamp_of_mem_Icc ⟨hu0, huι⟩, sub_self, zero_mul]
    · rw [show c = ι by dsimp [c]; rw [boxClamp_eq_projIcc hι, Set.projIcc_of_right_le hι huι.le]]
      exact mul_nonneg (by linarith) (by linarith [hz.2])

private lemma sq_sub_boxClamp_add_le {ι u z : ℝ} (hι : 0 ≤ ι) (hz : z ∈ Set.Icc 0 ι) :
    (u - boxClamp ι u) ^ 2 + (boxClamp ι u - z) ^ 2 ≤ (u - z) ^ 2 := by
  have hprod := boxClamp_normal_cone_nonneg hι hz (u := u)
  linarith [show (u - z) ^ 2 =
    (u - boxClamp ι u) ^ 2 + 2 * ((u - boxClamp ι u) * (boxClamp ι u - z)) +
      (boxClamp ι u - z) ^ 2 by ring]

/-- Bilinear `ℓ²` dot-product pairing `(u, v) ↦ dotProduct u v` on a finite grid `κ → ℝ`. -/
def gridDotPairing (κ : Type*) [Fintype κ] : (κ → ℝ) →ₗ[ℝ] (κ → ℝ) →ₗ[ℝ] ℝ where
  toFun u :=
    { toFun := fun v ↦ dotProduct u v
      map_add' := fun v₁ v₂ ↦ dotProduct_add u v₁ v₂
      map_smul' := fun c v ↦ by simp [dotProduct_smul] }
  map_add' u₁ u₂ := by ext v; exact add_dotProduct u₁ u₂ v
  map_smul' c u := by ext v; simp [smul_dotProduct]

@[simp, grind =] lemma gridDotPairing_apply {κ : Type*} [Fintype κ] (u v : κ → ℝ) :
    gridDotPairing κ u v = dotProduct u v := by rfl

/-- Extended-real box indicator `δ_{[0, ι]^κ}(z)` (Eq. `(3.10)`) on a discrete grid `κ → ℝ`. -/
noncomputable def boxIndicatorGrid {κ : Type*} (ι : ℝ) (z : κ → ℝ) : EReal :=
  by classical exact if ∀ p : κ, z p ∈ Set.Icc 0 ι then 0 else ⊤

lemma boxIndicatorGrid_of_mem {κ : Type*} {ι : ℝ} {z : κ → ℝ} (hz : ∀ p, z p ∈ Set.Icc 0 ι) :
    boxIndicatorGrid ι z = 0 := by
  classical simp [boxIndicatorGrid, hz]

lemma boxIndicatorGrid_of_not_mem {κ : Type*} {ι : ℝ} {z : κ → ℝ} (hz : ¬ ∀ p, z p ∈ Set.Icc 0 ι) :
    boxIndicatorGrid ι z = ⊤ := by
  classical simp only [boxIndicatorGrid, hz, ↓reduceIte]

/-- Normal-cone subgradient `ϖ = μ₃ • (u - boxProject ι u)` certifying Eq. `(3.16d)`. -/
def boxProjectSubgrad {κ : Type*} (ι μ₃ : ℝ) (u : κ → ℝ) : κ → ℝ :=
  μ₃ • (u - boxProject ι u)

/-- First-order optimality identity `ϖ + μ₃ • (boxProject ι (d + g) - d - g) = 0` for
Eq. `(3.16d)`. -/
theorem boxProjectSubgrad_add_eq_zero {κ : Type*} (ι μ₃ : ℝ) (d g : κ → ℝ) :
    boxProjectSubgrad ι μ₃ (d + g) + μ₃ • (boxProject ι (d + g) - d - g) = 0 := by
  ext p; simp only [boxProjectSubgrad, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Pi.zero_apply]; ring

/-- Membership `boxProjectSubgrad ι μ₃ u ∈ ∂ δ_{[0, ι]^κ}(boxProject ι u)` in
`TauCeti.subdifferential` for `0 ≤ ι` and `0 ≤ μ₃`. -/
theorem mem_subdifferential_boxIndicator_boxProjectSubgrad {κ : Type*} [Fintype κ] {ι μ₃ : ℝ}
    (hι : 0 ≤ ι) (hμ₃ : 0 ≤ μ₃) (u : κ → ℝ) :
    boxProjectSubgrad ι μ₃ u ∈
      TauCeti.subdifferential (gridDotPairing κ) (boxIndicatorGrid ι) (boxProject ι u) := by
  rw [TauCeti.mem_subdifferential_iff]
  have hmem : ∀ p : κ, boxProject ι u p ∈ Set.Icc 0 ι := boxProject_mem_Icc hι u
  rw [boxIndicatorGrid_of_mem hmem]
  refine ⟨EReal.coe_ne_bot 0, EReal.coe_ne_top 0, fun z ↦ ?_⟩
  by_cases hz : ∀ p : κ, z p ∈ Set.Icc 0 ι
  · rw [boxIndicatorGrid_of_mem hz, zero_add, EReal.coe_nonpos, gridDotPairing_apply,
      dotProduct]
    refine Finset.sum_nonpos fun p _ ↦ ?_
    have hpt := boxClamp_normal_cone_nonneg hι (hz p) (u := u p)
    simp only [Pi.sub_apply, boxProjectSubgrad, Pi.smul_apply, smul_eq_mul, boxProject_apply]
    nlinarith
  · rw [boxIndicatorGrid_of_not_mem hz]; exact le_top

/-- Extended-real objective `δ_{[0, ι]^κ}(z) + (μ₃ / 2) ∑_p (d_p + g_p - z_p)²` of
Eq. `(3.15d)`. -/
noncomputable def boxSubprobObj {κ : Type*} [Fintype κ] (ι μ₃ : ℝ) (d g z : κ → ℝ) : EReal :=
  boxIndicatorGrid ι z + (((μ₃ / 2) * ∑ p : κ, (d p + g p - z p) ^ 2 : ℝ) : EReal)

private lemma boxSubprobObj_of_mem {κ : Type*} [Fintype κ] {ι : ℝ} (μ₃ : ℝ) (d g z : κ → ℝ)
    (hz : ∀ p, z p ∈ Set.Icc 0 ι) :
    boxSubprobObj ι μ₃ d g z = (((μ₃ / 2) * ∑ p : κ, (d p + g p - z p) ^ 2 : ℝ) : EReal) := by
  unfold boxSubprobObj; rw [boxIndicatorGrid_of_mem hz, zero_add]

private lemma boxSubprobObj_of_not_mem {κ : Type*} [Fintype κ] {ι : ℝ} (μ₃ : ℝ) (d g z : κ → ℝ)
    (hz : ¬ ∀ p, z p ∈ Set.Icc 0 ι) : boxSubprobObj ι μ₃ d g z = ⊤ := by
  unfold boxSubprobObj; rw [boxIndicatorGrid_of_not_mem hz, EReal.top_add_coe]

/-- Global optimality of `boxProject ι (d + g)` for the constrained subproblem Eq. `(3.15d)`. -/
theorem isMinOn_boxProject {κ : Type*} [Fintype κ] {ι μ₃ : ℝ} (hι : 0 ≤ ι) (hμ₃ : 0 < μ₃)
    (d g : κ → ℝ) : IsMinOn (boxSubprobObj ι μ₃ d g) Set.univ (boxProject ι (d + g)) := by
  intro z _; change boxSubprobObj ι μ₃ d g (boxProject ι (d + g)) ≤ boxSubprobObj ι μ₃ d g z
  rw [boxSubprobObj_of_mem μ₃ d g _ (fun p ↦ boxProject_mem_Icc hι (d + g) p)]
  by_cases hz : ∀ p : κ, z p ∈ Set.Icc 0 ι
  · rw [boxSubprobObj_of_mem μ₃ d g z hz, EReal.coe_le_coe_iff]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ ?_) (by positivity)
    have hpt := sq_sub_boxClamp_add_le hι (hz p) (u := d p + g p)
    have hnn : 0 ≤ (boxClamp ι (d p + g p) - z p) ^ 2 := sq_nonneg _
    simp only [boxProject_apply, Pi.add_apply]; linarith
  · rw [boxSubprobObj_of_not_mem μ₃ d g z hz]; exact le_top

/-- Strict uniqueness of `boxProject ι (d + g)` as the global minimizer of subproblem
Eq. `(3.15d)`. -/
theorem boxProject_unique {κ : Type*} [Fintype κ] {ι μ₃ : ℝ} (hι : 0 ≤ ι) (hμ₃ : 0 < μ₃)
    (d g z : κ → ℝ) : boxSubprobObj ι μ₃ d g z ≤ boxSubprobObj ι μ₃ d g (boxProject ι (d + g)) ↔
      z = boxProject ι (d + g) := by
  refine ⟨fun hle ↦ ?_, fun h ↦ h ▸ le_rfl⟩
  rw [boxSubprobObj_of_mem μ₃ d g _ (fun p ↦ boxProject_mem_Icc hι (d + g) p)] at hle
  by_cases hz : ∀ p : κ, z p ∈ Set.Icc 0 ι
  · rw [boxSubprobObj_of_mem μ₃ d g z hz, EReal.coe_le_coe_iff] at hle
    have hsum := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) ↦
      sq_sub_boxClamp_add_le hι (hz p) (u := d p + g p)
    rw [Finset.sum_add_distrib] at hsum; have hle' : ∑ p : κ, (d p + g p - z p) ^ 2 ≤
        ∑ p : κ, (d p + g p - boxClamp ι (d p + g p)) ^ 2 := by
      have : (μ₃ / 2) * ∑ p : κ, (d p + g p - z p) ^ 2 ≤
          (μ₃ / 2) * ∑ p : κ, (d p + g p - boxClamp ι (d p + g p)) ^ 2 := by
        simpa [Pi.add_apply, boxProject_apply] using hle
      nlinarith
    have hdiff0 : ∑ p : κ, (boxClamp ι (d p + g p) - z p) ^ 2 = 0 :=
      le_antisymm (by linarith) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun p _ ↦ sq_nonneg _).mp hdiff0
    ext p; exact (sub_eq_zero.mp (sq_eq_zero_iff.mp (hall p (Finset.mem_univ p)))).symm
  · rw [boxSubprobObj_of_not_mem μ₃ d g z hz] at hle
    exact absurd (top_le_iff.mp hle) (EReal.coe_ne_top _)

end BoxProjectionSubproblem

section EdgeIndicatorAndStopping

/-- Edge indicator weight `ω(x) = 1 / (1 + ς * gradNormSq x)` from `‖∇ f_σ(x)‖₂²`. -/
noncomputable def edgeIndicatorWeight {κ : Type*} (ς : ℝ) (gradNormSq : κ → ℝ) (x : κ) : ℝ :=
  1 / (1 + ς * gradNormSq x)

lemma edgeIndicatorWeight_def {κ : Type*} (ς : ℝ) (gradNormSq : κ → ℝ) :
    edgeIndicatorWeight ς gradNormSq = fun x ↦ 1 / (1 + ς * gradNormSq x) := by rfl

@[simp, grind =] lemma edgeIndicatorWeight_apply {κ : Type*} (ς : ℝ) (gradNormSq : κ → ℝ) (x : κ) :
    edgeIndicatorWeight ς gradNormSq x = 1 / (1 + ς * gradNormSq x) := by rfl

/-- Strict positivity of `edgeIndicatorWeight ς gradNormSq x` for `0 ≤ ς` and `0 ≤ gradNormSq x`. -/
theorem edgeIndicatorWeight_pos {κ : Type*} {ς : ℝ} (hς : 0 ≤ ς) {gradNormSq : κ → ℝ} {x : κ}
    (hg : 0 ≤ gradNormSq x) : 0 < edgeIndicatorWeight ς gradNormSq x := by
  rw [edgeIndicatorWeight_apply]; exact div_pos one_pos (by linarith [mul_nonneg hς hg])

/-- Upper bound `edgeIndicatorWeight ς gradNormSq x ≤ 1` for `0 ≤ ς` and `0 ≤ gradNormSq x`. -/
theorem edgeIndicatorWeight_le_one {κ : Type*} {ς : ℝ} (hς : 0 ≤ ς) {gradNormSq : κ → ℝ} {x : κ}
    (hg : 0 ≤ gradNormSq x) : edgeIndicatorWeight ς gradNormSq x ≤ 1 := by
  rw [edgeIndicatorWeight_apply]
  exact div_le_one_of_le₀ (by linarith [mul_nonneg hς hg]) (by linarith [mul_nonneg hς hg])

/-- Strict bound `edgeIndicatorWeight ς gradNormSq x < 1` when `0 < ς` and `0 < gradNormSq x`. -/
theorem edgeIndicatorWeight_lt_one {κ : Type*} {ς : ℝ} (hς : 0 < ς) {gradNormSq : κ → ℝ} {x : κ}
    (hg : 0 < gradNormSq x) : edgeIndicatorWeight ς gradNormSq x < 1 := by
  rw [edgeIndicatorWeight_apply, div_lt_one (by nlinarith)]; nlinarith

/-- Antitone dependence of `edgeIndicatorWeight` on the squared gradient norm. -/
theorem edgeIndicatorWeight_le_edgeIndicatorWeight {κ : Type*} {ς : ℝ} (hς : 0 ≤ ς)
    {g₁ g₂ : κ → ℝ} {x : κ} (hg₁ : 0 ≤ g₁ x) (hle : g₁ x ≤ g₂ x) :
    edgeIndicatorWeight ς g₂ x ≤ edgeIndicatorWeight ς g₁ x := by
  rw [edgeIndicatorWeight_apply, edgeIndicatorWeight_apply]
  exact one_div_le_one_div_of_le (by linarith [mul_nonneg hς hg₁])
    (by linarith [mul_le_mul_of_nonneg_left hle hς])

/-- In flat regions (`gradNormSq x = 0`), `edgeIndicatorWeight` equals `1`. -/
theorem edgeIndicatorWeight_of_eq_zero {κ : Type*} (ς : ℝ) {gradNormSq : κ → ℝ} {x : κ}
    (hx : gradNormSq x = 0) : edgeIndicatorWeight ς gradNormSq x = 1 := by simp [hx]

/-- Stopping criterion predicate: `Kmax ≤ k` or `min (min (Δb k) (Δc k)) (Δd k) ≤ ε`. -/
def algorithmStoppingPred (Kmax : ℕ) (ε : ℝ) (Δb Δc Δd : ℕ → ℝ) (k : ℕ) : Prop :=
  Kmax ≤ k ∨ min (min (Δb k) (Δc k)) (Δd k) ≤ ε

lemma algorithmStoppingPred_def (Kmax : ℕ) (ε : ℝ) (Δb Δc Δd : ℕ → ℝ) :
    algorithmStoppingPred Kmax ε Δb Δc Δd =
      fun k ↦ Kmax ≤ k ∨ min (min (Δb k) (Δc k)) (Δd k) ≤ ε := by rfl

@[simp, grind =] lemma algorithmStoppingPred_iff (Kmax : ℕ) (ε : ℝ) (Δb Δc Δd : ℕ → ℝ) (k : ℕ) :
    algorithmStoppingPred Kmax ε Δb Δc Δd k ↔
      Kmax ≤ k ∨ min (min (Δb k) (Δc k)) (Δd k) ≤ ε := by rfl

/-- Unconditional finite-time termination at or before `Kmax` iterations. -/
theorem exists_algorithmStopping_le_Kmax (Kmax : ℕ) (ε : ℝ) (Δb Δc Δd : ℕ → ℝ) :
    ∃ k ≤ Kmax, algorithmStoppingPred Kmax ε Δb Δc Δd k := ⟨Kmax, le_rfl, Or.inl le_rfl⟩

/-- Asymptotic finite-time residual termination when `0 < ε` and `Δb`, `Δc`, `Δd` tend to `0`. -/
theorem exists_algorithmStopping_of_tendsto_zero {ε : ℝ} (hε : 0 < ε) {Δb Δc Δd : ℕ → ℝ}
    (hb : Filter.Tendsto Δb Filter.atTop (nhds 0)) (hc : Filter.Tendsto Δc Filter.atTop (nhds 0))
    (hd : Filter.Tendsto Δd Filter.atTop (nhds 0)) :
    ∃ k : ℕ, Δb k ≤ ε ∧ Δc k ≤ ε ∧ Δd k ≤ ε ∧ min (min (Δb k) (Δc k)) (Δd k) ≤ ε ∧
      ∀ Kmax : ℕ, algorithmStoppingPred Kmax ε Δb Δc Δd k := by
  have hIio : Set.Iio ε ∈ nhds (0 : ℝ) := Iio_mem_nhds hε
  obtain ⟨Nb, hNb⟩ := Filter.eventually_atTop.mp (hb.eventually hIio)
  obtain ⟨Nc, hNc⟩ := Filter.eventually_atTop.mp (hc.eventually hIio)
  obtain ⟨Nd, hNd⟩ := Filter.eventually_atTop.mp (hd.eventually hIio); set k := max (max Nb Nc) Nd
  have hbk : Δb k ≤ ε := (hNb k ((le_max_left Nb Nc).trans (le_max_left _ Nd))).le
  have hck : Δc k ≤ ε := (hNc k ((le_max_right Nb Nc).trans (le_max_left _ Nd))).le
  have hdk : Δd k ≤ ε := (hNd k (le_max_right _ Nd)).le
  have hmin : min (min (Δb k) (Δc k)) (Δd k) ≤ ε := (min_le_right _ _).trans hdk
  exact ⟨k, hbk, hck, hdk, hmin, fun _ ↦ Or.inr hmin⟩

/-- Concrete non-vacuity witness on `Fin 2 × Fin 2` with step image `f(0, j) = 2`, `f(1, j) = -1`,
exercising `edgeIndicatorWeight`, `fftNormalSolve`, `vectorShrinkage`, and `boxProject`. -/
theorem exists_nontrivial_subproblemSolvers_witness :
    let kA : Fin 2 × Fin 2 → ℝ := fun p ↦ if p = (0, 0) then 1 else 0
    let f : Fin 2 × Fin 2 → ℝ := fun p ↦ if p.1 = 0 then 2 else -1
    let gradSq : Fin 2 × Fin 2 → ℝ := fun p ↦ ‖discreteGrad f p‖ ^ 2
    let ω := edgeIndicatorWeight 1 gradSq
    let g1 := fftNormalSolve kA 2 1 1 1 (hybridSubprobGRHS kA 2 1 1 1 f 0 0 0 0 0 0)
    (0 < ω (0, 0) ∧ ω (0, 0) < 1) ∧
      hybridNormalMat kA 2 1 1 1 *ᵥ g1 = hybridSubprobGRHS kA 2 1 1 1 f 0 0 0 0 0 0 ∧
      (∃ p, g1 p ≠ g1 (0, 0)) ∧ (∀ p, boxProject 1 g1 p ∈ Set.Icc 0 1) ∧
      boxProject 1 f (0, 0) = 1 ∧ boxProject 1 f (1, 0) = 0 ∧
      vectorShrinkage (1 / 2) (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)) ≠ 0 ∧
      vectorShrinkage 2 (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)) = 0 := by
  dsimp only; set kA : Fin 2 × Fin 2 → ℝ := fun p ↦ if p = (0, 0) then 1 else 0
  set f : Fin 2 × Fin 2 → ℝ := fun p ↦ if p.1 = 0 then 2 else -1
  set gradSq : Fin 2 × Fin 2 → ℝ := fun p ↦ ‖discreteGrad f p‖ ^ 2
  set ω := edgeIndicatorWeight 1 gradSq
  set g1 := fftNormalSolve kA 2 1 1 1 (hybridSubprobGRHS kA 2 1 1 1 f 0 0 0 0 0 0)
  have hgrad00 : gradSq (0, 0) = 9 := by
    simp only [gradSq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, discreteGrad_apply,
      gradCompMat_zero, gradCompMat_one, bccb2D_dxPosKernel_mulVec, bccb2D_dyPosKernel_mulVec,
      Real.norm_eq_abs, sq_abs, f]
    have h10 : ((0 : Fin 2) + 1) ≠ 0 := by decide
    norm_num [h10]
  have hg1_eq : hybridNormalMat kA 2 1 1 1 *ᵥ g1 = hybridSubprobGRHS kA 2 1 1 1 f 0 0 0 0 0 0 :=
    hybridNormalMat_mulVec_fftNormalSolve kA (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) _
  have hg1_nonconst : ∃ p, g1 p ≠ g1 (0, 0) := by
    by_contra hconst; push Not at hconst
    have hrhs := hybridSubprobGRHS_delta_zero 2 1 1 1 f
    have hm : hybridNormalMat kA 2 1 1 1 *ᵥ g1 = fun _ ↦ (2 + 1) * g1 (0, 0) := by
      rw [funext hconst]; exact hybridNormalMat_delta_mulVec_const 2 1 1 1 (g1 (0, 0))
    have h0 := congrFun hg1_eq (0, 0); have h1 := congrFun hg1_eq (1, 0); rw [hm, hrhs] at h0 h1
    have h10 : ((1 : Fin 2) = 0) = False := by decide
    simp only [f, ↓reduceIte, h10] at h0 h1; linarith
  set e0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have he0_norm : ‖e0‖ = 1 := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [e0]
  have hsh_ne : vectorShrinkage (1 / 2) e0 ≠ 0 := fun h0 ↦ by
    have hn := congrArg norm h0
    rw [norm_vectorShrinkage (by norm_num), he0_norm, norm_zero] at hn; norm_num at hn
  refine ⟨⟨edgeIndicatorWeight_pos zero_le_one (by rw [hgrad00]; norm_num),
      edgeIndicatorWeight_lt_one one_pos (by rw [hgrad00]; norm_num)⟩,
    hg1_eq, hg1_nonconst, fun p ↦ boxProject_mem_Icc zero_le_one _ p,
    by simp [boxProject_apply, boxClamp_apply, f],
    by simp [boxProject_apply, boxClamp_apply, f, show (1 : Fin 2) ≠ 0 by decide], hsh_ne, ?_⟩
  rw [vectorShrinkage_eq_ite (by norm_num)]; simp [show ‖e0‖ ≤ 2 by rw [he0_norm]; norm_num]

end EdgeIndicatorAndStopping

end Papers.arxiv_1605_09116
