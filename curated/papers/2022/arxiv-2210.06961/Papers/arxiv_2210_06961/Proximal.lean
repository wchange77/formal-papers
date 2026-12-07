module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Lang, Tomas Sauer, "Feature-Adaptive
   Interactive Thresholding of Large 3D Volumes", arXiv:2210.06961 (v1),
   https://arxiv.org/abs/2210.06961. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.ConvexProjection
public import PaperLib.Statistics.HighDimensional.SoftThresholding
public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2210_06961.Problem

/-!
# Proximal Operators, Soft-Thresholding, Polytope Projection, and Splitting Counterexample

This module formalizes Sections 3.1.1 and 3.1.3 of Lang and Sauer,
*Feature-Adaptive Interactive Thresholding of Large 3D Volumes* (`arXiv:2210.06961v1`):

* Scalar and vector soft-thresholding `softThresholdScalar` and `softThresholdVec`
  (`S_θ(x) = sgn(x) max{0, |x| - θ}`, lines 425–432) and equivalence with the canonical
  `TauCeti.proximalMap` of the `ℓ^1` regularizer `g(x) = λ μ ‖x‖_1`
  (`proximalMap_l1Reg_eq_softThresholdVec`, lines 422–424).
* Orthogonal projection `Optimization.convexProj` onto a nonempty closed convex subset `𝒞 ⊆ ℝ^d`
  (lines 433–446), firm nonexpansiveness (`norm_convexProj_sub_sq_add_residual_sq_le`),
  nonexpansiveness (`norm_convexProj_sub_le`), and equivalence with
  `TauCeti.proximalMap (polytopeIndicator 𝒞)` (`proximalMap_polytopeIndicator_eq_convexProj`).
* Variational characterization and uniqueness of the joint proximal operator
  `prox_{δ(g + ι_𝒞)}(x)` (`jointProx`), and its equivalence with `TauCeti.proximalMap` of
  `g + ι_𝒞` (`proximalMap_l1Reg_add_polytopeIndicator_eq_jointProx`).
* The explicit 2D counterexample (lines 533–542) showing that the proximal operators of
  `ι_𝒞` and `g` do not commute (`prox_{ι_𝒞 + g}(p) ≠ prox_{ι_𝒞}(prox_g(p))` and
  `prox_{δ ι_𝒞 + δ g}(p) ≠ prox_{δ ι_𝒞}(prox_{δ g}(p))`), necessitating the nested splitting
  scheme of Algorithm 1, together with `smoothLipschitz_fin2_one`, the canonical
  `TauCeti.proximalMap` non-commutativity theorems, and explicit arithmetic discrepancy disproofs
  of the printed rational values in lines 538–541.

## Main declarations

* `Papers.arxiv_2210_06961.softThresholdScalar`,
  `Papers.arxiv_2210_06961.softThresholdVec`,
  `Papers.arxiv_2210_06961.proximalMap_l1Reg_eq_softThresholdVec`:
  soft-thresholding `S_θ`, equivalence with `Real.softThreshold` and
  `EuclideanSpace.softThreshold`, and identification with `TauCeti.proximalMap` of `l1Reg`.
* `Papers.arxiv_2210_06961.norm_convexProj_sub_sq_add_residual_sq_le`,
  `Papers.arxiv_2210_06961.norm_convexProj_sub_le`,
  `Papers.arxiv_2210_06961.proximalMap_polytopeIndicator_eq_convexProj`:
  firm nonexpansiveness and `1`-Lipschitz continuity of the canonical orthogonal projection
  `Optimization.convexProj 𝒞` onto a nonempty closed convex set `𝒞`, and identification with
  `TauCeti.proximalMap (polytopeIndicator 𝒞)`.
* `Papers.arxiv_2210_06961.jointProx`,
  `Papers.arxiv_2210_06961.proximalMap_l1Reg_add_polytopeIndicator_eq_jointProx`:
  proximal operator `prox_{τ ‖·‖_1 + ι_𝒞}(x)` minimizing `(1/2) ‖z - x‖_2^2 + τ ‖z‖_1`
  over `𝒞`, and identification with `TauCeti.proximalMap` of `l1Reg + polytopeIndicator`.
* `Papers.arxiv_2210_06961.smoothLipschitz_fin2_one`,
  `Papers.arxiv_2210_06961.counterexample_prox_sum_ne_comp`,
  `Papers.arxiv_2210_06961.counterexample_scaled_prox_sum_ne_comp`,
  `Papers.arxiv_2210_06961.proximalMap_counterexample_ne_comp`,
  `Papers.arxiv_2210_06961.proximalMap_scaled_counterexample_ne_comp`,
  `Papers.arxiv_2210_06961.paper_comp_not_mem_counterexampleSet`,
  `Papers.arxiv_2210_06961.counterexample_comp_ne_paper_value`,
  `Papers.arxiv_2210_06961.counterexample_joint_ne_paper_value`,
  `Papers.arxiv_2210_06961.counterexample_scaled_comp_eq`,
  `Papers.arxiv_2210_06961.counterexample_scaled_joint_eq`,
  `Papers.arxiv_2210_06961.counterexample_scaled_comp_ne_paper_value`,
  `Papers.arxiv_2210_06961.counterexample_scaled_joint_ne_paper_value`,
  `Papers.arxiv_2210_06961.counterexample_joint_tau_one_eq`:
  exact 2D rational counterexamples refuting `prox_{ι_𝒞 + g} = prox_{ι_𝒞} ∘ prox_g`, their
  canonical `TauCeti.proximalMap` and `smoothLipschitz` instances (`L = 3/2`, `δ = 2/3`), and
  disproofs of the printed numerical values in lines 538–541.

## Source correspondence

Read against `FAITH_arXiv.tex` (`arXiv:2210.06961v1`):

* Lines 422–432: `softThresholdScalar`, `softThresholdScalar_eq_realSoftThreshold`,
  `softThresholdVec`, `eq_softThresholdVec_iff_forall_le`,
  `proximalMap_l1Reg_eq_softThresholdVec`.
* Lines 433–446: `Optimization.convexProj`, `norm_convexProj_sub_sq_add_residual_sq_le`,
  `norm_convexProj_sub_le`, `proximalMap_polytopeIndicator_eq_convexProj`.
*  (lines 509–542): `jointProx`, `eq_jointProx_iff`,
  `proximalMap_l1Reg_add_polytopeIndicator_eq_jointProx`, `smoothLipschitz_fin2_one`,
  `counterexample_comp_eq`, `counterexample_joint_eq`,
  `counterexample_prox_sum_ne_comp`, `counterexample_scaled_comp_eq`,
  `counterexample_scaled_joint_eq`, `counterexample_scaled_prox_sum_ne_comp`,
  `proximalMap_counterexample_ne_comp`, `proximalMap_scaled_counterexample_ne_comp`,
  `paper_comp_not_mem_counterexampleSet`, `counterexample_comp_ne_paper_value`,
  `counterexample_joint_ne_paper_value`, `counterexample_scaled_comp_ne_paper_value`,
  `counterexample_scaled_joint_ne_paper_value`, `counterexample_joint_tau_one_eq`.

## Formalization notes

* In `FAITH_arXiv.tex` lines 538–541, the counterexample with `𝒞 = {(x, y) ∈ ℝ^2 | y ≤ -2x}`,
  `λ = 1`, `μ = 1/2`, `p = (1, 3)^T`, and `δ = 2/3` prints `(-0.4, 0.8)^T` and `(-0.9, 1.9)^T`
  (the latter point lies outside `𝒞` since `1.9 > -2(-0.9) = 1.8`, as proved in
  `paper_comp_not_mem_counterexampleSet`, while `(-0.4, 0.8)^T` equals the joint proximal
  point at `τ = 1`, proved in `counterexample_joint_tau_one_eq`). The exact minimizers are
  `prox_{ι_𝒞 + g}(p) = (-7/10, 7/5)` (`counterexample_joint_eq`) vs.
  `prox_{ι_𝒞}(prox_g(p)) = (-9/10, 9/5)` (`counterexample_comp_eq`) for unscaled
  `g(z) = (1/2)‖z‖_1`, and `(-4/5, 8/5)` (`counterexample_scaled_joint_eq`) vs.
  `(-14/15, 28/15)` (`counterexample_scaled_comp_eq`) for `δ g(z) = (1/3)‖z‖_1`.
  Both exact inequalities and explicit disproofs of the printed values are formalized below.
-/

@[expose] public section

open Set
open PaperLib
open scoped NNReal RealInnerProductSpace

namespace Papers.arxiv_2210_06961

/-! ### Soft-Thresholding Operator -/

/-- Scalar soft-thresholding `S_θ(x) = sgn(x) max{0, |x| - θ}` (lines 425–432). -/
noncomputable def softThresholdScalar (θ x : ℝ) : ℝ :=
  Real.sign x * max 0 (|x| - θ)

/-- Defining formula for `softThresholdScalar`. -/
theorem softThresholdScalar_def (θ x : ℝ) :
    softThresholdScalar θ x = Real.sign x * max 0 (|x| - θ) := rfl

/-- For `θ ≥ 0`, `softThresholdScalar θ x` coincides with `Real.softThreshold θ x`. -/
theorem softThresholdScalar_eq_realSoftThreshold {θ : ℝ} (hθ : 0 ≤ θ) (x : ℝ) :
    softThresholdScalar θ x = Real.softThreshold θ x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [softThresholdScalar_def, Real.sign_of_neg hx, neg_one_mul, abs_of_neg hx]
    by_cases hle : x ≤ -θ
    · rw [Real.softThreshold_of_le_neg hθ hle, max_eq_right (by linarith)]
      ring
    · push Not at hle
      rw [Real.softThreshold_of_abs_le (abs_le.mpr ⟨hle.le, by linarith⟩),
        max_eq_left (by linarith), neg_zero]
  · simp [softThresholdScalar_def, Real.softThreshold_zero_right_of_nonneg hθ]
  · rw [softThresholdScalar_def, Real.sign_of_pos hx, one_mul, abs_of_pos hx]
    by_cases hge : θ ≤ x
    · rw [Real.softThreshold_of_ge hθ hge, max_eq_right (by linarith)]
    · push Not at hge
      rw [Real.softThreshold_of_abs_le (abs_le.mpr ⟨by linarith, hge.le⟩),
        max_eq_left (by linarith)]

/-- Coordinatewise vector soft-thresholding `S_θ : ℝ^d → ℝ^d`. -/
noncomputable def softThresholdVec {d : ℕ} (θ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  EuclideanSpace.softThreshold θ x

/-- Defining formula for `softThresholdVec`. -/
theorem softThresholdVec_def {d : ℕ} (θ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    softThresholdVec θ x = EuclideanSpace.softThreshold θ x := rfl

/-- Coordinate evaluation of `softThresholdVec`. -/
@[simp]
theorem softThresholdVec_apply {d : ℕ} (θ : ℝ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    softThresholdVec θ x i = EuclideanSpace.softThreshold θ x i := rfl

/-- Coordinate evaluation of `softThresholdVec` in terms of `softThresholdScalar` for `θ ≥ 0`. -/
theorem softThresholdVec_apply_eq_scalar {d : ℕ} {θ : ℝ} (hθ : 0 ≤ θ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    softThresholdVec θ x i = softThresholdScalar θ (x i) := by
  rw [softThresholdVec_apply, EuclideanSpace.softThreshold_apply,
    softThresholdScalar_eq_realSoftThreshold hθ]

/-- Firm nonexpansiveness of `softThresholdVec θ` for `θ ≥ 0`. -/
theorem norm_softThresholdVec_sub_sq_add_residual_sq_le {d : ℕ} {θ : ℝ} (hθ : 0 ≤ θ)
    (u v : EuclideanSpace ℝ (Fin d)) :
    ‖softThresholdVec θ u - softThresholdVec θ v‖ ^ 2 +
      ‖(u - softThresholdVec θ u) - (v - softThresholdVec θ v)‖ ^ 2 ≤ ‖u - v‖ ^ 2 :=
  EuclideanSpace.norm_softThreshold_sub_sq_add_residual_sq_le hθ u v

/-- Variational characterization of `softThresholdVec θ x` as the unique minimizer of
`(1/2) ‖z - x‖_2^2 + θ ‖z‖_1`. -/
theorem eq_softThresholdVec_iff_forall_le {d : ℕ} {θ : ℝ} (hθ : 0 ≤ θ)
    (x z : EuclideanSpace ℝ (Fin d)) :
    z = softThresholdVec θ x ↔
      ∀ w : EuclideanSpace ℝ (Fin d),
        (1 / 2 : ℝ) * ‖x - z‖ ^ 2 + θ * (∑ i : Fin d, |z i|) ≤
          (1 / 2 : ℝ) * ‖x - w‖ ^ 2 + θ * (∑ i : Fin d, |w i|) :=
  (EuclideanSpace.proximal_le_forall_iff_eq_softThreshold hθ x z).symm

/-- Subgradient inner-product inequality for `softThresholdVec θ x`. -/
theorem inner_sub_softThresholdVec_le {d : ℕ} {θ : ℝ} (hθ : 0 ≤ θ)
    (x w : EuclideanSpace ℝ (Fin d)) :
    ⟪x - softThresholdVec θ x, w - softThresholdVec θ x⟫ ≤
      θ * (∑ i : Fin d, |w i| - ∑ i : Fin d, |softThresholdVec θ x i|) := by
  have hgap := EuclideanSpace.proximal_gap_softThreshold hθ x w
  have hexp : ‖x - w‖ ^ 2 =
      ‖x - EuclideanSpace.softThreshold θ x‖ ^ 2 +
        2 * ⟪x - EuclideanSpace.softThreshold θ x, EuclideanSpace.softThreshold θ x - w⟫ +
        ‖EuclideanSpace.softThreshold θ x - w‖ ^ 2 := by
    have hrew : x - w =
        (x - EuclideanSpace.softThreshold θ x) + (EuclideanSpace.softThreshold θ x - w) := by
      abel
    rw [hrew, norm_add_sq_real]
  have hsym : ‖w - EuclideanSpace.softThreshold θ x‖ ^ 2 =
      ‖EuclideanSpace.softThreshold θ x - w‖ ^ 2 :=
    norm_sub_rev w (EuclideanSpace.softThreshold θ x) ▸ rfl
  rw [hexp, hsym] at hgap
  have hinner : ⟪x - EuclideanSpace.softThreshold θ x, w - EuclideanSpace.softThreshold θ x⟫ =
      -⟪x - EuclideanSpace.softThreshold θ x, EuclideanSpace.softThreshold θ x - w⟫ := by
    rw [← inner_neg_right, neg_sub]
  dsimp only [softThresholdVec]
  linarith

/-- Variational subgradient characterization of `TauCeti.proximalMap` in
`EuclideanSpace ℝ (Fin d)`. -/
private theorem eq_proximalMap_iff_inner_le {d : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → EReal} (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous φ)
    {δ : ℝ≥0} (hδ : 0 < δ) {x p : EuclideanSpace ℝ (Fin d)} :
    p = TauCeti.proximalMap φ δ x ↔
      φ p ≠ ⊥ ∧ φ p ≠ ⊤ ∧
        ∀ z : EuclideanSpace ℝ (Fin d),
          φ p + (((δ : ℝ)⁻¹ * ⟪x - p, z - p⟫ : ℝ) : EReal) ≤ φ z := by
  rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hφ hconv hlsc hδ,
    TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hφ hconv hδ,
    TauCeti.mem_subdifferential_iff (innerₗ (EuclideanSpace ℝ (Fin d)))]
  refine and_congr_right fun _ => and_congr_right fun _ =>
    forall_congr' fun z => ?_
  rw [innerₗ_apply_apply, inner_smul_right, real_inner_comm]

/-- The canonical `TauCeti.proximalMap` of `x ↦ λ μ ‖x‖_1` with step `δ > 0` equals
`softThresholdVec (δ λ μ) x` (`FAITH_arXiv.tex`, lines 422–424). -/
theorem proximalMap_l1Reg_eq_softThresholdVec {d : ℕ} {lam mu : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) {δ : ℝ≥0} (hδ : 0 < δ)
    (x : EuclideanSpace ℝ (Fin d)) :
    TauCeti.proximalMap (fun z => ((l1Reg lam mu z : ℝ) : EReal)) δ x =
      softThresholdVec ((δ : ℝ) * (lam * mu)) x := by
  symm
  rw [eq_proximalMap_iff_inner_le (isProper_l1Reg_ereal lam mu)
    (convex_epigraph_l1Reg_ereal hlam hmu) (lowerSemicontinuous_l1Reg_ereal lam mu) hδ]
  set p := softThresholdVec ((δ : ℝ) * (lam * mu)) x
  refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun z => ?_⟩
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  have hδ_pos : (0 : ℝ) < (δ : ℝ) := NNReal.coe_pos.mpr hδ
  have hinner : ⟪x - p, z - p⟫ ≤ (δ : ℝ) * (l1Reg lam mu z - l1Reg lam mu p) := by
    refine (inner_sub_softThresholdVec_le (mul_nonneg hδ_pos.le (mul_nonneg hlam hmu)) x z).trans_eq
      ?_
    dsimp only [p]
    rw [l1Reg_def, l1Reg_def]
    ring
  have hinv : (δ : ℝ)⁻¹ * ⟪x - p, z - p⟫ ≤ l1Reg lam mu z - l1Reg lam mu p :=
    (inv_mul_le_iff₀ hδ_pos).mpr hinner
  linarith

/-! ### Orthogonal Projection onto a Nonempty Closed Convex Set -/

/-- Firm nonexpansiveness of `Optimization.convexProj 𝒞`:
`‖𝒫_𝒞(x) - 𝒫_𝒞(y)‖^2 + ‖(x - 𝒫_𝒞(x)) - (y - 𝒫_𝒞(y))‖^2 ≤ ‖x - y‖^2`. -/
theorem norm_convexProj_sub_sq_add_residual_sq_le {d : ℕ} {𝒞 : Set (EuclideanSpace ℝ (Fin d))}
    (hne : 𝒞.Nonempty) (hcl : IsClosed 𝒞) (hconv : Convex ℝ 𝒞)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ‖Optimization.convexProj 𝒞 x - Optimization.convexProj 𝒞 y‖ ^ 2 +
      ‖(x - Optimization.convexProj 𝒞 x) - (y - Optimization.convexProj 𝒞 y)‖ ^ 2 ≤
        ‖x - y‖ ^ 2 :=
  isFirmlyNonexpansive_iff.mp (Optimization.isFirmlyNonexpansive_convexProj hne hcl hconv) x y

/-- Nonexpansiveness (`1`-Lipschitz) of `Optimization.convexProj 𝒞`. -/
theorem norm_convexProj_sub_le {d : ℕ} {𝒞 : Set (EuclideanSpace ℝ (Fin d))}
    (hne : 𝒞.Nonempty) (hcl : IsClosed 𝒞) (hconv : Convex ℝ 𝒞)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ‖Optimization.convexProj 𝒞 x - Optimization.convexProj 𝒞 y‖ ≤ ‖x - y‖ := by
  simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using
    (Optimization.lipschitzWith_one_convexProj hne hcl hconv).dist_le_mul x y

/-- The canonical `TauCeti.proximalMap` of the indicator `polytopeIndicator 𝒞` with step `δ > 0`
equals the orthogonal projection `Optimization.convexProj 𝒞` (`FAITH_arXiv.tex`, lines 433–442). -/
theorem proximalMap_polytopeIndicator_eq_convexProj {d : ℕ}
    {𝒞 : Set (EuclideanSpace ℝ (Fin d))} (hne : 𝒞.Nonempty) (hcl : IsClosed 𝒞)
    (hconv : Convex ℝ 𝒞) {δ : ℝ≥0} (hδ : 0 < δ) (x : EuclideanSpace ℝ (Fin d)) :
    TauCeti.proximalMap (polytopeIndicator 𝒞) δ x = Optimization.convexProj 𝒞 x := by
  symm
  rw [eq_proximalMap_iff_inner_le (isProper_polytopeIndicator hne)
    (convex_epigraph_polytopeIndicator hconv) (lowerSemicontinuous_polytopeIndicator hcl) hδ]
  set p := Optimization.convexProj 𝒞 x
  have hp : p ∈ 𝒞 := Optimization.convexProj_mem hne hcl hconv x
  refine ⟨polytopeIndicator_ne_bot 𝒞 p, ?_, fun z => ?_⟩
  · simp [hp]
  · by_cases hz : z ∈ 𝒞
    · rw [polytopeIndicator_of_mem hp, polytopeIndicator_of_mem hz, zero_add]
      change (((δ : ℝ)⁻¹ * ⟪x - p, z - p⟫ : ℝ) : EReal) ≤ ((0 : ℝ) : EReal)
      rw [EReal.coe_le_coe_iff]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr δ.2)
        (Optimization.inner_sub_convexProj_le_zero hne hcl hconv x hz)
    · rw [polytopeIndicator_of_notMem hz]
      exact le_top

/-! ### Joint Proximal Operator `prox_{τ ‖·‖_1 + ι_𝒞}` -/

/-- Existence and uniqueness of the constrained `ℓ^1` proximal point
`argmin_{z ∈ 𝒞} (1/2) ‖z - x‖_2^2 + τ ‖z‖_1` for `τ ≥ 0` and nonempty closed convex `𝒞`. -/
theorem existsUnique_jointProx {d : ℕ} {𝒞 : Set (EuclideanSpace ℝ (Fin d))}
    (hne : 𝒞.Nonempty) (hcl : IsClosed 𝒞) (hconv : Convex ℝ 𝒞)
    {τ : ℝ} (hτ : 0 ≤ τ) (x : EuclideanSpace ℝ (Fin d)) :
    ∃! p : EuclideanSpace ℝ (Fin d),
      p ∈ 𝒞 ∧ ∀ y ∈ 𝒞,
        (1 / 2 : ℝ) * ‖x - p‖ ^ 2 + τ * (∑ i : Fin d, |p i|) ≤
          (1 / 2 : ℝ) * ‖x - y‖ ^ 2 + τ * (∑ i : Fin d, |y i|) := by
  obtain ⟨z₀, hz₀⟩ := hne
  set obj : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun z => (1 / 2 : ℝ) * ‖x - z‖ ^ 2 + τ * (∑ i : Fin d, |z i|)
  set S := 𝒞 ∩ {z | obj z ≤ obj z₀}
  have hS_ne : S.Nonempty := ⟨z₀, ⟨hz₀, show obj z₀ ≤ obj z₀ from le_rfl⟩⟩
  have hobj_cont : Continuous obj := by
    unfold obj
    fun_prop
  have hS_closed : IsClosed S := hcl.inter (isClosed_le hobj_cont continuous_const)
  have hS_bdd : Bornology.IsBounded S := by
    rw [Metric.isBounded_iff_subset_closedBall x]
    refine ⟨Real.sqrt (2 * obj z₀), fun z hz => ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
    have h1 : (1 / 2 : ℝ) * ‖x - z‖ ^ 2 ≤ obj z := by
      have : 0 ≤ τ * ∑ i : Fin d, |z i| :=
        mul_nonneg hτ (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      dsimp only [obj]
      linarith
    have h2 : obj z ≤ obj z₀ := hz.2
    have hsq : ‖x - z‖ ^ 2 ≤ 2 * obj z₀ := by linarith
    calc
      ‖x - z‖ = Real.sqrt (‖x - z‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (2 * obj z₀) := Real.sqrt_le_sqrt hsq
  obtain ⟨p, hp_S, hp_min⟩ :=
    (Metric.isCompact_of_isClosed_isBounded hS_closed hS_bdd).exists_isMinOn hS_ne
      hobj_cont.continuousOn
  refine ⟨p, ⟨hp_S.1, fun y hy => ?_⟩, ?_⟩
  · by_cases hyS : obj y ≤ obj z₀
    · exact hp_min ⟨hy, hyS⟩
    · push Not at hyS
      exact (hp_S.2).trans hyS.le
  · intro q ⟨hq_C, hq_min⟩
    have hstrong : ∀ u v : EuclideanSpace ℝ (Fin d),
        obj ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v) + (1 / 8 : ℝ) * ‖u - v‖ ^ 2 ≤
          (1 / 2 : ℝ) * obj u + (1 / 2 : ℝ) * obj v := by
      intro u v
      have hmid : x - ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v) =
          (1 / 2 : ℝ) • (x - u) + (1 / 2 : ℝ) • (x - v) := by
        ext i
        simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      have hpar : ‖(1 / 2 : ℝ) • (x - u) + (1 / 2 : ℝ) • (x - v)‖ ^ 2 +
          (1 / 4 : ℝ) * ‖u - v‖ ^ 2 =
          (1 / 2 : ℝ) * ‖x - u‖ ^ 2 + (1 / 2 : ℝ) * ‖x - v‖ ^ 2 := by
        have hdiff : (x - u) - (x - v) = -(u - v) := by abel
        have hsub : ‖(x - u) - (x - v)‖ ^ 2 = ‖u - v‖ ^ 2 := by rw [hdiff, norm_neg]
        have h1 := norm_add_sq_real ((1 / 2 : ℝ) • (x - u)) ((1 / 2 : ℝ) • (x - v))
        have h2 := norm_sub_sq_real (x - u) (x - v)
        simp only [norm_smul, Real.norm_eq_abs, inner_smul_left, inner_smul_right,
          conj_trivial] at h1
        rw [hsub] at h2
        norm_num at h1
        linarith
      have hsum_abs : ∑ i : Fin d, |((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v) i| ≤
          (1 / 2 : ℝ) * (∑ i : Fin d, |u i|) + (1 / 2 : ℝ) * (∑ i : Fin d, |v i|) := by
        calc
          ∑ i : Fin d, |((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v) i|
              ≤ ∑ i : Fin d, ((1 / 2 : ℝ) * |u i| + (1 / 2 : ℝ) * |v i|) := by
                refine Finset.sum_le_sum fun i _ => ?_
                simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
                calc
                  |(1 / 2 : ℝ) * u i + (1 / 2 : ℝ) * v i|
                      ≤ |(1 / 2 : ℝ) * u i| + |(1 / 2 : ℝ) * v i| := abs_add_le _ _
                  _ = (1 / 2 : ℝ) * |u i| + (1 / 2 : ℝ) * |v i| := by
                    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          _ = (1 / 2 : ℝ) * (∑ i : Fin d, |u i|) + (1 / 2 : ℝ) * (∑ i : Fin d, |v i|) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      dsimp only [obj]
      rw [hmid]
      have hl1 := mul_le_mul_of_nonneg_left hsum_abs hτ
      linarith
    have hmid_C : ((1 / 2 : ℝ) • q + (1 / 2 : ℝ) • p) ∈ 𝒞 :=
      hconv hq_C hp_S.1 (by norm_num) (by norm_num) (by norm_num)
    have h1 := hstrong q p
    have h2 : obj p ≤ obj ((1 / 2 : ℝ) • q + (1 / 2 : ℝ) • p) := by
      by_cases hm : obj ((1 / 2 : ℝ) • q + (1 / 2 : ℝ) • p) ≤ obj z₀
      · exact hp_min ⟨hmid_C, hm⟩
      · push Not at hm
        exact (hp_S.2).trans hm.le
    have h3 : obj q ≤ obj p := hq_min p hp_S.1
    have h4 : obj p ≤ obj q := by
      by_cases hq0 : obj q ≤ obj z₀
      · exact hp_min ⟨hq_C, hq0⟩
      · push Not at hq0
        exact (hp_S.2).trans hq0.le
    have hnorm0 : ‖q - p‖ = 0 := by nlinarith [norm_nonneg (q - p)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

/-- Joint proximal operator `prox_{τ ‖·‖_1 + ι_𝒞}(x)` for `τ ≥ 0` and nonempty closed convex `𝒞`. -/
noncomputable def jointProx {d : ℕ} (𝒞 : Set (EuclideanSpace ℝ (Fin d)))
    (hne : 𝒞.Nonempty) (hcl : IsClosed 𝒞) (hconv : Convex ℝ 𝒞)
    {τ : ℝ} (hτ : 0 ≤ τ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (existsUnique_jointProx hne hcl hconv hτ x).choose

/-- `jointProx` belongs to `𝒞`. -/
theorem jointProx_mem {d : ℕ} {𝒞 : Set (EuclideanSpace ℝ (Fin d))}
    (hne : 𝒞.Nonempty) (hcl : IsClosed 𝒞) (hconv : Convex ℝ 𝒞)
    {τ : ℝ} (hτ : 0 ≤ τ) (x : EuclideanSpace ℝ (Fin d)) :
    jointProx 𝒞 hne hcl hconv hτ x ∈ 𝒞 :=
  (existsUnique_jointProx hne hcl hconv hτ x).choose_spec.1.1

/-- Objective minimization property of `jointProx`. -/
theorem jointProx_le {d : ℕ} {𝒞 : Set (EuclideanSpace ℝ (Fin d))}
    (hne : 𝒞.Nonempty) (hcl : IsClosed 𝒞) (hconv : Convex ℝ 𝒞)
    {τ : ℝ} (hτ : 0 ≤ τ) (x : EuclideanSpace ℝ (Fin d))
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ 𝒞) :
    (1 / 2 : ℝ) * ‖x - jointProx 𝒞 hne hcl hconv hτ x‖ ^ 2 +
        τ * (∑ i : Fin d, |jointProx 𝒞 hne hcl hconv hτ x i|) ≤
      (1 / 2 : ℝ) * ‖x - y‖ ^ 2 + τ * (∑ i : Fin d, |y i|) :=
  (existsUnique_jointProx hne hcl hconv hτ x).choose_spec.1.2 y hy

/-- Variational characterization of `jointProx`: `p = jointProx 𝒞 ... hτ x` if and only if
`p ∈ 𝒞` and `⟪x - p, y - p⟫ ≤ τ (‖y‖_1 - ‖p‖_1)` for all `y ∈ 𝒞`. -/
theorem eq_jointProx_iff {d : ℕ} {𝒞 : Set (EuclideanSpace ℝ (Fin d))}
    (hne : 𝒞.Nonempty) (hcl : IsClosed 𝒞) (hconv : Convex ℝ 𝒞)
    {τ : ℝ} (hτ : 0 ≤ τ) {x p : EuclideanSpace ℝ (Fin d)} :
    p = jointProx 𝒞 hne hcl hconv hτ x ↔
      p ∈ 𝒞 ∧ ∀ y ∈ 𝒞,
        ⟪x - p, y - p⟫ ≤ τ * (∑ i : Fin d, |y i| - ∑ i : Fin d, |p i|) := by
  refine ⟨?_, ?_⟩
  · rintro rfl
    set jp := jointProx 𝒞 hne hcl hconv hτ x
    refine ⟨jointProx_mem hne hcl hconv hτ x, fun y hy => ?_⟩
    by_cases hyp : y = jp
    · subst hyp; simp
    · have ht_pos : ∀ t : ℝ, 0 < t → t ≤ 1 →
          ⟪x - jp, y - jp⟫ ≤ τ * (∑ i : Fin d, |y i| - ∑ i : Fin d, |jp i|) +
            (t / 2) * ‖y - jp‖ ^ 2 := by
        intro t ht0 ht1
        set yt := jp + t • (y - jp)
        have hyt_mem : yt ∈ 𝒞 := by
          have : yt = (1 - t) • jp + t • y := by
            dsimp only [yt]
            rw [sub_smul, one_smul, smul_sub]
            abel
          rw [this]
          exact hconv (jointProx_mem hne hcl hconv hτ x) hy (sub_nonneg.mpr ht1) ht0.le
            (sub_add_cancel 1 t)
        have hmin := jointProx_le hne hcl hconv hτ x hyt_mem
        have hsq : ‖x - yt‖ ^ 2 =
            ‖x - jp‖ ^ 2 - 2 * t * ⟪x - jp, y - jp⟫ + t ^ 2 * ‖y - jp‖ ^ 2 := by
          have : x - yt = (x - jp) - t • (y - jp) := by
            dsimp only [yt]
            abel
          rw [this, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs,
            abs_of_pos ht0]
          ring
        have hl1 : ∑ i : Fin d, |yt i| ≤
            (1 - t) * (∑ i : Fin d, |jp i|) + t * (∑ i : Fin d, |y i|) := by
          calc
            ∑ i : Fin d, |yt i|
                ≤ ∑ i : Fin d, ((1 - t) * |jp i| + t * |y i|) := by
                  refine Finset.sum_le_sum fun i _ => ?_
                  have : yt i = (1 - t) * jp i + t * y i := by
                    simp only [yt, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
                    ring
                  rw [this]
                  calc
                    |(1 - t) * jp i + t * y i|
                        ≤ |(1 - t) * jp i| + |t * y i| := abs_add_le _ _
                    _ = (1 - t) * |jp i| + t * |y i| := by
                      rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht1), abs_of_pos ht0]
            _ = (1 - t) * (∑ i : Fin d, |jp i|) + t * (∑ i : Fin d, |y i|) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        have hl1' := mul_le_mul_of_nonneg_left hl1 hτ
        have hcomb : t * ⟪x - jp, y - jp⟫ ≤
            t * (τ * (∑ i : Fin d, |y i| - ∑ i : Fin d, |jp i|) + (t / 2) * ‖y - jp‖ ^ 2) := by
          nlinarith
        exact le_of_mul_le_mul_left hcomb ht0
      by_contra hgt
      push Not at hgt
      set δ := ⟪x - jp, y - jp⟫ - τ * (∑ i : Fin d, |y i| - ∑ i : Fin d, |jp i|)
      have hδ : 0 < δ := sub_pos.mpr hgt
      have hnorm_pos : 0 < ‖y - jp‖ ^ 2 :=
        sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hyp))
      set t := min (1 : ℝ) (δ / ‖y - jp‖ ^ 2)
      have ht0 : 0 < t := lt_min zero_lt_one (div_pos hδ hnorm_pos)
      have ht1 : t ≤ 1 := min_le_left 1 _
      have hle := ht_pos t ht0 ht1
      have ht_le : t * ‖y - jp‖ ^ 2 ≤ δ :=
        (mul_le_mul_of_nonneg_right (min_le_right 1 _) hnorm_pos.le).trans_eq
          (div_mul_cancel₀ δ hnorm_pos.ne')
      linarith
  · rintro ⟨hp, hvar⟩
    refine (existsUnique_jointProx hne hcl hconv hτ x).choose_spec.2 p ⟨hp, fun y hy => ?_⟩
    have hsq : ‖x - y‖ ^ 2 = ‖x - p‖ ^ 2 - 2 * ⟪x - p, y - p⟫ + ‖y - p‖ ^ 2 := by
      have : x - y = (x - p) - (y - p) := by abel
      rw [this, norm_sub_sq_real]
    have hv := hvar y hy
    have hnonneg : 0 ≤ (1 / 2 : ℝ) * ‖y - p‖ ^ 2 := by positivity
    linarith

/-- The canonical `TauCeti.proximalMap` of `x ↦ λ μ ‖x‖_1 + ι_𝒞(x)` with step `δ > 0` equals
`jointProx 𝒞 ... (δ λ μ) x`. -/
theorem proximalMap_l1Reg_add_polytopeIndicator_eq_jointProx {d : ℕ}
    {𝒞 : Set (EuclideanSpace ℝ (Fin d))} (hne : 𝒞.Nonempty) (hcl : IsClosed 𝒞)
    (hconv : Convex ℝ 𝒞) {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu)
    {δ : ℝ≥0} (hδ : 0 < δ) (x : EuclideanSpace ℝ (Fin d)) :
    TauCeti.proximalMap (fun z => ((l1Reg lam mu z : ℝ) : EReal) + polytopeIndicator 𝒞 z) δ x =
      jointProx 𝒞 hne hcl hconv (mul_nonneg δ.2 (mul_nonneg hlam hmu)) x := by
  symm
  rw [eq_proximalMap_iff_inner_le (isProper_l1Reg_add_polytopeIndicator hne lam mu)
    (convex_epigraph_l1Reg_add_polytopeIndicator hconv hlam hmu)
    (lowerSemicontinuous_l1Reg_add_polytopeIndicator hcl lam mu) hδ]
  set p := jointProx 𝒞 hne hcl hconv (mul_nonneg δ.2 (mul_nonneg hlam hmu)) x
  have hp : p ∈ 𝒞 := jointProx_mem hne hcl hconv (mul_nonneg δ.2 (mul_nonneg hlam hmu)) x
  refine ⟨by simp [hp], by simp [hp], fun z => ?_⟩
  by_cases hz : z ∈ 𝒞
  · simp only [polytopeIndicator_of_mem hp, polytopeIndicator_of_mem hz, add_zero]
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    have hδ_pos : (0 : ℝ) < (δ : ℝ) := NNReal.coe_pos.mpr hδ
    have hjp :=
      ((eq_jointProx_iff hne hcl hconv (mul_nonneg δ.2 (mul_nonneg hlam hmu))
        (x := x) (p := p)).mp rfl).2 z hz
    change ⟪x - p, z - p⟫ ≤
      (δ : ℝ) * (lam * mu) * (∑ i : Fin d, |z i| - ∑ i : Fin d, |p i|) at hjp
    have hinner : ⟪x - p, z - p⟫ ≤ (δ : ℝ) * (l1Reg lam mu z - l1Reg lam mu p) := by
      refine hjp.trans_eq ?_
      rw [l1Reg_def, l1Reg_def]
      ring
    have hinv : (δ : ℝ)⁻¹ * ⟪x - p, z - p⟫ ≤ l1Reg lam mu z - l1Reg lam mu p :=
      (inv_mul_le_iff₀ hδ_pos).mpr hinner
    linarith
  · rw [polytopeIndicator_of_notMem hz, EReal.coe_add_top]
    exact le_top

/-! ### Explicit 2D Counterexample to Naive Forward-Backward-Backward Splitting -/

/-- Half-plane constraint set `𝒞_ce = {(x, y) ∈ ℝ^2 | y ≤ -2x}` from Section 3.1.3 (line 534). -/
def counterexampleSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {v | v 1 ≤ -2 * v 0}

/-- `counterexampleSet` is nonempty (`0 ∈ 𝒞_ce`). -/
theorem counterexampleSet_nonempty : counterexampleSet.Nonempty :=
  ⟨0, by simp [counterexampleSet]⟩

/-- `counterexampleSet` is closed. -/
theorem counterexampleSet_isClosed : IsClosed counterexampleSet := by
  have hcont1 : Continuous fun v : EuclideanSpace ℝ (Fin 2) => v 1 :=
    (EuclideanSpace.proj 1).continuous
  have hcont2 : Continuous fun v : EuclideanSpace ℝ (Fin 2) => -2 * v 0 :=
    continuous_const.mul (EuclideanSpace.proj 0).continuous
  exact isClosed_le hcont1 hcont2

/-- `counterexampleSet` is convex. -/
theorem counterexampleSet_convex : Convex ℝ counterexampleSet := by
  intro u hu v hv a b ha hb hab
  simp only [counterexampleSet, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul] at hu hv ⊢
  nlinarith

/-- Test point `p = (1, 3)^T` from line 535. -/
noncomputable def counterexamplePoint : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1, 3]

/-- Helper characterizing orthogonal projection of `softThresholdVec θ counterexamplePoint` onto
`counterexampleSet` when `p = (a, b)^T` satisfies the normal-cone optimality conditions. -/
private theorem counterexample_comp_eq_of {θ a b : ℝ}
    (hθ : 0 ≤ θ) (hθ0 : θ ≤ 1) (hθ1 : θ ≤ 3)
    (hb : b = -2 * a) (hnonneg : 0 ≤ 3 - θ - b) (horth : 1 - θ - a = 2 * (3 - θ - b)) :
    Optimization.convexProj counterexampleSet (softThresholdVec θ counterexamplePoint) =
      WithLp.toLp 2 ![a, b] := by
  symm
  rw [Optimization.eq_convexProj_iff_inner_le_zero counterexampleSet_nonempty
    counterexampleSet_isClosed counterexampleSet_convex]
  refine ⟨by simp [counterexampleSet, hb], fun y hy => ?_⟩
  simp only [counterexampleSet, Set.mem_ofPred_eq] at hy
  have hs0 : softThresholdVec θ counterexamplePoint 0 = 1 - θ := by
    rw [softThresholdVec_apply, EuclideanSpace.softThreshold_apply,
      Real.softThreshold_of_ge hθ
        (by simp only [counterexamplePoint, Matrix.cons_val_zero]; exact hθ0)]
    simp [counterexamplePoint]
  have hs1 : softThresholdVec θ counterexamplePoint 1 = 3 - θ := by
    rw [softThresholdVec_apply, EuclideanSpace.softThreshold_apply,
      Real.softThreshold_of_ge hθ
        (by simp only [counterexamplePoint, Matrix.cons_val_one]; exact hθ1)]
    simp [counterexamplePoint]
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, hs0, hs1, Matrix.cons_val_zero,
    Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
  have hcomb : (y 0 - a) * (1 - θ - a) + (y 1 - b) * (3 - θ - b) =
      (2 * y 0 + y 1) * (3 - θ - b) := by
    rw [horth, hb]
    ring
  rw [hcomb]
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hnonneg

/-- Helper characterizing the joint proximal point `jointProx counterexampleSet ... hτ` at
`counterexamplePoint` when `p = (a, b)^T` satisfies the subdifferential optimality conditions. -/
private theorem counterexample_joint_eq_of {τ a b : ℝ} (hτ : 0 ≤ τ)
    (ha : a ≤ 0) (hb0 : 0 ≤ b) (hb : b = -2 * a)
    (hnonneg : 0 ≤ 3 - b - τ) (horth : 1 - a + τ = 2 * (3 - b - τ)) :
    jointProx counterexampleSet counterexampleSet_nonempty counterexampleSet_isClosed
        counterexampleSet_convex hτ counterexamplePoint =
      WithLp.toLp 2 ![a, b] := by
  symm
  rw [eq_jointProx_iff]
  refine ⟨by simp [counterexampleSet, hb], fun y hy => ?_⟩
  simp only [counterexampleSet, Set.mem_ofPred_eq] at hy
  rw [PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, counterexamplePoint, Matrix.cons_val_zero,
    Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
  have habs0 : -y 0 ≤ |y 0| := neg_le_abs (y 0)
  have habs1 : y 1 ≤ |y 1| := le_abs_self (y 1)
  rw [abs_of_nonpos ha, abs_of_nonneg hb0]
  have hmul1 : (2 * y 0 + y 1) * (3 - b - τ) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) hnonneg
  have hmul2 : τ * (-(y 0 - a) + (y 1 - b)) ≤ τ * (|y 0| + |y 1| - (-a + b)) :=
    mul_le_mul_of_nonneg_left (by linarith) hτ
  have hid : (y 0 - a) * (1 - a) + (y 1 - b) * (3 - b) =
      (2 * y 0 + y 1) * (3 - b - τ) + τ * (-(y 0 - a) + (y 1 - b)) := by
    rw [hb] at horth ⊢
    linear_combination (y 0 - a) * horth
  linarith

/-- Exact value `prox_{ι_𝒞}(prox_g(p)) = (-9/10, 9/5)` for `g(z) = (1/2) ‖z‖_1`. -/
theorem counterexample_comp_eq :
    Optimization.convexProj counterexampleSet (softThresholdVec (1 / 2) counterexamplePoint) =
      WithLp.toLp 2 ![-9 / 10, 9 / 5] :=
  counterexample_comp_eq_of (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-- Exact value `prox_{ι_𝒞 + g}(p) = (-7/10, 7/5)` for `g(z) = (1/2) ‖z‖_1`. -/
theorem counterexample_joint_eq :
    jointProx counterexampleSet counterexampleSet_nonempty counterexampleSet_isClosed
        counterexampleSet_convex (by norm_num : (0 : ℝ) ≤ 1 / 2) counterexamplePoint =
      WithLp.toLp 2 ![-7 / 10, 7 / 5] :=
  counterexample_joint_eq_of (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-- Non-commutativity of the proximal operators of `ι_𝒞` and `g`:
`prox_{ι_𝒞 + g}(p) ≠ prox_{ι_𝒞}(prox_g(p))`. -/
theorem counterexample_prox_sum_ne_comp :
    jointProx counterexampleSet counterexampleSet_nonempty counterexampleSet_isClosed
        counterexampleSet_convex (by norm_num : (0 : ℝ) ≤ 1 / 2) counterexamplePoint ≠
      Optimization.convexProj counterexampleSet (softThresholdVec (1 / 2) counterexamplePoint) := by
  rw [counterexample_joint_eq, counterexample_comp_eq]
  intro h
  have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
  simp at h0

/-- Exact step-scaled value `prox_{δ ι_𝒞}(prox_{δ g}(p)) = (-14/15, 28/15)^T` at `δ = 2/3`
(`δ λ μ = 1/3`). -/
theorem counterexample_scaled_comp_eq :
    Optimization.convexProj counterexampleSet (softThresholdVec (1 / 3) counterexamplePoint) =
      WithLp.toLp 2 ![-14 / 15, 28 / 15] :=
  counterexample_comp_eq_of (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-- Exact step-scaled value `prox_{δ(ι_𝒞 + g)}(p) = (-4/5, 8/5)^T` at `δ = 2/3`
(`δ λ μ = 1/3`). -/
theorem counterexample_scaled_joint_eq :
    jointProx counterexampleSet counterexampleSet_nonempty counterexampleSet_isClosed
        counterexampleSet_convex (by norm_num : (0 : ℝ) ≤ 1 / 3) counterexamplePoint =
      WithLp.toLp 2 ![-4 / 5, 8 / 5] :=
  counterexample_joint_eq_of (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-- Non-commutativity also holds for the step-scaled operators `δ ι_𝒞` and `δ g` at `δ = 2/3`
(`δ λ μ = 1/3`):
`prox_{δ(ι_𝒞 + g)}(p) = (-4/5, 8/5) ≠ (-14/15, 28/15) = prox_{δ ι_𝒞}(prox_{δ g}(p))`. -/
theorem counterexample_scaled_prox_sum_ne_comp :
    jointProx counterexampleSet counterexampleSet_nonempty counterexampleSet_isClosed
        counterexampleSet_convex (by norm_num : (0 : ℝ) ≤ 1 / 3) counterexamplePoint ≠
      Optimization.convexProj counterexampleSet (softThresholdVec (1 / 3) counterexamplePoint) := by
  rw [counterexample_scaled_joint_eq, counterexample_scaled_comp_eq]
  intro h
  have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
  simp at h0
  norm_num at h0

/-- For `FF = I_2`, `λ = 1`, and `μ = 1/2`, the smooth gradient Lipschitz constant is
`L = EigMax(I_2ᵀ I_2) + 1(1 - 1/2) = 3/2`, matching `δ = L⁻¹ = 2/3` (`FAITH_arXiv.tex`,
lines 534–536). -/
theorem smoothLipschitz_fin2_one :
    smoothLipschitz (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 (1 / 2) = 3 / 2 := by
  have hmax : maxEigenvalueGram (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
    rw [← opNorm_matVecCLM_gram_eq (1 : Matrix (Fin 2) (Fin 2) ℝ),
      Matrix.transpose_one, mul_one, opNorm_matVecCLM_one_eq (by decide : 0 < 2)]
  rw [smoothLipschitz_def, hmax]
  norm_num

/-- Congruence of `jointProx` in equal nonnegative regularization parameters `τ₁ = τ₂`. -/
private theorem jointProx_congr_tau {d : ℕ} {𝒞 : Set (EuclideanSpace ℝ (Fin d))}
    (hne : 𝒞.Nonempty) (hcl : IsClosed 𝒞) (hconv : Convex ℝ 𝒞)
    {τ₁ τ₂ : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂) (hτ : τ₁ = τ₂)
    (x : EuclideanSpace ℝ (Fin d)) :
    jointProx 𝒞 hne hcl hconv hτ₁ x = jointProx 𝒞 hne hcl hconv hτ₂ x := by
  subst hτ
  rfl

/-- Canonical `TauCeti.proximalMap` formulation of `counterexample_prox_sum_ne_comp` at `δ = 1`
(`FAITH_arXiv.tex`, lines 533–542). -/
theorem proximalMap_counterexample_ne_comp :
    TauCeti.proximalMap
        (fun z => ((l1Reg 1 (1 / 2) z : ℝ) : EReal) + polytopeIndicator counterexampleSet z)
        1 counterexamplePoint ≠
      TauCeti.proximalMap (polytopeIndicator counterexampleSet) 1
        (TauCeti.proximalMap (fun z => ((l1Reg 1 (1 / 2) z : ℝ) : EReal)) 1
          counterexamplePoint) := by
  have h1 :
      TauCeti.proximalMap
          (fun z => ((l1Reg 1 (1 / 2) z : ℝ) : EReal) + polytopeIndicator counterexampleSet z)
          1 counterexamplePoint =
        jointProx counterexampleSet counterexampleSet_nonempty counterexampleSet_isClosed
          counterexampleSet_convex (by norm_num : (0 : ℝ) ≤ 1 / 2) counterexamplePoint := by
    refine (proximalMap_l1Reg_add_polytopeIndicator_eq_jointProx counterexampleSet_nonempty
        counterexampleSet_isClosed counterexampleSet_convex (by norm_num) (by norm_num) one_pos
        counterexamplePoint).trans ?_
    exact jointProx_congr_tau counterexampleSet_nonempty counterexampleSet_isClosed
      counterexampleSet_convex _ (by norm_num)
      (by change ((1 : ℝ≥0) : ℝ) * (1 * (1 / 2)) = 1 / 2; norm_num)
      counterexamplePoint
  have h2 :
      TauCeti.proximalMap (polytopeIndicator counterexampleSet) 1
          (TauCeti.proximalMap (fun z => ((l1Reg 1 (1 / 2) z : ℝ) : EReal)) 1
            counterexamplePoint) =
        Optimization.convexProj counterexampleSet
          (softThresholdVec (1 / 2) counterexamplePoint) := by
    rw [proximalMap_polytopeIndicator_eq_convexProj counterexampleSet_nonempty
        counterexampleSet_isClosed counterexampleSet_convex one_pos,
      proximalMap_l1Reg_eq_softThresholdVec (by norm_num) (by norm_num) one_pos]
    norm_num
  rw [h1, h2]
  exact counterexample_prox_sum_ne_comp

/-- Canonical `TauCeti.proximalMap` formulation of `counterexample_scaled_prox_sum_ne_comp` at
`δ = L⁻¹ = 2/3` (`FAITH_arXiv.tex`, lines 533–542). -/
theorem proximalMap_scaled_counterexample_ne_comp :
    let δ : ℝ≥0 := ⟨2 / 3, by norm_num⟩
    TauCeti.proximalMap
        (fun z => ((l1Reg 1 (1 / 2) z : ℝ) : EReal) + polytopeIndicator counterexampleSet z)
        δ counterexamplePoint ≠
      TauCeti.proximalMap (polytopeIndicator counterexampleSet) δ
        (TauCeti.proximalMap (fun z => ((l1Reg 1 (1 / 2) z : ℝ) : EReal)) δ
          counterexamplePoint) := by
  intro δ
  have hδ : 0 < δ := by
    change (0 : ℝ) < 2 / 3
    norm_num
  have h1 :
      TauCeti.proximalMap
          (fun z => ((l1Reg 1 (1 / 2) z : ℝ) : EReal) + polytopeIndicator counterexampleSet z)
          δ counterexamplePoint =
        jointProx counterexampleSet counterexampleSet_nonempty counterexampleSet_isClosed
          counterexampleSet_convex (by norm_num : (0 : ℝ) ≤ 1 / 3) counterexamplePoint := by
    refine (proximalMap_l1Reg_add_polytopeIndicator_eq_jointProx counterexampleSet_nonempty
        counterexampleSet_isClosed counterexampleSet_convex (by norm_num) (by norm_num) hδ
        counterexamplePoint).trans ?_
    exact jointProx_congr_tau counterexampleSet_nonempty counterexampleSet_isClosed
      counterexampleSet_convex _ (by norm_num)
      (by change (2 / 3 : ℝ) * (1 * (1 / 2)) = 1 / 3; norm_num)
      counterexamplePoint
  have h2 :
      TauCeti.proximalMap (polytopeIndicator counterexampleSet) δ
          (TauCeti.proximalMap (fun z => ((l1Reg 1 (1 / 2) z : ℝ) : EReal)) δ
            counterexamplePoint) =
        Optimization.convexProj counterexampleSet
          (softThresholdVec (1 / 3) counterexamplePoint) := by
    rw [proximalMap_polytopeIndicator_eq_convexProj counterexampleSet_nonempty
        counterexampleSet_isClosed counterexampleSet_convex hδ,
      proximalMap_l1Reg_eq_softThresholdVec (by norm_num) (by norm_num) hδ]
    have htau : (δ : ℝ) * (1 * (1 / 2)) = 1 / 3 := by
      change (2 / 3 : ℝ) * (1 * (1 / 2)) = 1 / 3
      norm_num
    rw [htau]
  rw [h1, h2]
  exact counterexample_scaled_prox_sum_ne_comp

/-- The paper's printed vector `(-0.9, 1.9)^T` in  (line 540) is not
feasible in `𝒞_ce`, since `1.9 > -2 * (-0.9) = 1.8`. -/
theorem paper_comp_not_mem_counterexampleSet :
    (WithLp.toLp 2 ![-9 / 10, 19 / 10] : EuclideanSpace ℝ (Fin 2)) ∉ counterexampleSet := by
  simp only [counterexampleSet, Set.mem_ofPred_eq,
    Matrix.cons_val_zero, Matrix.cons_val_one, not_le]
  norm_num

/-- Disproof of the paper's printed value `prox_{ι_𝒞}(prox_g(p)) = (-0.9, 1.9)^T` (line 540)
for `g(z) = (1/2) ‖z‖_1`. -/
theorem counterexample_comp_ne_paper_value :
    Optimization.convexProj counterexampleSet (softThresholdVec (1 / 2) counterexamplePoint) ≠
      WithLp.toLp 2 ![-9 / 10, 19 / 10] := by
  intro h
  exact paper_comp_not_mem_counterexampleSet
    (h ▸ Optimization.convexProj_mem counterexampleSet_nonempty counterexampleSet_isClosed
      counterexampleSet_convex _)

/-- Disproof of the paper's printed value `prox_{ι_𝒞 + g}(p) = (-0.4, 0.8)^T` (line 539)
for `g(z) = (1/2) ‖z‖_1`. -/
theorem counterexample_joint_ne_paper_value :
    jointProx counterexampleSet counterexampleSet_nonempty counterexampleSet_isClosed
        counterexampleSet_convex (by norm_num : (0 : ℝ) ≤ 1 / 2) counterexamplePoint ≠
      WithLp.toLp 2 ![-2 / 5, 4 / 5] := by
  rw [counterexample_joint_eq]
  intro h
  have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
  simp at h0
  norm_num at h0

/-- Disproof of the paper's printed value `(-0.9, 1.9)^T` also in the step-scaled regime at
`δ = 2/3` (`δ λ μ = 1/3`). -/
theorem counterexample_scaled_comp_ne_paper_value :
    Optimization.convexProj counterexampleSet (softThresholdVec (1 / 3) counterexamplePoint) ≠
      WithLp.toLp 2 ![-9 / 10, 19 / 10] := by
  rw [counterexample_scaled_comp_eq]
  intro h
  have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
  simp at h0
  norm_num at h0

/-- Disproof of the paper's printed value `(-0.4, 0.8)^T` also in the step-scaled regime at
`δ = 2/3` (`δ λ μ = 1/3`). -/
theorem counterexample_scaled_joint_ne_paper_value :
    jointProx counterexampleSet counterexampleSet_nonempty counterexampleSet_isClosed
        counterexampleSet_convex (by norm_num : (0 : ℝ) ≤ 1 / 3) counterexamplePoint ≠
      WithLp.toLp 2 ![-2 / 5, 4 / 5] := by
  rw [counterexample_scaled_joint_eq]
  intro h
  have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
  simp at h0

/-- At `τ = 1` (omitting `μ = 1/2`), `prox_{ι_𝒞 + ‖·‖_1}(p) = (-2/5, 4/5)^T = (-0.4, 0.8)^T`,
explaining the paper's printed value in line 539. -/
theorem counterexample_joint_tau_one_eq :
    jointProx counterexampleSet counterexampleSet_nonempty counterexampleSet_isClosed
        counterexampleSet_convex (by norm_num : (0 : ℝ) ≤ 1) counterexamplePoint =
      WithLp.toLp 2 ![-2 / 5, 4 / 5] :=
  counterexample_joint_eq_of (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

end Papers.arxiv_2210_06961
