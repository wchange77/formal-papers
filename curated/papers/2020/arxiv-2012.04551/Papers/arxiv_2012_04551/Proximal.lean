module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajinkya Kadu, Tristan van Leeuwen, K Joost
   Batenburg, "CoShaRP: a convex program for single-shot tomographic shape sensing",
   arXiv:2012.04551, https://arxiv.org/abs/2012.04551, DOI:
   https://doi.org/10.1088/1361-6420/ac1776. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Analysis.Variational.InfimalConvolution
public import PaperLib.Optimization.BoxProjection.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Proximal Operators and Water-Filling Dual Derivative for CoShaRP

Formalization of Section 4.2 (proximal operators for the dual data-misfit conjugate and the
$K$-simplex indicator functional, together with the Lagrangian projection characterization and the
Newton derivative of the water-filling dual residual) of Kadu, van Leeuwen, and Batenburg,
"CoShaRP: a convex program for single-shot tomographic shape sensing" (`arXiv:2012.04551`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2012_04551.shiftedNorm` and `Papers.arxiv_2012_04551.shiftedNormConjugate`:
  the shifted norm functional $f(x) = \|x - y\|$ on a Hilbert space and its explicit extended-real
  Fenchel conjugate $f^\star(w) = \langle y, w \rangle$ on $\|w\| \le 1$ (`\top` outside), proved
  equal to `TauCeti.fenchelConjugate (innerₗ H) (shiftedNorm y)` in
  `Papers.arxiv_2012_04551.fenchelConjugate_shiftedNorm` (`main.tex` lines 486–494).
* `Papers.arxiv_2012_04551.proximalMap_shiftedNormConjugate`,
  `Papers.arxiv_2012_04551.proximalMap_shiftedNormConjugate_eq_div_max`, and
  `Papers.arxiv_2012_04551.proximalMap_fenchelConjugate_shiftedNorm`: closed-form proximal
  operator $\mathrm{prox}_{\gamma f^\star}(z) = (z - \gamma y) / \max(1, \|z - \gamma y\|)$ via
  completing the square and Euclidean closed-ball projection (, Theorem 1).
* `Papers.arxiv_2012_04551.proximalMap_erealIndicator_uniformBoxSimplexSet`,
  `Papers.arxiv_2012_04551.exists_waterFill_eq_proximalMap`,
  `Papers.arxiv_2012_04551.uniformBoxSimplexLagrangian`,
  `Papers.arxiv_2012_04551.isSaddle_uniformBoxSimplexLagrangian`, and
  `Papers.arxiv_2012_04551.boxSimplexProj_eq_iff_lagrangian`: proximal operator of the
  $K$-simplex indicator $\delta_{\mathcal{C}}$ via unit-box water-filling projection and strong
  Lagrangian duality (, , Theorem 2).
* `Papers.arxiv_2012_04551.waterFillResidual`,
  `Papers.arxiv_2012_04551.activeIntervalIndices`, and
  `Papers.arxiv_2012_04551.hasDerivAt_waterFillResidual`: the non-increasing dual residual
  $\phi(\mu) = \sum_i \min\{\max\{x_i - \mu, 0\}, 1\} - K$ and its exact derivative
  $\phi'(\mu) = -|\mathcal{I}(\mu)|$ away from the breakpoints $\mu \in \{x_i, x_i - 1\}$
  (`main.tex` lines 560–567, correcting the missing minus sign in the source remark).
-/

public section

noncomputable section

namespace Papers.arxiv_2012_04551

open Filter Set Topology
open scoped NNReal RealInnerProductSpace

/-! ### Shifted Euclidean norm and its Legendre–Fenchel conjugate -/

section ShiftedNormConjugate

/-- Extended-real shifted norm functional $f(x) = \|x - y\|$ around a reference vector `y`. -/
def shiftedNorm {H : Type*} [NormedAddCommGroup H] (y x : H) : EReal := ((‖x - y‖ : ℝ) : EReal)
/-- Unapplied function-level formula for `shiftedNorm`. -/
theorem shiftedNorm_def {H : Type*} [NormedAddCommGroup H] (y : H) :
    shiftedNorm y = fun x ↦ ((‖x - y‖ : ℝ) : EReal) := by rfl
/-- Pointwise evaluation of `shiftedNorm`. -/
@[simp, grind =] theorem shiftedNorm_apply {H : Type*} [NormedAddCommGroup H] (y x : H) :
    shiftedNorm y x = ((‖x - y‖ : ℝ) : EReal) := by rfl
/-- Nonnegativity of `shiftedNorm y`. -/
theorem shiftedNorm_nonneg {H : Type*} [NormedAddCommGroup H] (y x : H) :
    0 ≤ shiftedNorm y x := by
  rw [shiftedNorm_apply, ← EReal.coe_zero, EReal.coe_le_coe_iff]; exact norm_nonneg (x - y)
/-- `shiftedNorm y` vanishes at `y`. -/
theorem shiftedNorm_self {H : Type*} [NormedAddCommGroup H] (y : H) :
    shiftedNorm y y = 0 := by simp [shiftedNorm_apply]
/-- `shiftedNorm y` is proper on every normed additive commutative group. -/
theorem isProper_shiftedNorm {H : Type*} [NormedAddCommGroup H] (y : H) :
    TauCeti.IsProper (shiftedNorm y) := TauCeti.isProper_coe (fun x : H ↦ ‖x - y‖)

/-- The real epigraph of `shiftedNorm y` is convex on any real normed space. -/
theorem convex_epigraph_shiftedNorm {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] (y : H) :
    Convex ℝ {p : H × ℝ | shiftedNorm y p.1 ≤ p.2} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  simp only [mem_ofPred_eq, shiftedNorm_apply, EReal.coe_le_coe_iff, Prod.fst_add, Prod.smul_fst,
    Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hp₁ hp₂ ⊢
  have hdecomp : a • p₁.1 + b • p₂.1 - y = a • (p₁.1 - y) + b • (p₂.1 - y) := calc
    a • p₁.1 + b • p₂.1 - y = a • p₁.1 + b • p₂.1 - (a + b) • y := by rw [hab, one_smul]
    _ = a • (p₁.1 - y) + b • (p₂.1 - y) := by rw [add_smul, smul_sub, smul_sub]; abel
  calc
    ‖a • p₁.1 + b • p₂.1 - y‖ = ‖a • (p₁.1 - y) + b • (p₂.1 - y)‖ := congrArg norm hdecomp
    _ ≤ ‖a • (p₁.1 - y)‖ + ‖b • (p₂.1 - y)‖ := norm_add_le _ _
    _ = a * ‖p₁.1 - y‖ + b * ‖p₂.1 - y‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ ≤ a * p₁.2 + b * p₂.2 := add_le_add (mul_le_mul_of_nonneg_left hp₁ ha)
      (mul_le_mul_of_nonneg_left hp₂ hb)
/-- Continuity of `shiftedNorm y` into `EReal`. -/
theorem continuous_shiftedNorm {H : Type*} [NormedAddCommGroup H] (y : H) :
    Continuous (shiftedNorm y) :=
  continuous_coe_real_ereal.comp (continuous_id.sub continuous_const).norm
/-- Lower semicontinuity of `shiftedNorm y`. -/
theorem lowerSemicontinuous_shiftedNorm {H : Type*} [NormedAddCommGroup H] (y : H) :
    LowerSemicontinuous (shiftedNorm y) := (continuous_shiftedNorm y).lowerSemicontinuous

/-- Explicit formula for the Legendre–Fenchel conjugate of `x ↦ ‖x - y‖` on a real inner product
space: `⟪y, w⟫` inside the closed unit ball `‖w‖ ≤ 1`, and `⊤` outside. -/
def shiftedNormConjugate {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (y w : H) : EReal :=
  if ‖w‖ ≤ 1 then ((⟪y, w⟫ : ℝ) : EReal) else ⊤
/-- Unapplied function-level formula for `shiftedNormConjugate`. -/
theorem shiftedNormConjugate_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (y : H) :
    shiftedNormConjugate y = fun w ↦ if ‖w‖ ≤ 1 then ((⟪y, w⟫ : ℝ) : EReal) else ⊤ := by rfl
/-- Inside the closed unit ball `‖w‖ ≤ 1`, `shiftedNormConjugate y w` evaluates to `⟪y, w⟫`. -/
@[simp, grind =] theorem shiftedNormConjugate_apply_of_norm_le_one {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (y : H) {w : H} (hw : ‖w‖ ≤ 1) :
    shiftedNormConjugate y w = ((⟪y, w⟫ : ℝ) : EReal) := by
  rw [shiftedNormConjugate_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd hw h
/-- Outside the closed unit ball (`1 < ‖w‖`), `shiftedNormConjugate y w` evaluates to `⊤`. -/
@[simp, grind =] theorem shiftedNormConjugate_apply_of_one_lt_norm {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (y : H) {w : H} (hw : 1 < ‖w‖) :
    shiftedNormConjugate y w = ⊤ := by
  rw [shiftedNormConjugate_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hw)
/-- `shiftedNormConjugate y` never takes the value `⊥`. -/
theorem shiftedNormConjugate_ne_bot {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (y w : H) : shiftedNormConjugate y w ≠ ⊥ := by
  rcases le_or_gt ‖w‖ 1 with hw | hw <;> simp [hw]
/-- `shiftedNormConjugate y` is proper: it avoids `⊥` everywhere and vanishes at `0`. -/
theorem isProper_shiftedNormConjugate {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (y : H) : TauCeti.IsProper (shiftedNormConjugate y) := by
  rw [TauCeti.isProper_iff]; exact ⟨shiftedNormConjugate_ne_bot y, 0, by simp⟩

/-- Convexity of the real epigraph of `shiftedNormConjugate y`, deduced directly from linearity
inside the closed unit ball and `⊤` outside. -/
theorem convex_epigraph_shiftedNormConjugate {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (y : H) :
    Convex ℝ {p : H × ℝ | shiftedNormConjugate y p.1 ≤ p.2} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  simp only [mem_ofPred_eq] at hp₁ hp₂ ⊢
  have hw₁ : ‖p₁.1‖ ≤ 1 := by
    by_contra h; rw [shiftedNormConjugate_apply_of_one_lt_norm y (not_le.mp h)] at hp₁
    exact EReal.coe_ne_top p₁.2 (top_le_iff.mp hp₁)
  have hw₂ : ‖p₂.1‖ ≤ 1 := by
    by_contra h; rw [shiftedNormConjugate_apply_of_one_lt_norm y (not_le.mp h)] at hp₂
    exact EReal.coe_ne_top p₂.2 (top_le_iff.mp hp₂)
  rw [shiftedNormConjugate_apply_of_norm_le_one y hw₁, EReal.coe_le_coe_iff] at hp₁
  rw [shiftedNormConjugate_apply_of_norm_le_one y hw₂, EReal.coe_le_coe_iff] at hp₂
  have hw : ‖a • p₁.1 + b • p₂.1‖ ≤ 1 := calc
    ‖a • p₁.1 + b • p₂.1‖ ≤ ‖a • p₁.1‖ + ‖b • p₂.1‖ := norm_add_le _ _
    _ = a * ‖p₁.1‖ + b * ‖p₂.1‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hw₁ ha)
      (mul_le_mul_of_nonneg_left hw₂ hb)
    _ = 1 := by linarith
  simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul,
    shiftedNormConjugate_apply_of_norm_le_one y hw, EReal.coe_le_coe_iff, inner_add_right,
    real_inner_smul_right]
  exact add_le_add (mul_le_mul_of_nonneg_left hp₁ ha) (mul_le_mul_of_nonneg_left hp₂ hb)

/-- The Legendre–Fenchel conjugate of `shiftedNorm y` with respect to `innerₗ H` equals
`shiftedNormConjugate y` at every dual vector `w`. -/
theorem fenchelConjugate_shiftedNorm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (y w : H) :
    TauCeti.fenchelConjugate (innerₗ H) (shiftedNorm y) w = shiftedNormConjugate y w := by
  rcases le_or_gt ‖w‖ 1 with hw | hw
  · rw [shiftedNormConjugate_apply_of_norm_le_one y hw]
    refine le_antisymm (TauCeti.fenchelConjugate_le (innerₗ H) fun x ↦ ?_) ?_
    · rw [innerₗ_apply_apply, shiftedNorm_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      have hsplit : ⟪x, w⟫ = ⟪x - y, w⟫ + ⟪y, w⟫ := by rw [← inner_add_left, sub_add_cancel]
      have hcs : ⟪x - y, w⟫ ≤ ‖x - y‖ := (real_inner_le_norm (x - y) w).trans
        ((mul_le_mul_of_nonneg_left hw (norm_nonneg _)).trans_eq (mul_one _))
      linarith
    · simpa [innerₗ_apply_apply] using
        TauCeti.sub_le_fenchelConjugate (innerₗ H) (shiftedNorm y) y w
  · rw [shiftedNormConjugate_apply_of_one_lt_norm y hw]
    suffices hforall : ∀ M : ℝ,
        (M : EReal) ≤ TauCeti.fenchelConjugate (innerₗ H) (shiftedNorm y) w by
      generalize hval : TauCeti.fenchelConjugate (innerₗ H) (shiftedNorm y) w = z at hforall
      induction z with
      | bot => exact absurd (le_bot_iff.mp (hforall 0)) (EReal.coe_ne_bot 0)
      | coe r => linarith [EReal.coe_le_coe_iff.mp (hforall (r + 1))]
      | top => rfl
    intro M
    have hw_pos : 0 < ‖w‖ := zero_lt_one.trans hw
    have hgap : 0 < ‖w‖ ^ 2 - ‖w‖ := by nlinarith
    let t : ℝ := max 0 ((M - ⟪y, w⟫) / (‖w‖ ^ 2 - ‖w‖))
    have ht0 : 0 ≤ t := le_max_left _ _
    have ht_ge : M - ⟪y, w⟫ ≤ t * (‖w‖ ^ 2 - ‖w‖) := (div_le_iff₀ hgap).mp (le_max_right _ _)
    have hstep := TauCeti.sub_le_fenchelConjugate (innerₗ H) (shiftedNorm y) (y + t • w) w
    rw [innerₗ_apply_apply, shiftedNorm_apply, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg ht0, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      ← EReal.coe_sub] at hstep
    exact le_trans (EReal.coe_le_coe_iff.mpr (by nlinarith)) hstep

/-- Function-level equality between the Legendre–Fenchel conjugate of `shiftedNorm y` and
`shiftedNormConjugate y`. -/
theorem fenchelConjugate_shiftedNorm_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (y : H) :
    TauCeti.fenchelConjugate (innerₗ H) (shiftedNorm y) = shiftedNormConjugate y :=
  funext (fenchelConjugate_shiftedNorm y)

/-- Lower semicontinuity of `shiftedNormConjugate y` on any real inner product space. -/
theorem lowerSemicontinuous_shiftedNormConjugate {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (y : H) : LowerSemicontinuous (shiftedNormConjugate y) := by
  rw [← fenchelConjugate_shiftedNorm_eq y]
  exact TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ (shiftedNorm y)

end ShiftedNormConjugate

/-! ### Proximal operator of the shifted-norm conjugate -/

section ProximalShiftedNormConjugate

private lemma complete_square_shiftedNormConjugate {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {γ : ℝ} (hγ : 0 < γ) (y z x : H) :
    ⟪y, x⟫ + ‖z - x‖ ^ 2 / (2 * γ) =
      (‖x - (z - γ • y)‖ ^ 2 - γ ^ 2 * ‖y‖ ^ 2 + 2 * γ * ⟪z, y⟫) / (2 * γ) := by
  have hnorm : ‖x - (z - γ • y)‖ ^ 2 =
      ‖z - x‖ ^ 2 + 2 * γ * (⟪y, x⟫ - ⟪z, y⟫) + γ ^ 2 * ‖y‖ ^ 2 := by
    rw [show x - (z - γ • y) = (x - z) + γ • y by abel, norm_add_sq_real, norm_sub_rev x z,
      real_inner_smul_right, inner_sub_left, real_inner_comm x y, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs]; ring
  rw [hnorm]; field_simp; ring

private lemma projClosedBall_zero_one_eq_inv_max_smul {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (u : H) :
    TauCeti.projClosedBall (0 : H) 1 u = (max 1 ‖u‖)⁻¹ • u := by
  rw [TauCeti.projClosedBall_def]; simp only [sub_zero, zero_add, one_div]
  split_ifs with hu
  · rw [max_eq_left hu, inv_one, one_smul]
  · rw [max_eq_right (le_of_not_ge hu)]

private lemma projClosedBall_mem_moreauYosidaResolvent_shiftedNormConjugate {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {γ : ℝ≥0} (hγ : 0 < γ) (y z : H) :
    TauCeti.projClosedBall (0 : H) 1 (z - (γ : ℝ) • y) ∈
      TauCeti.moreauYosidaResolvent (shiftedNormConjugate y) γ z := by
  rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]; intro x
  simp only [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hγ, dist_eq_norm]
  rcases le_or_gt ‖x‖ 1 with hx | hx
  · set u : H := z - (γ : ℝ) • y
    set p : H := TauCeti.projClosedBall (0 : H) 1 u
    have hp_mem : p ∈ Metric.closedBall (0 : H) 1 :=
      TauCeti.mem_closedBall_projClosedBall zero_le_one u
    have hp : ‖p‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hp_mem
    have hx_mem : x ∈ Metric.closedBall (0 : H) 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hx
    rw [shiftedNormConjugate_apply_of_norm_le_one y hp,
      shiftedNormConjugate_apply_of_norm_le_one y hx, ← EReal.coe_add, ← EReal.coe_add,
      EReal.coe_le_coe_iff]
    have hγ' : (0 : ℝ) < γ := NNReal.coe_pos.mpr hγ
    rw [complete_square_shiftedNormConjugate hγ' y z p,
      complete_square_shiftedNormConjugate hγ' y z x]
    have hproj := TauCeti.norm_projClosedBall_sub_sq_add_norm_sq_le (0 : H) 1 u hx_mem
    have hsq : ‖p - u‖ ^ 2 ≤ ‖x - u‖ ^ 2 := by
      rw [norm_sub_rev p u, norm_sub_rev x u]; linarith [sq_nonneg ‖p - x‖]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · rw [shiftedNormConjugate_apply_of_one_lt_norm y hx, EReal.top_add_coe]; exact le_top

/-- Proximal operator of `shiftedNormConjugate y` with positive parameter `γ`, expressed as
Euclidean closed-ball projection of `z - γ • y` onto the closed unit ball. -/
theorem proximalMap_shiftedNormConjugate {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {γ : ℝ≥0} (hγ : 0 < γ) (y z : H) :
    TauCeti.proximalMap (shiftedNormConjugate y) γ z =
      TauCeti.projClosedBall (0 : H) 1 (z - (γ : ℝ) • y) := by
  have hp := projClosedBall_mem_moreauYosidaResolvent_shiftedNormConjugate hγ y z
  exact TauCeti.subsingleton_moreauYosidaResolvent (isProper_shiftedNormConjugate y)
    (convex_epigraph_shiftedNormConjugate y) hγ z (TauCeti.proximalMap_mem_of_nonempty ⟨_, hp⟩) hp

/-- Closed-form radial scaling formula `(max 1 ‖z - γ • y‖)⁻¹ • (z - γ • y)` for the proximal
operator of `shiftedNormConjugate y`. -/
theorem proximalMap_shiftedNormConjugate_eq_div_max {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {γ : ℝ≥0} (hγ : 0 < γ) (y z : H) :
    TauCeti.proximalMap (shiftedNormConjugate y) γ z =
      (max 1 ‖z - (γ : ℝ) • y‖)⁻¹ • (z - (γ : ℝ) • y) := by
  rw [proximalMap_shiftedNormConjugate hγ y z, projClosedBall_zero_one_eq_inv_max_smul]

/-- Proximal operator of `TauCeti.fenchelConjugate (innerₗ H) (shiftedNorm y)` identified directly
with Euclidean unit-ball projection of `z - γ • y`. -/
theorem proximalMap_fenchelConjugate_shiftedNorm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {γ : ℝ≥0} (hγ : 0 < γ) (y z : H) :
    TauCeti.proximalMap (TauCeti.fenchelConjugate (innerₗ H) (shiftedNorm y)) γ z =
      TauCeti.projClosedBall (0 : H) 1 (z - (γ : ℝ) • y) := by
  rw [fenchelConjugate_shiftedNorm_eq y, proximalMap_shiftedNormConjugate hγ y z]

/-- Closed-form radial scaling formula for the proximal operator of
`TauCeti.fenchelConjugate (innerₗ H) (shiftedNorm y)`. -/
theorem proximalMap_fenchelConjugate_shiftedNorm_eq_div_max {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {γ : ℝ≥0} (hγ : 0 < γ) (y z : H) :
    TauCeti.proximalMap (TauCeti.fenchelConjugate (innerₗ H) (shiftedNorm y)) γ z =
      (max 1 ‖z - (γ : ℝ) • y‖)⁻¹ • (z - (γ : ℝ) • y) := by
  rw [fenchelConjugate_shiftedNorm_eq y, proximalMap_shiftedNormConjugate_eq_div_max hγ y z]

end ProximalShiftedNormConjugate

/-! ### Proximal operator of the `K`-simplex indicator and Lagrangian duality -/

section BoxSimplexProximal

private lemma min_max_zero_one_eq (t : ℝ) : min (max t 0) 1 = max 0 (min 1 t) := by
  rcases le_total t 0 with ht0 | ht0
  · have ht1 : t ≤ 1 := ht0.trans zero_le_one
    rw [max_eq_right ht0, min_eq_left zero_le_one, min_eq_right ht1, max_eq_left ht0]
  · rcases le_total t 1 with ht1 | ht1
    · rw [max_eq_left ht0, min_eq_left ht1, min_eq_right ht1, max_eq_right ht0]
    · rw [max_eq_left ht0, min_eq_right ht1, min_eq_left ht1, max_eq_right zero_le_one]

private lemma boxSimplexProj_mem_moreauYosidaResolvent_indicator {ι : Type*} [Fintype ι]
    {K : ℝ} (hne : (BoxProjection.uniformBoxSimplexSet (ι := ι) 0 1 K).Nonempty)
    {γ : ℝ≥0} (hγ : 0 < γ) (x : EuclideanSpace ℝ ι) :
    BoxProjection.boxSimplexProj (fun _ ↦ 0) (fun _ ↦ 1) K x ∈
      TauCeti.moreauYosidaResolvent
        (TauCeti.erealIndicator (BoxProjection.uniformBoxSimplexSet (ι := ι) 0 1 K)) γ x := by
  have hset := BoxProjection.uniformBoxSimplexSet_eq_boxSimplexSet (ι := ι) 0 1 K
  have hne' : (BoxProjection.boxSimplexSet (fun _ : ι ↦ (0 : ℝ)) (fun _ ↦ 1) K).Nonempty :=
    hset ▸ hne
  rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]; intro z
  simp only [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hγ, dist_eq_norm]
  by_cases hz : z ∈ BoxProjection.uniformBoxSimplexSet (ι := ι) 0 1 K
  · have hp : BoxProjection.boxSimplexProj (fun _ ↦ 0) (fun _ ↦ 1) K x ∈
        BoxProjection.uniformBoxSimplexSet (ι := ι) 0 1 K :=
      hset.symm ▸ BoxProjection.boxSimplexProj_mem hne' x
    rw [TauCeti.erealIndicator_of_mem hp, TauCeti.erealIndicator_of_mem hz, zero_add, zero_add,
      EReal.coe_le_coe_iff]
    have hz' : z ∈ BoxProjection.boxSimplexSet (fun _ : ι ↦ (0 : ℝ)) (fun _ ↦ 1) K := hset ▸ hz
    have hnorm := BoxProjection.norm_boxSimplexProj_sub_le_norm hne' x hz'
    have hsq : ‖x - BoxProjection.boxSimplexProj (fun _ ↦ 0) (fun _ ↦ 1) K x‖ ^ 2 ≤
        ‖x - z‖ ^ 2 := by
      rw [norm_sub_rev x _, norm_sub_rev x z]; exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    have hγ' : (0 : ℝ) < γ := NNReal.coe_pos.mpr hγ
    exact div_le_div_of_nonneg_right hsq (by positivity)
  · rw [TauCeti.erealIndicator_of_notMem hz, EReal.top_add_coe]; exact le_top

/-- The proximal operator of the indicator functional of the uniform box-constrained budget
hyperplane `BoxProjection.uniformBoxSimplexSet 0 1 K` equals the water-filling orthogonal
projection `BoxProjection.boxSimplexProj (fun _ ↦ 0) (fun _ ↦ 1) K`. -/
theorem proximalMap_erealIndicator_uniformBoxSimplexSet {ι : Type*} [Fintype ι] {K : ℝ}
    (hne : (BoxProjection.uniformBoxSimplexSet (ι := ι) 0 1 K).Nonempty)
    {γ : ℝ≥0} (hγ : 0 < γ) (x : EuclideanSpace ℝ ι) :
    TauCeti.proximalMap
        (TauCeti.erealIndicator (BoxProjection.uniformBoxSimplexSet (ι := ι) 0 1 K)) γ x =
      BoxProjection.boxSimplexProj (fun _ ↦ 0) (fun _ ↦ 1) K x := by
  have hp := boxSimplexProj_mem_moreauYosidaResolvent_indicator hne hγ x
  have hprop : TauCeti.IsProper
      (TauCeti.erealIndicator (BoxProjection.uniformBoxSimplexSet (ι := ι) 0 1 K)) :=
    TauCeti.isProper_erealIndicator_iff.mpr hne
  have hconv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ |
      TauCeti.erealIndicator (BoxProjection.uniformBoxSimplexSet (ι := ι) 0 1 K) p.1 ≤ p.2} := by
    rw [TauCeti.convex_epigraph_erealIndicator_iff,
      BoxProjection.uniformBoxSimplexSet_eq_boxSimplexSet]
    exact BoxProjection.convex_boxSimplexSet _ _ K
  exact TauCeti.subsingleton_moreauYosidaResolvent hprop hconv hγ x
    (TauCeti.proximalMap_mem_of_nonempty ⟨_, hp⟩) hp

/-- Water-filling dual-root representation of the proximal operator of the `K`-simplex indicator:
there exists `μBar : ℝ` solving `∑ i, min (max (x i - μBar) 0) 1 = K` such that the proximal point
is `i ↦ min (max (x i - μBar) 0) 1`. -/
theorem exists_waterFill_eq_proximalMap {ι : Type*} [Fintype ι] {K : ℝ}
    (hne : (BoxProjection.uniformBoxSimplexSet (ι := ι) 0 1 K).Nonempty)
    {γ : ℝ≥0} (hγ : 0 < γ) (x : EuclideanSpace ℝ ι) :
    ∃ μBar : ℝ, (∑ i : ι, min (max (x i - μBar) 0) 1 = K) ∧
      TauCeti.proximalMap
          (TauCeti.erealIndicator (BoxProjection.uniformBoxSimplexSet (ι := ι) 0 1 K)) γ x =
        WithLp.toLp 2 (fun i ↦ min (max (x i - μBar) 0) 1) := by
  have hset := BoxProjection.uniformBoxSimplexSet_eq_boxSimplexSet (ι := ι) 0 1 K
  obtain ⟨hlu, hlB, hBu⟩ := BoxProjection.boxSimplexSet_nonempty_iff.mp (hset ▸ hne)
  let μBar : ℝ := BoxProjection.waterFillDualRoot (fun _ ↦ 0) (fun _ ↦ 1) x K
  refine ⟨μBar, ?_, ?_⟩
  · have hsum := BoxProjection.waterFillSum_waterFillDualRoot hlu hlB hBu x
    rw [BoxProjection.waterFillSum_def] at hsum
    refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) hsum
    rw [BoxProjection.waterFillVec_apply, min_max_zero_one_eq]
  · rw [proximalMap_erealIndicator_uniformBoxSimplexSet hne hγ x,
      BoxProjection.boxSimplexProj_def]
    ext i; simp [μBar, BoxProjection.waterFillVec_apply, min_max_zero_one_eq]

/-- Partial Lagrangian `(1 / 2) * ‖z - x‖ ^ 2 + μ * (∑ i, z i - K)` dualizing the hyperplane
budget constraint `∑ i, z i = K` over the unit box `0 ≤ z ≤ 1`. -/
def uniformBoxSimplexLagrangian {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) (K : ℝ)
    (z : EuclideanSpace ℝ ι) (μ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖z - x‖ ^ 2 + μ * (∑ i, z i - K)
/-- Unapplied function-level formula for `uniformBoxSimplexLagrangian`. -/
theorem uniformBoxSimplexLagrangian_def {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) (K : ℝ) :
    uniformBoxSimplexLagrangian x K =
      fun z μ ↦ (1 / 2 : ℝ) * ‖z - x‖ ^ 2 + μ * (∑ i, z i - K) := by rfl
/-- Pointwise evaluation of `uniformBoxSimplexLagrangian`. -/
@[simp, grind =] theorem uniformBoxSimplexLagrangian_apply {ι : Type*} [Fintype ι]
    (x : EuclideanSpace ℝ ι) (K : ℝ) (z : EuclideanSpace ℝ ι) (μ : ℝ) :
    uniformBoxSimplexLagrangian x K z μ = (1 / 2 : ℝ) * ‖z - x‖ ^ 2 + μ * (∑ i, z i - K) := by rfl

private lemma coord_lagrangian_sub_waterFill {x_i z_i μ : ℝ} (hz0 : 0 ≤ z_i) (hz1 : z_i ≤ 1) :
    (1 / 2 : ℝ) * (z_i - min (max (x_i - μ) 0) 1) ^ 2 ≤
      ((1 / 2 : ℝ) * (z_i - x_i) ^ 2 + μ * z_i) -
        ((1 / 2 : ℝ) * (min (max (x_i - μ) 0) 1 - x_i) ^ 2 + μ * min (max (x_i - μ) 0) 1) := by
  set p_i := min (max (x_i - μ) 0) 1
  have hvi : ((x_i - μ) - p_i) * (z_i - p_i) ≤ 0 := by
    simp only [p_i]
    rcases le_total (x_i - μ) 0 with h0 | h0
    · rw [max_eq_right h0, min_eq_left zero_le_one]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    · rcases le_total (x_i - μ) 1 with h1 | h1
      · rw [max_eq_left h0, min_eq_left h1, sub_self, zero_mul]
      · rw [max_eq_left h0, min_eq_right h1]
        exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have hid : ((1 / 2 : ℝ) * (z_i - x_i) ^ 2 + μ * z_i) -
      ((1 / 2 : ℝ) * (p_i - x_i) ^ 2 + μ * p_i) - (1 / 2 : ℝ) * (z_i - p_i) ^ 2 =
      -(((x_i - μ) - p_i) * (z_i - p_i)) := by ring
  linarith

private lemma uniformBoxSimplexLagrangian_sub_waterFill {ι : Type*} [Fintype ι]
    (x z : EuclideanSpace ℝ ι) (K μ : ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1) :
    (1 / 2 : ℝ) * ‖z - WithLp.toLp 2 (fun i ↦ min (max (x i - μ) 0) 1)‖ ^ 2 ≤
      uniformBoxSimplexLagrangian x K z μ -
        uniformBoxSimplexLagrangian x K (WithLp.toLp 2 (fun i ↦ min (max (x i - μ) 0) 1)) μ := by
  set p : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i ↦ min (max (x i - μ) 0) 1)
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
    coord_lagrangian_sub_waterFill (x_i := x i) (z_i := z i) (μ := μ) (hz i).1 (hz i).2
  have hlhs : (∑ i : ι, (1 / 2 : ℝ) * (z i - p i) ^ 2) = (1 / 2 : ℝ) * ‖z - p‖ ^ 2 := by
    rw [← Finset.mul_sum, EuclideanSpace.real_norm_sq_eq]; simp [PiLp.sub_apply]
  have hrhs : (∑ i : ι, (((1 / 2 : ℝ) * (z i - x i) ^ 2 + μ * z i) -
        ((1 / 2 : ℝ) * (p i - x i) ^ 2 + μ * p i))) =
      uniformBoxSimplexLagrangian x K z μ - uniformBoxSimplexLagrangian x K p μ := by
    simp only [uniformBoxSimplexLagrangian_apply, EuclideanSpace.real_norm_sq_eq, PiLp.sub_apply,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  change (1 / 2 : ℝ) * ‖z - p‖ ^ 2 ≤
    uniformBoxSimplexLagrangian x K z μ - uniformBoxSimplexLagrangian x K p μ
  linarith

/-- Minimizing the partial Lagrangian `z ↦ uniformBoxSimplexLagrangian x K z μ` over the unit box
`{z | ∀ i, 0 ≤ z i ∧ z i ≤ 1}` uniquely selects the componentwise clipped vector
`i ↦ min (max (x i - μ) 0) 1`. -/
theorem isMinOn_uniformBoxSimplexLagrangian_iff {ι : Type*} [Fintype ι]
    (x zBar : EuclideanSpace ℝ ι) (K μ : ℝ) :
    ((∀ i, 0 ≤ zBar i ∧ zBar i ≤ 1) ∧
        IsMinOn (fun z ↦ uniformBoxSimplexLagrangian x K z μ)
          {z | ∀ i, 0 ≤ z i ∧ z i ≤ 1} zBar) ↔
      zBar = WithLp.toLp 2 (fun i ↦ min (max (x i - μ) 0) 1) := by
  set p : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i ↦ min (max (x i - μ) 0) 1)
  have hp_box : ∀ i, 0 ≤ p i ∧ p i ≤ 1 := fun i ↦ by
    change 0 ≤ min (max (x i - μ) 0) 1 ∧ min (max (x i - μ) 0) 1 ≤ 1
    exact ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩
  constructor
  · rintro ⟨hz_box, hmin⟩
    have hle : uniformBoxSimplexLagrangian x K zBar μ ≤ uniformBoxSimplexLagrangian x K p μ :=
      isMinOn_iff.mp hmin p hp_box
    have hgap := uniformBoxSimplexLagrangian_sub_waterFill x zBar K μ hz_box
    have hsq : ‖zBar - p‖ ^ 2 ≤ 0 := by linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp
      (le_antisymm (by nlinarith [norm_nonneg (zBar - p)]) (norm_nonneg _)))
  · rintro rfl
    refine ⟨hp_box, isMinOn_iff.mpr fun z hz ↦ ?_⟩
    linarith [uniformBoxSimplexLagrangian_sub_waterFill x z K μ hz, sq_nonneg ‖z - p‖]

/-- Saddle-point inequalities for `uniformBoxSimplexLagrangian` at the primal projection
`boxSimplexProj` and dual water-filling root `waterFillDualRoot`, together with the `TauCeti`
restricted Lagrangian saddle certificate on `BoxProjection.budgetHyperplane K`. -/
theorem isSaddle_uniformBoxSimplexLagrangian {ι : Type*} [Fintype ι] {K : ℝ}
    (hne : (BoxProjection.uniformBoxSimplexSet (ι := ι) 0 1 K).Nonempty)
    (x : EuclideanSpace ℝ ι) :
    let zBar := BoxProjection.boxSimplexProj (fun _ ↦ 0) (fun _ ↦ 1) K x
    let μBar := BoxProjection.waterFillDualRoot (fun _ ↦ 0) (fun _ ↦ 1) x K
    (∀ μ : ℝ, uniformBoxSimplexLagrangian x K zBar μ ≤
        uniformBoxSimplexLagrangian x K zBar μBar) ∧
      (∀ z : EuclideanSpace ℝ ι, (∀ i, 0 ≤ z i ∧ z i ≤ 1) →
        uniformBoxSimplexLagrangian x K zBar μBar ≤
          uniformBoxSimplexLagrangian x K z μBar) ∧
      TauCeti.IsLagrangianSaddleOn (BoxProjection.budgetHyperplane K)
        (fun y ↦ (1 / 2 : ℝ) * ‖y - x‖ ^ 2)
        (BoxProjection.boxIneqConstraint (fun _ ↦ 0) (fun _ ↦ 1)) zBar
        (Sum.elim (BoxProjection.waterFillLowerMult (fun _ ↦ 0) x μBar)
          (BoxProjection.waterFillUpperMult (fun _ ↦ 1) x μBar)) := by
  have hset := BoxProjection.uniformBoxSimplexSet_eq_boxSimplexSet (ι := ι) 0 1 K
  have hne' : (BoxProjection.boxSimplexSet (fun _ : ι ↦ (0 : ℝ)) (fun _ ↦ 1) K).Nonempty :=
    hset ▸ hne
  set zBar := BoxProjection.boxSimplexProj (fun _ ↦ 0) (fun _ ↦ 1) K x
  set μBar := BoxProjection.waterFillDualRoot (fun _ ↦ 0) (fun _ ↦ 1) x K
  have hz_mem : zBar ∈ BoxProjection.boxSimplexSet (fun _ ↦ 0) (fun _ ↦ 1) K :=
    BoxProjection.boxSimplexProj_mem hne' x
  have hz_eq : zBar = WithLp.toLp 2 (fun i ↦ min (max (x i - μBar) 0) 1) := by
    ext i; simp [zBar, μBar, BoxProjection.boxSimplexProj_apply, min_max_zero_one_eq]
  refine ⟨fun μ ↦ by simp [uniformBoxSimplexLagrangian_apply, hz_mem.2], fun z hz ↦ ?_,
    BoxProjection.isLagrangianSaddleOn_boxSimplexProj hne' x⟩
  exact isMinOn_iff.mp
    (((isMinOn_uniformBoxSimplexLagrangian_iff x zBar K μBar).mpr hz_eq).2) z hz

/-- Necessary and sufficient Lagrangian optimality characterization for orthogonal projection onto
the `K`-simplex: `zBar` equals `boxSimplexProj (fun _ ↦ 0) (fun _ ↦ 1) K x` if and only if there
exists a Lagrange multiplier `μBar : ℝ` such that `zBar` minimizes
`z ↦ uniformBoxSimplexLagrangian x K z μBar` over the unit box `0 ≤ z ≤ 1` and satisfies the
hyperplane budget `∑ i, zBar i = K`. -/
theorem boxSimplexProj_eq_iff_lagrangian {ι : Type*} [Fintype ι] {K : ℝ}
    (hne : (BoxProjection.uniformBoxSimplexSet (ι := ι) 0 1 K).Nonempty)
    (x zBar : EuclideanSpace ℝ ι) :
    zBar = BoxProjection.boxSimplexProj (fun _ ↦ 0) (fun _ ↦ 1) K x ↔
      ∃ μBar : ℝ, (∀ i, 0 ≤ zBar i ∧ zBar i ≤ 1) ∧
        IsMinOn (fun z ↦ uniformBoxSimplexLagrangian x K z μBar)
          {z | ∀ i, 0 ≤ z i ∧ z i ≤ 1} zBar ∧
        ∑ i, zBar i = K := by
  have hset := BoxProjection.uniformBoxSimplexSet_eq_boxSimplexSet (ι := ι) 0 1 K
  have hne' : (BoxProjection.boxSimplexSet (fun _ : ι ↦ (0 : ℝ)) (fun _ ↦ 1) K).Nonempty :=
    hset ▸ hne
  constructor
  · rintro rfl
    let μBar := BoxProjection.waterFillDualRoot (fun _ ↦ 0) (fun _ ↦ 1) x K
    have hz_mem := BoxProjection.boxSimplexProj_mem hne' x
    have hz_eq : BoxProjection.boxSimplexProj (fun _ ↦ 0) (fun _ ↦ 1) K x =
        WithLp.toLp 2 (fun i ↦ min (max (x i - μBar) 0) 1) := by
      ext i; simp [μBar, BoxProjection.boxSimplexProj_apply, min_max_zero_one_eq]
    obtain ⟨hbox, hmin⟩ := (isMinOn_uniformBoxSimplexLagrangian_iff x _ K μBar).mpr hz_eq
    exact ⟨μBar, hbox, hmin, hz_mem.2⟩
  · rintro ⟨μBar, hbox, hmin, hsum⟩
    have hz_feas : zBar ∈ BoxProjection.boxSimplexSet (fun _ ↦ 0) (fun _ ↦ 1) K := ⟨hbox, hsum⟩
    set p := BoxProjection.boxSimplexProj (fun _ ↦ 0) (fun _ ↦ 1) K x
    have hp_feas : p ∈ BoxProjection.boxSimplexSet (fun _ ↦ 0) (fun _ ↦ 1) K :=
      BoxProjection.boxSimplexProj_mem hne' x
    have hp_sum : ∑ i, p i = K := hp_feas.2
    have hle_lag := isMinOn_iff.mp hmin p hp_feas.1
    simp only [uniformBoxSimplexLagrangian_apply, hsum, hp_sum, sub_self, mul_zero,
      add_zero] at hle_lag
    exact BoxProjection.eq_boxSimplexProj_of_norm_sub_le hne' hz_feas
      (le_of_sq_le_sq (by linarith) (norm_nonneg _))

end BoxSimplexProximal

/-! ### Water-filling dual residual and its Newton derivative -/

section WaterFillDerivative

/-- Dual scalar residual `φ(μ) = ∑ i, min (max (x i - μ) 0) 1 - K` whose roots characterize the
water-filling Lagrange multiplier. -/
def waterFillResidual {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) (K μ : ℝ) : ℝ :=
  ∑ i : ι, min (max (x i - μ) 0) 1 - K
/-- Unapplied function-level formula for `waterFillResidual`. -/
theorem waterFillResidual_def {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) (K : ℝ) :
    waterFillResidual x K = fun μ ↦ ∑ i : ι, min (max (x i - μ) 0) 1 - K := by rfl
/-- Pointwise evaluation of `waterFillResidual`. -/
@[simp, grind =] theorem waterFillResidual_apply {ι : Type*} [Fintype ι]
    (x : EuclideanSpace ℝ ι) (K μ : ℝ) :
    waterFillResidual x K μ = ∑ i : ι, min (max (x i - μ) 0) 1 - K := by rfl

/-- Bridge from `waterFillResidual` to `BoxProjection.waterFillSum`. -/
theorem waterFillResidual_eq_waterFillSum_sub {ι : Type*} [Fintype ι]
    (x : EuclideanSpace ℝ ι) (K μ : ℝ) :
    waterFillResidual x K μ = BoxProjection.waterFillSum (fun _ ↦ 0) (fun _ ↦ 1) x μ - K := by
  rw [waterFillResidual_apply, BoxProjection.waterFillSum_def]; congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [BoxProjection.waterFillVec_apply, min_max_zero_one_eq]

/-- `waterFillResidual x K` is antitone (non-increasing) in the dual variable `μ`. -/
theorem antitone_waterFillResidual {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) (K : ℝ) :
    Antitone (waterFillResidual x K) := fun μ₁ μ₂ hle ↦ by
  rw [waterFillResidual_eq_waterFillSum_sub, waterFillResidual_eq_waterFillSum_sub]
  exact sub_le_sub_right (BoxProjection.waterFillSum_antitone (fun _ ↦ 0) (fun _ ↦ 1) x hle) K

/-- Under feasibility of `uniformBoxSimplexSet 0 1 K`, `waterFillDualRoot` is an exact root of
`waterFillResidual x K`. -/
theorem waterFillResidual_waterFillDualRoot {ι : Type*} [Fintype ι] {K : ℝ}
    (hne : (BoxProjection.uniformBoxSimplexSet (ι := ι) 0 1 K).Nonempty)
    (x : EuclideanSpace ℝ ι) :
    waterFillResidual x K (BoxProjection.waterFillDualRoot (fun _ ↦ 0) (fun _ ↦ 1) x K) = 0 := by
  have hset := BoxProjection.uniformBoxSimplexSet_eq_boxSimplexSet (ι := ι) 0 1 K
  obtain ⟨hlu, hlB, hBu⟩ := BoxProjection.boxSimplexSet_nonempty_iff.mp (hset ▸ hne)
  rw [waterFillResidual_eq_waterFillSum_sub,
    BoxProjection.waterFillSum_waterFillDualRoot hlu hlB hBu x, sub_self]

/-- Active interval index set `I(μ) = {i : ι | 0 ≤ x i - μ ∧ x i - μ ≤ 1}` of coordinates lying in
the linear ramp of `min (max (x i - μ) 0) 1`. -/
def activeIntervalIndices {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) (μ : ℝ) : Finset ι :=
  Finset.univ.filter fun i ↦ 0 ≤ x i - μ ∧ x i - μ ≤ 1

/-- Unapplied formula for `activeIntervalIndices`. -/
theorem activeIntervalIndices_def {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) (μ : ℝ) :
    activeIntervalIndices x μ = Finset.univ.filter fun i ↦ 0 ≤ x i - μ ∧ x i - μ ≤ 1 := by rfl

/-- Membership in `activeIntervalIndices x μ` holds iff `0 ≤ x i - μ ∧ x i - μ ≤ 1`. -/
@[simp, grind =] theorem mem_activeIntervalIndices_iff {ι : Type*} [Fintype ι]
    {x : EuclideanSpace ℝ ι} {μ : ℝ} {i : ι} :
    i ∈ activeIntervalIndices x μ ↔ 0 ≤ x i - μ ∧ x i - μ ≤ 1 := by
  simp [activeIntervalIndices_def]

private lemma hasDerivAt_clipped_sub_of_ne {a μ : ℝ} (h0 : μ ≠ a) (h1 : μ ≠ a - 1) :
    HasDerivAt (fun t : ℝ ↦ min (max (a - t) 0) 1)
      (if 0 ≤ a - μ ∧ a - μ ≤ 1 then (-1 : ℝ) else 0) μ := by
  rcases lt_or_gt_of_ne h0 with hlt0 | hgt0
  · rcases lt_or_gt_of_ne h1 with hlt1 | hgt1
    · have hnot : ¬ (0 ≤ a - μ ∧ a - μ ≤ 1) := fun h ↦ by linarith [h.2]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
      have hev : (fun t : ℝ ↦ min (max (a - t) 0) 1) =ᶠ[𝓝 μ] fun _ ↦ (1 : ℝ) := by
        filter_upwards [Iio_mem_nhds hlt1] with t ht
        have h_one : 1 < a - t := by linarith [mem_Iio.mp ht]
        rw [max_eq_left (zero_le_one.trans h_one.le), min_eq_right h_one.le]
      exact (hasDerivAt_const μ (1 : ℝ)).congr_of_eventuallyEq hev
    · have hmem : 0 ≤ a - μ ∧ a - μ ≤ 1 := ⟨by linarith, by linarith⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hmem h]
      have hev : (fun t : ℝ ↦ min (max (a - t) 0) 1) =ᶠ[𝓝 μ] fun t ↦ a - t := by
        filter_upwards [Ioo_mem_nhds hgt1 hlt0] with t ht
        rw [max_eq_left (by linarith [ht.2]), min_eq_left (by linarith [ht.1])]
      exact ((hasDerivAt_id μ).const_sub a).congr_of_eventuallyEq hev
  · have hnot : ¬ (0 ≤ a - μ ∧ a - μ ≤ 1) := fun h ↦ by linarith [h.1]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
    have hev : (fun t : ℝ ↦ min (max (a - t) 0) 1) =ᶠ[𝓝 μ] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hgt0] with t ht
      rw [max_eq_right (by linarith [mem_Ioi.mp ht]), min_eq_left zero_le_one]
    exact (hasDerivAt_const μ (0 : ℝ)).congr_of_eventuallyEq hev

/-- Away from the kink points `μ = x i` and `μ = x i - 1`, `waterFillResidual x K` is
differentiable at `μ` with derivative `-((activeIntervalIndices x μ).card : ℝ)`. -/
theorem hasDerivAt_waterFillResidual {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) (K μ : ℝ)
    (hreg : ∀ i : ι, μ ≠ x i ∧ μ ≠ x i - 1) :
    HasDerivAt (waterFillResidual x K) (-((activeIntervalIndices x μ).card : ℝ)) μ := by
  classical
  have hsum : HasDerivAt (fun t : ℝ ↦ ∑ i : ι, min (max (x i - t) 0) 1)
      (∑ i : ι, if i ∈ activeIntervalIndices x μ then (-1 : ℝ) else 0) μ := by
    simpa only [mem_activeIntervalIndices_iff] using
      HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
        hasDerivAt_clipped_sub_of_ne (hreg i).1 (hreg i).2
  have hcard : (∑ i : ι, if i ∈ activeIntervalIndices x μ then (-1 : ℝ) else 0) =
      -((activeIntervalIndices x μ).card : ℝ) := by
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_neg_one]
  rw [← hcard, waterFillResidual_def]; exact hsum.sub_const K

/-- Value of `deriv (waterFillResidual x K) μ` at any regular point `μ ∉ {x i, x i - 1}`. -/
theorem deriv_waterFillResidual {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) (K μ : ℝ)
    (hreg : ∀ i : ι, μ ≠ x i ∧ μ ≠ x i - 1) :
    deriv (waterFillResidual x K) μ = -((activeIntervalIndices x μ).card : ℝ) :=
  (hasDerivAt_waterFillResidual x K μ hreg).deriv

end WaterFillDerivative

/-! ### Non-vacuous finite-dimensional witnesses -/

section Witnesses

/-- Concrete `Fin 2` witness exercising both branches of `proximalMap_shiftedNormConjugate`
(strictly inside and strictly outside the closed unit ball) for positive step size `γ = 1`. -/
theorem exists_proximalMap_shiftedNormConjugate_fin2_witness :
    let y : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 0]
    let zIn : EuclideanSpace ℝ (Fin 2) := !₂[(3 / 2 : ℝ), 0]
    let zOut : EuclideanSpace ℝ (Fin 2) := !₂[(4 : ℝ), 4]
    TauCeti.proximalMap (shiftedNormConjugate y) 1 zIn = !₂[(1 / 2 : ℝ), 0] ∧
      TauCeti.proximalMap (shiftedNormConjugate y) 1 zOut = !₂[(3 / 5 : ℝ), 4 / 5] := by
  intro y zIn zOut
  have h1 : (0 : ℝ≥0) < 1 := zero_lt_one
  rw [proximalMap_shiftedNormConjugate_eq_div_max h1 y zIn,
    proximalMap_shiftedNormConjugate_eq_div_max h1 y zOut]
  simp only [NNReal.coe_one]
  have hdiff_in : zIn - (1 : ℝ) • y = !₂[(1 / 2 : ℝ), 0] := by
    ext i; fin_cases i
    · simp [zIn, y]; norm_num
    · simp [zIn, y]
  have hdiff_out : zOut - (1 : ℝ) • y = !₂[(3 : ℝ), 4] := by
    ext i; fin_cases i
    · simp [zOut, y]; norm_num
    · simp [zOut, y]
  rw [hdiff_in, hdiff_out]
  have hnorm_in : ‖(!₂[(1 / 2 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 / 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2), EuclideanSpace.norm_eq]
    congr 1; simp [Fin.sum_univ_two]
  have hnorm_out : ‖(!₂[(3 : ℝ), 4] : EuclideanSpace ℝ (Fin 2))‖ = 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5), EuclideanSpace.norm_eq]
    congr 1; simp [Fin.sum_univ_two]; norm_num
  rw [hnorm_in, hnorm_out, max_eq_left (by norm_num : (1 / 2 : ℝ) ≤ 1),
    max_eq_right (by norm_num : (1 : ℝ) ≤ 5)]
  exact ⟨by ext i; fin_cases i <;> simp, by ext i; fin_cases i <;> simp <;> norm_num⟩

/-- Concrete `Fin 3` witness exhibiting all three clipping regimes (`> 1`, `∈ (0, 1)`, `< 0`)
simultaneously in `proximalMap_erealIndicator_uniformBoxSimplexSet` and
`hasDerivAt_waterFillResidual` with negative derivative `-1`. -/
theorem exists_waterFill_proximal_and_deriv_fin3_witness :
    let x : EuclideanSpace ℝ (Fin 3) := !₂[(2 : ℝ), 1 / 2, -1]
    let K : ℝ := 3 / 2
    (BoxProjection.uniformBoxSimplexSet (ι := Fin 3) 0 1 K).Nonempty ∧
      TauCeti.proximalMap
          (TauCeti.erealIndicator (BoxProjection.uniformBoxSimplexSet (ι := Fin 3) 0 1 K)) 1 x =
        !₂[(1 : ℝ), 1 / 2, 0] ∧
      (activeIntervalIndices x 0).card = 1 ∧
      HasDerivAt (waterFillResidual x K) (-1) 0 := by
  intro x K
  have hne : (BoxProjection.uniformBoxSimplexSet (ι := Fin 3) 0 1 K).Nonempty := by
    rw [BoxProjection.uniformBoxSimplexSet_nonempty_iff]; simp [K]; norm_num
  have hsum : BoxProjection.waterFillSum (fun _ : Fin 3 ↦ (0 : ℝ)) (fun _ ↦ 1) x 0 = K := by
    simp [BoxProjection.waterFillSum_def, BoxProjection.waterFillVec_apply, Fin.sum_univ_three,
      x, K]; norm_num
  have hproj : BoxProjection.boxSimplexProj (fun _ : Fin 3 ↦ (0 : ℝ)) (fun _ ↦ 1) K x =
      !₂[(1 : ℝ), 1 / 2, 0] := by
    rw [← BoxProjection.waterFillVec_eq_boxSimplexProj (fun _ ↦ zero_le_one) hsum]
    ext i; fin_cases i
    · simp [BoxProjection.waterFillVec_apply, x]
    · simp [BoxProjection.waterFillVec_apply, x]; norm_num
    · simp [BoxProjection.waterFillVec_apply, x]
  have hact : activeIntervalIndices x 0 = ({1} : Finset (Fin 3)) := by
    ext i; fin_cases i
    · simp [mem_activeIntervalIndices_iff, x]
    · simp [mem_activeIntervalIndices_iff, x]; norm_num
    · simp [mem_activeIntervalIndices_iff, x]
  have hreg : ∀ i : Fin 3, (0 : ℝ) ≠ x i ∧ (0 : ℝ) ≠ x i - 1 := by
    intro i; fin_cases i
    · simp [x]; norm_num
    · simp [x]; norm_num
    · simp [x]; norm_num
  refine ⟨hne, ?_, ?_, ?_⟩
  · rw [proximalMap_erealIndicator_uniformBoxSimplexSet hne zero_lt_one x, hproj]
  · rw [hact]; rfl
  · simpa [hact] using hasDerivAt_waterFillResidual x K 0 hreg

end Witnesses

end Papers.arxiv_2012_04551

end
end
