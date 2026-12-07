module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Orizon P. Ferreira, Max V. Lemes, Leandro
   F. Prudente, "On the inexact scaled gradient projection method", arXiv:2106.04786,
   https://arxiv.org/abs/2106.04786. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_04786.Preliminaries

import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Exact Weighted Metric Projection onto Closed Convex Sets

Formalization of the exact weighted metric projection properties in Section 2.1 (`Sec:SubInexProj`)
of O. P. Ferreira, M. V. Lemes, and L. F. Prudente, *"On the inexact scaled gradient projection
method"* (`arXiv:2106.04786v1`), covering:

- Definition of `exactProj C D v` via `MonotoneOperator.metricProj`, feasibility (`exactProj_mem`),
  variational inequality (`exactProj_vi`, `exactProj_eq_iff_vi` for Lemma 3),
  and quadratic optimality characterization (`exactProj_eq_iff_isMinOn` for Eq. (5)).
- Pythagorean inequality (`exactProj_weightedNorm_sq_add_le`) and projection bounds.
- Continuity and Lipschitz properties (Remark 1): $D$-nonexpansiveness
  (`exactProj_weightedNorm_nonexpansive`), $\mu$-Lipschitz continuity (`norm_exactProj_sub_le`,
  `exactProj_lipschitzWith`), and joint continuity in $(D, z)$ (`tendsto_exactProj_of_tendsto`).

## Main declarations

- `Papers.arxiv_2106_04786.exactProj`, `Papers.arxiv_2106_04786.exactProj_eq_iff_vi`,
  `Papers.arxiv_2106_04786.exactProj_eq_iff_isMinOn`.
- `Papers.arxiv_2106_04786.exactProj_weightedNorm_sq_add_le`,
  `Papers.arxiv_2106_04786.exactProj_weightedNorm_nonexpansive`,
  `Papers.arxiv_2106_04786.norm_exactProj_sub_le`,
  `Papers.arxiv_2106_04786.exactProj_lipschitzWith`,
  `Papers.arxiv_2106_04786.tendsto_exactProj_of_tendsto`.

## Source correspondence

- `SGPMNonMon4Junho2021.tex` (`arXiv:2106.04786v1`), Section 2.1:
  - Eq. (5) (`SGPMNonMon4Junho2021.tex:154–156`): `exactProj`, `exactProj_eq_iff_isMinOn`.
  - Lemma 3 (`SGPMNonMon4Junho2021.tex:159–161`): `exactProj_eq_iff_vi`.
  - Remark 1 (`SGPMNonMon4Junho2021.tex:163–165`): `exactProj_weightedNorm_nonexpansive`,
    `norm_exactProj_sub_le`, `exactProj_lipschitzWith`, `tendsto_exactProj_of_tendsto`.

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped BigOperators InnerProductSpace Matrix MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2106_04786

variable {n : ℕ}

/-! ### Exact Weighted Metric Projection (Eq. (5), Lemma 3, Remark 1) -/

section ExactProjection

/-- Exact $D$-weighted metric projection $\mathcal{P}_C^D(v) = \arg\min_{z \in C} \|z - v\|_D^2$.
-/
@[nolint defsWithUnderscore]
noncomputable def exactProj (C : Set (EuclideanSpace ℝ (Fin n))) (D : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  MonotoneOperator.metricProj (Matrix.toEuclideanCLM (𝕜 := ℝ) D) C v

theorem exactProj_def (C : Set (EuclideanSpace ℝ (Fin n))) (D : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    exactProj C D v = MonotoneOperator.metricProj (Matrix.toEuclideanCLM (𝕜 := ℝ) D) C v := by
  rfl

/-- The exact $D$-weighted projection of `v` onto nonempty closed convex `C` lies in `C`. -/
theorem exactProj_mem {μ : ℝ} (hμ : 1 ≤ μ) {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : D ∈ scaledMatrixSet n μ) {C : Set (EuclideanSpace ℝ (Fin n))} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (v : EuclideanSpace ℝ (Fin n)) :
    exactProj C D v ∈ C :=
  MonotoneOperator.metricProj_mem (isMetricOperator_toEuclideanCLM hμ hD) hC_ne hC_closed hC_conv v

/-- Variational inequality satisfied by `exactProj C D v` on nonempty closed convex `C`. -/
theorem exactProj_vi {μ : ℝ} (hμ : 1 ≤ μ) {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : D ∈ scaledMatrixSet n μ) {C : Set (EuclideanSpace ℝ (Fin n))} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (v : EuclideanSpace ℝ (Fin n)) :
    ∀ y ∈ C, ⟪D.toEuclideanLin (v - exactProj C D v), y - exactProj C D v⟫_ℝ ≤ 0 := by
  simpa only [exactProj_def, Matrix.toEuclideanCLM_apply] using
    (MonotoneOperator.metricProj_spec (isMetricOperator_toEuclideanCLM hμ hD)
      hC_ne hC_closed hC_conv v).2

/-- Variational inequality characterization of the exact $D$-weighted metric projection. -/
theorem exactProj_eq_iff_vi {μ : ℝ} (hμ : 1 ≤ μ) {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : D ∈ scaledMatrixSet n μ) {C : Set (EuclideanSpace ℝ (Fin n))} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (v w : EuclideanSpace ℝ (Fin n)) :
    w = exactProj C D v ↔ w ∈ C ∧ ∀ y ∈ C, ⟪D.toEuclideanLin (v - w), y - w⟫_ℝ ≤ 0 := by
  constructor
  · rintro rfl
    exact ⟨exactProj_mem hμ hD hC_ne hC_closed hC_conv v,
      exactProj_vi hμ hD hC_ne hC_closed hC_conv v⟩
  · rintro ⟨hw_mem, hw_vi⟩
    set p := exactProj C D v
    have hp_mem : p ∈ C := exactProj_mem hμ hD hC_ne hC_closed hC_conv v
    have hp_vi := exactProj_vi hμ hD hC_ne hC_closed hC_conv v w hw_mem
    have hw_vi' := hw_vi p hp_mem
    have hD_pos := posDef_of_mem_scaledMatrixSet hμ hD
    have hsum : ⟪D.toEuclideanLin (w - p), w - p⟫_ℝ ≤ 0 := by
      have hid : D.toEuclideanLin (w - p) =
          D.toEuclideanLin (v - p) - D.toEuclideanLin (v - w) := by
        rw [← map_sub]; congr 1; abel
      have hneg : -⟪D.toEuclideanLin (v - w), w - p⟫_ℝ = ⟪D.toEuclideanLin (v - w), p - w⟫_ℝ := by
        rw [show p - w = -(w - p) by abel, inner_neg_right]
      rw [hid, inner_sub_left, sub_eq_add_neg, hneg]
      linarith
    have hwn_sq : Matrix.weightedNorm D (w - p) ^ 2 ≤ 0 := by
      rw [Matrix.weightedNorm_sq_of_posSemidef hD_pos.posSemidef,
        Matrix.inner_toEuclideanLin_comm hD_pos.isHermitian]
      exact hsum
    have hwn0 : Matrix.weightedNorm D (w - p) = 0 := by
      nlinarith [Matrix.weightedNorm_nonneg D (w - p)]
    exact sub_eq_zero.mp ((Matrix.weightedNorm_eq_zero_iff_of_posDef hD_pos).mp hwn0)

/-- Pythagorean lower bound for the exact $D$-projection onto a convex set. -/
theorem exactProj_weightedNorm_sq_add_le {μ : ℝ} (hμ : 1 ≤ μ) {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : D ∈ scaledMatrixSet n μ) {C : Set (EuclideanSpace ℝ (Fin n))} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (v : EuclideanSpace ℝ (Fin n))
    {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ C) :
    Matrix.weightedNorm D (exactProj C D v - w) ^ 2 +
      Matrix.weightedNorm D (exactProj C D v - v) ^ 2 ≤ Matrix.weightedNorm D (v - w) ^ 2 := by
  have hD_psd := (posDef_of_mem_scaledMatrixSet hμ hD).posSemidef
  have hcos := two_mul_inner_toEuclideanLin_sub hD_psd v (exactProj C D v) w
  have hvi := exactProj_vi hμ hD hC_ne hC_closed hC_conv v w hw
  linarith

/-- Squared $D$-distance optimality of `exactProj C D v` over `w ∈ C`. -/
theorem exactProj_weightedNorm_sq_le {μ : ℝ} (hμ : 1 ≤ μ) {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : D ∈ scaledMatrixSet n μ) {C : Set (EuclideanSpace ℝ (Fin n))} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (v : EuclideanSpace ℝ (Fin n))
    {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ C) :
    Matrix.weightedNorm D (exactProj C D v - v) ^ 2 ≤ Matrix.weightedNorm D (w - v) ^ 2 := by
  have h := exactProj_weightedNorm_sq_add_le hμ hD hC_ne hC_closed hC_conv v hw
  rw [show v - w = -(w - v) by abel, Matrix.weightedNorm_neg] at h
  linarith [sq_nonneg (Matrix.weightedNorm D (exactProj C D v - w))]

/-- $D$-distance optimality of `exactProj C D v` over `w ∈ C`. -/
theorem exactProj_weightedNorm_le {μ : ℝ} (hμ : 1 ≤ μ) {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : D ∈ scaledMatrixSet n μ) {C : Set (EuclideanSpace ℝ (Fin n))} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (v : EuclideanSpace ℝ (Fin n))
    {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ C) :
    Matrix.weightedNorm D (exactProj C D v - v) ≤ Matrix.weightedNorm D (w - v) := by
  have h := exactProj_weightedNorm_sq_le hμ hD hC_ne hC_closed hC_conv v hw
  nlinarith [Matrix.weightedNorm_nonneg D (exactProj C D v - v),
    Matrix.weightedNorm_nonneg D (w - v)]

/-- Squared $D$-distance minimization characterization of `exactProj`. -/
theorem exactProj_eq_iff_isMinOn {μ : ℝ} (hμ : 1 ≤ μ) {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : D ∈ scaledMatrixSet n μ) {C : Set (EuclideanSpace ℝ (Fin n))} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (v w : EuclideanSpace ℝ (Fin n)) :
    w = exactProj C D v ↔
      w ∈ C ∧ IsMinOn (fun z ↦ Matrix.weightedNorm D (z - v) ^ 2) C w := by
  constructor
  · rintro rfl
    refine ⟨exactProj_mem hμ hD hC_ne hC_closed hC_conv v, ?_⟩
    rw [isMinOn_iff]
    intro z hz
    exact exactProj_weightedNorm_sq_le hμ hD hC_ne hC_closed hC_conv v hz
  · rintro ⟨hw_mem, hw_min⟩
    have hle := isMinOn_iff.mp hw_min (exactProj C D v)
      (exactProj_mem hμ hD hC_ne hC_closed hC_conv v)
    have hpyth := exactProj_weightedNorm_sq_add_le hμ hD hC_ne hC_closed hC_conv v hw_mem
    rw [show v - w = -(w - v) by abel, Matrix.weightedNorm_neg] at hpyth
    have hwn0 : Matrix.weightedNorm D (exactProj C D v - w) = 0 := by
      nlinarith [Matrix.weightedNorm_nonneg D (exactProj C D v - w)]
    have hD_pos := posDef_of_mem_scaledMatrixSet hμ hD
    exact (sub_eq_zero.mp ((Matrix.weightedNorm_eq_zero_iff_of_posDef hD_pos).mp hwn0)).symm

/-- Nonexpansiveness of `exactProj C D` in the $D$-weighted norm. -/
theorem exactProj_weightedNorm_nonexpansive {μ : ℝ} (hμ : 1 ≤ μ) {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : D ∈ scaledMatrixSet n μ) {C : Set (EuclideanSpace ℝ (Fin n))} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (u v : EuclideanSpace ℝ (Fin n)) :
    Matrix.weightedNorm D (exactProj C D v - exactProj C D u) ≤ Matrix.weightedNorm D (v - u) := by
  have hD_pos := posDef_of_mem_scaledMatrixSet hμ hD
  set pv := exactProj C D v
  set pu := exactProj C D u
  have hv_vi := exactProj_vi hμ hD hC_ne hC_closed hC_conv v pu
    (exactProj_mem hμ hD hC_ne hC_closed hC_conv u)
  have hu_vi := exactProj_vi hμ hD hC_ne hC_closed hC_conv u pv
    (exactProj_mem hμ hD hC_ne hC_closed hC_conv v)
  have hsum : Matrix.weightedNorm D (pv - pu) ^ 2 ≤
      ⟪D.toEuclideanLin (v - u), pv - pu⟫_ℝ := by
    rw [Matrix.weightedNorm_sq_of_posSemidef hD_pos.posSemidef,
      Matrix.inner_toEuclideanLin_comm hD_pos.isHermitian]
    have hid : D.toEuclideanLin (v - u) - D.toEuclideanLin (pv - pu) =
        D.toEuclideanLin (v - pv) - D.toEuclideanLin (u - pu) := by
      rw [← map_sub, ← map_sub]; congr 1; abel
    have hcomb : ⟪D.toEuclideanLin (v - pv) - D.toEuclideanLin (u - pu), pv - pu⟫_ℝ ≥ 0 := by
      rw [inner_sub_left]
      have h1 : ⟪D.toEuclideanLin (v - pv), pv - pu⟫_ℝ ≥ 0 := by
        rw [show pv - pu = -(pu - pv) by abel, inner_neg_right]; linarith
      have h2 : ⟪D.toEuclideanLin (u - pu), pv - pu⟫_ℝ ≤ 0 := hu_vi
      linarith
    rw [← hid, inner_sub_left] at hcomb
    linarith
  have hcs := (le_abs_self _).trans (abs_inner_toEuclideanLin_le_weightedNorm
    hD_pos.posSemidef (v - u) (pv - pu))
  nlinarith [Matrix.weightedNorm_nonneg D (pv - pu), Matrix.weightedNorm_nonneg D (v - u)]

/-- `exactProj C D` is $\mu$-Lipschitz in the Euclidean norm for `D ∈ scaledMatrixSet n μ`. -/
theorem norm_exactProj_sub_le {μ : ℝ} (hμ : 1 ≤ μ) {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : D ∈ scaledMatrixSet n μ) {C : Set (EuclideanSpace ℝ (Fin n))} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (u v : EuclideanSpace ℝ (Fin n)) :
    ‖exactProj C D v - exactProj C D u‖ ≤ μ * ‖v - u‖ := by
  have h1 := norm_sq_le_mul_weightedNorm_sq_of_mem_scaledMatrixSet hμ hD
    (exactProj C D v - exactProj C D u)
  have h2 := exactProj_weightedNorm_nonexpansive hμ hD hC_ne hC_closed hC_conv u v
  have h3 := (weightedNorm_sq_bounds_of_mem_scaledMatrixSet hμ hD (v - u)).2
  have hsq : ‖exactProj C D v - exactProj C D u‖ ^ 2 ≤ (μ * ‖v - u‖) ^ 2 := by
    calc ‖exactProj C D v - exactProj C D u‖ ^ 2
        ≤ μ * Matrix.weightedNorm D (exactProj C D v - exactProj C D u) ^ 2 := h1
      _ ≤ μ * Matrix.weightedNorm D (v - u) ^ 2 := by
          gcongr; nlinarith [Matrix.weightedNorm_nonneg D (exactProj C D v - exactProj C D u),
            Matrix.weightedNorm_nonneg D (v - u)]
      _ ≤ μ * (μ * ‖v - u‖ ^ 2) := mul_le_mul_of_nonneg_left h3 (zero_le_one.trans hμ)
      _ = (μ * ‖v - u‖) ^ 2 := by ring
  nlinarith [norm_nonneg (exactProj C D v - exactProj C D u),
    mul_nonneg (zero_le_one.trans hμ) (norm_nonneg (v - u))]

/-- `exactProj C D` is `LipschitzWith (Real.toNNReal μ)` for `D ∈ scaledMatrixSet n μ`. -/
theorem exactProj_lipschitzWith {μ : ℝ} (hμ : 1 ≤ μ) {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : D ∈ scaledMatrixSet n μ) {C : Set (EuclideanSpace ℝ (Fin n))} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) :
    LipschitzWith (Real.toNNReal μ) (exactProj C D) := by
  intro v u
  rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm,
    ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal μ (zero_le_one.trans hμ),
    ← ENNReal.ofReal_mul (zero_le_one.trans hμ)]
  exact ENNReal.ofReal_le_ofReal (norm_exactProj_sub_le hμ hD hC_ne hC_closed hC_conv u v)

private lemma continuous_toEuclideanLin_eval (v : EuclideanSpace ℝ (Fin n)) :
    Continuous (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M.toEuclideanLin v) := by
  have hcoord : Continuous (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M *ᵥ v.ofLp) := by
    refine continuous_pi fun i ↦ ?_
    have hsum : ∀ s : Finset (Fin n),
        Continuous (fun M : Matrix (Fin n) (Fin n) ℝ ↦ ∑ j ∈ s, M i j * v.ofLp j) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact continuous_const
      | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact ((continuous_id.matrix_elem i a).mul continuous_const).add ih
    exact hsum Finset.univ
  exact (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp hcoord

/-- Joint sequential continuity of `(D, z) ↦ exactProj C D z` along sequences
`(D k) ⊂ scaledMatrixSet n μ` converging to `DBar` and `z k → zBar`. -/
theorem tendsto_exactProj_of_tendsto {μ : ℝ} (hμ : 1 ≤ μ)
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) {D : ℕ → Matrix (Fin n) (Fin n) ℝ}
    {DBar : Matrix (Fin n) (Fin n) ℝ} (hD : ∀ k, D k ∈ scaledMatrixSet n μ)
    (hD_lim : Tendsto D atTop (𝓝 DBar)) {z : ℕ → EuclideanSpace ℝ (Fin n)}
    {zBar : EuclideanSpace ℝ (Fin n)} (hz_lim : Tendsto z atTop (𝓝 zBar)) :
    Tendsto (fun k ↦ exactProj C (D k) (z k)) atTop (𝓝 (exactProj C DBar zBar)) := by
  have hDBar : DBar ∈ scaledMatrixSet n μ :=
    (isClosed_scaledMatrixSet n μ).mem_of_tendsto hD_lim (Eventually.of_forall hD)
  set wBar := exactProj C DBar zBar
  have hwBar_mem : wBar ∈ C := exactProj_mem hμ hDBar hC_ne hC_closed hC_conv zBar
  have hbound : ∀ k, ‖exactProj C (D k) (z k) - wBar‖ ≤
      μ * (μ * ‖z k - zBar‖ + ‖(D k - DBar).toEuclideanLin (zBar - wBar)‖) := fun k ↦ by
    set wk := exactProj C (D k) (z k)
    have hwk_mem : wk ∈ C := exactProj_mem hμ (hD k) hC_ne hC_closed hC_conv (z k)
    have hvi_k := exactProj_vi hμ (hD k) hC_ne hC_closed hC_conv (z k) wBar hwBar_mem
    have hvi_bar := exactProj_vi hμ hDBar hC_ne hC_closed hC_conv zBar wk hwk_mem
    have hD_pos := posDef_of_mem_scaledMatrixSet hμ (hD k)
    have hquad : Matrix.weightedNorm (D k) (wk - wBar) ^ 2 ≤
        ⟪(D k).toEuclideanLin (z k - zBar) + (D k - DBar).toEuclideanLin (zBar - wBar),
          wk - wBar⟫_ℝ := by
      rw [Matrix.weightedNorm_sq_of_posSemidef hD_pos.posSemidef,
        Matrix.inner_toEuclideanLin_comm hD_pos.isHermitian]
      have hid : (D k).toEuclideanLin (wk - wBar) =
          (D k).toEuclideanLin (z k - zBar) + (D k - DBar).toEuclideanLin (zBar - wBar) +
            DBar.toEuclideanLin (zBar - wBar) - (D k).toEuclideanLin (z k - wk) := by
        simp only [map_sub, LinearMap.sub_apply]
        abel
      rw [hid, inner_sub_left, inner_add_left, inner_add_left]
      have hneg : ⟪(D k).toEuclideanLin (z k - wk), wk - wBar⟫_ℝ ≥ 0 := by
        rw [show wk - wBar = -(wBar - wk) by abel, inner_neg_right]; linarith
      linarith
    have hDk_op : @Norm.norm (Matrix (Fin n) (Fin n) ℝ)
        Matrix.instL2OpNormedAddCommGroup.toNorm (D k) ≤ μ := by
      open scoped Matrix.Norms.L2Operator in
      calc ‖D k‖ ≤ ‖μ • (1 : Matrix (Fin n) (Fin n) ℝ)‖ :=
            Matrix.l2_opNorm_le_of_le hD_pos.posSemidef (mem_scaledMatrixSet_iff.mp (hD k)).2
        _ = μ * ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ := by
            rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans hμ)]
        _ ≤ μ * 1 := mul_le_mul_of_nonneg_left Matrix.l2_opNorm_one_le (zero_le_one.trans hμ)
        _ = μ := mul_one μ
    have hop1 : ‖(D k).toEuclideanLin (z k - zBar)‖ ≤ μ * ‖z k - zBar‖ := by
      exact (Matrix.norm_toEuclideanLin_le (D k) (z k - zBar)).trans
        (mul_le_mul_of_nonneg_right hDk_op (norm_nonneg _))
    have hrhs :
        ⟪(D k).toEuclideanLin (z k - zBar) + (D k - DBar).toEuclideanLin (zBar - wBar),
          wk - wBar⟫_ℝ ≤
          (μ * ‖z k - zBar‖ + ‖(D k - DBar).toEuclideanLin (zBar - wBar)‖) * ‖wk - wBar‖ := by
      have hcs := real_inner_le_norm
        ((D k).toEuclideanLin (z k - zBar) + (D k - DBar).toEuclideanLin (zBar - wBar))
        (wk - wBar)
      have htri := (norm_add_le ((D k).toEuclideanLin (z k - zBar))
        ((D k - DBar).toEuclideanLin (zBar - wBar))).trans (add_le_add_left hop1 _)
      exact hcs.trans (mul_le_mul_of_nonneg_right htri (norm_nonneg _))
    have hnorm_sq := norm_sq_le_mul_weightedNorm_sq_of_mem_scaledMatrixSet hμ (hD k) (wk - wBar)
    have hprod : ‖wk - wBar‖ * ‖wk - wBar‖ ≤
        (μ * (μ * ‖z k - zBar‖ +
          ‖(D k - DBar).toEuclideanLin (zBar - wBar)‖)) * ‖wk - wBar‖ := by
      have h1 :=
        hnorm_sq.trans (mul_le_mul_of_nonneg_left (hquad.trans hrhs) (zero_le_one.trans hμ))
      simpa only [sq, mul_assoc] using h1.trans_eq (by ring)
    by_cases h0 : ‖wk - wBar‖ = 0
    · rw [h0]; positivity
    · exact le_of_mul_le_mul_right hprod (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have hz_zero : Tendsto (fun k ↦ ‖z k - zBar‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hz_lim
  have hD_zero : Tendsto (fun k ↦ ‖(D k - DBar).toEuclideanLin (zBar - wBar)‖) atTop (𝓝 0) := by
    have hlin : Tendsto (fun k ↦ (D k - DBar).toEuclideanLin (zBar - wBar)) atTop (𝓝 0) := by
      have hsub : Tendsto (fun k ↦ D k - DBar) atTop (𝓝 0) := by
        simpa only [sub_self] using hD_lim.sub_const DBar
      have h0 : (0 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin (zBar - wBar) = 0 := by simp
      simpa only [Function.comp_def, h0] using
        ((continuous_toEuclideanLin_eval (zBar - wBar)).tendsto 0).comp hsub
    exact tendsto_zero_iff_norm_tendsto_zero.mp hlin
  have hrhs_zero :
      Tendsto (fun k ↦ μ * (μ * ‖z k - zBar‖ + ‖(D k - DBar).toEuclideanLin (zBar - wBar)‖))
        atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using ((hz_zero.const_mul μ).add hD_zero).const_mul μ
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound hrhs_zero

end ExactProjection

end Papers.arxiv_2106_04786
