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

public import Papers.arxiv_2106_04786.InexactProjections

/-!
# Neighborhood Containment and Descent/Stationarity Properties of Inexact Projections

Formalization of the bounded-set containment results (`le:epsi`, `le:pcr`) and descent/stationarity
characterizations (`Le:ProjProperty`) in Section 2.1 (lines 269–353) of O. P. Ferreira,
M. V. Lemes, and L. F. Prudente, *"On the inexact scaled gradient projection method"*
(`arXiv:2106.04786v1`), covering:

- Repaired neighborhood inclusion `ball_subset_inexactProjR_of_bounded` (Lemma 7, Eq. (10),
  incorporating $\sqrt{\mu}\,\mathrm{diam}\,C$ without requiring $\varepsilon < 1$) and
  `exists_inexactProjP_subset_inexactProjR` (Proposition 8).
- Descent and stationarity characterizations of inexact projections (Lemma 9 (i)–(iii)):
  `inner_gradient_sub_le_of_mem_inexactProjP`,
  `inner_gradient_sub_le_neg_weightedNorm_sq`,
  `isStationaryPoint_iff_self_mem_inexactProjP`,
  `inner_gradient_sub_neg_of_not_isStationaryPoint`,
  `isStationaryPoint_of_nonneg_inner_gradient`.

## Main declarations

- `Papers.arxiv_2106_04786.ball_subset_inexactProjR_of_bounded`,
  `Papers.arxiv_2106_04786.exists_inexactProjP_subset_inexactProjR`.
- `Papers.arxiv_2106_04786.inner_gradient_sub_le_of_mem_inexactProjP`,
  `Papers.arxiv_2106_04786.inner_gradient_sub_le_neg_weightedNorm_sq`,
  `Papers.arxiv_2106_04786.isStationaryPoint_iff_self_mem_inexactProjP`,
  `Papers.arxiv_2106_04786.inner_gradient_sub_neg_of_not_isStationaryPoint`,
  `Papers.arxiv_2106_04786.isStationaryPoint_of_nonneg_inner_gradient`.

## Source correspondence

- `SGPMNonMon4Junho2021.tex` (`arXiv:2106.04786v1`), Section 2.1:
  - Lemma 7, Eq. (10) (`SGPMNonMon4Junho2021.tex:269–317`): `ball_subset_inexactProjR_of_bounded`
    (repaired).
  - Proposition 8 (`SGPMNonMon4Junho2021.tex:318–323`): `exists_inexactProjP_subset_inexactProjR`.
  - Lemma 9 (`SGPMNonMon4Junho2021.tex:325–352`): `inner_gradient_sub_le_of_mem_inexactProjP`,
    `inner_gradient_sub_le_neg_weightedNorm_sq`, `isStationaryPoint_iff_self_mem_inexactProjP`,
    `inner_gradient_sub_neg_of_not_isStationaryPoint`, `isStationaryPoint_of_nonneg_inner_gradient`.

## Formalization Notes

- Lemma 7, Eq. (10) (`SGPMNonMon4Junho2021.tex:271–273`): the denominator omits the scaling
  factor $\sqrt{\mu}$ on $\mathrm{diam}\,C$ needed at `SGPMNonMon4Junho2021.tex:290` when bounding
  $D$-norms by Euclidean diameter for $\mu > 1$. Formalized with $\sqrt{\mu}\,\mathrm{diam}\,C$
  (and without needing $\varepsilon < 1$, by bounding $\langle D(p - w), z - w \rangle$ directly via
  $\|z - w\|_D \le \sqrt{\mu}\,\mathrm{diam}\,C$).
-/

public section

open Filter Set Topology
open scoped BigOperators InnerProductSpace Matrix MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2106_04786

variable {n : ℕ}

/-! ### 1. Neighborhood Inclusion & Containment (`le:epsi` Repaired and `le:pcr`) -/

section Containment

/-- Repaired neighborhood inclusion on a bounded nonempty closed convex set $C$: if
$0 < \varepsilon$ is strictly bounded by
$\gamma \|u - p\|_D^2 / (1 - \gamma + \|v - p\|_D + 2\gamma\|u - p\|_D +
\sqrt{\mu}\,\mathrm{diam}\,C)$
(where $p = \mathcal{P}_C^D(v)$), then every $w \in C$ with $\|w - p\|_D \le \varepsilon$ belongs
to $\mathcal{R}_{C,\gamma}^D(u, v)$. -/
theorem ball_subset_inexactProjR_of_bounded {μ : ℝ} (hμ : 1 ≤ μ)
    {D : Matrix (Fin n) (Fin n) ℝ} (hD : D ∈ scaledMatrixSet n μ)
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) (hC_bdd : Bornology.IsBounded C)
    (u v : EuclideanSpace ℝ (Fin n)) {γ ε : ℝ} (hγ_pos : 0 < γ)
    (hγ_lt : γ < 1 / 2) (hε_pos : 0 < ε)
    (hε_lt :
      let p := exactProj C D v
      ε < γ * Matrix.weightedNorm D (u - p) ^ 2 /
        (1 - γ + Matrix.weightedNorm D (v - p) + 2 * γ * Matrix.weightedNorm D (u - p) +
          Real.sqrt μ * Metric.diam C)) :
    {w ∈ C | Matrix.weightedNorm D (w - exactProj C D v) ≤ ε} ⊆ inexactProjR C D γ u v := by
  dsimp only at hε_lt
  set p := exactProj C D v
  have hD_pos := posDef_of_mem_scaledMatrixSet hμ hD
  set a := Matrix.weightedNorm D (u - p)
  set b := Matrix.weightedNorm D (v - p)
  set d := Real.sqrt μ * Metric.diam C
  have ha_nn : 0 ≤ a := Matrix.weightedNorm_nonneg D (u - p)
  have hb_nn : 0 ≤ b := Matrix.weightedNorm_nonneg D (v - p)
  have hd_nn : 0 ≤ d := mul_nonneg (Real.sqrt_nonneg _) Metric.diam_nonneg
  have h1g : 0 < 1 - γ := by linarith
  have hdenom_pos : 0 < 1 - γ + b + 2 * γ * a + d := by positivity
  have ha_pos : 0 < a := by
    by_contra h0
    have ha0 : a = 0 := le_antisymm (not_lt.mp h0) ha_nn
    rw [ha0] at hε_lt
    simp at hε_lt
    linarith
  have hlt_a : ε < a := by
    have hmul : ε * (1 - γ + b + 2 * γ * a + d) < γ * a ^ 2 := (lt_div_iff₀ hdenom_pos).mp hε_lt
    have h2 : 2 * γ * a ≤ 1 - γ + b + 2 * γ * a + d := by linarith
    have h3 : ε * (2 * γ * a) < γ * a ^ 2 := by nlinarith
    have h4 : (2 * ε - a) * (γ * a) < 0 := by linarith
    have hga : 0 < γ * a := mul_pos hγ_pos ha_pos
    have h5 : 2 * ε - a < 0 := by nlinarith
    linarith
  have hquad_lt : ε * (b + d) < γ * (a - ε) ^ 2 := by
    have hmul : ε * (1 - γ + b + 2 * γ * a + d) < γ * a ^ 2 := (lt_div_iff₀ hdenom_pos).mp hε_lt
    have hstep1 : ε * (1 - γ + b + d) + γ * ε ^ 2 < γ * (a - ε) ^ 2 := by linarith
    have hpos1 : 0 < ε * (1 - γ) := mul_pos hε_pos h1g
    have hnn2 : 0 ≤ γ * ε ^ 2 := mul_nonneg hγ_pos.le (sq_nonneg ε)
    linarith
  intro w ⟨hw_mem, hw_ball⟩
  refine mem_inexactProjR_iff.mpr ⟨hw_mem, fun z hz_mem ↦ ?_⟩
  have hinner_split :
      ⟪D.toEuclideanLin (v - w), z - w⟫_ℝ =
        ⟪D.toEuclideanLin (v - p), z - p⟫_ℝ +
          ⟪D.toEuclideanLin (v - p), p - w⟫_ℝ +
          ⟪D.toEuclideanLin (p - w), z - w⟫_ℝ := by
    have hsub1 : v - w = (v - p) + (p - w) := by abel
    have hsub2 : z - w = (z - p) + (p - w) := by abel
    rw [hsub1, map_add, inner_add_left]
    rw [hsub2, inner_add_right]
  have hvi_z : ⟪D.toEuclideanLin (v - p), z - p⟫_ℝ ≤ 0 :=
    exactProj_vi hμ hD hC_ne hC_closed hC_conv v z hz_mem
  have hpw_norm : Matrix.weightedNorm D (p - w) = Matrix.weightedNorm D (w - p) := by
    rw [show p - w = -(w - p) by abel, Matrix.weightedNorm_neg]
  have hcs1 : ⟪D.toEuclideanLin (v - p), p - w⟫_ℝ ≤ b * Matrix.weightedNorm D (w - p) := by
    have h := (le_abs_self _).trans (abs_inner_toEuclideanLin_le_weightedNorm
      hD_pos.posSemidef (v - p) (p - w))
    rwa [hpw_norm] at h
  have hcs2 : ⟪D.toEuclideanLin (p - w), z - w⟫_ℝ ≤
      Matrix.weightedNorm D (w - p) * Matrix.weightedNorm D (z - w) := by
    have h := (le_abs_self _).trans (abs_inner_toEuclideanLin_le_weightedNorm
      hD_pos.posSemidef (p - w) (z - w))
    rwa [hpw_norm] at h
  have hzw_le_d : Matrix.weightedNorm D (z - w) ≤ d := by
    have h1 := (weightedNorm_sq_bounds_of_mem_scaledMatrixSet hμ hD (z - w)).2
    have hdiam : ‖z - w‖ ≤ Metric.diam C := by
      rw [← dist_eq_norm]
      exact Metric.dist_le_diam_of_mem hC_bdd hz_mem hw_mem
    have hsq : Matrix.weightedNorm D (z - w) ^ 2 ≤ d ^ 2 := by
      calc Matrix.weightedNorm D (z - w) ^ 2
          ≤ μ * ‖z - w‖ ^ 2 := h1
        _ ≤ μ * Metric.diam C ^ 2 := by gcongr
        _ = (Real.sqrt μ * Metric.diam C) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (zero_le_one.trans hμ)]
    nlinarith [Matrix.weightedNorm_nonneg D (z - w)]
  have hlhs_le : ⟪D.toEuclideanLin (v - w), z - w⟫_ℝ ≤ ε * (b + d) := by
    have h1 : b * Matrix.weightedNorm D (w - p) ≤ b * ε :=
      mul_le_mul_of_nonneg_left hw_ball hb_nn
    have h2 : Matrix.weightedNorm D (w - p) * Matrix.weightedNorm D (z - w) ≤ ε * d :=
      mul_le_mul hw_ball hzw_le_d (Matrix.weightedNorm_nonneg D (z - w)) hε_pos.le
    linarith
  have htri : a - ε ≤ Matrix.weightedNorm D (w - u) := by
    have htri' : Matrix.weightedNorm D (u - p) ≤
        Matrix.weightedNorm D (u - w) + Matrix.weightedNorm D (w - p) := by
      rw [show u - p = (u - w) + (w - p) by abel]
      exact Matrix.weightedNorm_add_le_of_posSemidef hD_pos.posSemidef (u - w) (w - p)
    rw [show u - w = -(w - u) by abel, Matrix.weightedNorm_neg] at htri'
    linarith
  have hsq_rhs : (a - ε) ^ 2 ≤ Matrix.weightedNorm D (w - u) ^ 2 := by
    nlinarith [Matrix.weightedNorm_nonneg D (w - u)]
  have hrhs_le : γ * (a - ε) ^ 2 ≤ γ * Matrix.weightedNorm D (w - u) ^ 2 :=
    mul_le_mul_of_nonneg_left hsq_rhs hγ_pos.le
  linarith

/-- On a bounded nonempty closed convex set $C$, for any $0 < \gamma < 1/2$, there exists
$0 < \zeta < 1$ such that $\mathcal{P}_{C,\zeta}^D(u, v) \subseteq \mathcal{R}_{C,\gamma}^D(u, v)$.
-/
theorem exists_inexactProjP_subset_inexactProjR {μ : ℝ} (hμ : 1 ≤ μ)
    {D : Matrix (Fin n) (Fin n) ℝ} (hD : D ∈ scaledMatrixSet n μ)
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) (hC_bdd : Bornology.IsBounded C)
    {u v : EuclideanSpace ℝ (Fin n)} (hu : u ∈ C) {γ : ℝ} (hγ_pos : 0 < γ)
    (hγ_lt : γ < 1 / 2) :
    ∃ ζ : ℝ, 0 < ζ ∧ ζ < 1 ∧ inexactProjP C D ζ u v ⊆ inexactProjR C D γ u v := by
  set p := exactProj C D v
  have hD_pos := posDef_of_mem_scaledMatrixSet hμ hD
  by_cases hup : u = p
  · refine ⟨1 / 2, by norm_num, by norm_num, fun w hw ↦ ?_⟩
    rw [mem_inexactProjP_iff, hup] at hw
    have hmin : IsMinOn (fun z ↦ Matrix.weightedNorm D (z - v) ^ 2) C w := by
      rw [isMinOn_iff]
      intro z hz
      have hle := exactProj_weightedNorm_sq_le hμ hD hC_ne hC_closed hC_conv v hz
      linarith [hw.2]
    have hwp : w = p :=
      (exactProj_eq_iff_isMinOn hμ hD hC_ne hC_closed hC_conv v w).mpr ⟨hw.1, hmin⟩
    rw [hwp]
    exact exactProj_mem_inexactProjR hμ hD hC_ne hC_closed hC_conv u v hγ_pos.le
  · have ha_pos : 0 < Matrix.weightedNorm D (u - p) := by
      refine lt_of_le_of_ne (Matrix.weightedNorm_nonneg D (u - p)) (fun h0 ↦ hup ?_)
      exact sub_eq_zero.mp ((Matrix.weightedNorm_eq_zero_iff_of_posDef hD_pos).mp h0.symm)
    set M := 1 - γ + Matrix.weightedNorm D (v - p) + 2 * γ * Matrix.weightedNorm D (u - p) +
      Real.sqrt μ * Metric.diam C
    have hM_pos : 0 < M := by
      have hb := Matrix.weightedNorm_nonneg D (v - p)
      have hd := mul_nonneg (Real.sqrt_nonneg μ) (Metric.diam_nonneg (s := C))
      have hga : 0 ≤ 2 * γ * Matrix.weightedNorm D (u - p) := by positivity
      linarith
    set ε0 := (γ * Matrix.weightedNorm D (u - p) ^ 2 / M) / 2
    have hε0_pos : 0 < ε0 :=
      half_pos (div_pos (mul_pos hγ_pos (sq_pos_of_pos ha_pos)) hM_pos)
    have hε0_lt : ε0 < γ * Matrix.weightedNorm D (u - p) ^ 2 / M :=
      half_lt_self (div_pos (mul_pos hγ_pos (sq_pos_of_pos ha_pos)) hM_pos)
    have hball := ball_subset_inexactProjR_of_bounded hμ hD hC_ne hC_closed hC_conv hC_bdd u v
      hγ_pos hγ_lt hε0_pos hε0_lt
    set denom := Matrix.weightedNorm D (u - v) ^ 2 + 1
    have hdenom_pos : 0 < denom := by positivity
    set ζ := max (1 / 2 : ℝ) (1 - ε0 ^ 2 / denom)
    have hζ_pos : 0 < ζ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hζ_lt_one : ζ < 1 := by
      apply max_lt (by norm_num)
      linarith [div_pos (sq_pos_of_pos hε0_pos) hdenom_pos]
    refine ⟨ζ, hζ_pos, hζ_lt_one, fun w hw ↦ hball ⟨(mem_inexactProjP_iff.mp hw).1, ?_⟩⟩
    have hw_mem : w ∈ C := (mem_inexactProjP_iff.mp hw).1
    have hpyth := exactProj_weightedNorm_sq_add_le hμ hD hC_ne hC_closed hC_conv v hw_mem
    rw [show v - w = -(w - v) by abel, Matrix.weightedNorm_neg,
      show p - w = -(w - p) by abel, Matrix.weightedNorm_neg] at hpyth
    have hwp_sq : Matrix.weightedNorm D (w - p) ^ 2 ≤
        (1 - ζ) * (Matrix.weightedNorm D (u - v) ^ 2 - Matrix.weightedNorm D (p - v) ^ 2) := by
      linarith [(mem_inexactProjP_iff.mp hw).2]
    have h1mz : 1 - ζ ≤ ε0 ^ 2 / denom := by
      have hle := le_max_right (1 / 2 : ℝ) (1 - ε0 ^ 2 / denom)
      linarith
    have hdiff_nn : 0 ≤ Matrix.weightedNorm D (u - v) ^ 2 - Matrix.weightedNorm D (p - v) ^ 2 := by
      have hle_uv := exactProj_weightedNorm_sq_le hμ hD hC_ne hC_closed hC_conv v hu
      linarith
    have hdiff_le :
        Matrix.weightedNorm D (u - v) ^ 2 - Matrix.weightedNorm D (p - v) ^ 2 ≤ denom := by
      linarith [sq_nonneg (Matrix.weightedNorm D (p - v))]
    have hsq_le : Matrix.weightedNorm D (w - p) ^ 2 ≤ ε0 ^ 2 := by
      calc Matrix.weightedNorm D (w - p) ^ 2
          ≤ (1 - ζ) * (Matrix.weightedNorm D (u - v) ^ 2 - Matrix.weightedNorm D (p - v) ^ 2) :=
            hwp_sq
        _ ≤ (ε0 ^ 2 / denom) * denom :=
            mul_le_mul h1mz hdiff_le hdiff_nn (div_nonneg (sq_nonneg _) hdenom_pos.le)
        _ = ε0 ^ 2 := div_mul_cancel₀ _ hdenom_pos.ne'
    change Matrix.weightedNorm D (w - p) ≤ ε0
    nlinarith [Matrix.weightedNorm_nonneg D (w - p), hε0_pos.le]

end Containment

/-! ### 2. Descent and Stationarity Properties (`Le:ProjProperty`) -/

section ProjProperty

private lemma toEuclideanLin_inv_cancel {μ : ℝ} (hμ : 1 ≤ μ) {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : D ∈ scaledMatrixSet n μ) (y : EuclideanSpace ℝ (Fin n)) :
    D.toEuclideanLin (D⁻¹.toEuclideanLin y) = y := by
  have hD_pos := posDef_of_mem_scaledMatrixSet hμ hD
  have hmul : D * D⁻¹ = 1 :=
    Matrix.mul_nonsing_inv D ((Matrix.isUnit_iff_isUnit_det D).mp hD_pos.isUnit)
  rw [← Matrix.mul_toEuclideanLin_apply, hmul]
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]

/-- Gradient inner product bound for an inexact projection
$w \in \mathcal{P}_{C,\zeta}^D(x, x - \alpha D^{-1}\nabla f(x))$. -/
theorem inner_gradient_sub_le_of_mem_inexactProjP {μ : ℝ} (hμ : 1 ≤ μ)
    {D : Matrix (Fin n) (Fin n) ℝ} (hD : D ∈ scaledMatrixSet n μ)
    {C : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x w : EuclideanSpace ℝ (Fin n)} {α ζ : ℝ} (hα : 0 < α)
    (hw : w ∈ inexactProjP C D ζ x (x - α • D⁻¹.toEuclideanLin (gradient f x))) :
    ⟪gradient f x, w - x⟫_ℝ ≤
      -(1 / (2 * α)) * Matrix.weightedNorm D (w - x) ^ 2 +
        (ζ / (2 * α)) *
          (Matrix.weightedNorm D (exactProj C D (x - α • D⁻¹.toEuclideanLin (gradient f x)) -
              (x - α • D⁻¹.toEuclideanLin (gradient f x))) ^ 2 -
            Matrix.weightedNorm D (x - (x - α • D⁻¹.toEuclideanLin (gradient f x))) ^ 2) := by
  have hD_pos := posDef_of_mem_scaledMatrixSet hμ hD
  set z := x - α • D⁻¹.toEuclideanLin (gradient f x)
  have hcondm := inner_le_of_mem_inexactProjP hD_pos.posSemidef hw x
  have hlhs : ⟪D.toEuclideanLin (z - w), x - w⟫_ℝ =
      α * ⟪gradient f x, w - x⟫_ℝ + Matrix.weightedNorm D (w - x) ^ 2 := by
    have hz_sub : z - w = -(w - x) - α • D⁻¹.toEuclideanLin (gradient f x) := by
      simp only [z]; abel
    have hx_sub : x - w = -(w - x) := by abel
    rw [hz_sub, hx_sub, map_sub, map_neg, map_smul, toEuclideanLin_inv_cancel hμ hD,
      inner_sub_left, inner_neg_left, inner_neg_right, neg_neg, real_inner_smul_left,
      inner_neg_right, ← Matrix.inner_toEuclideanLin_comm hD_pos.isHermitian (w - x) (w - x),
      ← Matrix.weightedNorm_sq_of_posSemidef hD_pos.posSemidef (w - x)]
    ring
  have hrhs_simp :
      (1 / 2 : ℝ) * Matrix.weightedNorm D (w - x) ^ 2 +
        (1 / 2 : ℝ) * (ζ * Matrix.weightedNorm D (exactProj C D z - z) ^ 2 +
          (1 - ζ) * Matrix.weightedNorm D (x - z) ^ 2 - Matrix.weightedNorm D (x - z) ^ 2) =
        (1 / 2 : ℝ) * Matrix.weightedNorm D (w - x) ^ 2 +
          (ζ / 2) * (Matrix.weightedNorm D (exactProj C D z - z) ^ 2 -
            Matrix.weightedNorm D (x - z) ^ 2) := by ring
  rw [hlhs, hrhs_simp] at hcondm
  have h2α : 0 < 2 * α := by positivity
  have hstep : 2 * α * ⟪gradient f x, w - x⟫_ℝ ≤
      -Matrix.weightedNorm D (w - x) ^ 2 +
        ζ * (Matrix.weightedNorm D (exactProj C D z - z) ^ 2 -
          Matrix.weightedNorm D (x - z) ^ 2) := by linarith
  have hdiv := (div_le_div_iff_of_pos_right h2α).mpr hstep
  have hlhs_d : 2 * α * ⟪gradient f x, w - x⟫_ℝ / (2 * α) = ⟪gradient f x, w - x⟫_ℝ := by
    field_simp [h2α.ne']
  have hrhs_d : (-Matrix.weightedNorm D (w - x) ^ 2 +
      ζ * (Matrix.weightedNorm D (exactProj C D z - z) ^ 2 -
        Matrix.weightedNorm D (x - z) ^ 2)) / (2 * α) =
      -(1 / (2 * α)) * Matrix.weightedNorm D (w - x) ^ 2 +
        (ζ / (2 * α)) * (Matrix.weightedNorm D (exactProj C D z - z) ^ 2 -
          Matrix.weightedNorm D (x - z) ^ 2) := by
    field_simp [h2α.ne']
  linarith

/-- Quadratic sufficient-descent bound:
`⟪gradient f x, w - x⟫_ℝ ≤ -(1 / (2 * α)) * Matrix.weightedNorm D (w - x) ^ 2`. -/
theorem inner_gradient_sub_le_neg_weightedNorm_sq {μ : ℝ} (hμ : 1 ≤ μ)
    {D : Matrix (Fin n) (Fin n) ℝ} (hD : D ∈ scaledMatrixSet n μ)
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x w : EuclideanSpace ℝ (Fin n)} (hx : x ∈ C) {α ζ : ℝ} (hα : 0 < α) (hζ : 0 ≤ ζ)
    (hw : w ∈ inexactProjP C D ζ x (x - α • D⁻¹.toEuclideanLin (gradient f x))) :
    ⟪gradient f x, w - x⟫_ℝ ≤ -(1 / (2 * α)) * Matrix.weightedNorm D (w - x) ^ 2 := by
  have h1 := inner_gradient_sub_le_of_mem_inexactProjP hμ hD hα hw
  have hproj := exactProj_weightedNorm_sq_le hμ hD hC_ne hC_closed hC_conv
    (x - α • D⁻¹.toEuclideanLin (gradient f x)) hx
  have hnonpos :
      (ζ / (2 * α)) *
        (Matrix.weightedNorm D (exactProj C D (x - α • D⁻¹.toEuclideanLin (gradient f x)) -
            (x - α • D⁻¹.toEuclideanLin (gradient f x))) ^ 2 -
          Matrix.weightedNorm D (x - (x - α • D⁻¹.toEuclideanLin (gradient f x))) ^ 2) ≤ 0 := by
    exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg hζ (by positivity)) (by linarith)
  linarith

/-- Fixed-point characterization of stationarity: `x` is stationary if and only if
`x ∈ inexactProjP C D ζ x (x - α • D⁻¹.toEuclideanLin (gradient f x))`. -/
theorem isStationaryPoint_iff_self_mem_inexactProjP {μ : ℝ} (hμ : 1 ≤ μ)
    {D : Matrix (Fin n) (Fin n) ℝ} (hD : D ∈ scaledMatrixSet n μ)
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ C) {α ζ : ℝ} (hα : 0 < α) (hζ_pos : 0 < ζ) :
    IsStationaryPoint f C x ↔
      x ∈ inexactProjP C D ζ x (x - α • D⁻¹.toEuclideanLin (gradient f x)) := by
  set z := x - α • D⁻¹.toEuclideanLin (gradient f x)
  have hz_vi : ∀ y ∈ C, ⟪D.toEuclideanLin (z - x), y - x⟫_ℝ ≤ 0 ↔
      0 ≤ ⟪gradient f x, y - x⟫_ℝ := fun y hy ↦ by
    have hzx : z - x = -(α • D⁻¹.toEuclideanLin (gradient f x)) := by simp only [z]; abel
    rw [hzx, map_neg, map_smul, toEuclideanLin_inv_cancel hμ hD, inner_neg_left,
      real_inner_smul_left]
    constructor
    · intro h
      nlinarith
    · intro h
      nlinarith
  constructor
  · intro hstat
    have hx_proj : x = exactProj C D z :=
      (exactProj_eq_iff_vi hμ hD hC_ne hC_closed hC_conv z x).mpr
        ⟨hx, fun y hy ↦ (hz_vi y hy).mpr ((isStationaryPoint_iff.mp hstat).2 y hy)⟩
    refine mem_inexactProjP_iff.mpr ⟨hx, ?_⟩
    rw [← hx_proj]
    linarith
  · intro hx_mem
    have hle := (mem_inexactProjP_iff.mp hx_mem).2
    have hdiff : Matrix.weightedNorm D (x - z) ^ 2 ≤
        Matrix.weightedNorm D (exactProj C D z - z) ^ 2 := by
      have hmul : ζ * Matrix.weightedNorm D (x - z) ^ 2 ≤
          ζ * Matrix.weightedNorm D (exactProj C D z - z) ^ 2 := by linarith
      exact (mul_le_mul_iff_right₀ hζ_pos).mp hmul
    have hmin : IsMinOn (fun y ↦ Matrix.weightedNorm D (y - z) ^ 2) C x := by
      rw [isMinOn_iff]
      intro y hy
      exact hdiff.trans (exactProj_weightedNorm_sq_le hμ hD hC_ne hC_closed hC_conv z hy)
    have hx_proj : x = exactProj C D z :=
      (exactProj_eq_iff_isMinOn hμ hD hC_ne hC_closed hC_conv z x).mpr ⟨hx, hmin⟩
    have hvi := (exactProj_eq_iff_vi hμ hD hC_ne hC_closed hC_conv z x).mp hx_proj
    exact isStationaryPoint_iff.mpr ⟨hx, fun y hy ↦ (hz_vi y hy).mp (hvi.2 y hy)⟩

/-- Strict descent direction at a nonstationary point: if `x ∈ C` is nonstationary, then any
inexact projection `w ∈ inexactProjP C D ζ x (x - α • D⁻¹.toEuclideanLin (gradient f x))`
satisfies `⟪gradient f x, w - x⟫_ℝ < 0`. -/
theorem inner_gradient_sub_neg_of_not_isStationaryPoint {μ : ℝ} (hμ : 1 ≤ μ)
    {D : Matrix (Fin n) (Fin n) ℝ} (hD : D ∈ scaledMatrixSet n μ)
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x w : EuclideanSpace ℝ (Fin n)} (hx : x ∈ C) {α ζ : ℝ} (hα : 0 < α) (hζ_pos : 0 < ζ)
    (hw : w ∈ inexactProjP C D ζ x (x - α • D⁻¹.toEuclideanLin (gradient f x)))
    (hnonstat : ¬ IsStationaryPoint f C x) :
    ⟪gradient f x, w - x⟫_ℝ < 0 := by
  have hD_pos := posDef_of_mem_scaledMatrixSet hμ hD
  have hx_not : x ∉ inexactProjP C D ζ x (x - α • D⁻¹.toEuclideanLin (gradient f x)) := by
    rwa [← isStationaryPoint_iff_self_mem_inexactProjP hμ hD hC_ne hC_closed hC_conv hx hα hζ_pos]
  have hwx : w ≠ x := fun heq ↦ hx_not (heq ▸ hw)
  have hwn_pos : 0 < Matrix.weightedNorm D (w - x) ^ 2 := by
    refine sq_pos_of_ne_zero fun h0 ↦ hwx ?_
    exact sub_eq_zero.mp ((Matrix.weightedNorm_eq_zero_iff_of_posDef hD_pos).mp h0)
  have hle := inner_gradient_sub_le_neg_weightedNorm_sq hμ hD hC_ne hC_closed hC_conv hx hα
    hζ_pos.le hw
  have hneg : -(1 / (2 * α)) * Matrix.weightedNorm D (w - x) ^ 2 < 0 := by
    have hpos : 0 < (1 / (2 * α)) * Matrix.weightedNorm D (w - x) ^ 2 :=
      mul_pos (one_div_pos.mpr (by linarith)) hwn_pos
    linarith
  linarith

/-- Contrapositive stationarity criterion: if `0 ≤ ⟪gradient f x, w - x⟫_ℝ`
for some `α > 0` and `w ∈ inexactProjP C D ζ x (x - α • D⁻¹.toEuclideanLin (gradient f x))`,
then `x` is stationary. -/
theorem isStationaryPoint_of_nonneg_inner_gradient {μ : ℝ} (hμ : 1 ≤ μ)
    {D : Matrix (Fin n) (Fin n) ℝ} (hD : D ∈ scaledMatrixSet n μ)
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x w : EuclideanSpace ℝ (Fin n)} (hx : x ∈ C) {α ζ : ℝ} (hα : 0 < α) (hζ_pos : 0 < ζ)
    (hw : w ∈ inexactProjP C D ζ x (x - α • D⁻¹.toEuclideanLin (gradient f x)))
    (hnonneg : 0 ≤ ⟪gradient f x, w - x⟫_ℝ) :
    IsStationaryPoint f C x := by
  by_contra hnonstat
  exact absurd (inner_gradient_sub_neg_of_not_isStationaryPoint hμ hD hC_ne hC_closed hC_conv
    hx hα hζ_pos hw hnonstat) (not_lt.mpr hnonneg)

end ProjProperty

end Papers.arxiv_2106_04786
