module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Costanza Conti, Sergio López-Ureña,
   Dionisio F. Yáñez, "Weighted least squares subdivision schemes for noisy data on triangular
   meshes", arXiv:2507.18976, https://arxiv.org/abs/2507.18976. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_18976.Triangulation
public import Papers.arxiv_2507_18976.UniformConvergence

/-!
# Stencil Scaling and Mask Normalization Counterexamples for `arXiv:2507.18976`

This module formalizes Lean 4 counterexamples under standard Lean axioms on genuine paper carriers
satisfying all standing assumptions for two source discrepancies in Conti, López-Ureña, and Yáñez,
*Weighted least squares subdivision schemes for noisy data on triangular meshes*
(`arXiv:2507.18976`):

1. **Section 4.2 (`\eqref{eq_stencil_definition2}`)**: the literal unscaled stencil radius omits
   the factor $2^{-k}$, breaking level-independence and evaluating $W$ outside $[0, 1)$
   (`erratum_unscaled_stencil_disproof`).
2. **Section 5.2 (triangular-rectangular masks)**: the stated bandwidth interval
   $\frac{3}{2} < L < \frac{\sqrt{13}}{2}$ permits $L \le \frac{\sqrt{10}}{2}$ where outer
   diagonal-insertion vertices leave the $L$-ball and the published coefficient `a` becomes
   negative, while for $W(\cdot) = 1 - \cdot$ the overall $1 / 72$ prefactor is omitted from the
   displayed matrix $\mathbf{a}$ (`erratum_rect_range_and_norm_disproof`).

## Main declarations

* `Papers.arxiv_2507_18976.unscaledUniformStencil`,
  `Papers.arxiv_2507_18976.mem_unscaledUniformStencil_iff`,
  `Papers.arxiv_2507_18976.erratum_unscaled_stencil_disproof`
* `Papers.arxiv_2507_18976.rectHatRawA` .. `Papers.arxiv_2507_18976.rectHatRawH`,
  `Papers.arxiv_2507_18976.erratum_rect_range_and_norm_disproof`

## Source correspondence

* Section 4.2 (`\eqref{eq_stencil_definition2}`): `unscaledUniformStencil`,
  `erratum_unscaled_stencil_disproof`.
* Section 5.2 (triangular-rectangular masks for $W(\cdot) = 1$ and $W(\cdot) = 1 - \cdot$):
  `rectHatRawA` .. `rectHatRawH`, `erratum_rect_range_and_norm_disproof`.

## Formalization Notes

See `README.md#formalization-notes` (Items 1, 3, and 4).
-/

public section

namespace Papers.arxiv_2507_18976

open scoped BigOperators

/-! ### Private planar geometry and `rectGrid` coordinate helpers -/

private lemma dist_sq_R2 (u v : R2) : dist u v ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]; simp [Real.dist_eq, sq_abs]

private lemma dist_R2_eq (u v : R2) : dist u v = Real.sqrt ((u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2) := by
  rw [← dist_sq_R2, Real.sqrt_sq dist_nonneg]

private lemma dist_R2_lt_iff (u v : R2) {r : ℝ} (hr : 0 ≤ r) :
    dist u v < r ↔ (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 < r ^ 2 := by
  rw [← dist_sq_R2, ← sq_lt_sq₀ dist_nonneg hr]

private lemma norm_mkR2_sq (x y : ℝ) : ‖mkR2 x y‖ = Real.sqrt (x ^ 2 + y ^ 2) := by
  rw [← dist_zero_right, dist_R2_eq]; simp

private lemma rectGrid_toR2 (l : ℤ × ℤ) : rectGrid.toR2 l = mkR2 (l.1 : ℝ) (l.2 : ℝ) := by
  rw [UniformGrid.toR2_def, rectGrid_e1, rectGrid_e2, mkR2_smul, mkR2_smul, mkR2_add]; simp

private lemma rectGrid_vertex (k : ℕ) (l : ℤ × ℤ) :
    rectGrid.vertex k l = mkR2 ((2⁻¹ : ℝ) ^ k * l.1) ((2⁻¹ : ℝ) ^ k * l.2) := by
  rw [UniformGrid.vertex_def, rectGrid_toR2, mkR2_smul]

/-- The diameter of `rectGrid` equals `√2`. -/
theorem rectGrid_diam_eq : rectGrid.diam = Real.sqrt 2 := by
  rw [UniformGrid.diam_def, rectGrid_e1, rectGrid_e2, mkR2_sub]
  simp only [sub_zero, zero_sub, norm_mkR2_sq]; norm_num

/-! ### Counterexample 1: Unscaled Stencil in Section 4.2 -/

/-- Literal unscaled stencil of `\eqref{eq_stencil_definition2}`, collecting all level-`k` grid
indices within Euclidean distance `< L` (omitting `2⁻¹ ^ k`) inside a sufficient bounding box. -/
noncomputable def unscaledUniformStencil (G : UniformGrid) (L : ℝ) (k : ℕ) (l : ℤ × ℤ) :
    Finset (ℤ × ℤ) :=
  let q : ℤ × ℤ := (l.1 / 2, l.2 / 2)
  let B : ℤ := uniformStencilBound G ((2 : ℝ) ^ k * L)
  ((Finset.Icc (q.1 - B) (q.1 + B)) ×ˢ (Finset.Icc (q.2 - B) (q.2 + B))).filter
    (fun i ↦ dist (G.vertex k i) (G.vertex (k + 1) l) < L)

/-- Definitional unfolding of `unscaledUniformStencil`. -/
theorem unscaledUniformStencil_def (G : UniformGrid) (L : ℝ) (k : ℕ) (l : ℤ × ℤ) :
    unscaledUniformStencil G L k l =
      let q : ℤ × ℤ := (l.1 / 2, l.2 / 2)
      let B : ℤ := uniformStencilBound G ((2 : ℝ) ^ k * L)
      ((Finset.Icc (q.1 - B) (q.1 + B)) ×ˢ (Finset.Icc (q.2 - B) (q.2 + B))).filter
        (fun i ↦ dist (G.vertex k i) (G.vertex (k + 1) l) < L) := by rfl

/-- The unscaled stencil at bandwidth `L` and level `k` coincides with `uniformStencil` at
inflated bandwidth `2 ^ k * L`. -/
theorem unscaledUniformStencil_eq_uniformStencil (G : UniformGrid) (L : ℝ) (k : ℕ) (l : ℤ × ℤ) :
    unscaledUniformStencil G L k l = uniformStencil G ((2 : ℝ) ^ k * L) k l := by
  rw [unscaledUniformStencil_def, uniformStencil_def]
  have hmul : (2⁻¹ : ℝ) ^ k * ((2 : ℝ) ^ k * L) = L := by rw [← mul_assoc, ← mul_pow]; norm_num
  simp_rw [hmul]

/-- Exact membership characterization of `unscaledUniformStencil`. -/
theorem mem_unscaledUniformStencil_iff (G : UniformGrid) (L : ℝ) (k : ℕ) (l i : ℤ × ℤ) :
    i ∈ unscaledUniformStencil G L k l ↔ dist (G.vertex k i) (G.vertex (k + 1) l) < L := by
  rw [unscaledUniformStencil_eq_uniformStencil, mem_uniformStencil_iff]
  have hmul : (2⁻¹ : ℝ) ^ k * ((2 : ℝ) ^ k * L) = L := by rw [← mul_assoc, ← mul_pow]; norm_num
  rw [hmul]

/-- Disproof of level-independence and `[0, 1)` weight-argument containment for the literal
unscaled stencil `\eqref{eq_stencil_definition2}` on `rectGrid` at `L = 8 / 5` (which satisfies
`rectGrid.diam = √2 < 8 / 5`). -/
theorem erratum_unscaled_stencil_disproof :
    rectGrid.diam = Real.sqrt 2 ∧
      rectGrid.diam < (8 / 5 : ℝ) ∧
      dist (rectGrid.vertex 1 (2, 0)) (rectGrid.vertex 2 (0, 0)) = 1 ∧
      dist (rectGrid.vertex 0 (2, 0)) (rectGrid.vertex 1 (0, 0)) = 2 ∧
      (2, 0) ∈ unscaledUniformStencil rectGrid (8 / 5) 1 (0, 0) ∧
      (2, 0) ∉ unscaledUniformStencil rectGrid (8 / 5) 0 (0, 0) ∧
      unscaledUniformStencil rectGrid (8 / 5) 1 (0, 0) ≠
        unscaledUniformStencil rectGrid (8 / 5) 0 (0, 0) ∧
      dist (rectGrid.vertex 1 (2, 0)) (rectGrid.vertex 2 (0, 0)) /
          ((2⁻¹ : ℝ) ^ 1 * (8 / 5)) = 5 / 4 ∧
      (5 / 4 : ℝ) ∉ Set.Ico (0 : ℝ) 1 ∧
      ∀ W : ℝ → ℝ, uniformWeight rectGrid W (8 / 5) 1 (0, 0) (2, 0) = W (5 / 4) := by
  have hdiam : rectGrid.diam = Real.sqrt 2 := rectGrid_diam_eq
  have hdiam_lt : rectGrid.diam < (8 / 5 : ℝ) := by
    rw [hdiam, Real.sqrt_lt' (by norm_num)]; norm_num
  have hd1 : dist (rectGrid.vertex 1 (2, 0)) (rectGrid.vertex 2 (0, 0)) = 1 := by
    rw [rectGrid_vertex, rectGrid_vertex, dist_R2_eq]; norm_num
  have hd0 : dist (rectGrid.vertex 0 (2, 0)) (rectGrid.vertex 1 (0, 0)) = 2 := by
    rw [rectGrid_vertex, rectGrid_vertex, dist_R2_eq]; norm_num
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hmem1 : (2, 0) ∈ unscaledUniformStencil rectGrid (8 / 5) 1 (0, 0) := by
    rw [mem_unscaledUniformStencil_iff, hd1]; norm_num
  have hmem0 : (2, 0) ∉ unscaledUniformStencil rectGrid (8 / 5) 0 (0, 0) := by
    rw [mem_unscaledUniformStencil_iff, hd0]; norm_num
  have harg : dist (rectGrid.vertex 1 (2, 0)) (rectGrid.vertex 2 (0, 0)) /
      ((2⁻¹ : ℝ) ^ 1 * (8 / 5)) = 5 / 4 := by rw [hd1]; norm_num
  exact ⟨hdiam, hdiam_lt, hd1, hd0, hmem1, hmem0, fun heq ↦ hmem0 (heq ▸ hmem1), harg,
    by simp; norm_num, fun W ↦ by rw [uniformWeight_def, harg]⟩

/-! ### Counterexample 3: Section 5.2 Rectangular Grid Range and Mask Normalization -/

/-- Published formula `a` of Section 5.2 (line 1027) for the triangular-rectangular scheme with
hat weight `W(t) = 1 - t` (omitting the `1 / 72` overall factor). -/
noncomputable def rectHatRawA (L : ℝ) : ℝ :=
  -18 * (2 * L - Real.sqrt 10) / (Real.sqrt 2 - 6 * L + 2 * Real.sqrt 10)

/-- Definitional unfolding of `rectHatRawA`. -/
theorem rectHatRawA_def (L : ℝ) : rectHatRawA L =
    -18 * (2 * L - Real.sqrt 10) / (Real.sqrt 2 - 6 * L + 2 * Real.sqrt 10) := by rfl

/-- Published formula `b` of Section 5.2 (line 1027). -/
noncomputable def rectHatRawB (L : ℝ) : ℝ := -18 * (2 * L - 3) / (Real.sqrt 5 - 4 * L + 2)

/-- Definitional unfolding of `rectHatRawB`. -/
theorem rectHatRawB_def (L : ℝ) :
    rectHatRawB L = -18 * (2 * L - 3) / (Real.sqrt 5 - 4 * L + 2) := by rfl

/-- Published formula `c` of Section 5.2 (line 1027). -/
noncomputable def rectHatRawC (L : ℝ) : ℝ :=
  -72 * (L - Real.sqrt 2) / (4 * Real.sqrt 2 - 9 * L + 4)

/-- Definitional unfolding of `rectHatRawC`. -/
theorem rectHatRawC_def (L : ℝ) :
    rectHatRawC L = -72 * (L - Real.sqrt 2) / (4 * Real.sqrt 2 - 9 * L + 4) := by rfl

/-- Published formula `d` of Section 5.2 (line 1027). -/
noncomputable def rectHatRawD (L : ℝ) : ℝ :=
  -18 * (2 * L - Real.sqrt 5) / (Real.sqrt 5 - 4 * L + 2)

/-- Definitional unfolding of `rectHatRawD`. -/
theorem rectHatRawD_def (L : ℝ) :
    rectHatRawD L = -18 * (2 * L - Real.sqrt 5) / (Real.sqrt 5 - 4 * L + 2) := by rfl

/-- Published formula `e` of Section 5.2 (line 1027). -/
noncomputable def rectHatRawE (L : ℝ) : ℝ := -72 * (L - 1) / (4 * Real.sqrt 2 - 9 * L + 4)

/-- Definitional unfolding of `rectHatRawE`. -/
theorem rectHatRawE_def (L : ℝ) :
    rectHatRawE L = -72 * (L - 1) / (4 * Real.sqrt 2 - 9 * L + 4) := by rfl

/-- Published formula `f` of Section 5.2 (line 1027). -/
noncomputable def rectHatRawF (L : ℝ) : ℝ :=
  -18 * (2 * L - Real.sqrt 2) / (Real.sqrt 2 - 6 * L + 2 * Real.sqrt 10)

/-- Definitional unfolding of `rectHatRawF`. -/
theorem rectHatRawF_def (L : ℝ) :
    rectHatRawF L = -18 * (2 * L - Real.sqrt 2) / (Real.sqrt 2 - 6 * L + 2 * Real.sqrt 10) := by rfl

/-- Published formula `g` of Section 5.2 (line 1027). -/
noncomputable def rectHatRawG (L : ℝ) : ℝ := -18 * (2 * L - 1) / (Real.sqrt 5 - 4 * L + 2)

/-- Definitional unfolding of `rectHatRawG`. -/
theorem rectHatRawG_def (L : ℝ) :
    rectHatRawG L = -18 * (2 * L - 1) / (Real.sqrt 5 - 4 * L + 2) := by rfl

/-- Published formula `h` of Section 5.2 (line 1027). -/
noncomputable def rectHatRawH (L : ℝ) : ℝ := -72 * L / (4 * Real.sqrt 2 - 9 * L + 4)

/-- Definitional unfolding of `rectHatRawH`. -/
theorem rectHatRawH_def (L : ℝ) :
    rectHatRawH L = -72 * L / (4 * Real.sqrt 2 - 9 * L + 4) := by rfl

private lemma rectGrid_stencil_one_one_at_31_20 :
    uniformStencil rectGrid (31 / 20) 0 (1, 1) =
      ({(0, 0), (0, 1), (1, 0), (1, 1)} : Finset (ℤ × ℤ)) := by
  ext i
  rw [mem_uniformStencil_iff, pow_zero, one_mul, dist_R2_lt_iff _ _ (by norm_num),
    rectGrid_vertex, rectGrid_vertex, mkR2_apply_zero, mkR2_apply_one, mkR2_apply_zero,
    mkR2_apply_one]
  simp only [pow_zero, one_mul, Int.cast_one, mul_one, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hlt
    have hint : 100 * ((2 * i.1 - 1) ^ 2 + (2 * i.2 - 1) ^ 2) < 961 := by
      exact_mod_cast (by push_cast; linarith :
        (100 : ℝ) * (((2 * i.1 - 1) ^ 2 + (2 * i.2 - 1) ^ 2 : ℤ) : ℝ) < 961)
    have hbd : (2 * i.1 - 1) ^ 2 + (2 * i.2 - 1) ^ 2 ≤ 9 := by omega
    have h1 : |2 * i.1 - 1| ≤ 3 := by
      by_contra hc; have h4 : 4 ≤ |2 * i.1 - 1| := by omega
      have hsq : 16 ≤ (2 * i.1 - 1) ^ 2 := by nlinarith [sq_abs (2 * i.1 - 1)]
      nlinarith [sq_nonneg (2 * i.2 - 1)]
    have h2 : |2 * i.2 - 1| ≤ 3 := by
      by_contra hc; have h4 : 4 ≤ |2 * i.2 - 1| := by omega
      have hsq : 16 ≤ (2 * i.2 - 1) ^ 2 := by nlinarith [sq_abs (2 * i.2 - 1)]
      nlinarith [sq_nonneg (2 * i.1 - 1)]
    obtain ⟨hi_lo, hi_hi⟩ := abs_le.mp h1; obtain ⟨hj_lo, hj_hi⟩ := abs_le.mp h2
    obtain ⟨i1, i2⟩ := i
    have hi1_lo : (-1 : ℤ) ≤ i1 := by omega
    have hi1_hi : i1 ≤ 2 := by omega
    have hi2_lo : (-1 : ℤ) ≤ i2 := by omega
    have hi2_hi : i2 ≤ 2 := by omega
    dsimp only at hbd ⊢; interval_cases i1 <;> interval_cases i2 <;> simp_all
  · intro hi; rcases hi with rfl | rfl | rfl | rfl <;> norm_num

private lemma rectGrid_stencil_zero_zero_at_7_4 :
    uniformStencil rectGrid (7 / 4) 0 (0, 0) =
      ({(-1 : ℤ), 0, 1} : Finset ℤ) ×ˢ ({(-1 : ℤ), 0, 1} : Finset ℤ) := by
  ext i
  rw [mem_uniformStencil_iff, pow_zero, one_mul, dist_R2_lt_iff _ _ (by norm_num),
    rectGrid_vertex, rectGrid_vertex, mkR2_apply_zero, mkR2_apply_one, mkR2_apply_zero,
    mkR2_apply_one]
  simp only [pow_zero, one_mul, Int.cast_zero, mul_zero, sub_zero, Finset.mem_product,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hlt
    have hint : 16 * (i.1 ^ 2 + i.2 ^ 2) < 49 := by
      exact_mod_cast (by push_cast; linarith :
        (16 : ℝ) * ((i.1 ^ 2 + i.2 ^ 2 : ℤ) : ℝ) < 49)
    have hbd : i.1 ^ 2 + i.2 ^ 2 ≤ 3 := by omega
    have h1 : |i.1| ≤ 1 := by
      by_contra hc; have h2 : 2 ≤ |i.1| := by omega
      have hsq : 4 ≤ i.1 ^ 2 := by nlinarith [sq_abs i.1]
      nlinarith [sq_nonneg i.2]
    have h2 : |i.2| ≤ 1 := by
      by_contra hc; have h2' : 2 ≤ |i.2| := by omega
      have hsq : 4 ≤ i.2 ^ 2 := by nlinarith [sq_abs i.2]
      nlinarith [sq_nonneg i.1]
    rw [abs_le] at h1 h2; exact ⟨by omega, by omega⟩
  · rintro ⟨h1, h2⟩; rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;>
      simp only [h1, h2] <;> norm_num

/-- Disproof of the Section 5.2 bandwidth lower bound `3 / 2 < L` (`L = 31 / 20`, where outer
diagonal-insertion points at distance `√10 / 2 > 31 / 20` leave the stencil and `rectHatRawA`
becomes negative) and of the missing `1 / 72` mask normalization (`L = 7 / 4`, where the
published entries at parity `(0, 0)` sum to `72` rather than `1`). -/
theorem erratum_rect_range_and_norm_disproof :
    (rectGrid.diam < (31 / 20 : ℝ) ∧
      3 / 2 < (31 / 20 : ℝ) ∧ (31 / 20 : ℝ) < Real.sqrt 13 / 2 ∧
      dist (rectGrid.vertex 0 (2, 0)) (rectGrid.vertex 1 (1, 1)) = Real.sqrt 10 / 2 ∧
      (2, 0) ∉ uniformStencil rectGrid (31 / 20) 0 (1, 1) ∧
      (2, -1) ∉ uniformStencil rectGrid (31 / 20) 0 (1, 1) ∧
      uniformAlpha rectGrid weightConst (31 / 20) 0 (1, 1) (0, 0) = 1 / 4 ∧
      (1 / 4 : ℝ) ≠ 6 / 72 ∧
      rectHatRawA (31 / 20) < 0 ∧
      uniformAlpha rectGrid weightHat (31 / 20) 0 (1, 1) (0, 0) = 1 / 4 ∧
      (1 / 4 : ℝ) ≠ rectHatRawF (31 / 20) ∧
      (1 / 4 : ℝ) ≠ rectHatRawF (31 / 20) / 72) ∧
    (rectGrid.diam < (7 / 4 : ℝ) ∧
      Real.sqrt 10 / 2 < (7 / 4 : ℝ) ∧ (7 / 4 : ℝ) < Real.sqrt 13 / 2 ∧
      uniformAlpha rectGrid weightHat (7 / 4) 0 (0, 0) (0, 0) = rectHatRawH (7 / 4) / 72 ∧
      uniformAlpha rectGrid weightHat (7 / 4) 0 (0, 0) (0, 0) ≠ rectHatRawH (7 / 4) ∧
      rectHatRawH (7 / 4) + 4 * rectHatRawE (7 / 4) + 4 * rectHatRawC (7 / 4) = 72 ∧
      2 * rectHatRawG (7 / 4) + 4 * rectHatRawD (7 / 4) + 2 * rectHatRawB (7 / 4) = 72 ∧
      4 * rectHatRawF (7 / 4) + 8 * rectHatRawA (7 / 4) = 72 ∧
      (72 : ℝ) ≠ 1) := by
  have hdiam_31_20 : rectGrid.diam < (31 / 20 : ℝ) := by
    rw [rectGrid_diam_eq, Real.sqrt_lt' (by norm_num)]; norm_num
  have hlt_sqrt13_1 : (31 / 20 : ℝ) < Real.sqrt 13 / 2 := by
    rw [lt_div_iff₀ (by norm_num), Real.lt_sqrt (by norm_num)]; norm_num
  have hd_2_0 : dist (rectGrid.vertex 0 (2, 0)) (rectGrid.vertex 1 (1, 1)) = Real.sqrt 10 / 2 := by
    rw [rectGrid_vertex, rectGrid_vertex, dist_R2_eq]; norm_num
    rw [← sq_eq_sq₀ (by positivity) (by positivity), div_pow, div_pow,
      Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num
  have hnot_2_0 : (2, 0) ∉ uniformStencil rectGrid (31 / 20) 0 (1, 1) := by
    rw [rectGrid_stencil_one_one_at_31_20]; decide
  have hnot_2_m1 : (2, -1) ∉ uniformStencil rectGrid (31 / 20) 0 (1, 1) := by
    rw [rectGrid_stencil_one_one_at_31_20]; decide
  have halpha_const_or_hat : ∀ W : ℝ → ℝ, (∀ t ∈ Set.Ico (0 : ℝ) 1, 0 < W t) →
      uniformAlpha rectGrid W (31 / 20) 0 (1, 1) (0, 0) = 1 / 4 := fun W hW ↦ by
    rw [uniformAlpha_eq_weight_div_sum rectGrid hdiam_31_20 hW, rectGrid_stencil_one_one_at_31_20]
    have hdist_eq : ∀ i ∈ ({(0, 0), (0, 1), (1, 0), (1, 1)} : Finset (ℤ × ℤ)),
        dist (rectGrid.vertex 0 i) (rectGrid.vertex 1 (1, 1)) = Real.sqrt 2 / 2 := fun i hi ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl <;>
        (rw [rectGrid_vertex, rectGrid_vertex, dist_R2_eq]; norm_num
         rw [← sq_eq_sq₀ (by positivity) (by positivity), inv_pow, div_pow,
           Real.sq_sqrt (by norm_num)]; norm_num)
    have hw_eq : ∀ i ∈ ({(0, 0), (0, 1), (1, 0), (1, 1)} : Finset (ℤ × ℤ)),
        uniformWeight rectGrid W (31 / 20) 0 (1, 1) i =
          uniformWeight rectGrid W (31 / 20) 0 (1, 1) (0, 0) := fun i hi ↦ by
      rw [uniformWeight_def, uniformWeight_def, hdist_eq i hi, hdist_eq (0, 0) (by simp)]
    have hsum : ∑ j ∈ ({(0, 0), (0, 1), (1, 0), (1, 1)} : Finset (ℤ × ℤ)),
        uniformWeight rectGrid W (31 / 20) 0 (1, 1) j =
        4 * uniformWeight rectGrid W (31 / 20) 0 (1, 1) (0, 0) := by
      rw [Finset.sum_congr rfl hw_eq, Finset.sum_const, Finset.card_eq_four.mpr
        ⟨(0, 0), (0, 1), (1, 0), (1, 1), by decide, by decide, by decide, by decide, by decide,
          by decide, rfl⟩, nsmul_eq_mul]; norm_num
    have hw0_pos : 0 < uniformWeight rectGrid W (31 / 20) 0 (1, 1) (0, 0) :=
      uniformWeight_pos_of_mem rectGrid (by norm_num) hW (by
        rw [rectGrid_stencil_one_one_at_31_20]; simp)
    rw [hsum, div_eq_iff (by positivity)]; ring
  have halpha_const : uniformAlpha rectGrid weightConst (31 / 20) 0 (1, 1) (0, 0) = 1 / 4 :=
    halpha_const_or_hat weightConst weightConst_pos_on_Ico
  have halpha_hat : uniformAlpha rectGrid weightHat (31 / 20) 0 (1, 1) (0, 0) = 1 / 4 :=
    halpha_const_or_hat weightHat weightHat_pos_on_Ico
  have hs2_lt : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs10_gt : 31 / 10 < Real.sqrt 10 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs10_lt : Real.sqrt 10 < 13 / 4 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have ha_neg : rectHatRawA (31 / 20) < 0 := by
    rw [rectHatRawA_def]; exact div_neg_of_pos_of_neg (by linarith) (by linarith)
  have hden_a31 : Real.sqrt 2 - 6 * (31 / 20 : ℝ) + 2 * Real.sqrt 10 < 0 := by linarith
  have hne_f_raw : (1 / 4 : ℝ) ≠ rectHatRawF (31 / 20) := by
    rw [rectHatRawF_def]; intro heq; have hmul := (eq_div_iff hden_a31.ne).mp heq
    have hs2_gt : (7 / 5 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  have hne_f_norm : (1 / 4 : ℝ) ≠ rectHatRawF (31 / 20) / 72 := by
    rw [rectHatRawF_def]; intro heq
    have hden72 : (Real.sqrt 2 - 6 * (31 / 20 : ℝ) + 2 * Real.sqrt 10) * 72 ≠ 0 :=
      mul_ne_zero hden_a31.ne (by norm_num)
    rw [div_div] at heq; have hmul := (eq_div_iff hden72).mp heq
    have hs10_gt' : (63 / 20 : ℝ) < Real.sqrt 10 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hs2_gt : (7 / 5 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  have hdiam_7_4 : rectGrid.diam < (7 / 4 : ℝ) := by
    rw [rectGrid_diam_eq, Real.sqrt_lt' (by norm_num)]; norm_num
  have hgt_sqrt10 : Real.sqrt 10 / 2 < (7 / 4 : ℝ) := by
    rw [div_lt_iff₀ (by norm_num), Real.sqrt_lt' (by norm_num)]; norm_num
  have hlt_sqrt13_2 : (7 / 4 : ℝ) < Real.sqrt 13 / 2 := by
    rw [lt_div_iff₀ (by norm_num), Real.lt_sqrt (by norm_num)]; norm_num
  have hs2_lt2 : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hden_c74 : 4 * Real.sqrt 2 - 9 * (7 / 4 : ℝ) + 4 ≠ 0 := by linarith
  have hs5_lt3 : Real.sqrt 5 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hden_b74 : Real.sqrt 5 - 4 * (7 / 4 : ℝ) + 2 ≠ 0 := by linarith
  have hs10_lt4 : Real.sqrt 10 < 4 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hden_a74 : Real.sqrt 2 - 6 * (7 / 4 : ℝ) + 2 * Real.sqrt 10 ≠ 0 := by linarith
  have halpha_74 : uniformAlpha rectGrid weightHat (7 / 4) 0 (0, 0) (0, 0) =
      rectHatRawH (7 / 4) / 72 := by
    rw [uniformAlpha_eq_weight_div_sum rectGrid hdiam_7_4 weightHat_pos_on_Ico,
      rectGrid_stencil_zero_zero_at_7_4]
    have hw00 : uniformWeight rectGrid weightHat (7 / 4) 0 (0, 0) (0, 0) = 1 := by
      rw [uniformWeight_def, weightHat_def, rectGrid_vertex, rectGrid_vertex]; simp
    have hw_card1 : ∀ i ∈ ({(1, 0), (-1, 0), (0, 1), (0, -1)} : Finset (ℤ × ℤ)),
        uniformWeight rectGrid weightHat (7 / 4) 0 (0, 0) i = 1 - 4 / 7 := fun i hi ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl <;>
        (rw [uniformWeight_def, weightHat_def, rectGrid_vertex, rectGrid_vertex, dist_R2_eq];
         norm_num)
    have hw_diag : ∀ i ∈ ({(1, 1), (1, -1), (-1, 1), (-1, -1)} : Finset (ℤ × ℤ)),
        uniformWeight rectGrid weightHat (7 / 4) 0 (0, 0) i = 1 - 4 * Real.sqrt 2 / 7 :=
      fun i hi ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl | rfl <;>
          (rw [uniformWeight_def, weightHat_def, rectGrid_vertex, rectGrid_vertex, dist_R2_eq];
           norm_num; ring)
    have hsplit : ({(-1 : ℤ), 0, 1} : Finset ℤ) ×ˢ ({(-1 : ℤ), 0, 1} : Finset ℤ) =
        {(0, 0), (1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (1, -1), (-1, 1), (-1, -1)} := by
      decide
    rw [hsplit]
    have hsum_val :
        ∑ j ∈ ({(0, 0), (1, 0), (-1, 0), (0, 1), (0, -1),
            (1, 1), (1, -1), (-1, 1), (-1, -1)} : Finset (ℤ × ℤ)),
            uniformWeight rectGrid weightHat (7 / 4) 0 (0, 0) j =
          (47 - 16 * Real.sqrt 2) / 7 := by
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_pair (by decide),
        hw00, hw_card1 (1, 0) (by simp), hw_card1 (-1, 0) (by simp),
        hw_card1 (0, 1) (by simp), hw_card1 (0, -1) (by simp),
        hw_diag (1, 1) (by simp), hw_diag (1, -1) (by simp),
        hw_diag (-1, 1) (by simp), hw_diag (-1, -1) (by simp)]
      ring
    rw [hw00, hsum_val, rectHatRawH_def, div_div, one_div, inv_div]
    rw [div_eq_div_iff (by linarith) (mul_ne_zero hden_c74 (by norm_num))]; ring
  have hne_74 : uniformAlpha rectGrid weightHat (7 / 4) 0 (0, 0) (0, 0) ≠ rectHatRawH (7 / 4) := by
    rw [halpha_74, ne_eq, div_eq_iff (by norm_num : (72 : ℝ) ≠ 0)]
    intro h; have hraw0 : rectHatRawH (7 / 4) = 0 := by linarith
    rw [rectHatRawH_def, div_eq_zero_iff] at hraw0
    rcases hraw0 with hnum | hden
    · norm_num at hnum
    · exact hden_c74 hden
  have hsum_00 : rectHatRawH (7 / 4) + 4 * rectHatRawE (7 / 4) + 4 * rectHatRawC (7 / 4) = 72 := by
    rw [rectHatRawH_def, rectHatRawE_def, rectHatRawC_def]
    let d : ℝ := 4 * Real.sqrt 2 - 9 * (7 / 4) + 4
    change (-72 * (7 / 4)) / d + 4 * ((-72 * ((7 / 4) - 1)) / d) +
      4 * ((-72 * ((7 / 4) - Real.sqrt 2)) / d) = 72
    have hd : d ≠ 0 := hden_c74; field_simp [hd]; ring
  have hsum_10 :
      2 * rectHatRawG (7 / 4) + 4 * rectHatRawD (7 / 4) + 2 * rectHatRawB (7 / 4) = 72 := by
    rw [rectHatRawG_def, rectHatRawD_def, rectHatRawB_def]
    let d : ℝ := Real.sqrt 5 - 4 * (7 / 4) + 2
    change 2 * ((-18 * (2 * (7 / 4) - 1)) / d) + 4 * ((-18 * (2 * (7 / 4) - Real.sqrt 5)) / d) +
      2 * ((-18 * (2 * (7 / 4) - 3)) / d) = 72
    have hd : d ≠ 0 := hden_b74; field_simp [hd]; ring
  have hsum_11 : 4 * rectHatRawF (7 / 4) + 8 * rectHatRawA (7 / 4) = 72 := by
    rw [rectHatRawF_def, rectHatRawA_def]
    let d : ℝ := Real.sqrt 2 - 6 * (7 / 4) + 2 * Real.sqrt 10
    change 4 * ((-18 * (2 * (7 / 4) - Real.sqrt 2)) / d) +
      8 * ((-18 * (2 * (7 / 4) - Real.sqrt 10)) / d) = 72
    have hd : d ≠ 0 := hden_a74; field_simp [hd]; ring
  exact ⟨⟨hdiam_31_20, by norm_num, hlt_sqrt13_1, hd_2_0, hnot_2_0, hnot_2_m1, halpha_const,
      by norm_num, ha_neg, halpha_hat, hne_f_raw, hne_f_norm⟩,
    ⟨hdiam_7_4, hgt_sqrt10, hlt_sqrt13_2, halpha_74, hne_74, hsum_00, hsum_10, hsum_11,
      by norm_num⟩⟩

end Papers.arxiv_2507_18976
