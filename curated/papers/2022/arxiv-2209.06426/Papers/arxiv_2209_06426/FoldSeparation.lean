module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dorian Florescu, Ayush Bhandari,
   "Multi-Dimensional Unlimited Sampling and Robust Reconstruction", arXiv:2209.06426 (v1),
   https://arxiv.org/abs/2209.06426. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_06426.SlicesAndUSF

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Folding-Time Separation, Well-Definedness, and Dynamic Range of Multi-Dimensional Modulo

Formalization of Section 3.4 and Appendix proofs (`Proofs/{FoldSep,WellDef,ModDynRange}.tex`) of
`arXiv:2209.06426v1`:

1. **Lemma 1 (`\label{lem:gr_Lipschitz_cont}`)**: Global Lipschitz continuity of
   `bandShiftedDiff` and `bandSupAbsDiff` for `k = 0` (`r = 1`), sharp restriction to
   `Set.Ici (foldTimeMD V B lam h f b k)` for `k ≥ 1` (`r ≥ 2`), and explicit `2 * Real.sinc`
   counterexample (`lem_gr_Lipschitz_cont_global_counterexample`) showing failure of global
   continuity and Lipschitz continuity at `k = 1` (`r = 2`).
2. **Proposition 2 (`\label{prop:fold_sep_multid}`)**: Inductive invariant `foldStep_invariant`
   and folding-time separation `foldTimeMD_sub_ge`, plus 1D compatibility
   (`moduloHysteresisMD_dim_one_eq`) and 1D separation (`\label{eq:separation}`).
3. **Lemma 2 (`\label{lem:unif_convergence}`) & Proposition 3 (`\label{prop:well_defined_op}`)**:
   Uniform decay of `firstSlice` on `rectBand` (`tendsto_firstSlice_rectBand_uniform`) and
   finiteness of positive-axis folds (`exists_isTerminalFoldCount`,
   `isTerminalFoldCount_maxFoldCountPos`).
4. **Proposition 4 (`\label{prop:mod_dyn_range}`)**: Strict dynamic-range bound
   `|moduloHysteresisMD V B lam h f y| < lam` (`abs_moduloHysteresisMD_lt`,
   `moduloHysteresisMD_mem_Icc`).
-/

public section
noncomputable section

namespace Papers.arxiv_2209_06426

open MeasureTheory Filter Set
open scoped InnerProductSpace Matrix Topology

/-! ### 1. Lemma 1: Lipschitz Continuity on Post-Fold Rays and Global Counterexample -/

section Lemma1

private theorem bddAbove_abs_bandShiftedDiff {D : ℕ} {V : Matrix (Fin D) (Fin D) ℝ}
    {Ω : Fin D → ℝ} {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : IsLatticePaleyWiener V Ω f)
    (B lam h : ℝ) (b : Fin (D - 1) → ℤ) (k : ℕ) (x₁ : ℝ) :
    BddAbove ((fun xbar ↦ |bandShiftedDiff V B lam h f b k xbar x₁|) '' rectBand B b) := by
  refine ⟨supNorm f + |partialResidualMD V B lam h f b k x₁|, ?_⟩
  rintro _ ⟨xbar, _, rfl⟩
  dsimp only
  rw [bandShiftedDiff_def, firstSlice_def, latticePullback_apply]
  linarith [abs_sub (f (V.toEuclideanLin (joinCoords x₁ xbar)))
    (partialResidualMD V B lam h f b k x₁),
    hf.abs_le_supNorm (V.toEuclideanLin (joinCoords x₁ xbar))]

private theorem abs_sSup_image_sub_le {α : Type*} {S : Set α} (hS : S.Nonempty)
    {u v : α → ℝ} (hu : BddAbove (u '' S)) (hv : BddAbove (v '' S))
    {M : ℝ} (huv : ∀ x ∈ S, |u x - v x| ≤ M) :
    |sSup (u '' S) - sSup (v '' S)| ≤ M := by
  have h1 : sSup (u '' S) ≤ sSup (v '' S) + M := by
    refine csSup_le (hS.image u) ?_
    rintro _ ⟨x, hx, rfl⟩
    have hux : u x - v x ≤ M := (abs_le.mp (huv x hx)).2
    linarith [le_csSup hv ⟨x, hx, rfl⟩]
  have h2 : sSup (v '' S) ≤ sSup (u '' S) + M := by
    refine csSup_le (hS.image v) ?_
    rintro _ ⟨x, hx, rfl⟩
    have hvx : -(u x - v x) ≤ M := by linarith [(abs_le.mp (huv x hx)).1]
    linarith [le_csSup hu ⟨x, hx, rfl⟩]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem le_norm_toLp_zero {D : ℕ} [NeZero D] {Ω : Fin D → ℝ} (hΩ₀ : 0 ≤ Ω 0) :
    Ω 0 ≤ ‖(WithLp.toLp 2 Ω : EuclideanSpace ℝ (Fin D))‖ := by
  rw [← Real.sqrt_sq hΩ₀, ← Real.sqrt_sq (norm_nonneg _), PiLp.norm_sq_eq_of_L2]
  refine Real.sqrt_le_sqrt ?_
  simpa [Real.norm_eq_abs, sq_abs] using
    Finset.single_le_sum (fun d _ ↦ sq_nonneg (Ω d)) (Finset.mem_univ (0 : Fin D))

/-- Base case (`k = 0`, `r = 1`) of Lemma 1 (`\label{lem:gr_Lipschitz_cont}`): global Lipschitz
continuity of `bandShiftedDiff` on `ℝ^D`. -/
theorem abs_bandShiftedDiff_zero_sub_le {D : ℕ} {V : Matrix (Fin D) (Fin D) ℝ}
    (hV : IsUnit V.det) {Ω : Fin D → ℝ} (hΩ : ∀ d, 0 ≤ Ω d) (B lam h : ℝ)
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : IsLatticePaleyWiener V Ω f)
    (b : Fin (D - 1) → ℤ) (xbar ybar : EuclideanSpace ℝ (Fin (D - 1))) (x₁ y₁ : ℝ) :
    |bandShiftedDiff V B lam h f b 0 xbar x₁ - bandShiftedDiff V B lam h f b 0 ybar y₁| ≤
      ‖(WithLp.toLp 2 Ω : EuclideanSpace ℝ (Fin D))‖ * supNorm f *
        ‖joinCoords x₁ xbar - joinCoords y₁ ybar‖ := by
  have heq : bandShiftedDiff V B lam h f b 0 xbar x₁ -
      bandShiftedDiff V B lam h f b 0 ybar y₁ =
      firstSlice V f xbar x₁ - firstSlice V f ybar y₁ := by
    simp only [bandShiftedDiff_def, partialResidualMD_zero]; ring
  rw [heq]
  exact abs_firstSlice_sub_le hV hΩ hf xbar ybar x₁ y₁

/-- Base case (`k = 0`, `r = 1`) of Lemma 1 for `|bandShiftedDiff|`. -/
theorem abs_abs_bandShiftedDiff_zero_sub_le {D : ℕ} {V : Matrix (Fin D) (Fin D) ℝ}
    (hV : IsUnit V.det) {Ω : Fin D → ℝ} (hΩ : ∀ d, 0 ≤ Ω d) (B lam h : ℝ)
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : IsLatticePaleyWiener V Ω f)
    (b : Fin (D - 1) → ℤ) (xbar ybar : EuclideanSpace ℝ (Fin (D - 1))) (x₁ y₁ : ℝ) :
    |(|bandShiftedDiff V B lam h f b 0 xbar x₁| -
        |bandShiftedDiff V B lam h f b 0 ybar y₁|)| ≤
      ‖(WithLp.toLp 2 Ω : EuclideanSpace ℝ (Fin D))‖ * supNorm f *
        ‖joinCoords x₁ xbar - joinCoords y₁ ybar‖ :=
  (abs_abs_sub_abs_le _ _).trans
    (abs_bandShiftedDiff_zero_sub_le hV hΩ B lam h hf b xbar ybar x₁ y₁)

/-- Base case (`k = 0`, `r = 1`) of Lemma 1 (`\label{lem:gr_Lipschitz_cont}`) for
`bandSupAbsDiff` on `ℝ` with sharp constant `Ω 0 * supNorm f`. -/
theorem abs_bandSupAbsDiff_zero_sub_le {D : ℕ} [NeZero D] {V : Matrix (Fin D) (Fin D) ℝ}
    (hV : IsUnit V.det) {Ω : Fin D → ℝ} (hΩ₀ : 0 ≤ Ω 0) {B : ℝ} (hB : 0 < B) (lam h : ℝ)
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : IsLatticePaleyWiener V Ω f)
    (b : Fin (D - 1) → ℤ) (x₁ y₁ : ℝ) :
    |bandSupAbsDiff V B lam h f b 0 x₁ - bandSupAbsDiff V B lam h f b 0 y₁| ≤
      Ω 0 * supNorm f * |x₁ - y₁| := by
  rw [bandSupAbsDiff_def, bandSupAbsDiff_def]
  refine abs_sSup_image_sub_le (rectBand_nonempty hB b)
    (bddAbove_abs_bandShiftedDiff hf B lam h b 0 x₁)
    (bddAbove_abs_bandShiftedDiff hf B lam h b 0 y₁) fun xbar _ ↦ ?_
  refine (abs_abs_sub_abs_le _ _).trans ?_
  have heq : bandShiftedDiff V B lam h f b 0 xbar x₁ -
      bandShiftedDiff V B lam h f b 0 xbar y₁ =
      firstSlice V f xbar x₁ - firstSlice V f xbar y₁ := by
    simp only [bandShiftedDiff_def, partialResidualMD_zero]; ring
  rw [heq]
  exact abs_firstSlice_sub_le_first hV hΩ₀ hf xbar x₁ y₁

/-- Base case (`k = 0`, `r = 1`) of Lemma 1 for `bandSupAbsDiff` with constant
`‖Ω‖₂ * supNorm f`. -/
theorem abs_bandSupAbsDiff_zero_sub_le_norm {D : ℕ} [NeZero D] {V : Matrix (Fin D) (Fin D) ℝ}
    (hV : IsUnit V.det) {Ω : Fin D → ℝ} (hΩ₀ : 0 ≤ Ω 0) {B : ℝ} (hB : 0 < B) (lam h : ℝ)
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : IsLatticePaleyWiener V Ω f)
    (b : Fin (D - 1) → ℤ) (x₁ y₁ : ℝ) :
    |bandSupAbsDiff V B lam h f b 0 x₁ - bandSupAbsDiff V B lam h f b 0 y₁| ≤
      ‖(WithLp.toLp 2 Ω : EuclideanSpace ℝ (Fin D))‖ * supNorm f * |x₁ - y₁| :=
  (abs_bandSupAbsDiff_zero_sub_le hV hΩ₀ hB lam h hf b x₁ y₁).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_norm_toLp_zero hΩ₀) (supNorm_nonneg f)) (abs_nonneg _))

/-- On `Set.Ici (foldTimeMD V B lam h f b k)`, `partialResidualMD V B lam h f b k` is constant
whenever folding times up to `k` are nondecreasing. -/
theorem partialResidualMD_eq_on_Ici {D : ℕ} (V : Matrix (Fin D) (Fin D) ℝ) (B lam h : ℝ)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (b : Fin (D - 1) → ℤ) (k : ℕ)
    (hmono : ∀ i j, i ≤ j → j ≤ k → foldTimeMD V B lam h f b i ≤ foldTimeMD V B lam h f b j)
    {x₁ : ℝ} (hx₁ : foldTimeMD V B lam h f b k ≤ x₁) :
    partialResidualMD V B lam h f b k x₁ =
      h * ((bandInitConst V B lam h f b : ℝ) +
        ∑ r ∈ Finset.Icc 1 k, (foldSignMD V B lam h f b r : ℝ)) := by
  rw [partialResidualMD_eq_sum]
  congr 2
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrk : r ≤ k := (Finset.mem_Icc.mp hr).2
  exact ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot ((hmono r k hrk le_rfl).trans hx₁))

/-- General step (`r = k + 1`) of Lemma 1 (`\label{lem:gr_Lipschitz_cont}`): `bandShiftedDiff`
is Lipschitz-continuous on `Set.Ici (foldTimeMD V B lam h f b k)`. -/
theorem abs_bandShiftedDiff_sub_le_on_Ici {D : ℕ} {V : Matrix (Fin D) (Fin D) ℝ}
    (hV : IsUnit V.det) {Ω : Fin D → ℝ} (hΩ : ∀ d, 0 ≤ Ω d) (B lam h : ℝ)
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : IsLatticePaleyWiener V Ω f)
    (b : Fin (D - 1) → ℤ) (k : ℕ)
    (hmono : ∀ i j, i ≤ j → j ≤ k → foldTimeMD V B lam h f b i ≤ foldTimeMD V B lam h f b j)
    (xbar ybar : EuclideanSpace ℝ (Fin (D - 1)))
    {x₁ y₁ : ℝ} (hx₁ : x₁ ∈ Set.Ici (foldTimeMD V B lam h f b k))
    (hy₁ : y₁ ∈ Set.Ici (foldTimeMD V B lam h f b k)) :
    |bandShiftedDiff V B lam h f b k xbar x₁ - bandShiftedDiff V B lam h f b k ybar y₁| ≤
      ‖(WithLp.toLp 2 Ω : EuclideanSpace ℝ (Fin D))‖ * supNorm f *
        ‖joinCoords x₁ xbar - joinCoords y₁ ybar‖ := by
  have heq : bandShiftedDiff V B lam h f b k xbar x₁ -
      bandShiftedDiff V B lam h f b k ybar y₁ =
      firstSlice V f xbar x₁ - firstSlice V f ybar y₁ := by
    simp only [bandShiftedDiff_def, partialResidualMD_eq_on_Ici V B lam h f b k hmono hx₁,
      partialResidualMD_eq_on_Ici V B lam h f b k hmono hy₁]
    ring
  rw [heq]
  exact abs_firstSlice_sub_le hV hΩ hf xbar ybar x₁ y₁

/-- General step (`r = k + 1`) of Lemma 1 for `|bandShiftedDiff|` on
`Set.Ici (foldTimeMD V B lam h f b k)`. -/
theorem abs_abs_bandShiftedDiff_sub_le_on_Ici {D : ℕ} {V : Matrix (Fin D) (Fin D) ℝ}
    (hV : IsUnit V.det) {Ω : Fin D → ℝ} (hΩ : ∀ d, 0 ≤ Ω d) (B lam h : ℝ)
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : IsLatticePaleyWiener V Ω f)
    (b : Fin (D - 1) → ℤ) (k : ℕ)
    (hmono : ∀ i j, i ≤ j → j ≤ k → foldTimeMD V B lam h f b i ≤ foldTimeMD V B lam h f b j)
    (xbar ybar : EuclideanSpace ℝ (Fin (D - 1)))
    {x₁ y₁ : ℝ} (hx₁ : x₁ ∈ Set.Ici (foldTimeMD V B lam h f b k))
    (hy₁ : y₁ ∈ Set.Ici (foldTimeMD V B lam h f b k)) :
    |(|bandShiftedDiff V B lam h f b k xbar x₁| -
        |bandShiftedDiff V B lam h f b k ybar y₁|)| ≤
      ‖(WithLp.toLp 2 Ω : EuclideanSpace ℝ (Fin D))‖ * supNorm f *
        ‖joinCoords x₁ xbar - joinCoords y₁ ybar‖ :=
  (abs_abs_sub_abs_le _ _).trans
    (abs_bandShiftedDiff_sub_le_on_Ici hV hΩ B lam h hf b k hmono xbar ybar hx₁ hy₁)

/-- General step (`r = k + 1`) of Lemma 1 (`\label{lem:gr_Lipschitz_cont}`) for
`bandSupAbsDiff` on `Set.Ici (foldTimeMD V B lam h f b k)`. -/
theorem abs_bandSupAbsDiff_sub_le_on_Ici {D : ℕ} [NeZero D] {V : Matrix (Fin D) (Fin D) ℝ}
    (hV : IsUnit V.det) {Ω : Fin D → ℝ} (hΩ₀ : 0 ≤ Ω 0) {B : ℝ} (hB : 0 < B) (lam h : ℝ)
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : IsLatticePaleyWiener V Ω f)
    (b : Fin (D - 1) → ℤ) (k : ℕ)
    (hmono : ∀ i j, i ≤ j → j ≤ k → foldTimeMD V B lam h f b i ≤ foldTimeMD V B lam h f b j)
    {x₁ y₁ : ℝ} (hx₁ : x₁ ∈ Set.Ici (foldTimeMD V B lam h f b k))
    (hy₁ : y₁ ∈ Set.Ici (foldTimeMD V B lam h f b k)) :
    |bandSupAbsDiff V B lam h f b k x₁ - bandSupAbsDiff V B lam h f b k y₁| ≤
      Ω 0 * supNorm f * |x₁ - y₁| := by
  rw [bandSupAbsDiff_def, bandSupAbsDiff_def]
  refine abs_sSup_image_sub_le (rectBand_nonempty hB b)
    (bddAbove_abs_bandShiftedDiff hf B lam h b k x₁)
    (bddAbove_abs_bandShiftedDiff hf B lam h b k y₁) fun xbar _ ↦ ?_
  refine (abs_abs_sub_abs_le _ _).trans ?_
  have heq : bandShiftedDiff V B lam h f b k xbar x₁ -
      bandShiftedDiff V B lam h f b k xbar y₁ =
      firstSlice V f xbar x₁ - firstSlice V f xbar y₁ := by
    simp only [bandShiftedDiff_def, partialResidualMD_eq_on_Ici V B lam h f b k hmono hx₁,
      partialResidualMD_eq_on_Ici V B lam h f b k hmono hy₁]
    ring
  rw [heq]
  exact abs_firstSlice_sub_le_first hV hΩ₀ hf xbar x₁ y₁

private theorem not_continuous_and_not_lipschitz_of_tendsto_nhdsLT {g : ℝ → ℝ} {τ L : ℝ}
    (htend : Tendsto g (𝓝[<] τ) (nhds L)) (hne : L ≠ g τ) :
    ¬ Continuous g ∧ ∀ C : ℝ, 0 ≤ C → ∃ x₁ y₁ : ℝ, C * |x₁ - y₁| < |g x₁ - g y₁| := by
  refine ⟨fun hc ↦ hne (tendsto_nhds_unique htend
    ((hc.continuousAt.tendsto).mono_left nhdsWithin_le_nhds)), fun C hC ↦ ?_⟩
  set ε : ℝ := |L - g τ| / 2
  have hε : 0 < ε := half_pos (abs_sub_pos.mpr hne)
  set δ : ℝ := ε / (C + 1)
  have hδ : 0 < δ := div_pos hε (by linarith)
  have hmem₁ : Ioo (τ - δ) τ ∈ 𝓝[<] τ := Ioo_mem_nhdsLT (sub_lt_self τ hδ)
  have hmem₂ : g ⁻¹' Metric.ball L ε ∈ 𝓝[<] τ := htend (Metric.ball_mem_nhds L hε)
  obtain ⟨x₁, hx₁_mem⟩ := Filter.nonempty_of_mem (inter_mem hmem₁ hmem₂)
  refine ⟨x₁, τ, ?_⟩
  have habs_lt : |x₁ - τ| < δ :=
    abs_sub_lt_iff.mpr ⟨by linarith [hx₁_mem.1.2], by linarith [hx₁_mem.1.1]⟩
  have hleft : C * |x₁ - τ| < ε :=
    (mul_le_mul_of_nonneg_left habs_lt.le hC).trans_lt
      ((mul_lt_mul_of_pos_right (by linarith) hδ).trans_eq (mul_div_cancel₀ ε (by linarith)))
  have htri : |L - g τ| ≤ |L - g x₁| + |g x₁ - g τ| := abs_sub_le L (g x₁) (g τ)
  rw [abs_sub_comm L (g x₁)] at htri
  have hball : |g x₁ - L| < ε := Real.dist_eq _ _ ▸ Metric.mem_ball.mp hx₁_mem.2
  have h2ε : 2 * ε = |L - g τ| := by dsimp only [ε]; ring
  linarith

/-- **Counterexample to global Lipschitz continuity in Lemma 1 (`\label{lem:gr_Lipschitz_cont}`)**:
for `D = 1`, `V = 1`, `Ω = 1`, `λ = 1`, `h = 1/2`, `B = 1`, and `f(x) = 2 sinc(x₀)`, `f` lies in
`PW_Ω(ℝ)` with `intraBandVar < min(h/2, 2λ - 3h)` and at least two folds, yet for `r = 2`
(`k = 1`) neither `bandShiftedDiff V B lam h f 0 1 0` nor `bandSupAbsDiff V B lam h f 0 1` is
continuous or Lipschitz-continuous on `ℝ`. -/
theorem lem_gr_Lipschitz_cont_global_counterexample :
    let V : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Ω : Fin 1 → ℝ := fun _ ↦ 1
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ 2 * Real.sinc (x 0)
    IsLatticePaleyWiener V Ω f ∧
      intraBandVar V 1 f < min ((1 / 2 : ℝ) / 2) (2 * 1 - 3 * (1 / 2)) ∧
      (foldLevelSet V 1 1 (1 / 2) f 0 0).Nonempty ∧
      (foldLevelSet V 1 1 (1 / 2) f 0 1).Nonempty ∧
      ¬ Continuous (bandShiftedDiff V 1 1 (1 / 2) f 0 1 0) ∧
      ¬ Continuous (bandSupAbsDiff V 1 1 (1 / 2) f 0 1) ∧
      (∃ x₁ y₁ : ℝ,
        ‖(WithLp.toLp 2 Ω : EuclideanSpace ℝ (Fin 1))‖ * supNorm f * |x₁ - y₁| <
          |bandShiftedDiff V 1 1 (1 / 2) f 0 1 0 x₁ -
            bandShiftedDiff V 1 1 (1 / 2) f 0 1 0 y₁|) ∧
      (∃ x₁ y₁ : ℝ,
        ‖(WithLp.toLp 2 Ω : EuclideanSpace ℝ (Fin 1))‖ * supNorm f * |x₁ - y₁| <
          |bandSupAbsDiff V 1 1 (1 / 2) f 0 1 x₁ -
            bandSupAbsDiff V 1 1 (1 / 2) f 0 1 y₁|) := by
  let V : Matrix (Fin 1) (Fin 1) ℝ := 1
  let Ω : Fin 1 → ℝ := fun _ ↦ 1
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ 2 * Real.sinc (x 0)
  have hf_cont : Continuous f :=
    continuous_const.mul
      (Real.continuous_sinc.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous)
  have hpw : IsLatticePaleyWiener V Ω f := by
    rw [isLatticePaleyWiener_one_iff_real]
    refine ⟨hf_cont, ?_⟩
    simpa [f, Ω, Pi.smul_def, smul_eq_mul] using isRealBandLimited_sinc.smul 2
  have hslice : ∀ (xbar : EuclideanSpace ℝ (Fin (1 - 1))) (x₁ : ℝ),
      firstSlice V f xbar x₁ = 2 * Real.sinc x₁ := fun xbar x₁ ↦ by
    rw [firstSlice_def, latticePullback_apply]
    dsimp only [f, V]
    congr 1
    simp [Matrix.toEuclideanLin]
  have himg : ∀ (b : Fin (1 - 1) → ℤ) (c : ℝ),
      (fun _ : EuclideanSpace ℝ (Fin (1 - 1)) ↦ c) '' rectBand 1 b = {c} := fun b c ↦ by
    ext y; simp only [mem_image, mem_rectBand_iff, mem_singleton_iff]
    exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨0, fun j ↦ Fin.elim0 j, h.symm⟩⟩
  have hvar : intraBandVar V 1 f < min ((1 / 2 : ℝ) / 2) (2 * 1 - 3 * (1 / 2)) := by
    have hosc : ∀ (b : Fin (1 - 1) → ℤ) (x₁ : ℝ), bandOscillation V 1 f b x₁ = 0 := fun b x₁ ↦ by
      rw [bandOscillation_def]
      have h1 : (fun xbar ↦ firstSlice V f xbar x₁) '' rectBand 1 b = {2 * Real.sinc x₁} := by
        simpa only [hslice] using himg b (2 * Real.sinc x₁)
      rw [h1, csSup_singleton, csInf_singleton, sub_self]
    have hrange : (Set.range fun p : (Fin (1 - 1) → ℤ) × ℝ ↦ bandOscillation V 1 f p.1 p.2) =
        {0} := by
      ext y; simp only [mem_range, mem_singleton_iff]
      exact ⟨fun ⟨p, hp⟩ ↦ hp.symm.trans (hosc p.1 p.2), fun h ↦ ⟨(0, 0), (hosc 0 0).trans h.symm⟩⟩
    rw [intraBandVar_def, hrange, csSup_singleton]
    norm_num
  have hinit : bandInitConst V 1 1 (1 / 2) f 0 = 5 := by
    rw [bandInitConst_def]
    have h1 : (fun xbar ↦ firstSlice V f xbar 0) '' rectBand 1 0 = {2} := by
      simpa only [hslice, Real.sinc_zero, mul_one] using himg 0 2
    rw [h1, csInf_singleton]
    norm_num
  have hdiff0 : ∀ x₁ : ℝ, bandShiftedDiff V 1 1 (1 / 2) f 0 0 0 x₁ = 2 * Real.sinc x₁ - 5 / 2 :=
    fun x₁ ↦ by
      rw [bandShiftedDiff_def, hslice, partialResidualMD_zero, hinit]; norm_num
  have hsup0 : ∀ x₁ : ℝ, bandSupAbsDiff V 1 1 (1 / 2) f 0 0 x₁ = |2 * Real.sinc x₁ - 5 / 2| :=
    fun x₁ ↦ by
      rw [bandSupAbsDiff_def]
      have h1 : (fun xbar ↦ |bandShiftedDiff V 1 1 (1 / 2) f 0 0 xbar x₁|) '' rectBand 1 0 =
          {|2 * Real.sinc x₁ - 5 / 2|} := by
        have hcongr : (fun xbar ↦ |bandShiftedDiff V 1 1 (1 / 2) f 0 0 xbar x₁|) =
            fun _ ↦ |2 * Real.sinc x₁ - 5 / 2| := by
          ext xbar
          have hxbar : xbar = 0 := by ext j; exact Fin.elim0 j
          rw [hxbar, hdiff0]
        rw [hcongr]; exact himg 0 _
      rw [h1, csSup_singleton]
  let g₀ : ℝ → ℝ := fun x₁ ↦ |2 * Real.sinc x₁ - 5 / 2|
  have hg₀_cont : Continuous g₀ :=
    ((continuous_const.mul Real.continuous_sinc).sub continuous_const).abs
  have hg₀_0 : g₀ 0 = 1 / 2 := by dsimp only [g₀]; rw [Real.sinc_zero]; norm_num
  have hg₀_pi : g₀ Real.pi = 5 / 2 := by
    dsimp only [g₀]; rw [Real.sinc_of_ne_zero Real.pi_ne_zero, Real.sin_pi]; norm_num
  have hne0 : (foldLevelSet V 1 1 (1 / 2) f 0 0).Nonempty := by
    obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ := intermediate_value_Icc Real.pi_pos.le
      hg₀_cont.continuousOn (show (1 : ℝ) ∈ Icc (g₀ 0) (g₀ Real.pi) by
        rw [hg₀_0, hg₀_pi]; constructor <;> norm_num)
    have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_mem.1 fun h ↦ by
      rw [← h, hg₀_0] at ht₀_eq; norm_num at ht₀_eq
    exact ⟨t₀, mem_foldLevelSet_iff.mpr ⟨by simpa [foldTimeMD_zero] using ht₀_pos,
      (hsup0 t₀).trans ht₀_eq⟩⟩
  set τ₁ : ℝ := foldTimeMD V 1 1 (1 / 2) f 0 1
  have hτ₁_def : τ₁ = sInf (foldLevelSet V 1 1 (1 / 2) f 0 0) := foldTimeMD_succ _ _ _ _ _ _ 0
  have hbdd0 : BddBelow (foldLevelSet V 1 1 (1 / 2) f 0 0) :=
    ⟨0, fun _ hx ↦ by simpa [foldTimeMD_zero] using (mem_foldLevelSet_iff.mp hx).1.le⟩
  have hg₀_τ₁ : g₀ τ₁ = 1 := by
    by_contra hne_one
    obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.mp hg₀_cont.continuousAt
      (|g₀ τ₁ - 1|) (abs_sub_pos.mpr hne_one)
    have hle : τ₁ + η ≤ τ₁ := by
      rw [hτ₁_def]; refine le_csInf hne0 fun t ht ↦ ?_
      have hτ₁_le : τ₁ ≤ t := hτ₁_def ▸ csInf_le hbdd0 ht
      by_contra hlt
      have hdist : dist t τ₁ < η := by rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith
      have hgt : g₀ t = 1 := by simpa only [hsup0, g₀] using (mem_foldLevelSet_iff.mp ht).2
      have hlt' := hη hdist
      rw [Real.dist_eq, hgt, abs_sub_comm 1 (g₀ τ₁)] at hlt'
      exact lt_irrefl _ hlt'
    linarith
  have hsinc_τ₁ : 2 * Real.sinc τ₁ - 5 / 2 = -1 := by
    have hle : 2 * Real.sinc τ₁ - 5 / 2 ≤ -1 / 2 := by
      linarith [(abs_le.mp (Real.abs_sinc_le_one τ₁)).2]
    have habs : |2 * Real.sinc τ₁ - 5 / 2| = 1 := hg₀_τ₁
    rw [abs_of_neg (by linarith)] at habs
    linarith
  have hs₁ : foldSignMD V 1 1 (1 / 2) f 0 1 = -1 := by
    have horig : bandOrigin 1 (0 : Fin (1 - 1) → ℤ) = 0 := by ext j; exact Fin.elim0 j
    rw [foldSignMD_succ, horig, hdiff0, hsinc_τ₁, intSign_of_neg (by norm_num)]
  have hres1 : ∀ x₁ : ℝ, partialResidualMD V 1 1 (1 / 2) f 0 1 x₁ =
      5 / 2 + if τ₁ ≤ x₁ then -1 / 2 else 0 := fun x₁ ↦ by
    rw [partialResidualMD_succ, partialResidualMD_zero, hinit, hs₁]
    split_ifs <;> norm_num
  have hdiff1 : ∀ x₁ : ℝ, bandShiftedDiff V 1 1 (1 / 2) f 0 1 0 x₁ =
      2 * Real.sinc x₁ - (5 / 2 + if τ₁ ≤ x₁ then -1 / 2 else 0) := fun x₁ ↦ by
    rw [bandShiftedDiff_def, hslice, hres1]
  have hsup1 : ∀ x₁ : ℝ, bandSupAbsDiff V 1 1 (1 / 2) f 0 1 x₁ =
      |2 * Real.sinc x₁ - (5 / 2 + if τ₁ ≤ x₁ then -1 / 2 else 0)| := fun x₁ ↦ by
    rw [bandSupAbsDiff_def]
    have hcongr : (fun xbar ↦ |bandShiftedDiff V 1 1 (1 / 2) f 0 1 xbar x₁|) =
        fun _ ↦ |2 * Real.sinc x₁ - (5 / 2 + if τ₁ ≤ x₁ then -1 / 2 else 0)| := by
      ext xbar
      have hxbar : xbar = 0 := by ext j; exact Fin.elim0 j
      rw [hxbar, hdiff1]
    rw [hcongr, himg 0 _, csSup_singleton]
  have hdiff1_τ₁ : bandShiftedDiff V 1 1 (1 / 2) f 0 1 0 τ₁ = -1 / 2 := by
    rw [hdiff1, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]; linarith
  have hsup1_τ₁ : bandSupAbsDiff V 1 1 (1 / 2) f 0 1 τ₁ = 1 / 2 := by
    rw [hsup1, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h,
      show 2 * Real.sinc τ₁ - (5 / 2 + -1 / 2) = -1 / 2 by linarith]
    norm_num
  have htend_diff : Tendsto (bandShiftedDiff V 1 1 (1 / 2) f 0 1 0) (𝓝[<] τ₁) (nhds (-1)) := by
    have hcont : Continuous fun x₁ : ℝ ↦ 2 * Real.sinc x₁ - 5 / 2 :=
      (continuous_const.mul Real.continuous_sinc).sub continuous_const
    refine ((hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_).trans_eq ?_
    · filter_upwards [self_mem_nhdsWithin] with x₁ (hx₁ : x₁ < τ₁)
      rw [hdiff1, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hx₁), add_zero]
    · rw [hsinc_τ₁]
  have htend_sup : Tendsto (bandSupAbsDiff V 1 1 (1 / 2) f 0 1) (𝓝[<] τ₁) (nhds 1) := by
    have hcongr : (fun x₁ : ℝ ↦ |bandShiftedDiff V 1 1 (1 / 2) f 0 1 0 x₁|) =
        bandSupAbsDiff V 1 1 (1 / 2) f 0 1 := funext fun x₁ ↦ by rw [hsup1, hdiff1]
    rw [← hcongr]
    simpa [hsinc_τ₁] using htend_diff.abs
  have hC_nn : 0 ≤ ‖(WithLp.toLp 2 Ω : EuclideanSpace ℝ (Fin 1))‖ * supNorm f :=
    mul_nonneg (norm_nonneg _) (supNorm_nonneg f)
  have hbad_diff := not_continuous_and_not_lipschitz_of_tendsto_nhdsLT htend_diff
    (by rw [hdiff1_τ₁]; norm_num)
  have hbad_sup := not_continuous_and_not_lipschitz_of_tendsto_nhdsLT htend_sup
    (by rw [hsup1_τ₁]; norm_num)
  have hne1 : (foldLevelSet V 1 1 (1 / 2) f 0 1).Nonempty := by
    let g₁ : ℝ → ℝ := fun x₁ ↦ |2 * Real.sinc x₁ - 2|
    have hg₁_cont : Continuous g₁ :=
      ((continuous_const.mul Real.continuous_sinc).sub continuous_const).abs
    have hg₁_τ₁ : g₁ τ₁ = 1 / 2 := by
      dsimp only [g₁]; rw [show 2 * Real.sinc τ₁ - 2 = -1 / 2 by linarith]; norm_num
    let M : ℝ := max (τ₁ + 1) 4
    have hτ₁_lt_M : τ₁ < M := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have h4_le_M : 4 ≤ M := le_max_right _ _
    have hsinc_M : |Real.sinc M| ≤ 1 / 4 := by
      have hM_pos : 0 < M := lt_of_lt_of_le (by norm_num) h4_le_M
      rw [Real.sinc_of_ne_zero hM_pos.ne', abs_div, abs_of_pos hM_pos]
      have hdiv : |Real.sin M| / M ≤ 1 / M :=
        div_le_div_of_nonneg_right (Real.abs_sin_le_one M) hM_pos.le
      have hinv : (1 : ℝ) / M ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h4_le_M
      exact hdiv.trans hinv
    have hg₁_M : 3 / 2 ≤ g₁ M := by
      have hM_le : 2 * Real.sinc M ≤ 1 / 2 := by linarith [(abs_le.mp hsinc_M).2]
      dsimp only [g₁]; rw [abs_of_neg (by linarith)]; linarith
    obtain ⟨t₁, ht₁_mem, ht₁_eq⟩ := intermediate_value_Icc hτ₁_lt_M.le
      hg₁_cont.continuousOn (show (1 : ℝ) ∈ Icc (g₁ τ₁) (g₁ M) by
        rw [hg₁_τ₁]; exact ⟨by norm_num, by linarith⟩)
    have ht₁_gt : τ₁ < t₁ := lt_of_le_of_ne ht₁_mem.1 fun h ↦ by
      rw [← h, hg₁_τ₁] at ht₁_eq; norm_num at ht₁_eq
    refine ⟨t₁, mem_foldLevelSet_iff.mpr ⟨ht₁_gt, ?_⟩⟩
    rw [hsup1, ite_eq_left_iff.mpr fun h ↦ absurd ht₁_gt.le h,
      show 2 * Real.sinc t₁ - (5 / 2 + -1 / 2) = 2 * Real.sinc t₁ - 2 by ring]
    exact ht₁_eq
  exact ⟨hpw, hvar, hne0, hne1, hbad_diff.1, hbad_sup.1, hbad_diff.2 _ hC_nn, hbad_sup.2 _ hC_nn⟩

end Lemma1

end Papers.arxiv_2209_06426
