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

public import Papers.arxiv_2209_06426.FoldSeparation
public import Papers.arxiv_2209_06426.BandVariation

import Mathlib.Topology.Order.IntermediateValue

/-!
# Operator Properties of Multi-Dimensional Modulo-Hysteresis

Formalization of the core structural properties of the multi-dimensional modulo-hysteresis
operator (`arXiv:2209.06426v1`, Section 3.4 and `Proofs/{FoldSep,WellDef,ModDynRange}.tex`):

1. **Band oscillation and initial bound (`\label{eq:init}`)**: nonnegativity and reflection
   invariance of `intraBandVar` and `bandInitConst`, and the initial amplitude bound
   `bandSupAbsDiff V B lam h f b 0 0 ≤ lam - h`.
2. **Inductive fold invariant and Proposition 2 (`\label{prop:fold_sep_multid}`)**: monotonicity,
   strict separation, sign characterization, and folding-time lower bound `foldTimeMD_sub_ge`.
3. **Lemma 2 (`\label{lem:unif_convergence}`) and Proposition 3 (`\label{prop:well_defined_op}`)**:
   uniform decay of `firstSlice` over rectangular bands (`tendsto_firstSlice_rectBand_uniform`),
   finiteness of positive-axis folds (`exists_isTerminalFoldCount`,
   `isTerminalFoldCount_maxFoldCountPos`), and post-terminal sub-threshold bound
   (`bandSupAbsDiff_lt_of_ge_terminal`).
4. **Proposition 4 (`\label{prop:mod_dyn_range}`) and residual APIs**: piecewise residual
   identities, integer-multiple structure, strict dynamic-range bound
   `|moduloHysteresisMD V B lam h f y| < lam`, two-sided fold-time separation
   (`foldTimeMDInt_sub_ge`), and one-dimensional separation (`\label{eq:separation}`).
-/

public section
noncomputable section

namespace Papers.arxiv_2209_06426

open MeasureTheory Filter Set
open scoped InnerProductSpace Matrix Topology

/-! ### 1. Basic Band Oscillation and Initial Bound -/

section BasicOscillation

private theorem isBounded_rectBand_op {D : ℕ} (B : ℝ) (b : Fin (D - 1) → ℤ) :
    Bornology.IsBounded (rectBand B b) := by
  let c : Fin (D - 1) → ℝ := fun j ↦ max (|(b j : ℝ) * B|) (|((b j : ℝ) + 1) * B|)
  refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin (D - 1))))
    (r := Real.sqrt (∑ j : Fin (D - 1), c j ^ 2))).subset fun xbar hx ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right, ← Real.sqrt_sq (norm_nonneg _),
    PiLp.norm_sq_eq_of_L2]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ ↦ ?_)
  obtain ⟨hlo, hhi⟩ := mem_rectBand_iff.mp hx j
  have hc0 : 0 ≤ c j := (abs_nonneg _).trans (le_max_left _ _)
  have h1 : -c j ≤ (b j : ℝ) * B := by
    linarith [neg_abs_le ((b j : ℝ) * B), le_max_left (|(b j : ℝ) * B|) (|((b j : ℝ) + 1) * B|)]
  have h2 : ((b j : ℝ) + 1) * B ≤ c j := by
    linarith [le_abs_self (((b j : ℝ) + 1) * B),
      le_max_right (|(b j : ℝ) * B|) (|((b j : ℝ) + 1) * B|)]
  rw [Real.norm_eq_abs]; refine sq_le_sq.mpr ?_
  rw [abs_abs, abs_of_nonneg hc0]; exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem continuous_firstSlice_tail {D : ℕ} (V : Matrix (Fin D) (Fin D) ℝ)
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : Continuous f) (x₁ : ℝ) :
    Continuous fun xbar : EuclideanSpace ℝ (Fin (D - 1)) ↦ firstSlice V f xbar x₁ := by
  have hVlin : Continuous (V.toEuclideanLin : EuclideanSpace ℝ (Fin D) → _) :=
    (V.toEuclideanLin).toContinuousLinearMap.continuous
  rw [show (fun xbar ↦ firstSlice V f xbar x₁) =
      fun xbar ↦ f (V.toEuclideanLin (joinCoords x₁ xbar)) from
      funext fun _ ↦ (firstSlice_def ..).trans (latticePullback_apply ..)]
  exact hf.comp (hVlin.comp (continuous_joinCoords.comp (continuous_const.prodMk continuous_id)))

private theorem bddAbove_image_firstSlice {D : ℕ} (V : Matrix (Fin D) (Fin D) ℝ) (B : ℝ)
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : Continuous f) (b : Fin (D - 1) → ℤ) (x₁ : ℝ) :
    BddAbove ((fun xbar ↦ firstSlice V f xbar x₁) '' rectBand B b) :=
  ((isBounded_rectBand_op B b).isCompact_closure.image
    (continuous_firstSlice_tail V hf x₁)).bddAbove.mono (Set.image_mono subset_closure)

private theorem bddBelow_image_firstSlice {D : ℕ} (V : Matrix (Fin D) (Fin D) ℝ) (B : ℝ)
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : Continuous f) (b : Fin (D - 1) → ℤ) (x₁ : ℝ) :
    BddBelow ((fun xbar ↦ firstSlice V f xbar x₁) '' rectBand B b) :=
  ((isBounded_rectBand_op B b).isCompact_closure.image
    (continuous_firstSlice_tail V hf x₁)).bddBelow.mono (Set.image_mono subset_closure)

private theorem abs_bandShiftedDiff_le_bandSupAbsDiff {D : ℕ} {V : Matrix (Fin D) (Fin D) ℝ}
    {Ω : Fin D → ℝ} {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : IsLatticePaleyWiener V Ω f)
    {B lam h : ℝ} {b : Fin (D - 1) → ℤ} {xbar : EuclideanSpace ℝ (Fin (D - 1))}
    (hxbar : xbar ∈ rectBand B b) (k : ℕ) (x₁ : ℝ) :
    |bandShiftedDiff V B lam h f b k xbar x₁| ≤ bandSupAbsDiff V B lam h f b k x₁ := by
  rw [bandSupAbsDiff_def]
  have hbdd : BddAbove ((fun z ↦ |bandShiftedDiff V B lam h f b k z x₁|) '' rectBand B b) := by
    refine ⟨supNorm f + |partialResidualMD V B lam h f b k x₁|, ?_⟩
    rintro _ ⟨z, _, rfl⟩
    dsimp only
    rw [bandShiftedDiff_def, firstSlice_def, latticePullback_apply]
    linarith [abs_sub (f (V.toEuclideanLin (joinCoords x₁ z)))
      (partialResidualMD V B lam h f b k x₁),
      hf.abs_le_supNorm (V.toEuclideanLin (joinCoords x₁ z))]
  exact le_csSup hbdd ⟨xbar, hxbar, rfl⟩

/-- Nonnegativity of pointwise intra-band oscillation for continuous `f` and `0 < B`. -/
theorem bandOscillation_nonneg {D : ℕ} (V : Matrix (Fin D) (Fin D) ℝ) {B : ℝ} (hB : 0 < B)
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : Continuous f) (b : Fin (D - 1) → ℤ) (x₁ : ℝ) :
    0 ≤ bandOscillation V B f b x₁ := by
  rw [bandOscillation_def, sub_nonneg]
  obtain ⟨xbar, hxbar⟩ := rectBand_nonempty hB b
  exact (csInf_le (bddBelow_image_firstSlice V B hf b x₁) ⟨xbar, hxbar, rfl⟩).trans
    (le_csSup (bddAbove_image_firstSlice V B hf b x₁) ⟨xbar, hxbar, rfl⟩)

/-- Pointwise band oscillation is bounded above by the global intra-band variation. -/
theorem bandOscillation_le_intraBandVar {D : ℕ} {V : Matrix (Fin D) (Fin D) ℝ} (hV : IsUnit V.det)
    {Ω : Fin D → ℝ} (hΩ : ∀ d, 0 ≤ Ω d) {B : ℝ} (hB : 0 < B)
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : IsLatticePaleyWiener V Ω f)
    (b : Fin (D - 1) → ℤ) (x₁ : ℝ) :
    bandOscillation V B f b x₁ ≤ intraBandVar V B f := by
  rw [intraBandVar_def]
  refine le_csSup ⟨supNorm f * (B * Real.sqrt (D : ℝ)) *
      ‖(WithLp.toLp 2 Ω : EuclideanSpace ℝ (Fin D))‖, ?_⟩ ⟨(b, x₁), rfl⟩
  rintro _ ⟨⟨b', x₁'⟩, rfl⟩
  exact bandOscillation_le hV hΩ hB hf b' x₁'

/-- Nonnegativity of the global intra-band variation `intraBandVar V B f`. -/
theorem intraBandVar_nonneg {D : ℕ} {V : Matrix (Fin D) (Fin D) ℝ} (hV : IsUnit V.det)
    {Ω : Fin D → ℝ} (hΩ : ∀ d, 0 ≤ Ω d) {B : ℝ} (hB : 0 < B)
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : IsLatticePaleyWiener V Ω f) :
    0 ≤ intraBandVar V B f :=
  (bandOscillation_nonneg V hB hf.continuous 0 0).trans
    (bandOscillation_le_intraBandVar hV hΩ hB hf 0 0)

private theorem bandOscillation_reflectFirst {D : ℕ} [NeZero D] {V : Matrix (Fin D) (Fin D) ℝ}
    (hV : IsUnit V.det) (B : ℝ) (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (b : Fin (D - 1) → ℤ) (x₁ : ℝ) :
    bandOscillation V B (reflectFirst V f) b x₁ = bandOscillation V B f b (-x₁) := by
  simp only [bandOscillation_def, firstSlice_reflectFirst hV]

/-- First-coordinate reflection preserves the global intra-band variation `intraBandVar`. -/
theorem intraBandVar_reflectFirst {D : ℕ} [NeZero D] {V : Matrix (Fin D) (Fin D) ℝ}
    (hV : IsUnit V.det) (B : ℝ) (f : EuclideanSpace ℝ (Fin D) → ℝ) :
    intraBandVar V B (reflectFirst V f) = intraBandVar V B f := by
  rw [intraBandVar_def, intraBandVar_def]; congr 1; ext y
  simp only [Set.mem_range, Prod.exists, bandOscillation_reflectFirst hV]
  exact ⟨fun ⟨b, x₁, h⟩ ↦ ⟨b, -x₁, h⟩, fun ⟨b, x₁, h⟩ ↦ ⟨b, -x₁, by simpa using h⟩⟩

/-- First-coordinate reflection preserves the initial integer offset `bandInitConst`. -/
theorem bandInitConst_reflectFirst {D : ℕ} [NeZero D] {V : Matrix (Fin D) (Fin D) ℝ}
    (hV : IsUnit V.det) (B lam h : ℝ) (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (b : Fin (D - 1) → ℤ) :
    bandInitConst V B lam h (reflectFirst V f) b = bandInitConst V B lam h f b := by
  simp only [bandInitConst_def, firstSlice_reflectFirst hV, neg_zero]

private theorem params_of_intraBandVar_lt {D : ℕ} {V : Matrix (Fin D) (Fin D) ℝ}
    (hV : IsUnit V.det) {Ω : Fin D → ℝ} (hΩ : ∀ d, 0 ≤ Ω d) {B lam h : ℝ} (hB : 0 < B)
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : IsLatticePaleyWiener V Ω f)
    (hvar : intraBandVar V B f < min (h / 2) (2 * lam - 3 * h)) :
    0 < h ∧ 3 * h < 2 * lam ∧ intraBandVar V B f < h / 2 ∧
      intraBandVar V B f < 2 * lam - 3 * h := by
  have hnn : 0 ≤ intraBandVar V B f := intraBandVar_nonneg hV hΩ hB hf
  have h1 : intraBandVar V B f < h / 2 := hvar.trans_le (min_le_left _ _)
  have h2 : intraBandVar V B f < 2 * lam - 3 * h := hvar.trans_le (min_le_right _ _)
  exact ⟨by linarith, by linarith, h1, h2⟩

/-- Initial band-amplitude bound `g₁(0) ≤ λ - h` under the small intra-band variation condition. -/
theorem bandSupAbsDiff_zero_zero_le {D : ℕ} {V : Matrix (Fin D) (Fin D) ℝ} (hV : IsUnit V.det)
    {Ω : Fin D → ℝ} (hΩ : ∀ d, 0 ≤ Ω d) {B lam h : ℝ} (hB : 0 < B)
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : IsLatticePaleyWiener V Ω f)
    (hvar : intraBandVar V B f < min (h / 2) (2 * lam - 3 * h)) (b : Fin (D - 1) → ℤ) :
    bandSupAbsDiff V B lam h f b 0 0 ≤ lam - h := by
  obtain ⟨hh, _, _, hvar₂⟩ := params_of_intraBandVar_lt hV hΩ hB hf hvar
  set S : Set ℝ := (fun xbar ↦ firstSlice V f xbar 0) '' rectBand B b
  have hbdd_hi : BddAbove S := bddAbove_image_firstSlice V B hf.continuous b 0
  have hbdd_lo : BddBelow S := bddBelow_image_firstSlice V B hf.continuous b 0
  set x : ℝ := (sInf S + lam) / h
  have hfl_le : (⌊x⌋ : ℝ) ≤ x := Int.floor_le x
  have hlt_fl : x < (⌊x⌋ : ℝ) + 1 := Int.lt_floor_add_one x
  have hM_eq : (bandInitConst V B lam h f b : ℝ) = (⌊x⌋ : ℝ) - 1 := by
    rw [bandInitConst_def]; push_cast; rfl
  have hM_hi : h * (bandInitConst V B lam h f b : ℝ) ≤ sInf S + lam - h := by
    have hmul : h * ((⌊x⌋ : ℝ) - 1) ≤ h * (x - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hh.le
    rw [hM_eq]; dsimp only [x] at hmul
    have hx_mul : h * ((sInf S + lam) / h - 1) = sInf S + lam - h := by field_simp [hh.ne']
    linarith
  have hM_lo : sInf S + lam - 2 * h < h * (bandInitConst V B lam h f b : ℝ) := by
    have hmul : h * (x - 2) < h * ((⌊x⌋ : ℝ) - 1) := mul_lt_mul_of_pos_left (by linarith) hh
    rw [hM_eq]; dsimp only [x] at hmul
    have hx_mul : h * ((sInf S + lam) / h - 2) = sInf S + lam - 2 * h := by field_simp [hh.ne']
    linarith
  have hosc : sSup S - sInf S ≤ intraBandVar V B f := by
    simpa [bandOscillation_def, S] using bandOscillation_le_intraBandVar hV hΩ hB hf b 0
  rw [bandSupAbsDiff_def]
  refine csSup_le ((rectBand_nonempty hB b).image _) ?_
  rintro _ ⟨xbar, hxbar, rfl⟩
  dsimp only
  rw [bandShiftedDiff_def, partialResidualMD_zero]
  have hlo : sInf S ≤ firstSlice V f xbar 0 := csInf_le hbdd_lo ⟨xbar, hxbar, rfl⟩
  have hhi : firstSlice V f xbar 0 ≤ sSup S := le_csSup hbdd_hi ⟨xbar, hxbar, rfl⟩
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end BasicOscillation

/-! ### 2. Inductive Fold Invariant and Folding-Time Separation -/

section FoldSeparationProp

private theorem continuousOn_bandSupAbsDiff_Ici {D : ℕ} [NeZero D] {V : Matrix (Fin D) (Fin D) ℝ}
    (hV : IsUnit V.det) {Ω : Fin D → ℝ} (hΩ₀ : 0 ≤ Ω 0) {B : ℝ} (hB : 0 < B) (lam h : ℝ)
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : IsLatticePaleyWiener V Ω f)
    (b : Fin (D - 1) → ℤ) (k : ℕ)
    (hmono : ∀ i j, i ≤ j → j ≤ k → foldTimeMD V B lam h f b i ≤ foldTimeMD V B lam h f b j) :
    ContinuousOn (bandSupAbsDiff V B lam h f b k) (Set.Ici (foldTimeMD V B lam h f b k)) := by
  let L : ℝ := Ω 0 * supNorm f
  have hL : 0 ≤ L := mul_nonneg hΩ₀ (supNorm_nonneg f)
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  refine ⟨ε / (L + 1), div_pos hε (by linarith), fun y hy hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have hlip := abs_bandSupAbsDiff_sub_le_on_Ici hV hΩ₀ hB lam h hf b k hmono hy hx
  have hbound : L * |y - x| < ε :=
    (mul_le_mul_of_nonneg_left hdist.le hL).trans_lt
      ((mul_lt_mul_of_pos_right (by linarith : L < L + 1) (div_pos hε (by linarith))).trans_eq
        (mul_div_cancel₀ ε (by linarith)))
  exact hlip.trans_lt hbound

private theorem sSup_sub_const_image {α : Type*} {A : Set α} (hA : A.Nonempty)
    {u : α → ℝ} (hbdd : BddAbove (u '' A)) (c : ℝ) :
    sSup ((fun x ↦ u x - c) '' A) = sSup (u '' A) - c := by
  have hbdd' : BddAbove ((fun x ↦ u x - c) '' A) := by
    obtain ⟨M, hM⟩ := hbdd; exact ⟨M - c, by rintro _ ⟨x, hx, rfl⟩; linarith [hM ⟨x, hx, rfl⟩]⟩
  refine le_antisymm (csSup_le (hA.image _) ?_) ?_
  · rintro _ ⟨x, hx, rfl⟩; linarith [le_csSup hbdd ⟨x, hx, rfl⟩]
  · have hle : sSup (u '' A) ≤ sSup ((fun x ↦ u x - c) '' A) + c :=
      csSup_le (hA.image _) fun _ ⟨x, hx, h⟩ ↦ h ▸ by linarith [le_csSup hbdd' ⟨x, hx, rfl⟩]
    linarith

private theorem sInf_sub_const_image {α : Type*} {A : Set α} (hA : A.Nonempty)
    {u : α → ℝ} (hbdd : BddBelow (u '' A)) (c : ℝ) :
    sInf ((fun x ↦ u x - c) '' A) = sInf (u '' A) - c := by
  have hbdd' : BddBelow ((fun x ↦ u x - c) '' A) := by
    obtain ⟨m, hm⟩ := hbdd; exact ⟨m - c, by rintro _ ⟨x, hx, rfl⟩; linarith [hm ⟨x, hx, rfl⟩]⟩
  refine le_antisymm ?_ (le_csInf (hA.image _) ?_)
  · have hle : sInf ((fun x ↦ u x - c) '' A) + c ≤ sInf (u '' A) :=
      le_csInf (hA.image _) fun _ ⟨x, hx, h⟩ ↦ h ▸ by linarith [csInf_le hbdd' ⟨x, hx, rfl⟩]
    linarith
  · rintro _ ⟨x, hx, rfl⟩; linarith [csInf_le hbdd ⟨x, hx, rfl⟩]

private theorem sSup_abs_image_eq_max {α : Type*} {A : Set α} (hA : A.Nonempty)
    {u : α → ℝ} (hhi : BddAbove (u '' A)) (hlo : BddBelow (u '' A)) :
    sSup ((fun x ↦ |u x|) '' A) = max (sSup (u '' A)) (-sInf (u '' A)) := by
  have habs_bdd : BddAbove ((fun x ↦ |u x|) '' A) := by
    obtain ⟨M, hM⟩ := hhi; obtain ⟨m, hm⟩ := hlo
    refine ⟨max M (-m), ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact abs_le.mpr ⟨by linarith [hm ⟨x, hx, rfl⟩, le_max_right M (-m)],
      (hM ⟨x, hx, rfl⟩).trans (le_max_left M (-m))⟩
  refine le_antisymm (csSup_le (hA.image _) ?_) (max_le ?_ ?_)
  · rintro _ ⟨x, hx, rfl⟩
    have h1 : sInf (u '' A) ≤ u x := csInf_le hlo ⟨x, hx, rfl⟩
    have h2 : u x ≤ sSup (u '' A) := le_csSup hhi ⟨x, hx, rfl⟩
    have hm1 : sSup (u '' A) ≤ max (sSup (u '' A)) (-sInf (u '' A)) := le_max_left _ _
    have hm2 : -sInf (u '' A) ≤ max (sSup (u '' A)) (-sInf (u '' A)) := le_max_right _ _
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · refine csSup_le (hA.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact (le_abs_self (u x)).trans (le_csSup habs_bdd ⟨x, hx, rfl⟩)
  · have hle : -sSup ((fun x ↦ |u x|) '' A) ≤ sInf (u '' A) := by
      refine le_csInf (hA.image _) ?_
      rintro _ ⟨x, hx, rfl⟩
      linarith [neg_abs_le (u x), le_csSup habs_bdd ⟨x, hx, rfl⟩]
    linarith

private theorem foldStep_next_sign_and_bound {D : ℕ} {V : Matrix (Fin D) (Fin D) ℝ}
    (hV : IsUnit V.det) {Ω : Fin D → ℝ} (hΩ : ∀ d, 0 ≤ Ω d) {B lam h : ℝ} (hB : 0 < B)
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : IsLatticePaleyWiener V Ω f)
    (hvar : intraBandVar V B f < min (h / 2) (2 * lam - 3 * h)) (b : Fin (D - 1) → ℤ) (r : ℕ)
    (hat : bandSupAbsDiff V B lam h f b r (foldTimeMD V B lam h f b (r + 1)) = lam) :
    (foldSignMD V B lam h f b (r + 1) = 1 ∨ foldSignMD V B lam h f b (r + 1) = -1) ∧
      bandSupAbsDiff V B lam h f b (r + 1) (foldTimeMD V B lam h f b (r + 1)) ≤ lam - h := by
  obtain ⟨hh, h3h, hvar₁, _⟩ := params_of_intraBandVar_lt hV hΩ hB hf hvar
  set τ : ℝ := foldTimeMD V B lam h f b (r + 1)
  set c : ℝ := partialResidualMD V B lam h f b r τ
  let u : EuclideanSpace ℝ (Fin (D - 1)) → ℝ := fun xbar ↦ bandShiftedDiff V B lam h f b r xbar τ
  have hu_eq : u = fun xbar ↦ firstSlice V f xbar τ - c := funext fun _ ↦ bandShiftedDiff_def ..
  have hne : (rectBand B b).Nonempty := rectBand_nonempty hB b
  have hhi0 := bddAbove_image_firstSlice V B hf.continuous b τ
  have hlo0 := bddBelow_image_firstSlice V B hf.continuous b τ
  have hhi : BddAbove (u '' rectBand B b) := by
    obtain ⟨M, hM⟩ := hhi0
    exact ⟨M - c, by rintro _ ⟨xbar, hx, rfl⟩; rw [hu_eq]; linarith [hM ⟨xbar, hx, rfl⟩]⟩
  have hlo : BddBelow (u '' rectBand B b) := by
    obtain ⟨m, hm⟩ := hlo0
    exact ⟨m - c, by rintro _ ⟨xbar, hx, rfl⟩; rw [hu_eq]; linarith [hm ⟨xbar, hx, rfl⟩]⟩
  have hosc_u : sSup (u '' rectBand B b) - sInf (u '' rectBand B b) < h / 2 := by
    rw [hu_eq, sSup_sub_const_image hne hhi0 c, sInf_sub_const_image hne hlo0 c]
    have hosc := (bandOscillation_le_intraBandVar hV hΩ hB hf b τ).trans_lt hvar₁
    rw [bandOscillation_def] at hosc; linarith
  have hmax : max (sSup (u '' rectBand B b)) (-sInf (u '' rectBand B b)) = lam := by
    rw [← sSup_abs_image_eq_max hne hhi hlo, ← bandSupAbsDiff_def]; exact hat
  have horig_mem : bandOrigin B b ∈ rectBand B b := bandOrigin_mem_rectBand hB b
  rcases max_choice (sSup (u '' rectBand B b)) (-sInf (u '' rectBand B b)) with hcase | hcase
  · have hsup_eq : sSup (u '' rectBand B b) = lam := hcase.symm.trans hmax
    have hu_pos : ∀ xbar ∈ rectBand B b, lam - h / 2 < u xbar ∧ u xbar ≤ lam := fun xbar hx ↦ by
      have h1 : sInf (u '' rectBand B b) ≤ u xbar := csInf_le hlo ⟨xbar, hx, rfl⟩
      have h2 : u xbar ≤ sSup (u '' rectBand B b) := le_csSup hhi ⟨xbar, hx, rfl⟩
      exact ⟨by linarith, by linarith⟩
    have hsign1 : foldSignMD V B lam h f b (r + 1) = 1 := by
      rw [foldSignMD_succ]; exact intSign_of_pos (by linarith [(hu_pos _ horig_mem).1])
    refine ⟨Or.inl hsign1, ?_⟩
    rw [bandSupAbsDiff_def]; refine csSup_le (hne.image _) ?_
    rintro _ ⟨xbar, hx, rfl⟩; dsimp only
    have hshift : bandShiftedDiff V B lam h f b (r + 1) xbar τ = u xbar - h := by
      rw [bandShiftedDiff_def, partialResidualMD_succ,
        ite_eq_left_iff.mpr fun hnot ↦ absurd (le_refl τ) hnot, hsign1]
      dsimp only [u, c]; rw [bandShiftedDiff_def]; push_cast; ring
    rw [hshift]; have ⟨hlo_x, hhi_x⟩ := hu_pos xbar hx
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have hinf_eq : -sInf (u '' rectBand B b) = lam := hcase.symm.trans hmax
    have hu_neg : ∀ xbar ∈ rectBand B b, -lam ≤ u xbar ∧ u xbar < -lam + h / 2 := fun xbar hx ↦ by
      have h1 : sInf (u '' rectBand B b) ≤ u xbar := csInf_le hlo ⟨xbar, hx, rfl⟩
      have h2 : u xbar ≤ sSup (u '' rectBand B b) := le_csSup hhi ⟨xbar, hx, rfl⟩
      exact ⟨by linarith, by linarith⟩
    have hsign_neg : foldSignMD V B lam h f b (r + 1) = -1 := by
      rw [foldSignMD_succ]; exact intSign_of_neg (by linarith [(hu_neg _ horig_mem).2])
    refine ⟨Or.inr hsign_neg, ?_⟩
    rw [bandSupAbsDiff_def]; refine csSup_le (hne.image _) ?_
    rintro _ ⟨xbar, hx, rfl⟩; dsimp only
    have hshift : bandShiftedDiff V B lam h f b (r + 1) xbar τ = u xbar + h := by
      rw [bandShiftedDiff_def, partialResidualMD_succ,
        ite_eq_left_iff.mpr fun hnot ↦ absurd (le_refl τ) hnot, hsign_neg]
      dsimp only [u, c]; rw [bandShiftedDiff_def]; push_cast; ring
    rw [hshift]; have ⟨hlo_x, hhi_x⟩ := hu_neg xbar hx
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Inductive invariant along the first `R` folding steps in band `b`: monotonicity, strict
progression, start/end threshold values, strict sub-threshold behavior on `[τ_k, τ_{k+1})`,
unit-magnitude signs `±1`, and Lipschitz fold-time separation. -/
theorem foldStep_invariant {D : ℕ} [NeZero D] {V : Matrix (Fin D) (Fin D) ℝ} (hV : IsUnit V.det)
    {Ω : Fin D → ℝ} (hΩ : ∀ d, 0 ≤ Ω d) {B lam h : ℝ} (hB : 0 < B)
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : IsLatticePaleyWiener V Ω f)
    (hvar : intraBandVar V B f < min (h / 2) (2 * lam - 3 * h)) (b : Fin (D - 1) → ℤ) (R : ℕ)
    (hne : ∀ k < R, (foldLevelSet V B lam h f b k).Nonempty) :
    (∀ i j, i ≤ j → j ≤ R → foldTimeMD V B lam h f b i ≤ foldTimeMD V B lam h f b j) ∧
    (∀ k < R, foldTimeMD V B lam h f b k < foldTimeMD V B lam h f b (k + 1)) ∧
    (∀ k ≤ R, bandSupAbsDiff V B lam h f b k (foldTimeMD V B lam h f b k) ≤ lam - h) ∧
    (∀ k < R, bandSupAbsDiff V B lam h f b k (foldTimeMD V B lam h f b (k + 1)) = lam) ∧
    (∀ k < R, ∀ x₁ ∈ Set.Ico (foldTimeMD V B lam h f b k) (foldTimeMD V B lam h f b (k + 1)),
      bandSupAbsDiff V B lam h f b k x₁ < lam) ∧
    (∀ k < R, foldSignMD V B lam h f b (k + 1) = 1 ∨ foldSignMD V B lam h f b (k + 1) = -1) ∧
    (∀ k < R, h ≤ Ω 0 * supNorm f *
      (foldTimeMD V B lam h f b (k + 1) - foldTimeMD V B lam h f b k)) := by
  obtain ⟨hh, _, _, _⟩ := params_of_intraBandVar_lt hV hΩ hB hf hvar
  induction R with
  | zero =>
    refine ⟨fun i j hij hj ↦ by
      have : i = 0 := by omega
      have : j = 0 := by omega
      subst_vars; exact le_rfl,
      fun _ hk ↦ absurd hk (Nat.not_lt_zero _),
      fun k hk ↦ by
        have : k = 0 := by omega
        subst_vars; simpa [foldTimeMD_zero] using bandSupAbsDiff_zero_zero_le hV hΩ hB hf hvar b,
      fun _ hk ↦ absurd hk (Nat.not_lt_zero _),
      fun _ hk ↦ absurd hk (Nat.not_lt_zero _),
      fun _ hk ↦ absurd hk (Nat.not_lt_zero _),
      fun _ hk ↦ absurd hk (Nat.not_lt_zero _)⟩
  | succ r ih =>
    obtain ⟨hmono_r, hstrict_r, hstart_r, hnext_r, hbelow_r, hsign_r, hsep_r⟩ :=
      ih fun k hk ↦ hne k (Nat.lt_succ_of_lt hk)
    have hne_r : (foldLevelSet V B lam h f b r).Nonempty := hne r (Nat.lt_succ_self r)
    set τr : ℝ := foldTimeMD V B lam h f b r
    set τnext : ℝ := foldTimeMD V B lam h f b (r + 1)
    have hτnext_eq : τnext = sInf (foldLevelSet V B lam h f b r) := foldTimeMD_succ ..
    set g : ℝ → ℝ := bandSupAbsDiff V B lam h f b r
    have hg_cont : ContinuousOn g (Set.Ici τr) :=
      continuousOn_bandSupAbsDiff_Ici hV (hΩ 0) hB lam h hf b r hmono_r
    have hbdd_r : BddBelow (foldLevelSet V B lam h f b r) :=
      ⟨τr, fun _ ht ↦ (mem_foldLevelSet_iff.mp ht).1.le⟩
    have hτ_le : τr ≤ τnext := hτnext_eq.symm ▸ le_csInf hne_r fun _ ht ↦
      (mem_foldLevelSet_iff.mp ht).1.le
    have hg_next : g τnext = lam := by
      by_contra hneq
      obtain ⟨δ, hδ, hcontδ⟩ := Metric.continuousOn_iff.mp hg_cont τnext hτ_le
        (|g τnext - lam|) (abs_sub_pos.mpr hneq)
      have hle_inf : τnext + δ ≤ τnext := by
        rw [hτnext_eq]
        refine le_csInf hne_r fun t ht ↦ ?_
        have hτnext_le : τnext ≤ t := hτnext_eq ▸ csInf_le hbdd_r ht
        by_contra hlt
        rw [← hτnext_eq] at hlt
        have hdist : dist t τnext < δ := by
          rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith
        have hgt := hcontδ t (mem_foldLevelSet_iff.mp ht).1.le hdist
        rw [Real.dist_eq] at hgt
        have hgt_eq : g t = lam := (mem_foldLevelSet_iff.mp ht).2
        rw [hgt_eq, abs_sub_comm lam (g τnext)] at hgt
        exact lt_irrefl _ hgt
      linarith
    have hg_start : g τr ≤ lam - h := hstart_r r le_rfl
    have hτ_lt : τr < τnext := lt_of_le_of_ne hτ_le fun heq ↦ by rw [← heq] at hg_next; linarith
    have hsep_next : h ≤ Ω 0 * supNorm f * (τnext - τr) := by
      have hlip := abs_bandSupAbsDiff_sub_le_on_Ici hV (hΩ 0) hB lam h hf b r hmono_r hτ_le le_rfl
      rw [abs_of_pos (sub_pos.mpr hτ_lt)] at hlip
      exact (show h ≤ |g τnext - g τr| from (by linarith : h ≤ g τnext - g τr).trans
        (le_abs_self _)).trans hlip
    have hbelow_next : ∀ x₁ ∈ Set.Ico τr τnext, g x₁ < lam := fun x₁ hx₁ ↦ by
      by_contra hnot; push Not at hnot
      obtain ⟨t, ht_mem, ht_eq⟩ := intermediate_value_Icc hx₁.1
        (hg_cont.mono fun _ hz ↦ hz.1) ⟨by linarith, hnot⟩
      have ht_gt : τr < t := lt_of_le_of_ne ht_mem.1 fun h0 ↦ by rw [← h0] at ht_eq; linarith
      have hinf_le : τnext ≤ t :=
        hτnext_eq ▸ csInf_le hbdd_r (mem_foldLevelSet_iff.mpr ⟨ht_gt, ht_eq⟩)
      linarith [ht_mem.2, hx₁.2]
    obtain ⟨hsign_next, hstart_next⟩ := foldStep_next_sign_and_bound hV hΩ hB hf hvar b r hg_next
    refine ⟨fun i j hij hj ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_,
      fun k hk ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · rcases Nat.lt_or_eq_of_le hj with hlt | rfl
      · exact hmono_r i j hij (Nat.lt_succ_iff.mp hlt)
      · rcases Nat.lt_or_eq_of_le hij with hi | rfl
        · exact (hmono_r i r (Nat.lt_succ_iff.mp hi) le_rfl).trans hτ_le
        · exact le_rfl
    · exact (Nat.lt_succ_iff_lt_or_eq.mp hk).elim (hstrict_r k) (fun h ↦ h ▸ hτ_lt)
    · exact (Nat.lt_or_eq_of_le hk).elim (fun h ↦ hstart_r k (Nat.lt_succ_iff.mp h))
        (fun h ↦ h ▸ hstart_next)
    · exact (Nat.lt_succ_iff_lt_or_eq.mp hk).elim (hnext_r k) (fun h ↦ h ▸ hg_next)
    · exact (Nat.lt_succ_iff_lt_or_eq.mp hk).elim (hbelow_r k) (fun h ↦ h ▸ hbelow_next)
    · exact (Nat.lt_succ_iff_lt_or_eq.mp hk).elim (hsign_r k) (fun h ↦ h ▸ hsign_next)
    · exact (Nat.lt_succ_iff_lt_or_eq.mp hk).elim (hsep_r k) (fun h ↦ h ▸ hsep_next)

/-- Multi-dimensional folding-time separation: if the first `r + 1` fold level sets in band `b`
are nonempty under the small intra-band variation condition, then `0 < Ω 0 * supNorm f` and
`τ_{b,r+1} - τ_{b,r} ≥ h / (Ω 0 * supNorm f)`. -/
theorem foldTimeMD_sub_ge {D : ℕ} [NeZero D] {V : Matrix (Fin D) (Fin D) ℝ} (hV : IsUnit V.det)
    {Ω : Fin D → ℝ} (hΩ : ∀ d, 0 ≤ Ω d) {B lam h : ℝ} (hB : 0 < B)
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : IsLatticePaleyWiener V Ω f)
    (hvar : intraBandVar V B f < min (h / 2) (2 * lam - 3 * h)) (b : Fin (D - 1) → ℤ) {r : ℕ}
    (hne : ∀ k ≤ r, (foldLevelSet V B lam h f b k).Nonempty) :
    0 < Ω 0 * supNorm f ∧
      h / (Ω 0 * supNorm f) ≤
        foldTimeMD V B lam h f b (r + 1) - foldTimeMD V B lam h f b r := by
  obtain ⟨hh, _, _, _⟩ := params_of_intraBandVar_lt hV hΩ hB hf hvar
  obtain ⟨_, hstrict, _, _, _, _, hsep⟩ :=
    foldStep_invariant hV hΩ hB hf hvar b (r + 1) fun k hk ↦ hne k (Nat.lt_succ_iff.mp hk)
  have hdt : 0 < foldTimeMD V B lam h f b (r + 1) - foldTimeMD V B lam h f b r :=
    sub_pos.mpr (hstrict r (Nat.lt_succ_self r))
  have hmul := hsep r (Nat.lt_succ_self r)
  have hLpos : 0 < Ω 0 * supNorm f := by
    by_contra hle; push Not at hle
    have : Ω 0 * supNorm f *
        (foldTimeMD V B lam h f b (r + 1) - foldTimeMD V B lam h f b r) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hle hdt.le
    linarith
  exact ⟨hLpos, (div_le_iff₀ hLpos).mpr (by linarith)⟩

end FoldSeparationProp

/-! ### 3. Uniform Band Decay and Finiteness of Folding Times -/

section WellDefinedOperator

private theorem norm_joinCoords_same_head {D : ℕ} [NeZero D] (x₁ : ℝ)
    (xbar ybar : EuclideanSpace ℝ (Fin (D - 1))) :
    ‖joinCoords x₁ xbar - joinCoords x₁ ybar‖ = ‖xbar - ybar‖ := by
  have hsq : ‖joinCoords x₁ xbar - joinCoords x₁ ybar‖ ^ 2 = ‖xbar - ybar‖ ^ 2 := by
    rw [← dist_eq_norm, ← dist_eq_norm, dist_joinCoords_sq, sub_self, zero_pow two_ne_zero,
      zero_add]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Uniform decay of `firstSlice V f xbar x₁` as `x₁ → +∞` across a rectangular band
`rectBand B b`. -/
theorem tendsto_firstSlice_rectBand_uniform {D : ℕ} [NeZero D] {V : Matrix (Fin D) (Fin D) ℝ}
    (hV : IsUnit V.det) {Ω : Fin D → ℝ} (hΩ : ∀ d, 0 ≤ Ω d) (B : ℝ)
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : IsLatticePaleyWiener V Ω f)
    (b : Fin (D - 1) → ℤ) {ε : ℝ} (hε : 0 < ε) :
    ∃ x₁Star : ℝ, 0 < x₁Star ∧
      ∀ x₁ > x₁Star, ∀ xbar ∈ rectBand B b, |firstSlice V f xbar x₁| < ε := by
  let L : ℝ := ‖(WithLp.toLp 2 Ω : EuclideanSpace ℝ (Fin D))‖ * supNorm f
  have hL : 0 ≤ L := mul_nonneg (norm_nonneg _) (supNorm_nonneg f)
  let δ : ℝ := ε / (2 * (L + 1))
  have hδ : 0 < δ := div_pos hε (by linarith)
  have hLδ : L * δ < ε / 2 := by
    have hlt : L * δ < (L + 1) * δ := mul_lt_mul_of_pos_right (by linarith) hδ
    have heq : (L + 1) * δ = ε / 2 := by
      dsimp only [δ]; field_simp [show (L + 1 : ℝ) ≠ 0 by linarith]
    linarith
  have hK : IsCompact (closure (rectBand B b)) := (isBounded_rectBand_op B b).isCompact_closure
  obtain ⟨F, _, hFcov⟩ := hK.elim_nhds_subcover (fun c ↦ Metric.ball c δ)
    (fun c _ ↦ Metric.ball_mem_nhds c hδ)
  have hex_c : ∀ c : EuclideanSpace ℝ (Fin (D - 1)),
      ∃ M : ℝ, ∀ x₁ > M, |firstSlice V f c x₁| < ε / 2 := fun c ↦ by
    obtain ⟨hcont, hbl⟩ := isRealBandLimited_firstSlice hV hf c
    have htend : Tendsto (firstSlice V f c) atTop (nhds 0) :=
      (hbl.tendsto_cocompact_of_continuous hcont).mono_left
        (cocompact_eq_atBot_atTop (α := ℝ) ▸ le_sup_right)
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
      (htend.eventually (Metric.ball_mem_nhds 0 (half_pos hε)))
    exact ⟨M, fun x₁ hx₁ ↦ by simpa [Real.dist_eq] using hM x₁ hx₁.le⟩
  choose M hM using hex_c
  let x₁Star : ℝ := 1 + ∑ c ∈ F, max (M c) 0
  have hsum_nn : 0 ≤ ∑ c ∈ F, max (M c) 0 := Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  refine ⟨x₁Star, by linarith, fun x₁ hx₁ xbar hxbar ↦ ?_⟩
  have hmem_cov : xbar ∈ ⋃ c ∈ F, Metric.ball c δ := hFcov (subset_closure hxbar)
  simp only [Set.mem_iUnion] at hmem_cov
  obtain ⟨c, hcF, hcball⟩ := hmem_cov
  have hMc_lt : M c < x₁Star := by
    have hle : M c ≤ ∑ c' ∈ F, max (M c') 0 :=
      (le_max_left (M c) 0).trans (Finset.single_le_sum (fun c' _ ↦ le_max_right (M c') 0) hcF)
    linarith
  have hc_lt : |firstSlice V f c x₁| < ε / 2 := hM c x₁ (hMc_lt.trans hx₁)
  have hlip : |firstSlice V f xbar x₁ - firstSlice V f c x₁| < ε / 2 := by
    have h1 := abs_firstSlice_sub_le hV hΩ hf xbar c x₁ x₁
    rw [norm_joinCoords_same_head] at h1
    have hdist : ‖xbar - c‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hcball
    exact h1.trans_lt ((mul_le_mul_of_nonneg_left hdist.le hL).trans_lt hLδ)
  have htri : |firstSlice V f xbar x₁| ≤
      |firstSlice V f xbar x₁ - firstSlice V f c x₁| + |firstSlice V f c x₁| := by
    simpa [sub_add_cancel] using abs_add_le (firstSlice V f xbar x₁ - firstSlice V f c x₁)
      (firstSlice V f c x₁)
  linarith

/-- Well-definedness of the positive-axis recursion: under the small intra-band variation
condition, every band `b` has a finite terminal fold count `R`. -/
theorem exists_isTerminalFoldCount {D : ℕ} [NeZero D] {V : Matrix (Fin D) (Fin D) ℝ}
    (hV : IsUnit V.det) {Ω : Fin D → ℝ} (hΩ : ∀ d, 0 ≤ Ω d) {B lam h : ℝ} (hB : 0 < B)
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : IsLatticePaleyWiener V Ω f)
    (hvar : intraBandVar V B f < min (h / 2) (2 * lam - 3 * h)) (b : Fin (D - 1) → ℤ) :
    ∃ R : ℕ, IsTerminalFoldCount V B lam h f b R := by
  obtain ⟨hh, _, _, _⟩ := params_of_intraBandVar_lt hV hΩ hB hf hvar
  by_contra hno; push Not at hno
  have hall : ∀ r : ℕ, (foldLevelSet V B lam h f b r).Nonempty := fun r ↦ by
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      exact hno r ((isTerminalFoldCount_def ..).mpr ⟨ih, hempty⟩)
  have hLpos : 0 < Ω 0 * supNorm f :=
    (foldTimeMD_sub_ge hV hΩ hB hf hvar b (r := 0) fun k _ ↦ hall k).1
  set δ : ℝ := h / (Ω 0 * supNorm f)
  have hδ : 0 < δ := div_pos hh hLpos
  have hgrow : ∀ r : ℕ, (r : ℝ) * δ ≤ foldTimeMD V B lam h f b r := fun r ↦ by
    induction r with
    | zero => simp [foldTimeMD_zero]
    | succ r ih =>
      have hstep := (foldTimeMD_sub_ge hV hΩ hB hf hvar b (r := r) fun k _ ↦ hall k).2
      push_cast; linarith
  obtain ⟨x₁Star, _, hx₁Star⟩ := tendsto_firstSlice_rectBand_uniform hV hΩ B hf b
    (by linarith : 0 < h / 4)
  obtain ⟨rStar, hrStar⟩ := exists_nat_gt (x₁Star / δ)
  have hτ_gt : x₁Star < foldTimeMD V B lam h f b rStar :=
    ((div_lt_iff₀ hδ).mp hrStar).trans_le (hgrow rStar)
  obtain ⟨hmono, _, hstart, _, _, _, _⟩ :=
    foldStep_invariant hV hΩ hB hf hvar b rStar fun k _ ↦ hall k
  obtain ⟨x₁, hx₁_mem⟩ := hall rStar
  obtain ⟨hx₁_gt, hx₁_eq⟩ := mem_foldLevelSet_iff.mp hx₁_mem
  have hle_half : bandSupAbsDiff V B lam h f b rStar x₁ ≤ lam - h / 2 := by
    rw [bandSupAbsDiff_def]; refine csSup_le ((rectBand_nonempty hB b).image _) ?_
    rintro _ ⟨xbar, hxbar, rfl⟩; dsimp only
    have hres_eq : partialResidualMD V B lam h f b rStar x₁ =
        partialResidualMD V B lam h f b rStar (foldTimeMD V B lam h f b rStar) := by
      rw [partialResidualMD_eq_on_Ici V B lam h f b rStar hmono hx₁_gt.le,
        partialResidualMD_eq_on_Ici V B lam h f b rStar hmono le_rfl]
    have hdecomp : bandShiftedDiff V B lam h f b rStar xbar x₁ =
        bandShiftedDiff V B lam h f b rStar xbar (foldTimeMD V B lam h f b rStar) +
          (firstSlice V f xbar x₁ -
            firstSlice V f xbar (foldTimeMD V B lam h f b rStar)) := by
      simp only [bandShiftedDiff_def, hres_eq]; ring
    have h1 : |bandShiftedDiff V B lam h f b rStar xbar (foldTimeMD V B lam h f b rStar)| ≤
        lam - h :=
      (abs_bandShiftedDiff_le_bandSupAbsDiff hf hxbar rStar _).trans (hstart rStar le_rfl)
    have h2 : |firstSlice V f xbar x₁| < h / 4 := hx₁Star x₁ (hτ_gt.trans hx₁_gt) xbar hxbar
    have h3 : |firstSlice V f xbar (foldTimeMD V B lam h f b rStar)| < h / 4 :=
      hx₁Star (foldTimeMD V B lam h f b rStar) hτ_gt xbar hxbar
    have h4 : |firstSlice V f xbar x₁ -
        firstSlice V f xbar (foldTimeMD V B lam h f b rStar)| < h / 2 :=
      (abs_sub _ _).trans_lt (by linarith)
    rw [hdecomp]
    exact (abs_add_le _ _).trans (by linarith)
  linarith

/-- `maxFoldCountPos V B lam h f b` satisfies `IsTerminalFoldCount` under the small variation
condition. -/
theorem isTerminalFoldCount_maxFoldCountPos {D : ℕ} [NeZero D] {V : Matrix (Fin D) (Fin D) ℝ}
    (hV : IsUnit V.det) {Ω : Fin D → ℝ} (hΩ : ∀ d, 0 ≤ Ω d) {B lam h : ℝ} (hB : 0 < B)
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : IsLatticePaleyWiener V Ω f)
    (hvar : intraBandVar V B f < min (h / 2) (2 * lam - 3 * h)) (b : Fin (D - 1) → ℤ) :
    IsTerminalFoldCount V B lam h f b (maxFoldCountPos V B lam h f b) := by
  obtain ⟨R, hR⟩ := exists_isTerminalFoldCount hV hΩ hB hf hvar b
  rwa [hR.maxFoldCountPos_eq]

/-- Reflected positive-axis fold count satisfies `IsTerminalFoldCount` under the small variation
condition. -/
theorem isTerminalFoldCount_maxFoldCountPos_reflectFirst {D : ℕ} [NeZero D]
    {V : Matrix (Fin D) (Fin D) ℝ} (hV : IsUnit V.det) {Ω : Fin D → ℝ} (hΩ : ∀ d, 0 ≤ Ω d)
    {B lam h : ℝ} (hB : 0 < B) {f : EuclideanSpace ℝ (Fin D) → ℝ}
    (hf : IsLatticePaleyWiener V Ω f) (hvar : intraBandVar V B f < min (h / 2) (2 * lam - 3 * h))
    (b : Fin (D - 1) → ℤ) :
    IsTerminalFoldCount V B lam h (reflectFirst V f) b
      (maxFoldCountPos V B lam h (reflectFirst V f) b) :=
  isTerminalFoldCount_maxFoldCountPos hV hΩ hB (isLatticePaleyWiener_reflectFirst hV hf).1
    (by rwa [intraBandVar_reflectFirst hV]) b

/-- Beyond the terminal folding time `τ_{b,R}`, the supremum amplitude `bandSupAbsDiff ... R x₁`
stays strictly below `λ`. -/
theorem bandSupAbsDiff_lt_of_ge_terminal {D : ℕ} [NeZero D] {V : Matrix (Fin D) (Fin D) ℝ}
    (hV : IsUnit V.det) {Ω : Fin D → ℝ} (hΩ : ∀ d, 0 ≤ Ω d) {B lam h : ℝ} (hB : 0 < B)
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : IsLatticePaleyWiener V Ω f)
    (hvar : intraBandVar V B f < min (h / 2) (2 * lam - 3 * h)) (b : Fin (D - 1) → ℤ)
    {x₁ : ℝ} (hx₁ : foldTimeMD V B lam h f b (maxFoldCountPos V B lam h f b) ≤ x₁) :
    bandSupAbsDiff V B lam h f b (maxFoldCountPos V B lam h f b) x₁ < lam := by
  obtain ⟨hh, _, _, _⟩ := params_of_intraBandVar_lt hV hΩ hB hf hvar
  set R : ℕ := maxFoldCountPos V B lam h f b
  obtain ⟨hR_ne, hR_emp⟩ := (isTerminalFoldCount_def ..).mp
    (isTerminalFoldCount_maxFoldCountPos hV hΩ hB hf hvar b)
  obtain ⟨hmono, _, hstart, _, _, _, _⟩ := foldStep_invariant hV hΩ hB hf hvar b R hR_ne
  have hg_start : bandSupAbsDiff V B lam h f b R (foldTimeMD V B lam h f b R) ≤ lam - h :=
    hstart R le_rfl
  by_contra hnot; push Not at hnot
  have hg_cont : ContinuousOn (bandSupAbsDiff V B lam h f b R)
      (Set.Ici (foldTimeMD V B lam h f b R)) :=
    continuousOn_bandSupAbsDiff_Ici hV (hΩ 0) hB lam h hf b R hmono
  obtain ⟨t, ht_mem, ht_eq⟩ := intermediate_value_Icc hx₁ (hg_cont.mono fun _ hz ↦ hz.1)
    ⟨by linarith, hnot⟩
  have ht_gt : foldTimeMD V B lam h f b R < t := lt_of_le_of_ne ht_mem.1 fun h0 ↦ by
    rw [← h0] at ht_eq; linarith
  have ht_in : t ∈ foldLevelSet V B lam h f b R := mem_foldLevelSet_iff.mpr ⟨ht_gt, ht_eq⟩
  rw [hR_emp] at ht_in
  exact ht_in

end WellDefinedOperator

/-! ### 4. Dynamic Range and Residual APIs -/

section DynamicRangeAndAPIs

/-- On the positive half-axis `0 ≤ x₁` in band `b`, `moduloResidualMD` equals the terminal
partial residual `partialResidualMD`. -/
theorem moduloResidualMD_toEuclideanLin_joinCoords_of_nonneg {D : ℕ} [NeZero D]
    {V : Matrix (Fin D) (Fin D) ℝ} (hV : IsUnit V.det) {B : ℝ} (hB : 0 < B) (lam h : ℝ)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) {x₁ : ℝ} (hx₁ : 0 ≤ x₁) {b : Fin (D - 1) → ℤ}
    {xbar : EuclideanSpace ℝ (Fin (D - 1))} (hxbar : xbar ∈ rectBand B b) :
    moduloResidualMD V B lam h f (V.toEuclideanLin (joinCoords x₁ xbar)) =
      partialResidualMD V B lam h f b (maxFoldCountPos V B lam h f b) x₁ := by
  rw [moduloResidualMD_toEuclideanLin_joinCoords hV,
    ite_eq_left_iff.mpr fun hnot ↦ absurd hx₁ hnot, moduloResidualMDPos_def, headCoord_joinCoords,
    tailCoords_joinCoords, ← eq_bandOfTail_of_mem_rectBand hB hxbar]

/-- At `x₁ = 0`, `moduloResidualMD` in band `b` equals `h * bandInitConst`. -/
theorem moduloResidualMD_zero_eq {D : ℕ} [NeZero D] {V : Matrix (Fin D) (Fin D) ℝ}
    (hV : IsUnit V.det) {Ω : Fin D → ℝ} (hΩ : ∀ d, 0 ≤ Ω d) {B lam h : ℝ} (hB : 0 < B)
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : IsLatticePaleyWiener V Ω f)
    (hvar : intraBandVar V B f < min (h / 2) (2 * lam - 3 * h)) {b : Fin (D - 1) → ℤ}
    {xbar : EuclideanSpace ℝ (Fin (D - 1))} (hxbar : xbar ∈ rectBand B b) :
    moduloResidualMD V B lam h f (V.toEuclideanLin (joinCoords 0 xbar)) =
      h * (bandInitConst V B lam h f b : ℝ) := by
  rw [moduloResidualMD_toEuclideanLin_joinCoords_of_nonneg hV hB lam h f le_rfl hxbar,
    partialResidualMD_eq_sum]
  set R : ℕ := maxFoldCountPos V B lam h f b
  obtain ⟨hR_ne, _⟩ := (isTerminalFoldCount_def ..).mp
    (isTerminalFoldCount_maxFoldCountPos hV hΩ hB hf hvar b)
  obtain ⟨hmono, hstrict, _, _, _, _, _⟩ := foldStep_invariant hV hΩ hB hf hvar b R hR_ne
  have hsum0 : ∑ r ∈ Finset.Icc 1 R,
      (if foldTimeMD V B lam h f b r ≤ 0 then (foldSignMD V B lam h f b r : ℝ) else 0) = 0 := by
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    obtain ⟨hr1, hrR⟩ := Finset.mem_Icc.mp hr
    have h0lt1 : 0 < foldTimeMD V B lam h f b 1 := by
      simpa [foldTimeMD_zero] using hstrict 0 (by omega)
    have h1ler : foldTimeMD V B lam h f b 1 ≤ foldTimeMD V B lam h f b r := hmono 1 r hr1 hrR
    exact ite_eq_right_iff.mpr fun hle ↦ by linarith
  rw [hsum0, add_zero]

/-- On the nonpositive half-axis `x₁ ≤ 0` in band `b`, `moduloResidualMD` equals the reflected
terminal partial residual evaluated at `-x₁`. -/
theorem moduloResidualMD_toEuclideanLin_joinCoords_of_nonpos {D : ℕ} [NeZero D]
    {V : Matrix (Fin D) (Fin D) ℝ} (hV : IsUnit V.det) {Ω : Fin D → ℝ} (hΩ : ∀ d, 0 ≤ Ω d)
    {B lam h : ℝ} (hB : 0 < B) {f : EuclideanSpace ℝ (Fin D) → ℝ}
    (hf : IsLatticePaleyWiener V Ω f) (hvar : intraBandVar V B f < min (h / 2) (2 * lam - 3 * h))
    {x₁ : ℝ} (hx₁ : x₁ ≤ 0) {b : Fin (D - 1) → ℤ} {xbar : EuclideanSpace ℝ (Fin (D - 1))}
    (hxbar : xbar ∈ rectBand B b) :
    moduloResidualMD V B lam h f (V.toEuclideanLin (joinCoords x₁ xbar)) =
      partialResidualMD V B lam h (reflectFirst V f) b
        (maxFoldCountPos V B lam h (reflectFirst V f) b) (-x₁) := by
  rcases lt_or_eq_of_le hx₁ with hlt | rfl
  · rw [moduloResidualMD_toEuclideanLin_joinCoords hV,
      ite_eq_right_iff.mpr fun hge ↦ absurd hge (not_le.mpr hlt), moduloResidualMDPos_def,
      headCoord_joinCoords, tailCoords_joinCoords, ← eq_bandOfTail_of_mem_rectBand hB hxbar]
  · rw [neg_zero, moduloResidualMD_zero_eq hV hΩ hB hf hvar hxbar,
      ← moduloResidualMD_toEuclideanLin_joinCoords_of_nonneg hV hB lam h (reflectFirst V f) le_rfl
        hxbar,
      moduloResidualMD_zero_eq hV hΩ hB (isLatticePaleyWiener_reflectFirst hV hf).1
        (by rwa [intraBandVar_reflectFirst hV]) hxbar,
      bandInitConst_reflectFirst hV]

/-- Reflection symmetry of `moduloHysteresisMD` for all `0 ≤ x₁`. -/
theorem moduloHysteresisMD_reflectFirst_of_nonneg {D : ℕ} [NeZero D]
    {V : Matrix (Fin D) (Fin D) ℝ} (hV : IsUnit V.det) {Ω : Fin D → ℝ} (hΩ : ∀ d, 0 ≤ Ω d)
    {B lam h : ℝ} (hB : 0 < B) {f : EuclideanSpace ℝ (Fin D) → ℝ}
    (hf : IsLatticePaleyWiener V Ω f) (hvar : intraBandVar V B f < min (h / 2) (2 * lam - 3 * h))
    {x₁ : ℝ} (hx₁ : 0 ≤ x₁) (xbar : EuclideanSpace ℝ (Fin (D - 1))) :
    moduloHysteresisMD V B lam h f (V.toEuclideanLin (joinCoords (-x₁) xbar)) =
      moduloHysteresisMD V B lam h (reflectFirst V f) (V.toEuclideanLin (joinCoords x₁ xbar)) := by
  rcases lt_or_eq_of_le hx₁ with hpos | rfl
  · simpa using moduloHysteresisMD_of_neg hV B lam h f (neg_lt_zero.mpr hpos) xbar
  · rw [neg_zero]
    have hxbar : xbar ∈ rectBand B (bandOfTail B xbar) := mem_rectBand_bandOfTail hB xbar
    have hval : reflectFirst V f (V.toEuclideanLin (joinCoords 0 xbar)) =
        f (V.toEuclideanLin (joinCoords 0 xbar)) := by
      simpa [firstSlice_def, latticePullback_apply] using firstSlice_reflectFirst hV f xbar 0
    have hres₁ := moduloResidualMD_zero_eq hV hΩ hB hf hvar hxbar
    have hres₂ := moduloResidualMD_zero_eq hV hΩ hB (isLatticePaleyWiener_reflectFirst hV hf).1
      (by rwa [intraBandVar_reflectFirst hV]) hxbar
    rw [bandInitConst_reflectFirst hV] at hres₂
    rw [moduloResidualMD_def] at hres₁ hres₂
    linarith

/-- `moduloResidualMD` is constant in the tail coordinates `xbar` across each rectangular band
`rectBand B b`. -/
theorem moduloResidualMD_eq_of_mem_rectBand {D : ℕ} [NeZero D] {V : Matrix (Fin D) (Fin D) ℝ}
    (hV : IsUnit V.det) {B : ℝ} (hB : 0 < B) (lam h : ℝ) (f : EuclideanSpace ℝ (Fin D) → ℝ)
    {b : Fin (D - 1) → ℤ} {xbar₁ xbar₂ : EuclideanSpace ℝ (Fin (D - 1))}
    (hx₁ : xbar₁ ∈ rectBand B b) (hx₂ : xbar₂ ∈ rectBand B b) (x₁ : ℝ) :
    moduloResidualMD V B lam h f (V.toEuclideanLin (joinCoords x₁ xbar₁)) =
      moduloResidualMD V B lam h f (V.toEuclideanLin (joinCoords x₁ xbar₂)) := by
  have hb₁ : bandOfTail B xbar₁ = b := (eq_bandOfTail_of_mem_rectBand hB hx₁).symm
  have hb₂ : bandOfTail B xbar₂ = b := (eq_bandOfTail_of_mem_rectBand hB hx₂).symm
  rw [moduloResidualMD_toEuclideanLin_joinCoords hV, moduloResidualMD_toEuclideanLin_joinCoords hV]
  split_ifs <;>
    simp only [moduloResidualMDPos_def, headCoord_joinCoords, tailCoords_joinCoords, hb₁, hb₂]

/-- Every value of `moduloResidualMD` is an integer multiple of `h`. -/
theorem moduloResidualMD_mem_int_mul_h {D : ℕ} [NeZero D] {V : Matrix (Fin D) (Fin D) ℝ}
    (hV : IsUnit V.det) (B lam h : ℝ) (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (x₁ : ℝ) (xbar : EuclideanSpace ℝ (Fin (D - 1))) :
    ∃ K : ℤ, moduloResidualMD V B lam h f (V.toEuclideanLin (joinCoords x₁ xbar)) =
      h * (K : ℝ) := by
  have hpart : ∀ (g : EuclideanSpace ℝ (Fin D) → ℝ) (b : Fin (D - 1) → ℤ) (R : ℕ) (t : ℝ),
      ∃ K : ℤ, partialResidualMD V B lam h g b R t = h * (K : ℝ) := fun g b R t ↦ by
    refine ⟨bandInitConst V B lam h g b +
      ∑ r ∈ Finset.Icc 1 R, if foldTimeMD V B lam h g b r ≤ t then foldSignMD V B lam h g b r
        else 0, ?_⟩
    rw [partialResidualMD_eq_sum]; push_cast; congr 2
  rw [moduloResidualMD_toEuclideanLin_joinCoords hV]
  split_ifs <;> rw [moduloResidualMDPos_def, headCoord_joinCoords, tailCoords_joinCoords]
  · exact hpart f (bandOfTail B xbar) _ x₁
  · exact hpart (reflectFirst V f) (bandOfTail B xbar) _ (-x₁)

private theorem abs_moduloHysteresisMD_joinCoords_lt_of_nonneg {D : ℕ} [NeZero D]
    {V : Matrix (Fin D) (Fin D) ℝ} (hV : IsUnit V.det) {Ω : Fin D → ℝ} (hΩ : ∀ d, 0 ≤ Ω d)
    {B lam h : ℝ} (hB : 0 < B) {f : EuclideanSpace ℝ (Fin D) → ℝ}
    (hf : IsLatticePaleyWiener V Ω f) (hvar : intraBandVar V B f < min (h / 2) (2 * lam - 3 * h))
    {x₁ : ℝ} (hx₁ : 0 ≤ x₁) (xbar : EuclideanSpace ℝ (Fin (D - 1))) :
    |moduloHysteresisMD V B lam h f (V.toEuclideanLin (joinCoords x₁ xbar))| < lam := by
  set b : Fin (D - 1) → ℤ := bandOfTail B xbar
  have hxbar : xbar ∈ rectBand B b := mem_rectBand_bandOfTail hB xbar
  set R : ℕ := maxFoldCountPos V B lam h f b
  obtain ⟨hR_ne, _⟩ := (isTerminalFoldCount_def ..).mp
    (isTerminalFoldCount_maxFoldCountPos hV hΩ hB hf hvar b)
  obtain ⟨hmono, _, _, _, hbelow, _, _⟩ := foldStep_invariant hV hΩ hB hf hvar b R hR_ne
  have hmh_eq : moduloHysteresisMD V B lam h f (V.toEuclideanLin (joinCoords x₁ xbar)) =
      bandShiftedDiff V B lam h f b R xbar x₁ := by
    have hres := moduloResidualMD_toEuclideanLin_joinCoords_of_nonneg hV hB lam h f hx₁ hxbar
    rw [moduloResidualMD_def] at hres
    rw [bandShiftedDiff_def, firstSlice_def, latticePullback_apply]; linarith
  rw [hmh_eq]
  by_cases hge : foldTimeMD V B lam h f b R ≤ x₁
  · exact (abs_bandShiftedDiff_le_bandSupAbsDiff hf hxbar R x₁).trans_lt
      (bandSupAbsDiff_lt_of_ge_terminal hV hΩ hB hf hvar b hge)
  · push Not at hge
    have hRpos : 0 < R := by
      by_contra h0; have hR0 : R = 0 := by omega
      rw [hR0, foldTimeMD_zero] at hge; linarith
    let S : Finset ℕ := (Finset.range R).filter fun k ↦ foldTimeMD V B lam h f b k ≤ x₁
    have h0S : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hRpos, by
      simpa [foldTimeMD_zero] using hx₁⟩
    set k : ℕ := S.max' ⟨0, h0S⟩
    have hk_mem : k ∈ S := Finset.max'_mem S ⟨0, h0S⟩
    have hk_lt : k < R := Finset.mem_range.mp (Finset.mem_filter.mp hk_mem).1
    have hτk_le : foldTimeMD V B lam h f b k ≤ x₁ := (Finset.mem_filter.mp hk_mem).2
    have hx₁_lt : x₁ < foldTimeMD V B lam h f b (k + 1) := by
      by_cases hkr : k + 1 = R
      · rwa [hkr]
      · have hk1_lt : k + 1 < R := by omega
        by_contra hle; push Not at hle
        have hle_max : k + 1 ≤ k := Finset.le_max' S (k + 1)
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk1_lt, hle⟩)
        omega
    have hres_eq : partialResidualMD V B lam h f b R x₁ = partialResidualMD V B lam h f b k x₁ := by
      rw [partialResidualMD_eq_sum, partialResidualMD_eq_sum]; congr 2; symm
      refine Finset.sum_subset (Finset.Icc_subset_Icc_right hk_lt.le) fun j hj hjnot ↦ ?_
      obtain ⟨hj1, hjR⟩ := Finset.mem_Icc.mp hj
      have hk1_le : k + 1 ≤ j := by
        by_contra hlt; exact hjnot (Finset.mem_Icc.mpr ⟨hj1, by omega⟩)
      have hτj_gt : x₁ < foldTimeMD V B lam h f b j :=
        hx₁_lt.trans_le (hmono (k + 1) j hk1_le hjR)
      exact ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr hτj_gt)
    have hdiff_eq : bandShiftedDiff V B lam h f b R xbar x₁ =
        bandShiftedDiff V B lam h f b k xbar x₁ := by
      simp only [bandShiftedDiff_def, hres_eq]
    rw [hdiff_eq]
    exact (abs_bandShiftedDiff_le_bandSupAbsDiff hf hxbar k x₁).trans_lt
      (hbelow k hk_lt x₁ ⟨hτk_le, hx₁_lt⟩)

/-- Strict dynamic-range bound `|M_H^D f(y)| < λ` everywhere on `ℝ^D` under the small intra-band
variation condition. -/
theorem abs_moduloHysteresisMD_lt {D : ℕ} [NeZero D] {V : Matrix (Fin D) (Fin D) ℝ}
    (hV : IsUnit V.det) {Ω : Fin D → ℝ} (hΩ : ∀ d, 0 ≤ Ω d) {B lam h : ℝ} (hB : 0 < B)
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : IsLatticePaleyWiener V Ω f)
    (hvar : intraBandVar V B f < min (h / 2) (2 * lam - 3 * h))
    (y : EuclideanSpace ℝ (Fin D)) :
    |moduloHysteresisMD V B lam h f y| < lam := by
  let x := V⁻¹.toEuclideanLin y
  have hy : y = V.toEuclideanLin (joinCoords (headCoord x) (tailCoords x)) := by
    rw [joinCoords_headCoord_tailCoords, toEuclideanLin_inv_apply hV]
  rw [hy]
  rcases le_or_gt 0 (headCoord x) with hnn | hneg
  · exact abs_moduloHysteresisMD_joinCoords_lt_of_nonneg hV hΩ hB hf hvar hnn (tailCoords x)
  · rw [moduloHysteresisMD_of_neg hV B lam h f hneg (tailCoords x)]
    exact abs_moduloHysteresisMD_joinCoords_lt_of_nonneg hV hΩ hB
      (isLatticePaleyWiener_reflectFirst hV hf).1 (by rwa [intraBandVar_reflectFirst hV])
      (by linarith) (tailCoords x)

/-- Closed dynamic-range inclusion `M_H^D f(y) ∈ [-λ, λ]` everywhere on `ℝ^D`. -/
theorem moduloHysteresisMD_mem_Icc {D : ℕ} [NeZero D] {V : Matrix (Fin D) (Fin D) ℝ}
    (hV : IsUnit V.det) {Ω : Fin D → ℝ} (hΩ : ∀ d, 0 ≤ Ω d) {B lam h : ℝ} (hB : 0 < B)
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : IsLatticePaleyWiener V Ω f)
    (hvar : intraBandVar V B f < min (h / 2) (2 * lam - 3 * h))
    (y : EuclideanSpace ℝ (Fin D)) :
    moduloHysteresisMD V B lam h f y ∈ Set.Icc (-lam) lam :=
  Set.mem_Icc.mpr (abs_le.mp (abs_moduloHysteresisMD_lt hV hΩ hB hf hvar y).le)

/-- Strict monotonicity of positive-axis folding times up to `maxFoldCountPos`. -/
theorem foldTimeMD_strictMono_le_maxFoldCountPos {D : ℕ} [NeZero D]
    {V : Matrix (Fin D) (Fin D) ℝ} (hV : IsUnit V.det) {Ω : Fin D → ℝ} (hΩ : ∀ d, 0 ≤ Ω d)
    {B lam h : ℝ} (hB : 0 < B) {f : EuclideanSpace ℝ (Fin D) → ℝ}
    (hf : IsLatticePaleyWiener V Ω f) (hvar : intraBandVar V B f < min (h / 2) (2 * lam - 3 * h))
    (b : Fin (D - 1) → ℤ) {i j : ℕ} (hij : i < j) (hj : j ≤ maxFoldCountPos V B lam h f b) :
    foldTimeMD V B lam h f b i < foldTimeMD V B lam h f b j := by
  obtain ⟨hR_ne, _⟩ := (isTerminalFoldCount_def ..).mp
    (isTerminalFoldCount_maxFoldCountPos hV hΩ hB hf hvar b)
  obtain ⟨hmono, hstrict, _, _, _, _, _⟩ := foldStep_invariant hV hΩ hB hf hvar b _ hR_ne
  exact (hstrict i (lt_of_lt_of_le hij hj)).trans_le (hmono (i + 1) j hij hj)

/-- Multiplicative and divisive folding-time separation for all `k < maxFoldCountPos`. -/
theorem foldTimeMD_sub_ge_of_lt_maxFoldCountPos {D : ℕ} [NeZero D]
    {V : Matrix (Fin D) (Fin D) ℝ} (hV : IsUnit V.det) {Ω : Fin D → ℝ} (hΩ : ∀ d, 0 ≤ Ω d)
    {B lam h : ℝ} (hB : 0 < B) {f : EuclideanSpace ℝ (Fin D) → ℝ}
    (hf : IsLatticePaleyWiener V Ω f) (hvar : intraBandVar V B f < min (h / 2) (2 * lam - 3 * h))
    (b : Fin (D - 1) → ℤ) {k : ℕ} (hk : k < maxFoldCountPos V B lam h f b) :
    h ≤ Ω 0 * supNorm f *
        (foldTimeMD V B lam h f b (k + 1) - foldTimeMD V B lam h f b k) ∧
      h / (Ω 0 * supNorm f) ≤
        foldTimeMD V B lam h f b (k + 1) - foldTimeMD V B lam h f b k := by
  obtain ⟨hR_ne, _⟩ := (isTerminalFoldCount_def ..).mp
    (isTerminalFoldCount_maxFoldCountPos hV hΩ hB hf hvar b)
  obtain ⟨_, _, _, _, _, _, hsep⟩ := foldStep_invariant hV hΩ hB hf hvar b _ hR_ne
  exact ⟨hsep k hk, (foldTimeMD_sub_ge hV hΩ hB hf hvar b (r := k) fun j hj ↦
    hR_ne j (lt_of_le_of_lt hj hk)).2⟩

/-- Every positive-axis folding sign `foldSignMD ... k` with `1 ≤ k ≤ maxFoldCountPos` lies in
`{1, -1}`. -/
theorem foldSignMD_eq_one_or_neg_one_of_le_maxFoldCountPos {D : ℕ} [NeZero D]
    {V : Matrix (Fin D) (Fin D) ℝ} (hV : IsUnit V.det) {Ω : Fin D → ℝ} (hΩ : ∀ d, 0 ≤ Ω d)
    {B lam h : ℝ} (hB : 0 < B) {f : EuclideanSpace ℝ (Fin D) → ℝ}
    (hf : IsLatticePaleyWiener V Ω f) (hvar : intraBandVar V B f < min (h / 2) (2 * lam - 3 * h))
    (b : Fin (D - 1) → ℤ) {k : ℕ} (hk1 : 1 ≤ k) (hkR : k ≤ maxFoldCountPos V B lam h f b) :
    foldSignMD V B lam h f b k = 1 ∨ foldSignMD V B lam h f b k = -1 := by
  obtain ⟨hR_ne, _⟩ := (isTerminalFoldCount_def ..).mp
    (isTerminalFoldCount_maxFoldCountPos hV hΩ hB hf hvar b)
  obtain ⟨_, _, _, _, _, hsign, _⟩ := foldStep_invariant hV hΩ hB hf hvar b _ hR_ne
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  exact hsign m (Nat.lt_of_succ_le hkR)

/-- Two-sided folding-time separation for all consecutive integer-indexed folds in band `b`. -/
theorem foldTimeMDInt_sub_ge {D : ℕ} [NeZero D] {V : Matrix (Fin D) (Fin D) ℝ}
    (hV : IsUnit V.det) {Ω : Fin D → ℝ} (hΩ : ∀ d, 0 ≤ Ω d) {B lam h : ℝ} (hB : 0 < B)
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : IsLatticePaleyWiener V Ω f)
    (hvar : intraBandVar V B f < min (h / 2) (2 * lam - 3 * h)) (b : Fin (D - 1) → ℤ)
    {r : ℤ} (hlo : -(maxFoldCountPos V B lam h (reflectFirst V f) b : ℤ) ≤ r)
    (hhi : r < (maxFoldCountPos V B lam h f b : ℤ)) :
    h / (Ω 0 * supNorm f) ≤
      foldTimeMDInt V B lam h f b (r + 1) - foldTimeMDInt V B lam h f b r := by
  have hrefl_pw := isLatticePaleyWiener_reflectFirst hV hf
  have hrefl_var : intraBandVar V B (reflectFirst V f) < min (h / 2) (2 * lam - 3 * h) := by
    rwa [intraBandVar_reflectFirst hV]
  rcases lt_trichotomy r 0 with hr_neg | rfl | hr_pos
  · by_cases hr1 : r = -1
    · subst hr1
      have h0lt : 0 < maxFoldCountPos V B lam h (reflectFirst V f) b := by omega
      have hsep := (foldTimeMD_sub_ge_of_lt_maxFoldCountPos hV hΩ hB hrefl_pw.1 hrefl_var b h0lt).2
      rw [hrefl_pw.2, foldTimeMD_zero, sub_zero] at hsep
      simpa [foldTimeMDInt_def] using hsep
    · have hr1_neg : r + 1 < 0 := by omega
      set k : ℕ := (-(r + 1)).toNat
      have hk_eq : (-r).toNat = k + 1 := by omega
      have hk_lt : k < maxFoldCountPos V B lam h (reflectFirst V f) b := by omega
      have hsep := (foldTimeMD_sub_ge_of_lt_maxFoldCountPos hV hΩ hB hrefl_pw.1 hrefl_var b hk_lt).2
      rw [hrefl_pw.2] at hsep
      rw [foldTimeMDInt_def, foldTimeMDInt_def,
        ite_eq_right_iff.mpr fun hpos ↦ by omega,
        ite_eq_left_iff.mpr fun hnot ↦ absurd hr1_neg hnot,
        ite_eq_right_iff.mpr fun hpos ↦ by omega,
        ite_eq_left_iff.mpr fun hnot ↦ absurd hr_neg hnot, hk_eq]
      linarith
  · have h0lt : 0 < maxFoldCountPos V B lam h f b := by omega
    have hsep := (foldTimeMD_sub_ge_of_lt_maxFoldCountPos hV hΩ hB hf hvar b h0lt).2
    rw [foldTimeMD_zero, sub_zero] at hsep
    simpa [foldTimeMDInt_def] using hsep
  · have hr1_pos : 0 < r + 1 := by omega
    set k : ℕ := r.toNat
    have hk_eq : (r + 1).toNat = k + 1 := by omega
    have hk_lt : k < maxFoldCountPos V B lam h f b := by omega
    have hsep := (foldTimeMD_sub_ge_of_lt_maxFoldCountPos hV hΩ hB hf hvar b hk_lt).2
    rw [foldTimeMDInt_def, foldTimeMDInt_def,
      ite_eq_left_iff.mpr fun hnot ↦ absurd hr1_pos hnot,
      ite_eq_left_iff.mpr fun hnot ↦ absurd hr_pos hnot, hk_eq]
    exact hsep

/-- One-dimensional folding-time separation specialization (`D = 1`), where `intraBandVar = 0` so
`0 < h` and `3 * h < 2 * λ` suffice unconditionally. -/
theorem moduloHysteresisMD_foldTime_separation_dim_one {V : Matrix (Fin 1) (Fin 1) ℝ}
    (hV : IsUnit V.det) {Ω : Fin 1 → ℝ} (hΩ : ∀ d, 0 ≤ Ω d) {B lam h : ℝ} (hB : 0 < B)
    (hh : 0 < h) (hlam : 3 * h < 2 * lam) {f : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hf : IsLatticePaleyWiener V Ω f) (b : Fin (1 - 1) → ℤ) {r : ℤ}
    (hlo : -(maxFoldCountPos V B lam h (reflectFirst V f) b : ℤ) ≤ r)
    (hhi : r < (maxFoldCountPos V B lam h f b : ℤ)) :
    h / (Ω 0 * supNorm f) ≤
      foldTimeMDInt V B lam h f b (r + 1) - foldTimeMDInt V B lam h f b r := by
  have hvar0 : intraBandVar V B f = 0 := by
    have hosc0 : ∀ (b' : Fin (1 - 1) → ℤ) (x₁ : ℝ), bandOscillation V B f b' x₁ = 0 :=
      fun b' x₁ ↦ by
        rw [bandOscillation_def]
        have himg : (fun xbar ↦ firstSlice V f xbar x₁) '' rectBand B b' =
            {firstSlice V f 0 x₁} := by
          ext y; simp only [Set.mem_image, Set.mem_singleton_iff]
          refine ⟨?_, fun hy ↦ ⟨0, mem_rectBand_iff.mpr fun j ↦ Fin.elim0 j, hy.symm⟩⟩
          rintro ⟨xbar, _, rfl⟩
          have hx0 : xbar = 0 := by ext j; exact Fin.elim0 j
          rw [hx0]
        rw [himg, csSup_singleton, csInf_singleton, sub_self]
    have hrange : (Set.range fun p : (Fin (1 - 1) → ℤ) × ℝ ↦ bandOscillation V B f p.1 p.2) =
        {0} := by
      ext y; simp only [Set.mem_range, Set.mem_singleton_iff]
      exact ⟨fun ⟨p, hp⟩ ↦ hp.symm.trans (hosc0 p.1 p.2),
        fun hy ↦ ⟨(0, 0), (hosc0 0 0).trans hy.symm⟩⟩
    rw [intraBandVar_def, hrange, csSup_singleton]
  have hvar : intraBandVar V B f < min (h / 2) (2 * lam - 3 * h) := by
    rw [hvar0]; exact lt_min (by linarith) (by linarith)
  exact foldTimeMDInt_sub_ge hV hΩ hB hf hvar b hlo hhi

end DynamicRangeAndAPIs

end Papers.arxiv_2209_06426
