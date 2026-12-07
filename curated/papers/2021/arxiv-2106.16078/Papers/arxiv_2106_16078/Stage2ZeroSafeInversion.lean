module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Xing, Benjamin Gravell, Xingkang He,
   Karl Henrik Johansson, Tyler Summers, "Identification of Linear Systems with Multiplicative
   Noise from Multiple Trajectory Data", arXiv:2106.16078 (v1),
   https://arxiv.org/abs/2106.16078. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_16078.Stage2RateInversion

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Zero-Safe Stage-2 Tail Antitonicity and Inversions

This module proves the zero-safe antitonicity and tail-inversion inequalities
(`antitoneOn_etaCZero`, `antitoneOn_etaCDZero`, `etaDZero_epsD_le`, `etaLZero_epsL_le`,
`deltaABZero_epsAB_le`, `etaDDZero_epsDD_le`, `etaCZero_epsC_le`, `etaCDZero_epsCD_le`, and
`etaSigmaZero_epsSigma_le`) from Appendix G of Yu Xing, Benjamin Gravell, Xingkang He, Karl Henrik
Johansson, and Tyler Summers, *Identification of Linear Systems with Multiplicative Noise from
Multiple Trajectory Data* (`arXiv:2106.16078v1`, lines 3538–3675), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

* Appendix G (`arxiv.tex`, lines 3538–3675): inversion of Stage-2
  tail probabilities for `ε_D`, `ε_L`, `ε_{AB}`, `ε_{DD}`, `ε_C`, `ε_{CD}`, and `ε_Σ`.
-/

public section

noncomputable section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set WithLp
open scoped ENNReal InnerProductSpace Kronecker Matrix MatrixOrder Matrix.Norms.L2Operator NNReal

namespace Papers.arxiv_2106_16078

/-! ### 1. Zero-Safe Stage-2 Tail Antitonicity and Inversions -/

theorem antitoneOn_etaCZero {n m ℓ : ℕ} (nr : ℕ) (cN cF cW : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (M1 : Matrix (LowerTriIdx n) (Fin ℓ) ℝ) (L1 : Matrix (Fin m × Fin n) (Fin ℓ) ℝ)
    (U : Matrix (LowerTriIdx m) (Fin ℓ) ℝ)
    {Y : Matrix (Fin n) (Fin ℓ) ℝ} {Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ}
    (hUnit : IsUnit (Z * Zᵀ)) {εmax : ℝ} (hεmax : 0 < εmax) :
    AntitoneOn (fun ε ↦ etaCZero nr cN cF cW A B M1 L1 U Y Z ε εmax)
      (Set.Icc 0 (etaCMax A B M1 L1 U Y Z (εmax / 2))) := by
  intro u ⟨hu0, _⟩ v ⟨hv0, hv_le⟩ huv
  dsimp only
  rw [etaCMax_def] at hv_le; dsimp only at hv_le
  set R := deltaABMax Y Z (εmax / 2)
  set RA := etaQuadMax A R
  set RB := etaQuadMax B R
  set RAB := etaABMax A B R
  set RAM := min (3 * RA ^ 2) (if M1 = 0 then 3 * RA ^ 2 else 3 * ‖M1‖ * RA)
  set RKL := min (3 * RAB ^ 2) (if L1 = 0 then 3 * RAB ^ 2 else 3 * ‖L1‖ * RAB)
  have hR_pos : 0 < R := deltaABMax_pos hUnit (half_pos hεmax)
  have hR : 0 ≤ R := hR_pos.le
  have hR_sq : R ≤ (3 / 4 : ℝ) * εmax ^ 2 := by
    dsimp only [R]; rw [deltaABMax_def]; split_ifs
    · nlinarith
    · have hmin := min_le_right (Real.sqrt ((Y * Yᵀ).lambdaMax * (Z * Zᵀ).lambdaMax)) (εmax / 2)
      nlinarith
  have hR_lin : Y ≠ 0 →
      R ≤ (3 / 2 : ℝ) * εmax * Real.sqrt ((Y * Yᵀ).lambdaMax * (Z * Zᵀ).lambdaMax) := by
    intro hY0
    dsimp only [R]; rw [deltaABMax_def, ite_eq_right (fun h0 ↦ absurd h0 hY0)]
    have hmin := min_le_left (Real.sqrt ((Y * Yᵀ).lambdaMax * (Z * Zᵀ).lambdaMax)) (εmax / 2)
    nlinarith
  have hanti : AntitoneOn (fun w ↦ deltaABZero nr cN Y Z w εmax) (Set.Icc 0 R) := by
    intro x ⟨hx0, hx_le⟩ y ⟨hy0, hy_le⟩ hxy
    refine antitoneOn_deltaABZero nr cN Y Z hεmax ⟨hx0, ?_, ?_⟩ ⟨hy0, ?_, ?_⟩ hxy
    · linarith
    · intro hY0; exact hx_le.trans (hR_lin hY0)
    · linarith
    · intro hY0; exact hy_le.trans (hR_lin hY0)
  let δ := fun w ↦ deltaABZero nr cN Y Z w εmax
  have hA_anti : AntitoneOn (etaA_of δ A) (Set.Icc 0 RA) := by
    rintro x ⟨hx0, _⟩ y ⟨hy0, hy_le⟩ hxy
    dsimp only [RA] at hy_le; rw [etaA_of_def, etaA_of_def]
    have hx_rt : Real.sqrt x / 2 ≤ Real.sqrt y / 2 := by gcongr
    have hy_rt : Real.sqrt y / 2 ≤ R := by
      have hsq : y ≤ 4 * R ^ 2 := by
        rw [etaQuadMax_def] at hy_le; split_ifs at hy_le
        · exact hy_le
        · exact hy_le.trans (min_le_left _ _)
      have hsr := Real.sqrt_le_sqrt hsq
      rw [show 4 * R ^ 2 = (2 * R) ^ 2 by ring, Real.sqrt_sq (by positivity)] at hsr; linarith
    have ht1 : δ (Real.sqrt y / 2) ≤ δ (Real.sqrt x / 2) :=
      hanti ⟨by positivity, hx_rt.trans hy_rt⟩ ⟨by positivity, hy_rt⟩ hx_rt
    have ht2 : (if A = 0 then 0 else δ (y / (8 * ‖A‖))) ≤
        if A = 0 then 0 else δ (x / (8 * ‖A‖)) := by
      split_ifs with hA0
      · exact le_rfl
      · have hA_pos : 0 < ‖A‖ := norm_pos_iff.mpr hA0
        have hy_d : y / (8 * ‖A‖) ≤ R := by
          rw [etaQuadMax_def, ite_eq_right (fun h0 ↦ absurd h0 hA0)] at hy_le
          rw [div_le_iff₀ (by positivity)]; linarith [hy_le.trans (min_le_right _ _)]
        have hxy_d : x / (8 * ‖A‖) ≤ y / (8 * ‖A‖) :=
          div_le_div_of_nonneg_right hxy (by positivity)
        exact hanti ⟨by positivity, hxy_d.trans hy_d⟩ ⟨by positivity, hy_d⟩ hxy_d
    linarith
  have hB_anti : AntitoneOn (etaB_of δ B) (Set.Icc 0 RB) := by
    rintro x ⟨hx0, _⟩ y ⟨hy0, hy_le⟩ hxy
    dsimp only [RB] at hy_le; rw [etaB_of_def, etaB_of_def]
    have hx_rt : Real.sqrt x / 2 ≤ Real.sqrt y / 2 := by gcongr
    have hy_rt : Real.sqrt y / 2 ≤ R := by
      have hsq : y ≤ 4 * R ^ 2 := by
        rw [etaQuadMax_def] at hy_le; split_ifs at hy_le
        · exact hy_le
        · exact hy_le.trans (min_le_left _ _)
      have hsr := Real.sqrt_le_sqrt hsq
      rw [show 4 * R ^ 2 = (2 * R) ^ 2 by ring, Real.sqrt_sq (by positivity)] at hsr; linarith
    have ht1 : δ (Real.sqrt y / 2) ≤ δ (Real.sqrt x / 2) :=
      hanti ⟨by positivity, hx_rt.trans hy_rt⟩ ⟨by positivity, hy_rt⟩ hx_rt
    have ht2 : (if B = 0 then 0 else δ (y / (8 * ‖B‖))) ≤
        if B = 0 then 0 else δ (x / (8 * ‖B‖)) := by
      split_ifs with hB0
      · exact le_rfl
      · have hB_pos : 0 < ‖B‖ := norm_pos_iff.mpr hB0
        have hy_d : y / (8 * ‖B‖) ≤ R := by
          rw [etaQuadMax_def, ite_eq_right (fun h0 ↦ absurd h0 hB0)] at hy_le
          rw [div_le_iff₀ (by positivity)]; linarith [hy_le.trans (min_le_right _ _)]
        have hxy_d : x / (8 * ‖B‖) ≤ y / (8 * ‖B‖) :=
          div_le_div_of_nonneg_right hxy (by positivity)
        exact hanti ⟨by positivity, hxy_d.trans hy_d⟩ ⟨by positivity, hy_d⟩ hxy_d
    linarith
  have hAB_anti : AntitoneOn (etaAB_of δ A B) (Set.Icc 0 RAB) := by
    rintro x ⟨hx0, _⟩ y ⟨hy0, hy_le⟩ hxy
    dsimp only [RAB] at hy_le; rw [etaAB_of_def, etaAB_of_def]; rw [etaABMax_def] at hy_le
    have hx_rt : Real.sqrt (x / 3) ≤ Real.sqrt (y / 3) := Real.sqrt_le_sqrt (by linarith)
    have hy_rt : Real.sqrt (y / 3) ≤ R := by
      have hsq : y ≤ 3 * R ^ 2 := hy_le.trans (min_le_left _ _)
      have hsr := Real.sqrt_le_sqrt (by linarith : y / 3 ≤ R ^ 2)
      rwa [Real.sqrt_sq hR] at hsr
    have ht1 : δ (Real.sqrt (y / 3)) ≤ δ (Real.sqrt (x / 3)) :=
      hanti ⟨Real.sqrt_nonneg _, hx_rt.trans hy_rt⟩ ⟨Real.sqrt_nonneg _, hy_rt⟩ hx_rt
    have ht2 : (if B = 0 then 0 else δ (y / (3 * ‖B‖))) ≤
        if B = 0 then 0 else δ (x / (3 * ‖B‖)) := by
      split_ifs with hB0
      · exact le_rfl
      · have hB_pos : 0 < ‖B‖ := norm_pos_iff.mpr hB0
        have hy_d : y / (3 * ‖B‖) ≤ R := by
          have h := hy_le.trans ((min_le_right _ _).trans (min_le_left _ _))
          rw [ite_eq_right (fun h0 ↦ absurd h0 hB0)] at h
          rw [div_le_iff₀ (by positivity)]; linarith
        have hxy_d : x / (3 * ‖B‖) ≤ y / (3 * ‖B‖) :=
          div_le_div_of_nonneg_right hxy (by positivity)
        exact hanti ⟨by positivity, hxy_d.trans hy_d⟩ ⟨by positivity, hy_d⟩ hxy_d
    have ht3 : (if A = 0 then 0 else δ (y / (3 * ‖A‖))) ≤
        if A = 0 then 0 else δ (x / (3 * ‖A‖)) := by
      split_ifs with hA0
      · exact le_rfl
      · have hA_pos : 0 < ‖A‖ := norm_pos_iff.mpr hA0
        have hy_d : y / (3 * ‖A‖) ≤ R := by
          have h := hy_le.trans ((min_le_right _ _).trans (min_le_right _ _))
          rw [ite_eq_right (fun h0 ↦ absurd h0 hA0)] at h
          rw [div_le_iff₀ (by positivity)]; linarith
        have hxy_d : x / (3 * ‖A‖) ≤ y / (3 * ‖A‖) :=
          div_le_div_of_nonneg_right hxy (by positivity)
        exact hanti ⟨by positivity, hxy_d.trans hy_d⟩ ⟨by positivity, hy_d⟩ hxy_d
    linarith
  have hRA_nn : 0 ≤ RA := by dsimp only [RA]; rw [etaQuadMax_def]; split_ifs <;> positivity
  have hRAB_nn : 0 ≤ RAB := by dsimp only [RAB]; rw [etaABMax_def]; positivity
  have hAM_anti : AntitoneOn (etaAMZero nr cN cF A M1 Y Z · εmax) (Set.Icc 0 RAM) := by
    rintro x ⟨hx0, _⟩ y ⟨hy0, hy_le⟩ hxy
    dsimp only [RAM] at hy_le ⊢; rw [etaAMZero_def, etaAMZero_def]; dsimp only
    have hx_rt : Real.sqrt (x / 3) ≤ Real.sqrt (y / 3) := Real.sqrt_le_sqrt (by linarith)
    have hy_rt : Real.sqrt (y / 3) ≤ RA := by
      have hsq : y / 3 ≤ RA ^ 2 := by
        have := hy_le.trans (min_le_left _ _); linarith
      simpa only [Real.sqrt_sq hRA_nn] using Real.sqrt_le_sqrt hsq
    have ht2 : etaA_of δ A (Real.sqrt (y / 3)) ≤ etaA_of δ A (Real.sqrt (x / 3)) :=
      hA_anti ⟨Real.sqrt_nonneg _, hx_rt.trans hy_rt⟩ ⟨Real.sqrt_nonneg _, hy_rt⟩ hx_rt
    have ht3 : (if M1 = 0 then 0 else etaA_of δ A (y / (3 * ‖M1‖))) ≤
        if M1 = 0 then 0 else etaA_of δ A (x / (3 * ‖M1‖)) := by
      split_ifs with hM10
      · exact le_rfl
      · have hM1_pos : 0 < ‖M1‖ := norm_pos_iff.mpr hM10
        have hy_d : y / (3 * ‖M1‖) ≤ RA := by
          have h := hy_le.trans (min_le_right _ _)
          rw [ite_eq_right (fun h0 ↦ absurd h0 hM10)] at h
          rw [div_le_iff₀ (by positivity)]; linarith
        have hxy_d : x / (3 * ‖M1‖) ≤ y / (3 * ‖M1‖) :=
          div_le_div_of_nonneg_right hxy (by positivity)
        exact hA_anti ⟨by positivity, hxy_d.trans hy_d⟩ ⟨by positivity, hy_d⟩ hxy_d
    have ht4 : etaDZero n ℓ nr cF (Real.sqrt (y / 3)) ≤ etaDZero n ℓ nr cF (Real.sqrt (x / 3)) :=
      antitoneOn_etaDZero n ℓ nr cF (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hx_rt
    have ht5 : (if A = 0 then 0 else etaDZero n ℓ nr cF (y / (6 * ‖A‖ ^ 2))) ≤
        if A = 0 then 0 else etaDZero n ℓ nr cF (x / (6 * ‖A‖ ^ 2)) := by
      split_ifs with hA0
      · exact le_rfl
      · have hA_pos : 0 < ‖A‖ := norm_pos_iff.mpr hA0
        exact antitoneOn_etaDZero n ℓ nr cF (Set.mem_Ici.mpr (by positivity))
          (Set.mem_Ici.mpr (by positivity)) (div_le_div_of_nonneg_right hxy (by positivity))
    linarith
  have hKL_anti : AntitoneOn (etaKLZero nr cN cW A B L1 Y Z · εmax) (Set.Icc 0 RKL) := by
    rintro x ⟨hx0, _⟩ y ⟨hy0, hy_le⟩ hxy
    dsimp only [RKL] at hy_le ⊢; rw [etaKLZero_def, etaKLZero_def]; dsimp only
    have hx_rt : Real.sqrt (x / 3) ≤ Real.sqrt (y / 3) := Real.sqrt_le_sqrt (by linarith)
    have hy_rt : Real.sqrt (y / 3) ≤ RAB := by
      have hsq : y / 3 ≤ RAB ^ 2 := by
        have := hy_le.trans (min_le_left _ _); linarith
      simpa only [Real.sqrt_sq hRAB_nn] using Real.sqrt_le_sqrt hsq
    have ht1 : etaAB_of δ A B (Real.sqrt (y / 3)) ≤ etaAB_of δ A B (Real.sqrt (x / 3)) :=
      hAB_anti ⟨Real.sqrt_nonneg _, hx_rt.trans hy_rt⟩ ⟨Real.sqrt_nonneg _, hy_rt⟩ hx_rt
    have ht2 : (if L1 = 0 then 0 else etaAB_of δ A B (y / (3 * ‖L1‖))) ≤
        if L1 = 0 then 0 else etaAB_of δ A B (x / (3 * ‖L1‖)) := by
      split_ifs with hL10
      · exact le_rfl
      · have hL1_pos : 0 < ‖L1‖ := norm_pos_iff.mpr hL10
        have hy_d : y / (3 * ‖L1‖) ≤ RAB := by
          have h := hy_le.trans (min_le_right _ _)
          rw [ite_eq_right (fun h0 ↦ absurd h0 hL10)] at h
          rw [div_le_iff₀ (by positivity)]; linarith
        have hxy_d : x / (3 * ‖L1‖) ≤ y / (3 * ‖L1‖) :=
          div_le_div_of_nonneg_right hxy (by positivity)
        exact hAB_anti ⟨by positivity, hxy_d.trans hy_d⟩ ⟨by positivity, hy_d⟩ hxy_d
    have ht3 :
        etaLZero n m ℓ nr cW (Real.sqrt (y / 3)) ≤ etaLZero n m ℓ nr cW (Real.sqrt (x / 3)) :=
      antitoneOn_etaLZero n m ℓ nr cW (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hx_rt
    have ht4 : (if A = 0 ∨ B = 0 then 0 else etaLZero n m ℓ nr cW (y / (3 * ‖A‖ * ‖B‖))) ≤
        if A = 0 ∨ B = 0 then 0 else etaLZero n m ℓ nr cW (x / (3 * ‖A‖ * ‖B‖)) := by
      split_ifs with hAB0
      · exact le_rfl
      · push Not at hAB0
        have hA_pos : 0 < ‖A‖ := norm_pos_iff.mpr hAB0.1
        have hB_pos : 0 < ‖B‖ := norm_pos_iff.mpr hAB0.2
        exact antitoneOn_etaLZero n m ℓ nr cW (Set.mem_Ici.mpr (by positivity))
          (Set.mem_Ici.mpr (by positivity)) (div_le_div_of_nonneg_right hxy (by positivity))
    linarith
  have hv_AM : v / 5 ≤ RAM := by
    have := hv_le.trans (min_le_left _ _); linarith
  have hv_KL : v / 5 ≤ RKL := by
    have := hv_le.trans ((min_le_right _ _).trans (min_le_left _ _)); linarith
  rw [etaCZero_def, etaCZero_def]
  have htD : etaDZero n ℓ nr cF (v / 5) ≤ etaDZero n ℓ nr cF (u / 5) :=
    antitoneOn_etaDZero n ℓ nr cF (Set.mem_Ici.mpr (by positivity))
      (Set.mem_Ici.mpr (by positivity)) (div_le_div_of_nonneg_right huv (by norm_num))
  have ht1 : etaAMZero nr cN cF A M1 Y Z (v / 5) εmax ≤
      etaAMZero nr cN cF A M1 Y Z (u / 5) εmax :=
    hAM_anti ⟨by positivity, (div_le_div_of_nonneg_right huv (by norm_num)).trans hv_AM⟩
      ⟨by positivity, hv_AM⟩ (div_le_div_of_nonneg_right huv (by norm_num))
  have ht2 : etaKLZero nr cN cW A B L1 Y Z (v / 5) εmax ≤
      etaKLZero nr cN cW A B L1 Y Z (u / 5) εmax :=
    hKL_anti ⟨by positivity, (div_le_div_of_nonneg_right huv (by norm_num)).trans hv_KL⟩
      ⟨by positivity, hv_KL⟩ (div_le_div_of_nonneg_right huv (by norm_num))
  have ht3 : (if U = 0 then 0 else etaB_of δ B (v / (5 * ‖U‖))) ≤
      if U = 0 then 0 else etaB_of δ B (u / (5 * ‖U‖)) := by
    split_ifs with hU0
    · exact le_rfl
    · have hU_pos : 0 < ‖U‖ := norm_pos_iff.mpr hU0
      have hv_d : v / (5 * ‖U‖) ≤ RB := by
        have h := hv_le.trans ((min_le_right _ _).trans (min_le_right _ _))
        rw [ite_eq_right (fun h0 ↦ absurd h0 hU0)] at h
        rw [div_le_iff₀ (by positivity)]; linarith
      have huv_d : u / (5 * ‖U‖) ≤ v / (5 * ‖U‖) :=
        div_le_div_of_nonneg_right huv (by positivity)
      exact hB_anti ⟨by positivity, huv_d.trans hv_d⟩ ⟨by positivity, hv_d⟩ huv_d
  linarith

theorem antitoneOn_etaCDZero {n m ℓ : ℕ} (nr : ℕ) (cN cF cW : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (M1 : Matrix (LowerTriIdx n) (Fin ℓ) ℝ) (L1 : Matrix (Fin m × Fin n) (Fin ℓ) ℝ)
    (U : Matrix (LowerTriIdx m) (Fin ℓ) ℝ)
    {Y : Matrix (Fin n) (Fin ℓ) ℝ} {Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ}
    (C : Matrix (LowerTriIdx n) (Fin ℓ) ℝ)
    (D : Matrix (LowerTriIdx n ⊕ LowerTriIdx m) (Fin ℓ) ℝ)
    (hUnitZ : IsUnit (Z * Zᵀ)) {εmax : ℝ} (hεmax : 0 < εmax) :
    AntitoneOn (fun ε ↦ etaCDZero nr cN cF cW A B M1 L1 U Y Z C D ε εmax)
      (Set.Icc 0 (etaCDMax A B M1 L1 U Y Z D (εmax / 2))) := by
  intro u ⟨hu0, _⟩ v ⟨hv0, hv_le⟩ huv
  dsimp only
  set RC := etaCMax A B M1 L1 U Y Z (εmax / 2)
  rw [etaCDMax_def] at hv_le; dsimp only at hv_le
  have hRC_nn : 0 ≤ RC := (etaCMax_pos A B M1 L1 U hUnitZ (half_pos hεmax)).le
  have hanti : AntitoneOn (fun w ↦ etaCZero nr cN cF cW A B M1 L1 U Y Z w εmax) (Set.Icc 0 RC) :=
    antitoneOn_etaCZero nr cN cF cW A B M1 L1 U hUnitZ hεmax
  rw [etaCDZero_def, etaCDZero_def]
  have ht1 : etaCZero nr cN cF cW A B M1 L1 U Y Z (Real.sqrt (v / 3)) εmax ≤
      etaCZero nr cN cF cW A B M1 L1 U Y Z (Real.sqrt (u / 3)) εmax := by
    have huv_rt : Real.sqrt (u / 3) ≤ Real.sqrt (v / 3) := Real.sqrt_le_sqrt (by linarith)
    have hv_rt : Real.sqrt (v / 3) ≤ RC := by
      have hsq : v / 3 ≤ RC ^ 2 := by
        have := hv_le.trans (min_le_left _ _); linarith
      simpa only [Real.sqrt_sq hRC_nn] using Real.sqrt_le_sqrt hsq
    exact hanti ⟨Real.sqrt_nonneg _, huv_rt.trans hv_rt⟩ ⟨Real.sqrt_nonneg _, hv_rt⟩ huv_rt
  have ht2 : etaDZero n ℓ nr cF (Real.sqrt (v / 3)) ≤ etaDZero n ℓ nr cF (Real.sqrt (u / 3)) :=
    antitoneOn_etaDZero n ℓ nr cF (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      (Real.sqrt_le_sqrt (by linarith))
  have ht3 : (if D = 0 then 0 else etaCZero nr cN cF cW A B M1 L1 U Y Z (v / (3 * ‖D‖)) εmax) ≤
      if D = 0 then 0 else etaCZero nr cN cF cW A B M1 L1 U Y Z (u / (3 * ‖D‖)) εmax := by
    split_ifs with hD0
    · exact le_rfl
    · have hD_pos : 0 < ‖D‖ := norm_pos_iff.mpr hD0
      have hv_d : v / (3 * ‖D‖) ≤ RC := by
        have h := hv_le.trans (min_le_right _ _)
        rw [ite_eq_right (fun h0 ↦ absurd h0 hD0)] at h
        rw [div_le_iff₀ (by positivity)]; linarith
      have huv_d : u / (3 * ‖D‖) ≤ v / (3 * ‖D‖) :=
        div_le_div_of_nonneg_right huv (by positivity)
      exact hanti ⟨by positivity, huv_d.trans hv_d⟩ ⟨by positivity, hv_d⟩ huv_d
  have ht4 : (if C = 0 then 0 else etaDZero n ℓ nr cF (v / (3 * ‖C‖))) ≤
      if C = 0 then 0 else etaDZero n ℓ nr cF (u / (3 * ‖C‖)) := by
    split_ifs with hC0
    · exact le_rfl
    · have hC_pos : 0 < ‖C‖ := norm_pos_iff.mpr hC0
      exact antitoneOn_etaDZero n ℓ nr cF (Set.mem_Ici.mpr (by positivity))
        (Set.mem_Ici.mpr (by positivity)) (div_le_div_of_nonneg_right huv (by positivity))
  linarith

private lemma etaDZero_epsD_le {n ℓ nr : ℕ} (hnr : 1 ≤ nr) (hℓ : 1 ≤ ℓ) {cF δ : ℝ}
    (hcF : 0 ≤ cF) (hδ0 : 0 < δ) (hδ1 : δ < ((n * (n + 1) / 2 : ℕ) : ℝ) + ℓ) :
    0 ≤ epsD n ℓ nr cF δ ∧ etaDZero n ℓ nr cF (epsD n ℓ nr cF δ) ≤ δ := by
  have he_nn : 0 ≤ epsD n ℓ nr cF δ := epsD_nonneg hδ0 hδ1.le
  refine ⟨he_nn, ?_⟩
  rw [etaDZero_def]; split_ifs with hcF0
  · positivity
  · have hcF_pos : 0 < cF := lt_of_le_of_ne hcF (Ne.symm hcF0)
    obtain ⟨h_eq, _he_pos⟩ := bernsteinTail_epsBernstein_eq hnr hℓ hcF_pos hδ0 hδ1
    rw [etaD_def, epsD_def, h_eq]

private lemma etaLZero_epsL_le {n m ℓ nr : ℕ} (hnr : 1 ≤ nr) (hℓ : 1 ≤ ℓ) {cW δ : ℝ}
    (hcW : 0 ≤ cW) (hδ0 : 0 < δ) (hδ1 : δ < ((n * m : ℕ) : ℝ) + ℓ) :
    0 ≤ epsL n m ℓ nr cW δ ∧ etaLZero n m ℓ nr cW (epsL n m ℓ nr cW δ) ≤ δ := by
  have he_nn : 0 ≤ epsL n m ℓ nr cW δ := epsL_nonneg hδ0 hδ1.le
  refine ⟨he_nn, ?_⟩
  rw [etaLZero_def]; split_ifs with hcW0
  · positivity
  · have hcW_pos : 0 < cW := lt_of_le_of_ne hcW (Ne.symm hcW0)
    obtain ⟨h_eq, _he_pos⟩ := bernsteinTail_epsBernstein_eq hnr hℓ hcW_pos hδ0 hδ1
    rw [etaL_def, epsL_def, h_eq]

private lemma deltaABZero_epsAB_le {n m ℓ nr : ℕ} [Nonempty (Fin n ⊕ Fin m)]
    (hnr : 1 ≤ nr) (hℓ : 1 ≤ ℓ) {cN εmax δ : ℝ}
    {Y : Matrix (Fin n) (Fin ℓ) ℝ} {Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ}
    (hUnit : IsUnit (Z * Zᵀ)) (hcN : 0 ≤ cN) (hεmax : 0 < εmax)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hnl : (1 : ℝ) ≤ n + ℓ)
    (he0 : 8 * eps0 nr cN Z (δ / 8) ≤ εmax * (Z * Zᵀ).lambdaMin ^ 2)
    (heAB_sq : epsAB nr cN Y Z εmax δ ≤ (3 / 4 : ℝ) * εmax ^ 2)
    (heAB_lin : Y ≠ 0 → epsAB nr cN Y Z εmax δ ≤
      (3 / 2 : ℝ) * εmax * Real.sqrt ((Y * Yᵀ).lambdaMax * (Z * Zᵀ).lambdaMax)) :
    0 ≤ epsAB nr cN Y Z εmax δ ∧ deltaABZero nr cN Y Z (epsAB nr cN Y Z εmax δ) εmax ≤ δ := by
  have heAB_nn : 0 ≤ epsAB nr cN Y Z εmax δ := epsAB_nonneg nr cN Y Z εmax δ
  refine ⟨heAB_nn, ?_⟩
  rcases hcN.eq_or_lt with hcN0 | hcN_pos
  · have h_eq0 : epsAB nr cN Y Z εmax δ = 0 := by
      simp [← hcN0, epsAB_def, epsZZ_def, epsZ1_def, epsZ2_def, epsM_def, eps0_def, epsYZ_def,
        epsY_def]
    rw [h_eq0, deltaABZero_def]; split_ifs with h0
    · exact hδ0.le
    · exact absurd hcN0.symm h0
  · obtain ⟨_heAB_pos, h_le⟩ := deltaAB_epsAB_bounds hnr hℓ hUnit hcN_pos hεmax hδ0 hδ1 hnl
      he0 heAB_sq heAB_lin
    rw [deltaABZero_def, ite_eq_right (fun h0 ↦ absurd h0 hcN_pos.ne'), deltaABCase_def]
    exact h_le

private lemma etaDDZero_epsDD_le {n m ℓ nr : ℕ} [Nonempty (LowerTriIdx n ⊕ LowerTriIdx m)]
    (hnr : 1 ≤ nr) (hℓ : 1 ≤ ℓ) {cF εmax δ : ℝ}
    {D : Matrix (LowerTriIdx n ⊕ LowerTriIdx m) (Fin ℓ) ℝ}
    (hUnit : IsUnit (D * Dᵀ)) (hcF : 0 ≤ cF) (hεmax : 0 < εmax)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hdnl : (1 : ℝ) ≤ ((n * (n + 1) / 2 : ℕ) : ℝ) + ℓ)
    (he0 : 8 * epsEta0 nr cF D (δ / 2) ≤ εmax * (D * Dᵀ).lambdaMin ^ 2)
    (heDD : epsDD nr cF D εmax δ ≤ εmax / 2) :
    0 ≤ epsDD nr cF D εmax δ ∧ etaDDZero nr cF D (epsDD nr cF D εmax δ) εmax ≤ δ := by
  have heDD_nn : 0 ≤ epsDD nr cF D εmax δ := epsDD_nonneg D hεmax.le hδ0 (by linarith)
  refine ⟨heDD_nn, ?_⟩
  rcases hcF.eq_or_lt with hcF0 | hcF_pos
  · have h_eq0 : epsDD nr cF D εmax δ = 0 := by
      simp [← hcF0, epsDD_def, epsD1_def, epsD2_def, epsEtaM_def, epsEta0_def, epsD_def,
        epsBernstein_def, gramEps0_def, gramEps1_def, gramEps2_def]
    rw [h_eq0, etaDDZero_def, gramDeltaInv_def, gramDelta0_def, gramDeltaM_def, gramDelta0_def]
    simp only [etaDZero_def, hcF0.symm, ↓reduceIte]; linarith
  · have hd2_pos : 0 < δ / 2 := by positivity
    have hd2_lt : δ / 2 < ((n * (n + 1) / 2 : ℕ) : ℝ) + ℓ := by linarith
    obtain ⟨hd2_eq, heD2_pos⟩ := bernsteinTail_epsBernstein_eq hnr hℓ hcF_pos hd2_pos hd2_lt
    have hK := one_le_gramCovFactor D
    have _hK_pos : 0 < gramCovFactor D := zero_lt_one.trans_le hK
    have hdM_pos : 0 < (δ / 2) / gramCovFactor D := by positivity
    have hdM_lt : (δ / 2) / gramCovFactor D < ((n * (n + 1) / 2 : ℕ) : ℝ) + ℓ :=
      (div_le_self hd2_pos.le hK).trans_lt hd2_lt
    obtain ⟨hdM_eq, heDM_pos⟩ := bernsteinTail_epsBernstein_eq hnr hℓ hcF_pos hdM_pos hdM_lt
    have he0_pos : 0 < epsEta0 nr cF D (δ / 2) := by
      rw [epsEta0_def, epsD_def, gramEps0_def]
      have := Real.sqrt_nonneg (D * Dᵀ).lambdaMax
      nlinarith [sq_pos_of_pos heD2_pos]
    have heM_pos : 0 < epsEtaM nr cF D (δ / 2) := by
      rw [epsEtaM_def, epsD_def, gramEps0_def]
      have := Real.sqrt_nonneg (D * Dᵀ).lambdaMax
      nlinarith [sq_pos_of_pos heDM_pos]
    have hηeq : etaDZero n ℓ nr cF = bernsteinTail (n * (n + 1) / 2) ℓ nr cF := by
      ext u; rw [etaDZero_def, ite_eq_right (fun h0 ↦ absurd h0 hcF_pos.ne'), etaD_def]
    have hG0 : gramDelta0 D (etaDZero n ℓ nr cF) (epsEta0 nr cF D (δ / 2)) ≤ δ / 2 := by
      obtain ⟨hG_eq, _⟩ := gramDelta0_gramEps0_eq D
        (δG := bernsteinTail (n * (n + 1) / 2) ℓ nr cF) heD2_pos
      rw [hηeq, epsEta0_def, epsD_def, hG_eq]; exact hd2_eq.le
    have hGM : gramDeltaM D (etaDZero n ℓ nr cF) (epsEtaM nr cF D (δ / 2)) ≤ δ / 2 := by
      obtain ⟨hG_eq, _⟩ := gramDelta0_gramEps0_eq D
        (δG := bernsteinTail (n * (n + 1) / 2) ℓ nr cF) heDM_pos
      rw [gramDeltaM_def, hηeq, epsEtaM_def, epsD_def, hG_eq, hdM_eq,
        mul_div_cancel₀ _ _hK_pos.ne']
    have hInv : epsDD nr cF D εmax δ =
        gramEpsInv D εmax (epsEta0 nr cF D (δ / 2)) (epsEtaM nr cF D (δ / 2)) := by
      simp only [epsDD_def, epsD1_def, epsD2_def, gramEpsInv_def]
    rw [etaDDZero_def, hInv]
    exact (gramDeltaInv_gramEpsInv_le hUnit (antitoneOn_etaDZero n ℓ nr cF) hεmax
      he0_pos heM_pos hG0 hGM he0 (hInv ▸ heDD)).1

private lemma deltaABZero_le_of_epsAB {n m ℓ nr : ℕ} [Nonempty (Fin n ⊕ Fin m)]
    (hnr : 1 ≤ nr) (hℓ : 1 ≤ ℓ) {cN εmax δ₀ u : ℝ}
    {Y : Matrix (Fin n) (Fin ℓ) ℝ} {Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ}
    (hUnit : IsUnit (Z * Zᵀ)) (hcN : 0 ≤ cN) (hεmax : 0 < εmax)
    (hδ0 : 0 < δ₀) (hδ1 : δ₀ < 1) (hnl : (1 : ℝ) ≤ n + ℓ)
    (he0 : 8 * eps0 nr cN Z (δ₀ / 8) ≤ εmax * (Z * Zᵀ).lambdaMin ^ 2)
    (heAB_sq : epsAB nr cN Y Z εmax δ₀ ≤ (3 / 4 : ℝ) * εmax ^ 2)
    (heAB_lin : Y ≠ 0 → epsAB nr cN Y Z εmax δ₀ ≤
      (3 / 2 : ℝ) * εmax * Real.sqrt ((Y * Yᵀ).lambdaMax * (Z * Zᵀ).lambdaMax))
    (hu_ge : epsAB nr cN Y Z εmax δ₀ ≤ u)
    (hu_sq : u ≤ (3 / 4 : ℝ) * εmax ^ 2)
    (hu_lin : Y ≠ 0 → u ≤
      (3 / 2 : ℝ) * εmax * Real.sqrt ((Y * Yᵀ).lambdaMax * (Z * Zᵀ).lambdaMax)) :
    deltaABZero nr cN Y Z u εmax ≤ δ₀ := by
  obtain ⟨he_nn, hle⟩ := deltaABZero_epsAB_le hnr hℓ hUnit hcN hεmax hδ0 hδ1 hnl
    he0 heAB_sq heAB_lin
  exact (antitoneOn_deltaABZero nr cN Y Z hεmax
    ⟨he_nn, heAB_sq, heAB_lin⟩ ⟨he_nn.trans hu_ge, hu_sq, hu_lin⟩ hu_ge).trans hle

private lemma etaCZero_epsC_le {n m ℓ nr : ℕ} [Nonempty (Fin n ⊕ Fin m)]
    (hnr : 1 ≤ nr) (h2ℓ : 2 ≤ ℓ) {cN cF cW εmax δ : ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {M1 : Matrix (LowerTriIdx n) (Fin ℓ) ℝ} {L1 : Matrix (Fin m × Fin n) (Fin ℓ) ℝ}
    {U : Matrix (LowerTriIdx m) (Fin ℓ) ℝ}
    {Y : Matrix (Fin n) (Fin ℓ) ℝ} {Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ}
    (hUnit : IsUnit (Z * Zᵀ)) (hcN : 0 ≤ cN) (hcF : 0 ≤ cF) (hcW : 0 ≤ cW)
    (hεmax : 0 < εmax) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (he0_68 : 8 * eps0 nr cN Z ((δ / 68) / 8) ≤ εmax * (Z * Zᵀ).lambdaMin ^ 2)
    (heAB_sq68 : epsAB nr cN Y Z εmax (δ / 68) ≤ (3 / 4 : ℝ) * εmax ^ 2)
    (heAB_lin68 : Y ≠ 0 → epsAB nr cN Y Z εmax (δ / 68) ≤
      (3 / 2 : ℝ) * εmax * Real.sqrt ((Y * Yᵀ).lambdaMax * (Z * Zᵀ).lambdaMax))
    (heC_dom : epsC nr cN cF cW A B M1 L1 U Y Z εmax δ <
      etaCMax A B M1 L1 U Y Z (εmax / 2)) :
    0 ≤ epsC nr cN cF cW A B M1 L1 U Y Z εmax δ ∧
      etaCZero nr cN cF cW A B M1 L1 U Y Z (epsC nr cN cF cW A B M1 L1 U Y Z εmax δ) εmax ≤ δ := by
  have hℓ : 1 ≤ ℓ := by omega
  have hnl : (1 : ℝ) ≤ n + ℓ := by exact_mod_cast (by omega : 1 ≤ n + ℓ)
  have hdD17_lt : δ / 17 < ((n * (n + 1) / 2 : ℕ) : ℝ) + ℓ := by
    have : (2 : ℝ) ≤ ℓ := by exact_mod_cast h2ℓ
    have : (0 : ℝ) ≤ ((n * (n + 1) / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have hdL34_lt : δ / 34 < ((n * m : ℕ) : ℝ) + ℓ := by
    have : (2 : ℝ) ≤ ℓ := by exact_mod_cast h2ℓ
    have : (0 : ℝ) ≤ ((n * m : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  obtain ⟨heD17_nn, hdD17_le⟩ := etaDZero_epsD_le hnr hℓ hcF (by positivity) hdD17_lt
  obtain ⟨heL34_nn, hdL34_le⟩ := etaLZero_epsL_le hnr hℓ hcW (by positivity) hdL34_lt
  have he0_17 : 8 * eps0 nr cN Z ((δ / 17) / 8) ≤ εmax * (Z * Zᵀ).lambdaMin ^ 2 :=
    (mul_le_mul_of_nonneg_left
      (eps0_le_of_delta_le Z (by positivity) (by linarith) (by linarith))
        (by norm_num)).trans he0_68
  have he0_34 : 8 * eps0 nr cN Z ((δ / 34) / 8) ≤ εmax * (Z * Zᵀ).lambdaMin ^ 2 :=
    (mul_le_mul_of_nonneg_left
      (eps0_le_of_delta_le Z (by positivity) (by linarith) (by linarith))
        (by norm_num)).trans he0_68
  have heAB_17_le_68 : epsAB nr cN Y Z εmax (δ / 17) ≤ epsAB nr cN Y Z εmax (δ / 68) :=
    epsAB_le_of_delta_le Y Z hεmax.le (by positivity) (by linarith) (by linarith)
  have heAB_34_le_68 : epsAB nr cN Y Z εmax (δ / 34) ≤ epsAB nr cN Y Z εmax (δ / 68) :=
    epsAB_le_of_delta_le Y Z hεmax.le (by positivity) (by linarith) (by linarith)
  have heAB17_nn := epsAB_nonneg nr cN Y Z εmax (δ / 17)
  have heAB34_nn := epsAB_nonneg nr cN Y Z εmax (δ / 34)
  have heAB68_nn := epsAB_nonneg nr cN Y Z εmax (δ / 68)
  set eC := epsC nr cN cF cW A B M1 L1 U Y Z εmax δ
  have heC_nn : 0 ≤ eC := epsC_nonneg nr cN cF cW A B M1 L1 U Y Z εmax δ
  set eD17 := epsD n ℓ nr cF (δ / 17)
  set eL34 := epsL n m ℓ nr cW (δ / 34)
  set eAB17 := epsAB nr cN Y Z εmax (δ / 17)
  set eAB34 := epsAB nr cN Y Z εmax (δ / 34)
  set eAB68 := epsAB nr cN Y Z εmax (δ / 68)
  have heC_unfold : eC = max
      (max
        (max (max (5 * eD17) (if M1 = 0 then 0 else 60 * ‖M1‖ * eAB17 ^ 2))
          (max (if M1 = 0 ∨ A = 0 then 0 else 120 * ‖M1‖ * ‖A‖ * eAB17)
            (if A = 0 then 0 else 30 * ‖A‖ ^ 2 * eD17)))
        (max (max (240 * eAB17 ^ 4) (if A = 0 then 0 else 960 * ‖A‖ ^ 2 * eAB17 ^ 2))
          (max (15 * eD17 ^ 2) (if L1 = 0 then 0 else 45 * ‖L1‖ * eAB68 ^ 2))))
      (max
        (max
          (max (if L1 = 0 ∨ B = 0 then 0 else 45 * ‖L1‖ * ‖B‖ * eAB34)
            (if L1 = 0 ∨ A = 0 then 0 else 45 * ‖L1‖ * ‖A‖ * eAB34))
          (max (if A = 0 ∨ B = 0 then 0 else 15 * ‖A‖ * ‖B‖ * eL34) (135 * eAB68 ^ 4)))
        (max
          (max (if B = 0 then 0 else 135 * ‖B‖ ^ 2 * eAB34 ^ 2)
            (if A = 0 then 0 else 135 * ‖A‖ ^ 2 * eAB34 ^ 2))
          (max (15 * eL34 ^ 2)
            (max (if U = 0 then 0 else 20 * ‖U‖ * eAB17 ^ 2)
              (if U = 0 ∨ B = 0 then 0 else 40 * ‖U‖ * ‖B‖ * eAB17))))) :=
    epsC_def nr cN cF cW A B M1 L1 U Y Z εmax δ
  have h17_1 : 5 * eD17 ≤ eC := by simp only [heC_unfold, le_max_iff]; simp
  have h17_2 : (if M1 = 0 then 0 else 60 * ‖M1‖ * eAB17 ^ 2) ≤ eC := by
    simp only [heC_unfold, le_max_iff]; simp
  have h17_3 : (if M1 = 0 ∨ A = 0 then 0 else 120 * ‖M1‖ * ‖A‖ * eAB17) ≤ eC := by
    simp only [heC_unfold, le_max_iff]; simp
  have h17_4 : (if A = 0 then 0 else 30 * ‖A‖ ^ 2 * eD17) ≤ eC := by
    simp only [heC_unfold, le_max_iff]; simp
  have h17_5 : 240 * eAB17 ^ 4 ≤ eC := by simp only [heC_unfold, le_max_iff]; simp
  have h17_6 : (if A = 0 then 0 else 960 * ‖A‖ ^ 2 * eAB17 ^ 2) ≤ eC := by
    simp only [heC_unfold, le_max_iff]; simp
  have h17_7 : 15 * eD17 ^ 2 ≤ eC := by simp only [heC_unfold, le_max_iff]; simp
  have h17_8 : (if L1 = 0 then 0 else 45 * ‖L1‖ * eAB68 ^ 2) ≤ eC := by
    simp only [heC_unfold, le_max_iff]; simp
  have h17_9 : (if L1 = 0 ∨ B = 0 then 0 else 45 * ‖L1‖ * ‖B‖ * eAB34) ≤ eC := by
    simp only [heC_unfold, le_max_iff]; simp
  have h17_10 : (if L1 = 0 ∨ A = 0 then 0 else 45 * ‖L1‖ * ‖A‖ * eAB34) ≤ eC := by
    simp only [heC_unfold, le_max_iff]; simp
  have h17_11 : (if A = 0 ∨ B = 0 then 0 else 15 * ‖A‖ * ‖B‖ * eL34) ≤ eC := by
    simp only [heC_unfold, le_max_iff]; simp
  have h17_12 : 135 * eAB68 ^ 4 ≤ eC := by simp only [heC_unfold, le_max_iff]; simp
  have h17_13 : (if B = 0 then 0 else 135 * ‖B‖ ^ 2 * eAB34 ^ 2) ≤ eC := by
    simp only [heC_unfold, le_max_iff]; simp
  have h17_14 : (if A = 0 then 0 else 135 * ‖A‖ ^ 2 * eAB34 ^ 2) ≤ eC := by
    simp only [heC_unfold, le_max_iff]; simp
  have h17_15 : 15 * eL34 ^ 2 ≤ eC := by simp only [heC_unfold, le_max_iff]; simp
  have h17_16 : (if U = 0 then 0 else 20 * ‖U‖ * eAB17 ^ 2) ≤ eC := by
    simp only [heC_unfold, le_max_iff]; simp
  have h17_17 : (if U = 0 ∨ B = 0 then 0 else 40 * ‖U‖ * ‖B‖ * eAB17) ≤ eC := by
    simp only [heC_unfold, le_max_iff]; simp
  set R := deltaABMax Y Z (εmax / 2)
  have hR_pos : 0 < R := deltaABMax_pos hUnit (half_pos hεmax)
  have hInDom : ∀ u, 0 ≤ u → u ≤ R →
      u ≤ (3 / 4 : ℝ) * εmax ^ 2 ∧
        (Y ≠ 0 → u ≤ (3 / 2 : ℝ) * εmax * Real.sqrt ((Y * Yᵀ).lambdaMax * (Z * Zᵀ).lambdaMax)) :=
    fun u _ huR ↦ by
      refine ⟨huR.trans ?_, fun hY0 ↦ huR.trans ?_⟩
      · dsimp only [R]; rw [deltaABMax_def]; split_ifs
        · linarith [sq_nonneg εmax]
        · exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq (by ring)
      · dsimp only [R]; rw [deltaABMax_def, ite_eq_right (fun h0 ↦ absurd h0 hY0)]
        exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans_eq (by ring)
  have hD_le (v : ℝ) (hv : eD17 ≤ v) : etaDZero n ℓ nr cF v ≤ δ / 17 :=
    (antitoneOn_etaDZero n ℓ nr cF heD17_nn (heD17_nn.trans hv) hv).trans hdD17_le
  have hL_le (v : ℝ) (hv : eL34 ≤ v) : etaLZero n m ℓ nr cW v ≤ δ / 34 :=
    (antitoneOn_etaLZero n m ℓ nr cW heL34_nn (heL34_nn.trans hv) hv).trans hdL34_le
  have hAB17_le (v : ℝ) (hv : eAB17 ≤ v) (hvR : v ≤ R) :
      deltaABZero nr cN Y Z v εmax ≤ δ / 17 :=
    deltaABZero_le_of_epsAB hnr hℓ hUnit hcN hεmax (by positivity) (by linarith) hnl he0_17
      (heAB_17_le_68.trans heAB_sq68) (fun hY0 ↦ heAB_17_le_68.trans (heAB_lin68 hY0))
      hv (hInDom v (heAB17_nn.trans hv) hvR).1 (hInDom v (heAB17_nn.trans hv) hvR).2
  have hAB34_le (v : ℝ) (hv : eAB34 ≤ v) (hvR : v ≤ R) :
      deltaABZero nr cN Y Z v εmax ≤ δ / 34 :=
    deltaABZero_le_of_epsAB hnr hℓ hUnit hcN hεmax (by positivity) (by linarith) hnl he0_34
      (heAB_34_le_68.trans heAB_sq68) (fun hY0 ↦ heAB_34_le_68.trans (heAB_lin68 hY0))
      hv (hInDom v (heAB34_nn.trans hv) hvR).1 (hInDom v (heAB34_nn.trans hv) hvR).2
  have hAB68_le (v : ℝ) (hv : eAB68 ≤ v) (hvR : v ≤ R) :
      deltaABZero nr cN Y Z v εmax ≤ δ / 68 :=
    deltaABZero_le_of_epsAB hnr hℓ hUnit hcN hεmax (by positivity) (by linarith) hnl he0_68
      heAB_sq68 heAB_lin68 hv (hInDom v (heAB68_nn.trans hv) hvR).1
      (hInDom v (heAB68_nn.trans hv) hvR).2
  set RA := etaQuadMax A R
  set RB := etaQuadMax B R
  set RAB := etaABMax A B R
  set RAM := min (3 * RA ^ 2) (if M1 = 0 then 3 * RA ^ 2 else 3 * ‖M1‖ * RA)
  set RKL := min (3 * RAB ^ 2) (if L1 = 0 then 3 * RAB ^ 2 else 3 * ‖L1‖ * RAB)
  have heC_dom' : eC < min (5 * RAM) (min (5 * RKL) (if U = 0 then 5 * RAM else 5 * ‖U‖ * RB)) := by
    have h := heC_dom
    rw [etaCMax_def] at h
    exact h
  have hQuadR : ∀ {r c : Type} [Fintype r] [Fintype c] [DecidableEq c]
      (M : Matrix r c ℝ) (u : ℝ), 0 ≤ u → u ≤ etaQuadMax M R →
      Real.sqrt u / 2 ≤ R ∧ (M ≠ 0 → u / (8 * ‖M‖) ≤ R) := by
    intro r c _ _ _ M u hu0 huM
    refine ⟨?_, fun hM0 ↦ ?_⟩
    · have h1 : u ≤ 4 * R ^ 2 := by
        have h := huM; rw [etaQuadMax_def] at h; split_ifs at h
        exacts [h, h.trans (min_le_left _ _)]
      have hrt : Real.sqrt u ≤ 2 * R := by
        simpa only [Real.sqrt_sq (by positivity : 0 ≤ 2 * R)] using
          Real.sqrt_le_sqrt (by linarith : u ≤ (2 * R) ^ 2)
      linarith
    · have h2 : u ≤ 8 * ‖M‖ * R := by
        have h := huM; rw [etaQuadMax_def, ite_eq_right (fun h0 ↦ absurd h0 hM0)] at h
        exact h.trans (min_le_right _ _)
      have : 0 < ‖M‖ := norm_pos_iff.mpr hM0
      rw [div_le_iff₀ (by positivity)]; linarith
  have hABR : ∀ (u : ℝ), 0 ≤ u → u ≤ RAB →
      Real.sqrt (u / 3) ≤ R ∧ (B ≠ 0 → u / (3 * ‖B‖) ≤ R) ∧ (A ≠ 0 → u / (3 * ‖A‖) ≤ R) := by
    intro u hu0 huAB
    dsimp only [RAB] at huAB; rw [etaABMax_def] at huAB
    refine ⟨?_, fun hB0 ↦ ?_, fun hA0 ↦ ?_⟩
    · have h1 : u ≤ 3 * R ^ 2 := huAB.trans (min_le_left _ _)
      simpa only [Real.sqrt_sq hR_pos.le] using Real.sqrt_le_sqrt (by linarith : u / 3 ≤ R ^ 2)
    · have h2 : u ≤ 3 * ‖B‖ * R := by
        have h := huAB.trans ((min_le_right _ _).trans (min_le_left _ _))
        rwa [ite_eq_right (fun h0 ↦ absurd h0 hB0)] at h
      have : 0 < ‖B‖ := norm_pos_iff.mpr hB0
      rw [div_le_iff₀ (by positivity)]; linarith
    · have h3 : u ≤ 3 * ‖A‖ * R := by
        have h := huAB.trans ((min_le_right _ _).trans (min_le_right _ _))
        rwa [ite_eq_right (fun h0 ↦ absurd h0 hA0)] at h
      have : 0 < ‖A‖ := norm_pos_iff.mpr hA0
      rw [div_le_iff₀ (by positivity)]; linarith
  have heC5_RAM : eC / 5 ≤ RAM := by
    have := (heC_dom'.trans_le (min_le_left _ _)).le; linarith
  have heC5_RKL : eC / 5 ≤ RKL := by
    have := (heC_dom'.trans_le ((min_le_right _ _).trans (min_le_left _ _))).le; linarith
  have hRA_nn : 0 ≤ RA := by dsimp only [RA]; rw [etaQuadMax_def]; split_ifs <;> positivity
  have hRAB_nn : 0 ≤ RAB := by dsimp only [RAB]; rw [etaABMax_def]; split_ifs <;> positivity
  have hrtAM_RA : Real.sqrt ((eC / 5) / 3) ≤ RA := by
    have h1 : (eC / 5) / 3 ≤ RA ^ 2 := by
      have := heC5_RAM.trans (min_le_left _ _); linarith
    simpa only [Real.sqrt_sq hRA_nn] using Real.sqrt_le_sqrt h1
  have hrtKL_RAB : Real.sqrt ((eC / 5) / 3) ≤ RAB := by
    have h1 : (eC / 5) / 3 ≤ RAB ^ 2 := by
      have := heC5_RKL.trans (min_le_left _ _); linarith
    simpa only [Real.sqrt_sq hRAB_nn] using Real.sqrt_le_sqrt h1
  refine ⟨heC_nn, ?_⟩
  rw [etaCZero_def]
  have ht1 : etaDZero n ℓ nr cF (eC / 5) ≤ δ / 17 := hD_le _ (by linarith)
  have ht2 : (if M1 = 0 then 0 else etaA_of (fun w ↦ deltaABZero nr cN Y Z w εmax) A
      ((eC / 5) / (3 * ‖M1‖))) ≤ 2 * (δ / 17) := by
    split_ifs with hM10
    · positivity
    · have hM1_pos : 0 < ‖M1‖ := norm_pos_iff.mpr hM10
      have hM1_RA : (eC / 5) / (3 * ‖M1‖) ≤ RA := by
        have h := heC5_RAM.trans (min_le_right _ _)
        rw [ite_eq_right (fun h0 ↦ absurd h0 hM10)] at h
        rw [div_le_iff₀ (by positivity)]; linarith
      obtain ⟨hR1, hR2⟩ := hQuadR A ((eC / 5) / (3 * ‖M1‖)) (by positivity) hM1_RA
      have hge1 : eAB17 ≤ Real.sqrt ((eC / 5) / (3 * ‖M1‖)) / 2 := by
        have hsq : (2 * eAB17) ^ 2 ≤ (eC / 5) / (3 * ‖M1‖) := by
          rw [le_div_iff₀ (by positivity)]
          have h := h17_2; rw [ite_eq_right (fun h0 ↦ absurd h0 hM10)] at h; linarith
        have := (Real.sqrt_sq (by positivity : 0 ≤ 2 * eAB17)).symm.trans_le (Real.sqrt_le_sqrt hsq)
        linarith
      rw [etaA_of_def]
      have ha1 := hAB17_le _ hge1 hR1
      have ha2 : (if A = 0 then 0 else
          deltaABZero nr cN Y Z (((eC / 5) / (3 * ‖M1‖)) / (8 * ‖A‖)) εmax) ≤ δ / 17 := by
        split_ifs with hA0
        · positivity
        · have hA_pos : 0 < ‖A‖ := norm_pos_iff.mpr hA0
          have hge2 : eAB17 ≤ ((eC / 5) / (3 * ‖M1‖)) / (8 * ‖A‖) := by
            rw [le_div_iff₀ (by positivity), le_div_iff₀ (by positivity)]
            have h := h17_3; rw [ite_eq_right (fun h0 ↦ absurd h0 (not_or.mpr ⟨hM10, hA0⟩))] at h
            linarith
          exact hAB17_le _ hge2 (hR2 hA0)
      linarith
  have ht3 : (if A = 0 then 0 else etaDZero n ℓ nr cF ((eC / 5) / (6 * ‖A‖ ^ 2))) ≤ δ / 17 := by
    split_ifs with hA0
    · positivity
    · have hA_pos : 0 < ‖A‖ := norm_pos_iff.mpr hA0
      have hge : eD17 ≤ (eC / 5) / (6 * ‖A‖ ^ 2) := by
        rw [le_div_iff₀ (by positivity)]
        have h := h17_4; rw [ite_eq_right (fun h0 ↦ absurd h0 hA0)] at h; linarith
      exact hD_le _ hge
  have ht4 : etaA_of (fun w ↦ deltaABZero nr cN Y Z w εmax) A (Real.sqrt ((eC / 5) / 3)) ≤
      2 * (δ / 17) := by
    obtain ⟨hR1, hR2⟩ := hQuadR A (Real.sqrt ((eC / 5) / 3)) (Real.sqrt_nonneg _) hrtAM_RA
    have hge1 : eAB17 ≤ Real.sqrt (Real.sqrt ((eC / 5) / 3)) / 2 := by
      have h4 : (2 * eAB17) ^ 4 ≤ (eC / 5) / 3 := by linarith
      have h2 : (2 * eAB17) ^ 2 ≤ Real.sqrt ((eC / 5) / 3) := by
        have := Real.sqrt_le_sqrt h4
        rwa [show (2 * eAB17) ^ 4 = ((2 * eAB17) ^ 2) ^ 2 by ring,
          Real.sqrt_sq (by positivity)] at this
      have := Real.sqrt_le_sqrt h2
      rw [Real.sqrt_sq (by positivity)] at this; linarith
    rw [etaA_of_def]
    have ha1 := hAB17_le _ hge1 hR1
    have ha2 : (if A = 0 then 0 else
        deltaABZero nr cN Y Z (Real.sqrt ((eC / 5) / 3) / (8 * ‖A‖)) εmax) ≤ δ / 17 := by
      split_ifs with hA0
      · positivity
      · have hA_pos : 0 < ‖A‖ := norm_pos_iff.mpr hA0
        have hge2 : eAB17 ≤ Real.sqrt ((eC / 5) / 3) / (8 * ‖A‖) := by
          rw [le_div_iff₀ (by positivity)]
          have hsq : (8 * ‖A‖ * eAB17) ^ 2 ≤ (eC / 5) / 3 := by
            have h := h17_6; rw [ite_eq_right (fun h0 ↦ absurd h0 hA0)] at h; linarith
          linarith [(Real.sqrt_sq (by positivity : 0 ≤ 8 * ‖A‖ * eAB17)).symm.trans_le
            (Real.sqrt_le_sqrt hsq)]
        exact hAB17_le _ hge2 (hR2 hA0)
    linarith
  have ht5 : etaDZero n ℓ nr cF (Real.sqrt ((eC / 5) / 3)) ≤ δ / 17 := by
    have hge : eD17 ≤ Real.sqrt ((eC / 5) / 3) :=
      (Real.sqrt_sq heD17_nn).symm.trans_le (Real.sqrt_le_sqrt (by linarith : eD17 ^ 2 ≤
        (eC / 5) / 3))
    exact hD_le _ hge
  have ht6 : (if L1 = 0 then 0 else etaAB_of (fun w ↦ deltaABZero nr cN Y Z w εmax) A B
      ((eC / 5) / (3 * ‖L1‖))) ≤ 3 * (δ / 34) := by
    split_ifs with hL10
    · positivity
    · have hL1_pos : 0 < ‖L1‖ := norm_pos_iff.mpr hL10
      have hL1_RAB : (eC / 5) / (3 * ‖L1‖) ≤ RAB := by
        have h := heC5_RKL.trans (min_le_right _ _)
        rw [ite_eq_right (fun h0 ↦ absurd h0 hL10)] at h
        rw [div_le_iff₀ (by positivity)]; linarith
      obtain ⟨hR1, hR2, hR3⟩ := hABR ((eC / 5) / (3 * ‖L1‖)) (by positivity) hL1_RAB
      have hge1 : eAB68 ≤ Real.sqrt (((eC / 5) / (3 * ‖L1‖)) / 3) := by
        have hsq : eAB68 ^ 2 ≤ ((eC / 5) / (3 * ‖L1‖)) / 3 := by
          rw [le_div_iff₀ (by norm_num), le_div_iff₀ (by positivity)]
          have h := h17_8; rw [ite_eq_right (fun h0 ↦ absurd h0 hL10)] at h; linarith
        exact (Real.sqrt_sq heAB68_nn).symm.trans_le (Real.sqrt_le_sqrt hsq)
      rw [etaAB_of_def]
      have ha1 : deltaABZero nr cN Y Z (Real.sqrt (((eC / 5) / (3 * ‖L1‖)) / 3)) εmax ≤ δ / 68 :=
        hAB68_le _ hge1 hR1
      have ha2 : (if B = 0 then 0 else
          deltaABZero nr cN Y Z (((eC / 5) / (3 * ‖L1‖)) / (3 * ‖B‖)) εmax) ≤ δ / 34 := by
        split_ifs with hB0
        · positivity
        · have hB_pos : 0 < ‖B‖ := norm_pos_iff.mpr hB0
          have hge2 : eAB34 ≤ ((eC / 5) / (3 * ‖L1‖)) / (3 * ‖B‖) := by
            rw [le_div_iff₀ (by positivity), le_div_iff₀ (by positivity)]
            have h := h17_9; rw [ite_eq_right (fun h0 ↦ absurd h0 (not_or.mpr ⟨hL10, hB0⟩))] at h
            linarith
          exact hAB34_le _ hge2 (hR2 hB0)
      have ha3 : (if A = 0 then 0 else
          deltaABZero nr cN Y Z (((eC / 5) / (3 * ‖L1‖)) / (3 * ‖A‖)) εmax) ≤ δ / 34 := by
        split_ifs with hA0
        · positivity
        · have hA_pos : 0 < ‖A‖ := norm_pos_iff.mpr hA0
          have hge3 : eAB34 ≤ ((eC / 5) / (3 * ‖L1‖)) / (3 * ‖A‖) := by
            rw [le_div_iff₀ (by positivity), le_div_iff₀ (by positivity)]
            have h := h17_10; rw [ite_eq_right (fun h0 ↦ absurd h0 (not_or.mpr ⟨hL10, hA0⟩))] at h
            linarith
          exact hAB34_le _ hge3 (hR3 hA0)
      linarith
  have ht7 : (if A = 0 ∨ B = 0 then 0 else
      etaLZero n m ℓ nr cW ((eC / 5) / (3 * ‖A‖ * ‖B‖))) ≤ δ / 34 := by
    split_ifs with hAB0
    · positivity
    · push Not at hAB0
      have hA_pos : 0 < ‖A‖ := norm_pos_iff.mpr hAB0.1
      have hB_pos : 0 < ‖B‖ := norm_pos_iff.mpr hAB0.2
      have hge : eL34 ≤ (eC / 5) / (3 * ‖A‖ * ‖B‖) := by
        rw [le_div_iff₀ (by positivity)]
        have h := h17_11; rw [ite_eq_right (fun h0 ↦ absurd h0 (not_or.mpr hAB0))] at h; linarith
      exact hL_le _ hge
  have ht8 : etaAB_of (fun w ↦ deltaABZero nr cN Y Z w εmax) A B (Real.sqrt ((eC / 5) / 3)) ≤
      3 * (δ / 34) := by
    obtain ⟨hR1, hR2, hR3⟩ := hABR (Real.sqrt ((eC / 5) / 3)) (Real.sqrt_nonneg _) hrtKL_RAB
    have hge1 : eAB68 ≤ Real.sqrt (Real.sqrt ((eC / 5) / 3) / 3) := by
      have h4 : eAB68 ^ 4 ≤ ((eC / 5) / 3) / 9 := by linarith
      have h2 : eAB68 ^ 2 ≤ Real.sqrt ((eC / 5) / 3) / 3 := by
        have hsq9 : Real.sqrt (9 : ℝ) = 3 := by
          rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        have := Real.sqrt_le_sqrt h4
        rw [show eAB68 ^ 4 = (eAB68 ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity),
          Real.sqrt_div (by positivity), hsq9] at this
        exact this
      exact (Real.sqrt_sq heAB68_nn).symm.trans_le (Real.sqrt_le_sqrt h2)
    rw [etaAB_of_def]
    have ha1 : deltaABZero nr cN Y Z (Real.sqrt (Real.sqrt ((eC / 5) / 3) / 3)) εmax ≤ δ / 68 :=
      hAB68_le _ hge1 hR1
    have ha2 : (if B = 0 then 0 else
        deltaABZero nr cN Y Z (Real.sqrt ((eC / 5) / 3) / (3 * ‖B‖)) εmax) ≤ δ / 34 := by
      split_ifs with hB0
      · positivity
      · have hB_pos : 0 < ‖B‖ := norm_pos_iff.mpr hB0
        have hge2 : eAB34 ≤ Real.sqrt ((eC / 5) / 3) / (3 * ‖B‖) := by
          rw [le_div_iff₀ (by positivity)]
          have hsq : (3 * ‖B‖ * eAB34) ^ 2 ≤ (eC / 5) / 3 := by
            have h := h17_13; rw [ite_eq_right (fun h0 ↦ absurd h0 hB0)] at h; linarith
          linarith [(Real.sqrt_sq (by positivity : 0 ≤ 3 * ‖B‖ * eAB34)).symm.trans_le
            (Real.sqrt_le_sqrt hsq)]
        exact hAB34_le _ hge2 (hR2 hB0)
    have ha3 : (if A = 0 then 0 else
        deltaABZero nr cN Y Z (Real.sqrt ((eC / 5) / 3) / (3 * ‖A‖)) εmax) ≤ δ / 34 := by
      split_ifs with hA0
      · positivity
      · have hA_pos : 0 < ‖A‖ := norm_pos_iff.mpr hA0
        have hge3 : eAB34 ≤ Real.sqrt ((eC / 5) / 3) / (3 * ‖A‖) := by
          rw [le_div_iff₀ (by positivity)]
          have hsq : (3 * ‖A‖ * eAB34) ^ 2 ≤ (eC / 5) / 3 := by
            have h := h17_14; rw [ite_eq_right (fun h0 ↦ absurd h0 hA0)] at h; linarith
          linarith [(Real.sqrt_sq (by positivity : 0 ≤ 3 * ‖A‖ * eAB34)).symm.trans_le
            (Real.sqrt_le_sqrt hsq)]
        exact hAB34_le _ hge3 (hR3 hA0)
    linarith
  have ht9 : etaLZero n m ℓ nr cW (Real.sqrt ((eC / 5) / 3)) ≤ δ / 34 := by
    have hge : eL34 ≤ Real.sqrt ((eC / 5) / 3) :=
      (Real.sqrt_sq heL34_nn).symm.trans_le (Real.sqrt_le_sqrt (by linarith : eL34 ^ 2 ≤
        (eC / 5) / 3))
    exact hL_le _ hge
  have ht10 : (if U = 0 then 0 else etaB_of (fun w ↦ deltaABZero nr cN Y Z w εmax) B
      (eC / (5 * ‖U‖))) ≤ 2 * (δ / 17) := by
    split_ifs with hU0
    · positivity
    · have hU_pos : 0 < ‖U‖ := norm_pos_iff.mpr hU0
      have hU_RB : eC / (5 * ‖U‖) ≤ RB := by
        have h := heC_dom'.trans_le ((min_le_right _ _).trans (min_le_right _ _))
        rw [ite_eq_right (fun h0 ↦ absurd h0 hU0)] at h; rw [div_le_iff₀ (by positivity)]; linarith
      obtain ⟨hR1, hR2⟩ := hQuadR B (eC / (5 * ‖U‖)) (by positivity) hU_RB
      have hge1 : eAB17 ≤ Real.sqrt (eC / (5 * ‖U‖)) / 2 := by
        have hsq : (2 * eAB17) ^ 2 ≤ eC / (5 * ‖U‖) := by
          rw [le_div_iff₀ (by positivity)]
          have h := h17_16; rw [ite_eq_right (fun h0 ↦ absurd h0 hU0)] at h; linarith
        have := (Real.sqrt_sq (by positivity : 0 ≤ 2 * eAB17)).symm.trans_le (Real.sqrt_le_sqrt hsq)
        linarith
      rw [etaB_of_def]
      have ha1 := hAB17_le _ hge1 hR1
      have ha2 : (if B = 0 then 0 else
          deltaABZero nr cN Y Z ((eC / (5 * ‖U‖)) / (8 * ‖B‖)) εmax) ≤ δ / 17 := by
        split_ifs with hB0
        · positivity
        · have hB_pos : 0 < ‖B‖ := norm_pos_iff.mpr hB0
          have hge2 : eAB17 ≤ (eC / (5 * ‖U‖)) / (8 * ‖B‖) := by
            rw [le_div_iff₀ (by positivity), le_div_iff₀ (by positivity)]
            have h := h17_17; rw [ite_eq_right (fun h0 ↦ absurd h0 (not_or.mpr ⟨hU0, hB0⟩))] at h
            linarith
          exact hAB17_le _ hge2 (hR2 hB0)
      linarith
  have hAM_le : etaAMZero nr cN cF A M1 Y Z (eC / 5) εmax ≤ 6 * (δ / 17) := by
    rw [etaAMZero_def]; dsimp only; linarith
  have hKL_le : etaKLZero nr cN cW A B L1 Y Z (eC / 5) εmax ≤ 8 * (δ / 34) := by
    rw [etaKLZero_def]; dsimp only; linarith
  linarith

private lemma etaCDZero_epsCD_le {n m ℓ nr : ℕ} [Nonempty (Fin n ⊕ Fin m)]
    (hnr : 1 ≤ nr) (h2ℓ : 2 ≤ ℓ) {cN cF cW εmax δ : ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {M1 : Matrix (LowerTriIdx n) (Fin ℓ) ℝ} {L1 : Matrix (Fin m × Fin n) (Fin ℓ) ℝ}
    {U : Matrix (LowerTriIdx m) (Fin ℓ) ℝ}
    {Y : Matrix (Fin n) (Fin ℓ) ℝ} {Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ}
    {C : Matrix (LowerTriIdx n) (Fin ℓ) ℝ}
    {D : Matrix (LowerTriIdx n ⊕ LowerTriIdx m) (Fin ℓ) ℝ}
    (hUnitZ : IsUnit (Z * Zᵀ)) (hcN : 0 ≤ cN) (hcF : 0 ≤ cF) (hcW : 0 ≤ cW)
    (hεmax : 0 < εmax) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (he0_272 : 8 * eps0 nr cN Z ((δ / 272) / 8) ≤ εmax * (Z * Zᵀ).lambdaMin ^ 2)
    (heAB_sq272 : epsAB nr cN Y Z εmax (δ / 272) ≤ (3 / 4 : ℝ) * εmax ^ 2)
    (heAB_lin272 : Y ≠ 0 → epsAB nr cN Y Z εmax (δ / 272) ≤
      (3 / 2 : ℝ) * εmax * Real.sqrt ((Y * Yᵀ).lambdaMax * (Z * Zᵀ).lambdaMax))
    (heCD_dom : epsCD nr cN cF cW A B M1 L1 U Y Z C D εmax δ <
      etaCDMax A B M1 L1 U Y Z D (εmax / 2)) :
    0 ≤ epsCD nr cN cF cW A B M1 L1 U Y Z C D εmax δ ∧
      etaCDZero nr cN cF cW A B M1 L1 U Y Z C D
        (epsCD nr cN cF cW A B M1 L1 U Y Z C D εmax δ) εmax ≤ δ := by
  have hℓ : 1 ≤ ℓ := by omega
  have hRC_pos : 0 < etaCMax A B M1 L1 U Y Z (εmax / 2) :=
    etaCMax_pos A B M1 L1 U hUnitZ (half_pos hεmax)
  set eCD := epsCD nr cN cF cW A B M1 L1 U Y Z C D εmax δ
  have heCD_nn : 0 ≤ eCD := epsCD_nonneg nr cN cF cW A B M1 L1 U Y Z C D εmax δ
  set eC := epsC nr cN cF cW A B M1 L1 U Y Z εmax (δ / 4)
  set eD := epsD n ℓ nr cF (δ / 4)
  have heC_nn : 0 ≤ eC := epsC_nonneg nr cN cF cW A B M1 L1 U Y Z εmax (δ / 4)
  have hb1 : 3 * eC ^ 2 ≤ eCD := by
    rw [show eCD = epsCD nr cN cF cW A B M1 L1 U Y Z C D εmax δ from rfl, epsCD_def]
    exact (le_max_left _ _).trans (le_max_left _ _)
  have hb2 : 3 * eD ^ 2 ≤ eCD := by
    rw [show eCD = epsCD nr cN cF cW A B M1 L1 U Y Z C D εmax δ from rfl, epsCD_def]
    exact (le_max_right _ _).trans (le_max_left _ _)
  have hb3 : (if D = 0 then 0 else 3 * ‖D‖ * eC) ≤ eCD := by
    rw [show eCD = epsCD nr cN cF cW A B M1 L1 U Y Z C D εmax δ from rfl, epsCD_def]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have hb4 : (if C = 0 then 0 else 3 * ‖C‖ * eD) ≤ eCD := by
    rw [show eCD = epsCD nr cN cF cW A B M1 L1 U Y Z C D εmax δ from rfl, epsCD_def]
    exact (le_max_right _ _).trans (le_max_right _ _)
  have heCD_dom' : eCD < etaCDMax A B M1 L1 U Y Z D (εmax / 2) := heCD_dom
  rw [etaCDMax_def] at heCD_dom'; dsimp only at heCD_dom'
  have heC_lt : eC < etaCMax A B M1 L1 U Y Z (εmax / 2) := by
    have hsq : eC ^ 2 < etaCMax A B M1 L1 U Y Z (εmax / 2) ^ 2 := by
      have := lt_of_le_of_lt hb1 (lt_of_lt_of_le heCD_dom' (min_le_left _ _)); linarith
    exact (Real.sqrt_sq heC_nn).symm.trans_lt
      ((Real.sqrt_lt_sqrt (by positivity) hsq).trans_eq (Real.sqrt_sq hRC_pos.le))
  obtain ⟨_, hC_tail⟩ := etaCZero_epsC_le hnr h2ℓ (δ := δ / 4) hUnitZ hcN hcF hcW hεmax
    (by positivity) (by linarith)
    (by simpa only [show (δ / 4) / 68 = δ / 272 by ring] using he0_272)
    (by simpa only [show (δ / 4) / 68 = δ / 272 by ring] using heAB_sq272)
    (by simpa only [show (δ / 4) / 68 = δ / 272 by ring] using heAB_lin272)
    heC_lt
  have hdD4_lt : δ / 4 < ((n * (n + 1) / 2 : ℕ) : ℝ) + ℓ := by
    have : (2 : ℝ) ≤ ℓ := by exact_mod_cast h2ℓ
    have : (0 : ℝ) ≤ ((n * (n + 1) / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  obtain ⟨heD_nn, hD_tail⟩ := etaDZero_epsD_le hnr hℓ hcF (by positivity) hdD4_lt
  have hD_le (v : ℝ) (hv : eD ≤ v) : etaDZero n ℓ nr cF v ≤ δ / 4 :=
    (antitoneOn_etaDZero n ℓ nr cF heD_nn (heD_nn.trans hv) hv).trans hD_tail
  have hC_sub_le : ∀ v, eC ≤ v → v ≤ etaCMax A B M1 L1 U Y Z (εmax / 2) →
      etaCZero nr cN cF cW A B M1 L1 U Y Z v εmax ≤ δ / 4 := by
    intro v hv_ge hv_max
    exact (antitoneOn_etaCZero nr cN cF cW A B M1 L1 U hUnitZ hεmax
      ⟨heC_nn, heC_lt.le⟩ ⟨heC_nn.trans hv_ge, hv_max⟩ hv_ge).trans hC_tail
  have hRC_nn : 0 ≤ etaCMax A B M1 L1 U Y Z (εmax / 2) := hRC_pos.le
  refine ⟨heCD_nn, ?_⟩
  rw [etaCDZero_def]
  have ht1 : etaCZero nr cN cF cW A B M1 L1 U Y Z (Real.sqrt (eCD / 3)) εmax ≤ δ / 4 := by
    have hge : eC ≤ Real.sqrt (eCD / 3) := by
      simpa only [Real.sqrt_sq heC_nn] using Real.sqrt_le_sqrt (by linarith : eC ^ 2 ≤ eCD / 3)
    have hmax : Real.sqrt (eCD / 3) ≤ etaCMax A B M1 L1 U Y Z (εmax / 2) := by
      have hsq : eCD / 3 ≤ etaCMax A B M1 L1 U Y Z (εmax / 2) ^ 2 := by
        have := heCD_dom'.le.trans (min_le_left _ _); linarith
      simpa only [Real.sqrt_sq hRC_nn] using Real.sqrt_le_sqrt hsq
    exact hC_sub_le _ hge hmax
  have ht2 : etaDZero n ℓ nr cF (Real.sqrt (eCD / 3)) ≤ δ / 4 := by
    have hge : eD ≤ Real.sqrt (eCD / 3) :=
      (Real.sqrt_sq heD_nn).symm.trans_le (Real.sqrt_le_sqrt (by linarith : eD ^ 2 ≤ eCD / 3))
    exact hD_le _ hge
  have ht3 : (if D = 0 then 0 else etaCZero nr cN cF cW A B M1 L1 U Y Z
      (eCD / (3 * ‖D‖)) εmax) ≤ δ / 4 := by
    split_ifs with hD0
    · positivity
    · have hD_pos : 0 < ‖D‖ := norm_pos_iff.mpr hD0
      have hge : eC ≤ eCD / (3 * ‖D‖) := by
        rw [le_div_iff₀ (by positivity)]
        have h := hb3; rw [ite_eq_right (fun h0 ↦ absurd h0 hD0)] at h; linarith
      have hmax : eCD / (3 * ‖D‖) ≤ etaCMax A B M1 L1 U Y Z (εmax / 2) := by
        have h := heCD_dom'.le.trans (min_le_right _ _)
        rw [ite_eq_right (fun h0 ↦ absurd h0 hD0)] at h
        rw [div_le_iff₀ (by positivity)]; linarith
      exact hC_sub_le _ hge hmax
  have ht4 : (if C = 0 then 0 else etaDZero n ℓ nr cF (eCD / (3 * ‖C‖))) ≤ δ / 4 := by
    split_ifs with hC0
    · positivity
    · have hC_pos : 0 < ‖C‖ := norm_pos_iff.mpr hC0
      have hge : eD ≤ eCD / (3 * ‖C‖) := by
        rw [le_div_iff₀ (by positivity)]
        have h := hb4; rw [ite_eq_right (fun h0 ↦ absurd h0 hC0)] at h; linarith
      exact hD_le _ hge
  linarith

theorem etaSigmaZero_epsSigma_le {n m ℓ nr : ℕ}
    [Nonempty (Fin n ⊕ Fin m)] [Nonempty (LowerTriIdx n ⊕ LowerTriIdx m)]
    (hnr : 1 ≤ nr) (h2ℓ : 2 ≤ ℓ) {cN cF cW εmax δ : ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {M1 : Matrix (LowerTriIdx n) (Fin ℓ) ℝ} {L1 : Matrix (Fin m × Fin n) (Fin ℓ) ℝ}
    {U : Matrix (LowerTriIdx m) (Fin ℓ) ℝ}
    {Y : Matrix (Fin n) (Fin ℓ) ℝ} {Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ}
    {C : Matrix (LowerTriIdx n) (Fin ℓ) ℝ}
    {D : Matrix (LowerTriIdx n ⊕ LowerTriIdx m) (Fin ℓ) ℝ}
    (hUnitZ : IsUnit (Z * Zᵀ)) (hUnitD : IsUnit (D * Dᵀ))
    (hcN : 0 ≤ cN) (hcF : 0 ≤ cF) (hcW : 0 ≤ cW)
    (hεmax : 0 < εmax) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (he0_1088 : 8 * eps0 nr cN Z ((δ / 1088) / 8) ≤ εmax * (Z * Zᵀ).lambdaMin ^ 2)
    (heAB_sq1088 : epsAB nr cN Y Z εmax (δ / 1088) ≤ (3 / 4 : ℝ) * εmax ^ 2)
    (heAB_lin1088 : Y ≠ 0 → epsAB nr cN Y Z εmax (δ / 1088) ≤
      (3 / 2 : ℝ) * εmax * Real.sqrt ((Y * Yᵀ).lambdaMax * (Z * Zᵀ).lambdaMax))
    (heEta0_8 : 8 * epsEta0 nr cF D ((δ / 4) / 2) ≤ εmax * (D * Dᵀ).lambdaMin ^ 2)
    (heDD_half : epsDD nr cF D εmax (δ / 4) ≤ εmax / 2)
    (heSigma_sq : epsSigma nr cN cF cW A B M1 L1 U Y Z C D εmax δ ≤ (3 / 4 : ℝ) * εmax ^ 2)
    (heSigma_lin : C ≠ 0 → epsSigma nr cN cF cW A B M1 L1 U Y Z C D εmax δ ≤
      (3 / 2 : ℝ) * εmax * Real.sqrt ((C * Cᵀ).lambdaMax * (D * Dᵀ).lambdaMax))
    (heCD_dom : max ((1 / 3 : ℝ) * (D * Dᵀ).lambdaMin *
        epsSigma nr cN cF cW A B M1 L1 U Y Z C D εmax δ)
        (Real.sqrt (epsSigma nr cN cF cW A B M1 L1 U Y Z C D εmax δ / 3)) <
      etaCDMax A B M1 L1 U Y Z D (εmax / 2)) :
    0 ≤ epsSigma nr cN cF cW A B M1 L1 U Y Z C D εmax δ ∧
      etaSigmaZero nr cN cF cW A B M1 L1 U Y Z C D
        (epsSigma nr cN cF cW A B M1 L1 U Y Z C D εmax δ) εmax ≤ δ := by
  have hℓ : 1 ≤ ℓ := by omega
  have hdnl : (1 : ℝ) ≤ ((n * (n + 1) / 2 : ℕ) : ℝ) + ℓ := by
    have : (2 : ℝ) ≤ ℓ := by exact_mod_cast h2ℓ
    have : (0 : ℝ) ≤ ((n * (n + 1) / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have hRD_pos : 0 < etaCDMax A B M1 L1 U Y Z D (εmax / 2) :=
    etaCDMax_pos A B M1 L1 U D hUnitZ (half_pos hεmax)
  have _hRD_nn : 0 ≤ etaCDMax A B M1 L1 U Y Z D (εmax / 2) := hRD_pos.le
  obtain ⟨_, hlamMin_pos, _hlamMax_pos⟩ := gram_posDef_and_eigen_pos hUnitD
  set eSig := epsSigma nr cN cF cW A B M1 L1 U Y Z C D εmax δ
  have heSig_nn : 0 ≤ eSig := epsSigma_nonneg nr cN cF cW A B M1 L1 U Y Z C D εmax δ
  set eCD := epsCD nr cN cF cW A B M1 L1 U Y Z C D εmax (δ / 4)
  set eDD := epsDD nr cF D εmax (δ / 4)
  have heCD_nn : 0 ≤ eCD := epsCD_nonneg nr cN cF cW A B M1 L1 U Y Z C D εmax (δ / 4)
  have hb1 : 3 * eCD / (D * Dᵀ).lambdaMin ≤ eSig := by
    rw [show eSig = epsSigma nr cN cF cW A B M1 L1 U Y Z C D εmax δ from rfl, epsSigma_def]
    exact (le_max_left _ _).trans (le_max_left _ _)
  have hb2 : 3 * eCD ^ 2 ≤ eSig := by
    rw [show eSig = epsSigma nr cN cF cW A B M1 L1 U Y Z C D εmax δ from rfl, epsSigma_def]
    exact (le_max_right _ _).trans (le_max_left _ _)
  have hb3 : (if C = 0 then 0 else
      3 * Real.sqrt ((C * Cᵀ).lambdaMax * (D * Dᵀ).lambdaMax) * eDD) ≤ eSig := by
    rw [show eSig = epsSigma nr cN cF cW A B M1 L1 U Y Z C D εmax δ from rfl, epsSigma_def]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have _hb4 : 3 * eDD ^ 2 ≤ eSig := by
    rw [show eSig = epsSigma nr cN cF cW A B M1 L1 U Y Z C D εmax δ from rfl, epsSigma_def]
    exact (le_max_right _ _).trans (le_max_right _ _)
  have heCD_dom4 : eCD < etaCDMax A B M1 L1 U Y Z D (εmax / 2) := by
    have h1 : eCD ≤ (1 / 3 : ℝ) * (D * Dᵀ).lambdaMin * eSig := by
      have := hb1; rw [div_le_iff₀ hlamMin_pos] at this; linarith
    exact h1.trans_lt ((le_max_left _ _).trans_lt heCD_dom)
  obtain ⟨_, hCD_tail⟩ := etaCDZero_epsCD_le hnr h2ℓ (δ := δ / 4) hUnitZ hcN hcF hcW hεmax
    (by positivity) (by linarith)
    (by simpa only [show (δ / 4) / 272 = δ / 1088 by ring] using he0_1088)
    (by simpa only [show (δ / 4) / 272 = δ / 1088 by ring] using heAB_sq1088)
    (by simpa only [show (δ / 4) / 272 = δ / 1088 by ring] using heAB_lin1088)
    heCD_dom4
  obtain ⟨heDD_nn, hDD_tail⟩ := etaDDZero_epsDD_le hnr hℓ (δ := δ / 4) hUnitD hcF hεmax
    (by positivity) (by linarith) hdnl heEta0_8 heDD_half
  have hCD_le (v : ℝ) (hv_ge : eCD ≤ v) (hv_max : v ≤ etaCDMax A B M1 L1 U Y Z D (εmax / 2)) :
      etaCDZero nr cN cF cW A B M1 L1 U Y Z C D v εmax ≤ δ / 4 :=
    (antitoneOn_etaCDZero nr cN cF cW A B M1 L1 U C D hUnitZ hεmax
      ⟨heCD_nn, heCD_dom4.le⟩ ⟨heCD_nn.trans hv_ge, hv_max⟩ hv_ge).trans hCD_tail
  have hDD_le (v : ℝ) (hv_ge : eDD ≤ v) (hv_max : v ≤ εmax / 2) :
      etaDDZero nr cF D v εmax ≤ δ / 4 :=
    (antitoneOn_etaDDZero nr cF D hεmax
      ⟨heDD_nn, heDD_half⟩ ⟨heDD_nn.trans hv_ge, hv_max⟩ hv_ge).trans hDD_tail
  refine ⟨heSig_nn, ?_⟩
  rw [etaSigmaZero_def]
  have ht1 : etaCDZero nr cN cF cW A B M1 L1 U Y Z C D
      ((1 / 3 : ℝ) * (D * Dᵀ).lambdaMin * eSig) εmax ≤ δ / 4 := by
    have hge : eCD ≤ (1 / 3 : ℝ) * (D * Dᵀ).lambdaMin * eSig := by
      have := hb1; rw [div_le_iff₀ hlamMin_pos] at this; linarith
    exact hCD_le _ hge ((le_max_left _ _).trans heCD_dom.le)
  have ht2 : etaCDZero nr cN cF cW A B M1 L1 U Y Z C D (Real.sqrt (eSig / 3)) εmax ≤ δ / 4 := by
    have hge : eCD ≤ Real.sqrt (eSig / 3) := by
      simpa only [Real.sqrt_sq heCD_nn] using Real.sqrt_le_sqrt (by linarith : eCD ^ 2 ≤ eSig / 3)
    exact hCD_le _ hge ((le_max_right _ _).trans heCD_dom.le)
  have ht3 : (if C = 0 then 0 else etaDDZero nr cF D
      (eSig / (3 * Real.sqrt ((C * Cᵀ).lambdaMax * (D * Dᵀ).lambdaMax))) εmax) ≤ δ / 4 := by
    split_ifs with hC0
    · positivity
    · have hC_max : (C * Cᵀ).lambdaMax = ‖C‖ ^ 2 :=
        (posSemidef_mul_transpose_self C).lambdaMax_eq_norm.trans (l2_opNorm_mul_transpose_self C)
      have hD_max : (D * Dᵀ).lambdaMax = ‖D‖ ^ 2 :=
        (posSemidef_mul_transpose_self D).lambdaMax_eq_norm.trans (l2_opNorm_mul_transpose_self D)
      have hD_pos : 0 < ‖D‖ := by
        have := hlamMin_pos.trans_le (isSymm_mul_transpose_self D).lambdaMin_le_lambdaMax
        nlinarith [norm_nonneg D]
      have hL_pos : 0 < Real.sqrt ((C * Cᵀ).lambdaMax * (D * Dᵀ).lambdaMax) := by
        rw [hC_max, hD_max]; exact Real.sqrt_pos.mpr (by positivity)
      have hge : eDD ≤ eSig / (3 * Real.sqrt ((C * Cᵀ).lambdaMax * (D * Dᵀ).lambdaMax)) := by
        rw [le_div_iff₀ (by positivity)]
        have h := hb3; rw [ite_eq_right (fun h0 ↦ absurd h0 hC0)] at h; linarith
      have hmax : eSig / (3 * Real.sqrt ((C * Cᵀ).lambdaMax * (D * Dᵀ).lambdaMax)) ≤ εmax / 2 := by
        rw [div_le_iff₀ (by positivity)]; linarith [heSigma_lin hC0]
      exact hDD_le _ hge hmax
  have ht4 : etaDDZero nr cF D (Real.sqrt (eSig / 3)) εmax ≤ δ / 4 := by
    have hge : eDD ≤ Real.sqrt (eSig / 3) :=
      (Real.sqrt_sq heDD_nn).symm.trans_le (Real.sqrt_le_sqrt (by linarith : eDD ^ 2 ≤ eSig / 3))
    have hmax : Real.sqrt (eSig / 3) ≤ εmax / 2 := by
      simpa only [Real.sqrt_sq (by positivity : 0 ≤ εmax / 2)] using
        Real.sqrt_le_sqrt (by linarith : eSig / 3 ≤ (εmax / 2) ^ 2)
    exact hDD_le _ hge hmax
  linarith

end Papers.arxiv_2106_16078

end

end
