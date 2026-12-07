module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elias Zea, Marco Laudato, Joakim Andén, "A
   boostlet transform for wave-based acoustic signal processing in space-time", arXiv:2403.11362
   (v1), https://arxiv.org/abs/2403.11362, DOI: https://doi.org/10.1016/j.sigpro.2026.110528.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_11362.Admissibility
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# Counterexamples for Admissibility and Cone Symmetry

This module provides a formal counterexample
(`erratum_admissibility_requires_hermitian_symmetry`) showing the necessity of the
Hermitian/reflection symmetry assumption $|\hat{\psi}(-\eta)| = |\hat{\psi}(\eta)|$ used in
Appendix D (`arXiv:2403.11362v1`, following Eq. 74, line 827 of `manuscript.tex`) to equate the
directional scale-boost integrals over $\mathcal{C}_+^{\mathrm{near}}$ and
$\mathcal{C}_-^{\mathrm{near}}$.
-/

public section

open MeasureTheory Set Filter
open scoped ComplexConjugate ENNReal FourierTransform Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2403_11362

/-- Counterexample for Appendix D (`arXiv:2403.11362v1`, following Eq. 74, line 827 of
`manuscript.tex`): without assuming $|\hat{\psi}(-\eta)| = |\hat{\psi}(\eta)|$, a genuine
near-field mother boostlet $\psi \in L^1(\mathbb{R}^2) \cap L^2(\mathbb{R}^2)$ supported in
$\mathcal{C}_+^{\mathrm{near}}$ has $\Delta_\psi(\xi) + \Delta_{\psi^*}(\xi) > 0$ on
$\mathcal{C}_+^{\mathrm{near}}$ but $\Delta_\psi(\xi) + \Delta_{\psi^*}(\xi) = 0$ on
$\mathcal{C}_-^{\mathrm{near}}$. -/
theorem erratum_admissibility_requires_hermitian_symmetry :
    ∃ (ψ_fn : SpaceTime → ℂ) (_ : Integrable ψ_fn volume) (_ : MemLp ψ_fn 2 volume),
      (∀ η ∈ farFieldCone, 𝓕 ψ_fn η = 0) ∧
      (∀ ξ ∈ posNearFieldCone,
        0 < coneFreqIntegral ψ_fn ξ + coneFreqIntegral (farFieldFlip ψ_fn) ξ) ∧
      (∀ ξ ∈ negNearFieldCone,
        coneFreqIntegral ψ_fn ξ + coneFreqIntegral (farFieldFlip ψ_fn) ξ = 0) := by
  let b : ContDiffBump (mkST 2 0) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let g : SchwartzMap SpaceTime ℂ :=
    HasCompactSupport.toSchwartzMap
      (f := fun η : SpaceTime ↦ (b η : ℂ))
      (b.hasCompactSupport.comp_left Complex.ofReal_zero)
      (Complex.ofRealCLM.contDiff.comp b.contDiff)
  let g_inv : SchwartzMap SpaceTime ℂ := 𝓕⁻ g
  let ψ_fn : SpaceTime → ℂ := ⇑g_inv
  have hψ_int : Integrable ψ_fn volume := g_inv.integrable
  have hψ_lp : MemLp ψ_fn 2 volume := g_inv.memLp 2 volume
  have h𝓕ψ : ∀ η : SpaceTime, 𝓕 ψ_fn η = (b η : ℂ) := by
    intro η
    have hcoe : (g_inv : SpaceTime → ℂ) = 𝓕⁻ (g : SpaceTime → ℂ) :=
      SchwartzMap.fourierInv_coe g
    have hinv_int : Integrable (𝓕 (g : SpaceTime → ℂ)) volume := by
      rw [← SchwartzMap.fourier_coe g]
      exact (𝓕 g).integrable
    have hinv : 𝓕 (𝓕⁻ (g : SpaceTime → ℂ)) = (g : SpaceTime → ℂ) :=
      g.continuous.fourier_fourierInv_eq g.integrable hinv_int
    change 𝓕 (g_inv : SpaceTime → ℂ) η = (g : SpaceTime → ℂ) η
    rw [hcoe]
    exact congrFun hinv η
  have hball_pos : ∀ η ∈ Metric.ball (mkST 2 0) (1 / 2), η ∈ posNearFieldCone := by
    intro η hη
    rw [Metric.mem_ball, EuclideanSpace.dist_eq, Real.sqrt_lt' (by norm_num)] at hη
    have hsum : (η 0 - 2) ^ 2 + (η 1 - 0) ^ 2 < (1 / 2 : ℝ) ^ 2 := by
      have hfin : ∑ i : Fin 2, dist (η i) ((mkST 2 0) i) ^ 2 =
          (η 0 - 2) ^ 2 + (η 1 - 0) ^ 2 := by
        rw [Fin.sum_univ_two]
        simp [mkST_def, Real.dist_eq]
      linarith
    have h0sq : (η 0 - 2) ^ 2 < (1 / 2 : ℝ) ^ 2 := by nlinarith [sq_nonneg (η 1 - 0)]
    have h1sq : (η 1 - 0) ^ 2 < (1 / 2 : ℝ) ^ 2 := by nlinarith [sq_nonneg (η 0 - 2)]
    have h0_abs : |η 0 - 2| < 1 / 2 := by nlinarith [sq_abs (η 0 - 2)]
    have h1_abs : |η 1| < 1 / 2 := by
      have : |η 1 - 0| < 1 / 2 := by nlinarith [sq_abs (η 1 - 0)]
      simpa using this
    rw [abs_lt] at h0_abs h1_abs
    rw [posNearFieldCone_def, Set.mem_ofPred_eq, abs_lt]
    refine ⟨by linarith, by linarith, by linarith⟩
  have hcone : ∀ η ∈ farFieldCone, 𝓕 ψ_fn η = 0 := by
    intro η hη
    rw [h𝓕ψ]
    have hnot : η ∉ Metric.ball (mkST 2 0) (1 / 2) := by
      intro hmem
      have hpos := hball_pos η hmem
      rw [posNearFieldCone_def, Set.mem_ofPred_eq] at hpos
      rw [farFieldCone_def, Set.mem_ofPred_eq, abs_of_pos hpos.1] at hη
      linarith [hpos.2]
    have hsupp : η ∉ Function.support b := by
      rw [b.support_eq]
      exact hnot
    rw [Function.notMem_support.mp hsupp, Complex.ofReal_zero]
  have hneg_zero : ∀ η ∈ posNearFieldCone, 𝓕 ψ_fn (-η) = 0 := by
    intro η hη
    rw [h𝓕ψ]
    have hnot : -η ∉ Metric.ball (mkST 2 0) (1 / 2) := by
      intro hmem
      have hpos := hball_pos (-η) hmem
      rw [posNearFieldCone_def, Set.mem_ofPred_eq] at hη hpos
      simp only [PiLp.neg_apply] at hpos
      linarith [hη.1, hpos.1]
    have hsupp : -η ∉ Function.support b := by
      rw [b.support_eq]
      exact hnot
    rw [Function.notMem_support.mp hsupp, Complex.ofReal_zero]
  have hcball_pos : ∀ η ∈ Metric.closedBall (mkST 2 0) (1 / 2), η ∈ posNearFieldCone := by
    intro η hη
    rw [Metric.mem_closedBall, EuclideanSpace.dist_eq, Real.sqrt_le_iff] at hη
    have hsum : (η 0 - 2) ^ 2 + (η 1 - 0) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      have hfin : ∑ i : Fin 2, dist (η i) ((mkST 2 0) i) ^ 2 =
          (η 0 - 2) ^ 2 + (η 1 - 0) ^ 2 := by
        rw [Fin.sum_univ_two]
        simp [mkST_def, Real.dist_eq]
      linarith [hη.2]
    have h0sq : (η 0 - 2) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith [sq_nonneg (η 1 - 0)]
    have h1sq : (η 1 - 0) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith [sq_nonneg (η 0 - 2)]
    have h0_abs : |η 0 - 2| ≤ 1 / 2 := by nlinarith [sq_abs (η 0 - 2)]
    have h1_abs : |η 1| ≤ 1 / 2 := by
      have : |η 1 - 0| ≤ 1 / 2 := by nlinarith [sq_abs (η 1 - 0)]
      simpa using this
    rw [abs_le] at h0_abs h1_abs
    rw [posNearFieldCone_def, Set.mem_ofPred_eq, abs_lt]
    refine ⟨by linarith, by linarith, by linarith⟩
  have hpos_meas : MeasurableSet posNearFieldCone := by
    rw [posNearFieldCone_def]
    exact (measurableSet_lt measurable_const
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable).inter
      (measurableSet_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable.norm
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable)
  have hΔ_pos : 0 < boostletAdmissibilityConst ψ_fn := by
    rw [boostletAdmissibilityConst_def]
    let f_int : SpaceTime → ℝ := fun η ↦ ‖𝓕 ψ_fn η‖ ^ 2 / ((η 0) ^ 2 - (η 1) ^ 2)
    have hmeas_int : Measurable f_int := by
      refine Measurable.div ?_
        (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).measurable.pow_const 2).sub
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).measurable.pow_const 2))
      exact ((VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (innerSL ℝ).continuous₂ hψ_int).measurable.norm.pow_const 2)
    have hnonneg_fn : ∀ η ∈ posNearFieldCone, 0 ≤ f_int η := by
      intro η hη
      rw [posNearFieldCone_def, Set.mem_ofPred_eq, abs_lt] at hη
      have hden : 0 < (η 0) ^ 2 - (η 1) ^ 2 := by nlinarith
      exact div_nonneg (sq_nonneg _) hden.le
    have hbound_cball : ∀ η ∈ Metric.closedBall (mkST 2 0) (1 / 2), ‖f_int η‖ ≤ 1 := by
      intro η hη
      have hη_mem : η ∈ Metric.closedBall (mkST 2 0) (1 / 2) := hη
      have hpos := hcball_pos η hη_mem
      rw [posNearFieldCone_def, Set.mem_ofPred_eq, abs_lt] at hpos
      rw [Metric.mem_closedBall, EuclideanSpace.dist_eq, Real.sqrt_le_iff] at hη
      have hfin : ∑ i : Fin 2, dist (η i) ((mkST 2 0) i) ^ 2 =
          (η 0 - 2) ^ 2 + (η 1 - 0) ^ 2 := by
        rw [Fin.sum_univ_two]
        simp [mkST_def, Real.dist_eq]
      have h0sq : (η 0 - 2) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith [hη.2, sq_nonneg (η 1 - 0)]
      have h1sq : (η 1 - 0) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith [hη.2, sq_nonneg (η 0 - 2)]
      have h0_abs : |η 0 - 2| ≤ 1 / 2 := by nlinarith [sq_abs (η 0 - 2)]
      have h1_abs : |η 1| ≤ 1 / 2 := by
        have : |η 1 - 0| ≤ 1 / 2 := by nlinarith [sq_abs (η 1 - 0)]
        simpa using this
      rw [abs_le] at h0_abs h1_abs
      have hden : 2 ≤ (η 0) ^ 2 - (η 1) ^ 2 := by nlinarith
      have hnum : ‖𝓕 ψ_fn η‖ ^ 2 ≤ 1 := by
        rw [h𝓕ψ, Complex.norm_real, Real.norm_of_nonneg (b.nonneg' η)]
        nlinarith [b.nonneg' η, b.le_one (x := η)]
      rw [Real.norm_of_nonneg (hnonneg_fn η (hcball_pos η hη_mem)), div_le_one (by linarith)]
      linarith
    have hint_cball : IntegrableOn f_int (Metric.closedBall (mkST 2 0) (1 / 2)) volume :=
      IntegrableOn.of_bound (measure_closedBall_lt_top (x := mkST 2 0) (r := 1 / 2))
        hmeas_int.aestronglyMeasurable 1
        (ae_restrict_of_forall_mem measurableSet_closedBall hbound_cball)
    have hind_eq : posNearFieldCone.indicator f_int =
        (Metric.closedBall (mkST 2 0) (1 / 2)).indicator f_int := by
      ext η
      by_cases hmem : η ∈ Metric.closedBall (mkST 2 0) (1 / 2)
      · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (hcball_pos η hmem)]
      · rw [Set.indicator_of_notMem hmem]
        have hnot_ball : η ∉ Metric.ball (mkST 2 0) (1 / 2) :=
          fun hb ↦ hmem (Metric.ball_subset_closedBall hb)
        have hb0 : b η = 0 := Function.notMem_support.mp (by rw [b.support_eq]; exact hnot_ball)
        have hf0 : f_int η = 0 := by
          simp [f_int, h𝓕ψ, hb0]
        rw [Set.indicator_apply_eq_zero.mpr (fun _ ↦ hf0)]
    have hint_cone : IntegrableOn f_int posNearFieldCone volume := by
      rw [← integrable_indicator_iff hpos_meas, hind_eq,
        integrable_indicator_iff measurableSet_closedBall]
      exact hint_cball
    have hlow_cball : ∀ η ∈ Metric.closedBall (mkST 2 0) (1 / 4), (16 / 81 : ℝ) ≤ f_int η := by
      intro η hη
      have hη_mem : η ∈ Metric.closedBall (mkST 2 0) (1 / 4) := hη
      have hpos := hcball_pos η (Metric.closedBall_subset_closedBall (by norm_num) hη_mem)
      rw [posNearFieldCone_def, Set.mem_ofPred_eq, abs_lt] at hpos
      rw [Metric.mem_closedBall, EuclideanSpace.dist_eq, Real.sqrt_le_iff] at hη
      have hfin : ∑ i : Fin 2, dist (η i) ((mkST 2 0) i) ^ 2 =
          (η 0 - 2) ^ 2 + (η 1 - 0) ^ 2 := by
        rw [Fin.sum_univ_two]
        simp [mkST_def, Real.dist_eq]
      have h0sq : (η 0 - 2) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by nlinarith [hη.2, sq_nonneg (η 1 - 0)]
      have h0_abs : |η 0 - 2| ≤ 1 / 4 := by nlinarith [sq_abs (η 0 - 2)]
      rw [abs_le] at h0_abs
      have hden_pos : 0 < (η 0) ^ 2 - (η 1) ^ 2 := by nlinarith
      have hden_hi : (η 0) ^ 2 - (η 1) ^ 2 ≤ 81 / 16 := by nlinarith [sq_nonneg (η 1)]
      have hb1 : b η = 1 := b.one_of_mem_closedBall hη_mem
      have hnum : ‖𝓕 ψ_fn η‖ ^ 2 = 1 := by
        rw [h𝓕ψ, hb1, Complex.ofReal_one, norm_one, one_pow]
      dsimp only [f_int]
      rw [hnum, le_div_iff₀ hden_pos]
      nlinarith
    have hint_cball_small : IntegrableOn f_int (Metric.closedBall (mkST 2 0) (1 / 4)) volume :=
      hint_cball.mono_set (Metric.closedBall_subset_closedBall (by norm_num))
    have hmono_int : (∫ η in Metric.closedBall (mkST 2 0) (1 / 4), (16 / 81 : ℝ)) ≤
        ∫ η in Metric.closedBall (mkST 2 0) (1 / 4), f_int η := by
      refine setIntegral_mono_on (integrableOn_const (hs := measure_closedBall_lt_top.ne))
        hint_cball_small measurableSet_closedBall hlow_cball
    have hmono_set : (∫ η in Metric.closedBall (mkST 2 0) (1 / 4), f_int η) ≤
        ∫ η in posNearFieldCone, f_int η := by
      refine setIntegral_mono_set hint_cone
        (ae_restrict_of_forall_mem hpos_meas hnonneg_fn)
        (Eventually.of_forall fun η hη ↦
          hcball_pos η (Metric.closedBall_subset_closedBall (by norm_num) hη))
    have hmeas_pos : 0 < volume.real (Metric.closedBall (mkST 2 0) (1 / 4)) :=
      ENNReal.toReal_pos
        (Metric.measure_closedBall_pos volume (mkST 2 0) (by norm_num : (0 : ℝ) < 1 / 4)).ne'
        measure_closedBall_lt_top.ne
    rw [setIntegral_const, smul_eq_mul] at hmono_int
    linarith [mul_pos (by norm_num : (0 : ℝ) < 16 / 81) hmeas_pos]
  refine ⟨ψ_fn, hψ_int, hψ_lp, hcone, ?_, ?_⟩
  · intro ξ hξ
    have hnear : ξ ∈ nearFieldCone := by
      rcases hξ with ⟨hk, hω⟩
      rw [nearFieldCone_def, Set.mem_ofPred_eq, abs_of_pos hk]
      exact hω
    rw [coneFreqIntegral_farFieldFlip,
      coneFreqIntegral_eq_zero_of_farFieldCone hcone (swapST_mem_farFieldCone_iff.mpr hnear),
      add_zero, coneFreqIntegral_eq_of_posNearFieldCone ψ_fn hξ]
    exact hΔ_pos
  · intro ξ hξ
    have hnear : ξ ∈ nearFieldCone := by
      rcases hξ with ⟨hk, hω⟩
      rw [nearFieldCone_def, Set.mem_ofPred_eq, abs_of_neg hk]
      exact hω
    rw [coneFreqIntegral_farFieldFlip,
      coneFreqIntegral_eq_zero_of_farFieldCone hcone (swapST_mem_farFieldCone_iff.mpr hnear),
      add_zero, coneFreqIntegral_def]
    refine setIntegral_eq_zero_of_forall_eq_zero fun q hq ↦ ?_
    simp only [mem_prod, mem_Ioi, mem_univ, and_true] at hq
    have hneg_pos : -ξ ∈ posNearFieldCone := ⟨by simp [hξ.1], by simpa using hξ.2⟩
    have hact_pos : matAction (dilationBoostMatrix q.1 q.2)ᵀ (-ξ) ∈ posNearFieldCone := by
      rw [dilationBoostMatrix_transpose]
      exact dilationBoost_mem_posNearFieldCone hq q.2 hneg_pos
    have hlin : matAction (dilationBoostMatrix q.1 q.2)ᵀ (-ξ) =
        -(matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ) := by
      apply spaceTime_ext <;> simp [matAction_def] <;> ring
    rw [← neg_neg (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ), ← hlin,
      hneg_zero _ hact_pos, norm_zero, sq, zero_mul, zero_div]

end Papers.arxiv_2403_11362
