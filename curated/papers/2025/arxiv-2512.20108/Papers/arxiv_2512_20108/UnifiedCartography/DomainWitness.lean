module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuntong Gu, Xiangming meng, Zhiyuan Lin,
   Sheng Wu, Linling Kuang, "Generative Spectrum Cartography: Unified Reconstruction and Active
   Sensing via Diffusion Models", arXiv:2512.20108 (v2), https://arxiv.org/abs/2512.20108v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_20108.LinearPosterior.Disintegration
public import Papers.arxiv_2512_20108.PosteriorReverse
public import Papers.arxiv_2512_20108.UnifiedCartography

/-!
# Joint Intended-Domain Non-Vacuity Witness

This module constructs the concrete non-degenerate $2 \times 2$ intended-domain witness
`exists_joint_gsc_domain_witness` jointly instantiating Sections II–V of *Generative Spectrum
Cartography: Unified Reconstruction and Active Sensing via Diffusion Models*
(`arXiv:2512.20108v2`, `IEEE_TAES_regular_template_latex.tex`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2512_20108.exists_joint_gsc_domain_witness`: concrete non-degenerate $2 \times 2$
  intended-domain witness verifying the collaborative electromagnetic field model, $50\%$ binary
  partial-isometry mask, $T = 2$ DDPM schedule, $2$-bit extended-real quantization thresholds,
  exact linear and quantized Bayesian posterior integrals, exact Bayesian reverse chain recovery,
  strictly positive Bessel uncertainty, $[0, 1]^3$ active-learning features, $Q = 2$ disjoint
  active batch update, and strict PSNR monotonicity.

## Source correspondence

* `IEEE_TAES_regular_template_latex.tex`, Sections II–V (Algorithms 1–2).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped RealInnerProductSpace MatrixOrder NNReal ENNReal ProbabilityTheory

namespace Papers.arxiv_2512_20108

open scoped Papers.arxiv_2512_20108

/-! ### 4. Joint Intended-Domain Non-Vacuity Witness -/

/-- Joint intended-domain non-vacuity witness across the entire spectrum cartography pipeline:
constructs a concrete, non-degenerate $2 \times 2$ collaborative electromagnetic field map ($R = 2$
sources, distinct strictly positive pixel values), a $50\%$ sparse partial-isometry observation mask
($M = 2$ observed pixels out of $4$), a valid $T = 2$ DDPM schedule $\beta_1 = 1/4, \beta_2 = 1/5$
with $0 < \bar{\alpha}_t \le 1$ and positive reverse variance $\tilde{\sigma}_2^2 = 1/8 > 0$,
positive noise scales $\sigma_y, \sigma_e > 0$, extended-real $2$-bit quantization thresholds
$[-\infty, 0, 4, 6, +\infty]$ featuring both an unbounded $-\infty$ outer bin and a bounded
interior bin, an $N = 2$ ensemble of quantized GSC reconstructions exhibiting non-constant strictly
positive Bessel uncertainty on unobserved pixels and normalized 3D features in $[0, 1]^3$, and a
valid $Q = 2$ active sensor batch disjoint from $S_{\mathrm{obs}}$, while simultaneously verifying
exact Bayesian posterior disintegration, exact Bayesian reverse chain marginal recovery, additive
mask updates, and strict PSNR monotonicity. -/
theorem exists_joint_gsc_domain_witness :
    ∃ (S_src F_C : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (N_noise : Matrix (Fin 2) (Fin 2) ℝ)
      (S_obs : Finset (Fin 2 × Fin 2)) (β γ : ℕ → ℝ) (σ_y σ_e : ℝ)
      (thresholds : Fin 5 → EReal) (levels : Fin 4 → ℝ) (l u : Fin 2 × Fin 2 → EReal)
      (y : EuclideanSpace ℝ (Fin 2 × Fin 2))
      (eps_theta : ℕ → EuclideanSpace ℝ (Fin 2 × Fin 2) → EuclideanSpace ℝ (Fin 2 × Fin 2))
      (xTEns : Fin 2 → EuclideanSpace ℝ (Fin 2 × Fin 2))
      (zEns : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2 × Fin 2))
      (C : Fin 2 → Finset (Fin 2 × Fin 2)) (hC : ∀ q : Fin 2, (C q).Nonempty)
      (hUnobs : (unobsPixels S_obs).Nonempty)
      (hβ₀ : ∀ s, 1 ≤ s → s ≤ 2 → 0 < β s) (hβ₁ : ∀ s, 1 ≤ s → s ≤ 2 → β s < 1),
      let E := emFieldMap 2 S_src F_C N_noise
      let xTrue := psdMapToVec E
      let H := maskMatrix S_obs
      let sEns := gscEnsembleMaps true H β γ σ_e y l u eps_theta 2 2 hβ₀ hβ₁ xTEns zEns
      let V := uncertaintyMap 2 sEns
      E 0 0 ≠ E 1 1 ∧ 0 < E 0 0 ∧
      S_obs.card = 2 ∧
      IsPartialIsometryMask H ∧
      (∀ t ∈ ({1, 2} : Finset ℕ),
        0 < β t ∧ β t < 1 ∧ 0 < γ t ∧ 0 < ddpmAlphaBar β t ∧ ddpmAlphaBar β t ≤ 1) ∧
      0 < ddpmReverseVar (ddpmAlpha (β 2)) (ddpmAlphaBar β 1) (ddpmAlphaBar β 2) ∧
      0 < σ_y ∧ 0 < σ_e ∧
      thresholds 0 = ⊥ ∧ thresholds (Fin.last 4) = ⊤ ∧ StrictMono thresholds ∧
      l (0, 1) = ⊥ ∧ u (0, 1) = (4 : ℝ) ∧ l (0, 0) = (4 : ℝ) ∧ u (0, 0) = (6 : ℝ) ∧
      (∀ p ∈ S_obs, l p < u p ∧ y p = scalarQuantize thresholds levels (linearObsMap H xTrue 0 p)) ∧
      (linearPosteriorKernel H (γ 1) σ_y (xTEns 0) =ᵐ[
        linearObsKernel H σ_y ∘ₘ
          ProbabilityTheory.multivariateGaussian (xTEns 0)
            (((γ 1) ^ 2) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ))]
        (linearObsKernel H σ_y)†(ProbabilityTheory.multivariateGaussian (xTEns 0)
          (((γ 1) ^ 2) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)))) ∧
      ddpmExactBayesianReverseChain β (linearPosteriorMeasure H (γ 1) σ_y (xTEns 0) y) 2
        (ddpmConditionalMarginalMeasure β 2 (linearPosteriorMeasure H (γ 1) σ_y (xTEns 0) y)) =
        linearPosteriorMeasure H (γ 1) σ_y (xTEns 0) y ∧
      (IsProbabilityMeasure (quantizedPosteriorMeasure S_obs (γ 1) σ_e l u
        (tweedieCleanEstimate (ddpmAlphaBar β 1)
          (gscStep true H β γ σ_e y l u eps_theta 2 (Nat.succ_pos 1) hβ₀ hβ₁
            (xTEns 0) (zEns 0 1)).1
          (eps_theta 1 (gscStep true H β γ σ_e y l u eps_theta 2 (Nat.succ_pos 1) hβ₀ hβ₁
            (xTEns 0) (zEns 0 1)).1))) ∧
        (gscRun true H β γ σ_e y l u eps_theta 2 hβ₀ hβ₁ (xTEns 0) (zEns 0)).1 =
          (gscRun true H β γ σ_e y l u eps_theta 2 hβ₀ hβ₁ (xTEns 0) (zEns 0)).2 ∧
        (gscRun true H β γ σ_e y l u eps_theta 2 hβ₀ hβ₁ (xTEns 0) (zEns 0)).2 =
          ∫ x0, x0 ∂(quantizedPosteriorMeasure S_obs (γ 1) σ_e l u
            (tweedieCleanEstimate (ddpmAlphaBar β 1)
              (gscStep true H β γ σ_e y l u eps_theta 2 (Nat.succ_pos 1) hβ₀ hβ₁
                (xTEns 0) (zEns 0 1)).1
              (eps_theta 1 (gscStep true H β γ σ_e y l u eps_theta 2 (Nat.succ_pos 1) hβ₀ hβ₁
                (xTEns 0) (zEns 0 1)).1)))) ∧
      (gscStep false H β γ σ_y y l u eps_theta 1 le_rfl
        (fun s hs₁ hs₂ ↦ hβ₀ s hs₁ (Nat.le_succ_of_le hs₂))
        (fun s hs₁ hs₂ ↦ hβ₁ s hs₁ (Nat.le_succ_of_le hs₂))
        (xTEns 0) (zEns 0 0)).2 =
        ∫ x0, x0 ∂(linearPosteriorMeasure H (γ 1) σ_y
          (tweedieCleanEstimate (ddpmAlphaBar β 1) (xTEns 0) (eps_theta 1 (xTEns 0))) y) ∧
      0 < V (1, 0) ∧ V (1, 1) = 0 ∧
      0 < maxUncertaintyOn (unobsPixels S_obs) hUnobs V ∧
      (∀ p ∈ unobsPixels S_obs, ∀ c : Fin 3,
        (uncertaintyFeatureVec (unobsPixels S_obs) hUnobs V p).ofLp c ∈ Set.Icc 0 1) ∧
      IsClusterPartition (unobsPixels S_obs) (Finset.univ : Finset (Fin 2)) C ∧
      (activeSelectedBatch V C hC).card = 2 ∧
      Disjoint S_obs (activeSelectedBatch V C hC) ∧
      (updateObservedSet S_obs V C hC).card = 4 ∧
      maskMatrix (updateObservedSet S_obs V C hC) = H + maskMatrix (activeSelectedBatch V C hC) ∧
      psnr 10 2 < psnr 10 1 := by
  let S_src : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun r ↦
    Matrix.of fun i j ↦
      if r = 0 then
        if i = 0 then (if j = 0 then 4 else 2) else 1
      else
        if i = 0 then (if j = 0 then 0 else 1) else (if j = 0 then 3 else 6)
  let F_C : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _r ↦ Matrix.of fun _i _j ↦ 1
  let N_noise : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = j then 1 else 0
  let S_obs : Finset (Fin 2 × Fin 2) := {(0, 0), (0, 1)}
  let β : ℕ → ℝ := fun t ↦ if t = 1 then 1 / 4 else 1 / 5
  let γ : ℕ → ℝ := fun t ↦ if t = 1 then 1 / 2 else 1
  let σ_y : ℝ := 1
  let σ_e : ℝ := 1
  let thresholds : Fin 5 → EReal := ![⊥, (0 : ℝ), (4 : ℝ), (6 : ℝ), ⊤]
  let levels : Fin 4 → ℝ := ![-5, 2, 5, 8]
  let l : Fin 2 × Fin 2 → EReal := fun p ↦ if p = (0, 0) then (4 : ℝ) else ⊥
  let u : Fin 2 × Fin 2 → EReal :=
    fun p ↦ if p = (0, 0) then (6 : ℝ) else if p = (0, 1) then (4 : ℝ) else (1 : ℝ)
  let y : EuclideanSpace ℝ (Fin 2 × Fin 2) :=
    WithLp.toLp 2 fun p ↦ if p = (0, 0) then 5 else if p = (0, 1) then 2 else 0
  let eps_theta : ℕ → EuclideanSpace ℝ (Fin 2 × Fin 2) → EuclideanSpace ℝ (Fin 2 × Fin 2) :=
    fun _t _x ↦ 0
  let xTEns : Fin 2 → EuclideanSpace ℝ (Fin 2 × Fin 2) := fun k ↦
    WithLp.toLp 2 fun p ↦ if p = (1, 0) then if k = 0 then 1 else 5 else 2
  let zEns : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2 × Fin 2) := fun _k _t ↦ 0
  let C : Fin 2 → Finset (Fin 2 × Fin 2) := ![{(1, 0)}, {(1, 1)}]
  have hC : ∀ q : Fin 2, (C q).Nonempty := fun q ↦ by fin_cases q <;> simp [C]
  have hUnobs : (unobsPixels S_obs).Nonempty := ⟨(1, 0), by rw [unobsPixels_apply]; decide⟩
  have hβ₀ : ∀ s, 1 ≤ s → s ≤ 2 → 0 < β s := fun s hs₁ hs₂ ↦ by
    have hs : s = 1 ∨ s = 2 := by omega
    rcases hs with rfl | rfl <;> norm_num [β]
  have hβ₁ : ∀ s, 1 ≤ s → s ≤ 2 → β s < 1 := fun s hs₁ hs₂ ↦ by
    have hs : s = 1 ∨ s = 2 := by omega
    rcases hs with rfl | rfl <;> norm_num [β]
  refine ⟨S_src, F_C, N_noise, S_obs, β, γ, σ_y, σ_e, thresholds, levels, l, u, y, eps_theta,
    xTEns, zEns, C, hC, hUnobs, hβ₀, hβ₁, ?_⟩
  dsimp only
  have hE00 : emFieldMap 2 S_src F_C N_noise 0 0 = 5 := by
    rw [emFieldMap_apply, Fin.sum_univ_two]
    norm_num [S_src, F_C, N_noise]
  have hE01 : emFieldMap 2 S_src F_C N_noise 0 1 = 3 := by
    rw [emFieldMap_apply, Fin.sum_univ_two]
    norm_num [S_src, F_C, N_noise]
  have hE11 : emFieldMap 2 S_src F_C N_noise 1 1 = 8 := by
    rw [emFieldMap_apply, Fin.sum_univ_two]
    norm_num [S_src, F_C, N_noise]
  have hSobs_card : S_obs.card = 2 := by decide
  have hIso : IsPartialIsometryMask (maskMatrix S_obs) := isPartialIsometryMask_maskMatrix S_obs
  have hαBar1 : ddpmAlphaBar β 1 = 3 / 4 := by
    rw [ddpmAlphaBar_succ, ddpmAlphaBar_zero]
    norm_num [β]
  have hαBar2 : ddpmAlphaBar β 2 = 3 / 5 := by
    rw [ddpmAlphaBar_succ, hαBar1]
    norm_num [β]
  have hsched : ∀ t ∈ ({1, 2} : Finset ℕ),
      0 < β t ∧ β t < 1 ∧ 0 < γ t ∧ 0 < ddpmAlphaBar β t ∧ ddpmAlphaBar β t ≤ 1 := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · rw [hαBar1]; norm_num [β, γ]
    · rw [hαBar2]; norm_num [β, γ]
  have hrevVar : 0 < ddpmReverseVar (ddpmAlpha (β 2)) (ddpmAlphaBar β 1) (ddpmAlphaBar β 2) := by
    rw [ddpmReverseVar_def, ddpmAlpha_def, hαBar1, hαBar2]
    norm_num [β]
  have ht0 : thresholds 0 = ⊥ := rfl
  have ht4 : thresholds (Fin.last 4) = ⊤ := rfl
  have ht01 : thresholds 0 < thresholds 1 := EReal.bot_lt_coe 0
  have ht12 : thresholds 1 < thresholds 2 :=
    show ((0 : ℝ) : EReal) < ((4 : ℝ) : EReal) from EReal.coe_lt_coe_iff.mpr (by norm_num)
  have ht23 : thresholds 2 < thresholds 3 :=
    show ((4 : ℝ) : EReal) < ((6 : ℝ) : EReal) from EReal.coe_lt_coe_iff.mpr (by norm_num)
  have ht34 : thresholds 3 < thresholds 4 := EReal.coe_lt_top 6
  have hmono : StrictMono thresholds := by
    intro a b hab
    fin_cases a <;> fin_cases b <;>
      first
      | exact absurd hab (by decide)
      | exact ht01
      | exact ht12
      | exact ht23
      | exact ht34
      | exact ht01.trans ht12
      | exact (ht01.trans ht12).trans ht23
      | exact ((ht01.trans ht12).trans ht23).trans ht34
      | exact ht12.trans ht23
      | exact (ht12.trans ht23).trans ht34
      | exact ht23.trans ht34
  have h01_ne : ((0, 1) : Fin 2 × Fin 2) ≠ (0, 0) := by decide
  have hl01 : l (0, 1) = ⊥ := by simp [l, h01_ne]
  have hu01 : u (0, 1) = (4 : ℝ) := by simp [u, h01_ne]
  have hl00 : l (0, 0) = (4 : ℝ) := by simp [l]
  have hu00 : u (0, 0) = (6 : ℝ) := by simp [u]
  have hlu : ∀ p ∈ S_obs, l p < u p := by
    intro p hp
    simp only [S_obs, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · rw [hl00, hu00]
      exact EReal.coe_lt_coe_iff.mpr (by norm_num)
    · rw [hl01, hu01]
      exact EReal.bot_lt_coe 4
  have hy_quant : ∀ p ∈ S_obs, l p < u p ∧
      y p = scalarQuantize thresholds levels
        (linearObsMap (maskMatrix S_obs) (psdMapToVec (emFieldMap 2 S_src F_C N_noise)) 0 p) := by
    intro p hp
    refine ⟨hlu p hp, ?_⟩
    simp only [S_obs, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · have hlin : linearObsMap (maskMatrix S_obs)
          (psdMapToVec (emFieldMap 2 S_src F_C N_noise)) 0 (0, 0) = 5 := by
        rw [linearObsMap_zero_noise, toEuclideanLin_maskMatrix_apply]
        have hmem00 : ((0, 0) : Fin 2 × Fin 2) ∈ S_obs := by decide
        simp only [hmem00, ↓reduceIte, psdMapToVec_apply, hE00]
      rw [hlin, scalarQuantize_eq_of_inQuantBin hmono levels (b := 2)]
      · norm_num [y, levels]
      · change inQuantBin ((4 : ℝ) : EReal) ((6 : ℝ) : EReal) 5
        rw [inQuantBin_coe_iff]
        norm_num
    · have hlin : linearObsMap (maskMatrix S_obs)
          (psdMapToVec (emFieldMap 2 S_src F_C N_noise)) 0 (0, 1) = 3 := by
        rw [linearObsMap_zero_noise, toEuclideanLin_maskMatrix_apply]
        have hmem01 : ((0, 1) : Fin 2 × Fin 2) ∈ S_obs := by decide
        simp only [hmem01, ↓reduceIte, psdMapToVec_apply, hE01]
      rw [hlin, scalarQuantize_eq_of_inQuantBin hmono levels (b := 1)]
      · norm_num [y, levels]
      · change inQuantBin ((0 : ℝ) : EReal) ((4 : ℝ) : EReal) 3
        rw [inQuantBin_coe_iff]
        norm_num
  have hlin_post := linearPosteriorKernel_ae_eq_posterior (maskMatrix S_obs) (γ 1) one_ne_zero
    (xTEns 0)
  have hrev_chain : ddpmExactBayesianReverseChain β
      (linearPosteriorMeasure (maskMatrix S_obs) (γ 1) σ_y (xTEns 0) y) 2
      (ddpmConditionalMarginalMeasure β 2
        (linearPosteriorMeasure (maskMatrix S_obs) (γ 1) σ_y (xTEns 0) y)) =
      linearPosteriorMeasure (maskMatrix S_obs) (γ 1) σ_y (xTEns 0) y :=
    ddpmExactBayesianReverseChain_eq_posterior
      (fun s hs₁ hs₂ ↦ (hβ₀ s hs₁ hs₂).le)
      (fun s hs₁ hs₂ ↦ (hβ₁ s hs₁ hs₂).le) _
  let x1_0 := (gscStep true (maskMatrix S_obs) β γ σ_e y l u eps_theta 2
    (Nat.succ_pos 1) hβ₀ hβ₁ (xTEns 0) (zEns 0 1)).1
  have hpost0 : IsProbabilityMeasure (quantizedPosteriorMeasure S_obs (γ 1) σ_e l u
      (tweedieCleanEstimate (ddpmAlphaBar β 1) x1_0 (eps_theta 1 x1_0))) :=
    isProbabilityMeasure_quantizedPosteriorMeasure S_obs (γ 1) one_pos l u hlu _
  have hrun_eq :
      (gscRun true (maskMatrix S_obs) β γ σ_e y l u eps_theta 2 hβ₀ hβ₁
        (xTEns 0) (zEns 0)).1 =
      (gscRun true (maskMatrix S_obs) β γ σ_e y l u eps_theta 2 hβ₀ hβ₁
        (xTEns 0) (zEns 0)).2 :=
    gscRun_fst_eq_snd true (maskMatrix S_obs) β γ σ_e y l u eps_theta 2 (Nat.succ_pos 1)
      hβ₀ hβ₁ (xTEns 0) (zEns 0)
  have hmean0 : (gscRun true (maskMatrix S_obs) β γ σ_e y l u eps_theta 2 hβ₀ hβ₁
        (xTEns 0) (zEns 0)).2 =
      ∫ x0, x0 ∂(quantizedPosteriorMeasure S_obs (γ 1) σ_e l u
        (tweedieCleanEstimate (ddpmAlphaBar β 1) x1_0 (eps_theta 1 x1_0))) := by
    rw [gscRun_succ_succ, gscRun_one]
    exact gscStep_quantized_eq_integral_quantizedPosteriorMeasure S_obs β γ one_pos y l u hlu
      eps_theta 1 le_rfl _ _ x1_0 (zEns 0 0)
  have hlmmse : (gscStep false (maskMatrix S_obs) β γ σ_y y l u eps_theta 1 le_rfl
        (fun s hs₁ hs₂ ↦ hβ₀ s hs₁ (Nat.le_succ_of_le hs₂))
        (fun s hs₁ hs₂ ↦ hβ₁ s hs₁ (Nat.le_succ_of_le hs₂))
        (xTEns 0) (zEns 0 0)).2 =
      ∫ x0, x0 ∂(linearPosteriorMeasure (maskMatrix S_obs) (γ 1) σ_y
        (tweedieCleanEstimate (ddpmAlphaBar β 1) (xTEns 0) (eps_theta 1 (xTEns 0))) y) :=
    gscStep_linear_eq_integral_linearPosteriorMeasure hIso β γ one_ne_zero y l u eps_theta 1
      le_rfl _ _ (xTEns 0) (zEns 0 0)
  let sEns := gscEnsembleMaps true (maskMatrix S_obs) β γ σ_e y l u eps_theta 2 2
    hβ₀ hβ₁ xTEns zEns
  let V := uncertaintyMap 2 sEns
  have hsEns_unobs : ∀ (k : Fin 2) (p : Fin 2 × Fin 2), p ∉ S_obs →
      sEns k p =
        (1 / Real.sqrt (3 / 4)) *
          ((ddpmReverseCoeffA (3 / 4) (3 / 5) (1 / 5) * (1 / Real.sqrt (3 / 5)) +
            ddpmReverseCoeffB (4 / 5) (3 / 4) (3 / 5)) * xTEns k p) := by
    intro k p hp
    dsimp only [sEns]
    rw [gscEnsembleMaps_apply,
      gscRun_fst_eq_snd true (maskMatrix S_obs) β γ σ_e y l u eps_theta 2 (Nat.succ_pos 1)
        hβ₀ hβ₁ (xTEns k) (zEns k),
      gscRun_succ_succ, gscRun_one, gscStep_quantized,
      quantizedPosteriorMean_maskMatrix_apply_of_notMem _ _ _ _ _ hp]
    rw [gscStep_def]
    dsimp only [eps_theta, zEns]
    rw [gscPosteriorMean_true, tweedieCleanEstimate_apply, ddpmSamplingStep_apply,
      ddpmReverseMean_apply, quantizedPosteriorMean_maskMatrix_apply_of_notMem _ _ _ _ _ hp,
      tweedieCleanEstimate_apply]
    simp only [PiLp.zero_apply, mul_zero, sub_zero, add_zero]
    have hα2 : ddpmAlpha (β 2) = 4 / 5 := by
      rw [ddpmAlpha_def]
      norm_num [β]
    have hβ2 : β 2 = 1 / 5 := by norm_num [β]
    rw [show (0 + 2 - 1 : ℕ) = 1 from rfl, show (0 + 2 : ℕ) = 2 from rfl, hα2, hαBar1, hαBar2,
      hβ2]
    ring
  have h10_not : ((1, 0) : Fin 2 × Fin 2) ∉ S_obs := by decide
  have h11_not : ((1, 1) : Fin 2 × Fin 2) ∉ S_obs := by decide
  have hc_pos : 0 < (1 / Real.sqrt (3 / 4)) *
      (ddpmReverseCoeffA (3 / 4) (3 / 5) (1 / 5) * (1 / Real.sqrt (3 / 5)) +
        ddpmReverseCoeffB (4 / 5) (3 / 4) (3 / 5)) := by
    rw [ddpmReverseCoeffA_def, ddpmReverseCoeffB_def]
    positivity
  have hV10_pos : 0 < V (1, 0) := by
    dsimp only [V]
    rw [uncertaintyMap_apply, ensemblePosteriorMean_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    have hs0 : sEns 0 (1, 0) =
        ((1 / Real.sqrt (3 / 4)) * (ddpmReverseCoeffA (3 / 4) (3 / 5) (1 / 5) *
          (1 / Real.sqrt (3 / 5)) + ddpmReverseCoeffB (4 / 5) (3 / 4) (3 / 5))) * 1 := by
      rw [hsEns_unobs 0 (1, 0) h10_not]
      simp only [xTEns, ↓reduceIte]
      ring
    have hs1 : sEns 1 (1, 0) =
        ((1 / Real.sqrt (3 / 4)) * (ddpmReverseCoeffA (3 / 4) (3 / 5) (1 / 5) *
          (1 / Real.sqrt (3 / 5)) + ddpmReverseCoeffB (4 / 5) (3 / 4) (3 / 5))) * 5 := by
      rw [hsEns_unobs 1 (1, 0) h10_not]
      have h10_ne : (1 : Fin 2) ≠ 0 := by decide
      simp only [xTEns, ↓reduceIte, h10_ne]
      change _ * ((_ + _) * 5) = _
      ring
    have hdiff_pos : 0 < sEns 1 (1, 0) - sEns 0 (1, 0) :=
      sub_pos.mpr (by rw [hs0, hs1]; exact mul_lt_mul_of_pos_left (by norm_num) hc_pos)
    have hrew : (((2 : ℕ) : ℝ) - 1)⁻¹ *
        ((sEns 0 (1, 0) - ((2 : ℕ) : ℝ)⁻¹ * (sEns 0 (1, 0) + sEns 1 (1, 0))) ^ 2 +
          (sEns 1 (1, 0) - ((2 : ℕ) : ℝ)⁻¹ * (sEns 0 (1, 0) + sEns 1 (1, 0))) ^ 2) =
        (sEns 1 (1, 0) - sEns 0 (1, 0)) ^ 2 / 2 := by
      norm_num
      ring
    rw [hrew]
    positivity
  have hV11_zero : V (1, 1) = 0 := by
    dsimp only [V]
    rw [uncertaintyMap_apply, ensemblePosteriorMean_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    have hs01 : sEns 0 (1, 1) = sEns 1 (1, 1) := by
      rw [hsEns_unobs 0 (1, 1) h11_not, hsEns_unobs 1 (1, 1) h11_not]
      simp [xTEns]
    rw [hs01]
    ring
  have hMax_pos : 0 < maxUncertaintyOn (unobsPixels S_obs) hUnobs V :=
    hV10_pos.trans_le (le_maxUncertaintyOn hUnobs V (by rw [unobsPixels_apply]; decide))
  have hfeat_Icc : ∀ p ∈ unobsPixels S_obs, ∀ c : Fin 3,
      (uncertaintyFeatureVec (unobsPixels S_obs) hUnobs V p).ofLp c ∈ Set.Icc 0 1 := by
    intro p hp c
    fin_cases c
    · exact uncertaintyFeatureVec_coord_zero_mem_Icc le_rfl _ hUnobs _ p
    · exact uncertaintyFeatureVec_coord_one_mem_Icc le_rfl _ hUnobs _ p
    · change (uncertaintyFeatureVec (unobsPixels S_obs) hUnobs V p).ofLp 2 ∈ Set.Icc 0 1
      rw [uncertaintyFeatureVec_coord_two]
      exact normalizedUncertaintyOn_mem_Icc hUnobs hMax_pos hp
        (uncertaintyMap_nonneg le_rfl sEns p)
  have hPart : IsClusterPartition (unobsPixels S_obs) (Finset.univ : Finset (Fin 2)) C := by
    rw [isClusterPartition_iff, unobsPixels_apply]
    refine ⟨by decide, fun k₁ _ k₂ _ hne ↦ ?_⟩
    fin_cases k₁ <;> fin_cases k₂
    · exact absurd rfl hne
    · decide
    · decide
    · exact absurd rfl hne
  have hcard_batch : (activeSelectedBatch V C hC).card = 2 :=
    card_activeSelectedBatch_eq hPart V hC
  have hdisj : Disjoint S_obs (activeSelectedBatch V C hC) :=
    disjoint_activeSelectedBatch_of_isClusterPartition hPart V hC
  have hcard_upd : (updateObservedSet S_obs V C hC).card = 4 := by
    rw [card_updateObservedSet_eq hPart V hC, hSobs_card]
  have hmask_upd : maskMatrix (updateObservedSet S_obs V C hC) =
      maskMatrix S_obs + maskMatrix (activeSelectedBatch V C hC) :=
    (maskMatrix_updateObservedSet hPart V hC).1
  have hpsnr : psnr 10 2 < psnr 10 1 :=
    psnr_strictAntiOn_mse (by norm_num) (by norm_num) (by norm_num)
  refine ⟨by rw [hE00, hE11]; norm_num, by rw [hE00]; norm_num, hSobs_card, hIso, hsched,
    hrevVar, one_pos, one_pos, ht0, ht4, hmono, hl01, hu01, hl00, hu00, hy_quant, hlin_post,
    hrev_chain, ⟨hpost0, hrun_eq, hmean0⟩, hlmmse, hV10_pos, hV11_zero, hMax_pos, hfeat_Icc,
    hPart, hcard_batch, hdisj, hcard_upd, hmask_upd, hpsnr⟩

end Papers.arxiv_2512_20108
