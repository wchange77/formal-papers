module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Flock, Shuigen Liu, Yiqiu Dong, Xin
   T. Tong, "Local MALA-within-Gibbs for Bayesian Image Deblurring with Total Variation Prior",
   arXiv:2409.09810, https://arxiv.org/abs/2409.09810, DOI: https://doi.org/10.1137/24m1694781.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_09810.SmoothedTVCalculus

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Inverse Finite-Difference Moments and Universal `O(√ε)` Smoothing Discrepancy

Analysis of the inverse finite-difference moment `𝔼_π[‖D_α x‖⁻¹]` and the smoothing discrepancy
`𝔼_π[1 - ‖D_α x‖ / √(‖D_α x‖² + ε)]` for the nonsmooth total-variation Bayesian deblurring
posterior on `EuclideanSpace ℝ (Fin n × Fin n)`.

## Main declarations

* `Papers.«arxiv-2409.09810».lintegral_inv_norm_pixelDiffVec_eq_top_of_isBottomRightCorner`,
  `Papers.«arxiv-2409.09810».not_integrable_inv_norm_pixelDiffVec_of_isBottomRightCorner`,
  `Papers.«arxiv-2409.09810».exists_inv_norm_pixelDiffVec_lintegral_top_two_two`: refutation of
  `\label{lem:Inv_Ctrl}` at the bottom-right corner `(n - 1, n - 1)` under zero-boundary finite
  differences, where `‖D_α x‖ = √2 |x_α|` makes `‖D_α x‖⁻¹` non-integrable with `lintegral = ⊤`.
* `Papers.«arxiv-2409.09810».exists_unbounded_inv_norm_pixelDiffVec_interior`: unboundedness of
  the interior inverse moment as the operator column norm grows without a uniform bound `CA`.
* `Papers.«arxiv-2409.09810».integral_inv_norm_pixelDiffVec_le_of_not_isBottomRightCorner`,
  `Papers.«arxiv-2409.09810».exists_integral_inv_norm_pixelDiffVec_le_of_not_isBottomRightCorner`:
  sharp repaired Lemma A.2 (`\label{lem:Inv_Ctrl}`) for every non-corner pixel `α`, with explicit
  dimension-independent bound `1 + 2 * exp((81 / 2) * lam * CA ^ 2 + 12 * δ)`.
* `Papers.«arxiv-2409.09810».one_sub_div_sqrt_add_le`,
  `Papers.«arxiv-2409.09810».integral_one_sub_norm_div_sqrt_le`,
  `Papers.«arxiv-2409.09810».exists_integral_one_sub_norm_div_sqrt_le`: universal `O(√ε)`
  smoothing discrepancy bound (`\label{eq:pf_ref2}`) valid for ALL pixels `α`, including the
  bottom-right corner via a direct 1D marginal antiderivative estimate.

## Source correspondence

* `arXiv:2409.09810` (`final.tex`), Appendix A.1 (`\label{eq:pf_ref2}`, lines 1001–1018) and
  Appendix A.1.2 (`\label{lem:Inv_Ctrl}`, lines 1135–1196).

## Formalization notes

* Under the zero-boundary finite-difference operator `\label{eq:D_def}`, at the bottom-right
  corner pixel `α = (n - 1, n - 1)` both forward differences equal `-x_α`, so `‖D_α x‖ = √2 |x_α|`
  and `𝔼_π[‖D_α x‖⁻¹] = ∞` (`not_integrable_inv_norm_pixelDiffVec_of_isBottomRightCorner`). The
  shear-coordinate bound of `\label{lem:Inv_Ctrl}` holds for all `α ≠ (n - 1, n - 1)` once `A`
  satisfies Moore block sparsity and a uniform block operator-norm bound `CA`
  (`exists_integral_inv_norm_pixelDiffVec_le_of_not_isBottomRightCorner`), and the downstream
  `O(√ε)` discrepancy bound in `\label{eq:pf_ref2}` still holds for every pixel `α`, including the
  bottom-right corner (`exists_integral_one_sub_norm_div_sqrt_le`).
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Matrix NNReal Topology

namespace Papers.arxiv_2409_09810

local notation:max "GridSpace " k:max => EuclideanSpace ℝ (Fin k × Fin k)

/-! ### Private Measure-Preserving Splits, Symmetric-Increment, and Integral Helpers -/

section Helpers

private lemma two_le_exp_add_exp_neg (a : ℝ) : 2 ≤ Real.exp a + Real.exp (-a) := by
  have hmul : Real.exp (-a) * Real.exp a = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  nlinarith [Real.exp_pos a, sq_nonneg (Real.exp a - 1)]

/-- Generic symmetric perturbation lower bound on `exp(-posteriorPotential)` for any shift vector
`v` with bounded forward-operator image `‖A v‖ ≤ K_L` and bounded total variation `TV(v) ≤ K_tv`. -/
private lemma exp_neg_posteriorPotential_symm_add_ge_of_bounds {n : ℕ}
    {lam δ K_L K_tv : ℝ} (hlam : 0 ≤ lam) (hδ : 0 ≤ δ) (hKL : 0 ≤ K_L)
    {A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ} (y x v : GridSpace n)
    (hLv : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A v‖ ≤ K_L) (htv : discreteTV v ≤ K_tv) :
    2 * Real.exp (-((lam / 2) * K_L ^ 2 + δ * K_tv)) *
        Real.exp (-posteriorPotential lam δ A y x) ≤
      Real.exp (-posteriorPotential lam δ A y (x + v)) +
        Real.exp (-posteriorPotential lam δ A y (x - v)) := by
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  let a : ℝ := lam * ⟪y - L x, L v⟫_ℝ
  let C : ℝ := (lam / 2) * K_L ^ 2 + δ * K_tv
  have hLv_sq : ‖L v‖ ^ 2 ≤ K_L ^ 2 := (sq_le_sq₀ (norm_nonneg _) hKL).mpr hLv
  have hlike_add : likelihoodPotential lam A y (x + v) =
      likelihoodPotential lam A y x - a + (lam / 2) * ‖L v‖ ^ 2 := by
    simp only [likelihoodPotential_def, map_add, a]
    rw [show y - (L x + L v) = (y - L x) - L v by abel, norm_sub_sq_real]; ring
  have hlike_sub : likelihoodPotential lam A y (x - v) =
      likelihoodPotential lam A y x + a + (lam / 2) * ‖L v‖ ^ 2 := by
    simp only [likelihoodPotential_def, map_sub, a]
    rw [show y - (L x - L v) = (y - L x) + L v by abel, norm_add_sq_real]; ring
  have hV_add : posteriorPotential lam δ A y (x + v) ≤ posteriorPotential lam δ A y x - a + C := by
    rw [posteriorPotential_apply, posteriorPotential_apply, hlike_add, tvPriorPotential_def,
      tvPriorPotential_def]
    dsimp only [C]
    nlinarith [mul_le_mul_of_nonneg_left hLv_sq (show 0 ≤ lam / 2 by positivity),
      discreteTV_add_le x v]
  have hV_sub : posteriorPotential lam δ A y (x - v) ≤ posteriorPotential lam δ A y x + a + C := by
    rw [posteriorPotential_apply, posteriorPotential_apply, hlike_sub, tvPriorPotential_def,
      tvPriorPotential_def, sub_eq_add_neg]
    have hneg : discreteTV (x + -v) ≤ discreteTV x + discreteTV v := by
      simpa [discreteTV_neg] using discreteTV_add_le x (-v)
    dsimp only [C]
    nlinarith [mul_le_mul_of_nonneg_left hLv_sq (show 0 ≤ lam / 2 by positivity), hneg]
  have he1 : Real.exp (-C) * Real.exp (-posteriorPotential lam δ A y x) * Real.exp a ≤
      Real.exp (-posteriorPotential lam δ A y (x + v)) := by
    rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  have he2 : Real.exp (-C) * Real.exp (-posteriorPotential lam δ A y x) * Real.exp (-a) ≤
      Real.exp (-posteriorPotential lam δ A y (x - v)) := by
    rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  calc 2 * Real.exp (-C) * Real.exp (-posteriorPotential lam δ A y x)
      = Real.exp (-C) * Real.exp (-posteriorPotential lam δ A y x) * 2 := by ring
    _ ≤ Real.exp (-C) * Real.exp (-posteriorPotential lam δ A y x) *
          (Real.exp a + Real.exp (-a)) :=
        mul_le_mul_of_nonneg_left (two_le_exp_add_exp_neg a) (by positivity)
    _ = Real.exp (-C) * Real.exp (-posteriorPotential lam δ A y x) * Real.exp a +
          Real.exp (-C) * Real.exp (-posteriorPotential lam δ A y x) * Real.exp (-a) := by ring
    _ ≤ Real.exp (-posteriorPotential lam δ A y (x + v)) +
          Real.exp (-posteriorPotential lam δ A y (x - v)) := add_le_add he1 he2

/-- Shared symmetric-perturbation bound for a marginal unnormalized density: integrating a
symmetric lower bound over `S ⊆ E` with `volume S = ENNReal.ofReal V_S` (`0 < V_S`) bounds the
marginal `∫⁻ r, p (Φ (w₀, r))` by `ENNReal.ofReal (V_S⁻¹ * exp C) * ∫⁻ x, p x`. -/
private lemma lintegral_marginal_le_of_symm_bound {n : ℕ} {E R : Type*}
    [AddCommGroup E] [MeasureSpace E] [MeasurableAdd₂ E] [MeasurableNeg E]
    [SFinite (volume : Measure E)] [MeasureSpace R] [SFinite (volume : Measure R)]
    {p : GridSpace n → ℝ≥0∞} (hp : Measurable p)
    {Φ : E × R ≃ᵐ GridSpace n} (hΦ : MeasurePreserving Φ (volume.prod volume) volume)
    (hadd : ∀ a : E, MeasurePreserving (a + ·) (volume : Measure E) volume)
    (hneg : MeasurePreserving Neg.neg (volume : Measure E) volume)
    {S : Set E} (hS : MeasurableSet S) {V_S C : ℝ} (hV : 0 < V_S)
    (hvol : (volume : Measure E) S = ENNReal.ofReal V_S)
    (hsymm : ∀ (w₀ : E) (r : R), ∀ u ∈ S,
      ENNReal.ofReal (2 * Real.exp (-C)) * p (Φ (w₀, r)) ≤ p (Φ (w₀ + u, r)) + p (Φ (w₀ - u, r)))
    (w₀ : E) :
    ∫⁻ r, p (Φ (w₀, r)) ∂volume ≤ ENNReal.ofReal (V_S⁻¹ * Real.exp C) * ∫⁻ x, p x ∂volume := by
  have hpΦ : Measurable (fun q : E × R ↦ p (Φ q)) := hp.comp Φ.measurable
  have hslice : ∀ r : R,
      ENNReal.ofReal (V_S * Real.exp (-C)) * p (Φ (w₀, r)) ≤ ∫⁻ w, p (Φ (w, r)) ∂volume := by
    intro r
    have hpr : Measurable (fun w : E ↦ p (Φ (w, r))) :=
      hpΦ.comp (measurable_id.prodMk measurable_const)
    have h1 : ∫⁻ u in S, p (Φ (w₀ + u, r)) ∂volume ≤ ∫⁻ w, p (Φ (w, r)) ∂volume :=
      (setLIntegral_le_lintegral _ _).trans_eq
        ((hadd w₀).lintegral_comp_emb
          (MeasurableEquiv.addLeft w₀).measurableEmbedding (fun w ↦ p (Φ (w, r))))
    have h2 : ∫⁻ u in S, p (Φ (w₀ - u, r)) ∂volume ≤ ∫⁻ w, p (Φ (w, r)) ∂volume := by
      have hmp : MeasurePreserving (fun u : E ↦ w₀ - u) volume volume := by
        simpa only [Function.comp_def, ← sub_eq_add_neg] using (hadd w₀).comp hneg
      exact (setLIntegral_le_lintegral _ _).trans_eq
        (hmp.lintegral_comp_emb (MeasurableEquiv.subLeft w₀).measurableEmbedding
          (fun w ↦ p (Φ (w, r))))
    have hsum : ∫⁻ u in S, (p (Φ (w₀ + u, r)) + p (Φ (w₀ - u, r))) ∂volume ≤
        2 * ∫⁻ w, p (Φ (w, r)) ∂volume := by
      have hadd_m : Measurable (fun u : E ↦ p (Φ (w₀ + u, r))) :=
        hpr.comp (measurable_const.add measurable_id)
      rw [lintegral_add_left hadd_m, two_mul]
      exact add_le_add h1 h2
    have hge : 2 * (ENNReal.ofReal (V_S * Real.exp (-C)) * p (Φ (w₀, r))) ≤
        ∫⁻ u in S, (p (Φ (w₀ + u, r)) + p (Φ (w₀ - u, r))) ∂volume := by
      refine le_trans ?_ (setLIntegral_mono' hS (hsymm w₀ r))
      have hcoeff : 2 * ENNReal.ofReal (V_S * Real.exp (-C)) =
          ENNReal.ofReal (2 * Real.exp (-C)) * ENNReal.ofReal V_S := by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul zero_le_two,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
      rw [setLIntegral_const, hvol, ← mul_assoc, hcoeff, mul_right_comm]
    have hmul2 := mul_le_mul' (le_refl (2 : ℝ≥0∞)⁻¹) (hge.trans hsum)
    rwa [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul,
      ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul] at hmul2
  have h1 : ENNReal.ofReal (V_S * Real.exp (-C)) * ∫⁻ r, p (Φ (w₀, r)) ∂volume ≤
      ∫⁻ x, p x ∂volume := by
    have hm_r : Measurable (fun r : R ↦ p (Φ (w₀, r))) :=
      hpΦ.comp (measurable_const.prodMk measurable_id)
    rw [← lintegral_const_mul _ hm_r]
    refine (lintegral_mono hslice).trans ?_
    rw [← lintegral_prod_symm _ hpΦ.aemeasurable]
    exact (hΦ.lintegral_comp_emb Φ.measurableEmbedding p).le
  have hmul := mul_le_mul' (le_refl (ENNReal.ofReal (V_S⁻¹ * Real.exp C))) h1
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)] at hmul
  have hcancel : V_S⁻¹ * Real.exp C * (V_S * Real.exp (-C)) = 1 := by
    rw [show V_S⁻¹ * Real.exp C * (V_S * Real.exp (-C)) =
      (V_S⁻¹ * V_S) * (Real.exp C * Real.exp (-C)) by ring,
      inv_mul_cancel₀ hV.ne', ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  rwa [hcancel, ENNReal.ofReal_one, one_mul] at hmul

/-- Volume-preserving measurable equivalence splitting off one coordinate `α` of `GridSpace n`. -/
private noncomputable def splitOneEquiv {n : ℕ} (α : Fin n × Fin n) :
    GridSpace n ≃ᵐ ℝ × ({β : Fin n × Fin n // β ≠ α} → ℝ) :=
  ((MeasurableEquiv.toLp 2 (Fin n × Fin n → ℝ)).symm.trans
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ ↦ ℝ) (fun β ↦ β = α))).trans
    (MeasurableEquiv.prodCongr
      (MeasurableEquiv.piUnique (fun _ : {β : Fin n × Fin n // β = α} ↦ ℝ))
      (MeasurableEquiv.refl _))

private lemma splitOneEquiv_symm_apply {n : ℕ} (α : Fin n × Fin n) (t : ℝ)
    (r : {β : Fin n × Fin n // β ≠ α} → ℝ) (β : Fin n × Fin n) :
    ((splitOneEquiv α).symm (t, r)).ofLp β = if h : β = α then t else r ⟨β, h⟩ := by
  change (MeasurableEquiv.piEquivPiSubtypeProd (fun _ ↦ ℝ) (fun β ↦ β = α)).symm
    (fun _ ↦ t, r) β = _
  by_cases h : β = α <;> simp [h]

private lemma splitOneEquiv_symm_add {n : ℕ} (α : Fin n × Fin n) (t u : ℝ)
    (r : {β : Fin n × Fin n // β ≠ α} → ℝ) :
    (splitOneEquiv α).symm (t + u, r) =
      (splitOneEquiv α).symm (t, r) + u • EuclideanSpace.single α (1 : ℝ) := by
  ext β
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single,
    splitOneEquiv_symm_apply]
  by_cases h : β = α
  · subst h; simp
  · simp [h]

private lemma measurePreserving_splitOneEquiv {n : ℕ} (α : Fin n × Fin n) :
    MeasurePreserving (splitOneEquiv α) volume (volume.prod volume) := by
  have h2 : MeasurePreserving
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n × Fin n ↦ ℝ) (fun β ↦ β = α))
      volume (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    convert volume_preserving_piEquivPiSubtypeProd (fun _ : Fin n × Fin n ↦ ℝ) (fun β ↦ β = α)
  exact ((volume_preserving_piUnique (fun _ : {β : Fin n × Fin n // β = α} ↦ ℝ)).prod
    (MeasurePreserving.id volume)).comp
    (h2.comp (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n × Fin n)))

private noncomputable def finTwoToProdEquiv : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.finTwoArrow (α := ℝ))

private lemma measurePreserving_finTwoToProdEquiv :
    MeasurePreserving finTwoToProdEquiv volume (volume.prod volume) := by
  rw [← Measure.volume_eq_prod]
  exact (volume_preserving_finTwoArrow ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))

private noncomputable def finTwoToComplexEquiv : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℂ :=
  finTwoToProdEquiv.trans Complex.measurableEquivRealProd.symm

private lemma norm_finTwoToComplexEquiv (w : EuclideanSpace ℝ (Fin 2)) :
    ‖finTwoToComplexEquiv w‖ = ‖w‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [Complex.sq_norm, Complex.normSq_apply, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  change w.ofLp 0 * w.ofLp 0 + w.ofLp 1 * w.ofLp 1 = w.ofLp 0 ^ 2 + w.ofLp 1 ^ 2; ring

/-- Exact 2D unit-ball polar integral:
`∫⁻ w in ball 0 1, ENNReal.ofReal ‖w‖⁻¹ = ENNReal.ofReal (2π)`. -/
private lemma lintegral_ball_inv_norm_fin_two :
    ∫⁻ w in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, ENNReal.ofReal ‖w‖⁻¹ ∂volume =
      ENNReal.ofReal (2 * Real.pi) := by
  let g : ℂ → ℝ≥0∞ := (Metric.ball (0 : ℂ) 1).indicator (fun z ↦ ENNReal.ofReal ‖z‖⁻¹)
  have hg_meas : Measurable g :=
    (continuous_norm.measurable.inv.ennreal_ofReal).indicator measurableSet_ball
  have hmp_c : MeasurePreserving finTwoToComplexEquiv volume volume :=
    Complex.volume_preserving_equiv_real_prod.symm.comp
      (by rw [Measure.volume_eq_prod]; exact measurePreserving_finTwoToProdEquiv)
  have htrans : ∫⁻ w in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ENNReal.ofReal ‖w‖⁻¹ ∂volume = ∫⁻ z : ℂ, g z ∂volume := by
    rw [← lintegral_indicator measurableSet_ball,
      ← hmp_c.lintegral_comp_emb finTwoToComplexEquiv.measurableEmbedding g]
    refine lintegral_congr fun w ↦ ?_
    simp only [g, Set.indicator, Metric.mem_ball, dist_zero_right, norm_finTwoToComplexEquiv]
  rw [htrans, ← Complex.lintegral_comp_polarCoord_symm g]
  have hpolar_meas : Measurable (fun p : ℝ × ℝ ↦ Complex.polarCoord.symm p) := by
    rw [show (fun p : ℝ × ℝ ↦ Complex.polarCoord.symm p) =
      fun p : ℝ × ℝ ↦ (p.1 : ℂ) * (Real.cos p.2 + Real.sin p.2 * Complex.I) from
      funext Complex.polarCoord_symm_apply]
    exact (by fun_prop : Continuous _).measurable
  have hprod : ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 • g (Complex.polarCoord.symm p)
      ∂volume = ∫⁻ r in Set.Ioi (0 : ℝ), ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
      ENNReal.ofReal r * g (Complex.polarCoord.symm (r, θ)) ∂volume ∂volume := by
    rw [polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod]
    · rfl
    · exact ((continuous_fst.measurable.ennreal_ofReal).mul
        (hg_meas.comp hpolar_meas)).aemeasurable
  rw [hprod]
  have hinner : ∀ r ∈ Set.Ioi (0 : ℝ),
      ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal r * g (Complex.polarCoord.symm (r, θ)) ∂volume =
      (Set.Iio (1 : ℝ)).indicator (fun _ ↦ ENNReal.ofReal (2 * Real.pi)) r := by
    intro r (hr : 0 < r)
    have hnorm : ∀ θ : ℝ, ‖Complex.polarCoord.symm (r, θ)‖ = r := fun θ ↦ by
      rw [Complex.polarCoord_symm_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
      dsimp only
      rw [Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    by_cases hr1 : r < 1
    · have hconst : ∀ θ : ℝ, ENNReal.ofReal r * g (Complex.polarCoord.symm (r, θ)) = 1 :=
        fun θ ↦ by
          simp only [g, Set.indicator_of_mem (show Complex.polarCoord.symm (r, θ) ∈
            Metric.ball (0 : ℂ) 1 by rw [Metric.mem_ball, dist_zero_right, hnorm]; exact hr1),
            hnorm, ← ENNReal.ofReal_mul hr.le, mul_inv_cancel₀ hr.ne', ENNReal.ofReal_one]
      simp only [hconst, setLIntegral_const, one_mul, Real.volume_Ioo, sub_neg_eq_add,
        Set.indicator_of_mem (show r ∈ Set.Iio (1 : ℝ) from hr1)]
      congr 1; ring
    · have hzero : ∀ θ : ℝ, ENNReal.ofReal r * g (Complex.polarCoord.symm (r, θ)) = 0 :=
        fun θ ↦ by
          simp only [g, Set.indicator_of_notMem (show Complex.polarCoord.symm (r, θ) ∉
            Metric.ball (0 : ℂ) 1 by rw [Metric.mem_ball, dist_zero_right, hnorm]; exact hr1),
            mul_zero]
      simp only [hzero, lintegral_zero, Set.indicator_of_notMem (show r ∉ Set.Iio (1 : ℝ) from hr1)]
  rw [setLIntegral_congr_fun measurableSet_Ioi hinner,
    lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
    Set.Iio_inter_Ioi, setLIntegral_const, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one]

/-- Remaining `n² - 2` pixel indices away from `vertShearCoord α` and `horizShearCoord α`. -/
private abbrev RestTwoIdx {n : ℕ} {α : Fin n × Fin n} (hα : ¬ IsBottomRightCorner α) : Type :=
  {γ : {β : Fin n × Fin n // β ≠ vertShearCoord α} //
    γ ≠ ⟨horizShearCoord α, (vertShearCoord_ne_horizShearCoord hα).symm⟩}

/-- Volume-preserving equivalence splitting `GridSpace n` into the two shear coordinates of a
non-corner pixel `α` and the remaining `n² - 2` coordinates. -/
private noncomputable def splitTwoEquiv {n : ℕ} {α : Fin n × Fin n}
    (hα : ¬ IsBottomRightCorner α) :
    GridSpace n ≃ᵐ EuclideanSpace ℝ (Fin 2) × (RestTwoIdx hα → ℝ) :=
  let h' : {β : Fin n × Fin n // β ≠ vertShearCoord α} :=
    ⟨horizShearCoord α, (vertShearCoord_ne_horizShearCoord hα).symm⟩
  let e2 : ({β : Fin n × Fin n // β ≠ vertShearCoord α} → ℝ) ≃ᵐ ℝ × (RestTwoIdx hα → ℝ) :=
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ ↦ ℝ) (fun γ ↦ γ = h')).trans
      (MeasurableEquiv.prodCongr
        (MeasurableEquiv.piUnique (fun _ : {γ // γ = h'} ↦ ℝ)) (MeasurableEquiv.refl _))
  ((splitOneEquiv (vertShearCoord α)).trans ((MeasurableEquiv.refl ℝ).prodCongr e2)).trans
    (MeasurableEquiv.prodAssoc.symm.trans
      (finTwoToProdEquiv.symm.prodCongr (MeasurableEquiv.refl _)))

private lemma splitTwoEquiv_symm_apply {n : ℕ} {α : Fin n × Fin n}
    (hα : ¬ IsBottomRightCorner α) (w : EuclideanSpace ℝ (Fin 2)) (r : RestTwoIdx hα → ℝ)
    (γ : Fin n × Fin n) :
    ((splitTwoEquiv hα).symm (w, r)).ofLp γ =
      if h1 : γ = vertShearCoord α then w.ofLp 0
      else if h2 : γ = horizShearCoord α then w.ofLp 1
      else r ⟨⟨γ, h1⟩, fun heq ↦ h2 (congr_arg Subtype.val heq)⟩ := by
  change ((splitOneEquiv (vertShearCoord α)).symm
    (w.ofLp 0, (MeasurableEquiv.piEquivPiSubtypeProd (fun _ ↦ ℝ)
      (fun x : {β : Fin n × Fin n // β ≠ vertShearCoord α} ↦
        x = ⟨horizShearCoord α, (vertShearCoord_ne_horizShearCoord hα).symm⟩)).symm
      (fun _ ↦ w.ofLp 1, r))).ofLp γ = _
  rw [splitOneEquiv_symm_apply]
  by_cases h1 : γ = vertShearCoord α
  · simp [h1]
  · simp only [h1, ↓reduceDIte]; by_cases h2 : γ = horizShearCoord α <;> simp [h2]

private lemma measurePreserving_splitTwoEquiv_symm {n : ℕ} {α : Fin n × Fin n}
    (hα : ¬ IsBottomRightCorner α) :
    MeasurePreserving (splitTwoEquiv hα).symm (volume.prod volume) volume := by
  let h' : {β : Fin n × Fin n // β ≠ vertShearCoord α} :=
    ⟨horizShearCoord α, (vertShearCoord_ne_horizShearCoord hα).symm⟩
  have he2a : MeasurePreserving
      (MeasurableEquiv.piEquivPiSubtypeProd
        (fun _ : {β : Fin n × Fin n // β ≠ vertShearCoord α} ↦ ℝ) (fun γ ↦ γ = h'))
      volume (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    convert volume_preserving_piEquivPiSubtypeProd
      (fun _ : {β : Fin n × Fin n // β ≠ vertShearCoord α} ↦ ℝ) (fun γ ↦ γ = h')
  have he2 := ((volume_preserving_piUnique (fun _ : {γ // γ = h'} ↦ ℝ)).prod
    (MeasurePreserving.id volume)).comp he2a
  have hfwd : MeasurePreserving (splitTwoEquiv hα) volume (volume.prod volume) :=
    (measurePreserving_finTwoToProdEquiv.symm.prod (MeasurePreserving.id volume)).comp
      ((measurePreserving_prodAssoc (volume : Measure ℝ) (volume : Measure ℝ)
        (volume : Measure (RestTwoIdx hα → ℝ))).symm.comp
        (((MeasurePreserving.id volume).prod he2).comp
          (measurePreserving_splitOneEquiv (vertShearCoord α))))
  exact hfwd.symm

/-- Linear equivalence induced by `nonCornerShearMatrix hα` on `GridSpace n`. -/
private noncomputable def nonCornerShearEquiv {n : ℕ} {α : Fin n × Fin n}
    (hα : ¬ IsBottomRightCorner α) : GridSpace n ≃ₗ[ℝ] GridSpace n :=
  LinearEquiv.ofLinearMap
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (nonCornerShearMatrix hα)).toLinearMap
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (nonCornerShearMatrix hα)⁻¹).toLinearMap
    (by ext x γ
        change (nonCornerShearMatrix hα *ᵥ ((nonCornerShearMatrix hα)⁻¹ *ᵥ x.ofLp)) γ = x.ofLp γ
        rw [Matrix.mulVec_mulVec, nonCornerShearMatrix_mul_inv hα, Matrix.one_mulVec])
    (by ext x γ
        change ((nonCornerShearMatrix hα)⁻¹ *ᵥ (nonCornerShearMatrix hα *ᵥ x.ofLp)) γ = x.ofLp γ
        rw [Matrix.mulVec_mulVec, inv_mul_nonCornerShearMatrix hα, Matrix.one_mulVec])

/-- Unimodular shear-and-split equivalence `(w, r) ↦ T⁻¹ (splitTwoEquiv.symm (w, r))`. -/
private noncomputable def shearSplitEquiv {n : ℕ} {α : Fin n × Fin n}
    (hα : ¬ IsBottomRightCorner α) :
    EuclideanSpace ℝ (Fin 2) × (RestTwoIdx hα → ℝ) ≃ᵐ GridSpace n :=
  (splitTwoEquiv hα).symm.trans
    { toEquiv := (nonCornerShearEquiv hα).symm.toEquiv
      measurable_toFun :=
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (nonCornerShearMatrix hα)⁻¹).continuous.measurable
      measurable_invFun :=
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (nonCornerShearMatrix hα)).continuous.measurable }

private lemma measurePreserving_shearSplitEquiv {n : ℕ} {α : Fin n × Fin n}
    (hα : ¬ IsBottomRightCorner α) :
    MeasurePreserving (shearSplitEquiv hα) (volume.prod volume) volume := by
  have hdet : |LinearMap.det ((nonCornerShearEquiv hα).symm : GridSpace n →ₗ[ℝ] GridSpace n)| =
      1 := by
    let e : (Fin n × Fin n → ℝ) ≃ₗ[ℝ] GridSpace n :=
      (WithLp.linearEquiv 2 ℝ (Fin n × Fin n → ℝ)).symm
    have hconj : ((nonCornerShearEquiv hα).symm : GridSpace n →ₗ[ℝ] GridSpace n) =
        e.toLinearMap.comp ((Matrix.toLin' (nonCornerShearMatrix hα)⁻¹).comp e.symm.toLinearMap) :=
      by ext x γ; rfl
    rw [hconj, LinearMap.det_conj, LinearMap.det_toLin', Matrix.det_nonsing_inv,
      Ring.inverse_eq_inv', abs_inv, abs_det_nonCornerShearMatrix hα, inv_one]
  have hfwd : MeasurePreserving (nonCornerShearEquiv hα) volume volume := by
    have hm : Measurable (nonCornerShearEquiv hα) :=
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (nonCornerShearMatrix hα)).continuous.measurable
    refine ⟨hm, ?_⟩
    ext s hs
    rw [Measure.map_apply hm hs, Measure.addHaar_preimage_linearEquiv volume _ s, hdet,
      ENNReal.ofReal_one, one_mul]
  let mEquiv : GridSpace n ≃ᵐ GridSpace n :=
    { toEquiv := (nonCornerShearEquiv hα).toEquiv
      measurable_toFun :=
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (nonCornerShearMatrix hα)).continuous.measurable
      measurable_invFun :=
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (nonCornerShearMatrix hα)⁻¹).continuous.measurable }
  exact (hfwd.symm mEquiv).comp (measurePreserving_splitTwoEquiv_symm hα)

private lemma pixelDiffVec_shearSplitEquiv {n : ℕ} {α : Fin n × Fin n}
    (hα : ¬ IsBottomRightCorner α) (w : EuclideanSpace ℝ (Fin 2)) (r : RestTwoIdx hα → ℝ) :
    pixelDiffVec α (shearSplitEquiv hα (w, r)) = w := by
  have hmul : nonCornerShearMatrix hα *ᵥ (shearSplitEquiv hα (w, r)).ofLp =
      ((splitTwoEquiv hα).symm (w, r)).ofLp := by
    change nonCornerShearMatrix hα *ᵥ
      ((nonCornerShearMatrix hα)⁻¹ *ᵥ ((splitTwoEquiv hα).symm (w, r)).ofLp) = _
    rw [Matrix.mulVec_mulVec, nonCornerShearMatrix_mul_inv hα, Matrix.one_mulVec]
  ext k; fin_cases k
  · change (pixelDiffVec α (shearSplitEquiv hα (w, r))).ofLp 0 = w.ofLp 0
    rw [← nonCornerShearMatrix_mulVec_vertShearCoord hα, hmul, splitTwoEquiv_symm_apply]; simp
  · change (pixelDiffVec α (shearSplitEquiv hα (w, r))).ofLp 1 = w.ofLp 1
    rw [← nonCornerShearMatrix_mulVec_horizShearCoord hα, hmul, splitTwoEquiv_symm_apply]
    simp [(vertShearCoord_ne_horizShearCoord hα).symm]

private noncomputable def shearShiftVec {n : ℕ} {α : Fin n × Fin n}
    (hα : ¬ IsBottomRightCorner α) (u : EuclideanSpace ℝ (Fin 2)) : GridSpace n :=
  WithLp.toLp 2 ((nonCornerShearMatrix hα)⁻¹ *ᵥ fun γ : Fin n × Fin n ↦
    if γ = vertShearCoord α then u.ofLp 0 else if γ = horizShearCoord α then u.ofLp 1 else 0)

private lemma shearSplitEquiv_add {n : ℕ} {α : Fin n × Fin n}
    (hα : ¬ IsBottomRightCorner α) (w u : EuclideanSpace ℝ (Fin 2)) (r : RestTwoIdx hα → ℝ) :
    shearSplitEquiv hα (w + u, r) = shearSplitEquiv hα (w, r) + shearShiftVec hα u := by
  have hsp : (splitTwoEquiv hα).symm (w + u, r) =
      (splitTwoEquiv hα).symm (w, r) + WithLp.toLp 2 (fun γ : Fin n × Fin n ↦
        if γ = vertShearCoord α then u.ofLp 0 else if γ = horizShearCoord α then u.ofLp 1 else 0) :=
    by ext γ; simp only [PiLp.add_apply, splitTwoEquiv_symm_apply]; split_ifs <;> simp
  change Matrix.toEuclideanCLM (𝕜 := ℝ) (nonCornerShearMatrix hα)⁻¹
      ((splitTwoEquiv hα).symm (w + u, r)) = _
  rw [hsp, map_add]; rfl

private lemma shearSplitEquiv_sub {n : ℕ} {α : Fin n × Fin n}
    (hα : ¬ IsBottomRightCorner α) (w u : EuclideanSpace ℝ (Fin 2)) (r : RestTwoIdx hα → ℝ) :
    shearSplitEquiv hα (w - u, r) = shearSplitEquiv hα (w, r) - shearShiftVec hα u := by
  have hneg : shearShiftVec hα (-u) = -shearShiftVec hα u := by
    have hfun : (fun γ : Fin n × Fin n ↦
        if γ = vertShearCoord α then (-u).ofLp 0
        else if γ = horizShearCoord α then (-u).ofLp 1 else 0) =
        -(fun γ : Fin n × Fin n ↦
          if γ = vertShearCoord α then u.ofLp 0
          else if γ = horizShearCoord α then u.ofLp 1 else 0) := by
      ext γ; simp only [Pi.neg_apply, PiLp.neg_apply]; split_ifs <;> ring
    ext γ
    change ((nonCornerShearMatrix hα)⁻¹ *ᵥ _) γ = -(((nonCornerShearMatrix hα)⁻¹ *ᵥ _) γ)
    rw [hfun, Matrix.mulVec_neg, Pi.neg_apply]
  rw [sub_eq_add_neg, shearSplitEquiv_add hα w (-u) r, hneg, ← sub_eq_add_neg]

/-- `∫⁻ t in Ioc 0 1, ENNReal.ofReal t⁻¹ = ⊤`. -/
private lemma lintegral_Ioc_inv_eq_top :
    ∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal t⁻¹ ∂volume = ⊤ := by
  by_contra hne
  let L : ℝ := (∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal t⁻¹ ∂volume).toReal
  let r : ℝ := Real.exp (-(L + 1))
  have hr_pos : 0 < r := Real.exp_pos _
  have hL_nn : 0 ≤ L := ENNReal.toReal_nonneg
  have hr_le : r ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hint : IntervalIntegrable (fun t : ℝ ↦ t⁻¹) volume r 1 :=
    (continuousOn_inv₀.mono fun t ht ↦ by
      rw [Set.uIcc_of_le hr_le] at ht
      exact ne_of_gt (lt_of_lt_of_le hr_pos ht.1)).intervalIntegrable
  have hlog : ∫ t in r..1, t⁻¹ = L + 1 := by
    rw [integral_inv_of_pos hr_pos zero_lt_one, one_div, Real.log_inv, Real.log_exp]; ring
  have hbound : ENNReal.ofReal (L + 1) ≤ ∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal t⁻¹ ∂volume := by
    rw [← hlog, intervalIntegral.integral_of_le hr_le,
      ofReal_integral_eq_lintegral_ofReal hint.1 ((ae_restrict_iff' measurableSet_Ioc).mpr
        (Filter.Eventually.of_forall fun t ht ↦ inv_nonneg.mpr (lt_trans hr_pos ht.1).le))]
    exact lintegral_mono_set fun t ht ↦ ⟨lt_trans hr_pos ht.1, ht.2⟩
  have hle := ENNReal.toReal_mono hne hbound
  rw [ENNReal.toReal_ofReal (by linarith)] at hle; linarith

end Helpers

/-! ### Section 1: Bottom-Right Corner Divergence Counterexample -/

section CornerDivergence

/-- At the bottom-right corner pixel `α = (n - 1, n - 1)`, the inverse finite-difference norm
`‖pixelDiffVec α x‖⁻¹` has infinite Lebesgue integral under `posteriorMeasure lam δ A y` for every
`0 ≤ lam`, `0 < δ`, `A`, and `y`. -/
theorem lintegral_inv_norm_pixelDiffVec_eq_top_of_isBottomRightCorner {n : ℕ} {lam δ : ℝ}
    (hlam : 0 ≤ lam) (hδ : 0 < δ) (A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ)
    (y : GridSpace n) {α : Fin n × Fin n} (hα : IsBottomRightCorner α) :
    ∫⁻ x, ENNReal.ofReal ‖pixelDiffVec α x‖⁻¹ ∂(posteriorMeasure lam δ A y) = ⊤ := by
  have hf_meas : Measurable (fun x : GridSpace n ↦ ENNReal.ofReal ‖pixelDiffVec α x‖⁻¹) := by
    simp_rw [pixelDiffVec_def]; exact (pixelDiffCLM α).continuous.norm.measurable.inv.ennreal_ofReal
  rw [posteriorMeasure_def, lintegral_normalizedDensityMeasure volume
    (measurable_posteriorDensity lam δ A y) hf_meas]
  suffices hnum : ∫⁻ x, posteriorDensity lam δ A y x *
      ENNReal.ofReal ‖pixelDiffVec α x‖⁻¹ ∂volume = ⊤ by
    rw [hnum, ENNReal.mul_top (ENNReal.inv_ne_zero.mpr
      (lintegral_posteriorDensity_ne_top_of_pos_prior hlam hδ A y))]
  let K : Set (GridSpace n) := {x | ∀ β : Fin n × Fin n, x.ofLp β ∈ Set.Icc (-1 : ℝ) 1}
  let M : ℝ := (lam / 2) * (‖y‖ + ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ * n) ^ 2 +
    δ * (4 * (n : ℝ) * n)
  let c₀ : ℝ := Real.exp (-M)
  have hdens_ge : ∀ x ∈ K, ENNReal.ofReal c₀ ≤ posteriorDensity lam δ A y x := fun x hx ↦ by
    have hxn : ‖x‖ ≤ n := by
      refine (sq_le_sq₀ (norm_nonneg x) (Nat.cast_nonneg n)).mp ?_
      rw [EuclideanSpace.real_norm_sq_eq]
      calc ∑ β : Fin n × Fin n, (x.ofLp β) ^ 2
          ≤ ∑ _β : Fin n × Fin n, (1 : ℝ) := Finset.sum_le_sum fun β _ ↦ by
            nlinarith [(hx β).1, (hx β).2]
        _ = (n : ℝ) ^ 2 := by simp [Nat.cast_mul]; ring
    rw [posteriorDensity_eq_ofReal_exp_neg_posteriorPotential]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have hlike : likelihoodPotential lam A y x ≤
        (lam / 2) * (‖y‖ + ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ * n) ^ 2 := by
      rw [likelihoodPotential_def]
      refine mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr ?_)
        (by positivity)
      calc ‖y - Matrix.toEuclideanCLM (𝕜 := ℝ) A x‖
          ≤ ‖y‖ + ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A x‖ := norm_sub_le _ _
        _ ≤ ‖y‖ + ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ * ‖x‖ :=
            add_le_add_right (ContinuousLinearMap.le_opNorm _ _) _
        _ ≤ ‖y‖ + ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ * n :=
            add_le_add_right (mul_le_mul_of_nonneg_left hxn (norm_nonneg _)) _
    have htv : tvPriorPotential δ x ≤ δ * (4 * (n : ℝ) * n) := by
      rw [tvPriorPotential_def]
      have h1 := abs_discreteTV_sub_le_four_mul x 0
      rw [discreteTV_zero, sub_zero, sub_zero, abs_of_nonneg (discreteTV_nonneg x)] at h1
      exact mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left hxn (by positivity)))
        hδ.le
    rw [posteriorPotential_apply]; dsimp only [M]; linarith
  let S_rest : Set ({β : Fin n × Fin n // β ≠ α} → ℝ) :=
    Set.pi Set.univ fun _ ↦ Set.Icc (-1 : ℝ) 1
  have hS_rest_meas : MeasurableSet S_rest := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hS_rest_ne : volume S_rest ≠ 0 := by
    rw [volume_pi, Measure.pi_pi]
    exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ by rw [Real.volume_Icc]; norm_num
  have hlb : ENNReal.ofReal (c₀ * (Real.sqrt 2)⁻¹) * volume S_rest *
      (∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal t⁻¹ ∂volume) ≤
      ∫⁻ x, posteriorDensity lam δ A y x * ENNReal.ofReal ‖pixelDiffVec α x‖⁻¹ ∂volume := by
    have hpull : ∫⁻ p in Set.Ioc (0 : ℝ) 1 ×ˢ S_rest,
        ENNReal.ofReal (c₀ * (Real.sqrt 2)⁻¹) * ENNReal.ofReal p.1⁻¹ ∂(volume.prod volume) ≤
        ∫⁻ x, posteriorDensity lam δ A y x * ENNReal.ofReal ‖pixelDiffVec α x‖⁻¹ ∂volume := by
      rw [← (measurePreserving_splitOneEquiv α).symm.lintegral_comp_emb
        (splitOneEquiv α).symm.measurableEmbedding
        (fun x ↦ posteriorDensity lam δ A y x * ENNReal.ofReal ‖pixelDiffVec α x‖⁻¹)]
      refine le_trans ?_ (setLIntegral_le_lintegral (Set.Ioc (0 : ℝ) 1 ×ˢ S_rest) _)
      refine setLIntegral_mono' (measurableSet_Ioc.prod hS_rest_meas) fun p hp ↦ ?_
      have hxK : (splitOneEquiv α).symm p ∈ K := fun β ↦ by
        rw [splitOneEquiv_symm_apply]; split_ifs with h
        · exact ⟨by linarith [hp.1.1], hp.1.2⟩
        · exact hp.2 ⟨β, h⟩ (Set.mem_univ _)
      have hnorm : ‖pixelDiffVec α ((splitOneEquiv α).symm p)‖ = Real.sqrt 2 * |p.1| := by
        rw [(pixelDiffVec_of_isBottomRightCorner hα _).2.2, splitOneEquiv_symm_apply]; simp
      rw [ENNReal.ofReal_mul (Real.exp_nonneg _), hnorm, abs_of_pos hp.1.1, mul_inv,
        ENNReal.ofReal_mul (by positivity), mul_assoc]
      exact mul_le_mul' (hdens_ge _ hxK) le_rfl
    refine le_trans ?_ hpull
    rw [← Measure.prod_restrict, lintegral_prod]
    · simp only [lintegral_const, Measure.restrict_apply_univ]
      have hm1 : Measurable (fun x : ℝ ↦
          ENNReal.ofReal (c₀ * (Real.sqrt 2)⁻¹) * ENNReal.ofReal x⁻¹) :=
        measurable_const.mul measurable_inv.ennreal_ofReal
      rw [lintegral_mul_const _ hm1, lintegral_const_mul _ measurable_inv.ennreal_ofReal]
      ring_nf; rfl
    · exact (measurable_const.mul measurable_fst.inv.ennreal_ofReal).aemeasurable
  rw [lintegral_Ioc_inv_eq_top, ENNReal.mul_top
    (mul_ne_zero (ENNReal.ofReal_pos.mpr (by positivity)).ne' hS_rest_ne)] at hlb
  exact top_unique hlb

/-- Refutation of `\label{lem:Inv_Ctrl}` at the bottom-right corner pixel `α = (n - 1, n - 1)`:
`‖pixelDiffVec α x‖⁻¹` has `lintegral = ⊤` and is not integrable under `posteriorMeasure lam δ A y`
for any `0 ≤ lam`, `0 < δ`, `A`, and `y`. -/
theorem not_integrable_inv_norm_pixelDiffVec_of_isBottomRightCorner {n : ℕ} {lam δ : ℝ}
    (hlam : 0 ≤ lam) (hδ : 0 < δ) (A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ)
    (y : GridSpace n) {α : Fin n × Fin n} (hα : IsBottomRightCorner α) :
    (∫⁻ x, ENNReal.ofReal ‖pixelDiffVec α x‖⁻¹ ∂(posteriorMeasure lam δ A y) = ⊤) ∧
      ¬ Integrable (fun x ↦ ‖pixelDiffVec α x‖⁻¹) (posteriorMeasure lam δ A y) := by
  have htop := lintegral_inv_norm_pixelDiffVec_eq_top_of_isBottomRightCorner hlam hδ A y hα
  refine ⟨htop, fun hint ↦ ?_⟩
  have hfin := (hasFiniteIntegral_iff_ofReal
    (Filter.Eventually.of_forall fun _ ↦ inv_nonneg.mpr (norm_nonneg _))).mp hint.hasFiniteIntegral
  rw [htop] at hfin; exact lt_irrefl ⊤ hfin

/-- Concrete `2 × 2` witness (`n = 2`, `m = 1`, `A = 1`, `lam = 1`, `δ = 1`, `y = 0`, `α = (1, 1)`)
where all standing hypotheses of the paper (`0 < lam`, `0 < δ`, `1`-diagonal block dominance of
`Aᵀ * A`, Moore block sparsity with `CA = 1`) hold simultaneously while `‖pixelDiffVec α x‖⁻¹`
has `lintegral = ⊤` and fails to be integrable under `posteriorMeasure`. -/
theorem exists_inv_norm_pixelDiffVec_lintegral_top_two_two :
    let hm : 1 ∣ 2 := by decide
    let A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := 1
    let α : Fin 2 × Fin 2 := (1, 1)
    IsBottomRightCorner α ∧
      IsBlockDiagDominant hm 1 (Aᵀ * A) ∧
      HasMooreBlockSparsity hm A ∧
      (∀ k l, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (matrixBlock hm A k l)‖ ≤ 1) ∧
      (∫⁻ x, ENNReal.ofReal ‖pixelDiffVec α x‖⁻¹ ∂(posteriorMeasure 1 1 A 0) = ⊤) ∧
      ¬ Integrable (fun x ↦ ‖pixelDiffVec α x‖⁻¹) (posteriorMeasure 1 1 A 0) := by
  dsimp only
  have hm : 1 ∣ 2 := by decide
  have hα : IsBottomRightCorner (n := 2) (1, 1) := by simp
  have hdom : IsBlockDiagDominant hm 1
      ((1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)ᵀ * 1) := by
    rw [Matrix.transpose_one, mul_one]
    refine isBlockDiagDominant_of_isSymm hm zero_lt_one Matrix.isSymm_one Matrix.isSymm_one
      (M := (1 : Matrix (Fin (2 / 1) × Fin (2 / 1)) (Fin (2 / 1) × Fin (2 / 1)) ℝ))
      (fun _ ↦ by simp [Matrix.PosSemidef.zero])
      (fun i j hij ↦ by
        rw [matrixBlock_one_of_ne hm hij, map_zero, norm_zero, Matrix.one_apply_ne hij])
      (fun i ↦ by
        rw [Finset.sum_eq_zero fun j hj ↦ Matrix.one_apply_ne (Finset.mem_erase.mp hj).1.symm]
        simp)
  have hmoore : HasMooreBlockSparsity hm (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) := by
    rw [hasMooreBlockSparsity_iff]
    exact fun i j hij ↦ matrixBlock_one_of_ne hm fun h ↦ hij (h ▸ isWithinChebyshevRadius_refl 1 i)
  have hCA : ∀ k l, ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
      (matrixBlock hm (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) k l)‖ ≤ 1 := fun k l ↦ by
    by_cases hkl : k = l
    · subst hkl
      have h1 : matrixBlock hm (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) k k = 1 := by
        ext u v; simp [matrixBlock_apply, Matrix.one_apply]
      rw [h1, map_one]; exact ContinuousLinearMap.norm_id_le
    · rw [matrixBlock_one_of_ne hm hkl, map_zero, norm_zero]; exact zero_le_one
  have hdiv := not_integrable_inv_norm_pixelDiffVec_of_isBottomRightCorner
    zero_le_one zero_lt_one (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) 0 hα
  exact ⟨hα, hdom, hmoore, hCA, hdiv.1, hdiv.2⟩

end CornerDivergence

/-! ### Section 2: Sharp Repaired Lemma A.2 (`\label{lem:Inv_Ctrl}`) for Non-Corner Pixels -/

section RepairedInverseMoment

/-- Sharp repaired Lemma A.2 (`\label{lem:Inv_Ctrl}`) for every non-bottom-right-corner pixel `α`:
`‖pixelDiffVec α x‖⁻¹` is integrable under `posteriorMeasure lam δ A y` with explicit
dimension-independent bound `1 + 2 * Real.exp ((81 / 2) * lam * CA ^ 2 + 12 * δ)`. -/
theorem integral_inv_norm_pixelDiffVec_le_of_not_isBottomRightCorner {n m : ℕ} (hm : m ∣ n)
    {lam δ CA : ℝ} (hlam : 0 ≤ lam) (hδ : 0 < δ) (hCA : 0 ≤ CA)
    {A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ} (hA : HasMooreBlockSparsity hm A)
    (hbound : ∀ k l, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (matrixBlock hm A k l)‖ ≤ CA)
    (y : GridSpace n) {α : Fin n × Fin n} (hα : ¬ IsBottomRightCorner α) :
    Integrable (fun x ↦ ‖pixelDiffVec α x‖⁻¹) (posteriorMeasure lam δ A y) ∧
      ∫ x, ‖pixelDiffVec α x‖⁻¹ ∂(posteriorMeasure lam δ A y) ≤
        1 + 2 * Real.exp ((81 / 2) * lam * CA ^ 2 + 12 * δ) := by
  let p : GridSpace n → ℝ≥0∞ := posteriorDensity lam δ A y
  let Z : ℝ≥0∞ := ∫⁻ x, p x ∂volume
  have hp_meas : Measurable p := measurable_posteriorDensity lam δ A y
  have hZ_pos : 0 < Z := lintegral_posteriorDensity_pos lam δ A y
  have hZ_ne_top : Z ≠ ⊤ := lintegral_posteriorDensity_ne_top_of_pos_prior hlam hδ A y
  let C_exp : ℝ := (81 / 2) * lam * CA ^ 2 + 12 * δ
  let Φ := shearSplitEquiv hα
  have hΦ_mp : MeasurePreserving Φ (volume.prod volume) volume :=
    measurePreserving_shearSplitEquiv hα
  have hpΦ_meas : Measurable (fun q ↦ p (Φ q)) := hp_meas.comp Φ.measurable
  let marg : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ := fun w ↦ ∫⁻ r, p (Φ (w, r)) ∂volume
  have hZ_eq_marg : ∫⁻ w, marg w ∂volume = Z := by
    rw [← lintegral_prod _ hpΦ_meas.aemeasurable]
    exact hΦ_mp.lintegral_comp_emb Φ.measurableEmbedding p
  have hmarg_le : ∀ w₀ : EuclideanSpace ℝ (Fin 2),
      marg w₀ ≤ ENNReal.ofReal (Real.pi⁻¹ * Real.exp C_exp) * Z := by
    refine lintegral_marginal_le_of_symm_bound hp_meas hΦ_mp
      (measurePreserving_add_left volume) (Measure.measurePreserving_neg volume)
      (measurableSet_ball (x := (0 : EuclideanSpace ℝ (Fin 2))) (ε := 1)) Real.pi_pos
      (by rw [EuclideanSpace.volume_ball_fin_two, ENNReal.ofReal_one, one_pow, one_mul]) ?_
    intro w₀ r u hu
    have hu1 : ‖u‖ ≤ 1 := by rw [Metric.mem_ball, dist_zero_right] at hu; exact hu.le
    let L := Matrix.toEuclideanCLM (𝕜 := ℝ) A
    obtain ⟨γ₁, γ₂, c₁, c₂, hc_sum, hv_eq⟩ :=
      exists_two_single_inv_nonCornerShearMatrix_mulVec hα (u.ofLp 0) (u.ofLp 1)
    rw [show (!₂[u.ofLp 0, u.ofLp 1] : EuclideanSpace ℝ (Fin 2)) = u by ext k; fin_cases k <;> rfl]
      at hc_sum
    have hLv : ‖L (shearShiftVec hα u)‖ ≤ 9 * CA := by
      have h1 := hA.norm_col_le hm hbound γ₁
      have h2 := hA.norm_col_le hm hbound γ₂
      calc ‖L (shearShiftVec hα u)‖
          = ‖c₁ • L (EuclideanSpace.single γ₁ 1) + c₂ • L (EuclideanSpace.single γ₂ 1)‖ := by
            rw [shearShiftVec, hv_eq, map_add, map_smul, map_smul]
        _ ≤ |c₁| * ‖L (EuclideanSpace.single γ₁ 1)‖ + |c₂| * ‖L (EuclideanSpace.single γ₂ 1)‖ := by
            simpa only [norm_smul, Real.norm_eq_abs] using
              norm_add_le (c₁ • L (EuclideanSpace.single γ₁ 1))
                (c₂ • L (EuclideanSpace.single γ₂ 1))
        _ ≤ (|c₁| + |c₂|) * (3 * CA) := by
            nlinarith [mul_le_mul_of_nonneg_left h1 (abs_nonneg c₁),
              mul_le_mul_of_nonneg_left h2 (abs_nonneg c₂)]
        _ ≤ (3 * ‖u‖) * (3 * CA) := mul_le_mul_of_nonneg_right hc_sum (by positivity)
        _ ≤ 9 * CA := by nlinarith
    have htv : discreteTV (shearShiftVec hα u) ≤ 12 := by
      have h1 : discreteTV (EuclideanSpace.single γ₁ (1 : ℝ)) ≤ 4 := by
        simpa [discreteTV_def] using sum_norm_pixelDiffVec_single_le γ₁ (1 : ℝ)
      have h2 : discreteTV (EuclideanSpace.single γ₂ (1 : ℝ)) ≤ 4 := by
        simpa [discreteTV_def] using sum_norm_pixelDiffVec_single_le γ₂ (1 : ℝ)
      calc discreteTV (shearShiftVec hα u)
          ≤ |c₁| * discreteTV (EuclideanSpace.single γ₁ 1) +
              |c₂| * discreteTV (EuclideanSpace.single γ₂ 1) := by
            rw [shearShiftVec, hv_eq, ← discreteTV_smul, ← discreteTV_smul]
            exact discreteTV_add_le _ _
        _ ≤ 4 * (|c₁| + |c₂|) := by
            nlinarith [mul_le_mul_of_nonneg_left h1 (abs_nonneg c₁),
              mul_le_mul_of_nonneg_left h2 (abs_nonneg c₂)]
        _ ≤ 12 := by linarith
    simp only [p, posteriorDensity_eq_ofReal_exp_neg_posteriorPotential]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (Real.exp_nonneg _)
      (Real.exp_nonneg _), shearSplitEquiv_add hα w₀ u r, shearSplitEquiv_sub hα w₀ u r]
    refine ENNReal.ofReal_le_ofReal ?_
    have hC : (lam / 2) * (9 * CA) ^ 2 + δ * 12 = C_exp := by dsimp only [C_exp]; ring
    rw [← hC]
    exact exp_neg_posteriorPotential_symm_add_ge_of_bounds hlam hδ.le (by positivity)
      y (Φ (w₀, r)) (shearShiftVec hα u) hLv htv
  have hf_meas : Measurable (fun x : GridSpace n ↦ ENNReal.ofReal ‖pixelDiffVec α x‖⁻¹) := by
    simp_rw [pixelDiffVec_def]; exact (pixelDiffCLM α).continuous.norm.measurable.inv.ennreal_ofReal
  have hlintegral_le :
      ∫⁻ x, ENNReal.ofReal ‖pixelDiffVec α x‖⁻¹ ∂(posteriorMeasure lam δ A y) ≤
        ENNReal.ofReal (1 + 2 * Real.exp C_exp) := by
    rw [posteriorMeasure_def, lintegral_normalizedDensityMeasure volume hp_meas hf_meas]
    have hnum_eq : ∫⁻ x, p x * ENNReal.ofReal ‖pixelDiffVec α x‖⁻¹ ∂volume =
        ∫⁻ w, marg w * ENNReal.ofReal ‖w‖⁻¹ ∂volume := by
      rw [← hΦ_mp.lintegral_comp_emb Φ.measurableEmbedding
        (fun x ↦ p x * ENNReal.ofReal ‖pixelDiffVec α x‖⁻¹)]
      have hmp : Measurable (fun q : EuclideanSpace ℝ (Fin 2) × (RestTwoIdx hα → ℝ) ↦
          p (Φ q) * ENNReal.ofReal ‖pixelDiffVec α (Φ q)‖⁻¹) :=
        hpΦ_meas.mul (hf_meas.comp Φ.measurable)
      rw [lintegral_prod _ hmp.aemeasurable]
      refine lintegral_congr fun w ↦ ?_
      have hm_r : Measurable (fun r : RestTwoIdx hα → ℝ ↦ p (Φ (w, r))) :=
        hpΦ_meas.comp (measurable_const.prodMk measurable_id)
      dsimp only [marg]
      rw [← lintegral_mul_const _ hm_r]
      exact lintegral_congr fun r ↦ by rw [pixelDiffVec_shearSplitEquiv hα w r]
    change Z⁻¹ * ∫⁻ x, p x * ENNReal.ofReal ‖pixelDiffVec α x‖⁻¹ ∂volume ≤ _
    rw [hnum_eq, ← lintegral_add_compl _ (measurableSet_ball (x := (0 : EuclideanSpace ℝ (Fin 2)))
      (ε := 1)), mul_add]
    have hball_part : Z⁻¹ * ∫⁻ w in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        marg w * ENNReal.ofReal ‖w‖⁻¹ ∂volume ≤ ENNReal.ofReal (2 * Real.exp C_exp) := by
      have hm_inv : Measurable (fun w : EuclideanSpace ℝ (Fin 2) ↦ ENNReal.ofReal ‖w‖⁻¹) :=
        continuous_norm.measurable.inv.ennreal_ofReal
      have h1 : ∫⁻ w in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
          marg w * ENNReal.ofReal ‖w‖⁻¹ ∂volume ≤
          (ENNReal.ofReal (Real.pi⁻¹ * Real.exp C_exp) * Z) *
            ∫⁻ w in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
              ENNReal.ofReal ‖w‖⁻¹ ∂volume := by
        rw [← lintegral_const_mul _ hm_inv]
        exact setLIntegral_mono' measurableSet_ball fun w _ ↦ mul_le_mul' (hmarg_le w) le_rfl
      refine (mul_le_mul' (le_refl Z⁻¹) h1).trans ?_
      rw [lintegral_ball_inv_norm_fin_two, ← mul_assoc, mul_comm Z⁻¹,
        mul_assoc (ENNReal.ofReal (Real.pi⁻¹ * Real.exp C_exp)),
        ENNReal.mul_inv_cancel hZ_pos.ne' hZ_ne_top, mul_one, ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (le_of_eq (by field_simp [Real.pi_ne_zero]))
    have hout_part : Z⁻¹ * ∫⁻ w in (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)ᶜ,
        marg w * ENNReal.ofReal ‖w‖⁻¹ ∂volume ≤ 1 := by
      have h1 : ∫⁻ w in (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)ᶜ,
          marg w * ENNReal.ofReal ‖w‖⁻¹ ∂volume ≤ Z := by
        calc ∫⁻ w in (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)ᶜ,
              marg w * ENNReal.ofReal ‖w‖⁻¹ ∂volume
            ≤ ∫⁻ w in (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)ᶜ, marg w ∂volume :=
              setLIntegral_mono' measurableSet_ball.compl fun w hw ↦ by
                have hw1 : 1 ≤ ‖w‖ := by simpa [Metric.mem_ball, dist_zero_right] using hw
                have hinv : ENNReal.ofReal ‖w‖⁻¹ ≤ 1 := by
                  rw [← ENNReal.ofReal_one]
                  exact ENNReal.ofReal_le_ofReal (inv_le_one_of_one_le₀ hw1)
                exact (mul_le_mul' le_rfl hinv).trans_eq (mul_one _)
          _ ≤ ∫⁻ w, marg w ∂volume := setLIntegral_le_lintegral _ _
          _ = Z := hZ_eq_marg
      exact (mul_le_mul' (le_refl Z⁻¹) h1).trans_eq (ENNReal.inv_mul_cancel hZ_pos.ne' hZ_ne_top)
    calc Z⁻¹ * ∫⁻ w in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
            marg w * ENNReal.ofReal ‖w‖⁻¹ ∂volume +
          Z⁻¹ * ∫⁻ w in (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)ᶜ,
            marg w * ENNReal.ofReal ‖w‖⁻¹ ∂volume
        ≤ ENNReal.ofReal (2 * Real.exp C_exp) + 1 := add_le_add hball_part hout_part
      _ = ENNReal.ofReal (1 + 2 * Real.exp C_exp) := by
          rw [add_comm, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity)]
  have hf_aestr : AEStronglyMeasurable (fun x : GridSpace n ↦ ‖pixelDiffVec α x‖⁻¹)
      (posteriorMeasure lam δ A y) := by
    have hm_r : Measurable (fun x : GridSpace n ↦ ‖pixelDiffVec α x‖⁻¹) := by
      simp_rw [pixelDiffVec_def]; exact (pixelDiffCLM α).continuous.norm.measurable.inv
    exact hm_r.aestronglyMeasurable
  refine ⟨⟨hf_aestr, (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ ↦
    inv_nonneg.mpr (norm_nonneg _))).mpr (lt_of_le_of_lt hlintegral_le ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun _ ↦ inv_nonneg.mpr (norm_nonneg _)) hf_aestr]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlintegral_le).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

/-- Dimension-independent repaired Lemma A.2 (`\label{lem:Inv_Ctrl}`): given `0 < lam`, `0 < δ`,
and `0 ≤ CA`, there exists a constant `C_π` depending only on `(lam, CA, δ)` such that for every
`n`, `m ∣ n`, Moore-sparse operator `A` with block operator norms `≤ CA`, observation `y`, and
every non-bottom-right-corner pixel `α`, `‖pixelDiffVec α x‖⁻¹` is integrable with expectation
at most `C_π`. -/
theorem exists_integral_inv_norm_pixelDiffVec_le_of_not_isBottomRightCorner
    {lam δ CA : ℝ} (hlam : 0 < lam) (hδ : 0 < δ) (hCA : 0 ≤ CA) :
    ∃ C_π : ℝ, 0 ≤ C_π ∧
      ∀ {n m : ℕ} (hm : m ∣ n) {A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ},
        HasMooreBlockSparsity hm A →
        (∀ k l, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (matrixBlock hm A k l)‖ ≤ CA) →
        ∀ (y : GridSpace n) (α : Fin n × Fin n), ¬ IsBottomRightCorner α →
          Integrable (fun x ↦ ‖pixelDiffVec α x‖⁻¹) (posteriorMeasure lam δ A y) ∧
            ∫ x, ‖pixelDiffVec α x‖⁻¹ ∂(posteriorMeasure lam δ A y) ≤ C_π :=
  ⟨1 + 2 * Real.exp ((81 / 2) * lam * CA ^ 2 + 12 * δ), by positivity,
    fun hm _ hA hbound y _ hα ↦
      integral_inv_norm_pixelDiffVec_le_of_not_isBottomRightCorner hm hlam.le hδ hCA hA hbound y hα⟩

/-- Without a uniform block/column norm bound `CA` on `A`, even at the interior pixel `α = (0, 0)`
on the `2 × 2` grid (`lam = 1`, `δ = 1`, `y = 0`), the inverse finite-difference expectation
`𝔼_π[‖D_{(0,0)} x‖⁻¹]` is unbounded over positive-definite operators `A = k • 1` as `k → ∞`. -/
theorem exists_unbounded_inv_norm_pixelDiffVec_interior :
    ∀ B : ℝ, ∃ A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ,
      (Aᵀ * A).PosDef ∧
        B < ∫ x, ‖pixelDiffVec (0, 0) x‖⁻¹ ∂(posteriorMeasure 1 1 A 0) := by
  have hm : 1 ∣ 2 := by decide
  have hα0 : ¬ IsBottomRightCorner (n := 2) (0, 0) := by simp
  let I₂ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := 1
  have hmoore_smul : ∀ c : ℝ, HasMooreBlockSparsity hm (c • I₂) := fun c ↦ by
    rw [hasMooreBlockSparsity_iff]; intro i j hij
    rw [matrixBlock_smul, matrixBlock_one_of_ne hm (show i ≠ j from fun h ↦
      hij (h ▸ isWithinChebyshevRadius_refl 1 i)), smul_zero]
  have hCA_smul : ∀ {c : ℝ}, 0 ≤ c → ∀ k l,
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (matrixBlock hm (c • I₂) k l)‖ ≤ c := fun {c} hc k l ↦ by
    by_cases hkl : k = l
    · subst hkl
      have h1 : matrixBlock hm I₂ k k = 1 := by
        ext u v; simp [I₂, matrixBlock_apply, Matrix.one_apply]
      rw [matrixBlock_smul, h1, map_smul, map_one, norm_smul, Real.norm_of_nonneg hc]
      exact (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le hc).trans_eq (mul_one c)
    · rw [matrixBlock_smul, matrixBlock_one_of_ne hm hkl, smul_zero, map_zero, norm_zero]; exact hc
  have hf_m : Measurable (fun x : GridSpace 2 ↦ ENNReal.ofReal ‖pixelDiffVec (0, 0) x‖⁻¹) := by
    simp_rw [pixelDiffVec_def]
    exact (pixelDiffCLM (0, 0)).continuous.norm.measurable.inv.ennreal_ofReal
  let f₀ : GridSpace 2 → ℝ≥0∞ := fun u ↦
    ENNReal.ofReal (Real.exp (-((1 / 2) * ‖u‖ ^ 2 + discreteTV u)) * ‖pixelDiffVec (0, 0) u‖⁻¹)
  have hf₀_meas : Measurable f₀ := by
    have hdiff : Measurable (fun u : GridSpace 2 ↦ ‖pixelDiffVec (0, 0) u‖⁻¹) := by
      simp_rw [pixelDiffVec_def]; exact (pixelDiffCLM (0, 0)).continuous.norm.measurable.inv
    have hexp_m : Measurable (fun u : GridSpace 2 ↦
        Real.exp (-((1 / 2) * ‖u‖ ^ 2 + discreteTV u))) :=
      (Real.continuous_exp.comp
        (((continuous_const.mul (continuous_norm.pow 2)).add continuous_discreteTV).neg)).measurable
    exact (hexp_m.mul hdiff).ennreal_ofReal
  let N₀ : ℝ≥0∞ := ∫⁻ u, f₀ u ∂volume
  have hN₀_pos : 0 < N₀ := by
    rw [lintegral_pos_iff_support hf₀_meas]
    have hsupp : {u : GridSpace 2 | pixelDiffVec (0, 0) u ≠ 0} ⊆ Function.support f₀ := fun u hu ↦
      (ENNReal.ofReal_pos.mpr
        (mul_pos (Real.exp_pos _) (inv_pos.mpr (norm_pos_iff.mpr hu)))).ne'
    have hcompl : volume ({u : GridSpace 2 | pixelDiffVec (0, 0) u ≠ 0}ᶜ) = 0 :=
      measure_mono_null (fun u hu ↦ by
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] at hu ⊢
        exact fun hall ↦ hall (0, 0) hu) (ae_iff.mp (ae_forall_pixelDiffVec_ne_zero 2))
    have hpos_set : 0 < volume {u : GridSpace 2 | pixelDiffVec (0, 0) u ≠ 0} := by
      by_contra h0
      have huniv : volume (Set.univ : Set (GridSpace 2)) = 0 := by
        rw [← Set.union_compl_self {u : GridSpace 2 | pixelDiffVec (0, 0) u ≠ 0}]
        exact measure_union_null (le_antisymm (not_lt.mp h0) bot_le) hcompl
      exact (isOpen_univ.measure_pos volume Set.univ_nonempty).ne' huniv
    exact lt_of_lt_of_le hpos_set (measure_mono hsupp)
  have hN₀_ne_top : N₀ ≠ ⊤ := by
    have hint := (integral_inv_norm_pixelDiffVec_le_of_not_isBottomRightCorner hm zero_le_one
      zero_lt_one zero_le_one (hmoore_smul 1) (hCA_smul zero_le_one) 0 hα0).1
    have hZ_ne := lintegral_posteriorDensity_ne_top_of_pos_prior zero_le_one zero_lt_one
      ((1 : ℝ) • I₂) 0
    have hfin := (hasFiniteIntegral_iff_ofReal
      (Filter.Eventually.of_forall fun _ ↦ inv_nonneg.mpr (norm_nonneg _))).mp
      hint.hasFiniteIntegral
    rw [posteriorMeasure_def, lintegral_normalizedDensityMeasure volume
      (measurable_posteriorDensity 1 1 ((1 : ℝ) • I₂) 0) hf_m] at hfin
    have hmul_lt : ∫⁻ x, posteriorDensity 1 1 ((1 : ℝ) • I₂) 0 x *
        ENNReal.ofReal ‖pixelDiffVec (0, 0) x‖⁻¹ ∂volume < ⊤ := by
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.mul_top (ENNReal.inv_ne_zero.mpr hZ_ne)] at hfin
      exact lt_irrefl ⊤ hfin
    refine (lt_of_le_of_lt (le_of_eq (lintegral_congr fun u ↦ ?_)) hmul_lt).ne
    simp only [f₀, I₂, one_smul, posteriorDensity_eq_ofReal_exp_neg_posteriorPotential,
      posteriorPotential_apply, likelihoodPotential_def, tvPriorPotential_def, map_one,
      one_apply_eq_self, zero_sub, norm_neg, one_mul, ENNReal.ofReal_mul (Real.exp_nonneg _)]
  let D₀ : ℝ≥0∞ := ∫⁻ u : GridSpace 2, ENNReal.ofReal (Real.exp (-((1 / 2) * ‖u‖ ^ 2))) ∂volume
  have hD₀_pos : 0 < D₀ := by
    have hm_g : Measurable (fun u : GridSpace 2 ↦
        ENNReal.ofReal (Real.exp (-((1 / 2) * ‖u‖ ^ 2)))) :=
      (Real.continuous_exp.comp
        ((continuous_const.mul (continuous_norm.pow 2)).neg)).measurable.ennreal_ofReal
    rw [lintegral_pos_iff_support hm_g,
      show Function.support (fun u : GridSpace 2 ↦
        ENNReal.ofReal (Real.exp (-((1 / 2) * ‖u‖ ^ 2)))) = Set.univ from
        Set.eq_univ_of_forall fun u ↦ (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne']
    exact isOpen_univ.measure_pos volume Set.univ_nonempty
  have hD₀_ne_top : D₀ ≠ ⊤ := by
    have h := lintegral_posteriorDensity_ne_top_of_isBlockDiagDominant zero_lt_one
      exists_inv_norm_pixelDiffVec_lintegral_top_two_two.2.1 le_rfl 0
    convert h using 2 with u
    simp [posteriorDensity_eq_ofReal_exp_neg_posteriorPotential, posteriorPotential_apply,
      likelihoodPotential_def, tvPriorPotential_def, one_apply_eq_self]
  have hN₀r_pos : 0 < N₀.toReal := ENNReal.toReal_pos hN₀_pos.ne' hN₀_ne_top
  have hD₀r_pos : 0 < D₀.toReal := ENNReal.toReal_pos hD₀_pos.ne' hD₀_ne_top
  intro B
  let k : ℝ := max 1 (B * D₀.toReal / N₀.toReal + 1)
  have hk1 : 1 ≤ k := le_max_left _ _
  have hk_pos : 0 < k := lt_of_lt_of_le zero_lt_one hk1
  let Ak : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := k • I₂
  refine ⟨Ak, ?_, ?_⟩
  · have hAtA : Akᵀ * Ak = (k ^ 2) • I₂ := by simp [Ak, I₂, Matrix.transpose_smul, sq, mul_smul]
    rw [hAtA]
    have hherm : ((k ^ 2) • I₂).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      exact Matrix.isSymm_one.smul (k ^ 2)
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hherm fun v hv ↦ ?_
    have hv_pos : 0 < ∑ i : Fin 2 × Fin 2, (v i) ^ 2 := by
      have hx : WithLp.toLp 2 v ≠ (0 : GridSpace 2) := fun h0 ↦ hv (congr_arg WithLp.ofLp h0)
      simpa [EuclideanSpace.real_norm_sq_eq] using sq_pos_of_pos (norm_pos_iff.mpr hx)
    have hdot : star v ⬝ᵥ ((k ^ 2) • I₂) *ᵥ v = k ^ 2 * ∑ i : Fin 2 × Fin 2, (v i) ^ 2 := by
      simp only [I₂, star_trivial, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct,
        Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hdot]; exact mul_pos (sq_pos_of_pos hk_pos) hv_pos
  · have hf_aestr : AEStronglyMeasurable (fun x : GridSpace 2 ↦ ‖pixelDiffVec (0, 0) x‖⁻¹)
        (posteriorMeasure 1 1 Ak 0) :=
      (by simp_rw [pixelDiffVec_def]; exact (pixelDiffCLM (0, 0)).continuous.norm.measurable.inv :
        Measurable _).aestronglyMeasurable
    have hfin_k : ∫⁻ x, ENNReal.ofReal ‖pixelDiffVec (0, 0) x‖⁻¹ ∂(posteriorMeasure 1 1 Ak 0) ≠ ⊤ :=
      ((hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ ↦
        inv_nonneg.mpr (norm_nonneg _))).mp
        (integral_inv_norm_pixelDiffVec_le_of_not_isBottomRightCorner hm zero_le_one zero_lt_one
          hk_pos.le (hmoore_smul k) (hCA_smul hk_pos.le) 0 hα0).1.hasFiniteIntegral).ne
    have hmap : Measure.map (fun u : GridSpace 2 ↦ k⁻¹ • u) volume =
        ENNReal.ofReal |k ^ 4| • (volume : Measure (GridSpace 2)) := by
      have h := Measure.map_addHaar_smul (volume : Measure (GridSpace 2)) (inv_ne_zero hk_pos.ne')
      have hfin : Module.finrank ℝ (GridSpace 2) = 4 := by
        simp [finrank_euclideanSpace, Fintype.card_prod]
      rwa [hfin, inv_pow, inv_inv] at h
    let cJ : ℝ≥0∞ := ENNReal.ofReal |k ^ 4|
    have hcJ_pos : cJ ≠ 0 := (ENNReal.ofReal_pos.mpr (abs_pos.mpr (pow_ne_zero 4 hk_pos.ne'))).ne'
    have hAk_u : ∀ u : GridSpace 2, Matrix.toEuclideanCLM (𝕜 := ℝ) Ak (k⁻¹ • u) = u := fun u ↦ by
      simp [Ak, I₂, map_smul, smul_smul, inv_mul_cancel₀ hk_pos.ne']
    have hscale_num : ENNReal.ofReal k * N₀ ≤ cJ * ∫⁻ x, posteriorDensity 1 1 Ak 0 x *
        ENNReal.ofReal ‖pixelDiffVec (0, 0) x‖⁻¹ ∂volume := by
      have hm_prod : Measurable (fun x : GridSpace 2 ↦
          posteriorDensity 1 1 Ak 0 x * ENNReal.ofReal ‖pixelDiffVec (0, 0) x‖⁻¹) :=
        (measurable_posteriorDensity 1 1 Ak 0).mul hf_m
      have h1 := lintegral_map (μ := (volume : Measure (GridSpace 2)))
        hm_prod (measurable_const_smul k⁻¹)
      rw [hmap, lintegral_smul_measure, smul_eq_mul] at h1
      rw [show cJ * ∫⁻ x, posteriorDensity 1 1 Ak 0 x *
          ENNReal.ofReal ‖pixelDiffVec (0, 0) x‖⁻¹ ∂volume =
        ∫⁻ u, posteriorDensity 1 1 Ak 0 (k⁻¹ • u) *
          ENNReal.ofReal ‖pixelDiffVec (0, 0) (k⁻¹ • u)‖⁻¹ ∂volume from h1,
        ← lintegral_const_mul _ hf₀_meas]
      refine lintegral_mono fun u ↦ ?_
      have hdiff_u : ‖pixelDiffVec (0, 0) (k⁻¹ • u)‖⁻¹ = k * ‖pixelDiffVec (0, 0) u‖⁻¹ := by
        rw [pixelDiffVec_def, pixelDiffVec_def, map_smul, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hk_pos.le), mul_inv, inv_inv]
      simp only [f₀, posteriorDensity_eq_ofReal_exp_neg_posteriorPotential,
        posteriorPotential_apply, likelihoodPotential_def, tvPriorPotential_def, hAk_u, zero_sub,
        norm_neg, discreteTV_smul, abs_of_pos (inv_pos.mpr hk_pos), one_mul, hdiff_u]
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← ENNReal.ofReal_mul hk_pos.le]
      refine ENNReal.ofReal_le_ofReal ?_
      have hexp : Real.exp (-((1 / 2) * ‖u‖ ^ 2 + discreteTV u)) ≤
          Real.exp (-((1 / 2) * ‖u‖ ^ 2 + k⁻¹ * discreteTV u)) :=
        Real.exp_le_exp.mpr (by nlinarith [inv_le_one_of_one_le₀ hk1, discreteTV_nonneg u])
      calc k * (Real.exp (-((1 / 2) * ‖u‖ ^ 2 + discreteTV u)) * ‖pixelDiffVec (0, 0) u‖⁻¹)
          = Real.exp (-((1 / 2) * ‖u‖ ^ 2 + discreteTV u)) * (k * ‖pixelDiffVec (0, 0) u‖⁻¹) := by
            ring
        _ ≤ Real.exp (-((1 / 2) * ‖u‖ ^ 2 + k⁻¹ * discreteTV u)) *
              (k * ‖pixelDiffVec (0, 0) u‖⁻¹) :=
            mul_le_mul_of_nonneg_right hexp (by positivity)
    have hscale_den : cJ * ∫⁻ x, posteriorDensity 1 1 Ak 0 x ∂volume ≤ D₀ := by
      have h1 := lintegral_map (μ := (volume : Measure (GridSpace 2)))
        (measurable_posteriorDensity 1 1 Ak 0) (measurable_const_smul k⁻¹)
      rw [hmap, lintegral_smul_measure, smul_eq_mul] at h1
      rw [show cJ * ∫⁻ x, posteriorDensity 1 1 Ak 0 x ∂volume =
        ∫⁻ u, posteriorDensity 1 1 Ak 0 (k⁻¹ • u) ∂volume from h1]
      refine lintegral_mono fun u ↦ ?_
      simp only [posteriorDensity_eq_ofReal_exp_neg_posteriorPotential, posteriorPotential_apply,
        likelihoodPotential_def, tvPriorPotential_def, hAk_u, zero_sub, norm_neg, discreteTV_smul,
        abs_of_pos (inv_pos.mpr hk_pos), one_mul]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
        (by nlinarith [inv_nonneg.mpr hk_pos.le, discreteTV_nonneg u]))
    have hlint_ge : ENNReal.ofReal k * (N₀ / D₀) ≤
        ∫⁻ x, ENNReal.ofReal ‖pixelDiffVec (0, 0) x‖⁻¹ ∂(posteriorMeasure 1 1 Ak 0) := by
      rw [posteriorMeasure_def, lintegral_normalizedDensityMeasure volume
        (measurable_posteriorDensity 1 1 Ak 0) hf_m]
      set Zk := ∫⁻ x, posteriorDensity 1 1 Ak 0 x ∂volume
      set Nk := ∫⁻ x, posteriorDensity 1 1 Ak 0 x *
        ENNReal.ofReal ‖pixelDiffVec (0, 0) x‖⁻¹ ∂volume
      calc ENNReal.ofReal k * (N₀ / D₀)
          = D₀⁻¹ * (ENNReal.ofReal k * N₀) := by rw [div_eq_mul_inv]; ring
        _ ≤ (cJ * Zk)⁻¹ * (cJ * Nk) := mul_le_mul' (ENNReal.inv_le_inv.mpr hscale_den) hscale_num
        _ = Zk⁻¹ * Nk := by
            rw [ENNReal.mul_inv (Or.inl hcJ_pos) (Or.inl ENNReal.ofReal_ne_top), mul_assoc,
              ← mul_assoc Zk⁻¹ cJ Nk, mul_comm Zk⁻¹ cJ, ← mul_assoc cJ⁻¹, ← mul_assoc cJ⁻¹,
              ENNReal.inv_mul_cancel hcJ_pos ENNReal.ofReal_ne_top, one_mul]
    rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ ↦ inv_nonneg.mpr (norm_nonneg _)) hf_aestr]
    have htoReal := ENNReal.toReal_mono hfin_k hlint_ge
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hk_pos.le, ENNReal.toReal_div] at htoReal
    have hB_lt : B < k * (N₀.toReal / D₀.toReal) := by
      have h1 := mul_le_mul_of_nonneg_right (le_max_right 1 (B * D₀.toReal / N₀.toReal + 1))
        (show 0 ≤ N₀.toReal / D₀.toReal by positivity)
      have h2 : (B * D₀.toReal / N₀.toReal + 1) * (N₀.toReal / D₀.toReal) =
          B + N₀.toReal / D₀.toReal := by field_simp [hN₀r_pos.ne', hD₀r_pos.ne']
      linarith [div_pos hN₀r_pos hD₀r_pos]
    exact lt_of_lt_of_le hB_lt htoReal

end RepairedInverseMoment

/-! ### Section 3: Universal `O(√ε)` Smoothing Discrepancy Bound (`\label{eq:pf_ref2}`) -/

section UniversalSmoothingDiscrepancy

/-- Elementary pointwise smoothing discrepancy bound: for `0 < r` and `0 < ε`,
`1 - r / √(r² + ε) ≤ √ε / (2 * r)`. -/
theorem one_sub_div_sqrt_add_le {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    1 - r / Real.sqrt (r ^ 2 + ε) ≤ Real.sqrt ε / (2 * r) := by
  have hrad_pos : 0 < Real.sqrt (r ^ 2 + ε) := Real.sqrt_pos.mpr (by positivity)
  have hsum_pos : 0 < Real.sqrt (r ^ 2 + ε) + r := by positivity
  have hsq : Real.sqrt (r ^ 2 + ε) ^ 2 = r ^ 2 + ε := Real.sq_sqrt (by positivity)
  have hid : 1 - r / Real.sqrt (r ^ 2 + ε) =
      ε / (Real.sqrt (r ^ 2 + ε) * (Real.sqrt (r ^ 2 + ε) + r)) := by
    field_simp [hrad_pos.ne', hsum_pos.ne']; nlinarith [hsq]
  rw [hid, div_le_div_iff₀ (mul_pos hrad_pos hsum_pos) (by positivity)]
  have hamgm : 2 * r * Real.sqrt ε ≤ Real.sqrt (r ^ 2 + ε) * (Real.sqrt (r ^ 2 + ε) + r) := by
    have h1 : 2 * r * Real.sqrt ε ≤ r ^ 2 + ε := by
      nlinarith [sq_nonneg (r - Real.sqrt ε), Real.sq_sqrt hε.le]
    nlinarith [hsq, mul_nonneg hr.le hrad_pos.le]
  nlinarith [Real.sqrt_pos.mpr hε, mul_le_mul_of_nonneg_left hamgm (Real.sqrt_nonneg ε),
    Real.mul_self_sqrt hε.le]

/-- Direct 1D marginal antiderivative bound for the bottom-right corner discrepancy integral:
for `0 < ε`,
`∫⁻ t : ℝ, ENNReal.ofReal (1 - √2 * |t| / √(2 * t² + ε)) ≤ ENNReal.ofReal (√2 * √ε)`. -/
private lemma lintegral_one_sub_sqrt_two_abs_div_le {ε : ℝ} (hε : 0 < ε) :
    ∫⁻ t : ℝ, ENNReal.ofReal (1 - Real.sqrt 2 * |t| / Real.sqrt (2 * t ^ 2 + ε)) ∂volume ≤
      ENNReal.ofReal (Real.sqrt 2 * Real.sqrt ε) := by
  let h : ℝ → ℝ := fun t ↦ 1 - Real.sqrt 2 * |t| / Real.sqrt (2 * t ^ 2 + ε)
  have hpos_rad : ∀ t : ℝ, 0 < 2 * t ^ 2 + ε := fun t ↦
    add_pos_of_nonneg_of_pos (mul_nonneg zero_le_two (sq_nonneg t)) hε
  have hh_nn : ∀ t : ℝ, 0 ≤ h t := fun t ↦ by
    have hrad : Real.sqrt 2 * |t| ≤ Real.sqrt (2 * t ^ 2 + ε) :=
      (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
        (by rw [mul_pow, Real.sq_sqrt zero_le_two, sq_abs, Real.sq_sqrt (hpos_rad t).le]; linarith)
    linarith [(div_le_one (Real.sqrt_pos.mpr (hpos_rad t))).mpr hrad]
  have hh_cont : Continuous h :=
    continuous_const.sub ((continuous_const.mul continuous_abs).div
      (Real.continuous_sqrt.comp ((continuous_const.mul (continuous_pow 2)).add continuous_const))
      fun t ↦ (Real.sqrt_pos.mpr (hpos_rad t)).ne')
  have hIoi : ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (h t) ∂volume ≤
      ENNReal.ofReal (Real.sqrt (ε / 2)) := by
    let g : ℕ → ℝ → ℝ≥0∞ := fun k ↦
      (Set.Ioc (0 : ℝ) (k : ℝ)).indicator (fun t ↦ ENNReal.ofReal (h t))
    have hg_mono : Monotone g := fun a b hab t ↦ by
      dsimp only [g]
      by_cases ht : t ∈ Set.Ioc (0 : ℝ) (a : ℝ)
      · have htb : t ∈ Set.Ioc (0 : ℝ) (b : ℝ) := ⟨ht.1, ht.2.trans (Nat.cast_le.mpr hab)⟩
        rw [Set.indicator_of_mem ht, Set.indicator_of_mem htb]
      · rw [Set.indicator_of_notMem ht]; exact bot_le
    have hsup_eq : (fun t : ℝ ↦ (Set.Ioi (0 : ℝ)).indicator (fun s ↦ ENNReal.ofReal (h s)) t) =
        fun t ↦ ⨆ k : ℕ, g k t := by
      ext t; by_cases ht : 0 < t
      · rw [Set.indicator_of_mem (show t ∈ Set.Ioi (0 : ℝ) from ht)]
        refine le_antisymm ?_ (iSup_le fun k ↦ Set.indicator_le_self _ _ t)
        obtain ⟨k, hk⟩ := exists_nat_ge t
        exact le_iSup_of_le k (le_of_eq (Set.indicator_of_mem (show t ∈ Set.Ioc (0 : ℝ) k from
          ⟨ht, hk⟩) (fun s ↦ ENNReal.ofReal (h s))).symm)
      · rw [Set.indicator_of_notMem (show t ∉ Set.Ioi (0 : ℝ) from ht)]
        symm
        refine ENNReal.iSup_eq_zero.mpr fun k : ℕ ↦ ?_
        exact Set.indicator_of_notMem (fun hk : t ∈ Set.Ioc (0 : ℝ) (k : ℝ) ↦ ht hk.1) _
    rw [← lintegral_indicator measurableSet_Ioi, hsup_eq,
      lintegral_iSup (fun k ↦ (hh_cont.measurable.ennreal_ofReal).indicator measurableSet_Ioc)
        hg_mono]
    refine iSup_le fun k ↦ ?_
    rw [lintegral_indicator measurableSet_Ioc]
    have hF_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) (k : ℝ),
        HasDerivAt (fun s : ℝ ↦ s - Real.sqrt (s ^ 2 + ε / 2)) (h t) t := fun t ht ↦ by
      rw [Set.uIcc_of_le (Nat.cast_nonneg k)] at ht
      have hsq_pos : 0 < t ^ 2 + ε / 2 := by positivity
      have hrad_deriv : HasDerivAt (fun s : ℝ ↦ Real.sqrt (s ^ 2 + ε / 2))
          (t / Real.sqrt (t ^ 2 + ε / 2)) t := by
        have h1 := ((hasDerivAt_pow 2 t).add_const (ε / 2)).sqrt hsq_pos.ne'
        refine h1.congr_deriv ?_
        have hsr : Real.sqrt (t ^ 2 + ε / 2) ≠ 0 := (Real.sqrt_pos.mpr hsq_pos).ne'
        simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
        field_simp [hsr]
      refine ((hasDerivAt_id t).sub hrad_deriv).congr_deriv ?_
      dsimp only [h]
      rw [abs_of_nonneg ht.1,
        show Real.sqrt (2 * t ^ 2 + ε) = Real.sqrt 2 * Real.sqrt (t ^ 2 + ε / 2) by
          rw [← Real.sqrt_mul zero_le_two]; congr 1; ring]
      have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
      have hsr : Real.sqrt (t ^ 2 + ε / 2) ≠ 0 := (Real.sqrt_pos.mpr hsq_pos).ne'
      field_simp [hs2, hsr]
    have hint : IntervalIntegrable h volume (0 : ℝ) (k : ℝ) := hh_cont.intervalIntegrable _ _
    have hle_real : ∫ t in (0 : ℝ)..(k : ℝ), h t ≤ Real.sqrt (ε / 2) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hint]
      have hk_le : (k : ℝ) ≤ Real.sqrt ((k : ℝ) ^ 2 + ε / 2) :=
        (sq_le_sq₀ (Nat.cast_nonneg k) (Real.sqrt_nonneg _)).mp
          (by rw [Real.sq_sqrt (by positivity)]; linarith)
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, zero_sub]
      linarith
    rw [intervalIntegral.integral_of_le (Nat.cast_nonneg k)] at hle_real
    rw [← ofReal_integral_eq_lintegral_ofReal hint.1
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun t _ ↦ hh_nn t))]
    exact ENNReal.ofReal_le_ofReal hle_real
  have hcompl : ∫⁻ t in (Set.Ioi (0 : ℝ))ᶜ, ENNReal.ofReal (h t) ∂volume =
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (h t) ∂volume := by
    have hae : (Set.Ioi (0 : ℝ))ᶜ =ᵐ[volume] Set.Iio (0 : ℝ) := by
      rw [Set.compl_Ioi, ae_eq_set]
      refine ⟨?_, by rw [Set.sdiff_eq_empty.mpr Set.Iio_subset_Iic_self]; simp⟩
      have hdiff : Set.Iic (0 : ℝ) \ Set.Iio (0 : ℝ) = {0} := by
        ext x
        simp only [Set.mem_sdiff, Set.mem_Iic, Set.mem_Iio, Set.mem_singleton_iff, not_lt]
        exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h1 h2, fun h ↦ h ▸ ⟨le_rfl, le_rfl⟩⟩
      rw [hdiff]; exact measure_singleton 0
    rw [setLIntegral_congr hae, ← lintegral_indicator measurableSet_Iio,
      ← lintegral_indicator measurableSet_Ioi,
      ← (Measure.measurePreserving_neg (volume : Measure ℝ)).lintegral_comp_emb
        (MeasurableEquiv.neg ℝ).measurableEmbedding
        ((Set.Iio (0 : ℝ)).indicator fun t ↦ ENNReal.ofReal (h t))]
    refine lintegral_congr fun t ↦ ?_
    change Set.indicator (Set.Iio (0 : ℝ)) (fun s ↦ ENNReal.ofReal (h s)) (-t) = _
    by_cases ht : 0 < t
    · rw [Set.indicator_of_mem (show -t ∈ Set.Iio (0 : ℝ) by simpa using ht),
        Set.indicator_of_mem (show t ∈ Set.Ioi (0 : ℝ) from ht)]; simp [h]
    · rw [Set.indicator_of_notMem (show -t ∉ Set.Iio (0 : ℝ) by simpa using ht),
        Set.indicator_of_notMem (show t ∉ Set.Ioi (0 : ℝ) from ht)]
  rw [← lintegral_add_compl _ measurableSet_Ioi, hcompl, ← two_mul]
  calc 2 * ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (h t) ∂volume
      ≤ 2 * ENNReal.ofReal (Real.sqrt (ε / 2)) := mul_le_mul' le_rfl hIoi
    _ = ENNReal.ofReal (Real.sqrt 2 * Real.sqrt ε) := by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul zero_le_two]
        congr 1
        refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt zero_le_two,
          Real.sq_sqrt hε.le]; ring

/-- Explicit universal `O(√ε)` smoothing discrepancy bound (`\label{eq:pf_ref2}`), valid for EVERY
pixel `α : Fin n × Fin n` (including the bottom-right corner `α = (n - 1, n - 1)`), with the
dimension-independent constant `1 / 2 + Real.exp ((81 / 2) * lam * CA ^ 2 + 12 * δ)`. -/
theorem integral_one_sub_norm_div_sqrt_le {n m : ℕ} (hm : m ∣ n)
    {lam δ CA ε : ℝ} (hlam : 0 ≤ lam) (hδ : 0 < δ) (hCA : 0 ≤ CA) (hε : 0 < ε)
    {A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ} (hA : HasMooreBlockSparsity hm A)
    (hbound : ∀ k l, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (matrixBlock hm A k l)‖ ≤ CA)
    (y : GridSpace n) (α : Fin n × Fin n) :
    ∫ x, (1 - ‖pixelDiffVec α x‖ / Real.sqrt (‖pixelDiffVec α x‖ ^ 2 + ε))
        ∂(posteriorMeasure lam δ A y) ≤
      (1 / 2 + Real.exp ((81 / 2) * lam * CA ^ 2 + 12 * δ)) * Real.sqrt ε := by
  have : IsProbabilityMeasure (posteriorMeasure lam δ A y) :=
    isProbabilityMeasure_posteriorMeasure_of_pos_prior hlam hδ A y
  let f : GridSpace n → ℝ := fun x ↦
    1 - ‖pixelDiffVec α x‖ / Real.sqrt (‖pixelDiffVec α x‖ ^ 2 + ε)
  have hf_nn : ∀ x : GridSpace n, 0 ≤ f x := fun x ↦ by
    have hle : ‖pixelDiffVec α x‖ ≤ Real.sqrt (‖pixelDiffVec α x‖ ^ 2 + ε) :=
      (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
        (by rw [Real.sq_sqrt (by positivity)]; linarith)
    linarith [(div_le_one (Real.sqrt_pos.mpr (by positivity))).mpr hle]
  have hf_cont : Continuous f := by
    rw [show f = fun x ↦ 1 - ‖pixelDiffCLM α x‖ / Real.sqrt (‖pixelDiffCLM α x‖ ^ 2 + ε) by
      ext x; simp [f, pixelDiffVec_def]]
    exact continuous_const.sub ((pixelDiffCLM α).continuous.norm.div
      (Real.continuous_sqrt.comp (((pixelDiffCLM α).continuous.norm.pow 2).add continuous_const))
      fun x ↦ (Real.sqrt_pos.mpr (by positivity)).ne')
  have hf_int : Integrable f (posteriorMeasure lam δ A y) :=
    (integrable_const (1 : ℝ)).mono' hf_cont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (hf_nn x)]
        have hdiv : 0 ≤ ‖pixelDiffVec α x‖ / Real.sqrt (‖pixelDiffVec α x‖ ^ 2 + ε) :=
          div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
        dsimp only [f]; linarith)
  by_cases hα : IsBottomRightCorner α
  · -- Bottom-right corner: 1D marginal density bound + exact 1D antiderivative integral
    let p : GridSpace n → ℝ≥0∞ := posteriorDensity lam δ A y
    let Z : ℝ≥0∞ := ∫⁻ x, p x ∂volume
    have hp_meas : Measurable p := measurable_posteriorDensity lam δ A y
    have hZ_pos : 0 < Z := lintegral_posteriorDensity_pos lam δ A y
    have hZ_ne_top : Z ≠ ⊤ := lintegral_posteriorDensity_ne_top_of_pos_prior hlam hδ A y
    let C₁ : ℝ := (9 / 2) * lam * CA ^ 2 + 4 * δ
    let Ψ := (splitOneEquiv α).symm
    have hΨ_mp : MeasurePreserving Ψ (volume.prod volume) volume :=
      (measurePreserving_splitOneEquiv α).symm
    have hpΨ_meas : Measurable (fun q ↦ p (Ψ q)) := hp_meas.comp Ψ.measurable
    let marg₁ : ℝ → ℝ≥0∞ := fun t ↦ ∫⁻ r, p (Ψ (t, r)) ∂volume
    have hmarg₁_le : ∀ t₀ : ℝ, marg₁ t₀ ≤ ENNReal.ofReal ((1 / 2) * Real.exp C₁) * Z := by
      have h2inv : (2 : ℝ)⁻¹ = 1 / 2 := by norm_num
      rw [← h2inv]
      refine lintegral_marginal_le_of_symm_bound hp_meas hΨ_mp
        (measurePreserving_add_left volume) (Measure.measurePreserving_neg volume)
        (measurableSet_Icc (a := (-1 : ℝ)) (b := 1)) zero_lt_two
        (by rw [Real.volume_Icc, sub_neg_eq_add]; norm_num) ?_
      intro t₀ r u hu
      have hu1 : |u| ≤ 1 := abs_le.mpr hu
      let v : GridSpace n := u • EuclideanSpace.single α (1 : ℝ)
      have hLv : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A v‖ ≤ 3 * CA := by
        calc ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A v‖
            = |u| * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A (EuclideanSpace.single α 1)‖ := by
              rw [show Matrix.toEuclideanCLM (𝕜 := ℝ) A v =
                u • Matrix.toEuclideanCLM (𝕜 := ℝ) A (EuclideanSpace.single α 1) from
                map_smul _ u _, norm_smul, Real.norm_eq_abs]
          _ ≤ 1 * (3 * CA) :=
              mul_le_mul hu1 (hA.norm_col_le hm hbound α) (norm_nonneg _) zero_le_one
          _ = 3 * CA := one_mul _
      have htv : discreteTV v ≤ 4 := by
        have h1 : discreteTV (EuclideanSpace.single α (1 : ℝ)) ≤ 4 := by
          simpa [discreteTV_def] using sum_norm_pixelDiffVec_single_le α (1 : ℝ)
        rw [show v = u • EuclideanSpace.single α 1 from rfl, discreteTV_smul]
        nlinarith [abs_nonneg u, discreteTV_nonneg (EuclideanSpace.single α (1 : ℝ))]
      have hsub_eq : Ψ (t₀ - u, r) = Ψ (t₀, r) - v := by
        rw [sub_eq_add_neg, show Ψ (t₀ + -u, r) =
          Ψ (t₀, r) + (-u) • EuclideanSpace.single α 1 from splitOneEquiv_symm_add α t₀ (-u) r,
          neg_smul, ← sub_eq_add_neg]
      simp only [p, posteriorDensity_eq_ofReal_exp_neg_posteriorPotential]
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (Real.exp_nonneg _)
        (Real.exp_nonneg _), show Ψ (t₀ + u, r) = Ψ (t₀, r) + v from
        splitOneEquiv_symm_add α t₀ u r, hsub_eq]
      refine ENNReal.ofReal_le_ofReal ?_
      have hC : (lam / 2) * (3 * CA) ^ 2 + δ * 4 = C₁ := by dsimp only [C₁]; ring
      rw [← hC]
      exact exp_neg_posteriorPotential_symm_add_ge_of_bounds hlam hδ.le (by positivity)
        y (Ψ (t₀, r)) v hLv htv
    have hlint_le : ∫⁻ x, ENNReal.ofReal (f x) ∂(posteriorMeasure lam δ A y) ≤
        ENNReal.ofReal ((Real.sqrt 2 / 2) * Real.exp C₁ * Real.sqrt ε) := by
      rw [posteriorMeasure_def, lintegral_normalizedDensityMeasure volume hp_meas
        hf_cont.measurable.ennreal_ofReal]
      change Z⁻¹ * ∫⁻ x, p x * ENNReal.ofReal (f x) ∂volume ≤ _
      have hnum_eq : ∫⁻ x, p x * ENNReal.ofReal (f x) ∂volume =
          ∫⁻ t : ℝ, marg₁ t *
            ENNReal.ofReal (1 - Real.sqrt 2 * |t| / Real.sqrt (2 * t ^ 2 + ε)) ∂volume := by
        rw [← hΨ_mp.lintegral_comp_emb Ψ.measurableEmbedding
          (fun x ↦ p x * ENNReal.ofReal (f x))]
        have hmp : Measurable (fun q : ℝ × ({β : Fin n × Fin n // β ≠ α} → ℝ) ↦
            p (Ψ q) * ENNReal.ofReal (f (Ψ q))) :=
          hpΨ_meas.mul (hf_cont.measurable.ennreal_ofReal.comp Ψ.measurable)
        rw [lintegral_prod _ hmp.aemeasurable]
        refine lintegral_congr fun t ↦ ?_
        have hm_r : Measurable (fun r : {β : Fin n × Fin n // β ≠ α} → ℝ ↦ p (Ψ (t, r))) :=
          hpΨ_meas.comp (measurable_const.prodMk measurable_id)
        dsimp only [marg₁]
        rw [← lintegral_mul_const _ hm_r]
        refine lintegral_congr fun r ↦ ?_
        have hnorm : ‖pixelDiffVec α (Ψ (t, r))‖ = Real.sqrt 2 * |t| := by
          rw [(pixelDiffVec_of_isBottomRightCorner hα _).2.2,
            show (Ψ (t, r)).ofLp α = t by rw [splitOneEquiv_symm_apply]; simp]
        simp only [f, hnorm, mul_pow, Real.sq_sqrt zero_le_two, sq_abs]
      rw [hnum_eq]
      have hm1d : Measurable (fun t : ℝ ↦
          ENNReal.ofReal (1 - Real.sqrt 2 * |t| / Real.sqrt (2 * t ^ 2 + ε))) := by
        have hrad_pos : ∀ t : ℝ, 0 < 2 * t ^ 2 + ε := fun t ↦
          add_pos_of_nonneg_of_pos (mul_nonneg zero_le_two (sq_nonneg t)) hε
        exact (continuous_const.sub ((continuous_const.mul continuous_abs).div
          (Real.continuous_sqrt.comp
            ((continuous_const.mul (continuous_pow 2)).add continuous_const))
          fun t ↦ (Real.sqrt_pos.mpr (hrad_pos t)).ne')).measurable.ennreal_ofReal
      have h1 : ∫⁻ t : ℝ, marg₁ t *
            ENNReal.ofReal (1 - Real.sqrt 2 * |t| / Real.sqrt (2 * t ^ 2 + ε)) ∂volume ≤
          (ENNReal.ofReal ((1 / 2) * Real.exp C₁) * Z) *
            ∫⁻ t : ℝ,
              ENNReal.ofReal (1 - Real.sqrt 2 * |t| / Real.sqrt (2 * t ^ 2 + ε)) ∂volume := by
        rw [← lintegral_const_mul _ hm1d]
        exact lintegral_mono fun t ↦ mul_le_mul' (hmarg₁_le t) le_rfl
      refine (mul_le_mul' (le_refl Z⁻¹) h1).trans ?_
      rw [← mul_assoc, mul_comm Z⁻¹, mul_assoc (ENNReal.ofReal ((1 / 2) * Real.exp C₁)),
        ENNReal.mul_inv_cancel hZ_pos.ne' hZ_ne_top, mul_one]
      refine (mul_le_mul' le_rfl (lintegral_one_sub_sqrt_two_abs_div_le hε)).trans ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hf_nn)
      hf_cont.aestronglyMeasurable]
    have hreal := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_le).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
    have hsqrt2_le : Real.sqrt 2 / 2 ≤ 1 := by
      have : Real.sqrt 2 ≤ 2 := (sq_le_sq₀ (Real.sqrt_nonneg 2) zero_le_two).mp
        (by rw [Real.sq_sqrt zero_le_two]; norm_num)
      linarith
    have hexp_le : (Real.sqrt 2 / 2) * Real.exp C₁ ≤
        1 / 2 + Real.exp ((81 / 2) * lam * CA ^ 2 + 12 * δ) := by
      have hC₁_le : C₁ ≤ (81 / 2) * lam * CA ^ 2 + 12 * δ := by
        dsimp only [C₁]; nlinarith [sq_nonneg CA]
      calc (Real.sqrt 2 / 2) * Real.exp C₁
          ≤ 1 * Real.exp C₁ := mul_le_mul_of_nonneg_right hsqrt2_le (Real.exp_nonneg _)
        _ ≤ Real.exp ((81 / 2) * lam * CA ^ 2 + 12 * δ) := by
            rw [one_mul]; exact Real.exp_le_exp.mpr hC₁_le
        _ ≤ 1 / 2 + Real.exp ((81 / 2) * lam * CA ^ 2 + 12 * δ) := by linarith
    exact hreal.trans (mul_le_mul_of_nonneg_right hexp_le (Real.sqrt_nonneg ε))
  · -- Non-corner pixel: `one_sub_div_sqrt_add_le` + repaired Lemma A.2
    obtain ⟨hinv_int, hinv_le⟩ :=
      integral_inv_norm_pixelDiffVec_le_of_not_isBottomRightCorner hm hlam hδ hCA hA hbound y hα
    have hae_pos : ∀ᵐ x ∂(posteriorMeasure lam δ A y), 0 < ‖pixelDiffVec α x‖ := by
      have hae_vol : ∀ᵐ x ∂(volume : Measure (GridSpace n)), 0 < ‖pixelDiffVec α x‖ := by
        filter_upwards [ae_forall_pixelDiffVec_ne_zero n] with x hx
        exact norm_pos_iff.mpr (hx α)
      rw [posteriorMeasure_def, normalizedDensityMeasure_def]
      exact (Measure.smul_absolutelyContinuous.trans
        (withDensity_absolutelyContinuous volume _)) hae_vol
    have hmono : ∫ x, f x ∂(posteriorMeasure lam δ A y) ≤
        ∫ x, (Real.sqrt ε / 2) * ‖pixelDiffVec α x‖⁻¹ ∂(posteriorMeasure lam δ A y) := by
      refine integral_mono_ae hf_int (hinv_int.const_mul (Real.sqrt ε / 2)) ?_
      filter_upwards [hae_pos] with x hx
      calc f x ≤ Real.sqrt ε / (2 * ‖pixelDiffVec α x‖) := one_sub_div_sqrt_add_le hx hε
        _ = (Real.sqrt ε / 2) * ‖pixelDiffVec α x‖⁻¹ := by ring
    calc ∫ x, f x ∂(posteriorMeasure lam δ A y)
        ≤ (Real.sqrt ε / 2) * ∫ x, ‖pixelDiffVec α x‖⁻¹ ∂(posteriorMeasure lam δ A y) := by
          simpa [integral_const_mul] using hmono
      _ ≤ (Real.sqrt ε / 2) * (1 + 2 * Real.exp ((81 / 2) * lam * CA ^ 2 + 12 * δ)) :=
          mul_le_mul_of_nonneg_left hinv_le (by positivity)
      _ = (1 / 2 + Real.exp ((81 / 2) * lam * CA ^ 2 + 12 * δ)) * Real.sqrt ε := by ring

/-- Universal `O(√ε)` smoothing discrepancy bound (`\label{eq:pf_ref2}`): there exists a
dimension-independent constant `C_diff ≥ 0` depending only on `(lam, CA, δ)` such that for every
`n`, `m ∣ n`, Moore-sparse operator `A` with block operator norms `≤ CA`, observation `y`,
smoothing parameter `0 < ε`, and EVERY pixel `α : Fin n × Fin n` (including the bottom-right
corner), `𝔼_π[1 - ‖D_α x‖ / √(‖D_α x‖² + ε)] ≤ C_diff * √ε`. -/
theorem exists_integral_one_sub_norm_div_sqrt_le {lam δ CA : ℝ}
    (hlam : 0 < lam) (hδ : 0 < δ) (hCA : 0 ≤ CA) :
    ∃ C_diff : ℝ, 0 ≤ C_diff ∧
      ∀ {n m : ℕ} (hm : m ∣ n) {A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ},
        HasMooreBlockSparsity hm A →
        (∀ k l, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (matrixBlock hm A k l)‖ ≤ CA) →
        ∀ (y : GridSpace n) {ε : ℝ}, 0 < ε → ∀ (α : Fin n × Fin n),
          ∫ x, (1 - ‖pixelDiffVec α x‖ / Real.sqrt (‖pixelDiffVec α x‖ ^ 2 + ε))
              ∂(posteriorMeasure lam δ A y) ≤ C_diff * Real.sqrt ε :=
  ⟨1 / 2 + Real.exp ((81 / 2) * lam * CA ^ 2 + 12 * δ), by positivity,
    fun hm _ hA hbound y _ hε α ↦
      integral_one_sub_norm_div_sqrt_le hm hlam.le hδ hCA hε hA hbound y α⟩

end UniversalSmoothingDiscrepancy

end Papers.arxiv_2409_09810
