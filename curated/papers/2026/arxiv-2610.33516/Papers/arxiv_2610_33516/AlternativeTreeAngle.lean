module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Zozoulenko, Daniel Falkowski, Thomas
   Cass, Lukas Gonon, "Affine-invariant Cubic Newton with Weak Learners", arXiv:2610.33516 (v1),
   https://arxiv.org/abs/2610.33516. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_33516.TreeAngleBounds
public import TauCeti.Probability.Distributions.ChiSquared.Basic

import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import TauCeti.Probability.Distributions.Gamma.Beta
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Projection
import TauCeti.Probability.Distributions.NoncentralChiSquared.Gaussian
import TauCeti.Probability.Distributions.NoncentralChiSquared.StochasticOrder
import TauCeti.Probability.StochasticOrder

/-!
# Alternative Gaussian Signal-Plus-Noise Alignment Bound

Formalization of `thm:alternative_tree_angle` (Appendix H) from Nikita Zozoulenko, Daniel
Falkowski, Thomas Cass, and Lukas Gonon, *Affine-invariant Cubic Newton with Weak Learners*
(`arXiv:2610.33516v1`), under standard Lean axioms.

## Main declarations

- `IsEmpOrthonormal`, `isEmpOrthonormal_def`, and `isEmpOrthonormal_std`: `H`-orthonormal
  frames in `EmpiricalVec n`.
- `alternative_tree_angle_bound` and `alternative_tree_angle_bound_weakCosineAngle`: chi-squared
  laws, independence of `ε_V` and `ε_⊥`, and noncentral chi-squared stochastic-dominance cosine
  angle lower bound for signal-plus-noise targets `t + ε`.
- `alternative_tree_angle_zero_signal` and `alternative_tree_angle_zero_signal_weakCosineAngle`:
  null-signal `t = 0` Beta law and pointwise lower bound.

## Source correspondence

Reference: `references.tex` (`arXiv:2610.33516v1`).

- `thm:alternative_tree_angle` — `IsEmpOrthonormal`, `alternative_tree_angle_bound`,
  `alternative_tree_angle_bound_weakCosineAngle`, `alternative_tree_angle_zero_signal`, and
  `alternative_tree_angle_zero_signal_weakCosineAngle`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal

noncomputable section

namespace Papers.arxiv_2610_33516

section AlternativeTreeAngle

/-- An `n`-tuple `e : Fin n → EmpiricalVec n` is `H`-orthonormal if
`empMetricInner H (e i) (e j) = if i = j then 1 else 0` for all `i, j : Fin n`. -/
def IsEmpOrthonormal {n : ℕ} (H : EmpiricalVec n →L[ℝ] EmpiricalVec n)
    (e : Fin n → EmpiricalVec n) : Prop :=
  ∀ i j : Fin n, empMetricInner H (e i) (e j) = if i = j then 1 else 0

/-- Unfolding characterization of `IsEmpOrthonormal`. -/
theorem isEmpOrthonormal_def {n : ℕ} (H : EmpiricalVec n →L[ℝ] EmpiricalVec n)
    (e : Fin n → EmpiricalVec n) :
    IsEmpOrthonormal H e ↔
      ∀ i j : Fin n, empMetricInner H (e i) (e j) = if i = j then 1 else 0 := Iff.rfl

/-- Canonical `H`-orthonormal basis of `EmpiricalVec n` induced by `H ^ (-1/2)` and the standard
basis of `EuclideanSpace ℝ (Fin n)`. -/
theorem isEmpOrthonormal_std {n : ℕ} {H : EmpiricalVec n →L[ℝ] EmpiricalVec n}
    (hH : IsStrictlyPositive H) :
    IsEmpOrthonormal H
      (fun i : Fin n ↦
        (H ^ (-(1 / 2 : ℝ))) ((toEuclidean n).symm (EuclideanSpace.single i 1))) := by
  intro i j
  rw [empMetricInner_eq_inner_sqrt hH, sqrt_rpow_neg_half_apply hH, sqrt_rpow_neg_half_apply hH,
    LinearIsometryEquiv.inner_map_map]
  simp only [EuclideanSpace.inner_single_left, PiLp.single_apply, one_mul, RCLike.conj_to_real]

private lemma empMetricProj_add {n : ℕ} (H : EmpiricalVec n →L[ℝ] EmpiricalVec n)
    (V : Submodule ℝ (EmpiricalVec n)) (u v : EmpiricalVec n) :
    empMetricProj H V (u + v) = empMetricProj H V u + empMetricProj H V v := by
  simp only [empMetricProj_def, map_add]

private lemma empMetricProj_of_mem {n : ℕ} {H : EmpiricalVec n →L[ℝ] EmpiricalVec n}
    (hH : IsStrictlyPositive H) {V : Submodule ℝ (EmpiricalVec n)} {t : EmpiricalVec n}
    (ht : t ∈ V) : empMetricProj H V t = t := by
  have hy : CFC.sqrt H t ∈ V.map (CFC.sqrt H).toLinearMap := ⟨t, ht, rfl⟩
  rw [empMetricProj_def, Submodule.starProjection_eq_self_iff.mpr hy, rpow_neg_half_sqrt_apply hH]

private lemma integral_ratio_mono_of_cdf_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X₀ X₁ Y : Ω → ℝ} {μ₀ μ₁ ν : Measure ℝ}
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁] [IsProbabilityMeasure ν]
    (hX₀ : HasLaw X₀ μ₀ P) (hX₁ : HasLaw X₁ μ₁ P) (hY : HasLaw Y ν P)
    (hX₀Y : IndepFun X₀ Y P) (hX₁Y : IndepFun X₁ Y P)
    (hcdf : ∀ z : ℝ, cdf μ₁ z ≤ cdf μ₀ z)
    (hμ₀_nonneg : ∀ᵐ z ∂μ₀, 0 ≤ z) (hν_pos : ∀ᵐ y ∂ν, 0 < y) :
    ∫ ω, X₀ ω / (X₀ ω + Y ω) ∂P ≤ ∫ ω, X₁ ω / (X₁ ω + Y ω) ∂P := by
  let f : ℝ × ℝ → ℝ := fun p ↦ p.1 / (p.1 + p.2)
  have hf_meas : Measurable f := measurable_fst.div (measurable_fst.add measurable_snd)
  have hjoint₀ : HasLaw (fun ω ↦ (X₀ ω, Y ω)) (μ₀.prod ν) P := hX₀Y.hasLaw_prod hX₀ hY
  have hjoint₁ : HasLaw (fun ω ↦ (X₁ ω, Y ω)) (μ₁.prod ν) P := hX₁Y.hasLaw_prod hX₁ hY
  let π := μ₀.quantileCoupling μ₁
  have hπ : TauCeti.IsCoupling π μ₀ μ₁ := μ₀.isCoupling_quantileCoupling μ₁
  let _ : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  let q₀ : (ℝ × ℝ) × ℝ → ℝ × ℝ := fun q ↦ (q.1.1, q.2)
  let q₁ : (ℝ × ℝ) × ℝ → ℝ × ℝ := fun q ↦ (q.1.2, q.2)
  have hq₀_mp : MeasurePreserving q₀ (π.prod ν) (μ₀.prod ν) :=
    hπ.measurePreserving_fst.prod (MeasurePreserving.id ν)
  have hq₁_mp : MeasurePreserving q₁ (π.prod ν) (μ₁.prod ν) :=
    hπ.measurePreserving_snd.prod (MeasurePreserving.id ν)
  have hae_ord : ∀ᵐ q ∂(π.prod ν), 0 ≤ q.1.1 ∧ q.1.1 ≤ q.1.2 ∧ 0 < q.2 := by
    have h1 : ∀ᵐ z ∂π, 0 ≤ z.1 :=
      ae_of_ae_map hπ.measurePreserving_fst.measurable.aemeasurable
        (by rw [hπ.measurePreserving_fst.map_eq]; exact hμ₀_nonneg)
    have h2 : ∀ᵐ z ∂π, z.1 ≤ z.2 := μ₀.ae_fst_le_snd_quantileCoupling μ₁ hcdf
    have h3 : ∀ᵐ q ∂(π.prod ν), 0 ≤ q.1.1 ∧ q.1.1 ≤ q.1.2 :=
      Measure.quasiMeasurePreserving_fst.ae (h1.and h2)
    have h4 : ∀ᵐ q ∂(π.prod ν), 0 < q.2 := Measure.quasiMeasurePreserving_snd.ae hν_pos
    filter_upwards [h3, h4] with q ⟨h1q, h2q⟩ h4q; exact ⟨h1q, h2q, h4q⟩
  have hae_le : ∀ᵐ q ∂(π.prod ν), f (q₀ q) ≤ f (q₁ q) := by
    filter_upwards [hae_ord] with q ⟨h0, h12, hy⟩
    dsimp only [f, q₀, q₁]
    rw [div_le_div_iff₀ (add_pos_of_nonneg_of_pos h0 hy)
      (add_pos_of_nonneg_of_pos (h0.trans h12) hy)]
    nlinarith
  have hint₀ : Integrable (f ∘ q₀) (π.prod ν) := by
    refine Integrable.of_bound (hf_meas.comp hq₀_mp.measurable).aestronglyMeasurable 1 ?_
    filter_upwards [hae_ord] with q ⟨h0, _, hy⟩
    dsimp only [Function.comp_apply, f, q₀]
    rw [Real.norm_of_nonneg (div_nonneg h0 (add_pos_of_nonneg_of_pos h0 hy).le)]
    exact (div_le_one (add_pos_of_nonneg_of_pos h0 hy)).mpr (by linarith)
  have hint₁ : Integrable (f ∘ q₁) (π.prod ν) := by
    refine Integrable.of_bound (hf_meas.comp hq₁_mp.measurable).aestronglyMeasurable 1 ?_
    filter_upwards [hae_ord] with q ⟨h0, h12, hy⟩
    dsimp only [Function.comp_apply, f, q₁]; have h1 : 0 ≤ q.1.2 := h0.trans h12
    rw [Real.norm_of_nonneg (div_nonneg h1 (add_pos_of_nonneg_of_pos h1 hy).le)]
    exact (div_le_one (add_pos_of_nonneg_of_pos h1 hy)).mpr (by linarith)
  calc
    ∫ ω, X₀ ω / (X₀ ω + Y ω) ∂P = ∫ p, f p ∂(μ₀.prod ν) :=
      hjoint₀.integral_comp hf_meas.aestronglyMeasurable
    _ = ∫ q, f (q₀ q) ∂(π.prod ν) := (hq₀_mp.hasLaw.integral_comp hf_meas.aestronglyMeasurable).symm
    _ ≤ ∫ q, f (q₁ q) ∂(π.prod ν) := integral_mono_ae hint₀ hint₁ hae_le
    _ = ∫ p, f p ∂(μ₁.prod ν) := hq₁_mp.hasLaw.integral_comp hf_meas.aestronglyMeasurable
    _ = ∫ ω, X₁ ω / (X₁ ω + Y ω) ∂P :=
      (hjoint₁.integral_comp hf_meas.aestronglyMeasurable).symm

private lemma proj_norm_sq_div_le_empiricalTreeCosine_sq {n p J : ℕ} (x : Fin n → Fin p → ℝ)
    {H : EmpiricalVec n →L[ℝ] EmpiricalVec n} (hH : IsStrictlyPositive H)
    (T : AxisAlignedTree p) (hT_depth : T.depth ≤ J) (u : EmpiricalVec n) :
    empMetricNorm H (empMetricProj H (leafSubspace T x) u) ^ 2 /
        (empMetricNorm H (empMetricProj H (leafSubspace T x) u) ^ 2 +
          empMetricNorm H (u - empMetricProj H (leafSubspace T x) u) ^ 2) ≤
      empiricalTreeCosine J x u H ^ 2 := by
  rw [empMetricNorm_proj_sq_add_sub_sq hH (leafSubspace T x) u]
  by_cases hu : u = 0
  · subst hu; rw [empMetricNorm_zero, zero_pow (by norm_num : 2 ≠ 0), div_zero]
    exact sq_nonneg _
  · rw [← div_pow]
    refine pow_le_pow_left₀ (div_nonneg (empMetricNorm_nonneg H _) (empMetricNorm_nonneg H _)) ?_ 2
    obtain ⟨BT, hBT⟩ := TreeTemplate.exists_template_leafSubspace_eq x T hT_depth
    rw [empiricalTreeCosine_eq_sup_proj hH hu]
    have hproj_BT : empMetricProj H (leafSubspace T x) u =
        empMetricProj H (leafSubspace (BT.toTree x) x) u := by rw [hBT]
    rw [hproj_BT]
    exact Finset.le_sup' (fun B' : TreeTemplate n p J ↦
      empMetricNorm H (empMetricProj H (leafSubspace (B'.toTree x) x) u) /
        empMetricNorm H u) (Finset.mem_univ BT)

private lemma hasLaw_stdGaussian_scaled_noise {n : ℕ}
    {H : EmpiricalVec n →L[ℝ] EmpiricalVec n} (hH : IsStrictlyPositive H)
    {σ : ℝ} (hσ : 0 < σ) {e : Fin n → EmpiricalVec n} (he : IsEmpOrthonormal H e)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Fin n → Ω → ℝ} (hξ_indep : iIndepFun ξ P)
    (hξ_law : ∀ i, HasLaw (ξ i) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    HasLaw (fun ω ↦ σ⁻¹ • toEuclidean n (CFC.sqrt H (∑ i : Fin n, ξ i ω • e i)))
      (stdGaussian (EuclideanSpace ℝ (Fin n))) P := by
  let u_e : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦ toEuclidean n (CFC.sqrt H (e i))
  have hu_on : Orthonormal ℝ u_e := by
    rw [orthonormal_iff_ite]; intro i j; dsimp only [u_e]
    rw [LinearIsometryEquiv.inner_map_map, ← empMetricInner_eq_inner_sqrt hH]; exact he i j
  have hv₀ : Orthonormal ℝ (Set.univ.domRestrict u_e) :=
    hu_on.comp Subtype.val Subtype.val_injective
  obtain ⟨b_e, hb_e⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (by simp) hv₀
  have hξ_scaled_law : ∀ i : Fin n, HasLaw (fun ω ↦ σ⁻¹ * ξ i ω) (gaussianReal 0 1) P := by
    intro i
    have hmap :=
      TauCeti.Probability.gaussianReal_map_const_add_const_mul 0 ⟨σ ^ 2, sq_nonneg σ⟩ 0 σ⁻¹
    have hvar : NNReal.mk ((σ⁻¹) ^ 2) (sq_nonneg _) * ⟨σ ^ 2, sq_nonneg σ⟩ = 1 :=
      Subtype.ext (by
        change (σ⁻¹) ^ 2 * σ ^ 2 = 1; rw [inv_pow]; exact inv_mul_cancel₀ (sq_pos_of_pos hσ).ne')
    have h0 : (fun z : ℝ ↦ 0 + σ⁻¹ * z) = (fun z : ℝ ↦ σ⁻¹ * z) := funext fun z ↦ zero_add _
    have hmap' : Measure.map (fun z : ℝ ↦ σ⁻¹ * z) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) =
        gaussianReal 0 1 := by
      rw [← h0, hmap]; congr 1; · ring
    exact (HasLaw.mk (by fun_prop) hmap').fun_comp (hξ_law i)
  have hpi := (hξ_indep.comp (fun _ z ↦ σ⁻¹ * z) (fun _ ↦ by fun_prop)).hasLaw_pi hξ_scaled_law
  have hsum : HasLaw (fun ω ↦ ∑ i : Fin n, (σ⁻¹ * ξ i ω) • b_e i)
      (stdGaussian (EuclideanSpace ℝ (Fin n))) P :=
    (HasLaw.mk (Finset.measurable_sum _ fun _ _ ↦ by fun_prop).aemeasurable
      (stdGaussian_eq_map_pi_orthonormalBasis b_e).symm).fun_comp hpi
  refine hsum.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only; rw [map_sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, map_smul, smul_smul]
  have hbi : b_e i = u_e i := by simpa [u_e] using hb_e i (Set.mem_univ i)
  rw [hbi]

private lemma indepFun_starProjection_orthogonal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (W : Submodule ℝ E) :
    IndepFun W.starProjection Wᗮ.starProjection (stdGaussian E) := by
  let L : E →L[ℝ] E × E := W.starProjection.prod Wᗮ.starProjection
  have hpair := IsGaussian.hasGaussianLaw_id (μ := stdGaussian E) |>.map_fun L
  refine hpair.indepFun_of_covariance_inner fun x y ↦ ?_
  change cov[fun z : E ↦ ⟪x, W.starProjection z⟫_ℝ, fun z : E ↦ ⟪y, Wᗮ.starProjection z⟫_ℝ;
    stdGaussian E] = 0
  have hx :
      (fun z : E ↦ ⟪x, W.starProjection z⟫_ℝ) = (fun z : E ↦ ⟪W.starProjection x, z⟫_ℝ) := by
    ext z; exact (Submodule.inner_starProjection_left_eq_right W x z).symm
  have hy :
      (fun z : E ↦ ⟪y, Wᗮ.starProjection z⟫_ℝ) = (fun z : E ↦ ⟪Wᗮ.starProjection y, z⟫_ℝ) := by
    ext z; exact (Submodule.inner_starProjection_left_eq_right Wᗮ y z).symm
  rw [hx, hy, ← covarianceBilin_apply_eq_cov IsGaussian.hasGaussianLaw_id.memLp_two,
    covarianceBilin_stdGaussian, innerSL_apply_apply]
  exact Submodule.inner_right_of_mem_orthogonal (W.starProjection_apply_mem x)
    (Wᗮ.starProjection_apply_mem y)

private lemma indepFun_and_chiSquared_of_stdGaussian {n J : ℕ} (hJ : 2 ^ J < n)
    {H : EmpiricalVec n →L[ℝ] EmpiricalVec n} (hH : IsStrictlyPositive H)
    {V : Submodule ℝ (EmpiricalVec n)} (hV_dim : Module.finrank ℝ V = 2 ^ J)
    {σ : ℝ} (hσ : 0 < σ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ε : Ω → EmpiricalVec n}
    (hZ_std : HasLaw (fun ω ↦ σ⁻¹ • toEuclidean n (CFC.sqrt H (ε ω)))
      (stdGaussian (EuclideanSpace ℝ (Fin n))) P) :
    let ε_V : Ω → EmpiricalVec n := fun ω ↦ empMetricProj H V (ε ω)
    let ε_perp : Ω → EmpiricalVec n := fun ω ↦ ε ω - ε_V ω
    HasLaw (fun ω ↦ (σ ^ 2)⁻¹ * empMetricNorm H (ε_V ω) ^ 2)
      (TauCeti.Probability.chiSquaredMeasure ((2 : ℝ) ^ J)) P ∧
    HasLaw (fun ω ↦ (σ ^ 2)⁻¹ * empMetricNorm H (ε_perp ω) ^ 2)
      (TauCeti.Probability.chiSquaredMeasure ((n : ℝ) - (2 : ℝ) ^ J)) P ∧
    IndepFun ε_V ε_perp P := by
  intro ε_V ε_perp
  let Z_std : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ σ⁻¹ • toEuclidean n (CFC.sqrt H (ε ω))
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := V.map (sqrtMetricEquiv hH).toLinearMap
  have hdimW : Module.finrank ℝ W = 2 ^ J := by rw [(sqrtMetricEquiv hH).finrank_map_eq _, hV_dim]
  have hdimW_real : (Module.finrank ℝ W : ℝ) = (2 : ℝ) ^ J := by rw [hdimW]; norm_cast
  have hdimW_orth_real : (Module.finrank ℝ Wᗮ : ℝ) = (n : ℝ) - (2 : ℝ) ^ J := by
    have hsum := Submodule.finrank_add_finrank_orthogonal W
    rw [finrank_euclideanSpace_fin, hdimW] at hsum
    have hsub : Module.finrank ℝ Wᗮ = n - 2 ^ J := by omega
    rw [hsub, Nat.cast_sub hJ.le]; norm_cast
  have hε_eq : ∀ ω : Ω, toEuclidean n (CFC.sqrt H (ε ω)) = σ • Z_std ω := by
    intro ω; dsimp only [Z_std]; rw [smul_smul, mul_inv_cancel₀ hσ.ne', one_smul]
  have hεV_eq : ∀ ω : Ω,
      ε_V ω = (sqrtMetricEquiv hH).symm (σ • W.starProjection (Z_std ω)) := by
    intro ω; apply (sqrtMetricEquiv hH).injective; rw [(sqrtMetricEquiv hH).apply_symm_apply]
    change toEuclidean n (CFC.sqrt H (ε_V ω)) = _
    rw [toEuclidean_sqrt_empMetricProj hH V (ε ω), hε_eq ω, map_smul]
  have hεperp_eq : ∀ ω : Ω,
      ε_perp ω = (sqrtMetricEquiv hH).symm (σ • Wᗮ.starProjection (Z_std ω)) := by
    intro ω; apply (sqrtMetricEquiv hH).injective; rw [(sqrtMetricEquiv hH).apply_symm_apply]
    change toEuclidean n (CFC.sqrt H (ε ω - ε_V ω)) = _
    rw [map_sub, map_sub, hε_eq ω, toEuclidean_sqrt_empMetricProj hH V (ε ω),
      hε_eq ω, map_smul, ← smul_sub, ← Submodule.starProjection_orthogonal_val]
  have hindep_star : IndepFun (fun ω ↦ W.starProjection (Z_std ω))
      (fun ω ↦ Wᗮ.starProjection (Z_std ω)) P := by
    rw [indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop)]
    have h1 : P.map (fun ω ↦ (W.starProjection (Z_std ω), Wᗮ.starProjection (Z_std ω))) =
        (stdGaussian (EuclideanSpace ℝ (Fin n))).map
          (fun z ↦ (W.starProjection z, Wᗮ.starProjection z)) := by
      rw [← hZ_std.map_eq, AEMeasurable.map_map_of_aemeasurable (by fun_prop) hZ_std.aemeasurable]
      rfl
    have h2 : P.map (fun ω ↦ W.starProjection (Z_std ω)) =
        (stdGaussian (EuclideanSpace ℝ (Fin n))).map W.starProjection := by
      rw [← hZ_std.map_eq, AEMeasurable.map_map_of_aemeasurable (by fun_prop) hZ_std.aemeasurable]
      rfl
    have h3 : P.map (fun ω ↦ Wᗮ.starProjection (Z_std ω)) =
        (stdGaussian (EuclideanSpace ℝ (Fin n))).map Wᗮ.starProjection := by
      rw [← hZ_std.map_eq, AEMeasurable.map_map_of_aemeasurable (by fun_prop) hZ_std.aemeasurable]
      rfl
    rw [h1, h2, h3]
    exact (indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop)).mp
      (indepFun_starProjection_orthogonal W)
  have hε_indep : IndepFun ε_V ε_perp P := by
    have hψ_meas : Measurable (fun w : EuclideanSpace ℝ (Fin n) ↦
        (sqrtMetricEquiv hH).symm (σ • w)) :=
      (((H ^ (-(1 / 2 : ℝ))).continuous.comp (toEuclidean n).symm.continuous).comp
        (continuous_const_smul σ)).measurable
    rw [funext hεV_eq, funext hεperp_eq]
    exact hindep_star.comp hψ_meas hψ_meas
  have hA_law : HasLaw (fun ω ↦ (σ ^ 2)⁻¹ * empMetricNorm H (ε_V ω) ^ 2)
      (TauCeti.Probability.chiSquaredMeasure ((2 : ℝ) ^ J)) P := by
    have hlaw := hZ_std.norm_sq_orthogonalProjectionOnto_stdGaussian W
    rw [hdimW_real] at hlaw
    refine hlaw.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only; rw [empMetricNorm_eq_norm_sqrt hH, ← (toEuclidean n).norm_map]
    change (σ ^ 2)⁻¹ * ‖(sqrtMetricEquiv hH) (ε_V ω)‖ ^ 2 = _
    rw [hεV_eq ω, (sqrtMetricEquiv hH).apply_symm_apply, norm_smul, Real.norm_of_nonneg hσ.le,
      mul_pow, ← mul_assoc, inv_mul_cancel₀ (sq_pos_of_pos hσ).ne', one_mul]; rfl
  have hB_law : HasLaw (fun ω ↦ (σ ^ 2)⁻¹ * empMetricNorm H (ε_perp ω) ^ 2)
      (TauCeti.Probability.chiSquaredMeasure ((n : ℝ) - (2 : ℝ) ^ J)) P := by
    have hlaw := hZ_std.norm_sq_orthogonalProjectionOnto_stdGaussian Wᗮ
    rw [hdimW_orth_real] at hlaw
    refine hlaw.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only; rw [empMetricNorm_eq_norm_sqrt hH, ← (toEuclidean n).norm_map]
    change (σ ^ 2)⁻¹ * ‖(sqrtMetricEquiv hH) (ε_perp ω)‖ ^ 2 = _
    rw [hεperp_eq ω, (sqrtMetricEquiv hH).apply_symm_apply, norm_smul, Real.norm_of_nonneg hσ.le,
      mul_pow, ← mul_assoc, inv_mul_cancel₀ (sq_pos_of_pos hσ).ne', one_mul]; rfl
  exact ⟨hA_law, hB_law, hε_indep⟩

private lemma hasLaw_noncentralChiSquared_shift_of_stdGaussian {n J : ℕ}
    {H : EmpiricalVec n →L[ℝ] EmpiricalVec n} (hH : IsStrictlyPositive H)
    {V : Submodule ℝ (EmpiricalVec n)} (hV_dim : Module.finrank ℝ V = 2 ^ J)
    {t : EmpiricalVec n} (ht : t ∈ V) {σ : ℝ} (hσ : 0 < σ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ε : Ω → EmpiricalVec n}
    (hZ_std : HasLaw (fun ω ↦ σ⁻¹ • toEuclidean n (CFC.sqrt H (ε ω)))
      (stdGaussian (EuclideanSpace ℝ (Fin n))) P) :
    ∃ lam : ℝ≥0,
      HasLaw (fun ω ↦ (σ ^ 2)⁻¹ * empMetricNorm H (t + empMetricProj H V (ε ω)) ^ 2)
        (TauCeti.Probability.noncentralChiSquaredMeasure ((2 : ℝ) ^ J) lam) P := by
  let Z_std : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ σ⁻¹ • toEuclidean n (CFC.sqrt H (ε ω))
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := V.map (sqrtMetricEquiv hH).toLinearMap
  have hdimW : Module.finrank ℝ W = 2 ^ J := by rw [(sqrtMetricEquiv hH).finrank_map_eq _, hV_dim]
  let bW : OrthonormalBasis (Fin (2 ^ J)) ℝ W := (stdOrthonormalBasis ℝ W).reindex (finCongr hdimW)
  let t_W : W := ⟨sqrtMetricEquiv hH t, Submodule.mem_map_of_mem ht⟩
  let m : EuclideanSpace ℝ (Fin (2 ^ J)) := bW.repr (σ⁻¹ • t_W)
  refine ⟨‖m‖₊ ^ 2, ?_⟩
  have hproj_W := (HasLaw.mk bW.repr.continuous.measurable.aemeasurable
    (stdGaussian_map bW.repr)).fun_comp (hZ_std.orthogonalProjectionOnto_stdGaussian W)
  have hshift : HasLaw (fun ω ↦ m + bW.repr (W.orthogonalProjectionOnto (Z_std ω)))
      (multivariateGaussian m 1) P := by
    have hmap : (stdGaussian (EuclideanSpace ℝ (Fin (2 ^ J)))).map (fun y ↦ m + y) =
        multivariateGaussian m 1 := by simp [multivariateGaussian]
    exact (HasLaw.mk (measurable_const_add m).aemeasurable hmap).fun_comp hproj_W
  have hnc := hshift.norm_sq_multivariateGaussian
  have hcard : (Fintype.card (Fin (2 ^ J)) : ℝ) = (2 : ℝ) ^ J := by simp
  rw [hcard] at hnc
  refine hnc.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hεV : empMetricProj H V (ε ω) =
      (sqrtMetricEquiv hH).symm (σ • (W.orthogonalProjectionOnto (Z_std ω) :
        EuclideanSpace ℝ (Fin n))) := by
    apply (sqrtMetricEquiv hH).injective; rw [(sqrtMetricEquiv hH).apply_symm_apply]
    change toEuclidean n (CFC.sqrt H (empMetricProj H V (ε ω))) = _
    rw [toEuclidean_sqrt_empMetricProj hH V (ε ω)]
    have hε : toEuclidean n (CFC.sqrt H (ε ω)) = σ • Z_std ω := by
      dsimp only [Z_std]; rw [smul_smul, mul_inv_cancel₀ hσ.ne', one_smul]
    rw [hε, map_smul]; rfl
  dsimp only; rw [empMetricNorm_eq_norm_sqrt hH, ← (toEuclidean n).norm_map]
  change (σ ^ 2)⁻¹ * ‖(sqrtMetricEquiv hH) (t + empMetricProj H V (ε ω))‖ ^ 2 = _
  rw [map_add, hεV, (sqrtMetricEquiv hH).apply_symm_apply]
  have ht_eq : (sqrtMetricEquiv hH t : EuclideanSpace ℝ (Fin n)) =
      σ • ((σ⁻¹ • t_W : W) : EuclideanSpace ℝ (Fin n)) := by
    rw [Submodule.coe_smul, smul_smul, mul_inv_cancel₀ hσ.ne', one_smul]
  rw [ht_eq, ← smul_add, norm_smul, Real.norm_of_nonneg hσ.le, mul_pow, ← mul_assoc,
    inv_mul_cancel₀ (sq_pos_of_pos hσ).ne', one_mul,
    ← Submodule.coe_add, Submodule.norm_coe, ← bW.repr.norm_map, map_add]

private lemma integrable_sup_and_ratio {n p J : ℕ} (x : Fin n → Fin p → ℝ)
    {H : EmpiricalVec n →L[ℝ] EmpiricalVec n} (hH : IsStrictlyPositive H)
    (T : AxisAlignedTree p) (t : EmpiricalVec n) {σ : ℝ}
    {e : Fin n → EmpiricalVec n} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : Fin n → Ω → ℝ}
    (hξ_law : ∀ i, HasLaw (ξ i) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    let ε : Ω → EmpiricalVec n := fun ω ↦ ∑ i : Fin n, ξ i ω • e i
    let ε_V : Ω → EmpiricalVec n := fun ω ↦ empMetricProj H (leafSubspace T x) (ε ω)
    let B : Ω → ℝ := fun ω ↦ empMetricNorm H (ε ω - ε_V ω) ^ 2
    Integrable
      (fun ω ↦ empMetricNorm H (t + ε_V ω) ^ 2 / (empMetricNorm H (t + ε_V ω) ^ 2 + B ω)) P ∧
      Integrable (fun ω ↦ empiricalTreeCosine J x (t + ε ω) H ^ 2) P := by
  intro ε ε_V B
  have hae_ε : AEMeasurable ε P := by
    convert Finset.aemeasurable_sum Finset.univ fun i _ ↦ (hξ_law i).aemeasurable.smul_const (e i)
    ext ω; simp [ε]
  have hmeas_norm_sq : Measurable (fun u : EmpiricalVec n ↦ empMetricNorm H u ^ 2) :=
    (continuous_empMetricNorm H).measurable.pow_const 2
  have hmeas_proj_V : Measurable (empMetricProj H (leafSubspace T x)) := by
    rw [funext (empMetricProj_def H (leafSubspace T x))]
    exact ((H ^ (-(1 / 2 : ℝ))).continuous.comp
      (((leafSubspace T x).map (CFC.sqrt H).toLinearMap).starProjection.continuous.comp
        (CFC.sqrt H).continuous)).measurable
  have hae_ratio : AEMeasurable
      (fun ω ↦ empMetricNorm H (t + ε_V ω) ^ 2 / (empMetricNorm H (t + ε_V ω) ^ 2 + B ω)) P := by
    have hae_num : AEMeasurable (fun ω ↦ empMetricNorm H (t + ε_V ω) ^ 2) P :=
      hmeas_norm_sq.comp_aemeasurable
        (aemeasurable_const.add (hmeas_proj_V.comp_aemeasurable hae_ε))
    have hae_B : AEMeasurable B P :=
      hmeas_norm_sq.comp_aemeasurable (hae_ε.sub (hmeas_proj_V.comp_aemeasurable hae_ε))
    exact hae_num.div (hae_num.add hae_B)
  have hint_ratio : Integrable
      (fun ω ↦ empMetricNorm H (t + ε_V ω) ^ 2 / (empMetricNorm H (t + ε_V ω) ^ 2 + B ω)) P := by
    refine Integrable.of_bound hae_ratio.aestronglyMeasurable 1 ?_
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    have hn1 : 0 ≤ empMetricNorm H (t + ε_V ω) ^ 2 := sq_nonneg _
    have hn2 : 0 ≤ B ω := sq_nonneg _
    rw [Real.norm_of_nonneg (div_nonneg hn1 (add_nonneg hn1 hn2))]
    by_cases hden0 : empMetricNorm H (t + ε_V ω) ^ 2 + B ω = 0
    · rw [hden0, div_zero]; exact zero_le_one
    · exact (div_le_one (lt_of_le_of_ne (add_nonneg hn1 hn2) (Ne.symm hden0))).mpr (by linarith)
  have hcos_meas : Measurable (fun u : EmpiricalVec n ↦ empiricalTreeCosine J x u H ^ 2) := by
    have heq : (fun u : EmpiricalVec n ↦ empiricalTreeCosine J x u H ^ 2) =
        fun u ↦ measurableTreeCosineAux n p J (x, H, u) ^ 2 := by
      funext u; rw [measurableTreeCosineAux_eq_empiricalTreeCosine x hH u]
    rw [heq]; exact ((measurable_measurableTreeCosineAux n p J).comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))).pow_const 2
  have hint_cos : Integrable (fun ω ↦ empiricalTreeCosine J x (t + ε ω) H ^ 2) P := by
    refine Integrable.of_bound
      (hcos_meas.comp_aemeasurable (aemeasurable_const.add hae_ε)).aestronglyMeasurable 1 ?_
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    by_cases hf : t + ε ω = 0
    · rw [hf, empiricalTreeCosine_zero_arg]; norm_num
    · nlinarith [empiricalTreeCosine_nonneg (J := J) (X := x) hH hf,
        empiricalTreeCosine_le_one (J := J) (X := x) hH hf]
  exact ⟨hint_ratio, hint_cos⟩

/-- **Alternative Gaussian signal-plus-noise alignment bound (`thm:alternative_tree_angle`)**:
for $2^J < n$, strictly positive $H$, a depth-`≤ J` tree $T$ with
`finrank ℝ (leafSubspace T x) = 2 ^ J`, signal $t \in V_T$, and isotropic Gaussian noise
$\varepsilon = \sum_{i=1}^n \xi_i e_i$ with $\xi_i \stackrel{\mathrm{iid}}{\sim} \mathcal N(0,
\sigma^2)$ ($\sigma > 0$) in an $H$-orthonormal basis $e$:
1. $\sigma^{-2} \|\varepsilon_V\|_H^2 \sim \chi^2_{2^J}$,
   $\sigma^{-2} \|\varepsilon_\perp\|_H^2 \sim \chi^2_{n - 2^J}$, and
   $\varepsilon_V \perp \varepsilon_\perp$;
2. $\mathbb E[\Theta_J(X; t + \varepsilon \mid H)^2] \ge
   \mathbb E\big[\frac{\|t + \varepsilon_V\|_H^2}
     {\|t + \varepsilon_V\|_H^2 + \|\varepsilon_\perp\|_H^2}\big] \ge
   \mathbb E\big[\frac{\|\varepsilon_V\|_H^2}
     {\|\varepsilon_V\|_H^2 + \|\varepsilon_\perp\|_H^2}\big] = \frac{2^J}{n}$. -/
theorem alternative_tree_angle_bound {n p J : ℕ} (hJ : 2 ^ J < n)
    (x : Fin n → Fin p → ℝ) {H : EmpiricalVec n →L[ℝ] EmpiricalVec n}
    (hH : IsStrictlyPositive H) (T : AxisAlignedTree p) (hT_depth : T.depth ≤ J)
    (hT_dim : Module.finrank ℝ (leafSubspace T x) = 2 ^ J)
    {t : EmpiricalVec n} (ht : t ∈ leafSubspace T x) {σ : ℝ} (hσ : 0 < σ)
    {e : Fin n → EmpiricalVec n} (he : IsEmpOrthonormal H e)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : Fin n → Ω → ℝ} (hξ_indep : iIndepFun ξ P)
    (hξ_law : ∀ i, HasLaw (ξ i) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    let ε : Ω → EmpiricalVec n := fun ω ↦ ∑ i : Fin n, ξ i ω • e i
    let ε_V : Ω → EmpiricalVec n := fun ω ↦ empMetricProj H (leafSubspace T x) (ε ω)
    let ε_perp : Ω → EmpiricalVec n := fun ω ↦ ε ω - ε_V ω
    let A : Ω → ℝ := fun ω ↦ empMetricNorm H (ε_V ω) ^ 2
    let B : Ω → ℝ := fun ω ↦ empMetricNorm H (ε_perp ω) ^ 2
    let fN : Ω → EmpiricalVec n := fun ω ↦ t + ε ω
    HasLaw (fun ω ↦ (σ ^ 2)⁻¹ * A ω)
      (TauCeti.Probability.chiSquaredMeasure ((2 : ℝ) ^ J)) P ∧
    HasLaw (fun ω ↦ (σ ^ 2)⁻¹ * B ω)
      (TauCeti.Probability.chiSquaredMeasure ((n : ℝ) - (2 : ℝ) ^ J)) P ∧
    IndepFun ε_V ε_perp P ∧
    (∫ ω, empMetricNorm H (t + ε_V ω) ^ 2 / (empMetricNorm H (t + ε_V ω) ^ 2 + B ω) ∂P ≤
      ∫ ω, empiricalTreeCosine J x (fN ω) H ^ 2 ∂P) ∧
    (∫ ω, A ω / (A ω + B ω) ∂P ≤
      ∫ ω, empMetricNorm H (t + ε_V ω) ^ 2 / (empMetricNorm H (t + ε_V ω) ^ 2 + B ω) ∂P) ∧
    (∫ ω, A ω / (A ω + B ω) ∂P = (2 : ℝ) ^ J / (n : ℝ)) := by
  intro ε ε_V ε_perp A B fN
  have hZ := hasLaw_stdGaussian_scaled_noise hH hσ he hξ_indep hξ_law
  obtain ⟨hA_law, hB_law, hε_indep⟩ := indepFun_and_chiSquared_of_stdGaussian hJ hH hT_dim hσ hZ
  obtain ⟨lam, htεV_law⟩ := hasLaw_noncentralChiSquared_shift_of_stdGaussian hH hT_dim ht hσ hZ
  have hα : 0 < (2 : ℝ) ^ J / 2 := by positivity
  have hβ : 0 < ((n : ℝ) - (2 : ℝ) ^ J) / 2 := by
    have : (2 : ℝ) ^ J < (n : ℝ) := by exact_mod_cast hJ
    linarith
  have hk1 : 0 < (2 : ℝ) ^ J := by positivity
  have hk2 : 0 < (n : ℝ) - (2 : ℝ) ^ J := by
    have : (2 : ℝ) ^ J < (n : ℝ) := by exact_mod_cast hJ
    linarith
  let _ : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure ((2 : ℝ) ^ J)) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hk1.le
  let _ : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure ((n : ℝ) - (2 : ℝ) ^ J)) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hk2.le
  let _ : IsProbabilityMeasure
      (TauCeti.Probability.noncentralChiSquaredMeasure ((2 : ℝ) ^ J) lam) :=
    TauCeti.Probability.isProbabilityMeasure_noncentralChiSquaredMeasure hk1.le lam
  have hmeas_norm_sq : Measurable (fun u : EmpiricalVec n ↦ empMetricNorm H u ^ 2) :=
    (continuous_empMetricNorm H).measurable.pow_const 2
  have hX₀Y_indep : IndepFun (fun ω ↦ (σ ^ 2)⁻¹ * A ω) (fun ω ↦ (σ ^ 2)⁻¹ * B ω) P :=
    hε_indep.comp (measurable_const_mul (σ ^ 2)⁻¹ |>.comp hmeas_norm_sq)
      (measurable_const_mul (σ ^ 2)⁻¹ |>.comp hmeas_norm_sq)
  have hX₁Y_indep :
      IndepFun (fun ω ↦ (σ ^ 2)⁻¹ * empMetricNorm H (t + ε_V ω) ^ 2)
        (fun ω ↦ (σ ^ 2)⁻¹ * B ω) P :=
    hε_indep.comp
      (measurable_const_mul (σ ^ 2)⁻¹ |>.comp (hmeas_norm_sq.comp (measurable_const_add t)))
      (measurable_const_mul (σ ^ 2)⁻¹ |>.comp hmeas_norm_sq)
  have hσ2_ne : (σ ^ 2)⁻¹ ≠ 0 := inv_ne_zero (sq_pos_of_pos hσ).ne'
  have hratio_A : (fun ω ↦ A ω / (A ω + B ω)) =
      fun ω ↦ ((σ ^ 2)⁻¹ * A ω) / (((σ ^ 2)⁻¹ * A ω) + ((σ ^ 2)⁻¹ * B ω)) := by
    funext ω; rw [← mul_add, mul_div_mul_left _ _ hσ2_ne]
  have hratio_t :
      (fun ω ↦ empMetricNorm H (t + ε_V ω) ^ 2 / (empMetricNorm H (t + ε_V ω) ^ 2 + B ω)) =
      fun ω ↦ ((σ ^ 2)⁻¹ * empMetricNorm H (t + ε_V ω) ^ 2) /
        (((σ ^ 2)⁻¹ * empMetricNorm H (t + ε_V ω) ^ 2) + ((σ ^ 2)⁻¹ * B ω)) := by
    funext ω; rw [← mul_add, mul_div_mul_left _ _ hσ2_ne]
  have hcdf : ∀ z : ℝ,
      cdf (TauCeti.Probability.noncentralChiSquaredMeasure ((2 : ℝ) ^ J) lam) z ≤
        cdf (TauCeti.Probability.chiSquaredMeasure ((2 : ℝ) ^ J)) z := fun z ↦ by
    rw [← TauCeti.Probability.noncentralChiSquaredMeasure_zero_noncentrality ((2 : ℝ) ^ J)]
    exact TauCeti.Probability.cdf_noncentralChiSquaredMeasure_le hk1.le le_rfl lam.coe_nonneg z
  have h_nc_ge :
      ∫ ω, A ω / (A ω + B ω) ∂P ≤
        ∫ ω, empMetricNorm H (t + ε_V ω) ^ 2 / (empMetricNorm H (t + ε_V ω) ^ 2 + B ω) ∂P := by
    rw [hratio_A, hratio_t]
    exact integral_ratio_mono_of_cdf_le hA_law htεV_law hB_law hX₀Y_indep hX₁Y_indep hcdf
      (TauCeti.Probability.ae_nonneg_chiSquaredMeasure ((2 : ℝ) ^ J))
      (TauCeti.Probability.ae_pos_chiSquaredMeasure hk2)
  have h_beta_mean : ∫ ω, A ω / (A ω + B ω) ∂P = (2 : ℝ) ^ J / (n : ℝ) := by
    have hA_gamma : HasLaw (fun ω ↦ (σ ^ 2)⁻¹ * A ω)
        (gammaMeasure ((2 : ℝ) ^ J / 2) (1 / 2)) P := by
      rwa [← TauCeti.Probability.chiSquaredMeasure_eq_gammaMeasure hk1]
    have hB_gamma : HasLaw (fun ω ↦ (σ ^ 2)⁻¹ * B ω)
        (gammaMeasure (((n : ℝ) - (2 : ℝ) ^ J) / 2) (1 / 2)) P := by
      rwa [← TauCeti.Probability.chiSquaredMeasure_eq_gammaMeasure hk2]
    have hbeta := TauCeti.Probability.hasLaw_div_add_gammaMeasure_of_indepFun
      hα hβ (by norm_num : (0 : ℝ) < 1 / 2) hX₀Y_indep hA_gamma hB_gamma
    rw [← hratio_A] at hbeta
    rw [hbeta.integral_eq, TauCeti.Probability.integral_id_betaMeasure hα hβ]
    have hn0 : (n : ℝ) ≠ 0 := by have : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hJ; positivity
    field_simp [hn0]; ring
  have h_sup_ge :
      ∫ ω, empMetricNorm H (t + ε_V ω) ^ 2 / (empMetricNorm H (t + ε_V ω) ^ 2 + B ω) ∂P ≤
        ∫ ω, empiricalTreeCosine J x (fN ω) H ^ 2 ∂P := by
    obtain ⟨hint_ratio, hint_cos⟩ := integrable_sup_and_ratio x hH T t hξ_law (J := J) (e := e)
    refine integral_mono_ae hint_ratio hint_cos (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hproj_fN : empMetricProj H (leafSubspace T x) (fN ω) = t + ε_V ω := by
      dsimp only [fN, ε_V]; rw [empMetricProj_add, empMetricProj_of_mem hH ht]
    have hf_sub : fN ω - (t + ε_V ω) = ε_perp ω := by dsimp only [fN, ε_perp]; abel
    have hle := proj_norm_sq_div_le_empiricalTreeCosine_sq x hH T hT_depth (fN ω)
    dsimp only; rw [hproj_fN, hf_sub] at hle; exact hle
  exact ⟨hA_law, hB_law, hε_indep, h_sup_ge, h_nc_ge, h_beta_mean⟩

/-- **Null-signal specialization (`thm:alternative_tree_angle`, $t = 0$)**: when $t = 0$, the
benchmark ratio $Z = \|\varepsilon_V\|_H^2 / (\|\varepsilon_V\|_H^2 + \|\varepsilon_\perp\|_H^2)$
follows $\mathrm{Beta}(2^{J-1}, (n - 2^J)/2)$ and satisfies
$Z \le \Theta_J(X; \varepsilon \mid H)^2$ pointwise everywhere. -/
theorem alternative_tree_angle_zero_signal {n p J : ℕ} (hJ : 2 ^ J < n)
    (x : Fin n → Fin p → ℝ) {H : EmpiricalVec n →L[ℝ] EmpiricalVec n}
    (hH : IsStrictlyPositive H) (T : AxisAlignedTree p) (hT_depth : T.depth ≤ J)
    (hT_dim : Module.finrank ℝ (leafSubspace T x) = 2 ^ J)
    {σ : ℝ} (hσ : 0 < σ)
    {e : Fin n → EmpiricalVec n} (he : IsEmpOrthonormal H e)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : Fin n → Ω → ℝ} (hξ_indep : iIndepFun ξ P)
    (hξ_law : ∀ i, HasLaw (ξ i) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    let ε : Ω → EmpiricalVec n := fun ω ↦ ∑ i : Fin n, ξ i ω • e i
    let ε_V : Ω → EmpiricalVec n := fun ω ↦ empMetricProj H (leafSubspace T x) (ε ω)
    let ε_perp : Ω → EmpiricalVec n := fun ω ↦ ε ω - ε_V ω
    let A : Ω → ℝ := fun ω ↦ empMetricNorm H (ε_V ω) ^ 2
    let B : Ω → ℝ := fun ω ↦ empMetricNorm H (ε_perp ω) ^ 2
    let Z : Ω → ℝ := fun ω ↦ A ω / (A ω + B ω)
    HasLaw Z (betaMeasure ((2 : ℝ) ^ J / 2) (((n : ℝ) - (2 : ℝ) ^ J) / 2)) P ∧
      ∀ ω : Ω, Z ω ≤ empiricalTreeCosine J x (ε ω) H ^ 2 := by
  intro ε ε_V ε_perp A B Z
  obtain ⟨hA_law, hB_law, hε_indep, _, _, _⟩ :=
    alternative_tree_angle_bound hJ x hH T hT_depth hT_dim
      (leafSubspace T x).zero_mem hσ he hξ_indep hξ_law
  have hα : 0 < (2 : ℝ) ^ J / 2 := by positivity
  have hβ : 0 < ((n : ℝ) - (2 : ℝ) ^ J) / 2 := by
    have : (2 : ℝ) ^ J < (n : ℝ) := by exact_mod_cast hJ
    linarith
  have hk1 : 0 < (2 : ℝ) ^ J := by positivity
  have hk2 : 0 < (n : ℝ) - (2 : ℝ) ^ J := by
    have : (2 : ℝ) ^ J < (n : ℝ) := by exact_mod_cast hJ
    linarith
  have hmeas_norm_sq : Measurable (fun u : EmpiricalVec n ↦ empMetricNorm H u ^ 2) :=
    (continuous_empMetricNorm H).measurable.pow_const 2
  have hX₀Y_indep : IndepFun (fun ω ↦ (σ ^ 2)⁻¹ * A ω) (fun ω ↦ (σ ^ 2)⁻¹ * B ω) P :=
    hε_indep.comp (measurable_const_mul (σ ^ 2)⁻¹ |>.comp hmeas_norm_sq)
      (measurable_const_mul (σ ^ 2)⁻¹ |>.comp hmeas_norm_sq)
  have hσ2_ne : (σ ^ 2)⁻¹ ≠ 0 := inv_ne_zero (sq_pos_of_pos hσ).ne'
  have hratio_A : Z = fun ω ↦ ((σ ^ 2)⁻¹ * A ω) / (((σ ^ 2)⁻¹ * A ω) + ((σ ^ 2)⁻¹ * B ω)) := by
    funext ω; dsimp only [Z]; rw [← mul_add, mul_div_mul_left _ _ hσ2_ne]
  have hA_gamma : HasLaw (fun ω ↦ (σ ^ 2)⁻¹ * A ω)
      (gammaMeasure ((2 : ℝ) ^ J / 2) (1 / 2)) P := by
    rwa [← TauCeti.Probability.chiSquaredMeasure_eq_gammaMeasure hk1]
  have hB_gamma : HasLaw (fun ω ↦ (σ ^ 2)⁻¹ * B ω)
      (gammaMeasure (((n : ℝ) - (2 : ℝ) ^ J) / 2) (1 / 2)) P := by
    rwa [← TauCeti.Probability.chiSquaredMeasure_eq_gammaMeasure hk2]
  have hbeta := TauCeti.Probability.hasLaw_div_add_gammaMeasure_of_indepFun
    hα hβ (by norm_num : (0 : ℝ) < 1 / 2) hX₀Y_indep hA_gamma hB_gamma
  rw [← hratio_A] at hbeta
  exact ⟨hbeta, fun ω ↦ proj_norm_sq_div_le_empiricalTreeCosine_sq x hH T hT_depth (ε ω)⟩

/-- **Alternative Gaussian signal-plus-noise alignment bound (`thm:alternative_tree_angle`,
`weakCosineAngle` formulation)**: same guarantees as `alternative_tree_angle_bound`, phrased
directly in terms of `weakCosineAngle H (treeClass J x) (-(H (t + ε ω)))`. -/
theorem alternative_tree_angle_bound_weakCosineAngle {n p J : ℕ} (hJ : 2 ^ J < n)
    (x : Fin n → Fin p → ℝ) {H : EmpiricalVec n →L[ℝ] EmpiricalVec n}
    (hH : IsStrictlyPositive H) (T : AxisAlignedTree p) (hT_depth : T.depth ≤ J)
    (hT_dim : Module.finrank ℝ (leafSubspace T x) = 2 ^ J)
    {t : EmpiricalVec n} (ht : t ∈ leafSubspace T x) {σ : ℝ} (hσ : 0 < σ)
    {e : Fin n → EmpiricalVec n} (he : IsEmpOrthonormal H e)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : Fin n → Ω → ℝ} (hξ_indep : iIndepFun ξ P)
    (hξ_law : ∀ i, HasLaw (ξ i) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    let V := leafSubspace T x
    let ε : Ω → EmpiricalVec n := fun ω ↦ ∑ i : Fin n, ξ i ω • e i
    let ε_V : Ω → EmpiricalVec n := fun ω ↦ empMetricProj H V (ε ω)
    let ε_perp : Ω → EmpiricalVec n := fun ω ↦ ε ω - ε_V ω
    let A : Ω → ℝ := fun ω ↦ empMetricNorm H (ε_V ω) ^ 2
    let B : Ω → ℝ := fun ω ↦ empMetricNorm H (ε_perp ω) ^ 2
    let fN : Ω → EmpiricalVec n := fun ω ↦ t + ε ω
    HasLaw (fun ω ↦ (σ ^ 2)⁻¹ * A ω)
      (TauCeti.Probability.chiSquaredMeasure ((2 : ℝ) ^ J)) P ∧
    HasLaw (fun ω ↦ (σ ^ 2)⁻¹ * B ω)
      (TauCeti.Probability.chiSquaredMeasure ((n : ℝ) - (2 : ℝ) ^ J)) P ∧
    IndepFun ε_V ε_perp P ∧
    (∫ ω, empMetricNorm H (t + ε_V ω) ^ 2 / (empMetricNorm H (t + ε_V ω) ^ 2 + B ω) ∂P ≤
      ∫ ω, weakCosineAngle H (treeClass J x) (-(H (fN ω))) ^ 2 ∂P) ∧
    (∫ ω, A ω / (A ω + B ω) ∂P ≤
      ∫ ω, empMetricNorm H (t + ε_V ω) ^ 2 / (empMetricNorm H (t + ε_V ω) ^ 2 + B ω) ∂P) ∧
    (∫ ω, A ω / (A ω + B ω) ∂P = (2 : ℝ) ^ J / (n : ℝ)) := by
  intro V ε ε_V ε_perp A B fN
  simpa only [weakCosineAngle_treeClass_neg_hessian hH] using
    alternative_tree_angle_bound hJ x hH T hT_depth hT_dim ht hσ he hξ_indep hξ_law

/-- **Null-signal specialization (`thm:alternative_tree_angle`, $t = 0$, `weakCosineAngle`
formulation)**: Beta minorant and pointwise bound in terms of
`weakCosineAngle H (treeClass J x) (-(H (ε ω)))`. -/
theorem alternative_tree_angle_zero_signal_weakCosineAngle {n p J : ℕ} (hJ : 2 ^ J < n)
    (x : Fin n → Fin p → ℝ) {H : EmpiricalVec n →L[ℝ] EmpiricalVec n}
    (hH : IsStrictlyPositive H) (T : AxisAlignedTree p) (hT_depth : T.depth ≤ J)
    (hT_dim : Module.finrank ℝ (leafSubspace T x) = 2 ^ J)
    {σ : ℝ} (hσ : 0 < σ)
    {e : Fin n → EmpiricalVec n} (he : IsEmpOrthonormal H e)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : Fin n → Ω → ℝ} (hξ_indep : iIndepFun ξ P)
    (hξ_law : ∀ i, HasLaw (ξ i) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    let V := leafSubspace T x
    let ε : Ω → EmpiricalVec n := fun ω ↦ ∑ i : Fin n, ξ i ω • e i
    let ε_V : Ω → EmpiricalVec n := fun ω ↦ empMetricProj H V (ε ω)
    let ε_perp : Ω → EmpiricalVec n := fun ω ↦ ε ω - ε_V ω
    let A : Ω → ℝ := fun ω ↦ empMetricNorm H (ε_V ω) ^ 2
    let B : Ω → ℝ := fun ω ↦ empMetricNorm H (ε_perp ω) ^ 2
    let Z : Ω → ℝ := fun ω ↦ A ω / (A ω + B ω)
    HasLaw Z (betaMeasure ((2 : ℝ) ^ J / 2) (((n : ℝ) - (2 : ℝ) ^ J) / 2)) P ∧
      ∀ ω : Ω, Z ω ≤ weakCosineAngle H (treeClass J x) (-(H (ε ω))) ^ 2 := by
  intro V ε ε_V ε_perp A B Z
  simpa only [weakCosineAngle_treeClass_neg_hessian hH] using
    alternative_tree_angle_zero_signal hJ x hH T hT_depth hT_dim hσ he hξ_indep hξ_law

end AlternativeTreeAngle

end Papers.arxiv_2610_33516
