module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayantan Banerjee, "A Leakage Bound for
   Confidence Sets after Black-Box Selection", arXiv:2604.26706v1,
   https://arxiv.org/abs/2604.26706. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_26706.InformationBounds
public import Papers.arxiv_2604_26706.LeakageBound
public import TauCeti.Probability.Distributions.Gaussian.Quantile

import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Relations

/-!
# Operational Screening Bounds and Normal-Means Illustration

Formalizes Proposition 2 (Gaussian noisy screening, Section 4 lines 268–315 and Appendix A
lines 482–555), Proposition 3 (finite-message compressed screening, Appendix B lines 562–612)
with a concrete `Bool` non-vacuity witness, and the normal-means numerical illustration comparing
fixed-target, same-sample, split-sample, and noisy screening designs (Section 5 lines 342–403), for
Sayantan Banerjee, *A Leakage Bound for Confidence Sets after Black-Box Selection*
(`paper.tex`, `arXiv:2604.26706v1`).

## Main declarations

* Proposition 2 (Section 4 & Appendix A):
  `Papers.arxiv_2604_26706.selectedNoncoverageProb_noisy_gaussian_pair_le_logDet`,
  `Papers.arxiv_2604_26706.selectedNoncoverageProb_noisy_gaussian_le_logDet`,
  `Papers.arxiv_2604_26706.selectedNoncoverageProb_noisy_gaussian_le_trace`,
  `Papers.arxiv_2604_26706.selectedNoncoverageProb_noisy_gaussian_le_of_mem_Icc`.
* Proposition 3 (Appendix B):
  `Papers.arxiv_2604_26706.selectedNoncoverageProb_finite_message_le_entropy`,
  `Papers.arxiv_2604_26706.selectedNoncoverageProb_finite_message_le_log_card`,
  `Papers.arxiv_2604_26706.exists_finite_message_bool_witness`.
* Section 5 normal-means illustration:
  `Papers.arxiv_2604_26706.illustrationMeasure`,
  `Papers.arxiv_2604_26706.hasLaw_eval_illustrationMeasure`,
  `Papers.arxiv_2604_26706.integral_eval_illustrationMeasure`,
  `Papers.arxiv_2604_26706.sampleMean`, `Papers.arxiv_2604_26706.normalCI`,
  `Papers.arxiv_2604_26706.illustrationTarget`,
  `Papers.arxiv_2604_26706.measurableSet_noncoverageProdSet_normalCI`,
  `Papers.arxiv_2604_26706.argmaxCoord`,
  `Papers.arxiv_2604_26706.le_apply_argmaxCoord`,
  `Papers.arxiv_2604_26706.apply_argmaxCoord_eq_finset_sup'`,
  `Papers.arxiv_2604_26706.measurable_argmaxCoord`, `Papers.arxiv_2604_26706.stdNormQuantile`,
  `Papers.arxiv_2604_26706.cdf_stdNormQuantile`, `Papers.arxiv_2604_26706.stdNormQuantile_pos`,
  `Papers.arxiv_2604_26706.hasLaw_sampleMean`, `Papers.arxiv_2604_26706.hasLaw_scaledSampleMean`,
  `Papers.arxiv_2604_26706.iIndepFun_scaledSampleMean`,
  `Papers.arxiv_2604_26706.hasLaw_sampleMeanVec`,
  `Papers.arxiv_2604_26706.covMatrix_map_sampleMeanVec`,
  `Papers.arxiv_2604_26706.fixedNoncoverage_normalCI`,
  `Papers.arxiv_2604_26706.hasFixedNoncoverage_normalCI_quantile`,
  `Papers.arxiv_2604_26706.sameSampleCoverage_normalCI_eq`,
  `Papers.arxiv_2604_26706.selectedNoncoverageProb_sameSample_eq`,
  `Papers.arxiv_2604_26706.sameSampleCoverage_normalCI_lt_cdf_pow`,
  `Papers.arxiv_2604_26706.illustration_sameSample_400_50`,
  `Papers.arxiv_2604_26706.selectedNoncoverageProb_splitSample_le`,
  `Papers.arxiv_2604_26706.illustrationNoisyMeasure`,
  `Papers.arxiv_2604_26706.selectedNoncoverageProb_illustration_noisy_le`.

## Source correspondence

* Proposition 2 (Section 4 & Appendix A, lines 268–315 and 482–555) in `paper.tex`:
  `Papers.arxiv_2604_26706.selectedNoncoverageProb_noisy_gaussian_pair_le_logDet`,
  `Papers.arxiv_2604_26706.selectedNoncoverageProb_noisy_gaussian_le_logDet`,
  `Papers.arxiv_2604_26706.selectedNoncoverageProb_noisy_gaussian_le_trace`,
  `Papers.arxiv_2604_26706.selectedNoncoverageProb_noisy_gaussian_le_of_mem_Icc`.
* Proposition 3 (Appendix B, lines 562–612) in `paper.tex`:
  `Papers.arxiv_2604_26706.selectedNoncoverageProb_finite_message_le_entropy`,
  `Papers.arxiv_2604_26706.selectedNoncoverageProb_finite_message_le_log_card`,
  `Papers.arxiv_2604_26706.exists_finite_message_bool_witness`.
* Section 5 (lines 342–403) in `paper.tex`:
  `Papers.arxiv_2604_26706.illustrationMeasure`, `Papers.arxiv_2604_26706.sampleMean`,
  `Papers.arxiv_2604_26706.normalCI`, `Papers.arxiv_2604_26706.illustrationTarget`,
  `Papers.arxiv_2604_26706.argmaxCoord`, `Papers.arxiv_2604_26706.stdNormQuantile`,
  `Papers.arxiv_2604_26706.hasLaw_sampleMean`, `Papers.arxiv_2604_26706.hasLaw_scaledSampleMean`,
  `Papers.arxiv_2604_26706.iIndepFun_scaledSampleMean`,
  `Papers.arxiv_2604_26706.hasLaw_sampleMeanVec`,
  `Papers.arxiv_2604_26706.covMatrix_map_sampleMeanVec`,
  `Papers.arxiv_2604_26706.fixedNoncoverage_normalCI`,
  `Papers.arxiv_2604_26706.hasFixedNoncoverage_normalCI_quantile`,
  `Papers.arxiv_2604_26706.sameSampleCoverage_normalCI_eq`,
  `Papers.arxiv_2604_26706.selectedNoncoverageProb_sameSample_eq`,
  `Papers.arxiv_2604_26706.sameSampleCoverage_normalCI_lt_cdf_pow`,
  `Papers.arxiv_2604_26706.illustration_sameSample_400_50`,
  `Papers.arxiv_2604_26706.selectedNoncoverageProb_splitSample_le`,
  `Papers.arxiv_2604_26706.illustrationNoisyMeasure`,
  `Papers.arxiv_2604_26706.selectedNoncoverageProb_illustration_noisy_le`.

## Formalization notes

* In Section 5 (lines 397–399 of `paper.tex`, `arXiv:2604.26706v1`), the paper writes that the
  same-sample normal interval covers zero exactly when $M_p \le z_{\alpha/2}$, giving coverage
  $\Phi(z_{\alpha/2})^p$. In fact, zero lies in
  $[\widehat\theta_{S^\star} - z_{\alpha/2} n^{-1/2},
  \widehat\theta_{S^\star} + z_{\alpha/2} n^{-1/2}]$ if and only if
  $-z_{\alpha/2} \le M_p \le z_{\alpha/2}$, whose exact probability is
  $\Phi(z_{\alpha/2})^p - \Phi(-z_{\alpha/2})^p < \Phi(z_{\alpha/2})^p$ (since
  $\Phi(-z_{\alpha/2}) > 0$ for all $z_{\alpha/2} \ge 0$ and $p > 0$). At $p = 50$ and
  $\alpha = 0.05$, the omitted term $\Phi(-z_{0.025})^{50} \approx (0.025)^{50}$ is negligible
  numerically, matching the reported value $0.28$, while the exact identity and strict inequality
  are recorded in `Papers.arxiv_2604_26706.sameSampleCoverage_normalCI_eq`,
  `Papers.arxiv_2604_26706.selectedNoncoverageProb_sameSample_eq`,
  `Papers.arxiv_2604_26706.sameSampleCoverage_normalCI_lt_cdf_pow`, and
  `Papers.arxiv_2604_26706.illustration_sameSample_400_50`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open scoped ENNReal NNReal MatrixOrder

namespace Papers.arxiv_2604_26706

/-! ### 1. Proposition 2: Gaussian Noisy Screening -/

section GaussianNoisyScreening

/-- **Gaussian noisy screening bound (paired log-determinant form)**:
when the selector observes $W = T(D) + \xi$ with $\xi \sim N(0, \tau^2 I_q)$ independent of $D$
and external randomization $U$ independent of $(D, \xi)$, selected-target noncoverage via any
measurable map $\mathcal{A} : \mathbb{R}^q \times \mathcal{U} \to \mathcal{S}$ satisfies
$P(\theta_{S^\star} \notin C_{S^\star}(D)) \le \alpha +
\sqrt{\frac{1}{4}\log\det(I_q + \tau^{-2}\Sigma_T(P))}$. -/
theorem selectedNoncoverageProb_noisy_gaussian_pair_le_logDet
    {q : ℕ} {𝒮 𝒟 𝒰 Θ Ω : Type*}
    [MeasurableSpace 𝒮] [MeasurableSpace 𝒟] [MeasurableSpace 𝒰] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {θ : 𝒮 → Θ} {C : 𝒮 → 𝒟 → Set Θ}
    {D : Ω → 𝒟} {T : 𝒟 → EuclideanSpace ℝ (Fin q)} {ξ : Ω → EuclideanSpace ℝ (Fin q)}
    {U : Ω → 𝒰} {A : EuclideanSpace ℝ (Fin q) × 𝒰 → 𝒮} {τ α : ℝ}
    (hτ : τ ≠ 0) (hD : AEMeasurable D P) (hT : Measurable T) (hMem : MemLp (T ∘ D) 2 P)
    (hξ : HasLaw ξ (multivariateGaussian 0 (τ ^ 2 • (1 : Matrix (Fin q) (Fin q) ℝ))) P)
    (hind_ξ : IndepFun ξ D P) (hU : AEMeasurable U P)
    (hind_U : IndepFun U (fun ω ↦ (D ω, ξ ω)) P) (hA : Measurable A)
    (hm : MeasurableSet (noncoverageProdSet θ C))
    (hcov : HasFixedNoncoverage θ C D P α) :
    selectedNoncoverageProb θ C (fun ω ↦ A (T (D ω) + ξ ω, U ω)) D P ≤
      α + Real.sqrt (4⁻¹ * Real.log (1 + τ⁻¹ ^ 2 • TauCeti.covMatrix (P.map (T ∘ D))).det) := by
  let W : Ω → EuclideanSpace ℝ (Fin q) := fun ω ↦ T (D ω) + ξ ω
  let Sstar : Ω → 𝒮 := fun ω ↦ A (W ω, U ω)
  have hTD : AEMeasurable (T ∘ D) P := hT.comp_aemeasurable hD
  have hW : AEMeasurable W P := hTD.add hξ.aemeasurable
  have hS : AEMeasurable Sstar P := hA.comp_aemeasurable (hW.prodMk hU)
  have hg : Measurable fun p : 𝒟 × EuclideanSpace ℝ (Fin q) ↦ (T p.1 + p.2, p.1) :=
    ((hT.comp measurable_fst).add measurable_snd).prodMk measurable_fst
  have hind_U_WD : IndepFun U (fun ω ↦ (W ω, D ω)) P :=
    hind_U.comp measurable_id hg
  have hdpi : mutualInfoRV Sstar D P ≤ mutualInfoRV W D P :=
    mutualInfoRV_comp_pair_le_of_indepFun hW hU hD hA hind_U_WD
  have hsuff : mutualInfoRV W D P = mutualInfoRV W (T ∘ D) P :=
    mutualInfoRV_add_eq_mutualInfoRV_comp hD hT hξ.aemeasurable hind_ξ
  have hgauss : mutualInfoRV W (T ∘ D) P ≤
      ENNReal.ofReal (2⁻¹ * Real.log (1 + τ⁻¹ ^ 2 • TauCeti.covMatrix (P.map (T ∘ D))).det) :=
    mutualInfoRV_add_gaussian_le hτ hD hT hMem hξ hind_ξ
  have hmi_le : mutualInfoRV Sstar D P ≤
      ENNReal.ofReal (2⁻¹ * Real.log (1 + τ⁻¹ ^ 2 • TauCeti.covMatrix (P.map (T ∘ D))).det) :=
    hdpi.trans (hsuff ▸ hgauss)
  have hfin : mutualInfoRV Sstar D P ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hmi_le
  have hbound := selectedNoncoverageProb_le_add_sqrt_mutualInfoRV hS hD hm hcov hfin
  have hμT_mem : MemLp id 2 (P.map (T ∘ D)) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hTD).2 hMem
  have hcov_psd : (TauCeti.covMatrix (P.map (T ∘ D))).PosSemidef :=
    TauCeti.posSemidef_covMatrix (P.map (T ∘ D)) hμT_mem
  have hdet_ge_one : 1 ≤ (1 + τ⁻¹ ^ 2 • TauCeti.covMatrix (P.map (T ∘ D))).det :=
    one_le_det_one_add_inv_sq_smul hcov_psd τ
  have hlog_nonneg : 0 ≤ 2⁻¹ * Real.log (1 + τ⁻¹ ^ 2 • TauCeti.covMatrix (P.map (T ∘ D))).det :=
    mul_nonneg (by norm_num) (Real.log_nonneg hdet_ge_one)
  have htoReal_le : (mutualInfoRV Sstar D P).toReal ≤
      2⁻¹ * Real.log (1 + τ⁻¹ ^ 2 • TauCeti.covMatrix (P.map (T ∘ D))).det := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmi_le
    rwa [ENNReal.toReal_ofReal hlog_nonneg] at h
  have hdiv_le : (mutualInfoRV Sstar D P).toReal / 2 ≤
      4⁻¹ * Real.log (1 + τ⁻¹ ^ 2 • TauCeti.covMatrix (P.map (T ∘ D))).det := by
    linarith
  exact hbound.trans (add_le_add le_rfl (Real.sqrt_le_sqrt hdiv_le))

/-- **Gaussian noisy screening bound (log-determinant form)**:
selected-target noncoverage via any jointly measurable selector $\mathcal{A}(T(D) + \xi, U)$
satisfies $P(\theta_{S^\star} \notin C_{S^\star}(D)) \le \alpha +
\sqrt{\frac{1}{4}\log\det(I_q + \tau^{-2}\Sigma_T(P))}$. -/
theorem selectedNoncoverageProb_noisy_gaussian_le_logDet
    {q : ℕ} {𝒮 𝒟 𝒰 Θ Ω : Type*}
    [MeasurableSpace 𝒮] [MeasurableSpace 𝒟] [MeasurableSpace 𝒰] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {θ : 𝒮 → Θ} {C : 𝒮 → 𝒟 → Set Θ}
    {D : Ω → 𝒟} {T : 𝒟 → EuclideanSpace ℝ (Fin q)} {ξ : Ω → EuclideanSpace ℝ (Fin q)}
    {U : Ω → 𝒰} {A : EuclideanSpace ℝ (Fin q) → 𝒰 → 𝒮} {τ α : ℝ}
    (hτ : τ ≠ 0) (hD : AEMeasurable D P) (hT : Measurable T) (hMem : MemLp (T ∘ D) 2 P)
    (hξ : HasLaw ξ (multivariateGaussian 0 (τ ^ 2 • (1 : Matrix (Fin q) (Fin q) ℝ))) P)
    (hind_ξ : IndepFun ξ D P) (hU : AEMeasurable U P)
    (hind_U : IndepFun U (fun ω ↦ (D ω, ξ ω)) P) (hA : Measurable (Function.uncurry A))
    (hm : MeasurableSet (noncoverageProdSet θ C))
    (hcov : HasFixedNoncoverage θ C D P α) :
    selectedNoncoverageProb θ C (fun ω ↦ A (T (D ω) + ξ ω) (U ω)) D P ≤
      α + Real.sqrt (4⁻¹ * Real.log (1 + τ⁻¹ ^ 2 • TauCeti.covMatrix (P.map (T ∘ D))).det) :=
  selectedNoncoverageProb_noisy_gaussian_pair_le_logDet hτ hD hT hMem hξ hind_ξ hU hind_U hA hm
    hcov

/-- **Gaussian noisy screening bound (trace form)**: under the hypotheses of the Gaussian noisy
screening bound, if $\mathrm{tr}\{\Sigma_T(P)\} \le v$, then
$P(\theta_{S^\star} \notin C_{S^\star}(D)) \le \alpha +
\sqrt{\frac{q}{4}\log(1 + v / (q\tau^2))}$ (including $q = 0$). -/
theorem selectedNoncoverageProb_noisy_gaussian_le_trace
    {q : ℕ} {𝒮 𝒟 𝒰 Θ Ω : Type*}
    [MeasurableSpace 𝒮] [MeasurableSpace 𝒟] [MeasurableSpace 𝒰] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {θ : 𝒮 → Θ} {C : 𝒮 → 𝒟 → Set Θ}
    {D : Ω → 𝒟} {T : 𝒟 → EuclideanSpace ℝ (Fin q)} {ξ : Ω → EuclideanSpace ℝ (Fin q)}
    {U : Ω → 𝒰} {A : EuclideanSpace ℝ (Fin q) → 𝒰 → 𝒮} {τ v α : ℝ}
    (hτ : τ ≠ 0) (hD : AEMeasurable D P) (hT : Measurable T) (hMem : MemLp (T ∘ D) 2 P)
    (hξ : HasLaw ξ (multivariateGaussian 0 (τ ^ 2 • (1 : Matrix (Fin q) (Fin q) ℝ))) P)
    (hind_ξ : IndepFun ξ D P) (hU : AEMeasurable U P)
    (hind_U : IndepFun U (fun ω ↦ (D ω, ξ ω)) P) (hA : Measurable (Function.uncurry A))
    (hm : MeasurableSet (noncoverageProdSet θ C))
    (hcov : HasFixedNoncoverage θ C D P α)
    (hv : (TauCeti.covMatrix (P.map (T ∘ D))).trace ≤ v) :
    selectedNoncoverageProb θ C (fun ω ↦ A (T (D ω) + ξ ω) (U ω)) D P ≤
      α + Real.sqrt ((q : ℝ) / 4 * Real.log (1 + v / ((q : ℝ) * τ ^ 2))) := by
  have hlogDet := selectedNoncoverageProb_noisy_gaussian_le_logDet
    hτ hD hT hMem hξ hind_ξ hU hind_U hA hm hcov
  have hTD : AEMeasurable (T ∘ D) P := hT.comp_aemeasurable hD
  have hμT_mem : MemLp id 2 (P.map (T ∘ D)) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hTD).2 hMem
  have hcov_psd : (TauCeti.covMatrix (P.map (T ∘ D))).PosSemidef :=
    TauCeti.posSemidef_covMatrix (P.map (T ∘ D)) hμT_mem
  have htr_le := log_det_one_add_smul_le_card_mul_log hcov_psd hτ hv
  have hmul_le :
      4⁻¹ * Real.log (1 + τ⁻¹ ^ 2 • TauCeti.covMatrix (P.map (T ∘ D))).det ≤
        (q : ℝ) / 4 * Real.log (1 + v / ((q : ℝ) * τ ^ 2)) := by
    calc 4⁻¹ * Real.log (1 + τ⁻¹ ^ 2 • TauCeti.covMatrix (P.map (T ∘ D))).det
        ≤ 4⁻¹ * ((q : ℝ) * Real.log (1 + v / ((q : ℝ) * τ ^ 2))) :=
          mul_le_mul_of_nonneg_left htr_le (by norm_num)
      _ = (q : ℝ) / 4 * Real.log (1 + v / ((q : ℝ) * τ ^ 2)) := by ring
  exact hlogDet.trans (add_le_add le_rfl (Real.sqrt_le_sqrt hmul_le))

/-- **Interval-bounded noisy screening bound**: if each coordinate
$T(D)_j$ lies $P$-almost surely in $[a_j, b_j]$ with $b_j - a_j \le B_j$, then
$\mathrm{tr}\{\Sigma_T(P)\} \le \frac{1}{4}\sum_{j=1}^q B_j^2$ and
$P(\theta_{S^\star} \notin C_{S^\star}(D)) \le \alpha +
\sqrt{\frac{q}{4}\log\left(1 + \frac{\frac{1}{4}\sum_{j=1}^q B_j^2}{q\tau^2}\right)}$. -/
theorem selectedNoncoverageProb_noisy_gaussian_le_of_mem_Icc
    {q : ℕ} {𝒮 𝒟 𝒰 Θ Ω : Type*}
    [MeasurableSpace 𝒮] [MeasurableSpace 𝒟] [MeasurableSpace 𝒰] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {θ : 𝒮 → Θ} {C : 𝒮 → 𝒟 → Set Θ}
    {D : Ω → 𝒟} {T : 𝒟 → EuclideanSpace ℝ (Fin q)} {ξ : Ω → EuclideanSpace ℝ (Fin q)}
    {U : Ω → 𝒰} {A : EuclideanSpace ℝ (Fin q) → 𝒰 → 𝒮} {a b B : Fin q → ℝ} {τ α : ℝ}
    (hτ : τ ≠ 0) (hD : AEMeasurable D P) (hT : Measurable T)
    (hbd : ∀ j, ∀ᵐ ω ∂P, T (D ω) j ∈ Set.Icc (a j) (b j))
    (hB : ∀ j, b j - a j ≤ B j)
    (hξ : HasLaw ξ (multivariateGaussian 0 (τ ^ 2 • (1 : Matrix (Fin q) (Fin q) ℝ))) P)
    (hind_ξ : IndepFun ξ D P) (hU : AEMeasurable U P)
    (hind_U : IndepFun U (fun ω ↦ (D ω, ξ ω)) P) (hA : Measurable (Function.uncurry A))
    (hm : MeasurableSet (noncoverageProdSet θ C))
    (hcov : HasFixedNoncoverage θ C D P α) :
    selectedNoncoverageProb θ C (fun ω ↦ A (T (D ω) + ξ ω) (U ω)) D P ≤
      α + Real.sqrt ((q : ℝ) / 4 *
        Real.log (1 + ((1 / 4 : ℝ) * ∑ j : Fin q, B j ^ 2) / ((q : ℝ) * τ ^ 2))) := by
  have hTD : AEMeasurable (T ∘ D) P := hT.comp_aemeasurable hD
  have hMem : MemLp (T ∘ D) 2 P := memLp_two_of_mem_Icc hTD hbd
  have hv : (TauCeti.covMatrix (P.map (T ∘ D))).trace ≤ (1 / 4 : ℝ) * ∑ j : Fin q, B j ^ 2 :=
    trace_covMatrix_le_of_mem_Icc hTD hbd hB
  exact selectedNoncoverageProb_noisy_gaussian_le_trace
    hτ hD hT hMem hξ hind_ξ hU hind_U hA hm hcov hv

end GaussianNoisyScreening

/-! ### 2. Proposition 3: Finite-Message Screening -/

section FiniteMessageScreening

/-- **Finite-message screening entropy bound**: when the selector observes a
summary $\varphi(D)$ in a finite measurable singleton space $\mathcal{W}$ together with external
randomization $U$ independent of $D$,
$P(\theta_{S^\star} \notin C_{S^\star}(D)) \le \alpha + \sqrt{H_P(\varphi(D)) / 2}$. -/
theorem selectedNoncoverageProb_finite_message_le_entropy
    {𝒮 𝒟 𝒲 𝒰 Θ Ω : Type*}
    [MeasurableSpace 𝒮] [MeasurableSpace 𝒟] [MeasurableSpace 𝒲]
    [Fintype 𝒲] [MeasurableSingletonClass 𝒲] [MeasurableSpace 𝒰] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {θ : 𝒮 → Θ} {C : 𝒮 → 𝒟 → Set Θ}
    {D : Ω → 𝒟} {φ : 𝒟 → 𝒲} {U : Ω → 𝒰} {A : 𝒲 → 𝒰 → 𝒮} {α : ℝ}
    (hD : AEMeasurable D P) (hφ : Measurable φ) (hU : AEMeasurable U P)
    (hind_U : IndepFun U D P) (hA : Measurable (Function.uncurry A))
    (hm : MeasurableSet (noncoverageProdSet θ C))
    (hcov : HasFixedNoncoverage θ C D P α) :
    selectedNoncoverageProb θ C (fun ω ↦ A (φ (D ω)) (U ω)) D P ≤
      α + Real.sqrt (shannonEntropyRVReal (φ ∘ D) P / 2) := by
  let W : Ω → 𝒲 := φ ∘ D
  let Sstar : Ω → 𝒮 := fun ω ↦ A (W ω) (U ω)
  have hW : AEMeasurable W P := hφ.comp_aemeasurable hD
  have hS : AEMeasurable Sstar P := hA.comp_aemeasurable (hW.prodMk hU)
  have hind_U_WD : IndepFun U (fun ω ↦ (W ω, D ω)) P :=
    hind_U.comp measurable_id (hφ.prodMk measurable_id)
  have hdpi : mutualInfoRV Sstar D P ≤ mutualInfoRV W D P :=
    mutualInfoRV_comp₂_le_of_indepFun hW hU hD hA hind_U_WD
  have hent : mutualInfoRV W D P = ENNReal.ofReal (shannonEntropyRVReal W P) :=
    mutualInfoRV_comp_eq_shannonEntropyRVReal hD hφ
  have hmi_le : mutualInfoRV Sstar D P ≤ ENNReal.ofReal (shannonEntropyRVReal W P) :=
    hdpi.trans_eq hent
  have hfin : mutualInfoRV Sstar D P ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hmi_le
  have hbound := selectedNoncoverageProb_le_add_sqrt_mutualInfoRV hS hD hm hcov hfin
  have hPW : IsProbabilityMeasure (P.map W) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hW .univ, Set.preimage_univ, measure_univ]⟩
  have hnonneg : 0 ≤ shannonEntropyRVReal W P := by
    rw [shannonEntropyRVReal_def]
    exact shannonEntropyReal_nonneg (P.map W)
  have htoReal_le : (mutualInfoRV Sstar D P).toReal ≤ shannonEntropyRVReal W P := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmi_le
    rwa [ENNReal.toReal_ofReal hnonneg] at h
  have hdiv_le : (mutualInfoRV Sstar D P).toReal / 2 ≤ shannonEntropyRVReal W P / 2 :=
    div_le_div_of_nonneg_right htoReal_le (by norm_num)
  exact hbound.trans (add_le_add le_rfl (Real.sqrt_le_sqrt hdiv_le))

/-- **Finite-message screening alphabet-size bound**: under the same hypotheses,
$P(\theta_{S^\star} \notin C_{S^\star}(D)) \le \alpha + \sqrt{\log |\mathcal{W}| / 2}$. -/
theorem selectedNoncoverageProb_finite_message_le_log_card
    {𝒮 𝒟 𝒲 𝒰 Θ Ω : Type*}
    [MeasurableSpace 𝒮] [MeasurableSpace 𝒟] [MeasurableSpace 𝒲]
    [Fintype 𝒲] [MeasurableSingletonClass 𝒲] [MeasurableSpace 𝒰] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {θ : 𝒮 → Θ} {C : 𝒮 → 𝒟 → Set Θ}
    {D : Ω → 𝒟} {φ : 𝒟 → 𝒲} {U : Ω → 𝒰} {A : 𝒲 → 𝒰 → 𝒮} {α : ℝ}
    (hD : AEMeasurable D P) (hφ : Measurable φ) (hU : AEMeasurable U P)
    (hind_U : IndepFun U D P) (hA : Measurable (Function.uncurry A))
    (hm : MeasurableSet (noncoverageProdSet θ C))
    (hcov : HasFixedNoncoverage θ C D P α) :
    selectedNoncoverageProb θ C (fun ω ↦ A (φ (D ω)) (U ω)) D P ≤
      α + Real.sqrt (Real.log (Fintype.card 𝒲) / 2) := by
  have hent := selectedNoncoverageProb_finite_message_le_entropy hD hφ hU hind_U hA hm hcov
  have hW : AEMeasurable (φ ∘ D) P := hφ.comp_aemeasurable hD
  have hPW : IsProbabilityMeasure (P.map (φ ∘ D)) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hW .univ, Set.preimage_univ, measure_univ]⟩
  have hle_card : shannonEntropyRVReal (φ ∘ D) P ≤ Real.log (Fintype.card 𝒲) := by
    rw [shannonEntropyRVReal_def]
    exact shannonEntropyReal_le_log_card (P.map (φ ∘ D))
  have hdiv : shannonEntropyRVReal (φ ∘ D) P / 2 ≤ Real.log (Fintype.card 𝒲) / 2 :=
    div_le_div_of_nonneg_right hle_card (by norm_num)
  exact hent.trans (add_le_add le_rfl (Real.sqrt_le_sqrt hdiv))

/-- **Concrete `Bool` witness for finite-message screening**: on $D = \mathrm{id}$ under
$P = N(0, 1)$ with the threshold message $\varphi(d) = \mathbf{1}_{d \ge 0} \in \mathrm{Bool}$,
there exist targets $\theta$, confidence intervals $C$, and selector $\mathcal{A}$ jointly
satisfying all hypotheses of the finite-message screening bound with non-degenerate fixed-target
noncoverage $1/2$, message entropy $H_P(\varphi(D)) = \log 2$, and selected noncoverage exceeding
$1/2$ while obeying the entropy bound. -/
theorem exists_finite_message_bool_witness :
    ∃ (θ : Bool → ℝ) (C : Bool → ℝ → Set ℝ) (A : Bool → Unit → Bool),
      Measurable (fun d : ℝ ↦ decide (0 ≤ d)) ∧
      Measurable (Function.uncurry A) ∧
      IndepFun (fun _ : ℝ ↦ ()) id (gaussianReal 0 1) ∧
      MeasurableSet (noncoverageProdSet θ C) ∧
      (∀ s : Bool, (gaussianReal 0 1).real {d | θ s ∉ C s d} = 1 / 2) ∧
      HasFixedNoncoverage θ C id (gaussianReal 0 1) (1 / 2) ∧
      shannonEntropyRVReal ((fun d : ℝ ↦ decide (0 ≤ d)) ∘ id) (gaussianReal 0 1) =
        Real.log 2 ∧
      selectedNoncoverageProb θ C (fun d ↦ A (decide (0 ≤ d)) ()) id (gaussianReal 0 1) = 1 ∧
      selectedNoncoverageProb θ C (fun d ↦ A (decide (0 ≤ d)) ()) id (gaussianReal 0 1) ≤
        1 / 2 + Real.sqrt
          (shannonEntropyRVReal ((fun d : ℝ ↦ decide (0 ≤ d)) ∘ id) (gaussianReal 0 1) / 2) := by
  let P : Measure ℝ := gaussianReal 0 1
  let φ : ℝ → Bool := fun d ↦ decide (0 ≤ d)
  let θ : Bool → ℝ := fun _ ↦ 0
  let C : Bool → ℝ → Set ℝ := fun b d ↦ if b then Set.Iic d else Set.Ici d
  let A : Bool → Unit → Bool := fun w _ ↦ !w
  let U : ℝ → Unit := fun _ ↦ ()
  have hφ : Measurable φ := by
    refine measurable_to_countable' fun b ↦ ?_
    cases b
    · have hpre : φ ⁻¹' {false} = Set.Iio 0 := by ext d; simp [φ]
      rw [hpre]
      exact measurableSet_Iio
    · have hpre : φ ⁻¹' {true} = Set.Ici 0 := by ext d; simp [φ]
      rw [hpre]
      exact measurableSet_Ici
  have hA : Measurable (Function.uncurry A) := measurable_of_finite _
  have hind_U : IndepFun U id P := indepFun_const_left () id
  have hnull : NullSingletonClass P := nullSingletonClass_gaussianReal one_ne_zero
  have hfib_true : {d : ℝ | θ true ∉ C true d} = Set.Iio 0 := by
    ext d
    simp [θ, C]
  have hfib_false : {d : ℝ | θ false ∉ C false d} = Set.Ioi 0 := by
    ext d
    simp [θ, C]
  have hm : MeasurableSet (noncoverageProdSet θ C) := by
    refine measurableSet_noncoverageProdSet_of_countable fun s ↦ ?_
    cases s
    · rw [hfib_false]; exact measurableSet_Ioi
    · rw [hfib_true]; exact measurableSet_Iio
  have hnoncov_eq : ∀ s : Bool, P.real {d | θ s ∉ C s d} = 1 / 2 := fun s ↦ by
    cases s
    · rw [hfib_false, TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 one_ne_zero 0,
        sub_self, zero_div, TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
    · rw [hfib_true, measureReal_congr (Iio_ae_eq_Iic (μ := P)), ← cdf_eq_real,
        TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
  have hcov : HasFixedNoncoverage θ C id P (1 / 2) := by
    rw [hasFixedNoncoverage_iff]
    intro s
    exact (hnoncov_eq s).le
  have hPφ : IsProbabilityMeasure (P.map φ) :=
    ⟨by rw [Measure.map_apply hφ .univ, Set.preimage_univ, measure_univ]⟩
  have hent : shannonEntropyRVReal (φ ∘ id) P = Real.log 2 := by
    rw [Function.comp_id, shannonEntropyRVReal_def,
      show Real.log 2 = Real.log (Fintype.card Bool) by simp,
      shannonEntropyReal_eq_log_card_iff]
    intro b
    rw [Measure.map_apply hφ (measurableSet_singleton b), Fintype.card_bool]
    cases b
    · have hpre : φ ⁻¹' {false} = Set.Iio 0 := by ext d; simp [φ]
      rw [hpre, measure_congr (Iio_ae_eq_Iic (μ := P))]
      have hc : P.real (Set.Iic 0) = 1 / 2 := by
        rw [← cdf_eq_real, TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
      have hof := congrArg ENNReal.ofReal hc
      rw [ofReal_measureReal (measure_ne_top P _), one_div,
        ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat] at hof
      simpa using hof
    · have hpre : φ ⁻¹' {true} = Set.Ici 0 := by ext d; simp [φ]
      have hcompl : (Set.Ici (0 : ℝ)) = (Set.Iio 0)ᶜ := by ext d; simp
      rw [hpre, hcompl, prob_compl_eq_one_sub measurableSet_Iio,
        measure_congr (Iio_ae_eq_Iic (μ := P))]
      have hc : P.real (Set.Iic 0) = 1 / 2 := by
        rw [← cdf_eq_real, TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
      have hof := congrArg ENNReal.ofReal hc
      rw [ofReal_measureReal (measure_ne_top P _), one_div,
        ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat] at hof
      rw [hof]
      norm_num
  have hsel : selectedNoncoverageProb θ C (fun d ↦ A (φ d) ()) id P = 1 := by
    rw [selectedNoncoverageProb_def, noncoverageEvent_def]
    have hev : {ω : ℝ | θ (A (φ ω) ()) ∉ C (A (φ ω) ()) (id ω)} = ({0} : Set ℝ)ᶜ := by
      ext d
      by_cases hd : 0 ≤ d
      · have hφd : φ d = true := by simp [φ, hd]
        dsimp only [θ, C, A, id_eq]
        simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_singleton_iff]
        rw [hφd]
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Set.mem_Ici, not_le]
        exact ⟨fun h ↦ h.ne', fun hne ↦ lt_of_le_of_ne hd (Ne.symm hne)⟩
      · have hlt : d < 0 := lt_of_not_ge hd
        have hφd : φ d = false := by simp [φ, hd]
        dsimp only [θ, C, A, id_eq]
        simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_singleton_iff]
        rw [hφd]
        simp only [Bool.not_false, ↓reduceIte, Set.mem_Iic, not_le]
        exact ⟨fun h ↦ h.ne, fun _ ↦ hlt⟩
    rw [hev, measureReal_compl (measurableSet_singleton 0), probReal_univ,
      measureReal_def, measure_singleton, ENNReal.toReal_zero, sub_zero]
  have hbound := selectedNoncoverageProb_finite_message_le_entropy
    measurable_id.aemeasurable hφ measurable_const.aemeasurable hind_U hA hm hcov
  exact ⟨θ, C, A, hφ, hA, hind_U, hm, hnoncov_eq, hcov, hent, hsel, hbound⟩

end FiniteMessageScreening

/-! ### 3. Section 5 Illustration: Normal Means, Same-Sample, Split-Sample, and Noisy Screening -/

section Illustration

/-- Joint law of an $n \times p$ matrix $X = (X_{ij})$ of i.i.d. standard normal coordinates. -/
noncomputable def illustrationMeasure (n p : ℕ) : Measure (Fin n → Fin p → ℝ) :=
  Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin p ↦ gaussianReal 0 1

/-- Definitional unfolding of `illustrationMeasure`. -/
theorem illustrationMeasure_def (n p : ℕ) :
    illustrationMeasure n p =
      Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin p ↦ gaussianReal 0 1 := rfl

/-- `illustrationMeasure n p` is a probability measure for all `n, p : ℕ`. -/
instance instIsProbabilityMeasureIllustrationMeasure (n p : ℕ) :
    IsProbabilityMeasure (illustrationMeasure n p) := by
  rw [illustrationMeasure_def]
  infer_instance

private def sigmaProdEquiv (α β : Type*) : (Σ _ : α, β) ≃ (Σ _ : β, α) where
  toFun p := ⟨p.2, p.1⟩
  invFun p := ⟨p.2, p.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma measurePreserving_transpose_illustrationMeasure (n p : ℕ) :
    MeasurePreserving (fun (X : Fin n → Fin p → ℝ) j i ↦ X i j)
      (illustrationMeasure n p)
      (Measure.pi fun _ : Fin p ↦ Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) := by
  let e₁ := (MeasurableEquiv.piCurry fun _ : Fin n ↦ fun _ : Fin p ↦ ℝ).symm
  let e₂ := MeasurableEquiv.piCongrLeft (fun _ : Σ _ : Fin p, Fin n ↦ ℝ)
    (sigmaProdEquiv (Fin n) (Fin p))
  let e₃ := MeasurableEquiv.piCurry fun _ : Fin p ↦ fun _ : Fin n ↦ ℝ
  have h1 : MeasurePreserving e₁ (illustrationMeasure n p)
      (Measure.pi fun _ : Σ _ : Fin n, Fin p ↦ gaussianReal 0 1) := by
    rw [illustrationMeasure_def]
    exact (TauCeti.measurePreserving_piCurry
      (fun _ : Fin n ↦ fun _ : Fin p ↦ gaussianReal 0 1)).symm
  have h2 : MeasurePreserving e₂
      (Measure.pi fun _ : Σ _ : Fin n, Fin p ↦ gaussianReal 0 1)
      (Measure.pi fun _ : Σ _ : Fin p, Fin n ↦ gaussianReal 0 1) :=
    measurePreserving_piCongrLeft (fun _ : Σ _ : Fin p, Fin n ↦ gaussianReal 0 1)
      (sigmaProdEquiv (Fin n) (Fin p))
  have h3 : MeasurePreserving e₃
      (Measure.pi fun _ : Σ _ : Fin p, Fin n ↦ gaussianReal 0 1)
      (Measure.pi fun _ : Fin p ↦ Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) :=
    TauCeti.measurePreserving_piCurry (fun _ : Fin p ↦ fun _ : Fin n ↦ gaussianReal 0 1)
  have hfun : (fun (X : Fin n → Fin p → ℝ) j i ↦ X i j) = ⇑e₃ ∘ ⇑e₂ ∘ ⇑e₁ := rfl
  rw [hfun]
  exact (h3.comp h2).comp h1

/-- Each entry `X i j` under `illustrationMeasure n p` has the standard Gaussian law. -/
theorem hasLaw_eval_illustrationMeasure (n p : ℕ) (i : Fin n) (j : Fin p) :
    HasLaw (fun X : Fin n → Fin p → ℝ ↦ X i j) (gaussianReal 0 1) (illustrationMeasure n p) := by
  have hrow : MeasurePreserving (fun X : Fin n → Fin p → ℝ ↦ X i)
      (illustrationMeasure n p) (Measure.pi fun _ : Fin p ↦ gaussianReal 0 1) := by
    rw [illustrationMeasure_def]
    exact measurePreserving_eval _ i
  have hcol : MeasurePreserving (fun v : Fin p → ℝ ↦ v j)
      (Measure.pi fun _ : Fin p ↦ gaussianReal 0 1) (gaussianReal 0 1) :=
    measurePreserving_eval _ j
  exact (hcol.comp hrow).hasLaw

/-- Every coordinate observation $X_{ij}$ has zero mean under `illustrationMeasure n p`. -/
theorem integral_eval_illustrationMeasure (n p : ℕ) (i : Fin n) (j : Fin p) :
    ∫ X, X i j ∂illustrationMeasure n p = 0 := by
  rw [(hasLaw_eval_illustrationMeasure n p i j).integral_eq, integral_id_gaussianReal]

/-- Sample mean $\widehat\theta_j = n^{-1}\sum_{i=1}^n X_{ij}$ of the $j$-th coordinate. -/
noncomputable def sampleMean (n p : ℕ) (X : Fin n → Fin p → ℝ) (j : Fin p) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, X i j

/-- Definitional unfolding of `sampleMean`. -/
theorem sampleMean_def (n p : ℕ) (X : Fin n → Fin p → ℝ) (j : Fin p) :
    sampleMean n p X j = (n : ℝ)⁻¹ * ∑ i : Fin n, X i j := rfl

/-- Evaluation of `sampleMean`. -/
@[simp, grind =]
theorem sampleMean_apply (n p : ℕ) (X : Fin n → Fin p → ℝ) (j : Fin p) :
    sampleMean n p X j = (n : ℝ)⁻¹ * ∑ i : Fin n, X i j := rfl

/-- Coordinate sample mean `X ↦ sampleMean n p X j` is measurable. -/
@[fun_prop]
theorem measurable_sampleMean (n p : ℕ) (j : Fin p) :
    Measurable (fun X ↦ sampleMean n p X j) := by
  simp_rw [sampleMean_apply]
  fun_prop

/-- Sample mean vector `X ↦ sampleMean n p X` is measurable. -/
@[fun_prop]
theorem measurable_sampleMean_fun (n p : ℕ) : Measurable (sampleMean n p) :=
  measurable_pi_iff.mpr (measurable_sampleMean n p)

/-- Normal confidence interval $\widehat\theta_j \pm z n^{-1/2}$ for the $j$-th coordinate mean. -/
noncomputable def normalCI (n p : ℕ) (z : ℝ) (j : Fin p) (X : Fin n → Fin p → ℝ) : Set ℝ :=
  Set.Icc (sampleMean n p X j - z * (Real.sqrt n)⁻¹)
    (sampleMean n p X j + z * (Real.sqrt n)⁻¹)

/-- Definitional unfolding of `normalCI`. -/
theorem normalCI_def (n p : ℕ) (z : ℝ) (j : Fin p) (X : Fin n → Fin p → ℝ) :
    normalCI n p z j X =
      Set.Icc (sampleMean n p X j - z * (Real.sqrt n)⁻¹)
        (sampleMean n p X j + z * (Real.sqrt n)⁻¹) := rfl

/-- Membership characterization for `normalCI`. -/
@[simp, grind =]
theorem mem_normalCI_iff {n p : ℕ} {z t : ℝ} {j : Fin p} {X : Fin n → Fin p → ℝ} :
    t ∈ normalCI n p z j X ↔
      sampleMean n p X j - z * (Real.sqrt n)⁻¹ ≤ t ∧
        t ≤ sampleMean n p X j + z * (Real.sqrt n)⁻¹ := Iff.rfl

/-- Zero population mean target vector $\theta_j = E(X_{ij}) = 0$. -/
def illustrationTarget (p : ℕ) : Fin p → ℝ := 0

/-- Definitional unfolding of `illustrationTarget`. -/
theorem illustrationTarget_def (p : ℕ) : illustrationTarget p = (0 : Fin p → ℝ) := rfl

/-- Coordinatewise evaluation of `illustrationTarget`. -/
@[simp, grind =]
theorem illustrationTarget_apply (p : ℕ) (j : Fin p) : illustrationTarget p j = 0 := rfl

/-- Product-measurability of `noncoverageProdSet (illustrationTarget p) (normalCI n p z)`. -/
theorem measurableSet_noncoverageProdSet_normalCI (n p : ℕ) (z : ℝ) :
    MeasurableSet (noncoverageProdSet (illustrationTarget p) (normalCI n p z)) := by
  refine measurableSet_noncoverageProdSet_of_countable fun j ↦ ?_
  have heq : {X | illustrationTarget p j ∉ normalCI n p z j X} =
      {X | (0 : ℝ) < sampleMean n p X j - z * (Real.sqrt n)⁻¹} ∪
        {X | sampleMean n p X j + z * (Real.sqrt n)⁻¹ < 0} := by
    ext X
    simp only [Set.mem_ofPred_eq, illustrationTarget_apply, mem_normalCI_iff, not_and_or, not_le,
      Set.mem_union]
  rw [heq]
  exact (measurableSet_lt measurable_const
    ((measurable_sampleMean n p j).sub measurable_const)).union
    (measurableSet_lt ((measurable_sampleMean n p j).add measurable_const) measurable_const)

/-- Deterministic argmax selector `argmaxCoord p hp v : Fin p` returning the first coordinate
attaining $\max_{1 \le j \le p} v_j$. -/
noncomputable def argmaxCoord (p : ℕ) (hp : 0 < p) (v : Fin p → ℝ) : Fin p :=
  ((List.finRange p).argmax v).getD ⟨0, hp⟩

/-- Definitional unfolding of `argmaxCoord`. -/
theorem argmaxCoord_def (p : ℕ) (hp : 0 < p) (v : Fin p → ℝ) :
    argmaxCoord p hp v = ((List.finRange p).argmax v).getD ⟨0, hp⟩ := rfl

private lemma list_argmax_finRange_eq_some (p : ℕ) (hp : 0 < p) (v : Fin p → ℝ) :
    (List.finRange p).argmax v = some (argmaxCoord p hp v) := by
  have hne_list : List.finRange p ≠ [] := by
    rw [ne_eq, List.finRange_eq_nil_iff]
    exact hp.ne'
  have hne_opt : (List.finRange p).argmax v ≠ none := by
    rw [ne_eq, List.argmax_eq_none]
    exact hne_list
  obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.mp hne_opt
  have harg : argmaxCoord p hp v = m := by
    rw [argmaxCoord_def, hm, Option.getD_some]
  rwa [harg]

/-- Every coordinate value is at most the value at `argmaxCoord p hp v`. -/
theorem le_apply_argmaxCoord (p : ℕ) (hp : 0 < p) (v : Fin p → ℝ) (j : Fin p) :
    v j ≤ v (argmaxCoord p hp v) :=
  List.le_of_mem_argmax (List.mem_finRange j) (list_argmax_finRange_eq_some p hp v)

/-- The value of `v` at `argmaxCoord p hp v` equals `Finset.univ.sup' _ v`. -/
theorem apply_argmaxCoord_eq_finset_sup' (p : ℕ) (hp : 0 < p) (v : Fin p → ℝ) :
    v (argmaxCoord p hp v) = Finset.univ.sup' ⟨⟨0, hp⟩, Finset.mem_univ _⟩ v :=
  le_antisymm
    (Finset.le_sup' v (Finset.mem_univ (argmaxCoord p hp v)))
    (Finset.sup'_le _ _ fun j _ ↦ le_apply_argmaxCoord p hp v j)

/-- `argmaxCoord p hp : (Fin p → ℝ) → Fin p` is measurable. -/
@[fun_prop]
theorem measurable_argmaxCoord (p : ℕ) (hp : 0 < p) : Measurable (argmaxCoord p hp) := by
  refine measurable_to_countable' fun m ↦ ?_
  have hpre : argmaxCoord p hp ⁻¹' {m} =
      (⋂ a : Fin p, {v : Fin p → ℝ | v a ≤ v m}) ∩
        ⋂ a : Fin p, if (List.finRange p).idxOf m ≤ (List.finRange p).idxOf a then
          Set.univ else {v : Fin p → ℝ | v a < v m} := by
    ext v
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_ofPred_eq]
    constructor
    · intro hm
      have hmem := (List.mem_argmax_iff.mp
        (hm ▸ list_argmax_finRange_eq_some p hp v))
      refine ⟨fun a ↦ hmem.2.1 a (List.mem_finRange a), fun a ↦ ?_⟩
      split_ifs with hidx
      · trivial
      · exact lt_of_not_ge fun hle ↦ hidx (hmem.2.2 a (List.mem_finRange a) hle)
    · rintro ⟨hle, hlt⟩
      have hmem : m ∈ (List.finRange p).argmax v := by
        refine List.mem_argmax_iff.mpr ⟨List.mem_finRange m, fun a _ ↦ hle a, fun {a} _ hma ↦ ?_⟩
        by_contra hidx
        have hlt_a := hlt a
        simp only [hidx, ↓reduceIte] at hlt_a
        exact hlt_a.not_ge hma
      have hsome := list_argmax_finRange_eq_some p hp v
      rw [Option.mem_def] at hmem
      exact Option.some.inj (hsome.symm.trans hmem)
  rw [hpre]
  refine (MeasurableSet.iInter fun a ↦
    measurableSet_le (measurable_pi_apply a) (measurable_pi_apply m)).inter
    (MeasurableSet.iInter fun a ↦ ?_)
  split_ifs
  · exact MeasurableSet.univ
  · exact measurableSet_lt (measurable_pi_apply a) (measurable_pi_apply m)

/-- Standard normal quantile function $z_u = \Phi^{-1}(u)$
(evaluating `(gaussianReal 0 1).quantile`). -/
noncomputable def stdNormQuantile (u : ℝ) : ℝ :=
  (gaussianReal 0 1).quantile u

/-- Definitional unfolding of `stdNormQuantile`. -/
theorem stdNormQuantile_def (u : ℝ) :
    stdNormQuantile u = (gaussianReal 0 1).quantile u := rfl

/-- Exact quantile inversion for `stdNormQuantile`: $\Phi(\Phi^{-1}(u)) = u$ for $u \in (0, 1)$. -/
@[simp, grind =]
theorem cdf_stdNormQuantile {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    cdf (gaussianReal 0 1) (stdNormQuantile u) = u := by
  have hnull : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  exact Measure.cdf_quantile_of_noAtoms (gaussianReal 0 1) hu.1 hu.2

/-- Strict positivity of `stdNormQuantile u` for $u \in (1 / 2, 1)$. -/
theorem stdNormQuantile_pos {u : ℝ} (hu : u ∈ Set.Ioo (1 / 2) 1) :
    0 < stdNormQuantile u := by
  rw [stdNormQuantile_def, Measure.lt_quantile_iff _ (by linarith [hu.1]) hu.2,
    TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
  exact hu.1

private lemma hasLaw_scaled_sum_pi (n : ℕ) (c : ℝ) :
    HasLaw (fun v : Fin n → ℝ ↦ c * ∑ i : Fin n, v i)
      (gaussianReal 0 ⟨c ^ 2 * (n : ℝ), mul_nonneg (sq_nonneg c) (Nat.cast_nonneg n)⟩)
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) := by
  let ν : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
  have hind : iIndepFun (fun (i : Fin n) (v : Fin n → ℝ) ↦ v i) ν :=
    iIndepFun_pi fun _ ↦ aemeasurable_id
  have hcoord : ∀ i : Fin n, HasLaw (fun v : Fin n → ℝ ↦ v i) (gaussianReal 0 1) ν :=
    fun i ↦ (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) i).hasLaw
  have hgauss_sum : HasGaussianLaw (fun v : Fin n → ℝ ↦ ∑ i : Fin n, v i) ν :=
    hind.hasGaussianLaw_fun_sum fun i ↦ (hcoord i).hasGaussianLaw
  have hgauss : HasGaussianLaw (fun v : Fin n → ℝ ↦ c * ∑ i : Fin n, v i) ν := by
    simpa only [smul_eq_mul] using hgauss_sum.fun_smul c
  have hmean : (∫ v : Fin n → ℝ, c * ∑ i : Fin n, v i ∂ν) = 0 := by
    have hint_coord : ∀ i : Fin n, Integrable (fun v : Fin n → ℝ ↦ v i) ν :=
      fun i ↦ (hcoord i).hasGaussianLaw.integrable
    rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hint_coord i]
    have hzero : ∀ i : Fin n, ∫ v : Fin n → ℝ, v i ∂ν = 0 := fun i ↦ by
      rw [(hcoord i).integral_eq, integral_id_gaussianReal]
    simp [hzero]
  have hvar : Var[fun v : Fin n → ℝ ↦ c * ∑ i : Fin n, v i; ν] = c ^ 2 * (n : ℝ) := by
    have hmem : MemLp (fun v : Fin n → ℝ ↦ ∑ i : Fin n, v i) 2 ν := hgauss_sum.memLp_two
    rw [variance_const_mul,
      show (fun v : Fin n → ℝ ↦ ∑ i : Fin n, v i) = ∑ i : Fin n, fun v : Fin n → ℝ ↦ id (v i) by
        ext v; simp]
    dsimp only [ν]
    rw [variance_sum_pi (fun _ : Fin n ↦ memLp_id_gaussianReal 2)]
    simp [variance_id_gaussianReal]
  have hlaw := hgauss.map_eq_gaussianReal
  rw [hmean, hvar] at hlaw
  refine ⟨hgauss.aemeasurable, ?_⟩
  rw [hlaw]
  congr 1
  apply NNReal.coe_injective
  rw [Real.coe_toNNReal _ (mul_nonneg (sq_nonneg c) (Nat.cast_nonneg n))]
  rfl

private lemma iIndepFun_col_map_illustrationMeasure {n p : ℕ}
    (g : (Fin n → ℝ) → ℝ) (hg : Measurable g) :
    iIndepFun (fun (j : Fin p) (X : Fin n → Fin p → ℝ) ↦ g (fun i ↦ X i j))
      (illustrationMeasure n p) := by
  let ν : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
  have hmp := measurePreserving_transpose_illustrationMeasure n p
  have hmap : (illustrationMeasure n p).map
      (fun (X : Fin n → Fin p → ℝ) (j : Fin p) ↦ g (fun i ↦ X i j)) =
      Measure.pi fun _ : Fin p ↦ ν.map g := by
    have hg_pi : Measurable (fun (Y : Fin p → Fin n → ℝ) j ↦ g (Y j)) :=
      measurable_pi_iff.mpr fun j ↦ hg.comp (measurable_pi_apply j)
    have hcomp : (fun (X : Fin n → Fin p → ℝ) (j : Fin p) ↦ g (fun i ↦ X i j)) =
        (fun (Y : Fin p → Fin n → ℝ) j ↦ g (Y j)) ∘ fun X j i ↦ X i j := rfl
    rw [hcomp, ← Measure.map_map hg_pi hmp.measurable, hmp.map_eq,
      Measure.pi_map_pi fun _ ↦ hg.aemeasurable]
  have hlaw_each : ∀ j : Fin p,
      HasLaw (fun X : Fin n → Fin p → ℝ ↦ g (fun i ↦ X i j)) (ν.map g)
        (illustrationMeasure n p) := fun j ↦ by
    have hmp_j := (measurePreserving_eval (fun _ : Fin p ↦ ν) j).comp hmp
    exact (hasLaw_map hg.aemeasurable).comp hmp_j.hasLaw
  have hmeas_all : Measurable
      (fun (X : Fin n → Fin p → ℝ) (j : Fin p) ↦ g (fun i ↦ X i j)) :=
    measurable_pi_iff.mpr fun j ↦
      hg.comp (measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply j).comp (measurable_pi_apply i))
  exact (iIndepFun_iff_hasLaw_pi_pi hlaw_each).mpr ⟨hmeas_all.aemeasurable, hmap⟩

/-- Under `illustrationMeasure n p`, each sample mean `X ↦ sampleMean n p X j` has law
$N(0, n^{-1})$. -/
theorem hasLaw_sampleMean (n p : ℕ) (j : Fin p) :
    HasLaw (fun X ↦ sampleMean n p X j)
      (gaussianReal 0 ⟨(n : ℝ)⁻¹, inv_nonneg.mpr n.cast_nonneg⟩)
      (illustrationMeasure n p) := by
  let ν : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
  have hmp_j : MeasurePreserving (fun (X : Fin n → Fin p → ℝ) i ↦ X i j)
      (illustrationMeasure n p) ν :=
    (measurePreserving_eval (fun _ : Fin p ↦ ν) j).comp
      (measurePreserving_transpose_illustrationMeasure n p)
  have hsum := hasLaw_scaled_sum_pi n (n : ℝ)⁻¹
  have hcomp := hsum.comp hmp_j.hasLaw
  have hvar : (⟨(n : ℝ)⁻¹ ^ 2 * (n : ℝ),
      mul_nonneg (sq_nonneg _) n.cast_nonneg⟩ : ℝ≥0) =
      ⟨(n : ℝ)⁻¹, inv_nonneg.mpr n.cast_nonneg⟩ := by
    apply NNReal.coe_injective
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      field_simp [hn']
  rw [hvar] at hcomp
  exact hcomp

/-- Under `illustrationMeasure n p` with $n > 0$, each scaled sample mean
$\sqrt{n}\,\widehat\theta_j$ is standard normal $N(0, 1)$. -/
theorem hasLaw_scaledSampleMean {n : ℕ} (hn : 0 < n) (p : ℕ) (j : Fin p) :
    HasLaw (fun X ↦ Real.sqrt n * sampleMean n p X j) (gaussianReal 0 1)
      (illustrationMeasure n p) := by
  let ν : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
  have hmp_j : MeasurePreserving (fun (X : Fin n → Fin p → ℝ) i ↦ X i j)
      (illustrationMeasure n p) ν :=
    (measurePreserving_eval (fun _ : Fin p ↦ ν) j).comp
      (measurePreserving_transpose_illustrationMeasure n p)
  have hsum := hasLaw_scaled_sum_pi n (Real.sqrt n * (n : ℝ)⁻¹)
  have hcomp := hsum.comp hmp_j.hasLaw
  have hvar : (⟨(Real.sqrt n * (n : ℝ)⁻¹) ^ 2 * (n : ℝ),
      mul_nonneg (sq_nonneg _) n.cast_nonneg⟩ : ℝ≥0) = 1 := by
    apply NNReal.coe_injective
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    change (Real.sqrt n * (n : ℝ)⁻¹) ^ 2 * (n : ℝ) = 1
    rw [mul_pow, Real.sq_sqrt n.cast_nonneg]
    field_simp [hn']
  rw [hvar] at hcomp
  refine hcomp.congr (ae_of_all _ fun X ↦ ?_)
  simp [sampleMean_apply, mul_assoc]

/-- The scaled coordinate sample means $\sqrt{n}\,\widehat\theta_j$ ($j = 1, \dots, p$) are
mutually independent under `illustrationMeasure n p`. -/
theorem iIndepFun_scaledSampleMean (n p : ℕ) :
    iIndepFun (fun j X ↦ Real.sqrt n * sampleMean n p X j) (illustrationMeasure n p) := by
  let g : (Fin n → ℝ) → ℝ := fun v ↦ Real.sqrt n * ((n : ℝ)⁻¹ * ∑ i : Fin n, v i)
  have hg : Measurable g := by fun_prop
  simpa [g, sampleMean_apply] using iIndepFun_col_map_illustrationMeasure (n := n) (p := p) g hg

/-- Under `illustrationMeasure n p`, the sample-mean vector in $\mathbb{R}^p$ has law
$N(0, n^{-1} I_p)$. -/
theorem hasLaw_sampleMeanVec (n p : ℕ) :
    HasLaw (fun X ↦ WithLp.toLp 2 (sampleMean n p X))
      (multivariateGaussian 0 ((n : ℝ)⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ)))
      (illustrationMeasure n p) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hzero : (fun X ↦ WithLp.toLp 2 (sampleMean 0 p X)) =
        fun _ : Fin 0 → Fin p → ℝ ↦ (0 : EuclideanSpace ℝ (Fin p)) := by
      funext X
      ext j
      simp [sampleMean_apply]
    rw [hzero, Nat.cast_zero, inv_zero, zero_smul,
      TauCeti.Probability.multivariateGaussian_zero_right]
    exact hasLaw_dirac_of_ae_eq EventuallyEq.rfl
  · have hpi : HasLaw (fun X j ↦ Real.sqrt n * sampleMean n p X j)
        (Measure.pi fun _ : Fin p ↦ gaussianReal 0 1) (illustrationMeasure n p) :=
      (iIndepFun_scaledSampleMean n p).hasLaw_pi (fun j ↦ hasLaw_scaledSampleMean hn p j)
    have htoLp :
        HasLaw (fun X ↦ WithLp.toLp 2 fun j ↦ Real.sqrt n * sampleMean n p X j)
          (multivariateGaussian (0 : EuclideanSpace ℝ (Fin p)) 1)
          (illustrationMeasure n p) := by
      have hmeas_toLp :
          Measurable (WithLp.toLp 2 : (Fin p → ℝ) → EuclideanSpace ℝ (Fin p)) :=
        (PiLp.continuous_toLp 2 (fun _ : Fin p ↦ ℝ)).measurable
      have h1 := (hasLaw_map (P := Measure.pi fun _ : Fin p ↦ gaussianReal 0 1)
        hmeas_toLp.aemeasurable).comp hpi
      have hpi0 := TauCeti.Probability.multivariateGaussian_one_eq_map_pi
        (0 : EuclideanSpace ℝ (Fin p))
      simp only [PiLp.zero_apply] at hpi0
      rwa [← hpi0] at h1
    have haff : ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin p)) 1).map
        fun z ↦ (0 : EuclideanSpace ℝ (Fin p)) + (Real.sqrt n)⁻¹ • z) =
        multivariateGaussian 0 (((Real.sqrt n)⁻¹ ^ 2) • (1 : Matrix (Fin p) (Fin p) ℝ)) := by
      simpa using TauCeti.Probability.map_add_smul_multivariateGaussian
        (0 : EuclideanSpace ℝ (Fin p)) Matrix.PosSemidef.one 0 (Real.sqrt n)⁻¹
    have hscale := (HasLaw.comp ⟨by fun_prop, haff⟩ htoLp)
    have hsq : ((Real.sqrt n)⁻¹ ^ 2 : ℝ) = (n : ℝ)⁻¹ := by
      rw [inv_pow, Real.sq_sqrt n.cast_nonneg]
    rw [hsq] at hscale
    refine hscale.congr (ae_of_all _ fun X ↦ ?_)
    ext j
    have hsqrt_ne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
    simp [hsqrt_ne]

/-- The covariance matrix of the sample-mean vector under `illustrationMeasure n p` is
$n^{-1} I_p$. -/
@[simp]
theorem covMatrix_map_sampleMeanVec (n p : ℕ) :
    TauCeti.covMatrix ((illustrationMeasure n p).map fun X ↦ WithLp.toLp 2 (sampleMean n p X)) =
      (n : ℝ)⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ) := by
  rw [(hasLaw_sampleMeanVec n p).map_eq]
  exact TauCeti.Probability.covMatrix_multivariateGaussian 0
    (Matrix.PosSemidef.one.smul (inv_nonneg.mpr n.cast_nonneg))

private lemma zero_mem_Icc_inv_sqrt_iff {n : ℕ} (hn : 0 < n) (m z : ℝ) :
    (0 : ℝ) ∈ Set.Icc (m - z * (Real.sqrt n)⁻¹) (m + z * (Real.sqrt n)⁻¹) ↔
      -z ≤ Real.sqrt n * m ∧ Real.sqrt n * m ≤ z := by
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  simp only [Set.mem_Icc]
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : -z * (Real.sqrt n)⁻¹ ≤ m := by linarith
    have h2' : m ≤ z * (Real.sqrt n)⁻¹ := by linarith
    constructor
    · calc -z = (-z * (Real.sqrt n)⁻¹) * Real.sqrt n := by field_simp [hsqrt_pos.ne']
        _ ≤ m * Real.sqrt n := mul_le_mul_of_nonneg_right h1' hsqrt_pos.le
        _ = Real.sqrt n * m := mul_comm _ _
    · calc Real.sqrt n * m = m * Real.sqrt n := mul_comm _ _
        _ ≤ (z * (Real.sqrt n)⁻¹) * Real.sqrt n := mul_le_mul_of_nonneg_right h2' hsqrt_pos.le
        _ = z := by field_simp [hsqrt_pos.ne']
  · rintro ⟨h1, h2⟩
    have h1' : -z * (Real.sqrt n)⁻¹ ≤ m := by
      calc -z * (Real.sqrt n)⁻¹ ≤ (Real.sqrt n * m) * (Real.sqrt n)⁻¹ :=
            mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hsqrt_pos.le)
        _ = m := by field_simp [hsqrt_pos.ne']
    have h2' : m ≤ z * (Real.sqrt n)⁻¹ := by
      calc m = (Real.sqrt n * m) * (Real.sqrt n)⁻¹ := by field_simp [hsqrt_pos.ne']
        _ ≤ z * (Real.sqrt n)⁻¹ := mul_le_mul_of_nonneg_right h2 (inv_nonneg.mpr hsqrt_pos.le)
    exact ⟨by linarith, by linarith⟩

/-- **Fixed-target noncoverage of normal intervals**: for any fixed coordinate $j$ and
$n > 0, z \ge 0$, the interval `normalCI n p z j` has noncoverage probability
$2(1 - \Phi(z))$. -/
theorem fixedNoncoverage_normalCI {n : ℕ} (hn : 0 < n) (p : ℕ) {z : ℝ} (hz : 0 ≤ z) (j : Fin p) :
    (illustrationMeasure n p).real {X | illustrationTarget p j ∉ normalCI n p z j X} =
      2 * (1 - cdf (gaussianReal 0 1) z) := by
  let Z : (Fin n → Fin p → ℝ) → ℝ := fun X ↦ Real.sqrt n * sampleMean n p X j
  have hZ : HasLaw Z (gaussianReal 0 1) (illustrationMeasure n p) :=
    hasLaw_scaledSampleMean hn p j
  have hcov_set : {X | illustrationTarget p j ∈ normalCI n p z j X} =
      {X | Z X ∈ Set.Icc (-z) z} := by
    ext X
    simp only [Set.mem_ofPred_eq, illustrationTarget_apply, normalCI_def, Set.mem_Icc, Z]
    exact zero_mem_Icc_inv_sqrt_iff hn (sampleMean n p X j) z
  have hmeas_cov : MeasurableSet {X | illustrationTarget p j ∈ normalCI n p z j X} := by
    rw [hcov_set]
    exact measurableSet_Icc.preimage (by fun_prop : Measurable Z)
  have hcompl : {X | illustrationTarget p j ∉ normalCI n p z j X} =
      {X | illustrationTarget p j ∈ normalCI n p z j X}ᶜ := rfl
  rw [hcompl, measureReal_compl hmeas_cov, probReal_univ, hcov_set,
    hZ.measureReal_eq (p := fun y ↦ y ∈ Set.Icc (-z) z) measurableSet_Icc,
    show {x : ℝ | x ∈ Set.Icc (-z) z} = Set.Icc (-z) z from rfl,
    TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one 0 one_ne_zero (by linarith)
      Set.Ioo_subset_Icc_self Subset.rfl,
    sub_zero, sub_zero, NNReal.coe_one, Real.sqrt_one, div_one, div_one,
    TauCeti.Probability.cdf_gaussianReal_zero_one_neg z]
  ring

/-- **Fixed-target calibration at quantile $z_{\alpha/2}$**: for $\alpha \in (0, 1)$ and $n > 0$,
`normalCI n p (stdNormQuantile (1 - α / 2))` has exact noncoverage $\alpha$ at every coordinate and
satisfies `HasFixedNoncoverage`. -/
theorem hasFixedNoncoverage_normalCI_quantile {n : ℕ} (hn : 0 < n) (p : ℕ)
    {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    (∀ j : Fin p,
      (illustrationMeasure n p).real
        {X | illustrationTarget p j ∉ normalCI n p (stdNormQuantile (1 - α / 2)) j X} = α) ∧
    HasFixedNoncoverage (illustrationTarget p)
      (normalCI n p (stdNormQuantile (1 - α / 2))) id (illustrationMeasure n p) α := by
  have hu : 1 - α / 2 ∈ Set.Ioo (1 / 2) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
  have hz_pos : 0 < stdNormQuantile (1 - α / 2) := stdNormQuantile_pos hu
  have hcdf : cdf (gaussianReal 0 1) (stdNormQuantile (1 - α / 2)) = 1 - α / 2 :=
    cdf_stdNormQuantile ⟨by linarith [hu.1], hu.2⟩
  have hfixed : ∀ j : Fin p,
      (illustrationMeasure n p).real
        {X | illustrationTarget p j ∉ normalCI n p (stdNormQuantile (1 - α / 2)) j X} = α := by
    intro j
    rw [fixedNoncoverage_normalCI hn p hz_pos.le j, hcdf]
    ring
  refine ⟨hfixed, ?_⟩
  rw [hasFixedNoncoverage_iff]
  intro j
  exact (hfixed j).le

private lemma sameSample_mem_normalCI_iff {n p : ℕ} (hn : 0 < n) (hp : 0 < p) {z : ℝ} :
    ∀ X : Fin n → Fin p → ℝ,
      (illustrationTarget p (argmaxCoord p hp (sampleMean n p X)) ∈
        normalCI n p z (argmaxCoord p hp (sampleMean n p X)) X) ↔
      (-z ≤ Finset.univ.sup' ⟨⟨0, hp⟩, Finset.mem_univ _⟩
          (fun j ↦ Real.sqrt n * sampleMean n p X j) ∧
        Finset.univ.sup' ⟨⟨0, hp⟩, Finset.mem_univ _⟩
          (fun j ↦ Real.sqrt n * sampleMean n p X j) ≤ z) := by
  intro X
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hsup : Finset.univ.sup' ⟨⟨0, hp⟩, Finset.mem_univ _⟩
      (fun j ↦ Real.sqrt n * sampleMean n p X j) =
      Real.sqrt n * sampleMean n p X (argmaxCoord p hp (sampleMean n p X)) := by
    rw [apply_argmaxCoord_eq_finset_sup' p hp (sampleMean n p X)]
    exact (Finset.apply_sup'_eq_sup'_comp ⟨⟨0, hp⟩, Finset.mem_univ _⟩
      (fun t : ℝ ↦ Real.sqrt n * t) (fun _ _ ↦ mul_max_of_nonneg _ _ hsqrt_pos.le)).symm
  rw [hsup, illustrationTarget_apply, normalCI_def]
  exact zero_mem_Icc_inv_sqrt_iff hn (sampleMean n p X (argmaxCoord p hp (sampleMean n p X))) z

/-- **Exact same-sample normal-means coverage formula**: for $n > 0$, $p > 0$, and $z \ge 0$, the
same-sample argmax selector covers zero with probability $\Phi(z)^p - \Phi(-z)^p$. -/
theorem sameSampleCoverage_normalCI_eq {n p : ℕ} (hn : 0 < n) (hp : 0 < p) {z : ℝ} (hz : 0 ≤ z) :
    (illustrationMeasure n p).real
        {X | illustrationTarget p (argmaxCoord p hp (sampleMean n p X)) ∈
          normalCI n p z (argmaxCoord p hp (sampleMean n p X)) X} =
      cdf (gaussianReal 0 1) z ^ p - cdf (gaussianReal 0 1) (-z) ^ p := by
  have hne : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  let Z : Fin p → (Fin n → Fin p → ℝ) → ℝ := fun j X ↦ Real.sqrt n * sampleMean n p X j
  let M : (Fin n → Fin p → ℝ) → ℝ :=
    fun X ↦ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ Z j X)
  have hZ_meas : ∀ j : Fin p, Measurable (Z j) := fun j ↦ by
    simp_rw [Z]
    fun_prop
  have hM_meas : Measurable M := by
    simp only [M, Finset.sup'_univ_eq_ciSup]
    exact Measurable.iSup hZ_meas
  have hcov_eq : {X | illustrationTarget p (argmaxCoord p hp (sampleMean n p X)) ∈
      normalCI n p z (argmaxCoord p hp (sampleMean n p X)) X} =
      {X | -z ≤ M X ∧ M X ≤ z} := by
    ext X
    exact sameSample_mem_normalCI_iff hn hp X
  have hsdiff : {X | -z ≤ M X ∧ M X ≤ z} = {X | M X ≤ z} \ {X | M X < -z} := by
    ext X
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff, not_lt]
    exact and_comm
  have hsub : {X | M X < -z} ⊆ {X | M X ≤ z} := by
    intro X hX
    simp only [Set.mem_ofPred_eq] at hX ⊢
    linarith
  have hlt_meas : MeasurableSet {X | M X < -z} := measurableSet_lt hM_meas measurable_const
  have hnull_eq : illustrationMeasure n p {X | M X = -z} = 0 := by
    have hsub_union : {X | M X = -z} ⊆ ⋃ j : Fin p, {X | Z j X = -z} := by
      intro X hX
      obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j ↦ Z j X)
      exact Set.mem_iUnion.mpr ⟨j, by simpa [M, ← hj] using hX⟩
    refine measure_mono_null hsub_union (measure_iUnion_null fun j ↦ ?_)
    have hnull_gauss : NullSingletonClass (gaussianReal 0 1) :=
      nullSingletonClass_gaussianReal one_ne_zero
    rw [(hasLaw_scaledSampleMean hn p j).measure_eq (p := fun y ↦ y = -z)
      (measurableSet_singleton (-z))]
    exact measure_singleton (-z)
  have hlt_ae : {X | M X < -z} =ᵐ[illustrationMeasure n p] {X | M X ≤ -z} := by
    have hsdiff_eq : {X | M X ≤ -z} \ {X | M X < -z} = {X | M X = -z} := by
      ext X
      simp only [Set.mem_sdiff, Set.mem_ofPred_eq, not_lt]
      exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h1 h2, fun h ↦ ⟨h.le, h.ge⟩⟩
    have h1 : (illustrationMeasure n p) ({X | M X < -z} \ {X | M X ≤ -z}) = 0 := by
      rw [show {X | M X < -z} \ {X | M X ≤ -z} = ∅ by
          ext X
          simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
            not_and, not_le]
          intro h1 h2
          exact h1.not_ge h2.le,
        measure_empty]
    have h2 : (illustrationMeasure n p) ({X | M X ≤ -z} \ {X | M X < -z}) = 0 := by
      rwa [hsdiff_eq]
    exact ae_eq_set.mpr ⟨h1, h2⟩
  rw [hcov_eq, hsdiff, measureReal_sdiff hsub hlt_meas, measureReal_congr hlt_ae]
  have hmax_z : (illustrationMeasure n p).real {X | M X ≤ z} =
      cdf (gaussianReal 0 1) z ^ p := by
    have h := TauCeti.Probability.measureReal_setOf_max_le_iid
      (iIndepFun_scaledSampleMean n p) (fun j ↦ hasLaw_scaledSampleMean hn p j) z
    simpa only [M, Z, Fintype.card_fin] using h
  have hmax_nz : (illustrationMeasure n p).real {X | M X ≤ -z} =
      cdf (gaussianReal 0 1) (-z) ^ p := by
    have h := TauCeti.Probability.measureReal_setOf_max_le_iid
      (iIndepFun_scaledSampleMean n p) (fun j ↦ hasLaw_scaledSampleMean hn p j) (-z)
    simpa only [M, Z, Fintype.card_fin] using h
  rw [hmax_z, hmax_nz]

/-- Exact same-sample noncoverage probability for `argmaxCoord` under `illustrationMeasure n p`. -/
theorem selectedNoncoverageProb_sameSample_eq {n p : ℕ} (hn : 0 < n) (hp : 0 < p) {z : ℝ}
    (hz : 0 ≤ z) :
    selectedNoncoverageProb (illustrationTarget p) (normalCI n p z)
        (fun X ↦ argmaxCoord p hp (sampleMean n p X)) id (illustrationMeasure n p) =
      1 - (cdf (gaussianReal 0 1) z ^ p - cdf (gaussianReal 0 1) (-z) ^ p) := by
  have hmeas_ev : MeasurableSet
      (noncoverageEvent (illustrationTarget p) (normalCI n p z)
        (fun X ↦ argmaxCoord p hp (sampleMean n p X)) id) := by
    rw [noncoverageEvent_eq_preimage]
    exact (measurableSet_noncoverageProdSet_normalCI n p z).preimage
      (((measurable_argmaxCoord p hp).comp (measurable_sampleMean_fun n p)).prodMk measurable_id)
  have hcompl : {X | illustrationTarget p (argmaxCoord p hp (sampleMean n p X)) ∈
      normalCI n p z (argmaxCoord p hp (sampleMean n p X)) X} =
      (noncoverageEvent (illustrationTarget p) (normalCI n p z)
        (fun X ↦ argmaxCoord p hp (sampleMean n p X)) id)ᶜ := by
    ext X
    simp [noncoverageEvent_def]
  have hmeas_cov : MeasurableSet
      {X | illustrationTarget p (argmaxCoord p hp (sampleMean n p X)) ∈
        normalCI n p z (argmaxCoord p hp (sampleMean n p X)) X} := by
    rw [hcompl]
    exact hmeas_ev.compl
  have hnoncov_eq : noncoverageEvent (illustrationTarget p) (normalCI n p z)
      (fun X ↦ argmaxCoord p hp (sampleMean n p X)) id =
      {X | illustrationTarget p (argmaxCoord p hp (sampleMean n p X)) ∈
        normalCI n p z (argmaxCoord p hp (sampleMean n p X)) X}ᶜ := by
    ext X
    simp [noncoverageEvent_def]
  rw [selectedNoncoverageProb_def, hnoncov_eq, probReal_compl_eq_one_sub hmeas_cov,
    sameSampleCoverage_normalCI_eq hn hp hz]

/-- **Strict upper bound below $\Phi(z)^p$**: for $n > 0, p > 0, z \ge 0$, exact same-sample
normal-means coverage is strictly smaller than $\Phi(z)^p$. -/
theorem sameSampleCoverage_normalCI_lt_cdf_pow {n p : ℕ} (hn : 0 < n) (hp : 0 < p) {z : ℝ}
    (hz : 0 ≤ z) :
    (illustrationMeasure n p).real
        {X | illustrationTarget p (argmaxCoord p hp (sampleMean n p X)) ∈
          normalCI n p z (argmaxCoord p hp (sampleMean n p X)) X} <
      cdf (gaussianReal 0 1) z ^ p := by
  rw [sameSampleCoverage_normalCI_eq hn hp hz]
  have hpos : 0 < cdf (gaussianReal 0 1) (-z) ^ p :=
    pow_pos (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero (-z)) p
  linarith

/-- **Normal-means numerical illustration at $n = 400, p = 50, \alpha = 1 / 20$**: verifies exact
fixed-target coverage $1 - 1 / 20$, `HasFixedNoncoverage`, exact same-sample coverage
$\Phi(z)^{50} - \Phi(-z)^{50}$, and strict inequality $< \Phi(z)^{50}$. -/
theorem illustration_sameSample_400_50 :
    let α : ℝ := 1 / 20
    let z : ℝ := stdNormQuantile (1 - α / 2)
    (∀ j : Fin 50,
      (illustrationMeasure 400 50).real
        {X | illustrationTarget 50 j ∈ normalCI 400 50 z j X} = 1 - α) ∧
    HasFixedNoncoverage (illustrationTarget 50) (normalCI 400 50 z) id
      (illustrationMeasure 400 50) α ∧
    (illustrationMeasure 400 50).real
        {X | illustrationTarget 50 (argmaxCoord 50 (by norm_num) (sampleMean 400 50 X)) ∈
          normalCI 400 50 z (argmaxCoord 50 (by norm_num) (sampleMean 400 50 X)) X} =
      cdf (gaussianReal 0 1) z ^ 50 - cdf (gaussianReal 0 1) (-z) ^ 50 ∧
    (illustrationMeasure 400 50).real
        {X | illustrationTarget 50 (argmaxCoord 50 (by norm_num) (sampleMean 400 50 X)) ∈
          normalCI 400 50 z (argmaxCoord 50 (by norm_num) (sampleMean 400 50 X)) X} <
      cdf (gaussianReal 0 1) z ^ 50 := by
  intro α z
  have hα : α ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num [α], by norm_num [α]⟩
  have hz_pos : 0 < z := stdNormQuantile_pos ⟨by norm_num [α], by norm_num [α]⟩
  obtain ⟨hnoncov, hfixed⟩ := hasFixedNoncoverage_normalCI_quantile (n := 400) (by norm_num) 50 hα
  have hcov_fixed : ∀ j : Fin 50,
      (illustrationMeasure 400 50).real {X | illustrationTarget 50 j ∈ normalCI 400 50 z j X} =
        1 - α := fun j ↦ by
    have hmeas : MeasurableSet {X | illustrationTarget 50 j ∈ normalCI 400 50 z j X} := by
      have heq : {X | illustrationTarget 50 j ∈ normalCI 400 50 z j X} =
          (fun X ↦ (j, X)) ⁻¹'
            (noncoverageProdSet (illustrationTarget 50) (normalCI 400 50 z))ᶜ := by
        ext X
        simp
      rw [heq]
      exact (measurableSet_noncoverageProdSet_normalCI 400 50 z).compl.preimage
        measurable_prodMk_left
    have hcompl : {X | illustrationTarget 50 j ∉ normalCI 400 50 z j X} =
        {X | illustrationTarget 50 j ∈ normalCI 400 50 z j X}ᶜ := rfl
    have h1 := hnoncov j
    rw [hcompl, probReal_compl_eq_one_sub hmeas] at h1
    linarith
  exact ⟨hcov_fixed, hfixed,
    sameSampleCoverage_normalCI_eq (by norm_num) (by norm_num) hz_pos.le,
    sameSampleCoverage_normalCI_lt_cdf_pow (by norm_num) (by norm_num) hz_pos.le⟩

private lemma hasFixedNoncoverage_of_measurePreserving {𝒮 𝒟 Θ Ω : Type*}
    [MeasurableSpace 𝒮] [MeasurableSpace 𝒟] [MeasurableSpace Ω]
    {θ : 𝒮 → Θ} {C : 𝒮 → 𝒟 → Set Θ} {π : Ω → 𝒟} {P : Measure Ω} {μ : Measure 𝒟} {α : ℝ}
    (hπ : MeasurePreserving π P μ) (hm : MeasurableSet (noncoverageProdSet θ C))
    (hcov : HasFixedNoncoverage θ C id μ α) :
    HasFixedNoncoverage θ C π P α := by
  rw [hasFixedNoncoverage_iff]
  intro s
  have hs : MeasurableSet {d | θ s ∉ C s d} := by
    simpa [preimage_mk_noncoverageProdSet] using hm.preimage measurable_prodMk_left
  have hpre : {ω | θ s ∉ C s (π ω)} = π ⁻¹' {d | θ s ∉ C s d} := rfl
  rw [hpre, ← map_measureReal_apply hπ.measurable hs, hπ.map_eq]
  exact (hasFixedNoncoverage_iff.mp hcov) s

/-- **Split-sample normal-means design**: selecting the argmax coordinate on an independent first
sample and evaluating `normalCI` on the second sample under
`(illustrationMeasure n p).prod (illustrationMeasure n p)` satisfies
`selectedNoncoverageProb ≤ α`. -/
theorem selectedNoncoverageProb_splitSample_le {n p : ℕ} (hn : 0 < n) (hp : 0 < p)
    {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    selectedNoncoverageProb (illustrationTarget p)
      (normalCI n p (stdNormQuantile (1 - α / 2)))
      (fun ω ↦ argmaxCoord p hp (sampleMean n p ω.1)) Prod.snd
      ((illustrationMeasure n p).prod (illustrationMeasure n p)) ≤ α := by
  let P := (illustrationMeasure n p).prod (illustrationMeasure n p)
  let z := stdNormQuantile (1 - α / 2)
  have hS : AEMeasurable (fun ω : (Fin n → Fin p → ℝ) × (Fin n → Fin p → ℝ) ↦
      argmaxCoord p hp (sampleMean n p ω.1)) P :=
    ((measurable_argmaxCoord p hp).comp ((measurable_sampleMean_fun n p).comp
      measurable_fst)).aemeasurable
  have hD : AEMeasurable (Prod.snd : (Fin n → Fin p → ℝ) × (Fin n → Fin p → ℝ) → _) P :=
    measurable_snd.aemeasurable
  have hind : IndepFun
      (fun ω : (Fin n → Fin p → ℝ) × (Fin n → Fin p → ℝ) ↦
        argmaxCoord p hp (sampleMean n p ω.1))
      Prod.snd P :=
    indepFun_prod ((measurable_argmaxCoord p hp).comp (measurable_sampleMean_fun n p))
      measurable_id
  have hm : MeasurableSet (noncoverageProdSet (illustrationTarget p) (normalCI n p z)) :=
    measurableSet_noncoverageProdSet_normalCI n p z
  have hcov : HasFixedNoncoverage (illustrationTarget p) (normalCI n p z) Prod.snd P α :=
    hasFixedNoncoverage_of_measurePreserving measurePreserving_snd hm
      (hasFixedNoncoverage_normalCI_quantile hn p hα).2
  exact selectedNoncoverageProb_le_of_indepFun hS hD hind hm hcov

/-- Joint probability measure of the data matrix $X$ and independent additive Gaussian noise
$\xi \sim N(0, \tau^2 I_p)$ for the noisy-screening normal-means design. -/
noncomputable def illustrationNoisyMeasure (n p : ℕ) (τ : ℝ) :
    Measure ((Fin n → Fin p → ℝ) × EuclideanSpace ℝ (Fin p)) :=
  (illustrationMeasure n p).prod (multivariateGaussian 0 (τ ^ 2 • (1 : Matrix (Fin p) (Fin p) ℝ)))

/-- Definitional unfolding of `illustrationNoisyMeasure`. -/
theorem illustrationNoisyMeasure_def (n p : ℕ) (τ : ℝ) :
    illustrationNoisyMeasure n p τ =
      (illustrationMeasure n p).prod
        (multivariateGaussian 0 (τ ^ 2 • (1 : Matrix (Fin p) (Fin p) ℝ))) := rfl

/-- `illustrationNoisyMeasure n p τ` is a probability measure. -/
instance instIsProbabilityMeasureIllustrationNoisyMeasure (n p : ℕ) (τ : ℝ) :
    IsProbabilityMeasure (illustrationNoisyMeasure n p τ) := by
  rw [illustrationNoisyMeasure_def]
  infer_instance

/-- **Noisy-screening normal-means design**: applying
`selectedNoncoverageProb_noisy_gaussian_le_trace` with summary
$T(X) = \widehat\theta(X) \in \mathbb{R}^p$ and noise $\xi \sim N(0, \tau^2 I_p)$ yields
$P(\theta_{S^\star} \notin C_{S^\star}(X)) \le \alpha +
\sqrt{\frac{p}{4}\log\left(1 + \frac{1}{n\tau^2}\right)}$. -/
theorem selectedNoncoverageProb_illustration_noisy_le {n p : ℕ} (hn : 0 < n) (hp : 0 < p)
    {τ α : ℝ} (hτ : τ ≠ 0) (hα : α ∈ Set.Ioo 0 1) :
    selectedNoncoverageProb (illustrationTarget p)
      (normalCI n p (stdNormQuantile (1 - α / 2)))
      (fun ω ↦ argmaxCoord p hp (WithLp.toLp 2 (sampleMean n p ω.1) + ω.2)) Prod.fst
      (illustrationNoisyMeasure n p τ) ≤
      α + Real.sqrt ((p : ℝ) / 4 * Real.log (1 + 1 / ((n : ℝ) * τ ^ 2))) := by
  let P := illustrationNoisyMeasure n p τ
  let z := stdNormQuantile (1 - α / 2)
  let T : (Fin n → Fin p → ℝ) → EuclideanSpace ℝ (Fin p) :=
    fun X ↦ WithLp.toLp 2 (sampleMean n p X)
  let A : EuclideanSpace ℝ (Fin p) → Unit → Fin p := fun w _ ↦ argmaxCoord p hp w
  have hD : AEMeasurable Prod.fst P := measurable_fst.aemeasurable
  have hT : Measurable T :=
    (PiLp.continuous_toLp 2 (fun _ : Fin p ↦ ℝ)).measurable.comp (measurable_sampleMean_fun n p)
  have hfst_mp : MeasurePreserving Prod.fst P (illustrationMeasure n p) := by
    dsimp [P]
    rw [illustrationNoisyMeasure_def]
    exact measurePreserving_fst
  have hmap_fst : P.map Prod.fst = illustrationMeasure n p := hfst_mp.map_eq
  have hmap_T : P.map (T ∘ Prod.fst) = (illustrationMeasure n p).map T := by
    rw [← Measure.map_map hT measurable_fst, hmap_fst]
  have hTD_law : HasLaw (T ∘ Prod.fst)
      (multivariateGaussian 0 ((n : ℝ)⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ))) P :=
    ⟨hT.comp_aemeasurable hD, by rw [hmap_T, (hasLaw_sampleMeanVec n p).map_eq]⟩
  have hMem : MemLp (T ∘ Prod.fst) 2 P :=
    hTD_law.memLp IsGaussian.memLp_two_id
  have hξ : HasLaw Prod.snd
      (multivariateGaussian 0 (τ ^ 2 • (1 : Matrix (Fin p) (Fin p) ℝ))) P := by
    dsimp [P]
    rw [illustrationNoisyMeasure_def]
    exact (measurePreserving_snd (μ := illustrationMeasure n p)
      (ν := multivariateGaussian 0 (τ ^ 2 • (1 : Matrix (Fin p) (Fin p) ℝ)))).hasLaw
  have hind_ξ : IndepFun (Prod.snd : (Fin n → Fin p → ℝ) × EuclideanSpace ℝ (Fin p) → _)
      Prod.fst P := by
    dsimp [P]
    rw [illustrationNoisyMeasure_def]
    exact (indepFun_prod (measurable_id (α := Fin n → Fin p → ℝ))
      (measurable_id (α := EuclideanSpace ℝ (Fin p)))).symm
  have hU : AEMeasurable (fun _ : (Fin n → Fin p → ℝ) × EuclideanSpace ℝ (Fin p) ↦ ()) P :=
    measurable_const.aemeasurable
  have hind_U : IndepFun (fun _ ↦ ())
      (fun ω : (Fin n → Fin p → ℝ) × EuclideanSpace ℝ (Fin p) ↦ (ω.1, ω.2)) P :=
    indepFun_const_left () _
  have hA : Measurable (Function.uncurry A) :=
    ((measurable_argmaxCoord p hp).comp
      (PiLp.continuous_ofLp 2 (fun _ : Fin p ↦ ℝ)).measurable).comp measurable_fst
  have hm : MeasurableSet (noncoverageProdSet (illustrationTarget p) (normalCI n p z)) :=
    measurableSet_noncoverageProdSet_normalCI n p z
  have hcov : HasFixedNoncoverage (illustrationTarget p) (normalCI n p z) Prod.fst P α :=
    hasFixedNoncoverage_of_measurePreserving hfst_mp hm
      (hasFixedNoncoverage_normalCI_quantile hn p hα).2
  have hcov_mat : TauCeti.covMatrix (P.map (T ∘ Prod.fst)) =
      (n : ℝ)⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ) := by
    rw [hmap_T]
    exact covMatrix_map_sampleMeanVec n p
  have hv : (TauCeti.covMatrix (P.map (T ∘ Prod.fst))).trace ≤ (p : ℝ) / (n : ℝ) := by
    rw [hcov_mat, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    exact le_of_eq (by ring)
  have hprop2 := selectedNoncoverageProb_noisy_gaussian_le_trace
    hτ hD hT hMem hξ hind_ξ hU hind_U hA hm hcov hv
  have hdiv_eq : ((p : ℝ) / (n : ℝ)) / ((p : ℝ) * τ ^ 2) = 1 / ((n : ℝ) * τ ^ 2) := by
    have hp' : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    field_simp [hp', hn', hτ]
  simpa [A, T, z, P, hdiv_eq] using hprop2

end Illustration

end Papers.arxiv_2604_26706
