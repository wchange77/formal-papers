module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sunder Ram Krishnan,
"Improving Cramér--Rao Bound And Its Variants: An Extrinsic Geometry Perspective",
arXiv:2509.17886, https://arxiv.org/abs/2509.17886.
Original paper copyright (c) 2026 Sunder Ram Krishnan, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import PaperLib.InformationTheory.FisherInformation.Score.Basic
public import Papers.arxiv_2509_17886.Geometry

import PaperLib.Analysis.Calculus.FaaDiBrunoExt
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Exponential Bell Jet Expansions, Estimator Bridges, and Quadratic-Mean Score Equivalence

Exponential Faà di Bruno expansions of the square-root jets $\eta_k(\theta)$ in terms of the raw
log-likelihood scores $Y_k(\theta)$, low-order Gram and acceleration moment identities ($m = 1, 2$),
unbiased estimator score-correlation and variance identities, the square-root multiplication
isometry $\mathcal{J} : L^2(P_\theta) \simeq_{\ell_i} L^2(\mu)$, and the canonical bridge to
quadratic-mean differentiability (`InformationTheory.HasScoreAt` and
`InformationTheory.fisherInfo`), formalizing Section 2.3 and Section 2.4 of Sunder Ram Krishnan,
*Improving Cramér--Rao Bound And Its Variants: An Extrinsic Geometry Perspective*
(`CRB.tex`, `arXiv:2509.17886`).

## Main declarations

- `Papers.arxiv_2509_17886.pointwiseJet_eq_sqrtDensity_mul_completeExpBell`,
  `Papers.arxiv_2509_17886.jetLp_one_eq_half_scoreImageLp`,
  `Papers.arxiv_2509_17886.jetSubspace_one_eq_scoreImageSubspace_one`,
  `Papers.arxiv_2509_17886.inner_jetLp_one_self`,
  `Papers.arxiv_2509_17886.jetLp_eq_half_scoreImageLp_add_bellRemLp`,
  `Papers.arxiv_2509_17886.coeFn_bellRemLp`,
  `Papers.arxiv_2509_17886.jetGram_apply_eq_expectation_bell`,
  `Papers.arxiv_2509_17886.jetAccelVec_apply_eq_expectation_bell`,
  `Papers.arxiv_2509_17886.coeFn_jetLp_one`, `Papers.arxiv_2509_17886.coeFn_jetLp_two`,
  `Papers.arxiv_2509_17886.coeFn_jetLp_three`, `Papers.arxiv_2509_17886.jetGram_one_apply`,
  `Papers.arxiv_2509_17886.jetAccelVec_one_apply`,
  `Papers.arxiv_2509_17886.coeFn_secondFundVec_one`,
  `Papers.arxiv_2509_17886.jetGram_two_zero_one`, `Papers.arxiv_2509_17886.jetGram_two_one_one`,
  `Papers.arxiv_2509_17886.jetAccelVec_two_zero`, `Papers.arxiv_2509_17886.jetAccelVec_two_one`.
- `Papers.arxiv_2509_17886.integral_rawScore_one_eq_zero`,
  `Papers.arxiv_2509_17886.integral_centeredError_mul_rawScore_one`,
  `Papers.arxiv_2509_17886.inner_ambientErrorLp_jetLp_one`,
  `Papers.arxiv_2509_17886.variance_eq_norm_centeredErrorLp_sq`,
  `Papers.arxiv_2509_17886.variance_eq_norm_ambientErrorLp_sq`,
  `Papers.arxiv_2509_17886.weightIsometry_scoreLp`,
  `Papers.arxiv_2509_17886.weightIsometry_centeredErrorLp`,
  `Papers.arxiv_2509_17886.map_weightIsometry_scoreSubspace`,
  `Papers.arxiv_2509_17886.hasScoreAt_densityMeasure`,
  `Papers.arxiv_2509_17886.toReal_fisherInfo_densityMeasure_eq_rawFisherInfo`.

## Source correspondence

Source file: `CRB.tex` (`arXiv:2509.17886`):
- Section 2.1 (`CRB.tex:253–265`): `jetLp_one_eq_half_scoreImageLp`, `inner_jetLp_one_self`,
  `hasScoreAt_densityMeasure`, `toReal_fisherInfo_densityMeasure_eq_rawFisherInfo`.
- Section 2.3:
  `pointwiseJet_eq_sqrtDensity_mul_completeExpBell`, `jetGram_apply_eq_expectation_bell`,
  `jetAccelVec_apply_eq_expectation_bell`, `coeFn_jetLp_one`, `coeFn_jetLp_two`,
  `coeFn_jetLp_three`, `jetGram_one_apply`, `jetAccelVec_one_apply`, `coeFn_secondFundVec_one`,
  `jetGram_two_zero_one`, `jetGram_two_one_one`, `jetAccelVec_two_zero`, `jetAccelVec_two_one`.
- Section 2.4 & Section 4.1/4.3 setup: `jetLp_eq_half_scoreImageLp_add_bellRemLp`,
  `coeFn_bellRemLp`,
  `integral_rawScore_one_eq_zero`, `integral_centeredError_mul_rawScore_one`,
  `inner_ambientErrorLp_jetLp_one`, `variance_eq_norm_centeredErrorLp_sq`,
  `variance_eq_norm_ambientErrorLp_sq`,
  `weightIsometry_scoreLp`, `weightIsometry_centeredErrorLp`, `map_weightIsometry_scoreSubspace`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_17886

open MeasureTheory ProbabilityTheory Combinatorics Filter
open scoped InnerProductSpace Matrix Topology ENNReal Submodule

/-! ### 1. Section 2.3 Faà di Bruno, Bell remainder, and low-order moment formulas -/

section BellIdentities
variable {Ω : Type*} [MeasurableSpace Ω]

private theorem sqrt_mul_sqrt_comm {y a b : ℝ} (hy : 0 ≤ y) :
    (√y * a) * (√y * b) = y * (b * a) := by
  calc
    (√y * a) * (√y * b) = (√y * √y) * (b * a) := by ring
    _ = y * (b * a) := by rw [Real.mul_self_sqrt hy]

/-- Pointwise Faà di Bruno formula for statistical models: for `k ≤ N`,
$\eta_k(\theta) = s_\theta B_k(\frac{1}{2} Y_1, \dots, \frac{1}{2} Y_k)$ holds `μ`-a.e. -/
theorem pointwiseJet_eq_sqrtDensity_mul_completeExpBell {μ : Measure Ω} {f : ℝ → Ω → ℝ}
    {N k : ℕ} {θ : ℝ} (hM : IsRegularStatisticalModel μ f N θ) (hk : k ≤ N) :
    (fun x ↦ pointwiseJet f k θ x) =ᵐ[μ] fun x ↦
      sqrtDensity f θ x *
        completeExpBell k (fun r ↦ (1 / 2 : ℝ) * rawScore f r θ x) := by
  filter_upwards [hM.contDiffAt_density, hM.ae_pos] with x hcd hpos
  simpa only [pointwiseJet_apply, sqrtDensity_apply, rawScore_apply] using
    Real.iteratedDeriv_sqrt_eq_mul_completeExpBell (hcd.of_le (by exact_mod_cast hk)) hpos

/-- First-order jet equals half the first score image: $\eta_1 = \frac{1}{2} \widetilde{Y}_1$. -/
theorem jetLp_one_eq_half_scoreImageLp {μ : Measure Ω} {f : ℝ → Ω → ℝ} {N : ℕ} {θ : ℝ}
    (hM : IsRegularStatisticalModel μ f N θ) (hN : 1 ≤ N) :
    jetLp μ f 1 θ = (1 / 2 : ℝ) • scoreImageLp μ f 1 θ := by
  refine Lp.ext ?_
  filter_upwards [coeFn_jetLp (hM.memLp_jet 1 hN),
    pointwiseJet_eq_sqrtDensity_mul_completeExpBell hM hN,
    Lp.coeFn_smul (1 / 2 : ℝ) (scoreImageLp μ f 1 θ),
    coeFn_scoreImageLp (hM.memLp_scoreImageFun le_rfl hN)] with x hx1 hx2 hx3 hx4
  rw [hx1, hx2, hx3, Pi.smul_apply, hx4, completeExpBell_one]
  simp only [scoreImageFun_apply, smul_eq_mul]; ring

/-- The first-order jet subspace and first-order score-image subspace coincide:
$\mathcal{T}_1(\theta) = \widetilde{\mathcal{T}}_1(\theta)$. -/
theorem jetSubspace_one_eq_scoreImageSubspace_one {μ : Measure Ω} {f : ℝ → Ω → ℝ} {N : ℕ}
    {θ : ℝ} (hM : IsRegularStatisticalModel μ f N θ) (hN : 1 ≤ N) :
    jetSubspace μ f 1 θ = scoreImageSubspace μ f 1 θ := by
  have hrange_jet : Set.range (jetTuple μ f 1 θ) = {jetLp μ f 1 θ} := by
    ext v; simp only [Set.mem_range, Set.mem_singleton_iff, jetTuple_apply]
    exact ⟨fun ⟨i, hi⟩ ↦ by rw [← hi, Fin.eq_zero i]; rfl, fun hv ↦ ⟨0, hv.symm⟩⟩
  have hrange_score : Set.range (scoreImageTuple μ f 1 θ) = {scoreImageLp μ f 1 θ} := by
    ext v; simp only [Set.mem_range, Set.mem_singleton_iff, scoreImageTuple_apply]
    exact ⟨fun ⟨i, hi⟩ ↦ by rw [← hi, Fin.eq_zero i]; rfl, fun hv ↦ ⟨0, hv.symm⟩⟩
  rw [jetSubspace_def, scoreImageSubspace_def, hrange_jet, hrange_score,
    jetLp_one_eq_half_scoreImageLp hM hN]
  exact Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (by norm_num)) _

/-- Pullback metric identity: $\langle \eta_1, \eta_1 \rangle = \frac{1}{4} \mathcal{I}(\theta)$. -/
theorem inner_jetLp_one_self {μ : Measure Ω} {f : ℝ → Ω → ℝ} {N : ℕ} {θ : ℝ}
    (hM : IsRegularStatisticalModel μ f N θ) (hN : 1 ≤ N) :
    ⟪jetLp μ f 1 θ, jetLp μ f 1 θ⟫_ℝ = (1 / 4 : ℝ) * rawFisherInfo μ f θ := by
  rw [jetLp_one_eq_half_scoreImageLp hM hN, inner_smul_left, inner_smul_right,
    scoreImageLp_def, inner_toLpOrZero (hM.memLp_scoreImageFun le_rfl hN)
      (hM.memLp_scoreImageFun le_rfl hN), rawFisherInfo_def, integral_densityMeasure hM]
  simp only [RCLike.conj_to_real]
  rw [show (1 / 2 : ℝ) * ((1 / 2 : ℝ) * ∫ x, scoreImageFun f 1 θ x * scoreImageFun f 1 θ x ∂μ) =
      (1 / 4 : ℝ) * ∫ x, scoreImageFun f 1 θ x * scoreImageFun f 1 θ x ∂μ by ring]
  congr 1; refine integral_congr_ae ?_
  filter_upwards [hM.ae_nonneg] with x hx
  simp only [scoreImageFun_apply, sqrtDensity_apply]; nlinarith [Real.mul_self_sqrt hx]

/-- Decomposition $\eta_j = \frac{1}{2} \widetilde{Y}_j + W_j$ in $L^2(\mu)$. -/
theorem jetLp_eq_half_scoreImageLp_add_bellRemLp (μ : Measure Ω) (f : ℝ → Ω → ℝ) (j : ℕ)
    (θ : ℝ) : jetLp μ f j θ = (1 / 2 : ℝ) • scoreImageLp μ f j θ + bellRemLp μ f j θ := by
  rw [bellRemLp_def, add_sub_cancel]

/-- Almost-everywhere representative of the Bell remainder vector `bellRemLp`:
$W_j = s_\theta B_j^{\mathrm{rem}}(\frac{1}{2} Y_1, \dots, \frac{1}{2} Y_{j-1})$ for
$1 \le j \le N$. -/
theorem coeFn_bellRemLp {μ : Measure Ω} {f : ℝ → Ω → ℝ} {N j : ℕ} {θ : ℝ}
    (hM : IsRegularStatisticalModel μ f N θ) (hj1 : 1 ≤ j) (hjN : j ≤ N) :
    (bellRemLp μ f j θ : Ω → ℝ) =ᵐ[μ] bellRemFun f j θ := by
  rw [bellRemLp_def]
  filter_upwards [Lp.coeFn_sub (jetLp μ f j θ) ((1 / 2 : ℝ) • scoreImageLp μ f j θ),
    Lp.coeFn_smul (1 / 2 : ℝ) (scoreImageLp μ f j θ), coeFn_jetLp (hM.memLp_jet j hjN),
    coeFn_scoreImageLp (hM.memLp_scoreImageFun hj1 hjN),
    pointwiseJet_eq_sqrtDensity_mul_completeExpBell hM hjN]
    with x hsub hsmul hx_jet hx_score hx_bell
  rw [hsub, Pi.sub_apply, hsmul, Pi.smul_apply, hx_jet, hx_score, hx_bell,
    completeExpBell_eq_add_rem hj1]
  simp only [scoreImageFun_apply, bellRemFun_apply, smul_eq_mul]; ring

/-- Bell-polynomial expectation formula for the Gram matrix entries:
$G_{ij} = \mathbb{E}_\theta[B_{i+1}(\frac{1}{2} Y) B_{j+1}(\frac{1}{2} Y)]$. -/
theorem jetGram_apply_eq_expectation_bell {μ : Measure Ω} {f : ℝ → Ω → ℝ} {N m : ℕ} {θ : ℝ}
    (hM : IsRegularStatisticalModel μ f N θ) (hm : m ≤ N) (i j : Fin m) :
    jetGram μ f m θ i j =
      ∫ x, completeExpBell (i.val + 1) (fun r ↦ (1 / 2 : ℝ) * rawScore f r θ x) *
        completeExpBell (j.val + 1) (fun r ↦ (1 / 2 : ℝ) * rawScore f r θ x)
        ∂(densityMeasure μ f θ) := by
  have hi : i.val + 1 ≤ N := by omega
  have hj : j.val + 1 ≤ N := by omega
  rw [jetGram_apply, jetLp_def, jetLp_def, L2.inner_def, integral_densityMeasure hM]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_toLpOrZero (hM.memLp_jet _ hi), coeFn_toLpOrZero (hM.memLp_jet _ hj),
    pointwiseJet_eq_sqrtDensity_mul_completeExpBell hM hi,
    pointwiseJet_eq_sqrtDensity_mul_completeExpBell hM hj, hM.ae_nonneg]
    with x h1 h2 hb1 hb2 hnn
  rw [h1, h2, hb1, hb2]; simp only [RCLike.inner_apply, conj_trivial, sqrtDensity_apply]
  exact sqrt_mul_sqrt_comm hnn

/-- Bell-polynomial expectation formula for the acceleration vector entries:
$v_j = \mathbb{E}_\theta[B_{m+1}(\frac{1}{2} Y) B_{j+1}(\frac{1}{2} Y)]$. -/
theorem jetAccelVec_apply_eq_expectation_bell {μ : Measure Ω} {f : ℝ → Ω → ℝ} {N m : ℕ} {θ : ℝ}
    (hM : IsRegularStatisticalModel μ f N θ) (hm : m + 1 ≤ N) (j : Fin m) :
    jetAccelVec μ f m θ j =
      ∫ x, completeExpBell (m + 1) (fun r ↦ (1 / 2 : ℝ) * rawScore f r θ x) *
        completeExpBell (j.val + 1) (fun r ↦ (1 / 2 : ℝ) * rawScore f r θ x)
        ∂(densityMeasure μ f θ) := by
  have hj : j.val + 1 ≤ N := by omega
  rw [jetAccelVec_apply, jetLp_def, jetLp_def, L2.inner_def, integral_densityMeasure hM]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_toLpOrZero (hM.memLp_jet _ hm), coeFn_toLpOrZero (hM.memLp_jet _ hj),
    pointwiseJet_eq_sqrtDensity_mul_completeExpBell hM hm,
    pointwiseJet_eq_sqrtDensity_mul_completeExpBell hM hj, hM.ae_nonneg]
    with x h1 h2 hb1 hb2 hnn
  rw [h1, h2, hb1, hb2]; simp only [RCLike.inner_apply, conj_trivial, sqrtDensity_apply]
  exact sqrt_mul_sqrt_comm hnn

/-- Explicit `μ`-a.e. formula for the first jet: $\eta_1 = s_\theta \cdot \frac{1}{2} Y_1$. -/
theorem coeFn_jetLp_one {μ : Measure Ω} {f : ℝ → Ω → ℝ} {N : ℕ} {θ : ℝ}
    (hM : IsRegularStatisticalModel μ f N θ) (hN : 1 ≤ N) :
    (jetLp μ f 1 θ : Ω → ℝ) =ᵐ[μ] fun x ↦ sqrtDensity f θ x * ((1 / 2 : ℝ) * rawScore f 1 θ x) := by
  filter_upwards [coeFn_jetLp (hM.memLp_jet 1 hN),
    pointwiseJet_eq_sqrtDensity_mul_completeExpBell hM hN] with x h1 h2
  rw [h1, h2, completeExpBell_one]

/-- Explicit `μ`-a.e. formula for the second jet:
$\eta_2 = s_\theta \cdot (\frac{1}{4} Y_1^2 + \frac{1}{2} Y_2)$. -/
theorem coeFn_jetLp_two {μ : Measure Ω} {f : ℝ → Ω → ℝ} {N : ℕ} {θ : ℝ}
    (hM : IsRegularStatisticalModel μ f N θ) (hN : 2 ≤ N) :
    (jetLp μ f 2 θ : Ω → ℝ) =ᵐ[μ] fun x ↦
      sqrtDensity f θ x *
        ((1 / 4 : ℝ) * rawScore f 1 θ x ^ 2 + (1 / 2 : ℝ) * rawScore f 2 θ x) := by
  filter_upwards [coeFn_jetLp (hM.memLp_jet 2 hN),
    pointwiseJet_eq_sqrtDensity_mul_completeExpBell hM hN] with x h1 h2
  rw [h1, h2, completeExpBell_two]; ring

/-- Explicit `μ`-a.e. formula for the third jet:
$\eta_3 = s_\theta \cdot (\frac{1}{8} Y_1^3 + \frac{3}{4} Y_1 Y_2 + \frac{1}{2} Y_3)$. -/
theorem coeFn_jetLp_three {μ : Measure Ω} {f : ℝ → Ω → ℝ} {N : ℕ} {θ : ℝ}
    (hM : IsRegularStatisticalModel μ f N θ) (hN : 3 ≤ N) :
    (jetLp μ f 3 θ : Ω → ℝ) =ᵐ[μ] fun x ↦
      sqrtDensity f θ x * ((1 / 8 : ℝ) * rawScore f 1 θ x ^ 3 +
        (3 / 4 : ℝ) * rawScore f 1 θ x * rawScore f 2 θ x + (1 / 2 : ℝ) * rawScore f 3 θ x) := by
  filter_upwards [coeFn_jetLp (hM.memLp_jet 3 hN),
    pointwiseJet_eq_sqrtDensity_mul_completeExpBell hM hN] with x h1 h2
  rw [h1, h2, completeExpBell_three]; ring

/-- Order-1 Gram entry: $G_{11} = \frac{1}{4} \mathbb{E}_\theta[Y_1^2]$. -/
theorem jetGram_one_apply {μ : Measure Ω} {f : ℝ → Ω → ℝ} {N : ℕ} {θ : ℝ}
    (hM : IsRegularStatisticalModel μ f N θ) (hN : 1 ≤ N) :
    jetGram μ f 1 θ 0 0 = (1 / 4 : ℝ) * ∫ x, rawScore f 1 θ x ^ 2 ∂(densityMeasure μ f θ) := by
  simpa [jetGram_apply, rawFisherInfo_def] using inner_jetLp_one_self hM hN

/-- Order-1 acceleration component:
$v_1 = \frac{1}{4} \mathbb{E}_\theta[Y_2 Y_1] + \frac{1}{8} \mathbb{E}_\theta[Y_1^3]$. -/
theorem jetAccelVec_one_apply {μ : Measure Ω} {f : ℝ → Ω → ℝ} {N : ℕ} {θ : ℝ}
    (hM : IsRegularStatisticalModel μ f N θ) (hN : 2 ≤ N)
    (h12 : Integrable (fun x ↦ rawScore f 2 θ x * rawScore f 1 θ x) (densityMeasure μ f θ))
    (h13 : Integrable (fun x ↦ rawScore f 1 θ x ^ 3) (densityMeasure μ f θ)) :
    jetAccelVec μ f 1 θ 0 =
      (1 / 4 : ℝ) * ∫ x, rawScore f 2 θ x * rawScore f 1 θ x ∂(densityMeasure μ f θ) +
        (1 / 8 : ℝ) * ∫ x, rawScore f 1 θ x ^ 3 ∂(densityMeasure μ f θ) := by
  rw [jetAccelVec_apply_eq_expectation_bell hM hN 0]
  have heq : (fun x ↦
      completeExpBell 2 (fun r ↦ (1 / 2 : ℝ) * rawScore f r θ x) *
        completeExpBell 1 (fun r ↦ (1 / 2 : ℝ) * rawScore f r θ x)) =
      fun x ↦ (1 / 4 : ℝ) * (rawScore f 2 θ x * rawScore f 1 θ x) +
        (1 / 8 : ℝ) * rawScore f 1 θ x ^ 3 := by
    ext x; rw [completeExpBell_two, completeExpBell_one]; ring
  rw [Fin.val_zero, zero_add, heq,
    integral_add (h12.const_mul (1 / 4 : ℝ)) (h13.const_mul (1 / 8 : ℝ)),
    integral_const_mul, integral_const_mul]

/-- Explicit `μ`-a.e. representation of the order-1 second fundamental form:
$\mathrm{II}_1 = s_\theta (\frac{1}{2} Y_2 + \frac{1}{4} Y_1^2 -
\frac{v_1}{G_{11}} \cdot \frac{1}{2} Y_1)$. -/
theorem coeFn_secondFundVec_one {μ : Measure Ω} {f : ℝ → Ω → ℝ} {N : ℕ} {θ : ℝ}
    (hM : IsRegularStatisticalModel μ f N θ) (hN : 2 ≤ N)
    (hli : LinearIndependent ℝ (jetTuple μ f 1 θ)) :
    (secondFundVec μ f 1 θ : Ω → ℝ) =ᵐ[μ] fun x ↦
      sqrtDensity f θ x *
        ((1 / 2 : ℝ) * rawScore f 2 θ x + (1 / 4 : ℝ) * rawScore f 1 θ x ^ 2 -
          (jetAccelVec μ f 1 θ 0 / jetGram μ f 1 θ 0 0) * ((1 / 2 : ℝ) * rawScore f 1 θ x)) := by
  rw [secondFundVec_one hli]
  let c : ℝ := ⟪jetLp μ f 2 θ, jetLp μ f 1 θ⟫_ℝ / ⟪jetLp μ f 1 θ, jetLp μ f 1 θ⟫_ℝ
  filter_upwards [Lp.coeFn_sub (jetLp μ f 2 θ) (c • jetLp μ f 1 θ),
    Lp.coeFn_smul c (jetLp μ f 1 θ), coeFn_jetLp_one hM (by omega), coeFn_jetLp_two hM hN]
    with x hsub hsmul hx1 hx2
  rw [hsub, Pi.sub_apply, hsmul, Pi.smul_apply, hx1, hx2]
  simp only [c, jetAccelVec_apply, jetGram_apply, Fin.val_zero, zero_add, smul_eq_mul]; ring

/-- Order-2 off-diagonal Gram entry:
$G_{12} = \frac{1}{4} \mathbb{E}_\theta[Y_1 Y_2] + \frac{1}{8} \mathbb{E}_\theta[Y_1^3]$. -/
theorem jetGram_two_zero_one {μ : Measure Ω} {f : ℝ → Ω → ℝ} {N : ℕ} {θ : ℝ}
    (hM : IsRegularStatisticalModel μ f N θ) (hN : 2 ≤ N)
    (h12 : Integrable (fun x ↦ rawScore f 1 θ x * rawScore f 2 θ x) (densityMeasure μ f θ))
    (h13 : Integrable (fun x ↦ rawScore f 1 θ x ^ 3) (densityMeasure μ f θ)) :
    jetGram μ f 2 θ 0 1 =
      (1 / 4 : ℝ) * ∫ x, rawScore f 1 θ x * rawScore f 2 θ x ∂(densityMeasure μ f θ) +
        (1 / 8 : ℝ) * ∫ x, rawScore f 1 θ x ^ 3 ∂(densityMeasure μ f θ) := by
  rw [jetGram_apply_eq_expectation_bell hM hN 0 1]
  have heq : (fun x ↦
      completeExpBell 1 (fun r ↦ (1 / 2 : ℝ) * rawScore f r θ x) *
        completeExpBell 2 (fun r ↦ (1 / 2 : ℝ) * rawScore f r θ x)) =
      fun x ↦ (1 / 4 : ℝ) * (rawScore f 1 θ x * rawScore f 2 θ x) +
        (1 / 8 : ℝ) * rawScore f 1 θ x ^ 3 := by
    ext x; rw [completeExpBell_one, completeExpBell_two]; ring
  change ∫ x, completeExpBell 1 (fun r ↦ (1 / 2 : ℝ) * rawScore f r θ x) *
      completeExpBell 2 (fun r ↦ (1 / 2 : ℝ) * rawScore f r θ x)
      ∂(densityMeasure μ f θ) = _
  rw [heq, integral_add (h12.const_mul (1 / 4 : ℝ)) (h13.const_mul (1 / 8 : ℝ)),
    integral_const_mul, integral_const_mul]

/-- Order-2 bottom-right Gram entry:
$G_{22} = \frac{1}{4} \mathbb{E}_\theta[Y_2^2] + \frac{1}{4} \mathbb{E}_\theta[Y_2 Y_1^2] +
\frac{1}{16} \mathbb{E}_\theta[Y_1^4]$. -/
theorem jetGram_two_one_one {μ : Measure Ω} {f : ℝ → Ω → ℝ} {N : ℕ} {θ : ℝ}
    (hM : IsRegularStatisticalModel μ f N θ) (hN : 2 ≤ N)
    (h22 : Integrable (fun x ↦ rawScore f 2 θ x ^ 2) (densityMeasure μ f θ))
    (h211 : Integrable (fun x ↦ rawScore f 2 θ x * rawScore f 1 θ x ^ 2) (densityMeasure μ f θ))
    (h14 : Integrable (fun x ↦ rawScore f 1 θ x ^ 4) (densityMeasure μ f θ)) :
    jetGram μ f 2 θ 1 1 =
      (1 / 4 : ℝ) * ∫ x, rawScore f 2 θ x ^ 2 ∂(densityMeasure μ f θ) +
        (1 / 4 : ℝ) * ∫ x, rawScore f 2 θ x * rawScore f 1 θ x ^ 2 ∂(densityMeasure μ f θ) +
        (1 / 16 : ℝ) * ∫ x, rawScore f 1 θ x ^ 4 ∂(densityMeasure μ f θ) := by
  rw [jetGram_apply_eq_expectation_bell hM hN 1 1]
  have heq : (fun x ↦
      completeExpBell 2 (fun r ↦ (1 / 2 : ℝ) * rawScore f r θ x) *
        completeExpBell 2 (fun r ↦ (1 / 2 : ℝ) * rawScore f r θ x)) =
      fun x ↦ ((1 / 4 : ℝ) * rawScore f 2 θ x ^ 2 +
        (1 / 4 : ℝ) * (rawScore f 2 θ x * rawScore f 1 θ x ^ 2)) +
        (1 / 16 : ℝ) * rawScore f 1 θ x ^ 4 := by
    ext x; rw [completeExpBell_two]; ring
  change ∫ x, completeExpBell 2 (fun r ↦ (1 / 2 : ℝ) * rawScore f r θ x) *
      completeExpBell 2 (fun r ↦ (1 / 2 : ℝ) * rawScore f r θ x)
      ∂(densityMeasure μ f θ) = _
  have h12_int : Integrable (fun x ↦ (1 / 4 : ℝ) * rawScore f 2 θ x ^ 2 +
      (1 / 4 : ℝ) * (rawScore f 2 θ x * rawScore f 1 θ x ^ 2)) (densityMeasure μ f θ) :=
    (h22.const_mul (1 / 4 : ℝ)).add (h211.const_mul (1 / 4 : ℝ))
  rw [heq, integral_add h12_int (h14.const_mul (1 / 16 : ℝ)),
    integral_add (h22.const_mul (1 / 4 : ℝ)) (h211.const_mul (1 / 4 : ℝ)),
    integral_const_mul, integral_const_mul, integral_const_mul]

/-- Order-2 first acceleration component:
$v_1 = \frac{1}{4} \mathbb{E}_\theta[Y_3 Y_1] + \frac{3}{8} \mathbb{E}_\theta[Y_1^2 Y_2] +
\frac{1}{16} \mathbb{E}_\theta[Y_1^4]$. -/
theorem jetAccelVec_two_zero {μ : Measure Ω} {f : ℝ → Ω → ℝ} {N : ℕ} {θ : ℝ}
    (hM : IsRegularStatisticalModel μ f N θ) (hN : 3 ≤ N)
    (h31 : Integrable (fun x ↦ rawScore f 3 θ x * rawScore f 1 θ x) (densityMeasure μ f θ))
    (h122 : Integrable (fun x ↦ rawScore f 1 θ x ^ 2 * rawScore f 2 θ x) (densityMeasure μ f θ))
    (h14 : Integrable (fun x ↦ rawScore f 1 θ x ^ 4) (densityMeasure μ f θ)) :
    jetAccelVec μ f 2 θ 0 =
      (1 / 4 : ℝ) * ∫ x, rawScore f 3 θ x * rawScore f 1 θ x ∂(densityMeasure μ f θ) +
        (3 / 8 : ℝ) * ∫ x, rawScore f 1 θ x ^ 2 * rawScore f 2 θ x ∂(densityMeasure μ f θ) +
        (1 / 16 : ℝ) * ∫ x, rawScore f 1 θ x ^ 4 ∂(densityMeasure μ f θ) := by
  rw [jetAccelVec_apply_eq_expectation_bell hM hN 0]
  have heq : (fun x ↦
      completeExpBell 3 (fun r ↦ (1 / 2 : ℝ) * rawScore f r θ x) *
        completeExpBell 1 (fun r ↦ (1 / 2 : ℝ) * rawScore f r θ x)) =
      fun x ↦ ((1 / 4 : ℝ) * (rawScore f 3 θ x * rawScore f 1 θ x) +
        (3 / 8 : ℝ) * (rawScore f 1 θ x ^ 2 * rawScore f 2 θ x)) +
        (1 / 16 : ℝ) * rawScore f 1 θ x ^ 4 := by
    ext x; rw [completeExpBell_three, completeExpBell_one]; ring
  change ∫ x, completeExpBell 3 (fun r ↦ (1 / 2 : ℝ) * rawScore f r θ x) *
      completeExpBell 1 (fun r ↦ (1 / 2 : ℝ) * rawScore f r θ x)
      ∂(densityMeasure μ f θ) = _
  have h12_int : Integrable (fun x ↦ (1 / 4 : ℝ) * (rawScore f 3 θ x * rawScore f 1 θ x) +
      (3 / 8 : ℝ) * (rawScore f 1 θ x ^ 2 * rawScore f 2 θ x)) (densityMeasure μ f θ) :=
    (h31.const_mul (1 / 4 : ℝ)).add (h122.const_mul (3 / 8 : ℝ))
  rw [heq, integral_add h12_int (h14.const_mul (1 / 16 : ℝ)),
    integral_add (h31.const_mul (1 / 4 : ℝ)) (h122.const_mul (3 / 8 : ℝ)),
    integral_const_mul, integral_const_mul, integral_const_mul]

/-- Order-2 second acceleration component:
$v_2 = \mathbb{E}_\theta[(\frac{1}{2} Y_3 + \frac{3}{4} Y_1 Y_2 + \frac{1}{8} Y_1^3)
(\frac{1}{2} Y_2 + \frac{1}{4} Y_1^2)]$. -/
theorem jetAccelVec_two_one {μ : Measure Ω} {f : ℝ → Ω → ℝ} {N : ℕ} {θ : ℝ}
    (hM : IsRegularStatisticalModel μ f N θ) (hN : 3 ≤ N) :
    jetAccelVec μ f 2 θ 1 =
      ∫ x, ((1 / 2 : ℝ) * rawScore f 3 θ x +
          (3 / 4 : ℝ) * rawScore f 1 θ x * rawScore f 2 θ x + (1 / 8 : ℝ) * rawScore f 1 θ x ^ 3) *
        ((1 / 2 : ℝ) * rawScore f 2 θ x + (1 / 4 : ℝ) * rawScore f 1 θ x ^ 2)
        ∂(densityMeasure μ f θ) := by
  rw [jetAccelVec_apply_eq_expectation_bell hM hN 1]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  change completeExpBell 3 (fun r ↦ (1 / 2 : ℝ) * rawScore f r θ x) *
      completeExpBell 2 (fun r ↦ (1 / 2 : ℝ) * rawScore f r θ x) = _
  rw [completeExpBell_three, completeExpBell_two]; ring

end BellIdentities

/-! ### 2. Estimator expectation, score-correlation, variance, weight-isometry, and DQM bridge -/

section EstimatorAndDQMBridge
variable {Ω : Type*} [MeasurableSpace Ω]

private theorem deriv_density_eq_rawScore_one_mul {μ : Measure Ω} {f : ℝ → Ω → ℝ} {N : ℕ} {θ : ℝ}
    (hM : IsRegularStatisticalModel μ f N θ) (hN : 1 ≤ N) :
    (fun x ↦ deriv (fun t ↦ f t x) θ) =ᵐ[μ] fun x ↦ f θ x * rawScore f 1 θ x := by
  filter_upwards [hM.contDiffAt_density, hM.ae_pos] with x hcd hpos
  have hdiff : DifferentiableAt ℝ (fun t ↦ f t x) θ :=
    hcd.differentiableAt (by exact_mod_cast (show N ≠ 0 by omega))
  rw [rawScore_apply, iteratedDeriv_one, deriv.log hdiff hpos.ne', mul_div_cancel₀ _ hpos.ne']

/-- The first-order raw score has zero expectation under $P_\theta$:
$\mathbb{E}_\theta[Y_1] = 0$. -/
theorem integral_rawScore_one_eq_zero {μ : Measure Ω} {f : ℝ → Ω → ℝ} {N : ℕ} {θ : ℝ}
    (hM : IsRegularStatisticalModel μ f N θ) (hN : 1 ≤ N) :
    ∫ x, rawScore f 1 θ x ∂(densityMeasure μ f θ) = 0 := by
  rw [integral_densityMeasure hM, ← hM.integral_deriv_density_eq_zero hN]
  exact integral_congr_ae (deriv_density_eq_rawScore_one_mul hM hN).symm

/-- At `θ`, a locally unbiased regular estimator has expectation `θ` under
`densityMeasure μ f θ`. -/
theorem IsUnbiasedRegularEstimator.integral_eq {μ : Measure Ω} {f : ℝ → Ω → ℝ} {N : ℕ} {θ : ℝ}
    {T : Ω → ℝ} (hM : IsRegularStatisticalModel μ f N θ)
    (hT : IsUnbiasedRegularEstimator μ f θ T) :
    ∫ x, T x ∂(densityMeasure μ f θ) = θ := by
  rw [integral_densityMeasure hM]
  refine (integral_congr_ae (Eventually.of_forall fun x ↦ mul_comm (f θ x) (T x))).trans ?_
  exact hT.eventually_unbiased.self_of_nhds

/-- For a regular model and locally unbiased regular estimator `T`, the centered error has unit
correlation with the first raw score: $\mathbb{E}_\theta[(T - \theta) Y_1] = 1$. -/
theorem integral_centeredError_mul_rawScore_one {μ : Measure Ω} {f : ℝ → Ω → ℝ} {N : ℕ} {θ : ℝ}
    {T : Ω → ℝ} (hM : IsRegularStatisticalModel μ f N θ) (hN : 1 ≤ N)
    (hT : IsUnbiasedRegularEstimator μ f θ T) :
    ∫ x, centeredError T θ x * rawScore f 1 θ x ∂(densityMeasure μ f θ) = 1 := by
  have : IsProbabilityMeasure (densityMeasure μ f θ) := isProbabilityMeasure_densityMeasure hM
  have hTY1_deriv : ∫ x, T x * deriv (fun t ↦ f t x) θ ∂μ = 1 :=
    hT.hasDerivAt_integral.unique ((hasDerivAt_id θ).congr_of_eventuallyEq hT.eventually_unbiased)
  have hTY1 : ∫ x, T x * rawScore f 1 θ x ∂(densityMeasure μ f θ) = 1 := by
    rw [integral_densityMeasure hM, ← hTY1_deriv]; refine integral_congr_ae ?_
    filter_upwards [deriv_density_eq_rawScore_one_mul hM hN] with x hx; rw [hx]; ring
  have hY1_mem : MemLp (rawScore f 1 θ) 2 (densityMeasure μ f θ) := hM.memLp_rawScore 1 le_rfl hN
  have hsub : (fun x ↦ centeredError T θ x * rawScore f 1 θ x) =
      fun x ↦ T x * rawScore f 1 θ x - θ * rawScore f 1 θ x := by
    ext x; simp only [centeredError_apply]; ring
  have hTY1_int : Integrable (fun x ↦ T x * rawScore f 1 θ x) (densityMeasure μ f θ) :=
    hT.memLp_two.integrable_mul hY1_mem
  have hY1_int : Integrable (fun x ↦ θ * rawScore f 1 θ x) (densityMeasure μ f θ) :=
    (hY1_mem.integrable one_le_two).const_mul θ
  rw [hsub, integral_sub hTY1_int hY1_int, integral_const_mul,
    integral_rawScore_one_eq_zero hM hN, hTY1, mul_zero, sub_zero]

/-- For a regular model and locally unbiased regular estimator `T`, the centered error lies in
$L^2(P_\theta)$. -/
theorem IsUnbiasedRegularEstimator.memLp_centeredError {μ : Measure Ω} {f : ℝ → Ω → ℝ} {N : ℕ}
    {θ : ℝ} {T : Ω → ℝ} (hM : IsRegularStatisticalModel μ f N θ)
    (hT : IsUnbiasedRegularEstimator μ f θ T) :
    MemLp (centeredError T θ) 2 (densityMeasure μ f θ) := by
  have : IsProbabilityMeasure (densityMeasure μ f θ) := isProbabilityMeasure_densityMeasure hM
  rw [centeredError_def]
  exact hT.memLp_two.sub (memLp_const θ)

/-- For a regular model and locally unbiased regular estimator `T`, the ambient error lies in
$L^2(\mu)$. -/
theorem IsUnbiasedRegularEstimator.memLp_ambientErrorFun {μ : Measure Ω} {f : ℝ → Ω → ℝ} {N : ℕ}
    {θ : ℝ} {T : Ω → ℝ} (hM : IsRegularStatisticalModel μ f N θ)
    (hT : IsUnbiasedRegularEstimator μ f θ T) : MemLp (ambientErrorFun f T θ) 2 μ := by
  have heq : ambientErrorFun f T θ = fun x ↦ centeredError T θ x * sqrtDensity f θ x := by
    ext x; simp
  rw [heq]
  exact (memLp_two_densityMeasure_iff_mul_sqrtDensity hM).mp (hT.memLp_centeredError hM)

/-- Ambient inner product between the centered estimation error and the first jet:
$\langle \widetilde{Z}_0, \eta_1 \rangle = \frac{1}{2}$. -/
theorem inner_ambientErrorLp_jetLp_one {μ : Measure Ω} {f : ℝ → Ω → ℝ} {N : ℕ} {θ : ℝ}
    {T : Ω → ℝ} (hM : IsRegularStatisticalModel μ f N θ) (hN : 1 ≤ N)
    (hT : IsUnbiasedRegularEstimator μ f θ T) :
    ⟪ambientErrorLp μ f T θ, jetLp μ f 1 θ⟫_ℝ = 1 / 2 := by
  rw [jetLp_one_eq_half_scoreImageLp hM hN, inner_smul_right, ambientErrorLp_def,
    scoreImageLp_def, inner_toLpOrZero (hT.memLp_ambientErrorFun hM)
      (hM.memLp_scoreImageFun le_rfl hN)]
  have hcorr := integral_centeredError_mul_rawScore_one hM hN hT
  rw [integral_densityMeasure hM] at hcorr
  have heq : ∫ x, ambientErrorFun f T θ x * scoreImageFun f 1 θ x ∂μ =
      ∫ x, f θ x * (centeredError T θ x * rawScore f 1 θ x) ∂μ := by
    refine integral_congr_ae ?_; filter_upwards [hM.ae_nonneg] with x hx
    simp only [ambientErrorFun_apply, scoreImageFun_apply, centeredError_apply, sqrtDensity_apply]
    calc
      (T x - θ) * √(f θ x) * (rawScore f 1 θ x * √(f θ x))
        = (√(f θ x) * √(f θ x)) * ((T x - θ) * rawScore f 1 θ x) := by ring
      _ = f θ x * ((T x - θ) * rawScore f 1 θ x) := by rw [Real.mul_self_sqrt hx]
  rw [heq, hcorr, mul_one]

/-- The variance of a locally unbiased regular estimator equals the squared $L^2(P_\theta)$-norm of
its centered error: $\mathrm{Var}_\theta[T] = \|Z_0\|_\theta^2$. -/
theorem variance_eq_norm_centeredErrorLp_sq {μ : Measure Ω} {f : ℝ → Ω → ℝ} {N : ℕ} {θ : ℝ}
    {T : Ω → ℝ} (hM : IsRegularStatisticalModel μ f N θ)
    (hT : IsUnbiasedRegularEstimator μ f θ T) :
    Var[T; densityMeasure μ f θ] = ‖centeredErrorLp μ f T θ‖ ^ 2 := by
  rw [variance_eq_integral hT.memLp_two.aestronglyMeasurable.aemeasurable,
    hT.integral_eq hM, ← real_inner_self_eq_norm_sq, centeredErrorLp_def,
    inner_toLpOrZero (hT.memLp_centeredError hM) (hT.memLp_centeredError hM)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp [centeredError_apply, sq]

/-- The variance of a locally unbiased regular estimator equals the squared $L^2(\mu)$-norm of its
ambient error vector: $\mathrm{Var}_\theta[T] = \|\widetilde{Z}_0\|^2$. -/
theorem variance_eq_norm_ambientErrorLp_sq {μ : Measure Ω} {f : ℝ → Ω → ℝ} {N : ℕ} {θ : ℝ}
    {T : Ω → ℝ} (hM : IsRegularStatisticalModel μ f N θ)
    (hT : IsUnbiasedRegularEstimator μ f θ T) :
    Var[T; densityMeasure μ f θ] = ‖ambientErrorLp μ f T θ‖ ^ 2 := by
  rw [variance_eq_norm_centeredErrorLp_sq hM hT, ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, centeredErrorLp_def, ambientErrorLp_def,
    inner_toLpOrZero (hT.memLp_centeredError hM) (hT.memLp_centeredError hM),
    inner_toLpOrZero (hT.memLp_ambientErrorFun hM) (hT.memLp_ambientErrorFun hM),
    integral_densityMeasure hM]
  refine integral_congr_ae ?_; filter_upwards [hM.ae_nonneg] with x hx
  simp only [centeredError_apply, ambientErrorFun_apply, sqrtDensity_apply]
  nlinarith [Real.mul_self_sqrt hx]

/-- Under `IsRegularStatisticalModel`, the square-root isometry sends `scoreLp` to
`scoreImageLp`. -/
@[simp] theorem weightIsometry_scoreLp {μ : Measure Ω} {f : ℝ → Ω → ℝ} {N k : ℕ} {θ : ℝ}
    (hM : IsRegularStatisticalModel μ f N θ) (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    hM.weightIsometry (scoreLp μ f k θ) = scoreImageLp μ f k θ := by
  have hac : μ ≪ densityMeasure μ f θ := hM.absolutelyContinuous_densityMeasure
  refine Lp.ext ?_
  filter_upwards [hM.coeFn_weightIsometry (scoreLp μ f k θ),
    (coeFn_scoreLp (hM.memLp_rawScore k hk1 hkN)).filter_mono hac.ae_le,
    coeFn_scoreImageLp (hM.memLp_scoreImageFun hk1 hkN)] with x h1 h2 h3
  rw [h1, h2, h3, scoreImageFun_apply, mul_comm]

/-- Under `IsRegularStatisticalModel` and `IsUnbiasedRegularEstimator`, the square-root isometry
sends `centeredErrorLp` to `ambientErrorLp`. -/
@[simp] theorem weightIsometry_centeredErrorLp {μ : Measure Ω} {f : ℝ → Ω → ℝ} {N : ℕ} {θ : ℝ}
    {T : Ω → ℝ} (hM : IsRegularStatisticalModel μ f N θ)
    (hT : IsUnbiasedRegularEstimator μ f θ T) :
    hM.weightIsometry (centeredErrorLp μ f T θ) = ambientErrorLp μ f T θ := by
  have hac : μ ≪ densityMeasure μ f θ := hM.absolutelyContinuous_densityMeasure
  refine Lp.ext ?_
  filter_upwards [hM.coeFn_weightIsometry (centeredErrorLp μ f T θ),
    (coeFn_centeredErrorLp (hT.memLp_centeredError hM)).filter_mono hac.ae_le,
    coeFn_ambientErrorLp (hT.memLp_ambientErrorFun hM)] with x h1 h2 h3
  rw [h1, h2, h3, ambientErrorFun_apply, centeredError_apply, mul_comm]

/-- Under `IsRegularStatisticalModel`, the square-root isometry maps `scoreSubspace` onto
`scoreImageSubspace` for `m ≤ N`. -/
theorem map_weightIsometry_scoreSubspace {μ : Measure Ω} {f : ℝ → Ω → ℝ} {N m : ℕ} {θ : ℝ}
    (hM : IsRegularStatisticalModel μ f N θ) (hm : m ≤ N) :
    (scoreSubspace μ f m θ).map hM.weightIsometry.toLinearEquiv.toLinearMap =
      scoreImageSubspace μ f m θ := by
  rw [scoreSubspace_def, scoreImageSubspace_def, Submodule.map_span]; congr 1; ext v
  simp only [Set.mem_image, Set.mem_range, scoreTuple_apply, scoreImageTuple_apply]
  exact ⟨fun ⟨_, ⟨i, hi⟩, hv⟩ ↦ ⟨i, by rw [← hv, ← hi]; exact (weightIsometry_scoreLp hM
      (Nat.succ_pos _) (by omega)).symm⟩,
    fun ⟨i, hv⟩ ↦ ⟨scoreLp μ f (i.val + 1) θ, ⟨i, rfl⟩,
      by rw [← hv]; exact weightIsometry_scoreLp hM (Nat.succ_pos _) (by omega)⟩⟩

/-- Canonical quadratic-mean differentiability bridge: if `[SigmaFinite μ]`, `densityMeasure μ f`
satisfies `IsRegularStatisticalModel` at order `1` at `θ` and at order `0` on a neighborhood of
`θ`, then `densityMeasure μ f` is differentiable in quadratic mean at `θ` with canonical score
`scoreLp μ f 1 θ` (`InformationTheory.HasScoreAt`). -/
theorem hasScoreAt_densityMeasure {μ : Measure Ω} [SigmaFinite μ] {f : ℝ → Ω → ℝ} {N : ℕ}
    {θ : ℝ} (hM : IsRegularStatisticalModel μ f N θ) (hN : 1 ≤ N)
    (hloc : ∀ᶠ t in 𝓝 θ, IsRegularStatisticalModel μ f 0 t) :
    InformationTheory.HasScoreAt (densityMeasure μ f) θ (scoreLp μ f 1 θ) := by
  have hPθ : IsProbabilityMeasure (densityMeasure μ f θ) := isProbabilityMeasure_densityMeasure hM
  have hloc0 : ∀ᶠ h in 𝓝 0, IsRegularStatisticalModel μ f 0 (θ + h) := by
    have hshift : Tendsto (fun h : ℝ ↦ θ + h) (𝓝 0) (𝓝 θ) := by
      simpa [Pi.add_def] using ((continuous_const (y := θ)).add continuous_id').tendsto 0
    exact hshift.eventually hloc
  have hprob_ev : ∀ᶠ h in 𝓝 0, IsProbabilityMeasure (densityMeasure μ f (θ + h)) :=
    hloc0.mono fun h hh ↦ isProbabilityMeasure_densityMeasure hh
  rw [InformationTheory.hasScoreAt_iff]
  refine ⟨hPθ, hprob_ev, ?_⟩
  have hsl : Tendsto
      (fun h : ℝ ↦ ‖h⁻¹ • (sqrtEmbedLp μ f (θ + h) - sqrtEmbedLp μ f θ) - jetLp μ f 1 θ‖ ^ 2)
      (𝓝[≠] 0) (𝓝 0) := by
    have hd := hasDerivAt_iff_tendsto_slope_zero.mp (hM.hasDerivAt_sqrtEmbedLp hN)
    rw [tendsto_iff_norm_sub_tendsto_zero] at hd
    simpa using hd.pow 2
  refine hsl.congr' ?_
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds hloc0, self_mem_nhdsWithin] with
    h hMh hne
  have hne' : h ≠ 0 := hne
  have : IsProbabilityMeasure (densityMeasure μ f (θ + h)) :=
    isProbabilityMeasure_densityMeasure hMh
  have hac0 : densityMeasure μ f θ ≪ μ := densityMeasure_absolutelyContinuous μ f θ
  have hach : densityMeasure μ f (θ + h) ≪ μ := densityMeasure_absolutelyContinuous μ f (θ + h)
  rw [MeasureTheory.dqmRemainderSq_eq_integral_of_ac hac0 hach h (scoreLp μ f 1 θ)]
  have hrn0 : (densityMeasure μ f θ).rnDeriv μ =ᵐ[μ] fun x ↦ ENNReal.ofReal (f θ x) := by
    rw [densityMeasure_def]
    exact Measure.rnDeriv_withDensity₀ μ hM.aemeasurable_density.ennreal_ofReal
  have hrnh : (densityMeasure μ f (θ + h)).rnDeriv μ =ᵐ[μ]
      fun x ↦ ENNReal.ofReal (f (θ + h) x) := by
    rw [densityMeasure_def]
    exact Measure.rnDeriv_withDensity₀ μ hMh.aemeasurable_density.ennreal_ofReal
  have hac_mu : μ ≪ densityMeasure μ f θ := hM.absolutelyContinuous_densityMeasure
  let vec : Lp ℝ 2 μ := h⁻¹ • (sqrtEmbedLp μ f (θ + h) - sqrtEmbedLp μ f θ) - jetLp μ f 1 θ
  have hvec_sq : ‖vec‖ ^ 2 = ∫ x, (vec x) ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [sq])
  rw [hvec_sq, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hrn0, hrnh, hM.ae_nonneg, hMh.ae_nonneg,
    Lp.coeFn_sub (h⁻¹ • (sqrtEmbedLp μ f (θ + h) - sqrtEmbedLp μ f θ)) (jetLp μ f 1 θ),
    Lp.coeFn_smul h⁻¹ (sqrtEmbedLp μ f (θ + h) - sqrtEmbedLp μ f θ),
    Lp.coeFn_sub (sqrtEmbedLp μ f (θ + h)) (sqrtEmbedLp μ f θ),
    coeFn_sqrtEmbedLp hMh.memLp_sqrtDensity, coeFn_sqrtEmbedLp hM.memLp_sqrtDensity,
    coeFn_jetLp_one hM hN,
    (coeFn_scoreLp (hM.memLp_rawScore 1 le_rfl hN)).filter_mono hac_mu.ae_le]
    with x hr0 hrh hnn0 hnnh hc1 hc2 hc3 hs_h hs_0 hj1 hsc
  rw [hr0, hrh, ENNReal.toReal_ofReal hnn0, ENNReal.toReal_ofReal hnnh]
  rw [hc1, Pi.sub_apply, hc2, Pi.smul_apply, hc3, Pi.sub_apply, hs_h, hs_0, hj1, hsc]
  simp only [sqrtDensity_apply, smul_eq_mul]
  field_simp [hne']

/-- Under the hypotheses of `hasScoreAt_densityMeasure`, the canonical extended-real Fisher
information `InformationTheory.fisherInfo (densityMeasure μ f) θ` is finite and its real value
coincides with `rawFisherInfo μ f θ`. -/
theorem toReal_fisherInfo_densityMeasure_eq_rawFisherInfo {μ : Measure Ω} [SigmaFinite μ]
    {f : ℝ → Ω → ℝ} {N : ℕ} {θ : ℝ} (hM : IsRegularStatisticalModel μ f N θ) (hN : 1 ≤ N)
    (hloc : ∀ᶠ t in 𝓝 θ, IsRegularStatisticalModel μ f 0 t) :
    (InformationTheory.fisherInfo (densityMeasure μ f) θ).toReal = rawFisherInfo μ f θ := by
  have hsc := hasScoreAt_densityMeasure hM hN hloc
  rw [hsc.toReal_fisherInfo_eq_integral_sq, rawFisherInfo_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_scoreLp (hM.memLp_rawScore 1 le_rfl hN)] with x hx
  rw [hx]

end EstimatorAndDQMBridge

end Papers.arxiv_2509_17886
