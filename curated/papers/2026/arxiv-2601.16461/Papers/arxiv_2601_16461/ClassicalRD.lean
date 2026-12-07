module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anuj Kumar Yadav, Dan Song, Yanina Shkel,
   Ayfer Özgür, "Log-Likelihood Loss for Semantic Compression", arXiv:2601.16461 (v1),
   https://arxiv.org/abs/2601.16461. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_16461.Defs
public import PaperLib.Probability.Combinatorics.SubsetSumEntropy
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Group.Convolution

import PaperLib.InformationTheory.RateDistortion.Duality
import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Classical Rate-Distortion Equivalence, Dual Characterization, and Examples

Formalizes Section 4 (`\label{sec:classical-rd}`, `L5093–5266`) and Appendix C (`\label{app:dual}`,
`L5511–5617`) of `arXiv:2601.16461v1`.

## Main declarations

- `Papers.arxiv_2601_16461.rlldf_eq_extRateDistortion_of_tilt`,
  `Papers.arxiv_2601_16461.rlldf_eq_ofReal_rateDistortion_of_tilt`,
  `Papers.arxiv_2601_16461.kernelRateDistortionReal_tilt_eq`: affine equivalence between
  classical RDF and RLLDF under exponential tilting (discrete and measure-theoretic).
- `Papers.arxiv_2601_16461.IsDualAdmissible`, `dualForwardChannel`,
  `generalized_shannon_lower_bound`, `thm_dual_repaired`: dual admissibility set, induced Bayes
  forward channel, unconditional sub-normalized lower bound, and repaired dual attainment theorem.
- `Papers.arxiv_2601_16461.errata_thm_dual_bool_counterexample`,
  `Papers.arxiv_2601_16461.errata_thm_dual_fin3_interior_counterexample`: boundary and
  strictly positive-rate interior counterexamples to unamended Theorem 3.
- `Papers.arxiv_2601_16461.binaryHamming_not_isDualAdmissible_zero`,
  `binaryHamming_isDualAdmissible_iff`, `binaryHamming_rateDistortion`,
  `binaryHamming_rlldf_translation`: binary Hamming dual set, RDF, and RLLDF on `[0, p]`.
- `Papers.arxiv_2601_16461.gaussian_charFun_quotient_coupling`, `gaussian_sqErr_rateDistortion`,
  `gaussian_sqErr_rlldf_translation`: Gaussian squared-error deconvolution, RDF, and RLLDF.

## Source correspondence

From `main.tex` (`arXiv:2601.16461v1`):
- Section 4 (`\label{eq:condition}`, `L5094–5124`):
  `logLikelihoodDistortion_of_tilt`, `rlldf_eq_extRateDistortion_of_tilt`,
  `rlldf_eq_ofReal_rateDistortion_of_tilt`, `kernelRateDistortionReal_tilt_eq`.
- Theorem 3 & Appendix C (`\label{thm:dual}`,
  `L5127–5149`, `L5511–5617`): `IsDualAdmissible`, `dualForwardChannel`,
  `generalized_shannon_lower_bound`, `thm_dual_repaired`.
- Example 1 (`\label{ex:a1}`, `L5151–5211`): `binaryHamming_not_isDualAdmissible_zero`,
  `binaryHamming_isDualAdmissible_iff`, `binaryHamming_rateDistortion`, `binaryHammingChannel`,
  `binaryHamming_rlldf_translation`.
- Example 2 (`\label{ex:a2}`, `L5213–5264`):
  `gaussian_charFun_quotient_coupling`, `gaussian_sqErr_rateDistortion`,
  `gaussian_sqErr_rlldf_translation`.

## Formalization Notes

- Theorem 3 (`\label{thm:dual}`, `L5127–5146` & Appendix C `\label{eq:dual}`, `L5594–5597`):
  Restricting Kostina's dual supremum to `IsDualAdmissible` requires active-support distortion
  matching (`thm_dual_repaired`); without it, strict inequality holds both at boundary points
  (`errata_thm_dual_bool_counterexample`) and at positive-rate interior points
  (`errata_thm_dual_fin3_interior_counterexample`).
- Example 1 (`\label{ex:a1}`, `L5151–5184`): At `p = 0 ∈ [0, 1/2]`, `IsDualAdmissible` is empty
  (`binaryHamming_not_isDualAdmissible_zero`); for `0 < p ≤ 1/2`, it equals
  `[log((1 - p) / p), ∞)` (`binaryHamming_isDualAdmissible_iff`), while the RDF and RLLDF formulas
  hold on all of `[0, p]` / `Set.Icc`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2601_16461

/-! ### Section 4: Affine Equivalence Between General RDF and RLLDF -/

section AffineEquivalence

/-- When $P_{X|U}(x \mid y) = \mu(x, \lambda) e^{-\lambda d(x, y)}$ defines a valid conditional
distribution with $\mu(x, \lambda) > 0$, the log-likelihood distortion is finite and equals
$\mathrm{ENNReal.ofReal}(\lambda d(x, y) - \log \mu(x, \lambda))$. -/
lemma logLikelihoodDistortion_of_tilt {X Y : Type*} {pXU : DiscreteChannel Y X}
    {d : X → Y → ℝ} {lam : ℝ} {tilt : X → ℝ} (htilt : ∀ x, 0 < tilt x)
    (hpXU : ∀ y x, (pXU y x).toReal = tilt x * Real.exp (-lam * d x y)) (x : X) (y : Y) :
    0 ≤ lam * d x y - Real.log (tilt x) ∧
      logLikelihoodDistortion pXU x y = ENNReal.ofReal (lam * d x y - Real.log (tilt x)) := by
  have hpos : 0 < (pXU y x).toReal := (hpXU y x).symm ▸ mul_pos (htilt x) (Real.exp_pos _)
  have hne0 : pXU y x ≠ 0 := fun h0 ↦ by
    rw [h0, ENNReal.toReal_zero] at hpos; exact lt_irrefl 0 hpos
  have hle1 : (pXU y x).toReal ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top ((pXU y).coe_le_one x)
  have hlog : -Real.log (pXU y x).toReal = lam * d x y - Real.log (tilt x) := by
    rw [hpXU y x, Real.log_mul (htilt x).ne' (Real.exp_pos _).ne', Real.log_exp]; ring
  exact ⟨hlog ▸ neg_nonneg.2 (Real.log_nonpos hpos.le hle1),
    by rw [logLikelihoodDistortion_of_ne_zero hne0, hlog]⟩

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Affine identity for discrete expected distortion under exponential tilting
$d_{\ell\ell}(x, y) = \lambda d(x, y) - \log \mu(x, \lambda)$. -/
lemma expectedDistortion_tilt_sub (p : PMF X) (W : DiscreteChannel X Y)
    (d : X → Y → ℝ) (lam : ℝ) (tilt : X → ℝ) :
    expectedDistortion p W (fun x y ↦ lam * d x y - Real.log (tilt x)) =
      lam * expectedDistortion p W d - ∑ x : X, (p x).toReal * Real.log (tilt x) := by
  simp only [expectedDistortion_def, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp_rw [mul_right_comm (p x).toReal _ (Real.log (tilt x)), ← Finset.mul_sum,
      (W x).sum_toReal_eq_one, mul_one]

/-- Expected log-likelihood distortion under exponential tilting in `[0, ∞]`. -/
lemma expectedExtDistortion_logLikelihoodDistortion_of_tilt (p : PMF X)
    {pXU : DiscreteChannel Y X} (W : DiscreteChannel X Y) {d : X → Y → ℝ}
    {lam : ℝ} {tilt : X → ℝ} (htilt : ∀ x, 0 < tilt x)
    (hpXU : ∀ y x, (pXU y x).toReal = tilt x * Real.exp (-lam * d x y)) :
    expectedExtDistortion p W (logLikelihoodDistortion pXU) =
      ENNReal.ofReal (lam * expectedDistortion p W d -
        ∑ x : X, (p x).toReal * Real.log (tilt x)) := by
  rw [show logLikelihoodDistortion pXU =
      fun x y ↦ ENNReal.ofReal (lam * d x y - Real.log (tilt x)) from
      funext fun x ↦ funext fun y ↦ (logLikelihoodDistortion_of_tilt htilt hpXU x y).2,
    expectedExtDistortion_ofReal_eq p W
      (fun x y ↦ (logLikelihoodDistortion_of_tilt htilt hpXU x y).1), expectedDistortion_tilt_sub]

/-- Discrete affine equivalence between log-likelihood RDF and extended classical RDF under
exponential tilting. -/
theorem rlldf_eq_extRateDistortion_of_tilt (p : PMF X) {pXU : DiscreteChannel Y X}
    {d : X → Y → ℝ} (hd : ∀ x y, 0 ≤ d x y) {lam : ℝ} (hlam : 0 < lam) {tilt : X → ℝ}
    (htilt : ∀ x, 0 < tilt x)
    (hpXU : ∀ y x, (pXU y x).toReal = tilt x * Real.exp (-lam * d x y))
    {D : ℝ} (hD : 0 ≤ D)
    (hD_tilde : 0 ≤ lam * D - ∑ x : X, (p x).toReal * Real.log (tilt x)) :
    rlldf p pXU (ENNReal.ofReal (lam * D - ∑ x : X, (p x).toReal * Real.log (tilt x))) =
      extRateDistortion p (fun x y ↦ ENNReal.ofReal (d x y)) (ENNReal.ofReal D) := by
  set D_tilde : ℝ := lam * D - ∑ x : X, (p x).toReal * Real.log (tilt x)
  rw [rlldf_def, extRateDistortion_def, extRateDistortion_def]; congr 2; ext W
  rw [mem_extRdFeasibleChannels_iff, mem_extRdFeasibleChannels_iff,
    expectedExtDistortion_logLikelihoodDistortion_of_tilt p W htilt hpXU,
    expectedExtDistortion_ofReal_eq p W hd, ENNReal.ofReal_le_ofReal_iff hD_tilde,
    ENNReal.ofReal_le_ofReal_iff hD]
  exact ⟨fun h ↦ le_of_mul_le_mul_left (by linarith) hlam,
    fun h ↦ sub_le_sub_right (mul_le_mul_of_nonneg_left h hlam.le) _⟩

/-- Real-valued bridge for `rlldf_eq_extRateDistortion_of_tilt`. -/
theorem rlldf_eq_ofReal_rateDistortion_of_tilt (p : PMF X) {pXU : DiscreteChannel Y X}
    {d : X → Y → ℝ} (hd : ∀ x y, 0 ≤ d x y) {lam : ℝ} (hlam : 0 < lam) {tilt : X → ℝ}
    (htilt : ∀ x, 0 < tilt x)
    (hpXU : ∀ y x, (pXU y x).toReal = tilt x * Real.exp (-lam * d x y))
    {D : ℝ} (hfeas : (rdFeasibleChannels p d D).Nonempty) :
    rlldf p pXU (ENNReal.ofReal (lam * D - ∑ x : X, (p x).toReal * Real.log (tilt x))) =
      ENNReal.ofReal (rateDistortion p d D) := by
  obtain ⟨W₀, hW₀⟩ := hfeas; rw [mem_rdFeasibleChannels_iff] at hW₀
  have hD : 0 ≤ D := (expectedDistortion_nonneg p W₀ hd).trans hW₀
  have hW₀_ll : 0 ≤ expectedDistortion p W₀ (fun x y ↦ lam * d x y - Real.log (tilt x)) :=
    expectedDistortion_nonneg p W₀ fun x y ↦ (logLikelihoodDistortion_of_tilt htilt hpXU x y).1
  rw [expectedDistortion_tilt_sub] at hW₀_ll
  rw [rlldf_eq_extRateDistortion_of_tilt p hd hlam htilt hpXU hD (by
      linarith [mul_le_mul_of_nonneg_left hW₀ hlam.le]),
    extRateDistortion_eq_ofReal_rateDistortion p hd hD ⟨W₀, hW₀⟩]

end AffineEquivalence

section KernelAffineEquivalence

/-- General measure-theoretic affine equivalence for `kernelRateDistortionReal` under an
integrable log-tilt shift. -/
theorem kernelRateDistortionReal_tilt_eq {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (d : X → Y → ℝ) {lam : ℝ} (hlam : 0 < lam)
    {tilt : X → ℝ} (htilt : Integrable (fun x ↦ Real.log (tilt x)) μ) (D : ℝ) :
    kernelRateDistortionReal μ (fun x y ↦ lam * d x y - Real.log (tilt x))
        (lam * D - ∫ x, Real.log (tilt x) ∂μ) =
      kernelRateDistortionReal μ d D := by
  set d_ll : X → Y → ℝ := fun x y ↦ lam * d x y - Real.log (tilt x)
  rw [kernelRateDistortionReal_def, kernelRateDistortionReal_def]; congr 2; ext κ
  rw [mem_kernelRdFeasibleReal_iff, mem_kernelRdFeasibleReal_iff]
  refine and_congr_right fun hκ ↦ ?_
  have hfst : (μ ⊗ₘ κ).map Prod.fst = μ := Measure.fst_compProd μ κ
  have hlog_map : Integrable (fun x ↦ Real.log (tilt x)) ((μ ⊗ₘ κ).map Prod.fst) := by
    rw [hfst]; exact htilt
  have hlog_int : Integrable (fun z : X × Y ↦ Real.log (tilt z.1)) (μ ⊗ₘ κ) :=
    (integrable_map_measure hlog_map.aestronglyMeasurable measurable_fst.aemeasurable).mp hlog_map
  have hlog_val : ∫ z : X × Y, Real.log (tilt z.1) ∂(μ ⊗ₘ κ) = ∫ x : X, Real.log (tilt x) ∂μ := by
    rw [← integral_map measurable_fst.aemeasurable hlog_map.aestronglyMeasurable, hfst]
  have hint_iff : Integrable (fun z : X × Y ↦ d_ll z.1 z.2) (μ ⊗ₘ κ) ↔
      Integrable (fun z : X × Y ↦ d z.1 z.2) (μ ⊗ₘ κ) := by
    refine ⟨fun hll ↦ ?_, fun hd_int ↦ (hd_int.const_mul lam).sub hlog_int⟩
    have hmul : Integrable (fun z : X × Y ↦ lam * d z.1 z.2) (μ ⊗ₘ κ) :=
      (hll.add hlog_int).congr (ae_of_all _ fun z ↦ by dsimp [d_ll]; ring)
    exact (funext fun z ↦ (mul_div_cancel_left₀ _ hlam.ne').symm :
      (fun z : X × Y ↦ d z.1 z.2) = fun z ↦ (lam * d z.1 z.2) / lam) ▸ hmul.div_const lam
  have heq (hd_int : Integrable (fun z : X × Y ↦ d z.1 z.2) (μ ⊗ₘ κ)) :
      ∫ z : X × Y, d_ll z.1 z.2 ∂(μ ⊗ₘ κ) =
        lam * (∫ z : X × Y, d z.1 z.2 ∂(μ ⊗ₘ κ)) - ∫ x, Real.log (tilt x) ∂μ := by
    dsimp [d_ll]; rw [integral_sub (hd_int.const_mul lam) hlog_int, integral_const_mul, hlog_val]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨hint_iff.mp h1, by
      rw [heq (hint_iff.mp h1)] at h2; exact le_of_mul_le_mul_left (by linarith) hlam⟩,
    fun ⟨h1, h2⟩ ↦ ⟨hint_iff.mpr h1, by
      rw [heq h1]; exact sub_le_sub_right (mul_le_mul_of_nonneg_left h2 hlam.le) _⟩⟩

end KernelAffineEquivalence

/-! ### Theorem 3 (`thm:dual`): Generalized Shannon Lower Bound, Repaired Theorem & Errata -/

section TheoremDual

private lemma sum_toReal_mul_exp_pos {Y : Type*} [Fintype Y] (q : PMF Y) (f : Y → ℝ) :
    0 < ∑ y : Y, (q y).toReal * Real.exp (f y) := by
  refine lt_of_le_of_ne
    (Finset.sum_nonneg fun y _ ↦ mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le) fun h0 ↦ ?_
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg
    (fun y _ ↦ mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le)).1 h0.symm
  have hq0 : ∀ y : Y, (q y).toReal = 0 := fun y ↦
    (mul_eq_zero.1 (hterm y (Finset.mem_univ y))).resolve_right (Real.exp_pos _).ne'
  have h1 := q.sum_toReal_eq_one; simp [hq0] at h1

private lemma isDualAdmissible_tilt_pos {X Y : Type*} [Fintype Y]
    {p : PMF X} {d : X → Y → ℝ} {lam : ℝ} {tilt : X → ℝ} {q : PMF Y} (htilt0 : ∀ x, 0 ≤ tilt x)
    (hmarg : ∀ x, (p x).toReal = tilt x * ∑ y : Y, (q y).toReal * Real.exp (-lam * d x y))
    {x : X} (hx : p x ≠ 0) : 0 < tilt x := by
  have hpx : 0 < (p x).toReal := ENNReal.toReal_pos hx (p.apply_ne_top x)
  rw [hmarg x] at hpx; exact lt_of_le_of_ne (htilt0 x) fun h0 ↦ by simp [← h0] at hpx

/-- Dual admissibility predicate $\lambda \in \mathcal{I}$ requiring exact column normalization
and marginal consistency with some output distribution `q : PMF Y`. -/
def IsDualAdmissible {X Y : Type*} [Fintype X] [Fintype Y]
    (p : PMF X) (d : X → Y → ℝ) (lam : ℝ) : Prop :=
  0 < lam ∧ ∃ (tilt : X → ℝ) (q : PMF Y),
    (∀ x, 0 ≤ tilt x) ∧ (∀ y, ∑ x : X, tilt x * Real.exp (-lam * d x y) = 1) ∧
    ∀ x, (p x).toReal = tilt x * ∑ y : Y, (q y).toReal * Real.exp (-lam * d x y)

lemma isDualAdmissible_def {X Y : Type*} [Fintype X] [Fintype Y]
    (p : PMF X) (d : X → Y → ℝ) (lam : ℝ) :
    IsDualAdmissible p d lam = (0 < lam ∧ ∃ (tilt : X → ℝ) (q : PMF Y),
      (∀ x, 0 ≤ tilt x) ∧ (∀ y, ∑ x : X, tilt x * Real.exp (-lam * d x y) = 1) ∧
      ∀ x, (p x).toReal = tilt x * ∑ y : Y, (q y).toReal * Real.exp (-lam * d x y)) := by rfl

lemma isDualAdmissible_iff {X Y : Type*} [Fintype X] [Fintype Y]
    {p : PMF X} {d : X → Y → ℝ} {lam : ℝ} :
    IsDualAdmissible p d lam ↔ 0 < lam ∧ ∃ (tilt : X → ℝ) (q : PMF Y),
      (∀ x, 0 ≤ tilt x) ∧ (∀ y, ∑ x : X, tilt x * Real.exp (-lam * d x y) = 1) ∧
      ∀ x, (p x).toReal = tilt x * ∑ y : Y, (q y).toReal * Real.exp (-lam * d x y) := by rfl

/-- Bayes forward channel $W^\lambda_{Y|X}(y \mid x) = Q_Y(y) \mu(x, \lambda) e^{-\lambda d(x, y)}
/ P_X(x)$ induced by an admissible dual pair `(tilt, q)`, defaulting to `q` on `p x = 0`. -/
def dualForwardChannel {X Y : Type*} [Fintype Y]
    (p : PMF X) (d : X → Y → ℝ) (lam : ℝ) (tilt : X → ℝ) (q : PMF Y)
    (htilt0 : ∀ x, 0 ≤ tilt x)
    (hmarg : ∀ x, (p x).toReal = tilt x * ∑ y : Y, (q y).toReal * Real.exp (-lam * d x y)) :
    DiscreteChannel X Y := fun x ↦ by
  classical
  exact if hp : p x = 0 then q else
    PMF.ofFintype
      (fun y ↦ ENNReal.ofReal ((q y).toReal * tilt x * Real.exp (-lam * d x y) / (p x).toReal))
      (by
        have hpx : 0 < (p x).toReal := ENNReal.toReal_pos hp (p.apply_ne_top x)
        rw [← ENNReal.ofReal_sum_of_nonneg]
        · have hsum : (∑ y : Y, (q y).toReal * tilt x * Real.exp (-lam * d x y) /
              (p x).toReal) = 1 := by
            rw [← Finset.sum_div, div_eq_one_iff_eq hpx.ne', hmarg x, Finset.mul_sum]
            exact Finset.sum_congr rfl fun y _ ↦ by ring
          rw [hsum, ENNReal.ofReal_one]
        · intro y _; exact div_nonneg (mul_nonneg (mul_nonneg ENNReal.toReal_nonneg (htilt0 x))
            (Real.exp_pos _).le) hpx.le)

lemma toReal_dualForwardChannel_apply_of_ne_zero {X Y : Type*} [Fintype Y]
    {p : PMF X} {d : X → Y → ℝ} {lam : ℝ} {tilt : X → ℝ} {q : PMF Y}
    {htilt0 : ∀ x, 0 ≤ tilt x}
    {hmarg : ∀ x, (p x).toReal = tilt x * ∑ y : Y, (q y).toReal * Real.exp (-lam * d x y)}
    {x : X} (hx : p x ≠ 0) (y : Y) :
    (dualForwardChannel p d lam tilt q htilt0 hmarg x y).toReal =
      (q y).toReal * tilt x * Real.exp (-lam * d x y) / (p x).toReal := by
  classical
  have hpx := ENNReal.toReal_pos hx (p.apply_ne_top x)
  simp only [dualForwardChannel, hx, ↓reduceDIte, PMF.ofFintype_apply]
  exact ENNReal.toReal_ofReal (div_nonneg (mul_nonneg (mul_nonneg ENNReal.toReal_nonneg (htilt0 x))
    (Real.exp_pos _).le) hpx.le)

lemma mul_toReal_dualForwardChannel_apply {X Y : Type*} [Fintype Y]
    {p : PMF X} {d : X → Y → ℝ} {lam : ℝ} {tilt : X → ℝ} {q : PMF Y}
    {htilt0 : ∀ x, 0 ≤ tilt x}
    {hmarg : ∀ x, (p x).toReal = tilt x * ∑ y : Y, (q y).toReal * Real.exp (-lam * d x y)}
    (x : X) (y : Y) :
    (p x).toReal * (dualForwardChannel p d lam tilt q htilt0 hmarg x y).toReal =
      (q y).toReal * tilt x * Real.exp (-lam * d x y) := by
  by_cases hx : p x = 0
  · have hmarg0 := hmarg x; simp only [hx, ENNReal.toReal_zero] at hmarg0
    have ht0 : tilt x = 0 := (mul_eq_zero.1 hmarg0.symm).resolve_right
      (sum_toReal_mul_exp_pos q (fun y ↦ -lam * d x y)).ne'
    simp [hx, ht0]
  · rw [toReal_dualForwardChannel_apply_of_ne_zero hx y,
      mul_div_cancel₀ _ (ENNReal.toReal_pos hx (p.apply_ne_top x)).ne']

lemma channelOutputPMF_dualForwardChannel {X Y : Type*} [Fintype X] [Fintype Y]
    {p : PMF X} {d : X → Y → ℝ} {lam : ℝ} {tilt : X → ℝ} {q : PMF Y}
    {htilt0 : ∀ x, 0 ≤ tilt x}
    (hnorm : ∀ y, ∑ x : X, tilt x * Real.exp (-lam * d x y) = 1)
    {hmarg : ∀ x, (p x).toReal = tilt x * ∑ y : Y, (q y).toReal * Real.exp (-lam * d x y)} :
    channelOutputPMF p (dualForwardChannel p d lam tilt q htilt0 hmarg) = q := by
  ext y
  rw [← ENNReal.toReal_eq_toReal_iff' ((channelOutputPMF p _).apply_ne_top y) (q.apply_ne_top y),
    toReal_channelOutputPMF_apply]
  simp_rw [mul_toReal_dualForwardChannel_apply, mul_assoc, ← Finset.mul_sum, hnorm y, mul_one]

lemma channelMutualInfoNat_dualForwardChannel {X Y : Type*} [Fintype X] [Fintype Y]
    {p : PMF X} {d : X → Y → ℝ} {lam : ℝ} {tilt : X → ℝ} {q : PMF Y}
    {htilt0 : ∀ x, 0 ≤ tilt x}
    (hnorm : ∀ y, ∑ x : X, tilt x * Real.exp (-lam * d x y) = 1)
    {hmarg : ∀ x, (p x).toReal = tilt x * ∑ y : Y, (q y).toReal * Real.exp (-lam * d x y)} :
    channelMutualInfoNat p (dualForwardChannel p d lam tilt q htilt0 hmarg) =
      pmfShannonEntropyReal p + ∑ x : X, (p x).toReal * Real.log (tilt x) -
        lam * expectedDistortion p (dualForwardChannel p d lam tilt q htilt0 hmarg) d := by
  set W := dualForwardChannel p d lam tilt q htilt0 hmarg
  rw [channelMutualInfoNat_def, channelOutputPMF_dualForwardChannel hnorm,
    pmfShannonEntropyReal_def, expectedDistortion_def]
  have hterm (x : X) :
      ∑ y : Y, (p x).toReal * (W x y).toReal * Real.log ((W x y).toReal / (q y).toReal) =
        (Real.negMulLog (p x).toReal + (p x).toReal * Real.log (tilt x)) -
          lam * ∑ y : Y, (p x).toReal * (W x y).toReal * d x y := by
    by_cases hx : p x = 0
    · simp [hx]
    · have hpx := ENNReal.toReal_pos hx (p.apply_ne_top x)
      have ht := isDualAdmissible_tilt_pos htilt0 hmarg hx
      have hinner (y : Y) :
          (p x).toReal * (W x y).toReal * Real.log ((W x y).toReal / (q y).toReal) =
            (p x).toReal * (W x y).toReal * Real.log (tilt x / (p x).toReal) -
              lam * ((p x).toReal * (W x y).toReal * d x y) := by
        have hWy :=
          toReal_dualForwardChannel_apply_of_ne_zero hx y (htilt0 := htilt0) (hmarg := hmarg)
        by_cases hqy : q y = 0
        · have hwy0 : (W x y).toReal = 0 := by dsimp [W]; rw [hWy, hqy]; simp
          simp [hwy0]
        · have hqy_pos := ENNReal.toReal_pos hqy (q.apply_ne_top y)
          rw [show (W x y).toReal / (q y).toReal = tilt x / (p x).toReal * Real.exp (-lam * d x y)
              from by dsimp [W]; rw [hWy]; field_simp [hqy_pos.ne', hpx.ne'],
            Real.log_mul (div_pos ht hpx).ne' (Real.exp_pos _).ne', Real.log_exp]; ring
      simp_rw [hinner, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      rw [(W x).sum_toReal_eq_one, mul_one, Real.log_div ht.ne' hpx.ne', Real.negMulLog_def]; ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- **Generalized Shannon lower bound**: for `lam ≥ 0` and sub-normalized `tilt : X → ℝ`,
every `W ∈ rdFeasibleChannels p d D` satisfies
`H(p) + ∑ x, p(x) log(tilt x) - lam * D ≤ I(p, W)`. -/
theorem generalized_shannon_lower_bound {X Y : Type*} [Fintype X] [Fintype Y]
    (p : PMF X) (d : X → Y → ℝ) {lam D : ℝ} (hlam : 0 ≤ lam) {tilt : X → ℝ}
    (htilt0 : ∀ x, 0 ≤ tilt x)
    (htilt_le : ∀ y, ∑ x : X, tilt x * Real.exp (-lam * d x y) ≤ 1)
    (htilt_pos : ∀ x, p x ≠ 0 → 0 < tilt x) {W : DiscreteChannel X Y}
    (hW : W ∈ rdFeasibleChannels p d D) :
    pmfShannonEntropyReal p + ∑ x : X, (p x).toReal * Real.log (tilt x) - lam * D ≤
      channelMutualInfoNat p W := by
  have hsum_nn : 0 ≤ ∑ y : Y, (channelOutputPMF p W y).toReal *
      discreteKLDiv (fun x ↦ (backwardChannel p W y x).toReal)
        (fun x ↦ tilt x * Real.exp (-lam * d x y)) :=
    Finset.sum_nonneg fun y _ ↦ mul_nonneg ENNReal.toReal_nonneg (discreteKLDiv_nonneg_of_sum_le
      (fun _ ↦ ENNReal.toReal_nonneg) (fun x ↦ mul_nonneg (htilt0 x) (Real.exp_pos _).le)
      ((htilt_le y).trans_eq (backwardChannel p W y).sum_toReal_eq_one.symm) fun x hx ↦ by
        have hpx0 : p x = 0 := by_contra fun hne ↦
          (htilt_pos x hne).ne' ((mul_eq_zero.1 hx).resolve_right (Real.exp_pos _).ne')
        by_cases hy : channelOutputPMF p W y = 0
        · simp [backwardChannel_apply_of_eq_zero hy, hpx0]
        · simp [backwardChannel_apply_of_ne_zero hy, hpx0])
  have hid : ∑ y : Y, (channelOutputPMF p W y).toReal *
      discreteKLDiv (fun x ↦ (backwardChannel p W y x).toReal)
        (fun x ↦ tilt x * Real.exp (-lam * d x y)) =
      channelMutualInfoNat p W + lam * expectedDistortion p W d -
        (pmfShannonEntropyReal p + ∑ x : X, (p x).toReal * Real.log (tilt x)) := by
    simp_rw [discreteKLDiv_eq_sum, Finset.mul_sum]; rw [Finset.sum_comm, channelMutualInfoNat_def,
      expectedDistortion_def, pmfShannonEntropyReal_def]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hmul (y : Y) : (channelOutputPMF p W y).toReal * (backwardChannel p W y x).toReal =
        (p x).toReal * (W x y).toReal := by
      simpa [ENNReal.toReal_mul] using
        congrArg ENNReal.toReal (channelOutputPMF_mul_backwardChannel p W y x)
    by_cases hpx : p x = 0
    · have ht0 (y : Y) : (channelOutputPMF p W y).toReal * ((backwardChannel p W y x).toReal *
          Real.log ((backwardChannel p W y x).toReal / (tilt x * Real.exp (-(lam * d x y))))) =
          0 := by rw [← mul_assoc, hmul y, hpx, ENNReal.toReal_zero, zero_mul, zero_mul]
      simp [ht0, hpx]
    · have hpx_pos := ENNReal.toReal_pos hpx (p.apply_ne_top x)
      have htx := htilt_pos x hpx
      have hinner (y : Y) : (channelOutputPMF p W y).toReal *
          ((backwardChannel p W y x).toReal *
            Real.log ((backwardChannel p W y x).toReal / (tilt x * Real.exp (-lam * d x y)))) =
          (p x).toReal * (W x y).toReal *
            Real.log ((W x y).toReal / (channelOutputPMF p W y).toReal) +
          lam * ((p x).toReal * (W x y).toReal * d x y) -
          (p x).toReal * (W x y).toReal * Real.log (tilt x / (p x).toReal) := by
        by_cases hwy : W x y = 0
        · simp [← mul_assoc, hmul y, hwy]
        · have hwy_pos := ENNReal.toReal_pos hwy ((W x).apply_ne_top y)
          have hqy_ne0 : channelOutputPMF p W y ≠ 0 := fun hy0 ↦ by
            have := hmul y; rw [hy0, ENNReal.toReal_zero, zero_mul] at this
            exact (mul_pos hpx_pos hwy_pos).ne' this.symm
          have hqy_pos := ENNReal.toReal_pos hqy_ne0 ((channelOutputPMF p W).apply_ne_top y)
          have hrw : (backwardChannel p W y x).toReal / (tilt x * Real.exp (-lam * d x y)) =
              ((W x y).toReal / (channelOutputPMF p W y).toReal) /
                (tilt x / (p x).toReal) * Real.exp (lam * d x y) := by
            rw [backwardChannel_apply_of_ne_zero hqy_ne0, ENNReal.toReal_div, ENNReal.toReal_mul,
              neg_mul, Real.exp_neg]; field_simp [hqy_pos.ne', htx.ne', hpx_pos.ne']
          rw [← mul_assoc, hmul y, hrw, Real.log_mul (div_pos (div_pos hwy_pos hqy_pos)
              (div_pos htx hpx_pos)).ne' (Real.exp_pos _).ne',
            Real.log_div (div_pos hwy_pos hqy_pos).ne' (div_pos htx hpx_pos).ne',
            Real.log_exp]; ring
      simp_rw [hinner, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
        ← Finset.mul_sum]
      rw [(W x).sum_toReal_eq_one, mul_one, Real.log_div htx.ne' hpx_pos.ne', Real.negMulLog_def]
      ring
  rw [mem_rdFeasibleChannels_iff] at hW; nlinarith [mul_le_mul_of_nonneg_left hW hlam]

/-- If `(lam, tilt, q)` witnesses `IsDualAdmissible p d lam` and
`W_lam := dualForwardChannel p d lam tilt q ...` attains `expectedDistortion p W_lam d = D`,
then `rateDistortion p d D = H(p) + ∑ x, p(x) log(tilt x) - lam * D` and coincides with the
supremum over all admissible dual parameters `(lam', tilt', q')`. -/
theorem thm_dual_repaired {X Y : Type*} [Fintype X] [Fintype Y]
    (p : PMF X) (d : X → Y → ℝ) {lam D : ℝ} {tilt : X → ℝ} {q : PMF Y}
    (hlam : 0 < lam) (htilt0 : ∀ x, 0 ≤ tilt x)
    (hnorm : ∀ y, ∑ x : X, tilt x * Real.exp (-lam * d x y) = 1)
    (hmarg : ∀ x, (p x).toReal = tilt x * ∑ y : Y, (q y).toReal * Real.exp (-lam * d x y))
    (hD : expectedDistortion p (dualForwardChannel p d lam tilt q htilt0 hmarg) d = D) :
    rateDistortion p d D =
      pmfShannonEntropyReal p + ∑ x : X, (p x).toReal * Real.log (tilt x) - lam * D ∧
      rateDistortion p d D = sSup {v : ℝ | ∃ (lam' : ℝ) (tilt' : X → ℝ) (q' : PMF Y),
        0 < lam' ∧ (∀ x, 0 ≤ tilt' x) ∧
        (∀ y, ∑ x : X, tilt' x * Real.exp (-lam' * d x y) = 1) ∧
        (∀ x, (p x).toReal = tilt' x * ∑ y : Y, (q' y).toReal * Real.exp (-lam' * d x y)) ∧
        v = pmfShannonEntropyReal p + ∑ x : X, (p x).toReal * Real.log (tilt' x) - lam' * D} := by
  set W := dualForwardChannel p d lam tilt q htilt0 hmarg
  have hW_feas : W ∈ rdFeasibleChannels p d D := by rw [mem_rdFeasibleChannels_iff, hD]
  have hW_mi : channelMutualInfoNat p W =
      pmfShannonEntropyReal p + ∑ x : X, (p x).toReal * Real.log (tilt x) - lam * D := by
    rw [channelMutualInfoNat_dualForwardChannel hnorm, hD]
  have hrd_eq : rateDistortion p d D =
      pmfShannonEntropyReal p + ∑ x : X, (p x).toReal * Real.log (tilt x) - lam * D := by
    refine le_antisymm ((rateDistortion_le_of_mem_rdFeasibleChannels hW_feas).trans_eq hW_mi) ?_
    rw [rateDistortion_def]
    refine le_csInf ⟨channelMutualInfoNat p W, W, hW_feas, rfl⟩ fun _ ⟨W', hW', h⟩ ↦ h ▸
      generalized_shannon_lower_bound p d hlam.le htilt0
        (fun y ↦ (hnorm y).le) (fun _ hx ↦ isDualAdmissible_tilt_pos htilt0 hmarg hx) hW'
  refine ⟨hrd_eq, ?_⟩
  have hle : ∀ v ∈ {v : ℝ | ∃ (lam' : ℝ) (tilt' : X → ℝ) (q' : PMF Y),
      0 < lam' ∧ (∀ x, 0 ≤ tilt' x) ∧
      (∀ y, ∑ x : X, tilt' x * Real.exp (-lam' * d x y) = 1) ∧
      (∀ x, (p x).toReal = tilt' x * ∑ y : Y, (q' y).toReal * Real.exp (-lam' * d x y)) ∧
      v = pmfShannonEntropyReal p + ∑ x : X, (p x).toReal * Real.log (tilt' x) - lam' * D},
      v ≤ rateDistortion p d D := by
    rintro v ⟨lam', tilt', q', hlam', ht0', hnorm', hmarg', rfl⟩; rw [hrd_eq, ← hW_mi]
    exact generalized_shannon_lower_bound p d hlam'.le ht0'
      (fun y ↦ (hnorm' y).le) (fun _ hx ↦ isDualAdmissible_tilt_pos ht0' hmarg' hx) hW_feas
  exact le_antisymm
    (le_csSup ⟨rateDistortion p d D, hle⟩ ⟨lam, tilt, q, hlam, htilt0, hnorm, hmarg, hrd_eq⟩)
    (csSup_le ⟨rateDistortion p d D, lam, tilt, q, hlam, htilt0, hnorm, hmarg, hrd_eq⟩ hle)

private lemma bernoulli_toReal_true {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliPMF p true).toReal = p := by
  rw [bernoulliPMF_apply_true hp0 hp1, ENNReal.toReal_ofReal hp0]

private lemma bernoulli_toReal_false {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliPMF p false).toReal = 1 - p := by
  rw [bernoulliPMF_apply_false hp0 hp1, ENNReal.toReal_ofReal (sub_nonneg.2 hp1)]

private lemma bool_hamming_tilt_eq {lam : ℝ} {tilt : Bool → ℝ} (hlam : 0 < lam)
    (hnorm : ∀ y : Bool, ∑ x : Bool, tilt x * Real.exp (-lam * hammingDistortion Bool x y) = 1) :
    ∀ x : Bool, tilt x = (1 + Real.exp (-lam))⁻¹ := by
  set e : ℝ := Real.exp (-lam)
  have he_lt1 : e < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 hlam)
  have hf : tilt true * e + tilt false = 1 := by
    have h := hnorm false; rw [Fintype.sum_bool] at h; simpa [hammingDistortion_def, e] using h
  have ht : tilt true + tilt false * e = 1 := by
    have h := hnorm true; rw [Fintype.sum_bool] at h; simpa [hammingDistortion_def, e] using h
  have heq : tilt false = tilt true := sub_eq_zero.1 ((mul_eq_zero.1
    (show (tilt false - tilt true) * (1 - e) = 0 by linarith)).resolve_right
      (sub_ne_zero.2 he_lt1.ne'))
  have hval : tilt true = (1 + e)⁻¹ := eq_inv_of_mul_eq_one_left (by linarith)
  intro x; cases x <;> [exact heq.trans hval; exact hval]

private lemma bool_hamming_dual_bound {p lam : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2)
    (hlam : 0 < lam) {tilt : Bool → ℝ} {q : PMF Bool}
    (hnorm : ∀ y : Bool, ∑ x : Bool, tilt x * Real.exp (-lam * hammingDistortion Bool x y) = 1)
    (hmarg : ∀ x : Bool, (bernoulliPMF p x).toReal =
      tilt x * ∑ y : Bool, (q y).toReal * Real.exp (-lam * hammingDistortion Bool x y)) :
    Real.exp (-lam) ≤ p / (1 - p) ∧ Real.log ((1 - p) / p) ≤ lam := by
  set e : ℝ := Real.exp (-lam)
  have he_pos : 0 < e := Real.exp_pos _
  have he_lt1 : e < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 hlam)
  have hmt := hmarg true
  rw [bernoulli_toReal_true hp0.le (hp1.trans (by norm_num)),
    bool_hamming_tilt_eq hlam hnorm true, Fintype.sum_bool] at hmt
  have hmt' : p = (1 + e)⁻¹ * ((q true).toReal + (q false).toReal * e) := by
    simpa [hammingDistortion_def, e] using hmt
  have hq_sum : (q true).toReal + (q false).toReal = 1 := by
    have h := q.sum_toReal_eq_one; rwa [Fintype.sum_bool] at h
  have hmul : p * (1 + e) = e + (q true).toReal * (1 - e) := by
    have h1 : p * (1 + e) = (q true).toReal + (q false).toReal * e := by
      rw [mul_comm, hmt', ← mul_assoc, mul_inv_cancel₀ (by positivity : (0 : ℝ) < 1 + e).ne',
        one_mul]
    rw [h1, show (q false).toReal = 1 - (q true).toReal by linarith]; ring
  have hge : e ≤ p * (1 + e) := by
    nlinarith [ENNReal.toReal_nonneg (a := q true), sub_nonneg.2 he_lt1.le]
  have he_le : e ≤ p / (1 - p) := (le_div_iff₀ (by linarith)).2 (by linarith)
  have hratio : (1 - p) / p ≤ Real.exp lam := by
    rw [div_le_iff₀ hp0]
    calc 1 - p = ((1 - p) * e) * e⁻¹ := by field_simp [he_pos.ne']
      _ ≤ p * e⁻¹ := mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.2 he_pos.le)
      _ = Real.exp lam * p := by dsimp [e]; rw [mul_comm, Real.exp_neg, inv_inv]
  exact ⟨he_le, (Real.log_le_iff_le_exp (div_pos (by linarith) hp0)).2 hratio⟩

private lemma bool_hamming_rateDistortion_eq_zero {p : PMF Bool} {D : ℝ}
    (hD : (p true).toReal ≤ D) : rateDistortion p (hammingDistortion Bool) D = 0 := by
  let W₀ : DiscreteChannel Bool Bool := fun _ ↦ PMF.pure false
  have hfeas : W₀ ∈ rdFeasibleChannels p (hammingDistortion Bool) D := by
    rw [mem_rdFeasibleChannels_iff, expectedDistortion_def, Fintype.sum_bool]
    simpa [W₀, PMF.pure_apply, hammingDistortion_def] using hD
  have hmi0 : channelMutualInfoNat p W₀ = 0 := by
    have hout : channelOutputPMF p W₀ = PMF.pure false := by
      ext y; simp [channelOutputPMF_def, W₀]
    rw [channelMutualInfoNat_eq_sub_pmfShannonEntropyReal, hout]
    simp [W₀, pmfShannonEntropyReal_pure]
  exact le_antisymm ((rateDistortion_le_of_mem_rdFeasibleChannels hfeas).trans_eq hmi0)
    (rateDistortion_nonneg ⟨W₀, hfeas⟩)

/-- **Erratum counterexample on `Bool`**: for $X \sim \mathrm{Ber}(1/4)$, Hamming distortion,
and $D = 1/2$, `IsDualAdmissible p d (log 3)` holds and `R(1/2) = 0`, yet every admissible dual
candidate yields an objective `≤ -(1/4) * log 3 < 0 = R(1/2)`. -/
theorem errata_thm_dual_bool_counterexample :
    let p := bernoulliPMF (1 / 4)
    let d := hammingDistortion Bool
    let D : ℝ := 1 / 2
    IsDualAdmissible p d (Real.log 3) ∧
      rateDistortion p d D = 0 ∧
      ∀ (lam : ℝ) (tilt : Bool → ℝ) (q : PMF Bool),
        0 < lam → (∀ x, 0 ≤ tilt x) →
        (∀ y, ∑ x : Bool, tilt x * Real.exp (-lam * d x y) = 1) →
        (∀ x, (p x).toReal = tilt x * ∑ y : Bool, (q y).toReal * Real.exp (-lam * d x y)) →
        pmfShannonEntropyReal p + ∑ x : Bool, (p x).toReal * Real.log (tilt x) - lam * D ≤
          -(1 / 4) * Real.log 3 ∧ -(1 / 4) * Real.log 3 < rateDistortion p d D := by
  intro p d D
  have hpt : (p true).toReal = 1 / 4 := bernoulli_toReal_true (by norm_num) (by norm_num)
  have hpf : (p false).toReal = 3 / 4 := by
    rw [show p = bernoulliPMF (1 / 4) from rfl, bernoulli_toReal_false (by norm_num) (by norm_num)]
    norm_num
  have hadm : IsDualAdmissible p d (Real.log 3) := by
    have he : Real.exp (-Real.log 3) = 1 / 3 := by
      rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
    refine ⟨Real.log_pos (by norm_num), fun _ ↦ 3 / 4, PMF.pure false, fun _ ↦ by norm_num,
      fun y ↦ ?_, fun x ↦ ?_⟩
    · cases y <;> simp [d, hammingDistortion_def, he] <;> norm_num
    · cases x
      · simp [d, PMF.pure_apply, hpf, he]
      · simp [d, PMF.pure_apply, hpt, he]; norm_num
  have hrd0 : rateDistortion p d D = 0 :=
    bool_hamming_rateDistortion_eq_zero (by rw [hpt]; norm_num [D])
  refine ⟨hadm, hrd0, fun lam tilt q hlam _ hnorm hmarg ↦ ?_⟩
  set e : ℝ := Real.exp (-lam)
  have hlam_ge : Real.log 3 ≤ lam := by
    have h := (bool_hamming_dual_bound (p := 1 / 4) (by norm_num) (by norm_num) hlam hnorm hmarg).2
    rwa [show (1 - (1 / 4 : ℝ)) / (1 / 4) = 3 by norm_num] at h
  have hlog_cosh : Real.log (4 / Real.sqrt 3) ≤ Real.log (1 + e) + lam / 2 := by
    set t : ℝ := Real.exp (lam / 2); have ht_pos : 0 < t := Real.exp_pos _
    have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
    have ht2 : 3 ≤ t ^ 2 := by
      rw [← Real.exp_nat_mul, show (2 : ℕ) * (lam / 2) = lam by ring]
      exact (Real.log_le_iff_le_exp (by norm_num)).1 hlam_ge
    have ht : Real.sqrt 3 ≤ t := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    have hcosh : 4 / Real.sqrt 3 ≤ t * (1 + e) := by
      have hmul_eq : t * (1 + e) = t + t⁻¹ := by
        dsimp [t, e]; rw [mul_add, mul_one, ← Real.exp_add, ← Real.exp_neg]; congr 2; ring
      have h13 : 1 ≤ Real.sqrt 3 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      have hnn : 0 ≤ (t - Real.sqrt 3) * (t * Real.sqrt 3 - 1) :=
        mul_nonneg (sub_nonneg.2 ht) (by nlinarith)
      rw [hmul_eq, div_le_iff₀ hs3]; field_simp [ht_pos.ne']; nlinarith
    calc Real.log (4 / Real.sqrt 3)
        ≤ Real.log (t * (1 + e)) := Real.log_le_log (by positivity) hcosh
      _ = Real.log (1 + e) + lam / 2 := by
          rw [Real.log_mul ht_pos.ne' (by positivity), add_comm]; dsimp [t]; rw [Real.log_exp]
  have hent : pmfShannonEntropyReal p = Real.log 4 - (3 / 4) * Real.log 3 := by
    rw [pmfShannonEntropyReal_def, Fintype.sum_bool, hpt, hpf, Real.negMulLog_def]; dsimp only
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
      Real.log_one]; ring
  have hlog4s3 : Real.log (4 / Real.sqrt 3) = Real.log 4 - (1 / 2) * Real.log 3 := by
    rw [Real.log_div (by norm_num) (Real.sqrt_pos.2 (by norm_num)).ne',
      Real.sqrt_eq_rpow, Real.log_rpow (by norm_num)]
  have hsum_tilt : ∑ x : Bool, (p x).toReal * Real.log (tilt x) = -Real.log (1 + e) := by
    simp_rw [bool_hamming_tilt_eq hlam hnorm, Real.log_inv]; rw [Fintype.sum_bool, hpt, hpf]; ring
  refine ⟨by rw [hent, hsum_tilt]; rw [hlog4s3] at hlog_cosh; dsimp [D]; linarith,
    by rw [hrd0]; linarith [Real.log_pos (by norm_num : (1 : ℝ) < 3)]⟩

/-- The 3-state source distribution `p = (1/10, 2/5, 1/2)` on `Fin 3`. -/
def counterexampleFin3PMF : PMF (Fin 3) :=
  PMF.ofFintype (fun x : Fin 3 ↦ match x with
    | 0 => ENNReal.ofReal (1 / 10) | 1 => ENNReal.ofReal (2 / 5) | 2 => ENNReal.ofReal (1 / 2))
    (by rw [Fin.sum_univ_three]; dsimp only
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
          ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num)

lemma toReal_counterexampleFin3PMF_zero : (counterexampleFin3PMF 0).toReal = 1 / 10 := by
  rw [counterexampleFin3PMF, PMF.ofFintype_apply]; exact ENNReal.toReal_ofReal (by norm_num)

lemma toReal_counterexampleFin3PMF_one : (counterexampleFin3PMF 1).toReal = 2 / 5 := by
  rw [counterexampleFin3PMF, PMF.ofFintype_apply]; exact ENNReal.toReal_ofReal (by norm_num)

lemma toReal_counterexampleFin3PMF_two : (counterexampleFin3PMF 2).toReal = 1 / 2 := by
  rw [counterexampleFin3PMF, PMF.ofFintype_apply]; exact ENNReal.toReal_ofReal (by norm_num)

private lemma fin3_hamming_tilt_eq {lam : ℝ} {tilt : Fin 3 → ℝ} (hlam : 0 < lam)
    (hnorm : ∀ y : Fin 3,
      ∑ x : Fin 3, tilt x * Real.exp (-lam * hammingDistortion (Fin 3) x y) = 1) :
    ∀ x : Fin 3, tilt x = (1 + 2 * Real.exp (-lam))⁻¹ := by
  set e : ℝ := Real.exp (-lam); have he_lt1 : e < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 hlam)
  have hn0 : tilt 0 + tilt 1 * e + tilt 2 * e = 1 := by
    have h := hnorm 0; rw [Fin.sum_univ_three] at h; simpa [hammingDistortion_def, e] using h
  have hn1 : tilt 0 * e + tilt 1 + tilt 2 * e = 1 := by
    have h := hnorm 1; rw [Fin.sum_univ_three] at h; simpa [hammingDistortion_def, e] using h
  have hn2 : tilt 0 * e + tilt 1 * e + tilt 2 = 1 := by
    have h := hnorm 2; rw [Fin.sum_univ_three] at h; simpa [hammingDistortion_def, e] using h
  have h01 : tilt 0 = tilt 1 := sub_eq_zero.1 ((mul_eq_zero.1
    (show (tilt 0 - tilt 1) * (1 - e) = 0 by linarith)).resolve_right (sub_ne_zero.2 he_lt1.ne'))
  have h12 : tilt 1 = tilt 2 := sub_eq_zero.1 ((mul_eq_zero.1
    (show (tilt 1 - tilt 2) * (1 - e) = 0 by linarith)).resolve_right (sub_ne_zero.2 he_lt1.ne'))
  have ht0 : tilt 0 = (1 + 2 * e)⁻¹ := eq_inv_of_mul_eq_one_left (by linarith)
  intro x; fin_cases x <;>
    [exact ht0; exact h01.symm.trans ht0; exact (h01.trans h12).symm.trans ht0]

lemma fin3_isDualAdmissible_iff (lam : ℝ) :
    IsDualAdmissible counterexampleFin3PMF (hammingDistortion (Fin 3)) lam ↔
      Real.log 8 ≤ lam := by
  have hp0 := toReal_counterexampleFin3PMF_zero; have hp1 := toReal_counterexampleFin3PMF_one
  have hp2 := toReal_counterexampleFin3PMF_two
  constructor
  · rintro ⟨hlam, tilt, q, _, hnorm, hmarg⟩
    set e : ℝ := Real.exp (-lam); have he_pos : 0 < e := Real.exp_pos _
    have he_lt1 : e < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 hlam)
    have hm0 := hmarg 0; rw [hp0, fin3_hamming_tilt_eq hlam hnorm 0, Fin.sum_univ_three] at hm0
    have hq_sum : (q 0).toReal + (q 1).toReal + (q 2).toReal = 1 := by
      have h := q.sum_toReal_eq_one; rwa [Fin.sum_univ_three] at h
    have hm0' : (1 / 10 : ℝ) =
        (1 + 2 * e)⁻¹ * ((q 0).toReal + (q 1).toReal * e + (q 2).toReal * e) := by
      simpa [hammingDistortion_def, e] using hm0
    have h12e : (1 + 2 * e) / 10 = e + (1 - e) * (q 0).toReal := by
      have h1 : (1 + 2 * e) * (1 / 10 : ℝ) =
          (q 0).toReal + (q 1).toReal * e + (q 2).toReal * e := by
        rw [hm0', ← mul_assoc, mul_inv_cancel₀ (by positivity : (0 : ℝ) < 1 + 2 * e).ne', one_mul]
      have hq12 : (q 1).toReal * e + (q 2).toReal * e = (1 - (q 0).toReal) * e := by
        calc (q 1).toReal * e + (q 2).toReal * e = ((q 1).toReal + (q 2).toReal) * e := by ring
          _ = (1 - (q 0).toReal) * e := by
              rw [show (q 1).toReal + (q 2).toReal = 1 - (q 0).toReal by linarith]
      linarith
    have he_le : e ≤ 1 / 8 := by
      nlinarith [ENNReal.toReal_nonneg (a := q 0), sub_nonneg.2 he_lt1.le]
    have hinv : (8 : ℝ) ≤ Real.exp lam := by
      rw [← inv_inv (Real.exp lam), ← Real.exp_neg]
      exact (le_inv_comm₀ (by norm_num : (0 : ℝ) < 8) he_pos).2 (by simpa [e] using he_le)
    exact (Real.log_le_iff_le_exp (by norm_num)).2 hinv
  · intro hlam
    have hlam_pos : 0 < lam := lt_of_lt_of_le (Real.log_pos (by norm_num)) hlam
    set e : ℝ := Real.exp (-lam)
    have he_pos : 0 < e := Real.exp_pos _
    have he_le : e ≤ 1 / 8 := by
      dsimp [e]; rw [Real.exp_neg]
      exact (inv_le_comm₀ (Real.exp_pos _) (by norm_num)).2
        (by simpa using (Real.log_le_iff_le_exp (by norm_num)).1 hlam)
    set q0 : ℝ := ((1 / 10 : ℝ) * (1 + 2 * e) - e) / (1 - e)
    set q1 : ℝ := ((2 / 5 : ℝ) * (1 + 2 * e) - e) / (1 - e)
    set q2 : ℝ := ((1 / 2 : ℝ) * (1 + 2 * e) - e) / (1 - e)
    have hq0 : 0 ≤ q0 := div_nonneg (by linarith) (by linarith)
    have hq1 : 0 ≤ q1 := div_nonneg (by linarith) (by linarith)
    have hq2 : 0 ≤ q2 := div_nonneg (by linarith) (by linarith)
    have h12e : 1 + 2 * e ≠ 0 := by linarith
    have h1e : 1 - e ≠ 0 := by linarith
    have hq_sum : q0 + q1 + q2 = 1 := by dsimp [q0, q1, q2]; field_simp [h1e]; ring
    let q : PMF (Fin 3) := PMF.ofFintype (fun y : Fin 3 ↦ match y with
      | 0 => ENNReal.ofReal q0 | 1 => ENNReal.ofReal q1 | 2 => ENNReal.ofReal q2) (by
        rw [Fin.sum_univ_three]; dsimp only
        rw [← ENNReal.ofReal_add hq0 hq1, ← ENNReal.ofReal_add (add_nonneg hq0 hq1) hq2,
          hq_sum, ENNReal.ofReal_one])
    have he_eq : Real.exp (-lam) = e := rfl
    refine ⟨hlam_pos, fun _ ↦ (1 + 2 * e)⁻¹, q,
      fun _ ↦ inv_nonneg.2 (by linarith), fun y ↦ ?_, fun x ↦ ?_⟩
    · rw [Fin.sum_univ_three]; fin_cases y <;> simp [he_eq] <;> field_simp [h12e] <;> ring
    · rw [Fin.sum_univ_three]
      fin_cases x <;> simp [q, hp0, hp1, hp2, ENNReal.toReal_ofReal hq0, ENNReal.toReal_ofReal hq1,
        ENNReal.toReal_ofReal hq2, he_eq] <;> dsimp [q0, q1, q2] <;> field_simp [h12e, h1e] <;> ring

/-- **Interior-point erratum counterexample on `Fin 3`**: for `p = (1/10, 2/5, 1/2)` with Hamming
distortion at `D = 13/40 ∈ (0, D_max)`, `I = [log 8, ∞)` is nonempty, `0`-distortion is feasible,
and `R(D) > 0`, yet every admissible dual candidate yields a value strictly below Kostina's
sub-normalized lower bound (hence strictly below `R(D)`). -/
theorem errata_thm_dual_fin3_interior_counterexample :
    let p := counterexampleFin3PMF
    let d := hammingDistortion (Fin 3)
    let D : ℝ := 13 / 40
    (∀ lam, IsDualAdmissible p d lam ↔ Real.log 8 ≤ lam) ∧
      (rdFeasibleChannels p d 0).Nonempty ∧
      0 < rateDistortion p d D ∧
      ∀ (lam : ℝ) (tilt : Fin 3 → ℝ) (q : PMF (Fin 3)),
        0 < lam → (∀ x, 0 ≤ tilt x) →
        (∀ y, ∑ x : Fin 3, tilt x * Real.exp (-lam * d x y) = 1) →
        (∀ x, (p x).toReal = tilt x * ∑ y : Fin 3, (q y).toReal * Real.exp (-lam * d x y)) →
        pmfShannonEntropyReal p + ∑ x : Fin 3, (p x).toReal * Real.log (tilt x) - lam * D <
          rateDistortion p d D := by
  intro p d D
  have hp0 := toReal_counterexampleFin3PMF_zero; have hp1 := toReal_counterexampleFin3PMF_one
  have hp2 := toReal_counterexampleFin3PMF_two
  have hfeas0 : (rdFeasibleChannels p d 0).Nonempty := ⟨fun x ↦ PMF.pure x, by
    rw [mem_rdFeasibleChannels_iff, expectedDistortion_idChannel]; simp [d, hammingDistortion_self]⟩
  let u : Fin 3 → ℝ := fun x ↦ match x with | 0 => 3 / 10 | 1 => 27 / 40 | 2 => 27 / 40
  let kostinaLB : ℝ := pmfShannonEntropyReal p + ∑ x : Fin 3, (p x).toReal * Real.log (u x) -
    Real.log 3 * D
  have hkostina_le : kostinaLB ≤ rateDistortion p d D := by
    rw [rateDistortion_def]
    refine le_csInf ((hfeas0.mono (rdFeasibleChannels_mono p d (by norm_num [D]))).image _) ?_
    rintro _ ⟨W, hW, rfl⟩
    refine generalized_shannon_lower_bound p d (Real.log_nonneg (by norm_num))
      (fun x ↦ by fin_cases x <;> norm_num [u]) (fun y ↦ ?_)
      (fun x _ ↦ by fin_cases x <;> norm_num [u]) hW
    have he3 : Real.exp (-Real.log 3) = 1 / 3 := by
      rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
    rw [Fin.sum_univ_three]; fin_cases y <;> simp [u, d, he3] <;> norm_num
  have hent : pmfShannonEntropyReal p = (1 / 5 : ℝ) * Real.log 2 + (1 / 2 : ℝ) * Real.log 5 := by
    rw [pmfShannonEntropyReal_def, Fin.sum_univ_three, hp0, hp1, hp2, Real.negMulLog_def]
    dsimp only
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (by norm_num), Real.log_one,
      show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]; ring
  have hsum_u : ∑ x : Fin 3, (p x).toReal * Real.log (u x) =
      (14 / 5 : ℝ) * Real.log 3 - (14 / 5 : ℝ) * Real.log 2 - Real.log 5 := by
    rw [Fin.sum_univ_three, hp0, hp1, hp2]; dsimp [u]
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
      show (10 : ℝ) = 2 * 5 by norm_num, show (27 : ℝ) = 3 ^ 3 by norm_num,
      show (40 : ℝ) = 2 ^ 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]; norm_num; ring
  have hkostina_pos : 0 < kostinaLB := by
    have h40 : 40 * kostinaLB = Real.log ((3 : ℝ) ^ 99 / ((2 : ℝ) ^ 104 * 5 ^ 20)) := by
      dsimp [kostinaLB, D]; rw [hent, hsum_u, Real.log_div (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
      norm_num; ring
    have hpow : ((2 : ℝ) ^ 104 * 5 ^ 20) < 3 ^ 99 := by norm_num
    linarith [Real.log_pos ((one_lt_div (by positivity : (0 : ℝ) < 2 ^ 104 * 5 ^ 20)).2 hpow)]
  refine ⟨fin3_isDualAdmissible_iff, hfeas0, hkostina_pos.trans_le hkostina_le,
    fun lam tilt q hlam ht0 hnorm hmarg ↦ ?_⟩
  have hlam_ge : Real.log 8 ≤ lam :=
    (fin3_isDualAdmissible_iff lam).1 ⟨hlam, tilt, q, ht0, hnorm, hmarg⟩
  set e : ℝ := Real.exp (-lam); set t : ℝ := lam - Real.log 8
  have ht_nn : 0 ≤ t := sub_nonneg.2 hlam_ge
  have hsum_tilt : ∑ x : Fin 3, (p x).toReal * Real.log (tilt x) = -Real.log (1 + 2 * e) := by
    simp_rw [fin3_hamming_tilt_eq hlam hnorm, Real.log_inv]
    rw [Fin.sum_univ_three, hp0, hp1, hp2]; ring
  have he_eq : e = (1 / 8 : ℝ) * Real.exp (-t) := by
    dsimp [e, t]; rw [show -(lam - Real.log 8) = Real.log 8 - lam by ring, Real.exp_sub,
      Real.exp_log (by norm_num), Real.exp_neg]; ring
  have hdual_le_log8 : pmfShannonEntropyReal p - Real.log (1 + 2 * e) - lam * D ≤
      pmfShannonEntropyReal p - Real.log (5 / 4) - Real.log 8 * D := by
    have hne : (4 : ℝ) + Real.exp (-t) ≠ 0 := by positivity
    have hlog_step : Real.log (5 / (4 + Real.exp (-t))) ≤ (13 / 40 : ℝ) * t := by
      have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < (5 : ℝ) / (4 + Real.exp (-t)))
      have h2 : 5 / (4 + Real.exp (-t)) - 1 = (1 - Real.exp (-t)) / (4 + Real.exp (-t)) := by
        field_simp [hne]; ring
      have h3 : (1 - Real.exp (-t)) / (4 + Real.exp (-t)) ≤ (1 - Real.exp (-t)) / 4 :=
        div_le_div_of_nonneg_left (sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 ht_nn)))
          (by norm_num) (by linarith [Real.exp_pos (-t)])
      linarith [Real.add_one_le_exp (-t)]
    have hlog_rw : Real.log (5 / 4) - Real.log (1 + 2 * e) =
        Real.log (5 / (4 + Real.exp (-t))) := by
      rw [he_eq, ← Real.log_div (by norm_num) (by positivity)]; congr 1; field_simp [hne]; ring
    rw [show lam = Real.log 8 + t by dsimp [t]; ring]; dsimp [D]; linarith
  have hgap : pmfShannonEntropyReal p - Real.log (5 / 4) - Real.log 8 * D < kostinaLB := by
    have h40_gap :
        40 * (kostinaLB - (pmfShannonEntropyReal p - Real.log (5 / 4) - Real.log 8 * D)) =
          9 * Real.log ((3 : ℝ) ^ 11 / 2 ^ 17) := by
      dsimp [kostinaLB, D]
      rw [hsum_u, Real.log_div (by norm_num) (by norm_num),
        show (8 : ℝ) = 2 ^ 3 by norm_num, show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow,
        Real.log_pow, Real.log_pow]; norm_num; ring
    have hpow : (2 : ℝ) ^ 17 < 3 ^ 11 := by norm_num
    linarith [mul_pos (by norm_num : (0 : ℝ) < 9)
      (Real.log_pos ((one_lt_div (by positivity : (0 : ℝ) < 2 ^ 17)).2 hpow))]
  rw [hsum_tilt]; exact hdual_le_log8.trans_lt (hgap.trans_le hkostina_le)

end TheoremDual

/-! ### Example 1 (`ex:a1`): Binary Source with Hamming Distortion -/

section BinaryHammingExample

/-- At `p = 0`, `bernoulliPMF 0` has an empty dual admissible set `I = ∅`. -/
theorem binaryHamming_not_isDualAdmissible_zero (lam : ℝ) :
    ¬ IsDualAdmissible (bernoulliPMF 0) (hammingDistortion Bool) lam := by
  rintro ⟨hlam, tilt, q, _, hnorm, hmarg⟩
  have hpt : (bernoulliPMF 0 true).toReal = 0 := by
    simp [bernoulliPMF_apply_true le_rfl (by norm_num)]
  have hmt := hmarg true; rw [hpt, bool_hamming_tilt_eq hlam hnorm true] at hmt
  have hpos := mul_pos (inv_pos.2 (by positivity : 0 < 1 + Real.exp (-lam)))
    (sum_toReal_mul_exp_pos q (fun y ↦ -lam * hammingDistortion Bool true y))
  linarith

/-- Exact dual admissibility set for a binary source `bernoulliPMF p` (`0 < p ≤ 1/2`) under
Hamming distortion. -/
theorem binaryHamming_isDualAdmissible_iff {p lam : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    IsDualAdmissible (bernoulliPMF p) (hammingDistortion Bool) lam ↔
      0 < lam ∧ Real.log ((1 - p) / p) ≤ lam := by
  have hpt := bernoulli_toReal_true hp0.le (hp1.trans (by norm_num))
  have hpf := bernoulli_toReal_false hp0.le (hp1.trans (by norm_num))
  refine ⟨fun ⟨hlam, _, _, _, hnorm, hmarg⟩ ↦
      ⟨hlam, (bool_hamming_dual_bound hp0 hp1 hlam hnorm hmarg).2⟩, fun ⟨hlam, hlog⟩ ↦ ?_⟩
  set e : ℝ := Real.exp (-lam)
  have he_pos : 0 < e := Real.exp_pos _
  have he_lt1 : e < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 hlam)
  have he_le : (1 - p) * e ≤ p := by
    have h1 : 1 - p ≤ Real.exp lam * p :=
      (div_le_iff₀ hp0).1 ((Real.log_le_iff_le_exp (div_pos (by linarith) hp0)).1 hlog)
    calc (1 - p) * e ≤ (Real.exp lam * p) * e := mul_le_mul_of_nonneg_right h1 he_pos.le
      _ = p := by
          dsimp [e]; rw [mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  set q_val : ℝ := (p * (1 + e) - e) / (1 - e)
  have hq0 : 0 ≤ q_val := div_nonneg (by linarith) (by linarith)
  have hq1 : q_val ≤ 1 := (div_le_one (by linarith)).2 (by nlinarith)
  have hqt := bernoulli_toReal_true hq0 hq1; have hqf := bernoulli_toReal_false hq0 hq1
  have he_eq : Real.exp (-lam) = e := rfl
  have h1e : 1 + e ≠ 0 := by linarith
  have hsub : 1 - e ≠ 0 := by linarith
  refine ⟨hlam, fun _ ↦ (1 + e)⁻¹, bernoulliPMF q_val,
    fun _ ↦ inv_nonneg.2 (by linarith), fun y ↦ ?_, fun x ↦ ?_⟩
  · cases y
    · simp [hammingDistortion_def, he_eq]; field_simp [h1e]; ring
    · simp [hammingDistortion_def, he_eq]; field_simp [h1e]
  · rw [Fintype.sum_bool]
    cases x <;> simp [hpf, hpt, hqt, hqf, he_eq, q_val] <;> field_simp [h1e, hsub] <;> ring

private lemma bool_hamming_rateDistortion_zero (q : PMF Bool) :
    rateDistortion q (hammingDistortion Bool) 0 = pmfShannonEntropyReal q := by
  let W_id : DiscreteChannel Bool Bool := fun x ↦ PMF.pure x
  have hfeas_id : W_id ∈ rdFeasibleChannels q (hammingDistortion Bool) 0 := by
    rw [mem_rdFeasibleChannels_iff, expectedDistortion_idChannel]; simp [hammingDistortion_self]
  refine le_antisymm ((rateDistortion_zero_le hfeas_id).trans_eq (channelMutualInfoNat_idChannel q))
    ?_
  rw [rateDistortion_def]
  refine le_csInf ⟨channelMutualInfoNat q W_id, W_id, hfeas_id, rfl⟩ ?_
  rintro _ ⟨W, hW, rfl⟩
  rw [mem_rdFeasibleChannels_iff, expectedDistortion_def, Fintype.sum_bool] at hW
  simp only [Fintype.sum_bool, hammingDistortion_def, ↓reduceIte, Bool.false_eq_true,
    Bool.true_eq_false, mul_zero, mul_one, zero_add, add_zero] at hW
  have hnn_tf : 0 ≤ (q true).toReal * (W true false).toReal :=
    mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hnn_ft : 0 ≤ (q false).toReal * (W false true).toReal :=
    mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have htf : (q true).toReal * (W true false).toReal = 0 := by linarith
  have hft : (q false).toReal * (W false true).toReal = 0 := by linarith
  have hsum_t : (W true true).toReal + (W true false).toReal = 1 := by
    simpa [Fintype.sum_bool] using (W true).sum_toReal_eq_one
  have hsum_f : (W false true).toReal + (W false false).toReal = 1 := by
    simpa [Fintype.sum_bool] using (W false).sum_toReal_eq_one
  have hout : channelOutputPMF q W = q := by
    ext y
    rw [← ENNReal.toReal_eq_toReal_iff' ((channelOutputPMF q W).apply_ne_top y) (q.apply_ne_top y),
      toReal_channelOutputPMF_apply, Fintype.sum_bool]
    cases y
    · calc (q true).toReal * (W true false).toReal + (q false).toReal * (W false false).toReal
          = 0 + (q false).toReal * (1 - (W false true).toReal) := by
            rw [htf, show (W false false).toReal = 1 - (W false true).toReal by linarith]
        _ = (q false).toReal := by linarith
    · calc (q true).toReal * (W true true).toReal + (q false).toReal * (W false true).toReal
          = (q true).toReal * (1 - (W true false).toReal) + 0 := by
            rw [hft, show (W true true).toReal = 1 - (W true false).toReal by linarith]
        _ = (q true).toReal := by linarith
  have hcond0 : ∑ x : Bool, (q x).toReal * pmfShannonEntropyReal (W x) = 0 := by
    rw [Fintype.sum_bool]
    have ht0 : (q true).toReal * pmfShannonEntropyReal (W true) = 0 := by
      rcases mul_eq_zero.1 htf with hq0 | hw0
      · simp [hq0]
      · have hw1 : (W true true).toReal = 1 := by linarith
        simp [pmfShannonEntropyReal_def, hw0, hw1]
    have hf0 : (q false).toReal * pmfShannonEntropyReal (W false) = 0 := by
      rcases mul_eq_zero.1 hft with hq0 | hw0
      · simp [hq0]
      · have hw1 : (W false false).toReal = 1 := by linarith
        simp [pmfShannonEntropyReal_def, hw0, hw1]
    linarith
  rw [channelMutualInfoNat_eq_sub_pmfShannonEntropyReal, hout, hcond0, sub_zero]

/-- Binary Hamming rate-distortion formula: for `0 ≤ D ≤ p ≤ 1/2`,
`rateDistortion (bernoulliPMF p) (hammingDistortion Bool) D = Real.binEntropy p -
Real.binEntropy D`. -/
theorem binaryHamming_rateDistortion {p D : ℝ} (hD0 : 0 ≤ D) (hDp : D ≤ p) (hp1 : p ≤ 1 / 2) :
    rateDistortion (bernoulliPMF p) (hammingDistortion Bool) D =
      Real.binEntropy p - Real.binEntropy D := by
  have hp0 : 0 ≤ p := hD0.trans hDp
  have hpt := bernoulli_toReal_true hp0 (hp1.trans (by norm_num))
  have hpf := bernoulli_toReal_false hp0 (hp1.trans (by norm_num))
  have hent_p : pmfShannonEntropyReal (bernoulliPMF p) = Real.binEntropy p := by
    rw [pmfShannonEntropyReal_def, Fintype.sum_bool, hpt, hpf,
      Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, add_comm]
  rcases hD0.eq_or_lt with rfl | hD0_pos
  · rw [bool_hamming_rateDistortion_zero, hent_p, Real.binEntropy_zero, sub_zero]
  · by_cases hD_half : D = 1 / 2
    · have hp_half : p = 1 / 2 := le_antisymm hp1 (hD_half ▸ hDp)
      rw [hD_half, hp_half, bool_hamming_rateDistortion_eq_zero, sub_self]
      exact (bernoulli_toReal_true (by norm_num) (by norm_num)).le
    · have hD_lt : D < 1 / 2 := lt_of_le_of_ne (hDp.trans hp1) hD_half
      set lam : ℝ := Real.log ((1 - D) / D)
      have hlam_pos : 0 < lam := Real.log_pos ((one_lt_div hD0_pos).2 (by linarith))
      have he_eq : Real.exp (-lam) = D / (1 - D) := by
        dsimp [lam]; rw [Real.exp_neg, Real.exp_log (div_pos (by linarith) hD0_pos), inv_div]
      set q_val : ℝ := (p - D) / (1 - 2 * D)
      have hq0 : 0 ≤ q_val := div_nonneg (by linarith) (by linarith)
      have hq1 : q_val ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
      let tilt : Bool → ℝ := fun _ ↦ 1 - D; let q : PMF Bool := bernoulliPMF q_val
      have ht0 : ∀ x, 0 ≤ tilt x := fun _ ↦ by linarith
      have h1D : 1 - D ≠ 0 := by linarith
      have h12D : 1 - D * 2 ≠ 0 := by linarith
      have hnorm : ∀ y, ∑ x : Bool, tilt x * Real.exp (-lam * hammingDistortion Bool x y) = 1 := by
        intro y; rw [Fintype.sum_bool]
        cases y <;> simp [tilt, he_eq] <;> field_simp [h1D] <;> ring
      have hmarg : ∀ x, (bernoulliPMF p x).toReal =
          tilt x * ∑ y : Bool, (q y).toReal * Real.exp (-lam * hammingDistortion Bool x y) := by
        have hqt := bernoulli_toReal_true hq0 hq1; have hqf := bernoulli_toReal_false hq0 hq1
        intro x; rw [Fintype.sum_bool]
        cases x <;> simp [q, hpf, hpt, tilt, hqt, hqf, he_eq, q_val] <;>
          field_simp [h1D, h12D] <;> ring
      set W := dualForwardChannel (bernoulliPMF p) (hammingDistortion Bool) lam tilt q ht0 hmarg
      have hW_dist : expectedDistortion (bernoulliPMF p) W (hammingDistortion Bool) = D := by
        rw [expectedDistortion_def]
        simp_rw [Fintype.sum_bool, W, mul_toReal_dualForwardChannel_apply]
        have hsum_q : (q true).toReal + (q false).toReal = 1 := by
          have h := q.sum_toReal_eq_one; rwa [Fintype.sum_bool] at h
        trans ((q false).toReal + (q true).toReal) * ((1 - D) * (D / (1 - D)))
        · simp [tilt, he_eq]; ring
        · rw [add_comm, hsum_q, one_mul, mul_div_cancel₀ _ h1D]
      have hdual := (thm_dual_repaired (bernoulliPMF p) (hammingDistortion Bool) hlam_pos ht0
        hnorm hmarg hW_dist).1
      rw [hdual, hent_p, Fintype.sum_bool, hpt, hpf]; simp only [tilt]
      have hlogD : Real.binEntropy D = -Real.log (1 - D) + D * Real.log ((1 - D) / D) := by
        rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]; dsimp only
        rw [Real.log_div (by linarith) hD0_pos.ne']; ring
      dsimp [lam]; linarith

/-- Binary symmetric backward likelihood channel $P^{\lambda_0}_{X|U}$ induced by tilting Hamming
distortion with parameter `lam₀`. -/
def binaryHammingChannel (lam₀ : ℝ) : DiscreteChannel Bool Bool :=
  fun u ↦ bernoulliPMF (if u then (1 + Real.exp (-lam₀))⁻¹
    else Real.exp (-lam₀) / (1 + Real.exp (-lam₀)))

lemma toReal_binaryHammingChannel_apply (lam₀ : ℝ) (u x : Bool) :
    (binaryHammingChannel lam₀ u x).toReal =
      (1 + Real.exp (-lam₀))⁻¹ * Real.exp (-lam₀ * hammingDistortion Bool x u) := by
  set e : ℝ := Real.exp (-lam₀)
  have he_pos : 0 < e := Real.exp_pos _; have h1e_pos : 0 < 1 + e := by linarith
  have hinv0 : 0 ≤ (1 + e)⁻¹ := (inv_pos.2 h1e_pos).le
  have hinv1 : (1 + e)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hfrac0 : 0 ≤ e / (1 + e) := div_nonneg he_pos.le h1e_pos.le
  have hfrac1 : e / (1 + e) ≤ 1 := (div_le_one h1e_pos).2 (by linarith)
  have he_eq : Real.exp (-lam₀) = e := rfl
  cases u <;> cases x <;> simp only [binaryHammingChannel, hammingDistortion_def]
  · simp only [Bool.false_eq_true, ↓reduceIte]; rw [bernoulli_toReal_false hfrac0 hfrac1]
    simp; field_simp [h1e_pos.ne']; ring
  · simp only [Bool.false_eq_true, ↓reduceIte]; rw [bernoulli_toReal_true hfrac0 hfrac1]
    simp [he_eq]; ring
  · simp only [↓reduceIte]; rw [bernoulli_toReal_false hinv0 hinv1]
    simp [he_eq]; field_simp [h1e_pos.ne']; ring
  · simp only [↓reduceIte]; rw [bernoulli_toReal_true hinv0 hinv1]; simp

/-- Log-likelihood RDF formula for a binary source under `binaryHammingChannel lam₀`: for
`p ≤ 1/2`, `lam₀ > 0`, and `D_tilde ∈ [log(1 + e^{-lam₀}), lam₀ p + log(1 + e^{-lam₀})]`,
$R_{\ell\ell}(\widetilde{D}) = h_{\mathrm{bin}}(p) - h_{\mathrm{bin}}((\widetilde{D} -
\log(1 + e^{-\lambda_0})) / \lambda_0)$. -/
theorem binaryHamming_rlldf_translation {p lam₀ D_tilde : ℝ} (hp1 : p ≤ 1 / 2)
    (hlam₀ : 0 < lam₀)
    (hD_tilde : D_tilde ∈
      Set.Icc (Real.log (1 + Real.exp (-lam₀))) (lam₀ * p + Real.log (1 + Real.exp (-lam₀)))) :
    rlldf (bernoulliPMF p) (binaryHammingChannel lam₀) (ENNReal.ofReal D_tilde) =
      ENNReal.ofReal (Real.binEntropy p -
        Real.binEntropy ((D_tilde - Real.log (1 + Real.exp (-lam₀))) / lam₀)) := by
  set D : ℝ := (D_tilde - Real.log (1 + Real.exp (-lam₀))) / lam₀
  have hD0 : 0 ≤ D := div_nonneg (sub_nonneg.2 hD_tilde.1) hlam₀.le
  have hDp : D ≤ p := (div_le_iff₀ hlam₀).2 (by linarith [hD_tilde.2])
  have hfeas : (rdFeasibleChannels (bernoulliPMF p) (hammingDistortion Bool) D).Nonempty :=
    ⟨binarySymmetricChannel D hD0 (hDp.trans (hp1.trans (by norm_num))), by
      rw [mem_rdFeasibleChannels_iff, expectedDistortion_binarySymmetricChannel_hamming]⟩
  let tilt : Bool → ℝ := fun _ ↦ (1 + Real.exp (-lam₀))⁻¹
  have hsum_tilt : ∑ x : Bool, (bernoulliPMF p x).toReal * Real.log (tilt x) =
      -Real.log (1 + Real.exp (-lam₀)) := by
    simp_rw [tilt, Real.log_inv, mul_neg, Finset.sum_neg_distrib, ← Finset.sum_mul,
      (bernoulliPMF p).sum_toReal_eq_one, one_mul]
  have hD_eq : lam₀ * D - ∑ x : Bool, (bernoulliPMF p x).toReal * Real.log (tilt x) =
      D_tilde := by rw [hsum_tilt]; dsimp [D]; field_simp [hlam₀.ne']; ring
  rw [← hD_eq, rlldf_eq_ofReal_rateDistortion_of_tilt (bernoulliPMF p)
    (hammingDistortion_nonneg Bool) hlam₀ (fun _ ↦ inv_pos.2 (by positivity))
    (toReal_binaryHammingChannel_apply lam₀) hfeas,
    binaryHamming_rateDistortion hD0 hDp hp1]

end BinaryHammingExample

/-! ### Example 2 (`ex:a2`): Gaussian Source with Squared Error Distortion -/

section GaussianSquaredErrorExample

/-- Characteristic function quotient and additive Gaussian convolution coupling for variance
$\sigma^2 > (2\lambda)^{-1}$. -/
theorem gaussian_charFun_quotient_coupling {σ lam : ℝ} (hσ : 0 < σ)
    (hlam : 1 / (2 * σ ^ 2) < lam) :
    let vX : ℝ≥0 := (σ ^ 2).toNNReal
    let vZ : ℝ≥0 := (2 * lam)⁻¹.toNNReal
    let vY : ℝ≥0 := (σ ^ 2 - (2 * lam)⁻¹).toNNReal
    (∀ y x : ℝ,
        gaussianPDFReal y vZ x = Real.sqrt (lam / Real.pi) * Real.exp (-lam * (x - y) ^ 2)) ∧
      (∀ t : ℝ, charFun (gaussianReal 0 vY) t =
        charFun (gaussianReal 0 vX) t / charFun (gaussianReal 0 vZ) t) ∧
      ((gaussianReal 0 vY) ∗ (gaussianReal 0 vZ) = gaussianReal 0 vX) ∧
      ((gaussianReal 0 vY).bind (fun y ↦ gaussianReal y vZ) = gaussianReal 0 vX) := by
  intro vX vZ vY
  have hlam_pos : 0 < lam := lt_trans (by positivity) hlam
  have hinv_lt : (2 * lam)⁻¹ < σ ^ 2 := by
    rw [inv_eq_one_div, div_lt_iff₀ (by positivity)]
    linarith [(div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * σ ^ 2)).1 hlam]
  have hvX_coe : (vX : ℝ) = σ ^ 2 := Real.coe_toNNReal _ (sq_nonneg σ)
  have hvZ_coe : (vZ : ℝ) = (2 * lam)⁻¹ := Real.coe_toNNReal _ (by positivity)
  have hvY_coe : (vY : ℝ) = σ ^ 2 - (2 * lam)⁻¹ := Real.coe_toNNReal _ (sub_nonneg.2 hinv_lt.le)
  have hv_add : vY + vZ = vX := NNReal.coe_injective (by simp [hvX_coe, hvY_coe, hvZ_coe])
  refine ⟨fun y x ↦ ?_, fun t ↦ ?_, ?_, ?_⟩
  · rw [gaussianPDFReal_def, hvZ_coe]
    refine congr_arg₂ (· * ·) ?_ (congr_arg Real.exp ?_)
    · rw [← Real.sqrt_inv]; congr 1; field_simp [hlam_pos.ne', Real.pi_pos.ne']
    · field_simp [hlam_pos.ne']
  · rw [charFun_gaussianReal, charFun_gaussianReal, charFun_gaussianReal, ← Complex.exp_sub]
    congr 1; simp only [Complex.ofReal_zero, mul_zero, hvX_coe, hvY_coe, hvZ_coe]; push_cast; ring
  · rw [gaussianReal_conv_gaussianReal, zero_add, hv_add]
  · have hconv : (gaussianReal 0 vY).bind (fun y ↦ gaussianReal y vZ) =
        (gaussianReal 0 vY) ∗ (gaussianReal 0 vZ) := by
      refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
      rw [Measure.lintegral_bind ?_ hf.aemeasurable, Measure.lintegral_conv hf]
      · refine lintegral_congr fun y ↦ ?_
        rw [← zero_add y, ← gaussianReal_map_const_add y, lintegral_map hf (by fun_prop)]
        simp only [add_zero, add_comm]
      · exact (measurable_gaussianReal.comp (measurable_id.prodMk measurable_const)).aemeasurable
    rw [hconv, gaussianReal_conv_gaussianReal, zero_add, hv_add]

private lemma integral_sq_gaussianReal_zero (σ : ℝ) :
    ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 (σ ^ 2).toNNReal) = σ ^ 2 := by
  have h := integral_sub_sq_eq_variance_add_sq
    (memLp_id_gaussianReal (μ := 0) (v := (σ ^ 2).toNNReal) 2) 0
  simpa [Real.coe_toNNReal _ (sq_nonneg σ)] using h

private lemma gaussian_sqErr_converse {σ D : ℝ} (hσ : 0 < σ) (hD0 : 0 < D)
    {κ : ProbabilityTheory.Kernel ℝ ℝ}
    (hκ : κ ∈ kernelRdFeasibleReal (gaussianReal 0 (σ ^ 2).toNNReal) (fun x y ↦ (x - y) ^ 2) D) :
    ENNReal.ofReal ((1 / 2 : ℝ) * Real.log (σ ^ 2 / D)) ≤
      InformationTheory.mutualInfo ((gaussianReal 0 (σ ^ 2).toNNReal) ⊗ₘ κ) := by
  set vX : ℝ≥0 := (σ ^ 2).toNNReal; set μ : Measure ℝ := gaussianReal 0 vX
  have hvX_coe : (vX : ℝ) = σ ^ 2 := Real.coe_toNNReal _ (sq_nonneg σ)
  have hvX_ne : vX ≠ 0 := by rw [← NNReal.coe_ne_zero, hvX_coe]; positivity
  rw [mem_kernelRdFeasibleReal_iff] at hκ; rcases hκ with ⟨hmarkov, hdist_int, hdist_le⟩
  set Q : Measure ℝ := κ ∘ₘ μ
  have hfst : (μ ⊗ₘ κ).map Prod.fst = μ := Measure.fst_compProd μ κ
  rw [InformationTheory.mutualInfo_def, Measure.fst_compProd, Measure.snd_compProd]
  let f : ℝ × ℝ → ℝ := fun z ↦ z.1 ^ 2 / (2 * σ ^ 2) - (z.1 - z.2) ^ 2 / (2 * D)
  have hf1_int : Integrable (fun z : ℝ × ℝ ↦ z.1 ^ 2 / (2 * σ ^ 2)) (μ ⊗ₘ κ) := by
    have hx2 : Integrable (fun x : ℝ ↦ x ^ 2 / (2 * σ ^ 2)) ((μ ⊗ₘ κ).map Prod.fst) := by
      rw [hfst]; exact ((memLp_id_gaussianReal 2).integrable_sq).div_const _
    exact (integrable_map_measure hx2.aestronglyMeasurable measurable_fst.aemeasurable).mp hx2
  have hf_int : Integrable f (μ ⊗ₘ κ) := hf1_int.sub (hdist_int.div_const _)
  have hf_val : (0 : ℝ) ≤ ∫ z, f z ∂(μ ⊗ₘ κ) := by
    have h1 : ∫ z : ℝ × ℝ, z.1 ^ 2 / (2 * σ ^ 2) ∂(μ ⊗ₘ κ) = 1 / 2 := by
      rw [← integral_map measurable_fst.aemeasurable
          (by continuity : Continuous fun x : ℝ ↦ x ^ 2 / (2 * σ ^ 2)).aestronglyMeasurable,
        hfst, integral_div, integral_sq_gaussianReal_zero σ]; field_simp [hσ.ne']
    have h2 : ∫ z : ℝ × ℝ, (z.1 - z.2) ^ 2 / (2 * D) ∂(μ ⊗ₘ κ) ≤ 1 / 2 := by
      rw [integral_div]; calc (∫ z : ℝ × ℝ, (z.1 - z.2) ^ 2 ∂(μ ⊗ₘ κ)) / (2 * D) ≤ D / (2 * D) :=
          div_le_div_of_nonneg_right hdist_le (by positivity)
        _ = 1 / 2 := by field_simp [hD0.ne']
    rw [integral_sub hf1_int (hdist_int.div_const _), h1]; linarith
  let g : ℝ × ℝ → ℝ := fun z ↦ Real.exp (f z)
  have hg_slice (y : ℝ) :
      ∫⁻ x : ℝ, ENNReal.ofReal (g (x, y)) ∂μ = ENNReal.ofReal (Real.sqrt (D / σ ^ 2)) := by
    have hdens : μ = volume.withDensity (gaussianPDF 0 vX) := gaussianReal_of_var_ne_zero 0 hvX_ne
    rw [hdens, lintegral_withDensity_eq_lintegral_mul₀
      (measurable_gaussianPDF 0 vX).aemeasurable (by fun_prop)]
    have hpt (x : ℝ) : (gaussianPDF 0 vX * fun x ↦ ENNReal.ofReal (g (x, y))) x =
        ENNReal.ofReal ((Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ *
          Real.exp (-(1 / (2 * D)) * (x - y) ^ 2)) := by
      dsimp only [Pi.mul_apply]
      rw [gaussianPDF_def, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 vX x)]
      congr 1; rw [gaussianPDFReal_def, hvX_coe]; dsimp [g, f]; rw [mul_assoc, ← Real.exp_add]
      congr 2; have hσ2 : σ ^ 2 ≠ 0 := by positivity
      have hD' : D ≠ 0 := hD0.ne'; field_simp [hσ2, hD']; ring
    have hint_y : Integrable (fun x : ℝ ↦ (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ *
        Real.exp (-(1 / (2 * D)) * (x - y) ^ 2)) volume :=
      ((integrable_exp_neg_mul_sq
        (by positivity : (0 : ℝ) < 1 / (2 * D))).comp_sub_right y).const_mul _
    rw [lintegral_congr hpt,
      ← ofReal_integral_eq_lintegral_ofReal hint_y (ae_of_all _ fun _ ↦ by positivity)]
    congr 1
    rw [integral_const_mul, integral_sub_right_eq_self
      (fun x ↦ Real.exp (-(1 / (2 * D)) * x ^ 2)) y, integral_gaussian,
      ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
    congr 1; field_simp [hσ.ne', Real.pi_pos.ne']
  have hQ : Q univ = 1 := by
    dsimp [Q]; rw [Measure.bind_apply .univ (Kernel.measurable _).aemeasurable]; simp
  have hlint_prod : ∫⁻ z : ℝ × ℝ, ENNReal.ofReal (g z) ∂(μ.prod Q) =
      ENNReal.ofReal (Real.sqrt (D / σ ^ 2)) := by
    rw [MeasureTheory.lintegral_prod_symm _ (by fun_prop),
      lintegral_congr hg_slice, lintegral_const, hQ, mul_one]
  have hg_int : Integrable g (μ.prod Q) := by
    refine ⟨(by fun_prop : Continuous g).measurable.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, show (fun z : ℝ × ℝ ↦ ‖g z‖ₑ) = fun z ↦ ENNReal.ofReal (g z)
        from funext fun z ↦ by rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (Real.exp_pos _)],
      hlint_prod]
    exact ENNReal.ofReal_lt_top
  have hg_val : ∫ z : ℝ × ℝ, g z ∂(μ.prod Q) = Real.sqrt (D / σ ^ 2) := by
    have hof := ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ fun z ↦ (Real.exp_pos _).le)
    rw [hlint_prod] at hof
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun z ↦ (Real.exp_pos _).le)
      (Real.sqrt_nonneg _)).1 hof
  have hgoal_le : (1 / 2 : ℝ) * Real.log (σ ^ 2 / D) ≤
      ∫ z, f z ∂(μ ⊗ₘ κ) - Real.log (∫ z, g z ∂(μ.prod Q)) := by
    rw [hg_val, Real.sqrt_eq_rpow, Real.log_rpow (div_pos hD0 (sq_pos_of_pos hσ)),
      Real.log_div hD0.ne' (sq_pos_of_pos hσ).ne', Real.log_div (sq_pos_of_pos hσ).ne' hD0.ne']
    linarith
  exact (ENNReal.ofReal_le_ofReal hgoal_le).trans
    (TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv hf_int hg_int)

private lemma gaussian_sqErr_achieve {σ D : ℝ} (hσ : 0 < σ) (hD0 : 0 < D) (hDσ : D ≤ σ ^ 2) :
    kernelRateDistortionReal (gaussianReal 0 (σ ^ 2).toNNReal) (fun x y ↦ (x - y) ^ 2) D ≤
      ENNReal.ofReal ((1 / 2 : ℝ) * Real.log (σ ^ 2 / D)) := by
  set vX : ℝ≥0 := (σ ^ 2).toNNReal; set μ : Measure ℝ := gaussianReal 0 vX
  have hvX_coe : (vX : ℝ) = σ ^ 2 := Real.coe_toNNReal _ (sq_nonneg σ)
  rcases hDσ.eq_or_lt with rfl | hD_lt
  · let κ : ProbabilityTheory.Kernel ℝ ℝ := Kernel.const ℝ (Measure.dirac 0)
    have hdist_int : Integrable (fun z : ℝ × ℝ ↦ (z.1 - z.2) ^ 2) (μ ⊗ₘ κ) := by
      rw [Measure.integrable_compProd_iff (by fun_prop)]
      refine ⟨ae_of_all _ fun x ↦ by dsimp [κ]; exact integrable_dirac eNorm_lt_top, ?_⟩
      have hnorm : (fun x : ℝ ↦ ∫ y : ℝ, ‖(x - y) ^ 2‖ ∂κ x) = fun x ↦ x ^ 2 := funext fun x ↦ by
        dsimp [κ]; rw [integral_dirac]; simp
      rw [hnorm]; exact (memLp_id_gaussianReal 2).integrable_sq
    have hdist_eq : ∫ z : ℝ × ℝ, (z.1 - z.2) ^ 2 ∂(μ ⊗ₘ κ) = σ ^ 2 := by
      rw [Measure.integral_compProd hdist_int]
      simp_rw [κ, Kernel.const_apply, integral_dirac, sub_zero]
      exact integral_sq_gaussianReal_zero σ
    have hfeas : κ ∈ kernelRdFeasibleReal μ (fun x y ↦ (x - y) ^ 2) (σ ^ 2) :=
      mem_kernelRdFeasibleReal_iff.2 ⟨inferInstance, hdist_int, hdist_eq.le⟩
    simpa [div_self (sq_pos_of_pos hσ).ne'] using le_antisymm
      ((kernelRateDistortionReal_le_of_mem hfeas).trans_eq
        (by rw [Measure.compProd_const, mutualInfo_prod])) zero_le
  · set α : ℝ := 1 - D / σ ^ 2
    have hα_pos : 0 < α := sub_pos.2 ((div_lt_one (sq_pos_of_pos hσ)).2 hD_lt)
    set vN : ℝ≥0 := (D * α).toNNReal; set vO : ℝ≥0 := (σ ^ 2 - D).toNNReal
    have hvN_coe : (vN : ℝ) = D * α := Real.coe_toNNReal _ (mul_nonneg hD0.le hα_pos.le)
    have hvO_coe : (vO : ℝ) = σ ^ 2 - D := Real.coe_toNNReal _ (sub_nonneg.2 hD_lt.le)
    have hvN_ne : vN ≠ 0 := by rw [← NNReal.coe_ne_zero, hvN_coe]; positivity
    have hvO_ne : vO ≠ 0 := by rw [← NNReal.coe_ne_zero, hvO_coe]; linarith
    let κ : ProbabilityTheory.Kernel ℝ ℝ :=
      { toFun := fun x ↦ gaussianReal (α * x) vN
        measurable' := measurable_gaussianReal.comp
          ((measurable_const.mul measurable_id).prodMk measurable_const) }
    have hmarkov : IsMarkovKernel κ :=
      ⟨fun x ↦ inferInstanceAs (IsProbabilityMeasure (gaussianReal (α * x) vN))⟩
    have hout : κ ∘ₘ μ = gaussianReal 0 vO := by
      have hconv : κ ∘ₘ μ = (μ.map (α * ·)) ∗ (gaussianReal 0 vN) := by
        refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
        have hmeas_int : Measurable fun u : ℝ ↦ ∫⁻ z : ℝ, f (u + z) ∂(gaussianReal 0 vN) :=
          (hf.comp measurable_add).lintegral_prod_right'
        rw [Measure.lintegral_bind ?_ hf.aemeasurable, Measure.lintegral_conv hf,
          lintegral_map hmeas_int (by fun_prop)]
        · refine lintegral_congr fun x ↦ ?_
          have hkx : κ x = gaussianReal (α * x) vN := rfl
          rw [hkx, ← zero_add (α * x), ← gaussianReal_map_const_add (α * x),
            lintegral_map hf (by fun_prop)]
          simp only [zero_add]
        · exact (measurable_gaussianReal.comp
            ((measurable_const.mul measurable_id).prodMk measurable_const)).aemeasurable
      rw [hconv, show μ = gaussianReal 0 vX from rfl, gaussianReal_map_const_mul α,
        gaussianReal_conv_gaussianReal, mul_zero, zero_add]
      congr 1; ext; simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mk, hvX_coe, hvN_coe,
        hvO_coe]; dsimp [α]; field_simp [hσ.ne']; ring
    have hdist_int : Integrable (fun z : ℝ × ℝ ↦ (z.1 - z.2) ^ 2) (μ ⊗ₘ κ) := by
      have hfst : (μ ⊗ₘ κ).map Prod.fst = μ := Measure.fst_compProd μ κ
      have hx2 : Integrable (fun x : ℝ ↦ x ^ 2) ((μ ⊗ₘ κ).map Prod.fst) := by
        rw [hfst]; exact (memLp_id_gaussianReal 2).integrable_sq
      have hz1 : Integrable (fun z : ℝ × ℝ ↦ z.1 ^ 2) (μ ⊗ₘ κ) :=
        (integrable_map_measure hx2.aestronglyMeasurable measurable_fst.aemeasurable).mp hx2
      have hz2 : Integrable (fun z : ℝ × ℝ ↦ z.2 ^ 2) (μ ⊗ₘ κ) :=
        (Measure.integrable_compProd_snd_iff (κ := κ) (μ := μ)
          (f := fun y : ℝ ↦ y ^ 2) (by fun_prop)).2 (hout ▸ (memLp_id_gaussianReal 2).integrable_sq)
      refine ((hz1.const_mul 2).add (hz2.const_mul 2)).mono' (by fun_prop) (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; dsimp only [Pi.add_apply]
      nlinarith [sq_nonneg (z.1 + z.2)]
    have hdist_eq : ∫ z : ℝ × ℝ, (z.1 - z.2) ^ 2 ∂(μ ⊗ₘ κ) = D := by
      rw [Measure.integral_compProd hdist_int]
      have hslice (x : ℝ) : ∫ y : ℝ, (x - y) ^ 2 ∂(κ x) = D * α + (1 - α) ^ 2 * x ^ 2 := by
        rw [show (fun y : ℝ ↦ (x - y) ^ 2) = fun y ↦ (y - x) ^ 2 from funext fun y ↦ by ring]
        change ∫ y : ℝ, (y - x) ^ 2 ∂(gaussianReal (α * x) vN) = _
        rw [integral_sub_sq_eq_variance_add_sq (memLp_id_gaussianReal 2) x,
          variance_id_gaussianReal, integral_id_gaussianReal, hvN_coe]; ring
      simp_rw [hslice]
      rw [integral_add (f := fun _ ↦ D * α) (g := fun x ↦ (1 - α) ^ 2 * x ^ 2)
          (integrable_const _) (((memLp_id_gaussianReal 2).integrable_sq).const_mul _),
        integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul,
        integral_sq_gaussianReal_zero σ]; dsimp [α]; field_simp [hσ.ne']; ring
    have hfeas : κ ∈ kernelRdFeasibleReal μ (fun x y ↦ (x - y) ^ 2) D :=
      mem_kernelRdFeasibleReal_iff.2 ⟨hmarkov, hdist_int, hdist_eq.le⟩
    have hmi : InformationTheory.mutualInfo (μ ⊗ₘ κ) =
        ENNReal.ofReal ((1 / 2 : ℝ) * Real.log (σ ^ 2 / D)) := by
      rw [InformationTheory.mutualInfo_def, Measure.fst_compProd, Measure.snd_compProd, hout,
        ← Measure.compProd_const, TauCeti.klDiv_compProd_right]
      have hkl (x : ℝ) : klDiv (κ x) (Kernel.const ℝ (gaussianReal 0 vO) x) =
          ENNReal.ofReal (2⁻¹ * (Real.log (σ ^ 2 / D) + (D + α * x ^ 2) / σ ^ 2 - 1)) := by
        rw [Kernel.const_apply]; change klDiv (gaussianReal (α * x) vN) (gaussianReal 0 vO) = _
        rw [klDiv_gaussianReal (α * x) 0 hvN_ne hvO_ne, hvN_coe, hvO_coe]
        congr 2
        have hvo_vn : (σ ^ 2 - D) / (D * α) = σ ^ 2 / D := by
          dsimp [α]; field_simp [hσ.ne', hD0.ne']
        have hnum : (D * α + (α * x - 0) ^ 2) / (σ ^ 2 - D) = (D + α * x ^ 2) / σ ^ 2 := by
          have hσD : σ ^ 2 - D = σ ^ 2 * α := by dsimp [α]; field_simp [hσ.ne']
          rw [sub_zero, mul_pow, hσD]; field_simp [hσ.ne', hα_pos.ne']
        rw [hvo_vn, hnum]
      simp_rw [hkl]
      have hg_nn (x : ℝ) :
          0 ≤ 2⁻¹ * (Real.log (σ ^ 2 / D) + (D + α * x ^ 2) / σ ^ 2 - 1) := by
        have hlog_sub := Real.log_le_sub_one_of_pos (div_pos hD0 (sq_pos_of_pos hσ))
        have hlog_neg : Real.log (D / σ ^ 2) = -Real.log (σ ^ 2 / D) := by
          rw [Real.log_div hD0.ne' (sq_pos_of_pos hσ).ne',
            Real.log_div (sq_pos_of_pos hσ).ne' hD0.ne']; ring
        rw [hlog_neg] at hlog_sub
        have hsq : 0 ≤ α * x ^ 2 / σ ^ 2 := by positivity
        have hsplit : (D + α * x ^ 2) / σ ^ 2 = D / σ ^ 2 + α * x ^ 2 / σ ^ 2 := by ring
        linarith
      let g : ℝ → ℝ := fun x ↦ 2⁻¹ * (Real.log (σ ^ 2 / D) + (D + α * x ^ 2) / σ ^ 2 - 1)
      have hg_rew : g = fun x : ℝ ↦
          2⁻¹ * (Real.log (σ ^ 2 / D) + D / σ ^ 2 - 1) + (2⁻¹ * α / σ ^ 2) * x ^ 2 := by
        ext x; dsimp [g]; ring
      have hg_int : Integrable g μ := by
        rw [hg_rew]
        exact (integrable_const _).add (((memLp_id_gaussianReal 2).integrable_sq).const_mul _)
      rw [← ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ hg_nn)]
      congr 1
      rw [hg_rew, integral_add (f := fun _ ↦ _) (g := fun x ↦ _ * x ^ 2)
          (integrable_const _) (((memLp_id_gaussianReal 2).integrable_sq).const_mul _),
        integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul,
        integral_sq_gaussianReal_zero σ]; dsimp [α]; field_simp [hσ.ne']; ring
    exact (kernelRateDistortionReal_le_of_mem hfeas).trans_eq hmi

/-- Squared-error rate-distortion formula for a zero-mean Gaussian source $\mathcal{N}(0, \sigma^2)$
at distortion $0 < D \le \sigma^2$. -/
theorem gaussian_sqErr_rateDistortion {σ D : ℝ} (hσ : 0 < σ) (hD0 : 0 < D) (hDσ : D ≤ σ ^ 2) :
    kernelRateDistortionReal (gaussianReal 0 (σ ^ 2).toNNReal) (fun x y ↦ (x - y) ^ 2) D =
      ENNReal.ofReal ((1 / 2 : ℝ) * Real.log (σ ^ 2 / D)) :=
  le_antisymm (gaussian_sqErr_achieve hσ hD0 hDσ)
    (le_kernelRateDistortionReal fun _ hκ ↦ gaussian_sqErr_converse hσ hD0 hκ)

/-- Log-likelihood rate-distortion formula for a Gaussian source $\mathcal{N}(0, \sigma^2)$ under a
Gaussian backward likelihood kernel with parameter $\lambda_0 > (2\sigma^2)^{-1}$. -/
theorem gaussian_sqErr_rlldf_translation {σ lam₀ D_tilde : ℝ} (hσ : 0 < σ)
    (hlam₀ : 1 / (2 * σ ^ 2) < lam₀)
    (hD_lo : Real.log (Real.sqrt (Real.pi / lam₀)) < D_tilde)
    (hD_hi : D_tilde ≤ σ ^ 2 * lam₀ + Real.log (Real.sqrt (Real.pi / lam₀))) :
    kernelRateDistortionReal (gaussianReal 0 (σ ^ 2).toNNReal)
        (fun x u ↦ -Real.log (Real.sqrt (lam₀ / Real.pi) * Real.exp (-lam₀ * (x - u) ^ 2)))
        D_tilde =
      ENNReal.ofReal ((1 / 2 : ℝ) *
        Real.log (σ ^ 2 * lam₀ / (D_tilde + Real.log (Real.sqrt (lam₀ / Real.pi))))) := by
  have hlam_pos : 0 < lam₀ := lt_trans (by positivity) hlam₀
  have hlog_neg : Real.log (Real.sqrt (Real.pi / lam₀)) =
      -Real.log (Real.sqrt (lam₀ / Real.pi)) := by rw [← inv_div, Real.sqrt_inv, Real.log_inv]
  set D : ℝ := (D_tilde + Real.log (Real.sqrt (lam₀ / Real.pi))) / lam₀
  have hD_pos : 0 < D := by dsimp [D]; rw [hlog_neg] at hD_lo; exact div_pos (by linarith) hlam_pos
  have hD_le : D ≤ σ ^ 2 := by
    dsimp [D]; rw [hlog_neg] at hD_hi; exact (div_le_iff₀ hlam_pos).2 (by linarith)
  have hdist_eq :
      (fun x u ↦ -Real.log (Real.sqrt (lam₀ / Real.pi) * Real.exp (-lam₀ * (x - u) ^ 2))) =
        fun x u ↦ lam₀ * (x - u) ^ 2 - Real.log (Real.sqrt (lam₀ / Real.pi)) := funext fun x ↦
    funext fun u ↦ by
      rw [Real.log_mul (Real.sqrt_pos.2 (div_pos hlam_pos Real.pi_pos)).ne' (Real.exp_pos _).ne',
        Real.log_exp]; ring
  have hD_tilde_eq : D_tilde = lam₀ * D -
      ∫ _ : ℝ, Real.log (Real.sqrt (lam₀ / Real.pi)) ∂(gaussianReal 0 (σ ^ 2).toNNReal) := by
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
    dsimp [D]; field_simp [hlam_pos.ne']; ring
  rw [hdist_eq]; nth_rw 1 [hD_tilde_eq]
  rw [kernelRateDistortionReal_tilt_eq (gaussianReal 0 (σ ^ 2).toNNReal) (fun x u ↦ (x - u) ^ 2)
      hlam_pos (integrable_const _) D, gaussian_sqErr_rateDistortion hσ hD_pos hD_le]
  congr 2; dsimp [D]; rw [div_div_eq_mul_div, mul_comm (σ ^ 2)]

end GaussianSquaredErrorExample

end Papers.arxiv_2601_16461
