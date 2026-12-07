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

public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import PaperLib.Probability.StatisticalMechanics.LocalSpecification
public import Mathlib.Probability.HasCondDistrib

import PaperLib.SetTheory.Ordinal.CocountableMeasure
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Black-Box Post-Selection Setup, Joint Measurability, and Regular Conditional Law Leakage

Formalizes the foundational post-selection coverage framework from Section 2, the
product-measurability criteria from Section 3 (lines 142–153), and a counterexample showing that
the mutual-information leakage inequality Eq. (3) in Section 2 requires a countably generated data
space (or countable selection space) rather than only a standard Borel selection space, for
Sayantan Banerjee, *A Leakage Bound for Confidence Sets after Black-Box Selection* (`paper.tex`,
`arXiv:2604.26706v1`).

## Main declarations

* Setup events, fixed-target noncoverage, and total-variation leakage (Section 2):
  `Papers.arxiv_2604_26706.noncoverageProdSet`, `Papers.arxiv_2604_26706.noncoverageEvent`,
  `Papers.arxiv_2604_26706.HasFixedNoncoverage`, `Papers.arxiv_2604_26706.selectedNoncoverageProb`,
  `Papers.arxiv_2604_26706.tvLeakage`, `Papers.arxiv_2604_26706.tvLeakageENNReal`,
  `Papers.arxiv_2604_26706.tvLeakage_eq_zero_of_const`,
  `Papers.arxiv_2604_26706.tvLeakageENNReal_eq_zero_of_const`,
  `Papers.arxiv_2604_26706.tvLeakage_le_one`,
  `Papers.arxiv_2604_26706.tvLeakageENNReal_le_one`,
  `Papers.arxiv_2604_26706.toReal_tvLeakageENNReal`,
  `Papers.arxiv_2604_26706.selectedNoncoverageProb_eq_lintegral_condDistrib`,
  `Papers.arxiv_2604_26706.selectedNoncoverageProb_eq_integral_hasCondDistrib`.
* Joint product measurability (Section 3, lines 142–153):
  `Papers.arxiv_2604_26706.measurableSet_noncoverageProdSet_interval`,
  `Papers.arxiv_2604_26706.measurableSet_noncoverageProdSet_of_countable`.
* Counterexample to Eq. (3) without countably generated data:
  `Papers.arxiv_2604_26706.exists_standardBorel_sel_tvLeakage_gt_sqrt_mutualInfoRV`.

## Source correspondence

* Section 2, Eq. (1), and Eq. (2) in `paper.tex`:
  `Papers.arxiv_2604_26706.noncoverageProdSet`, `Papers.arxiv_2604_26706.noncoverageEvent`,
  `Papers.arxiv_2604_26706.HasFixedNoncoverage`, `Papers.arxiv_2604_26706.selectedNoncoverageProb`,
  `Papers.arxiv_2604_26706.tvLeakage`, `Papers.arxiv_2604_26706.tvLeakageENNReal`,
  `Papers.arxiv_2604_26706.tvLeakage_eq_zero_of_const`,
  `Papers.arxiv_2604_26706.tvLeakageENNReal_eq_zero_of_const`,
  `Papers.arxiv_2604_26706.selectedNoncoverageProb_eq_lintegral_condDistrib`,
  `Papers.arxiv_2604_26706.selectedNoncoverageProb_eq_integral_hasCondDistrib`.
* Section 3 (lines 142–153) in `paper.tex`:
  `Papers.arxiv_2604_26706.measurableSet_noncoverageProdSet_interval`,
  `Papers.arxiv_2604_26706.measurableSet_noncoverageProdSet_of_countable`.

## Formalization notes

* Line 115 and Eq. (3) (lines 127–133) in Section 2 of `paper.tex` (`arXiv:2604.26706v1`) assert
  $\Lambda_{\mathrm{TV}}(P) = 0$ under $S^\star \perp D$ and $\Lambda_{\mathrm{TV}}(P) \le
  \{I_P(S^\star; D) / 2\}^{1/2}$ for any regular conditional law $\mathcal{L}_P(D \mid S^\star)$
  without assuming that the data space $\mathcal{D}$ is countably generated (or that $\mathcal{S}$
  is countable). Even when $\mathcal{S} = \mathbb{R}$ is standard Borel (as assumed in Section 3,
  line 142), equipping $\mathcal{D} = \mathbb{R}$ with `MeasurableSpace.countableCocountable ℝ`
  and Dieudonné's cocountable probability measure `MeasureTheory.cocountableMeasure ℝ`, $P =
  N(0, 1) \otimes \mu_{\mathrm{cc}}$, and $K(s) = \delta_s$ yields a Markov kernel satisfying
  `HasCondDistrib Prod.snd Prod.fst K P` with $I_P(S^\star; D) = 0$ and $\Lambda_{\mathrm{TV}}(K)
  = 1$, verified unconditionally in
  `Papers.arxiv_2604_26706.exists_standardBorel_sel_tvLeakage_gt_sqrt_mutualInfoRV`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open scoped ENNReal

namespace Papers.arxiv_2604_26706

/-! ### Post-selection noncoverage events and total-variation leakage -/

section Events

variable {𝒮 𝒟 Θ Ω : Type*}

/-- The joint noncoverage subset $\{(s, d) \in \mathcal{S} \times \mathcal{D} :
\theta_s \notin C_s(d)\}$ associated with a target map $\theta$ and confidence set family $C$. -/
def noncoverageProdSet (θ : 𝒮 → Θ) (C : 𝒮 → 𝒟 → Set Θ) : Set (𝒮 × 𝒟) :=
  {p | θ p.1 ∉ C p.1 p.2}

/-- Definitional unfolding of `noncoverageProdSet`. -/
theorem noncoverageProdSet_def (θ : 𝒮 → Θ) (C : 𝒮 → 𝒟 → Set Θ) :
    noncoverageProdSet θ C = {p | θ p.1 ∉ C p.1 p.2} := rfl

/-- Membership characterization for `noncoverageProdSet θ C`. -/
@[simp, grind =]
theorem mem_noncoverageProdSet {θ : 𝒮 → Θ} {C : 𝒮 → 𝒟 → Set Θ} {p : 𝒮 × 𝒟} :
    p ∈ noncoverageProdSet θ C ↔ θ p.1 ∉ C p.1 p.2 := Iff.rfl

/-- Fiber of `noncoverageProdSet θ C` over a fixed selection index $s \in \mathcal{S}$. -/
@[grind =]
theorem preimage_mk_noncoverageProdSet (θ : 𝒮 → Θ) (C : 𝒮 → 𝒟 → Set Θ) (s : 𝒮) :
    Prod.mk s ⁻¹' noncoverageProdSet θ C = {d | θ s ∉ C s d} := rfl

/-- The selected-target noncoverage event
$\{\omega \in \Omega : \theta_{S^\star(\omega)} \notin C_{S^\star(\omega)}(D(\omega))\}$. -/
def noncoverageEvent (θ : 𝒮 → Θ) (C : 𝒮 → 𝒟 → Set Θ) (Sstar : Ω → 𝒮) (D : Ω → 𝒟) : Set Ω :=
  {ω | θ (Sstar ω) ∉ C (Sstar ω) (D ω)}

/-- Definitional unfolding of `noncoverageEvent`. -/
theorem noncoverageEvent_def (θ : 𝒮 → Θ) (C : 𝒮 → 𝒟 → Set Θ) (Sstar : Ω → 𝒮) (D : Ω → 𝒟) :
    noncoverageEvent θ C Sstar D = {ω | θ (Sstar ω) ∉ C (Sstar ω) (D ω)} := rfl

/-- Membership characterization for `noncoverageEvent θ C Sstar D`. -/
@[simp, grind =]
theorem mem_noncoverageEvent {θ : 𝒮 → Θ} {C : 𝒮 → 𝒟 → Set Θ} {Sstar : Ω → 𝒮} {D : Ω → 𝒟}
    {ω : Ω} :
    ω ∈ noncoverageEvent θ C Sstar D ↔ θ (Sstar ω) ∉ C (Sstar ω) (D ω) := Iff.rfl

/-- Realization of `noncoverageEvent` as the preimage of `noncoverageProdSet` under
$\omega \mapsto (S^\star(\omega), D(\omega))$. -/
theorem noncoverageEvent_eq_preimage (θ : 𝒮 → Θ) (C : 𝒮 → 𝒟 → Set Θ)
    (Sstar : Ω → 𝒮) (D : Ω → 𝒟) :
    noncoverageEvent θ C Sstar D = (fun ω ↦ (Sstar ω, D ω)) ⁻¹' noncoverageProdSet θ C := rfl

end Events

section ProbSetup

variable {𝒮 𝒟 Θ Ω : Type*} [MeasurableSpace Ω]

/-- Pointwise fixed-target noncoverage requirement: for every $s \in \mathcal{S}$,
$P(\theta_s \notin C_s(D)) \le \alpha$. -/
def HasFixedNoncoverage (θ : 𝒮 → Θ) (C : 𝒮 → 𝒟 → Set Θ) (D : Ω → 𝒟) (P : Measure Ω)
    (α : ℝ) : Prop :=
  ∀ s : 𝒮, P.real {ω | θ s ∉ C s (D ω)} ≤ α

/-- Definitional unfolding of `HasFixedNoncoverage`. -/
theorem hasFixedNoncoverage_def (θ : 𝒮 → Θ) (C : 𝒮 → 𝒟 → Set Θ) (D : Ω → 𝒟) (P : Measure Ω)
    (α : ℝ) :
    HasFixedNoncoverage θ C D P α = (∀ s : 𝒮, P.real {ω | θ s ∉ C s (D ω)} ≤ α) := rfl

/-- Logical characterization of `HasFixedNoncoverage`. -/
@[simp, grind =]
theorem hasFixedNoncoverage_iff {θ : 𝒮 → Θ} {C : 𝒮 → 𝒟 → Set Θ} {D : Ω → 𝒟} {P : Measure Ω}
    {α : ℝ} :
    HasFixedNoncoverage θ C D P α ↔ ∀ s : 𝒮, P.real {ω | θ s ∉ C s (D ω)} ≤ α := Iff.rfl

/-- Pushing forward a fixed-target noncoverage bound along $D$ for any measurable fiber
$\{d : \theta_s \notin C_s(d)\}$. -/
theorem HasFixedNoncoverage.measureReal_map_le {𝒟' : Type*} [MeasurableSpace 𝒟']
    {θ : 𝒮 → Θ} {C : 𝒮 → 𝒟' → Set Θ} {D : Ω → 𝒟'} {P : Measure Ω} {α : ℝ}
    (hcov : HasFixedNoncoverage θ C D P α) (hD : AEMeasurable D P) {s : 𝒮}
    (hs : MeasurableSet {d | θ s ∉ C s d}) :
    (P.map D).real {d | θ s ∉ C s d} ≤ α := by
  rw [measureReal_def, Measure.map_apply_of_aemeasurable hD hs]
  exact hasFixedNoncoverage_iff.mp hcov s

/-- Selected-target noncoverage probability $P(\theta_{S^\star} \notin C_{S^\star}(D))$. -/
noncomputable def selectedNoncoverageProb (θ : 𝒮 → Θ) (C : 𝒮 → 𝒟 → Set Θ)
    (Sstar : Ω → 𝒮) (D : Ω → 𝒟) (P : Measure Ω) : ℝ :=
  P.real (noncoverageEvent θ C Sstar D)

/-- Definitional unfolding of `selectedNoncoverageProb`. -/
theorem selectedNoncoverageProb_def (θ : 𝒮 → Θ) (C : 𝒮 → 𝒟 → Set Θ)
    (Sstar : Ω → 𝒮) (D : Ω → 𝒟) (P : Measure Ω) :
    selectedNoncoverageProb θ C Sstar D P = P.real (noncoverageEvent θ C Sstar D) := rfl

/-- Selected-target noncoverage probability vanishes under the zero measure. -/
@[simp, grind =]
theorem selectedNoncoverageProb_zero_measure (θ : 𝒮 → Θ) (C : 𝒮 → 𝒟 → Set Θ)
    (Sstar : Ω → 𝒮) (D : Ω → 𝒟) :
    selectedNoncoverageProb θ C Sstar D (0 : Measure Ω) = 0 := by
  simp [selectedNoncoverageProb_def]

/-- Selected-target noncoverage probability is nonnegative. -/
theorem selectedNoncoverageProb_nonneg (θ : 𝒮 → Θ) (C : 𝒮 → 𝒟 → Set Θ)
    (Sstar : Ω → 𝒮) (D : Ω → 𝒟) (P : Measure Ω) :
    0 ≤ selectedNoncoverageProb θ C Sstar D P :=
  MeasureTheory.measureReal_nonneg

/-- Under a probability measure, `selectedNoncoverageProb` is at most $1$. -/
theorem selectedNoncoverageProb_le_one (θ : 𝒮 → Θ) (C : 𝒮 → 𝒟 → Set Θ)
    (Sstar : Ω → 𝒮) (D : Ω → 𝒟) (P : Measure Ω) [IsProbabilityMeasure P] :
    selectedNoncoverageProb θ C Sstar D P ≤ 1 :=
  MeasureTheory.measureReal_le_one

end ProbSetup

section Leakage

variable {𝒮 𝒟 Ω : Type*} [MeasurableSpace 𝒮] [MeasurableSpace 𝒟] [MeasurableSpace Ω]

/-- Real-valued total-variation leakage
$\int d_{\mathrm{TV}}(K(s), P_D)\, \mathrm{d}P_{S^\star}(s)$ of a conditional law kernel $K$
against the marginal laws of $S^\star$ and $D$ under $P$. -/
noncomputable def tvLeakage (K : Kernel 𝒮 𝒟) (Sstar : Ω → 𝒮) (D : Ω → 𝒟)
    (P : Measure Ω) : ℝ :=
  ∫ s, probTvDist (K s) (P.map D) ∂(P.map Sstar)

/-- Definitional unfolding of `tvLeakage`. -/
theorem tvLeakage_def (K : Kernel 𝒮 𝒟) (Sstar : Ω → 𝒮) (D : Ω → 𝒟) (P : Measure Ω) :
    tvLeakage K Sstar D P = ∫ s, probTvDist (K s) (P.map D) ∂(P.map Sstar) := rfl

/-- Extended-nonnegative total-variation leakage
$\int^- \mathrm{ENNReal.ofReal}(d_{\mathrm{TV}}(K(s), P_D))\, \mathrm{d}P_{S^\star}(s)$. -/
noncomputable def tvLeakageENNReal (K : Kernel 𝒮 𝒟) (Sstar : Ω → 𝒮) (D : Ω → 𝒟)
    (P : Measure Ω) : ℝ≥0∞ :=
  ∫⁻ s, ENNReal.ofReal (probTvDist (K s) (P.map D)) ∂(P.map Sstar)

/-- Definitional unfolding of `tvLeakageENNReal`. -/
theorem tvLeakageENNReal_def (K : Kernel 𝒮 𝒟) (Sstar : Ω → 𝒮) (D : Ω → 𝒟)
    (P : Measure Ω) :
    tvLeakageENNReal K Sstar D P =
      ∫⁻ s, ENNReal.ofReal (probTvDist (K s) (P.map D)) ∂(P.map Sstar) := rfl

/-- `tvLeakage` is nonnegative. -/
theorem tvLeakage_nonneg (K : Kernel 𝒮 𝒟) (Sstar : Ω → 𝒮) (D : Ω → 𝒟) (P : Measure Ω) :
    0 ≤ tvLeakage K Sstar D P :=
  integral_nonneg fun _ ↦ probTvDist_nonneg _ _

/-- `tvLeakage` vanishes under the zero measure. -/
@[simp, grind =]
theorem tvLeakage_zero_measure (K : Kernel 𝒮 𝒟) (Sstar : Ω → 𝒮) (D : Ω → 𝒟) :
    tvLeakage K Sstar D (0 : Measure Ω) = 0 := by
  simp [tvLeakage_def]

/-- `tvLeakageENNReal` vanishes under the zero measure. -/
@[simp, grind =]
theorem tvLeakageENNReal_zero_measure (K : Kernel 𝒮 𝒟) (Sstar : Ω → 𝒮) (D : Ω → 𝒟) :
    tvLeakageENNReal K Sstar D (0 : Measure Ω) = 0 := by
  simp [tvLeakageENNReal_def]

/-- If $K$ agrees $P_{S^\star}$-almost everywhere with the constant kernel returning the marginal
law $P_D$, then `tvLeakage K Sstar D P = 0`. -/
theorem tvLeakage_eq_zero_of_const {K : Kernel 𝒮 𝒟} {Sstar : Ω → 𝒮} {D : Ω → 𝒟}
    {P : Measure Ω} (hK : K =ᵐ[P.map Sstar] Kernel.const 𝒮 (P.map D)) :
    tvLeakage K Sstar D P = 0 := by
  rw [tvLeakage_def]
  have hzero : (fun s ↦ probTvDist (K s) (P.map D)) =ᵐ[P.map Sstar] fun _ ↦ 0 := by
    filter_upwards [hK] with s hs
    simp [hs, Kernel.const_apply]
  rw [integral_congr_ae hzero, integral_zero]

/-- If $K$ agrees $P_{S^\star}$-almost everywhere with the constant kernel returning the marginal
law $P_D$, then `tvLeakageENNReal K Sstar D P = 0`. -/
theorem tvLeakageENNReal_eq_zero_of_const {K : Kernel 𝒮 𝒟} {Sstar : Ω → 𝒮} {D : Ω → 𝒟}
    {P : Measure Ω} (hK : K =ᵐ[P.map Sstar] Kernel.const 𝒮 (P.map D)) :
    tvLeakageENNReal K Sstar D P = 0 := by
  rw [tvLeakageENNReal_def]
  have hzero :
      (fun s ↦ ENNReal.ofReal (probTvDist (K s) (P.map D))) =ᵐ[P.map Sstar] fun _ ↦ 0 := by
    filter_upwards [hK] with s hs
    simp [hs, Kernel.const_apply]
  rw [lintegral_congr_ae hzero, lintegral_zero]

/-- `tvLeakage` vanishes for the constant kernel `Kernel.const 𝒮 (P.map D)`. -/
@[simp, grind =]
theorem tvLeakage_const (Sstar : Ω → 𝒮) (D : Ω → 𝒟) (P : Measure Ω) :
    tvLeakage (Kernel.const 𝒮 (P.map D)) Sstar D P = 0 :=
  tvLeakage_eq_zero_of_const EventuallyEq.rfl

/-- `tvLeakageENNReal` vanishes for the constant kernel `Kernel.const 𝒮 (P.map D)`. -/
@[simp, grind =]
theorem tvLeakageENNReal_const (Sstar : Ω → 𝒮) (D : Ω → 𝒟) (P : Measure Ω) :
    tvLeakageENNReal (Kernel.const 𝒮 (P.map D)) Sstar D P = 0 :=
  tvLeakageENNReal_eq_zero_of_const EventuallyEq.rfl

private lemma probTvDist_kernel_map_le_one (K : Kernel 𝒮 𝒟) (D : Ω → 𝒟) (P : Measure Ω)
    [IsProbabilityMeasure P] [IsMarkovKernel K] (s : 𝒮) :
    probTvDist (K s) (P.map D) ≤ 1 := by
  have hetv : etvDist (K s) (P.map D) ≤ 2 := by
    refine etvDist_le_add.trans ?_
    have hD : (P.map D) Set.univ ≤ 1 := by
      by_cases hDm : AEMeasurable D P
      · rw [Measure.map_apply_of_aemeasurable hDm .univ, Set.preimage_univ, measure_univ]
      · rw [Measure.map_of_not_aemeasurable_of_ne_zero hDm (IsProbabilityMeasure.ne_zero P)]
        simp
    calc (K s) Set.univ + (P.map D) Set.univ
        ≤ 1 + 1 := add_le_add (by simp) hD
      _ = 2 := one_add_one_eq_two
  have htv : tvDist (K s) (P.map D) ≤ 2 := by
    rw [tvDist]
    have h := ENNReal.toReal_mono ENNReal.ofNat_ne_top hetv
    simpa using h
  rw [probTvDist_def]
  linarith

/-- Under a probability measure and Markov kernel, `tvLeakage` is at most $1$. -/
theorem tvLeakage_le_one (K : Kernel 𝒮 𝒟) (Sstar : Ω → 𝒮) (D : Ω → 𝒟) (P : Measure Ω)
    [IsProbabilityMeasure P] [IsMarkovKernel K] :
    tvLeakage K Sstar D P ≤ 1 := by
  rw [tvLeakage_def]
  by_cases hint : Integrable (fun s ↦ probTvDist (K s) (P.map D)) (P.map Sstar)
  · have hmono :
        ∫ s, probTvDist (K s) (P.map D) ∂(P.map Sstar) ≤ ∫ _, (1 : ℝ) ∂(P.map Sstar) :=
      integral_mono hint (integrable_const 1) (probTvDist_kernel_map_le_one K D P)
    refine hmono.trans ?_
    rw [integral_const, smul_eq_mul, mul_one, measureReal_def]
    by_cases hSm : AEMeasurable Sstar P
    · rw [Measure.map_apply_of_aemeasurable hSm .univ, Set.preimage_univ, measure_univ]
      simp
    · rw [Measure.map_of_not_aemeasurable_of_ne_zero hSm (IsProbabilityMeasure.ne_zero P)]
      simp
  · rw [integral_undef hint]
    exact zero_le_one

/-- Under a probability measure and Markov kernel, `tvLeakageENNReal` is at most $1$. -/
theorem tvLeakageENNReal_le_one (K : Kernel 𝒮 𝒟) (Sstar : Ω → 𝒮) (D : Ω → 𝒟) (P : Measure Ω)
    [IsProbabilityMeasure P] [IsMarkovKernel K] :
    tvLeakageENNReal K Sstar D P ≤ 1 := by
  rw [tvLeakageENNReal_def]
  calc ∫⁻ s, ENNReal.ofReal (probTvDist (K s) (P.map D)) ∂(P.map Sstar)
      ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂(P.map Sstar) :=
        lintegral_mono fun s ↦ ENNReal.ofReal_le_one.mpr (probTvDist_kernel_map_le_one K D P s)
    _ = (P.map Sstar) Set.univ := by rw [lintegral_const, one_mul]
    _ ≤ 1 := by
        by_cases hSm : AEMeasurable Sstar P
        · rw [Measure.map_apply_of_aemeasurable hSm .univ, Set.preimage_univ, measure_univ]
        · rw [Measure.map_of_not_aemeasurable_of_ne_zero hSm (IsProbabilityMeasure.ne_zero P)]
          simp

/-- Under a probability measure and Markov kernel, `tvLeakageENNReal` is finite. -/
theorem tvLeakageENNReal_ne_top (K : Kernel 𝒮 𝒟) (Sstar : Ω → 𝒮) (D : Ω → 𝒟) (P : Measure Ω)
    [IsProbabilityMeasure P] [IsMarkovKernel K] :
    tvLeakageENNReal K Sstar D P ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (tvLeakageENNReal_le_one K Sstar D P)

/-- When `s ↦ probTvDist (K s) (P.map D)` is `P.map Sstar`-almost everywhere strongly measurable
under a probability measure and Markov kernel, `(tvLeakageENNReal K Sstar D P).toReal` agrees with
`tvLeakage K Sstar D P`. -/
theorem toReal_tvLeakageENNReal (K : Kernel 𝒮 𝒟) (Sstar : Ω → 𝒮) (D : Ω → 𝒟) (P : Measure Ω)
    [IsProbabilityMeasure P] [IsMarkovKernel K]
    (hm : AEStronglyMeasurable (fun s ↦ probTvDist (K s) (P.map D)) (P.map Sstar)) :
    (tvLeakageENNReal K Sstar D P).toReal = tvLeakage K Sstar D P := by
  rw [tvLeakageENNReal_def, tvLeakage_def]
  have hint : Integrable (fun s ↦ probTvDist (K s) (P.map D)) (P.map Sstar) :=
    Integrable.of_bound hm 1 (Eventually.of_forall fun s ↦ by
      rw [Real.norm_of_nonneg (probTvDist_nonneg _ _)]
      exact probTvDist_kernel_map_le_one K D P s)
  have hnonneg : 0 ≤ᶠ[ae (P.map Sstar)] fun s ↦ probTvDist (K s) (P.map D) :=
    Eventually.of_forall fun _ ↦ probTvDist_nonneg _ _
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnonneg,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ probTvDist_nonneg _ _)]

/-- Disintegration of `ENNReal.ofReal (selectedNoncoverageProb θ C Sstar D P)` as the Lebesgue
integral of the conditional noncoverage probabilities under any regular conditional distribution
`HasCondDistrib D Sstar K P` whenever `noncoverageProdSet θ C` is product-measurable. -/
theorem selectedNoncoverageProb_eq_lintegral_condDistrib
    {Θ : Type*} {θ : 𝒮 → Θ} {C : 𝒮 → 𝒟 → Set Θ} {Sstar : Ω → 𝒮} {D : Ω → 𝒟}
    {K : Kernel 𝒮 𝒟} {P : Measure Ω} [IsFiniteMeasure P] [IsSFiniteKernel K]
    (hK : HasCondDistrib D Sstar K P)
    (hm : MeasurableSet (noncoverageProdSet θ C)) :
    ENNReal.ofReal (selectedNoncoverageProb θ C Sstar D P) =
      ∫⁻ s, K s {d | θ s ∉ C s d} ∂(P.map Sstar) := by
  rw [selectedNoncoverageProb_def, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top P _), noncoverageEvent_eq_preimage,
    ← Measure.map_apply_of_aemeasurable hK.aemeasurable hm, hK.map_eq,
    Measure.compProd_apply hm]
  rfl

/-- Disintegration of `selectedNoncoverageProb θ C Sstar D P` as the Bochner integral of the
real-valued conditional noncoverage probabilities under any regular conditional distribution
`HasCondDistrib D Sstar K P` whenever `noncoverageProdSet θ C` is product-measurable. -/
theorem selectedNoncoverageProb_eq_integral_hasCondDistrib
    {Θ : Type*} {θ : 𝒮 → Θ} {C : 𝒮 → 𝒟 → Set Θ} {Sstar : Ω → 𝒮} {D : Ω → 𝒟}
    {K : Kernel 𝒮 𝒟} {P : Measure Ω} [IsFiniteMeasure P] [IsSFiniteKernel K]
    (hK : HasCondDistrib D Sstar K P)
    (hm : MeasurableSet (noncoverageProdSet θ C)) :
    selectedNoncoverageProb θ C Sstar D P =
      ∫ s, (K s).real {d | θ s ∉ C s d} ∂(P.map Sstar) := by
  have hlin := selectedNoncoverageProb_eq_lintegral_condDistrib hK hm
  have hmeas : Measurable fun s ↦ K s {d | θ s ∉ C s d} := by
    simpa [preimage_mk_noncoverageProdSet] using Kernel.measurable_kernel_prodMk_left (κ := K) hm
  have hlt_univ : (∫⁻ s, K s Set.univ ∂(P.map Sstar)) < ∞ := by
    have hcomp : ∫⁻ s, K s Set.univ ∂(P.map Sstar) = ((P.map Sstar) ⊗ₘ K) Set.univ := by
      rw [Measure.compProd_apply .univ]
      rfl
    rw [hcomp, ← hK.map_eq, Measure.map_apply_of_aemeasurable hK.aemeasurable .univ]
    simp
  have hae_univ : ∀ᵐ s ∂(P.map Sstar), K s Set.univ < ∞ :=
    ae_lt_top (Kernel.measurable_coe K .univ) hlt_univ.ne
  have hae : ∀ᵐ s ∂(P.map Sstar), K s {d | θ s ∉ C s d} < ∞ := by
    filter_upwards [hae_univ] with s hs
    exact (measure_mono (subset_univ _)).trans_lt hs
  have htoReal := congrArg ENNReal.toReal hlin
  rw [ENNReal.toReal_ofReal (selectedNoncoverageProb_nonneg θ C Sstar D P)] at htoReal
  rw [htoReal]
  simp only [measureReal_def]
  exact (integral_toReal hmeas.aemeasurable hae).symm

end Leakage

/-! ### Joint measurability criteria for noncoverage sets -/

section JointMeasurability

/-- If $\theta : \mathcal{S} \to \mathbb{R}$ is measurable and $C_s(d) = [L(s, d), U(s, d)]$ for
jointly measurable $L, U : \mathcal{S} \times \mathcal{D} \to \mathbb{R}$, then
`noncoverageProdSet θ C` is product-measurable. -/
theorem measurableSet_noncoverageProdSet_interval
    {𝒮 𝒟 : Type*} [MeasurableSpace 𝒮] [MeasurableSpace 𝒟]
    {θ : 𝒮 → ℝ} {L U : 𝒮 → 𝒟 → ℝ} {C : 𝒮 → 𝒟 → Set ℝ}
    (hθ : Measurable θ) (hL : Measurable (Function.uncurry L))
    (hU : Measurable (Function.uncurry U)) (hC : ∀ s d, C s d = Set.Icc (L s d) (U s d)) :
    MeasurableSet (noncoverageProdSet θ C) := by
  have heq : noncoverageProdSet θ C =
      {p : 𝒮 × 𝒟 | θ p.1 < Function.uncurry L p} ∪
        {p : 𝒮 × 𝒟 | Function.uncurry U p < θ p.1} := by
    ext ⟨s, d⟩
    simp only [mem_noncoverageProdSet, hC s d, Set.mem_Icc, not_and_or, not_le,
      Set.mem_union, Set.mem_ofPred_eq, Function.uncurry_apply_pair]
  rw [heq]
  exact (measurableSet_lt (hθ.comp measurable_fst) hL).union
    (measurableSet_lt hU (hθ.comp measurable_fst))

/-- If $\mathcal{S}$ is countable with measurable singletons and each fiber
$\{d : \theta_s \notin C_s(d)\}$ is measurable in $\mathcal{D}$, then `noncoverageProdSet θ C` is
product-measurable. -/
theorem measurableSet_noncoverageProdSet_of_countable
    {𝒮 𝒟 Θ : Type*} [MeasurableSpace 𝒮] [MeasurableSpace 𝒟]
    [Countable 𝒮] [MeasurableSingletonClass 𝒮]
    {θ : 𝒮 → Θ} {C : 𝒮 → 𝒟 → Set Θ}
    (hC : ∀ s : 𝒮, MeasurableSet {d | θ s ∉ C s d}) :
    MeasurableSet (noncoverageProdSet θ C) := by
  have heq : noncoverageProdSet θ C = ⋃ s : 𝒮, ({s} ×ˢ {d | θ s ∉ C s d}) := by
    ext ⟨s, d⟩
    simp only [mem_noncoverageProdSet, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff,
      Set.mem_ofPred_eq, exists_eq_left']
  rw [heq]
  exact MeasurableSet.iUnion fun s ↦ (measurableSet_singleton s).prod (hC s)

end JointMeasurability

/-! ### Counterexample to the conditional mutual-information leakage inequality -/

section CocountableCounterexample

private lemma exists_countableCocountable_counterexample
    (𝒟 : Type) [m𝒟 : MeasurableSpace 𝒟]
    (hm𝒟 : m𝒟 = MeasurableSpace.countableCocountable 𝒟) (e : ℝ ≃ 𝒟)
    (μ : Measure 𝒟) [IsProbabilityMeasure μ]
    (hμ_cnt : ∀ s : Set 𝒟, s.Countable → μ s = 0)
    (hμ_cc : ∀ s : Set 𝒟, sᶜ.Countable → μ s = 1)
    (hμ_sgl : ∀ x : 𝒟, μ {x} = 0) :
    ∃ (𝒮 𝒟' Ω : Type) (_ : MeasurableSpace 𝒮) (_ : StandardBorelSpace 𝒮)
      (_ : MeasurableSpace 𝒟') (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (Sstar : Ω → 𝒮) (D : Ω → 𝒟') (K : Kernel 𝒮 𝒟'),
      ¬ MeasurableSpace.CountableOrCountablyGenerated 𝒮 𝒟' ∧
      Measurable Sstar ∧ Measurable D ∧ IsMarkovKernel K ∧
      HasCondDistrib D Sstar K P ∧
      mutualInfoRV Sstar D P = 0 ∧
      tvLeakage K Sstar D P = 1 ∧
      tvLeakageENNReal K Sstar D P = 1 ∧
      Real.sqrt ((mutualInfoRV Sstar D P).toReal / 2) < tvLeakage K Sstar D P := by
  have hunc : Uncountable 𝒟 := e.injective.uncountable
  have hnot_cg : ¬ MeasurableSpace.CountablyGenerated 𝒟 := by
    rw [hm𝒟]
    exact MeasurableSpace.countablyGenerated_countableCocountable_iff.not.mpr not_countable
  have hnot_cocg : ¬ MeasurableSpace.CountableOrCountablyGenerated ℝ 𝒟 := by
    rintro ⟨hcnt | hcg⟩
    · exact not_countable hcnt
    · exact hnot_cg hcg
  have he_meas : Measurable (e : ℝ → 𝒟) := by
    intro B hB
    rw [hm𝒟] at hB
    rcases MeasurableSpace.measurableSet_countableCocountable_iff.mp hB with hBc | hBcc
    · exact (hBc.preimage e.injective).measurableSet
    · have hpre : (e ⁻¹' B)ᶜ = e ⁻¹' Bᶜ := rfl
      rw [← MeasurableSet.compl_iff, hpre]
      exact (hBcc.preimage e.injective).measurableSet
  let ν : Measure ℝ := gaussianReal 0 1
  let P : Measure (ℝ × 𝒟) := ν.prod μ
  let K : Kernel ℝ 𝒟 := Kernel.deterministic e he_meas
  have hν_noAtoms : NullSingletonClass ν := nullSingletonClass_gaussianReal one_ne_zero
  have hP_fst : P.map Prod.fst = ν := by
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hP_snd : P.map Prod.snd = μ := by
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  have hdisint : (P.map Prod.fst) ⊗ₘ K = P := by
    rw [hP_fst]
    refine (Measure.prod_eq fun A B hA hB ↦ ?_).symm
    rw [Measure.compProd_apply_prod hA hB]
    have hind : ∀ s : ℝ, K s B = (e ⁻¹' B).indicator (fun _ ↦ (1 : ℝ≥0∞)) s := by
      intro s
      rw [Kernel.deterministic_apply' he_meas s hB]
      rfl
    simp_rw [hind]
    have hpre_meas : MeasurableSet (e ⁻¹' B) := he_meas hB
    rw [setLIntegral_indicator hpre_meas, setLIntegral_one]
    rw [hm𝒟] at hB
    rcases MeasurableSpace.measurableSet_countableCocountable_iff.mp hB with hBc | hBcc
    · have hpre_cnt : (e ⁻¹' B).Countable := hBc.preimage e.injective
      have hzero : ν (e ⁻¹' B ∩ A) = 0 :=
        measure_mono_null Set.inter_subset_left (hpre_cnt.measure_zero ν)
      rw [hzero, hμ_cnt B hBc, mul_zero]
    · have hcompl_cnt : (e ⁻¹' B)ᶜ.Countable := by
        have hpre : (e ⁻¹' B)ᶜ = e ⁻¹' Bᶜ := rfl
        rw [hpre]
        exact hBcc.preimage e.injective
      have hcompl_zero : ν (e ⁻¹' B)ᶜ = 0 := hcompl_cnt.measure_zero ν
      have hinter : ν (e ⁻¹' B ∩ A) = ν A := by
        rw [Set.inter_comm]
        exact measure_inter_conull (by simpa [ae_iff] using hcompl_zero)
      rw [hinter, hμ_cc B hBcc, mul_one]
  have hcond : HasCondDistrib Prod.snd Prod.fst K P := by
    refine ⟨measurable_id.aemeasurable, ?_⟩
    change P.map id = (P.map Prod.fst) ⊗ₘ K
    rw [Measure.map_id, hdisint]
  have hmi : mutualInfoRV (Prod.fst : ℝ × 𝒟 → ℝ) Prod.snd P = 0 := by
    rw [mutualInfoRV_def]
    change mutualInfo (P.map id) = 0
    rw [Measure.map_id]
    exact mutualInfo_prod ν μ
  have htv_pt : ∀ s : ℝ, probTvDist (K s) (P.map Prod.snd) = 1 := by
    intro s
    rw [hP_snd, Kernel.deterministic_apply he_meas s, probTvDist_dirac_left (e s) μ,
      measureReal_def, hμ_sgl (e s), ENNReal.toReal_zero, sub_zero]
  have hleak : tvLeakage K Prod.fst Prod.snd P = 1 := by
    rw [tvLeakage_def, hP_fst]
    simp_rw [htv_pt, integral_const, smul_eq_mul, mul_one, probReal_univ]
  have hleak_enn : tvLeakageENNReal K Prod.fst Prod.snd P = 1 := by
    rw [tvLeakageENNReal_def, hP_fst]
    simp_rw [htv_pt, ENNReal.ofReal_one, lintegral_const, one_mul, measure_univ]
  refine ⟨ℝ, 𝒟, ℝ × 𝒟, inferInstance, inferInstance, m𝒟, inferInstance, P, inferInstance,
    Prod.fst, Prod.snd, K, hnot_cocg, measurable_fst, measurable_snd, inferInstance, hcond, hmi,
    hleak, hleak_enn, ?_⟩
  rw [hmi, hleak]
  norm_num

/-- Counterexample showing that the conditional mutual-information leakage inequality fails without
assuming a countably generated data space or countable selection space, even when the selection
space is standard Borel: taking the standard Borel space `ℝ` for selection, `ℝ` equipped with
`MeasurableSpace.countableCocountable ℝ` for data, $P = N(0, 1) \otimes \mu_{\mathrm{cc}}$ using
`MeasureTheory.cocountableMeasure ℝ`, and $K(s) = \delta_s$ yields a Markov kernel satisfying
`HasCondDistrib D Sstar K P` for which $I_P(S^\star; D) = 0$ while `tvLeakage K Sstar D P = 1` and
`tvLeakageENNReal K Sstar D P = 1`. -/
theorem exists_standardBorel_sel_tvLeakage_gt_sqrt_mutualInfoRV :
    ∃ (𝒮 𝒟 Ω : Type) (_ : MeasurableSpace 𝒮) (_ : StandardBorelSpace 𝒮)
      (_ : MeasurableSpace 𝒟) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (Sstar : Ω → 𝒮) (D : Ω → 𝒟) (K : Kernel 𝒮 𝒟),
      ¬ MeasurableSpace.CountableOrCountablyGenerated 𝒮 𝒟 ∧
      Measurable Sstar ∧ Measurable D ∧ IsMarkovKernel K ∧
      HasCondDistrib D Sstar K P ∧
      mutualInfoRV Sstar D P = 0 ∧
      tvLeakage K Sstar D P = 1 ∧
      tvLeakageENNReal K Sstar D P = 1 ∧
      Real.sqrt ((mutualInfoRV Sstar D P).toReal / 2) < tvLeakage K Sstar D P :=
  @exists_countableCocountable_counterexample ℝ (MeasurableSpace.countableCocountable ℝ) rfl
    (Equiv.refl ℝ) (MeasureTheory.cocountableMeasure ℝ)
    MeasureTheory.instIsProbabilityMeasureCocountableMeasure
    (fun _ hs ↦ MeasureTheory.cocountableMeasure_apply_of_countable hs)
    (fun _ hs ↦ MeasureTheory.cocountableMeasure_apply_of_compl_countable hs)
    (fun x ↦ MeasureTheory.cocountableMeasure_apply_of_countable (Set.countable_singleton x))

end CocountableCounterexample

end Papers.arxiv_2604_26706
