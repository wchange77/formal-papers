module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shizhe He, Avanika Narayan, Ishan S. Khare,
   Scott W. Linderman, Christopher Ré, Dan Biderman, "An Information Theoretic Perspective on
   Agentic System Design", arXiv:2512.21720 (v1), https://arxiv.org/abs/2512.21720v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.Entropy.Euclidean
public import PaperLib.InformationTheory.RateDistortion.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Rate-Distortion, Bit Efficiency, Cosine Distortion, and Gaussian R-D Models

This module formalizes the rate-distortion, bit-efficiency, classification-accuracy distortion,
cosine-similarity semantic distortion, Gaussian rate-distortion inversion, differential-entropy
grounding, and offset exponential distortion decay models from He, Narayan, Khare, Linderman, Ré,
and Biderman, *"An Information Theoretic Perspective on Agentic System Design"*
(`arXiv:2512.21720v1`).

All definitions are stated directly on canonical probability, discrete-channel, inner-product, and
Euclidean differential-entropy carriers, and every theorem is proved unconditionally under standard
Lean axioms.

## Main definitions

- `Papers.arxiv_2512_21720.informationRate`: mutual-information rate $R = I / L$ normalized by
  output token length $L$.
- `Papers.arxiv_2512_21720.channelBitEfficiency`,
  `Papers.arxiv_2512_21720.channelNatEfficiency`: bit-efficiency and nat-efficiency of a
  discrete memoryless channel `W : DiscreteChannel X Z` under input distribution `p : PMF X`.
- `Papers.arxiv_2512_21720.condBitEfficiency`: query-conditioned bit efficiency
  $R = I(X; Z \mid Q) / L$ in bits per token for discrete random variables $(X, Z, Q)$.
- `Papers.arxiv_2512_21720.accuracyDistortion`, `Papers.arxiv_2512_21720.channelAccuracy`:
  classification distortion $D = 1 - \mathrm{ACC}$ and expected classification accuracy of a
  discrete channel `W : DiscreteChannel Y Y`.
- `Papers.arxiv_2512_21720.cosineDistortion`: semantic embedding cosine distortion
  $1 - \langle u, v \rangle / (\|u\| \|v\|)$ on any real inner product space.
- `Papers.arxiv_2512_21720.gaussianRateDistortion`,
  `Papers.arxiv_2512_21720.gaussianDistortionRate`: canonical Gaussian rate-distortion function
  $R(D) = \frac{1}{2} \log_2(\sigma^2 / D)$ for $D \le \sigma^2$ (and $0$ for $D > \sigma^2$) and
  its inverse distortion-rate curve $D_{\mathrm{Gaussian}}(R) = \sigma^2 2^{-2R}$.
- `Papers.arxiv_2512_21720.offsetExpDistortion`: offset exponential distortion curve
  $D(R) = C e^{-b R} + D_0$ with irreducible distortion floor $D_0$.

## Main results

- `Papers.arxiv_2512_21720.condBitEfficiency_nonneg`: nonnegativity $0 \le I(X; Z \mid Q) / L$
  of query-conditioned bit efficiency via strong subadditivity of discrete Shannon entropy.
- `Papers.arxiv_2512_21720.accuracyDistortion_channelAccuracy_eq_expectedDistortion`,
  `Papers.arxiv_2512_21720.rateDistortion_hamming_le_channelMutualInfoNat_of_le`,
  `Papers.arxiv_2512_21720.rateDistortion_hamming_div_le_channelBitEfficiency`: exact identity
  between $1 - \mathrm{ACC}$ and expected Hamming distortion, yielding the Shannon rate-distortion
  converse lower bound on channel mutual information and bit efficiency.
- `Papers.arxiv_2512_21720.cosineDistortion_nonneg`,
  `Papers.arxiv_2512_21720.cosineDistortion_le_two`,
  `Papers.arxiv_2512_21720.cosineDistortion_eq_norm_sub_sq_div_two`,
  `Papers.arxiv_2512_21720.cosineDistortion_eq_zero_iff`: sharp range $[0, 2]$, unit-sphere
  squared-distance identity $\|u - v\|^2 / 2$, scale invariance, and positive-collinearity zero
  characterization for cosine distortion.
- `Papers.arxiv_2512_21720.gaussianDistortionRate_gaussianRateDistortion`,
  `Papers.arxiv_2512_21720.gaussianRateDistortion_gaussianDistortionRate`,
  `Papers.arxiv_2512_21720.gaussianRateDistortion_eq_sub_shannonDiffEntropy`: two-sided
  inversion between $R(D)$ and $D_{\mathrm{Gaussian}}(R)$ and exact grounding as the Shannon
  differential-entropy difference of 1D isotropic Gaussian densities with variance $\sigma^2$ and
  $D$.
- `Papers.arxiv_2512_21720.strictAnti_offsetExpDistortion`,
  `Papers.arxiv_2512_21720.convexOn_offsetExpDistortion`,
  `Papers.arxiv_2512_21720.tendsto_offsetExpDistortion_atTop`,
  `Papers.arxiv_2512_21720.sInf_image_Ici_offsetExpDistortion`: strict decay, convexity, and
  asymptotic convergence to the irreducible error floor $D_0$.

## Source correspondence

- `sections/preliminaries.tex` (lines 85, 99–106): `informationRate`, `channelBitEfficiency`,
  `channelNatEfficiency`, `condBitEfficiency`, `condBitEfficiency_nonneg`, `accuracyDistortion`,
  `channelAccuracy`, `accuracyDistortion_channelAccuracy_eq_expectedDistortion`,
  `rateDistortion_hamming_div_le_channelBitEfficiency`.
- `sections/appendix.tex`, Subsection `Rate-Distortion-Theory`
  (`\label{sec:appendix-rate-distortion}`, lines 126–150): `gaussianRateDistortion`,
  `gaussianDistortionRate`, `offsetExpDistortion`, `gaussianDistortionRate_eq_mul_exp`,
  `gaussianDistortionRate_eq_offsetExpDistortion`,
  `gaussianDistortionRate_gaussianRateDistortion`,
  `gaussianRateDistortion_gaussianDistortionRate`,
  `gaussianRateDistortion_eq_sub_shannonDiffEntropy`, `tendsto_offsetExpDistortion_atTop`,
  `sInf_image_Ici_offsetExpDistortion`.
- `sections/appendix.tex`, Subsubsection `Alternative Measurements of Distortion`
  (`\label{sec:appendix-distortion-alternatives}`, lines 961–966): `cosineDistortion` and its
  inner-product / Euclidean geometry properties.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_21720

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter InformationTheory MeasureTheory ProbabilityTheory Set

/-! ### Section 1: Information Rate and Query-Conditioned Bit Efficiency -/

/-- Information rate (bit efficiency) $R = I / L$, normalizing mutual information `mi` by the
output length `L` (in tokens). -/
def informationRate (mi L : ℝ) : ℝ := mi / L

/-- Unapplied definitional unfolding of `informationRate`. -/
theorem informationRate_def : informationRate = fun mi L ↦ mi / L := by rfl

/-- Pointwise evaluation of `informationRate`. -/
@[simp, grind =]
theorem informationRate_apply (mi L : ℝ) : informationRate mi L = mi / L := by rfl

/-- For positive output length `0 < L`, `informationRate` is monotone in mutual information. -/
theorem informationRate_mono_left {mi₁ mi₂ L : ℝ} (hL : 0 < L) (hmi : mi₁ ≤ mi₂) :
    informationRate mi₁ L ≤ informationRate mi₂ L :=
  div_le_div_of_nonneg_right hmi hL.le

/-- For positive mutual information `0 < mi`, `informationRate mi` is strictly decreasing in the
output length `L` on `(0, ∞)`. -/
theorem strictAntiOn_informationRate_right {mi : ℝ} (hmi : 0 < mi) :
    StrictAntiOn (informationRate mi) (Set.Ioi 0) :=
  fun _ hx _ _ hxy ↦ div_lt_div_of_pos_left hmi hx hxy

/-- Information rate is nonnegative whenever `0 ≤ mi` and `0 < L`. -/
theorem informationRate_nonneg {mi L : ℝ} (hmi : 0 ≤ mi) (hL : 0 < L) :
    0 ≤ informationRate mi L :=
  div_nonneg hmi hL.le

/-- Channel bit efficiency $I(X; Z) / L$ (in bits per token) of a discrete channel
`W : DiscreteChannel X Z` under input distribution `p : PMF X` at token budget `L`. -/
def channelBitEfficiency {X Z : Type*} [Fintype X] [Fintype Z] (p : PMF X)
    (W : DiscreteChannel X Z) (L : ℝ) : ℝ :=
  informationRate (channelMutualInfo p W) L

/-- Unapplied definitional unfolding of `channelBitEfficiency`. -/
theorem channelBitEfficiency_def {X Z : Type*} [Fintype X] [Fintype Z] :
    channelBitEfficiency (X := X) (Z := Z) =
      fun p W L ↦ informationRate (channelMutualInfo p W) L := by rfl

/-- Pointwise evaluation of `channelBitEfficiency`. -/
@[simp, grind =]
theorem channelBitEfficiency_apply {X Z : Type*} [Fintype X] [Fintype Z] (p : PMF X)
    (W : DiscreteChannel X Z) (L : ℝ) :
    channelBitEfficiency p W L = informationRate (channelMutualInfo p W) L := by rfl

/-- Channel nat efficiency $I_{\mathrm{nat}}(X; Z) / L$ (in nats per token) of a discrete channel
`W : DiscreteChannel X Z` under input distribution `p : PMF X` at token budget `L`. -/
def channelNatEfficiency {X Z : Type*} [Fintype X] [Fintype Z] (p : PMF X)
    (W : DiscreteChannel X Z) (L : ℝ) : ℝ :=
  informationRate (channelMutualInfoNat p W) L

/-- Unapplied definitional unfolding of `channelNatEfficiency`. -/
theorem channelNatEfficiency_def {X Z : Type*} [Fintype X] [Fintype Z] :
    channelNatEfficiency (X := X) (Z := Z) =
      fun p W L ↦ informationRate (channelMutualInfoNat p W) L := by rfl

/-- Pointwise evaluation of `channelNatEfficiency`. -/
@[simp, grind =]
theorem channelNatEfficiency_apply {X Z : Type*} [Fintype X] [Fintype Z] (p : PMF X)
    (W : DiscreteChannel X Z) (L : ℝ) :
    channelNatEfficiency p W L = informationRate (channelMutualInfoNat p W) L := by rfl

/-- Conversion between nat-per-token efficiency and bit-per-token efficiency:
$R_{\mathrm{nat}}(p, W, L) = (\ln 2)\, R_{\mathrm{bit}}(p, W, L)$. -/
theorem channelNatEfficiency_eq_log_two_mul_channelBitEfficiency {X Z : Type*} [Fintype X]
    [Fintype Z] (p : PMF X) (W : DiscreteChannel X Z) (L : ℝ) :
    channelNatEfficiency p W L = Real.log 2 * channelBitEfficiency p W L := by
  rw [channelNatEfficiency_apply, channelBitEfficiency_apply, informationRate_apply,
    informationRate_apply, channelMutualInfoNat_eq_log_two_mul_channelMutualInfo, mul_div_assoc]

/-- Channel bit efficiency is nonnegative for positive token length `0 < L`. -/
theorem channelBitEfficiency_nonneg {X Z : Type*} [Fintype X] [Fintype Z] (p : PMF X)
    (W : DiscreteChannel X Z) {L : ℝ} (hL : 0 < L) :
    0 ≤ channelBitEfficiency p W L :=
  informationRate_nonneg (channelMutualInfo_nonneg p W) hL

/-- Input-alphabet cardinality upper bound on channel bit efficiency:
$R_{\mathrm{bit}}(p, W, L) \le \log_2 |X| / L$ for `0 < L`. -/
theorem channelBitEfficiency_le_logb_card_left {X Z : Type*} [Fintype X] [Fintype Z] (p : PMF X)
    (W : DiscreteChannel X Z) {L : ℝ} (hL : 0 < L) :
    channelBitEfficiency p W L ≤ Real.logb 2 (Fintype.card X) / L :=
  informationRate_mono_left hL (channelMutualInfo_le_logb_card_left p W)

/-- Output-alphabet cardinality upper bound on channel bit efficiency:
$R_{\mathrm{bit}}(p, W, L) \le \log_2 |Z| / L$ for `0 < L`. -/
theorem channelBitEfficiency_le_logb_card_right {X Z : Type*} [Fintype X] [Fintype Z] (p : PMF X)
    (W : DiscreteChannel X Z) {L : ℝ} (hL : 0 < L) :
    channelBitEfficiency p W L ≤ Real.logb 2 (Fintype.card Z) / L :=
  informationRate_mono_left hL (channelMutualInfo_le_logb_card_right p W)

/-- Query-conditioned bit efficiency $R = I(X; Z \mid Q) / L$ (in bits per token), converting the
natural-base conditional mutual information `condMutualInfoRVReal` to base $2$ and dividing by the
compression token length `L`. -/
def condBitEfficiency {Ω X Z Q : Type*} [MeasurableSpace Ω] [Fintype X] [MeasurableSpace X]
    [Fintype Z] [MeasurableSpace Z] [Fintype Q] [MeasurableSpace Q] (X_rv : Ω → X)
    (Z_rv : Ω → Z) (Q_rv : Ω → Q) (P : Measure Ω) (L : ℝ) : ℝ :=
  informationRate (condMutualInfoRVReal X_rv Z_rv Q_rv P / Real.log 2) L

/-- Unapplied definitional unfolding of `condBitEfficiency`. -/
theorem condBitEfficiency_def {Ω X Z Q : Type*} [MeasurableSpace Ω] [Fintype X]
    [MeasurableSpace X] [Fintype Z] [MeasurableSpace Z] [Fintype Q] [MeasurableSpace Q] :
    condBitEfficiency (Ω := Ω) (X := X) (Z := Z) (Q := Q) =
      fun X_rv Z_rv Q_rv P L ↦
        informationRate (condMutualInfoRVReal X_rv Z_rv Q_rv P / Real.log 2) L := by rfl

/-- Pointwise evaluation of `condBitEfficiency`. -/
@[simp, grind =]
theorem condBitEfficiency_apply {Ω X Z Q : Type*} [MeasurableSpace Ω] [Fintype X]
    [MeasurableSpace X] [Fintype Z] [MeasurableSpace Z] [Fintype Q] [MeasurableSpace Q]
    (X_rv : Ω → X) (Z_rv : Ω → Z) (Q_rv : Ω → Q) (P : Measure Ω) (L : ℝ) :
    condBitEfficiency X_rv Z_rv Q_rv P L =
      informationRate (condMutualInfoRVReal X_rv Z_rv Q_rv P / Real.log 2) L := by rfl

private lemma log_two_pos : 0 < Real.log 2 := Real.log_pos one_lt_two

/-- Query-conditioned bit efficiency $I(X; Z \mid Q) / L$ is nonnegative on any probability space
when `X_rv`, `Z_rv`, `Q_rv` are a.e.-measurable and `0 < L`. -/
theorem condBitEfficiency_nonneg {Ω X Z Q : Type*} [MeasurableSpace Ω] [Fintype X]
    [MeasurableSpace X] [MeasurableSingletonClass X] [Fintype Z] [MeasurableSpace Z]
    [MeasurableSingletonClass Z] [Fintype Q] [MeasurableSpace Q] [MeasurableSingletonClass Q]
    {X_rv : Ω → X} {Z_rv : Ω → Z} {Q_rv : Ω → Q} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X_rv P) (hZ : AEMeasurable Z_rv P) (hQ : AEMeasurable Q_rv P)
    {L : ℝ} (hL : 0 < L) :
    0 ≤ condBitEfficiency X_rv Z_rv Q_rv P L :=
  informationRate_nonneg
    (div_nonneg (condMutualInfoRVReal_nonneg hX hZ hQ) log_two_pos.le) hL

/-- Query-conditioned bit efficiency is symmetric in context `X_rv` and compression `Z_rv`. -/
theorem condBitEfficiency_comm {Ω X Z Q : Type*} [MeasurableSpace Ω] [Fintype X]
    [MeasurableSpace X] [MeasurableSingletonClass X] [Fintype Z] [MeasurableSpace Z]
    [MeasurableSingletonClass Z] [Fintype Q] [MeasurableSpace Q] [MeasurableSingletonClass Q]
    {X_rv : Ω → X} {Z_rv : Ω → Z} {Q_rv : Ω → Q} {P : Measure Ω}
    (hX : AEMeasurable X_rv P) (hZ : AEMeasurable Z_rv P) (hQ : AEMeasurable Q_rv P) (L : ℝ) :
    condBitEfficiency X_rv Z_rv Q_rv P L = condBitEfficiency Z_rv X_rv Q_rv P L := by
  rw [condBitEfficiency_apply, condBitEfficiency_apply, condMutualInfoRVReal_comm hX hZ hQ]

/-! ### Section 2: Classification Accuracy and `1 - ACC` Distortion via Rate-Distortion -/

/-- Classification distortion $D = 1 - \mathrm{ACC}$ associated with accuracy `acc`. -/
def accuracyDistortion (acc : ℝ) : ℝ := 1 - acc

/-- Unapplied definitional unfolding of `accuracyDistortion`. -/
theorem accuracyDistortion_def : accuracyDistortion = fun acc ↦ 1 - acc := by rfl

/-- Pointwise evaluation of `accuracyDistortion`. -/
@[simp, grind =]
theorem accuracyDistortion_apply (acc : ℝ) : accuracyDistortion acc = 1 - acc := by rfl

/-- `accuracyDistortion` is an involution: $1 - (1 - \mathrm{ACC}) = \mathrm{ACC}$. -/
theorem accuracyDistortion_accuracyDistortion (acc : ℝ) :
    accuracyDistortion (accuracyDistortion acc) = acc := by simp

/-- `accuracyDistortion` is strictly decreasing in accuracy. -/
theorem strictAnti_accuracyDistortion : StrictAnti accuracyDistortion :=
  fun _ _ h ↦ sub_lt_sub_left h 1

/-- Distortion lies in $[0, 1]$ if and only if accuracy lies in $[0, 1]$. -/
theorem accuracyDistortion_mem_Icc_iff {acc : ℝ} :
    (0 ≤ accuracyDistortion acc ∧ accuracyDistortion acc ≤ 1) ↔ 0 ≤ acc ∧ acc ≤ 1 := by
  rw [accuracyDistortion_apply]
  constructor <;> intro ⟨h₁, h₂⟩ <;> constructor <;> linarith

/-- Expected classification accuracy $\sum_{y \in Y} p(y) W(y \mid y)$ of a discrete prediction
channel `W : DiscreteChannel Y Y` under prior `p : PMF Y`. -/
def channelAccuracy {Y : Type*} [Fintype Y] (p : PMF Y) (W : DiscreteChannel Y Y) : ℝ :=
  ∑ y : Y, (p y).toReal * (W y y).toReal

/-- Unapplied definitional unfolding of `channelAccuracy`. -/
theorem channelAccuracy_def {Y : Type*} [Fintype Y] :
    channelAccuracy (Y := Y) = fun p W ↦ ∑ y : Y, (p y).toReal * (W y y).toReal := by rfl

/-- Pointwise evaluation of `channelAccuracy`. -/
@[simp, grind =]
theorem channelAccuracy_apply {Y : Type*} [Fintype Y] (p : PMF Y) (W : DiscreteChannel Y Y) :
    channelAccuracy p W = ∑ y : Y, (p y).toReal * (W y y).toReal := by rfl

/-- Expected classification accuracy of any discrete channel is nonnegative. -/
theorem channelAccuracy_nonneg {Y : Type*} [Fintype Y] (p : PMF Y) (W : DiscreteChannel Y Y) :
    0 ≤ channelAccuracy p W :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

/-- Exact bridge between $1 - \mathrm{ACC}$ distortion and expected Hamming distortion:
`accuracyDistortion (channelAccuracy p W) = expectedDistortion p W (hammingDistortion Y)`. -/
theorem accuracyDistortion_channelAccuracy_eq_expectedDistortion {Y : Type*} [Fintype Y]
    [DecidableEq Y] (p : PMF Y) (W : DiscreteChannel Y Y) :
    accuracyDistortion (channelAccuracy p W) = expectedDistortion p W (hammingDistortion Y) := by
  rw [accuracyDistortion_apply, channelAccuracy_apply, expectedDistortion_def]
  have hrow : ∀ y : Y,
      ∑ y' : Y, (p y).toReal * (W y y').toReal * hammingDistortion Y y y' =
        (p y).toReal - (p y).toReal * (W y y).toReal := fun y ↦ by
    have hsplit : ∀ y' : Y,
        (W y y').toReal * hammingDistortion Y y y' =
          (W y y').toReal - if y' = y then (W y y).toReal else 0 := fun y' ↦ by
      rw [hammingDistortion_def]
      by_cases hy : y = y'
      · subst hy; simp
      · have hy' : y' ≠ y := Ne.symm hy
        simp [hy, hy']
    calc ∑ y' : Y, (p y).toReal * (W y y').toReal * hammingDistortion Y y y'
        = (p y).toReal * ∑ y' : Y, (W y y').toReal * hammingDistortion Y y y' := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun y' _ ↦ by ring
      _ = (p y).toReal *
            ((∑ y' : Y, (W y y').toReal) -
              ∑ y' : Y, if y' = y then (W y y).toReal else 0) := by
            simp_rw [hsplit, Finset.sum_sub_distrib]
      _ = (p y).toReal - (p y).toReal * (W y y).toReal := by
            rw [(W y).sum_toReal_eq_one, Finset.sum_ite_eq' Finset.univ y]
            simp [mul_sub]
  simp_rw [hrow, Finset.sum_sub_distrib, p.sum_toReal_eq_one]

/-- Expected classification accuracy never exceeds $1$. -/
theorem channelAccuracy_le_one {Y : Type*} [Fintype Y] (p : PMF Y) (W : DiscreteChannel Y Y) :
    channelAccuracy p W ≤ 1 := by
  classical
  have h0 : 0 ≤ expectedDistortion p W (hammingDistortion Y) :=
    expectedDistortion_nonneg p W (hammingDistortion_nonneg Y)
  rw [← accuracyDistortion_channelAccuracy_eq_expectedDistortion, accuracyDistortion_apply] at h0
  linarith

/-- The noiseless identity channel achieves classification accuracy $1$. -/
theorem channelAccuracy_idChannel {Y : Type*} [Fintype Y] (p : PMF Y) :
    channelAccuracy p (fun y ↦ PMF.pure y) = 1 := by
  classical
  rw [channelAccuracy_apply]
  simp [PMF.pure_apply]

/-- Any discrete channel whose classification distortion $1 - \mathrm{ACC}$ is at most `D` belongs
to the Hamming rate-distortion feasible set `rdFeasibleChannels p (hammingDistortion Y) D`. -/
theorem mem_rdFeasibleChannels_hamming_of_accuracyDistortion_le {Y : Type*} [Fintype Y]
    [DecidableEq Y] {p : PMF Y} {W : DiscreteChannel Y Y} {D : ℝ}
    (hD : accuracyDistortion (channelAccuracy p W) ≤ D) :
    W ∈ rdFeasibleChannels p (hammingDistortion Y) D := by
  rw [mem_rdFeasibleChannels_iff, ← accuracyDistortion_channelAccuracy_eq_expectedDistortion]
  exact hD

/-- **Rate–Accuracy Converse Bound (nats)**: if a prediction channel `W` achieves classification
distortion `accuracyDistortion (channelAccuracy p W) ≤ D`, then its mutual information in nats is
at least the Shannon Hamming rate-distortion value `rateDistortion p (hammingDistortion Y) D`. -/
theorem rateDistortion_hamming_le_channelMutualInfoNat_of_le {Y : Type*}
    [Fintype Y] [DecidableEq Y] {p : PMF Y} {W : DiscreteChannel Y Y} {D : ℝ}
    (hD : accuracyDistortion (channelAccuracy p W) ≤ D) :
    rateDistortion p (hammingDistortion Y) D ≤ channelMutualInfoNat p W :=
  rateDistortion_le_of_mem_rdFeasibleChannels
    (mem_rdFeasibleChannels_hamming_of_accuracyDistortion_le hD)

/-- **Rate–Accuracy Converse Bound (bits per token)**: for any discrete prediction channel `W` and
positive token length `0 < L`, the channel bit efficiency dominates the normalized Shannon Hamming
rate-distortion value at distortion $D = 1 - \mathrm{ACC}(W)$. -/
theorem rateDistortion_hamming_div_le_channelBitEfficiency {Y : Type*} [Fintype Y] [DecidableEq Y]
    (p : PMF Y) (W : DiscreteChannel Y Y) {L : ℝ} (hL : 0 < L) :
    rateDistortion p (hammingDistortion Y) (accuracyDistortion (channelAccuracy p W)) /
        (Real.log 2 * L) ≤
      channelBitEfficiency p W L := by
  have hnat := rateDistortion_hamming_le_channelMutualInfoNat_of_le (p := p) (W := W) le_rfl
  rw [channelMutualInfoNat_eq_log_two_mul_channelMutualInfo] at hnat
  have hdenom : 0 < Real.log 2 * L := mul_pos log_two_pos hL
  calc rateDistortion p (hammingDistortion Y) (accuracyDistortion (channelAccuracy p W)) /
        (Real.log 2 * L)
      ≤ (Real.log 2 * channelMutualInfo p W) / (Real.log 2 * L) :=
        div_le_div_of_nonneg_right hnat hdenom.le
    _ = channelBitEfficiency p W L := by
        rw [channelBitEfficiency_apply, informationRate_apply,
          mul_div_mul_left _ _ log_two_pos.ne']

/-! ### Section 3: Cosine-Similarity Semantic Distortion -/

section CosineDistortion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Semantic cosine-similarity distortion
$d_{\cos}(u, v) = 1 - \langle u, v \rangle / (\|u\| \|v\|)$ between vectors `u, v` in a real inner
product space. -/
def cosineDistortion (u v : E) : ℝ :=
  1 - inner ℝ u v / (‖u‖ * ‖v‖)

/-- Unapplied definitional unfolding of `cosineDistortion`. -/
theorem cosineDistortion_def :
    cosineDistortion (E := E) = fun u v ↦ 1 - inner ℝ u v / (‖u‖ * ‖v‖) := by rfl

/-- Pointwise evaluation of `cosineDistortion`. -/
@[simp, grind =]
theorem cosineDistortion_apply (u v : E) :
    cosineDistortion u v = 1 - inner ℝ u v / (‖u‖ * ‖v‖) := by rfl

/-- Cosine distortion is symmetric in its two vector arguments. -/
theorem cosineDistortion_comm (u v : E) : cosineDistortion u v = cosineDistortion v u := by
  rw [cosineDistortion_apply, cosineDistortion_apply, real_inner_comm, mul_comm]

/-- Any nonzero vector has zero cosine distortion from itself. -/
theorem cosineDistortion_self {u : E} (hu : u ≠ 0) : cosineDistortion u u = 0 := by
  have hn : ‖u‖ * ‖u‖ ≠ 0 := mul_ne_zero (norm_ne_zero_iff.mpr hu) (norm_ne_zero_iff.mpr hu)
  rw [cosineDistortion_apply, real_inner_self_eq_norm_mul_norm, div_self hn, sub_self]

/-- Any nonzero vector and its negation attain maximal cosine distortion $2$. -/
theorem cosineDistortion_neg_right {u : E} (hu : u ≠ 0) : cosineDistortion u (-u) = 2 := by
  have hn : ‖u‖ * ‖u‖ ≠ 0 := mul_ne_zero (norm_ne_zero_iff.mpr hu) (norm_ne_zero_iff.mpr hu)
  rw [cosineDistortion_apply, inner_neg_right, norm_neg, real_inner_self_eq_norm_mul_norm,
    neg_div, div_self hn]
  norm_num

/-- Orthogonal vectors have cosine distortion equal to $1$. -/
theorem cosineDistortion_of_inner_eq_zero {u v : E} (h : inner ℝ u v = 0) :
    cosineDistortion u v = 1 := by simp [h]

/-- Cosine distortion is invariant under positive scalar rescaling of each argument. -/
theorem cosineDistortion_smul {u v : E} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    cosineDistortion (a • u) (b • v) = cosineDistortion u v := by
  rw [cosineDistortion_apply, cosineDistortion_apply, inner_smul_left, inner_smul_right,
    norm_smul, norm_smul, Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hb.le]
  simp only [conj_trivial]
  have hab : a * b ≠ 0 := (mul_pos ha hb).ne'
  rw [show a * (b * inner ℝ u v) = (a * b) * inner ℝ u v by ring,
    show a * ‖u‖ * (b * ‖v‖) = (a * b) * (‖u‖ * ‖v‖) by ring,
    mul_div_mul_left _ _ hab]

/-- By the Cauchy–Schwarz inequality, cosine distortion is always nonnegative. -/
theorem cosineDistortion_nonneg (u v : E) : 0 ≤ cosineDistortion u v := by
  rw [cosineDistortion_apply, sub_nonneg]
  exact div_le_one_of_le₀ (real_inner_le_norm u v) (mul_nonneg (norm_nonneg u) (norm_nonneg v))

/-- By the Cauchy–Schwarz inequality, cosine distortion never exceeds $2$. -/
theorem cosineDistortion_le_two (u v : E) : cosineDistortion u v ≤ 2 := by
  rw [cosineDistortion_apply]
  have hle : -(inner ℝ u v) ≤ ‖u‖ * ‖v‖ :=
    (neg_le_abs (inner ℝ u v)).trans (abs_real_inner_le_norm u v)
  have hdiv : (-(inner ℝ u v)) / (‖u‖ * ‖v‖) ≤ 1 :=
    div_le_one_of_le₀ hle (mul_nonneg (norm_nonneg u) (norm_nonneg v))
  rw [neg_div] at hdiv
  linarith

/-- On the unit sphere ($\|u\| = \|v\| = 1$), cosine distortion equals half the squared Euclidean
distance $\|u - v\|^2 / 2$. -/
theorem cosineDistortion_eq_norm_sub_sq_div_two {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    cosineDistortion u v = ‖u - v‖ ^ 2 / 2 := by
  have hsq := norm_sub_sq_real u v
  rw [cosineDistortion_apply, hu, hv, mul_one, div_one]
  rw [hu, hv] at hsq
  linarith

/-- For nonzero vectors `u` and `v`, cosine distortion vanishes if and only if `v` is a positive
scalar multiple of `u`. -/
theorem cosineDistortion_eq_zero_iff {u v : E} (hu : u ≠ 0) (hv : v ≠ 0) :
    cosineDistortion u v = 0 ↔ ∃ c : ℝ, 0 < c ∧ v = c • u := by
  constructor
  · intro h0
    have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hprod : ‖u‖ * ‖v‖ ≠ 0 := (mul_pos hnu hnv).ne'
    rw [cosineDistortion_apply, sub_eq_zero, eq_comm, div_eq_one_iff_eq hprod] at h0
    have hcol : (‖v‖ / ‖u‖) • u = v := (inner_eq_norm_mul_iff_div hu).mp h0
    exact ⟨‖v‖ / ‖u‖, div_pos hnv hnu, hcol.symm⟩
  · rintro ⟨c, hc, rfl⟩
    have hscale := cosineDistortion_smul (u := u) (v := u) zero_lt_one hc
    rw [one_smul] at hscale
    rw [hscale, cosineDistortion_self hu]

/-- Concrete Euclidean benchmark on `EuclideanSpace ℝ (Fin 2)` witnessing orthogonal unit vectors
with cosine distortion $1$, identical nonzero vectors with distortion $0$, and opposite nonzero
vectors with distortion $2$. -/
theorem cosineDistortion_euclideanFin2_benchmarks :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    ‖e₀‖ = 1 ∧ ‖e₁‖ = 1 ∧
      cosineDistortion e₀ e₁ = 1 ∧
      cosineDistortion e₀ e₀ = 0 ∧
      cosineDistortion e₀ (-e₀) = 2 := by
  intro e₀ e₁
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁]
  have he₀_ne : e₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [he₀_norm]; exact one_ne_zero)
  have horth : inner ℝ e₀ e₁ = 0 := by simp [e₀, e₁, EuclideanSpace.inner_single_left]
  exact ⟨he₀_norm, he₁_norm, cosineDistortion_of_inner_eq_zero horth,
    cosineDistortion_self he₀_ne, cosineDistortion_neg_right he₀_ne⟩

end CosineDistortion

/-! ### Section 4: Gaussian Rate-Distortion, Inversion, Differential Entropy, and Decay Floor -/

/-- Canonical Gaussian rate-distortion function (in bits):
$R(D) = \frac{1}{2} \log_2(\sigma^2 / D)$ for $D \le \sigma^2$, and $0$ for $D > \sigma^2$. -/
def gaussianRateDistortion (σSq D : ℝ) : ℝ :=
  if D ≤ σSq then (1 / 2 : ℝ) * Real.logb 2 (σSq / D) else 0

/-- Unapplied definitional unfolding of `gaussianRateDistortion`. -/
theorem gaussianRateDistortion_def :
    gaussianRateDistortion =
      fun σSq D ↦ if D ≤ σSq then (1 / 2 : ℝ) * Real.logb 2 (σSq / D) else 0 := by rfl

/-- Pointwise evaluation of `gaussianRateDistortion`. -/
@[simp, grind =]
theorem gaussianRateDistortion_apply (σSq D : ℝ) :
    gaussianRateDistortion σSq D =
      if D ≤ σSq then (1 / 2 : ℝ) * Real.logb 2 (σSq / D) else 0 := by rfl

/-- Active-regime formula for `gaussianRateDistortion` when `D ≤ σSq`. -/
theorem gaussianRateDistortion_of_le {σSq D : ℝ} (hD : D ≤ σSq) :
    gaussianRateDistortion σSq D = (1 / 2 : ℝ) * Real.logb 2 (σSq / D) := by
  rw [gaussianRateDistortion_apply, ite_eq_left_iff.mpr fun h ↦ absurd hD h]

/-- Zero-rate regime for `gaussianRateDistortion` when `σSq < D`. -/
theorem gaussianRateDistortion_of_lt {σSq D : ℝ} (hD : σSq < D) :
    gaussianRateDistortion σSq D = 0 := by
  rw [gaussianRateDistortion_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hD.not_ge]

/-- At distortion equal to the variance `σSq`, `gaussianRateDistortion σSq σSq = 0`. -/
theorem gaussianRateDistortion_self (σSq : ℝ) : gaussianRateDistortion σSq σSq = 0 := by
  rw [gaussianRateDistortion_of_le le_rfl]
  by_cases hσ : σSq = 0
  · simp [hσ]
  · simp [div_self hσ]

/-- Whenever `σSq ≤ D` (including the boundary `D = σSq`), `gaussianRateDistortion σSq D = 0`. -/
theorem gaussianRateDistortion_eq_zero_of_le {σSq D : ℝ} (hD : σSq ≤ D) :
    gaussianRateDistortion σSq D = 0 := by
  rcases hD.eq_or_lt with rfl | hlt
  · exact gaussianRateDistortion_self σSq
  · exact gaussianRateDistortion_of_lt hlt

/-- For positive variance `0 < σSq` and positive distortion `0 < D`, `gaussianRateDistortion` is
nonnegative. -/
theorem gaussianRateDistortion_nonneg {σSq D : ℝ} (hσ : 0 < σSq) (hD : 0 < D) :
    0 ≤ gaussianRateDistortion σSq D := by
  rw [gaussianRateDistortion_apply]
  split_ifs with hle
  · rw [Real.logb, Real.log_div hσ.ne' hD.ne']
    exact mul_nonneg (by positivity)
      (div_nonneg (sub_nonneg.mpr (Real.log_le_log hD hle)) log_two_pos.le)
  · exact le_rfl

/-- On the interior distortion interval `0 < D < σSq`, `gaussianRateDistortion σSq D` is strictly
positive. -/
theorem gaussianRateDistortion_pos {σSq D : ℝ} (hD₀ : 0 < D) (hD : D < σSq) :
    0 < gaussianRateDistortion σSq D := by
  rw [gaussianRateDistortion_of_le hD.le]
  exact mul_pos (by positivity) (Real.logb_pos one_lt_two ((one_lt_div hD₀).mpr hD))

/-- For `0 < σSq`, `gaussianRateDistortion σSq` is strictly decreasing on `(0, σSq]`. -/
theorem strictAntiOn_gaussianRateDistortion {σSq : ℝ} (hσ : 0 < σSq) :
    StrictAntiOn (gaussianRateDistortion σSq) (Set.Ioc 0 σSq) := by
  intro D₁ hD₁ D₂ hD₂ hlt
  rw [gaussianRateDistortion_of_le hD₂.2, gaussianRateDistortion_of_le hD₁.2]
  have hdiv : σSq / D₂ < σSq / D₁ := div_lt_div_of_pos_left hσ hD₁.1 hlt
  have hlog : Real.logb 2 (σSq / D₂) < Real.logb 2 (σSq / D₁) :=
    (Real.strictMonoOn_logb one_lt_two) (div_pos hσ hD₂.1) (div_pos hσ hD₁.1) hdiv
  linarith

/-- For `0 < σSq`, `gaussianRateDistortion σSq` is antitone on `(0, ∞)`. -/
theorem antitoneOn_gaussianRateDistortion {σSq : ℝ} (hσ : 0 < σSq) :
    AntitoneOn (gaussianRateDistortion σSq) (Set.Ioi 0) := by
  intro D₁ hD₁ D₂ hD₂ hle
  rcases hle.eq_or_lt with rfl | hlt
  · exact le_rfl
  · by_cases h₂ : D₂ ≤ σSq
    · exact (strictAntiOn_gaussianRateDistortion hσ ⟨hD₁, hlt.le.trans h₂⟩ ⟨hD₂, h₂⟩ hlt).le
    · rw [gaussianRateDistortion_of_lt (lt_of_not_ge h₂)]
      exact gaussianRateDistortion_nonneg hσ hD₁

/-- Gaussian distortion-rate function $D_{\mathrm{Gaussian}}(R) = \sigma^2 \cdot 2^{-2R}$ obtained
by inverting $R(D)$ for rate $R$ (in bits). -/
def gaussianDistortionRate (σSq R : ℝ) : ℝ :=
  σSq * (2 : ℝ) ^ (-(2 * R))

/-- Unapplied definitional unfolding of `gaussianDistortionRate`. -/
theorem gaussianDistortionRate_def :
    gaussianDistortionRate = fun σSq R ↦ σSq * (2 : ℝ) ^ (-(2 * R)) := by rfl

/-- Pointwise evaluation of `gaussianDistortionRate`. -/
@[simp, grind =]
theorem gaussianDistortionRate_apply (σSq R : ℝ) :
    gaussianDistortionRate σSq R = σSq * (2 : ℝ) ^ (-(2 * R)) := by rfl

/-- For `0 < σSq`, `gaussianDistortionRate σSq R` is strictly positive at every real rate `R`. -/
theorem gaussianDistortionRate_pos {σSq : ℝ} (hσ : 0 < σSq) (R : ℝ) :
    0 < gaussianDistortionRate σSq R :=
  mul_pos hσ (Real.rpow_pos_of_pos zero_lt_two _)

/-- For `0 ≤ σSq` and nonnegative rate `0 ≤ R`, `gaussianDistortionRate σSq R ≤ σSq`. -/
theorem gaussianDistortionRate_le_self {σSq R : ℝ} (hσ : 0 ≤ σSq) (hR : 0 ≤ R) :
    gaussianDistortionRate σSq R ≤ σSq := by
  rw [gaussianDistortionRate_apply]
  have hrpow : (2 : ℝ) ^ (-(2 * R)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)
  calc σSq * (2 : ℝ) ^ (-(2 * R)) ≤ σSq * 1 := mul_le_mul_of_nonneg_left hrpow hσ
    _ = σSq := mul_one σSq

/-- Offset exponential distortion model $D(R) = C e^{-b R} + D_0$ with scale parameter `C`, decay
rate `b`, and irreducible distortion floor `D₀`. -/
def offsetExpDistortion (C b D₀ R : ℝ) : ℝ :=
  C * Real.exp (-b * R) + D₀

/-- Unapplied definitional unfolding of `offsetExpDistortion`. -/
theorem offsetExpDistortion_def :
    offsetExpDistortion = fun C b D₀ R ↦ C * Real.exp (-b * R) + D₀ := by rfl

/-- Pointwise evaluation of `offsetExpDistortion`. -/
@[simp, grind =]
theorem offsetExpDistortion_apply (C b D₀ R : ℝ) :
    offsetExpDistortion C b D₀ R = C * Real.exp (-b * R) + D₀ := by rfl

/-- Natural-exponential form of the Gaussian distortion-rate function:
$D_{\mathrm{Gaussian}}(R) = \sigma^2 e^{-(2 \ln 2) R}$. -/
theorem gaussianDistortionRate_eq_mul_exp (σSq R : ℝ) :
    gaussianDistortionRate σSq R = σSq * Real.exp (-(2 * Real.log 2) * R) := by
  rw [gaussianDistortionRate_apply, Real.rpow_def_of_pos zero_lt_two]
  congr 2
  ring

/-- The Gaussian distortion-rate curve is the special case of `offsetExpDistortion` with
$C = \sigma^2$, $b = 2 \ln 2$, and zero floor $D_0 = 0$. -/
theorem gaussianDistortionRate_eq_offsetExpDistortion (σSq R : ℝ) :
    gaussianDistortionRate σSq R = offsetExpDistortion σSq (2 * Real.log 2) 0 R := by
  rw [offsetExpDistortion_apply, add_zero, neg_mul, gaussianDistortionRate_eq_mul_exp, neg_mul]

/-- **Right inverse of Gaussian rate-distortion**: for `0 < D ≤ σSq`,
$D_{\mathrm{Gaussian}}(R(D)) = D$. -/
theorem gaussianDistortionRate_gaussianRateDistortion {σSq D : ℝ} (hD₀ : 0 < D) (hD : D ≤ σSq) :
    gaussianDistortionRate σSq (gaussianRateDistortion σSq D) = D := by
  have hσ : 0 < σSq := hD₀.trans_le hD
  rw [gaussianRateDistortion_of_le hD, gaussianDistortionRate_apply]
  have hexp : -(2 * ((1 / 2 : ℝ) * Real.logb 2 (σSq / D))) = -Real.logb 2 (σSq / D) := by ring
  rw [hexp, Real.rpow_neg zero_le_two,
    Real.rpow_logb zero_lt_two (by norm_num) (div_pos hσ hD₀), inv_div,
    mul_div_cancel₀ D hσ.ne']

/-- **Left inverse of Gaussian rate-distortion**: for `0 < σSq` and `0 ≤ R`,
$R(D_{\mathrm{Gaussian}}(R)) = R$. -/
theorem gaussianRateDistortion_gaussianDistortionRate {σSq R : ℝ} (hσ : 0 < σSq) (hR : 0 ≤ R) :
    gaussianRateDistortion σSq (gaussianDistortionRate σSq R) = R := by
  have hle : gaussianDistortionRate σSq R ≤ σSq := gaussianDistortionRate_le_self hσ.le hR
  rw [gaussianRateDistortion_of_le hle, gaussianDistortionRate_apply]
  have hquot : σSq / (σSq * (2 : ℝ) ^ (-(2 * R))) = (2 : ℝ) ^ (2 * R) := by
    rw [div_mul_eq_div_div, div_self hσ.ne', one_div, ← Real.rpow_neg zero_le_two, neg_neg]
  rw [hquot, Real.logb_rpow zero_lt_two (by norm_num)]
  ring

/-- The 1D isotropic Gaussian probability density `isotropicGaussianPDF σSq` on
`EuclideanSpace ℝ (Fin 1)` has second moment (variance) equal to `σSq` for `0 < σSq`. -/
theorem densitySecondMoment_isotropicGaussianPDF_fin1 {σSq : ℝ} (hσ : 0 < σSq) :
    densitySecondMoment (isotropicGaussianPDF σSq : EuclideanSpace ℝ (Fin 1) → ℝ) = σSq := by
  rw [densitySecondMoment_isotropicGaussianPDF hσ, finrank_euclideanSpace_fin, Nat.cast_one,
    one_mul]

/-- **Differential-entropy grounding of Gaussian rate-distortion**: for `0 < D ≤ σSq`, the
Gaussian rate-distortion function $R(D)$ equals the base-$2$ Shannon differential-entropy
difference $(h(\mathcal{N}(0, \sigma^2)) - h(\mathcal{N}(0, D))) / \ln 2$ on
`EuclideanSpace ℝ (Fin 1)`. -/
theorem gaussianRateDistortion_eq_sub_shannonDiffEntropy {σSq D : ℝ} (hD₀ : 0 < D)
    (hD : D ≤ σSq) :
    (shannonDiffEntropy (isotropicGaussianPDF σSq : EuclideanSpace ℝ (Fin 1) → ℝ) -
        shannonDiffEntropy (isotropicGaussianPDF D : EuclideanSpace ℝ (Fin 1) → ℝ)) /
        Real.log 2 =
      gaussianRateDistortion σSq D := by
  have hσ : 0 < σSq := hD₀.trans_le hD
  have hc_pos : 0 < 2 * Real.pi * Real.exp 1 := by positivity
  rw [shannonDiffEntropy_isotropicGaussianPDF hσ, shannonDiffEntropy_isotropicGaussianPDF hD₀,
    finrank_euclideanSpace_fin, Nat.cast_one, gaussianRateDistortion_of_le hD, Real.logb]
  have hlog :
      Real.log (2 * Real.pi * Real.exp 1 * σSq) - Real.log (2 * Real.pi * Real.exp 1 * D) =
        Real.log (σSq / D) := by
    rw [← Real.log_div (mul_pos hc_pos hσ).ne' (mul_pos hc_pos hD₀).ne',
      mul_div_mul_left _ _ hc_pos.ne']
  linarith [congrArg (fun t ↦ t / (2 * Real.log 2)) hlog,
    show (1 / 2 * Real.log (2 * Real.pi * Real.exp 1 * σSq) -
        1 / 2 * Real.log (2 * Real.pi * Real.exp 1 * D)) / Real.log 2 =
      (Real.log (2 * Real.pi * Real.exp 1 * σSq) -
        Real.log (2 * Real.pi * Real.exp 1 * D)) / (2 * Real.log 2) by ring,
    show (1 / 2 : ℝ) * (Real.log (σSq / D) / Real.log 2) =
      Real.log (σSq / D) / (2 * Real.log 2) by ring]

/-- At zero rate $R = 0$, the offset exponential distortion equals $C + D_0$. -/
theorem offsetExpDistortion_zero (C b D₀ : ℝ) : offsetExpDistortion C b D₀ 0 = C + D₀ := by
  simp

/-- For `0 ≤ C`, the offset parameter `D₀` is a global lower bound on `offsetExpDistortion`. -/
theorem le_offsetExpDistortion {C : ℝ} (hC : 0 ≤ C) (b D₀ R : ℝ) :
    D₀ ≤ offsetExpDistortion C b D₀ R := by
  rw [offsetExpDistortion_apply]
  linarith [mul_nonneg hC (Real.exp_nonneg (-b * R))]

/-- For `0 < C`, `offsetExpDistortion` stays strictly above its asymptotic floor `D₀` at every
finite rate `R`. -/
theorem lt_offsetExpDistortion {C : ℝ} (hC : 0 < C) (b D₀ R : ℝ) :
    D₀ < offsetExpDistortion C b D₀ R := by
  rw [offsetExpDistortion_apply]
  linarith [mul_pos hC (Real.exp_pos (-b * R))]

/-- For `0 < C` and `0 < b`, `offsetExpDistortion C b D₀` is strictly decreasing in rate `R`. -/
theorem strictAnti_offsetExpDistortion {C b : ℝ} (hC : 0 < C) (hb : 0 < b) (D₀ : ℝ) :
    StrictAnti (offsetExpDistortion C b D₀) := by
  intro R₁ R₂ hlt
  rw [offsetExpDistortion_apply, offsetExpDistortion_apply]
  have hexp : Real.exp (-b * R₂) < Real.exp (-b * R₁) :=
    Real.exp_lt_exp.mpr (by nlinarith)
  linarith [mul_lt_mul_of_pos_left hexp hC]

/-- For `0 ≤ C`, `offsetExpDistortion C b D₀` is convex on `ℝ`. -/
theorem convexOn_offsetExpDistortion {C : ℝ} (hC : 0 ≤ C) (b D₀ : ℝ) :
    ConvexOn ℝ Set.univ (offsetExpDistortion C b D₀) := by
  refine ⟨convex_univ, fun x _ y _ u v hu hv huv ↦ ?_⟩
  simp only [smul_eq_mul, offsetExpDistortion_apply]
  have hexp := convexOn_exp.2 (mem_univ (-b * x)) (mem_univ (-b * y)) hu hv huv
  simp only [smul_eq_mul] at hexp
  have hlin : -b * (u * x + v * y) = u * (-b * x) + v * (-b * y) := by ring
  rw [hlin]
  have hmul := mul_le_mul_of_nonneg_left hexp hC
  calc C * Real.exp (u * (-b * x) + v * (-b * y)) + D₀
      ≤ C * (u * Real.exp (-b * x) + v * Real.exp (-b * y)) + (u + v) * D₀ := by
          rw [huv, one_mul]; linarith
    _ = u * (C * Real.exp (-b * x) + D₀) + v * (C * Real.exp (-b * y) + D₀) := by ring

/-- As rate $R \to +\infty$ with decay constant `0 < b`, `offsetExpDistortion C b D₀ R` converges
to the irreducible distortion floor `D₀`. -/
theorem tendsto_offsetExpDistortion_atTop {C b D₀ : ℝ} (hb : 0 < b) :
    Filter.Tendsto (offsetExpDistortion C b D₀) Filter.atTop (nhds D₀) := by
  have hneg : Filter.Tendsto (fun R : ℝ ↦ -b * R) Filter.atTop Filter.atBot :=
    (Filter.tendsto_neg_atTop_atBot.comp (Filter.Tendsto.const_mul_atTop hb tendsto_id)).congr
      fun R ↦ (neg_mul b R).symm
  have hexp : Filter.Tendsto (fun R : ℝ ↦ C * Real.exp (-b * R) + D₀) Filter.atTop
      (nhds (C * 0 + D₀)) :=
    ((Real.tendsto_exp_atBot.comp hneg).const_mul C).add_const D₀
  simpa [offsetExpDistortion_def] using hexp

/-- For `0 ≤ C` and `0 < b`, the infimum of `offsetExpDistortion C b D₀` over nonnegative rates
`[0, ∞)` equals the irreducible distortion floor `D₀`. -/
theorem sInf_image_Ici_offsetExpDistortion {C b D₀ : ℝ} (hC : 0 ≤ C) (hb : 0 < b) :
    sInf (offsetExpDistortion C b D₀ '' Set.Ici 0) = D₀ := by
  let S := offsetExpDistortion C b D₀ '' Set.Ici 0
  have hne : S.Nonempty := ⟨offsetExpDistortion C b D₀ 0, ⟨0, Set.mem_Ici.mpr le_rfl, rfl⟩⟩
  have hbdd : BddBelow S := by
    refine ⟨D₀, ?_⟩
    rintro _ ⟨R, _, rfl⟩
    exact le_offsetExpDistortion hC b D₀ R
  refine le_antisymm (le_of_forall_pos_lt_add fun ε hε ↦ ?_) ?_
  · have hev : ∀ᶠ R in Filter.atTop, offsetExpDistortion C b D₀ R < D₀ + ε :=
      (tendsto_offsetExpDistortion_atTop (C := C) (D₀ := D₀) hb).eventually
        (gt_mem_nhds (by linarith))
    rcases Filter.eventually_atTop.mp hev with ⟨R₀, hR₀⟩
    let R := max 0 R₀
    have hmem : offsetExpDistortion C b D₀ R ∈ S := ⟨R, le_max_left 0 R₀, rfl⟩
    exact (csInf_le hbdd hmem).trans_lt (hR₀ R (le_max_right 0 R₀))
  · refine le_csInf hne ?_
    rintro _ ⟨R, _, rfl⟩
    exact le_offsetExpDistortion hC b D₀ R

end

end Papers.arxiv_2512_21720
