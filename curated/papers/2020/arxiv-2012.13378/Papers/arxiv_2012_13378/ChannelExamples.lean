module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Seyyed Ali Hashemi, Marco Mondelli, Arman
Fazeli, Alexander Vardy, John Cioffi, and Andrea Goldsmith, "Parallelism versus Latency in
Simplified Successive-Cancellation Decoding of Polar Codes", arXiv:2012.13378 (v1),
https://arxiv.org/abs/2012.13378v1. Original paper copyright (c) 2020 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import PaperLib.InformationTheory.ChannelCoding.Basic
public import PaperLib.InformationTheory.KullbackLeibler.Gaussian
public import Papers.arxiv_2012_13378.ReliabilityBounds
public import TauCeti.MeasureTheory.MeasurableSpace.Option

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Canonical Channel Benchmarks and Discrete-to-Kernel Bridges

This module connects `InformationTheory.DiscreteChannel Bool Y` to the arbitrary-alphabet Markov
kernel interface `ProbabilityTheory.Kernel Bool Y` via `discreteChannelToKernel`, and establishes
exact BMS, Bhattacharyya, symmetric-capacity, and Shannon-capacity formulas for the binary erasure
channel (`binaryErasureChannel`), binary symmetric channel (`binarySymmetricChannel`), and
continuous-alphabet binary-input additive white Gaussian noise channel (`binaryAWGNC`) cited in
Sections I, II-A, and IV of Hashemi, Mondelli, Fazeli, Vardy, Cioffi, and Goldsmith, *Parallelism
versus Latency in Simplified Successive-Cancellation Decoding of Polar Codes*
(`arXiv:2012.13378v1`).

## Main declarations

- `Papers.arxiv_2012_13378.bhattacharyyaParam_discreteChannelToKernel`,
  `Papers.arxiv_2012_13378.symmetricCapacity_discreteChannelToKernel`,
  `Papers.arxiv_2012_13378.channelInfoCapacity_discreteChannelToKernel`: exact discrete-to-kernel
  bridges for `bhattacharyyaParam`, `symmetricCapacity`, and `channelInfoCapacity`.
- `Papers.arxiv_2012_13378.binaryErasurePMF`,
  `Papers.arxiv_2012_13378.binaryErasureChannel`,
  `Papers.arxiv_2012_13378.isBMSChannel_binaryErasureChannel`,
  `Papers.arxiv_2012_13378.bhattacharyyaParam_binaryErasureChannel`,
  `Papers.arxiv_2012_13378.symmetricCapacity_binaryErasureChannel`,
  `Papers.arxiv_2012_13378.channelInfoCapacity_binaryErasureChannel`: $\mathrm{BEC}(\varepsilon)$.
- `Papers.arxiv_2012_13378.isBMSChannel_discreteChannelToKernel_binarySymmetricChannel`,
  `Papers.arxiv_2012_13378.bhattacharyyaParam_discreteChannelToKernel_binarySymmetricChannel`,
  `Papers.arxiv_2012_13378.symmetricCapacity_discreteChannelToKernel_binarySymmetricChannel`,
  `Papers.arxiv_2012_13378.channelInfoCapacity_discreteChannelToKernel_binarySymmetricChannel`:
  $\mathrm{BSC}(\varepsilon)$ via `InformationTheory.binarySymmetricChannel`.
- `Papers.arxiv_2012_13378.binaryAWGNC`,
  `Papers.arxiv_2012_13378.isBMSChannel_binaryAWGNC`,
  `Papers.arxiv_2012_13378.bhattacharyyaParam_binaryAWGNC`,
  `Papers.arxiv_2012_13378.bhattacharyyaParam_binaryAWGNC_lt_one`,
  `Papers.arxiv_2012_13378.symmetricCapacity_binaryAWGNC_pos`,
  `Papers.arxiv_2012_13378.symmetricCapacity_binaryAWGNC_eq_channelInfoCapacity`: continuous
  $\mathrm{BAWGNC}(v)$ on `ℝ` via `ProbabilityTheory.gaussianReal`.

## Source correspondence

In `main.tex` ( and ):
- BEC, BSC, and BAWGNC benchmarks (`main.tex:121, 182`): `binaryErasureChannel`,
  `binarySymmetricChannel`, `binaryAWGNC`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2012_13378

open scoped BigOperators ENNReal NNReal
open Finset Set InformationTheory MeasureTheory ProbabilityTheory

/-! ### Bridges from `DiscreteChannel Bool Y` to `Kernel Bool Y` -/

section DiscreteBridge

private lemma uniformBoolMeasure_eq_toMeasure :
    uniformBoolMeasure = (PMF.uniformFintype Bool).toMeasure := by
  rw [Measure.ext_iff_singleton]
  intro b
  rw [uniformBoolMeasure_singleton, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b)]
  simp [PMF.uniformFintype_apply]

private lemma compProd_discreteChannelToKernel {Y : Type*} [Countable Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (p : PMF Bool) (W : DiscreteChannel Bool Y) :
    p.toMeasure ⊗ₘ discreteChannelToKernel W = (channelJointPMF p W).toMeasure := by
  rw [Measure.ext_iff_singleton]
  rintro ⟨x, y⟩
  have hsingleton : ({(x, y)} : Set (Bool × Y)) = {x} ×ˢ {y} := by
    ext ⟨a, b⟩; simp [Prod.ext_iff]
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton (x, y)),
    channelJointPMF_apply, Measure.compProd_apply (measurableSet_singleton (x, y)),
    hsingleton, lintegral_fintype, Fintype.sum_bool]
  have hp_lt : ∀ b : Bool, p.toMeasure {b} = p b := fun b ↦
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b)
  cases x
  · have ht : Prod.mk true ⁻¹' ({false} ×ˢ ({y} : Set Y)) = ∅ := by ext z; simp
    have hf : Prod.mk false ⁻¹' ({false} ×ˢ ({y} : Set Y)) = {y} := by ext z; simp
    rw [ht, hf, measure_empty, zero_mul, zero_add, hp_lt false,
      discreteChannelToKernel_apply_singleton, mul_comm]
  · have ht : Prod.mk true ⁻¹' ({true} ×ˢ ({y} : Set Y)) = {y} := by ext z; simp
    have hf : Prod.mk false ⁻¹' ({true} ×ˢ ({y} : Set Y)) = ∅ := by ext z; simp
    rw [ht, hf, measure_empty, zero_mul, add_zero, hp_lt true,
      discreteChannelToKernel_apply_singleton, mul_comm]

/-- For any finite measurable output space with measurable singletons,
`bhattacharyyaParam (discreteChannelToKernel W)` equals `bhattacharyyaCoeff W false true`. -/
theorem bhattacharyyaParam_discreteChannelToKernel_eq_bhattacharyyaCoeff {Y : Type*} [Fintype Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] (W : DiscreteChannel Bool Y) :
    bhattacharyyaParam (discreteChannelToKernel W) = bhattacharyyaCoeff W false true := by
  rw [bhattacharyyaParam_def, discreteChannelToKernel_apply, discreteChannelToKernel_apply,
    bhattacharyyaCoeff_eq_toReal_ehellingerAffinity, ehellingerAffinity_eq_ofReal_hellingerAffinity,
    ENNReal.toReal_ofReal (hellingerAffinity_nonneg _ _)]

/-- Finite-sum formula for `bhattacharyyaParam (discreteChannelToKernel W)`. -/
theorem bhattacharyyaParam_discreteChannelToKernel {Y : Type*} [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (W : DiscreteChannel Bool Y) :
    bhattacharyyaParam (discreteChannelToKernel W) =
      ∑ y : Y, Real.sqrt ((W false y).toReal * (W true y).toReal) := by
  rw [bhattacharyyaParam_discreteChannelToKernel_eq_bhattacharyyaCoeff, bhattacharyyaCoeff_def]

/-- Exact bridge between `symmetricCapacity (discreteChannelToKernel W)` and
`channelMutualInfo (PMF.uniformFintype Bool) W`. -/
theorem symmetricCapacity_discreteChannelToKernel {Y : Type*} [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (W : DiscreteChannel Bool Y) :
    symmetricCapacity (discreteChannelToKernel W) =
      channelMutualInfo (PMF.uniformFintype Bool) W := by
  rw [symmetricCapacity_def, uniformBoolMeasure_eq_toMeasure, compProd_discreteChannelToKernel,
    toReal_mutualInfo_channelJointPMF]

/-- Exact bridge between `channelInfoCapacity (discreteChannelToKernel W)` and
`InformationTheory.infoCapacity W`. -/
theorem channelInfoCapacity_discreteChannelToKernel {Y : Type*} [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (W : DiscreteChannel Bool Y) :
    channelInfoCapacity (discreteChannelToKernel W) = infoCapacity W := by
  have hle : ∀ μ : Measure Bool, IsProbabilityMeasure μ →
      (mutualInfo (μ ⊗ₘ discreteChannelToKernel W)).toReal / Real.log 2 ≤ infoCapacity W := by
    intro μ hμ
    have hsum1 : ∑ b : Bool, μ {b} = 1 := by
      have hu : ({true, false} : Set Bool) = Set.univ := by ext b; cases b <;> simp
      rw [Fintype.sum_bool, ← measure_union (by simp) (measurableSet_singleton false),
        show ({true} : Set Bool) ∪ {false} = Set.univ from hu, measure_univ]
    let p : PMF Bool := PMF.ofFintype (fun b ↦ μ {b}) hsum1
    have hp_meas : p.toMeasure = μ := by
      rw [Measure.ext_iff_singleton]
      intro b
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b)]
      simp [p]
    rw [← hp_meas, compProd_discreteChannelToKernel, toReal_mutualInfo_channelJointPMF]
    exact channelMutualInfo_le_infoCapacity p W
  have hbdd : BddAbove {r : ℝ | ∃ μ : Measure Bool, IsProbabilityMeasure μ ∧
      r = (mutualInfo (μ ⊗ₘ discreteChannelToKernel W)).toReal / Real.log 2} := by
    refine ⟨infoCapacity W, ?_⟩
    rintro _ ⟨μ, hμ, rfl⟩
    exact hle μ hμ
  refine le_antisymm ?_ ?_
  · rw [channelInfoCapacity_def]
    refine csSup_le ⟨symmetricCapacity (discreteChannelToKernel W),
        uniformBoolMeasure, inferInstance, symmetricCapacity_def _⟩ ?_
    rintro _ ⟨μ, hμ, rfl⟩
    exact hle μ hμ
  · rw [infoCapacity_def]
    refine csSup_le ⟨channelMutualInfo (PMF.uniformFintype Bool) W,
        PMF.uniformFintype Bool, rfl⟩ ?_
    rintro _ ⟨p, rfl⟩
    rw [channelInfoCapacity_def]
    refine le_csSup hbdd ⟨p.toMeasure, inferInstance, ?_⟩
    rw [compProd_discreteChannelToKernel, toReal_mutualInfo_channelJointPMF]

end DiscreteBridge

/-! ### Binary Erasure Channel $\mathrm{BEC}(\varepsilon)$ -/

section BEC

private instance instMeasurableSingletonClassOptionBool :
    MeasurableSingletonClass (Option Bool) where
  measurableSet_singleton
    | none => Option.measurableSet_none
    | some b => by
        simpa using Option.measurableEmbedding_some.measurableSet_image.mpr
          (measurableSet_singleton b)

/-- Binary erasure channel $\mathrm{BEC}(\varepsilon)$ as a discrete channel
`Bool → PMF (Option Bool)`, where `none` denotes the erasure symbol `?` with probability
$\varepsilon$ and `some b` is the un-erased symbol `b` with probability $1 - \varepsilon$. -/
def binaryErasurePMF (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) : DiscreteChannel Bool (Option Bool) :=
  fun x ↦ PMF.ofFintype
    (fun y : Option Bool ↦
      match y with
      | none => ENNReal.ofReal ε
      | some b => if b = x then ENNReal.ofReal (1 - ε) else 0)
    (by
      have h1 : (1 - ε : ℝ) ≥ 0 := sub_nonneg.mpr hε1
      cases x <;> simp [Fintype.sum_option, ← ENNReal.ofReal_add hε0 h1])

/-- Definitional unfolding of `binaryErasurePMF`. -/
theorem binaryErasurePMF_def (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    binaryErasurePMF ε hε0 hε1 = fun x ↦ PMF.ofFintype
      (fun y : Option Bool ↦
        match y with
        | none => ENNReal.ofReal ε
        | some b => if b = x then ENNReal.ofReal (1 - ε) else 0)
      (by
        have h1 : (1 - ε : ℝ) ≥ 0 := sub_nonneg.mpr hε1
        cases x <;> simp [Fintype.sum_option, ← ENNReal.ofReal_add hε0 h1]) := by rfl

@[simp, grind =]
theorem binaryErasurePMF_apply_none (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (x : Bool) :
    binaryErasurePMF ε hε0 hε1 x none = ENNReal.ofReal ε := by rfl

@[simp, grind =]
theorem binaryErasurePMF_apply_some (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (x b : Bool) :
    binaryErasurePMF ε hε0 hε1 x (some b) =
      if b = x then ENNReal.ofReal (1 - ε) else 0 := by rfl

/-- Binary erasure channel $\mathrm{BEC}(\varepsilon)$ as a Markov kernel
`Kernel Bool (Option Bool)`. -/
def binaryErasureChannel (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) : Kernel Bool (Option Bool) :=
  discreteChannelToKernel (binaryErasurePMF ε hε0 hε1)

/-- Definitional unfolding of `binaryErasureChannel`. -/
theorem binaryErasureChannel_def (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    binaryErasureChannel ε hε0 hε1 =
      discreteChannelToKernel (binaryErasurePMF ε hε0 hε1) := by rfl

/-- `binaryErasureChannel ε hε0 hε1` is a Markov kernel. -/
scoped instance instIsMarkovKernelBinaryErasureChannel (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    IsMarkovKernel (binaryErasureChannel ε hε0 hε1) := by
  rw [binaryErasureChannel_def]; infer_instance

private def optionBoolNotEquiv : Option Bool ≃ᵐ Option Bool where
  toEquiv := Equiv.optionCongr ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩
  measurable_toFun := Option.measurable_iff.mpr Measurable.of_discrete
  measurable_invFun := Option.measurable_iff.mpr Measurable.of_discrete

/-- Every binary erasure channel $\mathrm{BEC}(\varepsilon)$ is a BMS channel. -/
theorem isBMSChannel_binaryErasureChannel (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    IsBMSChannel (binaryErasureChannel ε hε0 hε1) := by
  rw [isBMSChannel_iff]
  refine ⟨optionBoolNotEquiv, ?_, ?_⟩
  · rintro (_ | b) <;> simp [optionBoolNotEquiv]
  · rw [Measure.ext_iff_singleton]
    intro y
    rw [binaryErasureChannel_def, discreteChannelToKernel_apply, discreteChannelToKernel_apply,
      Measure.map_apply optionBoolNotEquiv.measurable (measurableSet_singleton y)]
    have hpre : optionBoolNotEquiv ⁻¹' {y} = {optionBoolNotEquiv y} := by
      ext z
      cases y <;> cases z <;> simp [optionBoolNotEquiv]
    rw [hpre, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    cases y <;> simp [optionBoolNotEquiv]

/-- Bhattacharyya parameter of $\mathrm{BEC}(\varepsilon)$:
$Z(\mathrm{BEC}(\varepsilon)) = \varepsilon$. -/
theorem bhattacharyyaParam_binaryErasureChannel (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    bhattacharyyaParam (binaryErasureChannel ε hε0 hε1) = ε := by
  rw [binaryErasureChannel_def, bhattacharyyaParam_discreteChannelToKernel,
    Fintype.sum_option, Fintype.sum_bool]
  simp [Real.sqrt_mul_self hε0, ENNReal.toReal_ofReal hε0]

/-- Symmetric capacity of $\mathrm{BEC}(\varepsilon)$:
$I(\mathrm{BEC}(\varepsilon)) = 1 - \varepsilon$. -/
theorem symmetricCapacity_binaryErasureChannel (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    symmetricCapacity (binaryErasureChannel ε hε0 hε1) = 1 - ε := by
  rw [binaryErasureChannel_def, symmetricCapacity_discreteChannelToKernel, channelMutualInfo_eq_sum]
  have hp : ∀ x : Bool, (PMF.uniformFintype Bool x).toReal = 1 / 2 := fun x ↦ by
    simp [PMF.uniformFintype_apply]
  have hout_none : (channelOutputPMF (PMF.uniformFintype Bool)
      (binaryErasurePMF ε hε0 hε1) none).toReal = ε := by
    rw [toReal_channelOutputPMF_apply, Fintype.sum_bool, hp true, hp false]
    simp [ENNReal.toReal_ofReal hε0]; ring
  have hout_some : ∀ b : Bool, (channelOutputPMF (PMF.uniformFintype Bool)
      (binaryErasurePMF ε hε0 hε1) (some b)).toReal = (1 - ε) / 2 := fun b ↦ by
    rw [toReal_channelOutputPMF_apply, Fintype.sum_bool, hp true, hp false]
    cases b <;> simp [ENNReal.toReal_ofReal (sub_nonneg.mpr hε1)] <;> ring
  simp_rw [Fintype.sum_bool, Fintype.sum_option, hp, hout_none, hout_some]
  rcases eq_or_lt_of_le hε0 with rfl | hε_pos
  · simp; ring
  · rcases eq_or_lt_of_le hε1 with rfl | hε_lt1
    · simp [Real.logb_one]
    · have hdiv1 : ε / ε = 1 := div_self hε_pos.ne'
      have hdiv2 : (1 - ε) / ((1 - ε) / 2) = 2 := by
        have h1e : 1 - ε ≠ 0 := (sub_pos.mpr hε_lt1).ne'
        field_simp
      simp [ENNReal.toReal_ofReal hε0, ENNReal.toReal_ofReal (sub_nonneg.mpr hε1),
        hdiv1, hdiv2, Real.logb_one]
      ring

/-- Shannon information capacity of $\mathrm{BEC}(\varepsilon)$:
$C(\mathrm{BEC}(\varepsilon)) = 1 - \varepsilon$. -/
theorem channelInfoCapacity_binaryErasureChannel (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    channelInfoCapacity (binaryErasureChannel ε hε0 hε1) = 1 - ε := by
  rw [← (isBMSChannel_binaryErasureChannel ε hε0 hε1).symmetricCapacity_eq_channelInfoCapacity,
    symmetricCapacity_binaryErasureChannel]

end BEC

/-! ### Binary Symmetric Channel $\mathrm{BSC}(\varepsilon)$ -/

section BSC

private def boolNotEquiv : Bool ≃ᵐ Bool where
  toEquiv := ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩
  measurable_toFun := Measurable.of_discrete
  measurable_invFun := Measurable.of_discrete

/-- Every binary symmetric channel $\mathrm{BSC}(\varepsilon)$
(lifted via `discreteChannelToKernel`) is a BMS channel. -/
theorem isBMSChannel_discreteChannelToKernel_binarySymmetricChannel (ε : ℝ) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) :
    IsBMSChannel (discreteChannelToKernel (binarySymmetricChannel ε hε0 hε1)) := by
  rw [isBMSChannel_iff]
  refine ⟨boolNotEquiv, Bool.not_not, ?_⟩
  rw [Measure.ext_iff_singleton]
  intro y
  rw [discreteChannelToKernel_apply, discreteChannelToKernel_apply,
    Measure.map_apply boolNotEquiv.measurable (measurableSet_singleton y)]
  have hpre : boolNotEquiv ⁻¹' {y} = {!y} := by
    ext x; cases x <;> cases y <;> simp [boolNotEquiv]
  rw [hpre, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    binarySymmetricChannel_apply, binarySymmetricChannel_apply]
  cases y <;> simp

/-- Bhattacharyya parameter of $\mathrm{BSC}(\varepsilon)$:
$Z(\mathrm{BSC}(\varepsilon)) = 2\sqrt{\varepsilon(1 - \varepsilon)}$. -/
theorem bhattacharyyaParam_discreteChannelToKernel_binarySymmetricChannel (ε : ℝ) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) :
    bhattacharyyaParam (discreteChannelToKernel (binarySymmetricChannel ε hε0 hε1)) =
      2 * Real.sqrt (ε * (1 - ε)) := by
  rw [bhattacharyyaParam_discreteChannelToKernel, Fintype.sum_bool]
  simp only [toReal_binarySymmetricChannel_apply, Bool.true_eq_false, Bool.false_eq_true,
    ↓reduceIte]
  rw [mul_comm (1 - ε) ε, ← two_mul]

/-- Symmetric capacity of $\mathrm{BSC}(\varepsilon)$:
$I(\mathrm{BSC}(\varepsilon)) = 1 - H_2(\varepsilon)$. -/
theorem symmetricCapacity_discreteChannelToKernel_binarySymmetricChannel (ε : ℝ) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) :
    symmetricCapacity (discreteChannelToKernel (binarySymmetricChannel ε hε0 hε1)) =
      1 - Real.qaryEntropyBase 2 ε := by
  rw [symmetricCapacity_discreteChannelToKernel,
    channelMutualInfo_uniformFintype_binarySymmetricChannel]

/-- Shannon information capacity of $\mathrm{BSC}(\varepsilon)$:
$C(\mathrm{BSC}(\varepsilon)) = 1 - H_2(\varepsilon)$. -/
theorem channelInfoCapacity_discreteChannelToKernel_binarySymmetricChannel (ε : ℝ) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) :
    channelInfoCapacity (discreteChannelToKernel (binarySymmetricChannel ε hε0 hε1)) =
      1 - Real.qaryEntropyBase 2 ε := by
  rw [channelInfoCapacity_discreteChannelToKernel, infoCapacity_binarySymmetricChannel]

end BSC

/-! ### Binary-Input Additive White Gaussian Noise Channel $\mathrm{BAWGNC}(v)$ on `ℝ` -/

section BAWGNC

/-- Binary-input additive white Gaussian noise channel $\mathrm{BAWGNC}(v)$ with antipodal
$\pm 1$ signaling (`false ↦ +1`, `true ↦ -1`) and noise variance `v : ℝ≥0`, represented as a
Markov kernel `Kernel Bool ℝ` via `ProbabilityTheory.gaussianReal`. -/
def binaryAWGNC (v : ℝ≥0) : Kernel Bool ℝ where
  toFun b := gaussianReal (if b then -1 else 1) v
  measurable' := Measurable.of_discrete

/-- Definitional unfolding of `binaryAWGNC`. -/
theorem binaryAWGNC_def (v : ℝ≥0) :
    binaryAWGNC v =
      ⟨fun b ↦ gaussianReal (if b then -1 else 1) v, Measurable.of_discrete⟩ := by rfl

@[simp, grind =]
theorem binaryAWGNC_apply (v : ℝ≥0) (b : Bool) :
    binaryAWGNC v b = gaussianReal (if b then -1 else 1) v := by rfl

/-- `binaryAWGNC v` is a Markov kernel for every variance `v : ℝ≥0`. -/
scoped instance instIsMarkovKernelBinaryAWGNC (v : ℝ≥0) : IsMarkovKernel (binaryAWGNC v) :=
  ⟨fun b ↦ by rw [binaryAWGNC_apply]; infer_instance⟩

private def negRealMeasEquiv : ℝ ≃ᵐ ℝ where
  toEquiv := Equiv.neg ℝ
  measurable_toFun := measurable_neg
  measurable_invFun := measurable_neg

/-- Every $\mathrm{BAWGNC}(v)$ channel is a BMS channel via negation $y \mapsto -y$ on `ℝ`. -/
theorem isBMSChannel_binaryAWGNC (v : ℝ≥0) : IsBMSChannel (binaryAWGNC v) := by
  rw [isBMSChannel_iff]
  refine ⟨negRealMeasEquiv, neg_neg, ?_⟩
  rw [binaryAWGNC_apply, binaryAWGNC_apply]
  change gaussianReal (-1) v = (gaussianReal 1 v).map (fun x : ℝ ↦ -x)
  exact gaussianReal_map_neg.symm

/-- Closed-form Bhattacharyya parameter of $\mathrm{BAWGNC}(v)$ for positive noise variance `v ≠ 0`:
$Z(\mathrm{BAWGNC}(v)) = e^{-1 / (2v)}$. -/
theorem bhattacharyyaParam_binaryAWGNC {v : ℝ≥0} (hv : v ≠ 0) :
    bhattacharyyaParam (binaryAWGNC v) = Real.exp (-1 / (2 * (v : ℝ))) := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have h0_ac : binaryAWGNC v false ≪ volume := gaussianReal_absolutelyContinuous 1 hv
  have h1_ac : binaryAWGNC v true ≪ volume := gaussianReal_absolutelyContinuous (-1) hv
  rw [bhattacharyyaParam_eq_integral_of_ac _ h0_ac h1_ac]
  have hrn0 : (fun y ↦ ((binaryAWGNC v false).rnDeriv volume y).toReal) =ᵐ[volume]
      gaussianPDFReal 1 v := by
    filter_upwards [rnDeriv_gaussianReal 1 v] with y hy
    rw [binaryAWGNC_apply, ite_eq_right Bool.false_ne_true, hy, toReal_gaussianPDF]
  have hrn1 : (fun y ↦ ((binaryAWGNC v true).rnDeriv volume y).toReal) =ᵐ[volume]
      gaussianPDFReal (-1) v := by
    filter_upwards [rnDeriv_gaussianReal (-1) v] with y hy
    rw [binaryAWGNC_apply, ite_eq_left rfl, hy, toReal_gaussianPDF]
  have hae : (fun y ↦ Real.sqrt (((binaryAWGNC v false).rnDeriv volume y).toReal *
        ((binaryAWGNC v true).rnDeriv volume y).toReal)) =ᵐ[volume]
      fun y ↦ Real.exp (-1 / (2 * (v : ℝ))) * gaussianPDFReal 0 v y := by
    filter_upwards [hrn0, hrn1] with y hy0 hy1
    rw [hy0, hy1, gaussianPDFReal_def, gaussianPDFReal_def, gaussianPDFReal_def]
    have hcoeff_nn : 0 ≤ (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ := by positivity
    have hprod : ((Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ *
          Real.exp (-(y - 1) ^ 2 / (2 * (v : ℝ)))) *
          ((Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ *
            Real.exp (-(y - (-1)) ^ 2 / (2 * (v : ℝ)))) =
        (Real.exp (-1 / (2 * (v : ℝ))) * ((Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ *
          Real.exp (-(y - 0) ^ 2 / (2 * (v : ℝ))))) ^ 2 := by
      have hexp1 : Real.exp (-(y - 1) ^ 2 / (2 * (v : ℝ))) *
          Real.exp (-(y - (-1)) ^ 2 / (2 * (v : ℝ))) =
          (Real.exp (-1 / (2 * (v : ℝ))) * Real.exp (-(y - 0) ^ 2 / (2 * (v : ℝ)))) ^ 2 := by
        rw [← Real.exp_add]
        conv_rhs => rw [sq, ← Real.exp_add, ← Real.exp_add]
        congr 1; field_simp; ring
      calc ((Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ *
            Real.exp (-(y - 1) ^ 2 / (2 * (v : ℝ)))) *
            ((Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ *
              Real.exp (-(y - (-1)) ^ 2 / (2 * (v : ℝ))))
          = ((Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹) ^ 2 *
              (Real.exp (-(y - 1) ^ 2 / (2 * (v : ℝ))) *
                Real.exp (-(y - (-1)) ^ 2 / (2 * (v : ℝ)))) := by ring
        _ = ((Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹) ^ 2 *
              (Real.exp (-1 / (2 * (v : ℝ))) * Real.exp (-(y - 0) ^ 2 / (2 * (v : ℝ)))) ^ 2 := by
              rw [hexp1]
        _ = (Real.exp (-1 / (2 * (v : ℝ))) * ((Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ *
              Real.exp (-(y - 0) ^ 2 / (2 * (v : ℝ))))) ^ 2 := by ring
    rw [hprod, Real.sqrt_sq (by positivity)]
  rw [integral_congr_ae hae, integral_const_mul, integral_gaussianPDFReal_eq_one 0 hv, mul_one]

/-- For every `v ≠ 0`, `0 < bhattacharyyaParam (binaryAWGNC v)`. -/
theorem bhattacharyyaParam_binaryAWGNC_pos {v : ℝ≥0} (hv : v ≠ 0) :
    0 < bhattacharyyaParam (binaryAWGNC v) := by
  rw [bhattacharyyaParam_binaryAWGNC hv]; exact Real.exp_pos _

/-- For every `v ≠ 0`, `bhattacharyyaParam (binaryAWGNC v) < 1`. -/
theorem bhattacharyyaParam_binaryAWGNC_lt_one {v : ℝ≥0} (hv : v ≠ 0) :
    bhattacharyyaParam (binaryAWGNC v) < 1 := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  rw [bhattacharyyaParam_binaryAWGNC hv, Real.exp_lt_one_iff]
  exact div_neg_of_neg_of_pos (by norm_num) (by positivity)

/-- For every `v ≠ 0`, `binaryAWGNC v` has strictly positive symmetric capacity. -/
theorem symmetricCapacity_binaryAWGNC_pos {v : ℝ≥0} (hv : v ≠ 0) :
    0 < symmetricCapacity (binaryAWGNC v) :=
  symmetricCapacity_pos_of_bhattacharyyaParam_lt_one (bhattacharyyaParam_binaryAWGNC_lt_one hv)

/-- For every `v ≠ 0`, `binaryAWGNC v` has symmetric capacity strictly less than `1`. -/
theorem symmetricCapacity_binaryAWGNC_lt_one {v : ℝ≥0} (hv : v ≠ 0) :
    symmetricCapacity (binaryAWGNC v) < 1 :=
  symmetricCapacity_lt_one_of_bhattacharyyaParam_pos (bhattacharyyaParam_binaryAWGNC_pos hv)

/-- For every `v : ℝ≥0`,
`symmetricCapacity (binaryAWGNC v) = channelInfoCapacity (binaryAWGNC v)`. -/
theorem symmetricCapacity_binaryAWGNC_eq_channelInfoCapacity (v : ℝ≥0) :
    symmetricCapacity (binaryAWGNC v) = channelInfoCapacity (binaryAWGNC v) :=
  (isBMSChannel_binaryAWGNC v).symmetricCapacity_eq_channelInfoCapacity

end BAWGNC

end Papers.arxiv_2012_13378

end
