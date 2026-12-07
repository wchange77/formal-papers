module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fubin Yan, Ruxuan Dong, Ruoxuan Shi, Duolei
   Wang, Kenneth W. Shum, "Aligning Information Theory and Formal Verification: A Lean
   Formalization of Rate-Distortion Theory", arXiv:2610.22404 (v1),
   https://arxiv.org/abs/2610.22404. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.RateDistortion.Duality
public import PaperLib.InformationTheory.ChannelCapacity.Converse

import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Rate-Distortion Theory: Core Definitions, Examples, and Canonical Bridges

Formal definitions of finite-alphabet information measures, single-letter expected distortion,
the information rate-distortion function $R_I(D)$, extremal distortion thresholds $D_{\min}$ and
$D_{\max}$, operational $(n, M)$ rate-distortion codes, code sequences, asymptotic expected
distortion, pointwise and asymptotic achievability, fidelity-criterion achievability, and
bridges to the canonical shared carriers in `PaperLib.InformationTheory`.

## Main declarations

- Information measures (Section 3): `shannonEntropy`, `jointEntropy`, `klDivergence`,
  `productPMF`, `mutualInformation`.
- Single-letter distortion and $R_I(D)$ (Section 4 & Section 2): `Distortion`,
  `expectedDistortionSingle`, `inducedJoint`, `rateDistortionFunction`, `dMin`, `dMax`,
  `rateDistortionFunction_attained`.
- Operational codes and achievability (Section 5 & Section 2): `Xblock`, `Yblock`, `Index`,
  `RateDistortionCode`, `distortionBound`, `blockDistortion`, `vectorDistortion`, `codeRate`,
  `codeRateBits`, `probBlock`, `iidBlockPMF`, `codeExpectedDistortion`, `CodeSequence`,
  `asymptoticDistortion`, `asymptoticRate`, `achievesDistortion`, `hasPointwiseRateBound`,
  `isAchievablePointwise`, `isAchievable`, `isAchievableFidelity`.
- Examples (Section 2): `mseDistortion`, `absDiffMatrix`, `exampleBinarySource`,
  `exampleBinaryDistortion`, `exampleBinarySource_dMax_eq`.

## Source correspondence

From `CIEIT2026.tex` (`arXiv:2610.22404v1`):
- Section 2: Definition 2.1 (`(n, M)` code), Eq. (1), Examples 2.1–2.2 (MSE & `2 × 3` matrix),
  Definition 2.2
  (, Eq. (2) ),
  Remark 2.1 (fidelity criterion); Section 2.1: Definition 2.3
  (, Eq. (3) ),
  Definition 2.4 ($D_{\max}$ and $D_{\min}$), Example 2.3 (binary $D_{\max} = 0.6$).
- Section 3: `shannonEntropy`, `jointEntropy`,
  `klDivergence`, `productPMF`, `mutualInformation`.
- Section 4: `Distortion`,
  `expectedDistortionSingle`, `inducedJoint`, `rateDistortionFunction`.
- Section 5: `Xblock`, `Yblock`, `Index`, `RateDistortionCode`,
  `blockDistortion`, `codeRate`, `probBlock`, `iidBlockPMF`, `codeExpectedDistortion`,
  `CodeSequence`, `asymptoticDistortion`, `achievesDistortion`, `hasPointwiseRateBound`,
  `isAchievablePointwise`.
- Section 6: `asymptoticRate`,
  `asymptoticRate_le_of_hasPointwiseRateBound`, `isAchievablePointwise_imp_isAchievable`,
  `rateDistortionFunction_attained`.

## Formalization Notes

None.
-/

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2610_22404

/-! ### Transparent block and distortion type abbreviations -/

section TransparentTypes

@[expose] public section

/-- Length-`n` source block type `Fin n → X`. -/
abbrev Xblock (n : ℕ) (X : Type*) : Type _ := Fin n → X

/-- Length-`n` reproduction block type `Fin n → Y`. -/
abbrev Yblock (n : ℕ) (Y : Type*) : Type _ := Fin n → Y

/-- Codeword index type `Fin M`. -/
abbrev Index (M : ℕ) : Type := Fin M

/-- Nonnegative real-valued single-letter distortion function `X → Y → NNReal`. -/
abbrev Distortion {X Y : Type*} : Type _ := X → Y → NNReal

/-- Deterministic `(n, M)` rate-distortion code consisting of an encoder and a decoder. -/
@[ext]
structure RateDistortionCode (X Y : Type*) (n M : ℕ) where
  /-- Encoder mapping length-`n` source blocks to codeword indices in `Fin M`. -/
  encoder : Xblock n X → Index M
  /-- Decoder mapping codeword indices in `Fin M` to length-`n` reproduction blocks. -/
  decoder : Index M → Yblock n Y

/-- Sequence of `(n + 1, M n)` rate-distortion codes indexed by `n : ℕ` with `0 < M n`. -/
@[ext]
structure CodeSequence (X Y : Type*) where
  /-- Codebook size at index `n` (corresponding to blocklength `n + 1`). -/
  M : ℕ → ℕ
  /-- Positivity of every codebook size `M n`. -/
  hM : ∀ n, 0 < M n
  /-- Code at index `n` with blocklength `n + 1` and codebook size `M n`. -/
  code : ∀ n, RateDistortionCode X Y (n + 1) (M n)

end

end TransparentTypes

public section

noncomputable section

/-! ### Section 3: Finite-alphabet information measures -/

section InformationMeasures

variable {X Y : Type*}

/-- Natural-base Shannon entropy of a probability mass function `P : PMF X` on a finite alphabet,
reusing `InformationTheory.pmfShannonEntropyReal`. -/
def shannonEntropy [Fintype X] (P : PMF X) : ℝ :=
  InformationTheory.pmfShannonEntropyReal P

/-- Definitional unfolding of `shannonEntropy`. -/
lemma shannonEntropy_def [Fintype X] (P : PMF X) :
    shannonEntropy P = InformationTheory.pmfShannonEntropyReal P := by rfl

/-- Sum formula `∑ x : X, Real.negMulLog (P x).toReal` for `shannonEntropy P`. -/
theorem shannonEntropy_eq_sum [Fintype X] (P : PMF X) :
    shannonEntropy P = ∑ x : X, Real.negMulLog (P x).toReal :=
  InformationTheory.pmfShannonEntropyReal_def P

/-- Nonnegativity of `shannonEntropy P`. -/
theorem shannonEntropy_nonneg [Fintype X] (P : PMF X) : 0 ≤ shannonEntropy P :=
  InformationTheory.pmfShannonEntropyReal_nonneg P

/-- Cardinality upper bound `shannonEntropy P ≤ Real.log (Fintype.card X)`. -/
theorem shannonEntropy_le_log_card [Fintype X] (P : PMF X) :
    shannonEntropy P ≤ Real.log (Fintype.card X) :=
  InformationTheory.pmfShannonEntropyReal_le_log_card P

/-- Joint Shannon entropy of a joint distribution `P_XY : PMF (X × Y)`. -/
def jointEntropy [Fintype X] [Fintype Y] (P_XY : PMF (X × Y)) : ℝ :=
  shannonEntropy P_XY

/-- Definitional unfolding of `jointEntropy`. -/
lemma jointEntropy_def [Fintype X] [Fintype Y] (P_XY : PMF (X × Y)) :
    jointEntropy P_XY = shannonEntropy P_XY := by rfl

/-- Kullback–Leibler divergence `D(P ‖ Q)` on `PMF X` using the discrete measurable space `⊤`. -/
def klDivergence (P Q : PMF X) : ℝ≥0∞ :=
  let _ : MeasurableSpace X := ⊤
  InformationTheory.klDiv P.toMeasure Q.toMeasure

/-- Definitional unfolding of `klDivergence`. -/
lemma klDivergence_def (P Q : PMF X) :
    klDivergence P Q =
      @InformationTheory.klDiv X ⊤ (@PMF.toMeasure X ⊤ P) (@PMF.toMeasure X ⊤ Q) := by rfl

/-- Self-divergence vanishes: `klDivergence P P = 0`. -/
@[simp]
theorem klDivergence_self (P : PMF X) : klDivergence P P = 0 := by
  let _ : MeasurableSpace X := ⊤
  exact InformationTheory.klDiv_self P.toMeasure

/-- Product distribution `P_X ⊗ P_Y` on `X × Y`. -/
def productPMF (P_X : PMF X) (P_Y : PMF Y) : PMF (X × Y) :=
  P_X.bind fun x ↦ P_Y.map fun y ↦ (x, y)

/-- Definitional unfolding of `productPMF`. -/
lemma productPMF_def (P_X : PMF X) (P_Y : PMF Y) :
    productPMF P_X P_Y = P_X.bind fun x ↦ P_Y.map fun y ↦ (x, y) := by rfl

/-- Pointwise evaluation `(productPMF P_X P_Y) (x, y) = P_X x * P_Y y`. -/
@[simp, grind =]
theorem productPMF_apply (P_X : PMF X) (P_Y : PMF Y) (x : X) (y : Y) :
    productPMF P_X P_Y (x, y) = P_X x * P_Y y :=
  InformationTheory.channelJointPMF_apply P_X (fun _ ↦ P_Y) x y

/-- First marginal of `productPMF P_X P_Y`. -/
@[simp]
theorem map_fst_productPMF (P_X : PMF X) (P_Y : PMF Y) :
    (productPMF P_X P_Y).map Prod.fst = P_X :=
  InformationTheory.map_fst_channelJointPMF P_X (fun _ ↦ P_Y)

/-- Second marginal of `productPMF P_X P_Y`. -/
@[simp]
theorem map_snd_productPMF (P_X : PMF X) (P_Y : PMF Y) :
    (productPMF P_X P_Y).map Prod.snd = P_Y := by
  rw [productPMF_def, PMF.map_bind]
  have hrow : (fun x : X ↦ (P_Y.map fun y ↦ (x, y)).map Prod.snd) = fun _ ↦ P_Y := by
    funext x
    rw [PMF.map_comp, show Prod.snd ∘ (fun y : Y ↦ (x, y)) = id from rfl, PMF.map_id]
  rw [hrow, PMF.bind_const]

/-- Mutual information $I(X; Y) = D(P_{XY} \Vert P_X \otimes P_Y)$ in `ENNReal`. -/
def mutualInformation (P_XY : PMF (X × Y)) : ℝ≥0∞ :=
  klDivergence P_XY (productPMF (P_XY.map Prod.fst) (P_XY.map Prod.snd))

/-- Definitional unfolding of `mutualInformation`. -/
lemma mutualInformation_def (P_XY : PMF (X × Y)) :
    mutualInformation P_XY =
      klDivergence P_XY (productPMF (P_XY.map Prod.fst) (P_XY.map Prod.snd)) := by rfl

private lemma toMeasure_productPMF_top [Finite X] [Finite Y]
    (P_X : PMF X) (P_Y : PMF Y) :
    let _ : MeasurableSpace X := ⊤
    let _ : MeasurableSpace Y := ⊤
    (productPMF P_X P_Y).toMeasure = P_X.toMeasure.prod P_Y.toMeasure := by
  let _ : MeasurableSpace X := ⊤
  let _ : MeasurableSpace Y := ⊤
  have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
  let _ : Fintype X := Fintype.ofFinite X
  let _ : Fintype Y := Fintype.ofFinite Y
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  rw [(productPMF P_X P_Y).toMeasure_apply (hs.prod ht),
    P_X.toMeasure_apply hs, P_Y.toMeasure_apply ht,
    tsum_fintype, tsum_fintype, tsum_fintype, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hx : x ∈ s <;> by_cases hy : y ∈ t <;> simp [hx, hy]

/-- Bridge equating `mutualInformation P_XY` with `InformationTheory.mutualInfo` on `P_XY.toMeasure`
under discrete measurable spaces on finite alphabets `X` and `Y`. -/
theorem mutualInformation_eq_mutualInfo [Finite X] [Finite Y] (P_XY : PMF (X × Y)) :
    let _ : MeasurableSpace X := ⊤
    let _ : MeasurableSpace Y := ⊤
    mutualInformation P_XY = InformationTheory.mutualInfo P_XY.toMeasure := by
  let _ : MeasurableSpace X := ⊤
  let _ : MeasurableSpace Y := ⊤
  have _ : DiscreteMeasurableSpace X := ⟨fun _ ↦ trivial⟩
  have _ : DiscreteMeasurableSpace Y := ⟨fun _ ↦ trivial⟩
  have hmXY : (⊤ : MeasurableSpace (X × Y)) = Prod.instMeasurableSpace := by
    ext s; exact ⟨fun _ ↦ MeasurableSet.of_discrete, fun _ ↦ trivial⟩
  have hfst : P_XY.toMeasure.fst = (P_XY.map Prod.fst).toMeasure := by
    rw [Measure.fst, PMF.toMeasure_map _ _ measurable_fst]
  have hsnd : P_XY.toMeasure.snd = (P_XY.map Prod.snd).toMeasure := by
    rw [Measure.snd, PMF.toMeasure_map _ _ measurable_snd]
  have hkl :
      @InformationTheory.klDiv (X × Y) ⊤ (@PMF.toMeasure (X × Y) ⊤ P_XY)
          (@PMF.toMeasure (X × Y) ⊤
            (productPMF (P_XY.map Prod.fst) (P_XY.map Prod.snd))) =
        InformationTheory.klDiv P_XY.toMeasure
          (productPMF (P_XY.map Prod.fst) (P_XY.map Prod.snd)).toMeasure := by
    generalize (⊤ : MeasurableSpace (X × Y)) = m at hmXY ⊢
    subst hmXY; rfl
  rw [mutualInformation_def, klDivergence_def, hkl, toMeasure_productPMF_top, ← hfst, ← hsnd,
    ← InformationTheory.mutualInfo_def]

/-- On finite alphabets `X` and `Y`, `mutualInformation P_XY` is always finite. -/
theorem mutualInformation_ne_top [Finite X] [Finite Y] (P_XY : PMF (X × Y)) :
    mutualInformation P_XY ≠ ⊤ := by
  let _ : MeasurableSpace X := ⊤
  let _ : MeasurableSpace Y := ⊤
  have _ : DiscreteMeasurableSpace X := ⟨fun _ ↦ trivial⟩
  have _ : DiscreteMeasurableSpace Y := ⟨fun _ ↦ trivial⟩
  rw [mutualInformation_eq_mutualInfo]
  exact InformationTheory.mutualInfo_ne_top_of_fintype P_XY.toMeasure

end InformationMeasures

/-! ### Section 4: Single-letter distortion, induced joint law, and rate-distortion function -/

section SingleLetterRateDistortion

variable {X Y : Type*}

/-- Real-valued distortion function `fun x y ↦ (d x y : ℝ)` associated to `d : Distortion`. -/
def distortionToReal (d : Distortion (X := X) (Y := Y)) : X → Y → ℝ :=
  fun x y ↦ (d x y : ℝ)

/-- Evaluation lemma for `distortionToReal`. -/
@[simp, grind =]
lemma distortionToReal_apply (d : Distortion (X := X) (Y := Y)) (x : X) (y : Y) :
    distortionToReal d x y = (d x y : ℝ) := by rfl

/-- Single-letter expected distortion $\mathbb{E}_{P,W}[d(X,Y)]$ in `ENNReal`. -/
def expectedDistortionSingle [Fintype X] [Fintype Y]
    (P : PMF X) (W : X → PMF Y) (d : Distortion (X := X) (Y := Y)) : ℝ≥0∞ :=
  ∑ x : X, P x * (∑ y : Y, W x y * (d x y : ℝ≥0∞))

/-- Definitional unfolding of `expectedDistortionSingle`. -/
lemma expectedDistortionSingle_def [Fintype X] [Fintype Y]
    (P : PMF X) (W : X → PMF Y) (d : Distortion (X := X) (Y := Y)) :
    expectedDistortionSingle P W d =
      ∑ x : X, P x * (∑ y : Y, W x y * (d x y : ℝ≥0∞)) := by rfl

/-- `expectedDistortionSingle` is always finite on finite alphabets. -/
theorem expectedDistortionSingle_ne_top [Fintype X] [Fintype Y]
    (P : PMF X) (W : X → PMF Y) (d : Distortion (X := X) (Y := Y)) :
    expectedDistortionSingle P W d ≠ ⊤ := by
  rw [expectedDistortionSingle_def]
  exact ENNReal.sum_ne_top.mpr fun x _ ↦
    ENNReal.mul_ne_top (P.apply_ne_top x)
      (ENNReal.sum_ne_top.mpr fun y _ ↦
        ENNReal.mul_ne_top ((W x).apply_ne_top y) ENNReal.coe_ne_top)

/-- Bridge equating `expectedDistortionSingle P W d` with `ENNReal.ofReal` of the canonical
`InformationTheory.expectedDistortion P W (distortionToReal d)`. -/
theorem expectedDistortionSingle_eq_ofReal [Fintype X] [Fintype Y]
    (P : PMF X) (W : X → PMF Y) (d : Distortion (X := X) (Y := Y)) :
    expectedDistortionSingle P W d =
      ENNReal.ofReal (InformationTheory.expectedDistortion P W (distortionToReal d)) := by
  rw [expectedDistortionSingle_def, InformationTheory.expectedDistortion_def]
  have hrow : ∀ x : X, P x * (∑ y : Y, W x y * (d x y : ℝ≥0∞)) =
      ENNReal.ofReal (∑ y : Y, (P x).toReal * (W x y).toReal * (d x y : ℝ)) := fun x ↦ by
    rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg]
    · refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [← mul_assoc, ENNReal.ofReal_mul (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg),
        ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (P.apply_ne_top x),
        ENNReal.ofReal_toReal ((W x).apply_ne_top y), ENNReal.ofReal_coe_nnreal]
    · intro y _; exact mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (d x y).2
  simp_rw [hrow]
  rw [← ENNReal.ofReal_sum_of_nonneg]
  · refine congrArg ENNReal.ofReal
      (Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ rfl)
  · intro x _; exact Finset.sum_nonneg fun y _ ↦
      mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (d x y).2

/-- Joint distribution $P_{XY}(x, y) = P(x) W(y \mid x)$ induced by source `P` and test channel
`W`, reusing `InformationTheory.channelJointPMF`. -/
def inducedJoint (P : PMF X) (W : X → PMF Y) : PMF (X × Y) :=
  InformationTheory.channelJointPMF P W

/-- Definitional unfolding of `inducedJoint`. -/
lemma inducedJoint_def (P : PMF X) (W : X → PMF Y) :
    inducedJoint P W = InformationTheory.channelJointPMF P W := by rfl

/-- Pointwise evaluation `(inducedJoint P W) (x, y) = P x * W x y`. -/
@[simp, grind =]
theorem inducedJoint_apply (P : PMF X) (W : X → PMF Y) (x : X) (y : Y) :
    inducedJoint P W (x, y) = P x * W x y :=
  InformationTheory.channelJointPMF_apply P W x y

/-- First marginal of `inducedJoint P W` recovers `P`. -/
@[simp]
theorem map_fst_inducedJoint (P : PMF X) (W : X → PMF Y) :
    (inducedJoint P W).map Prod.fst = P :=
  InformationTheory.map_fst_channelJointPMF P W

/-- Second marginal of `inducedJoint P W` equals `InformationTheory.channelOutputPMF P W`. -/
@[simp]
theorem map_snd_inducedJoint (P : PMF X) (W : X → PMF Y) :
    (inducedJoint P W).map Prod.snd = InformationTheory.channelOutputPMF P W :=
  InformationTheory.map_snd_channelJointPMF P W

/-- Bridge equating `mutualInformation (inducedJoint P W)` with `ENNReal.ofReal` of
`InformationTheory.channelMutualInfoNat P W`. -/
theorem mutualInformation_inducedJoint_eq_ofReal [Fintype X] [Fintype Y]
    (P : PMF X) (W : X → PMF Y) :
    mutualInformation (inducedJoint P W) =
      ENNReal.ofReal (InformationTheory.channelMutualInfoNat P W) := by
  let _ : MeasurableSpace X := ⊤
  let _ : MeasurableSpace Y := ⊤
  have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
  rw [mutualInformation_eq_mutualInfo, inducedJoint_def,
    ← InformationTheory.toReal_mutualInfo_channelJointPMF_eq_channelMutualInfoNat P W,
    ENNReal.ofReal_toReal (InformationTheory.mutualInfo_ne_top_of_fintype _)]

/-- Information rate-distortion function $R_I(D)$ in `ENNReal` over test channels `W : X → PMF Y`
achieving single-letter expected distortion at most `D`. -/
def rateDistortionFunction [Fintype X] [Fintype Y]
    (P : PMF X) (d : Distortion (X := X) (Y := Y)) (D : ℝ≥0∞) : ℝ≥0∞ :=
  sInf { r : ℝ≥0∞ | ∃ W : X → PMF Y,
    expectedDistortionSingle P W d ≤ D ∧ mutualInformation (inducedJoint P W) = r }

/-- Definitional unfolding of `rateDistortionFunction`. -/
lemma rateDistortionFunction_def [Fintype X] [Fintype Y]
    (P : PMF X) (d : Distortion (X := X) (Y := Y)) (D : ℝ≥0∞) :
    rateDistortionFunction P d D =
      sInf { r : ℝ≥0∞ | ∃ W : X → PMF Y,
        expectedDistortionSingle P W d ≤ D ∧ mutualInformation (inducedJoint P W) = r } := by rfl

/-- Any distortion-`D`-feasible test channel `W` upper-bounds `rateDistortionFunction P d D`. -/
theorem rateDistortionFunction_le_of_le [Fintype X] [Fintype Y]
    {P : PMF X} {d : Distortion (X := X) (Y := Y)} {D : ℝ≥0∞} {W : X → PMF Y}
    (hW : expectedDistortionSingle P W d ≤ D) :
    rateDistortionFunction P d D ≤ mutualInformation (inducedJoint P W) :=
  sInf_le ⟨W, hW, rfl⟩

/-- Lower-bound criterion for `rateDistortionFunction P d D`. -/
theorem le_rateDistortionFunction [Fintype X] [Fintype Y]
    {P : PMF X} {d : Distortion (X := X) (Y := Y)} {D r : ℝ≥0∞}
    (hr : ∀ W : X → PMF Y,
      expectedDistortionSingle P W d ≤ D → r ≤ mutualInformation (inducedJoint P W)) :
    r ≤ rateDistortionFunction P d D :=
  le_sInf fun _ ⟨W, hW, h⟩ ↦ h ▸ hr W hW

/-- `rateDistortionFunction P d` is antitone in `D : ℝ≥0∞`. -/
theorem rateDistortionFunction_anti [Fintype X] [Fintype Y]
    (P : PMF X) (d : Distortion (X := X) (Y := Y)) :
    Antitone (rateDistortionFunction P d) := fun _ _ hD ↦
  sInf_le_sInf fun _ ⟨W, hW, hr⟩ ↦ ⟨W, hW.trans hD, hr⟩

/-- `rateDistortionFunction P d D = ⊤` iff every test channel has distortion strictly greater than
`D`. -/
theorem rateDistortionFunction_eq_top_iff [Fintype X] [Fintype Y]
    (P : PMF X) (d : Distortion (X := X) (Y := Y)) (D : ℝ≥0∞) :
    rateDistortionFunction P d D = ⊤ ↔
      ∀ W : X → PMF Y, D < expectedDistortionSingle P W d := by
  refine ⟨fun htop W ↦ by_contra fun hW ↦ (lt_irrefl (⊤ : ℝ≥0∞)) ?_, fun hinf ↦ ?_⟩
  · have hlt : rateDistortionFunction P d D < ⊤ :=
      (rateDistortionFunction_le_of_le (not_lt.mp hW)).trans_lt
        (lt_top_iff_ne_top.mpr (mutualInformation_ne_top _))
    rwa [htop] at hlt
  · rw [rateDistortionFunction_def, show {r : ℝ≥0∞ | ∃ W : X → PMF Y,
        expectedDistortionSingle P W d ≤ D ∧ mutualInformation (inducedJoint P W) = r} = ∅ by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      exact fun W hW _ ↦ (hinf W).not_ge hW, sInf_empty]

/-- When `Y` is nonempty, `rateDistortionFunction P d ⊤ = 0`. -/
@[simp]
theorem rateDistortionFunction_top [Fintype X] [Fintype Y] [Nonempty Y]
    (P : PMF X) (d : Distortion (X := X) (Y := Y)) :
    rateDistortionFunction P d ⊤ = 0 := by
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  let W₀ : X → PMF Y := fun _ ↦ PMF.pure y₀
  have hmi0 : mutualInformation (inducedJoint P W₀) = 0 := by
    rw [mutualInformation_inducedJoint_eq_ofReal,
      InformationTheory.channelMutualInfoNat_eq_sub_pmfShannonEntropyReal]
    have hout : InformationTheory.channelOutputPMF P W₀ = PMF.pure y₀ := by
      ext y; simp [InformationTheory.channelOutputPMF_def, W₀]
    rw [hout, InformationTheory.pmfShannonEntropyReal_pure]
    simp [W₀]
  exact le_antisymm ((rateDistortionFunction_le_of_le le_top).trans_eq hmi0) bot_le

/-- Bridge equating `rateDistortionFunction P d D` with
`ENNReal.ofReal (InformationTheory.rateDistortion P (distortionToReal d) D.toReal)` for finite
distortion thresholds `D ≠ ⊤` whenever a feasible channel exists. -/
theorem rateDistortionFunction_eq_ofReal_rateDistortion [Fintype X] [Fintype Y]
    (P : PMF X) (d : Distortion (X := X) (Y := Y)) {D : ℝ≥0∞} (hD : D ≠ ⊤)
    (hfeas : (InformationTheory.rdFeasibleChannels P (distortionToReal d) D.toReal).Nonempty) :
    rateDistortionFunction P d D =
      ENNReal.ofReal (InformationTheory.rateDistortion P (distortionToReal d) D.toReal) := by
  have hiff : ∀ W : X → PMF Y,
      expectedDistortionSingle P W d ≤ D ↔
        W ∈ InformationTheory.rdFeasibleChannels P (distortionToReal d) D.toReal := by
    intro W
    rw [expectedDistortionSingle_eq_ofReal, InformationTheory.mem_rdFeasibleChannels_iff]
    exact ENNReal.ofReal_le_iff_le_toReal hD
  obtain ⟨W₀, hW₀_feas, hW₀_eq⟩ := InformationTheory.rateDistortion_attained hfeas
  refine le_antisymm ?_ (le_rateDistortionFunction fun W hW ↦ ?_)
  · exact (rateDistortionFunction_le_of_le ((hiff W₀).mpr hW₀_feas)).trans_eq <| by
      rw [mutualInformation_inducedJoint_eq_ofReal, hW₀_eq]
  · rw [mutualInformation_inducedJoint_eq_ofReal]
    exact ENNReal.ofReal_le_ofReal
      (InformationTheory.rateDistortion_le_of_mem_rdFeasibleChannels ((hiff W).mp hW))

/-- Compact simplex attainment for `rateDistortionFunction`: whenever
`rateDistortionFunction P d D ≠ ⊤`, there exists a feasible test channel `W` attaining
`rateDistortionFunction P d D`. -/
theorem rateDistortionFunction_attained [Fintype X] [Fintype Y]
    (P : PMF X) (d : Distortion (X := X) (Y := Y)) {D : ℝ≥0∞}
    (hfin : rateDistortionFunction P d D ≠ ⊤) :
    ∃ W : X → PMF Y,
      expectedDistortionSingle P W d ≤ D ∧
        mutualInformation (inducedJoint P W) = rateDistortionFunction P d D := by
  have hex : ∃ W : X → PMF Y, expectedDistortionSingle P W d ≤ D := by
    by_contra hnone; push Not at hnone
    exact hfin ((rateDistortionFunction_eq_top_iff P d D).mpr hnone)
  obtain ⟨W₁, hW₁⟩ := hex
  have hY : Nonempty Y := ⟨(W₁ (P.support_nonempty.choose)).support_nonempty.choose⟩
  rcases eq_or_ne D ⊤ with rfl | hDtop
  · refine ⟨fun _ ↦ PMF.pure hY.some, le_top, ?_⟩
    rw [rateDistortionFunction_top, mutualInformation_inducedJoint_eq_ofReal,
      InformationTheory.channelMutualInfoNat_eq_sub_pmfShannonEntropyReal]
    have hout : InformationTheory.channelOutputPMF P (fun _ : X ↦ PMF.pure hY.some) =
        PMF.pure hY.some := by ext y; simp [InformationTheory.channelOutputPMF_def]
    rw [hout, InformationTheory.pmfShannonEntropyReal_pure]
    simp
  · have hfeas :
        (InformationTheory.rdFeasibleChannels P (distortionToReal d) D.toReal).Nonempty := by
      refine ⟨W₁, ?_⟩
      rw [InformationTheory.mem_rdFeasibleChannels_iff]
      rw [expectedDistortionSingle_eq_ofReal] at hW₁
      have h1 := ENNReal.toReal_mono hDtop hW₁
      rwa [ENNReal.toReal_ofReal
        (InformationTheory.expectedDistortion_nonneg P W₁ (d := distortionToReal d)
          (fun x y ↦ (d x y).2))] at h1
    obtain ⟨W₀, hW₀_feas, hW₀_eq⟩ := InformationTheory.rateDistortion_attained hfeas
    refine ⟨W₀, ?_, ?_⟩
    · rw [expectedDistortionSingle_eq_ofReal]
      calc ENNReal.ofReal (InformationTheory.expectedDistortion P W₀ (distortionToReal d))
          ≤ ENNReal.ofReal D.toReal := ENNReal.ofReal_le_ofReal hW₀_feas
        _ = D := ENNReal.ofReal_toReal hDtop
    · rw [rateDistortionFunction_eq_ofReal_rateDistortion P d hDtop hfeas,
        mutualInformation_inducedJoint_eq_ofReal, hW₀_eq]

/-- Smallest attainable single-letter average distortion $D_{\min} = \sum_x P(x) \min_y d(x, y)$. -/
def dMin [Fintype X] (P : PMF X) (d : Distortion (X := X) (Y := Y)) : ℝ :=
  ∑ x : X, (P x).toReal * sInf (Set.range fun y : Y ↦ (d x y : ℝ))

/-- Definitional unfolding of `dMin`. -/
lemma dMin_def [Fintype X] (P : PMF X) (d : Distortion (X := X) (Y := Y)) :
    dMin P d = ∑ x : X, (P x).toReal * sInf (Set.range fun y : Y ↦ (d x y : ℝ)) := by rfl

/-- Least zero-rate expected distortion $D_{\max} = \min_{y} \sum_x P(x) d(x, y)$. -/
def dMax [Fintype X] (P : PMF X) (d : Distortion (X := X) (Y := Y)) : ℝ :=
  sInf (Set.range fun y : Y ↦ ∑ x : X, (P x).toReal * (d x y : ℝ))

/-- Definitional unfolding of `dMax`. -/
lemma dMax_def [Fintype X] (P : PMF X) (d : Distortion (X := X) (Y := Y)) :
    dMax P d = sInf (Set.range fun y : Y ↦ ∑ x : X, (P x).toReal * (d x y : ℝ)) := by rfl

/-- Nonnegativity of `dMin P d`. -/
theorem dMin_nonneg [Fintype X]
    (P : PMF X) (d : Distortion (X := X) (Y := Y)) : 0 ≤ dMin P d := by
  rw [dMin_def]
  refine Finset.sum_nonneg fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg ?_
  exact Real.sInf_nonneg fun _ ⟨y, hy⟩ ↦ hy ▸ (d x y).2

/-- Nonnegativity of `dMax P d`. -/
theorem dMax_nonneg [Fintype X]
    (P : PMF X) (d : Distortion (X := X) (Y := Y)) : 0 ≤ dMax P d := by
  rw [dMax_def]
  exact Real.sInf_nonneg fun _ ⟨y, hy⟩ ↦ hy ▸
    Finset.sum_nonneg fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg (d x y).2

end SingleLetterRateDistortion

/-! ### Section 2 / 2.1: Concrete Examples (Examples 2.1–2.3) -/

section ConcreteExamples

/-- Mean-squared error distortion `d(x, y) = (x - y)^2` on `ℝ`. -/
def mseDistortion (x y : ℝ) : ℝ≥0 := ⟨(x - y) ^ 2, sq_nonneg _⟩

/-- Evaluation lemma for `mseDistortion`. -/
@[simp, grind =]
lemma coe_mseDistortion (x y : ℝ) : (mseDistortion x y : ℝ) = (x - y) ^ 2 := by rfl

/-- Sum of per-letter `mseDistortion` equals squared Euclidean distance on
`EuclideanSpace ℝ (Fin n)`. -/
theorem sum_mseDistortion_eq_dist_sq (n : ℕ) (x y : Fin n → ℝ) :
    ∑ k : Fin n, (mseDistortion (x k) (y k) : ℝ) =
      dist (WithLp.toLp 2 x) (WithLp.toLp 2 y) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [Real.dist_eq, sq_abs]

/-- $2 \times 3$ absolute-difference distortion matrix for $\mathcal{X} = \{0, 2\}$ and
$\hat{\mathcal{X}} = \{0, 1, 2\}$. -/
def absDiffMatrix : Matrix (Fin 2) (Fin 3) ℝ≥0 :=
  Matrix.of fun i j ↦
    let xv : Fin 2 → ℝ≥0 := ![0, 2]
    let yv : Fin 3 → ℝ≥0 := ![0, 1, 2]
    ⟨|(xv i : ℝ) - (yv j : ℝ)|, abs_nonneg _⟩

/-- Every entry of `absDiffMatrix` equals `|x_i - y_j|`. -/
theorem absDiffMatrix_eq (i : Fin 2) (j : Fin 3) :
    let xv : Fin 2 → ℝ := ![0, 2]
    let yv : Fin 3 → ℝ := ![0, 1, 2]
    (absDiffMatrix i j : ℝ) = |xv i - yv j| := by
  change |((![(0 : ℝ≥0), 2] i : ℝ≥0) : ℝ) - ((![(0 : ℝ≥0), 1, 2] j : ℝ≥0) : ℝ)| = _
  fin_cases i <;> fin_cases j <;> norm_num

/-- Binary discrete memoryless source `(p(0), p(1)) = (0.3, 0.7)` on `Fin 2`. -/
def exampleBinarySource : PMF (Fin 2) :=
  PMF.ofFintype (fun i : Fin 2 ↦ if i = 0 then ENNReal.ofReal (3 / 10) else ENNReal.ofReal (7 / 10))
    (by
      rw [Fin.sum_univ_two]
      simp only [Fin.isValue, ↓reduceIte, one_ne_zero]
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num)

/-- Pointwise evaluation of `exampleBinarySource`. -/
@[simp, grind =]
lemma exampleBinarySource_apply (i : Fin 2) :
    exampleBinarySource i =
      if i = 0 then ENNReal.ofReal (3 / 10) else ENNReal.ofReal (7 / 10) := by
  rw [exampleBinarySource, PMF.ofFintype_apply]

/-- Asymmetric $2 \times 2$ single-letter distortion matrix `[[0, 2], [3, 0]]` on `Fin 2`. -/
def exampleBinaryDistortion : Distortion (X := Fin 2) (Y := Fin 2)
  | 0, 0 => 0
  | 0, 1 => 2
  | 1, 0 => 3
  | 1, 1 => 0

/-- Pointwise evaluation of `exampleBinaryDistortion`. -/
@[simp, grind =]
lemma exampleBinaryDistortion_apply (x y : Fin 2) :
    exampleBinaryDistortion x y =
      if x = 0 then (if y = 0 then 0 else 2) else (if y = 0 then 3 else 0) := by
  fin_cases x <;> fin_cases y <;> rfl

/-- Evaluation of `dMax` on the binary source `exampleBinarySource` gives `6 / 10`. -/
theorem exampleBinarySource_dMax_eq :
    dMax exampleBinarySource exampleBinaryDistortion = 6 / 10 := by
  rw [dMax_def]
  have hval0 : (∑ x : Fin 2, (exampleBinarySource x).toReal *
      (exampleBinaryDistortion x 0 : ℝ)) = 21 / 10 := by
    rw [Fin.sum_univ_two]
    simp [exampleBinarySource, exampleBinaryDistortion]
    norm_num
  have hval1 : (∑ x : Fin 2, (exampleBinarySource x).toReal *
      (exampleBinaryDistortion x 1 : ℝ)) = 6 / 10 := by
    rw [Fin.sum_univ_two]
    simp [exampleBinarySource, exampleBinaryDistortion]
    norm_num
  have hset : Set.range (fun y : Fin 2 ↦ ∑ x : Fin 2,
      (exampleBinarySource x).toReal * (exampleBinaryDistortion x y : ℝ)) =
      {21 / 10, 6 / 10} := by
    ext r; simp only [Set.mem_range, Fin.exists_fin_two, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro (rfl | rfl)
      · left; exact hval0
      · right; exact hval1
    · rintro (rfl | rfl)
      · left; exact hval0
      · right; exact hval1
  rw [hset]
  refine le_antisymm (csInf_le (BddBelow.insert _ (bddBelow_singleton)) (by simp)) ?_
  refine le_csInf (Set.insert_nonempty _ _) ?_
  rintro r (rfl | rfl) <;> norm_num

end ConcreteExamples

/-! ### Section 5: Operational rate-distortion codes, block distortion, and achievability -/

section OperationalFormulation

variable {X Y : Type*}

/-- Uniform upper bound on a single-letter distortion function over finite alphabets `X` and `Y`. -/
def distortionBound [Fintype X] [Fintype Y] (d : Distortion (X := X) (Y := Y)) : ℝ≥0 :=
  Finset.univ.sup fun p : X × Y ↦ d p.1 p.2

/-- Definitional unfolding of `distortionBound`. -/
lemma distortionBound_def [Fintype X] [Fintype Y] (d : Distortion (X := X) (Y := Y)) :
    distortionBound d = Finset.univ.sup fun p : X × Y ↦ d p.1 p.2 := by rfl

/-- Every single-letter distortion value `d x y` is bounded by `distortionBound d`. -/
theorem le_distortionBound [Fintype X] [Fintype Y]
    (d : Distortion (X := X) (Y := Y)) (x : X) (y : Y) :
    d x y ≤ distortionBound d :=
  Finset.le_sup (f := fun p : X × Y ↦ d p.1 p.2) (Finset.mem_univ (x, y))

/-- Unnormalized block distortion $\sum_{i=1}^n d(x_i, y_i)$ summing coordinate distortions. -/
def vectorDistortion {n : ℕ} (d : Distortion (X := X) (Y := Y))
    (x : Xblock n X) (y : Yblock n Y) : ℝ≥0∞ :=
  ∑ i : Fin n, (d (x i) (y i) : ℝ≥0∞)

/-- Definitional unfolding of `vectorDistortion`. -/
lemma vectorDistortion_def {n : ℕ} (d : Distortion (X := X) (Y := Y))
    (x : Xblock n X) (y : Yblock n Y) :
    vectorDistortion d x y = ∑ i : Fin n, (d (x i) (y i) : ℝ≥0∞) := by rfl

/-- Normalized per-letter block distortion $\frac{1}{n} \sum_{i=1}^n d(x_i, y_i)$. -/
def blockDistortion (n : ℕ) (_hn : 0 < n) (d : Distortion (X := X) (Y := Y))
    (x : Xblock n X) (y : Yblock n Y) : ℝ≥0∞ :=
  (∑ i : Fin n, (d (x i) (y i) : ℝ≥0∞)) / n

/-- Definitional unfolding of `blockDistortion`. -/
lemma blockDistortion_def (n : ℕ) (hn : 0 < n) (d : Distortion (X := X) (Y := Y))
    (x : Xblock n X) (y : Yblock n Y) :
    blockDistortion n hn d x y = (∑ i : Fin n, (d (x i) (y i) : ℝ≥0∞)) / n := by rfl

/-- `blockDistortion` equals `vectorDistortion / n`. -/
theorem blockDistortion_eq_vectorDistortion_div (n : ℕ) (hn : 0 < n)
    (d : Distortion (X := X) (Y := Y)) (x : Xblock n X) (y : Yblock n Y) :
    blockDistortion n hn d x y = vectorDistortion d x y / n := by rfl

/-- `blockDistortion` is finite whenever `0 < n`. -/
theorem blockDistortion_ne_top (n : ℕ) (hn : 0 < n) (d : Distortion (X := X) (Y := Y))
    (x : Xblock n X) (y : Yblock n Y) :
    blockDistortion n hn d x y ≠ ⊤ := by
  rw [blockDistortion_def]
  exact ENNReal.div_ne_top (ENNReal.sum_ne_top.mpr fun _ _ ↦ ENNReal.coe_ne_top)
    (Nat.cast_ne_zero.mpr hn.ne')

/-- Real-valued expression `(blockDistortion n hn d x y).toReal = (∑ i, (d (x i) (y i) : ℝ)) / n`.
-/
theorem toReal_blockDistortion (n : ℕ) (hn : 0 < n) (d : Distortion (X := X) (Y := Y))
    (x : Xblock n X) (y : Yblock n Y) :
    (blockDistortion n hn d x y).toReal =
      (∑ i : Fin n, (d (x i) (y i) : ℝ)) / (n : ℝ) := by
  rw [blockDistortion_def, ENNReal.toReal_div,
    ENNReal.toReal_sum fun _ _ ↦ ENNReal.coe_ne_top, ENNReal.toReal_natCast]
  simp only [ENNReal.coe_toReal]

/-- Uniform bound `blockDistortion n hn d x y ≤ distortionBound d`. -/
theorem blockDistortion_le_distortionBound [Fintype X] [Fintype Y]
    (n : ℕ) (hn : 0 < n) (d : Distortion (X := X) (Y := Y))
    (x : Xblock n X) (y : Yblock n Y) :
    blockDistortion n hn d x y ≤ (distortionBound d : ℝ≥0∞) := by
  rw [blockDistortion_def,
    ENNReal.div_le_iff (Nat.cast_ne_zero.mpr hn.ne') (ENNReal.natCast_ne_top n)]
  calc ∑ i : Fin n, (d (x i) (y i) : ℝ≥0∞)
      ≤ ∑ _i : Fin n, (distortionBound d : ℝ≥0∞) :=
        Finset.sum_le_sum fun i _ ↦ ENNReal.coe_le_coe.mpr (le_distortionBound d (x i) (y i))
    _ = (distortionBound d : ℝ≥0∞) * (n : ℝ≥0∞) := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

/-- Natural-log code rate $(\log M) / n$ of an `(n, M)` rate-distortion code. -/
def codeRate (n M : ℕ) (_hn : 0 < n) : ℝ :=
  (Real.log M) / n

/-- Definitional unfolding of `codeRate`. -/
lemma codeRate_def (n M : ℕ) (hn : 0 < n) : codeRate n M hn = (Real.log M) / n := by rfl

/-- Base-2 code rate $(\log_2 M) / n$ (in bits per source symbol) of an `(n, M)` code. -/
def codeRateBits (n M : ℕ) (_hn : 0 < n) : ℝ :=
  (Real.logb 2 M) / n

/-- Definitional unfolding of `codeRateBits`. -/
lemma codeRateBits_def (n M : ℕ) (hn : 0 < n) :
    codeRateBits n M hn = (Real.logb 2 M) / n := by rfl

/-- Bridge `codeRateBits n M hn = codeRate n M hn / Real.log 2`. -/
theorem codeRateBits_eq_codeRate_div_log_two (n M : ℕ) (hn : 0 < n) :
    codeRateBits n M hn = codeRate n M hn / Real.log 2 := by
  rw [codeRateBits, codeRate_def, Real.logb, div_right_comm]

/-- When `0 < M`, `0 ≤ codeRate n M hn`. -/
theorem codeRate_nonneg (n M : ℕ) (hn : 0 < n) (hM : 0 < M) : 0 ≤ codeRate n M hn := by
  rw [codeRate_def]
  exact div_nonneg (Real.log_nonneg (by exact_mod_cast hM)) (Nat.cast_nonneg n)

/-- Code rate of a size-1 codebook vanishes. -/
@[simp]
theorem codeRate_one (n : ℕ) (hn : 0 < n) : codeRate n 1 hn = 0 := by
  simp [codeRate_def]

/-- Product probability weight $\prod_{i=0}^{n-1} P(x_i)$ of a length-`n` source block. -/
def probBlock (n : ℕ) (P : PMF X) (x : Xblock n X) : ℝ≥0∞ :=
  ∏ i : Fin n, P (x i)

/-- Definitional unfolding of `probBlock`. -/
lemma probBlock_def (n : ℕ) (P : PMF X) (x : Xblock n X) :
    probBlock n P x = ∏ i : Fin n, P (x i) := by rfl

/-- i.i.d. product probability mass function $P^n$ on `Xblock n X`, using `PMF.pi`. -/
def iidBlockPMF (n : ℕ) (P : PMF X) : PMF (Xblock n X) :=
  PMF.pi (fun _ : Fin n ↦ P)

/-- Definitional unfolding of `iidBlockPMF`. -/
lemma iidBlockPMF_def (n : ℕ) (P : PMF X) :
    iidBlockPMF n P = PMF.pi (fun _ : Fin n ↦ P) := by rfl

/-- Pointwise evaluation `iidBlockPMF n P x = probBlock n P x`. -/
@[simp, grind =]
theorem iidBlockPMF_apply (n : ℕ) (P : PMF X) (x : Xblock n X) :
    iidBlockPMF n P x = probBlock n P x :=
  PMF.pi_apply (fun _ : Fin n ↦ P) x

/-- Every coordinate marginal of `iidBlockPMF n P` recovers `P`. -/
@[simp]
theorem map_eval_iidBlockPMF (n : ℕ) (P : PMF X) (i : Fin n) :
    (iidBlockPMF n P).map (fun x ↦ x i) = P := by
  classical
  ext a
  rw [PMF.map_apply, iidBlockPMF_def]
  let eqv := (Equiv.piSplitAt i (fun _ : Fin n ↦ X)).symm
  rw [← eqv.tsum_eq, _root_.tsum_prod']
  have hprod : ∀ (b : X) (rest : {k : Fin n // k ≠ i} → X),
      PMF.pi (fun _ : Fin n ↦ P) (eqv (b, rest)) =
        P b * PMF.pi (fun _ : {k : Fin n // k ≠ i} ↦ P) rest := fun b rest ↦ by
    rw [PMF.pi_apply, PMF.pi_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hi : eqv (b, rest) i = b := by simp [eqv]
    rw [hi]; congr 1
    rw [← Finset.prod_coe_sort (Finset.univ.erase i)]
    let esub : ↥(Finset.univ.erase i) ≃ {k : Fin n // k ≠ i} :=
      { toFun := fun k ↦ ⟨k.1, (Finset.mem_erase.mp k.2).1⟩
        invFun := fun k ↦ ⟨k.1, Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [← esub.symm.prod_comp]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hk : eqv (b, rest) k.1 = rest k := by simp [eqv, k.2]
    change P (eqv (b, rest) k.1) = P (rest k)
    rw [hk]
  have hrow : ∀ b : X,
      (∑' rest : {k : Fin n // k ≠ i} → X,
        if a = eqv (b, rest) i then PMF.pi (fun _ : Fin n ↦ P) (eqv (b, rest)) else 0) =
        if a = b then P b else 0 := fun b ↦ by
    have hi : ∀ rest, eqv (b, rest) i = b := fun rest ↦ by simp [eqv]
    simp_rw [hi, hprod b]
    by_cases hab : a = b
    · simp only [hab, ↓reduceIte, ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]
    · simp [hab]
  simp_rw [hrow]
  rw [tsum_eq_single a]
  · simp
  · intro b hb; simp [hb.symm]

/-- Expected per-letter distortion of an `(n, M)` rate-distortion code under i.i.d. source `P`. -/
def codeExpectedDistortion (n M : ℕ) (hn : 0 < n) (code : RateDistortionCode X Y n M)
    (P : PMF X) (d : Distortion (X := X) (Y := Y)) : ℝ≥0∞ :=
  ∑' x : Xblock n X, iidBlockPMF n P x * blockDistortion n hn d x (code.decoder (code.encoder x))

/-- Definitional unfolding of `codeExpectedDistortion`. -/
lemma codeExpectedDistortion_def (n M : ℕ) (hn : 0 < n) (code : RateDistortionCode X Y n M)
    (P : PMF X) (d : Distortion (X := X) (Y := Y)) :
    codeExpectedDistortion n M hn code P d =
      ∑' x : Xblock n X,
        iidBlockPMF n P x * blockDistortion n hn d x (code.decoder (code.encoder x)) := by rfl

/-- Finite-sum formula for `codeExpectedDistortion` on a finite source alphabet `X`. -/
theorem codeExpectedDistortion_eq_sum [Fintype X]
    (n M : ℕ) (hn : 0 < n) (code : RateDistortionCode X Y n M)
    (P : PMF X) (d : Distortion (X := X) (Y := Y)) :
    codeExpectedDistortion n M hn code P d =
      ∑ x : Xblock n X,
        iidBlockPMF n P x * blockDistortion n hn d x (code.decoder (code.encoder x)) := by
  rw [codeExpectedDistortion_def, tsum_fintype]

/-- `codeExpectedDistortion` is finite on a finite source alphabet `X`. -/
theorem codeExpectedDistortion_ne_top [Finite X]
    (n M : ℕ) (hn : 0 < n) (code : RateDistortionCode X Y n M)
    (P : PMF X) (d : Distortion (X := X) (Y := Y)) :
    codeExpectedDistortion n M hn code P d ≠ ⊤ := by
  let _ : Fintype X := Fintype.ofFinite X
  rw [codeExpectedDistortion_eq_sum]
  exact ENNReal.sum_ne_top.mpr fun x _ ↦
    ENNReal.mul_ne_top ((iidBlockPMF n P).apply_ne_top x) (blockDistortion_ne_top n hn d _ _)

/-- `codeExpectedDistortion` is bounded above by `distortionBound d`. -/
theorem codeExpectedDistortion_le_distortionBound [Fintype X] [Fintype Y]
    (n M : ℕ) (hn : 0 < n) (code : RateDistortionCode X Y n M)
    (P : PMF X) (d : Distortion (X := X) (Y := Y)) :
    codeExpectedDistortion n M hn code P d ≤ (distortionBound d : ℝ≥0∞) := by
  rw [codeExpectedDistortion_eq_sum]
  calc ∑ x : Xblock n X,
        iidBlockPMF n P x * blockDistortion n hn d x (code.decoder (code.encoder x))
      ≤ ∑ x : Xblock n X, iidBlockPMF n P x * (distortionBound d : ℝ≥0∞) :=
        Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left
          (blockDistortion_le_distortionBound n hn d _ _) bot_le
    _ = (∑ x : Xblock n X, iidBlockPMF n P x) * (distortionBound d : ℝ≥0∞) := by
        rw [← Finset.sum_mul]
    _ = (distortionBound d : ℝ≥0∞) := by
        rw [(tsum_fintype fun x ↦ iidBlockPMF n P x).symm.trans (iidBlockPMF n P).tsum_coe,
          one_mul]

/-- Asymptotic expected distortion $\limsup_{n\to\infty} \mathbb{E}[d_{n+1}(X^{n+1}, Y^{n+1})]$. -/
def asymptoticDistortion (seq : CodeSequence X Y) (P : PMF X)
    (d : Distortion (X := X) (Y := Y)) : ℝ≥0∞ :=
  Filter.limsup
    (fun n ↦ codeExpectedDistortion (n + 1) (seq.M n) (Nat.succ_pos n) (seq.code n) P d)
    Filter.atTop

/-- Definitional unfolding of `asymptoticDistortion`. -/
lemma asymptoticDistortion_def (seq : CodeSequence X Y) (P : PMF X)
    (d : Distortion (X := X) (Y := Y)) :
    asymptoticDistortion seq P d =
      Filter.limsup
        (fun n ↦ codeExpectedDistortion (n + 1) (seq.M n) (Nat.succ_pos n) (seq.code n) P d)
        Filter.atTop := by rfl

/-- Asymptotic code rate $\limsup_{n\to\infty} r_n$ in `ENNReal`. -/
def asymptoticRate (seq : CodeSequence X Y) : ℝ≥0∞ :=
  Filter.limsup
    (fun n ↦ ENNReal.ofReal (codeRate (n + 1) (seq.M n) (Nat.succ_pos n)))
    Filter.atTop

/-- Definitional unfolding of `asymptoticRate`. -/
lemma asymptoticRate_def (seq : CodeSequence X Y) :
    asymptoticRate seq =
      Filter.limsup
        (fun n ↦ ENNReal.ofReal (codeRate (n + 1) (seq.M n) (Nat.succ_pos n)))
        Filter.atTop := by rfl

/-- Asymptotic distortion constraint `asymptoticDistortion seq P d ≤ D`. -/
def achievesDistortion (seq : CodeSequence X Y) (P : PMF X)
    (d : Distortion (X := X) (Y := Y)) (D : ℝ≥0∞) : Prop :=
  asymptoticDistortion seq P d ≤ D

/-- Characterization of `achievesDistortion`. -/
@[simp, grind =]
theorem achievesDistortion_iff {seq : CodeSequence X Y} {P : PMF X}
    {d : Distortion (X := X) (Y := Y)} {D : ℝ≥0∞} :
    achievesDistortion seq P d D ↔ asymptoticDistortion seq P d ≤ D := by rfl

/-- Pointwise rate bound: every code in `seq` has rate at most `R`. -/
def hasPointwiseRateBound (seq : CodeSequence X Y) (R : ℝ) : Prop :=
  ∀ n, codeRate (n + 1) (seq.M n) (Nat.succ_pos n) ≤ R

/-- Characterization of `hasPointwiseRateBound`. -/
@[simp, grind =]
theorem hasPointwiseRateBound_iff {seq : CodeSequence X Y} {R : ℝ} :
    hasPointwiseRateBound seq R ↔ ∀ n, codeRate (n + 1) (seq.M n) (Nat.succ_pos n) ≤ R := by rfl

/-- Achievability of `(R, D)` under the pointwise rate constraint. -/
def isAchievablePointwise (P : PMF X) (d : Distortion (X := X) (Y := Y))
    (R : ℝ) (D : ℝ≥0∞) : Prop :=
  ∃ seq : CodeSequence X Y, hasPointwiseRateBound seq R ∧ achievesDistortion seq P d D

/-- Characterization of `isAchievablePointwise`. -/
@[simp, grind =]
theorem isAchievablePointwise_iff {P : PMF X} {d : Distortion (X := X) (Y := Y)}
    {R : ℝ} {D : ℝ≥0∞} :
    isAchievablePointwise P d R D ↔
      ∃ seq : CodeSequence X Y, hasPointwiseRateBound seq R ∧ achievesDistortion seq P d D := by
  rfl

/-- Achievability of `(R, D)` under the asymptotic rate constraint. -/
def isAchievable (P : PMF X) (d : Distortion (X := X) (Y := Y))
    (R : ℝ) (D : ℝ≥0∞) : Prop :=
  ∃ seq : CodeSequence X Y, asymptoticRate seq ≤ ENNReal.ofReal R ∧ achievesDistortion seq P d D

/-- Characterization of `isAchievable`. -/
@[simp, grind =]
theorem isAchievable_iff {P : PMF X} {d : Distortion (X := X) (Y := Y)}
    {R : ℝ} {D : ℝ≥0∞} :
    isAchievable P d R D ↔
      ∃ seq : CodeSequence X Y,
        asymptoticRate seq ≤ ENNReal.ofReal R ∧ achievesDistortion seq P d D := by rfl

/-- Alternate fidelity-criterion achievability: there exists a code sequence with pointwise
rate `≤ R` such that for all `ε, δ > 0`, eventually `Pr(d_n ≤ D + ε) ≥ 1 - δ`. -/
def isAchievableFidelity (P : PMF X) (d : Distortion (X := X) (Y := Y))
    (R : ℝ) (D : ℝ≥0∞) : Prop :=
  ∃ seq : CodeSequence X Y, hasPointwiseRateBound seq R ∧
    ∀ ε δ : ℝ, 0 < ε → 0 < δ → ∀ᶠ n in Filter.atTop,
      1 - ENNReal.ofReal δ ≤
        ∑' x : Xblock (n + 1) X,
          if blockDistortion (n + 1) (Nat.succ_pos n) d x
              ((seq.code n).decoder ((seq.code n).encoder x)) ≤ D + ENNReal.ofReal ε
          then iidBlockPMF (n + 1) P x else 0

/-- Characterization of `isAchievableFidelity`. -/
@[simp, grind =]
theorem isAchievableFidelity_iff {P : PMF X} {d : Distortion (X := X) (Y := Y)}
    {R : ℝ} {D : ℝ≥0∞} :
    isAchievableFidelity P d R D ↔
      ∃ seq : CodeSequence X Y, hasPointwiseRateBound seq R ∧
        ∀ ε δ : ℝ, 0 < ε → 0 < δ → ∀ᶠ n in Filter.atTop,
          1 - ENNReal.ofReal δ ≤
            ∑' x : Xblock (n + 1) X,
              if blockDistortion (n + 1) (Nat.succ_pos n) d x
                  ((seq.code n).decoder ((seq.code n).encoder x)) ≤ D + ENNReal.ofReal ε
              then iidBlockPMF (n + 1) P x else 0 := by rfl

/-- A pointwise rate bound `≤ R` implies `asymptoticRate seq ≤ ENNReal.ofReal R`. -/
theorem asymptoticRate_le_of_hasPointwiseRateBound (seq : CodeSequence X Y) (R : ℝ)
    (hR : hasPointwiseRateBound seq R) :
    asymptoticRate seq ≤ ENNReal.ofReal R := by
  rw [asymptoticRate_def]
  refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards with n
  exact ENNReal.ofReal_le_ofReal (hR n)

/-- Pointwise achievability implies asymptotic achievability. -/
theorem isAchievablePointwise_imp_isAchievable (P : PMF X) (d : Distortion (X := X) (Y := Y))
    (R : ℝ) (D : ℝ≥0∞) (h : isAchievablePointwise P d R D) :
    isAchievable P d R D := by
  obtain ⟨seq, hR, hD⟩ := h
  exact ⟨seq, asymptoticRate_le_of_hasPointwiseRateBound seq R hR, hD⟩

/-- Fidelity-criterion achievability implies expected-distortion achievability on finite
alphabets. -/
theorem isAchievableFidelity_imp_isAchievablePointwise [Finite X] [Finite Y]
    (P : PMF X) (d : Distortion (X := X) (Y := Y)) (R : ℝ) (D : ℝ≥0∞)
    (h : isAchievableFidelity P d R D) :
    isAchievablePointwise P d R D := by
  let _ : Fintype X := Fintype.ofFinite X
  let _ : Fintype Y := Fintype.ofFinite Y
  obtain ⟨seq, hR, hfid⟩ := h
  refine ⟨seq, hR, ?_⟩
  rw [achievesDistortion_iff, asymptoticDistortion_def]
  rcases eq_or_ne D ⊤ with rfl | hDtop
  · exact le_top
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hε2 : (0 : ℝ) < (ε : ℝ) / 2 := half_pos (NNReal.coe_pos.mpr hε)
    let δ : ℝ := ((ε : ℝ) / 2) / ((distortionBound d : ℝ) + 1)
    have hδpos : 0 < δ := div_pos hε2 (by positivity)
    have hδ_mul :
        (distortionBound d : ℝ≥0∞) * ENNReal.ofReal δ ≤ ENNReal.ofReal ((ε : ℝ) / 2) := by
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      dsimp only [δ]
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith [NNReal.coe_nonneg (distortionBound d), hε2]
    refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [hfid ((ε : ℝ) / 2) δ hε2 hδpos] with n hn
    classical
    rw [codeExpectedDistortion_eq_sum]
    set p := iidBlockPMF (n + 1) P
    set f : Xblock (n + 1) X → ℝ≥0∞ := fun x ↦
      blockDistortion (n + 1) (Nat.succ_pos n) d x
        ((seq.code n).decoder ((seq.code n).encoder x))
    set A : Finset (Xblock (n + 1) X) :=
      Finset.univ.filter fun x ↦ f x ≤ D + ENNReal.ofReal ((ε : ℝ) / 2)
    have hp_hit : ∑ x ∈ A, p x = ∑' x : Xblock (n + 1) X,
        if f x ≤ D + ENNReal.ofReal ((ε : ℝ) / 2) then p x else 0 := by
      rw [tsum_fintype, Finset.sum_filter]
    have hp_miss : ∑ x ∈ Finset.univ \ A, p x ≤ ENNReal.ofReal δ := by
      have htot : ∑ x ∈ A, p x + ∑ x ∈ Finset.univ \ A, p x = 1 := by
        rw [add_comm (∑ x ∈ A, p x) _, Finset.sum_sdiff (Finset.subset_univ A),
          (tsum_fintype fun x ↦ p x).symm.trans p.tsum_coe]
      rw [← hp_hit] at hn
      have hle1 : 1 ≤ (∑ x ∈ A, p x) + ENNReal.ofReal δ :=
        tsub_le_iff_right.mp hn
      rw [← htot] at hle1
      exact (ENNReal.add_le_add_iff_left
        (ENNReal.sum_ne_top.mpr fun x _ ↦ p.apply_ne_top x)).mp hle1
    calc ∑ x : Xblock (n + 1) X, p x * f x
        = ∑ x ∈ A, p x * f x + ∑ x ∈ Finset.univ \ A, p x * f x :=
          (Finset.sum_sdiff (Finset.subset_univ A) (f := fun x ↦ p x * f x)).symm.trans
            (add_comm _ _)
      _ ≤ ∑ x ∈ A, p x * (D + ENNReal.ofReal ((ε : ℝ) / 2)) +
            ∑ x ∈ Finset.univ \ A, p x * (distortionBound d : ℝ≥0∞) := by
          refine add_le_add ?_ ?_
          · exact Finset.sum_le_sum fun x hx ↦
              mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hx).2 bot_le
          · exact Finset.sum_le_sum fun x _ ↦
              mul_le_mul_of_nonneg_left (blockDistortion_le_distortionBound _ _ d _ _) bot_le
      _ = (∑ x ∈ A, p x) * (D + ENNReal.ofReal ((ε : ℝ) / 2)) +
            (∑ x ∈ Finset.univ \ A, p x) * (distortionBound d : ℝ≥0∞) := by
          rw [← Finset.sum_mul, ← Finset.sum_mul]
      _ ≤ 1 * (D + ENNReal.ofReal ((ε : ℝ) / 2)) +
            ENNReal.ofReal δ * (distortionBound d : ℝ≥0∞) := by
          refine add_le_add (mul_le_mul_of_nonneg_right ?_ bot_le)
            (mul_le_mul_of_nonneg_right hp_miss bot_le)
          calc ∑ x ∈ A, p x ≤ ∑ x : Xblock (n + 1) X, p x :=
                Finset.sum_le_univ_sum_of_nonneg fun _ ↦ bot_le
            _ = 1 := (tsum_fintype fun x ↦ p x).symm.trans p.tsum_coe
      _ ≤ (D + ENNReal.ofReal ((ε : ℝ) / 2)) + ENNReal.ofReal ((ε : ℝ) / 2) := by
          rw [one_mul, mul_comm]
          exact add_le_add le_rfl hδ_mul
      _ = D + (ε : ℝ≥0∞) := by
          rw [add_assoc, ← ENNReal.ofReal_add hε2.le hε2.le, add_halves, ENNReal.ofReal_coe_nnreal]

end OperationalFormulation

end

end

end Papers.arxiv_2610_22404
