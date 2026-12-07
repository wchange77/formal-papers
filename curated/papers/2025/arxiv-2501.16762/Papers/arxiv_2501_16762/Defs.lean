module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Østergaard, Sangeeth Geetha
   Jayaprakash, Rodrigo Ordoñez, "Rate-Distortion under Neural Tracking of Speech: A Directed
   Redundancy Approach", arXiv:2501.16762 (v1), https://arxiv.org/abs/2501.16762. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.DirectedInformation
public import PaperLib.InformationTheory.KullbackLeibler.SelfMutualInfo
public import PaperLib.Statistics.Bayesian.RidgePrecision
public import PaperLib.Statistics.Dependence.Correlation
public import PaperLib.Statistics.LinearModel.MultipleOLS
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Core Definitions for Directed Redundancy and Neural Speech Tracking

This module collects the public definitions and elementary unfolding / measurability API for the
formalization of Jan Østergaard, Sangeeth Geetha Jayaprakash, and Rodrigo Ordoñez,
*"Rate-Distortion under Neural Tracking of Speech: A Directed Redundancy Approach"*
(`arXiv:2501.16762v1`):

1. **Discrete-time stochastic processes** (Section 2, *Notation*): fixed-horizon past/current/full
   trajectory projections (`processPast`, `processCurr`, `processTuple`) and length-`k + 1` prefix
   slices (`prefixSlice`) of countable-time processes `ℕ → Ω → α`.
2. **Transfer entropy, causal sufficient statistics, and directed redundancy** (Section 3):
   `ℝ≥0∞`-valued transfer entropy (`transferEntropy`, Equation (1)) over arbitrary
   standard Borel alphabets `[StandardBorelSpace] [Nonempty]` (in particular `ℝ`), fixed-horizon
   and process-wide (`∀ k`) causal sufficient statistics (`IsCausalSufficientStat`,
   `IsCausalSufficientStatProcess`), the 6-term and 8-term directed redundancy measures
   (`directedRedundancy`, `directedRedundancyExt`, Definition 1, Equation (2)), and the 5-term
   upper-bound expression (`directedRedundancyUpperBound`, Lemma 1, Equation (3)).
3. **Auditory attention decoding and distortion** (Section 4): the 6-electrode left-temporal
   scalp EEG layout (`LTElectrode`, `leftTemporalRegion`, Equation (4), Figure 1(a)),
   backward linear stimulus reconstruction (`reconstructStimulus`,
   `reconstructStimulusShift`, `laggedResponseMatrix`, `laggedResponseMatrixShift`,
   Equation (5)), regularized least-squares decoder (`ridgeDecoderObjective`,
   `ridgeLinearDecoder`, Equation (6)), and correlation distortion (`correlationDistortion`,
   `correlationDistortionDB`, `rvCorrelationDistortion`, `rvCorrelationDistortionDB`,
   Equation (8) and Figure 3).
4. **EEG rate redundancy** (Section 5): `ℝ≥0∞`-valued region transfer-entropy rates
   `rateElectrodeToRecon` (Equation (9)), `rateStimulusToElectrode` (Equation (10)),
   `rateStimulusToRecon` (Equation (11)), and `eegDirectedRedundancyBound` (Equation (12)).

## Main declarations

- `Papers.arxiv_2501_16762.processPast`, `Papers.arxiv_2501_16762.processCurr`,
  `Papers.arxiv_2501_16762.processTuple`, `Papers.arxiv_2501_16762.prefixSlice`
- `Papers.arxiv_2501_16762.transferEntropy`,
  `Papers.arxiv_2501_16762.IsCausalSufficientStat`,
  `Papers.arxiv_2501_16762.IsCausalSufficientStatProcess`,
  `Papers.arxiv_2501_16762.directedRedundancy`,
  `Papers.arxiv_2501_16762.directedRedundancyExt`,
  `Papers.arxiv_2501_16762.directedRedundancyUpperBound`
- `Papers.arxiv_2501_16762.LTElectrode`, `Papers.arxiv_2501_16762.leftTemporalRegion`
- `Papers.arxiv_2501_16762.laggedResponseMatrix`,
  `Papers.arxiv_2501_16762.laggedResponseMatrixShift`,
  `Papers.arxiv_2501_16762.reconstructStimulus`,
  `Papers.arxiv_2501_16762.reconstructStimulusShift`,
  `Papers.arxiv_2501_16762.ridgeDecoderObjective`,
  `Papers.arxiv_2501_16762.ridgeLinearDecoder`
- `Papers.arxiv_2501_16762.correlationDistortion`,
  `Papers.arxiv_2501_16762.correlationDistortionDB`,
  `Papers.arxiv_2501_16762.rvCorrelationDistortion`,
  `Papers.arxiv_2501_16762.rvCorrelationDistortionDB`
- `Papers.arxiv_2501_16762.rateElectrodeToRecon`,
  `Papers.arxiv_2501_16762.rateStimulusToElectrode`,
  `Papers.arxiv_2501_16762.rateStimulusToRecon`,
  `Papers.arxiv_2501_16762.eegDirectedRedundancyBound`

## Source correspondence

- `arXiv:2501.16762v1`, Sections 2–5 (Equations (1)–(12), Definition 1, Lemma 1, Figure 1(a),
  Figure 3). See `README.md#formalization-notes` for formalization notes on Lemma 1.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Matrix ProbabilityTheory
open MeasureTheory ProbabilityTheory InformationTheory Set Matrix

namespace Papers.arxiv_2501_16762

/-! ### 1. Discrete-time random processes and past/present/prefix extraction -/

section ProcessNotation

variable {n m k : ℕ} {Ω α : Type*}

/-- The past trajectory
$X^{n-1} = (X_1, \dotsc, X_{n-1}) : \Omega \to (\mathrm{Fin}\, n \to \alpha)$
of a length-`n + 1` stochastic process `X : Fin (n + 1) → Ω → α`. -/
def processPast (X : Fin (n + 1) → Ω → α) (ω : Ω) (i : Fin n) : α :=
  X i.castSucc ω

/-- Definitional unfolding of `processPast`. -/
lemma processPast_def (X : Fin (n + 1) → Ω → α) :
    processPast X = fun ω (i : Fin n) ↦ X i.castSucc ω := by rfl

/-- Pointwise evaluation of `processPast X`. -/
@[simp, grind =]
lemma processPast_apply (X : Fin (n + 1) → Ω → α) (ω : Ω) (i : Fin n) :
    processPast X ω i = X i.castSucc ω := by rfl

/-- The current sample $X_n : \Omega \to \alpha$ at index `Fin.last n` of a length-`n + 1`
stochastic process `X : Fin (n + 1) → Ω → α`. -/
def processCurr (X : Fin (n + 1) → Ω → α) (ω : Ω) : α :=
  X (Fin.last n) ω

/-- Definitional unfolding of `processCurr`. -/
lemma processCurr_def (X : Fin (n + 1) → Ω → α) :
    processCurr X = X (Fin.last n) := by rfl

/-- Pointwise evaluation of `processCurr X`. -/
@[simp, grind =]
lemma processCurr_apply (X : Fin (n + 1) → Ω → α) (ω : Ω) :
    processCurr X ω = X (Fin.last n) ω := by rfl

/-- The full trajectory tuple $X^m = (X_1, \dotsc, X_m) : \Omega \to (\mathrm{Fin}\, m \to \alpha)$
of an `m`-step stochastic process `X : Fin m → Ω → α`. -/
def processTuple (X : Fin m → Ω → α) (ω : Ω) (i : Fin m) : α :=
  X i ω

/-- Definitional unfolding of `processTuple`. -/
lemma processTuple_def (X : Fin m → Ω → α) :
    processTuple X = fun ω (i : Fin m) ↦ X i ω := by rfl

/-- Pointwise evaluation of `processTuple X`. -/
@[simp, grind =]
lemma processTuple_apply (X : Fin m → Ω → α) (ω : Ω) (i : Fin m) :
    processTuple X ω i = X i ω := by rfl

/-- Length-`k + 1` finite-horizon slice of an infinite discrete-time process `X : ℕ → Ω → α`. -/
def prefixSlice (X : ℕ → Ω → α) (k : ℕ) (i : Fin (k + 1)) (ω : Ω) : α :=
  X i.1 ω

/-- Definitional unfolding of `prefixSlice`. -/
lemma prefixSlice_def (X : ℕ → Ω → α) (k : ℕ) :
    prefixSlice X k = fun (i : Fin (k + 1)) ω ↦ X i.1 ω := by rfl

/-- Pointwise evaluation of `prefixSlice`. -/
@[simp, grind =]
lemma prefixSlice_apply (X : ℕ → Ω → α) (k : ℕ) (i : Fin (k + 1)) (ω : Ω) :
    prefixSlice X k i ω = X i.1 ω := by rfl

/-- `processPast (prefixSlice X k)` coincides with `InformationTheory.prefixTuple X k`. -/
@[simp, grind =]
lemma processPast_prefixSlice (X : ℕ → Ω → α) (k : ℕ) :
    processPast (prefixSlice X k) = InformationTheory.prefixTuple X k := by
  funext ω i
  rfl

/-- `processCurr (prefixSlice X k)` coincides with `X k`. -/
@[simp, grind =]
lemma processCurr_prefixSlice (X : ℕ → Ω → α) (k : ℕ) :
    processCurr (prefixSlice X k) = X k := by rfl

/-- `processTuple (prefixSlice X k)` coincides with `InformationTheory.prefixTuple X (k + 1)`. -/
@[simp, grind =]
lemma processTuple_prefixSlice (X : ℕ → Ω → α) (k : ℕ) :
    processTuple (prefixSlice X k) = InformationTheory.prefixTuple X (k + 1) := by
  funext ω i
  rfl

/-- If each step `X j` of a process is measurable, then `processPast X` is measurable. -/
theorem measurable_processPast [MeasurableSpace Ω] [MeasurableSpace α]
    {X : Fin (n + 1) → Ω → α} (hX : ∀ j, Measurable (X j)) :
    Measurable (processPast X) :=
  Measurable.of_eval fun i ↦ hX i.castSucc

/-- If each step `X j` of a process is measurable, then `processCurr X` is measurable. -/
theorem measurable_processCurr [MeasurableSpace Ω] [MeasurableSpace α]
    {X : Fin (n + 1) → Ω → α} (hX : ∀ j, Measurable (X j)) :
    Measurable (processCurr X) :=
  hX (Fin.last n)

/-- If each step `X j` of a process is measurable, then `processTuple X` is measurable. -/
theorem measurable_processTuple [MeasurableSpace Ω] [MeasurableSpace α]
    {X : Fin m → Ω → α} (hX : ∀ j, Measurable (X j)) :
    Measurable (processTuple X) :=
  Measurable.of_eval hX

/-- If each step `X j` of a process is `P`-almost-everywhere measurable, then `processPast X` is
`P`-almost-everywhere measurable. -/
theorem aemeasurable_processPast [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} {X : Fin (n + 1) → Ω → α} (hX : ∀ j, AEMeasurable (X j) P) :
    AEMeasurable (processPast X) P :=
  AEMeasurable.of_eval fun i ↦ hX i.castSucc

/-- If each step `X j` of a process is `P`-almost-everywhere measurable, then `processCurr X` is
`P`-almost-everywhere measurable. -/
theorem aemeasurable_processCurr [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} {X : Fin (n + 1) → Ω → α} (hX : ∀ j, AEMeasurable (X j) P) :
    AEMeasurable (processCurr X) P :=
  hX (Fin.last n)

/-- If each step `X j` of a process is `P`-almost-everywhere measurable, then `processTuple X` is
`P`-almost-everywhere measurable. -/
theorem aemeasurable_processTuple [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} {X : Fin m → Ω → α} (hX : ∀ j, AEMeasurable (X j) P) :
    AEMeasurable (processTuple X) P :=
  AEMeasurable.of_eval hX

end ProcessNotation

/-! ### 2. Transfer entropy, causal sufficient statistics, and directed redundancy -/

section TransferEntropyAndRedundancyDefs

variable {n : ℕ} {Ω φType α β γ τX τY : Type*} [MeasurableSpace Ω]
  [MeasurableSpace φType] [StandardBorelSpace φType] [Nonempty φType]
  [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
  [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
  [MeasurableSpace γ] [StandardBorelSpace γ] [Nonempty γ]
  [MeasurableSpace τX] [StandardBorelSpace τX] [Nonempty τX]
  [MeasurableSpace τY] [StandardBorelSpace τY] [Nonempty τY]

/-- **Schreiber's transfer entropy** $\mathbb{TE}(X^n \to Z^n) = I(X^{n-1}; Z_n \mid Z^{n-1})$
(Equation `\label{eq:TE}`) from a source process `X : Fin (n + 1) → Ω → α` to a target process
`Z : Fin (n + 1) → Ω → γ` under finite measure `P` on `Ω`, valued in `[0, ∞]` over arbitrary
standard Borel alphabets (including `ℝ`). -/
def transferEntropy (X : Fin (n + 1) → Ω → α) (Z : Fin (n + 1) → Ω → γ) (P : Measure Ω)
    [IsFiniteMeasure P] : ℝ≥0∞ :=
  condMutualInfoRV (processPast X) (processCurr Z) (processPast Z) P

/-- Definitional unfolding of `transferEntropy`. -/
lemma transferEntropy_def (X : Fin (n + 1) → Ω → α) (Z : Fin (n + 1) → Ω → γ) (P : Measure Ω)
    [IsFiniteMeasure P] :
    transferEntropy X Z P =
      condMutualInfoRV (processPast X) (processCurr Z) (processPast Z) P := by rfl

/-- **Fixed-horizon causal sufficient statistic** $T$ for a source process $X$ with respect to a
target process $Z$ at step $n$ under finite measure $P$:
1. $T$ satisfies the conditional Markov chain
   $X^{n-1}|_{Z^{n-1}} - T^{n-1}|_{Z^{n-1}} - Z_n|_{Z^{n-1}}$, i.e.
   $I(X^{n-1}; Z_n \mid T^{n-1}, Z^{n-1}) = 0$;
2. $T$ preserves the transfer entropy to $Z$, i.e.
   $I(T^{n-1}; Z_n \mid Z^{n-1}) = I(X^{n-1}; Z_n \mid Z^{n-1})$. -/
def IsCausalSufficientStat (X : Fin (n + 1) → Ω → α) (Z : Fin (n + 1) → Ω → γ)
    (T : Fin (n + 1) → Ω → τX) (P : Measure Ω) [IsFiniteMeasure P] : Prop :=
  condMutualInfoRV (processPast X) (processCurr Z)
    (fun ω ↦ (processPast T ω, processPast Z ω)) P = 0 ∧
  transferEntropy T Z P = transferEntropy X Z P

/-- Definitional characterization of `IsCausalSufficientStat`. -/
@[simp, grind =]
theorem isCausalSufficientStat_iff (X : Fin (n + 1) → Ω → α) (Z : Fin (n + 1) → Ω → γ)
    (T : Fin (n + 1) → Ω → τX) (P : Measure Ω) [IsFiniteMeasure P] :
    IsCausalSufficientStat X Z T P ↔
      condMutualInfoRV (processPast X) (processCurr Z)
        (fun ω ↦ (processPast T ω, processPast Z ω)) P = 0 ∧
      transferEntropy T Z P = transferEntropy X Z P := by rfl

/-- **Process-wide causal sufficient statistic** (Definition 1):
$T : \mathbb{N} \to \Omega \to \tau_X$ is a causal sufficient statistic for $X$ with respect to $Z$
across all time steps $k \in \mathbb{N}$ (`∀ k, IsCausalSufficientStat (prefixSlice X k) ...`). -/
def IsCausalSufficientStatProcess (X : ℕ → Ω → α) (Z : ℕ → Ω → γ) (T : ℕ → Ω → τX)
    (P : Measure Ω) [IsFiniteMeasure P] : Prop :=
  ∀ k : ℕ, IsCausalSufficientStat (prefixSlice X k) (prefixSlice Z k) (prefixSlice T k) P

/-- Definitional characterization of `IsCausalSufficientStatProcess`. -/
@[simp, grind =]
theorem isCausalSufficientStatProcess_iff (X : ℕ → Ω → α) (Z : ℕ → Ω → γ) (T : ℕ → Ω → τX)
    (P : Measure Ω) [IsFiniteMeasure P] :
    IsCausalSufficientStatProcess X Z T P ↔
      ∀ k : ℕ, IsCausalSufficientStat (prefixSlice X k) (prefixSlice Z k) (prefixSlice T k) P := by
  rfl

/-- **Transfer-entropy measurable causal (directed) redundancy** (Definition 1 `\label{def:red}`,
Equation `\label{eq:min}`) valued in `[0, ∞]`:
$I^{\mathrm{red}}(X; Y; Z) = \min\bigl(\mathbb{TE}(\phi \to Z), \mathbb{TE}(\phi \to T_{XZ}),
\mathbb{TE}(\phi \to T_{YZ}), \mathbb{TE}(T_{XZ} \to Z), \mathbb{TE}(T_{YZ} \to Z),
I(T_{XZ}; T_{YZ})\bigr)$. -/
def directedRedundancy (φ : Fin (n + 1) → Ω → φType) (Z : Fin (n + 1) → Ω → γ)
    (T_XZ : Fin (n + 1) → Ω → τX) (T_YZ : Fin (n + 1) → Ω → τY) (P : Measure Ω)
    [IsFiniteMeasure P] : ℝ≥0∞ :=
  min (transferEntropy φ Z P)
    (min (transferEntropy φ T_XZ P)
      (min (transferEntropy φ T_YZ P)
        (min (transferEntropy T_XZ Z P)
          (min (transferEntropy T_YZ Z P)
            (mutualInfoRV (processTuple T_XZ) (processTuple T_YZ) P)))))

/-- Definitional unfolding of `directedRedundancy`. -/
lemma directedRedundancy_def (φ : Fin (n + 1) → Ω → φType) (Z : Fin (n + 1) → Ω → γ)
    (T_XZ : Fin (n + 1) → Ω → τX) (T_YZ : Fin (n + 1) → Ω → τY) (P : Measure Ω)
    [IsFiniteMeasure P] :
    directedRedundancy φ Z T_XZ T_YZ P =
      min (transferEntropy φ Z P)
        (min (transferEntropy φ T_XZ P)
          (min (transferEntropy φ T_YZ P)
            (min (transferEntropy T_XZ Z P)
              (min (transferEntropy T_YZ Z P)
                (mutualInfoRV (processTuple T_XZ) (processTuple T_YZ) P))))) := by rfl

/-- **Extended directed redundancy with feedback/external-input filtering** (Section 3, line 166),
including $I(\phi; T_{XZ})$ and $I(\phi; T_{YZ})$ inside the minimization of Equation
`\label{eq:min}`. -/
def directedRedundancyExt (φ : Fin (n + 1) → Ω → φType) (Z : Fin (n + 1) → Ω → γ)
    (T_XZ : Fin (n + 1) → Ω → τX) (T_YZ : Fin (n + 1) → Ω → τY) (P : Measure Ω)
    [IsFiniteMeasure P] : ℝ≥0∞ :=
  min (directedRedundancy φ Z T_XZ T_YZ P)
    (min (mutualInfoRV (processTuple φ) (processTuple T_XZ) P)
      (mutualInfoRV (processTuple φ) (processTuple T_YZ) P))

/-- Definitional unfolding of `directedRedundancyExt`. -/
lemma directedRedundancyExt_def (φ : Fin (n + 1) → Ω → φType) (Z : Fin (n + 1) → Ω → γ)
    (T_XZ : Fin (n + 1) → Ω → τX) (T_YZ : Fin (n + 1) → Ω → τY) (P : Measure Ω)
    [IsFiniteMeasure P] :
    directedRedundancyExt φ Z T_XZ T_YZ P =
      min (directedRedundancy φ Z T_XZ T_YZ P)
        (min (mutualInfoRV (processTuple φ) (processTuple T_XZ) P)
          (mutualInfoRV (processTuple φ) (processTuple T_YZ) P)) := by rfl

/-- **Five-term process upper-bound expression** from Lemma 1 (`\label{lem:ub1}`,
Equation `\label{eq:lem1}`):
$\min\bigl(\mathbb{TE}(\phi \to Z), \mathbb{TE}(\phi \to X), \mathbb{TE}(\phi \to Y),
\mathbb{TE}(X \to Z), \mathbb{TE}(Y \to Z)\bigr)$. -/
def directedRedundancyUpperBound (φ : Fin (n + 1) → Ω → φType) (X : Fin (n + 1) → Ω → α)
    (Y : Fin (n + 1) → Ω → β) (Z : Fin (n + 1) → Ω → γ) (P : Measure Ω)
    [IsFiniteMeasure P] : ℝ≥0∞ :=
  min (transferEntropy φ Z P)
    (min (transferEntropy φ X P)
      (min (transferEntropy φ Y P)
        (min (transferEntropy X Z P) (transferEntropy Y Z P))))

/-- Definitional unfolding of `directedRedundancyUpperBound`. -/
lemma directedRedundancyUpperBound_def (φ : Fin (n + 1) → Ω → φType) (X : Fin (n + 1) → Ω → α)
    (Y : Fin (n + 1) → Ω → β) (Z : Fin (n + 1) → Ω → γ) (P : Measure Ω)
    [IsFiniteMeasure P] :
    directedRedundancyUpperBound φ X Y Z P =
      min (transferEntropy φ Z P)
        (min (transferEntropy φ X P)
          (min (transferEntropy φ Y P)
            (min (transferEntropy X Z P) (transferEntropy Y Z P)))) := by rfl

end TransferEntropyAndRedundancyDefs

/-! ### 3. Left-temporal (LT) 6-electrode layout (Section 4) -/

section LeftTemporalElectrodes

/-- The six scalp EEG electrodes in the left-temporal ($\mathcal{LT}$) region of the extended
10-20 international 64-channel EEG electrode layout:
$\mathcal{LT} = \{\mathrm{FT}_7, \mathrm{T}_7, \mathrm{TP}_7, \mathrm{CP}_5, \mathrm{FC}_5,
\mathrm{C}_5\}$ (Equation (4), Figure 1(a) `\label{fig:setup}`). -/
inductive LTElectrode : Type
  | FT7
  | T7
  | TP7
  | CP5
  | FC5
  | C5
  deriving DecidableEq, Repr

/-- Explicit enumeration of `LTElectrode` as a 6-element `Fintype`. -/
instance instFintypeLTElectrode : Fintype LTElectrode where
  elems := {.FT7, .T7, .TP7, .CP5, .FC5, .C5}
  complete x := by cases x <;> decide

/-- `LTElectrode` is nonempty (witnessed by `LTElectrode.FT7`). -/
instance instNonemptyLTElectrode : Nonempty LTElectrode := ⟨.FT7⟩

/-- The finite set $\mathcal{LT} = \{\mathrm{FT}_7, \mathrm{T}_7, \mathrm{TP}_7, \mathrm{CP}_5,
\mathrm{FC}_5, \mathrm{C}_5\}$ of left-temporal EEG electrodes. -/
def leftTemporalRegion : Finset LTElectrode :=
  {.FT7, .T7, .TP7, .CP5, .FC5, .C5}

/-- Definitional unfolding of `leftTemporalRegion`. -/
lemma leftTemporalRegion_def :
    leftTemporalRegion = ({.FT7, .T7, .TP7, .CP5, .FC5, .C5} : Finset LTElectrode) := by rfl

/-- Every `LTElectrode` belongs to `leftTemporalRegion`. -/
@[simp, grind =]
theorem leftTemporalRegion_eq_univ :
    leftTemporalRegion = (Finset.univ : Finset LTElectrode) := by rfl

/-- The left-temporal electrode type `LTElectrode` has exactly `6` electrodes. -/
@[simp, grind =]
theorem card_ltElectrode : Fintype.card LTElectrode = 6 := by rfl

/-- The left-temporal electrode set $\mathcal{LT}$ has cardinality $|\mathcal{LT}| = 6$. -/
@[grind =]
theorem card_leftTemporalRegion : leftTemporalRegion.card = 6 := by rfl

/-- Explicit six-term expansion of a sum over `LTElectrode`. -/
theorem sum_ltElectrode {M : Type*} [AddCommMonoid M] (f : LTElectrode → M) :
    (∑ j : LTElectrode, f j) =
      f .FT7 + f .T7 + f .TP7 + f .CP5 + f .FC5 + f .C5 := by
  rw [← leftTemporalRegion_eq_univ, leftTemporalRegion_def]
  simp [add_assoc]

end LeftTemporalElectrodes

/-! ### 4. Backward linear stimulus reconstruction, ridge decoder, and distortion (Section 4.1) -/

section StimulusReconstructionAndDistortionDefs

variable {Time Delay Chan : Type*}

/-- The lagged neural response design matrix $R \in \mathbb{R}^{\mathrm{Time} \times
(\mathrm{Delay} \times \mathrm{Chan})}$ with entries $R_{t, (\tau, c)} = r(t, \tau, c)$, where
`r t τ c` represents the lagged sample $r(t + \tau, c)$ (see `laggedResponseMatrixShift` for
explicit $t + \tau$ shift indexing). -/
def laggedResponseMatrix (r : Time → Delay → Chan → ℝ) :
    Matrix Time (Delay × Chan) ℝ :=
  Matrix.of fun t p ↦ r t p.1 p.2

/-- Definitional unfolding of `laggedResponseMatrix`. -/
lemma laggedResponseMatrix_def (r : Time → Delay → Chan → ℝ) :
    laggedResponseMatrix r = Matrix.of fun t p ↦ r t p.1 p.2 := by rfl

/-- Entrywise evaluation of `laggedResponseMatrix`. -/
@[simp, grind =]
lemma laggedResponseMatrix_apply (r : Time → Delay → Chan → ℝ) (t : Time) (p : Delay × Chan) :
    laggedResponseMatrix r t p = r t p.1 p.2 := by rfl

/-- Shift-indexed lagged neural response design matrix $R$ with entries
$R_{t, (\tau, c)} = r(t + \tau, c)$ over integer time window `times` and delay window `delays`. -/
def laggedResponseMatrixShift (r : ℤ → Chan → ℝ) (times delays : Finset ℤ) :
    Matrix {t : ℤ // t ∈ times} ({τ : ℤ // τ ∈ delays} × Chan) ℝ :=
  Matrix.of fun t p ↦ r (t.1 + p.1.1) p.2

/-- Definitional unfolding of `laggedResponseMatrixShift`. -/
lemma laggedResponseMatrixShift_def (r : ℤ → Chan → ℝ) (times delays : Finset ℤ) :
    laggedResponseMatrixShift r times delays = Matrix.of fun t p ↦ r (t.1 + p.1.1) p.2 := by rfl

/-- Entrywise evaluation of `laggedResponseMatrixShift`. -/
@[simp, grind =]
lemma laggedResponseMatrixShift_apply (r : ℤ → Chan → ℝ) (times delays : Finset ℤ)
    (t : {t : ℤ // t ∈ times}) (p : {τ : ℤ // τ ∈ delays} × Chan) :
    laggedResponseMatrixShift r times delays t p = r (t.1 + p.1.1) p.2 := by rfl

/-- **Backward linear stimulus-response reconstruction** (Equation `\label{eq:recon}`):
$\hat{s}_t = \sum_c \sum_\tau r(t + \tau, c)\, g(\tau, c)$, parameterized by the lagged neural
response array `r : Time → Delay → Chan → ℝ` (where `r t τ c` represents the lagged sample
$r(t + \tau, c)$; see `reconstructStimulusShift` for explicit $t + \tau$ shift indexing) and
decoder coefficients `g : Delay → Chan → ℝ`. -/
def reconstructStimulus [Fintype Delay] [Fintype Chan]
    (r : Time → Delay → Chan → ℝ) (g : Delay → Chan → ℝ) (t : Time) : ℝ :=
  ∑ c : Chan, ∑ τ : Delay, r t τ c * g τ c

/-- Definitional unfolding of `reconstructStimulus`. -/
lemma reconstructStimulus_def [Fintype Delay] [Fintype Chan]
    (r : Time → Delay → Chan → ℝ) (g : Delay → Chan → ℝ) :
    reconstructStimulus r g = fun t ↦ ∑ c : Chan, ∑ τ : Delay, r t τ c * g τ c := by rfl

/-- Pointwise evaluation of `reconstructStimulus`. -/
@[simp, grind =]
lemma reconstructStimulus_apply [Fintype Delay] [Fintype Chan]
    (r : Time → Delay → Chan → ℝ) (g : Delay → Chan → ℝ) (t : Time) :
    reconstructStimulus r g t = ∑ c : Chan, ∑ τ : Delay, r t τ c * g τ c := by rfl

/-- Shift-indexed backward linear stimulus-response reconstruction (Equation `\label{eq:recon}`):
$\hat{s}_t = \sum_c \sum_{\tau \in \mathcal{D}} r(t + \tau, c)\, g(\tau, c)$ for integer times
$t \in \mathbb{Z}$ and a finite delay window `delays : Finset ℤ`. -/
def reconstructStimulusShift [Fintype Chan]
    (r : ℤ → Chan → ℝ) (delays : Finset ℤ) (g : ℤ → Chan → ℝ) (t : ℤ) : ℝ :=
  ∑ c : Chan, ∑ τ ∈ delays, r (t + τ) c * g τ c

/-- Definitional unfolding of `reconstructStimulusShift`. -/
lemma reconstructStimulusShift_def [Fintype Chan]
    (r : ℤ → Chan → ℝ) (delays : Finset ℤ) (g : ℤ → Chan → ℝ) (t : ℤ) :
    reconstructStimulusShift r delays g t =
      ∑ c : Chan, ∑ τ ∈ delays, r (t + τ) c * g τ c := by rfl

/-- Pointwise evaluation of `reconstructStimulusShift`. -/
@[simp, grind =]
lemma reconstructStimulusShift_apply [Fintype Chan]
    (r : ℤ → Chan → ℝ) (delays : Finset ℤ) (g : ℤ → Chan → ℝ) (t : ℤ) :
    reconstructStimulusShift r delays g t =
      ∑ c : Chan, ∑ τ ∈ delays, r (t + τ) c * g τ c := by rfl

/-- **Regularized least-squares decoder objective**:
$\mathcal{J}_\lambda(\mathbf{g}) = \sum_t (s_t - (R \mathbf{g})_t)^2 + \lambda \sum_{\tau, c}
g(\tau, c)^2$. -/
def ridgeDecoderObjective [Fintype Time] [Fintype Delay] [Fintype Chan]
    (R : Matrix Time (Delay × Chan) ℝ) (regParam : ℝ) (s : Time → ℝ)
    (g : Delay × Chan → ℝ) : ℝ :=
  (∑ t : Time, (s t - (R *ᵥ g) t) ^ 2) + regParam * ∑ p : Delay × Chan, g p ^ 2

/-- Definitional unfolding of `ridgeDecoderObjective`. -/
lemma ridgeDecoderObjective_def [Fintype Time] [Fintype Delay] [Fintype Chan]
    (R : Matrix Time (Delay × Chan) ℝ) (regParam : ℝ) (s : Time → ℝ)
    (g : Delay × Chan → ℝ) :
    ridgeDecoderObjective R regParam s g =
      (∑ t : Time, (s t - (R *ᵥ g) t) ^ 2) + regParam * ∑ p : Delay × Chan, g p ^ 2 := by rfl

/-- **Regularized least-squares (ridge) linear decoder** (Equation (6)):
$\mathbf{g} = (R^\top R + \lambda I)^{-1} R^\top s$. -/
def ridgeLinearDecoder [Fintype Time] [Fintype Delay] [Fintype Chan]
    [DecidableEq Delay] [DecidableEq Chan]
    (R : Matrix Time (Delay × Chan) ℝ) (regParam : ℝ) (s : Time → ℝ) :
    Delay × Chan → ℝ :=
  (Rᵀ * R + Matrix.diagonal (fun _ ↦ regParam))⁻¹ *ᵥ (Rᵀ *ᵥ s)

/-- Definitional unfolding of `ridgeLinearDecoder`. -/
lemma ridgeLinearDecoder_def [Fintype Time] [Fintype Delay] [Fintype Chan]
    [DecidableEq Delay] [DecidableEq Chan]
    (R : Matrix Time (Delay × Chan) ℝ) (regParam : ℝ) (s : Time → ℝ) :
    ridgeLinearDecoder R regParam s =
      (Rᵀ * R + Matrix.diagonal (fun _ ↦ regParam))⁻¹ *ᵥ (Rᵀ *ᵥ s) := by rfl

/-- **Correlation distortion measure** (Equation `\label{eq:distortion}`):
$D(\rho) = 1 - |\rho|$. -/
def correlationDistortion (ρ : ℝ) : ℝ :=
  1 - |ρ|

/-- Definitional unfolding of `correlationDistortion`. -/
lemma correlationDistortion_def (ρ : ℝ) :
    correlationDistortion ρ = 1 - |ρ| := by rfl

/-- **Decibel correlation distortion** $D_{\mathrm{dB}}(\rho) = 10 \log_{10}(1 - |\rho|)$
(Figure 3; mathematically meaningful on the domain $|\rho| < 1$). -/
def correlationDistortionDB (ρ : ℝ) : ℝ :=
  10 * Real.logb 10 (correlationDistortion ρ)

/-- Definitional unfolding of `correlationDistortionDB`. -/
lemma correlationDistortionDB_def (ρ : ℝ) :
    correlationDistortionDB ρ = 10 * Real.logb 10 (1 - |ρ|) := by rfl

/-- **Random-variable correlation distortion**
$D(\hat{S}, S; P) = 1 - |\mathrm{pearsonCorr}(\hat{S}, S, P)|$. -/
def rvCorrelationDistortion {Ω : Type*} [MeasurableSpace Ω]
    (S_hat S : Ω → ℝ) (P : Measure Ω) : ℝ :=
  correlationDistortion (pearsonCorr S_hat S P)

/-- Definitional unfolding of `rvCorrelationDistortion`. -/
lemma rvCorrelationDistortion_def {Ω : Type*} [MeasurableSpace Ω]
    (S_hat S : Ω → ℝ) (P : Measure Ω) :
    rvCorrelationDistortion S_hat S P = 1 - |pearsonCorr S_hat S P| := by rfl

/-- **Random-variable decibel correlation distortion**
$D_{\mathrm{dB}}(\hat{S}, S; P) = 10 \log_{10}(1 - |\mathrm{pearsonCorr}(\hat{S}, S, P)|)$. -/
def rvCorrelationDistortionDB {Ω : Type*} [MeasurableSpace Ω]
    (S_hat S : Ω → ℝ) (P : Measure Ω) : ℝ :=
  correlationDistortionDB (pearsonCorr S_hat S P)

/-- Definitional unfolding of `rvCorrelationDistortionDB`. -/
lemma rvCorrelationDistortionDB_def {Ω : Type*} [MeasurableSpace Ω]
    (S_hat S : Ω → ℝ) (P : Measure Ω) :
    rvCorrelationDistortionDB S_hat S P =
      10 * Real.logb 10 (1 - |pearsonCorr S_hat S P|) := by rfl

end StimulusReconstructionAndDistortionDefs

/-! ### 5. EEG rate redundancy definitions (Section 5) -/

section EEGRateRedundancyDefs

variable {n : ℕ} {Ω ι σ ε σHat : Type*} [MeasurableSpace Ω]
  [Fintype ι] [Nonempty ι]
  [MeasurableSpace σ] [StandardBorelSpace σ] [Nonempty σ]
  [MeasurableSpace ε] [StandardBorelSpace ε] [Nonempty ε]
  [MeasurableSpace σHat] [StandardBorelSpace σHat] [Nonempty σHat]

/-- **Minimum transfer-entropy rate from EEG electrodes to the reconstructed stimulus**
(Equation `\label{eq:Retohs}`):
$R_{E \to \hat{S}} \triangleq \min_{j \in \mathcal{LT}} \mathbb{TE}(E^n(j) \to \hat{S}^n)$. -/
def rateElectrodeToRecon (E : ι → Fin (n + 1) → Ω → ε) (S_hat : Fin (n + 1) → Ω → σHat)
    (P : Measure Ω) [IsFiniteMeasure P] : ℝ≥0∞ :=
  Finset.univ.inf' Finset.univ_nonempty fun j ↦ transferEntropy (E j) S_hat P

/-- Definitional unfolding of `rateElectrodeToRecon`. -/
lemma rateElectrodeToRecon_def (E : ι → Fin (n + 1) → Ω → ε) (S_hat : Fin (n + 1) → Ω → σHat)
    (P : Measure Ω) [IsFiniteMeasure P] :
    rateElectrodeToRecon E S_hat P =
      Finset.univ.inf' Finset.univ_nonempty fun j ↦ transferEntropy (E j) S_hat P := by rfl

/-- **Minimum transfer-entropy rate from the acoustic stimulus to the EEG electrodes**
(Equation `\label{eq:Rse}`):
$R_{S \to E} \triangleq \min_{j \in \mathcal{LT}} \mathbb{TE}(S^n \to E^n(j))$. -/
def rateStimulusToElectrode (S : Fin (n + 1) → Ω → σ) (E : ι → Fin (n + 1) → Ω → ε)
    (P : Measure Ω) [IsFiniteMeasure P] : ℝ≥0∞ :=
  Finset.univ.inf' Finset.univ_nonempty fun j ↦ transferEntropy S (E j) P

/-- Definitional unfolding of `rateStimulusToElectrode`. -/
lemma rateStimulusToElectrode_def (S : Fin (n + 1) → Ω → σ) (E : ι → Fin (n + 1) → Ω → ε)
    (P : Measure Ω) [IsFiniteMeasure P] :
    rateStimulusToElectrode S E P =
      Finset.univ.inf' Finset.univ_nonempty fun j ↦ transferEntropy S (E j) P := by rfl

/-- **Transfer-entropy rate from the acoustic stimulus to the reconstructed stimulus**
(Equation `\label{eq:Rss}`):
$R_{S \to \hat{S}} \triangleq \mathbb{TE}(S^n \to \hat{S}^n)$. -/
def rateStimulusToRecon (S : Fin (n + 1) → Ω → σ) (S_hat : Fin (n + 1) → Ω → σHat)
    (P : Measure Ω) [IsFiniteMeasure P] : ℝ≥0∞ :=
  transferEntropy S S_hat P

/-- Definitional unfolding of `rateStimulusToRecon`. -/
lemma rateStimulusToRecon_def (S : Fin (n + 1) → Ω → σ) (S_hat : Fin (n + 1) → Ω → σHat)
    (P : Measure Ω) [IsFiniteMeasure P] :
    rateStimulusToRecon S S_hat P = transferEntropy S S_hat P := by rfl

/-- **Brain-region directed rate redundancy upper bound** (Equation `\label{eq:RminLT}`):
$R \triangleq \min\bigl(R_{S \to \hat{S}}, R_{E \to \hat{S}}, R_{S \to E}\bigr)$. -/
def eegDirectedRedundancyBound (S : Fin (n + 1) → Ω → σ) (E : ι → Fin (n + 1) → Ω → ε)
    (S_hat : Fin (n + 1) → Ω → σHat) (P : Measure Ω) [IsFiniteMeasure P] : ℝ≥0∞ :=
  min (rateStimulusToRecon S S_hat P)
    (min (rateElectrodeToRecon E S_hat P) (rateStimulusToElectrode S E P))

/-- Definitional unfolding of `eegDirectedRedundancyBound`. -/
lemma eegDirectedRedundancyBound_def (S : Fin (n + 1) → Ω → σ) (E : ι → Fin (n + 1) → Ω → ε)
    (S_hat : Fin (n + 1) → Ω → σHat) (P : Measure Ω) [IsFiniteMeasure P] :
    eegDirectedRedundancyBound S E S_hat P =
      min (rateStimulusToRecon S S_hat P)
        (min (rateElectrodeToRecon E S_hat P) (rateStimulusToElectrode S E P)) := by rfl

end EEGRateRedundancyDefs

end Papers.arxiv_2501_16762

end
