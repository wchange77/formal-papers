module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sidong Guo, Sajani Vithana, Atefeh Gilani,
   Lalitha Sankar, Oliver Kosut, Flavio P. Calmon, "Feedback Coding Enables Inference-Time
   Covert Agentic Communication", arXiv:2609.24994 (v1), https://arxiv.org/abs/2609.24994.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.Distributions
public import PaperLib.Computability.Complexity.Negligible
public import PaperLib.Computability.Complexity.PseudorandomFunction
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.RateDistortion.InformationBottleneck.SideInformation
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Papers.arxiv_2609_24994.OptimalTransport

import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# System Framework, Threat Model, and Security Definitions for Black-Box LLM Steganography

This module formalizes Section 3 (*System Framework and Threat Model*, `Arxiv.tex:189-385`,
equation (1) and Definitions 1–6) together with the optimal-transport marginal total-variation
and Kullback-Leibler security bridges of Section 5 and Appendix B (`Arxiv.tex:562, 566-578,
910-914, 1222`) of Sidong Guo, Sajani Vithana, Atefeh Gilani, Lalitha Sankar, Oliver Kosut,
and Flavio P. Calmon, *"Feedback Coding Enables Inference-Time Covert Agentic Communication"*
(`arXiv:2609.24994v1`).

All results in this module are proved under the standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `megatheorem` dependencies.

## Main declarations

- **Base-2 Kullback-Leibler divergence on `PMF`** (`Arxiv.tex:200-206`, equation (1)):
  `pmfKLDivBits`, `pmfKLDivBits_eq_ofReal_of_support_subset` (bridging to
  `InformationTheory.pmfKLDivBase2`), `pmfKLDivBits_eq_top_of_not_support_subset`, and
  `pmfKLDivBits_eq_zero_iff`.
- **LLM communication channel** (`\label{channel}`, `Arxiv.tex:212-224`, equations (2)–(3)):
  `LLMChannel`, `LLMChannel.ofDeterministic`, `cleanNextToken`, `stegoNextToken`,
  `cleanTranscript`, and `length_le_of_mem_support_cleanTranscript`.
- **Black-box steganographic scheme** (`\label{stegosystem}`, `Arxiv.tex:309-321`, equation (4)):
  `BlackBoxStegoScheme` (parameterized by public session metadata `Meta`) and `inducedKeyPMF`.
- **Reliability, finite-length reliability function, and embedding rate**
  (`\label{def:reliability}`, `\label{rate}`, `Arxiv.tex:343-361`):
  `messageErrorProb`, `IsDeltaReliable`, `expectedTranscriptLen`, `avgExpectedStegoLen`,
  `reliabilityFunction`, and `embeddingRate`.
- **Passive average KL security and active OT marginal TV security**
  (`\label{cachin}`, `Arxiv.tex:363-369, 562, 910-914, 1222`):
  `keyMarginalChannel`, `IsSigmaSecureOnAverage`, `IsPerfectlySecureOnAverage`,
  `HasOTMarginalDeviation`, `hasOTMarginalDeviation_zero_iff`, `otLLMChannel`,
  `otTwoPhaseLLMChannel`, `isPerfectlySecureOnAverage_otLLMChannel`,
  `hasOTMarginalDeviation_zero_otLLMChannel`, `isPerfectlySecureOnAverage_otTwoPhaseLLMChannel`,
  and `hasOTMarginalDeviation_zero_otTwoPhaseLLMChannel`.
- **Adaptive API adversary, circuit realization, and cryptographic security**
  (`\label{crypto}`, `Arxiv.tex:372-383`, equation (9)):
  `APIAdversary`, `runAPIAdversary`, `runInteractiveAPIAdversary`, `runKeyedAPIAdversary`,
  `abs_runKeyedAPIAdversary_sub_eq_prfAdvantage`, `abs_runInteractiveAPIAdversary_sub_le`,
  `abs_runAPIAdversary_sub_le`, `realStegoExperiment`, `cleanCoverExperiment`,
  `stegoDistinguishingAdvantage`, `APIQueryWire`, `decodeAPIQueryStep`,
  `HasCanonicalQueryCodewords`, `IsRealizedByAdversaryCircuits`, `IsPolyTimeAdversaryFamily`,
  and `IsCryptographicallySecure`.
-/

public section

namespace Papers.arxiv_2609_24994

open scoped BigOperators ENNReal NNReal
open MeasureTheory

/-! ### 1. Base-2 Kullback-Leibler Divergence on `PMF` -/

section KLDivBits

variable {X : Type*}

/-- Extended-nonnegative base-2 KL divergence `D(P ‖ Q)` (in bits) on `PMF X`, evaluating to `⊤`
whenever `¬ P.support ⊆ Q.support`. -/
noncomputable def pmfKLDivBits (P Q : PMF X) : ℝ≥0∞ :=
  (@InformationTheory.klDiv X ⊤ (@PMF.toMeasure X ⊤ P) (@PMF.toMeasure X ⊤ Q)) /
    ENNReal.ofReal (Real.log 2)

/-- Propositional unfolding of `pmfKLDivBits`. -/
theorem pmfKLDivBits_def (P Q : PMF X) :
    pmfKLDivBits P Q =
      (@InformationTheory.klDiv X ⊤ (@PMF.toMeasure X ⊤ P) (@PMF.toMeasure X ⊤ Q)) /
        ENNReal.ofReal (Real.log 2) := by rfl

/-- Under `P.support ⊆ Q.support` on `[Fintype X]`, `pmfKLDivBits P Q` equals
`ENNReal.ofReal (PaperLib.InformationTheory.pmfKLDivBase2 P Q)`. -/
theorem pmfKLDivBits_eq_ofReal_of_support_subset [Fintype X] {P Q : PMF X}
    (h : P.support ⊆ Q.support) :
    pmfKLDivBits P Q = ENNReal.ofReal (PaperLib.InformationTheory.pmfKLDivBase2 P Q) := by
  let _ : MeasurableSpace X := ⊤
  have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  have hac : P.toMeasure ≪ Q.toMeasure := Measure.AbsolutelyContinuous.mk fun s _ hqs ↦ by
    rw [P.toMeasure_apply trivial]
    have hind : ∀ x : X, s.indicator P x = 0 := fun x ↦ by
      by_cases hx : x ∈ s
      · have hq0 : Q.toMeasure {x} = 0 :=
          measure_mono_null (Set.singleton_subset_iff.mpr hx) hqs
        rw [Q.toMeasure_apply_singleton x trivial] at hq0
        have hp0 : P x = 0 := by
          by_contra hpne
          exact h ((P.mem_support_iff x).mpr hpne) hq0
        simp [hx, hp0]
      · simp [hx]
    simp [hind]
  have hne_top : InformationTheory.klDiv P.toMeasure Q.toMeasure ≠ ⊤ :=
    InformationTheory.klDiv_ne_top hac Integrable.of_finite
  rw [pmfKLDivBits_def, PaperLib.InformationTheory.pmfKLDivBase2_eq_toReal_klDiv_div h,
    ENNReal.ofReal_div_of_pos (Real.log_pos one_lt_two), ENNReal.ofReal_toReal hne_top]

/-- When `¬ P.support ⊆ Q.support`, `pmfKLDivBits P Q` evaluates to `⊤` (`+∞`). -/
theorem pmfKLDivBits_eq_top_of_not_support_subset {P Q : PMF X}
    (h : ¬ P.support ⊆ Q.support) : pmfKLDivBits P Q = ⊤ := by
  let _ : MeasurableSpace X := ⊤
  have hnotac : ¬ P.toMeasure ≪ Q.toMeasure := fun hac ↦ h fun x hxP hxQ ↦ by
    rw [PMF.mem_support_iff] at hxP
    have hq0 : Q.toMeasure {x} = 0 := by rw [Q.toMeasure_apply_singleton x trivial, hxQ]
    have hp0 := hac hq0
    rw [P.toMeasure_apply_singleton x trivial] at hp0
    exact hxP hp0
  rw [pmfKLDivBits_def, InformationTheory.klDiv_of_not_ac hnotac]
  exact ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top

/-- Base-2 KL divergence `pmfKLDivBits P Q` vanishes if and only if `P = Q`. -/
@[simp]
theorem pmfKLDivBits_eq_zero_iff {P Q : PMF X} : pmfKLDivBits P Q = 0 ↔ P = Q := by
  let _ : MeasurableSpace X := ⊤
  rw [pmfKLDivBits_def, ENNReal.div_eq_zero_iff]
  simp only [ENNReal.ofReal_ne_top, or_false, InformationTheory.klDiv_eq_zero_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  ext x
  have hx := congrArg (fun μ : Measure X ↦ μ {x}) h
  exact (P.toMeasure_apply_singleton x trivial).symm.trans
    (hx.trans (Q.toMeasure_apply_singleton x trivial))

end KLDivBits

/-! ### 2. LLM Communication Channel (`\label{channel}`, eqs. (2)–(3)) -/

/-- Inference-time LLM communication channel inducing next-token distribution index `s_t` from
prompt `ρ` and history `x^{t-1}`, with base sampler `W_{X|S}` and stego sampler `W_{X|U,K,S}`. -/
structure LLMChannel (Prompt Token DistIdx CodeSym Key : Type*) where
  /-- Induced distribution rule `s_t ← Model(ρ, x^{t-1})`. -/
  induceDist : Prompt → List Token → PMF DistIdx
  /-- Unbiased base token sampler `W_{X|S}(· | s_t)`. -/
  baseSampler : DistIdx → PMF Token
  /-- Steganographic token sampler `W_{X|U,K,S}(· | u_t, k_t, s_t)`. -/
  stegoSampler : CodeSym → Key → DistIdx → PMF Token

section ChannelOps

variable {Prompt Token DistIdx CodeSym Key : Type*}

/-- Construct an `LLMChannel` when `s_t = induceDet ρ xs` is deterministic. -/
noncomputable def LLMChannel.ofDeterministic (induceDet : Prompt → List Token → DistIdx)
    (baseSampler : DistIdx → PMF Token) (stegoSampler : CodeSym → Key → DistIdx → PMF Token) :
    LLMChannel Prompt Token DistIdx CodeSym Key :=
  ⟨fun ρ xs ↦ PMF.pure (induceDet ρ xs), baseSampler, stegoSampler⟩

@[simp] theorem LLMChannel.ofDeterministic_induceDist (induceDet : Prompt → List Token → DistIdx)
    (baseSampler : DistIdx → PMF Token) (stegoSampler : CodeSym → Key → DistIdx → PMF Token)
    (ρ : Prompt) (xs : List Token) :
    (LLMChannel.ofDeterministic induceDet baseSampler stegoSampler).induceDist ρ xs =
      PMF.pure (induceDet ρ xs) := by rfl

@[simp] theorem LLMChannel.ofDeterministic_baseSampler (induceDet : Prompt → List Token → DistIdx)
    (baseSampler : DistIdx → PMF Token) (stegoSampler : CodeSym → Key → DistIdx → PMF Token) :
    (LLMChannel.ofDeterministic induceDet baseSampler stegoSampler).baseSampler = baseSampler := by
  rfl

@[simp] theorem LLMChannel.ofDeterministic_stegoSampler
    (induceDet : Prompt → List Token → DistIdx) (baseSampler : DistIdx → PMF Token)
    (stegoSampler : CodeSym → Key → DistIdx → PMF Token) :
    (LLMChannel.ofDeterministic induceDet baseSampler stegoSampler).stegoSampler =
      stegoSampler := by rfl

/-- Unbiased single-token distribution generated from prompt `ρ` and history `xs`. -/
noncomputable def cleanNextToken (chan : LLMChannel Prompt Token DistIdx CodeSym Key)
    (ρ : Prompt) (xs : List Token) : PMF Token :=
  (chan.induceDist ρ xs).bind chan.baseSampler

/-- Propositional unfolding of `cleanNextToken`. -/
theorem cleanNextToken_def (chan : LLMChannel Prompt Token DistIdx CodeSym Key)
    (ρ : Prompt) (xs : List Token) :
    cleanNextToken chan ρ xs = (chan.induceDist ρ xs).bind chan.baseSampler := by rfl

@[simp] theorem cleanNextToken_ofDeterministic (induceDet : Prompt → List Token → DistIdx)
    (baseSampler : DistIdx → PMF Token) (stegoSampler : CodeSym → Key → DistIdx → PMF Token)
    (ρ : Prompt) (xs : List Token) :
    cleanNextToken (LLMChannel.ofDeterministic induceDet baseSampler stegoSampler) ρ xs =
      baseSampler (induceDet ρ xs) := by simp [cleanNextToken]

/-- Steganographic single-token distribution generated from `(u, k, ρ, xs)`. -/
noncomputable def stegoNextToken (chan : LLMChannel Prompt Token DistIdx CodeSym Key)
    (u : CodeSym) (k : Key) (ρ : Prompt) (xs : List Token) : PMF Token :=
  (chan.induceDist ρ xs).bind (chan.stegoSampler u k)

/-- Propositional unfolding of `stegoNextToken`. -/
theorem stegoNextToken_def (chan : LLMChannel Prompt Token DistIdx CodeSym Key)
    (u : CodeSym) (k : Key) (ρ : Prompt) (xs : List Token) :
    stegoNextToken chan u k ρ xs = (chan.induceDist ρ xs).bind (chan.stegoSampler u k) := by rfl

@[simp] theorem stegoNextToken_ofDeterministic (induceDet : Prompt → List Token → DistIdx)
    (baseSampler : DistIdx → PMF Token) (stegoSampler : CodeSym → Key → DistIdx → PMF Token)
    (u : CodeSym) (k : Key) (ρ : Prompt) (xs : List Token) :
    stegoNextToken (LLMChannel.ofDeterministic induceDet baseSampler stegoSampler) u k ρ xs =
      stegoSampler u k (induceDet ρ xs) := by simp [stegoNextToken]

/-- Autoregressive clean covertext generator sampling tokens until `isEOS` or `budget = 0`. -/
noncomputable def cleanTranscript (chan : LLMChannel Prompt Token DistIdx CodeSym Key)
    (isEOS : Token → Bool) : ℕ → Prompt → List Token → PMF (List Token)
  | 0, _, _ => PMF.pure []
  | b + 1, ρ, history =>
      (cleanNextToken chan ρ history).bind fun x ↦
        if isEOS x then PMF.pure [x]
        else (cleanTranscript chan isEOS b ρ (history ++ [x])).map (x :: ·)

@[simp] theorem cleanTranscript_zero (chan : LLMChannel Prompt Token DistIdx CodeSym Key)
    (isEOS : Token → Bool) (ρ : Prompt) (history : List Token) :
    cleanTranscript chan isEOS 0 ρ history = PMF.pure [] := by rfl

/-- One-step unfolding of `cleanTranscript` at positive token budget `b + 1`. -/
theorem cleanTranscript_succ (chan : LLMChannel Prompt Token DistIdx CodeSym Key)
    (isEOS : Token → Bool) (b : ℕ) (ρ : Prompt) (history : List Token) :
    cleanTranscript chan isEOS (b + 1) ρ history =
      (cleanNextToken chan ρ history).bind fun x ↦
        if isEOS x then PMF.pure [x]
        else (cleanTranscript chan isEOS b ρ (history ++ [x])).map (x :: ·) := by rfl

/-- Every transcript in `(cleanTranscript chan isEOS budget ρ history).support` has length at most
`budget`. -/
theorem length_le_of_mem_support_cleanTranscript
    (chan : LLMChannel Prompt Token DistIdx CodeSym Key) (isEOS : Token → Bool) :
    ∀ (budget : ℕ) (ρ : Prompt) (history xs : List Token),
      xs ∈ (cleanTranscript chan isEOS budget ρ history).support → xs.length ≤ budget
  | 0, _, _, xs, hxs => by
      rw [cleanTranscript_zero, PMF.support_pure, Set.mem_singleton_iff] at hxs; simp [hxs]
  | b + 1, ρ, history, xs, hxs => by
      rw [cleanTranscript_succ, PMF.mem_support_bind_iff] at hxs
      rcases hxs with ⟨x, _, hxs⟩
      split_ifs at hxs with heos
      · rw [PMF.support_pure, Set.mem_singleton_iff] at hxs; simp [hxs]
      · rw [PMF.mem_support_map_iff] at hxs; rcases hxs with ⟨ys, hys, rfl⟩
        simpa using Nat.succ_le_succ
          (length_le_of_mem_support_cleanTranscript chan isEOS b ρ (history ++ [x]) ys hys)

/-- With `isEOS = fun _ ↦ false`, `cleanTranscript` always emits a list of length `budget`. -/
theorem length_eq_of_mem_support_cleanTranscript_false
    (chan : LLMChannel Prompt Token DistIdx CodeSym Key) :
    ∀ (budget : ℕ) (ρ : Prompt) (history xs : List Token),
      xs ∈ (cleanTranscript chan (fun _ ↦ false) budget ρ history).support → xs.length = budget
  | 0, _, _, xs, hxs => by
      rw [cleanTranscript_zero, PMF.support_pure, Set.mem_singleton_iff] at hxs; simp [hxs]
  | b + 1, ρ, history, xs, hxs => by
      rw [cleanTranscript_succ, PMF.mem_support_bind_iff] at hxs
      rcases hxs with ⟨x, _, hxs⟩
      simp only [Bool.false_eq_true, ↓reduceIte, PMF.mem_support_map_iff] at hxs
      rcases hxs with ⟨ys, hys, rfl⟩
      simpa using congrArg Nat.succ
        (length_eq_of_mem_support_cleanTranscript_false chan b ρ (history ++ [x]) ys hys)

end ChannelOps

/-! ### 3. Black-Box Steganographic Scheme (`\label{stegosystem}`, eq. (4)) -/

/-- Receiver-black-box steganographic scheme `(KeyGen, Enc, Dec)` with public per-session
metadata `Meta` (e.g., session nonce): `dec` accesses only `KeyMat`, `Meta`, and `List Token`,
with zero access to `LLMChannel`, `Prompt`, or `DistIdx`. -/
structure BlackBoxStegoScheme
    (Prompt Token DistIdx CodeSym Key Seed KeyMat Msg Meta : Type*) where
  /-- Key generation mapping shared seed `κ` to keying material `K`. -/
  keyGen : Seed → PMF KeyMat
  /-- Inference-time encoder producing public metadata and variable-length stegotext
  `(meta, x^τ)`. -/
  enc : LLMChannel Prompt Token DistIdx CodeSym Key →
    KeyMat → Msg → Prompt → PMF (Meta × List Token)
  /-- Model- and prompt-agnostic black-box decoder producing message estimate `m̂`. -/
  dec : KeyMat → Meta → List Token → PMF Msg

section SchemeMetrics

variable {Prompt Token DistIdx CodeSym Key Seed KeyMat Msg Meta : Type*}

/-- Keying-material distribution induced by a uniform seed `κ ∈ Seed` pushed through `keyGen`. -/
noncomputable def inducedKeyPMF [Fintype Seed] [Nonempty Seed]
    (scheme : BlackBoxStegoScheme Prompt Token DistIdx CodeSym Key Seed KeyMat Msg Meta) :
    PMF KeyMat :=
  (PMF.uniformFintype Seed).bind scheme.keyGen

/-- Propositional unfolding of `inducedKeyPMF`. -/
theorem inducedKeyPMF_def [Fintype Seed] [Nonempty Seed]
    (scheme : BlackBoxStegoScheme Prompt Token DistIdx CodeSym Key Seed KeyMat Msg Meta) :
    inducedKeyPMF scheme = (PMF.uniformFintype Seed).bind scheme.keyGen := by rfl

/-! ### 4. Reliability, Finite-Length Reliability Function, and Embedding Rate -/

section ReliabilityDefs

variable [Fintype Seed] [Nonempty Seed] [Fintype Msg] [DecidableEq Msg]
  (scheme : BlackBoxStegoScheme Prompt Token DistIdx CodeSym Key Seed KeyMat Msg Meta)
  (chan : LLMChannel Prompt Token DistIdx CodeSym Key) (ρ : Prompt)

/-- Average message-decoding error probability `P_e` over uniform `Msg` and `inducedKeyPMF`. -/
noncomputable def messageErrorProb : ℝ :=
  (1 / (Fintype.card Msg : ℝ)) *
    ∑ m : Msg,
      (((inducedKeyPMF scheme).bind fun K ↦
        (scheme.enc chan K m ρ).bind fun ⟨meta_, xs⟩ ↦
          (scheme.dec K meta_ xs).map fun mhat ↦ decide (mhat ≠ m)) true).toReal

/-- Propositional unfolding of `messageErrorProb`. -/
theorem messageErrorProb_def :
    messageErrorProb scheme chan ρ =
      (1 / (Fintype.card Msg : ℝ)) *
        ∑ m : Msg,
          (((inducedKeyPMF scheme).bind fun K ↦
            (scheme.enc chan K m ρ).bind fun ⟨meta_, xs⟩ ↦
              (scheme.dec K meta_ xs).map fun mhat ↦ decide (mhat ≠ m)) true).toReal := by rfl

/-- Average message-decoding error probability is nonnegative. -/
theorem messageErrorProb_nonneg : 0 ≤ messageErrorProb scheme chan ρ := by
  rw [messageErrorProb_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)

/-- Average message-decoding error probability never exceeds `1`. -/
theorem messageErrorProb_le_one [Nonempty Msg] : messageErrorProb scheme chan ρ ≤ 1 := by
  rw [messageErrorProb_def]; simp only [Nat.cast_one]
  rw [one_div_mul_eq_div, div_le_one (Nat.cast_pos.mpr Fintype.card_pos)]
  calc ∑ m : Msg,
      (((inducedKeyPMF scheme).bind fun K ↦
        (scheme.enc chan K m ρ).bind fun ⟨meta_, xs⟩ ↦
          (scheme.dec K meta_ xs).map fun mhat ↦ decide (mhat ≠ m)) true).toReal
      ≤ ∑ _ : Msg, (1 : ℝ) := Finset.sum_le_sum fun _ _ ↦
          ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ _)
    _ = Fintype.card Msg := by simp

/-- `δ`-reliability at prompt `ρ`: `δ ∈ [0, 1]` and `messageErrorProb scheme chan ρ ≤ δ`. -/
def IsDeltaReliable (δ : ℝ) : Prop :=
  δ ∈ Set.Icc (0 : ℝ) 1 ∧ messageErrorProb scheme chan ρ ≤ δ

/-- Propositional unfolding of `IsDeltaReliable`. -/
theorem isDeltaReliable_def (δ : ℝ) :
    IsDeltaReliable scheme chan ρ δ =
      (δ ∈ Set.Icc (0 : ℝ) 1 ∧ messageErrorProb scheme chan ρ ≤ δ) := by rfl

@[simp] theorem isDeltaReliable_iff (δ : ℝ) :
    IsDeltaReliable scheme chan ρ δ ↔
      δ ∈ Set.Icc (0 : ℝ) 1 ∧ messageErrorProb scheme chan ρ ≤ δ := by rfl

/-- Monotonicity of `IsDeltaReliable` in `δ ≤ δ' ≤ 1`. -/
theorem IsDeltaReliable.mono {scheme : BlackBoxStegoScheme Prompt Token DistIdx CodeSym Key
    Seed KeyMat Msg Meta} {chan : LLMChannel Prompt Token DistIdx CodeSym Key} {ρ : Prompt}
    {δ δ' : ℝ} (h : IsDeltaReliable scheme chan ρ δ) (hle : δ ≤ δ') (h1 : δ' ≤ 1) :
    IsDeltaReliable scheme chan ρ δ' := ⟨⟨h.1.1.trans hle, h1⟩, h.2.trans hle⟩

end ReliabilityDefs

/-- Expected generated transcript length `𝔼[τ]` of `T : PMF (List Token)`. -/
noncomputable def expectedTranscriptLen (T : PMF (List Token)) : ℝ :=
  ∑' xs : List Token, (xs.length : ℝ) * (T xs).toReal

/-- Propositional unfolding of `expectedTranscriptLen`. -/
theorem expectedTranscriptLen_def (T : PMF (List Token)) :
    expectedTranscriptLen T = ∑' xs : List Token, (xs.length : ℝ) * (T xs).toReal := by rfl

/-- Expected transcript length is nonnegative. -/
theorem expectedTranscriptLen_nonneg (T : PMF (List Token)) : 0 ≤ expectedTranscriptLen T :=
  tsum_nonneg fun _ ↦ mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg

@[simp] theorem expectedTranscriptLen_pure (xs : List Token) :
    expectedTranscriptLen (PMF.pure xs) = (xs.length : ℝ) := by
  rw [expectedTranscriptLen_def, tsum_eq_single xs]
  · simp
  · intro ys hne; simp [PMF.pure_apply, hne]

/-- Summability of real weights `a ↦ (P a).toReal` to `1` for any `P : PMF α`. -/
theorem hasSum_pmf_toReal {α : Type*} (P : PMF α) : HasSum (fun a : α ↦ (P a).toReal) 1 := by
  have h1 : ∑' a : α, (P a).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq P.apply_ne_top, P.tsum_coe, ENNReal.toReal_one]
  rw [← h1]; exact ENNReal.hasSum_toReal (by simp [P.tsum_coe])

/-- Uniform kernel bound on `|(P.bind K₁ true).toReal - (P.bind K₂ true).toReal|`. -/
theorem abs_pmf_bind_true_sub_le {α : Type*} (P : PMF α) (K₁ K₂ : α → PMF Bool)
    {ε : ℝ} (hK : ∀ a : α, |(K₁ a true).toReal - (K₂ a true).toReal| ≤ ε) :
    |(P.bind K₁ true).toReal - (P.bind K₂ true).toReal| ≤ ε := by
  have hbd : ∀ K : α → PMF Bool,
      HasSum (fun a : α ↦ (P a).toReal * (K a true).toReal) ((P.bind K true).toReal) := fun K ↦ by
    have hne : ∑' a : α, P a * K a true ≠ ⊤ := by
      rw [← PMF.bind_apply]; exact (P.bind K).apply_ne_top true
    rw [PMF.bind_apply, ENNReal.tsum_toReal_eq fun a ↦
      ENNReal.mul_ne_top (P.apply_ne_top a) ((K a).apply_ne_top true)]
    simpa only [ENNReal.toReal_mul] using ENNReal.hasSum_toReal hne
  rw [← ((hbd K₁).sub (hbd K₂)).tsum_eq, ← Real.norm_eq_abs]
  have hpt : ∀ a : α,
      ‖(P a).toReal * (K₁ a true).toReal - (P a).toReal * (K₂ a true).toReal‖ ≤
        (P a).toReal * ε := fun a ↦ by
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_of_nonneg_left (hK a) ENNReal.toReal_nonneg
  have hdom : HasSum (fun a : α ↦ (P a).toReal * ε) ε := by
    simpa using (hasSum_pmf_toReal P).mul_right ε
  have hsn : Summable (fun a : α ↦
      ‖(P a).toReal * (K₁ a true).toReal - (P a).toReal * (K₂ a true).toReal‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpt hdom.summable
  exact (norm_tsum_le_tsum_norm hsn).trans
    ((hsn.tsum_le_tsum hpt hdom.summable).trans hdom.tsum_eq.le)

/-- Difference of Boolean event probabilities never exceeds `1`. -/
theorem abs_pmf_true_sub_le_one (P Q : PMF Bool) : |(P true).toReal - (Q true).toReal| ≤ 1 := by
  have h01 : ∀ R : PMF Bool, 0 ≤ (R true).toReal ∧ (R true).toReal ≤ 1 := fun R ↦
    ⟨ENNReal.toReal_nonneg, ENNReal.toReal_mono ENNReal.one_ne_top (R.coe_le_one true)⟩
  obtain ⟨hp0, hp1⟩ := h01 P; obtain ⟨hq0, hq1⟩ := h01 Q
  rw [abs_le]; exact ⟨by linarith, by linarith⟩

/-- Pushing `PMF.uniformFintype α` forward along an equivalence `e : α ≃ β` yields
`PMF.uniformFintype β`. -/
theorem map_equiv_uniformFintype {α β : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] (e : α ≃ β) :
    (PMF.uniformFintype α).map e = PMF.uniformFintype β := by
  classical
  ext b; rw [PMF.map_apply, tsum_eq_single (e.symm b)]
  · simp [Fintype.card_congr e]
  · intro a ha; simp [show b ≠ e a from fun h ↦ ha (e.injective (by simp [← h]))]

/-- Binding an independent product `P.prod Q` unfolds into sequential binds on `P` then `Q`. -/
theorem prod_bind_eq {α β γ : Type*} (P : PMF α) (Q : PMF β) (f : α × β → PMF γ) :
    (P.prod Q).bind f = P.bind fun a ↦ Q.bind fun b ↦ f (a, b) := by
  ext c; rw [PMF.bind_apply, PMF.bind_apply, _root_.tsum_prod']
  refine tsum_congr fun a ↦ ?_
  rw [PMF.bind_apply]; simp_rw [PMF.prod_apply, mul_assoc]; rw [ENNReal.tsum_mul_left]

/-- Uniform distribution on `α × β` factors as
`(PMF.uniformFintype α).prod (PMF.uniformFintype β)`. -/
theorem uniformFintype_prod_eq (α β : Type*) [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] :
    PMF.uniformFintype (α × β) = (PMF.uniformFintype α).prod (PMF.uniformFintype β) := by
  ext ⟨a, b⟩
  rw [PMF.uniformFintype_apply, PMF.prod_apply, PMF.uniformFintype_apply,
    PMF.uniformFintype_apply, Fintype.card_prod, Nat.cast_mul,
    ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
      (Or.inl (ENNReal.natCast_ne_top _))]

/-- First-coordinate marginal of `p.prod q` equals `p`. -/
theorem map_fst_prod_eq {α β : Type*} (p : PMF α) (q : PMF β) : (p.prod q).map Prod.fst = p := by
  classical
  ext a; rw [PMF.map_apply, _root_.tsum_prod']
  have hrow : ∀ a' : α, (∑' b : β, if a = (a', b).1 then (p.prod q) (a', b) else 0) =
      if a = a' then p a' else 0 := fun a' ↦ by
    by_cases ha : a = a' <;> simp [ha, ENNReal.tsum_mul_left, q.tsum_coe]
  simp_rw [hrow]; simp

/-- Second-coordinate marginal of `p.prod q` equals `q`. -/
theorem map_snd_prod_eq {α β : Type*} (p : PMF α) (q : PMF β) : (p.prod q).map Prod.snd = q := by
  classical
  ext b; rw [PMF.map_apply, _root_.tsum_prod', _root_.tsum_comm]
  have hcol : ∀ b' : β, (∑' a : α, if b = (a, b').2 then (p.prod q) (a, b') else 0) =
      if b = b' then q b' else 0 := fun b' ↦ by
    by_cases hb : b = b' <;> simp [hb, ENNReal.tsum_mul_right, p.tsum_coe]
  simp_rw [hcol]; simp

/-- Summability of `xs ↦ xs.length * (T xs).toReal` whenever `∀ xs ∈ T.support, xs.length ≤ B`. -/
theorem summable_expectedTranscriptLen_of_length_le (T : PMF (List Token))
    (B : ℕ) (hB : ∀ xs ∈ T.support, xs.length ≤ B) :
    Summable (fun xs : List Token ↦ (xs.length : ℝ) * (T xs).toReal) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg)
    (fun xs ↦ ?_) ((hasSum_pmf_toReal T).summable.mul_left (B : ℝ))
  by_cases hxs : xs ∈ T.support
  · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hB xs hxs)) ENNReal.toReal_nonneg
  · rw [PMF.mem_support_iff, not_not] at hxs; simp [hxs]

/-- Upper bound `expectedTranscriptLen T ≤ B` whenever `∀ xs ∈ T.support, xs.length ≤ B`. -/
theorem expectedTranscriptLen_le_of_length_le (T : PMF (List Token))
    (B : ℕ) (hB : ∀ xs ∈ T.support, xs.length ≤ B) : expectedTranscriptLen T ≤ B := by
  rw [expectedTranscriptLen_def]
  have hdom : HasSum (fun xs : List Token ↦ (B : ℝ) * (T xs).toReal) B := by
    simpa using (hasSum_pmf_toReal T).mul_left (B : ℝ)
  refine ((summable_expectedTranscriptLen_of_length_le T B hB).tsum_le_tsum (fun xs ↦ ?_)
    hdom.summable).trans hdom.tsum_eq.le
  by_cases hxs : xs ∈ T.support
  · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hB xs hxs)) ENNReal.toReal_nonneg
  · rw [PMF.mem_support_iff, not_not] at hxs; simp [hxs]

/-- Expected length of `cleanTranscript` with token budget `budget` is at most `budget`. -/
theorem expectedTranscriptLen_cleanTranscript_le
    (chan : LLMChannel Prompt Token DistIdx CodeSym Key)
    (isEOS : Token → Bool) (budget : ℕ) (ρ : Prompt) (history : List Token) :
    expectedTranscriptLen (cleanTranscript chan isEOS budget ρ history) ≤ budget :=
  expectedTranscriptLen_le_of_length_le _ budget
    (length_le_of_mem_support_cleanTranscript chan isEOS budget ρ history)

/-- Average expected stegotext length `𝔼[τ]` under uniform message prior and `inducedKeyPMF`. -/
noncomputable def avgExpectedStegoLen
    [Fintype Seed] [Nonempty Seed] [Fintype Msg] [Nonempty Msg]
    (scheme : BlackBoxStegoScheme Prompt Token DistIdx CodeSym Key Seed KeyMat Msg Meta)
    (chan : LLMChannel Prompt Token DistIdx CodeSym Key) (ρ : Prompt) : ℝ :=
  expectedTranscriptLen ((PMF.uniformFintype Msg).bind fun m ↦
    (inducedKeyPMF scheme).bind fun K ↦ (scheme.enc chan K m ρ).map Prod.snd)

/-- Propositional unfolding of `avgExpectedStegoLen`. -/
theorem avgExpectedStegoLen_def
    [Fintype Seed] [Nonempty Seed] [Fintype Msg] [Nonempty Msg]
    (scheme : BlackBoxStegoScheme Prompt Token DistIdx CodeSym Key Seed KeyMat Msg Meta)
    (chan : LLMChannel Prompt Token DistIdx CodeSym Key) (ρ : Prompt) :
    avgExpectedStegoLen scheme chan ρ =
      expectedTranscriptLen ((PMF.uniformFintype Msg).bind fun m ↦
        (inducedKeyPMF scheme).bind fun K ↦ (scheme.enc chan K m ρ).map Prod.snd) := by rfl

/-- Average expected stegotext length is nonnegative. -/
theorem avgExpectedStegoLen_nonneg
    [Fintype Seed] [Nonempty Seed] [Fintype Msg] [Nonempty Msg]
    (scheme : BlackBoxStegoScheme Prompt Token DistIdx CodeSym Key Seed KeyMat Msg Meta)
    (chan : LLMChannel Prompt Token DistIdx CodeSym Key) (ρ : Prompt) :
    0 ≤ avgExpectedStegoLen scheme chan ρ :=
  expectedTranscriptLen_nonneg _

/-- Support length bound `≤ B` on `scheme.enc` implies `avgExpectedStegoLen ≤ B`. -/
theorem avgExpectedStegoLen_le_of_length_le
    [Fintype Seed] [Nonempty Seed] [Fintype Msg] [Nonempty Msg]
    (scheme : BlackBoxStegoScheme Prompt Token DistIdx CodeSym Key Seed KeyMat Msg Meta)
    (chan : LLMChannel Prompt Token DistIdx CodeSym Key) (ρ : Prompt) (B : ℕ)
    (hB : ∀ K m meta_ xs, (meta_, xs) ∈ (scheme.enc chan K m ρ).support → xs.length ≤ B) :
    avgExpectedStegoLen scheme chan ρ ≤ B := by
  refine expectedTranscriptLen_le_of_length_le _ B fun xs hxs ↦ ?_
  rw [PMF.mem_support_bind_iff] at hxs; rcases hxs with ⟨m, _, hxs⟩
  rw [PMF.mem_support_bind_iff] at hxs; rcases hxs with ⟨K, _, hxs⟩
  rw [PMF.mem_support_map_iff] at hxs; rcases hxs with ⟨⟨meta_, xs'⟩, hmem, rfl⟩
  exact hB K m meta_ xs' hmem

/-- Finite-length reliability function `E = -(1 / 𝔼[τ]) log₂ P_e`. -/
noncomputable def reliabilityFunction (expectedLen errProb : ℝ) : ℝ :=
  -(1 / expectedLen) * Real.logb 2 errProb

/-- Propositional unfolding of `reliabilityFunction`. -/
theorem reliabilityFunction_def (expectedLen errProb : ℝ) :
    reliabilityFunction expectedLen errProb = -(1 / expectedLen) * Real.logb 2 errProb := by rfl

@[simp]
theorem reliabilityFunction_one_right (expectedLen : ℝ) :
    reliabilityFunction expectedLen 1 = 0 := by simp [reliabilityFunction]

/-- Nonnegativity of `reliabilityFunction L Pe` for `0 < L` and `Pe ∈ (0, 1]`. -/
theorem reliabilityFunction_nonneg {L Pe : ℝ} (hL : 0 < L) (hPe0 : 0 < Pe) (hPe1 : Pe ≤ 1) :
    0 ≤ reliabilityFunction L Pe := by
  rw [reliabilityFunction_def, Real.logb, neg_mul, neg_nonneg]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hPe0.le hPe1) (Real.log_pos one_lt_two).le)

/-- Strict positivity of `reliabilityFunction L Pe` for `0 < L` and `Pe ∈ (0, 1)`. -/
theorem reliabilityFunction_pos {L Pe : ℝ} (hL : 0 < L) (hPe0 : 0 < Pe) (hPe1 : Pe < 1) :
    0 < reliabilityFunction L Pe := by
  rw [reliabilityFunction_def, Real.logb, neg_mul, neg_pos]
  exact mul_neg_of_pos_of_neg (by positivity)
    (div_neg_of_neg_of_pos (Real.log_neg hPe0 hPe1) (Real.log_pos one_lt_two))

/-- Strict antitonicity of `reliabilityFunction L` in the error probability on `(0, ∞)`. -/
theorem reliabilityFunction_strictAnti_errProb {L Pe₁ Pe₂ : ℝ} (hL : 0 < L)
    (hPe₁ : 0 < Pe₁) (hlt : Pe₁ < Pe₂) :
    reliabilityFunction L Pe₂ < reliabilityFunction L Pe₁ := by
  rw [reliabilityFunction_def, reliabilityFunction_def, Real.logb, Real.logb]
  have hlog := div_lt_div_of_pos_right (Real.log_lt_log hPe₁ hlt) (Real.log_pos one_lt_two)
  have hinv : 0 < 1 / L := one_div_pos.mpr hL
  nlinarith

/-- Embedding rate `R = (log₂ |M|) / 𝔼[τ]` in bits per generated token. -/
noncomputable def embeddingRate (M : Type*) [Fintype M] (expectedLen : ℝ) : ℝ :=
  Real.logb 2 (Fintype.card M) / expectedLen

/-- Propositional unfolding of `embeddingRate`. -/
theorem embeddingRate_def (M : Type*) [Fintype M] (expectedLen : ℝ) :
    embeddingRate M expectedLen = Real.logb 2 (Fintype.card M) / expectedLen := by rfl

/-- Embedding rate is nonnegative whenever `0 ≤ expectedLen`. -/
theorem embeddingRate_nonneg (M : Type*) [Fintype M] {L : ℝ} (hL : 0 ≤ L) :
    0 ≤ embeddingRate M L := by
  rw [embeddingRate_def, Real.logb]
  refine div_nonneg (div_nonneg ?_ (Real.log_pos one_lt_two).le) hL
  rcases Nat.eq_zero_or_pos (Fintype.card M) with h0 | hpos
  · simp [h0]
  · exact Real.log_nonneg (Nat.one_le_cast.mpr hpos)

/-- Embedding rate is strictly positive whenever `1 < Fintype.card M` and `0 < expectedLen`. -/
theorem embeddingRate_pos (M : Type*) [Fintype M] (hM : 1 < Fintype.card M) {L : ℝ} (hL : 0 < L) :
    0 < embeddingRate M L := by
  rw [embeddingRate_def, Real.logb]
  exact div_pos (div_pos (Real.log_pos (Nat.one_lt_cast.mpr hM)) (Real.log_pos one_lt_two)) hL

end SchemeMetrics

/-! ### 5. Passive Average KL Security and Active OT Marginal TV Security -/

section MarginalSecurity

variable {Prompt Token DistIdx CodeSym Key : Type*}

/-- Key-marginalized steganographic channel `∑_k P_K(k) W_{X|U,K,S}(· | u, k, s)`. -/
noncomputable def keyMarginalChannel (chan : LLMChannel Prompt Token DistIdx CodeSym Key)
    (PK : PMF Key) (u : CodeSym) (s : DistIdx) : PMF Token :=
  PK.bind fun k ↦ chan.stegoSampler u k s

/-- Propositional unfolding of `keyMarginalChannel`. -/
theorem keyMarginalChannel_def (chan : LLMChannel Prompt Token DistIdx CodeSym Key)
    (PK : PMF Key) (u : CodeSym) (s : DistIdx) :
    keyMarginalChannel chan PK u s = PK.bind fun k ↦ chan.stegoSampler u k s := by rfl

/-- Pointwise evaluation of `keyMarginalChannel`. -/
theorem keyMarginalChannel_eval (chan : LLMChannel Prompt Token DistIdx CodeSym Key)
    (PK : PMF Key) (u : CodeSym) (s : DistIdx) (x : Token) :
    keyMarginalChannel chan PK u s x = ∑' k : Key, PK k * chan.stegoSampler u k s x := by
  rw [keyMarginalChannel_def, PMF.bind_apply]

/-- Passive `σ`-security on average: `0 ≤ σ` and per-(state, input) base-2 KL is at most `σ`. -/
def IsSigmaSecureOnAverage (chan : LLMChannel Prompt Token DistIdx CodeSym Key)
    (PK : PMF Key) (σ : ℝ) : Prop :=
  0 ≤ σ ∧ ∀ (s : DistIdx) (u : CodeSym),
    pmfKLDivBits (chan.baseSampler s) (keyMarginalChannel chan PK u s) ≤ ENNReal.ofReal σ

/-- Propositional unfolding of `IsSigmaSecureOnAverage`. -/
theorem isSigmaSecureOnAverage_def (chan : LLMChannel Prompt Token DistIdx CodeSym Key)
    (PK : PMF Key) (σ : ℝ) :
    IsSigmaSecureOnAverage chan PK σ =
      (0 ≤ σ ∧ ∀ (s : DistIdx) (u : CodeSym),
        pmfKLDivBits (chan.baseSampler s) (keyMarginalChannel chan PK u s) ≤
          ENNReal.ofReal σ) := by rfl

@[simp] theorem isSigmaSecureOnAverage_iff (chan : LLMChannel Prompt Token DistIdx CodeSym Key)
    (PK : PMF Key) (σ : ℝ) :
    IsSigmaSecureOnAverage chan PK σ ↔
      0 ≤ σ ∧ ∀ (s : DistIdx) (u : CodeSym),
        pmfKLDivBits (chan.baseSampler s) (keyMarginalChannel chan PK u s) ≤
          ENNReal.ofReal σ := by rfl

/-- Monotonicity of `IsSigmaSecureOnAverage` in `σ ≤ σ'`. -/
theorem IsSigmaSecureOnAverage.mono {chan : LLMChannel Prompt Token DistIdx CodeSym Key}
    {PK : PMF Key} {σ σ' : ℝ} (h : IsSigmaSecureOnAverage chan PK σ) (hle : σ ≤ σ') :
    IsSigmaSecureOnAverage chan PK σ' :=
  ⟨h.1.trans hle, fun s u ↦ (h.2 s u).trans (ENNReal.ofReal_le_ofReal hle)⟩

/-- Complete-lattice `iSup` characterization of `IsSigmaSecureOnAverage` for `0 ≤ σ`. -/
theorem isSigmaSecureOnAverage_iff_iSup (chan : LLMChannel Prompt Token DistIdx CodeSym Key)
    (PK : PMF Key) {σ : ℝ} (hσ : 0 ≤ σ) :
    IsSigmaSecureOnAverage chan PK σ ↔
      (⨆ (s : DistIdx) (u : CodeSym),
        pmfKLDivBits (chan.baseSampler s) (keyMarginalChannel chan PK u s)) ≤
          ENNReal.ofReal σ := by
  simp [IsSigmaSecureOnAverage, hσ, iSup_le_iff]

/-- Perfect security on average (`σ = 0` passive KL security). -/
def IsPerfectlySecureOnAverage (chan : LLMChannel Prompt Token DistIdx CodeSym Key)
    (PK : PMF Key) : Prop :=
  IsSigmaSecureOnAverage chan PK 0

/-- Propositional unfolding of `IsPerfectlySecureOnAverage`. -/
theorem isPerfectlySecureOnAverage_def (chan : LLMChannel Prompt Token DistIdx CodeSym Key)
    (PK : PMF Key) : IsPerfectlySecureOnAverage chan PK = IsSigmaSecureOnAverage chan PK 0 := by rfl

/-- Perfect average KL security holds iff `keyMarginalChannel chan PK u s = chan.baseSampler s`
for all `s` and `u`. -/
@[simp] theorem isPerfectlySecureOnAverage_iff (chan : LLMChannel Prompt Token DistIdx CodeSym Key)
    (PK : PMF Key) :
    IsPerfectlySecureOnAverage chan PK ↔
      ∀ (s : DistIdx) (u : CodeSym), keyMarginalChannel chan PK u s = chan.baseSampler s := by
  simp only [IsPerfectlySecureOnAverage, IsSigmaSecureOnAverage, le_refl, true_and,
    ENNReal.ofReal_zero, nonpos_iff_eq_zero, pmfKLDivBits_eq_zero_iff]
  exact ⟨fun h s u ↦ (h s u).symm, fun h s u ↦ (h s u).symm⟩

/-- Active per-token TV marginal constraint `sup_{s, u} ‖P_stego - P_base‖_TV ≤ η`. -/
def HasOTMarginalDeviation [Fintype Token] (chan : LLMChannel Prompt Token DistIdx CodeSym Key)
    (PK : PMF Key) (η : ℝ) : Prop :=
  0 ≤ η ∧ ∀ (s : DistIdx) (u : CodeSym),
    Computability.statisticalDistance (keyMarginalChannel chan PK u s) (chan.baseSampler s) ≤ η

/-- Propositional unfolding of `HasOTMarginalDeviation`. -/
theorem hasOTMarginalDeviation_def [Fintype Token]
    (chan : LLMChannel Prompt Token DistIdx CodeSym Key) (PK : PMF Key) (η : ℝ) :
    HasOTMarginalDeviation chan PK η =
      (0 ≤ η ∧ ∀ (s : DistIdx) (u : CodeSym),
        Computability.statisticalDistance
          (keyMarginalChannel chan PK u s) (chan.baseSampler s) ≤ η) := by rfl

@[simp] theorem hasOTMarginalDeviation_iff [Fintype Token]
    (chan : LLMChannel Prompt Token DistIdx CodeSym Key) (PK : PMF Key) (η : ℝ) :
    HasOTMarginalDeviation chan PK η ↔
      0 ≤ η ∧ ∀ (s : DistIdx) (u : CodeSym),
        Computability.statisticalDistance
          (keyMarginalChannel chan PK u s) (chan.baseSampler s) ≤ η := by rfl

/-- Monotonicity of `HasOTMarginalDeviation` in `η ≤ η'`. -/
theorem HasOTMarginalDeviation.mono [Fintype Token]
    {chan : LLMChannel Prompt Token DistIdx CodeSym Key} {PK : PMF Key} {η η' : ℝ}
    (h : HasOTMarginalDeviation chan PK η) (hle : η ≤ η') :
    HasOTMarginalDeviation chan PK η' := ⟨h.1.trans hle, fun s u ↦ (h.2 s u).trans hle⟩

/-- Zero TV marginal deviation (`η = 0`) is equivalent to `IsPerfectlySecureOnAverage`. -/
theorem hasOTMarginalDeviation_zero_iff [Fintype Token]
    (chan : LLMChannel Prompt Token DistIdx CodeSym Key) (PK : PMF Key) :
    HasOTMarginalDeviation chan PK 0 ↔ IsPerfectlySecureOnAverage chan PK := by
  rw [hasOTMarginalDeviation_iff, isPerfectlySecureOnAverage_iff]
  refine ⟨fun ⟨_, h⟩ s u ↦ ?_, fun h ↦ ⟨le_rfl, fun s u ↦ ?_⟩⟩
  · exact (Computability.statisticalDistance_eq_zero_iff _ _).mp
      (le_antisymm (h s u) (Computability.statisticalDistance_nonneg _ _))
  · rw [h s u, Computability.statisticalDistance_self]

/-- Under perfect average security, key-marginalized `stegoNextToken` equals `cleanNextToken`. -/
theorem bind_stegoNextToken_eq_cleanNextToken_of_perfect
    {chan : LLMChannel Prompt Token DistIdx CodeSym Key} {PK : PMF Key}
    (hperf : IsPerfectlySecureOnAverage chan PK) (u : CodeSym) (ρ : Prompt) (xs : List Token) :
    PK.bind (fun k ↦ stegoNextToken chan u k ρ xs) = cleanNextToken chan ρ xs := by
  rw [isPerfectlySecureOnAverage_iff] at hperf
  simp only [stegoNextToken, cleanNextToken]; rw [PMF.bind_comm]
  congr 1; funext s; rw [← keyMarginalChannel_def]; exact hperf s u

/-- Under `HasOTMarginalDeviation chan PK η`, key-marginalized `stegoNextToken` lies within TV
distance `η` of `cleanNextToken`. -/
theorem statisticalDistance_stegoNextToken_le_of_hasOTMarginalDeviation [Fintype Token]
    {chan : LLMChannel Prompt Token DistIdx CodeSym Key} {PK : PMF Key} {η : ℝ}
    (hdev : HasOTMarginalDeviation chan PK η) (u : CodeSym) (ρ : Prompt) (xs : List Token) :
    Computability.statisticalDistance
      (PK.bind fun k ↦ stegoNextToken chan u k ρ xs) (cleanNextToken chan ρ xs) ≤ η := by
  obtain ⟨D, hD⟩ := Computability.exists_distinguisher_eq_statisticalDistance
    (PK.bind fun k ↦ stegoNextToken chan u k ρ xs) (cleanNextToken chan ρ xs)
  rw [← hD]
  have hcomm : PK.bind (fun k ↦ stegoNextToken chan u k ρ xs) =
      (chan.induceDist ρ xs).bind (fun s ↦ keyMarginalChannel chan PK u s) := by
    simp only [stegoNextToken, keyMarginalChannel]
    exact PMF.bind_comm PK (chan.induceDist ρ xs) _
  rw [hcomm, cleanNextToken_def, PMF.bind_bind, PMF.bind_bind]
  exact abs_pmf_bind_true_sub_le (chan.induceDist ρ xs) _ _ fun s ↦
    (Computability.distinguishing_advantage_le_statisticalDistance _ _ D true).trans (hdev.2 s u)

end MarginalSecurity

section OTChannelInstances

variable {Prompt Token : Type*} [Fintype Token] {V : ℕ}
  (p r : ℕ) [NeZero r] (ϕ : ℝ) (tok : Token ≃ Fin V)
  (induceDist : Prompt → List Token → PMF (PMF Token))

/-- Circular optimal-transport `LLMChannel` on `Fin p` and key type `OTKey Token r`. -/
noncomputable def otLLMChannel : LLMChannel Prompt Token (PMF Token) (Fin p) (OTKey Token r) :=
  ⟨induceDist, id, fun u k μ ↦ otStegoSampler p r ϕ tok u k μ⟩

@[simp] theorem otLLMChannel_induceDist :
    (otLLMChannel p r ϕ tok induceDist).induceDist = induceDist := by rfl

@[simp] theorem otLLMChannel_baseSampler (μ : PMF Token) :
    (otLLMChannel p r ϕ tok induceDist).baseSampler μ = μ := by rfl

@[simp] theorem otLLMChannel_stegoSampler (u : Fin p) (k : OTKey Token r) (μ : PMF Token) :
    (otLLMChannel p r ϕ tok induceDist).stegoSampler u k μ = otStegoSampler p r ϕ tok u k μ := by
  rfl

/-- Exact marginal identity for `otLLMChannel` under `(PMF.uniformFintype (Fin r)).prod Qperm`. -/
theorem keyMarginalChannel_otLLMChannel_prod (Qperm : PMF (Equiv.Perm Token))
    (u : Fin p) (μ : PMF Token) :
    keyMarginalChannel (otLLMChannel p r ϕ tok induceDist)
      ((PMF.uniformFintype (Fin r)).prod Qperm) u μ = μ :=
  bind_otStegoSampler_eq_base p r ϕ tok u μ Qperm

/-- Perfect average KL security (`σ = 0`) of `otLLMChannel` under uniform `Fin r` key index. -/
theorem isPerfectlySecureOnAverage_otLLMChannel_prod (Qperm : PMF (Equiv.Perm Token)) :
    IsPerfectlySecureOnAverage (otLLMChannel p r ϕ tok induceDist)
      ((PMF.uniformFintype (Fin r)).prod Qperm) :=
  (isPerfectlySecureOnAverage_iff _ _).mpr fun μ u ↦
    keyMarginalChannel_otLLMChannel_prod p r ϕ tok induceDist Qperm u μ

/-- Perfect average KL security (`σ = 0`) of `otLLMChannel` under uniform `OTKey`. -/
theorem isPerfectlySecureOnAverage_otLLMChannel [DecidableEq Token] :
    IsPerfectlySecureOnAverage (otLLMChannel p r ϕ tok induceDist)
      (PMF.uniformFintype (OTKey Token r)) :=
  (isPerfectlySecureOnAverage_iff _ _).mpr fun μ u ↦
    bind_uniformFintype_otStegoSampler_eq_base p r ϕ tok u μ

/-- Zero TV marginal deviation (`η = 0`) of `otLLMChannel` under uniform `Fin r` key index. -/
theorem hasOTMarginalDeviation_zero_otLLMChannel_prod (Qperm : PMF (Equiv.Perm Token)) :
    HasOTMarginalDeviation (otLLMChannel p r ϕ tok induceDist)
      ((PMF.uniformFintype (Fin r)).prod Qperm) 0 :=
  (hasOTMarginalDeviation_zero_iff _ _).mpr
    (isPerfectlySecureOnAverage_otLLMChannel_prod p r ϕ tok induceDist Qperm)

/-- Zero TV marginal deviation (`η = 0`) of `otLLMChannel` under uniform `OTKey`. -/
theorem hasOTMarginalDeviation_zero_otLLMChannel [DecidableEq Token] :
    HasOTMarginalDeviation (otLLMChannel p r ϕ tok induceDist)
      (PMF.uniformFintype (OTKey Token r)) 0 :=
  (hasOTMarginalDeviation_zero_iff _ _).mpr
    (isPerfectlySecureOnAverage_otLLMChannel p r ϕ tok induceDist)

/-- Two-phase circular OT `LLMChannel` on `Fin p ⊕ Fin 2` (`p`-ary communication and antipodal
binary confirmation). -/
noncomputable def otTwoPhaseLLMChannel :
    LLMChannel Prompt Token (PMF Token) (Fin p ⊕ Fin 2) (OTKey Token r) where
  induceDist := induceDist
  baseSampler μ := μ
  stegoSampler
    | Sum.inl u, k, μ => otStegoSampler p r ϕ tok u k μ
    | Sum.inr b, k, μ => otStegoSampler 2 r ϕ tok b k μ

@[simp] theorem otTwoPhaseLLMChannel_induceDist :
    (otTwoPhaseLLMChannel p r ϕ tok induceDist).induceDist = induceDist := by rfl

@[simp] theorem otTwoPhaseLLMChannel_baseSampler (μ : PMF Token) :
    (otTwoPhaseLLMChannel p r ϕ tok induceDist).baseSampler μ = μ := by rfl

@[simp] theorem otTwoPhaseLLMChannel_stegoSampler_inl (u : Fin p) (k : OTKey Token r)
    (μ : PMF Token) :
    (otTwoPhaseLLMChannel p r ϕ tok induceDist).stegoSampler (Sum.inl u) k μ =
      otStegoSampler p r ϕ tok u k μ := by rfl

@[simp] theorem otTwoPhaseLLMChannel_stegoSampler_inr (b : Fin 2) (k : OTKey Token r)
    (μ : PMF Token) :
    (otTwoPhaseLLMChannel p r ϕ tok induceDist).stegoSampler (Sum.inr b) k μ =
      otStegoSampler 2 r ϕ tok b k μ := by rfl

/-- Perfect average KL security (`σ = 0`) of `otTwoPhaseLLMChannel` under uniform `Fin r` key
index. -/
theorem isPerfectlySecureOnAverage_otTwoPhaseLLMChannel_prod (Qperm : PMF (Equiv.Perm Token)) :
    IsPerfectlySecureOnAverage (otTwoPhaseLLMChannel p r ϕ tok induceDist)
      ((PMF.uniformFintype (Fin r)).prod Qperm) := by
  rw [isPerfectlySecureOnAverage_iff]; rintro μ (u | b)
  · exact bind_otStegoSampler_eq_base p r ϕ tok u μ Qperm
  · exact bind_otStegoSampler_eq_base 2 r ϕ tok b μ Qperm

/-- Perfect average KL security (`σ = 0`) of `otTwoPhaseLLMChannel` under uniform `OTKey`. -/
theorem isPerfectlySecureOnAverage_otTwoPhaseLLMChannel [DecidableEq Token] :
    IsPerfectlySecureOnAverage (otTwoPhaseLLMChannel p r ϕ tok induceDist)
      (PMF.uniformFintype (OTKey Token r)) := by
  rw [isPerfectlySecureOnAverage_iff]; rintro μ (u | b)
  · exact bind_uniformFintype_otStegoSampler_eq_base p r ϕ tok u μ
  · exact bind_uniformFintype_otStegoSampler_eq_base 2 r ϕ tok b μ

/-- Zero TV marginal deviation (`η = 0`) of `otTwoPhaseLLMChannel` under uniform `Fin r` index. -/
theorem hasOTMarginalDeviation_zero_otTwoPhaseLLMChannel_prod (Qperm : PMF (Equiv.Perm Token)) :
    HasOTMarginalDeviation (otTwoPhaseLLMChannel p r ϕ tok induceDist)
      ((PMF.uniformFintype (Fin r)).prod Qperm) 0 :=
  (hasOTMarginalDeviation_zero_iff _ _).mpr
    (isPerfectlySecureOnAverage_otTwoPhaseLLMChannel_prod p r ϕ tok induceDist Qperm)

/-- Zero TV marginal deviation (`η = 0`) of `otTwoPhaseLLMChannel` under uniform `OTKey`. -/
theorem hasOTMarginalDeviation_zero_otTwoPhaseLLMChannel [DecidableEq Token] :
    HasOTMarginalDeviation (otTwoPhaseLLMChannel p r ϕ tok induceDist)
      (PMF.uniformFintype (OTKey Token r)) 0 :=
  (hasOTMarginalDeviation_zero_iff _ _).mpr
    (isPerfectlySecureOnAverage_otTwoPhaseLLMChannel p r ϕ tok induceDist)

end OTChannelInstances

/-! ### 6. Adaptive API Adversary and Cryptographic Security (`\label{crypto}`, eq. (9)) -/

/-- Randomized adaptive API adversary choosing `(ρ_i, m_i)` adaptively from internal memory `Mem`,
observing oracle responses `Obs`, and outputting a classification bit. -/
structure APIAdversary (Prompt Msg Obs Mem : Type*) where
  /-- Maximum number of adaptive API queries `Q` issued by the adversary. -/
  numQueries : ℕ
  /-- Initial randomized internal memory distribution. -/
  init : PMF Mem
  /-- Query-or-halt step: `Sum.inl b` halts with `b`, `Sum.inr (ρ, m, mem')` queries `(ρ, m)`. -/
  nextQuery : Mem → PMF (Bool ⊕ (Prompt × Msg × Mem))
  /-- Memory update upon receiving oracle observation `obs : Obs`. -/
  observe : Mem → Obs → PMF Mem
  /-- Final Boolean classification output once `numQueries` queries are exhausted. -/
  finish : Mem → PMF Bool

section AdversaryExecution

variable {Prompt Msg Obs Mem Env : Type*} (A : APIAdversary Prompt Msg Obs Mem)

/-- Interactive `q`-query loop of `A` against `Env → Prompt → Msg → PMF (Obs × Env)`. -/
noncomputable def runInteractiveAPIAdversaryLoop
    (oracle : Env → Prompt → Msg → PMF (Obs × Env)) : ℕ → Env → Mem → PMF Bool
  | 0, _, mem => A.finish mem
  | q + 1, env, mem =>
      (A.nextQuery mem).bind fun
        | Sum.inl b => PMF.pure b
        | Sum.inr (ρ, m, mem') =>
            (oracle env ρ m).bind fun ⟨obs, env'⟩ ↦
              (A.observe mem' obs).bind (runInteractiveAPIAdversaryLoop oracle q env')

@[simp] theorem runInteractiveAPIAdversaryLoop_zero
    (oracle : Env → Prompt → Msg → PMF (Obs × Env)) (env : Env) (mem : Mem) :
    runInteractiveAPIAdversaryLoop A oracle 0 env mem = A.finish mem := by rfl

/-- One-step unfolding of `runInteractiveAPIAdversaryLoop` at `q + 1` remaining queries. -/
theorem runInteractiveAPIAdversaryLoop_succ
    (oracle : Env → Prompt → Msg → PMF (Obs × Env)) (q : ℕ) (env : Env) (mem : Mem) :
    runInteractiveAPIAdversaryLoop A oracle (q + 1) env mem =
      (A.nextQuery mem).bind fun
        | Sum.inl b => PMF.pure b
        | Sum.inr (ρ, m, mem') =>
            (oracle env ρ m).bind fun ⟨obs, env'⟩ ↦
              (A.observe mem' obs).bind (runInteractiveAPIAdversaryLoop A oracle q env') := by rfl

/-- Full execution of `A` from `initEnv : PMF Env` against an environment-evolving oracle. -/
noncomputable def runInteractiveAPIAdversary (initEnv : PMF Env)
    (oracle : Env → Prompt → Msg → PMF (Obs × Env)) : PMF Bool :=
  initEnv.bind fun env ↦ A.init.bind (runInteractiveAPIAdversaryLoop A oracle A.numQueries env)

/-- Propositional unfolding of `runInteractiveAPIAdversary`. -/
theorem runInteractiveAPIAdversary_def (initEnv : PMF Env)
    (oracle : Env → Prompt → Msg → PMF (Obs × Env)) :
    runInteractiveAPIAdversary A initEnv oracle =
      initEnv.bind fun env ↦
        A.init.bind (runInteractiveAPIAdversaryLoop A oracle A.numQueries env) := by rfl

/-- `q`-query execution loop of `A` against a query responder `Prompt → Msg → PMF Obs`. -/
noncomputable def runAPIAdversaryLoop (oracle : Prompt → Msg → PMF Obs) : ℕ → Mem → PMF Bool
  | 0, mem => A.finish mem
  | q + 1, mem =>
      (A.nextQuery mem).bind fun
        | Sum.inl b => PMF.pure b
        | Sum.inr (ρ, m, mem') =>
            (oracle ρ m).bind fun obs ↦
              (A.observe mem' obs).bind (runAPIAdversaryLoop oracle q)

@[simp] theorem runAPIAdversaryLoop_zero (oracle : Prompt → Msg → PMF Obs) (mem : Mem) :
    runAPIAdversaryLoop A oracle 0 mem = A.finish mem := by rfl

/-- One-step unfolding of `runAPIAdversaryLoop` at `q + 1` remaining queries. -/
theorem runAPIAdversaryLoop_succ (oracle : Prompt → Msg → PMF Obs) (q : ℕ) (mem : Mem) :
    runAPIAdversaryLoop A oracle (q + 1) mem =
      (A.nextQuery mem).bind fun
        | Sum.inl b => PMF.pure b
        | Sum.inr (ρ, m, mem') =>
            (oracle ρ m).bind fun obs ↦
              (A.observe mem' obs).bind (runAPIAdversaryLoop A oracle q) := by rfl

/-- Full execution of `A` against a query responder `Prompt → Msg → PMF Obs`. -/
noncomputable def runAPIAdversary (oracle : Prompt → Msg → PMF Obs) : PMF Bool :=
  A.init.bind (runAPIAdversaryLoop A oracle A.numQueries)

/-- Propositional unfolding of `runAPIAdversary`. -/
theorem runAPIAdversary_def (oracle : Prompt → Msg → PMF Obs) :
    runAPIAdversary A oracle = A.init.bind (runAPIAdversaryLoop A oracle A.numQueries) := by rfl

/-- Execution of `A` when a uniform secret `κ ∈ Seed` is drawn once across all queries. -/
noncomputable def runKeyedAPIAdversary {Seed : Type*} [Fintype Seed] [Nonempty Seed]
    (keyedOracle : Seed → Prompt → Msg → PMF Obs) : PMF Bool :=
  (PMF.uniformFintype Seed).bind fun κ ↦ runAPIAdversary A (keyedOracle κ)

/-- Propositional unfolding of `runKeyedAPIAdversary`. -/
theorem runKeyedAPIAdversary_def {Seed : Type*} [Fintype Seed] [Nonempty Seed]
    (keyedOracle : Seed → Prompt → Msg → PMF Obs) :
    runKeyedAPIAdversary A keyedOracle =
      (PMF.uniformFintype Seed).bind fun κ ↦ runAPIAdversary A (keyedOracle κ) := by rfl

/-- Replacing `F κ` inside `simOracle` by a uniform random function `R` equals
`Computability.prfAdvantage` of `fun O ↦ runAPIAdversary A (simOracle O)`. -/
theorem abs_runKeyedAPIAdversary_sub_eq_prfAdvantage {Seed Dom Out : Type*}
    [Fintype Seed] [Nonempty Seed] [Fintype Dom] [DecidableEq Dom] [Fintype Out] [Nonempty Out]
    (F : Seed → Dom → Out) (simOracle : (Dom → Out) → Prompt → Msg → PMF Obs) :
    |(runKeyedAPIAdversary A (fun κ ↦ simOracle (F κ)) true).toReal -
      (((PMF.uniformFintype (Dom → Out)).bind
        fun R ↦ runAPIAdversary A (simOracle R)) true).toReal| =
      Computability.prfAdvantage F (fun O ↦ runAPIAdversary A (simOracle O)) := by
  rw [Computability.prfAdvantage_def, runKeyedAPIAdversary_def]

/-- Multi-query hybrid bound for environment-evolving oracles (`numQueries * ε`). -/
theorem abs_runInteractiveAPIAdversary_sub_le (initEnv : PMF Env)
    (oracle₁ oracle₂ : Env → Prompt → Msg → PMF (Obs × Env)) {ε : ℝ} (hε : 0 ≤ ε)
    (hstep : ∀ (env : Env) (ρ : Prompt) (m : Msg) (D : Obs × Env → PMF Bool),
      |(((oracle₁ env ρ m).bind D) true).toReal -
        (((oracle₂ env ρ m).bind D) true).toReal| ≤ ε) :
    |(runInteractiveAPIAdversary A initEnv oracle₁ true).toReal -
      (runInteractiveAPIAdversary A initEnv oracle₂ true).toReal| ≤ (A.numQueries : ℝ) * ε := by
  have hloop : ∀ (q : ℕ) (env : Env) (mem : Mem),
      |(runInteractiveAPIAdversaryLoop A oracle₁ q env mem true).toReal -
        (runInteractiveAPIAdversaryLoop A oracle₂ q env mem true).toReal| ≤ (q : ℝ) * ε := by
    intro q; induction q with
    | zero => intro _ _; simp
    | succ q ih =>
        intro env mem
        rw [runInteractiveAPIAdversaryLoop_succ, runInteractiveAPIAdversaryLoop_succ]
        refine abs_pmf_bind_true_sub_le (A.nextQuery mem) _ _ ?_
        rintro (b | ⟨ρ, m, mem'⟩)
        · simp only [PMF.pure_apply, Bool.true_eq, sub_self, abs_zero, Nat.cast_add, Nat.cast_one]
          positivity
        · let D₁ : Obs × Env → PMF Bool := fun ⟨obs, env'⟩ ↦
            (A.observe mem' obs).bind (runInteractiveAPIAdversaryLoop A oracle₁ q env')
          let D₂ : Obs × Env → PMF Bool := fun ⟨obs, env'⟩ ↦
            (A.observe mem' obs).bind (runInteractiveAPIAdversaryLoop A oracle₂ q env')
          have htri := abs_sub_le (((oracle₁ env ρ m).bind D₁ true).toReal)
            (((oracle₂ env ρ m).bind D₁ true).toReal) (((oracle₂ env ρ m).bind D₂ true).toReal)
          have h1 := hstep env ρ m D₁
          have h2 : |(((oracle₂ env ρ m).bind D₁) true).toReal -
              (((oracle₂ env ρ m).bind D₂) true).toReal| ≤ (q : ℝ) * ε :=
            abs_pmf_bind_true_sub_le (oracle₂ env ρ m) D₁ D₂ fun ⟨obs, env'⟩ ↦
              abs_pmf_bind_true_sub_le (A.observe mem' obs) _ _ (ih env')
          push_cast; linarith
  rw [runInteractiveAPIAdversary_def, runInteractiveAPIAdversary_def]
  exact abs_pmf_bind_true_sub_le initEnv _ _ fun env ↦
    abs_pmf_bind_true_sub_le A.init _ _ (hloop A.numQueries env)

/-- Multi-query hybrid bound for stateless query responders (`numQueries * ε`). -/
theorem abs_runAPIAdversary_sub_le (oracle₁ oracle₂ : Prompt → Msg → PMF Obs)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hstep : ∀ (ρ : Prompt) (m : Msg) (D : Obs → PMF Bool),
      |(((oracle₁ ρ m).bind D) true).toReal - (((oracle₂ ρ m).bind D) true).toReal| ≤ ε) :
    |(runAPIAdversary A oracle₁ true).toReal -
      (runAPIAdversary A oracle₂ true).toReal| ≤ (A.numQueries : ℝ) * ε := by
  have hloop : ∀ (q : ℕ) (oracle : Prompt → Msg → PMF Obs) (mem : Mem),
      runAPIAdversaryLoop A oracle q mem =
        runInteractiveAPIAdversaryLoop A
          (fun (_ : Unit) ρ m ↦ (oracle ρ m).map (·, ())) q () mem := by
    intro q oracle; induction q with
    | zero => intro _; rfl
    | succ q ih =>
        intro mem; rw [runAPIAdversaryLoop_succ, runInteractiveAPIAdversaryLoop_succ]
        congr 1; funext step; cases step with
        | inl b => rfl
        | inr qm =>
            rcases qm with ⟨ρ, m, mem'⟩; dsimp only; rw [PMF.bind_map]
            congr 1; funext obs; simp only [Function.comp_apply]; congr 1; exact funext ih
  have hrun : ∀ oracle : Prompt → Msg → PMF Obs, runAPIAdversary A oracle =
      runInteractiveAPIAdversary A (PMF.pure ()) (fun (_ : Unit) ρ m ↦ (oracle ρ m).map (·, ())) :=
    fun oracle ↦ by
      rw [runAPIAdversary_def, runInteractiveAPIAdversary_def, PMF.pure_bind]
      congr 1; exact funext (hloop A.numQueries oracle)
  rw [hrun oracle₁, hrun oracle₂]
  refine abs_runInteractiveAPIAdversary_sub_le A _ _ _ hε fun _ ρ m D ↦ ?_
  rw [PMF.bind_map, PMF.bind_map]; exact hstep ρ m (D ∘ (·, ()))

/-- Statistical-distance specialization of `abs_runAPIAdversary_sub_le` on `[Fintype Obs]`. -/
theorem abs_runAPIAdversary_sub_le_of_statisticalDistance [Fintype Obs]
    (oracle₁ oracle₂ : Prompt → Msg → PMF Obs) {ε : ℝ} (hε : 0 ≤ ε)
    (htv : ∀ (ρ : Prompt) (m : Msg),
      Computability.statisticalDistance (oracle₁ ρ m) (oracle₂ ρ m) ≤ ε) :
    |(runAPIAdversary A oracle₁ true).toReal -
      (runAPIAdversary A oracle₂ true).toReal| ≤ (A.numQueries : ℝ) * ε :=
  abs_runAPIAdversary_sub_le A oracle₁ oracle₂ hε fun ρ m D ↦
    (Computability.distinguishing_advantage_le_statisticalDistance _ _ D true).trans (htv ρ m)

end AdversaryExecution

section StegoExperiments

variable {Prompt Token DistIdx CodeSym Key Seed KeyMat Msg Meta Mem : Type*}

/-- Real steganographic experiment `A^Real` under a single key `K ← inducedKeyPMF scheme`. -/
noncomputable def realStegoExperiment [Fintype Seed] [Nonempty Seed]
    (scheme : BlackBoxStegoScheme Prompt Token DistIdx CodeSym Key Seed KeyMat Msg Meta)
    (chan : LLMChannel Prompt Token DistIdx CodeSym Key)
    (A : APIAdversary Prompt Msg (Meta × List Token) Mem) : PMF Bool :=
  (inducedKeyPMF scheme).bind fun K ↦ runAPIAdversary A (fun ρ m ↦ scheme.enc chan K m ρ)

/-- Propositional unfolding of `realStegoExperiment`. -/
theorem realStegoExperiment_def [Fintype Seed] [Nonempty Seed]
    (scheme : BlackBoxStegoScheme Prompt Token DistIdx CodeSym Key Seed KeyMat Msg Meta)
    (chan : LLMChannel Prompt Token DistIdx CodeSym Key)
    (A : APIAdversary Prompt Msg (Meta × List Token) Mem) :
    realStegoExperiment scheme chan A = (inducedKeyPMF scheme).bind fun K ↦
      runAPIAdversary A (fun ρ m ↦ scheme.enc chan K m ρ) := by rfl

/-- Clean covertext experiment `A^Clean` sampling metadata independently from `cleanMeta` and
covertext from `cleanTranscript` on `ρ_i`. -/
noncomputable def cleanCoverExperiment (chan : LLMChannel Prompt Token DistIdx CodeSym Key)
    (isEOS : Token → Bool) (turnBudget : ℕ) (cleanMeta : PMF Meta)
    (A : APIAdversary Prompt Msg (Meta × List Token) Mem) : PMF Bool :=
  runAPIAdversary A fun ρ _ ↦
    cleanMeta.bind fun meta_ ↦ (cleanTranscript chan isEOS turnBudget ρ []).map (meta_, ·)

/-- Propositional unfolding of `cleanCoverExperiment`. -/
theorem cleanCoverExperiment_def (chan : LLMChannel Prompt Token DistIdx CodeSym Key)
    (isEOS : Token → Bool) (turnBudget : ℕ) (cleanMeta : PMF Meta)
    (A : APIAdversary Prompt Msg (Meta × List Token) Mem) :
    cleanCoverExperiment chan isEOS turnBudget cleanMeta A =
      runAPIAdversary A fun ρ _ ↦
        cleanMeta.bind fun meta_ ↦
          (cleanTranscript chan isEOS turnBudget ρ []).map (meta_, ·) := by rfl

section AdvantageProps

variable [Fintype Seed] [Nonempty Seed]
  (scheme : BlackBoxStegoScheme Prompt Token DistIdx CodeSym Key Seed KeyMat Msg Meta)
  (chan : LLMChannel Prompt Token DistIdx CodeSym Key)
  (isEOS : Token → Bool) (turnBudget : ℕ) (cleanMeta : PMF Meta)
  (A : APIAdversary Prompt Msg (Meta × List Token) Mem)

/-- Cryptographic steganographic distinguishing advantage `|Pr[A^Real = 1] - Pr[A^Clean = 1]|`. -/
noncomputable def stegoDistinguishingAdvantage : ℝ :=
  |(realStegoExperiment scheme chan A true).toReal -
    (cleanCoverExperiment chan isEOS turnBudget cleanMeta A true).toReal|

/-- Propositional unfolding of `stegoDistinguishingAdvantage`. -/
theorem stegoDistinguishingAdvantage_def :
    stegoDistinguishingAdvantage scheme chan isEOS turnBudget cleanMeta A =
      |(realStegoExperiment scheme chan A true).toReal -
        (cleanCoverExperiment chan isEOS turnBudget cleanMeta A true).toReal| := by rfl

/-- Steganographic distinguishing advantage is nonnegative. -/
theorem stegoDistinguishingAdvantage_nonneg :
    0 ≤ stegoDistinguishingAdvantage scheme chan isEOS turnBudget cleanMeta A := by
  rw [stegoDistinguishingAdvantage_def]; exact abs_nonneg _

/-- Steganographic distinguishing advantage never exceeds `1`. -/
theorem stegoDistinguishingAdvantage_le_one :
    stegoDistinguishingAdvantage scheme chan isEOS turnBudget cleanMeta A ≤ 1 := by
  rw [stegoDistinguishingAdvantage_def, abs_le]
  have h01 : ∀ P : PMF Bool, 0 ≤ (P true).toReal ∧ (P true).toReal ≤ 1 := fun P ↦
    ⟨ENNReal.toReal_nonneg, ENNReal.toReal_mono ENNReal.one_ne_top (P.coe_le_one true)⟩
  obtain ⟨hr0, hr1⟩ := h01 (realStegoExperiment scheme chan A)
  obtain ⟨hc0, hc1⟩ := h01 (cleanCoverExperiment chan isEOS turnBudget cleanMeta A)
  exact ⟨by linarith, by linarith⟩

/-- Zero distinguishing advantage whenever `scheme.enc` matches `(cleanMeta, cleanTranscript)`
pointwise. -/
theorem stegoDistinguishingAdvantage_eq_zero_of_enc_eq_cleanTranscript
    (henc : ∀ K m ρ, scheme.enc chan K m ρ =
      cleanMeta.bind fun meta_ ↦ (cleanTranscript chan isEOS turnBudget ρ []).map (meta_, ·)) :
    stegoDistinguishingAdvantage scheme chan isEOS turnBudget cleanMeta A = 0 := by
  have heq : realStegoExperiment scheme chan A =
      cleanCoverExperiment chan isEOS turnBudget cleanMeta A := by
    rw [realStegoExperiment_def, cleanCoverExperiment_def]; simp_rw [henc]; exact PMF.bind_const _ _
  simp [stegoDistinguishingAdvantage_def, heq]

end AdvantageProps

end StegoExperiments

section AsymptoticCryptoSecurity

universe u₁ u₂ u₃ u₄ u₅ u₆ u₇ u₈ u₉

/-- Wire index type emitted by an adversary query circuit: halt/query flag, halt bit, and
`(Prompt, Msg, Mem)` codec wires. -/
abbrev APIQueryWire (wPrompt wMsg wMem : ℕ) : Type :=
  Unit ⊕ Unit ⊕ (Fin wPrompt ⊕ Fin wMsg ⊕ Fin wMem)

/-- Decodes an `APIQueryWire` Boolean vector into either a halting decision `Sum.inl b` or an
oracle query triple `Sum.inr (ρ, m, mem')`. -/
def decodeAPIQueryStep {Prompt Msg Mem : Type*}
    (cPrompt : Computability.BitCodec Prompt) (cMsg : Computability.BitCodec Msg)
    (cMem : Computability.BitCodec Mem)
    (w : APIQueryWire cPrompt.width cMsg.width cMem.width → Bool) :
    Bool ⊕ (Prompt × Msg × Mem) :=
  if w (Sum.inl ()) then
    Sum.inr
      (cPrompt.decode (fun i ↦ w (Sum.inr (Sum.inr (Sum.inl i)))),
       cMsg.decode (fun i ↦ w (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))),
       cMem.decode (fun i ↦ w (Sum.inr (Sum.inr (Sum.inr (Sum.inr i))))))
  else Sum.inl (w (Sum.inr (Sum.inl ())))

/-- Propositional unfolding of `decodeAPIQueryStep`. -/
theorem decodeAPIQueryStep_def {Prompt Msg Mem : Type*}
    (cPrompt : Computability.BitCodec Prompt) (cMsg : Computability.BitCodec Msg)
    (cMem : Computability.BitCodec Mem)
    (w : APIQueryWire cPrompt.width cMsg.width cMem.width → Bool) :
    decodeAPIQueryStep cPrompt cMsg cMem w =
      if w (Sum.inl ()) then
        Sum.inr
          (cPrompt.decode (fun i ↦ w (Sum.inr (Sum.inr (Sum.inl i)))),
           cMsg.decode (fun i ↦ w (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))),
           cMem.decode (fun i ↦ w (Sum.inr (Sum.inr (Sum.inr (Sum.inr i))))))
      else Sum.inl (w (Sum.inr (Sum.inl ()))) := by rfl

/-- Canonical-codeword invariant on query wires: whenever `w (Sum.inl ()) = true`, the emitted
`Prompt`, `Msg`, and `Mem` wire blocks are canonical codec codewords. -/
def HasCanonicalQueryCodewords {Prompt Msg Mem : Type*}
    (cPrompt : Computability.BitCodec Prompt) (cMsg : Computability.BitCodec Msg)
    (cMem : Computability.BitCodec Mem)
    (w : APIQueryWire cPrompt.width cMsg.width cMem.width → Bool) : Prop :=
  w (Sum.inl ()) = true →
    cPrompt.encode (cPrompt.decode (fun i ↦ w (Sum.inr (Sum.inr (Sum.inl i))))) =
      (fun i ↦ w (Sum.inr (Sum.inr (Sum.inl i)))) ∧
    cMsg.encode (cMsg.decode (fun i ↦ w (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))))) =
      (fun i ↦ w (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))) ∧
    cMem.encode (cMem.decode (fun i ↦ w (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))))) =
      (fun i ↦ w (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))))

/-- Propositional unfolding of `HasCanonicalQueryCodewords`. -/
theorem hasCanonicalQueryCodewords_def {Prompt Msg Mem : Type*}
    (cPrompt : Computability.BitCodec Prompt) (cMsg : Computability.BitCodec Msg)
    (cMem : Computability.BitCodec Mem)
    (w : APIQueryWire cPrompt.width cMsg.width cMem.width → Bool) :
    HasCanonicalQueryCodewords cPrompt cMsg cMem w =
      (w (Sum.inl ()) = true →
        cPrompt.encode (cPrompt.decode (fun i ↦ w (Sum.inr (Sum.inr (Sum.inl i))))) =
          (fun i ↦ w (Sum.inr (Sum.inr (Sum.inl i)))) ∧
        cMsg.encode (cMsg.decode (fun i ↦ w (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))))) =
          (fun i ↦ w (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))) ∧
        cMem.encode (cMem.decode (fun i ↦ w (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))))) =
          (fun i ↦ w (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))))) := by rfl

/-- Exact `PMF` semantics and canonical-wire realization of an `APIAdversary` by four randomized
multi-output De Morgan Boolean circuits `(initCirc, queryCirc, obsCirc, finCirc)` over wire codecs
`(cPrompt, cMsg, cObs, cMem)`. -/
@[expose] def IsRealizedByAdversaryCircuits {Prompt Msg Obs Mem : Type*}
    (cPrompt : Computability.BitCodec Prompt) (cMsg : Computability.BitCodec Msg)
    (cObs : Computability.BitCodec Obs) (cMem : Computability.BitCodec Mem)
    (A : APIAdversary Prompt Msg Obs Mem)
    (initCoins queryCoins obsCoins finCoins : ℕ)
    (initCirc : BooleanCircuit.MultiCircuit (Fin initCoins) (Fin cMem.width))
    (queryCirc : BooleanCircuit.MultiCircuit (Fin cMem.width ⊕ Fin queryCoins)
      (APIQueryWire cPrompt.width cMsg.width cMem.width))
    (obsCirc : BooleanCircuit.MultiCircuit
      ((Fin cMem.width ⊕ Fin cObs.width) ⊕ Fin obsCoins) (Fin cMem.width))
    (finCirc : BooleanCircuit.MultiCircuit (Fin cMem.width ⊕ Fin finCoins) PUnit.{1}) : Prop :=
  (PMF.uniformFintype (Fin initCoins → Bool)).map (fun r ↦ cMem.decode (initCirc.eval r)) =
      A.init ∧
    (∀ r, cMem.encode (cMem.decode (initCirc.eval r)) = initCirc.eval r) ∧
    (∀ mem, (PMF.uniformFintype (Fin queryCoins → Bool)).map
      (fun r ↦ decodeAPIQueryStep cPrompt cMsg cMem
        (queryCirc.eval (Sum.elim (cMem.encode mem) r))) = A.nextQuery mem) ∧
    (∀ mem r, HasCanonicalQueryCodewords cPrompt cMsg cMem
      (queryCirc.eval (Sum.elim (cMem.encode mem) r))) ∧
    (∀ mem obs, (PMF.uniformFintype (Fin obsCoins → Bool)).map (fun r ↦ cMem.decode
        (obsCirc.eval (Sum.elim (Sum.elim (cMem.encode mem) (cObs.encode obs)) r))) =
      A.observe mem obs) ∧
    (∀ mem obs r, cMem.encode (cMem.decode
        (obsCirc.eval (Sum.elim (Sum.elim (cMem.encode mem) (cObs.encode obs)) r))) =
      obsCirc.eval (Sum.elim (Sum.elim (cMem.encode mem) (cObs.encode obs)) r)) ∧
    (∀ mem, (PMF.uniformFintype (Fin finCoins → Bool)).map
      (fun r ↦ finCirc.eval (Sum.elim (cMem.encode mem) r) PUnit.unit) = A.finish mem)

/-- Polynomial-time API adversary family relative to wire codecs `(cPrompt, cMsg, cObs)`: codec
widths, `numQueries`, memory wire width, and the coin counts and De Morgan gate counts of a
realizing `(initCirc, queryCirc, obsCirc, finCirc)` circuit family are all polynomially bounded
in `lam`. -/
def IsPolyTimeAdversaryFamily {Prompt Msg Obs Mem : ℕ → Type*}
    (cPrompt : ∀ lam, Computability.BitCodec (Prompt lam))
    (cMsg : ∀ lam, Computability.BitCodec (Msg lam))
    (cObs : ∀ lam, Computability.BitCodec (Obs lam))
    (A : ∀ lam : ℕ, APIAdversary (Prompt lam) (Msg lam) (Obs lam) (Mem lam)) : Prop :=
  Computability.IsPolyBounded (fun lam ↦ (cPrompt lam).width) ∧
    Computability.IsPolyBounded (fun lam ↦ (cMsg lam).width) ∧
    Computability.IsPolyBounded (fun lam ↦ (cObs lam).width) ∧
    Computability.IsPolyBounded (fun lam ↦ (A lam).numQueries) ∧
    ∃ (cMem : ∀ lam, Computability.BitCodec (Mem lam)),
      (∀ lam, (cMem lam).IsFaithful) ∧ Computability.IsPolyBounded (fun lam ↦ (cMem lam).width) ∧
      ∃ (initCoins queryCoins obsCoins finCoins : ℕ → ℕ)
        (initCirc : ∀ lam, BooleanCircuit.MultiCircuit (Fin (initCoins lam)) (Fin (cMem lam).width))
        (queryCirc : ∀ lam,
          BooleanCircuit.MultiCircuit (Fin (cMem lam).width ⊕ Fin (queryCoins lam))
            (APIQueryWire (cPrompt lam).width (cMsg lam).width (cMem lam).width))
        (obsCirc : ∀ lam,
          BooleanCircuit.MultiCircuit
            ((Fin (cMem lam).width ⊕ Fin (cObs lam).width) ⊕ Fin (obsCoins lam))
            (Fin (cMem lam).width))
        (finCirc : ∀ lam,
          BooleanCircuit.MultiCircuit (Fin (cMem lam).width ⊕ Fin (finCoins lam)) PUnit.{1}),
        Computability.IsPolyBounded initCoins ∧ Computability.IsPolyBounded queryCoins ∧
        Computability.IsPolyBounded obsCoins ∧ Computability.IsPolyBounded finCoins ∧
        Computability.IsPolyBounded (fun lam ↦ (initCirc lam).size) ∧
        Computability.IsPolyBounded (fun lam ↦ (queryCirc lam).size) ∧
        Computability.IsPolyBounded (fun lam ↦ (obsCirc lam).size) ∧
        Computability.IsPolyBounded (fun lam ↦ (finCirc lam).size) ∧
        ∀ lam, IsRealizedByAdversaryCircuits (cPrompt lam) (cMsg lam) (cObs lam) (cMem lam)
          (A lam) (initCoins lam) (queryCoins lam) (obsCoins lam) (finCoins lam)
          (initCirc lam) (queryCirc lam) (obsCirc lam) (finCirc lam)

/-- Propositional unfolding of `IsPolyTimeAdversaryFamily`. -/
theorem isPolyTimeAdversaryFamily_def {Prompt Msg Obs Mem : ℕ → Type*}
    (cPrompt : ∀ lam, Computability.BitCodec (Prompt lam))
    (cMsg : ∀ lam, Computability.BitCodec (Msg lam))
    (cObs : ∀ lam, Computability.BitCodec (Obs lam))
    (A : ∀ lam : ℕ, APIAdversary (Prompt lam) (Msg lam) (Obs lam) (Mem lam)) :
    IsPolyTimeAdversaryFamily cPrompt cMsg cObs A =
      (Computability.IsPolyBounded (fun lam ↦ (cPrompt lam).width) ∧
        Computability.IsPolyBounded (fun lam ↦ (cMsg lam).width) ∧
        Computability.IsPolyBounded (fun lam ↦ (cObs lam).width) ∧
        Computability.IsPolyBounded (fun lam ↦ (A lam).numQueries) ∧
        ∃ (cMem : ∀ lam, Computability.BitCodec (Mem lam)),
          (∀ lam, (cMem lam).IsFaithful) ∧
          Computability.IsPolyBounded (fun lam ↦ (cMem lam).width) ∧
          ∃ (initCoins queryCoins obsCoins finCoins : ℕ → ℕ)
            (initCirc : ∀ lam,
              BooleanCircuit.MultiCircuit (Fin (initCoins lam)) (Fin (cMem lam).width))
            (queryCirc : ∀ lam,
              BooleanCircuit.MultiCircuit (Fin (cMem lam).width ⊕ Fin (queryCoins lam))
                (APIQueryWire (cPrompt lam).width (cMsg lam).width (cMem lam).width))
            (obsCirc : ∀ lam,
              BooleanCircuit.MultiCircuit
                ((Fin (cMem lam).width ⊕ Fin (cObs lam).width) ⊕ Fin (obsCoins lam))
                (Fin (cMem lam).width))
            (finCirc : ∀ lam,
              BooleanCircuit.MultiCircuit
                (Fin (cMem lam).width ⊕ Fin (finCoins lam)) PUnit.{1}),
            Computability.IsPolyBounded initCoins ∧ Computability.IsPolyBounded queryCoins ∧
            Computability.IsPolyBounded obsCoins ∧ Computability.IsPolyBounded finCoins ∧
            Computability.IsPolyBounded (fun lam ↦ (initCirc lam).size) ∧
            Computability.IsPolyBounded (fun lam ↦ (queryCirc lam).size) ∧
            Computability.IsPolyBounded (fun lam ↦ (obsCirc lam).size) ∧
            Computability.IsPolyBounded (fun lam ↦ (finCirc lam).size) ∧
            ∀ lam, IsRealizedByAdversaryCircuits (cPrompt lam) (cMsg lam) (cObs lam) (cMem lam)
              (A lam) (initCoins lam) (queryCoins lam) (obsCoins lam) (finCoins lam)
              (initCirc lam) (queryCirc lam) (obsCirc lam) (finCirc lam)) := by rfl

/-- Logical equivalence unfolding `IsPolyTimeAdversaryFamily`. -/
theorem isPolyTimeAdversaryFamily_iff {Prompt Msg Obs Mem : ℕ → Type*}
    (cPrompt : ∀ lam, Computability.BitCodec (Prompt lam))
    (cMsg : ∀ lam, Computability.BitCodec (Msg lam))
    (cObs : ∀ lam, Computability.BitCodec (Obs lam))
    (A : ∀ lam : ℕ, APIAdversary (Prompt lam) (Msg lam) (Obs lam) (Mem lam)) :
    IsPolyTimeAdversaryFamily cPrompt cMsg cObs A ↔
      Computability.IsPolyBounded (fun lam ↦ (cPrompt lam).width) ∧
        Computability.IsPolyBounded (fun lam ↦ (cMsg lam).width) ∧
        Computability.IsPolyBounded (fun lam ↦ (cObs lam).width) ∧
        Computability.IsPolyBounded (fun lam ↦ (A lam).numQueries) ∧
        ∃ (cMem : ∀ lam, Computability.BitCodec (Mem lam)),
          (∀ lam, (cMem lam).IsFaithful) ∧
          Computability.IsPolyBounded (fun lam ↦ (cMem lam).width) ∧
          ∃ (initCoins queryCoins obsCoins finCoins : ℕ → ℕ)
            (initCirc : ∀ lam,
              BooleanCircuit.MultiCircuit (Fin (initCoins lam)) (Fin (cMem lam).width))
            (queryCirc : ∀ lam,
              BooleanCircuit.MultiCircuit (Fin (cMem lam).width ⊕ Fin (queryCoins lam))
                (APIQueryWire (cPrompt lam).width (cMsg lam).width (cMem lam).width))
            (obsCirc : ∀ lam,
              BooleanCircuit.MultiCircuit
                ((Fin (cMem lam).width ⊕ Fin (cObs lam).width) ⊕ Fin (obsCoins lam))
                (Fin (cMem lam).width))
            (finCirc : ∀ lam,
              BooleanCircuit.MultiCircuit
                (Fin (cMem lam).width ⊕ Fin (finCoins lam)) PUnit.{1}),
            Computability.IsPolyBounded initCoins ∧ Computability.IsPolyBounded queryCoins ∧
            Computability.IsPolyBounded obsCoins ∧ Computability.IsPolyBounded finCoins ∧
            Computability.IsPolyBounded (fun lam ↦ (initCirc lam).size) ∧
            Computability.IsPolyBounded (fun lam ↦ (queryCirc lam).size) ∧
            Computability.IsPolyBounded (fun lam ↦ (obsCirc lam).size) ∧
            Computability.IsPolyBounded (fun lam ↦ (finCirc lam).size) ∧
            ∀ lam, IsRealizedByAdversaryCircuits (cPrompt lam) (cMsg lam) (cObs lam) (cMem lam)
              (A lam) (initCoins lam) (queryCoins lam) (obsCoins lam) (finCoins lam)
              (initCirc lam) (queryCirc lam) (obsCirc lam) (finCirc lam) := by rfl

/-- Prompt codec width of a polynomial-time adversary family is polynomially bounded. -/
theorem IsPolyTimeAdversaryFamily.isPolyBounded_promptWidth {Prompt Msg Obs Mem : ℕ → Type*}
    {cPrompt : ∀ lam, Computability.BitCodec (Prompt lam)}
    {cMsg : ∀ lam, Computability.BitCodec (Msg lam)}
    {cObs : ∀ lam, Computability.BitCodec (Obs lam)}
    {A : ∀ lam : ℕ, APIAdversary (Prompt lam) (Msg lam) (Obs lam) (Mem lam)}
    (hA : IsPolyTimeAdversaryFamily cPrompt cMsg cObs A) :
    Computability.IsPolyBounded (fun lam ↦ (cPrompt lam).width) := hA.1

/-- Message codec width of a polynomial-time adversary family is polynomially bounded. -/
theorem IsPolyTimeAdversaryFamily.isPolyBounded_msgWidth {Prompt Msg Obs Mem : ℕ → Type*}
    {cPrompt : ∀ lam, Computability.BitCodec (Prompt lam)}
    {cMsg : ∀ lam, Computability.BitCodec (Msg lam)}
    {cObs : ∀ lam, Computability.BitCodec (Obs lam)}
    {A : ∀ lam : ℕ, APIAdversary (Prompt lam) (Msg lam) (Obs lam) (Mem lam)}
    (hA : IsPolyTimeAdversaryFamily cPrompt cMsg cObs A) :
    Computability.IsPolyBounded (fun lam ↦ (cMsg lam).width) := hA.2.1

/-- Observation codec width of a polynomial-time adversary family is polynomially bounded. -/
theorem IsPolyTimeAdversaryFamily.isPolyBounded_obsWidth {Prompt Msg Obs Mem : ℕ → Type*}
    {cPrompt : ∀ lam, Computability.BitCodec (Prompt lam)}
    {cMsg : ∀ lam, Computability.BitCodec (Msg lam)}
    {cObs : ∀ lam, Computability.BitCodec (Obs lam)}
    {A : ∀ lam : ℕ, APIAdversary (Prompt lam) (Msg lam) (Obs lam) (Mem lam)}
    (hA : IsPolyTimeAdversaryFamily cPrompt cMsg cObs A) :
    Computability.IsPolyBounded (fun lam ↦ (cObs lam).width) := hA.2.2.1

/-- Adaptive query count `numQueries` of a polynomial-time adversary family is polynomially
bounded. -/
theorem IsPolyTimeAdversaryFamily.isPolyBounded_numQueries {Prompt Msg Obs Mem : ℕ → Type*}
    {cPrompt : ∀ lam, Computability.BitCodec (Prompt lam)}
    {cMsg : ∀ lam, Computability.BitCodec (Msg lam)}
    {cObs : ∀ lam, Computability.BitCodec (Obs lam)}
    {A : ∀ lam : ℕ, APIAdversary (Prompt lam) (Msg lam) (Obs lam) (Mem lam)}
    (hA : IsPolyTimeAdversaryFamily cPrompt cMsg cObs A) :
    Computability.IsPolyBounded (fun lam ↦ (A lam).numQueries) := hA.2.2.2.1

variable {Prompt : ℕ → Type u₁} {Token : ℕ → Type u₂} {DistIdx : ℕ → Type u₃}
  {CodeSym : ℕ → Type u₄} {Key : ℕ → Type u₅} {Seed : ℕ → Type u₆}
  {KeyMat : ℕ → Type u₇} {Msg : ℕ → Type u₈} {Meta : ℕ → Type u₉}
  [∀ lam, Fintype (Seed lam)] [∀ lam, Nonempty (Seed lam)]
  (scheme : ∀ lam : ℕ,
    BlackBoxStegoScheme (Prompt lam) (Token lam) (DistIdx lam) (CodeSym lam)
      (Key lam) (Seed lam) (KeyMat lam) (Msg lam) (Meta lam))
  (chan : ∀ lam : ℕ,
    LLMChannel (Prompt lam) (Token lam) (DistIdx lam) (CodeSym lam) (Key lam))
  (isEOS : ∀ lam : ℕ, Token lam → Bool) (turnBudget : ℕ → ℕ)
  (cleanMeta : ∀ lam : ℕ, PMF (Meta lam))
  (cPrompt : ∀ lam, Computability.BitCodec (Prompt lam))
  (cMsg : ∀ lam, Computability.BitCodec (Msg lam))
  (cMeta : ∀ lam, Computability.BitCodec (Meta lam))
  (cTok : ∀ lam, Computability.BitCodec (Token lam))

/-- Cryptographic security against polynomial-time adaptive API adversaries realized by
polynomially bounded multi-output Boolean circuits over wire codecs `(cPrompt, cMsg, cMeta, cTok)`:
every polynomial-time adversary family observing `(meta, x^τ)` achieves negligible
`stegoDistinguishingAdvantage`. -/
def IsCryptographicallySecure : Prop :=
  ∀ (Mem : ℕ → Type (max u₁ (max u₂ (max u₈ u₉))))
    (A : ∀ lam : ℕ,
      APIAdversary (Prompt lam) (Msg lam) (Meta lam × List (Token lam)) (Mem lam)),
    IsPolyTimeAdversaryFamily cPrompt cMsg
      (fun lam ↦ (cMeta lam).prod (Computability.BitCodec.boundedList (turnBudget lam) (cTok lam)))
      A →
      Computability.IsNegligible fun lam ↦
        stegoDistinguishingAdvantage (scheme lam) (chan lam) (isEOS lam) (turnBudget lam)
          (cleanMeta lam) (A lam)

/-- Propositional unfolding of `IsCryptographicallySecure`. -/
theorem isCryptographicallySecure_def :
    IsCryptographicallySecure scheme chan isEOS turnBudget cleanMeta cPrompt cMsg cMeta cTok =
      (∀ (Mem : ℕ → Type (max u₁ (max u₂ (max u₈ u₉))))
        (A : ∀ lam : ℕ,
          APIAdversary (Prompt lam) (Msg lam) (Meta lam × List (Token lam)) (Mem lam)),
        IsPolyTimeAdversaryFamily cPrompt cMsg
          (fun lam ↦
            (cMeta lam).prod (Computability.BitCodec.boundedList (turnBudget lam) (cTok lam))) A →
          Computability.IsNegligible fun lam ↦
            stegoDistinguishingAdvantage
              (scheme lam) (chan lam) (isEOS lam) (turnBudget lam)
              (cleanMeta lam) (A lam)) := by rfl

/-- Logical equivalence unfolding `IsCryptographicallySecure`. -/
theorem isCryptographicallySecure_iff :
    IsCryptographicallySecure scheme chan isEOS turnBudget cleanMeta cPrompt cMsg cMeta cTok ↔
      ∀ (Mem : ℕ → Type (max u₁ (max u₂ (max u₈ u₉))))
        (A : ∀ lam : ℕ,
          APIAdversary (Prompt lam) (Msg lam) (Meta lam × List (Token lam)) (Mem lam)),
        IsPolyTimeAdversaryFamily cPrompt cMsg
          (fun lam ↦
            (cMeta lam).prod (Computability.BitCodec.boundedList (turnBudget lam) (cTok lam))) A →
          Computability.IsNegligible fun lam ↦
            stegoDistinguishingAdvantage
              (scheme lam) (chan lam) (isEOS lam) (turnBudget lam)
              (cleanMeta lam) (A lam) := by rfl

/-- Domination criterion establishing `IsCryptographicallySecure` from a negligible bound. -/
theorem isCryptographicallySecure_of_advantage_le_negligible
    (hbound : ∀ (Mem : ℕ → Type (max u₁ (max u₂ (max u₈ u₉))))
      (A : ∀ lam : ℕ,
        APIAdversary (Prompt lam) (Msg lam) (Meta lam × List (Token lam)) (Mem lam)),
      IsPolyTimeAdversaryFamily cPrompt cMsg
        (fun lam ↦
          (cMeta lam).prod (Computability.BitCodec.boundedList (turnBudget lam) (cTok lam))) A →
        ∃ g : ℕ → ℝ, Computability.IsNegligible g ∧
          ∀ lam, stegoDistinguishingAdvantage
            (scheme lam) (chan lam) (isEOS lam) (turnBudget lam) (cleanMeta lam) (A lam) ≤
              g lam) :
    IsCryptographicallySecure scheme chan isEOS turnBudget cleanMeta cPrompt cMsg cMeta cTok := by
  intro Mem A hA; obtain ⟨g, hg, hle⟩ := hbound Mem A hA
  exact hg.mono_nonneg (fun _ ↦ stegoDistinguishingAdvantage_nonneg _ _ _ _ _ _) hle

/-- Any scheme whose encoder output law matches `(cleanMeta, cleanTranscript)` is cryptographically
secure. -/
theorem isCryptographicallySecure_of_enc_eq_cleanTranscript
    (henc : ∀ lam K m ρ,
      (scheme lam).enc (chan lam) K m ρ =
        (cleanMeta lam).bind fun meta_ ↦
          (cleanTranscript (chan lam) (isEOS lam) (turnBudget lam) ρ []).map (meta_, ·)) :
    IsCryptographicallySecure scheme chan isEOS turnBudget cleanMeta cPrompt cMsg cMeta cTok := by
  intro Mem A _
  simp_rw [stegoDistinguishingAdvantage_eq_zero_of_enc_eq_cleanTranscript
    (scheme _) (chan _) (isEOS _) (turnBudget _) (cleanMeta _) (A _) (henc _)]
  exact Computability.IsNegligible.zero

end AsymptoticCryptoSecurity

end Papers.arxiv_2609_24994

end
