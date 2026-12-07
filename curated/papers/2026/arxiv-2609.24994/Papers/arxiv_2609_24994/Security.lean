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

public import Papers.arxiv_2609_24994.Defs
public import Papers.arxiv_2609_24994.Protocol

import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Cryptographic Security Reduction for the BAM Steganographic Protocol

This module formalizes Section 5 (*Security Analysis*, Theorem 1, `\label{crypto proof}`,
equation (14) `\label{reduction}`, `Arxiv.tex:536-579`), Appendix A (*Information Access to
Parties*, Table 2 and equation (15), `Arxiv.tex:831-902`), and Appendix B (*Proof of Theorem 1*,
equations (16)–(29), `Arxiv.tex:903-1007`) of Sidong Guo, Sajani Vithana, Atefeh Gilani, Lalitha
Sankar, Oliver Kosut, and Flavio P. Calmon, *"Feedback Coding Enables Inference-Time Covert
Agentic Communication"* (`arXiv:2609.24994v1`).

All results in this module are proved under the standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `megatheorem` dependencies.

## Main declarations

- **Bounded PRF domain, autoregressive BAM encoder, and black-box scheme instantiations**
  (`Arxiv.tex:309-321, 521, 881-917`):
  `BAMDigest`, `BAMPRFDomain`, `bamPRFInput_eq_iff_of_injective`, `bamPRFInput_ne_of_injective`,
  `bamOracleTranscript`, `length_le_of_mem_support_bamOracleTranscript`, `bamBoundedSideInfo`,
  `bamBoundedSideInfo_of_lt`, `bamBoundedSideInfo_encoder_eq_decoder`, `bamSingleSessionDecode`,
  `bamSingleSessionScheme`, `bamBlackBoxStegoScheme`, `bamBlackBoxStegoScheme_dec`, and
  `bamBlackBoxStegoScheme_enc_dec_sync`.
- **Nonce-visible adaptive API experiments, PRF game-hop, and transcript-only lifting**
  (`Arxiv.tex:916-935`, equations (18)–(20)):
  `bamNonceOracle`, `cleanNonceOracle`, `bamRealNonceExperiment`, `bamRFNonceExperiment`,
  `bamCleanNonceExperiment`, `bamNonceDistinguishingAdvantage`, `bamPRFDistinguisher`,
  `bamReal_sub_bamRF_eq_prfAdvantage`, `liftTranscriptAdversary`,
  `stegoDistinguishingAdvantage_eq_bamNonceDistinguishingAdvantage`, and
  `stegoDistinguishingAdvantage_bamBlackBoxStegoScheme_liftTranscript`.
- **Random-function vs. clean coupling / hybrid bound** (`Arxiv.tex:937-986`, equations (21)–(25)):
  `bamFreshTurn`, `abs_bamFreshTurn_sub_cleanTranscript_le`, and `bamRF_sub_bamClean_le`.
- **Theorem 1 and exact-OT specialization** (`Arxiv.tex:543-563, 987-1007`,
  equations (14), (26)–(28)):
  `bam_security_reduction_general`, `bam_security_reduction`, `exists_prfDistinguisher_bam`,
  `stegoDistinguishingAdvantage_bamBlackBoxStegoScheme_le`,
  `stegoDistinguishingAdvantage_bamBlackBoxStegoScheme_liftTranscript_le`, and
  `bam_security_reduction_otTwoPhaseLLMChannel`.
-/

public section

namespace Papers.arxiv_2609_24994

open scoped BigOperators ENNReal NNReal

/-! ### 1. Bounded PRF Domain, Autoregressive BAM Encoder & Black-Box Instantiations -/

/-- Three-block digest `(B₁ × B₂) × B₃` expanded per token into `(k_t^(1), k_t^(2), R_t)`. -/
abbrev BAMDigest (B₁ B₂ B₃ : Type*) : Type _ := (B₁ × B₂) × B₃

/-- Finite per-turn PRF query domain `Nonce × (Fin h → X) × Fin turnBudget` combining session
nonce, `h`-token context window, and bounded within-turn token index. -/
abbrev BAMPRFDomain (Nonce X : Type*) (h turnBudget : ℕ) : Type _ :=
  Nonce × (Fin h → X) × Fin turnBudget

/-- Under pairwise distinct session nonces (`Function.Injective ν`), two PRF inputs
`(ν i₁, c₁, pos₁)` and `(ν i₂, c₂, pos₂)` coincide iff their query indices, context windows, and
token positions all coincide. -/
theorem bamPRFInput_eq_iff_of_injective {Nonce X : Type*} {Q h turnBudget : ℕ}
    {ν : Fin Q → Nonce} (hν : Function.Injective ν)
    (i₁ i₂ : Fin Q) (c₁ c₂ : Fin h → X) (pos₁ pos₂ : Fin turnBudget) :
    ((ν i₁, c₁, pos₁) : BAMPRFDomain Nonce X h turnBudget) = (ν i₂, c₂, pos₂) ↔
      i₁ = i₂ ∧ c₁ = c₂ ∧ pos₁ = pos₂ := by
  simp only [Prod.mk.injEq, hν.eq_iff]

/-- Under `Function.Injective ν`, distinct `(query, position)` pairs `(i₁, pos₁) ≠ (i₂, pos₂)`
always yield distinct PRF inputs regardless of context windows `c₁, c₂`. -/
theorem bamPRFInput_ne_of_injective {Nonce X : Type*} {Q h turnBudget : ℕ}
    {ν : Fin Q → Nonce} (hν : Function.Injective ν)
    {i₁ i₂ : Fin Q} {pos₁ pos₂ : Fin turnBudget}
    (hne : (i₁, pos₁) ≠ (i₂, pos₂)) (c₁ c₂ : Fin h → X) :
    ((ν i₁, c₁, pos₁) : BAMPRFDomain Nonce X h turnBudget) ≠ (ν i₂, c₂, pos₂) := by
  intro heq
  rw [bamPRFInput_eq_iff_of_injective hν] at heq
  exact hne (Prod.ext heq.1 heq.2.2)

section TurnTranscript

variable {Prompt X DistIdx Nonce B₁ B₂ B₃ M : Type*}
  [Fintype M] [LinearOrder M] [Nonempty M] {V : ℕ}
  (bam : BAMProtocol) (hp : 0 < bam.p) (tok : X ≃ Fin V)
  (chan : LLMChannel Prompt X DistIdx (BAMCodeSym bam.p) (OTKey X bam.r))
  (toIdx : B₁ → Fin bam.r) (toPerm : B₂ → Equiv.Perm X) (toRand : B₃ → ℝ)
  (pad : X) (isEOS : X → Bool) (turnBudget : ℕ)
  (O : BAMPRFDomain Nonce X bam.h turnBudget → BAMDigest B₁ B₂ B₃)
  (ν : Nonce) (m : M) (ρ : Prompt)

/-- Autoregressive BAM stegotext generator running at most `rem` remaining tokens within
`turnBudget` using oracle `O` and continuing marginal-preserving sampling past internal decoding
commitment until `isEOS` or budget exhaustion. -/
noncomputable def bamOracleTranscript : ℕ → List X → BAMTracker M → PMF (List X)
  | 0, _, _ => PMF.pure []
  | b + 1, history, tr =>
      if hlt : history.length < turnBudget then
        let kr := expandDigest toIdx toPerm toRand
          (O (ν, contextWindow pad bam.h history, ⟨history.length, hlt⟩))
        let sym := bamSelectSymbol bam hp tr m kr.2
        (stegoNextToken chan sym kr.1 ρ history).bind fun x ↦
          if isEOS x then PMF.pure [x]
          else
            (bamOracleTranscript b (history ++ [x])
              (stepBAMTracker bam hp tok kr.1 kr.2 x tr)).map (x :: ·)
      else PMF.pure []

@[simp]
theorem bamOracleTranscript_zero (history : List X) (tr : BAMTracker M) :
    bamOracleTranscript bam hp tok chan toIdx toPerm toRand pad isEOS turnBudget
      O ν m ρ 0 history tr = PMF.pure [] := by rfl

theorem bamOracleTranscript_succ (b : ℕ) (history : List X) (tr : BAMTracker M) :
    bamOracleTranscript bam hp tok chan toIdx toPerm toRand pad isEOS turnBudget
      O ν m ρ (b + 1) history tr =
      if hlt : history.length < turnBudget then
        let kr := expandDigest toIdx toPerm toRand
          (O (ν, contextWindow pad bam.h history, ⟨history.length, hlt⟩))
        let sym := bamSelectSymbol bam hp tr m kr.2
        (stegoNextToken chan sym kr.1 ρ history).bind fun x ↦
          if isEOS x then PMF.pure [x]
          else
            (bamOracleTranscript bam hp tok chan toIdx toPerm toRand pad isEOS turnBudget
              O ν m ρ b (history ++ [x])
              (stepBAMTracker bam hp tok kr.1 kr.2 x tr)).map (x :: ·)
      else PMF.pure [] := by rfl

/-- Every stegotext suffix in `(bamOracleTranscript ... rem history tr).support` has length at
most `rem`. -/
theorem length_le_of_mem_support_bamOracleTranscript :
    ∀ (rem : ℕ) (history : List X) (tr : BAMTracker M) (xs : List X),
      xs ∈ (bamOracleTranscript bam hp tok chan toIdx toPerm toRand pad isEOS turnBudget
        O ν m ρ rem history tr).support → xs.length ≤ rem
  | 0, _, _, xs, hxs => by
      rw [bamOracleTranscript_zero, PMF.support_pure, Set.mem_singleton_iff] at hxs; simp [hxs]
  | b + 1, history, tr, xs, hxs => by
      rw [bamOracleTranscript_succ] at hxs
      by_cases hlt : history.length < turnBudget
      · simp only [hlt, ↓reduceDIte, PMF.mem_support_bind_iff] at hxs
        rcases hxs with ⟨x, _, hxs⟩
        split_ifs at hxs with heos
        · rw [PMF.support_pure, Set.mem_singleton_iff] at hxs; simp [hxs]
        · rw [PMF.mem_support_map_iff] at hxs; rcases hxs with ⟨ys, hys, rfl⟩
          exact Nat.succ_le_succ (length_le_of_mem_support_bamOracleTranscript b _ _ ys hys)
      · simp only [hlt, ↓reduceDIte, PMF.support_pure, Set.mem_singleton_iff] at hxs; simp [hxs]

end TurnTranscript

section BoundedSideInfo

variable {X Nonce B₁ B₂ B₃ : Type*} (bam : BAMProtocol)
  (toIdx : B₁ → Fin bam.r) (toPerm : B₂ → Equiv.Perm X) (toRand : B₃ → ℝ) (pad : X)

/-- Prefix-indexed bounded-turn side-information schedule derived from `(O, ν)` for prefixes
shorter than `turnBudget`, with fallback `defaultKR` outside the bounded turn range. -/
def bamBoundedSideInfo (turnBudget : ℕ)
    (O : BAMPRFDomain Nonce X bam.h turnBudget → BAMDigest B₁ B₂ B₃)
    (ν : Nonce) (defaultKR : OTKey X bam.r × ℝ) (pref : List X) : OTKey X bam.r × ℝ :=
  if hlt : pref.length < turnBudget then
    expandDigest toIdx toPerm toRand (O (ν, contextWindow pad bam.h pref, ⟨pref.length, hlt⟩))
  else defaultKR

theorem bamBoundedSideInfo_def (turnBudget : ℕ)
    (O : BAMPRFDomain Nonce X bam.h turnBudget → BAMDigest B₁ B₂ B₃)
    (ν : Nonce) (defaultKR : OTKey X bam.r × ℝ) :
    bamBoundedSideInfo bam toIdx toPerm toRand pad turnBudget O ν defaultKR = fun pref ↦
      if hlt : pref.length < turnBudget then
        expandDigest toIdx toPerm toRand (O (ν, contextWindow pad bam.h pref, ⟨pref.length, hlt⟩))
      else defaultKR := by rfl

@[simp]
theorem bamBoundedSideInfo_of_lt {turnBudget : ℕ}
    (O : BAMPRFDomain Nonce X bam.h turnBudget → BAMDigest B₁ B₂ B₃)
    (ν : Nonce) (defaultKR : OTKey X bam.r × ℝ) {pref : List X} (hlt : pref.length < turnBudget) :
    bamBoundedSideInfo bam toIdx toPerm toRand pad turnBudget O ν defaultKR pref =
      expandDigest toIdx toPerm toRand
        (O (ν, contextWindow pad bam.h pref, ⟨pref.length, hlt⟩)) := by
  rw [bamBoundedSideInfo_def]; simp [hlt]

/-- Within `pref.length + xs.length ≤ turnBudget`, `transcriptObservations` under
`bamBoundedSideInfo` is independent of `defaultKR`. -/
theorem transcriptObservations_bamBoundedSideInfo_congr {turnBudget : ℕ}
    (O : BAMPRFDomain Nonce X bam.h turnBudget → BAMDigest B₁ B₂ B₃) (ν : Nonce)
    (kr₁ kr₂ : OTKey X bam.r × ℝ) :
    ∀ (pref xs : List X), pref.length + xs.length ≤ turnBudget →
      transcriptObservations
        (bamBoundedSideInfo bam toIdx toPerm toRand pad turnBudget O ν kr₁) pref xs =
      transcriptObservations
        (bamBoundedSideInfo bam toIdx toPerm toRand pad turnBudget O ν kr₂) pref xs
  | _, [], _ => by simp
  | pref, x :: rest, hle => by
      have hlt : pref.length < turnBudget := by simp at hle; omega
      have hrest : (pref ++ [x]).length + rest.length ≤ turnBudget := by simp at hle ⊢; omega
      simp only [transcriptObservations_cons, bamBoundedSideInfo_of_lt _ _ _ _ _ _ _ _ hlt]
      rw [transcriptObservations_bamBoundedSideInfo_congr O ν kr₁ kr₂ (pref ++ [x]) rest hrest]

end BoundedSideInfo

section SchemeInstances

/-- **Bounded-Turn Encoder-Decoder Synchronization**: incremental encoder belief updates under
`bamBoundedSideInfo` match the black-box decoder's `runBAMTracker` reconstruction identically. -/
theorem bamBoundedSideInfo_encoder_eq_decoder {X Nonce B₁ B₂ B₃ M : Type*}
    [Fintype M] [LinearOrder M] [Nonempty M] {V : ℕ}
    (bam : BAMProtocol) (hp : 0 < bam.p) (tok : X ≃ Fin V)
    (toIdx : B₁ → Fin bam.r) (toPerm : B₂ → Equiv.Perm X) (toRand : B₃ → ℝ)
    (pad : X) (turnBudget : ℕ)
    (O : BAMPRFDomain Nonce X bam.h turnBudget → BAMDigest B₁ B₂ B₃)
    (ν : Nonce) (defaultKR : OTKey X bam.r × ℝ) (pref xs : List X) (tr : BAMTracker M) :
    xs.foldl (bamEncoderAdvance bam hp tok
      (bamBoundedSideInfo bam toIdx toPerm toRand pad turnBudget O ν defaultKR)) (pref, tr) =
      (pref ++ xs,
        runBAMTracker bam hp tok
          (transcriptObservations
            (bamBoundedSideInfo bam toIdx toPerm toRand pad turnBudget O ν defaultKR)
            pref xs) tr) :=
  bamEncoder_tracker_eq_decoder_tracker bam hp tok _ pref xs tr

/-- Model- and prompt-agnostic BAM single-session decoding from `(O, ν, xs)` with zero access to
`LLMChannel`, `Prompt`, or `DistIdx` (Appendix A, Table 2). -/
noncomputable def bamSingleSessionDecode (M : Type*) {X Nonce B₁ B₂ B₃ : Type*}
    [Fintype M] [LinearOrder M] [Nonempty M] {V : ℕ}
    (bam : BAMProtocol) [NeZero bam.r] (hp : 0 < bam.p) (tok : X ≃ Fin V)
    (toIdx : B₁ → Fin bam.r) (toPerm : B₂ → Equiv.Perm X) (toRand : B₃ → ℝ)
    (pad : X) (turnBudget : ℕ)
    (O : BAMPRFDomain Nonce X bam.h turnBudget → BAMDigest B₁ B₂ B₃)
    (ν : Nonce) (xs : List X) : M :=
  bamDecodeTracker (runBAMTracker bam hp tok
    (transcriptObservations
      (bamBoundedSideInfo bam toIdx toPerm toRand pad turnBudget O ν ((0, 1), 0)) [] xs)
    (initBAMTracker M bam))

theorem bamSingleSessionDecode_def (M : Type*) {X Nonce B₁ B₂ B₃ : Type*}
    [Fintype M] [LinearOrder M] [Nonempty M] {V : ℕ}
    (bam : BAMProtocol) [NeZero bam.r] (hp : 0 < bam.p) (tok : X ≃ Fin V)
    (toIdx : B₁ → Fin bam.r) (toPerm : B₂ → Equiv.Perm X) (toRand : B₃ → ℝ)
    (pad : X) (turnBudget : ℕ)
    (O : BAMPRFDomain Nonce X bam.h turnBudget → BAMDigest B₁ B₂ B₃)
    (ν : Nonce) (xs : List X) :
    bamSingleSessionDecode M bam hp tok toIdx toPerm toRand pad turnBudget O ν xs =
      bamDecodeTracker (runBAMTracker bam hp tok
        (transcriptObservations
          (bamBoundedSideInfo bam toIdx toPerm toRand pad turnBudget O ν ((0, 1), 0)) [] xs)
        (initBAMTracker M bam)) := by rfl

variable (Prompt DistIdx M : Type*) {X Seed Nonce B₁ B₂ B₃ : Type*}
  [Fintype M] [LinearOrder M] [Nonempty M] {V : ℕ}
  (bam : BAMProtocol) [NeZero bam.r] (hp : 0 < bam.p) (tok : X ≃ Fin V)
  (toIdx : B₁ → Fin bam.r) (toPerm : B₂ → Equiv.Perm X) (toRand : B₃ → ℝ)
  (pad : X) (isEOS : X → Bool) (turnBudget : ℕ)
  (F : Seed → BAMPRFDomain Nonce X bam.h turnBudget → BAMDigest B₁ B₂ B₃)

/-- Single-session `BlackBoxStegoScheme` instantiation of BAM under synchronized session nonce
`ν : Nonce` (`Meta := PUnit`). -/
noncomputable def bamSingleSessionScheme (ν : Nonce) :
    BlackBoxStegoScheme Prompt X DistIdx (BAMCodeSym bam.p) (OTKey X bam.r) Seed
      (BAMPRFDomain Nonce X bam.h turnBudget → BAMDigest B₁ B₂ B₃) M PUnit where
  keyGen κ := PMF.pure (F κ)
  enc chan O m ρ :=
    (bamOracleTranscript bam hp tok chan toIdx toPerm toRand pad isEOS turnBudget
      O ν m ρ turnBudget [] (initBAMTracker M bam)).map (PUnit.unit, ·)
  dec O _ xs :=
    PMF.pure (bamSingleSessionDecode M bam hp tok toIdx toPerm toRand pad turnBudget O ν xs)

@[simp]
theorem bamSingleSessionScheme_keyGen (ν : Nonce) (κ : Seed) :
    (bamSingleSessionScheme Prompt DistIdx M bam hp tok toIdx toPerm toRand pad isEOS
      turnBudget F ν).keyGen κ = PMF.pure (F κ) := by rfl

@[simp]
theorem bamSingleSessionScheme_enc (ν : Nonce)
    (chan : LLMChannel Prompt X DistIdx (BAMCodeSym bam.p) (OTKey X bam.r))
    (O : BAMPRFDomain Nonce X bam.h turnBudget → BAMDigest B₁ B₂ B₃) (m : M) (ρ : Prompt) :
    (bamSingleSessionScheme Prompt DistIdx M bam hp tok toIdx toPerm toRand pad isEOS
      turnBudget F ν).enc chan O m ρ =
      (bamOracleTranscript bam hp tok chan toIdx toPerm toRand pad isEOS turnBudget
        O ν m ρ turnBudget [] (initBAMTracker M bam)).map (PUnit.unit, ·) := by rfl

@[simp]
theorem bamSingleSessionScheme_dec (ν : Nonce)
    (O : BAMPRFDomain Nonce X bam.h turnBudget → BAMDigest B₁ B₂ B₃)
    (u : PUnit) (xs : List X) :
    (bamSingleSessionScheme Prompt DistIdx M bam hp tok toIdx toPerm toRand pad isEOS
      turnBudget F ν).dec O u xs =
      PMF.pure
        (bamSingleSessionDecode M bam hp tok toIdx toPerm toRand pad turnBudget O ν xs) := by
  rfl

/-- Multi-session `BlackBoxStegoScheme` instantiation of BAM sampling a fresh uniform session nonce
`ν ← PMF.uniformFintype Nonce` on each encoding invocation and passing `Meta := Nonce` to `dec`. -/
noncomputable def bamBlackBoxStegoScheme [Fintype Nonce] [Nonempty Nonce] :
    BlackBoxStegoScheme Prompt X DistIdx (BAMCodeSym bam.p) (OTKey X bam.r) Seed
      (BAMPRFDomain Nonce X bam.h turnBudget → BAMDigest B₁ B₂ B₃) M Nonce where
  keyGen κ := PMF.pure (F κ)
  enc chan O m ρ :=
    (PMF.uniformFintype Nonce).bind fun ν ↦
      (bamOracleTranscript bam hp tok chan toIdx toPerm toRand pad isEOS turnBudget
        O ν m ρ turnBudget [] (initBAMTracker M bam)).map (ν, ·)
  dec O ν xs :=
    PMF.pure (bamSingleSessionDecode M bam hp tok toIdx toPerm toRand pad turnBudget O ν xs)

@[simp]
theorem bamBlackBoxStegoScheme_keyGen [Fintype Nonce] [Nonempty Nonce] (κ : Seed) :
    (bamBlackBoxStegoScheme Prompt DistIdx M bam hp tok toIdx toPerm toRand pad isEOS
      turnBudget F).keyGen κ = PMF.pure (F κ) := by rfl

@[simp]
theorem bamBlackBoxStegoScheme_enc [Fintype Nonce] [Nonempty Nonce]
    (chan : LLMChannel Prompt X DistIdx (BAMCodeSym bam.p) (OTKey X bam.r))
    (O : BAMPRFDomain Nonce X bam.h turnBudget → BAMDigest B₁ B₂ B₃) (m : M) (ρ : Prompt) :
    (bamBlackBoxStegoScheme Prompt DistIdx M bam hp tok toIdx toPerm toRand pad isEOS
      turnBudget F).enc chan O m ρ =
      (PMF.uniformFintype Nonce).bind fun ν ↦
        (bamOracleTranscript bam hp tok chan toIdx toPerm toRand pad isEOS turnBudget
          O ν m ρ turnBudget [] (initBAMTracker M bam)).map (ν, ·) := by rfl

@[simp]
theorem bamBlackBoxStegoScheme_dec [Fintype Nonce] [Nonempty Nonce]
    (O : BAMPRFDomain Nonce X bam.h turnBudget → BAMDigest B₁ B₂ B₃)
    (ν : Nonce) (xs : List X) :
    (bamBlackBoxStegoScheme Prompt DistIdx M bam hp tok toIdx toPerm toRand pad isEOS
      turnBudget F).dec O ν xs =
      PMF.pure
        (bamSingleSessionDecode M bam hp tok toIdx toPerm toRand pad turnBudget O ν xs) := by
  rfl

/-- Multi-session `bamBlackBoxStegoScheme.dec` at metadata `ν` coincides with
`bamSingleSessionScheme ν` decoding. -/
theorem bamBlackBoxStegoScheme_dec_eq_singleSession [Fintype Nonce] [Nonempty Nonce]
    (O : BAMPRFDomain Nonce X bam.h turnBudget → BAMDigest B₁ B₂ B₃)
    (ν : Nonce) (u : PUnit) (xs : List X) :
    (bamBlackBoxStegoScheme Prompt DistIdx M bam hp tok toIdx toPerm toRand pad isEOS
      turnBudget F).dec O ν xs =
      (bamSingleSessionScheme Prompt DistIdx M bam hp tok toIdx toPerm toRand pad isEOS
        turnBudget F ν).dec O u xs := by
  rfl

/-- **Encoder-Decoder Synchronization on `bamBlackBoxStegoScheme.enc` Support**: for every
output `(ν, xs)` in `(bamBlackBoxStegoScheme.enc chan O m ρ).support`, `(i)` `xs` has length at
most `turnBudget`, and `(ii)` black-box decoding `dec O ν xs` (equivalently
`bamSingleSessionDecode` and `(bamSingleSessionScheme ν).dec O PUnit.unit xs`) equals
`PMF.pure (bamDecodeTracker ...)` on the incremental encoder tracker fold under
`bamBoundedSideInfo` for any fallback `defaultKR`. -/
theorem bamBlackBoxStegoScheme_enc_dec_sync [Fintype Nonce] [Nonempty Nonce]
    (chan : LLMChannel Prompt X DistIdx (BAMCodeSym bam.p) (OTKey X bam.r))
    (O : BAMPRFDomain Nonce X bam.h turnBudget → BAMDigest B₁ B₂ B₃)
    (m : M) (ρ : Prompt) {ν : Nonce} {xs : List X}
    (hsupp : (ν, xs) ∈
      ((bamBlackBoxStegoScheme Prompt DistIdx M bam hp tok toIdx toPerm toRand pad isEOS
        turnBudget F).enc chan O m ρ).support) :
    xs.length ≤ turnBudget ∧
      ∀ defaultKR : OTKey X bam.r × ℝ,
        (bamBlackBoxStegoScheme Prompt DistIdx M bam hp tok toIdx toPerm toRand pad isEOS
          turnBudget F).dec O ν xs =
          PMF.pure (bamDecodeTracker (xs.foldl (bamEncoderAdvance bam hp tok
            (bamBoundedSideInfo bam toIdx toPerm toRand pad turnBudget O ν defaultKR))
            ([], initBAMTracker M bam)).2) := by
  rw [bamBlackBoxStegoScheme_enc, PMF.mem_support_bind_iff] at hsupp
  rcases hsupp with ⟨ν', _, hxs⟩
  rw [PMF.mem_support_map_iff] at hxs
  rcases hxs with ⟨xs', hxs', hpair⟩
  simp only [Prod.mk.injEq] at hpair
  rcases hpair with ⟨hν, hxs_eq⟩
  subst ν' xs'
  have hlen : xs.length ≤ turnBudget :=
    length_le_of_mem_support_bamOracleTranscript bam hp tok chan toIdx toPerm toRand pad isEOS
      turnBudget O ν m ρ turnBudget [] (initBAMTracker M bam) xs hxs'
  refine ⟨hlen, fun defaultKR ↦ ?_⟩
  rw [bamBlackBoxStegoScheme_dec, bamSingleSessionDecode_def, bamBoundedSideInfo_encoder_eq_decoder]
  dsimp only
  rw [transcriptObservations_bamBoundedSideInfo_congr bam toIdx toPerm toRand pad O ν
    ((0, 1), 0) defaultKR [] xs (by simpa using hlen)]

end SchemeInstances

/-! ### 2. Nonce-Visible Real, Random-Function & Clean API Games + PRF Game-Hop -/

section NonceExperiments

/-- Nonce-visible clean covertext responder sampling a fresh public session nonce
`ν ← PMF.uniformFintype Nonce` independently of `cleanTranscript`. -/
noncomputable def cleanNonceOracle {Prompt X DistIdx CodeSym Key M : Type*}
    (Nonce : Type*) [Fintype Nonce] [Nonempty Nonce]
    (chan : LLMChannel Prompt X DistIdx CodeSym Key)
    (isEOS : X → Bool) (turnBudget : ℕ) (ρ : Prompt) (_m : M) : PMF (Nonce × List X) :=
  (PMF.uniformFintype Nonce).bind fun ν ↦ (cleanTranscript chan isEOS turnBudget ρ []).map (ν, ·)

theorem cleanNonceOracle_def {Prompt X DistIdx CodeSym Key M : Type*}
    (Nonce : Type*) [Fintype Nonce] [Nonempty Nonce]
    (chan : LLMChannel Prompt X DistIdx CodeSym Key)
    (isEOS : X → Bool) (turnBudget : ℕ) (ρ : Prompt) (m : M) :
    cleanNonceOracle Nonce chan isEOS turnBudget ρ m =
      (PMF.uniformFintype Nonce).bind fun ν ↦
        (cleanTranscript chan isEOS turnBudget ρ []).map (ν, ·) := by rfl

/-- Clean nonce-visible covertext experiment `A^Clean`. -/
noncomputable def bamCleanNonceExperiment {Prompt X DistIdx CodeSym Key Nonce M Mem : Type*}
    [Fintype Nonce] [Nonempty Nonce] (chan : LLMChannel Prompt X DistIdx CodeSym Key)
    (isEOS : X → Bool) (turnBudget : ℕ) (A : APIAdversary Prompt M (Nonce × List X) Mem) :
    PMF Bool :=
  runAPIAdversary A (cleanNonceOracle Nonce chan isEOS turnBudget)

theorem bamCleanNonceExperiment_def {Prompt X DistIdx CodeSym Key Nonce M Mem : Type*}
    [Fintype Nonce] [Nonempty Nonce] (chan : LLMChannel Prompt X DistIdx CodeSym Key)
    (isEOS : X → Bool) (turnBudget : ℕ) (A : APIAdversary Prompt M (Nonce × List X) Mem) :
    bamCleanNonceExperiment chan isEOS turnBudget A =
      runAPIAdversary A (cleanNonceOracle Nonce chan isEOS turnBudget) := by rfl

/-- Lifts any transcript-only adversary `A₀ : APIAdversary Prompt M (List X) Mem` to a
nonce-visible adversary ignoring the public session nonce while preserving `numQueries`. -/
def liftTranscriptAdversary {Prompt X M Mem : Type*} (Nonce : Type*)
    (A₀ : APIAdversary Prompt M (List X) Mem) : APIAdversary Prompt M (Nonce × List X) Mem where
  numQueries := A₀.numQueries
  init := A₀.init
  nextQuery := A₀.nextQuery
  observe mem obs := A₀.observe mem obs.2
  finish := A₀.finish

@[simp]
theorem liftTranscriptAdversary_numQueries {Prompt X M Mem : Type*} (Nonce : Type*)
    (A₀ : APIAdversary Prompt M (List X) Mem) :
    (liftTranscriptAdversary Nonce A₀).numQueries = A₀.numQueries := by rfl

@[simp]
theorem liftTranscriptAdversary_init {Prompt X M Mem : Type*} (Nonce : Type*)
    (A₀ : APIAdversary Prompt M (List X) Mem) :
    (liftTranscriptAdversary Nonce A₀).init = A₀.init := by rfl

@[simp]
theorem liftTranscriptAdversary_nextQuery {Prompt X M Mem : Type*} (Nonce : Type*)
    (A₀ : APIAdversary Prompt M (List X) Mem) :
    (liftTranscriptAdversary Nonce A₀).nextQuery = A₀.nextQuery := by rfl

@[simp]
theorem liftTranscriptAdversary_observe {Prompt X M Mem : Type*} (Nonce : Type*)
    (A₀ : APIAdversary Prompt M (List X) Mem) (mem : Mem) (obs : Nonce × List X) :
    (liftTranscriptAdversary Nonce A₀).observe mem obs = A₀.observe mem obs.2 := by rfl

@[simp]
theorem liftTranscriptAdversary_finish {Prompt X M Mem : Type*} (Nonce : Type*)
    (A₀ : APIAdversary Prompt M (List X) Mem) :
    (liftTranscriptAdversary Nonce A₀).finish = A₀.finish := by rfl

private theorem runAPIAdversary_liftTranscriptAdversary {Prompt X M Mem : Type*}
    (Nonce : Type*) (A₀ : APIAdversary Prompt M (List X) Mem)
    (oracle : Prompt → M → PMF (Nonce × List X)) :
    runAPIAdversary (liftTranscriptAdversary Nonce A₀) oracle =
      runAPIAdversary A₀ (fun ρ m ↦ (oracle ρ m).map Prod.snd) := by
  have hloop : ∀ (q : ℕ) (mem : Mem),
      runAPIAdversaryLoop (liftTranscriptAdversary Nonce A₀) oracle q mem =
        runAPIAdversaryLoop A₀ (fun ρ m ↦ (oracle ρ m).map Prod.snd) q mem := by
    intro q; induction q with
    | zero => intro _; simp [liftTranscriptAdversary]
    | succ q ih =>
        intro mem; rw [runAPIAdversaryLoop_succ, runAPIAdversaryLoop_succ]
        congr 1; funext step; cases step with
        | inl b => rfl
        | inr qm =>
            rcases qm with ⟨ρ, m, mem'⟩
            dsimp only [liftTranscriptAdversary]; rw [PMF.bind_map]
            congr 1; funext obs; simp only [Function.comp_apply]; congr 1; exact funext ih
  rw [runAPIAdversary_def, runAPIAdversary_def]; congr 1; exact funext (hloop A₀.numQueries)

section BAMNonceGames

variable {Prompt X DistIdx Seed Nonce B₁ B₂ B₃ M Mem : Type*}
  [Fintype M] [LinearOrder M] [Nonempty M] {V : ℕ}
  [Fintype Nonce] [Nonempty Nonce]
  (bam : BAMProtocol) (hp : 0 < bam.p) (tok : X ≃ Fin V)
  (chan : LLMChannel Prompt X DistIdx (BAMCodeSym bam.p) (OTKey X bam.r))
  (toIdx : B₁ → Fin bam.r) (toPerm : B₂ → Equiv.Perm X) (toRand : B₃ → ℝ)
  (pad : X) (isEOS : X → Bool) (turnBudget : ℕ)

/-- Nonce-visible BAM query responder sampling a fresh public session nonce
`ν ← PMF.uniformFintype Nonce` and returning `(ν, xs)` (`Arxiv.tex:851, 932`). -/
noncomputable def bamNonceOracle
    (O : BAMPRFDomain Nonce X bam.h turnBudget → BAMDigest B₁ B₂ B₃)
    (ρ : Prompt) (m : M) : PMF (Nonce × List X) :=
  (PMF.uniformFintype Nonce).bind fun ν ↦
    (bamOracleTranscript bam hp tok chan toIdx toPerm toRand pad isEOS turnBudget
      O ν m ρ turnBudget [] (initBAMTracker M bam)).map (ν, ·)

theorem bamNonceOracle_def
    (O : BAMPRFDomain Nonce X bam.h turnBudget → BAMDigest B₁ B₂ B₃) (ρ : Prompt) (m : M) :
    bamNonceOracle bam hp tok chan toIdx toPerm toRand pad isEOS turnBudget O ρ m =
      (PMF.uniformFintype Nonce).bind fun ν ↦
        (bamOracleTranscript bam hp tok chan toIdx toPerm toRand pad isEOS turnBudget
          O ν m ρ turnBudget [] (initBAMTracker M bam)).map (ν, ·) := by rfl

/-- Real keyed-PRF BAM experiment `A^Real` observing `(ν_i, xs_i)` across queries. -/
noncomputable def bamRealNonceExperiment [Fintype Seed] [Nonempty Seed]
    (F : Seed → BAMPRFDomain Nonce X bam.h turnBudget → BAMDigest B₁ B₂ B₃)
    (A : APIAdversary Prompt M (Nonce × List X) Mem) : PMF Bool :=
  runKeyedAPIAdversary A fun κ ↦
    bamNonceOracle bam hp tok chan toIdx toPerm toRand pad isEOS turnBudget (F κ)

theorem bamRealNonceExperiment_def [Fintype Seed] [Nonempty Seed]
    (F : Seed → BAMPRFDomain Nonce X bam.h turnBudget → BAMDigest B₁ B₂ B₃)
    (A : APIAdversary Prompt M (Nonce × List X) Mem) :
    bamRealNonceExperiment bam hp tok chan toIdx toPerm toRand pad isEOS turnBudget F A =
      runKeyedAPIAdversary A fun κ ↦
        bamNonceOracle bam hp tok chan toIdx toPerm toRand pad isEOS turnBudget (F κ) := by rfl

/-- Truly-random-function BAM experiment `A^RF` replacing `F κ` by a uniform random function `R`. -/
noncomputable def bamRFNonceExperiment [DecidableEq Nonce] [Fintype X] [DecidableEq X]
    [Fintype B₁] [Nonempty B₁] [Fintype B₂] [Nonempty B₂] [Fintype B₃] [Nonempty B₃]
    (A : APIAdversary Prompt M (Nonce × List X) Mem) : PMF Bool :=
  (PMF.uniformFintype (BAMPRFDomain Nonce X bam.h turnBudget → BAMDigest B₁ B₂ B₃)).bind fun R ↦
    runAPIAdversary A (bamNonceOracle bam hp tok chan toIdx toPerm toRand pad isEOS turnBudget R)

theorem bamRFNonceExperiment_def [DecidableEq Nonce] [Fintype X] [DecidableEq X]
    [Fintype B₁] [Nonempty B₁] [Fintype B₂] [Nonempty B₂] [Fintype B₃] [Nonempty B₃]
    (A : APIAdversary Prompt M (Nonce × List X) Mem) :
    bamRFNonceExperiment bam hp tok chan toIdx toPerm toRand pad isEOS turnBudget A =
      (PMF.uniformFintype
        (BAMPRFDomain Nonce X bam.h turnBudget → BAMDigest B₁ B₂ B₃)).bind fun R ↦
          runAPIAdversary A
            (bamNonceOracle bam hp tok chan toIdx toPerm toRand pad isEOS turnBudget R) := by rfl

/-- Nonce-visible BAM distinguishing advantage `Adv_A^BAM = |Pr[A^Real = 1] - Pr[A^Clean = 1]|`
(equation (18), `Arxiv.tex:918-922`). -/
noncomputable def bamNonceDistinguishingAdvantage [Fintype Seed] [Nonempty Seed]
    (F : Seed → BAMPRFDomain Nonce X bam.h turnBudget → BAMDigest B₁ B₂ B₃)
    (A : APIAdversary Prompt M (Nonce × List X) Mem) : ℝ :=
  |(bamRealNonceExperiment bam hp tok chan toIdx toPerm toRand pad isEOS turnBudget F A
      true).toReal -
    (bamCleanNonceExperiment chan isEOS turnBudget A true).toReal|

theorem bamNonceDistinguishingAdvantage_def [Fintype Seed] [Nonempty Seed]
    (F : Seed → BAMPRFDomain Nonce X bam.h turnBudget → BAMDigest B₁ B₂ B₃)
    (A : APIAdversary Prompt M (Nonce × List X) Mem) :
    bamNonceDistinguishingAdvantage bam hp tok chan toIdx toPerm toRand pad isEOS
      turnBudget F A =
      |(bamRealNonceExperiment bam hp tok chan toIdx toPerm toRand pad isEOS turnBudget F A
          true).toReal -
        (bamCleanNonceExperiment chan isEOS turnBudget A true).toReal| := by rfl

theorem bamNonceDistinguishingAdvantage_nonneg [Fintype Seed] [Nonempty Seed]
    (F : Seed → BAMPRFDomain Nonce X bam.h turnBudget → BAMDigest B₁ B₂ B₃)
    (A : APIAdversary Prompt M (Nonce × List X) Mem) :
    0 ≤ bamNonceDistinguishingAdvantage bam hp tok chan toIdx toPerm toRand pad isEOS
      turnBudget F A :=
  abs_nonneg _

/-- Explicit PRF distinguisher `B` constructed in the proof of Theorem 1 (`Arxiv.tex:930-935`),
simulating the BAM API to `A` by querying its oracle `O` for per-token side information. -/
noncomputable def bamPRFDistinguisher
    (A : APIAdversary Prompt M (Nonce × List X) Mem)
    (O : BAMPRFDomain Nonce X bam.h turnBudget → BAMDigest B₁ B₂ B₃) : PMF Bool :=
  runAPIAdversary A (bamNonceOracle bam hp tok chan toIdx toPerm toRand pad isEOS turnBudget O)

theorem bamPRFDistinguisher_def
    (A : APIAdversary Prompt M (Nonce × List X) Mem)
    (O : BAMPRFDomain Nonce X bam.h turnBudget → BAMDigest B₁ B₂ B₃) :
    bamPRFDistinguisher bam hp tok chan toIdx toPerm toRand pad isEOS turnBudget A O =
      runAPIAdversary A
        (bamNonceOracle bam hp tok chan toIdx toPerm toRand pad isEOS turnBudget O) := by rfl

/-- **PRF Game-Hop Identity** (equation (20), `Arxiv.tex:934`): replacing `F κ` in `A^Real` by a
uniform random function `R` in `A^RF` changes acceptance probability by exactly
`Computability.prfAdvantage F (bamPRFDistinguisher ... A)`. -/
theorem bamReal_sub_bamRF_eq_prfAdvantage [Fintype Seed] [Nonempty Seed]
    [DecidableEq Nonce] [Fintype X] [DecidableEq X]
    [Fintype B₁] [Nonempty B₁] [Fintype B₂] [Nonempty B₂] [Fintype B₃] [Nonempty B₃]
    (F : Seed → BAMPRFDomain Nonce X bam.h turnBudget → BAMDigest B₁ B₂ B₃)
    (A : APIAdversary Prompt M (Nonce × List X) Mem) :
    |(bamRealNonceExperiment bam hp tok chan toIdx toPerm toRand pad isEOS turnBudget F A
        true).toReal -
      (bamRFNonceExperiment bam hp tok chan toIdx toPerm toRand pad isEOS turnBudget A
        true).toReal| =
      Computability.prfAdvantage F
        (bamPRFDistinguisher bam hp tok chan toIdx toPerm toRand pad isEOS turnBudget A) := by
  rw [bamRealNonceExperiment_def, bamRFNonceExperiment_def]
  exact abs_runKeyedAPIAdversary_sub_eq_prfAdvantage A F
    (bamNonceOracle bam hp tok chan toIdx toPerm toRand pad isEOS turnBudget)

/-- `bamBlackBoxStegoScheme.enc` at `(O, m, ρ)` coincides definitionally with
`bamNonceOracle` at `(O, ρ, m)`. -/
theorem bamBlackBoxStegoScheme_enc_eq_bamNonceOracle [NeZero bam.r]
    (F : Seed → BAMPRFDomain Nonce X bam.h turnBudget → BAMDigest B₁ B₂ B₃)
    (O : BAMPRFDomain Nonce X bam.h turnBudget → BAMDigest B₁ B₂ B₃) (m : M) (ρ : Prompt) :
    (bamBlackBoxStegoScheme Prompt DistIdx M bam hp tok toIdx toPerm toRand pad isEOS
      turnBudget F).enc chan O m ρ =
      bamNonceOracle bam hp tok chan toIdx toPerm toRand pad isEOS turnBudget O ρ m := by
  rfl

/-- **Steganographic Advantage Equivalence**: for every nonce-visible adaptive adversary `A`, its
`stegoDistinguishingAdvantage` against `bamBlackBoxStegoScheme` with
`cleanMeta := PMF.uniformFintype Nonce` coincides identically with
`bamNonceDistinguishingAdvantage`. -/
theorem stegoDistinguishingAdvantage_eq_bamNonceDistinguishingAdvantage
    [Fintype Seed] [Nonempty Seed] [NeZero bam.r]
    (F : Seed → BAMPRFDomain Nonce X bam.h turnBudget → BAMDigest B₁ B₂ B₃)
    (A : APIAdversary Prompt M (Nonce × List X) Mem) :
    stegoDistinguishingAdvantage
      (bamBlackBoxStegoScheme Prompt DistIdx M bam hp tok toIdx toPerm toRand pad isEOS
        turnBudget F) chan isEOS turnBudget (PMF.uniformFintype Nonce) A =
    bamNonceDistinguishingAdvantage bam hp tok chan toIdx toPerm toRand pad isEOS
      turnBudget F A := by
  have hreal :
      realStegoExperiment
        (bamBlackBoxStegoScheme Prompt DistIdx M bam hp tok toIdx toPerm toRand pad isEOS
          turnBudget F) chan A =
      bamRealNonceExperiment bam hp tok chan toIdx toPerm toRand pad isEOS turnBudget F A := by
    rw [realStegoExperiment_def, inducedKeyPMF_def, bamRealNonceExperiment_def,
      runKeyedAPIAdversary_def, PMF.bind_bind]
    congr 1; funext κ
    rw [bamBlackBoxStegoScheme_keyGen, PMF.pure_bind]
    rfl
  have hclean :
      cleanCoverExperiment chan isEOS turnBudget (PMF.uniformFintype Nonce) A =
      bamCleanNonceExperiment chan isEOS turnBudget A := by
    rw [cleanCoverExperiment_def, bamCleanNonceExperiment_def]
    rfl
  rw [stegoDistinguishingAdvantage_def, bamNonceDistinguishingAdvantage_def, hreal, hclean]

/-- **Transcript-Only Lifting Reduction**: lifting a transcript-only adversary `A₀` via
`liftTranscriptAdversary Nonce A₀` reduces `stegoDistinguishingAdvantage` against
`bamBlackBoxStegoScheme` (with `cleanMeta := PMF.uniformFintype Nonce`) to the distinguishing
advantage between the transcript marginal of `enc` and `cleanTranscript`. -/
theorem stegoDistinguishingAdvantage_bamBlackBoxStegoScheme_liftTranscript
    [Fintype Seed] [Nonempty Seed] [NeZero bam.r]
    (F : Seed → BAMPRFDomain Nonce X bam.h turnBudget → BAMDigest B₁ B₂ B₃)
    (A₀ : APIAdversary Prompt M (List X) Mem) :
    stegoDistinguishingAdvantage
      (bamBlackBoxStegoScheme Prompt DistIdx M bam hp tok toIdx toPerm toRand pad isEOS
        turnBudget F) chan isEOS turnBudget (PMF.uniformFintype Nonce)
      (liftTranscriptAdversary Nonce A₀) =
    |(runKeyedAPIAdversary A₀ (fun κ ρ m ↦
        ((bamBlackBoxStegoScheme Prompt DistIdx M bam hp tok toIdx toPerm toRand pad isEOS
          turnBudget F).enc chan (F κ) m ρ).map Prod.snd) true).toReal -
      (runAPIAdversary A₀ (fun ρ _ ↦ cleanTranscript chan isEOS turnBudget ρ []) true).toReal| := by
  have hreal :
      realStegoExperiment
        (bamBlackBoxStegoScheme Prompt DistIdx M bam hp tok toIdx toPerm toRand pad isEOS
          turnBudget F) chan (liftTranscriptAdversary Nonce A₀) =
      runKeyedAPIAdversary A₀ (fun κ ρ m ↦
        ((bamBlackBoxStegoScheme Prompt DistIdx M bam hp tok toIdx toPerm toRand pad isEOS
          turnBudget F).enc chan (F κ) m ρ).map Prod.snd) := by
    rw [realStegoExperiment_def, inducedKeyPMF_def, runKeyedAPIAdversary_def, PMF.bind_bind]
    congr 1; funext κ
    rw [bamBlackBoxStegoScheme_keyGen, PMF.pure_bind, runAPIAdversary_liftTranscriptAdversary]
  have hclean :
      cleanCoverExperiment chan isEOS turnBudget (PMF.uniformFintype Nonce)
        (liftTranscriptAdversary Nonce A₀) =
      runAPIAdversary A₀ (fun ρ _ ↦ cleanTranscript chan isEOS turnBudget ρ []) := by
    rw [cleanCoverExperiment_def, runAPIAdversary_liftTranscriptAdversary]
    congr 1; funext ρ; funext m
    rw [PMF.map_bind]
    have hmap : ∀ ν : Nonce,
        ((cleanTranscript chan isEOS turnBudget ρ []).map (ν, ·)).map Prod.snd =
          cleanTranscript chan isEOS turnBudget ρ [] := fun ν ↦ by
      have hid : (Prod.snd : Nonce × List X → List X) ∘ (ν, ·) = id := rfl
      rw [PMF.map_comp, hid, PMF.map_id]
    simp_rw [hmap]
    exact PMF.bind_const _ _
  rw [stegoDistinguishingAdvantage_def, hreal, hclean]

end BAMNonceGames

end NonceExperiments

/-! ### 3. Random-Function vs. Clean Coupling / Hybrid Bound (`Arxiv.tex:937-986`) -/

section CouplingHybrid

private lemma uniformFintype_fin_succ_bind {Nonce α : Type*} [Fintype Nonce] [Nonempty Nonce]
    (q : ℕ) (f : (Fin (q + 1) → Nonce) → PMF α) :
    (PMF.uniformFintype (Fin (q + 1) → Nonce)).bind f =
      (PMF.uniformFintype Nonce).bind fun ν₀ ↦
        (PMF.uniformFintype (Fin q → Nonce)).bind fun tail ↦
          f (@Fin.cons q (fun _ ↦ Nonce) ν₀ tail) := by
  rw [← map_equiv_uniformFintype (Fin.consEquiv (fun _ : Fin (q + 1) ↦ Nonce)),
    uniformFintype_prod_eq Nonce (Fin q → Nonce), PMF.bind_map, prod_bind_eq]; rfl

private noncomputable def runPreSampledAdversaryLoop {Prompt Msg Obs Nonce Mem : Type*}
    (A : APIAdversary Prompt Msg Obs Mem) (oracleAt : Nonce → Prompt → Msg → PMF Obs) :
    ∀ q : ℕ, (Fin q → Nonce) → Mem → PMF Bool
  | 0, _, mem => A.finish mem
  | q + 1, ν, mem => (A.nextQuery mem).bind fun
      | Sum.inl b => PMF.pure b
      | Sum.inr (ρ, m, mem') => (oracleAt (ν 0) ρ m).bind fun obs ↦
          (A.observe mem' obs).bind (runPreSampledAdversaryLoop A oracleAt q (Fin.tail ν))

private noncomputable def runPreSampledAdversary {Prompt Msg Obs Nonce Mem : Type*}
    (A : APIAdversary Prompt Msg Obs Mem) (oracleAt : Nonce → Prompt → Msg → PMF Obs)
    (ν : Fin A.numQueries → Nonce) : PMF Bool :=
  A.init.bind (runPreSampledAdversaryLoop A oracleAt A.numQueries ν)

private theorem runAPIAdversary_eq_bind_preSampled {Prompt Msg Obs Nonce Mem : Type*}
    [Fintype Nonce] [Nonempty Nonce]
    (A : APIAdversary Prompt Msg Obs Mem) (oracleAt : Nonce → Prompt → Msg → PMF Obs) :
    runAPIAdversary A (fun ρ m ↦ (PMF.uniformFintype Nonce).bind fun ν₀ ↦ oracleAt ν₀ ρ m) =
      (PMF.uniformFintype (Fin A.numQueries → Nonce)).bind
        (runPreSampledAdversary A oracleAt) := by
  have hloop : ∀ (q : ℕ) (mem : Mem),
      runAPIAdversaryLoop A
        (fun ρ m ↦ (PMF.uniformFintype Nonce).bind fun ν₀ ↦ oracleAt ν₀ ρ m) q mem =
        (PMF.uniformFintype (Fin q → Nonce)).bind fun ν ↦
          runPreSampledAdversaryLoop A oracleAt q ν mem := by
    intro q; induction q with
    | zero =>
        intro mem; rw [runAPIAdversaryLoop_zero]
        exact (PMF.bind_const (PMF.uniformFintype (Fin 0 → Nonce)) (A.finish mem)).symm
    | succ q ih =>
        intro mem; rw [runAPIAdversaryLoop_succ]; symm
        let stepBody : (Fin (q + 1) → Nonce) → Bool ⊕ (Prompt × Msg × Mem) → PMF Bool :=
          fun ν step ↦ match step with
            | Sum.inl b => PMF.pure b
            | Sum.inr (ρ, m, mem') => (oracleAt (ν 0) ρ m).bind fun obs ↦
                (A.observe mem' obs).bind (runPreSampledAdversaryLoop A oracleAt q (Fin.tail ν))
        rw [show (fun ν ↦ runPreSampledAdversaryLoop A oracleAt (q + 1) ν mem) =
            fun ν ↦ (A.nextQuery mem).bind (stepBody ν) from rfl,
          PMF.bind_comm (PMF.uniformFintype (Fin (q + 1) → Nonce)) (A.nextQuery mem) stepBody]
        congr 1; funext step; cases step with
        | inl b => exact PMF.bind_const _ _
        | inr qm =>
            rcases qm with ⟨ρ, m, mem'⟩; dsimp only [stepBody]
            rw [uniformFintype_fin_succ_bind, PMF.bind_bind]; congr 1; funext ν₀
            have hcons : ∀ tail : Fin q → Nonce,
                (oracleAt (@Fin.cons q (fun _ ↦ Nonce) ν₀ tail 0) ρ m).bind (fun obs ↦
                  (A.observe mem' obs).bind (runPreSampledAdversaryLoop A oracleAt q
                    (Fin.tail (@Fin.cons q (fun _ ↦ Nonce) ν₀ tail)))) =
                (oracleAt ν₀ ρ m).bind (fun obs ↦
                  (A.observe mem' obs).bind (runPreSampledAdversaryLoop A oracleAt q tail)) :=
              fun _ ↦ by simp only [Fin.cons_zero, Fin.tail_cons]
            simp_rw [hcons]
            rw [PMF.bind_comm (PMF.uniformFintype (Fin q → Nonce)) (oracleAt ν₀ ρ m)]
            congr 1; funext obs
            rw [PMF.bind_comm (PMF.uniformFintype (Fin q → Nonce)) (A.observe mem' obs)]
            congr 1; funext mem''; exact (ih mem'').symm
  rw [runAPIAdversary_def, funext (hloop A.numQueries)]
  exact PMF.bind_comm A.init (PMF.uniformFintype (Fin A.numQueries → Nonce)) _

private theorem abs_runPreSampledAdversary_sub_le {Prompt Msg Obs Nonce Mem : Type*}
    (A : APIAdversary Prompt Msg Obs Mem)
    (oracle₁ oracle₂ : Nonce → Prompt → Msg → PMF Obs) {ε : ℝ} (hε : 0 ≤ ε)
    (hstep : ∀ (ν₀ : Nonce) (ρ : Prompt) (m : Msg) (D : Obs → PMF Bool),
      |(((oracle₁ ν₀ ρ m).bind D) true).toReal -
        (((oracle₂ ν₀ ρ m).bind D) true).toReal| ≤ ε)
    (ν : Fin A.numQueries → Nonce) :
    |(runPreSampledAdversary A oracle₁ ν true).toReal -
      (runPreSampledAdversary A oracle₂ ν true).toReal| ≤ (A.numQueries : ℝ) * ε := by
  have hloop : ∀ (q : ℕ) (ν' : Fin q → Nonce) (mem : Mem),
      |(runPreSampledAdversaryLoop A oracle₁ q ν' mem true).toReal -
        (runPreSampledAdversaryLoop A oracle₂ q ν' mem true).toReal| ≤ (q : ℝ) * ε := by
    intro q; induction q with
    | zero => intro _ _; simp [runPreSampledAdversaryLoop]
    | succ q ih =>
        intro ν' mem; unfold runPreSampledAdversaryLoop
        refine abs_pmf_bind_true_sub_le (A.nextQuery mem) _ _ ?_
        rintro (b | ⟨ρ, m, mem'⟩)
        · simp only [PMF.pure_apply, Bool.true_eq, sub_self, abs_zero, Nat.cast_add, Nat.cast_one]
          positivity
        · let D₁ : Obs → PMF Bool := fun obs ↦
            (A.observe mem' obs).bind (runPreSampledAdversaryLoop A oracle₁ q (Fin.tail ν'))
          let D₂ : Obs → PMF Bool := fun obs ↦
            (A.observe mem' obs).bind (runPreSampledAdversaryLoop A oracle₂ q (Fin.tail ν'))
          have htri := abs_sub_le (((oracle₁ (ν' 0) ρ m).bind D₁ true).toReal)
            (((oracle₂ (ν' 0) ρ m).bind D₁ true).toReal)
            (((oracle₂ (ν' 0) ρ m).bind D₂ true).toReal)
          have h1 := hstep (ν' 0) ρ m D₁
          have h2 := abs_pmf_bind_true_sub_le (oracle₂ (ν' 0) ρ m) D₁ D₂ fun obs ↦
            abs_pmf_bind_true_sub_le (A.observe mem' obs) _ _ (ih (Fin.tail ν'))
          push_cast; linarith
  exact abs_pmf_bind_true_sub_le A.init _ _ (hloop A.numQueries ν)

section FreshOracle

variable {Dom Out : Type*} [Fintype Dom] [DecidableEq Dom] [Fintype Out] [Nonempty Out]

private structure IsFreshOracleProg {α : Type*}
    (U : Finset Dom) (prog : (Dom → Out) → PMF α) (fresh : PMF α) : Prop where
  dependsOnly : ∀ R₁ R₂ : Dom → Out, (∀ z ∈ U, R₁ z = R₂ z) → prog R₁ = prog R₂
  avg_eq : (PMF.uniformFintype (Dom → Out)).bind prog = fresh

private def splitFinsetFunEquiv (U : Finset Dom) :
    ((U → Out) × ({d : Dom // d ∉ U} → Out)) ≃ (Dom → Out) where
  toFun p d := if hd : d ∈ U then p.1 ⟨d, hd⟩ else p.2 ⟨d, hd⟩
  invFun R := (fun x ↦ R x.1, fun y ↦ R y.1)
  left_inv := fun ⟨_, _⟩ ↦ by ext1 <;> (funext ⟨d, hd⟩; simp [hd])
  right_inv R := by funext d; dsimp only; split_ifs <;> rfl

private theorem uniformFintype_fun_bind_split {α : Type*}
    (U : Finset Dom) (f : (Dom → Out) → PMF α) :
    (PMF.uniformFintype (Dom → Out)).bind f =
      (PMF.uniformFintype (U → Out)).bind fun g ↦
        (PMF.uniformFintype ({d : Dom // d ∉ U} → Out)).bind fun h ↦
          f (splitFinsetFunEquiv U (g, h)) := by
  rw [← map_equiv_uniformFintype (splitFinsetFunEquiv (Out := Out) U),
    uniformFintype_prod_eq (U → Out) ({d : Dom // d ∉ U} → Out), PMF.bind_map, prod_bind_eq]
  rfl

private theorem IsFreshOracleProg.const {α : Type*} (p : PMF α) :
    IsFreshOracleProg (Dom := Dom) (Out := Out) ∅ (fun _ ↦ p) p :=
  ⟨fun _ _ _ ↦ rfl, PMF.bind_const _ p⟩

private theorem IsFreshOracleProg.mono {α : Type*}
    {U₁ U₂ : Finset Dom} {prog : (Dom → Out) → PMF α} {fresh : PMF α}
    (h : IsFreshOracleProg U₁ prog fresh) (hsub : U₁ ⊆ U₂) : IsFreshOracleProg U₂ prog fresh :=
  ⟨fun R₁ R₂ hR ↦ h.dependsOnly R₁ R₂ fun z hz ↦ hR z (hsub hz), h.avg_eq⟩

private theorem IsFreshOracleProg.eval (z : Dom) :
    IsFreshOracleProg ({z} : Finset Dom) (fun R : Dom → Out ↦ PMF.pure (R z))
      (PMF.uniformFintype Out) where
  dependsOnly R₁ R₂ hR := by rw [hR z (Finset.mem_singleton_self z)]
  avg_eq := by
    have hsnd := congrArg (PMF.map Prod.snd)
      (Computability.uniformFintype_fun_eval_notMem (Out := Out)
        (∅ : Finset Dom) (Finset.notMem_empty z))
    rw [PMF.map_comp, map_snd_prod_eq] at hsnd
    have hbm : (PMF.uniformFintype (Dom → Out)).bind (fun R ↦ PMF.pure (R z)) =
        (PMF.uniformFintype (Dom → Out)).map
          (Prod.snd ∘ fun R : Dom → Out ↦ (fun x : (∅ : Finset Dom) ↦ R x.1, R z)) := by
      ext y; simp [PMF.bind_apply, PMF.map_apply]
    exact hbm.trans hsnd

private theorem IsFreshOracleProg.bind {α β : Type*}
    {U₁ U₂ : Finset Dom} {prog₁ : (Dom → Out) → PMF α} {fresh₁ : PMF α}
    {prog₂ : α → (Dom → Out) → PMF β} {fresh₂ : α → PMF β}
    (hdisj : Disjoint U₁ U₂) (h₁ : IsFreshOracleProg U₁ prog₁ fresh₁)
    (h₂ : ∀ a : α, IsFreshOracleProg U₂ (prog₂ a) (fresh₂ a)) :
    IsFreshOracleProg (U₁ ∪ U₂)
      (fun R ↦ (prog₁ R).bind fun a ↦ prog₂ a R) (fresh₁.bind fresh₂) where
  dependsOnly R₁ R₂ hR := by
    rw [h₁.dependsOnly R₁ R₂ fun z hz ↦ hR z (Finset.mem_union_left U₂ hz)]
    congr 1; funext a; exact (h₂ a).dependsOnly R₁ R₂ fun z hz ↦ hR z (Finset.mem_union_right U₁ hz)
  avg_eq := by
    let Compl := {d : Dom // d ∉ U₁}
    let h₀ : Compl → Out := fun _ ↦ Classical.arbitrary Out
    have h₁_indep_h : ∀ (g : U₁ → Out) (h : Compl → Out),
        prog₁ (splitFinsetFunEquiv U₁ (g, h)) = prog₁ (splitFinsetFunEquiv U₁ (g, h₀)) :=
      fun g h ↦ h₁.dependsOnly _ _ fun z hz ↦ by simp [splitFinsetFunEquiv, hz]
    have h₂_indep_g : ∀ (a : α) (g g' : U₁ → Out) (h : Compl → Out),
        prog₂ a (splitFinsetFunEquiv U₁ (g, h)) = prog₂ a (splitFinsetFunEquiv U₁ (g', h)) :=
      fun a g g' h ↦ (h₂ a).dependsOnly _ _ fun z hz ↦ by
        simp [splitFinsetFunEquiv, Finset.disjoint_right.mp hdisj hz]
    have h₂_avg : ∀ (a : α) (g : U₁ → Out),
        (PMF.uniformFintype (Compl → Out)).bind
          (fun h ↦ prog₂ a (splitFinsetFunEquiv U₁ (g, h))) = fresh₂ a := fun a g ↦ by
      calc (PMF.uniformFintype (Compl → Out)).bind
              (fun h ↦ prog₂ a (splitFinsetFunEquiv U₁ (g, h)))
          = (PMF.uniformFintype (U₁ → Out)).bind fun g' ↦
              (PMF.uniformFintype (Compl → Out)).bind fun h ↦
                prog₂ a (splitFinsetFunEquiv U₁ (g', h)) := by
            rw [← PMF.bind_const (PMF.uniformFintype (U₁ → Out))
              ((PMF.uniformFintype (Compl → Out)).bind fun h ↦
                prog₂ a (splitFinsetFunEquiv U₁ (g, h)))]
            congr 1; funext g'; congr 1; funext h; exact h₂_indep_g a g g' h
        _ = (PMF.uniformFintype (Dom → Out)).bind (prog₂ a) :=
            (uniformFintype_fun_bind_split U₁ (prog₂ a)).symm
        _ = fresh₂ a := (h₂ a).avg_eq
    calc (PMF.uniformFintype (Dom → Out)).bind (fun R ↦ (prog₁ R).bind fun a ↦ prog₂ a R)
        = (PMF.uniformFintype (U₁ → Out)).bind fun g ↦
            (PMF.uniformFintype (Compl → Out)).bind fun h ↦
              (prog₁ (splitFinsetFunEquiv U₁ (g, h₀))).bind fun a ↦
                prog₂ a (splitFinsetFunEquiv U₁ (g, h)) := by
          rw [uniformFintype_fun_bind_split U₁]
          congr 1; funext g; congr 1; funext h; rw [h₁_indep_h g h]
      _ = (PMF.uniformFintype (U₁ → Out)).bind fun g ↦
            (prog₁ (splitFinsetFunEquiv U₁ (g, h₀))).bind fun a ↦
              (PMF.uniformFintype (Compl → Out)).bind fun h ↦
                prog₂ a (splitFinsetFunEquiv U₁ (g, h)) := by
          congr 1; funext g; exact PMF.bind_comm (PMF.uniformFintype (Compl → Out)) _ _
      _ = (PMF.uniformFintype (U₁ → Out)).bind fun g ↦
            (prog₁ (splitFinsetFunEquiv U₁ (g, h₀))).bind fresh₂ := by
          congr 1; funext g; congr 1; funext a; exact h₂_avg a g
      _ = (PMF.uniformFintype (U₁ → Out)).bind fun g ↦
            (PMF.uniformFintype (Compl → Out)).bind fun h ↦
              (prog₁ (splitFinsetFunEquiv U₁ (g, h))).bind fresh₂ := by
          congr 1; funext g
          rw [← PMF.bind_const (PMF.uniformFintype (Compl → Out))
            ((prog₁ (splitFinsetFunEquiv U₁ (g, h₀))).bind fresh₂)]
          congr 1; funext h; rw [h₁_indep_h g h]
      _ = ((PMF.uniformFintype (Dom → Out)).bind prog₁).bind fresh₂ := by
          rw [uniformFintype_fun_bind_split U₁ prog₁, PMF.bind_bind]
          congr 1; funext g; rw [PMF.bind_bind]
      _ = fresh₁.bind fresh₂ := by rw [h₁.avg_eq]

private theorem IsFreshOracleProg.const_bind {α β : Type*}
    {U : Finset Dom} (p : PMF α) {prog₂ : α → (Dom → Out) → PMF β} {fresh₂ : α → PMF β}
    (h₂ : ∀ a : α, IsFreshOracleProg U (prog₂ a) (fresh₂ a)) :
    IsFreshOracleProg U (fun R ↦ p.bind fun a ↦ prog₂ a R) (p.bind fresh₂) where
  dependsOnly R₁ R₂ hR := by congr 1; funext a; exact (h₂ a).dependsOnly R₁ R₂ hR
  avg_eq := by
    rw [PMF.bind_comm (PMF.uniformFintype (Dom → Out)) p]; congr 1; funext a; exact (h₂ a).avg_eq

private theorem IsFreshOracleProg.map {α β : Type*}
    {U : Finset Dom} {prog : (Dom → Out) → PMF α} {fresh : PMF α}
    (h : IsFreshOracleProg U prog fresh) (f : α → β) :
    IsFreshOracleProg U (fun R ↦ (prog R).map f) (fresh.map f) where
  dependsOnly R₁ R₂ hR := by rw [h.dependsOnly R₁ R₂ hR]
  avg_eq := by rw [← PMF.map_bind, h.avg_eq]

end FreshOracle

section FreshTurn

variable {Prompt X DistIdx M : Type*} [Fintype M] [LinearOrder M] [Nonempty M] {V : ℕ}
  (bam : BAMProtocol) (hp : 0 < bam.p) (tok : X ≃ Fin V)
  (chan : LLMChannel Prompt X DistIdx (BAMCodeSym bam.p) (OTKey X bam.r))
  (PK : PMF (OTKey X bam.r)) (PR : PMF ℝ) (isEOS : X → Bool) (m : M) (ρ : Prompt)

/-- Idealized single-turn BAM generator sampling fresh independent `(k_t, R_t) ← PK.prod PR` at
each generated token (`Arxiv.tex:937-953`). -/
noncomputable def bamFreshTurn : ℕ → List X → BAMTracker M → PMF (List X)
  | 0, _, _ => PMF.pure []
  | b + 1, history, tr =>
      (PK.prod PR).bind fun kr ↦
        (stegoNextToken chan (bamSelectSymbol bam hp tr m kr.2) kr.1 ρ history).bind fun x ↦
          if isEOS x then PMF.pure [x]
          else
            (bamFreshTurn b (history ++ [x])
              (stepBAMTracker bam hp tok kr.1 kr.2 x tr)).map (x :: ·)

@[simp]
theorem bamFreshTurn_zero (history : List X) (tr : BAMTracker M) :
    bamFreshTurn bam hp tok chan PK PR isEOS m ρ 0 history tr = PMF.pure [] := by rfl

theorem bamFreshTurn_succ (b : ℕ) (history : List X) (tr : BAMTracker M) :
    bamFreshTurn bam hp tok chan PK PR isEOS m ρ (b + 1) history tr =
      (PK.prod PR).bind fun kr ↦
        (stegoNextToken chan (bamSelectSymbol bam hp tr m kr.2) kr.1 ρ history).bind fun x ↦
          if isEOS x then PMF.pure [x]
          else
            (bamFreshTurn bam hp tok chan PK PR isEOS m ρ b (history ++ [x])
              (stepBAMTracker bam hp tok kr.1 kr.2 x tr)).map (x :: ·) := by rfl

end FreshTurn

private def turnFootprint {Nonce X : Type*} [Fintype Nonce] [DecidableEq Nonce] [Fintype X]
    (h turnBudget : ℕ) (ν₀ : Nonce) (start : ℕ) : Finset (BAMPRFDomain Nonce X h turnBudget) :=
  Finset.univ.filter fun z ↦ z.1 = ν₀ ∧ start ≤ z.2.2.1

private theorem isFreshOracleProg_bamOracleTranscript {Prompt X DistIdx Nonce B₁ B₂ B₃ M : Type*}
    [Fintype Nonce] [DecidableEq Nonce] [Fintype X] [DecidableEq X]
    [Fintype B₁] [Nonempty B₁] [Fintype B₂] [Nonempty B₂] [Fintype B₃] [Nonempty B₃]
    [Fintype M] [LinearOrder M] [Nonempty M] {V : ℕ}
    (bam : BAMProtocol) (hp : 0 < bam.p) (tok : X ≃ Fin V)
    (chan : LLMChannel Prompt X DistIdx (BAMCodeSym bam.p) (OTKey X bam.r))
    (toIdx : B₁ → Fin bam.r) (toPerm : B₂ → Equiv.Perm X) (toRand : B₃ → ℝ)
    (pad : X) (isEOS : X → Bool) (turnBudget : ℕ) (ν₀ : Nonce) (m : M) (ρ : Prompt) :
    let PK := ((PMF.uniformFintype B₁).map toIdx).prod ((PMF.uniformFintype B₂).map toPerm)
    let PR := (PMF.uniformFintype B₃).map toRand
    ∀ (rem : ℕ) (history : List X) (tr : BAMTracker M), history.length + rem ≤ turnBudget →
      IsFreshOracleProg (turnFootprint (X := X) bam.h turnBudget ν₀ history.length)
        (fun R ↦ bamOracleTranscript bam hp tok chan toIdx toPerm toRand pad isEOS
          turnBudget R ν₀ m ρ rem history tr)
        (bamFreshTurn bam hp tok chan PK PR isEOS m ρ rem history tr) := by
  intro PK PR rem; induction rem with
  | zero =>
      intro history tr _
      simpa only [bamOracleTranscript_zero, bamFreshTurn_zero] using
        (IsFreshOracleProg.const (PMF.pure ([] : List X))).mono (Finset.empty_subset _)
  | succ b ih =>
      intro history tr hle
      have hlt : history.length < turnBudget := by omega
      let z₀ : BAMPRFDomain Nonce X bam.h turnBudget :=
        (ν₀, contextWindow pad bam.h history, ⟨history.length, hlt⟩)
      have heval_kr : IsFreshOracleProg ({z₀} : Finset _)
          (fun R : BAMPRFDomain Nonce X bam.h turnBudget → BAMDigest B₁ B₂ B₃ ↦
            PMF.pure (expandDigest toIdx toPerm toRand (R z₀))) (PK.prod PR) := by
        have hm := (IsFreshOracleProg.eval (Out := BAMDigest B₁ B₂ B₃) z₀).map
          (expandDigest toIdx toPerm toRand)
        rw [map_expandDigest_uniformFintype] at hm; simpa only [PMF.pure_map] using hm
      have hdisj : Disjoint ({z₀} : Finset _)
          (turnFootprint (X := X) bam.h turnBudget ν₀ (history.length + 1)) := by
        rw [Finset.disjoint_singleton_left]; simp [turnFootprint, z₀]
      have hsub : ({z₀} : Finset _) ∪
          turnFootprint (X := X) bam.h turnBudget ν₀ (history.length + 1) ⊆
          turnFootprint (X := X) bam.h turnBudget ν₀ history.length := by
        intro z hz; simp only [Finset.mem_union, Finset.mem_singleton, turnFootprint,
          Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        rcases hz with rfl | ⟨h1, h2⟩ <;> [exact ⟨rfl, le_rfl⟩; exact ⟨h1, by omega⟩]
      have htail : ∀ kr : OTKey X bam.r × ℝ,
          IsFreshOracleProg (turnFootprint (X := X) bam.h turnBudget ν₀ (history.length + 1))
            (fun R ↦ (stegoNextToken chan (bamSelectSymbol bam hp tr m kr.2) kr.1 ρ history).bind
              fun x ↦ if isEOS x then PMF.pure [x]
                else (bamOracleTranscript bam hp tok chan toIdx toPerm toRand pad isEOS turnBudget
                  R ν₀ m ρ b (history ++ [x])
                  (stepBAMTracker bam hp tok kr.1 kr.2 x tr)).map (x :: ·))
            ((stegoNextToken chan (bamSelectSymbol bam hp tr m kr.2) kr.1 ρ history).bind
              fun x ↦ if isEOS x then PMF.pure [x]
                else (bamFreshTurn bam hp tok chan PK PR isEOS m ρ b (history ++ [x])
                  (stepBAMTracker bam hp tok kr.1 kr.2 x tr)).map (x :: ·)) := fun kr ↦
        IsFreshOracleProg.const_bind _ fun x ↦ by
          split_ifs with heos
          · exact (IsFreshOracleProg.const (PMF.pure [x])).mono (Finset.empty_subset _)
          · have hih := (ih (history ++ [x])
              (stepBAMTracker bam hp tok kr.1 kr.2 x tr) (by simp; omega)).map (x :: ·)
            rwa [List.length_append, List.length_singleton] at hih
      have hcomb := (heval_kr.bind hdisj htail).mono hsub
      exact ⟨fun R₁ R₂ hR ↦ by
          simpa only [bamOracleTranscript_succ, hlt, ↓reduceDIte, PMF.pure_bind] using
            hcomb.dependsOnly R₁ R₂ hR,
        by simpa only [bamOracleTranscript_succ, hlt, ↓reduceDIte, PMF.pure_bind,
            bamFreshTurn_succ] using hcomb.avg_eq⟩

private def queryFootprint {Nonce X : Type*} [Fintype Nonce] [DecidableEq Nonce] [Fintype X]
    (h turnBudget : ℕ) {q : ℕ} (ν : Fin q → Nonce) : Finset (BAMPRFDomain Nonce X h turnBudget) :=
  Finset.univ.filter fun z ↦ ∃ i : Fin q, z.1 = ν i

private theorem runPreSampled_bamRF_eq_fresh_of_injective
    {Prompt X DistIdx Nonce B₁ B₂ B₃ M Mem : Type*}
    [Fintype Nonce] [DecidableEq Nonce] [Fintype X] [DecidableEq X]
    [Fintype B₁] [Nonempty B₁] [Fintype B₂] [Nonempty B₂] [Fintype B₃] [Nonempty B₃]
    [Fintype M] [LinearOrder M] [Nonempty M] {V : ℕ}
    (bam : BAMProtocol) (hp : 0 < bam.p) (tok : X ≃ Fin V)
    (chan : LLMChannel Prompt X DistIdx (BAMCodeSym bam.p) (OTKey X bam.r))
    (toIdx : B₁ → Fin bam.r) (toPerm : B₂ → Equiv.Perm X) (toRand : B₃ → ℝ)
    (pad : X) (isEOS : X → Bool) (turnBudget : ℕ)
    (A : APIAdversary Prompt M (Nonce × List X) Mem)
    {ν : Fin A.numQueries → Nonce} (hν : Function.Injective ν) :
    let PK := ((PMF.uniformFintype B₁).map toIdx).prod ((PMF.uniformFintype B₂).map toPerm)
    let PR := (PMF.uniformFintype B₃).map toRand
    (PMF.uniformFintype (BAMPRFDomain Nonce X bam.h turnBudget → BAMDigest B₁ B₂ B₃)).bind
      (fun R ↦ runPreSampledAdversary A
        (fun ν₀ ρ m ↦ (bamOracleTranscript bam hp tok chan toIdx toPerm toRand pad isEOS
          turnBudget R ν₀ m ρ turnBudget [] (initBAMTracker M bam)).map (ν₀, ·)) ν) =
    runPreSampledAdversary A
      (fun ν₀ ρ m ↦ (bamFreshTurn bam hp tok chan PK PR isEOS m ρ turnBudget []
        (initBAMTracker M bam)).map (ν₀, ·)) ν := by
  intro PK PR
  let bamAt (R : BAMPRFDomain Nonce X bam.h turnBudget → BAMDigest B₁ B₂ B₃) (ν₀ : Nonce)
      (ρ : Prompt) (m : M) : PMF (Nonce × List X) :=
    (bamOracleTranscript bam hp tok chan toIdx toPerm toRand pad isEOS turnBudget R ν₀ m ρ
      turnBudget [] (initBAMTracker M bam)).map (ν₀, ·)
  let freshAt (ν₀ : Nonce) (ρ : Prompt) (m : M) : PMF (Nonce × List X) :=
    (bamFreshTurn bam hp tok chan PK PR isEOS m ρ turnBudget [] (initBAMTracker M bam)).map (ν₀, ·)
  have hloop : ∀ (q : ℕ) (ν' : Fin q → Nonce), Function.Injective ν' → ∀ (mem : Mem),
      IsFreshOracleProg (queryFootprint (X := X) bam.h turnBudget ν')
        (fun R ↦ runPreSampledAdversaryLoop A (bamAt R) q ν' mem)
        (runPreSampledAdversaryLoop A freshAt q ν' mem) := by
    intro q; induction q with
    | zero =>
        intro ν' _ mem; simpa only [runPreSampledAdversaryLoop] using
          (IsFreshOracleProg.const (A.finish mem)).mono (Finset.empty_subset _)
    | succ q ih =>
        intro ν' hν' mem
        have hdisj : Disjoint (turnFootprint (X := X) bam.h turnBudget (ν' 0) 0)
            (queryFootprint (X := X) bam.h turnBudget (Fin.tail ν')) := by
          rw [Finset.disjoint_left]; intro z hz₀ hzt
          simp only [turnFootprint, queryFootprint, Finset.mem_filter, Finset.mem_univ,
            true_and] at hz₀ hzt
          rcases hzt with ⟨j, hj⟩; exact Fin.succ_ne_zero j (hν' (hz₀.1.symm.trans hj)).symm
        have hsub : turnFootprint (X := X) bam.h turnBudget (ν' 0) 0 ∪
            queryFootprint (X := X) bam.h turnBudget (Fin.tail ν') ⊆
            queryFootprint (X := X) bam.h turnBudget ν' := by
          intro z hz; simp only [Finset.mem_union, turnFootprint, queryFootprint,
            Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
          rcases hz with ⟨hz₀, _⟩ | ⟨j, hj⟩ <;> [exact ⟨0, hz₀⟩; exact ⟨j.succ, hj⟩]
        unfold runPreSampledAdversaryLoop
        refine IsFreshOracleProg.const_bind (A.nextQuery mem) fun step ↦ ?_
        cases step with
        | inl b => exact (IsFreshOracleProg.const (PMF.pure b)).mono (Finset.empty_subset _)
        | inr qm =>
            rcases qm with ⟨ρ, m, mem'⟩
            have hturn := (isFreshOracleProg_bamOracleTranscript bam hp tok chan toIdx toPerm
              toRand pad isEOS turnBudget (ν' 0) m ρ turnBudget [] (initBAMTracker M bam)
              (by simp)).map (ν' 0, ·)
            simp only [List.length_nil] at hturn
            exact (hturn.bind hdisj fun obs ↦ IsFreshOracleProg.const_bind (A.observe mem' obs)
              (ih (Fin.tail ν') (hν'.comp (Fin.succ_injective q)))).mono hsub
  exact (IsFreshOracleProg.const_bind A.init (hloop A.numQueries ν hν)).avg_eq

/-- **Per-Token Hybrid Bound for Idealized Fresh BAM Turns** (`Arxiv.tex:946-983`,
equations (21)–(24)): under `HasOTMarginalDeviation chan PK η`, a `b`-token `bamFreshTurn` differs
from `cleanTranscript` against any distinguisher `D : List X → PMF Bool` by at most `b * η`. -/
theorem abs_bamFreshTurn_sub_cleanTranscript_le {Prompt X DistIdx M : Type*}
    [Fintype X] [Fintype M] [LinearOrder M] [Nonempty M] {V : ℕ}
    (bam : BAMProtocol) (hp : 0 < bam.p) (tok : X ≃ Fin V)
    {chan : LLMChannel Prompt X DistIdx (BAMCodeSym bam.p) (OTKey X bam.r)}
    {PK : PMF (OTKey X bam.r)} (PR : PMF ℝ) {η : ℝ} (hdev : HasOTMarginalDeviation chan PK η)
    (isEOS : X → Bool) (b : ℕ) (m : M) (ρ : Prompt) (history : List X) (tr : BAMTracker M)
    (D : List X → PMF Bool) :
    |(((bamFreshTurn bam hp tok chan PK PR isEOS m ρ b history tr).bind D) true).toReal -
      (((cleanTranscript chan isEOS b ρ history).bind D) true).toReal| ≤ (b : ℝ) * η := by
  have hη : 0 ≤ η := ((hasOTMarginalDeviation_iff chan PK η).mp hdev).1
  induction b generalizing history tr D with
  | zero => simp
  | succ b ih =>
      let tailClean : X → PMF Bool := fun x ↦
        (if isEOS x then PMF.pure [x]
         else (cleanTranscript chan isEOS b ρ (history ++ [x])).map (x :: ·)).bind D
      let mid : PMF Bool := PR.bind fun R_t ↦ PK.bind fun k_t ↦
        (stegoNextToken chan (bamSelectSymbol bam hp tr m R_t) k_t ρ history).bind tailClean
      have hrew₁ : (bamFreshTurn bam hp tok chan PK PR isEOS m ρ (b + 1) history tr).bind D =
          PR.bind fun R_t ↦ PK.bind fun k_t ↦
            (stegoNextToken chan (bamSelectSymbol bam hp tr m R_t) k_t ρ history).bind fun x ↦
              (if isEOS x then PMF.pure [x]
               else (bamFreshTurn bam hp tok chan PK PR isEOS m ρ b (history ++ [x])
                 (stepBAMTracker bam hp tok k_t R_t x tr)).map (x :: ·)).bind D := by
        rw [bamFreshTurn_succ, prod_bind_eq, PMF.bind_comm PK PR]; simp only [PMF.bind_bind]
      have hhop₁ :
          |(((bamFreshTurn bam hp tok chan PK PR isEOS m ρ (b + 1) history tr).bind D)
              true).toReal - (mid true).toReal| ≤ (b : ℝ) * η := by
        rw [hrew₁]
        refine abs_pmf_bind_true_sub_le PR _ _ fun R_t ↦
          abs_pmf_bind_true_sub_le PK _ _ fun k_t ↦
            abs_pmf_bind_true_sub_le _ _ _ fun x ↦ ?_
        dsimp only [tailClean]; split_ifs with heos
        · simp only [sub_self, abs_zero]; exact mul_nonneg (Nat.cast_nonneg b) hη
        · simp only [PMF.bind_map]
          exact ih (history ++ [x]) (stepBAMTracker bam hp tok k_t R_t x tr) (D ∘ (x :: ·))
      have hhop₂ : |(mid true).toReal -
          (((cleanTranscript chan isEOS (b + 1) ρ history).bind D) true).toReal| ≤ η := by
        rw [cleanTranscript_succ, PMF.bind_bind,
          ← PMF.bind_const PR ((cleanNextToken chan ρ history).bind tailClean)]
        refine abs_pmf_bind_true_sub_le PR _ _ fun _ ↦ ?_
        rw [← PMF.bind_bind PK]
        exact (Computability.distinguishing_advantage_le_statisticalDistance _ _ tailClean
          true).trans (statisticalDistance_stegoNextToken_le_of_hasOTMarginalDeviation hdev _ _ _)
      have htri := abs_sub_le
        (((bamFreshTurn bam hp tok chan PK PR isEOS m ρ (b + 1) history tr).bind D) true).toReal
        (mid true).toReal (((cleanTranscript chan isEOS (b + 1) ρ history).bind D) true).toReal
      push_cast; linarith

/-- **Random-Function vs. Clean Coupling / Hybrid Bound** (equation (25), `Arxiv.tex:985`):
for any `Q`-query adaptive adversary `A` and per-turn token cap `turnBudget`, replacing a uniform
random function in BAM by clean covertext generation changes acceptance probability by at most
`collisionProbUniform Nonce Q + (Q * turnBudget) * η`. -/
theorem bamRF_sub_bamClean_le {Prompt X DistIdx Nonce B₁ B₂ B₃ M Mem : Type*}
    [Fintype Nonce] [DecidableEq Nonce] [Nonempty Nonce] [Fintype X] [DecidableEq X]
    [Fintype B₁] [Nonempty B₁] [Fintype B₂] [Nonempty B₂] [Fintype B₃] [Nonempty B₃]
    [Fintype M] [LinearOrder M] [Nonempty M] {V : ℕ}
    (bam : BAMProtocol) (hp : 0 < bam.p) (tok : X ≃ Fin V)
    {chan : LLMChannel Prompt X DistIdx (BAMCodeSym bam.p) (OTKey X bam.r)}
    (toIdx : B₁ → Fin bam.r) (toPerm : B₂ → Equiv.Perm X) (toRand : B₃ → ℝ)
    (pad : X) (isEOS : X → Bool) (turnBudget : ℕ) {η : ℝ}
    (hdev : HasOTMarginalDeviation chan
      (((PMF.uniformFintype B₁).map toIdx).prod ((PMF.uniformFintype B₂).map toPerm)) η)
    (A : APIAdversary Prompt M (Nonce × List X) Mem) :
    |(bamRFNonceExperiment bam hp tok chan toIdx toPerm toRand pad isEOS turnBudget A
        true).toReal -
      (bamCleanNonceExperiment chan isEOS turnBudget A true).toReal| ≤
      Computability.collisionProbUniform Nonce A.numQueries +
        ((A.numQueries * turnBudget : ℕ) : ℝ) * η := by
  classical
  have hη : 0 ≤ η := ((hasOTMarginalDeviation_iff _ _ η).mp hdev).1
  let Dom := BAMPRFDomain Nonce X bam.h turnBudget
  let Digest := BAMDigest B₁ B₂ B₃
  let PK := ((PMF.uniformFintype B₁).map toIdx).prod ((PMF.uniformFintype B₂).map toPerm)
  let PR := (PMF.uniformFintype B₃).map toRand
  let bamAt : (Dom → Digest) → Nonce → Prompt → M → PMF (Nonce × List X) := fun R ν₀ ρ m ↦
    (bamOracleTranscript bam hp tok chan toIdx toPerm toRand pad isEOS turnBudget R ν₀ m ρ
      turnBudget [] (initBAMTracker M bam)).map (ν₀, ·)
  let freshAt : Nonce → Prompt → M → PMF (Nonce × List X) := fun ν₀ ρ m ↦
    (bamFreshTurn bam hp tok chan PK PR isEOS m ρ turnBudget [] (initBAMTracker M bam)).map (ν₀, ·)
  let cleanAt : Nonce → Prompt → M → PMF (Nonce × List X) := fun ν₀ ρ _ ↦
    (cleanTranscript chan isEOS turnBudget ρ []).map (ν₀, ·)
  let unifV := PMF.uniformFintype (Fin A.numQueries → Nonce)
  let K₁ : (Fin A.numQueries → Nonce) → PMF Bool := fun ν ↦
    (PMF.uniformFintype (Dom → Digest)).bind fun R ↦ runPreSampledAdversary A (bamAt R) ν
  let K₂ : (Fin A.numQueries → Nonce) → PMF Bool := runPreSampledAdversary A cleanAt
  have hrf : bamRFNonceExperiment bam hp tok chan toIdx toPerm toRand pad isEOS turnBudget A =
      unifV.bind K₁ := by
    rw [bamRFNonceExperiment_def]
    have hor : ∀ R : Dom → Digest,
        bamNonceOracle bam hp tok chan toIdx toPerm toRand pad isEOS turnBudget R =
          fun ρ m ↦ (PMF.uniformFintype Nonce).bind fun ν₀ ↦ bamAt R ν₀ ρ m := fun _ ↦ rfl
    simp_rw [hor, runAPIAdversary_eq_bind_preSampled]
    exact PMF.bind_comm (PMF.uniformFintype (Dom → Digest)) unifV _
  have hcl : bamCleanNonceExperiment chan isEOS turnBudget A = unifV.bind K₂ := by
    rw [bamCleanNonceExperiment_def]; exact runAPIAdversary_eq_bind_preSampled A cleanAt
  have hfin_bind : ∀ K : (Fin A.numQueries → Nonce) → PMF Bool, ((unifV.bind K) true).toReal =
      ∑ ν : Fin A.numQueries → Nonce, (unifV ν).toReal * (K ν true).toReal := fun K ↦ by
    rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum fun ν _ ↦
      ENNReal.mul_ne_top (unifV.apply_ne_top ν) ((K ν).apply_ne_top true)]
    exact Finset.sum_congr rfl fun ν _ ↦ ENNReal.toReal_mul
  rw [hrf, hcl, hfin_bind K₁, hfin_bind K₂, ← Finset.sum_sub_distrib]
  have hpt : ∀ ν : Fin A.numQueries → Nonce,
      |(unifV ν).toReal * (K₁ ν true).toReal - (unifV ν).toReal * (K₂ ν true).toReal| ≤
        (unifV ν).toReal * ((if ¬ Function.Injective ν then (1 : ℝ) else 0) +
          ((A.numQueries * turnBudget : ℕ) : ℝ) * η) := fun ν ↦ by
    rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    by_cases hν : Function.Injective ν
    · simp only [hν, not_true_eq_false, ↓reduceIte, zero_add]
      rw [show K₁ ν = runPreSampledAdversary A freshAt ν from
        runPreSampled_bamRF_eq_fresh_of_injective bam hp tok chan toIdx toPerm toRand pad
          isEOS turnBudget A hν]
      have hq := abs_runPreSampledAdversary_sub_le A freshAt cleanAt
        (mul_nonneg (Nat.cast_nonneg turnBudget) hη) (fun ν₀ ρ m D ↦ ?_) ν
      · simpa [Nat.cast_mul, mul_assoc] using hq
      · dsimp only [freshAt, cleanAt]; rw [PMF.bind_map, PMF.bind_map]
        exact abs_bamFreshTurn_sub_cleanTranscript_le bam hp tok PR hdev isEOS
          turnBudget m ρ [] (initBAMTracker M bam) (D ∘ (ν₀, ·))
    · simp only [hν, not_false_eq_true, ↓reduceIte]
      have h1 := abs_pmf_true_sub_le_one (K₁ ν) (K₂ ν)
      have hnn := mul_nonneg (Nat.cast_nonneg (A.numQueries * turnBudget)) hη
      linarith
  have hcol : (∑ ν : Fin A.numQueries → Nonce,
      (unifV ν).toReal * (if ¬ Function.Injective ν then (1 : ℝ) else 0)) =
        Computability.collisionProbUniform Nonce A.numQueries := by
    rw [Computability.collisionProbUniform_eq_pmf_map_toReal, PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum fun ν _ ↦ by split_ifs <;> simp]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    dsimp only [unifV]; by_cases hν : ¬ Function.Injective ν <;> simp [hν]
  have hsum_unif : (∑ ν : Fin A.numQueries → Nonce, (unifV ν).toReal) = 1 := by
    rw [← tsum_fintype (L := SummationFilter.unconditional _)]
    exact (hasSum_pmf_toReal unifV).tsum_eq
  calc |∑ ν, ((unifV ν).toReal * (K₁ ν true).toReal - (unifV ν).toReal * (K₂ ν true).toReal)|
      ≤ ∑ ν, |(unifV ν).toReal * (K₁ ν true).toReal - (unifV ν).toReal * (K₂ ν true).toReal| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ ν, (unifV ν).toReal * ((if ¬ Function.Injective ν then (1 : ℝ) else 0) +
          ((A.numQueries * turnBudget : ℕ) : ℝ) * η) := Finset.sum_le_sum fun ν _ ↦ hpt ν
    _ = (∑ ν, (unifV ν).toReal * (if ¬ Function.Injective ν then (1 : ℝ) else 0)) +
          (∑ ν, (unifV ν).toReal) * (((A.numQueries * turnBudget : ℕ) : ℝ) * η) := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    _ = Computability.collisionProbUniform Nonce A.numQueries +
          ((A.numQueries * turnBudget : ℕ) : ℝ) * η := by rw [hcol, hsum_unif, one_mul]

end CouplingHybrid

/-! ### 4. Theorem 1 (`bam_security_reduction`) & Asymptotic Security Corollaries -/

section FixedSecurityParam

variable {Prompt X DistIdx Seed Nonce B₁ B₂ B₃ M Mem : Type*}
  [Fintype Seed] [Nonempty Seed] [Fintype X]
  [Fintype B₁] [Nonempty B₁] [Fintype B₂] [Nonempty B₂] [Fintype B₃] [Nonempty B₃]
  [Fintype M] [LinearOrder M] [Nonempty M] {V lam : ℕ}

/-- **BAM Cryptographic Security Reduction over Arbitrary Finite Nonce Spaces** (equations
(26)–(28), `Arxiv.tex:987-1002`). -/
theorem bam_security_reduction_general [Fintype Nonce] [Nonempty Nonce]
    (bam : BAMProtocol) (hp : 0 < bam.p) (tok : X ≃ Fin V)
    {chan : LLMChannel Prompt X DistIdx (BAMCodeSym bam.p) (OTKey X bam.r)}
    (toIdx : B₁ → Fin bam.r) (toPerm : B₂ → Equiv.Perm X) (toRand : B₃ → ℝ)
    (pad : X) (isEOS : X → Bool) (turnBudget : ℕ) {η : ℝ}
    (hdev : HasOTMarginalDeviation chan
      (((PMF.uniformFintype B₁).map toIdx).prod ((PMF.uniformFintype B₂).map toPerm)) η)
    (F : Seed → BAMPRFDomain Nonce X bam.h turnBudget → BAMDigest B₁ B₂ B₃)
    (A : APIAdversary Prompt M (Nonce × List X) Mem) :
    bamNonceDistinguishingAdvantage bam hp tok chan toIdx toPerm toRand pad isEOS turnBudget F A ≤
      Computability.prfAdvantage F
        (bamPRFDistinguisher bam hp tok chan toIdx toPerm toRand pad isEOS turnBudget A) +
      ((A.numQueries : ℝ) * ((A.numQueries : ℝ) - 1)) / (2 * (Fintype.card Nonce : ℝ)) +
      (A.numQueries : ℝ) * (turnBudget : ℝ) * η := by
  classical
  rw [bamNonceDistinguishingAdvantage_def]
  have htri := abs_sub_le
    (bamRealNonceExperiment bam hp tok chan toIdx toPerm toRand pad isEOS turnBudget F A
      true).toReal
    (bamRFNonceExperiment bam hp tok chan toIdx toPerm toRand pad isEOS turnBudget A true).toReal
    (bamCleanNonceExperiment chan isEOS turnBudget A true).toReal
  have hprf := bamReal_sub_bamRF_eq_prfAdvantage bam hp tok chan toIdx toPerm toRand pad
    isEOS turnBudget F A
  have hrf := bamRF_sub_bamClean_le bam hp tok toIdx toPerm toRand pad isEOS turnBudget hdev A
  have hcol := Computability.collisionProbUniform_le Nonce A.numQueries
  push_cast at hrf; linarith

/-- **Theorem 1: Cryptographic Security Reduction for BAM** (`\label{crypto proof}`, equation (14)
`\label{reduction}`, `Arxiv.tex:543-555, 999-1002`): with `λ`-bit session nonces
`Fin lam → Bool`, per-token marginal deviation `η`, per-turn token cap `turnBudget`, and `Q =
A.numQueries` adaptive queries,
`Adv_A^BAM(λ) ≤ Adv_B^PRF(λ) + Q(Q - 1) / 2^(λ + 1) + Q * turnBudget * η`. -/
theorem bam_security_reduction (bam : BAMProtocol) (hp : 0 < bam.p) (tok : X ≃ Fin V)
    {chan : LLMChannel Prompt X DistIdx (BAMCodeSym bam.p) (OTKey X bam.r)}
    (toIdx : B₁ → Fin bam.r) (toPerm : B₂ → Equiv.Perm X) (toRand : B₃ → ℝ)
    (pad : X) (isEOS : X → Bool) (turnBudget : ℕ) {η : ℝ}
    (hdev : HasOTMarginalDeviation chan
      (((PMF.uniformFintype B₁).map toIdx).prod ((PMF.uniformFintype B₂).map toPerm)) η)
    (F : Seed → BAMPRFDomain (Fin lam → Bool) X bam.h turnBudget → BAMDigest B₁ B₂ B₃)
    (A : APIAdversary Prompt M ((Fin lam → Bool) × List X) Mem) :
    bamNonceDistinguishingAdvantage bam hp tok chan toIdx toPerm toRand pad isEOS turnBudget F A ≤
      Computability.prfAdvantage F
        (bamPRFDistinguisher bam hp tok chan toIdx toPerm toRand pad isEOS turnBudget A) +
      ((A.numQueries : ℝ) * ((A.numQueries : ℝ) - 1)) / (2 : ℝ) ^ (lam + 1) +
      (A.numQueries : ℝ) * (turnBudget : ℝ) * η := by
  classical
  rw [bamNonceDistinguishingAdvantage_def]
  have htri := abs_sub_le
    (bamRealNonceExperiment bam hp tok chan toIdx toPerm toRand pad isEOS turnBudget F A
      true).toReal
    (bamRFNonceExperiment bam hp tok chan toIdx toPerm toRand pad isEOS turnBudget A true).toReal
    (bamCleanNonceExperiment chan isEOS turnBudget A true).toReal
  have hprf := bamReal_sub_bamRF_eq_prfAdvantage bam hp tok chan toIdx toPerm toRand pad
    isEOS turnBudget F A
  have hrf := bamRF_sub_bamClean_le bam hp tok toIdx toPerm toRand pad isEOS turnBudget hdev A
  have hcol := Computability.collisionProbUniform_bitstring_le lam A.numQueries
  push_cast at hrf; linarith

/-- Existential statement of Theorem 1 (`Arxiv.tex:546-552`): for every adaptive adversary `A`,
there exists an explicit PRF distinguisher `B` satisfying equation (14). -/
theorem exists_prfDistinguisher_bam (bam : BAMProtocol) (hp : 0 < bam.p) (tok : X ≃ Fin V)
    {chan : LLMChannel Prompt X DistIdx (BAMCodeSym bam.p) (OTKey X bam.r)}
    (toIdx : B₁ → Fin bam.r) (toPerm : B₂ → Equiv.Perm X) (toRand : B₃ → ℝ)
    (pad : X) (isEOS : X → Bool) (turnBudget : ℕ) {η : ℝ}
    (hdev : HasOTMarginalDeviation chan
      (((PMF.uniformFintype B₁).map toIdx).prod ((PMF.uniformFintype B₂).map toPerm)) η)
    (F : Seed → BAMPRFDomain (Fin lam → Bool) X bam.h turnBudget → BAMDigest B₁ B₂ B₃)
    (A : APIAdversary Prompt M ((Fin lam → Bool) × List X) Mem) :
    ∃ B : (BAMPRFDomain (Fin lam → Bool) X bam.h turnBudget → BAMDigest B₁ B₂ B₃) → PMF Bool,
      bamNonceDistinguishingAdvantage bam hp tok chan toIdx toPerm toRand pad isEOS
        turnBudget F A ≤
        Computability.prfAdvantage F B +
        ((A.numQueries : ℝ) * ((A.numQueries : ℝ) - 1)) / (2 : ℝ) ^ (lam + 1) +
        (A.numQueries : ℝ) * (turnBudget : ℝ) * η :=
  ⟨bamPRFDistinguisher bam hp tok chan toIdx toPerm toRand pad isEOS turnBudget A,
    bam_security_reduction bam hp tok toIdx toPerm toRand pad isEOS turnBudget hdev F A⟩

/-- **Theorem 1 for `bamBlackBoxStegoScheme`**: `stegoDistinguishingAdvantage` of any
nonce-visible adaptive adversary `A` against `bamBlackBoxStegoScheme` (with
`cleanMeta := PMF.uniformFintype (Fin lam → Bool)`) obeys the exact bound of Theorem 1. -/
theorem stegoDistinguishingAdvantage_bamBlackBoxStegoScheme_le
    (bam : BAMProtocol) [NeZero bam.r] (hp : 0 < bam.p) (tok : X ≃ Fin V)
    {chan : LLMChannel Prompt X DistIdx (BAMCodeSym bam.p) (OTKey X bam.r)}
    (toIdx : B₁ → Fin bam.r) (toPerm : B₂ → Equiv.Perm X) (toRand : B₃ → ℝ)
    (pad : X) (isEOS : X → Bool) (turnBudget : ℕ) {η : ℝ}
    (hdev : HasOTMarginalDeviation chan
      (((PMF.uniformFintype B₁).map toIdx).prod ((PMF.uniformFintype B₂).map toPerm)) η)
    (F : Seed → BAMPRFDomain (Fin lam → Bool) X bam.h turnBudget → BAMDigest B₁ B₂ B₃)
    (A : APIAdversary Prompt M ((Fin lam → Bool) × List X) Mem) :
    stegoDistinguishingAdvantage
      (bamBlackBoxStegoScheme Prompt DistIdx M bam hp tok toIdx toPerm toRand pad isEOS
        turnBudget F) chan isEOS turnBudget (PMF.uniformFintype (Fin lam → Bool)) A ≤
      Computability.prfAdvantage F
        (bamPRFDistinguisher bam hp tok chan toIdx toPerm toRand pad isEOS turnBudget A) +
      ((A.numQueries : ℝ) * ((A.numQueries : ℝ) - 1)) / (2 : ℝ) ^ (lam + 1) +
      (A.numQueries : ℝ) * (turnBudget : ℝ) * η := by
  rw [stegoDistinguishingAdvantage_eq_bamNonceDistinguishingAdvantage]
  exact bam_security_reduction bam hp tok toIdx toPerm toRand pad isEOS turnBudget hdev F A

/-- **Transcript-Only Theorem 1 Corollary**: `stegoDistinguishingAdvantage` of any
transcript-only adversary `A₀` lifted via `liftTranscriptAdversary (Fin lam → Bool) A₀` against
`bamBlackBoxStegoScheme` obeys the exact bound of Theorem 1. -/
theorem stegoDistinguishingAdvantage_bamBlackBoxStegoScheme_liftTranscript_le
    (bam : BAMProtocol) [NeZero bam.r] (hp : 0 < bam.p) (tok : X ≃ Fin V)
    {chan : LLMChannel Prompt X DistIdx (BAMCodeSym bam.p) (OTKey X bam.r)}
    (toIdx : B₁ → Fin bam.r) (toPerm : B₂ → Equiv.Perm X) (toRand : B₃ → ℝ)
    (pad : X) (isEOS : X → Bool) (turnBudget : ℕ) {η : ℝ}
    (hdev : HasOTMarginalDeviation chan
      (((PMF.uniformFintype B₁).map toIdx).prod ((PMF.uniformFintype B₂).map toPerm)) η)
    (F : Seed → BAMPRFDomain (Fin lam → Bool) X bam.h turnBudget → BAMDigest B₁ B₂ B₃)
    (A₀ : APIAdversary Prompt M (List X) Mem) :
    stegoDistinguishingAdvantage
      (bamBlackBoxStegoScheme Prompt DistIdx M bam hp tok toIdx toPerm toRand pad isEOS
        turnBudget F) chan isEOS turnBudget (PMF.uniformFintype (Fin lam → Bool))
      (liftTranscriptAdversary (Fin lam → Bool) A₀) ≤
      Computability.prfAdvantage F
        (bamPRFDistinguisher bam hp tok chan toIdx toPerm toRand pad isEOS turnBudget
          (liftTranscriptAdversary (Fin lam → Bool) A₀)) +
      ((A₀.numQueries : ℝ) * ((A₀.numQueries : ℝ) - 1)) / (2 : ℝ) ^ (lam + 1) +
      (A₀.numQueries : ℝ) * (turnBudget : ℝ) * η := by
  simpa using stegoDistinguishingAdvantage_bamBlackBoxStegoScheme_le bam hp tok toIdx toPerm
    toRand pad isEOS turnBudget hdev F (liftTranscriptAdversary (Fin lam → Bool) A₀)

/-- **Exact-OT Specialization (`η = 0`)** (`Arxiv.tex:562, 1003`): on `otTwoPhaseLLMChannel` under
uniform key-index extraction `(PMF.uniformFintype B₁).map toIdx = PMF.uniformFintype (Fin bam.r)`,
per-token marginal deviation vanishes unconditionally (`η = 0`). -/
theorem bam_security_reduction_otTwoPhaseLLMChannel
    (bam : BAMProtocol) [NeZero bam.r] (hp : 0 < bam.p) (tok : X ≃ Fin V)
    (induceDist : Prompt → List X → PMF (PMF X)) {toIdx : B₁ → Fin bam.r}
    (htoIdx : (PMF.uniformFintype B₁).map toIdx = PMF.uniformFintype (Fin bam.r))
    (toPerm : B₂ → Equiv.Perm X) (toRand : B₃ → ℝ)
    (pad : X) (isEOS : X → Bool) (turnBudget : ℕ)
    (F : Seed → BAMPRFDomain (Fin lam → Bool) X bam.h turnBudget → BAMDigest B₁ B₂ B₃)
    (A : APIAdversary Prompt M ((Fin lam → Bool) × List X) Mem) :
    bamNonceDistinguishingAdvantage bam hp tok
      (otTwoPhaseLLMChannel bam.p bam.r bam.ϕ tok induceDist)
      toIdx toPerm toRand pad isEOS turnBudget F A ≤
      Computability.prfAdvantage F
        (bamPRFDistinguisher bam hp tok (otTwoPhaseLLMChannel bam.p bam.r bam.ϕ tok induceDist)
          toIdx toPerm toRand pad isEOS turnBudget A) +
      ((A.numQueries : ℝ) * ((A.numQueries : ℝ) - 1)) / (2 : ℝ) ^ (lam + 1) := by
  have hdev : HasOTMarginalDeviation (otTwoPhaseLLMChannel bam.p bam.r bam.ϕ tok induceDist)
      (((PMF.uniformFintype B₁).map toIdx).prod ((PMF.uniformFintype B₂).map toPerm)) 0 := by
    rw [htoIdx]
    exact hasOTMarginalDeviation_zero_otTwoPhaseLLMChannel_prod bam.p bam.r bam.ϕ tok induceDist _
  have hred := bam_security_reduction bam hp tok toIdx toPerm toRand pad isEOS turnBudget hdev F A
  linarith

end FixedSecurityParam

end Papers.arxiv_2609_24994

end
