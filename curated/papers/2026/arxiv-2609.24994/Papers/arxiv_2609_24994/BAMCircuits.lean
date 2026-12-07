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

public import Papers.arxiv_2609_24994.AdversaryCompilation
public import Papers.arxiv_2609_24994.Defs
public import Papers.arxiv_2609_24994.Protocol
public import Papers.arxiv_2609_24994.Security

import PaperLib.Computability.Circuit.Defs.Combinators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Token-by-Token BAM Oracle-Circuit Constructions

This module defines the trace-indexed BAM tracker (`bamTrackerOfTrace`), the token-by-token
De Morgan circuit realization interface (`IsRealizedByBAMTokenCircuits`, `IsPolyTimeBAMChannel`),
uniform nonce codec realizability (`IsPolyTimeNonceCodec`), and the explicit adaptive
`OracleCircuit` simulator `bamNonceSimCirc` together with its gate, query, coin-count, and pure
circuit-evaluation identities supporting `BAMCompilation` and Section 5 of Sidong Guo, Sajani
Vithana, Atefeh Gilani, Lalitha Sankar, Oliver Kosut, and Flavio P. Calmon, *"Feedback Coding
Enables Inference-Time Covert Agentic Communication"* (`arXiv:2609.24994v1`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
with zero external `megatheorem` dependencies.

## Main declarations

- **Trace-indexed BAM tracker and token-circuit interface**:
  `bamTrackerOfTrace`, `IsRealizedByBAMTokenCircuits`, `IsPolyTimeBAMChannel`, and
  `IsPolyTimeNonceCodec` (`isPolyTimeNonceCodec_bits`).
- **BAM oracle simulator circuits and complexity bounds**:
  `BAMStateWire`, `mkBAMState`, `BAMLoopInv`, `bamNonceSimCirc`, `gateCount_bamNonceSimCirc`,
  `queryCount_bamNonceSimCirc`, and `coinCount_bamNonceSimCirc`.
- **Initialization and single-step wire evaluation semantics**:
  `evalPMF_bamInitStateCirc`, `canonicalQueriesAt_bamInitStateCirc`, `eval_bamQueryAtCirc_halted`,
  `eval_bamQueryAtCirc_active`, `eval_bamStepPureCirc_halted`, `eval_bamStepPureCirc_active`,
  `traceUpdate_eq_boundedList_append`, and `eval_bamExtractObsCirc`.
-/

public section

namespace Papers.arxiv_2609_24994

open scoped BigOperators ENNReal NNReal

universe u₁

/-! ### 1. Trace-Indexed BAM Tracker -/

section HelpersAndTrace

private lemma encode_boundedList_fin {X : Type*} (B : ℕ) (c : Computability.BitCodec X)
    (xs : List X) (i : Fin (Computability.BitCodec.boundedList B c).width) :
    (Computability.BitCodec.boundedList B c).encode xs i =
      match xs[i.1 / (1 + c.width)]? with
      | none => false
      | some x =>
          if _ : i.1 % (1 + c.width) = 0 then true
          else c.encode x ⟨i.1 % (1 + c.width) - 1, by
            have := Nat.mod_lt i.1 (by omega : 0 < 1 + c.width); omega⟩ := by
  rfl

/-- Reconstructs the `BAMTracker M` state after observing the `(token, digest)` trace `trace`. -/
noncomputable def bamTrackerOfTrace {X B₁ B₂ B₃ M : Type*}
    [Fintype M] [LinearOrder M] [Nonempty M] {V : ℕ}
    (bam : BAMProtocol) (hp : 0 < bam.p) (tok : X ≃ Fin V)
    (toIdx : B₁ → Fin bam.r) (toPerm : B₂ → Equiv.Perm X) (toRand : B₃ → ℝ)
    (trace : List (X × BAMDigest B₁ B₂ B₃)) : BAMTracker M :=
  trace.foldl (fun tr xd ↦
    let kr := expandDigest toIdx toPerm toRand xd.2
    stepBAMTracker bam hp tok kr.1 kr.2 xd.1 tr) (initBAMTracker M bam)

@[simp]
theorem bamTrackerOfTrace_nil {X B₁ B₂ B₃ M : Type*}
    [Fintype M] [LinearOrder M] [Nonempty M] {V : ℕ}
    (bam : BAMProtocol) (hp : 0 < bam.p) (tok : X ≃ Fin V)
    (toIdx : B₁ → Fin bam.r) (toPerm : B₂ → Equiv.Perm X) (toRand : B₃ → ℝ) :
    bamTrackerOfTrace (M := M) bam hp tok toIdx toPerm toRand [] = initBAMTracker M bam := by rfl

@[simp]
theorem bamTrackerOfTrace_append_singleton {X B₁ B₂ B₃ M : Type*}
    [Fintype M] [LinearOrder M] [Nonempty M] {V : ℕ}
    (bam : BAMProtocol) (hp : 0 < bam.p) (tok : X ≃ Fin V)
    (toIdx : B₁ → Fin bam.r) (toPerm : B₂ → Equiv.Perm X) (toRand : B₃ → ℝ)
    (trace : List (X × BAMDigest B₁ B₂ B₃)) (x : X) (d : BAMDigest B₁ B₂ B₃) :
    bamTrackerOfTrace (M := M) bam hp tok toIdx toPerm toRand (trace ++ [(x, d)]) =
      let kr := expandDigest toIdx toPerm toRand d
      stepBAMTracker bam hp tok kr.1 kr.2 x
        (bamTrackerOfTrace bam hp tok toIdx toPerm toRand trace) := by
  rw [bamTrackerOfTrace, List.foldl_append]
  rfl

end HelpersAndTrace

/-! ### 2. Token-by-Token BAM Circuits and Polynomial-Time Channels & Nonces -/

section TokenCircuitInterfaces

/-- Wire input type for a single-token BAM sampling circuit `stepCirc`. -/
abbrev BAMTokenStepInput (wP wM wDig wTrace stepCoins : ℕ) : Type :=
  ((Fin wP ⊕ Fin wM) ⊕ Fin wDig) ⊕ (Fin wTrace ⊕ Fin stepCoins)

/-- Exact single-token realization of a BAM steganographic channel by Boolean circuits
`(isEOSCirc, stepCirc)` over wire codecs `(cPrompt, cMsg, cTok, cB₁, cB₂, cB₃)`. -/
@[expose] def IsRealizedByBAMTokenCircuits {Prompt X DistIdx B₁ B₂ B₃ M : Type*}
    [Fintype M] [LinearOrder M] [Nonempty M] {V : ℕ}
    (bam : BAMProtocol) (hp : 0 < bam.p) (tok : X ≃ Fin V)
    (chan : LLMChannel Prompt X DistIdx (BAMCodeSym bam.p) (OTKey X bam.r))
    (toIdx : B₁ → Fin bam.r) (toPerm : B₂ → Equiv.Perm X) (toRand : B₃ → ℝ)
    (isEOS : X → Bool) (turnBudget : ℕ)
    (cPrompt : Computability.BitCodec Prompt) (cMsg : Computability.BitCodec M)
    (cTok : Computability.BitCodec X)
    (cB₁ : Computability.BitCodec B₁) (cB₂ : Computability.BitCodec B₂)
    (cB₃ : Computability.BitCodec B₃)
    (stepCoins : ℕ)
    (isEOSCirc : BooleanCircuit.MultiCircuit (Fin cTok.width) PUnit.{1})
    (stepCirc : BooleanCircuit.MultiCircuit
      (BAMTokenStepInput cPrompt.width cMsg.width (bamDigestCodec cB₁ cB₂ cB₃).width
        (Computability.BitCodec.boundedList turnBudget
          (cTok.prod (bamDigestCodec cB₁ cB₂ cB₃))).width stepCoins)
      (Fin cTok.width)) : Prop :=
  (∀ x : X, isEOSCirc.eval (cTok.encode x) PUnit.unit = isEOS x) ∧
  (∀ (ρ : Prompt) (m : M) (d : BAMDigest B₁ B₂ B₃)
      (trace : List (X × BAMDigest B₁ B₂ B₃)),
    trace.length < turnBudget →
    let cDig := bamDigestCodec cB₁ cB₂ cB₃
    let cTrace := Computability.BitCodec.boundedList turnBudget (cTok.prod cDig)
    let kr := expandDigest toIdx toPerm toRand d
    let sym := bamSelectSymbol bam hp
      (bamTrackerOfTrace bam hp tok toIdx toPerm toRand trace) m kr.2
    (PMF.uniformFintype (Fin stepCoins → Bool)).map (fun r ↦
      cTok.decode (stepCirc.eval (Sum.elim
        (Sum.elim (Sum.elim (cPrompt.encode ρ) (cMsg.encode m)) (cDig.encode d))
        (Sum.elim (cTrace.encode trace) r)))) =
      stegoNextToken chan sym kr.1 ρ (trace.map Prod.fst)) ∧
  (∀ (ρ : Prompt) (m : M) (d : BAMDigest B₁ B₂ B₃)
      (trace : List (X × BAMDigest B₁ B₂ B₃)) (r : Fin stepCoins → Bool),
    trace.length < turnBudget →
    let cDig := bamDigestCodec cB₁ cB₂ cB₃
    let cTrace := Computability.BitCodec.boundedList turnBudget (cTok.prod cDig)
    let w := stepCirc.eval (Sum.elim
      (Sum.elim (Sum.elim (cPrompt.encode ρ) (cMsg.encode m)) (cDig.encode d))
      (Sum.elim (cTrace.encode trace) r))
    cTok.encode (cTok.decode w) = w)

/-- Definitional unfolding of `IsRealizedByBAMTokenCircuits`. -/
theorem isRealizedByBAMTokenCircuits_def {Prompt X DistIdx B₁ B₂ B₃ M : Type*}
    [Fintype M] [LinearOrder M] [Nonempty M] {V : ℕ}
    (bam : BAMProtocol) (hp : 0 < bam.p) (tok : X ≃ Fin V)
    (chan : LLMChannel Prompt X DistIdx (BAMCodeSym bam.p) (OTKey X bam.r))
    (toIdx : B₁ → Fin bam.r) (toPerm : B₂ → Equiv.Perm X) (toRand : B₃ → ℝ)
    (isEOS : X → Bool) (turnBudget : ℕ)
    (cPrompt : Computability.BitCodec Prompt) (cMsg : Computability.BitCodec M)
    (cTok : Computability.BitCodec X)
    (cB₁ : Computability.BitCodec B₁) (cB₂ : Computability.BitCodec B₂)
    (cB₃ : Computability.BitCodec B₃)
    (stepCoins : ℕ)
    (isEOSCirc : BooleanCircuit.MultiCircuit (Fin cTok.width) PUnit.{1})
    (stepCirc : BooleanCircuit.MultiCircuit
      (BAMTokenStepInput cPrompt.width cMsg.width (bamDigestCodec cB₁ cB₂ cB₃).width
        (Computability.BitCodec.boundedList turnBudget
          (cTok.prod (bamDigestCodec cB₁ cB₂ cB₃))).width stepCoins)
      (Fin cTok.width)) :
    IsRealizedByBAMTokenCircuits bam hp tok chan toIdx toPerm toRand isEOS turnBudget
        cPrompt cMsg cTok cB₁ cB₂ cB₃ stepCoins isEOSCirc stepCirc =
      ((∀ x : X, isEOSCirc.eval (cTok.encode x) PUnit.unit = isEOS x) ∧
      (∀ (ρ : Prompt) (m : M) (d : BAMDigest B₁ B₂ B₃)
          (trace : List (X × BAMDigest B₁ B₂ B₃)),
        trace.length < turnBudget →
        let cDig := bamDigestCodec cB₁ cB₂ cB₃
        let cTrace := Computability.BitCodec.boundedList turnBudget (cTok.prod cDig)
        let kr := expandDigest toIdx toPerm toRand d
        let sym := bamSelectSymbol bam hp
          (bamTrackerOfTrace bam hp tok toIdx toPerm toRand trace) m kr.2
        (PMF.uniformFintype (Fin stepCoins → Bool)).map (fun r ↦
          cTok.decode (stepCirc.eval (Sum.elim
            (Sum.elim (Sum.elim (cPrompt.encode ρ) (cMsg.encode m)) (cDig.encode d))
            (Sum.elim (cTrace.encode trace) r)))) =
          stegoNextToken chan sym kr.1 ρ (trace.map Prod.fst)) ∧
      (∀ (ρ : Prompt) (m : M) (d : BAMDigest B₁ B₂ B₃)
          (trace : List (X × BAMDigest B₁ B₂ B₃)) (r : Fin stepCoins → Bool),
        trace.length < turnBudget →
        let cDig := bamDigestCodec cB₁ cB₂ cB₃
        let cTrace := Computability.BitCodec.boundedList turnBudget (cTok.prod cDig)
        let w := stepCirc.eval (Sum.elim
          (Sum.elim (Sum.elim (cPrompt.encode ρ) (cMsg.encode m)) (cDig.encode d))
          (Sum.elim (cTrace.encode trace) r))
        cTok.encode (cTok.decode w) = w)) := by rfl

/-- Polynomial-time realizability of a BAM protocol and LLM channel family: all wire codecs are
faithful with polynomially bounded widths, `turnBudget` and context length `bam.h` are polynomially
bounded, and token generation + EOS detection admit a polynomial-size De Morgan circuit family. -/
def IsPolyTimeBAMChannel {Prompt X DistIdx B₁ B₂ B₃ M : ℕ → Type*}
    [∀ lam, Fintype (M lam)] [∀ lam, LinearOrder (M lam)] [∀ lam, Nonempty (M lam)]
    {V : ℕ → ℕ} (bam : ℕ → BAMProtocol) (hp : ∀ lam, 0 < (bam lam).p)
    (tok : ∀ lam, X lam ≃ Fin (V lam))
    (chan : ∀ lam, LLMChannel (Prompt lam) (X lam) (DistIdx lam)
      (BAMCodeSym (bam lam).p) (OTKey (X lam) (bam lam).r))
    (toIdx : ∀ lam, B₁ lam → Fin (bam lam).r)
    (toPerm : ∀ lam, B₂ lam → Equiv.Perm (X lam))
    (toRand : ∀ lam, B₃ lam → ℝ)
    (isEOS : ∀ lam, X lam → Bool) (turnBudget : ℕ → ℕ)
    (cPrompt : ∀ lam, Computability.BitCodec (Prompt lam))
    (cMsg : ∀ lam, Computability.BitCodec (M lam))
    (cTok : ∀ lam, Computability.BitCodec (X lam))
    (cB₁ : ∀ lam, Computability.BitCodec (B₁ lam))
    (cB₂ : ∀ lam, Computability.BitCodec (B₂ lam))
    (cB₃ : ∀ lam, Computability.BitCodec (B₃ lam)) : Prop :=
  (∀ lam, (cPrompt lam).IsFaithful) ∧
  Computability.IsPolyBounded (fun lam ↦ (cPrompt lam).width) ∧
  (∀ lam, (cMsg lam).IsFaithful) ∧
  Computability.IsPolyBounded (fun lam ↦ (cMsg lam).width) ∧
  (∀ lam, (cTok lam).IsFaithful) ∧
  Computability.IsPolyBounded (fun lam ↦ (cTok lam).width) ∧
  (∀ lam, (cB₁ lam).IsFaithful) ∧
  Computability.IsPolyBounded (fun lam ↦ (cB₁ lam).width) ∧
  (∀ lam, (cB₂ lam).IsFaithful) ∧
  Computability.IsPolyBounded (fun lam ↦ (cB₂ lam).width) ∧
  (∀ lam, (cB₃ lam).IsFaithful) ∧
  Computability.IsPolyBounded (fun lam ↦ (cB₃ lam).width) ∧
  Computability.IsPolyBounded turnBudget ∧
  Computability.IsPolyBounded (fun lam ↦ (bam lam).h) ∧
  ∃ (stepCoins : ℕ → ℕ)
    (isEOSCirc : ∀ lam, BooleanCircuit.MultiCircuit (Fin (cTok lam).width) PUnit.{1})
    (stepCirc : ∀ lam, BooleanCircuit.MultiCircuit
      (BAMTokenStepInput (cPrompt lam).width (cMsg lam).width
        (bamDigestCodec (cB₁ lam) (cB₂ lam) (cB₃ lam)).width
        (Computability.BitCodec.boundedList (turnBudget lam)
          ((cTok lam).prod (bamDigestCodec (cB₁ lam) (cB₂ lam) (cB₃ lam)))).width
        (stepCoins lam))
      (Fin (cTok lam).width)),
    Computability.IsPolyBounded stepCoins ∧
    Computability.IsPolyBounded (fun lam ↦ (isEOSCirc lam).size) ∧
    Computability.IsPolyBounded (fun lam ↦ (stepCirc lam).size) ∧
    ∀ lam, IsRealizedByBAMTokenCircuits (bam lam) (hp lam) (tok lam) (chan lam)
      (toIdx lam) (toPerm lam) (toRand lam) (isEOS lam) (turnBudget lam)
      (cPrompt lam) (cMsg lam) (cTok lam) (cB₁ lam) (cB₂ lam) (cB₃ lam)
      (stepCoins lam) (isEOSCirc lam) (stepCirc lam)

/-- Definitional unfolding of `IsPolyTimeBAMChannel`. -/
theorem isPolyTimeBAMChannel_def {Prompt X DistIdx B₁ B₂ B₃ M : ℕ → Type*}
    [∀ lam, Fintype (M lam)] [∀ lam, LinearOrder (M lam)] [∀ lam, Nonempty (M lam)]
    {V : ℕ → ℕ} (bam : ℕ → BAMProtocol) (hp : ∀ lam, 0 < (bam lam).p)
    (tok : ∀ lam, X lam ≃ Fin (V lam))
    (chan : ∀ lam, LLMChannel (Prompt lam) (X lam) (DistIdx lam)
      (BAMCodeSym (bam lam).p) (OTKey (X lam) (bam lam).r))
    (toIdx : ∀ lam, B₁ lam → Fin (bam lam).r)
    (toPerm : ∀ lam, B₂ lam → Equiv.Perm (X lam))
    (toRand : ∀ lam, B₃ lam → ℝ)
    (isEOS : ∀ lam, X lam → Bool) (turnBudget : ℕ → ℕ)
    (cPrompt : ∀ lam, Computability.BitCodec (Prompt lam))
    (cMsg : ∀ lam, Computability.BitCodec (M lam))
    (cTok : ∀ lam, Computability.BitCodec (X lam))
    (cB₁ : ∀ lam, Computability.BitCodec (B₁ lam))
    (cB₂ : ∀ lam, Computability.BitCodec (B₂ lam))
    (cB₃ : ∀ lam, Computability.BitCodec (B₃ lam)) :
    IsPolyTimeBAMChannel bam hp tok chan toIdx toPerm toRand isEOS turnBudget
        cPrompt cMsg cTok cB₁ cB₂ cB₃ =
      ((∀ lam, (cPrompt lam).IsFaithful) ∧
      Computability.IsPolyBounded (fun lam ↦ (cPrompt lam).width) ∧
      (∀ lam, (cMsg lam).IsFaithful) ∧
      Computability.IsPolyBounded (fun lam ↦ (cMsg lam).width) ∧
      (∀ lam, (cTok lam).IsFaithful) ∧
      Computability.IsPolyBounded (fun lam ↦ (cTok lam).width) ∧
      (∀ lam, (cB₁ lam).IsFaithful) ∧
      Computability.IsPolyBounded (fun lam ↦ (cB₁ lam).width) ∧
      (∀ lam, (cB₂ lam).IsFaithful) ∧
      Computability.IsPolyBounded (fun lam ↦ (cB₂ lam).width) ∧
      (∀ lam, (cB₃ lam).IsFaithful) ∧
      Computability.IsPolyBounded (fun lam ↦ (cB₃ lam).width) ∧
      Computability.IsPolyBounded turnBudget ∧
      Computability.IsPolyBounded (fun lam ↦ (bam lam).h) ∧
      ∃ (stepCoins : ℕ → ℕ)
        (isEOSCirc : ∀ lam, BooleanCircuit.MultiCircuit (Fin (cTok lam).width) PUnit.{1})
        (stepCirc : ∀ lam, BooleanCircuit.MultiCircuit
          (BAMTokenStepInput (cPrompt lam).width (cMsg lam).width
            (bamDigestCodec (cB₁ lam) (cB₂ lam) (cB₃ lam)).width
            (Computability.BitCodec.boundedList (turnBudget lam)
              ((cTok lam).prod (bamDigestCodec (cB₁ lam) (cB₂ lam) (cB₃ lam)))).width
            (stepCoins lam))
          (Fin (cTok lam).width)),
        Computability.IsPolyBounded stepCoins ∧
        Computability.IsPolyBounded (fun lam ↦ (isEOSCirc lam).size) ∧
        Computability.IsPolyBounded (fun lam ↦ (stepCirc lam).size) ∧
        ∀ lam, IsRealizedByBAMTokenCircuits (bam lam) (hp lam) (tok lam) (chan lam)
          (toIdx lam) (toPerm lam) (toRand lam) (isEOS lam) (turnBudget lam)
          (cPrompt lam) (cMsg lam) (cTok lam) (cB₁ lam) (cB₂ lam) (cB₃ lam)
          (stepCoins lam) (isEOSCirc lam) (stepCirc lam)) := by rfl

/-- Uniform polynomial-time nonce codec and sampler family over `Nonce lam`. -/
def IsPolyTimeNonceCodec {Nonce : ℕ → Type*}
    [∀ lam, Fintype (Nonce lam)] [∀ lam, Nonempty (Nonce lam)]
    (cNonce : ∀ lam, Computability.BitCodec (Nonce lam)) : Prop :=
  (∀ lam, (cNonce lam).IsFaithful) ∧
  Computability.IsPolyBounded (fun lam ↦ (cNonce lam).width) ∧
  ∃ (nonceCoins : ℕ → ℕ)
    (nonceCirc : ∀ lam,
      BooleanCircuit.MultiCircuit (Fin (nonceCoins lam)) (Fin (cNonce lam).width)),
    Computability.IsPolyBounded nonceCoins ∧
    Computability.IsPolyBounded (fun lam ↦ (nonceCirc lam).size) ∧
    ∀ lam,
      ((PMF.uniformFintype (Fin (nonceCoins lam) → Bool)).map
        (fun r ↦ (cNonce lam).decode ((nonceCirc lam).eval r)) = PMF.uniformFintype (Nonce lam)) ∧
      (∀ r, (cNonce lam).encode ((cNonce lam).decode ((nonceCirc lam).eval r)) =
        (nonceCirc lam).eval r)

/-- Definitional unfolding of `IsPolyTimeNonceCodec`. -/
theorem isPolyTimeNonceCodec_def {Nonce : ℕ → Type*}
    [∀ lam, Fintype (Nonce lam)] [∀ lam, Nonempty (Nonce lam)]
    (cNonce : ∀ lam, Computability.BitCodec (Nonce lam)) :
    IsPolyTimeNonceCodec cNonce =
      ((∀ lam, (cNonce lam).IsFaithful) ∧
      Computability.IsPolyBounded (fun lam ↦ (cNonce lam).width) ∧
      ∃ (nonceCoins : ℕ → ℕ)
        (nonceCirc : ∀ lam,
          BooleanCircuit.MultiCircuit (Fin (nonceCoins lam)) (Fin (cNonce lam).width)),
        Computability.IsPolyBounded nonceCoins ∧
        Computability.IsPolyBounded (fun lam ↦ (nonceCirc lam).size) ∧
        ∀ lam,
          ((PMF.uniformFintype (Fin (nonceCoins lam) → Bool)).map
            (fun r ↦ (cNonce lam).decode ((nonceCirc lam).eval r)) =
              PMF.uniformFintype (Nonce lam)) ∧
          (∀ r, (cNonce lam).encode ((cNonce lam).decode ((nonceCirc lam).eval r)) =
            (nonceCirc lam).eval r)) := by rfl

/-- Standard bitstring nonce codec `fun lam ↦ Computability.BitCodec.bits lam` satisfies
`IsPolyTimeNonceCodec` with zero-gate identity sampling. -/
theorem isPolyTimeNonceCodec_bits :
    IsPolyTimeNonceCodec (fun lam ↦ Computability.BitCodec.bits lam) := by
  have hw : Computability.IsPolyBounded (fun lam ↦ (Computability.BitCodec.bits lam).width) :=
    Computability.isPolyBounded_id.mono fun lam ↦ by
      rw [Computability.BitCodec.width_bits]; exact le_rfl
  let nonceCirc : ∀ lam,
      BooleanCircuit.MultiCircuit (Fin lam) (Fin (Computability.BitCodec.bits lam).width) :=
    fun lam ↦ BooleanCircuit.MultiCircuit.relabel (Fin.cast (Computability.BitCodec.width_bits lam))
  refine ⟨fun lam ↦ Computability.BitCodec.isFaithful_bits lam, hw, (fun lam ↦ lam), nonceCirc,
    Computability.isPolyBounded_id, ?_, fun lam ↦ ⟨?_, fun r ↦ ?_⟩⟩
  · exact (Computability.isPolyBounded_const 0).mono fun lam ↦ by
      rw [BooleanCircuit.MultiCircuit.size_relabel]
  · have hid : (fun r ↦ (Computability.BitCodec.bits lam).decode ((nonceCirc lam).eval r)) =
        id := funext fun r ↦ by
      ext j
      change (nonceCirc lam).eval r (Fin.cast (Computability.BitCodec.width_bits lam).symm j) = r j
      rw [BooleanCircuit.MultiCircuit.eval_relabel]
      rfl
    rw [hid]
    exact PMF.map_id _
  · rfl

end TokenCircuitInterfaces

/-! ### 3. BAM Simulator Subcircuits, Counts, and Wire Evaluation -/

section BAMOracleCircuits

/-- Internal wire layout threading `(ρ, m, ν, halted, trace)` across steps of `bamNonceSimCirc`. -/
abbrev BAMStateWire (wP wM wN wTrace : ℕ) : Type :=
  (Fin wP ⊕ Fin wM) ⊕ (Fin wN ⊕ (PUnit.{1} ⊕ Fin wTrace))

/-- Constructs a wire assignment in `BAMStateWire wP wM wN wTrace`. -/
@[expose] def mkBAMState {wP wM wN wTrace : ℕ}
    (vP : Fin wP → Bool) (vM : Fin wM → Bool) (vN : Fin wN → Bool)
    (halted : Bool) (vT : Fin wTrace → Bool) :
    BAMStateWire wP wM wN wTrace → Bool
  | Sum.inl (Sum.inl i) => vP i
  | Sum.inl (Sum.inr j) => vM j
  | Sum.inr (Sum.inl a) => vN a
  | Sum.inr (Sum.inr (Sum.inl ())) => halted
  | Sum.inr (Sum.inr (Sum.inr b)) => vT b

/-- Inductive state invariant preserved across steps `0 ≤ t ≤ turnBudget` of `bamNonceSimCirc`. -/
@[expose] def BAMLoopInv {Prompt Nonce X B₁ B₂ B₃ M : Type*}
    (turnBudget : ℕ) (cPrompt : Computability.BitCodec Prompt) (cMsg : Computability.BitCodec M)
    (cTok : Computability.BitCodec X) (cNonce : Computability.BitCodec Nonce)
    (cDig : Computability.BitCodec (BAMDigest B₁ B₂ B₃)) (t : ℕ)
    (v : BAMStateWire cPrompt.width cMsg.width cNonce.width
      (Computability.BitCodec.boundedList turnBudget (cTok.prod cDig)).width → Bool) : Prop :=
  (∃ ρ : Prompt, (fun i ↦ v (Sum.inl (Sum.inl i))) = cPrompt.encode ρ) ∧
  (∃ m : M, (fun j ↦ v (Sum.inl (Sum.inr j))) = cMsg.encode m) ∧
  (∃ ν : Nonce, (fun a ↦ v (Sum.inr (Sum.inl a))) = cNonce.encode ν) ∧
  (∃ trace : List (X × BAMDigest B₁ B₂ B₃),
    trace.length ≤ t ∧
    (v (Sum.inr (Sum.inr (Sum.inl ()))) = false → trace.length = t) ∧
    (fun b ↦ v (Sum.inr (Sum.inr (Sum.inr b)))) =
      (Computability.BitCodec.boundedList turnBudget (cTok.prod cDig)).encode trace)

/-- Initializer stage sampling `nonceCoins` and initializing `(ρ, m, ν, false, [])`. -/
def bamInitStateCirc {WDom : Type u₁} {WOut : Type} {wP wM wN wTrace : ℕ}
    (nonceCoins : ℕ) (nonceCirc : BooleanCircuit.MultiCircuit (Fin nonceCoins) (Fin wN)) :
    Computability.OracleCircuit WDom WOut (Fin wP ⊕ Fin wM) (BAMStateWire wP wM wN wTrace) :=
  let s1 := Computability.OracleCircuit.coin (WDom := WDom) (WOut := WOut)
    (α := Fin wP ⊕ Fin wM) nonceCoins
  let nonceIn : BooleanCircuit.MultiCircuit ((Fin wP ⊕ Fin wM) ⊕ ULift.{0} (Fin nonceCoins))
      (Fin nonceCoins) :=
    BooleanCircuit.MultiCircuit.relabel (fun k ↦ Sum.inr ⟨k⟩)
  let wrap : BooleanCircuit.MultiCircuit
      (((Fin wP ⊕ Fin wM) ⊕ ULift.{0} (Fin nonceCoins)) ⊕ Fin wN)
      (BAMStateWire wP wM wN wTrace) :=
    BooleanCircuit.MultiCircuit.ofWireMap fun
      | Sum.inl pm => .input (Sum.inl (Sum.inl pm))
      | Sum.inr (Sum.inl a) => .input (Sum.inr a)
      | Sum.inr (Sum.inr (Sum.inl ())) => .const false
      | Sum.inr (Sum.inr (Sum.inr _)) => .const false
  s1.seq (Computability.OracleCircuit.pure
    (((BooleanCircuit.MultiCircuit.id _).pair (nonceIn.comp nonceCirc)).comp wrap))

private lemma gateCount_bamInitStateCirc {WDom : Type u₁} {WOut : Type} {wP wM wN wTrace : ℕ}
    (nonceCoins : ℕ) (nonceCirc : BooleanCircuit.MultiCircuit (Fin nonceCoins) (Fin wN)) :
    (bamInitStateCirc (WDom := WDom) (WOut := WOut) (wP := wP) (wM := wM)
      (wTrace := wTrace) nonceCoins nonceCirc).gateCount = nonceCirc.size := by
  simp [bamInitStateCirc, BooleanCircuit.MultiCircuit.size_ofWireMap]

private lemma queryCount_bamInitStateCirc {WDom : Type u₁} {WOut : Type} {wP wM wN wTrace : ℕ}
    (nonceCoins : ℕ) (nonceCirc : BooleanCircuit.MultiCircuit (Fin nonceCoins) (Fin wN)) :
    (bamInitStateCirc (WDom := WDom) (WOut := WOut) (wP := wP) (wM := wM)
      (wTrace := wTrace) nonceCoins nonceCirc).queryCount = 0 := by
  simp [bamInitStateCirc]

private lemma coinCount_bamInitStateCirc {WDom : Type u₁} {WOut : Type} {wP wM wN wTrace : ℕ}
    (nonceCoins : ℕ) (nonceCirc : BooleanCircuit.MultiCircuit (Fin nonceCoins) (Fin wN)) :
    (bamInitStateCirc (WDom := WDom) (WOut := WOut) (wP := wP) (wM := wM)
      (wTrace := wTrace) nonceCoins nonceCirc).coinCount = nonceCoins := by
  simp [bamInitStateCirc]

/-- `evalPMF` semantics of `bamInitStateCirc` on encoded `(ρ, m)` wires. -/
theorem evalPMF_bamInitStateCirc {WDom : Type u₁} {WOut : Type}
    {Dom Out Prompt Nonce M X B₁ B₂ B₃ : Type*}
    (decDom : (WDom → Bool) → Dom) (encOut : Out → (WOut → Bool)) (O : Dom → Out)
    (turnBudget nonceCoins : ℕ)
    (cPrompt : Computability.BitCodec Prompt) (cMsg : Computability.BitCodec M)
    (cTok : Computability.BitCodec X) (cNonce : Computability.BitCodec Nonce)
    (cDig : Computability.BitCodec (BAMDigest B₁ B₂ B₃))
    (nonceCirc : BooleanCircuit.MultiCircuit (Fin nonceCoins) (Fin cNonce.width))
    (hN_canon : ∀ r, cNonce.encode (cNonce.decode (nonceCirc.eval r)) = nonceCirc.eval r)
    (ρ : Prompt) (m : M) :
    let cTrace := Computability.BitCodec.boundedList turnBudget (cTok.prod cDig)
    (bamInitStateCirc (WDom := WDom) (WOut := WOut) (wP := cPrompt.width) (wM := cMsg.width)
        (wTrace := cTrace.width) nonceCoins nonceCirc).evalPMF
        decDom encOut O (Sum.elim (cPrompt.encode ρ) (cMsg.encode m)) =
      (PMF.uniformFintype (Fin nonceCoins → Bool)).map fun rN ↦
        mkBAMState (cPrompt.encode ρ) (cMsg.encode m)
          (cNonce.encode (cNonce.decode (nonceCirc.eval rN))) false (cTrace.encode []) := by
  dsimp only
  rw [bamInitStateCirc, Computability.OracleCircuit.evalPMF_seq, evalPMF_coin_eq, PMF.bind_map]
  dsimp only [Function.comp_def]
  simp only [Computability.OracleCircuit.evalPMF_pure]
  rw [← PMF.bind_pure_comp]
  congr 1; funext rN; congr 1
  dsimp only [Function.comp_def]
  rw [BooleanCircuit.MultiCircuit.eval_comp, BooleanCircuit.MultiCircuit.eval_pair,
    BooleanCircuit.MultiCircuit.eval_id, BooleanCircuit.MultiCircuit.eval_comp,
    BooleanCircuit.MultiCircuit.eval_relabel]
  have hnc : (Sum.elim (Sum.elim (cPrompt.encode ρ) (cMsg.encode m))
      (fun k : ULift.{0} (Fin nonceCoins) ↦ rN k.down)) ∘
      (fun k : Fin nonceCoins ↦ Sum.inr ⟨k⟩) = rN := by ext k; rfl
  rw [hnc]
  ext x
  rcases x with (i | j) | (a | (⟨⟩ | idx))
  · rw [BooleanCircuit.MultiCircuit.eval_ofWireMap]; rfl
  · rw [BooleanCircuit.MultiCircuit.eval_ofWireMap]; rfl
  · rw [BooleanCircuit.MultiCircuit.eval_ofWireMap]
    simp only [BooleanCircuit.Wire.evalVal_input]
    rw [hN_canon rN]; rfl
  · rw [BooleanCircuit.MultiCircuit.eval_ofWireMap]; rfl
  · rw [BooleanCircuit.MultiCircuit.eval_ofWireMap]
    simp only [BooleanCircuit.Wire.evalVal_const_bool]
    change false = (Computability.BitCodec.boundedList turnBudget (cTok.prod cDig)).encode [] idx
    rw [encode_boundedList_fin]; rfl

/-- `CanonicalQueriesAt` preservation for `bamInitStateCirc`. -/
theorem canonicalQueriesAt_bamInitStateCirc {Dom Prompt Nonce M X B₁ B₂ B₃ : Type*}
    {WDom : Type u₁} {WOut : Type} (decDom : (WDom → Bool) → Dom) (encDom : Dom → (WDom → Bool))
    (WOutValid : (WOut → Bool) → Prop) (turnBudget : ℕ)
    (cPrompt : Computability.BitCodec Prompt) (cMsg : Computability.BitCodec M)
    (cTok : Computability.BitCodec X) (cNonce : Computability.BitCodec Nonce)
    (cDig : Computability.BitCodec (BAMDigest B₁ B₂ B₃))
    (nonceCoins : ℕ)
    (nonceCirc : BooleanCircuit.MultiCircuit (Fin nonceCoins) (Fin cNonce.width))
    (hN_canon : ∀ r, cNonce.encode (cNonce.decode (nonceCirc.eval r)) = nonceCirc.eval r) :
    let cTrace := Computability.BitCodec.boundedList turnBudget (cTok.prod cDig)
    CanonicalQueriesAt decDom encDom WOutValid
      (fun w ↦ ∃ ρ m, w = Sum.elim (cPrompt.encode ρ) (cMsg.encode m))
      (BAMLoopInv turnBudget cPrompt cMsg cTok cNonce cDig 0)
      (bamInitStateCirc (WDom := WDom) (WOut := WOut) (wP := cPrompt.width) (wM := cMsg.width)
        (wTrace := cTrace.width) nonceCoins nonceCirc) := by
  let cTrace := Computability.BitCodec.boundedList turnBudget (cTok.prod cDig)
  dsimp only
  rw [bamInitStateCirc]
  refine CanonicalQueriesAt.seq
    (Mid := fun u ↦ ∃ ρ m, u ∘ Sum.inl = Sum.elim (cPrompt.encode ρ) (cMsg.encode m))
    (CanonicalQueriesAt.coin nonceCoins fun _ _ hpm ↦ hpm)
    (CanonicalQueriesAt.pure _ fun u ⟨ρ, m, hpm⟩ ↦ ?_)
  have hP : (fun i ↦ u (Sum.inl (Sum.inl i))) = cPrompt.encode ρ := by
    ext i; exact congrFun hpm (Sum.inl i)
  have hM : (fun j ↦ u (Sum.inl (Sum.inr j))) = cMsg.encode m := by
    ext j; exact congrFun hpm (Sum.inr j)
  refine ⟨⟨ρ, ?_⟩, ⟨m, ?_⟩, ⟨cNonce.decode (nonceCirc.eval fun k ↦ u (Sum.inr ⟨k⟩)), ?_⟩,
      ⟨[], by simp, fun _ ↦ rfl, ?_⟩⟩
  · ext i; simp only [BooleanCircuit.MultiCircuit.eval_comp, BooleanCircuit.MultiCircuit.eval_pair,
      BooleanCircuit.MultiCircuit.eval_id]
    rw [BooleanCircuit.MultiCircuit.eval_ofWireMap]
    simp only [BooleanCircuit.Wire.evalVal_input]
    exact congrFun hP i
  · ext j; simp only [BooleanCircuit.MultiCircuit.eval_comp, BooleanCircuit.MultiCircuit.eval_pair,
      BooleanCircuit.MultiCircuit.eval_id]
    rw [BooleanCircuit.MultiCircuit.eval_ofWireMap]
    simp only [BooleanCircuit.Wire.evalVal_input]
    exact congrFun hM j
  · ext a; simp only [BooleanCircuit.MultiCircuit.eval_comp, BooleanCircuit.MultiCircuit.eval_pair,
      BooleanCircuit.MultiCircuit.eval_id, BooleanCircuit.MultiCircuit.eval_relabel]
    rw [BooleanCircuit.MultiCircuit.eval_ofWireMap]
    simp only [BooleanCircuit.Wire.evalVal_input]
    rw [hN_canon]; rfl
  · ext b; simp only [BooleanCircuit.MultiCircuit.eval_comp, BooleanCircuit.MultiCircuit.eval_pair,
      BooleanCircuit.MultiCircuit.eval_id]
    rw [BooleanCircuit.MultiCircuit.eval_ofWireMap]
    simp only [BooleanCircuit.Wire.evalVal_const_bool]
    change false = (Computability.BitCodec.boundedList turnBudget (cTok.prod cDig)).encode [] b
    rw [encode_boundedList_fin]; rfl

private lemma encode_bamDomCodec_apply {Nonce X : Type*} (cNonce : Computability.BitCodec Nonce)
    (cTok : Computability.BitCodec X) (h turnBudget : ℕ) [NeZero turnBudget]
    (ν : Nonce) (win : Fin h → X) (t : Fin turnBudget)
    (idx : Fin (bamDomCodec cNonce cTok h turnBudget).width) :
    (bamDomCodec cNonce cTok h turnBudget).encode (ν, win, t) idx =
      if h1 : idx.1 < cNonce.width then cNonce.encode ν ⟨idx.1, h1⟩
      else if h2 : idx.1 - cNonce.width < h * cTok.width then
        let p := finProdFinEquiv.symm ⟨idx.1 - cNonce.width, h2⟩
        cTok.encode (win p.1) p.2
      else decide (idx.1 - cNonce.width - h * cTok.width = t.1) := by
  have hlt : idx.1 < cNonce.width + (h * cTok.width + turnBudget) := by
    simpa only [width_bamDomCodec] using idx.isLt
  let cRest := (piFinCodec h cTok).prod (Computability.BitCodec.fin turnBudget)
  have hcRestW : cRest.width = h * cTok.width + turnBudget := by
    simp only [cRest, Computability.BitCodec.width_prod, width_piFinCodec,
      Computability.BitCodec.width_fin]
  have hlt1 : idx.1 < cNonce.width + cRest.width := by
    rw [hcRestW]; exact hlt
  refine (Computability.BitCodec.encode_prod_apply cNonce cRest (ν, (win, t))
    ⟨idx.1, hlt1⟩).trans ?_
  dsimp only
  by_cases h1 : idx.1 < cNonce.width
  · simp only [h1, ↓reduceDIte]
  · simp only [h1, ↓reduceDIte]
    have hlt2 : idx.1 - cNonce.width <
        (piFinCodec h cTok).width + (Computability.BitCodec.fin turnBudget).width := by
      rw [width_piFinCodec, Computability.BitCodec.width_fin]; omega
    refine (Computability.BitCodec.encode_prod_apply (piFinCodec h cTok)
      (Computability.BitCodec.fin turnBudget) (win, t) ⟨idx.1 - cNonce.width, hlt2⟩).trans ?_
    dsimp only
    by_cases h2 : idx.1 - cNonce.width < h * cTok.width
    · have h2' : idx.1 - cNonce.width < (piFinCodec h cTok).width := by
        simpa [width_piFinCodec] using h2
      simp only [h2, h2', ↓reduceDIte]
      exact encode_piFinCodec_apply h cTok win ⟨idx.1 - cNonce.width, h2⟩
    · have h2' : ¬ idx.1 - cNonce.width < (piFinCodec h cTok).width := by
        simpa [width_piFinCodec] using h2
      simp only [h2, h2', ↓reduceDIte]
      refine (Computability.BitCodec.encode_fin_apply turnBudget t
        ⟨idx.1 - cNonce.width - (piFinCodec h cTok).width, by
          rw [width_piFinCodec]; omega⟩).trans ?_
      simp only [Fin.ext_iff, width_piFinCodec]

private def bamRawQueryWire {X Nonce B₁ B₂ B₃ : Type*} (wP wM : ℕ)
    (cNonce : Computability.BitCodec Nonce) (cTok : Computability.BitCodec X)
    (cDig : Computability.BitCodec (BAMDigest B₁ B₂ B₃))
    (pad : X) (h turnBudget : ℕ) [NeZero turnBudget] (t : Fin turnBudget)
    (idx : Fin (bamDomCodec cNonce cTok h turnBudget).width) :
    BooleanCircuit.Wire (BAMStateWire wP wM cNonce.width
      (Computability.BitCodec.boundedList turnBudget (cTok.prod cDig)).width) 0 :=
  let cTrace := Computability.BitCodec.boundedList turnBudget (cTok.prod cDig)
  let hidx : idx.1 < cNonce.width + (h * cTok.width + turnBudget) := by
    calc idx.1 < (bamDomCodec cNonce cTok h turnBudget).width := idx.isLt
      _ = cNonce.width + (h * cTok.width + turnBudget) := width_bamDomCodec cNonce cTok h turnBudget
  if h1 : idx.1 < cNonce.width then
    .input (Sum.inr (Sum.inl ⟨idx.1, h1⟩))
  else
    let idx₁ := idx.1 - cNonce.width
    if h2 : idx₁ < h * cTok.width then
      let p := finProdFinEquiv.symm ⟨idx₁, h2⟩
      if _ : p.1.1 + t.1 < h then
        .const (cTok.encode pad p.2)
      else
        let slotIdx := p.1.1 + t.1 - h
        let slotW := 1 + (cTok.prod cDig).width
        let traceIdx : ℕ := slotIdx * slotW + (1 + p.2.1)
        have htrace : traceIdx < cTrace.width := by
          have hp1 := p.1.isLt
          have hp2 := p.2.isLt
          have ht := t.isLt
          have hsl : slotIdx < t.1 := by omega
          have hw : cTrace.width = turnBudget * slotW := by simp [cTrace, slotW]
          have hpw : (cTok.prod cDig).width = cTok.width + cDig.width := by simp
          rw [hw]
          calc slotIdx * slotW + (1 + p.2.1)
              < slotIdx * slotW + slotW := by simp only [slotW, hpw]; omega
            _ = (slotIdx + 1) * slotW := by ring
            _ ≤ turnBudget * slotW := Nat.mul_le_mul_right slotW (by omega)
        .input (Sum.inr (Sum.inr (Sum.inr ⟨traceIdx, htrace⟩)))
    else
      .const (decide (idx₁ - h * cTok.width = t.1))

/-- Query-generation subcircuit at token index `t : Fin turnBudget`, muxed on `halted` so halted
steps emit a valid default canonical query codeword. -/
noncomputable def bamQueryAtCirc {X Nonce B₁ B₂ B₃ : Type*} (wP wM : ℕ)
    (cNonce : Computability.BitCodec Nonce) (cTok : Computability.BitCodec X)
    (cDig : Computability.BitCodec (BAMDigest B₁ B₂ B₃))
    (pad : X) (h turnBudget : ℕ) [NeZero turnBudget] (t : Fin turnBudget) :
    BooleanCircuit.MultiCircuit
      (BAMStateWire wP wM cNonce.width
        (Computability.BitCodec.boundedList turnBudget (cTok.prod cDig)).width)
      (Fin (bamDomCodec cNonce cTok h turnBudget).width) :=
  let defDom : Fin (bamDomCodec cNonce cTok h turnBudget).width → Bool :=
    (bamDomCodec cNonce cTok h turnBudget).encode
      (cNonce.defaultVal, (fun _ ↦ pad), ⟨0, NeZero.pos turnBudget⟩)
  BooleanCircuit.MultiCircuit.mux
    (BooleanCircuit.Circuit.var (Sum.inr (Sum.inr (Sum.inl ()))))
    (BooleanCircuit.MultiCircuit.constBool defDom)
    (BooleanCircuit.MultiCircuit.ofWireMap
      (bamRawQueryWire wP wM cNonce cTok cDig pad h turnBudget t))

private lemma size_bamQueryAtCirc {X Nonce B₁ B₂ B₃ : Type*} (wP wM : ℕ)
    (cNonce : Computability.BitCodec Nonce) (cTok : Computability.BitCodec X)
    (cDig : Computability.BitCodec (BAMDigest B₁ B₂ B₃))
    (pad : X) (h turnBudget : ℕ) [NeZero turnBudget] (t : Fin turnBudget) :
    (bamQueryAtCirc wP wM cNonce cTok cDig pad h turnBudget t).size =
      4 * (bamDomCodec cNonce cTok h turnBudget).width := by
  simp only [bamQueryAtCirc, BooleanCircuit.MultiCircuit.size_mux, BooleanCircuit.Circuit.size_var,
    BooleanCircuit.MultiCircuit.size_constBool, BooleanCircuit.MultiCircuit.size_ofWireMap,
    Fintype.card_fin]
  omega

private def bamWriteTraceWire {X B₁ B₂ B₃ : Type*} {wP wM wN stepCoins : ℕ}
    (cTok : Computability.BitCodec X) (cDig : Computability.BitCodec (BAMDigest B₁ B₂ B₃))
    (turnBudget : ℕ) (t : Fin turnBudget) :
    Fin (Computability.BitCodec.boundedList turnBudget (cTok.prod cDig)).width →
      BooleanCircuit.Wire
        (((BAMStateWire wP wM wN
            (Computability.BitCodec.boundedList turnBudget (cTok.prod cDig)).width ⊕
            Fin cDig.width) ⊕ ULift.{0} (Fin stepCoins)) ⊕ Fin cTok.width)
        0 := fun idx ↦
  let slotW := 1 + (cTok.prod cDig).width
  let slot := idx.1 / slotW
  let off := idx.1 % slotW
  if _ : slot = t.1 then
    if _ : off = 0 then .const true
    else if h1 : off - 1 < cTok.width then .input (Sum.inr ⟨off - 1, h1⟩)
    else
      have hmod : off < slotW := Nat.mod_lt idx.1 (by omega)
      have hpw : (cTok.prod cDig).width = cTok.width + cDig.width := by simp
      .input (Sum.inl (Sum.inl (Sum.inr ⟨off - 1 - cTok.width, by omega⟩)))
  else .input (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr idx))))))

private def bamStepInCirc {wP wM wN wDig wTrace stepCoins : ℕ} :
    BooleanCircuit.MultiCircuit
      ((BAMStateWire wP wM wN wTrace ⊕ Fin wDig) ⊕ ULift.{0} (Fin stepCoins))
      (BAMTokenStepInput wP wM wDig wTrace stepCoins) :=
  BooleanCircuit.MultiCircuit.ofWireMap fun
    | Sum.inl (Sum.inl (Sum.inl i)) => .input (Sum.inl (Sum.inl (Sum.inl (Sum.inl i))))
    | Sum.inl (Sum.inl (Sum.inr j)) => .input (Sum.inl (Sum.inl (Sum.inl (Sum.inr j))))
    | Sum.inl (Sum.inr k) => .input (Sum.inl (Sum.inr k))
    | Sum.inr (Sum.inl b) => .input (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr b)))))
    | Sum.inr (Sum.inr rIdx) => .input (Sum.inr ⟨rIdx⟩)

private lemma eval_bamStepInCirc {wP wM wN wDig wTrace stepCoins : ℕ}
    (v : BAMStateWire wP wM wN wTrace → Bool) (vDig : Fin wDig → Bool) (r : Fin stepCoins → Bool) :
    (bamStepInCirc (wP := wP) (wM := wM) (wN := wN) (wDig := wDig) (wTrace := wTrace)
        (stepCoins := stepCoins)).eval
        (Sum.elim (Sum.elim v vDig) (fun k : ULift.{0} (Fin stepCoins) ↦ r k.down)) =
      Sum.elim (Sum.elim (Sum.elim (fun i ↦ v (Sum.inl (Sum.inl i)))
        (fun j ↦ v (Sum.inl (Sum.inr j)))) vDig)
        (Sum.elim (fun b ↦ v (Sum.inr (Sum.inr (Sum.inr b)))) r) := by
  ext x
  dsimp only [bamStepInCirc]
  rcases x with ((i | j) | k) | (b | rIdx) <;>
    rw [BooleanCircuit.MultiCircuit.eval_ofWireMap] <;> rfl

/-- Single-step state update circuit running `stepCirc`, `isEOSCirc`, and muxed trace slot write. -/
noncomputable def bamStepPureCirc {X B₁ B₂ B₃ : Type*} {wP wM wN stepCoins : ℕ}
    (cTok : Computability.BitCodec X) (cDig : Computability.BitCodec (BAMDigest B₁ B₂ B₃))
    (turnBudget : ℕ) (t : Fin turnBudget)
    (isEOSCirc : BooleanCircuit.MultiCircuit (Fin cTok.width) PUnit.{1})
    (stepCirc : BooleanCircuit.MultiCircuit
      (BAMTokenStepInput wP wM cDig.width
        (Computability.BitCodec.boundedList turnBudget (cTok.prod cDig)).width stepCoins)
      (Fin cTok.width)) :
    BooleanCircuit.MultiCircuit
      ((BAMStateWire wP wM wN
          (Computability.BitCodec.boundedList turnBudget (cTok.prod cDig)).width ⊕
          Fin cDig.width) ⊕
        ULift.{0} (Fin stepCoins))
      (BAMStateWire wP wM wN
        (Computability.BitCodec.boundedList turnBudget (cTok.prod cDig)).width) :=
  let wTrace := (Computability.BitCodec.boundedList turnBudget (cTok.prod cDig)).width
  let S := (BAMStateWire wP wM wN wTrace ⊕ Fin cDig.width) ⊕ ULift.{0} (Fin stepCoins)
  let oldState : BooleanCircuit.MultiCircuit S (BAMStateWire wP wM wN wTrace) :=
    BooleanCircuit.MultiCircuit.relabel (fun x ↦ Sum.inl (Sum.inl x))
  let tokCirc := bamStepInCirc.comp stepCirc
  let eosCirc := (BooleanCircuit.MultiCircuit.relabel Sum.inr).comp isEOSCirc
  let tokAndEos : BooleanCircuit.MultiCircuit (S ⊕ Fin cTok.width)
      ((S ⊕ Fin cTok.width) ⊕ PUnit.{1}) :=
    (BooleanCircuit.MultiCircuit.id _).pair eosCirc
  let writeState : BooleanCircuit.MultiCircuit ((S ⊕ Fin cTok.width) ⊕ PUnit.{1})
      (BAMStateWire wP wM wN wTrace) :=
    BooleanCircuit.MultiCircuit.ofWireMap fun
      | Sum.inl (Sum.inl i) =>
          .input (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl i))))))
      | Sum.inl (Sum.inr j) =>
          .input (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr j))))))
      | Sum.inr (Sum.inl a) =>
          .input (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl a))))))
      | Sum.inr (Sum.inr (Sum.inl ())) => .input (Sum.inr ())
      | Sum.inr (Sum.inr (Sum.inr idx)) =>
          (bamWriteTraceWire cTok cDig turnBudget t idx).mapInput (Sum.inl ·)
  let newState := (((BooleanCircuit.MultiCircuit.id S).pair tokCirc).comp tokAndEos).comp writeState
  BooleanCircuit.MultiCircuit.mux
    (BooleanCircuit.Circuit.var (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))))))
    oldState newState

private lemma size_bamStepPureCirc {X B₁ B₂ B₃ : Type*} {wP wM wN stepCoins : ℕ}
    (cTok : Computability.BitCodec X) (cDig : Computability.BitCodec (BAMDigest B₁ B₂ B₃))
    (turnBudget : ℕ) (t : Fin turnBudget)
    (isEOSCirc : BooleanCircuit.MultiCircuit (Fin cTok.width) PUnit.{1})
    (stepCirc : BooleanCircuit.MultiCircuit
      (BAMTokenStepInput wP wM cDig.width
        (Computability.BitCodec.boundedList turnBudget (cTok.prod cDig)).width stepCoins)
      (Fin cTok.width)) :
    (bamStepPureCirc (wP := wP) (wM := wM) (wN := wN) cTok cDig turnBudget t isEOSCirc
        stepCirc).size =
      stepCirc.size + isEOSCirc.size +
        4 * (wP + wM + (wN + (1 +
          (Computability.BitCodec.boundedList turnBudget (cTok.prod cDig)).width))) := by
  have hcard : Fintype.card
      (BAMStateWire wP wM wN
        (Computability.BitCodec.boundedList turnBudget (cTok.prod cDig)).width) =
      wP + wM + (wN + (1 +
        (Computability.BitCodec.boundedList turnBudget (cTok.prod cDig)).width)) := by
    simp [BAMStateWire, Fintype.card_sum, Fintype.card_fin]
  simp only [bamStepPureCirc, bamStepInCirc, BooleanCircuit.MultiCircuit.size_mux,
    BooleanCircuit.Circuit.size_var, BooleanCircuit.MultiCircuit.size_relabel,
    BooleanCircuit.MultiCircuit.size_comp, BooleanCircuit.MultiCircuit.size_pair,
    BooleanCircuit.MultiCircuit.size_id, BooleanCircuit.MultiCircuit.size_ofWireMap, hcard]
  omega

/-- One query + coin-flip + pure transition oracle-circuit stage at step `t : Fin turnBudget`. -/
noncomputable def bamOneStepOracleCirc {X Nonce B₁ B₂ B₃ : Type*}
    {wP wM stepCoins : ℕ}
    (cNonce : Computability.BitCodec Nonce) (cTok : Computability.BitCodec X)
    (cDig : Computability.BitCodec (BAMDigest B₁ B₂ B₃))
    (pad : X) (h turnBudget : ℕ) [NeZero turnBudget] (t : Fin turnBudget)
    (isEOSCirc : BooleanCircuit.MultiCircuit (Fin cTok.width) PUnit.{1})
    (stepCirc : BooleanCircuit.MultiCircuit
      (BAMTokenStepInput wP wM cDig.width
        (Computability.BitCodec.boundedList turnBudget (cTok.prod cDig)).width stepCoins)
      (Fin cTok.width)) :
    Computability.OracleCircuit
      (Fin (bamDomCodec cNonce cTok h turnBudget).width) (Fin cDig.width)
      (BAMStateWire wP wM cNonce.width
        (Computability.BitCodec.boundedList turnBudget (cTok.prod cDig)).width)
      (BAMStateWire wP wM cNonce.width
        (Computability.BitCodec.boundedList turnBudget (cTok.prod cDig)).width) :=
  let q := Computability.OracleCircuit.query (WOut := Fin cDig.width)
    (bamQueryAtCirc wP wM cNonce cTok cDig pad h turnBudget t)
  let c := Computability.OracleCircuit.coin
    (WDom := Fin (bamDomCodec cNonce cTok h turnBudget).width) (WOut := Fin cDig.width) stepCoins
  let p := Computability.OracleCircuit.pure
    (WDom := Fin (bamDomCodec cNonce cTok h turnBudget).width) (WOut := Fin cDig.width)
    (bamStepPureCirc (wP := wP) (wM := wM) (wN := cNonce.width) cTok cDig turnBudget t isEOSCirc
      stepCirc)
  (q.seq c).seq p

/-- Unfolding lemma for `bamOneStepOracleCirc`. -/
theorem bamOneStepOracleCirc_def {X Nonce B₁ B₂ B₃ : Type*}
    {wP wM stepCoins : ℕ}
    (cNonce : Computability.BitCodec Nonce) (cTok : Computability.BitCodec X)
    (cDig : Computability.BitCodec (BAMDigest B₁ B₂ B₃))
    (pad : X) (h turnBudget : ℕ) [NeZero turnBudget] (t : Fin turnBudget)
    (isEOSCirc : BooleanCircuit.MultiCircuit (Fin cTok.width) PUnit.{1})
    (stepCirc : BooleanCircuit.MultiCircuit
      (BAMTokenStepInput wP wM cDig.width
        (Computability.BitCodec.boundedList turnBudget (cTok.prod cDig)).width stepCoins)
      (Fin cTok.width)) :
    bamOneStepOracleCirc (wP := wP) (wM := wM) cNonce cTok cDig pad h turnBudget t
        isEOSCirc stepCirc =
      ((Computability.OracleCircuit.query (WOut := Fin cDig.width)
          (bamQueryAtCirc wP wM cNonce cTok cDig pad h turnBudget t)).seq
        (Computability.OracleCircuit.coin
          (WDom := Fin (bamDomCodec cNonce cTok h turnBudget).width) (WOut := Fin cDig.width)
          stepCoins)).seq
        (Computability.OracleCircuit.pure
          (WDom := Fin (bamDomCodec cNonce cTok h turnBudget).width) (WOut := Fin cDig.width)
          (bamStepPureCirc (wP := wP) (wM := wM) (wN := cNonce.width) cTok cDig turnBudget t
            isEOSCirc stepCirc)) := by rfl

/-- Bounded `rem`-step unrolling from step `t` with `t + rem = turnBudget`. -/
noncomputable def bamStepsOracleCirc {X Nonce B₁ B₂ B₃ : Type*}
    {wP wM stepCoins : ℕ}
    (cNonce : Computability.BitCodec Nonce) (cTok : Computability.BitCodec X)
    (cDig : Computability.BitCodec (BAMDigest B₁ B₂ B₃))
    (pad : X) (h turnBudget : ℕ) [NeZero turnBudget]
    (isEOSCirc : BooleanCircuit.MultiCircuit (Fin cTok.width) PUnit.{1})
    (stepCirc : BooleanCircuit.MultiCircuit
      (BAMTokenStepInput wP wM cDig.width
        (Computability.BitCodec.boundedList turnBudget (cTok.prod cDig)).width stepCoins)
      (Fin cTok.width)) :
    ∀ (t rem : ℕ), t + rem = turnBudget →
      Computability.OracleCircuit
        (Fin (bamDomCodec cNonce cTok h turnBudget).width) (Fin cDig.width)
        (BAMStateWire wP wM cNonce.width
          (Computability.BitCodec.boundedList turnBudget (cTok.prod cDig)).width)
        (BAMStateWire wP wM cNonce.width
          (Computability.BitCodec.boundedList turnBudget (cTok.prod cDig)).width)
  | _, 0, _ => Computability.OracleCircuit.pure (BooleanCircuit.MultiCircuit.id _)
  | t, rem + 1, htr =>
      (bamOneStepOracleCirc cNonce cTok cDig pad h turnBudget ⟨t, by omega⟩
          isEOSCirc stepCirc).seq
        (bamStepsOracleCirc cNonce cTok cDig pad h turnBudget isEOSCirc stepCirc
          (t + 1) rem (by omega))

/-- Base unfolding of `bamStepsOracleCirc` at `rem = 0`. -/
theorem bamStepsOracleCirc_zero {X Nonce B₁ B₂ B₃ : Type*} {wP wM stepCoins : ℕ}
    (cNonce : Computability.BitCodec Nonce) (cTok : Computability.BitCodec X)
    (cDig : Computability.BitCodec (BAMDigest B₁ B₂ B₃))
    (pad : X) (h turnBudget : ℕ) [NeZero turnBudget]
    (isEOSCirc : BooleanCircuit.MultiCircuit (Fin cTok.width) PUnit.{1})
    (stepCirc : BooleanCircuit.MultiCircuit
      (BAMTokenStepInput wP wM cDig.width
        (Computability.BitCodec.boundedList turnBudget (cTok.prod cDig)).width stepCoins)
      (Fin cTok.width))
    (t : ℕ) (htr : t + 0 = turnBudget) :
    bamStepsOracleCirc cNonce cTok cDig pad h turnBudget isEOSCirc stepCirc t 0 htr =
      Computability.OracleCircuit.pure (BooleanCircuit.MultiCircuit.id _) := by rfl

/-- Step unfolding of `bamStepsOracleCirc` at `rem + 1`. -/
theorem bamStepsOracleCirc_succ {X Nonce B₁ B₂ B₃ : Type*} {wP wM stepCoins : ℕ}
    (cNonce : Computability.BitCodec Nonce) (cTok : Computability.BitCodec X)
    (cDig : Computability.BitCodec (BAMDigest B₁ B₂ B₃))
    (pad : X) (h turnBudget : ℕ) [NeZero turnBudget]
    (isEOSCirc : BooleanCircuit.MultiCircuit (Fin cTok.width) PUnit.{1})
    (stepCirc : BooleanCircuit.MultiCircuit
      (BAMTokenStepInput wP wM cDig.width
        (Computability.BitCodec.boundedList turnBudget (cTok.prod cDig)).width stepCoins)
      (Fin cTok.width))
    (t rem : ℕ) (htr : t + (rem + 1) = turnBudget) :
    bamStepsOracleCirc cNonce cTok cDig pad h turnBudget isEOSCirc stepCirc t (rem + 1) htr =
      (bamOneStepOracleCirc cNonce cTok cDig pad h turnBudget ⟨t, by omega⟩
          isEOSCirc stepCirc).seq
        (bamStepsOracleCirc cNonce cTok cDig pad h turnBudget isEOSCirc stepCirc
          (t + 1) rem (by omega)) := by rfl

/-- Zero-gate output extraction circuit reading `(ν, trace.map Prod.fst)` from `BAMStateWire`. -/
def bamExtractObsCirc {X Nonce B₁ B₂ B₃ : Type*} (wP wM turnBudget : ℕ)
    (cNonce : Computability.BitCodec Nonce) (cTok : Computability.BitCodec X)
    (cDig : Computability.BitCodec (BAMDigest B₁ B₂ B₃)) :
    BooleanCircuit.MultiCircuit
      (BAMStateWire wP wM cNonce.width
        (Computability.BitCodec.boundedList turnBudget (cTok.prod cDig)).width)
      (Fin (cNonce.prod (Computability.BitCodec.boundedList turnBudget cTok)).width) :=
  BooleanCircuit.MultiCircuit.ofWireMap fun idx ↦
    have hidx : idx.1 < cNonce.width + turnBudget * (1 + cTok.width) := by
      have h := idx.isLt
      simpa only [Computability.BitCodec.width_prod,
        Computability.BitCodec.width_boundedList] using h
    if h1 : idx.1 < cNonce.width then .input (Sum.inr (Sum.inl ⟨idx.1, h1⟩))
    else
      let k := idx.1 - cNonce.width
      let q := k / (1 + cTok.width)
      let r := k % (1 + cTok.width)
      have hk : k < turnBudget * (1 + cTok.width) := by omega
      have hq : q < turnBudget := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hk)
      have hr : r < 1 + cTok.width := Nat.mod_lt k (by omega)
      have htrace : q * (1 + (cTok.prod cDig).width) + r <
          (Computability.BitCodec.boundedList turnBudget (cTok.prod cDig)).width := by
        rw [Computability.BitCodec.width_boundedList]
        have hpw : (cTok.prod cDig).width = cTok.width + cDig.width := by simp
        calc q * (1 + (cTok.prod cDig).width) + r
            < q * (1 + (cTok.prod cDig).width) + (1 + (cTok.prod cDig).width) := by
              simp only [hpw]; omega
          _ = (q + 1) * (1 + (cTok.prod cDig).width) := by ring
          _ ≤ turnBudget * (1 + (cTok.prod cDig).width) := Nat.mul_le_mul_right _ (by omega)
      .input (Sum.inr (Sum.inr (Sum.inr ⟨q * (1 + (cTok.prod cDig).width) + r, htrace⟩)))

/-- Compiled adaptive `OracleCircuit` implementing `bamNonceOracle` token by token. -/
noncomputable def bamNonceSimCirc {Prompt X Nonce B₁ B₂ B₃ M : Type*}
    (bam : BAMProtocol) (pad : X) (turnBudget : ℕ) [NeZero turnBudget]
    (cPrompt : Computability.BitCodec Prompt) (cMsg : Computability.BitCodec M)
    (cTok : Computability.BitCodec X) (cNonce : Computability.BitCodec Nonce)
    (cB₁ : Computability.BitCodec B₁) (cB₂ : Computability.BitCodec B₂)
    (cB₃ : Computability.BitCodec B₃)
    (nonceCoins stepCoins : ℕ)
    (nonceCirc : BooleanCircuit.MultiCircuit (Fin nonceCoins) (Fin cNonce.width))
    (isEOSCirc : BooleanCircuit.MultiCircuit (Fin cTok.width) PUnit.{1})
    (stepCirc : BooleanCircuit.MultiCircuit
      (BAMTokenStepInput cPrompt.width cMsg.width (bamDigestCodec cB₁ cB₂ cB₃).width
        (Computability.BitCodec.boundedList turnBudget
          (cTok.prod (bamDigestCodec cB₁ cB₂ cB₃))).width stepCoins)
      (Fin cTok.width)) :
    Computability.OracleCircuit
      (Fin (bamDomCodec cNonce cTok bam.h turnBudget).width)
      (Fin (bamDigestCodec cB₁ cB₂ cB₃).width)
      (ULift.{0} (Fin cPrompt.width ⊕ Fin cMsg.width))
      (ULift.{0} (Fin (cNonce.prod (Computability.BitCodec.boundedList turnBudget cTok)).width)) :=
  let cDig := bamDigestCodec cB₁ cB₂ cB₃
  let pre := Computability.OracleCircuit.pure
    (WDom := Fin (bamDomCodec cNonce cTok bam.h turnBudget).width) (WOut := Fin cDig.width)
    (BooleanCircuit.MultiCircuit.relabel
      (ULift.up : (Fin cPrompt.width ⊕ Fin cMsg.width) → _))
  let init := bamInitStateCirc
    (WDom := Fin (bamDomCodec cNonce cTok bam.h turnBudget).width) (WOut := Fin cDig.width)
    (wP := cPrompt.width) (wM := cMsg.width)
    (wTrace := (Computability.BitCodec.boundedList turnBudget (cTok.prod cDig)).width)
    nonceCoins nonceCirc
  let steps := bamStepsOracleCirc cNonce cTok cDig pad bam.h turnBudget
    isEOSCirc stepCirc 0 turnBudget (zero_add _)
  let extr := (bamExtractObsCirc cPrompt.width cMsg.width turnBudget cNonce cTok cDig).comp
    (BooleanCircuit.MultiCircuit.relabel
      (ULift.down : ULift.{0} (Fin (cNonce.prod
        (Computability.BitCodec.boundedList turnBudget cTok)).width) → _))
  ((pre.seq init).seq steps).seq (Computability.OracleCircuit.pure extr)

/-- Unfolding lemma for `bamNonceSimCirc`. -/
theorem bamNonceSimCirc_def {Prompt X Nonce B₁ B₂ B₃ M : Type*}
    (bam : BAMProtocol) (pad : X) (turnBudget : ℕ) [NeZero turnBudget]
    (cPrompt : Computability.BitCodec Prompt) (cMsg : Computability.BitCodec M)
    (cTok : Computability.BitCodec X) (cNonce : Computability.BitCodec Nonce)
    (cB₁ : Computability.BitCodec B₁) (cB₂ : Computability.BitCodec B₂)
    (cB₃ : Computability.BitCodec B₃)
    (nonceCoins stepCoins : ℕ)
    (nonceCirc : BooleanCircuit.MultiCircuit (Fin nonceCoins) (Fin cNonce.width))
    (isEOSCirc : BooleanCircuit.MultiCircuit (Fin cTok.width) PUnit.{1})
    (stepCirc : BooleanCircuit.MultiCircuit
      (BAMTokenStepInput cPrompt.width cMsg.width (bamDigestCodec cB₁ cB₂ cB₃).width
        (Computability.BitCodec.boundedList turnBudget
          (cTok.prod (bamDigestCodec cB₁ cB₂ cB₃))).width stepCoins)
      (Fin cTok.width)) :
    bamNonceSimCirc bam pad turnBudget cPrompt cMsg cTok cNonce cB₁ cB₂ cB₃
        nonceCoins stepCoins nonceCirc isEOSCirc stepCirc =
      (((Computability.OracleCircuit.pure
            (WDom := Fin (bamDomCodec cNonce cTok bam.h turnBudget).width)
            (WOut := Fin (bamDigestCodec cB₁ cB₂ cB₃).width)
            (BooleanCircuit.MultiCircuit.relabel
              (ULift.up : (Fin cPrompt.width ⊕ Fin cMsg.width) → _))).seq
          (bamInitStateCirc
            (WDom := Fin (bamDomCodec cNonce cTok bam.h turnBudget).width)
            (WOut := Fin (bamDigestCodec cB₁ cB₂ cB₃).width)
            (wP := cPrompt.width) (wM := cMsg.width)
            (wTrace := (Computability.BitCodec.boundedList turnBudget
              (cTok.prod (bamDigestCodec cB₁ cB₂ cB₃))).width)
            nonceCoins nonceCirc)).seq
        (bamStepsOracleCirc cNonce cTok (bamDigestCodec cB₁ cB₂ cB₃) pad bam.h turnBudget
          isEOSCirc stepCirc 0 turnBudget (zero_add _))).seq
        (Computability.OracleCircuit.pure
          ((bamExtractObsCirc cPrompt.width cMsg.width turnBudget cNonce cTok
            (bamDigestCodec cB₁ cB₂ cB₃)).comp
            (BooleanCircuit.MultiCircuit.relabel
              (ULift.down : ULift.{0} (Fin (cNonce.prod
                (Computability.BitCodec.boundedList turnBudget cTok)).width) → _)))) := by rfl

private lemma gateCount_bamStepsOracleCirc {X Nonce B₁ B₂ B₃ : Type*} {wP wM stepCoins : ℕ}
    (cNonce : Computability.BitCodec Nonce) (cTok : Computability.BitCodec X)
    (cDig : Computability.BitCodec (BAMDigest B₁ B₂ B₃))
    (pad : X) (h turnBudget : ℕ) [NeZero turnBudget]
    (isEOSCirc : BooleanCircuit.MultiCircuit (Fin cTok.width) PUnit.{1})
    (stepCirc : BooleanCircuit.MultiCircuit
      (BAMTokenStepInput wP wM cDig.width
        (Computability.BitCodec.boundedList turnBudget (cTok.prod cDig)).width stepCoins)
      (Fin cTok.width)) :
    ∀ (t rem : ℕ) (htr : t + rem = turnBudget),
      (bamStepsOracleCirc cNonce cTok cDig pad h turnBudget isEOSCirc stepCirc t rem
          htr).gateCount =
        rem * (4 * (bamDomCodec cNonce cTok h turnBudget).width + stepCirc.size + isEOSCirc.size +
          4 * (wP + wM + (cNonce.width + (1 +
            (Computability.BitCodec.boundedList turnBudget (cTok.prod cDig)).width)))) := by
  intro t rem
  induction rem generalizing t with
  | zero => intro _; simp [bamStepsOracleCirc]
  | succ rem ih =>
    intro htr
    simp only [bamStepsOracleCirc, Computability.OracleCircuit.gateCount_seq,
      bamOneStepOracleCirc, Computability.OracleCircuit.gateCount_query,
      Computability.OracleCircuit.gateCount_coin, Computability.OracleCircuit.gateCount_pure,
      size_bamQueryAtCirc, size_bamStepPureCirc, ih (t + 1) (by omega)]
    ring

private lemma queryCount_bamStepsOracleCirc {X Nonce B₁ B₂ B₃ : Type*} {wP wM stepCoins : ℕ}
    (cNonce : Computability.BitCodec Nonce) (cTok : Computability.BitCodec X)
    (cDig : Computability.BitCodec (BAMDigest B₁ B₂ B₃))
    (pad : X) (h turnBudget : ℕ) [NeZero turnBudget]
    (isEOSCirc : BooleanCircuit.MultiCircuit (Fin cTok.width) PUnit.{1})
    (stepCirc : BooleanCircuit.MultiCircuit
      (BAMTokenStepInput wP wM cDig.width
        (Computability.BitCodec.boundedList turnBudget (cTok.prod cDig)).width stepCoins)
      (Fin cTok.width)) :
    ∀ (t rem : ℕ) (htr : t + rem = turnBudget),
      (bamStepsOracleCirc cNonce cTok cDig pad h turnBudget isEOSCirc stepCirc t rem
          htr).queryCount = rem := by
  intro t rem
  induction rem generalizing t with
  | zero => intro _; simp [bamStepsOracleCirc]
  | succ rem ih =>
    intro htr
    simp only [bamStepsOracleCirc, Computability.OracleCircuit.queryCount_seq,
      bamOneStepOracleCirc, Computability.OracleCircuit.queryCount_query,
      Computability.OracleCircuit.queryCount_coin, Computability.OracleCircuit.queryCount_pure,
      ih (t + 1) (by omega)]
    omega

private lemma coinCount_bamStepsOracleCirc {X Nonce B₁ B₂ B₃ : Type*} {wP wM stepCoins : ℕ}
    (cNonce : Computability.BitCodec Nonce) (cTok : Computability.BitCodec X)
    (cDig : Computability.BitCodec (BAMDigest B₁ B₂ B₃))
    (pad : X) (h turnBudget : ℕ) [NeZero turnBudget]
    (isEOSCirc : BooleanCircuit.MultiCircuit (Fin cTok.width) PUnit.{1})
    (stepCirc : BooleanCircuit.MultiCircuit
      (BAMTokenStepInput wP wM cDig.width
        (Computability.BitCodec.boundedList turnBudget (cTok.prod cDig)).width stepCoins)
      (Fin cTok.width)) :
    ∀ (t rem : ℕ) (htr : t + rem = turnBudget),
      (bamStepsOracleCirc cNonce cTok cDig pad h turnBudget isEOSCirc stepCirc t rem
          htr).coinCount = rem * stepCoins := by
  intro t rem
  induction rem generalizing t with
  | zero => intro _; simp [bamStepsOracleCirc]
  | succ rem ih =>
    intro htr
    simp only [bamStepsOracleCirc, Computability.OracleCircuit.coinCount_seq,
      bamOneStepOracleCirc, Computability.OracleCircuit.coinCount_query,
      Computability.OracleCircuit.coinCount_coin, Computability.OracleCircuit.coinCount_pure,
      ih (t + 1) (by omega)]
    ring

/-- De Morgan gate count of `bamNonceSimCirc`. -/
theorem gateCount_bamNonceSimCirc {Prompt X Nonce B₁ B₂ B₃ M : Type*}
    (bam : BAMProtocol) (pad : X) (turnBudget : ℕ) [NeZero turnBudget]
    (cPrompt : Computability.BitCodec Prompt) (cMsg : Computability.BitCodec M)
    (cTok : Computability.BitCodec X) (cNonce : Computability.BitCodec Nonce)
    (cB₁ : Computability.BitCodec B₁) (cB₂ : Computability.BitCodec B₂)
    (cB₃ : Computability.BitCodec B₃)
    (nonceCoins stepCoins : ℕ)
    (nonceCirc : BooleanCircuit.MultiCircuit (Fin nonceCoins) (Fin cNonce.width))
    (isEOSCirc : BooleanCircuit.MultiCircuit (Fin cTok.width) PUnit.{1})
    (stepCirc : BooleanCircuit.MultiCircuit
      (BAMTokenStepInput cPrompt.width cMsg.width (bamDigestCodec cB₁ cB₂ cB₃).width
        (Computability.BitCodec.boundedList turnBudget
          (cTok.prod (bamDigestCodec cB₁ cB₂ cB₃))).width stepCoins)
      (Fin cTok.width)) :
    (bamNonceSimCirc bam pad turnBudget cPrompt cMsg cTok cNonce cB₁ cB₂ cB₃
        nonceCoins stepCoins nonceCirc isEOSCirc stepCirc).gateCount =
      nonceCirc.size + turnBudget * (4 * (bamDomCodec cNonce cTok bam.h turnBudget).width +
        stepCirc.size + isEOSCirc.size +
        4 * (cPrompt.width + cMsg.width + (cNonce.width + (1 +
          (Computability.BitCodec.boundedList turnBudget
            (cTok.prod (bamDigestCodec cB₁ cB₂ cB₃))).width)))) := by
  simp only [bamNonceSimCirc, Computability.OracleCircuit.gateCount_seq,
    Computability.OracleCircuit.gateCount_pure, BooleanCircuit.MultiCircuit.size_comp,
    BooleanCircuit.MultiCircuit.size_relabel, gateCount_bamInitStateCirc,
    gateCount_bamStepsOracleCirc, bamExtractObsCirc,
    BooleanCircuit.MultiCircuit.size_ofWireMap, zero_add, add_zero]

/-- Oracle query count of `bamNonceSimCirc` equals `turnBudget`. -/
theorem queryCount_bamNonceSimCirc {Prompt X Nonce B₁ B₂ B₃ M : Type*}
    (bam : BAMProtocol) (pad : X) (turnBudget : ℕ) [NeZero turnBudget]
    (cPrompt : Computability.BitCodec Prompt) (cMsg : Computability.BitCodec M)
    (cTok : Computability.BitCodec X) (cNonce : Computability.BitCodec Nonce)
    (cB₁ : Computability.BitCodec B₁) (cB₂ : Computability.BitCodec B₂)
    (cB₃ : Computability.BitCodec B₃)
    (nonceCoins stepCoins : ℕ)
    (nonceCirc : BooleanCircuit.MultiCircuit (Fin nonceCoins) (Fin cNonce.width))
    (isEOSCirc : BooleanCircuit.MultiCircuit (Fin cTok.width) PUnit.{1})
    (stepCirc : BooleanCircuit.MultiCircuit
      (BAMTokenStepInput cPrompt.width cMsg.width (bamDigestCodec cB₁ cB₂ cB₃).width
        (Computability.BitCodec.boundedList turnBudget
          (cTok.prod (bamDigestCodec cB₁ cB₂ cB₃))).width stepCoins)
      (Fin cTok.width)) :
    (bamNonceSimCirc bam pad turnBudget cPrompt cMsg cTok cNonce cB₁ cB₂ cB₃
        nonceCoins stepCoins nonceCirc isEOSCirc stepCirc).queryCount = turnBudget := by
  simp only [bamNonceSimCirc, Computability.OracleCircuit.queryCount_seq,
    Computability.OracleCircuit.queryCount_pure, queryCount_bamInitStateCirc,
    queryCount_bamStepsOracleCirc, zero_add, add_zero]

/-- Random coin count of `bamNonceSimCirc` equals `nonceCoins + turnBudget * stepCoins`. -/
theorem coinCount_bamNonceSimCirc {Prompt X Nonce B₁ B₂ B₃ M : Type*}
    (bam : BAMProtocol) (pad : X) (turnBudget : ℕ) [NeZero turnBudget]
    (cPrompt : Computability.BitCodec Prompt) (cMsg : Computability.BitCodec M)
    (cTok : Computability.BitCodec X) (cNonce : Computability.BitCodec Nonce)
    (cB₁ : Computability.BitCodec B₁) (cB₂ : Computability.BitCodec B₂)
    (cB₃ : Computability.BitCodec B₃)
    (nonceCoins stepCoins : ℕ)
    (nonceCirc : BooleanCircuit.MultiCircuit (Fin nonceCoins) (Fin cNonce.width))
    (isEOSCirc : BooleanCircuit.MultiCircuit (Fin cTok.width) PUnit.{1})
    (stepCirc : BooleanCircuit.MultiCircuit
      (BAMTokenStepInput cPrompt.width cMsg.width (bamDigestCodec cB₁ cB₂ cB₃).width
        (Computability.BitCodec.boundedList turnBudget
          (cTok.prod (bamDigestCodec cB₁ cB₂ cB₃))).width stepCoins)
      (Fin cTok.width)) :
    (bamNonceSimCirc bam pad turnBudget cPrompt cMsg cTok cNonce cB₁ cB₂ cB₃
        nonceCoins stepCoins nonceCirc isEOSCirc stepCirc).coinCount =
      nonceCoins + turnBudget * stepCoins := by
  simp only [bamNonceSimCirc, Computability.OracleCircuit.coinCount_seq,
    Computability.OracleCircuit.coinCount_pure, coinCount_bamInitStateCirc,
    coinCount_bamStepsOracleCirc, zero_add, add_zero]

/-- Evaluation of `bamQueryAtCirc` when `halted = true`: emits the canonical default codeword. -/
theorem eval_bamQueryAtCirc_halted {X Nonce B₁ B₂ B₃ : Type*} {wP wM : ℕ}
    (cNonce : Computability.BitCodec Nonce) (cTok : Computability.BitCodec X)
    (cDig : Computability.BitCodec (BAMDigest B₁ B₂ B₃))
    (pad : X) (h turnBudget : ℕ) [NeZero turnBudget] (t : Fin turnBudget)
    {v : BAMStateWire wP wM cNonce.width
        (Computability.BitCodec.boundedList turnBudget (cTok.prod cDig)).width → Bool}
    (hv : v (Sum.inr (Sum.inr (Sum.inl ()))) = true) :
    (bamQueryAtCirc wP wM cNonce cTok cDig pad h turnBudget t).eval v =
      (bamDomCodec cNonce cTok h turnBudget).encode
        (cNonce.defaultVal, (fun _ ↦ pad), ⟨0, NeZero.pos turnBudget⟩) := by
  rw [bamQueryAtCirc, BooleanCircuit.MultiCircuit.eval_mux, BooleanCircuit.Circuit.eval_var]
  simp only [hv, ↓reduceIte, BooleanCircuit.MultiCircuit.eval_constBool]

/-- Evaluation of `bamQueryAtCirc` when `halted = false` and `trace.length = t.1`: emits
the exact canonical codeword of `(ν, contextWindow pad h (trace.map Prod.fst), t)`. -/
theorem eval_bamQueryAtCirc_active {X Nonce B₁ B₂ B₃ : Type*} {wP wM : ℕ}
    (cNonce : Computability.BitCodec Nonce) (cTok : Computability.BitCodec X)
    (cDig : Computability.BitCodec (BAMDigest B₁ B₂ B₃))
    (pad : X) (h turnBudget : ℕ) [NeZero turnBudget] (t : Fin turnBudget)
    (vPrompt : Fin wP → Bool) (vMsg : Fin wM → Bool) (ν : Nonce)
    (trace : List (X × BAMDigest B₁ B₂ B₃)) (hlen : trace.length = t.1) :
    (bamQueryAtCirc wP wM cNonce cTok cDig pad h turnBudget t).eval
        (mkBAMState vPrompt vMsg (cNonce.encode ν) false
          ((Computability.BitCodec.boundedList turnBudget (cTok.prod cDig)).encode trace)) =
      (bamDomCodec cNonce cTok h turnBudget).encode
        (ν, contextWindow pad h (trace.map Prod.fst), t) := by
  classical
  rw [bamQueryAtCirc, BooleanCircuit.MultiCircuit.eval_mux, BooleanCircuit.Circuit.eval_var]
  simp only [mkBAMState, Bool.false_eq_true, ↓reduceIte]
  ext idx
  rw [BooleanCircuit.MultiCircuit.eval_ofWireMap, bamRawQueryWire, encode_bamDomCodec_apply]
  dsimp only
  by_cases h1 : idx.1 < cNonce.width
  · simp only [h1, ↓reduceDIte, BooleanCircuit.Wire.evalVal_input]; rfl
  · simp only [h1, ↓reduceDIte]
    by_cases h2 : idx.1 - cNonce.width < h * cTok.width
    · simp only [h2, ↓reduceDIte]
      let p := finProdFinEquiv.symm ⟨idx.1 - cNonce.width, h2⟩
      rw [contextWindow_apply, List.length_map, hlen]
      by_cases h3 : p.1.1 + t.1 < h
      · dsimp only [p] at h3 ⊢
        simp only [h3, ↓reduceDIte, ↓reduceIte, BooleanCircuit.Wire.evalVal_const_bool]
      · dsimp only [p] at h3 ⊢
        simp only [h3, ↓reduceDIte, ↓reduceIte, BooleanCircuit.Wire.evalVal_input]
        have hp1 : p.1.1 < h := p.1.isLt
        have ht : t.1 < turnBudget := t.isLt
        let slotIdx := p.1.1 + t.1 - h
        have hsl_lt : slotIdx < trace.length := by omega
        let slotW := 1 + (cTok.prod cDig).width
        have hpos : 0 < slotW := by omega
        have hpw : (cTok.prod cDig).width = cTok.width + cDig.width := by simp
        have hoff : 1 + p.2.1 < slotW := by
          have := p.2.isLt
          simp only [slotW, hpw]; omega
        have hdiv : (slotIdx * slotW + (1 + p.2.1)) / slotW = slotIdx := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hoff, zero_add]
        have hmod : (slotIdx * slotW + (1 + p.2.1)) % slotW = 1 + p.2.1 := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hoff]
        have hget : (trace)[slotIdx]? = some ((trace)[slotIdx]'hsl_lt) :=
          List.getElem?_eq_getElem hsl_lt
        have hget_map : (trace.map Prod.fst).getD slotIdx pad = ((trace)[slotIdx]'hsl_lt).1 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, hget]; rfl
        rw [hget_map]
        dsimp only [mkBAMState]
        rw [encode_boundedList_fin]
        dsimp only [slotIdx, slotW, p] at hdiv hmod hget ⊢
        simp only [hdiv, hmod, hget]
        have hne0 : ¬ (1 + p.2.1 = 0) := by omega
        dsimp only [p] at hne0
        simp only [hne0, ↓reduceDIte]
        have hlt_x : 1 + p.2.1 - 1 < cTok.width := by have := p.2.isLt; omega
        dsimp only [p] at hlt_x
        have h_ep := Computability.BitCodec.encode_prod_apply cTok cDig
          ((trace)[slotIdx]'hsl_lt) ⟨1 + p.2.1 - 1, by omega⟩
        dsimp only [p] at h_ep
        simp only [hlt_x, ↓reduceDIte] at h_ep
        refine h_ep.trans ?_
        exact congrArg (cTok.encode _) (Fin.ext (by dsimp only [p]; omega))
    · simp only [h2, ↓reduceDIte, BooleanCircuit.Wire.evalVal_const_bool]

/-- Evaluation of `bamStepPureCirc` when `halted = true`: leaves `v` untouched. -/
theorem eval_bamStepPureCirc_halted {X B₁ B₂ B₃ : Type*} {wP wM wN stepCoins : ℕ}
    (cTok : Computability.BitCodec X) (cDig : Computability.BitCodec (BAMDigest B₁ B₂ B₃))
    (turnBudget : ℕ) (t : Fin turnBudget)
    (isEOSCirc : BooleanCircuit.MultiCircuit (Fin cTok.width) PUnit.{1})
    (stepCirc : BooleanCircuit.MultiCircuit
      (BAMTokenStepInput wP wM cDig.width
        (Computability.BitCodec.boundedList turnBudget (cTok.prod cDig)).width stepCoins)
      (Fin cTok.width))
    {v : BAMStateWire wP wM wN
        (Computability.BitCodec.boundedList turnBudget (cTok.prod cDig)).width → Bool}
    (hv : v (Sum.inr (Sum.inr (Sum.inl ()))) = true)
    (wDig : Fin cDig.width → Bool) (r : ULift.{0} (Fin stepCoins) → Bool) :
    (bamStepPureCirc (wP := wP) (wM := wM) (wN := wN) cTok cDig turnBudget t isEOSCirc
        stepCirc).eval (Sum.elim (Sum.elim v wDig) r) = v := by
  rw [bamStepPureCirc, BooleanCircuit.MultiCircuit.eval_mux, BooleanCircuit.Circuit.eval_var]
  simp only [Sum.elim_inl, hv, ↓reduceIte, BooleanCircuit.MultiCircuit.eval_relabel]
  rfl

/-- Evaluation of `bamStepPureCirc` when `halted = false`: evaluates `stepCirc` and `isEOSCirc` and
writes slot `t` of the bounded trace. -/
theorem eval_bamStepPureCirc_active {X B₁ B₂ B₃ : Type*} {wP wM wN stepCoins : ℕ}
    (cTok : Computability.BitCodec X) (cDig : Computability.BitCodec (BAMDigest B₁ B₂ B₃))
    (turnBudget : ℕ) (t : Fin turnBudget)
    (isEOSCirc : BooleanCircuit.MultiCircuit (Fin cTok.width) PUnit.{1})
    (stepCirc : BooleanCircuit.MultiCircuit
      (BAMTokenStepInput wP wM cDig.width
        (Computability.BitCodec.boundedList turnBudget (cTok.prod cDig)).width stepCoins)
      (Fin cTok.width))
    {v : BAMStateWire wP wM wN
        (Computability.BitCodec.boundedList turnBudget (cTok.prod cDig)).width → Bool}
    (hv : v (Sum.inr (Sum.inr (Sum.inl ()))) = false)
    (wDig : Fin cDig.width → Bool) (r : Fin stepCoins → Bool) :
    let vP := fun i ↦ v (Sum.inl (Sum.inl i))
    let vM := fun j ↦ v (Sum.inl (Sum.inr j))
    let vN := fun a ↦ v (Sum.inr (Sum.inl a))
    let vT := fun b ↦ v (Sum.inr (Sum.inr (Sum.inr b)))
    let wTok := stepCirc.eval (Sum.elim (Sum.elim (Sum.elim vP vM) wDig) (Sum.elim vT r))
    let slotW := 1 + (cTok.prod cDig).width
    let newTrace : Fin (Computability.BitCodec.boundedList turnBudget
        (cTok.prod cDig)).width → Bool := fun idx ↦
      if idx.1 / slotW = t.1 then
        if h0 : idx.1 % slotW = 0 then true
        else if h1 : idx.1 % slotW - 1 < cTok.width then wTok ⟨idx.1 % slotW - 1, h1⟩
        else wDig ⟨idx.1 % slotW - 1 - cTok.width, by
          have := Nat.mod_lt idx.1 (by omega : 0 < slotW)
          have hpw : (cTok.prod cDig).width = cTok.width + cDig.width := by simp
          omega⟩
      else vT idx
    (bamStepPureCirc (wP := wP) (wM := wM) (wN := wN) cTok cDig turnBudget t isEOSCirc
        stepCirc).eval (Sum.elim (Sum.elim v wDig) (fun k : ULift.{0} (Fin stepCoins) ↦ r k.down)) =
      mkBAMState vP vM vN (isEOSCirc.eval wTok PUnit.unit) newTrace := by
  rw [bamStepPureCirc, BooleanCircuit.MultiCircuit.eval_mux, BooleanCircuit.Circuit.eval_var]
  simp only [Sum.elim_inl, hv, Bool.false_eq_true, ↓reduceIte]
  have hstepIn := eval_bamStepInCirc (wP := wP) (wM := wM) (wN := wN) (wDig := cDig.width)
    (wTrace := (Computability.BitCodec.boundedList turnBudget (cTok.prod cDig)).width)
    (stepCoins := stepCoins) v wDig r
  ext x
  rcases x with (i | j) | (a | (⟨⟩ | idx))
  · simp only [BooleanCircuit.MultiCircuit.eval_comp, BooleanCircuit.MultiCircuit.eval_pair,
      BooleanCircuit.MultiCircuit.eval_id]
    rw [BooleanCircuit.MultiCircuit.eval_ofWireMap]; rfl
  · simp only [BooleanCircuit.MultiCircuit.eval_comp, BooleanCircuit.MultiCircuit.eval_pair,
      BooleanCircuit.MultiCircuit.eval_id]
    rw [BooleanCircuit.MultiCircuit.eval_ofWireMap]; rfl
  · simp only [BooleanCircuit.MultiCircuit.eval_comp, BooleanCircuit.MultiCircuit.eval_pair,
      BooleanCircuit.MultiCircuit.eval_id]
    rw [BooleanCircuit.MultiCircuit.eval_ofWireMap]; rfl
  · simp only [BooleanCircuit.MultiCircuit.eval_comp, BooleanCircuit.MultiCircuit.eval_pair,
      BooleanCircuit.MultiCircuit.eval_id, BooleanCircuit.MultiCircuit.eval_relabel]
    rw [BooleanCircuit.MultiCircuit.eval_ofWireMap]
    simp only [BooleanCircuit.Wire.evalVal_input, Function.comp_def, Sum.elim_inr]
    rw [hstepIn]; rfl
  · simp only [BooleanCircuit.MultiCircuit.eval_comp, BooleanCircuit.MultiCircuit.eval_pair,
      BooleanCircuit.MultiCircuit.eval_id]
    rw [BooleanCircuit.MultiCircuit.eval_ofWireMap]
    simp only [BooleanCircuit.Wire.evalVal_mapInput]
    dsimp only [bamWriteTraceWire, mkBAMState]
    by_cases hsl : idx.1 / (1 + (cTok.prod cDig).width) = t.1
    · simp only [hsl, ↓reduceDIte, ↓reduceIte]
      by_cases hoff : idx.1 % (1 + (cTok.prod cDig).width) = 0
      · simp only [hoff, ↓reduceDIte, BooleanCircuit.Wire.evalVal_const_bool]
      · simp only [hoff, ↓reduceDIte]
        by_cases h1 : idx.1 % (1 + (cTok.prod cDig).width) - 1 < cTok.width
        · simp only [h1, ↓reduceDIte, BooleanCircuit.Wire.evalVal_input, Function.comp_def,
            Sum.elim_inl, Sum.elim_inr]
          rw [hstepIn]
        · simp only [h1, ↓reduceDIte, BooleanCircuit.Wire.evalVal_input]; rfl
    · simp only [hsl, ↓reduceDIte, ↓reduceIte, BooleanCircuit.Wire.evalVal_input]; rfl

/-- Updating slot `t` of `cTrace.encode trace` when `trace.length = t.1` equals
`cTrace.encode (trace ++ [(x, d)])`. -/
theorem traceUpdate_eq_boundedList_append {X B₁ B₂ B₃ : Type*} (turnBudget : ℕ)
    (cTok : Computability.BitCodec X) (cDig : Computability.BitCodec (BAMDigest B₁ B₂ B₃))
    (t : Fin turnBudget) (trace : List (X × BAMDigest B₁ B₂ B₃)) (hlen : trace.length = t.1)
    (x : X) (d : BAMDigest B₁ B₂ B₃) :
    let cTrace := Computability.BitCodec.boundedList turnBudget (cTok.prod cDig)
    let slotW := 1 + (cTok.prod cDig).width
    (fun idx : Fin cTrace.width ↦
      if idx.1 / slotW = t.1 then
        if h0 : idx.1 % slotW = 0 then true
        else if h1 : idx.1 % slotW - 1 < cTok.width then cTok.encode x ⟨idx.1 % slotW - 1, h1⟩
        else cDig.encode d ⟨idx.1 % slotW - 1 - cTok.width, by
          have := Nat.mod_lt idx.1 (by omega : 0 < slotW)
          have hpw : (cTok.prod cDig).width = cTok.width + cDig.width := by simp
          omega⟩
      else cTrace.encode trace idx) =
    cTrace.encode (trace ++ [(x, d)]) := by
  dsimp only
  ext idx
  rw [encode_boundedList_fin, encode_boundedList_fin]
  by_cases hsl : idx.1 / (1 + (cTok.prod cDig).width) = t.1
  · have hget : (trace ++ [(x, d)])[t.1]? = some (x, d) := by
      rw [← hlen, List.getElem?_append_right (le_refl trace.length), Nat.sub_self]; rfl
    simp only [hsl, ↓reduceIte, hget]
    by_cases hoff : idx.1 % (1 + (cTok.prod cDig).width) = 0
    · simp only [hoff, ↓reduceDIte]
    · simp only [hoff, ↓reduceDIte]
      have hmod_lt := Nat.mod_lt idx.1 (by omega : 0 < 1 + (cTok.prod cDig).width)
      have hpw : (cTok.prod cDig).width = cTok.width + cDig.width := by simp
      exact (Computability.BitCodec.encode_prod_apply cTok cDig (x, d)
        ⟨idx.1 % (1 + (cTok.prod cDig).width) - 1, by omega⟩).symm
  · simp only [hsl, ↓reduceIte]
    rcases Nat.lt_trichotomy (idx.1 / (1 + (cTok.prod cDig).width)) t.1 with hlt | heq | hgt
    · rw [List.getElem?_append_left (by omega)]
    · exact absurd heq hsl
    · have hnone₁ : (trace)[idx.1 / (1 + (cTok.prod cDig).width)]? = none :=
        List.getElem?_eq_none (by omega)
      have hnone₂ : (trace ++ [(x, d)])[idx.1 / (1 + (cTok.prod cDig).width)]? = none :=
        List.getElem?_eq_none (by rw [List.length_append, List.length_singleton]; omega)
      rw [hnone₁, hnone₂]

/-- Evaluating `bamExtractObsCirc` on encoded `(ν, trace)` projects `(ν, trace.map Prod.fst)`. -/
theorem eval_bamExtractObsCirc {X Nonce B₁ B₂ B₃ : Type*} {wP wM : ℕ} (turnBudget : ℕ)
    (cNonce : Computability.BitCodec Nonce) (cTok : Computability.BitCodec X)
    (cDig : Computability.BitCodec (BAMDigest B₁ B₂ B₃))
    (vP : Fin wP → Bool) (vM : Fin wM → Bool) (ν : Nonce) (halted : Bool)
    (trace : List (X × BAMDigest B₁ B₂ B₃)) :
    (bamExtractObsCirc wP wM turnBudget cNonce cTok cDig).eval
        (mkBAMState vP vM (cNonce.encode ν) halted
          ((Computability.BitCodec.boundedList turnBudget (cTok.prod cDig)).encode trace)) =
      (cNonce.prod (Computability.BitCodec.boundedList turnBudget cTok)).encode
        (ν, trace.map Prod.fst) := by
  ext idx
  rw [bamExtractObsCirc, BooleanCircuit.MultiCircuit.eval_ofWireMap]
  have henc_out :
      (cNonce.prod (Computability.BitCodec.boundedList turnBudget cTok)).encode
          (ν, trace.map Prod.fst) idx =
        if h1 : idx.1 < cNonce.width then cNonce.encode ν ⟨idx.1, h1⟩
        else
          let k := idx.1 - cNonce.width
          match (trace.map Prod.fst)[k / (1 + cTok.width)]? with
          | none => false
          | some x =>
              if hmod : k % (1 + cTok.width) = 0 then true
              else cTok.encode x ⟨k % (1 + cTok.width) - 1, by
                have := Nat.mod_lt k (by omega : 0 < 1 + cTok.width); omega⟩ := rfl
  rw [henc_out]
  by_cases h1 : idx.1 < cNonce.width
  · simp only [h1, ↓reduceDIte, BooleanCircuit.Wire.evalVal_input]; rfl
  · simp only [h1, ↓reduceDIte, BooleanCircuit.Wire.evalVal_input]
    dsimp only [mkBAMState]
    have hpos : 0 < 1 + (cTok.prod cDig).width := by omega
    have hpw : (cTok.prod cDig).width = cTok.width + cDig.width := by simp
    have hr : (idx.1 - cNonce.width) % (1 + cTok.width) < 1 + cTok.width :=
      Nat.mod_lt (idx.1 - cNonce.width) (by omega)
    have hr' : (idx.1 - cNonce.width) % (1 + cTok.width) < 1 + (cTok.prod cDig).width := by omega
    have hdiv :
        ((idx.1 - cNonce.width) / (1 + cTok.width) * (1 + (cTok.prod cDig).width) +
            (idx.1 - cNonce.width) % (1 + cTok.width)) / (1 + (cTok.prod cDig).width) =
          (idx.1 - cNonce.width) / (1 + cTok.width) := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hr', zero_add]
    have hmod :
        ((idx.1 - cNonce.width) / (1 + cTok.width) * (1 + (cTok.prod cDig).width) +
            (idx.1 - cNonce.width) % (1 + cTok.width)) % (1 + (cTok.prod cDig).width) =
          (idx.1 - cNonce.width) % (1 + cTok.width) := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr']
    rw [encode_boundedList_fin]
    dsimp only
    simp only [hdiv, hmod, List.getElem?_map]
    cases (trace)[(idx.1 - cNonce.width) / (1 + cTok.width)]? with
    | none => rfl
    | some xd =>
      dsimp only [Option.map_some]
      by_cases hr0 : (idx.1 - cNonce.width) % (1 + cTok.width) = 0
      · simp [hr0]
      · simp only [hr0, ↓reduceDIte]
        have hr1 : (idx.1 - cNonce.width) % (1 + cTok.width) - 1 < cTok.width := by omega
        have h_ep := Computability.BitCodec.encode_prod_apply cTok cDig xd
          ⟨(idx.1 - cNonce.width) % (1 + cTok.width) - 1, by omega⟩
        simp only [hr1, ↓reduceDIte] at h_ep
        exact h_ep

end BAMOracleCircuits

end Papers.arxiv_2609_24994

end
