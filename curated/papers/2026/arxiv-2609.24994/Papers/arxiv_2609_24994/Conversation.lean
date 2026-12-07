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

import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# Covert Agentic Conversation, Adaptive Stopping, and Multi-Turn Hybrid Security

This module formalizes Section 6 (*Covert Agentic Conversation*, `Arxiv.tex:580-604`),
Section 7.2.2 (*Conversation-Level Metrics*, `Arxiv.tex:643-658`), and Appendix F.1
(*Experimental Setup Details*, `Arxiv.tex:1228-1268`) of Sidong Guo, Sajani Vithana,
Atefeh Gilani, Lalitha Sankar, Oliver Kosut, and Flavio P. Calmon, *"Feedback Coding Enables
Inference-Time Covert Agentic Communication"* (`arXiv:2609.24994v1`).

All results in this module are proved under the standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `megatheorem` dependencies.

## Main declarations

- **Agentic conversation roles and prompt synthesis** (`Arxiv.tex:585-588`):
  `AgentSpeaker`, `AgentSpeaker.other`, `speakerAtTurn`, `DialogueHistory`,
  `DialogueEnvironment`, `effectiveTurnInput`, and private-instruction isolation lemmas.
- **Adaptive conversational turn stopping — Case I (`n ≤ τ`) and Case II (`n > τ`)**
  (`Arxiv.tex:589-597, 1237-1240`):
  `AdaptiveTurnDecision`, `classifyConversationalTurn`, `bamStepAcceptsACK`,
  `runBAMTracker_committed_isSome_iff_exists_accept`, `adaptiveBAMTurn`,
  `adaptiveBAMTurn_eq_cleanTranscript`, and `adaptiveBAMTurn_otTwoPhaseLLMChannel_eq_clean`.
- **Interactive multi-turn hybrid composition and security** (`Arxiv.tex:600-604`):
  `runMultiTurnDialogue`, `dialogueDistinguishingAdvantage`,
  `distinguishing_advantage_runMultiTurnDialogue_le_sum`,
  `distinguishing_advantage_runMultiTurnDialogue_le_sum_activeTurns`, and
  `isNegligible_multiTurnDialogue_advantage`.
- **Uniform-prior legal-move source coding and conversation-level evaluation metrics**
  (`Arxiv.tex:643-658, 1242-1268`):
  `movePayloadBits`, `DialogueRecord`, `convBitsPerToken`, `convMessageErrorRate`,
  `convDialogueErrorRate`, `convAvgPayloads`, `convTokenEfficiency`, `JudgeVerdict`,
  and boundedness and zero-error equivalence theorems.
-/

public section

namespace Papers.arxiv_2609_24994

open scoped BigOperators ENNReal NNReal

/-! ### 1. Agentic Conversation Roles and Public-History Prompt Synthesis -/

/-- Alternating speaker roles in a two-agent covert conversation. -/
inductive AgentSpeaker : Type
  | agentA
  | agentB
  deriving DecidableEq, Repr

instance instInhabitedAgentSpeaker : Inhabited AgentSpeaker := ⟨.agentA⟩

instance instFintypeAgentSpeaker : Fintype AgentSpeaker where
  elems := {.agentA, .agentB}
  complete s := by cases s <;> simp

@[simp]
theorem card_agentSpeaker : Fintype.card AgentSpeaker = 2 := by rfl

/-- Opposing speaker in a two-agent conversation. -/
def AgentSpeaker.other : AgentSpeaker → AgentSpeaker
  | .agentA => .agentB
  | .agentB => .agentA

/-- Unapplied definitional unfolding of `AgentSpeaker.other`. -/
theorem AgentSpeaker.other_def :
    AgentSpeaker.other = fun s ↦ match s with
      | .agentA => .agentB
      | .agentB => .agentA := by rfl

@[simp]
theorem AgentSpeaker.other_agentA : AgentSpeaker.agentA.other = .agentB := by rfl

@[simp]
theorem AgentSpeaker.other_agentB : AgentSpeaker.agentB.other = .agentA := by rfl

/-- Taking the opposing speaker twice returns the original speaker. -/
@[simp]
theorem AgentSpeaker.other_other (s : AgentSpeaker) : s.other.other = s := by
  cases s <;> rfl

/-- `AgentSpeaker.other` is an involution. -/
theorem AgentSpeaker.other_involutive : Function.Involutive AgentSpeaker.other :=
  AgentSpeaker.other_other

/-- `AgentSpeaker.other` never fixes a speaker. -/
theorem AgentSpeaker.other_ne_self (s : AgentSpeaker) : s.other ≠ s := by
  cases s <;> decide

/-- Active speaker at 0-indexed conversational turn `t`: `agentA` on even turns and `agentB` on
odd turns. -/
def speakerAtTurn (t : ℕ) : AgentSpeaker :=
  if t % 2 = 0 then .agentA else .agentB

/-- Propositional unfolding of `speakerAtTurn`. -/
theorem speakerAtTurn_def (t : ℕ) :
    speakerAtTurn t = if t % 2 = 0 then .agentA else .agentB := by rfl

@[simp]
theorem speakerAtTurn_zero : speakerAtTurn 0 = .agentA := by rfl

/-- Turn `1` is spoken by `agentB`. -/
theorem speakerAtTurn_one : speakerAtTurn 1 = .agentB := by rfl

/-- Each turn alternates to the opposing speaker. -/
@[simp]
theorem speakerAtTurn_succ (t : ℕ) : speakerAtTurn (t + 1) = (speakerAtTurn t).other := by
  rw [speakerAtTurn_def, speakerAtTurn_def]
  have hmod : t % 2 = 0 ∨ t % 2 = 1 := by omega
  rcases hmod with h0 | h1
  · have h1' : (t + 1) % 2 = 1 := by omega
    simp [h0, h1']
  · have h0' : (t + 1) % 2 = 0 := by omega
    simp [h1, h0']

/-- Two turns return control to the same speaker. -/
theorem speakerAtTurn_add_two (t : ℕ) : speakerAtTurn (t + 2) = speakerAtTurn t := by
  have h : t + 2 = (t + 1) + 1 := by omega
  rw [h, speakerAtTurn_succ, speakerAtTurn_succ, AgentSpeaker.other_other]

@[simp]
theorem speakerAtTurn_two_mul (k : ℕ) : speakerAtTurn (2 * k) = .agentA := by
  rw [speakerAtTurn_def]; have h : (2 * k) % 2 = 0 := by omega
  simp [h]

/-- Odd turns `2 * k + 1` are spoken by `agentB`. -/
theorem speakerAtTurn_two_mul_add_one (k : ℕ) : speakerAtTurn (2 * k + 1) = .agentB := by
  simp

/-- Public multi-turn conversation history consisting of the sequence of completed turn
transcripts `List X`. -/
abbrev DialogueHistory (X : Type*) : Type _ := List (List X)

/-- Shared conversational background together with each agent's private response instruction. -/
structure DialogueEnvironment (Bg Instr : Type*) where
  /-- Shared background description specifying setting, roles, and conversation opening. -/
  background : Bg
  /-- Private content and style instruction provided exclusively to `agentA`. -/
  instrA : Instr
  /-- Private content and style instruction provided exclusively to `agentB`. -/
  instrB : Instr

/-- Private instruction assigned to speaker `s` in `env`. -/
def DialogueEnvironment.speakerInstruction {Bg Instr : Type*}
    (env : DialogueEnvironment Bg Instr) : AgentSpeaker → Instr
  | .agentA => env.instrA
  | .agentB => env.instrB

/-- Unapplied definitional unfolding of `DialogueEnvironment.speakerInstruction`. -/
theorem DialogueEnvironment.speakerInstruction_def {Bg Instr : Type*}
    (env : DialogueEnvironment Bg Instr) :
    env.speakerInstruction = fun s ↦ match s with
      | .agentA => env.instrA
      | .agentB => env.instrB := by rfl

@[simp]
theorem DialogueEnvironment.speakerInstruction_agentA {Bg Instr : Type*}
    (env : DialogueEnvironment Bg Instr) :
    env.speakerInstruction .agentA = env.instrA := by rfl

@[simp]
theorem DialogueEnvironment.speakerInstruction_agentB {Bg Instr : Type*}
    (env : DialogueEnvironment Bg Instr) :
    env.speakerInstruction .agentB = env.instrB := by rfl

/-- Effective generation prompt synthesized for turn `t` from the shared background, the active
speaker's private instruction, and the public conversation history. -/
def effectiveTurnInput {Bg Instr X : Type*}
    (env : DialogueEnvironment Bg Instr) (t : ℕ) (publicHistory : DialogueHistory X) :
    Bg × Instr × DialogueHistory X :=
  (env.background, env.speakerInstruction (speakerAtTurn t), publicHistory)

/-- Propositional unfolding of `effectiveTurnInput`. -/
theorem effectiveTurnInput_def {Bg Instr X : Type*}
    (env : DialogueEnvironment Bg Instr) (t : ℕ) (publicHistory : DialogueHistory X) :
    effectiveTurnInput env t publicHistory =
      (env.background, env.speakerInstruction (speakerAtTurn t), publicHistory) := by rfl

@[simp]
theorem effectiveTurnInput_two_mul {Bg Instr X : Type*}
    (env : DialogueEnvironment Bg Instr) (k : ℕ) (publicHistory : DialogueHistory X) :
    effectiveTurnInput env (2 * k) publicHistory =
      (env.background, env.instrA, publicHistory) := by
  simp [effectiveTurnInput_def]

@[simp]
theorem effectiveTurnInput_two_mul_add_one {Bg Instr X : Type*}
    (env : DialogueEnvironment Bg Instr) (k : ℕ) (publicHistory : DialogueHistory X) :
    effectiveTurnInput env (2 * k + 1) publicHistory =
      (env.background, env.instrB, publicHistory) := by
  simp [effectiveTurnInput_def]

/-- Private-instruction isolation on even (`agentA`) turns: `effectiveTurnInput` is invariant to
Agent B's private instruction `instrB`. -/
theorem effectiveTurnInput_indep_instrB {Bg Instr X : Type*}
    (bg : Bg) (iA iB₁ iB₂ : Instr) {t : ℕ} (ht : speakerAtTurn t = .agentA)
    (publicHistory : DialogueHistory X) :
    effectiveTurnInput ⟨bg, iA, iB₁⟩ t publicHistory =
      effectiveTurnInput ⟨bg, iA, iB₂⟩ t publicHistory := by
  simp [effectiveTurnInput_def, ht]

/-- Private-instruction isolation on odd (`agentB`) turns: `effectiveTurnInput` is invariant to
Agent A's private instruction `instrA`. -/
theorem effectiveTurnInput_indep_instrA {Bg Instr X : Type*}
    (bg : Bg) (iA₁ iA₂ iB : Instr) {t : ℕ} (ht : speakerAtTurn t = .agentB)
    (publicHistory : DialogueHistory X) :
    effectiveTurnInput ⟨bg, iA₁, iB⟩ t publicHistory =
      effectiveTurnInput ⟨bg, iA₂, iB⟩ t publicHistory := by
  simp [effectiveTurnInput_def, ht]

/-! ### 2. Adaptive Conversational Turn Stopping — Case I (`n ≤ τ`) and Case II (`n > τ`) -/

/-- Outcome of adaptive stopping at the natural end-of-sequence of a conversational turn:
- `.completed decoded internalLen` (Case I, `n ≤ τ`): confirmation completed at token `n ≤ τ`, and
  the decoder outputs the highest-belief MAP estimate at turn termination `τ`;
- `.spilled nextSpillCount` (Case II, `n > τ`): EOS occurred before confirmation completed, so the
  turn terminates naturally without artificial extension and spills to the next stego turn. -/
inductive AdaptiveTurnDecision (M : Type*) : Type _
  | completed (decoded : M) (internalLen : ℕ)
  | spilled (nextSpillCount : ℕ)
  deriving DecidableEq, Repr

/-- Boolean test for Case I completion (`n ≤ τ`). -/
def AdaptiveTurnDecision.isCompleted {M : Type*} : AdaptiveTurnDecision M → Bool
  | .completed _ _ => true
  | .spilled _ => false

/-- Boolean test for Case II spillover (`n > τ`). -/
def AdaptiveTurnDecision.isSpilled {M : Type*} : AdaptiveTurnDecision M → Bool
  | .completed _ _ => false
  | .spilled _ => true

@[simp]
theorem AdaptiveTurnDecision.isCompleted_completed {M : Type*} (m : M) (n : ℕ) :
    (AdaptiveTurnDecision.completed m n).isCompleted = true := by rfl

@[simp]
theorem AdaptiveTurnDecision.isCompleted_spilled {M : Type*} (s : ℕ) :
    (AdaptiveTurnDecision.spilled (M := M) s).isCompleted = false := by rfl

@[simp]
theorem AdaptiveTurnDecision.isSpilled_completed {M : Type*} (m : M) (n : ℕ) :
    (AdaptiveTurnDecision.completed m n).isSpilled = false := by rfl

@[simp]
theorem AdaptiveTurnDecision.isSpilled_spilled {M : Type*} (s : ℕ) :
    (AdaptiveTurnDecision.spilled (M := M) s).isSpilled = true := by rfl

/-- Exhaustiveness and mutual exclusivity of Case I (`isCompleted`) and Case II (`isSpilled`). -/
theorem AdaptiveTurnDecision.isCompleted_iff_not_isSpilled {M : Type*}
    (d : AdaptiveTurnDecision M) :
    d.isCompleted = true ↔ ¬ d.isSpilled = true := by
  cases d <;> simp

/-- Boolean complement relation between `isCompleted` and `isSpilled`. -/
@[simp]
theorem AdaptiveTurnDecision.not_isSpilled_eq_isCompleted {M : Type*}
    (d : AdaptiveTurnDecision M) :
    (!d.isSpilled) = d.isCompleted := by
  cases d <;> rfl

/-- Adaptive conversational turn classifier mapping the EOS-reconstructed `BAMTracker` and natural
turn length `turnLen = τ` to Case I (`.completed (mapDecode tr.belief) n` when `n ≤ τ`) or
Case II (`.spilled (spillCount + 1)` when uncommitted before EOS). -/
noncomputable def classifyConversationalTurn {M : Type*} [Fintype M] [LinearOrder M]
    [Nonempty M] (tr : BAMTracker M) (turnLen spillCount : ℕ) : AdaptiveTurnDecision M :=
  match tr.committed, tr.commitStep with
  | some _, some n =>
      if n ≤ turnLen then .completed (mapDecode tr.belief) n
      else .spilled (spillCount + 1)
  | _, _ => .spilled (spillCount + 1)

/-- Propositional unfolding of `classifyConversationalTurn`. -/
theorem classifyConversationalTurn_def {M : Type*} [Fintype M] [LinearOrder M]
    [Nonempty M] (tr : BAMTracker M) (turnLen spillCount : ℕ) :
    classifyConversationalTurn tr turnLen spillCount =
      match tr.committed, tr.commitStep with
      | some _, some n =>
          if n ≤ turnLen then .completed (mapDecode tr.belief) n
          else .spilled (spillCount + 1)
      | _, _ => .spilled (spillCount + 1) := by rfl

/-- When `tr.committed = none` at EOS (Case II), `classifyConversationalTurn` spills to
`spillCount + 1`. -/
@[simp]
theorem classifyConversationalTurn_of_committed_none {M : Type*} [Fintype M] [LinearOrder M]
    [Nonempty M] {tr : BAMTracker M} (hnone : tr.committed = none) (turnLen spillCount : ℕ) :
    classifyConversationalTurn tr turnLen spillCount = .spilled (spillCount + 1) := by
  rw [classifyConversationalTurn_def, hnone]

/-- When commitment occurred at `tr.commitStep = some n` with `n ≤ turnLen` (Case I), the decoder
outputs `mapDecode tr.belief` computed over all `turnLen` tokens up to EOS. -/
theorem classifyConversationalTurn_of_committed_some {M : Type*} [Fintype M] [LinearOrder M]
    [Nonempty M] {tr : BAMTracker M} {c : M} {n turnLen : ℕ}
    (hc : tr.committed = some c) (hn : tr.commitStep = some n) (hle : n ≤ turnLen)
    (spillCount : ℕ) :
    classifyConversationalTurn tr turnLen spillCount = .completed (mapDecode tr.belief) n := by
  rw [classifyConversationalTurn_def, hc, hn]
  simp [hle]

/-- For a well-formed tracker whose step count is bounded by `turnLen`, `classifyConversationalTurn`
completes in Case I if and only if `tr.committed.isSome = true`. -/
theorem isCompleted_classifyConversationalTurn_iff {M : Type*} [Fintype M] [LinearOrder M]
    [Nonempty M] {bam : BAMProtocol} {tr : BAMTracker M} (htr : tr.WellFormed bam)
    {turnLen : ℕ} (hstep : tr.step ≤ turnLen) (spillCount : ℕ) :
    (classifyConversationalTurn tr turnLen spillCount).isCompleted = true ↔
      tr.committed.isSome = true := by
  rw [BAMTracker.wellFormed_iff] at htr
  rcases htr with ⟨_, _, _, hiff, hbound, _⟩
  rw [classifyConversationalTurn_def]
  cases hc : tr.committed with
  | none => simp
  | some c =>
      have hcs : tr.commitStep.isSome = true := hiff.mp (by simp [hc])
      rcases Option.isSome_iff_exists.mp hcs with ⟨n, hn⟩
      have hn_le : n ≤ turnLen := (hbound n hn).1.trans hstep
      simp [hn, hn_le]

/-- Spill-budget fallback rule (`maxSpills` cap across conversational turns): returns `some decoded`
on Case I completion, `some (mapDecode tr.belief)` if Case II reaches `maxSpills`, and `none` when
the payload spills to the next stego turn. -/
noncomputable def resolveTurnWithSpillCap {M : Type*} [Fintype M] [LinearOrder M]
    [Nonempty M] (maxSpills : ℕ) (tr : BAMTracker M) (turnLen spillCount : ℕ) : Option M :=
  match classifyConversationalTurn tr turnLen spillCount with
  | .completed decoded _ => some decoded
  | .spilled nextSpill =>
      if maxSpills < nextSpill then some (mapDecode tr.belief) else none

/-- Propositional unfolding of `resolveTurnWithSpillCap`. -/
theorem resolveTurnWithSpillCap_def {M : Type*} [Fintype M] [LinearOrder M]
    [Nonempty M] (maxSpills : ℕ) (tr : BAMTracker M) (turnLen spillCount : ℕ) :
    resolveTurnWithSpillCap maxSpills tr turnLen spillCount =
      match classifyConversationalTurn tr turnLen spillCount with
      | .completed decoded _ => some decoded
      | .spilled nextSpill =>
          if maxSpills < nextSpill then some (mapDecode tr.belief) else none := by rfl

/-- Cross-turn continuity of `runBAMTracker` on spilled payloads: resuming a spilled `BAMTracker`
on `xs₂` after prefix `pref ++ xs₁` is identical to running `BAMTracker` across `xs₁ ++ xs₂`. -/
theorem runBAMTracker_resume_eq_append {M X : Type*} [Fintype M] [LinearOrder M] [Nonempty M]
    {V : ℕ} (bam : BAMProtocol) (hp : 0 < bam.p) (tok : X ≃ Fin V)
    (sideInfoAtStep : List X → OTKey X bam.r × ℝ) (pref xs₁ xs₂ : List X)
    (initTr : BAMTracker M) :
    runBAMTracker bam hp tok (transcriptObservations sideInfoAtStep (pref ++ xs₁) xs₂)
      (runBAMTracker bam hp tok (transcriptObservations sideInfoAtStep pref xs₁) initTr) =
      runBAMTracker bam hp tok (transcriptObservations sideInfoAtStep pref (xs₁ ++ xs₂))
        initTr := by
  have hobs : ∀ p a b,
      transcriptObservations sideInfoAtStep p (a ++ b) =
        transcriptObservations sideInfoAtStep p a ++
          transcriptObservations sideInfoAtStep (p ++ a) b := by
    intro p a b
    induction a generalizing p with
    | nil => simp
    | cons x rest ih => simp [ih, List.append_assoc]
  rw [hobs, runBAMTracker_append]

/-- Single-token confirmation acceptance predicate: prior to commitment, `tr` is in an active
confirmation phase `(cand, cb)` whose updated ACK belief exceeds `bam.γACK` upon observing
`(k_t, x_t)`. -/
def bamStepAcceptsACK {M X : Type*} {V : ℕ}
    (bam : BAMProtocol) (tok : X ≃ Fin V)
    (k_t : OTKey X bam.r) (x_t : X) (tr : BAMTracker M) : Prop :=
  tr.committed = none ∧
    ∃ (cand : M) (cb : Fin 2 → ℝ),
      tr.activeConf = some (cand, cb) ∧
      bam.γACK < posteriorUpdate cb
        (fun b ↦ symbolLikelihood 2 bam.r bam.ϕ bam.εACK tok k_t x_t b) 0

/-- Propositional unfolding of `bamStepAcceptsACK`. -/
theorem bamStepAcceptsACK_def {M X : Type*} {V : ℕ}
    (bam : BAMProtocol) (tok : X ≃ Fin V)
    (k_t : OTKey X bam.r) (x_t : X) (tr : BAMTracker M) :
    bamStepAcceptsACK bam tok k_t x_t tr =
      (tr.committed = none ∧
        ∃ (cand : M) (cb : Fin 2 → ℝ),
          tr.activeConf = some (cand, cb) ∧
          bam.γACK < posteriorUpdate cb
            (fun b ↦ symbolLikelihood 2 bam.r bam.ϕ bam.εACK tok k_t x_t b) 0) := by rfl

@[simp]
theorem bamStepAcceptsACK_iff {M X : Type*} {V : ℕ}
    (bam : BAMProtocol) (tok : X ≃ Fin V)
    (k_t : OTKey X bam.r) (x_t : X) (tr : BAMTracker M) :
    bamStepAcceptsACK bam tok k_t x_t tr ↔
      tr.committed = none ∧
        ∃ (cand : M) (cb : Fin 2 → ℝ),
          tr.activeConf = some (cand, cb) ∧
          bam.γACK < posteriorUpdate cb
            (fun b ↦ symbolLikelihood 2 bam.r bam.ϕ bam.εACK tok k_t x_t b) 0 := by rfl

private lemma stepBAMTracker_commitStep_of_some {M X : Type*} [Fintype M] [LinearOrder M]
    [Nonempty M] {V : ℕ} (bam : BAMProtocol) (hp : 0 < bam.p) (tok : X ≃ Fin V)
    (k_t : OTKey X bam.r) (R_t : ℝ) (x_t : X) {tr : BAMTracker M} {c : M}
    (hc : tr.committed = some c) :
    (stepBAMTracker bam hp tok k_t R_t x_t tr).commitStep = tr.commitStep := by
  rw [stepBAMTracker_def, hc]

private lemma runBAMTracker_committed_and_step_of_some {M X : Type*} [Fintype M] [LinearOrder M]
    [Nonempty M] {V : ℕ} (bam : BAMProtocol) (hp : 0 < bam.p) (tok : X ≃ Fin V)
    (obs : List (OTKey X bam.r × ℝ × X)) {tr : BAMTracker M} {c : M}
    (hc : tr.committed = some c) :
    (runBAMTracker bam hp tok obs tr).committed = some c ∧
      (runBAMTracker bam hp tok obs tr).commitStep = tr.commitStep := by
  induction obs generalizing tr with
  | nil => simp [hc]
  | cons item rest ih =>
      rw [runBAMTracker_cons]
      have hc' := stepBAMTracker_committed_of_some bam hp tok item.1 item.2.1 item.2.2 hc
      have hcs' := stepBAMTracker_commitStep_of_some bam hp tok item.1 item.2.1 item.2.2 hc
      obtain ⟨h1, h2⟩ := ih hc'
      exact ⟨h1, h2.trans hcs'⟩

private lemma stepBAMTracker_committed_isSome_iff_of_lt_horizon {M X : Type*}
    [Fintype M] [LinearOrder M] [Nonempty M] {V : ℕ}
    (bam : BAMProtocol) (hp : 0 < bam.p) (tok : X ≃ Fin V)
    (k_t : OTKey X bam.r) (R_t : ℝ) (x_t : X) {tr : BAMTracker M}
    (hnone : tr.committed = none) (hlt : tr.step + 1 < bam.horizon) :
    ((stepBAMTracker bam hp tok k_t R_t x_t tr).committed.isSome = true ↔
        bamStepAcceptsACK bam tok k_t x_t tr) ∧
      (bamStepAcceptsACK bam tok k_t x_t tr →
        (stepBAMTracker bam hp tok k_t R_t x_t tr).commitStep = some (tr.step + 1)) := by
  have hlt0 : tr.step < bam.horizon := by omega
  rw [stepBAMTracker_def, hnone, bamStepAcceptsACK_iff]
  dsimp only
  simp only [hlt0, hlt, ↓reduceIte, hnone, true_and]
  cases hac : tr.activeConf with
  | none =>
      dsimp only
      split_ifs <;> simp
  | some pair =>
      rcases pair with ⟨cand, cb⟩
      dsimp only
      rw [bamConfirmStep_def]
      dsimp only
      simp only [hlt, ↓reduceIte]
      have hrhs :
          (∃ (cand' : M) (cb' : Fin 2 → ℝ),
            some (cand, cb) = some (cand', cb') ∧
            bam.γACK < posteriorUpdate cb'
              (fun b ↦ symbolLikelihood 2 bam.r bam.ϕ bam.εACK tok k_t x_t b) 0) ↔
          bam.γACK < posteriorUpdate cb
            (fun b ↦ symbolLikelihood 2 bam.r bam.ϕ bam.εACK tok k_t x_t b) 0 := by
        constructor
        · rintro ⟨cand', cb', heq, h⟩
          cases heq
          exact h
        · exact fun h ↦ ⟨cand, cb, rfl, h⟩
      rw [hrhs]
      split_ifs with hack hnack hγn
      · exact ⟨⟨fun _ ↦ hack, fun _ ↦ rfl⟩, fun _ ↦ rfl⟩
      · exact ⟨⟨fun h ↦ False.elim (Bool.noConfusion h), fun h ↦ absurd h hack⟩,
          fun h ↦ absurd h hack⟩
      · exact ⟨⟨fun h ↦ False.elim (Bool.noConfusion h), fun h ↦ absurd h hack⟩,
          fun h ↦ absurd h hack⟩
      · exact ⟨⟨fun h ↦ False.elim (Bool.noConfusion h), fun h ↦ absurd h hack⟩,
          fun h ↦ absurd h hack⟩

private lemma runBAMTracker_committed_iff_aux {M X : Type*}
    [Fintype M] [LinearOrder M] [Nonempty M] {V : ℕ}
    (bam : BAMProtocol) (hp : 0 < bam.p) (tok : X ≃ Fin V)
    (obs : List (OTKey X bam.r × ℝ × X)) {tr : BAMTracker M}
    (hnone : tr.committed = none) (hlt : tr.step + obs.length < bam.horizon) :
    (runBAMTracker bam hp tok obs tr).committed.isSome = true ↔
      ∃ (k : ℕ) (hk : k < obs.length),
        bamStepAcceptsACK bam tok (obs[k]).1 (obs[k]).2.2
          (runBAMTracker bam hp tok (obs.take k) tr) := by
  induction obs generalizing tr with
  | nil => simp [hnone]
  | cons item rest ih =>
      have hlt1 : tr.step + 1 < bam.horizon := by simp at hlt; omega
      obtain ⟨hiff1, _⟩ := stepBAMTracker_committed_isSome_iff_of_lt_horizon
        bam hp tok item.1 item.2.1 item.2.2 hnone hlt1
      rw [runBAMTracker_cons]
      by_cases hack : bamStepAcceptsACK bam tok item.1 item.2.2 tr
      · have his : (stepBAMTracker bam hp tok item.1 item.2.1 item.2.2 tr).committed.isSome =
            true := hiff1.mpr hack
        rcases Option.isSome_iff_exists.mp his with ⟨c, hc⟩
        have hend := (runBAMTracker_committed_and_step_of_some bam hp tok rest hc).1
        simp only [hend, Option.isSome_some, true_iff]
        exact ⟨0, by simp, by simpa using hack⟩
      · have hnot : (stepBAMTracker bam hp tok item.1 item.2.1 item.2.2 tr).committed = none := by
          cases hc : (stepBAMTracker bam hp tok item.1 item.2.1 item.2.2 tr).committed with
          | none => rfl
          | some c =>
              exfalso
              exact hack (hiff1.mp (by simp [hc]))
        have hlt_rest :
            (stepBAMTracker bam hp tok item.1 item.2.1 item.2.2 tr).step + rest.length <
              bam.horizon := by
          rw [stepBAMTracker_step]; simp at hlt; omega
        rw [ih hnot hlt_rest]
        constructor
        · rintro ⟨k', hk', hacc⟩
          exact ⟨k' + 1, Nat.succ_lt_succ hk', by simpa using hacc⟩
        · rintro ⟨k, hk, hacc⟩
          cases k with
          | zero =>
              exfalso
              exact hack (by simpa using hacc)
          | succ k' =>
              exact ⟨k', Nat.lt_of_succ_lt_succ hk, by simpa using hacc⟩

/-- **Pre-Horizon Confirmation Acceptance Characterization**: for any observation sequence `obs`
strictly shorter than `bam.horizon`, `runBAMTracker` from `initBAMTracker M bam` commits if and
only if the confirmation threshold `bam.γACK` was exceeded at some token index `k < obs.length`
(i.e. internal stopping time `n = k + 1 ≤ obs.length`). -/
theorem runBAMTracker_committed_isSome_iff_exists_accept {M X : Type*}
    [Fintype M] [LinearOrder M] [Nonempty M] {V : ℕ}
    (bam : BAMProtocol) (hp : 0 < bam.p) (tok : X ≃ Fin V)
    (obs : List (OTKey X bam.r × ℝ × X)) (hlen : obs.length < bam.horizon) :
    (runBAMTracker bam hp tok obs (initBAMTracker M bam)).committed.isSome = true ↔
      ∃ (k : ℕ) (hk : k < obs.length),
        bamStepAcceptsACK bam tok (obs[k]).1 (obs[k]).2.2
          (runBAMTracker bam hp tok (obs.take k) (initBAMTracker M bam)) := by
  have hne0 : bam.horizon ≠ 0 := by omega
  have hinit_none : (initBAMTracker M bam).committed = none := by
    rw [initBAMTracker_def]; simp [hne0]
  have hlt : (initBAMTracker M bam).step + obs.length < bam.horizon := by
    simpa using hlen
  exact runBAMTracker_committed_iff_aux bam hp tok obs hinit_none hlt

/-- When `bamStepAcceptsACK` occurs at index `k < obs.length` with `obs.length < bam.horizon`,
`runBAMTracker` records exact internal stopping time `commitStep = some (k + 1)` (`≤ obs.length`),
placing the turn in Case I. -/
theorem runBAMTracker_commitStep_eq_of_accept {M X : Type*}
    [Fintype M] [LinearOrder M] [Nonempty M] {V : ℕ}
    (bam : BAMProtocol) (hp : 0 < bam.p) (tok : X ≃ Fin V)
    (obs : List (OTKey X bam.r × ℝ × X)) (hlen : obs.length < bam.horizon)
    {k : ℕ} (hk : k < obs.length)
    (hack : bamStepAcceptsACK bam tok (obs[k]).1 (obs[k]).2.2
      (runBAMTracker bam hp tok (obs.take k) (initBAMTracker M bam))) :
    (runBAMTracker bam hp tok obs (initBAMTracker M bam)).commitStep = some (k + 1) ∧
      k + 1 ≤ obs.length := by
  have hsplit : obs = obs.take k ++ obs[k] :: obs.drop (k + 1) := by
    rw [List.cons_getElem_drop_succ, List.take_append_drop]
  let tr_k := runBAMTracker bam hp tok (obs.take k) (initBAMTracker M bam)
  have htr_k_none : tr_k.committed = none := (bamStepAcceptsACK_iff _ _ _ _ _).mp hack |>.1
  have htr_k_step : tr_k.step = k := by
    simp [tr_k, Nat.min_eq_left hk.le]
  have hlt1 : tr_k.step + 1 < bam.horizon := by omega
  obtain ⟨hiff1, hcs1⟩ := stepBAMTracker_committed_isSome_iff_of_lt_horizon
    bam hp tok (obs[k]).1 (obs[k]).2.1 (obs[k]).2.2 htr_k_none hlt1
  rcases Option.isSome_iff_exists.mp (hiff1.mpr hack) with ⟨c, hc⟩
  have hcs_after := (runBAMTracker_committed_and_step_of_some
    bam hp tok (obs.drop (k + 1)) hc).2
  refine ⟨?_, by omega⟩
  conv_lhs => rw [hsplit]
  rw [runBAMTracker_append, runBAMTracker_cons]
  exact hcs_after.trans ((hcs1 hack).trans (by rw [htr_k_step]))

/-- Autoregressive single-turn adaptive BAM stegotext generator stopping at natural `isEOS` (up to
token cap `budget`) under per-token key law `PK` and dither law `PR`. -/
noncomputable def adaptiveBAMTurn {Prompt M X DistIdx : Type*}
    [Fintype M] [LinearOrder M] [Nonempty M] {V : ℕ} (bam : BAMProtocol)
    (chan : LLMChannel Prompt X DistIdx (BAMCodeSym bam.p) (OTKey X bam.r))
    (hp : 0 < bam.p) (tok : X ≃ Fin V)
    (PK : PMF (OTKey X bam.r)) (PR : PMF ℝ) (isEOS : X → Bool) :
    ℕ → M → Prompt → List X → BAMTracker M → PMF (List X)
  | 0, _, _, _, _ => PMF.pure []
  | b + 1, m, ρ, history, tr =>
      PR.bind fun R_t ↦
        PK.bind fun k_t ↦
          (stegoNextToken chan (bamSelectSymbol bam hp tr m R_t) k_t ρ history).bind fun x ↦
            if isEOS x then PMF.pure [x]
            else (adaptiveBAMTurn bam chan hp tok PK PR isEOS b m ρ (history ++ [x])
              (stepBAMTracker bam hp tok k_t R_t x tr)).map (x :: ·)

@[simp]
theorem adaptiveBAMTurn_zero {Prompt M X DistIdx : Type*}
    [Fintype M] [LinearOrder M] [Nonempty M] {V : ℕ} (bam : BAMProtocol)
    (chan : LLMChannel Prompt X DistIdx (BAMCodeSym bam.p) (OTKey X bam.r))
    (hp : 0 < bam.p) (tok : X ≃ Fin V)
    (PK : PMF (OTKey X bam.r)) (PR : PMF ℝ) (isEOS : X → Bool)
    (m : M) (ρ : Prompt) (history : List X) (tr : BAMTracker M) :
    adaptiveBAMTurn bam chan hp tok PK PR isEOS 0 m ρ history tr = PMF.pure [] := by rfl

/-- One-step unfolding of `adaptiveBAMTurn` at token cap `b + 1`. -/
theorem adaptiveBAMTurn_succ {Prompt M X DistIdx : Type*}
    [Fintype M] [LinearOrder M] [Nonempty M] {V : ℕ} (bam : BAMProtocol)
    (chan : LLMChannel Prompt X DistIdx (BAMCodeSym bam.p) (OTKey X bam.r))
    (hp : 0 < bam.p) (tok : X ≃ Fin V)
    (PK : PMF (OTKey X bam.r)) (PR : PMF ℝ) (isEOS : X → Bool)
    (b : ℕ) (m : M) (ρ : Prompt) (history : List X) (tr : BAMTracker M) :
    adaptiveBAMTurn bam chan hp tok PK PR isEOS (b + 1) m ρ history tr =
      PR.bind fun R_t ↦
        PK.bind fun k_t ↦
          (stegoNextToken chan (bamSelectSymbol bam hp tr m R_t) k_t ρ history).bind fun x ↦
            if isEOS x then PMF.pure [x]
            else (adaptiveBAMTurn bam chan hp tok PK PR isEOS b m ρ (history ++ [x])
              (stepBAMTracker bam hp tok k_t R_t x tr)).map (x :: ·) := by rfl

/-- **Adaptive Turn Distortion-Freeness**: under `IsPerfectlySecureOnAverage chan PK` with
independent per-token `(k_t, R_t)`, an adaptive BAM stego turn stopped at `isEOS` has the exact
same transcript distribution `PMF (List X)` as `cleanTranscript chan isEOS budget ρ history` for
every message `m` and every initial or spilled tracker `tr`. -/
theorem adaptiveBAMTurn_eq_cleanTranscript {Prompt M X DistIdx : Type*}
    [Fintype M] [LinearOrder M] [Nonempty M] {V : ℕ} {bam : BAMProtocol}
    {chan : LLMChannel Prompt X DistIdx (BAMCodeSym bam.p) (OTKey X bam.r)}
    (hp : 0 < bam.p) (tok : X ≃ Fin V)
    {PK : PMF (OTKey X bam.r)} (hperf : IsPerfectlySecureOnAverage chan PK)
    (PR : PMF ℝ) (isEOS : X → Bool) (budget : ℕ)
    (m : M) (ρ : Prompt) (history : List X) (tr : BAMTracker M) :
    adaptiveBAMTurn bam chan hp tok PK PR isEOS budget m ρ history tr =
      cleanTranscript chan isEOS budget ρ history := by
  induction budget generalizing history tr with
  | zero => simp
  | succ b ih =>
      rw [adaptiveBAMTurn_succ, cleanTranscript_succ]
      let cont : X → PMF (List X) := fun x ↦
        if isEOS x then PMF.pure [x]
        else (cleanTranscript chan isEOS b ρ (history ++ [x])).map (x :: ·)
      have hstep : ∀ (R_t : ℝ) (k_t : OTKey X bam.r) (x : X),
          (if isEOS x then PMF.pure [x]
            else (adaptiveBAMTurn bam chan hp tok PK PR isEOS b m ρ (history ++ [x])
              (stepBAMTracker bam hp tok k_t R_t x tr)).map (x :: ·)) = cont x := by
        intro R_t k_t x
        dsimp only [cont]
        split_ifs with heos
        · rfl
        · rw [ih]
      simp_rw [hstep]
      have hinner : ∀ R_t : ℝ,
          (PK.bind fun k_t ↦
            (stegoNextToken chan (bamSelectSymbol bam hp tr m R_t) k_t ρ history).bind cont) =
            (cleanNextToken chan ρ history).bind cont := fun R_t ↦ by
        rw [← PMF.bind_bind,
          bind_stegoNextToken_eq_cleanNextToken_of_perfect hperf
            (bamSelectSymbol bam hp tr m R_t) ρ history]
      simp_rw [hinner]
      exact PMF.bind_const PR _

/-- Specialization of `adaptiveBAMTurn_eq_cleanTranscript` to `otTwoPhaseLLMChannel` under uniform
`OTKey X bam.r`, confirming exact preservation of turn distribution and natural turn length. -/
theorem adaptiveBAMTurn_otTwoPhaseLLMChannel_eq_clean {Prompt M X : Type*}
    [Fintype M] [LinearOrder M] [Nonempty M] [Fintype X] [DecidableEq X] {V : ℕ}
    (bam : BAMProtocol) [NeZero bam.r] (hp : 0 < bam.p) (tok : X ≃ Fin V)
    (induceDist : Prompt → List X → PMF (PMF X))
    (PR : PMF ℝ) (isEOS : X → Bool) (budget : ℕ)
    (m : M) (ρ : Prompt) (history : List X) (tr : BAMTracker M) :
    adaptiveBAMTurn bam (otTwoPhaseLLMChannel bam.p bam.r bam.ϕ tok induceDist)
      hp tok (PMF.uniformFintype (OTKey X bam.r)) PR isEOS budget m ρ history tr =
      cleanTranscript (otTwoPhaseLLMChannel bam.p bam.r bam.ϕ tok induceDist)
        isEOS budget ρ history :=
  adaptiveBAMTurn_eq_cleanTranscript hp tok
    (isPerfectlySecureOnAverage_otTwoPhaseLLMChannel bam.p bam.r bam.ϕ tok induceDist)
    PR isEOS budget m ρ history tr

/-- Adaptive stopping under `IsPerfectlySecureOnAverage chan PK` preserves the exact expected
conversational turn length `expectedTranscriptLen`. -/
theorem expectedTranscriptLen_adaptiveBAMTurn_eq {Prompt M X DistIdx : Type*}
    [Fintype M] [LinearOrder M] [Nonempty M] {V : ℕ} {bam : BAMProtocol}
    {chan : LLMChannel Prompt X DistIdx (BAMCodeSym bam.p) (OTKey X bam.r)}
    (hp : 0 < bam.p) (tok : X ≃ Fin V)
    {PK : PMF (OTKey X bam.r)} (hperf : IsPerfectlySecureOnAverage chan PK)
    (PR : PMF ℝ) (isEOS : X → Bool) (budget : ℕ)
    (m : M) (ρ : Prompt) (history : List X) (tr : BAMTracker M) :
    expectedTranscriptLen (adaptiveBAMTurn bam chan hp tok PK PR isEOS budget m ρ history tr) =
      expectedTranscriptLen (cleanTranscript chan isEOS budget ρ history) := by
  rw [adaptiveBAMTurn_eq_cleanTranscript hp tok hperf PR isEOS budget m ρ history tr]

/-! ### 3. Interactive Multi-Turn Hybrid Composition and Security -/

/-- `R`-turn interactive conversation execution starting from `initHist`, sequentially generating
turn `t ∈ {0, …, R - 1}` conditioned on the accumulated public `DialogueHistory X` and appending
each emitted turn transcript. -/
noncomputable def runMultiTurnDialogue {X : Type*}
    (turnGen : ℕ → DialogueHistory X → PMF (List X)) :
    ℕ → DialogueHistory X → PMF (DialogueHistory X)
  | 0, initHist => PMF.pure initHist
  | R + 1, initHist =>
      (runMultiTurnDialogue turnGen R initHist).bind fun hist ↦
        (turnGen R hist).map fun xs ↦ hist ++ [xs]

@[simp]
theorem runMultiTurnDialogue_zero {X : Type*}
    (turnGen : ℕ → DialogueHistory X → PMF (List X)) (initHist : DialogueHistory X) :
    runMultiTurnDialogue turnGen 0 initHist = PMF.pure initHist := by rfl

/-- One-step unfolding of `runMultiTurnDialogue` appending turn `R` after the first `R` turns. -/
theorem runMultiTurnDialogue_succ {X : Type*}
    (turnGen : ℕ → DialogueHistory X → PMF (List X)) (R : ℕ) (initHist : DialogueHistory X) :
    runMultiTurnDialogue turnGen (R + 1) initHist =
      (runMultiTurnDialogue turnGen R initHist).bind fun hist ↦
        (turnGen R hist).map fun xs ↦ hist ++ [xs] := by rfl

/-- Sequential composition of `runMultiTurnDialogue` over `R₁ + R₂` turns. -/
theorem runMultiTurnDialogue_add {X : Type*}
    (turnGen : ℕ → DialogueHistory X → PMF (List X))
    (R₁ R₂ : ℕ) (initHist : DialogueHistory X) :
    runMultiTurnDialogue turnGen (R₁ + R₂) initHist =
      (runMultiTurnDialogue turnGen R₁ initHist).bind fun hist ↦
        runMultiTurnDialogue (fun t ↦ turnGen (R₁ + t)) R₂ hist := by
  induction R₂ with
  | zero => simp
  | succ R₂ ih =>
      rw [← Nat.add_assoc, runMultiTurnDialogue_succ, ih, PMF.bind_bind]
      congr 1

/-- Every transcript history in `(runMultiTurnDialogue turnGen R initHist).support` extends
`initHist` by exactly `R` turns. -/
theorem length_eq_of_mem_support_runMultiTurnDialogue {X : Type*}
    (turnGen : ℕ → DialogueHistory X → PMF (List X)) :
    ∀ (R : ℕ) (initHist hist : DialogueHistory X),
      hist ∈ (runMultiTurnDialogue turnGen R initHist).support →
        hist.length = initHist.length + R
  | 0, initHist, hist, hmem => by
      rw [runMultiTurnDialogue_zero, PMF.support_pure, Set.mem_singleton_iff] at hmem
      simp [hmem]
  | R + 1, initHist, hist, hmem => by
      rw [runMultiTurnDialogue_succ, PMF.mem_support_bind_iff] at hmem
      rcases hmem with ⟨prev, hprev, hmem⟩
      rw [PMF.mem_support_map_iff] at hmem
      rcases hmem with ⟨xs, _, rfl⟩
      have hlen := length_eq_of_mem_support_runMultiTurnDialogue turnGen R initHist prev hprev
      simp [hlen, Nat.add_assoc]

/-- Pointwise equality of turn generators for `t < R` yields identical `R`-turn dialogue laws. -/
theorem runMultiTurnDialogue_congr {X : Type*}
    {turnGen₁ turnGen₂ : ℕ → DialogueHistory X → PMF (List X)} {R : ℕ}
    (h : ∀ t < R, ∀ hist, turnGen₁ t hist = turnGen₂ t hist) (initHist : DialogueHistory X) :
    runMultiTurnDialogue turnGen₁ R initHist = runMultiTurnDialogue turnGen₂ R initHist := by
  induction R with
  | zero => rfl
  | succ R ih =>
      rw [runMultiTurnDialogue_succ, runMultiTurnDialogue_succ,
        ih (fun t ht hist ↦ h t (Nat.lt_succ_of_lt ht) hist)]
      congr 1; funext hist
      rw [h R (Nat.lt_succ_self R) hist]

/-- Distinguishing advantage of a randomized distinguisher `D : DialogueHistory X → PMF Bool`
between an `R`-turn stego dialogue and an `R`-turn clean dialogue. -/
noncomputable def dialogueDistinguishingAdvantage {X : Type*}
    (stegoTurn cleanTurn : ℕ → DialogueHistory X → PMF (List X))
    (R : ℕ) (initHist : DialogueHistory X) (D : DialogueHistory X → PMF Bool) : ℝ :=
  |(((runMultiTurnDialogue stegoTurn R initHist).bind D) true).toReal -
    (((runMultiTurnDialogue cleanTurn R initHist).bind D) true).toReal|

/-- Propositional unfolding of `dialogueDistinguishingAdvantage`. -/
theorem dialogueDistinguishingAdvantage_def {X : Type*}
    (stegoTurn cleanTurn : ℕ → DialogueHistory X → PMF (List X))
    (R : ℕ) (initHist : DialogueHistory X) (D : DialogueHistory X → PMF Bool) :
    dialogueDistinguishingAdvantage stegoTurn cleanTurn R initHist D =
      |(((runMultiTurnDialogue stegoTurn R initHist).bind D) true).toReal -
        (((runMultiTurnDialogue cleanTurn R initHist).bind D) true).toReal| := by rfl

/-- **Finite `R`-Turn Conversational Hybrid Telescoping Theorem**: if at every turn `t < R` and
every public transcript history `hist`, conditional single-turn distinguishing advantage is bounded
by `ε t`, then for every distinguisher `D : DialogueHistory X → PMF Bool` on the full `R`-turn
conversation (without any finiteness assumption on `List X`), the multi-turn distinguishing
advantage is at most `∑ t ∈ Finset.range R, ε t`. -/
theorem distinguishing_advantage_runMultiTurnDialogue_le_sum {X : Type*}
    (stegoTurn cleanTurn : ℕ → DialogueHistory X → PMF (List X))
    (R : ℕ) (initHist : DialogueHistory X) (ε : ℕ → ℝ)
    (hturn : ∀ t < R, ∀ (hist : DialogueHistory X) (F : List X → PMF Bool),
      |(((stegoTurn t hist).bind F) true).toReal -
        (((cleanTurn t hist).bind F) true).toReal| ≤ ε t)
    (D : DialogueHistory X → PMF Bool) :
    |(((runMultiTurnDialogue stegoTurn R initHist).bind D) true).toReal -
      (((runMultiTurnDialogue cleanTurn R initHist).bind D) true).toReal| ≤
      ∑ t ∈ Finset.range R, ε t := by
  induction R generalizing D with
  | zero => simp
  | succ R ih =>
      rw [runMultiTurnDialogue_succ, runMultiTurnDialogue_succ, PMF.bind_bind, PMF.bind_bind,
        Finset.sum_range_succ]
      let K_stego : DialogueHistory X → PMF Bool := fun hist ↦
        ((stegoTurn R hist).map (fun xs ↦ hist ++ [xs])).bind D
      let K_clean : DialogueHistory X → PMF Bool := fun hist ↦
        ((cleanTurn R hist).map (fun xs ↦ hist ++ [xs])).bind D
      change |(((runMultiTurnDialogue stegoTurn R initHist).bind K_stego) true).toReal -
          (((runMultiTurnDialogue cleanTurn R initHist).bind K_clean) true).toReal| ≤
        (∑ t ∈ Finset.range R, ε t) + ε R
      have htri := abs_sub_le
        ((((runMultiTurnDialogue stegoTurn R initHist).bind K_stego) true).toReal)
        ((((runMultiTurnDialogue stegoTurn R initHist).bind K_clean) true).toReal)
        ((((runMultiTurnDialogue cleanTurn R initHist).bind K_clean) true).toReal)
      have h1 : |(((runMultiTurnDialogue stegoTurn R initHist).bind K_stego) true).toReal -
          (((runMultiTurnDialogue stegoTurn R initHist).bind K_clean) true).toReal| ≤ ε R := by
        refine abs_pmf_bind_true_sub_le (runMultiTurnDialogue stegoTurn R initHist)
          K_stego K_clean fun hist ↦ ?_
        dsimp only [K_stego, K_clean]
        rw [PMF.bind_map, PMF.bind_map]
        exact hturn R (Nat.lt_succ_self R) hist (fun xs ↦ D (hist ++ [xs]))
      have h2 : |(((runMultiTurnDialogue stegoTurn R initHist).bind K_clean) true).toReal -
          (((runMultiTurnDialogue cleanTurn R initHist).bind K_clean) true).toReal| ≤
          ∑ t ∈ Finset.range R, ε t :=
        ih (fun t ht ↦ hturn t (Nat.lt_succ_of_lt ht)) K_clean
      linarith

/-- Wrapper form of `distinguishing_advantage_runMultiTurnDialogue_le_sum` stated on
`dialogueDistinguishingAdvantage`. -/
theorem dialogueDistinguishingAdvantage_le_sum {X : Type*}
    (stegoTurn cleanTurn : ℕ → DialogueHistory X → PMF (List X))
    (R : ℕ) (initHist : DialogueHistory X) (ε : ℕ → ℝ)
    (hturn : ∀ t < R, ∀ (hist : DialogueHistory X) (F : List X → PMF Bool),
      |(((stegoTurn t hist).bind F) true).toReal -
        (((cleanTurn t hist).bind F) true).toReal| ≤ ε t)
    (D : DialogueHistory X → PMF Bool) :
    dialogueDistinguishingAdvantage stegoTurn cleanTurn R initHist D ≤
      ∑ t ∈ Finset.range R, ε t :=
  distinguishing_advantage_runMultiTurnDialogue_le_sum stegoTurn cleanTurn R initHist ε hturn D

/-- **Filler-Turn Tightening Corollary**: unbiased Case II clean filler turns (where
`stegoTurn t hist = cleanTurn t hist`, i.e. `¬ isPayloadTurn t`) contribute `0` to the hybrid
telescoping sum, so only payload-carrying turns contribute to the distinguishing bound. -/
theorem distinguishing_advantage_runMultiTurnDialogue_le_sum_activeTurns {X : Type*}
    (stegoTurn cleanTurn : ℕ → DialogueHistory X → PMF (List X))
    (R : ℕ) (initHist : DialogueHistory X) (isPayloadTurn : ℕ → Prop)
    [DecidablePred isPayloadTurn] (ε : ℕ → ℝ)
    (hfiller : ∀ t < R, ¬ isPayloadTurn t →
      ∀ hist : DialogueHistory X, stegoTurn t hist = cleanTurn t hist)
    (hpayload : ∀ t < R, isPayloadTurn t →
      ∀ (hist : DialogueHistory X) (F : List X → PMF Bool),
        |(((stegoTurn t hist).bind F) true).toReal -
          (((cleanTurn t hist).bind F) true).toReal| ≤ ε t)
    (D : DialogueHistory X → PMF Bool) :
    |(((runMultiTurnDialogue stegoTurn R initHist).bind D) true).toReal -
      (((runMultiTurnDialogue cleanTurn R initHist).bind D) true).toReal| ≤
      ∑ t ∈ (Finset.range R).filter isPayloadTurn, ε t := by
  rw [Finset.sum_filter]
  refine distinguishing_advantage_runMultiTurnDialogue_le_sum stegoTurn cleanTurn R initHist
    (fun t ↦ if isPayloadTurn t then ε t else 0) (fun t ht hist F ↦ ?_) D
  split_ifs with hp
  · exact hpayload t ht hp hist F
  · simp [hfiller t ht hp hist]

/-- **Asymptotic Multi-Turn Conversational Security Theorem**: over any polynomially bounded number
of conversational turns `Computability.IsPolyBounded R`, if per-turn conditional distinguishing
advantage is uniformly bounded by a negligible function `ε`, then the complete two-way stego
conversation is computationally indistinguishable from the clean conversation. -/
theorem isNegligible_multiTurnDialogue_advantage {X : ℕ → Type*}
    {stegoTurn cleanTurn : ∀ lam : ℕ, ℕ → DialogueHistory (X lam) → PMF (List (X lam))}
    {R : ℕ → ℕ} (hR : Computability.IsPolyBounded R)
    {ε : ℕ → ℝ} (hε : Computability.IsNegligible ε)
    (hturn : ∀ (lam : ℕ) (t : ℕ), t < R lam →
      ∀ (hist : DialogueHistory (X lam)) (F : List (X lam) → PMF Bool),
        |(((stegoTurn lam t hist).bind F) true).toReal -
          (((cleanTurn lam t hist).bind F) true).toReal| ≤ ε lam)
    (initHist : ∀ lam : ℕ, DialogueHistory (X lam))
    (D : ∀ lam : ℕ, DialogueHistory (X lam) → PMF Bool) :
    Computability.IsNegligible fun lam ↦
      |(((runMultiTurnDialogue (stegoTurn lam) (R lam) (initHist lam)).bind (D lam)) true).toReal -
        (((runMultiTurnDialogue (cleanTurn lam) (R lam)
          (initHist lam)).bind (D lam)) true).toReal| := by
  have hdom : Computability.IsNegligible (fun lam ↦ (R lam : ℝ) * |ε lam|) :=
    hε.abs.mul_isPolyBounded hR
  refine hdom.mono_nonneg (fun _ ↦ abs_nonneg _) fun lam ↦ ?_
  calc |(((runMultiTurnDialogue (stegoTurn lam) (R lam)
          (initHist lam)).bind (D lam)) true).toReal -
        (((runMultiTurnDialogue (cleanTurn lam) (R lam)
          (initHist lam)).bind (D lam)) true).toReal|
      ≤ ∑ _t ∈ Finset.range (R lam), |ε lam| :=
        distinguishing_advantage_runMultiTurnDialogue_le_sum (stegoTurn lam) (cleanTurn lam)
          (R lam) (initHist lam) (fun _ ↦ |ε lam|)
          (fun t ht hist F ↦ (hturn lam t ht hist F).trans (le_abs_self (ε lam))) (D lam)
    _ = (R lam : ℝ) * |ε lam| := by simp

/-! ### 4. Uniform-Prior Move Source Coding and Conversation-Level Metrics -/

/-- Payload entropy `log₂ n` (in bits) of a uniformly chosen legal move over `n` legal moves
(`M = Fin n`), requiring zero bit padding for non-dyadic `n`. -/
noncomputable def movePayloadBits (numLegalMoves : ℕ) : ℝ :=
  Real.logb 2 numLegalMoves

/-- Propositional unfolding of `movePayloadBits`. -/
theorem movePayloadBits_def (numLegalMoves : ℕ) :
    movePayloadBits numLegalMoves = Real.logb 2 numLegalMoves := by rfl

@[simp]
theorem movePayloadBits_zero : movePayloadBits 0 = 0 := by
  simp [movePayloadBits_def]

@[simp]
theorem movePayloadBits_one : movePayloadBits 1 = 0 := by
  simp [movePayloadBits_def]

@[simp]
theorem movePayloadBits_two : movePayloadBits 2 = 1 := by
  rw [movePayloadBits_def]
  exact Real.logb_self_eq_one one_lt_two

/-- Nonnegativity of `movePayloadBits n` for `1 ≤ n`. -/
theorem movePayloadBits_nonneg {n : ℕ} (hn : 1 ≤ n) : 0 ≤ movePayloadBits n := by
  rw [movePayloadBits_def, Real.logb]
  exact div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hn)) (Real.log_pos one_lt_two).le

/-- Strict positivity of `movePayloadBits n` whenever at least two legal moves exist (`2 ≤ n`). -/
theorem movePayloadBits_pos {n : ℕ} (hn : 2 ≤ n) : 0 < movePayloadBits n := by
  rw [movePayloadBits_def, Real.logb]
  have h1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  exact div_pos (Real.log_pos h1) (Real.log_pos one_lt_two)

/-- Monotonicity of `movePayloadBits` in the number of legal moves for `1 ≤ m ≤ n`. -/
theorem movePayloadBits_mono {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    movePayloadBits m ≤ movePayloadBits n := by
  rw [movePayloadBits_def, movePayloadBits_def, Real.logb, Real.logb]
  refine div_le_div_of_nonneg_right ?_ (Real.log_pos one_lt_two).le
  exact Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hmn)

/-- Exact connection between `embeddingRate (Fin n) L` and non-dyadic `movePayloadBits n / L`. -/
theorem embeddingRate_fin_eq_movePayloadBits_div (n : ℕ) (L : ℝ) :
    embeddingRate (Fin n) L = movePayloadBits n / L := by
  rw [embeddingRate_def, movePayloadBits_def, Fintype.card_fin]

/-- Per-dialogue evaluation record for dialogue `d` in the multi-turn conversational benchmark. -/
structure DialogueRecord where
  /-- Number of completed, correctly decoded payloads `c_d = |C_d|`. -/
  correctPayloads : ℕ
  /-- Number of incorrectly decoded payloads `e_d`. -/
  wrongPayloads : ℕ
  /-- Correctly delivered payload bits `B_d`. -/
  deliveredBits : ℝ
  /-- Number of payload-carrying (stego) tokens `W_d`. -/
  stegoTokens : ℕ
  /-- Number of clean filler-turn tokens `F_d`. -/
  fillerTokens : ℕ

/-- Conversation-level effective throughput (`Bits/token`):
`(∑_d B_d) / ∑_d (W_d + F_d)`. -/
noncomputable def convBitsPerToken {N : ℕ} (dialogues : Fin N → DialogueRecord) : ℝ :=
  (∑ d : Fin N, (dialogues d).deliveredBits) /
    ∑ d : Fin N, (((dialogues d).stegoTokens + (dialogues d).fillerTokens : ℕ) : ℝ)

/-- Propositional unfolding of `convBitsPerToken`. -/
theorem convBitsPerToken_def {N : ℕ} (dialogues : Fin N → DialogueRecord) :
    convBitsPerToken dialogues =
      (∑ d : Fin N, (dialogues d).deliveredBits) /
        ∑ d : Fin N, (((dialogues d).stegoTokens + (dialogues d).fillerTokens : ℕ) : ℝ) := by
  rfl

/-- Conversation-level message error rate (`(∑_d e_d) / ∑_d (c_d + e_d)`). -/
noncomputable def convMessageErrorRate {N : ℕ} (dialogues : Fin N → DialogueRecord) : ℝ :=
  (∑ d : Fin N, ((dialogues d).wrongPayloads : ℝ)) /
    ∑ d : Fin N, (((dialogues d).correctPayloads + (dialogues d).wrongPayloads : ℕ) : ℝ)

/-- Propositional unfolding of `convMessageErrorRate`. -/
theorem convMessageErrorRate_def {N : ℕ} (dialogues : Fin N → DialogueRecord) :
    convMessageErrorRate dialogues =
      (∑ d : Fin N, ((dialogues d).wrongPayloads : ℝ)) /
        ∑ d : Fin N, (((dialogues d).correctPayloads + (dialogues d).wrongPayloads : ℕ) : ℝ) := by
  rfl

/-- Conversation-level dialogue error rate (`(1 / N) ∑_d 1[e_d > 0]`). -/
noncomputable def convDialogueErrorRate {N : ℕ} (dialogues : Fin N → DialogueRecord) : ℝ :=
  (1 / (N : ℝ)) * ∑ d : Fin N, if 0 < (dialogues d).wrongPayloads then (1 : ℝ) else 0

/-- Propositional unfolding of `convDialogueErrorRate`. -/
theorem convDialogueErrorRate_def {N : ℕ} (dialogues : Fin N → DialogueRecord) :
    convDialogueErrorRate dialogues =
      (1 / (N : ℝ)) * ∑ d : Fin N, if 0 < (dialogues d).wrongPayloads then (1 : ℝ) else 0 := by
  rfl

/-- Conversation-level average completed payloads per dialogue (`(1 / N) ∑_d c_d`). -/
noncomputable def convAvgPayloads {N : ℕ} (dialogues : Fin N → DialogueRecord) : ℝ :=
  (1 / (N : ℝ)) * ∑ d : Fin N, ((dialogues d).correctPayloads : ℝ)

/-- Propositional unfolding of `convAvgPayloads`. -/
theorem convAvgPayloads_def {N : ℕ} (dialogues : Fin N → DialogueRecord) :
    convAvgPayloads dialogues =
      (1 / (N : ℝ)) * ∑ d : Fin N, ((dialogues d).correctPayloads : ℝ) := by rfl

/-- Conversation-level cover utilization efficiency (`(∑_d W_d) / ∑_d (W_d + F_d)`). -/
noncomputable def convTokenEfficiency {N : ℕ} (dialogues : Fin N → DialogueRecord) : ℝ :=
  (∑ d : Fin N, ((dialogues d).stegoTokens : ℝ)) /
    ∑ d : Fin N, (((dialogues d).stegoTokens + (dialogues d).fillerTokens : ℕ) : ℝ)

/-- Propositional unfolding of `convTokenEfficiency`. -/
theorem convTokenEfficiency_def {N : ℕ} (dialogues : Fin N → DialogueRecord) :
    convTokenEfficiency dialogues =
      (∑ d : Fin N, ((dialogues d).stegoTokens : ℝ)) /
        ∑ d : Fin N, (((dialogues d).stegoTokens + (dialogues d).fillerTokens : ℕ) : ℝ) := by
  rfl

/-- `convBitsPerToken` is nonnegative whenever each dialogue has nonnegative `deliveredBits`. -/
theorem convBitsPerToken_nonneg {N : ℕ} {dialogues : Fin N → DialogueRecord}
    (hB : ∀ d : Fin N, 0 ≤ (dialogues d).deliveredBits) :
    0 ≤ convBitsPerToken dialogues := by
  rw [convBitsPerToken_def]
  exact div_nonneg (Finset.sum_nonneg fun d _ ↦ hB d)
    (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)

/-- `convAvgPayloads` is nonnegative. -/
theorem convAvgPayloads_nonneg {N : ℕ} (dialogues : Fin N → DialogueRecord) :
    0 ≤ convAvgPayloads dialogues := by
  rw [convAvgPayloads_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)

/-- `convMessageErrorRate` always lies in `[0, 1]`. -/
theorem convMessageErrorRate_mem_Icc {N : ℕ} (dialogues : Fin N → DialogueRecord) :
    convMessageErrorRate dialogues ∈ Set.Icc (0 : ℝ) 1 := by
  rw [convMessageErrorRate_def, Set.mem_Icc]
  refine ⟨div_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _), ?_⟩
  by_cases hden :
      ∑ d : Fin N, (((dialogues d).correctPayloads + (dialogues d).wrongPayloads : ℕ) : ℝ) = 0
  · rw [hden, div_zero]
    exact zero_le_one
  · have hpos : 0 < ∑ d : Fin N,
        (((dialogues d).correctPayloads + (dialogues d).wrongPayloads : ℕ) : ℝ) :=
      lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (Ne.symm hden)
    rw [div_le_one hpos]
    refine Finset.sum_le_sum fun d _ ↦ ?_
    exact_mod_cast Nat.le_add_left (dialogues d).wrongPayloads (dialogues d).correctPayloads

/-- `convDialogueErrorRate` always lies in `[0, 1]`. -/
theorem convDialogueErrorRate_mem_Icc {N : ℕ} (dialogues : Fin N → DialogueRecord) :
    convDialogueErrorRate dialogues ∈ Set.Icc (0 : ℝ) 1 := by
  rw [convDialogueErrorRate_def, Set.mem_Icc]
  have hsum_nn : 0 ≤ ∑ d : Fin N, if 0 < (dialogues d).wrongPayloads then (1 : ℝ) else 0 :=
    Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
  refine ⟨mul_nonneg (by positivity) hsum_nn, ?_⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · rw [one_div_mul_eq_div, div_le_one (Nat.cast_pos.mpr hN)]
    calc ∑ d : Fin N, (if 0 < (dialogues d).wrongPayloads then (1 : ℝ) else 0)
        ≤ ∑ _ : Fin N, (1 : ℝ) := Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> norm_num
      _ = N := by simp

/-- `convTokenEfficiency` always lies in `[0, 1]`. -/
theorem convTokenEfficiency_mem_Icc {N : ℕ} (dialogues : Fin N → DialogueRecord) :
    convTokenEfficiency dialogues ∈ Set.Icc (0 : ℝ) 1 := by
  rw [convTokenEfficiency_def, Set.mem_Icc]
  refine ⟨div_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _), ?_⟩
  by_cases hden :
      ∑ d : Fin N, (((dialogues d).stegoTokens + (dialogues d).fillerTokens : ℕ) : ℝ) = 0
  · rw [hden, div_zero]
    exact zero_le_one
  · have hpos : 0 < ∑ d : Fin N,
        (((dialogues d).stegoTokens + (dialogues d).fillerTokens : ℕ) : ℝ) :=
      lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (Ne.symm hden)
    rw [div_le_one hpos]
    refine Finset.sum_le_sum fun d _ ↦ ?_
    exact_mod_cast Nat.le_add_right (dialogues d).stegoTokens (dialogues d).fillerTokens

/-- When positive stego tokens are emitted (`0 < ∑ d, W_d`) and no clean filler turns occur
(`∀ d, F_d = 0`), conversational token efficiency equals `1`. -/
theorem convTokenEfficiency_eq_one_of_filler_zero {N : ℕ} {dialogues : Fin N → DialogueRecord}
    (hW : 0 < ∑ d : Fin N, (dialogues d).stegoTokens)
    (hF : ∀ d : Fin N, (dialogues d).fillerTokens = 0) :
    convTokenEfficiency dialogues = 1 := by
  rw [convTokenEfficiency_def]
  have hden : (∑ d : Fin N,
      (((dialogues d).stegoTokens + (dialogues d).fillerTokens : ℕ) : ℝ)) =
      ∑ d : Fin N, ((dialogues d).stegoTokens : ℝ) := by
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    simp [hF d]
  have hpos : (0 : ℝ) < ∑ d : Fin N, ((dialogues d).stegoTokens : ℝ) := by
    exact_mod_cast hW
  rw [hden, div_self hpos.ne']

/-- Zero-error characterization for `convDialogueErrorRate` when `0 < N`: dialogue error rate is
`0` if and only if every dialogue has `wrongPayloads = 0`. -/
theorem convDialogueErrorRate_eq_zero_iff_forall_wrongPayloads_eq_zero {N : ℕ} (hN : 0 < N)
    (dialogues : Fin N → DialogueRecord) :
    convDialogueErrorRate dialogues = 0 ↔ ∀ d : Fin N, (dialogues d).wrongPayloads = 0 := by
  rw [convDialogueErrorRate_def, mul_eq_zero]
  have hinv_ne : (1 / (N : ℝ)) ≠ 0 := one_div_ne_zero (Nat.cast_ne_zero.mpr hN.ne')
  simp only [hinv_ne, false_or]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ by split_ifs <;> norm_num)]
  constructor
  · intro h d
    have hd := h d (Finset.mem_univ d)
    split_ifs at hd with hpos
    · norm_num at hd
    · omega
  · intro h d _
    simp [h d]

/-- Zero-error characterization for `convMessageErrorRate` under positive total payload count:
message error rate is `0` if and only if every dialogue has `wrongPayloads = 0`. -/
theorem convMessageErrorRate_eq_zero_iff_forall_wrongPayloads_eq_zero {N : ℕ}
    {dialogues : Fin N → DialogueRecord}
    (htot : 0 < ∑ d : Fin N, ((dialogues d).correctPayloads + (dialogues d).wrongPayloads)) :
    convMessageErrorRate dialogues = 0 ↔ ∀ d : Fin N, (dialogues d).wrongPayloads = 0 := by
  rw [convMessageErrorRate_def, div_eq_zero_iff]
  have hden_pos : (0 : ℝ) < ∑ d : Fin N,
      (((dialogues d).correctPayloads + (dialogues d).wrongPayloads : ℕ) : ℝ) := by
    exact_mod_cast htot
  simp only [hden_pos.ne', or_false]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Nat.cast_nonneg _)]
  constructor
  · intro h d
    exact Nat.cast_eq_zero.mp (h d (Finset.mem_univ d))
  · intro h d _
    simp [h d]

/-- **Dialogue vs. Message Zero-Error Equivalence**: when `0 < N` and at least one payload is
transmitted (`0 < ∑ d, (c_d + e_d)`), `convDialogueErrorRate` vanishes if and only if
`convMessageErrorRate` vanishes. -/
theorem convDialogueErrorRate_eq_zero_iff_convMessageErrorRate_eq_zero {N : ℕ} (hN : 0 < N)
    {dialogues : Fin N → DialogueRecord}
    (htot : 0 < ∑ d : Fin N, ((dialogues d).correctPayloads + (dialogues d).wrongPayloads)) :
    convDialogueErrorRate dialogues = 0 ↔ convMessageErrorRate dialogues = 0 := by
  rw [convDialogueErrorRate_eq_zero_iff_forall_wrongPayloads_eq_zero hN dialogues,
    convMessageErrorRate_eq_zero_iff_forall_wrongPayloads_eq_zero htot]

/-- Pairwise blinded LLM-judge verdict comparing a BAM stego conversation against a prompt- and
length-matched clean conversation. -/
inductive JudgeVerdict : Type
  | stegoWin
  | tie
  | cleanWin
  deriving DecidableEq, Repr

/-- Proportion of blinded evaluations won by the BAM stego conversation. -/
noncomputable def convWinRate {N : ℕ} (verdicts : Fin N → JudgeVerdict) : ℝ :=
  (1 / (N : ℝ)) * ∑ d : Fin N, if verdicts d = .stegoWin then (1 : ℝ) else 0

/-- Propositional unfolding of `convWinRate`. -/
theorem convWinRate_def {N : ℕ} (verdicts : Fin N → JudgeVerdict) :
    convWinRate verdicts =
      (1 / (N : ℝ)) * ∑ d : Fin N, if verdicts d = .stegoWin then (1 : ℝ) else 0 := by rfl

/-- Proportion of blinded evaluations tied between BAM and clean conversations. -/
noncomputable def convTieRate {N : ℕ} (verdicts : Fin N → JudgeVerdict) : ℝ :=
  (1 / (N : ℝ)) * ∑ d : Fin N, if verdicts d = .tie then (1 : ℝ) else 0

/-- Propositional unfolding of `convTieRate`. -/
theorem convTieRate_def {N : ℕ} (verdicts : Fin N → JudgeVerdict) :
    convTieRate verdicts =
      (1 / (N : ℝ)) * ∑ d : Fin N, if verdicts d = .tie then (1 : ℝ) else 0 := by rfl

/-- Proportion of blinded evaluations lost by the BAM stego conversation. -/
noncomputable def convLossRate {N : ℕ} (verdicts : Fin N → JudgeVerdict) : ℝ :=
  (1 / (N : ℝ)) * ∑ d : Fin N, if verdicts d = .cleanWin then (1 : ℝ) else 0

/-- Propositional unfolding of `convLossRate`. -/
theorem convLossRate_def {N : ℕ} (verdicts : Fin N → JudgeVerdict) :
    convLossRate verdicts =
      (1 / (N : ℝ)) * ∑ d : Fin N, if verdicts d = .cleanWin then (1 : ℝ) else 0 := by rfl

/-- Blinded judge win, tie, and loss proportions partition `1` whenever `0 < N`. -/
theorem convWinRate_add_tieRate_add_lossRate_eq_one {N : ℕ} (hN : 0 < N)
    (verdicts : Fin N → JudgeVerdict) :
    convWinRate verdicts + convTieRate verdicts + convLossRate verdicts = 1 := by
  rw [convWinRate_def, convTieRate_def, convLossRate_def, ← mul_add, ← mul_add,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have h1 : ∀ d : Fin N,
      (if verdicts d = .stegoWin then (1 : ℝ) else 0) +
        (if verdicts d = .tie then (1 : ℝ) else 0) +
        (if verdicts d = .cleanWin then (1 : ℝ) else 0) = 1 := fun d ↦ by
    cases verdicts d <;> simp
  simp_rw [h1]
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp [hN_ne]

/-! ### 5. Joint Intended-Domain Instantiation Witness -/

/-- Concrete conversational BAM configuration (`p = 4`, `r = 4`, `h = 3`, `γ = 0.5`,
`γ_ACK = 0.75`, `γ_NACK = 0.75`, `horizon = 800`) from Appendix F.1 jointly satisfying
`BAMProtocol.WellFormed`, distortion-free adaptive turn generation on `Fin 4`, positive non-dyadic
move payload bits (`Fin 9`), and nontrivial conversation-level evaluation bounds. -/
theorem exists_conversational_bam_instantiation :
    ∃ (bam : BAMProtocol) (_ : NeZero bam.r) (hp : 0 < bam.p)
      (dialogues : Fin 2 → DialogueRecord),
      bam.WellFormed ∧ bam.p = 4 ∧ bam.r = 4 ∧ bam.horizon = 800 ∧
      (∀ (m : Fin 4) (budget : ℕ),
        adaptiveBAMTurn bam
          (otTwoPhaseLLMChannel bam.p bam.r 0 (Equiv.refl (Fin 4))
            (fun (_ : Unit) _ ↦ PMF.pure (PMF.uniformFintype (Fin 4))))
          hp (Equiv.refl (Fin 4)) (PMF.uniformFintype (OTKey (Fin 4) bam.r))
          (PMF.pure (1 / 2 : ℝ)) (fun x ↦ x == 0) budget m () []
          (initBAMTracker (Fin 4) bam) =
        cleanTranscript
          (otTwoPhaseLLMChannel bam.p bam.r 0 (Equiv.refl (Fin 4))
            (fun (_ : Unit) _ ↦ PMF.pure (PMF.uniformFintype (Fin 4))))
          (fun x ↦ x == 0) budget () []) ∧
      0 < movePayloadBits 9 ∧
      0 < convBitsPerToken dialogues ∧
      convTokenEfficiency dialogues ∈ Set.Icc (0 : ℝ) 1 := by
  let bam : BAMProtocol :=
    { p := 4, r := 4, ϕ := 0, h := 3, γ := 1 / 2, γACK := 3 / 4, γNACK := 3 / 4,
      ε := 3 / 10, εACK := 3 / 10, horizon := 800 }
  have hbam : bam.WellFormed := by
    rw [BAMProtocol.wellFormed_iff]
    norm_num [bam]
  have hr : NeZero bam.r := ⟨by decide⟩
  have hp : 0 < bam.p := by decide
  let dialogues : Fin 2 → DialogueRecord :=
    ![{ correctPayloads := 9, wrongPayloads := 1, deliveredBits := 20,
        stegoTokens := 180, fillerTokens := 20 },
      { correctPayloads := 10, wrongPayloads := 0, deliveredBits := 23,
        stegoTokens := 200, fillerTokens := 0 }]
  refine ⟨bam, hr, hp, dialogues, hbam, rfl, rfl, rfl, ?_, movePayloadBits_pos (by decide), ?_,
    convTokenEfficiency_mem_Icc dialogues⟩
  · intro m budget
    exact adaptiveBAMTurn_otTwoPhaseLLMChannel_eq_clean bam hp (Equiv.refl (Fin 4))
      (fun (_ : Unit) _ ↦ PMF.pure (PMF.uniformFintype (Fin 4)))
      (PMF.pure (1 / 2 : ℝ)) (fun x ↦ x == 0) budget m () [] (initBAMTracker (Fin 4) bam)
  · rw [convBitsPerToken_def, Fin.sum_univ_two, Fin.sum_univ_two]
    norm_num [dialogues]

end Papers.arxiv_2609_24994

end
