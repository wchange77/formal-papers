# A Sufficient Epistemic Condition for Solving Stabilizing Agreement

Lean 4 (`v4.36.0`) formalization of Giorgio Cignarale, Stephan Felber, and Hugo Rincon
Galeana, *"A Sufficient Epistemic Condition for Solving Stabilizing Agreement"*
(`arXiv:2403.01025`).

## Source & Attribution

- **Title**: *A Sufficient Epistemic Condition for Solving Stabilizing Agreement*
- **Author(s)**: Giorgio Cignarale, Stephan Felber, Hugo Rincon Galeana
- **Copyright**: Copyright © 2024 Giorgio Cignarale, Stephan Felber, Hugo Rincon Galeana (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.01025 (`arXiv:2403.01025`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This package formalizes the Runs-and-Systems temporal-epistemic framework, Definitions 1–10,
the explicit primitive-knowledge constructions (`main.tex:130-132`), and the main theorem
(Section 4, `main.tex:216-241`) of `arXiv:2403.01025` strictly under standard Lean axioms.

Two hypotheses stated in the paper's prose (Sections 2 and 4) but omitted from the literal
symbolic statement of the main theorem are identified, witnessed by compiling counterexamples
under standard Lean axioms, and restored in the sharp repaired main theorems (see
[Formalization Notes](#formalization-notes) below). The formalization also includes a
non-degenerate 12-run model of the Aldinga & Beluga dragon-valley scenario (`main.tex:59-64`)
witnessing joint satisfiability of all hypotheses, separation between first-order and
second-order mutual knowledge, and non-terminating choice revision.

The temporal-epistemic language `ℒ` and Kripke semantics are built directly on upstream
`Cslib.Logic.Modal` (`Cslib.Logic.Modal.Proposition`, `Cslib.Logic.Modal.Model`,
`Cslib.Logic.Modal.Satisfies`) and `Cslib.ωSequence` for infinite runs.

## Module Structure

- [`Papers/arxiv_2403_01025.lean`](Papers/arxiv_2403_01025/): Umbrella module re-exporting
  all submodules.
- [`Papers/arxiv_2403_01025/Defs.lean`](Papers/arxiv_2403_01025/Defs.lean): Propositional atoms (`EpistemicAtom`),
  unary modal signature (`EpistemicTempOp`, `τEpistemicTemp`), language `ℒ`
  (`EpistemicFormula`), Runs-and-Systems models (`InterpretedSystem`), Kripke semantics via
  `Cslib.Logic.Modal.Model`, and propositional entailment (`PropEval`, `PropEntails`,
  `PropEquiv`).
- [`Papers/arxiv_2403_01025/PrimitiveKnowledge.lean`](Papers/arxiv_2403_01025/PrimitiveKnowledge.lean): Definition 1
  (`PrimitiveValueFormula`, finiteness, `toFormula`, `propEntails_toFormula_iff`,
  `propEquiv_toFormula_iff`), Definitions 2–5 (`IsCurrentPrimitiveKnowledge`,
  `IsPrimitiveKnowledgeLimit`, `IsCurrentMutuallyKnownPrimitiveKnowledge`,
  `IsMutuallyKnownPrimitiveKnowledgeLimit`), unconditional uniqueness theorems, and the
  explicit conjunct sets (`knownInitPairs`, `limitKnownInitPairs`, `knownMutualInitPairs`,
  `limitKnownMutualInitPairs`).
- [`Papers/arxiv_2403_01025/StabilizingAgreement.lean`](Papers/arxiv_2403_01025/StabilizingAgreement.lean):
  Definitions 6–10 (`StableChoiceSystem`, `IsConsistentWithStabilizingAgreement`,
  `SecondDepthBroadcaster`, `ValueSelectionStrategy`, `LargestMutuallyKnownChoiceCondition`),
  existence and explicit-construction theorems for Definitions 2–5, Runs-and-Systems
  `PerfectRecall`, `SecondOrderKnowledgeStability`, `SecondDepthStability`,
  `ChoicePrecondition`, `PrimitiveKnowledgeChoice`, and the main theorems.
- [`Papers/arxiv_2403_01025/ExamplesAndCounterexamples.lean`](Papers/arxiv_2403_01025/ExamplesAndCounterexamples.lean):
  Counterexamples (`counterexample_agreement_without_secondDepthStability`,
  `counterexample_validity_without_choicePrecondition`) and the Aldinga & Beluga joint
  non-vacuity witness (`aldingaBeluga_joint_witness`,
  `aldingaBeluga_first_not_second_order_t1`, `aldingaBeluga_choice_revision`).

## Source-to-Lean Correspondence

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2403_01025` |
| :--- | :--- |
| Section 2–3 framework & semantics (`main.tex:75-100`) | `EpistemicAtom`, `EpistemicFormula`, `InterpretedSystem`, `InterpretedSystem.toModalModel`, `InterpretedSystem.SatisfiesPoint`, `InterpretedSystem.ValidOnRun`, `InterpretedSystem.Valid` |
| Def. 1: Primitive value formula (`main.tex:104-106`, footnote 2 `main.tex:112`) | `PrimitiveValueFormula`, `PrimitiveValueFormula.toFormula`, `PrimitiveValueFormula.instFinite`, `PrimitiveValueFormula.propEntails_toFormula_iff`, `PrimitiveValueFormula.propEquiv_toFormula_iff` |
| Def. 2 (`def:phibar`, `main.tex:112-114`) & `𝕍_{(a,σ,t)}` (`main.tex:130`) | `IsCurrentPrimitiveKnowledge`, `knownInitPairs`, `currentPrimitiveKnowledge`, `existsUnique_currentPrimitiveKnowledge`, `IsCurrentPrimitiveKnowledge.pairs_eq_knownInitPairs` |
| Def. 3 (`def:phibarlim`, `main.tex:117-119`) & `𝕍_{(a,σ)}` (`main.tex:130`) | `IsPrimitiveKnowledgeLimit`, `limitKnownInitPairs`, `primitiveKnowledgeLimit`, `existsUnique_primitiveKnowledgeLimit`, `IsPrimitiveKnowledgeLimit.pairs_eq_limitKnownInitPairs` |
| Def. 4 (`def:phistar`, `main.tex:122-124`) & `𝕍*_{(a,σ,t)}` (`main.tex:132`) | `IsCurrentMutuallyKnownPrimitiveKnowledge`, `knownMutualInitPairs`, `currentMutuallyKnown`, `existsUnique_currentMutuallyKnownPrimitiveKnowledge`, `IsCurrentMutuallyKnownPrimitiveKnowledge.pairs_eq_knownMutualInitPairs` |
| Def. 5 (`def:phistarlim`, `main.tex:126-128`) & `𝕍*_{(a,σ)}` (`main.tex:132`) | `IsMutuallyKnownPrimitiveKnowledgeLimit`, `limitKnownMutualInitPairs`, `mutuallyKnownLimit`, `existsUnique_mutuallyKnownPrimitiveKnowledgeLimit`, `IsMutuallyKnownPrimitiveKnowledgeLimit.pairs_eq_limitKnownMutualInitPairs` |
| Def. 6 (`def:stabchoice`, `main.tex:137-168`) | `decide`, `StableChoice`, `ChoiceDeterminism`, `LocalStateIntrospection`, `PerfectInputRecall`, `StableChoiceSystem` |
| Def. 7 (`def:Ef_ST`, `main.tex:172-186`) | `Agreement`, `Validity`, `IsConsistentWithStabilizingAgreement` |
| Def. 8 (`def:secdepthbr`, `main.tex:192-198`) | `SecondDepthBroadcaster`, `SecondDepthBroadcaster.exists_infinitelyOften_broadcaster` |
| Def. 9 (`def:valselstrat`, `main.tex:202-205`) | `ValueSelectionStrategy` |
| Def. 10 (`def:Largest_E_CC`, `main.tex:208-212`) | `LargestMutuallyKnownChoice`, `largestMutuallyKnownChoice_iff_currentMutuallyKnown`, `LargestMutuallyKnownChoiceCondition` |
| Main Theorem (`main.tex:216-241`) | `exists_eventual_common_mutuallyKnown`, `agreement_of_secondDepthStability`, `eventual_validity_of_secondDepthStability`, `validity_of_choicePrecondition`, `stabilizingAgreement_of_secondDepthStability_and_precondition`, `stabilizingAgreement_of_perfectRecall_and_precondition`, `stabilizingAgreement_of_perfectRecall_and_primitiveKnowledgeChoice` |
| Section 1 Aldinga & Beluga puzzle (`main.tex:59-69`) | `aldingaBelugaSystem`, `aldingaBeluga_joint_witness`, `aldingaBeluga_first_not_second_order_t1`, `aldingaBeluga_choice_revision` |

## Formalization Notes

During formalization of `arXiv:2403.01025` (`main.tex`), two
hypotheses described in the surrounding prose of Sections 2 and 4 proved necessary for the
symbolic statement of the main theorem (`main.tex:216-219`):

1. **Higher-order knowledge stability (`main.tex:80,161-165,216-219,230`)**: Section 2
   (`main.tex:80`) introduces agents "with perfect recall", and the proof of the main theorem
   (`main.tex:230`) invokes knowledge stability to persist second-depth mutual knowledge
   `E_𝒜 E_𝒜 φ̄_{(a,σ)}` from time `t₂` to all `t' ≥ t₂`. However, Definition 6
   (`eq:perfectrecall`, `main.tex:161-165`) and the literal statement of the main theorem
   (`main.tex:218`) only state *Perfect Input Recall* (`K_a φ → □ K_a φ` for `φ ∈ Φ`), which
   constrains first-order knowledge of primitive formulas but does not prevent second-order
   knowledge `K_b E_𝒜 φ` from oscillating over time.
   - **Counterexample**: `Papers.arxiv_2403_01025.counterexample_agreement_without_secondDepthStability`
     constructs a concrete 2-agent, 2-value, 3-run interpreted system
     (`counterexampleAgreementSystem`) satisfying `ChoiceDeterminism`,
     `LocalStateIntrospection`, `PerfectInputRecall`, `SecondDepthBroadcaster`,
     `LargestMutuallyKnownChoiceCondition`, `ChoicePrecondition`, and `Validity`, in which
     agent 1 oscillates infinitely often between choosing `1` (at even times) and `0` (at odd
     times) on run `0`, falsifying both `StableChoice` and `Agreement`.
   - **Clarified repair**: Adding either `SecondDepthStability` (`E_𝒜 E_𝒜 φ → □ E_𝒜 E_𝒜 φ`,
     matching `main.tex:230`) or standard Runs-and-Systems `PerfectRecall` (matching
     `main.tex:80`, which is proved in `PerfectRecall.perfectInputRecall` and
     `PerfectRecall.secondOrderKnowledgeStability` to entail both `PerfectInputRecall` and
     `SecondOrderKnowledgeStability`, hence `SecondDepthStability`) restores `Agreement` and
     `StableChoice` (`agreement_of_secondDepthStability`). Likewise, existence of the
     mutually-known primitive knowledge limit `φ*_{(a,σ)}` in Definition 5 (`main.tex:126-132`)
     is proved under `LocalStateIntrospection` and `SecondOrderKnowledgeStability`
     (`existsUnique_mutuallyKnownPrimitiveKnowledgeLimit`).

2. **Precondition for `choose` and `Validity` (`main.tex:82,190,208-212,216-219,240`)**:
   Section 4 prose (`main.tex:190`) notes that the Largest Mutually-Known Choice Condition
   "implicitly implies a precondition for choosing a value", and the proof (`main.tex:240`)
   justifies `Validity` from "the fact that processes only choose values from their current
   primitive knowledge" (also stated informally in `main.tex:82`). In Definition 10
   (`def:Largest_E_CC`, `main.tex:211`), however, the condition is written as a one-way
   implication `(⋁_{φ ∈ Φ} K_a E_𝒜 φ) → choose_a(f(φ*_{(a,σ,t)}))`, which leaves `choose_a(v)`
   unconstrained at points `(σ, t)` before agent `a` attains any mutually-known primitive
   knowledge.
   - **Counterexample**: `Papers.arxiv_2403_01025.counterexample_validity_without_choicePrecondition`
     constructs a concrete 2-agent, 2-value, 4-run interpreted system
     (`counterexampleValiditySystem`) satisfying all five literal hypotheses of the main
     theorem together with full `PerfectRecall`, `StableChoice`, and `Agreement`, yet
     violating `Validity` at `t = 0` when agent `0` chooses value `1` on run `(0, 0)` before
     mutual knowledge is reached.
   - **Clarified repair**: Without any extra precondition, eventual persistent validity
     `ℐ ⊨ ◇ □ Validity` already holds (`eventual_validity_of_secondDepthStability`). Restoring
     either the explicit precondition `ChoicePrecondition` (`choose_a(v) → ⋁_{φ ∈ Φ} K_a E_𝒜 φ`,
     matching `main.tex:190` and turning Definition 10 into a biconditional together with
     `ChoiceDeterminism`) or `PrimitiveKnowledgeChoice` (`choose_a(v) → ⋁_{b ∈ 𝒜} K_a init_b(v)`,
     matching `main.tex:82,240`) yields full `Validity` and full
     `IsConsistentWithStabilizingAgreement`
     (`stabilizingAgreement_of_secondDepthStability_and_precondition`,
     `stabilizingAgreement_of_perfectRecall_and_precondition`,
     `stabilizingAgreement_of_perfectRecall_and_primitiveKnowledgeChoice`).

3. **Finite-pigeonhole step for `SecondDepthBroadcaster` (`main.tex:193-196,222-226`)**:
   Because system validity `ℐ ⊨ ⋁_{a ∈ 𝒜} ⋀_{φ ∈ Φ} (K_a φ → ◇ E_𝒜 E_𝒜 φ)` quantifies
   `∀ σ, ∀ t, ∃ a` rather than `∀ σ, ∃ a, ∀ t`, the proof in `StabilizingAgreement.lean`
   applies the finite pigeonhole principle (`SecondDepthBroadcaster.exists_infinitelyOften_broadcaster`)
   over finite `𝒜` and infinite `ℕ` to select an agent `a` capable of lifting its primitive
   knowledge infinitely often along `σ` (matching the prose in `main.tex:193`), and uses
   `PerfectInputRecall` to reach `t₁ ≥ t₀` where `a` simultaneously knows `φ̄_{(a,σ)}` and
   broadcasts it. No strengthening of Definition 8 is required.
