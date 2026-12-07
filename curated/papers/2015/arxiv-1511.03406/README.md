# Implementing a Small Parsing Virtual Machine on Embedded Systems (`arXiv:1511.03406`)

Lean 4 formalization of Shun Honda and Kimio Kuramitsu, *Implementing a Small Parsing Virtual
Machine on Embedded Systems* (`arXiv:1511.03406`), verified unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Implementing a Small Parsing Virtual Machine on Embedded Systems*
- **Author(s)**: Shun Honda, Kimio Kuramitsu
- **Copyright**: Copyright © 2015 Shun Honda, Kimio Kuramitsu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1511.03406 (`arXiv:1511.03406`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This formalization covers all mathematical definitions, operational semantics, compiler
constructions, optimization correctness claims, bit-width encodings, and grammar examples in
Sections 2–4 of `arXiv:1511.03406`:

1. **Parsing Expression Grammars (Section 2)**: Core PEG abstract syntax (`PEGExpr`), derived
   operators (`str`, `charClass`, `opt`, `fail`, `eof`), big-step operational semantics
   (`PEGEval`, `PEGStarEval`), `Mathlib`'s `Language` recognition, closure under intersection
   and complement, the non-context-free grammar `{a^n b^n c^n | n > 0}`, the CSV grammar
   (Figure 1), and the recursive grammar `A = 'a' A / ''`.
2. **Core 12-Instruction Parsing Virtual Machine (Section 3.1)**: Small-step operational
   semantics (`CoreStep`, matching Figure 5 and Table 2) packaged as a
   deterministic `Cslib.LTS` (`coreLTS`), with `Relation.RelatesInSteps` correspondence and
   stack-bounded multistep executions (`CoreMTrWithin`).
3. **Inductive Compiler `τ(e, L)` & Correctness (Section 3.2)**: Exact formalization of
   Figure 7 (`compileExpr`), constructive grammar compilers (`compileGrammarList`,
   `compileGrammarFin`, `compileGrammarUnit`), full soundness and completeness with respect to
   `PEGEval`, exact `Language` equivalence, input-independent stack bounds for call-free
   expressions, and linear stack depth (`2n + 2`) for recursive `A = 'a' A / ''` on `'a'^n`.
4. **MiniNez 20-Instruction VM & Instruction Specialization (Sections 4.2.1 & 4.3)**:
   Full 20-instruction ISA (Table 4) packaged as a deterministic `Cslib.LTS`
   (`miniNezLTS`), faithful embedding of core bytecode, soundness and completeness for all 8
   specialized instructions (`peekpop`, `str`, `cmap`, `nchar`, `nstr`, `ostr`, `ocmap`,
   `rcmap`), and lossless 5-bit opcode + 11-bit argument = 16-bit (2-byte) instruction encoding.
5. **Cost-Based Inlining & Static Flow Analysis (Sections 4.2.2 & 4.2.3)**: Language
   preservation and compiled code-size reduction for cost-based inlining, plus soundness,
   completeness, equivalence, 3-instruction code-size reduction, and input-independent stack
   bounds for static-flow-optimized `(e₁ / e₂)*` (alongside compiling counterexamples for the
   two figure/table slips noted below).

## Module Structure

- `Papers/arxiv_1511_03406.lean` — Root umbrella re-exporting all submodules.
- `Papers/arxiv_1511_03406/PEG.lean` — PEG syntax, big-step semantics, closure properties,
  `anbncnGrammar`, and `recAGrammar`.
- `Papers/arxiv_1511_03406/CoreVM.lean` — 12-instruction core VM operational semantics
  (`Cslib.LTS`), determinism, terminal states, and `CoreMTrWithin`.
- `Papers/arxiv_1511_03406/Compiler.lean` — `compileExpr` (`τ(e, L)`), constructive grammar
  compilation, soundness, completeness, `Language` equivalence, and stack-depth theorems.
- `Papers/arxiv_1511_03406/MiniNez.lean` — 20-instruction MiniNez VM, all 8 instruction
  specializations, Figure 9 counterexample, and 2-byte word encoding.
- `Papers/arxiv_1511_03406/Optimizations.lean` — Cost-based inlining and static flow analysis
  (plain code, literal-table counterexamples, and repaired loop equivalence & stack bounds).
- `Papers/arxiv_1511_03406/Witnesses.lean` — Concrete end-to-end compiled VM witnesses for
  CSV (Figure 1), `{a^n b^n c^n | n > 0}`, `'aaaaa'`, complement closure, inlining, repaired
  static-flow loops, and 2-byte encoding.

## Main Results

| Source reference (`main.tex`) | Lean declaration (`Papers.arxiv_1511_03406.*`) |
| :--- | :--- |
| §2.1 Table 1 (`main.tex:65-111`) | `PEGExpr`, `PEGEval`, `PEGEval.deterministic`, `pegEval_str_some_iff`, `pegEval_charClass_some_iff`, `pegEval_opt_iff` |
| §2.2 `{a^n b^n c^n \| n > 0}` (`main.tex:153`) | `anbncn_exactLanguage`, `compiledAnBnCn_exactLanguage` |
| §2.2 closure under `∩`, complement (`main.tex:155`) | `PEGGrammar.peg_closed_inter`, `PEGGrammar.peg_closed_compl` |
| §2.2 CSV grammar Figure 1 (`main.tex:119-129`) | `csvGrammar`, `compiledCsvGrammar_accepts_two_rows`, `compiledCsvGrammar_rejects_missing_newline` |
| §2.3 `A = 'a' A / ''` recursion (`main.tex:199-218`) | `recAGrammar_eval_replicate`, `recAGrammar_compiled_stack_linear`, `five_a_recursive_vs_rcmap_witness` |
| §3.1 Table 2, Figure 5 (`main.tex:232-330`) | `CoreInstr`, `VMState`, `CoreStep`, `coreLTS`, `coreLTS_deterministic`, `coreMTr_iff_relatesInSteps` |
| §3.2 Figure 7 `τ(e, L)` (`main.tex:355-413`) | `compileExpr`, `compileGrammarList`, `compileExpr_sound`, `compileExpr_complete`, `compiledGrammar_accept_iff`, `compiledGrammar_reject_iff`, `CompiledGrammar.exactLanguage_eq`, `CompiledGrammar.prefixLanguage_eq` |
| §3.1, §5.2 grammar-dependent stack (`main.tex:222, 713`) | `compileExpr_callFree_stack_bound`, `compileChoiceStarRepaired_callFree_stack_bound` |
| §4.2.1 Table 3, §4.3 Table 4 (`main.tex:445-496, 541-591`) | `MiniNezInstr`, `miniNezLTS`, `miniNezLTS_deterministic`, `core_toMiniNez_mtr`, `peekpop_equiv_peek_pop`, `str_iffail_correct`, `cmap_iffail_correct`, `nchar_iffail_correct`, `nstr_iffail_correct`, `ostr_correct`, `ocmap_correct`, `rcmap_correct` |
| §4.2.2 Cost-based inlining (`main.tex:498-507`) | `inlineNT_eval_iff`, `inlineNT_exactLanguage_eq`, `costBasedInlining_reduces_callRet_cost`, `costBasedInlining_reduces_compiled_size`, `costBasedInlining_can_increase_when_conditions_fail` |
| §4.2.3 Static flow analysis (`main.tex:509-533`) | `compileChoiceStarPlain_sound`, `compileChoiceStarPlain_complete`, `compileChoiceStarRepaired_sound`, `compileChoiceStarRepaired_complete`, `compileChoiceStarRepaired_equiv_plain`, `compileChoiceStarRepaired_size_saving` |
| §4.3 2-byte fixed-length encoding (`main.tex:537-539`) | `MiniNezOpcode`, `card_miniNezOpcode`, `encodeWord`, `decodeWord`, `decodeWord_encodeWord` |

## Scope & Conventions

- **Core VM `any` and `jump` rules (`main.tex:246–249`, `main.tex:268–321`)**: Both `any` and
  `jump L` appear in Table 2 and are emitted by `τ(e, L)` in Figure 7,
  while Figure 5 omits their explicit inference rules; we include the standard
  small-step rules matching Table 2 (`CoreStep.any_ok`, `CoreStep.any_fail`,
  `CoreStep.jump`).
- **Not-predicate `!e` (`main.tex:111`, `main.tex:394–402`)**: Following Ford (2004) and Figure
  7, `!e` succeeds without consuming input when `e` fails and fails when `e`
  succeeds.
- **Empirical evaluation (Section 5, `main.tex:636–771`)**: Hardware throughput and compiled
  binary-size measurements on Raspberry Pi 2 and Intel Edison are empirical benchmarks outside
  theorem proving; the structural claim that VM stack usage depends on grammar structure rather
  than input length (`main.tex:713`) is formalized for call-free expressions, static-flow loops,
  and `rcmap` in `compileExpr_callFree_stack_bound`,
  `compileChoiceStarRepaired_callFree_stack_bound`, and `rcmap_correct`.

## Formalization Notes

1. **Missing `pop()` and two-argument notation in Figure 9
   (`main.tex:450–468`, `arXiv:1511.03406`)**: The unspecialized left-hand instruction list for
   `!c` omits `pop()` between `peek()` (`main.tex:457`) and `fail()` (`main.tex:458`) relative
   to `τ(!e, L)` in Figure 7 (`main.tex:394–402`), and appends a trailing `nop()`.
   Consequently, whenever `input[pos] = c`, the literal fragment jumps to `L` with an extra
   entry left on the operand stack (`Papers.arxiv_1511_03406.specialization_sample_literal_lhs_leaks_stack`).
   In addition, the right-hand side writes a two-argument `nchar('c', L)`, whereas Section
   4.2.1 (`main.tex:472`) and Table 4 (`main.tex:575`) enforce the
   at-most-one-argument constraint so MiniNez emits `[nchar c, iffail L]`, proved equivalent to
   `PEGEval` for `!c` in `Papers.arxiv_1511_03406.nchar_iffail_correct`.
2. **Label placement in Section 4.2.3 Static Flow Analysis (`main.tex:509–533`,
   `arXiv:1511.03406`)**: In the right-hand table (`removed`, `main.tex:516–527`) for
   `(e₁ / e₂)*`, label `L1` is placed on `τ(e₁, L2)` (`main.tex:517`) rather than on `push()`
   (`main.tex:516`). After one successful iteration pops the saved position at `L3`
   (`main.tex:522`) and branches to `L1` (`main.tex:523`), subsequent iterations run without
   pushing a saved position, reaching a stuck stack-underflow state at `L2: peek()` on an empty
   stack (`Papers.arxiv_1511_03406.staticFlow_literal_rhs_underflows`) and corrupting both
   `pos` and the caller's stack frame when the initial stack is nonempty
   (`Papers.arxiv_1511_03406.staticFlow_literal_rhs_corrupts_caller_stack`). Moving `L1` up
   one line to `push()` (`compileChoiceStarRepaired`) restores full soundness and completeness
   (`compileChoiceStarRepaired_sound`, `compileChoiceStarRepaired_complete`), exact equivalence
   with the plain compilation (`compileChoiceStarRepaired_equiv_plain`), the 3-instruction code
   reduction (`compileChoiceStarRepaired_size_saving`), and the 1-slot loop stack bound
   (`compileChoiceStarRepaired_callFree_stack_bound`).
