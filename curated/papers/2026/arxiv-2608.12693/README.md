# Synchronous Observers Revisited for Runtime Verification of Lustre Using STL

Lean 4 (`v4.36.0`) formalization of the semantics, `until_leaf` primitive, bounded observer
synthesis, unbounded-globally shift-register construction, and Spring-Mass / ACC case-study
metrics from Logan Kenwright, Partha Roop, Sobhan Chatterjee, and Nathan Allen, *Synchronous
Observers Revisited for Runtime Verification of Lustre Using STL* (`arXiv:2608.12693`).

All theorems are proved without `sorry` under standard Lean axioms. Empirical C execution timings
(Section 6, `ns/tick`) and the browser-based visualiser UI (Section 5.5) are engineering artefacts
outside the mathematical scope.

## Source & Attribution

- **Title**: *Synchronous Observers Revisited for Runtime Verification of Lustre Using STL*
- **Author(s)**: Logan Kenwright, Partha Roop, Sobhan Chatterjee, Nathan Allen
- **Copyright**: Copyright © 2026 Logan Kenwright, Partha Roop, Sobhan Chatterjee, Nathan Allen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.12693 (`arXiv:2608.12693`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Carriers Reused

- `Cslib.Logic.Kleene.Value` (`Cslib.Logics.Kleene.Basic`): strong Kleene three-valued truth
  domain (`true`, `false`, `unknown`), operations (`⊓`, `⊔`, `ᶜ`), Boolean embedding (`ofBool`),
  and information order (`InfoLE`, `⊑`).
- `Cslib.ωSequence` (`Cslib.Foundations.Data.OmegaSequence.Defs`, `.Init`): infinite discrete
  traces, finite prefixes (`take`), continuation concatenation (`++ω`), and shifts (`drop`).
- `Cslib.Automata.Transducer` (`Cslib.Computability.Automata.Transducers.Transducer`) and
  `Cslib.FLTS` (`Cslib.Foundations.Semantics.FLTS.Basic`): transducer and deterministic
  transition-system interfaces for synchronous Mealy machines.
- `NNReal` (`Mathlib.Basic.NNReal.Basic`): continuous time domain `ℝ≥0` for STL.

## Module Structure

- `Papers/arxiv_2608_12693.lean`: public export umbrella.
- `Papers/arxiv_2608_12693/Defs.lean`: STL/SSTL syntax and Boolean semantics (Definitions 1–3),
  Mealy machines, synchronous observers, and parallel composition (Definitions 4–5), Kleene
  verdict pairs, LTL₃ prefix semantics, Kleene mutual exclusion, derived operator identities, and
  explicit enumerated verdicts (Definitions 6–8, Property 1).
- `Papers/arxiv_2608_12693/Semantics.lean`: Kleene mutual exclusion, information-order
  monotonicity (`InfoLE`), horizon convergence to Boolean SSTL semantics, prefix causality,
  soundness w.r.t. LTL₃, and compositional substitution (Lemma 3).
- `Papers/arxiv_2608_12693/LeafObserver.lean`: Lustre stream operators, literal Listing 1
  `until_leaf` analysis (domain theorems and boundary witnesses), repaired finite-state
  `untilLeaf` / `untilLeafMealy`, and Lemma 1.
- `Papers/arxiv_2608_12693/Synthesis.lean`: intermediate-until latch analysis, Algorithm 1
  (`synthObserver`, `compileObserver`, `synthMealy`), Lemma 2, Lemma 3 (observer form), Theorem 1
  (`synthObserver_sound_and_complete`, `synthMealy_sound_and_complete`), and Section 5 /
  Algorithm 2 unbounded outer `□` shift-register observers (`shiftRegLeaf`, `shiftRegLeafMealy`,
  `unboundedAlwaysMealy`, `unboundedAlwaysMealy_correct`).
- `Papers/arxiv_2608_12693/Examples.lean`: Table 1 metrics for all eight Spring-Mass and ACC
  properties, exact rational Spring-Mass plant (`springMassPlant`), Table 2 early-verdict
  transitions (`P1`, `P2'`, `P3`), parallel composition witness, and joint non-vacuity witnesses.

## Source-to-Lean Correspondence

| Paper item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2608_12693` |
| :--- | :--- |
| Def. 1 (`def:stl-syntax`, L176) | `STLFormula` |
| Def. 2 (`def:stl-semantics`, L185) | `stlSat` |
| Def. 3 (`def:sstl`, L195) | `SSTLFormula`, `sstlSat`, `sstlSatBool`, `stlSat_zeroOrderHold_iff`, `stlSat_zeroOrderHold_bUntil_iff` |
| Def. 4 (`def:sync-program`, L258) | `MealyMachine`, `SynchronousProgram`, `MealyMachine.instTransducer`, `MealyMachine.toFLTS` |
| Def. 5 (`def:sync-observer`, L270) | `AlarmOutput`, `SynchronousObserver`, `MealyMachine.parallelCompose`, `MealyMachine.parallelCompose_outputAt` |
| Def. 6 (`def:three-valued`, L300) | `VerdictPair`, `VerdictPair.validEquivKleene`, `ltl3Verdict`, `ltl3Pair` |
| Prop. 1 (`prop:kleene-invariant`, L327) | `VerdictPair.Valid`, `ltl3Pair_valid`, `explicitPair_valid`, `synthObserver_valid` |
| Def. 7 (`def:derived-ops`, L362) | `stlSat_eventually_iff_top_bUntil`, `stlSat_always_iff_neg_top_bUntil_neg`, `explicitPairEnv_eventually_eq_top_bUntil`, `explicitPairEnv_always_eq_neg_top_bUntil_neg`, `ltl3Verdict_eventually_eq_top_bUntil`, `ltl3Verdict_always_eq_neg_top_bUntil_neg` |
| Def. 8 (`def:explicit-semantics`, L379) | `untilPos`, `untilNeg`, `untilPair`, `untilNeg_eq_true_iff_kleeneDual`, `explicitPairEnv`, `explicitPair`, `explicitVal` |
| Listing 1 (`lst:until-leaf`, L579) | `untilLeafLiteral`, `untilLeaf`, `untilLeafMealy`, `untilLeafMealy_outputAt_eq` |
| Interm. `U` latch (L638–646) | `interUntilLatchLiteral`, `interUntilAggLiteral`, `interUntilAgg`, `interUntilAgg_eq_untilPair` |
| Alg. 1 (`alg:synth`, L650) | `synthObserver`, `compileObserver`, `synthMealy`, `synthMealy_outputAt_eq` |
| Lem. 1 (`lem:leaf-correct`, L691) | `untilLeaf_correct`, `untilLeaf_correct_bUntil_atom`, `untilLeaf_correct_eventually_atom`, `untilLeaf_correct_always_atom`, `untilLeafLiteral_eq_explicit_of_pos_psi_true` |
| Lem. 2 (`lem:convergence`, L701) | `explicitVal_mono`, `synthObserver_mono`, `synthObserver_eq_ofBool_of_horizon_le`, `synthObserver_causal`, `explicitPairEnv_definitive_independent_of_unknown` |
| Lem. 3 (`lem:substitution`, L705) | `explicitPairEnv_substAtom`, `explicitPair_substAtom`, `synthObserver_substAtom` |
| Thm. 1 (`thm:soundness-completeness`, L715) | `synthObserver_sound_and_complete`, `synthMealy_sound_and_complete`, `synthObserver_sound_ltl3` |
| Alg. 2 (`alg:shift`, L764–790) | `shiftRegLeafLiteral`, `shiftRegLeaf`, `shiftRegLeafMealy`, `shiftRegLeafMealy_outputAt_eq`, `unboundedAlwaysMealy`, `unboundedAlwaysMealy_correct`, `unboundedAlwaysMealy_mono_and_sound` |
| Tables 1 & 2 (L850–899) | `table1_wellFormed`, `table1_springMass_metrics`, `table1_acc_metrics`, `springMass_P1_table2`, `springMass_P2Prime_table2`, `springMass_P3_table2`, `springMass_parallelCompose_P1_at_7`, `headline_theorems_nonvacuous` |

## Formalization Notes

All temporal intervals `[a, b]` are assumed well-formed (`a ≤ b`, formalized as
`STLFormula.WellFormed`), and all statements below are verified strictly under standard Lean axioms.

1. **Tick-0 initialization in `until_leaf` (`main.tex:587`, `lst:until-leaf`, `arXiv:2608.12693`)**:
   Listing 1 writes `found = false -> (pre(found) or (in_win and phi and alive))`, which forces
   `found(0) = false` at tick `0` and therefore skips witnesses at tick `0` whenever `lo_c = 0`.
   - *Counterexamples*: `Papers.arxiv_2608_12693.untilLeafLiteral_counterexample_lo_zero`
     (on `p₁ U_{[0,0]} p₂` with both predicates identically `true`, literal Listing 1 emits
     `def_false` at every tick while Definition 8 gives `def_true`) and
     `Papers.arxiv_2608_12693.untilLeafLiteral_counterexample_always_zero` (for `□_{[0,5]} p`
     with `p(0) = false` and `p(k) = true` for `k ≥ 1`, literal Listing 1 emits `def_true` at
     tick `5` while Definition 8 gives `def_false`).
   - *Faithful domain and repair*: whenever `1 ≤ lo_c` (which holds for every case-study property
     in Table 1), literal `untilLeafLiteral` matches `untilPos` at every tick
     (`untilLeafLiteral_pos_eq_of_pos`) and matches Definition 8 identically on all `□`/`◇` leaves
     (`untilLeafLiteral_eq_explicit_of_pos_psi_true`). Re-parenthesizing the recurrence to
     `found = (false -> pre(found)) or (in_win and phi and alive)` (`untilLeafFound`) restores
     exact positive-verdict agreement for all `0 ≤ i_start ≤ lo ≤ hi`, including `lo = 0`.

2. **One-tick early-termination lag in `until_leaf` and intermediate-`until` latches
   (`main.tex:412–413, 586, 589, 640–646`, `arXiv:2608.12693`)**:
   Because `alive` updates via `pre(psi)` and `rn` tests `not alive`, when a non-trivial
   precondition `psi` first fails at tick `k < hi_c` (without a prior witness and with
   `¬phi(k)` if `k ≥ lo_c`), `eq:until-neg` is already `true` at tick `k`, while literal
   Listing 1 emits `rn(k) = false` (`unknown`) and closes `def_false` at tick `k + 1` (a behavior
   also noted in the Fig. 1(b) walkthrough at `main.tex:412–413`). The same 1-tick lag occurs in
   the literal intermediate-until latch `av`/`latch_j` (`main.tex:640–646`).
   - *Counterexamples*: `Papers.arxiv_2608_12693.untilLeafLiteral_counterexample_early_lag`
     (the exact Fig. 1(b) parameters `lo = 2, hi = 4, iStart = 0`) and
     `Papers.arxiv_2608_12693.interUntilAggLiteral_counterexample_lag`.
   - *Faithful bounds and repair*: literal Listing 1 is always sound on `rn`
     (`untilLeafLiteral_neg_sound`) and closes within at most 1 tick
     (`untilLeafLiteral_neg_at_most_one_tick_lag`), with zero lag on all `□`/`◇` leaves
     (`untilLeafLiteral_eq_explicit_of_pos_psi_true`). Evaluating current-tick
     `alive_now = alive and (not in_active or psi)` in `rn` (`untilLeaf`, `untilLeafMealy`) and
     using the 0-lag latch `interUntilAgg` yields exact tick-by-tick agreement with Definition 8
     for all well-formed bounded SSTL formulas (`untilLeaf_correct`, `interUntilAgg_eq_untilPair`,
     `synthMealy_sound_and_complete`).

3. **Per-leaf shift-register boundary and warm-up guard (`main.tex:765–769, 786`,
   `arXiv:2608.12693`)**:
   In the per-leaf shift-register recurrence `f_0 = false`, `f_k = false -> pre(f_{k-1}) or
   (lo ≤ k ≤ hi and φ)`, slot `0` does not inspect `φ` when `lo = 0`, and slot `H` outputs
   uninitialized warm-up values during ticks `t < H` before the first copy reaches age `H`.
   - *Counterexamples*: `Papers.arxiv_2608_12693.shiftRegLeafLiteral_counterexample_lo_zero`
     and `Papers.arxiv_2608_12693.shiftRegLeafLiteral_counterexample_warmup`.
   - *Faithful domain and repair*: whenever `1 ≤ lo ≤ hi ≤ H` and `H ≤ t`, literal
     `shiftRegLeafLiteral` is exact (`shiftRegLeafLiteral_exact_of_pos`). Initializing
     `f_0 = (lo ≤ 0 ≤ hi) and φ` (`shiftRegLeaf`, `shiftRegLeafMealy`) and guarding the outer
     `□` readout by `H ≤ t` (`unboundedAlwaysMealy`) yields exact falsification for all
     well-formed bounded inner formulas (`unboundedAlwaysMealy_correct`).

4. **Explicit Kleene verdicts (Definition 8) vs. universal-continuation LTL₃ (Definition 6)**:
   The formalization proves that explicit enumerated verdicts are sound w.r.t. LTL₃ at every tick
   (`explicitVal_infoLE_ltl3Verdict`), coincide identically with LTL₃ on single atomic `◇`/`□`
   formulas (`explicitVal_eq_ltl3Verdict_eventually_atom`,
   `explicitVal_eq_ltl3Verdict_always_atom`) and on arbitrary formulas from the horizon onward
   (`ltl3Verdict_eq_explicitVal_of_horizon_le`), while being strictly less informative prior to
   the horizon on propositional tautologies such as `p ∨ ¬p`
   (`explicitVal_strict_ltl3Verdict_tautology`).
