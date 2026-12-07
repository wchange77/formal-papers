# Lean 4 Formalization: *A case study on parametric verification of failure detectors*

## Formalization Notes

All items below refer to the compiled LaTeX source of Thanh-Hai Tran, Igor Konnov, and Josef Widder, *A case study on parametric verification of failure detectors* (`arXiv:2112.08826v4`, *Logical Methods in Computer Science*, Volume 19, Issue 1 (March 6, 2023) `lmcs:8860`, DOI: `10.46298/lmcs-19(1:17)2023`; entry point `main-journal.tex` with 22 compiled TeX files). All statements are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Literal Biconditional Transitions for `Receive` and `Computation` (`arXiv:2112.08826v4`, `netys20/models.tex` Section 3.2)

#### Source Statement Discrepancy

In `netys20/models.tex` Section 3.2 (`Modeling the Global Distributed Systems`, `arXiv:2112.08826v4`), the global internal sub-round transitions are formulated using logical biconditionals ($\Leftrightarrow$) rather than one-way guarded implications ($\Rightarrow$):

- **Sub-round Receive (`RcvStepLiteral`)**:
  - $\forall i \in 1..N \colon \neg \mathrm{Enabled}(\kappa, i, \mathit{Loc}_{\mathit{rcv}}) \Leftrightarrow \mathit{Frozen}_R(\kappa, \kappa', i)$,
  - $\forall i \in 1..N \colon \mathrm{Enabled}(\kappa, i, \mathit{Loc}_{\mathit{rcv}}) \Leftrightarrow \exists S_1, \dots, S_N \subseteq \mathit{Msg} \colon \mathit{Receiving}(\kappa, \kappa', i, S_1, \dots, S_N)$.
- **Sub-round Computation (`CompStepLiteral`)**:
  - $\forall i \in 1..N \colon \mathrm{Enabled}(\kappa, i, \mathit{Loc}_{\mathit{comp}}) \Leftrightarrow \kappa(i) \xrightarrow{\mathit{comp}_i} \kappa'(i)$,
  - $\forall i \in 1..N \colon \neg \mathrm{Enabled}(\kappa, i, \mathit{Loc}_{\mathit{comp}}) \Leftrightarrow \kappa(i) \xrightarrow{\mathit{stutter}} \kappa'(i)$.

This literal biconditional reading conflicts with two intended properties stated in `arXiv:2112.08826v4`:

1. **Global stuttering (Remark 3.2, `netys20/models.tex:413`)**: Remark 3.2 notes that every sub-round transition relation must allow global stuttering ($\kappa = \kappa'$) when no enabled process moves. Under `RcvStepLiteral`, an inactive process ($\mathrm{active}[i] = \bot$) positioned at a self-looping receive location $\ell \in \mathit{Loc}_{\mathit{rcv}}$ ($\mathit{nextLoc}(\ell) = \ell$, $\mathit{genMsg}(\ell) = \emptyset$, $\mathit{nextVal}(\ell, \emptyset, d) = d$) satisfies $\mathit{Receiving}(\kappa, \kappa, i, \emptyset, \dots, \emptyset)$, so the reverse implication forces $\mathrm{Enabled}(\kappa, i, \mathit{Loc}_{\mathit{rcv}})$ and produces a contradiction for every $\kappa'$. Under `CompStepLiteral`, an inactive process at a self-looping computation location similarly fails stuttering reflexivity $\kappa \to_{\mathit{comp}} \kappa$.
2. **Index projection (Lemma 4.4, `netys20/cutoffswithtranspositions.tex` Section 4.2, proved in `netys20/netys20-appendix.tex` Section 5.3)**: Both single-step `CompStepLiteral` and admissible literal sub-round runs fail $\{0, 1\}$-projection from $N = 3$ to $N = 2$ on well-formed algorithms whose local transition at $\mathit{Loc}_{\mathit{comp}}$ changes only the third peer's entry $\mathit{lvar}[2]$.

Note that for sub-round **Send** (`SndStepLiteral`), the biconditional agrees with the one-way guarded relation whenever $N \ge 1$ because fresh-message insertion strictly changes the buffer `buf[i, 0]` (`sndStepLiteral_iff_sndStepU`).

#### Compiled Lean Counterexamples and Guarded Repair

- [`ProcessModel.lean`](Papers/arxiv_2112_08826/ProcessModel.lean):
  - `sndStepLiteral_iff_sndStepU`: proves `SndStepLiteral A κ κ' ↔ SndStepU A κ κ'` for every `[NeZero N]`.
  - `exists_rcvStepLiteral_deadlock`: exhibits a well-formed algorithm and an all-inactive configuration `κ` with **no** `RcvStepLiteral` successor (`∀ κ', ¬ RcvStepLiteral A κ κ'`), while `RcvStepU A κ κ` holds.
  - `exists_compStepLiteral_not_stutter_refl`: exhibits a well-formed algorithm and an all-inactive configuration `κ` where `¬ CompStepLiteral A κ κ` while `CompStepU A κ κ` holds.
  - `exists_compStepLiteral_proj_fails`: exhibits a well-formed algorithm and a 3-process step `CompStepLiteral A κ₀ κ₁` whose `{0, 1}`-projection fails `CompStepLiteral`, while `CompStepU` is preserved.
- [`TraceEquivalence.lean`](Papers/arxiv_2112_08826/TraceEquivalence.lean):
  - `exists_admissible_literal_proj_fails`: exhibits a well-formed 3-process algorithm and an asynchronous literal sub-round run (`IsLiteralSubroundRun`) in $\mathcal{G}_3$ whose `{0, 1}`-projection has no stuttering-equivalent literal sub-round run in $\mathcal{G}_2$.
- **Resolution adopted**: The main development uses the one-way guarded transitions `SndStepU`, `RcvStepU`, and `CompStep` (`SchedStepT`, `SndStepT`, `RcvStepT`, `CompStepT` in the timed model), which coincide with the intended guarded semantics, preserve stuttering reflexivity (`untimedInternalStep_refl_of_inactive`), and satisfy single-step and admissible-execution index projection (Lemma 4.4) unconditionally.

### 2. Parameter Dependence of the Strong Completeness Safety Guard $g'$ (`arXiv:2112.08826v4`, `forte21/reduction.tex` Section 8.2, Equation (8.6))

#### Source Statement Discrepancy

In `forte21/reduction.tex:82–85` (Section 8.2, Equation (8.6) in `arXiv:2112.08826v4`), the reduction of Strong Completeness to a safety invariant introduces a guard $g' > 0$ on the ghost crash-duration counter $\mathit{howLongFromSCrash}$ and states:

> *"Moreover, the value of $g'$ depends only on the values of $\Delta$ and $\Phi$."*

for the safety property

$$\mathbf{G}\big(\mathit{howLongFromSCrash} = g' \Rightarrow ((\neg \mathit{Correct}(1) \land \mathit{Correct}(2)) \Rightarrow \mathit{Suspected}(2, 1))\big).$$

That $(\Delta, \Phi)$-only dependence holds when the initial timeout $\mathit{timeout}_{\mathrm{init}}$ is itself fixed as a function of $(\Delta, \Phi)$ (as in `forte21/experiments-unknown.tex` Table 4, row 3, where $\mathit{timeout}_{\mathrm{init}} = 6 \times \Phi + \Delta$), but does not hold when $\mathit{timeout}_{\mathrm{init}}$ is unconstrained ($\ge 6 \times \Phi + \Delta$ in Table 4 row 4, or arbitrary $= \star$ in Table 4 row 5): if the sender crashes immediately in round $0$ before sending any message, the receiver's waiting clock increments at most once per 4-sub-round global round while $\mathit{howLongFromSCrash}$ increments on every sub-round step, so the receiver cannot suspect the crashed sender before $\mathit{waitingTime}$ reaches $\mathit{timeout}_{\mathrm{init}}$. Choosing $\mathit{timeout}_{\mathrm{init}} > g'(\Delta, \Phi)$ therefore provides a counterexample to Equation (8.6) at $\mathit{howLongFromSCrash} = g'(\Delta, \Phi)$ for every candidate function $g' : \mathbb{N} \to \mathbb{N} \to \mathbb{N}$ and every pair of bounds $(\Delta, \Phi) \in \mathbb{N}^2$.

#### Compiled Lean Counterexample and Guard Repair

- [`ChandraTouegLiveness.lean`](Papers/arxiv_2112_08826/ChandraTouegLiveness.lean):
  - `exists_no_timeoutInit_indep_scGuard`: proves that for **every** function `g' : ℕ → ℕ → ℕ` and **every** `Δ Φ : ℕ` (including all positive bounds `Δ ≥ 1, Φ ≥ 1`), there exist `timeoutInit : ℕ` and an admissible 2-process partial-synchrony execution `π` (`IsAdmissiblePartialSync (chandraTouegAlg timeoutInit) Δ Φ π`) that violates `scSafetyFormula ... (g' Δ Φ)`.
  - `ctSCGuard` and `ct_sc_safety_guard`: parameterizing the safety guard as `ctSCGuard (timeoutInit Δ Φ : ℕ) : ℕ` (incorporating `timeoutInit` alongside `Δ` and `Φ`) restores Equation (8.6) (`ct_sc_safety_guard`) for every `timeoutInit Δ Φ N : ℕ`.
  - `ct_pair_strongCompleteness`, `ct_strongCompletenessLTL`, and `ct_strongCompletenessLTL_admissible`: the headline $N$-process Strong Completeness liveness theorem holds unconditionally for all `timeoutInit Δ Φ N : ℕ` with zero extra hypotheses.

## Source & Attribution

- **Title**: *A case study on parametric verification of failure detectors*
- **Author(s)**: Thanh-Hai Tran, Igor Konnov, Josef Widder
- **Copyright**: Copyright © 2021 Thanh-Hai Tran, Igor Konnov, Josef Widder (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.08826v4 (`arXiv:2112.08826v4`, submitted `2021-12-16`, updated `2023-03-03`); DOI: https://doi.org/10.46298/lmcs-19(1:17)2023; Logical Methods in Computer Science, Volume 19, Issue 1 (March 6, 2023) lmcs:8860
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized source version**: `arXiv:2112.08826v4` (submitted `2021-12-16`, updated `2023-03-03`; *Logical Methods in Computer Science* Vol. 19(1:17), 2023; compiled entry point `main-journal.tex` with 22 compiled TeX files).
- **Canonical carriers**: Built directly over `LTL.Formula`, `LTL.Formula.Satisfies`, and `LTL.suffix` from `PaperLib.Logic.Temporal.Syntax`, together with `Equiv.Perm (Fin N)` and `Set` from Mathlib.
- **Benchmark & tool-experiment boundary**: Formal tool-encoding equations, abstractions, timer bounds, and concrete buffer figures (`IvySendFreshMsgPred`, `TimerStepTLA`, `addFreshMsgPred_after_incMsgAgeCounter`, `figure_incMsgAge_six_twelve`, `delivery_example_*`) from `forte21/experiments-fixed.tex` and `forte21/experiments-unknown.tex` are proved in `EncodingReduction.lean`. Empirical runtime measurements and solver logs from external runs of TLC, Apalache, FAST, and IVy lie outside mathematical theorem proving and are not modeled as formal theorems.
- **Representation note on Equation (7.11) (`forte21/encoding.tex`)**: In mathematical arithmetic over $\mathbb{Z}$, the index guard $0 \le x \le \Delta - 2$ is equivalent to $x + 2 \le \Delta$ (`int_sub_two_range_iff`), which agrees with truncating subtraction on `ℕ` whenever $\Delta \ge 2$ (`incMsgAgeAbstractPred_iff_nat_sub`) while avoiding spurious satisfaction of $x = 0$ at $\Delta = 1$ under `ℕ`-subtraction (`incMsgAgeAbstractPred_one_vs_nat_sub`).
- **Source discrepancies (`arXiv:2112.08826v4`)**: See `## Formalization Notes` for (1) the statement discrepancy between the literal biconditional sub-round transitions in `netys20/models.tex` Section 3.2 and both Remark 3.2 and index projection (Lemma 4.4 in Section 4.2, proved in Section 5.3), and (2) the parameter-dependence discrepancy in Equation (8.6) (`forte21/reduction.tex` Section 8.2, lines 82–85) for unconstrained initial timeouts (`timeoutInit`), together with the compiling Lean counterexamples and amended formulations.

## Module Map

All declarations live inside `namespace Papers.arxiv_2112_08826`, exported through [Papers/arxiv_2112_08826.lean](Papers/arxiv_2112_08826/):

- [`TemporalStutter.lean`](Papers/arxiv_2112_08826/TemporalStutter.lean): Stuttering partitions (`StutterPartition`), stuttering equivalence (`StutterEquiv`) as an equivalence relation, suffix matching, trace lifting across constant-stuttering prefixes and tails, LTL formula mapping (`mapFormula`), `LTL\X` next-free invariance (`IsNextFree.satisfies_congr_of_stutterEquiv`), counterexample to next-time invariance (`exists_not_stutterInvariant_next`), and finite indexed conjunction schemas (`finAllConj`, `finNeqConj`, `finPairConj`).
- [`ProcessModel.lean`](Papers/arxiv_2112_08826/ProcessModel.lean): Symmetric point-to-point algorithm templates (`SymPointToPointAlg`, `TemplateState`, `TemplateStep`), untimed and age-tagged global configurations (`GlobalConfig`, `UntimedConfig`, `TimedConfig`), sub-round transitions (`SchedStepU`, `SndStepU`, `RcvStepU`, `CompStep`, `SchedStepT`, `SndStepT`, `RcvStepT`, `CompStepT`), partial synchrony constraints `(PS1)` and `(PS2)` (`HoldsPS1`, `HoldsPS2`), permutation symmetry (`symProcTemp`, `symGlobalSys_untimed`, `symGlobalSys_timed`), and the literal biconditional counterexamples (`exists_rcvStepLiteral_deadlock`, `exists_compStepLiteral_not_stutter_refl`, `exists_compStepLiteral_proj_fails`).
- [`EncodingReduction.lean`](Papers/arxiv_2112_08826/EncodingReduction.lean): Predicate and bitmask-counter message-buffer encodings (`existsMsgOfAge`, `AddFreshMsgPred`, `IvySendFreshMsgPred`, `MsgDeliveryPred`, `IncMsgAgeUnboundedPred`, `counterAgePred`), old-message abstraction (`abstractOldPred`, `IncMsgAgeAbstractPred`, `incMsgAgeCounter`), relative-speed timers (`TimerStep`, `TimerStepTLA`), and liveness-to-safety reductions for Eventual Strong Accuracy and Strong Completeness (`esa_bounded_timeout_ltl`, `esa_safety_implies_liveness`, `sc_bounded_hlfsc_ltl`, `sc_safety_implies_liveness`).
- [`TraceEquivalence.lean`](Papers/arxiv_2112_08826/TraceEquivalence.lean): Admissible execution classes across unrestricted untimed, synchronous, asynchronous, unconstrained timed, and partial-synchrony regimes (`IsAdmissibleU`, `IsAdmissibleSync`, `IsAdmissibleAsync`, `IsAdmissibleTimed`, `IsAdmissiblePartialSync`), two-index and one-index process projections (`globalProjTwo`, `globalProjOne`), projection preservation (`globalProjTwo_isAdmissible*`, `globalProjOne_isAdmissible*`), and admissible-execution refutation of the literal biconditional model (`exists_admissible_literal_proj_fails`).
- [`TraceRefilling.lean`](Papers/arxiv_2112_08826/TraceRefilling.lean): Configuration and transition refilling (`refillGlobalTwo`, `refillGlobalOne`), preservation of `(PS1)` and `(PS2)` under refilling, admissible execution lifting (`exists_refilled_isAdmissible*`), and abstract `LTL\X` trace equivalence (`TraceEquiv`, `traceEquivTwo_isAdmissible*`, `traceEquivOne_isAdmissible*`).
- [`ChandraTouegModel.lean`](Papers/arxiv_2112_08826/ChandraTouegModel.lean): Formalization of the Chandra–Toueg eventually perfect failure detector (`chandraTouegAlg`, `CTLoc`, `CTDatum`), crash permanence, pairwise and global LTL specifications (`strongAccuracyLTL`, `eventualStrongAccuracyLTL`, `strongCompletenessLTL`), round timing bounds under `(PS2)`, and the inductive safety guard proving parametric Strong Accuracy (`ct_esa_safety_guard`, `ct_pair_strongAccuracy`, `ct_strongAccuracyLTL`).
- [`ChandraTouegLiveness.lean`](Papers/arxiv_2112_08826/ChandraTouegLiveness.lean): Unconditional Eventual Strong Accuracy (`ct_eventualStrongAccuracyLTL_admissible`), unconditional Strong Completeness (`ct_strongCompletenessLTL_admissible`), admissible partial-synchrony run witness (`exists_ct_partialSync_run`), tightness counterexamples (`exists_ct_small_timeout_violates_sa`, `exists_ct_unboundedDelay_violates_esa`, `exists_no_timeoutInit_indep_scGuard`), and synchronous Strong Completeness (`ct_sync_strongCompleteness_admissible`).
- [`CutoffVerification.lean`](Papers/arxiv_2112_08826/CutoffVerification.lean): Quantifier-movement equivalences (`propMoveQuantifiersOne`, `propMoveQuantifiersTwo`, `propMoveQuantifiers`), 1-index and 2-index cutoff theorems across all five execution regimes (`thmNCutoffOneIndex*`, `thmNCutoffTwoIndexes*`), crash-permanence vs. always-correct equivalence (`AlwaysCorrect`), and Chandra–Toueg cutoffs and `(1, 0)` symmetry reductions (`ct_strongCompleteness_cutoff*`, `ct_eventuallyStrongAccuracy_cutoff*`, `ct_strongAccuracy_cutoff_PartialSync`).
- [`OneSenderOneReceiver.lean`](Papers/arxiv_2112_08826/OneSenderOneReceiver.lean): The one-sender / one-receiver abstraction (`OneSenderOneReceiverState`), projection and canonical 2-process lifting (`osorProj`, `osorLift`), exact trace equivalence (`traceEquiv_two_osor_partialSync`), end-to-end equivalence with the `N ≥ 2` Chandra–Toueg specifications (`ct_osor_strongCompleteness_cutoff`, `ct_osor_eventuallyStrongAccuracy_cutoff`, `ct_osor_strongAccuracy_cutoff`), direct safety/liveness verification (`ct_osor_strongAccuracy`, `ct_osor_eventualStrongAccuracy`, `ct_osor_strongCompleteness`), and non-vacuity witness (`exists_ct_osor_partialSync_run`).
