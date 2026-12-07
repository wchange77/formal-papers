# Monitoring Hyperproperties with Circuits (`arXiv:2202.11570`)

Lean 4 (`v4.36.0`) formalization of:

> Luca Aceto, Antonios Achilleos, Elli Anastasiadi, and Adrian Francalanza,
> *Monitoring hyperproperties with circuits*, `arXiv:2202.11570`.

All definitions, operational semantics, synthesis constructions, soundness and violation-completeness theorems (Proposition 1), Appendix Lemma 1, Section 3.1 `AC⁰` circuit-complexity bounds, and worked witnesses (Examples 1–2 / Figure 1) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom or megatheorem axioms.

## Source & Attribution

- **Title**: *Monitoring hyperproperties with circuits*
- **Author(s)**: Luca Aceto, Antonios Achilleos, Elli Anastasiadi, Adrian Francalanza
- **Copyright**: Copyright © 2022 Luca Aceto, Antonios Achilleos, Elli Anastasiadi, Adrian Francalanza (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.11570 (`arXiv:2202.11570`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Canonical Carriers Reused

- **`Cslib.Foundations.Data.OmegaSequence`** (`Cslib.ωSequence`): Infinite execution traces `t ∈ Act^ω`.
- **`Cslib.Foundations.Semantics.LTS`** (`Cslib.LTS`, `Cslib.HasTau`, `LTS.MTr`, `LTS.τSTr`, `LTS.CanReach`): Regular-monitor and single-trace instrumentation labelled transition systems.
- **`Cslib.Computability.Circuit`** (`Cslib.Circuits.Circuit`, `Circuit.Computes`, `Circuit.depth`, `Circuit.size`): Boolean circuit representation and evaluation.
- **`CslibFrontier.Computability.Circuit.Boolean`** (`Cslib.Circuits.Boolean.Unbounded`, `Cslib.Circuits.Boolean.AC0`): Unbounded fan-in Boolean basis (`¬`, unbounded `∧`/`∨`) and the constant-depth circuit complexity class `AC⁰`.
- **`Mathlib.Order.FixedPoints`** (`OrderHom.gfp`, `OrderHom.le_gfp`, `OrderHom.map_gfp`): Knaster–Tarski greatest-fixed-point semantics for `sHML`.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2202_11570` | Public umbrella re-exporting all submodules |
| `Papers.arxiv_2202_11570.Logic` | `sHML`, `Hyper¹-sHML` (Def 1), Knaster–Tarski semantics, Example 1 |
| `Papers.arxiv_2202_11570.RegularMonitor` | Regular monitors (`Cslib.LTS`), `regSyn`, soundness & violation completeness |
| `Papers.arxiv_2202_11570.CircuitMonitor` | Circuit monitors `Cmon`/`Cmon_k` (Def 2), bit-encoded SOS rules (Fig 2), Def 3, `Syn` (Def 4) |
| `Papers.arxiv_2202_11570.Permutation` | Trace-permutation equivariance for finite-set acceptance and rejection |
| `Papers.arxiv_2202_11570.Complexity` | Unbounded-fan-in Boolean circuits, depth `≤ φ.size`, and `AC⁰` membership (Sec 3.1) |
| `Papers.arxiv_2202_11570.Soundness` | Soundness of `Syn(φ)` (Prop 1) and Appendix Lemma 1 (sync rules + counterexample) |
| `Papers.arxiv_2202_11570.Completeness` | Multi-step parallel composition and violation completeness of `Syn(φ)` (Prop 1) |
| `Papers.arxiv_2202_11570.Examples` | Example 2 / Figure 1 witness, positive non-vacuity witness, guardedness sharpness witness |

## Paper-to-Lean Mapping

| Paper item (`main.tex`) | Lean declaration (`namespace Papers.arxiv_2202_11570`) |
| :--- | :--- |
| Definition 1 (`main.tex:258-289`, `Hyper¹-sHML` syntax & semantics) | `SHML`, `SHML.eval`, `Hyper1SHML`, `Hyper1SHML.SatisfiesTuple`, `Hyper1SHML.SatisfiesSet` |
| Example 1 (`main.tex:305-306`, ) | `ex1Formula`, `ex1Formula_isClosed`, `ex1Formula_isGuarded`, `ex1Formula_satisfiesSet_iff` |
| Definition 2 (`main.tex:317-329`, `Cmon` & `Cmon_k`) | `CircuitMonitor`, `KaryMonitor`, `CircuitMonitor.family` |
| Configurations & Figure 2 SOS rules (`main.tex:357-359, 451-551`) | `GateVal`, `Config`, `GateStep`, `InstrConfig`, `InstrStep`, `InstrReach` |
| Enumeration-order invariance (`main.tex:566-573`) | `CircuitMonitor.accepts_comp_equiv`, `CircuitMonitor.rejects_comp_equiv`, `CircuitMonitor.acceptsFinset_iff_forall`, `CircuitMonitor.rejectsFinset_iff_forall` |
| Definition 3 (`main.tex:566-573`, soundness & violation completeness) | `CircuitMonitor.AcceptsFinset`, `CircuitMonitor.RejectsFinset`, `CircuitMonitor.IsSound`, `CircuitMonitor.IsViolationComplete` |
| Definition 4 (`main.tex:578-585`, synthesis `Syn(-)`) | `syn`, `regSyn`, `gateCount_syn`, `depth_syn` |
| Proposition 1 (`main.tex:587-600`, `\label{{prop:viol_comp}}`) | `syn_sound_tuple`, `syn_sound`, `syn_violationComplete_tuple`, `syn_violationComplete`, `syn_sound_and_violationComplete` |
| Section 3.1 Runtime costs (`main.tex:602-609`, depth `≤ |φ|`, `AC⁰`) | `CircuitMonitor.toBooleanCircuit`, `CircuitMonitor.toBooleanCircuit_computes`, `syn_toBooleanCircuit_size`, `syn_toBooleanCircuit_depth_le_size`, `syn_booleanLanguage_mem_AC0` |
| Appendix Lemma 1 (`main.tex:639-659`, ) | `appendix_lemma_sync_or`, `appendix_lemma_sync_and`, `appendix_lemma_unrestricted_counterexample`, `parallel_compose_or`, `parallel_compose_and` |
| Example 2 / Figure 1 (`main.tex:360-449`, ) | `ex2Traces`, `ex2TraceSet`, `ex2_not_satisfiesSet`, `ex2_syn_rejectsFinset`, `ex2_toBooleanCircuit_eval_false` |
| Non-vacuity & sharpness witnesses | `ex1_pos_satisfiesSet`, `ex1_pos_syn_not_rejectsFinset`, `ex1_pos_toBooleanCircuit_eval_true`, `unguarded_stalls_sync_rejection` |

## Formalization Notes

1. **Appendix Lemma 1 (`main.tex:639-659`, `arXiv:2202.11570`)**:
   - In the source LaTeX, `main.tex:647` prints $s'_{M_1 \wedge M_2}$ inside the $M_1 \vee M_2$ bullet, `main.tex:650` prints $\overrightarrow{m_2} \cup \overrightarrow{m_2}$ in place of $\overrightarrow{m_1} \cup \overrightarrow{m_2}$, and `main.tex:662-663` transposes $\sqcap$ and $\sqcup$ in the closing prose sentence.
   - More substantially, the statement at `main.tex:639-651` writes unlabelled single-step transitions ($\to$) for the premises and conclusion, whereas a single `InstrStep` of $M_1 \vee M_2$ or $M_1 \wedge M_2$ cannot simultaneously execute two independent internal gate updates `s₁ → s₁'` and `s₂ → s₂'` (since each `GateStep` updates at most one child sub-circuit). This obstruction is formally verified in `Papers.arxiv_2202_11570.appendix_lemma_unrestricted_counterexample` under standard Lean axioms.
   - The actual proof in `main.tex:653-659` combines synchronous trace-action steps (`InstrStep.syncAct`); we formalize that exact single-step synchronous composition as `Papers.arxiv_2202_11570.appendix_lemma_sync_or` and `Papers.arxiv_2202_11570.appendix_lemma_sync_and`, and prove multi-step parallel composition for arbitrary runs of closed guarded circuit monitors as `Papers.arxiv_2202_11570.parallel_compose_or` and `Papers.arxiv_2202_11570.parallel_compose_and`, which drives the inductive step of Proposition 1 (`syn_violationComplete_tuple`).
2. **Guarded recursion in `sHML` (Proposition 1, `main.tex:587-600`)**:
   - Following Aceto et al. (POPL 2019), recursive `sHML` formulas are taken to be closed (`Hyper1SHML.IsClosed`) and guarded (`Hyper1SHML.IsGuarded`, every bound recursion variable occurs beneath an action prefix `[a]`).
   - Soundness (`syn_sound`) and single-trace violation completeness (`regSyn_violationComplete`) hold for all closed formulas without guardedness. Under the synchronous circuit instrumentation rule (Rule 3, `main.tex:540-541`), however, an unguarded sub-formula such as $\max x.\, x$ compiles to $\mathrm{rec}\, x.\, x$, which only takes $\tau$-steps and blocks sibling monitors on the same trace from observing visible actions. `Papers.arxiv_2202_11570.unguarded_stalls_sync_rejection` formally witnesses that `(∀_π [a] ff) ⊓ (∀_π (max x. x))` is closed and violated by $\{a^\omega\}$ yet cannot be rejected by `Syn` under synchronous `InstrStep`.
3. **Bit-vector initialization & trace-set cardinality**:
   - `main.tex:359` describes $2^\ell - 1$ parenthetically as "a sequence of $\ell$-many zeros", whereas Figure 1 (`main.tex:368, 371-372`) and Figure 2 (`main.tex:457-470`) initialize $\ell$-ary gates to $\ell$-many ones (`11`, `111`) cleared bit by bit down to `0`. Our `GateVal.initCode ℓ` follows the mathematical formula $2^\ell - 1$ and Figures 1–2.
   - All results hold uniformly for every `k : ℕ` (every finite trace set `T : Finset (ωSequence Act)`, including `k = 0` and `k = 1`, generalizing `k > 0` / `k > 1`).
