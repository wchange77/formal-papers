# Fixed Parameter Tractable Linearizability Monitoring (`arXiv:2509.05586`)

Lean 4 (`v4.36.0`) formalization of all mathematical definitions, algorithms, lemmas, propositions,
corollaries, and theorems in Sections 2–6 and Appendices A–C of *Fixed Parameter Tractable
Linearizability Monitoring* by Lee Zheng Han and Umang Mathur (`arXiv:2509.05586`, PLDI 2026,
`doi:10.1145/3808315`), verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`). Section 7 (`empirical.tex`) reports empirical C++ runtime evaluations and plots,
which are outside the mathematical formalization scope.

## Source & Attribution

- **Title**: *Fixed Parameter Tractable Linearizability Monitoring*
- **Author(s)**: Lee Zheng Han, Umang Mathur
- **Copyright**: Copyright © 2026 Lee Zheng Han, Umang Mathur (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.05586 (`arXiv:2509.05586`); DOI: https://doi.org/10.1145/3808315; Proc. ACM Program. Lang. 10, PLDI, Article 237 (June 2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

General reusable foundations added to `PaperLib`:

- `PaperLib.Order.Interval.IntervalOrderIdeals`: strict intervals (`StrictInterval`), interval
  orders (`isIntervalOrder_precedes`), finite downward-closed ideals (`idealsFinset`), frontiers
  (`frontierOf`), ideal transition edges (`idealEdges`), and parameterized vertex/edge bounds
  `1 + n * 2^(k - 1)` and `n * k * 2^(k - 1)` for `k`-chain decompositions.
- `PaperLib.Computability.FormalLanguage.LanguageReachability`: finite labeled directed graphs
  (`FinLabeledDigraph`), `LanguageReachable`, Myhill–Nerode `Indistinguishable`, the
  `IsAlphaOrderOblivious` hierarchy over `Cslib.FLTS`, layered representative-pruning DP on graded
  permutation-consistent DAGs (`repReach_eq_true_iff`), and Chomsky Normal Form CYK reachability on
  acyclic labeled graphs (`mem_cykDagTable_iff`, `cykDagReach_eq_true_iff`).

Paper-specific modules under `namespace Papers.arxiv_2509_05586` (exported via
`Papers/arxiv_2509_05586.lean`):

- `Papers/arxiv_2509_05586/Defs.lean`: Sections 2 and 3 (`prelim.tex`, `lang-reachability.tex`) —
  operations, concurrent histories, interval happens-before orders, `ADTSpec`, point and order
  linearizability, the frontier graph `frontierGraph H`, **Proposition 3.1**
  (`prop_3_1_order_walk_correspondence`, `prop_3_1_point_walk_correspondence`), **Corollary 3.2**
  (`cor_3_2_orderLinearizable_iff_languageReachable`,
  `cor_3_2_pointLinearizable_iff_languageReachable`), and **Lemma 3.3**
  (`lem_3_3_frontierGraph_size`).
- `Papers/arxiv_2509_05586/OrderOblivious.lean`: Section 4 (`order-oblivious.tex`, `oodt.tex`,
  `oodt-specs.tex`, `k-oodt.tex`, `k-oodt-specs.tex`, `oodt-algo.tex`, `algo/oodt.tex`) —
  **Definitions 4.1 & 4.3** (`IsOODT`, `IsAlphaOODT`), all 9 Figure 2 data types (`setSpec`,
  `multisetSpec`, `priorityQueueSpec`, `counterSpec`, `faaRegisterSpec`, `semaphoreSpec`,
  `casRegisterSpec`, `mutexSpec`, `sizeVisibleStackSpec`), **Proposition 4.2**
  (`prop_4_2_oodt_catalog`), Figure 3 `registerSpec` and `mapSpec`, **Proposition 4.4**
  (`prop_4_4_register_and_map`), **Algorithm 1** (`oodtLin`), **Theorem 4.5**
  (`thm_4_5_alpha_oodt_fpt`), and concurrent witness `nonvacuous_counter_fpt_witness`.
- `Papers/arxiv_2509_05586/Stack.lean`: Sections 5.1 and 5.2 (`stack.tex`, `algo/stack-algo.tex`) —
  **Definition 5.1** (`IsCFDT`), **Algorithm 2** (`stackLin`), **Theorem 5.2**
  (`thm_5_2_cfdt_fpt`), Figure 1 `stackSpec`, `not_isAlphaOODT_stackSpec`, `reducedStackSpec`,
  `stackCNFGrammar`, and **Proposition 5.3** (`prop_5_3_stack_cfg_language`,
  `prop_5_3_stack_cfg_inter_gamma`, `prop_5_3_frontierGraph_reach_iff`,
  `isContextFree_reducedStackSpec_inter`).
- `Papers/arxiv_2509_05586/StackReductions.lean`: Section 5.2 (`stack.tex:264-311`) — reductions
  eliminating failed `pop`/`peek` operations (`buildHBot`, **Proposition 5.6**
  `prop_5_5_fail_elimination`) and unmatched `push` operations (`buildHMatch`,
  **Proposition 5.7** `prop_5_6_well_matched_reduction`).
- `Papers/arxiv_2509_05586/StackSubcubic.lean`: Section 5.2 and Appendices A–B
  (`stack.tex:211-262`, `app/app_stack.tex`, `app/app_stack_subcubic.tex`) — CNF entry uniqueness
  `card_stack_cykTable_le_one`, `fastStackReach`, **Lemma 5.4**
  (`lem_5_3_stack_cubic_reachability`), **Lemma B.1** (`lem_B_1_tran_clo_card`),
  `cnfMatPow`/`cnfTransClo` (**Lemma A.1** `lem_A_1_lt_reduce`), and Boolean matrix multiplication
  encoding/decoding (**Lemma A.3 / Lemma B.2** `lem_A_3_mm_bmm_reduce`).
- `Papers/arxiv_2509_05586/StackValiant.lean`: Section 5.2 and Appendix A
  (`stack.tex:246-262, 312-319`, `app/app_stack_subcubic.tex`) — Valiant's divide-and-conquer
  completion (`valiantComplete`, `valiantTransClo`, **Lemma A.2** `lem_A_2_t_mm_reduce`), sub-cubic
  recurrence bound (**Lemma 5.5** `valiantTransCloCost_le_of_gt_four`,
  `lem_5_4_stack_subcubic_reachability`), end-to-end monitor `fullStackMonitor` /
  `fullStackMonitorSubcubic`, **Theorem 5.8** (`thm_5_7_stack_fpt`), and concurrent witness
  `nonvacuous_stack_fpt_witness`.
- `Papers/arxiv_2509_05586/Queue.lean`: Section 6.1 and Appendix C.1 (`queue.tex`,
  `queue-rewrite-system.tex`, `app/app_queue_rewrite.tex`) — Figure 1 `queueSpec`,
  `not_isAlphaOODT_queueSpec`, `QueueRewrite`, `QueueSurvives`, **Lemma C.1**
  (`lem_C_1_queue_rewrite_invariant`), and **Lemma 6.1** (`lem_6_1_queue_rewrite_correctness`,
  `lem_6_1_queue_rewrite_values`).
- `Papers/arxiv_2509_05586/QueueIdeals.lean`: Section 6.2 and Appendix C.2
  (`queue-language-reachability.tex:140-207`, `app/app_queue_reachability.tex`) — **Definition 6.2**
  (`QueueIdealRel`), **Lemma C.2** (`lem_C_2_enabled_edge_commutation`), **Lemma C.3**
  (`lem_C_3_queue_sequence_split`), **Lemma C.4** (`lem_C_4_queue_ideal_rel_sound`), **Lemma C.5**
  (`lem_C_5_queue_ideal_rel_complete`), and **Lemma 6.3** (`lem_6_2_queue_reachability_correctness`).
- `Papers/arxiv_2509_05586/QueueReachability.lean`: Section 6.2 (`algo/queue-algo.tex`,
  `queue-language-reachability.tex:212-246`) — **Algorithm 3** (`queueLin`), table bounds
  `card_queueIdealTable_le_one` and `card_queueIdealTable_le_procs`, **Corollary 6.4**
  (`cor_6_3_queue_lin_correct`), **Theorem 6.5** (`thm_6_4_queue_fpt`), and concurrent witness
  `nonvacuous_queue_fpt_witness`.

## Formalization Notes

All results of `arXiv:2509.05586` (Sections 2–6 and Appendices A–C) hold and are proved under
standard Lean axioms. Several minor statement clarifications and boundary conditions identified
during formalization are documented below together with their corresponding compiled Lean witnesses:

1. **Cross-process endpoint ties vs. strict open-interval point-linearizability
   (`prelim.tex:68, 79-85` and `lang-reachability.tex:75-97`, `arXiv:2509.05586`)**:
   In `prelim.tex:68`, happens-before is defined by strict separation `o₁ <_H o₂ ↔ res(o₁) < inv(o₂)`
   (so `res(o₁) = inv(o₂)` on distinct processes leaves `o₁` and `o₂` incomparable), whereas
   `prelim.tex:79-85` requires injective linearization points inside the open intervals
   `(inv(o), res(o))`. If `o₂` over `[1, 2]` and `o₁` over `[2, 3]` share the boundary timestamp
   `2` on distinct processes, `o₁` precedes `o₂` along a valid `(∅, H)`-walk in `frontierGraph H`,
   yet any open-interval point choice forces `pt(o₂) < 2 < pt(o₁)`
   (`Papers.arxiv_2509_05586.not_pointLinearizable_of_frontierReachable_endpoint_tie`).
   Proposition 3.1 and Corollary 3.2 hold unconditionally for `<_H` order-linearizations
   (`Papers.arxiv_2509_05586.prop_3_1_order_walk_correspondence`,
   `Papers.arxiv_2509_05586.cor_3_2_orderLinearizable_iff_languageReachable`) and for strict
   open-interval point-linearizations under the standard distinct-endpoint convention
   `H.NoEndpointTie` (`Papers.arxiv_2509_05586.prop_3_1_point_walk_correspondence`,
   `Papers.arxiv_2509_05586.cor_3_2_pointLinearizable_iff_languageReachable`).
2. **Empty-history `0`-step walk convention (`lang-reachability.tex:22` and `stack.tex:266`,
   `arXiv:2509.05586`)**:
   When `H = ∅`, `s_H = t_H = ∅` and the empty trace `ε` linearizes `H`, which requires `0`-step
   walks (`k ≥ 0`) rather than `k > 0` in `lang-reachability.tex:22`
   (`Papers.arxiv_2509_05586.empty_history_no_positive_walk`); similarly,
   `Papers.arxiv_2509_05586.isOrderLinearizable_stackSpec_empty` handles the `H = ∅` case prior to
   Propositions 5.6 and 5.7 (`stack.tex:266`), where `buildHBot` requires `min_{o ∈ H} inv(o) > 0`.
3. **Figure 2 `CAS-Register` failed-step target state and `Mutex` reentrant `acq` transition
   (`oodt-specs.tex`, `arXiv:2509.05586`)**:
   In Figure 2 (`oodt-specs.tex`), the literal `cas-register` failed-step rule writes the target
   state as `s' = v` rather than leaving the register unchanged (`s' = s`), which breaks
   order-obliviousness in `literalCasRegisterSpec` (as witnessed by
   `Papers.arxiv_2509_05586.not_isOODT_literalCasSpec`); and the literal `mutex` `acq_ok` rule
   permits reentrant acquisition (`s ∈ {⊥, p}`) without tracking reentrancy depth, which also
   breaks order-obliviousness in `literalMutexSpec` (as witnessed by
   `Papers.arxiv_2509_05586.not_isOODT_literalMutexSpec`). With the standard non-mutating
   `cas_fail` (`s' = s`) in `casRegisterSpec` and non-reentrant `acq_ok` (`s = none`) in
   `mutexSpec`, all 9 data types of Figure 2 satisfy `IsOODT`
   (`Papers.arxiv_2509_05586.prop_4_2_oodt_catalog`).
4. **Figure 3 `Map` `del_ok(k)` target state (`k-oodt-specs.tex`, `arXiv:2509.05586`)**:
   In Figure 3 (`k-oodt-specs.tex`), the literal `map` `del_ok(k)` rule writes the target state as
   `s` instead of `s \ {k}`, leaving the deleted key present in `literalMapSpec` (as witnessed by
   `Papers.arxiv_2509_05586.not_remove_effective_literalMapSpec`). With the standard key-removing
   target state `s \ {k}` in `mapSpec`, Proposition 4.4 holds in full
   (`Papers.arxiv_2509_05586.prop_4_4_register_and_map`).
5. **`Stack` CNF grammar alphabet $\Sigma^{\mathcal{V}_H}_{\mathsf{stack}}$ vs. history sub-alphabet
   $\Gamma_H$ (`stack.tex:178`, `arXiv:2509.05586`)**:
   The grammar $\mathcal{C}^{\mathcal{V}_H}_{\mathsf{stack}}$ (`stackCNFGrammar`) generates all
   non-empty reduced stack sequences over $\mathcal{V}_H$, including operations whose value appears
   in `H` even if that specific method/value pair does not belong to $\Gamma_H$
   (`Papers.arxiv_2509_05586.stack_cfg_language_ne_inter_gamma_star`). Because every edge label of
   `frontierGraph H` lies in $\Gamma_H$, reachability on `frontierGraph H` coincides identically
   (`Papers.arxiv_2509_05586.prop_5_3_stack_cfg_language`,
   `Papers.arxiv_2509_05586.prop_5_3_stack_cfg_inter_gamma`,
   `Papers.arxiv_2509_05586.prop_5_3_frontierGraph_reach_iff`), and filtering leaf rules to
   $\Gamma_H$ (`stackCNFGrammarFiltered`) yields exact equality with
   $\mathcal{S}_{\mathsf{rstack}} \cap \Gamma_H^*$
   (`Papers.arxiv_2509_05586.isContextFree_reducedStackSpec_inter`).
6. **`Stack` well-matched reduction `rev` argument/return swap (`stack.tex:298`,
   `arXiv:2509.05586`)**:
   In the transformation $\mathsf{rev}$ of Proposition 5.7 (`stack.tex:298`), changing only the
   method name via `m^rev(push) = pop` and `m^rev(pop) = push` while keeping `arg(o)` and `ret(o)`
   unchanged maps a `push(v)_ok` operation to an invalid `pop(v)_ok` operation (with argument `v`
   and return `ok` instead of `pop()_v`), causing the mirrored history to fail linearizability
   (`Papers.arxiv_2509_05586.not_linearizable_literalRev_push`). Swapping argument and return values
   in `dualStackAlpha` so that `push(v)_ok ↦ pop()_v` and `pop()_v ↦ push(v)_ok` (while preserving
   `peek()_v`) in `revStackOp` / `buildHMatch` yields the exact bidirectional equivalence of
   Proposition 5.7 (`Papers.arxiv_2509_05586.prop_5_6_well_matched_reduction`).
7. **Sub-cubic `Stack` recurrence log-free geometric convergence and `k^ω` factor
   (`stack.tex:251` and `app/app_stack_subcubic.tex:67, 75-76`, `arXiv:2509.05586`)**:
   In `app_stack_subcubic.tex:67, 75-76`, the dyadic recurrence
   `T(N) ≤ 2 T(N/2) + O(MM(N))` with `MM(N) = O((k N)^ω)` and `ω ≥ 2` has ratio `2 / 2^ω ≤ 1/2 < 1`
   whenever `ω > 1` (so the geometric series converges to `O(k^ω N^ω)` without an extra `log N`
   factor; cf. `Papers.arxiv_2509_05586.not_asymp_pow_mul_log_le_pow` for line 75–76 and
   `Papers.arxiv_2509_05586.valiantTransCloCost_le_of_gt_four` for the log-free geometric bound),
   and substituting `BMM(2kN + 2N)` contributes the factor `k^ω` rather than `k` when `ω > 1`
   (`Papers.arxiv_2509_05586.not_asymp_k_pow_omega_le_k`), giving the sharp bound
   `O(k^ω · 2^{ω k} · n^ω)` in Lemma 5.5 and Theorem 5.8
   (`Papers.arxiv_2509_05586.valiantTransCloCost_le_of_gt_four`,
   `Papers.arxiv_2509_05586.lem_5_4_stack_subcubic_reachability`,
   `Papers.arxiv_2509_05586.thm_5_7_stack_fpt`).
8. **`Queue` rewrite invariant leading-fail clause and backward `deq`-suffix case
   (`app/app_queue_rewrite.tex:42-43, 218-220, 231-236`, `arXiv:2509.05586`)**:
   In the invariant $\mathsf{Survives}_{v_\bot}(\alpha, \beta)$ of Lemma C.1
   (`app/app_queue_rewrite.tex:42-43`), rules 2 and 3 of $R_{v_\bot}$ (`queue-rewrite-system.tex:166-171`)
   apply only to `(α, ε)` and produce `(α, peek()_fail)` or `(α, deq()_fail)`, so `β` can contain at
   most one failed operation, located at index `0` (while a second failed operation belongs in the
   prefix `α` via skip rules 8–9, as witnessed by
   `Papers.arxiv_2509_05586.not_queueRewrite_double_fail_suffix`). Additionally, in Case 5 of the
   backward direction (`app/app_queue_rewrite.tex:231-236`), when `β = β' · deq()_v`, `v_bot` need not
   be `⊥` because rule 7 (`enq_reg`) can follow rule 5 (`deq_front`), as witnessed by
   `Papers.arxiv_2509_05586.queueRewrite_some_of_deq_last`. Strong induction on `3|α| + 2|β|`
   shifting the final operation of `α` when `v_bot = some w` establishes Lemma C.1 in full
   (`Papers.arxiv_2509_05586.lem_C_1_queue_rewrite_invariant`).
